Theory o2StaticWalkConcretize
Ancestors
  o2StaticWalkBudget concretizeStaticBudget concretizePtrLayoutOutput
  concretizeAnalysisMetadata concretizeMemLocDefs staticLayoutFoldProofs
  venomFnScheduleRunnerProps venomInst vyperCompiler passTransform passSharedDefs
  list pair arithmetic

Triviality collect_static_allocas_charge:
  !insts items. collect_static_allocas insts = SOME items ==>
    SUM (MAP SND items) =
    SUM (MAP alloca_size (FILTER (\i. i.inst_opcode = ALLOCA) insts))
Proof
  Induct >> simp[collect_static_allocas_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >>
  gvs[exact_static_alloca_def, exact_static_alloca_size_def,
      alloca_size_def, AllCaseEqs()] >> res_tac >> simp[]
QED

Triviality concretize_static_walk_layout:
  o2_static_walk_budget C (fn.fn_name::pending) reserved spent charge /\
  MEM fn C.ctx_functions /\
  concretize_function_fuel_in_context fuel C C.ctx_global_reserved fn = SOME out ==>
  out.fn_name = fn.fn_name /\
  ?eom. out.fn_eom = SOME eom /\ eom <= spent + o2_fn_static_charge fn /\
        EVERY (\(_,p,sz). p + sz <= eom) out.fn_mems_used
Proof
  strip_tac >> fs[o2_static_walk_budget_def] >>
  `fn.fn_eom = NONE /\ fn.fn_forced_alloc_positions = FEMPTY` by
    (fs[EVERY_MEM] >> first_x_assum (qspec_then `fn` mp_tac) >> simp[]) >>
  `EVERY (\(p,sz). p + sz <= spent) C.ctx_global_reserved` by
    (drule global_reserved_end_success >> simp[EVERY_MEM, FORALL_PROD] >>
     metis_tac[LESS_EQ_TRANS]) >>
  `EVERY (\(_,p,sz). p + sz <= spent) (imported_mems_used C fn)` by
    (irule imported_mems_used_every >> rpt strip_tac >>
     drule lookup_function_MEM >> strip_tac >>
     qpat_x_assum `EVERY _ C.ctx_functions` mp_tac >> simp[EVERY_MEM] >>
     disch_then (qspec_then `callee` mp_tac) >>
     Cases_on `MEM callee.fn_name pending \/ callee.fn_name = fn.fn_name` >>
     fs[EVERY_MEM, FORALL_PROD] >> metis_tac[LESS_EQ_TRANS]) >>
  drule_all ptr_fresh_layout_representation >> strip_tac >>
  conj_tac
  >- (Cases_on `C.ctx_entry = SOME fn.fn_name` >>
      gvs[apply_context_concretize_layout_def, apply_concretize_layout_def,
          concretize_function_with_positions_def, clear_nops_function_def,
          function_map_transform_def]) >>
  drule_all concretize_function_fuel_in_context_static_bound >> strip_tac >>
  qexists_tac `eom` >> simp[] >>
  `SUM (MAP SND items) <= o2_fn_static_charge fn` by
    (fs[static_alloca_items_def] >> drule collect_static_allocas_charge >>
     simp[o2_fn_static_charge_def]) >>
  decide_tac
QED

Triviality static_charge_filter_replace:
  !fns. out.fn_name = fn.fn_name /\ ~MEM fn.fn_name pending ==>
  FILTER (\g. MEM g.fn_name pending)
    (MAP (\g. if g.fn_name = fn.fn_name then out else g) fns) =
  FILTER (\g. MEM g.fn_name pending) fns
Proof
  Induct >> simp[] >> rpt strip_tac >>
  Cases_on `h.fn_name = fn.fn_name` >> gvs[]
QED

Triviality static_charge_filter_cons:
  !fns. FILTER (\g. g.fn_name = fn.fn_name) fns = [fn] /\
        ~MEM fn.fn_name pending ==>
    SUM (MAP o2_fn_static_charge
      (FILTER (\g. MEM g.fn_name (fn.fn_name::pending)) fns)) =
    o2_fn_static_charge fn +
    SUM (MAP o2_fn_static_charge (FILTER (\g. MEM g.fn_name pending) fns))
Proof
  Induct >> simp[] >> rpt strip_tac >>
  Cases_on `h.fn_name = fn.fn_name` >> gvs[]
  >- (`FILTER (\g. MEM g.fn_name (fn.fn_name::pending)) fns =
       FILTER (\g. MEM g.fn_name pending) fns` suffices_by simp[] >>
      simp[rich_listTheory.FILTER_EQ] >>
      fs[FILTER_EQ_NIL, EVERY_MEM] >> metis_tac[]) >>
  Cases_on `MEM h.fn_name pending` >> fs[] >> decide_tac
QED

Theorem o2_static_walk_budget_concretize:
  o2_static_walk_budget C (fn.fn_name::pending) reserved spent charge /\
  lookup_unique_function fn.fn_name C.ctx_functions = SOME fn /\
  ~MEM fn.fn_name pending /\
  concretize_function_fuel_in_context fuel C C.ctx_global_reserved fn = SOME out ==>
  o2_static_walk_budget
    (C with ctx_functions :=
      MAP (\g. if g.fn_name = fn.fn_name then out else g) C.ctx_functions)
    pending reserved (spent + o2_fn_static_charge fn) charge
Proof
  strip_tac >>
  drule lookup_unique_function_member >> strip_tac >>
  drule_all concretize_static_walk_layout >> strip_tac >>
  qpat_x_assum `o2_static_walk_budget C _ _ _ _` mp_tac >>
  simp[o2_static_walk_budget_def] >> strip_tac >>
  conj_tac
  >- (drule lookup_unique_function_FILTER >> strip_tac >>
      `FILTER (\g. MEM g.fn_name pending)
        (MAP (\g. if g.fn_name = fn.fn_name then out else g) C.ctx_functions) =
        FILTER (\g. MEM g.fn_name pending) C.ctx_functions` by
        metis_tac[static_charge_filter_replace] >>
      qpat_x_assum `FILTER _ (MAP _ _) = _` (fn th => ONCE_REWRITE_TAC[th]) >>
      drule_all static_charge_filter_cons >> simp[] >> strip_tac >>
      gvs[]) >>
  simp[EVERY_MAP, EVERY_MEM] >> qx_gen_tac `g` >> strip_tac >>
  Cases_on `g.fn_name = fn.fn_name` >> simp[]
  >- fs[EVERY_MEM] >>
  qpat_x_assum `EVERY _ C.ctx_functions` mp_tac >> simp[EVERY_MEM] >>
  disch_then (qspec_then `g` mp_tac) >> simp[] >>
  Cases_on `MEM g.fn_name pending` >> simp[] >> strip_tac >>
  rename1 `g.fn_eom = SOME previous_eom` >>
  qexists_tac `previous_eom` >> simp[] >> decide_tac
QED
