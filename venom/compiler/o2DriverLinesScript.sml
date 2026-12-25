(*
 * Scratch statements of two O2 driver lines the gas stages take.  Every
 * Theorem whose proof is `cheat` below is a statement still to be
 * supplied, not a result.
 *)
Theory o2DriverLines
Ancestors
  unitShapeDefs
  loweringShapeProps venomPipelineRunner o1PartialSchedule
  o2MiddleStretchDefs venomPassSchedule venomInst list

(* ===== No DJMP at the walk input ===== *)

(* A pre-walk stage that adds no DJMP: SimplifyCFG, the two copy
   forwardings and DretDesugar emit none, and inlining copies callee
   instructions. *)
Theorem o2_pre_walk_no_djmp:
  run_pipeline_stages rpolicy stages unit supply = SOME (unit', supply') /\
  EVERY (\st. st = PS_DiscardAnalyses \/ (?n. st = PS_InlineFunctions n) \/
              ?ps. st = PS_MapFunctions ps /\
                   EVERY (\p. MEM p [CFP_Simple VP_SimplifyCFG;
                                     CFP_Simple VP_InternalReturnCopyForwarding;
                                     CFP_Simple VP_ReadonlyInvokeArgCopyForwarding;
                                     CFP_Simple VP_DretDesugar]) ps) stages /\
  EVERY (\fn. EVERY (\i. i.inst_opcode <> DJMP) (fn_insts fn))
    unit.cu_context.ctx_functions ==>
  EVERY (\fn. EVERY (\i. i.inst_opcode <> DJMP) (fn_insts fn))
    unit'.cu_context.ctx_functions
Proof
  cheat
QED

(* The lowered unit's source shape excludes DJMP, and the pre-walk adds
   none, so every function the walk starts from has none. *)
Theorem o2_walk_input_no_djmp:
  lower_vyper_runtime_unit tops rpolicy = SOME unit /\
  (runtime_bodies_shape_mode_ok static) tops /\
  ALL_DISTINCT (MAP (\p. FST (SND (SND (SND p))))
                  (FST (SND (classify_functions tops)))) /\
  run_pipeline_stages rpolicy stages unit supply = SOME (unit', supply') /\
  EVERY (\st. st = PS_DiscardAnalyses \/ (?n. st = PS_InlineFunctions n) \/
              ?ps. st = PS_MapFunctions ps /\
                   EVERY (\p. MEM p [CFP_Simple VP_SimplifyCFG;
                                     CFP_Simple VP_InternalReturnCopyForwarding;
                                     CFP_Simple VP_ReadonlyInvokeArgCopyForwarding;
                                     CFP_Simple VP_DretDesugar]) ps) stages ==>
  EVERY (\fn. EVERY (\i. i.inst_opcode <> DJMP) (fn_insts fn))
    unit'.cu_context.ctx_functions
Proof
  strip_tac >> drule_all lower_vyper_runtime_unit_source_unit_ok_shape_mode >> strip_tac >>
  `EVERY (\fn. EVERY (\i. i.inst_opcode <> DJMP) (fn_insts fn))
    unit.cu_context.ctx_functions` by
    (fs[o1_source_unit_ok_def, unit_shape_ok_def] >>
     qpat_x_assum `EVERY fn_shape_ok _` mp_tac >>
     simp[EVERY_MEM] >> rpt strip_tac >> first_x_assum drule >>
     simp[fn_shape_ok_def, EVERY_MEM, inst_shape_ok_def] >> metis_tac[]) >>
  drule_all o2_pre_walk_no_djmp >> simp[]
QED

(* ===== Stage forms from the schedule's chains ===== *)

(* One form map reads every stage context of the schedule: position k of
   a function is the k-th entry of its chain, under its own name. *)
Theorem o2_chain_form:
  LENGTH chains = LENGTH u.cu_context.ctx_functions /\
  (!i. i < LENGTH chains ==> chain_facts_at shape R rpolicy passes u order chains i) /\
  ALL_DISTINCT (ctx_fn_names u.cu_context) ==>
  ?form.
    (!k. all_at u.cu_context form k = stage_ctx u.cu_context chains k) /\
    (!k i. i < LENGTH chains ==>
       form k (EL i u.cu_context.ctx_functions).fn_name = EL k (FST (EL i chains))) /\
    !k g. k <= LENGTH passes /\ MEM g (ctx_fn_names u.cu_context) ==>
      (form k g).fn_name = g
Proof
  strip_tac >>
  qexists_tac `\k nm. EL k (FST (EL (THE (INDEX_OF nm (ctx_fn_names u.cu_context))) chains))` >>
  `!i. i < LENGTH chains ==> INDEX_OF (EL i u.cu_context.ctx_functions).fn_name
        (ctx_fn_names u.cu_context) = SOME i` by
    (rpt strip_tac >> `i < LENGTH (ctx_fn_names u.cu_context)` by simp[ctx_fn_names_def] >>
     drule_all ALL_DISTINCT_INDEX_OF_EL >> simp[ctx_fn_names_def, EL_MAP]) >>
  simp[all_at_def, stage_ctx_def, stage_fns_def, venom_context_component_equality] >>
  conj_tac
  >- (gen_tac >> simp[LIST_EQ_REWRITE, EL_MAP] >> rpt strip_tac >> simp[EL_MAP]) >>
  rpt gen_tac >> strip_tac >>
  `?i. i < LENGTH chains /\ (EL i u.cu_context.ctx_functions).fn_name = g` by
    (qpat_x_assum `MEM g (ctx_fn_names _)` mp_tac >>
     simp[ctx_fn_names_def, MEM_EL] >>
     disch_then (qx_choose_then `idx` strip_assume_tac) >>
     qexists_tac `idx` >> fs[EL_MAP]) >>
  rename1 `idx < LENGTH chains` >>
  qpat_x_assum `(EL idx _).fn_name = g` (SUBST_ALL_TAC o SYM) >>
  simp[] >>
  irule o1ScheduleDecompTheory.chain_facts_name_at >> metis_tac[]
QED
