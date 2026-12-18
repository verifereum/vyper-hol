Theory functionInlinerFirstSplice
Ancestors
  o2FunctionInlinerContract
  fcgReachableContext
  functionInlinerSiteShape functionInlinerOrigin functionInlinerWf
  functionInlinerDefs functionInlinerContract fcgCorrectnessProof fcgDefs
  ctxLookupAgreeHelpers fmpLowerProps unitShapeDefs o1PassContract
  venomWf venomInst list pair arithmetic

Theorem select_inline_candidate_snapshot:
  !walk C g threshold name.
    select_inline_candidate C g threshold walk = SOME name ==>
    MEM name walk /\ fcg_get_call_sites g name <> []
Proof
  Induct >> simp[select_inline_candidate_def] >> rpt gen_tac >>
  Cases_on `lookup_function h C.ctx_functions` >> simp[]
  >- metis_tac[] >>
  IF_CASES_TAC >> simp[]
  >- (strip_tac >> strip_tac >> gvs[]) >>
  metis_tac[]
QED

Theorem find_invoke_idx_present[local]:
  !insts target id n.
    EXISTS (\i. i.inst_id = id /\ i.inst_opcode = INVOKE /\
                ?args. i.inst_operands = Label target::args) insts ==>
    find_invoke_idx target id insts n <> NONE
Proof
  Induct >> simp[find_invoke_idx_def] >> rpt gen_tac >> strip_tac
  >- simp[] >>
  metis_tac[]
QED

Theorem find_invoke_site_present[local]:
  !bbs target id n.
    (?bb i args. MEM bb bbs /\ MEM i bb.bb_instructions /\
       i.inst_id = id /\ i.inst_opcode = INVOKE /\
       i.inst_operands = Label target::args) ==>
    find_invoke_site target id bbs n <> NONE
Proof
  Induct >> simp[find_invoke_site_def] >> rpt gen_tac >>
  Cases_on `find_invoke_idx target id h.bb_instructions 0` >> simp[] >>
  rpt strip_tac >> gvs[]
  >- (`EXISTS (\j. j.inst_id = i.inst_id /\ j.inst_opcode = INVOKE /\
                    ?ops. j.inst_operands = Label target::ops) bb.bb_instructions` by
        (simp[EXISTS_MEM] >> qexists_tac `i` >> simp[]) >>
      drule find_invoke_idx_present >> disch_then (qspec_then `0` mp_tac) >> simp[]) >>
  metis_tac[]
QED

Theorem inline_one_site_present:
  MEM i (fn_insts caller) /\ i.inst_opcode = INVOKE /\
  i.inst_operands = Label callee.fn_name::args ==>
  ?out st. inline_one_site caller callee i.inst_id ist = SOME (out,st)
Proof
  simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> rpt strip_tac >>
  `find_invoke_site callee.fn_name i.inst_id caller.fn_blocks 0 <> NONE` by
    metis_tac[find_invoke_site_present] >>
  Cases_on `find_invoke_site callee.fn_name i.inst_id caller.fn_blocks 0` >>
  gvs[inline_one_site_def, UNCURRY] >> PairCases_on `x` >> simp[UNCURRY]
QED

Theorem inline_at_site_nonempty_scan[local]:
  !fns reach callee id ist.
    (?caller out st. MEM caller fns /\ MEM caller.fn_name reach /\
      inline_one_site caller callee id ist = SOME (out,st)) ==>
    (SND (inline_at_site reach callee id fns ist)).is_inline_count =
      SUC ist.is_inline_count
Proof
  Induct >> simp[inline_at_site_def] >> rpt gen_tac >>
  Cases_on `if MEM h.fn_name reach then inline_one_site h callee id ist
            else NONE`
  >- (pairarg_tac >> simp[] >> rpt strip_tac >> gvs[] >>
      first_x_assum (qspecl_then [`reach`, `callee`, `id`, `ist`] mp_tac) >>
      simp[] >> metis_tac[]) >>
  PairCases_on `x` >> gvs[AllCaseEqs()] >> metis_tac[inline_one_site_counter]
QED

Theorem selected_candidate_first_splice_at:
  select_inline_candidate C (fcg_analyze C) threshold walk = SOME name /\
  lookup_function name C.ctx_functions = SOME callee /\
  inliner_shape_ok_at shape C /\ EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) walk ==>
  (!id st. inline_one_site callee callee id st = NONE) /\
  ?site sites mid st caller caller'.
    fcg_get_call_sites (fcg_analyze C) callee.fn_name = site::sites /\
    inline_at_site (fcg_analyze C).fcg_reachable callee site.inst_id C.ctx_functions ist = (mid,st) /\
    MEM caller' mid /\ caller'.fn_name <> name /\
    inline_one_site caller callee site.inst_id ist = SOME (caller',st)
Proof
  strip_tac >> drule select_inline_candidate_snapshot >> strip_tac >>
  `callee.fn_name = name` by metis_tac[lookup_function_selected_name] >>
  `MEM callee (reachable_ctx C).ctx_functions` by
    (simp[reachable_ctx_def, MEM_FILTER] >>
     metis_tac[venomInstTheory.lookup_function_MEM, EVERY_MEM]) >>
  conj_asm1_tac
  >- (rpt gen_tac >> Cases_on `inline_one_site callee callee id st` >> simp[] >>
      PairCases_on `x` >> drule inline_one_site_selected_call >> strip_tac >>
      metis_tac[inliner_reachable_call_target_not_self_at]) >>
  `ctx_wf C` by metis_tac[inliner_shape_ctx_wf_at] >>
  Cases_on `fcg_get_call_sites (fcg_analyze C) callee.fn_name` >> gvs[] >>
  rename1 `fcg_get_call_sites _ _ = site::sites` >>
  `MEM site (fcg_get_call_sites (fcg_analyze C) callee.fn_name)` by simp[] >>
  drule_all fcg_analyze_call_sites_sound_proof >> strip_tac >>
  drule_all inline_one_site_present >> strip_tac >>
  Cases_on `inline_at_site (fcg_analyze C).fcg_reachable callee site.inst_id C.ctx_functions ist` >>
  rename1 `inline_at_site _ _ _ _ _ = (mid,st)` >>
  `st.is_inline_count = SUC ist.is_inline_count` by
    (`(SND (inline_at_site (fcg_analyze C).fcg_reachable callee
                     site.inst_id C.ctx_functions ist)).is_inline_count =
       SUC ist.is_inline_count` suffices_by simp[] >>
     irule inline_at_site_nonempty_scan >>
     fs[fcg_is_reachable_def] >>
     metis_tac[venomInstTheory.lookup_function_MEM, lookup_function_selected_name]) >>
  drule inline_at_site_split >> strip_tac >- gvs[] >>
  rename1 `inline_one_site src callee _ _ = SOME (out,st)` >>
  `src.fn_name <> callee.fn_name` by
    (strip_tac >> `MEM src C.ctx_functions` by simp[] >>
     `ALL_DISTINCT (MAP (\fn. fn.fn_name) C.ctx_functions)` by metis_tac[inliner_shape_context_functions_at] >>
     drule_all venomInstPropsTheory.lookup_function_self >>
     qpat_x_assum `C.ctx_functions = _` kall_tac >> simp[] >>
     disch_then SUBST_ALL_TAC >>
     qpat_x_assum `inline_one_site _ _ _ _ = SOME _` mp_tac >> simp[]) >>
  qexistsl_tac [`mid`, `st`, `src`, `out`] >> simp[] >>
  drule inline_one_site_name >> simp[]
QED

Theorem selected_candidate_first_splice:
  select_inline_candidate C (fcg_analyze C) threshold walk = SOME name /\
  lookup_function name C.ctx_functions = SOME callee /\
  inliner_shape_ok C /\ EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) walk ==>
  (!id st. inline_one_site callee callee id st = NONE) /\
  ?site sites mid st caller caller'.
    fcg_get_call_sites (fcg_analyze C) callee.fn_name = site::sites /\
    inline_at_site (fcg_analyze C).fcg_reachable callee site.inst_id C.ctx_functions ist = (mid,st) /\
    MEM caller' mid /\ caller'.fn_name <> name /\
    inline_one_site caller callee site.inst_id ist = SOME (caller',st)
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] selected_candidate_first_splice_at))
QED
