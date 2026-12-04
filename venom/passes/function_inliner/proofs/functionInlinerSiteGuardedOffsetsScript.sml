Theory functionInlinerSiteGuardedOffsets
Ancestors
  functionInlinerSiteReachSync
  functionInlinerSiteReach functionInlinerSiteShape
  lowerDloadPtrBackward lowerDloadPtrBytesTransport lowerDloadPtrForward
  lowerDloadPtrRawReachable ptrDisciplineAgree
  functionInlinerSiteGuard functionInlinerSiteRel functionInlinerSiteInv
  functionInlinerDefs functionInlinerContract o1PassContract lowerDloadDefs
  ptrDiscipline ctxLookupAgree fcgCorrectnessProof fcgDefs allocaFrontierBound
  o1LowerDloadGhost unitShapeDefs contextCodegenRel venomInst venomWf
  venomExecSemantics venomState relation list

Theorem inliner_cut_safe_window_active_opcode:
  ALL_DISTINCT (fn_labels fn) /\ active_inst fn inst s /\
  inliner_cut_safe_window fn s ==>
  inst.inst_opcode = ASSIGN \/ inst.inst_opcode = REVERT
Proof
  strip_tac >> drule_all active_inst_block_lookup >> strip_tac >>
  gvs[inliner_cut_safe_window_def] >>
  `i <= s.vs_inst_idx` by decide_tac >>
  drule_all revert_forward_pair_interval_opcode >> simp[] >> metis_tac[]
QED

(* Establish source FCG membership without a memory invariant or closure of
   all invocation targets: calls to absent functions cannot enter a frame. *)
Theorem guarded_offset_source_reachable[local]:
  ctx_wf C /\ guarded_frame_reachable vs C stk PG G tn fn inst s ==>
  MEM fn (reachable_ctx C).ctx_functions
Proof
  strip_tac >>
  `?entry. C.ctx_entry = SOME entry` by
    gvs[ctx_wf_def, ctx_has_entry_def] >>
  `ctx_agree (fcg_path C entry) C C` by
    (simp[ctx_agree_def, fn_calls_within_def, EVERY_MEM, inst_calls_within_def] >>
     rpt strip_tac >>
     `fn_directly_calls C name nm` by
       (gvs[decode_invoke_def, AllCaseEqs(), fn_directly_calls_def] >>
        metis_tac[]) >>
     fs[fcg_path_def] >> metis_tac[RTC_CASES2]) >>
  `frame_reachable vs C stk PG G tn fn inst s` by
    metis_tac[guarded_frame_reachable_plain] >>
  `fcg_path C entry fn.fn_name /\ MEM fn C.ctx_functions` by
    (mp_tac (Q.SPECL [`fcg_path C entry`, `C`, `C`, `vs`]
       frame_reachable_ctx_agree) >>
     simp[fcg_path_def] >> metis_tac[lookup_function_MEM]) >>
  simp[reachable_ctx_def, MEM_FILTER] >>
  irule fcg_analyze_reachable_complete_proof >>
  simp[ctx_fn_names_def, MEM_MAP] >> metis_tac[]
QED

Theorem guarded_dload_offset_scalar[local]:
  inliner_guarded_site_inv D C vs ist /\ inliner_guarded_access lo C vs /\
  guarded_frame_reachable vs C stk PG G tn fn inst s /\
  ((inst.inst_opcode = DLOAD /\ inst.inst_operands = [op]) \/
   (inst.inst_opcode = DLOADBYTES /\ ?dst sz. inst.inst_operands = [dst;op;sz])) ==>
  op_prov G op = NONE /\ op_taint tn op = {} /\
  (!v. op = Var v ==> ~retpc_var fn v)
Proof
  strip_tac >>
  `ctx_wf C` by
    (fs[inliner_guarded_site_inv_def, inliner_shape_ok_def, ctx_wf_def,
        ctx_distinct_fn_names_def, ctx_has_entry_def, ctx_fn_names_def] >>
     metis_tac[lookup_function_mem]) >>
  drule_all guarded_offset_source_reachable >> strip_tac >>
  `active_inst fn inst s /\ MEM inst (fn_insts fn)` by
    metis_tac[guarded_frame_reachable_members, active_inst_mem_fn_insts] >>
  `opaque_use_ok fn` by
    (fs[inliner_guarded_site_inv_def, inliner_shape_ok_def, EVERY_MEM] >>
     metis_tac[]) >>
  `taint_ok fn tn inst s` by metis_tac[inliner_guarded_access_def] >>
  `?P. EVERY (fn_ptr_ok P) C.ctx_functions` by
    (fs[inliner_guarded_site_inv_def, EVERY_MEM] >> metis_tac[]) >>
  `frame_reachable vs C stk PG G tn fn inst s` by
    metis_tac[guarded_frame_reachable_plain] >>
  drule frame_reachable_prov_support >>
  disch_then (qspec_then `P` mp_tac) >> simp[] >> strip_tac >>
  `fn_ptr_ok P fn` by metis_tac[EVERY_MEM] >>
  `!v. op = Var v ==> ~retpc_var fn v` by
    (rpt strip_tac >>
     `MEM (Var v) inst.inst_operands` by simp[] >>
     drule_all opaque_use_ok_retpc_use >> simp[retpc_use_ok_def]) >>
  metis_tac[dload_offset_clean, dloadbytes_scalar_clean]
QED

Theorem mapped_dload_offset[local]:
  i.inst_opcode = j.inst_opcode /\ MAP f i.inst_operands = j.inst_operands /\
  ((j.inst_opcode = DLOAD /\ j.inst_operands = [top]) \/
   (j.inst_opcode = DLOADBYTES /\ ?dst sz. j.inst_operands = [dst;top;sz])) ==>
  ?op. MEM op i.inst_operands /\ top = f op /\
    ((i.inst_opcode = DLOAD /\ i.inst_operands = [op]) \/
     (i.inst_opcode = DLOADBYTES /\ ?dst sz. i.inst_operands = [dst;op;sz]))
Proof
  strip_tac >> gvs[MAP_EQ_CONS] >> metis_tac[]
QED

Theorem inline_site_guarded_dload_offset_ok:
  !D C vs reach callee site_id ist fns ist' lo tstk tPG tG ttn tfn ti t.
    inline_at_site reach callee site_id C.ctx_functions ist = (fns, ist') /\
    MEM callee (reachable_ctx C).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_guarded_site_inv D C vs ist /\
    fixed_region_reserved lo C /\ inliner_guarded_access lo C vs /\
    guarded_frame_reachable vs (C with ctx_functions := fns) tstk tPG tG ttn tfn ti t ==>
    dload_offset_ok (C with ctx_functions := fns) tfn ti t
Proof
  rpt gen_tac >> strip_tac >>
  simp[dload_offset_ok_def] >> rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
  rename1 `eval_operand top t = SOME off` >>
  `MEM ti.inst_opcode [DLOAD; DLOADBYTES]` by (simp[] >> metis_tac[]) >>
  `EVERY wf_function fns` by
    (qpat_assum `inliner_guarded_site_inv _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [inliner_guarded_site_inv_def]) >>
     drule_all inline_at_site_structure_fresh >>
     disch_then (ACCEPT_TAC o CONJUNCT1 o CONJUNCT2)) >>
  `~inliner_cut_safe_window tfn t` by
    (strip_tac >>
     `ALL_DISTINCT (fn_labels tfn) /\ active_inst tfn ti t` by
       (drule guarded_frame_reachable_members >> simp[] >> strip_tac >>
        qpat_x_assum `EVERY wf_function fns`
          (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
        disch_then drule >> simp[wf_function_def]) >>
     drule_all inliner_cut_safe_window_active_opcode >> fs[]) >>
  `(C with ctx_functions := fns) = (C with ctx_functions := fns)` by REFL_TAC >>
  drule_all inline_site_reach_back >>
  disch_then (drule_all o CONJUNCT1) >> strip_tac >>
  `inst.inst_opcode = ti.inst_opcode` by (fs[] >> metis_tac[]) >>
  qpat_x_assum `~MEM ti.inst_opcode [ASSIGN; JMP; PHI; JNZ; DJMP] ==> _` mp_tac >>
  impl_tac >- (fs[] >> metis_tac[]) >> strip_tac >>
  `MAP (\p. case p of Var v => Var (vmap v) | _ => p) inst.inst_operands =
   ti.inst_operands` by simp[] >>
  drule_all mapped_dload_offset >>
  disch_then (qx_choose_then `op`
    (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac assume_tac))) >>
  `eval_operand top t = eval_operand op s` by
    (drule_all guarded_dload_offset_scalar >> strip_tac >>
     qpat_x_assum `!op top. MEM op inst.inst_operands /\ _ ==> _`
       (qspecl_then [`op`, `top`] mp_tac) >> simp[]) >>
  `dload_offset_ok C fn inst s` by metis_tac[inliner_guarded_site_inv_def] >>
  `s.vs_code = t.vs_code /\ s.vs_data_section = t.vs_data_section` by
    (qpat_x_assum `frame.if_state = s` (SUBST1_TAC o SYM) >>
     qpat_x_assum `inl_R _ _ _ _ _ _ _ _` mp_tac >> simp[inl_R_def]) >>
  qpat_x_assum `dload_offset_ok C fn inst s`
    (qspecl_then [`op`, `off`] mp_tac o REWRITE_RULE [dload_offset_ok_def]) >>
  impl_tac >- metis_tac[] >> simp[]
QED
