Theory functionInlinerSiteAccessTransport
Ancestors
  functionInlinerSiteReach functionInlinerSiteGuard functionInlinerSiteInv
  functionInlinerSiteAccessShape functionInlinerSiteShape functionInlinerContract
  o1LowerDloadJointScalar o1LowerDloadGhost o1PassContract
  ctxLookupAgreeHelpers frameRawProjection contextRawReachable contextCodegenRel
  lowerDloadPtrRawReachable allocaFrontierBound fcgDefs fcgAnalysisProps fnBlockBodySteps
  fmpStepStructural unitShapeDefs pointerConfinedDefs ptrDiscipline memLocDefs
  venomInst venomWf venomState venomExecProofs venomInstProofs relation
  finite_map pred_set list arithmetic

(* Select the checked source obligation, dropping the forwarding exemption
   exactly when the source's endpoint is not cut-safe. *)
Theorem guarded_source_range_bounds[local]:
  guarded_frame_reachable vs C stk PG G tn fn inst s ==>
  inliner_guarded_access lo C vs /\
  (~in_revert_forward fn s \/ ~rfp_cut_safe_at fn s) /\
  (if writing then mem_write_ops inst else mem_read_ops inst) = SOME ops /\
  MEM (off,len)
    ((if writing then source_memory_write_ranges else source_memory_read_ranges) inst s) /\
  len <> 0 /\ (lo < off + len \/ op_prov G ops.iao_ofst <> NONE) ==>
  ?v b sz. ops.iao_ofst = Var v /\ FLOOKUP G v = SOME (b,sz) /\
           b <= off /\ off + len <= b + sz
Proof
  disch_tac >> simp[inliner_guarded_access_def] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `!a b c d e f g. guarded_frame_reachable _ _ a b c d e f g ==> _`
    (fn th => drule th >> strip_tac) >>
  `~in_revert_forward (fn with fn_blocks := []) s` by
    simp[in_revert_forward_def, lookup_block_def, FIND_thm] >>
  `?g. access_ok lo G g inst s /\ ~in_revert_forward g s` by metis_tac[] >>
  qpat_x_assum `access_ok lo G g inst s` mp_tac >> simp[access_ok_def] >>
  disch_then (strip_assume_tac o CONJUNCT1) >>
  Cases_on `writing` >> fs[] >>
  FIRST [
    qpat_assum `!a n. MEM (a,n) (source_memory_write_ranges inst s) /\ _ ==> _`
      (qspecl_then [`off`, `len`] mp_tac) >> simp[] >> NO_TAC,
    qpat_assum `!a n. MEM (a,n) (source_memory_read_ranges inst s) /\ _ ==> _`
      (qspecl_then [`off`, `len`] mp_tac) >> simp[]]
QED

Theorem inline_site_checked_range_back:
  inline_at_site reach callee site_id C.ctx_functions ist = (fns, ist') /\
  MEM callee (reachable_ctx C).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
  o1_run_state_ok vs /\ dead_wf D /\ inliner_guarded_site_inv D C vs ist /\
  fixed_region_reserved lo C /\ inliner_guarded_access lo C vs /\
  guarded_frame_reachable vs (C with ctx_functions := fns)
    tstk tPG tG ttn tfn ti t /\ ~inliner_cut_safe_window tfn t /\
  (~in_revert_forward tfn t \/ ~rfp_cut_safe_at tfn t) /\
  (if writing then mem_write_ops ti else mem_read_ops ti) = SOME tops /\
  MEM (off,len)
    ((if writing then source_memory_write_ranges else source_memory_read_ranges) ti t) /\
  len <> 0 /\ (lo < off + len \/ op_prov tG tops.iao_ofst <> NONE) ==>
  ?v b sz. tops.iao_ofst = Var v /\ FLOOKUP tG v = SOME (b,sz) /\
           b <= off /\ off + len <= b + sz
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all (SRULE [] (Q.INST [`C'` |-> `C with ctx_functions := fns`]
                         (SPEC_ALL inline_site_reach_back))) >>
  disch_then (mp_tac o CONJUNCT1) >> disch_then drule_all >> strip_tac >>
  qpat_assum `!w a x n. _ ==> ?ops bo. _ /\ _ /\ _ /\ _ /\ _ /\ _`
    (qspecl_then [`writing`, `tops`, `off`, `len`] mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (qx_choose_then `ops` (qx_choose_then `base_off`
    (map_every assume_tac o CONJUNCTS))) >>
  `?v b sz. ops.iao_ofst = Var v /\ FLOOKUP frame.if_prov v = SOME (b,sz) /\
            b <= base_off /\ base_off + len <= b + sz` by
    (drule guarded_source_range_bounds >>
     disch_then irule >>
     simp[] >> conj_tac >- (qexists_tac `writing` >> simp[]) >>
     qexists_tac `lo` >> simp[] >>
     Cases_on `op_prov frame.if_prov ops.iao_ofst` >> fs[]) >>
  gvs[op_prov_def] >>
  rename1 `off + b0 = base_off + b1` >>
  qexistsl_tac [`frame.if_var v`, `b1`, `sz`] >> simp[] >> decide_tac
QED

(* The full operand map is used only for opcodes with unchanged operand
   positions.  Its scalar-evaluation clause is needed only for MUL. *)
Theorem mapped_operand_taint_ok[local]:
  taint_ok fn tn inst s ==>
  ti.inst_operands = MAP (ren : operand -> operand) inst.inst_operands ==>
  inst.inst_opcode = ti.inst_opcode /\
  (!op. MEM op inst.inst_operands ==> op_taint ttn (ren op) SUBSET op_taint tn op) /\
  (!b. inst.inst_opcode = MUL /\ MEM b inst.inst_operands /\ op_taint tn b = {} ==>
       eval_operand (ren b) t = eval_operand b s) /\
  MEM top ti.inst_operands /\ op_taint ttn top <> {} ==>
  ti.inst_opcode = ASSIGN \/
  (ti.inst_opcode = MUL /\
   ?b. (ti.inst_operands = [top; b] \/ ti.inst_operands = [b; top]) /\
       op_taint ttn b = {} /\
       (eval_operand b t = SOME 0w \/ eval_operand b t = SOME 1w)) \/
  ((ti.inst_opcode = SHL \/ ti.inst_opcode = SHR \/ ti.inst_opcode = SAR) /\
   ?n. ti.inst_operands = [n; top] /\ op_taint ttn n = {}) \/
  ((ti.inst_opcode = MSTORE \/ ti.inst_opcode = SSTORE \/
    ti.inst_opcode = TSTORE \/ ti.inst_opcode = ISTORE) /\
   ?a. ti.inst_operands = [a; top] /\ op_taint ttn a = {})
Proof
  ntac 2 disch_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  gvs[MEM_MAP, taint_ok_def] >>
  rename1 `MEM op inst.inst_operands` >>
  `op_taint tn op <> {}` by metis_tac[SUBSET_EMPTY] >>
  qpat_x_assum `!a. MEM a inst.inst_operands /\ op_taint tn a <> {} ==> _`
    (qspec_then `op` mp_tac) >> simp[] >>
  strip_tac >> gvs[SUBSET_EMPTY] >> metis_tac[SUBSET_EMPTY]
QED

Theorem taint_read_range_back[local]:
  taint_ok fn tn inst s ==>
  MEM (base_off,len) (source_memory_read_ranges inst s) ==>
  (!j. j < len /\ off + j IN ttn.t_mem ==> base_off + j IN tn.t_mem) ==>
  i IN ttn.t_mem ==>
  (ti.inst_opcode <> ASSIGN /\ ti.inst_opcode <> JMP /\ ti.inst_opcode <> PHI ==>
   inst.inst_opcode = ti.inst_opcode) /\
  mem_read_ops ti = SOME tops /\ off <= i /\ i < off + len ==>
  ti.inst_opcode = MLOAD \/ ti.inst_opcode = ILOAD \/
  ti.inst_opcode = MCOPY \/ ti.inst_opcode = RETURN
Proof
  ntac 4 disch_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `ti.inst_opcode <> ASSIGN /\ ti.inst_opcode <> JMP /\ ti.inst_opcode <> PHI` by
    (rpt strip_tac >> fs[mem_read_ops_def]) >>
  `i - off < len /\ off + (i - off) = i` by decide_tac >>
  `base_off + (i - off) IN tn.t_mem` by metis_tac[] >>
  qpat_x_assum `taint_ok fn tn inst s` mp_tac >> simp[taint_ok_def] >>
  disch_then (mp_tac o CONJUNCT2) >>
  disch_then (qspecl_then [`base_off`,`len`,`base_off + (i - off)`] mp_tac) >>
  fs[]
QED

(* Unlike the unguarded site invariant, a guarded prefix doesn't supply
   a global raw-memory invariant. Its call-graph membership does not need one. *)
Theorem raw_prefix_in_reachable_ctx[local]:
  !vs C fn inst s. raw_reachable vs C fn inst s ==>
    ctx_wf C ==> MEM fn (reachable_ctx C).ctx_functions
Proof
  ho_match_mp_tac raw_reachable_ind >>
  rpt conj_tac >> rpt gen_tac >> strip_tac >> strip_tac >> fs[]
  >- (drule_then assume_tac lookup_function_selected_name >>
      drule_then assume_tac lookup_function_MEM >>
      simp[reachable_ctx_def, MEM_FILTER] >>
      irule fcg_analyze_reachable_complete >>
      simp[fcg_path_def, ctx_fn_names_def, MEM_MAP] >> metis_tac[]) >>
  rename1 `decode_invoke inst = SOME (nm,ops)` >>
  rename1 `lookup_function nm C.ctx_functions = SOME callee` >>
  rename1 `active_inst caller inst s` >>
  `inst.inst_operands = Label nm :: ops` by fs[venomExecSemanticsTheory.decode_invoke_def, AllCaseEqs()] >>
  `MEM inst (fn_insts caller)` by metis_tac[active_inst_mem_fn_insts] >>
  `callee.fn_name = nm /\ MEM callee C.ctx_functions` by
    metis_tac[lookup_function_selected_name, lookup_function_MEM] >>
  simp[reachable_ctx_def, MEM_FILTER] >>
  irule reachable_ctx_call_target >> simp[ctx_fn_names_def, MEM_MAP] >>
  metis_tac[]
QED

Theorem inliner_raw_prefix_shape:
  inliner_shape_ok C /\ raw_reachable vs C fn inst s ==>
  opaque_use_ok fn /\ inst_wf inst /\ wf_function fn
Proof
  strip_tac >>
  `ctx_wf C` by
    (fs[inliner_shape_ok_def, o1_ctx_shape_def, ctx_wf_def, ctx_distinct_fn_names_def,
        ctx_has_entry_def, ctx_fn_names_def, reachable_ctx_def, MEM_MAP, MEM_FILTER] >>
     metis_tac[]) >>
  drule_all raw_prefix_in_reachable_ctx >> strip_tac >>
  drule_then strip_assume_tac raw_reachable_members >>
  fs[inliner_shape_ok_def, o1_ctx_shape_def, EVERY_MEM] >>
  `o1_fn_shape (reachable_ctx C) fn` by metis_tac[] >>
  fs[o1_fn_shape_def, fn_shape_ok_def, fn_inst_wf_fn_insts, EVERY_MEM] >>
  metis_tac[]
QED

Theorem entered_active_non_phi[local]:
  wf_function fn /\ enters_block fn s t /\ active_inst fn inst t ==>
  inst.inst_opcode <> PHI
Proof
  strip_tac >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  drule_all active_inst_block_lookup >> strip_tac >>
  fs[enters_block_def] >>
  drule_then assume_tac eval_phis_preserves_current_bb >>
  gvs[get_instruction_def, AllCaseEqs()] >>
  irule phi_prefix_not_phi >> simp[] >>
  `bb_well_formed bb` by metis_tac[lookup_block_MEM, wf_function_def] >>
  fs[bb_well_formed_def]
QED

Theorem raw_prefix_non_phi[local]:
  wf_function fn /\ raw_reachable vs C fn inst s ==> inst.inst_opcode <> PHI
Proof
  simp[Once raw_reachable_cases] >>
  disch_then (strip_assume_tac) >> TRY (metis_tac[entered_active_non_phi] >> NO_TAC) >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  imp_res_tac active_inst_block_lookup >>
  drule_all step_preserves_control_flow >> strip_tac >>
  drule_then assume_tac step_inst_ok_imp_not_phi >>
  gvs[get_instruction_def, AllCaseEqs()] >>
  `bb_well_formed bb` by metis_tac[lookup_block_MEM, wf_function_def] >>
  fs[bb_well_formed_def] >> metis_tac[prim_recTheory.LESS_SUC_REFL]
QED

Theorem guarded_source_mul_scalar[local]:
  guarded_frame_reachable vs C stk PG G tn fn inst s /\
  inliner_guarded_site_inv D C vs ist /\ active_inst fn inst s /\
  inst.inst_opcode = MUL /\ MEM b inst.inst_operands ==>
  op_prov G b = NONE /\ (!v. b = Var v ==> ~retpc_var fn v)
Proof
  strip_tac >> drule guarded_frame_reachable_plain >> strip_tac >>
  fs[inliner_guarded_site_inv_def] >>
  `EVERY wf_function C.ctx_functions` by fs[inliner_shape_ok_def] >>
  `raw_reachable vs C fn inst s` by metis_tac[frameRawProjectionTheory.frame_reachable_raw] >>
  drule_all inliner_raw_prefix_shape >> strip_tac >>
  `MEM inst (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `EVERY (fn_ptr_ok P) C.ctx_functions` by fs[EVERY_MEM] >>
  drule_all frame_reachable_prov_support >> strip_tac >>
  `ptr_use_ok P (fn_pv P fn) inst` by (fs[EVERY_MEM, fn_ptr_ok_def] >> metis_tac[]) >>
  conj_tac
  >- (irule ld_scalar_no_provenance >>
      qexistsl_tac [`P`, `inst`, `fn_pv P fn`] >>
      simp[is_pointer_preserving_op_def, mem_read_ops_def, mem_write_ops_def]) >>
  gen_tac >> disch_tac >> gvs[] >>
  irule ld_active_operand_non_retpc >> simp[retpc_use_ok_def] >>
  qexistsl_tac [`inst`,`s`] >> simp[retpc_use_ok_def]
QED

Theorem guarded_target_control_shape[local]:
  inliner_shape_ok C /\ guarded_frame_reachable vs C stk PG G tn fn inst s ==>
  inst.inst_opcode <> PHI /\
  (inst.inst_opcode = JMP ==> ?lbl. inst.inst_operands = [Label lbl])
Proof
  strip_tac >> drule guarded_frame_reachable_plain >> strip_tac >>
  `EVERY wf_function C.ctx_functions` by fs[inliner_shape_ok_def] >>
  drule_all frameRawProjectionTheory.frame_reachable_raw >> strip_tac >>
  drule_all inliner_raw_prefix_shape >> strip_tac >>
  conj_tac >- metis_tac[raw_prefix_non_phi] >>
  strip_tac >> fs[inst_wf_def] >> metis_tac[]
QED

Theorem branch_operand_untainted[local]:
  taint_ok fn tn inst s ==> inst.inst_opcode = ti.inst_opcode ==>
  MEM ti.inst_opcode [JNZ; DJMP] /\
  (!u. MEM (Var u) ti.inst_operands ==>
       ?v. MEM (Var v) inst.inst_operands /\ op_taint ttn (Var u) SUBSET op_taint tn (Var v)) /\
  MEM top ti.inst_operands ==> op_taint ttn top = {}
Proof
  ntac 2 disch_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `top` >> simp[op_taint_def] >>
  rename1 `MEM (Var u) ti.inst_operands` >>
  qpat_assum `!u. MEM (Var u) ti.inst_operands ==> _` drule >> strip_tac >>
  `op_taint tn (Var v) = {}` by
    (qpat_x_assum `taint_ok fn tn inst s` mp_tac >>
     Cases_on `ti.inst_opcode = JNZ` >> fs[taint_ok_def, MEM] >> metis_tac[]) >>
  fs[SUBSET_EMPTY, op_taint_def]
QED

Theorem inline_site_taint_outside_window:
  inline_at_site reach callee site_id C.ctx_functions ist = (fns, ist') /\
  MEM callee (reachable_ctx C).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
  o1_run_state_ok vs /\ dead_wf D /\ inliner_guarded_site_inv D C vs ist /\
  fixed_region_reserved lo C /\ inliner_guarded_access lo C vs /\
  guarded_frame_reachable vs (C with ctx_functions := fns)
    tstk tPG tG ttn tfn ti t /\ ~inliner_cut_safe_window tfn t /\
  (!off len. MEM (off,len) (source_memory_read_ranges ti t) /\ len <> 0 ==>
     (~in_revert_forward tfn t \/ ~rfp_cut_safe_at tfn t) /\
     ?tops. mem_read_ops ti = SOME tops) ==>
  taint_ok tfn ttn ti t
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all (SRULE [] (Q.INST [`C'` |-> `C with ctx_functions := fns`]
                         (SPEC_ALL inline_site_reach_back))) >>
  disch_then (mp_tac o CONJUNCT1) >> disch_then drule_all >> strip_tac >>
  `taint_ok frame.if_fn tn inst frame.if_state` by
    (fs[inliner_guarded_access_def] >>
     qpat_assum `!a b c d e f g. guarded_frame_reachable vs C a b c d e f g ==> _`
       (fn th => drule th >> simp[])) >>
  pure_rewrite_tac[taint_ok_def] >> conj_tac
  >- (rpt strip_tac >> Cases_on `ti.inst_opcode = ASSIGN` >- simp[] >>
      `inliner_shape_ok (C with ctx_functions := fns)` by
        (drule_all inline_site_access_target_shape >> simp[]) >>
      drule_all guarded_target_control_shape >>
      disch_then (map_every assume_tac o CONJUNCTS) >>
      Cases_on `ti.inst_opcode = JMP` >- gvs[op_taint_def] >>
      `inst.inst_opcode = ti.inst_opcode` by fs[] >>
      Cases_on `MEM ti.inst_opcode [JNZ;DJMP]`
      >- (`op_taint ttn op = {}` by
            (drule branch_operand_untainted >> disch_then drule >>
             disch_then irule >> simp[] >> rpt strip_tac >>
             qpat_x_assum `!u. MEM (Var u) ti.inst_operands /\ _ ==> _`
               (qspec_then `u` mp_tac) >> simp[] >>
             disch_then (qx_choose_then `v` strip_assume_tac) >>
             qexists_tac `v` >> simp[]) >> fs[]) >>
      `~MEM ti.inst_opcode [ASSIGN; JMP; PHI; JNZ; DJMP]` by fs[] >>
      qmatch_asmsub_abbrev_tac `MAP ren inst.inst_operands` >>
      `ti.inst_operands = MAP ren inst.inst_operands` by fs[] >>
      `!b. MEM b inst.inst_operands ==> op_taint ttn (ren b) SUBSET op_taint tn b` by fs[] >>
      `!b. inst.inst_opcode = MUL /\ MEM b inst.inst_operands /\ op_taint tn b = {} ==>
           eval_operand (ren b) t = eval_operand b frame.if_state` by
        (rpt strip_tac >> drule_all guarded_source_mul_scalar >> strip_tac >> fs[]) >>
      drule mapped_operand_taint_ok >> disch_then drule >>
      disch_then irule >> simp[]) >>
  rpt strip_tac >>
  `len <> 0` by decide_tac >>
  qpat_assum `!x n. MEM (x,n) (source_memory_read_ranges ti t) /\ n <> 0 ==> _`
    (qspecl_then [`off`,`len`] mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (CONJUNCTS_THEN2 assume_tac (qx_choose_then `tops` assume_tac)) >>
  qpat_assum `!w a x n. _ ==> ?ops bo. _ /\ _ /\ _ /\ _ /\ _ /\ _`
    (qspecl_then [`F`, `tops`, `off`, `len`] mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (qx_choose_then `ops` (qx_choose_then `base_off`
    (map_every assume_tac o CONJUNCTS))) >>
  fs[] >> drule taint_read_range_back >> disch_then drule >>
  disch_then irule >> simp[] >>
  qexistsl_tac [`i`,`off`,`ttn`] >> simp[ADD_COMM]
QED
