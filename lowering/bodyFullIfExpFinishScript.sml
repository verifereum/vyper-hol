(* The end of a ternary's selected arm: the arm's value is in op at u;
   ASSIGN it to the result variable and jump to the exit block, as one
   joint path with no GAS site, and give the ternary's root posts at one
   horizon H. *)
Theory bodyFullIfExpFinish
Ancestors
  bodySimFull ghostSitePlacement gasOriginGhostSitePlacement fragGasOriginPtr fragGasSeqPtr fragGasEmitCtrl exprSimIfExp
  freshWrites exprSimProps loweringStateRelDefs allocaHistory codegenRel
  contextCodegenRel instMemFrontier memSafeRun ptrSafeRun ptrDiscipline
  venomInst venomExecSemantics venomExecProofs
  exprSimDefs exprSimMemDefs bodyPtrDefs bodyPtrIfExpAssignFrame
  loweringPosts exprLowering exprLoweringProps fragExec emitHelper
  emitHelperProps compileEnv allocaHistory stmtSimDefs vyperAST
  vyperInterpreter vyperState venomState finite_map arithmetic list

Theorem ifexp_assign_seq_origin_ptr[local]:
  EVERY (\i. ?id src out. i = mk_inst id ASSIGN [src] [out]) code /\
  fn_has_code sa sb func /\
  sa.cs_current_bb = sb.cs_current_bb /\
  sb.cs_current_insts = sa.cs_current_insts ++ code /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  inst_seq_ptr F D lo ctx func PG G tn code s G' tn' /\
  run_inst_seq code s = OK q ==>
  gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) []
    (OK (q with vs_inst_idx := LENGTH sb.cs_current_insts),G',tn')
Proof
  strip_tac >>
  `?bb. lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
        isPREFIX code (DROP s.vs_inst_idx bb.bb_instructions)` by
    (qpat_assum `fn_has_code sa sb func`
       (strip_assume_tac o PURE_REWRITE_RULE[fn_has_code_def]) >>
     qexists_tac `bb` >> simp[] >>
     qpat_x_assum `isPREFIX sb.cs_current_insts bb.bb_instructions`
       (strip_assume_tac o PURE_REWRITE_RULE[rich_listTheory.IS_PREFIX_APPEND]) >>
     qpat_x_assum `bb.bb_instructions = _` SUBST1_TAC >>
     asm_rewrite_tac[GSYM APPEND_ASSOC, rich_listTheory.DROP_LENGTH_APPEND] >>
     simp[rich_listTheory.IS_PREFIX_APPEND] >> qexists_tac `l` >> simp[]) >>
  `EVERY (\i. i.inst_opcode = ASSIGN) code` by
    (fs[EVERY_MEM] >> rpt strip_tac >> res_tac >> gvs[mk_inst_def]) >>
  `run_inst_seq_mem_ok code s` by
    (irule fragExecMemTheory.run_inst_seq_mem_ok_every >>
     fs[EVERY_MEM] >> rpt strip_tac >>
     simp[unitTransformDefsTheory.inst_mem_below_frontier_def, inst_dload_in_section_def,
          source_memory_write_ranges_def, source_memory_read_ranges_def]) >>
  `FILTER (\i. i.inst_opcode = GAS) code = []` by
    (simp[FILTER_EQ_NIL] >> fs[EVERY_MEM]) >>
  `gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn)
    (MAP (\i. (func.fn_name,i.inst_id) IN explicit)
      (FILTER (\i. i.inst_opcode = GAS) code))
    (OK (q with vs_inst_idx := s.vs_inst_idx + LENGTH code),G',tn')` by
    (irule run_inst_seq_gas_origin_ptr_path >> simp[] >>
     fs[EVERY_MEM, is_terminator_def] >> rpt strip_tac >>
     fs[EVERY_APPEND, EVERY_MEM, unitTransformDefsTheory.dalloca_no_wrap_def] >>
     metis_tac[]) >>
  `LENGTH sb.cs_current_insts = s.vs_inst_idx + LENGTH code` by simp[] >>
  pop_assum SUBST1_TAC >>
  qpat_x_assum `FILTER _ code = []` (fn th =>
    qpat_assum `gas_origin_ptr_path F _ _ _ _`
      (ACCEPT_TAC o PURE_REWRITE_RULE[th, MAP]))
QED

Theorem ifexp_assign_seq_ghost_frame[local]:
  !code s q G tn.
    EVERY (\i. ?id src out. i = mk_inst id ASSIGN [src] [out] /\
      ~not_fresh_at protect out) code /\
    run_inst_seq code s = OK q /\
    local_ptrs_reserved cenv protect /\
    (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==>
      not_fresh_at protect x) /\
    (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==>
      not_fresh_at protect x) /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
    ghost_inv_at D lo d cenv cx ee G tn s /\
    ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
    sa.cs_next_var <= protect.cs_next_var ==>
    ?G' tn'. (!k. inst_seq_ptr F D lo ctx func PG G tn code
        (s with vs_inst_idx := k) G' tn') /\
      ghost_inv_at D lo d cenv cx ee G' tn' q /\
      ghost_kept_at lo cenv es sa G0 tn0 s0 G' tn' /\
      (!x. not_fresh_at protect x ==>
        FLOOKUP G' x = FLOOKUP G x /\
        op_taint tn' (Var x) = op_taint tn (Var x)) /\
      tn'.t_mem = tn.t_mem
Proof
  Induct >- simp[run_inst_seq_def, inst_seq_ptr_def] >>
  rpt gen_tac >> simp[run_inst_seq_def] >> strip_tac >> gvs[] >>
  Cases_on `eval_operand src s` >>
  fs[step_inst_base_opcode_eqs, exec_pure1_def, mk_inst_def] >>
  rename1 `eval_operand src s = SOME w` >>
  qabbrev_tac `u = update_var out w s` >>
  qabbrev_tac `i = mk_inst id ASSIGN [src] [out]` >>
  qabbrev_tac `Gu = step_prov PG G i u` >>
  qabbrev_tac `tu = step_taint i s u tn` >>
  `ghost_inv_at D lo d cenv cx ee Gu tu u` by
    (simp[Abbr `Gu`, Abbr `tu`, Abbr `i`, Abbr `u`] >>
     irule assign_ghost_inv_at >> fs[local_ptrs_reserved_def] >> metis_tac[]) >>
  `ghost_kept_at lo cenv es sa G0 tn0 s0 Gu tu` by
    (simp[Abbr `Gu`, Abbr `tu`, Abbr `i`, Abbr `u`] >>
     irule assign_ghost_kept_at >> simp[] >> metis_tac[not_fresh_at_mono]) >>
  `(ctx_has_dalloca ctx ==> allocas_below_fmp u)` by
    (strip_tac >> fs[Abbr `u`, allocas_below_fmp_def, update_var_def] >>
     first_assum ACCEPT_TAC) >>
  qpat_assum `!s q G tn. run_inst_seq code s = OK q /\ _ ==> _`
    (qspecl_then [`u`, `q`, `Gu`, `tu`] mp_tac) >>
  (impl_tac >- simp[]) >>
  disch_then (qx_choose_then `G'` (qx_choose_then `tn'` strip_assume_tac)) >>
  qexistsl_tac [`G'`, `tn'`] >>
  conj_tac
  >- (gen_tac >>
      `ptr_inst_ok D lo 0 ctx func G tn i (s with vs_inst_idx := k)` by
        (simp[Abbr `i`, ptr_inst_ok_def, access_ok_def, taint_ok_def, mk_inst_def,
           source_memory_write_ranges_def, source_memory_read_ranges_def] >>
         simp[GSYM mk_inst_def, step_inst_non_invoke] >>
         simp[mk_inst_def, step_inst_base_opcode_eqs, exec_pure1_def,
           comp_bind_def, comp_return_def, instIdxIndepTheory.eval_op_inst_idx,
           update_var_def, allocas_from_def, allocas_below_fmp_def] >>
         fs[ghost_inv_at_def, allocas_from_def, allocas_below_fmp_def] >>
         rpt strip_tac >> res_tac) >>
      simp[inst_seq_ptr_def, Abbr `i`, mk_inst_def, step_inst_base_opcode_eqs,
        exec_pure1_def, instIdxIndepTheory.eval_op_inst_idx] >>
      `update_var out w (s with vs_inst_idx := k) = u with vs_inst_idx := k` by
        simp[Abbr `u`, update_var_def] >>
      qpat_assum `!k. inst_seq_ptr F D lo ctx func PG Gu tu code _ G' tn'`
        (qspec_then `SUC k` mp_tac) >>
      simp[Abbr `Gu`, Abbr `tu`, ghostPcTransportPtrTheory.step_prov_inst_idx,
        ghostPcTransportPtrTheory.step_taint_inst_idx] >>
      fs[mk_inst_def]) >>
  `tu = tn with t_var := tn.t_var |+ (out,op_taint tn src)` by
    simp[Abbr `tu`, Abbr `u`, Abbr `i`, assign_taint] >>
  simp[] >> rpt strip_tac >>
  `x <> out` by metis_tac[] >>
  first_x_assum drule >>
  simp[Abbr `Gu`, Abbr `i`, assign_other_prov, op_taint_def, FLOOKUP_UPDATE]
QED

Theorem ifexp_merge_span_origin_ptr[local]:
  EVERY (\i. ?id src out. i = mk_inst id ASSIGN [src] [out] /\
    ~not_fresh_at protect out) code /\
  fn_has_code sm sn func /\ sn.cs_current_bb = sm.cs_current_bb /\
  sn.cs_current_insts = sm.cs_current_insts ++ code /\
  ~s.vs_halted /\ s.vs_current_bb = sm.cs_current_bb /\
  s.vs_inst_idx = LENGTH sm.cs_current_insts /\
  run_inst_seq code s = OK q /\
  local_ptrs_reserved cenv protect /\ sa.cs_next_var <= protect.cs_next_var /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==>
    not_fresh_at protect x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==>
    not_fresh_at protect x) /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
  (!H. ok H ==> ghost_inv_at (DF H) lo d cenv cx ee G tn s) ==>
  ?G' tn'. !H. ok H ==>
    gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG) (s,G,tn) []
      (OK (q with vs_inst_idx := LENGTH sn.cs_current_insts),G',tn') /\
    ghost_inv_at (DF H) lo d cenv cx ee G' tn'
      (q with vs_inst_idx := LENGTH sn.cs_current_insts) /\
    (ghost_sites_placed ctx G s ==> ghost_sites_placed ctx G' q) /\
    ghost_kept_at lo cenv es sa G0 tn0 s0 G' tn' /\
    (!x. not_fresh_at protect x ==>
      FLOOKUP G' x = FLOOKUP G x /\
      op_taint tn' (Var x) = op_taint tn (Var x)) /\
    tn'.t_mem = tn.t_mem
Proof
  strip_tac >> reverse (Cases_on `?H. ok H`)
  >- (qexistsl_tac [`G`,`tn`] >> fs[]) >>
  pop_assum (qx_choose_then `H0` assume_tac) >>
  `ghost_inv_at (DF H0) lo d cenv cx ee G tn s` by simp[] >>
  drule_all (Q.INST [`D` |-> `DF H0`] ifexp_assign_seq_ghost_frame) >>
  disch_then (qspecl_then [`func`,`PG`]
    (qx_choose_then `G'` (qx_choose_then `tn'` strip_assume_tac))) >>
  qexistsl_tac [`G'`,`tn'`] >> gen_tac >> strip_tac >>
  `ghost_inv_at (DF H) lo d cenv cx ee G tn s` by simp[] >>
  drule_all (Q.INST [`D` |-> `DF H`] ifexp_assign_seq_ghost_frame) >>
  disch_then (qspecl_then [`func`,`PG`]
    (qx_choose_then `GH` (qx_choose_then `tnH` strip_assume_tac))) >>
  `inst_seq_ptr F (DF H0) lo ctx func PG G tn code s G' tn'` by
    (qpat_assum `!k. inst_seq_ptr F (DF H0) lo ctx func PG G tn code _ G' tn'`
       (qspec_then `s.vs_inst_idx` (ACCEPT_TAC o SIMP_RULE (srw_ss()) []))) >>
  `inst_seq_ptr F (DF H) lo ctx func PG G tn code s GH tnH` by
    (qpat_assum `!k. inst_seq_ptr F (DF H) lo ctx func PG G tn code _ GH tnH`
       (qspec_then `s.vs_inst_idx` (ACCEPT_TAC o SIMP_RULE (srw_ss()) []))) >>
  `GH = G' /\ tnH = tn'` by
    metis_tac[inst_seq_ptr_ghost_unique] >>
  `ghost_sites_placed ctx G s ==> ghost_sites_placed ctx G' q` by
    (strip_tac >>
     irule inst_seq_ptr_ghost_sites_placed >>
     qexistsl_tac [`DF H`,`G`,`PG`,`code`,`func`,`lo`,`F`,`s`,`tn`,`tn'`] >>
     simp[] >> fs[EVERY_MEM] >> rpt conj_tac
     >~ [`alloca_inv s \/ _`] >- (disj2_tac >> rpt strip_tac >> res_tac >> gvs[mk_inst_def]) >>
     rpt strip_tac >> res_tac >> gvs[mk_inst_def, is_terminator_def]) >>
  gvs[ghostPcTransportPtrTheory.ghost_inv_at_inst_idx] >>
  `gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG) (s,G,tn) []
      (OK (q with vs_inst_idx := LENGTH sn.cs_current_insts),G',tn')`
    suffices_by simp[] >>
  irule (Q.INST [`sa` |-> `sm`, `sb` |-> `sn`, `code` |-> `code`]
    ifexp_assign_seq_origin_ptr) >> simp[] >>
  fs[EVERY_MEM] >> rpt strip_tac >> res_tac >> metis_tac[]
QED

Theorem ifexp_merge_jump_origin_ptr[local]:
  EVERY (\i. ?id src out. i = mk_inst id ASSIGN [src] [out] /\
    ~not_fresh_at protect out) code /\
  fn_has_code sm sn func /\ sn.cs_current_bb = sm.cs_current_bb /\
  sn.cs_current_insts = sm.cs_current_insts ++ code /\
  emit_inst JMP [Label lbl] [] sn = ((),sj) /\ fn_has_code sn sj func /\
  ~s.vs_halted /\ s.vs_current_bb = sm.cs_current_bb /\
  s.vs_inst_idx = LENGTH sm.cs_current_insts /\
  run_inst_seq code s = OK q /\ (q with vs_vars := s.vs_vars) = s /\
  local_ptrs_reserved cenv protect /\ sa.cs_next_var <= protect.cs_next_var /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==>
    not_fresh_at protect x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==>
    not_fresh_at protect x) /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
  (!H. ok H ==> ghost_inv_at (DF H) lo d cenv cx ee G tn s) ==>
  ?G' tn'. !H. ok H ==>
    gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG) (s,G,tn) []
      (OK (jump_to lbl q),G',tn') /\
    ghost_inv_at (DF H) lo d cenv cx ee G' tn' (jump_to lbl q) /\
    (ghost_sites_placed ctx G s ==> ghost_sites_placed ctx G' (jump_to lbl q)) /\
    ghost_kept_at lo cenv es sa G0 tn0 s0 G' tn' /\
    (!x. not_fresh_at protect x ==>
      FLOOKUP G' x = FLOOKUP G x /\
      op_taint tn' (Var x) = op_taint tn (Var x)) /\
    tn'.t_mem = tn.t_mem
Proof
  strip_tac >>
  drule_all (Q.INST [`ok` |-> `ok`, `DF` |-> `DF`]
    ifexp_merge_span_origin_ptr) >>
  disch_then (qspecl_then [`explicit`,`PG`] strip_assume_tac) >>
  qexistsl_tac [`G'`,`tn'`] >> gen_tac >> strip_tac >>
  qpat_assum `!H. ok H ==> _` drule >> strip_tac >>
  qabbrev_tac `r = q with vs_inst_idx := LENGTH sn.cs_current_insts` >>
  `r.vs_current_bb = sn.cs_current_bb /\ ~r.vs_halted /\
   (ctx_has_dalloca ctx ==> allocas_below_fmp r) /\
   r.vs_inst_idx = LENGTH sn.cs_current_insts` by
    (`q = s with vs_vars := q.vs_vars` by
       (qpat_assum `(q with vs_vars := _) = s`
          (mp_tac o AP_TERM ``\s:venom_state. s with vs_vars := q.vs_vars``) >>
        simp[]) >>
     simp[Abbr `r`] >> pop_assum SUBST1_TAC >>
     fs[allocas_below_fmp_def] >> rpt strip_tac >> res_tac) >>
  `allocas_from lo r` by fs[ghost_inv_at_def] >>
  `gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG)
     (r,G',tn') [] (OK (jump_to lbl r),G',tn')` by
    (irule emit_jmp_origin_ptr >> simp[] >> qexistsl_tac [`sn`,`sj`] >> simp[]) >>
  `jump_to lbl r = jump_to lbl q` by simp[NoAsms, Abbr `r`, jump_to_def] >>
  `gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG)
     (s,G,tn) [] (OK (jump_to lbl q),G',tn')` by
    (qpat_assum `gas_origin_ptr_path F _ (s,G,tn) [] _`
       (mp_then Any mp_tac gas_origin_ptr_path_append) >> simp[] >>
     disch_then (drule o SIMP_RULE (srw_ss()) []) >> simp[]) >>
  `ee with gas_obs := ee.gas_obs = ee` by simp[evaluation_state_component_equality] >>
  simp[] >>
  mp_tac (Q.INST [`gs` |-> `ee.gas_obs`, `es` |-> `ee`,
    `l` |-> `lbl`, `s` |-> `r`, `G` |-> `G'`, `tn` |-> `tn'`,
    `D` |-> `DF H`] ghost_inv_at_jump_to) >> simp[]
QED

Theorem ifexp_selected_merge_origin_ptr[local]:
  LENGTH rs = LENGTH ts /\ merge_else_edge rs ts s13 = (vs,s13a) /\
  sy.cs_next_var <= s13.cs_next_var /\
  (if sel then
     if is_word_type t then sjmp = sy else fresh_label "then_merge" sy = (tx,sjmp)
   else sy = s13 /\ sjmp = s13a) /\
  emit_inst JMP [Label (if sel then tx else xl)] [] sjmp = ((),sz) /\
  fn_has_code sy sjmp func /\ fn_has_code sjmp sz func /\
  (if is_word_type t then tx = xl
   else ?sm sm' sm''. sm.cs_current_bb = tx /\ sm.cs_current_insts = [] /\
     merge_then_edge vs rs sm = ((),sm') /\
     emit_inst JMP [Label xl] [] sm' = ((),sm'') /\
     fn_has_code sm sm' func /\ fn_has_code sm' sm'' func) /\
  ~p.vs_halted /\ p.vs_current_bb = sy.cs_current_bb /\
  p.vs_inst_idx = LENGTH sy.cs_current_insts /\
  EVERY (\r. IS_SOME (eval_operand r p)) (if sel then rs else ts) /\
  local_ptrs_reserved cenv sy /\ sa.cs_next_var <= sy.cs_next_var /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sy x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sy x) /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp p) /\
  ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
  (!H. ok H ==> ghost_inv_at (DF H) lo d cenv cx ee G tn p) ==>
  ?q G' tn'.
    (q with vs_vars := p.vs_vars) = p /\
    (!x. not_fresh_at sy x ==> lookup_var x q = lookup_var x p) /\
    (~is_word_type t ==> EVERY (\r. IS_SOME (eval_operand r q)) (merged_refs rs vs)) /\
    !H. ok H ==>
      gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG) (p,G,tn) []
        (OK (jump_to xl (if sel /\ ~is_word_type t then jump_to tx q else q)),G',tn') /\
      ghost_inv_at (DF H) lo d cenv cx ee G' tn'
        (jump_to xl (if sel /\ ~is_word_type t then jump_to tx q else q)) /\
      (ghost_sites_placed ctx G p ==>
       ghost_sites_placed ctx G' (jump_to xl (if sel /\ ~is_word_type t then jump_to tx q else q))) /\
      ghost_kept_at lo cenv es sa G0 tn0 s0 G' tn' /\
      (!x. not_fresh_at sy x ==>
        FLOOKUP G' x = FLOOKUP G x /\
        op_taint tn' (Var x) = op_taint tn (Var x)) /\
      tn'.t_mem = tn.t_mem
Proof
  strip_tac >>
  `!lbl r D G' tn'. ghost_inv_at D lo d cenv cx ee G' tn' (jump_to lbl r) <=>
     ghost_inv_at D lo d cenv cx ee G' tn' r` by
    (rpt gen_tac >>
     mp_tac (Q.INST [`gs` |-> `ee.gas_obs`, `es` |-> `ee`,
       `l` |-> `lbl`, `s` |-> `r`, `G` |-> `G'`, `tn` |-> `tn'`]
       ghost_inv_at_jump_to) >>
     simp[evaluation_state_component_equality]) >>
  reverse (Cases_on `sel`) >> fs[]
  >- (gvs[] >> drule_all (Q.INST [`u` |-> `p`] ifexp_else_merge_raw) >>
      disch_then (qx_choose_then `q` strip_assume_tac) >>
      mp_tac (Q.INST [`ok` |-> `ok`, `DF` |-> `DF`,
        `q` |-> `q`, `s` |-> `p`, `sm` |-> `s13`, `sn` |-> `s13a`,
        `protect` |-> `s13`, `sj` |-> `sz`, `lbl` |-> `xl`,
        `code` |-> `emitted_insts s13 s13a`] ifexp_merge_jump_origin_ptr) >>
      impl_tac >- simp[] >> strip_tac >>
      qexistsl_tac [`q`,`G'`,`tn'`] >> simp[] >> gen_tac >> strip_tac >>
      qpat_assum `!H. ok H ==> gas_origin_ptr_path F _ _ _ _ /\ _` drule >>
      strip_tac >> simp[] >>
      conj_tac
      >- (qpat_assum `!lbl r D G' tn'. ghost_inv_at _ _ _ _ _ _ _ _ _ <=> _`
            (qspecl_then [`xl`,`q`,`DF H`,`G'`,`tn'`] (irule o iffLR)) >>
          qexists_tac `xl` >> first_assum ACCEPT_TAC) >>
      fs[]) >>
  Cases_on `is_word_type t` >> fs[]
  >- (gvs[] >> qexistsl_tac [`p`,`G`,`tn`] >> simp[] >> gen_tac >> strip_tac >>
      qpat_assum `!H. ok H ==> ghost_inv_at _ _ _ _ _ _ _ _ _` drule >>
      strip_tac >> simp[] >>
      `allocas_from lo p` by fs[ghost_inv_at_def] >>
      irule emit_jmp_origin_ptr >> simp[] >> qexistsl_tac [`sjmp`,`sz`] >> simp[]) >>
  drule fresh_label_props >> strip_tac >>
  `!H. ok H ==> gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG)
       (p,G,tn) [] (OK (jump_to tx p),G,tn)` by
    (gen_tac >> strip_tac >>
     qpat_assum `!H. ok H ==> ghost_inv_at _ _ _ _ _ _ _ _ _` drule >>
     strip_tac >> `allocas_from lo p` by fs[ghost_inv_at_def] >>
     irule emit_jmp_origin_ptr >> simp[] >> qexistsl_tac [`sjmp`,`sz`] >> simp[]) >>
  `!H. ok H ==> ghost_inv_at (DF H) lo d cenv cx ee G tn (jump_to tx p)` by
    simp[] >>
  drule_all ifexp_else_merge_vars >> strip_tac >>
  `!x. MEM (SOME x) vs ==> ~not_fresh_at sy x` by
    metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  `EVERY (\r. IS_SOME (eval_operand r (jump_to tx p))) rs` by
    simp[typedMemoryCopyTheory.typed_copy_eval_operand_jump] >>
  drule_all (Q.INST [`protect` |-> `sy`, `u` |-> `jump_to tx p`]
    ifexp_then_merge_raw) >>
  disch_then (qx_choose_then `qj` strip_assume_tac) >>
  `~(jump_to tx p).vs_halted /\ (jump_to tx p).vs_current_bb = sm.cs_current_bb /\
   (jump_to tx p).vs_inst_idx = LENGTH sm.cs_current_insts /\
   (ctx_has_dalloca ctx ==> allocas_below_fmp (jump_to tx p))` by
    (simp[allocas_below_fmp_def, jump_to_def] >> fs[allocas_below_fmp_def] >>
     rpt strip_tac >> res_tac) >>
  drule_all (Q.INST [`ok` |-> `ok`, `DF` |-> `DF`, `q` |-> `qj`,
    `s` |-> `jump_to tx p`, `protect` |-> `sy`, `sm` |-> `sm`,
    `sn` |-> `sm'`, `sj` |-> `sm''`, `lbl` |-> `xl`]
    ifexp_merge_jump_origin_ptr) >>
  disch_then (qspecl_then [`explicit`,`PG`] strip_assume_tac) >>
  qabbrev_tac `q = p with vs_vars := qj.vs_vars` >>
  `qj = jump_to tx q` by
    (qpat_assum `(qj with vs_vars := _) = jump_to tx p`
       (mp_tac o AP_TERM ``\s:venom_state. s with vs_vars := qj.vs_vars``) >>
     simp[Abbr `q`, jump_to_def]) >>
  qexistsl_tac [`q`,`G'`,`tn'`] >>
  conj_tac >- simp[Abbr `q`] >>
  qpat_x_assum `qj = jump_to tx q` SUBST_ALL_TAC >>
  conj_tac
  >- (qpat_assum `!x. not_fresh_at sy x ==> lookup_var x (jump_to tx q) = _` mp_tac >>
      simp[NoAsms, lookup_var_def, jump_to_def]) >>
  conj_tac
  >- (qpat_assum `EVERY _ (merged_refs rs vs)` mp_tac >>
      simp[NoAsms, typedMemoryCopyTheory.typed_copy_eval_operand_jump]) >>
  gen_tac >> strip_tac >>
  qpat_assum `!H. ok H ==> gas_origin_ptr_path F _ (p,G,tn) [] _` drule >>
  qpat_assum `!H. ok H ==> gas_origin_ptr_path F _ _ [] _ /\ _` drule >>
  strip_tac >> strip_tac >>
  qpat_assum `!lbl r D G' tn'. ghost_inv_at _ _ _ _ _ _ _ _ _ <=> _`
    (fn th => qpat_assum `ghost_inv_at _ _ _ _ _ _ _ _ (jump_to xl (jump_to tx q))`
      (assume_tac o REWRITE_RULE [th])) >>
  fs[ghost_sites_placed_jump_to] >>
  qpat_assum `gas_origin_ptr_path F _ (p,G,tn) [] _`
    (mp_then Any mp_tac gas_origin_ptr_path_append) >>
  simp[] >> disch_then (drule o SIMP_RULE (srw_ss()) []) >> simp[]
QED

Theorem ifexp_arm_result_assign[local]:
  ~u.vs_halted /\ u.vs_current_bb = sd.cs_current_bb /\
  u.vs_inst_idx = LENGTH sd.cs_current_insts /\
  eval_operand op u = SOME w /\ allocas_from lo u /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp u) /\
  emit_inst ASSIGN [op] [rv] sd = ((),sy) /\ fn_has_code sd sy func ==>
  gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (u,G,tn) []
    (OK (update_var rv w u with vs_inst_idx := LENGTH sy.cs_current_insts),
     step_prov PG G (mk_inst sd.cs_next_id ASSIGN [op] [rv]) (update_var rv w u),
     step_taint (mk_inst sd.cs_next_id ASSIGN [op] [rv]) u (update_var rv w u) tn)
Proof
  strip_tac >>
  qabbrev_tac `i0 = mk_inst sd.cs_next_id ASSIGN [op] [rv]` >>
  qabbrev_tac `u1 = update_var rv w u` >>
  qabbrev_tac `k = LENGTH sy.cs_current_insts` >>
  `sy.cs_blocks = sd.cs_blocks /\ sy.cs_current_bb = sd.cs_current_bb /\
   sy.cs_current_insts = sd.cs_current_insts ++ [i0]` by
    (simp[Abbr `i0`] >> metis_tac[emit_inst_extends]) >>
  drule_all fn_has_code_same_block >> strip_tac >>
  `get_instruction bb u.vs_inst_idx = SOME i0` by
    (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  `step_inst_base i0 u = OK u1` by
    simp[Abbr `i0`, Abbr `u1`, mk_inst_def, step_inst_base_opcode_eqs,
         exec_pure1_def, comp_bind_def, comp_return_def] >>
  `ptr_inst_ok D lo 0 ctx func G tn i0 u` by
    (simp[Abbr `i0`, ptr_inst_ok_def, access_ok_def, taint_ok_def, mk_inst_def,
          source_memory_write_ranges_def, source_memory_read_ranges_def] >>
     simp[GSYM mk_inst_def, step_inst_non_invoke] >>
     simp[mk_inst_def, step_inst_base_opcode_eqs, exec_pure1_def,
          comp_bind_def, comp_return_def, update_var_def, allocas_from_def, Abbr `u1`]) >>
  `inst_mem_below_frontier i0 u` by
    (irule below_frontier_no_ranges >> simp[Abbr `i0`, mk_inst_def]) >>
  `inst_dload_in_section i0 u` by
    simp[Abbr `i0`, inst_dload_in_section_def, mk_inst_def] >>
  `gas_origin_ptr_edge F (D,lo,explicit,ctx,func,PG) (u,G,tn) []
     (OK (u1 with vs_inst_idx := k), step_prov PG G i0 u1,
      step_taint i0 u u1 tn)` by
    (`~is_terminator i0.inst_opcode /\ i0.inst_opcode <> INVOKE /\
      i0.inst_opcode <> GAS` by simp[Abbr `i0`, mk_inst_def, is_terminator_def] >>
     `lookup_block u.vs_current_bb func.fn_blocks = SOME bb` by simp[] >>
     mp_tac (Q.INST [`s` |-> `u`, `i` |-> `i0`, `u` |-> `u1`]
               straight_line_origin_ptr_edge) >>
     impl_tac >-
       simp[Abbr `i0`, unitTransformDefsTheory.dalloca_no_wrap_def, mk_inst_def] >>
     simp[Abbr `k`, ADD1]) >>
  drule (cj 2 gas_origin_ptr_path_rules) >> simp[Abbr `k`] >>
  disch_then irule >> irule (cj 1 gas_origin_ptr_path_rules) >>
  simp[Abbr `u1`, update_var_def]
QED

Theorem ifexp_arm_kept:
  stmt_state_rel H ctx func cenv cx es s0 /\
  local_ptrs_reserved cenv sa /\
  expr_post H ctx func cenv cx c es sa s1 s0 es1 v1 cop tt /\
  MAP FDOM es.scopes = MAP FDOM es1.scopes /\
  sa.cs_next_var <= sc.cs_next_var /\ sa.cs_next_id <= sc.cs_next_id /\
  ghost_kept_at lo cenv es sa G0 tn0 s0 G1 tn1 /\
  ghost_kept_at lo cenv es1 sc G1 tn1 (jump_to lbl tt) G tn ==>
  ghost_kept_at lo cenv es sa G0 tn0 s0 G tn
Proof
  strip_tac >>
  `local_ptrs_rel func cenv es.scopes s0` by
    fs[stmt_state_rel_def, state_rel_def] >>
  `(!x w. not_fresh_at sa x /\ lookup_var x s0 = SOME w ==>
          lookup_var x (jump_to lbl tt) = SOME w) /\
   (!aid b. FLOOKUP s0.vs_allocas aid = SOME b ==>
            FLOOKUP (jump_to lbl tt).vs_allocas aid = SOME b)` by
    fs[expr_post_def, jump_to_def, lookup_var_def] >>
  `!n b sz. local_region cenv es.scopes s0 n b sz <=>
            local_region cenv es1.scopes (jump_to lbl tt) n b sz` by
    (qx_genl_tac [`n0`, `b0`, `z0`] >> eq_tac >> strip_tac
     >- (qspecl_then [`cenv`, `es.scopes`, `sa`, `es1.scopes`, `s0`,
                      `jump_to lbl tt`, `n0`, `b0`, `z0`] mp_tac
           local_region_frame_fwd >>
         asm_simp_tac std_ss [])
     >- (qspecl_then [`func`, `cenv`, `es.scopes`, `s0`, `sa`, `es1.scopes`,
                      `jump_to lbl tt`, `n0`, `b0`, `z0`] mp_tac
           local_region_frame >>
         asm_simp_tac std_ss [])) >>
  qpat_x_assum `ghost_kept_at lo cenv es sa G0 tn0 s0 G1 tn1` mp_tac >>
  qpat_x_assum `ghost_kept_at lo cenv es1 sc G1 tn1 (jump_to lbl tt) G tn`
    mp_tac >>
  qpat_x_assum `!n b sz. local_region _ _ s0 _ _ _ <=> _` mp_tac >>
  qpat_x_assum `!aid b. FLOOKUP s0.vs_allocas aid = SOME b ==> _` mp_tac >>
  qpat_x_assum `sa.cs_next_var <= sc.cs_next_var` mp_tac >>
  qpat_x_assum `sa.cs_next_id <= sc.cs_next_id` mp_tac >>
  POP_ASSUM_LIST (K all_tac) >>
  qabbrev_tac `t1 = jump_to lbl tt` >>
  simp[ghost_kept_at_def] >> rpt strip_tac
  >- (`not_fresh_at sc x` by metis_tac[not_fresh_at_mono] >>
      res_tac >> gvs[])
  >- (`not_fresh_at sc x` by metis_tac[not_fresh_at_mono] >>
      res_tac >> gvs[])
  >- (`aid < sc.cs_next_id` by decide_tac >>
      `FLOOKUP t1.vs_allocas aid = SOME (off,sz)` by metis_tac[] >>
      `i IN tn1.t_mem` by
        (qpat_x_assum `!aid off sz i. FLOOKUP t1.vs_allocas aid = _ /\ _ ==> _`
           irule >> metis_tac[]) >>
      qpat_x_assum `!aid off sz i. FLOOKUP s0.vs_allocas aid = _ /\ _ ==> _`
        irule >> metis_tac[]) >>
  metis_tac[]
QED

Theorem ifexp_result_merge_origin_ptr:
  LENGTH rs = LENGTH ts /\ merge_else_edge rs ts s13 = (vs,s13a) /\
  sy.cs_next_var <= s13.cs_next_var /\
  (if sel then
     if is_word_type t then sjmp = sy else fresh_label "then_merge" sy = (tx,sjmp)
   else sy = s13 /\ sjmp = s13a) /\
  emit_inst JMP [Label (if sel then tx else xl)] [] sjmp = ((),sz) /\
  fn_has_code sy sjmp func /\ fn_has_code sjmp sz func /\
  (if is_word_type t then tx = xl
   else ?sm sm' sm''. sm.cs_current_bb = tx /\ sm.cs_current_insts = [] /\
     merge_then_edge vs rs sm = ((),sm') /\
     emit_inst JMP [Label xl] [] sm' = ((),sm'') /\
     fn_has_code sm sm' func /\ fn_has_code sm' sm'' func) /\
  ~u.vs_halted /\ u.vs_current_bb = sd.cs_current_bb /\
  u.vs_inst_idx = LENGTH sd.cs_current_insts /\
  emit_inst ASSIGN [op] [rv] sd = ((),sy) /\ fn_has_code sd sy func /\
  eval_operand op u = SOME w /\
  EVERY (\r. IS_SOME (eval_operand r u)) (if sel then rs else ts) /\
  local_ptrs_reserved cenv sa /\ sa.cs_next_var <= sy.cs_next_var /\
  (!x. not_fresh_at sa x ==> x <> rv) /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp u) /\
  ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
  (!H. ok H ==> ghost_inv_at (DF H) lo d cenv cx ee G tn u) ==>
  ?q G' tn'.
    (q with vs_vars := (update_var rv w u).vs_vars) =
      (update_var rv w u with vs_inst_idx := LENGTH sy.cs_current_insts) /\
    (!x. not_fresh_at sy x ==> lookup_var x q = lookup_var x (update_var rv w u)) /\
    (~is_word_type t ==> EVERY (\r. IS_SOME (eval_operand r q)) (merged_refs rs vs)) /\
    !H. ok H ==>
      gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG) (u,G,tn) []
        (OK (jump_to xl (if sel /\ ~is_word_type t then jump_to tx q else q)),G',tn') /\
      ghost_inv_at (DF H) lo d cenv cx ee G' tn'
        (jump_to xl (if sel /\ ~is_word_type t then jump_to tx q else q)) /\
      (ghost_sites_placed ctx G u ==>
       ghost_sites_placed ctx G' (jump_to xl (if sel /\ ~is_word_type t then jump_to tx q else q))) /\
      ghost_kept_at lo cenv es sa G0 tn0 s0 G' tn' /\
      (!x. not_fresh_at sy x ==>
        FLOOKUP G' x = FLOOKUP (step_prov PG G (mk_inst sd.cs_next_id ASSIGN [op] [rv])
          (update_var rv w u)) x /\
        op_taint tn' (Var x) =
          op_taint (step_taint (mk_inst sd.cs_next_id ASSIGN [op] [rv])
            u (update_var rv w u) tn) (Var x)) /\
      tn'.t_mem = tn.t_mem
Proof
  strip_tac >>
  qabbrev_tac `p = update_var rv w u with vs_inst_idx := LENGTH sy.cs_current_insts` >>
  qabbrev_tac `i = mk_inst sd.cs_next_id ASSIGN [op] [rv]` >>
  qabbrev_tac `Ga = step_prov PG G i (update_var rv w u)` >>
  qabbrev_tac `ta = step_taint i u (update_var rv w u) tn` >>
  `(!H. ok H ==> gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG)
      (u,G,tn) [] (OK p,Ga,ta)) /\
   (!H. ok H ==> ghost_inv_at (DF H) lo d cenv cx ee Ga ta p)` by
    (conj_tac >> gen_tac >> strip_tac >>
     qpat_assum `!H. ok H ==> ghost_inv_at _ _ _ _ _ _ _ _ u` drule >>
     strip_tac >> simp[Abbr `p`, Abbr `Ga`, Abbr `ta`, Abbr `i`]
     >- (irule ifexp_arm_result_assign >> simp[] >>
         `allocas_from lo u` by fs[ghost_inv_at_def] >>
         qexistsl_tac [`sd`,`sy`] >> simp[]) >>
     simp[ghostPcTransportPtrTheory.ghost_inv_at_inst_idx] >>
     irule assign_ghost_inv_at >> fs[local_ptrs_reserved_def] >> metis_tac[]) >>
  `ghost_kept_at lo cenv es sa G0 tn0 s0 Ga ta /\ ta.t_mem = tn.t_mem` by
    (simp[Abbr `Ga`, Abbr `ta`, Abbr `i`] >> conj_tac
     >- (irule assign_ghost_kept_at >> simp[] >> metis_tac[]) >>
     simp[assign_taint]) >>
  `~p.vs_halted /\ p.vs_current_bb = sy.cs_current_bb /\
   p.vs_inst_idx = LENGTH sy.cs_current_insts /\
   (ctx_has_dalloca ctx ==> allocas_below_fmp p)` by
    (`sy.cs_current_bb = sd.cs_current_bb` by metis_tac[emit_inst_extends] >>
     simp[Abbr `p`, update_var_def, allocas_below_fmp_def] >>
     fs[allocas_below_fmp_def] >> rpt strip_tac >> res_tac) >>
  `local_ptrs_reserved cenv sy /\
   (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sy x) /\
   (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sy x)` by
    metis_tac[local_ptrs_reserved_next_var, not_fresh_at_mono] >>
  `EVERY (\r. IS_SOME (eval_operand r p)) (if sel then rs else ts)` by
    (simp[Abbr `p`, instIdxIndepTheory.eval_op_inst_idx] >>
     fs[EVERY_MEM, slot_copy_operand_update] >> gen_tac >> strip_tac >>
     IF_CASES_TAC >> simp[]) >>
  mp_tac (Q.INST [`ok` |-> `ok`, `DF` |-> `DF`, `G` |-> `Ga`, `tn` |-> `ta`]
    ifexp_selected_merge_origin_ptr) >>
  impl_tac >- simp[] >> strip_tac >>
  qexistsl_tac [`q`,`G'`,`tn'`] >>
  conj_tac
  >- (qpat_assum `(q with vs_vars := _) = p` mp_tac >>
      simp[NoAsms, Abbr `p`, update_var_def]) >>
  conj_tac
  >- (qpat_assum `!x. not_fresh_at sy x ==> lookup_var x q = _` mp_tac >>
      simp[NoAsms, Abbr `p`, update_var_def, lookup_var_def]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  gen_tac >> strip_tac >>
  qpat_assum `!H. ok H ==> gas_origin_ptr_path F _ (p,Ga,ta) [] _ /\ _` drule >>
  qpat_assum `!H. ok H ==> gas_origin_ptr_path F _ (u,G,tn) [] _` drule >>
  strip_tac >> strip_tac >>
  `ghost_sites_placed ctx G u ==> ghost_sites_placed ctx Ga p` by
    (strip_tac >> simp[Abbr `p`, Abbr `Ga`] >>
     irule ghost_sites_placed_step_base_no_alloca >>
     simp[Abbr `i`, mk_inst_def] >> qexists_tac `u` >>
     simp[step_inst_base_opcode_eqs, LET_THM]) >>
  simp[] >>
  qpat_assum `gas_origin_ptr_path F _ (u,G,tn) [] _`
    (mp_then Any mp_tac gas_origin_ptr_path_append) >>
  simp[] >> disch_then (drule o SIMP_RULE (srw_ss()) []) >> simp[]
QED

(* A nonword arm retains both its placement and place pointer; the root
   is pure only when the selected arm is. *)
Theorem ifexp_arm_finish_full:
  (* the root's premises *)
  stmt_state_rel H ctx func cenv cx es s0 /\ return_buf_frame d cenv sa s0 /\
  alloca_history func s0 /\ ghost_inv_at D lo d cenv cx es G0 tn0 s0 /\
  local_ptrs_reserved cenv sa /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  fn_inst_ids_distinct func /\ (ctx_has_dalloca ctx ==> allocas_below_fmp u) /\ dead_lo_ok H D lo cenv cx /\
  (* the condition's posts at tt *)
  expr_post H ctx func cenv cx c es sa s1 s0 es1 v1 cop tt /\
  s0.vs_alloca_next <= tt.vs_alloca_next /\
  ghost_kept_at lo cenv es sa G0 tn0 s0 G1 tn1 /\
  MAP FDOM es.scopes = MAP FDOM es1.scopes /\
  (* the selected arm's posts at u, from the jump to its block *)
  stmt_state_rel H ctx func cenv cx es1 (jump_to lbl tt) /\
  read_result cx tv ee = (INL v,ee) /\
  MAP FDOM es1.scopes = MAP FDOM ee.scopes /\
  expr_post H ctx func cenv cx e es1 sc sd (jump_to lbl tt) ee v op u /\
  (~is_word_type t ==>
   vv_at cenv cx t sc sd ee tv (LocatedValue t (mk_ptr op LocMemory)) u) /\
  (~is_word_type t ==>
   vv_place_ptr cenv cx ee u tv (LocatedValue t (mk_ptr op LocMemory))) /\
  (~expr_has_effect (IfExp t c a b) ==> ~expr_has_effect e) /\
  expr_store_bound cx t v op u /\
  u.vs_current_bb = sd.cs_current_bb /\
  u.vs_inst_idx = LENGTH sd.cs_current_insts /\ ~u.vs_halted /\
  alloca_history func u /\ tt.vs_alloca_next <= u.vs_alloca_next /\
  ghost_inv_at D lo d cenv cx ee G tn u /\
  ptr_val_ok cx t v op G tn u /\
  (~is_word_type t ==>
   !e'. lowered_value_type cenv e' = t ==> ptr_buf_ok cenv e' op G u) /\
  (~is_word_type t ==>
   !rt w. evaluate_type (get_tenv cx) t = SOME rt /\
          eval_operand op u = SOME w ==>
          type_memory_size rt = 0 \/
          w2n w + type_memory_size rt <= u.vs_alloca_next) /\
  ghost_kept_at lo cenv es1 sc G1 tn1 (jump_to lbl tt) G tn /\
  (* the layout *)
  expr_type e = t /\ post_value_type cenv e = t /\
  (!x. not_fresh_at sa x ==> x <> rv) /\
  sa.cs_next_var <= s1.cs_next_var /\ s1.cs_next_var <= sc.cs_next_var /\
  sa.cs_next_id <= s1.cs_next_id /\ s1.cs_next_id <= sc.cs_next_id /\
  sd.cs_next_id <= sb.cs_next_id /\
  sb.cs_current_bb = xl /\ sb.cs_current_insts = [] /\
  emit_inst ASSIGN [op] [rv] sd = ((),sy) /\
  emit_inst JMP [Label xl] [] sy = ((),sz) /\
  fn_has_code sd sy func /\ fn_has_code sy sz func ==>
  ?w. eval_operand op u = SOME w /\
  ?z Gz tf.
    (z = jump_to xl (update_var rv w u with
           vs_inst_idx := LENGTH sy.cs_current_insts) /\
     Gz = step_prov PG G (mk_inst sd.cs_next_id ASSIGN [op] [rv])
            (update_var rv w u) /\
     tf = step_taint (mk_inst sd.cs_next_id ASSIGN [op] [rv]) u
            (update_var rv w u) tn) /\
    gas_origin_ptr_path F (D, lo, explicit, ctx, func, PG)
      (u, G, tn) [] (OK z, Gz, tf) /\
    vv_post H ctx func cenv cx (IfExp t c a b) es sa sb s0 ee tv
      (if is_word_type t then StackValue t (Var rv)
       else LocatedValue t (mk_ptr (Var rv) LocMemory)) z /\
    vv_store_bound cx (expr_type (IfExp t c a b))
      (lowered_value_type cenv (IfExp t c a b)) ee tv
      (if is_word_type t then StackValue t (Var rv)
       else LocatedValue t (mk_ptr (Var rv) LocMemory)) z /\
    z.vs_current_bb = sb.cs_current_bb /\
    z.vs_inst_idx = LENGTH sb.cs_current_insts /\
    alloca_history func z /\ s0.vs_alloca_next <= z.vs_alloca_next /\
    ghost_inv_at D lo d cenv cx ee Gz tf z /\
    ptr_vv_ok cx (post_value_type cenv (IfExp t c a b)) tv
      (if is_word_type t then StackValue t (Var rv)
       else LocatedValue t (mk_ptr (Var rv) LocMemory)) ee Gz tf z /\
    (~is_word_type t ==> ptr_buf_ok cenv (IfExp t c a b) (Var rv) Gz z) /\
    ghost_kept_at lo cenv es sa G0 tn0 s0 Gz tf
Proof
  strip_tac >>
  `?w. eval_operand op u = SOME w` by fs[expr_post_def, expr_val_rel_def] >>
  qexists_tac `w` >> conj_tac >- first_assum ACCEPT_TAC >>
  `allocas_from lo u` by fs[ghost_inv_at_def] >>
  `(!name x sz. FLOOKUP cenv.ce_vars name = SOME (PtrVar (Var x) sz) ==> x <> rv) /\
   (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> x <> rv) /\
   (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> x <> rv) /\
   (!x. lo <> 0 /\ cenv.ce_imm_alloca = SOME (Var x) ==> x <> rv)` by
    (fs[local_ptrs_reserved_def] >> metis_tac[]) >>
  qabbrev_tac `i0 = mk_inst sd.cs_next_id ASSIGN [op] [rv]` >>
  qabbrev_tac `u1 = update_var rv w u` >>
  qabbrev_tac `k = LENGTH sy.cs_current_insts` >>
  `u1.vs_allocas = u.vs_allocas /\ u1.vs_current_bb = u.vs_current_bb /\
   u1.vs_inst_idx = u.vs_inst_idx /\ ~u1.vs_halted /\
   u1.vs_alloca_next = u.vs_alloca_next /\ lookup_var rv u1 = SOME w` by
    simp[Abbr `u1`, update_var_def, lookup_var_def, FLOOKUP_UPDATE] >>
  `gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (u,G,tn) []
     (OK (u1 with vs_inst_idx := k), step_prov PG G i0 u1,
      step_taint i0 u u1 tn)` by
    (simp[Abbr `u1`, Abbr `i0`, Abbr `k`] >>
     irule ifexp_arm_result_assign >> simp[] >>
     qexistsl_tac [`sd`,`sy`] >> simp[]) >>
  `sy.cs_current_bb = sd.cs_current_bb` by metis_tac[emit_inst_extends] >>
  `gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
     (u1 with vs_inst_idx := k, step_prov PG G i0 u1, step_taint i0 u u1 tn) []
     (OK (jump_to xl (u1 with vs_inst_idx := k)), step_prov PG G i0 u1,
      step_taint i0 u u1 tn)` by
    (irule emit_jmp_origin_ptr >> simp[Abbr `k`] >>
     gvs[allocas_from_def, allocas_below_fmp_def, Abbr `u1`, update_var_def] >>
     conj_tac >- metis_tac[] >>
     conj_tac >- metis_tac[] >>
     qexistsl_tac [`sy`, `sz`] >> gvs[]) >>
  qexistsl_tac [`jump_to xl (u1 with vs_inst_idx := k)`,
                `step_prov PG G i0 u1`, `step_taint i0 u u1 tn`] >>
  conj_tac >- REWRITE_TAC [] >>
  conj_tac
  >- (qpat_assum `gas_origin_ptr_path F _ (u,G,tn) [] _`
        (mp_then Any mp_tac gas_origin_ptr_path_append) >> simp[] >>
      disch_then (drule o SIMP_RULE (srw_ss()) []) >> simp[]) >>
  (* the root's value post *)
  conj_tac
  >- (simp[Abbr `u1`] >>
      irule (SRULE [vyperASTTheory.expr_type_def]
        (Q.INST [`e` |-> `IfExp t c a b`] ifexp_root_vv_post_of_expr_post_read)) >>
      conj_tac
      >- (strip_tac >> irule ifexp_place_ptr_root_var >> fs[] >> metis_tac[]) >>
      conj_tac
      >- (strip_tac >> irule ifexp_vv_at_root_frame >> simp[] >>
          conj_tac >- metis_tac[] >>
          qexistsl_tac [`op`, `sc`, `sd`] >> simp[] >> decide_tac) >>
      qexists_tac `v` >> simp[] >>
      irule expr_post_ifexp >>
      `~not_fresh_at sa rv` by metis_tac[] >> simp[] >>
      qexistsl_tac [`op`, `cop`, `e`, `es1`, `lbl`, `s1`, `sc`, `sd`, `tt`, `v1`] >>
      simp[]) >>
  (* the store bound *)
  conj_tac
  >- (Cases_on `is_word_type t`
      >- simp[expr_type_def, vv_store_bound_stack_word] >>
      gvs[vv_store_bound_def, expr_type_def, lowered_value_type_def,
          contextTheory.mk_ptr_def, jump_to_def, Abbr `u1`, update_var_def,
          eval_operand_def, lookup_var_def, FLOOKUP_UPDATE,
          expr_store_bound_def] >> metis_tac[]) >>
  conj_tac >- simp[jump_to_def] >>
  conj_tac >- simp[jump_to_def] >>
  conj_tac
  >- (irule alloca_history_jump >> simp[jump_to_def] >>
      qexists_tac `u` >> simp[]) >>
  conj_tac >- simp[jump_to_def] >>
  (* the ghosts after the ASSIGN *)
  `ghost_inv_at D lo d cenv cx ee (step_prov PG G i0 u1) (step_taint i0 u u1 tn) u1` by
    (simp[Abbr `i0`, Abbr `u1`] >> irule assign_ghost_inv_at >> simp[] >>
     metis_tac[]) >>
  conj_tac
  >- (`jump_to xl (u1 with vs_inst_idx := k) = jump_to xl u1` by
        simp[jump_to_def] >>
      pop_assum SUBST1_TAC >>
      `ee with gas_obs := ee.gas_obs = ee` by
        simp[evaluation_state_component_equality] >>
      mp_tac (Q.INST [`es` |-> `ee`, `gs` |-> `ee.gas_obs`, `l` |-> `xl`,
                      `s` |-> `u1`, `G` |-> `step_prov PG G i0 u1`,
                      `tn` |-> `step_taint i0 u u1 tn`] ghost_inv_at_jump_to) >>
      simp[]) >>
  conj_tac
  >- (drule_all assign_ptr_val_ok >>
      disch_then (qspecl_then [`rv`, `sd.cs_next_id`, `PG`] mp_tac) >>
      Cases_on `is_word_type t` >>
      simp[Abbr `i0`, Abbr `u1`, post_value_type_def, expr_type_def,
           ptr_vv_ok_def, ptr_val_ok_def, ptr_mem_ok_def,
           contextTheory.mk_ptr_def, jump_to_def, eval_operand_def,
           lookup_var_def, update_var_def, FLOOKUP_UPDATE] >>
      metis_tac[]) >>
  conj_tac
  >- (strip_tac >>
      `ptr_buf_ok cenv (IfExp t c a b) op G u` by
        (first_x_assum irule >> simp[lowered_value_type_def, expr_type_def]) >>
      drule_all ifexp_assign_ptr_buf_ok >>
      disch_then (qspecl_then [`rv`, `sd.cs_next_id`, `PG`] mp_tac) >>
      simp[Abbr `i0`, Abbr `u1`, ptr_buf_ok_def, jump_to_def,
           eval_operand_def, lookup_var_def, update_var_def, FLOOKUP_UPDATE]) >>
  `sa.cs_next_var <= sc.cs_next_var /\ sa.cs_next_id <= sc.cs_next_id` by decide_tac >>
  `ghost_kept_at lo cenv es sa G0 tn0 s0 G tn` by
    (drule_all ifexp_arm_kept >> simp[]) >>
  simp[Abbr `i0`, Abbr `u1`] >> irule assign_ghost_kept_at >> simp[] >>
  metis_tac[]
QED

(* The same finish in family form: one endpoint for every horizon valid
   for the trace tr, with the H-dependent premises and posts under the
   guard.  The endpoint is the ASSIGN/JMP state, which is H-free. *)
Theorem ifexp_arm_finish_full_family:
  (* the root's premises *)
  return_buf_frame d cenv sa s0 /\ alloca_history func s0 /\
  local_ptrs_reserved cenv sa /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  fn_inst_ids_distinct func /\ (ctx_has_dalloca ctx ==> allocas_below_fmp u) /\ (!H. dead_lo_ok H (DF H) lo cenv cx) /\
  (* the posts at every valid horizon: the root's, the condition's at tt,
     and the selected arm's at u *)
  (!H. valid_horizon cx st0 H tr ==>
     stmt_state_rel H ctx func cenv cx es s0 /\
     ghost_inv_at (DF H) lo d cenv cx es G0 tn0 s0 /\
     expr_post H ctx func cenv cx c es sa s1 s0 es1 v1 cop tt /\
     stmt_state_rel H ctx func cenv cx es1 (jump_to lbl tt) /\
     expr_post H ctx func cenv cx e es1 sc sd (jump_to lbl tt) ee v op u /\
     ghost_inv_at (DF H) lo d cenv cx ee G tn u) /\
  (* the condition's H-free posts at tt *)
  s0.vs_alloca_next <= tt.vs_alloca_next /\
  ghost_kept_at lo cenv es sa G0 tn0 s0 G1 tn1 /\
  MAP FDOM es.scopes = MAP FDOM es1.scopes /\
  (* the selected arm's posts at u, from the jump to its block *)
  read_result cx tv ee = (INL v,ee) /\
  MAP FDOM es1.scopes = MAP FDOM ee.scopes /\
  (~is_word_type t ==>
   vv_at cenv cx t sc sd ee tv (LocatedValue t (mk_ptr op LocMemory)) u) /\
  (~is_word_type t ==>
   vv_place_ptr cenv cx ee u tv (LocatedValue t (mk_ptr op LocMemory))) /\
  (~expr_has_effect (IfExp t c a b) ==> ~expr_has_effect e) /\
  expr_store_bound cx t v op u /\
  u.vs_current_bb = sd.cs_current_bb /\
  u.vs_inst_idx = LENGTH sd.cs_current_insts /\ ~u.vs_halted /\
  alloca_history func u /\ tt.vs_alloca_next <= u.vs_alloca_next /\
  ptr_val_ok cx t v op G tn u /\
  (~is_word_type t ==>
   !e'. lowered_value_type cenv e' = t ==> ptr_buf_ok cenv e' op G u) /\
  (~is_word_type t ==>
   !rt w. evaluate_type (get_tenv cx) t = SOME rt /\
          eval_operand op u = SOME w ==>
          type_memory_size rt = 0 \/
          w2n w + type_memory_size rt <= u.vs_alloca_next) /\
  ghost_kept_at lo cenv es1 sc G1 tn1 (jump_to lbl tt) G tn /\
  (* the layout *)
  expr_type e = t /\ post_value_type cenv e = t /\
  (!x. not_fresh_at sa x ==> x <> rv) /\
  sa.cs_next_var <= s1.cs_next_var /\ s1.cs_next_var <= sc.cs_next_var /\
  sa.cs_next_id <= s1.cs_next_id /\ s1.cs_next_id <= sc.cs_next_id /\
  sd.cs_next_id <= sb.cs_next_id /\
  sb.cs_current_bb = xl /\ sb.cs_current_insts = [] /\
  emit_inst ASSIGN [op] [rv] sd = ((),sy) /\
  emit_inst JMP [Label xl] [] sy = ((),sz) /\
  fn_has_code sd sy func /\ fn_has_code sy sz func ==>
  ?z Gz tf.
    !H. valid_horizon cx st0 H tr ==>
        gas_origin_ptr_path F (DF H, lo, explicit, ctx, func, PG)
          (u, G, tn) [] (OK z, Gz, tf) /\
        vv_post H ctx func cenv cx (IfExp t c a b) es sa sb s0 ee tv
          (if is_word_type t then StackValue t (Var rv)
           else LocatedValue t (mk_ptr (Var rv) LocMemory)) z /\
        vv_store_bound cx (expr_type (IfExp t c a b))
          (lowered_value_type cenv (IfExp t c a b)) ee tv
          (if is_word_type t then StackValue t (Var rv)
           else LocatedValue t (mk_ptr (Var rv) LocMemory)) z /\
        z.vs_current_bb = sb.cs_current_bb /\
        z.vs_inst_idx = LENGTH sb.cs_current_insts /\
        alloca_history func z /\ s0.vs_alloca_next <= z.vs_alloca_next /\
        ghost_inv_at (DF H) lo d cenv cx ee Gz tf z /\
        ptr_vv_ok cx (post_value_type cenv (IfExp t c a b)) tv
          (if is_word_type t then StackValue t (Var rv)
           else LocatedValue t (mk_ptr (Var rv) LocMemory)) ee Gz tf z /\
        (~is_word_type t ==> ptr_buf_ok cenv (IfExp t c a b) (Var rv) Gz z) /\
        ghost_kept_at lo cenv es sa G0 tn0 s0 Gz tf
Proof
  rpt strip_tac >>
  reverse (Cases_on `?H0. valid_horizon cx st0 H0 tr`)
  >- (fs[] >> qexistsl_tac [`ARB`, `ARB`, `ARB`] >> simp[]) >>
  pop_assum (qx_choose_then `H0` assume_tac) >>
  `?w. eval_operand op u = SOME w` by
    (qpat_assum `!H. valid_horizon _ _ H _ ==> _` (qspec_then `H0` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
     qpat_x_assum `expr_post _ _ _ _ _ e _ _ _ _ _ _ _ _` mp_tac >>
     rpt (pop_assum kall_tac) >> simp[expr_post_def, expr_val_rel_def] >>
     metis_tac[]) >>
  qexistsl_tac
    [`jump_to xl (update_var rv w u with
        vs_inst_idx := LENGTH sy.cs_current_insts)`,
     `step_prov PG G (mk_inst sd.cs_next_id ASSIGN [op] [rv]) (update_var rv w u)`,
     `step_taint (mk_inst sd.cs_next_id ASSIGN [op] [rv]) u (update_var rv w u) tn`] >>
  gen_tac >> strip_tac >>
  qpat_x_assum `!H. valid_horizon _ _ H _ ==> _` (qspec_then `H` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  `dead_lo_ok H (DF H) lo cenv cx` by first_assum (qspec_then `H` ACCEPT_TAC) >>
  drule_all (Q.INST [`D` |-> `DF H`] ifexp_arm_finish_full) >>
  strip_tac >> gvs[]
QED
