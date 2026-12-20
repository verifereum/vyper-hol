(* Joint literal-32 ADD link for the Concat prefix. *)
Theory bodyFullBuiltinConcatAdd
Ancestors ptrDiscipline
  bodyFullBuiltinBytestringBuffer
  bodyFullAllocaFresh bodyFullGhostFrame bodyFullUnwrapRun
  concatArmSeqPtr bodyPtrBytestringBuiltinsWindowGhost ptrSafetyTransport
  wordArgsPtr fragGasSeqPtr fragExec stateRelProj
  loweringHalt emitHelperProps exprLoweringProps venomMemProps finite_map pred_set

Theorem concat_data_add_fresh_full:
  emit_op ADD [Var bv; Lit 32w] sc = (data_operand,sc') /\
  fn_has_code sc sc' func /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved cenv sc /\
  stmt_state_rel (H0:(bool # bytes32 # type_value) list # num list) ctx func cenv cx es s /\
  alloca_history func s /\ allocas_from lo s /\
  ~s.vs_halted /\ s.vs_current_bb = sc.cs_current_bb /\
  s.vs_inst_idx = LENGTH sc.cs_current_insts /\
  lookup_var bv s = SOME bw /\ ptr_covers G tn bv s bsz /\
  not_fresh_at sc bv /\
  32 <= bsz /\ w2n bw+32 < dimword (:256) /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sc x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sc x) ==>
  ?dp t G' tn'.
    data_operand = Var dp /\ not_fresh_at sc' dp /\
    (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,G',tn')) /\
    t.vs_current_bb = sc'.cs_current_bb /\
    t.vs_inst_idx = LENGTH sc'.cs_current_insts /\ ~t.vs_halted /\
    lookup_var dp t = SOME (n2w (w2n bw+32)) /\
    lookup_var bv t = SOME bw /\ ptr_covers G' tn' bv t bsz /\
    ptr_covers G' tn' dp t (bsz-32) /\ alloca_history func t /\ allocas_from lo t /\
    t with <|vs_vars := s.vs_vars; vs_inst_idx := s.vs_inst_idx|> = s /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    (!x. not_fresh_at sc x ==> lookup_var x t = lookup_var x s /\
      FLOOKUP G' x = FLOOKUP G x /\ op_taint tn' (Var x) = op_taint tn (Var x)) /\
    (!(H:(bool # bytes32 # type_value) list # num list).
      stmt_state_rel H ctx func cenv cx es s ==> stmt_state_rel H ctx func cenv cx es t) /\
    (!D. ghost_inv_at D lo d cenv cx es G tn s ==> ghost_inv_at D lo d cenv cx es G' tn' t) /\
    (ghost_sites_placed ctx G s ==> ghost_sites_placed ctx G' t)
Proof
  strip_tac >>
  `data_operand = Var (STRING #"%" (toString sc.cs_next_var))` by
    gvs[emitHelperTheory.emit_op_def, compileEnvTheory.comp_ignore_bind_def,
      compileEnvTheory.comp_bind_def, compileEnvTheory.comp_return_def,
      compileEnvTheory.fresh_id_def, compileEnvTheory.fresh_var_def, compileEnvTheory.emit_def] >>
  qabbrev_tac `out = STRING #"%" (toString sc.cs_next_var)` >>
  `bv <> out` by
    (fs[loweringStateRelDefsTheory.not_fresh_at_def, Abbr `out`] >>
     first_x_assum (qspec_then `sc.cs_next_var` mp_tac) >> simp[]) >>
  qpat_x_assum `data_operand = Var out` SUBST_ALL_TAC >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp s` by
    qpat_assum `stmt_state_rel H0 ctx func cenv cx es s`
      (ACCEPT_TAC o MATCH_MP bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp) >>
  drule_all bytestring_data_offset_full_run >>
  disch_then (qspecl_then [`explicit`, `PG`] strip_assume_tac) >>
  `not_local_ptr cenv es.scopes out` by
    (simp[Abbr `out`] >> irule local_ptrs_reserved_fresh >> qexists `sc` >> simp[]) >>
  `!(H:(bool # bytes32 # type_value) list # num list).
    stmt_state_rel H ctx func cenv cx es s ==> stmt_state_rel H ctx func cenv cx es t` by
    (rpt strip_tac >> simp[stmt_state_rel_inst_idx] >>
     irule stmt_state_rel_update_var >> simp[]) >>
  `alloca_inv s` by
    qpat_assum `stmt_state_rel H0 ctx func cenv cx es s`
      (ACCEPT_TAC o MATCH_MP (cj 2 stmt_state_rel_local_ptrs_alloca)) >>
  drule emitted_insts_emit_op >> strip_tac >>
  drule emit_op_extends >> pure_rewrite_tac[same_blocks_def] >> strip_tac >>
  `alloca_history func t` by
    (qpat_assum `t = _` SUBST1_TAC >> irule emitted_alloca_history >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl [`[mk_inst sc.cs_next_id ADD [Var bv; Lit 32w] [out]]`, `s`, `sc`] >>
     simp[run_inst_seq_def, venomExecSemanticsTheory.step_inst_base_opcode_eqs,
       venomInstTheory.mk_inst_def, venomInstTheory.is_terminator_def,
       venomExecSemanticsTheory.exec_pure2_def, venomStateTheory.eval_operand_def,
       Abbr `out`]) >>
  `t with <|vs_vars := s.vs_vars; vs_inst_idx := s.vs_inst_idx|> = s` by
    simp[venomStateTheory.update_var_def, venomStateTheory.venom_state_component_equality] >>
  `!D. ghost_inv_at D lo d cenv cx es G tn s ==>
       ghost_inv_at D lo d cenv cx es G' tn' t` by
    (rpt strip_tac >> irule ghost_inv_at_exterior_frame >>
     qexistsl [`G`, `es`, `s`, `sc`, `tn`] >> simp[] >>
     simp[venomStateTheory.update_var_def]) >>
  qexistsl [`out`, `t`, `G'`, `tn'`] >> simp[] >>
  simp[ptrDisciplineTheory.allocas_from_def, venomStateTheory.update_var_def,
       GSYM wordsTheory.word_add_n2w, Abbr `out`,
       loweringStateRelDefsTheory.not_fresh_at_def] >>
  gvs[emitHelperTheory.emit_op_def, compileEnvTheory.comp_ignore_bind_def,
      compileEnvTheory.comp_bind_def, compileEnvTheory.comp_return_def,
      compileEnvTheory.fresh_id_def, compileEnvTheory.fresh_var_def, compileEnvTheory.emit_def] >>
  fs[ptrDisciplineTheory.allocas_from_def]
QED
