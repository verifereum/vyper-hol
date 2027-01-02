(* Window preservation follows statement recursion and declaration scope. *)
Theory runtimePeakMemoryStmt
Ancestors
  runtimePeakMemoryControl runtimePeakMemoryExprDispatch runtimePeakMemoryExpr
  runtimePeakMemoryStmtOps runtimePeakMemoryBuiltins runtimePeakMemoryArity runtimePeakMemorySourceGate
  runtimePeakMemoryCode runtimePeakMemoryAbi
  entryStatementStoreCode stmtLowering exprLowering loweringShapeProps supportedStmtTraverse
  supportedExprTraverse compileEnv context emitHelper venomInst vyperAST list fragFuel
  symbolicSourceCompilerFrame symbolicSourceCompilerCopyFrame symbolicSourceCompilerAbiFrame
  symbolicSourceCompilerExprFrame symbolicSourceCompilerAddressFrame
  symbolicSourceCompilerBuiltinFrame symbolicSourceCompilerCallFrame
  symbolicSourceCompilerCreateFrame symbolicSourceBoolChainFrame
  loweringShapeDefs loweringStateRelDefs rich_list arithmetic abiEncoder
  ctorCallFreeStmtReturns moduleLowering compileUnit

Definition return_stmts_satisfy_def:
  return_stmts_satisfy P [] = T /\
  return_stmts_satisfy P (s::ss) =
    ((case s of
        Return r => (case r of NONE => T | SOME e => P e)
      | If _ yes no => return_stmts_satisfy P yes /\ return_stmts_satisfy P no
      | For _ _ _ _ loop_stmts => return_stmts_satisfy P loop_stmts
      | _ => T) /\ return_stmts_satisfy P ss)
Termination
  WF_REL_TAC `measure (list_size stmt_size o SND)`
End

Theorem return_stmts_satisfy_lowered_type_frame:
  ce'.ce_struct_fields = ce.ce_struct_fields /\
  ce'.ce_func_return_type = ce.ce_func_return_type ==>
  (return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce' e)) ss <=>
   return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) ss)
Proof
  strip_tac >>
  `(\e. is_bytestring_type (lowered_value_type ce' e)) =
    (\e. is_bytestring_type (lowered_value_type ce e))` suffices_by simp[] >>
  simp[FUN_EQ_THM] >> metis_tac[allocLimitsPropsTheory.lowered_value_type_frame]
QED

Theorem declare_local_return_fields:
  declare_local ce id ty st = (ce',st') ==>
  ce'.ce_struct_fields = ce.ce_struct_fields /\
  ce'.ce_func_return_type = ce.ce_func_return_type /\
  ce'.ce_return_pc = ce.ce_return_pc /\ ce'.ce_raw_return = ce.ce_raw_return
Proof
  rw[declare_local_def, comp_bind_def, comp_return_def, fresh_var_def] >> gvs[]
QED

Theorem declare_stmt_local_return_fields:
  declare_stmt_local ce s st = (ce',st') ==>
  ce'.ce_struct_fields = ce.ce_struct_fields /\
  ce'.ce_func_return_type = ce.ce_func_return_type /\
  ce'.ce_return_pc = ce.ce_return_pc /\ ce'.ce_raw_return = ce.ce_raw_return
Proof
  Cases_on `s` >> simp[declare_stmt_local_def, comp_return_def] >>
  metis_tac[declare_local_return_fields]
QED

(* Relate the clean run (left) to one with a prefix. The head of the
   clean stream is the only replay block modified by the old prefix. *)
Definition peak_replay_def[local]:
  peak_replay (bs,is) (s:compile_state) t <=>
    s.cs_next_id = t.cs_next_id /\ s.cs_next_var = t.cs_next_var /\
    s.cs_next_label = t.cs_next_label /\ s.cs_current_bb = t.cs_current_bb /\
    s.cs_data_sections = t.cs_data_sections /\
    ((s.cs_blocks = [] /\ t.cs_blocks = bs /\
      t.cs_current_insts = is ++ s.cs_current_insts) \/
     (?bs' bb. s.cs_blocks = bs' ++ [bb] /\
       t.cs_blocks = bs' ++ [bb with bb_instructions := is ++ bb.bb_instructions] ++ bs /\
       s.cs_current_insts = t.cs_current_insts))
End

Theorem peak_replay_primitives[local,simp]:
  symbolic_frame peak_replay fresh_id /\
  symbolic_frame peak_replay fresh_var /\
  symbolic_frame peak_replay (fresh_label suffix) /\
  symbolic_frame peak_replay (new_block lbl) /\
  symbolic_frame peak_replay (emit i)
Proof
  simp[symbolic_frame_def, pairTheory.FORALL_PROD, peak_replay_def, fresh_id_def,
       fresh_var_def, fresh_label_def, new_block_def, emit_def,
       APPEND_ASSOC] >> rpt strip_tac >> gvs[APPEND_ASSOC]
QED

Theorem peak_replay_emitters[local,simp]:
  symbolic_frame peak_replay (emit_op opc ops) /\
  symbolic_frame peak_replay (emit_void opc ops) /\
  symbolic_frame peak_replay (emit_inst opc ops outs) /\
  symbolic_frame peak_replay (emit_multi_op opc ops n) /\
  symbolic_frame peak_replay (compile_alloc_buffer bytes) /\
  symbolic_frame peak_replay (invalid_expr_call ty)
Proof
  simp[symbolic_frame_emit_op, symbolic_frame_emit_void, symbolic_frame_emit_inst,
       symbolic_frame_emit_multi_op, symbolic_frame_alloc_buffer,
       symbolic_frame_invalid_expr_call]
QED

val replay_let =
  SIMP_RULE (srw_ss()) [LET_THM, SF ETA_ss]
    (CONV_RULE (RAND_CONV (RAND_CONV
      (REWR_CONV (GSYM ETA_AX) THENC ABS_CONV (REWR_CONV comp_bind_def))))
      symbolic_frame_bind);

Theorem peak_replay_return_pair[local]:
  symbolic_frame peak_replay ($, v)
Proof
  simp[symbolic_frame_def]
QED

Theorem peak_replay_stream[local]:
  peak_replay (bs,is) a b ==>
  ?h tail. all_blocks a = h :: tail /\
           all_blocks b = REVERSE bs ++
             (h with bb_instructions := is ++ h.bb_instructions) :: tail
Proof
  rw[peak_replay_def, all_blocks_def, REVERSE_APPEND] >> simp[APPEND_ASSOC]
QED

Definition peak_clean_state_def[local]:
  peak_clean_state st = st with <|cs_blocks := []; cs_current_insts := []|>
End

Theorem peak_replay_clean[local]:
  peak_replay (st.cs_blocks,st.cs_current_insts) (peak_clean_state st) st
Proof
  simp[peak_replay_def, peak_clean_state_def]
QED

Theorem peak_replay_state_insts[local]:
  peak_replay (st.cs_blocks,st.cs_current_insts) replay out ==>
  state_insts out = state_insts st ++ state_insts replay
Proof
  strip_tac >> drule peak_replay_stream >> strip_tac >>
  simp[state_insts_def, MAP_APPEND, FLAT_APPEND, APPEND_ASSOC] >>
  simp[all_blocks_def, MAP_APPEND, FLAT_APPEND, APPEND_ASSOC]
QED

Theorem peak_replay_position[local]:
  peak_replay (st.cs_blocks,st.cs_current_insts) replay out /\
  cs_extends (peak_clean_state st) replay /\ peak_new_position st out bb j ==>
  ?b p. MEM b (all_blocks replay) /\ bb.bb_instructions = p ++ b.bb_instructions /\
        LENGTH p <= j /\ j - LENGTH p < LENGTH b.bb_instructions
Proof
  strip_tac >> drule peak_replay_stream >> strip_tac >>
  drule cs_extends_block_stream >> simp[peak_clean_state_def] >> strip_tac >>
  `h.bb_label = st.cs_current_bb` by simp[] >>
  qpat_x_assum `peak_new_position _ _ _ _` mp_tac >>
  simp[peak_new_position_def, MEM_APPEND] >> strip_tac
  >- (qpat_x_assum `~MEM bb (all_blocks st)` mp_tac >> simp[all_blocks_def])
  >- (qexistsl_tac [`h`, `st.cs_current_insts`] >> gvs[] >> decide_tac) >>
  qexistsl_tac [`bb`, `[]`] >> simp[]
QED

Theorem peak_replay_local_window[local]:
  peak_replay (st.cs_blocks,st.cs_current_insts) replay out /\
  cs_extends (peak_clean_state st) replay /\ compiler_dalloca_windows window replay /\
  peak_new_position st out bb j /\ (EL j bb.bb_instructions).inst_opcode = DALLOCA ==>
  peak_local_window window bb j
Proof
  strip_tac >> drule_all peak_replay_position >> strip_tac >>
  `dalloca_windows window b.bb_instructions` by
    fs[compiler_dalloca_windows_def, all_blocks_def, EVERY_MEM] >>
  `j - LENGTH p < LENGTH b.bb_instructions /\
   (EL (j - LENGTH p) b.bb_instructions).inst_opcode = DALLOCA` by
    gvs[EL_APPEND_EQN, NOT_LESS] >>
  qpat_x_assum `dalloca_windows _ _` (mp_tac o REWRITE_RULE [dalloca_windows_def]) >>
  disch_then (qspec_then `j - LENGTH p` mp_tac) >> asm_rewrite_tac[] >>
  strip_tac >> simp[peak_local_window_def] >>
  qexistsl_tac [`p ++ prefix`, `chunk`, `suffix`, `k`] >> simp[APPEND_ASSOC] >> decide_tac
QED

Theorem peak_replay_region[local]:
  symbolic_frame peak_replay m /\ preserves_dalloca_windows window m /\
  peak_target_emit_step {} st (SND (m st)) /\
  cs_extends (peak_clean_state st) (SND (m (peak_clean_state st))) /\
  EVERY (\i. i.inst_opcode <> SETFMP) (added_insts st (SND (m st))) ==>
  peak_target_region_step window {} {} st (SND (m st))
Proof
  strip_tac >>
  qabbrev_tac `clean = peak_clean_state st` >>
  qabbrev_tac `replay = SND (m clean)` >>
  qabbrev_tac `out = SND (m st)` >>
  `peak_replay (st.cs_blocks,st.cs_current_insts) clean st` by
    simp[Abbr `clean`, peak_replay_clean] >>
  `peak_replay (st.cs_blocks,st.cs_current_insts) replay out` by
    fs[symbolic_frame_def, Abbr `out`, Abbr `replay`] >>
  `compiler_dalloca_windows window replay` by
    (qpat_x_assum `preserves_dalloca_windows _ _` mp_tac >>
     simp[dalloca_windows_result_state, Abbr `replay`] >>
     disch_then (qspec_then `clean` mp_tac) >>
     simp[Abbr `clean`, peak_clean_state_def, compiler_dalloca_windows_def]) >>
  `EVERY (\i. i.inst_opcode <> SETFMP) (state_insts replay)` by
    (drule peak_replay_state_insts >> strip_tac >>
     fs[added_insts_def, DROP_LENGTH_APPEND]) >>
  `cs_extends (peak_clean_state st) replay` by fs[Abbr `clean`] >>
  simp[peak_target_region_step_def] >> conj_tac >- fs[peak_target_emit_step_def] >>
  strip_tac >> conj_tac
  >- (rpt strip_tac >> disj1_tac >> metis_tac[peak_replay_local_window]) >>
  rpt strip_tac >> drule_all peak_replay_position >> strip_tac >>
  `MEM (EL r bk.bb_instructions) (state_insts replay)` by
    (simp[EL_APPEND_EQN, NOT_LESS, state_insts_def, MEM_FLAT, MEM_MAP] >>
     qexists_tac `b.bb_instructions` >> conj_tac
     >- (qexists_tac `b` >> simp[]) >> simp[EL_MEM]) >>
  fs[EVERY_MEM] >> metis_tac[]
QED

(* Reuse the relation-polymorphic helper proofs; dispatch itself needs
   only the bind closure and case splits on pure arguments. *)
val peak_frame_libraries =
  ["symbolicSourceCompilerCopyFrame", "symbolicSourceCompilerAbiFrame",
   "symbolicSourceCompilerExprFrame", "symbolicSourceCompilerAddressFrame",
   "symbolicSourceCompilerBuiltinFrame", "symbolicSourceCompilerCallFrame",
   "symbolicSourceCompilerCreateFrame", "symbolicSourceBoolChainFrame"];

val peak_frame_rules =
  let
    fun split th =
      let val t = SPEC_ALL th in
        if boolSyntax.is_imp (concl t) then map DISCH_ALL (BODY_CONJUNCTS (UNDISCH t))
        else BODY_CONJUNCTS t
      end
    fun head tm =
      let val (f,args) = strip_comb tm in
        if same_const f ``symbolic_frame`` andalso length args = 2 then
          SOME (fst (strip_comb (List.last args))) else NONE
      end
    val thms = symbolic_frame_lower_value :: symbolic_frame_abi_encode ::
      symbolic_frame_abi_decode ::
      map snd (List.concat (map DB.theorems peak_frame_libraries));
  in
    List.mapPartial (fn th => Option.map (fn h => (h, th))
      (head (snd (boolSyntax.strip_imp (concl th))))) (List.concat (map split thms))
  end;

fun peak_apply_frame (_, w) =
  let val h = fst (strip_comb (rand w)) in
    FIRST (map (irule o snd) (List.filter (fn (f,_) => same_const f h) peak_frame_rules))
  end;

fun peak_frame_tac rws =
  rpt (FIRST [
    ho_match_mp_tac replay_let >> BETA_TAC,
    irule symbolic_frame_bind, irule symbolic_frame_ignore_bind,
    conj_tac, gen_tac, disch_tac,
    CHANGED_TAC (simp([LET_THM, SF ETA_ss, peak_replay_return_pair] @ rws)),
    first_assum ACCEPT_TAC,
    irule symbolic_frame_as_stack_val, irule symbolic_frame_as_ptr_val,
    (fn g => peak_apply_frame g g),
    pairarg_tac, IF_CASES_TAC, BasicProvers.TOP_CASE_TAC]);

Theorem peak_replay_copy_abi[local,simp]:
  symbolic_frame peak_replay (compile_store_memory ce dst src ty sty) /\
  symbolic_frame peak_replay (compile_abi_encode_to_buf dst src einfo) /\
  symbolic_frame peak_replay (compile_abi_decode_to_buf dst src op bop hi dinfo)
Proof
  peak_frame_tac [compile_with_byte_offset_def, oneline abiEncoderTheory.compile_abi_decode_static_def]
QED

Theorem peak_replay_intcall_args[local]:
  (!env ty e. symbolic_frame peak_replay (cfn env ty e)) ==>
  !fenv es flags tys. symbolic_frame peak_replay (compile_stage_intcall_args cfn fenv es flags tys)
Proof
  strip_tac >> rpt gen_tac >> map_every qid_spec_tac [`tys`, `flags`, `es`] >>
  Induct_on `es` >- simp[compile_stage_intcall_args_def] >>
  Cases_on `flags` >> Cases_on `tys` >> simp[compile_stage_intcall_args_def] >>
  rpt strip_tac >>
  TRY (rename1 `compile_stage_intcall_args _ _ (_::_) (fl::_) (_::_)` >> Cases_on `fl`) >>
  simp[compile_stage_intcall_args_def] >> peak_frame_tac []
QED

Theorem peak_replay_call[local]:
  (!env ty e. symbolic_frame peak_replay (cfn env ty e)) ==>
  symbolic_frame peak_replay (compile_call cfn ce rt ty target args d)
Proof
  strip_tac >> Cases_on `target` >>
  all_tac >~ [`compile_call _ _ _ _ (IntCall _ _) _ _`] >-
    (CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV[GSYM ETA_AX])) >>
     pure_rewrite_tac[compile_call_def] >>
     peak_frame_tac [peak_replay_intcall_args, oneline as_stack_val_def,
                     oneline as_ptr_val_def, oneline mk_ptr_def]) >>
  all_tac >~ [`compile_call _ _ _ _ RawLog _ _`] >-
    (Cases_on `args` >> TRY (Cases_on `t` >> TRY (Cases_on `t'`)) >>
     CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV[GSYM ETA_AX])) >>
     pure_rewrite_tac[compile_call_def] >> peak_frame_tac []) >>
  all_tac >~ [`compile_call _ _ _ _ (CreateTarget _ _ _ _) _ _`] >-
    (CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV[GSYM ETA_AX])) >>
     pure_rewrite_tac[compile_call_def] >>
     irule symbolic_frame_as_stack_val >> peak_frame_tac []) >>
  peak_frame_tac [builtinSystemTheory.compile_raw_call_outbuf_def]
QED

Theorem peak_replay_type_body[local]:
  (!env aty e. symbolic_frame peak_replay (cfn env aty e)) ==>
  symbolic_frame peak_replay (compile_type_builtin_dispatch_body cfn ce vt ty tb rt args)
Proof
  strip_tac >> Cases_on `tb` >>
  CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV[GSYM ETA_AX])) >>
  pure_rewrite_tac[compile_type_builtin_dispatch_body_def] >>
  peak_frame_tac [builtinSimpleTheory.compile_builtin_empty_complex_def]
QED

Theorem peak_replay_builtin_body[local]:
  (!env aty e. symbolic_frame peak_replay (cfn env aty e)) ==>
  symbolic_frame peak_replay (compile_builtin_dispatch_body cfn ce rt ty bi args)
Proof
  strip_tac >> Cases_on `bi` >>
  CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV[GSYM ETA_AX])) >>
  pure_rewrite_tac[compile_builtin_dispatch_body_def] >>
  peak_frame_tac [builtinSimpleTheory.compile_builtin_len_def]
QED

Theorem peak_replay_mod_names[local]:
  symbolic_frame peak_replay (compile_addmod_names ce rt aty a bty b mty m) /\
  symbolic_frame peak_replay (compile_mulmod_names ce rt aty a bty b mty m) /\
  symbolic_frame peak_replay (compile_powmod256_names ce rt aty a bty b)
Proof
  rpt conj_tac >> CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV[GSYM ETA_AX])) >>
  pure_rewrite_tac[compile_addmod_names_def, compile_mulmod_names_def,
                   compile_powmod256_names_def] >> peak_frame_tac []
QED

Theorem peak_replay_expr_body[local]:
  (!env aty e. symbolic_frame peak_replay (cfn env aty e)) /\
  (!rt aty bi args. symbolic_frame peak_replay (bfn ce rt aty bi args)) /\
  (!vt aty tb rt args. symbolic_frame peak_replay (tfn ce vt aty tb rt args)) ==>
  symbolic_frame peak_replay (compile_expr_body cfn bfn tfn ce ty e)
Proof
  strip_tac >> Cases_on `e` >>
  all_tac >~ [`compile_expr_body _ _ _ _ _ (Builtin _ _ _)`] >-
    (rename1 `compile_expr_body _ _ _ _ _ (Builtin _ bi args)` >>
     Cases_on `exprSimHypsDefs$names_builtin bi args`
     >- (qpat_x_assum `exprSimHypsDefs$names_builtin _ _` mp_tac >>
         map_every qid_spec_tac [`args`, `bi`] >>
         recInduct exprSimHypsDefsTheory.names_builtin_ind >>
         simp[exprSimHypsDefsTheory.names_builtin_def] >>
         rpt strip_tac >> CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV[GSYM ETA_AX])) >>
         pure_rewrite_tac[compile_expr_body_def] >>
         simp[SF ETA_ss, peak_replay_mod_names]) >>
     `compile_expr_body cfn bfn tfn ce ty (Builtin t bi args) = bfn ce t ty bi args` by
       simp[FUN_EQ_THM, exprSimHypsDefsTheory.compile_expr_body_builtin_dispatch] >>
     gvs[]) >>
  all_tac >~ [`compile_expr_body _ _ _ _ _ (IfExp _ _ _ _)`] >-
    (irule symbolic_frame_compile_ifexp_body >> peak_frame_tac []) >>
  CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV[GSYM ETA_AX])) >>
  pure_rewrite_tac[compile_expr_body_def] >> peak_frame_tac [peak_replay_call]
QED

Theorem peak_replay_compile_expr[local]:
  symbolic_frame peak_replay (compile_expr ce ty e)
Proof
  mp_tac (Q.ISPEC `peak_replay` (Q.GEN `R` symbolic_frame_expr)) >>
  simp[peak_replay_expr_body, peak_replay_builtin_body, peak_replay_type_body]
QED

(* A fragment may refer to all [targets], but may bind only the
   reserved [pending] labels and the labels it allocates itself. *)
Definition peak_expr_step_def[local]:
  peak_expr_step targets pending a b <=>
    peak_target_emit_step targets a b /\
    EVERY (\l. l IN pending UNION
      (compiler_labels_future a.cs_next_label DIFF
       compiler_labels_future b.cs_next_label)) (added_labels a b) /\
    EVERY (\i. i.inst_opcode <> SETFMP) (added_insts a b)
End

Definition peak_expr_stage_def[local]:
  peak_expr_stage targets pending m <=>
    !a. compile_state_ok a /\ (!l. l IN pending ==> label_external a l) ==>
      peak_expr_step targets pending a (SND (m a))
End

val [peak_target_strong, peak_target_refl, peak_target_seq, peak_target_mono,
     _, peak_target_capture, _, _, _, _, _, _, _, peak_target_fresh,
     peak_target_block, peak_target_emit, _] = CONJUNCTS peak_target_emit_step_rules;

Theorem peak_expr_step_ok[local]:
  peak_expr_step targets pending a b ==> compile_state_ok b
Proof
  simp[peak_expr_step_def, peak_target_emit_step_def]
QED

Theorem peak_expr_step_mono[local]:
  t SUBSET t' /\ p SUBSET p' /\ peak_expr_step t p a b ==>
  peak_expr_step t' p' a b
Proof
  simp[peak_expr_step_def] >> strip_tac >>
  conj_tac >- metis_tac[peak_target_mono] >>
  fs[EVERY_MEM, pred_setTheory.SUBSET_DEF] >> metis_tac[]
QED

Theorem peak_expr_step_seq[local]:
  peak_expr_step t p a b /\ peak_expr_step t q b c ==>
  peak_expr_step t (p UNION q) a c
Proof
  simp[peak_expr_step_def] >> strip_tac >>
  conj_tac >- metis_tac[peak_target_seq] >>
  `cs_extends a b /\ cs_extends b c /\ a.cs_next_label <= b.cs_next_label /\
   b.cs_next_label <= c.cs_next_label` by fs[peak_target_emit_step_def] >>
  drule_all peak_added_labels_append >> disch_then SUBST1_TAC >>
  drule_all compilerInstructionSuffixTheory.added_insts_append >> disch_then SUBST1_TAC >>
  simp[EVERY_APPEND] >>
  imp_res_tac emitHelperPropsTheory.compiler_labels_future_antimono >>
  fs[EVERY_MEM, pred_setTheory.SUBSET_DEF] >> metis_tac[]
QED

Theorem peak_expr_step_external[local]:
  peak_expr_step t p a b /\ label_external a l /\ l NOTIN p ==>
  label_external b l
Proof
  simp[peak_expr_step_def, peak_target_emit_step_def, label_external_def] >>
  strip_tac >>
  `bound_labels b = bound_labels a UNION set (added_labels a b)` by
    (drule loweringShapeDefsTheory.block_labels_cs_extends >>
     disch_then (mp_tac o AP_TERM ``set : string list -> string set``) >>
     simp[bound_labels_def, all_blocks_def, MAP_APPEND, MAP_REVERSE,
          LIST_TO_SET_APPEND, pred_setTheory.EXTENSION] >> metis_tac[]) >>
  imp_res_tac emitHelperPropsTheory.compiler_labels_future_antimono >>
  fs[EVERY_MEM, pred_setTheory.SUBSET_DEF] >> metis_tac[]
QED

Theorem peak_expr_stage_mono[local]:
  t SUBSET t' /\ p SUBSET p' /\ peak_expr_stage t p m ==>
  peak_expr_stage t' p' m
Proof
  simp[peak_expr_stage_def] >> rpt strip_tac >>
  irule peak_expr_step_mono >> goal_assum drule >> goal_assum drule >>
  fs[pred_setTheory.SUBSET_DEF] >> metis_tac[]
QED

Theorem peak_expr_stage_lift[local]:
  peak_expr_stage {} {} m ==> peak_expr_stage t p m
Proof
  metis_tac[peak_expr_stage_mono, pred_setTheory.EMPTY_SUBSET]
QED

Theorem peak_expr_stage_bind[local]:
  peak_expr_stage t {} m /\ (!x. peak_expr_stage t p (f x)) ==>
  peak_expr_stage t p (comp_bind m f)
Proof
  simp[peak_expr_stage_def] >> rpt strip_tac >>
  first_x_assum (qspec_then `a` drule) >> strip_tac >>
  `compile_state_ok (SND (m a))` by metis_tac[peak_expr_step_ok] >>
  `!l. l IN p ==> label_external (SND (m a)) l` by
    metis_tac[peak_expr_step_external, pred_setTheory.NOT_IN_EMPTY] >>
  simp[comp_bind_def, pairTheory.UNCURRY] >>
  metis_tac[peak_expr_step_seq, pred_setTheory.UNION_EMPTY]
QED

Theorem peak_expr_stage_refl[local,simp]:
  peak_expr_stage t p (comp_return ret) /\ peak_expr_stage t p comp_get /\
  peak_expr_stage t p ($, v) /\ peak_expr_stage t p (\a. (x a,a))
Proof
  simp[peak_expr_stage_def, peak_expr_step_def, comp_return_def, comp_get_def,
       peak_target_refl, added_labels_def, added_insts_def,
       DROP_LENGTH_TOO_LONG]
QED

Theorem peak_expr_step_same_blocks[local]:
  b.cs_blocks = a.cs_blocks /\ b.cs_current_bb = a.cs_current_bb /\
  b.cs_current_insts = a.cs_current_insts ++ code ==>
  added_labels a b = [] /\ added_insts a b = code
Proof
  strip_tac >>
  `state_insts b = state_insts a ++ code` by
    simp[state_insts_def, all_blocks_def, MAP_APPEND, FLAT_APPEND, APPEND_ASSOC] >>
  simp[added_labels_def, added_insts_def, all_blocks_def,
       DROP_LENGTH_TOO_LONG, rich_listTheory.DROP_LENGTH_APPEND]
QED

Theorem peak_expr_step_new_block[local]:
  compile_state_ok a /\ label_external a l /\ l IN t ==>
  peak_expr_step t {l} a (SND (new_block l a))
Proof
  strip_tac >> simp[peak_expr_step_def] >> conj_tac
  >- (irule peak_target_block >> Cases_on `new_block l a` >> simp[] >>
      goal_assum drule >> simp[]) >>
  `all_blocks (SND (new_block l a)) =
   all_blocks a ++ [<|bb_label := l; bb_instructions := []|>]` by
    simp[all_blocks_def, new_block_def, REVERSE_APPEND, APPEND_ASSOC] >>
  `state_insts (SND (new_block l a)) = state_insts a` by
    simp[state_insts_def, MAP_APPEND, FLAT_APPEND] >>
  simp[added_labels_def, added_insts_def, GSYM MAP_DROP,
       rich_listTheory.DROP_LENGTH_APPEND]
QED

Theorem peak_expr_stage_new_block[local]:
  l IN t /\ l IN p ==> peak_expr_stage t p (new_block l)
Proof
  rw[peak_expr_stage_def] >>
  irule peak_expr_step_mono >> qexistsl_tac [`{l}`,`t`] >>
  simp[pred_setTheory.SUBSET_DEF, peak_expr_step_new_block]
QED

Theorem peak_expr_stage_block_bind[local]:
  l IN t /\ l IN p /\ (!x. peak_expr_stage t (p DELETE l) (f x)) ==>
  peak_expr_stage t p (comp_bind (new_block l) f)
Proof
  simp[peak_expr_stage_def] >> rpt strip_tac >>
  `label_external a l` by simp[] >>
  qabbrev_tac `b = SND (new_block l a)` >>
  `peak_expr_step t {l} a b` by simp[Abbr `b`, peak_expr_step_new_block] >>
  `compile_state_ok b` by metis_tac[peak_expr_step_ok] >>
  `!k. k IN p DELETE l ==> label_external b k` by
    (simp[] >> metis_tac[peak_expr_step_external, pred_setTheory.IN_SING]) >>
  simp[comp_bind_def, pairTheory.UNCURRY] >>
  `peak_expr_step t (p DELETE l) b (SND (f (FST (new_block l a)) b))` by
    (first_x_assum irule >> fs[]) >>
  drule_all peak_expr_step_seq >>
  `{l} UNION (p DELETE l) = p` by (simp[pred_setTheory.EXTENSION] >> metis_tac[]) >>
  simp[]
QED

Theorem peak_expr_step_capture[local]:
  peak_expr_step t {} a b /\
  l IN compiler_labels_future a.cs_next_label DIFF compiler_labels_future b.cs_next_label /\
  peak_expr_step (l INSERT t) (l INSERT p) b c ==>
  peak_expr_step t p a c
Proof
  strip_tac >>
  `peak_expr_step (l INSERT t) {} a b` by
    (irule peak_expr_step_mono >> qexistsl_tac [`{}`, `t`] >> simp[pred_setTheory.SUBSET_DEF]) >>
  drule_all peak_expr_step_seq >> simp[] >> strip_tac >>
  fs[peak_expr_step_def] >> conj_tac
  >- (`t UNION {l} = l INSERT t` by (simp[pred_setTheory.EXTENSION] >> metis_tac[]) >>
      irule peak_target_capture >> qexistsl_tac [`b`, `{l}`] >>
      simp[pred_setTheory.SUBSET_DEF]) >>
  `b.cs_next_label <= c.cs_next_label` by fs[peak_target_emit_step_def] >>
  drule emitHelperPropsTheory.compiler_labels_future_antimono >>
  fs[EVERY_MEM, pred_setTheory.SUBSET_DEF] >> metis_tac[]
QED

Theorem peak_expr_stage_fresh_bind[local]:
  (!l. l NOTIN p ==> peak_expr_stage (l INSERT t) (l INSERT p) (f l)) ==>
  peak_expr_stage t p (comp_bind (fresh_label suffix) f)
Proof
  simp[peak_expr_stage_def] >> rpt strip_tac >>
  Cases_on `fresh_label suffix a` >> rename1 `fresh_label suffix a = (l,b)` >>
  `peak_target_emit_step t a b /\ label_external b l /\
   l IN compiler_labels_future a.cs_next_label DIFF compiler_labels_future b.cs_next_label`
    by metis_tac[peak_target_fresh] >>
  `added_labels a b = [] /\ added_insts a b = []` by
    gvs[fresh_label_def, peak_expr_step_same_blocks] >>
  `peak_expr_step t {} a b` by simp[peak_expr_step_def] >>
  `!k. k IN l INSERT p ==> label_external b k` by
    (simp[] >> metis_tac[peak_expr_step_external, pred_setTheory.NOT_IN_EMPTY]) >>
  `l NOTIN p` by (fs[label_external_def] >> metis_tac[]) >>
  simp[comp_bind_def] >> irule peak_expr_step_capture >>
  qexistsl_tac [`b`,`l`] >> simp[] >> first_x_assum irule >>
  metis_tac[peak_expr_step_ok, pred_setTheory.IN_INSERT]
QED

Theorem peak_expr_stage_vars[local,simp]:
  peak_expr_stage t p fresh_var /\ peak_expr_stage t p fresh_id
Proof
  simp[peak_expr_stage_def, peak_expr_step_def] >>
  simp[CONJUNCTS peak_target_emit_step_rules |> el 12,
       CONJUNCTS peak_target_emit_step_rules |> el 13] >>
  rpt strip_tac >> simp[added_labels_def, added_insts_def, state_insts_def,
     all_blocks_def, fresh_var_def, fresh_id_def, DROP_LENGTH_TOO_LONG]
QED

Theorem peak_drop_appended_prefix[local]:
  DROP (LENGTH l + LENGTH r) (l ++ r ++ z) = z
Proof
  metis_tac[APPEND_ASSOC, LENGTH_APPEND, rich_listTheory.DROP_LENGTH_APPEND]
QED

Theorem peak_expr_stage_emit[local]:
  opc <> SETFMP /\ EVERY (\l. l IN t) (extend_window_targets (mk_inst 0 opc ops [])) ==>
  peak_expr_stage t p (emit_op opc ops) /\
  peak_expr_stage t p (emit_void opc ops) /\
  peak_expr_stage t p (emit_inst opc ops outs)
Proof
  simp[peak_expr_stage_def, peak_expr_step_def] >> strip_tac >>
  simp[el 17 (CONJUNCTS peak_target_emit_step_rules)] >> rpt strip_tac >>
  simp[emit_op_def, emit_void_def, emit_inst_def, comp_bind_def,
       comp_ignore_bind_def, comp_return_def, fresh_id_def, fresh_var_def, emit_def,
       added_labels_def, added_insts_def, all_blocks_def, state_insts_def,
       MAP_APPEND, FLAT_APPEND, APPEND_ASSOC, DROP_LENGTH_TOO_LONG,
       peak_drop_appended_prefix, mk_inst_def]
QED

Theorem peak_expr_stage_bind_rules[local]:
  ((peak_expr_stage t {} m /\ (!x. peak_expr_stage t p (f x))) ==>
   peak_expr_stage t p (comp_bind m f)) /\
  ((peak_expr_stage t {} m2 /\ peak_expr_stage t p n) ==>
   peak_expr_stage t p (comp_ignore_bind m2 n)) /\
  (((!l. l NOTIN p ==> peak_expr_stage (l INSERT t) (l INSERT p) (fr l))) ==>
   peak_expr_stage t p (comp_bind (fresh_label suffix) fr)) /\
  ((l IN t /\ l IN p /\ (!x. peak_expr_stage t (p DELETE l) (f2 x))) ==>
   peak_expr_stage t p (comp_bind (new_block l) f2)) /\
  ((l IN t /\ l IN p /\ peak_expr_stage t (p DELETE l) n) ==>
   peak_expr_stage t p (comp_ignore_bind (new_block l) n))
Proof
  simp[comp_ignore_bind_def, peak_expr_stage_bind, peak_expr_stage_fresh_bind,
       peak_expr_stage_block_bind]
QED

val [peak_stage_bind, peak_stage_ignore, peak_stage_fresh,
     peak_stage_block_bind, peak_stage_block_ignore] =
  CONJUNCTS peak_expr_stage_bind_rules;

fun peak_stage_step rws =
  FIRST [
    conj_tac, gen_tac,
    disch_tac >> TRY (qpat_x_assum `_ NOTIN _`
      (strip_assume_tac o SIMP_RULE (srw_ss()) [])),
    first_assum ACCEPT_TAC,
    irule peak_expr_stage_fresh_bind >> BETA_TAC,
    irule peak_expr_stage_block_bind >> BETA_TAC,
    irule peak_stage_block_ignore,
    irule peak_expr_stage_bind >> BETA_TAC, irule peak_stage_ignore,
    CHANGED_TAC (simp([LET_THM, GSYM comp_bind_def, SF ETA_ss,
                      peak_expr_stage_refl, peak_expr_stage_vars,
                      peak_expr_stage_emit, peak_extend_window_targets_mk_inst,
                      pred_setTheory.DELETE_INSERT] @ rws)),
    irule peak_expr_stage_new_block,
    irule peak_expr_stage_lift >> (first_assum irule ORELSE simp rws) >> NO_TAC,
    (fn g as (_,w) => if same_const (fst (strip_comb w)) ``peak_expr_stage``
                       then CHANGED_TAC (first_assum irule) g else NO_TAC g),
    CHANGED_TAC pairarg_tac, CHANGED_TAC IF_CASES_TAC,
    CHANGED_TAC BasicProvers.TOP_CASE_TAC];

fun peak_stage_tac rws = rpt (peak_stage_step rws);

Theorem peak_stage_merge_else_edge[local]:
  !xs ys. peak_expr_stage t {} (merge_else_edge xs ys)
Proof
  Induct_on `xs` >> Cases_on `ys` >> simp[merge_else_edge_def] >>
  peak_stage_tac []
QED

Theorem peak_stage_merge_then_edge[local]:
  !vs xs. peak_expr_stage t {} (merge_then_edge vs xs)
Proof
  Induct_on `vs` >> Cases_on `xs` >> simp[merge_then_edge_def] >>
  rpt gen_tac >> rename1 `merge_then_edge (v::vs) (x::xs)` >>
  Cases_on `v` >> simp[merge_then_edge_def] >> peak_stage_tac []
QED

Theorem peak_stage_ifexp[local]:
  (!env aty ex. peak_expr_stage {} {} (cfn env aty ex)) /\
  (!env aty ex. peak_expr_stage {} {} (lower_value cfn env aty ex)) /\
  (!v dst src. peak_expr_stage {} {} (compile_ifexp_arm ce dst src v)) ==>
  peak_expr_stage {} {} (compile_expr_body cfn bfn tfn ce ty (IfExp r c x y))
Proof
  strip_tac >> CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV[GSYM ETA_AX])) >>
  pure_rewrite_tac[compile_expr_body_def] >>
  Cases_on `is_word_type r` >>
  simp[vyperASTTheory.expr_type_def, LET_THM, GSYM comp_bind_def, SF ETA_ss] >>
  simp[comp_ignore_bind_def, comp_bind_assoc, fragFuelTheory.comp_bind_return] >>
  peak_stage_tac [peak_stage_merge_else_edge, peak_stage_merge_then_edge]
QED

Theorem peak_stage_copy_closed[local]:
  (!a. compile_state_ok a ==> peak_copy_step a (SND (m a))) ==>
  peak_expr_stage t p m
Proof
  strip_tac >> irule peak_expr_stage_lift >> rw[peak_expr_stage_def] >>
  first_x_assum drule >> simp[peak_copy_step_def, peak_expr_step_def] >>
  strip_tac >> conj_asm1_tac >- metis_tac[peak_target_strong] >>
  fs[peak_target_emit_step_def, EVERY_MEM] >> metis_tac[]
QED

Theorem peak_stage_copies[local,simp]:
  peak_expr_stage t p (compile_store_memory_typed ce dst dty src sty) /\
  peak_expr_stage t p (compile_word_copy_loop_base src dst n sl dl ctor imm)
Proof
  conj_tac >> irule peak_stage_copy_closed >> rpt strip_tac
  >- (Cases_on `compile_store_memory_typed ce dst dty src sty a` >>
      simp[] >> metis_tac[peak_typed_copy_step]) >>
  Cases_on `compile_word_copy_loop_base src dst n sl dl ctor imm a` >>
  simp[] >> metis_tac[peak_extend_word_copy_step]
QED

(* Unfold only the outer compiler operation, not the operations queued in
   its continuation. Recursive definitions use separately proved rules. *)
fun peak_stage_expand defs =
  let
    fun head th =
      fst (strip_comb (lhs (snd (strip_forall (concl th)))))
    val rules = List.concat (map (fn th => BODY_CONJUNCTS (SPEC_ALL th)) defs)
    val indexed = map (fn th => (head th, th)) rules
  in
    fn g as (_,w) =>
      if same_const (fst (strip_comb w)) ``peak_expr_stage`` then
        let
          val opn = fst (strip_comb (rand w))
          val rws = map snd (List.filter (fn (f,_) => same_const f opn) indexed)
        in
          if null rws then NO_TAC g else
            (FIRST [CHANGED_TAC (pure_once_rewrite_tac rws),
              CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
              CHANGED_TAC (pure_once_rewrite_tac rws)]) g
        end
      else NO_TAC g
  end;

fun peak_stage_through defs rws =
  let val expand = peak_stage_expand defs in
    rpt (expand ORELSE peak_stage_step rws)
  end;

Theorem peak_stage_context_base[local,simp]:
  peak_expr_stage t p (compile_alloc_buffer n) /\
  peak_expr_stage t p (compile_imm_load_word ctor imm src) /\
  peak_expr_stage t p (compile_ptr_load ctor imm loc src) /\
  peak_expr_stage t p (compile_lit_byte_offset src off) /\
  peak_expr_stage t p (compile_copy_memory dst src n) /\
  peak_expr_stage t p (compile_copy_memory_dynamic dst src len) /\
  peak_expr_stage t p (compile_store_bytestring src dst) /\
  peak_expr_stage t p (compile_store_memory ce src dst dt st)
Proof
  rpt conj_tac >>
  peak_stage_through [compile_alloc_buffer_def, compile_imm_load_word_def,
    oneline compile_ptr_load_def, compile_lit_byte_offset_def,
    oneline compile_copy_memory_def, compile_store_memory_def,
    compile_copy_memory_dynamic_def, compile_store_bytestring_def,
    SIMP_RULE (srw_ss()) [compile_bytestring_rounded_len_def, comp_bind_assoc,
                         fragFuelTheory.comp_bind_return] compile_bytestring_copy_len_def] []
QED

Theorem peak_stage_imm_copy[local,simp]:
  !n off. peak_expr_stage t p (compile_imm_copy_to_memory ctor imm src dst n off)
Proof
  Induct_on `n` >> simp[compile_imm_copy_to_memory_def, peak_expr_stage_refl] >>
  peak_stage_tac [peak_stage_context_base]
QED

Theorem peak_stage_ensure_memory[local,simp]:
  peak_expr_stage t p (compile_ensure_in_memory src loc n wc ctor imm)
Proof
  peak_stage_through [compile_ensure_in_memory_def, compile_storage_to_memory_def,
    compile_transient_to_memory_def, compile_word_copy_loop_def,
    compile_word_copy_loop_op_def]
    [peak_stage_context_base, peak_stage_imm_copy, peak_stage_copies]
QED

Theorem peak_stage_unwrap[local,simp]:
  peak_expr_stage t p (unwrap_value ce vv)
Proof
  Cases_on `vv` >> simp[unwrap_value_def] >>
  peak_stage_tac [peak_stage_context_base, peak_stage_ensure_memory]
QED

Theorem peak_stage_ctx[local,simp]:
  peak_expr_stage t p (compile_ifexp_arm ce dst src vv) /\
  peak_expr_stage t p (invalid_expr_call ty)
Proof
  peak_stage_through [compile_ifexp_arm_def, exprCallBoundsTheory.invalid_expr_call_def]
    [peak_stage_context_base, peak_stage_unwrap]
QED

Theorem peak_stage_lower_value[local]:
  peak_expr_stage {} {} (cfn ce ty e) ==>
  peak_expr_stage t p (lower_value cfn ce ty e)
Proof
  strip_tac >> simp[lower_value_def] >>
  peak_stage_tac [peak_stage_ctx]
QED

Theorem peak_stage_bool_ops[local]:
  (!env aty ex. peak_expr_stage {} {} (cfn env aty ex)) ==>
  !es t p. exit IN t ==> peak_expr_stage t p (compile_bool_chain_ops cfn ce aand v exit es)
Proof
  strip_tac >> Induct_on `es`
  >- simp[compile_bool_chain_ops_def, peak_expr_stage_refl] >>
  Cases_on `es` >-
    (simp[compile_bool_chain_ops_def] >> peak_stage_tac [peak_stage_lower_value]) >>
  Cases_on `aand` >>
  simp[compile_bool_chain_ops_def, comp_ignore_bind_def, comp_bind_assoc, fragFuelTheory.comp_bind_return] >>
  peak_stage_tac [peak_stage_lower_value]
QED

Theorem peak_stage_store_byte_chunks[local]:
  !p bs off t q. peak_expr_stage t q (compile_store_byte_chunks p bs off)
Proof
  recInduct compile_store_byte_chunks_ind >> rpt strip_tac >>
  simp[Once compile_store_byte_chunks_def] >> peak_stage_tac [] >>
  fs[] >> metis_tac[]
QED

Theorem peak_stage_literal[local]:
  peak_expr_stage t p (compile_literal_vv ty lit)
Proof
  `!bs n t p. peak_expr_stage t p (compile_bytelike_literal bs n)` by
    (simp[compile_bytelike_literal_def] >>
     peak_stage_tac [peak_stage_context_base, peak_stage_store_byte_chunks]) >>
  Cases_on `lit` >> simp[compile_literal_vv_def, peak_expr_stage_refl] >>
  TRY (rename1 `BoolL b` >> Cases_on `b` >> simp[compile_literal_vv_def, peak_expr_stage_refl]) >>
  peak_stage_tac []
QED

Theorem peak_stage_struct_lit[local]:
  (!env aty ex. peak_expr_stage {} {} (cfn env aty ex)) ==>
  !fs off t p. peak_expr_stage t p (compile_struct_lit cfn ce ty fs buf off)
Proof
  strip_tac >> Induct_on `fs`
  >- simp[compile_struct_lit_def, peak_expr_stage_refl] >>
  gen_tac >> PairCases_on `h` >> simp[compile_struct_lit_def] >>
  peak_stage_tac [peak_stage_context_base, peak_stage_unwrap]
QED

Theorem peak_stage_addr_base[local]:
  peak_expr_stage t p (compile_mapping_subscript bptr k) /\
  peak_expr_stage t p (compile_tuple_subscript bptr off) /\
  peak_expr_stage t p (compile_bytestring_hash bptr) /\
  peak_expr_stage t p (compile_snapshot_vv ce copy vv) /\
  peak_expr_stage t p (compile_name_vv ce ty id) /\
  peak_expr_stage t p (compile_dynarray_pop arr ws sz ctor imm loc)
Proof
  peak_stage_through [compile_mapping_subscript_def, compile_tuple_subscript_def,
    compile_bytestring_hash_def, compile_snapshot_vv_def, compile_materialize_vv_def,
    compile_name_vv_def, compile_dynarray_pop_def, oneline compile_ptr_store_def,
    compile_imm_store_word_def]
    [peak_stage_context_base, peak_stage_unwrap]
QED

Theorem peak_stage_array_subscript[local]:
  peak_expr_stage t p
    (compile_array_subscript bptr i dyn n ws sz sigidx (compile_ptr_load ctor imm loc))
Proof
  simp[compile_array_subscript_def] >> peak_stage_tac [peak_stage_context_base]
QED

Theorem peak_stage_mapping_key[local]:
  peak_expr_stage {} {} (cfn ce (expr_type e) e) ==>
  peak_expr_stage t p (lower_mapping_key cfn ce kt e)
Proof
  strip_tac >> simp[lower_mapping_key_def] >>
  peak_stage_tac [peak_stage_addr_base, peak_stage_lower_value]
QED

Theorem peak_stage_subscript[local]:
  (!env aty ex. peak_expr_stage {} {} (cfn env aty ex)) ==>
  peak_expr_stage t p (compile_subscript cfn ce rt ty b i) /\
  peak_expr_stage t p (compile_attribute cfn ce rt ty b fld)
Proof
  strip_tac >> simp[compile_subscript_def, compile_attribute_def] >>
  peak_stage_tac [peak_stage_addr_base, peak_stage_array_subscript,
                  peak_stage_lower_value, peak_stage_mapping_key]
QED

Theorem peak_stage_target_ref[local]:
  (!env aty ex. peak_expr_stage {} {} (cfn env aty ex)) ==>
  !bt t p. peak_expr_stage t p (compile_target_reference cfn ce bt)
Proof
  strip_tac >> ho_match_mp_tac targetPlaceSimCasesBaseTheory.base_assignment_target_induct >>
  simp[compile_target_reference_def] >>
  peak_stage_tac [peak_stage_addr_base, peak_stage_array_subscript,
                  peak_stage_lower_value, peak_stage_mapping_key]
QED

Theorem peak_uncurry_bind[local]:
  UNCURRY f (m a) = comp_bind m f a
Proof
  Cases_on `m a` >> simp[comp_bind_def]
QED

val peak_stage_vals =
  [oneline as_stack_val_def, oneline as_ptr_val_def,
   pairTheory.pair_CASE_UNCURRY, combinTheory.C_THM, peak_uncurry_bind];

Theorem peak_stage_mod_names[local]:
  peak_expr_stage t p (compile_addmod_names ce rt aty a bty b mty m) /\
  peak_expr_stage t p (compile_mulmod_names ce rt aty a bty b mty m) /\
  peak_expr_stage t p (compile_powmod256_names ce rt aty a bty b)
Proof
  peak_stage_through [compile_addmod_names_def, compile_mulmod_names_def,
    compile_powmod256_names_def, builtinMathTheory.compile_addmod_def,
    builtinMathTheory.compile_mulmod_def, builtinMathTheory.compile_pow_mod256_def]
    (peak_stage_addr_base :: peak_stage_unwrap :: peak_stage_vals)
QED

Theorem peak_stage_expr_body[local]:
  (!env aty ex. peak_expr_stage {} {} (cfn env aty ex)) /\
  (!rt aty bi args. peak_expr_stage {} {} (bfn ce rt aty bi args)) /\
  (!vt aty tb rt args. peak_expr_stage {} {} (tfn ce vt aty tb rt args)) /\
  (!rt (aty:type) target args (d:expr option).
    peak_expr_stage {} {} (compile_call cfn ce rt aty target args d)) ==>
  peak_expr_stage {} {} (compile_expr_body cfn bfn tfn ce ty e)
Proof
  strip_tac >> pop_assum (mk_asm "call") >> Cases_on `e`
  >~ [`compile_expr_body _ _ _ _ _ (IfExp _ _ _ _)`] >-
    (irule peak_stage_ifexp >> simp[peak_stage_lower_value, peak_stage_ctx])
  >~ [`compile_expr_body _ _ _ _ _ (Builtin _ _ _)`] >-
    (rename1 `compile_expr_body _ _ _ _ _ (Builtin _ bi args)` >>
     Cases_on `exprSimHypsDefs$names_builtin bi args`
     >- (qpat_x_assum `exprSimHypsDefs$names_builtin _ _` mp_tac >>
         map_every qid_spec_tac [`args`, `bi`] >>
         recInduct exprSimHypsDefsTheory.names_builtin_ind >>
         simp[exprSimHypsDefsTheory.names_builtin_def] >>
         rpt strip_tac >> CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV[GSYM ETA_AX])) >>
         pure_rewrite_tac[compile_expr_body_def] >>
         simp[SF ETA_ss, peak_stage_mod_names]) >>
     `compile_expr_body cfn bfn tfn ce ty (Builtin t bi args) = bfn ce t ty bi args` by
       simp[FUN_EQ_THM, exprSimHypsDefsTheory.compile_expr_body_builtin_dispatch] >>
     gvs[]) >>
  CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV[GSYM ETA_AX])) >>
  pure_rewrite_tac[compile_expr_body_def] >>
  simp[LET_THM, SF ETA_ss] >>
  peak_stage_through [compile_get_target_ptr_def]
    [peak_stage_context_base, peak_stage_literal, peak_stage_addr_base,
     peak_stage_target_ref, peak_stage_subscript, peak_stage_struct_lit,
     peak_uncurry_bind] >>
  asm "call" MATCH_ACCEPT_TAC
QED

Theorem peak_stage_abi_static[local]:
  peak_expr_stage t p (compile_abi_encode_static dst src) /\
  peak_expr_stage t p (compile_abi_encode_static_info dst src info) /\
  peak_expr_stage t p (compile_abi_zero_pad dst len mask)
Proof
  peak_stage_through [compile_abi_encode_static_def,
    oneline compile_abi_encode_static_info_def, compile_abi_zero_pad_def] []
QED

Theorem peak_stage_abi_static_loop[local]:
  peak_expr_stage t p (compile_abi_encode_dyn_static_loop dst src info asz msz len)
Proof
  simp[compile_abi_encode_dyn_static_loop_def] >>
  peak_stage_tac [peak_stage_abi_static, peak_stage_context_base]
QED

Theorem peak_stage_abi_encode[local]:
  (!dst src ci dyn off dp t p.
    peak_expr_stage t p (compile_abi_encode_child dst src ci dyn off dp)) /\
  (!dst src info t p. peak_expr_stage t p (compile_abi_encode_to_buf dst src info)) /\
  (!dst src elems so ho dp t p.
    peak_expr_stage t p (compile_abi_encode_complex_elems dst src elems so ho dp)) /\
  (!dst src ei asz msz len t p.
    peak_expr_stage t p (compile_abi_encode_dyn_loop dst src ei asz msz len))
Proof
  ho_match_mp_tac compile_abi_encode_child_ind >>
  rpt conj_tac >> rpt gen_tac >> rpt strip_tac >>
  simp[Once compile_abi_encode_child_def] >>
  peak_stage_tac [peak_stage_abi_static, peak_stage_abi_static_loop, peak_stage_context_base] >>
  gvs[] >> metis_tac[ADD_COMM]
QED

Theorem peak_stage_abi_decode_helpers[local]:
  (opc = MLOAD \/ opc = CALLDATALOAD) ==>
  peak_expr_stage t p (compile_abi_clamp_basetype v clamp) /\
  peak_expr_stage t p (compile_abi_dec_addr base_ptr' pos) /\
  peak_expr_stage t p (compile_abi_decode_range_check lo hi lim) /\
  peak_expr_stage t p (compile_getelemptr_abi src dyn off opc base_ptr' hi) /\
  peak_expr_stage t p (compile_abi_decode_dyn_elem_ptr opc base_ptr' src srcptr hi sz)
Proof
  strip_tac >> gvs[] >> Cases_on `clamp` >> simp[compile_abi_clamp_basetype_def] >>
  peak_stage_through [compile_abi_int_clamp_def, compile_abi_bytes_clamp_def,
    compile_abi_dec_addr_def, compile_abi_decode_range_check_def,
    compile_getelemptr_abi_def, compile_abi_decode_dyn_elem_ptr_def, compile_abi_decode_ptr_bound_def] []
QED

Theorem peak_stage_abi_decode[local]:
  (!dst src opc bop hi info t p. (opc = MLOAD \/ opc = CALLDATALOAD) ==>
    peak_expr_stage t p (compile_abi_decode_to_buf dst src opc bop hi info)) /\
  (!dst src opc bop hi elems ao vo t p. (opc = MLOAD \/ opc = CALLDATALOAD) ==>
    peak_expr_stage t p (compile_abi_decode_complex_elems dst src opc bop hi elems ao vo)) /\
  (!dst src opc bop hi ei asz msz ip cnt t p. (opc = MLOAD \/ opc = CALLDATALOAD) ==>
    peak_expr_stage t p (compile_abi_decode_dyn_loop dst src opc bop hi ei asz msz ip cnt))
Proof
  ho_match_mp_tac compile_abi_decode_to_buf_ind >>
  rpt conj_tac >> rpt gen_tac >> rpt strip_tac >> gvs[] >>
  simp[Once compile_abi_decode_to_buf_def, compile_abi_decode_static_def,
       compile_abi_decode_end_check_def] >>
  peak_stage_tac [peak_stage_context_base, peak_stage_abi_decode_helpers] >>
  gvs[] >> metis_tac[ADD_COMM]
QED

Theorem peak_stage_abi_rows[local]:
  !rows dst cur off t p.
    peak_expr_stage t p (compile_abi_encode_value_rows ce dst cur off rows)
Proof
  Induct_on `rows` >- simp[compile_abi_encode_value_rows_def, peak_expr_stage_refl] >>
  gen_tac >> PairCases_on `h` >> simp[compile_abi_encode_value_rows_def] >>
  peak_stage_tac [peak_stage_context_base, peak_stage_unwrap, peak_stage_abi_encode]
QED

Theorem peak_stage_abi_payload[local]:
  peak_expr_stage t p (compile_abi_encode_values_to_buf ce dst rows) /\
  peak_expr_stage t p (compile_abi_encode_payload ce single vals tys dst) /\
  peak_expr_stage t p (builtinAbi$lower_abi_decode src info lo hi sz)
Proof
  peak_stage_through [compile_abi_encode_values_to_buf_def, compile_abi_encode_payload_def,
    builtinAbiTheory.lower_abi_decode_def]
    [peak_stage_context_base, peak_stage_unwrap, peak_stage_abi_rows,
     peak_stage_abi_encode, peak_stage_abi_decode]
QED

Theorem peak_stage_abi_lower_encode[local]:
  (!dst t p. peak_expr_stage t p (encode dst)) ==>
  peak_expr_stage t p (builtinAbi$lower_abi_encode mid sz encode)
Proof
  strip_tac >> simp[builtinAbiTheory.lower_abi_encode_def] >>
  peak_stage_tac [peak_stage_context_base]
QED

Theorem peak_stage_ext_args[local]:
  (!env aty ex. peak_expr_stage {} {} (cfn env aty ex)) ==>
  !es tys t p. peak_expr_stage t p (compile_ext_call_args cfn ce kws tys es)
Proof
  strip_tac >> Induct_on `es`
  >- (Cases_on `tys` >> simp[compile_ext_call_args_def, peak_expr_stage_refl]) >>
  gen_tac >> Cases_on `tys` >> simp[compile_ext_call_args_def] >>
  peak_stage_tac [peak_stage_addr_base]
QED

Theorem peak_stage_ext_kwargs[local]:
  (!env aty ex. peak_expr_stage {} {} (cfn env aty ex)) ==>
  !es ks rt t p. peak_expr_stage t p (compile_ext_call_kwargs cfn ce rt ks es)
Proof
  strip_tac >> Induct_on `es`
  >- (Cases_on `ks` >> simp[compile_ext_call_kwargs_def, peak_expr_stage_refl]) >>
  gen_tac >> Cases_on `ks` >> simp[compile_ext_call_kwargs_def] >>
  peak_stage_through [compile_ext_call_kwarg_def, compile_materialize_vv_def]
    [peak_stage_context_base, peak_stage_unwrap, peak_stage_lower_value]
QED

Theorem peak_stage_intcall_args[local]:
  (!env aty ex. peak_expr_stage {} {} (cfn env aty ex)) ==>
  !es flags tys t p.
    peak_expr_stage t p (compile_stage_intcall_args cfn ce es flags tys)
Proof
  strip_tac >> Induct_on `es`
  >- simp[compile_stage_intcall_args_def, peak_expr_stage_refl] >>
  gen_tac >> Cases_on `flags` >> Cases_on `tys` >>
  simp[compile_stage_intcall_args_def] >> rpt gen_tac >>
  TRY (rename1 `compile_stage_intcall_args _ _ (_::_) (fl::_) (_::_)` >> Cases_on `fl`) >>
  simp[compile_stage_intcall_args_def] >>
  peak_stage_tac ([peak_stage_unwrap, peak_stage_lower_value] @ peak_stage_vals)
QED

Theorem peak_stage_multi_exprs[local]:
  (!env aty ex. peak_expr_stage {} {} (cfn env aty ex)) ==>
  !es t p. peak_expr_stage t p (compile_multi_exprs cfn ce es)
Proof
  strip_tac >> Induct_on `es` >>
  simp[compile_multi_exprs_def, peak_expr_stage_refl] >>
  peak_stage_tac [peak_stage_lower_value]
QED

Theorem peak_stage_store_results[local]:
  !ops off t p. peak_expr_stage t p (store_multi_results dst ops off)
Proof
  Induct_on `ops` >> simp[store_multi_results_def, peak_expr_stage_refl] >>
  peak_stage_tac []
QED

Theorem peak_stage_fresh_vars[local]:
  !n t p. peak_expr_stage t p (fresh_vars n)
Proof
  Induct_on `n` >> simp[fresh_vars_def, peak_expr_stage_refl] >>
  peak_stage_tac []
QED

Theorem peak_stage_invoke[local]:
  peak_expr_stage t p (emit_multi_op INVOKE args n)
Proof
  peak_stage_through [emit_multi_op_def] [peak_stage_fresh_vars]
QED

Theorem peak_stage_select[local]:
  peak_expr_stage t p (builtinSimple$compile_select cond a b)
Proof
  peak_stage_through [builtinSimpleTheory.compile_select_def] []
QED

Theorem peak_stage_raw_call[local]:
  peak_expr_stage t p (builtinSystem$compile_raw_call_outbuf n) /\
  peak_expr_stage t p builtinSystem$compile_msg_data_to_memory /\
  peak_expr_stage t p (builtinSystem$compile_raw_revert data) /\
  peak_expr_stage t p (builtinSystem$compile_selfdestruct dst) /\
  peak_expr_stage t p (builtinSystem$compile_raw_call_finish dest data len gas v
    ct n reverts outval outptr)
Proof
  Cases_on `ct` >>
  peak_stage_through [builtinSystemTheory.compile_raw_call_outbuf_def,
    builtinSystemTheory.compile_msg_data_to_memory_def, compile_alloc_dynamic_def,
    builtinSystemTheory.compile_raw_revert_def, builtinSystemTheory.compile_selfdestruct_def,
    builtinSystemTheory.compile_raw_call_finish_def] [peak_stage_select]
QED

Theorem peak_stage_ext_return[local]:
  peak_expr_stage t p (compile_extcodesize_check a) /\
  peak_expr_stage t p (compile_return_value_decode lo hi) /\
  peak_expr_stage t p (compile_default_return_path ce rt dty buf res d a chk lo hi info)
Proof
  peak_stage_through [compile_extcodesize_check_def, compile_return_value_decode_def,
    compile_default_return_path_def] [peak_stage_select, peak_stage_abi_decode]
QED

Theorem peak_stage_external_call[local]:
  peak_expr_stage t p (compile_external_call_kwargs ce a vals tys asz mid rsz
    mins memsz static v gas skip has d rt dty info)
Proof
  peak_stage_through [compile_external_call_kwargs_def]
    [peak_stage_ext_return, peak_stage_abi_payload, peak_stage_abi_decode]
QED

Theorem peak_stage_create_primitives[local]:
  peak_expr_stage t p (builtinCreate$compile_check_create_result res rof) /\
  peak_expr_stage t p (builtinCreate$compile_create_proxy_buf a) /\
  peak_expr_stage t p (builtinCreate$compile_create_dispatch dst len v salt rof) /\
  peak_expr_stage t p (builtinCreate$compile_create_copy a v salt rof) /\
  peak_expr_stage t p (builtinCreate$compile_create_blueprint_check ilit a off) /\
  peak_expr_stage t p (builtinCreate$compile_create_blueprint_append a v salt off sz dst len rof)
Proof
  peak_stage_through [builtinCreateTheory.compile_check_create_result_def,
    builtinCreateTheory.compile_create_proxy_buf_def,
    builtinCreateTheory.compile_create_dispatch_def, builtinCreateTheory.compile_create_copy_def,
    builtinCreateTheory.compile_create_blueprint_check_def,
    builtinCreateTheory.compile_create_blueprint_append_def, compile_alloc_dynamic_def] []
QED

Theorem peak_stage_create_input[local]:
  peak_expr_stage t p (compile_create_snapshot ce vv ty)
Proof
  peak_stage_through [compile_create_snapshot_def, compile_slot_to_memory_def,
    compile_word_copy_loop_def, compile_word_copy_loop_op_def]
    [peak_stage_copies, peak_stage_imm_copy]
QED

Theorem peak_stage_create_salt[local]:
  (!env aty ex. peak_expr_stage {} {} (cfn env aty ex)) ==>
  peak_expr_stage t p (compile_create_salt cfn ce salt)
Proof
  strip_tac >> Cases_on `salt` >> simp[compile_create_salt_def, peak_expr_stage_refl] >>
  peak_stage_tac [peak_stage_lower_value]
QED

Theorem peak_stage_create_ctor_args[local]:
  (!env aty ex. peak_expr_stage {} {} (cfn env aty ex)) ==>
  !es t p. peak_expr_stage t p (compile_create_ctor_args cfn ce es)
Proof
  strip_tac >> Induct_on `es` >>
  simp[compile_create_ctor_args_def, peak_expr_stage_refl] >>
  peak_stage_tac [peak_stage_addr_base]
QED

Theorem peak_stage_create_prepare[local]:
  (!env aty ex. peak_expr_stage {} {} (cfn env aty ex)) ==>
  peak_expr_stage t p (compile_create_blueprint_args cfn ce raw later es) /\
  peak_expr_stage t p (compile_raw_create cfn ce bytecode v es salt rof)
Proof
  strip_tac >> conj_tac
  >- (Cases_on `raw` >> simp[compile_create_blueprint_args_def] >>
      peak_stage_tac [peak_stage_addr_base, peak_stage_create_ctor_args, peak_stage_abi_payload]) >>
  simp[compile_raw_create_def] >>
  peak_stage_tac [peak_stage_create_input, peak_stage_create_ctor_args,
    peak_stage_abi_payload, peak_stage_lower_value, peak_stage_create_salt,
    peak_stage_create_primitives]
QED

Theorem peak_stage_create_call[local]:
  (!env aty ex. peak_expr_stage {} {} (cfn env aty ex)) ==>
  peak_expr_stage t p (compile_create_call cfn ce ck has_salt rof args)
Proof
  strip_tac >> Cases_on `ck` >> simp[compile_create_call_def] >>
  peak_stage_tac [peak_stage_create_prepare, peak_stage_create_primitives,
    peak_stage_lower_value, peak_stage_create_salt]
QED

Theorem peak_stage_send[local]:
  peak_expr_stage t p (compile_send addr value gas)
Proof
  peak_stage_through [builtinSystemTheory.compile_send_def] [peak_stage_context_base]
QED

Theorem peak_stage_call[local]:
  (!env aty ex. peak_expr_stage {} {} (cfn env aty ex)) ==>
  peak_expr_stage {} {} (compile_call cfn ce rt (aty:type) target args (d:expr option))
Proof
  strip_tac >> Cases_on `target` >>
  all_tac >~ [`compile_call _ _ _ _ (ExtCall _ _ sigdata _) _ _`] >-
    (PairCases_on `sigdata` >>
     CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV[GSYM ETA_AX])) >>
     pure_rewrite_tac[compile_call_def] >>
     peak_stage_tac ([peak_stage_ext_args, peak_stage_ext_kwargs,
       peak_stage_lower_value, peak_stage_external_call] @ peak_stage_vals)) >>
  all_tac >~ [`compile_call _ _ _ _ RawLog _ _`] >-
    (Cases_on `args` >> TRY (Cases_on `t` >> TRY (Cases_on `t'`)) >>
     CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV[GSYM ETA_AX])) >>
     pure_rewrite_tac[compile_call_def] >>
     peak_stage_tac ([peak_stage_multi_exprs, peak_stage_lower_value] @ peak_stage_vals)) >>
  CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV[GSYM ETA_AX])) >>
  pure_rewrite_tac[compile_call_def] >>
  peak_stage_tac ([peak_stage_intcall_args, peak_stage_invoke, peak_stage_store_results,
    peak_stage_ext_kwargs, peak_stage_lower_value, peak_stage_raw_call,
    peak_stage_create_call, peak_stage_send] @ peak_stage_vals)
QED

Theorem peak_stage_convert[local]:
  peak_expr_stage t p (compile_type_convert v conversion)
Proof
  Cases_on `conversion` >> simp[compile_type_convert_def] >>
  peak_stage_through [compile_int_clamp_def, load_bytestring_as_word_def] []
QED

Theorem peak_stage_zero_words[local]:
  !n t p. peak_expr_stage t p (builtinSimple$compile_zero_words bptr n)
Proof
  Induct_on `n` >> simp[builtinSimpleTheory.compile_zero_words_def, peak_expr_stage_refl] >>
  peak_stage_tac []
QED

Theorem peak_stage_type_support[local]:
  peak_expr_stage t p (compile_bytestring_widen_copy dst_size v src_size) /\
  peak_expr_stage t p (builtinSimple$compile_builtin_empty_complex sz flag) /\
  peak_expr_stage t p (builtinBytes$compile_bytestring_src v) /\
  peak_expr_stage t p (builtinBytes$compile_extract32_load len v off) /\
  peak_expr_stage t p (compile_clamp_basetype v ty)
Proof
  peak_stage_through [compile_bytestring_widen_copy_def,
    builtinSimpleTheory.compile_builtin_empty_complex_def,
    builtinBytesTheory.compile_bytestring_src_def, builtinBytesTheory.compile_extract32_load_def,
    builtinBytesTheory.compile_assert_slice_bounds_def, oneline compile_clamp_basetype_def,
    clamp_and_return_def, compile_clamp_def]
    [peak_stage_context_base, peak_stage_zero_words]
QED

Theorem peak_stage_type_body[local]:
  (!env aty ex. peak_expr_stage {} {} (cfn env aty ex)) ==>
  peak_expr_stage {} {} (compile_type_builtin_dispatch_body cfn ce vt ty tb rt args)
Proof
  strip_tac >> Cases_on `tb` >>
  CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV[GSYM ETA_AX])) >>
  pure_rewrite_tac[compile_type_builtin_dispatch_body_def] >>
  simp[LET_THM, SF ETA_ss] >>
  peak_stage_through [compile_abi_encode_args_def]
    ([peak_stage_ext_args, peak_stage_type_support, peak_stage_convert,
      peak_stage_lower_value, peak_stage_abi_payload, peak_stage_abi_lower_encode,
      peak_stage_unwrap] @ peak_stage_vals)
QED

Theorem peak_stage_make_tuple[local]:
  (!env aty ex. peak_expr_stage {} {} (cfn env aty ex)) ==>
  !es tys off t p. peak_expr_stage t p (compile_make_tuple cfn ce es tys dst off)
Proof
  strip_tac >> Induct_on `es`
  >- simp[compile_make_tuple_def, peak_expr_stage_refl] >>
  gen_tac >> Cases_on `tys` >> simp[compile_make_tuple_def, peak_expr_stage_refl] >>
  peak_stage_tac [peak_stage_unwrap]
QED

Theorem peak_stage_make_elems[local]:
  (!env aty ex. peak_expr_stage {} {} (cfn env aty ex)) ==>
  !es idx t p. peak_expr_stage t p (compile_make_array_elems cfn ce es ty sz lw dst idx)
Proof
  strip_tac >> Induct_on `es` >>
  simp[compile_make_array_elems_def, peak_expr_stage_refl] >>
  peak_stage_tac [peak_stage_unwrap]
QED

Theorem peak_stage_concat[local]:
  (!env aty ex. peak_expr_stage {} {} (cfn env aty ex)) ==>
  !es infos t p. peak_expr_stage t p (compile_concat cfn ce es dst infos off)
Proof
  strip_tac >> Induct_on `es`
  >- simp[compile_concat_def, peak_expr_stage_refl] >>
  gen_tac >> Cases_on `infos` >> simp[compile_concat_def, peak_expr_stage_refl] >>
  rename1 `peak_expr_stage _ _ (compile_concat _ _ _ _ (info::_) _)` >>
  PairCases_on `info` >> simp[compile_concat_def] >>
  peak_stage_tac [peak_stage_lower_value]
QED

Theorem peak_stage_member_fold[local]:
  (!es t p. peak_expr_stage t p (emit_membership_eqs needle es)) /\
  (!es v t p. peak_expr_stage t p (fold_membership_or v es)) /\
  (!es v t p. peak_expr_stage t p (fold_membership_and v es))
Proof
  rpt conj_tac >> Induct_on `es` >>
  simp[emit_membership_eqs_def, fold_membership_or_def, fold_membership_and_def,
       peak_expr_stage_refl] >> peak_stage_tac []
QED

Theorem peak_stage_member_list[local]:
  peak_expr_stage t p (compile_list_membership_in needle es) /\
  peak_expr_stage t p (compile_list_membership_notin needle es)
Proof
  conj_tac
  >- (simp[compile_list_membership_in_def] >> irule peak_expr_stage_bind >>
      simp[peak_stage_member_fold] >> gen_tac >> Cases_on `x` >>
      simp[peak_expr_stage_refl, peak_stage_member_fold]) >>
  peak_stage_through [compile_list_membership_notin_def] [peak_stage_member_fold]
QED

Theorem peak_stage_member_loop[local]:
  (!a t' p'. peak_expr_stage t' p' (loader a)) ==>
  peak_expr_stage t p (compile_array_membership_loop needle arr len sz off loader bound yes)
Proof
  strip_tac >>
  peak_stage_through [compile_array_membership_loop_def] []
QED

Theorem peak_stage_member_array[local]:
  peak_expr_stage t p (compile_var_array_membership ce needle vv ty yes)
Proof
  peak_stage_through [compile_var_array_membership_def] [peak_stage_member_loop]
QED

Theorem peak_stage_safe_arith[local]:
  peak_expr_stage t p (compile_safe_add x y ty) /\
  peak_expr_stage t p (compile_safe_sub x y ty) /\
  peak_expr_stage t p (compile_safe_mul x y ty) /\
  peak_expr_stage t p (compile_safe_div x y ty) /\
  peak_expr_stage t p (compile_safe_decimal_div x y n ty) /\
  peak_expr_stage t p (compile_safe_mod x y ty) /\
  peak_expr_stage t p (compile_safe_pow x y ty bl el)
Proof
  peak_stage_through [compile_safe_add_def, compile_safe_sub_def, compile_safe_mul_def,
    compile_mul_overflow_check_def, compile_safe_div_def, compile_safe_decimal_div_def,
    compile_safe_mod_def, compile_safe_pow_def, clamp_and_return_def, compile_clamp_def] []
QED

Theorem peak_stage_binop[local]:
  peak_expr_stage t p (compile_binop opn x y ty bl el)
Proof
  Cases_on `opn` >> simp[compile_binop_def, peak_stage_safe_arith] >>
  peak_stage_through [compile_compare_def, wrap_truncate_def] [peak_stage_safe_arith, peak_stage_select]
QED

Theorem peak_stage_builtin_hash[local]:
  peak_expr_stage t p (builtinHashing$compile_keccak256_word v) /\
  peak_expr_stage t p (builtinHashing$compile_keccak256_bytes v) /\
  peak_expr_stage t p (builtinHashing$compile_keccak256_bytesm v n) /\
  peak_expr_stage t p (builtinHashing$compile_sha256_word v) /\
  peak_expr_stage t p (builtinHashing$compile_sha256_bytes v) /\
  peak_expr_stage t p (builtinHashing$compile_sha256_bytesm v n) /\
  peak_expr_stage t p (builtinHashing$compile_method_id_runtime ty v flag)
Proof
  peak_stage_through [builtinHashingTheory.compile_keccak256_word_def,
    builtinHashingTheory.compile_keccak256_bytes_def, builtinHashingTheory.compile_keccak256_bytesm_def,
    builtinHashingTheory.compile_sha256_word_def, builtinHashingTheory.compile_sha256_bytes_def,
    builtinHashingTheory.compile_sha256_bytesm_def, builtinHashingTheory.compile_method_id_runtime_def,
    oneline builtinHashingTheory.compile_method_id_hash_def] [] >>
  rename1 `peak_expr_stage _ _ (bound_CASE b _ _)` >> Cases_on `b` >>
  simp[] >> peak_stage_through [builtinHashingTheory.compile_keccak256_bytesm_def,
    builtinHashingTheory.compile_keccak256_bytes_def] []
QED

Theorem peak_stage_builtin_slice[local]:
  peak_expr_stage t p (builtinBytes$compile_slice_calldata src len n) /\
  peak_expr_stage t p (builtinBytes$compile_slice_code src len n) /\
  peak_expr_stage t p (builtinBytes$compile_slice_extcode a src len n) /\
  peak_expr_stage t p (builtinBytes$compile_slice_data n0 src off len n)
Proof
  peak_stage_through [builtinBytesTheory.compile_slice_calldata_def,
    builtinBytesTheory.compile_slice_code_def, builtinBytesTheory.compile_slice_extcode_def,
    builtinBytesTheory.compile_slice_data_def, builtinBytesTheory.compile_slice_out_buf_def,
    builtinBytesTheory.compile_assert_slice_bounds_def] []
QED

Theorem peak_stage_builtin_misc[local]:
  peak_expr_stage t p (builtinMisc$compile_ecrecover x y z v) /\
  peak_expr_stage t p (builtinMisc$compile_ecadd_points x y) /\
  peak_expr_stage t p (builtinMisc$compile_ecmul_point x y) /\
  peak_expr_stage t p (builtinMisc$compile_blockhash x) /\
  peak_expr_stage t p (builtinMisc$compile_blobhash x) /\
  peak_expr_stage t p (builtinMisc$compile_ceil x n) /\
  peak_expr_stage t p (builtinMisc$compile_floor x n) /\
  peak_expr_stage t p (builtinMisc$compile_as_wei_value_int x n sg) /\
  peak_expr_stage t p (builtinMisc$compile_as_wei_value_decimal x n divr) /\
  peak_expr_stage t p (builtinStrings$compile_uint2str x n sz)
Proof
  peak_stage_through [builtinMiscTheory.compile_ecrecover_def,
    builtinMiscTheory.compile_ecadd_points_def, builtinMiscTheory.compile_ecmul_point_def,
    builtinMiscTheory.compile_blockhash_def, builtinMiscTheory.compile_blobhash_def,
    builtinMiscTheory.compile_ceil_def, builtinMiscTheory.compile_floor_def,
    builtinMiscTheory.compile_as_wei_value_int_def, builtinMiscTheory.compile_as_wei_value_decimal_def,
    builtinStringsTheory.compile_uint2str_def] [peak_stage_select]
QED

Theorem peak_stage_builtin_simple[local]:
  peak_expr_stage t p (compile_invert v ty ce) /\
  peak_expr_stage t p (compile_neg v ty) /\
  peak_expr_stage t p (builtinSimple$compile_builtin_abs v) /\
  peak_expr_stage t p (compile_env_var item) /\
  peak_expr_stage t p builtinSimple$compile_builtin_calldatasize /\
  peak_expr_stage t p (builtinSimple$compile_builtin_len ctor imm v loc) /\
  peak_expr_stage t p (builtinMath$compile_addmod v y z) /\
  peak_expr_stage t p (builtinMath$compile_mulmod v y z) /\
  peak_expr_stage t p (builtinMath$compile_pow_mod256 v y)
Proof
  Cases_on `item` >>
  peak_stage_through [oneline compile_invert_def, compile_neg_def,
    builtinSimpleTheory.compile_builtin_abs_def, compile_env_var_def,
    builtinSimpleTheory.compile_builtin_calldatasize_def, builtinSimpleTheory.compile_builtin_len_def,
    builtinMathTheory.compile_addmod_def, builtinMathTheory.compile_mulmod_def,
    builtinMathTheory.compile_pow_mod256_def] [peak_stage_select]
QED

Theorem peak_stage_acc[local]:
  (!env aty ex. peak_expr_stage {} {} (cfn env aty ex)) ==>
  peak_expr_stage t p (compile_acc cfn ce addr item)
Proof
  strip_tac >> Cases_on `item` >>
  peak_stage_through [compile_acc_def] [peak_stage_lower_value]
QED

Theorem peak_stage_shift[local]:
  peak_expr_stage t p (compile_shift x y signed signed_amount)
Proof
  peak_stage_through [builtinMathTheory.compile_shift_def] [peak_stage_select]
QED

Theorem peak_stage_builtin_body[local]:
  (!env aty ex. peak_expr_stage {} {} (cfn env aty ex)) ==>
  peak_expr_stage {} {} (compile_builtin_dispatch_body cfn ce rt ty bi args)
Proof
  strip_tac >> Cases_on `bi` >>
  CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV[GSYM ETA_AX])) >>
  pure_rewrite_tac[compile_builtin_dispatch_body_def] >>
  simp[LET_THM, SF ETA_ss] >>
  peak_stage_through [compile_make_array_def]
    ([peak_stage_lower_value, peak_stage_acc, peak_stage_unwrap,
      peak_stage_builtin_simple, peak_stage_builtin_hash, peak_stage_builtin_misc,
      peak_stage_builtin_slice, peak_stage_type_support, peak_stage_addr_base,
      peak_stage_multi_exprs, peak_stage_member_array, peak_stage_member_list,
      peak_stage_binop, peak_stage_bool_ops, peak_stage_literal, peak_stage_shift,
      peak_stage_concat, peak_stage_make_tuple, peak_stage_make_elems] @ peak_stage_vals)
QED

Definition peak_expr_root_def[local]:
  peak_expr_root a b c <=> b = c /\ peak_expr_step {} {} a b
End

Theorem peak_expr_stage_frame[local]:
  symbolic_frame peak_expr_root m <=> peak_expr_stage {} {} m
Proof
  simp[symbolic_frame_def, peak_expr_root_def, peak_expr_stage_def] >> eq_tac
  >- (rpt strip_tac >> first_x_assum irule >>
      simp[peak_expr_step_def, peak_target_refl, added_labels_def,
           added_insts_def, DROP_LENGTH_TOO_LONG]) >>
  rpt strip_tac >> drule peak_expr_step_ok >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  drule_all peak_expr_step_seq >> simp[]
QED

Theorem peak_stage_expr_induction[local]:
  (!cfn bfn tfn ce ty e.
    (!env aty child. peak_expr_stage {} {} (cfn env aty child)) /\
    (!rt aty bi args. peak_expr_stage {} {} (bfn ce rt aty bi args)) /\
    (!vt aty tb rt args. peak_expr_stage {} {} (tfn ce vt aty tb rt args)) ==>
    peak_expr_stage {} {} (compile_expr_body cfn bfn tfn ce ty e)) /\
  (!cfn ce rt ty bi args.
    (!env aty child. peak_expr_stage {} {} (cfn env aty child)) ==>
    peak_expr_stage {} {} (compile_builtin_dispatch_body cfn ce rt ty bi args)) /\
  (!cfn ce vt ty tb rt args.
    (!env aty child. peak_expr_stage {} {} (cfn env aty child)) ==>
    peak_expr_stage {} {} (compile_type_builtin_dispatch_body cfn ce vt ty tb rt args)) ==>
  !ce ty e. peak_expr_stage {} {} (compile_expr ce ty e)
Proof
  mp_tac (Q.ISPEC `peak_expr_root` (Q.GEN `R` symbolic_frame_expr)) >>
  simp[peak_expr_stage_frame, peak_stage_ctx] >> metis_tac[]
QED

Theorem peak_stage_compile_expr[local]:
  peak_expr_stage {} {} (compile_expr ce ty e)
Proof
  irule peak_stage_expr_induction >>
  simp[peak_stage_builtin_body, peak_stage_type_body] >>
  metis_tac[peak_stage_expr_body, peak_stage_call]
QED

Triviality peak_stage_init_kwargs:
  !vars off n hi. peak_expr_stage t {} (compile_init_kwargs ce vars off n hi)
Proof
  Induct >> simp[compile_init_kwargs_def, peak_expr_stage_refl] >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >>
  simp[compile_init_kwargs_def] >>
  peak_stage_through [compile_abi_arg_ptr_guard_def]
    [peak_stage_compile_expr, peak_stage_lower_value, peak_stage_context_base,
     peak_stage_copies, peak_stage_abi_decode]
QED

Triviality peak_stage_create_kwargs:
  !specs. peak_expr_stage t {} (compile_create_kwarg_allocas ce specs)
Proof
  Induct >> simp[compile_create_kwarg_allocas_def, peak_expr_stage_refl] >>
  gen_tac >> PairCases_on `h` >> simp[compile_create_kwarg_allocas_def] >> peak_stage_tac []
QED

Triviality peak_stage_group_entry:
  k IN t /\ common.ec_common_label IN t ==>
  peak_expr_stage t {k}
    (compile_selector_case mid sel k
      (comp_ignore_bind (compile_entry_checks cds common.ec_payable)
        (compile_entry_point_kwargs common.ec_env vars off n common.ec_common_label)))
Proof
  strip_tac >>
  simp_tac bool_ss [compile_selector_case_def, compile_entry_checks_def,
    compile_entry_point_kwargs_def] >>
  peak_stage_tac [peak_stage_init_kwargs, pred_setTheory.DELETE_NON_ELEMENT_RWT]
QED

Triviality peak_stage_group_entry_then:
  peak_expr_stage t {k} m /\ peak_expr_stage t p n /\ k NOTIN p ==>
  peak_expr_stage t (k INSERT p) (comp_ignore_bind m n)
Proof
  simp_tac bool_ss [peak_expr_stage_def] >> rpt strip_tac >>
  qabbrev_tac `b = SND (m a)` >>
  `peak_expr_step t {k} a b` by simp[Abbr `b`] >>
  `compile_state_ok b /\ (!l. l IN p ==> label_external b l)` by
    (conj_tac >- metis_tac[peak_expr_step_ok] >>
     rpt strip_tac >> irule peak_expr_step_external >> simp[] >>
     qexistsl_tac [`a`,`{k}`,`t`] >> fs[] >> CCONTR_TAC >> gvs[]) >>
  `peak_expr_step t p b (SND (n b))` by simp[] >>
  drule_all peak_expr_step_seq >>
  once_rewrite_tac [GSYM pred_setTheory.INSERT_SING_UNION] >>
  simp[comp_ignore_bind_def, comp_bind_def, pairTheory.ELIM_UNCURRY, Abbr `b`]
QED

Triviality peak_stage_group_entries:
  !entries. common.ec_common_label IN t /\
    ALL_DISTINCT (MAP (\(_,k,_,_). k) entries) /\
    set (MAP (\(_,k,_,_). k) entries) SUBSET t ==>
    peak_expr_stage t (set (MAP (\(_,k,_,_). k) entries))
      (compile_group_entries mid entries common vars off)
Proof
  Induct >- simp[compile_group_entries_def] >>
  gen_tac >> PairCases_on `h` >>
  simp[compile_group_entries_def, pred_setTheory.INSERT_SUBSET] >>
  strip_tac >> irule peak_stage_group_entry_then >> simp[peak_stage_group_entry]
QED

Theorem peak_group_entries_no_setfmp:
  compile_state_ok s /\ common.ec_common_label IN t /\
  ALL_DISTINCT (MAP (\(_,k,_,_). k) entries) /\
  set (MAP (\(_,k,_,_). k) entries) SUBSET t /\
  (!k. MEM k (MAP (\(_,k,_,_). k) entries) ==> label_external s k) ==>
  EVERY (\i. i.inst_opcode <> SETFMP)
    (added_insts s (SND (compile_group_entries mid entries common vars off s)))
Proof
  strip_tac >> drule_all peak_stage_group_entries >>
  simp[peak_expr_stage_def, peak_expr_step_def] >>
  disch_then (qspec_then `s` mp_tac) >> simp[]
QED

Theorem peak_runtime_entry_scaffold_no_setfmp:
  (compile_state_ok st ==>
   EVERY (\i. i.inst_opcode <> SETFMP)
     (added_insts st (SND (compile_entry_point_kwargs ce vars off n k st)))) /\
  (compile_state_ok st ==>
   EVERY (\i. i.inst_opcode <> SETFMP)
     (added_insts st (SND (compile_create_kwarg_allocas ce specs st)))) /\
  (compile_state_ok st ==>
   EVERY (\i. i.inst_opcode <> SETFMP)
     (added_insts st (SND (compile_entry_checks cds pay st)))) /\
  (compile_state_ok st ==>
   EVERY (\i. i.inst_opcode <> SETFMP)
     (added_insts st (SND (compile_empty_revert st)))) /\
  (compile_state_ok st ==>
   EVERY (\i. i.inst_opcode <> SETFMP)
     (added_insts st (SND (compile_linear_dispatch_prefix k st))))
Proof
  `peak_expr_stage {k} {} (compile_entry_point_kwargs ce vars off n k) /\
   peak_expr_stage {} {} (compile_entry_checks cds pay) /\
   peak_expr_stage {} {} compile_empty_revert /\
   peak_expr_stage {} {} (compile_create_kwarg_allocas ce specs) /\
   peak_expr_stage {k} {} (compile_linear_dispatch_prefix k)` by
    (simp[compile_entry_point_kwargs_def, compile_entry_checks_def,
          compile_empty_revert_def, compile_linear_dispatch_prefix_def] >>
     peak_stage_tac [peak_stage_init_kwargs, peak_stage_create_kwargs, pred_setTheory.DELETE_NON_ELEMENT_RWT]) >>
  fs[peak_expr_stage_def, peak_expr_step_def]
QED

Theorem peak_compile_expr_from_windows_no_restore:
  preserves_dalloca_windows window (compile_expr ce ty e) /\
  compile_state_ok st /\ compile_expr ce ty e st = (vv,st') ==>
  peak_target_region_step window {} {} st st' /\
  EVERY (\i. i.inst_opcode <> SETFMP) (added_insts st st')
Proof
  strip_tac >> conj_tac
  >- (`compile_state_ok (peak_clean_state st)` by
       (fs[compile_state_ok_def, bound_labels_def, peak_clean_state_def,
           pred_setTheory.DISJOINT_DEF, pred_setTheory.EXTENSION] >>
        first_x_assum (qspec_then `st.cs_current_bb` mp_tac) >> simp[]) >>
     `SND (compile_expr ce ty e st) = st'` by simp[] >>
     pop_assum (SUBST1_TAC o SYM) >> irule peak_replay_region >>
     simp[peak_replay_compile_expr] >>
     qspecl_then [`ce`,`ty`,`e`] mp_tac (GENL [``ce:compile_env``, ``ty:type``, ``e:expr``] peak_stage_compile_expr) >>
     simp[peak_expr_stage_def, peak_expr_step_def] >>
     metis_tac[peak_target_emit_step_def, pairTheory.SND]) >>
  qspecl_then [`ce`,`ty`,`e`] mp_tac (GENL
    [``ce:compile_env``, ``ty:type``, ``e:expr``] peak_stage_compile_expr) >>
  simp[peak_expr_stage_def, peak_expr_step_def] >>
  disch_then (qspec_then `st` mp_tac) >> simp[]
QED

Theorem peak_compile_expr_from_windows_with_runs:
  preserves_dalloca_windows window (compile_expr ce ty e) /\
  compile_state_ok st /\ compile_expr ce ty e st = (vv,st') ==>
  peak_region_with_extend_runs window {} {} st st'
Proof
  strip_tac >> drule_all peak_compile_expr_from_windows_no_restore >> strip_tac >>
  mp_tac (Q.INST [`allowed` |-> `{}`, `binds` |-> `{}`]
    peak_target_region_step_no_restore_runs) >> simp[]
QED

Theorem peak_compile_expr_from_windows:
  preserves_dalloca_windows window (compile_expr ce ty e) /\
  compile_state_ok st /\ compile_expr ce ty e st = (vv,st') ==>
  peak_target_region_step window {} {} st st'
Proof
  metis_tac[peak_compile_expr_from_windows_no_restore]
QED

Theorem dalloca_windows_bind_declare_local:
  (!ce'. ce'.ce_func_defaults = ce.ce_func_defaults ==>
     preserves_dalloca_windows window (f ce')) ==>
  preserves_dalloca_windows window (comp_bind (declare_local ce id ty) f)
Proof
  strip_tac >> match_mp_tac (Q.ISPEC `\ce'. ce'.ce_func_defaults = ce.ce_func_defaults`
    (Q.GEN `P` dalloca_windows_bind_result)) >>
  simp[dalloca_windows_declare_local, declare_local_defaults]
QED

Theorem dalloca_windows_bind_declare_stmt_local:
  (!ce'. ce'.ce_func_defaults = ce.ce_func_defaults ==>
     preserves_dalloca_windows window (f ce')) ==>
  preserves_dalloca_windows window (comp_bind (declare_stmt_local ce s) f)
Proof
  strip_tac >> match_mp_tac (Q.ISPEC `\ce'. ce'.ce_func_defaults = ce.ce_func_defaults`
    (Q.GEN `P` dalloca_windows_bind_result)) >>
  simp[dalloca_windows_declare_stmt_local, declare_stmt_local_defaults]
QED

val windows_declare_local_tac =
  qmatch_goalsub_rename_tac `declare_local ce id typ` >>
  irule dalloca_windows_bind_result >> simp[dalloca_windows_declare_local] >>
  qexists_tac `\local_ce. local_ce.ce_func_defaults = ce.ce_func_defaults /\
      local_ce.ce_struct_fields = ce.ce_struct_fields /\
      local_ce.ce_func_return_type = ce.ce_func_return_type /\
      local_ce.ce_return_pc = ce.ce_return_pc /\ local_ce.ce_raw_return = ce.ce_raw_return` >>
  reverse conj_tac
  >- (qx_gen_tac `st0` >> Cases_on `declare_local ce id typ st0` >>
      mp_tac (Q.SPEC `st0`
        (Q.INST [`ce` |-> `ce`, `id` |-> `id`, `ty` |-> `typ`] declare_local_defaults)) >>
      drule declare_local_return_fields >> simp[]) >>
  rpt strip_tac >> fs[];

fun windows_tac thms =
  rpt (FIRST [
    CHANGED_TAC (simp(thms @ [LET_THM, pairTheory.FORALL_PROD, pairTheory.UNCURRY_DEF,
      dalloca_windows_emit_helpers, dalloca_windows_new_block,
      dalloca_windows_fresh, dalloca_windows_return, dalloca_windows_select,
      dalloca_windows_alloc_buffer, dalloca_windows_ptr_access, dalloca_windows_unwrap_value,
      dalloca_windows_lower_value, dalloca_windows_get, dalloca_windows_jmp_if_live,
      comp_bind_return])),
    gen_tac,
    windows_declare_local_tac,
    irule dalloca_windows_bind_declare_stmt_local >> rpt strip_tac,
    irule dalloca_windows_bind >> conj_tac,
    irule dalloca_windows_ignore_bind >> conj_tac,
    COND_CASES_TAC, BasicProvers.TOP_CASE_TAC, pairarg_tac]);

Theorem dalloca_windows_compile_place:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
        compile_env_blueprint_free ce) /\ compile_env_builtin_arity ce /\
  (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
        ~supported_target_exists blueprint_create_root bt) /\
  ~supported_target_exists short_builtin_args bt ==>
  preserves_dalloca_windows window (compile_get_target_ptr compile_expr ce bt)
Proof
  strip_tac >> irule dalloca_windows_get_target_ptr >>
  rpt strip_tac >> irule dalloca_windows_compile_expr >> simp[] >>
  metis_tac[supported_target_contains_expr]
QED

Theorem dalloca_windows_supported_tuple_member[local]:
  !ts.
  MEM (BaseTarget bt) ts /\ ~supported_assignments_exists root ts ==>
  ~supported_target_exists root bt
Proof
  Induct >> simp[supported_assignment_exists_def] >> metis_tac[supported_assignment_exists_def]
QED

val compile_stmt_windows_tac =
  rpt (FIRST [
    CHANGED_TAC (windows_tac [dalloca_windows_range_checks, dalloca_windows_iter_elem_copy,
      dalloca_windows_emit_local_alloca, dalloca_windows_store_at_loc,
      dalloca_windows_assign_value, dalloca_windows_snapshot, dalloca_windows_tuple_unpack,
      dalloca_windows_binop, dalloca_windows_reason_message, dalloca_windows_empty_revert,
      dalloca_windows_revert_with_reason, dalloca_windows_revert_with_custom_error,
      dalloca_windows_internal_return_from_env, dalloca_windows_return_unlock,
      dalloca_windows_external_return, dalloca_windows_nonreentrant,
      dalloca_windows_store_memory_typed, dalloca_windows_store_memory,
      dalloca_windows_dynarray_append, dalloca_windows_abi_encode,
      dalloca_windows_log_saved_topics, dalloca_windows_abi_encode_values]),
    CHANGED_TAC strip_tac,
    (fs[compile_env_blueprint_free_def, compile_env_builtin_arity_def] >> NO_TAC),
    CHANGED_TAC (first_assum irule >> simp[]),
    irule dalloca_windows_revert_with_custom_error,
    irule dalloca_windows_ext_call_args,
    irule dalloca_windows_tuple_unpack,
    irule dalloca_windows_reason_message,
    irule dalloca_windows_lower_value,
    irule dalloca_windows_compile_expr >> simp[],
    irule dalloca_windows_compile_place >> simp[]]);

Theorem dalloca_windows_target_reference_from_ptr[local]:
  preserves_dalloca_windows window (compile_get_target_ptr cfn cenv target) ==>
  preserves_dalloca_windows window (compile_target_reference cfn cenv target)
Proof
  rw[dalloca_windows_result_state] >>
  qpat_x_assum `!st. _ ==> _` (qspec_then `st` mp_tac) >>
  Cases_on `compile_target_reference cfn cenv target st` >>
  simp[compile_get_target_ptr_def, comp_bind_def, comp_return_def]
QED

Theorem dalloca_windows_stmt_recheck_target[local]:
  !checks. preserves_dalloca_windows window (compile_recheck_target cenv checks)
Proof
  Induct >> simp[compile_recheck_target_def, dalloca_windows_return] >>
  PairCases >> simp[compile_recheck_target_def] >> windows_tac []
QED

Theorem dalloca_windows_stmt_clear_slot_words[local]:
  !n off. opc <> DALLOCA ==>
    preserves_dalloca_windows window (clear_slot_words opc slot off n)
Proof
  Induct >> simp[clear_slot_words_def, dalloca_windows_return] >>
  rpt strip_tac >> windows_tac []
QED

Theorem dalloca_windows_stmt_store_empty_slots[local]:
  (!cenv slot ty opc. opc <> DALLOCA ==>
    preserves_dalloca_windows window (compile_store_empty_slots cenv slot ty opc)) /\
  (!cenv slot tys off opc. opc <> DALLOCA ==>
    preserves_dalloca_windows window (compile_clear_slot_members cenv slot tys off opc))
Proof
  ho_match_mp_tac compile_store_empty_slots_ind >> rpt conj_tac >> rpt strip_tac >>
  simp[Once compile_store_empty_slots_def] >>
  windows_tac [dalloca_windows_stmt_clear_slot_words, begin_slot_loop_def, end_slot_loop_def] >>
  gvs[] >> first_assum irule >> simp[]
QED

(* TEMPORARILY CHEATED - unbounded datatype break count, round build-0064
Proof
  strip_tac >> ho_match_mp_tac compile_stmt_ind >>
  rpt conj_tac >> rpt gen_tac >> rpt strip_tac >>
  gvs[stmt_has_extend_def, supported_stmt_expr_exists_def,
      supported_assignment_exists_def, supported_assert_exists_def,
      supported_raise_exists_def, supported_iterator_exists_def,
      supported_expr_exists_def, supported_exprs_exists_every] >>
  simp[Once compile_stmt_def]
  (* Work back from the last cases so earlier goal positions stay fixed. *)
  >>> SPLIT_LT 23 (ALL_LT, ALLGOALS compile_stmt_windows_tac)
  >>> SPLIT_LT 18 (ALL_LT, SPLIT_LT 5 (ALLGOALS compile_stmt_windows_tac, ALL_LT))
  >>> SPLIT_LT 13 (ALL_LT, SPLIT_LT 5 (ALLGOALS compile_stmt_windows_tac, ALL_LT))
  >>> SPLIT_LT 8 (ALL_LT, SPLIT_LT 5 (ALLGOALS compile_stmt_windows_tac, ALL_LT))
  >>> SPLIT_LT 4 (ALL_LT, SPLIT_LT 4 (ALLGOALS compile_stmt_windows_tac, ALL_LT))
  >>> SPLIT_LT 4 (ALLGOALS compile_stmt_windows_tac, ALL_LT) >>
  simp[dalloca_windows_stmt_store_empty_slots,
       dalloca_windows_stmt_recheck_target]
  >~ [`preserves_dalloca_windows _ (compile_target_reference _ _ _) (* g *)`] >-
    (irule dalloca_windows_target_reference_from_ptr >>
     irule dalloca_windows_compile_place >> simp[])
  >>~- ([`?cs. ~block_is_terminated cs (* g *)`], metis_tac[])
  >>~- ([`compile_env_blueprint_free _ (* g *)`],
    (`compile_env_blueprint_free ce` by metis_tac[] >>
     fs[compile_env_blueprint_free_def])) >>
  fs[EVERY_MEM] >> metis_tac[dalloca_windows_supported_tuple_member]
QED
*)
Theorem dalloca_windows_compile_stmt_no_extend_mutual[local]:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) ==>
  ((!ce lc ty s.
    (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
        compile_env_blueprint_free ce) /\ compile_env_builtin_arity ce /\
    (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
        ~supported_stmt_expr_exists blueprint_create_root s) /\
    ~supported_stmt_expr_exists short_builtin_args s /\
    ~stmt_has_extend s /\
    ((!chunk k. window chunk k) \/
     ((is_inf_bytestring_type ty /\ ~ce.ce_raw_return /\
       (case ce.ce_return_pc of
          SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
      return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) [s] /\
      (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) ==>
    preserves_dalloca_windows window (compile_stmt ce lc ty s)) /\
   (!ce lc ty ss.
    (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
        compile_env_blueprint_free ce) /\ compile_env_builtin_arity ce /\
    (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
        ~supported_stmts_expr_exists blueprint_create_root ss) /\
    ~supported_stmts_expr_exists short_builtin_args ss /\
    ~EXISTS stmt_has_extend ss /\
    ((!chunk k. window chunk k) \/
     ((is_inf_bytestring_type ty /\ ~ce.ce_raw_return /\
       (case ce.ce_return_pc of
          SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
      return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) ss /\
      (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) ==>
    preserves_dalloca_windows window (compile_stmts ce lc ty ss)))
Proof
  Cases_on `!chunk k. window chunk k` >- simp[dalloca_windows_all_accepted] >>
  strip_tac >> ho_match_mp_tac compile_stmt_ind >>
  rpt conj_tac >> rpt gen_tac >> rpt strip_tac >>
  gvs[stmt_has_extend_def, supported_stmt_expr_exists_def,
      supported_assignment_exists_def, supported_assert_exists_def,
      supported_raise_exists_def, supported_iterator_exists_def,
      supported_expr_exists_def, supported_exprs_exists_every, return_stmts_satisfy_def] >>
  simp[Once compile_stmt_def]
  >~ [`preserves_dalloca_windows _ (comp_bind comp_get
      (\a. if block_is_terminated a then comp_return () else comp_bind (declare_stmt_local _ _) _))`] >-
    (irule dalloca_windows_bind >> simp[dalloca_windows_get] >>
     gen_tac >> IF_CASES_TAC >> simp[dalloca_windows_return] >>
     irule dalloca_windows_bind_result >> simp[dalloca_windows_declare_stmt_local] >>
     qexists_tac `\ce'. ce'.ce_func_defaults = ce.ce_func_defaults /\
                       ce'.ce_struct_fields = ce.ce_struct_fields /\
                       ce'.ce_func_return_type = ce.ce_func_return_type /\
                       ce'.ce_return_pc = ce.ce_return_pc /\ ce'.ce_raw_return = ce.ce_raw_return` >>
     reverse conj_tac >- (qx_gen_tac `st0` >> Cases_on `declare_stmt_local ce s st0` >>
                  mp_tac (Q.SPEC `st0` (Q.INST [`ce` |-> `ce`, `s` |-> `s`] declare_stmt_local_defaults)) >>
                  drule declare_stmt_local_return_fields >> simp[]) >>
     qx_gen_tac `ce'` >> simp[] >> strip_tac >>
     irule dalloca_windows_ignore_bind >> conj_tac >>
     first_assum irule >> simp[] >>
     `(\e. is_bytestring_type (lowered_value_type ce' e)) =
       (\e. is_bytestring_type (lowered_value_type ce e))` by
        (simp[FUN_EQ_THM] >> metis_tac[allocLimitsPropsTheory.lowered_value_type_frame]) >>
     fs[compile_env_blueprint_free_def, compile_env_builtin_arity_def] >>
     metis_tac[])
  (* Work back from the last cases so earlier goal positions stay fixed. *)
  >>> SPLIT_LT 25 (ALL_LT, SPLIT_LT 1 (ALLGOALS compile_stmt_windows_tac, ALL_LT))
  >>> SPLIT_LT 24 (ALL_LT, SPLIT_LT 1 (ALLGOALS compile_stmt_windows_tac, ALL_LT))
  >>> SPLIT_LT 23 (ALL_LT, SPLIT_LT 1 (ALLGOALS compile_stmt_windows_tac, ALL_LT))
  >>> SPLIT_LT 22 (ALL_LT, SPLIT_LT 1 (ALLGOALS compile_stmt_windows_tac, ALL_LT))
  >>> SPLIT_LT 21 (ALL_LT, SPLIT_LT 1 (ALLGOALS compile_stmt_windows_tac, ALL_LT))
  >>> SPLIT_LT 20 (ALL_LT, SPLIT_LT 1 (ALLGOALS compile_stmt_windows_tac, ALL_LT))
  >>> SPLIT_LT 19 (ALL_LT, SPLIT_LT 1 (ALLGOALS compile_stmt_windows_tac, ALL_LT))
  >>> SPLIT_LT 18 (ALL_LT, SPLIT_LT 1 (ALLGOALS compile_stmt_windows_tac, ALL_LT))
  >>> SPLIT_LT 13 (ALL_LT, SPLIT_LT 5 (ALLGOALS compile_stmt_windows_tac, ALL_LT))
  >>> SPLIT_LT 8 (ALL_LT, SPLIT_LT 5 (ALLGOALS compile_stmt_windows_tac, ALL_LT))
  >>> SPLIT_LT 4 (ALL_LT, SPLIT_LT 4 (ALLGOALS compile_stmt_windows_tac, ALL_LT))
  >>> SPLIT_LT 4 (ALLGOALS compile_stmt_windows_tac, ALL_LT) >>
  simp[dalloca_windows_stmt_store_empty_slots,
       dalloca_windows_stmt_recheck_target]
  >~ [`preserves_dalloca_windows _ (compile_target_reference _ _ _) (* g *)`] >-
    (irule dalloca_windows_target_reference_from_ptr >>
     irule dalloca_windows_compile_place >> simp[])
  >>~- ([`?cs. ~block_is_terminated cs (* g *)`], metis_tac[])
  >>~- ([`compile_env_blueprint_free _ (* g *)`],
    (`compile_env_blueprint_free ce` by metis_tac[] >>
     fs[compile_env_blueprint_free_def]))
  >>~- ([`preserves_dalloca_windows _ (compile_external_inf_return _ _) (* g *)`],
    irule dalloca_windows_external_inf_return >> fs[return_stmts_satisfy_def]) >>
  fs[EVERY_MEM] >>
  imp_res_tac return_stmts_satisfy_lowered_type_frame >>
  fs[] >> metis_tac[dalloca_windows_supported_tuple_member]
QED

Theorem dalloca_windows_compile_stmts_no_extend:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
        compile_env_blueprint_free ce) /\ compile_env_builtin_arity ce /\
  (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
        ~supported_stmts_expr_exists blueprint_create_root ss) /\
  ~supported_stmts_expr_exists short_builtin_args ss /\
  ~EXISTS stmt_has_extend ss /\
    ((!chunk k. window chunk k) \/
     ((is_inf_bytestring_type ty /\ ~ce.ce_raw_return /\
       (case ce.ce_return_pc of
          SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
      return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) ss /\
      (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) ==>
  preserves_dalloca_windows window (compile_stmts ce lc ty ss)
Proof
  metis_tac[dalloca_windows_compile_stmt_no_extend_mutual]
QED

(* Scaffold fragments may bind a reserved label once. Sequential
   prefixes that do not bind any reservations preserve their availability. *)
Definition peak_stmt_stage_def[local]:
  peak_stmt_stage window targets pending m <=>
    !a. compile_state_ok a /\ (!l. l IN pending ==> label_external a l) ==>
      peak_target_region_step window targets pending a (SND (m a))
End

val [peak_stmt_refl, _, _, peak_stmt_mono, _, peak_stmt_return,
     peak_stmt_get, peak_stmt_var, peak_stmt_id, peak_stmt_fresh,
     peak_stmt_block, _, peak_stmt_emit] = CONJUNCTS peak_target_region_step_rules;

Theorem peak_stmt_step_ok[local]:
  peak_target_region_step window t p a b ==> compile_state_ok b
Proof
  simp[peak_target_region_step_def, peak_target_emit_step_def]
QED

Theorem peak_stmt_step_external[local]:
  peak_target_region_step window t p a b /\ label_external a l /\ l NOTIN p ==>
    label_external b l
Proof
  simp[peak_target_region_step_def, peak_target_emit_step_def, label_external_def] >>
  strip_tac >>
  `bound_labels b = bound_labels a UNION set (added_labels a b)` by
    (drule loweringShapeDefsTheory.block_labels_cs_extends >>
     disch_then (mp_tac o AP_TERM ``set : string list -> string set``) >>
     simp[bound_labels_def, all_blocks_def, MAP_APPEND, MAP_REVERSE,
          LIST_TO_SET_APPEND, pred_setTheory.EXTENSION] >> metis_tac[]) >>
  imp_res_tac emitHelperPropsTheory.compiler_labels_future_antimono >>
  fs[EVERY_MEM, pred_setTheory.SUBSET_DEF] >> metis_tac[]
QED

Overload peak_stmt_stage_with_runs[local] =
  ``\window targets pending m.
    !a. compile_state_ok a /\ (!l. l IN pending ==> label_external a l) ==>
      peak_region_with_extend_runs window targets pending a (SND (m a))``

Theorem peak_stmt_stage_bind_result_with_runs:
  peak_stmt_stage_with_runs window t {} m /\ (!a. P (FST (m a))) /\
  (!x. P x ==> peak_stmt_stage_with_runs window t p (f x)) ==>
  peak_stmt_stage_with_runs window t p (comp_bind m f)
Proof
  simp_tac bool_ss [] >> strip_tac >> rpt gen_tac >> strip_tac >>
  `peak_region_with_extend_runs window t {} a (SND (m a))` by simp[] >>
  `compile_state_ok (SND (m a))` by
    metis_tac[peak_stmt_step_ok] >>
  `!l. l IN p ==> label_external (SND (m a)) l` by
    metis_tac[peak_stmt_step_external, pred_setTheory.NOT_IN_EMPTY] >>
  `peak_region_with_extend_runs window t p a (SND (m a))` by
    (irule peak_target_region_mono_extend_runs >> qexistsl_tac [`t`, `{}`] >> simp[]) >>
  Cases_on `m a` >> rename1 `m a = (v,b)` >>
  fs[comp_bind_def] >>
  `P v` by
    (qpat_assum `m a = (v,b)` (fn pair_eq =>
       qpat_assum `!a. P (FST (m a))`
         (ACCEPT_TAC o REWRITE_RULE [pair_eq, pairTheory.FST] o Q.SPEC `a`))) >>
  qpat_assum `!x. P x ==> !s. compile_state_ok s /\ _ ==> _`
    (qspec_then `v` (fn th =>
      qpat_assum `P v` (fn hv =>
        qspec_then `b` mp_tac (MATCH_MP th hv)))) >>
  impl_tac >- simp[] >> strip_tac >>
  mp_tac (Q.INST [`b` |-> `b`, `c` |-> `SND ((f:'a -> compile_state -> 'b # compile_state) v b)`,
    `allowed` |-> `t`, `binds` |-> `p`] peak_target_region_step_compose_extend_runs) >>
  simp[]
QED

Theorem peak_stmt_stage_fresh_with_runs:
  (!l. l NOTIN p ==>
    peak_stmt_stage_with_runs window (l INSERT t) (l INSERT p) (f l)) ==>
  peak_stmt_stage_with_runs window t p (comp_bind (fresh_label suffix) f)
Proof
  simp_tac bool_ss [] >> strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `fresh_label suffix a` >> rename1 `fresh_label suffix a = (l,b)` >>
  `peak_target_region_step window t {} a b /\ label_external b l /\
     l IN compiler_labels_future a.cs_next_label DIFF compiler_labels_future b.cs_next_label`
    by metis_tac[peak_stmt_fresh] >>
  `!k. k IN l INSERT p ==> label_external b k` by
    (simp[] >> metis_tac[peak_stmt_step_external, pred_setTheory.NOT_IN_EMPTY]) >>
  `l NOTIN p` by (fs[label_external_def] >> metis_tac[]) >>
  `compile_state_ok b` by metis_tac[peak_stmt_step_ok] >>
  qpat_assum `!l. l NOTIN p ==> _`
    (qspec_then `l` (fn th => qpat_assum `l NOTIN p`
      (fn hl => qspec_then `b` mp_tac (MATCH_MP th hl)))) >>
  impl_tac >- simp[] >> strip_tac >>
  simp[comp_bind_def] >>
  mp_tac (Q.INST [`st` |-> `a`, `mid` |-> `b`, `lbl` |-> `l`,
    `fin` |-> `SND ((f:string -> compile_state -> 'a # compile_state) l b)`,
    `allowed` |-> `t`, `binds` |-> `p`]
    peak_target_region_fresh_label_extend_runs) >> fs[] >>
  impl_tac >- first_assum ACCEPT_TAC >> simp[]
QED

Theorem peak_stmt_stage_block_with_runs:
  l IN t /\ l IN p /\
  (!x. peak_stmt_stage_with_runs window t (p DELETE l) (f x)) ==>
  peak_stmt_stage_with_runs window t p (comp_bind (new_block l) f)
Proof
  simp_tac bool_ss [] >> strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `new_block l a` >> rename1 `new_block l a = (x,b)` >>
  `peak_target_region_step window t {l} a b` by
    metis_tac[peak_stmt_block, pred_setTheory.IN_SING] >>
  `compile_state_ok b` by metis_tac[peak_stmt_step_ok] >>
  `!k. k IN p DELETE l ==> label_external b k` by
    (simp[] >> metis_tac[peak_stmt_step_external, pred_setTheory.IN_SING]) >>
  `added_insts a b = []` by
    gvs[new_block_def, added_insts_def, state_insts_def, all_blocks_def,
        MAP_APPEND, FLAT_APPEND] >>
  `peak_region_with_extend_runs window t p a b` by
    (`peak_target_region_step window t p a b` by
       (irule peak_stmt_mono >> qexistsl_tac [`t`, `{l}`] >>
        simp[pred_setTheory.SUBSET_DEF]) >>
     simp_tac bool_ss [] >> conj_tac >- first_assum ACCEPT_TAC >>
     mp_tac (Q.INST [`st` |-> `a`, `st'` |-> `b`, `allowed` |-> `t`,
       `binds` |-> `p`] peak_target_region_step_no_restore_runs) >> simp[]) >>
  `peak_region_with_extend_runs window t (p DELETE l) b (SND (f x b))` by simp[] >>
  `peak_region_with_extend_runs window t p b (SND (f x b))` by
    (irule peak_target_region_mono_extend_runs >> qexistsl_tac [`t`, `p DELETE l`] >>
     simp[pred_setTheory.DELETE_SUBSET]) >>
  simp[comp_bind_def] >>
  irule (SIMP_RULE bool_ss [] peak_target_region_step_compose_extend_runs) >>
  qexists_tac `b` >> fs[] >> first_assum ACCEPT_TAC
QED

Theorem peak_stmt_stage_lift_with_runs:
  t SUBSET u /\ peak_stmt_stage_with_runs window t {} m ==>
  peak_stmt_stage_with_runs window u p m
Proof
  simp_tac bool_ss [] >> strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_assum `!a. compile_state_ok a /\ _ ==> _` (qspec_then `a` mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  mp_tac (Q.INST [`b` |-> `SND ((m:compile_state -> 'a # compile_state) a)`,
    `allowed` |-> `t`, `more` |-> `u`, `binds` |-> `{}`, `binds'` |-> `p`]
    peak_target_region_mono_extend_runs) >> simp[]
QED

Theorem peak_stmt_stage_from_copy_with_runs:
  (!a. compile_state_ok a ==> peak_copy_step a (SND (m a))) ==>
  peak_stmt_stage_with_runs w t p m
Proof
  simp_tac bool_ss [] >> strip_tac >> rpt gen_tac >> strip_tac >>
  `peak_copy_step a (SND (m a))` by simp[] >>
  `peak_target_region_step w {} {} a (SND (m a))` by
    metis_tac[peak_copy_step_to_region_step, peak_target_region_step_from_open] >>
  `peak_target_region_step w t p a (SND (m a))` by
    (irule peak_stmt_mono >> qexistsl_tac [`{}`, `{}`] >> simp[]) >>
  `EVERY (\i. i.inst_opcode <> SETFMP) (added_insts a (SND (m a)))` by
    fs[peak_copy_step_def, EVERY_MEM] >>
  mp_tac (Q.INST [`st` |-> `a`,
    `st'` |-> `SND ((m:compile_state -> 'a # compile_state) a)`,
    `allowed` |-> `t`, `binds` |-> `p`, `window` |-> `w`]
    peak_target_region_step_no_restore_runs) >> simp[]
QED

Theorem peak_stmt_stage_lift[local]:
  t SUBSET u /\ peak_stmt_stage window t {} m ==> peak_stmt_stage window u p m
Proof
  rw[peak_stmt_stage_def] >> irule peak_stmt_mono >>
  qexistsl_tac [`t`, `{}`] >> simp[]
QED

Theorem peak_stmt_stage_bind_result[local]:
  peak_stmt_stage window t {} m /\ (!a. P (FST (m a))) /\
  (!x. P x ==> peak_stmt_stage window t p (f x)) ==>
  peak_stmt_stage window t p (comp_bind m f)
Proof
  rw[peak_stmt_stage_def] >> simp[comp_bind_def, pairTheory.UNCURRY] >>
  `peak_target_region_step window t {} a (SND (m a))` by simp[] >>
  `compile_state_ok (SND (m a))` by metis_tac[peak_stmt_step_ok] >>
  `!l. l IN p ==> label_external (SND (m a)) l` by
    metis_tac[peak_stmt_step_external, pred_setTheory.NOT_IN_EMPTY] >>
  irule peak_target_region_step_compose >> qexists_tac `SND (m a)` >> simp[] >>
  irule peak_stmt_mono >> qexistsl_tac [`t`, `{}`] >> simp[]
QED

Theorem peak_stmt_stage_bind[local]:
  (peak_stmt_stage window t {} m /\ (!x. peak_stmt_stage window t p (f x)) ==>
    peak_stmt_stage window t p (comp_bind m f)) /\
  (peak_stmt_stage window t {} m /\ peak_stmt_stage window t p n ==>
    peak_stmt_stage window t p (comp_ignore_bind m n))
Proof
  conj_tac >- (strip_tac >> irule peak_stmt_stage_bind_result >>
               conj_tac >- (qexists_tac `K T` >> simp[]) >> simp[]) >>
  simp[comp_ignore_bind_def] >> strip_tac >> irule peak_stmt_stage_bind_result >>
  conj_tac >- (qexists_tac `K T` >> simp[]) >> simp[]
QED

Theorem peak_stmt_stage_fresh[local]:
  (!l. l NOTIN p ==> peak_stmt_stage window (l INSERT t) (l INSERT p) (f l)) ==>
  peak_stmt_stage window t p (comp_bind (fresh_label suffix) f)
Proof
  rw[peak_stmt_stage_def] >>
  Cases_on `fresh_label suffix a` >> rename1 `fresh_label suffix a = (l,b)` >>
  `peak_target_region_step window t {} a b /\ label_external b l /\
   l IN compiler_labels_future a.cs_next_label DIFF compiler_labels_future b.cs_next_label`
    by metis_tac[peak_stmt_fresh] >>
  `!k. k IN l INSERT p ==> label_external b k` by
    (simp[] >> metis_tac[peak_stmt_step_external, pred_setTheory.NOT_IN_EMPTY]) >>
  `l NOTIN p` by (fs[label_external_def] >> metis_tac[]) >>
  simp[comp_bind_def] >> irule peak_target_region_step_fresh_label_scope >>
  simp[] >> qexistsl_tac [`l`, `b`, `suffix`] >> simp[] >>
  first_x_assum irule >> metis_tac[peak_stmt_step_ok, pred_setTheory.IN_INSERT]
QED

Theorem peak_stmt_stage_block[local]:
  l IN t /\ l IN p /\ (!x. peak_stmt_stage window t (p DELETE l) (f x)) ==>
  peak_stmt_stage window t p (comp_bind (new_block l) f)
Proof
  rw[peak_stmt_stage_def] >>
  Cases_on `new_block l a` >> rename1 `new_block l a = (x,b)` >>
  `peak_target_region_step window t {l} a b` by metis_tac[peak_stmt_block, pred_setTheory.IN_SING] >>
  `compile_state_ok b` by metis_tac[peak_stmt_step_ok] >>
  `!k. k IN p DELETE l ==> label_external b k` by
    (simp[] >> metis_tac[peak_stmt_step_external, pred_setTheory.IN_SING]) >>
  simp[comp_bind_def] >> irule peak_target_region_step_compose >> qexists_tac `b` >>
  conj_tac >> irule peak_stmt_mono
  >- (qexistsl_tac [`t`, `{l}`] >> simp[pred_setTheory.SUBSET_DEF]) >>
  qexistsl_tac [`t`, `p DELETE l`] >> simp[pred_setTheory.DELETE_SUBSET]
QED

Theorem peak_stmt_stage_primitives[local,simp]:
  peak_stmt_stage w t p (comp_return ret) /\ peak_stmt_stage w t p comp_get /\
  peak_stmt_stage w t p fresh_var /\ peak_stmt_stage w t p fresh_id /\
  peak_stmt_stage w t p (\a. (x a,a))
Proof
  simp[peak_stmt_stage_def, peak_stmt_return, peak_stmt_get, peak_stmt_var,
       peak_stmt_id, peak_stmt_refl]
QED

Theorem peak_stmt_stage_emit[local]:
  opc <> DALLOCA /\ opc <> SETFMP /\
  EVERY (\l. l IN t) (extend_window_targets (mk_inst 0 opc ops [])) ==>
  peak_stmt_stage w t p (emit_op opc ops) /\
  peak_stmt_stage w t p (emit_void opc ops) /\
  peak_stmt_stage w t p (emit_inst opc ops outs)
Proof
  simp[peak_stmt_stage_def] >> metis_tac[peak_stmt_emit]
QED

Theorem peak_stmt_stage_block_ignore[local]:
  l IN t /\ l IN p /\ peak_stmt_stage window t (p DELETE l) n ==>
  peak_stmt_stage window t p (comp_ignore_bind (new_block l) n)
Proof
  simp[comp_ignore_bind_def, peak_stmt_stage_block]
QED

Theorem peak_stmt_stage_weaken[local]:
  peak_stmt_stage w t {} m ==> !u p. t SUBSET u ==> peak_stmt_stage w u p m
Proof
  metis_tac[peak_stmt_stage_lift]
QED

val [peak_stmt_bind, peak_stmt_ignore] = CONJUNCTS peak_stmt_stage_bind;

fun peak_stmt_stage_step rws =
  FIRST [
    conj_tac, gen_tac,
    disch_tac >> TRY (qpat_x_assum `_ NOTIN _`
      (strip_assume_tac o SIMP_RULE (srw_ss()) [])),
    first_assum ACCEPT_TAC,
    irule peak_stmt_stage_fresh >> BETA_TAC,
    irule peak_stmt_stage_block >> BETA_TAC,
    irule peak_stmt_stage_block_ignore,
    irule peak_stmt_bind >> BETA_TAC, irule peak_stmt_ignore,
    CHANGED_TAC (simp([LET_THM, GSYM comp_bind_def, SF ETA_ss,
                      peak_stmt_stage_emit, peak_extend_window_targets_mk_inst,
                      pred_setTheory.DELETE_INSERT] @ rws)),
    first_assum (fn th => irule (MATCH_MP peak_stmt_stage_weaken th) >>
      simp[pred_setTheory.SUBSET_DEF, peak_stmt_targets_def] >> NO_TAC),
    CHANGED_TAC pairarg_tac, CHANGED_TAC IF_CASES_TAC,
    CHANGED_TAC BasicProvers.TOP_CASE_TAC];

fun peak_stmt_stage_tac rws = rpt (peak_stmt_stage_step rws);

Theorem peak_stmt_stage_jmp_live[local]:
  l IN t ==> peak_stmt_stage w t p (emit_jmp_if_not_terminated l)
Proof
  strip_tac >> simp[emit_jmp_if_not_terminated_def] >> peak_stmt_stage_tac []
QED

Theorem peak_stmt_stage_declare_local[local]:
  peak_stmt_stage w t p (declare_local ce id ty)
Proof
  simp[declare_local_def] >> peak_stmt_stage_tac []
QED

Theorem peak_stmt_stage_declare_stmt_local[local]:
  peak_stmt_stage w t p (declare_stmt_local ce s)
Proof
  Cases_on `s` >> simp[declare_stmt_local_def, peak_stmt_stage_declare_local]
QED

Theorem peak_stmt_declaration_fields:
  (!a. (FST (declare_local ce id ty a)).ce_func_defaults = ce.ce_func_defaults /\
       (FST (declare_local ce id ty a)).ce_ctor_exit_label = ce.ce_ctor_exit_label /\
       (FST (declare_local ce id ty a)).ce_struct_fields = ce.ce_struct_fields /\
       (FST (declare_local ce id ty a)).ce_func_return_type = ce.ce_func_return_type /\
       (FST (declare_local ce id ty a)).ce_return_pc = ce.ce_return_pc /\
       (FST (declare_local ce id ty a)).ce_raw_return = ce.ce_raw_return) /\
  (!a. (FST (declare_stmt_local ce s a)).ce_func_defaults = ce.ce_func_defaults /\
       (FST (declare_stmt_local ce s a)).ce_ctor_exit_label = ce.ce_ctor_exit_label /\
       (FST (declare_stmt_local ce s a)).ce_struct_fields = ce.ce_struct_fields /\
       (FST (declare_stmt_local ce s a)).ce_func_return_type = ce.ce_func_return_type /\
       (FST (declare_stmt_local ce s a)).ce_return_pc = ce.ce_return_pc /\
       (FST (declare_stmt_local ce s a)).ce_raw_return = ce.ce_raw_return)
Proof
  simp[declare_local_defaults, declare_stmt_local_defaults] >> conj_tac
  >- (Cases_on `ce.ce_alloca_locals` >>
      simp[declare_local_def, comp_bind_def, fresh_var_def, comp_return_def]) >>
  Cases_on `s` >> simp[declare_stmt_local_def, comp_return_def] >>
  Cases_on `ce.ce_alloca_locals` >>
  simp[declare_local_def, comp_bind_def, fresh_var_def, comp_return_def]
QED

Theorem peak_stmt_list_cases[local]:
  (!a. compile_state_ok a ==>
    peak_target_region_step window (peak_stmt_targets ce lc) {} a
      (SND (compile_stmts ce lc ty [] a))) /\
  (((!cs ce' a. ~block_is_terminated cs /\ ce'.ce_func_defaults = ce.ce_func_defaults /\
      ce'.ce_ctor_exit_label = ce.ce_ctor_exit_label /\
    ce'.ce_struct_fields = ce.ce_struct_fields /\
    ce'.ce_func_return_type = ce.ce_func_return_type /\
    ce'.ce_return_pc = ce.ce_return_pc /\
    ce'.ce_raw_return = ce.ce_raw_return /\ compile_state_ok a ==>
      peak_target_region_step window (peak_stmt_targets ce' lc) {} a
        (SND (compile_stmt ce' lc ty s a))) /\
    (!cs ce' a. ~block_is_terminated cs /\ ce'.ce_func_defaults = ce.ce_func_defaults /\
      ce'.ce_ctor_exit_label = ce.ce_ctor_exit_label /\
    ce'.ce_struct_fields = ce.ce_struct_fields /\
    ce'.ce_func_return_type = ce.ce_func_return_type /\
    ce'.ce_return_pc = ce.ce_return_pc /\
    ce'.ce_raw_return = ce.ce_raw_return /\ compile_state_ok a ==>
      peak_target_region_step window (peak_stmt_targets ce' lc) {} a
        (SND (compile_stmts ce' lc ty ss a)))) ==>
   !a. compile_state_ok a ==>
    peak_target_region_step window (peak_stmt_targets ce lc) {} a
      (SND (compile_stmts ce lc ty (s::ss) a)))
Proof
  conj_tac >- simp[Once compile_stmt_def, peak_stmt_return] >>
  strip_tac >>
  `peak_stmt_stage window (peak_stmt_targets ce lc) {} (compile_stmts ce lc ty (s::ss))`
    suffices_by simp[peak_stmt_stage_def] >>
  simp[Once compile_stmt_def] >> irule peak_stmt_bind >> simp[] >> gen_tac >>
  IF_CASES_TAC >> simp[] >> irule peak_stmt_stage_bind_result >>
  simp[peak_stmt_stage_declare_stmt_local] >>
  qexists_tac `\ce'. ce'.ce_func_defaults = ce.ce_func_defaults /\
                      ce'.ce_ctor_exit_label = ce.ce_ctor_exit_label /\
    ce'.ce_struct_fields = ce.ce_struct_fields /\
    ce'.ce_func_return_type = ce.ce_func_return_type /\
    ce'.ce_return_pc = ce.ce_return_pc /\
    ce'.ce_raw_return = ce.ce_raw_return` >>
  simp[peak_stmt_declaration_fields] >> rpt strip_tac >>
  irule peak_stmt_ignore >> simp[peak_stmt_stage_def] >>
  fs[peak_stmt_targets_def] >> metis_tac[]
QED

Theorem peak_stmt_stage_closed[local]:
  peak_stmt_stage window t {} m <=>
    !a. compile_state_ok a ==>
      peak_target_region_step window t {} a (SND (m a))
Proof
  simp[peak_stmt_stage_def]
QED

Theorem peak_stmt_if[local]:
  (!a. compile_state_ok a ==>
    peak_target_region_step window {} {} a
      (SND (lower_value compile_expr ce (BaseT BoolT) cond a))) /\
  (!a. compile_state_ok a ==>
    peak_target_region_step window (peak_stmt_targets ce lc) {} a
      (SND (compile_stmts ce lc ty yes a))) /\
  (!a. compile_state_ok a ==>
    peak_target_region_step window (peak_stmt_targets ce lc) {} a
      (SND (compile_stmts ce lc ty no a))) ==>
  !a. compile_state_ok a ==>
    peak_target_region_step window (peak_stmt_targets ce lc) {} a
      (SND (compile_stmt ce lc ty (If cond yes no) a))
Proof
  pure_rewrite_tac[GSYM peak_stmt_stage_closed] >>
  strip_tac >> simp[Once compile_stmt_def] >>
  peak_stmt_stage_tac [peak_stmt_stage_jmp_live]
QED

Theorem peak_stmt_stage_from_copy[local]:
  (!a. compile_state_ok a ==> peak_copy_step a (SND (m a))) ==>
  peak_stmt_stage w t p m
Proof
  strip_tac >> irule peak_stmt_stage_lift >> qexists_tac `{}` >>
  simp[peak_stmt_stage_closed] >>
  metis_tac[peak_copy_step_to_region_step, peak_target_region_step_from_open]
QED

Theorem peak_stmt_stage_copies_with_runs:
  peak_stmt_stage_with_runs w t p (compile_store_memory_typed ce dst dty src sty) /\
  peak_stmt_stage_with_runs w t p (compile_word_copy_loop_base src dst n sl dl ctor imm)
Proof
  conj_tac
  >- (match_mp_tac (Q.ISPEC `compile_store_memory_typed ce dst dty src sty`
        (Q.GEN `m` peak_stmt_stage_from_copy_with_runs)) >>
      gen_tac >> strip_tac >>
      Cases_on `compile_store_memory_typed ce dst dty src sty a` >>
      simp[] >> metis_tac[peak_typed_copy_step]) >>
  match_mp_tac (Q.ISPEC `compile_word_copy_loop_base src dst n sl dl ctor imm`
    (Q.GEN `m` peak_stmt_stage_from_copy_with_runs)) >>
  gen_tac >> strip_tac >>
  Cases_on `compile_word_copy_loop_base src dst n sl dl ctor imm a` >>
  simp[] >> metis_tac[peak_extend_word_copy_step]
QED

Theorem peak_stmt_stage_copies[local,simp]:
  peak_stmt_stage w t p (compile_store_memory_typed ce dst dty src sty) /\
  peak_stmt_stage w t p (compile_word_copy_loop_base src dst n sl dl ctor imm)
Proof
  mp_tac peak_stmt_stage_copies_with_runs >>
  simp[peak_stmt_stage_def] >> metis_tac[]
QED

Theorem peak_stmt_stage_control_ops[local,simp]:
  peak_stmt_stage w t p (compile_range_bound_checks x y r bound signed) /\
  peak_stmt_stage w t p (emit_local_alloca ce id) /\
  peak_stmt_stage w t p compile_empty_revert /\
  peak_stmt_stage w t p (compile_alloc_buffer n) /\
  peak_stmt_stage w t p (compile_imm_load_word ctor imm src) /\
  peak_stmt_stage w t p (compile_lit_byte_offset src off) /\
  peak_stmt_stage w t p (compile_ptr_load ctor imm loc src) /\
  peak_stmt_stage w t p (compile_copy_memory dst src n) /\
  peak_stmt_stage w t p (compile_store_memory ce src dst dt st)
Proof
  rpt conj_tac >>
  simp[compile_range_bound_checks_def, emit_local_alloca_def,
       compile_empty_revert_def, compile_alloc_buffer_def,
       compile_imm_load_word_def, compile_lit_byte_offset_def,
       oneline compile_ptr_load_def, oneline compile_copy_memory_def, compile_store_memory_def,
       compile_store_bytestring_def, SIMP_RULE (srw_ss()) [compile_bytestring_rounded_len_def, comp_bind_assoc,
                         fragFuelTheory.comp_bind_return] compile_bytestring_copy_len_def, compile_copy_memory_dynamic_def] >>
  peak_stmt_stage_tac []
QED

Theorem peak_stmt_stage_imm_copy[local,simp]:
  !n off. peak_stmt_stage w t p (compile_imm_copy_to_memory ctor imm src dst n off)
Proof
  Induct_on `n` >> simp[compile_imm_copy_to_memory_def] >> peak_stmt_stage_tac []
QED

Theorem peak_stmt_stage_unwrap[local,simp]:
  peak_stmt_stage w t p (unwrap_value ce vv)
Proof
  Cases_on `vv` >>
  simp[unwrap_value_def, compile_ensure_in_memory_def, compile_storage_to_memory_def,
       compile_transient_to_memory_def, compile_word_copy_loop_def, compile_word_copy_loop_op_def] >>
  peak_stmt_stage_tac []
QED

Theorem peak_stmt_lower_value[local]:
  (!a. compile_state_ok a ==>
    peak_target_region_step window {} {} a (SND (compile_expr ce ty e a))) ==>
  !a. compile_state_ok a ==>
    peak_target_region_step window {} {} a (SND (lower_value compile_expr ce ty e a))
Proof
  pure_rewrite_tac[GSYM peak_stmt_stage_closed] >>
  strip_tac >> simp[lower_value_def] >> peak_stmt_stage_tac []
QED

Theorem peak_stmt_stage_iter_copy[local,simp]:
  peak_stmt_stage w t p (compile_iter_elem_copy ce src dst n loc slots sty dty)
Proof
  simp[compile_iter_elem_copy_def, compile_slot_to_memory_def,
       compile_word_copy_loop_def, compile_word_copy_loop_op_def] >>
  peak_stmt_stage_tac []
QED

Theorem peak_stmt_stage_decl_bind[local]:
  (!ce'. ce'.ce_func_defaults = ce.ce_func_defaults /\
         ce'.ce_ctor_exit_label = ce.ce_ctor_exit_label /\
    ce'.ce_struct_fields = ce.ce_struct_fields /\
    ce'.ce_func_return_type = ce.ce_func_return_type /\
    ce'.ce_return_pc = ce.ce_return_pc /\
    ce'.ce_raw_return = ce.ce_raw_return ==>
         peak_stmt_stage window t p (f ce')) ==>
  peak_stmt_stage window t p (comp_bind (declare_local ce id ty) f)
Proof
  strip_tac >> irule peak_stmt_stage_bind_result >>
  simp[peak_stmt_stage_declare_local] >>
  qexists_tac `\ce'. ce'.ce_func_defaults = ce.ce_func_defaults /\
                      ce'.ce_ctor_exit_label = ce.ce_ctor_exit_label /\
    ce'.ce_struct_fields = ce.ce_struct_fields /\
    ce'.ce_func_return_type = ce.ce_func_return_type /\
    ce'.ce_return_pc = ce.ce_return_pc /\
    ce'.ce_raw_return = ce.ce_raw_return` >>
  simp[peak_stmt_declaration_fields]
QED

Theorem peak_stmt_loop_body[local]:
  (!ce' brk cont a. ce'.ce_func_defaults = ce.ce_func_defaults /\
    ce'.ce_ctor_exit_label = ce.ce_ctor_exit_label /\
    ce'.ce_struct_fields = ce.ce_struct_fields /\
    ce'.ce_func_return_type = ce.ce_func_return_type /\
    ce'.ce_return_pc = ce.ce_return_pc /\
    ce'.ce_raw_return = ce.ce_raw_return /\ compile_state_ok a ==>
    peak_target_region_step window (peak_stmt_targets ce' (InLoop brk cont)) {} a
      (SND (compile_stmts ce' (InLoop brk cont) ty stmts a))) ==>
  !ce' brk cont t. ce'.ce_func_defaults = ce.ce_func_defaults /\
    ce'.ce_ctor_exit_label = ce.ce_ctor_exit_label /\
    ce'.ce_struct_fields = ce.ce_struct_fields /\
    ce'.ce_func_return_type = ce.ce_func_return_type /\
    ce'.ce_return_pc = ce.ce_return_pc /\
    ce'.ce_raw_return = ce.ce_raw_return /\
    brk IN t /\ cont IN t /\ (!l. ce.ce_ctor_exit_label = SOME l ==> l IN t) ==>
    peak_stmt_stage window t {} (compile_stmts ce' (InLoop brk cont) ty stmts)
Proof
  rpt strip_tac >> irule peak_stmt_stage_lift >>
  qexists_tac `peak_stmt_targets ce' (InLoop brk cont)` >>
  conj_tac >- (simp[peak_stmt_targets_def, pred_setTheory.SUBSET_DEF] >> metis_tac[]) >>
  simp[peak_stmt_stage_closed]
QED

fun peak_stmt_loop_tac rws =
  rpt (FIRST [
    irule peak_stmt_stage_decl_bind >> BETA_TAC,
    first_assum (fn th => irule th >> simp[peak_stmt_targets_def] >> NO_TAC),
    peak_stmt_stage_step (peak_stmt_stage_jmp_live :: rws)]);

Theorem peak_stmt_range[local]:
  (!a. compile_state_ok a ==>
    peak_target_region_step window {} {} a
      (SND (lower_value compile_expr ce fty lo a))) /\
  (!a. compile_state_ok a ==>
    peak_target_region_step window {} {} a
      (SND (lower_value compile_expr ce fty hi a))) /\
  (!ce' brk cont a. ce'.ce_func_defaults = ce.ce_func_defaults /\
    ce'.ce_ctor_exit_label = ce.ce_ctor_exit_label /\
    ce'.ce_struct_fields = ce.ce_struct_fields /\
    ce'.ce_func_return_type = ce.ce_func_return_type /\
    ce'.ce_return_pc = ce.ce_return_pc /\
    ce'.ce_raw_return = ce.ce_raw_return /\ compile_state_ok a ==>
    peak_target_region_step window (peak_stmt_targets ce' (InLoop brk cont)) {} a
      (SND (compile_stmts ce' (InLoop brk cont) ty stmts a))) ==>
  !a. compile_state_ok a ==>
    peak_target_region_step window (peak_stmt_targets ce lc) {} a
      (SND (compile_stmt ce lc ty (For id fty (Range lo hi) bound stmts) a))
Proof
  pure_rewrite_tac[GSYM peak_stmt_stage_closed] >> strip_tac >>
  drule peak_stmt_loop_body >> strip_tac >> simp[Once compile_stmt_def] >>
  peak_stmt_loop_tac []
QED

Theorem peak_stmt_array[local]:
  (!a. compile_state_ok a ==>
    peak_target_region_step window {} {} a
      (SND (compile_expr ce (expr_type arr) arr a))) /\
  (!ce' brk cont a. ce'.ce_func_defaults = ce.ce_func_defaults /\
    ce'.ce_ctor_exit_label = ce.ce_ctor_exit_label /\
    ce'.ce_struct_fields = ce.ce_struct_fields /\
    ce'.ce_func_return_type = ce.ce_func_return_type /\
    ce'.ce_return_pc = ce.ce_return_pc /\
    ce'.ce_raw_return = ce.ce_raw_return /\ compile_state_ok a ==>
    peak_target_region_step window (peak_stmt_targets ce' (InLoop brk cont)) {} a
      (SND (compile_stmts ce' (InLoop brk cont) ty stmts a))) ==>
  !a. compile_state_ok a ==>
    peak_target_region_step window (peak_stmt_targets ce lc) {} a
      (SND (compile_stmt ce lc ty (For id fty (Array arr) bound stmts) a))
Proof
  pure_rewrite_tac[GSYM peak_stmt_stage_closed] >> strip_tac >>
  drule peak_stmt_loop_body >> strip_tac >> simp[Once compile_stmt_def] >>
  peak_stmt_loop_tac []
QED

(* A framed operation with no restores needs only its ordinary window
   theorem: apply that theorem to the clean replay, not to the old code. *)
Theorem peak_stmt_stage_from_replay[local]:
  symbolic_frame peak_replay m /\ preserves_dalloca_windows window m /\
  peak_expr_stage {} {} m ==> peak_stmt_stage window t p m
Proof
  strip_tac >> irule peak_stmt_stage_lift >> qexists_tac `{}` >>
  simp[peak_stmt_stage_closed] >> gen_tac >> strip_tac >>
  irule peak_replay_region >> simp[] >>
  `compile_state_ok (peak_clean_state a)` by
    (fs[compile_state_ok_def, bound_labels_def, peak_clean_state_def,
        pred_setTheory.DISJOINT_DEF, pred_setTheory.EXTENSION] >>
     first_x_assum (qspec_then `a.cs_current_bb` mp_tac) >> simp[]) >>
  fs[peak_expr_stage_def, peak_expr_step_def] >>
  metis_tac[peak_target_emit_step_def]
QED

Theorem peak_stmt_stage_replayed_ops[local,simp]:
  peak_stmt_stage w t p (compile_snapshot_vv ce flag vv) /\
  peak_stmt_stage w t p (compile_binop bop lhs rhs ty lhs_lit rhs_lit) /\
  peak_stmt_stage w t p (compile_abi_encode_to_buf dst src info) /\
  peak_stmt_stage w t p (compile_abi_encode_values_to_buf ce dst rows)
Proof
  rpt conj_tac >> irule peak_stmt_stage_from_replay >>
  simp[peak_stage_addr_base, peak_stage_binop, peak_stage_abi_encode,
       peak_stage_abi_payload, dalloca_windows_snapshot, dalloca_windows_binop,
       dalloca_windows_abi_encode, dalloca_windows_abi_encode_values] >>
  peak_frame_tac []
QED

fun peak_stmt_ops_tac rws =
  rpt (FIRST [
    first_assum (fn th => irule th >> simp[] >> NO_TAC),
    first_assum (fn th => irule peak_stmt_stage_lift >> qexists_tac `{}` >>
      simp[] >> irule th >> simp[] >> NO_TAC),
    peak_stmt_stage_step rws]);

Theorem peak_stmt_stage_address_ops[local,simp]:
  peak_stmt_stage w t p (compile_mapping_subscript bptr key) /\
  peak_stmt_stage w t p (compile_tuple_subscript bptr off) /\
  peak_stmt_stage w t p (compile_bytestring_hash bptr) /\
  peak_stmt_stage w t p
    (compile_array_subscript bptr idx dyn n ws sz sgn (compile_ptr_load ctor imm loc))
Proof
  simp[compile_mapping_subscript_def, compile_tuple_subscript_def,
       compile_bytestring_hash_def, compile_array_subscript_def] >>
  peak_stmt_stage_tac []
QED

Theorem peak_stmt_stage_lower_generic[local]:
  (peak_stmt_stage w {} {} (cfn ce ty e) ==>
   peak_stmt_stage w t p (lower_value cfn ce ty e)) /\
  (peak_stmt_stage w {} {} (cfn ce (expr_type e) e) ==>
   peak_stmt_stage w t p (lower_mapping_key cfn ce kt e))
Proof
  conj_tac
  >- (strip_tac >> simp[lower_value_def] >> peak_stmt_stage_tac []) >>
  strip_tac >> simp[lower_mapping_key_def, lower_value_def] >>
  peak_stmt_stage_tac []
QED

Theorem peak_stmt_stage_target_ref[local]:
  !bt t p.
    (!e aty. MEM e (target_indices bt) ==> peak_stmt_stage w {} {} (cfn ce aty e)) ==>
    peak_stmt_stage w t p (compile_target_reference cfn ce bt)
Proof
  ho_match_mp_tac targetPlaceSimCasesBaseTheory.base_assignment_target_induct >>
  simp[compile_target_reference_def, supportedExprsTheory.target_indices_def,
       MEM_APPEND] >> peak_stmt_ops_tac [peak_stmt_stage_lower_generic] >>
  metis_tac[peak_stmt_stage_lower_generic]
QED

Theorem peak_stmt_stage_get_target[local]:
  (!e aty. MEM e (target_indices bt) ==> peak_stmt_stage w {} {} (cfn ce aty e)) ==>
  peak_stmt_stage w t p (compile_get_target_ptr cfn ce bt)
Proof
  strip_tac >> simp[compile_get_target_ptr_def] >> irule peak_stmt_bind >>
  simp[] >> irule peak_stmt_stage_target_ref >> simp[]
QED

Theorem peak_stmt_stage_recheck[local,simp]:
  !ancestors p. peak_stmt_stage w t p (compile_recheck_target ce ancestors)
Proof
  Induct >> simp[compile_recheck_target_def] >> gen_tac >> PairCases_on `h` >>
  simp[compile_recheck_target_def] >> peak_stmt_stage_tac []
QED

Theorem peak_stmt_stage_no_restore[local]:
  peak_stmt_stage w t p m /\ peak_expr_stage t p m ==>
  peak_stmt_stage_with_runs w t p m
Proof
  simp_tac bool_ss [peak_stmt_stage_def, peak_expr_stage_def, peak_expr_step_def] >>
  strip_tac >> gen_tac >> strip_tac >>
  `peak_target_region_step w t p a (SND (m a))` by metis_tac[] >>
  `EVERY (\i. i.inst_opcode <> SETFMP) (added_insts a (SND (m a)))`
    by metis_tac[] >>
  mp_tac (Q.INST [`st` |-> `a:compile_state`,
    `st'` |-> `SND ((m:compile_state -> 'a # compile_state) a)`,
    `window` |-> `w`, `allowed` |-> `t`, `binds` |-> `p`]
    peak_target_region_step_no_restore_runs) >>
  impl_tac >- simp[] >> disch_then (ACCEPT_TAC o SIMP_RULE bool_ss [])
QED

Theorem peak_stmt_stage_bind_with_runs[local]:
  peak_stmt_stage_with_runs w t {} m /\
  (!x. peak_stmt_stage_with_runs w t p (f x)) ==>
  peak_stmt_stage_with_runs w t p (comp_bind m f)
Proof
  mp_tac (Q.INST [`window` |-> `w`, `P` |-> `K T`]
    peak_stmt_stage_bind_result_with_runs) >> simp_tac bool_ss [combinTheory.K_THM]
QED

Theorem peak_stmt_stage_ignore_with_runs[local]:
  peak_stmt_stage_with_runs w t {} m /\ peak_stmt_stage_with_runs w t p n ==>
  peak_stmt_stage_with_runs w t p (comp_ignore_bind m n)
Proof
  mp_tac (Q.INST [`f` |-> `\x. n`] peak_stmt_stage_bind_with_runs) >>
  simp[combinTheory.K_THM, comp_ignore_bind_def]
QED

Theorem peak_stmt_stage_recheck_with_runs[local]:
  peak_stmt_stage_with_runs w t p (compile_recheck_target ce ancestors)
Proof
  match_mp_tac peak_stmt_stage_no_restore >> simp[peak_stmt_stage_recheck] >>
  qid_spec_tac `ancestors` >> Induct
  >- simp[compile_recheck_target_def, peak_expr_stage_refl] >>
  gen_tac >> PairCases_on `h` >> simp[compile_recheck_target_def] >>
  peak_stage_tac [peak_stage_context_base]
QED

Theorem peak_stmt_stage_pure_with_runs[local]:
  peak_stmt_stage_with_runs w t p comp_get /\
  peak_stmt_stage_with_runs w t p (comp_return x)
Proof
  simp[comp_get_def, comp_return_def, peak_stmt_refl, peak_new_position_def] >>
  rpt strip_tac >> fs[]
QED

Theorem peak_stmt_declare_local_with_runs[local]:
  peak_stmt_stage_with_runs w t p (declare_local ce id ty)
Proof
  match_mp_tac peak_stmt_stage_no_restore >>
  simp[peak_stmt_stage_declare_local, declare_local_def] >> peak_stage_tac []
QED

Theorem peak_stmt_declare_stmt_with_runs[local]:
  peak_stmt_stage_with_runs w t p (declare_stmt_local ce s)
Proof
  Cases_on `s` >> pure_once_rewrite_tac[declare_stmt_local_def] >>
  FIRST [MATCH_ACCEPT_TAC peak_stmt_declare_local_with_runs,
         MATCH_ACCEPT_TAC (cj 2 peak_stmt_stage_pure_with_runs)]
QED

Theorem peak_stmt_nil_with_runs[local]:
  peak_stmt_stage_with_runs w t p (compile_stmts ce lc ty [])
Proof
  pure_once_rewrite_tac[compile_stmt_def] >>
  MATCH_ACCEPT_TAC (cj 2 peak_stmt_stage_pure_with_runs)
QED

Theorem peak_stmt_cons_with_runs[local]:
  (!cs ce'. ~block_is_terminated cs /\
      ce'.ce_func_defaults = ce.ce_func_defaults /\
      ce'.ce_ctor_exit_label = ce.ce_ctor_exit_label /\
    ce'.ce_struct_fields = ce.ce_struct_fields /\
    ce'.ce_func_return_type = ce.ce_func_return_type /\
    ce'.ce_return_pc = ce.ce_return_pc /\
    ce'.ce_raw_return = ce.ce_raw_return ==>
      peak_stmt_stage_with_runs w (peak_stmt_targets ce' lc) {} (compile_stmt ce' lc ty s) /\
      peak_stmt_stage_with_runs w (peak_stmt_targets ce' lc) {} (compile_stmts ce' lc ty ss)) ==>
  peak_stmt_stage_with_runs w (peak_stmt_targets ce lc) {} (compile_stmts ce lc ty (s::ss))
Proof
  strip_tac >> pure_once_rewrite_tac[compile_stmt_def] >>
  match_mp_tac peak_stmt_stage_bind_with_runs >> conj_tac
  >- MATCH_ACCEPT_TAC (cj 1 peak_stmt_stage_pure_with_runs) >>
  qx_gen_tac `cs` >> Cases_on `block_is_terminated cs` >> asm_simp_tac bool_ss []
  >- MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] (cj 2 peak_stmt_stage_pure_with_runs)) >>
  match_mp_tac (SIMP_RULE bool_ss [] (Q.ISPEC
    `\ce'. ce'.ce_func_defaults = ce.ce_func_defaults /\
           ce'.ce_ctor_exit_label = ce.ce_ctor_exit_label /\
    ce'.ce_struct_fields = ce.ce_struct_fields /\
    ce'.ce_func_return_type = ce.ce_func_return_type /\
    ce'.ce_return_pc = ce.ce_return_pc /\
    ce'.ce_raw_return = ce.ce_raw_return`
    (Q.GEN `P` peak_stmt_stage_bind_result_with_runs))) >>
  simp_tac bool_ss [peak_stmt_declaration_fields] >> conj_tac
  >- MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] peak_stmt_declare_stmt_with_runs) >>
  qx_gen_tac `ce'` >> strip_tac >>
  qpat_assum `!cs ce'. _ ==> _` (qspecl_then [`cs`, `ce'`] mp_tac) >>
  impl_tac >- simp[] >>
  `peak_stmt_targets ce' lc = peak_stmt_targets ce lc` by simp[peak_stmt_targets_def] >>
  asm_rewrite_tac [] >>
  disch_then (fn branches =>
    match_mp_tac (SIMP_RULE bool_ss [] peak_stmt_stage_ignore_with_runs) >>
    ACCEPT_TAC (SIMP_RULE bool_ss [] branches))
QED

Theorem peak_stmt_stage_emit_with_runs[local]:
  opc <> DALLOCA /\ opc <> SETFMP /\
  EVERY (\l. l IN t) (extend_window_targets (mk_inst 0 opc ops [])) ==>
  peak_stmt_stage_with_runs w t p (emit_op opc ops) /\
  peak_stmt_stage_with_runs w t p (emit_void opc ops) /\
  peak_stmt_stage_with_runs w t p (emit_inst opc ops outs)
Proof
  strip_tac >> conj_tac
  >- (match_mp_tac peak_stmt_stage_no_restore >> simp[peak_stmt_stage_emit, peak_expr_stage_emit]) >>
  conj_tac >> match_mp_tac peak_stmt_stage_no_restore >>
  simp[peak_stmt_stage_emit, peak_expr_stage_emit]
QED

Theorem peak_stmt_stage_jmp_with_runs[local]:
  l IN t ==> peak_stmt_stage_with_runs w t p (emit_jmp_if_not_terminated l)
Proof
  strip_tac >> match_mp_tac peak_stmt_stage_no_restore >>
  simp[peak_stmt_stage_jmp_live, emit_jmp_if_not_terminated_def] >> peak_stage_tac []
QED

Theorem peak_stmt_stage_block_ignore_with_runs[local]:
  l IN t /\ l IN p /\ peak_stmt_stage_with_runs w t (p DELETE l) n ==>
  peak_stmt_stage_with_runs w t p (comp_ignore_bind (new_block l) n)
Proof
  mp_tac (Q.INST [`window` |-> `w`, `f` |-> `\x. n`] peak_stmt_stage_block_with_runs) >>
  simp[comp_ignore_bind_def]
QED

fun peak_stmt_run_rule th =
  FIRST [match_mp_tac th, match_mp_tac (SIMP_RULE bool_ss [] th)];

val peak_stmt_run_step = FIRST [
    peak_stmt_run_rule peak_stmt_stage_fresh_with_runs,
    peak_stmt_run_rule peak_stmt_stage_block_ignore_with_runs,
    peak_stmt_run_rule peak_stmt_stage_ignore_with_runs,
    peak_stmt_run_rule peak_stmt_stage_bind_with_runs,
    conj_tac,
    MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] (cj 1 peak_stmt_stage_pure_with_runs)),
    MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] (cj 2 peak_stmt_stage_pure_with_runs)),
    FIRST (map (fn i => peak_stmt_run_rule (cj i peak_stmt_stage_emit_with_runs)) [3, 2, 1]) >>
      simp[peak_extend_window_targets_mk_inst] >> NO_TAC,
    peak_stmt_run_rule peak_stmt_stage_jmp_with_runs >> simp[] >> NO_TAC,
    CHANGED_TAC BETA_TAC,
    simp[pred_setTheory.DELETE_INSERT] >> NO_TAC,
    CHANGED_TAC (simp_tac bool_ss [pred_setTheory.DELETE_INSERT]),
    IF_CASES_TAC, gen_tac, disch_then (strip_assume_tac o SIMP_RULE (srw_ss()) [])];

Theorem peak_stmt_if_with_runs[local]:
  peak_stmt_stage w {} {} (lower_value compile_expr ce (BaseT BoolT) cond) /\
  peak_stmt_stage_with_runs w (peak_stmt_targets ce lc) {} (compile_stmts ce lc ty yes) /\
  peak_stmt_stage_with_runs w (peak_stmt_targets ce lc) {} (compile_stmts ce lc ty no) ==>
  peak_stmt_stage_with_runs w (peak_stmt_targets ce lc) {} (compile_stmt ce lc ty (If cond yes no))
Proof
  strip_tac >> pure_once_rewrite_tac[compile_stmt_def] >>
  match_mp_tac peak_stmt_stage_bind_with_runs >> conj_tac
  >- (match_mp_tac peak_stmt_stage_no_restore >> conj_tac
      >- (irule peak_stmt_stage_lift >> qexists_tac `{}` >> simp[]) >>
      simp[peak_stage_lower_value, peak_stage_compile_expr]) >>
  qx_gen_tac `condition` >> simp_tac bool_ss [] >>
  rpt (FIRST [
    peak_stmt_run_rule (Q.INST [`t` |-> `peak_stmt_targets ce lc`]
      peak_stmt_stage_lift_with_runs) >>
      conj_tac
      >- (simp[pred_setTheory.SUBSET_DEF] >> NO_TAC) >>
      first_assum (fn th => MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] th)),
    peak_stmt_run_step]) >>
  fs[]
QED

Triviality peak_if_prefix:
  peak_expr_stage {} {} (lower_value compile_expr ce (BaseT BoolT) cond) /\
  compile_state_ok a /\ compile_if_prefix ce cond a = ((el,ex),s) ==>
  peak_target_emit_step t a s /\ EVERY (\i. i.inst_opcode <> SETFMP) (added_insts a s) /\
  label_external s el /\ label_external s ex /\ el <> ex
Proof
  simp_tac bool_ss [] >> strip_tac >>
  `peak_expr_stage t {} (compile_if_prefix ce cond)` by
    (BETA_TAC >> peak_stage_tac []) >>
  qpat_assum `peak_expr_stage t {} _`
    (mp_tac o Q.SPEC `a` o REWRITE_RULE [peak_expr_stage_def]) >>
  asm_simp_tac (srw_ss()) [peak_expr_step_def] >> strip_tac >>
  simp[] >>
  qpat_x_assum `compile_if_prefix ce cond a = _` mp_tac >>
  simp_tac bool_ss [comp_bind_def, comp_ignore_bind_def, comp_return_def, LET_THM,
    fresh_label_def, new_block_def, loweringShapeRulesTheory.emit_inst_eq] >>
  pairarg_tac >> fs[] >>
  rename1 `lower_value _ _ _ _ _ = (_,v)` >>
  `compile_state_ok v` by
    (qpat_x_assum `peak_expr_stage {} {} _`
       (mp_tac o Q.SPEC `a` o REWRITE_RULE [peak_expr_stage_def]) >>
     fs[peak_expr_step_def, peak_target_emit_step_def]) >>
  strip_tac >> gvs[label_external_def, bound_labels_def,
    emitHelperPropsTheory.fresh_label_output_in_future,
    emitHelperPropsTheory.fresh_label_output_inj] >>
  fs[compile_state_ok_def, bound_labels_def, pred_setTheory.IN_DISJOINT] >>
  `!l. l IN compiler_labels_future v.cs_next_label ==>
    l <> v.cs_current_bb /\ ~MEM l (MAP (\bb. bb.bb_label) v.cs_blocks)` by metis_tac[] >>
  simp[emitHelperPropsTheory.fresh_label_output_in_future] >>
  rpt conj_tac >> strip_tac >> drule emitHelperPropsTheory.fresh_label_output_inj >> simp[]
QED

Triviality peak_if_trailer:
  compile_state_ok a /\ exit IN t /\
  (!l. open_lbl = SOME l ==> l IN t /\ l IN p /\ label_external a l) /\
  compile_if_trailer exit open_lbl a = (res,c) ==>
  peak_region_with_scoped_extend_runs mods w t p a c
Proof
  simp_tac bool_ss [] >> strip_tac >>
  qabbrev_tac `q = case open_lbl of NONE => {} | SOME l => {l}` >>
  `q SUBSET p /\ (!l. l IN q ==> label_external a l)` by
    (Cases_on `open_lbl` >> fs[Abbr `q`]) >>
  `peak_stmt_stage w t q (compile_if_trailer exit open_lbl) /\
   peak_expr_stage t q (compile_if_trailer exit open_lbl)` by
    (Cases_on `open_lbl` >> fs[Abbr `q`] >>
     (conj_tac
      >- peak_stmt_stage_tac [peak_stmt_stage_jmp_live]
      >- peak_stage_tac [emit_jmp_if_not_terminated_def])) >>
  `peak_region_with_scoped_extend_runs mods w t q a c` by
    (qpat_assum `peak_stmt_stage _ _ _ _`
       (mp_tac o Q.SPEC `a` o REWRITE_RULE [peak_stmt_stage_def]) >>
     qpat_assum `peak_expr_stage _ _ _`
       (mp_tac o Q.SPEC `a` o REWRITE_RULE [peak_expr_stage_def]) >>
     asm_simp_tac (srw_ss()) [peak_expr_step_def] >>
     strip_tac >> strip_tac >>
     mp_tac (Q.INST [`window` |-> `w`, `allowed` |-> `t`, `binds` |-> `q`,
       `st` |-> `a`, `st'` |-> `c`] peak_target_region_step_no_restore_scoped_runs) >>
     simp_tac bool_ss [] >> simp[]) >>
  irule (SIMP_RULE bool_ss [] peak_target_region_mono_scoped_runs) >>
  qexistsl_tac [`t`,`q`] >> fs[]
QED

Triviality loc_shape_frame_names:
  loc_shape_ok P a loc /\ loc_shape_ok (K T) b loc ==> loc_shape_ok P b loc
Proof
  Cases_on `loc` >> simp[loc_shape_ok_def, plain_operand_def] >> metis_tac[]
QED

Triviality cenv_shape_frame_names:
  cenv_shape_mode_ok P static a ce /\ cenv_shape_mode_ok (K T) static b ce ==>
  cenv_shape_mode_ok P static b ce
Proof
  simp[cenv_shape_mode_ok_def, plain_operand_def] >>
  BasicProvers.every_case_tac >> gvs[retpc_operand_def] >>
  metis_tac[loc_shape_frame_names, venomStateTheory.operand_11]
QED

Triviality peak_if_body_shape:
  ~supported_stmts_expr_exists (expr_shape_root_mode F) ss /\
  shape_state a /\ cenv_shape_mode_ok P F a ce /\ shape_fresh_names P a /\
  loop_ctx_shape_ok lc /\ compile_stmts ce lc ty ss a = ((),b) ==>
  shape_mode_extends P F (IS_SOME ce.ce_return_pc) compiler_label a b /\
  shape_state b /\ cenv_shape_mode_ok P F b ce
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`ce`,`lc`,`ty`,`ss`]
    (Q.INST [`VP` |-> `P`, `static` |-> `F`] (cj 2 compile_stmt_shape_mode))) >>
  impl_tac >- simp[] >>
  simp_tac bool_ss [shape_mode_step_def] >>
  disch_then (qspecl_then [`a`,`()`,`b`] mp_tac) >> simp[] >>
  strip_tac >>
  mp_tac (SIMP_RULE (srw_ss()) [shape_mode_stable_def]
    (Q.SPEC `ce` (Q.INST [`VP` |-> `P`, `static` |-> `F`] cenv_shape_ok_stable_mode))) >>
  metis_tac[]
QED

Triviality peak_if_trailer_cut:
  compiler_label exit /\ (!l. start = SOME l ==> compiler_label l) /\
  shape_state a /\ compile_if_trailer exit start a = (res,b) ==>
  shape_state b /\ a.cs_next_var <= b.cs_next_var /\
  (!P. shape_fresh_names P a ==>
    shape_mode_extends P F internal compiler_label a b)
Proof
  strip_tac >>
  `!P. shape_fresh_names P a ==>
    shape_mode_extends P F internal compiler_label a b /\ shape_state b` by
    (gen_tac >> strip_tac >>
     mp_tac (Q.INST [`VP` |-> `P`, `static` |-> `F`]
       compile_if_trailer_shape) >>
     impl_tac >- simp[] >>
     simp_tac bool_ss [shape_mode_step_def] >>
     disch_then (drule_all_then ACCEPT_TAC)) >>
  `shape_mode_extends (K T) F internal compiler_label a b /\ shape_state b` by
    (qpat_assum `!P. _ ==> _` (qspec_then `K T` mp_tac) >>
     simp_tac bool_ss [shape_fresh_names_unrestricted]) >>
  fs[shape_mode_extends_def] >> metis_tac[]
QED

Triviality peak_scope_gap_fresh:
  es'.cs_next_var <= b.cs_next_var ==>
  shape_fresh_names (\v. not_fresh_at es v \/ ~not_fresh_at es' v) b
Proof
  simp[shape_fresh_names_def] >>
  metis_tac[loweringShapeDefsTheory.not_fresh_at_mono]
QED

Triviality peak_scope_trailer_names:
  (!P. shape_fresh_names P b ==> shape_mode_extends P F internal compiler_label b c) /\
  es'.cs_next_var <= b.cs_next_var ==>
  EVERY (shape_inst_names (\v. not_fresh_at es v \/ ~not_fresh_at es' v)) (added_insts b c)
Proof
  strip_tac >> first_x_assum
    (qspec_then `\v. not_fresh_at es v \/ ~not_fresh_at es' v` mp_tac) >>
  simp_tac bool_ss [] >> impl_tac >- (irule peak_scope_gap_fresh >> simp[]) >>
  simp[shape_mode_extends_def]
QED

Theorem peak_if_policy_with_scoped_runs:
  peak_expr_stage {} {} (lower_value compile_expr ce (BaseT BoolT) cond) /\
  ~supported_expr_exists (expr_shape_root_mode F) cond /\
  ~supported_stmts_expr_exists (expr_shape_root_mode F) yes /\
  ~supported_stmts_expr_exists (expr_shape_root_mode F) no /\
  (!ss mid fin. (ss = yes \/ ss = no) /\
    compile_state_ok mid /\ shape_state mid /\ cenv_shape_mode_ok (K T) F mid ce /\
    compile_stmts ce lc ty ss mid = ((),fin) ==>
    peak_region_with_scoped_extend_runs mods w (peak_stmt_targets ce lc) {} mid fin) /\
  compile_state_ok a /\ shape_state a /\ cenv_shape_mode_ok (K T) F a ce /\
  loop_ctx_shape_ok lc /\ compile_stmt ce lc ty (If cond yes no) a = (res,c) /\
  peak_target_region_step w (peak_stmt_targets ce lc) {} a c ==>
  peak_region_with_scoped_extend_runs mods w (peak_stmt_targets ce lc) {} a c
Proof
  simp_tac bool_ss [] >> strip_tac >>
  drule (fst (EQ_IMP_RULE compile_if_cut)) >> strip_tac >>
  qabbrev_tac `t = peak_stmt_targets ce lc` >>
  qabbrev_tac `more = el INSERT ex INSERT t` >>
  qabbrev_tac `p = {el;ex}` >>
  `peak_target_emit_step t a s /\ EVERY (\i. i.inst_opcode <> SETFMP) (added_insts a s) /\
    label_external s el /\ label_external s ex /\ el <> ex` by metis_tac[peak_if_prefix] >>
  `compile_state_ok s` by fs[peak_target_emit_step_def] >>
  mp_tac (Q.INST [`VP` |-> `K T`, `static` |-> `F`] compile_if_prefix_shape) >>
  impl_tac >- simp[] >>
  simp_tac bool_ss [shape_mode_step_def] >>
  disch_then (qspecl_then [`a`,`(el,ex)`,`s`] mp_tac) >> simp[] >> strip_tac >>
  `shape_mode_extends (K T) F (IS_SOME ce.ce_return_pc) compiler_label s b /\
   shape_state b /\ cenv_shape_mode_ok (K T) F b ce` by
    metis_tac[peak_if_body_shape, shape_fresh_names_unrestricted] >>
  `peak_region_with_scoped_extend_runs mods w t {} s b` by
    (qpat_assum `!ss mid fin. _` (qspecl_then [`yes`, `s`, `b`] mp_tac) >>
     impl_tac >- asm_rewrite_tac [] >>
     simp_tac bool_ss []) >>
  `compile_state_ok b /\ label_external b el /\ label_external b ex` by
    metis_tac[peak_stmt_step_ok, peak_stmt_step_external, pred_setTheory.NOT_IN_EMPTY] >>
  `peak_region_with_scoped_extend_runs mods w more p b m` by
    (simp_tac bool_ss [] >> irule (SIMP_RULE bool_ss [] peak_if_trailer) >>
     conj_tac >- first_assum ACCEPT_TAC >> qexistsl_tac [`ex`, `SOME el`, `()`] >> simp[Abbr `p`, Abbr `more`]) >>
  `compile_state_ok m /\ label_external m ex` by
    (mp_tac (Q.INST [`p` |-> `{el}`, `t` |-> `more`, `a` |-> `b`,
       `c` |-> `m`, `exit` |-> `ex`, `open_lbl` |-> `SOME el`, `res` |-> `()`]
       peak_if_trailer) >>
     simp[Abbr `more`] >>
     metis_tac[peak_stmt_step_ok, peak_stmt_step_external, pred_setTheory.IN_SING]) >>
  `shape_state m /\ b.cs_next_var <= m.cs_next_var /\
    (!P. shape_fresh_names P b ==>
      shape_mode_extends P F (IS_SOME ce.ce_return_pc) compiler_label b m)` by
    metis_tac[peak_if_trailer_cut, optionTheory.SOME_11] >>
  `cenv_shape_mode_ok (K T) F m ce` by
    (mp_tac (SIMP_RULE (srw_ss()) [shape_mode_stable_def]
       (Q.SPEC `ce` (Q.INST [`VP` |-> `K T`, `static` |-> `F`] cenv_shape_ok_stable_mode))) >>
     metis_tac[shape_fresh_names_unrestricted]) >>
  `peak_region_with_scoped_extend_runs mods w t {} m d` by
    (qpat_assum `!ss mid fin. _` (qspecl_then [`no`, `m`, `d`] mp_tac) >>
     impl_tac >- asm_rewrite_tac [] >>
     simp_tac bool_ss []) >>
  `compile_state_ok d /\ label_external d ex` by
    metis_tac[peak_stmt_step_ok, peak_stmt_step_external, pred_setTheory.NOT_IN_EMPTY] >>
  qabbrev_tac `tail = if ~block_is_terminated b \/ ~block_is_terminated d then SOME ex else NONE` >>
  `peak_region_with_scoped_extend_runs mods w more p d c` by
    (simp_tac bool_ss [] >> irule (SIMP_RULE bool_ss [] peak_if_trailer) >>
     conj_tac >- first_assum ACCEPT_TAC >> qexistsl_tac [`ex`,`tail`,`res`] >> simp[Abbr `tail`, Abbr `p`, Abbr `more`] >>
     IF_CASES_TAC >> simp[]) >>
  `shape_state d /\ m.cs_next_var <= d.cs_next_var` by
    (mp_tac (Q.INST [`P` |-> `K T`, `a` |-> `m`, `b` |-> `d`, `ss` |-> `no`]
      peak_if_body_shape) >> simp[shape_mode_extends_def]) >>
  `d.cs_next_var <= c.cs_next_var /\ (!P. shape_fresh_names P d ==>
    shape_mode_extends P F (IS_SOME ce.ce_return_pc) compiler_label d c)` by
    (mp_tac (Q.INST [`a` |-> `d`, `b` |-> `c`, `exit` |-> `ex`,
      `start` |-> `tail`, `internal` |-> `IS_SOME ce.ce_return_pc`] peak_if_trailer_cut) >>
     simp[Abbr `tail`]) >>
  `a.cs_next_var <= s.cs_next_var /\ s.cs_next_var <= b.cs_next_var` by fs[shape_mode_extends_def] >>
  `!es es'. s.cs_next_var <= es.cs_next_var /\ es'.cs_next_var <= b.cs_next_var ==>
      EVERY (shape_inst_names (\v. not_fresh_at es v \/ ~not_fresh_at es' v))
        (added_insts b m)` by
    (rpt strip_tac >> irule peak_scope_trailer_names >>
     conj_tac >- (qexists_tac `IS_SOME ce.ce_return_pc` >> simp[]) >> simp[]) >>
  `!es es'. s.cs_next_var <= es.cs_next_var /\ es'.cs_next_var <= m.cs_next_var ==>
      EVERY (shape_inst_names (\v. not_fresh_at es v \/ ~not_fresh_at es' v))
        (added_insts m d)` by
    (rpt strip_tac >>
     qabbrev_tac `scope = \v. not_fresh_at es v \/ ~not_fresh_at es' v` >>
     `cenv_shape_mode_ok scope F s ce` by
       (irule cenv_shape_restrict_names >> simp[Abbr `scope`] >>
        rpt strip_tac >> disj1_tac >> irule loweringShapeDefsTheory.not_fresh_at_mono >>
        qexists_tac `s` >> simp[]) >>
     `cenv_shape_mode_ok scope F m ce` by metis_tac[cenv_shape_frame_names] >>
     `shape_fresh_names scope m` by
       (simp[Abbr `scope`, peak_scope_gap_fresh]) >>
     mp_tac (Q.INST [`P` |-> `scope`, `a` |-> `m`, `b` |-> `d`, `ss` |-> `no`]
       peak_if_body_shape) >> simp[shape_mode_extends_def]) >>
  `!es es'. s.cs_next_var <= es.cs_next_var /\ es'.cs_next_var <= d.cs_next_var ==>
      EVERY (shape_inst_names (\v. not_fresh_at es v \/ ~not_fresh_at es' v))
        (added_insts d c)` by
    (rpt strip_tac >> irule peak_scope_trailer_names >>
     conj_tac >- (qexists_tac `IS_SOME ce.ce_return_pc` >> simp[]) >> simp[]) >>
  `peak_region_with_scoped_extend_runs mods w more p s b /\
    peak_region_with_scoped_extend_runs mods w more p m d` by
    (simp_tac bool_ss [] >> conj_tac >> irule (SIMP_RULE bool_ss [] peak_target_region_mono_scoped_runs) >>
     qexistsl_tac [`t`,`{}`] >> simp[Abbr `more`, pred_setTheory.SUBSET_DEF]) >>
  `s.cs_next_var <= m.cs_next_var` by
    (irule LESS_EQ_TRANS >> qexists_tac `b.cs_next_var` >> simp[]) >>
  `s.cs_next_var <= d.cs_next_var` by
    (irule LESS_EQ_TRANS >> qexists_tac `m.cs_next_var` >> simp[]) >>
  `peak_region_with_scoped_extend_runs mods w more p s m` by
    (simp_tac bool_ss [] >> irule (SIMP_RULE bool_ss [] peak_target_region_step_compose_scoped_extend_runs) >>
     qexists_tac `b` >> RULE_ASSUM_TAC (SIMP_RULE bool_ss []) >> asm_simp_tac bool_ss []) >>
  `peak_region_with_scoped_extend_runs mods w more p s d` by
    (simp_tac bool_ss [] >> irule (SIMP_RULE bool_ss [] peak_target_region_step_compose_scoped_extend_runs) >>
     qexists_tac `m` >> RULE_ASSUM_TAC (SIMP_RULE bool_ss []) >> asm_simp_tac bool_ss []) >>
  `peak_region_with_scoped_extend_runs mods w more p s c` by
    (simp_tac bool_ss [] >> irule (SIMP_RULE bool_ss [] peak_target_region_step_compose_scoped_extend_runs) >>
     qexists_tac `d` >> RULE_ASSUM_TAC (SIMP_RULE bool_ss []) >> asm_simp_tac bool_ss []) >>
  mp_tac (Q.INST [`t` |-> `t`, `p` |-> `{}`, `b` |-> `s`,
    `binds` |-> `p`, `more` |-> `more`] peak_target_scoped_runs_after_plain_prefix) >>
  impl_tac >-
    (RULE_ASSUM_TAC (SIMP_RULE bool_ss []) >> asm_simp_tac bool_ss [] >>
     simp[Abbr `more`] >> rpt strip_tac >> gvs[label_external_def]) >>
  simp_tac bool_ss []
QED

Theorem peak_stmt_stage_range_primitives[local]:
  peak_stmt_stage_with_runs w t p (compile_range_bound_checks lo hi r bound signed) /\
  peak_stmt_stage_with_runs w t p (emit_local_alloca ce id) /\
  peak_stmt_stage_with_runs w t p fresh_var
Proof
  conj_tac
  >- (match_mp_tac peak_stmt_stage_no_restore >>
      simp[peak_stmt_stage_control_ops, compile_range_bound_checks_def] >> peak_stage_tac []) >>
  conj_tac
  >- (match_mp_tac peak_stmt_stage_no_restore >>
      simp[peak_stmt_stage_control_ops, emit_local_alloca_def] >> peak_stage_tac []) >>
  match_mp_tac peak_stmt_stage_no_restore >>
  simp[peak_stmt_stage_primitives, peak_expr_stage_vars]
QED

Theorem peak_stmt_stage_decl_bind_with_runs[local]:
  (!ce'. ce'.ce_func_defaults = ce.ce_func_defaults /\
         ce'.ce_ctor_exit_label = ce.ce_ctor_exit_label /\
    ce'.ce_struct_fields = ce.ce_struct_fields /\
    ce'.ce_func_return_type = ce.ce_func_return_type /\
    ce'.ce_return_pc = ce.ce_return_pc /\
    ce'.ce_raw_return = ce.ce_raw_return ==>
         peak_stmt_stage_with_runs w t p (f ce')) ==>
  peak_stmt_stage_with_runs w t p (comp_bind (declare_local ce id ty) f)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  match_mp_tac (SIMP_RULE bool_ss [] (Q.ISPEC
    `\ce'. ce'.ce_func_defaults = ce.ce_func_defaults /\
           ce'.ce_ctor_exit_label = ce.ce_ctor_exit_label /\
    ce'.ce_struct_fields = ce.ce_struct_fields /\
    ce'.ce_func_return_type = ce.ce_func_return_type /\
    ce'.ce_return_pc = ce.ce_return_pc /\
    ce'.ce_raw_return = ce.ce_raw_return`
    (Q.GEN `P` peak_stmt_stage_bind_result_with_runs))) >>
  simp_tac bool_ss [peak_stmt_declaration_fields] >> conj_tac
  >- MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] peak_stmt_declare_local_with_runs) >>
  first_assum ACCEPT_TAC
QED

Theorem peak_stmt_stage_loop_body_with_runs[local]:
  (!ce' brk cont. ce'.ce_func_defaults = ce.ce_func_defaults /\
    ce'.ce_ctor_exit_label = ce.ce_ctor_exit_label /\
    ce'.ce_struct_fields = ce.ce_struct_fields /\
    ce'.ce_func_return_type = ce.ce_func_return_type /\
    ce'.ce_return_pc = ce.ce_return_pc /\
    ce'.ce_raw_return = ce.ce_raw_return ==>
    peak_stmt_stage_with_runs w (peak_stmt_targets ce' (InLoop brk cont)) {}
      (compile_stmts ce' (InLoop brk cont) ty stmts)) ==>
  !ce' brk cont allowed pending.
    ce'.ce_func_defaults = ce.ce_func_defaults /\
    ce'.ce_ctor_exit_label = ce.ce_ctor_exit_label /\
    ce'.ce_struct_fields = ce.ce_struct_fields /\
    ce'.ce_func_return_type = ce.ce_func_return_type /\
    ce'.ce_return_pc = ce.ce_return_pc /\
    ce'.ce_raw_return = ce.ce_raw_return /\ brk IN allowed /\ cont IN allowed /\
    (!l. ce.ce_ctor_exit_label = SOME l ==> l IN allowed) ==>
    peak_stmt_stage_with_runs w allowed pending (compile_stmts ce' (InLoop brk cont) ty stmts)
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  match_mp_tac (Q.INST [`t` |-> `peak_stmt_targets ce' (InLoop brk cont)`]
    peak_stmt_stage_lift_with_runs) >> conj_tac
  >- (simp[pred_setTheory.SUBSET_DEF, peak_stmt_targets_def] >> metis_tac[]) >>
  first_assum (qspecl_then [`ce'`, `brk`, `cont`] mp_tac) >>
  asm_simp_tac bool_ss []
QED

Theorem peak_stmt_stage_range_checks_with_runs[local]:
  peak_stmt_stage_with_runs w t p
    (case (lo,hi) of
       (Literal _ (IntL start_n),Literal _ (IntL end_n)) =>
         comp_return (Lit (i2w end_n - i2w start_n))
     | _ => emit_op SUB [end_op; start_op]) /\
  peak_stmt_stage_with_runs w t p
    (case (lo,hi) of
       (Literal _ (IntL _),Literal _ (IntL _)) => comp_return ()
     | _ => compile_range_bound_checks start_op end_op rounds bound signed)
Proof
  conj_tac >>
  rpt (FIRST [
    MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] (cj 2 peak_stmt_stage_pure_with_runs)),
    MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] (cj 1 peak_stmt_stage_range_primitives)),
    peak_stmt_run_rule (cj 1 peak_stmt_stage_emit_with_runs) >>
      simp[peak_extend_window_targets_mk_inst] >> NO_TAC,
    BasicProvers.TOP_CASE_TAC >> asm_simp_tac bool_ss []])
QED

Theorem peak_stmt_stage_range_store_with_runs[local]:
  peak_stmt_stage_with_runs w t p
    (case FLOOKUP ce.ce_vars id of
       SOME (MemLoc off _) => emit_void MSTORE [Lit (n2w off); Var reg]
     | SOME (PtrVar ptr_op _) => emit_void MSTORE [ptr_op; Var reg]
     | _ => emit_void INVALID [])
Proof
  rpt (BasicProvers.TOP_CASE_TAC >> asm_simp_tac bool_ss []) >>
  peak_stmt_run_rule (cj 2 peak_stmt_stage_emit_with_runs) >>
  simp[peak_extend_window_targets_mk_inst]
QED
fun peak_stmt_run_prefix th =
  FIRST [MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] th),
         peak_stmt_run_rule th >> simp[peak_extend_window_targets_mk_inst]];

fun peak_stmt_run_ignore th =
  peak_stmt_run_rule peak_stmt_stage_ignore_with_runs >>
  (conj_tac >- peak_stmt_run_prefix th);

fun peak_stmt_run_bind th =
  peak_stmt_run_rule peak_stmt_stage_bind_with_runs >>
  (conj_tac >- peak_stmt_run_prefix th) >> gen_tac >> BETA_TAC;

val peak_stmt_run_open =
  peak_stmt_run_rule peak_stmt_stage_block_ignore_with_runs >>
  (conj_tac >- simp[]) >> (conj_tac >- simp[]) >>
  asm_simp_tac bool_ss [pred_setTheory.DELETE_INSERT];

Theorem peak_stmt_range_with_runs[local]:
  peak_stmt_stage w {} {} (lower_value compile_expr ce fty lo) /\
  peak_stmt_stage w {} {} (lower_value compile_expr ce fty hi) /\
  (!ce' brk cont. ce'.ce_func_defaults = ce.ce_func_defaults /\
    ce'.ce_ctor_exit_label = ce.ce_ctor_exit_label /\
    ce'.ce_struct_fields = ce.ce_struct_fields /\
    ce'.ce_func_return_type = ce.ce_func_return_type /\
    ce'.ce_return_pc = ce.ce_return_pc /\
    ce'.ce_raw_return = ce.ce_raw_return ==>
    peak_stmt_stage_with_runs w (peak_stmt_targets ce' (InLoop brk cont)) {}
      (compile_stmts ce' (InLoop brk cont) ty stmts)) ==>
  peak_stmt_stage_with_runs w (peak_stmt_targets ce lc) {}
    (compile_stmt ce lc ty (For id fty (Range lo hi) bound stmts))
Proof
  strip_tac >> drule_then assume_tac peak_stmt_stage_loop_body_with_runs >>
  pure_once_rewrite_tac[compile_stmt_def] >>
  simp_tac bool_ss [LET_THM] >>
  NTAC 2
    (peak_stmt_run_rule peak_stmt_stage_bind_with_runs >> conj_tac
     >- (peak_stmt_run_rule peak_stmt_stage_no_restore >> conj_tac
         >- (irule peak_stmt_stage_lift >> qexists_tac `{}` >> simp[]) >>
         simp[peak_stage_lower_value, peak_stage_compile_expr]) >>
     gen_tac >> BETA_TAC) >>
  peak_stmt_run_rule peak_stmt_stage_bind_with_runs >> conj_tac
  >- MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] (cj 1 peak_stmt_stage_range_checks_with_runs)) >>
  gen_tac >> BETA_TAC >>
  peak_stmt_run_rule peak_stmt_stage_decl_bind_with_runs >>
  gen_tac >> strip_tac >> BETA_TAC >>
  peak_stmt_run_rule peak_stmt_stage_ignore_with_runs >> conj_tac
  >- MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] (cj 2 peak_stmt_stage_range_primitives)) >>
  NTAC 5
    (peak_stmt_run_rule peak_stmt_stage_fresh_with_runs >>
     gen_tac >> disch_then (strip_assume_tac o SIMP_RULE (srw_ss()) []) >> BETA_TAC) >>
  peak_stmt_run_ignore (cj 3 peak_stmt_stage_emit_with_runs) >>
  peak_stmt_run_open >>
  peak_stmt_run_bind (cj 3 peak_stmt_stage_range_primitives) >>
  peak_stmt_run_ignore (cj 3 peak_stmt_stage_emit_with_runs) >>
  peak_stmt_run_ignore (cj 2 peak_stmt_stage_range_checks_with_runs) >>
  peak_stmt_run_bind (cj 1 peak_stmt_stage_emit_with_runs) >>
  peak_stmt_run_ignore (cj 3 peak_stmt_stage_emit_with_runs) >>
  peak_stmt_run_open >>
  peak_stmt_run_bind (cj 1 peak_stmt_stage_emit_with_runs) >>
  peak_stmt_run_ignore (cj 3 peak_stmt_stage_emit_with_runs) >>
  peak_stmt_run_open >>
  peak_stmt_run_ignore peak_stmt_stage_range_store_with_runs >>
  peak_stmt_run_rule peak_stmt_stage_ignore_with_runs >> conj_tac
  >- (gen_tac >> strip_tac >>
      qpat_assum `!env brk cont allowed pending st. _ ==>
        peak_region_with_extend_runs w allowed pending st
          (SND (compile_stmts env (InLoop brk cont) ty stmts st))`
        (match_mp_tac o SIMP_RULE bool_ss []) >>
      simp[peak_stmt_targets_def]) >>
  peak_stmt_run_ignore peak_stmt_stage_jmp_with_runs >>
  peak_stmt_run_open >>
  peak_stmt_run_bind (cj 1 peak_stmt_stage_emit_with_runs) >>
  NTAC 2 (peak_stmt_run_ignore (cj 3 peak_stmt_stage_emit_with_runs)) >>
  peak_stmt_run_open >>
  MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] (cj 2 peak_stmt_stage_pure_with_runs))
QED

Triviality peak_range_checks_next_label:
  (case (lo,hi) of
     (Literal _ (IntL _), Literal _ (IntL _)) => comp_return ()
   | _ => compile_range_bound_checks first last rounds limit signed) a = ((),b) ==>
  b.cs_next_label = a.cs_next_label
Proof
  `!x. (compile_range_bound_checks first last rounds limit signed x = ((),b)) ==>
    b.cs_next_label = x.cs_next_label` by
    (Cases_on `signed` >> simp[compile_range_bound_checks_def,
     loweringShapeRulesTheory.emit_op_eq, comp_bind_def, comp_ignore_bind_def,
     comp_return_def, emit_void_def, fresh_id_def, emit_def] >> rpt strip_tac >> gvs[]) >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp[comp_return_def]) >>
  strip_tac >> gvs[]
QED

Triviality peak_range_prefix_scope_fields:
  compile_for_range_prefix ce id fty lo hi bound a = ((env,exit,incr,cond,counter),b) ==>
  env.ce_func_defaults = ce.ce_func_defaults /\ env.ce_ctor_exit_label = ce.ce_ctor_exit_label /\
  env.ce_struct_fields = ce.ce_struct_fields /\
  incr <> exit /\
  EVERY (\l. l NOTIN compiler_labels_future b.cs_next_label) [incr;exit;cond]
Proof
  simp_tac bool_ss [comp_bind_def, comp_ignore_bind_def, comp_return_def, LET_THM,
    fresh_label_def, new_block_def, emit_inst_def, emit_op_def, emit_def, fresh_var_def,
    fresh_id_def] >>
  rpt (pairarg_tac >> fs[]) >> strip_tac >>
  rename1 `declare_local ce id fty sr = (env0,sd)` >>
  mp_tac (Q.SPEC `sr` (Q.INST [`ty` |-> `fty`] (cj 1 peak_stmt_declaration_fields))) >>
  asm_simp_tac bool_ss [pairTheory.FST] >> strip_tac >>
  gvs[] >>
  qpat_assum `_ = ((),b)` (fn th =>
    qabbrev_tac `before_store = ^(rand (lhs (concl th)))`) >>
  `b.cs_next_label = before_store.cs_next_label` by
    (qpat_x_assum `_ = ((),b)` mp_tac >>
     rpt (BasicProvers.TOP_CASE_TAC >> simp[]) >>
     simp[emit_void_def, comp_bind_def, fresh_id_def, emit_def] >>
     strip_tac >> gvs[Abbr `before_store`]) >>
  rename1 `emit_local_alloca env id sd = ((),reserved)` >>
  `b.cs_next_label = reserved.cs_next_label + 5` by
    (qpat_x_assum `_ (reserved with <|cs_next_var := _; cs_next_label := _; cs_next_id := _; cs_current_bb := _; cs_current_insts := _; cs_blocks := _|>) = ((),_)`
      (mp_tac o MATCH_MP (SIMP_RULE bool_ss [pairTheory.pair_case_def]
        peak_range_checks_next_label)) >> simp[Abbr `before_store`]) >>
  simp[emitHelperPropsTheory.fresh_label_output_in_future] >>
  strip_tac >> drule emitHelperPropsTheory.fresh_label_output_inj >> simp[]
QED

Triviality peak_range_prefix_return_fields:
  compile_for_range_prefix ce id fty lo hi bound a = ((env,exit,incr,cond,counter),b) ==>
  env.ce_func_return_type = ce.ce_func_return_type /\
  env.ce_return_pc = ce.ce_return_pc /\
  env.ce_raw_return = ce.ce_raw_return
Proof
  simp_tac bool_ss [comp_bind_def, comp_ignore_bind_def, comp_return_def, LET_THM] >>
  rpt (pairarg_tac >> fs[]) >> strip_tac >>
  rename1 `declare_local ce id fty sr = (env0,sd)` >>
  mp_tac (Q.SPEC `sr` (Q.INST [`ty` |-> `fty`] (cj 1 peak_stmt_declaration_fields))) >>
  asm_simp_tac bool_ss [pairTheory.FST] >> strip_tac >> gvs[]
QED

Theorem peak_range_prefix_with_scoped_runs:
  peak_stmt_stage w {} {} (lower_value compile_expr ce fty lo) /\
  peak_stmt_stage w {} {} (lower_value compile_expr ce fty hi) /\
  peak_expr_stage {} {} (lower_value compile_expr ce fty lo) /\
  peak_expr_stage {} {} (lower_value compile_expr ce fty hi) /\
  compile_state_ok a /\
  compile_for_range_prefix ce id fty lo hi bound a = (parts,b) ==>
  peak_target_emit_step t a b /\
  EVERY (\i. i.inst_opcode <> SETFMP) (added_insts a b)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  `peak_stmt_stage w t {} (compile_for_range_prefix ce id fty lo hi bound)` by
    (BETA_TAC >> peak_stmt_loop_tac
      [compile_range_bound_checks_def, emit_local_alloca_def]) >>
  `peak_expr_stage t {} (compile_for_range_prefix ce id fty lo hi bound)` by
    (BETA_TAC >> peak_stage_tac [compile_range_bound_checks_def, emit_local_alloca_def,
       declare_local_def]) >>
  `peak_target_region_step w t {} a b /\ EVERY (\i. i.inst_opcode <> SETFMP) (added_insts a b)` by
    (qpat_x_assum `peak_stmt_stage w t {} (compile_for_range_prefix ce id fty lo hi bound)`
       (mp_tac o Q.SPEC `a` o REWRITE_RULE [peak_stmt_stage_def]) >>
     qpat_x_assum `peak_expr_stage t {} (compile_for_range_prefix ce id fty lo hi bound)`
       (mp_tac o Q.SPEC `a` o REWRITE_RULE [peak_expr_stage_def]) >>
     asm_simp_tac (srw_ss()) [peak_expr_step_def]) >>
  fs[peak_target_region_step_def]
QED

Theorem peak_range_tail_with_scoped_runs:
  peak_region_with_scoped_extend_runs mods w t {incr;exit} a b /\
  incr IN t /\ exit IN t /\ cond IN t /\ incr <> exit /\
  compile_state_ok c /\
  EVERY (\l. l NOTIN compiler_labels_future b.cs_next_label) [incr;exit] /\
  a.cs_next_var <= b.cs_next_var /\ b.cs_next_var <= c.cs_next_var /\
  (!es es'. a.cs_next_var <= es.cs_next_var /\ es'.cs_next_var <= b.cs_next_var ==>
    EVERY (shape_inst_names (\v. not_fresh_at es v \/ ~not_fresh_at es' v)) (added_insts b c)) /\
  compile_for_loop_tail exit incr cond counter b = (result,c) ==>
  peak_region_with_scoped_extend_runs mods w t {incr;exit} a c
Proof
  simp_tac bool_ss [] >> strip_tac >>
  `!l. l IN {incr;exit} ==> label_external b l` by
    (qpat_x_assum `compile_for_loop_tail _ _ _ _ _ = _` mp_tac >>
     simp_tac bool_ss [comp_bind_def, comp_ignore_bind_def, new_block_def,
       loweringShapeRulesTheory.emit_inst_eq, loweringShapeRulesTheory.emit_op_eq,
       comp_return_def, LET_THM] >>
     Cases_on `block_is_terminated b` >>
     simp[emit_jmp_if_not_terminated_def, loweringShapeRulesTheory.emit_inst_eq,
       comp_get_def, comp_bind_def, comp_return_def] >>
     strip_tac >> gvs[compile_state_ok_def, label_external_def, bound_labels_def] >>
     rpt strip_tac >> gvs[]) >>
  `compile_state_ok b` by metis_tac[peak_stmt_step_ok] >>
  `peak_stmt_stage w t {incr;exit} (compile_for_loop_tail exit incr cond counter)` by
    (BETA_TAC >> peak_stmt_stage_tac [peak_stmt_stage_jmp_live]) >>
  `peak_expr_stage t {incr;exit} (compile_for_loop_tail exit incr cond counter)` by
    (BETA_TAC >> peak_stage_tac [emit_jmp_if_not_terminated_def]) >>
  `peak_target_region_step w t {incr;exit} b c /\ EVERY (\i. i.inst_opcode <> SETFMP) (added_insts b c)` by
    (qpat_x_assum `peak_stmt_stage _ _ _ _`
       (mp_tac o Q.SPEC `b` o REWRITE_RULE [peak_stmt_stage_def]) >>
     qpat_x_assum `peak_expr_stage _ _ _`
       (mp_tac o Q.SPEC `b` o REWRITE_RULE [peak_expr_stage_def]) >>
     asm_simp_tac (srw_ss()) [peak_expr_step_def]) >>
  irule (SIMP_RULE bool_ss [] peak_target_region_step_compose_scoped_extend_runs) >>
  qexists_tac `b` >> asm_simp_tac bool_ss [] >>
  mp_tac (SIMP_RULE bool_ss [] (Q.INST
    [`st` |-> `b`, `st'` |-> `c`, `window` |-> `w`, `allowed` |-> `t`, `binds` |-> `{incr;exit}`]
    peak_target_region_step_no_restore_scoped_runs)) >>
  asm_simp_tac bool_ss []
QED

Triviality peak_loop_policy_scope_cut:
  (!env brk incr mid finish.
    env.ce_func_defaults = ce.ce_func_defaults /\
    env.ce_ctor_exit_label = ce.ce_ctor_exit_label /\
    env.ce_struct_fields = ce.ce_struct_fields /\
    env.ce_func_return_type = ce.ce_func_return_type /\
    env.ce_return_pc = ce.ce_return_pc /\
    env.ce_raw_return = ce.ce_raw_return /\
    compile_state_ok mid /\ shape_state mid /\
    cenv_shape_mode_ok (K T) F mid env /\ loop_ctx_shape_ok (InLoop brk incr) /\
    SND (compile_stmts env (InLoop brk incr) ty ss mid) = finish ==>
    peak_region_with_scoped_extend_runs mods w (peak_stmt_targets env (InLoop brk incr)) {} mid finish) /\
  env.ce_func_defaults = ce.ce_func_defaults /\
  env.ce_ctor_exit_label = ce.ce_ctor_exit_label /\
  env.ce_struct_fields = ce.ce_struct_fields /\
  env.ce_func_return_type = ce.ce_func_return_type /\
  env.ce_return_pc = ce.ce_return_pc /\
  env.ce_raw_return = ce.ce_raw_return /\
  shape_state mid /\ cenv_shape_mode_ok (K T) F mid env /\
  loop_ctx_shape_ok (InLoop exit_lbl incr_lbl) /\
  SND (compile_stmts env (InLoop exit_lbl incr_lbl) ty ss mid) = after_body /\
  a.cs_next_var <= mid.cs_next_var /\ mid.cs_next_var <= after_body.cs_next_var /\
  after_body.cs_next_var <= c.cs_next_var /\
  (!es es'. mid.cs_next_var <= es.cs_next_var /\ es'.cs_next_var <= after_body.cs_next_var ==>
    EVERY (shape_inst_names (\v. not_fresh_at es v \/ ~not_fresh_at es' v)) (added_insts after_body c)) /\
  compile_for_loop_tail exit_lbl incr_lbl cond_lbl counter after_body = (result,c) /\
  incr_lbl <> exit_lbl /\
  EVERY (\l. l NOTIN compiler_labels_future mid.cs_next_label) [incr_lbl;exit_lbl;cond_lbl] /\
  peak_target_emit_step (peak_stmt_targets ce lc) a mid /\
  EVERY (\i. i.inst_opcode <> SETFMP) (added_insts a mid) /\
  peak_target_region_step w (peak_stmt_targets ce lc) {} a c ==>
  peak_region_with_scoped_extend_runs mods w (peak_stmt_targets ce lc) {} a c
Proof
  simp_tac bool_ss [] >> strip_tac >>
  `compile_state_ok mid /\ compile_state_ok c` by
    fs[peak_target_region_step_def, peak_target_emit_step_def] >>
  qpat_x_assum `!env brk incr mid. _ ==> _`
    (qspecl_then [`env`, `exit_lbl`, `incr_lbl`, `mid`] mp_tac) >>
  impl_tac >- simp[] >>
  asm_simp_tac bool_ss [] >> strip_tac >>
  qabbrev_tac `more = incr_lbl INSERT exit_lbl INSERT cond_lbl INSERT peak_stmt_targets ce lc` >>
  `peak_region_with_scoped_extend_runs mods w more {incr_lbl;exit_lbl} mid after_body` by
    (simp_tac bool_ss [] >> irule (SIMP_RULE bool_ss [] peak_target_region_mono_scoped_runs) >>
     qexistsl_tac [`peak_stmt_targets env (InLoop exit_lbl incr_lbl)`, `{}`] >>
     asm_simp_tac bool_ss [] >> simp[Abbr `more`, pred_setTheory.SUBSET_DEF, peak_stmt_targets_def] >>
     metis_tac[]) >>
  `EVERY (\l. l NOTIN compiler_labels_future after_body.cs_next_label) [incr_lbl;exit_lbl]` by
    (fs[peak_target_region_step_def, peak_target_emit_step_def] >> metis_tac[emitHelperPropsTheory.compiler_labels_future_antimono, pred_setTheory.SUBSET_DEF]) >>
  `peak_region_with_scoped_extend_runs mods w more {incr_lbl;exit_lbl} mid c` by
    (simp_tac bool_ss [] >> irule (SIMP_RULE bool_ss [] peak_range_tail_with_scoped_runs) >>
     RULE_ASSUM_TAC (SIMP_RULE bool_ss []) >>
     asm_simp_tac (srw_ss()) [Abbr `more`] >>
     qexistsl_tac [`after_body`, `cond_lbl`, `counter`] >>
     RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) []) >>
     asm_simp_tac (srw_ss()) [] >> metis_tac[]) >>
  mp_tac (Q.INST [`t` |-> `peak_stmt_targets ce lc`, `p` |-> `{}`,
    `b` |-> `mid`, `binds` |-> `{incr_lbl;exit_lbl}`, `more` |-> `more`]
    peak_target_scoped_runs_after_plain_prefix) >>
  impl_tac >-
    (fs[Abbr `more`] >> metis_tac[]) >>
  simp_tac bool_ss []
QED
Theorem peak_range_policy_with_scoped_runs:
  peak_stmt_stage w {} {} (lower_value compile_expr ce fty lo) /\
  peak_stmt_stage w {} {} (lower_value compile_expr ce fty hi) /\
  peak_expr_stage {} {} (lower_value compile_expr ce fty lo) /\
  peak_expr_stage {} {} (lower_value compile_expr ce fty hi) /\
  ~supported_expr_exists (expr_shape_root_mode F) lo /\
  ~supported_expr_exists (expr_shape_root_mode F) hi /\
  ~supported_stmts_expr_exists (expr_shape_root_mode F) ss /\
  (!env brk incr mid finish.
    env.ce_func_defaults = ce.ce_func_defaults /\
    env.ce_ctor_exit_label = ce.ce_ctor_exit_label /\
    env.ce_struct_fields = ce.ce_struct_fields /\
    env.ce_func_return_type = ce.ce_func_return_type /\
    env.ce_return_pc = ce.ce_return_pc /\
    env.ce_raw_return = ce.ce_raw_return /\
    compile_state_ok mid /\ shape_state mid /\
    cenv_shape_mode_ok (K T) F mid env /\ loop_ctx_shape_ok (InLoop brk incr) /\
    SND (compile_stmts env (InLoop brk incr) ty ss mid) = finish ==>
    peak_region_with_scoped_extend_runs mods w (peak_stmt_targets env (InLoop brk incr)) {} mid finish) /\
  shape_state a /\ cenv_shape_mode_ok (K T) F a ce /\ loop_ctx_shape_ok lc /\
  compile_stmt ce lc ty (For id fty (Range lo hi) bound ss) a = (result,c) /\
  peak_target_region_step w (peak_stmt_targets ce lc) {} a c /\ compile_state_ok a ==>
  peak_region_with_scoped_extend_runs mods w (peak_stmt_targets ce lc) {} a c
Proof
  simp_tac bool_ss [] >> strip_tac >>
  mp_tac (Q.INST [`VP` |-> `K T`, `cenv` |-> `ce`, `lctx` |-> `lc`,
    `start_e` |-> `lo`, `end_e` |-> `hi`, `loop_body` |-> `ss`, `st` |-> `a`, `out_st` |-> `c`]
    compile_for_range_shape_scope_cut) >>
  impl_tac >- simp[] >> strip_tac >>
  drule peak_range_prefix_return_fields >> strip_tac >>
  drule peak_range_prefix_scope_fields >> simp[] >> strip_tac >>
  drule_all_then strip_assume_tac
    (Q.INST [`t` |-> `peak_stmt_targets ce lc`] peak_range_prefix_with_scoped_runs) >>
  mp_tac (Q.INST [`env` |-> `env`, `exit_lbl` |-> `exit_lbl`,
    `incr_lbl` |-> `incr_lbl`, `cond_lbl` |-> `cond_lbl`, `counter` |-> `counter`,
    `mid` |-> `mid`, `after_body` |-> `after_body`] peak_loop_policy_scope_cut) >>
  asm_simp_tac bool_ss [EVERY_DEF]
QED

Theorem peak_stmt_array_primitives_with_runs[local]:
  peak_stmt_stage_with_runs w t p (compile_alloc_buffer n) /\
  peak_stmt_stage_with_runs w t p (compile_ptr_load ctor imm loc src) /\
  peak_stmt_stage_with_runs w t p (compile_store_memory ce src dst dt st) /\
  peak_stmt_stage_with_runs w t p (compile_iter_elem_copy ce src dst n loc slots dt st)
Proof
  rpt conj_tac >> match_mp_tac peak_stmt_stage_no_restore >>
  simp[peak_stmt_stage_control_ops, peak_stmt_stage_iter_copy] >>
  simp[compile_iter_elem_copy_def, compile_slot_to_memory_def,
       compile_word_copy_loop_def, compile_word_copy_loop_op_def] >>
  peak_stage_tac []
QED

Theorem peak_stmt_array_copy_with_runs[local]:
  peak_stmt_stage_with_runs w t p
    (case FLOOKUP env.ce_vars id of
       SOME (MemLoc off _) =>
         (case staged of
            NONE => compile_iter_elem_copy ce elem_ptr (Lit (n2w off)) esz loc slots dt st
          | SOME tmp =>
              comp_ignore_bind (compile_iter_elem_copy ce elem_ptr tmp esz loc slots st st)
                (compile_store_memory ce tmp (Lit (n2w off)) dt st))
     | SOME (PtrVar ptr_op _) =>
         (case staged of
            NONE => compile_iter_elem_copy ce elem_ptr ptr_op esz loc slots dt st
          | SOME tmp =>
              comp_ignore_bind (compile_iter_elem_copy ce elem_ptr tmp esz loc slots st st)
                (compile_store_memory ce tmp ptr_op dt st))
     | _ => emit_void INVALID [])
Proof
  rpt (BasicProvers.TOP_CASE_TAC >> asm_simp_tac bool_ss []) >>
  FIRST [
    MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] (cj 4 peak_stmt_array_primitives_with_runs)),
    peak_stmt_run_ignore (cj 4 peak_stmt_array_primitives_with_runs) >>
      MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] (cj 3 peak_stmt_array_primitives_with_runs)),
    peak_stmt_run_prefix (cj 2 peak_stmt_stage_emit_with_runs)]
QED

val array_run_prefix = ``compile_for_array_prefix ce id fty arr bound ss``

(* Cut just before the element copy. Its result carries the copy compiler and
   the same tuple as the full prefix. *)
fun array_before_copy action =
  let
    val (head, args) = strip_comb action
  in
    case args of
      [step, next] =>
        if same_const head ``comp_bind`` then
          let val (v, rest) = dest_abs next in
            boolSyntax.list_mk_icomb (``comp_bind``,
              [step, mk_abs (v, array_before_copy rest)])
          end
        else if same_const head ``comp_ignore_bind`` then
          if same_const (fst (strip_comb next)) ``comp_return`` then
            mk_icomb (``comp_return``, pairSyntax.mk_pair (step, rand next))
          else boolSyntax.list_mk_icomb (``comp_ignore_bind``,
            [step, array_before_copy next])
        else raise Fail "Unexpected array prefix action"
    | _ => raise Fail "Missing array element copy"
  end

val array_copy_cut = array_before_copy array_run_prefix

Triviality peak_array_prefix_split:
  ^array_run_prefix =
    comp_bind ^array_copy_cut (\(copy,parts). comp_ignore_bind copy (comp_return parts))
Proof
  simp_tac bool_ss [FUN_EQ_THM, comp_bind_def, comp_ignore_bind_def, comp_return_def, LET_THM] >>
  gen_tac >> rpt (pairarg_tac >> simp[LET_THM, comp_bind_def, comp_ignore_bind_def, comp_return_def])
QED

Triviality peak_array_before_copy_step:
  peak_expr_stage {} {} (compile_expr ce (expr_type arr) arr) ==>
  peak_expr_stage t {} ^array_copy_cut
Proof
  BETA_TAC >> strip_tac >>
  peak_stage_tac [declare_local_def, emit_local_alloca_def]
QED

Triviality peak_ptr_load_label_counter:
  (SND (compile_ptr_load ctor imm loc opnd st)).cs_next_label = st.cs_next_label
Proof
  Cases_on `loc` >> Cases_on `ctor` >> Cases_on `imm` >>
  simp[compile_ptr_load_def, compile_imm_load_word_def, compile_lit_byte_offset_def,
    comp_bind_def, comp_ignore_bind_def, comp_return_def, emit_op_def,
    fresh_id_def, fresh_var_def, emit_def]
QED

Triviality peak_array_label_reservations:
  ^array_copy_cut a = ((copy,env,exit,incr,cond,counter),before_copy) ==>
  env.ce_func_defaults = ce.ce_func_defaults /\ env.ce_ctor_exit_label = ce.ce_ctor_exit_label /\
  env.ce_struct_fields = ce.ce_struct_fields /\
  incr <> exit /\
  EVERY (\l. l NOTIN compiler_labels_future before_copy.cs_next_label) [incr;exit;cond]
Proof
  simp_tac bool_ss [comp_bind_def, comp_ignore_bind_def, comp_return_def, LET_THM,
    fresh_label_def, new_block_def, emit_inst_def, emit_op_def, emit_def, fresh_var_def,
    fresh_id_def] >>
  rpt (pairarg_tac >> fs[]) >> strip_tac >>
  rename1 `declare_local ce id fty sr = (env0,sd)` >>
  mp_tac (Q.SPEC `sr` (Q.INST [`ty` |-> `fty`] (cj 1 peak_stmt_declaration_fields))) >>
  asm_simp_tac bool_ss [pairTheory.FST] >> strip_tac >>
  gvs[] >>
  conj_tac >- (strip_tac >> drule emitHelperPropsTheory.fresh_label_output_inj >> simp[]) >>
  qpat_x_assum `(if _ then _ else comp_return ()) check_start = ((),checked)`
    (mp_tac o AP_TERM ``\r:unit # compile_state. (SND r).cs_next_label``) >>
  qpat_x_assum `(if _ /\ _ /\ stmts_contain_writeable_call _ _ then _ else _) reload_start = (done_op,reloaded)`
    (mp_tac o AP_TERM ``\r:operand # compile_state. (SND r).cs_next_label``) >>
  qpat_x_assum `(if _ > 0 then _ else _) offset_start = (total_offset,offset_end)`
    (mp_tac o AP_TERM ``\r:operand # compile_state. (SND r).cs_next_label``) >>
  BETA_TAC >> simp_tac bool_ss [pairTheory.SND] >>
  rpt (IF_CASES_TAC >> asm_simp_tac (srw_ss())
    [comp_bind_def, comp_ignore_bind_def, comp_return_def, emit_op_def, emit_void_def,
     fresh_id_def, fresh_var_def, emit_def]) >>
  simp[LET_THM] >>
  rpt (qmatch_goalsub_abbrev_tac `compile_ptr_load ctor imm loc src load_start` >>
       Cases_on `compile_ptr_load ctor imm loc src load_start` >>
       mp_tac (Q.INST [`st` |-> `load_start`, `opnd` |-> `src`] peak_ptr_load_label_counter) >>
       asm_simp_tac (srw_ss()) [Abbr `load_start`, LET_THM]) >>
  simp[emitHelperPropsTheory.fresh_label_output_in_future] >> decide_tac
QED

Triviality peak_array_prefix_scope_fields:
  peak_expr_stage {} {} (compile_expr ce (expr_type arr) arr) /\ compile_state_ok a /\
  ^array_run_prefix a = ((env,exit,incr,cond,counter),mid) ==>
  env.ce_func_defaults = ce.ce_func_defaults /\ env.ce_ctor_exit_label = ce.ce_ctor_exit_label /\
  env.ce_struct_fields = ce.ce_struct_fields /\
  incr <> exit /\
  EVERY (\l. l NOTIN compiler_labels_future mid.cs_next_label) [incr;exit;cond]
Proof
  strip_tac >>
  Cases_on `^array_copy_cut a` >> rename1 `^array_copy_cut a = (pair,before_copy)` >>
  PairCases_on `pair` >>
  rename1 `^array_copy_cut a = ((elem_copy,_,_,_,_,_),before_copy)` >>
  qpat_x_assum `^array_run_prefix a = _` mp_tac >>
  simp_tac bool_ss [peak_array_prefix_split] >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [comp_bind_def])) >>
  asm_simp_tac bool_ss [LET_THM, pairTheory.UNCURRY] >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [comp_ignore_bind_def, comp_bind_def])) >>
  simp_tac bool_ss [pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND,
    LET_THM, comp_return_def] >>
  strip_tac >>
  Cases_on `elem_copy before_copy` >>
  qpat_x_assum `comp_bind elem_copy _ before_copy = _` mp_tac >>
  asm_simp_tac (srw_ss()) [comp_ignore_bind_def, comp_bind_def, comp_return_def, LET_THM] >>
  strip_tac >> gvs[] >>
  drule peak_array_label_reservations >> strip_tac >>
  `peak_expr_stage {} {} ^array_copy_cut` by metis_tac[peak_array_before_copy_step] >>
  `compile_state_ok before_copy` by
    (qpat_assum `peak_expr_stage {} {} ^array_copy_cut`
       (mp_tac o Q.SPEC `a` o REWRITE_RULE [peak_expr_stage_def]) >>
     asm_simp_tac (srw_ss()) [peak_expr_step_def, peak_target_emit_step_def]) >>
  `peak_expr_stage {} {} elem_copy` by
    (qpat_assum `^array_copy_cut a = _` mp_tac >>
     simp_tac bool_ss [comp_bind_def, comp_ignore_bind_def, comp_return_def, LET_THM] >>
     rpt (pairarg_tac >> fs[]) >> strip_tac >> gvs[] >>
     peak_stage_tac [compile_iter_elem_copy_def, compile_slot_to_memory_def,
       compile_word_copy_loop_def, compile_word_copy_loop_op_def]) >>
  `before_copy.cs_next_label <= mid.cs_next_label` by
    (qpat_assum `peak_expr_stage {} {} elem_copy`
       (mp_tac o Q.SPEC `before_copy` o REWRITE_RULE [peak_expr_stage_def]) >>
     asm_simp_tac (srw_ss()) [peak_expr_step_def, peak_target_emit_step_def]) >>
  drule emitHelperPropsTheory.compiler_labels_future_antimono >>
  fs[pred_setTheory.SUBSET_DEF] >> metis_tac[]
QED

Triviality peak_array_prefix_return_fields:
  ^array_run_prefix a = ((env,exit,incr,cond,counter),mid) ==>
  env.ce_func_return_type = ce.ce_func_return_type /\
  env.ce_return_pc = ce.ce_return_pc /\
  env.ce_raw_return = ce.ce_raw_return
Proof
  simp_tac bool_ss [comp_bind_def, comp_ignore_bind_def, comp_return_def, LET_THM] >>
  rpt (pairarg_tac >> fs[]) >> strip_tac >>
  rename1 `declare_local ce id fty sr = (env0,sd)` >>
  mp_tac (Q.SPEC `sr` (Q.INST [`ty` |-> `fty`] (cj 1 peak_stmt_declaration_fields))) >>
  asm_simp_tac bool_ss [pairTheory.FST] >> strip_tac >> gvs[]
QED

Triviality peak_array_prefix_with_scoped_runs:
  peak_stmt_stage w {} {} (compile_expr ce (expr_type arr) arr) /\
  peak_expr_stage {} {} (compile_expr ce (expr_type arr) arr) /\
  compile_state_ok a /\
  compile_for_array_prefix ce id fty arr bound ss a = (parts,b) ==>
  peak_target_emit_step t a b /\
  EVERY (\i. i.inst_opcode <> SETFMP) (added_insts a b)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  `peak_stmt_stage w t {} (compile_for_array_prefix ce id fty arr bound ss)` by
    (BETA_TAC >> peak_stmt_loop_tac []) >>
  `peak_expr_stage t {} (compile_for_array_prefix ce id fty arr bound ss)` by
    (BETA_TAC >> peak_stage_tac [declare_local_def, emit_local_alloca_def,
      compile_iter_elem_copy_def, compile_slot_to_memory_def,
      compile_word_copy_loop_def, compile_word_copy_loop_op_def]) >>
  `peak_target_region_step w t {} a b /\ EVERY (\i. i.inst_opcode <> SETFMP) (added_insts a b)` by
    (qpat_x_assum `peak_stmt_stage w t {} _`
       (mp_tac o Q.SPEC `a` o REWRITE_RULE [peak_stmt_stage_def]) >>
     qpat_x_assum `peak_expr_stage t {} _`
       (mp_tac o Q.SPEC `a` o REWRITE_RULE [peak_expr_stage_def]) >>
     asm_simp_tac (srw_ss()) [peak_expr_step_def]) >>
  fs[peak_target_region_step_def]
QED

Theorem peak_array_policy_with_scoped_runs:
  peak_stmt_stage w {} {} (compile_expr ce (expr_type arr) arr) /\
  peak_expr_stage {} {} (compile_expr ce (expr_type arr) arr) /\
  ~supported_expr_exists (expr_shape_root_mode F) arr /\
  ~supported_stmts_expr_exists (expr_shape_root_mode F) ss /\
  (!env brk incr mid finish.
    env.ce_func_defaults = ce.ce_func_defaults /\
    env.ce_ctor_exit_label = ce.ce_ctor_exit_label /\
    env.ce_struct_fields = ce.ce_struct_fields /\
    env.ce_func_return_type = ce.ce_func_return_type /\
    env.ce_return_pc = ce.ce_return_pc /\
    env.ce_raw_return = ce.ce_raw_return /\
    compile_state_ok mid /\ shape_state mid /\
    cenv_shape_mode_ok (K T) F mid env /\ loop_ctx_shape_ok (InLoop brk incr) /\
    SND (compile_stmts env (InLoop brk incr) ty ss mid) = finish ==>
    peak_region_with_scoped_extend_runs mods w (peak_stmt_targets env (InLoop brk incr)) {} mid finish) /\
  shape_state a /\ cenv_shape_mode_ok (K T) F a ce /\ loop_ctx_shape_ok lc /\
  compile_stmt ce lc ty (For id fty (Array arr) bound ss) a = (result,c) /\
  peak_target_region_step w (peak_stmt_targets ce lc) {} a c /\ compile_state_ok a ==>
  peak_region_with_scoped_extend_runs mods w (peak_stmt_targets ce lc) {} a c
Proof
  simp_tac bool_ss [] >> strip_tac >>
  mp_tac (Q.INST [`VP` |-> `K T`, `cenv` |-> `ce`, `lctx` |-> `lc`,
    `arr_e` |-> `arr`, `loop_body` |-> `ss`, `st` |-> `a`, `out_st` |-> `c`]
    compile_for_array_shape_scope_cut) >>
  impl_tac >- simp[] >> strip_tac >>
  drule peak_array_prefix_return_fields >> strip_tac >>
  drule_all peak_array_prefix_scope_fields >> strip_tac >>
  drule_all_then strip_assume_tac
    (Q.INST [`t` |-> `peak_stmt_targets ce lc`] peak_array_prefix_with_scoped_runs) >>
  mp_tac (Q.INST [`env` |-> `env`, `exit_lbl` |-> `exit_lbl`,
    `incr_lbl` |-> `incr_lbl`, `cond_lbl` |-> `cond_lbl`, `counter` |-> `counter`,
    `mid` |-> `mid`, `after_body` |-> `after_body`] peak_loop_policy_scope_cut) >>
  asm_simp_tac bool_ss [EVERY_DEF]
QED

Theorem peak_stmt_array_with_runs[local]:
  peak_stmt_stage w {} {} (compile_expr ce (expr_type arr) arr) /\
  (!ce' brk cont. ce'.ce_func_defaults = ce.ce_func_defaults /\
    ce'.ce_ctor_exit_label = ce.ce_ctor_exit_label /\
    ce'.ce_struct_fields = ce.ce_struct_fields /\
    ce'.ce_func_return_type = ce.ce_func_return_type /\
    ce'.ce_return_pc = ce.ce_return_pc /\
    ce'.ce_raw_return = ce.ce_raw_return ==>
    peak_stmt_stage_with_runs w (peak_stmt_targets ce' (InLoop brk cont)) {}
      (compile_stmts ce' (InLoop brk cont) ty stmts)) ==>
  peak_stmt_stage_with_runs w (peak_stmt_targets ce lc) {}
    (compile_stmt ce lc ty (For id fty (Array arr) bound stmts))
Proof
  strip_tac >> drule_then assume_tac peak_stmt_stage_loop_body_with_runs >>
  pure_once_rewrite_tac[compile_stmt_def] >>
  simp_tac bool_ss [LET_THM] >>
  peak_stmt_run_rule peak_stmt_stage_bind_with_runs >> conj_tac
  >- (peak_stmt_run_rule peak_stmt_stage_no_restore >> conj_tac
      >- (irule peak_stmt_stage_lift >> qexists_tac `{}` >> simp[]) >>
      simp[peak_expr_stage_lift, peak_stage_compile_expr]) >>
  gen_tac >> BETA_TAC >>
  NTAC 2 (peak_stmt_run_bind (cj 2 peak_stmt_stage_pure_with_runs)) >>
  peak_stmt_run_rule peak_stmt_stage_bind_with_runs >> conj_tac
  >- (IF_CASES_TAC >> asm_rewrite_tac [] >>
      FIRST [peak_stmt_run_prefix (cj 2 peak_stmt_array_primitives_with_runs),
             peak_stmt_run_prefix (cj 2 peak_stmt_stage_pure_with_runs)]) >>
  gen_tac >> BETA_TAC >>
  peak_stmt_run_rule peak_stmt_stage_decl_bind_with_runs >>
  gen_tac >> strip_tac >> BETA_TAC >>
  peak_stmt_run_ignore (cj 2 peak_stmt_stage_range_primitives) >>
  peak_stmt_run_rule peak_stmt_stage_bind_with_runs >> conj_tac
  >- (IF_CASES_TAC >> asm_rewrite_tac []
      >- (peak_stmt_run_bind (cj 1 peak_stmt_array_primitives_with_runs) >>
          peak_stmt_run_prefix (cj 2 peak_stmt_stage_pure_with_runs)) >>
      peak_stmt_run_prefix (cj 2 peak_stmt_stage_pure_with_runs)) >>
  gen_tac >> BETA_TAC >>
  NTAC 5
    (peak_stmt_run_rule peak_stmt_stage_fresh_with_runs >>
     gen_tac >> disch_then (strip_assume_tac o SIMP_RULE (srw_ss()) []) >> BETA_TAC) >>
  peak_stmt_run_ignore (cj 3 peak_stmt_stage_emit_with_runs) >>
  peak_stmt_run_open >>
  peak_stmt_run_bind (cj 3 peak_stmt_stage_range_primitives) >>
  peak_stmt_run_ignore (cj 3 peak_stmt_stage_emit_with_runs) >>
  peak_stmt_run_rule peak_stmt_stage_ignore_with_runs >> conj_tac
  >- (IF_CASES_TAC >> asm_rewrite_tac []
      >- (NTAC 2 (peak_stmt_run_bind (cj 1 peak_stmt_stage_emit_with_runs)) >>
          peak_stmt_run_prefix (cj 2 peak_stmt_stage_emit_with_runs)) >>
      peak_stmt_run_prefix (cj 2 peak_stmt_stage_pure_with_runs)) >>
  peak_stmt_run_ignore (cj 3 peak_stmt_stage_emit_with_runs) >>
  peak_stmt_run_open >>
  peak_stmt_run_bind (cj 1 peak_stmt_stage_emit_with_runs) >>
  peak_stmt_run_rule peak_stmt_stage_bind_with_runs >> conj_tac
  >- (IF_CASES_TAC >> asm_rewrite_tac []
      >- (peak_stmt_run_bind (cj 2 peak_stmt_array_primitives_with_runs) >>
          NTAC 2 (peak_stmt_run_bind (cj 1 peak_stmt_stage_emit_with_runs)) >>
          peak_stmt_run_prefix (cj 1 peak_stmt_stage_emit_with_runs)) >>
      peak_stmt_run_prefix (cj 2 peak_stmt_stage_pure_with_runs)) >>
  gen_tac >> BETA_TAC >>
  peak_stmt_run_ignore (cj 3 peak_stmt_stage_emit_with_runs) >>
  peak_stmt_run_open >>
  peak_stmt_run_bind (cj 2 peak_stmt_stage_pure_with_runs) >>
  peak_stmt_run_bind (cj 1 peak_stmt_stage_emit_with_runs) >>
  peak_stmt_run_rule peak_stmt_stage_bind_with_runs >> conj_tac
  >- (IF_CASES_TAC >> asm_rewrite_tac [] >>
      FIRST [peak_stmt_run_prefix (cj 1 peak_stmt_stage_emit_with_runs),
             peak_stmt_run_prefix (cj 2 peak_stmt_stage_pure_with_runs)]) >>
  gen_tac >> BETA_TAC >>
  peak_stmt_run_bind (cj 1 peak_stmt_stage_emit_with_runs) >>
  peak_stmt_run_ignore peak_stmt_array_copy_with_runs >>
  peak_stmt_run_rule peak_stmt_stage_ignore_with_runs >> conj_tac
  >- (gen_tac >> strip_tac >>
      qpat_assum `!env brk cont allowed pending st. _ ==>
        peak_region_with_extend_runs w allowed pending st
          (SND (compile_stmts env (InLoop brk cont) ty stmts st))`
        (match_mp_tac o SIMP_RULE bool_ss []) >>
      simp[peak_stmt_targets_def]) >>
  peak_stmt_run_ignore peak_stmt_stage_jmp_with_runs >>
  peak_stmt_run_open >>
  peak_stmt_run_bind (cj 1 peak_stmt_stage_emit_with_runs) >>
  NTAC 2 (peak_stmt_run_ignore (cj 3 peak_stmt_stage_emit_with_runs)) >>
  peak_stmt_run_open >>
  peak_stmt_run_prefix (cj 2 peak_stmt_stage_pure_with_runs)
QED

Theorem peak_stmt_stage_invalid_with_runs[local]:
  peak_stmt_stage_with_runs w t p (emit_void INVALID [])
Proof
  match_mp_tac peak_stmt_stage_no_restore >>
  simp[peak_stmt_stage_emit, peak_expr_stage_emit, peak_extend_window_targets_mk_inst]
QED

Theorem peak_stmt_stage_extend_tail[local]:
  peak_stmt_stage w {} {} (compile_expr ce (expr_type src) src) /\
  (!vv. peak_stmt_stage_with_runs w {} {} (compile_extend_array ce dst loc elem cap sty vv)) ==>
  peak_stmt_stage_with_runs w t {}
    (do vv <- compile_expr ce (expr_type src) src;
        (if overlap then compile_recheck_target ce ancestors else comp_return ());
        compile_extend_array ce dst loc elem cap sty vv
     od)
Proof
  strip_tac >> match_mp_tac peak_stmt_stage_bind_with_runs >> conj_tac
  >- (match_mp_tac peak_stmt_stage_no_restore >> conj_tac
      >- (irule peak_stmt_stage_lift >> qexists_tac `{}` >> simp[]) >>
      simp[peak_expr_stage_lift, peak_stage_compile_expr]) >>
  gen_tac >> simp_tac bool_ss [] >>
  match_mp_tac (SIMP_RULE bool_ss [] peak_stmt_stage_ignore_with_runs) >> conj_tac
  >- (Cases_on `overlap` >> asm_simp_tac bool_ss []
      >- MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] peak_stmt_stage_recheck_with_runs) >>
      simp[comp_return_def, peak_stmt_refl, peak_new_position_def] >> rpt strip_tac >> fs[]) >>
  match_mp_tac (SIMP_RULE bool_ss [] (Q.INST [`t` |-> `{}`]
    peak_stmt_stage_lift_with_runs)) >> simp_tac bool_ss [pred_setTheory.EMPTY_SUBSET] >>
  qpat_assum `!vv a. _ ==> peak_region_with_extend_runs _ _ _ _ _`
    (qspec_then `x` (ACCEPT_TAC o SIMP_RULE bool_ss []))
QED

Theorem peak_stmt_extend_array_region_with_run:
  compile_state_ok a ==>
  peak_region_with_extend_runs window {} {} a
    (SND (compile_extend_array ce dst loc elem cap sty vv a))
Proof
  strip_tac >>
  Cases_on `compile_extend_array ce dst loc elem cap sty vv a` >>
  rename1 `compile_extend_array _ _ _ _ _ _ _ _ = (u,b)` >>
  Cases_on `u` >> simp[] >>
  mp_tac (Q.INST [`st` |-> `a`, `st'` |-> `b`, `cenv` |-> `ce`,
    `src_ty` |-> `sty`, `src_vv` |-> `vv`] peak_compile_extend_array_step_with_run) >> simp[]
QED

Theorem peak_stmt_stage_extend_with_run[local]:
  (!e aty. MEM e (target_indices bt) ==> peak_stmt_stage w {} {} (compile_expr ce aty e)) /\
  peak_stmt_stage w {} {} (compile_expr ce (expr_type src) src) ==>
  peak_stmt_stage_with_runs w (peak_stmt_targets ce lc) {} (compile_stmt ce lc ty (Extend bt src))
Proof
  strip_tac >>
  drule peak_stmt_stage_target_ref >> strip_tac >>
  pure_once_rewrite_tac[compile_stmt_def] >>
  match_mp_tac peak_stmt_stage_bind_with_runs >> conj_tac
  >- (match_mp_tac peak_stmt_stage_no_restore >>
      simp[peak_stage_target_ref, peak_stage_compile_expr]) >>
  qx_gen_tac `target` >> PairCases_on `target` >>
  simp_tac bool_ss [LET_THM, pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND] >>
  rpt (FIRST [
    MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] peak_stmt_stage_invalid_with_runs),
    match_mp_tac (SIMP_RULE bool_ss [] peak_stmt_stage_extend_tail) >>
      simp_tac bool_ss [] >> asm_rewrite_tac [],
    BasicProvers.TOP_CASE_TAC >> asm_simp_tac bool_ss []]) >>
  rpt gen_tac >> disch_tac >>
  match_mp_tac (SIMP_RULE bool_ss [] peak_stmt_extend_array_region_with_run) >>
  fs[]
QED

Theorem peak_stmt_stage_store_ops[local,simp]:
  peak_stmt_stage w t p (compile_imm_store_word imm dst v) /\
  peak_stmt_stage w t p (compile_ptr_store ctor imm loc dst v) /\
  peak_stmt_stage w t p (compile_store_slots ce src dst ty tr)
Proof
  reverse conj_tac
  >- (conj_tac
      >- (Cases_on `loc` >> simp[compile_ptr_store_def, compile_imm_store_word_def] >>
          peak_stmt_stage_tac []) >>
      irule peak_stmt_stage_from_copy >> simp[peak_store_slots_copy_step]) >>
  simp[compile_imm_store_word_def] >> peak_stmt_stage_tac []
QED

Theorem peak_stmt_stage_imm_store_words[local,simp]:
  !n off p. peak_stmt_stage w t p (compile_imm_store_words imm src dst n off)
Proof
  Induct >> simp[compile_imm_store_words_def] >> peak_stmt_stage_tac []
QED

Theorem peak_stmt_stage_assign_ops[local,simp]:
  peak_stmt_stage w t p (compile_store_at_loc imm dst v opt) /\
  peak_stmt_stage w t p (compile_assign_value ce dst loc v prim sloc dty sty sz) /\
  peak_stmt_stage w t p (compile_dynarray_append ce dst v stride n dty sty cap prim loc)
Proof
  conj_tac
  >- (Cases_on `opt` >> TRY (rename1 `SOME l` >> Cases_on `l`) >>
      simp[compile_store_at_loc_def] >> peak_stmt_stage_tac []) >>
  conj_tac
  >- (Cases_on `loc` >> simp[compile_assign_value_def,
        compile_store_immutable_bytestring_def, compile_bytestring_word_count_def,
        compile_word_copy_loop_def, compile_word_copy_loop_op_def] >>
      peak_stmt_stage_tac []) >>
  simp[compile_dynarray_append_def] >> peak_stmt_stage_tac []
QED

Theorem peak_stmt_stage_slot_loop[local]:
  (!c t' p'. peak_stmt_stage w t' p' (slot_body c)) ==>
  peak_stmt_stage w t p
    (do loop <- begin_slot_loop pre n;
        slot_body (FST loop);
        end_slot_loop loop
     od)
Proof
  strip_tac >>
  simp[begin_slot_loop_def, end_slot_loop_def, comp_ignore_bind_def,
       comp_bind_assoc, fragFuelTheory.comp_bind_return] >> peak_stmt_stage_tac []
QED

Theorem peak_stmt_stage_slot_loop_clear[local]:
  (!dst' u p'. peak_stmt_stage w u p' (clear dst')) ==>
  peak_stmt_stage w t p
    (do loop <- begin_slot_loop pre n;
        dst' <- emit_op ADD [dst; Var (FST loop)];
        clear dst';
        end_slot_loop loop
     od)
Proof
  strip_tac >>
  mp_tac (Q.INST [`slot_body` |->
    `\c. comp_bind (emit_op ADD [dst; Var c]) clear`] peak_stmt_stage_slot_loop) >>
  simp[comp_ignore_bind_def, comp_bind_assoc, SF ETA_ss] >>
  disch_then irule >> peak_stmt_ops_tac []
QED

Theorem peak_stmt_stage_slot_loop_elements[local]:
  (!dst' u p'. peak_stmt_stage w u p' (clear dst')) ==>
  peak_stmt_stage w t p
    (do loop <- begin_slot_loop pre n;
        off <- emit_op MUL [Var (FST loop); sz];
        dst' <- emit_op ADD [dst; off];
        clear dst';
        end_slot_loop loop
     od)
Proof
  strip_tac >>
  mp_tac (Q.INST [`slot_body` |->
    `\c. do off <- emit_op MUL [Var c; sz];
            dst' <- emit_op ADD [dst; off]; clear dst' od`] peak_stmt_stage_slot_loop) >>
  simp[comp_ignore_bind_def, comp_bind_assoc, SF ETA_ss] >>
  disch_then irule >> peak_stmt_ops_tac []
QED

Theorem peak_stmt_stage_clear_words[local]:
  !n off p. (opc = SSTORE \/ opc = TSTORE) ==>
    peak_stmt_stage w t p (clear_slot_words opc dst off n)
Proof
  Induct >> rpt strip_tac >> gvs[clear_slot_words_def] >> peak_stmt_ops_tac []
QED

Theorem peak_stmt_stage_empty_slots[local]:
  (!ce dst ty opc. !t p. (opc = SSTORE \/ opc = TSTORE) ==>
    peak_stmt_stage w t p (compile_store_empty_slots ce dst ty opc)) /\
  (!ce dst tys off opc. !t p. (opc = SSTORE \/ opc = TSTORE) ==>
    peak_stmt_stage w t p (compile_clear_slot_members ce dst tys off opc))
Proof
  ho_match_mp_tac compile_store_empty_slots_ind >> rpt conj_tac >> rpt gen_tac >>
  rpt strip_tac >> gvs[] >>
  simp[Once compile_store_empty_slots_def, LET_THM] >>
  rpt (FIRST [ho_match_mp_tac peak_stmt_stage_slot_loop_clear >> BETA_TAC,
              ho_match_mp_tac peak_stmt_stage_slot_loop_elements >> BETA_TAC,
              first_assum (fn th => irule th >> gvs[] >> NO_TAC),
              peak_stmt_stage_step [peak_stmt_stage_clear_words]])
QED

Theorem peak_stmt_stage_unlock[local,simp]:
  peak_stmt_stage w t p (compile_nonreentrant_unlock key tr view) /\
  peak_stmt_stage w t p (compile_return_unlock ce)
Proof
  `!key tr view. peak_stmt_stage w t p (compile_nonreentrant_unlock key tr view)` by
    (simp[compile_nonreentrant_unlock_def] >> peak_stmt_stage_tac []) >>
  simp[compile_return_unlock_def] >> peak_stmt_stage_tac []
QED

Theorem peak_stmt_stage_return_elems[local,simp]:
  !tys off p. peak_stmt_stage w t p (compile_load_tuple_elements ce src tys off)
Proof
  Induct >> simp[compile_load_tuple_elements_def] >> peak_stmt_stage_tac []
QED

Theorem peak_stmt_stage_return_ops[local,simp]:
  peak_stmt_stage w t p (compile_internal_return_from_env ce ty sty v pc) /\
  peak_stmt_stage w t p (compile_external_return rv prim raw einfo sz nr key tr view)
Proof
  simp[compile_internal_return_from_env_def, compile_internal_return_def,
       compile_external_return_def] >> peak_stmt_stage_tac []
QED

Theorem peak_stmt_stage_ext_args[local]:
  !es tys t p.
    (!e. MEM e es ==> peak_stmt_stage w {} {} (cfn ce (expr_type e) e)) ==>
    peak_stmt_stage w t p (compile_ext_call_args cfn ce kws tys es)
Proof
  Induct >- (Cases_on `tys` >> simp[compile_ext_call_args_def]) >>
  gen_tac >> Cases_on `tys` >> simp[compile_ext_call_args_def] >> peak_stmt_ops_tac []
QED

Theorem peak_stmt_stage_byte_chunks[local,simp]:
  !dst bs off p. peak_stmt_stage w t p (compile_store_byte_chunks dst bs off)
Proof
  recInduct compile_store_byte_chunks_ind >> rpt strip_tac >>
  simp[Once compile_store_byte_chunks_def] >> peak_stmt_stage_tac [] >>
  fs[] >> metis_tac[]
QED

Theorem peak_stmt_stage_bytes_literal[local,simp]:
  peak_stmt_stage w t p (compile_bytelike_literal bs n)
Proof
  simp[compile_bytelike_literal_def] >> peak_stmt_stage_tac []
QED

Theorem peak_stmt_stage_reason_message[local]:
  peak_stmt_stage w {} {} (compile_expr ce (expr_type e) e) ==>
  peak_stmt_stage w t p (compile_reason_message ce e)
Proof
  Cases_on `e` >>
  TRY (rename1 `Literal ty lit` >> Cases_on `ty` >>
       TRY (rename1 `BaseT b` >> Cases_on `b` >> Cases_on `lit`)) >>
  simp[compile_reason_message_def] >> peak_stmt_stage_tac []
QED

Theorem peak_stmt_stage_revert_reason[local,simp]:
  peak_stmt_stage w t p (compile_revert_with_reason ce msg ty n)
Proof
  simp[compile_revert_with_reason_def] >> peak_stmt_stage_tac []
QED

Theorem peak_stmt_stage_custom_error[local]:
  (!e. MEM e (custom_error_exprs err) ==>
    peak_stmt_stage w {} {} (compile_expr ce (expr_type e) e)) ==>
  peak_stmt_stage w t p (compile_revert_with_custom_error ce err)
Proof
  Cases_on `err` >> simp[compile_revert_with_custom_error_def] >>
  peak_stmt_stage_tac [] >> irule peak_stmt_stage_ext_args >> simp[]
QED

Theorem peak_stmt_stage_tuple_load[local,simp]:
  !tys off p. peak_stmt_stage w t p (compile_tuple_load_all ce src tys off)
Proof
  Induct >> simp[compile_tuple_load_all_def, compile_load_memory_def] >>
  peak_stmt_stage_tac []
QED

Theorem peak_stmt_stage_tuple_store[local]:
  !tys targets vals t p.
    (!bt u p'. MEM (BaseTarget bt) targets ==>
      peak_stmt_stage w u p' (compile_get_target_ptr compile_expr ce bt)) ==>
    peak_stmt_stage w t p (compile_tuple_store_all ce tys targets vals)
Proof
  Induct >> Cases_on `targets` >> Cases_on `vals` >> simp[compile_tuple_store_all_def] >>
  rename1 `target::targets` >> Cases_on `target` >>
  simp[compile_tuple_store_all_def] >> peak_stmt_ops_tac []
QED

Theorem peak_stmt_stage_tuple_unpack[local]:
  (!bt u p'. MEM (BaseTarget bt) targets ==>
    peak_stmt_stage w u p' (compile_get_target_ptr compile_expr ce bt)) ==>
  peak_stmt_stage w t p (compile_tuple_unpack ce ty stage targets src)
Proof
  strip_tac >> simp[compile_tuple_unpack_def] >>
  peak_stmt_stage_tac [peak_stmt_stage_tuple_store]
QED

Theorem peak_stmt_stage_log_topics[local,simp]:
  !topics p. peak_stmt_stage w t p (compile_log_saved_topics ce topics)
Proof
  Induct >> simp[compile_log_saved_topics_def] >> gen_tac >> PairCases_on `h` >>
  simp[compile_log_saved_topics_def, compile_encode_log_topic_def,
       compile_bytestring_hash_def] >> peak_stmt_stage_tac []
QED

(* Consume exactly the expression calls admitted by the selected traversals.
   The same callback can be instantiated with either window policy. *)
Definition peak_stmt_expr_policy_def[local]:
  peak_stmt_expr_policy w ce r1 r2 <=>
    !ety e. ~supported_expr_exists r1 e /\ ~supported_expr_exists r2 e ==>
      peak_stmt_stage w {} {} (compile_expr ce ety e)
End

Theorem peak_stmt_policy_expr_ops[local]:
  (peak_stmt_expr_policy w ce r1 r2 /\
   ~supported_expr_exists r1 e /\ ~supported_expr_exists r2 e ==>
   peak_stmt_stage w t p (compile_expr ce ety e) /\
   peak_stmt_stage w t p (lower_value compile_expr ce ety e) /\
   peak_stmt_stage w t p (compile_reason_message ce e))
Proof
  simp[peak_stmt_expr_policy_def] >> strip_tac >> rpt conj_tac
  >- (irule peak_stmt_stage_lift >> qexists_tac `{}` >> simp[]) >>
  metis_tac[peak_stmt_stage_lower_generic, peak_stmt_stage_reason_message]
QED

Theorem peak_stmt_policy_target_ops[local]:
  peak_stmt_expr_policy w ce r1 r2 /\
  ~supported_target_exists r1 bt /\ ~supported_target_exists r2 bt ==>
  ((!e ety. MEM e (target_indices bt) ==> peak_stmt_stage w {} {} (compile_expr ce ety e)) /\
   peak_stmt_stage w t p (compile_get_target_ptr compile_expr ce bt) /\
   peak_stmt_stage w t p (compile_target_reference compile_expr ce bt))
Proof
  simp[peak_stmt_expr_policy_def, supported_target_exists_indices, EXISTS_MEM] >>
  strip_tac >> rpt conj_tac
  >- metis_tac[]
  >- (irule peak_stmt_stage_get_target >> metis_tac[]) >>
  irule peak_stmt_stage_target_ref >> metis_tac[]
QED

Theorem peak_stmt_policy_custom[local]:
  peak_stmt_expr_policy w ce r1 r2 /\
  ~EXISTS (supported_expr_exists r1) (custom_error_exprs err) /\
  ~EXISTS (supported_expr_exists r2) (custom_error_exprs err) ==>
  peak_stmt_stage w t p (compile_revert_with_custom_error ce err)
Proof
  rw[peak_stmt_expr_policy_def, EXISTS_MEM, EVERY_MEM] >>
  irule peak_stmt_stage_custom_error >> metis_tac[]
QED

Theorem peak_stmt_policy_log_args[local]:
  peak_stmt_expr_policy w ce r1 r2 /\
  ~supported_exprs_exists r1 es /\ ~supported_exprs_exists r2 es ==>
  peak_stmt_stage w t p (compile_ext_call_args compile_expr ce [] tys es)
Proof
  rw[peak_stmt_expr_policy_def, supported_exprs_exists_every, EXISTS_MEM] >>
  irule peak_stmt_stage_ext_args >> metis_tac[]
QED

Theorem peak_stmt_policy_tuple[local]:
  peak_stmt_expr_policy w ce r1 r2 /\
  ~supported_assignments_exists r1 targets /\ ~supported_assignments_exists r2 targets ==>
  peak_stmt_stage w t p (compile_tuple_unpack ce sty flag targets src)
Proof
  strip_tac >> irule peak_stmt_stage_tuple_unpack >> rpt strip_tac >>
  metis_tac[peak_stmt_policy_target_ops, dalloca_windows_supported_tuple_member]
QED

Theorem peak_stmt_policy_operations[local]:
  peak_stmt_expr_policy w ce r1 r2 ==>
  ((!e ety t p. ~supported_expr_exists r1 e /\ ~supported_expr_exists r2 e ==>
    peak_stmt_stage w t p (compile_expr ce ety e) /\
    peak_stmt_stage w t p (lower_value compile_expr ce ety e) /\
    peak_stmt_stage w t p (compile_reason_message ce e)) /\
   (!bt t p. ~supported_target_exists r1 bt /\ ~supported_target_exists r2 bt ==>
    (!e ety. MEM e (target_indices bt) ==> peak_stmt_stage w {} {} (compile_expr ce ety e)) /\
    peak_stmt_stage w t p (compile_get_target_ptr compile_expr ce bt) /\
    peak_stmt_stage w t p (compile_target_reference compile_expr ce bt)) /\
   (!err t p. ~EXISTS (supported_expr_exists r1) (custom_error_exprs err) /\
    ~EXISTS (supported_expr_exists r2) (custom_error_exprs err) ==>
    peak_stmt_stage w t p (compile_revert_with_custom_error ce err)) /\
   (!es tys t p. ~supported_exprs_exists r1 es /\ ~supported_exprs_exists r2 es ==>
    peak_stmt_stage w t p (compile_ext_call_args compile_expr ce [] tys es)) /\
   (!targets sty flag src t p.
    ~supported_assignments_exists r1 targets /\ ~supported_assignments_exists r2 targets ==>
    peak_stmt_stage w t p (compile_tuple_unpack ce sty flag targets src)))
Proof
  strip_tac >> conj_tac >- metis_tac[peak_stmt_policy_expr_ops] >>
  conj_tac >- metis_tac[peak_stmt_policy_target_ops] >>
  conj_tac >- metis_tac[peak_stmt_policy_custom] >>
  conj_tac >- metis_tac[peak_stmt_policy_log_args] >>
  metis_tac[peak_stmt_policy_tuple]
QED

fun peak_stmt_gate_setup sdefs =
  simp (supported_stmt_expr_exists_def :: sdefs) >> strip_tac >>
  drule peak_stmt_policy_operations >> strip_tac;

(* Assert's fresh ok/fail labels are the only targets of the JNZ.
   No property of the condition operand is needed. *)
Theorem peak_stmt_stage_assert[local]:
  peak_stmt_expr_policy w ce r1 r2 /\
  ~supported_stmt_expr_exists r1 (Assert cond msg) /\
  ~supported_stmt_expr_exists r2 (Assert cond msg) ==>
  peak_stmt_stage w (peak_stmt_targets ce lc) {} (compile_stmt ce lc ty (Assert cond msg))
Proof
  Cases_on `msg` >> peak_stmt_gate_setup [supported_assert_exists_def] >>
  simp[Once compile_stmt_def] >> peak_stmt_stage_tac []
QED

Theorem peak_stmt_stage_raise[local]:
  peak_stmt_expr_policy w ce r1 r2 /\
  ~supported_stmt_expr_exists r1 (Raise msg) /\
  ~supported_stmt_expr_exists r2 (Raise msg) ==>
  peak_stmt_stage w (peak_stmt_targets ce lc) {} (compile_stmt ce lc ty (Raise msg))
Proof
  Cases_on `msg` >> peak_stmt_gate_setup [supported_raise_exists_def] >>
  simp[Once compile_stmt_def] >> peak_stmt_stage_tac []
QED

(* Unlike RET and STOP, the constructor-epilogue JMP has a destination
   that must be authorized by the statement target set. *)
Theorem peak_stmt_stage_ctor_jump[local,simp]:
  ce.ce_ctor_exit_label = SOME l ==>
  peak_stmt_stage w (peak_stmt_targets ce lc) p (emit_inst JMP [Label l] [])
Proof
  simp[peak_stmt_stage_emit, peak_extend_window_targets_mk_inst, peak_stmt_targets_def]
QED

Theorem peak_stmt_stage_inf_return[local]:
  ((!chunk k. w chunk k) \/
   (is_bytestring_type bt /\ (!chunk k. inf_return_dalloca_chunk chunk k ==> w chunk k))) ==>
  peak_stmt_stage w t {} (compile_external_inf_return v
    (type_to_abi_enc_info ce.ce_struct_fields ce (TupleT [bt])))
Proof
  strip_tac
  >- (simp[compile_external_inf_return_def, compile_bytestring_rounded_len_def,
           compile_safe_add_def, type_bits_def, is_signed_type_def, comp_bind_assoc,
           fragFuelTheory.comp_bind_return, comp_ignore_bind_def, LET_THM] >>
      peak_stmt_stage_tac [] >>
      irule peak_stmt_stage_lift >> qexists_tac `{}` >>
      simp[peak_stmt_stage_def, peak_target_region_alloc_all_accepted]) >>
  irule peak_stmt_stage_lift >> qexists_tac `{}` >>
  simp[peak_stmt_stage_def] >> rpt strip_tac >>
  Cases_on `compile_external_inf_return v
      (type_to_abi_enc_info ce.ce_struct_fields ce (TupleT [bt])) a` >> simp[] >>
  Cases_on `q` >> irule peak_target_region_external_inf_return >> simp[] >>
  qexistsl_tac [`bt`, `ce`, `v`] >> simp[] >>
  Cases_on `bt` >> fs[oneline is_bytestring_type_def] >>
  Cases_on `b` >> fs[oneline is_bytestring_type_def] >>
  rename1 `?n. bd = Dynamic n` >> Cases_on `bd` >> fs[oneline is_bytestring_type_def]
QED

Theorem peak_stmt_stage_return[local]:
  peak_stmt_expr_policy w ce r1 r2 /\
  ~supported_stmt_expr_exists r1 (Return opt) /\
  ~supported_stmt_expr_exists r2 (Return opt) /\
  ((!chunk k. w chunk k) \/
   ((is_inf_bytestring_type ty /\ ~ce.ce_raw_return /\
     (case ce.ce_return_pc of
        SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
    return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) [Return opt] /\
    (!chunk k. inf_return_dalloca_chunk chunk k ==> w chunk k))) ==>
  peak_stmt_stage w (peak_stmt_targets ce lc) {} (compile_stmt ce lc ty (Return opt))
Proof
  Cases_on `opt`
  >- (strip_tac >>
      `peak_stmt_stage w (peak_stmt_targets ce lc) {}
        (let (nr,key,tr,view) = ce.ce_nonreentrant in
           do (if nr then compile_nonreentrant_unlock key tr view else return ());
              emit_inst STOP [] [] od)` by peak_stmt_stage_tac [] >>
      Cases_on `ce.ce_return_pc` >> TRY (rename1 `SOME l` >> Cases_on `l`) >>
      simp[Once compile_stmt_def] >> peak_stmt_stage_tac []) >>
  peak_stmt_gate_setup [supported_expr_exists_def] >> simp[Once compile_stmt_def] >>
  irule peak_stmt_bind >> reverse conj_tac >- simp[] >> gen_tac >>
  peak_stmt_stage_tac [pairTheory.UNCURRY] >>
  irule peak_stmt_stage_inf_return >> fs[return_stmts_satisfy_def]
QED

Theorem peak_stmt_stage_assign[local]:
  peak_stmt_expr_policy w ce r1 r2 /\
  ~supported_stmt_expr_exists r1 (Assign tgt src) /\
  ~supported_stmt_expr_exists r2 (Assign tgt src) ==>
  peak_stmt_stage w (peak_stmt_targets ce lc) {} (compile_stmt ce lc ty (Assign tgt src))
Proof
  Cases_on `tgt` >> peak_stmt_gate_setup [supported_assignment_exists_def] >>
  simp[Once compile_stmt_def] >> peak_stmt_stage_tac [peak_stmt_stage_empty_slots]
QED

Theorem peak_stmt_stage_augassign[local]:
  peak_stmt_expr_policy w ce r1 r2 /\
  ~supported_stmt_expr_exists r1 (AugAssign ety tgt bop src) /\
  ~supported_stmt_expr_exists r2 (AugAssign ety tgt bop src) ==>
  peak_stmt_stage w (peak_stmt_targets ce lc) {}
    (compile_stmt ce lc ty (AugAssign ety tgt bop src))
Proof
  peak_stmt_gate_setup [] >> simp[Once compile_stmt_def] >>
  irule peak_stmt_bind >> reverse conj_tac >- simp[] >>
  qx_gen_tac `ref_result` >> simp[fragFuelTheory.comp_bind_return] >>
  Cases_on `FST (SND ref_result)` >> simp[]
  >- simp[peak_stmt_stage_emit, peak_extend_window_targets_mk_inst] >>
  rename1 `FST (SND ref_result) = SOME l` >> Cases_on `l` >>
  peak_stmt_stage_tac [fragFuelTheory.comp_bind_return]
QED

Theorem peak_stmt_stage_append[local]:
  peak_stmt_expr_policy w ce r1 r2 /\
  ~supported_stmt_expr_exists r1 (Append tgt src) /\
  ~supported_stmt_expr_exists r2 (Append tgt src) ==>
  peak_stmt_stage w (peak_stmt_targets ce lc) {} (compile_stmt ce lc ty (Append tgt src))
Proof
  peak_stmt_gate_setup [] >> simp[Once compile_stmt_def] >> peak_stmt_stage_tac []
QED

Theorem peak_stmt_stage_log[local]:
  peak_stmt_expr_policy w ce r1 r2 /\
  ~supported_stmt_expr_exists r1 (Log id es) /\
  ~supported_stmt_expr_exists r2 (Log id es) ==>
  peak_stmt_stage w (peak_stmt_targets ce lc) {} (compile_stmt ce lc ty (Log id es))
Proof
  peak_stmt_gate_setup [] >> simp[Once compile_stmt_def] >> peak_stmt_stage_tac []
QED

Theorem peak_stmt_nonrecursive_cases[local]:
  (case s of If _ _ _ => F | For _ _ _ _ _ => F | _ => T) /\
  ~supported_stmt_expr_exists r1 s /\ ~supported_stmt_expr_exists r2 s /\
  (!ety e. ~supported_expr_exists r1 e /\ ~supported_expr_exists r2 e ==>
    !a. compile_state_ok a ==>
      peak_target_region_step window {} {} a (SND (compile_expr ce ety e a))) /\
  ((!chunk k. window chunk k) \/
   ((is_inf_bytestring_type ty /\ ~ce.ce_raw_return /\
     (case ce.ce_return_pc of
        SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
    return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) [s] /\
    (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) ==>
  !a. compile_state_ok a ==>
    peak_target_region_step window (peak_stmt_targets ce lc) {} a
      (SND (compile_stmt ce lc ty s a))
Proof
  pure_rewrite_tac[GSYM peak_stmt_stage_closed, GSYM peak_stmt_expr_policy_def] >>
  Cases_on `s` >> simp[] >> disch_then (map_every assume_tac o CONJUNCTS)
  >~ [`compile_stmt _ _ _ (Assert _ _)`] >-
    (irule peak_stmt_stage_assert >> metis_tac[])
  >~ [`compile_stmt _ _ _ (Raise _)`] >-
    (irule peak_stmt_stage_raise >> metis_tac[])
  >~ [`compile_stmt _ _ _ (Return _)`] >-
    (irule peak_stmt_stage_return >> metis_tac[])
  >~ [`compile_stmt _ _ _ (Assign _ _)`] >-
    (irule peak_stmt_stage_assign >> metis_tac[])
  >~ [`compile_stmt _ _ _ (AugAssign _ _ _ _)`] >-
    (irule peak_stmt_stage_augassign >> metis_tac[])
  >~ [`compile_stmt _ _ _ (Append _ _)`] >-
    (irule peak_stmt_stage_append >> metis_tac[])
  >~ [`compile_stmt _ _ _ (Log _ _)`] >-
    (irule peak_stmt_stage_log >> metis_tac[])
  >~ [`compile_stmt _ _ _ (Extend _ _)`] >-
    (rename1 `Extend b e` >>
     `peak_stmt_stage_with_runs window (peak_stmt_targets ce lc) {}
       (compile_stmt ce lc ty (Extend b e))` suffices_by
       (simp_tac bool_ss [peak_stmt_stage_def] >> metis_tac[]) >>
     match_mp_tac peak_stmt_stage_extend_with_run >>
     fs[supported_stmt_expr_exists_def, peak_stmt_expr_policy_def,
        supported_target_exists_indices, EXISTS_MEM] >> metis_tac[])
  >> drule peak_stmt_policy_operations >> strip_tac >>
  fs[supported_stmt_expr_exists_def] >>
  simp[Once compile_stmt_def] >> peak_stmt_stage_tac [peak_stmt_targets_def] >>
  simp[Once compile_stmt_def] >> peak_stmt_stage_tac []
QED

Theorem peak_stage_stmt_store[local,simp]:
  peak_expr_stage t p (compile_imm_store_word imm dst v) /\
  peak_expr_stage t p (compile_ptr_store ctor imm loc dst v) /\
  peak_expr_stage t p (compile_store_slots ce src dst ty tr)
Proof
  conj_tac
  >- (simp[compile_imm_store_word_def] >> peak_stage_tac []) >>
  conj_tac
  >- (Cases_on `loc` >> simp[compile_ptr_store_def, compile_imm_store_word_def] >>
      peak_stage_tac []) >>
  match_mp_tac (Q.ISPEC `compile_store_slots ce src dst ty tr`
    (Q.GEN `m` peak_stage_copy_closed)) >> simp[peak_store_slots_copy_step]
QED

Theorem peak_stage_stmt_imm_store_words[local,simp]:
  !n off p. peak_expr_stage t p (compile_imm_store_words imm src dst n off)
Proof
  Induct >> simp[compile_imm_store_words_def] >> peak_stage_tac []
QED

Theorem peak_stage_stmt_write[local,simp]:
  peak_expr_stage t p (compile_store_at_loc imm dst v opt) /\
  peak_expr_stage t p (compile_assign_value ce dst loc v prim sloc dty sty sz) /\
  peak_expr_stage t p (compile_dynarray_append ce dst v stride n dty sty cap prim loc)
Proof
  conj_tac
  >- (Cases_on `opt` >> TRY (rename1 `SOME l` >> Cases_on `l`) >>
      simp[compile_store_at_loc_def] >> peak_stage_tac []) >>
  conj_tac
  >- (Cases_on `loc` >> simp[compile_assign_value_def,
        compile_store_immutable_bytestring_def, compile_bytestring_word_count_def,
        compile_word_copy_loop_def, compile_word_copy_loop_op_def] >>
      peak_stage_tac []) >>
  simp[compile_dynarray_append_def] >> peak_stage_tac []
QED

Theorem peak_stage_stmt_unlock[local,simp]:
  peak_expr_stage t p (compile_nonreentrant_unlock key tr view) /\
  peak_expr_stage t p (compile_return_unlock ce)
Proof
  `!key tr view. peak_expr_stage t p (compile_nonreentrant_unlock key tr view)` by
    (simp[compile_nonreentrant_unlock_def] >> peak_stage_tac []) >>
  simp[compile_return_unlock_def] >> peak_stage_tac []
QED

Theorem peak_stage_stmt_return[local,simp]:
  peak_expr_stage t p (compile_internal_return_from_env ce ty sty v pc) /\
  peak_expr_stage t p (compile_external_return rv prim raw einfo sz nr key tr view)
Proof
  reverse conj_tac
  >- (simp[compile_external_return_def] >> peak_stage_tac [peak_stage_abi_encode]) >>
  simp_tac bool_ss [peak_expr_stage_def] >> gen_tac >> strip_tac >>
  simp_tac bool_ss [peak_expr_step_def] >>
  mp_tac (Q.INST [`w` |-> `\_ _. T`] (cj 1 peak_stmt_stage_return_ops)) >>
  simp_tac bool_ss [peak_stmt_stage_def, peak_target_region_step_def] >>
  disch_then (qspec_then `a` mp_tac) >>
  impl_tac >- simp[] >>
  strip_tac >> asm_rewrite_tac [] >>
  rewrite_tac[added_insts_def, GSYM ctorCallFreeRulesTheory.state_inst_suffix_def] >>
  mp_tac (Q.INST [`P` |-> `\opc. opc <> SETFMP`,
    `prefix_len` |-> `LENGTH (state_insts a)`] outcomes_free_internal_return_from_env) >>
  simp[outcomes_free_return_unlock, outcomes_free_compile_internal_return,
       ctorCallFreeValuesTheory.outcomes_free_store_memory,
       cj 2 loweringFunctionOpcodesTheory.outcomes_free_nonreentrant] >>
  disch_then (qspecl_then [`ce`, `ty`, `sty`, `v`, `pc`, `a`] mp_tac) >>
  simp[ctorCallFreeRulesTheory.state_inst_suffix_def]
QED

Theorem peak_stage_stmt_misc[local,simp]:
  peak_expr_stage t p compile_empty_revert /\
  peak_expr_stage t p (compile_revert_with_reason ce msg ty n) /\
  peak_expr_stage t p (compile_abi_encode_values_to_buf ce dst rows) /\
  peak_expr_stage t p (compile_recheck_target ce ancestors)
Proof
  conj_tac
  >- (simp[compile_empty_revert_def] >> peak_stage_tac []) >>
  conj_tac
  >- (simp[compile_revert_with_reason_def] >> peak_stage_tac []) >>
  conj_tac
  >- (simp[compile_abi_encode_values_to_buf_def] >> peak_stage_tac [peak_stage_abi_encode, peak_stage_abi_rows]) >>
  qid_spec_tac `ancestors` >> Induct >> simp[compile_recheck_target_def, peak_expr_stage_refl] >>
  gen_tac >> PairCases_on `h` >> simp[compile_recheck_target_def] >> peak_stage_tac []
QED

Theorem peak_stage_stmt_log_topics[local,simp]:
  !topics p. peak_expr_stage t p (compile_log_saved_topics ce topics)
Proof
  Induct >> simp[compile_log_saved_topics_def, peak_expr_stage_refl] >>
  gen_tac >> PairCases_on `h` >>
  simp[compile_log_saved_topics_def, compile_encode_log_topic_def,
       compile_bytestring_hash_def] >> peak_stage_tac [peak_stage_builtin_hash]
QED

Theorem peak_stage_stmt_reason[local,simp]:
  peak_expr_stage t p (compile_reason_message ce e)
Proof
  Cases_on `e` >>
  TRY (rename1 `Literal ty lit` >> Cases_on `ty` >>
       TRY (rename1 `BaseT b` >> Cases_on `b` >> Cases_on `lit`)) >>
  simp[compile_reason_message_def, compile_bytelike_literal_def] >>
  peak_stage_tac [peak_stage_compile_expr, peak_stage_store_byte_chunks]
QED

Theorem peak_stage_stmt_custom[local,simp]:
  peak_expr_stage t p (compile_revert_with_custom_error ce err)
Proof
  Cases_on `err` >> simp[compile_revert_with_custom_error_def] >>
  peak_stage_tac [peak_stage_ext_args, peak_stage_compile_expr,
    peak_stage_abi_encode, peak_stage_abi_rows]
QED

Theorem peak_stage_stmt_tuple_load[local,simp]:
  !tys off p. peak_expr_stage t p (compile_tuple_load_all ce src tys off)
Proof
  Induct >> simp[compile_tuple_load_all_def, compile_load_memory_def, peak_expr_stage_refl] >>
  peak_stage_tac []
QED

Theorem peak_stage_stmt_get_target[local,simp]:
  peak_expr_stage t p (compile_get_target_ptr compile_expr ce bt)
Proof
  simp[compile_get_target_ptr_def] >>
  peak_stage_tac [peak_stage_compile_expr, peak_stage_target_ref]
QED

Theorem peak_stage_stmt_tuple_store[local,simp]:
  !tys targets vals t p.
    peak_expr_stage t p (compile_tuple_store_all ce tys targets vals)
Proof
  Induct >> Cases_on `targets` >> Cases_on `vals` >>
  simp[compile_tuple_store_all_def, peak_expr_stage_refl] >>
  rename1 `target::targets` >> Cases_on `target` >>
  simp[compile_tuple_store_all_def] >>
  peak_stage_tac [peak_stage_compile_expr, peak_stage_target_ref]
QED

Theorem peak_stage_stmt_tuple_unpack[local,simp]:
  peak_expr_stage t p (compile_tuple_unpack ce ty stage targets src)
Proof
  simp[compile_tuple_unpack_def] >> peak_stage_tac []
QED

Theorem peak_stage_stmt_slot_loop[local]:
  (!c t' p'. peak_expr_stage t' p' (slot_body c)) ==>
  peak_expr_stage t p
    (do loop <- begin_slot_loop pre n;
        slot_body (FST loop);
        end_slot_loop loop
     od)
Proof
  strip_tac >>
  simp[begin_slot_loop_def, end_slot_loop_def, comp_ignore_bind_def,
       comp_bind_assoc, fragFuelTheory.comp_bind_return] >> peak_stage_tac []
QED

Theorem peak_stage_stmt_slot_loop_clear[local]:
  (!dst' u p'. peak_expr_stage u p' (clear dst')) ==>
  peak_expr_stage t p
    (do loop <- begin_slot_loop pre n;
        dst' <- emit_op ADD [dst; Var (FST loop)];
        clear dst';
        end_slot_loop loop
     od)
Proof
  strip_tac >>
  mp_tac (Q.INST [`slot_body` |->
    `\c. comp_bind (emit_op ADD [dst; Var c]) clear`] peak_stage_stmt_slot_loop) >>
  simp[comp_ignore_bind_def, comp_bind_assoc, SF ETA_ss] >>
  disch_then irule >> peak_stage_tac []
QED

Theorem peak_stage_stmt_slot_loop_elements[local]:
  (!dst' u p'. peak_expr_stage u p' (clear dst')) ==>
  peak_expr_stage t p
    (do loop <- begin_slot_loop pre n;
        off <- emit_op MUL [Var (FST loop); sz];
        dst' <- emit_op ADD [dst; off];
        clear dst';
        end_slot_loop loop
     od)
Proof
  strip_tac >>
  mp_tac (Q.INST [`slot_body` |->
    `\c. do off <- emit_op MUL [Var c; sz];
            dst' <- emit_op ADD [dst; off]; clear dst' od`] peak_stage_stmt_slot_loop) >>
  simp[comp_ignore_bind_def, comp_bind_assoc, SF ETA_ss] >>
  disch_then irule >> peak_stage_tac []
QED

Theorem peak_stage_stmt_clear_words[local]:
  !n off p. (opc = SSTORE \/ opc = TSTORE) ==>
    peak_expr_stage t p (clear_slot_words opc dst off n)
Proof
  Induct >> rpt strip_tac >> gvs[clear_slot_words_def] >> peak_stage_tac []
QED

Theorem peak_stage_stmt_empty_slots[local,simp]:
  (!ce dst ty opc. !t p. (opc = SSTORE \/ opc = TSTORE) ==>
    peak_expr_stage t p (compile_store_empty_slots ce dst ty opc)) /\
  (!ce dst tys off opc. !t p. (opc = SSTORE \/ opc = TSTORE) ==>
    peak_expr_stage t p (compile_clear_slot_members ce dst tys off opc))
Proof
  ho_match_mp_tac compile_store_empty_slots_ind >> rpt conj_tac >> rpt gen_tac >>
  rpt strip_tac >> gvs[] >>
  simp[Once compile_store_empty_slots_def, LET_THM] >>
  rpt (FIRST [ho_match_mp_tac peak_stage_stmt_slot_loop_clear >> BETA_TAC,
              ho_match_mp_tac peak_stage_stmt_slot_loop_elements >> BETA_TAC,
              first_assum (fn th => irule th >> gvs[] >> NO_TAC),
              peak_stage_step [peak_stage_stmt_clear_words]])
QED

Theorem peak_stage_stmt_inf_return[local,simp]:
  peak_expr_stage t p (compile_external_inf_return v info)
Proof
  simp[compile_external_inf_return_def, compile_bytestring_rounded_len_def,
       compile_alloc_dynamic_def, compile_safe_add_def, type_bits_def, is_signed_type_def] >>
  peak_stage_tac [peak_stage_abi_encode]
QED

val peak_stage_stmt_leaf_tac =
  simp[Once compile_stmt_def] >>
  peak_stage_tac [peak_stage_compile_expr, peak_stage_lower_value, peak_stage_ext_args,
    peak_stage_target_ref, peak_stmt_targets_def, emit_local_alloca_def];

Theorem peak_stmt_nonrecursive_no_restore[local]:
  (case s of If _ _ _ => F | For _ _ _ _ _ => F | Extend _ _ => F | _ => T) ==>
  peak_expr_stage (peak_stmt_targets ce lc) {} (compile_stmt ce lc ty s)
Proof
  Cases_on `s` >> simp[] >>
  TRY (rename1 `Assert cond reason` >> Cases_on `reason`) >>
  TRY (rename1 `Raise cause` >> Cases_on `cause`) >>
  TRY (rename1 `Return opt` >> Cases_on `opt`) >>
  TRY (rename1 `Assign tgt rhs` >> Cases_on `tgt`)
  >~ [`compile_stmt _ _ _ (AugAssign _ _ _ _)`] >-
    (simp[Once compile_stmt_def] >>
     irule peak_expr_stage_bind >> reverse conj_tac >- simp[] >>
     qx_gen_tac `ref_result` >> simp[fragFuelTheory.comp_bind_return] >>
     Cases_on `FST (SND ref_result)` >> simp[]
     >- simp[peak_expr_stage_emit, peak_extend_window_targets_mk_inst] >>
     rename1 `FST (SND ref_result) = SOME loc` >> Cases_on `loc` >>
     peak_stage_tac [peak_stage_compile_expr, peak_stage_lower_value,
       peak_stage_binop, fragFuelTheory.comp_bind_return])
  >~ [`compile_stmt _ _ _ (Assign (BaseTarget _) _)`] >-
    (simp[Once compile_stmt_def] >>
     peak_stage_tac [peak_stage_compile_expr, peak_stage_target_ref, peak_stage_addr_base])
  >~ [`compile_stmt _ _ _ (Log _ _)`] >- peak_stage_stmt_leaf_tac
  >~ [`compile_stmt _ _ _ (Return _)`] >- peak_stage_stmt_leaf_tac
  >~ [`compile_stmt _ _ _ (Assert _ AssertBare)`] >- peak_stage_stmt_leaf_tac
  >~ [`compile_stmt _ _ _ (Assert _ AssertUnreachable)`] >- peak_stage_stmt_leaf_tac
  >~ [`compile_stmt _ _ _ (Assert _ (AssertReason _))`] >- peak_stage_stmt_leaf_tac
  >~ [`compile_stmt _ _ _ (Assert _ (AssertCustomError _))`] >- peak_stage_stmt_leaf_tac
  >~ [`compile_stmt _ _ _ (Raise RaiseBare)`] >- peak_stage_stmt_leaf_tac
  >~ [`compile_stmt _ _ _ (Raise RaiseUnreachable)`] >- peak_stage_stmt_leaf_tac
  >~ [`compile_stmt _ _ _ (Raise (RaiseReason _))`] >- peak_stage_stmt_leaf_tac
  >~ [`compile_stmt _ _ _ (Raise (RaiseCustomError _))`] >- peak_stage_stmt_leaf_tac
  >~ [`compile_stmt _ _ _ (Return (SOME _))`] >-
    (simp[Once compile_stmt_def] >>
     match_mp_tac peak_expr_stage_bind >> conj_tac
     >- simp[peak_stage_lower_value, peak_stage_compile_expr] >>
     gen_tac >> BETA_TAC >>
     Cases_on `ce.ce_return_pc`
     >- (simp[] >> peak_stage_tac [pairTheory.UNCURRY]) >>
     rename1 `ce.ce_return_pc = SOME ret_pc` >>
     Cases_on `ret_pc` >> simp[] >> peak_stage_tac [pairTheory.UNCURRY])
  >~ [`compile_stmt _ _ _ (Assign _ _)`] >- peak_stage_stmt_leaf_tac
  >~ [`compile_stmt _ _ _ (Append _ _)`] >- peak_stage_stmt_leaf_tac
  >~ [`compile_stmt _ _ _ (AnnAssign _ _ _)`] >- peak_stage_stmt_leaf_tac
  >> peak_stage_stmt_leaf_tac >> peak_stage_stmt_leaf_tac
QED

Theorem peak_stmt_nonrecursive_with_runs[local]:
  (case s of If _ _ _ => F | For _ _ _ _ _ => F | _ => T) /\
  ~supported_stmt_expr_exists r1 s /\ ~supported_stmt_expr_exists r2 s /\
  (!ety e. ~supported_expr_exists r1 e /\ ~supported_expr_exists r2 e ==>
    !a. compile_state_ok a ==>
      peak_target_region_step window {} {} a (SND (compile_expr ce ety e a))) /\
  ((!chunk k. window chunk k) \/
   ((is_inf_bytestring_type ty /\ ~ce.ce_raw_return /\
     (case ce.ce_return_pc of
        SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
    return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) [s] /\
    (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) ==>
  !a. compile_state_ok a ==>
    peak_region_with_extend_runs window (peak_stmt_targets ce lc) {}
      a (SND (compile_stmt ce lc ty s a))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `?bt src. s = Extend bt src`
  >- (gvs[] >>
      mp_tac (Q.INST [`w` |-> `window`] peak_stmt_stage_extend_with_run) >>
      simp_tac bool_ss [pred_setTheory.NOT_IN_EMPTY] >>
      impl_tac
      >- (fs[supported_stmt_expr_exists_def, supported_target_exists_indices,
             EXISTS_MEM, peak_stmt_stage_closed] >> metis_tac[]) >>
      simp[]) >>
  gen_tac >> strip_tac >>
  `peak_target_region_step window (peak_stmt_targets ce lc) {} a
     (SND (compile_stmt ce lc ty s a))` by
    (mp_tac peak_stmt_nonrecursive_cases >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[]) >>
  simp_tac bool_ss [] >> conj_tac >- first_assum ACCEPT_TAC >>
  match_mp_tac (SIMP_RULE bool_ss [] (Q.INST [`window` |-> `window`, `binds` |-> `{}`]
    peak_target_region_step_no_restore_runs)) >> conj_tac >- first_assum ACCEPT_TAC >>
  `peak_expr_stage (peak_stmt_targets ce lc) {} (compile_stmt ce lc ty s)` by
    (match_mp_tac peak_stmt_nonrecursive_no_restore >> Cases_on `s` >> fs[]) >>
  fs[peak_expr_stage_def, peak_expr_step_def] >> metis_tac[]
QED

Theorem peak_return_guard_frame:
  env.ce_struct_fields = ce.ce_struct_fields /\
  env.ce_func_return_type = ce.ce_func_return_type /\
  env.ce_return_pc = ce.ce_return_pc /\
  env.ce_raw_return = ce.ce_raw_return /\
  ((!chunk k. w chunk k) \/
   ((is_inf_bytestring_type ty /\ ~ce.ce_raw_return /\
     (case ce.ce_return_pc of
        SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
    return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) ss /\
    (!chunk k. inf_return_dalloca_chunk chunk k ==> w chunk k))) ==>
  (!chunk k. w chunk k) \/
   ((is_inf_bytestring_type ty /\ ~env.ce_raw_return /\
     (case env.ce_return_pc of
        SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
    return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type env e)) ss /\
    (!chunk k. inf_return_dalloca_chunk chunk k ==> w chunk k))
Proof
  strip_tac >> imp_res_tac return_stmts_satisfy_lowered_type_frame >> asm_rewrite_tac[]
QED

Triviality peak_return_guard_parts:
  (A \/ (X ==> return_stmts_satisfy P (s::ss) /\ win) ==>
   (A \/ (X ==> return_stmts_satisfy P [s] /\ win)) /\
   (A \/ (X ==> return_stmts_satisfy P ss /\ win))) /\
  (A \/ (X ==> return_stmts_satisfy P [If e yes no] /\ win) ==>
   (A \/ (X ==> return_stmts_satisfy P yes /\ win)) /\
   (A \/ (X ==> return_stmts_satisfy P no /\ win))) /\
  (A \/ (X ==> return_stmts_satisfy P [For id fty it bound ss] /\ win) ==>
   A \/ (X ==> return_stmts_satisfy P ss /\ win))
Proof
  Cases_on `A` >> Cases_on `X` >> simp[return_stmts_satisfy_def]
QED

val peak_guarded_body_tac =
  rpt conj_tac >>
  FIRST [first_assum ACCEPT_TAC,
         irule peak_return_guard_frame >> qexists_tac `ce` >> asm_rewrite_tac [] >> NO_TAC,
         asm_rewrite_tac [] >> NO_TAC];

(* Declaration scope may update the variable bindings, but must preserve
   the environment policy used to justify the expression callback. *)
Theorem peak_compile_stmt_policy_mutual_with_runs:
  (!ce ce'. ce'.ce_func_defaults = ce.ce_func_defaults /\
            ce'.ce_ctor_exit_label = ce.ce_ctor_exit_label /\ policy ce ==>
            policy ce') /\
  (!ce ety e. policy ce /\ ~supported_expr_exists r1 e /\
              ~supported_expr_exists r2 e ==>
    !a. compile_state_ok a ==>
      peak_target_region_step window {} {} a (SND (compile_expr ce ety e a))) ==>
  ((!ce lc ty s. policy ce /\ ~supported_stmt_expr_exists r1 s /\
                 ~supported_stmt_expr_exists r2 s /\
    ((!chunk k. window chunk k) \/
     ((is_inf_bytestring_type ty /\ ~ce.ce_raw_return /\
       (case ce.ce_return_pc of
          SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
      return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) [s] /\
      (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) ==>
    !a. compile_state_ok a ==>
      peak_region_with_extend_runs window (peak_stmt_targets ce lc) {} a
        (SND (compile_stmt ce lc ty s a))) /\
   (!ce lc ty ss. policy ce /\ ~supported_stmts_expr_exists r1 ss /\
                  ~supported_stmts_expr_exists r2 ss /\
    ((!chunk k. window chunk k) \/
     ((is_inf_bytestring_type ty /\ ~ce.ce_raw_return /\
       (case ce.ce_return_pc of
          SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
      return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) ss /\
      (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) ==>
    !a. compile_state_ok a ==>
      peak_region_with_extend_runs window (peak_stmt_targets ce lc) {} a
        (SND (compile_stmts ce lc ty ss a))))
Proof
  strip_tac >> ho_match_mp_tac compile_stmt_ind >> rpt conj_tac >> rpt gen_tac
  >~ [`compile_stmt _ _ _ (If _ _ _)`] >- suspend "if"
  >~ [`compile_stmt _ _ _ (For _ _ (Range _ _) _ _)`] >- suspend "range"
  >~ [`compile_stmt _ _ _ (For _ _ (Array _) _ _)`] >- suspend "array"
  >~ [`compile_stmts _ _ _ []`] >-
    (strip_tac >> simp_tac bool_ss [] >> MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [pred_setTheory.NOT_IN_EMPTY]
      (Q.INST [`t` |-> `peak_stmt_targets ce lc`, `p` |-> `{}`] peak_stmt_nil_with_runs)))
  >~ [`compile_stmts _ _ _ (_::_)`] >- suspend "cons"
  >> strip_tac >> gen_tac >> strip_tac >> simp_tac bool_ss [] >>
  irule (SIMP_RULE bool_ss [] peak_stmt_nonrecursive_with_runs) >> simp[] >>
  qexistsl_tac [`r1`, `r2`] >> simp[] >> metis_tac[]
QED

Resume peak_compile_stmt_policy_mutual_with_runs[if]:
  NTAC 2 strip_tac >> fs[supported_stmt_expr_exists_def, return_stmts_satisfy_def] >>
  simp_tac bool_ss [] >>
  match_mp_tac (SIMP_RULE bool_ss [pred_setTheory.NOT_IN_EMPTY] peak_stmt_if_with_runs) >>
  simp[peak_stmt_stage_closed] >> rpt strip_tac >> irule peak_stmt_lower_value >> metis_tac[]
QED

Resume peak_compile_stmt_policy_mutual_with_runs[range]:
  NTAC 2 strip_tac >> fs[supported_stmt_expr_exists_def, supported_iterator_exists_def, return_stmts_satisfy_def] >>
  simp_tac bool_ss [] >>
  match_mp_tac (SIMP_RULE bool_ss [pred_setTheory.NOT_IN_EMPTY] peak_stmt_range_with_runs) >>
  simp[peak_stmt_stage_closed] >> rpt conj_tac
  >>~- ([`lower_value compile_expr _ _ _`], metis_tac[peak_stmt_lower_value])
  >> qx_genl_tac [`ce1`, `brk`, `cont`] >> strip_tac >>
  first_x_assum (qspecl_then [`ce1`, `brk`, `cont`] mp_tac) >>
  (impl_tac
   >- (imp_res_tac return_stmts_satisfy_lowered_type_frame >> fs[] >> metis_tac[]) >>
   simp[])
QED

Resume peak_compile_stmt_policy_mutual_with_runs[array]:
  NTAC 2 strip_tac >> fs[supported_stmt_expr_exists_def, supported_iterator_exists_def, return_stmts_satisfy_def] >>
  simp_tac bool_ss [] >>
  match_mp_tac (SIMP_RULE bool_ss [pred_setTheory.NOT_IN_EMPTY] peak_stmt_array_with_runs) >>
  simp[peak_stmt_stage_closed] >> qx_genl_tac [`ce1`, `brk`, `cont`] >> strip_tac >>
  first_x_assum (qspecl_then [`ce1`, `brk`, `cont`] mp_tac) >>
  (impl_tac
   >- (imp_res_tac return_stmts_satisfy_lowered_type_frame >> fs[] >> metis_tac[]) >>
   simp[])
QED

Resume peak_compile_stmt_policy_mutual_with_runs[cons]:
  strip_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  NTAC 2 (qpat_x_assum `~supported_stmts_expr_exists _ (_::_)`
    (strip_assume_tac o SIMP_RULE bool_ss [supported_stmt_expr_exists_def, DE_MORGAN_THM])) >>
  qpat_x_assum `_ \/ (_ ==> return_stmts_satisfy _ (_::_) /\ _)`
    (map_every assume_tac o CONJUNCTS o MATCH_MP (cj 1 peak_return_guard_parts)) >>
  simp_tac bool_ss [] >>
  match_mp_tac (SIMP_RULE bool_ss [pred_setTheory.NOT_IN_EMPTY] peak_stmt_cons_with_runs) >>
  qx_genl_tac [`cs0`, `ce1`] >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `policy ce1` by
    (qpat_x_assum `!ce ce'. _ ==> policy ce'`
       (qspecl_then [`ce`, `ce1`] match_mp_tac) >> simp[]) >>
  NTAC 2 (first_x_assum (qspecl_then [`cs0`, `ce1`] mp_tac)) >>
  NTAC 2 (NTAC 2 (impl_tac >- peak_guarded_body_tac) >>
    disch_then (assume_tac o SIMP_RULE bool_ss [])) >>
  simp_tac bool_ss [] >> conj_tac >> first_assum ACCEPT_TAC
QED

Finalise peak_compile_stmt_policy_mutual_with_runs

Theorem peak_compile_stmt_policy_mutual:
  (!ce ce'. ce'.ce_func_defaults = ce.ce_func_defaults /\
            ce'.ce_ctor_exit_label = ce.ce_ctor_exit_label /\ policy ce ==>
            policy ce') /\
  (!ce ety e. policy ce /\ ~supported_expr_exists r1 e /\
              ~supported_expr_exists r2 e ==>
    !a. compile_state_ok a ==>
      peak_target_region_step window {} {} a (SND (compile_expr ce ety e a))) ==>
  ((!ce lc ty s. policy ce /\ ~supported_stmt_expr_exists r1 s /\
                 ~supported_stmt_expr_exists r2 s /\
    ((!chunk k. window chunk k) \/
     ((is_inf_bytestring_type ty /\ ~ce.ce_raw_return /\
       (case ce.ce_return_pc of
          SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
      return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) [s] /\
      (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) ==>
    !a. compile_state_ok a ==>
      peak_target_region_step window (peak_stmt_targets ce lc) {} a
        (SND (compile_stmt ce lc ty s a))) /\
   (!ce lc ty ss. policy ce /\ ~supported_stmts_expr_exists r1 ss /\
                  ~supported_stmts_expr_exists r2 ss /\
    ((!chunk k. window chunk k) \/
     ((is_inf_bytestring_type ty /\ ~ce.ce_raw_return /\
       (case ce.ce_return_pc of
          SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
      return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) ss /\
      (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) ==>
    !a. compile_state_ok a ==>
      peak_target_region_step window (peak_stmt_targets ce lc) {} a
        (SND (compile_stmts ce lc ty ss a))))
Proof
  strip_tac >> drule_all peak_compile_stmt_policy_mutual_with_runs >>
  simp_tac bool_ss [] >> strip_tac >> conj_tac >> rpt gen_tac >>
  disch_then (fn h => first_x_assum (fn th => assume_tac (MATCH_MP th h))) >>
  gen_tac >> disch_then (fn h => first_x_assum (fn th => strip_assume_tac (MATCH_MP th h))) >>
  first_assum ACCEPT_TAC
QED

(* Discharge the region certificate at the statement boundary, using the
   constructor and loop guards built into the emission contract. *)
Theorem peak_compile_stmt_policy_emits:
  (!ce ce'. ce'.ce_func_defaults = ce.ce_func_defaults /\
            ce'.ce_ctor_exit_label = ce.ce_ctor_exit_label /\ policy ce ==>
            policy ce') /\
  (!ce ety e. policy ce /\ ~supported_expr_exists r1 e /\
              ~supported_expr_exists r2 e ==>
    !a. compile_state_ok a ==>
      peak_target_region_step window {} {} a (SND (compile_expr ce ety e a))) ==>
  ((!ce lc ty s. policy ce /\ ~supported_stmt_expr_exists r1 s /\
                 ~supported_stmt_expr_exists r2 s /\
    ((!chunk k. window chunk k) \/
     ((is_inf_bytestring_type ty /\ ~ce.ce_raw_return /\
       (case ce.ce_return_pc of
          SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
      return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) [s] /\
      (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) ==>
    emits_dalloca_regions window ce lc (compile_stmt ce lc ty s)) /\
   (!ce lc ty ss. policy ce /\ ~supported_stmts_expr_exists r1 ss /\
                  ~supported_stmts_expr_exists r2 ss /\
    ((!chunk k. window chunk k) \/
     ((is_inf_bytestring_type ty /\ ~ce.ce_raw_return /\
       (case ce.ce_return_pc of
          SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
      return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) ss /\
      (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) ==>
    emits_dalloca_regions window ce lc (compile_stmts ce lc ty ss)))
Proof
  disch_then (mp_tac o MATCH_MP peak_compile_stmt_policy_mutual) >> strip_tac >>
  conj_tac >> rpt strip_tac >> irule peak_target_region_step_to_emits >>
  rpt strip_tac >> metis_tac[pairTheory.SND]
QED

Theorem peak_stmt_gated_expr_step[local]:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
    compile_env_blueprint_free ce) /\ compile_env_builtin_arity ce /\
  (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
    ~supported_expr_exists blueprint_create_root e) /\
  ~supported_expr_exists short_builtin_args e /\ compile_state_ok a ==>
  peak_target_region_step window {} {} a (SND (compile_expr ce ty e a))
Proof
  strip_tac >>
  `preserves_dalloca_windows window (compile_expr ce ty e)` by
    (irule dalloca_windows_compile_expr >> simp[]) >>
  Cases_on `compile_expr ce ty e a` >> simp[] >>
  metis_tac[peak_compile_expr_from_windows]
QED

Theorem dalloca_windows_compile_stmt_mutual[local]:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) ==>
  ((!ce lc ty s.
    (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
        compile_env_blueprint_free ce) /\ compile_env_builtin_arity ce /\
    (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
        ~supported_stmt_expr_exists blueprint_create_root s) /\
    ~supported_stmt_expr_exists short_builtin_args s /\
    ((!chunk k. window chunk k) \/
     ((is_inf_bytestring_type ty /\ ~ce.ce_raw_return /\
       (case ce.ce_return_pc of
          SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
      return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) [s] /\
      (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) ==>
    emits_dalloca_regions window ce lc (compile_stmt ce lc ty s)) /\
   (!ce lc ty ss.
    (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
        compile_env_blueprint_free ce) /\ compile_env_builtin_arity ce /\
    (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
        ~supported_stmts_expr_exists blueprint_create_root ss) /\
    ~supported_stmts_expr_exists short_builtin_args ss /\
    ((!chunk k. window chunk k) \/
     ((is_inf_bytestring_type ty /\ ~ce.ce_raw_return /\
       (case ce.ce_return_pc of
          SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
      return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) ss /\
      (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) ==>
    emits_dalloca_regions window ce lc (compile_stmts ce lc ty ss)))
Proof
(* TEMPORARILY CHEATED - open after the source move, restored by its lane
  strip_tac >> ho_match_mp_tac compile_stmt_ind >>
  rpt conj_tac >> rpt gen_tac >> rpt strip_tac >>
  gvs[supported_stmt_expr_exists_def, supported_assignment_exists_def,
      supported_assert_exists_def, supported_raise_exists_def, supported_iterator_exists_def,
      supported_expr_exists_def, supported_exprs_exists_every, EXISTS_MEM] >>
  simp[Once compile_stmt_def]
  (* Run the 27 induction cases in smaller groups, starting at the end
     so the earlier goal positions stay fixed. *)
  >>> SPLIT_LT 23 (ALL_LT, ALLGOALS compile_stmt_windows_tac)
  >>> SPLIT_LT 18 (ALL_LT, SPLIT_LT 5 (ALLGOALS compile_stmt_windows_tac, ALL_LT))
  >>> SPLIT_LT 9 (ALL_LT, SPLIT_LT 9 (ALLGOALS compile_stmt_windows_tac, ALL_LT))
  >>> SPLIT_LT 9 (ALLGOALS compile_stmt_windows_tac, ALL_LT) >>
  FIRST [
    (* Member exclusions for custom errors, logs and tuple assignment. *)
    qpat_assum `MEM _ _` (K ALL_TAC) >>
    metis_tac[dalloca_windows_supported_tuple_member],
    (* Instantiate the list induction hypotheses at the live block. *)
    qpat_assum `~block_is_terminated _` (K ALL_TAC) >> metis_tac[],
    (* Declaration scope preserves the function defaults. *)
    `compile_env_blueprint_free ce` by metis_tac[] >>
    fs[compile_env_blueprint_free_def]]
*)
  strip_tac >>
  qmatch_goalsub_abbrev_tac `~blueprint_ok ==> compile_env_blueprint_free _` >>
  (* When blueprint chunks are covered, the first root adds no filter:
     it repeats the short-argument filter required by the second root. *)
  mp_tac (Q.INST [
    `policy` |-> `\ce. (~blueprint_ok ==> compile_env_blueprint_free ce) /\
                       compile_env_builtin_arity ce`,
    `r1` |-> `if blueprint_ok then short_builtin_args else blueprint_create_root`,
    `r2` |-> `short_builtin_args`] peak_compile_stmt_policy_emits) >>
  (impl_tac
   >- (conj_tac
       >- simp[compile_env_blueprint_free_def, compile_env_builtin_arity_def] >>
       Cases_on `blueprint_ok` >> simp[] >> rpt strip_tac >>
       irule peak_stmt_gated_expr_step >> fs[markerTheory.Abbrev_def] >> metis_tac[])) >>
  Cases_on `blueprint_ok` >> simp[]
QED

Theorem dalloca_windows_compile_stmts:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
        compile_env_blueprint_free ce) /\ compile_env_builtin_arity ce /\
  (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
        ~supported_stmts_expr_exists blueprint_create_root ss) /\
  ~supported_stmts_expr_exists short_builtin_args ss /\
  ((!chunk k. window chunk k) \/
   ((is_inf_bytestring_type ty /\ ~ce.ce_raw_return /\
     (case ce.ce_return_pc of
        SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
    return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) ss /\
    (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) ==>
  emits_dalloca_regions window ce lc (compile_stmts ce lc ty ss)
Proof
(* TEMPORARILY CHEATED - open after the source move, restored by its lane
  metis_tac[dalloca_windows_compile_stmt_mutual]
*)
  metis_tac[dalloca_windows_compile_stmt_mutual]
QED


Triviality peak_extend_invalid_scoped:
  peak_expr_step t {} a b /\ emit_void INVALID [] b = ((),c) /\
  peak_target_region_step w t {} a c ==>
  peak_region_with_scoped_extend_runs mods w t {} a c
Proof
  strip_tac >> `compile_state_ok b` by metis_tac[peak_expr_step_ok] >>
  `peak_expr_step t {} b c` by
    (mp_tac (Q.INST [`opc` |-> `INVALID`, `ops` |-> `[]`, `t` |-> `t`, `p` |-> `{}`]
      peak_expr_stage_emit) >> simp[peak_extend_window_targets_mk_inst] >>
     simp_tac bool_ss [peak_expr_stage_def] >> strip_tac >>
     qpat_assum `!a. _ ==> peak_expr_step _ _ a (SND (emit_void INVALID [] a))`
       (qspec_then `b` (fn th => qpat_assum `emit_void INVALID [] b = ((),c)`
         (fn eq => MATCH_MP_TAC (SIMP_RULE bool_ss [eq, pairTheory.SND, pred_setTheory.NOT_IN_EMPTY] th)))) >>
     first_assum ACCEPT_TAC) >>
  `peak_expr_step t {} a c` by metis_tac[peak_expr_step_seq, pred_setTheory.UNION_EMPTY] >>
  mp_tac (Q.INST [`st` |-> `a`, `st'` |-> `c`, `window` |-> `w`,
    `allowed` |-> `t`, `binds` |-> `{}`] peak_target_region_step_no_restore_scoped_runs) >>
  fs[peak_expr_step_def]
QED

Triviality peak_extend_valid_scoped:
  compile_state_ok a /\ shape_state a /\ cenv_shape_mode_ok (K T) F a ce /\
  ce.ce_struct_fields = compileUnit$make_struct_fields_map_mods mods /\
  compile_stmt ce lc ty (Extend bt e) a = ((),c) /\
  compile_target_reference compile_expr ce bt a =
    (((dst,SOME loc,SOME (ValPT (ArrayT elem (Dynamic cap)))),ancestors),b) /\
  lowered_value_type ce e = ArrayT sty dims /\
  peak_expr_step t {} a b /\ peak_target_region_step w t {} a c ==>
  peak_region_with_scoped_extend_runs mods w t {} a c
Proof
  strip_tac >>
  qpat_assum `compile_stmt ce lc ty (Extend bt e) a = _`
    (mp_tac o MATCH_MP stmtLoweringMonoTheory.compile_extend_cuts) >>
  strip_tac >> gvs[] >>
  rename1 `compile_expr ce (expr_type e) e b = (vv,mid)` >>
  rename1 `compile_extend_array ce dst loc elem cap sty vv es = ((),c)` >>
  `compile_state_ok b` by metis_tac[peak_expr_step_ok] >>
  `peak_expr_step t {} b mid` by
    (`peak_expr_stage t {} (compile_expr ce (expr_type e) e)` by
       (irule peak_expr_stage_lift >> simp[peak_stage_compile_expr]) >>
     qpat_assum `peak_expr_stage t {} _`
       (mp_tac o Q.SPEC `b` o REWRITE_RULE [peak_expr_stage_def]) >> simp[]) >>
  `compile_state_ok mid` by metis_tac[peak_expr_step_ok] >>
  `peak_expr_step t {} mid es` by
    (`peak_expr_stage t {} (if target_argument_overlap ce.ce_modules bt e then
         compile_recheck_target ce ancestors else comp_return ())` by
       (Cases_on `target_argument_overlap ce.ce_modules bt e` >> simp[]) >>
     qpat_assum `peak_expr_stage t {} _`
       (mp_tac o Q.SPEC `mid` o REWRITE_RULE [peak_expr_stage_def]) >> simp[]) >>
  `peak_expr_step t {} a es` by metis_tac[peak_expr_step_seq, pred_setTheory.UNION_EMPTY] >>
  `compile_state_ok es` by metis_tac[peak_expr_step_ok] >>
  `shape_mode_extends (K T) F F compiler_label a es /\ shape_state es /\
    cenv_shape_mode_ok (K T) F es ce /\ plain_operand (K T) es dst /\
    value_shape_ok (K T) es vv` by
    (mp_tac (Q.INST [`first` |-> `a`, `after_target` |-> `b`, `after_source` |-> `mid`,
       `src_vv` |-> `vv`, `last` |-> `c`, `internal` |-> `F`] compile_extend_prefix_shape_mode) >>
     simp[]) >>
  `es.cs_next_var <= c.cs_next_var` by fs[exprLoweringPropsTheory.ci_mono_def] >>
  `peak_region_with_scoped_extend_runs mods w {} {} es c` by
    (mp_tac (Q.INST [`a` |-> `es`, `b` |-> `c`, `ce` |-> `ce`, `vv` |-> `vv`,
       `w` |-> `w`] peak_compile_extend_array_region_scoped) >> simp[]) >>
  `a.cs_next_var <= es.cs_next_var` by fs[shape_mode_extends_def] >>
  mp_tac (Q.INST [`t` |-> `t`, `p` |-> `{}`, `a` |-> `a`, `b` |-> `es`,
    `c` |-> `c`, `more` |-> `{}`, `binds` |-> `{}`, `w` |-> `w`]
    peak_target_scoped_runs_after_plain_prefix) >> fs[peak_expr_step_def]
QED


Theorem peak_stmt_extend_scoped_from_regions:
  compile_state_ok a /\ shape_state a /\ cenv_shape_mode_ok (K T) F a ce /\
  loop_ctx_shape_ok lc /\ ce.ce_struct_fields = compileUnit$make_struct_fields_map_mods mods /\
  peak_target_region_step w (peak_stmt_targets ce lc) {} a
    (SND (compile_stmt ce lc ty (Extend bt e) a)) ==>
  peak_region_with_scoped_extend_runs mods w (peak_stmt_targets ce lc) {} a
    (SND (compile_stmt ce lc ty (Extend bt e) a))
Proof
  strip_tac >> Cases_on `compile_stmt ce lc ty (Extend bt e) a` >>
  rename1 `compile_stmt ce lc ty (Extend bt e) a = (u,c)` >> Cases_on `u` >>
  qabbrev_tac `t = peak_stmt_targets ce lc` >>
  Cases_on `compile_target_reference compile_expr ce bt a` >>
  rename1 `compile_target_reference compile_expr ce bt a = (ref,b)` >>
  PairCases_on `ref` >>
  `peak_expr_step t {} a b` by
    (`peak_expr_stage t {} (compile_target_reference compile_expr ce bt)` by
       (irule peak_stage_target_ref >> simp[peak_stage_compile_expr]) >>
     qpat_assum `peak_expr_stage t {} _`
       (mp_tac o Q.SPEC `a` o REWRITE_RULE [peak_expr_stage_def]) >> simp[]) >>
  qpat_assum `compile_stmt ce lc ty (Extend bt e) a = _` mp_tac >>
  simp_tac bool_ss [Once compile_stmt_def, comp_bind_def, comp_ignore_bind_def,
    comp_return_def, LET_THM, pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND] >>
  asm_simp_tac bool_ss [] >>
  rpt (BasicProvers.TOP_CASE_TAC >> asm_simp_tac bool_ss []) >> strip_tac >>
  FIRST [qpat_assum `emit_void INVALID [] b = ((),c)` (K ALL_TAC) >>
    mp_tac (Q.INST [`a` |-> `a`, `b` |-> `b`, `c` |-> `c`, `w` |-> `w`, `t` |-> `t`]
      peak_extend_invalid_scoped) >> asm_simp_tac bool_ss [],
    gvs[pairTheory.PAIR_EQ] >>
    rename1 `compile_target_reference compile_expr ce bt a =
      (((dst,SOME loc,SOME (ValPT (ArrayT elem (Dynamic cap)))),ancestors),b)` >>
    rename1 `lowered_value_type ce e = ArrayT sty dims` >>
    mp_tac (Q.INST [`a` |-> `a`, `b` |-> `b`, `c` |-> `c`, `ce` |-> `ce`,
      `lc` |-> `lc`, `ty` |-> `ty`, `bt` |-> `bt`, `e` |-> `e`, `t` |-> `t`,
      `w` |-> `w`, `mods` |-> `mods`, `dst` |-> `dst`, `loc` |-> `loc`,
      `elem` |-> `elem`, `cap` |-> `cap`, `sty` |-> `sty`, `dims` |-> `dims`,
      `ancestors` |-> `ancestors`] peak_extend_valid_scoped) >> simp_tac bool_ss [] >>
    asm_simp_tac bool_ss []]
QED

Triviality peak_stmt_cons_scoped:
  (!env st. env.ce_func_defaults = ce.ce_func_defaults /\
    env.ce_struct_fields = compileUnit$make_struct_fields_map_mods mods /\
    env.ce_func_return_type = ce.ce_func_return_type /\
    env.ce_return_pc = ce.ce_return_pc /\
    env.ce_raw_return = ce.ce_raw_return /\
    compile_state_ok st /\ shape_state st /\ cenv_shape_mode_ok (K T) F st env ==>
    peak_region_with_scoped_extend_runs mods w (peak_stmt_targets env lc) {} st
      (SND (compile_stmt env lc ty s st)) /\
    peak_region_with_scoped_extend_runs mods w (peak_stmt_targets env lc) {} st
      (SND (compile_stmts env lc ty ss st))) /\
  ce.ce_struct_fields = compileUnit$make_struct_fields_map_mods mods /\
  ~supported_stmt_expr_exists (expr_shape_root_mode F) s /\
  ~supported_stmts_expr_exists (expr_shape_root_mode F) ss /\
  compile_state_ok a /\ shape_state a /\ cenv_shape_mode_ok (K T) F a ce /\
  loop_ctx_shape_ok lc /\ compile_stmts ce lc ty (s::ss) a = ((),c) /\
  peak_target_region_step w (peak_stmt_targets ce lc) {} a c ==>
  peak_region_with_scoped_extend_runs mods w (peak_stmt_targets ce lc) {} a c
Proof
  strip_tac >> qpat_x_assum `compile_stmts ce lc ty (s::ss) a = _` mp_tac >>
  simp_tac bool_ss [Once compile_stmt_def, comp_bind_def, comp_get_def,
    comp_ignore_bind_def, comp_return_def] >>
  Cases_on `block_is_terminated a` >> simp[comp_return_def]
  >- (strip_tac >> gvs[] >> simp[peak_new_position_def] >> metis_tac[]) >>
  Cases_on `declare_stmt_local ce s a` >>
  rename1 `declare_stmt_local ce s a = (env,start)` >>
  Cases_on `compile_stmt env lc ty s start` >>
  rename1 `compile_stmt env lc ty s start = (u,mid)` >>
  Cases_on `u` >> simp[comp_bind_def, comp_ignore_bind_def] >> strip_tac >>
  qabbrev_tac `t = peak_stmt_targets ce lc` >>
  `env.ce_func_defaults = ce.ce_func_defaults /\
   env.ce_struct_fields = ce.ce_struct_fields /\
   env.ce_func_return_type = ce.ce_func_return_type /\
   env.ce_return_pc = ce.ce_return_pc /\
   env.ce_raw_return = ce.ce_raw_return /\
   peak_stmt_targets env lc = t` by
    (mp_tac (Q.SPEC `a` (cj 2 peak_stmt_declaration_fields)) >>
     simp[Abbr `t`, peak_stmt_targets_def]) >>
  `shape_mode_extends (K T) F (IS_SOME ce.ce_return_pc) compiler_label a start /\
   shape_state start /\ cenv_shape_mode_ok (K T) F start env` by
    (mp_tac (Q.SPECL [`IS_SOME ce.ce_return_pc`,`ce`,`s`]
       (Q.INST [`VP` |-> `K T`, `static` |-> `F`] declare_stmt_local_shape_mode)) >>
     simp[shape_mode_step_def] >> disch_then (qspecl_then [`a`,`env`,`start`] mp_tac) >> simp[]) >>
  `peak_expr_stage t {} (declare_stmt_local ce s)` by
    (Cases_on `s` >> pure_once_rewrite_tac[declare_stmt_local_def] >>
     simp[declare_local_def] >> peak_stage_tac []) >>
  `peak_target_emit_step t a start /\
   EVERY (\i. i.inst_opcode <> SETFMP) (added_insts a start)` by
    (qpat_x_assum `peak_expr_stage t {} (declare_stmt_local ce s)` mp_tac >>
     simp[peak_expr_stage_def, peak_expr_step_def] >>
     disch_then (qspec_then `a` mp_tac) >> simp[]) >>
  `compile_state_ok start` by fs[peak_target_emit_step_def] >>
  `peak_region_with_scoped_extend_runs mods w t {} start mid` by
    (qpat_x_assum `!env st. _ ==> _` (qspecl_then [`env`,`start`] mp_tac) >> simp[]) >>
  `compile_state_ok mid` by metis_tac[peak_stmt_step_ok] >>
  `shape_mode_extends (K T) F (IS_SOME env.ce_return_pc) compiler_label start mid /\
   shape_state mid` by
    (mp_tac (Q.SPECL [`env`,`lc`,`ty`,`s`]
      (Q.INST [`VP` |-> `K T`, `static` |-> `F`] (cj 1 compile_stmt_shape_mode))) >>
     simp[] >> simp_tac bool_ss [shape_mode_step_def] >>
     disch_then (qspecl_then [`start`,`()`,`mid`] mp_tac) >> simp[]) >>
  `cenv_shape_mode_ok (K T) F mid env` by
    (mp_tac (SIMP_RULE (srw_ss()) [shape_mode_stable_def]
       (Q.SPEC `env` (Q.INST [`VP` |-> `K T`, `static` |-> `F`] cenv_shape_ok_stable_mode))) >>
     metis_tac[]) >>
  `peak_region_with_scoped_extend_runs mods w t {} mid c` by
    (qpat_x_assum `!env st. _ ==> _` (qspecl_then [`env`,`mid`] mp_tac) >> simp[]) >>
  `start.cs_next_var <= mid.cs_next_var /\ a.cs_next_var <= start.cs_next_var` by
    fs[shape_mode_extends_def] >>
  `mid.cs_next_var <= c.cs_next_var` by
    (mp_tac (Q.INST [`P` |-> `K T`, `a` |-> `mid`, `b` |-> `c`, `ce` |-> `env`]
       peak_if_body_shape) >> simp[shape_mode_extends_def]) >>
  `!es es'. start.cs_next_var <= es.cs_next_var /\ es'.cs_next_var <= mid.cs_next_var ==>
    EVERY (shape_inst_names (\v. not_fresh_at es v \/ ~not_fresh_at es' v))
      (added_insts mid c)` by
    (rpt strip_tac >>
     qabbrev_tac `scope = \v. not_fresh_at es v \/ ~not_fresh_at es' v` >>
     `cenv_shape_mode_ok scope F start env` by
       (irule cenv_shape_restrict_names >> simp[Abbr `scope`] >>
        rpt strip_tac >> disj1_tac >> irule loweringShapeDefsTheory.not_fresh_at_mono >>
        qexists_tac `start` >> simp[]) >>
     `cenv_shape_mode_ok scope F mid env` by metis_tac[cenv_shape_frame_names] >>
     `shape_fresh_names scope mid` by simp[Abbr `scope`, peak_scope_gap_fresh] >>
     mp_tac (Q.INST [`P` |-> `scope`, `a` |-> `mid`, `b` |-> `c`, `ce` |-> `env`]
       peak_if_body_shape) >> simp[shape_mode_extends_def]) >>
  `peak_region_with_scoped_extend_runs mods w t {} start c` by
    (simp_tac bool_ss [] >> irule (SIMP_RULE bool_ss [] peak_target_region_step_compose_scoped_extend_runs) >>
     qexists_tac `mid` >> RULE_ASSUM_TAC (SIMP_RULE bool_ss []) >> asm_simp_tac bool_ss []) >>
  mp_tac (Q.INST [`t` |-> `t`, `p` |-> `{}`, `b` |-> `start`,
    `binds` |-> `{}`, `more` |-> `t`] peak_target_scoped_runs_after_plain_prefix) >>
  impl_tac >- (RULE_ASSUM_TAC (SIMP_RULE bool_ss []) >> asm_simp_tac bool_ss []) >>
  simp_tac bool_ss []
QED

Triviality peak_stmt_scoped_nonrecursive:
  (case s of If _ _ _ => F | For _ _ _ _ _ => F | Extend _ _ => F | _ => T) /\
  compile_state_ok a /\
  peak_target_region_step w (peak_stmt_targets ce lc) {} a
    (SND (compile_stmt ce lc ty s a)) ==>
  peak_region_with_scoped_extend_runs mods w (peak_stmt_targets ce lc) {} a
    (SND (compile_stmt ce lc ty s a))
Proof
  strip_tac >> drule peak_stmt_nonrecursive_no_restore >>
  simp[peak_expr_stage_def, peak_expr_step_def] >>
  disch_then (qspecl_then [`ty`,`lc`,`ce`,`a`] mp_tac) >> simp[] >> strip_tac >>
  mp_tac (Q.INST [`st` |-> `a`, `st'` |-> `SND (compile_stmt ce lc ty s a)`,
    `window` |-> `w`, `allowed` |-> `peak_stmt_targets ce lc`, `binds` |-> `{}`]
    peak_target_region_step_no_restore_scoped_runs) >> simp[]
QED

fun peak_run_result_tac run = qpat_assum run
  (fn th => SUBST1_TAC (SYM (MATCH_MP (METIS_PROVE [pairTheory.SND] ``x = (r,c) ==> SND x = c``) th)));

Theorem peak_compile_stmt_scoped_from_regions:
  (!e. ~supported_expr_exists (expr_shape_root_mode F) e) /\
  (!s. ~supported_stmt_expr_exists (expr_shape_root_mode F) s) /\
  (!ss. ~supported_stmts_expr_exists (expr_shape_root_mode F) ss) /\
  (!ce ty e a. compile_state_ok a ==>
     peak_target_region_step w {} {} a (SND (compile_expr ce ty e a))) /\
  (!ce lc ty s a. compile_state_ok a /\
     ((!chunk k. w chunk k) \/
      ((is_inf_bytestring_type ty /\ ~ce.ce_raw_return /\
        (case ce.ce_return_pc of
           SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
       return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) [s] /\
       (!chunk k. inf_return_dalloca_chunk chunk k ==> w chunk k))) ==>
     peak_target_region_step w (peak_stmt_targets ce lc) {} a
       (SND (compile_stmt ce lc ty s a))) /\
  (!ce lc ty ss a. compile_state_ok a /\
     ((!chunk k. w chunk k) \/
      ((is_inf_bytestring_type ty /\ ~ce.ce_raw_return /\
        (case ce.ce_return_pc of
           SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
       return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) ss /\
       (!chunk k. inf_return_dalloca_chunk chunk k ==> w chunk k))) ==>
     peak_target_region_step w (peak_stmt_targets ce lc) {} a
       (SND (compile_stmts ce lc ty ss a))) /\
  (!ce lc ty bt e a. compile_state_ok a /\ shape_state a /\
     cenv_shape_mode_ok (K T) F a ce /\ loop_ctx_shape_ok lc /\
     ce.ce_struct_fields = compileUnit$make_struct_fields_map_mods mods ==>
     peak_region_with_scoped_extend_runs mods w (peak_stmt_targets ce lc) {} a
       (SND (compile_stmt ce lc ty (Extend bt e) a))) ==>
  ((!ce lc ty s a. compile_state_ok a /\ shape_state a /\
      cenv_shape_mode_ok (K T) F a ce /\ loop_ctx_shape_ok lc /\
     ce.ce_struct_fields = compileUnit$make_struct_fields_map_mods mods /\
     ((!chunk k. w chunk k) \/
      ((is_inf_bytestring_type ty /\ ~ce.ce_raw_return /\
        (case ce.ce_return_pc of
           SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
       return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) [s] /\
       (!chunk k. inf_return_dalloca_chunk chunk k ==> w chunk k))) ==>
      peak_region_with_scoped_extend_runs mods w (peak_stmt_targets ce lc) {} a
        (SND (compile_stmt ce lc ty s a))) /\
   (!ce lc ty ss a. compile_state_ok a /\ shape_state a /\
      cenv_shape_mode_ok (K T) F a ce /\ loop_ctx_shape_ok lc /\
     ce.ce_struct_fields = compileUnit$make_struct_fields_map_mods mods /\
     ((!chunk k. w chunk k) \/
      ((is_inf_bytestring_type ty /\ ~ce.ce_raw_return /\
        (case ce.ce_return_pc of
           SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
       return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) ss /\
       (!chunk k. inf_return_dalloca_chunk chunk k ==> w chunk k))) ==>
      peak_region_with_scoped_extend_runs mods w (peak_stmt_targets ce lc) {} a
        (SND (compile_stmts ce lc ty ss a))))
Proof
  strip_tac >> ho_match_mp_tac compile_stmt_ind >> rpt conj_tac >> rpt gen_tac
  >~ [`compile_stmt _ _ _ (If _ _ _)`] >- suspend "if"
  >~ [`compile_stmt _ _ _ (For _ _ (Range _ _) _ _)`] >- suspend "range"
  >~ [`compile_stmt _ _ _ (For _ _ (Array _) _ _)`] >- suspend "array"
  >~ [`compile_stmts _ _ _ []`] >- suspend "nil"
  >~ [`compile_stmts _ _ _ (_::_)`] >- suspend "cons"
  >~ [`compile_stmt _ _ _ (Extend bt e)`] >-
    (disch_then (map_every assume_tac o CONJUNCTS) >>
     first_x_assum (qspecl_then [`ce`,`lc`,`ty`,`bt`,`e`,`a`] match_mp_tac) >>
     asm_rewrite_tac [])
  >> disch_then (map_every assume_tac o CONJUNCTS) >>
  (match_mp_tac peak_stmt_scoped_nonrecursive >>
   conj_tac >- simp[] >> conj_tac >- first_assum ACCEPT_TAC >>
   qpat_assum `!ce lc ty s a. _ ==> peak_target_region_step w _ _ a (SND (compile_stmt ce lc ty s a))`
     match_mp_tac >> asm_rewrite_tac [])
QED

Resume peak_compile_stmt_scoped_from_regions[range]:
  strip_tac >> gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >> simp_tac bool_ss [] >>
  rename1 `compile_stmt ce lc ty (For id fty (Range lo hi) bound ss) a` >>
  Cases_on `compile_stmt ce lc ty (For id fty (Range lo hi) bound ss) a` >>
  rename1 `compile_stmt ce lc ty (For id fty (Range lo hi) bound ss) a = (res,c)` >>
  `peak_target_region_step w (peak_stmt_targets ce lc) {} a c` by
    (peak_run_result_tac `compile_stmt ce lc ty _ a = (res,c)` >>
     qpat_assum `!ce lc ty s a. _ ==> peak_target_region_step w _ _ a (SND (compile_stmt ce lc ty s a))`
       match_mp_tac >> asm_rewrite_tac []) >>
  qpat_assum `_ \/ (_ ==> return_stmts_satisfy _ [For _ _ _ _ _] /\ _)`
    (map_every assume_tac o CONJUNCTS o MATCH_MP (cj 3 peak_return_guard_parts)) >>
  `!env brk incr mid finish.
     env.ce_func_defaults = ce.ce_func_defaults /\
     env.ce_ctor_exit_label = ce.ce_ctor_exit_label /\
     env.ce_struct_fields = ce.ce_struct_fields /\
     env.ce_func_return_type = ce.ce_func_return_type /\
     env.ce_return_pc = ce.ce_return_pc /\
     env.ce_raw_return = ce.ce_raw_return /\
     compile_state_ok mid /\ shape_state mid /\
     cenv_shape_mode_ok (K T) F mid env /\ loop_ctx_shape_ok (InLoop brk incr) /\
     SND (compile_stmts env (InLoop brk incr) ty ss mid) = finish ==>
     peak_region_with_scoped_extend_runs mods w (peak_stmt_targets env (InLoop brk incr)) {} mid finish` by
    (rpt gen_tac >> strip_tac >>
     first_x_assum (qspecl_then [`is_signed_type fty`,`env`,`brk`,`incr`] mp_tac) >>
     impl_tac >- REFL_TAC >> disch_then (qspec_then `mid` mp_tac) >>
     impl_tac >- peak_guarded_body_tac >>
     asm_simp_tac bool_ss []) >>
  mp_tac (Q.INST [`w` |-> `w`, `ce` |-> `ce`, `lc` |-> `lc`, `ty` |-> `ty`,
    `id` |-> `id`, `fty` |-> `fty`, `lo` |-> `lo`, `hi` |-> `hi`,
    `bound` |-> `bound`, `ss` |-> `ss`, `a` |-> `a`, `result` |-> `res`, `c` |-> `c`]
    peak_range_policy_with_scoped_runs) >>
  impl_tac >-
    (rpt conj_tac >>
     FIRST [first_assum ACCEPT_TAC,
       simp[peak_stage_lower_value, peak_stage_compile_expr] >> NO_TAC,
       simp[peak_stmt_stage_closed] >> gen_tac >> strip_tac >>
         irule peak_stmt_lower_value >> simp[]]) >>
  simp[]
QED

Resume peak_compile_stmt_scoped_from_regions[array]:
  strip_tac >> gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >> simp_tac bool_ss [] >>
  rename1 `compile_stmt ce lc ty (For id fty (Array arr) bound ss) a` >>
  Cases_on `compile_stmt ce lc ty (For id fty (Array arr) bound ss) a` >>
  rename1 `compile_stmt ce lc ty (For id fty (Array arr) bound ss) a = (res,c)` >>
  `peak_target_region_step w (peak_stmt_targets ce lc) {} a c` by
    (peak_run_result_tac `compile_stmt ce lc ty _ a = (res,c)` >>
     qpat_assum `!ce lc ty s a. _ ==> peak_target_region_step w _ _ a (SND (compile_stmt ce lc ty s a))`
       match_mp_tac >> asm_rewrite_tac []) >>
  qpat_assum `_ \/ (_ ==> return_stmts_satisfy _ [For _ _ _ _ _] /\ _)`
    (map_every assume_tac o CONJUNCTS o MATCH_MP (cj 3 peak_return_guard_parts)) >>
  `!env brk incr mid finish.
     env.ce_func_defaults = ce.ce_func_defaults /\
     env.ce_ctor_exit_label = ce.ce_ctor_exit_label /\
     env.ce_struct_fields = ce.ce_struct_fields /\
     env.ce_func_return_type = ce.ce_func_return_type /\
     env.ce_return_pc = ce.ce_return_pc /\
     env.ce_raw_return = ce.ce_raw_return /\
     compile_state_ok mid /\ shape_state mid /\
     cenv_shape_mode_ok (K T) F mid env /\ loop_ctx_shape_ok (InLoop brk incr) /\
     SND (compile_stmts env (InLoop brk incr) ty ss mid) = finish ==>
     peak_region_with_scoped_extend_runs mods w (peak_stmt_targets env (InLoop brk incr)) {} mid finish` by
    (rpt gen_tac >> strip_tac >>
     first_x_assum (qspecl_then [`expr_type arr`,
       `case expr_type arr of ArrayT _ (Dynamic _) => T | _ => F`,
       `case expr_type arr of ArrayT _ (Fixed n) => n | ArrayT _ (Dynamic n) => n | _ => 0`,
       `case expr_type arr of ArrayT et _ => et | _ => fty`,
       `env`,`brk`,`incr`] mp_tac) >>
     impl_tac >- (rpt conj_tac >> REFL_TAC) >> disch_then (qspec_then `mid` mp_tac) >>
     impl_tac >- peak_guarded_body_tac >>
     asm_simp_tac bool_ss []) >>
  mp_tac (Q.INST [`w` |-> `w`, `ce` |-> `ce`, `lc` |-> `lc`, `ty` |-> `ty`,
    `id` |-> `id`, `fty` |-> `fty`, `arr` |-> `arr`,
    `bound` |-> `bound`, `ss` |-> `ss`, `a` |-> `a`, `result` |-> `res`, `c` |-> `c`]
    peak_array_policy_with_scoped_runs) >>
  impl_tac >-
    (rpt conj_tac >>
     FIRST [first_assum ACCEPT_TAC, simp[peak_stmt_stage_closed, peak_stage_compile_expr]]) >>
  simp[]
QED

Resume peak_compile_stmt_scoped_from_regions[if]:
  strip_tac >> gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >> simp_tac bool_ss [] >>
  rename1 `compile_stmt ce lc ty (If cond yes no) a` >>
  Cases_on `compile_stmt ce lc ty (If cond yes no) a` >>
  rename1 `compile_stmt ce lc ty (If cond yes no) a = (res,c)` >>
  `peak_target_region_step w (peak_stmt_targets ce lc) {} a c` by
    (peak_run_result_tac `compile_stmt ce lc ty _ a = (res,c)` >>
     qpat_assum `!ce lc ty s a. _ ==> peak_target_region_step w _ _ a (SND (compile_stmt ce lc ty s a))`
       match_mp_tac >> asm_rewrite_tac []) >>
  qpat_assum `_ \/ (_ ==> return_stmts_satisfy _ [If _ _ _] /\ _)`
    (map_every assume_tac o CONJUNCTS o MATCH_MP (cj 2 peak_return_guard_parts)) >>
  mp_tac (Q.INST [`w` |-> `w`, `ce` |-> `ce`, `lc` |-> `lc`, `ty` |-> `ty`,
    `cond` |-> `cond`, `yes` |-> `yes`, `no` |-> `no`, `a` |-> `a`,
    `res` |-> `res`, `c` |-> `c`] peak_if_policy_with_scoped_runs) >>
  asm_simp_tac bool_ss [peak_stage_lower_value, peak_stage_compile_expr] >>
  impl_tac >-
    (qx_genl_tac [`ss`,`mid`,`fin`] >> strip_tac
     >- (qpat_x_assum `ss = yes` SUBST_ALL_TAC >>
         peak_run_result_tac `compile_stmts ce lc ty yes mid = ((),fin)` >>
         qpat_assum `!a. _ ==> peak_region_with_scoped_extend_runs mods w _ _ a
             (SND (compile_stmts ce lc ty yes a))`
           (qspec_then `mid` mp_tac) >>
         impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp_tac bool_ss []) >>
     qpat_x_assum `ss = no` SUBST_ALL_TAC >>
     peak_run_result_tac `compile_stmts ce lc ty no mid = ((),fin)` >>
     qpat_assum `!a. _ ==> peak_region_with_scoped_extend_runs mods w _ _ a
         (SND (compile_stmts ce lc ty no a))`
       (qspec_then `mid` mp_tac) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp_tac bool_ss []) >> simp[]
QED

Resume peak_compile_stmt_scoped_from_regions[cons]:
  strip_tac >> gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >> simp_tac bool_ss [] >>
  Cases_on `compile_stmts ce lc ty (s::ss) a` >>
  rename1 `compile_stmts ce lc ty (s::ss) a = (u,c)` >> Cases_on `u` >>
  `peak_target_region_step w (peak_stmt_targets ce lc) {} a c` by
    (peak_run_result_tac `compile_stmts ce lc ty _ a = ((),c)` >>
     qpat_assum `!ce lc ty ss a. _ ==> peak_target_region_step w _ _ a (SND (compile_stmts ce lc ty ss a))`
       match_mp_tac >> asm_rewrite_tac []) >>
  Cases_on `block_is_terminated a`
  >- (`c = a` by
        (qpat_x_assum `compile_stmts ce lc ty (s::ss) a = _` mp_tac >>
         simp[Once compile_stmt_def, comp_bind_def, comp_get_def, comp_return_def]) >>
      gvs[] >> simp[peak_new_position_def] >> metis_tac[]) >>
  qpat_assum `_ \/ (_ ==> return_stmts_satisfy _ (_::_) /\ _)`
    (map_every assume_tac o CONJUNCTS o MATCH_MP (cj 1 peak_return_guard_parts)) >>
  mp_tac (Q.INST [`ce` |-> `ce`, `lc` |-> `lc`, `ty` |-> `ty`, `s` |-> `s`,
    `ss` |-> `ss`, `a` |-> `a`, `c` |-> `c`, `w` |-> `w`] peak_stmt_cons_scoped) >>
  impl_tac >-
    (asm_simp_tac bool_ss [] >> rpt gen_tac >> strip_tac >> conj_tac
     >- (qpat_assum `!cs ce. _ ==> !a. _ ==> peak_region_with_scoped_extend_runs mods w _ _ a
           (SND (compile_stmt ce lc ty s a))`
          (qspecl_then [`a`,`env`] mp_tac) >> impl_tac >- asm_rewrite_tac [] >>
         disch_then (qspec_then `st` mp_tac) >> impl_tac >- peak_guarded_body_tac >>
         simp_tac bool_ss []) >>
     qpat_assum `!cs ce. _ ==> !a. _ ==> peak_region_with_scoped_extend_runs mods w _ _ a
         (SND (compile_stmts ce lc ty ss a))`
       (qspecl_then [`a`,`env`] mp_tac) >> impl_tac >- asm_rewrite_tac [] >>
     disch_then (qspec_then `st` mp_tac) >> impl_tac >- peak_guarded_body_tac >>
     simp_tac bool_ss []) >> simp[]
QED

Resume peak_compile_stmt_scoped_from_regions[nil]:
  strip_tac >>
  `compile_stmts ce lc ty [] a = ((),a)` by simp[Once compile_stmt_def, comp_return_def] >>
  simp[peak_new_position_def, peak_stmt_refl] >> metis_tac[]
QED

Finalise peak_compile_stmt_scoped_from_regions
