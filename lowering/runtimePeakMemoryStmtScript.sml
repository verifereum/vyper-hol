(* Window preservation follows statement recursion and declaration scope. *)
Theory runtimePeakMemoryStmt
Ancestors
  runtimePeakMemoryControl runtimePeakMemoryExprDispatch runtimePeakMemoryExpr
  runtimePeakMemoryStmtOps runtimePeakMemoryBuiltins runtimePeakMemoryArity runtimePeakMemorySourceGate
  runtimePeakMemoryCode runtimePeakMemoryAbi extendRestoreStmtOutputs extendRestoreEmitOutputs
  extendRestoreOperandScope
  extendRestoreDecodeCopy pointerConfinedDefs exprLoweringProps[qualified]
  entryStatementStoreCode stmtLowering exprLowering moduleLowering loweringShapeProps supportedStmtTraverse
  supportedExprTraverse supportedTraverseFalse compileEnv context emitHelper venomInst vyperAST list fragFuel
  symbolicSourceCompilerFrame symbolicSourceCompilerCopyFrame symbolicSourceCompilerAbiFrame
  symbolicSourceCompilerExprFrame symbolicSourceCompilerAddressFrame
  symbolicSourceCompilerBuiltinFrame symbolicSourceCompilerCallFrame
  symbolicSourceCompilerCreateFrame symbolicSourceBoolChainFrame
  loweringShapeDefs loweringShapeRules loweringStateRelDefs unitShapeDefs[qualified]
  rich_list arithmetic abiEncoder entryStateRel[qualified]
  ctorGeneratorShape ctorShapeProps ctorRegisterShape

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
    compile_bytestring_copy_len_def] []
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

Theorem peak_stage_bytelike_literal[local,simp]:
  peak_expr_stage t p (compile_bytelike_literal bs n)
Proof
  simp[compile_bytelike_literal_def] >>
  peak_stage_tac [peak_stage_context_base, peak_stage_store_byte_chunks]
QED

Theorem peak_stage_literal[local]:
  peak_expr_stage t p (compile_literal_vv ty lit)
Proof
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
  peak_expr_stage t p (compile_abi_clamp_basetype v clamp) /\
  peak_expr_stage t p (compile_abi_dec_addr base_ptr' pos) /\
  peak_expr_stage t p (compile_abi_decode_range_check lo hi lim) /\
  ((opc = MLOAD \/ opc = CALLDATALOAD \/ opc = DLOAD) ==>
   peak_expr_stage t p (compile_getelemptr_abi src dyn off opc base_ptr' hi) /\
   peak_expr_stage t p (compile_abi_decode_dyn_elem_ptr opc base_ptr' src srcptr hi sz) /\
   peak_expr_stage t p (compile_abi_arg_ptr_guard opc src srcptr))
Proof
  Cases_on `clamp` >> simp[compile_abi_clamp_basetype_def] >>
  rpt strip_tac >> gvs[] >>
  peak_stage_through [compile_abi_int_clamp_def, compile_abi_bytes_clamp_def,
    compile_abi_dec_addr_def, compile_abi_decode_range_check_def,
    compile_abi_arg_ptr_guard_def, compile_getelemptr_abi_def, compile_abi_decode_dyn_elem_ptr_def] []
QED

Theorem peak_stage_abi_decode[local]:
  (!dst src opc bop hi info t p. (opc = MLOAD \/ opc = CALLDATALOAD \/ opc = DLOAD) ==>
    peak_expr_stage t p (compile_abi_decode_to_buf dst src opc bop hi info)) /\
  (!dst src opc bop hi elems ao vo t p. (opc = MLOAD \/ opc = CALLDATALOAD \/ opc = DLOAD) ==>
    peak_expr_stage t p (compile_abi_decode_complex_elems dst src opc bop hi elems ao vo)) /\
  (!dst src opc bop hi ei asz msz ip cnt t p. (opc = MLOAD \/ opc = CALLDATALOAD \/ opc = DLOAD) ==>
    peak_expr_stage t p (compile_abi_decode_dyn_loop dst src opc bop hi ei asz msz ip cnt))
Proof
  ho_match_mp_tac compile_abi_decode_to_buf_ind >>
  rpt conj_tac >> rpt gen_tac >> rpt strip_tac >> gvs[] >>
  simp[Once compile_abi_decode_to_buf_def, compile_abi_decode_static_def] >>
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

Theorem peak_compile_expr_from_windows:
  preserves_dalloca_windows window (compile_expr ce ty e) /\
  compile_state_ok st /\ compile_expr ce ty e st = (vv,st') ==>
  peak_target_region_step window {} {} st st'
Proof
  strip_tac >>
  `compile_state_ok (peak_clean_state st)` by
    (fs[compile_state_ok_def, bound_labels_def, peak_clean_state_def,
        pred_setTheory.DISJOINT_DEF, pred_setTheory.EXTENSION] >>
     first_x_assum (qspec_then `st.cs_current_bb` mp_tac) >> simp[]) >>
  `SND (compile_expr ce ty e st) = st'` by simp[] >>
  pop_assum (SUBST1_TAC o SYM) >> irule peak_replay_region >>
  simp[peak_replay_compile_expr] >>
  qspecl_then [`ce`,`ty`,`e`] mp_tac (GENL [``ce:compile_env``, ``ty:type``, ``e:expr``] peak_stage_compile_expr) >>
  simp[peak_expr_stage_def, peak_expr_step_def] >>
  metis_tac[peak_target_emit_step_def, pairTheory.SND]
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

fun windows_tac thms =
  rpt (FIRST [
    CHANGED_TAC (simp(thms @ [LET_THM, pairTheory.FORALL_PROD, pairTheory.UNCURRY_DEF,
      dalloca_windows_emit_helpers, dalloca_windows_new_block,
      dalloca_windows_fresh, dalloca_windows_return, dalloca_windows_select,
      dalloca_windows_alloc_buffer, dalloca_windows_ptr_access, dalloca_windows_unwrap_value,
      dalloca_windows_lower_value, dalloca_windows_get, dalloca_windows_jmp_if_live,
      comp_bind_return])),
    gen_tac,
    irule dalloca_windows_bind_declare_local >> rpt strip_tac,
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

Theorem dalloca_windows_compile_stmt_no_extend_mutual[local]:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) ==>
  ((!ce lc ty s.
    (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
        compile_env_blueprint_free ce) /\ compile_env_builtin_arity ce /\
    (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
        ~supported_stmt_expr_exists blueprint_create_root s) /\
    ~supported_stmt_expr_exists short_builtin_args s /\
    ~stmt_has_extend s ==>
    preserves_dalloca_windows window (compile_stmt ce lc ty s)) /\
   (!ce lc ty ss.
    (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
        compile_env_blueprint_free ce) /\ compile_env_builtin_arity ce /\
    (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
        ~supported_stmts_expr_exists blueprint_create_root ss) /\
    ~supported_stmts_expr_exists short_builtin_args ss /\
    ~EXISTS stmt_has_extend ss ==>
    preserves_dalloca_windows window (compile_stmts ce lc ty ss)))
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

Theorem dalloca_windows_compile_stmts_no_extend:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
        compile_env_blueprint_free ce) /\ compile_env_builtin_arity ce /\
  (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
        ~supported_stmts_expr_exists blueprint_create_root ss) /\
  ~supported_stmts_expr_exists short_builtin_args ss /\
  ~EXISTS stmt_has_extend ss ==>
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

Theorem peak_stmt_step_external:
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

Theorem peak_stmt_declaration_fields[local]:
  (!a. (FST (declare_local ce id ty a)).ce_func_defaults = ce.ce_func_defaults /\
       (FST (declare_local ce id ty a)).ce_ctor_exit_label = ce.ce_ctor_exit_label) /\
  (!a. (FST (declare_stmt_local ce s a)).ce_func_defaults = ce.ce_func_defaults /\
       (FST (declare_stmt_local ce s a)).ce_ctor_exit_label = ce.ce_ctor_exit_label)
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
      ce'.ce_ctor_exit_label = ce.ce_ctor_exit_label /\ compile_state_ok a ==>
      peak_target_region_step window (peak_stmt_targets ce' lc) {} a
        (SND (compile_stmt ce' lc ty s a))) /\
    (!cs ce' a. ~block_is_terminated cs /\ ce'.ce_func_defaults = ce.ce_func_defaults /\
      ce'.ce_ctor_exit_label = ce.ce_ctor_exit_label /\ compile_state_ok a ==>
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
                      ce'.ce_ctor_exit_label = ce.ce_ctor_exit_label` >>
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

Theorem peak_stmt_stage_copies[local,simp]:
  peak_stmt_stage w t p (compile_store_memory_typed ce dst dty src sty) /\
  peak_stmt_stage w t p (compile_word_copy_loop_base src dst n sl dl ctor imm)
Proof
  conj_tac >> irule peak_stmt_stage_from_copy >> gen_tac >> strip_tac
  >- (Cases_on `compile_store_memory_typed ce dst dty src sty a` >>
      simp[] >> metis_tac[peak_typed_copy_step]) >>
  Cases_on `compile_word_copy_loop_base src dst n sl dl ctor imm a` >>
  simp[] >> metis_tac[peak_extend_word_copy_step]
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
       compile_store_bytestring_def, compile_bytestring_copy_len_def, compile_copy_memory_dynamic_def] >>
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
         ce'.ce_ctor_exit_label = ce.ce_ctor_exit_label ==>
         peak_stmt_stage window t p (f ce')) ==>
  peak_stmt_stage window t p (comp_bind (declare_local ce id ty) f)
Proof
  strip_tac >> irule peak_stmt_stage_bind_result >>
  simp[peak_stmt_stage_declare_local] >>
  qexists_tac `\ce'. ce'.ce_func_defaults = ce.ce_func_defaults /\
                      ce'.ce_ctor_exit_label = ce.ce_ctor_exit_label` >>
  simp[peak_stmt_declaration_fields]
QED

Theorem peak_stmt_loop_body[local]:
  (!ce' brk cont a. ce'.ce_func_defaults = ce.ce_func_defaults /\
    ce'.ce_ctor_exit_label = ce.ce_ctor_exit_label /\ compile_state_ok a ==>
    peak_target_region_step window (peak_stmt_targets ce' (InLoop brk cont)) {} a
      (SND (compile_stmts ce' (InLoop brk cont) ty stmts a))) ==>
  !ce' brk cont t. ce'.ce_func_defaults = ce.ce_func_defaults /\
    ce'.ce_ctor_exit_label = ce.ce_ctor_exit_label /\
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
    ce'.ce_ctor_exit_label = ce.ce_ctor_exit_label /\ compile_state_ok a ==>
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
    ce'.ce_ctor_exit_label = ce.ce_ctor_exit_label /\ compile_state_ok a ==>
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

Theorem peak_stmt_stage_extend[local]:
  (!e aty. MEM e (target_indices bt) ==> peak_stmt_stage w {} {} (compile_expr ce aty e)) /\
  peak_stmt_stage w {} {} (compile_expr ce (expr_type src) src) /\
  (!dst loc elem cap sty vv. peak_stmt_stage w {} {}
    (compile_extend_array ce dst loc elem cap sty vv)) ==>
  peak_stmt_stage w (peak_stmt_targets ce lc) {} (compile_stmt ce lc ty (Extend bt src))
Proof
  strip_tac >> simp[Once compile_stmt_def] >> irule peak_stmt_bind >>
  reverse conj_tac >- (irule peak_stmt_stage_target_ref >> simp[]) >>
  peak_stmt_ops_tac []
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

Theorem peak_stmt_stage_return[local]:
  peak_stmt_expr_policy w ce r1 r2 /\
  ~supported_stmt_expr_exists r1 (Return opt) /\
  ~supported_stmt_expr_exists r2 (Return opt) ==>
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
  peak_stmt_stage_tac []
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
  (!dst loc elem cap sty vv a. compile_state_ok a ==>
      peak_target_region_step window {} {} a
        (SND (compile_extend_array ce dst loc elem cap sty vv a))) ==>
  !a. compile_state_ok a ==>
    peak_target_region_step window (peak_stmt_targets ce lc) {} a
      (SND (compile_stmt ce lc ty s a))
Proof
  pure_rewrite_tac[GSYM peak_stmt_stage_closed, GSYM peak_stmt_expr_policy_def] >>
  Cases_on `s` >> simp[] >> rpt strip_tac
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
    (irule peak_stmt_stage_extend >> rpt conj_tac >>
     fs[supported_stmt_expr_exists_def, peak_stmt_expr_policy_def,
        supported_target_exists_indices, EXISTS_MEM] >> metis_tac[])
  >> drule peak_stmt_policy_operations >> strip_tac >>
  fs[supported_stmt_expr_exists_def] >>
  simp[Once compile_stmt_def] >> peak_stmt_stage_tac [peak_stmt_targets_def] >>
  simp[Once compile_stmt_def] >> peak_stmt_stage_tac []
QED

Theorem peak_stmt_extend_array_region[local]:
  compile_state_ok a ==>
  peak_target_region_step window {} {} a
    (SND (compile_extend_array ce dst loc elem cap sty vv a))
Proof
  strip_tac >> irule peak_target_region_step_from_open >>
  irule peak_region_step_open_empty >> simp[] >>
  Cases_on `compile_extend_array ce dst loc elem cap sty vv a` >>
  simp[] >> metis_tac[peak_compile_extend_array_step]
QED

(* Declaration scope may update the variable bindings, but must preserve
   the environment policy used to justify the expression callback. *)
Theorem peak_compile_stmt_policy_mutual:
  (!ce ce'. ce'.ce_func_defaults = ce.ce_func_defaults /\
            ce'.ce_ctor_exit_label = ce.ce_ctor_exit_label /\ policy ce ==>
            policy ce') /\
  (!ce ety e. policy ce /\ ~supported_expr_exists r1 e /\
              ~supported_expr_exists r2 e ==>
    !a. compile_state_ok a ==>
      peak_target_region_step window {} {} a (SND (compile_expr ce ety e a))) ==>
  ((!ce lc ty s. policy ce /\ ~supported_stmt_expr_exists r1 s /\
                 ~supported_stmt_expr_exists r2 s ==>
    !a. compile_state_ok a ==>
      peak_target_region_step window (peak_stmt_targets ce lc) {} a
        (SND (compile_stmt ce lc ty s a))) /\
   (!ce lc ty ss. policy ce /\ ~supported_stmts_expr_exists r1 ss /\
                  ~supported_stmts_expr_exists r2 ss ==>
    !a. compile_state_ok a ==>
      peak_target_region_step window (peak_stmt_targets ce lc) {} a
        (SND (compile_stmts ce lc ty ss a))))
Proof
  strip_tac >> ho_match_mp_tac compile_stmt_ind >> rpt conj_tac >> rpt gen_tac
  >~ [`compile_stmt _ _ _ (If _ _ _)`] >- suspend "if"
  >~ [`compile_stmt _ _ _ (For _ _ (Range _ _) _ _)`] >- suspend "range"
  >~ [`compile_stmt _ _ _ (For _ _ (Array _) _ _)`] >- suspend "array"
  >~ [`compile_stmts _ _ _ []`] >-
    (rpt strip_tac >> irule (cj 1 peak_stmt_list_cases) >> simp[])
  >~ [`compile_stmts _ _ _ (_::_)`] >- suspend "cons"
  >> rpt strip_tac >> irule peak_stmt_nonrecursive_cases >>
  simp[peak_stmt_extend_array_region] >> metis_tac[]
QED

Resume peak_compile_stmt_policy_mutual[if]:
  rpt strip_tac >> fs[supported_stmt_expr_exists_def] >>
  irule peak_stmt_if >> simp[] >>
  rpt strip_tac >> irule peak_stmt_lower_value >> metis_tac[]
QED

Resume peak_compile_stmt_policy_mutual[range]:
  rpt strip_tac >> fs[supported_stmt_expr_exists_def, supported_iterator_exists_def] >>
  irule peak_stmt_range >> simp[] >> rpt conj_tac >> rpt strip_tac >>
  (irule peak_stmt_lower_value ORELSE all_tac) >> metis_tac[]
QED

Resume peak_compile_stmt_policy_mutual[array]:
  rpt strip_tac >> fs[supported_stmt_expr_exists_def, supported_iterator_exists_def] >>
  irule peak_stmt_array >> simp[] >> rpt strip_tac >> metis_tac[]
QED

Resume peak_compile_stmt_policy_mutual[cons]:
  rpt strip_tac >> fs[supported_stmt_expr_exists_def] >>
  irule (cj 2 peak_stmt_list_cases) >> simp[] >> metis_tac[]
QED

Finalise peak_compile_stmt_policy_mutual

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
                 ~supported_stmt_expr_exists r2 s ==>
    emits_dalloca_regions window ce lc (compile_stmt ce lc ty s)) /\
   (!ce lc ty ss. policy ce /\ ~supported_stmts_expr_exists r1 ss /\
                  ~supported_stmts_expr_exists r2 ss ==>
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
    ~supported_stmt_expr_exists short_builtin_args s ==>
    emits_dalloca_regions window ce lc (compile_stmt ce lc ty s)) /\
   (!ce lc ty ss.
    (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
        compile_env_blueprint_free ce) /\ compile_env_builtin_arity ce /\
    (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
        ~supported_stmts_expr_exists blueprint_create_root ss) /\
    ~supported_stmts_expr_exists short_builtin_args ss ==>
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
  ~supported_stmts_expr_exists short_builtin_args ss ==>
  emits_dalloca_regions window ce lc (compile_stmts ce lc ty ss)
Proof
(* TEMPORARILY CHEATED - open after the source move, restored by its lane
  metis_tac[dalloca_windows_compile_stmt_mutual]
*)
  metis_tac[dalloca_windows_compile_stmt_mutual]
QED

(* Track the protected restore windows alongside the existing label-region
   property. The statement-local allocation windows are irrelevant here. *)
Definition peak_stmt_decode_def[local]:
  peak_stmt_decode reserved targets pending m <=>
    peak_stmt_stage (\chunk k. T) targets pending m /\
    !a. compile_state_ok a /\ (!l. l IN pending ==> label_external a l) /\
        EVERY (not_fresh_at a) reserved ==>
      peak_decode_region_step reserved targets a (SND (m a))
End

Theorem peak_stmt_decode_from_expr[local]:
  peak_expr_stage t p m /\ extend_pointer_outputs reserved m ==>
  peak_stmt_decode reserved t p m
Proof
  simp[peak_stmt_decode_def, peak_stmt_stage_def, peak_expr_stage_def, peak_expr_step_def] >>
  strip_tac >> conj_tac
  >- (rpt strip_tac >> irule peak_target_region_unrestricted_no_restore >> simp[] >> metis_tac[]) >>
  rpt strip_tac >>
  irule peak_decode_region_step_no_restore >> fs[extend_pointer_outputs_def] >>
  metis_tac[]
QED

Theorem peak_stmt_decode_bind_result:
  peak_stmt_decode reserved t {} m /\ (!a. P (FST (m a))) /\
  (!x. P x ==> peak_stmt_decode reserved t p (f x)) ==>
  peak_stmt_decode reserved t p (comp_bind m f)
Proof
  simp[peak_stmt_decode_def] >> strip_tac >> conj_tac
  >- (irule peak_stmt_stage_bind_result >> simp[] >> qexists_tac `P` >> simp[]) >>
  rpt strip_tac >> simp[comp_bind_def, pairTheory.UNCURRY] >>
  qabbrev_tac `b = SND (m a)` >>
  `peak_target_region_step (\chunk k. T) t {} a b` by fs[peak_stmt_stage_def, Abbr `b`] >>
  `compile_state_ok b /\ (!l. l IN p ==> label_external b l)` by
    metis_tac[peak_stmt_step_ok, peak_stmt_step_external, pred_setTheory.NOT_IN_EMPTY] >>
  `peak_decode_region_step reserved t a b` by simp[Abbr `b`] >>
  `a.cs_next_var <= b.cs_next_var` by
    fs[peak_decode_region_step_def, extend_pointer_output_frame_def, exprLoweringPropsTheory.ci_mono_def] >>
  `EVERY (not_fresh_at b) reserved` by (fs[EVERY_MEM] >> metis_tac[not_fresh_at_mono]) >>
  irule peak_decode_region_step_compose >> qexists_tac `b` >> simp[]
QED

Theorem peak_stmt_decode_binds:
  (peak_stmt_decode reserved t {} m /\ (!x. peak_stmt_decode reserved t p (f x)) ==>
    peak_stmt_decode reserved t p (comp_bind m f)) /\
  (peak_stmt_decode reserved t {} m /\ peak_stmt_decode reserved t p n ==>
    peak_stmt_decode reserved t p (comp_ignore_bind m n))
Proof
  simp[comp_ignore_bind_def] >> rpt strip_tac >>
  irule peak_stmt_decode_bind_result >> simp[] >> qexists_tac `K T` >> simp[]
QED

Theorem peak_stmt_decode_lift:
  t SUBSET u /\ peak_stmt_decode reserved t {} m ==> peak_stmt_decode reserved u p m
Proof
  simp[peak_stmt_decode_def] >>
  metis_tac[peak_stmt_stage_lift, peak_decode_region_step_widen]
QED

Theorem peak_stmt_decode_weaken[local]:
  peak_stmt_decode reserved t {} m ==> t SUBSET u ==> peak_stmt_decode reserved u p m
Proof
  metis_tac[peak_stmt_decode_lift]
QED

Theorem peak_stmt_decode_fresh_label:
  (!l. l NOTIN p ==> peak_stmt_decode reserved (l INSERT t) (l INSERT p) (f l)) ==>
  peak_stmt_decode reserved t p (comp_bind (fresh_label suffix) f)
Proof
  simp[peak_stmt_decode_def] >> strip_tac >> conj_tac
  >- metis_tac[peak_stmt_stage_fresh] >>
  rpt strip_tac >> Cases_on `fresh_label suffix a` >> rename1 `fresh_label suffix a = (l,b)` >>
  `peak_target_region_step (\chunk k. T) t {} a b /\ label_external b l /\
   l IN compiler_labels_future a.cs_next_label DIFF compiler_labels_future b.cs_next_label`
    by metis_tac[peak_stmt_fresh] >>
  `!k. k IN l INSERT p ==> label_external b k` by
    (simp[] >> metis_tac[peak_stmt_step_external, pred_setTheory.NOT_IN_EMPTY]) >>
  `l NOTIN p` by (fs[label_external_def] >> metis_tac[]) >>
  `a.cs_next_var = b.cs_next_var` by gvs[fresh_label_def] >>
  `EVERY (not_fresh_at b) reserved` by fs[EVERY_MEM, not_fresh_at_def] >>
  simp[comp_bind_def] >> irule peak_decode_region_step_fresh_label >> simp[] >>
  qexistsl_tac [`b`, `l`, `suffix`] >> fs[pred_setTheory.IN_INSERT] >>
  metis_tac[peak_stmt_step_ok]
QED

Theorem peak_stmt_decode_fresh_var:
  (!v. peak_stmt_decode (v::reserved) t p (f v)) ==>
  peak_stmt_decode reserved t p (comp_bind fresh_var f)
Proof
  simp[peak_stmt_decode_def] >> strip_tac >> conj_tac
  >- (irule peak_stmt_bind >> simp[]) >>
  rpt strip_tac >> Cases_on `fresh_var a` >> rename1 `fresh_var a = (v,b)` >>
  `peak_target_region_step (\chunk k. T) t {} a b` by
    metis_tac[peak_stmt_var, pairTheory.SND] >>
  `compile_state_ok b /\ (!l. l IN p ==> label_external b l)` by
    metis_tac[peak_stmt_step_ok, peak_stmt_step_external, pred_setTheory.NOT_IN_EMPTY] >>
  `b.cs_next_var = a.cs_next_var + 1 /\ v = STRING #"%" (toString a.cs_next_var)` by
    gvs[fresh_var_def] >>
  `a.cs_next_var <= b.cs_next_var` by simp[] >>
  `not_fresh_at b v` by metis_tac[loweringShapeRulesTheory.fresh_output_props] >>
  `EVERY (not_fresh_at b) reserved` by (fs[EVERY_MEM] >> metis_tac[not_fresh_at_mono]) >>
  simp[comp_bind_def] >> irule peak_decode_region_step_fresh_var >> fs[] >> metis_tac[]
QED

Theorem peak_stmt_decode_block:
  l IN t /\ l IN p /\ (!x. peak_stmt_decode reserved t (p DELETE l) (f x)) ==>
  peak_stmt_decode reserved t p (comp_bind (new_block l) f)
Proof
  simp[peak_stmt_decode_def] >> strip_tac >> conj_tac
  >- (irule peak_stmt_stage_block >> simp[]) >>
  rpt strip_tac >> Cases_on `new_block l a` >> rename1 `new_block l a = (x,b)` >>
  `peak_target_region_step (\chunk k. T) t {l} a b` by metis_tac[peak_stmt_block, pred_setTheory.IN_SING] >>
  `compile_state_ok b` by metis_tac[peak_stmt_step_ok] >>
  `!k. k IN p DELETE l ==> label_external b k` by
    (simp[] >> metis_tac[peak_stmt_step_external, pred_setTheory.IN_SING]) >>
  `a.cs_next_var = b.cs_next_var` by gvs[new_block_def] >>
  `EVERY (not_fresh_at b) reserved` by fs[EVERY_MEM, not_fresh_at_def] >>
  `peak_expr_stage t {l} (new_block l)` by simp[peak_expr_stage_new_block] >>
  `peak_stmt_decode reserved t {l} (new_block l)` by
    (irule peak_stmt_decode_from_expr >> simp[] >>
     irule extend_pointer_outputs_from_copy >> simp[]) >>
  simp[comp_bind_def] >> irule peak_decode_region_step_compose >> qexists_tac `b` >>
  fs[peak_stmt_decode_def] >> metis_tac[pairTheory.SND, pred_setTheory.IN_SING]
QED

Theorem peak_stmt_decode_block_ignore:
  l IN t /\ l IN p /\ peak_stmt_decode reserved t (p DELETE l) m ==>
  peak_stmt_decode reserved t p (comp_ignore_bind (new_block l) m)
Proof
  simp[comp_ignore_bind_def, peak_stmt_decode_block]
QED

Theorem peak_stmt_decode_primitive[simp]:
  peak_stmt_decode reserved t p (comp_return x) /\ peak_stmt_decode reserved t p comp_get
Proof
  conj_tac >> irule peak_stmt_decode_from_expr >> simp[] >>
  irule extend_pointer_outputs_from_copy >> simp[]
QED

Theorem peak_stmt_decode_emit:
  opc <> SETFMP /\ EVERY (\l. l IN t) (extend_window_targets (mk_inst 0 opc ops [])) ==>
  peak_stmt_decode reserved t p (emit_op opc ops) /\
  peak_stmt_decode reserved t p (emit_void opc ops) /\
  peak_stmt_decode reserved t p (emit_inst opc ops [])
Proof
  strip_tac >> rpt conj_tac >> irule peak_stmt_decode_from_expr >>
  simp[peak_expr_stage_emit] >> irule extend_pointer_outputs_from_copy >> simp[]
QED

Theorem peak_stmt_decode_assign[simp]:
  MEM ctr reserved ==> peak_stmt_decode reserved t p (emit_inst ASSIGN [value] [ctr])
Proof
  strip_tac >> irule peak_stmt_decode_from_expr >>
  simp[peak_expr_stage_emit, peak_extend_window_targets_mk_inst] >>
  irule extend_pointer_outputs_from_copy >> simp[]
QED

Theorem peak_stmt_decode_jmp_live[local,simp]:
  l IN t ==> peak_stmt_decode reserved t p (emit_jmp_if_not_terminated l)
Proof
  strip_tac >> irule peak_stmt_decode_from_expr >> simp[] >>
  simp[emit_jmp_if_not_terminated_def] >> irule peak_expr_stage_bind >> simp[] >>
  gen_tac >> IF_CASES_TAC >> simp[peak_expr_stage_emit, peak_extend_window_targets_mk_inst]
QED

Theorem peak_stmt_decode_extend_array[local]:
  peak_stmt_decode reserved {} {} (compile_extend_array ce dst loc el cap sty vv)
Proof
  simp[peak_stmt_decode_def, peak_stmt_stage_closed, peak_stmt_extend_array_region,
       peak_decode_region_step_extend_array]
QED

Theorem peak_stmt_decode_decl_bind[local]:
  (!ce'. ce'.ce_ctor_exit_label = ce.ce_ctor_exit_label ==>
         peak_stmt_decode reserved t p (f ce')) ==>
  peak_stmt_decode reserved t p (comp_bind (declare_local ce id ty) f)
Proof
  strip_tac >> irule peak_stmt_decode_bind_result >> conj_tac
  >- (qexists_tac `\ce'. ce'.ce_ctor_exit_label = ce.ce_ctor_exit_label` >>
      simp[peak_stmt_declaration_fields]) >>
  irule peak_stmt_decode_from_expr >> simp[] >>
  simp[declare_local_def] >> peak_stage_tac []
QED

Theorem peak_stmt_decode_exprs[simp]:
  peak_stmt_decode reserved t p (compile_expr ce ty e) /\
  peak_stmt_decode reserved t p (lower_value compile_expr ce ty e) /\
  peak_stmt_decode reserved t p (compile_target_reference compile_expr ce bt)
Proof
  rpt conj_tac >> irule peak_stmt_decode_from_expr >> simp[]
  >~ [`peak_expr_stage _ _ (compile_expr _ _ _)`] >-
    (irule peak_expr_stage_lift >> simp[peak_stage_compile_expr]) >>
  metis_tac[peak_stage_compile_expr, peak_stage_lower_value, peak_stage_target_ref]
QED

Theorem peak_stmt_decode_apply:
  peak_stmt_decode reserved t p m /\ compile_state_ok a /\
  (!l. l IN p ==> label_external a l) /\ EVERY (not_fresh_at a) reserved ==>
  peak_target_region_step (\chunk k. T) t p a (SND (m a)) /\
  peak_decode_region_step reserved t a (SND (m a))
Proof
  simp[peak_stmt_decode_def, peak_stmt_stage_def]
QED

Theorem peak_stmt_decode_closed:
  peak_stmt_decode reserved t {} m <=>
    (!a. compile_state_ok a ==> peak_target_region_step (\chunk k. T) t {} a (SND (m a))) /\
    (!a. compile_state_ok a /\ EVERY (not_fresh_at a) reserved ==>
         peak_decode_region_step reserved t a (SND (m a)))
Proof
  simp[peak_stmt_decode_def, peak_stmt_stage_closed]
QED

val [peak_decode_bind, peak_decode_ignore] = CONJUNCTS peak_stmt_decode_binds;

fun peak_decode_step rules =
  FIRST [
    conj_tac, gen_tac,
    disch_tac >> TRY (qpat_x_assum `_ NOTIN _`
      (strip_assume_tac o SIMP_RULE (srw_ss()) [])),
    first_assum ACCEPT_TAC,
    irule peak_stmt_decode_fresh_label >> BETA_TAC,
    irule peak_stmt_decode_fresh_var >> BETA_TAC,
    irule peak_stmt_decode_block >> BETA_TAC,
    irule peak_stmt_decode_block_ignore,
    irule peak_stmt_decode_decl_bind >> BETA_TAC,
    irule peak_decode_bind >> BETA_TAC, irule peak_decode_ignore,
    CHANGED_TAC (simp([LET_THM, GSYM comp_bind_def, SF ETA_ss,
      peak_stmt_decode_emit, peak_extend_window_targets_mk_inst,
      pred_setTheory.DELETE_INSERT] @ rules)),
    first_assum (fn th => irule th >> simp[peak_stmt_targets_def] >> NO_TAC),
    first_assum (fn th => irule (MATCH_MP peak_stmt_decode_weaken th) >>
      simp[pred_setTheory.SUBSET_DEF, peak_stmt_targets_def] >> NO_TAC),
    CHANGED_TAC pairarg_tac,
    (fn g as (_,w) => if boolSyntax.is_cond (rand w)
      then CHANGED_TAC IF_CASES_TAC g else NO_TAC g),
    (fn g as (_,w) => if can TypeBase.dest_case (rand w)
      then CHANGED_TAC BasicProvers.TOP_CASE_TAC g else NO_TAC g)];

fun peak_decode_tac rules = rpt (peak_decode_step rules);

Theorem peak_stmt_decode_if[local]:
  peak_stmt_decode reserved (peak_stmt_targets ce lc) {} (compile_stmts ce lc ty yes) /\
  peak_stmt_decode reserved (peak_stmt_targets ce lc) {} (compile_stmts ce lc ty no) ==>
  peak_stmt_decode reserved (peak_stmt_targets ce lc) {} (compile_stmt ce lc ty (If cond yes no))
Proof
  strip_tac >> simp[Once compile_stmt_def] >> peak_decode_tac []
QED

Theorem peak_stmt_decode_loop_body[local]:
  (!env brk cont reserved. env.ce_ctor_exit_label = ce.ce_ctor_exit_label ==>
    peak_stmt_decode reserved (peak_stmt_targets env (InLoop brk cont)) {}
      (compile_stmts env (InLoop brk cont) ty stmts)) ==>
  !env brk cont t p reserved. env.ce_ctor_exit_label = ce.ce_ctor_exit_label /\
    brk IN t /\ cont IN t /\ (!l. ce.ce_ctor_exit_label = SOME l ==> l IN t) ==>
    peak_stmt_decode reserved t p (compile_stmts env (InLoop brk cont) ty stmts)
Proof
  rpt strip_tac >> irule peak_stmt_decode_lift >>
  qexists_tac `peak_stmt_targets env (InLoop brk cont)` >> conj_tac
  >- (simp[peak_stmt_targets_def, pred_setTheory.SUBSET_DEF] >> metis_tac[]) >>
  metis_tac[]
QED

Theorem peak_stmt_decode_control_ops[simp]:
  peak_stmt_decode reserved t p (compile_range_bound_checks x y r bound signed) /\
  peak_stmt_decode reserved t p (emit_local_alloca ce id) /\
  peak_stmt_decode reserved t p (compile_iter_elem_copy ce src dst n loc slots sty dty) /\
  peak_stmt_decode reserved t p (compile_store_memory_typed ce dst dty src sty) /\
  peak_stmt_decode reserved t p (compile_alloc_buffer n) /\
  peak_stmt_decode reserved t p (compile_ptr_load ctor imm loc src) /\
  peak_stmt_decode reserved t p (compile_store_memory ce src dst dty sty)
Proof
  rpt conj_tac >> irule peak_stmt_decode_from_expr >>
  simp[]
  >~ [`peak_expr_stage _ _ (compile_iter_elem_copy _ _ _ _ _ _ _ _)`] >-
    (simp[compile_iter_elem_copy_def, compile_slot_to_memory_def,
          compile_word_copy_loop_def, compile_word_copy_loop_op_def] >> peak_stage_tac []) >>
  simp[compile_range_bound_checks_def, emit_local_alloca_def] >>
  peak_stage_tac [peak_stage_context_base] >>
  irule extend_pointer_outputs_from_copy >> simp[cj 1 extend_typed_copy_outputs]
QED

Theorem peak_stmt_decode_range[local]:
  (!env brk cont reserved. env.ce_ctor_exit_label = ce.ce_ctor_exit_label ==>
    peak_stmt_decode reserved (peak_stmt_targets env (InLoop brk cont)) {}
      (compile_stmts env (InLoop brk cont) ty stmts)) ==>
  peak_stmt_decode reserved (peak_stmt_targets ce lc) {}
    (compile_stmt ce lc ty (For id fty (Range lo hi) bound stmts))
Proof
  strip_tac >> drule peak_stmt_decode_loop_body >> strip_tac >>
  simp[Once compile_stmt_def] >> peak_decode_tac []
QED

Theorem peak_stmt_decode_array[local]:
  (!env brk cont reserved. env.ce_ctor_exit_label = ce.ce_ctor_exit_label ==>
    peak_stmt_decode reserved (peak_stmt_targets env (InLoop brk cont)) {}
      (compile_stmts env (InLoop brk cont) ty stmts)) ==>
  peak_stmt_decode reserved (peak_stmt_targets ce lc) {}
    (compile_stmt ce lc ty (For id fty (Array arr) bound stmts))
Proof
  strip_tac >> drule peak_stmt_decode_loop_body >> strip_tac >>
  simp[Once compile_stmt_def] >> peak_decode_tac []
QED

Theorem peak_expr_stage_recheck[local,simp]:
  !ancestors. peak_expr_stage t p (compile_recheck_target ce ancestors)
Proof
  Induct >> simp[compile_recheck_target_def] >> gen_tac >> PairCases_on `h` >>
  simp[compile_recheck_target_def] >> peak_stage_tac []
QED

Theorem peak_stmt_decode_recheck[local,simp]:
  !ancestors. peak_stmt_decode reserved t p (compile_recheck_target ce ancestors)
Proof
  gen_tac >> irule peak_stmt_decode_from_expr >> simp[]
QED

Theorem peak_stmt_decode_local_scope[local]:
  (!ce'. ce'.ce_ctor_exit_label = ce.ce_ctor_exit_label ==>
         peak_stmt_decode reserved t p (f ce')) ==>
  peak_stmt_decode reserved t p (comp_bind (declare_stmt_local ce stmt) f)
Proof
  strip_tac >> irule peak_stmt_decode_bind_result >> conj_tac
  >- (qexists_tac `\ce'. ce'.ce_ctor_exit_label = ce.ce_ctor_exit_label` >>
      simp[peak_stmt_declaration_fields]) >>
  irule peak_stmt_decode_from_expr >> simp[] >>
  Cases_on `stmt` >> simp[declare_stmt_local_def, declare_local_def] >> peak_stage_tac []
QED

Theorem peak_expr_stage_stmt_stores[local,simp]:
  peak_expr_stage t p (compile_imm_store_word imm dst v) /\
  peak_expr_stage t p (compile_ptr_store ctor imm loc dst v) /\
  peak_expr_stage t p (compile_store_slots ce src dst ty tr)
Proof
  reverse conj_tac
  >- (conj_tac
      >- (Cases_on `loc` >> simp[compile_ptr_store_def, compile_imm_store_word_def] >>
          peak_stage_tac []) >>
      irule peak_stage_copy_closed >> simp[peak_store_slots_copy_step]) >>
  simp[compile_imm_store_word_def] >> peak_stage_tac []
QED

Theorem peak_expr_stage_stmt_imm_words[local,simp]:
  !n off p. peak_expr_stage t p (compile_imm_store_words imm src dst n off)
Proof
  Induct >> simp[compile_imm_store_words_def] >> peak_stage_tac []
QED

Theorem peak_expr_stage_stmt_assign[local,simp]:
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

Theorem peak_stmt_decode_assign_ops[local,simp]:
  peak_stmt_decode reserved t p (compile_store_at_loc imm dst v opt) /\
  peak_stmt_decode reserved t p (compile_assign_value ce dst loc v prim sloc dty sty sz) /\
  peak_stmt_decode reserved t p (compile_dynarray_append ce dst v stride n dty sty cap prim loc) /\
  peak_stmt_decode reserved t p (compile_imm_store_word imm dst v) /\
  peak_stmt_decode reserved t p (compile_ptr_store ctor imm loc dst v) /\
  peak_stmt_decode reserved t p (compile_store_slots ce src dst ty tr)
Proof
  rpt conj_tac >> irule peak_stmt_decode_from_expr >> simp[]
QED

Theorem peak_stmt_decode_expr_aux[local,simp]:
  peak_stmt_decode reserved t p (unwrap_value ce vv) /\
  peak_stmt_decode reserved t p (compile_snapshot_vv ce flag vv) /\
  peak_stmt_decode reserved t p (compile_binop bop lhs rhs ty lhs_lit rhs_lit) /\
  peak_stmt_decode reserved t p (compile_abi_encode_to_buf dst src info) /\
  peak_stmt_decode reserved t p (compile_abi_encode_values_to_buf ce dst rows) /\
  peak_stmt_decode reserved t p (compile_get_target_ptr compile_expr ce bt) /\
  peak_stmt_decode reserved t p (compile_ext_call_args compile_expr ce kws tys es)
Proof
  rpt conj_tac >> irule peak_stmt_decode_from_expr >>
  simp[peak_stage_unwrap, peak_stage_addr_base, peak_stage_binop, peak_stage_abi_encode,
       peak_stage_abi_payload, peak_stage_ext_args, peak_stage_compile_expr]
  >~ [`peak_expr_stage _ _ (compile_get_target_ptr _ _ _)`] >-
    (simp[compile_get_target_ptr_def] >>
     peak_stage_tac [peak_stage_target_ref, peak_stage_compile_expr]) >>
  irule extend_pointer_outputs_from_copy >> simp[extend_emit_abi_encode]
QED

Theorem peak_expr_stage_slot_loop[local]:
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

Theorem peak_expr_stage_slot_loop_clear[local]:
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
    `\c. comp_bind (emit_op ADD [dst; Var c]) clear`] peak_expr_stage_slot_loop) >>
  simp[comp_ignore_bind_def, comp_bind_assoc, SF ETA_ss] >>
  disch_then irule >> peak_stage_tac []
QED

Theorem peak_expr_stage_slot_loop_elements[local]:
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
            dst' <- emit_op ADD [dst; off]; clear dst' od`] peak_expr_stage_slot_loop) >>
  simp[comp_ignore_bind_def, comp_bind_assoc, SF ETA_ss] >>
  disch_then irule >> peak_stage_tac []
QED

Theorem peak_expr_stage_clear_words[local]:
  !n off p. (opc = SSTORE \/ opc = TSTORE) ==>
    peak_expr_stage t p (clear_slot_words opc dst off n)
Proof
  Induct >> rpt strip_tac >> gvs[clear_slot_words_def] >> peak_stage_tac []
QED

Theorem peak_expr_stage_empty_slots[local]:
  (!ce dst ty opc. !t p. (opc = SSTORE \/ opc = TSTORE) ==>
    peak_expr_stage t p (compile_store_empty_slots ce dst ty opc)) /\
  (!ce dst tys off opc. !t p. (opc = SSTORE \/ opc = TSTORE) ==>
    peak_expr_stage t p (compile_clear_slot_members ce dst tys off opc))
Proof
  ho_match_mp_tac compile_store_empty_slots_ind >> rpt conj_tac >> rpt gen_tac >>
  rpt strip_tac >> gvs[] >>
  simp[Once compile_store_empty_slots_def, LET_THM] >>
  rpt (FIRST [ho_match_mp_tac peak_expr_stage_slot_loop_clear >> BETA_TAC,
              ho_match_mp_tac peak_expr_stage_slot_loop_elements >> BETA_TAC,
              first_assum (fn th => irule th >> gvs[] >> NO_TAC),
              peak_stage_step [peak_expr_stage_clear_words]])
QED

Theorem peak_stmt_decode_empty_slots[local,simp]:
  peak_stmt_decode reserved t p (compile_store_empty_slots ce dst ty SSTORE) /\
  peak_stmt_decode reserved t p (compile_store_empty_slots ce dst ty TSTORE)
Proof
  conj_tac >> irule peak_stmt_decode_from_expr >>
  simp[peak_expr_stage_empty_slots]
QED

Theorem peak_stmt_decode_store_location[local,simp]:
  peak_stmt_decode reserved t p
    (emit_void (case loc of LocStorage => SSTORE | LocTransient => TSTORE
                           | _ => MSTORE) [dst; v])
Proof
  Cases_on `loc` >> simp[peak_stmt_decode_emit, peak_extend_window_targets_mk_inst]
QED

Theorem peak_expr_stage_unlock[local,simp]:
  peak_expr_stage t p (compile_nonreentrant_unlock key tr view) /\
  peak_expr_stage t p (compile_return_unlock ce)
Proof
  `!key tr view. peak_expr_stage t p (compile_nonreentrant_unlock key tr view)` by
    (simp[compile_nonreentrant_unlock_def] >> peak_stage_tac []) >>
  simp[compile_return_unlock_def] >> peak_stage_tac []
QED

Theorem peak_expr_stage_return_elems[local,simp]:
  !tys off p. peak_expr_stage t p (compile_load_tuple_elements ce src tys off)
Proof
  Induct >> simp[compile_load_tuple_elements_def] >> peak_stage_tac []
QED

Theorem peak_expr_stage_return_ops[local,simp]:
  peak_expr_stage t p (compile_internal_return_from_env ce ty sty v pc) /\
  peak_expr_stage t p (compile_external_return rv prim raw einfo sz nr key tr view)
Proof
  simp[compile_internal_return_from_env_def, compile_internal_return_def,
       compile_external_return_def] >> peak_stage_tac [peak_stage_abi_encode]
QED

Theorem peak_expr_stage_tuple_load[local,simp]:
  !tys off p. peak_expr_stage t p (compile_tuple_load_all ce src tys off)
Proof
  Induct >> simp[compile_tuple_load_all_def, compile_load_memory_def] >>
  peak_stage_tac []
QED

Theorem peak_expr_stage_tuple_store[local]:
  !tys targets vals t p.
    (!bt u p'. MEM (BaseTarget bt) targets ==>
      peak_expr_stage u p' (compile_get_target_ptr compile_expr ce bt)) ==>
    peak_expr_stage t p (compile_tuple_store_all ce tys targets vals)
Proof
  Induct >> Cases_on `targets` >> Cases_on `vals` >> simp[compile_tuple_store_all_def] >>
  rename1 `target::targets` >> Cases_on `target` >>
  simp[compile_tuple_store_all_def] >> peak_stage_tac [peak_expr_stage_stmt_assign]
QED

Theorem peak_expr_stage_tuple_unpack[local]:
  (!bt u p'. MEM (BaseTarget bt) targets ==>
    peak_expr_stage u p' (compile_get_target_ptr compile_expr ce bt)) ==>
  peak_expr_stage t p (compile_tuple_unpack ce ty stage targets src)
Proof
  strip_tac >> simp[compile_tuple_unpack_def] >>
  peak_stage_tac [peak_expr_stage_tuple_store]
QED

Theorem peak_expr_stage_log_topics[local,simp]:
  !topics p. peak_expr_stage t p (compile_log_saved_topics ce topics)
Proof
  Induct >> simp[compile_log_saved_topics_def] >> gen_tac >> PairCases_on `h` >>
  simp[compile_log_saved_topics_def, compile_encode_log_topic_def,
       compile_bytestring_hash_def] >> peak_stage_tac []
QED

Theorem peak_expr_stage_get_target[local,simp]:
  peak_expr_stage t p (compile_get_target_ptr compile_expr ce bt)
Proof
  simp[compile_get_target_ptr_def] >>
  peak_stage_tac [peak_stage_target_ref, peak_stage_compile_expr]
QED

Theorem peak_expr_stage_stmt_reason[local,simp]:
  peak_expr_stage t p (compile_reason_message ce e) /\
  peak_expr_stage t p (compile_revert_with_reason ce msg ty n) /\
  peak_expr_stage t p (compile_revert_with_custom_error ce err)
Proof
  conj_tac
  >- (Cases_on `e` >>
      TRY (rename1 `Literal ty lit` >> Cases_on `ty` >>
           TRY (rename1 `BaseT b` >> Cases_on `b` >> Cases_on `lit`)) >>
      simp[compile_reason_message_def] >>
      peak_stage_tac [peak_stage_compile_expr, peak_stage_literal, peak_stage_unwrap]) >>
  conj_tac
  >- (simp[compile_revert_with_reason_def] >> peak_stage_tac []) >>
  Cases_on `err` >> simp[compile_revert_with_custom_error_def] >>
  peak_stage_tac [peak_stage_ext_args, peak_stage_compile_expr, peak_stage_abi_payload]
QED

Theorem peak_stmt_decode_finish_ops[simp]:
  peak_stmt_decode reserved t p (compile_nonreentrant_unlock key tr view) /\
  peak_stmt_decode reserved t p (compile_return_unlock ce) /\
  peak_stmt_decode reserved t p (compile_internal_return_from_env ce ty sty v pc) /\
  peak_stmt_decode reserved t p (compile_external_return rv prim raw einfo sz nr key tr view) /\
  peak_stmt_decode reserved t p (compile_tuple_unpack ce sty stage targets src) /\
  peak_stmt_decode reserved t p (compile_log_saved_topics ce topics) /\
  peak_stmt_decode reserved t p (compile_reason_message ce e) /\
  peak_stmt_decode reserved t p (compile_revert_with_reason ce msg ty n) /\
  peak_stmt_decode reserved t p (compile_revert_with_custom_error ce err)
Proof
  rpt conj_tac >> irule peak_stmt_decode_from_expr >>
  simp[peak_expr_stage_tuple_unpack]
QED

Triviality peak_expr_stage_empty_revert[simp]:
  peak_expr_stage t p compile_empty_revert
Proof
  simp[compile_empty_revert_def] >> peak_stage_tac [peak_stage_context_base]
QED

Triviality peak_stmt_decode_empty_revert[simp]:
  peak_stmt_decode reserved t p compile_empty_revert
Proof
  simp[compile_empty_revert_def] >> peak_decode_tac []
QED

Theorem peak_stmt_decode_load_location[local,simp]:
  peak_stmt_decode reserved t p
    (emit_op (case loc of LocStorage => SLOAD | LocTransient => TLOAD
                         | _ => MLOAD) [src])
Proof
  Cases_on `loc` >> simp[peak_stmt_decode_emit, peak_extend_window_targets_mk_inst]
QED

Theorem peak_stmt_decode_empty_location[local,simp]:
  peak_stmt_decode reserved t p
    (compile_store_empty_slots ce dst ty (if loc = SOME LocTransient then TSTORE else SSTORE))
Proof
  IF_CASES_TAC >> simp[]
QED

Theorem peak_stmt_decode_mutual[local]:
  (!ce lc ty s reserved. peak_stmt_decode reserved (peak_stmt_targets ce lc) {}
    (compile_stmt ce lc ty s)) /\
  (!ce lc ty ss reserved. peak_stmt_decode reserved (peak_stmt_targets ce lc) {}
    (compile_stmts ce lc ty ss))
Proof
  ho_match_mp_tac compile_stmt_ind >> rpt conj_tac >> rpt gen_tac >> rpt strip_tac
  >~ [`compile_stmt _ _ _ (If _ _ _)`] >-
    (irule peak_stmt_decode_if >> simp[])
  >~ [`compile_stmt _ _ _ (For _ _ (Range _ _) _ _)`] >-
    (irule peak_stmt_decode_range >> simp[])
  >~ [`compile_stmt _ _ _ (For _ _ (Array _) _ _)`] >-
    (irule peak_stmt_decode_array >> simp[])
  >~ [`compile_stmts _ _ _ (_::_)`] >- suspend "cons"
  >~ [`compile_stmt _ _ _ (Extend _ _)`] >- suspend "extend"
  >> simp[Once compile_stmt_def, fragFuelTheory.comp_bind_return, SF ETA_ss]
  >>> SPLIT_LT 12 (ALL_LT, ALLGOALS (peak_decode_tac [peak_stmt_targets_def]))
  >>> SPLIT_LT 6 (ALL_LT, SPLIT_LT 6 (ALLGOALS (peak_decode_tac [peak_stmt_targets_def]), ALL_LT))
  >>> SPLIT_LT 6 (ALLGOALS (peak_decode_tac [peak_stmt_targets_def]), ALL_LT)

QED

Resume peak_stmt_decode_mutual[cons]:
  simp[Once compile_stmt_def] >> irule peak_decode_bind >> simp[] >> gen_tac >>
  IF_CASES_TAC >> simp[] >> irule peak_stmt_decode_local_scope >> rpt strip_tac >> BETA_TAC >>
  irule peak_decode_ignore >> fs[peak_stmt_targets_def] >> metis_tac[]
QED

Resume peak_stmt_decode_mutual[extend]:
  simp[Once compile_stmt_def] >> peak_decode_tac [] >>
  irule peak_stmt_decode_lift >> qexists_tac `{}` >> simp[peak_stmt_decode_extend_array]
QED

Finalise peak_stmt_decode_mutual

Theorem peak_compile_stmts_decode_region:
  compile_state_ok a /\ EVERY (not_fresh_at a) reserved ==>
  peak_decode_region_step reserved (peak_stmt_targets ce lc) a
    (SND (compile_stmts ce lc ty stmts a))
Proof
  metis_tac[peak_stmt_decode_mutual, peak_stmt_decode_closed]
QED

Theorem peak_stmt_decode_stmts:
  peak_stmt_decode reserved (peak_stmt_targets ce lc) {} (compile_stmts ce lc ty stmts)
Proof
  simp[peak_stmt_decode_mutual]
QED

Theorem peak_stmt_decode_abi_args[simp]:
  !args ce off opc hi adj.
    (opc = CALLDATALOAD \/ opc = DLOAD) ==>
    peak_stmt_decode reserved t p (compile_decode_args ce args off opc hi adj)
Proof
  Induct >> simp[compile_decode_args_def] >> gen_tac >> PairCases_on `h` >>
  simp[compile_decode_args_def] >> rpt strip_tac >> gvs[] >>
  peak_decode_tac [] >> irule peak_stmt_decode_from_expr >>
  simp[peak_stage_abi_decode_helpers, peak_stage_abi_decode, extend_emit_abi_decode] >>
  irule extend_pointer_outputs_from_copy >>
  simp[compile_abi_arg_ptr_guard_def, extend_emit_abi_decode, extend_copy_outputs_bind]
QED

Triviality peak_fixed_region_emission:
  compile_fixed_region_with_id n =
    do a <- comp_get;
       out <- fresh_var;
       emit_inst ASSIGN [Lit 0w] [out];
       return (a.cs_next_id, <|buf_operand := Var out; buf_size := n|>)
    od
Proof
  simp[FUN_EQ_THM, compile_fixed_region_with_id_def, emit_inst_def, comp_bind_def,
       comp_ignore_bind_def, comp_get_def, fresh_var_def, fresh_id_def, emit_def, comp_return_def]
QED

Triviality peak_expr_stage_fixed_region[simp]:
  peak_expr_stage t p (compile_fixed_region_with_id n)
Proof
  PURE_REWRITE_TAC [peak_fixed_region_emission] >> peak_stage_tac []
QED

Theorem peak_stmt_decode_fixed_region[simp]:
  peak_stmt_decode reserved t p (compile_fixed_region_with_id n)
Proof
  PURE_REWRITE_TAC [peak_fixed_region_emission] >> peak_decode_tac []
QED

Theorem peak_stmt_decode_alloc_buffer[simp]:
  peak_stmt_decode reserved t p (compile_alloc_buffer n)
Proof
  simp[peak_stmt_decode_control_ops]
QED

Theorem peak_stmt_decode_lock[simp]:
  peak_stmt_decode reserved t p (compile_nonreentrant_lock key tr view)
Proof
  simp[compile_nonreentrant_lock_def] >> peak_decode_tac []
QED

Theorem peak_stmt_decode_mono:
  t SUBSET u /\ p SUBSET q /\ peak_stmt_decode reserved t p m ==>
  peak_stmt_decode reserved u q m
Proof
  simp[peak_stmt_decode_def, peak_stmt_stage_def] >> strip_tac >>
  `!a. (!l. l IN q ==> label_external a l) ==> (!l. l IN p ==> label_external a l)` by
    fs[pred_setTheory.SUBSET_DEF] >>
  conj_tac >> rpt strip_tac
  >- (irule peak_stmt_mono >> metis_tac[]) >>
  irule peak_decode_region_step_widen >> metis_tac[]
QED

Theorem peak_stmt_decode_partition:
  DISJOINT p q /\ peak_stmt_decode reserved t p m /\
  (!a. P (FST (m a))) /\ (!x. P x ==> peak_stmt_decode reserved t q (f x)) ==>
  peak_stmt_decode reserved t (p UNION q) (comp_bind m f)
Proof
  simp[peak_stmt_decode_def, peak_stmt_stage_def] >> strip_tac >>
  `!a. compile_state_ok a /\ (!l. l IN p UNION q ==> label_external a l) ==>
    peak_target_region_step (\chunk k. T) t p a (SND (m a)) /\
    compile_state_ok (SND (m a)) /\ (!l. l IN q ==> label_external (SND (m a)) l)` by
    (gen_tac >> strip_tac >>
     `!l. l IN p ==> label_external a l` by simp[pred_setTheory.IN_UNION] >>
     `peak_target_region_step (\chunk k. T) t p a (SND (m a))` by simp[] >>
     `compile_state_ok (SND (m a))` by metis_tac[peak_stmt_step_ok] >>
     simp[] >> rpt strip_tac >>
     irule peak_stmt_step_external >>
     qexistsl_tac [`a`, `p`, `t`, `\chunk k. T`] >>
     fs[pred_setTheory.DISJOINT_ALT, pred_setTheory.IN_UNION] >> metis_tac[]) >>
  fs[pred_setTheory.IN_UNION] >>
  conj_tac >> rpt strip_tac >> simp[comp_bind_def, pairTheory.UNCURRY] >>
  qpat_assum `!a. _ ==> _ /\ compile_state_ok (SND (m a)) /\ _`
    (qspec_then `a` mp_tac) >>
  (impl_tac >- (conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
  qpat_assum `!x. P x ==> _` (qspec_then `FST (m a)` mp_tac) >>
  (impl_tac >- (first_assum MATCH_ACCEPT_TAC)) >> strip_tac
  >- (`peak_target_region_step (\chunk k. T) t q (SND (m a))
        (SND (f (FST (m a)) (SND (m a))))` by simp[] >>
      irule peak_target_region_step_compose >> qexists_tac `SND (m a)` >> conj_tac
      >- (irule peak_stmt_mono >> qexistsl_tac [`t`, `p`] >> simp[pred_setTheory.SUBSET_DEF]) >>
      irule peak_stmt_mono >> qexistsl_tac [`t`, `q`] >> simp[pred_setTheory.SUBSET_DEF]) >>
  irule peak_decode_region_step_compose >> qexists_tac `SND (m a)` >>
  `peak_decode_region_step reserved t a (SND (m a))` by
    metis_tac[pred_setTheory.IN_UNION] >>
  `a.cs_next_var <= (SND (m a)).cs_next_var` by
    fs[peak_decode_region_step_def, extend_pointer_output_frame_def, exprLoweringPropsTheory.ci_mono_def] >>
  `EVERY (not_fresh_at (SND (m a))) reserved` by
    (fs[EVERY_MEM] >> metis_tac[not_fresh_at_mono]) >>
  simp[] >> metis_tac[pred_setTheory.IN_UNION]
QED

Theorem peak_stmt_decode_abi_buffer[simp]:
  ((opc = CALLDATALOAD \/ opc = DLOAD) ==>
   peak_stmt_decode reserved t p (compile_abi_arg_ptr_guard opc v parent) /\
   peak_stmt_decode reserved t p (compile_abi_decode_to_buf dst src opc bop hi info)) /\
  peak_stmt_decode reserved t p (compile_store_bytestring src dst)
Proof
  rpt strip_tac >> gvs[] >> irule peak_stmt_decode_from_expr >>
  simp[peak_stage_abi_decode_helpers, peak_stage_abi_decode] >>
  irule extend_pointer_outputs_from_copy >>
  simp[extend_emit_abi_decode, compile_abi_arg_ptr_guard_def, extend_copy_outputs_bind]
QED

Triviality peak_stage_register_abi_arg:
  (opc = CALLDATALOAD \/ opc = DLOAD) ==>
  peak_expr_stage t p (compile_register_abi_arg ce name prim dyn info bytes off opc hi adj)
Proof
  strip_tac >> gvs[compile_register_abi_arg_def] >>
  peak_stage_tac [peak_stage_context_base, peak_stage_abi_decode_helpers, peak_stage_abi_decode]
QED

Theorem peak_stmt_decode_register_abi_arg[simp]:
  (opc = CALLDATALOAD \/ opc = DLOAD) ==>
  peak_stmt_decode reserved t p (compile_register_abi_arg ce name prim dyn info bytes off opc hi adj)
Proof
  strip_tac >> gvs[compile_register_abi_arg_def] >> peak_decode_tac []
QED

Triviality peak_scope_declaration:
  compile_state_ok a /\ shape_base_state a /\ cenv_shape_mode_ok F a ce /\
  declare_stmt_local ce stmt a = (ce',b) ==>
  peak_target_emit_step allowed a b /\
  EVERY (\i. i.inst_opcode <> SETFMP) (added_insts a b) /\
  a.cs_next_var <= b.cs_next_var /\
  shape_base_state b /\ cenv_shape_mode_ok F b ce' /\
  ce'.ce_ctor_exit_label = ce.ce_ctor_exit_label
Proof
  strip_tac >>
  `peak_expr_stage allowed {} (declare_stmt_local ce stmt)` by
    (Cases_on `stmt` >> simp[declare_stmt_local_def, declare_local_def] >> peak_stage_tac []) >>
  fs[peak_expr_stage_def, peak_expr_step_def] >>
  qpat_x_assum `!a. compile_state_ok a ==> _` (qspec_then `a` mp_tac) >> simp[] >>
  `ce'.ce_ctor_exit_label = ce.ce_ctor_exit_label` by
    metis_tac[cj 2 peak_stmt_declaration_fields, pairTheory.FST] >>
  mp_tac (Q.SPECL [`F`,`ce`,`stmt`]
    (Q.INST [`static` |-> `F`] declare_stmt_local_shape_mode)) >>
  simp[shape_mode_step_def, shape_state_def, shape_mode_extends_def] >>
  disch_then (qspecl_then [`a`,`ce'`,`b`] mp_tac) >> simp[]
QED

Theorem peak_stmt_false_roots:
  (!s. ~supported_stmt_expr_exists (\x. F) s) /\
  (!ss. ~supported_stmts_expr_exists (\x. F) ss)
Proof
  `(!p t. p = (\x. F) ==> ~supported_assignment_exists p t) /\
   (!p ts. p = (\x. F) ==> ~supported_assignments_exists p ts)` by
    (ho_match_mp_tac supported_assignment_exists_ind >>
     rw[supported_assignment_exists_def, supported_exists_false]) >>
  `!opt. ~supported_opt_exists (\x. F) opt` by
    (Cases >> simp[supported_expr_exists_def, supported_exists_false]) >>
  `!it. ~supported_iterator_exists (\x. F) it` by
    (Cases >> simp[supported_iterator_exists_def, supported_exists_false]) >>
  `!r. ~supported_assert_exists (\x. F) r` by
    (Cases >> simp[supported_assert_exists_def, supported_exists_false, EXISTS_MEM]) >>
  `!r. ~supported_raise_exists (\x. F) r` by
    (Cases >> simp[supported_raise_exists_def, supported_exists_false, EXISTS_MEM]) >>
  `(!p s. p = (\x. F) ==> ~supported_stmt_expr_exists p s) /\
   (!p ss. p = (\x. F) ==> ~supported_stmts_expr_exists p ss)` by
    (ho_match_mp_tac supported_stmt_expr_exists_ind >>
     rw[supported_stmt_expr_exists_def, supported_exists_false]) >>
  simp[]
QED

Triviality peak_stmt_shape_after:
  shape_base_state a /\ cenv_shape_mode_ok F a ce /\ loop_ctx_shape_ok lc /\
  compile_stmt ce lc ty stmt a = (x,b) ==>
  a.cs_next_var <= b.cs_next_var /\ shape_base_state b /\ cenv_shape_mode_ok F b ce
Proof
  strip_tac >>
  mp_tac (cj 1 (Q.INST [`static` |-> `F`] compile_stmt_shape_mode)) >>
  disch_then (qspecl_then [`ce`,`lc`,`ty`,`stmt`] mp_tac) >>
  `expr_shape_root_mode F = (\e. F)` by simp[FUN_EQ_THM, expr_shape_root_mode_def] >>
  simp[peak_stmt_false_roots, supported_exists_false, shape_mode_step_def, shape_state_def] >>
  strip_tac >>
  Cases_on `x` >>
  qpat_x_assum `!st st'. compile_stmt _ _ _ _ st = _ /\ _ ==> _`
    (qspecl_then [`a`, `b`] mp_tac) >> simp[] >> strip_tac >>
  `shape_mode_stable F (\st. cenv_shape_mode_ok F st ce)` by
    simp[cenv_shape_ok_stable_mode] >>
  conj_tac >- fs[shape_mode_extends_def] >>
  fs[shape_mode_stable_def] >> metis_tac[]
QED

Triviality peak_scope_compile_stmt_atomic:
  peak_expr_stage (peak_stmt_targets ce lc) {} (compile_stmt ce lc ty stmt) /\
  compile_state_ok a /\ shape_base_state a /\ cenv_shape_mode_ok F a ce /\
  loop_ctx_shape_ok lc ==>
  peak_scope_step (peak_stmt_targets ce lc) a
    (SND (compile_stmt ce lc ty stmt a))
Proof
  strip_tac >> Cases_on `compile_stmt ce lc ty stmt a` >>
  drule_all peak_stmt_shape_after >> strip_tac >>
  irule peak_scope_step_no_restore >>
  fs[peak_expr_stage_def, peak_expr_step_def] >>
  first_x_assum (qspec_then `a` mp_tac) >> simp[]
QED

Triviality peak_scope_prepend_expr:
  peak_expr_stage t {} m /\
  shape_mode_step F internal compiler_label P m Q /\
  (!x b. compile_state_ok b /\ shape_base_state b /\ Q x b ==>
    peak_scope_step t b (SND (f x b))) /\
  compile_state_ok a /\ shape_base_state a /\ P a ==>
  peak_scope_step t a (SND (comp_bind m f a))
Proof
  strip_tac >> Cases_on `m a` >> rename1 `m a = (x,b)` >>
  fs[shape_mode_step_def, shape_state_def, peak_expr_stage_def] >>
  qpat_x_assum `!a'. compile_state_ok a' ==> peak_expr_step _ _ a' _`
    (qspec_then `a` mp_tac) >> simp[peak_expr_step_def] >>
  strip_tac >>
  `shape_mode_extends F internal compiler_label a b /\ shape_base_state b /\ Q x b`
    by metis_tac[] >>
  `compile_state_ok b` by fs[peak_target_emit_step_def] >>
  `a.cs_next_var <= b.cs_next_var` by fs[shape_mode_extends_def] >>
  simp[comp_bind_def] >>
  irule peak_scope_step_prepend_no_restore >> qexists_tac `b` >> simp[]
QED

fun scope_prepend inst (asl,goal) =
  irule (Q.INST inst (PART_MATCH (snd o dest_imp) peak_scope_prepend_expr goal))
    (asl,goal);

Triviality peak_scope_emit_invalid:
  compile_state_ok a ==>
  peak_scope_step t a (SND (emit_void INVALID [] a))
Proof
  strip_tac >> irule peak_scope_step_no_restore >>
  `peak_expr_stage t {} (emit_void INVALID [])` by
    simp[peak_expr_stage_emit, peak_extend_window_targets_mk_inst] >>
  fs[peak_expr_stage_def, peak_expr_step_def] >>
  first_x_assum (qspec_then `a` mp_tac) >> simp[] >>
  simp[emit_void_def, emit_def, fresh_id_def, comp_bind_def]
QED

Triviality peak_scope_compile_extend:
  compile_state_ok a /\ shape_base_state a /\ cenv_shape_mode_ok F a ce ==>
  peak_scope_step (peak_stmt_targets ce lc) a
    (SND (compile_stmt ce lc ty (Extend bt e) a))
Proof
  strip_tac >>
  `!op. shape_mode_stable F (\st. plain_operand st op)` by
    (gen_tac >> mp_tac (Q.INST [`static` |-> `F`]
       (Q.SPEC `[op]` shape_stable_plain_operands_mode)) >> simp[]) >>
  `expr_shape_root_mode F = (\e. F)` by simp[FUN_EQ_THM, expr_shape_root_mode_def] >>
  simp[Once compile_stmt_def] >>
  scope_prepend [
    `internal` |-> `IS_SOME ce.ce_return_pc`,
    `P` |-> `\st. cenv_shape_mode_ok F st ce`,
    `Q` |-> `\ref st. cenv_shape_mode_ok F st ce /\
       plain_operand st (FST (FST ref)) /\
       EVERY (plain_operand st) (FLAT (MAP (\(base,idx,_). [base;idx]) (SND ref)))`] >>
  simp[peak_stage_target_ref, peak_stage_compile_expr] >> conj_tac
  >~ [`shape_mode_step _ _ _ _ _ _`] >-
     (irule shape_step_conseq_mode >>
      irule_at Any shape_step_frame_mode >> irule_at Any compile_target_reference_cfn_shape_mode >>
      qexists_tac `\st. cenv_shape_mode_ok F st ce` >>
      simp[cenv_shape_ok_stable_mode,
           cj 1 compile_expr_shape_mode, supported_exists_false]) >>
  gen_tac >> PairCases_on `x` >> gen_tac >>
  simp[LET_THM] >> strip_tac >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp[peak_scope_emit_invalid]) >>
  rename1 `compile_extend_array ce dst loc elem cap src` >>
  rename1 `EVERY (plain_operand b) (FLAT (MAP _ ancestors))` >>
  qabbrev_tac `args = FLAT (MAP (\(base,idx,_). [base;idx]) ancestors)` >>
  fs[] >>
  scope_prepend [
    `internal` |-> `IS_SOME ce.ce_return_pc`,
    `P` |-> `\st. cenv_shape_mode_ok F st ce /\ plain_operand st dst /\
                   EVERY (plain_operand st) args`,
    `Q` |-> `\vv st. cenv_shape_mode_ok F st ce /\ plain_operand st dst /\
                    EVERY (plain_operand st) args /\ value_shape_ok st vv`] >>
  simp[peak_stage_compile_expr, peak_expr_stage_lift] >> qexists_tac `args` >> simp[] >> conj_tac
  >>~- ([`shape_mode_step _ _ _ _ _ _`],
     (irule shape_step_conseq_mode >>
      irule_at Any shape_step_frame_mode >> irule_at Any (cj 1 compile_expr_shape_mode) >>
      qexists_tac `\st. cenv_shape_mode_ok F st ce /\ plain_operand st dst /\
                        EVERY (plain_operand st) args` >>
      simp[cenv_shape_ok_stable_mode, shape_stable_conj_mode,
           shape_stable_plain_operands_mode, supported_exists_false])) >>
  rpt gen_tac >> strip_tac >> simp[comp_ignore_bind_def] >>
  rename1 `compile_extend_array ce dst loc elem cap src vv` >>
  scope_prepend [
    `internal` |-> `IS_SOME ce.ce_return_pc`,
    `P` |-> `\st. cenv_shape_mode_ok F st ce /\ plain_operand st dst /\
                   EVERY (plain_operand st) args /\ value_shape_ok st vv`,
    `Q` |-> `\u st. cenv_shape_mode_ok F st ce /\ plain_operand st dst /\ value_shape_ok st vv`] >>
  simp[] >>
  (conj_tac
   >- (rpt strip_tac >>
       irule peak_scope_step_widen >> qexists_tac `{}` >> simp[peak_scope_step_extend_array])
   >- (qexists_tac `args` >> simp[] >>
       FIRST [irule shape_step_return_mode >> simp[],
         irule shape_step_conseq_mode >> irule_at Any compile_recheck_target_shape_mode >>
         qexists_tac `\st. cenv_shape_mode_ok F st ce /\ plain_operand st dst /\ value_shape_ok st vv` >>
         simp[Abbr `args`, cenv_shape_ok_stable_mode, value_shape_ok_stable_mode,
              shape_stable_conj_mode]]))
QED

Triviality peak_scope_compile_stmts_cons:
  (!ce' cs. ce'.ce_ctor_exit_label = ce.ce_ctor_exit_label /\
      compile_state_ok cs /\ shape_base_state cs /\ cenv_shape_mode_ok F cs ce' ==>
      peak_scope_step (peak_stmt_targets ce lc) cs
        (SND (compile_stmt ce' lc ty stmt cs))) /\
  (!ce' cs. ce'.ce_ctor_exit_label = ce.ce_ctor_exit_label /\
      compile_state_ok cs /\ shape_base_state cs /\ cenv_shape_mode_ok F cs ce' ==>
      peak_scope_step (peak_stmt_targets ce lc) cs
        (SND (compile_stmts ce' lc ty stmts cs))) /\
  compile_state_ok a /\ shape_base_state a /\ cenv_shape_mode_ok F a ce /\
  loop_ctx_shape_ok lc ==>
  peak_scope_step (peak_stmt_targets ce lc) a
    (SND (compile_stmts ce lc ty (stmt::stmts) a))
Proof
  strip_tac >> simp[Once compile_stmt_def, comp_get_def, comp_bind_def] >>
  Cases_on `block_is_terminated a` >>
  simp[comp_return_def, peak_scope_step_no_restore, peak_target_refl,
       added_insts_def, DROP_LENGTH_NIL] >>
  Cases_on `declare_stmt_local ce stmt a` >>
  rename1 `declare_stmt_local ce stmt a = (ce',b)` >>
  Cases_on `compile_stmt ce' lc ty stmt b` >>
  rename1 `compile_stmt ce' lc ty stmt b = (x,c)` >>
  Cases_on `compile_stmts ce' lc ty stmts c` >>
  rename1 `compile_stmts ce' lc ty stmts c = (y,d)` >>
  simp[comp_ignore_bind_def, comp_bind_def] >>
  drule_all (Q.INST [`allowed` |-> `peak_stmt_targets ce lc`] peak_scope_declaration) >>
  disch_then (qspec_then `lc` strip_assume_tac) >>
  `compile_state_ok b` by fs[peak_target_emit_step_def] >>
  `peak_scope_step (peak_stmt_targets ce lc) b c` by metis_tac[pairTheory.SND] >>
  `compile_state_ok c` by fs[peak_scope_step_def, peak_target_emit_step_def] >>
  drule_all peak_stmt_shape_after >> strip_tac >>
  `peak_scope_step (peak_stmt_targets ce lc) c d` by metis_tac[pairTheory.SND] >>
  irule peak_scope_step_prepend_no_restore >> qexists_tac `b` >> simp[] >>
  irule peak_scope_step_append_avoiding >> qexists_tac `c` >> simp[] >>
  metis_tac[compile_stmts_avoids_scoped_operand]
QED

Definition peak_scope_program_def[local]:
  peak_scope_program t p P m <=>
    !a. compile_state_ok a /\ shape_base_state a /\ P a /\
        (!l. l IN p ==> label_external a l) ==>
      peak_scope_step t a (SND (m a))
End

Triviality peak_scope_program_lift:
  t SUBSET u /\ peak_scope_program t {} P m ==> peak_scope_program u p P m
Proof
  simp[peak_scope_program_def] >> metis_tac[peak_scope_step_widen]
QED

Triviality peak_scope_program_prepend:
  peak_expr_stage t q m /\ q SUBSET p /\
  shape_mode_step F internal LP P m Q /\
  (!x. peak_scope_program t (p DIFF q) (Q x) (f x)) ==>
  peak_scope_program t p P (comp_bind m f)
Proof
  simp[peak_scope_program_def, peak_expr_stage_def, shape_mode_step_def, shape_state_def] >>
  rpt strip_tac >> Cases_on `m a` >> rename1 `m a = (x,b)` >>
  `peak_expr_step t q a b` by
    (qpat_x_assum `!a'. _ ==> peak_expr_step _ _ a' _`
       (qspec_then `a` mp_tac) >> simp[] >> fs[pred_setTheory.SUBSET_DEF]) >>
  `compile_state_ok b /\ (!l. l IN p DIFF q ==> label_external b l)` by
    (fs[pred_setTheory.IN_DIFF] >> metis_tac[peak_expr_step_ok, peak_expr_step_external]) >>
  `shape_mode_extends F internal LP a b /\ shape_base_state b /\ Q x b` by
    metis_tac[] >>
  `a.cs_next_var <= b.cs_next_var` by fs[shape_mode_extends_def] >>
  `peak_target_emit_step t a b /\ EVERY (\i. i.inst_opcode <> SETFMP) (added_insts a b)`
    by fs[peak_expr_step_def] >>
  simp[comp_bind_def] >>
  irule peak_scope_step_prepend_no_restore >> qexists_tac `b` >> simp[]
QED

Triviality peak_scope_program_fresh:
  shape_mode_stable F P /\
  (!l. l NOTIN p /\ compiler_label l ==>
    peak_scope_program (l INSERT t) (l INSERT p) P (f l)) ==>
  peak_scope_program t p P (comp_bind (fresh_label suffix) f)
Proof
  simp[peak_scope_program_def] >> rpt strip_tac >>
  Cases_on `fresh_label suffix a` >> rename1 `fresh_label suffix a = (l,b)` >>
  `peak_target_region_step (\chunk k. T) t {} a b /\ label_external b l /\
   l IN compiler_labels_future a.cs_next_label DIFF compiler_labels_future b.cs_next_label`
    by metis_tac[peak_stmt_fresh] >>
  `!k. k IN l INSERT p ==> label_external b k` by
    (simp[] >> metis_tac[peak_stmt_step_external, pred_setTheory.NOT_IN_EMPTY]) >>
  `l NOTIN p` by (fs[label_external_def] >> metis_tac[]) >>
  `compile_state_ok b` by metis_tac[peak_stmt_step_ok] >>
  `shape_base_state b /\ P b /\ compiler_label l` by
    (mp_tac (Q.SPECL [`F`, `compiler_label`, `P`, `suffix`]
       (Q.INST [`static` |-> `F`] shape_step_fresh_label_mode)) >>
     simp[shape_mode_step_def, shape_state_def] >> metis_tac[]) >>
  simp[comp_bind_def] >> irule peak_scope_step_fresh_label >>
  simp[] >> qexistsl_tac [`b`, `l`, `suffix`] >> simp[]
QED

Triviality peak_scope_program_expr:
  peak_expr_stage t p m /\ shape_mode_step F internal compiler_label P m Q ==>
  peak_scope_program t p P m
Proof
  simp[peak_scope_program_def, peak_expr_stage_def, shape_mode_step_def, shape_state_def] >>
  rpt strip_tac >> Cases_on `m a` >> rename1 `m a = (x,b)` >>
  `shape_mode_extends F internal compiler_label a b` by metis_tac[] >>
  `a.cs_next_var <= b.cs_next_var` by fs[shape_mode_extends_def] >>
  qpat_x_assum `!a. _ ==> peak_expr_step _ _ _ _` (qspec_then `a` mp_tac) >>
  simp[peak_expr_step_def, peak_scope_step_no_restore]
QED

Triviality peak_scope_program_stmts_bind:
  (peak_stmt_targets ce lc) SUBSET t /\
  shape_mode_stable F R /\ loop_ctx_shape_ok lc /\
  peak_scope_program (peak_stmt_targets ce lc) {} (\st. cenv_shape_mode_ok F st ce)
    (compile_stmts ce lc ty ss) /\
  peak_scope_program t p (\st. cenv_shape_mode_ok F st ce /\ R st) n /\
  (!a v. cenv_shape_mode_ok F a ce /\ R a /\ ~not_fresh_at a v ==>
         emit_avoids_operand v (K T) n) ==>
  peak_scope_program t p (\st. cenv_shape_mode_ok F st ce /\ R st)
    (comp_ignore_bind (compile_stmts ce lc ty ss) n)
Proof
  strip_tac >> simp[peak_scope_program_def] >> rpt strip_tac >>
  rename1 `compile_state_ok a` >>
  Cases_on `compile_stmts ce lc ty ss a` >> rename1 `compile_stmts ce lc ty ss a = (x,b)` >>
  `peak_stmt_stage (\chunk k. T) t {} (compile_stmts ce lc ty ss)` by
    (irule peak_stmt_stage_lift >> qexists_tac `peak_stmt_targets ce lc` >>
     simp[] >> mp_tac (Q.INST [`reserved` |-> `[]`, `stmts` |-> `ss`]
       peak_stmt_decode_stmts) >>
     simp[peak_stmt_decode_def]) >>
  `peak_target_region_step (\chunk k. T) t {} a b` by
    (qpat_assum `peak_stmt_stage _ _ _ _`
       (qspec_then `a` mp_tac o REWRITE_RULE [peak_stmt_stage_def]) >> simp[]) >>
  `compile_state_ok b /\ (!l. l IN p ==> label_external b l)` by
    metis_tac[peak_stmt_step_ok, peak_stmt_step_external, pred_setTheory.NOT_IN_EMPTY] >>
  `peak_scope_step t a b` by
    (drule_all peak_scope_program_lift >> simp[peak_scope_program_def] >>
     disch_then (qspecl_then [`{}`, `a`] mp_tac) >> simp[]) >>
  `expr_shape_root_mode F = (\e. F)` by simp[FUN_EQ_THM, expr_shape_root_mode_def] >>
  mp_tac (cj 2 (Q.INST [`static` |-> `F`] compile_stmt_shape_mode)) >>
  disch_then (qspecl_then [`ce`,`lc`,`ty`,`ss`] mp_tac) >>
  simp[peak_stmt_false_roots, shape_mode_step_def, shape_state_def] >>
  Cases_on `x` >>
  disch_then (qspecl_then [`a`,`b`] mp_tac) >> simp[] >> strip_tac >>
  `shape_mode_stable F (\st. cenv_shape_mode_ok F st ce /\ R st)` by
    simp[shape_stable_conj_mode, cenv_shape_ok_stable_mode] >>
  `cenv_shape_mode_ok F b ce /\ R b` by
    (qpat_x_assum `shape_mode_stable F (\st. _ /\ _)` mp_tac >>
     simp[shape_mode_stable_def] >> metis_tac[]) >>
  simp[comp_ignore_bind_def, comp_bind_def] >>
  irule peak_scope_step_append_avoiding >> qexists_tac `b` >>
  fs[peak_scope_program_def] >> rpt strip_tac >>
  `emit_avoids_operand v (K T) n` by metis_tac[] >>
  fs[emit_avoids_operand_def] >> Cases_on `n b` >> fs[] >> res_tac
QED

Triviality peak_scope_program_prepend_closed:
  peak_expr_stage t {} m /\ shape_mode_step F F compiler_label P m Q /\
  (!x. peak_scope_program t p (Q x) (f x)) ==>
  peak_scope_program t p P (comp_bind m f)
Proof
  strip_tac >> irule peak_scope_program_prepend >> qexistsl_tac [`compiler_label`, `Q`, `F`, `{}`] >> simp[]
QED

Triviality peak_scope_compiler_jump[simp]:
  compiler_label l ==> jump_label_ok l
Proof
  simp[jump_label_ok_def]
QED

Triviality peak_scope_program_block:
  jump_label_ok l /\ l IN t /\ l IN p /\ shape_mode_stable F P /\
  peak_scope_program t (p DELETE l) P n ==>
  peak_scope_program t p P (comp_ignore_bind (new_block l) n)
Proof
  strip_tac >> simp[comp_ignore_bind_def] >> irule peak_scope_program_prepend >>
  qexistsl_tac [`jump_label_ok`,`K P`,`F`,`{l}`] >>
  `p DIFF {l} = p DELETE l` by simp[pred_setTheory.EXTENSION] >>
  simp[peak_expr_stage_new_block, pred_setTheory.SUBSET_DEF, combinTheory.K_DEF] >>
  mp_tac (Q.SPECL [`F`,`jump_label_ok`,`P`,`l`]
    (Q.INST [`static` |-> `F`] shape_step_new_block_mode)) >>
  simp[ETA_AX]
QED

Triviality peak_scope_plain_stable:
  shape_mode_stable F (\st. plain_operand st operand)
Proof
  simp[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]
QED

Triviality peak_scope_program_jnz:
  y IN t /\ n IN t /\ jump_label_ok y /\ jump_label_ok n /\ y <> n /\
  shape_mode_stable F P /\ peak_scope_program t p P cont ==>
  peak_scope_program t p (\st. P st /\ plain_operand st op)
    (comp_ignore_bind (emit_inst JNZ [op; Label y; Label n] []) cont)
Proof
  strip_tac >> simp[comp_ignore_bind_def] >> irule peak_scope_program_prepend_closed >>
  simp[peak_expr_stage_emit, peak_extend_window_targets_mk_inst] >>
  qexists_tac `K P` >> simp[] >>
  irule shape_step_conseq_mode >> irule_at Any shape_step_emit_inst_guarded_mode >>
  qexistsl_tac [`\st. P st /\ plain_operand st op`,`compiler_label`] >>
  simp[shape_stable_conj_mode, peak_scope_plain_stable, label_or_plain_def,
       stackPlanTypesTheory.is_label_operand_def,
       lowered_inst_mode_ok_def, mk_inst_def, unitShapeDefsTheory.raw_opcode_ok_def,
       unitShapeDefsTheory.inst_shape_ok_def, inst_jump_labels_ok_def, jump_label_ok_def,
       is_terminator_def, unitShapeDefsTheory.is_read0_opcode_def,
       unitShapeDefsTheory.label_positions_ok_def, unitShapeDefsTheory.operand_case_not_label,
       is_param_opcode_def] >>
  rpt strip_tac >> Cases_on `op` >>
  gvs[plain_operand_def, stackPlanTypesTheory.is_label_operand_def, jump_label_ok_def]
QED

Triviality peak_scope_jmp_if_open:
  l IN t /\ compiler_label l /\ shape_mode_stable F P ==>
  peak_expr_stage t {} (emit_jmp_if_not_terminated l) /\
  shape_mode_step F F compiler_label P (emit_jmp_if_not_terminated l) (K P)
Proof
  strip_tac >> simp[emit_jmp_if_not_terminated_def] >> conj_tac
  >- (irule peak_expr_stage_bind >> simp[peak_expr_stage_vars] >> gen_tac >>
      IF_CASES_TAC >> simp[peak_expr_stage_refl, peak_expr_stage_emit,
        peak_extend_window_targets_mk_inst]) >>
  irule shape_step_bind_mode >> qexists_tac `K P` >> simp[] >> conj_tac
  >~ [`shape_mode_step _ _ _ _ comp_get _`] >-
     (irule shape_step_conseq_mode >>
      irule_at Any (Q.SPECL [`F`, `compiler_label`, `P`]
        (Q.INST [`static` |-> `F`] shape_step_comp_get_mode)) >>
      simp[] >> qexists_tac `P` >> simp[]) >>
  gen_tac >> IF_CASES_TAC >> simp[shape_step_return_mode, combinTheory.K_DEF] >>
  irule shape_step_conseq_mode >> irule_at Any shape_step_emit_inst_mode >>
  qexistsl_tac [`P`,`compiler_label`] >>
  simp[label_or_plain_def, stackPlanTypesTheory.is_label_operand_def,
       lowered_inst_mode_ok_def, mk_inst_def, unitShapeDefsTheory.raw_opcode_ok_def,
       unitShapeDefsTheory.inst_shape_ok_def, inst_jump_labels_ok_def, jump_label_ok_def,
       is_terminator_def, unitShapeDefsTheory.is_read0_opcode_def,
       unitShapeDefsTheory.label_positions_ok_def, is_param_opcode_def]
QED

Triviality peak_scope_program_jmp_if_open:
  l IN t /\ compiler_label l /\ shape_mode_stable F P /\
  peak_scope_program t p P n ==>
  peak_scope_program t p P (comp_ignore_bind (emit_jmp_if_not_terminated l) n)
Proof
  strip_tac >> drule_all peak_scope_jmp_if_open >> strip_tac >>
  simp[comp_ignore_bind_def] >> irule peak_scope_program_prepend_closed >>
  simp[] >> qexists_tac `K P` >> simp[]
QED

Triviality peak_scope_program_get:
  (!x. peak_scope_program t p P (f x)) ==>
  peak_scope_program t p P (comp_bind comp_get f)
Proof
  simp[peak_scope_program_def, comp_bind_def, comp_get_def]
QED

Triviality peak_scope_program_return:
  peak_scope_program t p P (comp_return x)
Proof
  rw[peak_scope_program_def] >>
  irule peak_scope_step_no_restore >>
  simp[comp_return_def, peak_target_refl, added_insts_def, DROP_LENGTH_NIL]
QED

val peak_scope_program_branches =
  SIMP_RULE (srw_ss()) [shape_mode_stable_def, combinTheory.K_DEF]
    (Q.INST [`R` |-> `K T`] peak_scope_program_stmts_bind);

Triviality scope_result_ignored:
  (\x:'a. T) = K T
Proof
  simp[FUN_EQ_THM]
QED

fun avoid_scope_tac rules =
  PURE_REWRITE_TAC [scope_result_ignored, comp_ignore_bind_def, emit_jmp_if_not_terminated_def] >>
  rpt (FIRST [irule (Q.INST [`P` |-> `K T`] emit_avoids_operand_bind) >>
              simp[comp_ignore_bind_def],
    conj_tac, gen_tac, IF_CASES_TAC, CHANGED_TAC (simp rules)]);

Triviality peak_scope_compile_if:
  loop_ctx_shape_ok lc /\
  peak_scope_program (peak_stmt_targets ce lc) {} (\st. cenv_shape_mode_ok F st ce)
    (compile_stmts ce lc ty yes) /\
  peak_scope_program (peak_stmt_targets ce lc) {} (\st. cenv_shape_mode_ok F st ce)
    (compile_stmts ce lc ty no) ==>
  peak_scope_program (peak_stmt_targets ce lc) {} (\st. cenv_shape_mode_ok F st ce)
    (compile_stmt ce lc ty (If e yes no))
Proof
  strip_tac >> simp[Once compile_stmt_def, fragFuelTheory.comp_bind_return] >>
  irule peak_scope_program_prepend_closed >>
  simp[peak_stage_lower_value, peak_stage_compile_expr] >>
  qexists_tac `\c st. cenv_shape_mode_ok F st ce /\ plain_operand st c` >>
  conj_tac
  >~ [`shape_mode_step _ _ _ _ _ _`] >-
    (`expr_shape_root_mode F = (\x. F)` by simp[FUN_EQ_THM, expr_shape_root_mode_def] >>
     irule shape_step_conseq_mode >> irule_at Any lower_value_callback_shape_mode >>
     qexists_tac `\st. cenv_shape_mode_ok F st ce` >>
     simp[cj 1 compile_expr_shape_mode, cenv_shape_ok_stable_mode, supported_exists_false]) >>
  gen_tac >> BETA_TAC >>
  ntac 3 (irule peak_scope_program_fresh >>
    simp[shape_stable_conj_mode, cenv_shape_ok_stable_mode, peak_scope_plain_stable] >>
    gen_tac >> strip_tac >> BETA_TAC) >>
  ho_match_mp_tac peak_scope_program_jnz >>
  fs[cenv_shape_ok_stable_mode, pred_setTheory.NOT_IN_EMPTY, jump_label_ok_def] >>
  irule peak_scope_program_block >>
  fs[cenv_shape_ok_stable_mode, pred_setTheory.DELETE_INSERT, jump_label_ok_def] >>
  irule peak_scope_program_branches >>
  simp[pred_setTheory.SUBSET_DEF] >> conj_tac
  >- (rpt strip_tac >> drule_all cenv_shape_mode_avoids_operand >> strip_tac >>
     avoid_scope_tac [cj 2 emit_avoids_operand_stmts]) >>
  irule peak_scope_program_get >> gen_tac >> BETA_TAC >>
  irule peak_scope_program_jmp_if_open >> simp[cenv_shape_ok_stable_mode] >>
  irule peak_scope_program_block >>
  fs[cenv_shape_ok_stable_mode, pred_setTheory.DELETE_INSERT, jump_label_ok_def] >>
  irule peak_scope_program_branches >>
  simp[pred_setTheory.SUBSET_DEF] >> conj_tac
  >- (rpt strip_tac >> avoid_scope_tac []) >>
  irule peak_scope_program_get >> gen_tac >> BETA_TAC >>
  irule peak_scope_program_jmp_if_open >> simp[cenv_shape_ok_stable_mode] >>
  IF_CASES_TAC >> simp[peak_scope_program_return] >>
  irule peak_scope_program_block >> simp[cenv_shape_ok_stable_mode, peak_scope_program_return]
QED

Triviality peak_scope_stage_location:
  peak_expr_stage t p
    (emit_op (case loc of LocStorage => SLOAD | LocTransient => TLOAD | _ => MLOAD) [src]) /\
  peak_expr_stage t p
    (emit_void (case loc of LocStorage => SSTORE | LocTransient => TSTORE | _ => MSTORE) [dst;src])
Proof
  Cases_on `loc` >> simp[peak_expr_stage_emit, peak_extend_window_targets_mk_inst]
QED

val peak_scope_atomic_tac = peak_stage_tac [peak_stmt_targets_def,
  peak_stage_compile_expr, peak_stage_lower_value, peak_stage_unwrap, peak_stage_binop,
  peak_stage_ext_args, peak_stage_abi_encode, peak_stage_abi_payload,
  peak_stage_target_ref, peak_expr_stage_tuple_unpack, peak_expr_stage_empty_slots,
  MATCH_MP peak_expr_stage_lift peak_stage_compile_expr, peak_scope_stage_location,
  cj 4 peak_stage_addr_base, emit_local_alloca_def];

Triviality peak_scope_compile_stmts_from_loops:
  (!ce lc ty id fty iter bound body.
    (!env brk cont. env.ce_ctor_exit_label = ce.ce_ctor_exit_label /\
       loop_ctx_shape_ok (InLoop brk cont) ==>
       peak_scope_program (peak_stmt_targets env (InLoop brk cont)) {}
         (\st. cenv_shape_mode_ok F st env)
         (compile_stmts env (InLoop brk cont) ty body)) ==>
    peak_scope_program (peak_stmt_targets ce lc) {}
      (\st. cenv_shape_mode_ok F st ce) (compile_stmt ce lc ty (For id fty iter bound body))) ==>
  (!ce lc ty s. loop_ctx_shape_ok lc ==>
    peak_scope_program (peak_stmt_targets ce lc) {} (\st. cenv_shape_mode_ok F st ce)
      (compile_stmt ce lc ty s)) /\
  (!ce lc ty ss. loop_ctx_shape_ok lc ==>
    peak_scope_program (peak_stmt_targets ce lc) {} (\st. cenv_shape_mode_ok F st ce)
      (compile_stmts ce lc ty ss))
Proof
  strip_tac >> ho_match_mp_tac compile_stmt_ind >> rpt conj_tac >> rpt gen_tac >> rpt strip_tac
  >~ [`compile_stmt _ _ _ (If _ _ _)`] >-
    (irule peak_scope_compile_if >> simp[])
  >~ [`compile_stmt _ _ _ (For _ _ (Range _ _) _ _)`] >-
    (first_x_assum irule >> simp[])
  >~ [`compile_stmt _ _ _ (For _ _ (Array _) _ _)`] >-
    (first_x_assum irule >> simp[])
  >~ [`compile_stmts _ _ _ (_::_)`] >- suspend "cons"
  >~ [`compile_stmts _ _ _ []`] >-
    simp[Once compile_stmt_def, peak_scope_program_return]
  >~ [`compile_stmt _ _ _ (Extend _ _)`] >-
    simp[peak_scope_program_def, peak_scope_compile_extend]
  >~ [`compile_stmt _ _ _ (AugAssign _ _ _ _)`] >- suspend "aug"
  >~ [`compile_stmt _ _ _ (Return (SOME _))`] >- suspend "return_value"
  >> simp[peak_scope_program_def] >> rpt strip_tac >>
  irule peak_scope_compile_stmt_atomic >> simp[] >>
  POP_ASSUM_LIST (K ALL_TAC) >>
  simp[Once compile_stmt_def, fragFuelTheory.comp_bind_return, SF ETA_ss]
  >>> SPLIT_LT 14 (ALL_LT, ALLGOALS peak_scope_atomic_tac)
  >>> SPLIT_LT 13 (ALL_LT, SPLIT_LT 1 (ALLGOALS peak_scope_atomic_tac, ALL_LT))
  >>> SPLIT_LT 12 (ALL_LT, SPLIT_LT 1 (ALLGOALS peak_scope_atomic_tac, ALL_LT))
  >>> SPLIT_LT 8 (ALL_LT, SPLIT_LT 4 (ALLGOALS peak_scope_atomic_tac, ALL_LT))
  >>> SPLIT_LT 4 (ALL_LT, SPLIT_LT 4 (ALLGOALS peak_scope_atomic_tac, ALL_LT))
  >>> SPLIT_LT 4 (ALLGOALS peak_scope_atomic_tac, ALL_LT)
QED

Resume peak_scope_compile_stmts_from_loops[aug]:
  simp[peak_scope_program_def] >> rpt strip_tac >>
  irule peak_scope_compile_stmt_atomic >> simp[] >>
  POP_ASSUM_LIST (K ALL_TAC) >>
  simp[Once compile_stmt_def, fragFuelTheory.comp_bind_return] >>
  irule peak_expr_stage_bind >> simp[] >> gen_tac >> BETA_TAC >>
  PairCases_on `x` >> simp[] >> Cases_on `x1` >> simp[]
  >- simp[peak_expr_stage_emit, peak_extend_window_targets_mk_inst] >>
  rename1 `x = LocCode` >> Cases_on `x` >> simp[] >>
  peak_stage_tac [peak_stage_lower_value, peak_stage_compile_expr, peak_stage_binop,
    peak_stage_context_base]
QED

Resume peak_scope_compile_stmts_from_loops[return_value]:
  simp[peak_scope_program_def] >> rpt strip_tac >>
  irule peak_scope_compile_stmt_atomic >> simp[] >>
  POP_ASSUM_LIST (K ALL_TAC) >>
  simp[Once compile_stmt_def, fragFuelTheory.comp_bind_return, SF ETA_ss] >>
  irule peak_expr_stage_bind >> simp[peak_stage_lower_value, peak_stage_compile_expr] >>
  gen_tac >> Cases_on `ce.ce_return_pc` >> simp[]
  >- suspend "external_return" >>
  rename1 `ce.ce_return_pc = SOME loc` >> Cases_on `loc` >> simp[]
  >- peak_stage_tac []
  >- suspend "external_return"
  >- suspend "external_return"
  >- suspend "external_return"
  >> peak_stage_tac []
QED

Resume peak_scope_compile_stmts_from_loops[external_return]:
  markerLib.RESUME_TAC >>
  (irule peak_expr_stage_bind >> conj_tac
   >- (gen_tac >> Cases_on `ce.ce_raw_return` >> simp[] >> peak_stage_tac []) >>
   IF_CASES_TAC >> simp[] >> peak_stage_tac [])
QED

Resume peak_scope_compile_stmts_from_loops[cons]:
  simp[peak_scope_program_def] >> rpt strip_tac >>
  Cases_on `block_is_terminated st`
  >- (simp[Once compile_stmt_def, comp_get_def, comp_bind_def, comp_return_def] >>
      irule peak_scope_step_no_restore >> simp[peak_target_refl, added_insts_def, DROP_LENGTH_NIL]) >>
  irule peak_scope_compile_stmts_cons >> simp[] >>
  rpt strip_tac >>
  `peak_stmt_targets ce' lc = peak_stmt_targets ce lc` by
    (Cases_on `lc` >> simp[peak_stmt_targets_def]) >>
  fs[peak_scope_program_def] >> metis_tac[]
QED

Finalise peak_scope_compile_stmts_from_loops[local]

Triviality peak_scope_program_weaken_pre:
  peak_scope_program t p P m /\ (!a. Q a ==> P a) ==>
  peak_scope_program t p Q m
Proof
  simp[peak_scope_program_def] >> metis_tac[]
QED

val peak_scope_plain_lit = SIMP_CONV (srw_ss())
  [plain_operand_def, stackPlanTypesTheory.is_label_operand_def]
  ``plain_operand st (Lit w)``;

val peak_scope_emit_rules = [label_or_plain_def, peak_scope_plain_lit,
  stackPlanTypesTheory.is_label_operand_def, lowered_inst_mode_ok_def, mk_inst_def,
  unitShapeDefsTheory.raw_opcode_ok_def, unitShapeDefsTheory.inst_shape_ok_def,
  inst_jump_labels_ok_def, jump_label_ok_def, is_terminator_def,
  unitShapeDefsTheory.is_read0_opcode_def, unitShapeDefsTheory.label_positions_ok_def,
  unitShapeDefsTheory.operand_case_not_label, is_param_opcode_def];

Triviality peak_scope_program_jmp:
  l IN t /\ compiler_label l /\ shape_mode_stable F P /\
  peak_scope_program t p P n ==>
  peak_scope_program t p P (comp_ignore_bind (emit_inst JMP [Label l] []) n)
Proof
  strip_tac >> simp[comp_ignore_bind_def] >> irule peak_scope_program_prepend_closed >>
  simp[peak_expr_stage_emit, peak_extend_window_targets_mk_inst] >>
  qexists_tac `K P` >> simp[combinTheory.K_DEF, ETA_AX] >>
  irule (SIMP_RULE bool_ss [ETA_AX] shape_step_emit_inst_under_mode) >>
  simp peak_scope_emit_rules
QED

Triviality peak_scope_program_op:
  shape_mode_stable F P /\ ~MEM opc [GAS; RETPC_PARAM; RET; CALL; STATICCALL] /\
  (!st id outs. P st ==> lowered_inst_mode_ok F F (mk_inst id opc ops outs)) /\
  opc <> SETFMP /\ EVERY (\l. l IN t) (extend_window_targets (mk_inst 0 opc ops [])) /\
  (!st. P st ==> EVERY (plain_operand st) ops) /\
  (!op. peak_scope_program t p (\st. P st /\ plain_operand st op) (f op)) ==>
  peak_scope_program t p P (comp_bind (emit_op opc ops) f)
Proof
  strip_tac >> irule peak_scope_program_prepend_closed >>
  simp[peak_expr_stage_emit] >>
  qexists_tac `\op st. P st /\ plain_operand st op` >> simp[] >>
  irule shape_step_conseq_mode >> irule_at Any shape_step_emit_op_plain_mode >>
  qexists_tac `P` >> simp[] >> metis_tac[]
QED

Triviality peak_scope_program_inst:
  shape_mode_stable F P /\ ~MEM opc [GAS; RETPC_PARAM; RET; CALL; STATICCALL] /\
  (!st id. P st ==> lowered_inst_mode_ok F F (mk_inst id opc ops outs)) /\
  opc <> SETFMP /\ EVERY (\l. l IN t) (extend_window_targets (mk_inst 0 opc ops [])) /\
  (!st. P st ==> EVERY (label_or_plain st) ops /\ EVERY (plain_operand st) (MAP Var outs)) /\
  peak_scope_program t p P n ==>
  peak_scope_program t p P (comp_ignore_bind (emit_inst opc ops outs) n)
Proof
  simp[comp_ignore_bind_def] >> strip_tac >> irule peak_scope_program_prepend_closed >>
  simp[peak_expr_stage_emit] >> qexists_tac `K P` >>
  simp[combinTheory.K_DEF] >>
  irule shape_step_conseq_mode >> irule_at Any shape_step_emit_inst_guarded_framed_mode >>
  qexists_tac `P` >> simp[ETA_AX] >> metis_tac[]
QED

Triviality peak_scope_program_fresh_var:
  shape_mode_stable F P /\
  (!v. peak_scope_program t p (\st. P st /\ plain_operand st (Var v)) (f v)) ==>
  peak_scope_program t p P (comp_bind fresh_var f)
Proof
  strip_tac >> irule peak_scope_program_prepend_closed >>
  irule_at Any (Q.SPECL [`F`, `compiler_label`, `P`]
    (Q.INST [`static` |-> `F`] shape_step_fresh_var_mode)) >>
  simp[peak_expr_stage_vars, ETA_AX]
QED

Triviality peak_scope_loop_tail:
  cond_lbl IN t /\ incr_lbl IN t /\ exit_lbl IN t /\
  compiler_label cond_lbl /\ compiler_label incr_lbl /\ compiler_label exit_lbl /\
  incr_lbl IN p /\ exit_lbl IN p /\ incr_lbl <> exit_lbl /\
  peak_stmt_targets env (InLoop exit_lbl incr_lbl) SUBSET t /\
  peak_scope_program (peak_stmt_targets env (InLoop exit_lbl incr_lbl)) {}
    (\st. cenv_shape_mode_ok F st env)
    (compile_stmts env (InLoop exit_lbl incr_lbl) ty ss) ==>
  peak_scope_program t p
    (\st. cenv_shape_mode_ok F st env /\ plain_operand st (Var ctr))
    (do compile_stmts env (InLoop exit_lbl incr_lbl) ty ss;
        emit_jmp_if_not_terminated incr_lbl;
        new_block incr_lbl;
        v <- emit_op ADD [Var ctr; Lit 1w];
        emit_inst ASSIGN [v] [ctr];
        emit_inst JMP [Label cond_lbl] [];
        new_block exit_lbl;
        comp_return ()
     od)
Proof
  strip_tac >> irule (BETA_RULE (Q.INST [`R` |-> `\st. plain_operand st (Var ctr)`]
    peak_scope_program_stmts_bind)) >>
  simp[peak_scope_plain_stable, loop_ctx_shape_ok_def, jump_label_ok_def] >>
  conj_tac >-
   (rpt strip_tac >> fs[plain_operand_def, stackPlanTypesTheory.is_label_operand_def] >>
    `ctr <> v` by (strip_tac >> gvs[]) >>
    PURE_REWRITE_TAC [comp_ignore_bind_def, emit_jmp_if_not_terminated_def] >>
    irule emit_avoids_operand_bind >>
    qexists_tac `K T` >> simp[scope_result_ignored] >>
    reverse conj_tac
    >- avoid_scope_tac [] >>
    irule emit_avoids_operand_bind >> qexists_tac `K T` >> simp[] >>
    irule emit_avoids_operand_bind >> qexists_tac `\op. op <> Var v` >>
    simp[] >> rpt strip_tac >>
    rpt (irule emit_avoids_operand_bind >> qexists_tac `K T` >>
         simp[])) >>
  irule peak_scope_program_jmp_if_open >>
  simp[shape_stable_conj_mode, cenv_shape_ok_stable_mode, peak_scope_plain_stable] >>
  irule peak_scope_program_block >>
  simp[shape_stable_conj_mode, cenv_shape_ok_stable_mode, peak_scope_plain_stable] >>
  irule peak_scope_program_op >>
  simp([shape_stable_conj_mode, cenv_shape_ok_stable_mode, peak_scope_plain_stable,
        peak_extend_window_targets_mk_inst] @ peak_scope_emit_rules) >>
  gen_tac >> irule peak_scope_program_inst >>
  simp([shape_stable_conj_mode, cenv_shape_ok_stable_mode, peak_scope_plain_stable,
        peak_extend_window_targets_mk_inst] @ peak_scope_emit_rules) >>
  conj_tac >- simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def] >>
  irule peak_scope_program_jmp >>
  simp[shape_stable_conj_mode, cenv_shape_ok_stable_mode, peak_scope_plain_stable] >>
  irule peak_scope_program_block >>
  simp[shape_stable_conj_mode, cenv_shape_ok_stable_mode, peak_scope_plain_stable,
       peak_scope_program_return]
QED

Triviality peak_scope_lower_value_shape:
  shape_mode_stable F P /\
  (!st. P st ==> cenv_shape_mode_ok F st ce) ==>
  shape_mode_step F F compiler_label P (lower_value compile_expr ce ty e)
    (\op st. P st /\ plain_operand st op)
Proof
  strip_tac >>
  `expr_shape_root_mode F = (\x. F)` by simp[FUN_EQ_THM, expr_shape_root_mode_def] >>
  irule shape_step_frame_from_mode >> irule_at Any lower_value_callback_shape_mode >>
  qexistsl_tac [`P`,`\st. cenv_shape_mode_ok F st ce`] >>
  simp[cj 1 compile_expr_shape_mode, cenv_shape_ok_stable_mode, supported_exists_false]
QED

Triviality peak_scope_declare_local_shape:
  shape_mode_stable F R ==>
  shape_mode_step F F compiler_label
    (\st. R st /\ cenv_shape_mode_ok F st ce)
    (declare_local ce id fty)
    (\env st. R st /\ cenv_shape_mode_ok F st env /\
             env.ce_ctor_exit_label = ce.ce_ctor_exit_label)
Proof
  rw[shape_mode_step_def] >>
  mp_tac (Q.SPECL [`F`,`ce`,`id`,`fty`]
    (Q.INST [`static` |-> `F`] declare_local_shape_mode)) >>
  simp[shape_mode_step_def] >>
  disch_then drule_all >> strip_tac >>
  fs[shape_mode_stable_def] >> metis_tac[cj 1 peak_stmt_declaration_fields, pairTheory.FST]
QED

Triviality peak_scope_program_declare_local:
  shape_mode_stable F R /\
  (!env. env.ce_ctor_exit_label = ce.ce_ctor_exit_label ==>
    peak_scope_program t p (\st. R st /\ cenv_shape_mode_ok F st env) (f env)) ==>
  peak_scope_program t p (\st. R st /\ cenv_shape_mode_ok F st ce)
    (comp_bind (declare_local ce id fty) f)
Proof
  strip_tac >> irule peak_scope_program_prepend_closed >>
  conj_tac
  >- (simp[declare_local_def] >> IF_CASES_TAC >>
      simp[peak_expr_stage_refl] >> peak_stage_tac []) >>
  irule_at Any peak_scope_declare_local_shape >> simp[] >>
  fs[peak_scope_program_def] >> metis_tac[]
QED

Triviality peak_scope_program_local_alloca:
  shape_mode_stable F P /\ (!st. P st ==> cenv_shape_mode_ok F st env) /\
  peak_scope_program t p P n ==>
  peak_scope_program t p P (comp_ignore_bind (emit_local_alloca env id) n)
Proof
  strip_tac >> simp[comp_ignore_bind_def] >> irule peak_scope_program_prepend_closed >>
  conj_tac >- (simp[emit_local_alloca_def] >> peak_stage_tac []) >>
  qexists_tac `K P` >> simp[combinTheory.K_DEF] >>
  irule shape_step_frame_from_mode >> irule_at Any emit_local_alloca_shape_mode >>
  qexists_tac `P` >> simp[]
QED

Triviality peak_scope_program_lower_value:
  shape_mode_stable F P /\ (!st. P st ==> cenv_shape_mode_ok F st ce) /\
  (!op. peak_scope_program t p (\st. P st /\ plain_operand st op) (f op)) ==>
  peak_scope_program t p P (comp_bind (lower_value compile_expr ce ty e) f)
Proof
  strip_tac >> irule peak_scope_program_prepend_closed >>
  simp[peak_stage_lower_value, peak_stage_compile_expr] >>
  irule_at Any peak_scope_lower_value_shape >> simp[]
QED

val peak_scope_stable_rules =
  [shape_stable_conj_mode, cenv_shape_ok_stable_mode, peak_scope_plain_stable];

fun peak_scope_fresh_tac n =
  ntac n (irule peak_scope_program_fresh >> simp peak_scope_stable_rules >>
    gen_tac >> strip_tac >> BETA_TAC);

Triviality peak_scope_range_body_store:
  shape_mode_stable F P /\
  (!st. P st ==> cenv_shape_mode_ok F st env /\ plain_operand st (Var ctr)) ==>
  shape_mode_step F F compiler_label P
    (case FLOOKUP env.ce_vars id of
       SOME (MemLoc offset _) => emit_void MSTORE [Lit (n2w offset); Var ctr]
     | SOME (PtrVar ptr_op _) => emit_void MSTORE [ptr_op; Var ctr]
     | _ => emit_void INVALID [])
    (K P)
Proof
  strip_tac >> Cases_on `FLOOKUP env.ce_vars id` >> simp[] >>
  TRY (rename1 `SOME loc` >> Cases_on `loc` >> simp[]) >>
  simp[combinTheory.K_DEF] >>
  irule shape_step_conseq_mode >> irule_at Any shape_step_emit_void_plain_mode >>
  qexists_tac `P` >>
  simp(ETA_AX :: plain_operand_def :: peak_scope_emit_rules) >>
  rpt strip_tac >>
  fs[cenv_shape_mode_ok_def, loc_shape_ok_def, plain_operand_def] >>
  res_tac >> fs[loc_shape_ok_def, plain_operand_def]
QED

Triviality peak_scope_compile_range:
  (!env brk cont. env.ce_ctor_exit_label = ce.ce_ctor_exit_label /\
       loop_ctx_shape_ok (InLoop brk cont) ==>
       peak_scope_program (peak_stmt_targets env (InLoop brk cont)) {}
         (\st. cenv_shape_mode_ok F st env)
         (compile_stmts env (InLoop brk cont) ty ss)) ==>
  peak_scope_program (peak_stmt_targets ce lc) {}
    (\st. cenv_shape_mode_ok F st ce)
    (compile_stmt ce lc ty (For id fty (Range lo hi) bound ss))
Proof
  strip_tac >> simp[Once compile_stmt_def] >>
  ntac 2 (irule peak_scope_program_lower_value >> simp peak_scope_stable_rules >>
    gen_tac >> BETA_TAC) >>
  rename1 `peak_scope_program _ _
    (\st. (cenv_shape_mode_ok _ st _ /\ plain_operand st start_op) /\
      plain_operand st end_op) _` >>
  qmatch_goalsub_abbrev_tac `peak_scope_program _ _ live (comp_bind _ _)` >>
  `shape_mode_stable F live` by simp (Abbr `live` :: peak_scope_stable_rules) >>
  irule peak_scope_program_prepend_closed >>
  conj_tac >-
    (Cases_on `lo` >> Cases_on `hi` >> simp[] >> peak_stage_tac []) >>
  qexists_tac `\r st. live st /\ plain_operand st r` >>
  simp[] >> conj_tac
  >~ [`shape_mode_step _ _ _ _ _ _`] >-
     (irule shape_step_frame_from_mode >>
      irule_at Any (SIMP_RULE (srw_ss()) [] range_rounds_shape_mode) >>
      qexists_tac `live` >> simp[Abbr `live`]) >>
  gen_tac >> BETA_TAC >> rename1 `emit_op ADD [start_op; rounds]` >>
  fs[Abbr `live`] >>
  qmatch_goalsub_abbrev_tac `peak_scope_program _ _ P (comp_bind (declare_local _ _ _) _)` >>
  irule peak_scope_program_weaken_pre >>
  irule_at Any (BETA_RULE (Q.INST [`R` |-> `\st. plain_operand st start_op /\
    plain_operand st end_op /\ plain_operand st rounds`] peak_scope_program_declare_local)) >>
  qexistsl_tac [`start_op`,`end_op`,`rounds`] >>
  simp (Abbr `P` :: peak_scope_stable_rules) >>
  rpt strip_tac >> BETA_TAC >>
  irule peak_scope_program_local_alloca >> simp peak_scope_stable_rules >>
  peak_scope_fresh_tac 5 >>
  irule peak_scope_program_jmp >> simp peak_scope_stable_rules >>
  irule peak_scope_program_block >> simp(jump_label_ok_def :: pred_setTheory.DELETE_INSERT :: peak_scope_stable_rules) >>
  irule peak_scope_program_fresh_var >> simp peak_scope_stable_rules >>
  gen_tac >> BETA_TAC >>
  irule peak_scope_program_inst >>
  simp (peak_extend_window_targets_mk_inst :: peak_scope_stable_rules @ peak_scope_emit_rules) >>
  conj_tac >- simp[plain_operand_def] >>
  suspend "checks"
QED

Resume peak_scope_compile_range[checks]:
  qmatch_goalsub_abbrev_tac `peak_scope_program _ _ live _` >>
  `shape_mode_stable F live` by simp (Abbr `live` :: peak_scope_stable_rules) >>
  PURE_REWRITE_TAC [comp_ignore_bind_def] >>
  irule peak_scope_program_prepend_closed >>
  conj_tac >-
    (Cases_on `lo` >> Cases_on `hi` >> simp[] >>
     peak_stage_tac [compile_range_bound_checks_def]) >>
  qexists_tac `\u st. live st` >>
  simp[] >> conj_tac
  >~ [`shape_mode_step _ _ _ _ _ _`] >-
    (irule shape_step_frame_from_mode >>
     irule_at Any (SIMP_RULE (srw_ss()) [] range_checks_shape_mode) >>
     qexists_tac `live` >>
     simp (Abbr `live` :: peak_scope_stable_rules)) >>
  PURE_REWRITE_TAC [GSYM comp_ignore_bind_def] >>
  suspend "body"
QED

Resume peak_scope_compile_range[body]:
  irule peak_scope_program_op >>
  simp (ETA_AX :: peak_extend_window_targets_mk_inst :: peak_scope_stable_rules @ peak_scope_emit_rules) >>
  conj_tac >-
    (Cases_on `rounds` >> Cases_on `start_op` >>
     simp[Abbr `live`, plain_operand_def, stackPlanTypesTheory.is_label_operand_def]) >>
  conj_tac >- simp[Abbr `live`] >>
  gen_tac >> rename1 `emit_op EQ [_; end_val]` >>
  irule peak_scope_program_jmp >> simp peak_scope_stable_rules >>
  irule peak_scope_program_block >> simp (jump_label_ok_def :: pred_setTheory.DELETE_INSERT :: peak_scope_stable_rules) >>
  irule peak_scope_program_op >>
  simp (ETA_AX :: peak_extend_window_targets_mk_inst :: peak_scope_stable_rules @ peak_scope_emit_rules) >>
  conj_tac >-
    (Cases_on `end_val` >> simp[Abbr `live`, plain_operand_def,
        stackPlanTypesTheory.is_label_operand_def]) >>
  conj_tac >- simp[Abbr `live`] >>
  gen_tac >> ho_match_mp_tac peak_scope_program_jnz >>
  fs (jump_label_ok_def :: pred_setTheory.NOT_IN_EMPTY :: peak_scope_stable_rules) >>
  irule peak_scope_program_block >> fs (jump_label_ok_def :: pred_setTheory.DELETE_INSERT :: peak_scope_stable_rules) >>
  simp[comp_ignore_bind_def] >> irule peak_scope_program_prepend_closed >>
  irule_at Any peak_scope_range_body_store >>
  simp peak_scope_stable_rules >>
  rpt conj_tac
  >~ [`peak_expr_stage _ _ _`] >- peak_stage_tac [] >>
  simp[Abbr `live`] >>
  PURE_REWRITE_TAC [GSYM comp_ignore_bind_def] >>
  irule peak_scope_program_weaken_pre >> irule_at Any peak_scope_loop_tail >>
  fs[peak_stmt_targets_def, pred_setTheory.SUBSET_DEF, loop_ctx_shape_ok_def,
     jump_label_ok_def] >>
  Cases_on `lc` >> fs[] >> metis_tac[]
QED

Finalise peak_scope_compile_range[local]

Triviality peak_scope_program_compile_expr:
  shape_mode_stable F P /\ (!st. P st ==> cenv_shape_mode_ok F st ce) /\
  (!vv. peak_scope_program t p (\st. P st /\ plain_operand st (vv_operand vv)) (f vv)) ==>
  peak_scope_program t p P (comp_bind (compile_expr ce ty e) f)
Proof
  strip_tac >> irule peak_scope_program_prepend_closed >>
  simp[MATCH_MP peak_expr_stage_lift peak_stage_compile_expr] >>
  qexists_tac `\v st. P st /\ plain_operand st (vv_operand v)` >> simp[] >>
  `expr_shape_root_mode F = (\x. F)` by simp[FUN_EQ_THM, expr_shape_root_mode_def] >>
  irule shape_step_frame_from_mode >> irule_at Any (cj 1 compile_expr_shape_mode) >>
  qexists_tac `P` >> simp[supported_exists_false, value_shape_ok_operand]
QED

Triviality peak_scope_array_length_shape:
  shape_mode_stable F P /\
  (!st. P st ==> plain_operand st arr /\ cenv_shape_mode_ok F st ce) ==>
  shape_mode_step F F compiler_label P
    (if dynamic then compile_ptr_load ce.ce_is_ctor ce.ce_imm_alloca loc arr
     else comp_return (Lit (n2w cap)))
    (\op st. P st /\ plain_operand st op)
Proof
  strip_tac >> IF_CASES_TAC
  >- (irule shape_step_frame_from_mode >> irule_at Any compile_ptr_load_cenv_shape_mode >>
      qexists_tac `P` >> simp[] >> metis_tac[]) >>
  irule shape_step_return_mode >> simp[peak_scope_plain_lit]
QED

Triviality peak_scope_array_staged_shape:
  shape_mode_stable F P ==>
  shape_mode_step F F compiler_label P
    (if stage then
       do buf <- compile_alloc_buffer bytes; comp_return (SOME buf.buf_operand) od
     else comp_return NONE)
    (\dst st. P st /\ (case dst of NONE => T | SOME p => plain_operand st p))
Proof
  strip_tac >> Cases_on `stage` >> simp[]
  >- (irule shape_step_bind_mode >>
      irule_at Any compile_alloc_buffer_shape_framed_mode >>
      simp[] >> gen_tac >> irule shape_step_return_mode >> simp[]) >>
  irule shape_step_return_mode >> simp[]
QED

Triviality peak_scope_staged_stable:
  shape_mode_stable F (\st. case staged of NONE => T | SOME p => plain_operand st p)
Proof
  Cases_on `staged` >> simp[peak_scope_plain_stable, shape_mode_stable_def] >>
  metis_tac[plain_operand_mono_mode]
QED

Triviality peak_scope_compile_array:
  (!env brk cont. env.ce_ctor_exit_label = ce.ce_ctor_exit_label /\
       loop_ctx_shape_ok (InLoop brk cont) ==>
       peak_scope_program (peak_stmt_targets env (InLoop brk cont)) {}
         (\st. cenv_shape_mode_ok F st env)
         (compile_stmts env (InLoop brk cont) ty ss)) ==>
  peak_scope_program (peak_stmt_targets ce lc) {}
    (\st. cenv_shape_mode_ok F st ce)
    (compile_stmt ce lc ty (For id fty (Array arr) bound ss))
Proof
  strip_tac >> simp[Once compile_stmt_def, fragFuelTheory.comp_bind_return] >>
  irule peak_scope_program_compile_expr >> simp peak_scope_stable_rules >>
  gen_tac >> BETA_TAC >>
  irule peak_scope_program_prepend_closed >> conj_tac
  >- peak_stage_tac [peak_stage_context_base] >>
  irule_at Any peak_scope_array_length_shape >>
  simp peak_scope_stable_rules >>
  gen_tac >> BETA_TAC >>
  rename1 `peak_scope_program _ _
    (\st. (cenv_shape_mode_ok _ st _ /\ plain_operand st (vv_operand arr_value)) /\
      plain_operand st len_op) _` >>
  irule peak_scope_program_weaken_pre >>
  irule_at Any (BETA_RULE (Q.INST [`R` |-> `\st. cenv_shape_mode_ok F st ce /\
    plain_operand st (vv_operand arr_value) /\ plain_operand st len_op`] peak_scope_program_declare_local)) >>
  qexistsl_tac [`len_op`, `arr_value`] >> simp peak_scope_stable_rules >>
  rpt strip_tac >> BETA_TAC >>
  irule peak_scope_program_local_alloca >> simp peak_scope_stable_rules >>
  irule peak_scope_program_prepend_closed >> conj_tac
  >- peak_stage_tac [peak_stage_context_base] >>
  irule_at Any peak_scope_array_staged_shape >>
  simp peak_scope_stable_rules >>
  gen_tac >> BETA_TAC >>
  suspend "labels"
QED

fun peak_scope_plain_emit_tac rules =
  simp (peak_scope_emit_rules @ rules) >>
  rpt strip_tac >>
  rpt (CHANGED_TAC (fs[plain_operand_def, stackPlanTypesTheory.is_label_operand_def]) ORELSE
       CHANGED_TAC BasicProvers.TOP_CASE_TAC);

fun peak_scope_shape_op_tac frame rules =
  irule shape_step_conseq_mode >> irule_at Any shape_step_emit_op_plain_mode >>
  qexists_tac frame >> simp peak_scope_stable_rules >>
  peak_scope_plain_emit_tac rules;

Triviality peak_scope_array_check_shape:
  shape_mode_stable F P /\ (!st. P st ==> plain_operand st len) ==>
  shape_mode_step F F compiler_label P
    (if dynamic then
       do invalid <- emit_op GT [len; Lit (n2w cap)];
          valid <- emit_op ISZERO [invalid];
          emit_void ASSERT [valid]
       od
     else comp_return ())
    (K P)
Proof
  strip_tac >> IF_CASES_TAC >> simp[combinTheory.K_DEF]
  >- (irule shape_step_bind_mode >> qexists_tac `\op st. P st /\ plain_operand st op` >>
      reverse conj_tac >- peak_scope_shape_op_tac `P` [] >>
      gen_tac >> BETA_TAC >>
      irule shape_step_bind_mode >> qexists_tac `\op st. P st /\ plain_operand st op` >>
      reverse conj_tac >- peak_scope_shape_op_tac `P` [] >>
      gen_tac >> BETA_TAC >> irule shape_step_conseq_mode >>
      irule_at Any shape_step_emit_void_plain_mode >>
      qexists_tac `P` >> simp[] >> peak_scope_plain_emit_tac []) >>
  irule shape_step_return_mode >> simp[]
QED

Triviality peak_scope_array_done_shape:
  shape_mode_stable F P /\
  (!st. P st ==> cenv_shape_mode_ok F st ce /\ plain_operand st arr /\
               plain_operand st (Var idx) /\ plain_operand st at_end) ==>
  shape_mode_step F F compiler_label P
    (if extra then
       do cur_len <- compile_ptr_load ce.ce_is_ctor ce.ce_imm_alloca loc arr;
          in_bounds <- emit_op LT [Var idx;cur_len];
          past_end <- emit_op ISZERO [in_bounds];
          emit_op OR [at_end;past_end]
       od
     else comp_return at_end)
    (\op st. P st /\ plain_operand st op)
Proof
  strip_tac >> IF_CASES_TAC
  >- (irule shape_step_bind_mode >>
      qexists_tac `\op st. P st /\ plain_operand st op` >> reverse conj_tac
      >- (irule shape_step_frame_from_mode >> irule_at Any compile_ptr_load_cenv_shape_mode >>
          qexists_tac `P` >> simp[] >> metis_tac[]) >>
      gen_tac >> BETA_TAC >>
      irule shape_step_bind_mode >>
      qexists_tac `\op st. P st /\ plain_operand st op` >> reverse conj_tac
      >- peak_scope_shape_op_tac `P` [] >>
      gen_tac >> BETA_TAC >>
      irule shape_step_bind_mode >>
      qexists_tac `\op st. P st /\ plain_operand st op` >> reverse conj_tac
      >- peak_scope_shape_op_tac `P` [] >>
      gen_tac >> BETA_TAC >> peak_scope_shape_op_tac `P` []) >>
  irule shape_step_return_mode >> simp[] >> metis_tac[]
QED

Resume peak_scope_compile_array[labels]:
  qmatch_goalsub_abbrev_tac `peak_scope_program _ _ live (comp_bind (fresh_label _) _)` >>
  `shape_mode_stable F live` by simp (Abbr `live` :: peak_scope_staged_stable :: peak_scope_stable_rules) >>
  peak_scope_fresh_tac 5 >>
  irule peak_scope_program_jmp >> simp peak_scope_stable_rules >>
  irule peak_scope_program_block >> simp (jump_label_ok_def :: pred_setTheory.DELETE_INSERT :: peak_scope_stable_rules) >>
  irule peak_scope_program_fresh_var >> simp peak_scope_stable_rules >>
  gen_tac >> BETA_TAC >>
  irule peak_scope_program_inst >>
  simp (peak_extend_window_targets_mk_inst :: peak_scope_stable_rules @ peak_scope_emit_rules) >>
  PURE_REWRITE_TAC [comp_ignore_bind_def] >> irule peak_scope_program_prepend_closed >>
  conj_tac >- peak_stage_tac [] >>
  irule_at Any peak_scope_array_check_shape >>
  simp (combinTheory.K_DEF :: peak_scope_stable_rules) >>
  conj_tac >- simp[Abbr `live`] >>
  PURE_REWRITE_TAC [GSYM comp_ignore_bind_def] >>
  irule peak_scope_program_jmp >> simp peak_scope_stable_rules >>
  irule peak_scope_program_block >> simp (jump_label_ok_def :: pred_setTheory.DELETE_INSERT :: peak_scope_stable_rules) >>
  suspend "condition"
QED

Resume peak_scope_compile_array[condition]:
  irule peak_scope_program_op >>
  simp (peak_extend_window_targets_mk_inst :: peak_scope_stable_rules @ peak_scope_emit_rules) >>
  conj_tac >- (Cases_on `len_op` >> simp[Abbr `live`, plain_operand_def,
      stackPlanTypesTheory.is_label_operand_def]) >>
  conj_tac >- simp[Abbr `live`] >>
  gen_tac >> BETA_TAC >>
  irule peak_scope_program_prepend_closed >> conj_tac
  >- peak_stage_tac [peak_stage_context_base] >>
  irule_at Any peak_scope_array_done_shape >>
  simp peak_scope_stable_rules >> conj_tac >- simp[Abbr `live`] >>
  gen_tac >> BETA_TAC >> ho_match_mp_tac peak_scope_program_jnz >>
  fs (jump_label_ok_def :: pred_setTheory.NOT_IN_EMPTY :: peak_scope_stable_rules) >>
  irule peak_scope_program_block >> fs (jump_label_ok_def :: pred_setTheory.DELETE_INSERT :: peak_scope_stable_rules) >>
  suspend "body"
QED

Triviality peak_scope_array_offset_shape:
  shape_mode_stable F P /\ (!st. P st ==> plain_operand st offset) ==>
  shape_mode_step F F compiler_label P
    (if extra > 0 then emit_op ADD [Lit (n2w extra); offset]
     else comp_return offset)
    (\op st. P st /\ plain_operand st op)
Proof
  strip_tac >> IF_CASES_TAC
  >- peak_scope_shape_op_tac `P` [] >>
  irule shape_step_return_mode >> simp[] >> metis_tac[]
QED

Triviality peak_scope_array_copy_shape:
  shape_mode_stable F P /\
  (!st. P st ==> cenv_shape_mode_ok F st ce /\ cenv_shape_mode_ok F st env /\
                 plain_operand st src /\
                 (case staged of NONE => T | SOME p => plain_operand st p)) ==>
  shape_mode_step F F compiler_label P
    (case FLOOKUP env.ce_vars id of
       SOME (MemLoc off _) =>
         (case staged of
            NONE => compile_iter_elem_copy ce src (Lit (n2w off)) stride loc
                      (is_slot_addressed loc) fty sty
          | SOME p =>
              do compile_iter_elem_copy ce src p stride loc (is_slot_addressed loc) sty sty;
                 compile_store_memory ce p (Lit (n2w off)) fty sty
              od)
     | SOME (PtrVar dst _) =>
         (case staged of
            NONE => compile_iter_elem_copy ce src dst stride loc
                      (is_slot_addressed loc) fty sty
          | SOME p =>
              do compile_iter_elem_copy ce src p stride loc (is_slot_addressed loc) sty sty;
                 compile_store_memory ce p dst fty sty
              od)
     | _ => emit_void INVALID [])
    (K P)
Proof
  strip_tac >> Cases_on `FLOOKUP env.ce_vars id` >> simp[combinTheory.K_DEF] >>
  TRY (rename1 `SOME binding` >> Cases_on `binding` >> simp[]) >>
  TRY (irule shape_step_conseq_mode >> irule_at Any shape_step_emit_void_plain_mode >>
       qexists_tac `P` >> simp(ETA_AX :: peak_scope_emit_rules) >> NO_TAC) >>
  irule shape_step_frame_from_mode >>
  irule_at Any (SIMP_RULE (srw_ss()) [] compile_staged_iter_elem_copy_shape_mode) >>
  qexists_tac `P` >> simp[] >> rpt strip_tac >>
  res_tac >> fs[cenv_shape_mode_ok_def, loc_shape_ok_def, peak_scope_plain_lit] >>
  res_tac >> fs[loc_shape_ok_def]
QED

Resume peak_scope_compile_array[body]:
  irule peak_scope_program_op >>
  simp (peak_extend_window_targets_mk_inst :: peak_scope_stable_rules @ peak_scope_emit_rules) >>
  gen_tac >> BETA_TAC >>
  irule peak_scope_program_prepend_closed >> conj_tac >- peak_stage_tac [] >>
  irule_at Any peak_scope_array_offset_shape >>
  simp peak_scope_stable_rules >>
  gen_tac >> BETA_TAC >>
  irule peak_scope_program_op >>
  simp (peak_extend_window_targets_mk_inst :: peak_scope_stable_rules @ peak_scope_emit_rules) >>
  conj_tac >- peak_scope_plain_emit_tac [Abbr `live`] >>
  conj_tac >- simp[Abbr `live`] >>
  gen_tac >> BETA_TAC >>
  PURE_ONCE_REWRITE_TAC [comp_ignore_bind_def] >>
  irule peak_scope_program_prepend_closed >>
  irule_at Any (SIMP_RULE (srw_ss()) [] peak_scope_array_copy_shape) >>
  simp peak_scope_stable_rules >>
  rpt conj_tac
  >~ [`peak_expr_stage _ _ _`] >-
    peak_stage_tac [compile_iter_elem_copy_def, compile_slot_to_memory_def,
      compile_word_copy_loop_def, compile_word_copy_loop_op_def] >>
  simp peak_scope_stable_rules
  >~ [`shape_mode_stable _ _`] >-
    (rpt (FIRST [ho_match_mp_tac shape_stable_conj_mode, conj_tac,
                 irule peak_scope_plain_stable, first_assum ACCEPT_TAC])) >>
  simp[Abbr `live`, combinTheory.K_DEF] >>
  irule peak_scope_program_weaken_pre >> irule_at Any peak_scope_loop_tail >>
  fs[peak_stmt_targets_def, pred_setTheory.SUBSET_DEF, loop_ctx_shape_ok_def,
     jump_label_ok_def] >>
  Cases_on `lc` >> fs[] >> metis_tac[]
QED

Finalise peak_scope_compile_array[local]

Theorem peak_compile_stmts_scope:
  compile_state_ok a /\ shape_base_state a /\ cenv_shape_mode_ok F a ce /\
  loop_ctx_shape_ok lc ==>
  peak_scope_step (peak_stmt_targets ce lc) a (SND (compile_stmts ce lc ty stmts a))
Proof
  strip_tac >>
  mp_tac peak_scope_compile_stmts_from_loops >>
  impl_tac >- (rpt gen_tac >> Cases_on `iter` >>
    simp[peak_scope_compile_range, peak_scope_compile_array]) >>
  simp[peak_scope_program_def] >> metis_tac[]
QED

Triviality peak_scope_program_stmts:
  loop_ctx_shape_ok lc ==>
  peak_scope_program (peak_stmt_targets ce lc) {} (\st. cenv_shape_mode_ok F st ce)
    (compile_stmts ce lc ty ss)
Proof
  simp[peak_scope_program_def, peak_compile_stmts_scope]
QED

Triviality peak_scope_program_lock:
  shape_mode_stable F P /\ peak_scope_program t p P n ==>
  peak_scope_program t p P
    (comp_ignore_bind (if nr then compile_nonreentrant_lock key tr view else comp_return ()) n)
Proof
  strip_tac >> simp[comp_ignore_bind_def] >> irule peak_scope_program_prepend_closed >>
  conj_tac
  >- (IF_CASES_TAC >> simp[compile_nonreentrant_lock_def] >> peak_stage_tac []) >>
  qexists_tac `K P` >> simp[combinTheory.K_DEF] >>
  IF_CASES_TAC
  >- (irule shape_step_frame_from_mode >> irule_at Any compile_nonreentrant_lock_shape_mode >>
      qexists_tac `P` >> simp[]) >>
  irule shape_step_return_mode >> simp[]
QED

Triviality peak_scope_program_unlock:
  shape_mode_stable F P /\ peak_scope_program t p P n ==>
  peak_scope_program t p P
    (comp_ignore_bind (if nr then compile_nonreentrant_unlock key tr view else comp_return ()) n)
Proof
  strip_tac >> simp[comp_ignore_bind_def] >> irule peak_scope_program_prepend_closed >>
  conj_tac
  >- (IF_CASES_TAC >> simp[compile_nonreentrant_unlock_def] >> peak_stage_tac []) >>
  qexists_tac `K P` >> simp[combinTheory.K_DEF] >>
  IF_CASES_TAC
  >- (irule shape_step_frame_from_mode >> irule_at Any compile_nonreentrant_unlock_shape_mode >>
      qexists_tac `P` >> simp[]) >>
  irule shape_step_return_mode >> simp[]
QED

Triviality peak_scope_program_guarded_body:
  peak_stmt_targets ce NoLoop SUBSET t ==>
  peak_scope_program t p (\st. cenv_shape_mode_ok F st ce)
    (compile_guarded_body ce nr key tr view ss ret)
Proof
  strip_tac >> simp[compile_guarded_body_def] >>
  irule peak_scope_program_lock >> simp[cenv_shape_ok_stable_mode] >>
  irule peak_scope_program_branches >>
  simp[peak_scope_program_stmts, loop_ctx_shape_ok_def] >>
  conj_tac
  >- (rpt strip_tac >> simp[compile_nonreentrant_unlock_def] >>
      Cases_on `ret` >> simp[] >> avoid_scope_tac []) >>
  irule peak_scope_program_get >> gen_tac >> BETA_TAC >>
  IF_CASES_TAC >> simp[peak_scope_program_return] >>
  irule peak_scope_program_unlock >> simp[cenv_shape_ok_stable_mode] >>
  Cases_on `ret` >> simp[] >>
  irule peak_scope_program_expr >>
  simp[peak_expr_stage_emit, peak_extend_window_targets_mk_inst] >>
  irule_at Any (SIMP_RULE bool_ss [ETA_AX] shape_step_emit_inst_under_mode) >>
  simp (cenv_shape_ok_stable_mode :: peak_scope_emit_rules)
QED

Triviality peak_scope_constructor_tail:
  ce.ce_return_pc = NONE ==>
  peak_scope_program {} {} (\st. cenv_shape_mode_ok F st ce /\ plain_operand st imm)
    (do (if nr then compile_nonreentrant_lock key tr view else comp_return ());
        exit <- fresh_label "ctor_exit";
        compile_stmts (ce with ce_ctor_exit_label := SOME exit) NoLoop NoneT ss;
        emit_jmp_if_not_terminated exit;
        new_block exit;
        (if nr then compile_nonreentrant_unlock key tr view else comp_return ());
        compile_constructor_epilogue runtime_size cap imm
     od)
Proof
  strip_tac >> irule peak_scope_program_lock >> simp peak_scope_stable_rules >>
  peak_scope_fresh_tac 1 >>
  irule peak_scope_program_weaken_pre >>
  qexists_tac `\st. cenv_shape_mode_ok F st (ce with ce_ctor_exit_label := SOME l) /\
                    plain_operand st imm` >>
  conj_tac
  >- (simp[] >> rpt strip_tac >> irule deploy_cenv_exit_shape_mode >> simp[jump_label_ok_def]) >>
  ho_match_mp_tac peak_scope_program_stmts_bind >>
  simp (peak_stmt_targets_def :: loop_ctx_shape_ok_def ::
        peak_scope_program_stmts :: peak_scope_stable_rules) >>
  conj_tac
  >- (irule peak_scope_program_jmp_if_open >> simp peak_scope_stable_rules >>
      irule peak_scope_program_block >> simp peak_scope_stable_rules >>
      irule peak_scope_program_unlock >> simp peak_scope_stable_rules >>
      irule peak_scope_program_weaken_pre >>
      qexists_tac `\st. plain_operand st imm` >> simp[] >>
      irule peak_scope_program_expr >>
      irule_at Any (Q.INST [`static` |-> `F`] compile_constructor_epilogue_shape_mode) >>
      simp[compile_constructor_epilogue_def] >> peak_stage_tac []) >>
  rpt strip_tac >>
  `imm <> Var v` by (fs[plain_operand_def] >> metis_tac[]) >>
  avoid_scope_tac [compile_nonreentrant_unlock_def, emit_avoids_operand_constructor_epilogue]
QED

Theorem peak_compile_guarded_body_scope:
  compile_state_ok a /\ shape_base_state a /\ cenv_shape_mode_ok F a ce /\
  peak_stmt_targets ce NoLoop SUBSET allowed ==>
  peak_scope_step allowed a (SND (compile_guarded_body ce nr key tr view ss ret a))
Proof
  strip_tac >> drule (Q.INST [`p` |-> `{}`] peak_scope_program_guarded_body) >>
  simp[peak_scope_program_def] >> metis_tac[]
QED

Triviality peak_scope_constructor_args_stage:
  !args ce off sz. peak_expr_stage t {} (compile_register_constructor_args ce args off sz)
Proof
  Induct >> simp[compile_register_constructor_args_def] >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >>
  Cases_on `FLOOKUP ce.ce_vars h0` >> simp[Once compile_register_constructor_args_def] >>
  rename1 `var_location_memory_size loc` >>
  Cases_on `var_location_memory_size loc` >>
  simp[fragFuelTheory.comp_bind_return] >>
  peak_stage_tac [peak_stage_register_abi_arg, peak_stage_context_base]
QED

Theorem peak_compile_constructor_scope:
  compile_state_ok a /\ shape_base_state a /\
  cenv_static_mode_ok F ce /\ ce.ce_return_pc = NONE ==>
  peak_scope_step {} a
    (SND (compile_generate_deploy T runtime_size cap args data_size [] ce ss pay nr key tr a))
Proof
  strip_tac >>
  drule_all (Q.INST [`static` |-> `F`] deploy_constructor_prepare_shape_mode) >>
  disch_then (qspecl_then [`pay`,`cap`,`data_size`,`args`] assume_tac) >>
  qmatch_asmsub_abbrev_tac `shape_mode_step F F compiler_label _ prepare P` >>
  `?x y z view. ce.ce_nonreentrant = (x,y,z,view)` by metis_tac[pairTheory.ABS_PAIR_THM] >>
  qabbrev_tac `tail = \(env,imm).
    do (if nr then compile_nonreentrant_lock key tr view else comp_return ());
       exit <- fresh_label "ctor_exit";
       compile_stmts (env with ce_ctor_exit_label := SOME exit) NoLoop NoneT ss;
       emit_jmp_if_not_terminated exit;
       new_block exit;
       (if nr then compile_nonreentrant_unlock key tr view else comp_return ());
       compile_constructor_epilogue runtime_size cap imm od` >>
  `!m:unit compiler. comp_bind m (\x. comp_return ()) = m` by
    (simp[FUN_EQ_THM, comp_bind_def, comp_return_def] >>
     qx_genl_tac [`m`,`input`] >> Cases_on `m input` >> simp[]) >>
  `compile_generate_deploy T runtime_size cap args data_size [] ce ss pay nr key tr =
     comp_bind prepare tail` by
    simp[compile_generate_deploy_def, compile_internal_fn_bodies_def,
         Abbr `prepare`, Abbr `tail`, emit_jmp_if_not_terminated_def,
         comp_ignore_bind_def, comp_bind_assoc, fragFuelTheory.comp_bind_return] >>
  `peak_scope_program {} {} (\st. T) (comp_bind prepare tail)` suffices_by
    simp[peak_scope_program_def] >>
  irule peak_scope_program_prepend_closed >>
  conj_tac
  >- (simp[Abbr `prepare`] >>
      peak_stage_tac [peak_scope_constructor_args_stage]) >>
  qexists_tac `P` >> simp[] >>
  simp[Abbr `P`, Abbr `tail`, pairTheory.FORALL_PROD] >>
  qx_genl_tac [`env`,`imm`] >> Cases_on `env.ce_return_pc = NONE`
  >- (irule peak_scope_program_weaken_pre >>
      irule_at Any peak_scope_constructor_tail >> simp[]) >>
  simp[peak_scope_program_def]
QED

Triviality peak_scope_positional_stage:
  !args ce offset. peak_expr_stage t {} (compile_register_positional_args ce args offset)
Proof
  Induct >> simp[compile_register_positional_args_def] >>
  gen_tac >> PairCases_on `h` >> simp[compile_register_positional_args_def] >>
  peak_stage_tac [peak_stage_register_abi_arg, peak_stage_context_base]
QED

Triviality peak_scope_positional_shape:
  shape_mode_step F F compiler_label (\st. cenv_shape_mode_ok F st ce)
    (compile_register_positional_args ce args offset)
    (\env st. cenv_shape_mode_ok F st env /\ env.ce_ctor_exit_label = ce.ce_ctor_exit_label)
Proof
  rw[shape_mode_step_def] >>
  mp_tac (Q.SPECL [`args`,`ce`,`offset`]
    (Q.INST [`static` |-> `F`] compile_register_positional_args_shape_mode)) >>
  simp[shape_mode_step_def] >> disch_then drule_all >> strip_tac >>
  drule (cj 1 entryStateRelTheory.compile_register_positional_args_cenv) >>
  disch_then (mp_tac o AP_TERM ``\env:compile_env. env.ce_ctor_exit_label``) >> simp[]
QED

Theorem peak_compile_external_body_scope:
  compile_state_ok a /\ shape_base_state a /\ cenv_shape_mode_ok F a ce /\
  peak_stmt_targets ce NoLoop SUBSET allowed ==>
  peak_scope_step allowed a
    (SND (compile_external_function_body ce args nr key tr view ss ret a))
Proof
  strip_tac >>
  `peak_scope_program allowed {} (\st. cenv_shape_mode_ok F st ce)
      (compile_external_function_body ce args nr key tr view ss ret)` suffices_by
    simp[peak_scope_program_def] >>
  simp[compile_external_function_body_def] >>
  irule peak_scope_program_prepend_closed >>
  irule_at Any peak_scope_positional_shape >> simp[peak_scope_positional_stage] >>
  gen_tac >> BETA_TAC >>
  Cases_on `x.ce_ctor_exit_label = ce.ce_ctor_exit_label`
  >- (simp[] >> irule peak_scope_program_guarded_body >> fs[peak_stmt_targets_def]) >>
  simp[peak_scope_program_def]
QED

Theorem peak_compile_fallback_body_scope:
  compile_state_ok a /\ shape_base_state a /\ cenv_shape_mode_ok F a ce /\
  peak_stmt_targets ce NoLoop SUBSET allowed ==>
  peak_scope_step allowed a
    (SND (compile_fallback_body ce pay nr key tr view ss ret a))
Proof
  strip_tac >>
  `peak_scope_program allowed {} (\st. cenv_shape_mode_ok F st ce)
      (compile_fallback_body ce pay nr key tr view ss ret)` suffices_by
    simp[peak_scope_program_def] >>
  simp[compile_fallback_body_def, comp_ignore_bind_def] >>
  irule peak_scope_program_prepend_closed >> conj_tac >- peak_stage_tac [] >>
  qexists_tac `K (\st. cenv_shape_mode_ok F st ce)` >> simp[combinTheory.K_DEF] >>
  conj_tac >- (irule peak_scope_program_guarded_body >> simp[]) >>
  IF_CASES_TAC >> simp[shape_step_return_mode] >>
  irule shape_step_bind_mode >>
  qexists_tac `\op st. cenv_shape_mode_ok F st ce /\ plain_operand st op` >>
  reverse conj_tac >- peak_scope_shape_op_tac `\st. cenv_shape_mode_ok F st ce` [] >>
  gen_tac >> BETA_TAC >>
  irule shape_step_bind_mode >>
  qexists_tac `\op st. cenv_shape_mode_ok F st ce /\ plain_operand st op` >>
  reverse conj_tac >- peak_scope_shape_op_tac `\st. cenv_shape_mode_ok F st ce` [] >>
  gen_tac >> BETA_TAC >>
  irule shape_step_conseq_mode >> irule_at Any shape_step_emit_void_plain_mode >>
  qexists_tac `\st. cenv_shape_mode_ok F st ce` >>
  simp[cenv_shape_ok_stable_mode] >> peak_scope_plain_emit_tac []
QED

Triviality peak_scope_materialize_params:
  !params ce. peak_expr_stage t {} (materialize_internal_params ce params)
Proof
  Induct >> simp[materialize_internal_params_def, peak_expr_stage_refl] >>
  gen_tac >> PairCases_on `h` >> simp[materialize_internal_params_def] >>
  peak_stage_tac [cj 1 peak_stage_addr_base]
QED

Triviality peak_scope_internal_params_stage:
  !params ce idx. peak_expr_stage t {} (compile_internal_prologue_args ce params idx)
Proof
  Induct >> simp[compile_internal_prologue_args_def, peak_expr_stage_refl] >>
  Cases >> simp[compile_internal_prologue_args_def] >>
  peak_stage_tac [peak_scope_materialize_params]
QED

Triviality peak_scope_return_buffer_shape:
  shape_mode_stable F P ==>
  shape_mode_step F T compiler_label P
    (case rt of
       SOME ty => if ce.ce_returns_count > 0 then
                    do compile_alloc_buffer (type_memory_bytes ce ty); return () od
                  else return ()
     | NONE => return ()) (K P)
Proof
  strip_tac >> Cases_on `rt` >> simp[shape_step_return_mode] >>
  IF_CASES_TAC >> simp[shape_step_return_mode, combinTheory.K_DEF] >>
  irule shape_step_ignore_bind_mode >>
  qexists_tac `K P` >> simp[shape_step_return_mode, combinTheory.K_DEF] >>
  irule shape_step_frame_from_mode >> irule_at Any compile_alloc_buffer_shape_triv_mode >>
  simp[] >> qexists_tac `P` >> simp[]
QED

Triviality peak_scope_fallthrough:
  peak_scope_program t {} (\st. retpc_operand st pc /\ cenv_shape_mode_ok F st ce)
    (do (if nr then compile_nonreentrant_unlock key tr view else return ());
        (case rt of NONE => emit_inst RET [pc] [] | SOME _ => emit_inst INVALID [] [])
     od)
Proof
  irule peak_scope_program_weaken_pre >>
  irule_at Any peak_scope_program_expr >>
  irule_at Any internal_fallthrough_shape_mode >>
  simp[] >> peak_stage_tac [compile_nonreentrant_unlock_def]
QED

Triviality peak_scope_internal_body:
  peak_stmt_targets ce NoLoop SUBSET allowed ==>
  peak_scope_program allowed {} (\st. cenv_shape_mode_ok F st ce /\ retpc_operand st pc)
    (do compile_stmts ce NoLoop (case rt of SOME ty => ty | NONE => BaseT BoolT) ss;
        cs <- comp_get;
        if block_is_terminated cs then return ()
        else do (if nr then compile_nonreentrant_unlock key tr view else return ());
                (case rt of NONE => emit_inst RET [pc] [] | SOME _ => emit_inst INVALID [] [])
             od
     od)
Proof
  strip_tac >>
  irule (BETA_RULE (Q.INST [`R` |-> `\st. retpc_operand st pc`]
    peak_scope_program_stmts_bind)) >>
  simp[peak_scope_program_stmts, loop_ctx_shape_ok_def] >>
  conj_tac
  >- (rpt strip_tac >>
      `pc <> Var v` by (strip_tac >> gvs[retpc_operand_def]) >>
      IF_CASES_TAC >> simp[compile_nonreentrant_unlock_def] >>
      Cases_on `rt` >> simp[] >> avoid_scope_tac []) >>
  conj_tac >- (simp[shape_mode_stable_def] >> metis_tac[retpc_operand_mono_mode]) >>
  irule peak_scope_program_get >> gen_tac >> BETA_TAC >>
  IF_CASES_TAC >> simp[peak_scope_program_return] >>
  irule peak_scope_program_weaken_pre >> irule_at Any peak_scope_fallthrough >>
  simp[] >> qexists_tac `ce` >> simp[]
QED

Triviality peak_scope_internal_suffix:
  peak_stmt_targets ce NoLoop SUBSET allowed ==>
  peak_scope_program allowed {} (\st. cenv_shape_mode_ok F st ce /\ retpc_operand st pc)
    (do (case rt of
           SOME ty => if orig.ce_returns_count > 0 then
                        do compile_alloc_buffer (type_memory_bytes orig ty); return () od
                      else return ()
         | NONE => return ());
        (if nr then compile_nonreentrant_lock key tr view else return ());
        (do compile_stmts ce NoLoop (case rt of SOME ty => ty | NONE => BaseT BoolT) ss;
            cs <- comp_get;
            if block_is_terminated cs then return ()
            else do (if nr then compile_nonreentrant_unlock key tr view else return ());
                    (case rt of NONE => emit_inst RET [pc] [] | SOME _ => emit_inst INVALID [] [])
                 od
         od);
        return ()
     od)
Proof
  strip_tac >>
  qabbrev_tac `P = \st. cenv_shape_mode_ok F st ce /\ retpc_operand st pc` >>
  `shape_mode_stable F P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >>
     simp[cenv_shape_ok_stable_mode] >>
     simp[shape_mode_stable_def] >> metis_tac[retpc_operand_mono_mode]) >>
  PURE_ONCE_REWRITE_TAC [comp_ignore_bind_def] >>
  irule peak_scope_program_prepend >>
  qexistsl_tac [`compiler_label`,`K P`,`T`,`{}`] >>
  simp[peak_scope_return_buffer_shape, combinTheory.K_DEF] >>
  reverse conj_tac >- (Cases_on `rt` >> simp[] >> peak_stage_tac [compile_alloc_buffer_def]) >>
  irule peak_scope_program_lock >> simp[] >>
  `!m :unit compiler. comp_ignore_bind m (comp_return ()) = m` by
    simp[FUN_EQ_THM, comp_ignore_bind_def, comp_bind_def, comp_return_def,
         pairTheory.ELIM_UNCURRY, pairTheory.PAIR_FST_SND_EQ, oneTheory.one] >>
  simp[Abbr `P`, peak_scope_internal_body]
QED

Theorem peak_compile_internal_body_scope:
  compile_state_ok a /\ shape_base_state a /\ internal_label_ok a.cs_current_bb /\
  cenv_static_mode_ok F ce /\ peak_stmt_targets ce NoLoop SUBSET allowed ==>
  peak_scope_step allowed a
    (SND (compile_internal_function ce params buf nr key tr view ctor ilen ss ret a))
Proof
  strip_tac >>
  `peak_scope_program allowed {} (\st. internal_label_ok st.cs_current_bb)
     (compile_internal_function ce params buf nr key tr view ctor ilen ss ret)` suffices_by
    simp[peak_scope_program_def] >>
  PURE_REWRITE_TAC [compile_internal_function_parts] >>
  irule peak_scope_program_prepend >> irule_at Any compile_internal_prefix_shape_mode >>
  qexists_tac `{}` >> simp[peak_scope_internal_params_stage] >>
  reverse conj_tac
  >- peak_stage_tac [peak_scope_internal_params_stage] >>
  qx_gen_tac `arg` >> PairCases_on `arg` >> simp[] >>
  Cases_on `arg0.ce_ctor_exit_label = ce.ce_ctor_exit_label` >-
    (irule peak_scope_program_weaken_pre >> irule_at Any peak_scope_internal_suffix >>
     fs[peak_stmt_targets_def]) >>
  simp[peak_scope_program_def]
QED

Triviality peak_scope_selector_checks:
  !sels t p. EVERY (\row. SND row IN t) sels ==>
    peak_expr_stage t p (compile_selector_checks method sels)
Proof
  Induct >- simp[compile_selector_checks_def] >>
  qx_gen_tac `row` >> PairCases_on `row` >>
  simp[Once compile_selector_checks_def, compile_selector_case_def, EVERY_DEF,
       comp_ignore_bind_def, comp_bind_assoc, fragFuelTheory.comp_bind_return] >>
  peak_stage_tac [] >>
  fs[EVERY_MEM] >> metis_tac[]
QED

Theorem peak_selector_dispatch_frame:
  compile_state_ok a /\ fb IN t /\ EVERY (\row. SND row IN t) sels ==>
  peak_target_emit_step t a (SND (compile_selector_dispatch_linear sels fb a)) /\
  EVERY (\i. i.inst_opcode <> SETFMP)
    (added_insts a (SND (compile_selector_dispatch_linear sels fb a)))
Proof
  strip_tac >>
  `peak_expr_stage t {} (compile_selector_dispatch_linear sels fb)` by
    (simp[compile_selector_dispatch_linear_def, compile_linear_dispatch_prefix_def,
          comp_ignore_bind_def, comp_bind_assoc] >>
     peak_stage_tac [peak_scope_selector_checks] >>
     irule peak_scope_selector_checks >>
     fs[EVERY_MEM] >> metis_tac[]) >>
  fs[peak_expr_stage_def, peak_expr_step_def]
QED

Triviality peak_scope_create_kwargs:
  !specs t p. peak_expr_stage t p (compile_create_kwarg_allocas ce specs)
Proof
  Induct >- simp[compile_create_kwarg_allocas_def] >>
  qx_gen_tac `spec` >> PairCases_on `spec` >>
  simp[Once compile_create_kwarg_allocas_def, compile_alloc_buffer_def] >>
  peak_stage_tac []
QED

Triviality peak_scope_init_kwargs:
  !vars off n hi t p. peak_expr_stage t p (compile_init_kwargs ce vars off n hi)
Proof
  Induct >- simp[compile_init_kwargs_def] >>
  qx_gen_tac `row` >> PairCases_on `row` >>
  simp[Once compile_init_kwargs_def, compile_abi_arg_ptr_guard_def] >>
  peak_stage_tac [peak_stage_compile_expr, peak_stage_lower_value,
                  peak_stage_abi_decode, compile_store_bytestring_def,
                  compile_bytestring_copy_len_def]
QED

Triviality peak_scope_check_entry:
  peak_expr_stage t p (compile_entry_checks cds pay)
Proof
  simp[compile_entry_checks_def] >> peak_stage_tac []
QED

Triviality peak_scope_kwarg_entry:
  lbl IN t ==> peak_expr_stage t p (compile_entry_point_kwargs ce vars off n lbl)
Proof
  simp[compile_entry_point_kwargs_def] >>
  peak_stage_tac [peak_scope_init_kwargs]
QED

Triviality peak_scope_group_entries:
  !entries t p. common.ec_common_label IN t /\
    ALL_DISTINCT (MAP (\(_,k,_,_). k) entries) /\
    set (MAP (\(_,k,_,_). k) entries) SUBSET t /\
    set (MAP (\(_,k,_,_). k) entries) SUBSET p ==>
    peak_expr_stage t p (compile_group_entries method entries common vars off)
Proof
  Induct >- simp[compile_group_entries_def] >>
  qx_gen_tac `row` >> PairCases_on `row` >>
  simp[Once compile_group_entries_def, compile_selector_case_def, pred_setTheory.INSERT_SUBSET,
       comp_ignore_bind_def, comp_bind_assoc, fragFuelTheory.comp_bind_return] >>
  peak_stage_tac [peak_scope_check_entry, peak_scope_kwarg_entry] >>
  fs[pred_setTheory.SUBSET_DEF, pred_setTheory.IN_DELETE] >>
  metis_tac[]
QED

Theorem peak_group_entries_frame:
  compile_state_ok a /\ common.ec_common_label IN t /\
  ALL_DISTINCT (MAP (\(_,k,_,_). k) entries) /\
  set (MAP (\(_,k,_,_). k) entries) SUBSET t /\
  (!k. MEM k (MAP (\(_,l,_,_). l) entries) ==> label_external a k) ==>
  peak_target_emit_step t a (SND (compile_group_entries method entries common vars off a)) /\
  EVERY (\i. i.inst_opcode <> SETFMP)
    (added_insts a (SND (compile_group_entries method entries common vars off a)))
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`entries`,`t`,`set (MAP (\(_,k,_,_). k) (entries : (num # string # num # num) list))`]
    peak_scope_group_entries) >>
  simp[peak_expr_stage_def, peak_expr_step_def] >>
  disch_then (qspec_then `a` mp_tac) >> simp[]
QED

Theorem peak_create_kwargs_frame:
  compile_state_ok a ==>
  peak_target_emit_step t a (SND (compile_create_kwarg_allocas ce specs a)) /\
  EVERY (\i. i.inst_opcode <> SETFMP)
    (added_insts a (SND (compile_create_kwarg_allocas ce specs a)))
Proof
  mp_tac (Q.SPECL [`specs`,`t`,`{}`] peak_scope_create_kwargs) >>
  simp[peak_expr_stage_def, peak_expr_step_def]
QED

Theorem peak_empty_revert_scope:
  compile_state_ok a ==>
  peak_scope_step t a (SND (compile_empty_revert a))
Proof
  strip_tac >> irule peak_scope_step_no_restore >>
  Cases_on `compile_empty_revert a` >>
  mp_tac (Q.SPEC `a` (REWRITE_RULE [peak_expr_stage_def]
    (Q.INST [`t` |-> `t`, `p` |-> `{}:string set`] peak_expr_stage_empty_revert))) >>
  mp_tac (Q.SPECL [`a`, `q`, `r`] (REWRITE_RULE [emit_avoids_operand_def]
    (Q.INST [`v` |-> `""`] emit_avoids_operand_empty_revert))) >>
  simp[peak_expr_step_def, not_fresh_at_def, exprLoweringPropsTheory.ci_mono_def]
QED

Theorem peak_linear_dispatch_prefix_frame:
  compile_state_ok a /\ fb IN t ==>
  peak_target_emit_step t a (SND (compile_linear_dispatch_prefix fb a)) /\
  EVERY (\i. i.inst_opcode <> SETFMP)
    (added_insts a (SND (compile_linear_dispatch_prefix fb a)))
Proof
  strip_tac >>
  `peak_expr_stage t {} (compile_linear_dispatch_prefix fb)` by
    (simp[compile_linear_dispatch_prefix_def] >> peak_stage_tac []) >>
  fs[peak_expr_stage_def, peak_expr_step_def]
QED

Theorem peak_scope_selector_case:
  compile_state_ok a /\ shape_base_state a /\ plain_operand a method /\
  lbl IN t /\ jump_label_ok lbl /\ label_external a lbl /\
  (!st. compile_state_ok st /\ shape_base_state st ==>
    peak_scope_step {} st (SND (action st))) /\
  peak_stmt_decode [] {} {} action ==>
  peak_scope_step t a (SND (compile_selector_case method sel lbl action a))
Proof
  strip_tac >>
  `peak_scope_program t {lbl} (\st. plain_operand st method)
      (compile_selector_case method sel lbl action)` suffices_by
    simp[peak_scope_program_def] >>
  simp[compile_selector_case_def, comp_ignore_bind_def, comp_bind_assoc,
       fragFuelTheory.comp_bind_return] >>
  irule peak_scope_program_op >>
  simp(peak_extend_window_targets_mk_inst :: peak_scope_stable_rules @ peak_scope_emit_rules) >>
  conj_tac >- (rpt strip_tac >> Cases_on `method` >> gvs[plain_operand_def,
      stackPlanTypesTheory.is_label_operand_def]) >>
  gen_tac >> BETA_TAC >>
  irule peak_scope_program_fresh >> simp peak_scope_stable_rules >>
  rpt strip_tac >> BETA_TAC >>
  PURE_REWRITE_TAC [GSYM comp_ignore_bind_def] >>
  ho_match_mp_tac peak_scope_program_jnz >>
  simp[jump_label_ok_def, peak_scope_plain_stable] >>
  irule peak_scope_program_block >>
  simp[jump_label_ok_def, pred_setTheory.DELETE_INSERT, pred_setTheory.DELETE_NON_ELEMENT_RWT,
       peak_scope_plain_stable] >>
  simp[peak_scope_program_def, comp_ignore_bind_def, comp_bind_def, pairTheory.UNCURRY] >>
  qx_gen_tac `st` >> strip_tac >> Cases_on `action st` >>
  rename1 `action st = (x,b)` >>
  `peak_scope_step (l INSERT t) st b` by
    (irule peak_scope_step_widen >> qexists_tac `{}` >> simp[] >>
     qpat_x_assum `!st. _ ==> peak_scope_step _ _ _` (qspec_then `st` mp_tac) >> simp[]) >>
  `peak_target_region_step (\chunk k. T) {} {} st b` by
    metis_tac[peak_stmt_decode_apply, EVERY_DEF, pred_setTheory.NOT_IN_EMPTY, pairTheory.SND] >>
  `label_external b l /\ compile_state_ok b` by
    metis_tac[peak_stmt_step_ok, peak_stmt_step_external, pred_setTheory.NOT_IN_EMPTY] >>
  simp[comp_return_def] >> irule peak_scope_step_append_avoiding >>
  qexists_tac `b` >> simp[] >>
  Cases_on `new_block l b` >> drule compilerInstructionSuffixTheory.added_insts_new_block >>
  strip_tac >> simp[] >>
  irule peak_scope_step_no_restore >>
  fs[exprLoweringPropsTheory.ci_mono_def] >>
  `l IN l INSERT t` by simp[] >>
  metis_tac[cj 15 peak_target_emit_step_rules]
QED
