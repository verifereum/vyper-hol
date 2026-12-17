Theory extendRestoreEmitOutputs
Ancestors
  extendRestoreDecodeCopy exprLowering exprLoweringProps compileEnv emitHelper context
  venomInst vyperAST option list pred_set fragFuel[qualified]

Theorem extend_emit_outputs_reserved[local]:
  set reserved = set extra /\ extend_copy_outputs reserved m ==>
  extend_copy_outputs extra m
Proof
  simp[extend_copy_outputs_def, extend_copy_output_frame_def, EVERY_MEM,
       Once EXTENSION] >> metis_tac[]
QED

Theorem extend_emit_merge_then[simp]:
  !vars args reserved. extend_copy_outputs (MAP THE (FILTER IS_SOME vars) ++ reserved)
    (merge_then_edge vars args)
Proof
  Induct >> gen_tac >> Cases_on `args` >> simp[merge_then_edge_def] >>
  rename1 `merge_then_edge (opt::vars) (arg::rest)` >>
  Cases_on `opt` >> simp[merge_then_edge_def] >> rpt gen_tac >>
  rename1 `emit_inst ASSIGN [arg] [out]` >>
  irule extend_copy_outputs_ignore >> simp[] >>
  qpat_x_assum `!args reserved. _` (qspecl_then [`rest`, `out::reserved`] mp_tac) >>
  strip_tac >> irule extend_emit_outputs_reserved >>
  qexists_tac `MAP THE (FILTER IS_SOME vars) ++ out::reserved` >>
  simp[LIST_TO_SET_APPEND, EXTENSION, MEM_APPEND] >> metis_tac[]
QED

Theorem extend_emit_merge_else:
  !lhs rhs reserved k.
    (!vars. extend_copy_outputs (MAP THE (FILTER IS_SOME vars) ++ reserved) (k vars)) ==>
    extend_copy_outputs reserved (comp_bind (merge_else_edge lhs rhs) k)
Proof
  Induct >> gen_tac >> Cases_on `rhs` >>
  simp[merge_else_edge_def, comp_bind_assoc, fragFuelTheory.comp_bind_return] >>
  rpt gen_tac >> strip_tac >>
  TRY (first_assum (ACCEPT_TAC o SIMP_RULE (srw_ss()) [] o Q.SPEC `[]`)) >>
  rename1 `merge_else_edge lhs rhs` >>
  rename1 `if left = right then _ else _` >> Cases_on `left = right` >>
  simp[comp_bind_assoc, fragFuelTheory.comp_bind_return, comp_ignore_bind_def]
  >- (qpat_x_assum `!rhs reserved k. _` irule >> gen_tac >>
      qpat_x_assum `!vars. extend_copy_outputs _ (k vars)`
        (qspec_then `NONE::vars` mp_tac) >> simp[]) >>
  irule extend_copy_outputs_fresh >> gen_tac >> BETA_TAC >>
  irule extend_copy_outputs_bind >> simp[] >>
  qpat_x_assum `!rhs reserved k. _` irule >> gen_tac >>
  qpat_x_assum `!vars. extend_copy_outputs _ (k vars)`
    (qspec_then `SOME ctr::vars` assume_tac) >>
  irule extend_emit_outputs_reserved >>
  qexists_tac `MAP THE (FILTER IS_SOME (SOME ctr::vars)) ++ reserved` >>
  fs[LIST_TO_SET_APPEND, EXTENSION, MEM_APPEND] >> metis_tac[]
QED

fun emit_outputs_let th =
  SIMP_RULE (srw_ss()) [LET_THM, SF ETA_ss]
    (CONV_RULE (RAND_CONV (RAND_CONV
      (REWR_CONV (GSYM ETA_AX) THENC ABS_CONV (REWR_CONV comp_bind_def)))) th);

val extend_emit_bind_let = emit_outputs_let extend_copy_outputs_bind;
val extend_emit_fresh_let = emit_outputs_let extend_copy_outputs_fresh;
val extend_emit_merge_else_let = emit_outputs_let (SPEC_ALL extend_emit_merge_else);

fun split_emit_outputs defs =
  rpt (FIRST [CHANGED_TAC (simp[SF ETA_ss, LET_THM, extend_copy_outputs_ignore,
                               extend_copy_outputs_bind, comp_bind_assoc] >> simp defs),
              irule extend_copy_outputs_fresh,
              irule extend_copy_outputs_bind >> conj_tac,
              gen_tac, IF_CASES_TAC, BasicProvers.TOP_CASE_TAC] >> BETA_TAC);

Theorem extend_emit_alloc_buffer[simp]:
  extend_copy_outputs reserved (compile_alloc_buffer n)
Proof
  simp[compile_alloc_buffer_def, extend_copy_outputs_bind]
QED

Theorem extend_emit_lower_value:
  extend_copy_outputs reserved (cfn ce ty e) ==>
  extend_copy_outputs reserved (lower_value cfn ce ty e)
Proof
  simp[lower_value_def, extend_copy_outputs_bind]
QED

Theorem extend_emit_ifexp_arm[simp]:
  extend_copy_outputs reserved (compile_ifexp_arm ce t at v)
Proof
  simp[compile_ifexp_arm_def] >> split_emit_outputs []
QED

Theorem extend_emit_ifexp:
  (!r. extend_copy_outputs r (lower_value cfn ce (BaseT BoolT) cond)) /\
  (!r. extend_copy_outputs r (cfn ce ty yes)) /\
  (!r. extend_copy_outputs r (cfn ce ty no)) ==>
  extend_copy_outputs reserved (compile_expr_body cfn bfn tfn ce ty (IfExp t cond yes no))
Proof
  strip_tac >> CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_expr_body_def, vyperASTTheory.expr_type_def, LET_THM] >>
  Cases_on `is_word_type t` >> simp[] >>
  rpt (FIRST [ho_match_mp_tac extend_emit_fresh_let,
              ho_match_mp_tac extend_emit_merge_else_let,
              ho_match_mp_tac extend_emit_bind_let >> reverse conj_tac] >>
       simp[SF ETA_ss] >> rpt gen_tac >> BETA_TAC) >>
  simp[SF ETA_ss, extend_copy_outputs_ignore, extend_copy_outputs_bind] >>
  simp[extend_copy_outputs_def, extend_copy_output_frame_def, ci_mono_refl,
       loweringShapeDefsTheory.added_insts_def]
QED

Theorem extend_emit_bool_chain:
  (!e. MEM e es ==> extend_copy_outputs (result::reserved) (cfn ce (BaseT BoolT) e)) ==>
  extend_copy_outputs (result::reserved) (compile_bool_chain_ops cfn ce is_and result exit_lbl es)
Proof
  Cases_on `is_and` >> Induct_on `es` >> simp[compile_bool_chain_ops_def] >>
  Cases_on `es` >> simp[compile_bool_chain_ops_def] >>
  rpt strip_tac >> split_emit_outputs [extend_emit_lower_value, comp_ignore_bind_def] >>
  fs[extend_emit_lower_value] >> metis_tac[extend_emit_lower_value]
QED

Theorem extend_emit_cond[local,simp]:
  extend_copy_outputs r (if guard then m else n) <=>
  if guard then extend_copy_outputs r m else extend_copy_outputs r n
Proof
  Cases_on `guard` >> simp[]
QED

Theorem extend_emit_array_membership_loop:
  (!r a. extend_copy_outputs r (loader a)) ==>
  extend_copy_outputs reserved
    (compile_array_membership_loop needle arr len elem offset loader bound is_in)
Proof
  strip_tac >>
  `!r. extend_copy_outputs r (case bound of NONE => return () | SOME cap =>
     do inv <- emit_op GT [len; Lit (n2w cap)]; valid <- emit_op ISZERO [inv];
        emit_inst ASSERT [valid] [] od)` by
    (Cases_on `bound` >> simp[extend_copy_outputs_bind]) >>
  simp[compile_array_membership_loop_def] >>
  rpt (FIRST [irule extend_copy_outputs_fresh >> gen_tac,
              irule extend_copy_outputs_bind >> reverse conj_tac,
              irule extend_copy_outputs_ignore >> reverse conj_tac] >>
       BETA_TAC >> simp[] >> rpt gen_tac) >>
  simp[]
QED
