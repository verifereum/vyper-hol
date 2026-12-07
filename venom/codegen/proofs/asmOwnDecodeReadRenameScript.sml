(* A selected read preserves the control-label rename and spill relation. *)
Theory asmOwnDecodeReadRename
Ancestors
  asmOwnDecodeReadValue asmOptMergeJumpdests asmSymSem asmSem list

Theorem own_decode_read_value_rename:
  rn_rel x y s t /\ s.sym_stack = Val off :: stk ==>
  ?stk'. t.sym_stack = Val off :: stk' /\
    !w. rn_rel x y (own_decode_read_value off w s) (own_decode_read_value off w t)
Proof
  strip_tac >>
  qpat_x_assum `rn_rel _ _ _ _` mp_tac >>
  Cases_on `t.sym_stack` >> simp[rn_rel_def, sv_rel_val] >> strip_tac >>
  simp[own_decode_read_value_def, asm_next_def]
QED

Theorem own_decode_read_result_rename:
  rn_rel x y s t /\ s.sym_stack = MAP Val (own_decode_read_args off read_size) ++ stk ==>
  ?rest. t.sym_stack = MAP Val (own_decode_read_args off read_size) ++ rest /\
    !w. rn_rel x y (own_decode_read_result off read_size w s)
                 (own_decode_read_result off read_size w t)
Proof
  Cases_on `read_size` >> simp[own_decode_read_args_def, own_decode_read_result_def]
  >- metis_tac[own_decode_read_value_rename] >>
  strip_tac >>
  qpat_x_assum `rn_rel _ _ _ _` mp_tac >>
  Cases_on `t.sym_stack` >> simp[rn_rel_def, sv_rel_val, LIST_REL_CONS1] >>
  strip_tac >> gvs[own_decode_read_result_def, asm_next_def]
QED
