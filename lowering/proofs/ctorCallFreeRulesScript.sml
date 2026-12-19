(* Instruction-predicate boundaries for the compilation state monad. *)
Theory ctorCallFreeRules
Ancestors
  list vyperAST compileEnv venomInst loweringShapeDefs emitHelper

(* The call-free proof's traversal invariant: no call expression.
   constructor_call_free also excludes the precompile builtins, but only in
   the source body: constant substitution can bring a sha256 that does not
   fold (e.g. sha256(uint2str(1))) into the classified constructor body.
   The precompile lowerings emit STATICCALL, never RETURNDATACOPY or INVOKE. *)
Definition expr_call_root_def:
  expr_call_root e <=> ?ty target es d. e = Call ty target es d
End

Definition state_inst_suffix_def:
  state_inst_suffix prefix_len st = DROP prefix_len (state_insts st)
End

Theorem state_inst_suffix_zero[simp]:
  state_inst_suffix 0 st = state_insts st
Proof
  simp[state_inst_suffix_def]
QED

Theorem state_inst_suffix_extend[local]:
  EVERY P (DROP prefix_len xs) /\ P i ==>
  EVERY P (DROP prefix_len (xs ++ [i]))
Proof
  simp[DROP_APPEND, EVERY_APPEND] >>
  Cases_on `prefix_len - LENGTH xs` >> simp[]
QED

Theorem every_state_insts_blocks:
  EVERY P (state_insts st) <=>
  EVERY (\bb. EVERY P bb.bb_instructions) (all_blocks st)
Proof
  simp[state_insts_def, EVERY_FLAT, EVERY_MAP]
QED

Theorem outcomes_free_state_insts:
  EVERY P (state_insts s) <=>
  EVERY (\bb. EVERY P bb.bb_instructions) s.cs_blocks /\
  EVERY P s.cs_current_insts
Proof
  simp[every_state_insts_blocks, all_blocks_def, rich_listTheory.EVERY_REVERSE, EVERY_APPEND]
QED

Theorem every_state_insts_return_suffix:
  EVERY P (state_inst_suffix prefix_len st) ==>
  EVERY P (state_inst_suffix prefix_len (SND (comp_return x st)))
Proof
  simp[comp_return_def]
QED

Theorem every_state_insts_return =
  SIMP_RULE bool_ss [state_inst_suffix_zero]
    (Q.INST [`prefix_len` |-> `0`, `allow_params` |-> `T`] every_state_insts_return_suffix)


Theorem every_state_insts_get_suffix:
  EVERY P (state_inst_suffix prefix_len st) ==>
  EVERY P (state_inst_suffix prefix_len (SND (comp_get st)))
Proof
  simp[comp_get_def]
QED

Theorem every_state_insts_get =
  SIMP_RULE bool_ss [state_inst_suffix_zero]
    (Q.INST [`prefix_len` |-> `0`, `allow_params` |-> `T`] every_state_insts_get_suffix)


Theorem every_state_insts_fresh_var_suffix:
  EVERY P (state_inst_suffix prefix_len st) ==>
  EVERY P (state_inst_suffix prefix_len (SND (fresh_var st)))
Proof
  simp[fresh_var_def, state_inst_suffix_def, state_insts_def, all_blocks_def]
QED

Theorem every_state_insts_fresh_var =
  SIMP_RULE bool_ss [state_inst_suffix_zero]
    (Q.INST [`prefix_len` |-> `0`, `allow_params` |-> `T`] every_state_insts_fresh_var_suffix)


Theorem every_state_insts_fresh_id_suffix:
  EVERY P (state_inst_suffix prefix_len st) ==>
  EVERY P (state_inst_suffix prefix_len (SND (fresh_id st)))
Proof
  simp[fresh_id_def, state_inst_suffix_def, state_insts_def, all_blocks_def]
QED

Theorem every_state_insts_fresh_id =
  SIMP_RULE bool_ss [state_inst_suffix_zero]
    (Q.INST [`prefix_len` |-> `0`, `allow_params` |-> `T`] every_state_insts_fresh_id_suffix)


Theorem every_state_insts_fresh_label_suffix:
  EVERY P (state_inst_suffix prefix_len st) ==>
  EVERY P (state_inst_suffix prefix_len (SND (fresh_label suffix st)))
Proof
  simp[fresh_label_def, state_inst_suffix_def, state_insts_def, all_blocks_def]
QED

Theorem every_state_insts_fresh_label =
  SIMP_RULE bool_ss [state_inst_suffix_zero]
    (Q.INST [`prefix_len` |-> `0`, `allow_params` |-> `T`] every_state_insts_fresh_label_suffix)


Theorem every_state_insts_emit_suffix:
  EVERY P (state_inst_suffix prefix_len st) /\ P inst ==>
  EVERY P (state_inst_suffix prefix_len (SND (emit inst st)))
Proof
  strip_tac >>
  gvs[emit_def, state_inst_suffix_def, state_insts_def, all_blocks_def, APPEND_ASSOC] >>
  irule state_inst_suffix_extend >> simp[]
QED

Theorem every_state_insts_emit =
  SIMP_RULE bool_ss [state_inst_suffix_zero]
    (Q.INST [`prefix_len` |-> `0`, `allow_params` |-> `T`] every_state_insts_emit_suffix)


Theorem every_state_insts_new_block_suffix:
  EVERY P (state_inst_suffix prefix_len st) ==>
  EVERY P (state_inst_suffix prefix_len (SND (new_block label st)))
Proof
  simp[new_block_def, state_inst_suffix_def, state_insts_def, all_blocks_def]
QED

Theorem every_state_insts_new_block =
  SIMP_RULE bool_ss [state_inst_suffix_zero]
    (Q.INST [`prefix_len` |-> `0`, `allow_params` |-> `T`] every_state_insts_new_block_suffix)


Theorem every_state_insts_bind_suffix:
  (!st. EVERY P (state_inst_suffix prefix_len st) ==>
        EVERY P (state_inst_suffix prefix_len (SND (m st)))) /\
  (!x st. EVERY P (state_inst_suffix prefix_len st) ==>
          EVERY P (state_inst_suffix prefix_len (SND (f x st)))) ==>
  !st. EVERY P (state_inst_suffix prefix_len st) ==>
       EVERY P (state_inst_suffix prefix_len (SND (comp_bind m f st)))
Proof
  rpt strip_tac >> Cases_on `m st` >> gvs[comp_bind_def] >>
  metis_tac[pairTheory.SND]
QED

Theorem every_state_insts_bind =
  SIMP_RULE bool_ss [state_inst_suffix_zero]
    (Q.INST [`prefix_len` |-> `0`, `allow_params` |-> `T`] every_state_insts_bind_suffix)


Theorem every_state_insts_ignore_bind_suffix:
  (!st. EVERY P (state_inst_suffix prefix_len st) ==>
        EVERY P (state_inst_suffix prefix_len (SND (m st)))) /\
  (!st. EVERY P (state_inst_suffix prefix_len st) ==>
        EVERY P (state_inst_suffix prefix_len (SND (n st)))) ==>
  !st. EVERY P (state_inst_suffix prefix_len st) ==>
       EVERY P (state_inst_suffix prefix_len (SND (comp_ignore_bind m n st)))
Proof
  simp[comp_ignore_bind_def] >> strip_tac >>
  simp[every_state_insts_bind_suffix]
QED

Theorem every_state_insts_ignore_bind =
  SIMP_RULE bool_ss [state_inst_suffix_zero]
    (Q.INST [`prefix_len` |-> `0`, `allow_params` |-> `T`] every_state_insts_ignore_bind_suffix)


Theorem every_state_insts_emit_inst_suffix:
  (!id. P (mk_inst id opc ops outs)) /\ EVERY P (state_inst_suffix prefix_len st) ==>
  EVERY P (state_inst_suffix prefix_len (SND (emit_inst opc ops outs st)))
Proof
  strip_tac >>
  gvs[emit_inst_def, comp_bind_def, fresh_id_def, emit_def,
       state_inst_suffix_def, state_insts_def, all_blocks_def, APPEND_ASSOC] >>
  irule state_inst_suffix_extend >> simp[]
QED

Theorem every_state_insts_emit_inst =
  SIMP_RULE bool_ss [state_inst_suffix_zero]
    (Q.INST [`prefix_len` |-> `0`, `allow_params` |-> `T`] every_state_insts_emit_inst_suffix)


Theorem every_state_insts_emit_void_suffix:
  (!id. P (mk_inst id opc ops [])) /\ EVERY P (state_inst_suffix prefix_len st) ==>
  EVERY P (state_inst_suffix prefix_len (SND (emit_void opc ops st)))
Proof
  strip_tac >>
  gvs[emit_void_def, comp_bind_def, fresh_id_def, emit_def,
       state_inst_suffix_def, state_insts_def, all_blocks_def, APPEND_ASSOC] >>
  irule state_inst_suffix_extend >> simp[]
QED

Theorem every_state_insts_emit_void =
  SIMP_RULE bool_ss [state_inst_suffix_zero]
    (Q.INST [`prefix_len` |-> `0`, `allow_params` |-> `T`] every_state_insts_emit_void_suffix)


Theorem every_state_insts_emit_op_suffix:
  (!id out. P (mk_inst id opc ops [out])) /\ EVERY P (state_inst_suffix prefix_len st) ==>
  EVERY P (state_inst_suffix prefix_len (SND (emit_op opc ops st)))
Proof
  strip_tac >>
  gvs[emit_op_def, comp_bind_def, comp_ignore_bind_def, comp_return_def,
       fresh_id_def, fresh_var_def, emit_def, state_inst_suffix_def,
       state_insts_def, all_blocks_def, APPEND_ASSOC] >>
  irule state_inst_suffix_extend >> simp[]
QED

Theorem every_state_insts_emit_op =
  SIMP_RULE bool_ss [state_inst_suffix_zero]
    (Q.INST [`prefix_len` |-> `0`, `allow_params` |-> `T`] every_state_insts_emit_op_suffix)


Theorem every_state_insts_fresh_vars_suffix:
  !n st. EVERY P (state_inst_suffix prefix_len st) ==>
  EVERY P (state_inst_suffix prefix_len (SND (fresh_vars n st)))
Proof
  Induct >> simp[fresh_vars_def, every_state_insts_return_suffix] >>
  simp[every_state_insts_bind_suffix, every_state_insts_fresh_var_suffix,
       every_state_insts_return_suffix]
QED

Theorem every_state_insts_fresh_vars =
  SIMP_RULE bool_ss [state_inst_suffix_zero]
    (Q.INST [`prefix_len` |-> `0`, `allow_params` |-> `T`] every_state_insts_fresh_vars_suffix)


Theorem every_state_insts_empty_suffix:
  st.cs_blocks = [] /\ st.cs_current_insts = [] ==>
  EVERY P (state_inst_suffix prefix_len st)
Proof
  simp[state_inst_suffix_def, state_insts_def, all_blocks_def]
QED

Theorem every_state_insts_empty =
  SIMP_RULE bool_ss [state_inst_suffix_zero]
    (Q.INST [`prefix_len` |-> `0`, `allow_params` |-> `T`] every_state_insts_empty_suffix)


Theorem opcode_every_emit_inst_suffix:
  P opc /\
  EVERY (\i. P i.inst_opcode)
        (state_inst_suffix prefix_len st) ==>
  EVERY (\i. P i.inst_opcode)
        (state_inst_suffix prefix_len (SND (emit_inst opc ops outs st)))
Proof
  strip_tac >> irule every_state_insts_emit_inst_suffix >> simp[mk_inst_def]
QED

Theorem opcode_every_emit_inst =
  SIMP_RULE bool_ss [state_inst_suffix_zero]
    (Q.INST [`prefix_len` |-> `0`, `allow_params` |-> `T`] opcode_every_emit_inst_suffix)


Theorem call_free_emit_inst:
  opc <> RETURNDATACOPY /\ opc <> INVOKE /\ opc <> CREATE /\ opc <> CREATE2 /\
  EVERY (\i. i.inst_opcode <> RETURNDATACOPY /\ i.inst_opcode <> INVOKE /\ i.inst_opcode <> CREATE /\ i.inst_opcode <> CREATE2)
        (state_insts st) ==>
  EVERY (\i. i.inst_opcode <> RETURNDATACOPY /\ i.inst_opcode <> INVOKE /\ i.inst_opcode <> CREATE /\ i.inst_opcode <> CREATE2)
        (state_insts (SND (emit_inst opc ops outs st)))
Proof
  mp_tac (Q.INST [`P` |-> `\opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\ opc <> CREATE /\ opc <> CREATE2`] opcode_every_emit_inst) >> simp[]
QED

Theorem opcode_every_emit_void_suffix:
  P opc /\
  EVERY (\i. P i.inst_opcode)
        (state_inst_suffix prefix_len st) ==>
  EVERY (\i. P i.inst_opcode)
        (state_inst_suffix prefix_len (SND (emit_void opc ops st)))
Proof
  strip_tac >> irule every_state_insts_emit_void_suffix >> simp[mk_inst_def]
QED

Theorem opcode_every_emit_void =
  SIMP_RULE bool_ss [state_inst_suffix_zero]
    (Q.INST [`prefix_len` |-> `0`, `allow_params` |-> `T`] opcode_every_emit_void_suffix)


Theorem call_free_emit_void:
  opc <> RETURNDATACOPY /\ opc <> INVOKE /\ opc <> CREATE /\ opc <> CREATE2 /\
  EVERY (\i. i.inst_opcode <> RETURNDATACOPY /\ i.inst_opcode <> INVOKE /\ i.inst_opcode <> CREATE /\ i.inst_opcode <> CREATE2)
        (state_insts st) ==>
  EVERY (\i. i.inst_opcode <> RETURNDATACOPY /\ i.inst_opcode <> INVOKE /\ i.inst_opcode <> CREATE /\ i.inst_opcode <> CREATE2)
        (state_insts (SND (emit_void opc ops st)))
Proof
  mp_tac (Q.INST [`P` |-> `\opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\ opc <> CREATE /\ opc <> CREATE2`] opcode_every_emit_void) >> simp[]
QED

Theorem opcode_every_emit_op_suffix:
  P opc /\
  EVERY (\i. P i.inst_opcode)
        (state_inst_suffix prefix_len st) ==>
  EVERY (\i. P i.inst_opcode)
        (state_inst_suffix prefix_len (SND (emit_op opc ops st)))
Proof
  strip_tac >> irule every_state_insts_emit_op_suffix >> simp[mk_inst_def]
QED

Theorem opcode_every_emit_op =
  SIMP_RULE bool_ss [state_inst_suffix_zero]
    (Q.INST [`prefix_len` |-> `0`, `allow_params` |-> `T`] opcode_every_emit_op_suffix)


Theorem every_state_insts_emit_multi_op_suffix:
  (!id outs. P (mk_inst id opc ops outs)) ==>
  !st. EVERY P (state_inst_suffix prefix_len st) ==>
    EVERY P (state_inst_suffix prefix_len (SND (emit_multi_op opc ops n st)))
Proof
  strip_tac >> simp[emit_multi_op_def] >>
  ho_match_mp_tac every_state_insts_bind_suffix >>
  simp[every_state_insts_fresh_vars_suffix] >> gen_tac >>
  ho_match_mp_tac every_state_insts_ignore_bind_suffix >>
  simp[every_state_insts_emit_inst_suffix, every_state_insts_return_suffix]
QED

Theorem every_state_insts_emit_multi_op =
  SIMP_RULE bool_ss [state_inst_suffix_zero]
    (Q.INST [`prefix_len` |-> `0`, `allow_params` |-> `T`] every_state_insts_emit_multi_op_suffix)


Theorem call_free_emit_op:
  opc <> RETURNDATACOPY /\ opc <> INVOKE /\ opc <> CREATE /\ opc <> CREATE2 /\
  EVERY (\i. i.inst_opcode <> RETURNDATACOPY /\ i.inst_opcode <> INVOKE /\ i.inst_opcode <> CREATE /\ i.inst_opcode <> CREATE2)
        (state_insts st) ==>
  EVERY (\i. i.inst_opcode <> RETURNDATACOPY /\ i.inst_opcode <> INVOKE /\ i.inst_opcode <> CREATE /\ i.inst_opcode <> CREATE2)
        (state_insts (SND (emit_op opc ops st)))
Proof
  mp_tac (Q.INST [`P` |-> `\opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\ opc <> CREATE /\ opc <> CREATE2`] opcode_every_emit_op) >> simp[]
QED
