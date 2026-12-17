Theory o1DftOpcodePreservation
Ancestors
  dftDefs dftStructural venomInst venomEffects passSharedDefs ctxLookupAgreeHelpers list finite_map
Libs
  pairLib

(* DFT selects source instructions, possibly flipping a flippable opcode. *)
Theorem dft_block_opcode_predicate[local]:
  (!i. is_flippable i.inst_opcode /\ P i.inst_opcode ==>
       P (flip_operands i).inst_opcode) /\
  EVERY (\i. P i.inst_opcode) bb.bb_instructions ==>
  EVERY (\i. P i.inst_opcode) (dft_block order bb).bb_instructions
Proof
  simp[EVERY_MEM] >> rpt strip_tac >>
  Cases_on `is_pseudo i.inst_opcode`
  >- (`MEM i (FILTER (\i. is_pseudo i.inst_opcode)
                  (dft_block order bb).bb_instructions)` by simp[MEM_FILTER] >>
      qpat_x_assum `MEM i (FILTER _ _)` mp_tac >>
      rewrite_tac[dft_block_phis] >> simp[MEM_FILTER] >> metis_tac[]) >>
  `MEM i (FILTER (\i. ~is_pseudo i.inst_opcode)
                (dft_block order bb).bb_instructions)` by simp[MEM_FILTER] >>
  drule dft_block_from_orig >> simp[from_block_def] >> metis_tac[]
QED

Theorem dft_fn_opcode_predicate:
  (!i. is_flippable i.inst_opcode /\ P i.inst_opcode ==>
       P (flip_operands i).inst_opcode) /\
  (!i. MEM i (fn_insts fn) ==> P i.inst_opcode) ==>
  !i. MEM i (fn_insts (dft_fn fn)) ==> P i.inst_opcode
Proof
  simp[GSYM EVERY_MEM, fn_insts_def, fn_insts_EVERY_block, dft_fn_def] >>
  pairarg_tac >> gvs[] >> strip_tac >>
  `EVERY (\bb. EVERY (\i. P i.inst_opcode) bb.bb_instructions)
     (FST
       (FUNPOW
         (dft_loop_step (cfg_analyze fn) (liveness_analyze fn) fn)
         (LENGTH fn.fn_blocks * LENGTH fn.fn_blocks)
         (<| dls_blocks := fn.fn_blocks; dls_from_to := FEMPTY;
              dls_last_order := FEMPTY |>,
          (cfg_analyze fn).cfg_dfs_post, F))).dls_blocks` by
    (irule dft_loop_preserves_block_property >>
     simp[] >> metis_tac[dft_block_opcode_predicate]) >>
  gvs[]
QED

Theorem dft_flip_opcode_absence[local]:
  (op = RETURNDATACOPY \/ op = CREATE \/ op = CREATE2) /\
  is_flippable inst.inst_opcode /\ inst.inst_opcode <> op ==>
  (flip_operands inst).inst_opcode <> op
Proof
  rpt strip_tac >>
  namedCases_on `inst.inst_operands` ["", "operand operands"] >>
  fs[flip_operands_def] >>
  namedCases_on `operands` ["", "operand2 remaining"] >>
  fs[flip_operands_def] >>
  Cases_on `remaining` >> fs[flip_operands_def] >>
  Cases_on `inst.inst_opcode` >>
  gvs[is_flippable_def, is_commutative_def, is_comparator_def,
      flip_comparison_opcode_def]
QED

Theorem dft_fn_opcode_absence:
  (op = RETURNDATACOPY \/ op = CREATE \/ op = CREATE2) /\
  (!i. MEM i (fn_insts fn) ==> i.inst_opcode <> op) ==>
  !i. MEM i (fn_insts (dft_fn fn)) ==> i.inst_opcode <> op
Proof
  strip_tac >> ho_match_mp_tac dft_fn_opcode_predicate >>
  metis_tac[dft_flip_opcode_absence]
QED
