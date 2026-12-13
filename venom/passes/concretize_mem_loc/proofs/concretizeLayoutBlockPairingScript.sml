Theory concretizeLayoutBlockPairing
Ancestors passTransform concretizeStepStructure passSharedProps passSharedDefs passSimulationDefs
  venomExecSemantics venomInst analysisSimProofsBase indexedLists
  list rich_list arithmetic venomWf

(* The structural cursor is independent of the ghost-trace cursor. *)
Definition layout_filter_rank_def:
  layout_filter_rank R P xs k = LENGTH (FILTER P (MAP R (TAKE k xs)))
End

Definition layout_block_pair_def:
  layout_block_pair positions bb bb' k k' <=>
    bb' = block_map_transform (concretize_inst_with_positions positions) bb /\
    k' = k
End

Theorem layout_filter_rank_lookup:
  k < LENGTH xs /\ P (R (EL k xs)) ==>
  layout_filter_rank R P xs k < LENGTH (FILTER P (MAP R xs)) /\
  EL (layout_filter_rank R P xs k) (FILTER P (MAP R xs)) = R (EL k xs)
Proof
  qid_spec_tac `k` >> Induct_on `xs` >> simp[layout_filter_rank_def] >>
  Cases_on `k` >> simp[layout_filter_rank_def] >>
  Cases_on `P (R h)` >> simp[layout_filter_rank_def] >>
  fs[layout_filter_rank_def]
QED

Theorem layout_filter_rank_step:
  k < LENGTH xs ==>
  layout_filter_rank R P xs (SUC k) =
    layout_filter_rank R P xs k + (if P (R (EL k xs)) then 1 else 0)
Proof
  qid_spec_tac `k` >> Induct_on `xs` >> simp[layout_filter_rank_def] >>
  Cases_on `k` >> simp[layout_filter_rank_def] >>
  Cases_on `P (R h)` >> simp[layout_filter_rank_def] >>
  fs[layout_filter_rank_def] >> simp[ADD_CLAUSES]
QED

Theorem layout_block_pair_lookup:
  layout_block_pair positions bb bb' k k' /\
  get_instruction bb k = SOME i /\
  (concretize_inst_with_positions positions i).inst_opcode <> NOP ==>
  get_instruction bb' k' = SOME (concretize_inst_with_positions positions i)
Proof
  simp[layout_block_pair_def, get_instruction_def, block_map_transform_def,
       EL_MAP] >> strip_tac >> gvs[]
QED

Theorem layout_block_pair_advance:
  layout_block_pair positions bb bb' k k' /\
  get_instruction bb k = SOME i ==>
  layout_block_pair positions bb bb' (SUC k) (SUC k')
Proof
  simp[layout_block_pair_def]
QED

Theorem layout_filter_rank_phi_entry:
  (!i. i.inst_opcode = PHI ==> R i = i) ==>
  layout_filter_rank R (\i. i.inst_opcode <> NOP) xs
    (phi_prefix_length xs) = phi_prefix_length xs
Proof
  strip_tac >> Induct_on `xs` >> rpt gen_tac >>
  simp[phi_prefix_length_def, layout_filter_rank_def] >>
  Cases_on `h.inst_opcode = PHI`
  >- (`R h = h` by metis_tac[] >>
      simp[phi_prefix_length_def, layout_filter_rank_def] >>
      fs[layout_filter_rank_def]) >>
  simp[phi_prefix_length_def, layout_filter_rank_def]
QED

Theorem layout_block_pair_phi_entry:
  bb_well_formed bb /\
  bb' = block_map_transform (concretize_inst_with_positions positions) bb ==>
  layout_block_pair positions bb bb'
    (phi_prefix_length bb.bb_instructions)
    (phi_prefix_length bb'.bb_instructions)
Proof
  simp[layout_block_pair_def, block_map_transform_def] >>
  strip_tac >> gvs[] >>
  qspec_tac (`bb.bb_instructions`, `xs`) >>
  Induct >> simp[phi_prefix_length_def, concretize_positions_phi]
QED

Theorem layout_block_pair_produce:
  MEM bb fn.fn_blocks /\ bb_well_formed bb ==>
  ?bb'. MEM bb' (concretize_function_with_positions positions fn).fn_blocks /\
    bb'.bb_label = bb.bb_label /\
    layout_block_pair positions bb bb'
      (phi_prefix_length bb.bb_instructions)
      (phi_prefix_length bb'.bb_instructions)
Proof
  strip_tac >>
  qexists `block_map_transform (concretize_inst_with_positions positions) bb` >>
  conj_tac
  >- (simp[concretize_positions_blocks, MEM_MAP] >> metis_tac[]) >>
  simp[concretize_positions_block_label] >>
  irule layout_block_pair_phi_entry >> simp[]
QED

val _ = export_theory();
