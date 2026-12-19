(*
 * MakeSSA keeps revert-forward pairs: a block's instruction at index k
 * that is half of a revert forwarding (RETURNDATACOPY then REVERT, with
 * only ASSIGNs between and operands equal up to ASSIGN copies) is still
 * one at the same instruction of the output block, which sits
 * LENGTH bb' - LENGTH bb further on (the inserted PHIs). The sorted
 * PARAMs all precede the pair already, and leave its positions fixed.
 *
 * Intuition: PHI insertion only prepends PHIs, cleanup only rewrites the
 * leading PHI prefix (keeping its length), and renaming keeps opcodes and
 * maps the variables at each program point injectively (an original
 * spelling or a fresh supply name), so the ASSIGN chains that
 * same_after_assigns and resolve_block_assigns follow are renamed alike.
 *)
Theory makeSsaCurrentRevertForward
Ancestors
  makeSsaCurrentPlacementDefs
  makeSsaDefs contextCodegenRel venomWf cfgWf venomInst irSupply
  unitShapeDefs o1PassContract makeSsaRfTransport makeSsaPresortCertificate
  makeSsaPresortRf makeSsaPresortShape makeSsaOrderRf makeSsaOrderBasic
  makeSsaOrder passSimulationProps venomExecProofs sorting list

Theorem make_ssa_current_fn_revert_forward_at:
  make_ssa_precondition fn /\ fn_inst_wf fn /\ wf_function fn /\
  first_block_no_preds fn /\ first_block_no_phi fn /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  make_ssa_current_fn s fn = (fn',s') /\
  lookup_block l fn.fn_blocks = SOME bb /\
  lookup_block l fn'.fn_blocks = SOME bb' /\
  revert_forward_at bb k ==>
  LENGTH bb.bb_instructions <= LENGTH bb'.bb_instructions /\
  revert_forward_at bb'
    (k + (LENGTH bb'.bb_instructions - LENGTH bb.bb_instructions))
Proof
  strip_tac >>
  `all_reachable fn` by fs[make_ssa_precondition_def] >>
  `?eb. entry_block fn = SOME eb` by
    (Cases_on `fn.fn_blocks` >>
     gvs[wf_function_def, fn_has_entry_def, entry_block_def]) >>
  drule_all make_ssa_presort_certificate_exists >> strip_tac >>
  fs[lookup_block_map, make_ssa_order_block_label] >>
  rename1 `lookup_block l fn0.fn_blocks = SOME mid` >>
  drule_all make_ssa_presort_rf_certificate >> strip_tac >>
  drule_all rf_phase_certificate_at >> strip_tac >>
  `LENGTH (make_ssa_order_block mid).bb_instructions = LENGTH mid.bb_instructions` by
    metis_tac[make_ssa_order_block_insts_perm, PERM_LENGTH] >>
  `bb_well_formed mid` by
    (`EVERY bb_well_formed fn.fn_blocks` by fs[wf_function_def, EVERY_MEM] >>
     drule_all current_structural_certificate_blocks_well_formed >>
     simp[EVERY_MEM] >> metis_tac[lookup_block_MEM]) >>
  simp[] >> irule make_ssa_order_revert_forward_at >> simp[] >>
  `k + LENGTH mid.bb_instructions - LENGTH bb.bb_instructions =
   k + (LENGTH mid.bb_instructions - LENGTH bb.bb_instructions)` by decide_tac >>
  asm_rewrite_tac[]
QED
