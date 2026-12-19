Theory makeSsaCurrentPlacementDefs
Ancestors
  makeSsaDefs venomInst venomWf cfgWf list alist unitShapeDefs[qualified]
  livenessDefs[qualified]

Definition current_frontier_edge_def:
  current_frontier_edge df d f <=>
    ?fs. ALOOKUP df d = SOME fs /\ MEM f fs
End

Definition current_placement_live_def:
  current_placement_live li v f <=>
    ?vs. ALOOKUP li f = SOME vs /\ MEM v vs
End

Inductive current_pruned_reach:
  (!d f. MEM d roots /\ current_frontier_edge df d f /\
     current_placement_live li v f ==>
     current_pruned_reach df li v roots f) /\
  (!d f. current_pruned_reach df li v roots d /\
     current_frontier_edge df d f /\ current_placement_live li v f ==>
     current_pruned_reach df li v roots f)
End

Definition current_actual_inserted_def:
  current_actual_inserted fn v l <=>
    ?roots. ALOOKUP (compute_defs (MAP THE (FILTER IS_SOME
      (MAP (\lbl. lookup_block lbl fn.fn_blocks) (current_dom_postorder fn)))))
      v = SOME roots /\
      current_pruned_reach (current_frontier_map fn)
        (select_current_live_in (blocks_have_leading_phi fn.fn_blocks)
          (liveness_analyze fn) fn) v roots l
End

Definition make_ssa_retained_phis_non_degenerate_def:
  make_ssa_retained_phis_non_degenerate fn <=>
    !bb inst out.
      MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
      inst.inst_opcode = PHI /\ inst.inst_outputs = [out] /\
      (current_actual_inserted fn out bb.bb_label \/
       ?l. MEM (l,out) (phi_pairs inst.inst_operands)) ==>
      ?l1 v1 l2 v2.
        MEM (l1,v1) (phi_pairs inst.inst_operands) /\
        MEM (l2,v2) (phi_pairs inst.inst_operands) /\
        v1 <> out /\ v2 <> out /\ v1 <> v2
End

Definition make_ssa_precondition_def:
  make_ssa_precondition fn <=>
    all_reachable fn /\ fn_defs_reach_uses fn /\
    fn_phi_operands_single_def fn /\ fn_phis_cover_preds fn /\
    fn_phi_outputs_single_def fn /\ make_ssa_retained_phis_non_degenerate fn /\
    (!bb inst. MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
       inst.inst_opcode = PHI ==>
       ALL_DISTINCT (MAP FST (phi_pairs inst.inst_operands)) /\
       !l v. MEM (l,v) (phi_pairs inst.inst_operands) ==>
         fn_cfg_edge fn l bb.bb_label)
End

Theorem fn_phis_non_degenerate_retained:
  fn_phis_non_degenerate fn ==> make_ssa_retained_phis_non_degenerate fn
Proof
  simp[venomWfTheory.fn_phis_non_degenerate_def,
       make_ssa_retained_phis_non_degenerate_def, fn_insts_def,
       unitShapeDefsTheory.MEM_fn_insts_blocks_iff] >>
  metis_tac[]
QED
