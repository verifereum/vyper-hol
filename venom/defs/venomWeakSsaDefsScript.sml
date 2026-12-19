Theory venomWeakSsaDefs
Ancestors
  venomWf venomWfProps venomInst list pair

(* PHIs may retain inputs for edges that were removed. *)
Definition ssa_weak_def:
  ssa_weak fn <=>
    ssa_form fn /\ fn_defs_reach_uses fn /\ fn_phis_cover_preds fn /\
    !bb inst. MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
              inst.inst_opcode = PHI ==>
              ALL_DISTINCT (MAP FST (phi_pairs inst.inst_operands))
End

Theorem wf_ssa_ssa_weak:
  wf_function fn /\ wf_ssa fn ==> ssa_weak fn
Proof
  strip_tac >>
  `fn_defs_reach_uses fn` by metis_tac[wf_ssa_defs_reach_uses] >>
  fs[wf_ssa_def, ssa_weak_def, fn_phis_cover_preds_def, def_dominates_uses_def] >>
  rpt strip_tac >> res_tac >> gvs[phi_edge_uses_wf_def] >>
  metis_tac[FST, PAIR]
QED
