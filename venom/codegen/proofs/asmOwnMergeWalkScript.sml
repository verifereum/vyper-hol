(* Compose the merge walk from its one-rename refinement interface. *)
Theory asmOwnMergeWalk
Ancestors
  staticAbortOptMergeJumpdestsWalk finalizerContractOwn asmSymOwnCode asmOptimizer asmSem list

Theorem merge_jumpdests_walk_refines_own_under:
  (!pre x y next third more.
    (next = AsmLabel y /\ y <> x \/
     next = AsmPushLabel y /\ third = AsmOp "JUMP") ==>
    asm_refines_own (pre ++ AsmLabel x :: next :: third :: more)
      (MAP (rename_push_label x y)
        (pre ++ AsmLabel x :: next :: third :: more))) ==>
  !n done rest changed. LENGTH rest = n ==>
    asm_refines_own (REVERSE done ++ rest)
      (FST (merge_jumpdests_walk done rest changed))
Proof
  strip_tac >>
  mp_tac (Q.SPEC `asm_refines_own` merge_jumpdests_walk_preserves_preorder) >>
  impl_tac
  >- (rpt conj_tac
      >- simp[asm_refines_own_refl]
      >- metis_tac[asm_refines_own_trans] >>
      first_assum ACCEPT_TAC) >>
  simp[]
QED
