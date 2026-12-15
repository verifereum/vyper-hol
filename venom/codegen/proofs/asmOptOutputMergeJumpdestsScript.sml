Theory asmOptOutputMergeJumpdests
Ancestors
  asmOptMergeJumpdests staticAbortOptMergeJumpdestsWalk asmOptimizer asmIR list rich_list

Overload out_mask[local] = ``\b i. case i of
    AsmOp _ => AsmOp ""
  | AsmPushLabel _ => if b then AsmOp "" else i
  | _ => i``
Overload out_shell_t[local] = rhs (concl (SIMP_CONV (srw_ss()) [] ``MAP (out_mask T)``))
Overload out_resolved[local] = ``\p.
  !l. MEM l (asm_label_refs p) ==> MEM (AsmLabel l) p \/ MEM (AsmDataHeader l) p``

Triviality rename_output_shell:
  out_shell_t (MAP (rename_push_label x y) p) = out_shell_t p
Proof
  Induct_on `p` >> simp[] >> Cases_on `h` >> rw[rename_push_label_def]
QED

Triviality rename_output_resolved:
  (MEM (AsmLabel y) p \/ MEM y (asm_label_refs p)) /\ out_resolved p ==>
  out_resolved (MAP (rename_push_label x y) p)
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
  simp[mem_rename, asm_label_refs_def, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >>
  rename1 `MEM i p` >>
  Cases_on `i = AsmPushLabel x`
  >- (gvs[rename_push_label_def] >> metis_tac[]) >>
  `rename_push_label x y i = i` by
    (Cases_on `i` >> gvs[rename_push_label_def]) >>
  qpat_assum `!lbl. MEM lbl (asm_label_refs p) ==> _` irule >>
  simp[asm_label_refs_def, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  qexists_tac `i` >> fs[]
QED

(* Scanning only moves an instruction across the accumulator boundary;
   a rename is the only step that changes the logical program. *)
Theorem merge_jumpdests_walk_relation:
  !R. (!p. R p p) /\
      (!x y p q. (MEM (AsmLabel y) p \/ MEM y (asm_label_refs p)) /\
                 R (MAP (rename_push_label x y) p) q ==> R p q) ==>
      !done rest changed.
        R (REVERSE done ++ rest) (FST (merge_jumpdests_walk done rest changed))
Proof
  gen_tac >> strip_tac >> rpt gen_tac >>
  qspec_then `\p p'. !q. R p' q ==> R p q` mp_tac
    staticAbortOptMergeJumpdestsWalkTheory.merge_jumpdests_walk_preserves_preorder >>
  BETA_TAC >> impl_tac
  >- (rpt conj_tac
      >- simp[]
      >- metis_tac[] >>
      rpt strip_tac >>
      qpat_x_assum `!x y p q. _` irule >>
      goal_assum (drule_at Any) >>
      gvs[asm_label_refs_def]) >>
  disch_then (qspecl_then [`LENGTH rest`, `done`, `rest`, `changed`] mp_tac) >>
  simp[] >> metis_tac[]
QED

Triviality merge_jumpdests_walk_output_views:
  !done rest changed.
    out_shell_t (FST (merge_jumpdests_walk done rest changed)) =
      out_shell_t (REVERSE done ++ rest) /\
    (out_resolved (REVERSE done ++ rest) ==>
     out_resolved (FST (merge_jumpdests_walk done rest changed)))
Proof
  qspec_then `\p q. out_shell_t q = out_shell_t p /\
                     (out_resolved p ==> out_resolved q)`
    (irule o BETA_RULE) merge_jumpdests_walk_relation >>
  conj_tac >- simp[] >>
  rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac assume_tac)) >>
  conj_tac >- metis_tac[rename_output_shell] >>
  metis_tac[rename_output_resolved]
QED

Theorem merge_jumpdests_output_views:
  !p. out_shell_t (FST (merge_jumpdests p)) = out_shell_t p /\
      (out_resolved p ==> out_resolved (FST (merge_jumpdests p)))
Proof
  gen_tac >> simp[merge_jumpdests_def] >>
  qspecl_then [`[]`, `p`, `F`] mp_tac merge_jumpdests_walk_output_views >> simp[]
QED
