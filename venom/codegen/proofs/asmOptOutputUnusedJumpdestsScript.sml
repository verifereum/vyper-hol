Theory asmOptOutputUnusedJumpdests
Ancestors
  asmOptimizer asmWf asmIR list rich_list combin

Overload out_resolved[local] = ``\p.
  !l. MEM l (asm_label_refs p) ==> MEM (AsmLabel l) p \/ MEM (AsmDataHeader l) p``

(* Only code-label definitions can be deleted. In particular the used set
   stays fixed throughout the walk, and no reference is lost. *)
Triviality unused_jumpdests_filter_projections:
  !used p.
    FILTER is_data_inst (FILTER ($~ o asm_unused_label used) p) =
      FILTER is_data_inst p /\
    asm_label_refs (FILTER ($~ o asm_unused_label used) p) = asm_label_refs p
Proof
  gen_tac >> Induct_on `p` >- simp[] >>
  Cases_on `h` >> gvs[asm_unused_label_def, is_data_inst_def, asm_label_refs_def] >>
  IF_CASES_TAC >> simp[is_data_inst_def]
QED

Theorem prune_unused_jumpdests_output_views:
  !p.
    sublist (FST (prune_unused_jumpdests p)) p /\ FILTER is_data_inst (FST (prune_unused_jumpdests p)) = FILTER is_data_inst p /\
    (out_resolved p ==> out_resolved (FST (prune_unused_jumpdests p)))
Proof
  simp[prune_unused_jumpdests_def, FILTER_sublist,
       unused_jumpdests_filter_projections] >>
  rw[MEM_FILTER, asm_unused_label_def] >>
  first_x_assum drule >> strip_tac >> simp[]
QED
