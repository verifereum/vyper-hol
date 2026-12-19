Theory basePtrConvergenceTransfer
Ancestors
  basePtrConvergenceOrder basePtrDefs basePtrProofs venomInst
  finite_map list pred_set

(* An enabled non-PHI write, including writes whose value is unchanged.
   No-op arithmetic branches are deliberately not constructors. *)
Inductive bp_write:
[~allocation:]
  (!i r out. bp_inst_output i = SOME out /\ MEM i.inst_opcode [ALLOCA; DALLOCA; BUMP] ==>
     bp_write i r [ptr_from_alloca i])
[~assign:]
  (!i r out src. bp_inst_output i = SOME out /\ i.inst_opcode = ASSIGN /\
     i.inst_operands = [Var src] ==>
     bp_write i r (bp_get_ptrs r src))
[~add_lit:]
  (!i r out src n. bp_inst_output i = SOME out /\ i.inst_opcode = ADD /\
     (i.inst_operands = [Var src; Lit n] \/ i.inst_operands = [Lit n; Var src]) /\
     bp_get_ptrs r src <> [] ==>
     bp_write i r (MAP (\p. offset_by p (SOME (w2n n))) (bp_get_ptrs r src)))
[~add_left:]
  (!i r out x y. bp_inst_output i = SOME out /\ i.inst_opcode = ADD /\
     i.inst_operands = [Var x; Var y] /\
     bp_get_ptrs r x <> [] /\ bp_get_ptrs r y = [] ==>
     bp_write i r (MAP (\p. offset_by p NONE) (bp_get_ptrs r x)))
[~add_right:]
  (!i r out x y. bp_inst_output i = SOME out /\ i.inst_opcode = ADD /\
     i.inst_operands = [Var x; Var y] /\
     bp_get_ptrs r x = [] /\ bp_get_ptrs r y <> [] ==>
     bp_write i r (MAP (\p. offset_by p NONE) (bp_get_ptrs r y)))
[~add_label_left:]
  (!i r out x l. bp_inst_output i = SOME out /\ i.inst_opcode = ADD /\
     i.inst_operands = [Var x; Label l] /\ bp_get_ptrs r x <> [] ==>
     bp_write i r (MAP (\p. offset_by p NONE) (bp_get_ptrs r x)))
[~add_label_right:]
  (!i r out l y. bp_inst_output i = SOME out /\ i.inst_opcode = ADD /\
     i.inst_operands = [Label l; Var y] /\ bp_get_ptrs r y <> [] ==>
     bp_write i r (MAP (\p. offset_by p NONE) (bp_get_ptrs r y)))
[~sub_lit:]
  (!i r out src n. bp_inst_output i = SOME out /\ i.inst_opcode = SUB /\
     i.inst_operands = [Var src; Lit n] /\ bp_get_ptrs r src <> [] ==>
     bp_write i r (MAP (\p. sub_offset_by p (SOME (w2n n))) (bp_get_ptrs r src)))
[~sub_var:]
  (!i r out x y. bp_inst_output i = SOME out /\ i.inst_opcode = SUB /\
     i.inst_operands = [Var x; Var y] /\
     bp_get_ptrs r x <> [] /\ bp_get_ptrs r y = [] ==>
     bp_write i r (MAP (\p. offset_by p NONE) (bp_get_ptrs r x)))
[~sub_label:]
  (!i r out x l. bp_inst_output i = SOME out /\ i.inst_opcode = SUB /\
     i.inst_operands = [Var x; Label l] /\ bp_get_ptrs r x <> [] ==>
     bp_write i r (MAP (\p. offset_by p NONE) (bp_get_ptrs r x)))
End

Theorem bp_list_le_nil_right:
  !xs. bp_list_le xs [] ==> xs = []
Proof
  simp[Once bp_list_le_cases]
QED

Theorem bp_map_le_nonempty:
  bp_map_le r s /\ bp_get_ptrs r v <> [] ==> bp_get_ptrs s v <> []
Proof
  simp[bp_map_le_def] >> metis_tac[bp_list_le_nil_right]
QED

(* A universe can repeat a writer, but cannot contain two different writers
   for the same output. *)
Definition bp_unique_writers_def:
  bp_unique_writers insts <=>
  !i j out. MEM i insts /\ MEM j insts /\ bp_inst_output i = SOME out /\
            bp_inst_output j = SOME out ==> i = j
End

Definition bp_history_def:
  bp_history insts r <=>
  !i out. MEM i insts /\ i.inst_opcode <> PHI /\ bp_inst_output i = SOME out ==>
    bp_get_ptrs r out = [] \/
    ?s. bp_map_le s r /\ bp_write i s (bp_get_ptrs r out)
End

Theorem bp_offset_base[simp]:
  ptr_base (offset_by p d) = ptr_base p
Proof
  Cases_on `p` >> rename1 `Ptr a off` >> Cases_on `off` >> Cases_on `d` >>
  simp[offset_by_dimword, ptr_base_def] >> IF_CASES_TAC >> simp[ptr_base_def]
QED

Theorem bp_sub_offset_base[simp]:
  ptr_base (sub_offset_by p d) = ptr_base p
Proof
  Cases_on `p` >> rename1 `Ptr a off` >> Cases_on `off` >> Cases_on `d` >>
  simp[sub_offset_by_def, ptr_base_def] >> IF_CASES_TAC >> simp[ptr_base_def]
QED

Theorem bp_add_possible_ptrs_wf_growth[local]:
  bp_map_wf V A r /\ out IN V /\ set (MAP ptr_base ps) SUBSET A ==>
  bp_map_wf V A (SND (bp_add_possible_ptrs r out ps)) /\
  bp_map_le r (SND (bp_add_possible_ptrs r out ps))
Proof
  strip_tac >>
  simp[bp_add_possible_ptrs_def] >> rpt IF_CASES_TAC >> simp[] >>
  conj_tac
  >- (irule bp_map_wf_update >> simp[bp_normalize_distinct_bases,
       bp_normalize_base_set, MAP_APPEND, SUBSET_UNION] >>
      fs[bp_map_wf_def]) >>
  irule bp_map_le_write >> irule bp_normalize_prefix_growth >>
  fs[bp_map_wf_def]
QED

Theorem bp_phi_support[local]:
  bp_map_wf V A r ==>
  set (MAP ptr_base (FLAT (MAP (bp_get_ptrs r) vs))) SUBSET A
Proof
  simp[bp_map_wf_def, SUBSET_DEF, MEM_MAP, MEM_FLAT] >>
  metis_tac[]
QED

Theorem bp_handle_inst_wf:
  bp_map_wf V A r /\
  (!out. bp_inst_output i = SOME out ==> out IN V) /\
  (MEM i.inst_opcode [ALLOCA; DALLOCA; BUMP] ==> Allocation i.inst_id IN A) ==>
  bp_map_wf V A (SND (bp_handle_inst r i)) /\
  bp_map_le r (SND (bp_handle_inst r i))
Proof
  strip_tac >> Cases_on `bp_inst_output i` >> simp[bp_handle_inst_def] >>
  irule bp_add_possible_ptrs_wf_growth >> simp[] >>
  Cases_on `i.inst_opcode` >> gvs[ptr_from_alloca_def, ptr_base_def]
  >~ [`phi_pairs _`] >- metis_tac[bp_phi_support]
  >> Cases_on `i.inst_operands` >> simp[] >>
  rename1 `i.inst_operands = a::args` >>
  Cases_on `a` >> Cases_on `args` >> fs[list_case_def, bp_map_wf_def] >>
  BasicProvers.EVERY_CASE_TAC >>
  fs[MAP_MAP_o, combinTheory.o_DEF, SF ETA_ss]
QED
