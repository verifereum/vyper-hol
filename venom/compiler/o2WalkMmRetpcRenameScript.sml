Theory o2WalkMmRetpcRename
Ancestors
  o2WalkRetpcFrame unitShapeDefs venomInst venomState venomWf venomFnInstsProofs list

Overload mm_rename_ops[local] =
  ``\old new. MAP (\op. if op = Var old then Var new else op)``

Overload mm_retpc_writer[local] =
  ``\fn i. i.inst_opcode = RETPC_PARAM \/ EXISTS (retpc_var fn) i.inst_outputs \/
    ((i.inst_opcode = ASSIGN \/ i.inst_opcode = PHI) /\
      ?v. retpc_var fn v /\ MEM (Var v) i.inst_operands)``

Theorem mm_retpc_renamed_member[local]:
  retpc_var fn v /\ ~retpc_var fn old /\ ~retpc_var fn new ==>
  (MEM (Var v) (mm_rename_ops old new ops) <=> MEM (Var v) ops)
Proof
  strip_tac >> `v <> old /\ v <> new` by metis_tac[] >>
  simp[MEM_MAP] >> eq_tac >> strip_tac
  >- (Cases_on `op = Var old` >> gvs[]) >>
  qexists_tac `Var v` >> simp[]
QED

Theorem mm_retpc_renamed_writer[local]:
  inst_wf i /\ MEM i (fn_insts fn) /\ reachable_fn fn = fn /\
  retpc_shape_ok fn /\ ~retpc_var fn old /\ mm_retpc_writer fn i ==>
  mm_rename_ops old new i.inst_operands = i.inst_operands
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `~MEM (Var old) i.inst_operands` suffices_by
    (strip_tac >>
     `mm_rename_ops old new i.inst_operands = MAP I i.inst_operands` by
       (irule MAP_CONG >> simp[] >> rpt strip_tac >> metis_tac[]) >>
     fs[]) >>
  Cases_on `i.inst_opcode = RETPC_PARAM`
  >- (qpat_x_assum `inst_wf i` mp_tac >> simp[inst_wf_def] >> strip_tac >> simp[]) >>
  qpat_x_assum `retpc_shape_ok fn`
    (strip_assume_tac o REWRITE_RULE [retpc_shape_ok_def]) >>
  `(i.inst_opcode = ASSIGN \/ i.inst_opcode = PHI) ∧
   (?v. retpc_var fn v /\ MEM (Var v) i.inst_operands)` by
    (fs[EXISTS_MEM] >> metis_tac[MEM]) >>
  Cases_on `i.inst_opcode = ASSIGN`
  >- (qpat_x_assum `inst_wf i` mp_tac >> simp[inst_wf_def, LENGTH_EQ_NUM_compute] >>
      metis_tac[MEM, NOT_NIL_CONS, operand_11]) >>
  fs[] >> metis_tac[]
QED

Theorem mm_retpc_rename_writer:
  inst_wf i /\ MEM i (fn_insts fn) /\ reachable_fn fn = fn /\
  retpc_shape_ok fn /\ ~retpc_var fn old /\ ~retpc_var fn new /\
  j = i with inst_operands := mm_rename_ops old new i.inst_operands ==>
  (mm_retpc_writer fn i <=> mm_retpc_writer fn j) /\
  (mm_retpc_writer fn i ==> j = i)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> simp[] >>
  conj_tac
  >- (simp[EXISTS_MEM] >> metis_tac[mm_retpc_renamed_member]) >>
  disch_then assume_tac >>
  `mm_rename_ops old new i.inst_operands = i.inst_operands` by
    (irule (BETA_RULE mm_retpc_renamed_writer) >>
     asm_simp_tac bool_ss [] >> qexists_tac `fn` >> asm_simp_tac bool_ss []) >>
  simp[]
QED

Theorem mm_retpc_rename_uses:
  MEM i (fn_insts fn) /\ reachable_fn fn = fn /\
  retpc_shape_ok fn /\ opaque_use_ok fn /\ ~retpc_var fn old /\ ~retpc_var fn new /\
  j = i with inst_operands := mm_rename_ops old new i.inst_operands ==>
  (MEM j.inst_opcode [RET; RETFMP; DRET] ==>
    ?front v. j.inst_operands = front ++ [Var v] /\ retpc_var fn v) /\
  (!v. retpc_var fn v /\ MEM (Var v) j.inst_operands ==> retpc_use_ok j v)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `j = _` SUBST_ALL_TAC >>
  qpat_assum `retpc_shape_ok fn` (strip_assume_tac o REWRITE_RULE [retpc_shape_ok_def]) >>
  conj_tac
  >- (simp_tac bool_ss [instruction_accfupds, combinTheory.K_THM] >>
      disch_tac >>
      `?front v. i.inst_operands = front ++ [Var v] /\ retpc_var fn v` by
        (qpat_assum `reachable_fn fn = fn` (fn eq =>
          qpat_assum `!inst. MEM inst (fn_insts (reachable_fn fn)) /\ _ ==> _`
            (match_mp_tac o PURE_REWRITE_RULE [eq] o Q.SPEC `i`)) >>
         asm_simp_tac bool_ss []) >>
      rename1 `retpc_var fn v` >>
      `v <> old` by metis_tac[] >>
      simp[MAP_APPEND] >> qexists_tac `mm_rename_ops old new front` >> simp[]) >>
  simp_tac bool_ss [instruction_accfupds, combinTheory.K_THM] >>
  gen_tac >> strip_tac >>
  `MEM (Var v) i.inst_operands` by
    (mp_tac (Q.SPECL [`i.inst_operands`] (Q.GEN `ops` (BETA_RULE mm_retpc_renamed_member))) >>
     asm_simp_tac bool_ss [] >> metis_tac[]) >>
  drule_all_then mp_tac opaque_use_ok_retpc_use >>
  simp[retpc_use_ok_def] >> strip_tac >> simp[] >>
  `v <> old /\ v <> new` by metis_tac[] >>
  simp[MAP_APPEND] >> metis_tac[BETA_RULE mm_retpc_renamed_member]
QED
