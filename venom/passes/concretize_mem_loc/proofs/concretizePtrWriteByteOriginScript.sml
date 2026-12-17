Theory concretizePtrWriteByteOrigin
Ancestors concretizePtrSelectedOrigin ptrDiscipline concretizeMemLocDefs
  pointerConfinedDefs venomWf venomInst list pred_set finite_map words

Theorem ptr_write_byte_selected_site:
  access_ok lo G fn inst s /\ ~in_revert_forward fn s /\
  lo <= x /\ x IN range_bytes (source_memory_write_ranges inst s) ==>
  ?v b sz. inst_write_op inst = SOME (Var v) /\
    FLOOKUP G v = SOME (b,sz) /\ b <= x /\ x < b + sz
Proof
  simp[range_bytes_def] >> strip_tac >>
  `len <> 0 /\ lo < off + len` by decide_tac >>
  qpat_x_assum `access_ok _ _ _ _ _` mp_tac >>
  simp[access_ok_def] >> strip_tac >>
  qpat_x_assum `!off len. MEM (off,len) (source_memory_write_ranges _ _) /\ _ ==> _`
    (qspecl_then [`off`, `len`] mp_tac) >>
  simp[] >> strip_tac >>
  qexistsl [`v`, `b`, `sz`] >> simp[inst_write_op_def] >> decide_tac
QED
