Theory o2WalkRetpcFrame
Ancestors
  unitShapeDefs venomInst list

Overload retpc_writer[local] =
  ``\fn i. i.inst_opcode = RETPC_PARAM \/ EXISTS (retpc_var fn) i.inst_outputs \/
    ((i.inst_opcode = ASSIGN \/ i.inst_opcode = PHI) /\
      ?v. retpc_var fn v /\ MEM (Var v) i.inst_operands)``
Overload retpc_return[local] =
  ``\fn i. MEM i.inst_opcode [RET; RETFMP; DRET] ==>
    ?front v. i.inst_operands = front ++ [Var v] /\ retpc_var fn v``
Overload retpc_use_from[local] =
  ``\fn i. !v. retpc_var fn v /\ MEM (Var v) i.inst_operands ==> retpc_use_ok i v``

Overload retpc_chain_writer[local] =
  ``\fn i. i.inst_opcode = RETPC_PARAM \/
    ((i.inst_opcode = ASSIGN \/ i.inst_opcode = PHI) /\
      ?v. retpc_var fn v /\ MEM (Var v) i.inst_operands)``

Theorem retpc_frame_forward[local]:
  !fn v. retpc_var fn v ==> !dst.
  (!i. retpc_chain_writer fn i /\ MEM i (fn_insts fn) ==> MEM i (fn_insts dst)) ==>
  retpc_var dst v
Proof
  `(!fn v. copy_phi_var RETPC_PARAM fn v ==>
     copy_phi_var RETPC_PARAM fn v /\
     !dst. (!i. retpc_chain_writer fn i /\ MEM i (fn_insts fn) ==> MEM i (fn_insts dst)) ==>
       copy_phi_var RETPC_PARAM dst v)` suffices_by simp[retpc_var_def] >>
  Induct_on `copy_phi_var` >> rpt strip_tac >> gvs[MEM] >>
  metis_tac[retpc_var_def, MEM, copy_phi_var_rules]
QED

Theorem retpc_frame_backward[local]:
  !dst v. retpc_var dst v ==> !fn.
  (!i. retpc_chain_writer fn i /\ MEM i (fn_insts dst) ==> MEM i (fn_insts fn)) ==>
  retpc_var fn v
Proof
  simp[retpc_var_def] >> Induct_on `copy_phi_var` >> rpt strip_tac >> gvs[MEM] >>
  `MEM inst (fn_insts fn)` by metis_tac[retpc_var_def, MEM] >>
  metis_tac[copy_phi_var_rules]
QED

Theorem retpc_chain_writers_unchanged:
  (!i. retpc_chain_writer fn i ==> (MEM i (fn_insts dst) <=> MEM i (fn_insts fn))) ==>
  !v. retpc_var dst v <=> retpc_var fn v
Proof
  metis_tac[retpc_frame_forward, retpc_frame_backward]
QED

Theorem retpc_frame_transport:
  reachable_fn fn = fn /\ reachable_fn dst = dst /\
  retpc_shape_ok fn /\
  FILTER (retpc_writer fn) (fn_insts dst) = FILTER (retpc_writer fn) (fn_insts fn) /\
  EVERY (retpc_return fn) (fn_insts dst) /\ EVERY (retpc_use_from fn) (fn_insts dst) ==>
  retpc_shape_ok dst /\ opaque_use_ok dst
Proof
  strip_tac >>
  `!i. retpc_writer fn i ==> (MEM i (fn_insts dst) <=> MEM i (fn_insts fn))` by
     (gen_tac >> disch_tac >>
      qpat_x_assum `FILTER _ _ = FILTER _ _`
        (mp_tac o AP_TERM ``MEM (i:instruction)``) >>
      asm_simp_tac bool_ss [MEM_FILTER]) >>
  `!v. retpc_var dst v <=> retpc_var fn v` by
    (irule retpc_chain_writers_unchanged >> metis_tac[]) >>
  simp[retpc_shape_ok_def, opaque_use_ok_def] >>
  rpt conj_tac
  >- (fs[EVERY_MEM] >> metis_tac[])
  >- (qpat_x_assum `retpc_shape_ok fn` (strip_assume_tac o REWRITE_RULE [retpc_shape_ok_def]) >>
      rpt strip_tac >>
      `MEM inst (fn_insts fn)` by metis_tac[] >>
      metis_tac[])
  >- (qpat_x_assum `retpc_shape_ok fn` (strip_assume_tac o REWRITE_RULE [retpc_shape_ok_def]) >>
      rpt strip_tac >>
      `MEM inst (fn_insts fn)` by metis_tac[EXISTS_MEM] >>
      metis_tac[])
  >- (qpat_x_assum `retpc_shape_ok fn` (strip_assume_tac o REWRITE_RULE [retpc_shape_ok_def]) >>
      rpt strip_tac >>
      `MEM i (fn_insts fn) /\ MEM j (fn_insts fn)` by metis_tac[EXISTS_MEM] >>
      metis_tac[]) >>
  fs[EVERY_MEM] >> metis_tac[]
QED
