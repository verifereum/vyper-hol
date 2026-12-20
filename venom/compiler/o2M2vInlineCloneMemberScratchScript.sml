(* A seeded write-member derivation only needs the cloned copy fields and
   the writer counts, independently of how the seed itself was emitted. *)
Theory o2M2vInlineCloneMemberScratch
Ancestors
  o2M2vStoreLineScratch functionInlinerDefs venomInst list string

Theorem m2v_inline_cloned_write_member_from_seed:
  m2v_write_member 0 out ao (STRCAT P p) /\
  (!x. LENGTH (FILTER (\i. MEM (STRCAT P x) i.inst_outputs) (fn_insts out)) =
       LENGTH (FILTER (\i. MEM x i.inst_outputs) (fn_insts callee))) /\
  (!i. MEM i (fn_insts callee) /\ MEM i.inst_opcode [ASSIGN; ADD; SUB] ==>
       ?q. MEM q (fn_insts out) /\ q.inst_opcode = i.inst_opcode /\
           q.inst_operands = MAP (clone_operand P (fn_labels callee)) i.inst_operands /\
           q.inst_outputs = MAP (STRCAT P) i.inst_outputs) ==>
  !w. m2v_write_member 0 callee p w ==> m2v_write_member 0 out ao (STRCAT P w)
Proof
  strip_tac >> ho_match_mp_tac m2v_write_member_ind >>
  rpt conj_tac
  >- simp[]
  >- (rpt strip_tac >>
      qpat_x_assum `!i. _ ==> ?q. _` (qspec_then `i` mp_tac) >>
      simp[clone_operand_def] >> strip_tac >>
      irule m2v_write_member_assign >> simp[] >> qexists_tac `q` >> simp[]) >>
  rpt strip_tac >>
  qpat_x_assum `!i. _ ==> ?q. _` (qspec_then `i` mp_tac) >>
  simp[clone_operand_def] >> strip_tac >>
  irule m2v_write_member_offset >> simp[] >> qexists_tac `q` >> simp[]
QED
