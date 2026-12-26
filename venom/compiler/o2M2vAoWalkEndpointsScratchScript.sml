(* SCCP endpoint observations for the finite walk used by the Mem2Var line. *)
Theory o2M2vAoWalkEndpointsScratch
Ancestors
  sccpDefs venomInst rich_list finite_map

Theorem m2v_ao_walk_nonterm_fields:
  !xs a.
    EVERY (\i. ~is_terminator i.inst_opcode) xs ==>
    (FOLDL (\lat i. sccp_transfer_inst f i lat) a xs).sl_executable = a.sl_executable /\
    (FOLDL (\lat i. sccp_transfer_inst f i lat) a xs).sl_targets = a.sl_targets
Proof
  Induct >> simp[] >> rpt strip_tac >>
  `(sccp_transfer_inst f h a).sl_executable = a.sl_executable /\
   (sccp_transfer_inst f h a).sl_targets = a.sl_targets` by
    (simp[sccp_transfer_inst_def] >> BasicProvers.EVERY_CASE_TAC >> simp[]) >>
  simp[]
QED

Theorem m2v_ao_walk_phi_fields:
  !xs a.
    (sccp_eval_phis_for_edge u vals xs a).sl_executable = a.sl_executable /\
    (sccp_eval_phis_for_edge u vals xs a).sl_targets = a.sl_targets
Proof
  rewrite_tac[sccp_eval_phis_for_edge_def] >>
  Induct >> simp[] >> gen_tac >> BasicProvers.EVERY_CASE_TAC >> simp[]
QED

Theorem m2v_ao_walk_jmp_start:
  a.sl_executable /\ a.sl_targets = FEMPTY /\
  EVERY (\j. ~is_terminator j.inst_opcode) xs /\
  i.inst_opcode = JMP /\ i.inst_operands = [Label v] /\
  lookup_block v f.fn_blocks = SOME B ==>
  let p = FOLDL (\lat j. sccp_transfer_inst f j lat) a xs in
  let b = sccp_edge_transfer f u v
            (FOLDL (\lat j. sccp_transfer_inst f j lat) a (xs ++ [i])) in
    b = sccp_eval_phis_for_edge u p.sl_vals B.bb_instructions
          (p with sl_targets := FEMPTY) /\
    b.sl_executable /\ b.sl_targets = FEMPTY
Proof
  strip_tac >>
  simp[LET_THM,FOLDL_APPEND] >>
  qabbrev_tac `p = FOLDL (\lat j. sccp_transfer_inst f j lat) a xs` >>
  `p.sl_executable /\ p.sl_targets = FEMPTY` by
    simp[Abbr `p`,m2v_ao_walk_nonterm_fields] >>
  simp[sccp_transfer_inst_def,is_terminator_def,sccp_edge_transfer_def,
       FUPDATE_LIST_THM,FLOOKUP_UPDATE,m2v_ao_walk_phi_fields]
QED

Theorem m2v_ao_walk_jnz_singleton:
  a.sl_executable /\ a.sl_targets = FEMPTY /\ i.inst_opcode = JNZ ==>
  (FDOM (sccp_transfer_inst f i a).sl_targets = {w} <=>
    ?c t e. i.inst_operands = [c; Label t; Label e] /\
      case const_eval_operand a.sl_vals c of
        CL_Const n => w = (if n = 0w then e else t)
      | _ => t = w /\ e = w)
Proof
  strip_tac >>
  simp[sccp_transfer_inst_def,is_terminator_def,FDOM_FUPDATE_LIST] >>
  Cases_on `i.inst_operands` >> simp[] >>
  rename1 `i.inst_operands = c :: rest` >> Cases_on `rest` >> simp[] >>
  rename1 `i.inst_operands = c :: op2 :: rest` >> Cases_on `rest` >> simp[] >>
  rename1 `i.inst_operands = c :: op2 :: op3 :: rest` >> Cases_on `rest` >>
  simp[] >> Cases_on `op2` >> Cases_on `op3` >> simp[] >>
  Cases_on `const_eval_operand a.sl_vals c` >> simp[pred_setTheory.EXTENSION] >>
  metis_tac[]
QED

Theorem m2v_ao_walk_jnz_observe:
  a.sl_executable /\ a.sl_targets = FEMPTY /\
  EVERY (\j. ~is_terminator j.inst_opcode) xs /\ i.inst_opcode = JNZ ==>
  let p = FOLDL (\lat j. sccp_transfer_inst f j lat) a xs in
    (FDOM (FOLDL (\lat j. sccp_transfer_inst f j lat) a (xs ++ [i])).sl_targets = {w} <=>
      ?c t e. i.inst_operands = [c; Label t; Label e] /\
        case const_eval_operand p.sl_vals c of
          CL_Const n => w = (if n = 0w then e else t)
        | _ => t = w /\ e = w)
Proof
  strip_tac >>
  simp[LET_THM,FOLDL_APPEND,m2v_ao_walk_nonterm_fields,m2v_ao_walk_jnz_singleton]
QED
