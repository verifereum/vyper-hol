(* Supply-independent operand-label origin for SUE. *)
Theory singleUseExpansionSupplyLabels
Ancestors
  singleUseExpansionSupplyProofs singleUseExpansionOperandSyntax
  singleUseExpansionDefs singleUseExpansionJoinFold singleUseExpansionJoinOrigin
  venomInst list

Theorem sue_expand_inst_supply_label_origin[local]:
  sue_expand_inst_supply dfg s inst = (out,s') /\
  MEM i out /\ MEM (Label l) i.inst_operands ==>
  MEM (Label l) inst.inst_operands
Proof
  rpt strip_tac >> drule sue_expand_inst_supply_syntax >> strip_tac >>
  gvs[MEM_APPEND]
  >- (fs[EVERY_MEM] >> first_x_assum drule >>
      rpt strip_tac >> gvs[]) >>
  drule sue_label_rel_mem >> disch_then (qspec_then `l` mp_tac) >> simp[]
QED

Theorem sue_expand_insts_supply_label_origin[local]:
  !insts dfg s out s' i l.
    sue_expand_insts_supply dfg s insts = (out,s') /\
    MEM i out /\ MEM (Label l) i.inst_operands ==>
    ?j. MEM j insts /\ MEM (Label l) j.inst_operands
Proof
  Induct >> rpt gen_tac
  >- simp[sue_expand_insts_supply_def] >>
  Cases_on `sue_expand_inst_supply dfg s h` >>
  Cases_on `sue_expand_insts_supply dfg r insts` >>
  simp[sue_expand_insts_supply_def] >> rpt strip_tac >>
  gvs[MEM_APPEND] >> metis_tac[sue_expand_inst_supply_label_origin]
QED

Theorem sue_expand_block_supply_label_origin[local]:
  sue_expand_block_supply dfg s bb = (bb',s') /\
  MEM i bb'.bb_instructions /\ MEM (Label l) i.inst_operands ==>
  ?j. MEM j bb.bb_instructions /\ MEM (Label l) j.inst_operands
Proof
  Cases_on `sue_expand_insts_supply dfg s bb.bb_instructions` >>
  rpt strip_tac >> gvs[sue_expand_block_supply_def] >>
  metis_tac[sue_expand_insts_supply_label_origin]
QED

Theorem sue_expand_blocks_supply_label_origin[local]:
  !bbs dfg s out s' i l.
    sue_expand_blocks_supply dfg s bbs = (out,s') /\
    MEM i (fn_insts_blocks out) /\ MEM (Label l) i.inst_operands ==>
    ?j. MEM j (fn_insts_blocks bbs) /\ MEM (Label l) j.inst_operands
Proof
  Induct >> rpt gen_tac
  >- simp[sue_expand_blocks_supply_def, fn_insts_blocks_def] >>
  Cases_on `sue_expand_block_supply dfg s h` >>
  Cases_on `sue_expand_blocks_supply dfg r bbs` >>
  simp[sue_expand_blocks_supply_def] >> rpt strip_tac >>
  gvs[fn_insts_blocks_def, MEM_APPEND] >>
  metis_tac[sue_expand_block_supply_label_origin]
QED

Theorem sue_expand_function_supply_label_origin:
  sue_expand_function_supply s fn = (fn',s') /\
  MEM i (fn_insts fn') /\ MEM (Label l) i.inst_operands ==>
  ?j. MEM j (fn_insts fn) /\ MEM (Label l) j.inst_operands
Proof
  strip_tac >> Cases_on `EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn)`
  >- (Cases_on `sue_expand_blocks_supply (dfg_build_function fn) s fn.fn_blocks` >>
      gvs[sue_expand_function_supply_def, fn_insts_def] >>
      drule_all sue_expand_blocks_supply_label_origin >> simp[]) >>
  Cases_on `sue_join_fold fn s` >> PairCases_on `r` >>
  drule_all sue_expand_function_supply_join >> strip_tac >>
  gvs[sue_join_project_fn_insts, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  drule_all sue_join_fold_segment_origin >> strip_tac >>
  gvs[MEM_APPEND]
  >- (fs[EVERY_MEM] >> first_x_assum drule >> rpt strip_tac >> gvs[]) >>
  metis_tac[]
QED
