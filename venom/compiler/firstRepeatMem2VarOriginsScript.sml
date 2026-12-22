Theory firstRepeatMem2VarOrigins
Ancestors
  firstRepeatPhi firstRepeatPhiOrigins mem2varDefs mem2varProofs makeSsaCurrentCfg
  irSupply unitShapeDefs venomInst venomWf list arithmetic

Triviality promote_origins:
  m2v_promote_inst_supply pvar ao sz s i = (out,s') ==>
  (!j. MEM j out /\ j.inst_opcode = PHI ==> j = i) /\
  (!j v. MEM j out /\ MEM v j.inst_outputs /\ j.inst_opcode <> ASSIGN ==> j = i) /\
  (!v. v <> pvar ==>
    LENGTH (FILTER (\j. MEM v j.inst_outputs) out) <=
      if MEM v i.inst_outputs then 1 else 0)
Proof
  simp[m2v_promote_inst_supply_def, m2v_promote_inst_def] >>
  rpt CASE_TAC >> strip_tac >> gvs[fresh_inst_id_def] >>
  rpt strip_tac >> gvs[] >> Cases_on `MEM v i.inst_outputs` >> simp[]
QED

Triviality rewrite_origins:
  m2v_rewrite_inst_supply promos s i = (out,s') ==>
  (!j. MEM j out /\ j.inst_opcode = PHI ==> j = i) /\
  (!j v. MEM j out /\ MEM v j.inst_outputs /\ j.inst_opcode <> ASSIGN ==> j = i) /\
  (!v. (!ao sz. ~MEM (ao,v,sz) promos) ==>
    LENGTH (FILTER (\j. MEM v j.inst_outputs) out) <=
      if MEM v i.inst_outputs then 1 else 0)
Proof
  simp[m2v_rewrite_inst_supply_def] >> CASE_TAC >> simp[]
  >- (strip_tac >> gvs[] >> gen_tac >> Cases_on `MEM v i.inst_outputs` >> simp[]) >>
  PairCases_on `x` >> simp[] >> strip_tac >>
  drule promote_origins >> strip_tac >>
  simp[] >> rpt strip_tac >>
  first_x_assum irule >>
  drule FIND_MEM >> metis_tac[]
QED

Triviality rewrite_insts_origins:
  !xs s ys s'.
    m2v_rewrite_insts_supply promos s xs = (ys,s') ==>
    (!j. MEM j ys /\ j.inst_opcode = PHI ==> MEM j xs) /\
    (!j v. MEM j ys /\ MEM v j.inst_outputs /\ j.inst_opcode <> ASSIGN ==> MEM j xs) /\
    (!v. (!ao sz. ~MEM (ao,v,sz) promos) ==>
      LENGTH (FILTER (\j. MEM v j.inst_outputs) ys) <=
      LENGTH (FILTER (\j. MEM v j.inst_outputs) xs))
Proof
  Induct >> simp[Once m2v_rewrite_insts_supply_def] >> rpt gen_tac >>
  Cases_on `m2v_rewrite_inst_supply promos s h` >>
  rename1 `m2v_rewrite_inst_supply promos s h = (chunk,s1)` >>
  Cases_on `m2v_rewrite_insts_supply promos s1 xs` >>
  simp[] >> strip_tac >> gvs[] >>
  drule rewrite_origins >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  simp[MEM_APPEND, FILTER_APPEND_DISTRIB] >>
  rpt conj_tac
  >- metis_tac[]
  >- metis_tac[] >>
  rpt strip_tac >>
  qpat_x_assum `!v. _ ==> LENGTH (FILTER _ chunk) <= _`
    (qspec_then `v` mp_tac) >>
  qpat_x_assum `!v. _ ==> LENGTH (FILTER _ q) <= _`
    (qspec_then `v` mp_tac) >>
  Cases_on `MEM v h.inst_outputs` >> simp[] >> decide_tac
QED

Triviality rewrite_blocks_origins:
  !bbs s bbs' s'.
    m2v_rewrite_blocks_supply promos s bbs = (bbs',s') ==>
    (!j. MEM j (fn_insts_blocks bbs') /\ j.inst_opcode = PHI ==>
      MEM j (fn_insts_blocks bbs)) /\
    (!j v. MEM j (fn_insts_blocks bbs') /\ MEM v j.inst_outputs /\
      j.inst_opcode <> ASSIGN ==> MEM j (fn_insts_blocks bbs)) /\
    (!v. (!ao sz. ~MEM (ao,v,sz) promos) ==>
      LENGTH (FILTER (\j. MEM v j.inst_outputs) (fn_insts_blocks bbs')) <=
      LENGTH (FILTER (\j. MEM v j.inst_outputs) (fn_insts_blocks bbs)))
Proof
  Induct >> simp[Once m2v_rewrite_blocks_supply_def, fn_insts_blocks_def] >>
  rpt gen_tac >>
  Cases_on `m2v_rewrite_insts_supply promos s h.bb_instructions` >>
  rename1 `m2v_rewrite_insts_supply promos s h.bb_instructions = (insts,s1)` >>
  Cases_on `m2v_rewrite_blocks_supply promos s1 bbs` >>
  simp[] >> strip_tac >> gvs[] >>
  drule rewrite_insts_origins >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  simp[fn_insts_blocks_def, MEM_APPEND, FILTER_APPEND_DISTRIB] >>
  rpt conj_tac
  >- metis_tac[]
  >- metis_tac[] >>
  rpt strip_tac >>
  qpat_x_assum `!v. _ ==> LENGTH (FILTER _ insts) <= _`
    (qspec_then `v` mp_tac) >>
  qpat_x_assum `!v. _ ==> LENGTH (FILTER _ (fn_insts_blocks q)) <= _`
    (qspec_then `v` mp_tac) >>
  simp[] >> decide_tac
QED

Theorem mem2var_phi_operand_defs_assign_or_phi:
  (wf_function func /\ fn_inst_wf func /\ ssa_form func /\
   m2v_fresh_names_disjoint func /\ ir_supply_covers_fn supply func /\
   ir_supply_inst_ok supply /\ fn_phi_operand_defs_assign_or_phi func /\
   m2v_transform_function_supply supply func = SOME (func',supply') ==>
   fn_phi_operand_defs_assign_or_phi func' /\
   fn_nonassign_outputs_single_def func') : bool
Proof
  simp[m2v_transform_function_supply_def, m2v_transform_function_supply_checked_def,
       m2v_transform_function_supply_raw_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  drule rewrite_blocks_origins >> strip_tac >>
  conj_tac
  >- (simp[fn_phi_operand_defs_assign_or_phi_def, fn_insts_def] >>
      rpt gen_tac >> strip_tac >> Cases_on `inst.inst_opcode = ASSIGN` >> simp[] >>
      fs[GSYM fn_insts_def] >> metis_tac[fn_phi_operand_defs_assign_or_phi_def]) >>
  simp[fn_nonassign_outputs_single_def_def, fn_insts_def] >>
  rpt gen_tac >> strip_tac >>
  `MEM inst (fn_insts func)` by metis_tac[fn_insts_def, MEM_fn_insts_blocks_iff] >>
  `!ao sz. ~MEM (ao,v,sz) (m2v_promo_list func)` by
    (rpt strip_tac >>
     fs[m2v_fresh_names_disjoint_def] >>
     metis_tac[m2v_promo_list_in_fresh_vars]) >>
  `LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts func)) <= 1` by
    fs[ssa_form_def, ssa_outputs_single_def] >>
  qpat_x_assum `!v. _ ==> LENGTH _ <= _` (qspec_then `v` mp_tac) >>
  fs[fn_insts_def]
QED
