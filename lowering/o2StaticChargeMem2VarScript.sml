Theory o2StaticChargeMem2Var
Ancestors
  o2StaticChargeTransform mem2varDefs venomInst vyperCompiler list arithmetic

Triviality m2v_promote_static_carry:
  m2v_promote_inst_supply pv ao bytes s i = (out,s') ==>
  o2_static_list_carry [i] out
Proof
  simp[m2v_promote_inst_supply_def, m2v_promote_inst_def,
       o2_static_list_carry_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[]
QED

Triviality m2v_rewrite_static_carry:
  m2v_rewrite_inst_supply promo s i = (out,s') ==>
  o2_static_list_carry [i] out
Proof
  simp[m2v_rewrite_inst_supply_def, AllCaseEqs()] >>
  metis_tac[m2v_promote_static_carry, o2_static_list_carry_refl]
QED

Triviality m2v_rewrite_insts_static_carry:
  !insts s out s'.
    m2v_rewrite_insts_supply promo s insts = (out,s') ==>
    o2_static_list_carry insts out
Proof
  Induct >> simp[m2v_rewrite_insts_supply_def] >> rpt gen_tac >>
  Cases_on `m2v_rewrite_inst_supply promo s h` >>
  rename1 `m2v_rewrite_inst_supply promo s h = (head,t)` >>
  Cases_on `m2v_rewrite_insts_supply promo t insts` >>
  gvs[] >> strip_tac >> gvs[] >>
  `o2_static_list_carry [h] head` by metis_tac[m2v_rewrite_static_carry] >>
  rename1 `m2v_rewrite_insts_supply promo t insts = (tail,u)` >>
  mp_tac (Q.INST [`is` |-> `[h]`, `js` |-> `head`, `ks` |-> `insts`, `ls` |-> `tail`]
    o2_static_list_carry_append) >> simp[] >> metis_tac[]
QED

Triviality m2v_rewrite_blocks_static_carry:
  !bbs s out s'.
    m2v_rewrite_blocks_supply promo s bbs = (out,s') ==>
    o2_static_list_carry (fn_insts_blocks bbs) (fn_insts_blocks out)
Proof
  Induct >> simp[m2v_rewrite_blocks_supply_def] >> rpt gen_tac >>
  Cases_on `m2v_rewrite_insts_supply promo s h.bb_instructions` >>
  rename1 `m2v_rewrite_insts_supply promo s h.bb_instructions = (head,t)` >>
  Cases_on `m2v_rewrite_blocks_supply promo t bbs` >>
  simp[fn_insts_blocks_def] >> strip_tac >> gvs[fn_insts_blocks_def] >>
  irule o2_static_list_carry_append >>
  metis_tac[m2v_rewrite_insts_static_carry]
QED

Theorem mem2var_static_carry:
  m2v_transform_function_supply s f = SOME (f',s') ==>
  o2_static_list_carry (fn_insts f) (fn_insts f')
Proof
  simp[m2v_transform_function_supply_def, m2v_transform_function_supply_checked_def,
       m2v_transform_function_supply_raw_def, AllCaseEqs()] >>
  rpt strip_tac >> pairarg_tac >> gvs[fn_insts_def] >>
  metis_tac[m2v_rewrite_blocks_static_carry]
QED
