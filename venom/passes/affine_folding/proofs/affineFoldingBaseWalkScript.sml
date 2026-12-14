Theory affineFoldingBaseWalk
Ancestors
  affineFoldingDefs passSharedDefs dfgDefs list pred_set venomInst venomState

Theorem af_extract_val_lit_cases:
  af_extract_val_lit inst = SOME (src,lit) ==>
  (?w. lit = Lit w) /\
  (inst.inst_operands = [src;lit] \/ inst.inst_operands = [lit;src])
Proof
  rw[af_extract_val_lit_def, AllCaseEqs()] >>
  Cases_on `lit` >> gvs[is_lit_op_def]
QED

Theorem af_effective_base_cong:
  !dfg visited current target.
    (!v prod src. dfg_get_def dfg v = SOME prod /\ guard (Var v) /\
        prod.inst_opcode = ASSIGN /\ prod.inst_operands = [src] ==>
        guard src /\ value (Var v) = value src) /\
    (!v prod src lit. dfg_get_def dfg v = SOME prod /\ guard (Var v) /\
        prod.inst_opcode = ADD /\ af_extract_val_lit prod = SOME (src,lit) ==>
        guard src /\ value (Var v) = value src) /\ guard current ==>
    guard (af_effective_base dfg visited current target) /\
    value (af_effective_base dfg visited current target) = value current
Proof
  ho_match_mp_tac af_effective_base_ind >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  ONCE_REWRITE_TAC[af_effective_base_def] >>
  Cases_on `current = target` >> ASM_REWRITE_TAC[]
  >- (qpat_x_assum `current = target` (SUBST_ALL_TAC o SYM) >> first_assum ACCEPT_TAC) >>
  Cases_on `current` >>
  PURE_ASM_REWRITE_TAC[operand_case_def, operand_distinct, operand_11] >>
  BETA_TAC >> simp[] >>
  rename1 `guard (Var v)` >>
  Cases_on `LENGTH (dfg_get_uses dfg v) > 1` >> asm_rewrite_tac[] >>
  Cases_on `dfg_get_def dfg v` >>
  asm_rewrite_tac[optionTheory.option_case_def] >> BETA_TAC >> simp[] >>
  rename1 `dfg_get_def dfg v = SOME prod` >>
  Cases_on `prod.inst_id IN visited` >> asm_rewrite_tac[] >>
  Cases_on `prod.inst_opcode = ASSIGN` >> asm_rewrite_tac[]
  >- (Cases_on `prod.inst_operands` >- simp[] >>
      rename1 `prod.inst_operands = src::rest` >>
      Cases_on `rest` >> simp[] >>
      qpat_x_assum `!v p src. _ /\ _ /\ p.inst_opcode = ASSIGN /\ _ ==> _`
        (fn rule =>
          qspecl_then [`v`,`prod`,`src`] mp_tac rule >>
          simp[] >> strip_tac >> assume_tac rule) >>
      qpat_x_assum `!k p a rest. _ ==> _`
        (qspecl_then [`v`,`prod`,`src`,`[]`] mp_tac) >>
      ASM_REWRITE_TAC[operand_11, listTheory.NOT_CONS_NIL]) >>
  Cases_on `prod.inst_opcode = ADD` >> asm_rewrite_tac[] >>
  Cases_on `af_extract_val_lit prod` >- simp[] >>
  rename1 `af_extract_val_lit prod = SOME pair` >>
  PairCases_on `pair` >> simp[] >>
  rename1 `af_extract_val_lit prod = SOME (src,lit)` >>
  qpat_x_assum `!v p src lit. _ /\ _ /\ p.inst_opcode = ADD /\ _ ==> _`
    (fn rule =>
      qspecl_then [`v`,`prod`,`src`,`lit`] mp_tac rule >>
      simp[] >> strip_tac >> assume_tac rule) >>
  qpat_x_assum `!k p pair src lit. _ ==> _`
    (qspecl_then [`v`,`prod`,`(src,lit)`,`src`,`lit`] mp_tac) >>
  ASM_REWRITE_TAC[operand_11]
QED

Theorem af_rewrite_inst_base_walk:
  af_rewrite_inst dfg info inst = SOME result ==>
  ?src lit base eff.
    (inst.inst_operands = [src;lit] \/ inst.inst_operands = [lit;src]) /\
    (?w. lit = Lit w) /\
    MEM src inst.inst_operands /\
    eff = af_effective_base dfg {} src base /\
    (result.inst_operands = [eff] \/ ?w. result.inst_operands = [Lit w;eff])
Proof
  strip_tac >>
  gvs[af_rewrite_inst_def, LET_THM, AllCaseEqs()] >>
  gvs[af_extract_val_lit_def, af_extract_sub_val_lit_def, AllCaseEqs()] >>
  rename1 `is_lit_op lit` >> Cases_on `lit` >> gvs[is_lit_op_def] >>
  metis_tac[]
QED
