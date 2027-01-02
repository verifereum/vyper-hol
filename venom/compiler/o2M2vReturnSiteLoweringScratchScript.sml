Theory o2M2vReturnSiteLoweringScratch
Ancestors
  o2M2vReturnSiteScratch o2M2vReturnPieceHeadersScratch
  o2LoweredReturnsLinkedScratch loweringOutputFreshness firstRepeatPhi
  firstRepeatNonassignOutputs compileUnit vyperTypeContract venomInst list
  venomLayout[qualified] words[qualified]

Theorem m2v_return_site_lowering:
  !deploy layouts target mods art exps rp rbc unit.
    check_contract deploy layouts target mods = SOME art /\
    exports_ok layouts target mods exps /\
    (if deploy then lower_vyper_deploy_unit_mods mods exps rp rbc
     else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit ==>
    EVERY (\fn. m2v_return_site_fact fn /\ fn_nonassign_outputs_single_def fn)
      unit.cu_context.ctx_functions
Proof
  rpt gen_tac >> strip_tac >>
  simp_tac bool_ss [EVERY_MEM] >> gen_tac >> strip_tac >>
  `fn_nonassign_outputs_single_def fn` by
    (rewrite_tac [fn_nonassign_outputs_single_def_filter] >>
     Cases_on `deploy` >> gvs[]
     >- (drule (BETA_RULE lowering_deploy_unique_nonassign_outputs) >>
         metis_tac[]) >>
     drule (BETA_RULE lowering_runtime_unique_nonassign_outputs) >>
     metis_tac[]) >>
  simp[] >>
  `!writer name i.
      MEM writer (fn_insts fn) /\ writer.inst_opcode <> ASSIGN /\
      MEM name writer.inst_outputs /\ MEM i (fn_insts fn) /\
      MEM name i.inst_outputs ==> i = writer` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `fn_nonassign_outputs_single_def fn`
       (mp_tac o REWRITE_RULE [fn_nonassign_outputs_single_def_filter]) >>
     disch_then (qspecl_then [`writer`,`name`] mp_tac) >>
     simp[] >> disch_then (mp_tac o AP_TERM ``MEM (i:instruction)``) >>
     simp[MEM_FILTER]) >>
  drule_all o2_lowered_fn_returns_linked >>
  simp_tac bool_ss [lowered_returns_linked_def, m2v_return_site_fact_def] >>
  disch_tac >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `!inst v rest. MEM inst (fn_insts fn) /\ _ ==> _`
    (qspecl_then [`inst`,`v`,`rest`] mp_tac) >>
  asm_rewrite_tac [] >>
  disch_then (qx_choose_then `d` strip_assume_tac) >>
  (qexists_tac `d` >>
   ntac 2 (conj_tac >- simp[]) >>
   conj_tac >-
     (gen_tac >> strip_tac >>
      qpat_assum `!writer name i. _ ==> i = writer`
        (qspecl_then [`d`,`v`,`i`] match_mp_tac) >> simp[]))
  >- (DISJ1_TAC >> simp[])
  >~ [`d.inst_operands = [Var _; Lit _]`]
  >- (DISJ2_TAC >> DISJ1_TAC >> conj_tac >- simp[] >>
  rename1 `d.inst_operands = [Var alloc_name; Lit _]` >>
  rename1 `backing.inst_outputs = [alloc_name]` >>
  qexistsl_tac [`alloc_name`,`32w`,`backing`] >>
  simp[wordsTheory.dimword_def, venomLayoutTheory.dimindex_256] >>
  gen_tac >> strip_tac >>
  qpat_assum `!writer name i. _ ==> i = writer`
    (qspecl_then [`backing`,`alloc_name`,`i`] match_mp_tac) >> simp[]) >>
  simp[]
QED
