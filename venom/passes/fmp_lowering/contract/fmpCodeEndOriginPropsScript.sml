Theory fmpCodeEndOriginProps
Ancestors
  fmpStageRel fmpStageControlLayout fmpLowerDefs fmpLowerProps fmpStepOpaque
  fmpStepLayout fmpStepRewriteOrigin fmpStepReclaim fmpStepStack fmpLowerIndexedProps
  fmpRestoreEraseProps fmpEntryRootPhase fmpRestoreCheck codegenSymRel venomInst
  o1PassContract venomWf list rich_list finite_map

Theorem fmp_code_end_origin:
  (!infos ctx runner s i ys t j.
    fmp_lower_inst infos ctx runner s i = SOME (ys,t) /\ MEM j ys /\
    (!l. i.inst_opcode = DALLOCA ==> ~MEM (Label l) i.inst_operands) /\
    (MEM j.inst_opcode [CODECOPY; CODESIZE] \/
     (j.inst_opcode = ADD /\ ?op. j.inst_operands = [Label "code_end"; op]) \/
     (j.inst_opcode = ASSIGN /\ pre_fmp_opcode i.inst_opcode)) ==>
    j = i) /\
  (!infos ctx runner f g j.
    fmp_stage_lowered infos ctx runner f g /\
    (!i l. MEM i (fn_insts f) /\ i.inst_opcode = DALLOCA ==>
      ~MEM (Label l) i.inst_operands) /\
    MEM j (fn_insts g) /\
    ((j.inst_opcode = ADD /\ ?op. j.inst_operands = [Label "code_end"; op]) \/
     (j.inst_opcode = ASSIGN /\
      ?y. j.inst_operands = [Var y] /\ ~fmp_dalloca_output f y)) ==>
    MEM j (fn_insts f))
Proof
  conj_asm1_tac
  >- (rpt gen_tac >> Cases_on `i.inst_opcode = DALLOCA` >>
      simp[fmp_lower_inst_def, AllCaseEqs(), mk_inst_def] >>
      rpt strip_tac >> gvs[pre_fmp_opcode_def] >> metis_tac[MEM]) >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `!i. MEM i (fn_insts (strip_dalloca_restores f)) ==>
      MEM i (fn_insts f) /\ i.inst_opcode <> SETFMP`
    by simp[strip_dalloca_restores_insts, MEM_FILTER] >>
  `(strip_dalloca_restores f).fn_name = f.fn_name /\
    (strip_dalloca_restores f).fn_fmp_signature = f.fn_fmp_signature` by
    simp[fmpRestoreEraseTheory.strip_dalloca_restores_def] >>
  reverse (Cases_on `f.fn_fmp_signature = NONE /\
    ?info. FLOOKUP infos f.fn_name = SOME info /\ (info.fi_needs_fmp \/ info.fi_publishes_fmp)`)
  >- (qpat_x_assum `fmp_stage_lowered _ _ _ _ _` mp_tac >>
      simp[fmp_stage_lowered_def] >> strip_tac >>
      qpat_x_assum `fmp_lower_function_with_info _ _ _ _ = _` mp_tac >>
      simp[fmp_lower_function_with_info_def, AllCaseEqs()] >>
      strip_tac >> gvs[] >>
      imp_res_tac fmp_checked_seal_some >> gvs[fmp_seal_def, fn_insts_def] >>
      metis_tac[]) >>
  pop_assum (CONJUNCTS_THEN2 assume_tac
    (qx_choose_then `info` (CONJUNCTS_THEN2 assume_tac assume_tac))) >>
  drule_all fmp_control_rewrite >> strip_tac >>
  drule_all fmp_make_root_layout_opaque_shape >> strip_tac >>
  `MEM j (fn_insts_blocks out)` by
    (qpat_x_assum `MEM j (fn_insts g)` mp_tac >>
     simp[fn_insts_def, fn_insts_blocks_MEM, fmp_install_entry_roots_def,
          MEM_MAP, PULL_EXISTS] >>
     strip_tac >> rename1 `MEM bb out` >>
     Cases_on `FLOOKUP roots bb.bb_label`
     >- (simp[] >> strip_tac >> qexists_tac `bb` >> simp[]) >>
     simp[MEM_APPEND] >> disch_then (CONJUNCTS_THEN2 assume_tac strip_assume_tac)
     >- (qexists_tac `bb` >> simp[] >> irule MEM_TAKE >> goal_assum (drule_at Any))
     >- (qpat_x_assum `(if _ then _ else _)` mp_tac >>
         Cases_on `fn_is_context_entry ectx efn /\ info.fi_needs_fmp` >>
         simp[] >> strip_tac >> gvs[FLOOKUP_EMPTY] >>
         drule_all fmp_make_entry_roots_bound >> simp[]) >>
     qexists_tac `bb` >> simp[] >> irule MEM_DROP_IMP >> goal_assum (drule_at Any)) >>
  drule_all fmp_lower_blocks_checked_entry_prefix >> strip_tac >>
  `entry.bb_instructions = users ++ OPTION_TO_LIST oldpc ++ tail` by
    (Cases_on `oldpc` >> fs[callLayoutDefsTheory.OPTION_TO_LIST_def]) >>
  `MEM j (fn_insts_blocks blocks)` by
    (qpat_x_assum `blocks = entry::rest` SUBST_ALL_TAC >>
     drule_all (SRULE [fn_insts_def] fmp_install_root_instruction_origin) >>
     strip_tac >> res_tac >> gvs[MEM]) >>
  qpat_x_assum `MEM j (fn_insts_blocks blocks)` mp_tac >>
  pure_rewrite_tac[fn_insts_blocks_MEM] >> strip_tac >>
  drule_all fmp_lower_blocks_origin >> strip_tac
  >- (rename1 `fmp_lower_inst infos ectx runner instr_s src_inst = SOME (chunk,instr_t)` >>
      `MEM src_inst (fn_insts (strip_dalloca_restores f))` by
        (simp[fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[]) >>
      qpat_assum `!i. MEM i (fn_insts (strip_dalloca_restores f)) ==> _`
        (drule_then strip_assume_tac) >>
      `pre_fmp_syntax_ok f` by
        (qpat_assum `fmp_stage_lowered _ _ _ f g` (strip_assume_tac o BETA_RULE o REWRITE_RULE [fmp_stage_lowered_def, LET_THM]) >>
         first_assum ACCEPT_TAC) >>
      `pre_fmp_opcode src_inst.inst_opcode` by
        (drule_all pre_fmp_syntax_ok_opcode >> simp[]) >>
      `!l. src_inst.inst_opcode = DALLOCA ==> ~MEM (Label l) src_inst.inst_operands` by
        (rpt strip_tac >> res_tac) >>
      qpat_assum `!infos ctx runner s i ys t j.
          fmp_lower_inst infos ctx runner s i = SOME (ys,t) /\ MEM j ys /\ _ ==> j = i`
        (qspecl_then [`infos`, `ectx`, `runner`, `instr_s`, `src_inst`, `chunk`, `instr_t`, `j`] mp_tac) >>
      qpat_assum `j.inst_opcode = ADD /\ _ \/ _` strip_assume_tac >> simp[]) >>
  gvs[mk_inst_def] >>
  rename1 `MEM (restore_point,restore_base) (fmp_plan_to_alist _ plan)` >>
  `FLOOKUP plan restore_point = SOME restore_base` by
    metis_tac[MEM_fmp_plan_to_alist] >>
  drule_all analyze_fmp_reclaims_output >> strip_tac >>
  gvs[fmp_dalloca_output_def] >> metis_tac[]
QED

Theorem fmp_code_end_var_backward_no_dalloca:
  !g x. code_end_var g x ==> !infos ctx runner f.
    fmp_stage_lowered infos ctx runner f g /\
    (!i l. MEM i (fn_insts f) /\ i.inst_opcode = DALLOCA ==>
      ~MEM (Label l) i.inst_operands) /\
    (!y. code_end_var f y ==> ~fmp_dalloca_output f y) ==>
    code_end_var f x
Proof
  Induct_on `code_end_var` >> rpt strip_tac
  >- (`MEM inst (fn_insts f)` by
        (irule (CONJUNCT2 fmp_code_end_origin) >> metis_tac[]) >>
      metis_tac[code_end_var_rules]) >>
  rename1 `inst.inst_operands = [Var y]` >>
  `code_end_var f y` by metis_tac[] >>
  `MEM inst (fn_insts f)` by
    (irule (CONJUNCT2 fmp_code_end_origin) >> metis_tac[]) >>
  metis_tac[code_end_var_rules]
QED
