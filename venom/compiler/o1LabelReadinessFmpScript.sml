Theory o1LabelReadinessFmp
Ancestors
  o1PassContract fmpStepRewrite fmpStepRewriteSupply
  fmpStepRewriteOrigin fmpStepRetpcShape fmpLowerDefs
  fmpAnalysisProps venomInst unitLabelMapIdentity list rich_list
  fmpStepPredicateTransport fmpStepRestrictionClosure venomPassDispatcher
  fmpRestoreEraseProps

Theorem fmp_inst_all_label_origin[local]:
  fmp_lower_inst infos ctx runner s inst = SOME (out,s') /\
  MEM j out /\ MEM (Label l) j.inst_operands ==>
  MEM (Label l) inst.inst_operands
Proof
  rpt strip_tac >>
  gvs[fmp_lower_inst_def, AllCaseEqs(), mk_inst_def, MEM_APPEND]
  >- metis_tac[APPEND_FRONT_LAST, MEM_APPEND, MEM, NULL_EQ]
  >- metis_tac[APPEND_FRONT_LAST, MEM_APPEND, MEM, NULL_EQ] >>
  drule fmp_resolve_invoke_some >> strip_tac >>
  drule lookup_function_name >> strip_tac >> gvs[MEM_APPEND] >>
  qpat_x_assum `MEM _ (if _ then _ else _)` mp_tac >>
  IF_CASES_TAC >> simp[]
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >> drule fmp_lower_function_every >>
  disch_then (qspec_then `\j. ~MEM (Label l) j.inst_operands` mp_tac) >>
  simp[EVERY_MEM] >>
  (impl_tac >- (rpt conj_tac
    >- (rpt strip_tac >> metis_tac[fmp_inst_all_label_origin])
    >- (rpt strip_tac >> drule fmp_emit_restores_restrictions >>
        rewrite_tac[EVERY_MEM] >> strip_tac >> metis_tac[]) >>
    rpt strip_tac >> drule fmp_make_root_layout_restrictions >>
    rewrite_tac[EVERY_MEM, MEM_APPEND] >> strip_tac >> metis_tac[])) >> simp[]
QED
*)
Theorem fmp_function_no_label[local]:
  fmp_lower_function ctx s fn = SOME (fn',s') /\
  (!i. MEM i (fn_insts fn) ==> ~MEM (Label l) i.inst_operands) ==>
  !i. MEM i (fn_insts fn') ==> ~MEM (Label l) i.inst_operands
Proof
  strip_tac >>
  `!labels cfg ends runner supply roots out lbl j.
    fmp_make_entry_roots cfg ends runner supply labels = SOME (roots,out) /\
    FLOOKUP roots lbl = SOME j ==> ~MEM (Label l) j.inst_operands` by
    (Induct >> simp[fmp_make_entry_roots_def, finite_mapTheory.FLOOKUP_EMPTY,
                   AllCaseEqs(), LET_THM] >>
     rpt strip_tac >> Cases_on `h = lbl` >>
     gvs[finite_mapTheory.FLOOKUP_UPDATE, mk_inst_def] >>
     metis_tac[]) >>
  drule fmp_lower_function_every >>
  disch_then (qspec_then `\j. ~MEM (Label l) j.inst_operands` mp_tac) >>
  pure_rewrite_tac[EVERY_MEM] >> CONV_TAC (DEPTH_CONV BETA_CONV) >>
  asm_rewrite_tac[] >> impl_tac
  >- (rpt conj_tac
      >- (rpt strip_tac >> metis_tac[fmp_inst_all_label_origin])
      >- (rpt strip_tac >> drule fmp_emit_restores_restrictions >>
          pure_rewrite_tac[EVERY_MEM] >> strip_tac >>
          qpat_assum `!j. MEM j out ==> _` (drule_then strip_assume_tac) >>
          rule_assum_tac (CONV_RULE (DEPTH_CONV BETA_CONV)) >> fs[])
      >- (rpt strip_tac >> drule fmp_make_root_layout_restrictions >>
          pure_rewrite_tac[EVERY_MEM, MEM_APPEND] >> strip_tac >>
          qpat_assum `!j. MEM j _ \/ MEM j _ ==> _` (qspec_then `e` mp_tac) >>
          CONV_TAC (DEPTH_CONV BETA_CONV) >> asm_rewrite_tac[] >>
          strip_tac >> res_tac) >>
      metis_tac[]) >> simp[]
QED

Theorem fmp_pass_no_runtime_begin:
 !rpolicy observed s fn out.
 fn_pass_step rpolicy (CFP_Simple VP_FmpLowering) observed s fn out /\
 o1_fn_shape observed.cu_context fn /\
 (!i. MEM i (fn_insts fn) ==> ~MEM (Label "runtime_begin") i.inst_operands) ==>
 !i. MEM i (fn_insts out.fpo_function) ==> ~MEM (Label "runtime_begin") i.inst_operands
Proof
  rpt gen_tac >> strip_tac >>
  gvs[fn_pass_step_def, execute_configured_fn_pass_def, AllCaseEqs()] >>
  drule fmp_lower_function_with_restores_strip >> strip_tac >>
  `!i. MEM i (fn_insts (strip_dalloca_restores fn)) ==>
       ~MEM (Label "runtime_begin") i.inst_operands` by
    (simp[strip_dalloca_restores_insts, MEM_FILTER] >> metis_tac[]) >>
  drule (Q.INST [`l` |-> `"runtime_begin"`] fmp_function_no_label) >> simp[]
QED
