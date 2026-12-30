(* Statements only: the Mem2Var row with the return-site fact at row 0, under
   a trial name, and the contract of pass 0 over it. *)
Theory o2M2vRow0Scratch
Ancestors
  o2M2vStoreLineCarryScratch o2M2vStoreLineScratch o2M2vReturnSiteScratch
  o2FnRowCheck fnScheduleRowContract o2PassContract o2UnitShapeDefs
  venomPassSchedule o2M2vReturnSiteScfgScratch o2WalkLinearSplitsScratch

(* m2v_fn_row_no_djmp with one more conjunct, the last. *)
Definition m2v_fn_row_no_djmp_site_def:
  m2v_fn_row_no_djmp_site k fn <=>
    o2_fn_row_no_djmp k fn /\
    (k <= 8 ==> m2v_store_line k fn /\ m2v_return_size_line k fn) /\
    (k = 0 ==> m2v_return_site_fact fn)
End

Theorem m2v_row0_contract:
  !rp. rows_step_contract_with_shape ShapeO2 m2v_fn_row_no_djmp_site 0 rp (CFP_Simple VP_SimplifyCFG)
Proof
  gen_tac >> REWRITE_TAC [rows_step_contract_with_shape_def] >>
  rpt gen_tac >> strip_tac >>
  `EVERY (\g. ?j. o2_fn_row_no_djmp j g) observed.cu_context.ctx_functions` by
    (qpat_assum `EVERY (\g. ?j. m2v_fn_row_no_djmp_site j g) _` mp_tac >>
     simp[NoAsms, listTheory.EVERY_MEM, m2v_fn_row_no_djmp_site_def] >> metis_tac[]) >>
  qpat_assum `m2v_fn_row_no_djmp_site 0 fn`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [m2v_fn_row_no_djmp_site_def]) >>
  `rows_step_contract_with_shape ShapeO2 o2_fn_row_no_djmp 0 rp (CFP_Simple VP_SimplifyCFG)` by
    (irule o2_walk_simplify_cfg_linear >> simp[]) >>
  pop_assum (mp_tac o REWRITE_RULE [rows_step_contract_with_shape_def]) >>
  disch_then (qspecl_then [`observed`, `s`, `fn`, `out`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  `o1_fn_shape_at ShapeO2 observed.cu_context fn` by metis_tac[o2WalkCertIntroTheory.walk_step_input_shape] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [o1_fn_shape_at_components]) >>
  `fn_defs_reach_uses fn /\ EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn)` by
    (qpat_assum `o2_fn_row_no_djmp 0 fn` mp_tac >> simp[NoAsms, o2_fn_row_no_djmp_def, o2_fn_row_def]) >>
  `scfg_jnz_condition_ok fn` by
    (irule simplifyCfgWfssaTheory.o2_label_positions_ok_jnz_condition_ok >>
     qpat_assum `fn_shape_ok_at ShapeO2 fn` mp_tac >>
     simp[NoAsms, o2UnitShapePropsTheory.fn_shape_ok_at_components, listTheory.EVERY_MEM, inst_shape_ok_at_def] >> metis_tac[]) >>
  `out.fpo_function = simplify_cfg_fn fn` by metis_tac[o1ContractSimplifyCfgTheory.simplify_cfg_pass_step_function] >>
  `m2v_store_line 1 (simplify_cfg_fn fn)` by
    (irule m2v_store_line_simplify_cfg_carry >> simp[]) >>
  `m2v_return_site_fact (simplify_cfg_fn fn)` by
    (irule m2v_return_site_simplify_cfg_carry >> simp[]) >>
  `m2v_return_size_line 1 (simplify_cfg_fn fn)` by
    metis_tac[m2v_return_site_size_line] >>
  fs[m2v_fn_row_no_djmp_site_def]
QED
