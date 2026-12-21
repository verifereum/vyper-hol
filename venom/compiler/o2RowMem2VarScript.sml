Theory o2RowMem2Var
Ancestors
  o1PassContract venomFnScheduleRunner venomInst fmpRestoreCheck venomPassDispatcher mem2varDefs o2PassContract cfgReachability
  venomWf venomWfProps venomFnInstsProofs venomExecProps cfgWf
  wfSsaPhiFacts makeSsaCurrentCfg cfgNormSupplyProofs mem2varDefiniteAssignment
  callLayoutDefs irSupply lowerDloadPtrStatic rtaSupplyProofs rich_list pair list string

Triviality m2v_scan_names:
  !xs n ps names.
    EVERY (\(_,v,_). isPREFIX "alloca_" v) ps /\
    (!v. v IN names ==> isPREFIX "alloca_" v) ==>
    EVERY (\(_,v,_). isPREFIX "alloca_" v)
      (FST (SND (FOLDL (m2v_scan_step dfg) (n,ps,names) xs))) /\
    !v. v IN SND (SND (FOLDL (m2v_scan_step dfg) (n,ps,names) xs)) ==>
        isPREFIX "alloca_" v
Proof
  Induct >> simp[Excl "isPREFIX"] >> rpt gen_tac >> strip_tac >>
  Cases_on `m2v_scan_step dfg (n,ps,names) h` >> PairCases_on `r` >>
  first_x_assum irule >>
  qpat_x_assum `m2v_scan_step _ _ _ = _` mp_tac >>
  simp[m2v_scan_step_def, Excl "isPREFIX"] >>
  rpt (CASE_TAC >> gvs[Excl "isPREFIX"]) >>
  rpt strip_tac >>
  gvs[m2v_fresh_var_def, IS_PREFIX_APPEND, Excl "isPREFIX"] >>
  metis_tac[]
QED

Triviality m2v_rewrite_inst_cases:
  m2v_rewrite_inst_supply (m2v_promo_list f) s i = (out,t) ==>
  out = [i] \/
  (i.inst_opcode = MSTORE /\
   ?p v. isPREFIX "alloca_" p /\
     out = [i with <|inst_opcode := ASSIGN; inst_operands := [v];
                     inst_outputs := [p]|>]) \/
  (i.inst_opcode = MLOAD /\
   ?p. out = [i with <|inst_opcode := ASSIGN; inst_operands := [Var p]|>]) \/
  (i.inst_opcode = RETURN /\
   ?store. store.inst_opcode = MSTORE /\ store.inst_outputs = [] /\ out = [store;i])
Proof
  simp[m2v_rewrite_inst_supply_def] >> CASE_TAC >> simp[] >>
  PairCases_on `x` >> strip_tac >>
  `isPREFIX "alloca_" x1` by
    (drule_then assume_tac venomInstTheory.FIND_MEM >>
     `EVERY (\(_,v,_). isPREFIX "alloca_" v) (m2v_promo_list f)` by
       (simp[m2v_promo_list_def, m2v_scan_def] >>
        mp_tac (Q.SPECL [`FILTER (\i. i.inst_opcode = ALLOCA) (fn_insts f)`,
          `0`, `[]`, `{}`] (Q.INST [`dfg` |-> `dfg_build_function f`] m2v_scan_names)) >> simp[]) >>
     qpat_x_assum `EVERY _ (m2v_promo_list f)`
       (mp_tac o Q.SPEC `(x0,x1,x2)` o REWRITE_RULE [EVERY_MEM]) >>
     simp[]) >>
  gvs[m2v_promote_inst_supply_def, m2v_promote_inst_def, fresh_inst_id_def] >>
  rpt (IF_CASES_TAC >> gvs[]) >>
  gvs[AllCaseEqs()] >> metis_tac[]
QED

Overload m2v_keeps_inst_lists[local] = ``\xs ys.
  (!v. ~isPREFIX "alloca_" v ==>
       LENGTH (FILTER (\i. MEM v i.inst_outputs) ys) <=
       LENGTH (FILTER (\i. MEM v i.inst_outputs) xs)) /\
  (ys = [] <=> xs = []) /\
  (xs <> [] /\ is_terminator (LAST xs).inst_opcode ==> LAST ys = LAST xs) /\
  FILTER (\i. ~pre_fmp_opcode i.inst_opcode) ys =
    FILTER (\i. ~pre_fmp_opcode i.inst_opcode) xs /\
  FILTER (\i. is_param_opcode i.inst_opcode) ys =
    FILTER (\i. is_param_opcode i.inst_opcode) xs /\
  FILTER (\i. i.inst_opcode = ADD) ys = FILTER (\i. i.inst_opcode = ADD) xs /\
  FILTER (\i. i.inst_opcode = PHI) ys = FILTER (\i. i.inst_opcode = PHI) xs /\
  (!v. ~isPREFIX "alloca_" v /\
        (!i. MEM i xs /\ MEM v i.inst_outputs ==> i.inst_opcode = DALLOCA) ==>
       FILTER (\i. MEM v i.inst_outputs) ys = FILTER (\i. MEM v i.inst_outputs) xs)``

Triviality m2v_rewrite_insts_rows:
  !xs s ys t.
    m2v_rewrite_insts_supply (m2v_promo_list f) s xs = (ys,t) ==>
    m2v_keeps_inst_lists xs ys
Proof
  Induct >> simp[m2v_rewrite_insts_supply_def, Excl "isPREFIX"] >>
  rpt gen_tac >>
  Cases_on `m2v_rewrite_inst_supply (m2v_promo_list f) s h` >>
  Cases_on `m2v_rewrite_insts_supply (m2v_promo_list f) r xs` >>
  simp[Excl "isPREFIX"] >> strip_tac >> gvs[Excl "isPREFIX"] >>
  first_x_assum drule >> strip_tac >>
  rpt conj_tac
  >- (rpt strip_tac >>
      `LENGTH (FILTER (\i. MEM v i.inst_outputs) q) <=
       LENGTH (FILTER (\i. MEM v i.inst_outputs) [h])` by
        (drule_then strip_assume_tac m2v_rewrite_inst_cases >>
         gvs[Excl "isPREFIX", COND_RAND] >>
         Cases_on `v = p` >> gvs[Excl "isPREFIX", COND_RAND]) >>
      qpat_x_assum `!v. _ ==> LENGTH _ <= LENGTH _` (qspec_then `v` mp_tac) >>
      Cases_on `MEM v h.inst_outputs` >>
      fs[Excl "isPREFIX", FILTER_APPEND, LENGTH_APPEND] >> decide_tac) >>
  qpat_x_assum `!v. _ ==> LENGTH _ <= LENGTH _` kall_tac >>
  drule m2v_rewrite_inst_cases >> strip_tac >>
  Cases_on `xs = []` >>
  simp[Excl "isPREFIX", FILTER_APPEND, LAST_CONS_cond, COND_RAND, COND_RATOR] >>
  gvs[Excl "isPREFIX", pre_fmp_opcode_def, is_param_opcode_iff] >>
  gvs[Excl "isPREFIX", is_terminator_def] >>
  rpt strip_tac >> gvs[Excl "isPREFIX", AllCaseEqs()] >>
  Cases_on `v' = p` >> gvs[Excl "isPREFIX"] >>
  FIRST [qpat_x_assum `!i. _ ==> i.inst_opcode = DALLOCA`
           (mp_tac o Q.SPEC `h`) >> simp[] >> NO_TAC,
         disch_tac >> disj2_tac >> qexists_tac `h` >> simp[]]
QED

Overload m2v_row_blocks[local] = ``\b b'.
  b'.bb_label = b.bb_label /\ m2v_keeps_inst_lists b.bb_instructions b'.bb_instructions``

Triviality m2v_rewrite_blocks_rows:
  !bbs s next t.
    m2v_rewrite_blocks_supply (m2v_promo_list f) s bbs = (next,t) ==>
    LIST_REL m2v_row_blocks bbs next
Proof
  Induct >> simp[m2v_rewrite_blocks_supply_def] >>
  rpt gen_tac >>
  Cases_on `m2v_rewrite_insts_supply (m2v_promo_list f) s h.bb_instructions` >>
  Cases_on `m2v_rewrite_blocks_supply (m2v_promo_list f) r bbs` >>
  simp[] >> strip_tac >> gvs[] >>
  first_x_assum drule >> simp[] >> drule m2v_rewrite_insts_rows >> simp[]
QED

Triviality m2v_row_function:
  fn_pass_step rp (CFP_Simple VP_Mem2Var) unit s f out ==>
  LIST_REL m2v_row_blocks f.fn_blocks out.fpo_function.fn_blocks
Proof
  simp[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def,
       m2v_transform_function_supply_def, m2v_transform_function_supply_checked_def,
       m2v_transform_function_supply_raw_def, AllCaseEqs(), PULL_EXISTS] >>
  rpt strip_tac >> gvs[] >> drule m2v_rewrite_blocks_rows >> simp[]
QED

Triviality m2v_filter_blocks:
  LIST_REL m2v_row_blocks bbs bbs' ==>
  FILTER (\i. ~pre_fmp_opcode i.inst_opcode) (fn_insts_blocks bbs') =
    FILTER (\i. ~pre_fmp_opcode i.inst_opcode) (fn_insts_blocks bbs) /\
  FILTER (\i. i.inst_opcode = ADD) (fn_insts_blocks bbs') =
    FILTER (\i. i.inst_opcode = ADD) (fn_insts_blocks bbs) /\
  (!v. ~isPREFIX "alloca_" v ==>
       LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts_blocks bbs')) <=
       LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts_blocks bbs))) /\
  (!v. ~isPREFIX "alloca_" v /\
       (!i. MEM i (fn_insts_blocks bbs) /\ MEM v i.inst_outputs ==>
          i.inst_opcode = DALLOCA) ==>
       FILTER (\i. MEM v i.inst_outputs) (fn_insts_blocks bbs') =
       FILTER (\i. MEM v i.inst_outputs) (fn_insts_blocks bbs))
Proof
  qid_spec_tac `bbs'` >> Induct_on `bbs` >>
  simp[fn_insts_blocks_def, Excl "isPREFIX"] >>
  Cases_on `bbs'` >> simp[fn_insts_blocks_def, FILTER_APPEND, Excl "isPREFIX"] >>
  rpt strip_tac >> res_tac >> gvs[Excl "isPREFIX"]
  >~ [`LENGTH _ + LENGTH _ <= LENGTH _ + LENGTH _`]
  >- (qpat_assum `!bs. LIST_REL _ _ bs ==> _` (drule_then strip_assume_tac) >>
      qpat_assum `!u. _ ==> LENGTH (FILTER _ (fn_insts_blocks _)) <= _`
        (drule_then assume_tac) >>
      qpat_assum `!u. _ ==> LENGTH (FILTER _ _.bb_instructions) <= _`
        (drule_then assume_tac) >>
      decide_tac) >>
  rpt (AP_TERM_TAC ORELSE AP_THM_TAC) >> metis_tac[]
QED

Theorem o2_mem2var_pre_fmp_syntax_ok:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_Mem2Var) unit s f out /\
    pre_fmp_syntax_ok f /\ EVERY (\v. ~isPREFIX "alloca_" v) (fn_ir_vars f) ==>
    pre_fmp_syntax_ok out.fpo_function
Proof
  rpt strip_tac >> drule m2v_row_function >> strip_tac >>
  drule m2v_filter_blocks >> rewrite_tac[GSYM fn_insts_def] >>
  strip_tac >>
  irule lowerDloadPtrStaticTheory.lower_dload_pre_fmp_syntax_transfer >>
  qexists_tac `f` >> simp[] >>
  conj_tac
  >- (rpt strip_tac >>
      `MEM alloc (fn_insts f) /\ MEM v alloc.inst_outputs` by
        (qpat_assum `FILTER _ _ = [alloc]`
          (mp_tac o AP_TERM (Term `MEM (alloc:instruction)`)) >> simp[MEM_FILTER]) >>
      `~isPREFIX "alloca_" v` by
        (`MEM v (FLAT (MAP (\i. i.inst_outputs) (fn_insts_blocks f.fn_blocks)))` by
           (simp[MEM_FLAT, MEM_MAP] >> qexists_tac `alloc.inst_outputs` >>
            simp[GSYM fn_insts_def] >> qexists_tac `alloc` >> simp[]) >>
         drule fn_insts_blocks_outputs_ir_vars >>
         qpat_x_assum `EVERY _ (fn_ir_vars f)` mp_tac >>
         simp[EVERY_MEM, fn_ir_vars_def]) >>
      qpat_x_assum `!v. _ ==> FILTER _ _ = FILTER _ _`
        (qspec_then `v` mp_tac) >> simp[] >>
      impl_tac >> simp[] >> rpt strip_tac >>
      `i' = alloc` by
        (qpat_x_assum `FILTER _ _ = [alloc]`
           (mp_tac o AP_TERM (Term `MEM (i':instruction)`)) >> simp[MEM_FILTER]) >>
      simp[]) >>
  rpt strip_tac >>
  qpat_x_assum `FILTER (\i. ~pre_fmp_opcode i.inst_opcode) _ = _`
    (mp_tac o AP_TERM (Term `MEM (j:instruction)`)) >> simp[MEM_FILTER]
QED

Triviality kept_terminator_keeps_succs:
  bb_well_formed bb /\ m2v_keeps_inst_lists bb.bb_instructions bb'.bb_instructions ==>
  bb_succs bb' = bb_succs bb
Proof
  strip_tac >>
  qpat_x_assum `bb_well_formed bb`
    (strip_assume_tac o REWRITE_RULE [bb_well_formed_def]) >>
  `bb'.bb_instructions <> []` by metis_tac[] >>
  `LAST bb'.bb_instructions = LAST bb.bb_instructions` by metis_tac[] >>
  simp[bb_succs_def] >>
  Cases_on `bb.bb_instructions` >> Cases_on `bb'.bb_instructions` >>
  simp[] >> metis_tac[]
QED

Triviality m2v_row_cfg:
  wf_function f /\ LIST_REL m2v_row_blocks f.fn_blocks g.fn_blocks ==>
  fn_labels g = fn_labels f /\ fn_cfg_edge g = fn_cfg_edge f /\
  fn_entry_label g = fn_entry_label f
Proof
  strip_tac >>
  `LIST_REL (\bb bb'. bb'.bb_label = bb.bb_label /\ bb_succs bb' = bb_succs bb)
      f.fn_blocks g.fn_blocks` by
     (`EVERY bb_well_formed f.fn_blocks` by fs[wf_function_def, EVERY_MEM] >>
      qpat_x_assum `LIST_REL _ _ _` mp_tac >>
      qpat_x_assum `EVERY bb_well_formed _` mp_tac >>
      qspec_tac (`g.fn_blocks`, `ys`) >> qspec_tac (`f.fn_blocks`, `xs`) >>
      Induct >> gen_tac >> Cases_on `ys` >> simp[] >> rpt strip_tac
      >- (irule kept_terminator_keeps_succs >> simp[]) >>
      first_x_assum irule >> simp[]) >>
  qpat_x_assum `LIST_REL m2v_row_blocks _ _` kall_tac >>
  `fn_labels g = fn_labels f` by
    (fs[fn_labels_def, LIST_REL_EL_EQN] >> simp[LIST_EQ_REWRITE, EL_MAP]) >>
  `fn_cfg_edge g = fn_cfg_edge f` by
    (simp[FUN_EQ_THM, fn_cfg_edge_def] >>
     rpt gen_tac >> eq_tac >> strip_tac
     >- (drule_all_then strip_assume_tac LIST_REL_MEM_IMP_R >> gvs[] >> metis_tac[]) >>
     drule_all_then strip_assume_tac LIST_REL_MEM_IMP >> gvs[] >> metis_tac[]) >>
  Cases_on `f.fn_blocks` >> Cases_on `g.fn_blocks` >>
  gvs[fn_entry_label_def, entry_block_def]
QED

Theorem o2_mem2var_all_reachable:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_Mem2Var) unit s f out /\
    o1_fn_shape_at ShapeO2 unit.cu_context f /\ all_reachable f ==>
    all_reachable out.fpo_function
Proof
  rpt strip_tac >> drule m2v_row_function >> strip_tac >>
  `wf_function f` by fs[o1_fn_shape_at_def] >>
  drule_all_then strip_assume_tac m2v_row_cfg >>
  irule cfg_preserves_all_reachable >> qexists_tac `f` >> simp[]
QED

Theorem m2v_row_fresh_names_disjoint:
  EVERY (\v. ~isPREFIX "alloca_" v) (fn_ir_vars f) ==>
  m2v_fresh_names_disjoint f
Proof
  simp[EVERY_MEM, m2v_fresh_names_disjoint_def, Excl "isPREFIX"] >>
  rpt strip_tac >>
  `isPREFIX "alloca_" v` by
    (mp_tac (Q.SPECL [`FILTER (\i. i.inst_opcode = ALLOCA) (fn_insts f)`,
        `0`, `[]`, `{}`] (Q.INST [`dfg` |-> `dfg_build_function f`] m2v_scan_names)) >>
     fs[m2v_fresh_vars_def, m2v_scan_def, Excl "isPREFIX"] >>
     metis_tac[]) >>
  drule_then strip_assume_tac fn_insts_mem_block >>
  qpat_x_assum `!u. MEM u (fn_ir_vars f) ==> _` (qspec_then `v` mp_tac) >>
  simp[fn_ir_vars_member, Excl "isPREFIX"] >>
  metis_tac[venomInstTheory.operand_var_in_inst_uses]
QED

Theorem o2_mem2var_defs_reach_uses:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_Mem2Var) unit s f out /\
    o1_fn_shape_at ShapeO2 unit.cu_context f /\ wf_ssa f /\
    m2v_promotable_wf f /\
    EVERY (\v. ~isPREFIX "alloca_" v) (fn_ir_vars f) ==>
    fn_defs_reach_uses out.fpo_function
Proof
  rpt gen_tac >> strip_tac >>
  `?s'. m2v_transform_function_supply s f = SOME (out.fpo_function,s')` by
    (gvs[fn_pass_step_def, execute_configured_fn_pass_def, AllCaseEqs(),
         fn_pass_output_def] >> Cases_on `z` >> simp[]) >>
  `wf_function f /\ fn_inst_wf f` by fs[o1_fn_shape_at_def] >>
  drule_then assume_tac m2v_row_fresh_names_disjoint >>
  drule_all_then ACCEPT_TAC m2v_transform_defs_reach_uses
QED

Theorem o2_mem2var_phi_input_facts:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_Mem2Var) unit s f out /\
    o1_fn_shape_at ShapeO2 unit.cu_context f /\ wf_ssa f /\
    EVERY (\v. ~isPREFIX "alloca_" v) (fn_ir_vars f) ==>
    fn_phi_operands_single_def out.fpo_function /\
    fn_phis_cover_preds out.fpo_function /\
    fn_phi_outputs_single_def out.fpo_function /\
    (!bb inst. MEM bb out.fpo_function.fn_blocks /\
       MEM inst bb.bb_instructions /\ inst.inst_opcode = PHI ==>
       ALL_DISTINCT (MAP FST (phi_pairs inst.inst_operands)) /\
       !l v. MEM (l,v) (phi_pairs inst.inst_operands) ==>
         fn_cfg_edge out.fpo_function l bb.bb_label)
Proof
  rpt gen_tac >> strip_tac >>
  `wf_function f` by fs[o1_fn_shape_at_def] >>
  drule_then assume_tac m2v_row_function >>
  drule_all_then strip_assume_tac m2v_row_cfg >>
  drule_then (strip_assume_tac o REWRITE_RULE [GSYM fn_insts_def]) m2v_filter_blocks >>
  drule_then strip_assume_tac wf_ssa_phi_input_facts >>
  `!bb inst. MEM bb out.fpo_function.fn_blocks /\ MEM inst bb.bb_instructions /\
      inst.inst_opcode = PHI ==>
      ?src. MEM src f.fn_blocks /\ src.bb_label = bb.bb_label /\
            MEM inst src.bb_instructions` by
    (rpt strip_tac >> drule_all_then strip_assume_tac LIST_REL_MEM_IMP_R >>
     qpat_x_assum `(\b b'. m2v_row_blocks b b') _ _`
       (strip_assume_tac o SIMP_RULE bool_ss []) >>
     qpat_assum `FILTER (\i. i.inst_opcode = PHI) _ = _`
       (mp_tac o AP_TERM (Term `MEM (inst:instruction)`)) >>
     simp[MEM_FILTER] >> metis_tac[]) >>
  `!bb inst v. MEM bb f.fn_blocks /\ MEM inst bb.bb_instructions /\
      MEM v (inst_ir_vars inst) ==> ~isPREFIX "alloca_" v` by
    (qpat_x_assum `EVERY _ (fn_ir_vars f)` mp_tac >>
     simp[Excl "isPREFIX", EVERY_MEM, fn_ir_vars_member, inst_ir_vars_def] >>
     metis_tac[]) >>
  `!v. ~isPREFIX "alloca_" v ==>
      LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts out.fpo_function)) <= 1` by
    (rpt strip_tac >>
     `LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts f)) <= 1` by
       (irule ssa_outputs_single_def >> fs[wf_ssa_def, ssa_form_def]) >>
     qpat_assum `!v. _ ==> LENGTH _ <= LENGTH _` (drule_then assume_tac) >>
     decide_tac) >>
  simp[fn_phi_operands_single_def_def, fn_phis_cover_preds_def,
       fn_phi_outputs_single_def_def] >>
  rpt conj_tac >> rpt strip_tac >>
  qpat_assum `!bb inst. MEM bb out.fpo_function.fn_blocks /\ _ ==> ?src. _`
    (drule_all_then strip_assume_tac)
  >- (qpat_assum `!v. ~isPREFIX "alloca_" v ==> LENGTH _ <= 1` irule >>
      metis_tac[inst_ir_vars_def, inst_uses_def, MEM_APPEND, MEM_phi_pairs_SND_operand_vars])
  >- (qpat_x_assum `fn_phis_cover_preds f` (mp_tac o REWRITE_RULE [fn_phis_cover_preds_def]) >>
      metis_tac[])
  >- (qpat_assum `!v. ~isPREFIX "alloca_" v ==> LENGTH _ <= 1` irule >>
      metis_tac[inst_ir_vars_def, MEM_APPEND]) >>
  metis_tac[]
QED

Theorem o2_mem2var_no_late_params:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_Mem2Var) unit s f out /\
    EVERY (\bb. no_param_insts bb.bb_instructions) (TL f.fn_blocks) ==>
    EVERY (\bb. no_param_insts bb.bb_instructions) (TL out.fpo_function.fn_blocks)
Proof
  rpt strip_tac >> drule m2v_row_function >> strip_tac >>
  Cases_on `f.fn_blocks` >> Cases_on `out.fpo_function.fn_blocks` >> gvs[] >>
  simp[EVERY_MEM, no_param_insts_def, GSYM FILTER_EQ_NIL] >>
  fs[EVERY_MEM, no_param_insts_def, GSYM FILTER_EQ_NIL] >>
  rpt strip_tac >> drule_all_then strip_assume_tac LIST_REL_MEM_IMP_R >>
  gvs[]
QED

Theorem o2_mem2var_no_label_second_add:
  fn_pass_step rp (CFP_Simple VP_Mem2Var) unit s f out /\
  EVERY (\i. i.inst_opcode = ADD ==> ~?a l. i.inst_operands = [a; Label l])
    (fn_insts f) ==>
  EVERY (\i. i.inst_opcode = ADD ==> ~?a l. i.inst_operands = [a; Label l])
    (fn_insts out.fpo_function)
Proof
  strip_tac >> drule m2v_row_function >> strip_tac >>
  drule m2v_filter_blocks >> rewrite_tac[GSYM fn_insts_def] >>
  strip_tac >>
  fs[EVERY_MEM] >> rpt strip_tac >>
  `MEM i (fn_insts f)` by
    (qpat_assum `FILTER (\i. i.inst_opcode = ADD) _ = _`
       (mp_tac o AP_TERM (Term `MEM (i:instruction)`)) >> simp[MEM_FILTER]) >>
  metis_tac[]
QED
