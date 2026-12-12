Theory o1LowerDloadRunnerExec
Ancestors
  gasEvents gasEventsFuel ctxLookupAgreeHelpers
  o1LowerDloadRunner o1LowerDloadNonCallContinuation
  o1LowerDloadRunnerEndpoints o1LowerDloadUnchangedFetch
  o1LowerDloadRunnerBoundary o1ContractSimplifyCfg o1ContractSimplifyCfgSrcFrame o1PassContract ptrDiscipline o1SafeUpto
  dretDesugarDefs fmpRestoreEraseProps opcodeClass o1PassLift
  o1LowerDloadJointRelation o1LowerDloadOccurrence
  passSimulationDefs venomExecSemantics venomExecProps venomInstProps
  venomInst venomWf contextCodegenRel list

val ldExecClause = snd (dest_conj (fst (dest_imp
  (concl ld_runner_conditional_induction_events_fuel))));
val ldPacket = fst (strip_comb (fst (dest_imp
  (concl ld_runner_packet_terminates))));

Theorem ld_fmp_free_intret_ret:
  fmp_free_ctx C /\ o1_ctx_shape C /\ MEM fn C.ctx_functions /\
  MEM i (fn_insts fn) /\ i.inst_opcode <> INVOKE /\
  step_inst fuel C i s = IntRet ir se ==>
  i.inst_opcode = RET
Proof
  strip_tac >>
  `pre_fmp_syntax_ok fn /\ no_dret fn` by
    fs[fmp_free_ctx_def, o1_ctx_shape_def, EVERY_MEM, o1_fn_shape_def] >>
  drule_all pre_fmp_syntax_ok_opcode >> strip_tac >>
  drule step_inst_intret_opcodes >>
  fs[no_dret_def, EVERY_MEM] >> strip_tac >>
  gvs[fmpRestoreCheckTheory.pre_fmp_opcode_def]
QED

Theorem ld_joint_current_bb[local]:
  ld_joint_boundary vs C C' lo D stk PG G tn fn i s t
    n a U B HP H sites X ts ==> s.vs_current_bb = t.vs_current_bb
Proof
  simp[ld_joint_boundary_def, ld_joint_frame_def, ld_joint_control_def] >>
  metis_tac[]
QED

Triviality ld_joint_decode_alloca_bound:
  ld_joint_boundary vs C C' lo D stk PG G tn fn inst s t
    n a U B HP H sites X ts /\
  o1_ctx_shape C /\ mem_inv dload_headroom_ok C vs /\
  callee_first names C.ctx_functions ==>
  t.vs_alloca_next < 2 ** 254
Proof
  strip_tac >>
  drule_all o1LowerDloadScratchCountTheory.ld_joint_scratch_count >> strip_tac >>
  drule ld_joint_source >>
  disch_then (strip_assume_tac o MATCH_MP occ_frame_reachable_projection) >>
  `!name f. lookup_function name C.ctx_functions = SOME f ==> wf_function f` by
    metis_tac[o1LowerDloadOccurrenceHeadroomTheory.ld_ctx_shape_lookup_wf] >>
  drule_all o1LowerDloadRawBridgeTheory.ld_frame_raw_reachable >> strip_tac >>
  `s.vs_alloca_next + 32 * ctx_dload_count C < 2 ** 254` by
    (qpat_x_assum `mem_inv dload_headroom_ok C vs` mp_tac >>
     simp[unitMemInvTheory.mem_inv_raw_reachable,
          lowerDloadDefsTheory.dload_headroom_ok_def] >>
     metis_tac[]) >>
  fs[ld_joint_boundary_def, ld_joint_frame_def] >> decide_tac
QED

Triviality ld_decode_reloc_base:
  occurrence_env_ok floor B owners H G /\ ld_joint_erasure sites B ==>
  ?reloc.
    (!v b z. FLOOKUP G v = SOME (b,z) /\ FLOOKUP H v = NONE ==> reloc v = b) /\
    (!v id. FLOOKUP H v = SOME id ==>
       ?b c z. FLOOKUP G v = SOME (b,z) /\
         FLOOKUP sites id = SOME (b,c,z) /\ reloc v = c)
Proof
  strip_tac >>
  qexists_tac `\v. case FLOOKUP H v of
    NONE => FST (THE (FLOOKUP G v))
  | SOME id => FST (SND (THE (FLOOKUP sites id)))` >>
  simp[occurrence_env_ok_def] >> rpt strip_tac >>
  `?site. FLOOKUP B id = SOME site /\ FLOOKUP G v = SOME site` by
    fs[occurrence_env_ok_def] >>
  PairCases_on `site` >>
  drule ld_joint_erasure_lookup >> strip_tac >> res_tac >> simp[] >>
  metis_tac[]
QED

Triviality ld_decode_reloc_consistent:
  occurrence_env_ok floor B owners H G /\
  ld_dyn_floor_ok floor lo sites X /\ ld_joint_geometry sites X lo owners /\
  (!v b z. FLOOKUP G v = SOME (b,z) /\ FLOOKUP H v = NONE ==> reloc v = b) /\
  (!v id. FLOOKUP H v = SOME id ==>
       ?b c z. FLOOKUP G v = SOME (b,z) /\
         FLOOKUP sites id = SOME (b,c,z) /\ reloc v = c) ==>
  !u v b z. FLOOKUP G u = SOME (b,z) /\ FLOOKUP G v = SOME (b,z) /\
    0 < z ==> reloc u = reloc v
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  `!x id. FLOOKUP G x = SOME (b,z) /\ FLOOKUP H x = SOME id ==>
     FLOOKUP sites id = SOME (b,reloc x,z)` by
    (rpt strip_tac >>
     qpat_assum `!y id. FLOOKUP H y = SOME id ==> _`
       (qspecl_then [`x`,`id`] (drule_then strip_assume_tac)) >>
     fs[]) >>
  `!x. FLOOKUP G x = SOME (b,z) /\ FLOOKUP H x = NONE ==> floor <= b` by
    metis_tac[occurrence_env_ok_def] >>
  `!id c. FLOOKUP sites id = SOME (b,c,z) ==> b+z <= floor` by
    metis_tac[ld_dyn_floor_ok_def] >>
  `!x id. FLOOKUP G x = SOME (b,z) ==> FLOOKUP H x = SOME id ==> b+z <= floor`
    by metis_tac[] >>
  Cases_on `FLOOKUP H u` >> Cases_on `FLOOKUP H v`
  >- metis_tac[]
  >- (`floor <= b /\ b+z <= floor` by metis_tac[] >> decide_tac)
  >- (`floor <= b /\ b+z <= floor` by metis_tac[] >> decide_tac) >>
  rename1 `FLOOKUP H u = SOME uid` >>
  rename1 `FLOOKUP H v = SOME vid` >>
  `FLOOKUP sites uid = SOME (b,reloc u,z) /\
   FLOOKUP sites vid = SOME (b,reloc v,z)` by metis_tac[] >>
  Cases_on `uid = vid`
  >- (qpat_x_assum `uid = vid` SUBST_ALL_TAC >>
      qpat_x_assum `FLOOKUP sites vid = SOME (b,reloc u,z)` mp_tac >>
      asm_rewrite_tac [optionTheory.SOME_11, pairTheory.PAIR_EQ] >> simp[Once EQ_SYM_EQ]) >>
  qpat_x_assum `ld_joint_geometry _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [ld_joint_geometry_def]) >>
  qpat_x_assum `!id jd b c z d e w. _`
    (qspecl_then [`uid`, `vid`, `b`, `reloc u`, `z`, `b`, `reloc v`, `z`] mp_tac) >>
  simp[] >> decide_tac
QED

Triviality ld_decode_var_relocation:
  ld_env_agree sites fn H tn s t /\
  (!v b z. FLOOKUP G v = SOME (b,z) /\ FLOOKUP H v = NONE ==> reloc v = b) /\
  (!v id. FLOOKUP H v = SOME id ==>
       ?b c z. FLOOKUP G v = SOME (b,z) /\
         FLOOKUP sites id = SOME (b,c,z) /\ reloc v = c) ==>
  !v. MEM v (fn_ir_vars fn) /\ ~retpc_var fn v /\ op_taint tn (Var v) = {} ==>
    lookup_var v t = OPTION_MAP (reloc_var_val G reloc v) (lookup_var v s)
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  `IS_SOME (lookup_var v t) <=> IS_SOME (lookup_var v s)` by
    (simp[venomStateTheory.lookup_var_def] >> metis_tac[o1LowerDloadEnvironmentTheory.ld_env_lookup_defined]) >>
  Cases_on `lookup_var v s` >> Cases_on `lookup_var v t` >> gvs[] >>
  drule_all (REWRITE_RULE [GSYM venomStateTheory.lookup_var_def]
    o1LowerDloadEnvironmentTheory.ld_env_lookup_value) >>
  Cases_on `FLOOKUP H v`
  >- (strip_tac >>
      `x = x'` by metis_tac[o1LowerDloadRelocationKernelTheory.ld_value_agree_clean] >>
      gvs[] >>
      Cases_on `FLOOKUP G v`
      >- simp[reloc_var_val_def] >>
      rename1 `FLOOKUP G v = SOME site` >> PairCases_on `site` >>
      res_tac >> simp[reloc_var_val_def, wordsTheory.WORD_ADD_SUB]) >>
  simp[o1LowerDloadRelocationKernelTheory.ld_value_agree_pointer] >>
  strip_tac >> res_tac >> gvs[reloc_var_val_def]
QED

Triviality ld_decode_supplement_vars:
  FDOM G SUBSET set (fn_ir_vars fn) /\
  ld_env_agree sites fn H tn s t /\
  (!v. MEM v (fn_ir_vars fn) /\ ~retpc_var fn v /\ op_taint tn (Var v) = {} ==>
    lookup_var v t = OPTION_MAP (reloc_var_val G reloc v) (lookup_var v s)) ==>
  ?u.
    execution_equiv (COMPL (set (fn_ir_vars fn))) u t /\
    (!v. ~retpc_var fn v /\ op_taint tn (Var v) = {} ==>
         lookup_var v u = OPTION_MAP (reloc_var_val G reloc v) (lookup_var v s)) /\
    (!v. ~retpc_var fn v /\ IS_SOME (lookup_var v s) ==>
         IS_SOME (lookup_var v u)) /\
    u.vs_labels = t.vs_labels /\ u.vs_call_ctx = t.vs_call_ctx /\
    u.vs_returndata = t.vs_returndata /\ u.vs_code = t.vs_code /\
    u.vs_data_section = t.vs_data_section
Proof
  strip_tac >>
  qabbrev_tac `u = t with vs_vars :=
    FUNION (DRESTRICT t.vs_vars (set (fn_ir_vars fn)))
           (DRESTRICT s.vs_vars (COMPL (set (fn_ir_vars fn))))` >>
  `!v. lookup_var v u =
       if MEM v (fn_ir_vars fn) then lookup_var v t else lookup_var v s` by
    (simp[Abbr `u`, venomStateTheory.lookup_var_def, finite_mapTheory.FLOOKUP_FUNION,
          finite_mapTheory.FLOOKUP_DRESTRICT] >>
     gen_tac >> Cases_on `MEM v (fn_ir_vars fn)` >> simp[] >>
     Cases_on `FLOOKUP t.vs_vars v` >> simp[]) >>
  qexists_tac `u` >>
  `execution_frame u = execution_frame t /\
   u.vs_labels = t.vs_labels /\ u.vs_call_ctx = t.vs_call_ctx /\
   u.vs_returndata = t.vs_returndata /\ u.vs_code = t.vs_code /\
   u.vs_data_section = t.vs_data_section` by simp[Abbr `u`] >>
  conj_tac
  >- (asm_simp_tac bool_ss [stateEquivTheory.execution_equiv_def] >> simp[]) >>
  simp[] >>
  conj_tac
  >- (rpt strip_tac >> Cases_on `MEM v (fn_ir_vars fn)` >> simp[] >>
      `FLOOKUP G v = NONE` by
        (fs[pred_setTheory.SUBSET_DEF, finite_mapTheory.FLOOKUP_DEF] >> metis_tac[]) >>
      Cases_on `lookup_var v s` >> asm_rewrite_tac[reloc_var_val_def, optionTheory.option_CLAUSES]) >>
  rpt strip_tac >> Cases_on `MEM v (fn_ir_vars fn)` >> simp[] >>
  metis_tac[venomStateTheory.lookup_var_def, o1LowerDloadEnvironmentTheory.ld_env_lookup_defined]
QED

Triviality ld_joint_decode_supply:
  ld_joint_boundary vs C C' lo D stk PG G tn fn inst s t
    n a U B HP H sites X ts /\
  o1_ctx_shape C /\ lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
  ?fn' bb' u v pre w.
    lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
    lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
    lower_dload_insts_supply u bb.bb_instructions = (bb'.bb_instructions,v) /\
    lower_dload_insts_supply u (TAKE s.vs_inst_idx bb.bb_instructions) = (pre,w) /\
    t.vs_inst_idx = LENGTH pre /\ s.vs_inst_idx < LENGTH bb.bb_instructions /\
    (!i x. i < LENGTH bb.bb_instructions /\
           MEM (Var x) (EL i bb.bb_instructions).inst_operands ==>
           MEM x (fn_ir_vars fn) /\ MEM x u.irs_used_vars)
Proof
  strip_tac >>
  `wf_function fn` by
    (drule ld_joint_source >> strip_tac >> drule occ_frame_reachable_annotation >>
     strip_tac >> fs[o1_ctx_shape_def, EVERY_MEM] >> metis_tac[o1_fn_shape_def]) >>
  fs[ld_joint_boundary_def, ld_joint_frame_def, ld_joint_control_def] >>
  `MEM (EL k fn.fn_blocks) fn.fn_blocks` by metis_tac[MEM_EL] >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME (EL k fn.fn_blocks)` by
    (irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
  gvs[] >>
  `MEM (EL k fn'.fn_blocks) fn'.fn_blocks` by simp[EL_MEM] >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) fn'.fn_blocks)` by
    (drule o1ContractLowerDloadTheory.lower_dload_function_supply_labels >>
     fs[wf_function_def, fn_labels_def]) >>
  `(EL k fn'.fn_blocks).bb_label = t.vs_current_bb /\
   lower_dload_insts_supply u1 (EL k fn.fn_blocks).bb_instructions =
      ((EL k fn'.fn_blocks).bb_instructions,u2)` by
    (gvs[lowerDloadDefsTheory.lower_dload_block_supply_def, AllCaseEqs()] >>
     qpat_x_assum `_ with bb_instructions := _ = EL k fn'.fn_blocks`
       (SUBST1_TAC o SYM) >> simp[]) >>
  `lookup_block t.vs_current_bb fn'.fn_blocks = SOME (EL k fn'.fn_blocks)` by
    (irule MEM_lookup_block >> simp[]) >>
  qexistsl_tac [`EL k fn'.fn_blocks`, `u1`, `u2`, `expanded`, `u3`] >>
  asm_rewrite_tac[] >> rpt strip_tac >>
  `MEM (EL i (EL k fn.fn_blocks).bb_instructions) (fn_insts fn)` by
    (simp[fn_insts_def, o1PassContractTheory.fn_insts_blocks_MEM] >>
     qexists_tac `EL k fn.fn_blocks` >> simp[EL_MEM]) >>
  `MEM x (fn_ir_vars fn)` by
    (irule lowerDloadPtrStaticTheory.fn_ir_vars_operand >> metis_tac[]) >>
  drule lowerDloadConfiguredOriginsTheory.lower_dload_blocks_supply_used_vars_mono >>
  disch_then irule >>
  fs[venomFnScheduleRunnerTheory.ir_supply_covers_fn_def, venomFnScheduleRunnerTheory.list_subset_def, EVERY_MEM] >>
  metis_tac[]
QED

Triviality ld_joint_decode_relocation:
  ld_joint_boundary vs C C' lo D stk PG G tn fn inst s t
    n a U B HP H sites X ts /\
  o1_ctx_shape C /\ ptr_discipline_upto lo ncut C vs /\
  mem_inv dload_headroom_ok C vs /\ callee_first names C.ctx_functions /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  decode_stop G tn fn s ==>
  ?u. decode_abort_prefix_at bb (u with vs_inst_idx := s.vs_inst_idx) /\
      execution_equiv (COMPL (set (fn_ir_vars fn))) u t
Proof
  strip_tac >>
  `t.vs_alloca_next < 2 ** 254` by metis_tac[ld_joint_decode_alloca_bound] >>
  drule o1LowerDloadJointFrontierTheory.ld_joint_boundary_site_frontiers >>
  strip_tac >>
  drule ld_joint_environment >> strip_tac >>
  `FDOM G SUBSET set (fn_ir_vars fn)` by
    (drule ld_joint_source >>
     disch_then (strip_assume_tac o MATCH_MP occ_frame_reachable_projection) >>
     drule o1LowerDloadPtrDisciplineTheory.ptr_discipline_upto_fn_ptr_ok >>
     strip_tac >>
     drule o1LowerDloadGhostTheory.frame_reachable_prov_support >>
     disch_then (qspec_then `P` mp_tac) >> simp[] >>
     metis_tac[lowerDloadProvenanceSupportTheory.ld_fn_pv_ir_vars, pred_setTheory.SUBSET_TRANS]) >>
  qpat_assum `ld_joint_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [ld_joint_boundary_def, occurrence_annotation_ok_def,
                                     ld_joint_frame_def, ld_joint_local_fields_def]) >>
  drule_all ld_decode_reloc_base >> strip_tac >>
  `!u v b z. FLOOKUP G u = SOME (b,z) /\ FLOOKUP G v = SOME (b,z) /\
     0 < z ==> reloc u = reloc v` by
    (mp_tac (Q.ISPECL [`G:string |-> num # num`, `B:(num # num) |-> num # num`,
        `H:string |-> num # num`, `X:(num # num) |-> num # num`,
        `sites:(num # num) |-> num # num # num`, `dyn_floor C vs`, `lo:num`,
        `a::MAP (\u. u.of_owner) U`, `reloc:string -> num`]
      (Q.GENL [`G`,`B`,`H`,`X`,`sites`,`floor`,`lo`,`owners`,`reloc`]
        ld_decode_reloc_consistent)) >>
     asm_rewrite_tac[]) >>
  `!v. MEM v (fn_ir_vars fn) /\ ~retpc_var fn v /\ op_taint tn (Var v) = {} ==>
    lookup_var v t = OPTION_MAP (reloc_var_val G reloc v) (lookup_var v s)` by
    (mp_tac (Q.INST [`H` |-> `H`, `sites` |-> `sites`]
       ld_decode_var_relocation) >> asm_rewrite_tac[]) >>
  mp_tac (Q.INST [`G` |-> `G`, `fn` |-> `fn`, `sites` |-> `sites`, `H` |-> `H`,
    `tn` |-> `tn`, `s` |-> `s`, `t` |-> `t`, `reloc` |-> `reloc`] ld_decode_supplement_vars) >>
  asm_rewrite_tac[] >> disch_then (qx_choose_then `probe` strip_assume_tac) >>
  qexists_tac `probe` >> asm_rewrite_tac[] >>
  qpat_x_assum `decode_stop G tn fn s` mp_tac >>
  simp_tac bool_ss [decode_stop_def, decode_prefix_reloc_ok_def] >>
  strip_tac >> gvs[] >>
  qpat_x_assum `!reloc t. _` (qspecl_then [`reloc`, `probe with vs_inst_idx := s.vs_inst_idx`] mp_tac) >>
  impl_tac
  >- (`!v. lookup_var v (probe with vs_inst_idx := s.vs_inst_idx) =
              lookup_var v probe` by simp[venomStateTheory.lookup_var_def] >>
      `!v b z. FLOOKUP G v = SOME (b,z) ==>
         (reloc v = b \/ reloc v+z < dimword (:256)) /\
         (b+z < 2 ** 254 ==> reloc v+z < 2 ** 254)` by
        (rpt gen_tac >> strip_tac >> Cases_on `FLOOKUP H v`
         >- (res_tac >> simp[]) >>
         rename1 `FLOOKUP H v = SOME id` >>
         qpat_assum `!x id. FLOOKUP H x = SOME id ==> _`
           (qspecl_then [`v`,`id`] (drule_then strip_assume_tac)) >>
         qpat_assum `!jd d e w. FLOOKUP sites jd = SOME (d,e,w) ==> _`
           (qspecl_then [`id`,`b`,`reloc v`,`z`] mp_tac) >>
         fs[] >>
         fs[wordsTheory.dimword_def] >> decide_tac) >>
      fs[]) >>
  simp[decodeAbortDefsTheory.decode_abort_prefix_at_def] >>
  Cases_on `s.vs_inst_idx < LENGTH bb.bb_instructions /\
    MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3]` >>
  simp[]
QED

Triviality ld_decode_relocated_tail:
  execution_equiv (COMPL (set (fn_ir_vars fn))) s t /\
  (!i x. i < LENGTH ins /\ MEM (Var x) (EL i ins).inst_operands ==>
         MEM x (fn_ir_vars fn)) /\
  pure_decode_run (TAKE n (DROP k ins)) s ==>
  pure_decode_run (TAKE n (DROP k ins)) t
Proof
  strip_tac >> irule readWindowTransportTheory.pure_decode_run_execution_equiv >>
  qexistsl_tac [`COMPL (set (fn_ir_vars fn))`, `s`] >>
  simp[EVERY_MEM] >> rpt strip_tac >>
  `MEM inst ins` by metis_tac[rich_listTheory.MEM_TAKE, rich_listTheory.MEM_DROP_IMP] >>
  metis_tac[MEM_EL]
QED

Theorem ld_joint_decode_abort_prefix:
  ld_joint_boundary vs C C' lo D stk PG G tn fn inst s t
    n a U B HP H sites X ts /\
  o1_ctx_shape C /\ ptr_discipline_upto lo ncut C vs /\
  mem_inv dload_headroom_ok C vs /\ callee_first names C.ctx_functions /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\
  decode_stop G tn fn s ==>
  ?fn' bb'. lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
    lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
    decode_abort_prefix_at bb s /\ decode_abort_prefix_at bb' t
Proof
  strip_tac >>
  drule_all ld_joint_decode_supply >>
  disch_then (qx_choosel_then [`fn'`, `bb'`, `u`, `v`, `pre`, `w`] strip_assume_tac) >>
  drule_all ld_joint_decode_relocation >>
  disch_then (qx_choose_then `probe` strip_assume_tac) >>
  `decode_abort_prefix_at bb s` by
    (fs[decode_stop_def, decodeAbortDefsTheory.in_decode_abort_prefix_def] >> gvs[]) >>
  `~MEM inst.inst_opcode [DLOAD; DLOADBYTES]` by
    (drule_all decodeStopReachTheory.decode_abort_window >>
     gvs[decodeAbortDefsTheory.pure_decode_opcode_def,
         decodeAbortDefsTheory.operand_only_opcode_def] >> strip_tac >> gvs[]) >>
  `active_inst fn inst s` by
    (fs[active_inst_def, get_instruction_def] >>
     metis_tac[simplifyCfgDefsTheory.lookup_block_member_label]) >>
  drule_all o1LowerDloadUnchangedFetchTheory.ld_joint_unchanged_fetch >> strip_tac >> gvs[] >>
  `execution_equiv (COMPL (set (fn_ir_vars fn))) (probe with vs_inst_idx := s.vs_inst_idx) t` by
    fs[stateEquivTheory.execution_equiv_def, venomStateTheory.lookup_var_def] >>
  qpat_x_assum `decode_abort_prefix_at bb (probe with vs_inst_idx := _)` mp_tac >>
  simp_tac bool_ss [decodeAbortDefsTheory.decode_abort_prefix_at_def,
                    venomStateTheory.venom_state_accfupds, combinTheory.K_THM] >>
  `t.vs_inst_idx < LENGTH bb'.bb_instructions /\
   EL s.vs_inst_idx bb.bb_instructions = inst /\
   EL t.vs_inst_idx bb'.bb_instructions = inst` by fs[get_instruction_def] >>
  asm_rewrite_tac[] >>
  Cases_on `MEM inst.inst_opcode [MLOAD; ILOAD; SHA3]` >> asm_rewrite_tac[] >> strip_tac
  >- (qabbrev_tac `pos = \i. LENGTH (FST (lower_dload_insts_supply u (TAKE i bb.bb_instructions)))` >>
      `pos s.vs_inst_idx = t.vs_inst_idx` by simp[Abbr `pos`] >>
      mp_tac (Q.INST [`ins` |-> `bb.bb_instructions`, `xs` |-> `bb'.bb_instructions`,
            `w` |-> `v`, `k` |-> `s.vs_inst_idx`, `m` |-> `m`]
            lowerDloadSafetyLocationsTheory.ld_read_window_anchored_supply) >>
      impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >>
      disch_then (qspec_then `pos` mp_tac) >>
      impl_tac >- simp[Abbr `pos`] >>
      asm_rewrite_tac[] >> strip_tac >>
      `?post. step_inst_base inst t = OK post /\
        execution_equiv (COMPL (set (fn_ir_vars fn))) s' post` by
        (mp_tac (Q.INST [`inst` |-> `inst`, `s` |-> `probe with vs_inst_idx := s.vs_inst_idx`,
            `t` |-> `t`, `s'` |-> `s'`, `mask` |-> `COMPL (set (fn_ir_vars fn))`]
            readWindowTransportTheory.read_window_step_execution_equiv) >>
         impl_tac >- (simp[] >> fs[] >> metis_tac[]) >> simp[]) >>
      qexistsl_tac [`pos m`, `post`, `out`] >>
      `pos m - t.vs_inst_idx = m - s.vs_inst_idx` by decide_tac >>
      simp[] >>
      qpat_assum `TAKE _ (DROP _ bb'.bb_instructions) = _` (fn th => once_rewrite_tac [th]) >>
      gen_tac >> irule ld_decode_relocated_tail >>
      qexistsl_tac [`fn`, `update_var out v' s' with vs_inst_idx := SUC s.vs_inst_idx`] >>
      simp[] >>
      `execution_equiv (COMPL (set (fn_ir_vars fn))) (update_var out v' s') (update_var out v' post)` by
        metis_tac[stateEquivProofsTheory.update_var_execution_preserves] >>
      fs[stateEquivTheory.execution_equiv_def, venomStateTheory.lookup_var_def] >>
      rpt strip_tac >>
      qpat_assum `!i x. i < LENGTH bb.bb_instructions /\ _ ==> _`
        (qspecl_then [`i`,`x`] mp_tac) >> simp[]) >>
  `pure_decode_run (DROP s.vs_inst_idx bb.bb_instructions) t` by
    (irule readWindowTransportTheory.pure_decode_run_execution_equiv >>
     qexistsl_tac [`COMPL (set (fn_ir_vars fn))`, `probe with vs_inst_idx := s.vs_inst_idx`] >>
     simp[EVERY_MEM] >> rpt strip_tac >>
     `MEM inst' bb.bb_instructions` by metis_tac[rich_listTheory.MEM_DROP_IMP] >>
     metis_tac[MEM_EL]) >>
  irule lowerDloadSafetyLocationsTheory.ld_pure_decode_suffix_supply >>
  goal_assum (drule_at Any) >> metis_tac[]
QED

Triviality ld_pure_decode_events_nil:
  !suffix s. pure_decode_run suffix s /\
    (!i. i < LENGTH suffix ==>
      get_instruction bb (s.vs_inst_idx + i) = SOME (EL i suffix)) ==>
    gas_events_block fuel C owner bb s = []
Proof
  Induct >- simp[decodeAbortDefsTheory.pure_decode_run_def] >>
  rpt gen_tac >> strip_tac >>
  `get_instruction bb s.vs_inst_idx = SOME h` by
    (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  qpat_x_assum `pure_decode_run (h::suffix) s`
    (DISJ_CASES_TAC o ONCE_REWRITE_RULE [decodeAbortDefsTheory.pure_decode_run_def])
  >- (gvs[decodeAbortDefsTheory.decode_fault_at_def] >>
      simp[Once gas_events_block_def, gas_events_step_def, step_inst_non_invoke,
           step_inst_base_opcode_eqs]) >>
  pop_assum strip_assume_tac >>
  `h.inst_opcode <> INVOKE /\ h.inst_opcode <> GAS /\ ~is_terminator h.inst_opcode` by
    gvs[decodeAbortDefsTheory.pure_decode_opcode_def,
        decodeAbortDefsTheory.operand_only_opcode_def, is_terminator_def] >>
  simp[Once gas_events_block_def, gas_events_step_def, step_inst_non_invoke] >>
  first_x_assum irule >> simp[] >> gen_tac >> strip_tac >>
  first_x_assum (qspec_then `SUC i` mp_tac) >> simp[arithmeticTheory.ADD_CLAUSES]
QED

Triviality ld_pure_decode_suffix_events_nil:
  pure_decode_run (DROP s.vs_inst_idx bb.bb_instructions) s ==>
  gas_events_block fuel C owner bb s = []
Proof
  strip_tac >> irule ld_pure_decode_events_nil >>
  qexists_tac `DROP s.vs_inst_idx bb.bb_instructions` >>
  simp[get_instruction_def, LENGTH_DROP, EL_DROP] >> rpt strip_tac >> decide_tac
QED

Triviality ld_decode_abort_fields:
  post = revert_state (set_returndata []
    (s with <|vs_vars := post.vs_vars; vs_inst_idx := post.vs_inst_idx|>)) ==>
  post.vs_returndata = [] /\ post.vs_requests = s.vs_requests
Proof
  disch_then (fn th => once_rewrite_tac [th]) >>
  simp[venomStateTheory.revert_state_def, venomStateTheory.set_returndata_def]
QED

Theorem ld_decode_abort_observations:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\ decode_abort_prefix_at bb s ==>
  ?post. exec_block fuel C bb s = Abort Revert_abort post /\
    post.vs_returndata = [] /\ post.vs_requests = s.vs_requests /\
    gas_events_block fuel C owner bb s = []
Proof
  strip_tac >>
  Cases_on `s.vs_inst_idx < LENGTH bb.bb_instructions /\
    MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3]`
  >- (qabbrev_tac `inst = EL s.vs_inst_idx bb.bb_instructions` >>
      `decode_read_at fn inst s` by
        simp[decodeAbortDefsTheory.decode_read_at_def, get_instruction_def, Abbr `inst`] >>
      `get_instruction bb s.vs_inst_idx = SOME inst` by
        simp[get_instruction_def, Abbr `inst`] >>
      drule_all decodeAbortBlockTheory.decode_read_exec_block >>
      disch_then (qspecl_then [`fuel`,`C`] strip_assume_tac) >>
      drule_all decodeAbortBlockTheory.decode_read_suffix >>
      disch_then (qspecl_then [`fuel`,`C`] strip_assume_tac) >>
      drule ld_decode_abort_fields >> strip_tac >>
      qexists_tac `post` >>
      qpat_x_assum `post = revert_state _` kall_tac >> asm_rewrite_tac[] >>
      `~is_terminator inst.inst_opcode /\ inst.inst_opcode <> INVOKE /\ inst.inst_opcode <> GAS`
        by (gvs[Abbr `inst`, is_terminator_def]) >>
      simp[Once gas_events_block_def, gas_events_step_def] >>
      irule ld_pure_decode_suffix_events_nil >> simp[]) >>
  `pure_decode_run (DROP s.vs_inst_idx bb.bb_instructions) s` by
    gvs[decodeAbortDefsTheory.decode_abort_prefix_at_def] >>
  mp_tac (Q.SPECL [`DROP s.vs_inst_idx bb.bb_instructions`,`s`]
    (Q.INST [`ctx` |-> `C`, `fuel` |-> `fuel`, `bb` |-> `bb`]
      decodeAbortBlockTheory.decode_abort_suffix_exec_block)) >> simp[] >>
  disch_then strip_assume_tac >> drule ld_decode_abort_fields >> strip_tac >>
  qpat_x_assum `post = revert_state _` kall_tac >>
  qexists_tac `post` >> simp[ld_pure_decode_suffix_events_nil]
QED

Theorem ld_silent_events_nil[local]:
  !d s. jt = d + s.vs_inst_idx /\
    (!k inst. s.vs_inst_idx <= k /\ k <= jt /\
              get_instruction bb k = SOME inst ==>
              inst.inst_opcode <> GAS /\ inst.inst_opcode <> INVOKE) /\
    (!inst. get_instruction bb jt = SOME inst ==>
            is_terminator inst.inst_opcode) ==>
    gas_events_block fuel C owner bb s = []
Proof
  Induct
  >- (rpt strip_tac >> gvs[] >>
      CONV_TAC (LHS_CONV (REWR_CONV gas_events_block_def)) >>
      Cases_on `get_instruction bb s.vs_inst_idx` >> simp[] >>
      rename1 `get_instruction bb s.vs_inst_idx = SOME x` >>
      `x.inst_opcode <> GAS /\ x.inst_opcode <> INVOKE /\
       is_terminator x.inst_opcode` by
        (first_x_assum (qspecl_then [`s.vs_inst_idx`, `x`] mp_tac) >> simp[]) >>
      simp[gas_events_step_def] >>
      Cases_on `step_inst fuel C x s` >> simp[]) >>
  rpt strip_tac >>
  CONV_TAC (LHS_CONV (REWR_CONV gas_events_block_def)) >>
  Cases_on `get_instruction bb s.vs_inst_idx` >> simp[] >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME x` >>
  `x.inst_opcode <> GAS /\ x.inst_opcode <> INVOKE` by
    (first_x_assum (qspecl_then [`s.vs_inst_idx`, `x`] mp_tac) >> simp[]) >>
  simp[gas_events_step_def] >>
  Cases_on `step_inst fuel C x s` >> simp[] >>
  Cases_on `is_terminator x.inst_opcode` >> simp[] >>
  first_x_assum irule >> simp[] >> rpt strip_tac >>
  first_x_assum (qspecl_then [`k`, `inst`] mp_tac) >> simp[]
QED

Theorem ld_silent_to_terminator[local]:
  s.vs_inst_idx <= jt /\
  (!k inst. s.vs_inst_idx <= k /\ k <= jt /\
            get_instruction bb k = SOME inst ==>
            inst.inst_opcode <> GAS /\ inst.inst_opcode <> INVOKE) /\
  (!inst. get_instruction bb jt = SOME inst ==>
          is_terminator inst.inst_opcode) ==>
  gas_events_block fuel C owner bb s = []
Proof
  strip_tac >>
  qspecl_then [`jt - s.vs_inst_idx`, `s`] mp_tac ld_silent_events_nil >>
  simp[] >> impl_tac >- first_assum ACCEPT_TAC >> simp[]
QED

(* A revert forwarding runs RETURNDATACOPY, ASSIGNs and REVERT: no GAS and
   no INVOKE, so it reads no gas events. *)
Theorem ld_revert_forward_events_nil[local]:
  in_revert_forward fn s /\ lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
  gas_events_block fuel C owner bb s = []
Proof
  simp[in_revert_forward_def, revert_forward_at_def] >> rpt strip_tac >>
  gvs[revert_forward_pair_def] >> irule ld_silent_to_terminator
  >- (qexists_tac `j` >> simp[is_terminator_def] >> rpt strip_tac >>
      Cases_on `k = s.vs_inst_idx` >> gvs[] >>
      Cases_on `k = j` >> gvs[] >>
      `inst.inst_opcode = ASSIGN` by
        (first_x_assum irule >> qexists_tac `k` >> simp[]) >>
      gvs[]) >>
  qexists_tac `s.vs_inst_idx` >> simp[is_terminator_def] >> rpt strip_tac >>
  `k = s.vs_inst_idx` by decide_tac >> gvs[]
QED

val ld_c2_stop_tac =
  strip_tac >>
  `LENGTH (gas_events_block fuel C fn.fn_name bb s) =
   LENGTH (gas_events_step fuel C fn.fn_name i s)` by
    (AP_TERM_TAC >> irule ld_block_events_step_stop >> simp[]) >>
  `F` suffices_by simp[] >> decide_tac;

Theorem ld_runner_exec_clause_events_fuel:
  ^ldExecClause
Proof
  qabbrev_tac `RR = ^ldPacket` >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  gvs[] >>
  `active_inst fn i s` by
    (drule ld_joint_source >>
     disch_then (strip_assume_tac o MATCH_MP occ_frame_reachable_projection) >>
     fs[Once frame_reachable_cases] >> metis_tac[]) >>
  `gas_cut ncut vs s` by metis_tac[ld_budget_cut] >>
  `ptr_discipline_upto lo ncut C vs /\ taint_within_upto D ncut C vs /\
   fmp_free_ctx C` by fs[o1_safe_upto_def, o1_ptr_safe_upto_def] >>
  `LENGTH (gas_events_step fuel C fn.fn_name i s) <=
   LENGTH (gas_events_block fuel C fn.fn_name bb s)` by
    (irule ld_block_events_step_length >> simp[]) >>
  Cases_on `j <= LENGTH (gas_events_step fuel C fn.fn_name i s)`
  >- suspend "step_prefix" >>
  `LENGTH (gas_events_step fuel C fn.fn_name i s) < j` by decide_tac >>
  Cases_on `decode_stop G tn fn s` >- suspend "decode_abort" >>
  Cases_on `i.inst_opcode = RETURNDATACOPY /\ in_revert_forward fn s`
  >- (`gas_events_block fuel C fn.fn_name bb s = []` by
        metis_tac[ld_revert_forward_events_nil] >>
      reverse conj_tac >- (strip_tac >> gvs[]) >>
      strip_tac >> fs[] >>
      `exec_block fuel C bb s = exec_block fuel C bb s` by simp[] >>
      drule_all ld_runner_forward_endpoint >>
      strip_tac >> gvs[Abbr `RR`]) >>
  Cases_on `step_inst fuel C i s`
  >- suspend "ok"
  >- suspend "halt"
  >- suspend "abort"
  >- suspend "ret"
  >> conj_tac
  >- (strip_tac >> qpat_x_assum `terminates _` mp_tac >>
      simp[Once exec_block_def, terminates_def])
  >> ld_c2_stop_tac
QED

Resume ld_runner_exec_clause_events_fuel[decode_abort]:
  `mem_inv dload_headroom_ok C vs` by fs[o1_safe_upto_def] >>
  drule_all ld_joint_decode_abort_prefix >> strip_tac >>
  mp_tac (Q.INST [`owner` |-> `fn.fn_name`] (Q.INST [`C` |-> `C`]
    ld_decode_abort_observations)) >> simp[] >>
  disch_then (qx_choose_then `source_post` strip_assume_tac) >>
  mp_tac (Q.INST [`fn` |-> `fn'`, `bb` |-> `bb'`, `C` |-> `C'`,
                  `s` |-> `t`, `owner` |-> `fn'.fn_name`]
    ld_decode_abort_observations) >> simp[] >>
  disch_then (qx_choose_then `target_post` strip_assume_tac) >>
  gvs[Abbr `RR`, dead_result_rel_def]
QED

Resume ld_runner_exec_clause_events_fuel[step_prefix]:
  conj_tac >- (strip_tac >> `F` suffices_by simp[] >> decide_tac) >>
  strip_tac >>
  `~(i.inst_opcode <> GAS /\ i.inst_opcode <> INVOKE)` by
    (strip_tac >> fs[gas_events_step_def]) >>
  `~MEM i.inst_opcode [DLOAD; DLOADBYTES]` by
    (Cases_on `i.inst_opcode = GAS` >> Cases_on `i.inst_opcode = INVOKE` >>
     gvs[]) >>
  drule_all ld_joint_unchanged_fetch >> strip_tac >>
  `fn'.fn_name = fn.fn_name` by metis_tac[lookup_function_selected_name] >>
  `TAKE j (gas_events_step fuel C' fn.fn_name i t) =
       TAKE j (gas_events_step fuel C fn.fn_name i s)` by
    (Cases_on `i.inst_opcode = GAS`
     >- simp[gas_events_step_def] >>
     `i.inst_opcode = INVOKE` by
       (Cases_on `i.inst_opcode = INVOKE` >> gvs[]) >>
     first_x_assum (drule_all_then (mp_tac o CONJUNCT2)) >>
     impl_tac >- decide_tac >> simp[]) >>
  qexistsl_tac [`fn'`, `bb'`] >> simp[] >>
  qspecl_then [`fuel`,`C'`,`fn.fn_name`,`bb'`,`t`,`i`] mp_tac
    gas_events_block_at >>
  qspecl_then [`fuel`,`C`,`fn.fn_name`,`bb`,`s`,`i`] mp_tac
    gas_events_block_at >>
  simp[] >> rpt (disch_then SUBST1_TAC) >>
  irule ld_take_append_eq >> simp[]
QED

Resume ld_runner_exec_clause_events_fuel[ok]:
  `~v.vs_halted` by metis_tac[ld_step_ok_halted] >>
  Cases_on `is_terminator i.inst_opcode`
  >- (reverse conj_tac >- ld_c2_stop_tac >> strip_tac >>
      drule_all ld_runner_branch_endpoint >> strip_tac >>
      `exec_block fuel C bb s = OK v` by simp[Once exec_block_def] >>
      `gas_events_block fuel C fn.fn_name bb s = []` by
        (`i.inst_opcode <> GAS /\ i.inst_opcode <> INVOKE` by
           (conj_tac >> strip_tac >> gvs[is_terminator_def]) >>
         simp[Once gas_events_block_def, gas_events_step_def]) >>
      fs[Abbr `RR`] >> metis_tac[]) >>
  `v.vs_current_bb = s.vs_current_bb /\
   v.vs_call_ctx.cc_address = s.vs_call_ctx.cc_address` by
    (conj_tac >- metis_tac[step_preserves_control_flow] >>
     metis_tac[ld_step_ok_call_ctx]) >>
  `exec_block fuel C bb s =
   exec_block fuel C bb (v with vs_inst_idx := SUC s.vs_inst_idx)` by
    simp[Once exec_block_def] >>
  `gas_events_block fuel C fn.fn_name bb s =
   gas_events_step fuel C fn.fn_name i s ++
   gas_events_block fuel C fn.fn_name bb (v with vs_inst_idx := SUC s.vs_inst_idx)` by
    (irule gas_events_block_nonterminator >> simp[]) >>
  `j - LENGTH (gas_events_step fuel C fn.fn_name i s) +
     LENGTH vs.vs_gas_readings <= ncut + LENGTH v.vs_gas_readings /\
   0 < j - LENGTH (gas_events_step fuel C fn.fn_name i s)` by
    (irule ld_step_budget >> simp[]) >>
  Cases_on `i.inst_opcode = INVOKE` >- suspend "call_ok" >>
  `~in_revert_forward fn s` by
    (spose_not_then assume_tac >>
     fs[in_revert_forward_def, revert_forward_at_def, revert_forward_pair_def] >>
     gvs[] >> fs[is_terminator_def]) >>
  drule_all (SIMP_RULE bool_ss [PULL_EXISTS] ld_joint_noncall_continue_static) >>
  strip_tac >>
  `wf_function fn` by
    (drule ld_joint_source >> strip_tac >> drule occ_frame_reachable_annotation >>
     strip_tac >> fs[o1_ctx_shape_def, EVERY_MEM] >>
     metis_tac[o1_fn_shape_def]) >>
  `get_instruction bb (SUC s.vs_inst_idx) = SOME inst2` by
    (qpat_x_assum `active_inst fn inst2 _` mp_tac >>
     simp[active_inst_def] >> strip_tac >>
     `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb''` by
       (irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
     gvs[get_instruction_def]) >>
  `frame_reachable_while (\G tn fn i s. ~decode_stop G tn fn s)
    vs C stk PG (step_prov PG G i v) (step_taint i s v tn) fn inst2
      (v with vs_inst_idx := SUC s.vs_inst_idx)` by
    (irule ptrDisciplineTheory.frame_reachable_while_next >> metis_tac[]) >>
  qpat_x_assum `!s''. _` (qspec_then `v` mp_tac) >> simp[] >>
  disch_then (drule_all_then strip_assume_tac) >>
  `tnext.vs_current_bb = t.vs_current_bb` by
    (imp_res_tac ld_joint_current_bb >> fs[]) >>
  conj_tac
  >- (strip_tac >>
      qpat_x_assum `terminates _ /\ _ < _ ==> _` mp_tac >>
      impl_tac >- (fs[] >> decide_tac) >> strip_tac >>
      gvs[] >> simp[]) >>
  strip_tac >>
  qpat_x_assum `_ <= _ ==> _` mp_tac >>
  impl_tac >- (fs[] >> decide_tac) >> strip_tac >>
  gvs[] >> simp[] >>
  irule ld_take_append_right >> simp[]
QED

Resume ld_runner_exec_clause_events_fuel[halt]:
  rename1 `step_inst fuel C i s = Halt se` >>
  `exec_block fuel C bb s = Halt se` by simp[Once exec_block_def] >>
  reverse conj_tac >- ld_c2_stop_tac >>
  strip_tac >>
  Cases_on `i.inst_opcode = INVOKE`
  >- (gvs[] >>
      `0 < j /\ LENGTH (gas_events_step fuel C fn.fn_name i s) < j` by decide_tac >>
      first_x_assum (drule_all_then (mp_tac o CONJUNCT1)) >>
      impl_tac >- (simp[terminates_def] >> decide_tac) >> strip_tac >>
      `~MEM i.inst_opcode [DLOAD; DLOADBYTES]` by simp[] >>
      drule_all ld_joint_unchanged_fetch >> strip_tac >>
      `exec_block fuel C' bb' t = Halt te` by simp[Once exec_block_def] >>
      `fn'.fn_name = fn.fn_name` by metis_tac[lookup_function_selected_name] >>
      gvs[Abbr `RR`] >>
      once_rewrite_tac[gas_events_block_def] >> simp[]) >>
  drule_all (SIMP_RULE bool_ss [PULL_EXISTS] ld_runner_halt_endpoint) >>
  strip_tac >> gvs[Abbr `RR`] >>
  `i.inst_opcode <> GAS` by
    (drule step_inst_halt_opcodes >> rpt strip_tac >> gvs[]) >>
  simp[Once gas_events_block_def, gas_events_step_def]
QED

Resume ld_runner_exec_clause_events_fuel[abort]:
  rename1 `step_inst fuel C i s = Abort reason se` >>
  `exec_block fuel C bb s = Abort reason se` by simp[Once exec_block_def] >>
  reverse conj_tac >- ld_c2_stop_tac >>
  strip_tac >>
  Cases_on `i.inst_opcode = INVOKE`
  >- (gvs[] >>
      `0 < j /\ LENGTH (gas_events_step fuel C fn.fn_name i s) < j` by decide_tac >>
      first_x_assum (drule_all_then (mp_tac o CONJUNCT1)) >>
      impl_tac >- (simp[terminates_def] >> decide_tac) >> strip_tac >>
      `~MEM i.inst_opcode [DLOAD; DLOADBYTES]` by simp[] >>
      drule_all ld_joint_unchanged_fetch >> strip_tac >>
      `exec_block fuel C' bb' t = Abort reason te` by simp[Once exec_block_def] >>
      `fn'.fn_name = fn.fn_name` by metis_tac[lookup_function_selected_name] >>
      gvs[Abbr `RR`] >>
      once_rewrite_tac[gas_events_block_def] >> simp[]) >>
  drule_all ld_runner_abort_endpoint >>
  strip_tac >> gvs[Abbr `RR`] >>
  `i.inst_opcode <> GAS` by
    (drule step_inst_abort_opcodes >> rpt strip_tac >> gvs[]) >>
  simp[Once gas_events_block_def, gas_events_step_def]
QED

Resume ld_runner_exec_clause_events_fuel[ret]:
  rename1 `step_inst fuel C i s = IntRet ir se` >>
  `exec_block fuel C bb s = IntRet ir se` by simp[Once exec_block_def] >>
  reverse conj_tac >- ld_c2_stop_tac >>
  strip_tac >>
  Cases_on `i.inst_opcode = INVOKE`
  >- (gvs[] >>
      `0 < j /\ LENGTH (gas_events_step fuel C fn.fn_name i s) < j` by decide_tac >>
      first_x_assum (drule_all_then (mp_tac o CONJUNCT1)) >>
      simp[terminates_def]) >>
  `MEM fn C.ctx_functions` by
    (drule ld_joint_source >> strip_tac >>
     drule occ_frame_reachable_annotation >> simp[]) >>
  `MEM i (fn_insts fn)` by
    (fs[active_inst_def, fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[MEM_EL]) >>
  `i.inst_opcode = RET` by (drule_all ld_fmp_free_intret_ret >> simp[]) >>
  drule_all ld_runner_ret_endpoint >> strip_tac >>
  `gas_events_block fuel C fn.fn_name bb s = []` by
    simp[Once gas_events_block_def, gas_events_step_def] >>
  fs[Abbr `RR`] >> metis_tac[]
QED

Resume ld_runner_exec_clause_events_fuel[call_ok]:
  gvs[] >>
  `0 < j /\ LENGTH (gas_events_step fuel C fn.fn_name i s) < j` by decide_tac >>
  first_x_assum (drule_all_then (mp_tac o CONJUNCT1)) >>
  impl_tac >- (simp[terminates_def] >> decide_tac) >> strip_tac >>
  `~MEM i.inst_opcode [DLOAD; DLOADBYTES]` by simp[] >>
  drule_all ld_joint_unchanged_fetch >> strip_tac >>
  `wf_function fn` by
    (drule ld_joint_source >> strip_tac >> drule occ_frame_reachable_annotation >>
     strip_tac >> fs[o1_ctx_shape_def, EVERY_MEM] >>
     metis_tac[o1_fn_shape_def]) >>
  `frame_reachable_while (\G tn fn i s. ~decode_stop G tn fn s)
    vs C stk PG Gr tnr fn next (v with vs_inst_idx := SUC s.vs_inst_idx)` by
    (qpat_assum `ld_joint_boundary vs C C' lo D stk PG Gr tnr fn next _ _ _ _ _ _ _ _ _ _ _`
       (mp_tac o MATCH_MP ld_joint_source) >>
     disch_then (strip_assume_tac o MATCH_MP occ_frame_reachable_projection) >>
     drule_all o1LowerDloadRunnerBoundaryTheory.ld_runner_invoke_before_decode >> simp[]) >>
  `get_instruction bb (SUC s.vs_inst_idx) = SOME next` by
    (qpat_x_assum `active_inst fn next _` mp_tac >>
     simp[active_inst_def] >> strip_tac >>
     `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb''` by
       (irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
     gvs[get_instruction_def]) >>
  `j - LENGTH (gas_events_step fuel C fn.fn_name i s) +
     LENGTH vs.vs_gas_readings <= ncut + LENGTH v.vs_gas_readings /\
   0 < j - LENGTH (gas_events_step fuel C fn.fn_name i s)` by
    (irule ld_step_budget >> simp[]) >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  `t1.vs_current_bb = t.vs_current_bb` by
    (imp_res_tac ld_joint_current_bb >> fs[]) >>
  `fn'.fn_name = fn.fn_name` by metis_tac[lookup_function_selected_name] >>
  `exec_block fuel C' bb' t =
     exec_block fuel C' bb' (t1 with vs_inst_idx := SUC t.vs_inst_idx) /\
   gas_events_block fuel C' fn.fn_name bb' t =
     gas_events_step fuel C fn.fn_name i s ++
     gas_events_block fuel C' fn.fn_name bb'
       (t1 with vs_inst_idx := SUC t.vs_inst_idx)` by
    (conj_tac >- simp[Once exec_block_def] >>
     `gas_events_step fuel C fn.fn_name i s =
      gas_events_step fuel C' fn.fn_name i t` by simp[] >>
     pop_assum SUBST1_TAC >>
     irule gas_events_block_nonterminator >> simp[]) >>
  conj_tac
  >- (strip_tac >>
      qpat_x_assum `terminates _ /\ _ < _ ==> _` mp_tac >>
      impl_tac >- (fs[] >> decide_tac) >> strip_tac >> gvs[]) >>
  strip_tac >>
  qpat_x_assum `_ <= _ ==> _` mp_tac >>
  impl_tac >- (fs[] >> decide_tac) >> strip_tac >>
  gvs[] >> simp[] >> irule ld_take_append_right >> simp[]

QED
Finalise ld_runner_exec_clause_events_fuel

(* Cases of the payload-preserving block execution clause. *)
val ld_exec_forward_tac =
  `gas_cut (SUC (LENGTH vs.vs_gas_readings)) vs s` by simp[] >>
  fs[] >>
  `exec_block fuel C bb s = exec_block fuel C bb s` by simp[] >>
  drule_all (SRULE [] (Q.INST
    [`ncut` |-> `SUC (LENGTH vs.vs_gas_readings)`] ld_runner_forward_endpoint)) >> strip_tac >>
  gvs[Abbr `RR`] >> rpt strip_tac >> gvs[];
val ld_exec_ok_head_tac =
  `~v.vs_halted` by metis_tac[ld_step_ok_halted] >>
  Cases_on `is_terminator i.inst_opcode`
  >- (drule_all (SRULE [] (Q.INST
        [`ncut` |-> `SUC (LENGTH vs.vs_gas_readings)`] ld_runner_branch_endpoint)) >> strip_tac >>
      `exec_block fuel C bb s = OK v` by simp[Once exec_block_def] >>
      fs[Abbr `RR`] >> metis_tac[]) >>
  `v.vs_current_bb = s.vs_current_bb /\
   v.vs_call_ctx.cc_address = s.vs_call_ctx.cc_address` by
    (conj_tac >- metis_tac[step_preserves_control_flow] >>
     metis_tac[ld_step_ok_call_ctx]) >>
  `terminates (exec_block fuel C bb (v with vs_inst_idx := SUC s.vs_inst_idx))` by
    (qpat_x_assum `terminates (exec_block fuel C bb s)` mp_tac >>
     simp[Once exec_block_def]);
val ld_exec_ok_tail_tac =
  `~in_revert_forward fn s` by
    (spose_not_then assume_tac >>
     fs[in_revert_forward_def, revert_forward_at_def, revert_forward_pair_def] >>
     gvs[] >> fs[is_terminator_def]) >>
  drule_all (SIMP_RULE bool_ss [PULL_EXISTS]
    (SRULE [] (Q.INST [`ncut` |-> `SUC (LENGTH vs.vs_gas_readings)`]
      ld_joint_noncall_continue_static))) >>
  strip_tac >>
  `wf_function fn` by
    (drule ld_joint_source >> strip_tac >> drule occ_frame_reachable_annotation >>
     strip_tac >> fs[o1_ctx_shape_def, EVERY_MEM] >>
     metis_tac[o1_fn_shape_def]) >>
  `get_instruction bb (SUC s.vs_inst_idx) = SOME inst2` by
    (qpat_x_assum `active_inst fn inst2 _` mp_tac >>
     simp[active_inst_def] >> strip_tac >>
     `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb''` by
       (irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
     gvs[get_instruction_def]) >>
  `frame_reachable_while (\G tn fn i s. ~decode_stop G tn fn s)
    vs C stk PG (step_prov PG G i v) (step_taint i s v tn) fn inst2
      (v with vs_inst_idx := SUC s.vs_inst_idx)` by
    (irule ptrDisciplineTheory.frame_reachable_while_next >> metis_tac[]) >>
  qpat_x_assum `!s''. _` (qspec_then `v` mp_tac) >> simp[] >>
  disch_then (drule_all_then strip_assume_tac) >>
  `tnext.vs_current_bb = t.vs_current_bb` by
    (imp_res_tac ld_joint_current_bb >> fs[]) >>
  `exec_block fuel C bb s =
   exec_block fuel C bb (v with vs_inst_idx := SUC s.vs_inst_idx)` by
    simp[Once exec_block_def] >>
  gvs[] >> simp[];
val ld_exec_halt_tac =
  rename1 `step_inst fuel C i s = Halt se` >>
  `exec_block fuel C bb s = Halt se` by simp[Once exec_block_def] >>
  Cases_on `i.inst_opcode = INVOKE`
  >- (gvs[terminates_def] >>
      first_x_assum (drule_all_then strip_assume_tac) >>
      `~MEM i.inst_opcode [DLOAD; DLOADBYTES]` by simp[] >>
      drule_all ld_joint_unchanged_fetch >> strip_tac >>
      `exec_block fuel C' bb' t = Halt te` by simp[Once exec_block_def] >>
      gvs[Abbr `RR`]) >>
  drule_all (SIMP_RULE bool_ss [PULL_EXISTS]
    (SRULE [] (Q.INST [`ncut` |-> `SUC (LENGTH vs.vs_gas_readings)`]
      ld_runner_halt_endpoint))) >>
  strip_tac >> gvs[Abbr `RR`];
val ld_exec_abort_tac =
  rename1 `step_inst fuel C i s = Abort reason se` >>
  `exec_block fuel C bb s = Abort reason se` by simp[Once exec_block_def] >>
  Cases_on `i.inst_opcode = INVOKE`
  >- (gvs[terminates_def] >>
      first_x_assum (drule_all_then strip_assume_tac) >>
      `~MEM i.inst_opcode [DLOAD; DLOADBYTES]` by simp[] >>
      drule_all ld_joint_unchanged_fetch >> strip_tac >>
      `exec_block fuel C' bb' t = Abort reason te` by simp[Once exec_block_def] >>
      gvs[Abbr `RR`]) >>
  drule_all (SRULE [] (Q.INST
    [`ncut` |-> `SUC (LENGTH vs.vs_gas_readings)`] ld_runner_abort_endpoint_step)) >>
  strip_tac >> gvs[Abbr `RR`] >> rpt strip_tac >> gvs[];
val ld_exec_ret_tac =
  rename1 `step_inst fuel C i s = IntRet ir se` >>
  `exec_block fuel C bb s = IntRet ir se` by simp[Once exec_block_def] >>
  Cases_on `i.inst_opcode = INVOKE`
  >- (gvs[terminates_def] >> metis_tac[]) >>
  `MEM fn C.ctx_functions` by
    (drule ld_joint_source >> strip_tac >>
     drule occ_frame_reachable_annotation >> simp[]) >>
  `MEM i (fn_insts fn)` by
    (fs[active_inst_def, fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[MEM_EL]) >>
  `i.inst_opcode = RET` by (drule_all ld_fmp_free_intret_ret >> simp[]) >>
  drule_all (SRULE [] (Q.INST
    [`ncut` |-> `SUC (LENGTH vs.vs_gas_readings)`] ld_runner_ret_endpoint)) >> strip_tac >>
  fs[Abbr `RR`] >> metis_tac[];
val ld_exec_call_ok_tac =
  gvs[terminates_def] >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  `~MEM i.inst_opcode [DLOAD; DLOADBYTES]` by simp[] >>
  drule_all ld_joint_unchanged_fetch >> strip_tac >>
  `wf_function fn` by
    (drule ld_joint_source >> strip_tac >> drule occ_frame_reachable_annotation >>
     strip_tac >> fs[o1_ctx_shape_def, EVERY_MEM] >>
     metis_tac[o1_fn_shape_def]) >>
  `frame_reachable_while (\G tn fn i s. ~decode_stop G tn fn s)
    vs C stk PG Gr tnr fn next (v with vs_inst_idx := SUC s.vs_inst_idx)` by
    (qpat_assum `ld_joint_boundary vs C C' lo D stk PG Gr tnr fn next _ _ _ _ _ _ _ _ _ _ _`
       (mp_tac o MATCH_MP ld_joint_source) >>
     disch_then (strip_assume_tac o MATCH_MP occ_frame_reachable_projection) >>
     drule_all o1LowerDloadRunnerBoundaryTheory.ld_runner_invoke_before_decode >> simp[]) >>
  `get_instruction bb (SUC s.vs_inst_idx) = SOME next` by
    (qpat_x_assum `active_inst fn next _` mp_tac >>
     simp[active_inst_def] >> strip_tac >>
     `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb''` by
       (irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
     gvs[get_instruction_def]) >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  `t1.vs_current_bb = t.vs_current_bb` by
    (imp_res_tac ld_joint_current_bb >> fs[]) >>
  gvs[] >>
  `exec_block fuel C bb s =
   exec_block fuel C bb (v with vs_inst_idx := SUC s.vs_inst_idx)` by
    simp[Once exec_block_def] >>
  `exec_block fuel C' bb' t =
   exec_block fuel C' bb' (t1 with vs_inst_idx := SUC t.vs_inst_idx)` by
    simp[Once exec_block_def] >>
  simp[];

(* In the ordinary branch we may advance to a copy, but not past one. *)
Theorem ld_nonforward_next_index[local]:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME i /\
  ~(i.inst_opcode = RETURNDATACOPY /\ in_revert_forward fn s) /\
  (!p q. revert_forward_pair bb p q ==>
         s.vs_inst_idx <= p \/ q < s.vs_inst_idx) ==>
  !p q. revert_forward_pair bb p q ==>
        SUC s.vs_inst_idx <= p \/ q < SUC s.vs_inst_idx
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  `s.vs_inst_idx <> p` by
    (strip_tac >> gvs[] >>
     `in_revert_forward fn s` by
       (simp[in_revert_forward_def, revert_forward_at_def] >> metis_tac[]) >>
     fs[revert_forward_pair_def] >> gvs[]) >>
  qpat_x_assum `!p q. revert_forward_pair _ _ _ ==> _`
    (qspecl_then [`p`, `q`] mp_tac) >> simp[] >> decide_tac
QED

Theorem ld_revert_outside_forward[local]:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME i /\ i.inst_opcode = REVERT /\
  (!p q. revert_forward_pair bb p q ==>
         s.vs_inst_idx <= p \/ q < s.vs_inst_idx) ==>
  ~in_revert_forward fn s
Proof
  strip_tac >> simp[in_revert_forward_def, revert_forward_at_def] >>
  rpt strip_tac
  >- (fs[revert_forward_pair_def] >> gvs[]) >>
  qpat_x_assum `!p q. revert_forward_pair _ _ _ ==> _`
    (qspecl_then [`j`, `s.vs_inst_idx`] mp_tac) >>
  simp[] >> fs[revert_forward_pair_def] >> decide_tac
QED

val ldPayloadInd = concl ld_runner_conditional_induction_fuel_revert_payload;

Theorem ld_runner_exec_clause_fuel_revert_payload_conditional:
  ^(snd (dest_conj (fst (dest_imp ldPayloadInd))))
Proof
  qabbrev_tac `RR = ^ldPacket` >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  gvs[] >>
  `active_inst fn i s` by
    (drule ld_joint_source >>
     disch_then (strip_assume_tac o MATCH_MP occ_frame_reachable_projection) >>
     fs[Once frame_reachable_cases] >> metis_tac[]) >>
  `ptr_discipline_upto lo (SUC (LENGTH vs.vs_gas_readings)) C vs /\
   taint_within_upto D (SUC (LENGTH vs.vs_gas_readings)) C vs /\
   ptr_discipline lo C vs /\ taint_within D C vs /\ fmp_free_ctx C` by
    (fs[o1_safe_upto_def, o1_ptr_safe_upto_def] >>
     metis_tac[ptr_discipline_upto_all, taint_within_upto_all]) >>
  Cases_on `decode_stop G tn fn s` >- suspend "decode_abort" >>
  Cases_on `i.inst_opcode = RETURNDATACOPY /\ in_revert_forward fn s`
  >- suspend "forward" >>
  Cases_on `step_inst fuel C i s`
  >- suspend "ok"
  >- suspend "halt"
  >- suspend "abort"
  >- suspend "ret"
  >> qpat_x_assum `terminates _` mp_tac >>
  simp[Once exec_block_def, terminates_def]
QED

Resume ld_runner_exec_clause_fuel_revert_payload_conditional[decode_abort]:
  `mem_inv dload_headroom_ok C vs` by fs[o1_safe_upto_def] >>
  drule_all ld_joint_decode_abort_prefix >> strip_tac >>
  mp_tac (Q.INST [`owner` |-> `fn.fn_name`] (Q.INST [`C` |-> `C`]
    ld_decode_abort_observations)) >> simp[] >>
  disch_then (qx_choose_then `source_post` strip_assume_tac) >>
  mp_tac (Q.INST [`fn` |-> `fn'`, `bb` |-> `bb'`, `C` |-> `C'`,
                  `s` |-> `t`, `owner` |-> `fn'.fn_name`]
    ld_decode_abort_observations) >> simp[] >>
  disch_then (qx_choose_then `target_post` strip_assume_tac) >>
  gvs[Abbr `RR`, dead_result_rel_def]
QED

Resume ld_runner_exec_clause_fuel_revert_payload_conditional[forward]:
  ld_exec_forward_tac >>
  drule_all o1LowerDloadForwardAbortTheory.ld_joint_forward_revert_payload >>
  strip_tac >> gvs[] >> metis_tac[optionTheory.SOME_11]
QED

Resume ld_runner_exec_clause_fuel_revert_payload_conditional[ok]:
  ld_exec_ok_head_tac >>
  `!p q. revert_forward_pair bb p q ==>
         SUC s.vs_inst_idx <= p \/ q < SUC s.vs_inst_idx` by
    (match_mp_tac ld_nonforward_next_index >> metis_tac[]) >>
  Cases_on `i.inst_opcode = INVOKE` >- suspend "call_ok" >>
  ld_exec_ok_tail_tac
QED

Resume ld_runner_exec_clause_fuel_revert_payload_conditional[halt]:
  ld_exec_halt_tac
QED

Resume ld_runner_exec_clause_fuel_revert_payload_conditional[abort]:
  ld_exec_abort_tac >>
  Cases_on `i.inst_opcode = REVERT`
  >- (`~in_revert_forward fn s` by (drule_all ld_revert_outside_forward >> simp[]) >>
      drule_all o1LowerDloadAbortResultTheory.ld_joint_revert_payload >>
      strip_tac >> gvs[]) >>
  `step_inst_base i t = Abort Revert_abort te` by
    metis_tac[step_inst_non_invoke] >>
  `se.vs_returndata = []` by
    (irule passSharedFrameTheory.step_inst_base_nonrevert_revert_empty >>
     metis_tac[step_inst_non_invoke]) >>
  simp[] >>
  irule passSharedFrameTheory.step_inst_base_nonrevert_revert_empty >>
  qexistsl_tac [`i`, `t`] >> simp[]
QED

Resume ld_runner_exec_clause_fuel_revert_payload_conditional[ret]:
  ld_exec_ret_tac
QED

Resume ld_runner_exec_clause_fuel_revert_payload_conditional[call_ok]:
  ld_exec_call_ok_tac
QED
Finalise ld_runner_exec_clause_fuel_revert_payload_conditional
