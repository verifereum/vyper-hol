Theory o2ConcretizeSharedPilotScratch
Ancestors
  o1SafeUptoOf concretizePtrRow ptrStaticDiscipline
  o2PassContract o2UnitShapeDefs o1PassContract unitShapeDefs
  frameAllocationOwnership concretizeLayoutCutSafe decodeStopReach
  gasOracleReplay o1SafeUpto
  lowerDloadPtrCreate lowerDloadPtrDalloca lowerDloadPtrRawReachable
  lowerDloadPtrSupport lowerDloadReachability o1LowerDloadGhost
  o1LowerDloadPtrDiscipline
  ptrDiscipline pointerConfinedDefs memLocDefs ctxLookupAgreeHelpers
  venomWf venomInst venomState venomExecSemantics
  finite_map pred_set list

Theorem frame_reachable_saved_below_fmp_upto_weak:
  !vs0 ctx stk PG G tn fn inst s.
    frame_reachable F vs0 ctx stk PG G tn fn inst s ==>
    ptr_discipline_upto_of F Q lo ncut ctx vs0 /\ gas_cut ncut vs0 s /\
    ctx_has_dalloca ctx ==>
    EVERY (\f. allocas_below_fmp f.cf_state) stk
Proof
  ho_match_mp_tac frame_reachable_strongind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> strip_tac >> gvs[]
  >- (qpat_x_assum `_ ==> EVERY _ _` irule >> simp[] >>
      irule gas_cut_readings_mono >> first_assum (irule_at Any) >> simp[] >>
      irule step_inst_noninvoke_readings_le >> metis_tac[])
  >- (qpat_x_assum `_ ==> EVERY _ _` irule >> simp[] >>
      irule gas_cut_readings_mono >> first_assum (irule_at Any) >>
      drule enters_block_readings >> simp[] >> strip_tac >>
      irule step_inst_noninvoke_readings_le >>
      `inst.inst_opcode <> INVOKE` by (strip_tac >> gvs[is_terminator_def]) >>
      metis_tac[])
  >- (`gas_cut ncut vs0 s` by
        (drule enters_block_readings >> drule gas_setup_callee_readings >>
         rpt strip_tac >> gvs[gas_cut_def]) >>
      `frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
            vs0 ctx stk PG G tn fn inst s` by
        (drule frame_reachable_while_not_decode_stop >>
     simp[decodeAbortDefsTheory.pure_decode_opcode_def,
          decodeAbortDefsTheory.operand_only_opcode_def]) >>
      conj_tac >- (fs[ptr_discipline_upto_of_def] >> metis_tac[]) >>
      qpat_x_assum `_ ==> EVERY _ _` irule >> simp[]) >>
  `LENGTH s'.vs_gas_readings <= LENGTH s.vs_gas_readings` by
    (drule_all return_readings_le >> simp[]) >>
  `gas_cut ncut vs0 s` by
    (irule gas_cut_readings_mono >>
     qexists_tac `s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx` >> simp[]) >>
  qpat_x_assum `_ ==> _ /\ _` mp_tac >> simp[]
QED

Theorem frame_reachable_caches_below_upto_weak:
  frame_reachable F vs0 ctx stk PG G tn fn inst s /\ ptr_discipline_upto_of F fn_concretize_ptr_ok lo ncut ctx vs0 /\ gas_cut ncut vs0 s /\
  ctx_has_dalloca ctx ==>
  !k aid b sz.
    k < LENGTH ((fn,s.vs_allocas)::MAP (\f. (f.cf_fn,f.cf_state.vs_allocas)) stk) /\
    FLOOKUP (SND (EL k ((fn,s.vs_allocas)::
      MAP (\f. (f.cf_fn,f.cf_state.vs_allocas)) stk))) aid = SOME (b,sz) ==>
    b + sz <= w2n s.vs_initial_fmp
Proof
  strip_tac >>
  drule_all_then strip_assume_tac frame_reachable_allocas_upto >>
  drule_all frame_reachable_saved_below_fmp_upto_weak >> strip_tac >>
  drule ptrDisciplineEmptyTaintTheory.frame_reachable_initial_fmp >> strip_tac >>
  rpt gen_tac >> Cases_on `k` >> simp[]
  >- (fs[allocas_below_fmp_def] >> metis_tac[]) >>
  strip_tac >>
  `allocas_below_fmp (EL n stk).cf_state /\
   (EL n stk).cf_state.vs_initial_fmp = vs0.vs_initial_fmp` by fs[EVERY_EL] >>
  fs[allocas_below_fmp_def] >>
  `FLOOKUP (EL n stk).cf_state.vs_allocas aid = SOME (b,sz)` by gvs[EL_MAP] >>
  metis_tac[]
QED

Theorem dload_create_operand_safety_weak:
  ((i.inst_opcode = CREATE /\ i.inst_operands = [value;a;sz] /\
    MEM op [value;sz]) \/
   (i.inst_opcode = CREATE2 /\ i.inst_operands = [value;a;sz;salt] /\
    MEM op [value;sz;salt])) /\
  ptr_use_static_o2_ok P pv i /\ FDOM G SUBSET pv /\ taint_ok f tn i s ==>
  op_prov G op = NONE /\
  (!arg. MEM arg i.inst_operands ==> op_taint tn arg = {})
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!v. op = Var v ==> v NOTIN pv` by
    (rpt strip_tac >>
     gvs[ptr_use_static_o2_ok_def, ptr_addr_only_def, is_pointer_preserving_op_def,
         mem_read_ops_def, mem_write_ops_def] >>
     qpat_x_assum `!v. _ ==> _` (qspec_then `v` mp_tac) >>
     simp[] >> Cases_on `a = Var v` >> gvs[] >>
     rpt (IF_CASES_TAC >> gvs[]) >> rpt strip_tac >> gvs[]) >>
  conj_tac
  >- (Cases_on `op` >> gvs[op_prov_def, FLOOKUP_DEF, SUBSET_DEF] >> metis_tac[]) >>
  gvs[taint_ok_def] >> metis_tac[]
QED

Theorem dalloca_operand_clean_weak:
  i.inst_opcode = DALLOCA /\
  MEM i (fn_insts f) /\ fn_concretize_ptr_ok P f /\ FDOM G SUBSET fn_pv P f /\
  taint_ok f tn i s /\ MEM op i.inst_operands ==>
  op_prov G op = NONE /\ op_taint tn op = {}
Proof
  strip_tac >>
  `ptr_use_static_o2_ok P (fn_pv P f) i` by
    (irule (cj 7 fn_concretize_ptr_ok_non_setfmp) >> simp[]) >>
  conj_tac
  >- (gvs[ptr_use_static_o2_ok_def, ptr_addr_only_def, is_pointer_preserving_op_def,
         mem_read_ops_def, mem_write_ops_def] >>
      Cases_on `op` >> gvs[op_prov_def, FLOOKUP_DEF, SUBSET_DEF] >>
      metis_tac[]) >>
  gvs[taint_ok_def] >> metis_tac[]
QED

Theorem o1_ctx_shape_function_wf_weak:
  o1_ctx_shape_at ShapeO2 ctx /\ MEM fn ctx.ctx_functions ==> wf_function fn
Proof
  simp[o1_ctx_shape_at_def, EVERY_MEM, o1_fn_shape_at_def] >> metis_tac[]
QED

Theorem frame_reachable_raw_certificate_weak:
  !vs ctx stk PG G tn fn inst s.
  frame_reachable F vs ctx stk PG G tn fn inst s ==>
  o1_ctx_shape_at ShapeO2 ctx ==>
  MEM fn ctx.ctx_functions /\ raw_reachable vs ctx fn inst s /\
  frame_stack_prefix vs ctx stk fn s
Proof
  rpt strip_tac >> drule frame_reachable_raw_certificate_labels >>
  simp[EVERY_MEM] >>
  metis_tac[o1_ctx_shape_function_wf_weak, wf_function_def]
QED

Theorem frame_reachable_raw_weak:
  o1_ctx_shape_at ShapeO2 ctx /\ frame_reachable F vs ctx stk PG G tn fn inst s ==>
  raw_reachable vs ctx fn inst s
Proof
  metis_tac[frame_reachable_raw_certificate_weak]
QED

Theorem invoke_prov_supported_weak:
  fn_concretize_ptr_ok P caller /\ MEM callinst (fn_insts caller) /\
  callinst.inst_opcode = INVOKE /\ decode_invoke callinst = SOME (nm,ops) /\
  FDOM G SUBSET fn_pv P caller ==>
  !k. k < LENGTH (MAP (op_prov G) ops) /\
      EL k (MAP (op_prov G) ops) <> NONE ==> k IN P nm
Proof
  strip_tac >>
  `ptr_use_static_o2_ok P (fn_pv P caller) callinst` by
    (irule (cj 7 fn_concretize_ptr_ok_non_setfmp) >> simp[]) >>
  gvs[ptr_use_static_o2_ok_def, ptr_addr_only_def] >> rpt strip_tac >> gvs[EL_MAP] >>
  Cases_on `EL k ops` >> gvs[op_prov_def] >>
  `s IN fn_pv P caller` by gvs[FLOOKUP_DEF, SUBSET_DEF] >>
  metis_tac[]
QED

Theorem frame_reachable_prov_supported_weak:
  !vs0 C stk PG G tn fn inst s.
    frame_reachable F vs0 C stk PG G tn fn inst s ==>
    !P. (!f. MEM f C.ctx_functions ==> fn_concretize_ptr_ok P f) ==>
      MEM fn C.ctx_functions /\
      FDOM G SUBSET fn_pv P fn /\
      (!k. k < LENGTH PG /\ EL k PG <> NONE ==> k IN P fn.fn_name) /\
      (!f. MEM f stk ==>
        MEM f.cf_fn C.ctx_functions /\
        FDOM f.cf_prov SUBSET fn_pv P f.cf_fn /\
        (!k. k < LENGTH f.cf_params /\ EL k f.cf_params <> NONE ==>
             k IN P f.cf_fn.fn_name))
Proof
  ho_match_mp_tac frame_reachable_ind >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> drule venomInstTheory.lookup_function_MEM >>
      rpt strip_tac >> gvs[])
  >- suspend "next"
  >- suspend "block"
  >- suspend "call"
  >> suspend "ret"
QED

Resume frame_reachable_prov_supported_weak[next]:
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  `MEM inst (fn_insts fn)` by
    (qpat_assum `active_inst fn inst s`
       (mp_then (Pos last) mp_tac EVERY_active_inst) >>
     disch_then (qspec_then `\i. MEM i (fn_insts fn)` mp_tac) >>
     simp[EVERY_MEM]) >>
  simp[] >> irule step_prov_supported >> simp[]
QED
Resume frame_reachable_prov_supported_weak[block]:
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  simp[] >> irule entry_prov_supported >> simp[]
QED
Resume frame_reachable_prov_supported_weak[call]:
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  `MEM fn' C.ctx_functions` by metis_tac[venomInstTheory.lookup_function_MEM] >>
  `fn'.fn_name = nm` by metis_tac[lookup_function_selected_name] >>
  `MEM inst (fn_insts fn)` by
    (qpat_assum `active_inst fn inst s`
       (mp_then (Pos last) mp_tac EVERY_active_inst) >>
     disch_then (qspec_then `\i. MEM i (fn_insts fn)` mp_tac) >>
     simp[EVERY_MEM]) >>
  `fn_concretize_ptr_ok P fn` by metis_tac[] >>
  `!k. k < LENGTH (MAP (op_prov G) ops) /\
       EL k (MAP (op_prov G) ops) <> NONE ==> k IN P nm` by
    (drule invoke_prov_supported_weak >>
     disch_then (qspecl_then [`ops`, `nm`, `inst`, `G`] mp_tac) >> simp[]) >>
  simp[] >> rpt strip_tac >> gvs[]
QED
Resume frame_reachable_prov_supported_weak[ret]:
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  `MEM f.cf_fn C.ctx_functions /\ FDOM f.cf_prov SUBSET fn_pv P f.cf_fn /\
   (!k. k < LENGTH f.cf_params /\ EL k f.cf_params <> NONE ==>
        k IN P f.cf_fn.fn_name)` by metis_tac[MEM] >>
  simp[FDOM_DRESTRICT] >> gvs[SUBSET_DEF] >> metis_tac[]
QED
Finalise frame_reachable_prov_supported_weak

Theorem o1_ctx_shape_distinct_block_labels_weak:
  o1_ctx_shape_at ShapeO2 C ==>
  EVERY (\fn. ALL_DISTINCT (MAP (\bb. bb.bb_label) fn.fn_blocks))
    C.ctx_functions
Proof
  simp[o1_ctx_shape_at_def, o1_fn_shape_at_def, wf_function_def,
       fn_labels_def, EVERY_MEM] >> metis_tac[]
QED

Theorem ret_operand_not_pointer_weak:
  ptr_use_static_o2_ok P pv inst /\ inst.inst_opcode = RET /\
  MEM (Var v) inst.inst_operands ==> v NOTIN pv
Proof
  rw[ptr_use_static_o2_ok_def, ptr_addr_only_def, is_pointer_preserving_op_def] >>
  first_x_assum (qspec_then `v` mp_tac) >>
  simp[mem_write_ops_def, mem_read_ops_def, is_pointer_preserving_op_def]
QED

Theorem ret_operand_no_provenance_weak:
  ptr_use_static_o2_ok P (fn_pv P fn) inst /\ inst.inst_opcode = RET /\
  FDOM G SUBSET fn_pv P fn /\ MEM op inst.inst_operands ==>
  op_prov G op = NONE
Proof
  rpt strip_tac >> Cases_on `op` >> simp[op_prov_def] >>
  drule_all ret_operand_not_pointer_weak >>
  fs[SUBSET_DEF, FLOOKUP_DEF] >> metis_tac[]
QED

Theorem ptr_discipline_upto_fn_ptr_ok_weak:
  ptr_discipline_upto_of F fn_concretize_ptr_ok lo n ctx vs ==>
  lo <= vs.vs_alloca_next /\
  ?P. EVERY (fn_concretize_ptr_ok P) ctx.ctx_functions /\
      !stk PG G tn fn inst s.
        frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
          vs ctx stk PG G tn fn inst s /\ gas_cut n vs s ==>
        (~decode_stop G tn fn s ==>
         access_ok lo G fn inst s /\ taint_ok fn tn inst s) /\
        allocas_from lo s /\
        (ctx_has_dalloca ctx ==> allocas_below_fmp s)
Proof
  rewrite_tac[ptr_discipline_upto_of_def] >> strip_tac >> asm_rewrite_tac[] >>
  qexists_tac `P` >> asm_rewrite_tac[] >>
  fs[EVERY_MEM, ptr_state_ok_def] >> metis_tac[]
QED

Theorem ptr_discipline_upto_nonwindow_weak:
  ptr_discipline_upto_of F Q lo n C vs /\
  frame_reachable F vs C stk PG G tn fn inst s /\ gas_cut n vs s /\
  ~MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
  ~pure_decode_opcode inst.inst_opcode /\ inst.inst_opcode <> ASSERT /\ inst.inst_opcode <> NOP ==>
  access_ok lo G fn inst s /\ taint_ok fn tn inst s /\
  (ctx_has_dalloca C ==> allocas_below_fmp s)
Proof
  strip_tac >>
  drule_all_then strip_assume_tac decodeStopReachTheory.frame_reachable_while_not_decode_stop >>
  fs[ptr_discipline_upto_of_def, ptr_state_ok_def] >>
  metis_tac[]
QED

Theorem o1_fn_shape_implies_o2:
  o1_fn_shape C fn ==> o1_fn_shape_at ShapeO2 C fn
Proof
  `!fn. fn_shape_ok fn ==> fn_shape_ok_at ShapeO2 fn` by
    (simp[fn_shape_ok_def, fn_shape_ok_at_def, EVERY_MEM] >>
     metis_tac[REWRITE_RULE [inst_shape_ok_at_o1] inst_shape_ok_at_o2_from_o1]) >>
  simp[o1_fn_shape_def, o1_fn_shape_at_components, fn_label_refs_ok_def,
       fn_label_refs_ok_at_def] >> metis_tac[]
QED

Theorem o1_ctx_shape_implies_o2:
  o1_ctx_shape C ==> o1_ctx_shape_at ShapeO2 C
Proof
  simp[o1_ctx_shape_def, o1_ctx_shape_at_def, EVERY_MEM] >>
  metis_tac[o1_fn_shape_implies_o2]
QED
