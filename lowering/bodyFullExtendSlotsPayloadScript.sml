Theory bodyFullExtendSlotsPayload
Ancestors
  bodyFullStoreSlotsPath bodyFullStoreSlotsStaticLayout
  typedCopyOriginPtrDynArray memSafeRun unitTransformDefs contextCodegenRel
  codegenRel venomState bodyFullStoreSlotsStaticObserver bodyFullStoreSlotsStaticControl
  aggregateTypedCopyRawShape aggregateCodeTrace bodyFullStoreSlotsStaticCode
  exprSimAbiEncodeObliviousCode exprSimAbiGasBridge
  context compileEnv fragExec list pred_set arithmetic venomExecSemantics
  venomInst words finite_map ptrDiscipline ptrSafeRun fragGasOriginPtr fragGasPathPtr
  fragGasOrigin gasEvents aggregateCountedRawRelabel
  placeStoreSlots bodyFullStoreSlotsElements bodyFullStoreSlotsAddresses
  bodyFullStoreSlotsTaintFold emitHelperProps exprLoweringProps gasCount
  bodyFullStoreSlotsStaticWrites exprSimAbiDecodeSuffixWrites loweringStateRelDefs
  fragGasOriginPtrDead bodyPtrDefs stmtSimStoreCopy
  bodyFullStoreSlotsStaticHorizon bodyFullStoreSlotsStaticExit bodyFullStoreSlotsStaticTransfer
  staticWriteExit augAssignFullStore[qualified]

(* The dynamic disjunct is checked at the actual frontier, not a lifted one. *)
Theorem extend_slots_elements_syntax[local]:
  compile_copy_elements_to_slots cenv src dst elem cnt tr sa = ((),sb) ==>
  cs_extends sa sb /\ frag_ops_free sa sb /\
  ALL_DISTINCT (MAP (\i. i.inst_id) (frag_code sa sb)) /\
  ~MEM sb.cs_current_bb
    (MAP (\bb. bb.bb_label) (FRONT (emitted_blocks sa sb))) /\
  (!bb. MEM bb (FRONT (emitted_blocks sa sb)) ==>
    phi_prefix_length bb.bb_instructions = 0) /\
  EVERY (\i. MEM i.inst_opcode
    [ASSIGN;ADD;MUL;EQ;LT;ISZERO;SHR;MLOAD;JMP;JNZ;SSTORE;TSTORE;INVALID])
    (frag_code sa sb)
Proof
  strip_tac >>
  `code_trace_certified (compile_copy_elements_to_slots cenv src dst elem cnt tr)` by
    simp[store_slots_trace_family] >>
  drule_all code_trace_certified_raw_shape >> strip_tac >>
  `code_action (\opc. MEM opc
     [ASSIGN;ADD;MUL;EQ;LT;ISZERO;SHR;MLOAD;JMP;JNZ;SSTORE;TSTORE;INVALID])
     (compile_copy_elements_to_slots cenv src dst elem cnt tr)` by
    simp[store_slots_code_family] >>
  `code_step (\opc. MEM opc
     [ASSIGN;ADD;MUL;EQ;LT;ISZERO;SHR;MLOAD;JMP;JNZ;SSTORE;TSTORE;INVALID]) sa sb` by
    gvs[code_action_def] >>
  drule code_step_extends >> strip_tac >>
  `EVERY (\i. MEM i.inst_opcode
     [ASSIGN;ADD;MUL;EQ;LT;ISZERO;SHR;MLOAD;JMP;JNZ;SSTORE;TSTORE;INVALID])
     (frag_code sa sb)` by fs[code_step_def] >>
  simp[] >> rpt strip_tac >>
  Cases_on `sa.cs_blocks = sb.cs_blocks` >- gvs[emitted_blocks_def] >>
  `EVERY (\i. i.inst_opcode <> PHI) bb.bb_instructions` by
    (irule frag_relabel_front_nonphi >> metis_tac[]) >>
  Cases_on `bb.bb_instructions` >> gvs[phi_prefix_length_def]
QED

(* Retain pointer domains, but allow a nonempty access only through the
   selected source region. The zero-length marker need not be injective:
   both access checks and pointer comparisons require a positive interval. *)
Definition extend_slots_narrow_def[local]:
  extend_slots_narrow r b n G =
    FMAP_MAP2 (\(x,v). if v = r then (b,n) else (0,0)) G
End

Theorem extend_slots_narrow_lookup[local,simp]:
  FLOOKUP (extend_slots_narrow r b n G) x =
    OPTION_MAP (\v. if v = r then (b,n) else (0,0)) (FLOOKUP G x)
Proof
  simp[extend_slots_narrow_def, FLOOKUP_FMAP_MAP2]
QED

Theorem extend_slots_narrow_positive[local]:
  FLOOKUP (extend_slots_narrow r b n G) x = SOME (a,z) /\ 0 < z ==>
  FLOOKUP G x = SOME r /\ a = b /\ z = n
Proof
  Cases_on `FLOOKUP G x` >> simp[] >> IF_CASES_TAC >> simp[]
QED

Theorem extend_slots_narrow_prov[local]:
  op_prov (extend_slots_narrow r b n G) op =
    OPTION_MAP (\v. if v = r then (b,n) else (0,0)) (op_prov G op)
Proof
  Cases_on `op` >> simp[op_prov_def]
QED

Theorem extend_slots_narrow_domain[local,simp]:
  FDOM (extend_slots_narrow r b n G) = FDOM G
Proof
  simp[extend_slots_narrow_def,FMAP_MAP2_THM]
QED

Theorem extend_slots_narrow_first[local]:
  first_prov (extend_slots_narrow r b n G) ops =
    OPTION_MAP (\v. if v = r then (b,n) else (0,0)) (first_prov G ops)
Proof
  Induct_on `ops` >> simp[first_prov_def,extend_slots_narrow_prov] >>
  Cases_on `op_prov G h` >> simp[]
QED

Theorem extend_slots_narrow_set_prov[local]:
  set_prov (extend_slots_narrow r b n G) outs
      (OPTION_MAP (\v. if v = r then (b,n) else (0,0)) p) =
  extend_slots_narrow r b n (set_prov G outs p)
Proof
  Cases_on `outs` >- (Cases_on `p` >> simp[set_prov_def,DRESTRICT_UNIV]) >>
  Cases_on `t` >> Cases_on `p` >> simp[set_prov_def] >>
  simp[cj 4 TO_FLOOKUP, FUN_EQ_THM,FLOOKUP_UPDATE,FLOOKUP_DRESTRICT] >>
  gen_tac >> IF_CASES_TAC >> simp[]
QED

Theorem extend_slots_access_region[local]:
  (!opd. eval_operand opd t = eval_operand opd s) /\
  source_memory_write_ranges inst t = [] /\
  source_memory_read_ranges inst t = source_memory_read_ranges inst s /\
  (source_memory_read_ranges inst s <> [] ==> ~in_revert_forward fn s) /\
  access_ok lo (extend_slots_narrow (rlo,len) b n G) fn inst s /\
  (rlo:num) <= b /\ b+n <= rlo+len ==>
  access_ok lo G f inst t /\
  (!off k. MEM (off,k) (source_memory_read_ranges inst s) /\ k <> 0 ==>
    off+k <= lo \/ b <= off /\ off+k <= b+n)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!off k. MEM (off,k) (source_memory_read_ranges inst s) /\ k <> 0 /\
     (lo < off+k \/ ?ops. mem_read_ops inst = SOME ops /\
        op_prov G ops.iao_ofst <> NONE) ==>
     ?ops v. mem_read_ops inst = SOME ops /\ ops.iao_ofst = Var v /\
        FLOOKUP G v = SOME (rlo,len) /\ b <= off /\ off+k <= b+n` by
    (rpt gen_tac >> strip_tac >>
     `~in_revert_forward fn s` by metis_tac[MEM] >>
     `?ops v p sz. mem_read_ops inst = SOME ops /\ ops.iao_ofst = Var v /\
       FLOOKUP (extend_slots_narrow (rlo,len) b n G) v = SOME (p,sz) /\
       p <= off /\ off+k <= p+sz` by
        (qpat_x_assum `access_ok _ _ _ _ _` mp_tac >>
         simp[access_ok_def,extend_slots_narrow_prov] >>
         metis_tac[optionTheory.OPTION_MAP_EQ_NONE,ADD_COMM]) >>
     `0 < sz` by decide_tac >>
     drule_all extend_slots_narrow_positive >> simp[] >> metis_tac[]) >>
  conj_tac >-
    (simp[access_ok_def] >> conj_tac
     >- (rpt strip_tac >> first_x_assum (qspecl_then [`off`,`len'`] mp_tac) >>
         simp[ADD_COMM] >> strip_tac >>
         `rlo <= off /\ len' + off <= rlo + len` by decide_tac >>
         metis_tac[]) >>
     rpt gen_tac >> strip_tac >>
     qpat_x_assum `access_ok _ _ _ _ _`
       (CONJUNCTS_THEN2 kall_tac (qspecl_then [`u`,`w`] mp_tac) o
         REWRITE_RULE [access_ok_def]) >>
     simp[Excl "extend_slots_narrow_lookup"] >> strip_tac >>
     `FLOOKUP G u = SOME (rlo,len) /\ FLOOKUP G w = SOME (rlo,len) /\
      b' = b /\ sz = n` by metis_tac[extend_slots_narrow_positive] >>
     qexistsl [`rlo`,`len`,`x`,`y`] >> simp[] >> decide_tac) >>
  rpt gen_tac >> strip_tac >> Cases_on `off+k <= lo` >> simp[] >>
  `lo < off+k` by decide_tac >> metis_tac[ADD_COMM]
QED

Theorem extend_slots_elements_last_block[local]:
  compile_copy_elements_to_slots cenv src dst elem cnt tr sa = ((),sb) ==>
  sa.cs_blocks <> sb.cs_blocks /\ sb.cs_current_insts = []
Proof
  strip_tac >> drule store_slots_elements_layout >>
  disch_then (qspec_then `ARB` strip_assume_tac) >>
  qpat_x_assum `new_block _ tail3 = _` (strip_assume_tac o MATCH_MP new_block_props) >>
  `tail3.cs_blocks = sd.cs_blocks` by
    metis_tac[emit_inst_extends,emit_op_extends,same_blocks_def] >>
  `LENGTH sa.cs_blocks <= LENGTH sd.cs_blocks` by
    (qpat_x_assum `ci_mono sa sc` mp_tac >> qpat_x_assum `ci_mono sc sd` mp_tac >>
     rw[ci_mono_def,cs_extends_def] >> simp[]) >>
  simp[] >> strip_tac >> fs[] >> decide_tac
QED

Theorem extend_slots_elements_relabel[local]:
  compile_copy_elements_to_slots cenv src dst elem cnt tr sa = ((),sb) /\
  LENGTH ids = LENGTH sa.cs_current_insts ==>
  compile_copy_elements_to_slots cenv src dst elem cnt tr
    (start_relabel L ids sa) = ((),start_swap sa L ids sb)
Proof
  `frag_start_oblivious (compile_copy_elements_to_slots cenv src dst elem cnt tr)` by
    (irule code_trace_start_oblivious >>
     mp_tac (cj 3 store_slots_trace_family) >>
     simp[code_trace_certified_def,code_trace_parametric_def] >> metis_tac[]) >>
  metis_tac[frag_start_oblivious_def]
QED

Theorem extend_slots_elements_observer[local]:
  compile_copy_elements_to_slots cenv src dst elem cnt tr sa = ((),sb) /\
  fn_has_code sa sb func ==>
  ?L ids id.
    cs_extends sa sb /\ sa.cs_blocks <> sb.cs_blocks /\ sb.cs_current_insts = [] /\
    frag_ops_free sa sb /\ LENGTH ids = LENGTH sa.cs_current_insts /\
    L <> sb.cs_current_bb /\ ~MEM L (MAP (\bb. bb.bb_label) (emitted_blocks sa sb)) /\
    EVERY (\i. ~MEM (Label L) i.inst_operands) (frag_code sa sb) /\
    EVERY (\i. MEM i.inst_opcode
      [ASSIGN;ADD;MUL;EQ;LT;ISZERO;SHR;MLOAD;JMP;JNZ;SSTORE;TSTORE;INVALID])
      (frag_code sa sb) /\
    compile_copy_elements_to_slots cenv src dst elem cnt tr
       (start_relabel L ids sa) = ((),start_swap sa L ids sb) /\
    fn_has_code (start_relabel L ids sa) (start_swap sa L ids sb)
       (frag_relabel_observer sa sb L ids func id) /\
    fn_inst_ids_distinct (frag_relabel_observer sa sb L ids func id)
Proof
  strip_tac >> drule extend_slots_elements_syntax >> strip_tac >>
  drule extend_slots_elements_last_block >> strip_tac >>
  drule_all frag_relabel_observer_exists >> strip_tac >>
  qexistsl [`L`,`ids`,`id`] >> simp[] >>
  irule extend_slots_elements_relabel >> simp[]
QED

Theorem extend_slots_load_not_revert[local]:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\ inst.inst_opcode = MLOAD ==>
  ~in_revert_forward fn s
Proof
  strip_tac >> simp[in_revert_forward_def,revert_forward_at_def,revert_forward_pair_def]
QED

Definition extend_slots_opcode_def[local]:
  extend_slots_opcode opc <=> MEM opc
    [ASSIGN;ADD;MUL;EQ;LT;ISZERO;SHR;MLOAD;JMP;JNZ;SSTORE;TSTORE;INVALID]
End

Definition extend_slots_replay_state_def[local]:
  extend_slots_replay_state L entry frontier s t <=>
    ?prev. t = s with <|vs_alloca_next := frontier;
      vs_current_bb := (if s.vs_current_bb = L then entry else s.vs_current_bb);
      vs_prev_bb := prev|>
End

Theorem extend_slots_replay_operands[local,simp]:
  eval_operand op (s with <|vs_prev_bb := prev;
    vs_current_bb := cur; vs_alloca_next := frontier|>) = eval_operand op s
Proof
  Cases_on `op` >> simp[eval_operand_def,lookup_var_def]
QED

Theorem extend_slots_replay_step[local]:
  extend_slots_opcode inst.inst_opcode /\ step_inst_base inst s = OK u ==>
  u.vs_allocas = s.vs_allocas /\ u.vs_fmp = s.vs_fmp /\
  u.vs_initial_fmp = s.vs_initial_fmp /\ u.vs_requests = s.vs_requests /\
  (if is_terminator inst.inst_opcode then
     ?lbl. u = jump_to lbl s /\ MEM (Label lbl) inst.inst_operands /\
       !frontier cur prev.
         step_inst_base inst (s with <|vs_alloca_next := frontier;
             vs_current_bb := cur; vs_prev_bb := prev|>) =
         OK (jump_to lbl (s with <|vs_alloca_next := frontier;
             vs_current_bb := cur; vs_prev_bb := prev|>))
   else u.vs_current_bb = s.vs_current_bb /\
     !frontier cur prev.
       step_inst_base inst (s with <|vs_alloca_next := frontier;
           vs_current_bb := cur; vs_prev_bb := prev|>) =
       OK (u with <|vs_alloca_next := frontier;
           vs_current_bb := cur; vs_prev_bb := prev|>))
Proof
  simp[extend_slots_opcode_def] >> strip_tac >>
  gvs[step_inst_base_opcode_eqs,is_terminator_def,exec_pure1_def,exec_pure2_def,
      exec_read1_def,exec_write2_def,eval_operands_def,AllCaseEqs()] >>
  rpt gen_tac >>
  simp[step_inst_base_opcode_eqs,exec_read1_def,exec_write2_def,eval_operand_def,
       lookup_var_def,update_var_def,sstore_def,tstore_def,jump_to_def,mload_def,
       venom_state_component_equality]
QED

Theorem extend_slots_replay_ranges[local]:
  extend_slots_opcode inst.inst_opcode /\ extend_slots_replay_state L entry frontier s t ==>
  source_memory_write_ranges inst t = [] /\
  source_memory_read_ranges inst t = source_memory_read_ranges inst s /\
  (source_memory_read_ranges inst s <> [] ==> inst.inst_opcode = MLOAD) /\
  taint_ok f tn inst t = taint_ok fn tn inst s
Proof
  simp[extend_slots_opcode_def,extend_slots_replay_state_def] >> strip_tac >>
  gvs[source_memory_read_ranges_def,source_memory_write_ranges_def,taint_ok_def]
QED

Theorem extend_slots_replay_guards[local]:
  extend_slots_opcode inst.inst_opcode /\
  extend_slots_replay_state L entry frontier s t /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\
  ptr_safe_step F D lo fuel ctx fn PG (extend_slots_narrow (rlo,len) b n G) tn inst s /\
  step_inst_base inst t = OK u /\ lo <= frontier /\
  ctx_has_dalloca ctx /\ w2n s.vs_initial_fmp <= b /\ b+n <= w2n s.vs_fmp /\
  (rlo:num) <= b /\ b+n <= rlo+len ==>
  mem_safe_step fuel ctx inst t /\ ptr_safe_step F D lo fuel ctx f PG G tn inst t
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `inst.inst_opcode <> INVOKE` by fs[extend_slots_opcode_def] >>
  `source_memory_write_ranges inst t = [] /\
   source_memory_read_ranges inst t = source_memory_read_ranges inst s /\
   (source_memory_read_ranges inst s <> [] ==> inst.inst_opcode = MLOAD) /\
   (taint_ok f tn inst t = taint_ok fn tn inst s)` by
    metis_tac[extend_slots_replay_ranges] >>
  `!op. eval_operand op t = eval_operand op s` by fs[extend_slots_replay_state_def] >>
  `(source_memory_read_ranges inst s <> [] ==> ~in_revert_forward fn s)` by
    metis_tac[extend_slots_load_not_revert] >>
  `access_ok lo (extend_slots_narrow (rlo,len) b n G) fn inst s` by
    fs[Once ptr_safe_step_def,ptr_inst_ok_def] >>
  `access_ok lo G f inst t /\
   (!off k. MEM (off,k) (source_memory_read_ranges inst s) /\ k <> 0 ==>
     off+k <= lo \/ b <= off /\ off+k <= b+n)` by
    metis_tac[extend_slots_access_region] >>
  conj_tac
  >- (simp[mem_safe_step_non_invoke] >>
      `inst_dload_in_section inst t /\ dalloca_no_wrap inst t /\
          memSafeRun$dalloca_size_bound inst t` by
        fs[extend_slots_opcode_def,inst_dload_in_section_def,dalloca_no_wrap_def,
            memSafeRunTheory.dalloca_size_bound_def] >>
      simp[] >> disj2_tac >>
      simp[inst_mem_below_frontiers_def,EVERY_MEM,pairTheory.FORALL_PROD] >> rpt strip_tac >>
      Cases_on `p_2 = 0` >> simp[] >>
      fs[extend_slots_replay_state_def] >>
      first_x_assum (qspecl_then [`p_1`,`p_2`] mp_tac) >> simp[] >> decide_tac) >>
  drule_all extend_slots_replay_step >> strip_tac >>
  simp[Once ptr_safe_step_def,ptr_inst_ok_def,step_inst_non_invoke] >>
  fs[Once ptr_safe_step_def,ptr_inst_ok_def,extend_slots_replay_state_def,
     allocas_from_def,allocas_below_fmp_def] >> metis_tac[]
QED

Theorem extend_slots_replay_ghost[local]:
  extend_slots_opcode inst.inst_opcode /\ extend_slots_replay_state L entry frontier s t /\
  step_inst_base inst s = OK u /\ step_inst_base inst t = OK v ==>
  step_prov PG (extend_slots_narrow r b n G) inst u =
    extend_slots_narrow r b n (step_prov PG G inst v) /\
  step_taint inst s u tn = step_taint inst t v tn
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `u.vs_allocas = s.vs_allocas /\ u.vs_fmp = s.vs_fmp /\
   v.vs_allocas = t.vs_allocas /\ v.vs_fmp = t.vs_fmp` by
    metis_tac[extend_slots_replay_step] >>
  `new_site_bytes s u = {} /\ new_site_bytes t v = {}` by
    simp[new_site_bytes_def,EXTENSION,TO_FLOOKUP] >>
  conj_tac
  >- (fs[extend_slots_opcode_def] >>
      gvs[step_prov_def,out_prov_def,extend_slots_narrow_first,extend_slots_narrow_set_prov,
          SRULE [] (Q.INST [`p` |-> `NONE`] (SPEC_ALL extend_slots_narrow_set_prov))]) >>
  fs[extend_slots_replay_state_def,extend_slots_opcode_def] >>
  gvs[step_taint_def,adopt_reset_def,mem_taint_def,step_writes_def,
      source_memory_write_ranges_def,range_bytes_def,imm_taint_def,LET_THM] >>
  simp[out_taint_def,written_taint_def,store_taint_def] >>
  rpt (CASE_TAC >> simp[])
QED

Theorem extend_slots_replay_prov_frame[local]:
  ~MEM x inst.inst_outputs ==>
  FLOOKUP (step_prov PG G inst u) x = FLOOKUP G x
Proof
  simp[step_prov_def,set_prov_def] >>
  Cases_on `inst.inst_outputs` >> Cases_on `out_prov PG G inst u` >>
  simp[FLOOKUP_DRESTRICT,FLOOKUP_UPDATE] >>
  Cases_on `t` >> simp[FLOOKUP_DRESTRICT,FLOOKUP_UPDATE]
QED

Theorem extend_slots_replay_phi_zero[local]:
  phi_prefix_length bb.bb_instructions = 0 /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
  eval_phis s bb.bb_instructions = OK s /\
  entry_prov fn s G = G /\ entry_taint_vars fn s tn = tn
Proof
  strip_tac >>
  Cases_on `bb.bb_instructions` >>
  gvs[eval_phis_def,phi_prefix_length_def,entry_prov_def,entry_taint_vars_def,
      phis_prov_def,phis_taint_def,AllCaseEqs()]
QED

Theorem extend_slots_replay_edge_intro[local]:
  extend_slots_opcode inst.inst_opcode /\ ~s.vs_halted /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\
  step_inst_base inst s = OK middle /\
  mem_safe_step fuel ctx inst s /\ ptr_safe_step F D lo fuel ctx fn PG G tn inst s /\
  ((~is_terminator inst.inst_opcode /\ ~middle.vs_halted /\
    out = (OK (middle with vs_inst_idx := SUC s.vs_inst_idx),
           step_prov PG G inst middle,step_taint inst s middle tn)) \/
   (?lbl. is_terminator inst.inst_opcode /\ middle = jump_to lbl s /\
     out = (OK middle,G,tn))) ==>
  gas_origin_ptr_edge F (D,lo,explicit,ctx,fn,PG) (s,G,tn) [] out
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `inst.inst_opcode <> INVOKE /\ inst.inst_opcode <> GAS` by fs[extend_slots_opcode_def] >>
  `step_inst fuel ctx inst s = OK middle` by simp[step_inst_non_invoke] >>
  `gas_events_step fuel ctx fn.fn_name inst s = []` by simp[gas_events_step_def] >>
  `gas_count_step fuel ctx inst s = 0` by metis_tac[cj 1 gas_events_length,LENGTH] >>
  qpat_x_assum `_ \/ (?lbl. _)` strip_assume_tac >>
  gvs[gas_origin_ptr_edge_def,gas_origin_edge_def,gas_path_ptr_edge_def] >>
  conj_tac >> qexists_tac `fuel` >>
  simp[(SIMP_RULE (srw_ss()) [] (Q.INST [`retaint` |-> `F`] ghost_step_non_invoke))] >> metis_tac[]
QED

Theorem extend_slots_replay_offcut[local]:
  lookup_block s.vs_current_bb (frag_relabel_observer sa sb L ids fn id).fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\ step_inst fuel ctx inst s = OK mid ==>
  (s.vs_current_bb,s.vs_inst_idx) <> frag_observer_cut sb
Proof
  simp[frag_observer_cut_def] >> strip_tac >> CCONTR_TAC >>
  gvs[frag_relabel_observer_cut,frag_observer_cut_instruction] >>
  fs[mk_inst_def,step_inst_non_invoke,step_inst_base_opcode_eqs]
QED

Theorem extend_slots_elements_writes_frame[local]:
  compile_copy_elements_to_slots cenv src dst elem cnt tr sa = ((),sb) /\
  MEM inst (frag_code sa sb) /\ not_fresh_at sa x ==>
  ~MEM x inst.inst_outputs
Proof
  mp_tac (cj 3 store_slots_fresh_writes_family) >>
  simp[abi_decode_fresh_writes_def,not_fresh_at_def] >> metis_tac[]
QED

Definition extend_slots_replay_code_def[local]:
  extend_slots_replay_code sa sb L ids fn <=>
    cs_extends sa sb /\ sa.cs_blocks <> sb.cs_blocks /\ fn_has_code sa sb fn /\
    frag_ops_free sa sb /\ LENGTH ids = LENGTH sa.cs_current_insts /\
    L <> sb.cs_current_bb /\ ~MEM L (MAP (\bb. bb.bb_label) (emitted_blocks sa sb)) /\
    (!inst. MEM inst (frag_code sa sb) ==> extend_slots_opcode inst.inst_opcode /\
        ~MEM (Label L) inst.inst_operands)
End

Theorem extend_slots_replay_edge[local]:
  extend_slots_replay_code sa sb L ids fn /\
  (s.vs_current_bb = L ==> LENGTH sa.cs_current_insts <= s.vs_inst_idx) /\
  extend_slots_replay_state L sa.cs_current_bb frontier s t /\
  lo <= frontier /\ ctx_has_dalloca ctx /\
  w2n s.vs_initial_fmp <= b /\ b+n <= w2n s.vs_fmp /\
  (rlo:num) <= b /\ b+n <= rlo+len /\
  gas_origin_ptr_edge F (D,lo,explicit,ctx,frag_relabel_observer sa sb L ids fn id,PG)
    (s,extend_slots_narrow (rlo,len) b n G,tn) [] (OK u,H,un) ==>
  ?v J.
    gas_origin_ptr_edge F (D,lo,explicit,ctx,fn,PG) (t,G,tn) [] (OK v,J,un) /\
    extend_slots_replay_state L sa.cs_current_bb frontier u v /\
    H = extend_slots_narrow (rlo,len) b n J /\
    u.vs_initial_fmp = s.vs_initial_fmp /\ u.vs_fmp = s.vs_fmp /\
    v.vs_requests = t.vs_requests /\
    (u.vs_current_bb = L ==> LENGTH sa.cs_current_insts <= u.vs_inst_idx) /\
    (!x. (!inst. MEM inst (frag_code sa sb) ==> ~MEM x inst.inst_outputs) ==>
      FLOOKUP J x = FLOOKUP G x) /\
    (?bb i. lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
      get_instruction bb t.vs_inst_idx = SOME i /\ extend_slots_opcode i.inst_opcode)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule gas_origin_ptr_edge_common_fuel >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (qx_choose_then `fuel` (qx_choose_then `bb` (qx_choose_then `inst`
      (qx_choose_then `middle` (REPEAT_TCL CONJUNCTS_THEN assume_tac)))))) >>
  `?mid. middle = OK mid` by
    (qpat_x_assum `(?t. _ /\ ~is_terminator _ /\ _) \/ _` mp_tac >>
     simp[exit_result_def] >> metis_tac[]) >>
  qpat_x_assum `middle = OK mid` SUBST_ALL_TAC >>
  `((s.vs_current_bb,s.vs_inst_idx) <> frag_observer_cut sb)` by
    metis_tac[extend_slots_replay_offcut] >>
  qpat_x_assum `extend_slots_replay_code _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [extend_slots_replay_code_def]) >>
  drule_all frag_relabel_code_provenance >> strip_tac >>
  `extend_slots_opcode inst.inst_opcode /\ inst.inst_opcode <> INVOKE` by
    (conj_asm1_tac >- metis_tac[] >> fs[extend_slots_opcode_def]) >>
  drule_all frag_relabel_instruction_agrees >> strip_tac >>
  `step_inst_base inst s = OK mid` by fs[step_inst_non_invoke] >>
  drule_all extend_slots_replay_step >> strip_tac >>
  qpat_x_assum `revert_forward_at _ _ \/ _` kall_tac >>
  qpat_x_assum `[] = MAP _ _` kall_tac >>
  Cases_on `is_terminator inst.inst_opcode`
  >- suspend "jump" >> suspend "ordinary"
QED

Resume extend_slots_replay_edge[jump]:
  `?lbl. mid = jump_to lbl s /\ MEM (Label lbl) inst.inst_operands /\
    !frontier cur prev.
      step_inst_base inst
        (s with <|vs_alloca_next := frontier; vs_current_bb := cur; vs_prev_bb := prev|>) =
      OK (jump_to lbl
        (s with <|vs_alloca_next := frontier; vs_current_bb := cur; vs_prev_bb := prev|>))` by
    (qpat_x_assum `if is_terminator _ then _ else _` mp_tac >> simp[]) >>
  `lbl <> L` by metis_tac[] >>
  `mid.vs_current_bb <> L` by
    (qpat_assum `mid = jump_to lbl s` (fn th => simp[th,jump_to_def])) >>
  `u = mid /\ H = extend_slots_narrow (rlo,len) b n G /\ un = tn` by
    (qpat_x_assum `(?t. _ /\ ~is_terminator _ /\ _) \/ _` mp_tac >>
     simp[exit_result_def] >> strip_tac >> simp[] >>
     `phi_prefix_length target.bb_instructions = 0` by
       (qpat_assum `lookup_block (jump_to _ _).vs_current_bb _ = SOME target`
          (assume_tac o SRULE [jump_to_def]) >>
        drule_all frag_relabel_target_phis_raw >> strip_tac >>
        simp[phi_prefix_length_def,mk_inst_def]) >>
     drule_all extend_slots_replay_phi_zero >> simp[jump_to_def]) >>
  `step_inst_base inst t = OK (jump_to lbl t)` by
    fs[extend_slots_replay_state_def] >>
  drule_all extend_slots_replay_guards >> strip_tac >>
  qexistsl [`jump_to lbl t`,`G`] >>
  `lookup_block t.vs_current_bb fn.fn_blocks = SOME original /\
   get_instruction original t.vs_inst_idx = SOME inst /\ ~t.vs_halted` by
    fs[extend_slots_replay_state_def] >>
  simp[] >> conj_tac >- (irule extend_slots_replay_edge_intro >> metis_tac[]) >>
  `extend_slots_replay_state L sa.cs_current_bb frontier (jump_to lbl s) (jump_to lbl t)` by
    (qpat_assum `extend_slots_replay_state _ _ _ _ t`
      (strip_assume_tac o REWRITE_RULE [extend_slots_replay_state_def]) >>
     qpat_assum `t = _` (fn th => simp[th,extend_slots_replay_state_def,jump_to_def,
                                        venom_state_component_equality])) >>
  simp[jump_to_def] >> qexists_tac `inst` >> simp[]
QED

Resume extend_slots_replay_edge[ordinary]:
  fs[exit_result_def] >>
  `?m. step_inst_base inst t = OK m /\ ~m.vs_halted /\
      extend_slots_replay_state L sa.cs_current_bb frontier mid m` by
     (fs[extend_slots_replay_state_def] >> qexists_tac `prev` >> simp[]) >>
  `mem_safe_step fuel ctx inst t /\ ptr_safe_step F D lo fuel ctx fn PG G tn inst t` by
    metis_tac[extend_slots_replay_guards,ADD_COMM] >>
  `step_prov PG (extend_slots_narrow (rlo,len) b n G) inst mid =
    extend_slots_narrow (rlo,len) b n (step_prov PG G inst m) /\
    step_taint inst s mid tn = step_taint inst t m tn` by
    metis_tac[extend_slots_replay_ghost] >>
  `m.vs_requests = t.vs_requests` by
    (drule_all extend_slots_replay_step >> simp[]) >>
  qexistsl [`m with vs_inst_idx := SUC s.vs_inst_idx`,`step_prov PG G inst m`] >>
  `lookup_block t.vs_current_bb fn.fn_blocks = SOME original /\
   get_instruction original t.vs_inst_idx = SOME inst /\ ~t.vs_halted /\
   s.vs_inst_idx = t.vs_inst_idx` by fs[extend_slots_replay_state_def] >>
  `H = extend_slots_narrow (rlo,len) b n (step_prov PG G inst m) /\
   un = step_taint inst t m tn` by
    metis_tac[(SIMP_RULE (srw_ss()) [] (Q.INST [`retaint` |-> `F`] ghost_step_non_invoke)),pairTheory.PAIR_EQ] >>
  simp[] >>
  conj_tac >- (irule extend_slots_replay_edge_intro >> simp[] >> metis_tac[]) >>
  conj_tac >-
    (qpat_x_assum `extend_slots_replay_state _ _ _ mid m` mp_tac >>
     simp[extend_slots_replay_state_def,venom_state_component_equality]) >>
  conj_tac >- (metis_tac [ADD_CLAUSES, ZERO_LESS_EQ, LESS_EQ_TRANS, ADD_MONO_LESS_EQ]) >>
  rpt strip_tac >> irule extend_slots_replay_prov_frame >> metis_tac[]
QED

Finalise extend_slots_replay_edge[local]

Triviality extend_slots_readonly_or_store:
  extend_slots_opcode i.inst_opcode /\
  lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb t.vs_inst_idx = SOME i /\
  gas_origin_ptr_edge F (D,lo,explicit,ctx,fn,PG) (t,G,tn) [] (OK u,J,un) ==>
  (!D'. gas_origin_ptr_edge F (D',lo,explicit,ctx,fn,PG)
      (t with vs_call_ctx := (t.vs_call_ctx with cc_static := T),G,tn) []
      (OK (u with vs_call_ctx := (u.vs_call_ctx with cc_static := T)),J,un)) \/
  (?bad Gb tb. bad.vs_call_ctx.cc_static /\
   bad.vs_requests = t.vs_requests /\
   (MEM fn ctx.ctx_functions ==>
     static_write_result_ok ctx (INR (Error (RuntimeError "write in static context")) : unit + exception)
       (Abort ExHalt_abort bad)) /\
        !D'. gas_origin_ptr_path F (D',lo,explicit,ctx,fn,PG)
      (t with vs_call_ctx := (t.vs_call_ctx with cc_static := T),G,tn) []
      (Abort ExHalt_abort bad,Gb,tb))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `MEM i.inst_opcode [ASSIGN;ADD;MUL;EQ;LT;ISZERO;SHR;MLOAD;JMP;JNZ]`
  >- (disj1_tac >> gen_tac >> drule_all store_slots_readonly_edge_horizon >>
      disch_then (qspec_then `D'` assume_tac) >>
      irule store_slots_readonly_edge_static >> metis_tac[]) >>
  `i.inst_opcode = SSTORE \/ i.inst_opcode = TSTORE \/ i.inst_opcode = INVALID` by
    (fs[extend_slots_opcode_def] >> metis_tac[]) >>
  `i.inst_opcode <> INVALID` by
    (strip_tac >> drule gas_origin_ptr_edge_common_fuel >>
     disch_then (CONJUNCTS_THEN2 assume_tac
       (REPEAT_TCL CHOOSE_THEN (REPEAT_TCL CONJUNCTS_THEN assume_tac))) >>
     gnvs[step_inst_non_invoke,step_inst_base_opcode_eqs,exit_result_def]) >>
  `i.inst_opcode = if i.inst_opcode = TSTORE then TSTORE else SSTORE` by metis_tac[] >>
  drule_all store_slots_fetched_static >> strip_tac >>
  qabbrev_tac `reached = t with vs_call_ctx := (t.vs_call_ctx with cc_static := T)` >>
  `MEM fn ctx.ctx_functions ==>
    static_write_result_ok ctx (INR (Error (RuntimeError "write in static context")) : unit + exception)
      (Abort ExHalt_abort (halt_state (set_returndata [] reached)))` by
    (disch_tac >>
     irule augAssignFullStoreTheory.storage_static_result_ok_at_cursor >>
     qexistsl_tac [`bb`, `fn`, `i`, `i.inst_opcode = TSTORE`] >>
     simp[Abbr `reached`]) >>
  disj2_tac >>
  qexistsl_tac [`halt_state (set_returndata [] reached)`,`G`,`tn`] >>
  rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[Abbr `reached`,halt_state_def,set_returndata_def])
QED

Theorem extend_slots_replay_path[local]:
  extend_slots_replay_code sa sb L ids fn /\
  lo <= frontier /\ ctx_has_dalloca ctx /\ (rlo:num) <= b /\ b+n <= rlo+len ==>
  !cx st marks out. gas_origin_ptr_path F cx st marks out ==>
   !s t G tn u H un.
    cx = (D,lo,explicit,ctx,frag_relabel_observer sa sb L ids fn id,PG) /\
    st = (s,extend_slots_narrow (rlo,len) b n G,tn) /\ marks = [] /\ out = (OK u,H,un) /\
    (s.vs_current_bb = L ==> LENGTH sa.cs_current_insts <= s.vs_inst_idx) /\
    extend_slots_replay_state L sa.cs_current_bb frontier s t /\
    w2n s.vs_initial_fmp <= b /\ b+n <= w2n s.vs_fmp ==>
    ?v J. gas_origin_ptr_path F (D,lo,explicit,ctx,fn,PG) (t,G,tn) [] (OK v,J,un) /\
     extend_slots_replay_state L sa.cs_current_bb frontier u v /\
     H = extend_slots_narrow (rlo,len) b n J /\
     (!x. (!inst. MEM inst (frag_code sa sb) ==> ~MEM x inst.inst_outputs) ==>
       FLOOKUP J x = FLOOKUP G x) /\
     ((!D'. gas_origin_ptr_path F (D',lo,explicit,ctx,fn,PG)
        (t with vs_call_ctx := (t.vs_call_ctx with cc_static := T),G,tn) []
        (OK (v with vs_call_ctx := (v.vs_call_ctx with cc_static := T)),J,un)) \/
      (?bad Gb tb. bad.vs_call_ctx.cc_static /\
       bad.vs_requests = t.vs_requests /\
       (MEM fn ctx.ctx_functions ==>
         static_write_result_ok ctx (INR (Error (RuntimeError "write in static context")) : unit + exception)
           (Abort ExHalt_abort bad)) /\
        !D'. gas_origin_ptr_path F (D',lo,explicit,ctx,fn,PG)
        (t with vs_call_ctx := (t.vs_call_ctx with cc_static := T),G,tn) []
        (Abort ExHalt_abort bad,Gb,tb)))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  ho_match_mp_tac gas_origin_ptr_path_ind >> rpt conj_tac >>
  rpt gen_tac >> simp[] >> rpt strip_tac >> gvs[exit_result_def]
  >- (qexistsl [`t`,`G'`] >> simp[] >>
      (conj_tac >- (irule (cj 1 gas_origin_ptr_path_rules) >> fs[extend_slots_replay_state_def])) >>
      disj1_tac >> gen_tac >> irule (cj 1 gas_origin_ptr_path_rules) >>
      fs[extend_slots_replay_state_def]) >>
  rename1 `gas_origin_ptr_edge F _ (s,extend_slots_narrow _ _ _ orig,_) [] _` >>
  rename1 `gas_origin_ptr_edge F _ _ [] (OK mid,_,middle_taint)` >>
  `b+n <= rlo+len` by decide_tac >>
  drule_all extend_slots_replay_edge >>
  disch_then (qx_choose_then `m` (qx_choose_then `Jmid` strip_assume_tac)) >>
  qpat_x_assum `!a g. _ ==> ?v j. _` (qspecl_then [`m`,`Jmid`] mp_tac) >>
  simp[] >> disch_then (qx_choosel_then [`v`,`J`] (map_every assume_tac o CONJUNCTS)) >>
  qexistsl [`v`,`J`] >> simp[] >>
  conj_tac >- metis_tac[cj 2 gas_origin_ptr_path_rules,APPEND] >>
  drule_all extend_slots_readonly_or_store >> strip_tac
  >- (qpat_x_assum `(!D'. gas_origin_ptr_path F _ (m with vs_call_ctx := _,_,_) [] _) \/ _`
        strip_assume_tac
      >- (disj1_tac >> gen_tac >> metis_tac[cj 2 gas_origin_ptr_path_rules,APPEND]) >>
      disj2_tac >> qexistsl_tac [`bad`,`Gb`,`tb`] >>
      rpt (conj_tac >- (first_assum ACCEPT_TAC ORELSE simp[])) >>
      gen_tac >> metis_tac[cj 2 gas_origin_ptr_path_rules,APPEND]) >>
  disj2_tac >> metis_tac[]
QED

Theorem extend_slots_replay_success[local]:
  extend_slots_replay_code sa sb L ids fn /\
  lo <= frontier /\ ctx_has_dalloca ctx /\ (rlo:num) <= b /\ b+n <= rlo+len /\
  gas_origin_ptr_path F (D,lo,explicit,ctx,frag_relabel_observer sa sb L ids fn id,PG)
    (s,extend_slots_narrow (rlo,len) b n G,tn) [] (OK u,H,un) /\
  (s.vs_current_bb = L ==> LENGTH sa.cs_current_insts <= s.vs_inst_idx) /\
  extend_slots_replay_state L sa.cs_current_bb frontier s t /\
  w2n s.vs_initial_fmp <= b /\ b+n <= w2n s.vs_fmp ==>
  ?v J. gas_origin_ptr_path F (D,lo,explicit,ctx,fn,PG) (t,G,tn) [] (OK v,J,un) /\
    extend_slots_replay_state L sa.cs_current_bb frontier u v /\
    H = extend_slots_narrow (rlo,len) b n J /\
    (!x. (!inst. MEM inst (frag_code sa sb) ==> ~MEM x inst.inst_outputs) ==>
      FLOOKUP J x = FLOOKUP G x) /\
     ((!D'. gas_origin_ptr_path F (D',lo,explicit,ctx,fn,PG)
        (t with vs_call_ctx := (t.vs_call_ctx with cc_static := T),G,tn) []
        (OK (v with vs_call_ctx := (v.vs_call_ctx with cc_static := T)),J,un)) \/
      (?bad Gb tb. bad.vs_call_ctx.cc_static /\
       bad.vs_requests = t.vs_requests /\
       (MEM fn ctx.ctx_functions ==>
         static_write_result_ok ctx (INR (Error (RuntimeError "write in static context")) : unit + exception)
           (Abort ExHalt_abort bad)) /\
        !D'. gas_origin_ptr_path F (D',lo,explicit,ctx,fn,PG)
        (t with vs_call_ctx := (t.vs_call_ctx with cc_static := T),G,tn) []
        (Abort ExHalt_abort bad,Gb,tb)))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac extend_slots_replay_path >> simp[] >>
  disch_then (drule_then irule) >> simp[]
QED

(* Discharge the higher-order assumptions of the existing Elements proof. *)
val (elements_params,elements_child_imp) = boolSyntax.strip_forall
  (boolSyntax.rand (concl compile_copy_elements_to_slots_origin_ptr_path_conditional));
val elements_static_contract =
  boolSyntax.list_mk_forall (elements_params, boolSyntax.rand elements_child_imp);

Theorem extend_slots_elements_static[local]:
  ^elements_static_contract
Proof
  ntac 4 gen_tac >>
  mp_tac compile_copy_elements_to_slots_origin_ptr_path_conditional >>
  (impl_tac >- (conj_tac
    >- (rpt gen_tac >> strip_tac >> drule_all store_slots_addresses_origin_ptr_path >> simp[]) >>
    rpt gen_tac >> strip_tac >> irule store_slots_taint_fold_mono >> simp[])) >>
  disch_then (qspecl_then [`cenv`,`tenv`,`elem`,`etv`] mp_tac) >>
  (impl_tac >- (rpt gen_tac >> strip_tac >>
    match_mp_tac (Q.SPECL [`cenv`,`tenv`,`elem`] compile_store_slots_origin_ptr_path) >>
    simp[] >> metis_tac[])) >> simp[]
QED

Theorem extend_slots_store_update[local]:
  (if tr then tstore else sstore) k w
    (s with <|vs_current_bb := L; vs_alloca_next := frontier|>) =
  (if tr then tstore else sstore) k w s with
    <|vs_current_bb := L; vs_alloca_next := frontier|>
Proof
  Cases_on `tr` >> simp[sstore_def,tstore_def,venom_state_component_equality]
QED

Theorem extend_slots_fold_update[local]:
  FOLDL (\u j. (if tr then tstore else sstore) (key j) (word j) u)
      (s with <|vs_current_bb := L; vs_alloca_next := frontier|>) ks =
  FOLDL (\u j. (if tr then tstore else sstore) (key j) (word j) u) s ks
      with <|vs_current_bb := L; vs_alloca_next := frontier|>
Proof
  qid_spec_tac `s` >> Induct_on `ks` >> simp[extend_slots_store_update]
QED

Theorem extend_slots_fold_fields[local]:
  (FOLDL (\u j. (if tr then tstore else sstore) (key j) (word j) u) s ks).vs_alloca_next =
    s.vs_alloca_next /\
  (FOLDL (\u j. (if tr then tstore else sstore) (key j) (word j) u) s ks).vs_current_bb =
    s.vs_current_bb
Proof
  qid_spec_tac `s` >> Induct_on `ks` >> simp[] >>
  Cases_on `tr` >> simp[] >> rw[sstore_def,tstore_def]
QED

Theorem extend_slots_normalize_replay[local]:
  extend_slots_replay_state L start s.vs_alloca_next u v /\
  store_copy_normalize (s with <|vs_current_bb := L; vs_alloca_next := frontier|>) u =
    FOLDL (\q j. (if tr then tstore else sstore) (dw+n2w j)
      (mload (b+32*j) s) q) (s with <|vs_current_bb := L; vs_alloca_next := frontier|>) ks ==>
  store_copy_normalize s v =
    FOLDL (\q j. (if tr then tstore else sstore) (dw+n2w j) (mload (b+32*j) s) q) s ks
Proof
  simp[store_copy_normalize_def,extend_slots_fold_update,extend_slots_replay_state_def] >>
  strip_tac >> simp[venom_state_component_equality] >>
  fs[venom_state_component_equality,extend_slots_fold_fields]
QED

Theorem extend_slots_observer_eval[local,simp]:
  eval_operand op (s with <|vs_current_bb := L; vs_alloca_next := frontier|>) =
    eval_operand op s
Proof
  Cases_on `op` >> simp[eval_operand_def,lookup_var_def]
QED

Theorem extend_slots_choose_window[local]:
  eval_operand src s = SOME sw /\
  (sz <> 0 ==> ?x. src = Var x /\ ptr_covers G tn x s (N*sz)) ==>
  ?rlo len. rlo <= w2n sw /\ w2n sw+N*sz <= rlo+len /\
    !L frontier. sz <> 0 ==> ?x. src = Var x /\
      ptr_covers (extend_slots_narrow (rlo,len) (w2n sw) (N*sz) G) tn x
        (s with <|vs_current_bb := L; vs_alloca_next := frontier|>) (N*sz)
Proof
  strip_tac >> Cases_on `sz = 0`
  >- (qexistsl [`w2n sw`,`0`] >> simp[]) >>
  qpat_x_assum `_ ==> ?x. _` mp_tac >> simp[] >>
  simp[ptr_covers_def,eval_operand_def,lookup_var_def] >>
  strip_tac >> gvs[eval_operand_def,lookup_var_def] >>
  qexistsl [`b`,`sz'`] >> simp[]
QED

Theorem extend_slots_mload_observer[local,simp]:
  mload a (s with <|vs_current_bb := L; vs_alloca_next := frontier|>) = mload a s
Proof
  simp[mload_def]
QED

Theorem extend_slots_observer_allocas[local,simp]:
  (allocas_below_fmp (s with <|vs_current_bb := L; vs_alloca_next := frontier|>) <=>
    allocas_below_fmp s) /\
  (allocas_from lo (s with <|vs_current_bb := L; vs_alloca_next := frontier|>) <=>
    allocas_from lo s)
Proof
  simp[allocas_below_fmp_def,allocas_from_def]
QED

Theorem extend_slots_relabel_fields[local,simp]:
  (start_relabel L ids sa).cs_current_bb = L /\
  LENGTH (start_relabel L ids sa).cs_current_insts = LENGTH ids /\
  (not_fresh_at (start_relabel L ids sa) x <=> not_fresh_at sa x)
Proof
  simp[start_relabel_def,not_fresh_at_def]
QED

Theorem extend_slots_elements_live_path:
    acyclic_struct_metadata cenv.ce_struct_fields /\
    sfields_tenv_consistent cenv.ce_struct_fields tenv /\
    (!name fields. FLOOKUP cenv.ce_struct_fields name = SOME fields ==>
      ALL_DISTINCT (MAP FST fields) /\
      EVERY (\(fname,fty,sz). !rt. evaluate_type tenv fty = SOME rt ==>
        sz = type_memory_size rt) fields) /\
    evaluate_type tenv elem = SOME etv /\
    type_memory_bytes cenv elem = type_memory_size etv /\
    compile_copy_elements_to_slots cenv src slot elem cnt tr sa = ((),sb) /\
    (!i. i < N ==> value_has_type etv (el i) /\
      IS_SOME (encode_value etv (el i)) /\
      (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
        val_in_memory etv (el i) (w2n sw+i*type_memory_size etv) mem)) /\
    (!x. src = Var x \/ slot = Var x \/ cnt = Var x ==> not_fresh_at sa x) /\
    eval_operand src s = SOME sw /\ eval_operand slot s = SOME dw /\
    eval_operand cnt s = SOME (n2w N) /\
    op_taint tn src = {} /\ op_taint tn slot = {} /\ op_taint tn cnt = {} /\
    op_prov G cnt = NONE /\ N < dimword(:256) /\
    w2n sw + N*type_memory_size etv < dimword(:256) /\
    w2n dw + N*type_slot_size etv <= dimword(:256) /\
    (type_memory_size etv <> 0 ==>
      ?x. src = Var x /\ ptr_covers G tn x s (N*type_memory_size etv)) /\
    ctx_has_dalloca ctx /\ w2n s.vs_initial_fmp <= w2n sw /\
    w2n sw + N*type_memory_size etv <= w2n s.vs_fmp /\
    fn_has_code sa sb func /\ fn_inst_ids_distinct func /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ allocas_from lo s /\ lo <= s.vs_alloca_next /\
    ~s.vs_call_ctx.cc_static /\ ~s.vs_halted /\
    s.vs_current_bb = sa.cs_current_bb /\
    s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
    ?t ks Gf tnf.
      (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
        (s,G,tn) [] (OK t,Gf,tnf)) /\
      store_copy_normalize s t =
        FOLDL (\q j. (if tr then tstore else sstore) (dw+n2w j)
          (mload (w2n sw+32*j) s) q) s ks /\
      (!k. MEM k ks <=> ?i writes j. i < N /\
        encode_value etv (el i) = SOME writes /\ MEM j (MAP FST writes) /\
        k = i*type_slot_size etv+j) /\
      (!x. not_fresh_at sa x ==>
        lookup_var x t = lookup_var x s /\
        FLOOKUP Gf x = FLOOKUP G x /\
        op_taint tnf (Var x) = op_taint tn (Var x)) /\
      tnf.t_mem = tn.t_mem /\ tnf.t_imm = tn.t_imm /\
      (if tr then tnf.t_stor = tn.t_stor else tnf.t_trans = tn.t_trans) /\
      (if tr then tnf.t_trans else tnf.t_stor) SUBSET
        FOLDL (\X j. key_update X (dw+n2w j)
          (mem_word_taint tn.t_mem (w2n sw+32*j)))
          (if tr then tn.t_trans else tn.t_stor) ks /\
      t.vs_memory = s.vs_memory /\ t.vs_allocas = s.vs_allocas /\
      t.vs_alloca_next = s.vs_alloca_next /\
      t.vs_labels = s.vs_labels /\ t.vs_call_ctx = s.vs_call_ctx /\
      ~t.vs_halted /\ t.vs_current_bb = sb.cs_current_bb /\
      t.vs_inst_idx = LENGTH sb.cs_current_insts /\
      ((!D'. gas_origin_ptr_path F (D',lo,explicit,ctx,func,PG)
         (s with vs_call_ctx := (s.vs_call_ctx with cc_static := T),G,tn) []
         (OK (t with vs_call_ctx := (t.vs_call_ctx with cc_static := T)),Gf,tnf)) \/
       (?bad Gb tb. bad.vs_call_ctx.cc_static /\
        bad.vs_requests = s.vs_requests /\
        (MEM func ctx.ctx_functions ==>
          static_write_result_ok ctx (INR (Error (RuntimeError "write in static context")) : unit + exception)
            (Abort ExHalt_abort bad)) /\
        !D'. gas_origin_ptr_path F (D',lo,explicit,ctx,func,PG)
         (s with vs_call_ctx := (s.vs_call_ctx with cc_static := T),G,tn) []
         (Abort ExHalt_abort bad,Gb,tb)))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all extend_slots_elements_observer >>
  disch_then (qx_choose_then `L` (qx_choose_then `ids` (qx_choose_then `id` strip_assume_tac))) >>
  drule_all extend_slots_choose_window >>
  disch_then (qx_choose_then `rlo` (qx_choose_then `len` strip_assume_tac)) >>
  qabbrev_tac `frontier = MAX s.vs_alloca_next (w2n s.vs_fmp)` >>
  qabbrev_tac `s0 = s with <|vs_current_bb := L; vs_alloca_next := frontier|>` >>
  qabbrev_tac `G0 = extend_slots_narrow (rlo,len) (w2n sw) (N*type_memory_size etv) G` >>
  qabbrev_tac `observer = frag_relabel_observer sa sb L ids func id` >>
  `?u ks H un.
      (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,observer,PG) (s0,G0,tn) [] (OK u,H,un)) /\
      store_copy_normalize s0 u =
        FOLDL (\q j. (if tr then tstore else sstore) (dw+n2w j) (mload (w2n sw+32*j) s0) q) s0 ks /\
      (!k. MEM k ks <=> ?i writes j. i < N /\ encode_value etv (el i) = SOME writes /\
        MEM j (MAP FST writes) /\ k = i*type_slot_size etv+j) /\
      (!x. not_fresh_at (start_relabel L ids sa) x ==>
        lookup_var x u = lookup_var x s0 /\ FLOOKUP H x = FLOOKUP G0 x /\
        op_taint un (Var x) = op_taint tn (Var x)) /\
      un.t_mem = tn.t_mem /\ un.t_imm = tn.t_imm /\
      (if tr then un.t_stor = tn.t_stor else un.t_trans = tn.t_trans) /\
      (if tr then un.t_trans else un.t_stor) SUBSET
        FOLDL (\X j. key_update X (dw+n2w j) (mem_word_taint tn.t_mem (w2n sw+32*j)))
          (if tr then tn.t_trans else tn.t_stor) ks /\
      u.vs_memory = s0.vs_memory /\ u.vs_allocas = s0.vs_allocas /\
      u.vs_alloca_next = s0.vs_alloca_next /\ u.vs_labels = s0.vs_labels /\ u.vs_call_ctx = s0.vs_call_ctx /\
      ~u.vs_halted /\ u.vs_current_bb = (start_swap sa L ids sb).cs_current_bb /\
      u.vs_inst_idx = LENGTH (start_swap sa L ids sb).cs_current_insts` by
    (irule extend_slots_elements_static >>
     simp[Abbr `s0`, Abbr `frontier`, MAX_LE] >>
     qexistsl [`cenv`,`cnt`,`elem`,`slot`,`src`,`tenv`] >>
     simp[] >>
     conj_tac >- (qpat_assum `!x. src = Var x \/ _ ==> _` ACCEPT_TAC) >>
     conj_tac >- simp[Abbr `G0`,extend_slots_narrow_prov] >>
     (bossLib.gvs [])) >>
  `extend_slots_replay_code sa sb L ids func` by
    (simp[extend_slots_replay_code_def] >>
     fs[EVERY_MEM,extend_slots_opcode_def] >> metis_tac[]) >>
  `extend_slots_replay_state L sa.cs_current_bb s.vs_alloca_next s0 s` by
    (simp[Abbr `s0`,extend_slots_replay_state_def] >> qexists_tac `s.vs_prev_bb` >>
     simp[venom_state_component_equality]) >>
  qabbrev_tac `d0 = <|d_stor := K (K {}); d_trans := K (K {}); d_imm := K {}; d_ret := K {}|>` >>
  qpat_assum `!D. gas_origin_ptr_path F (D,_,_,_,_,_) _ [] _`
    (qspec_then `d0` assume_tac) >>
  qsuff_tac
    `?t J. gas_origin_ptr_path F (d0,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,J,un) /\
     extend_slots_replay_state L sa.cs_current_bb s.vs_alloca_next u t /\
     H = extend_slots_narrow (rlo,len) (w2n sw) (N*type_memory_size etv) J /\
     (!x. (!inst. MEM inst (frag_code sa sb) ==> ~MEM x inst.inst_outputs) ==>
       FLOOKUP J x = FLOOKUP G x) /\
      ((!D'. gas_origin_ptr_path F (D',lo,explicit,ctx,func,PG)
         (s with vs_call_ctx := (s.vs_call_ctx with cc_static := T),G,tn) []
         (OK (t with vs_call_ctx := (t.vs_call_ctx with cc_static := T)),J,un)) \/
       (?bad Gb tb. bad.vs_call_ctx.cc_static /\
        bad.vs_requests = s.vs_requests /\
        (MEM func ctx.ctx_functions ==>
          static_write_result_ok ctx (INR (Error (RuntimeError "write in static context")) : unit + exception)
            (Abort ExHalt_abort bad)) /\
        !D'. gas_origin_ptr_path F (D',lo,explicit,ctx,func,PG)
         (s with vs_call_ctx := (s.vs_call_ctx with cc_static := T),G,tn) []
         (Abort ExHalt_abort bad,Gb,tb)))`
  >- (disch_then (qx_choosel_then [`t`,`J`] (map_every assume_tac o CONJUNCTS)) >>
      qexistsl [`t`,`ks`,`J`,`un`] >> simp[] >>
      conj_tac >- (gen_tac >> irule gas_origin_ptr_path_from_no_dead >> fs[Abbr `d0`]) >>
      conj_tac >- (pure_once_rewrite_tac [ADD_COMM] >> irule extend_slots_normalize_replay >>
        qexistsl [`L`,`frontier`,`sa.cs_current_bb`,`u`] >> fs[Abbr `s0`]) >>
      conj_tac >-
        (rpt strip_tac
         >- (qpat_assum `!x. not_fresh_at (start_relabel _ _ _) x ==> _`
               (qspec_then `x` mp_tac) >>
             fs[Abbr `s0`,extend_slots_replay_state_def,lookup_var_def]) >>
         first_x_assum irule >> rpt strip_tac >>
         drule_all extend_slots_elements_writes_frame >> simp[]) >>
      drule_all start_swap_fields >> strip_tac >>
      fs[Abbr `s0`,extend_slots_replay_state_def]) >>
  (qpat_x_assum `!D. gas_origin_ptr_path F (D,_,_,_,_,_) _ [] _` kall_tac >>
     fs[Abbr `observer`,Abbr `G0`] >>
     irule extend_slots_replay_success >> simp[AC ADD_ASSOC ADD_COMM] >>
     qexistsl [`id`,`ids`,`s0`] >> simp[] >> simp[Abbr `s0`])
QED
