(* Shared storage, immutable and log operations at an FMP boundary. *)
Theory fmpStageOpSimMemEffects
Ancestors
  decodeStopReach decodeAbortDefs
  fmpStageFocus fmpStagePointRanges[qualified] contextActiveInstProps
  fmpStageOpSimMemSupport fmpStageOpSimMemReads fmpStageOpSimMemWrites fmpStageOpBase fmpStageRel
  o1LowerDloadShared o1LowerDloadRangeTransport o1LowerDloadMemoryConsumer
  o1LowerDloadRelocationKernel o1PassContract ptrDiscipline ptrStaticDiscipline
  contextCodegenRel codegenRel unitShapeDefs venomExecSemantics venomWf
  venomState venomInst vfmState memLocDefs pointerConfinedDefs words byte finite_map pred_set list
  staticAbortDefs

Theorem fmp_mem_effect_scalar_prov[local]:
  fn_static_o2_ptr_ok P fn /\
  FDOM G SUBSET fn_pv P fn /\
  MEM inst (fn_insts fn) /\
  MEM inst.inst_opcode [SLOAD;TLOAD;SSTORE;TSTORE;ISTORE] /\
  MEM op inst.inst_operands ==>
  op_prov G op = NONE
Proof
  strip_tac >>
  `inst.inst_opcode <> SETFMP` by fs[MEM] >>
  `ptr_use_static_o2_ok P (fn_pv P fn) inst /\
   (inst.inst_opcode = ISTORE ==>
     !v. MEM (Var v) inst.inst_operands ==> v NOTIN fn_pv P fn)` by
    (conj_tac
     >- metis_tac[fmp_static_use_retained] >>
     fs[fn_static_o2_ptr_ok_def] >> metis_tac[]) >>
  Cases_on `op` >> simp[op_prov_def] >>
  rename1 `FLOOKUP G v` >> Cases_on `FLOOKUP G v` >> simp[] >>
  `v IN fn_pv P fn` by (fs[SUBSET_DEF, FLOOKUP_DEF] >> metis_tac[]) >>
  gvs[ptr_use_static_o2_ok_def, ptr_addr_only_def, is_pointer_preserving_op_def,
      mem_read_ops_def, mem_write_ops_def] >> metis_tac[]
QED

Theorem fmp_mem_effect_word[local]:
  wf_function fn /\ all_reachable fn /\ opaque_use_ok fn /\ active_inst fn inst s /\
  fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 eb elo lo restored
    fn fn' PG G tn.t_var s t /\
  fn_static_o2_ptr_ok P fn /\
  FDOM G SUBSET fn_pv P fn /\
  MEM inst.inst_opcode [SLOAD;TLOAD;SSTORE;TSTORE;ISTORE] /\
  MEM op inst.inst_operands /\ eval_operand op s = SOME x ==>
  ?y. eval_operand op t = SOME y /\ word_agree_except (op_taint tn op) x y
Proof
  strip_tac >>
  `inst.inst_opcode <> SETFMP` by fs[MEM] >>
  `op_prov G op = NONE` by metis_tac[fmp_mem_effect_scalar_prov, active_inst_mem_fn_insts] >>
  `inst.inst_opcode <> PHI /\ (!v. ~retpc_use_ok inst v)` by gvs[retpc_use_ok_def] >>
  `!v. op = Var v ==> ~retpc_var fn v` by metis_tac[opaque_use_ok_retpc_use, active_inst_mem_fn_insts] >>
  drule_all fmp_frame_operand_at >> simp[fmp_value_rel_def, ld_value_agree_def]
QED

Theorem fmp_mem_effect_clean[local]:
  wf_function fn /\ all_reachable fn /\ opaque_use_ok fn /\ active_inst fn inst s /\
  fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 eb elo lo restored
    fn fn' PG G tn.t_var s t /\
  taint_ok fn tn inst s /\
  fn_static_o2_ptr_ok P fn /\
  FDOM G SUBSET fn_pv P fn /\
  ((MEM inst.inst_opcode [SLOAD;TLOAD] /\ MEM op inst.inst_operands) \/
   (MEM inst.inst_opcode [SSTORE;TSTORE;ISTORE] /\ inst.inst_operands = [op;vop])) /\
  eval_operand op s = SOME x ==> eval_operand op t = SOME x
Proof
  strip_tac >>
  `inst.inst_opcode <> SETFMP` by fs[MEM] >>
  `op_taint tn op = {}` by (fs[taint_ok_def] >> gvs[] >> metis_tac[]) >>
  `MEM inst.inst_opcode [SLOAD;TLOAD;SSTORE;TSTORE;ISTORE] /\ MEM op inst.inst_operands` by gvs[] >>
  `op_prov G op = NONE` by metis_tac[fmp_mem_effect_scalar_prov, active_inst_mem_fn_insts] >>
  `inst.inst_opcode <> PHI /\ (!v. ~retpc_use_ok inst v)` by gvs[retpc_use_ok_def] >>
  `!v. op = Var v ==> ~retpc_var fn v` by metis_tac[opaque_use_ok_retpc_use, active_inst_mem_fn_insts] >>
  drule_all fmp_frame_operand_at >> strip_tac >>
  metis_tac[fmpStagePointRangesTheory.fmp_mem_value_clean]
QED

Theorem fmp_mem_storage_load_step[local]:
  wf_function fn /\ all_reachable fn /\ opaque_use_ok fn /\ active_inst fn inst s /\
  fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 eb elo lo restored
    fn fn' PG G tn.t_var s t /\
  taint_ok fn tn inst s /\
  fn_static_o2_ptr_ok P fn /\
  FDOM G SUBSET fn_pv P fn /\
  ld_shared_agree D s.vs_call_ctx.cc_address tn s t /\
  MEM inst.inst_opcode [SLOAD;TLOAD] /\ step_inst k C inst s = OK s1 ==>
  ?out x y. s1 = update_var out x s /\ inst.inst_outputs = [out] /\
    step_inst k X' inst t = OK (update_var out y t) /\
    word_agree_except (out_taint tn inst s) x y
Proof
  strip_tac >>
  `!op x. MEM op inst.inst_operands /\ eval_operand op s = SOME x ==>
    eval_operand op t = SOME x` by
    (rpt strip_tac >> irule fmp_mem_effect_clean >> metis_tac[]) >>
  `s.vs_call_ctx = t.vs_call_ctx` by fs[fmp_frame_rel_at_def] >>
  qpat_x_assum `step_inst _ _ _ _ = _` mp_tac >> fs[] >>
  simp[step_inst_non_invoke, step_inst_base_opcode_eqs, exec_read1_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  rename1 `inst.inst_outputs = [out]` >>
  rename1 `eval_operand op s = SOME key` >>
  `eval_operand op t = SOME key` by metis_tac[MEM] >>
  simp[step_inst_non_invoke, step_inst_base_opcode_eqs, exec_read1_def] >>
  gvs[out_taint_def, sload_def, tload_def, ld_shared_agree_def,
      key_taint_def, contract_storage_def, contract_transient_def,
      vfmStateTheory.lookup_account_def, vfmStateTheory.lookup_storage_def] >>
  qmatch_goalsub_abbrev_tac `update_var out lhs s` >>
  qmatch_goalsub_abbrev_tac `update_var out rhs t` >>
  qexistsl_tac [`lhs`,`rhs`] >> simp[Abbr `lhs`, Abbr `rhs`] >>
  fs[word_agree_except_def] >> metis_tac[]
QED

Theorem fmp_mem_storage_load_ghost:
  MEM inst.inst_opcode [SLOAD;TLOAD] /\ inst.inst_outputs = [out] ==>
  step_prov PG G inst (update_var out w s) = DRESTRICT G (COMPL {out}) /\
  step_taint inst s (update_var out w s) tn =
    tn with t_var := tn.t_var |+ (out,out_taint tn inst s)
Proof
  strip_tac >> fs[] >>
  simp[step_prov_def, set_prov_def, out_prov_def, step_taint_def,
       set_var_taint_def, adopt_reset_def, store_taint_def, imm_taint_def,
       mem_taint_def, new_site_bytes_def, step_writes_def,
       source_memory_write_ranges_def, mem_write_ops_def,
       range_bytes_def, update_var_def, FLOOKUP_DEF, EXTENSION,
       taint_component_equality, SF CONJ_ss] >>
  namedCases_on `inst.inst_operands` ["", "a rest"] >> simp[written_taint_def] >>
  namedCases_on `rest` ["", "b rest2"] >> simp[written_taint_def] >>
  namedCases_on `rest2` ["", "c rest3"] >> simp[written_taint_def] >>
  Cases_on `rest3` >> simp[written_taint_def]
QED

Theorem fmp_mem_storage_store_step[local]:
  wf_function fn /\ all_reachable fn /\ opaque_use_ok fn /\ active_inst fn inst s /\
  fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 eb elo lo restored
    fn fn' PG G tn.t_var s t /\
  taint_ok fn tn inst s /\
  fn_static_o2_ptr_ok P fn /\
  FDOM G SUBSET fn_pv P fn /\
  ld_shared_agree D s.vs_call_ctx.cc_address tn s t /\
  MEM inst.inst_opcode [SSTORE;TSTORE] /\ step_inst k C inst s = OK s1 ==>
  ?t1. step_inst k X' inst t = OK t1 /\
    ld_shared_agree D s.vs_call_ctx.cc_address (step_taint inst s s1 tn) s1 t1
Proof
  strip_tac >>
  `s.vs_call_ctx = t.vs_call_ctx` by fs[fmp_frame_rel_at_def] >>
  qpat_x_assum `step_inst _ _ _ _ = _` mp_tac >> fs[] >>
  simp[step_inst_non_invoke, step_inst_base_opcode_eqs, exec_write2_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  rename [`inst.inst_operands = [kop;vop]`, `eval_operand kop s = SOME key`,
          `eval_operand vop s = SOME v`] >>
  `eval_operand kop t = SOME key` by
    (irule fmp_mem_effect_clean >> simp[] >> metis_tac[]) >>
  `?w. eval_operand vop t = SOME w /\ word_agree_except (op_taint tn vop) v w` by
    (irule fmp_mem_effect_word >> metis_tac[MEM]) >>
  gvs[eval_operands_def] >>
  simp[step_inst_non_invoke, step_inst_base_opcode_eqs, exec_write2_def, eval_operands_def] >>
  simp[step_taint_def, store_taint_def, imm_taint_def, adopt_reset_def] >>
  simp[ld_shared_agree_def, sstore_def, tstore_def,
       vfmStateTheory.lookup_account_def, vfmStateTheory.update_storage_def,
       combinTheory.APPLY_UPDATE_THM] >>
  rpt strip_tac >> gvs[ld_shared_agree_def] >>
  rpt conj_tac >> rpt gen_tac >>
  rpt (IF_CASES_TAC >> gvs[key_update_def, word_agree_except_def])
  >- (qpat_x_assum `!a. _ with storage := _ = _`
        (qspec_then `t.vs_call_ctx.cc_address` mp_tac) >>
      disch_then (SUBST1_TAC o SYM) >> simp[]) >>
  simp[combinTheory.APPLY_UPDATE_THM] >>
  rpt (IF_CASES_TAC >> gvs[]) >> metis_tac[]
QED

Theorem fmp_mem_istore_step[local]:
  wf_function fn /\ all_reachable fn /\ opaque_use_ok fn /\ active_inst fn inst s /\
  fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 eb elo lo restored
    fn fn' PG G tn.t_var s t /\
  taint_ok fn tn inst s /\
  fn_static_o2_ptr_ok P fn /\
  FDOM G SUBSET fn_pv P fn /\
  access_ok ceiling G fn inst s /\
  ld_memory_agree (fmp_ld_sites sm) ceiling tn.t_mem s.vs_memory t.vs_memory /\
  ld_joint_geometry (fmp_ld_sites sm) FEMPTY ceiling
    (MAP FST (SET_TO_LIST (FDOM (fmp_ld_sites sm)))) /\
  ld_shared_agree D s.vs_call_ctx.cc_address tn s t /\
  ~in_revert_forward fn s /\ inst.inst_opcode = ISTORE /\ step_inst k C inst s = OK s1 ==>
  ?t1. step_inst k X' inst t = OK t1 /\
    ld_memory_agree (fmp_ld_sites sm) ceiling
      (mem_taint tn inst s s1) s1.vs_memory t1.vs_memory /\
    ld_shared_agree D s.vs_call_ctx.cc_address (step_taint inst s s1 tn) s1 t1
Proof
  strip_tac >>
  qpat_x_assum `step_inst _ _ _ _ = _` mp_tac >>
  simp[step_inst_non_invoke, step_inst_base_opcode_eqs, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  rename [`inst.inst_operands = [p;vop]`, `eval_operand p s = SOME off`,
          `eval_operand vop s = SOME v`] >>
  `eval_operand p t = SOME off` by
    (irule fmp_mem_effect_clean >> simp[] >> metis_tac[]) >>
  `?w. eval_operand vop t = SOME w /\ word_agree_except (op_taint tn vop) v w` by
    (irule fmp_mem_effect_word >> simp[] >> metis_tac[MEM]) >>
  `w2n off + 32 <= ceiling` by
    (`op_prov G p = NONE` by (irule fmp_mem_effect_scalar_prov >> simp[] >> metis_tac[MEM, active_inst_mem_fn_insts]) >>
     gvs[access_ok_def, mem_write_ops_def, source_memory_write_ranges_def,
         fixed_source_write_range_def, op_prov_def] >>
     Cases_on `p` >> gvs[op_prov_def] >> metis_tac[]) >>
  simp[step_inst_non_invoke, step_inst_base_opcode_eqs] >> conj_tac
  >- (`mem_taint tn inst s (istore (w2n off) v s) =
        (tn.t_mem DIFF {i | w2n off<=i /\ i<w2n off+32}) UNION
        {w2n off+j | j IN op_taint tn vop}` by
       (simp[mem_taint_def, new_site_bytes_def, written_taint_def,
             step_writes_def, source_memory_write_ranges_def,
             fixed_source_write_range_def, range_bytes_def, FLOOKUP_DEF, EXTENSION,
             istore_def, mstore_def, write_memory_with_expansion_def] >>
        metis_tac[]) >>
      fs[istore_def] >> irule fmp_focus_mstore_agree >> simp[] >> metis_tac[]) >>
  simp[step_taint_def, store_taint_def, adopt_reset_def, imm_taint_def,
       ld_shared_agree_def, istore_def, mstore_def, write_memory_with_expansion_def] >>
  rpt strip_tac >> gvs[ld_shared_agree_def] >>
  Cases_on `key = w2n off` >>
  gvs[key_update_def, word_agree_except_def, FAPPLY_FUPDATE_THM]
QED

Theorem fmp_mem_log_scalar[local]:
  wf_function fn /\ all_reachable fn /\ opaque_use_ok fn /\ active_inst fn inst s /\
  fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 eb elo lo restored
    fn fn' PG G tn.t_var s t /\
  taint_ok fn tn inst s /\
  FDOM G SUBSET fn_pv P fn /\ ptr_use_static_o2_ok P (fn_pv P fn) inst /\
  inst.inst_opcode = LOG /\ inst.inst_operands = Lit tc :: REVERSE (p::sz::tops) /\
  MEM op (sz::tops) /\ eval_operand op s = SOME x ==>
  eval_operand op t = SOME x
Proof
  strip_tac >>
  `inst.inst_opcode <> SETFMP` by fs[MEM] >>
  `op_prov G op = NONE` by
    (Cases_on `op` >> simp[op_prov_def] >> rename1 `FLOOKUP G v` >>
     Cases_on `FLOOKUP G v` >> simp[] >>
     `v IN fn_pv P fn` by (fs[SUBSET_DEF, FLOOKUP_DEF] >> metis_tac[]) >>
     qpat_x_assum `ptr_use_static_o2_ok _ _ _` mp_tac >>
     simp[ptr_use_static_o2_ok_def, ptr_addr_only_def, is_pointer_preserving_op_def, mem_write_ops_def,
          mem_read_ops_def] >>
     qexists_tac `v` >> simp[MEM_REVERSE, REVERSE_APPEND] >>
     Cases_on `p = Var v` >>
     gvs[FILTER_APPEND_DISTRIB, FILTER_REVERSE, REVERSE_EQ_SING, FILTER_EQ_NIL] >>
     Cases_on `tops` >> gvs[] >> IF_CASES_TAC >> gvs[] >> strip_tac >>
     qpat_x_assum `_ = [Var v]` (mp_tac o AP_TERM ``LENGTH : operand list -> num``) >>
     simp[] >> IF_CASES_TAC >> simp[FILTER_EQ_NIL, EVERY_MEM] >> metis_tac[]) >>
  `op_taint tn op = {}` by (fs[taint_ok_def, MEM_REVERSE] >> gvs[] >> metis_tac[MEM, MEM_APPEND]) >>
  `MEM op inst.inst_operands /\ inst.inst_opcode <> PHI /\ (!v. ~retpc_use_ok inst v)` by
    gvs[retpc_use_ok_def, MEM_REVERSE] >>
  `!v. op = Var v ==> ~retpc_var fn v` by metis_tac[opaque_use_ok_retpc_use, active_inst_mem_fn_insts] >>
  drule_all fmp_frame_operand_at >> strip_tac >>
  metis_tac[fmpStagePointRangesTheory.fmp_mem_value_clean]
QED

Theorem fmp_mem_log_read[local]:
  wf_function fn /\ all_reachable fn /\ opaque_use_ok fn /\ active_inst fn inst s /\
  fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 eb elo lo restored
    fn fn' PG G tn.t_var s t /\
  taint_ok fn tn inst s /\
  FDOM G SUBSET fn_pv P fn /\ ptr_use_static_o2_ok P (fn_pv P fn) inst /\
  fmp_sites_ok sm fmp0 raw0 lo s.vs_fmp /\ lo < dimword (:256) /\
  access_ok ceiling G fn inst s /\
  ld_memory_agree (fmp_ld_sites sm) ceiling tn.t_mem s.vs_memory t.vs_memory /\
  ~in_revert_forward fn s /\ inst.inst_opcode = LOG /\
  inst.inst_operands = Lit tc :: REVERSE (p::sz::tops) /\ LENGTH tops = w2n tc /\
  eval_operand p s = SOME x /\ eval_operand sz s = SOME l /\
  eval_operands tops s = SOME topics ==>
  ?y. eval_operand p t = SOME y /\ eval_operand sz t = SOME l /\
    eval_operands tops t = SOME topics /\
    read_memory (w2n x) (w2n l) s = read_memory (w2n y) (w2n l) t
Proof
  strip_tac >>
  `!op x. MEM op (sz::tops) /\ eval_operand op s = SOME x ==> eval_operand op t = SOME x` by
    (rpt strip_tac >> irule fmp_mem_log_scalar >> metis_tac[]) >>
  `eval_operand sz t = SOME l` by metis_tac[MEM] >>
  `eval_operands tops t = SOME topics` by
    (`IS_SOME (eval_operands tops s)` by simp[] >>
     `!op. MEM op tops ==> IS_SOME (eval_operand op s)` by
       fs[eval_operands_IS_SOME_EVERY, EVERY_MEM] >>
     `eval_operands tops s = eval_operands tops t` by
       (irule eval_operands_agree >> rpt strip_tac >>
        `IS_SOME (eval_operand op s)` by metis_tac[] >>
        Cases_on `eval_operand op s` >> gvs[] >> metis_tac[MEM]) >>
     metis_tac[]) >>
  `op_taint tn p = {}` by (fs[taint_ok_def, MEM_REVERSE] >> gvs[] >> metis_tac[MEM, MEM_APPEND]) >>
  `MEM p inst.inst_operands` by simp[MEM_REVERSE] >>
  `MEM (w2n x,w2n l) (source_memory_read_ranges inst s)` by
    simp[source_memory_read_ranges_def, memory_range_of_operands_def, REVERSE_APPEND] >>
  `mem_read_ops inst = SOME <|iao_ofst := p; iao_size := SOME sz; iao_max_size := SOME sz|> /\
   (<|iao_ofst := p; iao_size := SOME sz; iao_max_size := SOME sz|> : inst_access_ops).iao_ofst = p` by
    (simp[mem_read_ops_def, REVERSE_APPEND] >> Cases_on `tops` >> simp[]) >>
  `inst.inst_opcode <> PHI /\ (!v. ~retpc_use_ok inst v)` by simp[retpc_use_ok_def] >>
  `!v. p = Var v ==> ~retpc_var fn v` by metis_tac[opaque_use_ok_retpc_use, active_inst_mem_fn_insts] >>
  drule_all fmpStagePointRangesTheory.fmp_frame_read_operand_range >>
  disch_then (qx_choose_then `y` (CONJUNCTS_THEN assume_tac)) >>
  qexists_tac `y` >> simp[] >>
  `MEM inst.inst_opcode [SHA3; LOG; CREATE; CREATE2]` by simp[] >>
  `!k. k < w2n l ==> w2n x+k NOTIN tn.t_mem` by
    metis_tac[taint_ok_observation_read] >>
  irule o1LowerDloadJointRangeReadTheory.ld_memory_agree_clean_slice >>
  simp[] >>
  qexistsl_tac [`0`, `ceiling`, `tn.t_mem`, `fmp_ld_sites sm`] >>
  fs[arithmeticTheory.ADD_COMM] >> metis_tac[]
QED

Theorem fmp_mem_log_shape[local]:
  inst.inst_opcode = LOG /\ step_inst k C inst s = OK s1 ==>
  ?tc p sz tops x l topics.
    inst.inst_operands = Lit tc :: REVERSE (p::sz::tops) /\
    LENGTH tops = w2n tc /\ ~s.vs_call_ctx.cc_static /\
    eval_operand p s = SOME x /\ eval_operand sz s = SOME l /\
    eval_operands tops s = SOME topics /\
    s1 = s with vs_logs := s.vs_logs ++
      [<|logger := w2w s.vs_call_ctx.cc_address; topics := topics;
         data := read_memory (w2n x) (w2n l) s|>]
Proof
  strip_tac >> qpat_x_assum `step_inst _ _ _ _ = _` mp_tac >>
  simp[step_inst_non_invoke, step_inst_base_opcode_eqs, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  rename1 `inst.inst_operands = Lit tc :: rest` >>
  `?p sizeop tops. REVERSE rest = p::sizeop::tops` by
    (Cases_on `REVERSE rest` >> fs[] >> Cases_on `t` >> fs[] >>
     metis_tac[LENGTH_REVERSE, LENGTH]) >>
  `rest = REVERSE (p::sizeop::tops)` by metis_tac[REVERSE_REVERSE] >>
  gvs[read_memory_def] >>
  `IS_SOME (eval_operands tops s)` by simp[] >>
  `IS_SOME (eval_operands inst.inst_operands s)` by
    (simp[eval_operands_IS_SOME_EVERY, EVERY_MEM, MEM_REVERSE, MEM_APPEND,
          eval_operand_def] >>
     fs[eval_operands_IS_SOME_EVERY, EVERY_MEM] >>
     rpt strip_tac >> gvs[eval_operand_def]) >>
  RULE_ASSUM_TAC (PURE_REWRITE_RULE [GSYM APPEND_ASSOC, APPEND]) >> gvs[]
QED

Theorem fmp_mem_log_step[local]:
  wf_function fn /\ all_reachable fn /\ opaque_use_ok fn /\ active_inst fn inst s /\
  fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 eb elo lo restored
    fn fn' PG G tn.t_var s t /\
  taint_ok fn tn inst s /\
  FDOM G SUBSET fn_pv P fn /\ ptr_use_static_o2_ok P (fn_pv P fn) inst /\
  fmp_sites_ok sm fmp0 raw0 lo s.vs_fmp /\ lo < dimword (:256) /\
  access_ok ceiling G fn inst s /\
  ld_memory_agree (fmp_ld_sites sm) ceiling tn.t_mem s.vs_memory t.vs_memory /\
  ~in_revert_forward fn s /\ inst.inst_opcode = LOG /\ step_inst k C inst s = OK s1 ==>
  ?ev. s1 = s with vs_logs := s.vs_logs ++ [ev] /\
    step_inst k X' inst t = OK (t with vs_logs := t.vs_logs ++ [ev])
Proof
  strip_tac >> drule_all fmp_mem_log_shape >> strip_tac >>
  drule_all fmp_mem_log_read >> strip_tac >>
  `s.vs_call_ctx = t.vs_call_ctx` by fs[fmp_frame_rel_at_def] >>
  qexists_tac `<|logger := w2w s.vs_call_ctx.cc_address; topics := topics;
                 data := read_memory (w2n x) (w2n l) s|>` >> simp[] >>
  simp[step_inst_non_invoke, step_inst_base_opcode_eqs, read_memory_def] >>
  gvs[read_memory_def, REVERSE_APPEND]
QED

Theorem fmp_mem_effect_defined[local]:
  wf_function fn /\ all_reachable fn /\ opaque_use_ok fn /\ active_inst fn inst s /\
  fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 eb elo lo restored
    fn fn' PG G tn.t_var s t /\
  MEM inst.inst_opcode [SLOAD;TLOAD;SSTORE;TSTORE;ISTORE;LOG] /\
  IS_SOME (eval_operands inst.inst_operands s) ==>
  IS_SOME (eval_operands inst.inst_operands t)
Proof
  strip_tac >>
  `inst.inst_opcode <> SETFMP` by fs[MEM] >>
  fs[eval_operands_IS_SOME_EVERY, EVERY_MEM] >> rpt strip_tac >>
  rename1 `MEM op inst.inst_operands` >>
  `?x. eval_operand op s = SOME x` by metis_tac[optionTheory.IS_SOME_EXISTS] >>
  `inst.inst_opcode <> PHI /\ (!v. ~retpc_use_ok inst v)` by gvs[retpc_use_ok_def] >>
  `!v. op = Var v ==> ~retpc_var fn v` by metis_tac[opaque_use_ok_retpc_use, active_inst_mem_fn_insts] >>
  drule_all fmp_frame_operand_at >> strip_tac >> simp[]
QED

Theorem fmp_mem_effect_outputs[local]:
  fn_inst_wf fn /\ active_inst fn inst s /\
  MEM inst.inst_opcode [SSTORE;TSTORE;ISTORE;LOG] ==> inst.inst_outputs = []
Proof
  strip_tac >>
  `inst_wf inst` by
    (drule active_inst_mem_fn_insts >> fs[fn_inst_wf_def, fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[]) >>
  fs[] >> gvs[inst_wf_def]
QED

Theorem fmp_mem_effect_result[local]:
  MEM inst.inst_opcode [SLOAD;TLOAD;SSTORE;TSTORE;ISTORE;LOG] /\
  step_inst k C inst s = r /\ terminates r ==>
  (?s1. r = OK s1) \/
  (r = Abort ExHalt_abort (halt_state (set_returndata [] s)) /\ s.vs_call_ctx.cc_static /\
     IS_SOME (eval_operands inst.inst_operands s) /\
     static_abort_terminal_opcode inst.inst_opcode)
Proof
  strip_tac >> qpat_x_assum `step_inst _ _ _ _ = _` mp_tac >> fs[] >>
  simp[step_inst_non_invoke, step_inst_base_opcode_eqs, exec_read1_def, exec_write2_def] >>
  gvs[AllCaseEqs(), passSimulationDefsTheory.terminates_def] >>
  rpt strip_tac >> gvs[static_abort_terminal_opcode_def]
QED

Theorem fmp_mem_effect_abort[local]:
  wf_function fn /\ all_reachable fn /\ opaque_use_ok fn /\ active_inst fn inst s /\
  fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 eb elo lo restored
    fn fn' PG G tn.t_var s t /\
  static_abort_terminal_opcode inst.inst_opcode /\ s.vs_call_ctx.cc_static /\
  IS_SOME (eval_operands inst.inst_operands s) ==>
  step_inst k X' inst t = Abort ExHalt_abort (halt_state (set_returndata [] t))
Proof
  strip_tac >>
  `IS_SOME (eval_operands inst.inst_operands t)` by
    (Cases_on `static_only_abort_opcode inst.inst_opcode`
     >- (irule fmp_mem_effect_defined >> fs[static_only_abort_opcode_def] >> metis_tac[]) >>
     `inst.inst_opcode <> SETFMP /\ inst.inst_opcode <> PHI /\
      (!v. ~retpc_use_ok inst v)` by
       gvs[static_abort_terminal_opcode_def, retpc_use_ok_def] >>
     fs[eval_operands_IS_SOME_EVERY, EVERY_MEM] >> rpt strip_tac >>
     rename1 `MEM op inst.inst_operands` >>
     `?x. eval_operand op s = SOME x` by metis_tac[optionTheory.IS_SOME_EXISTS] >>
     `!v. op = Var v ==> ~retpc_var fn v` by
       metis_tac[opaque_use_ok_retpc_use, active_inst_mem_fn_insts] >>
     drule_all fmp_frame_operand_at >> strip_tac >> simp[]) >>
  `s.vs_call_ctx = t.vs_call_ctx` by fs[fmp_frame_rel_at_def] >>
  fs[static_abort_terminal_opcode_def] >> simp[step_inst_non_invoke, step_inst_base_opcode_eqs]
QED

Theorem fmp_focus_effects_ok:
  wf_function fn /\ all_reachable fn /\ opaque_use_ok fn /\ active_inst fn inst s /\
  fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 eb elo lo restored
    fn fn' PG G tn.t_var s t /\
  taint_ok fn tn inst s /\
  fn_static_o2_ptr_ok P fn /\
  FDOM G SUBSET fn_pv P fn /\ ptr_use_static_o2_ok P (fn_pv P fn) inst /\
  fmp_sites_ok sm fmp0 raw0 lo s.vs_fmp /\ lo < dimword (:256) /\
  access_ok ceiling G fn inst s /\
  ld_memory_agree (fmp_ld_sites sm) ceiling tn.t_mem s.vs_memory t.vs_memory /\
  ld_joint_geometry (fmp_ld_sites sm) FEMPTY ceiling
    (MAP FST (SET_TO_LIST (FDOM (fmp_ld_sites sm)))) /\
  ld_shared_agree D s.vs_call_ctx.cc_address tn s t /\
  fn_inst_wf fn /\ s.vs_halted = t.vs_halted /\ s.vs_returndata = t.vs_returndata /\
  ~s.vs_halted /\ ~in_revert_forward fn s /\
  MEM inst.inst_opcode [SLOAD; TLOAD; SSTORE; TSTORE; ISTORE; LOG] /\
  step_inst k C inst s = OK s1 ==>
  ?t1. step_inst k X' inst t = OK t1 /\
    (!v. ~MEM v inst.inst_outputs ==>
         FLOOKUP s1.vs_vars v = FLOOKUP s.vs_vars v /\
         FLOOKUP t1.vs_vars v = FLOOKUP t.vs_vars v) /\
    (!v x. MEM v inst.inst_outputs /\ FLOOKUP s1.vs_vars v = SOME x ==>
       ?y. FLOOKUP t1.vs_vars v = SOME y /\
           (~retpc_var fn v ==>
            fmp_value_rel sm (FLOOKUP (step_prov PG G inst s1) v)
              (op_taint (step_taint inst s s1 tn) (Var v)) x y)) /\
    ld_memory_agree (fmp_ld_sites sm) ceiling
      (step_taint inst s s1 tn).t_mem s1.vs_memory t1.vs_memory /\
    ld_shared_agree D s.vs_call_ctx.cc_address
      (step_taint inst s s1 tn) s1 t1 /\
    s1.vs_returndata = t1.vs_returndata /\
    ~s1.vs_halted /\ ~t1.vs_halted /\
    s1.vs_current_bb = s.vs_current_bb /\ s1.vs_prev_bb = s.vs_prev_bb /\
    s1.vs_inst_idx = s.vs_inst_idx /\ s1.vs_params = s.vs_params /\
    s1.vs_call_ctx = s.vs_call_ctx /\ s1.vs_tx_ctx = s.vs_tx_ctx /\
    s1.vs_block_ctx = s.vs_block_ctx /\
    s1.vs_data_section = s.vs_data_section /\
    s1.vs_labels = s.vs_labels /\ s1.vs_code = s.vs_code /\
    s1.vs_prev_hashes = s.vs_prev_hashes /\
    s1.vs_initial_fmp = s.vs_initial_fmp /\ s1.vs_fmp = s.vs_fmp /\
    t1.vs_current_bb = t.vs_current_bb /\ t1.vs_prev_bb = t.vs_prev_bb /\
    t1.vs_inst_idx = t.vs_inst_idx /\ t1.vs_params = t.vs_params /\
    t1.vs_call_ctx = t.vs_call_ctx /\ t1.vs_tx_ctx = t.vs_tx_ctx /\
    t1.vs_block_ctx = t.vs_block_ctx /\
    t1.vs_data_section = t.vs_data_section /\
    t1.vs_labels = t.vs_labels /\ t1.vs_code = t.vs_code /\
    t1.vs_prev_hashes = t.vs_prev_hashes /\
    t1.vs_initial_fmp = t.vs_initial_fmp /\ t1.vs_fmp = t.vs_fmp
Proof
  strip_tac >>
  Cases_on `MEM inst.inst_opcode [SLOAD;TLOAD]`
  >- (drule_all fmp_mem_storage_load_step >> disch_then (qspec_then `X'` strip_assume_tac) >>
      qexists_tac `update_var out y t` >> simp[] >>
      drule_all fmp_mem_storage_load_ghost >> strip_tac >> gvs[] >>
      simp[update_var_def, FLOOKUP_UPDATE, FLOOKUP_DRESTRICT, op_taint_def,
           fmp_value_rel_def, ld_value_agree_scalar] >>
      fs[ld_shared_agree_def, update_var_def]) >>
  `inst.inst_outputs = []` by (irule fmp_mem_effect_outputs >> fs[] >> metis_tac[]) >>
  Cases_on `inst.inst_opcode = LOG`
  >- (drule_all fmp_mem_log_step >> disch_then (qspec_then `X'` strip_assume_tac) >>
      qexists_tac `t with vs_logs := t.vs_logs ++ [ev]` >> simp[] >>
      gvs[] >>
      simp[step_taint_def, set_var_taint_def, store_taint_def, imm_taint_def,
           adopt_reset_def, mem_taint_def, new_site_bytes_def, written_taint_def,
           step_writes_def, source_memory_write_ranges_def, range_bytes_def] >>
      fs[ld_shared_agree_def, FLOOKUP_DEF, EXTENSION, SF CONJ_ss] >>
      namedCases_on `inst.inst_operands` ["", "a rest"] >> gvs[] >>
      namedCases_on `rest` ["", "b rest2"] >> gvs[] >>
      namedCases_on `rest2` ["", "c rest3"] >> gvs[] >>
      Cases_on `rest3` >> gvs[]) >>
  Cases_on `inst.inst_opcode = ISTORE`
  >- (drule_all fmp_mem_istore_step >> disch_then (qspec_then `X'` strip_assume_tac) >>
      qexists_tac `t1` >> simp[] >>
      qpat_x_assum `step_inst _ C _ _ = _` mp_tac >>
      qpat_x_assum `step_inst _ X' _ _ = _` mp_tac >>
      simp[step_inst_non_invoke, step_inst_base_opcode_eqs, AllCaseEqs()] >>
      ntac 2 strip_tac >> gvs[] >>
      gvs[step_taint_def, set_var_taint_def, adopt_reset_def,
          istore_def, mstore_def, write_memory_with_expansion_def] >>
      metis_tac[]) >>
  `MEM inst.inst_opcode [SSTORE;TSTORE]` by fs[] >>
  drule_all fmp_mem_storage_store_step >> disch_then (qspec_then `X'` strip_assume_tac) >>
  qexists_tac `t1` >> simp[] >>
  qpat_x_assum `step_inst _ C _ _ = _` mp_tac >>
  qpat_x_assum `step_inst _ X' _ _ = _` mp_tac >> fs[] >>
  simp[step_inst_non_invoke, step_inst_base_opcode_eqs, exec_write2_def] >>
  simp[AllCaseEqs()] >> ntac 2 strip_tac >> gvs[] >>
  fs[sstore_def, tstore_def] >>
  gvs[step_taint_def, set_var_taint_def, mem_taint_def, new_site_bytes_def,
      written_taint_def, step_writes_def, source_memory_write_ranges_def,
      range_bytes_def, adopt_reset_def, imm_taint_def, FLOOKUP_DEF,
      EXTENSION, SF CONJ_ss]
QED

Theorem fmp_focus_effects_dead:
  wf_function fn /\ all_reachable fn /\ opaque_use_ok fn /\ active_inst fn inst s /\
  fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 eb elo lo restored
    fn fn' PG G tn.t_var s t /\
  MEM inst.inst_opcode [SLOAD; TLOAD; SSTORE; TSTORE; ISTORE; LOG] /\
  step_inst k C inst s = r /\ terminates r /\ ~(?s1. r = OK s1) ==>
  step_inst k X' inst t = Abort ExHalt_abort (halt_state (set_returndata [] t)) /\
  r = Abort ExHalt_abort (halt_state (set_returndata [] s))
Proof
  strip_tac >> drule_all fmp_mem_effect_result >> strip_tac >> fs[] >>
  drule_all fmp_mem_effect_abort >> simp[]
QED

Theorem fmp_mem_effects_sim:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  ~s.vs_halted /\ ~in_revert_forward fn s /\
  MEM inst.inst_opcode [SLOAD; TLOAD; SSTORE; TSTORE; ISTORE; LOG] /\
  fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG G tn fn s lo t ts /\
  step_inst k C inst s = r /\ terminates r ==>
  ?k' r'. step_inst k' C' inst t = r' /\
    case r of
      OK s1 => ?t1. r' = OK t1 /\
        (!v. ~MEM v inst.inst_outputs ==>
             FLOOKUP s1.vs_vars v = FLOOKUP s.vs_vars v /\
             FLOOKUP t1.vs_vars v = FLOOKUP t.vs_vars v) /\
        (!v x. MEM v inst.inst_outputs /\ FLOOKUP s1.vs_vars v = SOME x ==>
           ?y. FLOOKUP t1.vs_vars v = SOME y /\
               (~retpc_var fn v ==>
                fmp_value_rel sm (FLOOKUP (step_prov PG G inst s1) v)
                  (op_taint (step_taint inst s s1 tn) (Var v)) x y)) /\
        (?floor. fmp_locked_floor C' fmp0 raw0 fn s lo stk ts floor /\
          (case floor of NONE => sm = FEMPTY | SOME seed => fmp_sites_ok sm seed raw0 lo s.vs_fmp) /\
          ld_memory_agree (fmp_ld_sites sm) (fmp_memory_ceiling eom floor)
            (step_taint inst s s1 tn).t_mem s1.vs_memory t1.vs_memory) /\
        ld_shared_agree D s.vs_call_ctx.cc_address
          (step_taint inst s s1 tn) s1 t1 /\
        s1.vs_returndata = t1.vs_returndata /\
        ~s1.vs_halted /\ ~t1.vs_halted /\
        s1.vs_current_bb = s.vs_current_bb /\ s1.vs_prev_bb = s.vs_prev_bb /\
        s1.vs_inst_idx = s.vs_inst_idx /\ s1.vs_params = s.vs_params /\
        s1.vs_call_ctx = s.vs_call_ctx /\ s1.vs_tx_ctx = s.vs_tx_ctx /\
        s1.vs_block_ctx = s.vs_block_ctx /\
        s1.vs_data_section = s.vs_data_section /\
        s1.vs_labels = s.vs_labels /\ s1.vs_code = s.vs_code /\
        s1.vs_prev_hashes = s.vs_prev_hashes /\
        s1.vs_initial_fmp = s.vs_initial_fmp /\ s1.vs_fmp = s.vs_fmp /\
        t1.vs_current_bb = t.vs_current_bb /\ t1.vs_prev_bb = t.vs_prev_bb /\
        t1.vs_inst_idx = t.vs_inst_idx /\ t1.vs_params = t.vs_params /\
        t1.vs_call_ctx = t.vs_call_ctx /\ t1.vs_tx_ctx = t.vs_tx_ctx /\
        t1.vs_block_ctx = t.vs_block_ctx /\
        t1.vs_data_section = t.vs_data_section /\
        t1.vs_labels = t.vs_labels /\ t1.vs_code = t.vs_code /\
        t1.vs_prev_hashes = t.vs_prev_hashes /\
        t1.vs_initial_fmp = t.vs_initial_fmp /\ t1.vs_fmp = t.vs_fmp
    | Halt se => dead_result_rel D r r'
    | Abort ab se => dead_result_rel D r r'
    | _ => F
Proof
  strip_tac >>
  `inst.inst_opcode <> SETFMP` by fs[MEM] >>
  `frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
     vs C stk PG G tn fn inst s /\ ~decode_stop G tn fn s` by
    (irule decodeStopReachTheory.frame_reachable_while_not_decode_stop >>
     gvs[MEM, decodeAbortDefsTheory.pure_decode_opcode_def,
         decodeAbortDefsTheory.operand_only_opcode_def] >> metis_tac[]) >>
  drule_all fmp_stage_frame_facts >> strip_tac >>
  `wf_function fn /\ all_reachable fn /\ opaque_use_ok fn /\ fn_inst_wf fn` by
    fs[o1_fn_shape_def, fn_shape_ok_def, make_ssa_input_ok_def] >>
  `taint_ok fn tn inst s /\ fn_static_o2_ptr_ok P fn /\ ptr_use_static_o2_ok P (fn_pv P fn) inst` by
    (conj_tac >- metis_tac[] >>
     fs[EVERY_MEM] >> metis_tac[fmp_static_use_retained]) >>
  `FDOM G SUBSET fn_pv P fn` by
    (drule fmp_stage_prov_support >> disch_then (qspec_then `P` mp_tac) >> simp[]) >>
  `lo < dimword (:256)` by metis_tac[fmp_mem_frontier_bound] >>
  `!floor. fmp_locked_floor C' fmp0 raw0 fn s lo stk ts floor ==>
      access_ok (fmp_memory_ceiling eom floor) G fn inst s` by
    (rpt strip_tac >> drule_all fmp_stage_frame_access_ceiling >> simp[]) >>
  qpat_x_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SRULE [fmp_stage_rel_focus_iff, fmp_focus_rel_at_def]) >>
  `access_ok (fmp_memory_ceiling eom floor) G fn inst s /\
   ld_joint_geometry (fmp_ld_sites sm) FEMPTY (fmp_memory_ceiling eom floor)
       (MAP FST (SET_TO_LIST (FDOM (fmp_ld_sites sm))))` by
    (simp[] >> metis_tac[fmpStagePointRangesTheory.fmp_mem_geometry_locked]) >>
  Cases_on `?s1. r = OK s1`
  >- (qpat_x_assum `?s1. r = OK s1` (qx_choose_then `s1` SUBST_ALL_TAC) >>
      drule_all fmp_focus_effects_ok >> disch_then (qspec_then `C'` strip_assume_tac) >>
      qexistsl_tac [`k`,`OK t1`] >> simp[] >> qexists_tac `floor` >> gvs[]) >>
  drule_all fmp_focus_effects_dead >> disch_then (qspec_then `C'` strip_assume_tac) >>
  qexistsl_tac [`k`,`Abort ExHalt_abort (halt_state (set_returndata [] t))`] >>
  gvs[dead_result_rel_def]
QED
