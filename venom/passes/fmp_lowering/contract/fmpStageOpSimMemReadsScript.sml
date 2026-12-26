(* Read-only memory instructions of the FMP stage simulation. *)
Theory fmpStageOpSimMemReads
Ancestors
  fmpStageOpSimMemSupport fmpStagePointRanges fmpStageOpBase fmpStageRel fmpStageFocus contextActiveInstProps o1LowerDloadRangeTransport
  o1LowerDloadShared o1LowerDloadRelocationKernel o1PassContract rich_list byte
  ptrDiscipline ptrStaticDiscipline contextCodegenRel codegenRel unitShapeDefs venomExecSemantics
  venomState venomInst memLocDefs pointerConfinedDefs words finite_map pred_set list

Theorem fmp_mem_operand_non_retpc:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  MEM op inst.inst_operands /\ (!v. ~retpc_use_ok inst v) ==>
  (!v. op = Var v ==> ~retpc_var fn v)
Proof
  strip_tac >>
  `o1_fn_shape C fn /\ MEM inst (fn_insts fn)` by
    metis_tac[fmp_stage_frame_facts] >>
  fs[o1_fn_shape_def, fn_shape_ok_def, opaque_use_ok_def] >>
  metis_tac[]
QED

Theorem fmp_stage_memory_read_facts[local]:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\ ~decode_stop G tn fn s /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] ==>
  wf_function fn /\ all_reachable fn /\ opaque_use_ok fn /\ taint_ok fn tn inst s /\
  fmp_sites_ok sm fmp0 raw0 lo s.vs_fmp /\ lo < dimword (:256) /\
  s.vs_returndata = t.vs_returndata /\ s.vs_halted = t.vs_halted /\
  ld_shared_agree D s.vs_call_ctx.cc_address tn s t /\
  ?fn' floor infos ctx runner seed P.
    fmp_locked_floor C' fmp0 raw0 fn s lo stk ts floor /\
    (case floor of NONE => sm = FEMPTY | SOME n => fmp_sites_ok sm n raw0 lo s.vs_fmp) /\
    fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 (fmp_frame_base raw0 stk)
      (fmp_frame_lo fmp0 ts) lo restored fn fn' PG G tn.t_var s t /\
    access_ok (fmp_memory_ceiling eom floor) G fn inst s /\
    ld_memory_agree (fmp_ld_sites sm) (fmp_memory_ceiling eom floor)
      tn.t_mem s.vs_memory t.vs_memory /\
    FDOM G SUBSET fn_pv P fn /\ ptr_use_static_o2_ok P (fn_pv P fn) inst
Proof
  strip_tac >> drule_all fmp_stage_frame_facts >> strip_tac >>
  `wf_function fn /\ all_reachable fn /\ opaque_use_ok fn` by
    fs[o1_fn_shape_def, fn_shape_ok_def, make_ssa_input_ok_def] >>
  `taint_ok fn tn inst s` by metis_tac[] >>
  `lo < dimword (:256)` by metis_tac[fmp_mem_frontier_bound] >>
  qpat_x_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SRULE [fmp_stage_rel_focus_iff, fmp_focus_rel_at_def]) >>
  `access_ok (fmp_memory_ceiling eom floor) G fn inst s` by
    (drule_all fmp_stage_frame_access_ceiling >> simp[]) >>
  `FDOM G SUBSET fn_pv P fn` by
    (drule fmp_stage_prov_support >> disch_then (qspec_then `P` mp_tac) >> simp[]) >>
  `ptr_use_static_o2_ok P (fn_pv P fn) inst` by
    (irule fmp_static_use_retained >> fs[EVERY_MEM, MEM]) >>
  simp[] >> qexistsl [`fn'`, `floor`, `infos`, `ctx`, `runner`, `seed`, `P`] >> simp[]
QED

Theorem fmp_focus_mem_word_read[local]:
  wf_function fn /\ all_reachable fn /\ opaque_use_ok fn /\ active_inst fn inst s /\
  taint_ok fn tn inst s /\ fmp_sites_ok sm fmp0 raw0 lo s.vs_fmp /\ lo < dimword (:256) /\
  fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 eb elo lo restored
    fn fn' PG G tn.t_var s t /\
  access_ok ceiling G fn inst s /\
  ld_memory_agree (fmp_ld_sites sm) ceiling tn.t_mem s.vs_memory t.vs_memory /\
  ~in_revert_forward fn s /\ MEM inst.inst_opcode [MLOAD;ILOAD] /\
  inst.inst_operands = [p] /\ eval_operand p s = SOME x ==>
  ?y. eval_operand p t = SOME y /\
    word_agree_except (mem_word_taint tn.t_mem (w2n x))
      (mload (w2n x) s) (mload (w2n y) t)
Proof
  strip_tac >>
  `op_taint tn p = {}` by
    (fs[taint_ok_def] >> gvs[] >> metis_tac[]) >>
  `!v. p = Var v ==> ~retpc_var fn v` by
    (`!v. ~retpc_use_ok inst v` by gvs[retpc_use_ok_def] >>
     `MEM p inst.inst_operands /\ MEM inst (fn_insts fn)` by
       metis_tac[active_inst_mem_fn_insts, MEM] >>
     metis_tac[opaque_use_ok_retpc_use]) >>
  `?y. eval_operand p t = SOME y /\
    (32=0 \/ (w2n x=w2n y /\ w2n x+32<=ceiling) \/
     (?id b c z j. FLOOKUP (fmp_ld_sites sm) id = SOME (b,c,z) /\
       j+32<=z /\ w2n x=b+j /\ w2n y=c+j))` by
    (`mem_read_ops inst = SOME <|iao_ofst := p; iao_size := SOME (Lit 32w); iao_max_size := SOME (Lit 32w)|>` by
       gvs[mem_read_ops_def] >>
     `MEM (w2n x,32) (source_memory_read_ranges inst s)` by
       gvs[source_memory_read_ranges_def, memory_range_of_operands_def, eval_operand_def] >>
     `inst.inst_opcode <> PHI /\ inst.inst_opcode <> SETFMP /\ MEM p inst.inst_operands` by gvs[] >>
     `?y. eval_operand p t = SOME y /\ fmp_value_rel sm (op_prov G p) {} x y` by
       (drule_all fmp_frame_operand_at >> simp[]) >>
     `32 <> 0 /\ (ceiling < w2n x + 32 \/ op_prov G p <> NONE) ==>
        ?v b z. p = Var v /\ FLOOKUP G v = SOME (b,z) /\
          b <= w2n x /\ w2n x + 32 <= b+z` by
       (simp[] >> strip_tac >> fs[access_ok_def] >>
        qpat_x_assum `!off len. MEM (off,len) (source_memory_read_ranges _ _) /\ _ ==> _`
          (qspecl_then [`w2n (x : bytes32)`, `32`] mp_tac) >>
        impl_tac >- (simp[] >> strip_tac >> res_tac >> decide_tac) >>
        simp[arithmeticTheory.ADD_COMM]) >>
     qexists_tac `y` >> simp[] >>
     mp_tac (Q.INST [`ceiling` |-> `ceiling`, `len` |-> `32`,
                  `op` |-> `p`, `raw_fmp` |-> `s.vs_fmp`] fmp_mem_value_range) >>
     impl_tac >- (
       simp[] >> qpat_x_assum `32 <> 0 /\ _ ==> _` mp_tac >> simp[]) >>
     simp[]) >>
  qexists_tac `y` >> gvs[] >>
  simp[word_agree_except_def, mload_def] >> rpt strip_tac >>
  simp[word_to_bytes_def, EL_word_to_bytes_aux,
       get_byte_word_of_bytes_be, LENGTH_TAKE_EQ, first_byte_at_0w, dimword_def] >>
  pure_rewrite_tac[GSYM read_memory_def] >>
  irule ld_memory_agree_slice_element >> simp[] >>
  qexistsl_tac [`ceiling`,`tn.t_mem`,`fmp_ld_sites sm`] >>
  gvs[mem_word_taint_def] >> metis_tac[]
QED

Theorem fmp_mem_word_read:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\ ~decode_stop G tn fn s /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  ~in_revert_forward fn s /\ MEM inst.inst_opcode [MLOAD;ILOAD] /\
  inst.inst_operands = [p] /\ eval_operand p s = SOME x ==>
  ?y. eval_operand p t = SOME y /\
    word_agree_except (mem_word_taint tn.t_mem (w2n x))
      (mload (w2n x) s) (mload (w2n y) t)
Proof
  strip_tac >>
  `MEM inst.inst_opcode [MLOAD; ILOAD; SHA3]` by fs[MEM] >>
  drule_all fmp_stage_memory_read_facts >> strip_tac >>
  drule_all fmp_focus_mem_word_read >> simp[]
QED

Theorem fmp_mem_sha3_size_prov[local]:
  FDOM G SUBSET fn_pv P fn /\ ptr_use_static_o2_ok P (fn_pv P fn) inst /\
  inst.inst_opcode = SHA3 /\ inst.inst_operands = [p;sz] ==>
  op_prov G sz = NONE
Proof
  strip_tac >>
  Cases_on `sz` >> simp[op_prov_def] >>
  rename1 `FLOOKUP G v` >> Cases_on `FLOOKUP G v` >> simp[] >>
  `v IN fn_pv P fn` by (fs[SUBSET_DEF, FLOOKUP_DEF] >> metis_tac[]) >>
  gvs[ptr_use_static_o2_ok_def, ptr_addr_only_def, is_pointer_preserving_op_def,
      mem_read_ops_def, mem_write_ops_def] >>
  Cases_on `p = Var v` >> gvs[]
QED

Theorem fmp_focus_mem_sha3_read[local]:
  FDOM G SUBSET fn_pv P fn /\ ptr_use_static_o2_ok P (fn_pv P fn) inst /\
  wf_function fn /\ all_reachable fn /\ opaque_use_ok fn /\ active_inst fn inst s /\
  taint_ok fn tn inst s /\ fmp_sites_ok sm fmp0 raw0 lo s.vs_fmp /\ lo < dimword (:256) /\
  fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 eb elo lo restored
    fn fn' PG G tn.t_var s t /\
  access_ok ceiling G fn inst s /\
  ld_memory_agree (fmp_ld_sites sm) ceiling tn.t_mem s.vs_memory t.vs_memory /\
  ~in_revert_forward fn s /\ inst.inst_opcode = SHA3 /\
  inst.inst_operands = [p;sz] /\
  eval_operand p s = SOME x /\ eval_operand sz s = SOME l ==>
  ?y. eval_operand p t = SOME y /\ eval_operand sz t = SOME l /\
    read_memory (w2n x) (w2n l) s = read_memory (w2n y) (w2n l) t
Proof
  strip_tac >>
  `MEM sz inst.inst_operands /\ MEM inst (fn_insts fn)` by
    metis_tac[active_inst_mem_fn_insts, MEM] >>
  `op_prov G sz = NONE` by metis_tac[fmp_mem_sha3_size_prov] >>
  `op_taint tn sz = {} /\ inst.inst_opcode <> PHI /\ inst.inst_opcode <> SETFMP` by
    (fs[taint_ok_def] >> metis_tac[]) >>
  `!v. sz = Var v ==> ~retpc_var fn v` by
    (rpt strip_tac >> `MEM (Var v) inst.inst_operands` by simp[] >>
     drule_all opaque_use_ok_retpc_use >> simp[retpc_use_ok_def]) >>
  `eval_operand sz t = SOME l` by
    (drule_all fmp_frame_operand_at >> simp[] >> metis_tac[fmp_mem_value_clean]) >>
  `op_taint tn p = {}` by (fs[taint_ok_def] >> gvs[] >> metis_tac[]) >>
  `MEM p inst.inst_operands` by simp[] >>
  `MEM (w2n x,w2n l) (source_memory_read_ranges inst s)` by
    simp[source_memory_read_ranges_def, memory_range_of_operands_def] >>
  `mem_read_ops inst = SOME <|iao_ofst := p; iao_size := SOME sz; iao_max_size := SOME sz|> /\
   (<|iao_ofst := p; iao_size := SOME sz; iao_max_size := SOME sz|> : inst_access_ops).iao_ofst = p` by
    simp[mem_read_ops_def] >>
  `~MEM inst.inst_opcode [MLOAD; ILOAD; MCOPY; RETURN]` by simp[] >>
  drule_all fmp_frame_clean_read >> strip_tac >> qexists_tac `y` >> simp[]
QED

Theorem fmp_mem_sha3_read:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\ ~decode_stop G tn fn s /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  ~in_revert_forward fn s /\ inst.inst_opcode = SHA3 /\
  inst.inst_operands = [p;sz] /\
  eval_operand p s = SOME x /\ eval_operand sz s = SOME l ==>
  ?y. eval_operand p t = SOME y /\ eval_operand sz t = SOME l /\
    read_memory (w2n x) (w2n l) s = read_memory (w2n y) (w2n l) t
Proof
  strip_tac >>
  `MEM inst.inst_opcode [MLOAD; ILOAD; SHA3]` by fs[MEM] >>
  drule_all fmp_stage_memory_read_facts >> strip_tac >>
  drule_all fmp_focus_mem_sha3_read >> simp[]
QED

Theorem fmp_focus_mem_word_step[local]:
  wf_function fn /\ all_reachable fn /\ opaque_use_ok fn /\ active_inst fn inst s /\
  taint_ok fn tn inst s /\ fmp_sites_ok sm fmp0 raw0 lo s.vs_fmp /\ lo < dimword (:256) /\
  fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 eb elo lo restored
    fn fn' PG G tn.t_var s t /\
  access_ok ceiling G fn inst s /\
  ld_memory_agree (fmp_ld_sites sm) ceiling tn.t_mem s.vs_memory t.vs_memory /\
  ~in_revert_forward fn s /\ MEM inst.inst_opcode [MLOAD;ILOAD] /\
  step_inst k C inst s = OK s1 ==>
  ?p out x y. inst.inst_operands = [p] /\ inst.inst_outputs = [out] /\
    eval_operand p s = SOME x /\ eval_operand p t = SOME y /\
    s1 = update_var out (mload (w2n x) s) s /\
    step_inst k C' inst t = OK (update_var out (mload (w2n y) t) t) /\
    word_agree_except (mem_word_taint tn.t_mem (w2n x))
      (mload (w2n x) s) (mload (w2n y) t)
Proof
  strip_tac >>
  qpat_x_assum `step_inst _ _ _ _ = _` mp_tac >>
  fs[] >>
  simp[step_inst_non_invoke, step_inst_base_opcode_eqs, exec_read1_def] >>
  simp[AllCaseEqs()] >>
  strip_tac >>
  `MEM inst.inst_opcode [MLOAD;ILOAD]` by simp[] >>
  drule_all fmp_focus_mem_word_read >> strip_tac >>
  metis_tac[]
QED

Theorem fmp_mem_word_step:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\ ~decode_stop G tn fn s /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  ~in_revert_forward fn s /\ MEM inst.inst_opcode [MLOAD;ILOAD] /\
  step_inst k C inst s = OK s1 ==>
  ?p out x y. inst.inst_operands = [p] /\ inst.inst_outputs = [out] /\
    eval_operand p s = SOME x /\ eval_operand p t = SOME y /\
    s1 = update_var out (mload (w2n x) s) s /\
    step_inst k C' inst t = OK (update_var out (mload (w2n y) t) t) /\
    word_agree_except (mem_word_taint tn.t_mem (w2n x))
      (mload (w2n x) s) (mload (w2n y) t)
Proof
  strip_tac >>
  `MEM inst.inst_opcode [MLOAD; ILOAD; SHA3]` by fs[MEM] >>
  drule_all fmp_stage_memory_read_facts >> strip_tac >>
  drule_all fmp_focus_mem_word_step >> disch_then (qspec_then `C'` strip_assume_tac) >>
  metis_tac[]
QED

Theorem fmp_focus_mem_sha3_step[local]:
  FDOM G SUBSET fn_pv P fn /\ ptr_use_static_o2_ok P (fn_pv P fn) inst /\
  wf_function fn /\ all_reachable fn /\ opaque_use_ok fn /\ active_inst fn inst s /\
  taint_ok fn tn inst s /\ fmp_sites_ok sm fmp0 raw0 lo s.vs_fmp /\ lo < dimword (:256) /\
  fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 eb elo lo restored
    fn fn' PG G tn.t_var s t /\
  access_ok ceiling G fn inst s /\
  ld_memory_agree (fmp_ld_sites sm) ceiling tn.t_mem s.vs_memory t.vs_memory /\
  ~in_revert_forward fn s /\ inst.inst_opcode = SHA3 /\
  step_inst k C inst s = OK s1 ==>
  ?out w. inst.inst_outputs = [out] /\ s1 = update_var out w s /\
    step_inst k C' inst t = OK (update_var out w t)
Proof
  strip_tac >>
  qpat_x_assum `step_inst _ _ _ _ = _` mp_tac >>
  simp[step_inst_non_invoke, step_inst_base_opcode_eqs] >>
  simp[AllCaseEqs()] >> strip_tac >> gvs[] >>
  drule_all fmp_focus_mem_sha3_read >> strip_tac >>
  fs[read_memory_def] >> metis_tac[]
QED

Theorem fmp_mem_sha3_step:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\ ~decode_stop G tn fn s /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  ~in_revert_forward fn s /\ inst.inst_opcode = SHA3 /\
  step_inst k C inst s = OK s1 ==>
  ?out w. inst.inst_outputs = [out] /\ s1 = update_var out w s /\
    step_inst k C' inst t = OK (update_var out w t)
Proof
  strip_tac >>
  `MEM inst.inst_opcode [MLOAD; ILOAD; SHA3]` by fs[MEM] >>
  drule_all fmp_stage_memory_read_facts >> strip_tac >>
  drule_all fmp_focus_mem_sha3_step >> disch_then (qspec_then `C'` strip_assume_tac) >>
  metis_tac[]
QED

Theorem fmp_mem_read_ghost:
  MEM inst.inst_opcode [MLOAD;ILOAD;SHA3] /\ inst.inst_outputs = [out] ==>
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

Theorem fmp_focus_mem_reads_update:
  FDOM G SUBSET fn_pv P fn /\ ptr_use_static_o2_ok P (fn_pv P fn) inst /\
  wf_function fn /\ all_reachable fn /\ opaque_use_ok fn /\ active_inst fn inst s /\
  taint_ok fn tn inst s /\ fmp_sites_ok sm fmp0 raw0 lo s.vs_fmp /\ lo < dimword (:256) /\
  fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 eb elo lo restored
    fn fn' PG G tn.t_var s t /\
  access_ok ceiling G fn inst s /\
  ld_memory_agree (fmp_ld_sites sm) ceiling tn.t_mem s.vs_memory t.vs_memory /\
  ~in_revert_forward fn s /\ MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
  step_inst k C inst s = r /\ terminates r ==>
  ?out a b. inst.inst_outputs = [out] /\
    r = OK (update_var out a s) /\ step_inst k C' inst t = OK (update_var out b t) /\
    word_agree_except (out_taint tn inst s) a b
Proof
  strip_tac >>
  `?s1. r = OK s1` by
    (qpat_x_assum `step_inst _ _ _ _ = _` mp_tac >>
     fs[] >> simp[step_inst_non_invoke, step_inst_base_opcode_eqs, exec_read1_def] >>
     gvs[AllCaseEqs(), passSimulationDefsTheory.terminates_def] >>
     strip_tac >> gvs[]) >>
  qpat_x_assum `r = OK _` SUBST_ALL_TAC >>
  `?out a b. inst.inst_outputs = [out] /\ s1 = update_var out a s /\
    step_inst k C' inst t = OK (update_var out b t) /\
    word_agree_except (out_taint tn inst s) a b` by
    (Cases_on `inst.inst_opcode = SHA3`
     >- (drule_all fmp_focus_mem_sha3_step >> disch_then (qspec_then `C'` strip_assume_tac) >>
         qexistsl_tac [`out`,`w`,`w`] >> simp[word_agree_except_def]) >>
     `MEM inst.inst_opcode [MLOAD;ILOAD]` by fs[] >>
     drule_all fmp_focus_mem_word_step >> disch_then (qspec_then `C'` strip_assume_tac) >>
     qexistsl_tac [`out`,`mload (w2n x) s`,`mload (w2n y) t`] >>
     fs[out_taint_def]) >>
  qexistsl [`out`, `a`, `b`] >> simp[GSYM word_agree_except_def] >> gvs[]
QED

Theorem fmp_mem_reads_sim:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  ~s.vs_halted /\ ~in_revert_forward fn s /\
  frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\ ~decode_stop G tn fn s /\
  MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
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
  drule_all fmp_stage_memory_read_facts >> strip_tac >>
  drule_all fmp_focus_mem_reads_update >>
  disch_then (qspec_then `C'` strip_assume_tac) >>
  qpat_x_assum `r = _` SUBST_ALL_TAC >> simp[] >>
  qexistsl_tac [`k`,`update_var out b t`] >> simp[] >>
  drule_all fmp_mem_read_ghost >> strip_tac >>
  gvs[] >>
  simp[update_var_def, FLOOKUP_UPDATE, FLOOKUP_DRESTRICT, op_taint_def,
       fmp_value_rel_def, ld_value_agree_scalar] >>
  fs[ld_shared_agree_def, update_var_def] >> metis_tac[]
QED
