(* Word and byte writes in the FMP stage simulation. *)
Theory fmpStageOpSimMemWrites
Ancestors
  decodeStopReach decodeAbortDefs
  fmpStageOpSimMemSupport fmpStageOpSimMemReads fmpStagePointRanges[qualified]
  fmpStageOpBase fmpStageRel fmpStageFocus contextActiveInstProps
  o1LowerDloadRangeTransport o1LowerDloadMemoryConsumer o1LowerDloadShared
  o1LowerDloadRelocationKernel o1PassContract ptrDiscipline ptrStaticDiscipline
  contextCodegenRel codegenRel unitShapeDefs venomExecSemantics venomWf
  venomState venomInst memLocDefs pointerConfinedDefs words byte finite_map pred_set list

Theorem fmp_mem_store_value_prov[local]:
  FDOM G SUBSET fn_pv P fn /\ ptr_use_static_o2_ok P (fn_pv P fn) inst /\
  MEM inst.inst_opcode [MSTORE;MSTORE8] /\ inst.inst_operands = [p;vop] ==>
  op_prov G vop = NONE
Proof
  strip_tac >>
  Cases_on `vop` >> simp[op_prov_def] >>
  rename1 `FLOOKUP G v` >> Cases_on `FLOOKUP G v` >> simp[] >>
  `v IN fn_pv P fn` by (fs[SUBSET_DEF, FLOOKUP_DEF] >> metis_tac[]) >>
  gvs[ptr_use_static_o2_ok_def, ptr_addr_only_def, is_pointer_preserving_op_def,
      mem_read_ops_def, mem_write_ops_def] >>
  Cases_on `p = Var v` >> gvs[]
QED

Theorem fmp_focus_mem_store_operands[local]:
  wf_function fn /\ all_reachable fn /\ opaque_use_ok fn /\ active_inst fn inst s /\
  taint_ok fn tn inst s /\ FDOM G SUBSET fn_pv P fn /\ ptr_use_static_o2_ok P (fn_pv P fn) inst /\
  fmp_sites_ok sm fmp0 raw0 lo s.vs_fmp /\ lo < dimword (:256) /\
  fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 eb elo lo restored
    fn fn' PG G tn.t_var s t /\
  access_ok ceiling G fn inst s /\
  ~in_revert_forward fn s /\ MEM inst.inst_opcode [MSTORE;MSTORE8] /\
  inst.inst_operands = [p;vop] /\
  eval_operand p s = SOME x /\ eval_operand vop s = SOME v ==>
  ?y w. eval_operand p t = SOME y /\ eval_operand vop t = SOME w /\
    word_agree_except (op_taint tn vop) v w /\
    (inst.inst_opcode = MSTORE8 ==> v = w) /\
    ((w2n x=w2n y /\ w2n x+(if inst.inst_opcode=MSTORE then 32 else 1)<=ceiling) \/
     (?id b c z j. FLOOKUP (fmp_ld_sites sm) id = SOME (b,c,z) /\
       j+(if inst.inst_opcode=MSTORE then 32 else 1)<=z /\
       w2n x=b+j /\ w2n y=c+j))
Proof
  strip_tac >>
  `inst.inst_opcode <> SETFMP` by fs[MEM] >>
  `op_taint tn p = {}` by (fs[taint_ok_def] >> gvs[] >> metis_tac[]) >>
  `!v. ~retpc_use_ok inst v` by gvs[retpc_use_ok_def] >>
  `!v. p = Var v ==> ~retpc_var fn v` by
    (metis_tac[opaque_use_ok_retpc_use, active_inst_mem_fn_insts, MEM]) >>
  `!v. vop = Var v ==> ~retpc_var fn v` by
    (metis_tac[opaque_use_ok_retpc_use, active_inst_mem_fn_insts, MEM]) >>
  `op_prov G vop = NONE` by metis_tac[fmp_mem_store_value_prov] >>
  `?w. eval_operand vop t = SOME w /\
       fmp_value_rel sm NONE (op_taint tn vop) v w` by
    (`MEM vop inst.inst_operands /\ inst.inst_opcode <> PHI` by gvs[] >>
     drule_all fmp_frame_operand_at >> simp[]) >>
  `word_agree_except (op_taint tn vop) v w` by
    fs[fmp_value_rel_def, ld_value_agree_scalar] >>
  `inst.inst_opcode = MSTORE8 ==> v=w` by
    (strip_tac >> `op_taint tn vop = {}` by
      (fs[taint_ok_def] >> gvs[] >> metis_tac[]) >>
     metis_tac[fmpStagePointRangesTheory.fmp_mem_value_clean]) >>
  `MEM p inst.inst_operands /\ inst.inst_opcode <> PHI` by gvs[] >>
  `mem_write_ops inst = SOME <|iao_ofst := p;
      iao_size := SOME (Lit (if inst.inst_opcode=MSTORE then 32w else 1w));
      iao_max_size := SOME (Lit (if inst.inst_opcode=MSTORE then 32w else 1w))|>` by
    (fs[] >> simp[mem_write_ops_def]) >>
  `MEM (w2n x,if inst.inst_opcode=MSTORE then 32 else 1)
       (source_memory_write_ranges inst s)` by
    (fs[] >> simp[source_memory_write_ranges_def, fixed_source_write_range_def]) >>
  `(<|iao_ofst := p;
      iao_size := SOME (Lit (if inst.inst_opcode=MSTORE then 32w else 1w));
      iao_max_size := SOME (Lit (if inst.inst_opcode=MSTORE then 32w else 1w))|> : inst_access_ops).iao_ofst = p` by simp[] >>
  drule_all fmpStagePointRangesTheory.fmp_frame_write_operand_range >>
  Cases_on `inst.inst_opcode = MSTORE` >> simp[]
QED

Theorem fmp_mem_store_operands:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  access_ok (fmp_memory_ceiling eom floor) G fn inst s /\
  ~in_revert_forward fn s /\ MEM inst.inst_opcode [MSTORE;MSTORE8] /\
  inst.inst_operands = [p;vop] /\
  eval_operand p s = SOME x /\ eval_operand vop s = SOME v ==>
  ?y w. eval_operand p t = SOME y /\ eval_operand vop t = SOME w /\
    word_agree_except (op_taint tn vop) v w /\
    (inst.inst_opcode = MSTORE8 ==> v = w) /\
    ((w2n x=w2n y /\ w2n x+(if inst.inst_opcode=MSTORE then 32 else 1)<=fmp_memory_ceiling eom floor) \/
     (?id b c z j. FLOOKUP (fmp_ld_sites sm) id = SOME (b,c,z) /\
       j+(if inst.inst_opcode=MSTORE then 32 else 1)<=z /\
       w2n x=b+j /\ w2n y=c+j))
Proof
  strip_tac >>
  `inst.inst_opcode <> SETFMP` by fs[MEM] >>
  `frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\ ~decode_stop G tn fn s` by
    (irule decodeStopReachTheory.frame_reachable_while_not_decode_stop >>
     gvs[MEM, decodeAbortDefsTheory.pure_decode_opcode_def,
         decodeAbortDefsTheory.operand_only_opcode_def] >> metis_tac[]) >>
  drule_all fmp_stage_frame_facts >> strip_tac >>
  `wf_function fn /\ all_reachable fn /\ opaque_use_ok fn` by
    fs[o1_fn_shape_def, fn_shape_ok_def, make_ssa_input_ok_def] >>
  `taint_ok fn tn inst s` by metis_tac[] >>
  `FDOM G SUBSET fn_pv P fn` by
    (drule fmp_stage_prov_support >> disch_then (qspec_then `P` mp_tac) >> simp[]) >>
  `ptr_use_static_o2_ok P (fn_pv P fn) inst` by
    (irule fmp_static_use_retained >> fs[EVERY_MEM]) >>
  `lo < dimword (:256)` by metis_tac[fmp_mem_frontier_bound] >>
  qpat_x_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SRULE [fmp_stage_rel_focus_iff, fmp_focus_rel_at_def]) >>
  drule_all fmp_focus_mem_store_operands >> simp[]
QED

Theorem fmp_focus_mstore_agree:
  ld_joint_geometry (fmp_ld_sites sm) FEMPTY ceiling
    (MAP FST (SET_TO_LIST (FDOM (fmp_ld_sites sm)))) /\
  ld_memory_agree (fmp_ld_sites sm) (ceiling) tn.t_mem
    s.vs_memory t.vs_memory /\
  word_agree_except m v w /\
  ((a=c /\ a+32<=ceiling) \/
   (?id b d z j. FLOOKUP (fmp_ld_sites sm) id = SOME (b,d,z) /\
     j+32<=z /\ a=b+j /\ c=d+j)) /\
  mask = ((tn.t_mem DIFF {i | a<=i /\ i<a+32}) UNION {a+k | k IN m}) ==>
  ld_memory_agree (fmp_ld_sites sm) (ceiling) mask
    (mstore a v s).vs_memory (mstore c w t).vs_memory
Proof
  strip_tac >> qpat_x_assum `mask = _` SUBST_ALL_TAC >>
  `ld_memory_agree (fmp_ld_sites sm) (ceiling)
    ((tn.t_mem DIFF {i | a<=i /\ i<a+32}) UNION {a+k | k<32 /\ k IN m})
    (write_memory_with_expansion a (word_to_bytes v T) s).vs_memory
    (write_memory_with_expansion c (word_to_bytes w T) t).vs_memory` by
    (irule ld_memory_agree_write_geometry >>
     goal_assum (drule_at Any) >>
     simp[LENGTH_word_to_bytes, dimword_def] >>
     fs[word_agree_except_def] >> metis_tac[]) >>
  gvs[mstore_def, write_memory_with_expansion_def,
     LENGTH_word_to_bytes, dimword_def] >>
  irule ld_memory_agree_mono >> goal_assum (drule_at Any) >>
  simp[SUBSET_DEF] >> metis_tac[]
QED

Theorem fmp_mem_mstore_agree:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  fmp_locked_floor C' fmp0 raw0 fn s lo stk ts floor /\
  (case floor of NONE => sm = FEMPTY | SOME seed => fmp_sites_ok sm seed raw0 lo s.vs_fmp) /\
  ld_memory_agree (fmp_ld_sites sm) (fmp_memory_ceiling eom floor) tn.t_mem
    s.vs_memory t.vs_memory /\
  word_agree_except m v w /\
  ((a=c /\ a+32<=fmp_memory_ceiling eom floor) \/
   (?id b d z j. FLOOKUP (fmp_ld_sites sm) id = SOME (b,d,z) /\
     j+32<=z /\ a=b+j /\ c=d+j)) /\
  mask = ((tn.t_mem DIFF {i | a<=i /\ i<a+32}) UNION {a+k | k IN m}) ==>
  ld_memory_agree (fmp_ld_sites sm) (fmp_memory_ceiling eom floor) mask
    (mstore a v s).vs_memory (mstore c w t).vs_memory
Proof
  strip_tac >> irule fmp_focus_mstore_agree >> simp[] >>
  drule fmp_mem_frontier_bound >> strip_tac >>
  metis_tac[fmpStagePointRangesTheory.fmp_mem_geometry_locked]
QED

Theorem fmp_focus_mstore8_agree[local]:
  ld_joint_geometry (fmp_ld_sites sm) FEMPTY ceiling
    (MAP FST (SET_TO_LIST (FDOM (fmp_ld_sites sm)))) /\
  ld_memory_agree (fmp_ld_sites sm) (ceiling) tn.t_mem
    s.vs_memory t.vs_memory /\
  ((a=c /\ a+1<=ceiling) \/
   (?id b d z j. FLOOKUP (fmp_ld_sites sm) id = SOME (b,d,z) /\
     j+1<=z /\ a=b+j /\ c=d+j)) /\
  mask = (tn.t_mem DIFF {i | a<=i /\ i<a+1}) ==>
  ld_memory_agree (fmp_ld_sites sm) (ceiling) mask
    (mstore8 a v s).vs_memory (mstore8 c v t).vs_memory
Proof
  strip_tac >> qpat_x_assum `mask = _` SUBST_ALL_TAC >>
  `ld_memory_agree (fmp_ld_sites sm) (ceiling)
    (tn.t_mem DIFF {i | a<=i /\ i<a+LENGTH [(w2w v : word8)]})
    (write_memory_with_expansion a [(w2w v : word8)] s).vs_memory
    (write_memory_with_expansion c [(w2w v : word8)] t).vs_memory` by
    (irule ld_memory_agree_clean_write >>
     goal_assum (drule_at Any) >> simp[] >> metis_tac[]) >>
  gvs[mstore8_def, write_memory_with_expansion_def]
QED

Theorem fmp_mem_mstore8_agree:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  fmp_locked_floor C' fmp0 raw0 fn s lo stk ts floor /\
  (case floor of NONE => sm = FEMPTY | SOME seed => fmp_sites_ok sm seed raw0 lo s.vs_fmp) /\
  ld_memory_agree (fmp_ld_sites sm) (fmp_memory_ceiling eom floor) tn.t_mem
    s.vs_memory t.vs_memory /\
  ((a=c /\ a+1<=fmp_memory_ceiling eom floor) \/
   (?id b d z j. FLOOKUP (fmp_ld_sites sm) id = SOME (b,d,z) /\
     j+1<=z /\ a=b+j /\ c=d+j)) /\
  mask = (tn.t_mem DIFF {i | a<=i /\ i<a+1}) ==>
  ld_memory_agree (fmp_ld_sites sm) (fmp_memory_ceiling eom floor) mask
    (mstore8 a v s).vs_memory (mstore8 c v t).vs_memory
Proof
  strip_tac >> irule fmp_focus_mstore8_agree >> simp[] >>
  drule fmp_mem_frontier_bound >> strip_tac >>
  metis_tac[fmpStagePointRangesTheory.fmp_mem_geometry_locked]
QED

Theorem fmp_focus_mem_store_step:
  wf_function fn /\ all_reachable fn /\ opaque_use_ok fn /\ active_inst fn inst s /\
  taint_ok fn tn inst s /\ FDOM G SUBSET fn_pv P fn /\ ptr_use_static_o2_ok P (fn_pv P fn) inst /\
  fmp_sites_ok sm fmp0 raw0 lo s.vs_fmp /\ lo < dimword (:256) /\
  fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 eb elo lo restored
    fn fn' PG G tn.t_var s t /\
  access_ok ceiling G fn inst s /\
  ld_joint_geometry (fmp_ld_sites sm) FEMPTY ceiling
    (MAP FST (SET_TO_LIST (FDOM (fmp_ld_sites sm)))) /\
  ld_memory_agree (fmp_ld_sites sm) ceiling tn.t_mem s.vs_memory t.vs_memory /\
  ~in_revert_forward fn s /\ MEM inst.inst_opcode [MSTORE;MSTORE8] /\
  step_inst k C inst s = OK s1 ==>
  ?t1. step_inst k C' inst t = OK t1 /\
    s1 = s with vs_memory := s1.vs_memory /\
    t1 = t with vs_memory := t1.vs_memory /\
    ld_memory_agree (fmp_ld_sites sm) ceiling (mem_taint tn inst s s1)
      s1.vs_memory t1.vs_memory
Proof
  strip_tac >>
  (qpat_x_assum `step_inst _ _ _ _ = _` mp_tac >> fs[] >>
  simp[step_inst_non_invoke, step_inst_base_opcode_eqs, exec_write2_def] >>
  simp[AllCaseEqs()] >> strip_tac >> gvs[] >>
  rename1 `inst.inst_operands = [p;vop]` >>
  rename1 `eval_operand p s = SOME x` >>
  rename1 `eval_operand vop s = SOME v` >>
  `MEM inst.inst_opcode [MSTORE;MSTORE8]` by simp[] >>
  drule_all fmp_focus_mem_store_operands >>
  disch_then (qx_choosel_then [`y`, `w`] (MAP_EVERY assume_tac o CONJUNCTS)))
  >- (simp[] >>
      `mem_taint tn inst s (mstore (w2n x) v s) =
        ((tn.t_mem DIFF {i | w2n x<=i /\ i<w2n x+32}) UNION
         {w2n x+k | k IN op_taint tn vop})` by
        (irule ld_mem_taint_mstore >> simp[] >> metis_tac[w2n_lt]) >>
      (conj_tac >- simp[mstore_def] >>
       conj_tac >- simp[mstore_def] >>
       mp_tac (Q.INST [`a` |-> `w2n (x : bytes32)`, `c` |-> `w2n (y : bytes32)`,
         `v` |-> `v`, `w` |-> `w`, `s` |-> `s`, `t` |-> `t`, `sm` |-> `sm`,
         `ceiling` |-> `ceiling`, `tn` |-> `tn`, `m` |-> `op_taint tn vop`,
         `mask` |-> `mem_taint tn inst s (mstore (w2n (x : bytes32)) v s)`]
         fmp_focus_mstore_agree) >>
       impl_tac >- (fs[] >> metis_tac[]) >> simp[])) >>
  qpat_assum `inst.inst_opcode = MSTORE8`
    (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th]) >> assume_tac th) >>
  simp[] >>
  qpat_x_assum `v = w` (SUBST_ALL_TAC o SYM) >>
  `mem_taint tn inst s (mstore8 (w2n x) v s) =
      tn.t_mem DIFF {i | w2n x<=i /\ i<w2n x+1}` by
    (simp[mem_taint_def, step_writes_def, source_memory_write_ranges_def,
         fixed_source_write_range_def, written_taint_def, new_site_bytes_def,
         mstore8_def, range_bytes_def, FLOOKUP_DEF, EXTENSION] >> metis_tac[]) >>
  (conj_tac >- simp[mstore8_def] >>
   conj_tac >- simp[mstore8_def] >>
   mp_tac (Q.INST [`a` |-> `w2n (x : bytes32)`, `c` |-> `w2n (y : bytes32)`,
     `v` |-> `v`, `s` |-> `s`, `t` |-> `t`, `sm` |-> `sm`,
     `ceiling` |-> `ceiling`, `tn` |-> `tn`,
     `mask` |-> `mem_taint tn inst s (mstore8 (w2n (x : bytes32)) v s)`]
     fmp_focus_mstore8_agree) >>
   impl_tac >- (fs[] >> metis_tac[]) >> simp[])
QED

Theorem fmp_mem_store_step:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  ~in_revert_forward fn s /\ MEM inst.inst_opcode [MSTORE;MSTORE8] /\
  step_inst k C inst s = OK s1 ==>
  ?t1. step_inst k C' inst t = OK t1 /\
    ?floor. fmp_locked_floor C' fmp0 raw0 fn s lo stk ts floor /\
      (case floor of NONE => sm = FEMPTY | SOME seed => fmp_sites_ok sm seed raw0 lo s.vs_fmp) /\
      ld_memory_agree (fmp_ld_sites sm) (fmp_memory_ceiling eom floor)
        (mem_taint tn inst s s1) s1.vs_memory t1.vs_memory
Proof
  strip_tac >>
  `inst.inst_opcode <> SETFMP` by fs[MEM] >>
  `frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\ ~decode_stop G tn fn s` by
    (irule decodeStopReachTheory.frame_reachable_while_not_decode_stop >>
     gvs[MEM, decodeAbortDefsTheory.pure_decode_opcode_def,
         decodeAbortDefsTheory.operand_only_opcode_def] >> metis_tac[]) >>
  drule_all fmp_stage_frame_facts >> strip_tac >>
  `wf_function fn /\ all_reachable fn /\ opaque_use_ok fn` by
    fs[o1_fn_shape_def, fn_shape_ok_def, make_ssa_input_ok_def] >>
  `taint_ok fn tn inst s` by metis_tac[] >>
  `FDOM G SUBSET fn_pv P fn` by
    (drule fmp_stage_prov_support >> disch_then (qspec_then `P` mp_tac) >> simp[]) >>
  `ptr_use_static_o2_ok P (fn_pv P fn) inst` by
    (irule fmp_static_use_retained >> fs[EVERY_MEM]) >>
  `lo < dimword (:256)` by metis_tac[fmp_mem_frontier_bound] >>
  qpat_x_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SRULE [fmp_stage_rel_focus_iff, fmp_focus_rel_at_def]) >>
  `access_ok (fmp_memory_ceiling eom floor) G fn inst s` by
    (drule_all fmp_stage_frame_access_ceiling >> simp[]) >>
  `ld_joint_geometry (fmp_ld_sites sm) FEMPTY (fmp_memory_ceiling eom floor)
    (MAP FST (SET_TO_LIST (FDOM (fmp_ld_sites sm))))` by
    metis_tac[fmpStagePointRangesTheory.fmp_mem_geometry_locked] >>
  drule_all fmp_focus_mem_store_step >>
  disch_then (qspec_then `C'` strip_assume_tac) >>
  qexists_tac `t1` >> simp[] >>
  qexists_tac `floor` >> gvs[]
QED

Theorem fmp_mem_store_outputs[local]:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  MEM inst.inst_opcode [MSTORE;MSTORE8] ==> inst.inst_outputs = []
Proof
  strip_tac >>
  `o1_fn_shape C fn /\ MEM inst (fn_insts fn)` by
    metis_tac[fmp_stage_frame_facts] >>
  `inst_wf inst` by
    (fs[o1_fn_shape_def, fn_inst_wf_def, fn_insts_def, fn_insts_blocks_MEM] >>
     metis_tac[]) >>
  fs[] >> gvs[inst_wf_def]
QED

Theorem fmp_mem_store_ghost:
  MEM inst.inst_opcode [MSTORE;MSTORE8] /\ inst.inst_outputs = [] ==>
  step_taint inst s u tn = tn with t_mem := mem_taint tn inst s u
Proof
  strip_tac >> fs[] >>
  simp[step_taint_def, set_var_taint_def, store_taint_def,
       imm_taint_def, adopt_reset_def, taint_component_equality, DRESTRICT_UNIV]
QED

Theorem fmp_mem_store_terminating_result:
  MEM inst.inst_opcode [MSTORE;MSTORE8] /\
  step_inst k C inst s = r /\ terminates r ==> ?s1. r = OK s1
Proof
  strip_tac >>
  qpat_x_assum `step_inst _ _ _ _ = _` mp_tac >> fs[] >>
  simp[step_inst_non_invoke, step_inst_base_opcode_eqs, exec_write2_def] >>
  gvs[AllCaseEqs(), passSimulationDefsTheory.terminates_def] >>
  strip_tac >> gvs[]
QED

Theorem fmp_mem_writes_sim:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  ~s.vs_halted /\ ~in_revert_forward fn s /\
  MEM inst.inst_opcode [MSTORE; MSTORE8] /\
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
  `inst.inst_outputs = []` by metis_tac[fmp_mem_store_outputs] >>
  drule_all fmp_mem_store_terminating_result >> strip_tac >>
  qpat_x_assum `r = OK _` SUBST_ALL_TAC >> simp[] >>
  drule_all fmp_mem_store_step >> strip_tac >>
  qexistsl_tac [`k`,`t1`] >> simp[] >>
  drule_all fmp_mem_store_ghost >> strip_tac >> simp[] >>
  qpat_x_assum `step_inst _ C _ _ = _` mp_tac >>
  qpat_x_assum `step_inst _ C' _ _ = _` mp_tac >> fs[] >>
  simp[step_inst_non_invoke, step_inst_base_opcode_eqs, exec_write2_def] >>
  simp[AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  gvs[mstore_def, mstore8_def, write_memory_with_expansion_def] >>
  fs[fmp_stage_rel_def, ld_shared_agree_def] >>
  metis_tac[]
QED
