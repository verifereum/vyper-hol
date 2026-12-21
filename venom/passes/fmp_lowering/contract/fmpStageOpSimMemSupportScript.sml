(* Operand and range interfaces for FMP memory simulation. *)
Theory fmpStageOpSimMemSupport
Ancestors
  fmpStagePointRanges[qualified]
  fmpStageOpBase fmpStageRel fmpStageFocus fmpLowerSequenceExec o1ComposeSupport
  o1PassContract o1LowerDloadAddressArithmetic o1LowerDloadRelocationKernel
  memLocDefs contextCodegenRel o1LowerDloadRangeTransport unitShapeDefs
  o1LowerDloadJointRelation ptrDiscipline venomState words finite_map pred_set list

Theorem fmp_mem_operand_range:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  inst.inst_opcode <> PHI /\ inst.inst_opcode <> SETFMP /\ MEM op inst.inst_operands /\
  (!v. op = Var v ==> ~retpc_var fn v) /\
  op_taint tn op = {} /\ eval_operand op s = SOME x /\
  (len <> 0 /\ (eom < w2n x+len \/ op_prov G op <> NONE) ==>
   ?v b z. op = Var v /\ FLOOKUP G v = SOME (b,z) /\
     b <= w2n x /\ w2n x+len <= b+z) ==>
  ?y. eval_operand op t = SOME y /\
    (len=0 \/ (w2n x=w2n y /\ w2n x+len<=eom) \/
     (?id b c z j. FLOOKUP (fmp_ld_sites sm) id = SOME (b,c,z) /\
       j+len<=z /\ w2n x=b+j /\ w2n y=c+j))
Proof
  strip_tac >> drule_all fmp_stage_frame_facts >> strip_tac >>
  `wf_function fn` by fs[o1_fn_shape_def] >>
  drule_all fmpStagePointRangesTheory.fmp_mem_operand_range_point >> simp[]
QED

Theorem fmp_frame_clean_read:
  wf_function fn /\ all_reachable fn /\ opaque_use_ok fn /\ active_inst fn inst s /\
  fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 eb elo lo restored
    fn fn' PG G tn.t_var s t /\
  fmp_sites_ok sm fmp0 raw0 lo s.vs_fmp /\ lo < dimword (:256) /\
  access_ok ceiling G fn inst s /\ taint_ok fn tn inst s /\
  ld_memory_agree (fmp_ld_sites sm) ceiling tn.t_mem s.vs_memory t.vs_memory /\
  ~in_revert_forward fn s /\ ~MEM inst.inst_opcode [MLOAD; ILOAD; MCOPY; RETURN] /\
  mem_read_ops inst = SOME ops /\ ops.iao_ofst = p /\
  MEM p inst.inst_operands /\ MEM (w2n x,len) (source_memory_read_ranges inst s) /\
  op_taint tn p = {} /\ eval_operand p s = SOME x ==>
  ?y. eval_operand p t = SOME y /\
    read_memory (w2n x) len s = read_memory (w2n y) len t
Proof
  strip_tac >>
  `inst.inst_opcode <> PHI /\ inst.inst_opcode <> SETFMP /\ (!v. ~retpc_use_ok inst v)` by
    (Cases_on `inst.inst_opcode` >> fs[mem_read_ops_def, retpc_use_ok_def]) >>
  `!v. p = Var v ==> ~retpc_var fn v` by metis_tac[opaque_use_ok_retpc_use, contextActiveInstPropsTheory.active_inst_mem_fn_insts] >>
  `len <> 0 /\ (ceiling < w2n x+len \/ op_prov G p <> NONE) ==>
     ?v b z. p = Var v /\ FLOOKUP G v = SOME (b,z) /\
       b <= w2n x /\ w2n x+len <= b+z` by
    (simp[] >> strip_tac >> fs[access_ok_def] >> metis_tac[]) >>
  drule_all fmp_frame_operand_at >> simp[] >> strip_tac >>
  drule_all fmpStagePointRangesTheory.fmp_mem_value_range >>
  disch_then assume_tac >>
  qexists_tac `y` >> simp[] >>
  irule LIST_EQ >> simp[ld_read_memory_length] >> rpt strip_tac >>
  rename1 `k < len` >>
  `w2n x + k NOTIN tn.t_mem` by
    (qpat_assum `taint_ok _ _ _ _`
       (qspecl_then [`w2n x`, `len`, `w2n x+k`] mp_tac o
        CONJUNCT2 o REWRITE_RULE [taint_ok_def]) >>
     simp[] >> fs[MEM]) >>
  irule ld_memory_agree_slice_element >> simp[] >>
  qexistsl_tac [`ceiling:num`, `tn.t_mem`, `fmp_ld_sites sm`] >>
  gvs[arithmeticTheory.ADD_COMM] >> metis_tac[]
QED

Theorem fmp_mem_clean_read:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\ ~decode_stop G tn fn s /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  ~in_revert_forward fn s /\ ~MEM inst.inst_opcode [MLOAD; ILOAD; MCOPY; RETURN] /\
  mem_read_ops inst = SOME ops /\ ops.iao_ofst = p /\
  MEM p inst.inst_operands /\ MEM (w2n x,len) (source_memory_read_ranges inst s) /\
  op_taint tn p = {} /\ eval_operand p s = SOME x ==>
  ?y. eval_operand p t = SOME y /\
    read_memory (w2n x) len s = read_memory (w2n y) len t
Proof
  strip_tac >> drule_all fmp_stage_frame_facts >> strip_tac >>
  `wf_function fn /\ all_reachable fn /\ opaque_use_ok fn` by
    fs[o1_fn_shape_def, fn_shape_ok_def, make_ssa_input_ok_def] >>
  `taint_ok fn tn inst s` by metis_tac[] >>
  drule_all fmp_stage_frame_point_rel >>
  disch_then (strip_assume_tac o REWRITE_RULE [fmp_stage_point_rel_def]) >>
  drule fmp_mem_frontier_bound >> strip_tac >>
  qpat_x_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SRULE [fmp_stage_rel_focus_iff, fmp_focus_rel_at_def]) >>
  drule_all fmp_frame_clean_read >> simp[]
QED

Theorem fmp_mem_operand_clean:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  inst.inst_opcode <> PHI /\ inst.inst_opcode <> SETFMP /\ MEM op inst.inst_operands /\
  (!v. op = Var v ==> ~retpc_var fn v) /\
  op_prov G op = NONE /\ op_taint tn op = {} /\
  eval_operand op s = SOME x ==>
  eval_operand op t = SOME x
Proof
  metis_tac[fmp_stage_operand, fmpStagePointRangesTheory.fmp_mem_value_clean]
QED

Theorem fmp_mem_geometry:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts ==>
  ?floor. fmp_locked_floor C' fmp0 raw0 fn s lo stk ts floor /\
    ld_joint_geometry (fmp_ld_sites sm) FEMPTY (fmp_memory_ceiling eom floor)
      (MAP FST (SET_TO_LIST (FDOM (fmp_ld_sites sm))))
Proof
  metis_tac[fmpStagePointRangesTheory.fmp_mem_geometry_phase]
QED
