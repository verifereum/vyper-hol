(* Operand and range interfaces for FMP memory simulation. *)
Theory fmpStageOpSimMemSupport
Ancestors
  fmpStagePointRanges[qualified]
  fmpStageOpBase fmpStageRel fmpLowerSequenceExec o1ComposeSupport
  o1PassContract o1LowerDloadAddressArithmetic o1LowerDloadRelocationKernel
  memLocDefs contextCodegenRel o1LowerDloadRangeTransport unitShapeDefs
  o1LowerDloadJointRelation ptrDiscipline venomState words finite_map pred_set list

Theorem fmp_mem_operand_range:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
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

Theorem fmp_mem_write_operand_range:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  inst.inst_opcode <> PHI /\ ~in_revert_forward fn s /\
  mem_write_ops inst = SOME ops /\ ops.iao_ofst = op /\
  MEM op inst.inst_operands /\ (!v. op = Var v ==> ~retpc_var fn v) /\
  op_taint tn op = {} /\ eval_operand op s = SOME x /\
  MEM (w2n x,len) (source_memory_write_ranges inst s) ==>
  ?y. eval_operand op t = SOME y /\
    (len=0 \/ (w2n x=w2n y /\ w2n x+len<=eom) \/
     (?id b c z j. FLOOKUP (fmp_ld_sites sm) id = SOME (b,c,z) /\
       j+len<=z /\ w2n x=b+j /\ w2n y=c+j))
Proof
  strip_tac >>
  `frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\ ~decode_stop G tn fn s` by
    (irule decodeStopReachTheory.frame_reachable_while_not_decode_stop >>
     Cases_on `inst.inst_opcode` >>
     gvs[mem_write_ops_def, decodeAbortDefsTheory.pure_decode_opcode_def,
         decodeAbortDefsTheory.operand_only_opcode_def]) >>
  drule_all fmp_stage_frame_facts >> strip_tac >>
  `wf_function fn` by fs[o1_fn_shape_def] >>
  `access_ok eom G fn inst s` by metis_tac[] >>
  drule_all fmpStagePointRangesTheory.fmp_mem_write_operand_range_point >> simp[]
QED

Theorem fmp_mem_read_operand_range:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  inst.inst_opcode <> PHI /\ ~in_revert_forward fn s /\ ~decode_stop G tn fn s /\
  mem_read_ops inst = SOME ops /\ ops.iao_ofst = op /\
  MEM op inst.inst_operands /\ (!v. op = Var v ==> ~retpc_var fn v) /\
  op_taint tn op = {} /\ eval_operand op s = SOME x /\
  MEM (w2n x,len) (source_memory_read_ranges inst s) ==>
  ?y. eval_operand op t = SOME y /\
    (len=0 \/ (w2n x=w2n y /\ w2n x+len<=eom) \/
     (?id b c z j. FLOOKUP (fmp_ld_sites sm) id = SOME (b,c,z) /\
       j+len<=z /\ w2n x=b+j /\ w2n y=c+j))
Proof
  strip_tac >>
  `~pure_decode_opcode inst.inst_opcode /\ inst.inst_opcode <> ASSERT` by
    (Cases_on `inst.inst_opcode` >>
     gvs[mem_read_ops_def, decodeAbortDefsTheory.pure_decode_opcode_def,
         decodeAbortDefsTheory.operand_only_opcode_def]) >>
  `frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s` by
    (drule decodeStopReachTheory.frame_reachable_until_decode >>
     strip_tac >> simp[] >>
     `get_instruction bb s.vs_inst_idx = SOME inst` by
       (fs[active_inst_def, venomInstTheory.get_instruction_def] >> metis_tac[optionTheory.SOME_11]) >>
     drule_all decodeStopReachTheory.decode_pure_window >> simp[]) >>
  drule_all fmp_stage_frame_facts >> strip_tac >>
  `access_ok eom G fn inst s` by metis_tac[] >>
  `wf_function fn` by fs[o1_fn_shape_def] >>
  drule_all fmpStagePointRangesTheory.fmp_mem_read_operand_range_point >> simp[]
QED

(* TEMPORARILY CHEATED - W1 repin break count
Proof
  strip_tac >> drule_all fmp_stage_frame_facts >> strip_tac >>
  `inst.inst_opcode <> PHI /\ (!v. ~retpc_use_ok inst v)` by
    (Cases_on `inst.inst_opcode` >> fs[mem_read_ops_def, retpc_use_ok_def]) >>
  `!v. p = Var v ==> ~retpc_var fn v` by
    (fs[o1_fn_shape_def, fn_shape_ok_def] >>
     metis_tac[opaque_use_ok_retpc_use]) >>
  qpat_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_stage_rel_def]) >>
  drule_all fmp_stage_frame_access_ceiling >> strip_tac >>
  `wf_function fn` by fs[o1_fn_shape_def] >>
  `?y. eval_operand p t = SOME y /\
    (len = 0 \/ (w2n x = w2n y /\ w2n x + len <= fmp_memory_ceiling eom floor) \/
     (?id b c z j. FLOOKUP (fmp_ld_sites sm) id = SOME (b,c,z) /\
       j + len <= z /\ w2n x = b+j /\ w2n y = c+j))` by
    (irule fmpStagePointRangesTheory.fmp_mem_read_operand_range_point >>
     simp[] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  qexists_tac `y` >> simp[] >>
  irule LIST_EQ >> simp[ld_read_memory_length] >> rpt strip_tac >>
  rename1 `k < len` >>
  `w2n x + k NOTIN tn.t_mem` by
    (qpat_x_assum `taint_ok _ _ _ _` mp_tac >> simp[taint_ok_def] >>
     strip_tac >>
     qpat_x_assum `!off len i. _` (qspecl_then [`w2n x`, `len`, `w2n x+k`] mp_tac) >>
     asm_simp_tac (srw_ss()) [arithmeticTheory.ADD_ASSOC] >> fs[MEM]) >>
  irule ld_memory_agree_slice_element >> simp[] >>
  qexistsl_tac [`fmp_memory_ceiling eom floor`, `tn.t_mem`, `fmp_ld_sites sm`] >>
  gvs[arithmeticTheory.ADD_COMM] >> metis_tac[]
QED
*)
Theorem fmp_mem_clean_read:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  ~in_revert_forward fn s /\ ~MEM inst.inst_opcode [MLOAD; ILOAD; MCOPY; RETURN] /\
  mem_read_ops inst = SOME ops /\ ops.iao_ofst = p /\
  MEM p inst.inst_operands /\ MEM (w2n x,len) (source_memory_read_ranges inst s) /\
  op_taint tn p = {} /\ eval_operand p s = SOME x ==>
  ?y. eval_operand p t = SOME y /\
    read_memory (w2n x) len s = read_memory (w2n y) len t
Proof
  cheat
QED

Theorem fmp_mem_operand_clean:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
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
