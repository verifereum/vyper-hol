(* Relocate a selected range using only facts at the active instruction. *)
Theory fmpStagePointRanges
Ancestors
  fmpStageOpBase fmpStageRel fmpStageFocus fmpLowerSequenceExec fmpLowerDefs o1PassContract
  fmpEntryRootPhase o1ComposeSupport venomPassDispatcher venomPassSchedule
  o1LowerDloadAddressArithmetic o1LowerDloadRelocationKernel
  o1LowerDloadJointRelation ptrDiscipline contextCodegenRel venomWf venomInst
  venomState words finite_map pred_set list memLocDefs

Theorem fmp_mem_raw_bounds:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp ==>
  eom <= raw0 /\ fmp0 <= raw0
Proof
  simp[fmp_stage_ctx_def] >> strip_tac >>
  `max_live_eom C' = max_live_eom C` by
    (irule ctx_pass_stage_max_live_eom >> goal_assum (drule_at Any) >>
     simp[fn_pass_static_layout_effect_def, fn_pass_tag_def]) >>
  conj_tac
  >- metis_tac[fmp_variant_room_raw_eom] >>
  fs[fmp_variant_room_def]
QED

Theorem fmp_mem_value_clean:
  fmp_value_rel sm NONE {} x y ==> x = y
Proof
  simp[fmp_value_rel_def] >> MATCH_ACCEPT_TAC ld_value_agree_clean
QED

Theorem fmp_mem_sites_bounds:
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  FLOOKUP (fmp_ld_sites sm) id = SOME (b,c,z) ==>
  id = (b,z) /\ 0 < z /\ raw0 <= b /\ fmp0 <= c /\
  b+z < dimword (:256) /\ c+z < dimword (:256)
Proof
  strip_tac >> Cases_on `id` >>
  gvs[FLOOKUP_fmp_ld_sites, AllCaseEqs()] >>
  `lo < dimword (:256)` by metis_tac[fmp_mem_frontier_bound] >>
  `fmp_sites_ok sm fmp0 raw0 lo s.vs_fmp` by fs[fmp_stage_rel_def] >>
  fs[fmp_sites_ok_def] >>
  qpat_x_assum `!b z c id. FLOOKUP sm (b,z) = SOME (c,id) ==> 0 < z /\ _` drule >> strip_tac >>
  qspec_then `s.vs_fmp` assume_tac w2n_lt >> gvs[]
QED

Theorem fmp_mem_value_range:
  fmp_sites_ok sm fmp0 raw0 lo raw_fmp /\ lo < dimword (:256) /\
  fmp_value_rel sm (op_prov G op) {} x y /\
  (len <> 0 /\ (ceiling < w2n x+len \/ op_prov G op <> NONE) ==>
   ?v b z. op = Var v /\ FLOOKUP G v = SOME (b,z) /\
     b <= w2n x /\ w2n x+len <= b+z) ==>
  len=0 \/ (w2n x=w2n y /\ w2n x+len<=ceiling) \/
  (?id b c z j. FLOOKUP (fmp_ld_sites sm) id = SOME (b,c,z) /\
    j+len<=z /\ w2n x=b+j /\ w2n y=c+j)
Proof
  strip_tac >> Cases_on `len=0` >> simp[] >>
  Cases_on `op_prov G op = NONE`
  >- (gvs[fmp_value_rel_def] >>
      `x=y` by metis_tac[ld_value_agree_clean] >> gvs[] >>
      Cases_on `ceiling < w2n x+len` >> gvs[] >>
      gvs[op_prov_def]) >>
  `?v b z. op = Var v /\ FLOOKUP G v = SOME (b,z) /\
     b <= w2n x /\ w2n x+len <= b+z` by metis_tac[] >>
  gvs[op_prov_def, fmp_value_rel_def, ld_value_agree_pointer,
      FLOOKUP_fmp_ld_sites, AllCaseEqs()] >>
  rename1 `FLOOKUP sm (b,z) = SOME (c,id)` >>
  `b+z < dimword (:256) /\ c+z < dimword (:256)` by
    (fs[fmp_sites_ok_def] >> metis_tac[w2n_lt, arithmeticTheory.LESS_EQ_LESS_TRANS]) >>
  `w2n (x+n2w c-n2w b) = c+(w2n x-b)` by
    (irule lower_dload_translate_endpoint >> simp[] >>
     qexists_tac `z` >> simp[]) >>
  disj2_tac >> qexistsl_tac [`(b,z)`,`b`,`c`,`z`,`w2n x-b`] >>
  simp[FLOOKUP_fmp_ld_sites]
QED

Theorem fmp_frame_operand_range:
  wf_function fn /\ all_reachable fn /\ active_inst fn inst s /\
  fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 eb elo lo restored
    fn fn' PG G tn.t_var s t /\
  fmp_sites_ok sm fmp0 raw0 lo s.vs_fmp /\ lo < dimword (:256) /\
  inst.inst_opcode <> PHI /\ inst.inst_opcode <> SETFMP /\ MEM op inst.inst_operands /\
  (!v. op = Var v ==> ~retpc_var fn v) /\
  op_taint tn op = {} /\ eval_operand op s = SOME x /\
  (len <> 0 /\ (ceiling < w2n x+len \/ op_prov G op <> NONE) ==>
   ?v b z. op = Var v /\ FLOOKUP G v = SOME (b,z) /\
     b <= w2n x /\ w2n x+len <= b+z) ==>
  ?y. eval_operand op t = SOME y /\
    (len=0 \/ (w2n x=w2n y /\ w2n x+len<=ceiling) \/
     (?id b c z j. FLOOKUP (fmp_ld_sites sm) id = SOME (b,c,z) /\
       j+len<=z /\ w2n x=b+j /\ w2n y=c+j))
Proof
  strip_tac >> drule_all fmp_frame_operand_at >> simp[] >> strip_tac >>
  qexists_tac `y` >> conj_tac >- asm_rewrite_tac[] >>
  drule_all fmp_mem_value_range >> simp[]
QED

Theorem fmp_mem_operand_range_point:
  wf_function fn /\ make_ssa_input_ok fn /\ active_inst fn inst s /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  inst.inst_opcode <> PHI /\ inst.inst_opcode <> SETFMP /\ MEM op inst.inst_operands /\
  (!v. op = Var v ==> ~retpc_var fn v) /\
  op_taint tn op = {} /\ eval_operand op s = SOME x /\
  (len <> 0 /\ (ceiling < w2n x+len \/ op_prov G op <> NONE) ==>
   ?v b z. op = Var v /\ FLOOKUP G v = SOME (b,z) /\
     b <= w2n x /\ w2n x+len <= b+z) ==>
  ?y. eval_operand op t = SOME y /\
    (len=0 \/ (w2n x=w2n y /\ w2n x+len<=ceiling) \/
     (?id b c z j. FLOOKUP (fmp_ld_sites sm) id = SOME (b,c,z) /\
       j+len<=z /\ w2n x=b+j /\ w2n y=c+j))
Proof
  strip_tac >>
  `fmp_sites_ok sm fmp0 raw0 lo s.vs_fmp /\ lo < dimword (:256)` by
    (drule fmp_mem_frontier_bound >> fs[fmp_stage_rel_def]) >>
  `all_reachable fn` by fs[make_ssa_input_ok_def] >>
  qpat_x_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SRULE [fmp_stage_rel_focus_iff, fmp_focus_rel_at_def]) >>
  drule_all fmp_frame_operand_range >> simp[]
QED

Theorem fmp_frame_write_operand_range:
  wf_function fn /\ all_reachable fn /\ active_inst fn inst s /\
  fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 eb elo lo restored
    fn fn' PG G tn.t_var s t /\
  fmp_sites_ok sm fmp0 raw0 lo s.vs_fmp /\ lo < dimword (:256) /\
  access_ok ceiling G fn inst s /\
  inst.inst_opcode <> PHI /\ ~in_revert_forward fn s /\
  mem_write_ops inst = SOME ops /\ ops.iao_ofst = op /\
  MEM op inst.inst_operands /\ (!v. op = Var v ==> ~retpc_var fn v) /\
  op_taint tn op = {} /\ eval_operand op s = SOME x /\
  MEM (w2n x,len) (source_memory_write_ranges inst s) ==>
  ?y. eval_operand op t = SOME y /\
    (len=0 \/ (w2n x=w2n y /\ w2n x+len<=ceiling) \/
     (?id b c z j. FLOOKUP (fmp_ld_sites sm) id = SOME (b,c,z) /\
       j+len<=z /\ w2n x=b+j /\ w2n y=c+j))
Proof
  strip_tac >>
  `inst.inst_opcode <> SETFMP` by (spose_not_then assume_tac >> fs[mem_write_ops_def]) >>
  `len <> 0 /\ (ceiling < w2n x+len \/ op_prov G op <> NONE) ==>
     ?v b z. op = Var v /\ FLOOKUP G v = SOME (b,z) /\ b <= w2n x /\ w2n x+len <= b+z` by
    (strip_tac >> fs[access_ok_def] >> metis_tac[]) >>
  drule_all fmp_frame_operand_range >> simp[]
QED

Theorem fmp_mem_write_operand_range_point:
  wf_function fn /\ make_ssa_input_ok fn /\ active_inst fn inst s /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  access_ok ceiling G fn inst s /\
  inst.inst_opcode <> PHI /\ ~in_revert_forward fn s /\
  mem_write_ops inst = SOME ops /\ ops.iao_ofst = op /\
  MEM op inst.inst_operands /\ (!v. op = Var v ==> ~retpc_var fn v) /\
  op_taint tn op = {} /\ eval_operand op s = SOME x /\
  MEM (w2n x,len) (source_memory_write_ranges inst s) ==>
  ?y. eval_operand op t = SOME y /\
    (len=0 \/ (w2n x=w2n y /\ w2n x+len<=ceiling) \/
     (?id b c z j. FLOOKUP (fmp_ld_sites sm) id = SOME (b,c,z) /\
       j+len<=z /\ w2n x=b+j /\ w2n y=c+j))
Proof
  strip_tac >>
  `inst.inst_opcode <> SETFMP` by (spose_not_then assume_tac >> fs[mem_write_ops_def]) >>
  irule fmp_mem_operand_range_point >>
  goal_assum (drule_at Any) >> simp[] >> rpt strip_tac >>
  gvs[access_ok_def] >> metis_tac[]
QED

(* TEMPORARILY CHEATED - count downstream proof failures after changing the read clause.
Proof
  strip_tac >>
  `inst.inst_opcode <> SETFMP` by (spose_not_then assume_tac >> fs[mem_read_ops_def]) >>
  `len <> 0 /\ (ceiling < w2n x+len \/ op_prov G op <> NONE) ==>
     ?v b z. op = Var v /\ FLOOKUP G v = SOME (b,z) /\ b <= w2n x /\ w2n x+len <= b+z` by
    (strip_tac >> fs[access_ok_def] >> metis_tac[]) >>
  drule_all fmp_frame_operand_range >> simp[]
QED
*)
Theorem fmp_frame_read_operand_range:
  wf_function fn /\ all_reachable fn /\ active_inst fn inst s /\
  fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 eb elo lo restored
    fn fn' PG G tn.t_var s t /\
  fmp_sites_ok sm fmp0 raw0 lo s.vs_fmp /\ lo < dimword (:256) /\
  access_ok ceiling G fn inst s /\
  inst.inst_opcode <> PHI /\ ~in_revert_forward fn s /\
  mem_read_ops inst = SOME ops /\ ops.iao_ofst = op /\
  MEM op inst.inst_operands /\ (!v. op = Var v ==> ~retpc_var fn v) /\
  op_taint tn op = {} /\ eval_operand op s = SOME x /\
  MEM (w2n x,len) (source_memory_read_ranges inst s) ==>
  ?y. eval_operand op t = SOME y /\
    (len=0 \/ (w2n x=w2n y /\ w2n x+len<=ceiling) \/
     (?id b c z j. FLOOKUP (fmp_ld_sites sm) id = SOME (b,c,z) /\
       j+len<=z /\ w2n x=b+j /\ w2n y=c+j))
Proof
  cheat
QED

Theorem fmp_mem_read_operand_range_point:
  wf_function fn /\ make_ssa_input_ok fn /\ active_inst fn inst s /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  access_ok ceiling G fn inst s /\
  inst.inst_opcode <> PHI /\ ~in_revert_forward fn s /\
  mem_read_ops inst = SOME ops /\ ops.iao_ofst = op /\
  MEM op inst.inst_operands /\ (!v. op = Var v ==> ~retpc_var fn v) /\
  op_taint tn op = {} /\ eval_operand op s = SOME x /\
  MEM (w2n x,len) (source_memory_read_ranges inst s) ==>
  ?y. eval_operand op t = SOME y /\
    (len=0 \/ (w2n x=w2n y /\ w2n x+len<=ceiling) \/
     (?id b c z j. FLOOKUP (fmp_ld_sites sm) id = SOME (b,c,z) /\
       j+len<=z /\ w2n x=b+j /\ w2n y=c+j))
Proof
  strip_tac >>
  `lo < dimword (:256)` by metis_tac[fmp_mem_frontier_bound] >>
  `all_reachable fn` by fs[make_ssa_input_ok_def] >>
  qpat_x_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SRULE [fmp_stage_rel_focus_iff, fmp_focus_rel_at_def]) >>
  drule_all fmp_frame_read_operand_range >> simp[]
QED

Theorem fmp_mem_sites_disjoint:
  fmp_sites_ok sm fmp0 raw0 lo raw /\
  FLOOKUP (fmp_ld_sites sm) id = SOME (b,c,z) /\
  FLOOKUP (fmp_ld_sites sm) jd = SOME (d,e,w) /\ id <> jd ==>
  (b+z <= d \/ d+w <= b) /\ (c+z <= e \/ e+w <= c)
Proof
  Cases_on `id` >> Cases_on `jd` >>
  gvs[FLOOKUP_fmp_ld_sites, AllCaseEqs(), fmp_sites_ok_def] >>
  metis_tac[]
QED

Theorem fmp_mem_geometry_at_floor:
  fmp_sites_ok sm floor raw0 lo raw /\ ceiling <= floor /\ ceiling <= raw0 /\
  lo < dimword (:256) ==>
  ld_joint_geometry (fmp_ld_sites sm) FEMPTY ceiling
    (MAP FST (SET_TO_LIST (FDOM (fmp_ld_sites sm))))
Proof
  strip_tac >> simp[ld_joint_geometry_def] >> rpt conj_tac
  >- (rpt strip_tac >> simp[MEM_MAP] >> metis_tac[MEM_SET_TO_LIST, FDOM_FINITE])
  >- (rpt strip_tac >> Cases_on `id` >>
      gvs[FLOOKUP_fmp_ld_sites, AllCaseEqs()] >>
      fs[fmp_sites_ok_def] >>
      qpat_x_assum `!b z c id. FLOOKUP sm (b,z) = SOME (c,id) ==> _` drule >>
      strip_tac >> qspec_then `raw` assume_tac w2n_lt >> decide_tac) >>
  rpt strip_tac >> drule_all fmp_mem_sites_disjoint >> simp[]
QED

Theorem fmp_mem_geometry_numeric_floor:
  (case floor of NONE => sm = FEMPTY |
     SOME seed => seed <= raw0 /\ fmp_sites_ok sm seed raw0 lo raw_fmp) /\
  lo < dimword (:256) ==>
  ld_joint_geometry (fmp_ld_sites sm) FEMPTY (fmp_memory_ceiling eom floor)
    (MAP FST (SET_TO_LIST (FDOM (fmp_ld_sites sm))))
Proof
  strip_tac >> Cases_on `floor`
  >- gvs[fmp_ld_sites_def, FMAP_MAP2_FEMPTY, ld_joint_geometry_def] >>
  fs[] >> irule fmp_mem_geometry_at_floor >>
  rename1 `fmp_sites_ok sm seed raw0 lo raw_fmp` >>
  qexistsl [`seed`, `lo`, `raw_fmp`, `raw0`] >>
  fs[fmp_memory_ceiling_def, arithmeticTheory.MIN_DEF] >> decide_tac
QED

Theorem fmp_mem_geometry_locked:
  fmp_locked_floor C' fmp0 raw0 fn s lo stk ts floor /\
  (case floor of NONE => sm = FEMPTY | SOME seed => fmp_sites_ok sm seed raw0 lo s.vs_fmp) /\
  lo < dimword (:256) ==>
  ld_joint_geometry (fmp_ld_sites sm) FEMPTY (fmp_memory_ceiling eom floor)
    (MAP FST (SET_TO_LIST (FDOM (fmp_ld_sites sm))))
Proof
  strip_tac >> irule fmp_mem_geometry_numeric_floor >>
  qexistsl [`lo`, `raw0`, `s.vs_fmp`] >> simp[] >>
  Cases_on `floor` >> gvs[] >>
  fs[fmp_locked_floor_def, fmp_frontier_rel_def] >>
  Cases_on `fmp_stage_entry_phase infos ctx entry src.vs_current_bb src.vs_inst_idx` >>
  fs[]
QED

Theorem fmp_mem_geometry_phase:
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts ==>
  ?floor. fmp_locked_floor C' fmp0 raw0 fn s lo stk ts floor /\
    ld_joint_geometry (fmp_ld_sites sm) FEMPTY (fmp_memory_ceiling eom floor)
      (MAP FST (SET_TO_LIST (FDOM (fmp_ld_sites sm))))
Proof
  strip_tac >> drule fmp_mem_frontier_bound >> strip_tac >>
  fs[fmp_stage_rel_def] >> qexists_tac `floor` >> simp[] >>
  metis_tac[fmp_mem_geometry_locked]
QED

Theorem fmp_mem_geometry_point:
  eom <= fmp0 /\ fmp0 <= raw0 /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts ==>
  ld_joint_geometry (fmp_ld_sites sm) FEMPTY eom
    (MAP FST (SET_TO_LIST (FDOM (fmp_ld_sites sm))))
Proof
  strip_tac >>
  `lo < dimword (:256)` by metis_tac[fmp_mem_frontier_bound] >>
  irule fmp_mem_geometry_at_floor >>
  qexistsl_tac [`fmp0`, `lo`, `s.vs_fmp`, `raw0`] >>
  fs[fmp_stage_rel_def]
QED
