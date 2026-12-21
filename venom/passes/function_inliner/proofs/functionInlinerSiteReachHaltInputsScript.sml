Theory functionInlinerSiteReachHaltInputs
Ancestors
  functionInlinerSiteReachOperands functionInlinerSiteReachMemoryStep
  functionInlinerSiteReachSync functionInlinerSiteStep functionInlinerSiteRun
  functionInlinerSiteRel functionInlinerSiteGuard functionInlinerContract
  functionInlinerSiteShape frameRawProjection contextRawReachable fcgDefs
  ctxLookupAgree ctxLookupAgreeHelpers allocaFrontierBound pointerConfinedDefs
  o1PassContract o1ContractSimplifyCfgSrcFrame simplifyCfgAvailability
  unitShapeDefs unitTransformDefs o1LowerDloadOccurrence
  o1LowerDloadJointScalar o1LowerDloadJointRelation
  lowerDloadSafetyValues lowerDloadPtrRawReachable
  frameRelocationCopyTaint opcodeClass venomExecSemantics venomExecProofs
  contextCodegenRel memSafeRun memLocDefs ptrDiscipline venomState venomWf
  venomInst words finite_map pred_set arithmetic list option

Theorem halt_aligned_mapped[local]:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  o1_run_state_ok vs /\ inl_reach_aligned vs C C' lo D site s t w /\
  step_inst_base t.rc_inst t.rc_state = Halt th ==>
  s.rc_inst.inst_opcode = t.rc_inst.inst_opcode /\
  t.rc_inst.inst_operands = MAP (inl_map_operand w.rw_frame.if_var) s.rc_inst.inst_operands /\
  !op. MEM op s.rc_inst.inst_operands /\ op_prov s.rc_prov op = NONE /\
       op_taint s.rc_taint op = {} /\ (!v. op = Var v ==> ~retpc_var s.rc_fn v) ==>
       eval_operand (inl_map_operand w.rw_frame.if_var op) t.rc_state = eval_operand op s.rc_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule step_inst_base_halt_opcodes >> strip_tac >>
  drule_all inl_reach_aligned_operands >>
  simp[LET_THM] >> strip_tac >>
  `inl_map_operand w.rw_frame.if_var =
   (\op. case op of Var v => Var (w.rw_frame.if_var v) | _ => op)` by
    simp[inl_map_operand_fn] >>
  simp[] >> metis_tac[]
QED

Theorem halt_source_qualify[local]:
  inl_reach_aligned vs C C' lo D site s t w /\
  inliner_headroom_at C s.rc_state /\
  o1_run_state_ok vs /\ inliner_guarded_site_inv D C vs ist /\
  inliner_guarded_access lo C vs /\
  MEM s.rc_inst.inst_opcode [RETURN; SELFDESTRUCT] ==>
  access_ok lo s.rc_prov s.rc_fn s.rc_inst s.rc_state /\
  ~in_revert_forward s.rc_fn s.rc_state /\
  (!v. MEM (Var v) s.rc_inst.inst_operands ==> IS_SOME (lookup_var v s.rc_state)) /\
  !op. MEM op s.rc_inst.inst_operands ==>
    op_taint s.rc_taint op = {} /\ (!v. op = Var v ==> ~retpc_var s.rc_fn v) /\
    ((FILTER ($= op) s.rc_inst.inst_operands = [op] ==>
      !io. mem_read_ops s.rc_inst = SOME io \/ mem_write_ops s.rc_inst = SOME io ==>
           io.iao_ofst <> op) ==> op_prov s.rc_prov op = NONE)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_reach_aligned_source >> strip_tac >>
  qpat_assum `inl_reach_aligned _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[inl_reach_aligned_def, inl_site_boundary_def,
                                    inl_reach_guarded_def, inl_reach_active_def]) >>
  drule_all inl_reach_nonphi_source >> strip_tac >>
  `access_ok lo s.rc_prov s.rc_fn s.rc_inst s.rc_state /\
   taint_ok s.rc_fn s.rc_taint s.rc_inst s.rc_state` by
    (`frame_reachable F vs C s.rc_stack s.rc_params s.rc_prov s.rc_taint
         s.rc_fn s.rc_inst s.rc_state` by
       metis_tac[inl_reach_guarded_def, guarded_frame_reachable_plain] >>
     drule inliner_nonwindow_checked_reach >>
     fs[decodeAbortDefsTheory.pure_decode_opcode_def,
        decodeAbortDefsTheory.operand_only_opcode_def] >>
     strip_tac >> metis_tac[inl_reach_guarded_def, inliner_guarded_frame_access]) >>
  `MEM s.rc_inst.inst_opcode [RETURN;SELFDESTRUCT;CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2]` by fs[] >>
  drule_all inl_reach_halt_effect_clean_operand >> metis_tac[]
QED

(* Even an empty RETURN evaluates its address, which may be a relocated pointer. *)
(* Select one relocation from the source RETURN access.  The unmasked demand
   for that same relocation also pairs bytes whose values need not agree. *)
Theorem halt_return_bytes[local]:
  inl_reach_aligned vs C C' lo D site s t w /\
  access_ok lo s.rc_prov s.rc_fn s.rc_inst s.rc_state /\
  ~in_revert_forward s.rc_fn s.rc_state /\
  s.rc_inst.inst_opcode = RETURN /\ s.rc_inst.inst_operands = [a;n] /\
  eval_operand a s.rc_state = SOME x /\ eval_operand n s.rc_state = SOME z /\
  inl_value_agree w.rw_sites w.rw_dyn
    (op_prov w.rw_occ a) (op_prov s.rc_prov a) {} x y ==>
  (!k. k < w2n z /\ w2n x+k NOTIN s.rc_taint.t_mem ==>
       inl_memory_demand w.rw_sites w.rw_dyn lo s.rc_taint.t_mem (w2n x+k) (w2n y+k)) /\
  (!k. k < w2n z /\ w2n y+k IN t.rc_taint.t_mem ==> w2n x+k IN s.rc_taint.t_mem)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `inl_reach_aligned _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[inl_reach_aligned_def, inl_site_boundary_def]) >>
  `?io. MEM (w2n x,w2n z) (source_memory_read_ranges s.rc_inst s.rc_state) /\
        mem_read_ops s.rc_inst = SOME io /\ io.iao_ofst = a` by
    (qexists_tac `<|iao_ofst := a; iao_size := SOME n; iao_max_size := SOME n|>` >>
     simp[source_memory_read_ranges_def, memory_range_of_operands_def, mem_read_ops_def]) >>
  `!k mask. k < w2n z /\ w2n x+k NOTIN mask ==>
     inl_memory_demand w.rw_sites w.rw_dyn lo mask (w2n x+k) (w2n y+k)` by
    (rpt strip_tac >>
     irule (SIMP_RULE bool_ss [] (Q.INST [`writing` |-> `F`] inl_reach_aligned_range_bytes)) >>
     metis_tac[]) >>
  conj_tac >- metis_tac[] >>
  rpt strip_tac >>
  `inl_memory_demand w.rw_sites w.rw_dyn lo {} (w2n x+k) (w2n y+k)` by simp[] >>
     qpat_x_assum `inl_reach_mem_taint _ _ _ _ _`
       (irule o REWRITE_RULE[inl_reach_mem_taint_demand, demand_taint_def]) >>
     qexists_tac `w2n y+k` >> conj_tac >> first_assum ACCEPT_TAC
QED

Theorem halt_return_inputs[local]:
  inl_reach_aligned vs C C' lo D site s t w /\
  inliner_headroom_at C s.rc_state /\
  o1_run_state_ok vs /\ inliner_guarded_site_inv D C vs ist /\
  inliner_guarded_access lo C vs /\
  step_inst_base t.rc_inst t.rc_state = Halt th /\
  s.rc_inst.inst_opcode = RETURN /\ t.rc_inst.inst_opcode = RETURN /\
  t.rc_inst.inst_operands = MAP (inl_map_operand w.rw_frame.if_var) s.rc_inst.inst_operands /\
  (!op. MEM op s.rc_inst.inst_operands /\ op_prov s.rc_prov op = NONE /\
        op_taint s.rc_taint op = {} /\ (!v. op = Var v ==> ~retpc_var s.rc_fn v) ==>
        eval_operand (inl_map_operand w.rw_frame.if_var op) t.rc_state = eval_operand op s.rc_state) ==>
  ?a n b n' x y z.
    s.rc_inst.inst_operands = [a;n] /\ t.rc_inst.inst_operands = [b;n'] /\
    eval_operand a s.rc_state = SOME x /\ eval_operand b t.rc_state = SOME y /\
    eval_operand n s.rc_state = SOME z /\ eval_operand n' t.rc_state = SOME z /\
    (!k. k < w2n z /\ w2n x+k NOTIN s.rc_taint.t_mem ==>
         inl_memory_demand w.rw_sites w.rw_dyn lo s.rc_taint.t_mem (w2n x+k) (w2n y+k)) /\
    (!k. k < w2n z /\ w2n y+k IN t.rc_taint.t_mem ==> w2n x+k IN s.rc_taint.t_mem)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `MEM s.rc_inst.inst_opcode [RETURN; SELFDESTRUCT]` by simp[] >>
  drule_all halt_source_qualify >> strip_tac >>
  `?b n' y z. t.rc_inst.inst_operands = [b;n'] /\
      eval_operand b t.rc_state = SOME y /\ eval_operand n' t.rc_state = SOME z` by
    (qpat_x_assum `step_inst_base _ _ = Halt _` mp_tac >>
     simp[step_inst_base_opcode_eqs, AllCaseEqs()] >> metis_tac[]) >>
  `?a n. s.rc_inst.inst_operands = [a;n] /\
    b = inl_map_operand w.rw_frame.if_var a /\ n' = inl_map_operand w.rw_frame.if_var n` by
    (qpat_x_assum `t.rc_inst.inst_operands = MAP _ _` (mp_tac o SYM) >>
     simp[MAP_EQ_CONS, MAP_EQ_NIL] >> metis_tac[]) >>
  (* If the two operands coincide, the length still has a non-address use. *)
  `eval_operand n s.rc_state = SOME z` by
    (`FILTER ($= n) s.rc_inst.inst_operands = [n] ==>
      !io. mem_read_ops s.rc_inst = SOME io \/ mem_write_ops s.rc_inst = SOME io ==>
           io.iao_ofst <> n` by
       (Cases_on `a = n` >> simp[mem_read_ops_def, mem_write_ops_def]) >>
     `MEM n s.rc_inst.inst_operands` by simp[] >> metis_tac[]) >>
  `!v. a = Var v ==> IS_SOME (lookup_var v s.rc_state) /\ ~retpc_var s.rc_fn v` by
    (`MEM a s.rc_inst.inst_operands` by simp[] >> metis_tac[]) >>
  `op_taint s.rc_taint a = {} /\
   eval_operand (inl_map_operand w.rw_frame.if_var a) t.rc_state = SOME y` by
    (`MEM a s.rc_inst.inst_operands` by simp[] >> metis_tac[]) >>
  drule_all inl_reach_aligned_address >> strip_tac >>
  qexistsl_tac [`a`,`n`,`b`,`n'`,`x`,`y`,`z`] >> simp[] >>
  drule_all halt_return_bytes >> simp[]
QED

Theorem halt_selfdestruct_inputs[local]:
  inl_reach_aligned vs C C' lo D site s t w /\
  inliner_headroom_at C s.rc_state /\
  o1_run_state_ok vs /\ inliner_guarded_site_inv D C vs ist /\
  inliner_guarded_access lo C vs /\
  step_inst_base t.rc_inst t.rc_state = Halt th /\
  s.rc_inst.inst_opcode = SELFDESTRUCT /\ t.rc_inst.inst_opcode = SELFDESTRUCT /\
  t.rc_inst.inst_operands = MAP (inl_map_operand w.rw_frame.if_var) s.rc_inst.inst_operands /\
  (!op. MEM op s.rc_inst.inst_operands /\ op_prov s.rc_prov op = NONE /\
        op_taint s.rc_taint op = {} /\ (!v. op = Var v ==> ~retpc_var s.rc_fn v) ==>
        eval_operand (inl_map_operand w.rw_frame.if_var op) t.rc_state = eval_operand op s.rc_state) ==>
  eval_operands s.rc_inst.inst_operands s.rc_state =
  eval_operands t.rc_inst.inst_operands t.rc_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `MEM s.rc_inst.inst_opcode [RETURN; SELFDESTRUCT]` by simp[] >>
  drule_all halt_source_qualify >> strip_tac >>
  `?b. t.rc_inst.inst_operands = [b]` by
    (qpat_x_assum `step_inst_base _ _ = Halt _` mp_tac >>
     simp[step_inst_base_opcode_eqs, AllCaseEqs()] >> metis_tac[]) >>
  `?a. s.rc_inst.inst_operands = [a] /\ b = inl_map_operand w.rw_frame.if_var a` by
    (qpat_x_assum `t.rc_inst.inst_operands = MAP _ _` (mp_tac o SYM) >>
     simp[MAP_EQ_CONS, MAP_EQ_NIL] >> metis_tac[]) >>
  `FILTER ($= a) s.rc_inst.inst_operands = [a] ==>
    !io. mem_read_ops s.rc_inst = SOME io \/ mem_write_ops s.rc_inst = SOME io ==>
         io.iao_ofst <> a` by simp[mem_read_ops_def, mem_write_ops_def] >>
  `MEM a s.rc_inst.inst_operands` by simp[] >>
  `eval_operand (inl_map_operand w.rw_frame.if_var a) t.rc_state = eval_operand a s.rc_state` by
    metis_tac[] >>
  simp[eval_operands_def]
QED

Theorem inl_reach_aligned_halt_inputs:
  inl_site_layout C C' id ist ist' site /\
  o1_run_state_ok vs /\ inliner_guarded_site_inv D C vs ist /\
  inliner_guarded_access lo C vs /\
  inl_reach_aligned vs C C' lo D site s t w /\
  inliner_headroom_at C s.rc_state /\
  t.rc_inst.inst_opcode <> INVOKE /\
  step_inst fuel C' t.rc_inst t.rc_state = Halt th ==>
  s.rc_inst.inst_opcode = t.rc_inst.inst_opcode /\
  (t.rc_inst.inst_opcode = RETURN ==>
   ?a n b n' x y z.
     s.rc_inst.inst_operands = [a;n] /\ t.rc_inst.inst_operands = [b;n'] /\
     eval_operand a s.rc_state = SOME x /\ eval_operand b t.rc_state = SOME y /\
     eval_operand n s.rc_state = SOME z /\ eval_operand n' t.rc_state = SOME z /\
     (!k. k < w2n z /\ w2n x+k NOTIN s.rc_taint.t_mem ==>
          inl_memory_demand w.rw_sites w.rw_dyn lo s.rc_taint.t_mem
            (w2n x+k) (w2n y+k)) /\
     (!k. k < w2n z /\ w2n y+k IN t.rc_taint.t_mem ==> w2n x+k IN s.rc_taint.t_mem)) /\
  (t.rc_inst.inst_opcode = SELFDESTRUCT ==>
   eval_operands s.rc_inst.inst_operands s.rc_state =
   eval_operands t.rc_inst.inst_operands t.rc_state)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `step_inst_base t.rc_inst t.rc_state = Halt th` by metis_tac[step_inst_non_invoke] >>
  `inliner_shape_ok C` by fs[inliner_guarded_site_inv_def] >>
  drule_all halt_aligned_mapped >> strip_tac >> simp[] >> conj_tac
  >- (strip_tac >>
      `s.rc_inst.inst_opcode = RETURN` by simp[] >>
      drule_all halt_return_inputs >> simp[]) >>
  strip_tac >> `s.rc_inst.inst_opcode = SELFDESTRUCT` by simp[] >>
  drule_all halt_selfdestruct_inputs >> simp[]
QED
