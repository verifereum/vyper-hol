Theory o2ForwardingRetpc
Ancestors
  invokeCopyFwdRetpc invokeCopyFwdOperandEdits invokeCopyFwdDefiniteAssignment
  internalReturnCopyFwdDefs readonlyInvokeCopyFwdPlan
  venomInst venomWf venomWfProps venomInstIdsProps unitShapeDefs
  o2WalkRetpcFrame simplifyCfgOpaque passSharedDefs list

val retpc_writer = ``\f i. i.inst_opcode = RETPC_PARAM \/
  EXISTS (retpc_var f) i.inst_outputs \/
  ((i.inst_opcode = ASSIGN \/ i.inst_opcode = PHI) /\
    ?v. retpc_var f v /\ MEM (Var v) i.inst_operands)``

val retpc_return = ``\f i. MEM i.inst_opcode [RET; RETFMP; DRET] ==>
  ?front v. i.inst_operands = front ++ [Var v] /\ retpc_var f v``

val retpc_use = ``\f i. !v. retpc_var f v /\ MEM (Var v) i.inst_operands ==>
  retpc_use_ok i v``

val retpc_edit = ``\f i j.
  (^retpc_writer f i \/ ^retpc_writer f j ==> i = j) /\
  ^retpc_return f j /\ ^retpc_use f j``

Triviality retpc_writer_opcode:
  retpc_shape_ok f /\ MEM i (fn_insts f) /\ ^retpc_writer f i ==>
  MEM i.inst_opcode [ASSIGN; PHI; RETPC_PARAM]
Proof
  simp[EXISTS_MEM, retpc_shape_ok_def] >> rpt strip_tac >> metis_tac[]
QED

Triviality unchanged_retpc_edit:
  reachable_fn f = f /\ retpc_shape_ok f /\ opaque_use_ok f /\ MEM i (fn_insts f) ==>
  ^retpc_edit f i i
Proof
  simp[retpc_shape_ok_def, opaque_use_ok_def] >> metis_tac[]
QED

Triviality mapped_retpc_edit:
  reachable_fn f = f /\ retpc_shape_ok f /\ opaque_use_ok f /\ MEM i (fn_insts f) /\
  (!op v. retpc_var f v ==> (rewrite op = Var v <=> op = Var v)) /\
  (MEM i.inst_opcode [ASSIGN; PHI; RETPC_PARAM] ==>
     MAP rewrite i.inst_operands = i.inst_operands) ==>
  ^retpc_edit f i (i with inst_operands := MAP rewrite i.inst_operands)
Proof
  BETA_TAC >> strip_tac >> simp[] >> rpt conj_tac
  >- (disch_tac >>
      `MEM i.inst_opcode [ASSIGN; PHI; RETPC_PARAM]` by
        (irule (BETA_RULE retpc_writer_opcode) >> simp[] >>
         fs[MEM_MAP] >> metis_tac[]) >>
      fs[] >> Cases_on `i` >> simp[])
  >- (strip_tac >>
      `?front v. i.inst_operands = front ++ [Var v] /\ retpc_var f v` by
        (fs[retpc_shape_ok_def] >> metis_tac[]) >>
      qexistsl_tac [`MAP rewrite front`, `v`] >> simp[MAP_APPEND]) >>
  rpt strip_tac >>
  mp_tac (Q.INST [`h` |-> `rewrite`, `i` |-> `i`, `x` |-> `v`] opaque_use_map_operands) >>
  simp[] >> fs[opaque_use_ok_def, MEM_MAP] >> metis_tac[]
QED

Triviality retpc_edit_nop:
  retpc_shape_ok f /\ MEM i (fn_insts f) /\ i.inst_opcode = MCOPY ==>
  ^retpc_edit f i (mk_nop_inst i)
Proof
  strip_tac >> simp[mk_nop_inst_def] >> strip_tac >>
  fs[retpc_shape_ok_def, EXISTS_MEM] >>
  qpat_x_assum `!inst x. MEM inst (fn_insts f) /\ _ ==> _`
    (qspecl_then [`i`, `e`] mp_tac) >> simp[]
QED

Triviality retpc_edit_filter:
  !xs ys. LIST_REL (\i j. (P i \/ P j) ==> i = j) xs ys ==>
  FILTER P ys = FILTER P xs
Proof
  ho_match_mp_tac LIST_REL_ind >> simp_tac bool_ss [FILTER] >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  IF_CASES_TAC >> IF_CASES_TAC >> asm_simp_tac bool_ss [] >> metis_tac[]
QED

Triviality retpc_edit_list:
  reachable_fn f = f /\ reachable_fn g = g /\ retpc_shape_ok f /\
  LIST_REL (^retpc_edit f) (fn_insts f) (fn_insts g) ==>
  retpc_shape_ok g /\ opaque_use_ok g
Proof
  BETA_TAC >> strip_tac >>
  mp_tac (Q.INST [`fn` |-> `f`, `dst` |-> `g`] retpc_frame_transport) >>
  simp[] >> impl_tac
  >- (conj_tac
      >- (irule retpc_edit_filter >> irule LIST_REL_mono >>
          goal_assum (drule_at Any) >> BETA_TAC >> rpt gen_tac >>
          disch_then (ACCEPT_TAC o CONJUNCT1)) >>
      simp[EVERY_MEM] >> rpt strip_tac >>
      drule_all_then strip_assume_tac LIST_REL_MEM_IMP_R >> fs[] >> metis_tac[]) >>
  simp[]
QED

Theorem forwarding_replace_block_retpc:
  reachable_fn f = f /\ reachable_fn g = g /\ retpc_shape_ok f /\ opaque_use_ok f /\
  f.fn_blocks = pre ++ [bb] ++ post /\
  g = f with fn_blocks := pre ++ [bb with bb_instructions := xs] ++ post /\
  LIST_REL (^retpc_edit f) bb.bb_instructions xs ==>
  retpc_shape_ok g /\ opaque_use_ok g
Proof
  BETA_TAC >> strip_tac >>
  mp_tac (Q.INST [`f` |-> `f`, `g` |-> `g`] retpc_edit_list) >> simp[] >>
  disch_then irule >>
  simp[fn_insts_def, fn_insts_blocks_flat, MAP_APPEND, FLAT_APPEND, APPEND_ASSOC] >>
  irule LIST_REL_APPEND_suff >> simp[] >>
  conj_tac
  >- (irule LIST_REL_APPEND_suff >> fs[] >>
      irule LIST_REL_refl >> gen_tac >> disch_tac >>
      mp_tac (BETA_RULE (Q.INST [`i` |-> `x`] unchanged_retpc_edit)) >>
      simp[fn_insts_def, fn_insts_blocks_flat, MAP_APPEND, FLAT_APPEND] >> tautLib.TAUT_TAC) >>
  irule LIST_REL_refl >> gen_tac >> disch_tac >>
  mp_tac (BETA_RULE (Q.INST [`i` |-> `x`] unchanged_retpc_edit)) >>
  simp[fn_insts_def, fn_insts_blocks_flat, MAP_APPEND, FLAT_APPEND] >> tautLib.TAUT_TAC
QED

Theorem ircf_retpc_block_edit:
  reachable_fn f = f /\ retpc_shape_ok f /\ opaque_use_ok f /\
  wf_function f /\ fn_inst_wf f /\ MEM bb f.fn_blocks /\
  ctx.icf_dfg = dfg_build_function f /\ ircf_try_forward ctx bb k = SOME xs ==>
  LIST_REL (^retpc_edit f) bb.bb_instructions xs
Proof
  strip_tac >> drule_then strip_assume_tac ircf_try_forward_prefix_and_copy >>
  simp[LIST_REL_EL_EQN] >> gen_tac >> disch_tac >> rename1 `j < LENGTH bb.bb_instructions` >>
  `MEM (EL j bb.bb_instructions) (fn_insts f)` by
    metis_tac[MEM_fn_insts_blocks_iff, EL_MEM, fn_insts_def] >>
  Cases_on `j = k`
  >- (mp_tac (BETA_RULE (Q.INST [`i` |-> `EL j bb.bb_instructions`] retpc_edit_nop)) >>
      gvs[] >> tautLib.TAUT_TAC) >>
  `bb_well_formed bb /\ fn_inst_ids_distinct f` by metis_tac[wf_function_def] >>
  mp_tac (Q.INST [`j` |-> `j`] ircf_edit_retpc_operands) >> simp[] >> strip_tac >>
  `(EL j xs).inst_error_msg = (EL j bb.bb_instructions).inst_error_msg /\
    (EL j xs).inst_alloc_pin = (EL j bb.bb_instructions).inst_alloc_pin` by
    (drule_then strip_assume_tac ircf_try_forward_update >>
     asm_simp_tac (srw_ss()) [indexedListsTheory.EL_MAPi] >>
     IF_CASES_TAC >> simp[]) >>
  `EL j xs = (EL j bb.bb_instructions) with
                inst_operands := MAP rewrite (EL j bb.bb_instructions).inst_operands` by
    (drule_then (qspec_then `j` mp_tac) ircf_try_forward_inst_fields >>
     simp[instruction_component_equality]) >>
  `MEM (EL j bb.bb_instructions).inst_opcode [ASSIGN; PHI; RETPC_PARAM] ==>
    MAP rewrite (EL j bb.bb_instructions).inst_operands = (EL j bb.bb_instructions).inst_operands` by
    (simp[] >> strip_tac
     >- (mp_tac (Q.INST [`j` |-> `j`] ircf_edit_assign_unchanged) >> simp[] >> metis_tac[])
     >- (drule_all_then strip_assume_tac ircf_forwarded_operands >> metis_tac[]) >>
     `inst_wf (EL j bb.bb_instructions)` by (fs[fn_inst_wf_def] >> metis_tac[EL_MEM]) >>
     qpat_x_assum `inst_wf _` mp_tac >> simp[Once inst_wf_def] >>
     strip_tac >> simp[]) >>
  mp_tac (BETA_RULE (Q.INST [`i` |-> `EL j bb.bb_instructions`] mapped_retpc_edit)) >>
  simp[] >> tautLib.TAUT_TAC
QED

Theorem ricf_retpc_block_edit:
  reachable_fn f = f /\ retpc_shape_ok f /\ opaque_use_ok f /\
  wf_function f /\ MEM bb f.fn_blocks /\
  edit.rfe_ctx.icf_dfg = dfg_build_function f /\ ricf_event_ok edit bb ==>
  LIST_REL (^retpc_edit f) bb.bb_instructions (ricf_event_apply edit bb).bb_instructions
Proof
  strip_tac >>
  `bb_well_formed bb /\ fn_inst_ids_distinct f` by metis_tac[wf_function_def] >>
  drule_all_then strip_assume_tac ricf_forwarded_operands >>
  `ricf_block_edit bb (ricf_event_apply edit bb)` by
    (irule ricf_event_block_edit >> simp[] >>
     mp_tac (Q.INST [`old` |-> `bb`, `cur` |-> `bb`, `fn` |-> `f`, `e` |-> `edit`]
       ricf_event_current_sites) >> fs[fn_inst_ids_distinct_all_distinct]) >>
  `!v. ricf_event_source edit bb = Var v ==> ~retpc_var f v` by
    (rpt strip_tac >>
     `MEM (EL edit.rfe_index bb.bb_instructions) (fn_insts f)` by
       metis_tac[MEM_fn_insts_blocks_iff, EL_MEM, fn_insts_def] >>
     `!x. MEM (Var x) (EL edit.rfe_index bb.bb_instructions).inst_operands ==>
          ~retpc_var f x` by
       (rpt strip_tac >> drule_all opaque_use_ok_retpc_use >> simp[retpc_use_ok_def]) >>
     fs[retpc_var_def] >> metis_tac[icf_assign_root_copy_phi_var]) >>
  drule_then strip_assume_tac ricf_block_edit_EL >>
  PURE_REWRITE_TAC[LIST_REL_EL_EQN] >> BETA_TAC >>
  conj_tac >- metis_tac[] >>
  gen_tac >> disch_tac >> rename1 `j < LENGTH bb.bb_instructions` >>
  `MEM (EL j bb.bb_instructions) (fn_insts f)` by
    metis_tac[MEM_fn_insts_blocks_iff, EL_MEM, fn_insts_def] >>
  Cases_on `j = edit.rfe_index`
  >- (drule_then strip_assume_tac ricf_event_prefix_and_copy >>
      mp_tac (BETA_RULE (Q.INST [`i` |-> `EL j bb.bb_instructions`] retpc_edit_nop)) >>
      gvs[ricf_event_copy_def] >> tautLib.TAUT_TAC) >>
  Cases_on `EL j (ricf_event_apply edit bb).bb_instructions = EL j bb.bb_instructions`
  >- (mp_tac (BETA_RULE (Q.INST [`i` |-> `EL j bb.bb_instructions`] unchanged_retpc_edit)) >>
      simp[] >> tautLib.TAUT_TAC) >>
  qpat_assum `j < LENGTH bb.bb_instructions` (fn bound =>
    qpat_assum `j <> edit.rfe_index` (fn other =>
      map_every (fn rule => assume_tac (SIMP_RULE bool_ss [other]
        (MATCH_MP (Q.INST [`i` |-> `j`, `e` |-> `edit`] rule) bound)))
        [ricf_event_opcode, ricf_event_outputs])) >>
  `(EL j bb.bb_instructions).inst_opcode = INVOKE` by
    (qpat_x_assum `!i. _ ==> ricf_inst_edit _ _` (qspec_then `j` (fn th =>
       qpat_assum `j < LENGTH bb.bb_instructions`
         (mp_tac o REWRITE_RULE [ricf_inst_edit_def] o MATCH_MP th))) >>
     Cases_on `(EL j bb.bb_instructions).inst_opcode = MCOPY` >> gvs[] >>
     metis_tac[]) >>
  `~EXISTS (retpc_var f) (EL j bb.bb_instructions).inst_outputs` by
    (mp_tac (BETA_RULE (Q.INST [`i` |-> `EL j bb.bb_instructions`] retpc_writer_opcode)) >>
     simp[]) >>
  `(EL j (ricf_event_apply edit bb).bb_instructions).inst_opcode = INVOKE /\
   ~EXISTS (retpc_var f) (EL j (ricf_event_apply edit bb).bb_instructions).inst_outputs` by
    metis_tac[] >>
  qpat_assum `(EL j bb.bb_instructions).inst_opcode = INVOKE` (fn old_op =>
    qpat_assum `(EL j (ricf_event_apply edit bb).bb_instructions).inst_opcode = INVOKE` (fn new_op =>
      qpat_assum `~EXISTS _ (EL j bb.bb_instructions).inst_outputs` (fn old_outputs =>
        qpat_assum `~EXISTS _ (EL j (ricf_event_apply edit bb).bb_instructions).inst_outputs`
          (fn new_outputs =>
            simp_tac (srw_ss()) [old_op, new_op, old_outputs, new_outputs, retpc_use_ok_def])))) >>
  gen_tac >> CCONTR_TAC >>
  pop_assum (strip_assume_tac o REWRITE_RULE [DE_MORGAN_THM, NOT_CLAUSES, NOT_IMP]) >>
  `MEM (Var v) (EL j bb.bb_instructions).inst_operands` by metis_tac[] >>
  drule_all opaque_use_ok_retpc_use >>
  qpat_assum `(EL j bb.bb_instructions).inst_opcode = INVOKE` (fn th =>
    simp_tac (srw_ss()) [th, retpc_use_ok_def])
QED
