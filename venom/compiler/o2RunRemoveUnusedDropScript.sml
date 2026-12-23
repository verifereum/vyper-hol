(*
 * Scratch: the run stage of RemoveUnused's drop half, from the context
 * that keeps every ALLOCA to the pass output.  Admitted pieces and the
 * stage closed over them.
 *)
Theory o2RunRemoveUnusedDrop
Ancestors
  o2TransportDrop o2RemoveUnusedDropRelation o2RemoveUnusedDropAlloca
  o2PtrRunDriver o2PtrRow o2PassContract o1PassContract
  o1LowerDloadOccurrence contextCodegenRel codegenRel ptrDiscipline decodeStopReach
  removeUnusedProofs gasEvents unitMemInv pointerConfinedDefs
  venomInstProofs venomExecSemantics venomWf venomInst venomState
  list pred_set finite_map o1ContractSimplifyCfgSrcFrame[qualified]
  o2PtrProvenance lowerDloadPtrForward o1LowerDloadJointScalar
  dftGasFromListLookup deadStoreElimReturnDataCopySteps venomMemProps passSharedProps
  memLocDefs o1LowerDloadEnvironment unitShapeDefs o1LowerDloadJointRelation
  o2RunRemoveUnusedKeep[qualified,ignore_grammar] concretizePtrCoverageStaticMem[qualified,ignore_grammar]
  venomFnInstsProofs contextActiveInstProps ptrSafeRun taintAgreeReadWindow instIdxIndep

(* A source state and a target state of one frame with the same retained
   instruction next: drop_pair before it asks the source to stand on that
   instruction. *)
Definition drop_aligned_def:
  drop_aligned vs C C' lo D stk PG G tn func inst s stk' PG' G' tn' target t <=>
    lookup_function func.fn_name C'.ctx_functions = SOME target /\
    ?n a U B HP H sites.
      drop_boundary vs C C' lo D stk PG G tn func inst s t
        n a U B HP H sites (MAP (\f. f.cf_state) stk') /\
      drop_ghosts lo (dyn_floor C vs) sites target HP H PG G tn PG' G' tn' /\
      drop_saved_frames C' lo (dyn_floor C vs) sites U stk stk'
End

(* The relation the drop half's induction carries: drop_rel's two arms and
   the target state reachable.  The pair arm holds away from the states
   after a revert forwarding's copy; the tail arm holds there, with the
   copied range, read through the copy's own operands, equal on both sides. *)
Definition ru_drop_inv_def:
  ru_drop_inv vs C C' lo D stk PG G tn func inst s stk' PG' G' tn' target j t <=>
    ((drop_pair vs C C' lo D stk PG G tn func inst s stk' PG' G' tn' target j t /\
      ~?bb b e. lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
                revert_forward_pair bb b e /\ b < s.vs_inst_idx /\ s.vs_inst_idx <= e) \/
     (drop_revert_tail vs C C' lo D stk PG G tn func inst s stk' PG' G' tn' target j t /\
      ?bb b e p src rds x y len.
        lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
        revert_forward_pair bb b e /\ b < s.vs_inst_idx /\ s.vs_inst_idx <= e /\
        (EL b bb.bb_instructions).inst_operands = [p; src; rds] /\
        eval_operand p s = SOME x /\ eval_operand p t = SOME y /\
        eval_operand rds s = SOME len /\ eval_operand rds t = SOME len /\
        read_memory (w2n x) (w2n len) s = read_memory (w2n y) (w2n len) t)) /\
    frame_reachable F vs C' stk' PG' G' tn' target j t
End

Theorem ru_drop_inv_drop_rel:
  ru_drop_inv vs C C' lo D stk PG G tn func inst s stk' PG' G' tn' target j t ==>
  drop_rel vs C C' lo D stk PG G tn func inst s stk' PG' G' tn' target j t
Proof
  rewrite_tac[ru_drop_inv_def, drop_rel_def] >> strip_tac >> asm_rewrite_tac[]
QED

val not_stopped = ``\G tn fn (i:instruction) s. ~decode_stop G tn fn s``;

val drop_input = ``
  ctx_pass_stage rpolicy (CFP_Simple VP_RemoveUnusedVariables) view C C' /\
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  dead_wf D /\ o1_run_state_ok vs /\ src_inv_of F o2_ptr_ok D Ck vs``;

val drop_stop_clause = ``
  !lo stk PG G tn fn i s stk' PG' G' tn' fn' j t.
    fixed_region_reserved lo Ck /\
    ptr_discipline_of F o2_ptr_ok lo Ck vs /\
    frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs Ck
      stk PG G tn fn i s /\
    ru_drop_inv vs Ck C' lo D
      stk PG G tn fn i s stk' PG' G' tn' fn' j t /\
    decode_stop G tn fn s ==>
    decode_stop G' tn' fn' t``;

val drop_revert_clause = ``
  !lo stk PG G tn fn i s stk' PG' G' tn' fn' j t u.
    fixed_region_reserved lo Ck /\
    ptr_discipline_of F o2_ptr_ok lo Ck vs /\
    frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs Ck
      stk PG G tn fn i s /\
    ru_drop_inv vs Ck C' lo D
      stk PG G tn fn i s stk' PG' G' tn' fn' j t /\
    in_revert_forward fn s /\ i.inst_opcode = REVERT /\
    step_inst_base i s = Abort Revert_abort u ==>
    ?u'. step_inst_base j t = Abort Revert_abort u' /\
         u'.vs_returndata = u.vs_returndata``;

val lo_facts = ``
  fixed_region_reserved lo Ck /\ ptr_discipline_of F o2_ptr_ok lo Ck vs``;

val block_start = ``vs with <| vs_prev_bb := NONE; vs_current_bb := lbl;
                               vs_inst_idx := 0 |>``;

(* The state s of f is after a revert forwarding's copy, up to its REVERT. *)
fun after_copy f s = ``?bb b e. lookup_block (^s).vs_current_bb (^f).fn_blocks = SOME bb /\
                                revert_forward_pair bb b e /\
                                b < (^s).vs_inst_idx /\ (^s).vs_inst_idx <= e``;
val source_after = after_copy ``fn:ir_function`` ``s:venom_state``;

val guarded_source = ``
  frame_reachable_while F ^not_stopped vs Ck stk PG G tn fn i s /\
  ~decode_stop G tn fn s``;

(* The five closure rules of target reachability, at the pull-back of the
   induction's relation. *)
val pulled = ``pullback_at F ^not_stopped vs Ck (ru_drop_inv vs Ck C' lo D)``;
val (entry_case, next_case, block_case, call_case, return_case) =
  case pullback_cases_def
       |> ISPECL [``F``, not_stopped, ``vs:venom_state``, ``C':venom_context``, pulled]
       |> BETA_RULE |> concl |> rhs |> strip_conj of
    [a, b, c, d, e] => (a, b, c, d, e)
  | _ => raise Fail "pullback_cases: five conjuncts expected";

(* 1a. The pointer row of a function that lost ALLOCAs nothing uses.  The
   landed ru_ptr_filter asks equal alloca_roots and ptr_roots, which fails
   here.  Owner: drop half, for ru_drop_statics, at fn and at reachable_fn.
   Exports owed by o2RunRemoveUnusedKeep, all [local] there: ru_fn_shape,
   ru_stage_functions, ru_pre_fmp_filter, ru_pointer_subset, ru_pointer_used,
   ru_obs_subset, ru_ptr_use_filter. *)
Theorem ru_ptr_filter_shrink:
  o2_ptr_ok P f /\ sublist (fn_insts g) (fn_insts f) /\
  alloca_roots g SUBSET alloca_roots f /\
  ptr_roots P g DIFF alloca_roots g = ptr_roots P f DIFF alloca_roots f /\
  (!v i. v IN alloca_roots f /\ v NOTIN alloca_roots g /\ MEM i (fn_insts f) ==>
         ~MEM (Var v) i.inst_operands) /\
  g.fn_forced_alloc_positions = f.fn_forced_alloc_positions /\
  (!i j v. MEM i (fn_insts g) /\ MEM (Var v) i.inst_operands /\
    MEM j (fn_insts f) /\ MEM v j.inst_outputs ==> MEM j (fn_insts g)) ==>
  o2_ptr_ok P g
Proof
  cheat
QED

(* 1. The output context's static facts. *)
Theorem ru_drop_statics:
  ^drop_input /\ ^lo_facts ==>
  o1_ctx_shape_at ShapeO2 Ck /\ EVERY (\fn. wf_ssa fn) Ck.ctx_functions /\
  o1_ctx_shape_at ShapeO2 C' /\ EVERY (\fn. wf_ssa fn) C'.ctx_functions /\
  C'.ctx_entry = Ck.ctx_entry /\
  reserved_intervals_wf C'.ctx_global_reserved /\ fixed_region_reserved lo C' /\
  EVERY (\fn. fn.fn_eom = NONE) C'.ctx_functions /\ fmp_free_ctx C' /\
  (ctx_has_dalloca C' ==> ctx_has_dalloca Ck) /\
  (?P. EVERY (\fn. o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn)) C'.ctx_functions) /\
  (!name fn. lookup_function name Ck.ctx_functions = SOME fn ==>
     ?fn'. lookup_function name C'.ctx_functions = SOME fn' /\
           unused_alloca_drop fn fn' /\ fn_entry_label fn' = fn_entry_label fn) /\
  (!name fn'. lookup_function name C'.ctx_functions = SOME fn' ==>
     ?fn. lookup_function name Ck.ctx_functions = SOME fn)
Proof
  cheat
QED

(* 2a. The ghosts through a block's PHIs.  Owner: drop half; model
   ru_phi_ghosts (o2RunRemoveUnusedKeepGas), stated for the keep ghosts. *)
Triviality ru_drop_lookup_filter:
  unused_alloca_drop fn fn' ==>
  lookup_block l fn'.fn_blocks =
    OPTION_MAP (\bb. bb with bb_instructions :=
      FILTER (\i. MEM i (fn_insts fn')) bb.bb_instructions)
      (lookup_block l fn.fn_blocks) /\
  (!bb i. MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions /\
          ~MEM i (fn_insts fn') ==> i.inst_opcode = ALLOCA)
Proof
  strip_tac >>
  qpat_x_assum `unused_alloca_drop _ _`
    (strip_assume_tac o REWRITE_RULE [unused_alloca_drop_def]) >>
  `!ins. MEM ins (fn_insts fn') <=> MEM ins (fn_insts fn) /\ ~Q ins` by
    (gvs[fn_insts_def,fn_insts_blocks_MEM,MEM_MAP,MEM_FILTER,PULL_EXISTS] >>
     metis_tac[]) >>
  conj_tac >- (
    `lookup_block l fn'.fn_blocks = OPTION_MAP
       (\bb. bb with bb_instructions := FILTER (\i. ~Q i) bb.bb_instructions)
       (lookup_block l fn.fn_blocks)` by
      (qpat_assum `fn' = _` (fn th => ONCE_REWRITE_TAC [th]) >>
       simp[passSimulationPropsTheory.lookup_block_map]) >>
    qpat_x_assum `fn' = _` kall_tac >>
    Cases_on `lookup_block l fn.fn_blocks` >- gvs[] >>
    gvs[] >>
    `MEM x fn.fn_blocks` by metis_tac[venomExecProofsTheory.lookup_block_MEM] >>
    simp[basic_block_component_equality,rich_listTheory.FILTER_EQ] >>
    metis_tac[MEM_fn_insts]) >>
  metis_tac[MEM_fn_insts]
QED

Triviality ru_drop_phi_operands:
  drop_ghosts lo fl sites target HP H PG G tn PG' G' tn' /\
  (!v. MEM (Var v) i.inst_operands ==> MEM v (fn_ir_vars target)) ==>
  phi_prov prev G' i = drop_site_reloc sites (phi_prov prev H i) (phi_prov prev G i) /\
  phi_taint prev tn' i = phi_taint prev tn i
Proof
  strip_tac >> Cases_on `prev` >> simp[phi_prov_def,phi_taint_def,drop_site_reloc_def] >>
  Cases_on `resolve_phi x i.inst_operands` >> simp[drop_site_reloc_def] >>
  Cases_on `x'` >> simp[op_prov_def,op_taint_def,drop_site_reloc_def] >>
  fs[drop_ghosts_def,FLOOKUP_DRESTRICT] >>
  `MEM s (fn_ir_vars target)` by metis_tac[venomExecProofsTheory.resolve_phi_MEM_el] >>
  gvs[drop_site_reloc_def]
QED

Triviality ru_drop_phi_list:
  !xs. drop_ghosts lo fl sites target HP H PG G tn PG' G' tn' /\
  (!i j. i < j /\ j < LENGTH xs /\ (EL j xs).inst_opcode = PHI ==>
         (EL i xs).inst_opcode = PHI) /\
  (!i. MEM i xs /\ i.inst_opcode = PHI ==> MEM i (fn_insts target)) ==>
  drop_ghosts lo fl sites target HP (phis_prov prev H xs) PG (phis_prov prev G xs)
    (tn with t_var := phis_taint prev tn xs) PG'
    (phis_prov prev G' (FILTER (\i. MEM i (fn_insts target)) xs))
    (tn' with t_var := phis_taint prev tn' (FILTER (\i. MEM i (fn_insts target)) xs))
Proof
  Induct >- simp[phis_prov_def,phis_taint_def,taint_component_equality] >>
  rpt gen_tac >> strip_tac >> Cases_on `h.inst_opcode = PHI`
  >- (`MEM h (fn_insts target)` by metis_tac[MEM] >>
      `!v. MEM v h.inst_outputs \/ MEM (Var v) h.inst_operands ==>
           MEM v (fn_ir_vars target)` by
        (simp[irSupplyTheory.fn_ir_vars_member,inst_uses_def,MEM_operand_vars_eq_Var] >>
         metis_tac[fn_insts_mem_block]) >>
      `phi_prov prev G' h = drop_site_reloc sites (phi_prov prev H h) (phi_prov prev G h) /\
       phi_taint prev tn' h = phi_taint prev tn h` by
        (irule ru_drop_phi_operands >> metis_tac[]) >>
      `drop_ghosts lo fl sites target HP (phis_prov prev H xs) PG (phis_prov prev G xs)
        (tn with t_var := phis_taint prev tn xs) PG'
        (phis_prov prev G' (FILTER (\i. MEM i (fn_insts target)) xs))
        (tn' with t_var := phis_taint prev tn' (FILTER (\i. MEM i (fn_insts target)) xs))` by
        (first_x_assum irule >> rpt conj_tac >> simp[]
         >- (rpt strip_tac >> qpat_assum `!i j. _` (qspecl_then [`SUC i`,`SUC j`] mp_tac) >>
             simp[rich_listTheory.EL_CONS]) >> metis_tac[MEM]) >>
      pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [drop_ghosts_def]) >>
      simp[phis_prov_def,phis_taint_def,drop_ghosts_def] >>
      simp[o1FrameLockstepTheory.FLOOKUP_set_prov,o2Keep2StepTheory.FLOOKUP_set_var_taint] >>
      conj_tac >- (gen_tac >> Cases_on `MEM v h.inst_outputs` >>
                   Cases_on `h.inst_outputs = [v]` >> gvs[drop_site_reloc_def]) >>
      simp[FLOOKUP_EXT,FUN_EQ_THM,FLOOKUP_DRESTRICT,
           o2Keep2StepTheory.FLOOKUP_set_var_taint] >>
      conj_tac >- (gen_tac >> Cases_on `MEM x h.inst_outputs` >> gvs[FLOOKUP_DRESTRICT]) >>
      asm_rewrite_tac[]) >>
  `EVERY (\i. i.inst_opcode <> PHI) (FILTER (\i. MEM i (fn_insts target)) xs)` by
    (simp[EVERY_FILTER,EVERY_EL] >> rpt strip_tac >>
     qpat_assum `!i j. _` (qspecl_then [`0`,`SUC n`] mp_tac) >> simp[rich_listTheory.EL_CONS]) >>
  Cases_on `MEM h (fn_insts target)` >>
  simp[phis_prov_def,phis_taint_def,taint_component_equality,
       o1ContractSimplifyCfgSrcFrameTheory.scfg_phis_prov_no_phi,
       o1ContractSimplifyCfgSrcFrameTheory.scfg_phis_taint_no_phi]
QED

Theorem ru_drop_phi_ghosts:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ unused_alloca_drop fn fn' /\
  s.vs_current_bb = t.vs_current_bb /\ s.vs_prev_bb = t.vs_prev_bb /\
  drop_ghosts lo fl sites fn' HP H PG G tn PG' G' tn' ==>
  drop_ghosts lo fl sites fn' HP (entry_prov fn s H)
    PG (entry_prov fn s G) (entry_taint_vars fn s tn)
    PG' (entry_prov fn' t G') (entry_taint_vars fn' t tn')
Proof
  strip_tac >> drule ru_drop_lookup_filter >>
  disch_then (qspec_then `s.vs_current_bb` strip_assume_tac) >>
  simp[entry_prov_def,entry_taint_vars_def] >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >> gvs[] >>
  irule ru_drop_phi_list >> simp[] >>
  `MEM x fn.fn_blocks` by metis_tac[venomExecProofsTheory.lookup_block_MEM] >>
  `bb_well_formed x` by fs[wf_function_def,EVERY_MEM] >>
  conj_tac >- (rpt strip_tac >> CCONTR_TAC >> res_tac >> gvs[]) >>
  fs[bb_well_formed_def]
QED

(* 2b. The states through a jump and the next block's PHIs.  Owner: drop
   half; models ld_env_eval_phis and ld_joint_branch_entry, the latter over
   ld_joint_boundary. *)
Triviality ru_drop_phi_prefix:
  !xs. (!i j. i < j /\ j < LENGTH xs /\ (EL j xs).inst_opcode = PHI ==>
             (EL i xs).inst_opcode = PHI) /\
       (!i. MEM i xs /\ i.inst_opcode = PHI ==> P i) ==>
    phi_prefix_length (FILTER P xs) = phi_prefix_length xs /\
    TAKE (phi_prefix_length xs) (FILTER P xs) = TAKE (phi_prefix_length xs) xs /\
    FILTER P (TAKE (phi_prefix_length xs) xs) = TAKE (phi_prefix_length xs) xs
Proof
  Induct >- simp[phi_prefix_length_def] >> rpt gen_tac >> strip_tac >>
  Cases_on `h.inst_opcode = PHI`
  >- (`P h` by metis_tac[MEM] >>
      qpat_x_assum `(_ /\ _) ==> _` mp_tac >> impl_tac
      >- (conj_tac >- (rpt strip_tac >> qpat_assum `!i j. _`
           (qspecl_then [`SUC i`,`SUC j`] mp_tac) >> simp[rich_listTheory.EL_CONS]) >>
          metis_tac[MEM]) >> simp[phi_prefix_length_def]) >>
  `EVERY (\i. i.inst_opcode <> PHI) (FILTER P xs)` by
    (simp[EVERY_FILTER,EVERY_EL] >> rpt strip_tac >>
     qpat_assum `!i j. _` (qspecl_then [`0`,`SUC n`] mp_tac) >> simp[rich_listTheory.EL_CONS]) >>
  Cases_on `P h` >> simp[phi_prefix_length_def,venomExecProofsTheory.no_phis_phi_prefix_length_zero]
QED

Triviality ru_drop_enter_fields:
  enters_block fn s s1 ==>
  s1 = s with <|vs_vars := s1.vs_vars; vs_inst_idx := s1.vs_inst_idx|>
Proof
  simp[enters_block_def] >> strip_tac >> gvs[] >>
  drule venomExecProofsTheory.eval_phis_only_updates_vs_vars >>
  disch_then (fn th => once_rewrite_tac[th]) >> simp[]
QED

Triviality ru_drop_enter_block:
  wf_function fn /\ unused_alloca_drop fn fn' /\
  ld_env_agree sites fn' H tn s t /\ s.vs_labels = t.vs_labels /\
  s.vs_current_bb = t.vs_current_bb /\ s.vs_prev_bb = t.vs_prev_bb /\
  enters_block fn s s1 /\ active_inst fn next s1 ==>
  ?t1. enters_block fn' t t1 /\ drop_control fn fn' s1 t1 /\
       ld_env_agree sites fn' (entry_prov fn s H) (entry_taint_vars fn s tn) s1 t1
Proof
  strip_tac >> drule ru_drop_lookup_filter >>
  disch_then (qspec_then `s.vs_current_bb` strip_assume_tac) >>
  qpat_x_assum `enters_block fn s s1` (strip_assume_tac o REWRITE_RULE [enters_block_def]) >>
  `MEM bb fn.fn_blocks` by metis_tac[venomExecProofsTheory.lookup_block_MEM] >>
  `bb_well_formed bb` by fs[wf_function_def,EVERY_MEM] >>
  `!i. MEM i bb.bb_instructions /\ i.inst_opcode = PHI ==> MEM i (fn_insts fn')` by
    (rpt strip_tac >> CCONTR_TAC >> res_tac >> gvs[]) >>
  qabbrev_tac `ys = FILTER (\i. MEM i (fn_insts fn')) bb.bb_instructions` >>
  `lookup_block t.vs_current_bb fn'.fn_blocks = SOME (bb with bb_instructions := ys)` by
    (qpat_assum `s.vs_current_bb = t.vs_current_bb` (fn th => once_rewrite_tac[GSYM th]) >>
     simp[Abbr `ys`]) >>
  `phi_prefix_length ys = phi_prefix_length bb.bb_instructions /\
   TAKE (phi_prefix_length bb.bb_instructions) ys =
     TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions /\
   FILTER (\i. MEM i (fn_insts fn')) (TAKE (phi_prefix_length bb.bb_instructions)
         bb.bb_instructions) = TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions` by
    (simp[Abbr `ys`] >> irule ru_drop_phi_prefix >> fs[bb_well_formed_def] >>
     first_assum ACCEPT_TAC) >>
  `!k. k < phi_prefix_length bb.bb_instructions ==> EL k ys = EL k bb.bb_instructions` by
    (rpt strip_tac >> qpat_assum `TAKE _ ys = _` (mp_tac o Q.AP_TERM `EL k`) >>
     simp[rich_listTheory.EL_TAKE]) >>
  `eval_phis s ys = OK s_phi` by
    (`eval_phis s ys = eval_phis s bb.bb_instructions` by
       (irule venomExecProofsTheory.eval_phis_same_phi_prefix >> metis_tac[]) >> simp[]) >>
  `phis_prov s.vs_prev_bb H ys = phis_prov s.vs_prev_bb H bb.bb_instructions /\
   phis_taint s.vs_prev_bb tn ys = phis_taint s.vs_prev_bb tn bb.bb_instructions` by
    (once_rewrite_tac[ptrPhiUpdateTheory.phis_prov_prefix,ptrPhiUpdateTheory.phis_taint_prefix] >> simp[]) >>
  `EVERY (\i. MEM i (fn_insts fn')) ys` by simp[Abbr `ys`,EVERY_FILTER,EVERY_MEM] >>
  drule_all o1LowerDloadPhiTheory.ld_env_eval_phis >> strip_tac >>
  rename1 `eval_phis t ys = OK tp` >>
  qexists_tac `tp with vs_inst_idx := phi_prefix_length ys` >>
  `s_phi = s with vs_vars := s_phi.vs_vars /\ tp = t with vs_vars := tp.vs_vars` by
    metis_tac[venomExecProofsTheory.eval_phis_only_updates_vs_vars] >>
  conj_tac >- (simp[enters_block_def] >> qexistsl_tac [`bb with bb_instructions := ys`,`tp`] >>
               simp[Abbr `ys`]) >>
  conj_tac
  >- (simp[drop_control_def] >>
      qpat_assum `s_phi = _` (fn th => once_rewrite_tac[th]) >>
      qpat_assum `tp = _` (fn th => once_rewrite_tac[th]) >>
      simp[] >> qexists_tac `bb` >>
      simp[Abbr `ys`,venomExecProofsTheory.phi_prefix_length_le,listTheory.LENGTH_TAKE_EQ] >>
      metis_tac[venomExecProofsTheory.phi_prefix_length_lt_wf]) >>
  gvs[entry_prov_def,entry_taint_vars_def,ld_env_agree_def]
QED

Theorem ru_drop_branch_entry:
  ^drop_input /\ ^lo_facts ==>
  !stk PG G tn fn i s fn' t n a U B HP H sites ts fuel s' t' s1 next.
    ^guarded_source /\ is_terminator i.inst_opcode /\
    lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\ active_inst fn' i t /\
    drop_boundary vs Ck C' lo D stk PG G tn fn i s t n a U B HP H sites ts /\
    step_inst fuel Ck i s = OK s' /\ step_inst fuel C' i t = OK t' /\
    s'.vs_current_bb = t'.vs_current_bb /\ s'.vs_prev_bb = t'.vs_prev_bb /\
    ~s'.vs_halted /\ enters_block fn s' s1 /\ active_inst fn next s1 ==>
    ?t1. enters_block fn' t' t1 /\
      drop_boundary vs Ck C' lo D stk PG (entry_prov fn s' G)
        (entry_taint_vars fn s' tn) fn next s1 t1
        n a U B HP (entry_prov fn s' H) sites ts
Proof
  strip_tac >>
  `o1_ctx_shape_at ShapeO2 Ck` by metis_tac[ru_drop_statics] >>
  rpt gen_tac >> strip_tac >>
  `MEM i.inst_opcode [JMP; JNZ; DJMP]` by
    metis_tac[o1LowerDloadRunnerBoundaryTheory.ld_terminator_ok_branch] >>
  qhdtm_assum `drop_boundary`
    (strip_assume_tac o REWRITE_RULE [drop_boundary_def]) >>
  `target = fn'` by metis_tac[optionTheory.SOME_11] >> pop_assum SUBST_ALL_TAC >>
  `frame_reachable F vs Ck stk PG G tn fn i s` by metis_tac[occ_frame_reachable_projection] >>
  `active_inst fn i s` by
    metis_tac[o1ContractSimplifyCfgSrcFrameTheory.scfg_frame_reachable_active] >>
  `MEM fn Ck.ctx_functions` by metis_tac[frame_reachable_functions_member] >>
  `wf_function fn` by fs[o1_ctx_shape_at_def,EVERY_MEM,o1_fn_shape_at_def] >>
  `occ_frame_reachable vs Ck stk PG (entry_prov fn s' G)
     (entry_taint_vars fn s' tn) fn next s1 n a U B HP (entry_prov fn s' H)` by
    (irule occ_frame_reachable_block >> metis_tac[]) >>
  `occurrence_annotation_ok (dyn_floor Ck vs) n a U B HP (entry_prov fn s' H)
     stk PG (entry_prov fn s' G) s1` by
    (irule occurrence_annotation_block >> metis_tac[]) >>
  qhdtm_assum `ld_joint_core`
    (strip_assume_tac o REWRITE_RULE [ld_joint_core_def]) >>
  `ld_env_agree sites fn' H tn s' t'` by
    (irule o1LowerDloadPhiEntryTheory.ld_env_branch_transport >> metis_tac[]) >>
  `s' = s with <|vs_current_bb := s'.vs_current_bb; vs_prev_bb := s'.vs_prev_bb;
                vs_inst_idx := s'.vs_inst_idx|> /\
   t' = t with <|vs_current_bb := t'.vs_current_bb; vs_prev_bb := t'.vs_prev_bb;
                vs_inst_idx := t'.vs_inst_idx|>` by
    metis_tac[o1LowerDloadPhiEntryTheory.ld_branch_noncontrol] >>
  `s'.vs_labels = t'.vs_labels` by
    (qpat_assum `s' = _` (fn th => once_rewrite_tac[th]) >>
     qpat_assum `t' = _` (fn th => once_rewrite_tac[th]) >> fs[ld_joint_local_fields_def]) >>
  drule_all ru_drop_enter_block >> strip_tac >>
  qpat_x_assum `Ck = _` SUBST_ALL_TAC >>
  qexists_tac `t1` >> simp[] >>
  `s1 = s' with <|vs_vars := s1.vs_vars; vs_inst_idx := s1.vs_inst_idx|> /\
   t1 = t' with <|vs_vars := t1.vs_vars; vs_inst_idx := t1.vs_inst_idx|>` by
     metis_tac[ru_drop_enter_fields] >>
  `drop_frame sites lo a fn fn' HP s1 t1` by
     (simp[drop_frame_def] >>
          qpat_assum `s1 = _` (fn th => once_rewrite_tac[th]) >>
          qpat_assum `t1 = _` (fn th => once_rewrite_tac[th]) >>
          qpat_assum `s' = _` (fn th => once_rewrite_tac[th]) >>
          qpat_assum `t' = _` (fn th => once_rewrite_tac[th]) >>
          fs[drop_frame_def,ld_params_agree_def,ld_joint_allocas_def] >>
          rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `ld_joint_core (dyn_floor (remove_unused_context_with remove_unused_keep_alloca_op C) vs)
     lo D (a::MAP (\u. u.of_owner) U) B (entry_prov fn s' H) (entry_prov fn s' G)
     sites fn' (entry_taint_vars fn s' tn) s1 t1` by
     (simp[ld_joint_core_def] >>
      conj_tac >- fs[occurrence_annotation_ok_def] >>
      qpat_assum `s1 = _` (fn th => once_rewrite_tac[th]) >>
      qpat_assum `t1 = _` (fn th => once_rewrite_tac[th]) >>
      qpat_assum `s' = _` (fn th => once_rewrite_tac[th]) >>
      qpat_assum `t' = _` (fn th => once_rewrite_tac[th]) >>
      simp[ld_joint_local_fields_def,o1LowerDloadSharedTheory.ld_shared_agree_def,entry_taint_vars_def] >>
      Cases_on `lookup_block t'.vs_current_bb fn.fn_blocks` >>
      fs[ld_joint_local_fields_def,o1LowerDloadSharedTheory.ld_shared_agree_def] >>
      rpt conj_tac >>
      qpat_assum `s.vs_call_ctx = t.vs_call_ctx` (fn th => once_rewrite_tac[GSYM th]) >>
      first_assum ACCEPT_TAC) >>
  simp[drop_boundary_def] >>
  qpat_assum `t1 = _` (fn th => once_rewrite_tac[th]) >>
  qpat_assum `t' = _` (fn th => once_rewrite_tac[th]) >>
  Cases_on `ts` >> fs[sortingTheory.SORTED_DEF]
QED

(* 2c. One deleted ALLOCA.  Owner: drop half; cites drop_alloca_skip_next,
   and decode_stop_head_opcode for no decode stop at an ALLOCA. *)
Triviality ru_drop_saved_bound:
  !U stk ts. drop_saved C' sites lo U stk ts /\
    EVERY (\f. f.cf_state.vs_alloca_next <= limit) stk /\
    MEM owner (MAP (\u. u.of_owner) U) /\ FLOOKUP sites (owner,aid) = SOME (b,c,z) ==>
    b + z <= limit
Proof
  Induct >> simp[drop_saved_def] >> rpt strip_tac >> gvs[] >>
  fs[drop_frame_def] >> res_tac >> decide_tac
QED

Triviality ru_drop_alloca_ghosts:
  drop_ghosts lo fl sites target HP H PG G tn PG' G' tn' /\
  i.inst_opcode = ALLOCA /\ i.inst_outputs = [out] /\ i.inst_operands = [Lit amount] /\
  ~MEM out (fn_ir_vars target) /\
  (!k. k IN new_site_bytes s u ==> lo <= k /\ k < fl) /\
  (!id b c z k. FLOOKUP sites id = SOME (b,c,z) /\ k < z ==>
                 b+k NOTIN new_site_bytes s u) ==>
  drop_ghosts lo fl sites target HP (occurrence_step a HP H i u) PG
    (step_prov PG G i u) (step_taint i s u tn) PG' G' tn'
Proof
  strip_tac >> simp[drop_ghosts_def,occurrence_step_def,step_prov_def,step_taint_def,
                    o1FrameLockstepTheory.FLOOKUP_set_prov,
                    frameRelocationMemoryTheory.allocation_mem_taint,
                    out_taint_def,eval_operand_def,store_taint_def,adopt_reset_def,imm_taint_def] >>
  fs[drop_ghosts_def] >> rpt conj_tac
  >- (gen_tac >> Cases_on `MEM v (fn_ir_vars target)` >> Cases_on `v = out` >> gvs[])
  >- (simp[FLOOKUP_EXT,FUN_EQ_THM,FLOOKUP_DRESTRICT,o2Keep2StepTheory.FLOOKUP_set_var_taint] >>
      gen_tac >> Cases_on `x = out` >> gvs[]) >>
  rpt strip_tac
  >- (`i' NOTIN new_site_bytes s u` by (strip_tac >> res_tac >> decide_tac) >> fs[])
  >- (`i' NOTIN new_site_bytes s u` by (strip_tac >> res_tac >> decide_tac) >> fs[]) >>
  `b+k NOTIN new_site_bytes s u` by metis_tac[] >>
  qpat_x_assum `!id b c z k. _ ==> (c+k IN tn'.t_mem <=> _)`
    (qspecl_then [`id`,`b`,`c`,`z`,`k`] mp_tac) >> simp[]
QED

Theorem ru_drop_alloca_skip:
  ^drop_input /\ ^lo_facts ==>
  !stk PG G tn fn i s stk' PG' G' tn' fn' t.
    frame_reachable_while F ^not_stopped vs Ck stk PG G tn fn i s /\ active_inst fn i s /\
    drop_aligned vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' t /\
    ~^source_after /\ ~MEM i (fn_insts fn') ==>
    ?G1 tn1 i1 s1.
      frame_reachable_while F ^not_stopped vs Ck stk PG G1 tn1 fn i1 s1 /\
      active_inst fn i1 s1 /\
      s1.vs_current_bb = s.vs_current_bb /\ s1.vs_inst_idx = SUC s.vs_inst_idx /\
      drop_aligned vs Ck C' lo D stk PG G1 tn1 fn i1 s1 stk' PG' G' tn' fn' t /\
      ~^(after_copy ``fn:ir_function`` ``s1:venom_state``)
Proof
  strip_tac >>
  `o1_ctx_shape_at ShapeO2 Ck /\ EVERY (\fn. wf_ssa fn) Ck.ctx_functions` by
    metis_tac[ru_drop_statics] >>
  qpat_x_assum `Ck = _` kall_tac >>
  rpt gen_tac >> strip_tac >>
  `frame_reachable F vs Ck stk PG G tn fn i s` by
    metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted] >>
  `MEM fn Ck.ctx_functions` by metis_tac[frame_reachable_functions_member] >>
  `wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn` by
    fs[o1_ctx_shape_at_def,EVERY_MEM,o1_fn_shape_at_def] >>
  `ssa_form fn` by fs[wf_ssa_def] >>
  qhdtm_assum `drop_aligned` (strip_assume_tac o REWRITE_RULE [drop_aligned_def]) >>
  `unused_alloca_drop fn fn'` by (gvs[drop_boundary_def]) >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        get_instruction bb s.vs_inst_idx = SOME i` by
    (irule lowerDloadPtrRawReachableTheory.active_inst_block_lookup >> fs[wf_function_def]) >>
  `MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions` by
    (fs[get_instruction_def,AllCaseEqs()] >> metis_tac[venomExecProofsTheory.lookup_block_MEM,MEM_EL]) >>
  drule ru_drop_lookup_filter >> disch_then (qspec_then `s.vs_current_bb` strip_assume_tac) >>
  `i.inst_opcode = ALLOCA` by metis_tac[] >>
  `inst_wf i` by (fs[fn_inst_wf_def] >> metis_tac[]) >>
  `?amount out. i.inst_operands = [Lit amount] /\ i.inst_outputs = [out]` by
    (fs[inst_wf_def] >> Cases_on `i.inst_outputs` >> gvs[LENGTH_EQ_NUM_compute]) >>
  `~MEM out (fn_ir_vars fn')` by (irule drop_output_absent >> qexistsl_tac [`bb`,`fn`,`i`] >> simp[]) >>
  `~decode_stop G tn fn s` by
    (strip_tac >> drule_all decodeStopReachTheory.decode_stop_head_opcode >>
     simp[decodeAbortDefsTheory.pure_decode_opcode_def,decodeAbortDefsTheory.operand_only_opcode_def]) >>
  `?u. step_inst 0 Ck i s = OK u` by
    (simp[step_inst_non_invoke,step_inst_base_opcode_eqs,exec_alloca_def] >>
     Cases_on `FLOOKUP s.vs_allocas i.inst_id` >> simp[] >> PairCases_on `x` >> simp[]) >>
  `exec_alloca i s amount = OK u` by
    metis_tac[o1LowerDloadPairedAllocationTheory.lower_dload_step_alloca] >>
  `u.vs_current_bb = s.vs_current_bb /\ u.vs_initial_fmp = s.vs_initial_fmp` by
    gvs[exec_alloca_def,AllCaseEqs(),update_var_def] >>
  `?i1. active_inst fn i1 (u with vs_inst_idx := SUC s.vs_inst_idx)` by
    metis_tac[o1LowerDloadReadinessTheory.ld_alloca_successor_active] >>
  qabbrev_tac `s1 = u with vs_inst_idx := SUC s.vs_inst_idx` >>
  `frame_reachable_while F ^not_stopped vs Ck stk PG (step_prov PG G i u)
      (step_taint i s u tn) fn i1 s1` by
    (simp[Abbr `s1`] >> irule (SIMP_RULE (srw_ss()) [] (Q.SPEC `F` frame_reachable_while_next)) >> simp[is_terminator_def] >>
     metis_tac[]) >>
  `EVERY wf_function Ck.ctx_functions` by fs[o1_ctx_shape_at_def,EVERY_MEM,o1_fn_shape_at_def] >>
  `raw_reachable vs Ck fn i1 s1` by
    metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted,frameRawProjectionTheory.frame_reachable_raw] >>
  `raw_mem_ok Ck fn i1 s1` by
    fs[src_inv_of_def,mem_inv_raw_reachable] >>
  `u.vs_alloca_next < dimword (:256)` by fs[raw_mem_ok_def,Abbr `s1`] >>
  `drop_boundary vs Ck C' lo D stk PG (step_prov PG G i u) (step_taint i s u tn)
     fn i1 s1 t n a U (occurrence_sites_step a B i u) HP (occurrence_step a HP H i u) sites
     (MAP (\f. f.cf_state) stk')` by
    (simp[Abbr `s1`] >> irule drop_alloca_skip_next >> metis_tac[]) >>
  qexistsl_tac [`step_prov PG G i u`,`step_taint i s u tn`,`i1`,`s1`] >> simp[Abbr `s1`] >>
  conj_tac
  >- (simp[drop_aligned_def] >> qexistsl_tac [`n`,`a`,`U`,`occurrence_sites_step a B i u`,
          `HP`,`occurrence_step a HP H i u`,`sites`] >> gvs[] >>
      irule ru_drop_alloca_ghosts >> simp[] >>
      conj_tac
      >- (gen_tac >> disch_tac >>
          Cases_on `FLOOKUP s.vs_allocas i.inst_id`
          >- (drule_all frameRelocationMemoryTheory.exec_alloca_fresh_fields >> strip_tac >>
              `i.inst_id NOTIN FDOM s.vs_allocas` by fs[FLOOKUP_DEF] >>
              drule_all frameRelocationMemoryTheory.new_site_bytes_fresh >> simp[] >> strip_tac >>
              `lo <= s.vs_alloca_next` by fs[drop_boundary_def,drop_frame_def] >>
              `FLOOKUP u.vs_allocas i.inst_id = SOME (s.vs_alloca_next,w2n amount)` by
                simp[FLOOKUP_UPDATE] >>
              Cases_on `ctx_has_dalloca Ck`
              >- (`allocas_below_fmp (u with vs_inst_idx := SUC s.vs_inst_idx)` by (fs[ptr_discipline_of_def] >> res_tac) >>
                  `(u with vs_inst_idx := SUC s.vs_inst_idx).vs_initial_fmp = vs.vs_initial_fmp` by metis_tac[ctxLookupAgreeTheory.raw_reachable_initial_fmp] >>
                  `s.vs_alloca_next + w2n amount <= w2n vs.vs_initial_fmp` by
                    (qpat_x_assum `allocas_below_fmp _` mp_tac >>
                     simp[allocas_below_fmp_def] >> strip_tac >>
                     first_x_assum (qspecl_then [`i.inst_id`,`s.vs_alloca_next`,`w2n amount`] mp_tac) >>
                     fs[FLOOKUP_UPDATE]) >>
                  gvs[dyn_floor_def] >> decide_tac) >>
              gvs[dyn_floor_def,exec_alloca_def,AllCaseEqs(),update_var_def] >> decide_tac) >>
          drule_all frameRelocationMemoryTheory.exec_alloca_cached_fields >> strip_tac >>
          fs[frameRelocationMemoryTheory.new_site_bytes_unchanged]) >>
      rpt strip_tac >>
      `b + z <= s.vs_alloca_next` by
        (fs[drop_boundary_def,ld_joint_core_def,ld_joint_geometry_def] >>
         `id IN FDOM sites` by fs[FLOOKUP_DEF] >>
         PairCases_on `id` >> gvs[] >>
         Cases_on `id0 = a`
         >- (gvs[drop_frame_def] >>
             qpat_x_assum `!aid b c z. FLOOKUP sites (_,aid) = SOME (b,c,z) ==> b+z <= s.vs_alloca_next /\ _`
               (qspecl_then [`id1`,`b`,`c`,`z`] mp_tac) >> simp[]) >>
         `MEM id0 (MAP (\ofr:occurrence_frame. ofr.of_owner) U)` by
           (qpat_assum `!id. id IN FDOM sites ==> _`
              (fn th => qpat_assum `(id0,id1) IN FDOM sites` (mp_tac o MATCH_MP th)) >>
            PURE_REWRITE_TAC [pairTheory.FST] >>
            disch_then DISJ_CASES_TAC >> gvs[]) >>
         irule ru_drop_saved_bound >>
         qexistsl_tac [`C'`,`U`,`id1`,`c`,`lo`,`id0`,`sites`,`stk`,`MAP (\f. f.cf_state) stk'`] >>
         gvs[] >>
         qpat_assum `occ_frame_reachable _ _ _ _ _ _ _ _ s _ _ _ _ _ _`
           (mp_tac o MATCH_MP o1LowerDloadStackFrontierTheory.ld_occ_saved_frontiers) >> fs[]) >>
      Cases_on `FLOOKUP s.vs_allocas i.inst_id`
      >- (drule_all frameRelocationMemoryTheory.exec_alloca_fresh_fields >> strip_tac >>
          `i.inst_id NOTIN FDOM s.vs_allocas` by fs[FLOOKUP_DEF] >>
          drule_all frameRelocationMemoryTheory.new_site_bytes_fresh >> strip_tac >> fs[] >> decide_tac) >>
      drule_all frameRelocationMemoryTheory.exec_alloca_cached_fields >> strip_tac >>
      `new_site_bytes s u = {}` by metis_tac[frameRelocationMemoryTheory.new_site_bytes_unchanged] >> fs[]) >>
  rpt gen_tac >> CCONTR_TAC >> gvs[] >>
  `b <= s.vs_inst_idx /\ s.vs_inst_idx <= e` by decide_tac >>
  drule_all revert_forward_pair_interval_opcode >> simp[]
QED

(* 2d. The walk over deleted ALLOCAs to the target's instruction, by
   induction on what is left of the block.  Owner: drop half. *)
Theorem ru_drop_alloca_walk:
  ^drop_input /\ ^lo_facts ==>
  !m stk PG G tn fn i s stk' PG' G' tn' fn' j t bb.
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    LENGTH bb.bb_instructions - s.vs_inst_idx = m /\
    frame_reachable_while F ^not_stopped vs Ck stk PG G tn fn i s /\ active_inst fn i s /\
    drop_aligned vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' t /\
    ~^source_after /\ active_inst fn' j t ==>
    ?G1 tn1 s1.
      frame_reachable_while F ^not_stopped vs Ck stk PG G1 tn1 fn j s1 /\
      active_inst fn j s1 /\
      drop_aligned vs Ck C' lo D stk PG G1 tn1 fn j s1 stk' PG' G' tn' fn' t /\
      ~^(after_copy ``fn:ir_function`` ``s1:venom_state``)
Proof
  strip_tac >> completeInduct_on `m` >> rpt gen_tac >> strip_tac >>
  Cases_on `MEM i (fn_insts fn')`
  >- (`o1_ctx_shape_at ShapeO2 Ck /\ o1_ctx_shape_at ShapeO2 C'` by
        metis_tac[ru_drop_statics] >>
      `frame_reachable F vs Ck stk PG G tn fn i s` by
        metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted] >>
      `MEM fn Ck.ctx_functions` by metis_tac[frame_reachable_functions_member] >>
      qpat_assum `drop_aligned _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
        (strip_assume_tac o REWRITE_RULE [drop_aligned_def]) >>
      `MEM fn' C'.ctx_functions` by metis_tac[venomInstTheory.lookup_function_MEM] >>
      `wf_function fn /\ wf_function fn'` by fs[o1_ctx_shape_at_def,EVERY_MEM,o1_fn_shape_at_def] >>
      `?b. lookup_block s.vs_current_bb fn.fn_blocks = SOME b /\ get_instruction b s.vs_inst_idx = SOME i` by
        (irule lowerDloadPtrRawReachableTheory.active_inst_block_lookup >> fs[wf_function_def]) >>
      `?b. lookup_block t.vs_current_bb fn'.fn_blocks = SOME b /\ get_instruction b t.vs_inst_idx = SOME j` by
        (irule lowerDloadPtrRawReachableTheory.active_inst_block_lookup >> fs[wf_function_def]) >>
      `drop_control fn fn' s t` by gvs[drop_boundary_def,drop_frame_def] >>
      `i = j` by
        (gvs[drop_control_def,get_instruction_def,AllCaseEqs()] >>
         mp_tac (Q.ISPECL [`b.bb_instructions`,`\k:instruction. MEM k (fn_insts fn')`,`s.vs_inst_idx`] filter_take_el) >> simp[]) >>
      qexistsl_tac [`G`,`tn`,`s`] >> gvs[]) >>
  mp_tac (Q.INST [`C` |-> `C`,`C'` |-> `C'`,`Ck` |-> `Ck`,`vs` |-> `vs`,
    `lo` |-> `lo`,`D` |-> `D`,`rpolicy` |-> `rpolicy`,`view` |-> `view`] ru_drop_alloca_skip) >>
  impl_tac >- simp[] >>
  disch_then (qspecl_then
    [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`,`stk'`,`PG'`,`G'`,`tn'`,`fn'`,`t`] mp_tac) >> simp[] >>
  impl_tac >- fs[] >> strip_tac >>
  rename1 `s_next.vs_inst_idx = SUC s.vs_inst_idx` >>
  rename1 `active_inst fn next s_next` >>
  rename1 `drop_aligned _ _ _ _ _ stk PG Gnext tnnext fn next s_next stk' PG' G' tn' fn' t` >>
  first_x_assum (qspec_then `LENGTH bb.bb_instructions - s_next.vs_inst_idx` mp_tac) >>
  impl_tac >- (gvs[drop_aligned_def,drop_boundary_def,drop_frame_def,drop_control_def] >> decide_tac) >>
  disch_then (qspecl_then [`stk`,`PG`,`Gnext`,`tnnext`,`fn`,`next`,`s_next`,`stk'`,`PG'`,`G'`,`tn'`,`fn'`,`j`,`t`,`bb`] mp_tac) >> fs[] >>
  impl_tac >- (rpt gen_tac >>
    qpat_x_assum `!bb b e. lookup_block s_next.vs_current_bb fn.fn_blocks = SOME bb ==> _`
      (qspecl_then [`bb`,`b`,`e`] mp_tac) >> fs[]) >> simp[]
QED

(* 3. One retained instruction outside every revert forwarding.  The step
   lemmas of LowerDload are over ld_joint_boundary, whose target keeps
   every instruction; these are over ld_joint_core, which drop_boundary
   carries. *)
val core_premises = ``
  ^guarded_source /\ ~^source_after /\ ~in_revert_forward fn s /\
  i.inst_opcode <> INVOKE /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\ active_inst fn' i t /\
  drop_boundary vs Ck C' lo D stk PG G tn fn i s t n a U B HP H sites ts``;

(* The step's results in pairs, with ok as the claim on two OK states. *)
fun paired_steps ok = ``
  case (step_inst fuel Ck i s, step_inst fuel C' i t) of
    (OK s', OK t') => ^ok s' t'
  | (Halt s', Halt t') => dead_result_rel D (Halt s') (Halt t')
  | (Abort ab s', Abort ab' t') =>
      ab' = ab /\ (ab = Revert_abort ==> t'.vs_returndata = s'.vs_returndata)
  | (IntRet r s', IntRet r' t') => T
  | (Error e, Error e') => T
  | _ => F``;

fun core_step guard ok = (rhs o concl o DEPTH_CONV BETA_CONV) ``
  ^drop_input /\ ^lo_facts ==>
  !stk PG G tn fn i s fn' t n a U B HP H sites ts fuel.
    ^core_premises /\ ^guard ==> ^(paired_steps ok)``;

val core_kept = ``\s' t'.
  ld_joint_core (dyn_floor Ck vs) lo D (a::MAP (\u. u.of_owner) U) B
    (occurrence_step a HP H i s') (step_prov PG G i s') sites fn'
    (step_taint i s s' tn) s' t'``;

val boundary_kept = ``\s' t'.
  ?next sites'.
    active_inst fn next (s' with vs_inst_idx := SUC s.vs_inst_idx) /\
    sites SUBMAP sites' /\ FDOM sites' SUBSET (a,i.inst_id) INSERT FDOM sites /\
    drop_boundary vs Ck C' lo D stk PG (step_prov PG G i s') (step_taint i s s' tn)
      fn next (s' with vs_inst_idx := SUC s.vs_inst_idx)
      (t' with vs_inst_idx := SUC t.vs_inst_idx) n a U
      (occurrence_sites_step a B i s') HP (occurrence_step a HP H i s') sites' ts``;

fun class_step ops = core_step ``MEM i.inst_opcode ^ops`` core_kept;

(* 3a. Opcodes the O2 shape, the pointer row and the PHI prefix rule out. *)
Theorem ru_drop_core_excluded:
  ^drop_input /\ ^lo_facts ==>
  !stk PG G tn fn i s.
    ^guarded_source /\ active_inst fn i s ==>
    ~MEM i.inst_opcode [PHI; BUMP; MEMTOP; GETFMP; FMP_PARAM; DRET; RETFMP]
Proof
  cheat
QED

(* 3b. Values of the operands.  Models: ld_joint_assign, arithmetic, binary,
   unary, ternary, shift, compare and residual_scalar _step. *)
Theorem ru_drop_core_values:
  ^(class_step ``[ASSIGN; ADD; SUB; MUL; Div; SDIV; Mod; SMOD; Exp; ADDMOD; MULMOD;
    EQ; LT; GT; SLT; SGT; ISZERO; AND; OR; XOR; NOT; SHL; SHR; SAR;
    SIGNEXTEND; BYTE; OFFSET]``)
Proof
  cheat
QED

(* 3c. Reads of the environment and the parameters, GAS among them.  Models:
   ld_joint_gas_step, ld_joint_retpc_step, ld_joint_param_next,
   ld_joint_residual_scalar_step. *)
Theorem ru_drop_core_environment:
  ^(class_step ``[CALLER; ADDRESS; CALLVALUE; ORIGIN; GASPRICE; GAS; GASLIMIT; COINBASE;
    TIMESTAMP; NUMBER; PREVRANDAO; CHAINID; SELFBALANCE; BALANCE; BLOCKHASH;
    BASEFEE; CALLDATALOAD; CALLDATASIZE; CODESIZE; EXTCODESIZE; EXTCODEHASH;
    RETURNDATASIZE; BLOBHASH; BLOBBASEFEE; PARAM; RETPC_PARAM; INITIAL_FMP]``)
Proof
  cheat
QED

(* 3d. No effect on a normal exit.  Models: ld_joint_identity_step,
   ld_joint_assert_abort. *)
Theorem ru_drop_core_asserts:
  ^(class_step ``[NOP; ASSERT; ASSERT_UNREACHABLE]``)
Proof
  cheat
QED

(* 3e. Reads of memory and storage.  Models: ld_joint_mload_step,
   ld_joint_iload_step, ld_joint_range_read_next, ld_joint_storage_load_step. *)
Theorem ru_drop_core_reads:
  ^(class_step ``[MLOAD; ILOAD; SHA3; SLOAD; TLOAD]``)
Proof
  cheat
QED

(* 3f. Writes of memory.  Models: ld_joint_mstore_step, ld_joint_mcopy_step,
   ld_joint_clean_write_step, ld_joint_copy_abort. *)
Theorem ru_drop_core_memory_writes:
  ^(class_step ``[MSTORE; MSTORE8; MCOPY; CALLDATACOPY; CODECOPY; EXTCODECOPY; RETURNDATACOPY]``)
Proof
  cheat
QED

(* 3g. The data section.  No model: LowerDload replaces both. *)
Theorem ru_drop_core_data:
  ^(class_step ``[DLOAD; DLOADBYTES]``)
Proof
  cheat
QED

(* 3h. Storage, immutables and logs.  Models: ld_joint_storage_store_step,
   ld_joint_istore_step, ld_joint_log_step, ld_joint_static_abort. *)
Theorem ru_drop_core_effects:
  ^(class_step ``[SSTORE; TSTORE; ISTORE; LOG]``)
Proof
  cheat
QED

(* 3i. External calls and creations.  Models: ld_joint_call_next,
   ld_joint_delegatecall_next, ld_joint_create_next, ld_joint_create_abort,
   ld_joint_static_abort. *)
Theorem ru_drop_core_external:
  ^(class_step ``[CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2]``)
Proof
  cheat
QED

(* 3j. The frame pointer.  Models: ld_joint_dalloca_next_static,
   ld_joint_restore_next. *)
Theorem ru_drop_core_frame_pointer:
  ^(class_step ``[DALLOCA; SETFMP]``)
Proof
  cheat
QED

(* 3k. The general step over ld_joint_core: every instruction that neither
   ends a block, calls nor allocates.  From 3a to 3j by cases. *)
Theorem ru_drop_core_next:
  ^(core_step ``~is_terminator i.inst_opcode /\ i.inst_opcode <> ALLOCA`` core_kept)
Proof
  cheat
QED

(* 3l. A retained ALLOCA, fresh or repeated.  Cites
   drop_retained_alloca_lookup, drop_alloca_repeated_step,
   drop_alloca_fresh_step and drop_extend_geometry. *)
Theorem ru_drop_core_alloca:
  ^(core_step ``i.inst_opcode = ALLOCA`` boundary_kept)
Proof
  cheat
QED

(* 3m. Block ends.  Models: ld_joint_branch_step, ld_joint_ret_step,
   ld_joint_halt_result, ld_joint_static_abort. *)
Theorem ru_drop_core_terminator:
  ^(core_step ``is_terminator i.inst_opcode``
     ``\s':venom_state t':venom_state.
         s'.vs_current_bb = t'.vs_current_bb /\ s'.vs_prev_bb = t'.vs_prev_bb /\
         s'.vs_halted = t'.vs_halted``)
Proof
  cheat
QED

Triviality ru_drop_entry_no_phi:
  wf_function fn /\ first_block_no_phi fn /\ fn_entry_label fn = SOME lbl ==>
  ?bb. lookup_block lbl fn.fn_blocks = SOME bb /\
       EVERY (\i. i.inst_opcode <> PHI) bb.bb_instructions
Proof
  Cases_on `fn.fn_blocks` >>
  simp[fn_entry_label_def,entry_block_def,first_block_no_phi_def,lookup_block_def,FIND_thm] >>
  metis_tac[]
QED

Triviality ru_drop_entry_same:
  wf_function fn /\ first_block_no_phi fn /\ fn_entry_label fn = SOME lbl ==>
  (enters_block fn (^block_start) s <=> s = ^block_start)
Proof
  strip_tac >> drule_all ru_drop_entry_no_phi >> strip_tac >>
  simp[enters_block_def] >>
  drule venomExecProofsTheory.eval_phis_no_phis >>
  drule venomExecProofsTheory.no_phis_phi_prefix_length_zero >> simp[]
QED

Triviality ru_drop_entry_init:
  ^drop_input /\ ^lo_facts ==>
  !name fn fn' lbl i s.
     Ck.ctx_entry = SOME name /\ lookup_function name Ck.ctx_functions = SOME fn /\
     lookup_function name C'.ctx_functions = SOME fn' /\ fn_entry_label fn = SOME lbl /\
     enters_block fn (^block_start) s /\ active_inst fn i s ==>
     ?t. enters_block fn' (^block_start) t /\
         drop_aligned vs Ck C' lo D [] [] FEMPTY entry_taint fn i s
           [] [] FEMPTY entry_taint fn' t
Proof
  strip_tac >>
  `o1_ctx_shape_at ShapeO2 Ck /\ o1_ctx_shape_at ShapeO2 C' /\
   (!name fn. lookup_function name Ck.ctx_functions = SOME fn ==>
     ?fn'. lookup_function name C'.ctx_functions = SOME fn' /\
           unused_alloca_drop fn fn' /\ fn_entry_label fn' = fn_entry_label fn)` by
    metis_tac[ru_drop_statics] >>
  rpt gen_tac >> strip_tac >>
  `fn.fn_name = name /\ MEM fn Ck.ctx_functions /\ MEM fn' C'.ctx_functions` by
    metis_tac[venomInstTheory.lookup_function_MEM,ctxLookupAgreeHelpersTheory.lookup_function_selected_name] >>
  `wf_function fn /\ wf_function fn' /\ first_block_no_phi fn /\ first_block_no_phi fn'` by
    fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  `unused_alloca_drop fn fn' /\ fn_entry_label fn' = SOME lbl` by metis_tac[optionTheory.SOME_11] >>
  `s = ^block_start` by metis_tac[ru_drop_entry_same] >>
  `enters_block fn' (^block_start) s` by metis_tac[ru_drop_entry_same] >>
  `occ_frame_reachable vs Ck [] [] FEMPTY entry_taint fn i s 1 0 [] FEMPTY [] FEMPTY` by
    (irule occ_frame_reachable_entry >> metis_tac[]) >>
  `raw_reachable vs Ck fn i s` by
    (irule contextRawReachableTheory.raw_reachable_entry >> metis_tac[]) >>
  `raw_mem_ok Ck fn i s /\ dload_headroom_ok Ck fn i s` by
    (fs[src_inv_of_def,mem_inv_raw_reachable] >> res_tac) >>
  `s.vs_alloca_next < dimword (:256)` by fs[raw_mem_ok_def] >>
  `s.vs_allocas = FEMPTY /\ s.vs_alloca_next = vs.vs_alloca_next /\ s.vs_initial_fmp = vs.vs_initial_fmp` by
    fs[o1_run_state_ok_def,unitTransformDefsTheory.o1_initial_state_ok_def] >>
  `lo <= s.vs_alloca_next` by fs[ptr_discipline_of_def] >>
  `lo <= dyn_floor Ck vs` by
    (Cases_on `ctx_has_dalloca Ck` >>
     fs[dyn_floor_def,GSYM ctx_has_dalloca_def,lowerDloadDefsTheory.dload_headroom_ok_def] >> decide_tac) >>
  drule ru_drop_lookup_filter >> disch_then (qspec_then `lbl` strip_assume_tac) >>
  `?bb. lookup_block lbl fn.fn_blocks = SOME bb /\ 0 < LENGTH bb.bb_instructions` by
    (`?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\ get_instruction bb s.vs_inst_idx = SOME i` by
       (irule lowerDloadPtrRawReachableTheory.active_inst_block_lookup >> fs[wf_function_def]) >>
     qexists_tac `bb` >> gvs[get_instruction_def,AllCaseEqs()]) >>
  qexists_tac `s` >> simp[drop_aligned_def] >>
  qexistsl_tac [`1`,`0`,`[]`,`FEMPTY`,`[]`,`FEMPTY`,`FEMPTY`] >>
  simp[drop_boundary_def,drop_frame_def,drop_control_def,drop_saved_def,drop_saved_frames_def,
       ld_joint_core_def,ld_joint_geometry_def,ld_dyn_floor_ok_def,ld_joint_allocas_def,
       ld_joint_local_fields_def,ld_dyn_agree_def,o1LowerDloadSharedTheory.ld_shared_agree_refl,
       o1LowerDloadRelocationKernelTheory.ld_memory_agree_empty,ld_env_initial,ld_params_initial,
       occurrence_annotation_ok_def,occurrence_allocas_ok_def,occurrence_env_ok_def,occurrence_saved_ok_def,
       drop_ghosts_def,drop_site_reloc_def,entry_taint_def] >>
  gvs[entry_taint_def]
QED

Triviality ru_drop_aligned_pull:
  ^drop_input /\ ^lo_facts ==>
  !stk PG G tn fn i s stk' PG' G' tn' fn' j t.
    frame_reachable_while F ^not_stopped vs Ck stk PG G tn fn i s /\ active_inst fn i s /\
    drop_aligned vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' t /\
    ~^source_after /\ active_inst fn' j t /\ frame_reachable F vs C' stk' PG' G' tn' fn' j t ==>
    ^pulled stk' PG' G' tn' fn' j t
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by
    fs[drop_aligned_def,drop_boundary_def,drop_frame_def,drop_control_def] >>
  mp_tac (Q.INST [`C` |-> `C`,`C'` |-> `C'`,`Ck` |-> `Ck`,`vs` |-> `vs`,
    `lo` |-> `lo`,`D` |-> `D`,`rpolicy` |-> `rpolicy`,`view` |-> `view`] ru_drop_alloca_walk) >>
  impl_tac >- simp[] >>
  disch_then (qspecl_then [`LENGTH bb.bb_instructions - s.vs_inst_idx`,
    `stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`,`stk'`,`PG'`,`G'`,`tn'`,`fn'`,`j`,`t`,`bb`] mp_tac) >>
  impl_tac >- fs[] >> strip_tac >>
  simp[pullback_at_def] >>
  qexistsl_tac [`stk`,`PG`,`G1`,`tn1`,`fn`,`j`,`s1`] >>
  fs[ru_drop_inv_def,drop_pair_def,drop_aligned_def] >> metis_tac[]
QED

Triviality ru_drop_entry_pull:
  ^drop_input /\ ^lo_facts ==> ^entry_case
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  `C'.ctx_entry = Ck.ctx_entry /\ o1_ctx_shape_at ShapeO2 Ck /\ o1_ctx_shape_at ShapeO2 C' /\
   (!name fn. lookup_function name Ck.ctx_functions = SOME fn ==>
       ?fn'. lookup_function name C'.ctx_functions = SOME fn' /\
             unused_alloca_drop fn fn' /\ fn_entry_label fn' = fn_entry_label fn) /\
   (!name fn'. lookup_function name C'.ctx_functions = SOME fn' ==>
       ?fn. lookup_function name Ck.ctx_functions = SOME fn)` by metis_tac[ru_drop_statics] >>
  `?f. lookup_function name Ck.ctx_functions = SOME f` by metis_tac[] >>
  `fn_entry_label f = SOME lbl /\ unused_alloca_drop f fn` by metis_tac[optionTheory.SOME_11] >>
  `MEM f Ck.ctx_functions /\ MEM fn C'.ctx_functions` by metis_tac[venomInstTheory.lookup_function_MEM] >>
  `wf_function f /\ wf_function fn /\ first_block_no_phi f /\ first_block_no_phi fn` by
    fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  `s1 = ^block_start` by metis_tac[ru_drop_entry_same] >>
  `enters_block f (^block_start) (^block_start)` by metis_tac[ru_drop_entry_same] >>
  `?bb. lookup_block lbl f.fn_blocks = SOME bb /\ EVERY (\i. i.inst_opcode <> PHI) bb.bb_instructions` by
    metis_tac[ru_drop_entry_no_phi] >>
  `MEM bb f.fn_blocks` by metis_tac[venomExecProofsTheory.lookup_block_MEM] >>
  `bb_well_formed bb` by fs[wf_function_def,EVERY_MEM] >>
  `0 < LENGTH bb.bb_instructions` by (Cases_on `bb.bb_instructions` >> fs[bb_well_formed_def]) >>
  `active_inst f (HD bb.bb_instructions) (^block_start)` by
    (simp[active_inst_def,get_instruction_def] >> qexists_tac `bb` >> simp[] >>
     metis_tac[venomExecProofsTheory.lookup_block_label]) >>
  mp_tac (Q.INST [`C` |-> `C`,`C'` |-> `C'`,`Ck` |-> `Ck`,`vs` |-> `vs`,
    `lo` |-> `lo`,`D` |-> `D`,`rpolicy` |-> `rpolicy`,`view` |-> `view`] ru_drop_entry_init) >>
  impl_tac >- simp[] >> disch_then (qspecl_then [`name`,`f`,`fn`,`lbl`,
    `HD bb.bb_instructions`,`^block_start`] mp_tac) >> impl_tac >- fs[] >> strip_tac >>
  `t = s1` by metis_tac[ru_drop_entry_same] >>
  `frame_reachable_while F ^not_stopped vs Ck [] [] FEMPTY entry_taint f
      (HD bb.bb_instructions) (^block_start)` by
    (irule frame_reachable_while_entry >> metis_tac[]) >>
  `frame_reachable F vs C' [] [] FEMPTY entry_taint fn inst s1` by
    (irule frame_reachable_entry >> metis_tac[]) >>
  mp_tac (Q.INST [`C` |-> `C`,`C'` |-> `C'`,`Ck` |-> `Ck`,`vs` |-> `vs`,
    `lo` |-> `lo`,`D` |-> `D`,`rpolicy` |-> `rpolicy`,`view` |-> `view`] ru_drop_aligned_pull) >>
  impl_tac >- simp[] >>
  disch_then (qspecl_then [`[]`,`[]`,`FEMPTY`,`entry_taint`,`f`,`HD bb.bb_instructions`,
    `^block_start`,`[]`,`[]`,`FEMPTY`,`entry_taint`,`fn`,`inst`,`s1`] mp_tac) >>
  impl_tac >- (gvs[] >> simp[]) >> simp[]
QED

Triviality ru_drop_branch_outside:
  wf_function fn /\ active_inst fn i s /\ MEM i.inst_opcode [JMP; JNZ; DJMP] ==>
  ~decode_stop G tn fn s /\ ~^source_after /\ ~in_revert_forward fn s
Proof
  strip_tac >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        get_instruction bb s.vs_inst_idx = SOME i` by
    (irule lowerDloadPtrRawReachableTheory.active_inst_block_lookup >> fs[wf_function_def]) >>
  conj_tac >- (strip_tac >> drule_all decode_stop_head_opcode >>
    fs[decodeAbortDefsTheory.pure_decode_opcode_def,decodeAbortDefsTheory.operand_only_opcode_def]) >>
  conj_tac >- (CCONTR_TAC >> gvs[] >>
    `b <= s.vs_inst_idx` by decide_tac >> drule_all revert_forward_pair_interval_opcode >> fs[]) >>
  simp[in_revert_forward_def] >> strip_tac >>
  drule_all memSafeRunTheory.revert_forward_at_opcode >> fs[]
QED

Triviality ru_drop_branch_pair:
  ^drop_input /\ ^lo_facts ==>
  !stk PG G tn fn i s stk' PG' G' tn' fn' j t.
    frame_reachable_while F ^not_stopped vs Ck stk PG G tn fn i s /\
    ru_drop_inv vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' j t /\
    MEM j.inst_opcode [JMP; JNZ; DJMP] ==>
    i = j /\ active_inst fn i s /\ ~decode_stop G tn fn s /\
    ~^source_after /\ ~in_revert_forward fn s /\
    drop_pair vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' j t
Proof
  strip_tac >>
  `o1_ctx_shape_at ShapeO2 Ck` by metis_tac[ru_drop_statics] >>
  rpt gen_tac >> strip_tac >>
  `i = j` by fs[ru_drop_inv_def,drop_revert_tail_def,drop_pair_def] >>
  `frame_reachable F vs Ck stk PG G tn fn i s` by
    metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted] >>
  `active_inst fn i s /\ MEM fn Ck.ctx_functions` by
    metis_tac[o1ContractSimplifyCfgSrcFrameTheory.scfg_frame_reachable_active,frame_reachable_functions_member] >>
  `wf_function fn` by fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  `~decode_stop G tn fn s /\ ~^source_after /\ ~in_revert_forward fn s` by
    (irule ru_drop_branch_outside >> metis_tac[]) >>
  gvs[ru_drop_inv_def] >> metis_tac[]
QED

Triviality ru_drop_jump_steps:
  ^drop_input /\ ^lo_facts ==>
  !stk PG G tn fn i s stk' PG' G' tn' fn' t fuel.
    frame_reachable_while F ^not_stopped vs Ck stk PG G tn fn i s /\
    ru_drop_inv vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' i t /\
    MEM i.inst_opcode [JMP; JNZ; DJMP] ==>
    ^(paired_steps ``\s':venom_state t':venom_state.
        s'.vs_current_bb = t'.vs_current_bb /\ s'.vs_prev_bb = t'.vs_prev_bb /\
        s'.vs_halted = t'.vs_halted``)
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  drule_all ru_drop_branch_pair >> strip_tac >>
  qhdtm_assum `drop_pair` (strip_assume_tac o REWRITE_RULE [drop_pair_def]) >>
  mp_tac (Q.INST [`C` |-> `C`,`C'` |-> `C'`,`Ck` |-> `Ck`,`vs` |-> `vs`,
    `lo` |-> `lo`,`D` |-> `D`,`rpolicy` |-> `rpolicy`,`view` |-> `view`] ru_drop_core_terminator) >>
  impl_tac >- simp[] >>
  disch_then (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`,`fn'`,`t`,`n`,`a`,`U`,
    `B`,`HP`,`H`,`sites`,`MAP (\f. f.cf_state) stk'`,`fuel`] mp_tac) >>
  impl_tac >- fs[is_terminator_def] >> simp[]
QED

Triviality ru_drop_entry_jump:
  ^drop_input /\ ^lo_facts ==>
  !stk PG G tn fn i s stk' PG' G' tn' fn' t s' s1 i1 fuel.
    ^guarded_source /\
    ru_drop_inv vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' i t /\
    is_terminator i.inst_opcode /\ step_inst fuel Ck i s = OK s' /\ ~s'.vs_halted /\
    enters_block fn s' s1 /\ active_inst fn i1 s1 ==>
    ?t' t1. step_inst fuel C' i t = OK t' /\ ~t'.vs_halted /\ enters_block fn' t' t1 /\
      drop_aligned vs Ck C' lo D
        stk PG (entry_prov fn s' G) (entry_taint_vars fn s' tn) fn i1 s1
        stk' PG' (entry_prov fn' t' G') (entry_taint_vars fn' t' tn') fn' t1
Proof
  strip_tac >>
  `o1_ctx_shape_at ShapeO2 Ck /\ EVERY (\f. wf_ssa f) Ck.ctx_functions` by
    metis_tac[ru_drop_statics] >>
  rpt gen_tac >> strip_tac >>
  `MEM i.inst_opcode [JMP; JNZ; DJMP]` by metis_tac[o1LowerDloadRunnerBoundaryTheory.ld_terminator_ok_branch] >>
  drule_all ru_drop_branch_pair >> strip_tac >>
  `?u. step_inst fuel C' i t = OK u /\ s'.vs_current_bb = u.vs_current_bb /\
       s'.vs_prev_bb = u.vs_prev_bb /\ ~u.vs_halted` by
    (mp_tac (Q.INST [`C` |-> `C`,`C'` |-> `C'`,`Ck` |-> `Ck`,`vs` |-> `vs`,
      `lo` |-> `lo`,`D` |-> `D`,`rpolicy` |-> `rpolicy`,`view` |-> `view`] ru_drop_jump_steps) >>
     impl_tac >- simp[] >> disch_then (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`,
       `stk'`,`PG'`,`G'`,`tn'`,`fn'`,`t`,`fuel`] mp_tac) >> impl_tac >- simp[] >>
     qpat_assum `step_inst fuel Ck i s = OK s'` (fn th => PURE_REWRITE_TAC [th]) >>
     Cases_on `step_inst fuel C' i t` >> simp[]) >>
  qexists_tac `u` >> simp[] >>
  qhdtm_assum `drop_pair` (strip_assume_tac o REWRITE_RULE [drop_pair_def]) >>
  `MEM fn Ck.ctx_functions` by metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted,frame_reachable_functions_member] >>
  `wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn` by fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  `unused_alloca_drop fn fn'` by (fs[drop_boundary_def] >> metis_tac[optionTheory.SOME_11]) >>
  mp_tac (Q.INST [`C` |-> `C`,`C'` |-> `C'`,`Ck` |-> `Ck`,`vs` |-> `vs`,
    `lo` |-> `lo`,`D` |-> `D`,`rpolicy` |-> `rpolicy`,`view` |-> `view`] ru_drop_branch_entry) >>
  impl_tac >- simp[] >> disch_then (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`,
    `fn'`,`t`,`n`,`a`,`U`,`B`,`HP`,`H`,`sites`,`MAP (\f. f.cf_state) stk'`,`fuel`,`s'`,`u`,`s1`,`i1`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  qpat_x_assum `Ck = _` SUBST_ALL_TAC >>
  qexists_tac `t1` >> simp[drop_aligned_def] >>
  qexistsl_tac [`n`,`a`,`U`,`B`,`HP`,`entry_prov fn s' H`,`sites`] >>
  conj_tac >- fs[] >> conj_tac >- (irule ru_drop_phi_ghosts >> fs[]) >> fs[]
QED

Triviality ru_drop_block_pull:
  ^drop_input /\ ^lo_facts ==>
  !stk' PG' G' tn' fn' j j1 t t0 t1 fuel.
    ^pulled stk' PG' G' tn' fn' j t /\ active_inst fn' j t /\ ~decode_stop G' tn' fn' t /\
    is_terminator j.inst_opcode /\ step_inst fuel C' j t = OK t0 /\
    ~t0.vs_halted /\ enters_block fn' t0 t1 /\ active_inst fn' j1 t1 ==>
    ^pulled stk' PG' (entry_prov fn' t0 G') (entry_taint_vars fn' t0 tn') fn' j1 t1
Proof
  strip_tac >>
  `o1_ctx_shape_at ShapeO2 Ck /\ EVERY (\f. wf_ssa f) Ck.ctx_functions` by metis_tac[ru_drop_statics] >>
  rpt gen_tac >> strip_tac >>
  qhdtm_assum `pullback_at` (strip_assume_tac o REWRITE_RULE [pullback_at_def]) >>
  rename1 `ru_drop_inv vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' j t` >>
  `MEM j.inst_opcode [JMP; JNZ; DJMP]` by metis_tac[o1LowerDloadRunnerBoundaryTheory.ld_terminator_ok_branch] >>
  drule_all ru_drop_branch_pair >> strip_tac >>
  `?u. step_inst fuel Ck i s = OK u /\ u.vs_current_bb = t0.vs_current_bb /\
       u.vs_prev_bb = t0.vs_prev_bb /\ ~u.vs_halted` by
    (mp_tac (Q.INST [`C` |-> `C`,`C'` |-> `C'`,`Ck` |-> `Ck`,`vs` |-> `vs`,
       `lo` |-> `lo`,`D` |-> `D`,`rpolicy` |-> `rpolicy`,`view` |-> `view`] ru_drop_jump_steps) >>
     impl_tac >- simp[] >> disch_then (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`j`,`s`,
       `stk'`,`PG'`,`G'`,`tn'`,`fn'`,`t`,`fuel`] mp_tac) >> impl_tac >- metis_tac[] >>
     qpat_assum `step_inst fuel C' j t = OK t0` (fn th => PURE_REWRITE_TAC [th]) >>
     Cases_on `step_inst fuel Ck j s` >> gvs[]) >>
  `frame_reachable F vs Ck stk PG G tn fn i s` by
    metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted] >>
  `MEM fn Ck.ctx_functions` by metis_tac[frame_reachable_functions_member] >>
  `wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn` by fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  `unused_alloca_drop fn fn'` by (fs[drop_pair_def,drop_boundary_def] >> metis_tac[optionTheory.SOME_11]) >>
  `?bb. lookup_block u.vs_current_bb fn.fn_blocks = SOME bb` by
    (drule ru_drop_lookup_filter >> disch_then (qspec_then `u.vs_current_bb` strip_assume_tac) >>
     fs[enters_block_def] >> Cases_on `lookup_block u.vs_current_bb fn.fn_blocks` >> gvs[]) >>
  `o1ContractSue$sue_frame_defined fn s` by metis_tac[o2RunRemoveUnusedKeepTheory.ru_frame_defined] >>
  `?sp. eval_phis u bb.bb_instructions = OK sp` by
    (irule o2RunRemoveUnusedKeepTheory.ru_phi_source_success >> metis_tac[]) >>
  qabbrev_tac `s1 = sp with vs_inst_idx := phi_prefix_length bb.bb_instructions` >>
  `enters_block fn u s1` by (simp[enters_block_def,Abbr `s1`] >> metis_tac[]) >>
  `?i1. active_inst fn i1 s1` by
    (drule frameHistoryInstructionsTheory.enters_block_entry_index >> strip_tac >>
     `bb_well_formed bb'` by fs[wf_function_def,EVERY_MEM] >>
     simp[active_inst_def] >> qexists_tac `bb'` >> simp[venomExecProofsTheory.phi_prefix_length_lt_wf]) >>
  mp_tac (Q.INST [`C` |-> `C`,`C'` |-> `C'`,`Ck` |-> `Ck`,`vs` |-> `vs`,
    `lo` |-> `lo`,`D` |-> `D`,`rpolicy` |-> `rpolicy`,`view` |-> `view`] ru_drop_entry_jump) >>
  impl_tac >- simp[] >> disch_then (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`j`,`s`,
    `stk'`,`PG'`,`G'`,`tn'`,`fn'`,`t`,`u`,`s1`,`i1`,`fuel`] mp_tac) >>
  impl_tac >- gvs[is_terminator_def] >> strip_tac >>
  `t' = t0` by fs[] >>
  pop_assum SUBST_ALL_TAC >>
  `t1' = t1` by gvs[enters_block_def] >> pop_assum SUBST_ALL_TAC >>
  `frame_reachable_while F ^not_stopped vs Ck stk PG (entry_prov fn u G)
    (entry_taint_vars fn u tn) fn i1 s1` by
    (irule frame_reachable_while_block >> metis_tac[]) >>
  `frame_reachable F vs C' stk' PG' (entry_prov fn' t0 G') (entry_taint_vars fn' t0 tn') fn' j1 t1` by
    (irule frame_reachable_block >> fs[ru_drop_inv_def] >> metis_tac[]) >>
  `~^(after_copy ``fn:ir_function`` ``s1:venom_state``)` by
    (CCONTR_TAC >> gvs[] >>
     `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
     drule_all concretizePtrCoverageStaticMemTheory.enters_block_before_revert_window >> decide_tac) >>
  mp_tac (Q.INST [`C` |-> `C`,`C'` |-> `C'`,`Ck` |-> `Ck`,`vs` |-> `vs`,
    `lo` |-> `lo`,`D` |-> `D`,`rpolicy` |-> `rpolicy`,`view` |-> `view`] ru_drop_aligned_pull) >>
  impl_tac >- simp[] >> disch_then (qspecl_then [`stk`,`PG`,`entry_prov fn u G`,
    `entry_taint_vars fn u tn`,`fn`,`i1`,`s1`,`stk'`,`PG'`,`entry_prov fn' t0 G'`,
    `entry_taint_vars fn' t0 tn'`,`fn'`,`j1`,`t1`] mp_tac) >>
  impl_tac >- fs[] >> simp[]
QED

(* 2. The run's entry and block entry, both ways, and the walk over
   deleted ALLOCAs to the next retained instruction. *)
Theorem ru_drop_entry:
  ^drop_input /\ ^lo_facts ==>
  (!name fn fn' lbl i s.
     Ck.ctx_entry = SOME name /\ lookup_function name Ck.ctx_functions = SOME fn /\
     lookup_function name C'.ctx_functions = SOME fn' /\ fn_entry_label fn = SOME lbl /\
     enters_block fn (^block_start) s /\ active_inst fn i s ==>
     ?t. enters_block fn' (^block_start) t /\
         drop_aligned vs Ck C' lo D [] [] FEMPTY entry_taint fn i s
           [] [] FEMPTY entry_taint fn' t) /\
  ^entry_case /\
  (!stk PG G tn fn i s stk' PG' G' tn' fn' t s' s1 i1 fuel.
     ^guarded_source /\
     ru_drop_inv vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' i t /\
     is_terminator i.inst_opcode /\ step_inst fuel Ck i s = OK s' /\ ~s'.vs_halted /\
     enters_block fn s' s1 /\ active_inst fn i1 s1 ==>
     ?t' t1. step_inst fuel C' i t = OK t' /\ ~t'.vs_halted /\ enters_block fn' t' t1 /\
       drop_aligned vs Ck C' lo D
         stk PG (entry_prov fn s' G) (entry_taint_vars fn s' tn) fn i1 s1
         stk' PG' (entry_prov fn' t' G') (entry_taint_vars fn' t' tn') fn' t1) /\
  ^block_case /\
  (!stk PG G tn fn i s stk' PG' G' tn' fn' j t.
     frame_reachable_while F ^not_stopped vs Ck stk PG G tn fn i s /\ active_inst fn i s /\
     drop_aligned vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' t /\
     ~^source_after /\
     active_inst fn' j t /\ frame_reachable F vs C' stk' PG' G' tn' fn' j t ==>
     ^pulled stk' PG' G' tn' fn' j t)
Proof
  strip_tac >>
  conj_tac >- metis_tac[ru_drop_entry_init] >>
  conj_tac >- metis_tac[ru_drop_entry_pull] >>
  conj_tac >- metis_tac[ru_drop_entry_jump] >>
  conj_tac >- metis_tac[ru_drop_block_pull] >>
  metis_tac[ru_drop_aligned_pull]
QED

(* 3n. From the core back to the boundary: control, frame and saved frames
   of a step that allocates nothing. *)
Theorem ru_drop_boundary_next:
  ^drop_input /\ ^lo_facts ==>
  !stk PG G tn fn i s fn' t n a U B HP H sites ts fuel s' t'.
    ^core_premises /\ ~is_terminator i.inst_opcode /\ i.inst_opcode <> ALLOCA /\
    step_inst fuel Ck i s = OK s' /\ step_inst fuel C' i t = OK t' /\
    ^(beta_conv (mk_comb (beta_conv (mk_comb (core_kept, ``s':venom_state``)),
                          ``t':venom_state``))) ==>
    ?next. active_inst fn next (s' with vs_inst_idx := SUC s.vs_inst_idx) /\
      drop_boundary vs Ck C' lo D stk PG (step_prov PG G i s') (step_taint i s s' tn)
        fn next (s' with vs_inst_idx := SUC s.vs_inst_idx)
        (t' with vs_inst_idx := SUC t.vs_inst_idx)
        n a U B HP (occurrence_step a HP H i s') sites ts
Proof
  cheat
QED

(* 3. Both sides end the same way, and a step that goes on keeps the
   boundary, with at most this instruction's site added.  From 3k to 3n. *)
Theorem ru_drop_core_step:
  ^drop_input /\ ^lo_facts ==>
  !stk PG G tn fn i s fn' t n a U B HP H sites ts fuel.
    ^guarded_source /\ ~^source_after /\ ~in_revert_forward fn s /\
    i.inst_opcode <> INVOKE /\
    lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\ active_inst fn' i t /\
    drop_boundary vs Ck C' lo D stk PG G tn fn i s t n a U B HP H sites ts ==>
    case (step_inst fuel Ck i s, step_inst fuel C' i t) of
      (OK s', OK t') =>
        (~is_terminator i.inst_opcode ==>
         ?next sites'.
           active_inst fn next (s' with vs_inst_idx := SUC s.vs_inst_idx) /\
           sites SUBMAP sites' /\ FDOM sites' SUBSET (a,i.inst_id) INSERT FDOM sites /\
           drop_boundary vs Ck C' lo D stk PG (step_prov PG G i s') (step_taint i s s' tn)
             fn next (s' with vs_inst_idx := SUC s.vs_inst_idx)
             (t' with vs_inst_idx := SUC t.vs_inst_idx) n a U
             (occurrence_sites_step a B i s') HP (occurrence_step a HP H i s') sites' ts)
    | (Halt s', Halt t') => dead_result_rel D (Halt s') (Halt t')
    | (Abort ab s', Abort ab' t') =>
        ab' = ab /\ (ab = Revert_abort ==> t'.vs_returndata = s'.vs_returndata)
    | (IntRet r s', IntRet r' t') => T
    | (Error e, Error e') => T
    | _ => F
Proof
  cheat
QED

(* 4. The provenance, taint and saved frames of such a step. *)
Theorem ru_drop_ghost_step:
  ^drop_input /\ ^lo_facts ==>
  !stk PG G tn fn i s stk' PG' G' tn' fn' t n a U B HP H sites fuel s' t' next sites'.
    ^guarded_source /\ ~^source_after /\ ~in_revert_forward fn s /\
    i.inst_opcode <> INVOKE /\
    ~is_terminator i.inst_opcode /\
    lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\ active_inst fn' i t /\
    drop_boundary vs Ck C' lo D stk PG G tn fn i s t n a U B HP H sites
      (MAP (\f. f.cf_state) stk') /\
    drop_ghosts lo (dyn_floor Ck vs) sites fn' HP H PG G tn PG' G' tn' /\
    drop_saved_frames C' lo (dyn_floor Ck vs) sites U stk stk' /\
    step_inst fuel Ck i s = OK s' /\ step_inst fuel C' i t = OK t' /\
    sites SUBMAP sites' /\ FDOM sites' SUBSET (a,i.inst_id) INSERT FDOM sites /\
    drop_boundary vs Ck C' lo D stk PG (step_prov PG G i s') (step_taint i s s' tn)
      fn next (s' with vs_inst_idx := SUC s.vs_inst_idx)
      (t' with vs_inst_idx := SUC t.vs_inst_idx) n a U
      (occurrence_sites_step a B i s') HP (occurrence_step a HP H i s') sites'
      (MAP (\f. f.cf_state) stk') ==>
    drop_ghosts lo (dyn_floor Ck vs) sites' fn' HP (occurrence_step a HP H i s')
      PG (step_prov PG G i s') (step_taint i s s' tn)
      PG' (step_prov PG' G' i t') (step_taint i t t' tn') /\
    drop_saved_frames C' lo (dyn_floor Ck vs) sites' U stk stk'
Proof
  cheat
QED

(* 5. Call and return, both ways. *)
Theorem ru_drop_call_return:
  ^drop_input /\ ^lo_facts ==>
  (!stk PG G tn fn i s stk' PG' G' tn' fn' t nm ops callee args cs s1 i1.
     ^guarded_source /\
     ru_drop_inv vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' i t /\
     i.inst_opcode = INVOKE /\ decode_invoke i = SOME (nm,ops) /\
     lookup_function nm Ck.ctx_functions = SOME callee /\
     eval_operands ops s = SOME args /\ setup_callee callee args s = SOME cs /\
     enters_block callee cs s1 /\ active_inst callee i1 s1 ==>
     ?callee' args' ct t1.
       lookup_function nm C'.ctx_functions = SOME callee' /\
       eval_operands ops t = SOME args' /\ setup_callee callee' args' t = SOME ct /\
       enters_block callee' ct t1 /\
       drop_aligned vs Ck C' lo D
         (<| cf_fn := fn; cf_inst := i; cf_state := s;
             cf_params := PG; cf_prov := G; cf_tvar := tn.t_var |> :: stk)
         (MAP (op_prov G) ops) FEMPTY (callee_entry_taint F G tn callee i) callee i1 s1
         (<| cf_fn := fn'; cf_inst := i; cf_state := t;
             cf_params := PG'; cf_prov := G'; cf_tvar := tn'.t_var |> :: stk')
         (MAP (op_prov G') ops) FEMPTY (callee_entry_taint F G' tn' callee' i) callee' t1) /\
  ^call_case /\
  (!f stk PG G tn fn i s f' stk' PG' G' tn' fn' t ret s_end s1 i1 fuel.
     frame_reachable_while F ^not_stopped vs Ck (f::stk) PG G tn fn i s /\
     ~decode_stop G tn fn s /\
     ru_drop_inv vs Ck C' lo D (f::stk) PG G tn fn i s (f'::stk') PG' G' tn' fn' i t /\
     step_inst fuel Ck i s = IntRet ret s_end /\
     bind_outputs f.cf_inst.inst_outputs ret.iret_values
       (adopt_return_fmp ret (merge_callee_state f.cf_state s_end)) = SOME s1 /\
     active_inst f.cf_fn i1 (s1 with vs_inst_idx := SUC f.cf_state.vs_inst_idx) ==>
     ?ret' t_end t1.
       step_inst fuel C' i t = IntRet ret' t_end /\
       bind_outputs f'.cf_inst.inst_outputs ret'.iret_values
         (adopt_return_fmp ret' (merge_callee_state f'.cf_state t_end)) = SOME t1 /\
       drop_aligned vs Ck C' lo D
         stk f.cf_params (DRESTRICT f.cf_prov (COMPL (set f.cf_inst.inst_outputs)))
         (tn with t_var := DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs)))
         f.cf_fn i1 (s1 with vs_inst_idx := SUC f.cf_state.vs_inst_idx)
         stk' f'.cf_params (DRESTRICT f'.cf_prov (COMPL (set f'.cf_inst.inst_outputs)))
         (tn' with t_var := DRESTRICT f'.cf_tvar (COMPL (set f'.cf_inst.inst_outputs)))
         f'.cf_fn (t1 with vs_inst_idx := SUC f'.cf_state.vs_inst_idx)) /\
  ^return_case
Proof
  cheat
QED

(* 6. A window's position facts.  One step further is in a window only if
   this position is, or is a copy. *)
Theorem ru_drop_window_position:
  (?b e. revert_forward_pair bb b e /\ b < SUC k /\ SUC k <= e) ==>
  (?b e. revert_forward_pair bb b e /\ b < k /\ k <= e) \/
  ?e. revert_forward_pair bb k e
Proof
  cheat
QED

(* 7. No position after a copy holds an ALLOCA, so none is skipped there. *)
Theorem ru_drop_window_no_alloca:
  revert_forward_pair bb b e /\ b < k /\ k <= e ==>
  ?i. get_instruction bb k = SOME i /\ (i.inst_opcode = ASSIGN \/ i.inst_opcode = REVERT)
Proof
  cheat
QED

(* 8. Dropping unused ALLOCAs keeps every window, with the same copy. *)
Theorem ru_drop_window_filter:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ unused_alloca_drop fn fn' /\
  MEM bb fn.fn_blocks /\ revert_forward_pair bb b e ==>
  revert_forward_pair
    (bb with bb_instructions := FILTER (\i. MEM i (fn_insts fn')) bb.bb_instructions)
    (LENGTH (FILTER (\i. MEM i (fn_insts fn')) (TAKE b bb.bb_instructions)))
    (LENGTH (FILTER (\i. MEM i (fn_insts fn')) (TAKE e bb.bb_instructions))) /\
  EL (LENGTH (FILTER (\i. MEM i (fn_insts fn')) (TAKE b bb.bb_instructions)))
    (FILTER (\i. MEM i (fn_insts fn')) bb.bb_instructions) = EL b bb.bb_instructions
Proof
  cheat
QED

(* 8a. One window around a position.  ru_drop_window_filter and this give 8b.
   Export owed: inl_revert_forward_unique_start, [local] in
   functionInlinerSiteAccessWindow, is the case of equal ends. *)
Theorem ru_drop_window_unique:
  revert_forward_pair bb b e /\ b < k /\ k <= e /\
  revert_forward_pair bb b' e' /\ b' < k /\ k <= e' ==>
  b' = b /\ e' = e
Proof
  cheat
QED

Triviality ru_drop_keeps_nonalloca:
  unused_alloca_drop fn fn' /\ MEM bb fn.fn_blocks /\
  MEM i bb.bb_instructions /\ i.inst_opcode <> ALLOCA ==>
  MEM i (fn_insts fn')
Proof
  simp[unused_alloca_drop_def] >> strip_tac >>
  simp[fn_insts_def,fn_insts_blocks_MEM,MEM_MAP,MEM_FILTER,PULL_EXISTS] >>
  qexists_tac `bb` >> simp[] >> metis_tac[]
QED

Triviality ru_drop_filter_prefix_mono:
  !xs (keep:instruction -> bool) m n.
    m <= n ==> LENGTH (FILTER keep (TAKE m xs)) <= LENGTH (FILTER keep (TAKE n xs))
Proof
  Induct >> simp[] >> rpt gen_tac >>
  Cases_on `m` >> Cases_on `n` >> Cases_on `keep h` >> simp[]
QED

(* 8b. The source window of ru_drop_inv's second arm and the target window
   of drop_revert_tail open with the same copy. *)
Theorem ru_drop_window_tie:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ unused_alloca_drop fn fn' /\
  drop_control fn fn' s t /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  revert_forward_pair bb b e /\ b < s.vs_inst_idx /\ s.vs_inst_idx <= e /\
  lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
  revert_forward_pair bb' b' e' /\ b' < t.vs_inst_idx /\ t.vs_inst_idx <= e' ==>
  b' = LENGTH (FILTER (\i. MEM i (fn_insts fn')) (TAKE b bb.bb_instructions)) /\
  e' = LENGTH (FILTER (\i. MEM i (fn_insts fn')) (TAKE e bb.bb_instructions)) /\
  EL b' bb'.bb_instructions = EL b bb.bb_instructions
Proof
  strip_tac >>
  `MEM bb fn.fn_blocks` by metis_tac[venomExecPropsTheory.lookup_block_MEM] >>
  qpat_assum `drop_control fn fn' s t` (strip_assume_tac o PURE_REWRITE_RULE [drop_control_def]) >>
  rename1 `t.vs_inst_idx = LENGTH (FILTER _ (TAKE s.vs_inst_idx ctrl_bb.bb_instructions))` >>
  `ctrl_bb = bb` by metis_tac[optionTheory.SOME_11] >>
  pop_assum SUBST_ALL_TAC >>
  `bb' = bb with bb_instructions := FILTER (\i. MEM i (fn_insts fn')) bb.bb_instructions` by
    metis_tac[optionTheory.SOME_11] >>
  qabbrev_tac `keep = \i. MEM i (fn_insts fn')` >>
  qabbrev_tac `b1 = LENGTH (FILTER keep (TAKE b bb.bb_instructions))` >>
  qabbrev_tac `e1 = LENGTH (FILTER keep (TAKE e bb.bb_instructions))` >>
  `revert_forward_pair bb' b1 e1` by
    (mp_tac ru_drop_window_filter >> simp[Abbr `keep`,Abbr `b1`,Abbr `e1`]) >>
  `b < LENGTH bb.bb_instructions /\ (EL b bb.bb_instructions).inst_opcode = RETURNDATACOPY` by
    (qpat_assum `revert_forward_pair bb b e`
      (strip_assume_tac o PURE_REWRITE_RULE [revert_forward_pair_def]) >>
     fs[get_instruction_def,AllCaseEqs()]) >>
  `keep (EL b bb.bb_instructions)` by
    (simp[Abbr `keep`] >> irule ru_drop_keeps_nonalloca >>
     `(EL b bb.bb_instructions).inst_opcode <> ALLOCA` by simp[] >>
     metis_tac[EL_MEM]) >>
  `SUC b1 = LENGTH (FILTER keep (TAKE (SUC b) bb.bb_instructions))` by
    (mp_tac (Q.ISPECL [`bb.bb_instructions`,`keep:instruction -> bool`,`b:num`] filter_take_keep) >>
     simp[Abbr `b1`]) >>
  `b1 < t.vs_inst_idx /\ t.vs_inst_idx <= e1` by
    (`SUC b <= s.vs_inst_idx` by decide_tac >>
     `SUC b1 <= t.vs_inst_idx /\ t.vs_inst_idx <= e1` suffices_by decide_tac >>
     conj_tac
     >- (qpat_assum `SUC b1 = _` (fn th => PURE_REWRITE_TAC [th]) >>
         simp[Abbr `keep`,ru_drop_filter_prefix_mono])
     >> simp[Abbr `keep`,Abbr `e1`,ru_drop_filter_prefix_mono]) >>
  `b' = b1 /\ e' = e1` by
    metis_tac[Q.INST [`bb` |-> `bb'`,`k` |-> `t.vs_inst_idx`,
                      `b` |-> `b1`,`e` |-> `e1`] ru_drop_window_unique] >>
  mp_tac (Q.ISPECL [`bb.bb_instructions`,`keep:instruction -> bool`,`b:num`] filter_take_el) >>
  simp[Abbr `keep`,Abbr `b1`,Abbr `e1`]
QED

(* 9. No case but the copy's step enters a window: an ordinary step, a
   block entry, the caller's next instruction after a return. *)
Theorem ru_drop_pair_stays:
  (!fuel ctx fn i s s'.
     step_inst fuel ctx i s = OK s' /\ ~is_terminator i.inst_opcode /\
     ~^source_after /\ ~in_revert_forward fn s ==>
     ~^(after_copy ``fn:ir_function`` ``s' with vs_inst_idx := SUC s.vs_inst_idx``)) /\
  (!fn s s1. enters_block fn s s1 ==> ~^(after_copy ``fn:ir_function`` ``s1:venom_state``)) /\
  (!fn i s u.
     wf_function fn /\ active_inst fn i s /\ i.inst_opcode = INVOKE /\
     u.vs_current_bb = s.vs_current_bb ==>
     ~^(after_copy ``fn:ir_function`` ``u with vs_inst_idx := SUC s.vs_inst_idx``))
Proof
  rpt conj_tac
  >- (rpt gen_tac >> strip_tac >>
      `s'.vs_current_bb = s.vs_current_bb` by metis_tac[step_preserves_control_flow] >>
      CCONTR_TAC >> fs[] >>
      `(?b e. revert_forward_pair bb b e /\ b < s.vs_inst_idx /\ s.vs_inst_idx <= e) \/
       (?e. revert_forward_pair bb s.vs_inst_idx e)` by metis_tac[ru_drop_window_position] >>
      fs[in_revert_forward_def,revert_forward_at_def] >> metis_tac[])
  >- (rpt gen_tac >> strip_tac >>
      qpat_assum `enters_block fn s s1` (strip_assume_tac o PURE_REWRITE_RULE [enters_block_def]) >>
      `s_phi.vs_current_bb = s.vs_current_bb` by
        metis_tac[venomExecProofsTheory.eval_phis_preserves_current_bb] >>
      CCONTR_TAC >> gvs[] >>
      `(EL b bb.bb_instructions).inst_opcode = PHI` by simp[venomExecProofsTheory.phi_prefix_length_el_phi] >>
      fs[revert_forward_pair_def,get_instruction_def,AllCaseEqs()]) >>
  rpt gen_tac >> strip_tac >> CCONTR_TAC >> fs[] >>
  `get_instruction bb s.vs_inst_idx = SOME i` by metis_tac[wf_active_lookup,optionTheory.SOME_11] >>
  `b <= s.vs_inst_idx /\ s.vs_inst_idx <= e` by decide_tac >>
  mp_tac (Q.SPECL [`bb`,`b:num`,`e:num`,`s.vs_inst_idx`,`i:instruction`]
    revert_forward_pair_interval_opcode) >> simp[]
QED

Triviality ru_drop_copy_operand:
  i.inst_opcode = RETURNDATACOPY /\ i.inst_operands = [p; q; r] /\
  active_inst fn i s /\ opaque_use_ok fn' /\ active_inst fn' i t /\
  o2_ptr_ok P fn /\ FDOM G SUBSET fn_pv P fn /\ taint_ok fn tn i s /\
  occurrence_env_ok fl B owners H G /\ ld_env_agree sites fn' H tn s t /\
  s.vs_labels = t.vs_labels /\ (op = q \/ op = r) ==>
  eval_operand op s = eval_operand op t
Proof
  strip_tac >>
  `MEM i (fn_insts fn)` by metis_tac[contextActiveInstPropsTheory.active_inst_mem_fn_insts] >>
  `op_prov G op = NONE` by
    (Cases_on `op` >> simp[op_prov_def] >> rename1 `FLOOKUP G v` >>
     Cases_on `FLOOKUP G v` >> simp[] >>
     `v IN fn_pv P fn` by fs[SUBSET_DEF,FLOOKUP_DEF] >>
     `ptr_use_o2_ok P (fn_pv P fn) i` by
       (qpat_assum `o2_ptr_ok P fn`
          (mp_tac o Q.SPEC `i` o cj 2 o PURE_REWRITE_RULE [o2_ptr_ok_def]) >> simp[]) >>
     pop_assum mp_tac >>
     simp[ptr_use_o2_ok_def,ptr_addr_only_def,is_pointer_preserving_op_def,
       mem_read_ops_def,mem_write_ops_def] >>
     qexists_tac `v` >> Cases_on `Var v = p` >> Cases_on `Var v = q` >>
     Cases_on `Var v = r` >> fs[] >> rw[]) >>
  `op_prov H op = NONE` by
    (drule occurrence_op_erasure >> disch_then (qspec_then `op` mp_tac) >>
     Cases_on `op_prov H op` >> simp[occurrence_param_ok_def]) >>
  irule ld_env_operand_clean >>
  `MEM op i.inst_operands /\ (!v. ~retpc_use_ok i v)` by fs[retpc_use_ok_def] >>
  `op_taint tn op = {}` by
    (CCONTR_TAC >> qpat_assum `taint_ok fn tn i s`
      (mp_tac o Q.SPEC `op` o CONJUNCT1 o REWRITE_RULE [taint_ok_def]) >> simp[]) >>
  simp[] >> qexistsl_tac [`H`,`fn'`,`sites`,`tn`] >> simp[] >>
  metis_tac[ld_active_operand_ir_var,ld_active_operand_non_retpc]
QED

(* 10. The step of a copy that opens a window: pair arm to tail arm. *)
Theorem ru_drop_copy_step:
  ^drop_input /\ ^lo_facts ==>
  !stk PG G tn fn i s stk' PG' G' tn' fn' t fuel.
    ^guarded_source /\ in_revert_forward fn s /\ ~^source_after /\
    ru_drop_inv vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' i t ==>
    case (step_inst fuel Ck i s, step_inst fuel C' i t) of
      (OK s', OK t') =>
        (!next. active_inst fn' next (t' with vs_inst_idx := SUC t.vs_inst_idx) ==>
           active_inst fn next (s' with vs_inst_idx := SUC s.vs_inst_idx) /\
           ru_drop_inv vs Ck C' lo D
             stk PG (step_prov PG G i s') (step_taint i s s' tn) fn next
             (s' with vs_inst_idx := SUC s.vs_inst_idx)
             stk' PG' (step_prov PG' G' i t') (step_taint i t t' tn') fn' next
             (t' with vs_inst_idx := SUC t.vs_inst_idx))
    | (Abort ab s', Abort ab' t') => ab' = ab /\ ab <> Revert_abort
    | (Error e, Error e') => T
    | _ => F
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  `drop_pair vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' i t /\
   frame_reachable F vs C' stk' PG' G' tn' fn' i t` by (fs[ru_drop_inv_def] >> metis_tac[]) >>
  `frame_reachable F vs Ck stk PG G tn fn i s /\ active_inst fn i s` by
    metis_tac[frame_reachable_while_unrestricted,o1ContractSimplifyCfgSrcFrameTheory.scfg_frame_reachable_active] >>
  `MEM fn Ck.ctx_functions /\ MEM fn' C'.ctx_functions` by metis_tac[frame_reachable_functions_member] >>
  `wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ opaque_use_ok fn' /\ wf_function fn'` by
    (drule_all ru_drop_statics >> strip_tac >>
     fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,o2UnitShapeDefsTheory.fn_shape_ok_at_def,EVERY_MEM]) >>
  qpat_assum `drop_pair vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' i t`
    (strip_assume_tac o REWRITE_RULE [drop_pair_def,drop_boundary_def]) >>
  `target = fn'` by metis_tac[optionTheory.SOME_11] >>
  pop_assum SUBST_ALL_TAC >> fs[drop_frame_def,drop_control_def] >>
  `?j. revert_forward_pair bb s.vs_inst_idx j` by
    (qpat_assum `in_revert_forward fn s`
      (strip_assume_tac o PURE_REWRITE_RULE [in_revert_forward_def,revert_forward_at_def]) >>
     metis_tac[revert_forward_pair_def,optionTheory.SOME_11,DECIDE ``a <= a``]) >>
  rename1 `revert_forward_pair bb s.vs_inst_idx j` >>
  `i = EL s.vs_inst_idx bb.bb_instructions` by
    (mp_tac (Q.INST [`inst` |-> `i`] wf_active_lookup) >>
     simp[] >> strip_tac >> fs[get_instruction_def] >> metis_tac[optionTheory.SOME_11]) >>
  `i.inst_opcode = RETURNDATACOPY /\ ?p q r. i.inst_operands = [p;q;r]` by
    (qpat_assum `revert_forward_pair bb s.vs_inst_idx j`
       (strip_assume_tac o PURE_REWRITE_RULE [revert_forward_pair_def]) >>
     fs[get_instruction_def,AllCaseEqs()] >> metis_tac[]) >>
  `MEM i (fn_insts fn') /\ MEM bb fn.fn_blocks` by
    metis_tac[contextActiveInstPropsTheory.active_inst_mem_fn_insts,venomExecPropsTheory.lookup_block_MEM] >>
  `i.inst_outputs = []` by
    (`inst_wf i` by metis_tac[fn_inst_wf_def,fn_insts_mem_block,contextActiveInstPropsTheory.active_inst_mem_fn_insts] >>
     qpat_assum `inst_wf i` (mp_tac o PURE_REWRITE_RULE [inst_wf_def]) >> simp[]) >>
  qabbrev_tac `keep = \x. MEM x (fn_insts fn')` >> qabbrev_tac `bt = bb with bb_instructions := FILTER keep bb.bb_instructions` >>
  `revert_forward_pair bt t.vs_inst_idx (LENGTH (FILTER keep (TAKE j bb.bb_instructions))) /\
   EL t.vs_inst_idx bt.bb_instructions = i` by
    (mp_tac (Q.INST [`b` |-> `s.vs_inst_idx`, `e` |-> `j`] ru_drop_window_filter) >>
     fs[Abbr `bt`,Abbr `keep`]) >>
  `SUC s.vs_inst_idx < LENGTH bb.bb_instructions /\ SUC s.vs_inst_idx <= j` by
    (qpat_assum `revert_forward_pair bb s.vs_inst_idx j`
       (strip_assume_tac o PURE_REWRITE_RULE [revert_forward_pair_def]) >>
     fs[get_instruction_def,AllCaseEqs()] >> decide_tac) >>
  `keep (EL (SUC s.vs_inst_idx) bb.bb_instructions)` by
    (mp_tac (Q.INST [`b` |-> `s.vs_inst_idx`, `e` |-> `j`,
       `k` |-> `SUC s.vs_inst_idx`] ru_drop_window_no_alloca) >>
     `s.vs_inst_idx < SUC s.vs_inst_idx` by decide_tac >>
     simp[get_instruction_def,AllCaseEqs(),Abbr `keep`] >> strip_tac >>
     qpat_assum `unused_alloca_drop fn fn'`
       (strip_assume_tac o PURE_REWRITE_RULE [unused_alloca_drop_def]) >>
     simp[fn_insts_def,fn_insts_blocks_MEM,MEM_MAP,MEM_FILTER,PULL_EXISTS] >>
     qexists_tac `bb` >> simp[EL_MEM] >>
     CCONTR_TAC >> qpat_assum `!b i. MEM b fn.fn_blocks /\ _ ==> _`
       (qspecl_then [`bb`,`EL (SUC s.vs_inst_idx) bb.bb_instructions`] mp_tac) >> fs[EL_MEM]) >>
  `SUC t.vs_inst_idx = LENGTH (FILTER keep (TAKE (SUC s.vs_inst_idx) bb.bb_instructions))` by
    (mp_tac (Q.ISPECL [`bb.bb_instructions`,`keep:instruction -> bool`,`s.vs_inst_idx`] filter_take_keep) >>
     qpat_assum `i = EL _ _` SUBST_ALL_TAC >> simp[Abbr `keep`]) >>
  `EL (SUC t.vs_inst_idx) bt.bb_instructions = EL (SUC s.vs_inst_idx) bb.bb_instructions` by
    (mp_tac (Q.ISPECL [`bb.bb_instructions`,`keep:instruction -> bool`,`SUC s.vs_inst_idx`] filter_take_el) >>
     simp[Abbr `bt`,Abbr `keep`]) >>
  qpat_assum `ptr_discipline_of F o2_ptr_ok lo Ck vs` (strip_assume_tac o REWRITE_RULE [ptr_discipline_of_def]) >>
  `EVERY (o2_ptr_ok pmap) Ck.ctx_functions /\ o2_ptr_ok pmap fn` by fs[EVERY_MEM] >>
  `taint_ok fn tn i s` by
    (qpat_assum `!stk PG G tn fn i s. frame_reachable_while _ _ _ _ _ _ _ _ _ _ _ ==> _`
       (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`] mp_tac) >> simp[ptr_state_ok_def]) >>
  `FDOM G SUBSET fn_pv pmap fn` by
    (drule o2_frame_reachable_prov_support >> disch_then (qspec_then `pmap` mp_tac) >> simp[]) >>
  qpat_assum `ld_joint_core _ _ _ _ _ _ _ _ _ _ s t`
    (strip_assume_tac o REWRITE_RULE [ld_joint_core_def,ld_joint_local_fields_def]) >>
  `eval_operand q s = eval_operand q t /\ eval_operand r s = eval_operand r t` by metis_tac[ru_drop_copy_operand] >>
  `IS_SOME (eval_operand p s) <=> IS_SOME (eval_operand p t)` by
    (irule ld_env_operand_defined >>
     `!v. p = Var v ==> MEM v (fn_ir_vars fn')` by metis_tac[ld_active_operand_ir_var,MEM] >>
     metis_tac[]) >>
  qpat_assum `i.inst_opcode = RETURNDATACOPY` (fn th => PURE_REWRITE_TAC [MATCH_MP dse_returndatacopy_step th]) >>
  Cases_on `eval_operand p s` >> Cases_on `eval_operand p t` >>
  Cases_on `eval_operand q t` >> Cases_on `eval_operand r t` >>
  qpat_x_assum `IS_SOME _ <=> IS_SOME _` (strip_assume_tac o SIMP_RULE (srw_ss()) [optionTheory.IS_SOME_DEF]) >> simp[] >>
  rename1 `eval_operand p s = SOME x` >> rename1 `eval_operand p t = SOME y` >>
  rename1 `eval_operand q t = SOME off` >> rename1 `eval_operand r t = SOME len` >>
  IF_CASES_TAC >> simp[] >>
  qabbrev_tac `bytes = TAKE (w2n len) (DROP (w2n off) t.vs_returndata)` >>
  qabbrev_tac `s1 = write_memory_with_expansion (w2n x) bytes s` >>
  qabbrev_tac `t1 = write_memory_with_expansion (w2n y) bytes t` >>
  `LENGTH bytes = w2n len` by (simp[Abbr `bytes`,LENGTH_TAKE_EQ] >> decide_tac) >>
  `read_memory (w2n x) (w2n len) s1 = read_memory (w2n y) (w2n len) t1` by
    (qpat_x_assum `LENGTH bytes = _` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
     simp[Abbr `s1`,Abbr `t1`,read_memory_def,TAKE_APPEND1,LENGTH_DROP,
          LENGTH_write_memory_with_expansion,arithmeticTheory.MAX_DEF,write_memory_with_expansion_read_self]) >>
  gen_tac >> disch_tac >>
  `active_inst fn next (s1 with vs_inst_idx := SUC s.vs_inst_idx)` by
    (mp_tac (Q.INST [`fn` |-> `fn'`, `inst` |-> `next`,
       `s` |-> `t1 with vs_inst_idx := SUC t.vs_inst_idx`] wf_active_lookup) >>
     impl_tac >- (qpat_assum `SUC t.vs_inst_idx = _` (fn th => gvs[Abbr `t1`,GSYM th])) >> strip_tac >>
     fs[get_instruction_def,active_inst_def,Abbr `s1`,Abbr `t1`,AllCaseEqs(),
       write_memory_with_expansion_def,write_memory_def,expand_memory_def] >>
     qexists_tac `bb` >> fs[] >> metis_tac[venomExecPropsTheory.lookup_block_label,optionTheory.SOME_11]) >>
  `step_inst fuel Ck i s = OK s1 /\ step_inst fuel C' i t = OK t1` by
    (qpat_assum `i.inst_opcode = RETURNDATACOPY` (fn th => simp[MATCH_MP dse_returndatacopy_step th,Abbr `s1`,Abbr `t1`,Abbr `bytes`])) >>
  asm_rewrite_tac[ru_drop_inv_def] >> conj_tac
  >- (disj2_tac >> conj_tac >- metis_tac[drop_copy_tail] >>
      qexistsl_tac [`bb`,`s.vs_inst_idx`,`j`,`p`,`q`,`r`,`x`,`y`,`len`] >>
      qpat_assum `i = EL _ _` SUBST_ALL_TAC >>
      fs[Abbr `s1`,Abbr `t1`,eval_op_inst_idx,DECIDE ``n < SUC n``,read_memory_def,
         write_memory_with_expansion_def,write_memory_def,expand_memory_def] >>
      metis_tac[read_memory_def]) >>
  mp_tac (Q.SPECL [`F`,`vs`,`C'`,`stk'`,`PG'`,`G'`,`tn'`,`fn'`,`i`,`next`,`t`,`t1`,`fuel`]
    (cj 2 frame_reachable_rules)) >>
  qpat_x_assum `SUC t.vs_inst_idx = _` kall_tac >> simp[is_terminator_def]
QED

(* 11a. An ASSIGN inside a window keeps the pair; ru_drop_core_step excludes
   windows.  Item 11 takes it at the target with the copied range put back
   and returns by drop_assign_frame; drop_copy_input_not_written gives the
   copy's operands the same values after it.  Models: ld_joint_assign_step,
   ld_joint_assign_next. *)
Theorem ru_drop_window_assign:
  ^drop_input /\ ^lo_facts ==>
  !stk PG G tn fn i s stk' PG' G' tn' fn' t fuel.
    ^guarded_source /\ ^source_after /\ i.inst_opcode = ASSIGN /\
    drop_pair vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' i t ==>
    case (step_inst fuel Ck i s, step_inst fuel C' i t) of
      (OK s', OK t') =>
        (!next. active_inst fn' next (t' with vs_inst_idx := SUC t.vs_inst_idx) ==>
           active_inst fn next (s' with vs_inst_idx := SUC s.vs_inst_idx) /\
           drop_pair vs Ck C' lo D
             stk PG (step_prov PG G i s') (step_taint i s s' tn) fn next
             (s' with vs_inst_idx := SUC s.vs_inst_idx)
             stk' PG' (step_prov PG' G' i t') (step_taint i t t' tn') fn' next
             (t' with vs_inst_idx := SUC t.vs_inst_idx))
    | (Error e, Error e') => T
    | _ => F
Proof
  cheat
QED

(* 11. The step of an ASSIGN inside a window: tail arm to tail arm. *)
Theorem ru_drop_assign_step:
  ^drop_input /\ ^lo_facts ==>
  !stk PG G tn fn i s stk' PG' G' tn' fn' t fuel.
    ^guarded_source /\ ^source_after /\ i.inst_opcode <> REVERT /\
    ru_drop_inv vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' i t ==>
    case (step_inst fuel Ck i s, step_inst fuel C' i t) of
      (OK s', OK t') =>
        (!next. active_inst fn' next (t' with vs_inst_idx := SUC t.vs_inst_idx) ==>
           active_inst fn next (s' with vs_inst_idx := SUC s.vs_inst_idx) /\
           ru_drop_inv vs Ck C' lo D
             stk PG (step_prov PG G i s') (step_taint i s s' tn) fn next
             (s' with vs_inst_idx := SUC s.vs_inst_idx)
             stk' PG' (step_prov PG' G' i t') (step_taint i t t' tn') fn' next
             (t' with vs_inst_idx := SUC t.vs_inst_idx))
    | (Error e, Error e') => T
    | _ => F
Proof
  cheat
QED

(* 12. The final use at the window's REVERT, from the tail arm's equal
   bytes. *)
Theorem o2_drop_revert_forward_returndata:
  ^drop_input ==> ^drop_revert_clause
Proof
  cheat
QED

(* Held, admitted. *)
Theorem o2_drop_stop_transfer:
  ^drop_input ==> ^drop_stop_clause
Proof
  cheat
QED

(* 13. Pointer safety of the pair, and the driver's pointer run. *)
Theorem ru_drop_ptr_run:
  ^drop_input /\ ^lo_facts /\ ^drop_stop_clause ==>
  boundary_union_ok F lo vs Ck (ru_drop_inv vs Ck C' lo D) /\
  (pulls_back_plain F vs vs Ck C' (ru_drop_inv vs Ck C' lo D) ==> ptr_run_ok F lo C' vs)
Proof
  cheat
QED

(* 14. The output's taint bound and memory rows. *)
Theorem ru_drop_taint_mem:
  ^drop_input /\ ^lo_facts /\ ^drop_stop_clause /\
  boundary_union_ok F lo vs Ck (ru_drop_inv vs Ck C' lo D) /\
  pulls_back_plain F vs vs Ck C' (ru_drop_inv vs Ck C' lo D) ==>
  taint_within F D C' vs /\ mem_inv raw_mem_ok C' vs /\
  mem_inv dload_offset_ok C' vs /\ mem_inv dload_headroom_ok C' vs
Proof
  cheat
QED

val run_conclusion = ``
  ctx_sim_fuel I D Ck C' vs vs /\
  (!fuel u. run_context fuel Ck vs = Abort Revert_abort u ==>
     ?u'. run_context fuel C' vs = Abort Revert_abort u' /\
          u'.vs_returndata = u.vs_returndata) /\
  (!name fn fn' lbl lbl' fuel.
     Ck.ctx_entry = SOME name /\ lookup_function name Ck.ctx_functions = SOME fn /\
     fn_entry_label fn = SOME lbl /\
     lookup_function name C'.ctx_functions = SOME fn' /\ fn_entry_label fn' = SOME lbl' ==>
     ?fuel' extra.
       gas_events_blocks fuel' C' fn'
         (vs with <| vs_prev_bb := NONE; vs_current_bb := lbl'; vs_inst_idx := 0 |>) =
       gas_events_blocks fuel Ck fn
         (vs with <| vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0 |>) ++
       extra)``;

(* 15a. The induction for the runner's gas events alone, at equal fuel: one
   block, then a run of blocks.  A normal exit hands back its last pair, so
   the caller continues by ru_drop_entry or ru_drop_call_return.  Halts and
   reverts are not in it: the simulation and the revert payload have no
   induction statement yet.  Models: ru_keep_sim_mutual, the LowerDload
   runner. *)
fun last_pair fuel source target = ``
  frame_reachable_while F ^not_stopped vs Ck stk PG G1 tn1 fn i1 s1 /\
  ~decode_stop G1 tn1 fn s1 /\
  ru_drop_inv vs Ck C' lo D stk PG G1 tn1 fn i1 s1 stk' PG' G1' tn1' fn' i1 t1 /\
  step_inst ^fuel Ck i1 s1 = ^source /\ step_inst ^fuel C' i1 t1 = ^target``;

val aligned_start = ``
  active_inst fn i s /\ ~^source_after /\
  drop_aligned vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' t /\
  active_inst fn' j t /\ frame_reachable F vs C' stk' PG' G' tn' fn' j t``;

Theorem ru_drop_events_mutual:
  ^drop_input /\ ^lo_facts /\ ^drop_stop_clause ==>
  (!fuel stk PG G tn fn i s stk' PG' G' tn' fn' j t bb bb'.
     frame_reachable_while F ^not_stopped vs Ck stk PG G tn fn i s /\
     (ru_drop_inv vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' j t \/
      ^aligned_start) /\
     lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
     lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' ==>
     isPREFIX (gas_events_block fuel Ck fn.fn_name bb s)
       (gas_events_block fuel C' fn'.fn_name bb' t) /\
     (!s'. exec_block fuel Ck bb s = OK s' ==>
        ?t' G1 tn1 i1 s1 G1' tn1' t1.
          exec_block fuel C' bb' t = OK t' /\
          gas_events_block fuel C' fn'.fn_name bb' t =
            gas_events_block fuel Ck fn.fn_name bb s /\
          is_terminator i1.inst_opcode /\
          ^(last_pair ``fuel:num`` ``OK s' : exec_result`` ``OK t' : exec_result``)) /\
     (!ret s_end. exec_block fuel Ck bb s = IntRet ret s_end ==>
        ?ret' t_end G1 tn1 i1 s1 G1' tn1' t1.
          exec_block fuel C' bb' t = IntRet ret' t_end /\
          gas_events_block fuel C' fn'.fn_name bb' t =
            gas_events_block fuel Ck fn.fn_name bb s /\
          ^(last_pair ``fuel:num`` ``IntRet ret s_end : exec_result``
              ``IntRet ret' t_end : exec_result``))) /\
  (!fuel stk PG G tn fn i s stk' PG' G' tn' fn' j t s0 t0.
     frame_reachable_while F ^not_stopped vs Ck stk PG G tn fn i s /\
     ^aligned_start /\ enters_block fn s0 s /\ enters_block fn' t0 t ==>
     isPREFIX (gas_events_blocks fuel Ck fn s0) (gas_events_blocks fuel C' fn' t0) /\
     (!ret s_end. run_blocks fuel Ck fn s0 = IntRet ret s_end ==>
        ?ret' t_end fuel1 G1 tn1 i1 s1 G1' tn1' t1.
          run_blocks fuel C' fn' t0 = IntRet ret' t_end /\
          gas_events_blocks fuel C' fn' t0 = gas_events_blocks fuel Ck fn s0 /\
          ^(last_pair ``fuel1:num`` ``IntRet ret s_end : exec_result``
              ``IntRet ret' t_end : exec_result``)))
Proof
  cheat
QED

(* 15. The big-step run: simulation, revert payload and gas events. *)
Theorem ru_drop_runner:
  ^drop_input /\ ^lo_facts /\ ^drop_stop_clause /\ ^drop_revert_clause ==>
  ^run_conclusion
Proof
  cheat
QED

(* The stage.  It cites the two admitted held statements,
   o2_drop_stop_transfer and o2_drop_revert_forward_returndata; both count
   among its admissions. *)
val source_next = SRULE [mode_step_taint_false] (Q.SPEC `F` frame_reachable_while_next);
val target_next = SRULE [mode_step_taint_false] (Q.SPEC `F` frame_reachable_next);

val func_after = after_copy ``func:ir_function`` ``s:venom_state``;
val step_cases_tac =
  Cases_on `step_inst fuel Ck j s` >>
  qpat_assum `step_inst fuel C' j t = _` (fn th => simp_tac (srw_ss()) [th]);
val window_next_tac =
  step_cases_tac >>
  disch_then drule >> strip_tac >>
  rewrite_tac[pullback_at_def] >> goal_assum (first_assum o mp_then Any mp_tac) >>
  irule source_next >> BETA_TAC >> metis_tac[];

Theorem ru_drop_next[local]:
  ^drop_input /\ ^lo_facts /\ ^drop_stop_clause ==> ^next_case
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  rename1 `step_inst fuel C' j t = OK t'` >>
  rename1 `active_inst target next (t' with vs_inst_idx := _)` >>
  rewrite_tac[mode_step_taint_false] >>
  qpat_x_assum `pullback_at _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  rewrite_tac[Once pullback_at_def] >>
  disch_then (qx_choosel_then [`stk0`,`PG0`,`G0`,`tn0`,`func`,`i`,`s`] strip_assume_tac) >>
  imp_res_tac ru_drop_inv_drop_rel >>
  `~decode_stop G0 tn0 func s` by metis_tac[] >>
  `i = j` by fs[drop_rel_def, drop_pair_def, drop_revert_tail_def] >>
  pop_assum SUBST_ALL_TAC >>
  `active_inst func j s` by
    metis_tac[frame_reachable_while_unrestricted,
              o1ContractSimplifyCfgSrcFrameTheory.scfg_frame_reachable_active] >>
  Cases_on `^func_after`
  >- (
    mp_tac ru_drop_assign_step >> impl_tac >- asm_rewrite_tac[] >>
    disch_then (qspecl_then [`stk0`,`PG0`,`G0`,`tn0`,`func`,`j`,`s`,
      `stk`,`PG`,`G`,`tn`,`target`,`t`,`fuel`] mp_tac) >>
    impl_tac >- (asm_rewrite_tac[] >> strip_tac >> fs[is_terminator_def]) >>
    window_next_tac) >>
  Cases_on `in_revert_forward func s`
  >- (
    mp_tac ru_drop_copy_step >> impl_tac >- asm_rewrite_tac[] >>
    disch_then (qspecl_then [`stk0`,`PG0`,`G0`,`tn0`,`func`,`j`,`s`,
      `stk`,`PG`,`G`,`tn`,`target`,`t`,`fuel`] mp_tac) >>
    impl_tac >- asm_rewrite_tac[] >>
    window_next_tac) >>
  `drop_pair vs Ck C' lo D stk0 PG0 G0 tn0 func j s stk PG G tn target j t /\
   frame_reachable F vs C' stk PG G tn target j t` by
    (qpat_x_assum `ru_drop_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
     rewrite_tac[ru_drop_inv_def] >> metis_tac[]) >>
  qpat_x_assum `drop_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  rewrite_tac[drop_pair_def] >> strip_tac >>
  mp_tac ru_drop_core_step >> impl_tac >- asm_rewrite_tac[] >>
  disch_then (qspecl_then [`stk0`,`PG0`,`G0`,`tn0`,`func`,`j`,`s`,`target`,`t`,
    `n`,`a`,`U`,`B`,`HP`,`H`,`sites`,`MAP (\f. f.cf_state) stk`,`fuel`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  step_cases_tac >>
  rename1 `step_inst fuel Ck j s = OK s'` >>
  disch_then (fn th => first_assum (strip_assume_tac o MATCH_MP th)) >>
  rename1 `active_inst func after (s' with vs_inst_idx := _)` >>
  mp_tac ru_drop_ghost_step >> impl_tac >- asm_rewrite_tac[] >>
  disch_then (qspecl_then [`stk0`,`PG0`,`G0`,`tn0`,`func`,`j`,`s`,`stk`,`PG`,`G`,`tn`,
    `target`,`t`,`n`,`a`,`U`,`B`,`HP`,`H`,`sites`,`fuel`,`s'`,`t'`,`after`,`sites'`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  mp_tac ru_drop_entry >> impl_tac >- asm_rewrite_tac[] >>
  disch_then (match_mp_tac o last o CONJUNCTS) >>
  qexistsl_tac [`stk0`,`PG0`,`step_prov PG0 G0 j s'`,`step_taint j s s' tn0`,`func`,
    `after`,`s' with vs_inst_idx := SUC s.vs_inst_idx`] >>
  asm_rewrite_tac[] >> rpt conj_tac
  >- (irule source_next >> BETA_TAC >> metis_tac[])
  >- (rewrite_tac[drop_aligned_def] >> asm_rewrite_tac[] >> metis_tac[])
  >- (irule (cj 1 ru_drop_pair_stays) >> metis_tac[]) >>
  irule target_next >> metis_tac[]
QED

Theorem ru_drop_stage:
  ^drop_input ==>
  src_inv_of F o2_ptr_ok D C' vs /\ ^run_conclusion
Proof
  strip_tac >>
  mp_tac o2_drop_stop_transfer >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `?lo. ^lo_facts` by
    (qpat_assum `src_inv_of _ _ _ _ _` mp_tac >> rewrite_tac[src_inv_of_def] >> metis_tac[]) >>
  mp_tac ru_drop_statics >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  mp_tac ru_drop_ptr_run >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `pulls_back_plain F vs vs Ck C' (ru_drop_inv vs Ck C' lo D)` by (
    rewrite_tac[pulls_back_plain_def] >>
    match_mp_tac frame_pullback_from_cases >>
    rewrite_tac[pullback_cases_def] >> BETA_TAC >>
    mp_tac ru_drop_entry >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
    mp_tac ru_drop_next >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
    mp_tac ru_drop_call_return >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
    rpt conj_tac >> first_assum ACCEPT_TAC) >>
  mp_tac ru_drop_taint_mem >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  mp_tac o2_drop_revert_forward_returndata >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  mp_tac ru_drop_runner >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  rewrite_tac[src_inv_of_def, ptr_discipline_of_run_ok] >>
  metis_tac[]
QED
