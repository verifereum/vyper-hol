Theory o2TransportDropRound
Ancestors
  o2TransportDrop o2RoundDropFixture o2InstanceDropReturn o2InstanceDropReturnFixture
  o2TransportDropStutterTrial o2RemoveUnusedDropRelation o2FramePullbackTrial
  o2TransportDriver o2TransportDropTrial o2RemoveUnusedDropAlloca
  unitShapeDefs ptrDiscipline decodeStopReach decodeAbortDefs contextCodegenRel contextActiveInstProps
  o1LowerDloadOccurrence o1LowerDloadShared o1LowerDloadEnvironment
  o1LowerDloadRelocationKernel o1LowerDloadJointRelation irSupply
  venomWf venomInst venomState venomExecSemantics venomExecProps
  opcodeClass finite_map list rich_list pred_set words
Libs
  wordsLib

val () = computeLib.temp_set_EVAL_skip boolSyntax.conditional (SOME 1);
val () = computeLib.add_funs [FLOOKUP_EMPTY, FLOOKUP_UPDATE, eval_phis_def,
  phi_prefix_length_def, lookup_block_def, FIND_thm, active_inst_def, enters_block_def];
Theorem trial_context_opaque_use:
  EVERY opaque_use_ok (trial_context T).ctx_functions
Proof
  simp[opaque_use_ok_def, trial_context_def, mk_venom_context_def,
       trial_caller_def, trial_callee_def, mk_raw_function_def, fn_insts_def,
       fn_insts_blocks_def, trial_invoke_def, trial_alloca_def, trial_stop_def,
       trial_return_def, mk_inst_def] >> rpt strip_tac >> gvs[]
QED

Triviality rf_no_pure_run:
  !ins s. EVERY (\i. ~pure_decode_opcode i.inst_opcode /\ i.inst_opcode <> ASSERT) ins ==>
        ~pure_decode_run ins s
Proof
  Cases >> simp[pure_decode_run_def, decode_fault_at_def]
QED

Triviality rf_no_decode_stop:
  ~decode_stop G tn (rf_fn src) s
Proof
  simp[decode_stop_def, in_decode_abort_prefix_def] >>
  Cases_on `lookup_block s.vs_current_bb (rf_fn src).fn_blocks` >> simp[] >>
  rename1 `SOME bb` >>
  `EVERY (\i. ~MEM i.inst_opcode [MLOAD; ILOAD; SHA3] /\
              ~pure_decode_opcode i.inst_opcode /\ i.inst_opcode <> ASSERT)
     bb.bb_instructions` by
    (imp_res_tac lookup_block_MEM >>
     Cases_on `src` >> gvs[rf_fn_def, mk_raw_function_def] >> EVAL_TAC) >>
  `~(s.vs_inst_idx < LENGTH bb.bb_instructions /\
     MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3])` by
    (strip_tac >> fs[EVERY_EL] >> first_x_assum drule >> simp[]) >>
  `~pure_decode_run (DROP s.vs_inst_idx bb.bb_instructions) s` by
    (irule rf_no_pure_run >> irule EVERY_DROP >> fs[EVERY_MEM]) >>
  simp[decode_abort_prefix_at_def]
QED

Triviality rf_entry_data:
  !src.
    (rf_context src).ctx_entry = SOME "entry" /\
    lookup_function "entry" (rf_context src).ctx_functions = SOME (rf_fn src) /\
    fn_entry_label (rf_fn src) = SOME "entry" /\
    (!s. enters_block (rf_fn src)
      (rf_start with <|vs_prev_bb := NONE; vs_current_bb := "entry"; vs_inst_idx := 0|>) s
      <=> s = rf_start)
Proof
  Cases >> EVAL_TAC >>
  simp[eval_phis_def, phi_prefix_length_def, LEFT_AND_OVER_OR, RIGHT_AND_OVER_OR,
       EXISTS_OR_THM]
QED

Triviality rf_active_iff:
  active_inst (rf_fn src) i s <=>
    s.vs_current_bb = "entry" /\ s.vs_inst_idx < (if src then 6 else 5) /\
    i = rf_instruction src s.vs_inst_idx
Proof
  Cases_on `src` >>
  simp[active_inst_def, rf_instruction_def, rf_fn_def, mk_raw_function_def] >>
  metis_tac[]
QED

val rf_cases_tac =
  Cases_on `src` >> fs[] >>
  `k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5` by decide_tac >>
  pop_assum strip_assume_tac >> gvs[];

Triviality rf_state_pos:
  k < (if src then 6 else 5) ==>
  (rf_state src k).vs_current_bb = "entry" /\ (rf_state src k).vs_inst_idx = k
Proof
  strip_tac >> rf_cases_tac >> EVAL_TAC
QED

Triviality rf_path_step:
  SUC k < (if src then 6 else 5) ==>
  ?s'. step_inst fuel (rf_context src) (rf_instruction src k) (rf_state src k) = OK s' /\
    rf_state src (SUC k) = s' with vs_inst_idx := SUC k /\
    rf_prov_at src (SUC k) = step_prov [] (rf_prov_at src k) (rf_instruction src k) s' /\
    rf_taint_at src (SUC k) =
      step_taint (rf_instruction src k) (rf_state src k) s' (rf_taint_at src k)
Proof
  strip_tac >>
  qexists_tac `case step_inst_base (rf_instruction src k) (rf_state src k) of OK s => s` >>
  rf_cases_tac >> EVAL_TAC >> simp[pred_setTheory.IN_APP, DRESTRICT_FEMPTY, FLOOKUP_UPDATE]
QED

Triviality rf_path_opcode:
  k < (if src then 6 else 5) ==>
  (rf_instruction src k).inst_opcode <> INVOKE /\
  (is_terminator (rf_instruction src k).inst_opcode <=> k + 1 = (if src then 6 else 5))
Proof
  strip_tac >> rf_cases_tac >> EVAL_TAC
QED

Triviality rf_path_end:
  k + 1 = (if src then 6 else 5) ==>
  (?fault s. step_inst fuel (rf_context src) (rf_instruction src k) (rf_state src k) =
               Abort fault s)
Proof
  strip_tac >> rf_cases_tac >> EVAL_TAC >> metis_tac[]
QED

Triviality rf_source_path:
  !k. k < 6 ==>
  frame_reachable_while (\G tn fn i s. ~decode_stop G tn fn s) rf_start (rf_context T)
    [] [] (rf_prov_at T k) (rf_taint_at T k) (rf_fn T) (rf_instruction T k) (rf_state T k)
Proof
  Induct
  >- (simp[rf_state_def, rf_prov_at_def, rf_taint_at_def] >>
      irule frame_reachable_while_entry >>
      simp[rf_entry_data, rf_active_iff] >> EVAL_TAC) >>
  strip_tac >>
  `k < 6` by decide_tac >>
  mp_tac (Q.INST [`src` |-> `T`, `fuel` |-> `0`] (SPEC_ALL rf_path_step)) >>
  simp[] >> strip_tac >>
  `~is_terminator (rf_instruction T k).inst_opcode /\
    (rf_instruction T k).inst_opcode <> INVOKE` by
    (mp_tac (Q.INST [`src` |-> `T`] (SPEC_ALL rf_path_opcode)) >>
     `k + 1 <> 6` by decide_tac >> simp[]) >>
  `active_inst (rf_fn T) (rf_instruction T k) (rf_state T k) /\
    active_inst (rf_fn T) (rf_instruction T (SUC k)) (rf_state T (SUC k))` by
    simp[rf_active_iff, rf_state_pos] >>
  mp_tac (Q.SPECL [`\G tn fn i s. ~decode_stop G tn fn s`, `rf_start`, `rf_context T`,
    `[]`, `[]`, `rf_prov_at T k`, `rf_taint_at T k`, `rf_fn T`, `rf_instruction T k`,
    `rf_instruction T (SUC k)`, `rf_state T k`, `s'`, `0`] frame_reachable_while_next) >>
  qpat_x_assum `active_inst _ _ (rf_state T (SUC k))` mp_tac >>
  fs[rf_no_decode_stop, rf_state_pos]
QED

Triviality rf_target_path:
  !stk PG G tn fn i s.
    frame_reachable_while (\G tn fn i s. ~decode_stop G tn fn s) rf_start (rf_context F)
      stk PG G tn fn i s ==>
    ?k. k < 5 /\ stk = [] /\ PG = [] /\ G = rf_prov_at F k /\ tn = rf_taint_at F k /\
        fn = rf_fn F /\ i = rf_instruction F k /\ s = rf_state F k
Proof
  mp_tac (BETA_RULE (Q.INST [`Q'` |-> `\G tn fn i s. ~decode_stop G tn fn s`,
    `C'` |-> `rf_context F`, `vs'` |-> `rf_start`, `R` |->
     `\stk PG G tn fn i s. ?k. k < 5 /\ stk = [] /\ PG = [] /\
        G = rf_prov_at F k /\ tn = rf_taint_at F k /\
        fn = rf_fn F /\ i = rf_instruction F k /\ s = rf_state F k`] frame_pullback_rel)) >>
  impl_tac
  >- (rewrite_tac[pullback_cases_def, pullback_return_case_def] >>
      rpt conj_tac >> rpt gen_tac >> strip_tac >> gvs[]
      >- (gvs[rf_entry_data, rf_active_iff, rf_state_def, rf_taint_at_def, rf_prov_at_def,
               rf_start_def, init_venom_state_def] >>
          qexists_tac `0` >>
          simp[rf_state_def, rf_taint_at_def, rf_prov_at_def, rf_start_def, init_venom_state_def]) >>
      rename1 `k < 5` >>
      `(rf_instruction F k).inst_opcode <> INVOKE /\
         (is_terminator (rf_instruction F k).inst_opcode <=> k + 1 = 5)` by
        (mp_tac (Q.INST [`src` |-> `F`] (SPEC_ALL rf_path_opcode)) >> simp[]) >>
      fs[]
      >- (`SUC k < 5` by decide_tac >>
          mp_tac (Q.INST [`src` |-> `F`] (SPEC_ALL rf_path_step)) >>
          simp[] >> strip_tac >>
          qexists_tac `SUC k` >>
          fs[rf_state_pos, rf_active_iff]) >>
      mp_tac (Q.INST [`src` |-> `F`] (SPEC_ALL rf_path_end)) >> simp[] >>
      metis_tac[]) >>
  simp[]
QED

Definition rf_occ_sites_def:
  rf_occ_sites k =
    if k = 0 then FEMPTY
    else if k = 1 then FEMPTY |+ ((0,0),(0,0))
    else if k = 2 then FEMPTY |+ ((0,0),(0,0)) |+ ((0,1),(0,32))
    else FEMPTY |+ ((0,0),(0,0)) |+ ((0,1),(0,32)) |+ ((0,2),(32,32))
End

Definition rf_occ_prov_def:
  rf_occ_prov k =
    if k = 0 then FEMPTY
    else if k = 1 then FEMPTY |+ ("p",(0,0))
    else if k = 2 then FEMPTY |+ ("p",(0,0)) |+ ("dead",(0,1))
    else FEMPTY |+ ("p",(0,0)) |+ ("dead",(0,1)) |+ ("q",(0,2))
End

Definition rf_sites_def:
  rf_sites k =
    if k = 0 then FEMPTY
    else if k = 1 then FEMPTY |+ ((0,0),(0,0,0))
    else FEMPTY |+ ((0,0),(0,0,0)) |+ ((0,2),(32,0,32))
End

Triviality rf_occ_next_data:
  SUC k < 6 /\ step_inst fuel (rf_context T) (rf_instruction T k) (rf_state T k) = OK s' ==>
  rf_occ_sites (SUC k) = occurrence_sites_step 0 (rf_occ_sites k) (rf_instruction T k) s' /\
  rf_occ_prov (SUC k) = occurrence_step 0 [] (rf_occ_prov k) (rf_instruction T k) s'
Proof
  strip_tac >>
  `k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4` by decide_tac >>
  pop_assum strip_assume_tac >> gvs[] >>
  qpat_x_assum `step_inst _ _ _ _ = OK _` mp_tac >>
  EVAL_TAC >> simp[DRESTRICT_UNIV, FLOOKUP_UPDATE]
QED

Triviality rf_source_occ:
  !k. k < 6 ==>
  occ_frame_reachable rf_start (rf_context T) [] [] (rf_prov_at T k) (rf_taint_at T k)
    (rf_fn T) (rf_instruction T k) (rf_state T k) 1 0 [] (rf_occ_sites k) [] (rf_occ_prov k)
Proof
  Induct
  >- (simp[rf_state_def, rf_prov_at_def, rf_taint_at_def, rf_occ_prov_def, rf_occ_sites_def] >>
      irule occ_frame_reachable_entry >>
      simp[rf_entry_data, rf_active_iff] >> EVAL_TAC) >>
  strip_tac >>
  `k < 6` by decide_tac >>
  mp_tac (Q.INST [`src` |-> `T`, `fuel` |-> `0`] (SPEC_ALL rf_path_step)) >>
  simp[] >> strip_tac >>
  drule_all rf_occ_next_data >> strip_tac >>
  `~is_terminator (rf_instruction T k).inst_opcode /\
    (rf_instruction T k).inst_opcode <> INVOKE` by
    (mp_tac (Q.INST [`src` |-> `T`] (SPEC_ALL rf_path_opcode)) >>
     `k + 1 <> 6` by decide_tac >> simp[]) >>
  `active_inst (rf_fn T) (rf_instruction T k) (rf_state T k) /\
    active_inst (rf_fn T) (rf_instruction T (SUC k)) (rf_state T (SUC k))` by
    simp[rf_active_iff, rf_state_pos] >>
  mp_tac (Q.SPECL [`rf_start`, `rf_context T`, `[]`, `[]`, `rf_prov_at T k`,
    `rf_taint_at T k`, `rf_fn T`, `rf_instruction T k`, `rf_instruction T (SUC k)`,
    `rf_state T k`, `s'`, `0`, `1`, `0`, `[]`, `rf_occ_sites k`, `[]`,
    `rf_occ_prov k`] occ_frame_reachable_next) >>
  qpat_x_assum `active_inst _ _ (rf_state T (SUC k))` mp_tac >>
  fs[rf_state_pos]
QED

Theorem rf_context_drop:
  (rf_context F).ctx_entry = (rf_context T).ctx_entry /\
  LIST_REL unused_alloca_drop (rf_context T).ctx_functions (rf_context F).ctx_functions
Proof
  simp[rf_context_def, mk_venom_context_def, unused_alloca_drop_def] >>
  qexists_tac `\i. i.inst_id = 1` >>
  simp[rf_fn_def, mk_raw_function_def, mk_inst_def] >> rpt strip_tac >> gvs[]
QED

val rf_inst_eqs =
  List.concat (map (fn src => List.tabulate (if src then 6 else 5,
    fn k => EVAL ``rf_instruction ^(if src then T else F) ^(numSyntax.term_of_int k)``))
    [true, false]);

val rf_states =
  List.concat (map (fn src => List.tabulate (if src then 6 else 5,
    fn k => EVAL ``rf_state ^(if src then T else F) ^(numSyntax.term_of_int k)``))
    [true, false]);

val () = computeLib.add_funs (rf_inst_eqs @ rf_states);

Triviality rf_instruction_pair:
  k < 5 ==> rf_instruction F k = rf_instruction T (if k = 0 then 0 else SUC k)
Proof
  strip_tac >>
  `k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4` by decide_tac >>
  pop_assum strip_assume_tac >> gvs[] >> EVAL_TAC
QED

Triviality rf_alloca_pair:
  k < 4 ==>
  drop_pair rf_start (rf_context T) (rf_context F) 0 D
    [] [] (rf_prov_at T (if k = 0 then 0 else SUC k))
    (rf_taint_at T (if k = 0 then 0 else SUC k)) (rf_fn T) (rf_instruction F k)
    (rf_state T (if k = 0 then 0 else SUC k))
    [] [] (rf_prov_at F k) (rf_taint_at F k) (rf_fn F) (rf_instruction F k) (rf_state F k)
Proof
  strip_tac >>
  `(rf_fn T).fn_name = "entry"` by EVAL_TAC >>
  `active_inst (rf_fn F) (rf_instruction F k) (rf_state F k)` by
    (`k < 5` by decide_tac >> simp[rf_state_pos, rf_active_iff]) >>
  simp[drop_pair_def, rf_entry_data] >>
  qabbrev_tac `j = if k = 0 then 0 else SUC k` >>
  `rf_instruction F k = rf_instruction T j` by
    (`k < 5` by decide_tac >> simp[Abbr `j`, rf_instruction_pair]) >>
  qexistsl_tac [`1`, `0`, `[]`, `rf_occ_sites j`, `[]`, `rf_occ_prov j`,
    `rf_sites k`] >>
  simp[drop_boundary_def, rf_entry_data] >>
  `unused_alloca_drop (rf_fn T) (rf_fn F)` by
    (mp_tac rf_context_drop >> simp[rf_context_def, mk_venom_context_def]) >>
  `k = 0 \/ k = 1 \/ k = 2 \/ k = 3` by decide_tac >>
  pop_assum strip_assume_tac >> gvs[Abbr `j`] >>
  simp[rf_source_occ, drop_saved_frames_def] >>
  simp[drop_frame_def, drop_control_def, occurrence_annotation_ok_def, occurrence_allocas_ok_def,
       occurrence_env_ok_def, occurrence_saved_ok_def, ld_joint_core_def, ld_joint_geometry_def,
       ld_dyn_floor_ok_def, ld_joint_allocas_def, ld_params_agree_def, ld_joint_local_fields_def,
       ld_env_agree_def, ld_shared_agree_def, ld_memory_agree_def, ld_dyn_agree_def,
       drop_ghosts_def] >>
  EVAL_TAC >>
  simp[FLOOKUP_UPDATE, DRESTRICT_FUPDATE, pred_setTheory.IN_APP, EXTENSION] >>
  simp[AllCaseEqs(), PULL_EXISTS, drop_site_reloc_def, rf_occ_prov_def, rf_prov_at_def,
       rf_sites_def, FLOOKUP_UPDATE, FLOOKUP_DRESTRICT, pred_setTheory.IN_APP] >>
  EVAL_TAC >> simp[FLOOKUP_UPDATE, DRESTRICT_UNIV, pred_setTheory.IN_APP] >>
  rpt conj_tac >> rw[] >>
  REWRITE_TAC [GSYM (EVAL ``REPLICATE 64 (0w:word8)``),
    GSYM (EVAL ``REPLICATE 32 (0w:word8)``)] >>
  simp[EL_REPLICATE, LEFT_AND_OVER_OR, RIGHT_AND_OVER_OR, EXISTS_OR_THM] >>
  metis_tac[]
QED

Triviality rf_post_copy_tail:
  drop_revert_tail rf_start (rf_context T) (rf_context F) 0 D
    [] [] (rf_prov_at T 5) (rf_taint_at T 5) (rf_fn T) (rf_instruction F 4) (rf_state T 5)
    [] [] (rf_prov_at F 4) (rf_taint_at F 4) (rf_fn F) (rf_instruction F 4) (rf_state F 4)
Proof
  mp_tac (Q.INST [`src` |-> `T`, `k` |-> `4`, `fuel` |-> `0`] (SPEC_ALL rf_path_step)) >>
  simp[] >> disch_then (qx_choose_then `s1` strip_assume_tac) >>
  mp_tac (Q.INST [`src` |-> `F`, `k` |-> `3`, `fuel` |-> `0`] (SPEC_ALL rf_path_step)) >>
  simp[] >> disch_then (qx_choose_then `t1` strip_assume_tac) >>
  mp_tac (Q.INST [
    `vs` |-> `rf_start`, `C` |-> `rf_context T`, `C'` |-> `rf_context F`,
    `lo` |-> `0`, `stk` |-> `[]`, `PG` |-> `[]`, `G` |-> `rf_prov_at T 4`,
    `tn` |-> `rf_taint_at T 4`, `func` |-> `rf_fn T`, `i` |-> `rf_instruction F 3`,
    `s` |-> `rf_state T 4`, `stk'` |-> `[]`, `PG'` |-> `[]`, `G'` |-> `rf_prov_at F 3`,
    `tn'` |-> `rf_taint_at F 3`, `target` |-> `rf_fn F`, `t` |-> `rf_state F 3`,
    `bb` |-> `HD (rf_fn F).fn_blocks`, `e` |-> `4`,
    `p` |-> `Var "p"`, `src` |-> `Lit 0w`, `rds` |-> `Lit 32w`,
    `sb` |-> `HD (rf_fn T).fn_blocks`, `fuel` |-> `0`, `fuel'` |-> `0`,
    `s1` |-> `s1`, `t1` |-> `t1`, `next` |-> `rf_instruction F 4`] (SPEC_ALL drop_copy_tail)) >>
  impl_tac
  >- (qpat_assum `_ = rf_state F 4` mp_tac >>
      qpat_assum `_ = rf_state T 5` mp_tac >> simp[rf_state_pos] >>
      `drop_pair rf_start (rf_context T) (rf_context F) 0 D
       [] [] (rf_prov_at T 4) (rf_taint_at T 4) (rf_fn T) (rf_instruction F 3) (rf_state T 4)
       [] [] (rf_prov_at F 3) (rf_taint_at F 3) (rf_fn F) (rf_instruction F 3) (rf_state F 3)` by
        (mp_tac (Q.INST [`k` |-> `3`] (SPEC_ALL rf_alloca_pair)) >> simp[]) >>
      rpt strip_tac >>
      simp[rf_state_pos, rf_active_iff, rf_instruction_pair] >>
      EVAL_TAC >> simp[revert_forward_pair_def, get_instruction_def] >>
      EVAL_TAC >> simp[same_after_assigns_def]) >>
  simp[rf_state_pos, rf_instruction_pair]
QED

Triviality rf_trace_pullback:
  k < 5 ==>
  pullback_or_stopped (\G tn fn i s. ~decode_stop G tn fn s) rf_start (rf_context T)
    (drop_rel rf_start (rf_context T) (rf_context F) 0 D)
    [] [] (rf_prov_at F k) (rf_taint_at F k) (rf_fn F) (rf_instruction F k) (rf_state F k)
Proof
  strip_tac >> simp[pullback_or_stopped_def, pullback_at_def, drop_rel_def, rf_no_decode_stop] >>
  qexistsl_tac [`[]`, `[]`, `rf_prov_at T (if k = 0 then 0 else SUC k)`,
    `rf_taint_at T (if k = 0 then 0 else SUC k)`, `rf_fn T`, `rf_instruction F k`,
    `rf_state T (if k = 0 then 0 else SUC k)`] >>
  simp[rf_no_decode_stop] >>
  conj_tac
  >- (`(if k = 0 then 0 else SUC k) < 6` by (Cases_on `k = 0` >> simp[] >> decide_tac) >>
      simp[rf_instruction_pair, rf_source_path]) >>
  Cases_on `k = 4` >- simp[rf_post_copy_tail] >>
  `k < 4` by decide_tac >> simp[rf_alloca_pair]
QED

Theorem rf_pullback:
  !stk' PG' G' tn' fn' j t.
    frame_reachable_while (\G tn fn i s. ~decode_stop G tn fn s) rf_start (rf_context F)
      stk' PG' G' tn' fn' j t ==>
    pullback_or_stopped (\G tn fn i s. ~decode_stop G tn fn s) rf_start (rf_context T)
      (drop_rel rf_start (rf_context T) (rf_context F) 0 keep_replay_dead)
      stk' PG' G' tn' fn' j t
Proof
  rpt strip_tac >> drule rf_target_path >> strip_tac >> gvs[rf_trace_pullback]
QED

Theorem rf_pullback_at_revert:
  !D. pullback_or_stopped (\G tn fn i s. ~decode_stop G tn fn s) rf_start (rf_context T)
      (drop_rel rf_start (rf_context T) (rf_context F) 0 D)
      [] [] rf_prov rf_taint rf_fn' rf_revert rf_at_revert
Proof
  gen_tac >> simp[rf_fn'_def, rf_revert_def, rf_at_revert_def, rf_taint_def, rf_prov_def,
    rf_trace_pullback]
QED

Triviality trial_no_revert_tail:
  ~drop_revert_tail trial_initial (trial_context T) (trial_context F) lo D
    stk PG G tn func inst s stk' PG' G' tn' target j t
Proof
  CCONTR_TAC >> gvs[drop_revert_tail_def, drop_pair_def] >>
  `target = trial_callee \/ target = trial_caller F` by
    (qpat_assum `lookup_function _ _ = SOME target` (mp_tac o MATCH_MP lookup_function_MEM) >>
     simp[trial_context_def, mk_venom_context_def]) >>
  pop_assum strip_assume_tac >>
  gvs[lookup_block_def, FIND_thm, trial_callee_def, trial_caller_def, mk_raw_function_def,
      AllCaseEqs(), revert_forward_pair_def, get_instruction_def] >>
  `b = 0` by decide_tac >>
  gvs[trial_invoke_def, trial_return_def, mk_inst_def]
QED

Triviality trial_source_history:
  frame_reachable_while Q trial_initial (trial_context T) stk PG G tn func i s ==>
  (stk = [] /\ func = trial_caller T /\
    ((i = trial_invoke /\ s = trial_initial /\ PG = [] /\ G = FEMPTY /\ tn = entry_taint) \/
     (i = trial_alloca /\ s = trial_caller_resume) \/
     (i = trial_stop /\ s = trial_allocated with vs_inst_idx := 2))) \/
  (stk = [trial_saved T] /\ PG = [NONE] /\ G = FEMPTY /\ tn = entry_taint /\
   func = trial_callee /\ i = trial_return /\ s = trial_in_callee)
Proof
  mp_tac (BETA_RULE (Q.INST [`Q'` |-> `Q`, `C'` |-> `trial_context T`,
    `vs'` |-> `trial_initial`, `R` |->
    `\stk PG G tn func i s.
     (stk = [] /\ func = trial_caller T /\
       ((i = trial_invoke /\ s = trial_initial /\ PG = [] /\ G = FEMPTY /\ tn = entry_taint) \/
        (i = trial_alloca /\ s = trial_caller_resume) \/
        (i = trial_stop /\ s = trial_allocated with vs_inst_idx := 2))) \/
     (stk = [trial_saved T] /\ PG = [NONE] /\ G = FEMPTY /\ tn = entry_taint /\
      func = trial_callee /\ i = trial_return /\ s = trial_in_callee)`] frame_pullback_rel)) >>
  impl_tac
  >- (simp[pullback_cases_def, pullback_return_case_def] >>
      rpt conj_tac >> rpt gen_tac >> strip_tac >> gvs[] >>
      gvs[trial_context_def, mk_venom_context_def, lookup_function_def, FIND_thm,
          trial_callee_def, trial_caller_def, mk_raw_function_def, fn_entry_label_def] >>
      gvs[trial_invoke_def, trial_alloca_def, trial_stop_def, trial_return_def, mk_inst_def,
          is_terminator_def, step_inst_non_invoke] >>
      rpt (pop_assum mp_tac) >>
      EVAL_TAC >>
      simp[dimword_def, eval_phis_def, phi_prefix_length_def, entry_taint_def,
           eval_operands_def, eval_operand_def, step_inst_base_opcode_eqs,
           EXISTS_OR_THM, LEFT_AND_OVER_OR, RIGHT_AND_OVER_OR] >>
      rpt strip_tac >>
      gvs[INDEX_FIND_def, eval_phis_def, phi_prefix_length_def, trial_saved_def,
          op_prov_def, default_internal_call_abi_def, adopt_return_fmp_def, bind_outputs_def]) >>
  disch_then (qspecl_then [`stk`, `PG`, `G`, `tn`, `func`, `i`, `s`] ACCEPT_TAC)
QED

Triviality trial_function_metadata:
  trial_callee.fn_name = "callee" /\
  (trial_caller T).fn_name = "entry" /\
  lookup_function "callee" (trial_context F).ctx_functions = SOME trial_callee /\
  lookup_function "entry" (trial_context F).ctx_functions = SOME (trial_caller F) /\
  fn_ir_vars (trial_caller F) = []
Proof
  EVAL_TAC
QED

Triviality trial_step_return:
  step_inst fuel C trial_return s = IntRet trial_ret s
Proof
  simp[trial_return_def, mk_inst_def, step_inst_non_invoke, step_inst_base_opcode_eqs,
       eval_operands_def, eval_operand_def, trial_ret_def]
QED

Triviality trial_saved_source_fields:
  (trial_saved T).cf_fn = trial_caller T /\
  (trial_saved T).cf_inst = trial_invoke /\
  (trial_saved T).cf_state = trial_initial /\
  (trial_saved T).cf_params = [] /\ (trial_saved T).cf_prov = FEMPTY /\
  (trial_saved T).cf_tvar = FEMPTY /\ trial_invoke.inst_outputs = []
Proof
  simp[trial_saved_def, trial_invoke_def, mk_inst_def]
QED

Triviality trial_target_next:
  drop_control (trial_caller T) (trial_caller F) trial_initial saved /\
  active_inst (trial_caller F) inst
    (merge_callee_state saved s with vs_inst_idx := SUC saved.vs_inst_idx) ==>
  inst = trial_stop
Proof
  simp[drop_control_def, merge_callee_state_def] >>
  strip_tac >>
  `trial_initial.vs_current_bb = "entry" /\ trial_initial.vs_inst_idx = 0` by EVAL_TAC >>
  fs[] >>
  gvs[trial_caller_def, mk_raw_function_def, active_inst_def] >>
  gvs[lookup_block_def, FIND_thm]
QED

Triviality trial_target_resume_inst:
  drop_boundary trial_initial (trial_context T) (trial_context F) 0 D
    [trial_saved T] [NONE] FEMPTY entry_taint trial_callee trial_return
    trial_in_callee s n a [u] B HP H sites [saved] /\
  active_inst (trial_caller F) inst
    (merge_callee_state saved s with vs_inst_idx := SUC saved.vs_inst_idx) ==>
  inst = trial_stop
Proof
  simp[drop_boundary_def, drop_saved_def, trial_saved_source_fields, trial_function_metadata,
       drop_frame_def] >>
  strip_tac >> drule_all trial_target_next >> simp[]
QED

Triviality trial_pop_boundary:
  drop_boundary trial_initial (trial_context T) (trial_context F) 0 D
    [trial_saved T] [NONE] FEMPTY entry_taint trial_callee trial_return
    trial_in_callee s n a [u] B HP H sites [saved] ==>
  drop_boundary trial_initial (trial_context T) (trial_context F) 0 D
    [] [] FEMPTY entry_taint (trial_caller T) trial_alloca trial_caller_resume
    (merge_callee_state saved s with vs_inst_idx := SUC saved.vs_inst_idx)
    n u.of_owner [] (DRESTRICT B {id | FST id <> a}) u.of_params u.of_prov
    (DRESTRICT sites {id | FST id <> a}) []
Proof
  strip_tac >>
  mp_tac (Q.INST [`vs` |-> `trial_initial`, `Q` |-> `trial_return_guard`,
    `C` |-> `trial_context T`, `C'` |-> `trial_context F`, `lo` |-> `0`,
    `f` |-> `trial_saved T`, `stk` |-> `[]`, `PG` |-> `[NONE]`, `G` |-> `FEMPTY`,
    `tn` |-> `entry_taint`, `func` |-> `trial_callee`, `ri` |-> `trial_return`,
    `s` |-> `trial_in_callee`, `t` |-> `s`, `U` |-> `[]`, `ts` |-> `[]`,
    `fuel` |-> `0`, `ret` |-> `trial_ret`, `ret'` |-> `trial_ret`,
    `s1` |-> `trial_initial`, `t1` |-> `merge_callee_state saved s`,
    `next` |-> `trial_alloca`, `caller'` |-> `trial_caller F`,
    `bb` |-> `HD (trial_caller T).fn_blocks`] (SPEC_ALL trial_drop_return_reassembles)) >>
  simp[trial_saved_source_fields, trial_ret_guarded, trial_step_return, trial_drop_resume_eval,
       trial_function_metadata, trial_ret_def, adopt_return_fmp_def, bind_outputs_def] >>
  impl_tac
  >- (simp[trial_return_guard_def, decode_stop_def, in_decode_abort_prefix_def] >>
      EVAL_TAC >> simp[decode_abort_prefix_at_def, pure_decode_run_def, decode_fault_at_def,
                       pure_decode_opcode_def, operand_only_opcode_def]) >>
  simp[trial_caller_resume_def, trial_initial_def, init_venom_state_def, entry_taint_def, DRESTRICT_UNIV]
QED

Triviality trial_source_stop:
  frame_reachable_while trial_return_guard trial_initial (trial_context T)
    [] [] trial_alloca_prov trial_alloca_taint (trial_caller T) trial_stop
    (trial_allocated with vs_inst_idx := 2) /\
  ~decode_stop trial_alloca_prov trial_alloca_taint (trial_caller T)
    (trial_allocated with vs_inst_idx := 2)
Proof
  conj_tac
  >- (mp_tac (Q.SPECL [`trial_return_guard`, `trial_initial`, `trial_context T`, `[]`, `[]`,
        `FEMPTY`, `entry_taint`, `trial_caller T`, `trial_alloca`, `trial_stop`,
        `trial_caller_resume`, `trial_allocated`, `0`] frame_reachable_while_next) >>
      simp[trial_pop_before_skip, trial_drop_alloca_guard, trial_alloca_def, mk_inst_def,
           trial_alloca_prov_def, trial_alloca_taint_def, trial_caller_resume_def, trial_initial_def,
           init_venom_state_def, is_terminator_def, trial_drop_resume_eval]) >>
  simp[decode_stop_def, in_decode_abort_prefix_def] >>
  EVAL_TAC >> simp[decode_abort_prefix_at_def, pure_decode_run_def, decode_fault_at_def,
                   pure_decode_opcode_def, operand_only_opcode_def]
QED

Triviality trial_skip_boundary:
  drop_boundary trial_initial (trial_context T) (trial_context F) 0 D
    [] [] FEMPTY entry_taint (trial_caller T) trial_alloca trial_caller_resume
    t n owner [] B HP H sites [] ==>
  drop_boundary trial_initial (trial_context T) (trial_context F) 0 D
    [] [] trial_alloca_prov trial_alloca_taint (trial_caller T) trial_stop
    (trial_allocated with vs_inst_idx := 2) t n owner []
    (occurrence_sites_step owner B trial_alloca trial_allocated) HP
    (occurrence_step owner HP H trial_alloca trial_allocated) sites []
Proof
  strip_tac >>
  mp_tac (Q.INST [`vs` |-> `trial_initial`, `C` |-> `trial_context T`,
    `C'` |-> `trial_context F`, `lo` |-> `0`, `a` |-> `owner`,
    `stk` |-> `[]`, `U` |-> `[]`, `ts` |-> `[]`, `PG` |-> `[]`, `G` |-> `FEMPTY`,
    `tn` |-> `entry_taint`, `func` |-> `trial_caller T`, `target` |-> `trial_caller F`,
    `inst` |-> `trial_alloca`, `next` |-> `trial_stop`, `amount` |-> `32w`, `out` |-> `"dead"`,
    `s` |-> `trial_caller_resume`, `s1` |-> `trial_allocated`, `fuel` |-> `0`]
    (SPEC_ALL drop_alloca_skip_next)) >>
  simp[trial_drop_resume_eval, trial_alloca_prov_def, trial_alloca_taint_def,
       trial_function_metadata] >>
  impl_tac
  >- (`!i:num. i < 3 <=> i = 0 \/ i = 1 \/ i = 2` by decide_tac >>
      simp[wf_function_def, ssa_form_def, fn_has_entry_def, bb_well_formed_def,
           fn_succs_closed_def, fn_inst_ids_distinct_def] >>
      EVAL_TAC >>
      simp[dimword_def, is_terminator_def, get_successors_def, LEFT_AND_OVER_OR, RIGHT_AND_OVER_OR] >>
      rpt strip_tac >> `i < 3` by decide_tac >> gvs[is_terminator_def]) >>
  simp[trial_caller_resume_def, trial_initial_def, init_venom_state_def]
QED

Triviality trial_pop_sites:
  drop_boundary trial_initial (trial_context T) (trial_context F) 0 D
    [] [] FEMPTY entry_taint (trial_caller T) trial_alloca trial_caller_resume
    t n owner [] B HP H sites [] ==> sites = FEMPTY
Proof
  simp[drop_boundary_def, occurrence_annotation_ok_def, occurrence_allocas_ok_def,
       ld_joint_core_def, drop_saved_def] >>
  strip_tac >>
  `trial_caller_resume.vs_allocas = FEMPTY` by EVAL_TAC >>
  `B = FEMPTY` by
    (simp[fmap_eq_flookup, FLOOKUP_EMPTY] >> Cases >>
     rename1 `FLOOKUP B (a,k) = NONE` >>
     Cases_on `a = owner` >> fs[] >>
     Cases_on `FLOOKUP B (a,k)` >> fs[] >>
     `(a,k) IN FDOM B` by fs[FLOOKUP_DEF] >>
     res_tac >> fs[]) >>
  gvs[fmap_eq_flookup, FLOOKUP_EMPTY] >>
  gen_tac >> rename1 `FLOOKUP sites id = NONE` >>
  Cases_on `FLOOKUP sites id` >> simp[] >>
  rename1 `FLOOKUP sites id = SOME site` >>
  PairCases_on `site` >> res_tac >> gvs[]
QED

Triviality trial_alloca_taint_cut:
  trial_alloca_taint.t_stor = {} /\ trial_alloca_taint.t_trans = {} /\
  trial_alloca_taint.t_imm = {} /\
  (!i. dimword (:256) <= i ==> i NOTIN trial_alloca_taint.t_mem)
Proof
  simp[trial_alloca_taint_def, step_taint_def, trial_alloca_def, mk_inst_def,
       entry_taint_def, adopt_reset_def, store_taint_def, imm_taint_def, mem_taint_def,
       written_taint_def, new_site_bytes_def] >>
  simp[trial_caller_resume_def, trial_allocated_def, trial_initial_def, init_venom_state_def,
       update_var_def, FLOOKUP_UPDATE] >>
  simp[dimword_def, AllCaseEqs()]
QED

Triviality trial_post_ghosts:
  drop_ghosts 0 (dyn_floor (trial_context T) trial_initial) sites trial_callee HP H
    [NONE] FEMPTY entry_taint PG G tn ==>
  drop_ghosts 0 (dyn_floor (trial_context T) trial_initial) FEMPTY (trial_caller F)
    HP' H' [] trial_alloca_prov trial_alloca_taint [] FEMPTY (tn with t_var := FEMPTY)
Proof
  `dyn_floor (trial_context T) trial_initial = dimword (:256)` by
    (simp[dyn_floor_def, ctx_has_dalloca_def] >> EVAL_TAC) >>
  simp[drop_ghosts_def, trial_function_metadata, DRESTRICT_IS_FEMPTY,
       FLOOKUP_EMPTY, trial_alloca_taint_cut, entry_taint_def]
QED

Theorem trial_return_case:
  !D. pullback_return_case trial_return_guard (trial_context F)
        (pullback_or_stopped trial_return_guard trial_initial (trial_context T)
           (drop_rel trial_initial (trial_context T) (trial_context F) 0 D))
Proof
  simp[pullback_return_case_def, pullback_or_stopped_def, trial_return_guard_def,
       pullback_at_def, drop_rel_def, trial_no_revert_tail] >>
  rpt strip_tac >> gvs[] >>
  drule trial_source_history >> strip_tac >> gvs[] >>
  fs[drop_pair_def, drop_saved_frames_def] >>
  Cases_on `stk` >> gvs[] >>
  Cases_on `U` >> gvs[] >>
  gvs[trial_saved_source_fields, trial_function_metadata, trial_step_return] >>
  `f.cf_params = [] /\ f.cf_prov = FEMPTY /\ f.cf_tvar = FEMPTY` by
    (fs[drop_ghosts_def, trial_function_metadata, entry_taint_def] >>
     metis_tac[FLOOKUP_EXT, FLOOKUP_EMPTY]) >>
  gvs[trial_ret_def, adopt_return_fmp_def, bind_outputs_def] >>
  imp_res_tac trial_target_resume_inst >>
  gvs[] >>
  imp_res_tac trial_pop_boundary >>
  imp_res_tac trial_pop_sites >>
  imp_res_tac trial_skip_boundary >>
  disj1_tac >>
  qexistsl_tac [`[]`, `[]`, `trial_alloca_prov`, `trial_alloca_taint`, `trial_caller T`,
    `trial_allocated with vs_inst_idx := 2`] >>
  simp[trial_source_stop, trial_function_metadata] >>
  qexistsl_tac [`n`, `h.of_owner`,
    `occurrence_sites_step h.of_owner (DRESTRICT B {id | FST id <> a}) trial_alloca trial_allocated`,
    `h.of_params`, `occurrence_step h.of_owner h.of_params h.of_prov trial_alloca trial_allocated`,
    `FEMPTY`] >>
  gvs[] >>
  qpat_assum `drop_ghosts _ _ _ trial_callee _ _ _ _ _ _ _ _`
    (irule o MATCH_MP trial_post_ghosts)
QED
