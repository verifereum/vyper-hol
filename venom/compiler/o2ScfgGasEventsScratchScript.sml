(*
 * Scratch statements: SimplifyCFG's GAS events at the O2 shape and the same
 * fuel, across one chain step, one bypass step and the whole function.
 *)
Theory o2ScfgGasEventsScratch
Ancestors
  o2ScfgDjumpMergeRun o2ScfgDjumpBypassRun o2RunGasPrefixScratch
  o2ScfgDjumpInvariantDefs o2UnitShapeDefs simplifyCfgDefs
  simplifyCfgMergePaths unitShapeDefs gasEvents o1PassLift cfgTransform venomExecSemantics venomWf venomInst
  venomState list rich_list o2ScfgDjumpMergeExec o2ScfgDjumpTransfer
  o2ScfgDjumpMergeEntry simplifyCfgGasEventBoundary gasEventsFuel
  simplifyCfgMergeSegment simplifyCfgMergeRuns simplifyCfgMergeSemantics
  simplifyCfgFragments simplifyCfgAvailability simplifyCfgControlExec
  simplifyCfgControl simplifyCfgMergeStatic simplifyCfgStruct
  contextCodegenRel passSimulationProps passSimulationDefs
  venomExecProofs venomExecProps venomInstProps simplifyCfgMergeGlobalRuns
  gasEventsBlockLockstep instIdxIndep simplifyCfgMergeEntry
  simplifyCfgBypassGasEvents simplifyCfgBypassEntry simplifyCfgBypassStatic
  simplifyCfgDataflow o2ScfgDjumpBypassEntry o2ScfgDjumpBypassExec
  o2ScfgDjumpStickyShape simplifyCfgCleanupGasEvents simplifyCfgReachuses
  simplifyCfgPhiRepair simplifyCfgWfssa o2ScfgDjumpPhiFixups

(* The step inputs are the first hypotheses of the block matching texts. *)
val first_hyp = fst o dest_conj o fst o dest_imp o concl o SPEC_ALL;
val merge_step_input = first_hyp chain_block_match;
val bypass_step_input = first_hyp bypass_block_match;

(* The clause prefix_in_of_fn_events asks of f and g, in ctx, at fuel n and
   from the entry state s. *)
fun same_fuel_events g = let
    val pair = prefix_in_of_fn_events |> SPEC_ALL |> concl |> dest_imp |> fst
                 |> strip_conj |> hd |> rator |> rator |> rand
    val ([v,v'],body) = strip_abs pair
    val (vs,clause) = strip_forall (last (strip_conj body))
  in subst (ListPair.mapEq (op |->)
       (v::v'::vs, [``f:ir_function``,g,``ctx:venom_context``,``n:num``,
                    ``s:venom_state``])) (snd (dest_imp clause))
  end;

Triviality chain_events_exec:
  ^merge_step_input /\ ~s.vs_halted /\
  (scfg_chain_segment a b s t \/ scfg_chain_splice a s t) /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb (scfg_chain f a b).fn_blocks = SOME bt ==>
  gas_events_block N C owner bt t =
    gas_events_block N C owner bb s ++
    (if bb.bb_label = a.bb_label then
       case exec_block N C bb s of
         OK x => gas_events_block N C owner b x | _ => []
     else [])
Proof
  qid_spec_tac `bb` >> qid_spec_tac `s` >> qid_spec_tac `t` >>
  measureInduct_on `LENGTH bt.bb_instructions - t.vs_inst_idx` >>
  rpt gen_tac >> disch_tac >> rename1 `idx = t.vs_inst_idx` >>
  rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `MEM a f.fn_blocks /\ MEM b f.fn_blocks` by metis_tac[lookup_block_member_label] >>
  `a.bb_instructions <> [] /\ b.bb_instructions <> []` by
    metis_tac[wf_function_def, bb_well_formed_def] >>
  `a.bb_label <> b.bb_label /\ bb_succs a = [b.bb_label]` by fs[can_merge_blocks_def] >>
  qabbrev_tac `ev = gas_events_block N C owner bb s ++
    (if bb.bb_label = a.bb_label then
       case exec_block N C bb s of
         OK x => gas_events_block N C owner b x | _ => []
     else [])` >>
  SUBGOAL_THEN (Term `?w bw. scfg_chain_segment a b w t /\ ~w.vs_halted /\
    lookup_block w.vs_current_bb f.fn_blocks = SOME bw /\
    ev = gas_events_block N C owner bw w ++
      (if bw.bb_label = a.bb_label then
         case exec_block N C bw w of
           OK x => gas_events_block N C owner b x | _ => []
       else [])`)
    (qx_choose_then `w` (qx_choose_then `bw` (map_every assume_tac o CONJUNCTS)))
  >- (qpat_x_assum `scfg_chain_segment a b s t \/ _` strip_assume_tac
      >- (qexistsl_tac [`s`, `bb`] >> simp[Abbr `ev`]) >>
      `scfg_chain_segment a b (jump_to b.bb_label s) t` by
        metis_tac[scfg_chain_splice_segment] >>
      `bb = a /\ s.vs_inst_idx = LENGTH (FRONT a.bb_instructions)` by
        (fs[scfg_chain_splice_def] >> metis_tac[optionTheory.SOME_11]) >>
      `get_instruction a s.vs_inst_idx = SOME (LAST a.bb_instructions)` by
        (Cases_on `a.bb_instructions` >> gvs[get_instruction_def, LENGTH_FRONT, LAST_EL]) >>
      `(LAST a.bb_instructions).inst_opcode = JMP /\
       step_inst N C (LAST a.bb_instructions) s = OK (jump_to b.bb_label s)` by
        metis_tac[scfg_single_successor_transfer_o2] >>
      qpat_x_assum `bb = a` SUBST_ALL_TAC >>
      `~(jump_to b.bb_label s).vs_halted` by simp[jump_to_def] >>
      `exec_block N C a s = OK (jump_to b.bb_label s)` by
        (CONV_TAC (LAND_CONV (REWR_CONV exec_block_def)) >> simp[is_terminator_def]) >>
      `gas_events_block N C owner a s = []` by
        (CONV_TAC (LAND_CONV (REWR_CONV gas_events_block_def)) >>
         simp[gas_events_step_def, is_terminator_def]) >>
      qexistsl_tac [`jump_to b.bb_label s`, `b`] >>
      simp[Abbr `ev`, jump_to_def]) >>
  qpat_x_assum `scfg_chain_segment a b s t \/ _` kall_tac >>
  qpat_x_assum `lookup_block s.vs_current_bb _ = _` kall_tac >>
  qpat_x_assum `Abbrev (ev = _)` kall_tac >>
  qpat_x_assum `ev = _` SUBST_ALL_TAC >>
  drule_all chain_segment_instruction >> disch_then assume_tac >>
  Cases_on `get_instruction bw w.vs_inst_idx`
  >- (simp[Once exec_block_def, Once gas_events_block_def] >>
      simp[Once gas_events_block_def]) >>
  rename1 `get_instruction bw w.vs_inst_idx = SOME i` >>
  Cases_on `i.inst_opcode = PHI`
  >- (simp[Once exec_block_def, Once gas_events_block_def,
      gas_events_step_def, step_inst_phi_error] >>
      simp[Once gas_events_block_def, gas_events_step_def, step_inst_phi_error]) >>
  `get_instruction bt t.vs_inst_idx = SOME i` by fs[scfg_phi_image_nonphi] >>
  `scfg_payload w t` by metis_tac[scfg_chain_segment_payload] >>
  `gas_events_step N C owner i t = gas_events_step N C owner i w` by
    metis_tac[scfg_payload_gas_events_step] >>
  Cases_on `step_inst N C i w`
  >- suspend "ok" >>
  `scfg_result (step_inst N C i w) (step_inst N C i t)` by
    metis_tac[scfg_payload_step] >>
  Cases_on `step_inst N C i t` >> gvs[scfg_result_def] >>
  simp[Once exec_block_def, Once gas_events_block_def] >>
  simp[Once gas_events_block_def]
QED

Resume chain_events_exec[ok]:
  rename1 `step_inst N C i w = OK u` >>
  Cases_on `is_terminator i.inst_opcode`
  >- (`bw.bb_label <> a.bb_label` by
       (strip_tac >>
        `bw = a` by metis_tac[same_label_same_block, lookup_block_member_label] >>
        gvs[] >>
        `w.vs_current_bb = a.bb_label` by metis_tac[lookup_block_member_label] >>
        `w.vs_inst_idx < LENGTH (FRONT a.bb_instructions)` by
          (qpat_x_assum `scfg_chain_segment a b w t` mp_tac >> simp[scfg_chain_segment_def]) >>
        `w.vs_inst_idx < LENGTH a.bb_instructions - 1` by
          (Cases_on `a.bb_instructions` >> gvs[LENGTH_FRONT]) >>
        fs[get_instruction_def] >> metis_tac[wf_non_terminator_prefix]) >>
      `scfg_result (OK u) (step_inst N C i t)` by metis_tac[scfg_payload_step] >>
      Cases_on `step_inst N C i t` >> gvs[scfg_result_def] >>
      simp[Once gas_events_block_def] >> simp[Once gas_events_block_def]) >>
  drule_all scfg_chain_segment_advance >>
  disch_then (qx_choose_then `v` (map_every assume_tac o CONJUNCTS)) >>
  `u.vs_halted = w.vs_halted` by
    (qpat_assum `step_inst N C i w = OK u`
       (mp_then Any mp_tac venomInstPropsTheory.step_preserves_halted) >> simp[]) >>
  `u.vs_current_bb = w.vs_current_bb /\ v.vs_current_bb = t.vs_current_bb` by
    metis_tac[venomInstPropsTheory.step_preserves_control_flow] >>
  `t.vs_inst_idx < LENGTH bt.bb_instructions` by
    gvs[get_instruction_def, AllCaseEqs()] >>
  `gas_events_block N C owner bt (v with vs_inst_idx := SUC t.vs_inst_idx) =
    gas_events_block N C owner bw (u with vs_inst_idx := SUC w.vs_inst_idx) ++
    (if bw.bb_label = a.bb_label then
       case exec_block N C bw (u with vs_inst_idx := SUC w.vs_inst_idx) of
         OK x => gas_events_block N C owner b x | _ => []
     else [])` by
    (first_x_assum irule >> simp[] >> metis_tac[]) >>
  `exec_block N C bw w = exec_block N C bw (u with vs_inst_idx := SUC w.vs_inst_idx)` by
    (CONV_TAC (LAND_CONV (REWR_CONV exec_block_def)) >> simp[]) >>
  `gas_events_block N C owner bw w = gas_events_step N C owner i w ++
    gas_events_block N C owner bw (u with vs_inst_idx := SUC w.vs_inst_idx)` by
    metis_tac[gas_events_block_nonterminator] >>
  `gas_events_block N C owner bt t = gas_events_step N C owner i t ++
    gas_events_block N C owner bt (v with vs_inst_idx := SUC t.vs_inst_idx)` by
    metis_tac[gas_events_block_nonterminator] >>
  simp[APPEND_ASSOC]
QED
Finalise chain_events_exec

Triviality chain_events_enter:
  ^merge_step_input /\ fn_entry_state f s0 /\ scfg_bprefix C f s0 s /\
  ~s.vs_halted /\ scfg_chain_exit a b s t /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  eval_phis s bb.bb_instructions = OK sp ==>
  ?bt tp.
    lookup_block t.vs_current_bb (scfg_chain f a b).fn_blocks = SOME bt /\
    eval_phis t bt.bb_instructions = OK tp /\
    gas_events_block N C owner bt (tp with vs_inst_idx := phi_prefix_length bt.bb_instructions) =
      gas_events_block N C owner bb (sp with vs_inst_idx := phi_prefix_length bb.bb_instructions) ++
      (if bb.bb_label = a.bb_label then
         case run_block N C bb s of OK x => gas_events_block N C owner b x | _ => []
       else [])
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `MEM a f.fn_blocks /\ MEM b f.fn_blocks /\ MEM bb f.fn_blocks` by
    metis_tac[lookup_block_member_label] >>
  `a.bb_instructions <> [] /\ b.bb_instructions <> [] /\
    is_terminator (LAST a.bb_instructions).inst_opcode` by
    metis_tac[wf_function_def, bb_well_formed_def] >>
  `a.bb_label <> b.bb_label` by metis_tac[can_merge_blocks_distinct] >>
  `s.vs_current_bb <> b.bb_label /\ t.vs_current_bb = s.vs_current_bb` by
    fs[scfg_chain_exit_def] >>
  `lookup_block t.vs_current_bb (scfg_chain f a b).fn_blocks =
    SOME (scfg_chain_block a b bb)` by simp[scfg_djmp_chain_lookup] >>
  `case s.vs_prev_bb of NONE => fn_entry_label f = SOME s.vs_current_bb
    | SOME p => fn_cfg_edge f p s.vs_current_bb` by
    (drule_all scfg_bprefix_incoming >> strip_tac
     >- gvs[fn_entry_state_def] >> simp[] >> metis_tac[lookup_block_member_label]) >>
  `!i l. MEM i bb.bb_instructions /\ i.inst_opcode = PHI /\
        MEM (Label l) i.inst_operands ==> fn_cfg_edge f l bb.bb_label` by metis_tac[] >>
  drule_all scfg_djmp_chain_eval_phis >> disch_then (qspec_then `0` strip_assume_tac) >>
  `t = scfg_ctrl s.vs_current_bb
    (OPTION_MAP (\p. if p = b.bb_label then a.bb_label else p) s.vs_prev_bb) 0 s` by
    metis_tac[scfg_chain_exit_ctrl] >>
  qexists_tac `scfg_chain_block a b bb` >>
  qexists_tac `scfg_ctrl s.vs_current_bb
    (OPTION_MAP (\p. if p = b.bb_label then a.bb_label else p) s.vs_prev_bb) 0 sp` >>
  simp[exec_result_map_def] >>
  qabbrev_tac `j = phi_prefix_length bb.bb_instructions` >>
  qabbrev_tac `u = sp with vs_inst_idx := j` >>
  qabbrev_tac `v = scfg_ctrl s.vs_current_bb
    (OPTION_MAP (\p. if p = b.bb_label then a.bb_label else p) s.vs_prev_bb) j sp` >>
  `u.vs_current_bb = s.vs_current_bb /\ ~u.vs_halted` by
    (simp[Abbr `u`] >> metis_tac[eval_phis_preserves_current_bb, eval_phis_preserves_halted]) >>
  `v.vs_current_bb = t.vs_current_bb` by simp[Abbr `v`, scfg_ctrl_def] >>
  `scfg_payload u v /\ u.vs_inst_idx = j /\ v.vs_inst_idx = j` by
    simp[Abbr `u`, Abbr `v`, scfg_payload_def, scfg_ctrl_def] >>
  `scfg_chain_segment a b u v \/ scfg_chain_splice a u v` by
    (Cases_on `s.vs_current_bb = a.bb_label`
     >- (`bb = a` by metis_tac[optionTheory.SOME_11] >>
         qpat_x_assum `bb = a` SUBST_ALL_TAC >>
         `(LAST a.bb_instructions).inst_opcode <> PHI` by (strip_tac >> fs[is_terminator_def]) >>
         `j <= LENGTH (FRONT a.bb_instructions)` by
           (mp_tac (Q.SPEC `a.bb_instructions`
              (Q.INST [`ys` |-> `[]:instruction list`] scfg_phi_splice)) >>
            simp[Abbr `j`] >> metis_tac[phi_prefix_length_le]) >>
         `j < LENGTH (FRONT a.bb_instructions) \/ j = LENGTH (FRONT a.bb_instructions)` by decide_tac >>
         simp[scfg_chain_segment_def, scfg_chain_splice_def]) >>
     simp[scfg_chain_segment_def]) >>
  `(scfg_ctrl s.vs_current_bb
    (OPTION_MAP (\p. if p = b.bb_label then a.bb_label else p) s.vs_prev_bb) 0 sp)
      with vs_inst_idx := j = v` by simp[Abbr `v`, scfg_ctrl_def] >>
  simp[run_block_def] >>
  mp_tac (Q.INST [`s` |-> `u`, `t` |-> `v`,
    `bt` |-> `scfg_chain_block a b bb`] chain_events_exec) >> simp[] >>
  metis_tac[]
QED

Triviality events_fuel_lift:
  m <= n /\
  (?tail. gas_events_blocks m C g t = ev ++ tail /\
    (terminates r ==> tail = [] /\ terminates (run_blocks m C g t))) ==>
  ?tail. gas_events_blocks n C g t = ev ++ tail /\
    (terminates r ==> tail = [] /\ terminates (run_blocks n C g t))
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`m`, `C`, `g`, `t`, `n`] (cj 3 gas_events_fuel_extension)) >>
  simp[] >> strip_tac >>
  rename1 `gas_events_blocks n C g t = ev ++ tail ++ more` >>
  qexists_tac `tail ++ more` >> simp[APPEND_ASSOC] >> strip_tac >>
  `terminates (run_blocks m C g t)` by metis_tac[] >>
  `!e. run_blocks m C g t <> Error e` by
    (Cases_on `run_blocks m C g t` >> gvs[terminates_def]) >>
  gvs[]
QED

Triviality chain_events_runs:
  !n s t. ^merge_step_input /\ fn_entry_state f s0 /\
  scfg_bprefix C f s0 s /\ ~s.vs_halted /\ scfg_chain_exit a b s t ==>
  ?extra. gas_events_blocks n C (scfg_chain f a b) t = gas_events_blocks n C f s ++ extra /\
    (terminates (run_blocks n C f s) ==> extra = [] /\
     terminates (run_blocks n C (scfg_chain f a b) t))
Proof
  completeInduct_on `n` >> Cases_on `n`
  >- (rpt strip_tac >> qexists_tac `[]` >> simp[gas_events_blocks_def, Once run_blocks_def, terminates_def]) >>
  rename1 `SUC k` >> rpt gen_tac >> strip_tac >>
  Cases_on `lookup_block s.vs_current_bb f.fn_blocks`
  >- (qexists_tac `gas_events_blocks (SUC k) C (scfg_chain f a b) t` >>
      simp[Once gas_events_blocks_def, run_blocks_unfold, terminates_def]) >>
  rename1 `lookup_block _ _ = SOME bb` >>
  Cases_on `?sp. eval_phis s bb.bb_instructions = OK sp`
  >- (pop_assum strip_assume_tac >> suspend "entered") >>
  `?e. eval_phis s bb.bb_instructions = Error e` by metis_tac[eval_phis_ok_or_error_defs] >>
  qexists_tac `gas_events_blocks (SUC k) C (scfg_chain f a b) t` >>
  simp[Once gas_events_blocks_def, run_blocks_unfold, run_block_def, terminates_def]
QED

Resume chain_events_runs[entered]:
  `(scfg_chain f a b).fn_name = f.fn_name` by simp[scfg_chain_def] >>
  drule_all chain_events_enter >> disch_then (qspecl_then [`f.fn_name`, `k`] strip_assume_tac) >>
  drule_all chain_block_source_exists >> disch_then (qspecl_then [`k`, `C`] (qx_choose_then `r` assume_tac)) >>
  drule_all chain_block_match >> disch_then (qx_choose_then `bt2` (qx_choose_then `q` strip_assume_tac)) >>
  `bt2 = bt` by metis_tac[optionTheory.SOME_11] >> gvs[]
  >- suspend "single" >>
  suspend "pair"
QED

Resume chain_events_runs[single]:
  qpat_x_assum `gas_events_block _ _ _ _ _ = _` mp_tac >>
  simp[] >> strip_tac >>
  Cases_on `run_block k C bb s` >> Cases_on `run_block k C bt t` >>
  gvs[scfg_result_def]
  >- suspend "single_continue" >>
  qexists_tac `[]` >>
  once_rewrite_tac[gas_events_blocks_run_block, run_blocks_unfold] >>
  simp[terminates_def]
QED

Resume chain_events_runs[single_continue]:
  rename1 `run_block k C bb s = OK u` >>
  rename1 `run_block k C bt t = OK v` >>
  `~u.vs_halted /\ ~v.vs_halted` by metis_tac[run_block_OK_not_halted] >>
  `scfg_bprefix C f s0 u` by metis_tac[scfg_bprefix_single, scfg_bprefix_trans] >>
  qpat_x_assum `!m. m < SUC k ==> _` (qspec_then `k` mp_tac) >> simp[] >>
  disch_then (qspecl_then [`u`, `v`] mp_tac) >> simp[] >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qexists_tac `extra` >>
  once_rewrite_tac[gas_events_blocks_run_block, run_blocks_unfold] >> simp[APPEND_ASSOC]
QED

Resume chain_events_runs[pair]:
  `bb = a` by metis_tac[same_label_same_block, lookup_block_member_label] >> gvs[] >>
  rename1 `run_block k C a s = OK x` >>
  `lookup_block x.vs_current_bb f.fn_blocks = SOME b /\ no_phis b` by fs[can_merge_blocks_def] >>
  `scfg_bprefix C f s0 x` by metis_tac[scfg_bprefix_single, scfg_bprefix_trans] >>
  `x.vs_inst_idx = 0` by metis_tac[run_block_OK_inst_idx_0] >>
  `eval_phis x b.bb_instructions = OK x /\ phi_prefix_length b.bb_instructions = 0` by
    fs[no_phis_def, eval_phis_no_phis, no_phis_phi_prefix_length_zero] >>
  `x with vs_inst_idx := 0 = x` by simp[venom_state_component_equality] >>
  `!j. run_block j C b x = exec_block j C b x` by simp[run_block_def] >>
  Cases_on `k`
  >- (qexists_tac `gas_events_block 0 C f.fn_name b x ++
         (case run_block 0 C bt t of OK w => if w.vs_halted then []
                 else gas_events_blocks 0 C (scfg_chain f a b) w | _ => [])` >>
      once_rewrite_tac[gas_events_blocks_run_block, run_blocks_unfold] >>
      simp[gas_events_blocks_def, Once run_blocks_def, terminates_def, APPEND_ASSOC]) >>
  rename1 `run_block (SUC h) C a s = OK x` >>
  mp_tac (Q.SPECL [`h`, `C`, `f.fn_name`, `b`, `x`, `SUC h`] (cj 2 gas_events_fuel_extension)) >>
  simp[] >> strip_tac >>
  Cases_on `?u. run_block h C b x = OK u`
  >- (pop_assum strip_assume_tac >> suspend "pair_continue") >>
  Cases_on `?e. run_block h C b x = Error e`
  >- (pop_assum strip_assume_tac >> suspend "pair_error") >>
  suspend "pair_terminal"
QED

Resume chain_events_runs[pair_error]:
  qexists_tac `extra ++
    (case run_block (SUC h) C bt t of OK w => if w.vs_halted then []
       else gas_events_blocks (SUC h) C (scfg_chain f a b) w | _ => [])` >>
  once_rewrite_tac[gas_events_blocks_run_block, run_blocks_unfold] >> simp[] >>
  once_rewrite_tac[gas_events_blocks_run_block, run_blocks_unfold] >>
  simp[terminates_def, APPEND_ASSOC]
QED

Resume chain_events_runs[pair_terminal]:
  `run_block (SUC h) C b x = run_block h C b x /\
    gas_events_block (SUC h) C f.fn_name b x = gas_events_block h C f.fn_name b x` by metis_tac[] >>
  Cases_on `run_block h C b x` >> Cases_on `run_block (SUC h) C bt t` >>
  gvs[scfg_result_def, terminates_def] >>
  qexists_tac `[]` >>
  once_rewrite_tac[gas_events_blocks_run_block, run_blocks_unfold] >> simp[] >>
  once_rewrite_tac[gas_events_blocks_run_block, run_blocks_unfold] >> simp[terminates_def, APPEND_ASSOC]
QED

Resume chain_events_runs[pair_continue]:
  rename1 `run_block h C b x = OK u` >>
  `run_block (SUC h) C b x = OK u /\
    gas_events_block (SUC h) C f.fn_name b x = gas_events_block h C f.fn_name b x` by
    gvs[] >>
  `?v. run_block (SUC h) C bt t = OK v /\ scfg_chain_exit a b u v` by
    (Cases_on `run_block (SUC h) C bt t` >> gvs[scfg_result_def]) >>
  `~u.vs_halted /\ ~v.vs_halted` by metis_tac[run_block_OK_not_halted] >>
  `scfg_bprefix C f s0 u` by metis_tac[scfg_bprefix_single, scfg_bprefix_trans] >>
  qpat_x_assum `!m. m < SUC (SUC h) ==> _` (qspec_then `h` mp_tac) >> simp[] >>
  disch_then (qspecl_then [`u`, `v`] mp_tac) >> simp[] >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  `?tail. gas_events_blocks (SUC h) C (scfg_chain f a b) v = gas_events_blocks h C f u ++ tail /\
    (terminates (run_blocks h C f u) ==> tail = [] /\
     terminates (run_blocks (SUC h) C (scfg_chain f a b) v))` by
    (irule events_fuel_lift >> qexists_tac `h` >> simp[] >> metis_tac[]) >>
  `run_blocks (SUC h) C f x = run_blocks h C f u` by simp[run_blocks_unfold] >>
  `gas_events_blocks (SUC h) C f x = gas_events_block h C f.fn_name b x ++
    gas_events_blocks h C f u` by simp[gas_events_blocks_run_block] >>
  qexists_tac `tail` >>
  once_rewrite_tac[gas_events_blocks_run_block, run_blocks_unfold] >> simp[APPEND_ASSOC]
QED
Finalise chain_events_runs

Triviality events_same_fuel_result:
  (?extra. gas_events_blocks n ctx g s = gas_events_blocks n ctx f s ++ extra /\
    (terminates (run_blocks n ctx f s) ==> extra = [])) /\
  (terminates (run_blocks n ctx f s) ==>
    frame_result_rel (run_blocks n ctx f s) (run_blocks n ctx g s)) ==>
  ^(same_fuel_events ``g:ir_function``)
Proof
  strip_tac >> qexists_tac `extra` >> simp[] >>
  Cases_on `run_blocks n ctx f s` >> Cases_on `run_blocks n ctx g s` >>
  gvs[terminates_def, frame_result_rel_def]
QED

Theorem scfg_djmp_chain_gas_events_same_fuel:
  ^merge_step_input /\ fn_entry_state f s ==>
  ^(same_fuel_events ``scfg_chain f a b``)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `fn_entry_label f <> SOME b.bb_label` by metis_tac[scfg_merge_not_entry] >>
  `scfg_chain_exit a b s s /\ ~s.vs_halted` by
    (fs[scfg_chain_exit_def, fn_entry_state_def] >> metis_tac[]) >>
  `scfg_bprefix ctx f s s` by simp[scfg_bprefix_rules] >>
  mp_tac (Q.SPECL [`n`, `s`, `s`]
    (Q.INST [`s0` |-> `s`, `C` |-> `ctx`] chain_events_runs)) >>
  simp[] >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  `terminates (run_blocks n ctx f s) ==>
    frame_result_rel (run_blocks n ctx f s) (run_blocks n ctx (scfg_chain f a b) s)` by
    (`fn_bisim_fuel I f (scfg_chain f a b)` by
       (mp_tac scfg_chain_bisim_o2 >> simp[o2ScfgDjumpPhiFixupsTheory.fn_phi_labels_preds_def] >> metis_tac[]) >>
     fs[fn_bisim_fuel_def]) >>
  mp_tac (Q.INST [`g` |-> `scfg_chain f a b`] events_same_fuel_result) >> simp[] >> metis_tac[]
QED

Triviality bypass_events_enter:
  ^bypass_step_input /\ fn_entry_state f s0 /\ scfg_bprefix C f s0 s /\
  scfg_bypass_aligned a b s t /\ s.vs_inst_idx = 0 /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  eval_phis s bb.bb_instructions = OK sp ==>
  ?tp. lookup_block t.vs_current_bb g.fn_blocks = SOME (scfg_bypass_block a b bb) /\
    eval_phis t (scfg_bypass_block a b bb).bb_instructions = OK tp /\
    gas_events_block N C owner (scfg_bypass_block a b bb)
      (tp with vs_inst_idx := phi_prefix_length (scfg_bypass_block a b bb).bb_instructions) =
    gas_events_block N C owner bb (sp with vs_inst_idx := phi_prefix_length bb.bb_instructions)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  rpt (qpat_x_assum `?v. _` strip_assume_tac) >>
  `a.bb_label <> b.bb_label /\ LENGTH (bb_succs b) = 1` by
    metis_tac[can_bypass_jump_labels_distinct, can_bypass_jump_def, num_succs_def] >>
  `bb_succs b = [HD (bb_succs b)]` by
    (Cases_on `bb_succs b` >> gvs[LENGTH_EQ_NUM_compute]) >>
  `lookup_block t.vs_current_bb g.fn_blocks = SOME (scfg_bypass_block a b bb)` by
    (drule_all scfg_djmp_bypass_lookup >> disch_then (qspec_then `t.vs_current_bb` mp_tac) >>
     gvs[scfg_bypass_aligned_def, scfg_ctrl_def]) >>
  drule_all scfg_djmp_bypass_eval_phis >>
  disch_then (qspec_then `0` assume_tac) >>
  qexists_tac `scfg_ctrl s.vs_current_bb
    (OPTION_MAP (\p. if p = b.bb_label then a.bb_label else p) s.vs_prev_bb) 0 sp` >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >-
    (qpat_x_assum `eval_phis (scfg_ctrl _ _ _ _) _ = _` mp_tac >>
     fs[exec_result_map_def, scfg_bypass_aligned_def]) >>
  `bb_well_formed bb` by metis_tac[wf_function_bb_well_formed, lookup_block_member_label] >>
  simp[scfg_bypass_phi_prefix_length] >>
  irule scfg_bypass_gas_events_block >> simp[] >>
  `sp.vs_current_bb = s.vs_current_bb /\ sp.vs_prev_bb = s.vs_prev_bb` by
    (drule eval_phis_only_updates_vs_vars >> disch_then SUBST1_TAC >> simp[]) >>
  fs[scfg_bypass_aligned_def, scfg_ctrl_def]
QED

Triviality bypass_events_skip:
  ^bypass_step_input /\ u.vs_current_bb = b.bb_label /\ u.vs_inst_idx = 0 /\ ~u.vs_halted ==>
  gas_events_blocks (SUC h) C f u = gas_events_blocks h C f (jump_to (HD (bb_succs b)) u) /\
  run_blocks (SUC h) C f u = run_blocks h C f (jump_to (HD (bb_succs b)) u)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `LENGTH b.bb_instructions = 1 /\ LENGTH (bb_succs b) = 1` by
    fs[can_bypass_jump_def, num_succs_def] >>
  `b.bb_instructions = [LAST b.bb_instructions] /\ bb_succs b = [HD (bb_succs b)]` by
    (Cases_on `b.bb_instructions` >> Cases_on `bb_succs b` >>
     gvs[LENGTH_EQ_NUM_compute]) >>
  `(LAST b.bb_instructions).inst_opcode = JMP` by
    metis_tac[scfg_single_successor_transfer_o2] >>
  `EVERY (\i. i.inst_opcode <> PHI) b.bb_instructions` by
    (qpat_assum `b.bb_instructions = [_]` (once_rewrite_tac o single) >> simp[]) >>
  `phi_prefix_length b.bb_instructions = 0 /\ eval_phis u b.bb_instructions = OK u` by
    metis_tac[eval_phis_no_phis, no_phis_phi_prefix_length_zero] >>
  `run_block h C b u = OK (jump_to (HD (bb_succs b)) u)` by
    (irule scfg_bypass_singleton_run_o2 >>
     metis_tac[simplify_cfg_fn_ok_def]) >>
  `gas_events_block h C f.fn_name b u = []` by
    (`get_instruction b u.vs_inst_idx = SOME (LAST b.bb_instructions)` by
       (simp[get_instruction_def] >>
        qpat_assum `b.bb_instructions = [_]` (once_rewrite_tac o single) >> simp[]) >>
     CONV_TAC (LAND_CONV (REWR_CONV gas_events_block_def)) >>
     simp[gas_events_step_def, is_terminator_def] >>
     Cases_on `step_inst h C (LAST b.bb_instructions) u` >> simp[]) >>
  `u with vs_inst_idx := 0 = u` by simp[venom_state_component_equality] >>
  once_rewrite_tac[gas_events_blocks_run_block, run_blocks_unfold] >>
  simp[jump_to_def]
QED

Triviality bypass_events_runs:
  !n s t. ^bypass_step_input /\ fn_entry_state f s0 /\
  scfg_bprefix C f s0 s /\ s.vs_inst_idx = 0 /\ ~s.vs_halted /\
  scfg_bypass_aligned a b s t ==>
  ?extra. gas_events_blocks n C g t = gas_events_blocks n C f s ++ extra /\
    (terminates (run_blocks n C f s) ==> extra = [] /\ terminates (run_blocks n C g t))
Proof
  completeInduct_on `n` >> Cases_on `n`
  >- (rpt strip_tac >> qexists_tac `[]` >> simp[gas_events_blocks_def, Once run_blocks_def, terminates_def]) >>
  rename1 `SUC k` >> rpt gen_tac >> strip_tac >>
  Cases_on `lookup_block s.vs_current_bb f.fn_blocks`
  >- (qexists_tac `gas_events_blocks (SUC k) C g t` >>
      simp[Once gas_events_blocks_def, run_blocks_unfold, terminates_def]) >>
  rename1 `lookup_block _ _ = SOME bb` >>
  Cases_on `?sp. eval_phis s bb.bb_instructions = OK sp`
  >- (pop_assum strip_assume_tac >> suspend "entered") >>
  `?e. eval_phis s bb.bb_instructions = Error e` by metis_tac[eval_phis_ok_or_error_defs] >>
  qexists_tac `gas_events_blocks (SUC k) C g t` >>
  simp[Once gas_events_blocks_def, run_blocks_unfold, run_block_def, terminates_def]
QED

Resume bypass_events_runs[entered]:
  `g.fn_name = f.fn_name` by
    gvs[do_merge_jump_def, AllCaseEqs()] >>
  `?tp. lookup_block t.vs_current_bb g.fn_blocks = SOME (scfg_bypass_block a b bb) /\
    eval_phis t (scfg_bypass_block a b bb).bb_instructions = OK tp /\
    gas_events_block k C f.fn_name (scfg_bypass_block a b bb)
      (tp with vs_inst_idx := phi_prefix_length (scfg_bypass_block a b bb).bb_instructions) =
    gas_events_block k C f.fn_name bb (sp with vs_inst_idx := phi_prefix_length bb.bb_instructions)` by
    (irule bypass_events_enter >> simp[] >> metis_tac[]) >>
  `?q. run_block k C (scfg_bypass_block a b bb) t = q /\ scfg_result (run_block k C bb s) q /\
    (!u v. run_block k C bb s = OK u /\ q = OK v ==>
      scfg_bypass_aligned a b
        (if u.vs_current_bb = b.bb_label then jump_to (HD (bb_succs b)) u else u) v)` by
    (irule bypass_block_match >> simp[] >> metis_tac[]) >>
  Cases_on `run_block k C bb s` >> Cases_on `q` >> gvs[scfg_result_def]
  >- suspend "continue" >>
  qexists_tac `[]` >>
  once_rewrite_tac[gas_events_blocks_run_block, run_blocks_unfold] >>
  simp[terminates_def]
QED

Resume bypass_events_runs[continue]:
  rename1 `run_block k C bb s = OK u` >>
  rename1 `run_block k C (scfg_bypass_block a b bb) t = OK v` >>
  qabbrev_tac `w = if u.vs_current_bb = b.bb_label then jump_to (HD (bb_succs b)) u else u` >>
  `scfg_bypass_aligned a b w v` by fs[Abbr `w`] >>
  `scfg_bprefix C f s0 w /\ w.vs_inst_idx = 0 /\ ~w.vs_halted` by
    (mp_tac (Q.INST [`n` |-> `k`, `w` |-> `w`] bypass_source_prefix) >>
     simp[Abbr `w`] >> metis_tac[]) >>
  `~u.vs_halted /\ ~v.vs_halted /\ u.vs_inst_idx = 0` by
    metis_tac[run_block_OK_not_halted, run_block_OK_inst_idx_0] >>
  Cases_on `u.vs_current_bb = b.bb_label`
  >- suspend "skip" >>
  `w = u` by simp[Abbr `w`] >>
  qpat_x_assum `!m. m < SUC k ==> _` (qspec_then `k` mp_tac) >> simp[] >>
  disch_then (qspecl_then [`w`, `v`] mp_tac) >> simp[] >>
  impl_tac >- metis_tac[] >> strip_tac >>
  qexists_tac `extra` >>
  once_rewrite_tac[gas_events_blocks_run_block, run_blocks_unfold] >> simp[APPEND_ASSOC]
QED

Resume bypass_events_runs[skip]:
  `w = jump_to (HD (bb_succs b)) u` by simp[Abbr `w`] >>
  Cases_on `k`
  >- (qexists_tac `[]` >> once_rewrite_tac[gas_events_blocks_run_block, run_blocks_unfold] >>
      simp[gas_events_blocks_def, Once run_blocks_def, terminates_def]) >>
  rename1 `run_block (SUC h) C bb s = OK u` >>
  `gas_events_blocks (SUC h) C f u = gas_events_blocks h C f w /\
    run_blocks (SUC h) C f u = run_blocks h C f w` by
    (mp_tac (Q.INST [`u` |-> `u`, `h` |-> `h`] bypass_events_skip) >>
     simp[] >> metis_tac[]) >>
  qpat_x_assum `!m. m < SUC (SUC h) ==> _` (qspec_then `h` mp_tac) >> simp[] >>
  disch_then (qspecl_then [`w`, `v`] mp_tac) >> simp[] >>
  impl_tac >- metis_tac[] >> strip_tac >>
  `?tail. gas_events_blocks (SUC h) C g v = gas_events_blocks h C f w ++ tail /\
    (terminates (run_blocks h C f w) ==> tail = [] /\ terminates (run_blocks (SUC h) C g v))` by
    (irule events_fuel_lift >> qexists_tac `h` >> simp[] >> metis_tac[]) >>
  qexists_tac `tail` >>
  once_rewrite_tac[gas_events_blocks_run_block, run_blocks_unfold] >> simp[APPEND_ASSOC]
QED
Finalise bypass_events_runs

Theorem scfg_djmp_bypass_gas_events_same_fuel:
  ^bypass_step_input /\ fn_entry_state f s ==>
  ^(same_fuel_events ``g:ir_function``)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `fn_entry_label f <> SOME b.bb_label` by metis_tac[scfg_bypass_not_entry] >>
  `scfg_bypass_aligned a b s s /\ s.vs_inst_idx = 0 /\ ~s.vs_halted` by
    (fs[fn_entry_state_def, scfg_bypass_aligned_def, scfg_ctrl_def] >>
     conj_tac >- metis_tac[] >> simp[venom_state_component_equality]) >>
  `scfg_bprefix ctx f s s` by simp[scfg_bprefix_rules] >>
  mp_tac (Q.SPECL [`n`, `s`, `s`]
    (Q.INST [`s0` |-> `s`, `C` |-> `ctx`] bypass_events_runs)) >>
  simp[] >> strip_tac >>
  `terminates (run_blocks n ctx f s) ==>
    frame_result_rel (run_blocks n ctx f s) (run_blocks n ctx g s)` by
    (`fn_bisim_fuel I f g` by metis_tac[scfg_bypass_bisim_o2] >>
     fs[fn_bisim_fuel_def]) >>
  mp_tac events_same_fuel_result >> simp[] >> metis_tac[]
QED

(* Use the same shape terms as the landed O2 collapse proof. *)
Overload scfg_event_static[local] =
  mk_abs (``f:ir_function``, fst (dest_imp (concl (SPEC_ALL scfg_o2_bisim_cleanup))))
Overload scfg_event_normal[local] =
  mk_abs (``f:ir_function``, first_hyp scfg_o2_normal_merge)
Overload scfg_event_pair[local] = Term `\f g.
  fn_bisim_fuel I f g /\
  !ctx n s. fn_entry_state f s ==> ^(same_fuel_events ``g:ir_function``)`

Triviality scfg_event_refl:
  scfg_event_pair f f
Proof
  simp[fn_bisim_fuel_I_refl] >> rpt strip_tac >>
  Cases_on `run_blocks n ctx f s` >> simp[]
QED

Triviality scfg_event_trans:
  scfg_event_pair f g /\ scfg_event_pair g h ==> scfg_event_pair f h
Proof
  strip_tac >> conj_tac >- metis_tac[fn_bisim_fuel_I_trans] >>
  rpt gen_tac >> strip_tac >>
  `fn_entry_state g s` by fs[fn_bisim_fuel_def, fn_entry_state_def] >>
  qpat_x_assum `!ctx n s. fn_entry_state f s ==> _`
    (qspecl_then [`ctx`,`n`,`s`] mp_tac) >> simp[] >> strip_tac >>
  qpat_x_assum `!ctx n s. fn_entry_state g s ==> _`
    (qspecl_then [`ctx`,`n`,`s`] mp_tac) >> simp[] >> strip_tac >>
  qexists_tac `extra ++ extra'` >> simp[APPEND_ASSOC] >>
  Cases_on `run_blocks n ctx f s` >> gvs[] >> metis_tac[]
QED

Triviality scfg_events_cleanup:
  scfg_event_static f ==>
  scfg_event_normal (fix_all_phis (remove_unreachable_blocks f)) /\
  scfg_event_pair f (fix_all_phis (remove_unreachable_blocks f))
Proof
  disch_tac >> mp_tac scfg_o2_bisim_cleanup >> impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (fn th => conj_tac >- ACCEPT_TAC (CONJUNCT1 th) >>
    assume_tac (CONJUNCT1 (CONJUNCT2 th))) >>
  conj_tac >- first_assum ACCEPT_TAC >> rpt strip_tac >>
  `wf_function f /\ fn_inst_wf f /\ simplify_cfg_fn_ok f` by
    fs[scfg_reachuses_inv_def, simplify_cfg_fn_ok_phi_safe] >>
  drule_all scfg_cleanup_entry_observation >> strip_tac >>
  qexists_tac `[]` >> simp[] >> Cases_on `run_blocks n ctx f s` >> simp[]
QED

Triviality scfg_events_merge:
  scfg_event_normal f /\ lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_merge_blocks f a b ==>
  scfg_event_normal (scfg_chain f a b) /\ scfg_event_pair f (scfg_chain f a b)
Proof
  disch_tac >> mp_tac scfg_o2_normal_merge >> impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (fn th => conj_tac >- ACCEPT_TAC (CONJUNCT1 th) >>
    assume_tac (CONJUNCT1 (CONJUNCT2 th))) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qpat_x_assum `scfg_event_normal f /\ _` strip_assume_tac >>
  `wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\ simplify_cfg_fn_ok f` by
    fs[scfg_reachuses_inv_def, simplify_cfg_fn_ok_phi_safe] >>
  `(LAST a.bb_instructions).inst_opcode <> DJMP` by
    (strip_tac >>
     `bb_succs a = [b.bb_label]` by fs[can_merge_blocks_def] >>
     `a.bb_instructions <> []` by (strip_tac >> fs[bb_succs_def]) >>
     `is_djmp_block f a.bb_label a` by simp[is_djmp_block_def] >>
     `2 <= LENGTH (bb_succs a)` by metis_tac[] >>
     pop_assum mp_tac >> simp[]) >>
  rpt strip_tac >>
  mp_tac scfg_djmp_chain_gas_events_same_fuel >> fs[fn_phi_labels_preds_def] >>
  disch_then match_mp_tac >> first_assum ACCEPT_TAC
QED

Triviality scfg_events_bypass:
  scfg_event_normal f /\ lookup_block a.bb_label f.fn_blocks = SOME a /\
  try_bypass f lm a succs = (g,lm',T) ==>
  scfg_event_normal g /\ scfg_event_pair f g
Proof
  disch_tac >> mp_tac scfg_o2_normal_bypass >> impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (fn th => conj_tac >- ACCEPT_TAC (CONJUNCT1 th) >>
    assume_tac (CONJUNCT1 (CONJUNCT2 th))) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qpat_x_assum `scfg_event_normal f /\ _` strip_assume_tac >>
  drule try_bypass_phi_choice >> strip_tac >>
  `wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\ simplify_cfg_fn_ok f` by
    fs[scfg_reachuses_inv_def, simplify_cfg_fn_ok_phi_safe] >>
  `(LAST a.bb_instructions).inst_opcode <> DJMP` by
    (strip_tac >>
     `a.bb_instructions <> []` by
       (strip_tac >> fs[can_bypass_jump_def, num_succs_def, bb_succs_def]) >>
     `is_djmp_block f a.bb_label a` by simp[is_djmp_block_def] >>
     mp_tac scfg_bypass_avoids_djmp >> asm_rewrite_tac[] >> simp[]) >>
  `(LAST b.bb_instructions).inst_opcode <> DJMP` by
    (strip_tac >>
     `LENGTH (bb_succs b) = 1` by fs[can_bypass_jump_def, num_succs_def] >>
     `b.bb_instructions <> []` by (strip_tac >> fs[bb_succs_def]) >>
     `is_djmp_block f b.bb_label b` by simp[is_djmp_block_def] >>
     `2 <= LENGTH (bb_succs b)` by metis_tac[] >> decide_tac) >>
  rpt strip_tac >>
  mp_tac scfg_djmp_bypass_gas_events_same_fuel >> simp[] >> metis_tac[]
QED

Triviality scfg_events_collapse:
  scfg_event_normal f ==>
  scfg_event_normal (FST (collapse_dfs f lm vis lbl)) /\
  scfg_event_pair f (FST (collapse_dfs f lm vis lbl))
Proof
  mp_tac (BETA_RULE (Q.SPEC `\g. scfg_event_normal g /\ scfg_event_pair f g`
    collapse_property_joint)) >>
  impl_tac
  >- (conj_tac
      >- (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
          pure_rewrite_tac[GSYM scfg_chain_def] >>
          drule_all scfg_events_merge >>
          disch_then (fn th => conj_tac >- ACCEPT_TAC (CONJUNCT1 th) >>
            assume_tac (CONJUNCT2 th)) >>
          irule scfg_event_trans >> qexists_tac `func` >> asm_rewrite_tac[]) >>
      rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
      drule_all scfg_events_bypass >>
      disch_then (fn th => conj_tac >- ACCEPT_TAC (CONJUNCT1 th) >>
        assume_tac (CONJUNCT2 th)) >>
      irule scfg_event_trans >> qexists_tac `func` >> asm_rewrite_tac[]) >>
  disch_then (qspecl_then [`f`, `lm`, `vis`, `lbl`]
    (fn th => disch_tac >> MATCH_MP_TAC th) o CONJUNCT1) >>
  conj_tac >- first_assum ACCEPT_TAC >> MATCH_ACCEPT_TAC scfg_event_refl
QED

Triviality scfg_events_round:
  scfg_event_static f ==>
  scfg_event_static (FST (simplify_cfg_round_with_labels f)) /\
  scfg_event_pair f (FST (simplify_cfg_round_with_labels f))
Proof
  disch_tac >> qabbrev_tac `pre = fix_all_phis (remove_unreachable_blocks f)` >>
  SUBGOAL_THEN (Term `scfg_event_normal pre /\ scfg_event_pair f pre`)
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)
  >- (qunabbrev_tac `pre` >> match_mp_tac scfg_events_cleanup >> first_assum ACCEPT_TAC) >>
  `wf_function f` by fs[scfg_reachuses_inv_def] >>
  `?entry. fn_entry_label f = SOME entry` by
    (Cases_on `f.fn_blocks` >> fs[wf_function_def, fn_has_entry_def, fn_entry_label_def, entry_block_def]) >>
  pop_assum strip_assume_tac >>
  Cases_on `collapse_dfs pre [] [] entry` >> PairCases_on `r` >>
  rename1 `collapse_dfs pre [] [] entry = (post,lm,vis)` >>
  SUBGOAL_THEN (Term `scfg_event_normal post /\ scfg_event_pair pre post`)
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)
  >- (mp_tac (Q.INST [`f` |-> `pre`, `lm` |-> `[]`, `vis` |-> `[]`, `lbl` |-> `entry`]
       scfg_events_collapse) >> impl_tac >- first_assum ACCEPT_TAC >>
      qpat_assum `collapse_dfs pre [] [] entry = _`
        (fn th => pure_rewrite_tac[th, pairTheory.FST]) >>
      disch_then ACCEPT_TAC) >>
  `ALL_DISTINCT (fn_labels pre)` by fs[scfg_reachuses_inv_def, wf_function_def] >>
  `EVERY (\p. ~MEM (FST p) (fn_labels post)) lm` by
    metis_tac[simplifyCfgWfssaTheory.collapse_dfs_sources_absent] >>
  `!l. MEM l (fn_labels post) ==> ~MEM l (MAP FST lm)` by
    (fs[EVERY_MEM, MEM_MAP] >> metis_tac[]) >>
  `subst_block_labels_fn lm post = post` by
    (irule subst_block_labels_fn_inactive >> fs[scfg_reachuses_inv_def]) >>
  `FST (simplify_cfg_round_with_labels f) = fix_all_phis (remove_unreachable_blocks post)` by
    (pure_rewrite_tac[simplify_cfg_round_with_labels_def] >>
     qpat_assum `Abbrev (pre = _)`
       (fn th => simp[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)])) >>
  pop_assum SUBST1_TAC >>
  SUBGOAL_THEN (Term `scfg_event_normal (fix_all_phis (remove_unreachable_blocks post)) /\
   scfg_event_pair post (fix_all_phis (remove_unreachable_blocks post))`)
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)
  >- (match_mp_tac scfg_events_cleanup >>
      qpat_assum `scfg_event_normal post` (ACCEPT_TAC o CONJUNCT1)) >>
  conj_tac >- qpat_assum `scfg_event_normal (fix_all_phis _)` (ACCEPT_TAC o CONJUNCT1) >>
  `scfg_event_pair f post` by
    (irule scfg_event_trans >> qexists_tac `pre` >> asm_rewrite_tac[]) >>
  irule scfg_event_trans >> qexists_tac `post` >> asm_rewrite_tac[]
QED

Triviality scfg_events_iter:
  !k f. scfg_event_static f ==> scfg_event_pair f (FST (simplify_cfg_iter_with_labels k f))
Proof
  Induct >- (gen_tac >> disch_tac >>
    pure_rewrite_tac[simplify_cfg_iter_with_labels_def, pairTheory.FST] >>
    MATCH_ACCEPT_TAC scfg_event_refl) >>
  gen_tac >> disch_tac >>
  Cases_on `simplify_cfg_round_with_labels f` >>
  rename1 `simplify_cfg_round_with_labels f = (mid,lm)` >>
  Cases_on `mid.fn_blocks = f.fn_blocks`
  >- (`FST (simplify_cfg_iter_with_labels (SUC k) f) = f` by
        simp[simplify_cfg_iter_with_labels_def] >>
      pop_assum SUBST1_TAC >> MATCH_ACCEPT_TAC scfg_event_refl) >>
  SUBGOAL_THEN (Term `scfg_event_static mid /\ scfg_event_pair f mid`)
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)
  >- (mp_tac scfg_events_round >> impl_tac >- first_assum ACCEPT_TAC >>
      qpat_assum `simplify_cfg_round_with_labels f = _`
        (fn th => pure_rewrite_tac[th, pairTheory.FST]) >>
      disch_then ACCEPT_TAC) >>
  `scfg_event_pair mid (FST (simplify_cfg_iter_with_labels k mid))` by
    (first_x_assum (qspec_then `mid` match_mp_tac) >> first_assum ACCEPT_TAC) >>
  `FST (simplify_cfg_iter_with_labels (SUC k) f) =
    FST (simplify_cfg_iter_with_labels k mid)` by
    (Cases_on `simplify_cfg_iter_with_labels k mid` >> simp[simplify_cfg_iter_with_labels_def]) >>
  pop_assum SUBST1_TAC >> irule scfg_event_trans >>
  qexists_tac `mid` >> asm_rewrite_tac[]
QED

(* On the hypotheses of simplify_cfg_djmp_bisim_o2. *)
Theorem scfg_fn_gas_events_same_fuel:
  wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\
  simplify_cfg_fn_ok f /\ EVERY o2_label_positions_ok (fn_insts f) /\
  scfg_djmp_inv local f /\ fn_entry_state f s ==>
  ^(same_fuel_events ``simplify_cfg_fn f``)
Proof
  strip_tac >>
  `scfg_reachuses_inv f` by
    simp[scfg_reachuses_inv_def, GSYM simplify_cfg_fn_ok_phi_safe,
         o2_label_positions_ok_jnz_condition_ok] >>
  SUBGOAL_THEN (Term `scfg_event_static f`) ASSUME_TAC
  >- (conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
      mp_tac scfg_djmp_inv_table_protection >> impl_tac >- first_assum ACCEPT_TAC >>
      disch_then ACCEPT_TAC) >>
  mp_tac (Q.SPECL [`LENGTH f.fn_blocks`, `f`] scfg_events_iter) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`ctx`,`n`,`s`] mp_tac o CONJUNCT2) >>
  simp[simplify_cfg_fn_def, simplify_cfg_fn_with_labels_def]
QED
