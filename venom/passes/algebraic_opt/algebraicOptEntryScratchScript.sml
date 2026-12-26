(*
 * Scratch: AlgebraicOptimization from a function entry.  The gas-event texts
 * ride the fold invariant of algebraicOptFoldStepScratch.
 *
 * Readers: ao_stage_prefix (o2WholeContextSimScratch), at positions 5 and 16, and
 * mid_ao48_fixed_filling (o2StretchStageFold), at position 48.
 *)
Theory algebraicOptEntryScratch
Ancestors
  algebraicOptDefs o2UnitShapeDefs o1PassLift gasEvents stateEquiv irSupply
  venomFnScheduleRunner venomExecSemantics venomWf venomInst venomState
  algebraicOptCmpBlockProofs algebraicOptCmpChunkProofs algebraicOptMainCallProofs
  algebraicOptCmpRunProofs algebraicOptCmpCallProofs algebraicOptCmpCoherenceProofs
  algebraicOptCmpScanProofs algebraicOptCmpSimulationProofs algebraicOptCmpLayoutProofs
  passSharedDefs unitShapeDefs algebraicOptShapeProofs
  algebraicOptMainScalarProofs algebraicOptMainStepProofs algebraicOptTraceProofs
  algebraicOptReachabilityProofs algebraicOptMainLayoutProofs algebraicOptMainShapeProofs
  algebraicOptMainBlockProofs algebraicOptMainEntryProofs algebraicOptMainRunProofs
  venomInstructionLookup stateFrame passTransform passTransformProofs
  algebraicOptRelationProofs venomExecProofs algebraicOptOffsetProofs
  algebraicOptComposeProofs algebraicOptFoldStepScratch
  list rich_list pred_set alist

Triviality ao_call_event_prefix:
  inst.inst_opcode = INVOKE /\ other.inst_opcode = INVOKE /\
  (!name ops callee args cs.
    decode_invoke inst = SOME (name,ops) /\
    lookup_function name ctx.ctx_functions = SOME callee /\
    eval_operands ops s = SOME args /\ setup_callee callee args s = SOME cs ==>
    ?ops'. decode_invoke other = SOME (name,ops') /\
           eval_operands ops' t = SOME args /\ setup_callee callee args t = SOME cs) ==>
  IS_PREFIX (gas_events_step k ctx owner other t)
            (gas_events_step k ctx owner inst s) /\
  ((!e. step_inst k ctx inst s <> Error e) ==>
   gas_events_step k ctx owner other t = gas_events_step k ctx owner inst s)
Proof
  strip_tac >> simp[gas_events_step_def] >>
  Cases_on `decode_invoke inst` >> simp[] >- simp[Once step_inst_def] >>
  rename1 `decode_invoke inst = SOME decoded` >> PairCases_on `decoded` >>
  Cases_on `lookup_function decoded0 ctx.ctx_functions` >> simp[] >- simp[Once step_inst_def] >>
  rename1 `lookup_function decoded0 ctx.ctx_functions = SOME callee` >>
  Cases_on `eval_operands decoded1 s` >> simp[] >- simp[Once step_inst_def] >>
  rename1 `eval_operands decoded1 s = SOME args` >>
  Cases_on `setup_callee callee args s` >> simp[] >- simp[Once step_inst_def] >>
  rename1 `setup_callee callee args s = SOME cs` >>
  first_x_assum (qspecl_then [`decoded0`, `decoded1`, `callee`, `args`, `cs`] mp_tac) >>
  simp[] >> strip_tac >> simp[]
QED

Triviality ao_quiet_chunk_events:
  !chunk bb s rest.
    DROP s.vs_inst_idx bb.bb_instructions = chunk ++ rest /\
    EVERY (\i. ~is_terminator i.inst_opcode /\
                i.inst_opcode <> GAS /\ i.inst_opcode <> INVOKE) chunk ==>
    gas_events_block k ctx owner bb s =
      case ao_cmp_exec_chunk k ctx chunk s of
        OK u => gas_events_block k ctx owner bb u
      | _ => []
Proof
  Induct >> simp[ao_cmp_exec_chunk_def] >>
  rpt gen_tac >> strip_tac >>
  drule get_instruction_drop >> strip_tac >>
  simp[Once gas_events_block_def, gas_events_step_def] >>
  Cases_on `step_inst k ctx h s` >> simp[] >>
  first_x_assum irule >> simp[]
QED

Triviality ao_block_event_prefix:
  (!i xs s t. R (i::xs) s t /\
     DROP s.vs_inst_idx bb.bb_instructions = i::xs ==>
    ?extra. gas_events_block k ctx owner bb' t =
              gas_events_step k ctx owner i s ++ extra /\
      case step_inst k ctx i s of
        OK u =>
          if is_terminator i.inst_opcode then extra = []
          else ?v. R xs (u with vs_inst_idx := SUC s.vs_inst_idx) v /\
                   extra = gas_events_block k ctx owner bb' v
      | Error _ => T
      | _ => extra = []) ==>
  !xs s t. DROP s.vs_inst_idx bb.bb_instructions = xs /\ R xs s t ==>
    ?extra. gas_events_block k ctx owner bb' t =
              gas_events_block k ctx owner bb s ++ extra /\
            ((!e. exec_block k ctx bb s <> Error e) ==> extra = [])
Proof
  strip_tac >> Induct >> rpt gen_tac >> strip_tac
  >- (`get_instruction bb s.vs_inst_idx = NONE` by
        fs[get_instruction_def, DROP_EQ_NIL] >>
      `gas_events_block k ctx owner bb s = []` by
        simp[Once gas_events_block_def] >>
      simp[Once exec_block_def]) >>
  drule get_instruction_drop >> strip_tac >>
  first_x_assum drule_all >> strip_tac >>
  qpat_x_assum `gas_events_block _ _ _ bb' t = _` SUBST1_TAC >>
  drule_then (fn th => once_rewrite_tac[th]) gas_events_block_at >>
  once_rewrite_tac[exec_block_def] >> simp[] >>
  Cases_on `step_inst k ctx h s` >> gvs[] >>
  Cases_on `is_terminator h.inst_opcode` >> gvs[] >>
  first_x_assum drule_all >> strip_tac >>
  qexists_tac `extra` >> simp[APPEND_ASSOC]
QED

Triviality ao_run_event_prefix:
  fn'.fn_name = fn.fn_name /\
  (!k s t bb p. R (SUC k) s t /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    eval_phis s bb.bb_instructions = OK p ==>
    ?bb' q extra.
      lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
      eval_phis t bb'.bb_instructions = OK q /\
      gas_events_block k ctx fn'.fn_name bb'
        (q with vs_inst_idx := phi_prefix_length bb'.bb_instructions) =
      gas_events_block k ctx fn.fn_name bb
        (p with vs_inst_idx := phi_prefix_length bb.bb_instructions) ++ extra /\
      case run_block k ctx bb s of
        OK u => ?v. run_block k ctx bb' t = OK v /\
                    u.vs_halted = v.vs_halted /\ R k u v /\ extra = []
      | IntRet _ _ => ?ir v. run_block k ctx bb' t = IntRet ir v /\ extra = []
      | Halt _ => ?v. run_block k ctx bb' t = Halt v /\ extra = []
      | _ => T) ==>
  !k s t. R k s t ==>
    ?extra.
      gas_events_blocks k ctx fn' t = gas_events_blocks k ctx fn s ++ extra /\
      ((?ir u. run_blocks k ctx fn s = IntRet ir u) \/
       (?u. run_blocks k ctx fn s = Halt u) ==> extra = [])
Proof
  strip_tac >> Induct >- (once_rewrite_tac[gas_events_blocks_def] >> simp[]) >>
  rpt strip_tac >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks`
  >- (`gas_events_blocks (SUC k) ctx fn s = []` by simp[Once gas_events_blocks_def] >>
      simp[run_blocks_unfold]) >>
  rename1 `lookup_block _ _ = SOME bb` >>
  qspecl_then [`s`, `bb.bb_instructions`] strip_assume_tac eval_phis_ok_or_error_defs
  >- suspend "ready" >>
  `gas_events_blocks (SUC k) ctx fn s = []` by simp[Once gas_events_blocks_def] >>
  simp[run_blocks_unfold, run_block_def]
QED

Resume ao_run_event_prefix[ready]:
  qpat_assum `!k s t bb p. _` drule_all >> strip_tac >>
  `exec_block k ctx bb
       (s' with vs_inst_idx := phi_prefix_length bb.bb_instructions) = run_block k ctx bb s /\
   exec_block k ctx bb'
       (q with vs_inst_idx := phi_prefix_length bb'.bb_instructions) = run_block k ctx bb' t` by
    simp[run_block_def] >>
  once_rewrite_tac[gas_events_blocks_def] >>
  simp[run_blocks_unfold] >>
  Cases_on `run_block k ctx bb s` >> gvs[APPEND_ASSOC] >>
  Cases_on `v.vs_halted` >> gvs[] >>
  first_x_assum drule_all >> strip_tac >>
  qexists_tac `extra` >> simp[]
QED

Finalise ao_run_event_prefix

Triviality ao_chunk_event_boundary:
  DROP t.vs_inst_idx bb'.bb_instructions = chunk ++ rest /\
  ((chunk = [j] /\ is_terminator j.inst_opcode = is_terminator i.inst_opcode /\
    IS_PREFIX (gas_events_step k ctx owner j t) (gas_events_step k ctx owner i s) /\
    ((!e. step_inst k ctx i s <> Error e) ==>
     gas_events_step k ctx owner j t = gas_events_step k ctx owner i s)) \/
   (~is_terminator i.inst_opcode /\ gas_events_step k ctx owner i s = [] /\
    EVERY (\j. ~is_terminator j.inst_opcode /\
                j.inst_opcode <> GAS /\ j.inst_opcode <> INVOKE) chunk)) /\
  ((?e. step_inst k ctx i s = Error e) \/
   lift_result R (execution_equiv UNIV) (execution_equiv UNIV)
     (step_inst k ctx i s)
     (if is_terminator i.inst_opcode then step_inst k ctx j t
      else ao_cmp_exec_chunk k ctx chunk t)) ==>
  ?extra. gas_events_block k ctx owner bb' t = gas_events_step k ctx owner i s ++ extra /\
    case step_inst k ctx i s of
      OK u => if is_terminator i.inst_opcode then extra = [] else
        ?v. R u v /\ v.vs_inst_idx = t.vs_inst_idx + LENGTH chunk /\
            extra = gas_events_block k ctx owner bb' v
    | Error _ => T
    | _ => extra = []
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `_ \/ (~is_terminator _ /\ _)` strip_assume_tac
  >- (gvs[] >> drule get_instruction_drop >> strip_tac >>
      drule_then (fn th => once_rewrite_tac[th]) gas_events_block_at >>
      qpat_x_assum `IS_PREFIX _ _` (strip_assume_tac o REWRITE_RULE [IS_PREFIX_APPEND]) >>
      Cases_on `is_terminator i.inst_opcode` >>
      Cases_on `step_inst k ctx i s` >>
      Cases_on `step_inst k ctx j t` >> gvs[ao_cmp_exec_chunk_single, lift_result_def] >>
      simp[GSYM arithmeticTheory.ADD1] >>
      simp[APPEND_ASSOC] >>
      qexists_tac `v' with vs_inst_idx := SUC t.vs_inst_idx` >> simp[]) >>
  `gas_events_block k ctx owner bb' t =
    case ao_cmp_exec_chunk k ctx chunk t of OK v => gas_events_block k ctx owner bb' v
      | _ => []` by (irule ao_quiet_chunk_events >> metis_tac[]) >>
  Cases_on `step_inst k ctx i s` >>
  Cases_on `ao_cmp_exec_chunk k ctx chunk t` >>
  gvs[lift_result_def] >> drule ao_cmp_exec_chunk_index >>
  strip_tac >> qexists_tac `v'` >> simp[arithmeticTheory.ADD_COMM]
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `ALOOKUP fs inst.inst_id`
  >- (Cases_on `MEM inst.inst_id rs`
      >- (drule_all ao_cmp_remove_lookup_cert >> strip_tac >>
          drule_all ao_cmp_remove_apply >> strip_tac >> simp[]) >>
      Cases_on `ALOOKUP ns inst.inst_id` >> gvs[] >>
      PairCases_on `x` >> drule_all ao_cmp_insert_apply >> strip_tac >> simp[]) >>
  rename1 `ALOOKUP fs inst.inst_id = SOME action` >>
  PairCases_on `action` >> drule_all ao_cmp_producer_apply >>
  disch_then (qspec_then `ns` strip_assume_tac) >>
  gvs[ao_cmp_flip_cert_def, ao_cmp_source_def, is_comparator_def,
      passSharedDefsTheory.flip_comparison_opcode_def]
QED
*)
(* One visit's flip.  insts is what the visit put, fn the function whose uses
   the scan reads, inst an instruction the flip is applied to: one of insts, or
   one the visit did not touch. *)
Triviality ao_cmp_selected_quiet:
  ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts fn)) /\
  EVERY (\i. i.inst_opcode <> GAS /\ i.inst_opcode <> INVOKE) insts /\
  ao_cmp_flip_scan (dfg_build_function fn) insts = (fs,rs,ins) /\
  ao_name_inserts_supply supply ins = (ns,supply') /\ ir_supply_inst_ok supply /\
  (MEM inst insts \/
   MEM inst (fn_insts fn) /\
   ~MEM inst.inst_id (MAP (\i. i.inst_id) insts)) /\
  (ALOOKUP fs inst.inst_id <> NONE \/ MEM inst.inst_id rs \/
   ALOOKUP ns inst.inst_id <> NONE) ==>
  inst.inst_opcode <> GAS /\ inst.inst_opcode <> INVOKE /\
  EVERY (\i. i.inst_opcode <> GAS /\ i.inst_opcode <> INVOKE)
    (ao_cmp_flip_apply_inst fs rs ns inst)
Proof
  cheat
QED

(* TO DELETE - nothing cites it once the comparators are flipped by the visits.
Triviality ao_cmp_unchanged_step_events:
  ao_cmp_state_rel ignored flipped s t /\
  DISJOINT (set (operand_vars inst.inst_operands)) flipped /\
  DISJOINT (set (inst_ir_vars inst)) ignored ==>
  gas_events_step k ctx owner inst s = gas_events_step k ctx owner inst t
Proof
  strip_tac >>
  `!f a. setup_callee f a s = setup_callee f a t` by
    (rpt gen_tac >> irule ao_cmp_setup_callee >> metis_tac[]) >>
  simp[gas_events_step_def] >>
  Cases_on `decode_invoke inst` >> simp[] >> PairCases_on `x` >> simp[] >>
  `eval_operands x1 s = eval_operands x1 t` suffices_by
    (strip_tac >> simp[]) >>
  irule eval_operands_agree >> rpt strip_tac >>
  `MEM op inst.inst_operands` by
    (qpat_x_assum `decode_invoke inst = _` mp_tac >>
     Cases_on `inst.inst_operands` >> simp[decode_invoke_def] >>
     Cases_on `h` >> simp[]) >>
  irule ao_cmp_state_rel_operand >> qexistsl_tac [`flipped`, `ignored`] >>
  gvs[DISJOINT_ALT, inst_ir_vars_def, inst_uses_def,
      passSharedDefsTheory.MEM_operand_vars_eq_Var] >> metis_tac[]
QED
*)

(* TO DELETE - nothing cites it once the comparators are flipped by the visits.
Triviality ao_cmp_block_events:
  ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts fn)) /\
  ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn))) /\
  ao_cmp_flip_scan (dfg_build_function fn) (fn_insts fn) = (fs,rs,ins) /\
  ao_name_inserts_supply supply ins = (ns,supply') /\
  ir_supply_inst_ok supply /\ ir_supply_covers_fn supply fn /\
  ignored = set supply'.irs_used_vars DIFF set supply.irs_used_vars /\
  flipped = ao_cmp_flipped (dfg_build_function fn) (fn_insts fn) fs /\
  (!i. MEM i bb.bb_instructions ==> MEM i (fn_insts fn) /\
    ((i.inst_opcode = ISZERO \/ i.inst_opcode = ASSERT) ==> LENGTH i.inst_operands = 1)) /\
  DROP t.vs_inst_idx bb'.bb_instructions =
    FLAT (MAP (ao_cmp_flip_apply_inst fs rs ns) (DROP s.vs_inst_idx bb.bb_instructions)) /\
  ao_cmp_state_rel ignored flipped s t /\
  s.vs_current_bb = t.vs_current_bb /\ s.vs_prev_bb = t.vs_prev_bb ==>
  ?extra. gas_events_block k ctx owner bb' t =
            gas_events_block k ctx owner bb s ++ extra /\
          ((!e. exec_block k ctx bb s <> Error e) ==> extra = [])
Proof
  strip_tac >> irule ao_block_event_prefix >>
  qexistsl_tac [`\xs s t. DROP t.vs_inst_idx bb'.bb_instructions =
      FLAT (MAP (ao_cmp_flip_apply_inst fs rs ns) xs) /\
      ao_cmp_state_rel ignored flipped s t /\
      s.vs_current_bb = t.vs_current_bb /\ s.vs_prev_bb = t.vs_prev_bb`,
    `DROP s.vs_inst_idx bb.bb_instructions`] >>
  (reverse conj_tac >- gvs[]) >>
  simp_tac bool_ss [] >> rpt gen_tac >> strip_tac >>
  rename1 `DROP s1.vs_inst_idx bb.bb_instructions = i::tail` >>
  rename1 `DROP t1.vs_inst_idx bb'.bb_instructions = _` >>
  `MEM i (fn_insts fn) /\
   ((i.inst_opcode = ISZERO \/ i.inst_opcode = ASSERT) ==> LENGTH i.inst_operands = 1)` by
    (first_x_assum irule >> metis_tac[MEM_DROP_IMP, MEM]) >>
  drule_all ao_cmp_instruction_boundary >>
  disch_then (qspecl_then [`k`, `ctx`] assume_tac) >>
  qabbrev_tac `chunk = ao_cmp_flip_apply_inst fs rs ns i` >>
  `?extra. gas_events_block k ctx owner bb' t1 =
      gas_events_step k ctx owner i s1 ++ extra /\
    case step_inst k ctx i s1 of
      OK u => if is_terminator i.inst_opcode then extra = [] else
        ?v. ao_cmp_state_rel ignored flipped u v /\
            u.vs_current_bb = v.vs_current_bb /\ u.vs_prev_bb = v.vs_prev_bb /\
            v.vs_inst_idx = t1.vs_inst_idx + LENGTH chunk /\
            extra = gas_events_block k ctx owner bb' v
    | Error _ => T
    | _ => extra = []` by suspend "boundary" >>
  qexists_tac `extra` >> simp[] >>
  Cases_on `step_inst k ctx i s1` >> Cases_on `is_terminator i.inst_opcode` >> gvs[] >>
  qexists_tac `v'` >> simp[ao_cmp_state_rel_indices] >>
  qpat_x_assum `DROP t1.vs_inst_idx _ = _` (mp_tac o Q.AP_TERM `DROP (LENGTH chunk)`) >>
  simp[DROP_DROP_T, DROP_APPEND, arithmeticTheory.ADD_COMM] >>
  qpat_assum `ao_cmp_state_rel _ _ v v'` mp_tac >>
  simp_tac (srw_ss()) [ao_cmp_state_rel_def, execution_frame_updates, lookup_var_def] >>
  disch_then (fn th => strip_tac >> ACCEPT_TAC (CONJUNCT2 th))
QED

Resume ao_cmp_block_events[boundary]:
  irule (REWRITE_RULE [GSYM CONJ_ASSOC] (BETA_RULE (Q.INST [`R` |->
    `\u v. ao_cmp_state_rel ignored flipped u v /\
      u.vs_current_bb = v.vs_current_bb /\ u.vs_prev_bb = v.vs_prev_bb`]
    ao_chunk_event_boundary))) >>
  unabbrev_all_tac >> conj_tac
  >- (qexists_tac `FLAT (MAP (ao_cmp_flip_apply_inst fs rs ns) tail)` >> gvs[]) >>
  qexists_tac `i` >> simp[] >>
  Cases_on `ALOOKUP fs i.inst_id <> NONE \/ MEM i.inst_id rs \/ ALOOKUP ns i.inst_id <> NONE`
  >- (drule_all ao_cmp_selected_quiet >> strip_tac >>
      drule_all ao_cmp_selected_chunk_shape >> strip_tac >>
      simp[gas_events_step_def, EVERY_CONJ]) >>
  gvs[] >>
  `ao_cmp_flip_apply_inst fs rs ns i = [i]` by simp[ao_cmp_untouched_apply] >>
  `DISJOINT (set (operand_vars i.inst_operands))
    (ao_cmp_flipped (dfg_build_function fn) (fn_insts fn) fs)` by
    (drule_all ao_cmp_untouched_vars >> simp[]) >>
  `DISJOINT (set (inst_ir_vars i))
    (set supply'.irs_used_vars DIFF set supply.irs_used_vars)` by
    (irule ao_cmp_ignored_inst_vars >> metis_tac[]) >>
  drule_all ao_cmp_unchanged_step_events >> simp[]
QED

Finalise ao_cmp_block_events
*)

(* TO DELETE - nothing cites it once the comparators are flipped by the visits.
Triviality ao_cmp_expanded_events:
  ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts fn)) /\
  ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn))) /\
  ao_cmp_flip_scan (dfg_build_function fn) (fn_insts fn) = (fs,rs,ins) /\
  ao_name_inserts_supply supply ins = (ns,supply') /\
  ir_supply_inst_ok supply /\ ir_supply_covers_fn supply fn /\
  ignored = set supply'.irs_used_vars DIFF set supply.irs_used_vars /\
  flipped = ao_cmp_flipped (dfg_build_function fn) (fn_insts fn) fs /\
  (!i. MEM i (fn_insts fn) /\ (i.inst_opcode = ISZERO \/ i.inst_opcode = ASSERT) ==>
    LENGTH i.inst_operands = 1) /\
  fn' = ao_cmp_flip_apply_fn fs rs ns fn /\
  ao_cmp_state_rel ignored flipped s t /\
  s.vs_current_bb = t.vs_current_bb /\ s.vs_prev_bb = t.vs_prev_bb ==>
  ?extra. gas_events_blocks fuel ctx fn' t = gas_events_blocks fuel ctx fn s ++ extra /\
    ((?ir u. run_blocks fuel ctx fn s = IntRet ir u) \/
     (?u. run_blocks fuel ctx fn s = Halt u) ==> extra = [])
Proof
  strip_tac >> irule ao_run_event_prefix >> conj_tac
  >- gvs[ao_cmp_flip_apply_fn_def] >>
  qexists_tac `\k s t. ao_cmp_state_rel ignored flipped s t /\
    s.vs_current_bb = t.vs_current_bb /\ s.vs_prev_bb = t.vs_prev_bb` >>
  (reverse conj_tac >- gvs[]) >>
  simp_tac bool_ss [] >> rpt gen_tac >> strip_tac >>
  rename1 `lookup_block u.vs_current_bb fn.fn_blocks = SOME bb` >>
  rename1 `ao_cmp_state_rel ignored flipped u v` >>
  rename1 `eval_phis u bb.bb_instructions = OK p` >>
  qabbrev_tac `C = ao_cmp_flip_apply_inst fs rs ns` >>
  qabbrev_tac `bb1 = bb with bb_instructions := FLAT (MAP C bb.bb_instructions)` >>
  `lookup_block v.vs_current_bb fn'.fn_blocks = SOME bb1` by
    gvs[ao_cmp_lookup_apply_fn, Abbr `bb1`, Abbr `C`] >>
  `!i. MEM i bb.bb_instructions ==> MEM i (fn_insts fn)` by
    (simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[venomExecPropsTheory.lookup_block_MEM]) >>
  `phi_prefix_length bb1.bb_instructions = phi_prefix_length bb.bb_instructions /\
   ?q. eval_phis v bb1.bb_instructions = OK q /\
    ao_cmp_state_rel ignored flipped (p with vs_inst_idx := phi_prefix_length bb.bb_instructions)
      (q with vs_inst_idx := phi_prefix_length bb1.bb_instructions) /\
    p.vs_prev_bb = q.vs_prev_bb /\ p.vs_current_bb = q.vs_current_bb` by suspend "phi" >>
  `FLAT (MAP C (TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions)) =
     TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions /\
   phi_prefix_length bb.bb_instructions <= LENGTH bb.bb_instructions` by
    (irule ao_cmp_expand_take_phis >> rpt strip_tac >>
     unabbrev_all_tac >> irule ao_cmp_phi_chunk >> metis_tac[]) >>
  `DROP (phi_prefix_length bb1.bb_instructions) bb1.bb_instructions =
    FLAT (MAP C (DROP (phi_prefix_length bb.bb_instructions) bb.bb_instructions))` by
    (qspec_then `C` mp_tac (MATCH_MP ao_cmp_expand_drop
       (ASSUME ``phi_prefix_length bb.bb_instructions <= LENGTH bb.bb_instructions``)) >>
     simp[Abbr `bb1`]) >>
  `?extra. gas_events_block k ctx fn.fn_name bb1
     (q with vs_inst_idx := phi_prefix_length bb1.bb_instructions) =
     gas_events_block k ctx fn.fn_name bb
     (p with vs_inst_idx := phi_prefix_length bb.bb_instructions) ++ extra /\
    ((!e. run_block k ctx bb u <> Error e) ==> extra = [])` by suspend "events" >>
  qexistsl_tac [`bb1`, `q`, `extra`] >>
  `fn'.fn_name = fn.fn_name` by gvs[ao_cmp_flip_apply_fn_def] >> simp[] >>
  qspecl_then [`fn`, `fs`, `rs`, `ins`, `supply`, `ns`, `supply'`, `bb`, `bb1`,
    `ignored`, `flipped`, `k`, `ctx`, `u`, `v`] mp_tac ao_cmp_run_block_expanded >>
  impl_tac >- (simp[Abbr `bb1`, Abbr `C`] >> metis_tac[]) >>
  Cases_on `run_block k ctx bb u` >> Cases_on `run_block k ctx bb1 v` >>
  gvs[lift_result_def] >> fs[ao_cmp_state_rel_def, execution_frame_def]
QED

Resume ao_cmp_expanded_events[phi]:
  qspecl_then [`fn`, `supply`, `supply'`, `fs`, `rs`, `ins`, `ns`,
    `bb.bb_instructions`, `bb1.bb_instructions`, `ignored`, `flipped`, `u`, `v`]
    mp_tac ao_cmp_expanded_phi_entry >>
  simp[Abbr `bb1`, Abbr `C`] >> strip_tac >> metis_tac[]
QED

Resume ao_cmp_expanded_events[events]:
  simp[run_block_def] >> irule ao_cmp_block_events >> simp[] >>
  qexistsl_tac [`fn`, `fs`, `ins`, `ns`, `rs`, `supply`, `supply'`] >>
  simp[] >> metis_tac[markerTheory.Abbrev_def]
QED

Finalise ao_cmp_expanded_events
*)

(* TO DELETE - nothing cites it once the comparators are flipped by the visits.
Triviality ao_cmp_supply_events:
  ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts fn)) /\
  ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn))) /\
  ao_cmp_flip_scan (dfg_build_function fn) (fn_insts fn) = (fs,rs,ins) /\
  ir_supply_inst_ok supply /\ ir_supply_covers_fn supply fn /\
  (!i. MEM i (fn_insts fn) /\ (i.inst_opcode = ISZERO \/ i.inst_opcode = ASSERT) ==>
    LENGTH i.inst_operands = 1) /\
  (!v. v IN ao_cmp_flipped (dfg_build_function fn) (fn_insts fn) fs ==>
    lookup_var v s = NONE) /\
  ao_cmp_flip_function_supply (dfg_build_function fn) supply fn = (fn',supply') ==>
  ?extra. gas_events_blocks fuel ctx fn' s = gas_events_blocks fuel ctx fn s ++ extra /\
    ((?ir u. run_blocks fuel ctx fn s = IntRet ir u) \/
     (?u. run_blocks fuel ctx fn s = Halt u) ==> extra = [])
Proof
  strip_tac >> qpat_x_assum `ao_cmp_flip_function_supply _ _ _ = _` mp_tac >>
  simp[ao_cmp_flip_function_supply_def] >>
  Cases_on `NULL fs` >- simp[] >>
  Cases_on `ao_name_inserts_supply supply ins` >>
  rename1 `ao_name_inserts_supply supply ins = (ns,supply1)` >>
  strip_tac >> irule ao_cmp_expanded_events >> simp[] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`ns`, `supply`, `supply1`] >>
  gvs[] >> irule ao_cmp_state_rel_initial >> simp[]
QED
*)

Triviality ao_main_comparator_quiet:
  inst.inst_opcode <> GAS /\ inst.inst_opcode <> INVOKE ==>
  EVERY (\i. i.inst_opcode <> GAS /\ i.inst_opcode <> INVOKE)
    (ao_opt_comparator dfg ra lbl idx fr inst)
Proof
  strip_tac >>
  qabbrev_tac `result = ao_opt_cmp_range ra lbl idx inst
    (inst.inst_opcode = GT \/ inst.inst_opcode = SGT)
    (inst.inst_opcode = SGT \/ inst.inst_opcode = SLT)` >>
  Cases_on `inst.inst_operands` >> simp[ao_opt_comparator_def] >>
  Cases_on `t` >> simp[ao_opt_comparator_def] >>
  Cases_on `t'` >> simp[ao_opt_comparator_def] >>
  simp[GSYM markerTheory.Abbrev_def] >> Cases_on `result` >>
  simp[ao_cmp_prefer_iz_zero_def, ao_cmp_prefer_iz_max_def,
       ao_cmp_prefer_iz_general_def, pairTheory.ELIM_UNCURRY] >>
  rpt (IF_CASES_TAC >> simp[])
QED

Triviality ao_main_peephole_quiet:
  inst.inst_opcode <> GAS /\ inst.inst_opcode <> INVOKE ==>
  EVERY (\i. i.inst_opcode <> GAS /\ i.inst_opcode <> INVOKE)
    (ao_peephole_inst dfg ra lbl idx fr inst)
Proof
  strip_tac >>
  simp[ao_peephole_inst_def] >>
  rpt (IF_CASES_TAC >> simp[ao_main_comparator_quiet]) >>
  Cases_on `inst.inst_operands` >>
  simp[ao_opt_shift_def, ao_opt_signextend_def, ao_opt_exp_def,
       ao_opt_addsub_def, ao_opt_and_def, ao_opt_muldiv_def, ao_opt_or_def,
       ao_opt_eq_def] >>
  rename1 `inst.inst_operands = a::tail` >>
  Cases_on `tail` >>
  simp[ao_opt_shift_def, ao_opt_signextend_def, ao_opt_exp_def,
       ao_opt_addsub_def, ao_opt_and_def, ao_opt_muldiv_def, ao_opt_or_def,
       ao_opt_eq_def] >>
  rename1 `inst.inst_operands = a::b::tail` >>
  Cases_on `tail` >>
  simp[ao_opt_shift_def, ao_opt_signextend_def, ao_opt_exp_def,
       ao_opt_addsub_def, ao_opt_and_def, ao_opt_muldiv_def, ao_opt_or_def,
       ao_opt_eq_def] >>
  rpt (IF_CASES_TAC >> simp[]) >>
  simp[pairTheory.ELIM_UNCURRY] >> BasicProvers.every_case_tac >> gvs[]
QED

Triviality ao_main_chunk_quiet:
  inst.inst_opcode <> GAS /\ inst.inst_opcode <> INVOKE ==>
  EVERY (\i. i.inst_opcode <> GAS /\ i.inst_opcode <> INVOKE)
    (ao_transform_inst dfg ra lbl idx targets fr inst)
Proof
  strip_tac >>
  qabbrev_tac `i = ao_resolve_iszero_inst targets inst` >>
  `i.inst_opcode <> GAS /\ i.inst_opcode <> INVOKE` by simp[Abbr `i`, ao_resolve_iszero_inst_fields] >>
  simp[ao_transform_inst_def, GSYM markerTheory.Abbrev_def] >>
  rpt (IF_CASES_TAC >> simp[]) >>
  Cases_on `ao_opt_producer dfg i` >> simp[]
  >- (`(ao_pre_flip_inst i).inst_opcode <> GAS /\ (ao_pre_flip_inst i).inst_opcode <> INVOKE` by
        (Cases_on `is_comparator i.inst_opcode`
         >- (`is_comparator (ao_pre_flip_inst i).inst_opcode` by
               simp[ao_pre_flip_inst_shape] >> gvs[is_comparator_def]) >>
         simp[ao_pre_flip_inst_shape]) >>
      drule ao_main_peephole_quiet >> simp[EVERY_MEM] >> strip_tac >>
      rpt strip_tac >> drule ao_post_flip_result_mem >> strip_tac >>
      gvs[ao_post_flip_inst_shape] >> metis_tac[]) >>
  gvs[ao_opt_producer_def, AllCaseEqs(), ao_post_flip_result_def, ao_post_flip_inst_shape]
QED

(* What the fold keeps of the call and gas sites of f0, by instruction id.  It
   names no chunk: the texts below read the chunks off ao_place_inv. *)
Overload ao_event_sites =
  ``\ctx f0 g.
      g.fn_name = f0.fn_name /\
      (* a site stays a site, as it was or resolved, and no other instruction of
         f0 becomes one *)
      (!i j. MEM i (fn_insts f0) /\ MEM j (fn_insts g) /\
             j.inst_id = i.inst_id /\
             (i.inst_opcode = GAS \/ i.inst_opcode = INVOKE \/
              j.inst_opcode = GAS \/ j.inst_opcode = INVOKE) ==>
         j = i \/
         ?dfg. j = ao_resolve_iszero_inst
                     (ao_live_targets dfg (ao_compute_fn_iszero_targets f0)) i) /\
      (* an inserted instruction is none, and steps wherever its operands have
         values *)
      (!j. MEM j (fn_insts g) /\
           ~MEM j.inst_id (MAP (\i. i.inst_id) (fn_insts f0)) ==>
         j.inst_opcode <> GAS /\ j.inst_opcode <> INVOKE /\
         EVERY (\op. !l. op <> Label l) j.inst_operands /\
         !k s. EVERY (\op. eval_operand op s <> NONE) j.inst_operands ==>
               ?s'. step_inst k ctx j s = OK s')``

Triviality ao_event_sites_start:
  fn_inst_ids_distinct f0 ==> ao_event_sites ctx f0 f0
Proof
  cheat
QED

(* One visit, whatever arm it takes. *)
Triviality ao_visit_event_sites:
  wf_function f0 /\ wf_ssa f0 /\ fn_inst_wf f0 /\
  ao_place_inv ctx f0 s0 truthy flipped (p::rest) g supply /\
  ao_event_sites ctx f0 g /\
  ao_visit ra (ao_compute_fn_iszero_targets f0) (g,supply) p = (g',supply') ==>
  ao_event_sites ctx f0 g'
Proof
  cheat
QED

Triviality ao_fold_event_sites:
  !rest truthy flipped g supply g' supply'.
    wf_function f0 /\ wf_ssa f0 /\ fn_inst_wf f0 /\ all_reachable f0 /\
    ao_ranges_sound ctx f0 s0 ra /\
    ao_visit_tracks ctx f0 s0 ra (K T) /\
    ao_place_inv ctx f0 s0 truthy flipped rest g supply /\
    ao_event_sites ctx f0 g /\
    FOLDL (ao_visit ra (ao_compute_fn_iszero_targets f0)) (g,supply) rest =
      (g',supply') ==>
    ao_event_sites ctx f0 g'
Proof
  cheat
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  strip_tac >> Cases_on `inst.inst_opcode = INVOKE`
  >- (irule ao_call_event_prefix >> simp[ao_resolve_iszero_inst_fields] >>
      rpt gen_tac >> strip_tac >>
      qabbrev_tac `resolve = ao_resolve_iszero_op (ao_compute_fn_iszero_targets fn) INVOKE` >>
      qexists_tac `MAP resolve ops` >> conj_tac
      >- (qpat_x_assum `decode_invoke inst = _` mp_tac >>
          Cases_on `inst.inst_operands` >> simp[decode_invoke_def, ao_resolve_iszero_inst_def] >>
          Cases_on `h` >> simp[decode_invoke_def, ao_resolve_iszero_op_def, Abbr `resolve`]) >>
      reverse conj_tac >- (drule ao_main_setup_callee >> disch_then (qspec_then `callee` mp_tac) >> metis_tac[]) >>
      irule ao_main_eval_operands_map >> qexists_tac `s` >> simp[] >>
      rpt strip_tac >>
      `MEM a inst.inst_operands` by
        (fs[decode_invoke_def, AllCaseEqs()] >> metis_tac[MEM]) >>
      `s.vs_labels = r.vs_labels` by gvs[venom_state_component_equality] >>
      unabbrev_all_tac >>
      qpat_assum `inst.inst_opcode = INVOKE` (fn th => once_rewrite_tac[GSYM th]) >>
      irule ao_source_resolved_operand_exact >> simp[is_truthy_inst_def] >> metis_tac[]) >>
  simp[gas_events_step_def, ao_resolve_iszero_inst_fields]
QED
*)
(* A call or gas site of f0 at s against what the fold leaves of it at t. *)
Triviality ao_main_resolved_events:
  wf_function f0 /\ wf_ssa f0 /\ fn_inst_wf f0 /\ all_reachable f0 /\
  s0.vs_prev_bb = NONE /\
  (!i x. MEM i (fn_insts f0) /\ MEM x i.inst_outputs ==>
     lookup_var x s0 = NONE) /\
  ao_source_prefix ctx f0 s0 n k F s /\
  lookup_block s.vs_current_bb f0.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\
  (j = inst \/
   ?dfg. j = ao_resolve_iszero_inst
               (ao_live_targets dfg (ao_compute_fn_iszero_targets f0)) inst) /\
  ao_same_frame s t /\
  (!x. MEM (Var x) j.inst_operands ==> lookup_var x t = lookup_var x s) ==>
  IS_PREFIX (gas_events_step k ctx owner j t) (gas_events_step k ctx owner inst s) /\
  ((!e. step_inst k ctx inst s <> Error e) ==>
    gas_events_step k ctx owner j t = gas_events_step k ctx owner inst s)
Proof
  cheat
QED

Triviality ao_mapped_block_events:
  (!i s. step_inst k ctx (f i) s = step_inst k ctx i s) /\
  (!i. is_terminator (f i).inst_opcode = is_terminator i.inst_opcode) /\
  (!i s. gas_events_step k ctx owner (f i) s = gas_events_step k ctx owner i s) ==>
  !bb s.
    gas_events_block k ctx owner (block_map_transform f bb) s =
    gas_events_block k ctx owner bb s /\
    exec_block k ctx (block_map_transform f bb) s = exec_block k ctx bb s
Proof
  strip_tac >> rpt gen_tac >>
  measureInduct_on `LENGTH bb.bb_instructions - s.vs_inst_idx` >>
  rpt strip_tac >> gvs[] >>
  once_rewrite_tac[gas_events_block_def, exec_block_def] >>
  simp[get_instruction_block_map_transform] >>
  Cases_on `get_instruction bb s.vs_inst_idx` >> simp[] >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME inst` >>
  Cases_on `step_inst k ctx inst s` >> simp[] >>
  Cases_on `is_terminator inst.inst_opcode` >> simp[] >>
  qpat_x_assum `!y:num. _` (qspec_then `SUC s.vs_inst_idx` mp_tac) >>
  (impl_tac >- (gvs[get_instruction_def, AllCaseEqs()] >> decide_tac)) >>
  disch_then (qspec_then `v with vs_inst_idx := SUC s.vs_inst_idx` mp_tac) >> simp[]
QED

Triviality ao_mapped_run_events:
  (!k i s. step_inst k ctx (f i) s = step_inst k ctx i s) /\
  (!i. is_terminator (f i).inst_opcode = is_terminator i.inst_opcode) /\
  (!k i s. gas_events_step k ctx fn.fn_name (f i) s = gas_events_step k ctx fn.fn_name i s) /\
  (!s xs. eval_phis s (MAP f xs) = eval_phis s xs) /\
  (!xs. phi_prefix_length (MAP f xs) = phi_prefix_length xs) ==>
  !fuel s. gas_events_blocks fuel ctx (function_map_transform (block_map_transform f) fn) s =
    gas_events_blocks fuel ctx fn s
Proof
  strip_tac >> Induct >- (once_rewrite_tac[gas_events_blocks_def] >> simp[]) >>
  gen_tac >> once_rewrite_tac[gas_events_blocks_def] >>
  simp[function_map_transform_def, passSimulationProofsTheory.lookup_block_map_proof,
       block_map_transform_def] >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >> simp[] >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` >>
  Cases_on `eval_phis s bb.bb_instructions` >> simp[] >>
  `!u. gas_events_block fuel ctx fn.fn_name (block_map_transform f bb) u =
       gas_events_block fuel ctx fn.fn_name bb u /\
       exec_block fuel ctx (block_map_transform f bb) u = exec_block fuel ctx bb u` by
    (gen_tac >> irule ao_mapped_block_events >> simp[]) >>
  pop_assum mp_tac >> simp[block_map_transform_def] >> strip_tac >>
  Cases_on `exec_block fuel ctx bb (v with vs_inst_idx := phi_prefix_length bb.bb_instructions)` >>
  simp[function_map_transform_def, block_map_transform_def]
QED

(* The chunk of one instruction of f0. *)
Triviality ao_place_chunk_events:
  wf_function f0 /\ wf_ssa f0 /\ fn_inst_wf f0 /\ all_reachable f0 /\
  ao_place_inv ctx f0 s0 truthy flipped rest g supply /\
  ao_event_sites ctx f0 g /\
  lookup_block s.vs_current_bb f0.fn_blocks = SOME bb /\
  lookup_block s.vs_current_bb g.fn_blocks = SOME b /\
  b.bb_instructions = FLAT cs /\
  LIST_REL (ao_place ctx f0 s0 (ao_value_rel truthy flipped) bb)
    bb.bb_instructions cs /\
  ao_source_prefix ctx f0 s0 n k F s /\
  get_instruction bb s.vs_inst_idx = SOME i /\ i.inst_opcode <> PHI /\
  t.vs_inst_idx = LENGTH (FLAT (TAKE s.vs_inst_idx cs)) /\
  ao_same_frame s t /\
  (!x. MEM x (fn_ir_vars f0) ==>
     ao_value_rel truthy flipped x (lookup_var x s) (lookup_var x t)) ==>
  ?extra. gas_events_block k ctx owner b t =
    gas_events_step k ctx owner i s ++ extra /\
    case step_inst k ctx i s of
      OK u =>
        if is_terminator i.inst_opcode then extra = []
        else ?v. ao_cmp_exec_chunk k ctx (EL s.vs_inst_idx cs) t = OK v /\
                 extra = gas_events_block k ctx owner b v
    | Error _ => T
    | _ => extra = []
Proof
  cheat
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  strip_tac >> irule ao_block_event_prefix >>
  qexistsl_tac [`\tail u v.
    ao_source_prefix ctx fn s0 n k F u /\
    lookup_block u.vs_current_bb fn.fn_blocks = SOME bb /\
    ao_main_observations fn V u v /\
    u with <|vs_vars := v.vs_vars; vs_inst_idx := v.vs_inst_idx|> = v /\
    EVERY (\i. i.inst_opcode <> PHI) tail /\
    ?taken built ms.
      bb.bb_instructions = taken ++ tail /\ u.vs_inst_idx = LENGTH taken /\
      v.vs_inst_idx = LENGTH built /\
      ao_transform_insts_supply (dfg_build_function fn) (range_analyze fn)
        bb.bb_label (ao_compute_fn_iszero_targets fn) supply 0 taken = (built,ms)`, `ys`] >>
  (reverse conj_tac >- (gvs[DROP_APPEND] >> metis_tac[])) >>
  BETA_TAC >> rpt gen_tac >> strip_tac >>
  rename1 `DROP u.vs_inst_idx bb.bb_instructions = i::tail` >>
  rename1 `ao_main_observations fn V u v` >>
  drule get_instruction_drop >> strip_tac >>
  `MEM i (fn_insts fn)` by
    (simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> qexists_tac `bb` >>
     metis_tac[venomExecPropsTheory.lookup_block_MEM, MEM_DROP_IMP, MEM]) >>
  `bb.bb_label = u.vs_current_bb` by metis_tac[venomExecPropsTheory.lookup_block_label] >>
  `?fr next post.
    ao_alloc_fresh ms = (fr,next) /\
    ao_transform_insts_supply (dfg_build_function fn) (range_analyze fn)
      bb.bb_label (ao_compute_fn_iszero_targets fn) next (SUC u.vs_inst_idx) tail = (post,last) /\
    DROP v.vs_inst_idx outs = ao_transform_inst (dfg_build_function fn) (range_analyze fn)
      bb.bb_label u.vs_inst_idx (ao_compute_fn_iszero_targets fn) fr i ++ post /\
    ir_supply_inst_ok ms /\ V SUBSET set ms.irs_used_vars` by
    (`ao_transform_insts_supply (dfg_build_function fn) (range_analyze fn)
       bb.bb_label (ao_compute_fn_iszero_targets fn) supply 0 (taken ++ i::tail) = (outs,last)`
       by metis_tac[] >>
     drule_at (Pat `ao_transform_insts_supply _ _ _ _ _ _ (_ ++ _::_) = _`)
       ao_transform_insts_supply_cursor_step >> simp[] >> metis_tac[]) >>
  qabbrev_tac `j = ao_resolve_iszero_inst (ao_compute_fn_iszero_targets fn) i` >>
  qabbrev_tac `chunk = ao_transform_inst (dfg_build_function fn) (range_analyze fn)
    bb.bb_label u.vs_inst_idx (ao_compute_fn_iszero_targets fn) fr i` >>
  Cases_on `is_terminator i.inst_opcode`
  >- (`chunk = [j]` by simp[Abbr `chunk`, Abbr `j`, ao_transform_inst_control_owner] >>
      `get_instruction (bb with bb_instructions := outs) v.vs_inst_idx = SOME j` by
        (irule (cj 1 get_instruction_drop) >> gvs[] >> metis_tac[]) >>
      qpat_x_assum `get_instruction (bb with bb_instructions := outs) _ = _`
        (fn th => once_rewrite_tac[MATCH_MP gas_events_block_at th]) >>
      `i.inst_opcode <> GAS /\ i.inst_opcode <> INVOKE` by
        (Cases_on `i.inst_opcode` >> gvs[is_terminator_def]) >>
      simp[gas_events_step_def, Abbr `j`, ao_resolve_iszero_inst_fields] >>
      Cases_on `step_inst k ctx (ao_resolve_iszero_inst (ao_compute_fn_iszero_targets fn) i) v` >>
      Cases_on `step_inst k ctx i u` >> simp[]) >>
  `i.inst_opcode <> PHI` by fs[] >>
  `?extra. gas_events_block k ctx fn.fn_name (bb with bb_instructions := outs) v =
    gas_events_step k ctx fn.fn_name i u ++ extra /\
    case step_inst k ctx i u of
      OK a => ?b. ao_main_observations fn V (a with vs_inst_idx := SUC u.vs_inst_idx) b /\
          a with <|vs_vars := b.vs_vars; vs_inst_idx := b.vs_inst_idx|> = b /\
          b.vs_inst_idx = v.vs_inst_idx + LENGTH chunk /\
          extra = gas_events_block k ctx fn.fn_name (bb with bb_instructions := outs) b
    | Error _ => T | _ => extra = []` by suspend "boundary" >>
  qexists_tac `extra` >> simp[] >>
  Cases_on `step_inst k ctx i u` >> fs[] >>
  `ao_source_step ctx fn (k,F,u) (k,F,v' with vs_inst_idx := SUC u.vs_inst_idx)` by
    (irule (cj 2 ao_source_step_rules) >> simp[] >> metis_tac[]) >>
  `v'.vs_current_bb = u.vs_current_bb` by
    metis_tac[venomInstPropsTheory.step_preserves_control_flow] >>
  drule ao_source_step_prefix >>
  disch_then (qspecl_then [`s0`, `n`] mp_tac) >> simp[] >> strip_tac >>
  qexists_tac `b` >> simp[] >>
  conj_tac >- metis_tac[] >>
  qexistsl_tac [`built ++ chunk`, `next`] >>
  simp[ao_transform_insts_supply_append] >>
  simp[ao_transform_insts_supply_def, Abbr `chunk`]
QED

Resume ao_main_block_events[boundary]:
  `(?e. step_inst k ctx i u = Error e) \/
   lift_result
    (\a b. ao_main_observations fn V (a with vs_inst_idx := SUC u.vs_inst_idx) b /\
       a with <|vs_vars := b.vs_vars; vs_inst_idx := b.vs_inst_idx|> = b)
    (execution_equiv UNIV) (execution_equiv UNIV)
    (step_inst k ctx i u) (ao_cmp_exec_chunk k ctx chunk v)` by
    (qspecl_then [`ctx`, `fn`, `s0`, `n`, `k`, `u`, `i`, `bb`, `V`, `v`,
       `ms`, `fr`, `next`] mp_tac ao_main_ordinary_chunk >>
     impl_tac >- (simp[] >> metis_tac[]) >>
     qunabbrev_tac `chunk` >>
     Cases_on `step_inst k ctx i u` >>
     Cases_on `ao_cmp_exec_chunk k ctx
       (ao_transform_inst (dfg_build_function fn) (range_analyze fn) bb.bb_label
          u.vs_inst_idx (ao_compute_fn_iszero_targets fn) fr i) v` >>
     gvs[lift_result_def]) >>
  `(chunk = [j] /\
     ~is_terminator j.inst_opcode /\
     IS_PREFIX (gas_events_step k ctx fn.fn_name j v) (gas_events_step k ctx fn.fn_name i u) /\
     ((!e. step_inst k ctx i u <> Error e) ==>
      gas_events_step k ctx fn.fn_name j v = gas_events_step k ctx fn.fn_name i u)) \/
    (gas_events_step k ctx fn.fn_name i u = [] /\
     EVERY (\j. ~is_terminator j.inst_opcode /\ j.inst_opcode <> GAS /\ j.inst_opcode <> INVOKE)
       chunk)` by
    (Cases_on `i.inst_opcode = GAS \/ i.inst_opcode = INVOKE`
    >- (disj1_tac >> `chunk = [j]` by
          (simp[Abbr `chunk`, Abbr `j`] >> irule ao_transform_inst_residual_singleton >> fs[]) >>
        drule ao_source_prefix_has_trace >> strip_tac >>
        `!i x. MEM i (fn_insts fn) /\ MEM x i.inst_outputs ==>
          lookup_var x (SND (SND (HD trace))) = NONE` by (simp[] >> metis_tac[]) >>
        simp[Abbr `j`, ao_resolve_iszero_inst_fields] >>
        mp_tac (Q.INST [`inst` |-> `i`, `s` |-> `u`, `r` |-> `v`,
          `owner` |-> `fn.fn_name`, `j` |-> `ao_resolve_iszero_inst (ao_compute_fn_iszero_targets fn) i`]
          ao_main_resolved_events) >>
        impl_tac >- (simp[] >> metis_tac[]) >> simp[]) >>
    disj2_tac >> fs[gas_events_step_def, DE_MORGAN_THM] >>
    qunabbrev_tac `chunk` >>
    simp[EVERY_CONJ, algebraicOptMainShapeProofsTheory.ao_transform_inst_not_terminator] >>
    metis_tac[ao_main_chunk_quiet, EVERY_CONJ]) >>
  mp_tac (Q.INST [`R` |->
    `\a b. ao_main_observations fn V (a with vs_inst_idx := SUC u.vs_inst_idx) b /\
       a with <|vs_vars := b.vs_vars; vs_inst_idx := b.vs_inst_idx|> = b`,
    `s` |-> `u`, `t` |-> `v`, `bb'` |-> `bb with bb_instructions := outs`,
    `rest` |-> `post`, `owner` |-> `fn.fn_name`] ao_chunk_event_boundary) >>
  simp_tac bool_ss [BETA_THM, GSYM CONJ_ASSOC] >>
  fs[] >> (impl_tac >- (fs[] >> metis_tac[])) >> simp[]
QED

Finalise ao_main_block_events
*)
(* The rest of a block from an instruction on. *)
Triviality ao_main_block_events:
  wf_function f0 /\ wf_ssa f0 /\ fn_inst_wf f0 /\ all_reachable f0 /\
  ao_place_inv ctx f0 s0 truthy flipped rest g supply /\
  ao_event_sites ctx f0 g /\
  lookup_block s.vs_current_bb f0.fn_blocks = SOME bb /\
  lookup_block s.vs_current_bb g.fn_blocks = SOME b /\
  b.bb_instructions = FLAT cs /\
  LIST_REL (ao_place ctx f0 s0 (ao_value_rel truthy flipped) bb)
    bb.bb_instructions cs /\
  ao_source_prefix ctx f0 s0 n k F s /\
  EVERY (\i. i.inst_opcode <> PHI) (DROP s.vs_inst_idx bb.bb_instructions) /\
  t.vs_inst_idx = LENGTH (FLAT (TAKE s.vs_inst_idx cs)) /\
  ao_same_frame s t /\
  (!x. MEM x (fn_ir_vars f0) ==>
     ao_value_rel truthy flipped x (lookup_var x s) (lookup_var x t)) ==>
  ?extra. gas_events_block k ctx owner b t =
    gas_events_block k ctx owner bb s ++ extra /\
    ((!e. exec_block k ctx bb s <> Error e) ==> extra = [])
Proof
  cheat
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  simp[fn_entry_state_def] >> strip_tac >>
  qabbrev_tac `V = set supply.irs_used_vars` >>
  `!i x. MEM i (fn_insts fn) /\
    (MEM (Var x) i.inst_operands \/ MEM x i.inst_outputs) ==> x IN V` by
    (rpt strip_tac >>
     `set (inst_ir_vars i) SUBSET V` by metis_tac[ao_cmp_covered_inst_vars] >>
     fs[SUBSET_DEF, inst_ir_vars_def, inst_uses_def, MEM_operand_vars_eq_Var]) >>
  irule ao_run_event_prefix >> simp[] >>
  qexists_tac `\k s r. ao_source_prefix ctx fn s0 fuel k T s /\
    ao_main_observations fn V s r /\
    s with <|vs_vars := r.vs_vars; vs_inst_idx := r.vs_inst_idx|> = r` >>
  BETA_TAC >> simp[] >>
  (reverse conj_tac >-
    (simp[ao_source_prefix_rules] >> conj_tac
     >- (irule ao_main_observations_init >> simp[lookup_var_def]) >>
     qpat_x_assum `s0.vs_vars = FEMPTY` (fn th => simp[GSYM th]))) >>
  map_every qx_gen_tac [`k`, `s`, `r`, `bb`, `p`] >> strip_tac >>
  `r.vs_current_bb = s.vs_current_bb` by
    (qpat_x_assum `s with <|vs_vars := _; vs_inst_idx := _|> = r`
      (fn th => once_rewrite_tac[GSYM th]) >> simp[]) >>
  `V SUBSET set supply.irs_used_vars` by simp[Abbr `V`] >>
  drule_all ao_transform_blocks_supply_lookup_some >> strip_tac >>
  rename1 `ao_transform_insts_supply _ _ _ _ enter 0 bb.bb_instructions = (outs,end_supply)` >>
  drule ao_source_prefix_has_trace >> strip_tac >>
  Q.SUBGOAL_THEN `2 <= LENGTH trace \/ s.vs_prev_bb = NONE` assume_tac
  >- (Cases_on `trace` >> gvs[] >> Cases_on `t` >> gvs[]) >>
  `!i x. MEM i (fn_insts fn) /\ MEM x i.inst_outputs ==>
    lookup_var x (SND (SND (HD trace))) = NONE` by simp[lookup_var_def] >>
  drule_all ao_main_entry_supply >> strip_tac >>
  `p = s with vs_vars := p.vs_vars` by metis_tac[eval_phis_only_updates_vs_vars] >>
  `p.vs_current_bb = s.vs_current_bb` by
    (qpat_x_assum `p = s with vs_vars := _` (fn th => once_rewrite_tac[th]) >> simp[]) >>
  `ao_source_prefix ctx fn s0 fuel k F
     (p with vs_inst_idx := phi_prefix_length bb.bb_instructions)` by
    (simp[ao_source_prefix_trace_iff] >> goal_assum (drule_at Any) >> simp[]) >>
  qabbrev_tac `m = phi_prefix_length bb.bb_instructions` >>
  Cases_on `ao_transform_insts_supply (dfg_build_function fn) (range_analyze fn)
    bb.bb_label (ao_compute_fn_iszero_targets fn) enter 0 (TAKE m bb.bb_instructions)` >>
  rename1 `ao_transform_insts_supply _ _ _ _ _ _ (TAKE _ _) = (pre,mid)` >>
  `LENGTH pre = m /\ phi_prefix_length outs = m` by
    metis_tac[ao_transform_insts_supply_take_phi_length, ao_transform_insts_supply_phi_prefix_length] >>
  `?extra. gas_events_block k ctx fn.fn_name (bb with bb_instructions := outs)
        (q with vs_inst_idx := m) =
      gas_events_block k ctx fn.fn_name bb (p with vs_inst_idx := m) ++ extra /\
      ((!e. run_block k ctx bb s <> Error e) ==> extra = [])` by
    (simp[run_block_def] >>
     mp_tac (Q.INST [`last` |-> `end_supply`, `n` |-> `fuel`, `supply` |-> `enter`,
       `s` |-> `p with vs_inst_idx := m`, `r` |-> `q with vs_inst_idx := m`,
       `xs` |-> `TAKE m bb.bb_instructions`, `ys` |-> `DROP m bb.bb_instructions`]
       ao_main_block_events) >>
     impl_tac >- (fs[LENGTH_TAKE, Abbr `m`, phi_prefix_length_le, lookup_var_def] >>
       metis_tac[ao_main_block_nonphi_suffix, wf_function_def, venomExecPropsTheory.lookup_block_MEM]) >>
     simp[]) >>
  qexistsl_tac [`bb with bb_instructions := outs`, `q`, `extra`] >>
  simp[] >>
  `!i x. MEM i (fn_insts fn) /\ MEM x i.inst_outputs ==> lookup_var x s0 = NONE` by
    simp[lookup_var_def] >>
  drule_all ao_main_run_block >>
  Cases_on `run_block k ctx bb s` >> Cases_on `run_block k ctx (bb with bb_instructions := outs) r` >>
  gvs[lift_result_def] >> strip_tac >>
  qpat_x_assum `v with <|vs_vars := _; vs_inst_idx := _|> = _`
    (fn th => once_rewrite_tac[GSYM th]) >> simp[]
QED
*)
(* The function carried against f0, at any point of the fold; the end run is
   rest = []. *)
Triviality ao_main_run_events:
  wf_function f0 /\ wf_ssa f0 /\ fn_inst_wf f0 /\ all_reachable f0 /\
  ao_place_inv ctx f0 s0 truthy flipped rest g supply /\
  ao_event_sites ctx f0 g ==>
  ?extra. gas_events_blocks fuel ctx g s0 =
          gas_events_blocks fuel ctx f0 s0 ++ extra /\
    ((?ir u. run_blocks fuel ctx f0 s0 = IntRet ir u) \/
     (?u. run_blocks fuel ctx f0 s0 = Halt u) ==> extra = [])
Proof
  cheat
QED

Triviality ao_offset_events:
  gas_events_blocks fuel ctx
    (fn with fn_blocks := MAP (\bb. bb with bb_instructions :=
      MAP ao_handle_offset_inst bb.bb_instructions) fn.fn_blocks) s =
  gas_events_blocks fuel ctx fn s
Proof
  `block_map_transform ao_handle_offset_inst =
   (\bb. bb with bb_instructions := MAP ao_handle_offset_inst bb.bb_instructions)` by
    simp[FUN_EQ_THM, block_map_transform_def] >>
  mp_tac (Q.INST [`f` |-> `ao_handle_offset_inst`] ao_mapped_run_events) >>
  simp[function_map_transform_def, ao_offset_step, ao_handle_offset_inst_shape,
       ao_offset_eval_phis, ao_offset_phi_prefix] >>
  impl_tac >-
    (rpt gen_tac >> Cases_on `i.inst_opcode = ADD` >>
     simp[gas_events_step_def, ao_handle_offset_inst_def] >> rpt (CASE_TAC >> fs[])) >>
  simp[]
QED

Triviality ao_post_flip_event_opcodes:
  ((ao_post_flip_cmp_inst i).inst_opcode = INVOKE <=> i.inst_opcode = INVOKE) /\
  ((ao_post_flip_cmp_inst i).inst_opcode = GAS <=> i.inst_opcode = GAS) /\
  ((i.inst_opcode = GAS \/ i.inst_opcode = INVOKE \/ i.inst_opcode = PHI) ==>
   ao_post_flip_cmp_inst i = i)
Proof
  Cases_on `i.inst_operands` >> simp[ao_post_flip_cmp_inst_def] >>
  rename1 `i.inst_operands = _::ops` >> Cases_on `ops` >> simp[ao_post_flip_cmp_inst_def] >>
  rename1 `i.inst_operands = _::_::ops` >> Cases_on `ops` >> simp[ao_post_flip_cmp_inst_def] >>
  IF_CASES_TAC >> gvs[is_comparator_def, flip_comparison_opcode_def]
QED

Triviality ao_post_flip_events:
  gas_events_blocks fuel ctx (ao_post_flip_cmp_function fn) s = gas_events_blocks fuel ctx fn s
Proof
  `block_map_transform ao_post_flip_cmp_inst =
   (\bb. bb with bb_instructions := MAP ao_post_flip_cmp_inst bb.bb_instructions)` by
    simp[FUN_EQ_THM, block_map_transform_def] >>
  mp_tac (Q.INST [`f` |-> `ao_post_flip_cmp_inst`] ao_mapped_run_events) >>
  simp[ao_post_flip_cmp_function_def, function_map_transform_def,
       ao_post_flip_cmp_inst_shape] >>
  impl_tac >-
    (rpt conj_tac
     >- (rpt gen_tac >> Cases_on `i.inst_opcode = INVOKE` >>
         simp[ao_post_flip_event_opcodes, step_inst_non_invoke, ao_post_flip_cmp_base])
     >- (rpt gen_tac >> Cases_on `i.inst_opcode = GAS \/ i.inst_opcode = INVOKE` >>
         fs[gas_events_step_def, DE_MORGAN_THM, ao_post_flip_event_opcodes])
     >- (gen_tac >> Induct >>
         simp[eval_phis_def, ao_post_flip_cmp_inst_shape] >> rpt gen_tac >>
         Cases_on `h.inst_opcode = PHI` >>
         simp[eval_phis_def, ao_post_flip_cmp_inst_shape, ao_post_flip_event_opcodes]) >>
     Induct >> simp[phi_prefix_length_def, ao_post_flip_cmp_inst_shape]) >>
  simp[]
QED

(* At the same fuel the transformed run has the source run's gas events and
   then extra, with nothing extra when the source run ends at that fuel. *)
(* TEMPORARILY CHEATED - its old proof cites the pass's two former phases.
Proof
  strip_tac >>
  qpat_x_assum `ao_transform_function_supply _ _ = _` mp_tac >>
  simp[ao_transform_function_supply_def] >>
  qmatch_goalsub_abbrev_tac `dfg_build_function fn0` >>
  `fn0.fn_blocks = MAP (\bb. bb with bb_instructions :=
    MAP ao_handle_offset_inst bb.bb_instructions) fn.fn_blocks` by simp[Abbr `fn0`] >>
  pop_assum (fn th => rewrite_tac[GSYM th]) >>
  Cases_on `ao_transform_blocks_supply (dfg_build_function fn0) (range_analyze fn0)
    (ao_compute_fn_iszero_targets fn0) sp fn0.fn_blocks` >>
  rename1 `ao_transform_blocks_supply _ _ _ _ _ = (bbs,supply1)` >>
  rewrite_tac[pairTheory.pair_case_thm] >> BETA_TAC >>
  qmatch_goalsub_abbrev_tac `ao_cmp_flip_function_supply _ supply1 mid` >>
  `mid = fn0 with fn_blocks := bbs` by simp[Abbr `mid`, Abbr `fn0`] >>
  Cases_on `ao_cmp_flip_function_supply (dfg_build_function mid) supply1 mid` >>
  rename1 `ao_cmp_flip_function_supply _ supply1 mid = (compared,supply2)` >>
  simp[] >> strip_tac >>
  `wf_function fn0` by (irule ao_offset_function_well_formed >> qexists_tac `fn` >> simp[Abbr `fn0`]) >>
  `wf_ssa fn0` by (irule ao_offset_function_ssa >> qexists_tac `fn` >> simp[Abbr `fn0`]) >>
  `fn_inst_wf fn0` by (irule ao_offset_function_inst_wf >> qexists_tac `fn` >> simp[Abbr `fn0`]) >>
  `EVERY o2_label_positions_ok (fn_insts fn0) /\ ir_supply_covers_fn sp fn0` by
    metis_tac[ao_offset_function_coverage, ao_offset_function_label_contract, markerTheory.Abbrev_def] >>
  `fn_entry_state fn0 s` by fs[fn_entry_state_def, Abbr `fn0`, ao_offset_entry_label] >>
  `gas_events_blocks fuel ctx fn0 s = gas_events_blocks fuel ctx fn s /\
   run_blocks fuel ctx fn0 s = run_blocks fuel ctx fn s` by
    simp[Abbr `fn0`, ao_offset_events, ao_offset_run_blocks] >>
  qpat_assum `Abbrev (fn0 = _)` (assume_tac o REWRITE_RULE[markerTheory.Abbrev_def]) >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts mid)) /\
   ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) (fn_insts mid)))` by
    (drule_all ao_main_function_distinct >> simp[]) >>
  `ir_supply_inst_ok supply1 /\ ir_supply_covers_fn supply1 mid` by
    (drule_all ao_main_function_coverage >> simp[]) >>
  `!i. MEM i (fn_insts mid) /\ (i.inst_opcode = ISZERO \/ i.inst_opcode = ASSERT) ==>
    LENGTH i.inst_operands = 1` by
    (drule_all ao_main_function_unary >> rpt (pop_assum kall_tac) >>
     simp[EVERY_MEM] >> metis_tac[]) >>
  qpat_x_assum `fn0 = fn with fn_blocks := _` kall_tac >>
  drule_all ao_main_run_events >>
  disch_then (qspecl_then [`fuel`, `ctx`] mp_tac) >>
  qpat_assum `mid = fn0 with fn_blocks := bbs` (fn th => rewrite_tac[GSYM th]) >>
  strip_tac >> rename1 `gas_events_blocks fuel ctx mid s = _ ++ extra1` >>
  Cases_on `ao_cmp_flip_scan (dfg_build_function mid) (fn_insts mid)` >>
  PairCases_on `r` >>
  rename1 `ao_cmp_flip_scan _ _ = (actions,_,_)` >>
  `s.vs_vars = FEMPTY` by fs[fn_entry_state_def] >>
  `!v. v IN ao_cmp_flipped (dfg_build_function mid) (fn_insts mid) actions ==> lookup_var v s = NONE` by
    simp[lookup_var_def] >>
  drule_all ao_cmp_supply_events >>
  disch_then (qspecl_then [`fuel`, `ctx`] strip_assume_tac) >>
  qexists_tac `extra1 ++ extra` >>
  qpat_x_assum `ao_post_flip_cmp_function compared = fn'` (SUBST1_TAC o SYM) >>
  simp[ao_post_flip_events, APPEND_ASSOC] >>
  `!i x. MEM i (fn_insts fn0) /\ MEM x i.inst_outputs ==> lookup_var x s = NONE` by
    simp[lookup_var_def] >>
  fs[fn_entry_state_def] >>
  drule_all ao_main_transform_blocks_supply_run >>
  disch_then (qspecl_then [`fuel`, `ctx`] mp_tac) >>
  qpat_assum `mid = fn0 with fn_blocks := bbs` (fn th => rewrite_tac[GSYM th]) >>
  Cases_on `run_blocks fuel ctx fn s` >> Cases_on `run_blocks fuel ctx mid s` >>
  gvs[lift_result_def]
QED
*)
Theorem ao_entry_gas_events:
  wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\ all_reachable fn /\
  EVERY o2_label_positions_ok (fn_insts fn) /\
  ir_supply_inst_ok sp /\ ir_supply_covers_fn sp fn /\
  ao_transform_function_supply sp fn = (fn',sp') /\
  fn_entry_state fn s ==>
  ?extra.
    gas_events_blocks fuel ctx fn' s = gas_events_blocks fuel ctx fn s ++ extra /\
    ((?ir u. run_blocks fuel ctx fn s = IntRet ir u) \/
     (?u. run_blocks fuel ctx fn s = Halt u) ==> extra = [])
Proof
  cheat
QED

(* Two-way: a source run that is an error, out of fuel included, is one of
   the transformed function too, which ao_transform_function_correct leaves
   open.  An ending run agrees on all but the variables, so the variable set
   is UNIV and the supply's names do not show. *)
Theorem ao_entry_result_equiv:
  wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\ all_reachable fn /\
  EVERY o2_label_positions_ok (fn_insts fn) /\
  ir_supply_inst_ok sp /\ ir_supply_covers_fn sp fn /\
  ao_transform_function_supply sp fn = (fn',sp') /\
  fn_entry_state fn s ==>
  result_equiv UNIV (run_blocks fuel ctx fn s) (run_blocks fuel ctx fn' s)
Proof
  cheat
QED
