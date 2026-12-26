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

Triviality ao_chunk_event_boundary_wide:
  DROP t.vs_inst_idx bb'.bb_instructions = chunk ++ rest /\
  ((?pre post u.
      chunk = pre ++ [j] ++ post /\
      (is_terminator i.inst_opcode ==> pre = [] /\ post = []) /\
      is_terminator j.inst_opcode = is_terminator i.inst_opcode /\
      EVERY (\m. ~is_terminator m.inst_opcode /\
                 m.inst_opcode <> GAS /\ m.inst_opcode <> INVOKE)
        (pre ++ post) /\
      ao_cmp_exec_chunk k ctx pre t = OK u /\
      IS_PREFIX (gas_events_step k ctx owner j u) (gas_events_step k ctx owner i s) /\
      ((!e. step_inst k ctx i s <> Error e) ==>
       gas_events_step k ctx owner j u = gas_events_step k ctx owner i s)) \/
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
  >- (`u.vs_inst_idx = t.vs_inst_idx + LENGTH pre` by
        (drule ao_cmp_exec_chunk_index >> simp[arithmeticTheory.ADD_COMM]) >>
      `DROP u.vs_inst_idx bb'.bb_instructions = [j] ++ post ++ rest` by
        (qpat_assum `u.vs_inst_idx = _` (fn th => once_rewrite_tac[th]) >>
         once_rewrite_tac[arithmeticTheory.ADD_COMM] >>
         once_rewrite_tac[GSYM DROP_DROP_T] >>
         asm_simp_tac bool_ss [GSYM APPEND_ASSOC, DROP_LENGTH_APPEND]) >>
      qpat_x_assum `u.vs_inst_idx = _` kall_tac >>
      `gas_events_block k ctx owner bb' t = gas_events_block k ctx owner bb' u` by
        (mp_tac (Q.SPECL [`pre`,`bb'`,`t`,`[j] ++ post ++ rest`] ao_quiet_chunk_events) >>
         fs[EVERY_APPEND] >> asm_simp_tac bool_ss [GSYM APPEND_ASSOC] >> simp[]) >>
      `DROP u.vs_inst_idx bb'.bb_instructions = j::(post ++ rest)` by simp[] >>
      drule get_instruction_drop >> strip_tac >>
      qpat_assum `gas_events_block _ _ _ _ t = _` (fn th => once_rewrite_tac[th]) >>
      drule_then (fn th => once_rewrite_tac[th]) gas_events_block_at >>
      qpat_x_assum `IS_PREFIX _ _` (strip_assume_tac o REWRITE_RULE [IS_PREFIX_APPEND]) >>
      Cases_on `is_terminator i.inst_opcode`
      >- (gvs[ao_cmp_exec_chunk_def] >>
          Cases_on `step_inst k ctx i s` >> Cases_on `step_inst k ctx j t` >>
          gvs[lift_result_def, APPEND_ASSOC]) >>
      `!pre s u. ao_cmp_exec_chunk k ctx pre s = OK u ==>
          ao_cmp_exec_chunk k ctx (pre ++ ([j] ++ post)) s =
          ao_cmp_exec_chunk k ctx ([j] ++ post) u` by
        (Induct >> simp[ao_cmp_exec_chunk_def] >> rpt gen_tac >> CASE_TAC >> simp[] >>
         strip_tac >> first_x_assum drule >> simp[ao_cmp_exec_chunk_def]) >>
      `ao_cmp_exec_chunk k ctx chunk t = ao_cmp_exec_chunk k ctx (j::post) u` by
        (first_x_assum (qspecl_then [`pre`,`t`,`u`] mp_tac) >> simp[]) >>
      `(case step_inst k ctx j u of
           OK v => gas_events_block k ctx owner bb' (v with vs_inst_idx := SUC u.vs_inst_idx)
         | _ => []) =
        case ao_cmp_exec_chunk k ctx chunk t of
          OK v => gas_events_block k ctx owner bb' v | _ => []` by
        (Cases_on `step_inst k ctx j u` >> simp[ao_cmp_exec_chunk_def] >>
         irule ao_quiet_chunk_events >>
         conj_tac >- (qexists_tac `rest` >> gvs[arithmeticTheory.ADD_COMM]) >> fs[EVERY_APPEND]) >>
      qpat_x_assum `chunk = pre ++ [j] ++ post` kall_tac >>
      qpat_x_assum `ao_cmp_exec_chunk k ctx chunk t = ao_cmp_exec_chunk k ctx (j::post) u`
        kall_tac >>
      pop_assum (fn th => simp[th]) >>
      Cases_on `step_inst k ctx i s` >>
      Cases_on `ao_cmp_exec_chunk k ctx chunk t` >>
      gvs[lift_result_def, APPEND_ASSOC] >>
      qpat_assum `ao_cmp_exec_chunk k ctx chunk t = OK _` (assume_tac o MATCH_MP ao_cmp_exec_chunk_index) >>
      qexists_tac `v'` >> fs[arithmeticTheory.ADD_COMM]) >>
  `gas_events_block k ctx owner bb' t =
    case ao_cmp_exec_chunk k ctx chunk t of OK v => gas_events_block k ctx owner bb' v
      | _ => []` by (irule ao_quiet_chunk_events >> metis_tac[]) >>
  Cases_on `step_inst k ctx i s` >>
  Cases_on `ao_cmp_exec_chunk k ctx chunk t` >>
  gvs[lift_result_def] >> drule ao_cmp_exec_chunk_index >>
  strip_tac >> qexists_tac `v'` >> simp[arithmeticTheory.ADD_COMM]
QED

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
  irule ao_chunk_event_boundary_wide >> conj_tac >- metis_tac[] >>
  qexists_tac `j` >> simp[] >>
  qpat_x_assum `_ \/ (~is_terminator _ /\ _)` strip_assume_tac >> simp[] >>
  disj1_tac >> qexistsl_tac [`[]`,`[]`,`t`] >> simp[ao_cmp_exec_chunk_def]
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
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!opc w op. ALOOKUP fs inst.inst_id = SOME (opc,w,op) ==>
     MEM inst.inst_id (MAP (\i. i.inst_id) insts) /\ opc <> GAS /\ opc <> INVOKE` by
    (rpt gen_tac >> strip_tac >> drule ALOOKUP_MEM >> strip_tac >>
     drule_all ao_cmp_flip_scan_flip_origin >>
     disch_then (qx_choosel_then [`origin`,`w0`,`v`,`u`,`lo`,`never`,`hi`] (map_every assume_tac o CONJUNCTS)) >>
     conj_tac >- (simp[MEM_MAP] >> qexists_tac `origin` >> simp[]) >>
     gvs[is_comparator_def, flip_comparison_opcode_def]) >>
  `inst.inst_opcode <> GAS /\ inst.inst_opcode <> INVOKE` by
    (Cases_on `MEM inst insts` >- fs[EVERY_MEM] >> fs[] >>
     `!a. MEM a (fn_insts fn) /\ a.inst_id = inst.inst_id ==> a = inst` by
       (rpt strip_tac >> irule algebraicOptSupplyProofsTheory.ao_fn_inst_id_injective >>
        simp[] >> qexists_tac `fn` >> simp[algebraicOptSupplyProofsTheory.ao_fn_inst_ids_distinct_alt]) >>
     Cases_on `MEM inst.inst_id rs`
     >- (drule_all ao_cmp_flip_scan_remove_origin >> strip_tac >>
         `MEM after (dfg_get_uses (dfg_build_function fn) v)` by simp[] >>
         drule dfgAnalysisPropsTheory.dfg_build_function_uses_sound >> strip_tac >> res_tac >> gvs[]) >>
     `ALOOKUP fs inst.inst_id = NONE` by
       (Cases_on `ALOOKUP fs inst.inst_id` >> simp[] >> PairCases_on `x` >> qpat_x_assum `!opc w op. _` (qspecl_then [`x0`,`x1`,`x2`] mp_tac) >> simp[]) >>
     Cases_on `ALOOKUP ns inst.inst_id` >> fs[] >> PairCases_on `x` >> drule ALOOKUP_MEM >> strip_tac >>
     drule_all ao_cmp_named_origin >> strip_tac >>
     drule_all ao_cmp_flip_scan_insert_origin >> strip_tac >>
     `MEM after (dfg_get_uses (dfg_build_function fn) x0)` by simp[] >>
     drule dfgAnalysisPropsTheory.dfg_build_function_uses_sound >> strip_tac >> res_tac >> gvs[]) >>
  Cases_on `ALOOKUP fs inst.inst_id` >> simp[ao_cmp_flip_apply_inst_def, AllCaseEqs()]
  >- (rpt CASE_TAC >> gvs[]) >> PairCases_on `x` >> res_tac >> simp[]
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

Triviality ao_transform_inst_added_step_off_ordered:
  ~MEM (ao_pre_flip_inst (ao_resolve_iszero_inst targets inst)).inst_opcode
       [GT; LT; SGT; SLT] /\
  MEM out (ao_transform_inst dfg ra lbl idx targets fr inst) /\
  out.inst_id <> inst.inst_id /\
  EVERY (\op. eval_operand op s <> NONE) out.inst_operands ==>
  ?s'. step_inst k ctx out s = OK s' /\ ao_same_frame s s'
Proof
  strip_tac >>
  qabbrev_tac `r = ao_resolve_iszero_inst targets inst` >>
  qabbrev_tac `p = ao_pre_flip_inst r` >>
  `r.inst_id = inst.inst_id /\ p.inst_id = inst.inst_id` by
    simp[Abbr `r`, Abbr `p`, ao_resolve_iszero_inst_fields, ao_pre_flip_inst_shape] >>
  `?j. MEM j (ao_peephole_inst dfg ra lbl idx fr p) /\
       (out = j \/ out = ao_post_flip_inst j)` by
    (qpat_x_assum `MEM out _` mp_tac >>
     simp_tac bool_ss [ao_transform_inst_def, LET_THM, GSYM markerTheory.Abbrev_def] >>
     Cases_on `r.inst_outputs = []` >- (simp[] >> metis_tac[]) >>
     Cases_on `r.inst_opcode = ASSIGN \/ r.inst_opcode = PHI \/ r.inst_opcode = PARAM`
     >- (simp[] >> metis_tac[]) >>
     Cases_on `ao_opt_producer dfg r` >> simp[]
     >- metis_tac[ao_post_flip_result_mem] >>
     drule ao_opt_producer_shape >> strip_tac >>
     simp[ao_post_flip_result_def] >> metis_tac[ao_post_flip_inst_shape]) >>
  `j.inst_id <> p.inst_id` by metis_tac[ao_post_flip_inst_shape] >>
  `j.inst_outputs <> [] /\ LENGTH j.inst_outputs = 1 /\
    ((j.inst_opcode = NOT /\ LENGTH j.inst_operands = 1) \/
     (j.inst_opcode = XOR /\ LENGTH j.inst_operands = 2))` by
    (qpat_x_assum `MEM j _` mp_tac >>
     simp[ao_peephole_inst_def] >>
     rpt (IF_CASES_TAC >> fs[]) >> strip_tac >>
     Cases_on `p.inst_operands` >> gvs[ao_opt_shift_def, ao_opt_signextend_def, ao_opt_exp_def, ao_opt_addsub_def, ao_opt_and_def, ao_opt_muldiv_def, ao_opt_or_def, ao_opt_eq_def] >>
     rename1 `p.inst_operands = a :: xs` >> Cases_on `xs` >> gvs[] >>
     rename1 `p.inst_operands = a :: b :: xs` >> Cases_on `xs` >>
     gvs[ao_opt_shift_def, ao_opt_signextend_def, ao_opt_exp_def,
         ao_opt_addsub_def, ao_opt_and_def, ao_opt_muldiv_def, ao_opt_or_def,
         ao_opt_eq_def, AllCaseEqs(), pairTheory.UNCURRY] >>
     qpat_x_assum `MEM j _` mp_tac >>
     rpt (CASE_TAC >> gvs[]) >> rpt strip_tac >> gvs[]) >>
  `LENGTH out.inst_outputs = 1 /\
    ((out.inst_opcode = NOT /\ LENGTH out.inst_operands = 1) \/
     (out.inst_opcode = XOR /\ LENGTH out.inst_operands = 2))` by
    metis_tac[ao_post_flip_inst_shape] >>
  qpat_x_assum `LENGTH out.inst_outputs = _`
    (strip_assume_tac o REWRITE_RULE [LENGTH_EQ_NUM_compute]) >>
  qpat_x_assum `LENGTH out.inst_operands = _`
    (strip_assume_tac o REWRITE_RULE [LENGTH_EQ_NUM_compute]) >>
  gvs[step_inst_non_invoke, step_inst_base_opcode_eqs, exec_pure1_def,
      exec_pure2_def, AllCaseEqs(), ao_same_frame_def, update_var_def,
      state_equiv_def, execution_equiv_def, execution_frame_def] >>
  gvs[GSYM optionTheory.IS_SOME_EQ_NOT_NONE, optionTheory.IS_SOME_EXISTS]
QED

(* The same on the ordered comparators. *)
Triviality ao_transform_inst_added_step_ordered:
  MEM (ao_pre_flip_inst (ao_resolve_iszero_inst targets inst)).inst_opcode
      [GT; LT; SGT; SLT] /\
  MEM out (ao_transform_inst dfg ra lbl idx targets fr inst) /\
  out.inst_id <> inst.inst_id /\
  EVERY (\op. eval_operand op s <> NONE) out.inst_operands ==>
  ?s'. step_inst k ctx out s = OK s' /\ ao_same_frame s s'
Proof
  strip_tac >>
  qabbrev_tac `r = ao_resolve_iszero_inst targets inst` >>
  qabbrev_tac `p = ao_pre_flip_inst r` >>
  `r.inst_id = inst.inst_id /\ p.inst_id = inst.inst_id` by
    simp[Abbr `r`, Abbr `p`, ao_resolve_iszero_inst_fields, ao_pre_flip_inst_shape] >>
  `?j. MEM j (ao_peephole_inst dfg ra lbl idx fr p) /\ (out = j \/ out = ao_post_flip_inst j)` by
    (qpat_x_assum `MEM out _` mp_tac >>
     simp_tac bool_ss [ao_transform_inst_def, LET_THM, GSYM markerTheory.Abbrev_def] >>
     Cases_on `r.inst_outputs = []` >- (simp[] >> metis_tac[]) >>
     Cases_on `r.inst_opcode = ASSIGN \/ r.inst_opcode = PHI \/ r.inst_opcode = PARAM`
     >- (simp[] >> metis_tac[]) >>
     Cases_on `ao_opt_producer dfg r` >> simp[]
     >- metis_tac[ao_post_flip_result_mem] >>
     drule ao_opt_producer_shape >> strip_tac >>
     simp[ao_post_flip_result_def] >> metis_tac[ao_post_flip_inst_shape]) >>
  `j.inst_id <> p.inst_id` by metis_tac[ao_post_flip_inst_shape] >>
  `MEM j (ao_opt_comparator dfg ra lbl idx fr p)` by
    (qpat_x_assum `MEM p.inst_opcode _` mp_tac >> simp[MEM] >> strip_tac >>
     Cases_on `p.inst_outputs = []` >> fs[ao_peephole_inst_def, MEM] >> metis_tac[]) >>
  `LENGTH j.inst_outputs = 1 /\
    (((j.inst_opcode = ISZERO \/ j.inst_opcode = NOT) /\ LENGTH j.inst_operands = 1) \/
     (j.inst_opcode = XOR /\ LENGTH j.inst_operands = 2))` by
    (qpat_x_assum `MEM j (ao_opt_comparator _ _ _ _ _ _)` mp_tac >>
     qpat_x_assum `j.inst_id <> p.inst_id` mp_tac >> rpt (pop_assum kall_tac) >> strip_tac >>
     Cases_on `p.inst_operands` >> simp[ao_opt_comparator_def] >- metis_tac[] >>
     Cases_on `t` >> simp[ao_opt_comparator_def] >- metis_tac[] >>
     Cases_on `t'` >> simp[ao_opt_comparator_def] >~ [`j <> (p:instruction)`] >- metis_tac[] >>
     Cases_on `h = h'` >> simp[] >- (strip_tac >> gvs[]) >>
     reverse (Cases_on `ao_opt_cmp_range ra lbl idx p (p.inst_opcode = GT \/ p.inst_opcode = SGT)
       (p.inst_opcode = SGT \/ p.inst_opcode = SLT)` >> simp[])
     >- (strip_tac >> gvs[]) >> pairarg_tac >> simp[] >>
     Cases_on `fr "not"` >> Cases_on `fr "xor"` >> Cases_on `fr "iz"` >>
     rpt (IF_CASES_TAC >> simp[]) >> rpt strip_tac >> gvs[ao_cmp_prefer_iz_zero_def,
       ao_cmp_prefer_iz_max_def, ao_cmp_prefer_iz_general_def]) >>
  gvs[LENGTH_EQ_NUM_compute] >> gvs[ao_post_flip_inst_def] >> rpt (IF_CASES_TAC >> gvs[]) >>
  gvs[GSYM optionTheory.IS_SOME_EQ_NOT_NONE, optionTheory.IS_SOME_EXISTS] >>
  simp[step_inst_non_invoke] >>
  simp (filter (fn th => List.exists (aconv (rhs (fst (dest_imp (concl (SPEC_ALL th))))))
                        [``ISZERO``, ``NOT``, ``XOR``]) (CONJUNCTS step_inst_base_opcode_eqs)) >>
  simp[exec_pure1_def, exec_pure2_def, AllCaseEqs()] >>
  simp[ao_same_frame_def, update_var_def, state_equiv_def, execution_equiv_def, execution_frame_def]
QED

(* What the pass adds beside the kept instruction steps on any values and moves
   no field of the state but the variables. *)
Triviality ao_transform_inst_added_step:
  MEM out (ao_transform_inst dfg ra lbl idx targets fr inst) /\
  out.inst_id <> inst.inst_id /\
  EVERY (\op. eval_operand op s <> NONE) out.inst_operands ==>
  ?s'. step_inst k ctx out s = OK s' /\ ao_same_frame s s'
Proof
  strip_tac >>
  Cases_on `MEM (ao_pre_flip_inst (ao_resolve_iszero_inst targets inst)).inst_opcode [GT; LT; SGT; SLT]`
  >- metis_tac[ao_transform_inst_added_step_ordered] >>
  metis_tac[ao_transform_inst_added_step_off_ordered]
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
      (* an inserted instruction is none, steps wherever its operands have
         values, and leaves the frame alone *)
      (!j. MEM j (fn_insts g) /\
           ~MEM j.inst_id (MAP (\i. i.inst_id) (fn_insts f0)) ==>
         j.inst_opcode <> GAS /\ j.inst_opcode <> INVOKE /\
         EVERY (\op. !l. op <> Label l) j.inst_operands /\
         !k s. EVERY (\op. eval_operand op s <> NONE) j.inst_operands ==>
               ?s'. step_inst k ctx j s = OK s' /\ ao_same_frame s s')``

Triviality ao_event_sites_start:
  fn_inst_ids_distinct f0 ==> ao_event_sites ctx f0 f0
Proof
  simp[MEM_MAP] >> metis_tac[venomInstIdsPropsTheory.fn_inst_ids_distinct_inj]
QED

(* The last clause of ao_event_sites through one comparator flip: the ISZERO
   the flip inserts has it, and an instruction it rewrites keeps it. *)
Triviality ao_cmp_flip_added_sites:
  fn_inst_ids_distinct g /\ set out SUBSET set (fn_insts g) /\
  ao_cmp_flip_function_supply (dfg_build_function g) supply out g =
    (g',supply') /\
  (!j. MEM j (fn_insts g) /\
       ~MEM j.inst_id (MAP (\i. i.inst_id) (fn_insts f0)) ==>
     j.inst_opcode <> GAS /\ j.inst_opcode <> INVOKE /\
     EVERY (\op. !l. op <> Label l) j.inst_operands /\
     !k s. EVERY (\op. eval_operand op s <> NONE) j.inst_operands ==>
           ?s'. step_inst k ctx j s = OK s' /\ ao_same_frame s s') ==>
  !j. MEM j (fn_insts g') /\
      ~MEM j.inst_id (MAP (\i. i.inst_id) (fn_insts f0)) ==>
     j.inst_opcode <> GAS /\ j.inst_opcode <> INVOKE /\
     EVERY (\op. !l. op <> Label l) j.inst_operands /\
     !k s. EVERY (\op. eval_operand op s <> NONE) j.inst_operands ==>
           ?s'. step_inst k ctx j s = OK s' /\ ao_same_frame s s'
Proof
  strip_tac >> Cases_on `ao_cmp_flip_scan (dfg_build_function g) out` >>
  rename1 `ao_cmp_flip_scan _ _ = (flips,tail)` >> PairCases_on `tail` >>
  rename1 `ao_cmp_flip_scan _ _ = (flips,removes,inserts)` >>
  Cases_on `NULL flips` >> fs[ao_cmp_flip_function_supply_def] >>
  Cases_on `ao_name_inserts_supply supply inserts` >> fs[] >>
  rename1 `ao_name_inserts_supply supply inserts = (named,next)` >>
  qpat_x_assum `ao_cmp_flip_apply_fn _ _ _ _ = g'` (SUBST1_TAC o SYM) >>
  simp[algebraicOptSsaCmpProofsTheory.ao_cmp_flip_apply_fn_insts, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  rpt gen_tac >> strip_tac >> rename1 `MEM j (ao_cmp_flip_apply_inst flips removes named a)` >>
  qpat_x_assum `!j. _ ==> j.inst_opcode <> GAS /\ _`
    (assume_tac o SIMP_RULE (srw_ss()) [MEM_MAP]) >>
  Cases_on `ALOOKUP flips a.inst_id`
  >- (Cases_on `MEM a.inst_id removes`
      >- (gvs[ao_cmp_flip_apply_inst_def] >>
          drule_all (REWRITE_RULE [GSYM algebraicOptSupplyProofsTheory.ao_fn_inst_ids_distinct_alt] ao_cmp_remove_lookup_cert) >> strip_tac >>
          qpat_x_assum `!j. _ ==> j.inst_opcode <> GAS /\ _` (qspec_then `a` mp_tac) >> impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
          rpt strip_tac >>
          qpat_x_assum `!k s. _ ==> ?s'. step_inst k ctx a s = OK s' /\ _` (qspecl_then [`k`,`s`] mp_tac) >>
          asm_simp_tac (srw_ss()) [step_inst_non_invoke, step_inst_base_opcode_eqs, exec_pure1_def] >>
          rpt CASE_TAC >> gvs[update_var_def, ao_same_frame_def, state_equiv_def,
            execution_equiv_def, execution_frame_def]) >>
      Cases_on `ALOOKUP named a.inst_id` >- gvs[ao_cmp_flip_apply_inst_def] >>
      rename1 `ALOOKUP named a.inst_id = SOME allocation` >> PairCases_on `allocation` >>
      drule alistTheory.ALOOKUP_MEM >> strip_tac >> drule_all ao_cmp_named_origin >> strip_tac >>
      drule_all (REWRITE_RULE [GSYM algebraicOptSupplyProofsTheory.ao_fn_inst_ids_distinct_alt] ao_cmp_insert_lookup_cert) >> strip_tac >>
      gvs[ao_cmp_flip_apply_inst_def]
      >- (simp[GSYM optionTheory.IS_SOME_EQ_NOT_NONE, optionTheory.IS_SOME_EXISTS] >> rpt strip_tac >>
          simp[step_inst_non_invoke, step_inst_base_opcode_eqs, exec_pure1_def, AllCaseEqs(),
            ao_same_frame_def, state_equiv_def, execution_equiv_def, execution_frame_def, update_var_def]) >>
      qpat_x_assum `!j. _ ==> j.inst_opcode <> GAS /\ _` (qspec_then `a` mp_tac) >> impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
      qabbrev_tac `zstate = (ARB:venom_state) with vs_vars :=
        FUN_FMAP (K 0w) (set (operand_vars a.inst_operands))` >>
      `EVERY (\op. eval_operand op zstate <> NONE) a.inst_operands` by
        (simp[EVERY_MEM] >> Cases >> simp[Abbr `zstate`, eval_operand_def, lookup_var_def,
           finite_mapTheory.FLOOKUP_FUN_FMAP, MEM_operand_vars_eq_Var] >> fs[EVERY_MEM] >> metis_tac[]) >>
      qpat_x_assum `!k s. _ ==> ?s'. step_inst k ctx a s = OK s' /\ _`
        (qspecl_then [`0`, `zstate`] mp_tac) >>
      impl_tac >- fs[EVERY_MEM] >> simp[step_inst_non_invoke, step_inst_base_opcode_eqs] >>
      rpt CASE_TAC >> gvs[] >>
      `LENGTH a.inst_operands = 1` by simp[] >>
      drule_all (REWRITE_RULE [GSYM algebraicOptSupplyProofsTheory.ao_fn_inst_ids_distinct_alt] ao_cmp_named_shape) >>
      strip_tac >> gvs[Abbr `zstate`, eval_operand_def, lookup_var_def, finite_mapTheory.FLOOKUP_FUN_FMAP,
           MEM_operand_vars_eq_Var]) >>
  rename1 `ALOOKUP flips a.inst_id = SOME action` >> PairCases_on `action` >>
  drule_all algebraicOptWfProofsTheory.ao_cmp_flip_scan_lookup_safety >> strip_tac >>
  `is_comparator action0` by metis_tac[] >>
  drule alistTheory.ALOOKUP_MEM >> strip_tac >> drule_all ao_cmp_flip_scan_flip_origin >>
  strip_tac >> `inst = a` by (fs[SUBSET_DEF] >> metis_tac[venomInstIdsPropsTheory.fn_inst_ids_distinct_inj]) >>
  gvs[ao_cmp_flip_apply_inst_def] >>
  qpat_x_assum `!j. _ ==> j.inst_opcode <> GAS /\ _` (qspec_then `a` mp_tac) >> impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  gvs[is_comparator_def] >> rw[step_inst_non_invoke, step_inst_base_opcode_eqs, exec_pure2_def,
     AllCaseEqs(), ao_same_frame_def, state_equiv_def, execution_equiv_def, execution_frame_def,
     update_var_def, GSYM optionTheory.IS_SOME_EQ_NOT_NONE, optionTheory.IS_SOME_EXISTS] >>
  gvs[eval_operand_def, GSYM optionTheory.IS_SOME_EQ_NOT_NONE, optionTheory.IS_SOME_EXISTS]
QED

Triviality ao_waiting_event_owner:
  ao_place_inv ctx f0 s0 truthy flipped rest g supply /\
  MEM src (fn_insts f0) /\ MEM src.inst_id (MAP (SND o SND) rest) /\
  MEM inst (fn_insts g) /\ inst.inst_id = src.inst_id ==>
  (inst = src \/
   (EVERY (\op. !l. op <> Label l) inst.inst_operands /\
    src.inst_opcode <> GAS /\ src.inst_opcode <> INVOKE /\
    inst.inst_opcode <> GAS /\ inst.inst_opcode <> INVOKE))
Proof
  strip_tac >>
  qpat_x_assum `ao_place_inv _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [ao_place_inv_def]) >>
  qpat_assum `MEM src (fn_insts f0)` (strip_assume_tac o REWRITE_RULE
    [unitLabelMapIdentityTheory.fn_insts_MEM]) >>
  drule_all LIST_REL_MEM_IMP >> disch_then (strip_assume_tac o BETA_RULE) >>
  drule_all LIST_REL_MEM_IMP >> disch_then (strip_assume_tac o BETA_RULE) >>
  qpat_x_assum `ao_place _ _ _ _ _ _ _`
    (strip_assume_tac o cj 6 o REWRITE_RULE [ao_place_def]) >>
  rename1 `MEM at_src chunk` >>
  `MEM at_src (fn_insts g)` by
    (simp[unitLabelMapIdentityTheory.fn_insts_MEM] >>
     qexists_tac `y` >> simp[MEM_FLAT] >> metis_tac[]) >>
  `inst = at_src` by metis_tac[venomInstIdsPropsTheory.fn_inst_ids_distinct_inj] >>
  `ao_waiting f0 (truthy UNION flipped) src chunk` by metis_tac[] >>
  fs[ao_waiting_def] >> gvs[]
QED

Triviality ao_event_added_label_free:
  ~is_comparator inst.inst_opcode /\
  MEM out (ao_transform_inst dfg ra lbl idx live fr inst) /\
  out.inst_id <> inst.inst_id /\
  (o2_label_positions_ok inst \/ EVERY (\op. !l. op <> Label l) inst.inst_operands) /\
  (!v chain op. ALOOKUP live v = SOME chain /\ MEM op chain ==> ~is_label_operand op) ==>
  EVERY (\op. !l. op <> Label l) out.inst_operands
Proof
  strip_tac >>
  `set (inst_ir_labels out) SUBSET set (inst_ir_labels inst)` by
    metis_tac[ao_transform_inst_labels] >>
  `!ops l. MEM l (operand_ir_labels ops) <=> MEM (Label l) ops` by
    (Induct >> simp[operand_ir_labels_def] >> Cases_on `h` >> simp[operand_ir_labels_def]) >>
  suffices_by (`EVERY (\op. !l. op <> Label l) inst.inst_operands`,
    fs[inst_ir_labels_def, SUBSET_DEF, EVERY_MEM] >> metis_tac[]) >>
  Cases_on `EVERY (\op. !l. op <> Label l) inst.inst_operands` >> fs[] >>
  Cases_on `MEM inst.inst_opcode
    [SHL; SHR; SAR; SIGNEXTEND; Exp; ADD; SUB; XOR; AND; MUL;
     Div; SDIV; Mod; SMOD; OR; EQ; GT; LT; SGT; SLT; ISZERO; BALANCE; EXTCODESIZE]`
  >- (
    `inst.inst_opcode = ADD` by
      (gvs[MEM, o2_label_positions_ok_def] >> fs[label_positions_ok_def] >>
       fs[EXISTS_MEM, EVERY_MEM, combinTheory.o_DEF] >>
       metis_tac[stackPlanTypesTheory.is_label_operand_def]) >>
    qabbrev_tac `r = ao_resolve_iszero_inst live inst` >>
    qabbrev_tac `p = ao_pre_flip_inst r` >>
    `r.inst_opcode = ADD /\ r.inst_id = inst.inst_id /\
      p.inst_opcode = ADD /\ p.inst_id = inst.inst_id /\ p.inst_outputs = r.inst_outputs` by
      fs[Abbr `p`, Abbr `r`, ao_resolve_iszero_inst_fields, ao_pre_flip_inst_shape] >>
    qpat_x_assum `MEM out _` mp_tac >>
    simp[ao_transform_inst_def, GSYM markerTheory.Abbrev_def] >>
    Cases_on `r.inst_outputs = []` >> simp[]
    >- (strip_tac >> fs[]) >>
    Cases_on `ao_opt_producer dfg r`
    >- (simp[ao_peephole_inst_def] >>
        `?j. ao_opt_addsub p = [j] /\ j.inst_id = p.inst_id` by
          (Cases_on `p.inst_operands` >> simp[ao_opt_addsub_def] >>
           Cases_on `t` >> simp[ao_opt_addsub_def] >>
           Cases_on `t'` >> simp[ao_opt_addsub_def] >>
           rpt (CASE_TAC >> simp[])) >>
        simp[] >> strip_tac >> drule ao_post_flip_result_mem >> strip_tac >>
        gvs[ao_post_flip_inst_shape]) >>
    drule ao_opt_producer_shape >> strip_tac >> simp[] >> strip_tac >>
    drule ao_post_flip_result_mem >> strip_tac >> gvs[ao_post_flip_inst_shape]) >>
  metis_tac[ao_transform_inst_residual_singleton, ao_resolve_iszero_inst_fields, MEM]
QED

Triviality ao_visit_event_sites_ordinary:
  wf_ssa f0 /\
  ao_place_inv ctx f0 s0 truthy flipped ((lbl,idx,id)::rest) g supply /\
  ao_event_sites ctx f0 g /\
  FIND (\i. i.inst_id = id) (fn_insts g) = SOME inst /\
  ~is_comparator inst.inst_opcode /\
  ao_visit ra (ao_compute_fn_iszero_targets f0) (g,supply) (lbl,idx,id) = (g',supply') ==>
  ao_event_sites ctx f0 g'
Proof
  strip_tac >>
  drule venomInstTheory.FIND_MEM >> strip_tac >>
  drule venomInstTheory.FIND_P >> disch_then (assume_tac o BETA_RULE) >>
  qpat_assum `ao_place_inv _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [ao_place_inv_def, ao_fold_shape_def]) >>
  `MEM id (MAP (SND o SND) (ao_places f0))` by simp[MAP_APPEND] >>
  `?src. MEM src (fn_insts f0) /\ src.inst_id = id` by
    metis_tac[ao_places_ids, MEM_MAP] >>
  Q.SUBGOAL_THEN `inst = src \/
    (EVERY (\op. !l. op <> Label l) inst.inst_operands /\
     src.inst_opcode <> GAS /\ src.inst_opcode <> INVOKE /\
     inst.inst_opcode <> GAS /\ inst.inst_opcode <> INVOKE)` ASSUME_TAC
  >-
    (irule ao_waiting_event_owner >> simp[] >>
     qexistsl_tac [`ctx`, `f0`, `flipped`, `g`, `(lbl,idx,id)::rest`,
                   `s0`, `supply`, `truthy`] >> simp[]) >>
  Q.SUBGOAL_THEN `o2_label_positions_ok inst \/ EVERY (\op. !l. op <> Label l) inst.inst_operands` ASSUME_TAC
  >- metis_tac[EVERY_MEM] >>
  qabbrev_tac `targets = ao_compute_fn_iszero_targets f0` >>
  qabbrev_tac `live = ao_live_targets (dfg_build_function g) targets` >>
  Cases_on `ao_alloc_fresh supply` >> rename1 `ao_alloc_fresh supply = (fr,s1)` >>
  qabbrev_tac `dfg = dfg_build_function (ao_put id [ao_resolve_iszero_inst live inst] g)` >>
  qabbrev_tac `out = ao_transform_inst dfg ra lbl idx live fr inst` >>
  `g' = ao_put id out g` by
    (`ao_visit ra targets (g,supply) (lbl,idx,id) = (ao_put id out g,s1)` by
       (simp_tac bool_ss [Abbr `out`, Abbr `dfg`] >> irule ao_visit_one_put >> simp[Abbr `live`]) >>
     fs[]) >>
  qpat_x_assum `g' = _` SUBST_ALL_TAC >>
  qpat_assum `MEM inst (fn_insts g)` (mp_tac o ONCE_REWRITE_RULE [MEM_SPLIT]) >>
  disch_then (qx_choosel_then [`front`,`back`] assume_tac) >>
  `fn_insts (ao_put id out g) = front ++ out ++ back` by
    (mp_tac (Q.INST [`i` |-> `inst`, `g` |-> `g`, `front` |-> `front`,
                     `back` |-> `back`, `out` |-> `out`] ao_put_insts) >> simp[]) >>
  `!j. MEM j (fn_insts (ao_put id out g)) ==> MEM j (fn_insts g) \/ MEM j out` by
    (simp[MEM_APPEND] >> metis_tac[]) >>
  `!j. MEM j (fn_insts f0) ==> j.inst_id < supply.irs_next_inst` by
    (qpat_assum `ir_supply_covers_fn supply f0`
       (mp_tac o cj 2 o REWRITE_RULE [ir_supply_covers_fn_def]) >>
     `fn_ir_inst_ids f0 = MAP (\j. j.inst_id) (fn_insts f0)` by
       simp[fn_ir_inst_ids_def, fn_insts_def, rtaSupplyProofsTheory.fn_insts_blocks_inst_ids,
            lambdify block_ir_inst_ids_def] >>
     simp[EVERY_MAP, EVERY_MEM, MEM_MAP, PULL_EXISTS] >> metis_tac[]) >>
  `!j. MEM j out /\ j.inst_id <> id ==> supply.irs_next_inst <= j.inst_id` by
    (rpt strip_tac >>
     `MEM j.inst_id (MAP (\x. x.inst_id) out)` by metis_tac[MEM_MAP] >>
     fs[Abbr `out`] >>
     drule_all algebraicOptWfProofsTheory.ao_transform_inst_supply_id_origin >> simp[]) >>
  `!v chn op. ALOOKUP live v = SOME chn /\ MEM op chn ==> ~is_label_operand op` by
    (rpt strip_tac >>
     `ALOOKUP targets v = SOME chn` by
       (irule algebraicOptChainProofsTheory.alookup_filter_distinct >>
        fs[Abbr `live`, ao_live_targets_def, Abbr `targets`,
           wf_ssa_def, algebraicOptChainProofsTheory.ao_compute_fn_iszero_targets_distinct] >>
        goal_assum (drule_at Any)) >>
     fs[Abbr `targets`, ao_compute_fn_iszero_targets_def] >>
     metis_tac[ao_compute_iszero_targets_no_labels, pred_setTheory.SUBSET_REFL]) >>
  BETA_TAC >> conj_tac >- simp[ao_put_def] >>
  conj_tac
  >- (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
      Q.SUBGOAL_THEN `MEM j (fn_insts g) \/ MEM j out` ASSUME_TAC >- metis_tac[] >>
      Cases_on `MEM j (fn_insts g)` >- metis_tac[] >>
      `j.inst_id = id /\ i = src` by
        (conj_asm1_tac
         >- (CCONTR_TAC >>
             `supply.irs_next_inst <= j.inst_id /\ i.inst_id < supply.irs_next_inst` by metis_tac[] >>
             fs[]) >>
         metis_tac[venomInstIdsPropsTheory.fn_inst_ids_distinct_inj]) >>
      Q.SUBGOAL_THEN `inst.inst_opcode = GAS \/ inst.inst_opcode = INVOKE` ASSUME_TAC
      >-
        (CCONTR_TAC >>
         `j.inst_opcode <> GAS /\ j.inst_opcode <> INVOKE` by
           (mp_tac (Q.INST [`inst` |-> `inst`, `targets` |-> `live`, `dfg` |-> `dfg`,
                            `ra` |-> `ra`, `lbl` |-> `lbl`, `idx` |-> `idx`, `fr` |-> `fr`] ao_main_chunk_quiet) >>
            simp[GSYM markerTheory.Abbrev_def, EVERY_MEM] >> metis_tac[]) >>
         fs[] >> metis_tac[]) >>
      `inst = src` by metis_tac[] >>
      `out = [ao_resolve_iszero_inst live inst]` by
        (qpat_assum `inst.inst_opcode = GAS \/ _` strip_assume_tac >>
         simp[Abbr `out`, ao_transform_inst_residual_singleton]) >>
      fs[Abbr `live`, Abbr `targets`] >> metis_tac[]) >>
  gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  Q.SUBGOAL_THEN `MEM j (fn_insts g) \/ MEM j out` ASSUME_TAC >- metis_tac[] >>
  Cases_on `MEM j (fn_insts g)` >- metis_tac[] >>
  `MEM j out` by metis_tac[] >>
  `j.inst_id <> inst.inst_id` by metis_tac[MEM_MAP] >>
  `inst.inst_opcode <> GAS /\ inst.inst_opcode <> INVOKE` by
    (CCONTR_TAC >>
     `out = [ao_resolve_iszero_inst live inst]` by
       (fs[] >> simp[Abbr `out`, ao_transform_inst_residual_singleton]) >>
     gvs[ao_resolve_iszero_inst_fields]) >>
  `MEM j (ao_transform_inst dfg ra lbl idx live fr inst)` by metis_tac[markerTheory.Abbrev_def] >>
  `EVERY (\m. m.inst_opcode <> GAS /\ m.inst_opcode <> INVOKE)
    (ao_transform_inst dfg ra lbl idx live fr inst)` by simp[ao_main_chunk_quiet] >>
  qpat_x_assum `EVERY _ (ao_transform_inst _ _ _ _ _ _ _)`
    (mp_tac o SIMP_RULE (srw_ss()) [EVERY_MEM]) >>
  disch_then (qspec_then `j` mp_tac) >> simp[] >> strip_tac >>
  `EVERY (\op. !l. op <> Label l) j.inst_operands` by
    (drule_all ao_event_added_label_free >> simp[]) >>
  simp[] >> rpt gen_tac >> strip_tac >>
  drule_all ao_transform_inst_added_step >> simp[]
QED

(* One visit, whatever arm it takes. *)
Triviality ao_visit_event_sites:
  wf_function f0 /\ wf_ssa f0 /\ fn_inst_wf f0 /\
  ao_place_inv ctx f0 s0 truthy flipped (p::rest) g supply /\
  ao_event_sites ctx f0 g /\
  ao_visit ra (ao_compute_fn_iszero_targets f0) (g,supply) p = (g',supply') ==>
  ao_event_sites ctx f0 g'
Proof
  strip_tac >> PairCases_on `p` >>
  rename1 `ao_visit _ _ _ (lbl,idx,id) = _` >>
  Cases_on `FIND (\i. i.inst_id = id) (fn_insts g)`
  >- (
    qpat_assum `ao_place_inv _ _ _ _ _ _ _ _`
      (strip_assume_tac o REWRITE_RULE [ao_place_inv_def, ao_fold_shape_def]) >>
    `MEM id (MAP (SND o SND) (ao_places f0))` by simp[MAP_APPEND] >>
    `?src. MEM src (fn_insts f0) /\ src.inst_id = id` by metis_tac[ao_places_ids, MEM_MAP] >>
    drule_all ao_place_inv_outputs >> strip_tac >>
    fs[mem2varBlockSimHelpersTheory.FIND_NONE_EVERY, EVERY_MEM] >>
    qpat_assum `!m. MEM m (fn_insts g) ==> m.inst_id <> id`
      (qspec_then `j` mp_tac) >> metis_tac[]) >>
  rename1 `FIND _ _ = SOME inst` >>
  Cases_on `~is_comparator inst.inst_opcode`
  >- (mp_tac (Q.INST [`inst` |-> `inst`, `ctx` |-> `ctx`, `f0` |-> `f0`, `g` |-> `g`,
           `g'` |-> `g'`, `s0` |-> `s0`, `truthy` |-> `truthy`, `flipped` |-> `flipped`,
           `lbl` |-> `lbl`, `idx` |-> `idx`, `id` |-> `id`, `rest` |-> `rest`,
           `ra` |-> `ra`, `supply` |-> `supply`, `supply'` |-> `supply'`] ao_visit_event_sites_ordinary) >>
      BETA_TAC >> impl_tac >- rpt (first_assum ACCEPT_TAC ORELSE conj_tac) >> simp[]) >>
  qpat_assum `ao_place_inv _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [ao_place_inv_def, ao_fold_shape_def]) >>
  drule venomInstTheory.FIND_P >> disch_then (assume_tac o BETA_RULE) >>
  drule venomInstTheory.FIND_MEM >> strip_tac >> qabbrev_tac `targets = ao_compute_fn_iszero_targets f0` >>
  qabbrev_tac `live = ao_live_targets (dfg_build_function g) targets` >>
  Cases_on `ao_alloc_fresh supply` >> rename1 `ao_alloc_fresh supply = (fr,s1)` >>
  qabbrev_tac `dfg = dfg_build_function (ao_put id [ao_resolve_iszero_inst live inst] g)` >>
  qabbrev_tac `out = ao_transform_inst dfg ra lbl idx live fr inst` >>
  `ao_visit ra targets (g,supply) (lbl,idx,id) =
     ao_cmp_flip_function_supply (dfg_build_function (ao_put id out g)) s1 out (ao_put id out g)`
    by (irule ao_visit_comparator_put >> fs[Abbr `live`, Abbr `out`, Abbr `dfg`]) >>
  `ao_cmp_flip_function_supply (dfg_build_function (ao_put id out g)) s1 out (ao_put id out g) =
    (g',supply')` by metis_tac[] >>
  `fn_inst_ids_distinct (ao_put id out g)` by
    (irule ao_put_ids_distinct >> fs[Abbr `out`] >> metis_tac[algebraicOptSupplyProofsTheory.ao_initial_inst_id_bound,
               ao_transform_inst_layout, algebraicOptSupplyProofsTheory.ao_alloc_fresh_props]) >>
  `set out SUBSET set (fn_insts (ao_put id out g))` by metis_tac[SUBSET_DEF, ao_put_member] >>
  `!j. MEM j (fn_insts (ao_put id out g)) ==> MEM j (fn_insts g) \/ MEM j out` by
    (qpat_assum `MEM inst (fn_insts g)` (strip_assume_tac o REWRITE_RULE [MEM_SPLIT]) >>
     mp_tac (Q.INST [`i` |-> `inst`, `g` |-> `g`, `front` |-> `l1`, `back` |-> `l2`, `out` |-> `out`] ao_put_insts) >>
     simp[MEM_APPEND] >> rpt strip_tac >> simp[]) >>
  `MEM id (MAP (SND o SND) (ao_places f0))` by simp[MAP_APPEND] >>
  `?src. MEM src (fn_insts f0) /\ src.inst_id = id` by metis_tac[ao_places_ids, MEM_MAP] >>
  Q.SUBGOAL_THEN `inst = src \/ EVERY (\op. !l. op <> Label l) inst.inst_operands /\
    src.inst_opcode <> GAS /\ src.inst_opcode <> INVOKE /\ inst.inst_opcode <> GAS /\ inst.inst_opcode <> INVOKE` ASSUME_TAC
  >- (irule ao_waiting_event_owner >> simp[] >> qexistsl_tac [`ctx`, `f0`, `flipped`, `g`, `(lbl,idx,id)::rest`, `s0`, `supply`, `truthy`] >> simp[]) >>
  `inst.inst_opcode <> GAS /\ inst.inst_opcode <> INVOKE` by fs[is_comparator_def] >>
  BETA_TAC >> conj_tac >- (drule algebraicOptSsaCmpProofsTheory.ao_cmp_flip_function_supply_fields >> strip_tac >> simp[ao_put_def]) >>
  (* Track existing sites by ID before treating the inserted instructions. *)
  (* Row 4: each output keeps the visit ID or uses a fresh ID. *)
  `!m. MEM m out ==> m.inst_id = id \/ supply.irs_next_inst <= m.inst_id` by
    (rpt strip_tac >>
     `MEM m.inst_id (MAP (\x. x.inst_id) out)` by
       (simp[MEM_MAP] >> qexists_tac `m` >> simp[]) >>
     fs[Abbr `out`] >>
     drule_all algebraicOptWfProofsTheory.ao_transform_inst_supply_id_origin >> simp[]) >>
  (* Row 5: the source IDs are below both supplies. *)
  `!i. MEM i (fn_insts f0) ==>
     i.inst_id < supply.irs_next_inst /\ i.inst_id < s1.irs_next_inst` by
    (imp_res_tac algebraicOptSupplyProofsTheory.ao_alloc_fresh_bounds >>
     metis_tac[SIMP_RULE (srw_ss()) [EVERY_MEM] algebraicOptSupplyProofsTheory.ao_initial_inst_id_bound, arithmeticTheory.LESS_LESS_EQ_TRANS]) >>
  conj_tac
  >- (
    (* Row 6: follow each source ID back through the flip. *)
    `!i j. MEM i (fn_insts f0) /\ MEM j (fn_insts g') /\ j.inst_id = i.inst_id ==>
       ?m. MEM m (fn_insts (ao_put id out g)) /\ m.inst_id = j.inst_id /\
           (j = m \/ m.inst_opcode <> GAS /\ m.inst_opcode <> INVOKE /\
                      j.inst_opcode <> GAS /\ j.inst_opcode <> INVOKE)` by
      (rpt strip_tac >> `j.inst_id < s1.irs_next_inst` by metis_tac[] >>
       mp_tac (Q.INST [`g` |-> `ao_put id out g`, `supply` |-> `s1`] ao_cmp_flip_kept_sites) >> simp[]) >>
    (* Row 7: an output at a source ID is quiet. *)
    `!i m. MEM i (fn_insts f0) /\ MEM m out /\ m.inst_id = i.inst_id ==>
           m.inst_opcode <> GAS /\ m.inst_opcode <> INVOKE` by
      (mp_tac (Q.INST [`targets` |-> `live`] ao_main_chunk_quiet) >> simp[GSYM markerTheory.Abbrev_def, EVERY_MEM] >> metis_tac[]) >>
    (* Row 8: the source instruction at the visit ID is quiet. *)
    `!i. MEM i (fn_insts f0) /\ i.inst_id = id ==>
         i.inst_opcode <> GAS /\ i.inst_opcode <> INVOKE` by
      metis_tac[venomInstIdsPropsTheory.fn_inst_ids_distinct_inj] >>
    (* Row 9: the old site clause applies to a member retained from g. *)
    `!i j m. MEM i (fn_insts f0) /\ MEM m (fn_insts g) /\ m.inst_id = i.inst_id /\
       (j = m \/ m.inst_opcode <> GAS /\ m.inst_opcode <> INVOKE /\
                 j.inst_opcode <> GAS /\ j.inst_opcode <> INVOKE) /\
       (i.inst_opcode = GAS \/ i.inst_opcode = INVOKE \/
        j.inst_opcode = GAS \/ j.inst_opcode = INVOKE) ==>
       j = i \/ ?d. j = ao_resolve_iszero_inst (ao_live_targets d targets) i` by
      (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
       Cases_on `j = m` >- metis_tac[] >>
       `m = i \/ ?d. m = ao_resolve_iszero_inst (ao_live_targets d targets) i` by metis_tac[] >>
       metis_tac[ao_resolve_iszero_inst_fields]) >>
    rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
    qpat_assum `!i j. _ ==> ?m. _` (qspecl_then [`i`, `j`] mp_tac) >> simp[] >>
    disch_then (qx_choose_then `m` (map_every assume_tac o CONJUNCTS)) >>
    Q.SUBGOAL_THEN `MEM m (fn_insts g) \/ MEM m out` ASSUME_TAC >- metis_tac[] >>
    Cases_on `MEM m (fn_insts g)` >- metis_tac[] >>
    `i.inst_id = id` by metis_tac[arithmeticTheory.NOT_LESS_EQUAL] >>
    metis_tac[]) >>
  (* Row 15: the visited instruction meets the label premise. *)
  Q.SUBGOAL_THEN
    `o2_label_positions_ok inst \/ EVERY (\op. !l. op <> Label l) inst.inst_operands`
    ASSUME_TAC >- metis_tac[EVERY_MEM] >>
  (* Row 16: live chains contain no label operands. *)
  `!v chn op. ALOOKUP live v = SOME chn /\ MEM op chn ==> ~is_label_operand op` by
    (rpt strip_tac >>
     `ALOOKUP targets v = SOME chn` by
       (irule algebraicOptChainProofsTheory.alookup_filter_distinct >>
        fs[Abbr `live`, ao_live_targets_def, Abbr `targets`,
           wf_ssa_def, algebraicOptChainProofsTheory.ao_compute_fn_iszero_targets_distinct] >>
        goal_assum (drule_at Any)) >>
     fs[Abbr `targets`, ao_compute_fn_iszero_targets_def] >> metis_tac[ao_compute_iszero_targets_no_labels, pred_setTheory.SUBSET_REFL]) >>
  qabbrev_tac `fresh = \j. ~MEM j.inst_id (MAP (\i. i.inst_id) (fn_insts f0))` >>
  qabbrev_tac `added = \j. j.inst_opcode <> GAS /\ j.inst_opcode <> INVOKE /\
    EVERY (\op. !l. op <> Label l) j.inst_operands /\
    !k s. EVERY (\op. eval_operand op s <> NONE) j.inst_operands ==>
          ?s'. step_inst k ctx j s = OK s' /\ ao_same_frame s s'` >>
  (* Row 10: transport the put's added sites through the flip. *)
  `!j. MEM j (fn_insts (ao_put id out g)) /\ fresh j ==> added j` suffices_by
    (mp_tac (Q.INST [`g` |-> `ao_put id out g`, `supply` |-> `s1`] ao_cmp_flip_added_sites) >> simp[Abbr `fresh`, Abbr `added`]) >>
  (* Row 11: retained members of g keep their added-site properties. *)
  `!j. MEM j (fn_insts g) /\ fresh j ==> added j` by fs[Abbr `fresh`, Abbr `added`] >>
  (* Row 12: fresh output instructions are quiet and differ from the visit ID. *)
  `!j. MEM j out /\ fresh j ==>
     j.inst_opcode <> GAS /\ j.inst_opcode <> INVOKE /\ j.inst_id <> inst.inst_id` by (mp_tac (Q.INST [`targets` |-> `live`] ao_main_chunk_quiet) >> simp[Abbr `fresh`, GSYM markerTheory.Abbrev_def, EVERY_MEM, MEM_MAP] >> metis_tac[]) >>
  (* Row 13: each fresh output steps and keeps the frame. *)
  `!j k s. MEM j out /\ j.inst_id <> inst.inst_id /\
     EVERY (\op. eval_operand op s <> NONE) j.inst_operands ==>
     ?s'. step_inst k ctx j s = OK s' /\ ao_same_frame s s'` by
    (rpt strip_tac >> irule ao_transform_inst_added_step >> fs[Abbr `out`] >> metis_tac[]) >>
  (* Row 14: fresh output instructions are label-free. *)
  `!j. MEM j out /\ fresh j ==> EVERY (\op. !l. op <> Label l) j.inst_operands` by
    (rpt strip_tac >> irule ao_transform_inst_comparator_label_free >> fs[Abbr `out`] >> metis_tac[]) >>
  gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  Q.SUBGOAL_THEN `MEM j (fn_insts g) \/ MEM j out` ASSUME_TAC >- metis_tac[] >>
  Cases_on `MEM j (fn_insts g)` >- metis_tac[] >>
  simp[Abbr `added`] >> metis_tac[]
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
  Induct >> rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS)
  >- (gvs[FOLDL] >> metis_tac[]) >>
  Cases_on `ao_visit ra (ao_compute_fn_iszero_targets f0) (g,supply) h` >>
  rename1 `ao_visit _ _ _ _ = (mid,next)` >>
  drule_all ao_visit_event_sites >> strip_tac >>
  qpat_assum `ao_visit_tracks _ _ _ _ _`
    (qspecl_then [`truthy`,`flipped`,`h`,`rest`,`g`,`supply`,`mid`,`next`] mp_tac o
      REWRITE_RULE [ao_visit_tracks_def]) >>
  impl_tac >- (simp_tac bool_ss [combinTheory.K_THM] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >> rename1 `ao_place_inv _ _ _ truthy' flipped' rest mid next` >>
  first_x_assum (qspecl_then [`truthy'`,`flipped'`,`mid`,`next`,`g'`,`supply'`] mp_tac) >>
  qpat_x_assum `FOLDL _ _ (h::rest) = _` (assume_tac o REWRITE_RULE [FOLDL]) >>
  impl_tac >- (BETA_TAC >> rpt conj_tac >> metis_tac[]) >> simp_tac bool_ss []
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
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `j.inst_opcode = inst.inst_opcode /\ j.inst_id = inst.inst_id` by
    metis_tac[ao_resolve_iszero_inst_fields] >>
  Cases_on `inst.inst_opcode = INVOKE` >- (
    irule ao_call_event_prefix >> simp[] >>
    `s with <|vs_vars := t.vs_vars; vs_inst_idx := t.vs_inst_idx|> = t` by
      gvs[ao_same_frame_def, state_equiv_frame, state_frame_def,
          execution_frame_def, venom_state_component_equality] >>
    rpt gen_tac >> strip_tac >>
    `inst.inst_operands = Label name :: ops` by fs[decode_invoke_def, AllCaseEqs()] >>
    `?f. j.inst_operands = Label name :: MAP f ops /\
      !a w. MEM a ops /\ eval_operand a s = SOME w ==> eval_operand (f a) s = SOME w` by
      (Cases_on `j = inst` >- (qexists_tac `I` >> simp[]) >>
       `?dfg. j = ao_resolve_iszero_inst
               (ao_live_targets dfg (ao_compute_fn_iszero_targets f0)) inst` by metis_tac[] >>
       qexists_tac `ao_resolve_iszero_op
         (ao_live_targets dfg (ao_compute_fn_iszero_targets f0)) INVOKE` >>
       conj_tac >- simp[ao_resolve_iszero_inst_def, Once ao_resolve_iszero_op_def] >>
       rpt gen_tac >> strip_tac >> Cases_on `a`
       >- fs[Once ao_resolve_iszero_op_def]
       >~ [`eval_operand (ao_resolve_iszero_op _ _ (Label _)) _ = _`]
       >- fs[Once ao_resolve_iszero_op_def] >>
       fs[eval_operand_def] >> rename1 `lookup_var x s = SOME w` >>
       mp_tac (Q.INST [`i` |-> `inst`, `a` |-> `w`, `op` |->
         `ao_resolve_iszero_op (ao_live_targets dfg (ao_compute_fn_iszero_targets f0)) INVOKE (Var x)`]
         ao_resolve_value) >>
       simp[is_truthy_inst_def] >> metis_tac[eval_operand_def, MEM]) >>
    qexists_tac `MAP f ops` >> simp[decode_invoke_def] >>
    reverse conj_tac >- metis_tac[ao_main_setup_callee] >>
    irule ao_main_eval_operands_map >> qexists_tac `s` >> simp[] >>
    rpt strip_tac >>
    `eval_operand (f a) s = SOME w` by metis_tac[] >>
    `s.vs_labels = t.vs_labels` by
      (qpat_assum `s with <|vs_vars := _; vs_inst_idx := _|> = t`
        (mp_tac o AP_TERM ``\st:venom_state. st.vs_labels``) >> simp[]) >>
    Cases_on `f a` >> fs[eval_operand_def, MEM_MAP] >> metis_tac[]) >>
  simp[gas_events_step_def]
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

(* By ids: the chunk of an instruction holds it once, and every other member is
   inserted. *)
Triviality ao_place_inv_chunk_split:
  ao_place_inv ctx f0 s0 truthy flipped rest g supply /\
  lookup_block lbl f0.fn_blocks = SOME bb /\
  lookup_block lbl g.fn_blocks = SOME b /\
  b.bb_instructions = FLAT cs /\
  LIST_REL (\i c. ?j. MEM j c /\ j.inst_id = i.inst_id) bb.bb_instructions cs /\
  MEM (i,c) (ZIP (bb.bb_instructions,cs)) ==>
  ?pre j post.
    c = pre ++ [j] ++ post /\ j.inst_id = i.inst_id /\
    EVERY (\m. ~MEM m.inst_id (MAP (\i. i.inst_id) (fn_insts f0))) (pre ++ post)
Proof
  strip_tac >>
  `?n. n < LENGTH cs /\ i = EL n bb.bb_instructions /\ c = EL n cs` by
    (qpat_x_assum `MEM (i,c) (ZIP _)` mp_tac >>
     fs[LIST_REL_EL_EQN, MEM_EL, LENGTH_ZIP] >> strip_tac >> qexists_tac `n` >> qpat_x_assum `(i,c) = EL n _` mp_tac >> simp[EL_ZIP]) >>
  `?j. MEM j c /\ j.inst_id = i.inst_id` by (fs[LIST_REL_EL_EQN] >> metis_tac[]) >>
  fs[ao_place_inv_def] >>
  `MEM bb f0.fn_blocks /\ MEM b g.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `ALL_DISTINCT (FLAT (MAP (MAP (\i. i.inst_id)) cs))` by
    (simp[GSYM MAP_FLAT] >> metis_tac[venomFnInstsProofsTheory.fn_inst_ids_block_distinct]) >>
  `!q a. q < LENGTH f0.fn_blocks /\ MEM a (EL q f0.fn_blocks).bb_instructions ==>
     MEM a.inst_id (MAP (\i. i.inst_id) (EL q g.fn_blocks).bb_instructions)` by
    (rpt strip_tac >> fs[LIST_REL_EL_EQN] >>
     qpat_x_assum `!n. n < LENGTH f0.fn_blocks ==> _` (qspec_then `q` mp_tac) >> simp[GSYM LIST_REL_EL_EQN] >>
     strip_tac >> drule_all LIST_REL_MEM_IMP >> simp[ao_place_def] >>
     fs[MEM_FLAT, MEM_MAP] >> metis_tac[]) >>
  `!a m. MEM a (fn_insts f0) /\ MEM m c /\ m.inst_id = a.inst_id ==>
      MEM a bb.bb_instructions` by
    (rpt strip_tac >>
     `?z. z < LENGTH g.fn_blocks /\ b = EL z g.fn_blocks` by metis_tac[MEM_EL] >>
     `!x u v. u < LENGTH g.fn_blocks /\ v < LENGTH g.fn_blocks /\
       MEM x (MAP (\i. i.inst_id) (EL u g.fn_blocks).bb_instructions) /\
       MEM x (MAP (\i. i.inst_id) (EL v g.fn_blocks).bb_instructions) ==> u = v` by
       (mp_tac (Q.ISPECL [`g.fn_blocks`,`\bb:basic_block. MAP (\i. i.inst_id) bb.bb_instructions`]
           venomFnInstsProofsTheory.all_distinct_flat_map_el_disjoint) >>
        fs[fn_inst_ids_distinct_def] >> metis_tac[]) >>
     fs[fn_insts_def, MEM_fn_insts_blocks_iff] >>
     `?q. q < LENGTH f0.fn_blocks /\ MEM a (EL q f0.fn_blocks).bb_instructions` by metis_tac[MEM_EL] >>
     `?r. r < LENGTH f0.fn_blocks /\ bb = EL r f0.fn_blocks` by metis_tac[MEM_EL] >>
     `MEM j (FLAT cs) /\ MEM m (FLAT cs)` by metis_tac[MEM_FLAT, EL_MEM] >>
     `MEM i bb.bb_instructions` by (fs[LIST_REL_EL_EQN] >> metis_tac[EL_MEM]) >>
     `q = z /\ r = z` by (fs[LIST_REL_EL_EQN, MEM_MAP] >> metis_tac[]) >> fs[]) >>
  qpat_x_assum `MEM j c` (strip_assume_tac o REWRITE_RULE [MEM_SPLIT]) >>
  qexistsl_tac [`l1`,`j`,`l2`] >>
  conj_tac >- fs[] >> conj_tac >- metis_tac[] >> simp[EVERY_MEM, MEM_MAP] >>
  rpt strip_tac >> rename1 `MEM src (fn_insts f0)` >>
  `MEM src bb.bb_instructions` by metis_tac[MEM, MEM_APPEND] >>
  `?p. p < LENGTH bb.bb_instructions /\ src = EL p bb.bb_instructions` by metis_tac[MEM_EL] >>
  `p = n` by
    (mp_tac (Q.ISPECL [`cs:instruction list list`,`MAP (\i:instruction. i.inst_id)`]
       venomFnInstsProofsTheory.all_distinct_flat_map_el_disjoint) >>
     fs[LIST_REL_EL_EQN, MEM_MAP] >> metis_tac[MEM_APPEND, MEM]) >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) c)` by
    metis_tac[venomFnInstsProofsTheory.all_distinct_flat_map_member, EL_MEM] >>
  qpat_x_assum `c = l1 ++ j::l2` SUBST_ALL_TAC >> fs[MAP_APPEND, ALL_DISTINCT_APPEND, MEM_MAP] >> metis_tac[]
QED

(* The chunk of one instruction of f0. *)
Triviality ao_entry_pre_steps:
  !pre t.
    EVERY (\m.
      inst_wf m /\ m.inst_opcode <> PHI /\ ~is_terminator m.inst_opcode /\
      EVERY (\op. !l. op <> Label l) m.inst_operands /\
      (!k s. EVERY (\op. eval_operand op s <> NONE) m.inst_operands ==>
             ?s'. step_inst k ctx m s = OK s' /\ ao_same_frame s s') /\
      DISJOINT (set m.inst_outputs) V) pre /\
    (!a x. a < LENGTH pre /\ MEM (Var x) (EL a pre).inst_operands ==>
       x IN FDOM t.vs_vars \/ ?b. b < a /\ MEM x (EL b pre).inst_outputs) ==>
    ?u. ao_cmp_exec_chunk k ctx pre t = OK u /\ ao_same_frame t u /\
        !x. x IN V ==> lookup_var x t = lookup_var x u
Proof
  Induct >- simp[ao_cmp_exec_chunk_def, ao_same_frame_def, stateEquivProofsTheory.state_equiv_refl] >>
  simp[EVERY_DEF] >> rpt strip_tac >>
  `EVERY (\op. eval_operand op t <> NONE) h.inst_operands` by
    (fs[EVERY_MEM] >> Cases >> simp[eval_operand_def, lookup_var_def, finite_mapTheory.FLOOKUP_DEF] >>
     qpat_x_assum `!a x. _ ==> x IN _ \/ _` (qspec_then `0` mp_tac) >> simp[] >> metis_tac[]) >>
  qpat_x_assum `!k st. _ ==> ?st'. step_inst k ctx h st = _ /\ _`
    (qspecl_then [`k`,`t`] mp_tac) >> simp[] >> strip_tac >>
  `FDOM s'.vs_vars = FDOM t.vs_vars UNION set h.inst_outputs` by
    metis_tac[step_inst_fdom] >>
  first_x_assum (qspec_then `s' with vs_inst_idx := SUC t.vs_inst_idx` mp_tac) >>
  impl_tac >-
    (simp[] >> rpt strip_tac >>
     qpat_x_assum `!a x. _ ==> x IN _ \/ _` (qspecl_then [`SUC a`,`x`] mp_tac) >>
     simp[] >> strip_tac >> simp[] >> Cases_on `b` >> fs[] >> metis_tac[]) >>
  simp[ao_cmp_exec_chunk_def] >> strip_tac >> qexists_tac `u` >> simp[] >>
  conj_tac >- fs[ao_same_frame_def, state_equiv_def, execution_equiv_def] >>
  fs[lookup_var_def, DISJOINT_DEF, EXTENSION] >>
  metis_tac[REWRITE_RULE [lookup_var_def] venomInstPropsTheory.step_preserves_non_output_vars]
QED

Triviality ao_entry_available:
  wf_function f0 /\ MEM bb f0.fn_blocks /\ bb.bb_label = s.vs_current_bb /\
  s.vs_inst_idx < LENGTH bb.bb_instructions /\ EL s.vs_inst_idx bb.bb_instructions = i /\
  sue_boundary_defined f0 bb s.vs_inst_idx s /\ def_available_at f0 bb (SOME i) x ==>
  lookup_var x s <> NONE /\ MEM x (fn_ir_vars f0)
Proof
  strip_tac >>
  fs[def_available_at_def, singleUseExpansionSupplySimTheory.sue_boundary_defined_def, venomWfPropsTheory.strict_dom_vars_defined_def] >>
  conj_tac >- (
    `x IN FDOM s.vs_vars` suffices_by simp[lookup_var_def, finite_mapTheory.FLOOKUP_DEF] >>
    Cases_on `def_bb = bb` >> gvs[]
    >- (`j = s.vs_inst_idx` suffices_by metis_tac[] >>
        metis_tac[wf_function_def, venomInstructionPositionPropsTheory.fn_inst_ids_distinct_position_unique]) >>
    metis_tac[venomExecProofsTheory.same_label_same_block]) >>
  simp[fn_ir_vars_member] >> metis_tac[]
QED

Triviality ao_entry_frame_trans:
  ao_same_frame s t /\ ao_same_frame t u ==> ao_same_frame s u
Proof
  fs[ao_same_frame_def, state_equiv_def, execution_equiv_def]
QED

Triviality ao_entry_event_reads:
  wf_function f0 /\ wf_ssa f0 /\ MEM bb f0.fn_blocks /\ MEM i bb.bb_instructions /\
  i.inst_opcode <> PHI /\
  ao_fold_shape f0 s0 (truthy UNION flipped) rest g supply /\ MEM j (fn_insts g) /\
  (j.inst_opcode = GAS \/ j.inst_opcode = INVOKE) /\
  (j = i \/ ?dfg. j = ao_resolve_iszero_inst
                (ao_live_targets dfg (ao_compute_fn_iszero_targets f0)) i) /\
  (!x. MEM x (fn_ir_vars f0) ==>
       ao_value_rel truthy flipped x (lookup_var x s) (lookup_var x t)) /\
  (!x. MEM x (fn_ir_vars f0) ==> lookup_var x t = lookup_var x u) ==>
  !x. MEM (Var x) j.inst_operands ==> lookup_var x u = lookup_var x s
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!x. MEM (Var x) i.inst_operands ==> def_available_at f0 bb (SOME i) x` by
    (qpat_x_assum `wf_ssa f0`
       (mp_tac o Q.SPECL [`bb`,`i`] o cj 2 o REWRITE_RULE [wf_ssa_def, def_dominates_uses_def]) >>
     simp[]) >>
  rpt strip_tac >>
  `def_available_at f0 bb (SOME i) x` by
    (qpat_x_assum `j = i \/ _` strip_assume_tac >> gvs[ao_resolve_iszero_inst_def, MEM_MAP] >>
     metis_tac[ao_live_resolved_available]) >>
  `MEM x (fn_ir_vars f0)` by (fs[def_available_at_def, fn_ir_vars_member] >> metis_tac[]) >>
  `x NOTIN truthy /\ x NOTIN flipped` by
    (fs[ao_fold_shape_def] >>
     qpat_x_assum `!i v. _ ==> is_truthy_inst _ \/ _`
       (qspecl_then [`j`,`x`] mp_tac) >> simp[is_truthy_inst_def]) >>
  fs[ao_value_rel_def, ao_main_lookup_def] >> metis_tac[]
QED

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
  strip_tac >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\
   EL s.vs_inst_idx bb.bb_instructions = i` by fs[get_instruction_def] >>
  `s.vs_inst_idx < LENGTH cs` by fs[LIST_REL_EL_EQN] >>
  qabbrev_tac `chunk = EL s.vs_inst_idx cs` >>
  `ao_place ctx f0 s0 (ao_value_rel truthy flipped) bb i chunk` by
    (fs[LIST_REL_EL_EQN, Abbr `chunk`] >> metis_tac[]) >>
  `MEM bb f0.fn_blocks /\ MEM b g.fn_blocks /\ bb.bb_label = s.vs_current_bb` by
    metis_tac[venomExecProofsTheory.lookup_block_MEM, venomExecProofsTheory.lookup_block_label] >>
  `LIST_REL (\i c. ?j. MEM j c /\ j.inst_id = i.inst_id) bb.bb_instructions cs` by
    (irule LIST_REL_mono >> goal_assum (drule_at Any) >> simp[ao_place_def] >> metis_tac[]) >>
  `MEM (i,chunk) (ZIP (bb.bb_instructions,cs))` by
    (imp_res_tac LIST_REL_LENGTH >> simp[MEM_EL, EL_ZIP] >>
     qexists_tac `s.vs_inst_idx` >> simp[EL_ZIP, Abbr `chunk`]) >>
  drule_all ao_place_inv_chunk_split >> strip_tac >>
  `!m. MEM m chunk ==> MEM m b.bb_instructions` by
    (simp[MEM_FLAT, Abbr `chunk`] >> rpt strip_tac >>
     qexists_tac `EL s.vs_inst_idx cs` >> simp[EL_MEM]) >>
  `MEM i (fn_insts f0) /\ (!m. MEM m chunk ==> MEM m (fn_insts g))` by
    (simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> conj_tac
     >- (qexists_tac `bb` >> metis_tac[EL_MEM]) >>
     rpt strip_tac >> qexists_tac `b` >> fs[]) >>
  `j.inst_outputs = i.inst_outputs` by
    (fs[ao_place_def, ao_place_inv_def] >>
     metis_tac[venomInstIdsPropsTheory.fn_inst_ids_distinct_inj, MEM_APPEND, MEM]) >>
  `!m. MEM m (pre ++ post) ==> m.inst_opcode <> GAS /\ m.inst_opcode <> INVOKE /\
      DISJOINT (set m.inst_outputs) (set (fn_ir_vars f0))` by
    (gen_tac >> strip_tac >>
     `MEM m chunk /\ MEM j chunk` by fs[MEM_APPEND] >>
     `MEM m (fn_insts g) /\ MEM m b.bb_instructions /\ MEM j b.bb_instructions` by metis_tac[] >>
     `~MEM m.inst_id (MAP (\i. i.inst_id) (fn_insts f0))` by fs[EVERY_MEM] >>
     conj_tac >- metis_tac[] >> conj_tac >- metis_tac[] >>
     simp[DISJOINT_DEF, EXTENSION] >> rpt strip_tac >>
     rename1 `MEM v m.inst_outputs` >> CCONTR_TAC >> fs[] >>
     `MEM v i.inst_outputs` by
       (qpat_assum `ao_place _ _ _ _ _ _ _` (mp_tac o cj 7 o REWRITE_RULE [ao_place_def]) >>
        disch_then (qspecl_then [`m`, `v`] mp_tac) >> simp[]) >>
     qpat_assum `ao_place_inv _ _ _ _ _ _ _ _` (assume_tac o cj 4 o REWRITE_RULE [ao_place_inv_def]) >>
     `m = j` by
       (mp_tac (Q.INST [`bb` |-> `b`, `bb'` |-> `b`, `inst` |-> `j`, `inst'` |-> `m`,
          `fn` |-> `g`, `v` |-> `v`] venomWfPropsTheory.ssa_form_output_unique) >> simp[]) >>
     `m.inst_id = i.inst_id` by (qpat_assum `m = j` SUBST1_TAC >> simp[]) >>
     `MEM i.inst_id (MAP (\i. i.inst_id) (fn_insts f0))` by
       (simp[MEM_MAP] >> qexists_tac `i` >> simp[]) >>
     metis_tac[]) >>
  `DROP t.vs_inst_idx b.bb_instructions = chunk ++ FLAT (DROP (SUC s.vs_inst_idx) cs)` by
    (qpat_assum `b.bb_instructions = FLAT cs` (fn th => once_rewrite_tac[th]) >>
     `cs = TAKE s.vs_inst_idx cs ++ (chunk :: DROP (SUC s.vs_inst_idx) cs)` by
       metis_tac[TAKE_DROP, DROP_CONS_EL] >>
     qpat_assum `cs = _ ++ _` (fn th => CONV_TAC (LHS_CONV (RAND_CONV (RAND_CONV (REWR_CONV th))))) >>
     qpat_assum `t.vs_inst_idx = _` (fn th => once_rewrite_tac[th]) >>
     simp_tac bool_ss [FLAT_APPEND, FLAT, DROP_LENGTH_APPEND]) >>
  `is_terminator i.inst_opcode ==> pre = [] /\ post = []` by
    (fs[ao_place_def] >> Cases_on `pre` >> Cases_on `post` >> fs[]) >>
  `is_terminator j.inst_opcode <=> is_terminator i.inst_opcode` by
    (fs[ao_place_def, EVERY_MEM] >> metis_tac[MEM_APPEND, MEM]) >>
  `(!e. step_inst k ctx i s <> Error e) ==>
    lift_result (\u v. ~is_terminator i.inst_opcode ==>
                        ao_cmp_exec_chunk k ctx chunk t = OK v)
      (execution_equiv UNIV) (execution_equiv UNIV)
      (step_inst k ctx i s)
      (if is_terminator i.inst_opcode then step_inst k ctx j t
       else ao_cmp_exec_chunk k ctx chunk t)` by
    (strip_tac >>
     qpat_x_assum `ao_place _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [ao_place_def]) >>
     qpat_x_assum `!n k u v. _ ==> (_ ==> lift_result _ _ _ _ _) /\ _`
       (qspecl_then [`n`,`k`,`s`,`t`] mp_tac) >>
     simp[] >> Cases_on `is_terminator i.inst_opcode`
     >- (simp[ao_cmp_exec_chunk_single] >>
         Cases_on `step_inst k ctx i s` >> Cases_on `step_inst k ctx j t` >>
         simp[lift_result_def]) >>
     Cases_on `step_inst k ctx i s` >>
     Cases_on `ao_cmp_exec_chunk k ctx (pre ++ [j] ++ post) t` >> simp[lift_result_def]) >>
  `!x. def_available_at f0 bb (SOME i) x ==> x IN FDOM t.vs_vars` by
    (rpt strip_tac >>
     `sue_boundary_defined f0 bb s.vs_inst_idx s` by
       metis_tac[ao_source_prefix_defined, ao_place_inv_def] >>
     drule_all ao_entry_available >> strip_tac >>
     fs[lookup_var_def, ao_value_rel_def] >>
     metis_tac[ao_main_lookup_defined, finite_mapTheory.FLOOKUP_DEF, optionTheory.OPTION_MAP_EQ_NONE]) >>
  `?u. ao_cmp_exec_chunk k ctx pre t = OK u /\ ao_same_frame t u /\
       !x. MEM x (fn_ir_vars f0) ==> lookup_var x t = lookup_var x u` by
    (mp_tac (Q.SPECL [`pre`,`t`] (Q.INST [`V` |-> `set (fn_ir_vars f0)`] ao_entry_pre_steps)) >>
     impl_tac >-
       (conj_tac
        >- (fs[EVERY_MEM, ao_place_def] >> rpt strip_tac >>
            metis_tac[MEM_APPEND, MEM, LENGTH_EQ_NUM_compute, NOT_CONS_NIL]) >>
        rpt strip_tac >>
        qpat_x_assum `ao_place _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [ao_place_def]) >>
        `(EL a pre).inst_opcode <> PHI` by
          (fs[EVERY_MEM] >> metis_tac[EL_MEM, MEM_APPEND, MEM]) >>
        qpat_x_assum `!m. m < LENGTH chunk ==> _` (qspec_then `a` mp_tac) >>
        impl_tac >- (simp[] >> decide_tac) >>
        simp[EL_APPEND_EQN] >> disch_then (qspec_then `x` mp_tac) >>
        simp[] >> strip_tac
        >- metis_tac[] >>
        disj2_tac >> qexists_tac `h` >>
        `h < LENGTH pre` by decide_tac >> fs[]) >>
     simp[]) >>
  `IS_PREFIX (gas_events_step k ctx owner j u) (gas_events_step k ctx owner i s) /\
   ((!e. step_inst k ctx i s <> Error e) ==>
    gas_events_step k ctx owner j u = gas_events_step k ctx owner i s)` by
    (Cases_on `i.inst_opcode = GAS \/ i.inst_opcode = INVOKE \/
               j.inst_opcode = GAS \/ j.inst_opcode = INVOKE`
     >- (`MEM j (fn_insts g)` by metis_tac[MEM, MEM_APPEND] >>
         `j = i \/ ?dfg. j = ao_resolve_iszero_inst
           (ao_live_targets dfg (ao_compute_fn_iszero_targets f0)) i` by metis_tac[] >>
         `j.inst_opcode = i.inst_opcode` by metis_tac[ao_resolve_iszero_inst_fields] >>
         `ao_same_frame s u` by metis_tac[ao_entry_frame_trans] >>
         `ao_fold_shape f0 s0 (truthy UNION flipped) rest g supply` by fs[ao_place_inv_def] >>
         `s0.vs_prev_bb = NONE /\
           (!i x. MEM i (fn_insts f0) /\ MEM x i.inst_outputs ==> lookup_var x s0 = NONE)` by
           (fs[ao_fold_shape_def] >> metis_tac[]) >>
         `MEM i bb.bb_instructions` by metis_tac[EL_MEM] >>
         `!x. MEM (Var x) j.inst_operands ==> lookup_var x u = lookup_var x s` by
           (mp_tac (Q.INST [`s0` |-> `s0`, `rest` |-> `rest`, `supply` |-> `supply`]
              ao_entry_event_reads) >> impl_tac >- (simp[] >> metis_tac[]) >> simp[]) >>
         mp_tac (Q.INST [`t` |-> `u`, `inst` |-> `i`, `bb` |-> `bb`, `f0` |-> `f0`,
           `n` |-> `n`, `s0` |-> `s0`] ao_main_resolved_events) >> simp[] >> metis_tac[]) >>
     fs[gas_events_step_def]) >>
  mp_tac (Q.INST [`chunk` |-> `chunk`, `bb'` |-> `b`,
    `rest` |-> `FLAT (DROP (SUC s.vs_inst_idx) cs)`,
    `R` |-> `\u v. ~is_terminator i.inst_opcode ==>
                     ao_cmp_exec_chunk k ctx chunk t = OK v`]
    ao_chunk_event_boundary_wide) >>
  impl_tac >-
    (simp[] >> conj_tac
     >- (disj1_tac >> qexistsl_tac [`pre`,`post`,`u`] >>
         fs[ao_place_def, EVERY_MEM] >> metis_tac[MEM_APPEND, MEM, LENGTH_EQ_NUM_compute]) >>
     Cases_on `?e. step_inst k ctx i s = Error e` >> fs[] >>
     qpat_assum `chunk = pre ++ [j] ++ post` (fn th => once_rewrite_tac[GSYM th]) >>
     first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `event_suffix` strip_assume_tac) >>
  qexists_tac `event_suffix` >> simp[] >>
  Cases_on `step_inst k ctx i s` >> fs[] >>
  Cases_on `is_terminator i.inst_opcode` >> fs[] >> metis_tac[]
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
Triviality ao_entry_chunk_nonoutput:
  !xs s t. ao_cmp_exec_chunk k ctx xs s = OK t /\
    EVERY (\i. ~is_terminator i.inst_opcode /\ ~MEM x i.inst_outputs) xs ==>
    lookup_var x t = lookup_var x s
Proof
  Induct >> simp[ao_cmp_exec_chunk_def] >> rpt gen_tac >> strip_tac >>
  Cases_on `step_inst k ctx h s` >> gvs[] >>
  first_x_assum drule_all >> simp[lookup_var_def] >> strip_tac >>
  metis_tac[REWRITE_RULE [lookup_var_def] venomInstPropsTheory.step_preserves_non_output_vars]
QED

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
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`bb'` |-> `b`,
    `R` |-> `\xs u v. ao_source_prefix ctx f0 s0 n k F u /\
    u.vs_current_bb = s.vs_current_bb /\ EVERY (\i. i.inst_opcode <> PHI) xs /\
    v.vs_inst_idx = LENGTH (FLAT (TAKE u.vs_inst_idx (cs:instruction list list))) /\ ao_same_frame u v /\
    !x. MEM x (fn_ir_vars f0) ==>
        ao_value_rel truthy flipped x (lookup_var x u) (lookup_var x v)`]
    ao_block_event_prefix) >>
  BETA_TAC >>
  impl_tac >- (
    map_every qx_gen_tac [`i`, `xs`, `u0`, `v0`] >>
    disch_then (map_every assume_tac o CONJUNCTS) >>
    imp_res_tac get_instruction_drop >> fs[] >>
    `?extra. gas_events_block k ctx owner b v0 =
      gas_events_step k ctx owner i u0 ++ extra /\
      case step_inst k ctx i u0 of
        OK u => if is_terminator i.inst_opcode then extra = [] else
          ?v. ao_cmp_exec_chunk k ctx (EL u0.vs_inst_idx cs) v0 = OK v /\
              extra = gas_events_block k ctx owner b v
      | Error _ => T | _ => extra = []` by
      (mp_tac (Q.INST [`s` |-> `u0`, `t` |-> `v0`] ao_place_chunk_events) >>
       simp[] >> disch_then irule >> first_assum ACCEPT_TAC) >>
    qexists_tac `extra` >> simp[] >>
    Cases_on `step_inst k ctx i u0` >> gvs[] >>
    Cases_on `is_terminator i.inst_opcode` >> gvs[] >>
    rename1 `step_inst k ctx i u0 = OK u` >>
    rename1 `ao_cmp_exec_chunk k ctx (EL u0.vs_inst_idx cs) v0 = OK v` >>
    qexists_tac `v` >> simp[] >>
    `u0.vs_inst_idx < LENGTH cs /\ EL u0.vs_inst_idx bb.bb_instructions = i` by
      fs[get_instruction_def, LIST_REL_EL_EQN] >>
    `ao_place ctx f0 s0 (ao_value_rel truthy flipped) bb i (EL u0.vs_inst_idx cs)` by
      metis_tac[LIST_REL_EL_EQN] >>
    `u.vs_current_bb = u0.vs_current_bb` by
      metis_tac[venomInstPropsTheory.step_preserves_control_flow] >>
    `ao_source_prefix ctx f0 s0 n k F (u with vs_inst_idx := SUC u0.vs_inst_idx)` by
      metis_tac[ao_source_prefix_rules] >>
    `EVERY (\j. ~is_terminator j.inst_opcode) (EL u0.vs_inst_idx cs)` by
      fs[ao_place_def, EVERY_MEM] >>
    `v.vs_inst_idx = LENGTH (FLAT (TAKE (SUC u0.vs_inst_idx) cs))` by
      (drule_all ao_cmp_exec_chunk_index >> simp[rich_listTheory.TAKE_SUC, FLAT_APPEND]) >>
    `ao_same_frame u v /\ !x. MEM x i.inst_outputs ==>
      ao_value_rel truthy flipped x (lookup_var x u) (lookup_var x v)` by
      (qpat_x_assum `ao_place _ _ _ _ _ _ _` mp_tac >> simp[ao_place_def] >>
       disch_then (qspecl_then [`n`, `k`, `u0`, `v0`] mp_tac o last o CONJUNCTS) >>
       simp[lift_result_def] >> metis_tac[]) >>
    fs[] >> conj_tac >- fs[ao_same_frame_def, state_equiv_def, execution_equiv_def] >>
    rpt strip_tac >> Cases_on `MEM x i.inst_outputs`
    >- fs[lookup_var_def] >>
    `lookup_var x u = lookup_var x u0` by metis_tac[venomInstPropsTheory.step_preserves_non_output_vars] >>
    `lookup_var x v = lookup_var x v0` by
      (irule ao_entry_chunk_nonoutput >> goal_assum (drule_at Any) >>
       fs[ao_place_def, EVERY_MEM] >> metis_tac[]) >>
    fs[lookup_var_def]) >>
  disch_then (qspecl_then [`DROP s.vs_inst_idx bb.bb_instructions`, `s`, `t`] mp_tac) >>
  simp[]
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
Triviality ao_entry_lookup_pair:
  !xs ys. LIST_REL (\a b. b.bb_label = a.bb_label /\ R a b) xs ys /\
    lookup_block l xs = SOME a ==>
    ?b. lookup_block l ys = SOME b /\ R a b
Proof
  Induct >> simp[LIST_REL_CONS1, lookup_block_def, FIND_thm] >>
  rpt strip_tac >> gvs[FIND_thm, lookup_block_def] >>
  rename1 `R h b` >> Cases_on `b.bb_label = l` >> gvs[] >> metis_tac[]
QED

Triviality ao_entry_phi_chunk_length:
  !xs cs. LIST_REL (\i c. c <> [] /\
     (i.inst_opcode = PHI ==> LENGTH c = 1)) xs cs ==>
    LENGTH (FLAT (TAKE (phi_prefix_length xs) cs)) = phi_prefix_length xs
Proof
  Induct >> simp[LIST_REL_CONS1, phi_prefix_length_def] >>
  rpt strip_tac >> Cases_on `h.inst_opcode = PHI` >>
  fs[phi_prefix_length_def, TAKE_def, LENGTH_APPEND]
QED

Triviality ao_main_run_events:
  wf_function f0 /\ wf_ssa f0 /\ fn_inst_wf f0 /\ all_reachable f0 /\
  ao_place_inv ctx f0 s0 truthy flipped rest g supply /\
  ao_event_sites ctx f0 g ==>
  ?extra. gas_events_blocks fuel ctx g s0 =
          gas_events_blocks fuel ctx f0 s0 ++ extra /\
    ((?ir u. run_blocks fuel ctx f0 s0 = IntRet ir u) \/
     (?u. run_blocks fuel ctx f0 s0 = Halt u) ==> extra = [])
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  irule ao_run_event_prefix >> simp[] >>
  qexists_tac `\k s t. ao_source_prefix ctx f0 s0 fuel k T s /\ ao_same_frame s t /\
    !x. MEM x (fn_ir_vars f0) ==>
      ao_value_rel truthy flipped x (lookup_var x s) (lookup_var x t)` >>
  BETA_TAC >> simp[] >>
  reverse conj_tac >-
    (simp[ao_source_prefix_rules, ao_same_frame_def, stateEquivProofsTheory.state_equiv_refl] >>
     rpt strip_tac >> Cases_on `x IN flipped` >> simp[ao_value_rel_def] >-
       (`lookup_var x s0 = NONE` by
          (fs[ao_place_inv_def, ao_fold_shape_def] >> metis_tac[]) >> simp[]) >>
     Cases_on `lookup_var x s0` >> simp[ao_main_lookup_def]) >>
  map_every qx_gen_tac [`k`, `s`, `t`, `bb`, `p`] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `t.vs_current_bb = s.vs_current_bb` by fs[ao_same_frame_def, state_equiv_def] >>
  `?b cs. lookup_block s.vs_current_bb g.fn_blocks = SOME b /\
         b.bb_instructions = FLAT cs /\
         LIST_REL (ao_place ctx f0 s0 (ao_value_rel truthy flipped) bb)
           bb.bb_instructions cs` by
    (mp_tac (Q.SPECL [`f0.fn_blocks`, `g.fn_blocks`] (Q.INST
       [`l` |-> `s.vs_current_bb`, `a` |-> `bb`,
        `R` |-> `\d e. ?cs. e.bb_instructions = FLAT cs /\
          LIST_REL (ao_place ctx f0 s0 (ao_value_rel truthy flipped) d) d.bb_instructions cs`]
       ao_entry_lookup_pair)) >> BETA_TAC >> simp[] >>
     impl_tac >-
       (fs[ao_place_inv_def, ao_fold_shape_def, LIST_REL_CONJ] >>
        irule LIST_REL_mono >> goal_assum (drule_at Any) >>
        rpt gen_tac >> BETA_TAC >> strip_tac >> rename1 `y.bb_instructions = FLAT cl` >> qexists_tac `cl` >> simp[] >> RULE_ASSUM_TAC (CONV_RULE (DEPTH_CONV ETA_CONV)) >> first_assum ACCEPT_TAC) >>
     metis_tac[]) >>
  drule_all ao_place_inv_block_step >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `!p. eval_phis _ _ = OK p ==> _` drule >> strip_tac >>
  `LENGTH (FLAT (TAKE (phi_prefix_length bb.bb_instructions) cs)) =
    phi_prefix_length bb.bb_instructions` by
    (irule ao_entry_phi_chunk_length >> irule LIST_REL_mono >>
     goal_assum (drule_at Any) >> simp[ao_place_def] >> metis_tac[]) >>
  imp_res_tac ao_source_prefix_phi_handoff >>
  `p.vs_current_bb = s.vs_current_bb` by metis_tac[eval_phis_preserves_current_bb] >>
  `EVERY (\i. i.inst_opcode <> PHI)
      (DROP (phi_prefix_length bb.bb_instructions) bb.bb_instructions)` by
    metis_tac[ao_main_block_nonphi_suffix, wf_function_def, venomExecProofsTheory.lookup_block_MEM] >>
  qspecl_then [] mp_tac (Q.INST
    [`s` |-> `p with vs_inst_idx := phi_prefix_length bb.bb_instructions`,
     `t` |-> `q with vs_inst_idx := phi_prefix_length b.bb_instructions`,
     `owner` |-> `f0.fn_name`, `n` |-> `fuel`]
    ao_main_block_events) >>
  impl_tac >-
    (simp[] >> rpt conj_tac >> (TRY (first_assum ACCEPT_TAC)) >>
     fs[ao_same_frame_def, state_equiv_def, execution_equiv_def, lookup_var_def]) >>
  strip_tac >>
  qexists_tac `b` >> qexists_tac `q` >> qexists_tac `extra` >> simp[] >>
  `!e. exec_block k ctx bb (p with vs_inst_idx := phi_prefix_length bb.bb_instructions)
       <> Error e <=> run_block k ctx bb s <> Error e` by simp[run_block_def] >>
  Cases_on `run_block k ctx bb s` >> gvs[lift_result_def] >>
  Cases_on `run_block k ctx b t` >> gvs[lift_result_def] >>
  fs[ao_same_frame_def, state_equiv_def, execution_equiv_def]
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
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `f0 = ao_offset_function fn` >>
  qabbrev_tac `ra = range_analyze fn` >>
  Cases_on `FOLDL (ao_visit ra (ao_compute_fn_iszero_targets f0))
     (f0,sp) (ao_places f0)` >> rename1 `_ = (g,sp1)` >>
  qpat_x_assum `ao_transform_function_supply _ _ = _` mp_tac >>
  simp[ao_transform_function_supply_def, GSYM markerTheory.Abbrev_def] >> strip_tac >>
  `wf_function f0 /\ wf_ssa f0 /\ fn_inst_wf f0 /\ all_reachable f0` by
    metis_tac[ao_offset_function_well_formed, ao_offset_function_ssa,
              ao_offset_function_inst_wf, ao_offset_all_reachable, markerTheory.Abbrev_def] >>
  `EVERY o2_label_positions_ok (fn_insts f0) /\ ir_supply_covers_fn sp f0` by
    metis_tac[ao_offset_function_coverage, ao_offset_function_label_contract, markerTheory.Abbrev_def] >>
  `ao_ranges_sound ctx f0 s ra` by
    (fs[fn_entry_state_def, Abbr `ra`, Abbr `f0`] >>
     mp_tac (Q.INST [`s0` |-> `s`] ao_offset_ranges_sound) >> simp[lookup_var_def]) >>
  `ao_place_inv ctx f0 s {} {} (ao_places f0) f0 sp` by
    (irule ao_place_inv_start >>
     fs[fn_entry_state_def, lookup_var_def] >>
     qpat_assum `Abbrev (f0 = _)` (fn th =>
       once_rewrite_tac[REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
     simp[ao_offset_entry_label]) >>
  `ao_event_sites ctx f0 f0` by metis_tac[ao_event_sites_start, wf_function_def] >>
  `ao_visit_tracks ctx f0 s ra (K T)` by
    metis_tac[ao_visit_tracks_all, ao_visit_comparator_tracks] >>
  qspecl_then [`ao_places f0`, `{}`, `{}`, `f0`, `sp`, `g`, `sp1`] mp_tac
    (Q.INST [`s0` |-> `s`] ao_fold_tracks) >>
  BETA_TAC >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`truthy1`, `flipped1`] strip_assume_tac) >>
  qspecl_then [`ao_places f0`, `{}`, `{}`, `f0`, `sp`, `g`, `sp1`] mp_tac
    (Q.INST [`s0` |-> `s`] ao_fold_event_sites) >>
  BETA_TAC >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then assume_tac >>
  mp_tac (Q.INST [`s0` |-> `s`, `rest` |-> `[]`, `supply` |-> `sp1`,
                  `truthy` |-> `truthy1`, `flipped` |-> `flipped1`] ao_main_run_events) >>
  impl_tac >- rpt (first_assum ACCEPT_TAC ORELSE conj_tac) >>
  (qpat_assum `fn' = _` (fn th => once_rewrite_tac [th]) ORELSE
   qpat_assum `_ = fn'` (fn th => once_rewrite_tac [GSYM th])) >>
  simp[Abbr `f0`, ao_offset_events, ao_offset_run_blocks, ao_post_flip_events]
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
