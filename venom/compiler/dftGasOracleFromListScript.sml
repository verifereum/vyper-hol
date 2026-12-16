(*
 * A run that reads GAS from the state's reading list is a run of the oracle
 * semantics (dftGasOracleDefs): its GAS events, named by place, get the
 * readings the list run consumes there. The oracle also assigns readings
 * to the GAS sites after a stop, up to the next INVOKE.
 *
 * TOP-LEVEL:
 *   gas_oracle_from_list - the oracle of a list run
 *)
Theory dftGasOracleFromList
Ancestors
  dftGasAheadDefs dftGasOracleDefs contextRawReachable o1PassContract venomExecSemantics
  dftGasFromListLocator dftGasFromListContextReach
  dftGasFromListReplay dftGasFromListTraceDefs dftGasFromListTraceNames
  dftGasFromListTracePrefix dftGasFromListReadings dftGasFromListLookup gasOracleReplay
  venomExecProofs venomInst venomInstProofs venomWf opcodeClass list rich_list
  arithmetic pair pred_set alist

Definition ahead_events_def[local]:
  (ahead_events (p:(num # num) list) (d:num) [] (rs:bytes32 list) = []) /\
  (ahead_events p d (i::is) rs =
    if i.inst_opcode = INVOKE then []
    else if i.inst_opcode = GAS then
      ((p,d,i.inst_id),(case rs of [] => 0w | r::_ => r)) ::
      ahead_events p d is (DROP 1 rs)
    else ahead_events p d is rs)
End

Triviality ahead_events_el:
  !is p d rs m. m < LENGTH is /\
    (EL m is).inst_opcode = GAS /\
    EVERY (\i. i.inst_opcode <> INVOKE) (TAKE m is) ==>
    MEM ((p,d,(EL m is).inst_id),
      case DROP (LENGTH (FILTER (\i. i.inst_opcode = GAS) (TAKE m is))) rs of
        [] => 0w | r::_ => r) (ahead_events p d is rs)
Proof
  Induct >> simp[] >> rpt gen_tac >> Cases_on `m` >>
  simp[ahead_events_def] >>
  Cases_on `h.inst_opcode = INVOKE` >> simp[] >>
  Cases_on `h.inst_opcode = GAS` >> simp[ADD1] >> strip_tac
  >- (DISJ2_TAC >> rewrite_tac[GSYM DROP_DROP_T] >> first_x_assum irule >> simp[]) >>
  first_x_assum irule >> simp[]
QED

Triviality ahead_events_key:
  !is rs p d e w. MEM (e,w) (ahead_events p d is rs) ==>
  ?i. MEM i is /\ e = (p,d,i.inst_id)
Proof
  Induct >> simp[ahead_events_def] >> rpt gen_tac >>
  Cases_on `h.inst_opcode = INVOKE` >> simp[] >>
  Cases_on `h.inst_opcode = GAS` >> simp[] >> metis_tac[]
QED

Triviality ahead_events_ids:
  !is rs p d. ALL_DISTINCT (MAP (\i. i.inst_id) is) ==>
    ALL_DISTINCT (MAP FST (ahead_events p d is rs))
Proof
  Induct >> simp[ahead_events_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `h.inst_opcode = INVOKE` >> simp[] >>
  Cases_on `h.inst_opcode = GAS` >> simp[] >>
  simp[MEM_MAP] >> rpt strip_tac >>
  Cases_on `y` >> fs[] >>
  drule ahead_events_key >> strip_tac >> gvs[MEM_MAP] >> metis_tac[]
QED

Triviality ahead_events_words:
  !is rs p d.
    MAP SND (ahead_events p d is rs) =
      gas_prefix (LENGTH (ahead_events p d is rs)) rs
Proof
  Induct >> simp[ahead_events_def] >> rpt gen_tac >>
  Cases_on `h.inst_opcode = INVOKE` >> simp[] >>
  Cases_on `h.inst_opcode = GAS` >> simp[] >>
  Cases_on `rs` >> simp[gas_prefix_suc]
QED

Triviality ahead_events_agree:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  EVERY (\(e,w). orc e = w)
    (ahead_events p d (DROP s.vs_inst_idx bb.bb_instructions) s.vs_gas_readings) ==>
  gas_ahead_agree orc p d fn s
Proof
  rw[gas_ahead_agree_def] >> fs[] >>
  qspecl_then [`DROP s.vs_inst_idx bb.bb_instructions`, `p`, `d`,
               `s.vs_gas_readings`, `m - s.vs_inst_idx`] mp_tac ahead_events_el >>
  simp[LENGTH_DROP, EL_DROP] >>
  imp_res_tac EVERY_MEM >>
  strip_tac >>
  first_x_assum drule >> simp[]
QED

Triviality ahead_terminator:
  bb_well_formed bb /\ get_instruction bb s.vs_inst_idx = SOME i /\
  is_terminator i.inst_opcode ==>
  DROP s.vs_inst_idx bb.bb_instructions = [i]
Proof
  rw[get_instruction_def, bb_well_formed_def] >> gvs[] >>
  `s.vs_inst_idx = PRE (LENGTH bb.bb_instructions)` by metis_tac[] >>
  `DROP s.vs_inst_idx bb.bb_instructions =
   EL s.vs_inst_idx bb.bb_instructions :: DROP (SUC s.vs_inst_idx) bb.bb_instructions`
    by (irule DROP_CONS_EL >> simp[]) >>
  gvs[DROP_LENGTH_NIL, DECIDE ``idx < n /\ idx = PRE n ==> SUC idx = n``]
QED

(* A non-INVOKE stop supplies the remaining readings in this block.
   IntRet can return to a caller that still needs those readings. *)
Definition ahead_visit_def[local]:
  ahead_visit (((p,d,id),fn,i,s):list_visit) =
    if i.inst_opcode <> INVOKE /\ ~(?u. step_inst_base i s = OK u) /\
      ~(?r u. step_inst_base i s = IntRet r u) then
      case lookup_block s.vs_current_bb fn.fn_blocks of
        NONE => visit_gas ((p,d,id),fn,i,s)
      | SOME bb =>
          ahead_events p d (DROP s.vs_inst_idx bb.bb_instructions) s.vs_gas_readings
    else visit_gas ((p,d,id),fn,i,s)
End

Overload ahead_trace[local] = ``\xs. FLAT (MAP ahead_visit xs)``

Triviality ahead_trace_append[simp]:
  ahead_trace (xs ++ ys) = ahead_trace xs ++ ahead_trace ys
Proof
  simp[MAP_APPEND, FLAT_APPEND]
QED

Triviality ahead_successor_agree:
  get_instruction bb s.vs_inst_idx = SOME i /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
  step_inst fuel ctx i s = OK t /\
  EVERY (\(e,w). orc e = w) (visit_gas ((p,d,i.inst_id),fn,i,s)) /\
  EVERY (\(e,w). orc e = w)
    (ahead_events p d (DROP (SUC s.vs_inst_idx) bb.bb_instructions) t.vs_gas_readings) ==>
  EVERY (\(e,w). orc e = w)
    (ahead_events p d (DROP s.vs_inst_idx bb.bb_instructions) s.vs_gas_readings)
Proof
  strip_tac >>
  `t.vs_gas_readings = DROP (if i.inst_opcode = GAS then 1 else 0) s.vs_gas_readings` by
    (mp_tac (cj 1 gasCountTheory.gas_count_suffix) >>
     disch_then (qspecl_then [`fuel`,`ctx`,`i`,`s`] mp_tac) >>
     simp[gasCountTheory.gas_count_suffix_def, Once gasCountTheory.gas_count_step_def]) >>
  `DROP s.vs_inst_idx bb.bb_instructions = i :: DROP (SUC s.vs_inst_idx) bb.bb_instructions` by
    (gvs[get_instruction_def] >> irule DROP_CONS_EL >> simp[]) >>
  Cases_on `i.inst_opcode = GAS` >> gvs[ahead_events_def, visit_gas_def]
QED

Triviality ahead_trace_member:
  MEM ((p,d,id),w) (ahead_trace vs) ==>
  ?id' fn i s. MEM ((p,d,id'),fn,i,s) vs /\
               MEM ((p,d,id),w) (ahead_visit ((p,d,id'),fn,i,s))
Proof
  simp[MEM_FLAT, MEM_MAP] >> rpt strip_tac >>
  rename1 `MEM v vs` >> PairCases_on `v` >>
  rename1 `MEM (key,fn,i,s) vs` >> PairCases_on `key` >>
  fs[ahead_visit_def, AllCaseEqs(), visit_gas_def] >>
  rpt strip_tac >> gvs[visit_gas_def, AllCaseEqs()] >>
  imp_res_tac ahead_events_key >> gvs[] >>
  rename1 `MEM ((_,_,vid),src,ins,st) vs` >>
  qexistsl_tac [`vid`,`src`,`ins`,`st`] >> simp[]
QED

Triviality ahead_trace_step_frame:
  MEM ((q,k,id),w) (ahead_trace (trace_step p d fuel ctx fn i s)) ==>
  frame_below ((d,i.inst_id)::p) q
Proof
  strip_tac >> drule ahead_trace_member >> strip_tac >>
  mp_tac (cj 1 trace_regions) >> simp[EVERY_MEM] >> metis_tac[FST]
QED

Triviality ahead_trace_blocks_region:
  MEM (e,w) (ahead_trace (trace_blocks p d fuel ctx fn s)) ==>
  later_region p d e
Proof
  PairCases_on `e` >> strip_tac >> drule ahead_trace_member >> strip_tac >>
  drule trace_blocks_region >> simp[later_region_def]
QED

Triviality ahead_trace_block_root:
  MEM ((p,d,id),fn',i,t) (trace_block p d fuel ctx fn bb s) ==>
  s.vs_inst_idx <= t.vs_inst_idx /\ t.vs_current_bb = s.vs_current_bb /\ fn' = fn
Proof
  map_every qid_spec_tac [`id`,`fn'`,`i`,`t`] >>
  measureInduct_on `LENGTH bb.bb_instructions - s.vs_inst_idx` >>
  gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `get_instruction bb s.vs_inst_idx` >-
    (qpat_x_assum `MEM _ (trace_block _ _ _ _ _ _ _)`
       (mp_tac o ONCE_REWRITE_RULE [cj 2 trace_defs]) >> simp[]) >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME inst` >>
  qpat_x_assum `MEM _ (trace_block _ _ _ _ _ _ _)`
    (mp_tac o ONCE_REWRITE_RULE [cj 2 trace_defs]) >>
  simp[MEM_APPEND] >>
  strip_tac >> gvs[]
  >- (mp_tac (Q.INST [`id` |-> `id`] trace_step_not_root) >>
      simp[MEM_MAP] >> metis_tac[FST]) >>
  Cases_on `step_inst fuel ctx inst s` >> gvs[] >>
  rename1 `step_inst fuel ctx inst s = OK u` >>
  Cases_on `is_terminator inst.inst_opcode` >> gvs[] >>
  drule_all step_preserves_control_flow >> strip_tac >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions` by gvs[get_instruction_def] >>
  first_x_assum (qspec_then `SUC s.vs_inst_idx` mp_tac) >>
  impl_tac >- decide_tac >>
  disch_then (qspec_then `u with vs_inst_idx := SUC s.vs_inst_idx` mp_tac) >>
  simp[] >>
  disch_then (qspecl_then [`t`,`i`,`fn'`,`id`] mp_tac) >>
  simp[] >> decide_tac
QED

Triviality ahead_trace_block_region:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  MEM (e,w) (ahead_trace (trace_block p d fuel ctx fn bb s)) ==>
  block_region p d (MAP (\i. i.inst_id) (DROP s.vs_inst_idx bb.bb_instructions)) e
Proof
  PairCases_on `e` >> strip_tac >> drule ahead_trace_member >> strip_tac >>
  drule trace_block_region >> simp[block_region_def] >>
  strip_tac >> gvs[] >>
  drule ahead_trace_block_root >> strip_tac >> gvs[] >>
  rename1 `MEM ((p,d,vid),fn,ins,t) (trace_block p d fuel ctx fn bb s)` >>
  gvs[ahead_visit_def, AllCaseEqs(), visit_gas_def] >>
  Cases_on `ins.inst_opcode <> INVOKE /\ (!u. step_inst_base ins t <> OK u) /\
            (!r u. step_inst_base ins t <> IntRet r u)` >-
    (gvs[] >> drule ahead_events_key >> strip_tac >> gvs[MEM_MAP] >>
     rename1 `MEM candidate (DROP t.vs_inst_idx bb.bb_instructions)` >>
     qexists_tac `candidate` >> simp[] >>
     `DROP t.vs_inst_idx bb.bb_instructions =
      DROP (t.vs_inst_idx - s.vs_inst_idx) (DROP s.vs_inst_idx bb.bb_instructions)` by
       (simp[DROP_DROP_T] >> decide_tac) >>
     metis_tac[MEM_DROP_IMP]) >>
  Cases_on `ins.inst_opcode = GAS` >> gvs[]
QED

Triviality ahead_step_block_disjoint:
  lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
  ~MEM i.inst_id (MAP (\i. i.inst_id) (DROP t.vs_inst_idx bb.bb_instructions)) /\
  MEM (e,x) (ahead_trace (trace_step p d fuel ctx fn i s)) /\
  MEM (e,y) (ahead_trace (trace_block p d fuel ctx fn bb t)) ==> F
Proof
  PairCases_on `e` >> strip_tac >>
  drule ahead_trace_step_frame >> strip_tac >>
  drule_all ahead_trace_block_region >> strip_tac >>
  `block_region p d [i.inst_id] (e0,e1,e2)` by
    (irule below_call_region >> simp[]) >>
  metis_tac[block_regions_disjoint, MEM]
QED

Triviality ahead_block_keys:
  (!p d fuel ctx fn i s.
    EVERY (\f. EVERY (\bb. ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions))
              f.fn_blocks) ctx.ctx_functions ==>
    ALL_DISTINCT (MAP FST (ahead_trace (trace_step p d fuel ctx fn i s)))) /\
  (!p d fuel ctx fn bb s.
    EVERY (\f. EVERY (\bb. ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions))
              f.fn_blocks) ctx.ctx_functions /\
    ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
    ALL_DISTINCT (MAP FST (ahead_trace (trace_block p d fuel ctx fn bb s)))) /\
  (!p d fuel ctx fn s.
    EVERY (\f. EVERY (\bb. ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions))
              f.fn_blocks) ctx.ctx_functions /\
    EVERY (\bb. ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions)) fn.fn_blocks ==>
    ALL_DISTINCT (MAP FST (ahead_trace (trace_blocks p d fuel ctx fn s))))
Proof
  ho_match_mp_tac trace_defs_ind >> rpt conj_tac
  >- suspend "step"
  >- suspend "block"
  >> suspend "blocks"
QED

Resume ahead_block_keys[step]:
  rpt gen_tac >> strip_tac >> strip_tac >>
  simp[cj 1 trace_defs] >>
  rpt (COND_CASES_TAC >> fs[]) >>
  simp[AllCaseEqs()] >>
  Cases_on `decode_invoke i` >> simp[] >>
  rename1 `decode_invoke i = SOME xs` >> PairCases_on `xs` >>
  Cases_on `lookup_function xs0 ctx.ctx_functions` >> simp[] >>
  rename1 `lookup_function xs0 ctx.ctx_functions = SOME callee` >>
  Cases_on `eval_operands xs1 s` >> simp[] >>
  Cases_on `setup_callee callee x s` >> simp[] >>
  first_x_assum irule >> gvs[EVERY_MEM] >>
  metis_tac[lookup_function_MEM]
QED

Resume ahead_block_keys[block]:
  rpt gen_tac >> strip_tac >> strip_tac >>
  Cases_on `get_instruction bb s.vs_inst_idx` >- simp[Once (cj 2 trace_defs)] >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME i` >>
  drule remaining_ids_step >> strip_tac >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) (DROP s.vs_inst_idx bb.bb_instructions))`
    by (rewrite_tac[MAP_DROP] >> irule ALL_DISTINCT_DROP >> simp[]) >>
  gvs[] >>
  Cases_on `i.inst_opcode = INVOKE` >-
    (simp[Once (cj 2 trace_defs), ahead_visit_def, visit_gas_def,
          MAP_APPEND, ALL_DISTINCT_APPEND] >>
     Cases_on `step_inst fuel ctx i s` >> simp[] >>
     rename1 `step_inst fuel ctx i s = OK u` >>
     `~is_terminator i.inst_opcode` by simp[is_terminator_def] >>
     simp[is_terminator_def] >>
     drule_all step_preserves_control_flow >> strip_tac >>
     simp[MEM_MAP] >> rpt strip_tac >>
     PairCases_on `y` >> PairCases_on `y'` >> gvs[] >>
     imp_res_tac ahead_step_block_disjoint >> gvs[]) >>
  `trace_step p d fuel ctx fn i s = []` by simp[trace_step_noninvoke] >>
  Cases_on `?u. step_inst_base i s = OK u` >-
    (fs[step_inst_non_invoke] >>
     rename1 `step_inst_base i s = OK u` >>
     `step_inst fuel ctx i s = OK u` by simp[step_inst_non_invoke] >>
     simp[Once (cj 2 trace_defs), ahead_visit_def, visit_gas_def] >>
     Cases_on `is_terminator i.inst_opcode` >> simp[]
     >- (Cases_on `i.inst_opcode = GAS` >> simp[]) >>
     drule_all step_preserves_control_flow >> strip_tac >>
     Cases_on `i.inst_opcode = GAS` >> simp[] >>
     simp[MEM_MAP] >> rpt strip_tac >>
     PairCases_on `y` >> gvs[] >>
     imp_res_tac ahead_trace_block_region >>
     gvs[block_region_def, frame_not_below_self, frame_below_def]) >>
  `!u. step_inst fuel ctx i s <> OK u` by
    (simp[step_inst_non_invoke] >> metis_tac[]) >>
  `!u. step_inst_base i s <> OK u` by metis_tac[] >>
  simp[Once (cj 2 trace_defs), ahead_visit_def, step_inst_non_invoke] >>
  Cases_on `step_inst_base i s` >>
  Cases_on `i.inst_opcode = GAS` >> gvs[visit_gas_def] >>
  irule ahead_events_ids >> simp[]
QED

Resume ahead_block_keys[blocks]:
  rpt gen_tac >> strip_tac >> strip_tac >>
  Cases_on `fuel` >- simp[] >> rename1 `SUC k` >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks`
  >- simp[Once (cj 3 trace_defs)] >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions)` by
    (gvs[EVERY_MEM] >> metis_tac[FIND_MEM, lookup_block_def]) >>
  Cases_on `eval_phis s bb.bb_instructions` >> simp[Once (cj 3 trace_defs)] >>
  rename1 `eval_phis s bb.bb_instructions = OK sp` >>
  drule eval_phis_preserves_current_bb >> strip_tac >>
  simp[MAP_APPEND, ALL_DISTINCT_APPEND] >>
  Cases_on `run_block_non_phis k ctx bb
    (sp with vs_inst_idx := phi_prefix_length bb.bb_instructions)` >> simp[] >>
  rename1 `run_block_non_phis _ _ _ _ = OK t` >>
  Cases_on `t.vs_halted` >> simp[] >>
  simp[MEM_MAP] >> rpt strip_tac >>
  PairCases_on `y` >> PairCases_on `y'` >> gvs[] >>
  `lookup_block
    (sp with vs_inst_idx := phi_prefix_length bb.bb_instructions).vs_current_bb
    fn.fn_blocks = SOME bb` by simp[] >>
  drule_all ahead_trace_block_region >> strip_tac >>
  drule ahead_trace_blocks_region >> strip_tac >>
  metis_tac[block_later_disjoint]
QED

Finalise ahead_block_keys

Overload ahead_packet[local] = ``\normal gas expanded rs.
  (normal ==> expanded = gas) /\ (?pad. expanded = gas ++ pad) /\
  MAP SND expanded = gas_prefix (LENGTH expanded) rs``

Triviality ahead_packet_append:
  ahead_packet T xs xs' rs /\
  ahead_packet ok ys ys' (DROP (LENGTH xs) rs) ==>
  ahead_packet ok (xs ++ ys) (xs' ++ ys') rs
Proof
  simp[MAP_APPEND, gas_prefix_add, APPEND_ASSOC] >> metis_tac[]
QED

Triviality ahead_stop_packet:
  get_instruction bb s.vs_inst_idx = SOME i /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  i.inst_opcode <> INVOKE /\ ~(?u. step_inst_base i s = OK u) /\
  ~(?r u. step_inst_base i s = IntRet r u) ==>
  ahead_packet F (visit_gas ((p,d,i.inst_id),fn,i,s))
    (ahead_visit ((p,d,i.inst_id),fn,i,s)) s.vs_gas_readings
Proof
  strip_tac >>
  `DROP s.vs_inst_idx bb.bb_instructions = i :: DROP (SUC s.vs_inst_idx) bb.bb_instructions` by
    (gvs[get_instruction_def] >> irule DROP_CONS_EL >> simp[]) >>
  `!u. step_inst_base i s <> OK u` by metis_tac[] >>
  `!r u. step_inst_base i s <> IntRet r u` by metis_tac[] >>
  simp[ahead_visit_def] >> conj_tac >-
    (Cases_on `i.inst_opcode = GAS` >> simp[ahead_events_def, visit_gas_def]) >>
  simp[ahead_events_words]
QED

Triviality ahead_exec_block_case:
  get_instruction bb s.vs_inst_idx = SOME i ==>
  exec_block fuel ctx bb s =
    case step_inst fuel ctx i s of
      OK u => if is_terminator i.inst_opcode then if u.vs_halted then Halt u else OK u
              else exec_block fuel ctx bb (u with vs_inst_idx := SUC s.vs_inst_idx)
    | Halt u => Halt u
    | Abort a u => Abort a u
    | IntRet r u => IntRet r u
    | Error e => Error e
Proof
  simp[Once exec_block_def]
QED

Triviality ahead_gas_words:
  (!p d fuel ctx fn i s.
    ahead_packet (?u. step_inst fuel ctx i s = OK u)
      (visit_gas ((p,d,i.inst_id),fn,i,s) ++ trace_gas (trace_step p d fuel ctx fn i s))
      (visit_gas ((p,d,i.inst_id),fn,i,s) ++ ahead_trace (trace_step p d fuel ctx fn i s))
      s.vs_gas_readings) /\
  (!p d fuel ctx fn bb s.
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
    ahead_packet (?u. exec_block fuel ctx bb s = OK u \/ ?r. exec_block fuel ctx bb s = IntRet r u)
      (trace_gas (trace_block p d fuel ctx fn bb s))
      (ahead_trace (trace_block p d fuel ctx fn bb s)) s.vs_gas_readings) /\
  (!p d fuel ctx fn s.
    ahead_packet (?u. run_blocks fuel ctx fn s = OK u \/ ?ret. run_blocks fuel ctx fn s = IntRet ret u)
      (trace_gas (trace_blocks p d fuel ctx fn s))
      (ahead_trace (trace_blocks p d fuel ctx fn s)) s.vs_gas_readings)
Proof
  ho_match_mp_tac trace_defs_ind >> rpt conj_tac
  >- suspend "step"
  >- suspend "block"
  >> suspend "blocks"
QED

Resume ahead_gas_words[step]:
  rpt gen_tac >> strip_tac >>
  Cases_on `i.inst_opcode = GAS` >-
    (Cases_on `s.vs_gas_readings` >>
     simp[visit_gas_def, cj 1 trace_defs, gas_prefix_def] >> EVAL_TAC) >>
  simp[visit_gas_def, cj 1 trace_defs] >>
  Cases_on `i.inst_opcode = INVOKE` >> simp[] >>
  Cases_on `decode_invoke i` >> simp[] >>
  rename1 `decode_invoke i = SOME xs` >> PairCases_on `xs` >>
  Cases_on `lookup_function xs0 ctx.ctx_functions` >> simp[] >>
  rename1 `lookup_function xs0 ctx.ctx_functions = SOME callee` >>
  Cases_on `eval_operands xs1 s` >> simp[] >>
  Cases_on `setup_callee callee x s` >> simp[] >>
  rename1 `setup_callee callee _ s = SOME cs` >>
  `cs.vs_gas_readings = s.vs_gas_readings` by metis_tac[gas_setup_callee_readings] >>
  gvs[] >> simp[Once step_inst_def] >>
  Cases_on `run_blocks fuel ctx callee cs` >> gvs[] >>
  simp[AllCaseEqs()]
QED

Resume ahead_gas_words[block]:
  rpt gen_tac >> strip_tac >> strip_tac >>
  Cases_on `get_instruction bb s.vs_inst_idx`
  >- (`trace_block p d fuel ctx fn bb s = []` by simp[Once (cj 2 trace_defs)] >>
      simp[]) >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME i` >>
  drule trace_block_visit >> strip_tac >>
  drule ahead_exec_block_case >> strip_tac >>
  Cases_on `i.inst_opcode <> INVOKE /\ ~(?u. step_inst_base i s = OK u) /\
            ~(?r u. step_inst_base i s = IntRet r u)` >-
    (qpat_x_assum `_ <> INVOKE /\ _` strip_assume_tac >>
     drule_all ahead_stop_packet >> strip_tac >>
     `trace_step p d fuel ctx fn i s = []` by simp[trace_step_noninvoke] >>
     `!u. step_inst fuel ctx i s <> OK u` by
       (simp[step_inst_non_invoke] >> metis_tac[]) >>
     Cases_on `step_inst fuel ctx i s` >>
     gvs[step_inst_non_invoke]) >>
  `ahead_visit ((p,d,i.inst_id),fn,i,s) = visit_gas ((p,d,i.inst_id),fn,i,s)`
    by simp[ahead_visit_def] >>
  Cases_on `step_inst fuel ctx i s` >> simp[APPEND_ASSOC]
  >- (rename1 `step_inst fuel ctx i s = OK u` >>
      Cases_on `is_terminator i.inst_opcode` >> simp[]
      >- (`i.inst_opcode <> INVOKE` by
            (strip_tac >> fs[is_terminator_def]) >>
          `i.inst_opcode <> GAS` by (strip_tac >> fs[is_terminator_def]) >>
          simp[trace_step_noninvoke, visit_gas_def]) >>
      drule_all step_preserves_control_flow >> strip_tac >>
      `u.vs_gas_readings = DROP (gas_count_step fuel ctx i s) s.vs_gas_readings` by
        (mp_tac (cj 1 gasCountTheory.gas_count_suffix) >>
         disch_then (qspecl_then [`fuel`,`ctx`,`i`,`s`] mp_tac) >>
         simp[gasCountTheory.gas_count_suffix_def]) >>
      `ahead_packet
        (?v. exec_block fuel ctx bb (u with vs_inst_idx := SUC s.vs_inst_idx) = OK v \/
             ?r. exec_block fuel ctx bb (u with vs_inst_idx := SUC s.vs_inst_idx) = IntRet r v)
        ((visit_gas ((p,d,i.inst_id),fn,i,s) ++ trace_gas (trace_step p d fuel ctx fn i s)) ++
          trace_gas (trace_block p d fuel ctx fn bb (u with vs_inst_idx := SUC s.vs_inst_idx)))
        ((visit_gas ((p,d,i.inst_id),fn,i,s) ++ ahead_trace (trace_step p d fuel ctx fn i s)) ++
          ahead_trace (trace_block p d fuel ctx fn bb (u with vs_inst_idx := SUC s.vs_inst_idx)))
        s.vs_gas_readings` by
        (irule ahead_packet_append >> fs[cj 1 trace_gas_lengths] >>
         metis_tac[APPEND_11, APPEND_NIL]) >>
      gvs[APPEND_ASSOC] >> metis_tac[]) >>
  fs[] >>
  qpat_x_assum `step_inst fuel ctx i s = IntRet _ _` mp_tac >>
  simp[Once step_inst_def, AllCaseEqs()] >>
  strip_tac >> gvs[trace_step_noninvoke]
QED

Resume ahead_gas_words[blocks]:
  rpt gen_tac >> strip_tac >>
  Cases_on `fuel` >- simp[Once run_blocks_def] >>
  rename1 `SUC k` >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks`
  >- (`trace_blocks p d (SUC k) ctx fn s = []` by simp[Once (cj 3 trace_defs)] >>
      simp[]) >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` >>
  Cases_on `eval_phis s bb.bb_instructions`
  >- suspend "entered" >>
  `trace_blocks p d (SUC k) ctx fn s = []` by simp[Once (cj 3 trace_defs)] >>
  simp[]
QED

Resume ahead_gas_words[entered]:
  rename1 `eval_phis s bb.bb_instructions = OK sp` >>
  drule_all trace_blocks_enter >> strip_tac >>
  `run_blocks (SUC k) ctx fn s =
   case exec_block k ctx bb (sp with vs_inst_idx := phi_prefix_length bb.bb_instructions) of
     OK t => if t.vs_halted then Halt t else run_blocks k ctx fn t
   | IntRet r t => IntRet r t
   | r => r` by simp[Once run_blocks_def] >>
  drule eval_phis_preserves_current_bb >> strip_tac >>
  `sp.vs_gas_readings = s.vs_gas_readings` by metis_tac[gasCountTheory.gas_count_phis_ok] >>
  Cases_on `run_block_non_phis k ctx bb
    (sp with vs_inst_idx := phi_prefix_length bb.bb_instructions)` >> gvs[] >-
   (rename1 `run_block_non_phis _ _ _ _ = OK t` >>
    Cases_on `t.vs_halted` >> gvs[] >>
    `t.vs_gas_readings = DROP
      (gas_count_block k ctx bb (sp with vs_inst_idx := phi_prefix_length bb.bb_instructions))
      s.vs_gas_readings` by
      (mp_tac (cj 2 gasCountTheory.gas_count_suffix) >>
       disch_then (qspecl_then [`k`,`ctx`,`bb`,
         `sp with vs_inst_idx := phi_prefix_length bb.bb_instructions`] mp_tac) >>
       simp[gasCountTheory.gas_count_suffix_def]) >>
    `ahead_packet
      (?u. run_blocks k ctx fn t = OK u \/ ?r. run_blocks k ctx fn t = IntRet r u)
      (trace_gas (trace_block p (SUC d) k ctx fn bb
          (sp with vs_inst_idx := phi_prefix_length bb.bb_instructions)) ++
        trace_gas (trace_blocks p (SUC d) k ctx fn t))
      (ahead_trace (trace_block p (SUC d) k ctx fn bb
          (sp with vs_inst_idx := phi_prefix_length bb.bb_instructions)) ++
        ahead_trace (trace_blocks p (SUC d) k ctx fn t))
      s.vs_gas_readings` by
      (irule ahead_packet_append >> fs[cj 2 trace_gas_lengths] >>
       metis_tac[APPEND_11, APPEND_NIL]) >>
    gvs[APPEND_ASSOC] >> metis_tac[]) >>
  metis_tac[]
QED

Finalise ahead_gas_words

Overload agrees_words[local] = ``\orc. EVERY (\(e,w). orc e = w)``
Overload agrees_visits[local] =
  ``\orc. EVERY (\((p,d,id),fn,i,s). gas_ahead_agree orc p d fn s)``

Triviality ahead_intret_term:
  step_inst_base i s = IntRet ret t ==> is_terminator i.inst_opcode
Proof
  strip_tac >> drule step_inst_base_intret_opcodes >>
  strip_tac >> simp[is_terminator_def]
QED

Triviality ahead_trace_covers:
  (!p d fuel ctx fn i s.
    EVERY wf_function ctx.ctx_functions /\
    agrees_words orc (ahead_trace (trace_step p d fuel ctx fn i s)) ==>
    agrees_visits orc (trace_step p d fuel ctx fn i s)) /\
  (!p d fuel ctx fn bb s.
    EVERY wf_function ctx.ctx_functions /\ bb_well_formed bb /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    agrees_words orc (ahead_trace (trace_block p d fuel ctx fn bb s)) ==>
    agrees_words orc
      (ahead_events p d (DROP s.vs_inst_idx bb.bb_instructions) s.vs_gas_readings) /\
    agrees_visits orc (trace_block p d fuel ctx fn bb s)) /\
  (!p d fuel ctx fn s.
    EVERY wf_function ctx.ctx_functions /\ wf_function fn /\
    agrees_words orc (ahead_trace (trace_blocks p d fuel ctx fn s)) ==>
    agrees_visits orc (trace_blocks p d fuel ctx fn s))
Proof
  ho_match_mp_tac trace_defs_ind >> rpt conj_tac
  >- suspend "step"
  >- suspend "block"
  >> suspend "blocks"
QED

Resume ahead_trace_covers[step]:
  rpt gen_tac >> strip_tac >> strip_tac >>
  simp[cj 1 trace_defs] >>
  Cases_on `i.inst_opcode = INVOKE` >> simp[] >>
  Cases_on `decode_invoke i` >> simp[] >>
  rename1 `decode_invoke i = SOME xs` >> PairCases_on `xs` >>
  Cases_on `lookup_function xs0 ctx.ctx_functions` >> simp[] >>
  rename1 `lookup_function xs0 ctx.ctx_functions = SOME callee` >>
  Cases_on `eval_operands xs1 s` >> simp[] >>
  Cases_on `setup_callee callee x s` >> simp[] >>
  first_x_assum irule >> gvs[cj 1 trace_defs] >>
  metis_tac[lookup_wf_function]
QED

Resume ahead_trace_covers[block]:
  rpt gen_tac >> strip_tac >> strip_tac >>
  Cases_on `get_instruction bb s.vs_inst_idx` >-
    (`trace_block p d fuel ctx fn bb s = []` by simp[Once (cj 2 trace_defs)] >>
     `DROP s.vs_inst_idx bb.bb_instructions = []` by
       (irule DROP_LENGTH_TOO_LONG >> gvs[get_instruction_def]) >>
     simp[ahead_events_def]) >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME i` >>
  drule trace_block_visit >> strip_tac >>
  fs[EVERY_APPEND] >>
  `agrees_visits orc (trace_step p d fuel ctx fn i s)` by simp[] >>
  simp[] >>
  `agrees_words orc
    (ahead_events p d (DROP s.vs_inst_idx bb.bb_instructions) s.vs_gas_readings)`
    suffices_by
      (strip_tac >> simp[] >>
       conj_tac >- (irule ahead_events_agree >> simp[] >> metis_tac[]) >>
       Cases_on `step_inst fuel ctx i s` >> simp[] >>
       rename1 `step_inst fuel ctx i s = OK u` >>
       Cases_on `is_terminator i.inst_opcode` >> fs[] >>
       drule_all step_preserves_control_flow >> gvs[]) >>
  Cases_on `i.inst_opcode = INVOKE` >-
    (`DROP s.vs_inst_idx bb.bb_instructions = i :: DROP (SUC s.vs_inst_idx) bb.bb_instructions` by
       (gvs[get_instruction_def] >> irule DROP_CONS_EL >> simp[]) >>
     simp[ahead_events_def]) >>
  Cases_on `is_terminator i.inst_opcode` >-
    (`i.inst_opcode <> GAS` by (strip_tac >> fs[is_terminator_def]) >>
     drule_all ahead_terminator >> simp[ahead_events_def]) >>
  Cases_on `step_inst_base i s` >> fs[step_inst_non_invoke, ahead_visit_def]
  >- (rename1 `step_inst_base i s = OK u` >>
      `step_inst fuel ctx i s = OK u` by simp[step_inst_non_invoke] >>
      drule_all step_preserves_control_flow >> strip_tac >>
      irule ahead_successor_agree >> gvs[] >> metis_tac[]) >>
  gvs[] >> metis_tac[ahead_intret_term]
QED

Resume ahead_trace_covers[blocks]:
  rpt gen_tac >> strip_tac >> strip_tac >>
  Cases_on `fuel` >- simp[] >> rename1 `SUC k` >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks`
  >- simp[Once (cj 3 trace_defs)] >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` >>
  `bb_well_formed bb` by
    (fs[wf_function_def] >> metis_tac[FIND_MEM, lookup_block_def]) >>
  Cases_on `eval_phis s bb.bb_instructions` >> simp[Once (cj 3 trace_defs)] >>
  rename1 `eval_phis s bb.bb_instructions = OK sp` >>
  drule_all trace_blocks_enter >> strip_tac >>
  drule eval_phis_preserves_current_bb >> strip_tac >>
  fs[EVERY_APPEND] >>
  Cases_on `run_block_non_phis k ctx bb
    (sp with vs_inst_idx := phi_prefix_length bb.bb_instructions)` >> simp[] >>
  rename1 `run_block_non_phis _ _ _ _ = OK t` >>
  Cases_on `t.vs_halted` >> fs[] >> metis_tac[]
QED

Finalise ahead_trace_covers

Triviality ahead_context_properties:
  EVERY wf_function ctx.ctx_functions /\
  EVERY (\fn. EVERY (\bb. ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions))
                fn.fn_blocks) ctx.ctx_functions ==>
  (ahead_packet F (trace_gas (trace_context n ctx s))
    (ahead_trace (trace_context n ctx s)) s.vs_gas_readings) /\
  ALL_DISTINCT (MAP FST (ahead_trace (trace_context n ctx s))) /\
  (agrees_words orc (ahead_trace (trace_context n ctx s)) ==>
   agrees_visits orc (trace_context n ctx s))
Proof
  strip_tac >> simp[trace_context_def, trace_function_def] >>
  Cases_on `ctx.ctx_entry` >> simp[] >>
  rename1 `ctx.ctx_entry = SOME nm` >>
  Cases_on `lookup_function nm ctx.ctx_functions` >> simp[] >>
  rename1 `lookup_function nm ctx.ctx_functions = SOME fn` >>
  Cases_on `fn_entry_label fn` >> simp[] >>
  drule_all lookup_wf_function >> strip_tac >>
  `EVERY (\bb. ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions)) fn.fn_blocks` by
    (gvs[EVERY_MEM] >> metis_tac[lookup_function_MEM]) >>
  simp[cj 3 ahead_block_keys, cj 3 ahead_trace_covers] >>
  mp_tac (cj 3 ahead_gas_words) >>
  disch_then (qspecl_then [`[]`, `0`, `n`, `ctx`, `fn`,
     `s with <|vs_prev_bb := NONE; vs_current_bb := x; vs_inst_idx := 0|>`] mp_tac) >>
  simp[]
QED

Triviality ahead_context_prefix:
  n <= m ==> ?xs.
    ahead_trace (trace_context m ctx s) = ahead_trace (trace_context n ctx s) ++ xs
Proof
  strip_tac >> drule trace_context_prefix >>
  disch_then (qspecl_then [`s`,`ctx`] strip_assume_tac) >> simp[]
QED

Overload gas_record[local] = ``\vs e w. ?n:num. MEM (e,w) (vs n)``
Overload gas_record_oracle[local] =
  ``\vs e. if ?w. gas_record vs e w then @w. gas_record vs e w else 0w:bytes32``

Triviality finite_gas_record_oracle:
  !vs limit.
  (!n m. n <= m ==> ?xs. vs m = vs n ++ xs) /\
  (!n:num. ALL_DISTINCT (MAP FST (vs n))) /\
  (!n k. k < LENGTH (vs n) /\ SND (EL k (vs n)) <> 0w ==> k < limit) ==>
  FINITE {e | gas_record_oracle vs e <> 0w} /\
  !n. agrees_words (gas_record_oracle vs) (vs n)
Proof
  rpt gen_tac >> strip_tac >> conj_tac
  >- (irule SUBSET_FINITE >>
      qexists_tac `IMAGE (\k. @e. ?n. k < LENGTH (vs n) /\ e = FST (EL k (vs n)))
        (count limit)` >>
      simp[SUBSET_DEF] >> rpt strip_tac >>
      rename1 `gas_record_oracle vs e <> 0w` >>
      qpat_x_assum `gas_record_oracle vs e <> 0w` mp_tac >>
      Cases_on `?w. gas_record vs e w` >> fs[] >>
      strip_tac >>
      qmatch_asmsub_abbrev_tac `reading <> 0w` >>
      `gas_record vs e reading` by (simp[Abbr `reading`] >> metis_tac[SELECT_AX]) >>
      qpat_x_assum `MEM (e,reading) (vs _)` mp_tac >> simp[MEM_EL] >>
      strip_tac >> rename1 `k < LENGTH (vs fuel)` >>
      `k < limit` by metis_tac[SND] >>
      qexists_tac `k` >> simp[] >>
      SELECT_ELIM_TAC >> conj_tac >- metis_tac[FST] >>
      rpt strip_tac >>
      rename1 `k < LENGTH (vs other)` >>
      `?xs. vs (MAX fuel other) = vs fuel ++ xs` by (first_x_assum irule >> simp[]) >>
      `?ys. vs (MAX fuel other) = vs other ++ ys` by (first_x_assum irule >> simp[]) >>
      metis_tac[EL_APPEND1, FST]) >>
  simp[EVERY_MEM] >> rpt strip_tac >>
  rename1 `MEM ew (vs n)` >> Cases_on `ew` >>
  rename1 `MEM (e,w) (vs n)` >>
  `?w. gas_record vs e w` by metis_tac[] >>
  simp[] >> SELECT_ELIM_TAC >> conj_tac >- metis_tac[] >>
  rpt strip_tac >> rename1 `MEM (e,z) (vs m)` >>
  `?xs. vs (MAX n m) = vs n ++ xs` by (first_x_assum irule >> simp[]) >>
  `?ys. vs (MAX n m) = vs m ++ ys` by (first_x_assum irule >> simp[]) >>
  metis_tac[ALOOKUP_ALL_DISTINCT_MEM, MEM_APPEND, optionTheory.SOME_11]
QED

Triviality finite_ahead_oracle:
  EVERY wf_function ctx.ctx_functions /\
  EVERY (\fn. EVERY (\bb. ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions))
                fn.fn_blocks) ctx.ctx_functions ==>
  ?orc. FINITE {e | orc e <> 0w} /\
        !n. trace_agrees orc (trace_context n ctx s) /\
            agrees_visits orc (trace_context n ctx s)
Proof
  strip_tac >>
  mp_tac (BETA_RULE (Q.ISPECL
    [`\n. ahead_trace (trace_context n ctx s)`, `LENGTH s.vs_gas_readings`]
    finite_gas_record_oracle)) >>
  impl_tac >-
    (simp[ahead_context_prefix, ahead_context_properties] >>
     rpt strip_tac >>
     drule_all ahead_context_properties >>
     disch_then (qspecl_then [`s`, `K 0w`, `n`] strip_assume_tac) >>
     qpat_x_assum `ahead_trace _ = trace_gas _ ++ _` kall_tac >>
     qpat_x_assum `MAP SND _ = _` mp_tac >>
     simp[LIST_EQ_REWRITE, gas_prefix_genlist] >>
     disch_then (qspec_then `k` mp_tac) >>
     Cases_on `k < LENGTH s.vs_gas_readings` >>
     fs[EL_MAP, EL_GENLIST]) >>
  strip_tac >> qexists_tac `gas_record_oracle (\n. ahead_trace (trace_context n ctx s))` >>
  simp[] >> gen_tac >>
  drule_all ahead_context_properties >>
  disch_then (qspecl_then [`s`, `gas_record_oracle (\n. ahead_trace (trace_context n ctx s))`, `n`]
    strip_assume_tac) >>
  qpat_x_assum `!n. agrees_words _ _` (qspec_then `n` assume_tac) >>
  gvs[trace_agrees_def, EVERY_APPEND]
QED

(* Within a block execution each id runs at most once, so distinct ids in
   every block make the event names of one run distinct.  The list is
   finite, so only finitely many events read a nonzero word. *)
Theorem gas_oracle_from_list:
  EVERY wf_function ctx.ctx_functions /\
  EVERY (\fn. EVERY (\bb. ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions))
                fn.fn_blocks) ctx.ctx_functions ==>
  ?orc. FINITE {e | orc e <> 0w} /\
      (!fuel. gas_res_rel (run_context fuel ctx s) (ev_context orc fuel ctx s)) /\
      (!fn inst t. raw_reachable s ctx fn inst t ==>
         ?p d. ev_reachable orc s ctx p d fn inst
                 (t with vs_gas_readings := s.vs_gas_readings) /\
               gas_ahead_agree orc p d fn t)
Proof
  strip_tac >> drule_all finite_ahead_oracle >>
  disch_then (qspec_then `s` strip_assume_tac) >>
  qexists_tac `orc` >> simp[] >> conj_tac
  >- (gen_tac >> irule trace_context_gas_res >> simp[]) >>
  rpt strip_tac >> drule_all raw_reachable_trace >> strip_tac >>
  qexistsl_tac [`p`,`d`] >> conj_tac
  >- (irule trace_context_reachable >>
      qexistsl_tac [`fuel`,`inst.inst_id`] >> simp[]) >>
  qpat_assum `!n. trace_agrees _ _ /\ _` (qspec_then `fuel` strip_assume_tac) >>
  fs[EVERY_MEM] >> first_x_assum drule >> simp[]
QED
