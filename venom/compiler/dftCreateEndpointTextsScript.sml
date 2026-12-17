Theory dftCreateEndpointTexts
Ancestors
  dftFinitePacket dftCreateHaltPrefix dftCreateHaltCore createHaltDefs dftGasAheadDefs ptrDiscipline
  alist rich_list list sorting

val packet_window_gas_keys = ``
  dft_focus_packet_rel N C7 C8 root_sf root_tf root_entry (j,obs)
    acts blocks calls ms_tab es_tab ks_tab rooted_eval p d
    (JointConfig stk PG G tn fn inst s oms om hs h) raw_slots sites unused /\
  FLOOKUP blocks (p,d) =
    SOME (bb,bt,ps,xs,ys,sched,in_state,h0,body_entry,pos,OK s,F,NONE) /\
  keys = FLAT (MAP (\e. FLAT (THE (FLOOKUP ks_tab ([],e))))
    (FST (SND (SND (SND (SND (THE (FLOOKUP acts [])))))))) /\
  wkeys = FILTER (\key. MEM key keys)
        (MAP (\i. (p,d,i.inst_id))
          (FILTER (\i. i.inst_opcode = GAS)
            (FST (SPLITP (\i. i.inst_opcode = INVOKE) (DROP pos ys))))) ==>
  ALL_DISTINCT wkeys /\ EVERY (\key. ~MEM key (MAP FST obs)) wkeys /\
  (IS_SOME body_entry ==>
     wkeys = MAP (\i. (p,d,i.inst_id))
           (FILTER (\i. i.inst_opcode = GAS)
             (FST (SPLITP (\i. i.inst_opcode = INVOKE) (DROP pos ys)))))
``;

val reserved_mask = ``
  ALL_DISTINCT keys /\ ALL_DISTINCT (MAP FST obs) /\
  raw_slots = MAP (ALOOKUP obs) keys /\
  PERM (MAP (\(key,slot). (key,THE slot))
    (FILTER (\(key,slot). IS_SOME slot) (ZIP (keys,raw_slots)))) obs /\
  ALL_DISTINCT wkeys /\ EVERY (\key. ~MEM key (MAP FST obs) /\ MEM key keys) wkeys /\
  n = MIN (LENGTH wkeys) (LENGTH unused) /\
  resv = ZIP (TAKE n wkeys,TAKE n unused) /\
  slots = MAP (ALOOKUP (obs ++ resv)) keys ==>
  LENGTH slots = LENGTH raw_slots /\
  ALL_DISTINCT (MAP FST (obs ++ resv)) /\
  PERM (MAP (\(key,slot). (key,THE slot))
    (FILTER (\(key,slot). IS_SOME slot) (ZIP (keys,slots)))) (obs ++ resv) /\
  PERM (MAP THE (FILTER IS_SOME slots) ++ DROP n unused)
       (MAP THE (FILTER IS_SOME raw_slots) ++ unused) /\
  !raw. LIST_REL (\slot w. slot = NONE \/ slot = SOME w) slots raw ==>
    LIST_REL (\slot w. slot = NONE \/ slot = SOME w) raw_slots raw /\
    !key. ALOOKUP (obs ++ ZIP (keys,raw)) key =
          ALOOKUP (obs ++ resv ++ ZIP (keys,raw)) key
``;

val reserved_gas_agree = ``
  dft_focus_packet_rel N C7 C8 root_sf root_tf root_entry (j,obs)
    acts blocks calls ms_tab es_tab ks_tab rooted_eval p d
    (JointConfig stk PG G tn fn inst s oms om hs h) raw_slots sites unused /\
  FLOOKUP blocks (p,d) =
    SOME (bb,bt,ps,xs,ys,sched,in_state,h0,SOME (be,hbe),pos,OK s,F,NONE) /\
  keys = FLAT (MAP (\e. FLAT (THE (FLOOKUP ks_tab ([],e))))
    (FST (SND (SND (SND (SND (THE (FLOOKUP acts [])))))))) /\
  wkeys = FILTER (\key. MEM key keys)
        (MAP (\i. (p,d,i.inst_id))
          (FILTER (\i. i.inst_opcode = GAS)
            (FST (SPLITP (\i. i.inst_opcode = INVOKE) (DROP pos ys))))) /\
  n = MIN (LENGTH wkeys) (LENGTH unused) /\
  resv = ZIP (TAKE n wkeys,TAKE n unused) /\
  LIST_REL (\slot w. slot = NONE \/ slot = SOME w)
    (MAP (ALOOKUP (obs ++ resv)) keys) raw /\
  orc = (\key. case ALOOKUP (obs ++ ZIP (keys,raw)) key of
                 NONE => 0w | SOME w => w) ==>
  (!bb' m.
     lookup_block s.vs_current_bb fn.fn_blocks = SOME bb' /\
     s.vs_inst_idx <= m /\ m < LENGTH bb'.bb_instructions /\
     (EL m bb'.bb_instructions).inst_opcode = GAS /\
     EVERY (\i. i.inst_opcode <> INVOKE)
       (TAKE (m - s.vs_inst_idx) (DROP s.vs_inst_idx bb'.bb_instructions)) /\
     LENGTH (FILTER (\i. i.inst_opcode = GAS)
       (TAKE (m - s.vs_inst_idx) (DROP s.vs_inst_idx bb'.bb_instructions))) <
       LENGTH s.vs_gas_readings ==>
     orc (p,d,(EL m bb'.bb_instructions).inst_id) =
     case DROP (LENGTH (FILTER (\i. i.inst_opcode = GAS)
                  (TAKE (m - s.vs_inst_idx) (DROP s.vs_inst_idx bb'.bb_instructions))))
               s.vs_gas_readings of
       [] => 0w
     | r :: _ => r) /\
  (LENGTH wkeys <= LENGTH unused ==> !budget. gas_ahead_agree_upto orc p d fn s budget)
``;

val prefix_create_fields = ``
  ALL_DISTINCT (sp ++ i::ss) /\ PERM (consumed ++ (a ++ i::b)) (sp ++ i::ss) /\
  EVERY included sp /\ EVERY included consumed /\
  EVERY (\x. ~is_terminator x.inst_opcode) a /\
  (!x z. id_before (sp ++ i::ss) x z /\ id_before (consumed ++ (a ++ i::b)) z x ==>
         dft_gas_swap_pair x z /\ inst_wf x /\ inst_wf z) /\
  inv_ev_ftrace orc p d C (FILTER included (sp ++ i::ss)) s0 u /\
  inv_ev_ftrace orc p d C consumed s0 r /\ inv_memory_observation i.inst_opcode ==>
  ?sr ra.
    inv_ev_ftrace orc p d C sp s0 sr /\
    inv_ev_ftrace orc p d C
       (FILTER (\x. (included x \/ x.inst_opcode = NOP) /\
                    ~MEM x.inst_opcode [ASSERT; ASSERT_UNREACHABLE]) a) r ra /\
    (!op. MEM op i.inst_operands ==> eval_operand op sr = eval_operand op ra) /\
    sr.vs_initial_fmp = ra.vs_initial_fmp /\ sr.vs_current_bb = ra.vs_current_bb /\
    sr.vs_call_entry_fmp = ra.vs_call_entry_fmp /\ sr.vs_call_ctx = ra.vs_call_ctx /\
    LENGTH sr.vs_requests <=
      LENGTH ra.vs_requests +
      LENGTH (FILTER (\x. MEM x.inst_opcode [CREATE; CREATE2])
                (FILTER (\x. ~MEM x (consumed ++ a)) sp)) /\
    (MEM i.inst_opcode [CREATE; CREATE2] ==>
       sr.vs_outcomes = ra.vs_outcomes /\ sr.vs_requests = ra.vs_requests /\
       sr.vs_memory = ra.vs_memory /\ sr.vs_accounts = ra.vs_accounts /\
       sr.vs_transient = ra.vs_transient)
``;

val create_request_tie = ``
  ALL_DISTINCT (sp ++ i::ss) /\ PERM (consumed ++ (a ++ i::b)) (sp ++ i::ss) /\
  EVERY included sp /\ EVERY included consumed /\
  EVERY (\x. ~is_terminator x.inst_opcode) a /\
  (!x z. id_before (sp ++ i::ss) x z /\ id_before (consumed ++ (a ++ i::b)) z x ==>
         dft_gas_swap_pair x z /\ inst_wf x /\ inst_wf z) /\
  inv_ev_ftrace orc p d C (FILTER included (sp ++ i::ss)) s0 u /\
  inv_ev_ftrace orc p d C consumed s0 r /\
  MEM i.inst_opcode [CREATE; CREATE2] /\
  inv_ev_ftrace orc p d C sp s0 sr /\
  step_inst fuel C i sr = OK post /\
  LENGTH sr.vs_requests = k /\ k < LENGTH post.vs_requests ==>
  ?ra v.
    inv_ev_ftrace orc p d C
       (FILTER (\x. (included x \/ x.inst_opcode = NOP) /\
                    ~MEM x.inst_opcode [ASSERT; ASSERT_UNREACHABLE]) a) r ra /\
    step_inst fuel' C' i ra = OK v /\
    LENGTH ra.vs_requests = k /\
    v.vs_requests = post.vs_requests /\ v.vs_outcomes = post.vs_outcomes /\
    request_agree_except D (EL k post.vs_requests) (EL k v.vs_requests)
``;

val () = List.app (fn statement =>
  if type_of statement = bool then () else raise Fail "Expected a proposition")
  [packet_window_gas_keys, reserved_mask, reserved_gas_agree,
   prefix_create_fields, create_request_tie];

fun hypotheses statement = strip_conj (fst (dest_imp statement));

val () =
  if aconv (List.nth (hypotheses packet_window_gas_keys, 3))
           (List.nth (hypotheses reserved_gas_agree, 3))
  then () else raise Fail "Window keys differ between texts";

val () =
  let
    val (old_ante, old_body) = dest_imp (concl (SPEC_ALL create_halt_reference_prefix_fields))
    val (new_ante, new_body) = dest_imp prefix_create_fields
    val (old_vars, old_inner) = strip_exists old_body
    val (new_vars, new_inner) = strip_exists new_body
    val old_conjs = strip_conj old_inner
    val new_conjs = strip_conj new_inner
    val shared = length old_conjs - 1
    val (old_guard, old_fields) = dest_imp (last old_conjs)
    val (new_guard, new_fields) = dest_imp (last new_conjs)
  in
    if aconv old_ante new_ante andalso
       ListPair.allEq (uncurry aconv) (old_vars, new_vars) andalso
       length new_conjs = length old_conjs andalso
       ListPair.allEq (uncurry aconv) (List.take (old_conjs, shared),
                                       List.take (new_conjs, shared)) andalso
       aconv old_guard new_guard andalso
       aconv old_fields (hd (strip_conj new_fields))
    then () else raise Fail "Strengthened text is not the old statement plus field equalities"
  end;

val () =
  let
    val old_hyps = hypotheses (concl (SPEC_ALL create_halt_reference_prefix_fields))
    val shared = List.take (old_hyps, length old_hyps - 1)
  in
    if ListPair.allEq (uncurry aconv)
         (shared, List.take (hypotheses create_request_tie, length shared))
    then () else raise Fail "Corollary hypotheses do not extend the prefix lemma's"
  end;

val reserved_gas_agree_budget = ``
  dft_focus_packet_rel N C7 C8 root_sf root_tf root_entry (j,obs)
    acts blocks calls ms_tab es_tab ks_tab rooted_eval p d
    (JointConfig stk PG G tn fn inst s oms om hs h) raw_slots sites unused /\
  FLOOKUP blocks (p,d) =
    SOME (bb,bt,ps,xs,ys,sched,in_state,h0,SOME (be,hbe),pos,OK s,F,NONE) /\
  keys = FLAT (MAP (\e. FLAT (THE (FLOOKUP ks_tab ([],e))))
    (FST (SND (SND (SND (SND (THE (FLOOKUP acts [])))))))) /\
  wkeys = FILTER (\key. MEM key keys)
        (MAP (\i. (p,d,i.inst_id))
          (FILTER (\i. i.inst_opcode = GAS)
            (FST (SPLITP (\i. i.inst_opcode = INVOKE) (DROP pos ys))))) /\
  n = MIN (LENGTH wkeys) (LENGTH unused) /\
  resv = ZIP (TAKE n wkeys,TAKE n unused) /\
  LIST_REL (\slot w. slot = NONE \/ slot = SOME w)
    (MAP (ALOOKUP (obs ++ resv)) keys) raw /\
  orc = (\key. case ALOOKUP (obs ++ ZIP (keys,raw)) key of
                 NONE => 0w | SOME w => w) ==>
  (!bb' m.
     lookup_block s.vs_current_bb fn.fn_blocks = SOME bb' /\
     s.vs_inst_idx <= m /\ m < LENGTH bb'.bb_instructions /\
     (EL m bb'.bb_instructions).inst_opcode = GAS /\
     EVERY (\i. i.inst_opcode <> INVOKE)
       (TAKE (m - s.vs_inst_idx) (DROP s.vs_inst_idx bb'.bb_instructions)) /\
     LENGTH (FILTER (\i. i.inst_opcode = GAS)
       (TAKE (m - s.vs_inst_idx) (DROP s.vs_inst_idx bb'.bb_instructions))) <
       LENGTH s.vs_gas_readings ==>
     orc (p,d,(EL m bb'.bb_instructions).inst_id) =
     case DROP (LENGTH (FILTER (\i. i.inst_opcode = GAS)
                  (TAKE (m - s.vs_inst_idx) (DROP s.vs_inst_idx bb'.bb_instructions))))
               s.vs_gas_readings of
       [] => 0w
     | r :: _ => r) /\
  !budget.
    (!bb' m.
       lookup_block s.vs_current_bb fn.fn_blocks = SOME bb' /\
       s.vs_inst_idx <= m /\ m < LENGTH bb'.bb_instructions /\
       (EL m bb'.bb_instructions).inst_opcode = GAS /\
       EVERY (\i. i.inst_opcode <> INVOKE)
         (TAKE (m - s.vs_inst_idx) (DROP s.vs_inst_idx bb'.bb_instructions)) /\
       EVERY (\i. Eff_MEMORY NOTIN write_effects i.inst_opcode)
         (TAKE (m - s.vs_inst_idx) (DROP s.vs_inst_idx bb'.bb_instructions)) /\
       LENGTH (FILTER (\i. MEM i.inst_opcode [CREATE; CREATE2])
         (TAKE (m - s.vs_inst_idx) (DROP s.vs_inst_idx bb'.bb_instructions))) <= budget ==>
       LENGTH (FILTER (\i. i.inst_opcode = GAS)
         (TAKE (m - s.vs_inst_idx) (DROP s.vs_inst_idx bb'.bb_instructions))) <
         LENGTH unused) ==>
    gas_ahead_agree_upto orc p d fn s budget
``;

val create_halt_core_tie = ``
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ o1_ctx_shape C /\
  ctx_labels_bound C s.vs_labels /\ o1_initial_state_ok s /\
  s.vs_fmp = s.vs_initial_fmp /\ code_layout_valid s /\
  ~s.vs_call_ctx.cc_static /\
  (!p d fn inst t. ev_reachable orc s C p d fn inst t /\ LENGTH t.vs_requests <= k ==>
     lowered_mem_fact eom C fn inst t) /\
  ev_reachable orc s C' p d fn' inst (t with vs_gas_readings := s.vs_gas_readings) /\
  gas_ahead_agree_upto orc p d fn' t (k - LENGTH t.vs_requests) /\
  LENGTH t.vs_requests <= k /\ ~lowered_mem_fact eom C' fn' inst t ==>
  create_halt_exempt (lowered_mem_fact eom C') fn'
    (t with vs_outcomes := TAKE (k - LENGTH t.vs_requests) t.vs_outcomes) /\
  ?fn bb j c sr u keep ra v.
    lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb /\
    create_halt_run (lowered_mem_fact eom C') fn' bb j {}
      (t with vs_outcomes := TAKE (k - LENGTH t.vs_requests) t.vs_outcomes) /\
    t.vs_inst_idx <= j /\ j < LENGTH bb.bb_instructions /\
    EL j bb.bb_instructions = c /\ MEM c.inst_opcode [CREATE; CREATE2] /\
    ev_reachable orc s C p d fn c sr /\ LENGTH sr.vs_requests = k /\
    step_inst fuel C c sr = OK u /\ k < LENGTH u.vs_requests /\
    inv_ev_ftrace orc p d C
      (FILTER keep (TAKE (j - t.vs_inst_idx) (DROP t.vs_inst_idx bb.bb_instructions)))
      (t with vs_gas_readings := s.vs_gas_readings) ra /\
    EVERY (\i. ~keep i ==> write_effects i.inst_opcode = empty_effects)
      (TAKE (j - t.vs_inst_idx) (DROP t.vs_inst_idx bb.bb_instructions)) /\
    (!op. MEM op c.inst_operands ==> eval_operand op ra = eval_operand op sr) /\
    ra.vs_memory = sr.vs_memory /\ ra.vs_accounts = sr.vs_accounts /\
    ra.vs_transient = sr.vs_transient /\ ra.vs_call_ctx = sr.vs_call_ctx /\
    ra.vs_requests = sr.vs_requests /\ ra.vs_outcomes = sr.vs_outcomes /\
    step_inst fuel' C' c ra = OK v /\
    v.vs_requests = u.vs_requests /\ v.vs_outcomes = u.vs_outcomes
``;

val () = List.app (fn statement =>
  if type_of statement = bool then () else raise Fail "Expected a proposition")
  [reserved_gas_agree_budget, create_halt_core_tie];

val () =
  let
    val (old_ante, old_body) = dest_imp reserved_gas_agree
    val (new_ante, new_body) = dest_imp reserved_gas_agree_budget
  in
    if aconv old_ante new_ante andalso
       aconv (hd (strip_conj old_body)) (hd (strip_conj new_body))
    then () else raise Fail "Budget text changes the hypotheses or part (i)"
  end;

val () =
  let
    val (core_ante, core_concl) = dest_imp (concl (SPEC_ALL dft_create_halt_core))
    val (tie_ante, tie_concl) = dest_imp create_halt_core_tie
  in
    if aconv core_ante tie_ante andalso aconv core_concl (fst (dest_conj tie_concl))
    then () else raise Fail "Core is not a corollary of the general text"
  end;

val () = List.app (fn (name, statement) =>
  print (name ^ " free: " ^
         String.concatWith " " (map (fst o dest_var) (free_vars statement)) ^ "\n"))
  [("packet_window_gas_keys", packet_window_gas_keys),
   ("reserved_mask", reserved_mask),
   ("reserved_gas_agree_budget", reserved_gas_agree_budget),
   ("prefix_create_fields", prefix_create_fields),
   ("create_request_tie", create_request_tie),
   ("create_halt_core_tie", create_halt_core_tie)];

val halt_block_facts = ``
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ o1_ctx_shape C /\
  ctx_labels_bound C s.vs_labels /\ o1_initial_state_ok s /\
  s.vs_fmp = s.vs_initial_fmp /\ code_layout_valid s /\
  ~s.vs_call_ctx.cc_static /\
  (!p d fn inst t. ev_reachable orc s C p d fn inst t /\ LENGTH t.vs_requests <= k ==>
     lowered_mem_fact eom C fn inst t) /\
  ev_reachable orc s C' p d fn' inst (t with vs_gas_readings := s.vs_gas_readings) /\
  gas_ahead_agree_upto orc p d fn' t (k - LENGTH t.vs_requests) /\
  LENGTH t.vs_requests <= k /\ ~lowered_mem_fact eom C' fn' inst t /\
  tOracle = t with vs_gas_readings := s.vs_gas_readings /\
  ev_reachable orc s C' p d fn' inst tOracle /\
  inst_mem_ranges inst tOracle = inst_mem_ranges inst t /\
  (in_revert_forward fn' tOracle <=> in_revert_forward fn' t) /\
  tOracle.vs_initial_fmp = t.vs_initial_fmp /\
  ~lowered_mem_fact eom C' fn' inst tOracle /\
  o1_run_state_ok s /\ inv_memory_observation inst.inst_opcode /\
  MEM fn C.ctx_functions /\ fn' = dft_fn fn /\ dft_fn_rel fn fn' /\
  ev_reachable orc s C p d fn startinst s0 /\
  lookup_block s0.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block s0.vs_current_bb fn'.fn_blocks = SOME bb' /\
  s0.vs_current_bb = tOracle.vs_current_bb /\
  s0.vs_inst_idx = LENGTH pseudos /\ MEM bb fn.fn_blocks /\
  bb.bb_instructions = pseudos ++ (srcpre ++ inst::srcpost) /\
  EVERY inst_shape_ok bb.bb_instructions /\
  EVERY (\i. is_pseudo i.inst_opcode) pseudos /\
  EVERY (\i. ~is_pseudo i.inst_opcode) (srcpre ++ inst::srcpost) /\
  MAP (\i. i.inst_id) bb'.bb_instructions =
    MAP (\i. i.inst_id) pseudos ++ MAP (\i. i.inst_id) (consumed ++ inst::later) /\
  ALL_DISTINCT (srcpre ++ inst::srcpost) /\
  PERM (consumed ++ inst::later) (srcpre ++ inst::srcpost) /\
  dft_remaining_inv fn bb (srcpre ++ inst::srcpost) s0 /\
  inv_ev_ftrace orc p d C consumed s0 tOracle /\
  tOracle.vs_inst_idx = LENGTH pseudos + LENGTH consumed /\
  ~s0.vs_call_ctx.cc_static /\
  EVERY (\x. dft_gas_swap_pair inst x /\ inst_wf x) (FILTER (\i. ~MEM i consumed) srcpre) /\
  EVERY (\x. dft_gas_swap_pair inst x /\ inst_wf x) (FILTER (\i. MEM i consumed) srcpost)
``;

val halted_source_facts = ``
  srcpre = pre ++ x::post /\ ~MEM x consumed /\ MEM x.inst_opcode [CREATE; CREATE2] /\
  inv_ev_ftrace orc p d C pre s0 sX /\ step_inst_base x sX = Abort ExHalt_abort w /\
  wf_function fn /\
  bb.bb_instructions = pseudos ++ (pre ++ x::(post ++ inst::srcpost)) /\
  ev_reachable orc s C p d fn x sX
``;

val crossed_create_fields = mk_imp (mk_conj (halt_block_facts, ``
  srcpre = ypre ++ y::ypost /\ ~MEM y consumed /\ MEM y.inst_opcode [CREATE; CREATE2] /\
  inv_ev_ftrace orc p d C ypre s0 sy /\
  (EL jy bb'.bb_instructions).inst_id = y.inst_id /\
  tOracle.vs_inst_idx <= jy /\ jy < LENGTH bb'.bb_instructions /\
  inv_ev_ftrace orc p d C
    (FILTER (\i. ~MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE])
       (TAKE (jy - tOracle.vs_inst_idx) (DROP tOracle.vs_inst_idx bb'.bb_instructions)))
    tOracle ry``), ``
  ry.vs_call_ctx = sy.vs_call_ctx /\
  (!op. MEM op y.inst_operands ==> eval_operand op ry = eval_operand op sy) /\
  ry.vs_requests = sy.vs_requests /\ ry.vs_outcomes = sy.vs_outcomes``);

val stop_size_predicate = ``
  create_halt_run
    (\fn i st. lowered_mem_fact eom C' fn i st /\
       (st.vs_inst_idx = j ==>
          st.vs_requests = RQ /\ eval_operand (EL 2 i.inst_operands) st = SOME SZ))
    fn' bb' j {}
    (t with vs_outcomes := TAKE (k - LENGTH t.vs_requests) t.vs_outcomes) /\
  w2n SZ <= 2 * max_code_size /\
  k - LENGTH t.vs_requests < LENGTH t.vs_outcomes
``;

val halted_stop_tie = mk_imp (list_mk_conj [halt_block_facts, halted_source_facts, stop_size_predicate], ``
  isPREFIX RQ sX.vs_requests /\
  !c.
    EL j bb'.bb_instructions = c ==>
    (c.inst_id = x.inst_id ==> F) /\
    (MEM x.inst_id (MAP (\i. i.inst_id)
       (TAKE (j - tOracle.vs_inst_idx) (DROP tOracle.vs_inst_idx bb'.bb_instructions))) ==> F) /\
    (MEM x.inst_id (MAP (\i. i.inst_id) (DROP (SUC j) bb'.bb_instructions)) ==>
       ?sc u. MEM c pre /\ ev_reachable orc s C p d fn c sc /\
              LENGTH sc.vs_requests = k /\ step_inst_base c sc = OK u /\
              k < LENGTH u.vs_requests)``);

val () =
  let
    val (core_ante, _) = dest_imp (concl (SPEC_ALL dft_create_halt_core))
    val hyps = strip_conj (fst (dest_imp halted_stop_tie))
  in
    if List.all (fn h => List.exists (aconv h) hyps) (strip_conj core_ante)
    then () else raise Fail "Halted-arm text drops a core premise"
  end;

val () = List.app (fn (name, statement) =>
  (if type_of statement = bool then () else raise Fail ("Expected a proposition: " ^ name);
   print (name ^ " free: " ^
          String.concatWith " " (map (fst o dest_var) (free_vars statement)) ^ "\n")))
  [("crossed_create_fields", crossed_create_fields),
   ("stop_size_predicate", stop_size_predicate),
   ("halted_stop_tie", halted_stop_tie)];

val crossed_create_fields_cut = mk_imp (``
  dft_fn_rel fn fn' /\
  lookup_block s0.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block s0.vs_current_bb fn'.fn_blocks = SOME bb' /\
  s0.vs_current_bb = tOracle.vs_current_bb /\
  s0.vs_inst_idx = LENGTH pseudos /\ MEM bb fn.fn_blocks /\
  bb.bb_instructions = pseudos ++ (srcpre ++ inst::srcpost) /\
  EVERY inst_shape_ok bb.bb_instructions /\
  EVERY (\i. is_pseudo i.inst_opcode) pseudos /\
  EVERY (\i. ~is_pseudo i.inst_opcode) (srcpre ++ inst::srcpost) /\
  MAP (\i. i.inst_id) bb'.bb_instructions =
    MAP (\i. i.inst_id) pseudos ++ MAP (\i. i.inst_id) (consumed ++ inst::later) /\
  ALL_DISTINCT (srcpre ++ inst::srcpost) /\
  PERM (consumed ++ inst::later) (srcpre ++ inst::srcpost) /\
  dft_remaining_inv fn bb (srcpre ++ inst::srcpost) s0 /\
  inv_ev_ftrace orc p d C consumed s0 tOracle /\
  tOracle.vs_inst_idx = LENGTH pseudos + LENGTH consumed /\
  inv_memory_observation inst.inst_opcode /\
  srcpre = ypre ++ y::ypost /\ ~MEM y consumed /\ MEM y.inst_opcode [CREATE; CREATE2] /\
  inv_ev_ftrace orc p d C ypre s0 sy /\
  (EL jy bb'.bb_instructions).inst_id = y.inst_id /\
  tOracle.vs_inst_idx <= jy /\ jy < LENGTH bb'.bb_instructions /\
  inv_ev_ftrace orc p d C
    (FILTER (\i. ~MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE])
       (TAKE (jy - tOracle.vs_inst_idx) (DROP tOracle.vs_inst_idx bb'.bb_instructions)))
    tOracle ry``, snd (dest_imp crossed_create_fields));

val walk_reference_at_create = ``
  tOracle = t with vs_gas_readings := s.vs_gas_readings /\
  ev_reachable orc s C' p d fn' inst tOracle /\
  lookup_block s0.vs_current_bb fn'.fn_blocks = SOME bb' /\
  s0.vs_current_bb = tOracle.vs_current_bb /\
  gas_ahead_agree_upto orc p d fn' t (k - LENGTH t.vs_requests) /\
  LENGTH t.vs_requests <= k /\
  create_halt_run
    (\fn i st. M fn i st /\
       (st.vs_inst_idx = j ==>
          st.vs_requests = RQ /\ eval_operand (EL 2 i.inst_operands) st = SOME SZ))
    fn' bb' j {}
    (t with vs_outcomes := TAKE (k - LENGTH t.vs_requests) t.vs_outcomes) /\
  tOracle.vs_inst_idx <= jy /\ jy <= j /\
  MEM (EL jy bb'.bb_instructions).inst_opcode [CREATE; CREATE2] /\
  inv_ev_ftrace orc p d C
    (FILTER (\i. ~MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE])
       (TAKE (jy - tOracle.vs_inst_idx) (DROP tOracle.vs_inst_idx bb'.bb_instructions)))
    tOracle ry ==>
  LENGTH ry.vs_requests <= k /\
  ry.vs_outcomes = DROP (LENGTH ry.vs_requests - LENGTH t.vs_requests) t.vs_outcomes /\
  (jy < j ==> ?u. step_inst_base (EL jy bb'.bb_instructions) ry = OK u) /\
  (jy = j ==>
     ry.vs_requests = RQ /\
     eval_operand (EL 2 (EL jy bb'.bb_instructions).inst_operands) ry = SOME SZ) /\
  (jy = j /\ w2n SZ <= 2 * max_code_size /\ ~ry.vs_call_ctx.cc_static ==>
     LENGTH ry.vs_requests = k \/ ry.vs_outcomes = [])
``;

val () =
  let
    val full = strip_conj (fst (dest_imp crossed_create_fields))
    val cut = strip_conj (fst (dest_imp crossed_create_fields_cut))
    val (walk_ante, _) = dest_imp walk_reference_at_create
    val block = strip_conj halt_block_facts
    val walk_block = List.filter (fn h => List.exists (aconv h) block) (strip_conj walk_ante)
  in
    if List.all (fn h => List.exists (aconv h) full) cut
    then () else raise Fail "Cut field text adds a hypothesis";
    print ("crossed_create_fields hypotheses: " ^ Int.toString (length full) ^
           ", cut: " ^ Int.toString (length cut) ^
           "; walk text uses " ^ Int.toString (length walk_block) ^ " block facts\n")
  end;

val () = List.app (fn (name, statement) =>
  (if type_of statement = bool then () else raise Fail ("Expected a proposition: " ^ name);
   print (name ^ " free: " ^
          String.concatWith " " (map (fst o dest_var) (free_vars statement)) ^ "\n")))
  [("crossed_create_fields_cut", crossed_create_fields_cut),
   ("walk_reference_at_create", walk_reference_at_create)];

val pinned_walk = ``
  create_halt_run
    (\fn i st. lowered_mem_fact eom C' fn i st /\
       (st.vs_inst_idx = j ==>
          st.vs_requests = RQ /\ eval_operand (EL 2 i.inst_operands) st = SOME SZ))
    fn' bb j {}
    (t with vs_outcomes := TAKE (k - LENGTH t.vs_requests) t.vs_outcomes)``;

val input_request_bound = ``
  ?fn1 i sS. ev_reachable orc s C p d fn1 i sS /\
             LENGTH sS.vs_requests <= k /\ isPREFIX RQ sS.vs_requests``;

val halted_request_bound = mk_imp (list_mk_conj [halt_block_facts, halted_source_facts, ``
  create_halt_run
    (\fn i st. lowered_mem_fact eom C' fn i st /\
       (st.vs_inst_idx = j ==>
          st.vs_requests = RQ /\ eval_operand (EL 2 i.inst_operands) st = SOME SZ))
    fn' bb' j {}
    (t with vs_outcomes := TAKE (k - LENGTH t.vs_requests) t.vs_outcomes)``],
  input_request_bound);

val create_halt_core_tie_unfrozen =
  let
    val (core_ante, core_concl) = dest_imp (concl (SPEC_ALL dft_create_halt_core))
    val walk_ante = ``lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb /\ ^pinned_walk``
    fun walk_var name = valOf (List.find (fn v => fst (dest_var v) = name) (free_vars pinned_walk))
    val binders = map walk_var ["bb", "j", "RQ", "SZ"]
    val bound = list_mk_forall (binders,
                  mk_imp (walk_ante, input_request_bound))
    val tie = list_mk_forall (binders,
      mk_imp (list_mk_conj [walk_ante, ``w2n ^(walk_var "SZ") <= 2 * max_code_size``,
                            ``k - LENGTH t.vs_requests < LENGTH t.vs_outcomes``], ``
        ?fn1 c sr u. EL j bb.bb_instructions = c /\ MEM c.inst_opcode [CREATE; CREATE2] /\
          ev_reachable orc s C p d fn1 c sr /\ sr.vs_requests = RQ /\
          LENGTH sr.vs_requests = k /\ step_inst_base c sr = OK u /\
          k < LENGTH u.vs_requests``))
  in mk_imp (core_ante, list_mk_conj [core_concl, bound, tie]) end;

val request_bound_to_slice = ``
  (!p d fn i t. ev_reachable orc s C p d fn i t /\ LENGTH t.vs_requests <= k ==>
     ?ws. raw_reachable source C fn i (t with vs_gas_readings := ws)) /\
  ev_reachable orc s C p d fn1 i sS /\ LENGTH sS.vs_requests <= k /\
  isPREFIX RQ sS.vs_requests ==>
  ?sS'. raw_reachable source C fn1 i sS' /\ isPREFIX RQ sS'.vs_requests``;

val () =
  let
    val (core_ante, core_concl) = dest_imp (concl (SPEC_ALL dft_create_halt_core))
    val (ante, body) = dest_imp create_halt_core_tie_unfrozen
  in
    if aconv core_ante ante andalso aconv core_concl (hd (strip_conj body))
    then () else raise Fail "Unfrozen general text changes the frozen core"
  end;

val () = List.app (fn (name, statement) =>
  (if type_of statement = bool then () else raise Fail ("Expected a proposition: " ^ name);
   print (name ^ " free: " ^
          String.concatWith " " (map (fst o dest_var) (free_vars statement)) ^ "\n")))
  [("halted_stop_tie", halted_stop_tie),
   ("walk_reference_at_create", walk_reference_at_create),
   ("halted_request_bound", halted_request_bound),
   ("create_halt_core_tie_unfrozen", create_halt_core_tie_unfrozen),
   ("request_bound_to_slice", request_bound_to_slice)];

fun pinned_pred m = ``
  \fn i st. ^m fn i st /\
    (st.vs_inst_idx = j ==>
       st.vs_requests = RQ /\ eval_operand (EL 2 i.inst_operands) st = SOME SZ)``;

val generic_m = ``M:ir_function -> instruction -> venom_state -> bool``;

val clip_create_ok_back = ``
  (i.inst_opcode = CREATE \/ i.inst_opcode = CREATE2) /\
  step_inst_base i (s with vs_outcomes := TAKE n s.vs_outcomes) = OK v ==>
  ?m u. n = SUC m /\ step_inst_base i s = OK u /\
        v = u with vs_outcomes := TAKE m u.vs_outcomes``;

val clip_plain_ok_back = ``
  Eff_MEMORY NOTIN write_effects i.inst_opcode /\
  i.inst_opcode <> CREATE /\ i.inst_opcode <> CREATE2 /\
  step_inst_base i (s with vs_outcomes := TAKE n s.vs_outcomes) = OK v ==>
  ?u. step_inst_base i s = OK u /\ v = u with vs_outcomes := TAKE n u.vs_outcomes``;

val clip_assert_back = ``
  MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE] /\
  (!e. step_inst_base i (s with vs_outcomes := TAKE n s.vs_outcomes) <> Error e) ==>
  !e. step_inst_base i s <> Error e``;

val lowered_mem_fact_outcomes = ``
  lowered_mem_fact eom C fn i (st with vs_outcomes := os) = lowered_mem_fact eom C fn i st``;

val walk_clip_real = ``
  (!fn i st os. ^generic_m fn i (st with vs_outcomes := os) = ^generic_m fn i st) /\
  EVERY inst_wf bb.bb_instructions /\
  create_halt_run ^(pinned_pred generic_m) fn bb j tv
    (s with vs_outcomes := TAKE n s.vs_outcomes) /\
  (w2n SZ > 2 * max_code_size \/ s.vs_call_ctx.cc_static \/
   LENGTH s.vs_outcomes <= LENGTH RQ - LENGTH s.vs_requests) ==>
  create_halt_run ^(pinned_pred generic_m) fn bb j tv s``;

val clipped_pinned_walk = ``
  create_halt_run ^(pinned_pred ``lowered_mem_fact eom C'``) fn' bb' j {}
    (t with vs_outcomes := TAKE (k - LENGTH t.vs_requests) t.vs_outcomes)``;

val halted_position_hyps =
  list_mk_conj [halt_block_facts, halted_source_facts,
                ``EVERY inst_wf bb'.bb_instructions``, clipped_pinned_walk];

val walk_sz = valOf (List.find (fn v => fst (dest_var v) = "SZ") (free_vars clipped_pinned_walk));

val halted_positions = mk_imp (halted_position_hyps, ``
  LENGTH RQ <= k /\
  !c. EL j bb'.bb_instructions = c ==>
    (c.inst_id = x.inst_id /\ RQ = sX.vs_requests /\
     (w2n ^walk_sz > 2 * max_code_size \/
      LENGTH t.vs_outcomes <= LENGTH RQ - LENGTH t.vs_requests)) \/
    (MEM x.inst_id (MAP (\i. i.inst_id) (DROP (SUC j) bb'.bb_instructions)) /\
     MEM c pre /\ LENGTH RQ = k /\
     isPREFIX RQ sX.vs_requests /\ SUC k <= LENGTH sX.vs_requests /\
     ?sc u. ev_reachable orc s C p d fn c sc /\ sc.vs_requests = RQ /\
            step_inst_base c sc = OK u /\ LENGTH u.vs_requests = SUC k)``);

val halted_real_walk = mk_imp (mk_conj (halted_position_hyps, ``k = LENGTH sX.vs_requests``), ``
  RQ = sX.vs_requests /\
  create_halt_run ^(pinned_pred ``lowered_mem_fact eom C'``) fn' bb' j {} t``);

val () =
  let
    val (walk_ante, _) = dest_imp walk_clip_real
    val walk_hyp = el 3 (strip_conj walk_ante)
    val inst = [``M:ir_function -> instruction -> venom_state -> bool`` |-> ``lowered_mem_fact eom C'``,
                ``fn:ir_function`` |-> ``fn':ir_function``, ``bb:basic_block`` |-> ``bb':basic_block``,
                ``tv:string set`` |-> ``{}:string set``, ``s:venom_state`` |-> ``t:venom_state``,
                ``n:num`` |-> ``k - LENGTH (t:venom_state).vs_requests``]
    val walk_hyp' = subst inst walk_hyp
    val stop_walk = hd (strip_conj stop_size_predicate)
  in
    if aconv walk_hyp' clipped_pinned_walk andalso aconv clipped_pinned_walk stop_walk
    then () else raise Fail "Clipped walks differ between the walk lemma, the positions text and the predicate"
  end;

val () = List.app (fn (name, statement) =>
  (if type_of statement = bool then () else raise Fail ("Expected a proposition: " ^ name);
   print (name ^ " free: " ^
          String.concatWith " " (map (fst o dest_var) (free_vars statement)) ^ "\n")))
  [("clip_create_ok_back", clip_create_ok_back),
   ("clip_plain_ok_back", clip_plain_ok_back),
   ("clip_assert_back", clip_assert_back),
   ("lowered_mem_fact_outcomes", lowered_mem_fact_outcomes),
   ("walk_clip_real", walk_clip_real),
   ("halted_positions", halted_positions),
   ("halted_real_walk", halted_real_walk)];
