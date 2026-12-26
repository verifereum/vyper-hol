Theory o2M2vForwardKernelsScratch
Ancestors
  o2DsePair deadStoreElimStructure mem2varDefs mem2varFrame o2FnRowCheck
  o2PtrRow unitTransformDefs contextCodegenRel mem2varBlockSimHelpers
  venomState finite_map pred_set ptrDiscipline venomMemDefs
  taintAgree o1LowerDloadMemoryConsumer codegenRel venomMemProofs
  venomExecSemantics venomInst venomWf venomExecProofs mem2varProofs
  o2PassContract list rich_list contextActiveInstProps decodeStopReach
  ptrSafeRun irSupply
  mem2varInvariant contextRawReachable lowerDloadReachableAlloca
  frameRawProjection allocaCacheProps unitMemInv o2PtrRunDriver
  words venomFnInstsProofs venomMemProps memLocDefs o1PassContract
  instIdxIndep frameReachableAssignAlias venomRunIdEquiv
  lowerDloadPtrTaintBounds mem2varReach frameIncomingArgument frameOriginUpdates frameOriginReachable
  frameOriginCacheReach frameAllocationOwnership frameActivationSeparation lowerDloadReachableFloor
  lowerDloadDescriptorObservation execEquivProofs stateEquiv stateFrame
  stepWriteFootprintBase o1LowerDloadRangeTransport o2PtrProvenance
  o2M2vNoEscapeSplitScratch taintAgreeReadWindow opcodeClass passSharedFrame
  o2ConcretizeCutScratch[qualified]
  loadElimOccurrenceCoverage[qualified]


fun bnorm tm = rhs (concl (QCONV (REDEPTH_CONV BETA_CONV) tm))

val gen_block_pair_g =
  ``\(Tf:ir_function -> ir_function)
     (A:call_frame list -> call_frame list -> (num # num) option list ->
        (string |-> num # num) -> taint -> taint -> ir_function -> instruction ->
        venom_state -> venom_state -> bool) stk stk' PG fn s t.
    !s1 inst. enters_block fn s s1 /\ active_inst fn inst s1 ==>
      ?t1 G tn tg. enters_block (Tf fn) t t1 /\
                  A stk stk' PG G tn tg fn inst s1 t1``

val gen_return_pair_g =
  ``\(A:call_frame list -> call_frame list -> (num # num) option list ->
        (string |-> num # num) -> taint -> taint -> ir_function -> instruction ->
        venom_state -> venom_state -> bool) stk stk' PG fn ret se te.
    ?G tn tg inst s t.
      A stk stk' PG G tn tg fn inst s t /\
      inst.inst_opcode = RET /\ ~decode_stop G tn fn s /\
      step_inst_base inst s = IntRet ret se /\ step_inst_base inst t = IntRet ret te``

val gen_block_result_g =
  ``\Tf A TR stk stk' PG fn r r'.
    case r of
      OK se => ?te. r' = OK te /\ ~se.vs_halted /\ ~te.vs_halted /\
        (^gen_block_pair_g) Tf A stk stk' PG fn se te
    | Halt _ => TR r r'
    | Abort _ _ => TR r r'
    | IntRet ret se => ?te. r' = IntRet ret te /\
        (^gen_return_pair_g) A stk stk' PG fn ret se te
    | Error _ => F``

val gen_step_result_g =
  ``\Tf A TR stk stk' PG fn inst s t r r'.
    case r of
      OK se =>
        if is_terminator inst.inst_opcode then
          (^gen_block_result_g) Tf A TR stk stk' PG fn r r'
        else ?te. r' = OK te /\
          !inst1. active_inst fn inst1 (se with vs_inst_idx := SUC s.vs_inst_idx) ==>
            ?G1 tn1 tg1. A stk stk' PG G1 tn1 tg1 fn inst1
              (se with vs_inst_idx := SUC s.vs_inst_idx)
              (te with vs_inst_idx := SUC t.vs_inst_idx)
    | Halt _ => TR r r'
    | Abort _ _ => TR r r'
    | IntRet ret se => ?te. r' = IntRet ret te /\
        (^gen_return_pair_g) A stk stk' PG fn ret se te
    | Error _ => F``

val m2v_Tf = ``\fn. FST (m2v_transform_function_supply_raw (fsup fn) fn)``

val m2v_Ti = ``\fn:ir_function i.
  HD (FST (m2v_rewrite_inst_supply (m2v_promo_list fn) (isup fn i) i))``

val m2v_X = ``\G tn fn (inst:instruction) s.
  decode_stop G tn fn s \/ in_revert_forward fn s \/
  (inst.inst_opcode = RETURN /\ ^m2v_Ti fn inst <> inst)``

val m2v_taint_rel = ``\dyn D X tn fn (s:venom_state) (t:venom_state).
  taint_agree dyn D X tn s
    (t with vs_vars := DRESTRICT t.vs_vars (COMPL (m2v_fresh_vars fn)))``

val m2v_promoted_bytes = ``\fn (s:venom_state) (stk:call_frame list).
  {i | in_promoted_region fn s i \/
       EXISTS (\f. in_promoted_region f.cf_fn f.cf_state i) stk}``

val m2v_pvar_word = ``\tn (s:venom_state) (fn0:ir_function) (s0:venom_state) (t0:venom_state).
  !ao pvar addr.
    MEM (ao,pvar,32) (m2v_promo_list fn0) /\ lookup_var ao s0 = SOME addr /\
    IS_SOME (lookup_var pvar t0) ==>
    ?w. lookup_var pvar t0 = SOME w /\
        word_agree_except {b | w2n addr + b IN tn.t_mem} (mload (w2n addr) s) w``

val m2v_var_below = ``\(fn0:ir_function) (tg:taint) (tn:taint).
  !v. v NOTIN m2v_fresh_vars fn0 ==> op_taint tg (Var v) SUBSET op_taint tn (Var v)``

val m2v_pvar_taint = ``\(tg:taint) (tn:taint) (fn0:ir_function) (s0:venom_state).
  !ao pvar addr.
    MEM (ao,pvar,32) (m2v_promo_list fn0) /\ lookup_var ao s0 = SOME addr ==>
    op_taint tg (Var pvar) SUBSET mem_word_taint tn.t_mem (w2n addr)``

val m2v_pair = bnorm ``\vs C D
    stk stk' (PG:(num # num) option list) G tn (tg:taint) fn (inst:instruction) s t.
  frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\
  LIST_REL (\f g.
    g.cf_fn = ^m2v_Tf f.cf_fn /\ g.cf_inst = f.cf_inst /\
    g.cf_params = f.cf_params /\
    (!v. FLOOKUP g.cf_prov v =
         if v IN m2v_fresh_vars f.cf_fn then NONE else FLOOKUP f.cf_prov v) /\
    (?saved saved_tg.
       ^m2v_taint_rel (ctx_has_dalloca C) D (^m2v_promoted_bytes fn s stk)
         saved f.cf_fn f.cf_state g.cf_state /\
       saved.t_var = f.cf_tvar /\ saved_tg.t_var = g.cf_tvar /\
       ^m2v_var_below f.cf_fn saved_tg saved /\
       ^m2v_pvar_taint saved_tg tn f.cf_fn f.cf_state) /\
    (!bb. lookup_block f.cf_state.vs_current_bb f.cf_fn.fn_blocks = SOME bb ==>
         m2v_pvars_set f.cf_fn bb f.cf_state.vs_inst_idx g.cf_state) /\
    ^m2v_pvar_word tn s f.cf_fn f.cf_state g.cf_state) stk stk' /\
  ^m2v_taint_rel (ctx_has_dalloca C) D (^m2v_promoted_bytes fn s stk) tn fn s t /\
  (!bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
        m2v_pvars_set fn bb s.vs_inst_idx t) /\
  allocas_non_overlapping s /\
  (!ao pvar sz ai.
     MEM (ao,pvar,sz) (m2v_promo_list fn) /\
     MEM ai (fn_insts fn) /\ ai.inst_opcode = ALLOCA /\ ai.inst_outputs = [ao] ==>
     !addr. lookup_var ao s = SOME addr ==>
       FLOOKUP s.vs_allocas ai.inst_id = SOME (w2n addr, sz)) /\
  ^m2v_pvar_word tn s fn s t /\
  (!b. b IN tg.t_mem /\
       (b < s.vs_alloca_next \/
        (ctx_has_dalloca C /\ w2n s.vs_initial_fmp <= b)) ==>
       b IN tn.t_mem \/ b IN ^m2v_promoted_bytes fn s stk) /\
  ^m2v_var_below fn tg tn /\
  tg.t_stor SUBSET tn.t_stor /\ tg.t_trans SUBSET tn.t_trans /\
  tg.t_imm SUBSET tn.t_imm /\
  ^m2v_pvar_taint tg tn fn s``

val m2v_TR = ``\r r'. dead_result_rel D r r' /\
  !u. r = Abort Revert_abort u ==>
      ?u'. r' = Abort Revert_abort u' /\ u'.vs_returndata = u.vs_returndata``

val m2v_ambient = ``
  o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\ code_layout_valid vs /\
  dead_wf D /\ src_inv_of F o2_ptr_ok D C vs``

val m2v_hyps = ``
  ^m2v_ambient /\ o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_djmp_inv 8) C.ctx_functions /\
  EVERY m2v_promotable_wf C.ctx_functions /\
  EVERY m2v_return_size_bounded C.ctx_functions /\
  EVERY m2v_promo_sizes_bounded C.ctx_functions /\
  C' = C with ctx_functions := MAP ^m2v_Tf C.ctx_functions``

val m2v_Q = ``\G tn fn (inst:instruction) s. ~decode_stop G tn fn s``

val m2v_kept_restrict_step_statement = ``
  !i t te (fresh:string set).
    step_inst_base i t = OK te /\
    (!v. MEM (Var v) i.inst_operands ==> v NOTIN fresh) /\
    (!v. MEM v i.inst_outputs ==> v NOTIN fresh) ==>
    step_inst_base i (t with vs_vars := DRESTRICT t.vs_vars (COMPL fresh)) =
    OK (te with vs_vars := DRESTRICT te.vs_vars (COMPL fresh))``

val m2v_kept_access_statement = bnorm ``
  !vs C D stk PG G tn fn i s su.
    o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_djmp_inv 8) C.ctx_functions /\
    o1_initial_state_ok vs /\ src_inv_of F o2_ptr_ok D C vs /\
    EVERY m2v_promotable_wf C.ctx_functions /\
    EVERY m2v_return_size_bounded C.ctx_functions /\
    EVERY m2v_promo_sizes_bounded C.ctx_functions /\
    frame_reachable_while F ^m2v_Q vs C stk PG G tn fn i s /\
    active_inst fn i s /\ ~decode_stop G tn fn s /\
    ~in_revert_forward fn s /\ ~is_terminator i.inst_opcode /\
    i.inst_opcode <> INVOKE /\
    FST (m2v_rewrite_inst_supply (m2v_promo_list fn) su i) = [i] ==>
    !off len b.
      MEM (off,len) (source_memory_read_ranges i s ++ source_memory_write_ranges i s) /\
      off <= b /\ b < off + len ==> b NOTIN ^m2v_promoted_bytes fn s stk``

val m2v_kept_pair_carry_statement = bnorm ``
  !vs C D C' fsup isup stk stk' PG G tn tg fn i s t se te.
    ^m2v_hyps /\
    ^m2v_pair vs C D stk stk' PG G tn tg fn i s t /\
    active_inst fn i s /\ ~decode_stop G tn fn s /\
    ~in_revert_forward fn s /\ ~is_terminator i.inst_opcode /\
    i.inst_opcode <> INVOKE /\ i.inst_opcode <> ALLOCA /\
    ^m2v_Ti fn i = i /\
    step_inst_base i s = OK se /\ step_inst_base i t = OK te /\
    (!off len b.
      MEM (off,len) (source_memory_read_ranges i s ++ source_memory_write_ranges i s) /\
      off <= b /\ b < off + len ==> b NOTIN ^m2v_promoted_bytes fn s stk) /\
    ^m2v_taint_rel (ctx_has_dalloca C) D (^m2v_promoted_bytes fn s stk)
      (step_taint i s se tn) fn se te ==>
    !i1 G1.
      frame_reachable_while F ^m2v_Q vs C stk PG G1 (step_taint i s se tn) fn i1
        (se with vs_inst_idx := SUC s.vs_inst_idx) ==>
      ^m2v_pair vs C D stk stk' PG G1 (step_taint i s se tn) (step_taint i t te tg) fn i1
        (se with vs_inst_idx := SUC s.vs_inst_idx)
        (te with vs_inst_idx := SUC t.vs_inst_idx)``

val input_m2v_next_slots = ``
  wf_function fn /\ ssa_form fn /\ m2v_fresh_names_disjoint fn /\
  active_inst fn inst s /\
  active_inst fn next (s with vs_inst_idx := SUC s.vs_inst_idx) /\
  (!bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
        m2v_pvars_set fn bb s.vs_inst_idx t) /\
  step_inst_base (HD (m2v_rewrite_inst fn inst)) t = OK t' /\
  (HD (m2v_rewrite_inst fn inst)).inst_opcode <> INVOKE ==>
  !bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
       m2v_pvars_set fn bb (SUC s.vs_inst_idx)
         (t' with vs_inst_idx := SUC t.vs_inst_idx)
``

val input_m2v_rewrite_supply_cursor = ``
  ^(bnorm ``!fn su1 su2 i.
    (?j. FST (m2v_rewrite_inst_supply (m2v_promo_list fn) su1 i) = [j] /\
         FST (m2v_rewrite_inst_supply (m2v_promo_list fn) su2 i) = [j] /\
         (i.inst_opcode = RETURN ==> j = i)) \/
    (?j1 j2. FST (m2v_rewrite_inst_supply (m2v_promo_list fn) su1 i) = [j1;i] /\
             FST (m2v_rewrite_inst_supply (m2v_promo_list fn) su2 i) = [j2;i] /\
             j1 with inst_id := j2.inst_id = j2 /\
             i.inst_opcode = RETURN /\ j1.inst_opcode = MSTORE /\
             j2.inst_outputs = [])``)
``

val input_m2v_step_taint_bound = ``
  (!v m. FLOOKUP tg.t_var v = SOME m ==> m SUBSET {k | k < 32}) ==>
  !v m. FLOOKUP (step_taint j t te tg).t_var v = SOME m ==> m SUBSET {k | k < 32}
``

val input_m2v_alloca_frame = ``
  i.inst_opcode = ALLOCA /\ i.inst_operands = [Lit sz] /\ i.inst_outputs = [out] /\
  step_inst_base i s = OK se ==>
  se.vs_memory = s.vs_memory /\ se.vs_initial_fmp = s.vs_initial_fmp /\
  (!aid site. FLOOKUP s.vs_allocas aid = SOME site ==>
              FLOOKUP se.vs_allocas aid = SOME site) /\
  (!b. s.vs_alloca_next <= b /\ b < se.vs_alloca_next ==>
       b IN new_site_bytes s se)
``

val input_m2v_alloca_promoted_values = ``
  ^(bnorm ``wf_function fn /\ ssa_form fn /\ MEM i (fn_insts fn) /\ i.inst_opcode = ALLOCA /\
    alloca_bridge fn s /\ alloca_bridge fn se /\ step_inst_base i s = OK se /\
    ^m2v_pvar_word tn s fn s t /\ ^m2v_pvar_taint tg tn fn s /\
    (!v m. FLOOKUP tg.t_var v = SOME m ==> m SUBSET {k | k < 32}) /\
    se.vs_memory = s.vs_memory /\
    (!pvar. pvar IN m2v_fresh_vars fn ==> lookup_var pvar te = lookup_var pvar t) /\
    (!pvar. pvar IN m2v_fresh_vars fn ==> op_taint (step_taint i t te tg) (Var pvar) =
                                         op_taint tg (Var pvar)) ==>
    ^m2v_pvar_word (step_taint i s se tn) se fn se te /\
    ^m2v_pvar_taint (step_taint i t te tg) (step_taint i s se tn) fn se``)
``

val input_m2v_mstore_taint = ``
  inst.inst_opcode = MSTORE /\ inst.inst_outputs = [] /\
  inst.inst_operands = [Var ao; value] /\ lookup_var ao s = SOME a /\
  eval_operand value s = SOME w ==>
  step_taint inst s (mstore (w2n a) w s) tn =
  tn with t_mem :=
    (tn.t_mem DIFF {i | w2n a <= i /\ i < w2n a + 32}) UNION
    {w2n a + k | k IN op_taint tn value}
``

val input_m2v_mstore_pvar_word = ``
  !mask.
  ^(bnorm ``^m2v_pvar_word tn s fn s t``) /\
  lookup_var ao s = SOME a /\ word_agree_except mask x y /\
  (!ao' pvar' addr.
      MEM (ao',pvar',32) (m2v_promo_list fn) /\ lookup_var ao' s = SOME addr ==>
      if pvar' = pvar then ao' = ao
      else regions_disjoint (w2n a,32) (w2n addr,32)) ==>
  ^(bnorm ``^m2v_pvar_word
    (tn with t_mem :=
      (tn.t_mem DIFF {i | w2n (a:bytes32) <= i /\ i < w2n a + 32}) UNION
      {w2n a + k | k IN mask})
    (mstore (w2n a) x s) fn (mstore (w2n a) x s) (update_var pvar y t)``)
``

val input_m2v_store_saved_regions = ``
  ^(bnorm m2v_hyps) /\
  frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\ ~decode_stop G tn fn s /\
  ~in_revert_forward fn s /\
  inst.inst_opcode = MSTORE /\ inst.inst_operands = [Var ao; value] /\
  lookup_var ao s = SOME a /\ eval_operand value s = SOME x /\
  FLOOKUP s.vs_allocas aid = SOME (w2n a,32) ==>
  !f root p addr.
    MEM f stk /\ MEM (root,p,32) (m2v_promo_list f.cf_fn) /\
    lookup_var root f.cf_state = SOME addr ==>
    regions_disjoint (w2n a,32) (w2n addr,32)
``

val input_m2v_store_saved_word = ``
  !a x tn s fn0 sf tf mask.
  ^(bnorm ``^m2v_pvar_word tn s fn0 sf tf``) /\
  (!root p addr. MEM (root,p,32) (m2v_promo_list fn0) /\
       lookup_var root sf = SOME addr ==>
       regions_disjoint (a,32) (w2n addr,32)) ==>
  ^(bnorm ``^m2v_pvar_word
    (tn with t_mem := (tn.t_mem DIFF {i | a <= i /\ i < a + 32}) UNION
                       {a + k | k IN mask})
    (mstore a x s) fn0 sf tf``)
``

val input_m2v_promoted_store_no_prov = ``
  ^(bnorm ``^m2v_hyps /\
    frame_reachable_while F ^m2v_Q vs C stk PG G tn fn inst s /\
    inst.inst_opcode = MSTORE /\ inst.inst_operands = [Var ao; value] /\
    MEM (ao,pvar,32) (m2v_promo_list fn) ==>
    op_prov G value = NONE``)
``

val input_m2v_mload_taint = ``
  inst.inst_opcode = MLOAD /\ inst.inst_outputs = [out] /\
  inst.inst_operands = [Var ao] /\ lookup_var ao s = SOME a ==>
  step_taint inst s (update_var out (mload (w2n a) s) s) tn =
    tn with t_var := set_var_taint tn.t_var [out] (mem_word_taint tn.t_mem (w2n a))
``

fun close tm = list_mk_forall (free_vars tm, tm)

fun from_facts facts result = close (mk_imp (list_mk_conj (map close facts), result))

(* The kept and promoted restrictions of skeleton obligation 4. *)
val forward_step = bnorm ``
  ^m2v_hyps ==>
  !stk stk' PG G tn tg fn inst s t r.
    ^m2v_pair vs C D stk stk' PG G tn tg fn inst s t /\
    ~(^m2v_X G tn fn inst s) /\
    inst.inst_opcode <> INVOKE /\ step_inst_base inst s = r /\ (!e. r <> Error e) ==>
    ^gen_step_result_g ^m2v_Tf (^m2v_pair vs C D) ^m2v_TR stk stk' PG fn inst s t r
      (step_inst_base (^m2v_Ti fn inst) t)``

fun forward_case guard =
  let
    val (outer, quantified) = dest_imp forward_step
    val (vars, implication) = strip_forall quantified
    val (hyps, result) = dest_imp implication
  in
    mk_imp (outer, list_mk_forall (vars, mk_imp (mk_conj (hyps, guard), result)))
  end

fun promoted_case opcode =
  forward_case (bnorm ``inst.inst_opcode = ^opcode /\
    (^m2v_Ti fn inst).inst_opcode = ASSIGN``)

fun pair_without_active_bindings source target =
  let
    val pair = bnorm ``^m2v_pair vs C D stk stk' PG G1 tn1 tg1 fn inst1 ^source ^target``
    val active_bindings = ``
      !bb. lookup_block (^source).vs_current_bb fn.fn_blocks = SOME bb ==>
        m2v_pvars_set fn bb (^source).vs_inst_idx ^target``
    val conjuncts = strip_conj pair
    val remaining = List.filter (fn tm => not (aconv tm active_bindings)) conjuncts
    val _ = if length remaining + 1 = length conjuncts then ()
            else raise Fail "expected one active promoted binding clause"
  in
    list_mk_conj remaining
  end

val transport_case =
  let
    val source = ``se with vs_inst_idx := SUC s.vs_inst_idx``
    val target = ``te with vs_inst_idx := SUC t.vs_inst_idx``
    val rest = pair_without_active_bindings source target
  in
    bnorm ``
      !stk stk' PG fn inst s t se te.
        wf_function fn /\ ssa_form fn /\ m2v_fresh_names_disjoint fn /\
        active_inst fn inst s /\ ~is_terminator inst.inst_opcode /\
        se.vs_current_bb = s.vs_current_bb /\
        (!bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
          m2v_pvars_set fn bb s.vs_inst_idx t) /\
        ^m2v_Ti fn inst = HD (m2v_rewrite_inst fn inst) /\
        (^m2v_Ti fn inst).inst_opcode <> INVOKE /\
        step_inst_base (^m2v_Ti fn inst) t = OK te /\
        (!inst1. active_inst fn inst1 ^source ==> ?G1 tn1 tg1. ^rest) ==>
        ^gen_step_result_g ^m2v_Tf (^m2v_pair vs C D) ^m2v_TR
          stk stk' PG fn inst s t (OK se) (step_inst_base (^m2v_Ti fn inst) t)``
  end

val kept_facts =
  [m2v_kept_restrict_step_statement, m2v_kept_access_statement,
   m2v_kept_pair_carry_statement, input_m2v_alloca_frame,
   input_m2v_alloca_promoted_values]

val promoted_facts =
  [input_m2v_next_slots, input_m2v_rewrite_supply_cursor, input_m2v_step_taint_bound]

val store_facts =
  [input_m2v_mstore_taint, input_m2v_mstore_pvar_word,
   input_m2v_store_saved_regions, input_m2v_store_saved_word,
   input_m2v_promoted_store_no_prov] @ promoted_facts

val load_facts = input_m2v_mload_taint :: promoted_facts

val transport_statement = from_facts [input_m2v_next_slots] transport_case
val kept_statement = from_facts kept_facts (forward_case (bnorm ``^m2v_Ti fn inst = inst``))

val m2v_forward_kept_revert_returndata_statement = close (bnorm ``
  ^m2v_hyps ==>
  !stk stk' PG G tn tg fn inst s t u.
    ^m2v_pair vs C D stk stk' PG G tn tg fn inst s t /\
    ~(^m2v_X G tn fn inst s) /\
    ^m2v_Ti fn inst = inst /\
    inst.inst_opcode = REVERT /\
    step_inst_base inst s = Abort Revert_abort u ==>
    ?u'. step_inst_base inst t = Abort Revert_abort u' /\
         u'.vs_returndata = u.vs_returndata``)

val m2v_kept_return_access_statement = bnorm ``
  !vs C D stk PG G tn fn i s su.
    o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_djmp_inv 8) C.ctx_functions /\
    o1_initial_state_ok vs /\ src_inv_of F o2_ptr_ok D C vs /\
    EVERY m2v_promotable_wf C.ctx_functions /\
    EVERY m2v_return_size_bounded C.ctx_functions /\
    EVERY m2v_promo_sizes_bounded C.ctx_functions /\
    frame_reachable_while F ^m2v_Q vs C stk PG G tn fn i s /\
    active_inst fn i s /\ ~decode_stop G tn fn s /\
    ~in_revert_forward fn s /\ i.inst_opcode = RETURN /\
    FST (m2v_rewrite_inst_supply (m2v_promo_list fn) su i) = [i] ==>
    !off len b.
      MEM (off,len) (source_memory_read_ranges i s ++ source_memory_write_ranges i s) /\
      off <= b /\ b < off + len ==> b NOTIN ^m2v_promoted_bytes fn s stk``

val m2v_jump_entry_statement = close (bnorm ``
  ^m2v_hyps ==>
  !stk stk' PG G tn tg fn inst s t lbl.
    ^m2v_pair vs C D stk stk' PG G tn tg fn inst s t /\
    ~decode_stop G tn fn s /\
    MEM inst.inst_opcode [JMP; JNZ; DJMP] /\
    step_inst_base inst s = OK (jump_to lbl s) /\ ~s.vs_halted ==>
    ^gen_block_pair_g ^m2v_Tf (^m2v_pair vs C D) stk stk' PG fn
      (jump_to lbl s) (jump_to lbl t)``)

val m2v_pvars_set_edge_statement = close ``
  wf_function fn /\ MEM bb fn.fn_blocks /\
  fn_cfg_edge fn bb.bb_label succ.bb_label /\
  get_instruction bb k = SOME i /\ is_terminator i.inst_opcode /\
  m2v_pvars_set fn bb k t /\
  (!ao pvar sz. MEM (ao,pvar,sz) (m2v_promo_list fn) ==>
      lookup_var pvar t1 = lookup_var pvar t) ==>
  m2v_pvars_set fn succ (phi_prefix_length succ.bb_instructions) t1``

val store_statement = from_facts store_facts (promoted_case ``MSTORE``)
val load_statement = from_facts load_facts (promoted_case ``MLOAD``)

val _ = List.app
  (fn (name, tm) =>
    if null (free_vars tm) andalso type_of tm = Type.bool then
      print (name ^ ": closed Boolean statement\n")
    else raise Fail (name ^ ": expected a closed Boolean statement"))
  [("m2v_forward_promoted_transport_kernel", transport_statement),
   ("m2v_forward_kept_kernel", kept_statement),
   ("m2v_forward_mstore_kernel", store_statement),
   ("m2v_forward_mload_kernel", load_statement)]

Triviality m2v_eval_restricted:
  (!v. oper = Var v ==> v NOTIN fresh) ==>
  eval_operand oper (s with vs_vars := DRESTRICT s.vs_vars (COMPL fresh)) =
  eval_operand oper s
Proof
  Cases_on `oper` >> simp[eval_operand_def, lookup_var_def, FLOOKUP_DRESTRICT]
QED

Triviality m2v_fresh_update_restricted:
  v IN fresh ==>
  (update_var v w s) with vs_vars :=
      DRESTRICT (update_var v w s).vs_vars (COMPL fresh) =
  s with vs_vars := DRESTRICT s.vs_vars (COMPL fresh)
Proof
  simp[update_var_def, GSYM fmap_EQ_THM, DRESTRICT_DEF, FDOM_FUPDATE,
       EXTENSION, FAPPLY_FUPDATE_THM] >>
  metis_tac[]
QED

Triviality m2v_hidden_mstore:
  !a w mask. taint_agree dyn D X tn s t /\
  (!i. a <= i /\ i < a + 32 ==> i IN X) ==>
  taint_agree dyn D X
    (tn with t_mem :=
       (tn.t_mem DIFF {i | a <= i /\ i < a + 32}) UNION
       {a + k | k IN mask})
    (mstore a w s) t
Proof
  rpt strip_tac >>
  qmatch_goalsub_abbrev_tac `tn with t_mem := M` >>
  `taint_agree dyn D X (tn with t_mem := M)
    (s with vs_memory := (mstore a w s).vs_memory)
    (t with vs_memory := t.vs_memory)` suffices_by simp[mstore_def] >>
  irule taint_agree_memory_update >>
  qpat_assum `taint_agree _ _ _ _ _ _` (irule_at Any) >>
  rpt strip_tac >>
  `~(a <= i /\ i < a + 32)` by metis_tac[] >>
  `i NOTIN tn.t_mem` by gvs[Abbr `M`] >>
  simp[ld_mstore_bytes] >>
  irule taint_agree_memory >> metis_tac[]
QED

Triviality m2v_store_dispatch:
  inst.inst_opcode = MSTORE /\
  (HD (FST (m2v_rewrite_inst_supply (m2v_promo_list fn) su inst))).inst_opcode = ASSIGN ==>
  ?ao pvar value.
    MEM (ao,pvar,32) (m2v_promo_list fn) /\
    inst.inst_operands = [Var ao; value] /\
    FST (m2v_rewrite_inst_supply (m2v_promo_list fn) su inst) =
      [inst with <| inst_opcode := ASSIGN; inst_operands := [value];
                    inst_outputs := [pvar] |>] /\
    m2v_rewrite_inst fn inst =
      [inst with <| inst_opcode := ASSIGN; inst_operands := [value];
                    inst_outputs := [pvar] |>]
Proof
  simp[m2v_rewrite_inst_supply_def, m2v_rewrite_inst_def] >> strip_tac >>
  Cases_on `FIND (\(a,_,_). MEM (Var a) inst.inst_operands)
    (m2v_promo_list fn)` >> gvs[] >>
  rename1 `FIND _ _ = SOME entry` >> PairCases_on `entry` >>
  drule FIND_MEM >> strip_tac >>
  Cases_on `entry2 = 32` >> gvs[m2v_promote_inst_supply_def, m2v_promote_inst_def] >>
  namedCases_on `inst.inst_operands` ["", "off rest"] >> gvs[] >>
  namedCases_on `rest` ["", "value tail"] >> gvs[] >>
  Cases_on `tail` >> gvs[] >>
  Cases_on `off = Var entry0` >> gvs[] >>
  metis_tac[]
QED

Triviality m2v_store_steps:
  inst.inst_opcode = MSTORE /\ inst.inst_operands = [Var ao; value] /\
  (!v. value = Var v ==> v NOTIN fresh) /\
  taint_agree dyn D X tn s
    (t with vs_vars := DRESTRICT t.vs_vars (COMPL fresh)) /\
  step_inst_base inst s = r /\ (!e. r <> Error e) ==>
  ?a x y. lookup_var ao s = SOME a /\ eval_operand value s = SOME x /\
    r = OK (mstore (w2n a) x s) /\
    word_agree_except (op_taint tn value) x y /\
    step_inst_base (inst with <|inst_opcode := ASSIGN;
      inst_operands := [value]; inst_outputs := [pvar]|>) t =
      OK (update_var pvar y t)
Proof
  strip_tac >>
  gvs[step_inst_base_opcode_eqs, exec_write2_def, eval_operand_def, AllCaseEqs()] >>
  drule_all taint_agree_operand_value >> strip_tac >>
  drule m2v_eval_restricted >>
  disch_then (qspec_then `t` assume_tac) >> gvs[] >>
  metis_tac[]
QED

Triviality m2v_scan_fresh_prefix:
  !insts cnt promos fresh.
    (!v. v IN fresh ==> isPREFIX "alloca_" v) ==>
    !v. v IN SND (SND (FOLDL (m2v_scan_step dfg) (cnt,promos,fresh) insts)) ==>
    isPREFIX "alloca_" v
Proof
  Induct >> simp[] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `m2v_scan_step dfg (cnt,promos,fresh) h` >>
  rename1 `m2v_scan_step _ _ _ = (c, rest)` >> PairCases_on `rest` >>
  first_x_assum (qspecl_then [`c`, `rest0`, `rest1`] mp_tac) >> simp[] >>
  impl_tac >- (rpt strip_tac >>
    gvs[m2v_scan_step_def, AllCaseEqs(), m2v_fresh_var_def,
        stringTheory.STRCAT_def, rich_listTheory.IS_PREFIX_APPEND]) >>
  simp[]
QED

Triviality m2v_row8_source_facts:
  o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_djmp_inv 8) C.ctx_functions ==>
  !fn. MEM fn C.ctx_functions ==>
    wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\ m2v_fresh_names_disjoint fn
Proof
  simp[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM,
       o2_fn_row_djmp_inv_def, o2_fn_row_def, wf_ssa_def] >>
  rpt strip_tac >>
  fs[m2v_fresh_names_disjoint_def, m2v_fresh_vars_def, m2v_scan_def] >>
  rpt strip_tac >>
  `isPREFIX "alloca_" v` by
    (mp_tac (Q.SPECL [`FILTER (\i. i.inst_opcode = ALLOCA) (fn_insts fn)`,
                     `0`, `[]`, `{}`]
       (Q.INST [`dfg` |-> `dfg_build_function fn`] m2v_scan_fresh_prefix)) >>
     simp[] >> disch_then (qspec_then `v` mp_tac) >> simp[]) >>
  `MEM v (fn_ir_vars fn)` by
    (fs[fn_ir_vars_member, inst_uses_def, MEM_operand_vars_eq_Var] >>
     metis_tac[venomFnInstsProofsTheory.mem_fn_insts_blocks_rev, fn_insts_def]) >>
  fs[] >> metis_tac[]
QED

Triviality m2v_promo_store_regions:
  wf_function fn /\ ssa_form fn /\ allocas_non_overlapping s /\
  MEM (ao,pvar,32) (m2v_promo_list fn) /\ lookup_var ao s = SOME a /\
  (!root p sz ai.
     MEM (root,p,sz) (m2v_promo_list fn) /\ MEM ai (fn_insts fn) /\
     ai.inst_opcode = ALLOCA /\ ai.inst_outputs = [root] ==>
     !addr. lookup_var root s = SOME addr ==>
       FLOOKUP s.vs_allocas ai.inst_id = SOME (w2n addr,sz)) ==>
  (!i. w2n a <= i /\ i < w2n a + 32 ==> in_promoted_region fn s i) /\
  (!root p addr. MEM (root,p,32) (m2v_promo_list fn) /\
       lookup_var root s = SOME addr ==>
       if p = pvar then root = ao
       else regions_disjoint (w2n a,32) (w2n addr,32))
Proof
  strip_tac >>
  qpat_assum `MEM (ao,pvar,32) _`
    (strip_assume_tac o MATCH_MP m2v_promo_list_inst_in_promoted_ids) >>
  rename1 `ai.inst_id IN m2v_promoted_ids fn` >>
  `FLOOKUP s.vs_allocas ai.inst_id = SOME (w2n a,32)` by metis_tac[] >>
  conj_tac >- (simp[in_promoted_region_def] >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >> IF_CASES_TAC
  >- metis_tac[m2v_promo_list_pvar_unique, pairTheory.PAIR_EQ] >>
  `ao <> root` by metis_tac[m2v_promo_list_ao_unique, pairTheory.PAIR_EQ] >>
  qpat_assum `MEM (root,p,32) _`
    (strip_assume_tac o MATCH_MP m2v_promo_list_inst_in_promoted_ids) >>
  rename1 `aj.inst_outputs = [root]` >>
  `ai.inst_id <> aj.inst_id` by
    (strip_tac >> `ai = aj` by metis_tac[wf_fn_inst_id_inj] >> gvs[]) >>
  `FLOOKUP s.vs_allocas aj.inst_id = SOME (w2n addr,32)` by metis_tac[] >>
  fs[allocas_non_overlapping_def, regions_disjoint_def] >> metis_tac[]
QED

fun kernel_input tm = SPECL (free_vars tm) (ASSUME (close tm))
val m2v_mstore_taint = kernel_input input_m2v_mstore_taint
val m2v_mstore_pvar_word = kernel_input input_m2v_mstore_pvar_word
val m2v_store_saved_regions = kernel_input input_m2v_store_saved_regions
val m2v_store_saved_word = kernel_input input_m2v_store_saved_word
val m2v_next_slots = kernel_input input_m2v_next_slots

Theorem m2v_forward_promoted_transport_kernel:
  ^transport_statement
Proof
  rpt strip_tac >> simp[] >> rpt strip_tac >>
  `active_inst fn inst1 (s with vs_inst_idx := SUC s.vs_inst_idx)` by
    (qpat_assum `active_inst fn inst1 _` (mp_tac o REWRITE_RULE [active_inst_def]) >>
     simp[active_inst_def]) >>
  `!bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
        m2v_pvars_set fn bb (SUC s.vs_inst_idx) (te with vs_inst_idx := SUC t.vs_inst_idx)` by
    (mp_tac (Q.INST [`next` |-> `inst1:instruction`, `t'` |-> `te:venom_state`] m2v_next_slots) >>
     simp[] >> metis_tac[]) >>
  qpat_x_assum `!i. active_inst fn i _ ==> ?G1 tn1 tg1. _`
    (qspec_then `inst1` (mp_tac o SIMP_RULE (srw_ss()) [arithmeticTheory.ADD_COMM])) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  strip_tac >> qexistsl_tac [`G1`, `tn1`, `tg1`] >> simp[arithmeticTheory.ADD_COMM] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED


Triviality m2v_store_taint_other_region:
  regions_disjoint (a,32) (b,32) ==>
  mem_word_taint M b SUBSET
  mem_word_taint ((M DIFF {k | a <= k /\ k < a + 32}) UNION N) b
Proof
  simp[mem_word_taint_def, SUBSET_DEF, regions_disjoint_def] >>
  rpt strip_tac >> decide_tac
QED

Theorem m2v_forward_mstore_kernel:
  ^store_statement
Proof
  rpt strip_tac >>
  drule frame_reachable_while_unrestricted >> strip_tac >>
  drule frame_reachable_functions_member >> strip_tac >>
  `active_inst fn inst s` by metis_tac[contextRawReachableTheory.raw_reachable_active,
    frameRawProjectionTheory.frame_reachable_raw, m2v_row8_source_facts, EVERY_MEM] >>
  `wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\ m2v_fresh_names_disjoint fn` by
    (drule_all m2v_row8_source_facts >> simp[]) >>
  `MEM inst (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `inst.inst_outputs = []` by (drule_all fn_inst_wf_MEM >> simp[inst_wf_def]) >>
  fs[] >> drule_all m2v_store_dispatch >> strip_tac >>
  rename1 `MEM (ao,pvar,32) (m2v_promo_list fn)` >>
  rename1 `inst.inst_operands = [Var ao; value]` >>
  `!v. value = Var v ==> v NOTIN m2v_fresh_vars fn` by
    (fs[m2v_fresh_names_disjoint_def] >> metis_tac[MEM]) >>
  `pvar IN m2v_fresh_vars fn` by metis_tac[m2v_promo_list_in_fresh_vars] >>
  drule_all m2v_store_steps >> disch_then (qspec_then `pvar` strip_assume_tac) >>
  rename1 `lookup_var ao s = SOME a` >>
  rename1 `eval_operand value s = SOME x` >>
  rename1 `word_agree_except (op_taint tn value) x y` >>
  drule_all m2v_promo_store_regions >> strip_tac >>
  `!f root p addr. MEM f stk /\ MEM (root,p,32) (m2v_promo_list f.cf_fn) /\
    lookup_var root f.cf_state = SOME addr ==>
    regions_disjoint (w2n a,32) (w2n addr,32)` by
    (`?ai. MEM ai (fn_insts fn) /\ ai.inst_opcode = ALLOCA /\
           ai.inst_outputs = [ao]` by metis_tac[m2v_promo_list_is_alloca] >>
     pop_assum strip_assume_tac >>
     `FLOOKUP s.vs_allocas ai.inst_id = SOME (w2n a,32)` by metis_tac[] >>
     fs[] >>
     mp_tac (Q.INST [`aid` |-> `ai.inst_id`] m2v_store_saved_regions) >>
     simp[]) >>
  qabbrev_tac `j = inst with <|inst_opcode := ASSIGN; inst_operands := [value];
                               inst_outputs := [pvar]|>` >>
  `eval_operand value t = SOME y` by
    (qpat_x_assum `step_inst_base j t = OK _` mp_tac >>
     simp[Abbr `j`, step_inst_base_opcode_eqs] >>
     Cases_on `eval_operand value t` >> simp[] >>
     disch_then (mp_tac o Q.AP_TERM `lookup_var pvar`) >> simp[lookup_var_update]) >>
  `step_taint j t (update_var pvar y t) tg =
      tg with t_var := tg.t_var |+ (pvar,op_taint tg value)` by
    simp[Abbr `j`, step_taint_def, mem_taint_def, step_writes_def, written_taint_def,
         source_memory_write_ranges_def, range_bytes_def, out_taint_def, new_site_bytes_def,
         store_taint_def, imm_taint_def, adopt_reset_def, set_var_taint_def, update_var_def,
         taint_component_equality, EXTENSION, FLOOKUP_DEF, SF CONJ_ss] >>
  `op_taint tg value SUBSET op_taint tn value` by (Cases_on `value` >> fs[op_taint_def]) >>
  simp[is_terminator_def] >>
  rpt strip_tac >>
  qexistsl_tac [`step_prov PG G inst (mstore (w2n a) x s)`,
               `step_taint inst s (mstore (w2n a) x s) tn`,
               `step_taint j t (update_var pvar y t) tg`] >>
  conj_tac
  >- (irule (SRULE [mode_step_taint_false] (Q.SPEC `F` frame_reachable_while_next)) >>
      qpat_assum `frame_reachable_while F _ _ _ _ _ _ _ _ _ _` (irule_at Any) >>
      qexists_tac `0` >> fs[step_inst_non_invoke, is_terminator_def]) >>
  drule_all m2v_mstore_taint >> disch_then (qspec_then `tn` SUBST1_TAC) >>
  qmatch_goalsub_abbrev_tac `tn with t_mem := M` >>
  `!b. regions_disjoint (w2n a,32) (b,32) ==>
       mem_word_taint tn.t_mem b SUBSET mem_word_taint M b` by
    simp[Abbr `M`, m2v_store_taint_other_region] >>
  `s.vs_inst_idx = t.vs_inst_idx` by
    (drule taint_agree_frame >>
     disch_then (mp_tac o Q.AP_TERM `\u. u.vs_inst_idx`) >> simp[]) >>
  `!i. in_promoted_region fn (mstore (w2n a) x s with vs_inst_idx := i) =
        in_promoted_region fn s` by
    simp[FUN_EQ_THM, in_promoted_region_def, mstore_preserves] >>
  rpt conj_tac
  >- (qpat_assum `LIST_REL _ stk stk'` (mp_tac o REWRITE_RULE [LIST_REL_EL_EQN]) >>
      REWRITE_TAC [LIST_REL_EL_EQN] >>
      strip_tac >> conj_tac >- simp[] >>
      gen_tac >> disch_tac >> rename1 `n < LENGTH stk` >>
      qpat_assum `!k. k < LENGTH stk ==> _` (qspec_then `n` mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      BETA_TAC >> DISCH_THEN STRIP_ASSUME_TAC >> simp[] >>
      conj_tac
      >- (qexistsl_tac [`saved`, `saved_tg`] >> simp[] >>
          rpt strip_tac >> irule SUBSET_TRANS >>
          qexists_tac `mem_word_taint tn.t_mem (w2n addr)` >>
          metis_tac[EL_MEM]) >>
      `!root p va. MEM (root,p,32) (m2v_promo_list (EL n stk).cf_fn) /\
        lookup_var root (EL n stk).cf_state = SOME va ==>
        regions_disjoint (w2n a,32) (w2n va,32)` by metis_tac[EL_MEM] >>
      qspecl_then [`w2n a`, `x`, `tn`, `s`, `(EL n stk).cf_fn`,
        `(EL n stk).cf_state`, `(EL n stk').cf_state`, `op_taint tn value`]
        mp_tac m2v_store_saved_word >>
      simp[Abbr `M`] >> impl_tac >- (conj_tac >> FIRST_ASSUM ACCEPT_TAC) >> simp[])
  >- (simp[] >>
      `taint_agree (ctx_has_dalloca C) D
        {i | in_promoted_region fn s i \/
             EXISTS (\f. in_promoted_region f.cf_fn f.cf_state i) stk}
        (tn with t_mem := M) (mstore (w2n a) x s)
        (t with vs_vars := DRESTRICT t.vs_vars (COMPL (m2v_fresh_vars fn)))` by
        (qpat_assum `taint_agree _ _ _ tn s _`
           (mp_tac o MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO]
             (Q.SPECL [`w2n (a:256 word)`, `x`, `op_taint tn value`] m2v_hidden_mstore))) >>
         simp[Abbr `M`]) >>
      `(update_var pvar y t with
          vs_vars := DRESTRICT (update_var pvar y t).vs_vars
            (COMPL (m2v_fresh_vars fn))) =
        t with vs_vars := DRESTRICT t.vs_vars (COMPL (m2v_fresh_vars fn))` by
        simp[m2v_fresh_update_restricted] >>
      pop_assum (assume_tac o SIMP_RULE (srw_ss()) [] o
        Q.AP_TERM `\u. u with vs_inst_idx := SUC t.vs_inst_idx`) >>
      qpat_assum `taint_agree _ _ _ (tn with t_mem := M) _ _`
        (mp_tac o Q.INST [`n` |-> `SUC t.vs_inst_idx`] o
         MATCH_MP taint_agree_inst_idx) >> simp[update_var_def])
  >- (simp[mstore_preserves] >>
      mp_tac (Q.INST [`next` |-> `inst1`, `t'` |-> `update_var pvar y t`]
        m2v_next_slots) >> simp[] >>
      impl_tac >- (fs[active_inst_def, mstore_preserves] >> metis_tac[]) >> simp[])
  >- (fs[allocas_non_overlapping_def, mstore_preserves] >> FIRST_ASSUM ACCEPT_TAC)
  >- (simp[lookup_var_def, mstore_preserves, mstore_def] >>
      fs[lookup_var_def] >> metis_tac[])
  >- (mp_tac (Q.SPEC `op_taint tn value` m2v_mstore_pvar_word) >>
      fs[Abbr `M`, lookup_var_def, mload_def] >>
      impl_tac >- (rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >> simp[])
  >- (simp[mstore_preserves] >> gen_tac >> strip_tac >>
      Cases_on `in_promoted_region fn s b` >> simp[] >>
      `~(w2n a <= b /\ b < w2n a + 32)` by
        (qpat_assum `!i. _ ==> in_promoted_region fn s i` (qspec_then `b` mp_tac) >>
         simp[]) >>
      qpat_x_assum `!b. b IN tg.t_mem /\ _ ==> _` (qspec_then `b` mp_tac) >>
      simp[Abbr `M`] >> metis_tac[])
  >- (simp[] >> gen_tac >> strip_tac >> `v <> pvar` by metis_tac[] >>
      qpat_x_assum `!v. _ ==> op_taint tg _ SUBSET _` (qspec_then `v` mp_tac) >>
      simp[op_taint_def, FLOOKUP_UPDATE])
  >- simp[]
  >- simp[]
  >- simp[]
  >> simp[lookup_var_def, mstore_def, op_taint_def, FLOOKUP_UPDATE] >>
  rpt gen_tac >> strip_tac >> rename1 `MEM (root,p,32) (m2v_promo_list fn)` >>
  Cases_on `p = pvar` >> simp[]
  >- (`root = ao` by metis_tac[m2v_promo_list_pvar_unique, pairTheory.PAIR_EQ] >>
      `addr = a` by fs[lookup_var_def] >>
      gvs[] >> irule SUBSET_TRANS >> qexists_tac `op_taint tn value` >>
      simp[Abbr `M`, SUBSET_DEF, mem_word_taint_def] >>
      rpt strip_tac >>
      `op_taint tn value SUBSET {k | k < 32}` by
        (irule dload_op_taint_bound >>
         qpat_assum `frame_reachable F vs C stk PG G tn fn inst s`
           (ACCEPT_TAC o CONJUNCT1 o MATCH_MP (SPEC_ALL dload_reachable_taint_bounds))) >>
      fs[SUBSET_DEF, op_taint_def] >> metis_tac[arithmeticTheory.ADD_COMM]) >>
  qpat_assum `!ao pvar addr. _ ==> op_taint tg _ SUBSET _`
    (qspecl_then [`root`, `p`, `addr`] mp_tac) >>
  simp[lookup_var_def, op_taint_def] >>
  strip_tac >> irule SUBSET_TRANS >> qexists_tac `mem_word_taint tn.t_mem (w2n addr)` >>
  simp[] >> metis_tac[lookup_var_def]
QED

Triviality m2v_load_dispatch:
  inst.inst_opcode = MLOAD /\
  (HD (FST (m2v_rewrite_inst_supply (m2v_promo_list fn) su inst))).inst_opcode = ASSIGN ==>
  ?ao pvar.
    MEM (ao,pvar,32) (m2v_promo_list fn) /\
    inst.inst_operands = [Var ao] /\
    FST (m2v_rewrite_inst_supply (m2v_promo_list fn) su inst) =
      [inst with <|inst_opcode := ASSIGN; inst_operands := [Var pvar]|>] /\
    m2v_rewrite_inst fn inst =
      [inst with <|inst_opcode := ASSIGN; inst_operands := [Var pvar]|>]
Proof
  simp[m2v_rewrite_inst_supply_def, m2v_rewrite_inst_def] >> strip_tac >>
  Cases_on `FIND (\(a,_,_). MEM (Var a) inst.inst_operands)
    (m2v_promo_list fn)` >> gvs[] >>
  rename1 `FIND _ _ = SOME entry` >> PairCases_on `entry` >>
  drule FIND_MEM >> strip_tac >>
  Cases_on `entry2 = 32` >> gvs[m2v_promote_inst_supply_def, m2v_promote_inst_def] >>
  namedCases_on `inst.inst_operands` ["", "off tail"] >> gvs[] >>
  Cases_on `tail` >> gvs[] >>
  Cases_on `off = Var entry0` >> gvs[] >> metis_tac[]
QED

Triviality m2v_load_slot_bound:
  wf_function fn /\ m2v_promotable_wf fn /\ active_inst fn inst s /\
  inst.inst_opcode = MLOAD /\ inst.inst_operands = [Var ao] /\
  MEM (ao,pvar,32) (m2v_promo_list fn) /\
  (!bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
         m2v_pvars_set fn bb s.vs_inst_idx t) ==>
  IS_SOME (lookup_var pvar t)
Proof
  strip_tac >>
  fs[active_inst_def, wf_function_def, fn_labels_def] >>
  irule m2v_pvars_set_use_is_some >> qexistsl_tac [`ao`, `bb`, `fn`, `s.vs_inst_idx`] >>
  simp[wf_function_def, fn_labels_def] >>
  metis_tac[MEM_lookup_block]
QED

Triviality m2v_nonfresh_update_restricted:
  v NOTIN fresh ==>
  (update_var v w s) with vs_vars :=
      DRESTRICT (update_var v w s).vs_vars (COMPL fresh) =
  update_var v w (s with vs_vars := DRESTRICT s.vs_vars (COMPL fresh))
Proof
  simp[update_var_def, GSYM fmap_EQ_THM, DRESTRICT_DEF, FDOM_FUPDATE,
       EXTENSION, FAPPLY_FUPDATE_THM] >>
  metis_tac[]
QED

Triviality m2v_load_steps:
  inst.inst_opcode = MLOAD /\ inst.inst_outputs = [out] /\
  inst.inst_operands = [Var ao] /\ MEM (ao,pvar,32) (m2v_promo_list fn) /\
  IS_SOME (lookup_var pvar t) /\ ^(bnorm ``^m2v_pvar_word tn s fn s t``) /\
  step_inst_base inst s = r /\ (!e. r <> Error e) ==>
  ?a y. lookup_var ao s = SOME a /\
    r = OK (update_var out (mload (w2n a) s) s) /\
    word_agree_except (mem_word_taint tn.t_mem (w2n a)) (mload (w2n a) s) y /\
    step_inst_base (inst with <|inst_opcode := ASSIGN;
        inst_operands := [Var pvar]|>) t = OK (update_var out y t)
Proof
  strip_tac >>
  gvs[step_inst_base_opcode_eqs, exec_read1_def, eval_operand_def, AllCaseEqs()] >>
  first_x_assum drule_all >> strip_tac >> gvs[] >>
  qexists_tac `w` >> fs[word_agree_except_def, mem_word_taint_def] >> metis_tac[]
QED

val m2v_mload_taint = kernel_input input_m2v_mload_taint

Theorem m2v_forward_mload_kernel:
  ^load_statement
Proof
  rpt strip_tac >>
  drule frame_reachable_while_unrestricted >> strip_tac >>
  drule frame_reachable_functions_member >> strip_tac >>
  `active_inst fn inst s` by metis_tac[contextRawReachableTheory.raw_reachable_active,
    frameRawProjectionTheory.frame_reachable_raw, m2v_row8_source_facts, EVERY_MEM] >>
  `wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\ m2v_fresh_names_disjoint fn` by
    (drule_all m2v_row8_source_facts >> simp[]) >>
  `MEM inst (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `?out. inst.inst_outputs = [out]` by
    (drule_all fn_inst_wf_MEM >> simp[inst_wf_def] >>
     Cases_on `inst.inst_outputs` >> fs[LENGTH_NIL]) >>
  pop_assum strip_assume_tac >>
  drule_all m2v_load_dispatch >> strip_tac >>
  rename1 `MEM (ao,pvar,32) (m2v_promo_list fn)` >>
  `s.vs_inst_idx = t.vs_inst_idx` by
    (drule taint_agree_frame >>
     disch_then (mp_tac o Q.AP_TERM `\u. u.vs_inst_idx`) >> simp[]) >>
  `m2v_promotable_wf fn` by fs[EVERY_MEM] >>
  `IS_SOME (lookup_var pvar t)` by
    (irule m2v_load_slot_bound >> qexistsl_tac [`ao`, `fn`, `inst`, `s`] >> fs[]) >>
  `out NOTIN m2v_fresh_vars fn` by (fs[m2v_fresh_names_disjoint_def] >> metis_tac[MEM]) >>
  `!root p sz. MEM (root,p,sz) (m2v_promo_list fn) ==> root <> out` by
    (rpt strip_tac >> drule m2v_promo_list_is_alloca >> strip_tac >>
     rename1 `ai.inst_opcode = ALLOCA` >>
     `ai = inst` by metis_tac[ssa_alloca_output_unique, MEM] >> fs[]) >>
  drule_all m2v_load_steps >> strip_tac >>
  rename1 `lookup_var ao s = SOME a` >>
  qabbrev_tac `x = mload (w2n a) s` >>
  qabbrev_tac `j = inst with <|inst_opcode := ASSIGN; inst_operands := [Var pvar]|>` >>
  `lookup_var pvar t = SOME y` by
    (qpat_x_assum `step_inst_base j t = OK _` mp_tac >>
     simp[Abbr `j`, step_inst_base_opcode_eqs, eval_operand_def] >>
     Cases_on `lookup_var pvar t` >> simp[] >>
     disch_then (mp_tac o Q.AP_TERM `lookup_var out`) >> simp[lookup_var_update]) >>
  `step_taint j t (update_var out y t) tg =
      tg with t_var := tg.t_var |+ (out,op_taint tg (Var pvar))` by
    simp[Abbr `j`, step_taint_def, mem_taint_def, step_writes_def, written_taint_def,
         source_memory_write_ranges_def, range_bytes_def, out_taint_def, new_site_bytes_def,
         store_taint_def, imm_taint_def, adopt_reset_def, set_var_taint_def, update_var_def,
         taint_component_equality, EXTENSION, FLOOKUP_DEF, SF CONJ_ss, eval_operand_def] >>
  `op_taint tg (Var pvar) SUBSET mem_word_taint tn.t_mem (w2n a)` by
    (qpat_assum `!ao pvar addr. _ ==> op_taint tg _ SUBSET _`
      (qspecl_then [`ao`, `pvar`, `a`] mp_tac) >> simp[]) >>
  simp[is_terminator_def] >> rpt strip_tac >>
  qexistsl_tac [`step_prov PG G inst (update_var out x s)`,
    `step_taint inst s (update_var out x s) tn`,
    `step_taint j t (update_var out y t) tg`] >>
  conj_tac
  >- (qpat_assum `s.vs_inst_idx = t.vs_inst_idx` (ONCE_REWRITE_TAC o single o GSYM) >>
      irule (SRULE [mode_step_taint_false] (Q.SPEC `F` frame_reachable_while_next)) >>
      qpat_assum `frame_reachable_while F _ _ _ _ _ _ _ _ _ _` (irule_at Any) >>
      qexists_tac `0` >> fs[step_inst_non_invoke, is_terminator_def]) >>
  `!i. in_promoted_region fn (update_var out x s with vs_inst_idx := i) =
       in_promoted_region fn s` by
    simp[FUN_EQ_THM, in_promoted_region_def, update_var_def] >>
  `step_taint inst s (update_var out x s) tn =
    tn with t_var := set_var_taint tn.t_var [out] (mem_word_taint tn.t_mem (w2n a))` by
    simp[Abbr `x`, m2v_mload_taint, set_var_taint_def] >>
  simp[update_var_preserves] >>
  rpt conj_tac
  >- (fs[mload_def, update_var_def] >> FIRST_ASSUM ACCEPT_TAC)
  >- (`(update_var out y t with
          vs_vars := DRESTRICT (update_var out y t).vs_vars
            (COMPL (m2v_fresh_vars fn))) =
        update_var out y
          (t with vs_vars := DRESTRICT t.vs_vars (COMPL (m2v_fresh_vars fn)))` by
        simp[m2v_nonfresh_update_restricted] >>
      pop_assum (assume_tac o SIMP_RULE (srw_ss()) [] o
        Q.AP_TERM `\u. u with vs_inst_idx := SUC t.vs_inst_idx`) >>
      drule_all taint_agree_update_var >>
      disch_then (qspec_then `out` mp_tac) >>
      disch_then (mp_tac o Q.INST [`n` |-> `SUC t.vs_inst_idx`] o
        MATCH_MP taint_agree_inst_idx) >> simp[set_var_taint_def, update_var_def])
  >- (mp_tac (Q.INST [`next` |-> `inst1`, `t'` |-> `update_var out y t`]
        m2v_next_slots) >> simp[] >>
      impl_tac >- (fs[active_inst_def, update_var_preserves] >> metis_tac[]) >> simp[])
  >- (fs[allocas_non_overlapping_def, update_var_preserves] >> FIRST_ASSUM ACCEPT_TAC)
  >- (rpt strip_tac >> fs[lookup_var_def, update_var_def, FLOOKUP_UPDATE] >>
      `ao' <> out` by metis_tac[] >> fs[] >> metis_tac[])
  >- (rpt strip_tac >>
      `ao' <> out /\ pvar' <> out` by metis_tac[m2v_promo_list_in_fresh_vars] >>
      fs[mload_def, lookup_var_def, update_var_def, FLOOKUP_UPDATE] >>
      qpat_x_assum `!ao pvar addr. _ ==> ?w. FLOOKUP t.vs_vars pvar = SOME w /\ _`
        (qspecl_then [`ao'`, `pvar'`, `addr`] mp_tac) >> simp[])
  >- (qpat_x_assum `!b. b IN tg.t_mem /\ _ ==> _` mp_tac >> simp[] >> metis_tac[])
  >- (gen_tac >> strip_tac >> Cases_on `v = out` >>
      simp[op_taint_def, set_var_taint_def, FLOOKUP_UPDATE]
      >- fs[op_taint_def] >>
      qpat_x_assum `!v. _ ==> op_taint tg _ SUBSET _` (qspec_then `v` mp_tac) >>
      simp[op_taint_def])
  >> simp[lookup_var_def, update_var_def, set_var_taint_def, FLOOKUP_UPDATE, op_taint_def] >>
  rpt strip_tac >> `ao' <> out /\ pvar' <> out` by metis_tac[m2v_promo_list_in_fresh_vars] >>
  fs[lookup_var_def, op_taint_def] >> metis_tac[]
QED

val m2v_kept_restrict_step = kernel_input m2v_kept_restrict_step_statement
val m2v_kept_access_disjoint = kernel_input m2v_kept_access_statement
val m2v_kept_pair_carry = kernel_input m2v_kept_pair_carry_statement

Triviality m2v_scratch_enters_block_bridge:
  enters_block fn s s' /\ ssa_form fn /\ alloca_bridge fn s ==>
  alloca_bridge fn s'
Proof
  rw[enters_block_def] >>
  drule_then strip_assume_tac venomInstTheory.selected_block_mem >>
  drule_then strip_assume_tac eval_phis_preserves_alloca_fields >>
  simp[alloca_bridge_def] >> rpt strip_tac >>
  rename1 `MEM ai (fn_insts fn)` >>
  `lookup_var ao s_phi = lookup_var ao s` by
    (simp[lookup_var_def] >> irule eval_phis_flookup_not_phi_output >>
     goal_assum (drule_at Any) >> rpt strip_tac >>
     rename1 `MEM phi bb.bb_instructions` >>
     `MEM phi (fn_insts fn)` by metis_tac[MEM_fn_insts] >>
     `phi = ai` by metis_tac[ssa_alloca_output_unique, MEM] >> gvs[]) >>
  gvs[lookup_var_def, alloca_bridge_def] >> metis_tac[]
QED

Theorem m2v_scratch_step_bridge:
  step_inst fuel C inst s = OK t /\ wf_function fn /\ ssa_form fn /\
  MEM inst (fn_insts fn) /\ alloca_bridge fn s /\ alloca_inv s /\
  s.vs_alloca_next < dimword (:256) ==> alloca_bridge fn t
Proof
  strip_tac >> Cases_on `inst.inst_opcode = INVOKE`
  >- (drule_all invoke_success_allocas >> strip_tac >>
      simp[alloca_bridge_def] >> rpt strip_tac >>
      rename1 `MEM ai (fn_insts fn)` >>
      `~MEM ao inst.inst_outputs` by
        (strip_tac >> `ai = inst` by metis_tac[ssa_alloca_output_unique, MEM] >>
         gvs[]) >>
      `lookup_var ao t = lookup_var ao s` by
        metis_tac[step_inst_preserves_non_output] >>
      metis_tac[alloca_bridge_entry, alloca_bridge_entry_sz]) >>
  metis_tac[alloca_bridge_step]
QED

val m2v_src_ok_back = ``!u v:venom_state.
  LENGTH v.vs_gas_readings <= LENGTH u.vs_gas_readings /\ src_ok v ==> src_ok u``;

Theorem m2v_raw_alloca_bridge_where:
  !vs C fn inst s.
    raw_reachable vs C fn inst s ==>
    o1_initial_state_ok vs /\ ^m2v_src_ok_back /\ src_ok s /\
    mem_inv (\ctx fn i s. src_ok s ==> raw_mem_ok ctx fn i s) C vs /\
    (!f. MEM f C.ctx_functions ==> wf_function f /\ ssa_form f) ==>
    alloca_bridge fn s
Proof
  ho_match_mp_tac raw_reachable_strongind >> rpt conj_tac
  >- (rpt strip_tac >> irule m2v_scratch_enters_block_bridge >>
      conj_tac >- metis_tac[lookup_function_MEM] >>
      qexists_tac `vs with <|vs_prev_bb := NONE; vs_current_bb := lbl;
                            vs_inst_idx := 0|>` >> simp[] >>
      irule alloca_bridge_undef >> fs[o1_initial_state_ok_def, lookup_var_def])
  >- (rpt strip_tac >> simp[vs_inst_idx_update_transparent_export] >>
      `src_ok s` by (drule o2ConcretizeCutScratchTheory.raw_step_src_ok_back >> strip_tac >>
        qpat_x_assum `!fuel C i s t. _` irule >> qexistsl_tac [`C`,`fuel`,`inst`, `s'`] >> simp[] >>
        qpat_x_assum `!u v. LENGTH _ <= _ /\ _ ==> _` irule >> goal_assum (drule_at Any) >> simp[]) >>
      drule_all raw_reachable_members >> strip_tac >>
      irule m2v_scratch_step_bridge >>
      rpt conj_tac >- metis_tac[] >- metis_tac[] >>
      qexistsl_tac [`C`, `fuel`, `inst`, `s`] >> simp[] >>
      gvs[mem_inv_raw_reachable, o1_initial_state_ok_def] >>
      metis_tac[raw_mem_ok_def, ld_raw_reachable_alloca_inv, alloca_inv_empty])
  >- (rpt strip_tac >> `src_ok s` by (drule o2ConcretizeCutScratchTheory.raw_step_src_ok_back >> strip_tac >> metis_tac[]) >>
      drule_all raw_reachable_members >> strip_tac >>
      irule m2v_scratch_enters_block_bridge >>
      conj_tac >- metis_tac[] >>
      qexists_tac `s'` >> simp[] >>
      irule m2v_scratch_step_bridge >>
      rpt conj_tac >- metis_tac[] >- metis_tac[] >>
      qexistsl_tac [`C`, `fuel`, `inst`, `s`] >> simp[] >>
      gvs[mem_inv_raw_reachable, o1_initial_state_ok_def] >>
      metis_tac[raw_mem_ok_def, ld_raw_reachable_alloca_inv, alloca_inv_empty]) >>
  rpt strip_tac >> irule m2v_scratch_enters_block_bridge >>
  conj_tac >- metis_tac[lookup_function_MEM] >>
  qexists_tac `cs` >> simp[] >>
  irule alloca_bridge_undef >> gvs[setup_callee_def, lookup_var_def, AllCaseEqs()]
QED

Theorem m2v_raw_alloca_bridge:
  !vs C fn inst s.
    raw_reachable vs C fn inst s ==>
    o1_initial_state_ok vs /\ mem_inv raw_mem_ok C vs /\
    (!f. MEM f C.ctx_functions ==> wf_function f /\ ssa_form f) ==>
    alloca_bridge fn s
Proof
  rpt gen_tac >> disch_tac >> drule (Q.INST [`src_ok` |-> `K T:venom_state -> bool`] m2v_raw_alloca_bridge_where) >>
  simp[mem_inv_raw_reachable]
QED

Triviality m2v_alloca_taint_fields:
  i.inst_opcode = ALLOCA ==>
  (step_taint i s se tn).t_mem = tn.t_mem UNION new_site_bytes s se /\
  (step_taint i s se tn).t_var = set_var_taint tn.t_var i.inst_outputs {} /\
  (step_taint i s se tn).t_stor = tn.t_stor /\
  (step_taint i s se tn).t_trans = tn.t_trans /\
  (step_taint i s se tn).t_imm = tn.t_imm
Proof
  simp[step_taint_def, mem_taint_def, step_writes_def, source_memory_write_ranges_def,
       range_bytes_def, adopt_reset_def, store_taint_def, imm_taint_def] >>
  Cases_on `i.inst_operands` >> simp[written_taint_def, out_taint_def] >>
  Cases_on `t` >> simp[written_taint_def, out_taint_def]
  >- (Cases_on `eval_operand h s` >> simp[]) >>
  Cases_on `t'` >> simp[written_taint_def, out_taint_def]
  >- (Cases_on `eval_operand h s` >> simp[]) >>
  Cases_on `t` >> simp[]
QED

val m2v_alloca_frame = kernel_input input_m2v_alloca_frame
val m2v_alloca_promoted_values = kernel_input input_m2v_alloca_promoted_values

Triviality m2v_forward_kept_nonterminator:
  ^(from_facts kept_facts
      (forward_case (bnorm ``^m2v_Ti fn inst = inst /\ ~is_terminator inst.inst_opcode``)))
Proof
  rpt strip_tac >>
  `~decode_stop G tn fn s /\ ~in_revert_forward fn s` by fs[] >>
  drule frame_reachable_while_unrestricted >> strip_tac >>
  drule frame_reachable_functions_member >> strip_tac >>
  `wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\ m2v_fresh_names_disjoint fn` by
    (drule_all m2v_row8_source_facts >> simp[]) >>
  `EVERY wf_function C.ctx_functions` by fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  `raw_reachable vs C fn inst s` by (irule frameRawProjectionTheory.frame_reachable_raw >> simp[] >>
    qexistsl_tac [`G`, `PG`, `stk`, `tn`] >> simp[]) >>
  drule contextRawReachableTheory.raw_reachable_active >> strip_tac >>
  `MEM inst (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `(!v. MEM (Var v) inst.inst_operands ==> v NOTIN m2v_fresh_vars fn) /\
   (!v. MEM v inst.inst_outputs ==> v NOTIN m2v_fresh_vars fn)` by
    (fs[m2v_fresh_names_disjoint_def] >> metis_tac[MEM]) >>
  qabbrev_tac `X = ^(bnorm ``^m2v_promoted_bytes fn s stk``)` >>
  qabbrev_tac `tr = t with vs_vars := DRESTRICT t.vs_vars (COMPL (m2v_fresh_vars fn))` >>
  `state_equiv (m2v_fresh_vars fn) t tr` by
    simp[Abbr `tr`, state_equiv_frame, lookup_var_def, FLOOKUP_DRESTRICT] >>
  `result_equiv (m2v_fresh_vars fn) (step_inst_base inst t) (step_inst_base inst tr)` by
    (irule step_inst_result_equiv >> simp[]) >>
  `FST (m2v_rewrite_inst_supply (m2v_promo_list fn) (isup fn inst) inst) = [inst]` by
    (`?j. m2v_rewrite_inst fn inst = [j]` by
      (drule m2v_rewrite_inst_len1_nonterm >>
       disch_then (qspec_then `fn` mp_tac) >> simp[LENGTH_EQ_1]) >>
     pop_assum strip_assume_tac >>
     `FST (m2v_rewrite_inst_supply (m2v_promo_list fn) (isup fn inst) inst) = [j]` by
       (qpat_x_assum `m2v_rewrite_inst fn inst = [j]` mp_tac >>
        Cases_on `FIND (\(ao,_,_). MEM (Var ao) inst.inst_operands) (m2v_promo_list fn)` >>
        simp[m2v_rewrite_inst_supply_def, m2v_rewrite_inst_def] >>
        PairCases_on `x` >> simp[m2v_promote_inst_supply_def]) >>
     fs[]) >>
  `!off len b.
    MEM (off,len) (source_memory_read_ranges inst s ++ source_memory_write_ranges inst s) /\
    off <= b /\ b < off + len ==> b NOTIN X` by
    (simp[Abbr `X`] >>
     mp_tac (Q.SPECL [`vs`, `C`, `D`, `stk`, `PG`, `G`, `tn`, `fn`, `inst`, `s`,
                      `(isup:ir_function -> instruction -> ir_supply) fn inst`]
       m2v_kept_access_disjoint) >>
     impl_tac >- fs[] >> simp[]) >>
  `dse_reads_none X inst s` by (rpt strip_tac >> metis_tac[MEM_APPEND]) >>
  `terminates r` by
    (Cases_on `r` >> simp[passSimulationDefsTheory.terminates_def] >>
     rename1 `step_inst_base inst s = Error er` >>
     qpat_x_assum `!e. Error _ <> Error e` (qspec_then `er` mp_tac) >> simp[]) >>
  `vs.vs_allocas = FEMPTY` by fs[o1_initial_state_ok_def] >>
  drule_all dse_pair_kept_base_empty_allocas >> strip_tac >>
  Cases_on `r` >> simp[]
  >- (rename1 `step_inst_base inst s = OK se` >>
      qpat_x_assum `!u. OK se = OK u ==> _` (qspec_then `se` mp_tac) >>
      simp[] >> strip_tac >>
      Cases_on `step_inst_base inst t` >>
      qpat_x_assum `result_equiv _ _ _` mp_tac >> simp[result_equiv_def] >> strip_tac >>
      rename1 `step_inst_base inst t = OK te` >>
      `step_inst_base inst tr = OK
        (te with vs_vars := DRESTRICT te.vs_vars (COMPL (m2v_fresh_vars fn)))` by
        (simp[Abbr `tr`] >> irule m2v_kept_restrict_step >> simp[]) >>
      `t' = te with vs_vars := DRESTRICT te.vs_vars (COMPL (m2v_fresh_vars fn))` by
        (qpat_x_assum `step_inst_base inst tr = OK t'` mp_tac >> simp[]) >>
      pop_assum SUBST_ALL_TAC >>
      simp[] >> rpt strip_tac >>
      `frame_reachable_while F ^m2v_Q vs C stk PG
            (step_prov PG G inst se) (step_taint inst s se tn) fn inst1
            (se with vs_inst_idx := SUC s.vs_inst_idx)` by
            (irule (SRULE [mode_step_taint_false] (Q.SPEC `F` frame_reachable_while_next)) >>
             qpat_assum `frame_reachable_while F _ _ _ _ _ _ _ _ _ _` (irule_at Any) >>
             qexists_tac `0` >> simp[step_inst_non_invoke]) >>
      Cases_on `inst.inst_opcode <> ALLOCA`
      >- (qexistsl_tac [`step_prov PG G inst se`, `step_taint inst s se tn`, `step_taint inst t te tg`] >>
          mp_tac (Q.SPECL [`vs`, `C`, `D`, `C'`, `fsup`, `isup`, `stk`, `stk'`,
            `PG`, `G`, `tn`, `tg`, `fn`, `inst`, `s`, `t`, `se`, `te`]
            m2v_kept_pair_carry) >>
          impl_tac >- (qunabbrev_tac `X` >> qunabbrev_tac `tr` >> asm_simp_tac bool_ss [] >>
            rpt conj_tac >> first_assum ACCEPT_TAC) >>
          qpat_assum `frame_reachable_while F _ _ _ _ _ _ _ _ inst1 _` (fn reachable =>
            disch_then (mp_tac o C MATCH_MP reachable o
              Q.SPECL [`inst1`, `step_prov PG G inst se`])) >>
          simp_tac (srw_ss()) [arithmeticTheory.ADD_COMM] >> strip_tac >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
      `inst.inst_opcode = ALLOCA` by metis_tac[] >>
      `o1_initial_state_ok vs /\ mem_inv raw_mem_ok C vs` by
        fs[src_inv_of_def] >>
      `alloca_inv s` by
        (drule ld_raw_reachable_alloca_inv >> fs[o1_initial_state_ok_def, alloca_inv_empty]) >>
      `s.vs_alloca_next < dimword (:256)` by
        (qpat_assum `mem_inv raw_mem_ok C vs` mp_tac >>
         PURE_REWRITE_TAC [mem_inv_raw_reachable] >>
         disch_then (mp_tac o Q.SPECL [`fn`, `inst`, `s`] o CONJUNCT2) >> simp[raw_mem_ok_def]) >>
      `alloca_bridge fn s` by
        (drule m2v_raw_alloca_bridge >> simp[] >> metis_tac[m2v_row8_source_facts]) >>
      `alloca_bridge fn se` by
        (mp_tac (Q.SPECL [`fn`, `0`, `C`, `inst`, `s`, `se`] alloca_bridge_step_alloca) >>
         simp[step_inst_non_invoke]) >>
      drule_all_then strip_assume_tac alloca_success_literal >>
      `?out. inst.inst_outputs = [out]` by
        (qpat_x_assum `step_inst_base inst s = OK se` mp_tac >>
         Cases_on `inst.inst_outputs` >> simp[step_inst_base_opcode_eqs, exec_alloca_def] >>
         Cases_on `t'` >> simp[exec_alloca_def]) >>
      pop_assum strip_assume_tac >>
      `step_inst 0 C inst s = OK se /\ step_inst 0 C inst t = OK te` by
        simp[step_inst_non_invoke] >>
      `!pvar. pvar IN m2v_fresh_vars fn ==> lookup_var pvar te = lookup_var pvar t` by
        (rpt strip_tac >>
         mp_tac (Q.SPECL [`0`, `C`, `inst`, `t`, `te`, `pvar`] step_inst_preserves_non_output) >>
         simp[] >>
         qpat_assum `!v. MEM v inst.inst_outputs ==> _` (qspec_then `pvar` mp_tac) >> simp[]) >>
      `se.vs_current_bb = s.vs_current_bb` by
        (mp_tac (Q.SPECL [`0`, `C`, `inst`, `s`, `se`] venomInstPropsTheory.step_alloca_preserves) >>
         simp[is_alloca_op_def]) >>
      mp_tac (Q.INST [`i` |-> `inst:instruction`, `sz` |-> `size_word:bytes32`] m2v_alloca_frame) >> simp[] >> strip_tac >>
      mp_tac (Q.INST [`i` |-> `inst:instruction`, `tg` |-> `entry_taint`]
        m2v_alloca_promoted_values) >>
      impl_tac
      >- (qpat_assum `!ao pvar addr. _ /\ _ /\ IS_SOME (lookup_var pvar t) ==> _` mp_tac >>
          simp[m2v_alloca_taint_fields, entry_taint_def, op_taint_def, set_var_taint_def,
               FLOOKUP_UPDATE, arithmeticTheory.ADD_COMM] >> rpt strip_tac
          >- (qpat_assum `!ao pvar addr. _ /\ _ /\ IS_SOME (lookup_var pvar t) ==> _`
                (qspecl_then [`ao`, `pvar`, `addr`] mp_tac) >> simp[])
          >> COND_CASES_TAC >> simp[]) >>
      strip_tac >>
      qabbrev_tac `X1 = ^(bnorm ``^m2v_promoted_bytes fn se stk``)` >>
      `X SUBSET X1` by
        (simp[Abbr `X`, Abbr `X1`, SUBSET_DEF, in_promoted_region_def] >> metis_tac[]) >>
      `^(bnorm ``^m2v_promoted_bytes fn (se with vs_inst_idx := SUC s.vs_inst_idx) stk``) = X1` by
        simp[Abbr `X1`, EXTENSION, in_promoted_region_def] >>
      `!addr. mem_word_taint tn.t_mem addr SUBSET
              mem_word_taint (step_taint inst s se tn).t_mem addr` by
        simp[mem_word_taint_def, m2v_alloca_taint_fields, SUBSET_DEF] >>
      `s.vs_inst_idx = t.vs_inst_idx` by
        (qpat_assum `taint_agree _ _ _ tn s _` (mp_tac o MATCH_MP taint_agree_frame) >>
         simp[Abbr `tr`, venom_state_component_equality]) >>
      qexistsl_tac [`step_prov PG G inst se`, `step_taint inst s se tn`, `entry_taint`] >>
      rpt conj_tac
      >- first_assum ACCEPT_TAC
      >- (qpat_assum `LIST_REL _ stk stk'` (mp_tac o REWRITE_RULE [LIST_REL_EL_EQN]) >>
          REWRITE_TAC [LIST_REL_EL_EQN] >> strip_tac >> conj_tac >- simp[] >>
          rpt strip_tac >> rename1 `n < LENGTH stk` >>
          qpat_assum `!n. n < LENGTH stk ==> _` (qspec_then `n` mp_tac) >>
          impl_tac >- first_assum ACCEPT_TAC >>
          BETA_TAC >> DISCH_THEN STRIP_ASSUME_TAC >> simp[] >> conj_tac
          >- (qexistsl_tac [`saved`, `saved_tg`] >> simp[] >>
              conj_tac >- (irule taint_agree_hidden_mono >> qexists_tac `X` >> fs[Abbr `X`]) >>
              rpt strip_tac >> irule SUBSET_TRANS >>
              qexists_tac `mem_word_taint tn.t_mem (w2n addr)` >> simp[] >>
              qpat_assum `!ao pvar addr. _ ==> op_taint saved_tg _ SUBSET _`
                (qspecl_then [`ao`, `pvar`, `addr`] mp_tac) >> simp[]) >>
          rpt strip_tac >>
          qpat_assum `!ao pvar addr. _ ==> ?w. _` (qspecl_then [`ao`, `pvar`, `addr`] mp_tac) >>
          simp[] >> strip_tac >> qexists_tac `w` >>
          fs[mload_def, word_agree_except_def, m2v_alloca_taint_fields, arithmeticTheory.ADD_COMM] >>
          metis_tac[])
      >- (qpat_assum `taint_agree _ _ _ (step_taint inst s se tn) se _`
            (mp_tac o Q.INST [`n` |-> `SUC s.vs_inst_idx`] o MATCH_MP taint_agree_inst_idx) >>
          simp[] >> strip_tac >> irule taint_agree_hidden_mono >> qexists_tac `X` >> fs[Abbr `X`])
      >- (rpt strip_tac >> irule m2v_pvars_set_update_idx >>
          irule m2v_pvars_set_step >> conj_tac
          >- (rpt strip_tac >>
              mp_tac lowerDloadPtrRawReachableTheory.active_inst_block_lookup >>
              simp[get_instruction_def] >> fs[wf_function_def] >> strip_tac >>
              qpat_x_assum `(EL _ bb.bb_instructions).inst_opcode = MSTORE` mp_tac >> simp[]) >>
          qexists_tac `t` >> simp[] >> metis_tac[m2v_promo_list_in_fresh_vars])
      >- (mp_tac (Q.SPECL [`0`, `C`, `inst`, `s`, `se`] allocas_non_overlapping_step_inst) >>
          simp[allocas_non_overlapping_def])
      >- (simp[lookup_var_def] >> rpt strip_tac >>
          mp_tac (Q.SPECL [`fn`, `ai`, `ao`, `pvar`, `sz`, `se`, `addr`] alloca_bridge_entry) >>
          simp[lookup_var_def])
      >- (qpat_assum `!ao pvar addr. _ /\ _ /\ IS_SOME (lookup_var pvar te) ==> _` mp_tac >>
          simp[mload_def, lookup_var_def, arithmeticTheory.ADD_COMM])
      >> simp[entry_taint_def, op_taint_def])
  >- metis_tac[opcodeClassTheory.step_inst_base_no_halt]
  >- (rename1 `step_inst_base inst s = Abort a se` >>
      qpat_x_assum `!a' u. Abort a se = Abort a' u ==> _`
        (qspecl_then [`a`, `se`] mp_tac) >> simp[] >> strip_tac >>
      Cases_on `step_inst_base inst t` >>
      qpat_x_assum `result_equiv _ _ _` mp_tac >>
      simp[result_equiv_def, dead_result_rel_def] >>
      metis_tac[passSharedFrameTheory.step_inst_base_abort_returndata])
  >> metis_tac[opcodeClassTheory.step_inst_base_no_intret]
QED

Triviality m2v_kept_return_excludes_promo:
  ssa_form fn /\ MEM i (fn_insts fn) /\ i.inst_opcode = RETURN /\
  MEM (v,p,32) (m2v_promo_list fn) /\ MEM (Var v) i.inst_operands /\
  FST (m2v_rewrite_inst_supply (m2v_promo_list fn) su i) = [i] ==> F
Proof
  strip_tac >>
  Cases_on `FIND (\(ao,p,sz). MEM (Var ao) i.inst_operands) (m2v_promo_list fn)`
  >- (gvs[FIND_NONE_EVERY, EVERY_MEM] >> first_x_assum drule >> simp[]) >>
  PairCases_on `x` >> rename1 `_ = SOME (ao,pvar,sz)` >>
  `MEM (ao,pvar,sz) (m2v_promo_list fn) /\ MEM (Var ao) i.inst_operands` by
    (conj_tac >- metis_tac[FIND_MEM] >> drule FIND_P >> simp[]) >>
  `m2v_is_pointer_use v i /\ m2v_is_pointer_use ao i` by
    metis_tac[m2v_promo_list_can_promote, m2v_root_use] >>
  `?z. i.inst_operands = [Var v; z] /\ ao = v` by
    (Cases_on `i.inst_operands` >> gvs[m2v_is_pointer_use_def] >>
     rename1 `i.inst_operands = _::rest` >> Cases_on `rest` >> gvs[] >>
     rename1 `i.inst_operands = _::_::tail` >> Cases_on `tail` >> gvs[]) >>
  `sz = 32` by metis_tac[m2v_promo_list_ao_unique] >>
  gvs[m2v_rewrite_inst_supply_def, m2v_promote_inst_supply_def,
      m2v_promote_inst_def, fresh_inst_id_def]
QED

Theorem m2v_kept_access_excludes_promoted_where:
  ^(bnorm ``
    !vs C stk PG G tn fn i s.
      o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_djmp_inv 8) C.ctx_functions /\
      o1_initial_state_ok vs /\ ^m2v_src_ok_back /\ src_ok s /\
      ptr_run_where src_ok F lo C vs /\
      mem_inv (\ctx fn i s. src_ok s ==> raw_mem_ok ctx fn i s) C vs /\
      EVERY m2v_promotable_wf C.ctx_functions /\
      EVERY m2v_return_size_bounded C.ctx_functions /\
      EVERY m2v_promo_sizes_bounded C.ctx_functions /\
      frame_reachable_while F ^m2v_Q vs C stk PG G tn fn i s /\
      active_inst fn i s /\ ~decode_stop G tn fn s /\
      ~in_revert_forward fn s /\
      (!v p. MEM (v,p,32) (m2v_promo_list fn) ==> ~MEM (Var v) i.inst_operands) ==>
      !off len b.
        MEM (off,len) (source_memory_read_ranges i s ++ source_memory_write_ranges i s) /\
        off <= b /\ b < off + len ==> b NOTIN ^m2v_promoted_bytes fn s stk``)
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `vs.vs_allocas = FEMPTY` by fs[o1_initial_state_ok_def] >>
  drule_then assume_tac frame_reachable_while_unrestricted >>
  `lo <= vs.vs_alloca_next /\ access_ok lo G fn i s` by
    (fs[o2ConcretizeCutScratchTheory.ptr_run_where_def, ptr_state_ok_def] >> metis_tac[]) >>
  `allocas_from lo s /\ EVERY (\f. allocas_from lo f.cf_state) stk` by
    (drule ld_frame_reachable_allocas_floor >> disch_then (qspec_then `lo` mp_tac) >>
     simp[allocas_from_def] >> metis_tac[]) >>
  Cases_on `off + len <= lo`
  >- (simp[GSPECIFICATION, EXISTS_MEM, in_promoted_region_def] >>
      strip_tac >> fs[EVERY_MEM, allocas_from_def] >>
      metis_tac[arithmeticTheory.LESS_LESS_EQ_TRANS, arithmeticTheory.NOT_LESS]) >>
  `len <> 0` by decide_tac >>
  `?v a n. FLOOKUP G v = SOME (a,n) /\ MEM (Var v) i.inst_operands /\ a <= b /\ b < a+n` by
    (`?ops v a n. (mem_read_ops i = SOME ops \/ mem_write_ops i = SOME ops) /\
       ops.iao_ofst = Var v /\ FLOOKUP G v = SOME (a,n) /\ a <= off /\ off+len <= a+n` by
       (`lo < off + len` by decide_tac >> fs[access_ok_def, MEM_APPEND] >>
        qpat_x_assum `~in_revert_forward _ _ ==> _` mp_tac >> simp[] >> strip_tac >> metis_tac[]) >>
     qexistsl_tac [`v`, `a`, `n`] >> simp[] >>
     `MEM (Var v) i.inst_operands` by metis_tac[ld_descriptor_offset_operand] >> simp[] >> decide_tac) >>
  CCONTR_TAC >> reverse (pop_assum (strip_assume_tac o SIMP_RULE (srw_ss())
    [GSPECIFICATION, EXISTS_MEM, in_promoted_region_def]))
  >- (rename1 `FLOOKUP f.cf_state.vs_allocas aid = SOME (pb,32)` >>
      drule_all m2v_saved_promoted_no_escape_where >> strip_tac >>
      `pb + 32 <= a \/ a+n <= pb` by metis_tac[] >> decide_tac) >>
  rename1 `FLOOKUP s.vs_allocas aid = SOME (pb,32)` >>
  `frame_sites (dyn_site C vs) stk PG G s` by
    (drule ld_guarded_frame_sites_where >> simp[] >>
     disch_then (qspecl_then [`src_ok`,`lo`] mp_tac) >> simp[] >> metis_tac[]) >>
  `frame_cache_separated stk s` by metis_tac[m2v_ne_cache_separated] >>
  `cache_has_site s (a,n) \/ saved_has_site stk (a,n) \/ dyn_site C vs (a,n)` by
    (fs[frame_sites_def, prov_sites_def] >> metis_tac[]) >>
  pop_assum strip_assume_tac
  >- (fs[cache_has_site_def] >>
      `a = pb /\ n = 32` by metis_tac[frame_cache_separated_local, alloca_inv_byte_unique] >> gvs[] >>
      `?root. MEM root (fn_insts fn) /\ root.inst_id = aid /\
         root.inst_opcode = ALLOCA /\ root.inst_outputs = [v]` by
        (drule_all m2v_ne_own_promoted_root_where >> metis_tac[]) >>
      `MEM fn C.ctx_functions` by metis_tac[frame_reachable_functions_member] >>
      `wf_function fn /\ fn_inst_wf fn /\ ssa_form fn` by metis_tac[m2v_row8_source_facts] >>
      `?p. MEM (v,p,32) (m2v_promo_list fn)` by
        (fs[m2v_promoted_ids_def] >> `root = inst` by metis_tac[wf_fn_inst_id_inj] >>
         gvs[] >> drule_all m2v_root_in_promo_list >> strip_tac >>
         `EVERY wf_function C.ctx_functions` by fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
         `raw_reachable vs C fn i s` by
           (irule frameRawProjectionTheory.frame_reachable_raw >> simp[] >>
            qexistsl_tac [`G`, `PG`, `stk`, `tn`] >> simp[]) >>
         `alloca_bridge fn s` by
           (drule m2v_raw_alloca_bridge_where >> disch_then (qspec_then `src_ok` mp_tac) >>
            simp[] >> metis_tac[m2v_row8_source_facts]) >>
         metis_tac[alloca_bridge_entry_sz]) >>
      metis_tac[]) >>
  drule m2v_ne_caches_below_where >> disch_then (qspecl_then [`src_ok`,`lo`] strip_assume_tac) >>
  fs[saved_has_site_def, dyn_site_def] >>
  `a+n <= pb \/ pb+32 <= a` by
    metis_tac[frame_cache_current_saved_disjoint, arithmeticTheory.LESS_EQ_TRANS] >>
  decide_tac
QED

Theorem m2v_kept_access_excludes_promoted:
  ^(bnorm ``
    !vs C D stk PG G tn fn i s.
      o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_djmp_inv 8) C.ctx_functions /\
      o1_initial_state_ok vs /\ src_inv_of F o2_ptr_ok D C vs /\
      EVERY m2v_promotable_wf C.ctx_functions /\
      EVERY m2v_return_size_bounded C.ctx_functions /\
      EVERY m2v_promo_sizes_bounded C.ctx_functions /\
      frame_reachable_while F ^m2v_Q vs C stk PG G tn fn i s /\
      active_inst fn i s /\ ~decode_stop G tn fn s /\
      ~in_revert_forward fn s /\
      (!v p. MEM (v,p,32) (m2v_promo_list fn) ==> ~MEM (Var v) i.inst_operands) ==>
      !off len b.
        MEM (off,len) (source_memory_read_ranges i s ++ source_memory_write_ranges i s) /\
        off <= b /\ b < off + len ==> b NOTIN ^m2v_promoted_bytes fn s stk``)
Proof
  rpt gen_tac >> strip_tac >> fs[src_inv_of_def] >>
  mp_tac (Q.SPECL [`vs`,`C`,`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`]
    (Q.INST [`src_ok` |-> `K T:venom_state -> bool`, `lo` |-> `lo`] m2v_kept_access_excludes_promoted_where)) >>
  impl_tac >- (fs[mem_inv_raw_reachable, ptr_discipline_of_def, o2ConcretizeCutScratchTheory.ptr_run_where_def] >> metis_tac[]) >> simp[]
QED

Theorem m2v_kept_return_access:
  ^m2v_kept_return_access_statement
Proof
  rpt gen_tac >> strip_tac >>
  mp_tac (Q.SPECL [`vs`, `C`, `D`, `stk`, `PG`, `G`, `tn`, `fn`, `i`, `s`]
    m2v_kept_access_excludes_promoted) >>
  impl_tac
  >- (simp[] >>
      `MEM fn C.ctx_functions` by
        metis_tac[frame_reachable_while_unrestricted, frame_reachable_functions_member] >>
      `ssa_form fn` by metis_tac[m2v_row8_source_facts] >>
      metis_tac[m2v_kept_return_excludes_promo, active_inst_mem_fn_insts]) >>
  simp[]
QED

Theorem m2v_forward_kept_revert_returndata:
  ^m2v_forward_kept_revert_returndata_statement
Proof
  rpt strip_tac >>
  `~decode_stop G tn fn s /\ ~in_revert_forward fn s` by fs[] >>
  drule_then assume_tac frame_reachable_while_unrestricted >>
  drule frame_reachable_functions_member >> strip_tac >>
  drule_all m2v_row8_source_facts >> strip_tac >>
  `EVERY wf_function C.ctx_functions` by fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  `raw_reachable vs C fn inst s` by
    (irule frameRawProjectionTheory.frame_reachable_raw >> simp[] >>
     qexistsl_tac [`G`, `PG`, `stk`, `tn`] >> simp[]) >>
  drule contextRawReachableTheory.raw_reachable_active >> strip_tac >>
  `MEM inst (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `!v p. MEM (v,p,32) (m2v_promo_list fn) ==> ~MEM (Var v) inst.inst_operands` by
    (rpt strip_tac >>
     `m2v_is_pointer_use v inst` by metis_tac[m2v_promo_list_can_promote, m2v_root_use] >>
     qpat_x_assum `m2v_is_pointer_use v inst` mp_tac >> simp[m2v_is_pointer_use_def]) >>
  `o1_initial_state_ok vs` by fs[] >>
  qabbrev_tac `X = ^(bnorm ``^m2v_promoted_bytes fn s stk``)` >>
  qabbrev_tac `tr = t with vs_vars := DRESTRICT t.vs_vars (COMPL (m2v_fresh_vars fn))` >>
  `dse_reads_none X inst s` by
    (mp_tac (Q.SPECL [`vs`, `C`, `D`, `stk`, `PG`, `G`, `tn`, `fn`, `inst`, `s`]
       m2v_kept_access_excludes_promoted) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     simp[Abbr `X`, MEM_APPEND] >> metis_tac[]) >>
  qpat_assum `src_inv_of F _ _ C vs` (strip_assume_tac o REWRITE_RULE [src_inv_of_def]) >>
  mp_tac (Q.INST [`Fr` |-> `X`, `t` |-> `tr`, `se` |-> `u`] dse_ordinary_revert_payload) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  `state_equiv (m2v_fresh_vars fn) t tr` by
    simp[Abbr `tr`, state_equiv_frame, lookup_var_def, FLOOKUP_DRESTRICT] >>
  `result_equiv (m2v_fresh_vars fn) (step_inst_base inst t) (step_inst_base inst tr)` by
    (irule step_inst_result_equiv >> simp[] >>
     fs[m2v_fresh_names_disjoint_def] >> metis_tac[]) >>
  Cases_on `step_inst_base inst t` >> gvs[result_equiv_def] >>
  gvs[execution_equiv_def, execution_frame_def, venom_state_component_equality]
QED

Triviality m2v_lookup_supply_block:
  !bbs fn su lbl bb.
    lookup_block lbl bbs = SOME bb ==>
    ?sb. lookup_block lbl
           (FST (m2v_rewrite_blocks_supply (m2v_promo_list fn) su bbs)) =
         SOME (bb with bb_instructions :=
           FST (m2v_rewrite_insts_supply (m2v_promo_list fn) sb bb.bb_instructions))
Proof
  Induct >> simp[lookup_block_def] >> rpt gen_tac >>
  Cases_on `m2v_rewrite_insts_supply (m2v_promo_list fn) su h.bb_instructions` >>
  rename1 `_ = (out,su1)` >>
  Cases_on `m2v_rewrite_blocks_supply (m2v_promo_list fn) su1 bbs` >>
  Cases_on `h.bb_label = lbl` >>
  gvs[m2v_rewrite_blocks_supply_def, FIND_thm]
  >- (strip_tac >> gvs[] >> qexists_tac `su` >> simp[]) >>
  first_x_assum (qspecl_then [`fn`, `su1`, `lbl`, `bb`] mp_tac) >> simp[lookup_block_def]
QED

Triviality m2v_supply_keeps_other_opcodes:
  i.inst_opcode <> MLOAD /\ i.inst_opcode <> MSTORE /\ i.inst_opcode <> RETURN ==>
  FST (m2v_rewrite_inst_supply promos su i) = [i]
Proof
  simp[m2v_rewrite_inst_supply_def] >> CASE_TAC >> simp[] >>
  PairCases_on `x` >> simp[m2v_promote_inst_supply_def, m2v_promote_inst_def]
QED

Triviality m2v_supply_nonphi_head:
  i.inst_opcode <> PHI ==>
  ?j js. FST (m2v_rewrite_inst_supply promos su i) = j::js /\ j.inst_opcode <> PHI
Proof
  simp[m2v_rewrite_inst_supply_def] >> CASE_TAC >> simp[] >>
  PairCases_on `x` >>
  simp[m2v_promote_inst_supply_def, m2v_promote_inst_def] >>
  rpt (CASE_TAC >> gvs[fresh_inst_id_def])
QED

Triviality m2v_supply_phi_prefix:
  !xs promos su.
    phi_prefix_length (FST (m2v_rewrite_insts_supply promos su xs)) =
      phi_prefix_length xs /\
    TAKE (phi_prefix_length xs) (FST (m2v_rewrite_insts_supply promos su xs)) =
      TAKE (phi_prefix_length xs) xs
Proof
  Induct >> simp[m2v_rewrite_insts_supply_def] >> rpt gen_tac >>
  Cases_on `m2v_rewrite_inst_supply promos su h` >>
  rename1 `_ = (out,su1)` >>
  Cases_on `m2v_rewrite_insts_supply promos su1 xs` >>
  rename1 `_ = (tail,su2)` >> simp[] >>
  Cases_on `h.inst_opcode = PHI`
  >- (`out = [h]` by
        (mp_tac (Q.INST [`i` |-> `h:instruction`, `promos` |-> `promos`, `su` |-> `su`]
           m2v_supply_keeps_other_opcodes) >> simp[]) >>
      first_x_assum (qspecl_then [`promos`, `su1`] mp_tac) >>
      simp[phi_prefix_length_def]) >>
  drule m2v_supply_nonphi_head >>
  disch_then (qspecl_then [`su`, `promos`] strip_assume_tac) >>
  gvs[phi_prefix_length_def]
QED

Triviality m2v_pvars_set_edge:
  ^m2v_pvars_set_edge_statement
Proof
  rpt gen_tac >> strip_tac >>
  `bb_well_formed bb` by metis_tac[wf_function_def] >>
  `k = LENGTH bb.bb_instructions - 1` by fs[bb_well_formed_def, get_instruction_def] >>
  simp[m2v_pvars_set_def] >> rpt gen_tac >> strip_tac >>
  qpat_assum `!ao pvar sz. _ ==> lookup_var pvar t1 = _`
    (qspecl_then [`ao`, `pvar`, `32`] mp_tac) >> simp[] >> strip_tac >> gvs[] >>
  conj_tac
  >- (disch_tac >>
      qpat_x_assum `m2v_pvars_set fn bb _ t`
        (mp_tac o Q.SPECL [`ao`, `pvar`, `32`] o REWRITE_RULE [m2v_pvars_set_def]) >>
      simp[] >> strip_tac >>
      Cases_on `?q. q < LENGTH bb.bb_instructions - 1 /\
         (EL q bb.bb_instructions).inst_opcode = MSTORE /\
         MEM (Var ao) (EL q bb.bb_instructions).inst_operands`
      >- (qpat_x_assum `?q:num. _ /\ _ /\ _` strip_assume_tac >>
          qpat_assum `!j:num. _ ==> IS_SOME (lookup_var pvar t)`
            (qspec_then `q` mp_tac) >> simp[] >> decide_tac) >>
      qpat_x_assum `(!path. is_fn_path fn path /\ _ ==> _) ==> IS_SOME (lookup_var pvar t)` mp_tac >>
      impl_tac >- (rpt strip_tac >>
      `is_fn_path fn (path ++ [succ.bb_label])` by metis_tac[is_fn_path_snoc] >>
      qpat_x_assum `!path. is_fn_path fn path /\ path <> [] /\ _ /\ LAST path = succ.bb_label ==> _`
        (qspec_then `path ++ [succ.bb_label]` mp_tac) >>
      simp[LAST_APPEND, HD_APPEND_NOT_NIL] >> strip_tac >>
      rename1 `w_bb.bb_label = EL k' (path ++ [succ.bb_label])` >>
      fs[EL_APPEND_EQN] >>
      Cases_on `k' < LENGTH path - 1`
      >- (qexistsl_tac [`k'`, `w_bb`, `w_inst`] >> simp[]) >>
      `k' = LENGTH path - 1` by decide_tac >>
      `EL k' path = LAST path` by metis_tac[LAST_EL, arithmeticTheory.PRE_SUB1] >>
      `w_bb = bb` by metis_tac[same_label_same_block] >>
      `?q. q < LENGTH bb.bb_instructions /\ EL q bb.bb_instructions = w_inst` by
        metis_tac[MEM_EL] >>
      `q < LENGTH bb.bb_instructions - 1` by
        (Cases_on `q < LENGTH bb.bb_instructions - 1` >> simp[] >>
         `q = LENGTH bb.bb_instructions - 1` by decide_tac >>
         gvs[get_instruction_def, is_terminator_def]) >>
      metis_tac[]) >> simp[]) >>
  rpt strip_tac >>
  `MEM (EL j succ.bb_instructions)
      (TAKE (phi_prefix_length succ.bb_instructions) succ.bb_instructions)` by
    (simp[MEM_EL] >> qexists_tac `j` >>
     simp[EL_TAKE, LENGTH_TAKE_EQ, arithmeticTheory.MIN_DEF]) >>
  drule_then strip_assume_tac lowerDloadPtrPhiTheory.phi_prefix_member >> gvs[]
QED

Theorem m2v_jump_entry:
  ^m2v_jump_entry_statement
Proof
  rpt strip_tac >>
  drule_then assume_tac frame_reachable_while_unrestricted >>
  drule_then strip_assume_tac frame_reachable_functions_member >>
  `wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\ m2v_fresh_names_disjoint fn` by
    (drule_all m2v_row8_source_facts >> simp[]) >>
  `EVERY wf_function C.ctx_functions` by fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  `raw_reachable vs C fn inst s` by (irule frameRawProjectionTheory.frame_reachable_raw >> simp[] >>
    qexistsl_tac [`G`, `PG`, `stk`, `tn`] >> simp[]) >>
  drule_then assume_tac contextRawReachableTheory.raw_reachable_active >>
  `is_terminator inst.inst_opcode /\ inst.inst_opcode <> INVOKE` by fs[is_terminator_def] >>
  qpat_assum `enters_block fn (jump_to lbl s) s1`
    (strip_assume_tac o REWRITE_RULE [enters_block_def]) >>
  qpat_x_assum `lookup_block (jump_to lbl s).vs_current_bb _ = SOME _`
    (assume_tac o SIMP_RULE (srw_ss()) [jump_to_def]) >>
  rename1 `lookup_block lbl fn.fn_blocks = SOME bb` >>
  rename1 `eval_phis (jump_to lbl s) bb.bb_instructions = OK sp` >>
  `MEM bb fn.fn_blocks` by (drule lookup_block_MEM >> simp[]) >>
  `bb.bb_label = lbl` by (drule lookup_block_label >> simp[]) >>
  qpat_assum `lookup_block lbl fn.fn_blocks = SOME bb` (mp_tac o MATCH_MP
    (Q.SPECL [`fn.fn_blocks`, `fn`, `fsup (fn:ir_function)`, `lbl`, `bb`] m2v_lookup_supply_block)) >>
  rpt strip_tac >>
  qabbrev_tac `ys = FST (m2v_rewrite_insts_supply (m2v_promo_list fn) sb bb.bb_instructions)` >>
  `lookup_block lbl (^(bnorm ``^m2v_Tf fn``)).fn_blocks = SOME (bb with bb_instructions := ys)` by
    (Cases_on `m2v_rewrite_blocks_supply (m2v_promo_list fn) (fsup fn) fn.fn_blocks` >>
     gvs[Abbr `ys`, m2v_transform_function_supply_raw_def]) >>
  `phi_prefix_length ys = phi_prefix_length bb.bb_instructions /\
    TAKE (phi_prefix_length ys) ys = TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions` by
    simp[Abbr `ys`, m2v_supply_phi_prefix] >>
  qabbrev_tac `xs = TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions` >>
  `!i. MEM i xs ==> MEM i (fn_insts fn) /\ i.inst_opcode = PHI` by
    (rpt strip_tac >> qunabbrev_tac `xs` >>
     drule_then strip_assume_tac lowerDloadPtrPhiTheory.phi_prefix_member >> simp[] >>
     metis_tac[MEM_fn_insts]) >>
  `!i v. MEM i xs ==> (MEM (Var v) i.inst_operands \/ MEM v i.inst_outputs) ==>
      v NOTIN m2v_fresh_vars fn` by (fs[m2v_fresh_names_disjoint_def] >> metis_tac[]) >>
  `eval_phis (jump_to lbl s) xs = OK sp` by
    simp[Abbr `xs`, lowerDloadPtrPhiTheory.phi_prefix_computations] >>
  qabbrev_tac `X = ^(bnorm ``^m2v_promoted_bytes fn s stk``)` >>
  qabbrev_tac `tr = jump_to lbl t with vs_vars := DRESTRICT t.vs_vars (COMPL (m2v_fresh_vars fn))` >>
  `taint_agree (ctx_has_dalloca C) D X tn (jump_to lbl s) tr` by
    (simp[Abbr `tr`, jump_to_def] >>
     qpat_assum `taint_agree _ _ X tn s _`
       (mp_tac o Q.INST [`lbl` |-> `lbl:string`] o MATCH_MP taint_agree_jump_to) >>
     simp[jump_to_def]) >>
  drule_all_then strip_assume_tac taint_agree_eval_phis >>
  rename1 `eval_phis tr xs = OK rp` >>
  `state_equiv (m2v_fresh_vars fn) tr (jump_to lbl t)` by
    simp[state_equiv_frame, Abbr `tr`, jump_to_def, lookup_var_def, FLOOKUP_DRESTRICT] >>
  mp_tac (Q.SPECL [`tr`, `jump_to lbl t`, `m2v_fresh_vars fn`, `xs`, `rp`] eval_phis_state_equiv) >>
  impl_tac >- (simp[EVERY_MEM] >> metis_tac[]) >> strip_tac >>
  rename1 `eval_phis (jump_to lbl t) xs = OK tp` >>
  `eval_phis (jump_to lbl t) ys = OK tp` by
    (mp_tac (Q.SPECL [`ys`, `jump_to lbl t`]
       (cj 1 lowerDloadPtrPhiTheory.phi_prefix_computations)) >> simp[Abbr `xs`]) >>
  qabbrev_tac `ts = tp with vs_inst_idx := phi_prefix_length bb.bb_instructions` >>
  qexistsl_tac [`ts`, `entry_prov fn (jump_to lbl s) G`,
    `entry_taint_vars fn (jump_to lbl s) tn`, `entry_taint`] >>
  conj_tac
  >- (simp[enters_block_def, jump_to_def, Abbr `ts`] >>
      qexists_tac `tp` >> gvs[jump_to_def]) >>
  conj_tac
  >- (mp_tac (Q.SPECL [`F`, `\G tn fn inst s. ~decode_stop G tn fn s`,
        `vs`, `C`, `stk`, `PG`, `G`, `tn`, `fn`, `inst`, `inst'`, `s`,
        `jump_to lbl s`, `s1`, `0`] frame_reachable_while_block) >>
      simp[step_inst_non_invoke, jump_to_def]) >>
  `s1.vs_allocas = s.vs_allocas /\ s1.vs_memory = s.vs_memory /\ s1.vs_current_bb = lbl` by
    (qpat_assum `eval_phis (jump_to lbl s) xs = OK sp`
      (mp_tac o MATCH_MP eval_phis_only_updates_vs_vars) >>
     simp[jump_to_def, venom_state_component_equality]) >>
  `{i | in_promoted_region fn s1 i \/ EXISTS (\f. in_promoted_region f.cf_fn f.cf_state i) stk} = X` by
    simp[Abbr `X`, in_promoted_region_def] >>
  `(entry_taint_vars fn (jump_to lbl s) tn).t_mem = tn.t_mem` by
    simp[entry_taint_vars_def, jump_to_def] >>
  `!ao pvar sz. MEM (ao,pvar,sz) (m2v_promo_list fn) ==> lookup_var ao s1 = lookup_var ao s` by
    (rpt strip_tac >> drule m2v_promo_list_is_alloca >> strip_tac >>
     rename1 `a.inst_outputs = [ao]` >>
     mp_tac (Q.SPECL [`jump_to lbl s`, `xs`, `ao`, `sp`] eval_phis_flookup_not_phi_output) >> simp[] >>
     impl_tac >- (rpt strip_tac >> rename1 `MEM phi xs` >>
       `MEM phi (fn_insts fn) /\ phi.inst_opcode = PHI` by metis_tac[] >>
       `phi = a` by (mp_tac (Q.SPECL [`fn`, `phi`, `a`, `ao`] ssa_alloca_output_unique) >> simp[]) >>
       gvs[]) >>
     simp[jump_to_def, lookup_var_def]) >>
  `!pvar. pvar IN m2v_fresh_vars fn ==> lookup_var pvar ts = lookup_var pvar t` by
    (rpt strip_tac >>
     mp_tac (Q.SPECL [`jump_to lbl t`, `xs`, `pvar`, `tp`] eval_phis_flookup_not_phi_output) >> simp[] >>
     impl_tac >- metis_tac[] >> simp[Abbr `ts`, jump_to_def, lookup_var_def]) >>
  `rp = tp with vs_vars := DRESTRICT tp.vs_vars (COMPL (m2v_fresh_vars fn))` by
    (qpat_assum `state_equiv _ rp tp` (strip_assume_tac o REWRITE_RULE [state_equiv_frame]) >>
     PURE_ONCE_REWRITE_TAC [GSYM state_frame_eq] >> conj_tac
     >- (PURE_REWRITE_TAC [state_frame_vars] >> first_assum ACCEPT_TAC) >>
     PURE_ONCE_REWRITE_TAC [fmap_eq_flookup] >> simp[FLOOKUP_DRESTRICT] >>
     gen_tac >> rename1 `FLOOKUP rp.vs_vars x = _` >>
     Cases_on `x IN m2v_fresh_vars fn` >> simp[]
     >- (mp_tac (Q.SPECL [`tr`, `xs`, `x`, `rp`] eval_phis_flookup_not_phi_output) >>
         impl_tac >- metis_tac[] >> simp[Abbr `tr`, FLOOKUP_DRESTRICT, jump_to_def]) >>
     fs[lookup_var_def]) >>
  conj_tac >- fs[entry_taint_vars_def, jump_to_def, mload_def] >>
  conj_tac
  >- (qpat_assum `taint_agree _ D X _ sp rp`
        (mp_tac o Q.INST [`n` |-> `phi_prefix_length bb.bb_instructions`] o MATCH_MP taint_agree_inst_idx) >>
      simp[Abbr `xs`, Abbr `ts`, entry_taint_vars_def, jump_to_def,
           lowerDloadPtrPhiTheory.phi_prefix_computations]) >>
  gvs[entry_taint_def, op_taint_def, allocas_non_overlapping_def, mload_def] >>
  (reverse conj_tac
   >- (conj_tac >- fs[allocas_non_overlapping_def] >> rpt strip_tac >>
       fs[lookup_var_def, mload_def, arithmeticTheory.ADD_COMM] >>
       metis_tac[m2v_promo_list_in_fresh_vars])) >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  drule_all_then strip_assume_tac lowerDloadPtrRawReachableTheory.active_inst_block_lookup >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME pred` >>
  `fn_cfg_edge fn pred.bb_label bb.bb_label` by
    (mp_tac (Q.INST [`i` |-> `inst:instruction`, `bb` |-> `pred:basic_block`,
                     `fuel` |-> `0`, `t` |-> `jump_to bb.bb_label s`]
       loadElimOccurrenceCoverageTheory.le_active_terminator_edge) >>
     simp[step_inst_non_invoke, jump_to_def]) >>
  (mp_tac (Q.INST [`bb` |-> `pred:basic_block`, `succ` |-> `bb:basic_block`,
                  `i` |-> `inst:instruction`, `k` |-> `s.vs_inst_idx`, `t1` |-> `ts:venom_state`]
      (SPEC_ALL m2v_pvars_set_edge)) >>
   simp[] >>
   impl_tac
   >- (conj_tac >- metis_tac[lookup_block_MEM] >>
       rpt strip_tac >> drule m2v_promo_list_in_fresh_vars >> simp[]) >>
   simp[])
QED

Triviality m2v_forward_kept_terminator:
  ^(close (forward_case (bnorm ``^m2v_Ti fn inst = inst /\ is_terminator inst.inst_opcode``)))
Proof
  rpt strip_tac >>
  `~decode_stop G tn fn s /\ ~in_revert_forward fn s` by fs[] >>
  drule frame_reachable_while_unrestricted >> strip_tac >>
  drule frame_reachable_functions_member >> strip_tac >>
  drule_all m2v_row8_source_facts >> strip_tac >>
  `EVERY wf_function C.ctx_functions` by fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  `raw_reachable vs C fn inst s` by (irule frameRawProjectionTheory.frame_reachable_raw >> simp[] >>
    qexistsl_tac [`G`, `PG`, `stk`, `tn`] >> simp[]) >>
  drule contextRawReachableTheory.raw_reachable_active >> strip_tac >>
  `MEM inst (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `(!v. MEM (Var v) inst.inst_operands ==> v NOTIN m2v_fresh_vars fn) /\
   (!v. MEM v inst.inst_outputs ==> v NOTIN m2v_fresh_vars fn)` by
    (fs[m2v_fresh_names_disjoint_def] >> metis_tac[MEM]) >>
  qabbrev_tac `X = ^(bnorm ``^m2v_promoted_bytes fn s stk``)` >>
  qabbrev_tac `tr = t with vs_vars := DRESTRICT t.vs_vars (COMPL (m2v_fresh_vars fn))` >>
  `state_equiv (m2v_fresh_vars fn) t tr` by
    simp[Abbr `tr`, state_equiv_frame, lookup_var_def, FLOOKUP_DRESTRICT] >>
  `result_equiv (m2v_fresh_vars fn) (step_inst_base inst t) (step_inst_base inst tr)` by
    (irule step_inst_result_equiv >> simp[]) >>
  qpat_assum `src_inv_of F _ _ C vs` (strip_assume_tac o REWRITE_RULE [src_inv_of_def]) >>
  `ptr_state_ok lo G tn fn inst s` by
    (qpat_assum `ptr_discipline_of F o2_ptr_ok lo C vs` (mp_tac o REWRITE_RULE [ptr_discipline_of_def]) >>
     strip_tac >> qpat_x_assum `!stk PG G tn fn inst s. _`
       (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`inst`,`s`] mp_tac) >> simp[]) >>
  `taint_ok fn tn inst s` by fs[ptr_state_ok_def] >>
  `vs.vs_allocas = FEMPTY` by fs[o1_initial_state_ok_def] >>
  `terminates r` by (Cases_on `r` >> fs[passSimulationDefsTheory.terminates_def]) >>
  Cases_on `r` >> simp[]
  >- (rename1 `step_inst_base inst s = OK se` >>
      `MEM inst.inst_opcode [JMP; JNZ; DJMP]` by
        (drule_all step_inst_base_ok_terminator_jump >> simp[]) >>
      `s.vs_labels = t.vs_labels` by (drule taint_agree_labels >> simp[Abbr `tr`]) >>
      `!op x. MEM op inst.inst_operands /\ eval_operand op s = SOME x ==>
               eval_operand op t = SOME x` by
        (rpt strip_tac >>
         `op_taint tn op = {}` by
           (qpat_assum `MEM inst.inst_opcode [JMP; JNZ; DJMP]` (strip_assume_tac o REWRITE_RULE [MEM]) >>
            qpat_assum `taint_ok fn tn inst s`
              (mp_tac o Q.SPEC `op` o CONJUNCT1 o REWRITE_RULE [taint_ok_def]) >> simp[]) >>
         `eval_operand op tr = eval_operand op t` by
           (simp[Abbr `tr`] >> irule m2v_eval_restricted >> rpt strip_tac >>
            qpat_assum `!v. MEM (Var v) _ ==> _` (qspec_then `v` mp_tac) >> fs[]) >>
         drule_all taint_agree_operand_clean >> simp[]) >>
      drule_all_then strip_assume_tac passSharedTransferTheory.step_inst_base_jump_ok_transfer >>
      `~vs.vs_halted` by fs[o1_initial_state_ok_def] >>
      `~s.vs_halted` by metis_tac[reachableNonhaltedTheory.frame_reachable_not_halted] >>
      `~t.vs_halted` by
        (drule taint_agree_frame >> disch_then (mp_tac o Q.AP_TERM `\u. u.vs_halted`) >>
         simp[Abbr `tr`]) >>
      simp[venomStepPropsTheory.jump_to_halted] >>
      mp_tac (SPEC_ALL m2v_jump_entry) >>
      impl_tac >- simp[] >>
      disch_then (qspecl_then [`stk`,`stk'`,`PG`,`G`,`tn`,`tg`,`fn`,`inst`,`s`,`t`,`lbl`] mp_tac) >>
      qunabbrev_tac `X` >> qunabbrev_tac `tr` >>
      impl_tac >- (asm_rewrite_tac[] >> simp[]) >> simp[])
  >- (rename1 `step_inst_base inst s = Halt se` >>
      `dse_reads_none X inst s` by
        (drule opcodeClassTheory.step_inst_base_halt_opcodes >> strip_tac >>
         gvs[source_memory_read_ranges_def] >>
         `FST (m2v_rewrite_inst_supply (m2v_promo_list fn) (isup fn inst) inst) = [inst]` by
           (Cases_on `FIND (\(ao,_,_). MEM (Var ao) inst.inst_operands) (m2v_promo_list fn)`
            >- simp[m2v_rewrite_inst_supply_def] >>
            PairCases_on `x` >>
            fs[m2v_rewrite_inst_supply_def, m2v_promote_inst_supply_def, m2v_promote_inst_def] >>
            namedCases_on `inst.inst_operands` ["", "u us"] >>
            simp[m2v_rewrite_inst_supply_def, m2v_promote_inst_supply_def, m2v_promote_inst_def] >>
            namedCases_on `us` ["", "v vs0"] >> simp[] >>
            namedCases_on `vs0` ["", "w ws"] >> simp[] >>
            Cases_on `x2 <= 32` >> Cases_on `u = Var x0` >>
            gvs[m2v_rewrite_inst_supply_def, m2v_promote_inst_supply_def,
                m2v_promote_inst_def, fresh_inst_id_def, instruction_component_equality]) >>
         mp_tac (Q.SPECL [`vs`, `C`, `D`, `stk`, `PG`, `G`, `tn`, `fn`, `inst`,
                          `s`, `(isup:ir_function -> instruction -> ir_supply) fn inst`]
           m2v_kept_return_access) >>
         impl_tac >- fs[] >>
         simp[Abbr `X`, MEM_APPEND, source_memory_read_ranges_def] >>
         disch_then (fn th => rpt gen_tac >> mp_tac (Q.SPECL [`off`, `len`, `i`] th)) >> simp[]) >>
      drule_all dse_pair_kept_base_empty_allocas >> simp[passSimulationDefsTheory.terminates_def] >>
      strip_tac >> Cases_on `step_inst_base inst t` >>
      gvs[result_equiv_def, dead_result_rel_def, execution_equiv_def, execution_frame_def,
          venom_state_component_equality])
  >- (rename1 `step_inst_base inst s = Abort a se` >>
      `MEM inst.inst_opcode [REVERT; INVALID; SELFDESTRUCT]` by
        (drule opcodeClassTheory.step_inst_base_abort_opcodes >>
         disch_then strip_assume_tac >> gvs[is_terminator_def]) >>
      Cases_on `a = Revert_abort`
      >- (`inst.inst_opcode = REVERT` by
            (qpat_assum `MEM inst.inst_opcode [REVERT; INVALID; SELFDESTRUCT]`
               (strip_assume_tac o REWRITE_RULE [MEM]) >> simp[] >>
             gvs[step_inst_base_opcode_eqs, AllCaseEqs()]) >>
          mp_tac (SPEC_ALL m2v_forward_kept_revert_returndata) >>
          impl_tac >- simp[] >>
          disch_then (qspecl_then [`stk`, `stk'`, `PG`, `G`, `tn`, `tg`, `fn`, `inst`, `s`, `t`, `se`] mp_tac) >>
          qunabbrev_tac `X` >> qunabbrev_tac `tr` >>
          impl_tac >- (asm_rewrite_tac[] >> simp[]) >>
          strip_tac >> fs[dead_result_rel_def]) >>
      `?te. step_inst_base inst tr = Abort a te` by
        (Cases_on `inst.inst_opcode = SELFDESTRUCT`
         >- (`dse_reads_none X inst s` by simp[source_memory_read_ranges_def] >>
             drule_all dse_pair_kept_base_empty_allocas >> simp[passSimulationDefsTheory.terminates_def]) >>
         `inst_wf inst` by metis_tac[fn_inst_wf_MEM] >>
         `MEM inst.inst_opcode [ASSERT; ASSERT_UNREACHABLE; INVALID; REVERT]` by fs[] >>
         drule_all taint_agree_assert_step >> simp[]) >>
      Cases_on `step_inst_base inst t` >> gvs[result_equiv_def, dead_result_rel_def])
  >- (rename1 `step_inst_base inst s = IntRet ret se` >>
      `inst.inst_opcode = RET` by
        (qpat_assum `ptr_discipline_of F o2_ptr_ok lo C vs`
           (strip_assume_tac o REWRITE_RULE [ptr_discipline_of_def]) >>
         qpat_x_assum `EVERY (\f. o2_ptr_ok _ f /\ _) _`
           (mp_tac o Q.SPEC `fn` o REWRITE_RULE [EVERY_MEM]) >> simp[] >>
         disch_then (strip_assume_tac o REWRITE_RULE [o2_ptr_ok_def]) >>
         qpat_x_assum `!i. MEM i (fn_insts fn) ==> i.inst_opcode <> BUMP /\ _`
           (qspec_then `inst` mp_tac) >> simp[] >> strip_tac >>
         drule opcodeClassTheory.step_inst_base_intret_opcodes >> strip_tac >> fs[]) >>
      drule_all_then strip_assume_tac taint_agree_ret >>
      Cases_on `step_inst_base inst t` >> gvs[result_equiv_def] >>
      qexistsl_tac [`G`, `tn`, `tg`, `inst`, `s`, `t`] >>
      qunabbrev_tac `X` >> fs[] >> rpt conj_tac >> first_assum ACCEPT_TAC)
  >> fs[passSimulationDefsTheory.terminates_def]
QED

Theorem m2v_forward_kept_kernel:
  ^kept_statement
Proof
  rpt strip_tac >> Cases_on `is_terminator inst.inst_opcode`
  >- (mp_tac (SPEC_ALL m2v_forward_kept_terminator) >> impl_tac >- simp[] >>
      disch_then (qspecl_then [`stk`,`stk'`,`PG`,`G`,`tn`,`tg`,`fn`,`inst`,`s`,`t`,`r`] mp_tac) >>
      impl_tac >- (asm_rewrite_tac[] >> simp[]) >> simp[])
  >> mp_tac (SPEC_ALL m2v_forward_kept_nonterminator) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> impl_tac >- simp[] >>
  disch_then (qspecl_then [`stk`,`stk'`,`PG`,`G`,`tn`,`tg`,`fn`,`inst`,`s`,`t`,`r`] mp_tac) >>
  impl_tac >- (asm_rewrite_tac[] >> simp[]) >> simp[]
QED
