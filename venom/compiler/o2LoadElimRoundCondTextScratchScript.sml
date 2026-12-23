Theory o2LoadElimRoundCondTextScratch
Ancestors
  loadElimRoundHistory loadElimRoundComposition loadElimProofs
  loadElimCorrectness o1PassLift
  loadElimOccurrence venomExecSemantics passSimulationDefs stateEquiv
  list

(* Parse and close HOL terms for review. This theory installs no theorems. *)
fun variables tm = map (fst o dest_var) (free_vars tm);

fun closed_bool expected tm =
  let val actual = variables tm in
    if type_of tm <> bool then raise Fail "expected a proposition"
    else if List.all (fn name => List.exists (fn v => v = name) expected) actual
    then list_mk_forall (free_vars tm, tm)
    else raise Fail ("unexpected free variable: " ^ String.concatWith ", " actual)
  end;

fun old_vars th = variables (concl th);

(* Local overloads from the round sources, used to display the proposed
   interfaces with the same vocabulary. *)

Overload "le_round_history_pair"[local] = “
  \fn out G e d. le_frozen_occ_coordinates fn out e d /\
    le_padded_control G ((le_occ_pre e) with vs_inst_idx := 0)
      ((le_occ_pre d) with vs_inst_idx := 0) /\
    padded_exec_equiv G (le_occ_post e) (le_occ_post d)”

Overload "le_round_position"[local] = “
  \fn out G s t. le_padded_control G (s with vs_inst_idx := 0) (t with vs_inst_idx := 0) /\
    ?bb tb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      lookup_block t.vs_current_bb out.fn_blocks = SOME tb /\
      t.vs_inst_idx + LENGTH bb.bb_instructions = s.vs_inst_idx + LENGTH tb.bb_instructions”

Overload "le_round_result"[local] = “\C fuel original fn s H.
  lift_result (le_padded_control H) (padded_exec_equiv H) (padded_exec_equiv UNIV)
    (run_blocks fuel C original s) (run_blocks fuel C fn s)”

Overload "le_snapshot_context"[local] = “\original ctx.
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  ctx.lctx_bp = bp_analyze (cfg_analyze original) original /\ wf_alias_sets ctx.lctx_aliases”

(* Proposed all-fuel form of the local overload. *)
Overload "le_round_stage"[local] = “\C original fn su s.
  le_round_closure original fn su /\
  ?H. DISJOINT H (set (fn_all_vars original)) /\
    H SUBSET set (fn_all_assignments fn) /\
    le_round_alignment C original fn s H /\
    (!fuel. le_round_result C fuel original fn s H)”

val le_round_stage_text = closed_bool ["C", "original", "fn", "su", "s"] “
  le_round_stage C original fn su s
”;

val le_frozen_round_active_step_at_cond_text = closed_bool (old_vars le_frozen_round_active_step_at) “
  wf_function original /\ fn_inst_wf original /\ wf_ssa original /\ first_block_no_phi original /\
  le_reachable_ssa original /\ fn_entry_state original s0 /\ le_sites_ok C original s0 /\
  FINITE R /\ affine_pointer_ops original R /\
  (!inst out rest.
    MEM inst (fn_insts original) /\
    (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/ inst.inst_opcode = BUMP) /\
    inst.inst_outputs = out::rest ==> out IN R) /\
  non_mem_addr_ok original R /\ non_ptr_store_ok original R /\
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\ wf_function out /\
  fn_cfg_edge fn = fn_cfg_edge original /\ fn_labels fn = fn_labels original /\
  cfg_analyze fn = cfg_analyze original /\ fn_entry_label fn = fn_entry_label original /\
  fn_entry_state fn s0 /\
  le_round_body_rewrites original fn /\ le_round_preserves_allocations original fn /\
  le_round_alignment C original fn s0 H /\
  (!ob bb. MEM ob original.fn_blocks /\ MEM bb fn.fn_blocks /\ ob.bb_label = bb.bb_label ==>
    LENGTH ob.bb_instructions <= LENGTH bb.bb_instructions /\
    !k. k < LENGTH ob.bb_instructions ==>
      (EL (LENGTH bb.bb_instructions - LENGTH ob.bb_instructions + k)
        bb.bb_instructions).inst_outputs = (EL k ob.bb_instructions).inst_outputs /\
      !u. def_available_at original ob (SOME (EL k ob.bb_instructions)) u ==>
          def_available_at fn bb
            (SOME (EL (LENGTH bb.bb_instructions - LENGTH ob.bb_instructions + k)
              bb.bb_instructions)) u) /\
  le_occ_prefix C original s0 oes oi os /\ le_occ_prefix C fn s0 es i s /\
  EVERY (le_occ_nonexempt original) oes /\ ~mem_check_exempt original oi os /\
  LIST_REL (le_round_history_pair original fn H) oes es /\
  le_round_position original fn H os s /\ DISJOINT H (set (fn_all_vars original)) /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block s.vs_current_bb original.fn_blocks = SOME orig /\
  lookup_block s.vs_current_bb out.fn_blocks = SOME tb /\
  s.vs_inst_idx = LENGTH bb.bb_instructions - LENGTH orig.bb_instructions + os.vs_inst_idx /\
  t.vs_inst_idx + LENGTH bb.bb_instructions = s.vs_inst_idx + LENGTH tb.bb_instructions /\
  active_inst out j t /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  ctx.lctx_bp = bp_analyze (cfg_analyze original) original /\ wf_alias_sets ctx.lctx_aliases /\
  (ctx.lctx_addr_space = AddrSp_Memory ==> fn = original) /\
  result = load_analyze ctx original /\
  visit = (ctx with lctx_dfg := dfg_build_function fn) /\
  m = MAX (fn_max_inst_id fn) (PRE su.irs_next_inst) /\
  collect_phi_actions su m visit (cfg_analyze original) result original fn = (actions,su',blocks) /\
  out = FST (load_elim_one su visit (cfg_analyze original) result original fn) /\
  le_frozen_lattice_sound C original fn (le_occ_site ctx.lctx_dfg fn)
    (\h _. le_trace_key_demand C original s0 ctx (LENGTH (le_occ_visits h)))
    ctx.lctx_addr_space result s0 /\
  le_latest_captures m ctx (cfg_analyze original) result actions
    (le_occ_site ctx.lctx_dfg fn)
    (\h _. le_trace_key_demand C original s0 ctx (LENGTH (le_occ_visits h))) es t /\
  le_round_name_bound original fn su /\
  DISJOINT G (set (fn_all_vars original) UNION set (fn_all_vars fn)) /\
  le_padded_control G (s with vs_inst_idx := 0) (t with vs_inst_idx := 0) /\
  (s0.vs_call_ctx.cc_static ==>
    !k u. run_blocks k C fn s0 <> Abort ExHalt_abort u) /\
  (!inst. MEM inst (fn_insts fn) ==> inst.inst_opcode <> MEMTOP) /\
  EVERY (\f. EVERY (\j. j.inst_opcode <> MEMTOP) (fn_insts f)) C.ctx_functions ==>
  (is_terminator j.inst_opcode <=> is_terminator i.inst_opcode) /\
  (j = i \/ ?visit_ctx selected ll. j = load_elim_inst visit_ctx selected ll i) /\
  lift_result
    (\u v. le_padded_control G (u with vs_inst_idx := 0) (v with vs_inst_idx := 0))
    (padded_exec_equiv G) (padded_exec_equiv G)
    (step_inst fuel C i s) (step_inst fuel C j t)
”;

val le_frozen_round_position_step_cond_text = closed_bool (old_vars le_frozen_round_position_step) “
  wf_function original /\ fn_inst_wf original /\ wf_ssa original /\ first_block_no_phi original /\
  le_reachable_ssa original /\ fn_entry_state original s0 /\ le_sites_ok C original s0 /\
  FINITE R /\ affine_pointer_ops original R /\
  (!inst out rest.
    MEM inst (fn_insts original) /\
    (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/ inst.inst_opcode = BUMP) /\
    inst.inst_outputs = out::rest ==> out IN R) /\
  non_mem_addr_ok original R /\ non_ptr_store_ok original R /\
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\ wf_function out /\
  fn_cfg_edge fn = fn_cfg_edge original /\ fn_labels fn = fn_labels original /\
  cfg_analyze fn = cfg_analyze original /\ fn_entry_label fn = fn_entry_label original /\
  fn_entry_state fn s0 /\
  le_round_body_rewrites original fn /\ le_round_preserves_allocations original fn /\
  le_round_alignment C original fn s0 H /\
  (!ob bb. MEM ob original.fn_blocks /\ MEM bb fn.fn_blocks /\ ob.bb_label = bb.bb_label ==>
    LENGTH ob.bb_instructions <= LENGTH bb.bb_instructions /\
    !k. k < LENGTH ob.bb_instructions ==>
      (EL (LENGTH bb.bb_instructions - LENGTH ob.bb_instructions + k)
        bb.bb_instructions).inst_outputs = (EL k ob.bb_instructions).inst_outputs /\
      !u. def_available_at original ob (SOME (EL k ob.bb_instructions)) u ==>
          def_available_at fn bb
            (SOME (EL (LENGTH bb.bb_instructions - LENGTH ob.bb_instructions + k)
              bb.bb_instructions)) u) /\
  le_occ_prefix C original s0 oes oi os /\ le_occ_prefix C fn s0 es i s /\
  EVERY (le_occ_nonexempt original) oes /\ ~mem_check_exempt original oi os /\
  LIST_REL (le_round_history_pair original fn H) oes es /\
  le_round_position original fn H os s /\ DISJOINT H (set (fn_all_vars original)) /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb out.fn_blocks = SOME tb /\
  le_round_position fn out G s t /\
  active_inst out j t /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  ctx.lctx_bp = bp_analyze (cfg_analyze original) original /\ wf_alias_sets ctx.lctx_aliases /\
  (ctx.lctx_addr_space = AddrSp_Memory ==> fn = original) /\
  result = load_analyze ctx original /\
  visit = (ctx with lctx_dfg := dfg_build_function fn) /\
  m = MAX (fn_max_inst_id fn) (PRE su.irs_next_inst) /\
  collect_phi_actions su m visit (cfg_analyze original) result original fn = (actions,su',blocks) /\
  out = FST (load_elim_one su visit (cfg_analyze original) result original fn) /\
  le_frozen_lattice_sound C original fn (le_occ_site ctx.lctx_dfg fn)
    (\h _. le_trace_key_demand C original s0 ctx (LENGTH (le_occ_visits h)))
    ctx.lctx_addr_space result s0 /\
  le_latest_captures m ctx (cfg_analyze original) result actions
    (le_occ_site ctx.lctx_dfg fn)
    (\h _. le_trace_key_demand C original s0 ctx (LENGTH (le_occ_visits h))) es t /\
  le_round_name_bound original fn su /\
  DISJOINT G (set (fn_all_vars original) UNION set (fn_all_vars fn)) /\
  (s0.vs_call_ctx.cc_static ==>
    !k u. run_blocks k C fn s0 <> Abort ExHalt_abort u) /\
  (!inst. MEM inst (fn_insts fn) ==> inst.inst_opcode <> MEMTOP) /\
  EVERY (\f. EVERY (\j. j.inst_opcode <> MEMTOP) (fn_insts f)) C.ctx_functions ==>
  (is_terminator j.inst_opcode <=> is_terminator i.inst_opcode) /\
  (j = i \/ ?visit_ctx selected ll. j = load_elim_inst visit_ctx selected ll i) /\
  lift_result
    (\u v. le_padded_control G (u with vs_inst_idx := 0) (v with vs_inst_idx := 0))
    (padded_exec_equiv G) (padded_exec_equiv G)
    (step_inst fuel C i s) (step_inst fuel C j t)
”;

val le_frozen_rooted_round_cond_text = closed_bool (old_vars le_frozen_rooted_round) “
  wf_function original /\ fn_inst_wf original /\ wf_ssa original /\ first_block_no_phi original /\
  le_reachable_ssa original /\ fn_entry_state original s0 /\ le_sites_ok C original s0 /\
  FINITE R /\ affine_pointer_ops original R /\
  (!inst out rest.
    MEM inst (fn_insts original) /\
    (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/ inst.inst_opcode = BUMP) /\
    inst.inst_outputs = out::rest ==> out IN R) /\
  non_mem_addr_ok original R /\ non_ptr_store_ok original R /\
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\ wf_function out /\
  fn_cfg_edge fn = fn_cfg_edge original /\ fn_labels fn = fn_labels original /\
  cfg_analyze fn = cfg_analyze original /\ fn_entry_label fn = fn_entry_label original /\
  fn_entry_state fn s0 /\
  le_round_body_rewrites original fn /\ le_round_preserves_allocations original fn /\
  le_round_alignment C original fn s0 H /\
  (!ob bb. MEM ob original.fn_blocks /\ MEM bb fn.fn_blocks /\ ob.bb_label = bb.bb_label ==>
    LENGTH ob.bb_instructions <= LENGTH bb.bb_instructions /\
    !k. k < LENGTH ob.bb_instructions ==>
      (EL (LENGTH bb.bb_instructions - LENGTH ob.bb_instructions + k)
        bb.bb_instructions).inst_outputs = (EL k ob.bb_instructions).inst_outputs /\
      !u. def_available_at original ob (SOME (EL k ob.bb_instructions)) u ==>
          def_available_at fn bb
            (SOME (EL (LENGTH bb.bb_instructions - LENGTH ob.bb_instructions + k)
              bb.bb_instructions)) u) /\
  DISJOINT H (set (fn_all_vars original)) /\
  le_round_body_rewrites original out /\
  (!pb v. MEM pb original.fn_blocks /\ def_available_at original pb NONE v ==>
    ?pb'. MEM pb' fn.fn_blocks /\ pb'.bb_label = pb.bb_label /\
      def_available_at fn pb' NONE v) /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  ctx.lctx_bp = bp_analyze (cfg_analyze original) original /\ wf_alias_sets ctx.lctx_aliases /\
  (ctx.lctx_addr_space = AddrSp_Memory ==> fn = original) /\
  result = load_analyze ctx original /\
  visit = (ctx with lctx_dfg := dfg_build_function fn) /\
  m = MAX (fn_max_inst_id fn) (PRE su.irs_next_inst) /\
  collect_phi_actions su m visit (cfg_analyze original) result original fn = (actions,su',blocks) /\
  out = FST (load_elim_one su visit (cfg_analyze original) result original fn) /\
  le_frozen_lattice_sound C original fn (le_occ_site ctx.lctx_dfg fn)
    (\h _. le_trace_key_demand C original s0 ctx (LENGTH (le_occ_visits h)))
    ctx.lctx_addr_space result s0 /\
  le_round_name_bound original fn su /\
  DISJOINT G (set (fn_all_vars original) UNION set (fn_all_vars fn)) /\
  (!pa. MEM pa actions ==> pa.pa_phi_out IN G) /\
  (s0.vs_call_ctx.cc_static ==>
    !k u. run_blocks k C fn s0 <> Abort ExHalt_abort u) /\
  (!inst. MEM inst (fn_insts fn) ==> inst.inst_opcode <> MEMTOP) /\
  EVERY (\f. EVERY (\j. j.inst_opcode <> MEMTOP) (fn_insts f)) C.ctx_functions ==>
  le_round_alignment C original out s0 (H UNION G) /\
  (!fuel. lift_result (le_padded_control G) (padded_exec_equiv G) (padded_exec_equiv UNIV)
      (run_blocks fuel C fn s0) (run_blocks fuel C out s0))
”;

val le_round_stage_initial_cond_text = closed_bool ["C", "fn", "su", "s"] “
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn) /\
  fn_entry_label fn = SOME s.vs_current_bb /\
  le_round_name_bound fn fn su ==>
  le_round_stage C fn fn su s
”;

val le_round_stage_step_cond_text = closed_bool ["C", "original", "fn", "su", "s", "R", "ctx", "visit", "out", "next"] “
  wf_function original /\ fn_inst_wf original /\ wf_ssa original /\ first_block_no_phi original /\
  le_reachable_ssa original /\ fn_entry_state original s /\ le_sites_ok C original s /\
  FINITE R /\ affine_pointer_ops original R /\
  (!inst out rest.
    MEM inst (fn_insts original) /\
    (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/ inst.inst_opcode = BUMP) /\
    inst.inst_outputs = out::rest ==> out IN R) /\
  non_mem_addr_ok original R /\ non_ptr_store_ok original R /\
  (s.vs_call_ctx.cc_static ==>
    !k u. run_blocks k C original s <> Abort ExHalt_abort u) /\
  EVERY (\f. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts f)) C.ctx_functions /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  ctx.lctx_bp = bp_analyze (cfg_analyze original) original /\ wf_alias_sets ctx.lctx_aliases /\
  (ctx.lctx_addr_space = AddrSp_Memory ==> fn = original) /\
  visit = (ctx with lctx_dfg := dfg_build_function fn) /\
  out = FST (load_elim_one su visit (cfg_analyze original) (load_analyze ctx original) original fn) /\
  next = SND (load_elim_one su visit (cfg_analyze original) (load_analyze ctx original) original fn) ==>
  le_round_stage C original fn su s ==>
  le_round_stage C original out next s
”;

val le_round_stage_fold_cond_text = closed_bool ["C", "original", "s", "R"] “
  wf_function original /\ fn_inst_wf original /\ wf_ssa original /\ first_block_no_phi original /\
  le_reachable_ssa original /\ fn_entry_state original s /\ le_sites_ok C original s /\
  FINITE R /\ affine_pointer_ops original R /\
  (!inst out rest.
    MEM inst (fn_insts original) /\
    (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/ inst.inst_opcode = BUMP) /\
    inst.inst_outputs = out::rest ==> out IN R) /\
  non_mem_addr_ok original R /\ non_ptr_store_ok original R /\
  (s.vs_call_ctx.cc_static ==>
    !k u. run_blocks k C original s <> Abort ExHalt_abort u) /\
  EVERY (\f. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts f)) C.ctx_functions ==>
  !contexts acc. EVERY (\ctx. le_snapshot_context original ctx /\
    ctx.lctx_addr_space <> AddrSp_Memory) contexts /\
    le_round_stage C original (FST acc) (SND acc) s ==>
    le_round_stage C original
      (FST (FOLDL (le_frozen_visit original) acc contexts))
      (SND (FOLDL (le_frozen_visit original) acc contexts)) s
”;

val le_round_stage_new_vars_cond_text = closed_bool ["C", "original", "out", "next", "s"] “
  le_round_stage C original out next s ==>
  !fuel. le_round_result C fuel original out s
    (set (fn_ir_vars out) DIFF set (fn_ir_vars original))
”;

val le_load_elim_supplied_run_cond_text = closed_bool (old_vars le_load_elim_supplied_run) “
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn) /\
  EVERY (\f. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts f)) C.ctx_functions /\
  le_round_name_bound fn fn su /\ FINITE R /\ affine_pointer_ops fn R /\
  (!inst out rest.
    MEM inst (fn_insts fn) /\
    (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/ inst.inst_opcode = BUMP) /\
    inst.inst_outputs = out::rest ==> out IN R) /\
  non_mem_addr_ok fn R /\ non_ptr_store_ok fn R /\
  fn_entry_state fn s /\ (s.vs_call_ctx.cc_static ==>
    !k u. run_blocks k C fn s <> Abort ExHalt_abort u) /\ le_sites_ok C fn s ==>
  !fuel. le_round_result C fuel fn (FST (load_elim_function_supplied su fn)) s
    (set (fn_ir_vars (FST (load_elim_function_supplied su fn))) DIFF set (fn_ir_vars fn))
”;

val load_elim_function_correct_proof_cond_text = closed_bool (old_vars load_elim_function_correct_proof) “
  !fuel X su fn s R.
    wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
    (!inst. MEM inst (fn_insts fn) ==> inst.inst_opcode <> MEMTOP) /\
    EVERY (\f. !inst. MEM inst (fn_insts f) ==> inst.inst_opcode <> MEMTOP)
      X.ctx_functions /\
    ir_supply_covers_fn su fn /\
    FINITE R /\ affine_pointer_ops fn R /\
    (!inst out rest.
       MEM inst (fn_insts fn) /\
       (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/
        inst.inst_opcode = BUMP) /\
       inst.inst_outputs = out::rest ==> out IN R) /\
    (* no tracked memory pointer is the address operand of a storage, transient,
       calldata or data-section load or store *)
    non_mem_addr_ok fn R /\
    (* No tracked memory pointer is stored as the value of an MSTORE. *)
    non_ptr_store_ok fn R /\
    fn_entry_state fn s /\ (s.vs_call_ctx.cc_static ==>
    !k u. run_blocks k X fn s <> Abort ExHalt_abort u) /\
    le_sites_ok X fn s ==>
    (?e. run_blocks fuel X fn s = Error e) \/
    lift_result (le_state_equiv (le_new_vars su fn)) (le_exec_equiv (le_new_vars su fn))
      (le_exec_equiv UNIV)
      (run_blocks fuel X fn s)
      (run_blocks fuel X (FST (load_elim_function_supplied su fn)) s)
”;

val load_elim_function_correct_cond_text = closed_bool (old_vars load_elim_function_correct) “
  !fuel X su fn s R.
    wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
    (!inst. MEM inst (fn_insts fn) ==> inst.inst_opcode <> MEMTOP) /\
    EVERY (\f. !inst. MEM inst (fn_insts f) ==> inst.inst_opcode <> MEMTOP)
      X.ctx_functions /\
    ir_supply_covers_fn su fn /\
    FINITE R /\ affine_pointer_ops fn R /\
    (!inst out rest.
       MEM inst (fn_insts fn) /\
       (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/
        inst.inst_opcode = BUMP) /\
       inst.inst_outputs = out::rest ==> out IN R) /\
    (* no tracked memory pointer is the address operand of a storage, transient,
       calldata or data-section load or store *)
    non_mem_addr_ok fn R /\
    (* No tracked memory pointer is stored as the value of an MSTORE. *)
    non_ptr_store_ok fn R /\
    fn_entry_state fn s /\ (s.vs_call_ctx.cc_static ==>
    !k u. run_blocks k X fn s <> Abort ExHalt_abort u) /\
    le_sites_ok X fn s ==>
    (?e. run_blocks fuel X fn s = Error e) \/
    lift_result (le_state_equiv (le_new_vars su fn)) (le_exec_equiv (le_new_vars su fn))
      (le_exec_equiv UNIV)
      (run_blocks fuel X fn s)
      (run_blocks fuel X (FST (load_elim_function_supplied su fn)) s)
”;

val load_elim_function_correct_census_cond_text = closed_bool (old_vars load_elim_function_correct_census) “
  !fuel X fn s R.
    wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
    (!inst. MEM inst (fn_insts fn) ==> inst.inst_opcode <> MEMTOP) /\
    EVERY (\f. !inst. MEM inst (fn_insts f) ==> inst.inst_opcode <> MEMTOP)
      X.ctx_functions /\
    FINITE R /\ affine_pointer_ops fn R /\
    (!inst out rest.
       MEM inst (fn_insts fn) /\
       (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/
        inst.inst_opcode = BUMP) /\
       inst.inst_outputs = out::rest ==> out IN R) /\
    (* no tracked memory pointer is the address operand of a storage, transient,
       calldata or data-section load or store *)
    non_mem_addr_ok fn R /\
    (* No tracked memory pointer is stored as the value of an MSTORE. *)
    non_ptr_store_ok fn R /\
    fn_entry_state fn s /\ (s.vs_call_ctx.cc_static ==>
    !k u. run_blocks k X fn s <> Abort ExHalt_abort u) /\
    le_sites_ok X fn s ==>
    (?e. run_blocks fuel X fn s = Error e) \/
    lift_result (le_state_equiv (le_new_vars (load_elim_census_supply fn) fn))
      (le_exec_equiv (le_new_vars (load_elim_census_supply fn) fn))
      (le_exec_equiv UNIV)
      (run_blocks fuel X fn s)
      (run_blocks fuel X (load_elim_function fn) s)
”;

(* Callee induction interface for the context lift. The local rounds
   above use one C and do not ask for an inter-context induction hypothesis.
   This interface states the result kinds needed by the condition; it does
   not replace the state relation used by the semantic simulation. *)

val le_callee_result_kinds_ih_text = closed_bool ["C", "C'", "n"] “
  !name f f' cs k.
    k < n /\
    lookup_function name C.ctx_functions = SOME f /\
    lookup_function name C'.ctx_functions = SOME f' /\
    fn_entry_state f cs /\ fn_entry_state f' cs ==>
    (terminates (run_blocks k C f cs) ==>
       terminates (run_blocks k C' f' cs) /\
       !a u. run_blocks k C f cs = Abort a u ==>
         ?u'. run_blocks k C' f' cs = Abort a u') /\
    (terminates (run_blocks k C' f' cs) ==>
       terminates (run_blocks k C f cs) /\
       !a u'. run_blocks k C' f' cs = Abort a u' ==>
         ?u. run_blocks k C f cs = Abort a u)
”;
