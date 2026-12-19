(* Quantitative lowering histories and unasserted correctness headers.
 * All thirteen accepted headers remain as closed ML quotations below.
 * Only the structural subset is proved at the end of this file.
 * No source/emitter correspondence follows from these definitions.
 *)
Theory loweringCallBudgetHistory
Ancestors
  createSizeExit ptrDiscipline decodeStopReach ptrSafeRun gasOutcomeFull gasEvents gasExplicitSites
  loweringStateRelDefs compileVyper vyperCompiler
  o1PassContract fragGasOriginPtr contextRawReachable sourceUnitExecution
  vyperLoweringCorrect e2eDefs exprSimHypsDefs lowerDloadDefs
  list rich_list arithmetic pred_set
  concretizePtrCoverageStaticMemReachability

Datatype:
  lower_budget_point = <|
    bp_stack : call_frame list;
    bp_params : (num # num) option list;
    bp_prov : (string, num # num) fmap;
    bp_taint : taint;
    bp_fn : ir_function;
    bp_state : venom_state
  |>
End

(* Ordinals are LENGTH of the preceding event list, never inst_id.
 * Step stores the actual pre/step-result/post-cursor and its actual fuel.
 * Call is setup, NOT an invented step_inst result for INVOKE.
 * Return stores the actual IntRet token/state and the bound caller state.
 *)
Datatype:
  lower_budget_event =
    BudgetStep num lower_budget_point instruction num exec_result
      lower_budget_point
  | BudgetCall num lower_budget_point instruction ir_function venom_state
      lower_budget_point
  | BudgetReturn num lower_budget_point instruction num internal_return
      venom_state venom_state lower_budget_point
End

Definition lower_event_obeys_def:
  lower_event_obeys Q ev <=>
    case ev of
      BudgetStep _ p i _ _ _ => Q p.bp_prov p.bp_taint p.bp_fn i p.bp_state
    | BudgetCall _ p i _ _ _ => Q p.bp_prov p.bp_taint p.bp_fn i p.bp_state
    | BudgetReturn _ p i _ _ _ _ _ => Q p.bp_prov p.bp_taint p.bp_fn i p.bp_state
End

Definition lower_event_ordinal_def:
  lower_event_ordinal (BudgetStep n p i f r q) = n /\
  lower_event_ordinal (BudgetCall n p i fn cs q) = n /\
  lower_event_ordinal (BudgetReturn n p i f ret se sb q) = n
End

(* All recorded base Step events in the five rules have an actual OK
 * result. Static/size aborts have no advancing Step event and no debit.
 * An empty-oracle CALL/CREATE aborts, so each debit takes one outcome.
 *)
Definition lower_event_consumes_def:
  (lower_event_consumes (BudgetStep n p i f r q) <=>
    (?s. r = OK s) /\
    MEM i.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2]) /\
  (lower_event_consumes (BudgetCall n p i fn cs q) <=> F) /\
  (lower_event_consumes (BudgetReturn n p i f ret se sb q) <=> F)
End

Definition lower_event_allocates_def:
  (lower_event_allocates (BudgetStep n p i f r q) <=>
    i.inst_opcode = DALLOCA /\ (?s. r = OK s)) /\
  (lower_event_allocates (BudgetCall n p i fn cs q) <=> F) /\
  (lower_event_allocates (BudgetReturn n p i f ret se sb q) <=> F)
End

Definition extend_window_targets_def:
  extend_window_targets i =
    case i.inst_opcode of
      JMP => get_successors i
    | JNZ => get_successors (i with inst_operands := DROP 1 i.inst_operands)
    | DJMP => get_successors (i with inst_operands := DROP 1 i.inst_operands)
    | _ => []
End

Definition extend_restore_ok_def:
  extend_restore_ok bbs b0 a mids bk r <=>
    MEM b0 bbs /\ MEM bk bbs /\ EVERY (\bb. MEM bb bbs) mids /\
    a < LENGTH b0.bb_instructions /\ r < LENGTH bk.bb_instructions /\
    let alloc = EL a b0.bb_instructions in
    let restore = EL r bk.bb_instructions in
    let targets = bk.bb_label INSERT set (MAP (\bb. bb.bb_label) mids) in
    let tail = DROP (SUC a) b0.bb_instructions in
    let prefix = TAKE r bk.bb_instructions in
    let between =
      if b0 = bk then TAKE (r - SUC a) tail
      else tail ++ FLAT (MAP (\bb. bb.bb_instructions) mids) ++ prefix
    in
      (?v. alloc.inst_opcode = DALLOCA /\ alloc.inst_outputs = [v] /\
        restore.inst_opcode = SETFMP /\ restore.inst_operands = [Var v] /\
        EVERY (\i. ~MEM v i.inst_outputs /\
          ~MEM i.inst_opcode
            [DALLOCA; CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2;
             INVOKE; RET; DRET; RETFMP; SETFMP; GETFMP; MEMTOP; PHI]) between) /\
      EVERY (\i. ~MEM i.inst_opcode [JMP; JNZ; DJMP])
        (if b0 = bk then between else prefix) /\
      (if b0 = bk then mids = [] /\ a < r
       else
         b0.bb_label NOTIN targets /\ ~MEM (HD bbs) (bk::mids) /\
         EVERY (\i. EVERY (\lbl. lbl IN targets) (extend_window_targets i)) tail /\
         EVERY (\bb. EVERY (\i. EVERY (\lbl. lbl IN targets)
           (extend_window_targets i)) bb.bb_instructions) mids /\
         EVERY (\i. EVERY (\lbl. lbl NOTIN targets) (extend_window_targets i))
           (TAKE a b0.bb_instructions) /\
         (!bb. MEM bb bbs /\ ~MEM bb (b0::mids) ==>
           EVERY (\i. EVERY (\lbl. lbl NOTIN targets) (extend_window_targets i))
             bb.bb_instructions))
End

Definition extend_dalloca_window_def:
  extend_dalloca_window fn i s <=>
    ?b0 mids bk r.
      lookup_block s.vs_current_bb fn.fn_blocks = SOME b0 /\
      get_instruction b0 s.vs_inst_idx = SOME i /\
      extend_restore_ok fn.fn_blocks b0 s.vs_inst_idx mids bk r
End

Definition lower_event_sets_fmp_def:
  (lower_event_sets_fmp (BudgetStep n p i f r q) <=>
    i.inst_opcode = SETFMP) /\
  (lower_event_sets_fmp (BudgetCall n p i fn cs q) <=> F) /\
  (lower_event_sets_fmp (BudgetReturn n p i f ret se sb q) <=> F)
End

Definition lower_history_restored_def:
  lower_history_restored h a r <=>
    a < r /\ r < LENGTH h /\
    ?ap ai af at aq rp ri rf rt rq.
      EL a h = BudgetStep a ap ai af (OK at) aq /\
      ai.inst_opcode = DALLOCA /\
      EL r h = BudgetStep r rp ri rf (OK rt) rq /\
      ri.inst_opcode = SETFMP /\
      rp.bp_fn = ap.bp_fn /\ rp.bp_stack = ap.bp_stack /\
      eval_operands ri.inst_operands rp.bp_state = SOME [ap.bp_state.vs_fmp] /\
      rt.vs_fmp = ap.bp_state.vs_fmp /\ rq.bp_state.vs_fmp = ap.bp_state.vs_fmp /\
      !j. a < j /\ j < r ==>
        ?jp ji jf jt jq.
          EL j h = BudgetStep j jp ji jf (OK jt) jq /\
          ~lower_event_allocates (EL j h) /\
          ~lower_event_consumes (EL j h) /\
          ~lower_event_sets_fmp (EL j h)
End

Definition lower_history_count_def:
  lower_history_count h = LENGTH (FILTER lower_event_consumes h)
End

Definition lower_alloc_record_def:
  lower_alloc_record h n fn i s op sz t <=>
    n < LENGTH h /\
    ?p fuel q.
      EL n h = BudgetStep n p i fuel (OK t) q /\
      p.bp_fn = fn /\ p.bp_state = s /\
      i.inst_opcode = DALLOCA /\ i.inst_operands = [op] /\
      eval_operand op s = SOME sz /\
      w2n sz <= 2 ** 255 + 2 ** 64
End

(* Completed allocations either charge a consuming instruction or restore
 * the pointer that preceded the allocation. At most one allocation is
 * pending, and every recorded SETFMP has a matching allocation. *)
Definition lower_history_pairs_def:
  lower_history_pairs h pair <=>
    (!a. a < LENGTH h /\ lower_event_allocates (EL a h) ==>
      ((a < pair a /\ pair a < LENGTH h /\
        lower_event_consumes (EL (pair a) h)) \/
       lower_history_restored h a (pair a) \/
       (pair a = LENGTH h /\
        !j. a < j /\ j < LENGTH h ==>
          ~lower_event_allocates (EL j h) /\
          ~lower_event_consumes (EL j h) /\
          ~lower_event_sets_fmp (EL j h)))) /\
    (!a b. a < LENGTH h /\ b < LENGTH h /\
      lower_event_allocates (EL a h) /\
      lower_event_allocates (EL b h) /\
      pair a < LENGTH h /\ pair b < LENGTH h /\ pair a = pair b ==>
      a = b) /\
    (!a b. a < LENGTH h /\ b < LENGTH h /\
      lower_event_allocates (EL a h) /\
      lower_event_allocates (EL b h) /\
      pair a = LENGTH h /\ pair b = LENGTH h ==> a = b) /\
    (!a. a < LENGTH h /\ lower_event_allocates (EL a h) /\
      pair a < LENGTH h /\ lower_event_consumes (EL (pair a) h) ==>
      ?fn ai pre op sz post ap af aq ep ei ef et eq ws.
        lower_alloc_record h a fn ai pre op sz post /\
        EL a h = BudgetStep a ap ai af (OK post) aq /\
        EL (pair a) h = BudgetStep (pair a) ep ei ef (OK et) eq /\
        ep.bp_fn = fn /\ ep.bp_stack = ap.bp_stack /\
        eval_operands ei.inst_operands ep.bp_state = SOME ws /\
        (!j. a < j /\ j < pair a ==>
          ?jp ji jf jt jq.
            EL j h = BudgetStep j jp ji jf (OK jt) jq /\
            ~lower_event_consumes (EL j h) /\
            ~lower_event_allocates (EL j h) /\
            ~lower_event_sets_fmp (EL j h)) /\
        ((sz = n2w (LENGTH pre.vs_call_ctx.cc_calldata) /\
          ?g addr v ro rz.
            (ei.inst_opcode = CALL /\
              ws = [g; addr; v; pre.vs_fmp; sz; ro; rz]) \/
            (MEM ei.inst_opcode [STATICCALL; DELEGATECALL] /\
              ws = [g; addr; pre.vs_fmp; sz; ro; rz])) \/
         (?v offset len salt.
           ((ei.inst_opcode = CREATE /\ ws = [v; offset; len]) \/
            (ei.inst_opcode = CREATE2 /\ ws = [v; offset; len; salt])) /\
           ((offset = pre.vs_fmp /\ sz = len) \/
            (offset = pre.vs_fmp + 21w /\ sz = len + 21w))))) /\
    (!r. r < LENGTH h /\ lower_event_sets_fmp (EL r h) ==>
      ?a. pair a = r /\ lower_history_restored h a r)
End

Definition lower_history_current_def:
  lower_history_current h pair q <=>
    !i. active_inst q.bp_fn i q.bp_state /\ i.inst_opcode = DALLOCA ==>
      !a. a < LENGTH h /\ lower_event_allocates (EL a h) ==>
        pair a < LENGTH h
End

Definition lower_history_current_size_ok_def:
  lower_history_current_size_ok q <=>
    !i op sz. active_inst q.bp_fn i q.bp_state /\ i.inst_opcode = DALLOCA /\
      i.inst_operands = [op] /\ eval_operand op q.bp_state = SOME sz ==>
      w2n sz <= 2 ** 255 + 2 ** 64
End

(* checked=F gives the actual frame traversal, with no memory/pointer
 * assumptions. checked=T checks those at the SAME recorded base-step
 * fuel/pre-state; call setup is explicit, not an atomic INVOKE check.
 * Marks are recorded from the actual instruction/function, including
 * nested calls; GAS is not used as an external-effect counter.
 *
 * bp_stack has exactly ptrDiscipline's saved caller record. The history
 * retains the whole pre-point, including full pre-call taint, when an
 * exceptional atomic INVOKE projection needs the saved caller ghosts.
 *)
Inductive lower_budget_path:
[~entry:]
  (!checked D lo explicit ctx p i.
    ~p.bp_state.vs_halted /\ active_inst p.bp_fn i p.bp_state ==>
    lower_budget_path checked (D,lo,explicit,ctx) p [] [] p)
[~next:]
  (!checked D lo explicit ctx root h marks p i fuel t j q.
    lower_budget_path checked (D,lo,explicit,ctx) root h marks p /\
    active_inst p.bp_fn i p.bp_state /\
    ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
    step_inst fuel ctx i p.bp_state = OK t /\
    q = p with <|
      bp_state := (t with vs_inst_idx := SUC p.bp_state.vs_inst_idx);
      bp_prov := step_prov p.bp_params p.bp_prov i t;
      bp_taint := step_taint i p.bp_state t p.bp_taint |> /\
    active_inst q.bp_fn j q.bp_state /\
    (checked ==>
      in_decode_abort_prefix p.bp_fn p.bp_state \/
      ((in_revert_forward p.bp_fn p.bp_state \/
        mem_safe_step fuel ctx i p.bp_state) /\
       ptr_safe_step D lo fuel ctx p.bp_fn p.bp_params p.bp_prov
         p.bp_taint i p.bp_state)) ==>
    lower_budget_path checked (D,lo,explicit,ctx) root
      (h ++ [BudgetStep (LENGTH h) p i fuel (OK t) q])
      (marks ++ MAP (\key. key IN explicit)
        (gas_events_step fuel ctx p.bp_fn.fn_name i p.bp_state)) q)
[~block:]
  (!checked D lo explicit ctx root h marks p i fuel t entered j q.
    lower_budget_path checked (D,lo,explicit,ctx) root h marks p /\
    active_inst p.bp_fn i p.bp_state /\ is_terminator i.inst_opcode /\
    step_inst fuel ctx i p.bp_state = OK t /\ ~t.vs_halted /\
    enters_block p.bp_fn t entered /\
    q = p with <|
      bp_state := entered;
      bp_prov := entry_prov p.bp_fn t p.bp_prov;
      bp_taint := entry_taint_vars p.bp_fn t p.bp_taint |> /\
    active_inst q.bp_fn j q.bp_state /\
    (checked ==>
      (in_revert_forward p.bp_fn p.bp_state \/
       mem_safe_step fuel ctx i p.bp_state) /\
      ptr_safe_step D lo fuel ctx p.bp_fn p.bp_params p.bp_prov
        p.bp_taint i p.bp_state) ==>
    lower_budget_path checked (D,lo,explicit,ctx) root
      (h ++ [BudgetStep (LENGTH h) p i fuel (OK t) q])
      (marks ++ MAP (\key. key IN explicit)
        (gas_events_step fuel ctx p.bp_fn.fn_name i p.bp_state)) q)
[~call:]
  (!checked D lo explicit ctx root h marks p inv nm ops callee args cs entered j q.
    lower_budget_path checked (D,lo,explicit,ctx) root h marks p /\
    active_inst p.bp_fn inv p.bp_state /\ inv.inst_opcode = INVOKE /\
    decode_invoke inv = SOME (nm,ops) /\
    lookup_function nm ctx.ctx_functions = SOME callee /\
    eval_operands ops p.bp_state = SOME args /\
    setup_callee callee args p.bp_state = SOME cs /\
    enters_block callee cs entered /\
    q = <| bp_stack :=
      <| cf_fn := p.bp_fn; cf_inst := inv; cf_state := p.bp_state;
         cf_params := p.bp_params; cf_prov := p.bp_prov;
         cf_tvar := p.bp_taint.t_var |> :: p.bp_stack;
      bp_params := MAP (op_prov p.bp_prov) ops;
      bp_prov := FEMPTY; bp_taint := (p.bp_taint with t_var := FEMPTY);
      bp_fn := callee; bp_state := entered |> /\
    active_inst q.bp_fn j q.bp_state /\
    (checked ==> ptr_inst_ok D lo 0 ctx p.bp_fn p.bp_prov
                   p.bp_taint inv p.bp_state) ==>
    lower_budget_path checked (D,lo,explicit,ctx) root
      (h ++ [BudgetCall (LENGTH h) p inv callee cs q]) marks q)
[~ret:]
  (!checked D lo explicit ctx root h marks p f stk i fuel ret s_end s' j q.
    lower_budget_path checked (D,lo,explicit,ctx) root h marks p /\
    p.bp_stack = f::stk /\ active_inst p.bp_fn i p.bp_state /\
    step_inst fuel ctx i p.bp_state = IntRet ret s_end /\
    bind_outputs f.cf_inst.inst_outputs ret.iret_values
      (adopt_return_fmp ret (merge_callee_state f.cf_state s_end)) = SOME s' /\
    q = <| bp_stack := stk; bp_params := f.cf_params;
      bp_prov := DRESTRICT f.cf_prov (COMPL (set f.cf_inst.inst_outputs));
      bp_taint := (p.bp_taint with t_var :=
        DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs)));
      bp_fn := f.cf_fn;
      bp_state := (s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx) |> /\
    active_inst q.bp_fn j q.bp_state /\
    (checked ==>
      (in_revert_forward p.bp_fn p.bp_state \/
       mem_safe_step fuel ctx i p.bp_state) /\
      ptr_safe_step D lo fuel ctx p.bp_fn p.bp_params p.bp_prov
        p.bp_taint i p.bp_state) ==>
    lower_budget_path checked (D,lo,explicit,ctx) root
      (h ++ [BudgetReturn (LENGTH h) p i fuel ret s_end s' q])
      (marks ++ MAP (\key. key IN explicit)
        (gas_events_step fuel ctx p.bp_fn.fn_name i p.bp_state)) q)
End

(* One existing checked path/focus and its fully expanded recorder history.
 * An exit stops at the last actual non-INVOKE instruction, including a
 * nested Halt/Abort; outer exit ghosts need not equal the leaf ghosts.
 *)
Definition lower_budget_certificate_def:
  lower_budget_certificate (D,lo,explicit,ctx) root h_cert marks out <=>
    case out of
      INL (leaf,leaf_pg,leaf_g,leaf_tn,end_state) =>
        gas_origin_ptr_focus
          (D,lo,explicit,ctx,root.bp_fn,root.bp_params)
          (root.bp_state,root.bp_prov,root.bp_taint) marks
          (leaf,leaf_pg,leaf_g,leaf_tn,end_state) /\
        ?q. lower_budget_path T (D,lo,explicit,ctx) root h_cert marks q /\
          q.bp_fn = leaf /\ q.bp_params = leaf_pg /\
          q.bp_prov = leaf_g /\ q.bp_taint = leaf_tn /\
          q.bp_state = end_state
    | INR (r,G',tn') =>
        gas_origin_ptr_path
          (D,lo,explicit,ctx,root.bp_fn,root.bp_params)
          (root.bp_state,root.bp_prov,root.bp_taint) marks (r,G',tn') /\
        ?q premarks.
          lower_budget_path T (D,lo,explicit,ctx) root h_cert premarks q /\
          ((r = OK q.bp_state /\ q.bp_stack = [] /\
            q.bp_fn = root.bp_fn /\ q.bp_params = root.bp_params /\
            q.bp_prov = G' /\ q.bp_taint = tn' /\ marks = premarks) \/
           (exit_result r /\
            ?i fuel.
              active_inst q.bp_fn i q.bp_state /\ i.inst_opcode <> INVOKE /\
              marks = premarks ++ MAP (\key. key IN explicit)
                (gas_events_step fuel ctx q.bp_fn.fn_name i q.bp_state) /\
              ((step_inst fuel ctx i q.bp_state = r /\
                (!ret t. r = IntRet ret t ==> q.bp_stack = [])) \/
               (?t. step_inst fuel ctx i q.bp_state = OK t /\
                 is_terminator i.inst_opcode /\ t.vs_halted /\ r = Halt t))))
End

(* Only prefixes of the selected certified instruction history are bounded.
 * HOL4 IS_PREFIX takes the complete list first, candidate prefix second.
 *)
Definition lower_budget_continuation_def:
  lower_budget_continuation k es (D,lo,explicit,ctx) root h_cert <=>
    es.outcomes = SOME root.bp_state.vs_outcomes /\
    (LENGTH root.bp_state.vs_outcomes <= k ==>
      !h marks q.
        lower_budget_path T (D,lo,explicit,ctx) root h marks q /\
        IS_PREFIX h_cert h ==>
        ?remaining pair.
          lower_history_count h + remaining = k /\
          LENGTH (FILTER lower_event_allocates h) <= k /\
          (!i. active_inst q.bp_fn i q.bp_state /\ i.inst_opcode = DALLOCA ==>
            SUC (LENGTH (FILTER lower_event_allocates h)) <= k) /\
          lower_history_pairs h pair /\
          lower_history_current h pair q /\
          (!n. n < LENGTH h /\ lower_event_allocates (EL n h) ==>
            ?fn i s op sz t. lower_alloc_record h n fn i s op sz t))
End

(* certificates exposes the SAME witnesses selected in the three source
 * arms. A producer must supply the graph; an unrelated short history
 * cannot serve as the normal exit certificate.
 *)
Definition gas_outcome_full_budget_def:
  gas_outcome_full_budget k (DF,lo,explicit,ctx,func,PG)
      tops cx st0 source (es,s,G,tn) Q R certificates <=>
    (?marks.
      (gas_bad_storage_at cx st0 source es s marks /\
       ?H leaf leaf_pg leaf_g leaf_tn finish h_cert.
         (storage_trace_domain cx st0 es.storage_trace ==>
          valid_horizon cx st0 H es.storage_trace) /\
         (H,h_cert,marks,INL (leaf,leaf_pg,leaf_g,leaf_tn,finish)) IN certificates) \/
      (?res ee r G' tn'.
        (!tail. source (es with gas_obs :=
          gas_explicit marks s.vs_gas_readings ++ tail) =
          (res,ee with gas_obs := tail)) /\
        storage_trace_domain cx st0 ee.storage_trace /\
        !H. valid_horizon cx st0 H ee.storage_trace ==>
          (?h_cert. (H,h_cert,marks,INR (r,G',tn')) IN certificates) /\
          ((?t. r = OK t /\ Q H res (ee with gas_obs := []) G' tn' t) \/
           (exit_result r /\ create_size_exit_ok ctx res r /\
            (MEM func ctx.ctx_functions ==>
              static_write_result_ok ctx res r /\
              static_write_request_agreement H cx.txn.target ctx ee.requests r) /\
            R H res (ee with gas_obs := []) (G',tn') r))) \/
      (?err ee leaf leaf_pg leaf_g leaf_tn finish.
        gas_exempt_cert T tops (ctx,func)
          (ignore_bind source (return ()))
          (es,s) marks (err,ee) (leaf,finish) /\
        ?H h_cert.
          (storage_trace_domain cx st0 es.storage_trace ==>
           valid_horizon cx st0 H es.storage_trace) /\
          (H,h_cert,marks,INL (leaf,leaf_pg,leaf_g,leaf_tn,finish)) IN certificates)) /\
    (!H h_cert marks out.
      (H,h_cert,marks,out) IN certificates ==>
      lower_budget_certificate (DF H,lo,explicit,ctx)
        <| bp_stack := []; bp_params := PG; bp_prov := G;
           bp_taint := tn; bp_fn := func; bp_state := s |>
        h_cert marks out /\
      lower_budget_continuation k es (DF H,lo,explicit,ctx)
        <| bp_stack := []; bp_params := PG; bp_prov := G;
           bp_taint := tn; bp_fn := func; bp_state := s |> h_cert)
End


(* Complete closed quotations; none is asserted as a theorem. *)
val call_budget_headers = [
  ("lower_budget_path_ordinals",
   ``!checked D lo explicit ctx p h marks q n.
    lower_budget_path checked (D,lo,explicit,ctx) p h marks q /\ n < LENGTH h ==>
    lower_event_ordinal (EL n h) = n``),
  ("lower_budget_path_forget_checks",
   ``!D lo explicit ctx p h marks q.
    lower_budget_path T (D,lo,explicit,ctx) p h marks q ==>
    lower_budget_path F (D,lo,explicit,ctx) p h marks q``),
  ("lower_budget_remaining_step",
   ``!k h e remaining.
    lower_history_count (h ++ [e]) + remaining = k ==>
    lower_history_count h +
      (if lower_event_consumes e then SUC remaining else remaining) = k``),
  ("lower_budget_pairs_count",
   ``!h pair.
    EVERY (\e. ~lower_event_sets_fmp e) h /\ lower_history_pairs h pair ==>
    LENGTH (FILTER lower_event_allocates h) <= SUC (lower_history_count h)``),
  ("lower_budget_completed_pairs_count",
   ``!h pair q.
    EVERY (\e. ~lower_event_sets_fmp e) h /\ lower_history_pairs h pair /\ lower_history_current h pair q ==>
    LENGTH (FILTER (\a. lower_event_allocates (EL a h) /\
      pair a < LENGTH h) (GENLIST I (LENGTH h))) <= lower_history_count h /\
    (!i. active_inst q.bp_fn i q.bp_state /\ i.inst_opcode = DALLOCA ==>
      LENGTH (FILTER lower_event_allocates h) <= lower_history_count h)``),
  ("gas_outcome_full_budget_forget",
   ``!k DF lo explicit ctx func PG tops cx st0 source es s G tn Q R certificates.
    gas_outcome_full_budget k (DF,lo,explicit,ctx,func,PG)
      tops cx st0 source (es,s,G,tn) Q R certificates ==>
    gas_outcome_full (DF,lo,explicit,ctx,func,PG)
      tops cx st0 source (es,s,G,tn) Q R``),
  ("gas_outcome_full_budget_prefix",
   ``!k DF lo explicit ctx func PG tops cx st0 source es s G tn Q R
    certificates H h_cert cert_marks out h marks q.
    gas_outcome_full_budget k (DF,lo,explicit,ctx,func,PG)
      tops cx st0 source (es,s,G,tn) Q R certificates /\
    LENGTH s.vs_outcomes <= k /\
    (H,h_cert,cert_marks,out) IN certificates /\ IS_PREFIX h_cert h /\
    lower_budget_path T (DF H,lo,explicit,ctx)
      <| bp_stack := []; bp_params := PG; bp_prov := G;
         bp_taint := tn; bp_fn := func; bp_state := s |>
      h marks q ==>
    ?remaining pair.
      lower_history_count h + remaining = k /\
      LENGTH (FILTER lower_event_allocates h) <= k /\
      (!i. active_inst q.bp_fn i q.bp_state /\ i.inst_opcode = DALLOCA ==>
        SUC (LENGTH (FILTER lower_event_allocates h)) <= k) /\
      lower_history_pairs h pair /\ lower_history_current h pair q /\
      (!n. n < LENGTH h /\ lower_event_allocates (EL n h) ==>
        ?fn i pre op sz post. lower_alloc_record h n fn i pre op sz post)``),
  ("lower_budget_raw_history",
   ``!vs ctx fn inst s D lo explicit.
    ~vs.vs_halted /\ raw_reachable vs ctx fn inst s ==>
    ?name entry lbl entered p h marks q.
      ctx.ctx_entry = SOME name /\
      lookup_function name ctx.ctx_functions = SOME entry /\
      fn_entry_label entry = SOME lbl /\
      enters_block entry
        (vs with <| vs_prev_bb := NONE; vs_current_bb := lbl;
                    vs_inst_idx := 0 |>) entered /\
      p = <| bp_stack := []; bp_params := []; bp_prov := FEMPTY;
             bp_taint := entry_taint; bp_fn := entry; bp_state := entered |> /\
      lower_budget_path F (D,lo,explicit,ctx) p h marks q /\
      q.bp_fn = fn /\ q.bp_state = s /\ active_inst fn inst s``),
  ("lower_vyper_runtime_unit_call_budget",
   ``!tops rpolicy unit am tx ret vs k.
    lower_vyper_runtime_unit tops rpolicy = SOME unit /\
    supported_program tops /\ ~ctx_has_dalloca unit.cu_context /\
    source_typing_ok tops am tx /\
    source_deployment_rel tops am tx /\
    valid_vyper_call tops tx vs.vs_call_ctx.cc_calldata ret /\
    initial_venom_state_rel tops am tx vs /\
    k <= 2 ** 64 /\
    LENGTH vs.vs_outcomes <= k /\
    (!marks.
      call_storage_ok am tx vs.vs_outcomes
        (gas_explicit marks vs.vs_gas_readings)) /\
    (!marks. ~source_exempt tops
      (call_external (SOME vs.vs_outcomes)
        (gas_explicit marks vs.vs_gas_readings) am tx)) /\
    vs.vs_fmp = vs.vs_initial_fmp /\
    w2n vs.vs_initial_fmp < 2 ** 254 /\
    unit_alloca_budget unit.cu_context +
      32 * ctx_dload_count unit.cu_context <= w2n vs.vs_initial_fmp /\
    outcomes_accounts_typed (SOME vs.vs_outcomes) /\
    LENGTH vs.vs_call_ctx.cc_calldata < 2 ** 64 ==>
    !D lo explicit name fn lbl entered p h marks q.
      unit.cu_context.ctx_entry = SOME name /\
      lookup_function name unit.cu_context.ctx_functions = SOME fn /\
      fn_entry_label fn = SOME lbl /\
      enters_block fn
        (vs with <| vs_prev_bb := NONE; vs_current_bb := lbl;
                    vs_inst_idx := 0 |>) entered /\
      p = <| bp_stack := []; bp_params := []; bp_prov := FEMPTY;
             bp_taint := entry_taint; bp_fn := fn; bp_state := entered |> /\
      lower_budget_path F (D,lo,explicit,unit.cu_context) p h marks q ==>
      ?remaining pair.
        remaining <= k /\ remaining <= 2 ** 64 /\
        lower_history_count h + remaining = k /\
        LENGTH (FILTER lower_event_allocates h) <= k /\
        (!i. active_inst q.bp_fn i q.bp_state /\ i.inst_opcode = DALLOCA ==>
          SUC (LENGTH (FILTER lower_event_allocates h)) <= k) /\
        lower_history_pairs h pair /\ lower_history_current h pair q /\
        (!n. n < LENGTH h /\ lower_event_allocates (EL n h) ==>
          ?f i s op sz t. lower_alloc_record h n f i s op sz t)``),
  ("lower_vyper_runtime_unit_allocation_history",
   ``!tops rpolicy unit am tx ret vs.
    lower_vyper_runtime_unit tops rpolicy = SOME unit /\
    supported_program tops /\ ~ctx_has_dalloca unit.cu_context /\
    source_typing_ok tops am tx /\
    source_deployment_rel tops am tx /\
    valid_vyper_call tops tx vs.vs_call_ctx.cc_calldata ret /\
    initial_venom_state_rel tops am tx vs /\
    LENGTH vs.vs_outcomes < 2 ** 64 /\
    (!marks.
      call_storage_ok am tx vs.vs_outcomes
        (gas_explicit marks vs.vs_gas_readings)) /\
    (!marks. ~source_exempt tops
      (call_external (SOME vs.vs_outcomes)
        (gas_explicit marks vs.vs_gas_readings) am tx)) /\
    vs.vs_fmp = vs.vs_initial_fmp /\
    w2n vs.vs_initial_fmp < 2 ** 254 /\
    unit_alloca_budget unit.cu_context +
      32 * ctx_dload_count unit.cu_context <= w2n vs.vs_initial_fmp /\
    outcomes_accounts_typed (SOME vs.vs_outcomes) /\
    LENGTH vs.vs_call_ctx.cc_calldata < 2 ** 64 ==>
    !f i s D lo explicit.
      raw_reachable vs unit.cu_context f i s ==>
      ?name fn lbl entered p h marks q pair remaining.
        unit.cu_context.ctx_entry = SOME name /\
        lookup_function name unit.cu_context.ctx_functions = SOME fn /\
        fn_entry_label fn = SOME lbl /\
        enters_block fn
          (vs with <| vs_prev_bb := NONE; vs_current_bb := lbl;
                      vs_inst_idx := 0 |>) entered /\
        p = <| bp_stack := []; bp_params := []; bp_prov := FEMPTY;
               bp_taint := entry_taint; bp_fn := fn; bp_state := entered |> /\
        lower_budget_path F (D,lo,explicit,unit.cu_context) p h marks q /\
        q.bp_fn = f /\ q.bp_state = s /\ active_inst f i s /\
        lower_history_count h + remaining = 2 ** 64 /\
        LENGTH (FILTER lower_event_allocates h) <= 2 ** 64 /\
        (!i. active_inst q.bp_fn i q.bp_state /\ i.inst_opcode = DALLOCA ==>
          SUC (LENGTH (FILTER lower_event_allocates h)) <= 2 ** 64) /\
        lower_history_pairs h pair /\ lower_history_current h pair q /\
        (!n. n < LENGTH h /\ lower_event_allocates (EL n h) ==>
          ?af ai pre op sz post.
            lower_alloc_record h n af ai pre op sz post)``),
  ("lower_vyper_runtime_unit_joint_prefix_history",
   ``!tops rpolicy unit am tx ret vs k.
    lower_vyper_runtime_unit tops rpolicy = SOME unit /\
    supported_program tops /\ source_typing_ok tops am tx /\
    source_deployment_rel tops am tx /\
    valid_vyper_call tops tx vs.vs_call_ctx.cc_calldata ret /\
    initial_venom_state_rel tops am tx vs /\
    k <= 2 ** 64 /\
    LENGTH vs.vs_outcomes <= k /\
    vs.vs_fmp = vs.vs_initial_fmp /\
    w2n vs.vs_initial_fmp < 2 ** 254 /\
    unit_alloca_budget unit.cu_context +
      32 * ctx_dload_count unit.cu_context <= w2n vs.vs_initial_fmp /\
    outcomes_accounts_typed (SOME vs.vs_outcomes) /\
    LENGTH vs.vs_call_ctx.cc_calldata < 2 ** 64 ==>
    ?shadow_ctx func shadow_func certificates marks.
      unit.cu_context.ctx_entry = SOME "__entry" /\
      lookup_function "__entry" unit.cu_context.ctx_functions = SOME func /\
      fn_entry_label func = SOME "__entry" /\
      gas_shadow_context unit.cu_context shadow_ctx /\
      gas_shadow_function func shadow_func /\
      MEM func unit.cu_context.ctx_functions /\
      MEM shadow_func shadow_ctx.ctx_functions /\
      (((!tail.
           ~(call_storage_ok am tx vs.vs_outcomes
               (gas_explicit marks vs.vs_gas_readings ++ tail))) /\
        ?(H : (bool # bytes32 # type_value) list # num list)
           leaf leaf_pg leaf_g leaf_tn finish.
          (?h_cert. (H,h_cert,marks,
              INL (leaf,leaf_pg,leaf_g,leaf_tn,finish)) IN certificates)) \/
       ?res am' rqs obs.
         (!tail. call_external_trace (SOME vs.vs_outcomes)
            (gas_explicit marks vs.vs_gas_readings ++ tail) am tx =
            (res, am', rqs, obs)) /\
         ((source_exempt tops (res, am', rqs) /\
           ?(H : (bool # bytes32 # type_value) list # num list)
              leaf leaf_pg leaf_g leaf_tn finish.
             (?h_cert. (H,h_cert,marks,
              INL (leaf,leaf_pg,leaf_g,leaf_tn,finish)) IN certificates)) \/
          (?r. exit_result r /\
             storage_trace_domain
               (initial_evaluation_context am.sources am.layouts tx NONE)
               (initial_state am []) obs /\
             !H. valid_horizon
                   (initial_evaluation_context am.sources am.layouts tx NONE)
                   (initial_state am []) H obs ==>
               (?h_cert G' tn'. (H,h_cert,marks,INR (r,G',tn')) IN certificates) /\
               external_call_result_rel H tops ret tx (res, am', rqs) r /\
               (!fuel. ptr_safe_blocks
                 (cx_dead H
                   (initial_evaluation_context am.sources am.layouts tx NONE))
                 0 fuel unit.cu_context func [] FEMPTY entry_taint
                 (vs with <| vs_prev_bb := NONE; vs_current_bb := "__entry";
                             vs_inst_idx := 0 |>))))) /\
      (!H h_cert cert_marks out.
        (H,h_cert,cert_marks,out) IN certificates ==>
        lower_budget_certificate
          (cx_dead H (initial_evaluation_context am.sources am.layouts tx NONE),
           0,gas_explicit_sites unit.cu_context shadow_ctx,unit.cu_context)
          <| bp_stack := []; bp_params := []; bp_prov := FEMPTY;
                   bp_taint := entry_taint; bp_fn := func;
                   bp_state := (vs with <| vs_prev_bb := NONE;
                     vs_current_bb := "__entry"; vs_inst_idx := 0 |>) |> h_cert cert_marks out /\
        !h marks' q.
          lower_budget_path T
            (cx_dead H (initial_evaluation_context am.sources am.layouts tx NONE),
             0,gas_explicit_sites unit.cu_context shadow_ctx,unit.cu_context)
            <| bp_stack := []; bp_params := []; bp_prov := FEMPTY;
                   bp_taint := entry_taint; bp_fn := func;
                   bp_state := (vs with <| vs_prev_bb := NONE;
                     vs_current_bb := "__entry"; vs_inst_idx := 0 |>) |> h marks' q /\
          IS_PREFIX h_cert h ==>
          ?remaining pair.
            lower_history_count h + remaining = k /\
            LENGTH (FILTER lower_event_allocates h) <= k /\
            (!i. active_inst q.bp_fn i q.bp_state /\ i.inst_opcode = DALLOCA ==>
              SUC (LENGTH (FILTER lower_event_allocates h)) <= k) /\
            lower_history_pairs h pair /\ lower_history_current h pair q /\
            (!n. n < LENGTH h /\ lower_event_allocates (EL n h) ==>
              ?af ai pre op sz post.
                lower_alloc_record h n af ai pre op sz post))``),
  ("lower_budget_raw_variant_entry",
   ``!tops am tx fmp vs_in vs.
    gas_variant vs_in
      (vs with <| vs_fmp := fmp; vs_initial_fmp := fmp |>) /\ initial_venom_state_rel tops am tx vs ==>
    initial_venom_state_rel tops am tx vs_in /\
    vs_in.vs_fmp = fmp /\ vs_in.vs_initial_fmp = fmp /\
    vs_in.vs_outcomes = vs.vs_outcomes /\
    vs_in.vs_call_ctx = vs.vs_call_ctx /\
    vs_in.vs_memory = vs.vs_memory``),
  ("lower_vyper_runtime_unit_raw_variant_history",
   ``!tops rpolicy unit am tx ret vs fmp.
    lower_vyper_runtime_unit tops rpolicy = SOME unit /\
    supported_program tops /\ ~ctx_has_dalloca unit.cu_context /\
    source_typing_ok tops am tx /\
    source_deployment_rel tops am tx /\
    valid_vyper_call tops tx vs.vs_call_ctx.cc_calldata ret /\
    initial_venom_state_rel tops am tx vs /\
    LENGTH vs.vs_outcomes < 2 ** 64 /\
    (!gs.
      call_storage_ok am tx vs.vs_outcomes gs) /\
    (!gs. ~source_exempt tops
      (call_external (SOME vs.vs_outcomes) gs am tx)) /\
    w2n fmp < 2 ** 254 /\
    unit_alloca_budget unit.cu_context +
      32 * ctx_dload_count unit.cu_context <= w2n fmp /\
    outcomes_accounts_typed (SOME vs.vs_outcomes) /\
    LENGTH vs.vs_call_ctx.cc_calldata < 2 ** 64 ==>
    !vs_in f i s D lo explicit.
      gas_variant vs_in
      (vs with <| vs_fmp := fmp; vs_initial_fmp := fmp |>) /\
      raw_reachable vs_in unit.cu_context f i s ==>
      ?name fn lbl entered p h marks q pair remaining.
        unit.cu_context.ctx_entry = SOME name /\
        lookup_function name unit.cu_context.ctx_functions = SOME fn /\
        fn_entry_label fn = SOME lbl /\
        enters_block fn
          (vs_in with <| vs_prev_bb := NONE; vs_current_bb := lbl;
                         vs_inst_idx := 0 |>) entered /\
        p = <| bp_stack := []; bp_params := []; bp_prov := FEMPTY;
               bp_taint := entry_taint; bp_fn := fn; bp_state := entered |> /\
        lower_budget_path F (D,lo,explicit,unit.cu_context) p h marks q /\
        q.bp_fn = f /\ q.bp_state = s /\ active_inst f i s /\
        lower_history_count h + remaining = 2 ** 64 /\
        LENGTH (FILTER lower_event_allocates h) <= 2 ** 64 /\
        (!i. active_inst q.bp_fn i q.bp_state /\ i.inst_opcode = DALLOCA ==>
          SUC (LENGTH (FILTER lower_event_allocates h)) <= 2 ** 64) /\
        lower_history_pairs h pair /\ lower_history_current h pair q /\
        (!n. n < LENGTH h /\ lower_event_allocates (EL n h) ==>
          ?af ai pre op sz post. lower_alloc_record h n af ai pre op sz post)``)
];

fun check_call_budget_header (name, tm) =
  if not (null (free_vars tm)) then
    raise Fail (name ^ ": free variables in header: " ^
      String.concatWith ", " (map term_to_string (free_vars tm)))
  else if type_of tm <> bool then
    raise Fail (name ^ ": header is not boolean")
  else print ("CLOSED_HEADER " ^ name ^ " : bool\n");

val _ = app check_call_budget_header call_budget_headers;

fun call_budget_constants tm =
  if is_const tm then
    let val {Thy, Name, Ty} = dest_thy_const tm
    in [Thy ^ "." ^ Name ^ " : " ^ Parse.type_to_string Ty] end
  else if is_comb tm then
    let val (f, x) = dest_comb tm
    in call_budget_constants f @ call_budget_constants x end
  else if is_abs tm then call_budget_constants (snd (dest_abs tm))
  else [];

val call_budget_constant_owners =
  Lib.mk_set (List.concat (map (call_budget_constants o snd)
    call_budget_headers));
val _ = app (fn owner => print ("CONSTANT_OWNER " ^ owner ^ "\n"))
  call_budget_constant_owners;
val _ = print ("CALL_BUDGET_HEADERS_CLOSED 13\n");

Theorem lower_budget_path_ordinals:
  !checked D lo explicit ctx p h marks q n.
    lower_budget_path checked (D,lo,explicit,ctx) p h marks q /\ n < LENGTH h ==>
    lower_event_ordinal (EL n h) = n
Proof
  qsuff_tac
    `!checked cfg p h marks q.
      lower_budget_path checked cfg p h marks q ==>
      !n. n < LENGTH h ==> lower_event_ordinal (EL n h) = n`
  >- metis_tac[] >>
  ho_match_mp_tac lower_budget_path_ind >>
  rpt conj_tac >> rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  gvs[LENGTH_APPEND, EL_APPEND_EQN] >>
  Cases_on `n < LENGTH h` >> gvs[lower_event_ordinal_def] >>
  `n = LENGTH h` by decide_tac >> gvs[lower_event_ordinal_def]
QED

Theorem lower_budget_frame_history_while:
  !Q vs ctx stk PG G tn fn inst s.
    frame_reachable_while Q vs ctx stk PG G tn fn inst s ==>
    !D lo explicit. ~vs.vs_halted ==>
    ?name entry lbl entered h marks.
      ctx.ctx_entry = SOME name /\
      lookup_function name ctx.ctx_functions = SOME entry /\
      fn_entry_label entry = SOME lbl /\
      enters_block entry
        (vs with <| vs_prev_bb := NONE; vs_current_bb := lbl;
                    vs_inst_idx := 0 |>) entered /\
      lower_budget_path F (D,lo,explicit,ctx)
        <| bp_stack := []; bp_params := []; bp_prov := FEMPTY;
           bp_taint := entry_taint; bp_fn := entry; bp_state := entered |>
        h marks
        <| bp_stack := stk; bp_params := PG; bp_prov := G;
           bp_taint := tn; bp_fn := fn; bp_state := s |> /\
      EVERY (lower_event_obeys Q) h
Proof
  ho_match_mp_tac frame_reachable_while_ind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac
  >- suspend "entry"
  >- suspend "next"
  >- suspend "block"
  >- suspend "call"
  >- suspend "ret"
QED

Resume lower_budget_frame_history_while[entry]:
  (rename1 `ctx.ctx_entry = SOME entry_name` >>
      rename1 `fn_entry_label entry_fn = SOME entry_label` >>
      rename1 `enters_block entry_fn _ entry_state` >>
      qexistsl_tac [`entry_name`, `entry_fn`, `entry_label`,
                    `entry_state`, `[]`, `[]`] >>
      simp[] >> irule lower_budget_path_entry >>
      simp[] >> conj_tac
      >- (fs[contextCodegenRelTheory.enters_block_def] >>
          drule venomExecProofsTheory.eval_phis_preserves_halted >> simp[]) >>
      metis_tac[])
QED

Resume lower_budget_frame_history_while[next]:
  (first_x_assum (qspecl_then [`D`, `lo`, `explicit`] mp_tac) >>
      simp[] >> strip_tac >>
      rename1 `lower_budget_path F (_,_,_,ctx0) _ history0 marks0
        <| bp_stack := stk0; bp_params := PG0; bp_prov := G0;
           bp_taint := tn0; bp_fn := fn0; bp_state := pre0 |>` >>
      rename1 `step_inst fuel0 ctx0 i0 pre0 = OK post0` >>
      qexistsl_tac [`name`, `entry`, `lbl`, `entered`] >>
      asm_rewrite_tac[] >>
      mp_tac (SIMP_RULE (srw_ss()) []
        (Q.INST [`checked` |-> `F`, `D` |-> `D`, `lo` |-> `lo`,
          `ctx` |-> `ctx0`, `explicit` |-> `explicit`, `root` |-> `<|bp_stack := []; bp_params := []; bp_prov := FEMPTY;
                        bp_taint := entry_taint; bp_fn := entry; bp_state := entered|>`,
          `h` |-> `history0`, `marks` |-> `marks0`,
          `i` |-> `i0`, `j` |-> `inst'`, `fuel` |-> `fuel0`, `t` |-> `post0`,
          `p` |-> `<| bp_stack := stk0; bp_params := PG0; bp_prov := G0;
                      bp_taint := tn0; bp_fn := fn0; bp_state := pre0 |>`,
          `q` |-> `<| bp_stack := stk0; bp_params := PG0;
                      bp_prov := step_prov PG0 G0 i0 post0;
                      bp_taint := step_taint i0 pre0 post0 tn0;
                      bp_fn := fn0;
                      bp_state := post0 with vs_inst_idx := SUC pre0.vs_inst_idx |>`]
          (SPEC_ALL lower_budget_path_next))) >>
      impl_tac >- asm_rewrite_tac[] >>
      disch_then assume_tac >> goal_assum (drule_at Any) >>
      simp[EVERY_APPEND, lower_event_obeys_def])
QED

Resume lower_budget_frame_history_while[block]:
  (first_x_assum (qspecl_then [`D`, `lo`, `explicit`] mp_tac) >>
      simp[] >> strip_tac >>
      rename1 `lower_budget_path F (_,_,_,ctx0) _ history0 marks0
        <| bp_stack := stk0; bp_params := PG0; bp_prov := G0;
           bp_taint := tn0; bp_fn := fn0; bp_state := pre0 |>` >>
      rename1 `step_inst fuel0 ctx0 i0 pre0 = OK post0` >>
      rename1 `enters_block fn0 post0 entered0` >>
      qexistsl_tac [`name`, `entry`, `lbl`, `entered`] >>
      asm_rewrite_tac[] >>
      mp_tac (SIMP_RULE (srw_ss()) []
        (Q.INST [`checked` |-> `F`, `D` |-> `D`, `lo` |-> `lo`,
          `ctx` |-> `ctx0`, `explicit` |-> `explicit`, `root` |-> `<|bp_stack := []; bp_params := []; bp_prov := FEMPTY;
                        bp_taint := entry_taint; bp_fn := entry; bp_state := entered|>`,
          `h` |-> `history0`, `marks` |-> `marks0`,
          `i` |-> `i0`, `j` |-> `inst'`, `fuel` |-> `fuel0`, `t` |-> `post0`,
          `entered` |-> `entered0`,
          `p` |-> `<| bp_stack := stk0; bp_params := PG0; bp_prov := G0;
                      bp_taint := tn0; bp_fn := fn0; bp_state := pre0 |>`,
          `q` |-> `<| bp_stack := stk0; bp_params := PG0;
                      bp_prov := entry_prov fn0 post0 G0;
                      bp_taint := entry_taint_vars fn0 post0 tn0;
                      bp_fn := fn0; bp_state := entered0 |>`]
          (SPEC_ALL lower_budget_path_block))) >>
      impl_tac >- asm_rewrite_tac[] >>
      disch_then assume_tac >> goal_assum (drule_at Any) >>
      simp[EVERY_APPEND, lower_event_obeys_def])
QED

Resume lower_budget_frame_history_while[call]:
  (first_x_assum (qspecl_then [`D`, `lo`, `explicit`] mp_tac) >>
      simp[] >> strip_tac >>
      rename1 `lower_budget_path F (_,_,_,ctx0) _ history0 marks0
        <| bp_stack := stk0; bp_params := PG0; bp_prov := G0;
           bp_taint := tn0; bp_fn := fn0; bp_state := pre0 |>` >>
      rename1 `setup_callee callee0 args0 pre0 = SOME cs0` >>
      rename1 `eval_operands ops0 pre0 = SOME args0` >>
      rename1 `active_inst fn0 inv0 pre0` >>
      rename1 `enters_block callee0 cs0 entered0` >>
      rename1 `decode_invoke inv0 = SOME (nm0,ops0)` >>
      qexistsl_tac [`name`, `entry`, `lbl`, `entered`] >>
      asm_rewrite_tac[] >>
      mp_tac (SIMP_RULE (srw_ss()) []
        (Q.INST [`checked` |-> `F`, `D` |-> `D`, `lo` |-> `lo`,
          `ctx` |-> `ctx0`, `explicit` |-> `explicit`, `root` |-> `<|bp_stack := []; bp_params := []; bp_prov := FEMPTY;
                        bp_taint := entry_taint; bp_fn := entry; bp_state := entered|>`,
          `h` |-> `history0`, `marks` |-> `marks0`,
          `nm` |-> `nm0`, `j` |-> `inst'`, `callee` |-> `callee0`,
          `cs` |-> `cs0`, `args` |-> `args0`, `ops` |-> `ops0`,
          `entered` |-> `entered0`,
          `p` |-> `<| bp_stack := stk0; bp_params := PG0; bp_prov := G0;
                      bp_taint := tn0; bp_fn := fn0; bp_state := pre0 |>`,
          `q` |-> `<| bp_stack := <| cf_fn := fn0; cf_inst := inv0;
                        cf_state := pre0; cf_params := PG0; cf_prov := G0;
                        cf_tvar := tn0.t_var |> :: stk0;
                      bp_params := MAP (op_prov G0) ops0;
                      bp_prov := FEMPTY; bp_taint := tn0 with t_var := FEMPTY;
                      bp_fn := callee0; bp_state := entered0 |>`]
          (INST [mk_var ("inv", ``:instruction``) |-> ``inv0:instruction``]
            (SPEC_ALL lower_budget_path_call)))) >>
      impl_tac >- asm_rewrite_tac[] >>
      disch_then assume_tac >> goal_assum (drule_at Any) >>
      simp[EVERY_APPEND, lower_event_obeys_def])
QED

Resume lower_budget_frame_history_while[ret]:
  (first_x_assum (qspecl_then [`D`, `lo`, `explicit`] mp_tac) >>
      simp[] >> strip_tac >>
      rename1 `lower_budget_path F (_,_,_,ctx0) _ history0 marks0
        <| bp_stack := frame0::stk0; bp_params := PG0; bp_prov := G0;
           bp_taint := tn0; bp_fn := fn0; bp_state := pre0 |>` >>
      rename1 `bind_outputs _ _ _ = SOME post0` >>
      rename1 `step_inst fuel ctx0 inst pre0 = IntRet ret s_end` >>
      qexistsl_tac [`name`, `entry`, `lbl`, `entered`] >>
      asm_rewrite_tac[] >>
      mp_tac (SIMP_RULE (srw_ss()) []
        (Q.INST [`checked` |-> `F`, `D` |-> `D`, `lo` |-> `lo`,
          `ctx` |-> `ctx0`, `explicit` |-> `explicit`, `root` |-> `<|bp_stack := []; bp_params := []; bp_prov := FEMPTY;
                        bp_taint := entry_taint; bp_fn := entry; bp_state := entered|>`,
          `h` |-> `history0`, `marks` |-> `marks0`,
          `i` |-> `inst`, `j` |-> `inst'`, `fuel` |-> `fuel`, `f` |-> `frame0`,
          `stk` |-> `stk0`, `s'` |-> `post0`, `s_end` |-> `s_end`, `ret` |-> `ret`,
          `p` |-> `<| bp_stack := frame0::stk0; bp_params := PG0; bp_prov := G0;
                      bp_taint := tn0; bp_fn := fn0; bp_state := pre0 |>`,
          `q` |-> `<| bp_stack := stk0; bp_params := frame0.cf_params;
                      bp_prov := DRESTRICT frame0.cf_prov
                        (COMPL (set frame0.cf_inst.inst_outputs));
                      bp_taint := tn0 with t_var := DRESTRICT frame0.cf_tvar
                        (COMPL (set frame0.cf_inst.inst_outputs));
                      bp_fn := frame0.cf_fn;
                      bp_state := post0 with vs_inst_idx :=
                        SUC frame0.cf_state.vs_inst_idx |>`]
          (SPEC_ALL lower_budget_path_ret))) >>
      impl_tac >- asm_rewrite_tac[] >>
      disch_then assume_tac >> goal_assum (drule_at Any) >>
      simp[EVERY_APPEND, lower_event_obeys_def])
QED
Finalise lower_budget_frame_history_while

Theorem lower_budget_frame_history:
  !vs ctx stk PG G tn fn inst s.
    frame_reachable vs ctx stk PG G tn fn inst s ==>
    !D lo explicit. ~vs.vs_halted ==>
    ?name entry lbl entered h marks.
      ctx.ctx_entry = SOME name /\
      lookup_function name ctx.ctx_functions = SOME entry /\
      fn_entry_label entry = SOME lbl /\
      enters_block entry
        (vs with <| vs_prev_bb := NONE; vs_current_bb := lbl;
                    vs_inst_idx := 0 |>) entered /\
      lower_budget_path F (D,lo,explicit,ctx)
        <| bp_stack := []; bp_params := []; bp_prov := FEMPTY;
           bp_taint := entry_taint; bp_fn := entry; bp_state := entered |>
        h marks
        <| bp_stack := stk; bp_params := PG; bp_prov := G;
           bp_taint := tn; bp_fn := fn; bp_state := s |>
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  mp_tac (Q.SPECL [`\G tn fn inst s. T`, `vs`, `ctx`, `stk`, `PG`, `G`,
    `tn`, `fn`, `inst`, `s`] lower_budget_frame_history_while) >>
  simp[frame_reachable_unguarded] >>
  disch_then (qspecl_then [`D`, `lo`, `explicit`] mp_tac) >>
  simp[] >> metis_tac[]
QED

Theorem lower_budget_raw_history:
  !vs ctx fn inst s D lo explicit.
    ~vs.vs_halted /\ raw_reachable vs ctx fn inst s ==>
    ?name entry lbl entered p h marks q.
      ctx.ctx_entry = SOME name /\
      lookup_function name ctx.ctx_functions = SOME entry /\
      fn_entry_label entry = SOME lbl /\
      enters_block entry
        (vs with <| vs_prev_bb := NONE; vs_current_bb := lbl;
                    vs_inst_idx := 0 |>) entered /\
      p = <| bp_stack := []; bp_params := []; bp_prov := FEMPTY;
             bp_taint := entry_taint; bp_fn := entry; bp_state := entered |> /\
      lower_budget_path F (D,lo,explicit,ctx) p h marks q /\
      q.bp_fn = fn /\ q.bp_state = s /\ active_inst fn inst s
Proof
  rpt strip_tac >> drule ptr_raw_reachable_frame >> strip_tac >>
  drule lower_budget_frame_history >>
  disch_then (qspecl_then [`D`, `lo`, `explicit`] mp_tac) >>
  simp[] >> strip_tac >>
  rename1 `ctx.ctx_entry = SOME name0` >>
  rename1 `fn_entry_label entry0 = SOME lbl0` >>
  rename1 `enters_block entry0 _ entered0` >>
  rename1 `lower_budget_path F _ _ history0 marks0
    <| bp_stack := stk0; bp_params := PG0; bp_prov := G0;
       bp_taint := tn0; bp_fn := fn; bp_state := s |>` >>
  qexistsl_tac [`name0`, `entry0`, `lbl0`, `entered0`, `history0`, `marks0`,
    `<| bp_stack := stk0; bp_params := PG0; bp_prov := G0;
        bp_taint := tn0; bp_fn := fn; bp_state := s |>`] >>
  simp[] >> metis_tac[contextRawReachableTheory.raw_reachable_active]
QED

Theorem lower_budget_filter_indices_length[local]:
  !P h.
    LENGTH (FILTER (\a. P (EL a h)) (GENLIST I (LENGTH h))) =
    LENGTH (FILTER P h)
Proof
  rpt gen_tac >>
  qspecl_then [`P`, `\a. EL a h`, `GENLIST I (LENGTH h)`]
    (mp_tac o AP_TERM ``LENGTH``) FILTER_MAP >>
  simp[MAP_GENLIST, combinTheory.o_DEF, GENLIST_ID]
QED

Theorem lower_budget_inj_list_length[local]:
  !f xs ys.
    ALL_DISTINCT xs /\ INJ f (set xs) (set ys) ==>
    LENGTH xs <= LENGTH ys
Proof
  rpt strip_tac >>
  `CARD (set xs) <= CARD (set ys)` by
    metis_tac[INJ_CARD, FINITE_LIST_TO_SET] >>
  `CARD (set xs) = LENGTH xs` by
    metis_tac[ALL_DISTINCT_CARD_LIST_TO_SET] >>
  metis_tac[CARD_LIST_TO_SET, LESS_EQ_TRANS]
QED

Theorem lower_history_pair_consumes:
  EVERY (\e. ~lower_event_sets_fmp e) h /\ lower_history_pairs h pair /\
  a < LENGTH h /\ lower_event_allocates (EL a h) /\ pair a < LENGTH h ==>
  lower_event_consumes (EL (pair a) h)
Proof
  strip_tac >>
  qpat_x_assum `lower_history_pairs h pair`
    (qspec_then `a` mp_tac o CONJUNCT1 o
     REWRITE_RULE [lower_history_pairs_def]) >>
  simp[] >> strip_tac >>
  gs[lower_history_restored_def] >>
  qpat_x_assum `EVERY _ h` (mp_tac o REWRITE_RULE [EVERY_EL]) >>
  disch_then (qspec_then `pair a` mp_tac) >>
  simp[lower_event_sets_fmp_def]
QED

Theorem lower_budget_pairs_count:
  !h pair.
    EVERY (\e. ~lower_event_sets_fmp e) h /\ lower_history_pairs h pair ==>
    LENGTH (FILTER lower_event_allocates h) <= SUC (lower_history_count h)
Proof
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `allocs = FILTER (\a. lower_event_allocates (EL a h))
    (GENLIST I (LENGTH h))` >>
  qabbrev_tac `effects = FILTER (\a. lower_event_consumes (EL a h))
    (GENLIST I (LENGTH h)) ++ [LENGTH h]` >>
  `ALL_DISTINCT allocs` by
    simp[Abbr`allocs`, FILTER_ALL_DISTINCT, ALL_DISTINCT_GENLIST] >>
  `!a. a < LENGTH h /\ lower_event_allocates (EL a h) ==>
       pair a = LENGTH h \/ pair a < LENGTH h` by
    (qpat_assum `lower_history_pairs h pair`
       (mp_tac o CONJUNCT1 o REWRITE_RULE [lower_history_pairs_def]) >>
     simp[lower_history_restored_def] >> metis_tac[]) >>
  `INJ pair (set allocs) (set effects)` by
    (simp_tac (srw_ss())
       [INJ_DEF, Abbr`allocs`, Abbr`effects`, MEM_FILTER, MEM_GENLIST] >>
     conj_tac
     >- (qx_gen_tac `a` >> strip_tac >>
         metis_tac[lower_history_pair_consumes]) >>
     rpt strip_tac >>
     qpat_x_assum `lower_history_pairs h pair`
       (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac kall_tac) o
        CONJUNCT2 o REWRITE_RULE [lower_history_pairs_def]) >>
     metis_tac[]) >>
  qspecl_then [`pair`, `allocs`, `effects`] mp_tac lower_budget_inj_list_length >>
  simp[Abbr`allocs`, Abbr`effects`, lower_budget_filter_indices_length,
       lower_history_count_def]
QED

Theorem lower_budget_paired_alloc_count:
  lower_history_pairs h pair ==>
  LENGTH (FILTER (\a. lower_event_allocates (EL a h) /\
    pair a < LENGTH h /\ lower_event_consumes (EL (pair a) h)) (GENLIST I (LENGTH h))) <= lower_history_count h
Proof
  strip_tac >>
  qpat_x_assum `lower_history_pairs h pair`
    (assume_tac o CONJUNCT1 o CONJUNCT2 o
     REWRITE_RULE [lower_history_pairs_def]) >>
  qabbrev_tac `allocs = FILTER (\a. lower_event_allocates (EL a h) /\
    pair a < LENGTH h /\ lower_event_consumes (EL (pair a) h))
    (GENLIST I (LENGTH h))` >>
  qabbrev_tac `effects = FILTER (\a. lower_event_consumes (EL a h))
    (GENLIST I (LENGTH h))` >>
  `ALL_DISTINCT allocs` by
    simp[Abbr`allocs`, FILTER_ALL_DISTINCT, ALL_DISTINCT_GENLIST] >>
  `INJ pair (set allocs) (set effects)` by
    (simp_tac (srw_ss())
       [INJ_DEF, Abbr`allocs`, Abbr`effects`, MEM_FILTER, MEM_GENLIST] >>
     metis_tac[]) >>
  qspecl_then [`pair`, `allocs`, `effects`] mp_tac lower_budget_inj_list_length >>
  simp[Abbr`allocs`, Abbr`effects`, lower_budget_filter_indices_length,
       lower_history_count_def]
QED

Theorem lower_budget_completed_pairs_count:
  !h pair q.
    EVERY (\e. ~lower_event_sets_fmp e) h /\ lower_history_pairs h pair /\ lower_history_current h pair q ==>
    LENGTH (FILTER (\a. lower_event_allocates (EL a h) /\
      pair a < LENGTH h) (GENLIST I (LENGTH h))) <= lower_history_count h /\
    (!i. active_inst q.bp_fn i q.bp_state /\ i.inst_opcode = DALLOCA ==>
      LENGTH (FILTER lower_event_allocates h) <= lower_history_count h)
Proof
  rpt gen_tac >> strip_tac >>
  drule lower_budget_paired_alloc_count >>
  `FILTER (\a. lower_event_allocates (EL a h) /\ pair a < LENGTH h /\
                 lower_event_consumes (EL (pair a) h)) (GENLIST I (LENGTH h)) =
   FILTER (\a. lower_event_allocates (EL a h) /\ pair a < LENGTH h)
     (GENLIST I (LENGTH h))` by
    (rw[FILTER_EQ, MEM_GENLIST] >> metis_tac[lower_history_pair_consumes]) >>
  simp[] >> strip_tac >> rpt strip_tac >>
  `FILTER (\a. lower_event_allocates (EL a h) /\ pair a < LENGTH h)
     (GENLIST I (LENGTH h)) =
   FILTER (\a. lower_event_allocates (EL a h)) (GENLIST I (LENGTH h))` by
    (rw[FILTER_EQ, MEM_GENLIST] >>
     fs[lower_history_current_def] >> metis_tac[]) >>
  fs[lower_budget_filter_indices_length]
QED

Theorem lower_budget_path_forget_checks:
  !D lo explicit ctx p h marks q.
    lower_budget_path T (D,lo,explicit,ctx) p h marks q ==>
    lower_budget_path F (D,lo,explicit,ctx) p h marks q
Proof
  qsuff_tac
    `!checked cfg p h marks q.
      lower_budget_path checked cfg p h marks q ==>
      lower_budget_path F cfg p h marks q`
  >- metis_tac[] >>
  ho_match_mp_tac lower_budget_path_ind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac
  >- metis_tac[lower_budget_path_entry]
  >- metis_tac[lower_budget_path_next]
  >- metis_tac[lower_budget_path_block]
  >- metis_tac[lower_budget_path_call]
  >- metis_tac[lower_budget_path_ret]
QED

Theorem lower_budget_remaining_step:
  !k h e remaining.
    lower_history_count (h ++ [e]) + remaining = k ==>
    lower_history_count h +
      (if lower_event_consumes e then SUC remaining else remaining) = k
Proof
  rpt gen_tac >> Cases_on `lower_event_consumes e` >>
  simp[lower_history_count_def, FILTER_APPEND]
QED

Theorem gas_outcome_full_budget_forget:
  !k DF lo explicit ctx func PG tops cx st0 source es s G tn Q R certificates.
    gas_outcome_full_budget k (DF,lo,explicit,ctx,func,PG)
      tops cx st0 source (es,s,G,tn) Q R certificates ==>
    gas_outcome_full (DF,lo,explicit,ctx,func,PG)
      tops cx st0 source (es,s,G,tn) Q R
Proof
  rw[gas_outcome_full_budget_def] >>
  simp[gas_outcome_full_def] >> qexists_tac `marks`
  >- (rename1 `(H,h_cert,marks,INL (leaf,leaf_pg,leaf_g,leaf_tn,end_state)) IN certificates` >>
      disj1_tac >> simp[] >>
      qexistsl_tac [`H`, `leaf`, `leaf_pg`, `leaf_g`, `leaf_tn`, `end_state`] >>
      simp[] >>
      qpat_x_assum `!H h_cert marks out. _`
        (qspecl_then [`H`, `h_cert`, `marks`,
          `INL (leaf,leaf_pg,leaf_g,leaf_tn,end_state)`] mp_tac) >>
      simp[lower_budget_certificate_def])
  >- (disj2_tac >> disj1_tac >>
      qexistsl_tac [`res`, `ee`, `r`, `G'`, `tn'`] >> simp[] >>
      gen_tac >> strip_tac >>
      qpat_x_assum `!H. valid_horizon _ _ H _ ==> _`
        (qspec_then `H` mp_tac) >> simp[] >> strip_tac >>
      qpat_x_assum `!H h_cert marks out. _`
        (qspecl_then [`H`, `h_cert`, `marks`, `INR (r,G',tn')`] mp_tac) >>
      simp[lower_budget_certificate_def])
  >- (rename1 `(H,h_cert,marks,INL (leaf,leaf_pg,leaf_g,leaf_tn,end_state)) IN certificates` >>
      disj2_tac >> disj2_tac >>
      qexistsl_tac [`err`, `ee`, `leaf`, `leaf_pg`, `leaf_g`, `leaf_tn`, `end_state`] >>
      simp[] >> qexists_tac `H` >> simp[] >>
      qpat_x_assum `!H h_cert marks out. _`
        (qspecl_then [`H`, `h_cert`, `marks`,
          `INL (leaf,leaf_pg,leaf_g,leaf_tn,end_state)`] mp_tac) >>
      simp[lower_budget_certificate_def])
QED

Theorem gas_outcome_full_budget_prefix:
  !k DF lo explicit ctx func PG tops cx st0 source es s G tn Q R
    certificates H h_cert cert_marks out h marks q.
    gas_outcome_full_budget k (DF,lo,explicit,ctx,func,PG)
      tops cx st0 source (es,s,G,tn) Q R certificates /\
    LENGTH s.vs_outcomes <= k /\
    (H,h_cert,cert_marks,out) IN certificates /\ IS_PREFIX h_cert h /\
    lower_budget_path T (DF H,lo,explicit,ctx)
      <| bp_stack := []; bp_params := PG; bp_prov := G;
         bp_taint := tn; bp_fn := func; bp_state := s |>
      h marks q ==>
    ?remaining pair.
      lower_history_count h + remaining = k /\
      LENGTH (FILTER lower_event_allocates h) <= k /\
      (!i. active_inst q.bp_fn i q.bp_state /\ i.inst_opcode = DALLOCA ==>
        SUC (LENGTH (FILTER lower_event_allocates h)) <= k) /\
      lower_history_pairs h pair /\ lower_history_current h pair q /\
      (!n. n < LENGTH h /\ lower_event_allocates (EL n h) ==>
        ?fn i pre op sz post. lower_alloc_record h n fn i pre op sz post)
Proof
  rw[gas_outcome_full_budget_def, lower_budget_continuation_def] >>
  metis_tac[]
QED

Theorem lower_budget_raw_variant_entry:
  !tops am tx fmp vs_in vs.
    gas_variant vs_in
      (vs with <| vs_fmp := fmp; vs_initial_fmp := fmp |>) /\ initial_venom_state_rel tops am tx vs ==>
    initial_venom_state_rel tops am tx vs_in /\
    vs_in.vs_fmp = fmp /\ vs_in.vs_initial_fmp = fmp /\
    vs_in.vs_outcomes = vs.vs_outcomes /\
    vs_in.vs_call_ctx = vs.vs_call_ctx /\
    vs_in.vs_memory = vs.vs_memory
Proof
  rw[gas_variant_def, venomStateTheory.venom_state_component_equality] >>
  fs[initial_venom_state_rel_def, venom_env_rel_def] >>
  metis_tac[]
QED
