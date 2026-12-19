Theory createSecondChangeTexts
Ancestors
  e2eRequestCutDefs e2eCorrectness linkedCallHorizonComposition

(* Statement texts of the second change set, old and new, as literal terms.
   h1: hunk A on call_guard_gas_link_stmt_def's whole-run clause (frozen at
   fd0a3ffeb2).  h2, h3: the two static-abort composition lemmas with the
   simulation and compiled-abort hypotheses replaced by the frame failure.
   Old texts are byte copies of 5b60fa8958; new texts are the printed terms
   of the derivations at 5b60fa8958.  h4 and h5 are in
   createSelectedReplayTextsScript.sml.  Each stored theorem is
   checked to be the old or the new text, and the check says which, so this
   file is the aconv evidence before and after the restatement. *)

fun changed c c' = if aconv c c' then raise Fail "substitution left the text unchanged" else c';

(* Rewrites each subterm satisfying p, also under binders. *)
fun map_matching p f t =
  if p t then f t
  else if is_comb t then mk_comb (map_matching p f (rator t), map_matching p f (rand t))
  else if is_abs t then
    let val (v, b) = dest_abs t in mk_abs (v, map_matching p f b) end
  else t;

fun the_one label p t =
  case find_terms p t of
      [u] => u
    | us => raise Fail (label ^ ": " ^ Int.toString (length us) ^ " matches");

fun var_named vs n =
  case List.find (fn v => fst (dest_var v) = n) vs of
      SOME v => v
    | NONE => raise Fail ("no variable " ^ n);

fun print_text label t =
  if type_of t <> bool then raise Fail ("not a proposition: " ^ label)
  else if not (null (free_vars t)) then raise Fail ("free variables in " ^ label)
  else print ("TEXT " ^ label ^ "\n" ^ term_to_string t ^ "\nEND TEXT\n");

fun close_tm t = list_mk_forall (free_vars t, t);

fun body t = snd (strip_forall t);

fun which label stored old new =
  if aconv (body stored) (body old) then print ("STORED " ^ label ^ " IS THE OLD TEXT\n")
  else if aconv (body stored) (body new) then print ("STORED " ^ label ^ " IS THE NEW TEXT\n")
  else raise Fail ("stored " ^ label ^ " is neither text");

(* The definition body at 5b60fa8958, lowering/e2eRequestCutDefsScript.sml:361-498. *)
val gaslink_signed = ``
  !fin policy tops runtime_bc am tx ret es r es'.
    vyper_call_staging fin policy tops runtime_bc am tx ret es /\
    s1_request_prefix tops /\
    run_call es = SOME (r, es') /\
    ~frame_resource_starved es r es' ==>
    gas_readings_rel (gas_readings es)
      (\gs.
         ?rpolicy unit out prog prog' cp fmp vs marks tail.
           gs = gas_explicit marks vs.vs_gas_readings ++ tail /\
           resolve_o1_policy policy = SOME rpolicy /\
           lower_vyper_runtime_unit tops rpolicy = SOME unit /\
           o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\
           codegen_assembly rpolicy out.po_unit = SOME prog /\
           generate_context_plan out.po_unit.cu_context = SOME cp /\
           fin rpolicy prog = SOME prog' /\
           runtime_bc = assemble prog' /\
           fmp_variant_room (SOME fmp) out.po_unit.cu_context
             (opt_entry_state_own prog prog' cp es) /\
           w2n fmp < 2 ** 254 /\
           unit_alloca_budget unit.cu_context +
             32 * ctx_dload_count unit.cu_context <= w2n fmp /\
           raw_variant fmp vs (opt_entry_state_own prog prog' cp es) /\
           (!H':(bool # bytes32 # type_value) list # num list.
              (?fr. terminates (run_context fr unit.cu_context vs)) /\
              raw_unit_memory_ok unit.cu_context vs /\
              ptr_discipline 0 unit.cu_context vs /\
              taint_within
                (cx_dead H' (initial_evaluation_context am.sources am.layouts (tx with code := (opt_entry_state_own prog prog' cp es).vs_code) NONE))
                unit.cu_context vs /\
              mem_inv dload_offset_ok unit.cu_context vs /\
              mem_inv dload_headroom_ok unit.cu_context vs /\
              mem_inv
                (\ctx fn inst s. inst_dload_in_section inst s /\
                  s.vs_code = vs.vs_code /\
                  s.vs_data_section = vs.vs_data_section)
                unit.cu_context vs ==>
              ctx_sim
                (cx_dead H' (initial_evaluation_context am.sources am.layouts (tx with code := (opt_entry_state_own prog prog' cp es).vs_code) NONE))
                unit.cu_context out.po_unit.cu_context vs
                (opt_entry_state_own prog prog' cp es) /\
              (!fuel fuel' post tpost.
                 run_context fuel unit.cu_context vs = Abort Revert_abort post /\
                 run_context fuel' out.po_unit.cu_context (opt_entry_state_own prog prog' cp es) = Abort Revert_abort tpost ==>
                 tpost.vs_returndata = post.vs_returndata) /\
              ctx_abort_rq
                (cx_dead H' (initial_evaluation_context am.sources am.layouts (tx with code := (opt_entry_state_own prog prog' cp es).vs_code) NONE))
                unit.cu_context out.po_unit.cu_context vs
                (opt_entry_state_own prog prog' cp es) /\
              (fin = asm_opt_finalizer ==>
               code_end_offset_ok
                 (\ctx fn inst s.
                   raw_reachable (opt_entry_state_own prog prog' cp es) ctx fn inst s /\
                   ~in_static_abort_prefix fn s)
                 out.po_unit.cu_context) /\
              ((o1_lowered_inv out.po_unit.cu_context (opt_entry_state_own prog prog' cp es) /\
                (fin = asm_opt_finalizer ==>
                 code_end_offset_ok
                   (raw_reachable (opt_entry_state_own prog prog' cp es))
                   out.po_unit.cu_context)) \/
               ((?eom. max_live_eom out.po_unit.cu_context = SOME eom /\
                  mem_inv (\ctx fn inst s. in_static_abort_prefix fn s \/
                            lowered_mem_ok eom (w2n s.vs_initial_fmp) ctx fn inst s)
                    out.po_unit.cu_context (opt_entry_state_own prog prog' cp es)) /\
                !fuel. terminates (run_context fuel unit.cu_context vs) ==>
                       ?u. run_context fuel unit.cu_context vs = Abort ExHalt_abort u))) /\
           source_unit_execution_correct_at marks tops ret am (tx with code := (opt_entry_state_own prog prog' cp es).vs_code) unit vs /\
           !tail' res am' rqs obs obs_pre rq outcome sfx H.
             call_external_trace (SOME vs.vs_outcomes)
               (gas_explicit marks vs.vs_gas_readings ++ tail') am (tx with code := (opt_entry_state_own prog prog' cp es).vs_code) =
               (res,am',rqs,obs) /\
             ~source_exempt tops (res,am',rqs) /\
             obs = obs_pre ++ StorageOutcome rq outcome :: sfx /\
             valid_horizon
               (initial_evaluation_context am.sources am.layouts (tx with code := (opt_entry_state_own prog prog' cp es).vs_code) NONE)
               (initial_state am []) H obs_pre ==>
             (computed_precompile rq ==>
                outcome.co_accounts = rq.cr_accounts /\
                outcome.co_tStorage = rq.cr_tStorage) /\
             (~computed_precompile rq ==>
                recorded_outcomes_count obs_pre < LENGTH rqs /\
                EL (recorded_outcomes_count obs_pre) rqs = rq /\
                raw_safe_rq_upto
                  (cx_dead H (initial_evaluation_context am.sources am.layouts (tx with code := (opt_entry_state_own prog prog' cp es).vs_code) NONE))
                  0 (recorded_outcomes_count obs_pre) unit.cu_context vs /\
                (?fn inst s fuel s'.
                   raw_reachable vs unit.cu_context fn inst s /\
                   inst.inst_opcode <> INVOKE /\
                   LENGTH s.vs_requests = recorded_outcomes_count obs_pre /\
                   step_inst fuel unit.cu_context inst s = OK s' /\
                   recorded_outcomes_count obs_pre < LENGTH s'.vs_requests /\
                   request_agree H tx.target
                     rq (EL (recorded_outcomes_count obs_pre) s'.vs_requests) /\
                   outcome =
                     (if s.vs_outcomes = [] then failed_outcome rq
                      else HD s.vs_outcomes) /\
                   ((?fn' inst' t fuel' t'.
                      raw_reachable (opt_entry_state_own prog prog' cp es)
                        out.po_unit.cu_context fn' inst' t /\
                      inst'.inst_opcode <> INVOKE /\
                      LENGTH t.vs_requests = recorded_outcomes_count obs_pre /\
                      step_inst fuel' out.po_unit.cu_context inst' t = OK t' /\
                      recorded_outcomes_count obs_pre < LENGTH t'.vs_requests /\
                      request_agree_except
                        (cx_dead H (initial_evaluation_context am.sources am.layouts (tx with code := (opt_entry_state_own prog prog' cp es).vs_code) NONE))
                        (EL (recorded_outcomes_count obs_pre) s'.vs_requests)
                        (EL (recorded_outcomes_count obs_pre) t'.vs_requests) /\
                      t.vs_outcomes = s.vs_outcomes) \/
                    recorded_outcomes_count obs_pre < LENGTH (call_requests es) /\
                    request_agree_except
                      (cx_dead H (initial_evaluation_context am.sources am.layouts (tx with code := (opt_entry_state_own prog prog' cp es).vs_code) NONE))
                      (EL (recorded_outcomes_count obs_pre) s'.vs_requests)
                      (EL (recorded_outcomes_count obs_pre) (call_requests es)) /\
                    s.vs_outcomes <> [] /\
                    MEM (EL (recorded_outcomes_count obs_pre) (call_requests es), HD s.vs_outcomes)
                      (call_trace es))) /\
                (?eom. max_live_eom out.po_unit.cu_context = SOME eom /\
                  (!q0 evs qs qlast j stk PG G tn fn inst s oms om hs h.
                     joint_trace (opt_entry_state_own prog prog' cp es) out.po_unit.cu_context q0 evs qs qlast /\
                     j <= LENGTH evs /\
                     EL j (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h /\
                     request_cut (recorded_outcomes_count obs_pre) s /\ ~in_static_abort_prefix fn s /\
                     (!i stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1.
                        i < j /\ EL i (q0::qs) = JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 ==>
                        lowered_mem_ok eom (w2n s1.vs_initial_fmp) out.po_unit.cu_context fn1 inst1 s1) ==>
                     lowered_mem_ok eom (w2n s.vs_initial_fmp) out.po_unit.cu_context fn inst s \/
                     ?pad. create_halt_exempt (lowered_mem_fact eom out.po_unit.cu_context) fn
                       (s with <|vs_gas_readings := s.vs_gas_readings ++ pad;
                                 vs_outcomes := TAKE ((recorded_outcomes_count obs_pre) - LENGTH s.vs_requests) s.vs_outcomes|>)) /\
                  (!q0 evs qs qlast j stk PG G tn fn inst s oms om hs h.
                     joint_trace (opt_entry_state_own prog prog' cp es) out.po_unit.cu_context q0 evs qs qlast /\
                     j <= LENGTH evs /\
                     EL j (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h /\
                     request_cut (recorded_outcomes_count obs_pre) s /\ ~in_static_abort_prefix fn s /\
                     (!i stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1.
                        i < j /\ EL i (q0::qs) = JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 ==>
                        lowered_mem_ok eom (w2n s1.vs_initial_fmp) out.po_unit.cu_context fn1 inst1 s1) ==>
                     code_end_offset_ok (\c fn' inst' u. fn' = fn /\ inst' = inst /\ u = s) out.po_unit.cu_context))))
``;

val gaslink_new = ``
∀fin policy tops runtime_bc am tx ret es r es'.
  vyper_call_staging fin policy tops runtime_bc am tx ret es ∧
  s1_request_prefix tops ∧ run_call es = SOME (r,es') ∧
  ¬frame_resource_starved es r es' ⇒
  gas_readings_rel (gas_readings es)
    (λgs.
       ∃rpolicy unit out prog prog' cp fmp vs marks tail.
         gs = gas_explicit marks vs.vs_gas_readings ⧺ tail ∧
         resolve_o1_policy policy = SOME rpolicy ∧
         lower_vyper_runtime_unit tops rpolicy = SOME unit ∧
         o1_pipeline rpolicy unit = SOME out ∧
         codegen_assembly rpolicy out.po_unit = SOME prog ∧
         generate_context_plan out.po_unit.cu_context = SOME cp ∧
         fin rpolicy prog = SOME prog' ∧ runtime_bc = assemble prog' ∧
         fmp_variant_room (SOME fmp) out.po_unit.cu_context
           (opt_entry_state_own prog prog' cp es) ∧ w2n fmp < 2 ** 254 ∧
         unit_alloca_budget unit.cu_context +
         32 * ctx_dload_count unit.cu_context ≤ w2n fmp ∧
         raw_variant fmp vs (opt_entry_state_own prog prog' cp es) ∧
         (∀H'.
            (∃fr. terminates (run_context fr unit.cu_context vs)) ∧
            raw_unit_memory_ok unit.cu_context vs ∧
            ptr_discipline 0 unit.cu_context vs ∧
            taint_within
              (cx_dead H'
                 (initial_evaluation_context am.sources am.layouts
                    (tx with
                     code := (opt_entry_state_own prog prog' cp es).vs_code)
                    NONE)) unit.cu_context vs ∧
            mem_inv dload_offset_ok unit.cu_context vs ∧
            mem_inv dload_headroom_ok unit.cu_context vs ∧
            mem_inv
              (λctx fn inst s.
                 inst_dload_in_section inst s ∧ s.vs_code = vs.vs_code ∧
                 s.vs_data_section = vs.vs_data_section) unit.cu_context vs ⇒
            ctx_sim
              (cx_dead H'
                 (initial_evaluation_context am.sources am.layouts
                    (tx with
                     code := (opt_entry_state_own prog prog' cp es).vs_code)
                    NONE)) unit.cu_context out.po_unit.cu_context vs
              (opt_entry_state_own prog prog' cp es) ∧
            (∀fuel fuel' post tpost.
               run_context fuel unit.cu_context vs = Abort Revert_abort post ∧
               run_context fuel' out.po_unit.cu_context
                 (opt_entry_state_own prog prog' cp es) =
               Abort Revert_abort tpost ⇒
               tpost.vs_returndata = post.vs_returndata) ∧
            ctx_abort_rq
              (cx_dead H'
                 (initial_evaluation_context am.sources am.layouts
                    (tx with
                     code := (opt_entry_state_own prog prog' cp es).vs_code)
                    NONE)) unit.cu_context out.po_unit.cu_context vs
              (opt_entry_state_own prog prog' cp es) ∧
            (fin = asm_opt_finalizer ⇒
             code_end_offset_ok
               (λctx fn inst s.
                  raw_reachable (opt_entry_state_own prog prog' cp es) ctx fn
                    inst s ∧ ¬in_static_abort_prefix fn s)
               out.po_unit.cu_context) ∧
            (o1_lowered_inv out.po_unit.cu_context
               (opt_entry_state_own prog prog' cp es) ∧
             (fin = asm_opt_finalizer ⇒
              code_end_offset_ok
                (raw_reachable (opt_entry_state_own prog prog' cp es))
                out.po_unit.cu_context) ∨
             (∃eom.
                max_live_eom out.po_unit.cu_context = SOME eom ∧
                mem_inv
                  (λctx fn inst s.
                     in_static_abort_prefix fn s ∨
                     lowered_mem_ok eom (w2n s.vs_initial_fmp) ctx fn inst s)
                  out.po_unit.cu_context
                  (opt_entry_state_own prog prog' cp es)) ∧
             ∀fuel.
               terminates (run_context fuel unit.cu_context vs) ⇒
               ∃u. run_context fuel unit.cu_context vs = Abort ExHalt_abort u) ∨
            (∀fuel.
               terminates (run_context fuel unit.cu_context vs) ⇒
               ∃u. run_context fuel unit.cu_context vs = Abort ExHalt_abort u) ∧
            ∃exc rdata lgs. frame_outcome es r es' (SOME exc) rdata lgs) ∧
         source_unit_execution_correct_at marks tops ret am
           (tx with code := (opt_entry_state_own prog prog' cp es).vs_code)
           unit vs ∧
         ∀tail' res am' rqs obs obs_pre rq outcome sfx H.
           call_external_trace (SOME vs.vs_outcomes)
             (gas_explicit marks vs.vs_gas_readings ⧺ tail') am
             (tx with code := (opt_entry_state_own prog prog' cp es).vs_code) =
           (res,am',rqs,obs) ∧ ¬source_exempt tops (res,am',rqs) ∧
           obs = obs_pre ⧺ StorageOutcome rq outcome::sfx ∧
           valid_horizon
             (initial_evaluation_context am.sources am.layouts
                (tx with
                 code := (opt_entry_state_own prog prog' cp es).vs_code) NONE)
             (initial_state am []) H obs_pre ⇒
           (computed_precompile rq ⇒
            outcome.co_accounts = rq.cr_accounts ∧
            outcome.co_tStorage = rq.cr_tStorage) ∧
           (¬computed_precompile rq ⇒
            recorded_outcomes_count obs_pre < LENGTH rqs ∧
            rqs❲recorded_outcomes_count obs_pre❳ = rq ∧
            raw_safe_rq_upto
              (cx_dead H
                 (initial_evaluation_context am.sources am.layouts
                    (tx with
                     code := (opt_entry_state_own prog prog' cp es).vs_code)
                    NONE)) 0 (recorded_outcomes_count obs_pre)
              unit.cu_context vs ∧
            (∃fn inst s fuel s'.
               raw_reachable vs unit.cu_context fn inst s ∧
               inst.inst_opcode ≠ INVOKE ∧
               LENGTH s.vs_requests = recorded_outcomes_count obs_pre ∧
               step_inst fuel unit.cu_context inst s = OK s' ∧
               recorded_outcomes_count obs_pre < LENGTH s'.vs_requests ∧
               request_agree H tx.target rq
                 s'.vs_requests❲recorded_outcomes_count obs_pre❳ ∧
               outcome =
               (if s.vs_outcomes = [] then failed_outcome rq
                else HD s.vs_outcomes) ∧
               ((∃fn' inst' t fuel' t'.
                   raw_reachable (opt_entry_state_own prog prog' cp es)
                     out.po_unit.cu_context fn' inst' t ∧
                   inst'.inst_opcode ≠ INVOKE ∧
                   LENGTH t.vs_requests = recorded_outcomes_count obs_pre ∧
                   step_inst fuel' out.po_unit.cu_context inst' t = OK t' ∧
                   recorded_outcomes_count obs_pre < LENGTH t'.vs_requests ∧
                   request_agree_except
                     (cx_dead H
                        (initial_evaluation_context am.sources am.layouts
                           (tx with
                            code :=
                              (opt_entry_state_own prog prog' cp es).vs_code)
                           NONE))
                     s'.vs_requests❲recorded_outcomes_count obs_pre❳
                     t'.vs_requests❲recorded_outcomes_count obs_pre❳ ∧
                   t.vs_outcomes = s.vs_outcomes) ∨
                recorded_outcomes_count obs_pre < LENGTH (call_requests es) ∧
                request_agree_except
                  (cx_dead H
                     (initial_evaluation_context am.sources am.layouts
                        (tx with
                         code :=
                           (opt_entry_state_own prog prog' cp es).vs_code)
                        NONE))
                  s'.vs_requests❲recorded_outcomes_count obs_pre❳
                  (call_requests es)❲recorded_outcomes_count obs_pre❳ ∧
                s.vs_outcomes ≠ [] ∧
                MEM
                  ((call_requests es)❲recorded_outcomes_count obs_pre❳,
                   HD s.vs_outcomes) (call_trace es))) ∧
            ∃eom.
              max_live_eom out.po_unit.cu_context = SOME eom ∧
              (∀q0 evs qs qlast j stk PG G tn fn inst s oms om hs h.
                 joint_trace (opt_entry_state_own prog prog' cp es)
                   out.po_unit.cu_context q0 evs qs qlast ∧ j ≤ LENGTH evs ∧
                 (q0::qs)❲j❳ = JointConfig stk PG G tn fn inst s oms om hs h ∧
                 request_cut (recorded_outcomes_count obs_pre) s ∧
                 ¬in_static_abort_prefix fn s ∧
                 (∀i stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1.
                    i < j ∧
                    (q0::qs)❲i❳ =
                    JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 ⇒
                    lowered_mem_ok eom (w2n s1.vs_initial_fmp)
                      out.po_unit.cu_context fn1 inst1 s1) ⇒
                 lowered_mem_ok eom (w2n s.vs_initial_fmp)
                   out.po_unit.cu_context fn inst s ∨
                 ∃pad.
                   create_halt_exempt
                     (lowered_mem_fact eom out.po_unit.cu_context) fn
                     (s with
                      <|vs_gas_readings := s.vs_gas_readings ⧺ pad;
                        vs_outcomes :=
                          TAKE
                            (recorded_outcomes_count obs_pre −
                             LENGTH s.vs_requests) s.vs_outcomes|>)) ∧
              ∀q0 evs qs qlast j stk PG G tn fn inst s oms om hs h.
                joint_trace (opt_entry_state_own prog prog' cp es)
                  out.po_unit.cu_context q0 evs qs qlast ∧ j ≤ LENGTH evs ∧
                (q0::qs)❲j❳ = JointConfig stk PG G tn fn inst s oms om hs h ∧
                request_cut (recorded_outcomes_count obs_pre) s ∧
                ¬in_static_abort_prefix fn s ∧
                (∀i stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1.
                   i < j ∧
                   (q0::qs)❲i❳ =
                   JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 ⇒
                   lowered_mem_ok eom (w2n s1.vs_initial_fmp)
                     out.po_unit.cu_context fn1 inst1 s1) ⇒
                code_end_offset_ok
                  (λc fn' inst' u. fn' = fn ∧ inst' = inst ∧ u = s)
                  out.po_unit.cu_context))
``;

fun is_hprime_clause t =
  is_forall t andalso fst (dest_var (fst (dest_forall t))) = "H'";
val () =
  if aconv (map_matching is_hprime_clause (K (the_one "old clause" is_hprime_clause gaslink_signed))
              gaslink_new) gaslink_signed andalso
     not (aconv gaslink_new gaslink_signed)
  then print "h1: ONLY THE WHOLE-RUN CLAUSE MOVES\n" else raise Fail "h1: more than the clause moved";
val () = which "call_guard_gas_link_stmt_def"
  (rhs (concl e2eRequestCutDefsTheory.call_guard_gas_link_stmt_def)) gaslink_signed gaslink_new;
val () = print_text "h1: call_guard_gas_link_stmt_def, new body" gaslink_new;

(* lowering/e2eCorrectnessScript.sml:788-808 at 5b60fa8958. *)
val composition_old = ``
  run_call es = SOME (r,es') /\ ~frame_resource_starved es r es' /\
  external_return_type tops tx.function_name = ret /\
  external_call_result_rel
    (storage_trace_horizon
      (source_storage_trace am tx (MAP SND (call_trace es)) gs))
    tops ret tx (call_external (SOME (MAP SND (call_trace es))) gs am tx)
    (run_context fuel ctx vs) /\
  ctx_sim
    (external_call_dead
      (storage_trace_horizon
        (source_storage_trace am tx (MAP SND (call_trace es)) gs))
      tx (call_external (SOME (MAP SND (call_trace es))) gs am tx))
    ctx ctx' vs vs' /\
  (!n. terminates (run_context n ctx vs) ==>
    ?u. run_context n ctx vs = Abort ExHalt_abort u) /\
  (!n a u. run_context n ctx' vs' = Abort a u ==>
    ?r' es''. run_call es = SOME (r',es'') /\
      (frame_resource_starved es r' es'' \/
       ?exc out lgs. frame_outcome es r' es'' (SOME exc) out lgs)) ==>
  call_result_rel_at gs tops am tx es r es'
``;
val composition_new = ``
∀vs ctx fuel gs am ret tx tops es' r es.
  run_call es = SOME (r,es') ∧ ¬frame_resource_starved es r es' ∧
  external_return_type tops tx.function_name = ret ∧
  external_call_result_rel
    (storage_trace_horizon
       (source_storage_trace am tx (MAP SND (call_trace es)) gs)) tops ret tx
    (call_external (SOME (MAP SND (call_trace es))) gs am tx)
    (run_context fuel ctx vs) ∧
  (∃exc out lgs. frame_outcome es r es' (SOME exc) out lgs) ∧
  (∀n. terminates (run_context n ctx vs) ⇒
       ∃u. run_context n ctx vs = Abort ExHalt_abort u) ⇒
  call_result_rel_at gs tops am tx es r es'
``;

(* lowering/linkedCallHorizonCompositionScript.sml:172-190 at 5b60fa8958. *)
val linked_composition_old = ``
  run_call es = SOME (r,es') /\ ~frame_resource_starved es r es' /\
  external_return_type_mods mods exps tx.function_name = ret /\
  external_call_result_rel_mods
    (storage_trace_horizon (source_storage_trace am tx (MAP SND (call_trace es)) gs))
    mods exps ret tx (call_external (SOME (MAP SND (call_trace es))) gs am tx)
    (run_context fuel ctx vs) /\
  ctx_sim
    (external_call_dead
      (storage_trace_horizon (source_storage_trace am tx (MAP SND (call_trace es)) gs))
      tx (call_external (SOME (MAP SND (call_trace es))) gs am tx))
    ctx ctx' vs vs' /\
  (!n. terminates (run_context n ctx vs) ==>
    ?u. run_context n ctx vs = Abort ExHalt_abort u) /\
  (!n a u. run_context n ctx' vs' = Abort a u ==>
    ?r' es''. run_call es = SOME (r',es'') /\
      (frame_resource_starved es r' es'' \/
       ?exc out lgs. frame_outcome es r' es'' (SOME exc) out lgs)) ==>
  call_result_rel_at_mods gs mods exps am tx es r es'
``;
val linked_composition_new = ``
∀vs ctx fuel gs am ret tx exps mods es' r es.
  run_call es = SOME (r,es') ∧ ¬frame_resource_starved es r es' ∧
  external_return_type_mods mods exps tx.function_name = ret ∧
  external_call_result_rel_mods
    (storage_trace_horizon
       (source_storage_trace am tx (MAP SND (call_trace es)) gs)) mods exps
    ret tx (call_external (SOME (MAP SND (call_trace es))) gs am tx)
    (run_context fuel ctx vs) ∧
  (∃exc out lgs. frame_outcome es r es' (SOME exc) out lgs) ∧
  (∀n. terminates (run_context n ctx vs) ⇒
       ∃u. run_context n ctx vs = Abort ExHalt_abort u) ⇒
  call_result_rel_at_mods gs mods exps am tx es r es'
``;

(* Old hypotheses less ctx_sim and the compiled-abort one, plus the frame
   failure in their place, are the new hypotheses; the conclusion is kept. *)
fun only_hyps_move label old new = let
  val (oh, oc) = dest_imp (body old)
  val (nh, nc) = dest_imp (body new)
  fun is_sim h = same_const ``ctx_sim`` (fst (strip_comb h))
  fun is_abort h = is_forall h andalso length (fst (strip_forall h)) = 3
  val frame = ``?exc out lgs. frame_outcome es r es' (SOME exc) out lgs``
  val kept = filter (fn h => not (is_sim h orelse is_abort h)) (strip_conj oh)
  val expect = List.take (kept, 4) @ [frame] @ List.drop (kept, 4)
in
  if aconv oc nc andalso length kept + 2 = length (strip_conj oh) andalso
     ListPair.allEq (uncurry aconv) (expect, strip_conj nh)
  then print (label ^ ": ONLY THE TWO HYPOTHESES MOVE\n")
  else raise Fail (label ^ ": more than the two hypotheses moved")
end;
val () = only_hyps_move "h2" composition_old composition_new;
val () = only_hyps_move "h3" linked_composition_old linked_composition_new;
val () = which "call_at_horizon_static_abort_composition"
  (concl e2eCorrectnessTheory.call_at_horizon_static_abort_composition)
  composition_old composition_new;
val () = which "linked_call_at_horizon_static_abort_composition"
  (concl linkedCallHorizonCompositionTheory.linked_call_at_horizon_static_abort_composition)
  linked_composition_old linked_composition_new;
val () = print_text "h2: call_at_horizon_static_abort_composition, NEW" composition_new;
val () = print_text "h3: linked_call_at_horizon_static_abort_composition, NEW" linked_composition_new;
