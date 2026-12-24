(*
 * Scratch, statements only: suppliers for premises of o2LoweredRowScratch.
 * A Theorem whose proof is `cheat` is a statement, not a result.  Positions
 * count from 1, as there: position p takes form (p - 1) to form p by
 * EL (p - 1) o2_fn_passes, and form 56 is FmpPrune's output.
 *)
Theory o2LoweredRowSuppliersScratch
Ancestors
  o2LoweredRowScratch o1PassContract venomPassSchedule venomInst
  o2DynRootsDefs dftGasFromListTraceDefs gasEvents contextCodegenRel
  o2RunKeepBoundary venomState list

(* Reader: fmp_stretch_root_all_at_56, its premise on g's static end.
   Supplier: fn_pass_step has fn_pass_effects_hold, and every pass at 39 to 56
   is FSLE_Preserve (fn_pass_static_layout_effect_def), so each step keeps
   fn_eom by fn_static_layout_effect_holds_def.  The same argument, on a whole
   context, is inside ctx_pass_stage_max_live_eom (o1ComposeSupport).  The
   premise is the step clause of the stretch, at g and after p only. *)
Theorem stretch_fn_eom_56:
  38 <= p /\ p <= 56 /\
  (!q. p < q /\ q <= 56 ==>
     ?observed sp out.
       fn_pass_step rpolicy (EL (q - 1) o2_fn_passes) observed sp
         ((form : num -> string -> ir_function) (q - 1) g) out /\
       out.fpo_function = form q g) ==>
  (form p g).fn_eom = (form 56 g).fn_eom
Proof
  cheat
QED

(* Reader: le_sites_replay, whose dyn_sep and le_static_access_ok ask
   mem_check_exempt on both reading variants.  The other half of
   mem_check_exempt is decode_read_at_gas_readings (decodeAbortProps), whose
   form this copies. *)
Theorem in_revert_forward_gas_readings:
  in_revert_forward fn (s with vs_gas_readings := gs) <=> in_revert_forward fn s
Proof
  cheat
QED

(* ===== Positions 45, 50 and 55, RemoveUnused, per visit ===== *)

(* The antecedents are the terms of ru_access_pairing itself. *)
val ru_premises = #1 (dest_imp (concl ru_access_pairing));

val removed_by = ``
  \e:string # num.
     FST e = f.fn_name /\ ~?i. MEM i (fn_insts f') /\ i.inst_id = SND e``;

val target_visit = ``
  MEM (e,f',i,u) (frame_visits []
    (trace_function fuel' X' f' (s with vs_gas_readings := rs))) /\
  (ok : venom_state -> bool) u``;

(* The two visits are at the same instruction.  The source state has read
   pre, the target state the events of pre that are kept. *)
val paired_visit = ``
  MEM (d,f,i,v) (frame_visits [] (trace_function fuel X f s)) /\
  keep2_state_agrees f f' v u /\
  (?k. LENGTH pre <= LENGTH (gas_events_blocks k X f s) /\
       TAKE (LENGTH pre) (gas_events_blocks k X f s) = pre) /\
  v.vs_gas_readings = DROP (LENGTH pre) s.vs_gas_readings /\
  u.vs_gas_readings = DROP (LENGTH (FILTER (\e. ~^removed_by e) pre)) rs``;

(* Reader: ru_access_pairing, with ru_exempt_kept below, keep2_state_agrees
   and the suffix arithmetic (gas_event_pad_append, gas_event_pad_kept_prefix,
   frag_replay_count).
   In the tree already, for one frame f in X against f' in X':
   - keep2_state_agrees and the filtered events, for a run, a block and a
     step: ru45_run, ru45_block, ru45_kept_step.  They ask the padding of all
     events of that run, block or step.
   - the same events of a callee from two agreeing states:
     keep2_invoke_events.
   On whole contexts only: ru_keep_pullback_cases (the state agreement) and
   ru_keep_event_prefix (the filtered events).
   New: the statement at one visit inside the run, the padding only up to a
   state in ok, the prefix pre, and the callee's events after pre. *)
Theorem ru_visit_pullback:
  ^ru_premises ==>
  !fuel' e i u.
    ^target_visit /\ (inst_mem_ranges i u <> [] \/ i.inst_opcode = INVOKE) ==>
    ?fuel d v pre.
      ^paired_visit /\
      (i.inst_opcode = INVOKE ==>
       !nm ops args h cs.
         decode_invoke i = SOME (nm,ops) /\ eval_operands ops v = SOME args /\
         lookup_function nm X.ctx_functions = SOME h /\
         setup_callee h args v = SOME cs ==>
         !k n. n <= LENGTH (gas_events_blocks k X h cs) ==>
           ?l. LENGTH pre + n <= LENGTH (gas_events_blocks l X f s) /\
               TAKE (LENGTH pre + n) (gas_events_blocks l X f s) =
                 pre ++ TAKE n (gas_events_blocks k X h cs))
Proof
  cheat
QED

(* Reader: the guarded exemption clause of ru_access_pairing, at the visit
   ru_visit_pullback gives.  Supplier: NONE.  A named admitted text: nobody
   proves toward it. *)
Theorem ru_exempt_kept:
  ^ru_premises ==>
  !fuel' e i u fuel d v pre.
    ^target_visit /\ ^paired_visit ==>
    inst_mem_ranges i u <> [] /\ ~mem_check_exempt f' i u ==>
    ~mem_check_exempt f i v
Proof
  cheat
QED
