(*
 * Scratch statements closing the O2 gas stages at context level: the
 * live-memory end from 37 to 56 and the chain from the walk input
 * to position 56.  Both are placeholders (`cheat`).
 *)
Theory o2GasChain
Ancestors
  o2PrefixStageFold o2StretchStageFold o2FmpLoweringHandoffDefs
  o2MiddleStretchDefs gasEventPadding gasEvents o1PassContract
  o2MemMergeDloadAbsenceTrial o2FnRowCheck o2ScfgDjumpInvariantDefs
  venomPassSchedule venomInst venomExecSemantics words rich_list list
  codegenO2Vars[qualified,ignore_grammar] codegenSymO2Rel[qualified,ignore_grammar]
  contextRawReachable[qualified,ignore_grammar] memSafeRun[qualified,ignore_grammar]

(* The live-memory end is the same at 37 and 56: FmpLowering and every
   stretch pass keep each function's fn_eom.  The steps are the schedule's
   (o2_chain_form), as in stretch_max_live_eom. *)
Theorem o2_max_live_eom_37_56:
  (!p g. 38 <= p /\ p <= 56 /\ MEM g (ctx_fn_names C) ==>
     ?observed sp out.
       fn_pass_step rpolicy (EL (p - 1) o2_fn_passes) observed sp
         (form (p - 1) g) out /\
       out.fpo_function = form p g) ==>
  max_live_eom (all_at C form 56) = max_live_eom (all_at C form 37)
Proof
  cheat
QED

(* No DLOAD at 42, MemMerge's input, from code facts alone: the row at 30,
   the stages to 37 and the stretch's steps to 42.
   Supplier: o2_no_dload_memmerge_input (o2MemMergeDloadAbsenceTrial), at f = form 30 g and target = form 42 g.  It counts positions
   the same way: its twelve steps are EL 30 to EL 41 of o2_fn_passes, and
   form 42 is what step 41 returns.  It speaks of one function's fn_steps, so
   what is left here is to chain the stages into them. *)
Theorem o2_no_dload_form_42:
  (!k. 30 <= k /\ k < 37 ==>
     ?view. ctx_pass_stage rpolicy (EL k o2_fn_passes) view
              (all_at C form k) (all_at C form (SUC k))) /\
  EVERY (o2_fn_row_djmp_inv 30) (all_at C form 30).ctx_functions /\
  (!p g. 38 <= p /\ p <= 42 /\ MEM g (ctx_fn_names C) ==>
     ?observed sp out.
       fn_pass_step rpolicy (EL (p - 1) o2_fn_passes) observed sp
         (form (p - 1) g) out /\
       out.fpo_function = form p g) ==>
  !g. MEM g (ctx_fn_names C) ==>
      EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES)
        (fn_insts (form 42 g))
Proof
  strip_tac >> gen_tac >> strip_tac >>
  `?j. j < LENGTH C.ctx_functions /\
       g = (EL j C.ctx_functions).fn_name` by
    metis_tac[ctx_fn_names_def, MEM_MAP, MEM_EL] >>
  `o2_fn_row 30 (form 30 g)` by
    (qpat_x_assum `EVERY (o2_fn_row_djmp_inv 30) _` mp_tac >>
     simp[all_at_def, EVERY_EL, EL_MAP] >>
     disch_then (qspec_then `j` mp_tac) >> simp[o2_fn_row_djmp_inv_def]) >>
  `!k. 30 <= k /\ k < 42 ==>
       ?seen s out. fn_pass_step rpolicy (EL k o2_fn_passes) seen s (form k g) out /\
                    out.fpo_function = form (SUC k) g` by
    (gen_tac >> strip_tac >> Cases_on `k < 37`
     >- (qpat_x_assum `!i. _ ==> ?view. ctx_pass_stage _ _ view _ _`
           (qspec_then `k` mp_tac) >> simp[] >>
         simp[ctx_pass_stage_def, all_at_def, LIST_REL_EL_EQN, EL_MAP] >>
         strip_tac >> first_x_assum (qspec_then `j` mp_tac) >>
         simp[] >> metis_tac[]) >>
     qpat_x_assum `!p g. _ ==> ?seen s out. fn_pass_step _ _ seen s _ out /\ _`
       (qspecl_then [`SUC k`, `g`] mp_tac) >>
     impl_tac >- (simp[] >> decide_tac) >> simp[]) >>
  `LENGTH o2_fn_passes = 60` by EVAL_TAC >>
  `!n k. 30 <= k /\ k + n <= 42 ==>
         fn_steps rpolicy (TAKE n (DROP k o2_fn_passes))
           (form k g) (form (k + n) g)` by
    (Induct >- simp[fn_steps_def] >>
     gen_tac >> strip_tac >>
     `DROP k o2_fn_passes = EL k o2_fn_passes :: DROP (SUC k) o2_fn_passes` by
       (irule DROP_CONS_EL >> decide_tac) >>
     simp[fn_steps_def] >>
     `30 <= SUC k /\ SUC k + n <= 42 /\ k < 42 /\
      SUC k + n = k + SUC n` by decide_tac >>
     metis_tac[]) >>
  qpat_x_assum `!n k. _ ==> fn_steps _ _ _ _`
    (qspecl_then [`12`, `30`] mp_tac) >> simp[] >>
  metis_tac[o2_no_dload_memmerge_input]
QED

val prefix_hyps =
  fst (dest_imp (concl o2PrefixStageFoldTheory.o2_prefix_stage));
(* The row at 38 is state-free; it follows under D from the prefix invariant at 36 and o2_late_ptr_row_entry.
   No DLOAD at 42 follows by o2_no_dload_form_42 above, from
   the stages 30 to 36 and the row at 30 of prefix_hyps and the stretch's steps. *)
val given_by_prefix =
  [``o2_late_ptr_row (all_at C form 38)``,
   ``!g. MEM g (ctx_fn_names C) ==>
         EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES)
           (fn_insts (form 42 g))``];
val stretch_hyps =
  list_mk_conj (filter (fn t => not (exists (aconv t) given_by_prefix))
    (strip_conj (fst (dest_imp (concl o2StretchStageFoldTheory.o2_stretch_stage)))));

(* Main's stage form from the walk input to position 56.  No consumer is
   stated yet: the stages at 57 to 60 will take an input row at 56, and
   whether the top needs exact events on normal exits is open, so the
   chain carries neither.  One source state serves every D: the driver's
   context stage needs that.  The entry label at 56 is owed by the walk's
   row step at 56.  The last conclusion is the bound on label pointers at 56,
   born at LowerDload; the no-label-pointer facts are asked at its input, 26,
   as the two copy forwarding passes before it have no text that carries
   them. *)
Theorem o2_gas_chain:
  ^prefix_hyps /\ ^stretch_hyps /\
  (!name. C.ctx_entry = SOME name ==> ?lbl. fn_entry_label (form 56 name) = SOME lbl) ==>
  !w. o1_run_state_ok w /\
      (!k. k <= 37 ==> ctx_labels_bound (all_at C form k) w.vs_labels) /\
      "code_end" IN FDOM w.vs_labels /\
      (!ds. MEM ds sections ==> ds.ds_label IN FDOM w.vs_labels) /\
      (!fn i l. MEM fn (all_at C form 28).ctx_functions /\ MEM i (fn_insts fn) /\
         MEM (Label l) (inst_value_operands i) ==> IS_SOME (FLOOKUP w.vs_labels l)) /\
      LENGTH w.vs_call_ctx.cc_calldata < dimword (:256) ==>
      ?vs.
        fmp_variant (SOME fmp) vs w /\
        (!D.
         dead_wf D /\ src_inv_of F o2_ptr_ok D (all_at C form 0) vs /\
         (!k. MEM k [16; 25] ==>
            (!stk PG G tn fn inst u.
               frame_reachable_while F (\G tn fn inst u. T) vs (all_at C form k)
                 stk PG G tn fn inst u /\
               fn_entry_state fn u ==> le_sites_ok (all_at C form k) fn u) /\
            o2_stale_run_ok (all_at C form k) vs) /\
         fmp_variant_room (SOME fmp) (all_at C form 56) w ==>
         ctx_sim_fuel I D (all_at C form 0) (all_at C form 56) vs w /\
         (!fuel u.
            run_context fuel (all_at C form 0) vs = Abort Revert_abort u ==>
            ?u'. run_context fuel (all_at C form 56) w = Abort Revert_abort u' /\
                 u'.vs_returndata = u.vs_returndata) /\
         (!name fn lbl fuel.
            (all_at C form 0).ctx_entry = SOME name /\
            lookup_function name (all_at C form 0).ctx_functions = SOME fn /\
            fn_entry_label fn = SOME lbl ==>
            gas_event_pad
              (\e. ?p. MEM p [28; 33; 36; 45; 50; 55] /\
                       ~?i. MEM i (fn_insts (form p (FST e))) /\ i.inst_id = SND e)
              (gas_events_blocks fuel (all_at C form 0) fn
                 (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>))
              vs.vs_gas_readings w.vs_gas_readings) /\
         (!name fn fn' lbl lbl' fuel.
            (all_at C form 0).ctx_entry = SOME name /\
            lookup_function name (all_at C form 0).ctx_functions = SOME fn /\
            fn_entry_label fn = SOME lbl /\
            lookup_function name (all_at C form 56).ctx_functions = SOME fn' /\
            fn_entry_label fn' = SOME lbl' ==>
            ?fuel' extra.
              gas_events_blocks fuel' (all_at C form 56) fn'
                (w with <|vs_prev_bb := NONE; vs_current_bb := lbl'; vs_inst_idx := 0|>) =
              FILTER
                (\e. ~?p. MEM p [28; 33; 36; 45; 50; 55] /\
                          ~?i. MEM i (fn_insts (form p (FST e))) /\ i.inst_id = SND e)
                (gas_events_blocks fuel (all_at C form 0) fn
                   (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)) ++
              extra) /\
         (mem_inv (\ctx fn inst s. memSafeRun$inst_dload_in_section inst s /\
            s.vs_code = vs.vs_code /\
            s.vs_data_section = vs.vs_data_section) (all_at C form 0) vs /\
          LENGTH w.vs_data_section < dimword (:256) DIV 2 /\
          codegenSymO2Rel$label_flow_own_ok_at ShapeO2 (all_at C form 26) /\
          (!fn l z x. MEM fn (all_at C form 26).ctx_functions ==>
             ~codegenO2Vars$data_ptr_var fn l z x) ==>
          codegenSymO2Rel$code_end_offset_ok_at ShapeO2
            (contextRawReachable$raw_reachable w) (all_at C form 56)))
Proof
  cheat
QED
