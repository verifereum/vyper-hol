(*
 * Scratch statements: the two parts of ru_tail_stage (o2TailStagesScratch),
 * RemoveUnusedVariables at position 57 of the O2 walk, form 56 to form 57.
 * Both take ru_tail_stage's premises as they stand.
 *)
Theory o2RuTailLeavesScratch
Ancestors
  o2PrefixStageFold midRu45Steps o1ScheduleDecompHelpers o2MiddleStretchDefs
  removeUnusedProofs removeUnusedCorrectnessProofs o2RunRemoveUnusedKeepGas
  ctxLookupAgreeHelpers o2FnRowCheck o2PassContract o1PassContract gasEventPadding gasEvents
  venomPassSchedule venomPipelineRunner venomExecSemantics venomWf venomInst
  venomState unitMemInv dftRunRel passSimulationDefs list

(* A GAS event of C whose instruction C' no longer has. *)
val removed = ``\e. ~?fn i. MEM fn C'.ctx_functions /\ fn.fn_name = FST e /\
                            MEM i (fn_insts fn) /\ i.inst_id = SND e``;

val premises = ``
  ctx_pass_stage rpolicy (CFP_Simple VP_RemoveUnusedVariables) view C C' /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_no_djmp 56) C.ctx_functions /\
  dead_wf D /\ o1_run_state_ok vs /\ gas_variant vs w /\
  (!name fn lbl fuel.
     C.ctx_entry = SOME name /\ lookup_function name C.ctx_functions = SOME fn /\
     fn_entry_label fn = SOME lbl ==>
     gas_event_pad ^removed
       (gas_events_blocks fuel C fn
          (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>))
       vs.vs_gas_readings w.vs_gas_readings)``;

(* The runs.  Reads ru_keep_sim_padding, for the variant that keeps ALLOCA.
   C' is that variant's context by ru45_actual_pass at each function, row 56
   having no ALLOCA; the padding is the variant's by o2_ru_deleted_bridge,
   widened to this position. *)
Theorem ru_tail_sim_revert:
  ^premises ==>
  ctx_sim_fuel I D C C' vs w /\
  !fuel u. run_context fuel C vs = Abort Revert_abort u ==>
    ?u'. run_context (I fuel) C' w = Abort Revert_abort u' /\
         u'.vs_returndata = u.vs_returndata
Proof
  strip_tac >>
  `EVERY (o2_fn_row 56) C.ctx_functions` by fs[EVERY_MEM,o2_fn_row_no_djmp_def] >>
  `EVERY wf_ssa C.ctx_functions /\
   EVERY (\f. EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts f)) C.ctx_functions` by
    (fs[o2_fn_row_def, EVERY_MEM] >> metis_tac[]) >>
  `C' = remove_unused_context_with remove_unused_keep_alloca_op C` by
    (fs[ctx_pass_stage_def, remove_unused_context_with_def, venom_context_component_equality,
        LIST_REL_EL_EQN] >> irule LIST_EQ >> simp[EL_MAP] >> rpt strip_tac >>
     rename1 `n < LENGTH C'.ctx_functions` >>
     `n < LENGTH C.ctx_functions` by metis_tac[] >> first_x_assum drule >> strip_tac >>
     drule ru45_actual_pass >> fs[EVERY_EL]) >>
  `!f. MEM f C.ctx_functions ==> THE (lookup_function f.fn_name C.ctx_functions) = f` by
    (`ALL_DISTINCT (MAP (\f. f.fn_name) C.ctx_functions)` by
       fs[o1_ctx_shape_at_def, ctx_wf_def, ctx_distinct_fn_names_def, ctx_fn_names_def] >>
     rpt strip_tac >> `lookup_function f.fn_name C.ctx_functions = SOME f` by
       simp[lookup_function_member_iff] >> simp[]) >>
  qabbrev_tac `form = \j g. if j = 57:num then
    remove_unused_function_with remove_unused_keep_alloca_op (THE (lookup_function g C.ctx_functions))
    else THE (lookup_function g C.ctx_functions)` >>
  `all_at C form 56 = C /\ all_at C form 57 = C'` by
    (qpat_assum `C' = remove_unused_context_with _ C` SUBST1_TAC >>
     simp[all_at_def, remove_unused_context_with_def, venom_context_component_equality,
          LIST_EQ_REWRITE, EL_MAP, Abbr `form`] >> rpt strip_tac >> metis_tac[EL_MEM]) >>
  `!j g. (j = 56 \/ j = 57) /\ MEM g (ctx_fn_names C) ==> (form j g).fn_name = g` by
    (simp[ctx_fn_names_def, MEM_MAP, Abbr `form`, ru_function_fn_name] >>
     rpt strip_tac >> gvs[ru_function_fn_name]) >>
  mp_tac (Q.INST [`Ck` |-> `C'`, `C` |-> `C`, `C'` |-> `C'`, `vs` |-> `vs`,
    `vs'` |-> `w`, `D` |-> `D`, `view` |-> `view`, `rpolicy` |-> `rpolicy`] ru_keep_sim_padding) >>
  REWRITE_TAC [combinTheory.I_THM] >> disch_then match_mp_tac >>
  simp[ETA_THM] >> rpt gen_tac >> strip_tac >>
  qabbrev_tac `es = gas_events_blocks fuel C fn
    (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)` >>
  `!e. MEM e es ==>
    ((\ev. ?f i. lookup_function (FST ev) C.ctx_functions = SOME f /\
            MEM i (fn_insts f) /\ i.inst_id = SND ev /\ keep_deleted C' f i) e <=>
      ^removed e)` by
    (rpt strip_tac >>
     mp_tac (Q.INST [`k` |-> `57`, `C` |-> `C`, `form` |-> `form`, `view` |-> `view`,
       `rpolicy` |-> `rpolicy`, `e` |-> `e`, `vs` |-> `vs`, `fuel` |-> `fuel`,
       `name` |-> `name`, `lbl` |-> `lbl`, `fn` |-> `fn`] o2_ru_deleted_bridge) >>
     `EL 56 o2_fn_passes = CFP_Simple VP_RemoveUnusedVariables` by EVAL_TAC >>
     impl_tac >- (simp[Abbr `es`] >> metis_tac[]) >>
     qpat_assum `C' = remove_unused_context_with _ C` (fn th =>
       simp_tac std_ss [GSYM th, ASSUME ``all_at C form 56 = C``]) >>
     `!f. MEM f C'.ctx_functions ==> form 57 f.fn_name = f` by
       (simp[remove_unused_context_with_def,MEM_MAP,Abbr `form`] >>
        rpt strip_tac >> gvs[ru_function_fn_name]) >>
     `!f. lookup_function (FST e) C.ctx_functions = SOME f ==> MEM (FST e) (ctx_fn_names C)` by
       (simp[ctx_fn_names_def,MEM_MAP] >> metis_tac[lookup_function_MEM,lookup_function_selected_name]) >>
     disch_then (fn th => REWRITE_TAC [th]) >>
     `fn.fn_name = name` by metis_tac[lookup_function_selected_name] >>
     `MEM (FST e) (ctx_fn_names C)` by
       (mp_tac (Q.SPECL [`fuel`, `C`, `fn`,
          `vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>`]
          (CONJUNCT2 (CONJUNCT2 o2_prefix_gas_event_origin))) >>
        simp[EVERY_MEM] >> disch_then (qspec_then `e` mp_tac) >>
        impl_tac >- simp[Abbr `es`] >> metis_tac[]) >>
     `MEM (form 57 (FST e)) C'.ctx_functions` by
       (qpat_assum `all_at C form 57 = C'` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
        qpat_x_assum `MEM (FST e) (ctx_fn_names C)` mp_tac >>
        simp_tac (srw_ss()) [ctx_fn_names_def,all_at_def,MEM_MAP] >> metis_tac[]) >>
     metis_tac[]) >>
  qpat_assum `C' = remove_unused_context_with _ C` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
  drule gas_event_pad_cong >> disch_then (qspecl_then [`vs.vs_gas_readings`,`w.vs_gas_readings`] SUBST1_TAC) >>
  simp[Abbr `es`] >> first_x_assum irule >> simp[]
QED

(* The memory row, as ru_tail_stage asks it. *)
Theorem ru_tail_lowered_inv:
  ^premises ==>
  ctx_labels_bound C vs.vs_labels /\ o1_lowered_inv C vs ==>
  o1_lowered_inv C' w
Proof
  cheat
QED
