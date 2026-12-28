(*
 * Scratch statements: the source clauses before the inliner with the callee's
 * starting taint at F, and the premises of the O2 gas producer as far as the
 * lowered memory fact.  Every Theorem here is a statement only, its proof is
 * `cheat`.
 *
 * O1's producer, focus_producer_finalizer_static_own, asks o1_safe_upto of
 * the source for each readings list and nothing of the lowered code.  Its
 * stage text, focus_source_stages_cut_for, concludes the lowered memory fact
 * before the cut at DFT's input.  DFT's input is position 58 here.
 *)
Theory o2GasProducerScratch
Ancestors
  o2GasTopConsumerScratch o2GasCutRowsScratch o2GasChain
  o2ScheduleDecomp o2UnitShapeDefs unitShapeDefs unitMemInv unitTransformDefs
  o1SafeUpto o1PassContract o1PassLift o2PassContract o2FnRowCheck o2PolicySpec
  o2DataLayout o2CompileEntry o2MiddleStretchDefs
  functionInlinerContract gasEventPadding gasEvents contextRawReachable
  ptrDiscipline decodeStopReach frameExecutionHistory lowerDloadDefs
  memSafeRun codegenSymO2Rel
  stackPlanGen fcgDefs irSupply venomPassSchedule venomCompilerTypes venomPipelineDriver
  venomPipelineRunner venomWf venomExecSemantics venomInst venomState
  frameJointTransition frameJointTrace contextCodegenRel
  codegenEntryRel codegenLabelDisciplined codegenSymO2Mode codegen
  asmOptimizer
  o2IdleFwdDriver[qualified,ignore_grammar]
  o2ScheduleSupplyScratch[qualified,ignore_grammar]
  loweringBudgetAccountCodes[qualified,ignore_grammar]
  exprSimHypsDefs[qualified,ignore_grammar]
  compileUnit[qualified,ignore_grammar]
  vyperTypeContract[qualified,ignore_grammar] rich_list list

fun entry s l =
  ``^s with <|vs_prev_bb := NONE; vs_current_bb := ^l; vs_inst_idx := 0|>``;

fun events fuel ctx func s l = ``gas_events_blocks ^fuel ^ctx ^func ^(entry s l)``;

(* The source's clauses before its n-th reading.  At F the pointer and taint
   clauses are o1_safe_upto's own, so what is left beside it is the two
   memory clauses of inliner_o2_input_memory_ok_at F. *)
val source_clauses = ``
  dead_wf D /\ o1_safe_upto D lo n unit.cu_context vs /\
  (!stk PG G tn fn inst s.
     frame_reachable_while F (\G tn fn inst s. ~cut_safe_decode_stop G tn fn s)
       vs unit.cu_context stk PG G tn fn inst s /\ gas_cut n vs s ==>
     (ptr_state_ok lo G tn fn inst s \/ cut_safe_decode_stop G tn fn s) /\
     allocas_from lo s /\
     (ctx_has_dalloca unit.cu_context ==> allocas_below_fmp s)) /\
  (!fn inst s.
     raw_reachable vs unit.cu_context fn inst s /\ gas_cut n vs s ==>
     inst_mem_below_frontiers inst s \/ in_revert_forward fn s \/
     cut_safe_decode_read_at fn inst s)``;

val pre_walk = ``
  (if deploy then compileUnit$lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else compileUnit$lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
  vyperTypeContract$check_contract deploy layouts addr mods = SOME art /\
  vyperTypeContract$exports_ok layouts addr mods exps /\ unit_wf unit /\
  run_pipeline_stages rp o2_pipeline_spec.ps_pre_walk_stages unit
    (init_ir_supply unit) = SOME (pre,supply) /\
  reachable_fcg_acyclic pre.cu_context (fcg_analyze pre.cu_context) /\
  walk = (prune_unit_fcg_unreachable pre
            (fcg_analyze pre.cu_context)).cu_context /\
  (!fn. MEM fn unit.cu_context.ctx_functions ==>
        LENGTH (fn_insts fn) < dimword (:256)) /\
  unit.cu_context.ctx_entry = SOME name /\
  lookup_function name unit.cu_context.ctx_functions = SOME entryfn /\
  fn_entry_label entryfn = SOME lbl``;

(* The room rows of o2_pre_walk_upto. *)
val inliner_room =
  let
    val body = snd (strip_forall (snd (dest_exists
                 (snd (dest_imp (concl o2_pre_walk_upto))))))
    fun of_room h = not (free_in ``unit:compilation_unit`` h) andalso
                    free_in ``pre:compilation_unit`` h
  in list_mk_conj (filter of_room (strip_conj (fst (dest_imp body)))) end;

(* o2_pre_walk_upto with the callee's starting taint at F in the source's
   clauses, as every reader of its conclusion has it. *)
Theorem o2_pre_walk_upto_F:
  ^pre_walk ==>
  ?origin:string # num -> string # num.
    !D lo n vs fuel.
      o1_run_state_ok vs /\ ^inliner_room /\ ^source_clauses /\
      n <= LENGTH ^(events ``fuel:num`` ``unit.cu_context`` ``entryfn:ir_function``
                      ``vs:venom_state`` ``lbl:string``) ==>
      o2_safe_cut D lo n walk vs /\
      ?fuel' fn' lbl'.
        walk.ctx_entry = SOME name /\
        lookup_function name walk.ctx_functions = SOME fn' /\
        fn_entry_label fn' = SOME lbl' /\
        n <= LENGTH ^(events ``fuel':num`` ``walk:venom_context`` ``fn':ir_function``
                        ``vs:venom_state`` ``lbl':string``) /\
        MAP origin
          (TAKE n ^(events ``fuel':num`` ``walk:venom_context`` ``fn':ir_function``
                      ``vs:venom_state`` ``lbl':string``)) =
        TAKE n ^(events ``fuel:num`` ``unit.cu_context`` ``entryfn:ir_function``
                   ``vs:venom_state`` ``lbl:string``)
Proof
  cheat
QED

(* ===== The lowered memory fact over 57 and 58 ===== *)

(* post_fmp_stages_cut_lowered_memory at O2.  RemoveUnused at 57 deletes GAS,
   so the readings list and the index change once more.  v's list is the one
   at 56 and w's the one from 57 on. *)
Theorem o2_post_prune_cut_lowered_memory:
  ctx_pass_stage rpolicy (CFP_Simple VP_RemoveUnusedVariables) view56 C56 C57 /\
  ctx_pass_stage rpolicy (CFP_Simple VP_SingleUseExpansion) view57 C57 C58 /\
  o1_ctx_shape_at ShapeO2 C56 /\ o1_ctx_shape_at ShapeO2 C57 /\
  EVERY (o2_fn_row_djmp_inv 56) C56.ctx_functions /\
  EVERY (o2_fn_row_djmp_inv 57) C57.ctx_functions /\
  o1_run_state_ok v /\ gas_variant v w /\ ctx_labels_bound C56 v.vs_labels /\
  C56.ctx_entry = SOME name /\
  lookup_function name C56.ctx_functions = SOME fn /\
  fn_entry_label fn = SOME lbl /\
  es = TAKE k ^(events ``fuel:num`` ``C56:venom_context`` ``fn:ir_function``
                  ``v:venom_state`` ``lbl:string``) /\
  k = LENGTH es /\
  del = (\e:string # num.
           ~?fn i. lookup_function (FST e) C57.ctx_functions = SOME fn /\
                   MEM i (fn_insts fn) /\ i.inst_id = SND e) /\
  gas_event_pad del es v.vs_gas_readings w.vs_gas_readings /\
  j = LENGTH (FILTER (\e. ~del e) es) /\ j <= LENGTH w.vs_gas_readings /\
  mem_inv (\ctx fn inst s. gas_cut k v s ==> lowered_mem_fact eom ctx fn inst s) C56 v ==>
  mem_inv (\ctx fn inst s. gas_cut j w s ==> lowered_mem_fact eom ctx fn inst s) C58 w /\
  ?fuel' fn' lbl' extra.
    C58.ctx_entry = SOME name /\
    lookup_function name C58.ctx_functions = SOME fn' /\
    fn_entry_label fn' = SOME lbl' /\
    ^(events ``fuel':num`` ``C58:venom_context`` ``fn':ir_function``
        ``w:venom_state`` ``lbl':string``) =
    FILTER (\e. ~del e) es ++ extra
Proof
  cheat
QED

(* ===== The producer ===== *)

val source = ``vs0 with <|vs_gas_readings := gs; vs_fmp := fmp; vs_initial_fmp := fmp|>``;
val cut = ``MIN (LENGTH (markf (gs:bytes32 list) : 'm list)) (LENGTH gs)``;

fun at_source tm =
  subst [``vs:venom_state`` |-> source, ``n:num`` |-> cut] tm;

val source_run =
  events ``f:num`` ``unit.cu_context`` ``entryfn:ir_function`` source ``lbl:string``;

val walk_run =
  events ``walkfuel:num`` ``walk:venom_context`` ``walkfn:ir_function`` source
    ``walklbl:string``;

(* The producer's premises on the source, one for each readings list: safety,
   the DLOADs inside the data section, and the marked events, all before the
   cut.  No premise speaks of the lowered code.  Giver of the DLOAD clause, for
   the runtime unit: linked_runtime_certificate_raw_entry_boundary
   (linkedRuntimeCertificateFocus). *)
val producer_source = ``
  !gs. ?D f extra.
    ^(at_source source_clauses) /\
    (!fn inst s.
       raw_reachable ^source unit.cu_context fn inst s /\
       gas_cut ^cut ^source s ==> inst_dload_in_section inst s) /\
    MAP project ^source_run = markf gs ++ extra``;

val deleted = ``\e:string # num. ?p. MEM p [28; 33; 36; 45; 50; 55; 57] /\
  ~?fn i. lookup_function (FST e) (stage p).ctx_functions = SOME fn /\
          MEM i (fn_insts fn) /\ i.inst_id = SND e``;

val target = ``vs0 with vs_gas_readings :=
  MAP SND (FILTER (\(e,w). ~(^deleted) e) (ZIP (es, TAKE (LENGTH es) gs))) ++ tail``;

val target_cut = ``LENGTH (FILTER (\e. ~(^deleted) e) es)``;

(* The shape, the row, the names and the data references of every stage, as
   o2_walk_stages_idle_fwd concludes them of the family it picks, at the
   walk's input unit.  The family is this text's own stage; relss are its
   relabels.  Label binding at a stage follows by o2_stage_labels_bound. *)
val stage_rows =
  let
    val body = o2IdleFwdDriverTheory.o2_walk_stages_idle_fwd |> SPEC_ALL
      |> Q.INST [`u` |-> `prune_unit_fcg_unreachable pre
                            (fcg_analyze pre.cu_context)`]
      |> concl |> dest_imp |> snd |> strip_conj |> last |> strip_exists |> snd
    val rows = filter (can (find_term (same_const ``unit_data_refs_ok``)))
      (strip_conj body)
    val _ = length rows = 1 orelse raise Fail "one row clause expected"
  in ``?relss. ^(hd rows)`` end;

(* O1's focus_source_stages_cut_for for every readings list, under the
   producer's premises.  es are the walk's first events and origin names each
   one's source event.  The lowered memory fact is concluded before the cut at
   position 58, DFT's input: codegen's input, 60, is reached from there by
   DFT and CFGNormalization, as stage 9 is from stage 7 at O1.
   The entry relation is O1's, label map included.  It gives vs0 the label
   "code_end", which o2_gas_chain_upto asks for: codegen_assembly ends the
   program with that header and the finalizers keep the headers.
   The four facts on fmp and vs0.vs_alloca_next are o2_start_state_fmp's, from
   the compiled unit, so no top asks them; they give inliner_room's
   inlined_allocas_fit at the source.
   The four bounds on vs0's calldata, outcomes and accounts are start_bounds'
   (o2WalkSrcInv), which inliner_room's supplier asks; fmp and the readings do
   not touch them.  At a call the state relation, machine_well_typed and the
   bound on the call trace give them, as in vyper_call_correct_guarded_mods.
   The bound on label pointers before the cut at 58 is what the optimized
   program's steps read.  It is born at LowerDload, 26, from the DLOAD clause
   and the length of the data section, as o2_code_end_offset_ok_walk
   (o2CodeEndTransport) has it for the whole run; no text has it at a cut.  At
   a call, call_state_rel_mods bounds the installed code and so the section.
   The rows of the stages go with the steps, so one family serves every reader
   of this text: giver o2_walk_stages_idle_fwd (o2IdleFwdDriver), whose steps
   take these views by o2_no_djmp_stage_view (o2ConcretizeInputsScratch).
   Suppliers in order: o2_pre_walk_upto_F, gas_event_pad_of_source,
   o2_gas_chain_upto and o2_lowered_cut_56, o2_post_prune_cut_lowered_memory. *)
Theorem o2_producer_cut_lowered_memory:
  resolve_o1_policy policy = SOME rp /\
  run_venom_pipeline (K T) (K T) (K T) rp o2_pipeline_spec unit = SOME out /\
  ^pre_walk /\
  o1_source_unit_ok unit /\ unit_entry_no_params unit /\
  unit_defs_reach_uses unit /\ unit_fmp_unsealed unit /\
  o2_fmp_room_check (2 ** 128) (unit_alloca_budget unit.cu_context)
    unit.cu_context /\
  o2_fmp_room_check o2_dynamic_fmp_reserve
    (unit_alloca_budget (reachable_ctx pre.cu_context)) pre.cu_context /\
  o1_run_state_ok vs0 /\ unit_data_layout out.po_unit vs0 /\
  LENGTH vs0.vs_data_section < dimword (:256) DIV 2 /\
  LENGTH vs0.vs_call_ctx.cc_calldata < 2 ** 64 /\
  LENGTH vs0.vs_outcomes < 2 ** 64 /\
  loweringBudgetAccountCodes$account_code_lengths_ok vs0.vs_accounts /\
  exprSimHypsDefs$outcomes_accounts_typed (SOME vs0.vs_outcomes) /\
  generate_context_plan out.po_unit.cu_context = SOME cpl /\
  codegen_assembly rp out.po_unit = SOME prog /\
  fin IN accepted_finalizers /\ fin rp prog = SOME prog' /\
  codegen_asm_entry_rel_reloc (lo_reloc prog prog') cpl prog vs0
    (entry_asm_state vs0 es0) /\
  fmp_variant_room (SOME fmp) out.po_unit.cu_context vs0 /\
  w2n fmp + 2 ** 64 * 2 ** 64 < 2 ** 254 /\
  global_reserved_end pre.cu_context.ctx_global_reserved 0 = SOME reserved /\
  vs0.vs_alloca_next <= reserved /\
  (ctx_has_dalloca pre.cu_context ==>
     reserved + unit_alloca_budget (reachable_ctx pre.cu_context) +
       32 * ctx_dload_count pre.cu_context <= w2n fmp) /\
  ^producer_source ==>
  ?stage origin.
    stage 0 = walk /\ stage 60 = out.po_unit.cu_context /\
    (!k. k < 60 ==>
       ctx_pass_stage rp (EL k o2_fn_passes)
         (walk_view_at ShapeO2 o2_fn_row_djmp_inv rp (SUC k)
            (DROP (SUC k) o2_fn_passes)) (stage k) (stage (SUC k))) /\
    ^stage_rows /\
    !gs. ?f extra es walkfuel walkfn walklbl.
      MAP project ^source_run = markf gs ++ extra /\
      walk.ctx_entry = SOME name /\
      lookup_function name walk.ctx_functions = SOME walkfn /\
      fn_entry_label walkfn = SOME walklbl /\
      ^cut <= LENGTH ^walk_run /\
      es = TAKE ^cut ^walk_run /\
      MAP origin es = TAKE ^cut ^source_run /\
      !tail.
        mem_inv (\ctx fn inst s.
          gas_cut ^target_cut (^target) s ==>
          lowered_mem_fact cpl.cp_max_static_eom ctx fn inst s) (stage 58) (^target) /\
        code_end_offset_ok_at ShapeO2
          (\ctx fn inst s. raw_reachable (^target) ctx fn inst s /\
                           gas_cut ^target_cut (^target) s) (stage 58) /\
        ?fuel' fn' lbl' extra'.
          (stage 58).ctx_entry = SOME name /\
          lookup_function name (stage 58).ctx_functions = SOME fn' /\
          fn_entry_label fn' = SOME lbl' /\
          ^(events ``fuel':num`` ``(stage:num -> venom_context) 58``
              ``fn':ir_function`` target ``lbl':string``) =
          FILTER (\e. ~(^deleted) e) es ++ extra'
Proof
  cheat
QED

(* The producer above restated at a given family, to replace it in the proving lane's commit. *)
Theorem o2_producer_cut_lowered_memory_at_stage:
  resolve_o1_policy policy = SOME rp /\
  run_venom_pipeline (K T) (K T) (K T) rp o2_pipeline_spec unit = SOME out /\
  ^pre_walk /\
  o1_source_unit_ok unit /\ unit_entry_no_params unit /\
  unit_defs_reach_uses unit /\ unit_fmp_unsealed unit /\
  o2_fmp_room_check (2 ** 128) (unit_alloca_budget unit.cu_context)
    unit.cu_context /\
  o2_fmp_room_check o2_dynamic_fmp_reserve
    (unit_alloca_budget (reachable_ctx pre.cu_context)) pre.cu_context /\
  o1_run_state_ok vs0 /\ unit_data_layout out.po_unit vs0 /\
  LENGTH vs0.vs_data_section < dimword (:256) DIV 2 /\
  LENGTH vs0.vs_call_ctx.cc_calldata < 2 ** 64 /\
  LENGTH vs0.vs_outcomes < 2 ** 64 /\
  loweringBudgetAccountCodes$account_code_lengths_ok vs0.vs_accounts /\
  exprSimHypsDefs$outcomes_accounts_typed (SOME vs0.vs_outcomes) /\
  generate_context_plan out.po_unit.cu_context = SOME cpl /\
  codegen_assembly rp out.po_unit = SOME prog /\
  fin IN accepted_finalizers /\ fin rp prog = SOME prog' /\
  codegen_asm_entry_rel_reloc (lo_reloc prog prog') cpl prog vs0
    (entry_asm_state vs0 es0) /\
  fmp_variant_room (SOME fmp) out.po_unit.cu_context vs0 /\
  w2n fmp + 2 ** 64 * 2 ** 64 < 2 ** 254 /\
  global_reserved_end pre.cu_context.ctx_global_reserved 0 = SOME reserved /\
  vs0.vs_alloca_next <= reserved /\
  (ctx_has_dalloca pre.cu_context ==>
     reserved + unit_alloca_budget (reachable_ctx pre.cu_context) +
       32 * ctx_dload_count pre.cu_context <= w2n fmp) /\
  ^producer_source /\
  stage 0 = walk /\ stage 60 = out.po_unit.cu_context /\
  (!k. k < 60 ==>
     ctx_pass_stage rp (EL k o2_fn_passes)
       (walk_view_at ShapeO2 o2_fn_row_djmp_inv rp (SUC k)
          (DROP (SUC k) o2_fn_passes)) (stage k) (stage (SUC k))) /\
  ^stage_rows /\
  o2ScheduleSupplyScratch$observed_steps rp o2_fn_passes names stage /\
  ALL_DISTINCT names /\ (!n. MEM n names <=> MEM n (ctx_fn_names (stage 0))) /\
  callee_first names (stage 0).ctx_functions ==>
  ?origin.
    !gs. ?f extra es walkfuel walkfn walklbl.
      MAP project ^source_run = markf gs ++ extra /\
      walk.ctx_entry = SOME name /\
      lookup_function name walk.ctx_functions = SOME walkfn /\
      fn_entry_label walkfn = SOME walklbl /\
      ^cut <= LENGTH ^walk_run /\
      es = TAKE ^cut ^walk_run /\
      MAP origin es = TAKE ^cut ^source_run /\
      !tail.
        mem_inv (\ctx fn inst s.
          gas_cut ^target_cut (^target) s ==>
          lowered_mem_fact cpl.cp_max_static_eom ctx fn inst s) (stage 58) (^target) /\
        code_end_offset_ok_at ShapeO2
          (\ctx fn inst s. raw_reachable (^target) ctx fn inst s /\
                           gas_cut ^target_cut (^target) s) (stage 58) /\
        ?fuel' fn' lbl' extra'.
          (stage 58).ctx_entry = SOME name /\
          lookup_function name (stage 58).ctx_functions = SOME fn' /\
          fn_entry_label fn' = SOME lbl' /\
          ^(events ``fuel':num`` ``(stage:num -> venom_context) 58``
              ``fn':ir_function`` target ``lbl':string``) =
          FILTER (\e. ~(^deleted) e) es ++ extra'
Proof
  cheat
QED
