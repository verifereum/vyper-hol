(*
 * Scratch statements: suppliers of hypotheses of o2_walk_tied_readings_sim
 * (o2GasMaskLinkScratch), each line cut from that text so its wording is N's.
 *)
Theory o2WalkPreWalkSupplierScratch
Ancestors
  o2GasMaskLinkScratch[qualified,ignore_grammar]
  o2CodeRowsScratch[qualified,ignore_grammar]
  o2WalkSrcInv[qualified,ignore_grammar]
  o2ScheduleSupplyScratch o1PassContract venomInst list
  o2StretchContextFitScratch[qualified,ignore_grammar]
  o2LateFmp[qualified,ignore_grammar] o2MiddleStretchDefs
  o1ScheduleDecompHelpers fnScheduleContextShape o2ScfgDjumpAbsence
  o1MakeSsaArityBack o2FnRowCheck o2PassContract o2UnitShapeDefs
  venomWf venomInstProps venomPassSchedule
  fnScheduleReplaceProps o1FnScheduleDecomp venomFnInstsProofs rich_list

(* The hypotheses of o2_walk_tied_readings_sim, one conjunct each. *)
val asked = o2GasMaskLinkScratchTheory.o2_walk_tied_readings_sim
  |> concl |> strip_forall |> snd |> dest_imp |> fst |> strip_conj;

fun names_const names = can (find_term (fn t =>
  is_const t andalso Lib.mem (fst (dest_const t)) names));

(* The walk's stages: what stage 0 and stage 60 are, the rows and the steps.
   They are the lines on stage before dead_wf D. *)
val stages =
  let
    val rows = List.take (asked, index (names_const ["dead_wf"]) asked)
      |> filter (free_in ``stage:num -> venom_context``)
    val _ = length rows = 3 orelse raise Fail "three stage lines expected"
  in list_mk_conj rows end;

(* The chain's six lines on the steps and forms that the stages do not give. *)
val step_lines =
  let
    val rows = filter (names_const ["ir_supply_inst_ok", "MEMTOP",
      "fms_publishes", "recordtype.ir_function.seldef.fn_fmp_signature",
      "icf_multi_defined_vars"]) asked
    val _ = length rows = 6 orelse raise Fail "six step lines expected"
  in list_mk_conj rows end;

val tied_form = ``\p g. THE (lookup_function g ((stage:num -> venom_context) p).ctx_functions)``;
val tied_rows = ``!k. k <= 60 ==>
  o1_ctx_shape_at ShapeO2 (stage k) /\
  (stage k).ctx_entry = (stage 0).ctx_entry /\
  (stage k).ctx_global_reserved = (stage 0).ctx_global_reserved /\
  ctx_fn_names (stage k) = ctx_fn_names (stage 0) /\
  EVERY (o2_fn_row_no_djmp k) (stage k).ctx_functions``;

Triviality tied_row_facts:
  ^stages ==> ^tied_rows
Proof
  strip_tac >> gen_tac >> strip_tac >>
  qpat_x_assum `!k. k <= LENGTH o2_fn_passes ==> _` (qspec_then `k` mp_tac) >>
  simp[o2_fn_passes_def] >> metis_tac[]
QED

Triviality tied_index_lookup:
  ^tied_rows /\ k <= 60 /\ i < LENGTH (stage 0).ctx_functions ==>
  LENGTH (stage k).ctx_functions = LENGTH (stage 0).ctx_functions /\
  (EL i (stage k).ctx_functions).fn_name = (EL i (stage 0).ctx_functions).fn_name /\
  lookup_function (EL i (stage 0).ctx_functions).fn_name (stage k).ctx_functions =
    SOME (EL i (stage k).ctx_functions)
Proof
  strip_tac >>
  qpat_assum `!k. k <= 60 ==> _` (qspec_then `k` mp_tac) >> impl_tac >- simp[] >> strip_tac >>
  `ALL_DISTINCT (ctx_fn_names (stage k))` by
    fs[o1_ctx_shape_at_def,ctx_wf_def,ctx_distinct_fn_names_def] >>
  `LENGTH (stage k).ctx_functions = LENGTH (stage 0).ctx_functions` by
    (qpat_assum `ctx_fn_names _ = _`
       (ACCEPT_TAC o REWRITE_RULE [ctx_fn_names_def,LENGTH_MAP] o AP_TERM ``LENGTH:string list -> num``)) >>
  `(EL i (stage k).ctx_functions).fn_name = (EL i (stage 0).ctx_functions).fn_name` by
    (qpat_assum `ctx_fn_names _ = _` (mp_tac o REWRITE_RULE [ctx_fn_names_def] o AP_TERM ``EL i:string list -> string``) >>
     simp[EL_MAP]) >>
  simp[] >>
  fs[ctx_fn_names_def] >> metis_tac[lookup_function_index_iff]
QED

Triviality tied_all_at:
  ^tied_rows /\ k <= 60 ==> all_at (stage 0) ^tied_form k = stage k
Proof
  strip_tac >> qpat_assum `!k. k <= 60 ==> _` (qspec_then `k` mp_tac) >> impl_tac >- simp[] >> strip_tac >>
  `LENGTH (stage k).ctx_functions = LENGTH (stage 0).ctx_functions` by
    (qpat_assum `ctx_fn_names _ = _`
       (ACCEPT_TAC o REWRITE_RULE [ctx_fn_names_def,LENGTH_MAP] o AP_TERM ``LENGTH:string list -> num``)) >>
  simp[all_at_def,venom_context_component_equality,LIST_EQ_REWRITE,EL_MAP] >>
  rpt strip_tac >> drule_all tied_index_lookup >> simp[]
QED

Triviality tied_observed_step:
  ^tied_rows /\ observed_steps rpolicy o2_fn_passes names stage /\
  k < 60 /\ MEM g (ctx_fn_names (stage 0)) ==>
  ?observed s out.
    fn_pass_step rpolicy (EL k o2_fn_passes) observed s (^tied_form k g) out /\
    out.fpo_function = ^tied_form (SUC k) g /\ ir_supply_inst_ok s /\
    observed.cu_context.ctx_entry = (stage k).ctx_entry /\
    ctx_fn_names observed.cu_context = ctx_fn_names (stage k) /\
    !nm. list_precedes nm g names ==>
      lookup_function nm observed.cu_context.ctx_functions =
      lookup_function nm (stage 60).ctx_functions
Proof
  strip_tac >>
  qpat_x_assum `MEM g (ctx_fn_names _)` mp_tac >>
  simp[ctx_fn_names_def,MEM_EL,EL_MAP] >> strip_tac >>
  rename1 `n < LENGTH (stage 0).ctx_functions` >>
  gvs[] >> `k <= 60 /\ SUC k <= 60` by decide_tac >>
  mp_tac (Q.INST [`k` |-> `k`, `i` |-> `n`] tied_index_lookup) >>
  impl_tac >- simp[] >> strip_tac >>
  mp_tac (Q.INST [`k` |-> `SUC k`, `i` |-> `n`] tied_index_lookup) >>
  impl_tac >- simp[] >> strip_tac >>
  qpat_x_assum `observed_steps _ _ _ _` (mp_tac o REWRITE_RULE [observed_steps_def]) >>
  disch_then (qspecl_then [`k`,`n`] mp_tac) >>
  impl_tac >- fs[o2_fn_passes_def] >>
  strip_tac >> qexistsl_tac [`observed`,`s`,`out`] >>
  gvs[EL_MAP,GSYM ctx_fn_names_def] >>
  `LENGTH o2_fn_passes = 60` by simp[o2_fn_passes_def] >> metis_tac[]
QED

Triviality tied_3a:
  ^tied_rows /\ observed_steps rpolicy o2_fn_passes names stage ==>
  ^(List.nth (strip_conj step_lines,0))
Proof
  rpt strip_tac >> simp[all_at_def,LIST_REL_EL_EQN,EL_MAP] >>
  rpt strip_tac >> `k - 1 < 60 /\ SUC (k - 1) = k` by decide_tac >>
  `MEM (EL n (stage 0).ctx_functions).fn_name (ctx_fn_names (stage 0))` by
    (simp[ctx_fn_names_def,MEM_MAP] >> metis_tac[EL_MEM]) >>
  drule_all tied_observed_step >> metis_tac[]
QED

Triviality tied_form_facts:
  ^tied_rows /\ k <= 60 /\ MEM g (ctx_fn_names (stage 0)) ==>
  (^tied_form k g).fn_name = g /\
  MEM (^tied_form k g) (stage k).ctx_functions /\
  o1_fn_shape_at ShapeO2 (stage k) (^tied_form k g) /\
  o2_fn_row_no_djmp k (^tied_form k g)
Proof
  strip_tac >>
  qpat_x_assum `MEM g (ctx_fn_names _)` mp_tac >>
  simp[ctx_fn_names_def,MEM_EL,EL_MAP] >> strip_tac >>
  rename1 `n < LENGTH (stage 0).ctx_functions` >>
  gvs[] >> drule_all tied_index_lookup >> strip_tac >>
  gvs[EL_MAP] >>
  qpat_assum `!k. k <= 60 ==> _` (qspec_then `k` mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  fs[o1_ctx_shape_at_def,EVERY_MEM] >> metis_tac[EL_MEM]
QED

Triviality tied_form_djmp:
  ^tied_rows /\ k <= 60 /\ MEM g (ctx_fn_names (stage 0)) ==>
  o2_fn_row_djmp_inv k (^tied_form k g)
Proof
  strip_tac >> drule_all tied_form_facts >>
  simp[o2_fn_row_no_djmp_def,o2_fn_row_djmp_inv_def] >>
  rpt strip_tac >> irule scfg_djmp_inv_of_no_djmp >>
  fs[EVERY_MEM] >> metis_tac[MEM_fn_insts,MEM_LAST_NOT_NIL]
QED

Triviality tied_4b:
  ^tied_rows ==> ^(List.nth (strip_conj step_lines,2))
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  `p <= 60 /\ (56:num) <= 60` by decide_tac >>
  mp_tac (Q.INST [`k` |-> `p`,`g` |-> `g`] tied_form_facts) >>
  impl_tac >- simp[] >> BETA_TAC >> strip_tac >>
  `all_at (stage 0) ^tied_form 56 = stage 56` by metis_tac[tied_all_at] >>
  `ctx_fn_names (stretch_ctx (stage 0) ^tied_form p g) = ctx_fn_names (stage p) /\
    (stretch_ctx (stage 0) ^tied_form p g).ctx_entry = (stage p).ctx_entry` by
    (simp[stretch_ctx_def,ctx_with_fn_def,replace_fn_def,ctx_fn_names_MAP_replace] >> metis_tac[]) >>
  conj_tac >- (drule_all o1_fn_shape_at_ctx_eq >> simp[]) >>
  conj_tac >- metis_tac[tied_form_djmp] >>
  simp[stretch_ctx_def,ctx_with_fn_def,replace_fn_def,EVERY_MEM] >>
  rpt strip_tac >> drule MEM_MAP_replace_fn >> strip_tac >> gvs[]
  >- (qpat_assum `o2_fn_row_no_djmp p _` (qspec_then `i` mp_tac o REWRITE_RULE [EVERY_MEM] o CONJUNCT1 o CONJUNCT1 o
        REWRITE_RULE [o2_fn_row_no_djmp_def,o2_fn_row_def]) >> simp[]) >>
  qpat_assum `!k. k <= 60 ==> _` (qspec_then `56` mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  qpat_assum `EVERY (o2_fn_row_no_djmp 56) _` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
  disch_then (drule_then (qspec_then `i` mp_tac o REWRITE_RULE [EVERY_MEM] o CONJUNCT1 o CONJUNCT1 o
    REWRITE_RULE [o2_fn_row_no_djmp_def,o2_fn_row_def])) >> simp[]
QED

Triviality tied_late_step:
  ^tied_rows /\ observed_steps rpolicy o2_fn_passes names stage /\
  MEM g (ctx_fn_names (stage 0)) ==>
  !p. 38 <= p /\ p <= 56 ==>
    ?observed sp out.
      fn_pass_step rpolicy (EL (p - 1) o2_fn_passes) observed sp (^tied_form (p - 1) g) out /\
      out.fpo_function = ^tied_form p g /\ ir_supply_inst_ok sp
Proof
  rpt strip_tac >>
  `p - 1 < 60 /\ SUC (p - 1) = p` by decide_tac >>
  drule_all tied_observed_step >> metis_tac[]
QED

Triviality tied_4d:
  ^tied_rows /\ observed_steps rpolicy o2_fn_passes names stage ==>
  ^(List.nth (strip_conj step_lines,4))
Proof
  rpt strip_tac >>
  mp_tac (Q.INST [`g` |-> `g`,`names` |-> `names`] tied_late_step) >>
  impl_tac >- simp[] >> BETA_TAC >> strip_tac >>
  mp_tac (SIMP_RULE std_ss [] (INST [``form:num -> string -> ir_function`` |-> tied_form]
    (INST_TYPE [alpha |-> ``:string``] o2StretchContextFitScratchTheory.stretch_signature_constant))) >>
  impl_tac >-
    (rpt strip_tac >> rename1 `39 <= j` >>
     qpat_x_assum `!p. 38 <= p /\ p <= 56 ==> _` (qspec_then `j` mp_tac) >>
     impl_tac >- decide_tac >> metis_tac[]) >> metis_tac[]
QED

Triviality tied_4e:
  ^tied_rows /\ observed_steps rpolicy o2_fn_passes names stage ==>
  ^(List.nth (strip_conj step_lines,5))
Proof
  rpt strip_tac >>
  mp_tac (SIMP_RULE std_ss [] (Q.INST [`k` |-> `37`,`g` |-> `g`] tied_observed_step)) >>
  impl_tac >- simp[] >> strip_tac >>
  mp_tac (SIMP_RULE std_ss [] (Q.INST [`k` |-> `37`,`g` |-> `g`] tied_form_facts)) >>
  impl_tac >- simp[] >> strip_tac >>
  `o1_fn_shape_at ShapeO2 observed.cu_context (THE (lookup_function g (stage 37).ctx_functions))` by
    (qpat_assum `!k. k <= 60 ==> _` (qspec_then `37` mp_tac) >>
     impl_tac >- simp[] >> strip_tac >>
     metis_tac[o1_fn_shape_at_ctx_eq]) >>
  `pre_fmp_syntax_ok (THE (lookup_function g (stage 37).ctx_functions)) /\
    ssa_form (THE (lookup_function g (stage 37).ctx_functions))` by
    fs[o2_fn_row_no_djmp_def,o2_fn_row_def,wf_ssa_def] >>
  `EL 37 o2_fn_passes = CFP_Simple VP_FmpLowering /\ SUC 37 = 38` by simp[o2_fn_passes_def] >>
  gvs[] >> drule_all o2LateFmpTheory.o2_fmp_lowering_frame_pointer >> simp[]
QED

Triviality tied_unsealed:
  ^stages /\ ^tied_rows /\ fmp_free_ctx (stage 0) ==> fmp_free_ctx (stage 37)
Proof
  strip_tac >>
  `EVERY (\pass. fn_pass_tag pass <> VP_FmpLowering) (TAKE 37 o2_fn_passes)` by
    simp[o2_fn_passes_def,fn_pass_tag_def] >>
  `!k. k <= 37 ==> EVERY (\f. f.fn_fmp_signature = NONE) (stage k).ctx_functions` by
    (Induct >> simp[] >- fs[fmp_free_ctx_def,EVERY_MEM] >> strip_tac >>
     `k < 37 /\ k < 60` by decide_tac >>
     `MEM (EL k o2_fn_passes) (TAKE 37 o2_fn_passes)` by
       (simp[MEM_EL] >> qexists_tac `k` >> simp[EL_TAKE,LENGTH_TAKE,o2_fn_passes_def]) >>
     `fn_pass_tag (EL k o2_fn_passes) <> VP_FmpLowering` by fs[EVERY_MEM] >>
     qpat_assum `!k. k < 60 ==> _` (qspec_then `k` mp_tac) >>
     impl_tac >- simp[] >> strip_tac >>
     `EVERY (\f. f.fn_fmp_signature = NONE) (stage k).ctx_functions` by (first_x_assum irule >> decide_tac) >>
     drule_all stage_keeps_unsealed_fmp >> simp[]) >>
  qpat_assum `!k. k <= 60 ==> _` (qspec_then `37` mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  qpat_assum `!k. k <= 37 ==> _` (qspec_then `37` mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  simp[fmp_free_ctx_def,EVERY_MEM] >> rpt strip_tac >>
  fs[EVERY_MEM] >>
  qpat_assum `!e. MEM e (stage 37).ctx_functions ==> o2_fn_row_no_djmp 37 e`
    (drule_then (mp_tac o REWRITE_RULE [o2_fn_row_no_djmp_def,o2_fn_row_def])) >> simp[]
QED

Triviality tied_4c:
  ^stages /\ ^tied_rows /\ observed_steps rpolicy o2_fn_passes names stage /\ fmp_free_ctx (stage 0) ==>
  ^(List.nth (strip_conj step_lines,3))
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  mp_tac (SIMP_RULE std_ss [] (Q.INST [`g` |-> `nm`,`names` |-> `names`] tied_late_step)) >>
  impl_tac >- simp[] >> strip_tac >>
  conj_tac >-
    (mp_tac (SIMP_RULE std_ss [] (INST [``form:num -> string -> ir_function`` |-> tied_form,
       ``C:venom_context`` |-> ``(stage:num -> venom_context) 0``, ``g:string`` |-> ``nm:string``]
       o2StretchContextFitScratchTheory.stretch_user_param_count)) >>
     impl_tac >- (conj_tac >- metis_tac[] >>
       rpt strip_tac >> `p <= 60` by decide_tac >>
       `all_at (stage 0) ^tied_form p = stage p` by metis_tac[tied_all_at] >>
       simp[] >> metis_tac[tied_form_facts,tied_form_djmp]) >> simp[]) >>
  `fmp_free_ctx (stage 37)` by metis_tac[tied_unsealed] >>
  `all_at (stage 0) ^tied_form 37 = stage 37 /\ all_at (stage 0) ^tied_form 38 = stage 38` by
    metis_tac[tied_all_at,DECIDE ``37 <= 60 /\ 38 <= 60``] >>
  qpat_assum `!k. k < 60 ==> _` (qspec_then `37` mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  `EL 37 o2_fn_passes = CFP_Simple VP_FmpLowering /\ SUC 37 = 38` by simp[o2_fn_passes_def] >>
  mp_tac (SIMP_RULE std_ss [] (INST [``form:num -> string -> ir_function`` |-> tied_form,
    ``C:venom_context`` |-> ``(stage:num -> venom_context) 0``, ``g:string`` |-> ``nm:string``,
    ``view:venom_context -> ir_function -> compilation_unit -> bool`` |->
      ``walk_view_at ShapeO2 o2_fn_row_djmp_inv rpolicy 38 (DROP 38 o2_fn_passes)``]
    o2StretchContextFitScratchTheory.stretch_signature_nonpublishing)) >>
  impl_tac >-
    (conj_tac >-
      (rpt strip_tac >> `(37:num) <= 60 /\ (38:num) <= 60` by decide_tac >>
       (mp_tac (SIMP_RULE std_ss [] (INST [``k:num`` |-> ``37:num``,``g:string`` |-> ``k:string``] tied_form_facts)) >>
        mp_tac (SIMP_RULE std_ss [] (INST [``k:num`` |-> ``38:num``,``g:string`` |-> ``k:string``] tied_form_facts)) >> simp[])) >>
     simp[] >> rpt strip_tac >> metis_tac[DECIDE ``!p. 39 <= p ==> 38 <= p``]) >>
  simp[]
QED

Triviality tied_form_37_unsealed:
  ^stages /\ fmp_free_ctx (stage 0) /\ MEM g (ctx_fn_names (stage 0)) ==>
  (THE (lookup_function g (stage 37).ctx_functions)).fn_fmp_signature = NONE
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac strip_assume_tac) >>
  assume_tac (MP tied_row_facts (ASSUME stages)) >>
  assume_tac (MP tied_unsealed (LIST_CONJ [ASSUME stages,ASSUME tied_rows,
    ASSUME ``fmp_free_ctx ((stage:num -> venom_context) 0)``])) >>
  mp_tac (SIMP_RULE std_ss [] (Q.INST [`k` |-> `37`,`g` |-> `g`] tied_form_facts)) >>
  impl_tac >- simp[] >> strip_tac >>
  fs[fmp_free_ctx_def,EVERY_MEM]
QED

(* The schedule's own steps, in its callee-first order, give those lines. *)
Theorem o2_walk_tied_readings_steps:
  ^(gen_all ``
  ^stages /\ observed_steps rpolicy o2_fn_passes names stage /\
  ALL_DISTINCT names /\ (!n. MEM n names <=> MEM n (ctx_fn_names (stage 0))) /\
  callee_first names (stage 0).ctx_functions /\ fmp_free_ctx (stage 0) ==>
  ^step_lines``)
Proof
  cheat
QED

(* The hypotheses from the first through dead_wf D: the compile run, the stages,
   the entry that is not static, and D. *)
val run_lines =
  list_mk_conj (List.take (asked, index (names_const ["dead_wf"]) asked + 1));

val source_start = ``vs0 with <|vs_gas_readings := rs; vs_fmp := fmp;
                                vs_initial_fmp := fmp|>``;

(* The unit's simulation by stage 0 at the source start, and its revert bytes. *)
val pre_walk_lines =
  let
    val rows = filter (names_const ["ctx_sim", "Revert_abort"]) asked
    val _ = length rows = 2 orelse raise Fail "two pre-walk lines expected"
  in list_mk_conj rows end;

(* What o2_walk_invoke_param_arity asks of stage 0. *)
val arity_line =
  let
    val rows = o2CodeRowsScratchTheory.o2_walk_invoke_param_arity
      |> concl |> strip_forall |> snd |> dest_imp |> fst |> strip_conj
      |> filter (can (match_term ``ctx_invoke_param_arity_ok C``))
    val _ = length rows = 1 orelse raise Fail "one arity line expected"
  in
    hd rows
    |> subst [``C:venom_context`` |-> ``(stage:num -> venom_context) 0``,
              ``form:num -> string -> ir_function`` |->
                ``\p g. THE (lookup_function g
                        ((stage:num -> venom_context) p).ctx_functions)``]
  end;

(* The sixth run fact, lowered_in_section as lower_vyper_unit_run_facts_mods
   concludes it (o2WalkSrcInv), at the source start. *)
val in_section_line =
  let
    val rows = o2WalkSrcInvTheory.lower_vyper_unit_run_facts_mods
      |> concl |> strip_forall |> snd |> dest_imp |> snd |> strip_conj
      |> filter (names_const ["inst_dload_in_section"])
    val _ = length rows = 1 orelse raise Fail "one in-section line expected"
  in subst [``vs:venom_state`` |-> source_start] (hd rows) end;

(* The pre-walk's side: from the lowered unit to stage 0, at the source start. *)
Theorem o2_walk_tied_readings_pre_walk:
  ^(gen_all ``
  ^run_lines /\
  raw_unit_memory_ok unit.cu_context (^source_start) /\
  ptr_discipline F 0 unit.cu_context (^source_start) /\
  taint_within F D unit.cu_context (^source_start) /\
  mem_inv dload_offset_ok unit.cu_context (^source_start) /\
  mem_inv dload_headroom_ok unit.cu_context (^source_start) /\
  ^in_section_line ==>
  ^pre_walk_lines /\ ^arity_line``)
Proof
  cheat
QED
