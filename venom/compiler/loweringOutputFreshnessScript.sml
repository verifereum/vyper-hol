Theory loweringOutputFreshness
Ancestors
  compileUnit venomExecSemantics venomInst list pred_set arithmetic pair string
  compileEnv emitHelper emitHelperProps exprLoweringProps compilerInstructionSuffix
  loweringShapeDefs loweringShapeRules loweringStateRelDefs loweringPackageInsts
  allocaFrontierBound vyperCompiler venomWf stmtLowering finite_map context abiEncoder exprLowering builtinStrings builtinSimple builtinMath builtinMisc
  builtinHashing builtinSystem builtinBytes builtinAbi builtinCreate exprCallBounds
  targetPlaceSimCasesBase exprSimHypsDefs moduleLowering compileVyper

val unique_nonassign_outputs = ``\unit.
  !func inst v.
    MEM func unit.cu_context.ctx_functions /\
    MEM inst (fn_insts func) /\ inst.inst_opcode <> ASSIGN /\
    MEM v inst.inst_outputs ==>
    FILTER (\i. MEM v i.inst_outputs) (fn_insts func) = [inst]``;

val lowering_runtime_unique_nonassign_outputs_statement = ``
  lower_vyper_runtime_unit_mods mods exps rpolicy = SOME unit ==>
  ^unique_nonassign_outputs unit``;

val lowering_deploy_unique_nonassign_outputs_statement = ``
  lower_vyper_deploy_unit_mods mods exps rpolicy runtime_bytecode = SOME unit ==>
  ^unique_nonassign_outputs unit``;

val unit_output_names_ok = ``\unit.
  EVERY (\fn. EVERY (\i. EVERY (isPREFIX "%") i.inst_outputs) (fn_insts fn))
    unit.cu_context.ctx_functions``;

val unit_decimal_outputs = ``\unit.
  EVERY (\fn. EVERY (\i. EVERY (\v. ?n. v = STRING #"%" (toString (n:num)))
    i.inst_outputs) (fn_insts fn)) unit.cu_context.ctx_functions``;

val packaged_outputs = ``\unit.
  ^unique_nonassign_outputs unit /\ (track_prefix ==> ^unit_decimal_outputs unit)``;

val nonassign_output_identity = ``\code.
  !i j v. MEM i code /\ MEM j code /\ i.inst_opcode <> ASSIGN /\
    MEM v i.inst_outputs /\ MEM v j.inst_outputs ==> j = i``;

val protected_outputs = ``\protected reserved code.
  !v. v IN protected ==>
    ?i. MEM i code /\ MEM v i.inst_outputs /\
        !j. MEM j code /\ MEM v j.inst_outputs ==> j = i /\ v NOTIN reserved``;

val output_name_ok = ``\st v.
  if track_prefix then not_fresh_at st v /\ ?n. v = STRING #"%" (toString (n:num))
  else not_fresh_at st v``;

val output_state_ok = ``\reserved st.
  ^nonassign_output_identity (state_insts st) /\
  (!i v. MEM i (state_insts st) /\ MEM v i.inst_outputs ==> ^output_name_ok st v) /\
  (!v. v IN reserved ==> ^output_name_ok st v /\
    !i. MEM i (state_insts st) /\ MEM v i.inst_outputs ==> i.inst_opcode = ASSIGN) /\
  ^protected_outputs protected reserved (state_insts st)``;

val ordinary_output_state_ok = subst [``protected:string set`` |-> ``{}:string set``] output_state_ok;
val output_state_without_prefix =
  rhs (concl (PURE_REWRITE_CONV [COND_CLAUSES]
    (subst [``track_prefix:bool`` |-> ``F``] ordinary_output_state_ok)));

fun without_prefix th =
  PURE_REWRITE_RULE [COND_CLAUSES, IMP_CLAUSES, AND_CLAUSES]
    (BETA_RULE (Q.INST [`track_prefix` |-> `F`] th));

val preserves_outputs = ``\reserved (m:'a compiler).
  !st. ^output_state_ok reserved st ==> ^output_state_ok reserved (SND (m st))``;

Triviality filter_unique_member:
  ALL_DISTINCT xs /\ MEM x xs /\ P x /\
  (!y. MEM y xs /\ P y ==> y = x) ==> FILTER P xs = [x]
Proof
  Induct_on `xs` >> simp[] >> rpt gen_tac >>
  Cases_on `P h` >> simp[FILTER_EQ_NIL, EVERY_MEM] >> metis_tac[]
QED

Triviality package_outputs:
  extract_context_with_internals entry internals st = SOME (ctx,data) /\
  ctx_inst_ids_distinct ctx /\ ^nonassign_output_identity (state_insts st) /\
  (!i v. MEM i (state_insts st) /\ MEM v i.inst_outputs ==> ^output_name_ok st v) /\
  unit.cu_context.ctx_functions = ctx.ctx_functions ==>
  ^packaged_outputs unit
Proof
  BETA_TAC >> strip_tac >>
  `EVERY (\func. EVERY (\i. MEM i (state_insts st)) (fn_insts func))
      ctx.ctx_functions` by
    (irule extract_context_with_internals_every >> simp[EVERY_MEM] >> metis_tac[]) >>
  conj_tac
  >- (rpt gen_tac >> simp[] >> strip_tac >>
      irule filter_unique_member >> simp[] >>
      conj_tac
      >- (fs[EVERY_MEM] >> metis_tac[]) >>
      drule_all ctx_inst_ids_distinct_fn >> disch_then (irule o MATCH_MP ALL_DISTINCT_MAP)) >>
  qpat_x_assum `EVERY _ ctx.ctx_functions`
    (assume_tac o REWRITE_RULE [EVERY_MEM]) >>
  asm_simp_tac bool_ss [EVERY_MEM] >> rpt strip_tac >>
  rename1 `MEM v i.inst_outputs` >>
  `MEM i (state_insts st)` by metis_tac[] >>
  qpat_x_assum `!i v. MEM i (state_insts st) /\ MEM v i.inst_outputs ==> _`
    (qspecl_then [`i`, `v`] mp_tac) >> asm_simp_tac bool_ss [] >>
  strip_tac >> gvs[]
QED

Triviality output_state_remove_reservations:
  ^output_state_ok reserved st /\ keep SUBSET reserved ==> ^output_state_ok keep st
Proof
  simp[SUBSET_DEF] >> rpt strip_tac >> metis_tac[]
QED

Triviality output_state_preserved_without_instructions:
  ^output_state_ok reserved st /\ st.cs_next_var <= st'.cs_next_var /\
  state_insts st' = state_insts st ==>
  ^output_state_ok reserved st'
Proof
  simp[] >> rpt strip_tac >> metis_tac[not_fresh_at_mono]
QED

Triviality output_state_append_instruction:
  ^output_state_ok reserved st /\ st.cs_next_var <= st'.cs_next_var /\
  state_insts st' = state_insts st ++ [inst] /\
  (!v. MEM v inst.inst_outputs ==> ^output_name_ok st' v /\
    (inst.inst_opcode = ASSIGN /\ v IN reserved \/
     v NOTIN reserved /\ !i. MEM i (state_insts st) ==> ~MEM v i.inst_outputs)) ==>
  ^output_state_ok reserved st'
Proof
  simp[] >> strip_tac >> rpt conj_tac
  >- (rpt gen_tac >>
      disch_then (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
        (CONJUNCTS_THEN2 STRIP_ASSUME_TAC STRIP_ASSUME_TAC)) >>
      gvs[] >>
      metis_tac[]) >>
  rpt strip_tac >> gvs[] >> metis_tac[not_fresh_at_mono]
QED

Triviality fresh_name_free:
  ^output_state_ok reserved st /\ st.cs_next_var <= n ==>
  STRING #"%" (toString n) NOTIN reserved /\
  !i. MEM i (state_insts st) ==> ~MEM (STRING #"%" (toString (n:num))) i.inst_outputs
Proof
  simp[not_fresh_at_def] >> rpt strip_tac >> metis_tac[]
QED

Triviality generated_name_below_supply:
  n < st.cs_next_var ==> not_fresh_at st (STRING #"%" (toString (n:num)))
Proof
  rw[not_fresh_at_def] >> irule fresh_var_distinct >> decide_tac
QED

Triviality output_state_emit_op:
  ^(inst [alpha |-> ``:operand``] preserves_outputs) reserved (emit_op opc operands)
Proof
  BETA_TAC >> gen_tac >> disch_then ASSUME_TAC >> simp[NoAsms, emit_op_eq] >>
  match_mp_tac (BETA_RULE (Q.INST [`st` |-> `st`, `inst` |->
    `mk_inst st.cs_next_id opc operands [STRING #"%" (toString st.cs_next_var)]`]
    output_state_append_instruction)) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  simp[NoAsms, state_insts_def, all_blocks_def, FLAT_APPEND, APPEND_ASSOC,
       mk_inst_def, generated_name_below_supply, ASCIInumbersTheory.toString_inj] >>
  disj2_tac >>
  mp_tac (BETA_RULE (Q.INST [`n` |-> `st.cs_next_var`] fresh_name_free)) >>
  impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >> simp[]) >>
  simp[state_insts_def, all_blocks_def, FLAT_APPEND] >> strip_tac >> first_assum ACCEPT_TAC
QED

Triviality output_state_emit_inst:
  (outs = [] \/ opc = ASSIGN /\ EVERY (\v. v IN reserved) outs) ==>
  ^(inst [alpha |-> ``:unit``] preserves_outputs) reserved (emit_inst opc operands outs)
Proof
  BETA_TAC >> strip_tac >> gen_tac >> disch_then ASSUME_TAC >>
  simp[NoAsms, emit_inst_eq] >>
  match_mp_tac (BETA_RULE (Q.INST [`st` |-> `st`,
    `inst` |-> `mk_inst st.cs_next_id opc operands outs`] output_state_append_instruction)) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  simp[NoAsms, state_insts_def, all_blocks_def, FLAT_APPEND, APPEND_ASSOC, mk_inst_def] >>
  gvs[EVERY_MEM, state_insts_def, all_blocks_def, FLAT_APPEND, not_fresh_at_def] >>
  metis_tac[]
QED

Triviality output_state_bind:
  ^preserves_outputs reserved m /\ (!v. ^(inst [alpha |-> beta] preserves_outputs) reserved (k v)) ==>
  ^(inst [alpha |-> beta] preserves_outputs) reserved (comp_bind m k)
Proof
  BETA_TAC >> strip_tac >> gen_tac >> disch_then ASSUME_TAC >>
  Cases_on `m st` >> rename1 `m st = (value,mid)` >>
  qpat_assum `m st = _` (fn th =>
    simp_tac (srw_ss()) [NoAsms, comp_bind_def, pairTheory.UNCURRY_DEF, LET_THM, th]) >>
  qpat_x_assum `!v s. _ ==> _` (qspecl_then [`value`, `mid`] match_mp_tac) >>
  qpat_x_assum `!s. _ ==> _` (qspec_then `st` mp_tac) >>
  qpat_assum `m st = _` (fn th => PURE_REWRITE_TAC [th, SND]) >>
  disch_then match_mp_tac >> first_assum ACCEPT_TAC
QED

Triviality output_state_primitives:
  (!x. ^preserves_outputs reserved (comp_return x)) /\
  (!opc operands. ^(inst [alpha |-> ``:unit``] preserves_outputs) reserved
      (emit_void opc operands)) /\
  (!lab. ^(inst [alpha |-> ``:string``] preserves_outputs) reserved (fresh_label lab)) /\
  (!lab. ^(inst [alpha |-> ``:string``] preserves_outputs) reserved (new_block lab)) /\
  (^(inst [alpha |-> ``:string``] preserves_outputs) reserved fresh_var) /\
  (^(inst [alpha |-> ``:compile_state``] preserves_outputs) reserved comp_get)
Proof
  BETA_TAC >> rpt conj_tac >> rpt gen_tac
  >- (disch_then ASSUME_TAC >> REWRITE_TAC [comp_return_def, SND] >>
      first_assum ACCEPT_TAC)
  >- (disch_then ASSUME_TAC >> simp[NoAsms, emit_void_eq] >>
      match_mp_tac (BETA_RULE (Q.INST [`st` |-> `st`,
        `inst` |-> `mk_inst st.cs_next_id opc operands []`]
        output_state_append_instruction)) >>
      conj_tac >- first_assum ACCEPT_TAC >>
      simp[state_insts_def, all_blocks_def, FLAT_APPEND, APPEND_ASSOC, mk_inst_def])
  >- (disch_then ASSUME_TAC >> simp[NoAsms, fresh_label_def] >>
      match_mp_tac (BETA_RULE (Q.INST [`st` |-> `st`]
        output_state_preserved_without_instructions)) >>
      conj_tac >- first_assum ACCEPT_TAC >> simp[state_insts_def, all_blocks_def])
  >- (disch_then ASSUME_TAC >> simp[NoAsms, new_block_def, LET_THM] >>
      match_mp_tac (BETA_RULE (Q.INST [`st` |-> `st`]
        output_state_preserved_without_instructions)) >>
      conj_tac >- first_assum ACCEPT_TAC >>
      simp[state_insts_def, all_blocks_def, REVERSE_APPEND, APPEND_ASSOC])
  >- (disch_then ASSUME_TAC >> simp[NoAsms, fresh_var_def] >>
      match_mp_tac (BETA_RULE (Q.INST [`st` |-> `st`]
        output_state_preserved_without_instructions)) >>
      conj_tac >- first_assum ACCEPT_TAC >> simp[state_insts_def, all_blocks_def]) >>
  disch_then ASSUME_TAC >> REWRITE_TAC [comp_get_def, SND] >>
  first_assum ACCEPT_TAC
QED

Theorem fresh_vars_interval:
  fresh_vars n st =
    (GENLIST (\k. STRING #"%" (toString (st.cs_next_var + k))) n,
     st with cs_next_var := st.cs_next_var + n)
Proof
  qid_spec_tac `st` >> Induct_on `n`
  >- simp[fresh_vars_def, comp_return_def, compile_state_component_equality] >>
  simp[Once fresh_vars_def, comp_bind_def, comp_return_def, fresh_var_def,
       Once GENLIST_CONS, compile_state_component_equality, GENLIST_FUN_EQ] >>
  simp[ADD1, AC ADD_ASSOC ADD_COMM]
QED

Triviality output_state_emit_multi:
  ^(inst [alpha |-> ``:operand list``] preserves_outputs) reserved
    (emit_multi_op opc operands n)
Proof
  BETA_TAC >> gen_tac >> disch_then ASSUME_TAC >>
  simp[NoAsms, emit_multi_op_def, comp_bind_def, comp_ignore_bind_def, comp_return_def,
       fresh_vars_interval, emit_inst_eq] >>
  qabbrev_tac `outs = GENLIST (\k. STRING #"%" (toString (st.cs_next_var + k))) n` >>
  match_mp_tac (BETA_RULE (Q.INST [`st` |-> `st`,
    `inst` |-> `mk_inst st.cs_next_id opc operands outs`] output_state_append_instruction)) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  simp[NoAsms, mk_inst_def, state_insts_def, all_blocks_def, FLAT_APPEND, APPEND_ASSOC] >>
  simp[Abbr `outs`, MEM_GENLIST, PULL_EXISTS] >>
  rpt gen_tac >> strip_tac >>
  conj_tac
  >- (irule generated_name_below_supply >> simp[]) >>
  disj2_tac >>
  mp_tac (BETA_RULE (Q.INST [`n` |-> `st.cs_next_var + k`] fresh_name_free)) >>
  impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >> simp[]) >>
  simp[state_insts_def, all_blocks_def, FLAT_APPEND] >> strip_tac >> first_assum ACCEPT_TAC
QED

Triviality output_state_reserve_fresh:
  ^output_state_ok reserved st /\ fresh_var st = (v, st') ==>
  ^output_state_ok (v INSERT reserved) st'
Proof
  BETA_TAC >> disch_then (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) >> simp[fresh_var_def] >>
  disch_then (CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)) >>
  first_assum (mp_tac o MATCH_MP (el 5 (CONJUNCTS (BETA_RULE output_state_primitives)))) >>
  mp_tac (BETA_RULE (Q.INST [`st` |-> `st`, `n` |-> `st.cs_next_var`] fresh_name_free)) >>
  impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >> simp[]) >>
  simp[NoAsms, fresh_var_def, state_insts_def, all_blocks_def,
       generated_name_below_supply, ASCIInumbersTheory.toString_inj] >>
  rpt strip_tac >> gvs[generated_name_below_supply, ASCIInumbersTheory.toString_inj] >> metis_tac[]
QED

Triviality output_state_reserving_bind:
  (!v. ^preserves_outputs (v INSERT reserved) (k v)) ==>
  ^preserves_outputs reserved (comp_bind fresh_var k)
Proof
  BETA_TAC >> strip_tac >> gen_tac >> disch_then ASSUME_TAC >>
  Cases_on `fresh_var st` >> rename1 `fresh_var st = (v, st')` >>
  simp[NoAsms, comp_bind_def, pairTheory.UNCURRY_DEF, LET_THM,
       ASSUME ``fresh_var st = (v, st')``] >>
  match_mp_tac (BETA_RULE (Q.INST [`keep` |-> `reserved`,
    `reserved` |-> `v INSERT reserved`] output_state_remove_reservations)) >>
  conj_tac
  >- (qpat_x_assum `!v s. _ ==> _` (qspecl_then [`v`, `st'`] match_mp_tac) >>
      match_mp_tac (BETA_RULE (Q.INST [`st` |-> `st`] output_state_reserve_fresh)) >>
      conj_tac >> first_assum ACCEPT_TAC) >>
  simp[SUBSET_DEF]
QED

fun strip_compiler_args_tac (goal as (_, concl)) =
  if is_forall concl andalso type_of (fst (dest_forall concl)) <> ``:compile_state`` then
    gen_tac goal
  else if is_imp concl andalso is_forall (snd (dest_imp concl)) then
    disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) goal
  else NO_TAC goal;

fun preserving_action concl =
  let
    val (st, body) = dest_forall concl
    val final = snd (dest_imp body)
    val result = find_term (fn t => is_comb t andalso same_const (rator t) ``SND`` andalso
      is_comb (rand t) andalso aconv (rand (rand t)) st) final
  in
    rator (rand result)
  end;

fun split_action_tac (goal as (_, concl)) =
  let
    val action = preserving_action concl
    fun conditional t = is_cond t orelse (is_comb t andalso conditional (rator t))
  in
    if conditional action then IF_CASES_TAC goal
    else
      let val (_, scrutinee, _) = TypeBase.dest_case action in
        (Cases_on `^scrutinee` >>
         SIMP_TAC bool_ss [TypeBase.case_def_of (type_of scrutinee)]) goal
      end
  end handle HOL_ERR _ => NO_TAC goal;

fun action_head act = fst (strip_comb act);

fun rule_action_conclusion th =
  let
    fun drop_args tm =
      if is_forall tm andalso type_of (fst (dest_forall tm)) <> ``:compile_state``
      then drop_args (snd (dest_forall tm))
      else tm
  in action_head (preserving_action (drop_args (concl th))) end;

fun matching_preservation_tac lemmas =
  let
    val rules = List.mapPartial (fn th =>
      SOME (rule_action_conclusion th, th) handle HOL_ERR _ => NONE) (map BETA_RULE lemmas)
  in
    fn (goal as (_, target)) =>
      let val head = action_head (preserving_action target) in
        FIRST (List.mapPartial (fn (c, th) =>
          if aconv head c orelse (is_const head andalso is_const c andalso same_const head c) then SOME (MATCH_ACCEPT_TAC th) else NONE) rules) goal
      end handle HOL_ERR _ => NO_TAC goal
  end;

fun guarded_induction_hypothesis th (goal as (_, target)) =
  let
    val (_, result) = dest_imp (snd (strip_forall (concl th)))
    val c = rule_action_conclusion (ASSUME result)
    val head = action_head (preserving_action target)
  in
    if same_const c head then MATCH_MP_TAC th goal else NO_TAC goal
  end handle HOL_ERR _ => NO_TAC goal;

fun on_preserving_action head tac (goal as (_, target)) =
  if same_const head (action_head (preserving_action target)) then tac goal else NO_TAC goal
  handle HOL_ERR _ => NO_TAC goal;

fun preserving_bind_tac (goal as (_, target)) =
  let val action = preserving_action target in
    if same_const (action_head action) ``comp_bind`` then
      if same_const (lhand action) ``fresh_var`` then
        (ho_match_mp_tac (BETA_RULE output_state_reserving_bind) >> gen_tac) goal
      else
        ((ho_match_mp_tac (BETA_RULE output_state_bind) >> conj_tac) >|
         [ALL_TAC, gen_tac]) goal
    else NO_TAC goal
  end handle HOL_ERR _ => NO_TAC goal;

fun solve_output_tac tac goal ctxt =
  case tac goal ctxt of
    solved as ([], _) => solved
  | _ => NO_TAC goal ctxt;

fun preserve_outputs_with_tac steps lemmas =
  REPEAT (FIRST (steps @ [FIRST_ASSUM MATCH_ACCEPT_TAC,
    preserving_bind_tac,
    matching_preservation_tac (lemmas @ output_state_emit_multi :: output_state_emit_op ::
      CONJUNCTS output_state_primitives),
    on_preserving_action ``emit_inst``
      (ho_match_mp_tac (BETA_RULE output_state_emit_inst) >> simp[EVERY_MEM]),
    split_action_tac,
    FIRST_ASSUM (fn th => guarded_induction_hypothesis th >>
      RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) [DE_MORGAN_THM, NOT_CLAUSES]) >>
      ASM_SIMP_TAC (srw_ss()) [] >> REPEAT DISCH_TAC >>
      FULL_SIMP_TAC (srw_ss()) [] >> NO_TAC),
    strip_compiler_args_tac,
    CHANGED_TAC (PURE_REWRITE_TAC [comp_ignore_bind_def, LET_THM,
      pairTheory.UNCURRY_DEF] >> BETA_TAC)]));

fun preserve_outputs_tac lemmas = preserve_outputs_with_tac [] lemmas;

Triviality output_state_context_words:
  (!b imm off. ^(inst [alpha |-> ``:operand``] preserves_outputs) reserved
    (compile_imm_load_word b imm off)) /\
  (!imm off v. ^(inst [alpha |-> ``:unit``] preserves_outputs) reserved
    (compile_imm_store_word imm off v)) /\
  (!p q n. ^(inst [alpha |-> ``:unit``] preserves_outputs) reserved
    (compile_copy_memory p q n)) /\
  (!n. ^(inst [alpha |-> ``:buffer``] preserves_outputs) reserved
    (compile_alloc_buffer n)) /\
  (!n. ^(inst [alpha |-> ``:operand``] preserves_outputs) reserved
    (compile_alloc_dynamic n))
Proof
  BETA_TAC >> rpt conj_tac
  >- (ntac 3 gen_tac >> Cases_on `imm` >> simp[compile_imm_load_word_def] >>
      preserve_outputs_tac [])
  >- (ntac 3 gen_tac >> Cases_on `imm` >> simp[compile_imm_store_word_def] >>
      preserve_outputs_tac [])
  >- (ntac 3 gen_tac >> Cases_on `n` >> simp[compile_copy_memory_def] >>
      preserve_outputs_tac [])
  >- (simp[compile_alloc_buffer_def] >> gen_tac >> preserve_outputs_tac []) >>
  simp[compile_alloc_dynamic_def] >> gen_tac >> preserve_outputs_tac []
QED

Triviality output_state_context_ptr:
  (!b imm loc p. ^(inst [alpha |-> ``:operand``] preserves_outputs) reserved
    (compile_ptr_load b imm loc p)) /\
  (!b imm loc p v. ^(inst [alpha |-> ``:unit``] preserves_outputs) reserved
    (compile_ptr_store b imm loc p v))
Proof
  BETA_TAC >> conj_tac >> ntac 4 gen_tac >> Cases_on `loc` >>
  simp[compile_ptr_load_def, compile_ptr_store_def] >>
  preserve_outputs_tac (CONJUNCTS output_state_context_words)
QED

Triviality output_state_word_copy_loop:
  ^(inst [alpha |-> ``:string``] preserves_outputs) reserved
    (compile_word_copy_loop_base src dst num_words from_loc to_loc is_ctor imm)
Proof
  BETA_TAC >> simp[compile_word_copy_loop_base_def, LET_THM] >>
  preserve_outputs_tac (CONJUNCTS output_state_context_ptr)
QED

Triviality output_state_fixed_region:
  ^(inst [alpha |-> ``:num # buffer``] preserves_outputs) reserved (compile_fixed_region_with_id sz)
Proof
  BETA_TAC >> gen_tac >> disch_then ASSUME_TAC >>
  simp[NoAsms, compile_fixed_region_with_id_def, fresh_id_def, fresh_var_def,
       emit_def, comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  match_mp_tac (BETA_RULE (Q.INST [`st` |-> `st`, `inst` |->
    `mk_inst st.cs_next_id ASSIGN [Lit 0w] [STRING #"%" (toString st.cs_next_var)]`]
    output_state_append_instruction)) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  simp[NoAsms, state_insts_def, all_blocks_def, FLAT_APPEND, APPEND_ASSOC,
       mk_inst_def, generated_name_below_supply, ASCIInumbersTheory.toString_inj] >>
  mp_tac (BETA_RULE (Q.INST [`n` |-> `st.cs_next_var`] fresh_name_free)) >>
  impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >> simp[]) >>
  simp[state_insts_def, all_blocks_def, FLAT_APPEND] >> strip_tac >> first_assum ACCEPT_TAC
QED

Triviality output_state_word_copy:
  (!src dst n loc. ^(inst [alpha |-> ``:string``] preserves_outputs) reserved
    (compile_slot_to_memory src dst n loc)) /\
  (!src dst n. ^(inst [alpha |-> ``:string``] preserves_outputs) reserved
    (compile_storage_to_memory src dst n)) /\
  (!src dst n. ^(inst [alpha |-> ``:string``] preserves_outputs) reserved
    (compile_memory_to_storage src dst n)) /\
  (!src dst n. ^(inst [alpha |-> ``:string``] preserves_outputs) reserved
    (compile_transient_to_memory src dst n)) /\
  (!src dst n. ^(inst [alpha |-> ``:string``] preserves_outputs) reserved
    (compile_memory_to_transient src dst n))
Proof
  BETA_TAC >> rpt conj_tac >>
  PURE_REWRITE_TAC [compile_slot_to_memory_def, compile_storage_to_memory_def,
    compile_memory_to_storage_def, compile_transient_to_memory_def,
    compile_memory_to_transient_def, compile_word_copy_loop_def, compile_word_copy_loop_op_def] >>
  preserve_outputs_tac [output_state_word_copy_loop]
QED

Triviality output_state_context_offsets:
  (!p n. ^(inst [alpha |-> ``:operand``] preserves_outputs) reserved (compile_lit_byte_offset p n)) /\
  (!p n. ^(inst [alpha |-> ``:operand``] preserves_outputs) reserved (compile_with_byte_offset p n)) /\
  (!p loc. ^(inst [alpha |-> ``:operand``] preserves_outputs) reserved (compile_bytes_data_ptr p loc)) /\
  (!p. ^(inst [alpha |-> ``:operand``] preserves_outputs) reserved (compile_bytestring_copy_len p)) /\
  (!p q n. ^(inst [alpha |-> ``:unit``] preserves_outputs) reserved (compile_copy_memory_dynamic p q n))
Proof
  BETA_TAC >> rpt conj_tac
  >- (ntac 2 gen_tac >> Cases_on `p` >> simp[compile_lit_byte_offset_def] >>
      preserve_outputs_tac []) >>
  PURE_REWRITE_TAC [compile_with_byte_offset_def, compile_bytes_data_ptr_def,
    SIMP_RULE (srw_ss()) [compile_bytestring_rounded_len_def, comp_bind_assoc,
                         fragFuelTheory.comp_bind_return] compile_bytestring_copy_len_def, compile_copy_memory_dynamic_def] >>
  preserve_outputs_tac []
QED

Triviality output_state_immutable_copies:
  (!n b imm src dst off. ^(inst [alpha |-> ``:unit``] preserves_outputs) reserved
    (compile_imm_copy_to_memory b imm src dst n off)) /\
  (!n imm src dst off. ^(inst [alpha |-> ``:unit``] preserves_outputs) reserved
    (compile_imm_store_words imm src dst n off)) /\
  (!n off dst. ^(inst [alpha |-> ``:unit``] preserves_outputs) reserved
    (compile_iload_to_memory off dst n)) /\
  (!n src off dst. ^(inst [alpha |-> ``:unit``] preserves_outputs) reserved
    (compile_gep_to_memory src off dst n))
Proof
  BETA_TAC >> rpt conj_tac >> Induct
  >- (simp[compile_imm_copy_to_memory_def] >> preserve_outputs_tac [])
  >- (PURE_REWRITE_TAC [compile_imm_copy_to_memory_def] >>
      preserve_outputs_tac (CONJUNCTS output_state_context_words @
                            CONJUNCTS output_state_context_offsets))
  >- (simp[compile_imm_store_words_def] >> preserve_outputs_tac [])
  >- (PURE_REWRITE_TAC [compile_imm_store_words_def] >>
      preserve_outputs_tac (CONJUNCTS output_state_context_words @
                            CONJUNCTS output_state_context_offsets))
  >- (simp[compile_iload_to_memory_def] >> preserve_outputs_tac [])
  >- (PURE_REWRITE_TAC [compile_iload_to_memory_def] >> preserve_outputs_tac [])
  >- (simp[compile_gep_to_memory_def] >> preserve_outputs_tac []) >>
  PURE_REWRITE_TAC [compile_gep_to_memory_def] >> preserve_outputs_tac []
QED

Triviality output_state_memory_moves:
  (!is_ctor imm src loc sz words_in. ^(inst [alpha |-> ``:operand``] preserves_outputs) reserved
    (compile_ensure_in_memory src loc sz words_in is_ctor imm)) /\
  (!off word n size imm. ^(inst [alpha |-> ``:operand``] preserves_outputs) reserved
    (compile_load_immutable_ctor off word n size imm)) /\
  (!src dst. ^(inst [alpha |-> ``:unit``] preserves_outputs) reserved
    (compile_store_bytestring src dst)) /\
  (!src dst n. ^(inst [alpha |-> ``:unit``] preserves_outputs) reserved (compile_code_to_memory src dst n)) /\
  (!src loc b imm. ^(inst [alpha |-> ``:operand``] preserves_outputs) reserved
    (compile_bytestring_length b imm src loc))
Proof
  BETA_TAC >> rpt conj_tac
  >- (ntac 6 gen_tac >> Cases_on `loc` >> simp[compile_ensure_in_memory_def] >>
      preserve_outputs_tac (CONJUNCTS output_state_word_copy @
        CONJUNCTS output_state_context_words @ CONJUNCTS output_state_immutable_copies))
  >- (ntac 5 gen_tac >> Cases_on `imm` >> simp[compile_load_immutable_ctor_def] >>
      preserve_outputs_tac (CONJUNCTS output_state_context_words @
        CONJUNCTS output_state_immutable_copies)) >>
  PURE_REWRITE_TAC [compile_store_bytestring_def, compile_code_to_memory_def,
    compile_word_copy_loop_def, compile_word_copy_loop_op_def, compile_bytestring_length_def] >>
  preserve_outputs_tac (output_state_word_copy_loop ::
    CONJUNCTS output_state_context_offsets @ CONJUNCTS output_state_context_ptr)
QED

val preserves_unit_outputs = inst [alpha |-> ``:unit``] preserves_outputs;
val memory_outputs = CONJUNCTS output_state_context_words @
  CONJUNCTS output_state_context_offsets @ CONJUNCTS output_state_memory_moves;

Triviality output_state_typed_memory:
  (!ce dst dt src sty reserved.
    ^preserves_unit_outputs reserved (compile_store_memory_typed ce dst dt src sty)) /\
  (!ce dst src dts sts doff soff reserved.
    ^preserves_unit_outputs reserved (compile_typed_copy_fields ce dst src dts sts doff soff)) /\
  (!ce dst dt src sty n reserved.
    ^preserves_unit_outputs reserved (compile_copy_sarray_typed ce dst dt src sty n)) /\
  (!ce dst dt cap src sty reserved.
    ^preserves_unit_outputs reserved (compile_copy_dynarray_typed ce dst dt cap src sty)) /\
  (!ce dst src dfs sfs doff soff reserved.
    ^preserves_unit_outputs reserved (compile_struct_typed_copy ce dst src dfs sfs doff soff))
Proof
  BETA_TAC >> ho_match_mp_tac compile_store_memory_typed_ind >> rpt conj_tac >>
  REPEAT strip_compiler_args_tac >>
  PURE_ONCE_REWRITE_TAC [compile_store_memory_typed_def] >>
  preserve_outputs_tac memory_outputs >>
  pairarg_tac >>
  pop_assum (fn th => assume_tac th >> PURE_REWRITE_TAC [th, pairTheory.UNCURRY_DEF]) >>
  BETA_TAC >>
  preserve_outputs_tac memory_outputs
QED

Triviality output_state_store_memory:
  ^preserves_unit_outputs reserved (compile_store_memory ce src dst dt sty)
Proof
  BETA_TAC >> PURE_REWRITE_TAC [compile_store_memory_def] >>
  preserve_outputs_tac (CONJUNCTS output_state_typed_memory @ memory_outputs)
QED

Theorem comp_bind_return_value:
  comp_bind (comp_return x) k = k x
Proof
  simp[FUN_EQ_THM, comp_bind_def, comp_return_def]
QED

val slot_loop_expansions = [begin_slot_loop_def, comp_ignore_bind_def,
  comp_bind_assoc, comp_bind_return_value, end_slot_loop_def,
  pairTheory.FST, pairTheory.UNCURRY_DEF, LET_THM];

Triviality output_state_clear_slot_words:
  !n slot off reserved.
    ^preserves_unit_outputs reserved (clear_slot_words store_op slot off n)
Proof
  BETA_TAC >> Induct >> PURE_REWRITE_TAC [clear_slot_words_def] >>
  preserve_outputs_tac []
QED

Triviality output_state_clear_slots:
  (!ce slot ty store_op reserved.
    ^preserves_unit_outputs reserved (compile_store_empty_slots ce slot ty store_op)) /\
  (!ce slot tys off store_op reserved.
    ^preserves_unit_outputs reserved (compile_clear_slot_members ce slot tys off store_op))
Proof
  BETA_TAC >> ho_match_mp_tac compile_store_empty_slots_ind >> rpt conj_tac >>
  REPEAT strip_compiler_args_tac >>
  PURE_ONCE_REWRITE_TAC [compile_store_empty_slots_def] >>
  REPEAT (CHANGED_TAC (PURE_REWRITE_TAC slot_loop_expansions >> BETA_TAC)) >>
  preserve_outputs_tac [output_state_clear_slot_words]
QED

Triviality output_state_store_slots:
  (!ce src slot ty transient reserved.
    ^preserves_unit_outputs reserved (compile_store_slots ce src slot ty transient)) /\
  (!ce src slot members mo so transient reserved.
    ^preserves_unit_outputs reserved (compile_store_slots_members ce src slot members mo so transient)) /\
  (!ce src slot elem n transient reserved.
    ^preserves_unit_outputs reserved (compile_copy_elements_to_slots ce src slot elem n transient))
Proof
  BETA_TAC >> ho_match_mp_tac compile_store_slots_ind >> rpt conj_tac >>
  REPEAT strip_compiler_args_tac >>
  PURE_ONCE_REWRITE_TAC [compile_store_slots_def] >>
  REPEAT (CHANGED_TAC (PURE_REWRITE_TAC ([compile_bytestring_word_count_def,
    compile_word_copy_loop_op_def] @ slot_loop_expansions) >> BETA_TAC)) >>
  preserve_outputs_tac (output_state_word_copy_loop :: CONJUNCTS output_state_word_copy @ memory_outputs)
QED

val preserves_operand_outputs = inst [alpha |-> ``:operand``] preserves_outputs;

Triviality output_state_abi_encode_helpers:
  (!dst src. ^preserves_operand_outputs reserved (compile_abi_encode_static dst src)) /\
  (!dst src info. ^preserves_operand_outputs reserved (compile_abi_encode_static_info dst src info)) /\
  (!dst src info asz msz len. ^preserves_operand_outputs reserved
    (compile_abi_encode_dyn_static_loop dst src info asz msz len))
Proof
  BETA_TAC >> rpt conj_tac
  >- (PURE_REWRITE_TAC [compile_abi_encode_static_def] >> preserve_outputs_tac [])
  >- (ntac 3 gen_tac >> Cases_on `info` >>
      simp[compile_abi_encode_static_info_def, compile_abi_encode_static_def] >>
      preserve_outputs_tac []) >>
  PURE_REWRITE_TAC [compile_abi_encode_dyn_static_loop_def] >>
  preserve_outputs_tac (CONJUNCTS output_state_context_words) >>
  Cases_on `info` >> simp[compile_abi_encode_static_info_def, compile_abi_encode_static_def] >>
  preserve_outputs_tac []
QED

Triviality output_state_abi_encode:
  (!dst cp ci dyn off dp reserved. ^preserves_operand_outputs reserved
    (compile_abi_encode_child dst cp ci dyn off dp)) /\
  (!dst src info reserved. ^preserves_operand_outputs reserved
    (compile_abi_encode_to_buf dst src info)) /\
  (!dst src elems so ho dp reserved. ^preserves_operand_outputs reserved
    (compile_abi_encode_complex_elems dst src elems so ho dp)) /\
  (!dst src ei asz msz len reserved. ^preserves_operand_outputs reserved
    (compile_abi_encode_dyn_loop dst src ei asz msz len))
Proof
  BETA_TAC >> ho_match_mp_tac compile_abi_encode_child_ind >> rpt conj_tac >>
  REPEAT strip_compiler_args_tac >>
  PURE_ONCE_REWRITE_TAC [compile_abi_encode_child_def]
  >- preserve_outputs_tac (CONJUNCTS output_state_abi_encode_helpers @ memory_outputs)
  >- preserve_outputs_tac (CONJUNCTS output_state_abi_encode_helpers @ memory_outputs)
  >- preserve_outputs_tac (CONJUNCTS output_state_abi_encode_helpers @ memory_outputs)
  >- preserve_outputs_tac (CONJUNCTS output_state_abi_encode_helpers @ memory_outputs)
  >- (preserve_outputs_tac (CONJUNCTS output_state_abi_encode_helpers @ memory_outputs) >>
      FIRST_ASSUM guarded_induction_hypothesis >> simp[] >>
      qexists_tac `dyn_ptr_alloc` >> simp[])
  >- preserve_outputs_tac (CONJUNCTS output_state_abi_encode_helpers @ memory_outputs)
  >- preserve_outputs_with_tac [
        FIRST_ASSUM (fn th => solve_output_tac (guarded_induction_hypothesis th >>
          simp[] >> TRY (qexists_tac `dyn_ptr_alloc` >> simp[])))]
      (CONJUNCTS output_state_abi_encode_helpers @ memory_outputs) >>
  preserve_outputs_tac (CONJUNCTS output_state_abi_encode_helpers @ memory_outputs)
QED

Triviality output_state_abi_clamp:
  !v c. ^preserves_unit_outputs reserved (compile_abi_clamp_basetype v c)
Proof
  BETA_TAC >> ntac 2 gen_tac >> Cases_on `c` >>
  simp[compile_abi_clamp_basetype_def, compile_abi_int_clamp_def, compile_abi_bytes_clamp_def] >>
  preserve_outputs_tac []
QED

Triviality output_state_abi_decode_helpers:
  (!src dst opc clamp. ^preserves_unit_outputs reserved
    (compile_abi_decode_static src dst opc (\v. compile_abi_clamp_basetype v clamp))) /\
  (!bop pos. ^preserves_operand_outputs reserved (compile_abi_dec_addr bop pos)) /\
  (!start finish hi. ^preserves_unit_outputs reserved (compile_abi_decode_range_check start finish hi)) /\
  (!finish hi. ^preserves_unit_outputs reserved (compile_abi_decode_end_check finish hi)) /\
  (!src dyn off opc bop hi. ^preserves_operand_outputs reserved
    (compile_getelemptr_abi src dyn off opc bop hi)) /\
  (!opc bop elem src hi sz. ^preserves_operand_outputs reserved
    (compile_abi_decode_dyn_elem_ptr opc bop elem src hi sz))
Proof
  BETA_TAC >> rpt conj_tac >>
  PURE_REWRITE_TAC [compile_abi_decode_static_def, compile_abi_dec_addr_def,
    compile_abi_decode_range_check_def, compile_getelemptr_abi_def,
    compile_abi_decode_dyn_elem_ptr_def, compile_abi_decode_ptr_bound_def,
    compile_abi_decode_end_check_def] >>
  preserve_outputs_tac [output_state_abi_clamp]
QED

Triviality output_state_abi_copy_case:
  ^preserves_unit_outputs reserved
    (case opc of CALLDATALOAD => emit_void CALLDATACOPY args
       | DLOAD => emit_void DLOADBYTES args | _ => emit_void MCOPY args)
Proof
  BETA_TAC >> Cases_on `opc` >> simp[] >>
  MATCH_ACCEPT_TAC (BETA_RULE (el 2 (CONJUNCTS output_state_primitives)))
QED

val abi_decode_outputs = output_state_abi_copy_case ::
  CONJUNCTS output_state_abi_decode_helpers @ CONJUNCTS output_state_context_words;

Triviality output_state_abi_decode:
  (!dst src opc bop hi info reserved. ^preserves_unit_outputs reserved
    (compile_abi_decode_to_buf dst src opc bop hi info)) /\
  (!dst src opc bop hi elems ao vo reserved. ^preserves_unit_outputs reserved
    (compile_abi_decode_complex_elems dst src opc bop hi elems ao vo)) /\
  (!dst src opc bop hi ei asz msz ip cnt reserved. ^preserves_unit_outputs reserved
    (compile_abi_decode_dyn_loop dst src opc bop hi ei asz msz ip cnt))
Proof
  BETA_TAC >> ho_match_mp_tac compile_abi_decode_to_buf_ind >> rpt conj_tac >>
  REPEAT strip_compiler_args_tac >>
  PURE_ONCE_REWRITE_TAC [compile_abi_decode_to_buf_def]
  >- preserve_outputs_tac abi_decode_outputs
  >- preserve_outputs_tac abi_decode_outputs
  >- (preserve_outputs_tac abi_decode_outputs >>
      FIRST_ASSUM guarded_induction_hypothesis >> simp[] >>
      qexists_tac `i_ptr_alloc` >>
      RULE_ASSUM_TAC (REWRITE_RULE [DE_MORGAN_THM, NOT_CLAUSES]) >> simp[])
  >- preserve_outputs_tac abi_decode_outputs >>
  preserve_outputs_tac (abi_decode_outputs @ memory_outputs)
QED

val context_outputs = output_state_store_memory :: memory_outputs @
  CONJUNCTS output_state_context_ptr @ CONJUNCTS output_state_store_slots @
  CONJUNCTS output_state_clear_slots;

Triviality output_state_unwrap:
  ^preserves_operand_outputs reserved (unwrap_value ce vv)
Proof
  BETA_TAC >> Cases_on `vv` >> simp[unwrap_value_def] >>
  preserve_outputs_tac context_outputs
QED

Triviality output_state_lower_value:
  (!ce ty e. ^(inst [alpha |-> ``:vyper_value``] preserves_outputs) reserved (cfn ce ty e)) ==>
  (!ce ty e. ^preserves_operand_outputs reserved (lower_value cfn ce ty e)) /\
  (!ce ty e. ^(inst [alpha |-> ``:operand # data_location option``] preserves_outputs) reserved
    (lower_value_with_loc cfn ce ty e)) /\
  (!ce es. ^(inst [alpha |-> ``:vyper_value list``] preserves_outputs) reserved
    (compile_multi_vvs cfn ce es))
Proof
  BETA_TAC >> disch_then ASSUME_TAC >> rpt conj_tac
  >- (PURE_REWRITE_TAC [lower_value_def] >> preserve_outputs_tac [output_state_unwrap])
  >- (PURE_REWRITE_TAC [lower_value_with_loc_def] >> preserve_outputs_tac [output_state_unwrap]) >>
  gen_tac >> Induct >> PURE_REWRITE_TAC [compile_multi_vvs_def] >>
  preserve_outputs_tac []
QED

Triviality output_state_stage_internal_args:
  (!ce ty e. ^(inst [alpha |-> ``:vyper_value``] preserves_outputs) reserved (cfn ce ty e)) ==>
  !ce es flags tys. ^(inst [alpha |-> ``:operand list``] preserves_outputs) reserved
    (compile_stage_intcall_args cfn ce es flags tys)
Proof
  BETA_TAC >> disch_then ASSUME_TAC >> gen_tac >> Induct
  >- (PURE_REWRITE_TAC [compile_stage_intcall_args_def] >> preserve_outputs_tac []) >>
  ntac 3 gen_tac >> Cases_on `flags`
  >- (Cases_on `tys` >> PURE_ONCE_REWRITE_TAC [compile_stage_intcall_args_def] >>
      preserve_outputs_tac [output_state_unwrap]) >>
  rename1 `compile_stage_intcall_args cfn ce (e::es) (flag::flags)` >>
  Cases_on `tys` >> Cases_on `flag` >> PURE_ONCE_REWRITE_TAC [compile_stage_intcall_args_def] >>
  preserve_outputs_tac (output_state_unwrap :: context_outputs)
QED

Triviality output_state_dynarray_operations:
  (!ce base v ws es dt sty cap prim loc. ^preserves_unit_outputs reserved
    (compile_dynarray_append ce base v ws es dt sty cap prim loc)) /\
  (!base ws es ctor imm loc. ^preserves_operand_outputs reserved
    (compile_dynarray_pop base ws es ctor imm loc)) /\
  (!base off. ^preserves_operand_outputs reserved (compile_tuple_subscript base off)) /\
  (!ops buf off. ^preserves_unit_outputs reserved (store_multi_results buf ops off)) /\
  (!items ce buf off. ^preserves_unit_outputs reserved (compile_extcall_store_values ce items buf off))
Proof
  BETA_TAC >> rpt conj_tac
  >- (PURE_REWRITE_TAC [compile_dynarray_append_def] >>
      preserve_outputs_tac (context_outputs @ CONJUNCTS output_state_immutable_copies))
  >- (PURE_REWRITE_TAC [compile_dynarray_pop_def] >> preserve_outputs_tac context_outputs)
  >- (PURE_REWRITE_TAC [compile_tuple_subscript_def] >> preserve_outputs_tac [])
  >- (Induct >> PURE_REWRITE_TAC [store_multi_results_def] >> preserve_outputs_tac []) >>
  Induct
  >- (PURE_REWRITE_TAC [compile_extcall_store_values_def] >> preserve_outputs_tac []) >>
  gen_tac >> PairCases_on `h` >>
  PURE_REWRITE_TAC [compile_extcall_store_values_def] >>
  preserve_outputs_tac (output_state_unwrap :: context_outputs)
QED

val merge_names = ``\vs:string option list. {v | MEM (SOME v) vs}``;

Triviality merge_names_clauses:
  ^merge_names [] = {} /\
  ^merge_names (NONE::vs) = ^merge_names vs /\
  ^merge_names (SOME v::vs) = v INSERT (^merge_names vs)
Proof
  simp[EXTENSION] >> metis_tac[]
QED

Triviality output_state_merge_else_edge:
  !xs ys reserved (k:string option list -> 'a compiler).
    (!vs. ^preserves_outputs (reserved UNION (^merge_names vs)) (k vs)) ==>
    ^preserves_outputs reserved (comp_bind (merge_else_edge xs ys) k)
Proof
  BETA_TAC >> Induct
  >- (PURE_REWRITE_TAC [merge_else_edge_def, comp_bind_return_value] >>
      REPEAT strip_compiler_args_tac >> first_x_assum (qspec_then `[]` mp_tac) >>
      PURE_REWRITE_TAC [BETA_RULE (cj 1 merge_names_clauses), UNION_EMPTY] >>
      disch_then ACCEPT_TAC) >>
  ntac 2 gen_tac >> Cases_on `ys` >>
  PURE_ONCE_REWRITE_TAC [merge_else_edge_def]
  >- (PURE_REWRITE_TAC [comp_bind_return_value] >>
      REPEAT strip_compiler_args_tac >> first_x_assum (qspec_then `[]` mp_tac) >>
      PURE_REWRITE_TAC [BETA_RULE (cj 1 merge_names_clauses), UNION_EMPTY] >>
      disch_then ACCEPT_TAC) >>
  REPEAT strip_compiler_args_tac >>
  rename1 `if a = b then _ else _` >> Cases_on `a = b` >>
  pop_assum (fn th => PURE_REWRITE_TAC [th, REFL_CLAUSE, COND_CLAUSES]) >>
  REPEAT (CHANGED_TAC (PURE_REWRITE_TAC [comp_bind_assoc, comp_bind_return_value,
    comp_ignore_bind_def] >> BETA_TAC))
  >- (FIRST_ASSUM guarded_induction_hypothesis >> Q.X_GEN_TAC `vs` >> BETA_TAC >>
      qpat_x_assum `!vs st. _ ==> _` (qspec_then `NONE::vs` mp_tac) >>
      PURE_REWRITE_TAC [BETA_RULE (cj 2 merge_names_clauses)] >> disch_then ACCEPT_TAC) >>
  ho_match_mp_tac (BETA_RULE output_state_reserving_bind) >> Q.X_GEN_TAC `v` >>
  PURE_REWRITE_TAC [comp_ignore_bind_def, comp_bind_assoc, comp_bind_return_value] >> BETA_TAC >>
  (ho_match_mp_tac (BETA_RULE output_state_bind) >> conj_tac)
  >- (ho_match_mp_tac (BETA_RULE output_state_emit_inst) >> simp[]) >>
  gen_tac >> FIRST_ASSUM guarded_induction_hypothesis >> Q.X_GEN_TAC `vs` >> BETA_TAC >>
  qpat_x_assum `!vs st. _ ==> _` (qspec_then `SOME v::vs` mp_tac) >>
  `reserved UNION (v INSERT {w | MEM (SOME w) vs}) =
     (v INSERT reserved) UNION {w | MEM (SOME w) vs}`
    by (simp[EXTENSION] >> metis_tac[]) >>
  ASM_REWRITE_TAC [BETA_RULE (cj 3 merge_names_clauses)]
QED

Triviality output_state_merge_then_edge:
  !vs xs reserved.
    (^merge_names vs) SUBSET reserved ==>
    ^preserves_unit_outputs reserved (merge_then_edge vs xs)
Proof
  BETA_TAC >> Induct
  >- (gen_tac >> Cases_on `xs` >> PURE_REWRITE_TAC [merge_then_edge_def] >> preserve_outputs_tac []) >>
  ntac 2 gen_tac >> Cases_on `xs` >> Cases_on `h` >>
  PURE_ONCE_REWRITE_TAC [merge_then_edge_def] >>
  PURE_REWRITE_TAC [BETA_RULE merge_names_clauses, INSERT_SUBSET] >>
  preserve_outputs_tac []
QED

Theorem comp_bind_pair:
  comp_bind m k st = UNCURRY k (m st)
Proof
  Cases_on `m st` >> simp[comp_bind_def, LET_THM]
QED

Triviality output_state_unchanged:
  ^preserves_outputs reserved (\st. (x st, st))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> PURE_REWRITE_TAC [SND] >> REWRITE_TAC []
QED

Triviality output_state_ifexp_arm:
  ^preserves_operand_outputs reserved (compile_ifexp_arm ce ty aty vv)
Proof
  BETA_TAC >> PURE_REWRITE_TAC [compile_ifexp_arm_def] >>
  preserve_outputs_tac (output_state_unwrap :: output_state_store_memory :: context_outputs)
QED

val preserves_vv_outputs = inst [alpha |-> ``:vyper_value``] preserves_outputs;

Triviality output_state_lower_value_single:
  ^preserves_vv_outputs reserved (cfn ce ty e) ==>
  ^preserves_operand_outputs reserved (lower_value cfn ce ty e)
Proof
  BETA_TAC >> PURE_REWRITE_TAC [lower_value_def] >> preserve_outputs_tac [output_state_unwrap]
QED

Triviality output_state_ifexp:
  (!reserved. ^preserves_vv_outputs reserved (cfn ce (BaseT BoolT) c)) /\
  (!reserved. ^preserves_vv_outputs reserved (cfn ce ty a)) /\
  (!reserved. ^preserves_vv_outputs reserved (cfn ce ty b)) ==>
  ^preserves_vv_outputs reserved (compile_expr_body cfn bfn tfn ce ty (IfExp t c a b))
Proof
  BETA_TAC >> strip_tac >>
  PURE_REWRITE_TAC [compile_expr_body_def, vyperASTTheory.expr_case_def,
    vyperASTTheory.expr_type_def, LET_THM, GSYM comp_bind_pair] >> BETA_TAC >>
  let
    val lemmas = [output_state_ifexp_arm]
    val bind = (ho_match_mp_tac (BETA_RULE output_state_bind) >> conj_tac) >|
      [ALL_TAC, gen_tac >> BETA_TAC]
  in
    REPEAT (FIRST [FIRST_ASSUM MATCH_ACCEPT_TAC,
      ho_match_mp_tac (BETA_RULE output_state_merge_else_edge) >> gen_tac >> BETA_TAC,
      ho_match_mp_tac (BETA_RULE output_state_reserving_bind) >> gen_tac >> BETA_TAC,
      bind,
      split_action_tac,
      CHANGED_TAC (PURE_REWRITE_TAC [comp_ignore_bind_def] >> BETA_TAC),
      ho_match_mp_tac (BETA_RULE output_state_merge_then_edge) >> simp[SUBSET_DEF],
      ho_match_mp_tac (BETA_RULE output_state_unchanged),
      ho_match_mp_tac (BETA_RULE output_state_lower_value_single) >> FIRST_ASSUM MATCH_ACCEPT_TAC,
      preserve_outputs_tac lemmas >> NO_TAC])
  end >>
  Cases_on `is_word_type t` >> ASM_REWRITE_TAC [COND_CLAUSES, SND]
QED

Triviality output_state_array_membership_loop:
  (!op reserved. ^preserves_operand_outputs reserved (loader op)) ==>
  ^preserves_operand_outputs reserved
    (compile_array_membership_loop needle arr len sz off loader bound is_in)
Proof
  BETA_TAC >> PURE_REWRITE_TAC [compile_array_membership_loop_def] >>
  preserve_outputs_tac []
QED

Triviality output_state_array_membership:
  ^preserves_operand_outputs reserved (compile_var_array_membership ce needle arr rhs is_in)
Proof
  BETA_TAC >> PURE_REWRITE_TAC [compile_var_array_membership_def] >>
  preserve_outputs_tac context_outputs >>
  ho_match_mp_tac (BETA_RULE output_state_array_membership_loop) >>
  preserve_outputs_tac context_outputs
QED

Triviality output_state_string_digits:
  ^preserves_operand_outputs reserved (compile_uint2str v digits sz)
Proof
  BETA_TAC >> PURE_REWRITE_TAC [compile_uint2str_def] >> preserve_outputs_tac context_outputs
QED

Triviality output_state_bool_chain:
  !es. result IN reserved /\
    (!e. MEM e es ==> ^preserves_vv_outputs reserved (cfn ce (BaseT BoolT) e)) ==>
    ^preserves_unit_outputs reserved (compile_bool_chain_ops cfn ce is_and result exit es)
Proof
  BETA_TAC >> Induct
  >- (PURE_REWRITE_TAC [compile_bool_chain_ops_def] >> preserve_outputs_tac []) >>
  Q.X_GEN_TAC `e` >> REPEAT strip_compiler_args_tac >>
  `^preserves_operand_outputs reserved (lower_value cfn ce (BaseT BoolT) e)` by
    (BETA_TAC >> ho_match_mp_tac (BETA_RULE output_state_lower_value_single) >>
     first_x_assum match_mp_tac >> simp[]) >>
  `^preserves_unit_outputs reserved (compile_bool_chain_ops cfn ce is_and result exit es)` by
    (BETA_TAC >> FIRST_ASSUM guarded_induction_hypothesis >> conj_tac >- first_assum ACCEPT_TAC >>
     gen_tac >> disch_tac >> first_x_assum match_mp_tac >> simp[]) >>
  RULE_ASSUM_TAC BETA_RULE >> Cases_on `es` >> PURE_ONCE_REWRITE_TAC [compile_bool_chain_ops_def] >>
  preserve_outputs_tac []
QED

Triviality output_state_arithmetic_checks:
  (!v ty. ^preserves_unit_outputs reserved (compile_clamp v ty)) /\
  (!x y res sg bits. ^preserves_unit_outputs reserved (compile_mul_overflow_check x y res sg bits)) /\
  (!x y c. ^preserves_operand_outputs reserved (compile_select c x y)) /\
  (!v ty. ^preserves_operand_outputs reserved (wrap_truncate v ty))
Proof
  BETA_TAC >> rpt conj_tac >> REPEAT strip_compiler_args_tac
  >- (PURE_REWRITE_TAC [compile_clamp_def, LET_THM] >>
      Cases_on `type_bounds ty` >> ASM_REWRITE_TAC [pairTheory.UNCURRY_DEF] >>
      preserve_outputs_tac [])
  >- (PURE_REWRITE_TAC [compile_mul_overflow_check_def] >> preserve_outputs_tac [])
  >- (PURE_REWRITE_TAC [compile_select_def] >> preserve_outputs_tac []) >>
  PURE_REWRITE_TAC [wrap_truncate_def] >> preserve_outputs_tac []
QED

Triviality output_state_clamp_and_return:
  ^preserves_operand_outputs reserved (clamp_and_return v ty)
Proof
  BETA_TAC >> PURE_REWRITE_TAC [clamp_and_return_def] >>
  preserve_outputs_tac (CONJUNCTS output_state_arithmetic_checks)
QED

val arithmetic_checks = output_state_clamp_and_return :: CONJUNCTS output_state_arithmetic_checks;

Triviality output_state_invalid_operand:
  ^preserves_operand_outputs reserved (comp_ignore_bind (emit_inst INVALID [] []) (comp_return (Lit 0w)))
Proof
  BETA_TAC >> preserve_outputs_tac []
QED

Triviality output_state_safe_arithmetic:
  (!x y ty. ^preserves_operand_outputs reserved (compile_safe_add x y ty)) /\
  (!x y ty. ^preserves_operand_outputs reserved (compile_safe_sub x y ty)) /\
  (!x y ty. ^preserves_operand_outputs reserved (compile_safe_mul x y ty)) /\
  (!x y ty. ^preserves_operand_outputs reserved (compile_safe_div x y ty)) /\
  (!x y d ty. ^preserves_operand_outputs reserved (compile_safe_decimal_div x y d ty)) /\
  (!x y ty. ^preserves_operand_outputs reserved (compile_safe_mod x y ty)) /\
  (!x y ty bl el. ^preserves_operand_outputs reserved (compile_safe_pow x y ty bl el)) /\
  (!cmp x y ty. ^preserves_operand_outputs reserved (compile_compare cmp x y ty))
Proof
  BETA_TAC >> rpt conj_tac >> REPEAT strip_compiler_args_tac
  >- (PURE_REWRITE_TAC [compile_safe_add_def] >> preserve_outputs_tac arithmetic_checks)
  >- (PURE_REWRITE_TAC [compile_safe_sub_def] >> preserve_outputs_tac arithmetic_checks)
  >- (PURE_REWRITE_TAC [compile_safe_mul_def] >> preserve_outputs_tac arithmetic_checks)
  >- (PURE_REWRITE_TAC [compile_safe_div_def] >> preserve_outputs_tac arithmetic_checks)
  >- (PURE_REWRITE_TAC [compile_safe_decimal_div_def] >> preserve_outputs_tac arithmetic_checks)
  >- (PURE_REWRITE_TAC [compile_safe_mod_def] >> preserve_outputs_tac arithmetic_checks)
  >- (Cases_on `bl` >> Cases_on `el` >> PURE_REWRITE_TAC [compile_safe_pow_def] >> preserve_outputs_tac arithmetic_checks) >>
  Cases_on `cmp` >>
  PURE_REWRITE_TAC [compile_compare_def, LET_THM, vyperASTTheory.binop_case_def] >>
  (MATCH_ACCEPT_TAC (BETA_RULE output_state_invalid_operand) ORELSE ALL_TAC) >>
  preserve_outputs_tac []
QED

Triviality output_state_binop:
  ^preserves_operand_outputs reserved (compile_binop op x y ty bl el)
Proof
  BETA_TAC >> Cases_on `op` >> PURE_REWRITE_TAC [compile_binop_def, LET_THM, vyperASTTheory.binop_case_def] >>
  preserve_outputs_tac (CONJUNCTS output_state_safe_arithmetic @
    CONJUNCTS output_state_arithmetic_checks)
QED

val preserves_buffer_outputs = inst [alpha |-> ``:buffer``] preserves_outputs;
val preserves_pair_outputs = inst [alpha |-> ``:operand # operand``] preserves_outputs;

Triviality output_state_zero_words:
  !n buf. ^preserves_unit_outputs reserved (compile_zero_words buf n)
Proof
  BETA_TAC >> Induct >> PURE_REWRITE_TAC [compile_zero_words_def] >> preserve_outputs_tac []
QED

Triviality output_state_simple_builtins:
  (!ctor imm p loc. ^preserves_operand_outputs reserved (compile_builtin_len ctor imm p loc)) /\
  ^preserves_operand_outputs reserved compile_builtin_calldatasize /\
  ^preserves_operand_outputs reserved compile_builtin_empty_prim /\
  (!sz lens. ^preserves_buffer_outputs reserved (compile_builtin_empty_complex sz lens)) /\
  (!a b u. ^preserves_operand_outputs reserved (compile_builtin_min a b u)) /\
  (!a b u. ^preserves_operand_outputs reserved (compile_builtin_max a b u)) /\
  (!a. ^preserves_operand_outputs reserved (compile_builtin_abs a))
Proof
  BETA_TAC >> rpt conj_tac >> REPEAT strip_compiler_args_tac >>
  PURE_REWRITE_TAC [compile_builtin_len_def, compile_builtin_calldatasize_def, compile_builtin_empty_prim_def,
    compile_builtin_empty_complex_def, compile_builtin_min_def, compile_builtin_max_def,
    compile_builtin_abs_def] >>
  preserve_outputs_tac (output_state_zero_words :: arithmetic_checks @ context_outputs)
QED

Triviality output_state_builtin_math:
  (!x y bits sg. ^preserves_operand_outputs reserved (compile_unsafe_add x y bits sg)) /\
  (!x y bits sg. ^preserves_operand_outputs reserved (compile_unsafe_sub x y bits sg)) /\
  (!x y bits sg. ^preserves_operand_outputs reserved (compile_unsafe_mul x y bits sg)) /\
  (!x y bits sg. ^preserves_operand_outputs reserved (compile_unsafe_div x y bits sg)) /\
  (!x y. ^preserves_operand_outputs reserved (compile_pow_mod256 x y)) /\
  (!x y z. ^preserves_operand_outputs reserved (compile_addmod x y z)) /\
  (!x y z. ^preserves_operand_outputs reserved (compile_mulmod x y z)) /\
  (!x y sg sa. ^preserves_operand_outputs reserved (compile_shift x y sg sa))
Proof
  BETA_TAC >> rpt conj_tac >> REPEAT strip_compiler_args_tac >>
  PURE_REWRITE_TAC [compile_unsafe_add_def, compile_unsafe_sub_def, compile_unsafe_mul_def,
    compile_unsafe_div_def, compile_pow_mod256_def, compile_addmod_def,
    compile_mulmod_def, compile_shift_def, compile_unsafe_binop_def] >>
  preserve_outputs_tac arithmetic_checks
QED

Triviality output_state_builtin_misc:
  (!h v r s. ^preserves_operand_outputs reserved (compile_ecrecover h v r s)) /\
  (!v w. ^preserves_operand_outputs reserved (compile_ecadd_points v w)) /\
  (!v s. ^preserves_operand_outputs reserved (compile_ecmul_point v s)) /\
  (!n. ^preserves_operand_outputs reserved (compile_blockhash n)) /\
  (!n. ^preserves_operand_outputs reserved (compile_blobhash n)) /\
  (!v d. ^preserves_operand_outputs reserved (compile_floor v d)) /\
  (!v d. ^preserves_operand_outputs reserved (compile_ceil v d)) /\
  (!v e sg. ^preserves_operand_outputs reserved (compile_as_wei_value_int v e sg)) /\
  (!v e d. ^preserves_operand_outputs reserved (compile_as_wei_value_decimal v e d))
Proof
  BETA_TAC >> rpt conj_tac >> REPEAT strip_compiler_args_tac >>
  PURE_REWRITE_TAC [compile_ecrecover_def, compile_ecadd_points_def, compile_ecmul_point_def,
    compile_blockhash_def, compile_blobhash_def, compile_floor_def,
    compile_ceil_def, compile_as_wei_value_int_def, compile_as_wei_value_decimal_def,
    compile_ecadd_def, compile_ecmul_def] >>
  preserve_outputs_tac (arithmetic_checks @ context_outputs)
QED

Triviality output_state_hashing:
  (!v. ^preserves_operand_outputs reserved (compile_keccak256_word v)) /\
  (!p. ^preserves_operand_outputs reserved (compile_keccak256_bytes p)) /\
  (!v m. ^preserves_operand_outputs reserved (compile_keccak256_bytesm v m)) /\
  (!v. ^preserves_operand_outputs reserved (compile_sha256_word v)) /\
  (!p. ^preserves_operand_outputs reserved (compile_sha256_bytes p)) /\
  (!v m. ^preserves_operand_outputs reserved (compile_sha256_bytesm v m))
Proof
  BETA_TAC >> rpt conj_tac >> REPEAT strip_compiler_args_tac >>
  PURE_REWRITE_TAC [compile_keccak256_word_def, compile_keccak256_bytes_def, compile_keccak256_bytesm_def,
    compile_sha256_word_def, compile_sha256_bytes_def, compile_sha256_bytesm_def] >>
  preserve_outputs_tac context_outputs
QED

Triviality output_state_byte_helpers:
  (!start len src. ^preserves_unit_outputs reserved (compile_assert_slice_bounds start len src)) /\
  (!p. ^preserves_pair_outputs reserved (compile_bytestring_src p)) /\
  (!sz. ^preserves_pair_outputs reserved (compile_slice_out_buf sz)) /\
  (!len p start. ^preserves_operand_outputs reserved (compile_extract32_load len p start))
Proof
  BETA_TAC >> rpt conj_tac >> REPEAT strip_compiler_args_tac >>
  PURE_REWRITE_TAC [compile_assert_slice_bounds_def, compile_bytestring_src_def, compile_slice_out_buf_def,
    compile_extract32_load_def] >>
  preserve_outputs_tac context_outputs
QED

Triviality output_state_byte_slices:
  (!len p start n sz. ^preserves_operand_outputs reserved (compile_slice_data len p start n sz)) /\
  (!start n sz. ^preserves_operand_outputs reserved (compile_slice_calldata start n sz)) /\
  (!start n sz. ^preserves_operand_outputs reserved (compile_slice_code start n sz)) /\
  (!addr start n sz. ^preserves_operand_outputs reserved (compile_slice_extcode addr start n sz))
Proof
  BETA_TAC >> rpt conj_tac >> REPEAT strip_compiler_args_tac >>
  PURE_REWRITE_TAC [compile_slice_data_def, compile_slice_calldata_def, compile_slice_code_def,
    compile_slice_extcode_def] >>
  preserve_outputs_tac (CONJUNCTS output_state_byte_helpers @ context_outputs) >>
  Cases_on `v:operand # operand` >>
  PURE_REWRITE_TAC [pairTheory.UNCURRY_DEF] >> BETA_TAC >> preserve_outputs_tac []
QED

Triviality output_state_system_builtins:
  ^preserves_pair_outputs reserved compile_msg_data_to_memory /\
  (!dst v gas. ^preserves_unit_outputs reserved (compile_send dst v gas)) /\
  (!p. ^preserves_unit_outputs reserved (compile_raw_revert p)) /\
  (!dst. ^preserves_unit_outputs reserved (compile_selfdestruct dst))
Proof
  BETA_TAC >> rpt conj_tac >> REPEAT strip_compiler_args_tac >>
  PURE_REWRITE_TAC [compile_msg_data_to_memory_def, compile_send_def, compile_raw_revert_def,
    compile_selfdestruct_def] >>
  preserve_outputs_tac context_outputs
QED

fun package_outputs_tac packaged =
  qpat_x_assum `extract_context_with_internals entry internal_fns st1 = SOME (ctx,data)`
    (fn extracted =>
      let
        val rule = PART_MATCH (fst o dest_conj o fst o dest_imp)
          (BETA_RULE package_outputs) (concl extracted)
      in
        assume_tac extracted >>
        mp_tac (Q.INST [`unit` |-> `<| cu_context := ^packaged; cu_data_segment := [] |>`] rule)
      end);

val preserves_ordinary_outputs =
  subst [``protected:string set`` |-> ``{}:string set``] preserves_outputs;

Triviality output_state_run_lowering:
  ^(inst [alpha |-> ``:unit``] preserves_ordinary_outputs) {}
    (compile_generate_runtime selectors external_fns internal_fns fallback
      rpolicy.rpol_frontend_dispatch buckets metadata dense entry_info) /\
  run_lowering selectors external_fns internal_fns fallback rpolicy
    buckets metadata dense entry_info entry = SOME unit ==>
  ^packaged_outputs unit
Proof
  BETA_TAC >> strip_tac >>
  qpat_x_assum `run_lowering _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp[run_lowering_def] >> pairarg_tac >> gvs[AllCaseEqs()] >> strip_tac >> gvs[] >>
  `ctx_inst_ids_distinct ctx` by metis_tac[lowering_context_ok_static_integrity] >>
  first_x_assum (qspec_then `initial_compile_state entry` mp_tac) >>
  simp[initial_compile_state_insts] >> strip_tac >>
  package_outputs_tac ``ctx:venom_context`` >> simp[] >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> REWRITE_TAC []
QED

Triviality output_state_run_grouped_lowering:
  ^(inst [alpha |-> ``:unit``] preserves_ordinary_outputs) {}
    (compile_generate_grouped_runtime groups internal_fns fallback) /\
  run_grouped_lowering groups internal_fns fallback rpolicy entry = SOME unit ==>
  ^packaged_outputs unit
Proof
  BETA_TAC >> strip_tac >>
  qpat_x_assum `run_grouped_lowering _ _ _ _ _ = _` mp_tac >>
  simp[run_grouped_lowering_def] >> pairarg_tac >> gvs[AllCaseEqs()] >> strip_tac >> gvs[] >>
  `ctx_inst_ids_distinct ctx` by metis_tac[lowering_context_ok_static_integrity] >>
  first_x_assum (qspec_then `initial_compile_state entry` mp_tac) >>
  simp[initial_compile_state_insts] >> strip_tac >>
  package_outputs_tac ``ctx:venom_context`` >> simp[] >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> REWRITE_TAC []
QED

Triviality output_state_run_deploy_lowering:
  ^(inst [alpha |-> ``:unit``] preserves_ordinary_outputs) {}
    (compile_generate_deploy has_ctor (LENGTH bytecode) imm ctor_args data_size
      internal_fns ce stmts pay nr nk ut) /\
  run_deploy_lowering has_ctor rpolicy bytecode imm ctor_args data_size internal_fns
    ce stmts pay nr nk ut entry = SOME unit ==>
  ^packaged_outputs unit
Proof
  BETA_TAC >> strip_tac >>
  qpat_x_assum `run_deploy_lowering _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp[run_deploy_lowering_def] >> pairarg_tac >> gvs[AllCaseEqs()] >> strip_tac >> gvs[] >>
  drule lowering_context_ok_static_integrity >>
  simp[ctx_inst_ids_distinct_def, install_immutable_reservation_def] >> strip_tac >>
  first_x_assum (qspec_then `initial_compile_state entry` mp_tac) >>
  simp[initial_compile_state_insts] >> strip_tac >>
  package_outputs_tac ``install_immutable_reservation imm ctx`` >>
  simp[ctx_inst_ids_distinct_def, install_immutable_reservation_def] >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> REWRITE_TAC []
QED

Triviality output_state_internal_call:
  (!ce ty e. ^preserves_vv_outputs reserved (cfn ce ty e)) ==>
  ^preserves_vv_outputs reserved (compile_call cfn ce rt ty (IntCall is_internal id) args dflt)
Proof
  BETA_TAC >> strip_tac >>
  first_assum (assume_tac o MATCH_MP (BETA_RULE output_state_stage_internal_args)) >>
  PURE_REWRITE_TAC [compile_call_def, LET_THM] >>
  namedCases_on `ce.ce_func_info (nsid_to_string id)` ["n sz flags"] >>
  REPEAT (CHANGED_TAC
    (ASM_REWRITE_TAC [pairTheory.UNCURRY_DEF, GSYM comp_bind_pair] >> BETA_TAC)) >>
  Cases_on `n > 0` >> Cases_on `sz > 0` >>
  REPEAT (CHANGED_TAC (ASM_REWRITE_TAC [COND_CLAUSES, pairTheory.UNCURRY_DEF,
    GSYM comp_bind_pair] >> BETA_TAC)) >>
  preserve_outputs_tac (CONJUNCTS output_state_dynarray_operations @ context_outputs) >>
  TRY (Cases_on `return_buf:buffer option`) >> PURE_REWRITE_TAC [optionTheory.option_case_def] >>
  preserve_outputs_tac (CONJUNCTS output_state_dynarray_operations) >>
  PURE_REWRITE_TAC [optionTheory.option_case_def, SND] >> REWRITE_TAC []
QED

Triviality output_state_byte_chunks:
  !p bs off. ^preserves_unit_outputs reserved (compile_store_byte_chunks p bs off)
Proof
  BETA_TAC >> recInduct compile_store_byte_chunks_ind >> conj_tac >>
  REPEAT strip_compiler_args_tac >> PURE_ONCE_REWRITE_TAC [compile_store_byte_chunks_def] >>
  preserve_outputs_tac []
QED

Triviality output_state_bytelike_literal:
  ^preserves_buffer_outputs reserved (compile_bytelike_literal bs n)
Proof
  BETA_TAC >> PURE_REWRITE_TAC [compile_bytelike_literal_def] >>
  preserve_outputs_tac (output_state_byte_chunks :: context_outputs)
QED

Triviality output_state_literal:
  ^preserves_vv_outputs reserved (compile_literal_vv ty lit)
Proof
  BETA_TAC >> Cases_on `lit` >>
  PURE_REWRITE_TAC [compile_literal_vv_def] >>
  TRY (rename1 `compile_literal_vv _ (BoolL b) _` >> Cases_on `b`) >>
  PURE_REWRITE_TAC [compile_literal_vv_def] >>
  preserve_outputs_tac [output_state_bytelike_literal]
QED

Triviality output_state_name:
  ^preserves_vv_outputs reserved (compile_name_vv ce ty id)
Proof
  BETA_TAC >> PURE_REWRITE_TAC [compile_name_vv_def] >> preserve_outputs_tac []
QED

Triviality output_state_value_conversions:
  (!ce ty vv. ^preserves_operand_outputs reserved (compile_materialize_vv ce ty vv)) /\
  (!v dst src. ^preserves_operand_outputs reserved (compile_bytestring_widen_copy dst v src))
Proof
  BETA_TAC >> rpt conj_tac >> REPEAT strip_compiler_args_tac >>
  PURE_REWRITE_TAC [compile_materialize_vv_def, compile_bytestring_widen_copy_def] >>
  preserve_outputs_tac (output_state_unwrap :: context_outputs)
QED

Triviality output_state_snapshot:
  ^preserves_vv_outputs reserved (compile_snapshot_vv ce copy vv)
Proof
  BETA_TAC >> PURE_REWRITE_TAC [compile_snapshot_vv_def] >>
  preserve_outputs_tac (output_state_unwrap :: CONJUNCTS output_state_value_conversions)
QED

Triviality output_state_aggregate_addresses:
  (!p. ^preserves_operand_outputs reserved (compile_bytestring_hash p)) /\
  (!p q. ^preserves_operand_outputs reserved (compile_mapping_subscript p q)) /\
  (!v fixed. ^preserves_operand_outputs reserved (compile_keccak256_key v fixed)) /\
  (!p i dyn n ws sz sg ctor imm loc. ^preserves_operand_outputs reserved
    (compile_array_subscript p i dyn n ws sz sg (compile_ptr_load ctor imm loc)))
Proof
  BETA_TAC >> rpt conj_tac >> REPEAT strip_compiler_args_tac >>
  PURE_REWRITE_TAC [compile_bytestring_hash_def, compile_mapping_subscript_def,
    compile_keccak256_key_def, compile_array_subscript_def] >>
  preserve_outputs_tac context_outputs
QED

fun derive_outputs rule (goal as (asm, _)) =
  EVERY (map assume_tac (List.concat (map CONJUNCTS
    (mapfilter (MATCH_MP (BETA_RULE rule) o ASSUME) asm)))) goal;

Triviality output_state_mapping_key:
  ^preserves_vv_outputs reserved (cfn ce (expr_type e) e) ==>
  !kt. ^preserves_operand_outputs reserved (lower_mapping_key cfn ce kt e)
Proof
  BETA_TAC >> strip_tac >>
  derive_outputs output_state_lower_value_single >>
  gen_tac >> PURE_REWRITE_TAC [lower_mapping_key_def] >>
  preserve_outputs_tac (CONJUNCTS output_state_aggregate_addresses)
QED

Triviality output_state_attribute:
  ^preserves_vv_outputs reserved (cfn ce ty e) ==>
  ^preserves_vv_outputs reserved (compile_attribute cfn ce rt ty e fld)
Proof
  BETA_TAC >> PURE_REWRITE_TAC [compile_attribute_def] >> preserve_outputs_tac []
QED

Triviality output_state_subscript:
  ^preserves_vv_outputs reserved (cfn ce ty e) /\
  ^preserves_vv_outputs reserved (cfn ce ty idx) /\
  ^preserves_vv_outputs reserved (cfn ce (expr_type idx) idx) ==>
  ^preserves_vv_outputs reserved (compile_subscript cfn ce rt ty e idx)
Proof
  BETA_TAC >> strip_tac >>
  derive_outputs output_state_lower_value_single >>
  derive_outputs output_state_mapping_key >>
  PURE_REWRITE_TAC [compile_subscript_def] >>
  preserve_outputs_tac (output_state_snapshot :: CONJUNCTS output_state_aggregate_addresses @
    CONJUNCTS output_state_dynarray_operations)
QED

val compiler_callback_outputs = ``\reserved (cfn:compile_env -> type -> expr -> vyper_value compiler).
  !ce ty e. ^preserves_vv_outputs reserved (cfn ce ty e)``;
val preserves_operands_outputs = inst [alpha |-> ``:operand list``] preserves_outputs;

Triviality output_state_multi_exprs:
  ^compiler_callback_outputs reserved cfn ==>
  !es ce. ^preserves_operands_outputs reserved (compile_multi_exprs cfn ce es)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >> derive_outputs output_state_lower_value >>
  Induct >> PURE_ONCE_REWRITE_TAC [compile_multi_exprs_def] >> preserve_outputs_tac []
QED

Triviality output_state_tuple:
  ^compiler_callback_outputs reserved cfn ==>
  !es ce tys buf off. ^preserves_operand_outputs reserved (compile_make_tuple cfn ce es tys buf off)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >> Induct
  >- (PURE_REWRITE_TAC [compile_make_tuple_def] >> preserve_outputs_tac []) >>
  ntac 3 gen_tac >> Cases_on `tys` >> PURE_ONCE_REWRITE_TAC [compile_make_tuple_def] >>
  preserve_outputs_tac (output_state_unwrap :: context_outputs)
QED

Triviality output_state_array_elements:
  ^compiler_callback_outputs reserved cfn ==>
  !es ce ty sz len buf idx. ^preserves_operand_outputs reserved
    (compile_make_array_elems cfn ce es ty sz len buf idx)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >> Induct >>
  PURE_ONCE_REWRITE_TAC [compile_make_array_elems_def] >>
  preserve_outputs_tac (output_state_unwrap :: context_outputs)
QED

Triviality output_state_array:
  ^compiler_callback_outputs reserved cfn ==>
  !es ce ty sz len buf. ^preserves_operand_outputs reserved
    (compile_make_array cfn ce es ty sz len buf)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >> derive_outputs output_state_array_elements >>
  PURE_REWRITE_TAC [compile_make_array_def] >> preserve_outputs_tac []
QED

Triviality output_state_concat:
  ^compiler_callback_outputs reserved cfn ==>
  !es ce dst infos off. ^preserves_unit_outputs reserved (compile_concat cfn ce es dst infos off)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >> derive_outputs output_state_lower_value >>
  Induct >- (PURE_REWRITE_TAC [compile_concat_def] >> preserve_outputs_tac []) >>
  ntac 3 gen_tac >> Cases_on `infos`
  >- (PURE_REWRITE_TAC [compile_concat_def] >> preserve_outputs_tac []) >>
  PairCases_on `h'` >> PURE_ONCE_REWRITE_TAC [compile_concat_def] >> preserve_outputs_tac []
QED

Triviality output_state_struct_literal:
  ^compiler_callback_outputs reserved cfn ==>
  !flds ce ty p off. ^preserves_operand_outputs reserved (compile_struct_lit cfn ce ty flds p off)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >> Induct
  >- (PURE_REWRITE_TAC [compile_struct_lit_def] >> preserve_outputs_tac []) >>
  gen_tac >> PairCases_on `h` >> PURE_ONCE_REWRITE_TAC [compile_struct_lit_def] >>
  preserve_outputs_tac (output_state_unwrap :: context_outputs)
QED

Triviality output_state_invalid_expr:
  ^preserves_vv_outputs reserved (invalid_expr_call ty)
Proof
  BETA_TAC >> PURE_REWRITE_TAC [invalid_expr_call_def, LET_THM, GSYM comp_bind_pair] >>
  preserve_outputs_tac [] >> PURE_REWRITE_TAC [SND] >> REWRITE_TAC []
QED

val builtin_callback_outputs = ``\bfn.
  !(ce:compile_env) (rt:type) (ty:type) bi args reserved. ^preserves_vv_outputs reserved (bfn ce rt ty (bi:builtin) (args:expr list))``;
val type_builtin_callback_outputs = ``\tfn.
  !(ce:compile_env) (rt:type) (ty:type) tb (out:type) args reserved. ^preserves_vv_outputs reserved
    (tfn ce rt ty (tb:type_builtin) out (args:expr list))``;

fun action_output_rule th =
  let
    val instantiated = SPEC_ALL th
    val (premise, _) = dest_imp (concl instantiated)
    val checked = SPEC_ALL (UNDISCH instantiated)
    val (state_ok, _) = dest_imp (concl checked)
  in
    DISCH (mk_conj (premise, state_ok))
      (PROVE_HYP (CONJUNCT1 (ASSUME (mk_conj (premise, state_ok))))
        (MP checked (CONJUNCT2 (ASSUME (mk_conj (premise, state_ok))))))
  end;

Triviality output_state_expr_from_bodies:
  (!cfn bfn tfn ce ty e reserved.
     (!r. ^compiler_callback_outputs r cfn) /\
     ^builtin_callback_outputs bfn /\ ^type_builtin_callback_outputs tfn ==>
     ^preserves_vv_outputs reserved (compile_expr_body cfn bfn tfn ce ty e)) /\
  (!cfn ce rt ty bi args reserved.
     (!r. ^compiler_callback_outputs r cfn) ==>
     ^preserves_vv_outputs reserved (compile_builtin_dispatch_body cfn ce rt ty bi args)) /\
  (!cfn ce rt ty tb out args reserved.
     ^compiler_callback_outputs reserved cfn ==>
     ^preserves_vv_outputs reserved (compile_type_builtin_dispatch_body cfn ce rt ty tb out args)) ==>
  (!ce ty e st reserved. ^output_state_ok reserved st ==>
    ^output_state_ok reserved (SND (compile_expr ce ty e st))) /\
  (!ce rt ty bi args st reserved. ^output_state_ok reserved st ==>
    ^output_state_ok reserved (SND (compile_builtin_dispatch ce rt ty bi args st))) /\
  (!ce rt ty tb out args st reserved. ^output_state_ok reserved st ==>
    ^output_state_ok reserved (SND (compile_type_builtin_dispatch ce rt ty tb out args st)))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
  ho_match_mp_tac compile_expr_raw_ind >> rpt conj_tac >> rpt gen_tac >> strip_tac >>
  PURE_ONCE_REWRITE_TAC [compile_expr_raw_def] >> BETA_TAC >> PURE_REWRITE_TAC [COND_CLAUSES] >>
  gen_tac >> disch_tac >>
  FIRST_ASSUM (fn th => match_mp_tac (action_output_rule th)) >>
  ASM_REWRITE_TAC [] >>
  rpt conj_tac >> rpt gen_tac >>
  PURE_REWRITE_TAC [expr_child_callback_def, builtin_child_callback_def,
    type_child_callback_def] >> BETA_TAC >>
  REPEAT (FIRST [IF_CASES_TAC, CHANGED_TAC (PURE_REWRITE_TAC [COND_CLAUSES])]) >>
  disch_tac >>
  FIRST [match_mp_tac (SPEC_ALL (BETA_RULE output_state_invalid_expr)) >>
         first_assum ACCEPT_TAC,
    FIRST_ASSUM (fn th =>
      match_mp_tac (action_output_rule th) >> ASM_REWRITE_TAC [NOT_CLAUSES, AND_CLAUSES])]
QED

Theorem expression_result_states:
  SND (as_stack_val ty p) = SND p /\ SND (as_ptr_val ty loc p) = SND p
Proof
  Cases_on `p` >> simp[as_stack_val_def, as_ptr_val_def]
QED

fun split_pair_result_tac (goal as (_, concl)) =
  let
    val (_, body) = dest_forall concl
    val result = snd (dest_imp body)
    val action = rand (find_term (fn t => is_comb t andalso same_const (rator t) ``SND``) result)
    fun split expression =
      if is_cond expression then (#1 (dest_cond expression), [COND_CLAUSES])
      else (let val (_, scrutinee, _) = TypeBase.dest_case expression in
        (scrutinee, [TypeBase.case_def_of (type_of scrutinee)])
      end handle HOL_ERR err =>
        case strip_comb expression of
          (operator, [_, input]) =>
            if same_const operator ``UNCURRY`` then split input else raise HOL_ERR err
        | _ => raise HOL_ERR err)
    val (scrutinee, rules) = split action
  in
    (Cases_on `^scrutinee` >> ASM_REWRITE_TAC rules) goal
  end handle HOL_ERR _ => NO_TAC goal;

fun split_bound_pair_tac (goal as (_, concl)) =
  let
    val (operator, args) = strip_comb (preserving_action concl)
    val _::pair::_ = args
  in
    if same_const operator ``UNCURRY`` andalso is_var pair then
      (Cases_on `^pair` >> PURE_REWRITE_TAC [pairTheory.UNCURRY_DEF] >> BETA_TAC) goal
    else NO_TAC goal
  end handle HOL_ERR _ => NO_TAC goal | Bind => NO_TAC goal;

fun body_outputs_with_tac steps lemmas =
  REPEAT (FIRST [CHANGED_TAC (preserve_outputs_with_tac steps lemmas),
    CHANGED_TAC (PURE_REWRITE_TAC [expression_result_states, LET_THM,
      GSYM comp_bind_pair, pairTheory.UNCURRY_DEF] >> BETA_TAC),
    split_pair_result_tac,
    split_bound_pair_tac,
    CHANGED_TAC (PURE_REWRITE_TAC [SND] >> REWRITE_TAC [])]);

fun body_outputs_tac lemmas = body_outputs_with_tac [] lemmas;

Triviality output_state_modular_names:
  (!ce rt aty a bty b mty m. ^preserves_vv_outputs reserved
    (compile_addmod_names ce rt aty a bty b mty m)) /\
  (!ce rt aty a bty b mty m. ^preserves_vv_outputs reserved
    (compile_mulmod_names ce rt aty a bty b mty m)) /\
  (!ce rt aty a bty b. ^preserves_vv_outputs reserved
    (compile_powmod256_names ce rt aty a bty b))
Proof
  BETA_TAC >> rpt conj_tac >> REPEAT strip_compiler_args_tac >>
  PURE_REWRITE_TAC [compile_addmod_names_def, compile_mulmod_names_def, compile_powmod256_names_def] >>
  body_outputs_tac (output_state_name :: output_state_unwrap :: CONJUNCTS output_state_builtin_math)
QED

Triviality output_state_small_builtin_dispatch:
  (!item. ^preserves_operand_outputs reserved (compile_env_var item)) /\
  (!v ty ce. ^preserves_operand_outputs reserved (compile_invert v ty ce)) /\
  (!v ty. ^preserves_operand_outputs reserved (compile_neg v ty))
Proof
  BETA_TAC >> rpt conj_tac >> REPEAT strip_compiler_args_tac
  >- (Cases_on `item` >> PURE_REWRITE_TAC [compile_env_var_def] >> preserve_outputs_tac [])
  >- (Cases_on `ty` >> PURE_REWRITE_TAC [compile_invert_def] >> preserve_outputs_tac []) >>
  Cases_on `type_bounds ty` >>
  ASM_REWRITE_TAC [compile_neg_def, LET_THM, pairTheory.UNCURRY_DEF] >> preserve_outputs_tac []
QED

Triviality output_state_address_accessor:
  ^compiler_callback_outputs reserved cfn ==>
  !ce e item. ^preserves_operand_outputs reserved (compile_acc cfn ce e item)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >> derive_outputs output_state_lower_value >>
  ntac 3 gen_tac >> Cases_on `item` >> PURE_REWRITE_TAC [compile_acc_def] >> body_outputs_tac []
QED

Triviality output_state_membership_eqs:
  !es v. ^preserves_operands_outputs reserved (emit_membership_eqs v es)
Proof
  BETA_TAC >> Induct >> PURE_ONCE_REWRITE_TAC [emit_membership_eqs_def] >> preserve_outputs_tac []
QED

Triviality output_state_membership_folds:
  (!es v. ^preserves_operand_outputs reserved (fold_membership_or v es)) /\
  (!es v. ^preserves_operand_outputs reserved (fold_membership_and v es))
Proof
  BETA_TAC >> conj_tac >> Induct >>
  PURE_ONCE_REWRITE_TAC [fold_membership_or_def, fold_membership_and_def] >> preserve_outputs_tac []
QED

Triviality output_state_list_membership:
  (!v es. ^preserves_operand_outputs reserved (compile_list_membership_in v es)) /\
  (!v es. ^preserves_operand_outputs reserved (compile_list_membership_notin v es))
Proof
  BETA_TAC >> conj_tac >> REPEAT strip_compiler_args_tac >>
  PURE_REWRITE_TAC [compile_list_membership_in_def, compile_list_membership_notin_def] >>
  preserve_outputs_tac (output_state_membership_eqs :: CONJUNCTS output_state_membership_folds)
QED

Triviality output_state_method_id:
  ^preserves_operand_outputs reserved (compile_method_id_runtime ty v fixed)
Proof
  BETA_TAC >> PURE_REWRITE_TAC [compile_method_id_runtime_def, compile_method_id_hash_def] >>
  preserve_outputs_tac (CONJUNCTS output_state_hashing @ context_outputs) >>
  Cases_on `ty` >> PURE_REWRITE_TAC [compile_method_id_hash_def] >>
  TRY (rename1 `compile_method_id_hash (BaseT b) _ _` >> Cases_on `b`) >>
  PURE_REWRITE_TAC [compile_method_id_hash_def] >>
  TRY (rename1 `compile_method_id_hash (BaseT (BytesT b)) _ _` >> Cases_on `b`) >>
  PURE_REWRITE_TAC [compile_method_id_hash_def] >> preserve_outputs_tac (CONJUNCTS output_state_hashing)
QED

Triviality output_state_bool_chain_callback:
  ^compiler_callback_outputs reserved cfn /\ result IN reserved ==>
  ^preserves_unit_outputs reserved (compile_bool_chain_ops cfn ce is_and result exit es)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
  match_mp_tac (BETA_RULE output_state_bool_chain) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  gen_tac >> disch_tac >> first_assum MATCH_ACCEPT_TAC
QED

val builtin_outputs = [output_state_binop, output_state_literal, output_state_string_digits,
    output_state_method_id, output_state_unwrap, output_state_array_membership] @
  context_outputs @ List.concat (map CONJUNCTS [output_state_aggregate_addresses,
    output_state_small_builtin_dispatch, output_state_list_membership,
    output_state_simple_builtins, output_state_builtin_math, output_state_builtin_misc,
    output_state_hashing, output_state_byte_helpers, output_state_byte_slices]);

Triviality array_literal_case:
  (case expr of Builtin _ (MakeArray _ _) elems => on_array elems | _ => other) =
  case (case expr of Builtin _ (MakeArray _ _) elems => SOME elems | _ => NONE) of
    SOME elems => on_array elems
  | NONE => other
Proof
  Cases_on `expr` >> simp[] >>
  rename1 `vyperAST$builtin_CASE builtin` >> Cases_on `builtin` >> simp[]
QED

Triviality output_state_builtin_body:
  (!r. ^compiler_callback_outputs r cfn) ==>
  !ce rt ty bi args. ^preserves_vv_outputs reserved (compile_builtin_dispatch_body cfn ce rt ty bi args)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
  first_assum (qspec_then `reserved:string -> bool` assume_tac) >>
  EVERY (map derive_outputs [output_state_lower_value, output_state_address_accessor,
    output_state_tuple, output_state_array, output_state_multi_exprs, output_state_concat]) >>
  ntac 4 gen_tac >> Cases_on `bi` >>
  PURE_REWRITE_TAC [compile_builtin_dispatch_body_def, vyperASTTheory.builtin_case_def]
  >- (body_outputs_tac builtin_outputs)
  >- (body_outputs_tac builtin_outputs)
  >- (body_outputs_tac builtin_outputs)
  >- (body_outputs_tac builtin_outputs)
  >- (body_outputs_tac builtin_outputs)
  >- (body_outputs_tac builtin_outputs)
  >- (body_outputs_tac builtin_outputs)
  >- (body_outputs_tac builtin_outputs)
  >- (body_outputs_tac builtin_outputs)
  >- (body_outputs_tac builtin_outputs)
  >- (body_outputs_tac builtin_outputs)
  >- (body_outputs_tac builtin_outputs)
  >- (body_outputs_tac builtin_outputs)
  >- (body_outputs_tac builtin_outputs)
  >- (body_outputs_tac builtin_outputs)
  >- (body_outputs_tac builtin_outputs)
  >- (body_outputs_tac builtin_outputs)
  >- (gen_tac >> PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >> split_pair_result_tac
      >- (Ho_Rewrite.PURE_ONCE_REWRITE_TAC [array_literal_case] >>
          body_outputs_tac builtin_outputs) >>
      body_outputs_tac builtin_outputs)
  >- (body_outputs_tac builtin_outputs)
  >- (body_outputs_tac builtin_outputs)
  >- (body_outputs_tac builtin_outputs)
  >- (body_outputs_tac builtin_outputs)
  >- (body_outputs_tac builtin_outputs)
  >- (body_outputs_tac builtin_outputs)
  >- (body_outputs_tac builtin_outputs)
  >- (body_outputs_tac builtin_outputs)
  >- (body_outputs_tac builtin_outputs)
  >- (body_outputs_tac builtin_outputs)
  >- (body_outputs_tac builtin_outputs >>
      match_mp_tac (BETA_RULE output_state_bool_chain_callback) >>
      conj_tac >- first_assum MATCH_ACCEPT_TAC >> simp[]) >>
  body_outputs_tac builtin_outputs
QED

Triviality output_state_external_args:
  ^compiler_callback_outputs reserved cfn ==>
  !es ce kw tys. ^(inst [alpha |-> ``:vyper_value list``] preserves_outputs) reserved
    (compile_ext_call_args cfn ce kw tys es)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >> Induct
  >- (gen_tac >> gen_tac >> Cases_on `tys` >>
      PURE_REWRITE_TAC [compile_ext_call_args_def] >> preserve_outputs_tac []) >>
  ntac 3 gen_tac >> Cases_on `tys` >> PURE_ONCE_REWRITE_TAC [compile_ext_call_args_def] >>
  preserve_outputs_tac [output_state_snapshot]
QED

Triviality output_state_abi_encode_rows:
  !rows ce dst cursor off. ^preserves_unit_outputs reserved
    (compile_abi_encode_value_rows ce dst cursor off rows)
Proof
  BETA_TAC >> Induct
  >- (PURE_REWRITE_TAC [compile_abi_encode_value_rows_def] >> preserve_outputs_tac []) >>
  gen_tac >> PairCases_on `h` >> PURE_ONCE_REWRITE_TAC [compile_abi_encode_value_rows_def] >>
  preserve_outputs_tac (output_state_unwrap :: CONJUNCTS output_state_abi_encode @ context_outputs)
QED

Triviality output_state_abi_encode_payload:
  ^preserves_operand_outputs reserved (compile_abi_encode_payload ce single vals tys dst)
Proof
  BETA_TAC >> PURE_REWRITE_TAC [compile_abi_encode_payload_def, compile_abi_encode_values_to_buf_def] >>
  preserve_outputs_tac (output_state_abi_encode_rows :: output_state_unwrap ::
    CONJUNCTS output_state_abi_encode @ context_outputs)
QED

Triviality output_state_abi_encode_builtin:
  (!dst. ^preserves_operand_outputs reserved (encode_cb dst)) ==>
  ^preserves_operand_outputs reserved (lower_abi_encode mid n encode_cb)
Proof
  BETA_TAC >> PURE_REWRITE_TAC [lower_abi_encode_def] >> preserve_outputs_tac context_outputs
QED

Triviality output_state_abi_decode_builtin:
  ^preserves_operand_outputs reserved (lower_abi_decode data info mins maxs sz)
Proof
  BETA_TAC >> PURE_REWRITE_TAC [lower_abi_decode_def] >>
  preserve_outputs_tac (CONJUNCTS output_state_abi_decode @ context_outputs)
QED

Triviality output_state_type_conversion:
  ^preserves_operand_outputs reserved (compile_type_convert v cv)
Proof
  BETA_TAC >> Cases_on `cv` >>
  PURE_REWRITE_TAC [compile_type_convert_def, compile_int_clamp_def, load_bytestring_as_word_def] >>
  body_outputs_tac []
QED

Triviality output_state_clamp_basetype:
  ^preserves_operand_outputs reserved (compile_clamp_basetype v ty)
Proof
  BETA_TAC >> Cases_on `ty` >> PURE_REWRITE_TAC [compile_clamp_basetype_def] >>
  TRY (rename1 `compile_clamp_basetype _ (BaseT b) _` >> Cases_on `b`) >>
  PURE_REWRITE_TAC [compile_clamp_basetype_def] >>
  TRY (rename1 `compile_clamp_basetype _ (BaseT (BytesT b)) _` >> Cases_on `b`) >>
  PURE_REWRITE_TAC [compile_clamp_basetype_def] >> preserve_outputs_tac arithmetic_checks
QED

val type_builtin_outputs = [output_state_abi_decode_builtin,
  output_state_type_conversion, output_state_clamp_basetype, output_state_unwrap] @
  List.concat (map CONJUNCTS [output_state_simple_builtins,
    output_state_value_conversions, output_state_byte_helpers]);

Triviality output_state_type_builtin_body:
  ^compiler_callback_outputs reserved cfn ==>
  !ce rt ty tb out args. ^preserves_vv_outputs reserved
    (compile_type_builtin_dispatch_body cfn ce rt ty tb out args)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
  derive_outputs output_state_lower_value >> derive_outputs output_state_external_args >>
  ntac 4 gen_tac >> Cases_on `tb` >>
  PURE_REWRITE_TAC [compile_type_builtin_dispatch_body_def, vyperASTTheory.type_builtin_case_def,
    compile_abi_encode_args_def] >>
  body_outputs_tac type_builtin_outputs >>
  FIRST [rename1 `type_bounds out` >> Cases_on `type_bounds out` >>
         ASM_REWRITE_TAC [pairTheory.UNCURRY_DEF, SND] >> body_outputs_tac [],
    ho_match_mp_tac (BETA_RULE output_state_abi_encode_builtin) >> gen_tac >>
    MATCH_ACCEPT_TAC (BETA_RULE output_state_abi_encode_payload)]
QED

Triviality output_state_external_arg_encoding:
  ^preserves_operand_outputs reserved (compile_abi_encode_values_to_buf ce dst rows)
Proof
  BETA_TAC >> PURE_REWRITE_TAC [compile_abi_encode_values_to_buf_def] >>
  preserve_outputs_tac (output_state_abi_encode_rows :: context_outputs)
QED

Triviality output_state_external_return_helpers:
  (!addr. ^preserves_unit_outputs reserved (compile_extcodesize_check addr)) /\
  (!minsz maxsz. ^preserves_operand_outputs reserved (compile_return_value_decode minsz maxsz))
Proof
  BETA_TAC >> conj_tac >> REPEAT strip_compiler_args_tac >>
  PURE_REWRITE_TAC [compile_extcodesize_check_def, compile_return_value_decode_def] >>
  preserve_outputs_tac arithmetic_checks
QED

Triviality output_state_default_return:
  ^preserves_operand_outputs reserved
    (compile_default_return_path ce retty default_ty buf dst v addr skip minsz maxsz info)
Proof
  BETA_TAC >> PURE_REWRITE_TAC [compile_default_return_path_def] >>
  preserve_outputs_tac (CONJUNCTS output_state_external_return_helpers @
    CONJUNCTS output_state_abi_decode @ context_outputs)
QED

Triviality output_state_external_call_finish:
  ^preserves_operand_outputs reserved
    (compile_external_call_kwargs ce addr vals tys asz mid rsz minsz msz static
      value gas skip dflt default_v retty default_ty info)
Proof
  BETA_TAC >> PURE_REWRITE_TAC [compile_external_call_kwargs_def] >>
  preserve_outputs_tac (output_state_external_arg_encoding :: output_state_default_return ::
    CONJUNCTS output_state_external_return_helpers @ CONJUNCTS output_state_abi_decode @ context_outputs)
QED

Triviality output_state_external_kwarg:
  ^compiler_callback_outputs reserved cfn ==>
  !ce ty k e. ^(inst [alpha |-> ``:operand # type``] preserves_outputs) reserved
    (compile_ext_call_kwarg cfn ce ty k e)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >> derive_outputs output_state_lower_value >>
  PURE_REWRITE_TAC [compile_ext_call_kwarg_def] >>
  preserve_outputs_tac (CONJUNCTS output_state_value_conversions)
QED

Triviality output_state_external_kwargs:
  ^compiler_callback_outputs reserved cfn ==>
  !ks ce ty es. ^(inst [alpha |-> ``:operand option # operand option # (operand # type) option``]
    preserves_outputs) reserved (compile_ext_call_kwargs cfn ce ty ks es)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >> derive_outputs output_state_external_kwarg >>
  Induct >- (PURE_REWRITE_TAC [compile_ext_call_kwargs_def] >> preserve_outputs_tac []) >>
  ntac 4 gen_tac >> Cases_on `es` >>
  PURE_ONCE_REWRITE_TAC [compile_ext_call_kwargs_def] >> body_outputs_tac []
QED

Triviality output_state_raw_call_finish:
  (!n. ^preserves_pair_outputs reserved (compile_raw_call_outbuf n)) /\
  (!addr p len gas value ct n rof out ptr. ^preserves_operand_outputs reserved
    (compile_raw_call_finish addr p len gas value ct n rof out ptr))
Proof
  BETA_TAC >> conj_tac >> REPEAT strip_compiler_args_tac >>
  PURE_REWRITE_TAC [compile_raw_call_outbuf_def, compile_raw_call_finish_def] >>
  preserve_outputs_tac (arithmetic_checks @ context_outputs)
QED

Triviality output_state_check_create:
  ^preserves_operand_outputs reserved (compile_check_create_result opnd rof)
Proof
  BETA_TAC >> PURE_REWRITE_TAC [compile_check_create_result_def] >>
  preserve_outputs_tac context_outputs
QED

Triviality output_state_create_emits:
  (!ptr len value salt rof. ^preserves_operand_outputs reserved
     (compile_create_dispatch ptr len value salt rof)) /\
  (!target. ^preserves_operand_outputs reserved (compile_create_proxy_buf target)) /\
  (!target value salt rof. ^preserves_operand_outputs reserved
     (compile_create_copy target value salt rof)) /\
  (!lit target off. ^preserves_operand_outputs reserved
     (compile_create_blueprint_check lit target off)) /\
  (!target value salt off len ptr argslen rof. ^preserves_operand_outputs reserved
     (compile_create_blueprint_append target value salt off len ptr argslen rof)) /\
  (!ce vv ty. ^preserves_operand_outputs reserved (compile_create_snapshot ce vv ty))
Proof
  BETA_TAC >> rpt conj_tac >> REPEAT strip_compiler_args_tac >>
  PURE_REWRITE_TAC [compile_create_dispatch_def, compile_create_proxy_buf_def,
    compile_create_copy_def, compile_create_blueprint_check_def,
    compile_create_blueprint_append_def, compile_create_snapshot_def] >>
  preserve_outputs_tac (output_state_check_create :: CONJUNCTS output_state_word_copy @
    CONJUNCTS output_state_immutable_copies @ context_outputs)
QED

Triviality output_state_create_salt:
  ^compiler_callback_outputs reserved cfn ==>
  !opt ce. ^(inst [alpha |-> ``:operand option``] preserves_outputs) reserved
    (compile_create_salt cfn ce opt)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >> derive_outputs output_state_lower_value >>
  Cases >> PURE_REWRITE_TAC [compile_create_salt_def] >> preserve_outputs_tac []
QED

Triviality output_state_create_ctor_args:
  ^compiler_callback_outputs reserved cfn ==>
  !es ce. ^(inst [alpha |-> ``:vyper_value list``] preserves_outputs) reserved
    (compile_create_ctor_args cfn ce es)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >> Induct >>
  PURE_ONCE_REWRITE_TAC [compile_create_ctor_args_def] >>
  preserve_outputs_tac [output_state_snapshot]
QED

Triviality output_state_create_blueprint_args:
  ^compiler_callback_outputs reserved cfn ==>
  !args ce raw later. ^preserves_pair_outputs reserved
    (compile_create_blueprint_args cfn ce raw later args)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
  derive_outputs output_state_create_ctor_args >>
  PURE_REWRITE_TAC [compile_create_blueprint_args_def] >>
  body_outputs_tac (output_state_snapshot :: output_state_unwrap ::
    output_state_external_arg_encoding :: context_outputs)
QED

Triviality output_state_raw_create:
  ^compiler_callback_outputs reserved cfn ==>
  !ce bc value args salt rof. ^preserves_operand_outputs reserved
    (compile_raw_create cfn ce bc value args salt rof)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >> derive_outputs output_state_lower_value >>
  derive_outputs output_state_create_ctor_args >> derive_outputs output_state_create_salt >>
  PURE_REWRITE_TAC [compile_raw_create_def] >>
  body_outputs_tac (output_state_external_arg_encoding ::
    CONJUNCTS output_state_create_emits @ context_outputs)
QED

Triviality output_state_create_call:
  ^compiler_callback_outputs reserved cfn ==>
  !ce kind has_salt rof args. ^preserves_operand_outputs reserved
    (compile_create_call cfn ce kind has_salt rof args)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >> derive_outputs output_state_lower_value >>
  derive_outputs output_state_raw_create >> derive_outputs output_state_create_salt >>
  derive_outputs output_state_create_blueprint_args >>
  PURE_REWRITE_TAC [compile_create_call_def] >>
  body_outputs_tac (CONJUNCTS output_state_create_emits)
QED

val call_steps = body_outputs_tac
  (output_state_external_call_finish :: CONJUNCTS output_state_raw_call_finish @
   CONJUNCTS output_state_system_builtins @ context_outputs);
val unfold_call = PURE_REWRITE_TAC [compile_call_def, listTheory.list_case_def] >> BETA_TAC;
val call_arg_cases = namedCases_on `args` ["", "arg rest"];
val call_two_arg_cases = call_arg_cases >> TRY (namedCases_on `rest` ["", "arg2 more"]);

Triviality output_state_call:
  ^compiler_callback_outputs reserved cfn ==>
  !ce rt ty target args dflt. ^preserves_vv_outputs reserved (compile_call cfn ce rt ty target args dflt)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
  derive_outputs output_state_lower_value >> derive_outputs output_state_external_args >>
  derive_outputs output_state_external_kwargs >> derive_outputs output_state_multi_exprs >>
  derive_outputs output_state_create_call >>
  ntac 3 gen_tac >> Cases >> REPEAT strip_compiler_args_tac
  >- (match_mp_tac (BETA_RULE output_state_internal_call) >> first_assum MATCH_ACCEPT_TAC)
  >- (qmatch_goalsub_rename_tac `ExtCall _ _ signature _` >> PairCases_on `signature` >>
      call_arg_cases >> unfold_call >> call_steps)
  >- (call_two_arg_cases >> TRY (Cases_on `more` >> TRY (Cases_on `t`)) >> unfold_call >> call_steps)
  >- (call_two_arg_cases >> unfold_call >> call_steps)
  >- (call_arg_cases >> unfold_call >> call_steps)
  >- (call_two_arg_cases >> TRY (Cases_on `more`) >> unfold_call >> call_steps)
  >- (call_two_arg_cases >> unfold_call >> call_steps)
  >- (call_two_arg_cases >> unfold_call >> call_steps) >>
  unfold_call >> call_steps
QED

Triviality output_state_arbitrary_mapping_key:
  ^compiler_callback_outputs reserved cfn ==>
  !ce kty idx. ^preserves_operand_outputs reserved (lower_mapping_key cfn ce kty idx)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >> ntac 3 gen_tac >>
  match_mp_tac (BETA_RULE output_state_mapping_key) >> first_assum MATCH_ACCEPT_TAC
QED

val preserves_target_outputs =
  inst [alpha |-> ``:operand # data_location option # place_ty option``] preserves_outputs;
val preserves_reference_outputs =
  inst [alpha |->
    ``:(operand # data_location option # place_ty option) # (operand # operand # data_location) list``]
    preserves_outputs;

Triviality output_state_target_reference:
  ^compiler_callback_outputs reserved cfn ==>
  !target ce. ^preserves_reference_outputs reserved (compile_target_reference cfn ce target)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
  derive_outputs output_state_lower_value >> derive_outputs output_state_arbitrary_mapping_key >>
  ho_match_mp_tac base_assignment_target_induct >> rpt conj_tac >>
  REPEAT strip_compiler_args_tac >> PURE_REWRITE_TAC [compile_target_reference_def]
  >- body_outputs_tac []
  >- body_outputs_tac []
  >- body_outputs_tac (CONJUNCTS output_state_aggregate_addresses @ CONJUNCTS output_state_dynarray_operations) >>
  body_outputs_tac []
QED

Triviality output_state_target_ptr:
  ^compiler_callback_outputs reserved cfn ==>
  !target ce. ^preserves_target_outputs reserved (compile_get_target_ptr cfn ce target)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
  derive_outputs output_state_target_reference >>
  PURE_REWRITE_TAC [compile_get_target_ptr_def] >> preserve_outputs_tac []
QED

Triviality output_state_recheck_target:
  !refs ce. ^preserves_unit_outputs reserved (compile_recheck_target ce refs)
Proof
  BETA_TAC >> Induct
  >- (PURE_REWRITE_TAC [compile_recheck_target_def] >> preserve_outputs_tac []) >>
  gen_tac >> PairCases_on `h` >> PURE_ONCE_REWRITE_TAC [compile_recheck_target_def] >>
  preserve_outputs_tac context_outputs
QED

Triviality output_state_expr_builtin:
  ^builtin_callback_outputs bfn ==>
  ^preserves_vv_outputs reserved (compile_expr_body cfn bfn tfn ce ty (Builtin t bi args))
Proof
  BETA_TAC >> disch_tac >> Cases_on `names_builtin bi args`
  >- (qpat_x_assum `names_builtin _ _` mp_tac >>
      map_every qid_spec_tac [`args`, `bi`] >> recInduct names_builtin_ind >>
      SIMP_TAC bool_ss [names_builtin_def] >>
      simp[NoAsms, compile_expr_body_def,
        vyperASTTheory.expr_case_def, vyperASTTheory.builtin_case_def,
        vyperASTTheory.expr_type_def, listTheory.list_case_def, LET_THM] >>
      rpt conj_tac >> body_outputs_tac (CONJUNCTS output_state_modular_names)) >>
  qpat_assum `~names_builtin _ _` (fn th =>
    PURE_REWRITE_TAC [MATCH_MP compile_expr_body_builtin_dispatch th]) >>
  first_assum MATCH_ACCEPT_TAC
QED

Triviality output_state_expr_body:
  !cfn bfn tfn ce ty e reserved.
    (!r. ^compiler_callback_outputs r cfn) /\
    ^builtin_callback_outputs bfn /\ ^type_builtin_callback_outputs tfn ==>
    ^preserves_vv_outputs reserved (compile_expr_body cfn bfn tfn ce ty e)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> ntac 5 gen_tac >> Cases >>
  gen_tac >> strip_tac >>
  TRY (match_mp_tac (BETA_RULE output_state_ifexp) >>
       rpt conj_tac >> first_assum MATCH_ACCEPT_TAC) >>
  TRY (match_mp_tac (BETA_RULE output_state_attribute) >> first_assum MATCH_ACCEPT_TAC) >>
  TRY (match_mp_tac (BETA_RULE output_state_subscript) >>
       rpt conj_tac >> first_assum MATCH_ACCEPT_TAC) >>
  TRY (match_mp_tac (BETA_RULE output_state_expr_builtin) >> first_assum MATCH_ACCEPT_TAC) >>
  PURE_REWRITE_TAC [compile_expr_body_def, vyperASTTheory.expr_case_def,
    vyperASTTheory.expr_type_def, vyperASTTheory.builtin_case_def, LET_THM] >> BETA_TAC >>
  TRY (first_assum MATCH_ACCEPT_TAC) >>
  TRY (match_mp_tac (BETA_RULE output_state_call) >> first_assum MATCH_ACCEPT_TAC) >>
  TRY (match_mp_tac (BETA_RULE output_state_attribute) >> first_assum MATCH_ACCEPT_TAC) >>
  TRY (match_mp_tac (BETA_RULE output_state_subscript) >>
       rpt conj_tac >> first_assum MATCH_ACCEPT_TAC) >>
  qpat_assum `!r ce ty e st. _ ==>
    (!i j v. MEM i (state_insts (SND (cfn ce ty e st))) /\ _ ==> _) /\ _`
    (qspec_then `reserved` assume_tac) >>
  derive_outputs output_state_struct_literal >> derive_outputs output_state_target_ptr >>
  body_outputs_tac (output_state_name :: output_state_literal ::
    CONJUNCTS output_state_dynarray_operations @ context_outputs)
QED

Triviality output_state_compile_expr:
  (!ce ty e st reserved. ^output_state_ok reserved st ==>
    ^output_state_ok reserved (SND (compile_expr ce ty e st))) /\
  (!ce rt ty bi args st reserved. ^output_state_ok reserved st ==>
    ^output_state_ok reserved (SND (compile_builtin_dispatch ce rt ty bi args st))) /\
  (!ce rt ty tb out args st reserved. ^output_state_ok reserved st ==>
    ^output_state_ok reserved (SND (compile_type_builtin_dispatch ce rt ty tb out args st)))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> match_mp_tac (BETA_RULE output_state_expr_from_bodies) >>
  rpt conj_tac
  >- ACCEPT_TAC (BETA_RULE output_state_expr_body)
  >- (ntac 7 gen_tac >> disch_tac >>
      derive_outputs output_state_builtin_body >> first_assum MATCH_ACCEPT_TAC) >>
  ntac 8 gen_tac >> disch_tac >>
  derive_outputs output_state_type_builtin_body >> first_assum MATCH_ACCEPT_TAC
QED

Triviality output_state_expr_callback:
  ^compiler_callback_outputs reserved compile_expr
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> rpt gen_tac >>
  MATCH_ACCEPT_TAC (cj 1 (BETA_RULE output_state_compile_expr))
QED

val lowered_value_outputs = CONJUNCTS (MATCH_MP (BETA_RULE output_state_lower_value)
  (BETA_RULE output_state_expr_callback));
val lowered_target_outputs =
  map (fn th => MATCH_MP (BETA_RULE th) (BETA_RULE output_state_expr_callback))
    [output_state_target_reference, output_state_target_ptr];
val lowered_external_args = MATCH_MP (BETA_RULE output_state_external_args)
  (BETA_RULE output_state_expr_callback);

Triviality output_state_statement_primitives:
  (!p prim. ^preserves_operand_outputs reserved (compile_load_memory p prim)) /\
  (!p bs. ^preserves_operand_outputs reserved (compile_encode_log_topic p bs)) /\
  (!k trans view. ^preserves_unit_outputs reserved (compile_nonreentrant_unlock k trans view)) /\
  (!a b n sg check. ^preserves_unit_outputs reserved (compile_range_bound_checks a b n sg check)) /\
  ^preserves_unit_outputs reserved compile_empty_revert
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> rpt conj_tac >> REPEAT strip_compiler_args_tac >>
  PURE_REWRITE_TAC [compile_load_memory_def, compile_encode_log_topic_def,
    compile_nonreentrant_unlock_def, compile_range_bound_checks_def, compile_empty_revert_def] >>
  preserve_outputs_tac context_outputs
QED

Triviality output_state_return_tuple:
  !tys ce p off. ^preserves_operands_outputs reserved (compile_load_tuple_elements ce p tys off)
Proof
  BETA_TAC >> Induct >> PURE_ONCE_REWRITE_TAC [compile_load_tuple_elements_def] >>
  preserve_outputs_tac (CONJUNCTS output_state_statement_primitives)
QED

Triviality output_state_returns:
  (!ce. ^preserves_unit_outputs reserved (compile_return_unlock ce)) /\
  (!ce v rpc n ty sty tys rb. ^preserves_unit_outputs reserved
    (compile_internal_return ce v rpc n ty sty tys rb)) /\
  (!v prim raw info msz rnt k tr view. ^preserves_unit_outputs reserved
    (compile_external_return v prim raw info msz rnt k tr view))
Proof
  BETA_TAC >> rpt conj_tac >> REPEAT strip_compiler_args_tac >>
  PURE_REWRITE_TAC [compile_return_unlock_def, compile_internal_return_def,
    compile_external_return_def]
  >- (qabbrev_tac `guard = ce.ce_nonreentrant` >> PairCases_on `guard` >>
      body_outputs_tac (CONJUNCTS output_state_statement_primitives)) >>
  body_outputs_tac (output_state_return_tuple :: CONJUNCTS output_state_statement_primitives @
    CONJUNCTS output_state_abi_encode @ context_outputs)
QED

Triviality output_state_env_return:
  ^preserves_unit_outputs reserved (compile_internal_return_from_env ce ty sty v rpc)
Proof
  BETA_TAC >> PURE_REWRITE_TAC [compile_internal_return_from_env_def] >>
  preserve_outputs_tac (CONJUNCTS output_state_returns)
QED

Triviality output_state_statement_stores:
  (!ce dst loc v prim sl dt sty n. ^preserves_unit_outputs reserved
    (compile_assign_value ce dst loc v prim sl dt sty n)) /\
  (!imm dst v loc. ^preserves_unit_outputs reserved (compile_store_at_loc imm dst v loc)) /\
  (!ce src dst n loc slots dt sty. ^preserves_unit_outputs reserved
    (compile_iter_elem_copy ce src dst n loc slots dt sty))
Proof
  BETA_TAC >> rpt conj_tac >> REPEAT strip_compiler_args_tac >>
  PURE_REWRITE_TAC [compile_assign_value_def, compile_iter_elem_copy_def,
    compile_store_immutable_bytestring_def, compile_bytestring_word_count_def] >>
  TRY (Cases_on `loc:data_location option` >> TRY (Cases_on `x:data_location`) >>
       PURE_REWRITE_TAC [compile_store_at_loc_def]) >>
  preserve_outputs_tac (output_state_word_copy_loop ::
    CONJUNCTS output_state_word_copy @ CONJUNCTS output_state_immutable_copies @
    CONJUNCTS output_state_typed_memory @ context_outputs)
QED

Triviality output_state_tuple_load_all:
  !tys ce src off. ^preserves_operands_outputs reserved (compile_tuple_load_all ce src tys off)
Proof
  BETA_TAC >> Induct >> PURE_ONCE_REWRITE_TAC [compile_tuple_load_all_def] >>
  preserve_outputs_tac (CONJUNCTS output_state_statement_primitives)
QED

Triviality output_state_tuple_store_all:
  !ce tys targets vals. ^preserves_unit_outputs reserved (compile_tuple_store_all ce tys targets vals)
Proof
  BETA_TAC >> ho_match_mp_tac compile_tuple_store_all_ind >> rpt conj_tac >>
  PURE_ONCE_REWRITE_TAC [compile_tuple_store_all_def] >>
  preserve_outputs_tac (lowered_target_outputs @ CONJUNCTS output_state_statement_stores)
QED

Triviality output_state_tuple_unpack:
  ^preserves_unit_outputs reserved (compile_tuple_unpack ce ty stage targets src)
Proof
  BETA_TAC >> PURE_REWRITE_TAC [compile_tuple_unpack_def] >>
  preserve_outputs_tac (output_state_tuple_load_all :: output_state_tuple_store_all :: context_outputs)
QED

Triviality output_state_stage_extend:
  ^preserves_operand_outputs reserved (stage_extend_source ce src sty ety)
Proof
  BETA_TAC >> PURE_REWRITE_TAC [stage_extend_source_def] >>
  REPEAT (CHANGED_TAC (PURE_REWRITE_TAC slot_loop_expansions >> BETA_TAC)) >>
  preserve_outputs_tac (CONJUNCTS output_state_typed_memory @ context_outputs)
QED

Triviality output_state_stmt_extend:
  ^preserves_unit_outputs reserved (compile_extend_array ce dst loc elem cap sty vv)
Proof
  BETA_TAC >> PURE_REWRITE_TAC [compile_extend_array_def] >>
  preserve_outputs_tac (output_state_unwrap :: output_state_stage_extend ::
    output_state_word_copy_loop :: context_outputs)
QED

Triviality output_state_log_topics:
  !rows ce. ^preserves_operands_outputs reserved (compile_log_saved_topics ce rows)
Proof
  BETA_TAC >> Induct
  >- (PURE_REWRITE_TAC [compile_log_saved_topics_def] >> preserve_outputs_tac []) >>
  gen_tac >> PairCases_on `h` >> PURE_ONCE_REWRITE_TAC [compile_log_saved_topics_def] >>
  preserve_outputs_tac (output_state_unwrap :: CONJUNCTS output_state_statement_primitives)
QED

Triviality output_state_revert_reason_message:
  ^preserves_vv_outputs reserved (compile_reason_message ce e)
Proof
  BETA_TAC >> Cases_on `e` >>
  PURE_REWRITE_TAC [compile_reason_message_def] >>
  TRY (qmatch_goalsub_rename_tac `compile_reason_message _ (Literal lty lit)` >>
       Cases_on `lty` >> TRY (Cases_on `b:base_type`) >> Cases_on `lit` >>
       PURE_REWRITE_TAC [compile_reason_message_def]) >>
  preserve_outputs_tac [output_state_bytelike_literal, BETA_RULE output_state_expr_callback]
QED

Triviality output_state_reverts:
  (!ce vv ty n. ^preserves_unit_outputs reserved (compile_revert_with_reason ce vv ty n)) /\
  (!ce er. ^preserves_unit_outputs reserved (compile_revert_with_custom_error ce er))
Proof
  BETA_TAC >> rpt conj_tac
  >- (PURE_REWRITE_TAC [compile_revert_with_reason_def] >>
      preserve_outputs_tac (output_state_unwrap :: context_outputs)) >>
  gen_tac >> Cases >> PURE_REWRITE_TAC [compile_revert_with_custom_error_def] >>
  preserve_outputs_tac (lowered_external_args :: output_state_external_arg_encoding :: context_outputs)
QED

Triviality output_state_jump_if_open:
  ^preserves_unit_outputs reserved (emit_jmp_if_not_terminated name)
Proof
  BETA_TAC >> PURE_REWRITE_TAC [emit_jmp_if_not_terminated_def] >> preserve_outputs_tac []
QED

val local_ready = ``\ce id reserved st.
  !v size. FLOOKUP ce.ce_vars id = SOME (PtrVar (Var v) size) ==>
    ^output_name_ok st v /\ v NOTIN reserved /\
    !i. MEM i (state_insts st) ==> ~MEM v i.inst_outputs``;

val stmt_local_ready = ``\ce stmt reserved st.
  !id ty e. stmt = AnnAssign id ty e ==> ^local_ready ce id reserved st``;

Triviality output_state_emit_local_alloca:
  ^output_state_ok reserved st /\ ^local_ready ce id reserved st ==>
  ^output_state_ok reserved (SND (emit_local_alloca ce id st))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  PURE_REWRITE_TAC [emit_local_alloca_def] >>
  namedCases_on `FLOOKUP ce.ce_vars id` ["", "binding"] >>
  simp[NoAsms, comp_return_def]
  >- first_assum ACCEPT_TAC >>
  Cases_on `binding` >> simp[NoAsms, comp_return_def] >> TRY (first_assum ACCEPT_TAC) >>
  rename1 `FLOOKUP ce.ce_vars id = SOME (PtrVar opnd sz)` >>
  Cases_on `opnd` >> simp[NoAsms, comp_return_def] >> TRY (first_assum ACCEPT_TAC) >>
  rename1 `FLOOKUP ce.ce_vars id = SOME (PtrVar (Var v) sz)` >>
  first_x_assum (qspecl_then [`v`, `sz`] mp_tac) >> simp[] >> strip_tac >>
  PURE_REWRITE_TAC [emit_inst_eq, SND] >>
  match_mp_tac (BETA_RULE (Q.INST [`st` |-> `st`,
    `inst` |-> `mk_inst st.cs_next_id ALLOCA [Lit (n2w sz)] [v]`]
    output_state_append_instruction)) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  simp[NoAsms, mk_inst_def, state_insts_def, all_blocks_def, FLAT_APPEND, APPEND_ASSOC] >>
  rpt conj_tac
  >- (Cases_on `track_prefix` >> gvs[not_fresh_at_def])
  >- first_assum ACCEPT_TAC >>
  gen_tac >> strip_tac >>
  qpat_assum `!i. MEM i (state_insts st) ==> ~MEM v i.inst_outputs` match_mp_tac >>
  simp[state_insts_def, all_blocks_def, FLAT_APPEND]
QED

Triviality output_state_fresh_name_pending:
  ^output_state_ok reserved st /\ fresh_var st = (v, st') ==>
  ^output_state_ok reserved st' /\ (^output_name_ok st' v /\ v NOTIN reserved) /\
  (!i. MEM i (state_insts st') ==> ~MEM v i.inst_outputs)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  conj_tac
  >- (qpat_x_assum `fresh_var st = _` (mp_tac o AP_TERM ``SND:string # compile_state -> compile_state``) >>
      simp[] >> disch_then (SUBST1_TAC o SYM) >>
      match_mp_tac (el 5 (CONJUNCTS (BETA_RULE output_state_primitives))) >>
      first_assum ACCEPT_TAC) >>
  qpat_x_assum `fresh_var st = _` mp_tac >> PURE_REWRITE_TAC [fresh_var_def] >>
  simp[] >> disch_then (CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)) >>
  mp_tac (BETA_RULE (Q.INST [`n` |-> `st.cs_next_var`] fresh_name_free)) >>
  impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >> simp[]) >>
  simp[state_insts_def, all_blocks_def, generated_name_below_supply, ASCIInumbersTheory.toString_inj] >>
  disch_then (ACCEPT_TAC o CONJUNCT2)
QED

Triviality output_state_declare_local:
  ^output_state_ok reserved st /\ ce.ce_alloca_locals /\
  declare_local ce id ty st = (ce', st') ==>
  ^output_state_ok reserved st' /\ ce'.ce_alloca_locals /\ ^local_ready ce' id reserved st'
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN ASSUME_TAC)) >>
  qpat_x_assum `declare_local _ _ _ _ = _` mp_tac >>
  ASM_SIMP_TAC bool_ss [declare_local_def, LET_THM, comp_bind_def, comp_return_def] >>
  Cases_on `fresh_var st` >> rename1 `fresh_var st = (v,mid)` >>
  PURE_REWRITE_TAC [pairTheory.UNCURRY_DEF] >> BETA_TAC >>
  PURE_REWRITE_TAC [pairTheory.PAIR_EQ] >>
  disch_then (CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)) >>
  mp_tac (BETA_RULE (Q.INST [`st` |-> `st`, `st'` |-> `mid`, `v` |-> `v`]
    output_state_fresh_name_pending)) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  simp[finite_mapTheory.FLOOKUP_UPDATE]
QED

Triviality output_state_declaring_local_bind:
  ce.ce_alloca_locals /\
  (!ce' st. ce'.ce_alloca_locals /\ ^output_state_ok reserved st /\
    ^local_ready ce' id reserved st ==> ^output_state_ok reserved (SND (k ce' st))) ==>
  ^preserves_outputs reserved (comp_bind (declare_local ce id ty) k)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  gen_tac >> disch_tac >> Cases_on `declare_local ce id ty st` >>
  rename1 `declare_local ce id ty st = (ce',mid)` >>
  PURE_REWRITE_TAC [comp_bind_def, LET_THM] >>
  qpat_assum `declare_local _ _ _ _ = _` (fn eq =>
    PURE_REWRITE_TAC [eq, pairTheory.UNCURRY_DEF] >> BETA_TAC) >>
  qpat_assum `!ce' st. _ ==> _` (qspecl_then [`ce'`, `mid`] match_mp_tac) >>
  mp_tac (BETA_RULE (Q.INST [`ce'` |-> `ce'`, `st'` |-> `mid`] output_state_declare_local)) >>
  impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >> conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN ASSUME_TAC)) >>
  conj_tac >- first_assum ACCEPT_TAC >> conj_tac >> first_assum ACCEPT_TAC
QED

Triviality output_state_alloca_local_bind:
  ce.ce_alloca_locals /\
  (!ce'. ce'.ce_alloca_locals ==> ^preserves_outputs reserved (k ce')) ==>
  ^preserves_outputs reserved (comp_bind (declare_local ce id ty)
    (\ce'. comp_bind (emit_local_alloca ce' id) (\_. k ce')))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  match_mp_tac (BETA_RULE output_state_declaring_local_bind) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  ntac 2 gen_tac >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN ASSUME_TAC)) >>
  REPEAT (CHANGED_TAC (PURE_REWRITE_TAC [comp_bind_def, LET_THM, pairTheory.UNCURRY] >> BETA_TAC)) >>
  qpat_assum `!c. c.ce_alloca_locals ==> !st. _` (qspec_then `ce'` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then match_mp_tac >>
  match_mp_tac (BETA_RULE output_state_emit_local_alloca) >>
  conj_tac >> first_assum ACCEPT_TAC
QED

Triviality output_state_stmt_declaring_bind:
  ce.ce_alloca_locals /\
  (!ce' st. ce'.ce_alloca_locals /\ ^output_state_ok reserved st /\
    ^stmt_local_ready ce' stmt reserved st ==> ^output_state_ok reserved (SND (k ce' st))) ==>
  ^preserves_outputs reserved (comp_bind (declare_stmt_local ce stmt) k)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  Cases_on `stmt` >> PURE_REWRITE_TAC [declare_stmt_local_def, comp_bind_return_value] >>
  FIRST [
    match_mp_tac (BETA_RULE output_state_declaring_local_bind) >>
    conj_tac >- first_assum ACCEPT_TAC >>
    ntac 2 gen_tac >>
    disch_then (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN ASSUME_TAC)) >>
    first_x_assum match_mp_tac >>
    conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
    simp[vyperASTTheory.stmt_11] >> first_assum ACCEPT_TAC,
    gen_tac >> disch_tac >> first_x_assum match_mp_tac >>
    conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
    simp[vyperASTTheory.stmt_distinct]]
QED

Triviality output_state_bind_at:
  ^output_state_ok reserved (SND (m st)) /\ (!x. ^(inst [alpha |-> beta] preserves_outputs) reserved (k x)) ==>
  ^output_state_ok reserved (SND (comp_bind m k st))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  PURE_REWRITE_TAC [comp_bind_def, LET_THM, pairTheory.UNCURRY] >> BETA_TAC >>
  first_assum (qspecl_then [`FST (m st)`, `SND (m st)`] match_mp_tac) >>
  first_assum ACCEPT_TAC
QED

val statement_outputs = [BETA_RULE output_state_expr_callback, output_state_jump_if_open,
  output_state_unwrap, output_state_snapshot, output_state_recheck_target, output_state_binop,
  output_state_revert_reason_message, output_state_log_topics, output_state_external_arg_encoding,
  lowered_external_args, output_state_tuple_unpack, output_state_env_return, output_state_stmt_extend] @
  lowered_value_outputs @ lowered_target_outputs @ CONJUNCTS output_state_returns @
  CONJUNCTS output_state_reverts @ CONJUNCTS output_state_statement_primitives @
  CONJUNCTS output_state_statement_stores @ CONJUNCTS output_state_dynarray_operations @
  CONJUNCTS output_state_typed_memory @ context_outputs;

Triviality output_state_annassign:
  !ce lc ty id vty e st.
    ^output_state_ok reserved st /\ ^local_ready ce id reserved st ==>
    ^output_state_ok reserved (SND (compile_stmt ce lc ty (AnnAssign id vty e) st))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> rpt gen_tac >>
  disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  PURE_ONCE_REWRITE_TAC [compile_stmt_def] >> PURE_REWRITE_TAC [comp_ignore_bind_def, LET_THM] >>
  BETA_TAC >> ho_match_mp_tac (BETA_RULE output_state_bind_at) >> conj_tac
  >- (match_mp_tac (BETA_RULE output_state_emit_local_alloca) >> conj_tac >> first_assum ACCEPT_TAC) >>
  body_outputs_tac statement_outputs
QED

Triviality output_state_statement_list_bind:
  ce.ce_alloca_locals /\
  (!ce' st. ce'.ce_alloca_locals /\ ^output_state_ok reserved st /\
    ^stmt_local_ready ce' stmt reserved st ==>
    ^output_state_ok reserved (SND (compile_stmt ce' lc ty stmt st))) /\
  (!ce'. ce'.ce_alloca_locals ==> ^preserves_unit_outputs reserved
    (compile_stmts ce' lc ty stmts)) ==>
  ^preserves_unit_outputs reserved
    (comp_bind (declare_stmt_local ce stmt) (\ce'.
      comp_bind (compile_stmt ce' lc ty stmt) (\_. compile_stmts ce' lc ty stmts)))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
  match_mp_tac (BETA_RULE output_state_stmt_declaring_bind) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  ntac 2 gen_tac >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN ASSUME_TAC)) >>
  BETA_TAC >> ho_match_mp_tac (BETA_RULE output_state_bind_at) >>
  conj_tac
  >- (first_assum match_mp_tac >> conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >> first_assum ACCEPT_TAC) >>
  gen_tac >> first_assum match_mp_tac >> first_assum ACCEPT_TAC
QED

val stmt_declaration_step =
  fn (goal as (_, target)) =>
    let val action = preserving_action target in
      if same_const (action_head action) ``comp_bind`` andalso
         same_const (action_head (lhand action)) ``declare_local`` then
        ((ho_match_mp_tac (BETA_RULE output_state_alloca_local_bind) >> conj_tac) >|
         [first_assum ACCEPT_TAC, gen_tac >> BETA_TAC >> disch_tac]) goal
      else NO_TAC goal
    end handle HOL_ERR _ => NO_TAC goal;

Triviality output_state_statements:
  (!ce lc ty stmt reserved. ce.ce_alloca_locals ==> !st.
    ^output_state_ok reserved st /\ ^stmt_local_ready ce stmt reserved st ==>
    ^output_state_ok reserved (SND (compile_stmt ce lc ty stmt st))) /\
  (!ce lc ty stmts reserved. ce.ce_alloca_locals ==>
    ^preserves_unit_outputs reserved (compile_stmts ce lc ty stmts))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> ho_match_mp_tac compile_stmt_ind >> rpt conj_tac >>
  REPEAT strip_compiler_args_tac
  >~ [`compile_stmt _ _ _ (AnnAssign _ _ _) _`] >-
    (gen_tac >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
     match_mp_tac (BETA_RULE output_state_annassign) >> conj_tac
     >- first_assum ACCEPT_TAC >>
     qpat_assum `!nm aty init. AnnAssign _ _ _ = AnnAssign nm aty init ==> _`
       (qspecl_then [`id`, `vtyp`, `e`] (ACCEPT_TAC o REWRITE_RULE []))) >>
  PURE_REWRITE_TAC [vyperASTTheory.stmt_distinct, FORALL_SIMP, IMP_CLAUSES, AND_CLAUSES] >>
  ALL_TAC >~ [`compile_stmt _ _ _ (Return NONE) _`] >-
    (PURE_ONCE_REWRITE_TAC [compile_stmt_def] >>
     qabbrev_tac `guard = ce.ce_nonreentrant` >> PairCases_on `guard` >>
     body_outputs_tac statement_outputs) >>
  ALL_TAC >~ [`compile_stmt _ _ _ (Return (SOME _)) _`] >-
    (PURE_ONCE_REWRITE_TAC [compile_stmt_def] >>
     qabbrev_tac `guard = ce.ce_nonreentrant` >> PairCases_on `guard` >>
     PURE_REWRITE_TAC
       [SIMP_RULE (srw_ss()) [compile_bytestring_rounded_len_def, comp_bind_assoc,
           fragFuelTheory.comp_bind_return] compile_external_inf_return_def,
        compile_alloc_dynamic_def] >>
     body_outputs_tac (CONJUNCTS output_state_safe_arithmetic @
       CONJUNCTS output_state_abi_encode @ statement_outputs)) >>
  ALL_TAC >~ [`compile_stmt _ _ _ (Assign (BaseTarget _) _) _`] >-
    (PURE_ONCE_REWRITE_TAC [compile_stmt_def] >> body_outputs_tac statement_outputs) >>
  ALL_TAC >~ [`compile_stmts _ _ _ (_::_) _`] >-
    (PURE_ONCE_REWRITE_TAC [compile_stmt_def] >>
     (ho_match_mp_tac (BETA_RULE output_state_bind) >> conj_tac)
     >- MATCH_ACCEPT_TAC (el 6 (CONJUNCTS (BETA_RULE output_state_primitives))) >>
     gen_tac >> BETA_TAC >> IF_CASES_TAC
     >- body_outputs_tac [] >>
     PURE_REWRITE_TAC [comp_ignore_bind_def] >>
     match_mp_tac (BETA_RULE output_state_statement_list_bind) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac
     >- (ntac 2 gen_tac >>
         disch_then (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) >>
         qpat_assum `!cs c. _ ==> !r. _ ==> !s. _ ==>
           (!i j v. MEM i (state_insts (SND (compile_stmt c _ _ _ s))) /\ _ ==> _) /\ _`
           (qspecl_then [`cs`, `ce'`] mp_tac) >>
         impl_tac >- first_assum ACCEPT_TAC >>
         disch_then (qspec_then `reserved` mp_tac) >>
         impl_tac >- first_assum ACCEPT_TAC >>
         disch_then (qspec_then `st` match_mp_tac) >> first_assum ACCEPT_TAC) >>
     gen_tac >> disch_tac >>
     qpat_assum `!cs c. _ ==> !r. _ ==> !s. _ ==>
       (!i j v. MEM i (state_insts (SND (compile_stmts c _ _ _ s))) /\ _ ==> _) /\ _`
       (qspecl_then [`cs`, `ce'`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspec_then `reserved` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then ACCEPT_TAC) >>
  ALL_TAC >~ [`compile_stmt _ _ _ (For _ _ (Range _ _) _ _) _`] >-
    (PURE_ONCE_REWRITE_TAC [compile_stmt_def] >>
     body_outputs_with_tac [stmt_declaration_step] statement_outputs >>
     FIRST_ASSUM (fn th => match_mp_tac (SIMP_RULE (srw_ss()) [] th) >> first_assum ACCEPT_TAC)) >>
  ALL_TAC >~ [`compile_stmt _ _ _ (For _ _ (Array _) _ _) _`] >-
    (PURE_ONCE_REWRITE_TAC [compile_stmt_def] >>
     body_outputs_with_tac [stmt_declaration_step] statement_outputs >>
     FIRST_ASSUM (fn th => match_mp_tac (SIMP_RULE (srw_ss()) [] th) >> first_assum ACCEPT_TAC)) >>
  PURE_ONCE_REWRITE_TAC [compile_stmt_def] >>
  body_outputs_tac statement_outputs >>
  FIRST_ASSUM (fn th => match_mp_tac (SIMP_RULE (srw_ss()) [] th) >> first_assum ACCEPT_TAC)
QED

Triviality output_state_data_edits:
  (!name. ^preserves_unit_outputs reserved (emit_data_section name)) /\
  (!item. ^preserves_unit_outputs reserved (emit_data_item item))
Proof
  BETA_TAC >> conj_tac >> gen_tac >> gen_tac >> disch_tac
  >- (PURE_REWRITE_TAC [emit_data_section_def, SND] >>
      match_mp_tac (BETA_RULE (Q.INST [`st` |-> `st`] output_state_preserved_without_instructions)) >>
      conj_tac >- first_assum ACCEPT_TAC >> simp[state_insts_def, all_blocks_def]) >>
  Cases_on `st.cs_data_sections` >> ASM_REWRITE_TAC [emit_data_item_def, listTheory.list_case_def, SND] >>
  TRY (first_assum ACCEPT_TAC) >>
  match_mp_tac (BETA_RULE (Q.INST [`st` |-> `st`] output_state_preserved_without_instructions)) >>
  conj_tac >- first_assum ACCEPT_TAC >> simp[state_insts_def, all_blocks_def]
QED

Triviality output_state_fold_steps:
  (!m item. ^preserves_unit_outputs reserved m ==>
    ^preserves_unit_outputs reserved (action m item)) /\
  ^preserves_unit_outputs reserved acc ==>
    ^preserves_unit_outputs reserved (FOLDL action acc items)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> qid_spec_tac `acc` >> Induct_on `items` >>
  PURE_REWRITE_TAC [FOLDL] >> REPEAT strip_compiler_args_tac >>
  FIRST [first_assum MATCH_ACCEPT_TAC,
    first_x_assum match_mp_tac >>
    conj_tac >- first_assum ACCEPT_TAC >>
    first_assum match_mp_tac >> first_assum ACCEPT_TAC]
QED

Triviality output_state_selector_case:
  ^preserves_unit_outputs reserved action ==>
  ^preserves_unit_outputs reserved (compile_selector_case method sel lab action)
Proof
  BETA_TAC >> disch_tac >> PURE_REWRITE_TAC [compile_selector_case_def] >>
  preserve_outputs_tac []
QED

Triviality output_state_selector_tables:
  (!rows m. ^preserves_unit_outputs reserved (compile_selector_checks m rows)) /\
  (!rows m fall. ^preserves_unit_outputs reserved (compile_sparse_bucket_search m rows fall))
Proof
  BETA_TAC >> conj_tac >> Induct
  >- (PURE_REWRITE_TAC [compile_selector_checks_def] >> preserve_outputs_tac [])
  >- (gen_tac >> PairCases_on `h` >> PURE_ONCE_REWRITE_TAC [compile_selector_checks_def] >>
      preserve_outputs_tac [] >>
      match_mp_tac (BETA_RULE output_state_selector_case) >> preserve_outputs_tac [])
  >- (PURE_REWRITE_TAC [compile_sparse_bucket_search_def] >> preserve_outputs_tac []) >>
  gen_tac >> PairCases_on `h` >> PURE_ONCE_REWRITE_TAC [compile_sparse_bucket_search_def] >>
  preserve_outputs_tac []
QED

Triviality output_state_bucket_blocks:
  !m labels buckets fall. ^preserves_unit_outputs reserved (create_bucket_blocks m labels buckets fall)
Proof
  BETA_TAC >> ho_match_mp_tac create_bucket_blocks_ind >> rpt conj_tac >>
  REPEAT strip_compiler_args_tac >> PURE_ONCE_REWRITE_TAC [create_bucket_blocks_def] >>
  preserve_outputs_tac (CONJUNCTS output_state_selector_tables)
QED

Triviality output_state_dense_data:
  !buckets n info. ^preserves_unit_outputs reserved (emit_dense_data_sections buckets n info)
Proof
  BETA_TAC >> Induct >> PURE_ONCE_REWRITE_TAC [emit_dense_data_sections_def] >>
  preserve_outputs_tac (CONJUNCTS output_state_data_edits) >>
  ho_match_mp_tac (BETA_RULE output_state_fold_steps) >>
  conj_tac >- (ntac 2 gen_tac >> BETA_TAC >> disch_tac >>
    qmatch_goalsub_rename_tac `info mid` >>
    qabbrev_tac `entry = info mid` >> PairCases_on `entry` >>
    body_outputs_tac (CONJUNCTS output_state_data_edits)) >>
  preserve_outputs_tac []
QED

Triviality output_state_runtime_dispatch:
  (!fallback. ^preserves_operand_outputs reserved (compile_linear_dispatch_prefix fallback)) /\
  (!sels n fall. ^preserves_unit_outputs reserved (compile_selector_dispatch_sparse sels n fall)) /\
  (!sels n sz bs info entries fall. ^preserves_unit_outputs reserved
    (compile_selector_dispatch_dense sels n sz bs info entries fall))
Proof
  BETA_TAC >> rpt conj_tac >> REPEAT strip_compiler_args_tac >>
  PURE_REWRITE_TAC [compile_linear_dispatch_prefix_def, compile_selector_dispatch_sparse_def,
    compile_selector_dispatch_dense_def]
  >- preserve_outputs_tac []
  >- (preserve_outputs_tac (output_state_bucket_blocks :: CONJUNCTS output_state_selector_tables @
        CONJUNCTS output_state_data_edits @ context_outputs) >>
      ho_match_mp_tac (BETA_RULE output_state_fold_steps) >>
      conj_tac >- (ntac 2 gen_tac >> BETA_TAC >> disch_tac >>
        preserve_outputs_tac (CONJUNCTS output_state_data_edits)) >>
      preserve_outputs_tac []) >>
  preserve_outputs_tac (output_state_dense_data :: CONJUNCTS output_state_data_edits) >>
  ho_match_mp_tac (BETA_RULE output_state_fold_steps) >>
  conj_tac >- (ntac 2 gen_tac >> BETA_TAC >> disch_tac >>
    preserve_outputs_tac (CONJUNCTS output_state_data_edits)) >>
  preserve_outputs_tac []
QED

Triviality output_state_entry_primitives:
  (!k tr view. ^preserves_unit_outputs reserved (compile_nonreentrant_lock k tr view)) /\
  (!mincd payable. ^preserves_unit_outputs reserved (compile_entry_checks mincd payable)) /\
  (!load src parent. ^preserves_unit_outputs reserved (compile_abi_arg_ptr_guard load src parent)) /\
  (!r n imm. ^preserves_unit_outputs reserved (compile_constructor_epilogue r n imm)) /\
  (!r n. ^preserves_unit_outputs reserved (compile_simple_deploy r n))
Proof
  BETA_TAC >> rpt conj_tac >> REPEAT strip_compiler_args_tac >>
  PURE_REWRITE_TAC [compile_nonreentrant_lock_def, compile_entry_checks_def,
    compile_abi_arg_ptr_guard_def, compile_constructor_epilogue_def, compile_simple_deploy_def] >>
  preserve_outputs_tac context_outputs
QED

Triviality output_state_abi_arg:
  ^(inst [alpha |-> ``:compile_env``] preserves_outputs) reserved
    (compile_register_abi_arg ce name prim dyn info sz off opc hi adj)
Proof
  BETA_TAC >> PURE_REWRITE_TAC [compile_register_abi_arg_def] >>
  preserve_outputs_tac (CONJUNCTS output_state_entry_primitives @
    CONJUNCTS output_state_abi_decode @ context_outputs)
QED

Triviality output_state_register_args:
  (!args ce off. ^(inst [alpha |-> ``:compile_env``] preserves_outputs) reserved
    (compile_register_positional_args ce args off)) /\
  (!args ce off sz. ^(inst [alpha |-> ``:compile_env``] preserves_outputs) reserved
    (compile_register_constructor_args ce args off sz))
Proof
  BETA_TAC >> conj_tac >> Induct
  >- (PURE_REWRITE_TAC [compile_register_positional_args_def] >> preserve_outputs_tac [])
  >- (gen_tac >> PairCases_on `h` >>
      PURE_ONCE_REWRITE_TAC [compile_register_positional_args_def] >>
      preserve_outputs_tac [output_state_abi_arg])
  >- (PURE_REWRITE_TAC [compile_register_constructor_args_def] >> preserve_outputs_tac []) >>
  gen_tac >> PairCases_on `h` >>
  PURE_ONCE_REWRITE_TAC [compile_register_constructor_args_def] >>
  preserve_outputs_tac [output_state_abi_arg]
QED

Triviality abi_arg_keeps_alloca_locals:
  (FST (compile_register_abi_arg ce name prim dyn info sz off opc hi adj st)).ce_alloca_locals =
  ce.ce_alloca_locals
Proof
  simp[compile_register_abi_arg_def, comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> simp[])
QED

Theorem register_args_keep_alloca_locals:
  (!args ce off st.
    (FST (compile_register_positional_args ce args off st)).ce_alloca_locals = ce.ce_alloca_locals) /\
  (!args ce off sz st.
    (FST (compile_register_constructor_args ce args off sz st)).ce_alloca_locals = ce.ce_alloca_locals)
Proof
  conj_tac >> Induct
  >- simp[compile_register_positional_args_def, comp_return_def]
  >- (qx_gen_tac `arg` >> PairCases_on `arg` >> rpt gen_tac >>
      simp[compile_register_positional_args_def] >> rpt (CASE_TAC >> gvs[]) >>
      simp[comp_bind_def, pairTheory.UNCURRY, abi_arg_keeps_alloca_locals])
  >- simp[compile_register_constructor_args_def, comp_return_def] >>
  qx_gen_tac `arg` >> PairCases_on `arg` >> rpt gen_tac >>
  simp[compile_register_constructor_args_def] >> rpt (CASE_TAC >> gvs[]) >>
  simp[comp_bind_def, pairTheory.UNCURRY, abi_arg_keeps_alloca_locals]
QED

Theorem kwarg_vars_keep_alloca_locals:
  !vars ce. (compile_register_kwarg_vars ce vars).ce_alloca_locals = ce.ce_alloca_locals
Proof
  Induct >- simp[compile_register_kwarg_vars_def] >>
  qx_gen_tac `arg` >> PairCases_on `arg` >> simp[compile_register_kwarg_vars_def]
QED

Triviality output_state_materialize_params:
  !params ce. ^(inst [alpha |-> ``:compile_env``] preserves_outputs) reserved
    (materialize_internal_params ce params)
Proof
  BETA_TAC >> Induct
  >- (PURE_REWRITE_TAC [materialize_internal_params_def] >> preserve_outputs_tac []) >>
  gen_tac >> PairCases_on `h` >> PURE_ONCE_REWRITE_TAC [materialize_internal_params_def] >>
  preserve_outputs_tac []
QED

Triviality output_state_internal_prologue_args:
  !params ce idx. ^(inst [alpha |-> ``:compile_env # num``] preserves_outputs) reserved
    (compile_internal_prologue_args ce params idx)
Proof
  BETA_TAC >> Induct
  >- (PURE_REWRITE_TAC [compile_internal_prologue_args_def] >> preserve_outputs_tac []) >>
  gen_tac >> PairCases_on `h` >> PURE_ONCE_REWRITE_TAC [compile_internal_prologue_args_def] >>
  preserve_outputs_tac [output_state_materialize_params]
QED

Triviality output_state_keyword_args:
  (!specs ce. ^(inst [alpha |-> ``:(string # operand # type # expr) list``] preserves_outputs) reserved
    (compile_create_kwarg_allocas ce specs)) /\
  (!vars ce off n hi. ^preserves_unit_outputs reserved (compile_init_kwargs ce vars off n hi))
Proof
  BETA_TAC >> conj_tac >> Induct
  >- (PURE_REWRITE_TAC [compile_create_kwarg_allocas_def] >> preserve_outputs_tac [])
  >- (gen_tac >> PairCases_on `h` >> PURE_ONCE_REWRITE_TAC [compile_create_kwarg_allocas_def] >>
      preserve_outputs_tac context_outputs)
  >- (PURE_REWRITE_TAC [compile_init_kwargs_def] >> preserve_outputs_tac []) >>
  gen_tac >> PairCases_on `h` >> PURE_ONCE_REWRITE_TAC [compile_init_kwargs_def] >>
  preserve_outputs_tac (lowered_value_outputs @ CONJUNCTS output_state_entry_primitives @
    CONJUNCTS output_state_abi_decode @ CONJUNCTS output_state_typed_memory @ context_outputs)
QED

Triviality output_state_registered_env_bind:
  ^(inst [alpha |-> ``:compile_env``] preserves_outputs) reserved m /\
  (!st. (FST (m st)).ce_alloca_locals) /\
  (!ce. ce.ce_alloca_locals ==> ^preserves_outputs reserved (k ce)) ==>
  ^preserves_outputs reserved (comp_bind m k)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN ASSUME_TAC)) >>
  gen_tac >> disch_tac >>
  PURE_REWRITE_TAC [comp_bind_def, LET_THM, pairTheory.UNCURRY] >> BETA_TAC >>
  qpat_assum `!ce. ce.ce_alloca_locals ==> _` (qspec_then `FST (m st)` mp_tac) >>
  impl_tac >- first_assum MATCH_ACCEPT_TAC >>
  disch_then (qspec_then `SND (m st)` match_mp_tac) >>
  first_assum match_mp_tac >> first_assum ACCEPT_TAC
QED

val stmt_body_step =
  match_mp_tac (cj 2 (BETA_RULE output_state_statements)) >>
  (first_assum ACCEPT_TAC ORELSE (simp[compile_env_accfupds] >> NO_TAC));

val function_body_outputs = output_state_fixed_region ::
  output_state_internal_prologue_args ::
  CONJUNCTS output_state_entry_primitives @ CONJUNCTS output_state_statement_primitives @ context_outputs;

Triviality output_state_function_bodies:
  (!ce nr nk tr view stmts rt. ce.ce_alloca_locals ==>
    ^preserves_unit_outputs reserved (compile_guarded_body ce nr nk tr view stmts rt)) /\
  (!ce params rb nr nk tr view ctor n stmts rt.
    ^preserves_unit_outputs reserved (compile_internal_function ce params rb nr nk tr view ctor n stmts rt))
Proof
  BETA_TAC >> conj_tac >> REPEAT strip_compiler_args_tac >>
  PURE_REWRITE_TAC [compile_guarded_body_def, compile_internal_function_def] >>
  body_outputs_with_tac [stmt_body_step] function_body_outputs
QED

Triviality output_state_entry_bodies:
  (!ce args nr nk tr view stmts rt. ce.ce_alloca_locals ==>
    ^preserves_unit_outputs reserved (compile_external_function_body ce args nr nk tr view stmts rt)) /\
  (!ce pay nr nk tr view stmts rt. ce.ce_alloca_locals ==>
    ^preserves_unit_outputs reserved (compile_fallback_body ce pay nr nk tr view stmts rt)) /\
  (!ce args vars nr nk tr view stmts rt. ce.ce_alloca_locals ==>
    ^preserves_unit_outputs reserved (compile_common_function_body ce args vars nr nk tr view stmts rt))
Proof
  BETA_TAC >> rpt conj_tac >> REPEAT strip_compiler_args_tac >>
  PURE_REWRITE_TAC [compile_external_function_body_def, compile_fallback_body_def,
    compile_common_function_body_def, LET_THM]
  >- (ho_match_mp_tac (BETA_RULE output_state_registered_env_bind) >>
      conj_tac >- MATCH_ACCEPT_TAC (cj 1 (BETA_RULE output_state_register_args)) >>
      conj_tac >- simp[register_args_keep_alloca_locals] >>
      BETA_TAC >> REPEAT strip_compiler_args_tac >>
      match_mp_tac (cj 1 (BETA_RULE output_state_function_bodies)) >>
      first_assum ACCEPT_TAC)
  >- (body_outputs_tac function_body_outputs >>
      match_mp_tac (cj 1 (BETA_RULE output_state_function_bodies)) >> first_assum ACCEPT_TAC) >>
  BETA_TAC >> ho_match_mp_tac (BETA_RULE output_state_registered_env_bind) >>
  conj_tac >- MATCH_ACCEPT_TAC (cj 1 (BETA_RULE output_state_register_args)) >>
  conj_tac >- simp[register_args_keep_alloca_locals, kwarg_vars_keep_alloca_locals] >>
  BETA_TAC >> REPEAT strip_compiler_args_tac >>
  match_mp_tac (cj 1 (BETA_RULE output_state_function_bodies)) >>
  first_assum ACCEPT_TAC
QED

Triviality output_state_external_fn_body:
  (FST package).ce_alloca_locals ==>
  ^preserves_unit_outputs reserved (compile_external_fn_body package)
Proof
  BETA_TAC >> PairCases_on `package` >> PURE_REWRITE_TAC [compile_external_fn_body_def, FST] >>
  REPEAT strip_compiler_args_tac >> preserve_outputs_tac function_body_outputs >>
  match_mp_tac (cj 1 (BETA_RULE output_state_entry_bodies)) >> first_assum ACCEPT_TAC
QED

Triviality output_state_external_bodies:
  !ps. EVERY (\p. (FST (SND p)).ce_alloca_locals) ps ==>
    ^preserves_unit_outputs reserved (compile_external_fn_bodies ps)
Proof
  BETA_TAC >> Induct
  >- (PURE_REWRITE_TAC [EVERY_DEF, IMP_CLAUSES, compile_external_fn_bodies_def] >>
      preserve_outputs_tac []) >>
  gen_tac >> Cases_on `h` >>
  PURE_REWRITE_TAC [EVERY_DEF, pairTheory.SND, compile_external_fn_bodies_def] >> BETA_TAC >>
  preserve_outputs_tac function_body_outputs
  >- (match_mp_tac (BETA_RULE output_state_external_fn_body) >>
      FIRST_ASSUM (ACCEPT_TAC o REWRITE_RULE [SND])) >>
  first_x_assum match_mp_tac >> first_assum ACCEPT_TAC
QED

Triviality output_state_internal_bodies:
  !ps. ^preserves_unit_outputs reserved (compile_internal_fn_bodies ps)
Proof
  BETA_TAC >> Induct
  >- (PURE_REWRITE_TAC [compile_internal_fn_bodies_def] >> preserve_outputs_tac []) >>
  gen_tac >> PairCases_on `h` >> PURE_ONCE_REWRITE_TAC [compile_internal_fn_bodies_def] >>
  preserve_outputs_tac [cj 2 output_state_function_bodies]
QED

val external_package_ready = ``\(p:string # compile_env #
    (string # bool # bool # num # abi_dec_info) list #
    num # bool # bool # num # bool # bool # stmt list # type option).
  (FST (SND p)).ce_alloca_locals``;
val fallback_ready = ``OPTION_ALL (\(p:compile_env # bool # bool # num #
    bool # bool # stmt list # type option). (FST p).ce_alloca_locals)``;
val external_group_ready = ``\g.
  case g of ExternalSingle _ p => ^external_package_ready p
          | ExternalDefaults common _ _ _ => common.ec_env.ce_alloca_locals``;
val external_job_ready = ``\job.
  case job of ExternalLegacyJob p => ^external_package_ready p
            | ExternalCommonJob common _ => common.ec_env.ce_alloca_locals``;
val preserves_jobs_outputs = inst [alpha |-> ``:external_job list``] preserves_outputs;

Triviality output_state_linear_checks:
  EVERY ^external_package_ready packages ==>
  !sels method. ^preserves_unit_outputs reserved (compile_linear_fn_checks method sels packages)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_tac >> Induct
  >- (PURE_REWRITE_TAC [compile_linear_fn_checks_def] >> preserve_outputs_tac []) >>
  gen_tac >> PairCases_on `h` >> PURE_ONCE_REWRITE_TAC [compile_linear_fn_checks_def] >>
  preserve_outputs_tac [] >>
  match_mp_tac (BETA_RULE output_state_selector_case) >>
  match_mp_tac (BETA_RULE output_state_external_fn_body) >>
  fs[EVERY_MEM] >> metis_tac[alistTheory.ALOOKUP_MEM, FST, SND]
QED

Triviality output_state_fallback:
  ^fallback_ready fb ==>
  ^preserves_unit_outputs reserved
    (case fb of NONE => compile_empty_revert
      | SOME (ce,pay,nr,nk,tr,view,stmts,rt) => compile_fallback_body ce pay nr nk tr view stmts rt)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> Cases_on `fb`
  >- (PURE_REWRITE_TAC [optionTheory.OPTION_ALL_def, optionTheory.option_case_def, IMP_CLAUSES] >>
      preserve_outputs_tac (CONJUNCTS output_state_statement_primitives)) >>
  PairCases_on `x` >> simp[NoAsms] >>
  MATCH_ACCEPT_TAC (cj 2 (BETA_RULE output_state_entry_bodies))
QED

Triviality output_state_generate_runtime:
  EVERY ^external_package_ready external_fns /\ ^fallback_ready fallback ==>
  ^preserves_unit_outputs reserved
    (compile_generate_runtime sels external_fns internal_fns fallback dispatch buckets sz dbs info)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
  derive_outputs output_state_linear_checks >>
  PURE_REWRITE_TAC [compile_generate_runtime_def] >>
  preserve_outputs_with_tac
    [match_mp_tac (BETA_RULE output_state_fallback) >> first_assum ACCEPT_TAC,
     match_mp_tac (BETA_RULE output_state_external_bodies) >> first_assum ACCEPT_TAC]
    (output_state_internal_bodies :: CONJUNCTS output_state_runtime_dispatch)
QED

val ctor_register_step =
  ho_match_mp_tac (BETA_RULE output_state_registered_env_bind) >>
  conj_tac >- MATCH_ACCEPT_TAC (cj 2 (BETA_RULE output_state_register_args)) >>
  conj_tac >- simp[register_args_keep_alloca_locals] >>
  gen_tac >> BETA_TAC >> disch_tac;

Triviality output_state_generate_deploy:
  (has_ctor ==> ce.ce_alloca_locals) ==>
  ^preserves_unit_outputs reserved
    (compile_generate_deploy has_ctor n imm args sz internal_fns ce stmts pay nr nk tr)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> Cases_on `has_ctor` >>
  PURE_REWRITE_TAC [IMP_CLAUSES, compile_generate_deploy_def, COND_CLAUSES] >>
  REPEAT strip_compiler_args_tac
  >- (qabbrev_tac `guard = ce.ce_nonreentrant` >> PairCases_on `guard` >>
      body_outputs_with_tac [ctor_register_step, stmt_body_step]
        (output_state_internal_bodies :: function_body_outputs)) >>
  preserve_outputs_tac function_body_outputs
QED

Triviality output_state_group_entries:
  !es method common vars off. ^preserves_unit_outputs reserved
    (compile_group_entries method es common vars off)
Proof
  BETA_TAC >> Induct
  >- (PURE_REWRITE_TAC [compile_group_entries_def] >> preserve_outputs_tac []) >>
  gen_tac >> PairCases_on `h` >>
  PURE_ONCE_REWRITE_TAC [compile_group_entries_def] >>
  preserve_outputs_tac [] >>
  match_mp_tac (BETA_RULE output_state_selector_case) >>
  PURE_REWRITE_TAC [compile_entry_point_kwargs_def] >>
  preserve_outputs_tac (CONJUNCTS output_state_keyword_args @ function_body_outputs)
QED

Triviality output_state_external_groups:
  !groups method. EVERY ^external_group_ready groups ==>
    ^preserves_jobs_outputs reserved (compile_external_groups method groups)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> Induct
  >- (PURE_REWRITE_TAC [EVERY_DEF, IMP_CLAUSES, compile_external_groups_def] >> preserve_outputs_tac []) >>
  gen_tac >> namedCases_on `h` ["selector pkg", "common es specs off"]
  >- (PairCases_on `selector` >> Cases_on `pkg` >>
      PURE_REWRITE_TAC [EVERY_DEF, compile_external_groups_def] >> BETA_TAC >>
      PURE_REWRITE_TAC [external_group_case_def] >> BETA_TAC >>
      preserve_outputs_tac []
      >- (match_mp_tac (BETA_RULE output_state_selector_case) >>
          match_mp_tac (BETA_RULE output_state_external_fn_body) >>
          first_assum (ACCEPT_TAC o REWRITE_RULE [SND])) >>
      first_x_assum match_mp_tac >> first_assum ACCEPT_TAC) >>
  PURE_REWRITE_TAC [EVERY_DEF, compile_external_groups_def] >> BETA_TAC >>
  PURE_REWRITE_TAC [external_group_case_def] >> BETA_TAC >>
  preserve_outputs_tac (output_state_group_entries :: CONJUNCTS output_state_keyword_args) >>
  first_x_assum match_mp_tac >> first_assum ACCEPT_TAC
QED

Triviality group_jobs_keep_alloca_locals:
  !groups method st. EVERY ^external_group_ready groups ==>
    EVERY ^external_job_ready (FST (compile_external_groups method groups st))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> Induct
  >- simp[compile_external_groups_def, comp_return_def] >>
  gen_tac >> namedCases_on `h` ["selector pkg", "common es specs off"] >>
  TRY (PairCases_on `selector` >> Cases_on `pkg`) >>
  simp[compile_external_groups_def, comp_bind_def, comp_ignore_bind_def,
    comp_return_def, pairTheory.UNCURRY]
QED

Triviality output_state_external_jobs:
  !jobs. EVERY ^external_job_ready jobs ==>
    ^preserves_unit_outputs reserved (compile_external_jobs jobs)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> Induct
  >- (PURE_REWRITE_TAC [EVERY_DEF, IMP_CLAUSES, compile_external_jobs_def] >> preserve_outputs_tac []) >>
  gen_tac >> Cases_on `h` >>
  PURE_REWRITE_TAC [EVERY_DEF, compile_external_jobs_def] >> BETA_TAC >>
  PURE_REWRITE_TAC [external_job_case_def] >> BETA_TAC >>
  preserve_outputs_tac []
  >- (match_mp_tac (BETA_RULE output_state_external_bodies) >>
      PURE_REWRITE_TAC [EVERY_DEF, AND_CLAUSES] >> BETA_TAC >> first_assum ACCEPT_TAC) >>
  match_mp_tac (cj 3 (BETA_RULE output_state_entry_bodies)) >> first_assum ACCEPT_TAC
QED

Triviality output_state_group_dispatch:
  EVERY ^external_group_ready groups ==>
  ^preserves_jobs_outputs reserved (compile_group_dispatch_linear groups fall)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_tac >>
  derive_outputs output_state_external_groups >>
  PURE_REWRITE_TAC [compile_group_dispatch_linear_def] >>
  preserve_outputs_tac (CONJUNCTS output_state_runtime_dispatch)
QED

Triviality dispatch_jobs_keep_alloca_locals:
  EVERY ^external_group_ready groups ==>
  EVERY ^external_job_ready (FST (compile_group_dispatch_linear groups fall st))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >>
  simp[compile_group_dispatch_linear_def, comp_bind_def, comp_ignore_bind_def,
    comp_return_def, pairTheory.UNCURRY, BETA_RULE group_jobs_keep_alloca_locals]
QED

Triviality output_state_group_jobs_bind:
  EVERY ^external_group_ready groups /\
  (!jobs. EVERY ^external_job_ready jobs ==> ^preserves_unit_outputs reserved (k jobs)) ==>
  ^preserves_unit_outputs reserved (comp_bind (compile_group_dispatch_linear groups fall) k)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  gen_tac >> disch_tac >>
  PURE_REWRITE_TAC [comp_bind_def, LET_THM, pairTheory.UNCURRY] >> BETA_TAC >>
  qpat_assum `!jobs. EVERY _ jobs ==> _`
    (qspec_then `FST (compile_group_dispatch_linear groups fall st)` mp_tac) >>
  impl_tac >- (match_mp_tac (BETA_RULE dispatch_jobs_keep_alloca_locals) >>
      first_assum ACCEPT_TAC) >>
  disch_then (qspec_then `SND (compile_group_dispatch_linear groups fall st)` match_mp_tac) >>
  match_mp_tac (action_output_rule (BETA_RULE output_state_group_dispatch)) >>
  conj_tac >> first_assum ACCEPT_TAC
QED

Triviality output_state_generate_grouped:
  EVERY ^external_group_ready groups /\ ^fallback_ready fallback ==>
  ^preserves_unit_outputs reserved (compile_generate_grouped_runtime groups internal_fns fallback)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  PURE_REWRITE_TAC [compile_generate_grouped_runtime_def] >>
  preserve_outputs_with_tac
    [(ho_match_mp_tac (BETA_RULE output_state_group_jobs_bind) >> conj_tac) >|
       [first_assum ACCEPT_TAC, gen_tac >> disch_tac >> BETA_TAC],
     match_mp_tac (BETA_RULE output_state_external_jobs) >> first_assum ACCEPT_TAC,
     match_mp_tac (BETA_RULE output_state_fallback) >> first_assum ACCEPT_TAC]
    [output_state_internal_bodies]
QED

Triviality built_unit_env_has_alloca_locals[simp]:
  (build_compile_env_unit mods src vis mut name args ret stmts tr).ce_alloca_locals
Proof
  simp[build_compile_env_unit_def, pairTheory.UNCURRY]
QED

Triviality packaged_unit_env_updates_keep_alloca_locals[simp]:
  (update_cenv_ret_abi ce ret).ce_alloca_locals = ce.ce_alloca_locals /\
  (update_cenv_nonreentrant ce nr nk tr view).ce_alloca_locals = ce.ce_alloca_locals
Proof
  simp[update_cenv_ret_abi_def, update_cenv_nonreentrant_def]
QED

Triviality unit_external_package_ready[simp]:
  ^external_package_ready
    (set_external_package_target target (package_external_fn_unit mods tr nkeys sf))
Proof
  PairCases_on `sf` >>
  simp[package_external_fn_unit_def, set_external_package_target_def] >>
  IF_CASES_TAC >> simp[]
QED

Triviality unit_external_group_ready[simp]:
  ^external_group_ready (package_external_group_unit mods target tr nkeys sf)
Proof
  PairCases_on `sf` >>
  simp[package_external_group_unit_def] >>
  IF_CASES_TAC >>
  simp[package_external_fn_unit_def, set_external_package_target_def] >>
  IF_CASES_TAC >> simp[]
QED

Triviality unit_fallback_package_ready[simp]:
  ^fallback_ready
    (set_fallback_package_target target (package_fallback_fn_unit mods tr nkeys sf))
Proof
  Cases_on `sf` >> TRY (PairCases_on `x`) >>
  simp[package_fallback_fn_unit_def, set_fallback_package_target_def] >>
  IF_CASES_TAC >> simp[]
QED

Triviality unit_ctor_package_ready[simp]:
  (FST (set_constructor_package_target target
    (package_constructor_unit mods tr nkeys sf))).ce_alloca_locals
Proof
  PairCases_on `sf` >>
  simp[package_constructor_unit_def, set_constructor_package_target_def]
QED

fun runner_output_tac rule =
  first_assum (fn success =>
    match_mp_tac (PART_MATCH (snd o dest_conj o fst o dest_imp)
      (BETA_RULE rule) (concl success)) >>
    conj_tac >| [ALL_TAC, ACCEPT_TAC success]);

Triviality lowering_runtime_packaged_outputs:
  lower_vyper_runtime_unit_mods mods exps rpolicy = SOME unit ==>
  ^packaged_outputs unit
Proof
  BETA_TAC >> simp[lower_vyper_runtime_unit_mods_def] >>
  pairarg_tac >> simp[] >>
  disch_then (CONJUNCTS_THEN2 (K ALL_TAC) mp_tac) >>
  rename1 `classify_functions_unit _ _ = (exts,_,_,_,_)` >>
  Cases_on `EXISTS (external_has_defaults o SND) exts` >> simp[]
  >- (Cases_on `EVERY (external_defaults_no_sha256 o SND) exts` >> simp[] >>
      disch_tac >> runner_output_tac output_state_run_grouped_lowering >>
      match_mp_tac (BETA_RULE output_state_generate_grouped) >>
      simp[EVERY_MAP, EVERY_MEM, BETA_RULE unit_external_group_ready,
        BETA_RULE unit_fallback_package_ready]) >>
  disch_tac >> runner_output_tac output_state_run_lowering >>
  match_mp_tac (BETA_RULE output_state_generate_runtime) >>
  simp[EVERY_MAP, EVERY_MEM, combinTheory.o_DEF,
    BETA_RULE unit_external_package_ready, BETA_RULE unit_fallback_package_ready]
QED

Triviality lowering_deploy_packaged_outputs:
  lower_vyper_deploy_unit_mods mods exps rpolicy runtime_bytecode = SOME unit ==>
  ^packaged_outputs unit
Proof
  BETA_TAC >> simp[lower_vyper_deploy_unit_mods_def] >>
  pairarg_tac >> simp[] >> pairarg_tac >> simp[] >> strip_tac >>
  runner_output_tac output_state_run_deploy_lowering >>
  match_mp_tac (BETA_RULE output_state_generate_deploy) >>
  Cases_on `ctor_fn` >> gvs[] >>
  qpat_x_assum `set_constructor_package_target _ _ = _`
    (mp_tac o Q.AP_TERM `FST`) >>
  simp[] >> disch_then (SUBST1_TAC o SYM) >> simp[]
QED

Theorem lowering_runtime_unique_nonassign_outputs:
  ^lowering_runtime_unique_nonassign_outputs_statement
Proof
  BETA_TAC >> MATCH_ACCEPT_TAC (without_prefix lowering_runtime_packaged_outputs)
QED

Theorem lowering_deploy_unique_nonassign_outputs:
  ^lowering_deploy_unique_nonassign_outputs_statement
Proof
  BETA_TAC >> MATCH_ACCEPT_TAC (without_prefix lowering_deploy_packaged_outputs)
QED

Theorem lower_vyper_unit_decimal_outputs:
  !deploy mods exps rp runtime_bc unit.
    (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
     else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit ==>
    ^unit_decimal_outputs unit
Proof
  Cases >> BETA_TAC >> simp[] >> rpt strip_tac
  >- (drule (BETA_RULE (Q.INST [`track_prefix` |-> `T`] lowering_deploy_packaged_outputs)) >>
      simp_tac bool_ss []) >>
  drule (BETA_RULE (Q.INST [`track_prefix` |-> `T`] lowering_runtime_packaged_outputs)) >>
  simp_tac bool_ss []
QED

Theorem lower_vyper_unit_output_names:
  !deploy mods exps rp runtime_bc unit.
    (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
     else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit ==>
    ^unit_output_names_ok unit
Proof
  rpt strip_tac >>
  drule (BETA_RULE (SPEC_ALL lower_vyper_unit_decimal_outputs)) >>
  simp[EVERY_MEM] >> rpt strip_tac >>
  first_x_assum (drule_all_then strip_assume_tac) >> simp[]
QED

Triviality protect_fixed_region_output:
  ^ordinary_output_state_ok reserved st /\
  compile_fixed_region_with_id sz st = ((aid,buf),next) ==>
  ?v inst. buf.buf_operand = Var v /\
    inst = mk_inst aid ASSIGN [Lit 0w] [v] /\
    MEM inst (state_insts next) /\
    ^(subst [``protected:string set`` |-> ``{v}:string set``] output_state_ok) reserved next
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) >>
  mp_tac (BETA_RULE (Q.SPEC `st` (BETA_RULE (Q.INST [
    `sz` |-> `sz`, `protected` |-> `{}:string set`] output_state_fixed_region)))) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  PURE_ASM_REWRITE_TAC [SND] >>
  disch_then (funpow 3 (CONJUNCTS_THEN2 ASSUME_TAC) (K ALL_TAC)) >>
  qabbrev_tac `v = STRING #"%" (toString st.cs_next_var)` >>
  qabbrev_tac `inst = mk_inst aid ASSIGN [Lit 0w] [v]` >>
  `buf.buf_operand = Var v` by
    (drule (SPEC_ALL compile_fixed_region_with_id_result) >> simp[Abbr `v`]) >>
  `state_insts next = state_insts st ++ [inst]` by
    (qpat_assum `compile_fixed_region_with_id _ _ = _` mp_tac >>
     simp[NoAsms, compile_fixed_region_with_id_def, fresh_id_def, fresh_var_def, emit_def,
       comp_bind_def, comp_ignore_bind_def, comp_return_def, Abbr `inst`, Abbr `v`] >>
     strip_tac >> qpat_assum `_ = next` (SUBST1_TAC o SYM) >>
     simp[state_insts_def, all_blocks_def, FLAT_APPEND, APPEND_ASSOC]) >>
  qexistsl_tac [`v`, `inst`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- simp[Abbr `inst`] >>
  conj_tac >- simp[] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  `v NOTIN reserved /\ (!i. MEM i (state_insts st) ==> ~MEM v i.inst_outputs)` by
    (qunabbrev_tac `v` >>
     match_mp_tac (BETA_RULE (Q.INST [`n` |-> `st.cs_next_var`,
       `protected` |-> `{}:string set`] fresh_name_free)) >>
     conj_tac >- first_assum ACCEPT_TAC >> simp[]) >>
  PURE_ASM_REWRITE_TAC [IN_SING, MEM_APPEND, MEM] >>
  `MEM v inst.inst_outputs` by simp[Abbr `inst`, mk_inst_def] >>
  gen_tac >> disch_then SUBST1_TAC >> qexists_tac `inst` >> metis_tac[]
QED

Theorem lowering_fixed_region_stmts_output:
  ^output_state_without_prefix {} st /\
  compile_fixed_region_with_id sz st = ((aid,buf),entry) /\ ce.ce_alloca_locals /\
  compile_stmts ce lc ty stmts entry = ((),last) ==>
  ?v i. buf.buf_operand = Var v /\ MEM i (state_insts last) /\ MEM v i.inst_outputs /\
        !j. MEM j (state_insts last) /\ MEM v j.inst_outputs ==> j = i
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 3 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  mp_tac (BETA_RULE (Q.INST [`next` |-> `entry`, `reserved` |-> `{}:string set`]
    (without_prefix protect_fixed_region_output))) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `v` (qx_choose_then `fixed_inst`
    (funpow 3 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC))) >>
  mp_tac (BETA_RULE (Q.SPECL [`ce`, `lc`, `ty`, `stmts`, `{}:string set`]
    (BETA_RULE (Q.INST [`protected` |-> `{v}:string set`]
      (cj 2 (without_prefix output_state_statements)))))) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `entry` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  PURE_ASM_REWRITE_TAC [SND] >>
  disch_then (funpow 3 (CONJUNCTS_THEN2 (K ALL_TAC)) (qspec_then `v` mp_tac)) >>
  simp[IN_SING] >>
  disch_then (qx_choose_then `i` strip_assume_tac) >>
  qexistsl_tac [`v`, `i`] >> simp[]
QED

Theorem lowering_deploy_entry_output_state:
  (has_ctor ==> ce.ce_alloca_locals) ==>
  ^output_state_without_prefix {}
    (SND (compile_generate_deploy has_ctor n imm args sz [] ce stmts pay nr nk tr
           (initial_compile_state "__deploy")))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`protected` |-> `{}:string set`,
    `reserved` |-> `{}:string set`, `internal_fns` |-> `[]`] (without_prefix output_state_generate_deploy))) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `initial_compile_state "__deploy"` match_mp_tac) >>
  simp[initial_compile_state_insts]
QED

Theorem lowering_internal_entry_output_state:
  ^output_state_without_prefix {} st /\
  compile_internal_fn_bodies prefix st = ((),before) /\
  new_block label before = (old,entry) ==>
  ^output_state_without_prefix {} entry
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN ASSUME_TAC)) >>
  mp_tac (BETA_RULE (Q.SPEC `prefix` (BETA_RULE (Q.INST [`protected` |-> `{}:string set`,
    `reserved` |-> `{}:string set`] (without_prefix output_state_internal_bodies))))) >>
  disch_then (qspec_then `st` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
  PURE_ASM_REWRITE_TAC [SND] >> disch_then ASSUME_TAC >>
  `state_insts entry = state_insts before /\ before.cs_next_var <= entry.cs_next_var` by
    gvs[new_block_def, state_insts_def, all_blocks_def, MAP_APPEND, FLAT_APPEND] >>
  match_mp_tac (BETA_RULE (Q.INST [`st` |-> `before`, `protected` |-> `{}:string set`,
    `reserved` |-> `{}:string set`] (without_prefix output_state_preserved_without_instructions))) >>
  conj_tac >- first_assum ACCEPT_TAC >> conj_tac >> first_assum ACCEPT_TAC
QED

Triviality fixed_region_then_outputs:
  ^ordinary_output_state_ok {} start /\
  compile_fixed_region_with_id sz start = ((aid,buf),entry) /\
  action entry = ((),last) /\
  ci_mono entry last /\ (!protected. ^preserves_unit_outputs {} action) ==>
  !v i. buf.buf_operand = Var v /\
    MEM i (state_insts last) /\ MEM v i.inst_outputs ==>
    i = mk_inst aid ASSIGN [Lit 0w] [v]
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 4 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  mp_tac (BETA_RULE (Q.INST [`st` |-> `start:compile_state`,
    `next` |-> `entry:compile_state`, `reserved` |-> `{}:string set`] protect_fixed_region_output)) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`v`,`decl`] (funpow 3 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC)) >>
  qpat_assum `!p st. _ ==> _` (qspecl_then [`{v}`,`entry`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  PURE_ASM_REWRITE_TAC [SND] >>
  disch_then (funpow 3 (CONJUNCTS_THEN2 kall_tac) (qspec_then `v` mp_tac)) >>
  simp_tac (srw_ss()) [] >>
  strip_tac >>
  `MEM decl (state_insts last)` by
    (qpat_assum `ci_mono entry last` (mp_tac o REWRITE_RULE [ci_mono_def]) >>
     disch_then (mp_tac o MATCH_MP state_insts_cs_extends o CONJUNCT1) >>
     disch_then SUBST1_TAC >> PURE_REWRITE_TAC [MEM_APPEND] >> DISJ1_TAC >> first_assum ACCEPT_TAC) >>
  `MEM v decl.inst_outputs` by
    (qpat_assum `decl = mk_inst _ _ _ _` SUBST1_TAC >> simp[mk_inst_def]) >>
  `decl = i` by
    (qpat_assum `!j. MEM j (state_insts last) /\ MEM v j.inst_outputs ==> j = i`
      (qspec_then `decl` match_mp_tac) >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  rpt strip_tac >>
  `i' = i` by metis_tac[] >>
  metis_tac[]
QED

val deploy_value_check = ``\pay.
  if ~pay then do cv <- emit_op CALLVALUE []; no_val <- emit_op ISZERO [cv];
                  emit_void ASSERT [no_val] od else return ()``;

val deploy_after_immutable_base = ``\ce args data_sz nr nk tr stmts n cap imm_operand.
  do registered <- compile_register_constructor_args
      (ce with ce_imm_alloca := (if cap > 0 then SOME imm_operand else NONE)) args 0 data_sz;
     (if nr then let (_,_,_,view) = ce.ce_nonreentrant in
        compile_nonreentrant_lock nk tr view else return ());
     exit_lbl <- fresh_label "ctor_exit";
     compile_stmts (registered with ce_ctor_exit_label := SOME exit_lbl) NoLoop NoneT stmts;
     cs <- comp_get;
     (if block_is_terminated cs then return () else emit_inst JMP [Label exit_lbl] []);
     new_block exit_lbl;
     (if nr then let (_,_,_,view) = ce.ce_nonreentrant in
        compile_nonreentrant_unlock nk tr view else return ());
     compile_constructor_epilogue n cap imm_operand
  od``;

Triviality deploy_value_check_outputs:
  ^preserves_unit_outputs reserved (^deploy_value_check pay)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> preserve_outputs_tac []
QED

Triviality deploy_after_immutable_base_outputs:
  ce.ce_alloca_locals ==>
  ^preserves_unit_outputs reserved (^deploy_after_immutable_base ce args data_sz nr nk tr stmts n cap imm_operand)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  qabbrev_tac `guard = ce.ce_nonreentrant` >> PairCases_on `guard` >>
  body_outputs_with_tac [ctor_register_step, stmt_body_step] function_body_outputs
QED

Theorem lowering_deploy_entry_immutable_base_output:
  compile_generate_deploy T n cap args data_sz [] ce stmts pay nr nk tr
    (initial_compile_state "__deploy") = ((),last) /\
  compile_fixed_region_with_id cap
    (SND (^deploy_value_check pay (initial_compile_state "__deploy"))) = ((aid,buf),entry) /\
  ce.ce_alloca_locals /\ 0 < cap /\ ci_mono entry last ==>
  !v i. buf.buf_operand = Var v /\ MEM i (state_insts last) /\ MEM v i.inst_outputs ==>
    i = mk_inst aid ASSIGN [Lit 0w] [v]
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  qabbrev_tac `start = SND (^deploy_value_check pay (initial_compile_state "__deploy"))` >>
  qabbrev_tac `action = ^deploy_after_immutable_base ce args data_sz nr nk tr stmts n cap buf.buf_operand` >>
  `compile_generate_deploy T n cap args data_sz [] ce stmts pay nr nk tr =
      comp_bind (^deploy_value_check pay)
        (\u. comp_bind (compile_fixed_region_with_id cap)
                (\p. ^deploy_after_immutable_base ce args data_sz nr nk tr stmts n cap (SND p).buf_operand))` by
    (`(\u:unit. comp_return ()) = comp_return` by simp[FUN_EQ_THM, oneTheory.one] >>
     ASM_SIMP_TAC (bool_ss ++ ETA_ss) [compile_generate_deploy_def, COND_CLAUSES,
       compile_internal_fn_bodies_def, comp_ignore_bind_def, GREATER_DEF,
       comp_bind_assoc, fragFuelTheory.comp_bind_return,
       exprSimAccountsTheory.comp_bind_comp_return]) >>
  `action entry = ((),last)` by
    (qpat_assum `compile_generate_deploy T _ _ _ _ [] _ _ _ _ _ _ _ = _` mp_tac >>
     qpat_assum `compile_generate_deploy T _ _ _ _ [] _ _ _ _ _ _ = _` SUBST1_TAC >>
     qabbrev_tac `guard = ^deploy_value_check pay (initial_compile_state "__deploy")` >>
     PairCases_on `guard` >>
     gvs[Once comp_bind_def, markerTheory.Abbrev_def, pairTheory.UNCURRY] >>
     fs[Once comp_bind_def, pairTheory.UNCURRY]) >>
  match_mp_tac (BETA_RULE (Q.INST [`start` |-> `start:compile_state`,
    `action` |-> `action:unit compiler`, `sz` |-> `cap:num`] (without_prefix fixed_region_then_outputs))) >>
  conj_tac
  >- (qunabbrev_tac `start` >> CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
      match_mp_tac (BETA_RULE (Q.SPEC `initial_compile_state "__deploy"`
        (BETA_RULE (Q.INST [`protected` |-> `{}:string set`,
          `reserved` |-> `{}:string set`] (without_prefix deploy_value_check_outputs))))) >>
      simp[initial_compile_state_insts]) >>
  conj_tac >- (qunabbrev_tac `start` >> CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> first_assum ACCEPT_TAC) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  gen_tac >> qunabbrev_tac `action` >> CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  match_mp_tac (without_prefix deploy_after_immutable_base_outputs) >> first_assum ACCEPT_TAC
QED
Theorem compile_deploy_entry_actions:
  compile_generate_deploy T n cap args data_sz [] ce stmts pay nr nk tr =
    do ^deploy_value_check pay;
       imm_operand <- (if cap > 0 then
         do p <- compile_fixed_region_with_id cap; return (SND p).buf_operand od
         else return (Lit 0w));
       ^deploy_after_immutable_base ce args data_sz nr nk tr stmts n cap imm_operand
    od
Proof
  `(\u:unit. comp_return ()) = comp_return` by simp[FUN_EQ_THM, oneTheory.one] >>
  ASM_SIMP_TAC (bool_ss ++ ETA_ss) [compile_generate_deploy_def, COND_CLAUSES,
    compile_internal_fn_bodies_def, comp_ignore_bind_def,
    exprSimAccountsTheory.comp_bind_comp_return]
QED

val internal_entry_actions = ``\ce (params:(string # bool) list) has_return_buf.
  do rb <- (if has_return_buf then
       do opnd <- emit_op PARAM [Lit 0w]; return (SOME opnd) od
     else return NONE);
     registered <- compile_internal_prologue_args ce params (if has_return_buf then 1 else 0);
     rpc <- emit_op RETPC_PARAM [Lit (n2w (SND registered))];
     return (rb,FST registered,rpc)
  od``;

val internal_body_actions = ``\ce rb registered rpc imm_opt nr nk tr view stmts rt.
  do (case rt of SOME ty => if ce.ce_returns_count > 0 then
         do compile_alloc_buffer (type_memory_bytes ce ty); return () od
       else return () | NONE => return ());
     (if nr then compile_nonreentrant_lock nk tr view else return ());
     compile_stmts
       (registered with <|
          ce_return_buf :=
            (case (rb,ce.ce_return_buf) of
               (SOME param_op, SOME (MemLoc _ sz)) => SOME (PtrVar param_op sz)
             | _ => ce.ce_return_buf);
          ce_return_pc := SOME (PtrVar rpc 0);
          ce_imm_alloca := imm_opt;
          ce_alloca_locals := T |>) NoLoop
       (case rt of SOME ty => ty | NONE => BaseT BoolT) stmts;
     cs <- comp_get;
     (if block_is_terminated cs then return () else
        do (if nr then compile_nonreentrant_unlock nk tr view else return ());
           (case rt of NONE => emit_inst RET [rpc] [] | SOME _ => emit_inst INVALID [] [])
        od);
     return ()
  od``;

val internal_after_fixed_region = ``\ce params has_rb imm_opt nr nk tr view stmts rt.
  do entry <- ^internal_entry_actions ce params has_rb;
     ^internal_body_actions ce (FST entry) (FST (SND entry)) (SND (SND entry))
       imm_opt nr nk tr view stmts rt
  od``;

Theorem compile_internal_function_actions:
  compile_internal_function ce params has_rb nr nk tr view ctor cap stmts rt =
    do imm_opt <- (if ctor /\ cap > 0 then
         do p <- compile_fixed_region_with_id cap; return (SOME (SND p).buf_operand) od
         else return NONE);
       ^internal_after_fixed_region ce params has_rb imm_opt nr nk tr view stmts rt
    od
Proof
  simp_tac (bool_ss ++ ETA_ss) [compile_internal_function_def, comp_ignore_bind_def,
    comp_bind_assoc, fragFuelTheory.comp_bind_return, FST, SND,
    compileEnvTheory.compile_env_fupdcanon]
QED

Triviality internal_entry_outputs:
  ^(inst [alpha |-> ``:operand option # compile_env # operand``]
    preserves_outputs) reserved (^internal_entry_actions ce params has_rb)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  preserve_outputs_tac [output_state_internal_prologue_args]
QED

Triviality internal_body_outputs:
  ^preserves_unit_outputs reserved (^internal_body_actions ce rb registered rpc imm_opt nr nk tr view stmts rt)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  body_outputs_with_tac [stmt_body_step] function_body_outputs
QED

Theorem lowering_internal_immutable_base_output:
  ^output_state_without_prefix {} start /\
  compile_fixed_region_with_id cap start = ((aid,buf),entry) /\
  ^internal_after_fixed_region ce params has_rb (SOME buf.buf_operand) nr nk tr view stmts rt entry = ((),last) /\
  ci_mono entry last ==>
  !v i. buf.buf_operand = Var v /\ MEM i (state_insts last) /\ MEM v i.inst_outputs ==>
    i = mk_inst aid ASSIGN [Lit 0w] [v]
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  match_mp_tac (BETA_RULE (Q.INST [
    `action` |-> `^internal_after_fixed_region ce params has_rb (SOME buf.buf_operand) nr nk tr view stmts rt`,
    `sz` |-> `cap:num`] (without_prefix fixed_region_then_outputs))) >>
  conj_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  ntac 3 (conj_tac >- first_assum ACCEPT_TAC) >>
  gen_tac >> ho_match_mp_tac (without_prefix output_state_bind) >> conj_tac
  >- MATCH_ACCEPT_TAC (without_prefix internal_entry_outputs) >>
  gen_tac >> BETA_TAC >> MATCH_ACCEPT_TAC (without_prefix internal_body_outputs)
QED
