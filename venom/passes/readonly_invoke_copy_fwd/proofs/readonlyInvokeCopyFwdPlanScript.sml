(* Forwarding certificates retain the analysis used at each successful step.
   In particular, a block trace does NOT silently rebuild its DFG.  The
   function certificate records round boundaries, where only the DFG changes.
   Safety of these traces is a separate obligation, not a constructor rule. *)
Theory readonlyInvokeCopyFwdPlan
Ancestors
  readonlyInvokeCopyFwdDefs readonlyMemoryArgsProps indexedLists dfgAnalysisProps
  invokeCopyFwdTransport invokeCopyFwdCommonDefs
  list rich_list pair option passSharedDefs allocaRemapSSA venomInst venomFnInstsProofs

Datatype:
  ricf_forward_event = <|
    rfe_ctx : icf_ctx;
    rfe_rule : icf_ctx -> ir_function -> basic_block -> instruction ->
      (instruction # num) list -> instruction -> bool option;
    rfe_live_fn : ir_function;
    rfe_index : num;
    rfe_source : string option;
    rfe_sites : (instruction # num) list
  |>
End

(* The selected operand is exactly the one used by ricf_pass_block,
   including the non-variable-source branch. *)
Definition ricf_event_source_def:
  ricf_event_source e bb =
    case e.rfe_source of
      SOME sv => Var sv
    | NONE => EL 1 (EL e.rfe_index bb.bb_instructions).inst_operands
End

Definition ricf_event_ok_def:
  ricf_event_ok e bb <=>
    ricf_try_forward e.rfe_rule e.rfe_ctx e.rfe_live_fn bb e.rfe_index =
      SOME (SOME (e.rfe_source, e.rfe_sites))
End

Definition ricf_event_apply_def:
  ricf_event_apply e bb =
    bb with bb_instructions :=
      ricf_apply_forward bb.bb_instructions e.rfe_index
        (ricf_event_source e bb) e.rfe_sites
End

(* Roots and size refer to the pre-step MCOPY, not the NOP left behind.
   Instruction identities are stable throughout a block trace. *)
Definition ricf_event_copy_def:
  ricf_event_copy e bb = EL e.rfe_index bb.bb_instructions
End

Definition ricf_event_roots_def:
  ricf_event_roots e bb =
    case (ricf_event_copy e bb).inst_operands of
      [Var dst; src; sz] =>
        (case (icf_assign_root e.rfe_ctx.icf_multi_defined e.rfe_ctx.icf_dfg {} dst,
               icf_assign_root_op e.rfe_ctx.icf_multi_defined e.rfe_ctx.icf_dfg src) of
           (SOME d, SOME s) => SOME (d,s,sz)
         | _ => NONE)
    | _ => NONE
End

Inductive ricf_block_trace:
[~nil:]
  (!bb. ricf_block_trace bb [] bb)
[~cons:]
  (!bb e es bb'.
    ricf_event_ok e bb /\
    ricf_block_trace (ricf_event_apply e bb) es bb' ==>
    ricf_block_trace bb (e::es) bb')
End

Theorem ricf_one_forward_certificate:
  !rule fn ctx bb k sv sites.
  ricf_try_forward rule ctx fn bb k = SOME (SOME (sv, sites)) ==>
  ricf_block_trace bb
    [<| rfe_ctx := ctx; rfe_rule := rule; rfe_live_fn := fn; rfe_index := k;
        rfe_source := sv; rfe_sites := sites |>]
    (ricf_event_apply
      <| rfe_ctx := ctx; rfe_rule := rule; rfe_live_fn := fn; rfe_index := k;
         rfe_source := sv; rfe_sites := sites |> bb)
Proof
  rpt gen_tac >> strip_tac >> irule ricf_block_trace_cons >>
  simp[ricf_event_ok_def, ricf_block_trace_nil]
QED

Theorem ricf_block_trace_append:
  !bb es mid. ricf_block_trace bb es mid ==>
    !fs last. ricf_block_trace mid fs last ==>
      ricf_block_trace bb (es ++ fs) last
Proof
  ho_match_mp_tac ricf_block_trace_ind >> rpt strip_tac >> simp[] >>
  metis_tac[ricf_block_trace_cons]
QED

Theorem ricf_event_copy_shape:
  ricf_event_ok e bb ==>
  e.rfe_index < LENGTH bb.bb_instructions /\
  (ricf_event_copy e bb).inst_opcode = MCOPY /\
  ?dst src sz.
    (ricf_event_copy e bb).inst_operands = [Var dst; src; sz]
Proof
  simp[ricf_event_ok_def, ricf_event_copy_def, ricf_try_forward_def] >>
  strip_tac >> gvs[AllCaseEqs()] >> metis_tac[]
QED

Theorem ricf_event_root_checks:
  ricf_event_ok e bb /\
  (ricf_event_copy e bb).inst_operands = [Var dst; src; sz] ==>
  ?d s di aliases.
    icf_assign_root e.rfe_ctx.icf_multi_defined e.rfe_ctx.icf_dfg {} dst = SOME d /\
    icf_assign_root_op e.rfe_ctx.icf_multi_defined e.rfe_ctx.icf_dfg src = SOME s /\
    dfg_get_def e.rfe_ctx.icf_dfg d = SOME di /\ icf_is_alloca di /\
    icf_collect_aliases e.rfe_ctx.icf_multi_defined e.rfe_ctx.icf_dfg d = SOME aliases /\
    ricf_event_roots e bb = SOME (d,s,sz)
Proof
  simp[ricf_event_ok_def, ricf_event_roots_def, ricf_event_copy_def,
       ricf_try_forward_def] >>
  strip_tac >> gvs[AllCaseEqs(), icf_is_alloca_def] >> metis_tac[]
QED

Theorem ricf_event_roots_exist:
  ricf_event_ok e bb ==> ?d s sz. ricf_event_roots e bb = SOME (d,s,sz)
Proof
  strip_tac >> drule ricf_event_copy_shape >> strip_tac >>
  metis_tac[ricf_event_root_checks]
QED

Theorem ricf_event_prefix_and_copy:
  ricf_event_ok e bb ==>
    LENGTH (ricf_event_apply e bb).bb_instructions = LENGTH bb.bb_instructions /\
    EL e.rfe_index (ricf_event_apply e bb).bb_instructions =
      mk_nop_inst (ricf_event_copy e bb) /\
    (!i. i < e.rfe_index ==>
      EL i (ricf_event_apply e bb).bb_instructions = EL i bb.bb_instructions)
Proof
  simp[ricf_event_ok_def, ricf_event_apply_def, ricf_event_copy_def] >>
  metis_tac[ricf_try_forward_prefix_and_copy]
QED

(* This equation retains ALL matching positions, including two readonly
   parameters of the same call.  No single-pair-per-call assumption. *)
Theorem ricf_event_operand:
  i < LENGTH bb.bb_instructions /\ i <> e.rfe_index /\
  j < LENGTH (EL i bb.bb_instructions).inst_operands ==>
  EL j (EL i (ricf_event_apply e bb).bb_instructions).inst_operands =
    if MEM ((EL i bb.bb_instructions).inst_id,j)
         (MAP (\(ri,p). (ri.inst_id,p)) e.rfe_sites)
    then ricf_event_source e bb
    else EL j (EL i bb.bb_instructions).inst_operands
Proof
  simp[ricf_event_apply_def, ricf_apply_forward_def, EL_MAPi] >>
  strip_tac >>
  qmatch_goalsub_abbrev_tac `NULL ps` >>
  Cases_on `NULL ps` >> simp[EL_MAPi] >>
  gvs[Abbr `ps`, MEM_MAP, MEM_FILTER, pairTheory.EXISTS_PROD,
      NULL_EQ, FILTER_EQ_NIL, EVERY_MEM, pairTheory.FORALL_PROD] >>
  metis_tac[]
QED

Theorem ricf_event_ids:
  MAP (\inst. inst.inst_id) (ricf_event_apply e bb).bb_instructions =
  MAP (\inst. inst.inst_id) bb.bb_instructions
Proof
  simp[LIST_EQ_REWRITE, ricf_event_apply_def, ricf_apply_forward_def,
       EL_MAPi, EL_MAP] >> rpt strip_tac >>
  rw[mk_nop_inst_def]
QED

Theorem ricf_block_trace_ids:
  !bb es bb'. ricf_block_trace bb es bb' ==>
    bb'.bb_label = bb.bb_label /\
    MAP (\inst. inst.inst_id) bb'.bb_instructions =
      MAP (\inst. inst.inst_id) bb.bb_instructions
Proof
  ho_match_mp_tac ricf_block_trace_ind >>
  simp[ricf_event_ids, ricf_event_apply_def] >>
  rpt strip_tac >>
  qspec_then `e` (qspec_then `bb` mp_tac) ricf_event_ids >>
  simp[ricf_event_apply_def]
QED

val ricf_rule_site_ok = ``\fn live ctx.
  MAP (\i. i.inst_id) (fn_insts live) = MAP (\i. i.inst_id) (fn_insts fn) /\
  ctx.icf_dfg = dfg_build_function live /\
  ctx.icf_bp = bp_analyze (cfg_analyze fn) fn``;

val ricf_rules_agree = ``\fn
  (rule : icf_ctx -> ir_function -> basic_block -> instruction ->
    (instruction # num) list -> instruction -> bool option) rule'.
  !ctx live bb copy_inst sites dst_inst.
    ^ricf_rule_site_ok fn live ctx ==>
    rule ctx live bb copy_inst sites dst_inst =
    rule' ctx live bb copy_inst sites dst_inst``;

Triviality ricf_pass_block_rule_calls:
  ^ricf_rules_agree fn rule rule' /\
  ^ricf_rule_site_ok fn (curr with fn_blocks := pre ++ [bb] ++ post) ctx ==>
  ricf_pass_block rule ctx curr pre post bb =
    ricf_pass_block rule' ctx curr pre post bb /\
  OPTION_ALL (\(_, next_ctx, next_bb).
    ^ricf_rule_site_ok fn (curr with fn_blocks := pre ++ [next_bb] ++ post) next_ctx)
    (ricf_pass_block rule ctx curr pre post bb)
Proof
  BETA_TAC >> strip_tac >>
  PURE_REWRITE_TAC[ricf_pass_block_def, LET_THM] >> BETA_TAC >>
  qmatch_goalsub_abbrev_tac
    `FOLDL advance start indices = FOLDL advance' start indices` >>
  qspecl_then [`OPTION_ALL (\(_, live_ctx, block).
    ^ricf_rule_site_ok fn (curr with fn_blocks := pre ++ [block] ++ post) live_ctx)`,
    `advance`, `advance'`, `indices`, `start`] mp_tac FOLDL_CONG_invariant >>
  impl_tac
  >- (simp[Abbr `start`, Abbr `advance`, Abbr `advance'`, FORALL_OPTION, FORALL_PROD] >>
      rpt gen_tac >> strip_tac >>
      qmatch_goalsub_rename_tac `ricf_try_forward rule live_ctx _ cur_bb i` >>
      Cases_on `i >= LENGTH cur_bb.bb_instructions` >> simp[] >>
      Cases_on `(EL i cur_bb.bb_instructions).inst_opcode <> MCOPY` >> simp[] >>
      `!copy_inst sites dst_inst.
         rule' live_ctx (curr with fn_blocks := pre ++ [cur_bb] ++ post)
           cur_bb copy_inst sites dst_inst =
         rule live_ctx (curr with fn_blocks := pre ++ [cur_bb] ++ post)
           cur_bb copy_inst sites dst_inst` by metis_tac[] >>
      `ricf_try_forward rule' live_ctx (curr with fn_blocks := pre ++ [cur_bb] ++ post) cur_bb i =
        ricf_try_forward rule live_ctx (curr with fn_blocks := pre ++ [cur_bb] ++ post) cur_bb i` by
        (PURE_REWRITE_TAC[ricf_try_forward_def, LET_THM] >> BETA_TAC >>
         qpat_assum `!copy_inst sites dst_inst. _` (PURE_REWRITE_TAC o single) >> simp[NoAsms]) >>
      simp[] >>
      Cases_on `ricf_try_forward rule live_ctx
        (curr with fn_blocks := pre ++ [cur_bb] ++ post) cur_bb i` >> simp[] >>
      rename1 `ricf_try_forward _ _ _ _ _ = SOME attempt` >>
      Cases_on `attempt` >> simp[] >>
      rename1 `ricf_try_forward _ _ _ _ _ = SOME (SOME forwarding)` >>
      PairCases_on `forwarding` >> simp[] >>
      qspecl_then [`(ARB : ricf_forward_event) with
         <|rfe_index := i; rfe_source := forwarding0; rfe_sites := forwarding1|>`,
         `cur_bb`] mp_tac
        (GENL [``e : ricf_forward_event``, ``bb : basic_block``] ricf_event_ids) >>
      simp[ricf_event_apply_def, ricf_event_source_def] >>
      fs[fn_insts_def, fn_insts_blocks_flat, MAP_FLAT, MAP_MAP_o, combinTheory.o_DEF,
         MAP_APPEND]) >>
  simp[]
QED

Triviality ricf_function_step_rule_calls:
  ^ricf_rules_agree fn rule rule' /\ ^ricf_rule_site_ok fn curr ctx ==>
  ricf_function_step rule ctx curr = ricf_function_step rule' ctx curr /\
  OPTION_ALL (\(_, next_ctx, next). ^ricf_rule_site_ok fn next next_ctx)
    (ricf_function_step rule ctx curr)
Proof
  BETA_TAC >> strip_tac >>
  PURE_REWRITE_TAC[ricf_function_step_def, LET_THM] >> BETA_TAC >>
  qmatch_goalsub_abbrev_tac `OPTION_MAP _ (FOLDL advance start _) =
    OPTION_MAP _ (FOLDL advance' start _)` >>
  `!k. k <= LENGTH curr.fn_blocks ==>
    FOLDL advance start (COUNT_LIST k) = FOLDL advance' start (COUNT_LIST k) /\
    OPTION_ALL (\(_,live_ctx,pre).
      ^ricf_rule_site_ok fn (curr with fn_blocks := pre ++ DROP k curr.fn_blocks) live_ctx)
      (FOLDL advance start (COUNT_LIST k))` suffices_by
    (disch_then (qspec_then `LENGTH curr.fn_blocks` mp_tac) >>
     simp[] >> Cases_on `FOLDL advance' start (COUNT_LIST (LENGTH curr.fn_blocks))` >>
     simp[] >> strip_tac >> gvs[] >>
     rename1 `FOLDL _ _ _ = SOME result` >> PairCases_on `result` >> fs[]) >>
  Induct >- simp[Abbr `start`, COUNT_LIST_def] >>
  strip_tac >>
  `k < LENGTH curr.fn_blocks /\ k <= LENGTH curr.fn_blocks` by decide_tac >>
  qpat_x_assum `k <= _ ==> _` mp_tac >> simp[] >>
  strip_tac >> asm_rewrite_tac[COUNT_LIST_SNOC, FOLDL_SNOC] >>
  Cases_on `FOLDL advance' start (COUNT_LIST k)` >> gvs[Abbr `advance`, Abbr `advance'`] >>
  rename1 `FOLDL _ _ _ = SOME prefix` >> PairCases_on `prefix` >> gvs[] >>
  `DROP k curr.fn_blocks = EL k curr.fn_blocks :: DROP (k + 1) curr.fn_blocks` by
    simp[DROP_EL_CONS] >>
  qpat_x_assum `DROP k _ = _` (RULE_ASSUM_TAC o PURE_ONCE_REWRITE_RULE o single) >>
  mp_tac (BETA_RULE (Q.INST [`pre` |-> `prefix2`, `ctx` |-> `prefix1`,
    `post` |-> `DROP (k + 1) curr.fn_blocks`, `bb` |-> `EL k curr.fn_blocks`]
    ricf_pass_block_rule_calls)) >>
  PURE_REWRITE_TAC[GSYM APPEND_ASSOC, APPEND] >> simp[] >> strip_tac >>
  Cases_on `ricf_pass_block rule' prefix1 curr prefix2
    (DROP (k + 1) curr.fn_blocks) (EL k curr.fn_blocks)` >> gvs[] >>
  rename1 `ricf_pass_block _ _ _ _ _ _ = SOME result` >> PairCases_on `result` >>
  PURE_REWRITE_TAC[GSYM APPEND_ASSOC, APPEND, arithmeticTheory.ADD1] >>
  fs[] >>
  AP_TERM_TAC >> simp[ir_function_component_equality, GSYM APPEND_ASSOC, APPEND]
QED

Theorem ricf_transform_function_rule_calls:
  (!ctx live bb copy_inst sites dst_inst.
     MAP (\i. i.inst_id) (fn_insts live) = MAP (\i. i.inst_id) (fn_insts fn) /\
     ctx.icf_dfg = dfg_build_function live /\
     ctx.icf_bp = bp_analyze (cfg_analyze fn) fn ==>
     rule ctx live bb copy_inst sites dst_inst =
     rule' ctx live bb copy_inst sites dst_inst) ==>
  ricf_transform_function rule fn_meta ctx_fns rma fn =
  ricf_transform_function rule' fn_meta ctx_fns rma fn
Proof
  strip_tac >>
  PURE_REWRITE_TAC[ricf_transform_function_def, LET_THM] >> BETA_TAC >>
  qmatch_goalsub_abbrev_tac `OWHILE guard advance start` >>
  qabbrev_tac `advance' = \(st : (bool # icf_ctx # ir_function) option). OPTION_BIND st (\(_,ctx,cur_fn).
    ricf_function_step rule' ctx cur_fn)` >>
  `!n. FUNPOW advance n start = FUNPOW advance' n start /\
    OPTION_ALL (\(_,ctx,live). ^ricf_rule_site_ok fn live ctx)
      (FUNPOW advance n start)` by
    (Induct >- simp[Abbr `start`, icf_build_ctx_def] >>
     fs[arithmeticTheory.FUNPOW_SUC] >>
     Cases_on `FUNPOW advance' n start` >>
     gvs[Abbr `advance`, Abbr `advance'`] >>
     rename1 `FUNPOW _ _ _ = SOME current` >> PairCases_on `current` >> gvs[] >>
     mp_tac (BETA_RULE (Q.INST [`curr` |-> `current2`, `ctx` |-> `current1`]
       ricf_function_step_rule_calls)) >> simp[]) >>
  `OWHILE guard advance start = OWHILE guard advance' start` by
    simp[WhileTheory.OWHILE_def] >>
  simp[Abbr `advance'`]
QED

(* A round uses one fixed analysis context at all block/fold positions. *)
Definition ricf_round_certificate_def:
  ricf_round_certificate ctx fn fn' <=>
    ?bbs.
      fn' = fn with fn_blocks := bbs /\
      LIST_REL (\bb bb'. ?es.
        ricf_block_trace bb es bb' /\
        EVERY (\e. e.rfe_ctx = ctx) es) fn.fn_blocks bbs
End

(* Only the DFG is rebuilt at round boundaries.  The original BP,
   alias and readonly analyses in base remain fixed, just as in the pass.
   The empty trace also covers the OWHILE nontermination fallback. *)
Inductive ricf_function_trace:
[~nil:]
  (!base fn. ricf_function_trace base fn fn)
[~cons:]
  (!base fn mid last.
    ricf_round_certificate
      (base with icf_dfg := dfg_build_function fn) fn mid /\
    ricf_function_trace base mid last ==>
    ricf_function_trace base fn last)
End

(* These fields are precisely the original syntactic premises; their
   persistence is NOT assumed for intermediate functions.  A preservation
   proof must derive the needed per-event facts from the original fields.
   In particular ricf_src_alloca supplies full source isolation, rather
   than a new hypothesis supplied by the semantic consumer. *)
Definition ricf_function_plan_def:
  ricf_function_plan base fn fn' <=>
    ricf_full_alloca_copies fn /\
    ricf_no_derived_mutable_sibling fn /\
    ricf_src_alloca fn /\
    ?mid. ricf_function_trace base fn mid /\
      fn' = if mid.fn_blocks <> fn.fn_blocks
            then clear_nops_function mid else mid
End

Theorem ricf_round_certificate_identity:
  ricf_round_certificate ctx fn fn
Proof
  simp[ricf_round_certificate_def] >>
  qexists_tac `fn.fn_blocks` >> simp[] >>
  irule LIST_REL_refl >> simp[] >>
  rpt strip_tac >> qexists_tac `[]` >> simp[ricf_block_trace_nil]
QED

Theorem ricf_function_trace_trans:
  !base fn mid. ricf_function_trace base fn mid ==>
    !last. ricf_function_trace base mid last ==>
      ricf_function_trace base fn last
Proof
  ho_match_mp_tac ricf_function_trace_ind >> rpt strip_tac >>
  metis_tac[ricf_function_trace_cons]
QED

Theorem ricf_function_plan_identity:
  !base fn.
  ricf_full_alloca_copies fn /\
  ricf_no_derived_mutable_sibling fn /\ ricf_src_alloca fn ==>
  ricf_function_plan base fn fn
Proof
  rpt gen_tac >> simp[ricf_function_plan_def] >> strip_tac >>
  qexists_tac `fn` >> simp[ricf_function_trace_nil]
QED

(* Two eligible copies in one block compose without refreshing the DFG.
   This is deliberately conditional on the second actual try_forward:
   soundness must not pretend that an original success remains a success. *)
Theorem ricf_two_forward_certificate:
  ricf_event_ok e bb /\
  ricf_event_ok f (ricf_event_apply e bb) ==>
  ricf_block_trace bb [e;f]
    (ricf_event_apply f (ricf_event_apply e bb))
Proof
  metis_tac[ricf_block_trace_cons, ricf_block_trace_nil]
QED

(* Regression for repeated readonly arguments: both operand positions,
   not just the first occurrence, must be rewritten. *)
Theorem ricf_apply_forward_repeated_positions:
  ricf_apply_forward
    [mk_inst 1 MCOPY [Var "d"; Var "s"; Lit 32w] [];
     mk_inst 2 INVOKE [Label "callee"; Var "d"; Var "d"] []]
    0 (Var "s")
    [(mk_inst 2 INVOKE [Label "callee"; Var "d"; Var "d"] [],1);
     (mk_inst 2 INVOKE [Label "callee"; Var "d"; Var "d"] [],2)] =
    [mk_nop_inst (mk_inst 1 MCOPY [Var "d"; Var "s"; Lit 32w] []);
     mk_inst 2 INVOKE [Label "callee"; Var "s"; Var "s"] []]
Proof
  EVAL_TAC
QED

(* One step of ricf_pass_block at a fixed ctx: NONE where the try is NONE. *)
Definition ricf_block_step_def:
  ricf_block_step rule (ctx : icf_ctx) (fn : ir_function) pre post
                  (changed : bool, cur_bb : basic_block) (i : num) =
    if i >= LENGTH cur_bb.bb_instructions then SOME (changed, cur_bb)
    else
      let inst = EL i cur_bb.bb_instructions in
      if inst.inst_opcode <> MCOPY then SOME (changed, cur_bb)
      else
        case ricf_try_forward rule ctx
               (fn with fn_blocks := pre ++ [cur_bb] ++ post) cur_bb i of
          NONE => NONE
        | SOME NONE => SOME (changed, cur_bb)
        | SOME (SOME (src_var_opt, rewrite_sites)) =>
            let src_op =
              case src_var_opt of
                SOME sv => Var sv
              | NONE =>
                  EL 1 (EL i cur_bb.bb_instructions).inst_operands in
            let new_insts = ricf_apply_forward
              cur_bb.bb_instructions i src_op rewrite_sites in
            SOME (T, cur_bb with bb_instructions := new_insts)
End

Theorem ricf_block_step_certificate:
  !rule ctx fn pre post c bb i c' bb'.
    ricf_block_step rule ctx fn pre post (c,bb) i = SOME (c',bb') ==>
    ?es. ricf_block_trace bb es bb' /\ EVERY (\e. e.rfe_ctx = ctx) es
Proof
  rpt gen_tac >> simp[ricf_block_step_def] >>
  Cases_on `i >= LENGTH bb.bb_instructions` >> simp[]
  >- (strip_tac >> gvs[] >> qexists_tac `[]` >> simp[ricf_block_trace_nil]) >>
  Cases_on `(EL i bb.bb_instructions).inst_opcode <> MCOPY` >> simp[]
  >- (strip_tac >> gvs[] >> qexists_tac `[]` >> simp[ricf_block_trace_nil]) >>
  Cases_on `ricf_try_forward rule ctx
    (fn with fn_blocks := pre ++ [bb] ++ post) bb i` >> simp[] >>
  rename1 `ricf_try_forward _ _ _ _ _ = SOME attempt` >>
  Cases_on `attempt` >> simp[]
  >- (strip_tac >> gvs[] >> qexists_tac `[]` >> simp[ricf_block_trace_nil]) >>
  rename1 `ricf_try_forward _ _ _ _ _ = SOME (SOME forwarding)` >>
  PairCases_on `forwarding` >> simp[] >> strip_tac >> gvs[] >>
  qexists_tac `[<| rfe_ctx := ctx; rfe_rule := rule;
                   rfe_live_fn := fn with fn_blocks := pre ++ [bb] ++ post;
                   rfe_index := i; rfe_source := forwarding0; rfe_sites := forwarding1 |>]` >>
  drule ricf_one_forward_certificate >>
  simp[ricf_event_apply_def, ricf_event_source_def]
QED

Theorem ricf_block_fold_certificate:
  !rule ctx fn pre post is c bb c' bb'.
    FOLDL (\acc i. OPTION_BIND acc (\st. ricf_block_step rule ctx fn pre post st i))
      (SOME (c,bb)) is = SOME (c',bb') ==>
    ?es. ricf_block_trace bb es bb' /\ EVERY (\e. e.rfe_ctx = ctx) es
Proof
  gen_tac >> gen_tac >> gen_tac >> gen_tac >> gen_tac >>
  `!ks. FOLDL (\acc i. OPTION_BIND acc
    (\st. ricf_block_step rule ctx fn pre post st i)) NONE ks = NONE`
    by (Induct >> simp[]) >>
  Induct >> simp[]
  >- (rpt strip_tac >> qexists_tac `[]` >> simp[ricf_block_trace_nil]) >>
  rpt gen_tac >>
  Cases_on `ricf_block_step rule ctx fn pre post (c,bb) h` >> simp[] >>
  rename1 `ricf_block_step _ _ _ _ _ _ _ = SOME next` >>
  PairCases_on `next` >> strip_tac >>
  drule ricf_block_step_certificate >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  rename1 `ricf_block_trace bb first next1` >>
  rename1 `ricf_block_trace next1 rest bb'` >>
  qexists_tac `first ++ rest` >> simp[] >>
  metis_tac[ricf_block_trace_append]
QED

Theorem ricf_sites_fold_readonly[local]:
  !uses acc sites.
    (!xs ri p. acc = SOME xs /\ MEM (ri,p) xs ==>
       ri.inst_opcode = INVOKE /\ icf_is_readonly_user_op functions rma ri p) /\
    FOLDL (\acc (v,inst,pos).
      case acc of NONE => NONE | SOME xs =>
        if icf_is_assign_output_use inst pos then SOME xs
        else if inst.inst_opcode = MCOPY /\ pos = 0 then
          if inst.inst_id = copy_id then SOME xs else NONE
        else if inst.inst_opcode = INVOKE /\ icf_is_readonly_user_op functions rma inst pos
          then SOME ((inst,pos)::xs) else NONE) acc uses = SOME sites ==>
    !ri p. MEM (ri,p) sites ==>
       ri.inst_opcode = INVOKE /\ icf_is_readonly_user_op functions rma ri p
Proof
  Induct >> pure_rewrite_tac[FOLDL]
  >- metis_tac[] >>
  rpt gen_tac >> PairCases_on `h` >>
  strip_tac >>
  qmatch_asmsub_abbrev_tac `FOLDL f next uses = SOME sites` >>
  qpat_x_assum `!acc sites. _` (qspecl_then [`next`,`sites`] mp_tac) >>
  impl_tac
  >- (conj_tac >- (Cases_on `acc` >>
         gvs[Abbr `next`, Abbr `f`, AllCaseEqs()] >>
         rpt strip_tac >> gvs[] >> metis_tac[]) >>
       gvs[Abbr `f`]) >> simp[]
QED

Theorem ricf_event_sites_readonly:
  ricf_event_ok e bb /\ MEM (ri,p) e.rfe_sites ==>
  ri.inst_opcode = INVOKE /\ icf_is_readonly_user_op e.rfe_ctx.icf_functions e.rfe_ctx.icf_rma ri p
Proof
  simp[ricf_event_ok_def, ricf_try_forward_def] >>
  strip_tac >> gvs[AllCaseEqs()] >>
  irule (INST_TYPE [alpha |-> ``:string``] ricf_sites_fold_readonly) >>
  goal_assum (drule_at Any) >>
  qexists_tac `SOME []` >> simp[] >>
  qexists_tac `(EL e.rfe_index bb.bb_instructions).inst_id` >>
  rename1 `icf_collect_aliases _ _ _ = SOME aliases` >>
  qexists_tac `icf_alias_use_positions e.rfe_ctx.icf_dfg aliases` >> simp[]
QED

Theorem ricf_event_opcode:
  i < LENGTH bb.bb_instructions ==>
  (EL i (ricf_event_apply e bb).bb_instructions).inst_opcode =
    if i = e.rfe_index then NOP
    else (EL i bb.bb_instructions).inst_opcode
Proof
  simp[ricf_event_apply_def, ricf_apply_forward_def, EL_MAPi] >>
  rpt strip_tac >> rw[mk_nop_inst_def]
QED

Theorem ricf_event_unchanged:
  i < LENGTH bb.bb_instructions /\ i <> e.rfe_index /\
  ~MEM (EL i bb.bb_instructions).inst_id
    (MAP (\(ri,p). ri.inst_id) e.rfe_sites) ==>
  EL i (ricf_event_apply e bb).bb_instructions = EL i bb.bb_instructions
Proof
  simp[ricf_event_apply_def, ricf_apply_forward_def, EL_MAPi] >>
  rpt strip_tac >>
  `FILTER (\(ri,p). ri.inst_id = (EL i bb.bb_instructions).inst_id)
     e.rfe_sites = []` by
    (gvs[FILTER_EQ_NIL, EVERY_MEM, MEM_MAP, pairTheory.FORALL_PROD,
         pairTheory.EXISTS_PROD] >> metis_tac[]) >>
  simp[]
QED

Theorem ricf_event_surviving_mcopy:
  ricf_event_ok e bb /\ i < LENGTH bb.bb_instructions /\
  (EL i (ricf_event_apply e bb).bb_instructions).inst_opcode = MCOPY /\
  (!ri p. MEM (ri,p) e.rfe_sites /\
     ri.inst_id = (EL i bb.bb_instructions).inst_id ==>
     ri.inst_opcode = (EL i bb.bb_instructions).inst_opcode) ==>
  EL i (ricf_event_apply e bb).bb_instructions = EL i bb.bb_instructions
Proof
  rpt strip_tac >>
  drule ricf_event_opcode >> disch_then (qspec_then `e` mp_tac) >>
  strip_tac >>
  Cases_on `i = e.rfe_index` >> gvs[] >>
  irule ricf_event_unchanged >> simp[] >>
  gvs[MEM_MAP, pairTheory.EXISTS_PROD] >>
  rpt strip_tac >>
  drule_all ricf_event_sites_readonly >> strip_tac >>
  first_x_assum drule >> simp[]
QED

Theorem ricf_event_noninvoke:
  ricf_event_ok e bb /\ i < LENGTH bb.bb_instructions /\
  (EL i bb.bb_instructions).inst_opcode <> MCOPY /\
  (EL i bb.bb_instructions).inst_opcode <> INVOKE /\
  (!ri p. MEM (ri,p) e.rfe_sites /\
     ri.inst_id = (EL i bb.bb_instructions).inst_id ==>
     ri.inst_opcode = (EL i bb.bb_instructions).inst_opcode) ==>
  EL i (ricf_event_apply e bb).bb_instructions = EL i bb.bb_instructions
Proof
  rpt strip_tac >>
  `i <> e.rfe_index` by
    (drule ricf_event_copy_shape >> simp[ricf_event_copy_def] >> metis_tac[]) >>
  irule ricf_event_unchanged >> simp[] >>
  gvs[MEM_MAP, pairTheory.EXISTS_PROD] >> rpt strip_tac >>
  drule_all ricf_event_sites_readonly >> strip_tac >>
  first_x_assum drule >> simp[]
QED

Theorem ricf_event_operand_length:
  i < LENGTH bb.bb_instructions /\ i <> e.rfe_index ==>
  LENGTH (EL i (ricf_event_apply e bb).bb_instructions).inst_operands =
  LENGTH (EL i bb.bb_instructions).inst_operands
Proof
  simp[ricf_event_apply_def, ricf_apply_forward_def, EL_MAPi] >>
  rpt strip_tac >> rw[]
QED

(* Recorded sites come from the fixed DFG, not from a recomputation on the
   current block.  This is the missing link between event and round histories. *)
Theorem ricf_sites_fold_origin:
  !uses acc sites.
    FOLDL (\acc (v,inst,pos).
      case acc of NONE => NONE | SOME xs =>
        if icf_is_assign_output_use inst pos then SOME xs
        else if inst.inst_opcode = MCOPY /\ pos = 0 then
          if inst.inst_id = copy_id then SOME xs else NONE
        else if inst.inst_opcode = INVOKE /\ icf_is_readonly_user_op functions rma inst pos
          then SOME ((inst,pos)::xs) else NONE) acc uses = SOME sites ==>
    !ri p. MEM (ri,p) sites ==>
      (?xs. acc = SOME xs /\ MEM (ri,p) xs) \/
      ?v. MEM (v,ri,p) uses
Proof
  Induct >> pure_rewrite_tac[FOLDL]
  >- (rpt strip_tac >> gvs[] >> metis_tac[]) >>
  rpt gen_tac >> PairCases_on `h` >> strip_tac >>
  qmatch_asmsub_abbrev_tac `FOLDL f next uses = SOME sites` >>
  qpat_x_assum `!acc sites. _` (qspecl_then [`next`,`sites`] mp_tac) >>
  simp[Abbr `f`] >> strip_tac >> rpt gen_tac >> strip_tac >>
  first_x_assum drule >> strip_tac
  >- (Cases_on `acc` >>
      gvs[Abbr `next`, AllCaseEqs()] >> metis_tac[]) >>
  metis_tac[MEM]
QED

Theorem ricf_event_sites_origin:
  ricf_event_ok e bb /\ MEM (ri,p) e.rfe_sites ==>
  ?v. MEM ri (dfg_get_uses e.rfe_ctx.icf_dfg v)
Proof
  simp[ricf_event_ok_def, ricf_try_forward_def] >>
  strip_tac >> gvs[AllCaseEqs()] >>
  rename1 `icf_collect_aliases _ _ _ = SOME aliases` >>
  `?v. MEM (v,ri,p) (icf_alias_use_positions e.rfe_ctx.icf_dfg aliases)` by
    (drule (INST_TYPE [alpha |-> ``:string``] ricf_sites_fold_origin) >>
     disch_then drule >> simp[]) >>
  gvs[invokeCopyFwdCommonDefsTheory.icf_alias_use_positions_def,
      invokeCopyFwdCommonDefsTheory.icf_use_positions_mem,
      MEM_FLAT, MEM_MAP, pairTheory.EXISTS_PROD] >>
  metis_tac[]
QED

Definition ricf_inst_edit_def:
  ricf_inst_edit old cur <=>
    cur.inst_id = old.inst_id /\
    (cur.inst_opcode = old.inst_opcode \/
      old.inst_opcode = MCOPY /\ cur.inst_opcode = NOP) /\
    (old.inst_opcode <> MCOPY /\ old.inst_opcode <> INVOKE ==> cur = old) /\
    (cur.inst_opcode = MCOPY ==> cur = old)
End

Definition ricf_block_edit_def:
  ricf_block_edit old cur <=>
    old.bb_label = cur.bb_label /\
    LIST_REL ricf_inst_edit old.bb_instructions cur.bb_instructions
End

Theorem ricf_inst_edit_refl[simp]:
  ricf_inst_edit inst inst
Proof
  simp[ricf_inst_edit_def]
QED

Theorem ricf_inst_edit_trans:
  ricf_inst_edit a b /\ ricf_inst_edit b c ==> ricf_inst_edit a c
Proof
  rw[ricf_inst_edit_def] >> metis_tac[]
QED

Theorem ricf_block_edit_refl[simp]:
  ricf_block_edit bb bb
Proof
  simp[ricf_block_edit_def, LIST_REL_refl]
QED

Theorem ricf_block_edit_trans:
  ricf_block_edit a b /\ ricf_block_edit b c ==> ricf_block_edit a c
Proof
  simp[ricf_block_edit_def, LIST_REL_EL_EQN] >>
  metis_tac[ricf_inst_edit_trans]
QED

Theorem ricf_block_edit_EL:
  ricf_block_edit old cur ==>
  LENGTH old.bb_instructions = LENGTH cur.bb_instructions /\
  !i. i < LENGTH old.bb_instructions ==>
    ricf_inst_edit (EL i old.bb_instructions) (EL i cur.bb_instructions)
Proof
  simp[ricf_block_edit_def, LIST_REL_EL_EQN]
QED

Theorem ricf_event_block_edit:
  ricf_event_ok e bb /\
  (!ri p i. MEM (ri,p) e.rfe_sites /\ i < LENGTH bb.bb_instructions /\
     ri.inst_id = (EL i bb.bb_instructions).inst_id ==>
     (EL i bb.bb_instructions).inst_opcode = INVOKE) ==>
  ricf_block_edit bb (ricf_event_apply e bb)
Proof
  strip_tac >> simp[ricf_block_edit_def, ricf_event_apply_def,
    ricf_apply_forward_def, LIST_REL_EL_EQN, EL_MAPi] >>
  rpt strip_tac >> simp[ricf_inst_edit_def] >>
  Cases_on `n = e.rfe_index`
  >- (drule ricf_event_copy_shape >>
      simp[ricf_event_copy_def] >> strip_tac >> simp[mk_nop_inst_def]) >>
  simp[] >>
  IF_CASES_TAC >> simp[] >>
  `?ri p. MEM (ri,p) e.rfe_sites /\
    ri.inst_id = (EL n bb.bb_instructions).inst_id` by
    (gvs[NULL_EQ, FILTER_EQ_NIL, EVERY_MEM, pairTheory.FORALL_PROD] >>
     metis_tac[]) >>
  `(EL n bb.bb_instructions).inst_opcode = INVOKE` by metis_tac[] >>
  simp[]
QED

Theorem ricf_event_sites_function:
  ricf_event_ok e bb /\ MEM (ri,p) e.rfe_sites /\
  e.rfe_ctx.icf_dfg = dfg_build_function fn ==>
  MEM ri (fn_insts fn) /\ ri.inst_opcode = INVOKE
Proof
  strip_tac >> drule_all ricf_event_sites_origin >> strip_tac >>
  drule_all ricf_event_sites_readonly >> strip_tac >>
  gvs[] >> metis_tac[dfg_build_function_uses_sound]
QED

(* Enough of the round-start function is retained to identify each recorded
   INVOKE by ID.  This does not claim equality of its (edited) operands. *)
Theorem ricf_event_current_sites:
  ricf_event_ok e cur /\ e.rfe_ctx.icf_dfg = dfg_build_function fn /\
  ricf_block_edit old cur /\ MEM old fn.fn_blocks /\
  ALL_DISTINCT (MAP (\inst. inst.inst_id) (fn_insts fn)) ==>
  !ri p i. MEM (ri,p) e.rfe_sites /\ i < LENGTH cur.bb_instructions /\
    ri.inst_id = (EL i cur.bb_instructions).inst_id ==>
    (EL i cur.bb_instructions).inst_opcode = INVOKE
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  drule_all ricf_event_sites_function >> strip_tac >>
  drule ricf_block_edit_EL >> strip_tac >>
  `ricf_inst_edit (EL i old.bb_instructions) (EL i cur.bb_instructions)`
    by metis_tac[] >>
  `MEM (EL i old.bb_instructions) (fn_insts fn)` by
    (simp[venomInstTheory.fn_insts_def] >>
     irule venomInstTheory.fmp_fn_insts_blocks_intro >>
     qexists_tac `old` >> simp[EL_MEM]) >>
  `ri = EL i old.bb_instructions` by
    (gvs[ricf_inst_edit_def] >>
     gvs[MEM_EL] >>
     gvs[EL_ALL_DISTINCT_EL_EQ, EL_MAP] >> metis_tac[]) >>
  qpat_x_assum `!i. _ ==> ricf_inst_edit _ _` kall_tac >>
  gvs[ricf_inst_edit_def]
QED

Theorem ricf_block_trace_edit:
  !bb es last. ricf_block_trace bb es last ==>
  !fn old ctx.
    EVERY (\e. e.rfe_ctx = ctx) es /\
    ctx.icf_dfg = dfg_build_function fn /\
    ricf_block_edit old bb /\ MEM old fn.fn_blocks /\
    ALL_DISTINCT (MAP (\inst. inst.inst_id) (fn_insts fn)) ==>
    ricf_block_edit old last
Proof
  ho_match_mp_tac ricf_block_trace_ind >> rpt strip_tac >> gvs[] >>
  first_x_assum irule >> simp[] >>
  conj_tac >- metis_tac[] >>
  irule ricf_block_edit_trans >> goal_assum drule >>
  irule ricf_event_block_edit >> simp[] >>
  metis_tac[ricf_event_current_sites]
QED

Definition ricf_function_edit_def:
  ricf_function_edit old cur <=>
    cur = old with fn_blocks := cur.fn_blocks /\
    LIST_REL ricf_block_edit old.fn_blocks cur.fn_blocks
End

Theorem ricf_function_edit_refl[simp]:
  ricf_function_edit fn fn
Proof
  simp[ricf_function_edit_def, LIST_REL_refl]
QED

Theorem ricf_function_edit_trans:
  ricf_function_edit a b /\ ricf_function_edit b c ==>
  ricf_function_edit a c
Proof
  simp[ricf_function_edit_def] >> strip_tac >> conj_tac
  >- (qpat_x_assum `c = _` (fn th => once_rewrite_tac[th]) >>
      qpat_x_assum `b = _` (fn th => once_rewrite_tac[th]) >> simp[]) >>
  gvs[LIST_REL_EL_EQN] >> metis_tac[ricf_block_edit_trans]
QED

Theorem ricf_round_certificate_edit:
  ricf_round_certificate ctx fn cur /\
  ctx.icf_dfg = dfg_build_function fn /\
  ALL_DISTINCT (MAP (\inst. inst.inst_id) (fn_insts fn)) ==>
  ricf_function_edit fn cur
Proof
  simp[ricf_round_certificate_def, ricf_function_edit_def] >>
  strip_tac >> gvs[] >>
  gvs[LIST_REL_EL_EQN] >> rpt strip_tac >>
  first_x_assum drule >> strip_tac >>
  irule ricf_block_trace_edit >>
  qexistsl_tac [`EL n fn.fn_blocks`,`ctx`,`es`] >> simp[EL_MEM] >>
  qexists_tac `fn` >> simp[EL_MEM]
QED

Theorem ricf_block_edits_insts:
  !bbs cs. LIST_REL ricf_block_edit bbs cs ==>
  LIST_REL ricf_inst_edit (fn_insts_blocks bbs) (fn_insts_blocks cs)
Proof
  Induct >> Cases_on `cs` >>
  simp[venomInstTheory.fn_insts_blocks_def, ricf_block_edit_def] >>
  rpt strip_tac >> irule EVERY2_APPEND_suff >> simp[]
QED

Theorem ricf_function_edit_insts:
  ricf_function_edit fn cur ==>
  LIST_REL ricf_inst_edit (fn_insts fn) (fn_insts cur)
Proof
  simp[ricf_function_edit_def, venomInstTheory.fn_insts_def] >>
  metis_tac[ricf_block_edits_insts]
QED

Theorem ricf_function_edit_ids:
  ricf_function_edit fn cur ==>
  MAP (\inst. inst.inst_id) (fn_insts cur) =
  MAP (\inst. inst.inst_id) (fn_insts fn)
Proof
  strip_tac >> drule ricf_function_edit_insts >>
  simp[LIST_REL_EL_EQN, LIST_EQ_REWRITE, EL_MAP] >>
  metis_tac[ricf_inst_edit_def]
QED

Theorem ricf_function_trace_edit:
  !base fn cur. ricf_function_trace base fn cur ==>
  ALL_DISTINCT (MAP (\inst. inst.inst_id) (fn_insts fn)) ==>
  ricf_function_edit fn cur
Proof
  ho_match_mp_tac ricf_function_trace_ind >> simp[] >> rpt strip_tac >>
  rename1 `ricf_round_certificate (base0 with icf_dfg := _) fn mid` >>
  `ricf_function_edit fn mid` by
    (irule ricf_round_certificate_edit >> simp[] >>
     qexists_tac `base0 with icf_dfg := dfg_build_function fn` >> simp[]) >>
  irule ricf_function_edit_trans >> goal_assum drule >>
  first_x_assum irule >> metis_tac[ricf_function_edit_ids]
QED

(* Record sources at the pre-event block.  Operand histories are folds over
   this chronological log, so a later rewrite wins at a repeated position. *)
Definition ricf_event_log_def:
  ricf_event_log bb [] = [] /\
  ricf_event_log bb (e::es) =
    (e, ricf_event_source e bb) ::
      ricf_event_log (ricf_event_apply e bb) es
End

Definition ricf_edit_operand_def:
  ricf_edit_operand i iid j op (e,src) =
    if i = e.rfe_index then NONE
    else case op of NONE => NONE | SOME v =>
      if MEM (iid,j) (MAP (\(ri,p). (ri.inst_id,p)) e.rfe_sites)
      then SOME src else SOME v
End

Definition ricf_operand_at_def:
  ricf_operand_at (inst:instruction) j =
    if j < LENGTH inst.inst_operands then SOME (EL j inst.inst_operands)
    else NONE
End

Theorem ricf_event_operand_at:
  i < LENGTH bb.bb_instructions ==>
  ricf_operand_at (EL i (ricf_event_apply e bb).bb_instructions) j =
  ricf_edit_operand i (EL i bb.bb_instructions).inst_id j
    (ricf_operand_at (EL i bb.bb_instructions) j)
    (e,ricf_event_source e bb)
Proof
  strip_tac >> Cases_on `i = e.rfe_index`
  >- simp[ricf_operand_at_def, ricf_edit_operand_def, ricf_event_apply_def,
          ricf_apply_forward_def, EL_MAPi, mk_nop_inst_def] >>
  drule_all ricf_event_operand_length >> strip_tac >>
  simp[ricf_edit_operand_def, ricf_operand_at_def] >>
  Cases_on `j < LENGTH (EL i bb.bb_instructions).inst_operands` >> simp[] >>
  drule_all ricf_event_operand >> simp[] >> metis_tac[]
QED

Theorem ricf_block_trace_operand_history:
  !bb es last. ricf_block_trace bb es last ==>
  !i j. i < LENGTH bb.bb_instructions ==>
    ricf_operand_at (EL i last.bb_instructions) j =
    FOLDL (ricf_edit_operand i (EL i bb.bb_instructions).inst_id j)
      (ricf_operand_at (EL i bb.bb_instructions) j) (ricf_event_log bb es)
Proof
  ho_match_mp_tac ricf_block_trace_ind >> simp[ricf_event_log_def] >>
  rpt strip_tac >> pure_rewrite_tac[FOLDL] >>
  drule ricf_event_prefix_and_copy >> strip_tac >>
  `i < LENGTH (ricf_event_apply e bb).bb_instructions` by simp[] >>
  first_x_assum (qspecl_then [`i`,`j`] mp_tac) >> simp[] >>
  `((EL i (ricf_event_apply e bb).bb_instructions).inst_id =
     (EL i bb.bb_instructions).inst_id)` by
    (mp_tac ricf_event_ids >>
     simp[LIST_EQ_REWRITE, EL_MAP] >> metis_tac[]) >>
  simp[ricf_event_operand_at]
QED

Theorem ricf_function_edit_assigns:
  ricf_function_edit fn cur ==>
  !inst. inst.inst_opcode = ASSIGN ==>
    (MEM inst (fn_insts fn) <=> MEM inst (fn_insts cur))
Proof
  strip_tac >> drule ricf_function_edit_insts >>
  simp[LIST_REL_EL_EQN] >> strip_tac >> rpt strip_tac >>
  simp[MEM_EL] >> eq_tac >> strip_tac >>
  qexists_tac `n` >> simp[] >>
  first_x_assum (qspec_then `n` mp_tac) >>
  simp[ricf_inst_edit_def] >> gvs[]
QED

Theorem ricf_function_edit_assign_uses:
  ricf_function_edit fn cur ==>
  !v out.
    ((?inst. MEM inst (dfg_get_uses (dfg_build_function fn) v) /\
       inst.inst_opcode = ASSIGN /\ inst.inst_outputs = [out]) <=>
     (?inst. MEM inst (dfg_get_uses (dfg_build_function cur) v) /\
       inst.inst_opcode = ASSIGN /\ inst.inst_outputs = [out]))
Proof
  strip_tac >> drule ricf_function_edit_assigns >> strip_tac >>
  metis_tac[dfg_build_function_uses_sound, dfg_build_function_uses_complete]
QED

Theorem ricf_event_outputs:
  i < LENGTH bb.bb_instructions ==>
  (EL i (ricf_event_apply e bb).bb_instructions).inst_outputs =
    if i = e.rfe_index then [] else (EL i bb.bb_instructions).inst_outputs
Proof
  simp[ricf_event_apply_def, ricf_apply_forward_def, EL_MAPi] >>
  rpt strip_tac >> rw[mk_nop_inst_def]
QED

Theorem ricf_block_trace_outputs:
  !bb es last. ricf_block_trace bb es last ==>
  !i. i < LENGTH bb.bb_instructions ==>
    (EL i last.bb_instructions).inst_outputs = [] \/
    (EL i last.bb_instructions).inst_outputs =
      (EL i bb.bb_instructions).inst_outputs
Proof
  ho_match_mp_tac ricf_block_trace_ind >> simp[] >> rpt strip_tac >>
  drule ricf_event_prefix_and_copy >> strip_tac >>
  first_x_assum (qspec_then `i` mp_tac) >> simp[] >>
  drule ricf_event_outputs >> disch_then (qspec_then `e` mp_tac) >>
  metis_tac[]
QED

Definition ricf_outputs_edit_def:
  ricf_outputs_edit (a:instruction) b <=>
    b.inst_outputs = [] \/ b.inst_outputs = a.inst_outputs
End

Theorem ricf_outputs_edit_trans:
  ricf_outputs_edit a b /\ ricf_outputs_edit b c ==> ricf_outputs_edit a c
Proof
  simp[ricf_outputs_edit_def] >> metis_tac[]
QED

Theorem ricf_block_trace_outputs_rel:
  ricf_block_trace bb es last ==>
  LIST_REL ricf_outputs_edit bb.bb_instructions last.bb_instructions
Proof
  strip_tac >> drule ricf_block_trace_ids >> strip_tac >>
  `LENGTH last.bb_instructions = LENGTH bb.bb_instructions` by
    metis_tac[LENGTH_MAP] >>
  simp[LIST_REL_EL_EQN, ricf_outputs_edit_def] >>
  metis_tac[ricf_block_trace_outputs]
QED

Theorem ricf_outputs_blocks:
  !bbs cs.
  LIST_REL (\b c. LIST_REL ricf_outputs_edit b.bb_instructions c.bb_instructions)
    bbs cs ==>
  LIST_REL ricf_outputs_edit (fn_insts_blocks bbs) (fn_insts_blocks cs)
Proof
  Induct >> Cases_on `cs` >>
  simp[venomInstTheory.fn_insts_blocks_def] >>
  rpt strip_tac >> irule EVERY2_APPEND_suff >> simp[]
QED

Theorem ricf_round_certificate_outputs:
  ricf_round_certificate ctx fn cur ==>
  LIST_REL ricf_outputs_edit (fn_insts fn) (fn_insts cur)
Proof
  simp[ricf_round_certificate_def, venomInstTheory.fn_insts_def] >>
  rpt strip_tac >> gvs[] >> irule ricf_outputs_blocks >>
  gvs[LIST_REL_EL_EQN] >> rpt strip_tac >>
  first_x_assum drule >> strip_tac >>
  drule ricf_block_trace_outputs_rel >> simp[LIST_REL_EL_EQN]
QED

Theorem ricf_function_trace_outputs:
  !base fn cur. ricf_function_trace base fn cur ==>
  LIST_REL ricf_outputs_edit (fn_insts fn) (fn_insts cur)
Proof
  ho_match_mp_tac ricf_function_trace_ind >>
  simp[LIST_REL_refl, ricf_outputs_edit_def] >> rpt strip_tac >>
  drule ricf_round_certificate_outputs >> strip_tac >>
  gvs[LIST_REL_EL_EQN] >> metis_tac[ricf_outputs_edit_trans]
QED

Theorem ricf_function_output_origin:
  ricf_function_edit fn cur /\
  LIST_REL ricf_outputs_edit (fn_insts fn) (fn_insts cur) /\
  MEM inst (fn_insts cur) /\ MEM v inst.inst_outputs ==>
  ?old. MEM old (fn_insts fn) /\ MEM v old.inst_outputs /\ ricf_inst_edit old inst
Proof
  strip_tac >> drule ricf_function_edit_insts >> strip_tac >>
  gvs[MEM_EL, LIST_REL_EL_EQN] >>
  qexists_tac `EL n (fn_insts fn)` >>
  `n < LENGTH (fn_insts fn)` by simp[] >>
  conj_tac >- metis_tac[EL_MEM] >>
  first_x_assum (qspec_then `n` mp_tac) >>
  qpat_x_assum `!n. _` (qspec_then `n` mp_tac) >>
  simp[ricf_outputs_edit_def] >> rpt strip_tac >> gvs[] >> metis_tac[]
QED

(* A defining ASSIGN survives, and output deletion cannot expose a different
   ASSIGN under SSA.  No equality of complete DFG definition maps is claimed. *)
Theorem ricf_function_edit_assign_defs:
  ricf_function_edit fn cur /\
  LIST_REL ricf_outputs_edit (fn_insts fn) (fn_insts cur) /\ ssa_form fn ==>
  !inst v. inst.inst_opcode = ASSIGN ==>
    (dfg_get_def (dfg_build_function fn) v = SOME inst <=>
     dfg_get_def (dfg_build_function cur) v = SOME inst)
Proof
  strip_tac >> drule ricf_function_edit_assigns >> strip_tac >>
  rpt gen_tac >> strip_tac >> eq_tac >> strip_tac
  >- (drule dfg_build_function_correct >> strip_tac >>
      `MEM inst (fn_insts cur)` by metis_tac[] >>
      drule_all dfg_build_function_defs_complete >> strip_tac >>
      drule dfg_build_function_correct >> strip_tac >>
      drule_all ricf_function_output_origin >> strip_tac >>
      `old = inst` by (irule ssa_unique_output >> metis_tac[]) >>
      gvs[ricf_inst_edit_def]) >>
  drule dfg_build_function_correct >> strip_tac >>
  `MEM inst (fn_insts fn)` by metis_tac[] >>
  drule_all dfg_build_function_defs_complete >> strip_tac >>
  drule dfg_build_function_correct >> strip_tac >>
  `inst' = inst` by (irule ssa_unique_output >> metis_tac[]) >>
  gvs[]
QED

Theorem ricf_function_trace_assign_defs:
  ricf_function_trace ctx0 fn cur /\ ssa_form fn /\
  ALL_DISTINCT (MAP (\inst. inst.inst_id) (fn_insts fn)) ==>
  !inst v. inst.inst_opcode = ASSIGN ==>
    (dfg_get_def (dfg_build_function fn) v = SOME inst <=>
     dfg_get_def (dfg_build_function cur) v = SOME inst)
Proof
  rpt strip_tac >> irule ricf_function_edit_assign_defs >> simp[] >>
  metis_tac[ricf_function_trace_edit, ricf_function_trace_outputs]
QED

(* ALLOCA definitions are unchanged even when other definitions lose outputs. *)
Theorem ricf_function_edit_alloca_defs:
  ricf_function_edit fn cur /\
  LIST_REL ricf_outputs_edit (fn_insts fn) (fn_insts cur) /\ ssa_form fn ==>
  !inst v. inst.inst_opcode = ALLOCA ==>
    (dfg_get_def (dfg_build_function fn) v = SOME inst <=>
     dfg_get_def (dfg_build_function cur) v = SOME inst)
Proof
  strip_tac >>
  `!inst. inst.inst_opcode = ALLOCA ==>
     (MEM inst (fn_insts fn) <=> MEM inst (fn_insts cur))` by
    (drule ricf_function_edit_insts >>
     simp[LIST_REL_EL_EQN] >> strip_tac >> rpt strip_tac >>
     simp[MEM_EL] >> eq_tac >> strip_tac >>
     qexists_tac `n` >> simp[] >>
     first_x_assum (qspec_then `n` mp_tac) >>
     simp[ricf_inst_edit_def] >> gvs[]) >>
  rpt gen_tac >> strip_tac >> eq_tac >> strip_tac
  >- (drule dfg_build_function_correct >> strip_tac >>
      `MEM inst (fn_insts cur)` by metis_tac[] >>
      drule_all dfg_build_function_defs_complete >> strip_tac >>
      drule dfg_build_function_correct >> strip_tac >>
      drule_all ricf_function_output_origin >> strip_tac >>
      `old = inst` by (irule ssa_unique_output >> metis_tac[]) >>
      gvs[ricf_inst_edit_def]) >>
  drule dfg_build_function_correct >> strip_tac >>
  `MEM inst (fn_insts fn)` by metis_tac[] >>
  drule_all dfg_build_function_defs_complete >> strip_tac >>
  drule dfg_build_function_correct >> strip_tac >>
  `inst' = inst` by (irule ssa_unique_output >> metis_tac[]) >>
  gvs[]
QED

Theorem ricf_function_trace_alloca_defs:
  ricf_function_trace ctx0 fn cur /\ ssa_form fn /\
  ALL_DISTINCT (MAP (\inst. inst.inst_id) (fn_insts fn)) ==>
  !inst v. inst.inst_opcode = ALLOCA ==>
    (dfg_get_def (dfg_build_function fn) v = SOME inst <=>
     dfg_get_def (dfg_build_function cur) v = SOME inst)
Proof
  rpt strip_tac >> irule ricf_function_edit_alloca_defs >> simp[] >>
  metis_tac[ricf_function_trace_edit, ricf_function_trace_outputs]
QED

Theorem ricf_function_trace_assign_predecessor:
  ricf_function_trace ctx0 fn cur /\ ssa_form fn /\
  ALL_DISTINCT (MAP (\inst. inst.inst_id) (fn_insts fn)) ==>
  !v.
    (case dfg_get_def (dfg_build_function fn) v of
       NONE => NONE
     | SOME inst => if inst.inst_opcode = ASSIGN then
         (case inst.inst_operands of [Var src] => SOME src | _ => NONE)
         else NONE) =
    (case dfg_get_def (dfg_build_function cur) v of
       NONE => NONE
     | SOME inst => if inst.inst_opcode = ASSIGN then
         (case inst.inst_operands of [Var src] => SOME src | _ => NONE)
         else NONE)
Proof
  strip_tac >> drule ricf_function_trace_assign_defs >> simp[] >> strip_tac >>
  gen_tac >>
  Cases_on `dfg_get_def (dfg_build_function fn) v` >>
  Cases_on `dfg_get_def (dfg_build_function cur) v` >> simp[] >>
  rpt IF_CASES_TAC >> gvs[] >>
  rename1 `ai.inst_opcode = ASSIGN` >>
  qpat_x_assum `!inst v. _` (qspecl_then [`ai`,`v`] mp_tac) >> simp[] >> metis_tac[]
QED

Theorem ricf_function_trace_assign_uses:
  ricf_function_trace ctx0 fn cur /\
  ALL_DISTINCT (MAP (\inst. inst.inst_id) (fn_insts fn)) ==>
  !v out.
    ((?inst. MEM inst (dfg_get_uses (dfg_build_function fn) v) /\
       inst.inst_opcode = ASSIGN /\ inst.inst_outputs = [out]) <=>
     (?inst. MEM inst (dfg_get_uses (dfg_build_function cur) v) /\
       inst.inst_opcode = ASSIGN /\ inst.inst_outputs = [out]))
Proof
  metis_tac[ricf_function_trace_edit, ricf_function_edit_assign_uses]
QED

(* Rebuilding the DFG observes the same ASSIGN graph, not the same use lists. *)
Theorem ricf_function_trace_assign_root:
  ricf_function_trace ctx0 fn cur /\ ssa_form fn /\
  ALL_DISTINCT (MAP (\inst. inst.inst_id) (fn_insts fn)) ==>
  !md visited v. icf_assign_root md (dfg_build_function fn) visited v =
              icf_assign_root md (dfg_build_function cur) visited v
Proof
  strip_tac >> rpt gen_tac >> irule icf_assign_root_cong >>
  simp[icf_assign_predecessor_def] >>
  metis_tac[ricf_function_trace_assign_predecessor]
QED

Theorem ricf_function_trace_assign_root_op:
  ricf_function_trace ctx0 fn cur /\ ssa_form fn /\
  ALL_DISTINCT (MAP (\inst. inst.inst_id) (fn_insts fn)) ==>
  !md op. icf_assign_root_op md (dfg_build_function fn) op =
       icf_assign_root_op md (dfg_build_function cur) op
Proof
  strip_tac >> irule icf_assign_root_op_cong >>
  simp[icf_assign_predecessor_def] >>
  metis_tac[ricf_function_trace_assign_predecessor]
QED

Theorem ricf_function_trace_collect_aliases:
  ricf_function_trace ctx0 fn cur /\
  ALL_DISTINCT (MAP (\inst. inst.inst_id) (fn_insts fn)) ==>
  !md root. icf_collect_aliases md (dfg_build_function fn) root =
         icf_collect_aliases md (dfg_build_function cur) root
Proof
  strip_tac >> irule icf_collect_aliases_cong >>
  metis_tac[ricf_function_trace_assign_uses]
QED

Theorem ricf_block_trace_label:
  !bb es cur. ricf_block_trace bb es cur ==> cur.bb_label = bb.bb_label
Proof
  ho_match_mp_tac ricf_block_trace_ind >>
  simp[ricf_event_apply_def] >> rpt strip_tac >> gvs[]
QED

Theorem ricf_round_certificate_structure:
  ricf_round_certificate ctx fn cur ==>
  cur.fn_name = fn.fn_name /\
  MAP (\bb. bb.bb_label) cur.fn_blocks = MAP (\bb. bb.bb_label) fn.fn_blocks
Proof
  simp[ricf_round_certificate_def] >> rpt strip_tac >> gvs[] >>
  gvs[LIST_REL_EL_EQN, LIST_EQ_REWRITE, EL_MAP] >>
  metis_tac[ricf_block_trace_label]
QED

Theorem ricf_function_trace_structure:
  !base fn cur. ricf_function_trace base fn cur ==>
  cur.fn_name = fn.fn_name /\
  MAP (\bb. bb.bb_label) cur.fn_blocks = MAP (\bb. bb.bb_label) fn.fn_blocks
Proof
  ho_match_mp_tac ricf_function_trace_ind >> simp[] >>
  metis_tac[ricf_round_certificate_structure]
QED

Theorem ricf_function_plan_structure:
  ricf_function_plan ctx0 fn cur ==>
  cur.fn_name = fn.fn_name /\
  MAP (\bb. bb.bb_label) cur.fn_blocks = MAP (\bb. bb.bb_label) fn.fn_blocks
Proof
  simp[ricf_function_plan_def] >> rpt strip_tac >> gvs[] >>
  drule ricf_function_trace_structure >>
  simp[clear_nops_function_def, MAP_MAP_o, combinTheory.o_DEF,
       clear_nops_block_def] >> rw[] >>
  simp[MAP_MAP_o, combinTheory.o_DEF, clear_nops_block_def]
QED

(* These structural facts live below Sim; the witness theory reuses them. *)
Theorem ricf_pass_block_preserves:
  P bb /\
  (!e cur. ricf_event_ok e cur /\ P cur ==> P (ricf_event_apply e cur)) /\
  ricf_pass_block rule ctx fn pre post bb = SOME (changed, ctx', bb') ==>
  P bb'
Proof
  strip_tac >>
  qabbrev_tac `ok = OPTION_ALL (\(_ : bool, _ : icf_ctx, block). P block)` >>
  `ok (ricf_pass_block rule ctx fn pre post bb)` suffices_by simp[Abbr `ok`] >>
  PURE_REWRITE_TAC[ricf_pass_block_def, LET_THM] >> BETA_TAC >>
  qmatch_goalsub_abbrev_tac `FOLDL advance start indices` >>
  qspecl_then [`ok`, `advance`, `advance`, `indices`, `start`] mp_tac FOLDL_CONG_invariant >>
  impl_tac >-
    (simp[Abbr `ok`, Abbr `start`, Abbr `advance`, FORALL_OPTION, FORALL_PROD] >>
     rpt strip_tac >>
     qmatch_goalsub_rename_tac `ricf_try_forward rule live_ctx _ cur_bb i` >>
     IF_CASES_TAC >- simp[] >> IF_CASES_TAC >- simp[] >>
     Cases_on `ricf_try_forward rule live_ctx
       (fn with fn_blocks := pre ++ [cur_bb] ++ post) cur_bb i` >> simp[] >>
     rename1 `ricf_try_forward _ _ _ _ _ = SOME attempt` >>
     Cases_on `attempt` >> simp[] >>
     rename1 `ricf_try_forward _ _ _ _ _ = SOME (SOME forwarding)` >>
     PairCases_on `forwarding` >> simp[] >>
     qpat_x_assum `!e cur. _` (qspecl_then [
       `<|rfe_ctx := live_ctx; rfe_rule := rule;
          rfe_live_fn := fn with fn_blocks := pre ++ [cur_bb] ++ post;
          rfe_index := i; rfe_source := forwarding0; rfe_sites := forwarding1|>`,
       `cur_bb`] mp_tac) >>
     simp[ricf_event_ok_def, ricf_event_apply_def, ricf_event_source_def]) >>
  simp[]
QED

Theorem ricf_function_step_blocks_rel:
  (!live pre post bb changed ctx' bb'.
    ricf_pass_block rule live fn pre post bb = SOME (changed, ctx', bb') ==>
    R bb bb') /\
  ricf_function_step rule ctx fn = SOME (changed, ctx', fn') ==>
  LIST_REL R fn.fn_blocks fn'.fn_blocks
Proof
  simp[ricf_function_step_def, PULL_EXISTS, FORALL_PROD] >>
  rpt strip_tac >> gvs[] >>
  qmatch_asmsub_abbrev_tac `FOLDL advance (SOME (F,ctx,[])) indices` >>
  `MAP (\k. EL k fn.fn_blocks) indices = fn.fn_blocks` by
    (simp[Abbr `indices`, MAP_COUNT_LIST] >> irule GENLIST_EL >> simp[]) >>
  `!is c live old acc.
     LIST_REL R old acc ==>
     OPTION_ALL (\(_ : bool, _ : icf_ctx, blocks).
       LIST_REL R (old ++ MAP (\k. EL k fn.fn_blocks) is) blocks)
       (FOLDL advance (SOME (c,live,acc)) is)` suffices_by
    (disch_then (qspecl_then [`indices`, `F`, `ctx`, `[]`, `[]`] mp_tac) >>
     simp[]) >>
  `!is. FOLDL advance NONE is = NONE` by (Induct >> simp[Abbr `advance`]) >>
  Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  simp[Once (GSYM APPEND_ASSOC_CONS), Abbr `advance`] >>
  Cases_on `ricf_pass_block rule live fn acc
    (DROP (h + 1) fn.fn_blocks) (EL h fn.fn_blocks)` >> simp[] >>
  rename1 `ricf_pass_block _ _ _ _ _ _ = SOME result` >>
  PairCases_on `result` >> simp[] >>
  first_x_assum (qspecl_then
    [`c \/ result0`, `result1`, `old ++ [EL h fn.fn_blocks]`, `acc ++ [result2]`] mp_tac) >>
  simp[APPEND_ASSOC_CONS, GSYM SNOC_APPEND, LIST_REL_SNOC, APPEND_SNOC1] >>
  metis_tac[]
QED

Theorem ricf_transform_function_preserves:
  keeps fn /\
  (!curr live changed ctx' next.
    keeps curr /\ ricf_function_step rule live curr = SOME (changed, ctx', next) ==>
    keeps next) /\
  ricf_transform_function rule fn_meta ctx_fns rma fn = SOME fn' ==>
  keeps fn'
Proof
  strip_tac >>
  `OPTION_ALL keeps (ricf_transform_function rule fn_meta ctx_fns rma fn)`
    suffices_by simp[] >>
  PURE_REWRITE_TAC[ricf_transform_function_def, LET_THM] >> BETA_TAC >>
  qmatch_goalsub_abbrev_tac `OWHILE G step_fn start` >>
  Cases_on `OWHILE G step_fn start` >> simp[] >>
  rename1 `OWHILE G step_fn start = SOME result` >>
  mp_tac (WhileTheory.OWHILE_INV_IND
    |> INST_TYPE [alpha |-> ``:(bool # icf_ctx # ir_function) option``]
    |> Q.INST [`P` |-> `OPTION_ALL (\(_,_,cur). keeps cur)`]
    |> Q.SPECL [`G`, `step_fn`, `start`]) >>
  impl_tac
  >- (simp[Abbr `start`, Abbr `step_fn`, FORALL_OPTION, FORALL_PROD] >>
      rpt strip_tac >>
      qmatch_goalsub_rename_tac `ricf_function_step rule live curr` >>
      Cases_on `ricf_function_step rule live curr` >> simp[] >>
      rename1 `ricf_function_step _ _ _ = SOME next` >>
      PairCases_on `next` >> simp[] >> metis_tac[]) >>
  disch_then (qspec_then `result` mp_tac) >>
  Cases_on `result` >> simp[] >>
  rename1 `OWHILE G step_fn start = SOME (SOME final)` >>
  PairCases_on `final` >> simp[]
QED

Theorem ricf_transform_function_fn_name:
  !fn_meta ctx_fns rma fn rule fn'.
    ricf_transform_function rule fn_meta ctx_fns rma fn = SOME fn' ==>
    fn'.fn_name = fn.fn_name
Proof
  rpt gen_tac >> strip_tac >>
  irule (BETA_RULE (Q.INST [`keeps` |-> `\out. out.fn_name = fn.fn_name`]
    ricf_transform_function_preserves)) >>
  rpt (first_assum (irule_at Any)) >> simp[ricf_function_step_def, PULL_EXISTS, FORALL_PROD]
QED

Theorem ricf_transform_ctx_entry[simp]:
  !ctx fn_meta rma rule ctx'.
    ricf_transform_ctx rule fn_meta rma ctx = SOME ctx' ==>
    ctx'.ctx_entry = ctx.ctx_entry
Proof
  simp[ricf_transform_ctx_def, PULL_EXISTS]
QED

(* The positional edit interface ends BEFORE NOP clearing.  Final block
   labels survive clearing, whereas final instruction indices need not. *)

Theorem ricf_call_function_position:
  ricf_function_edit original round /\
  b < LENGTH original.fn_blocks /\
  i < LENGTH (EL b original.fn_blocks).bb_instructions ==>
  b < LENGTH round.fn_blocks /\
  i < LENGTH (EL b round.fn_blocks).bb_instructions /\
  ricf_inst_edit (EL i (EL b original.fn_blocks).bb_instructions)
    (EL i (EL b round.fn_blocks).bb_instructions)
Proof
  simp[ricf_function_edit_def, ricf_block_edit_def, LIST_REL_EL_EQN] >>
  rpt strip_tac >> metis_tac[]
QED
