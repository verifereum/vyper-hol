Theory dftCreateRowsObservationExample
Ancestors
  dftGasInvExtraction dftCreateHaltBlockFacts dftCreateHaltBlockProbe
  dftGasInvSSAProbe dftGasInvFlexibleTrace dftGasInvPrefixRun
  dftGasInvCrossingProbe dftRunRel dftGasOracleDefs venomExecSemantics
  venomInst venomState venomCallOracleDefs extCallOracle dftDefs list sorting words
Libs
  wordsLib

val source = ``probe_fn probe_d``;
val target = ``dft_fn ^source``;
val bb = ``probe_bb probe_d``;
val bb' = ``HD (^target).fn_blocks``;
val initial = ``probe_initial F``;
val oracle = ``(K 0w : ((num # num) list # num # num) -> 256 word)``;
val ctx = ``probe_ctx ^source``;
val obs = ``EL 1 probe_d``;
val srcpre = ``[HD probe_d]``;
val srcpost = ``DROP 2 probe_d``;
val later = ``TAKE 5 ^srcpost ++ ^srcpre ++ DROP 5 ^srcpost``;

fun instantiate statement bindings =
  let
    fun binding variable =
      let
        val (name, ty) = dest_var variable
        val value = valOf (Option.map #2 (List.find (fn (key, _) => key = name) bindings))
      in
        variable |-> inst (match_type (type_of value) ty) value
      end
  in
    dest_imp (subst (map binding (free_vars statement)) statement)
  end;

val old_statement = ``
  dft_fn_rel fn fn' /\ MEM bb fn.fn_blocks /\
  lookup_block name fn.fn_blocks = SOME bb /\
  lookup_block name fn'.fn_blocks = SOME bb' /\
  bb.bb_instructions = pseudos ++ (srcpre ++ obs::srcpost) /\
  EVERY inst_shape_ok bb.bb_instructions /\
  EVERY (\i. ~is_pseudo i.inst_opcode) (srcpre ++ obs::srcpost) /\
  MAP (\i. i.inst_id) bb'.bb_instructions =
    MAP (\i. i.inst_id) pseudos ++
    MAP (\i. i.inst_id) (consumed ++ obs::later) /\
  ALL_DISTINCT (srcpre ++ obs::srcpost) /\
  PERM (consumed ++ obs::later) (srcpre ++ obs::srcpost) /\
  dft_remaining_inv fn bb (srcpre ++ obs::srcpost) s0 /\
  s0.vs_inst_idx = LENGTH pseudos /\ ~s0.vs_call_ctx.cc_static /\
  inv_ev_ftrace orc p d ctx consumed s0 sT /\
  inv_memory_observation obs.inst_opcode ==>
  ?sS. inv_ev_prefix orc p d ctx bb (LENGTH srcpre) s0 sS /\
    sS.vs_inst_idx = LENGTH pseudos + LENGTH srcpre /\
    (!op. MEM op obs.inst_operands ==> eval_operand op sS = eval_operand op sT) /\
    sS.vs_initial_fmp = sT.vs_initial_fmp /\
    sS.vs_outcomes = sT.vs_outcomes /\ sS.vs_requests = sT.vs_requests
``;
val new_statement = ``
  dft_fn_rel fn fn' /\ MEM bb fn.fn_blocks /\
  lookup_block name fn.fn_blocks = SOME bb /\
  lookup_block name fn'.fn_blocks = SOME bb' /\
  bb.bb_instructions = pseudos ++ (srcpre ++ obs::srcpost) /\
  EVERY inst_shape_ok bb.bb_instructions /\
  EVERY (\i. ~is_pseudo i.inst_opcode) (srcpre ++ obs::srcpost) /\
  MAP (\i. i.inst_id) bb'.bb_instructions =
    MAP (\i. i.inst_id) pseudos ++
    MAP (\i. i.inst_id) (consumed ++ obs::later) /\
  ALL_DISTINCT (srcpre ++ obs::srcpost) /\
  PERM (consumed ++ obs::later) (srcpre ++ obs::srcpost) /\
  dft_remaining_inv fn bb (srcpre ++ obs::srcpost) s0 /\
  s0.vs_inst_idx = LENGTH pseudos /\ ~s0.vs_call_ctx.cc_static /\
  inv_ev_ftrace orc p d ctx consumed s0 sT /\
  inv_memory_observation obs.inst_opcode ==>
  (?sS. inv_ev_prefix orc p d ctx bb (LENGTH srcpre) s0 sS /\
    sS.vs_inst_idx = LENGTH pseudos + LENGTH srcpre /\
    (!op. MEM op obs.inst_operands ==> eval_operand op sS = eval_operand op sT) /\
    sS.vs_initial_fmp = sT.vs_initial_fmp /\
    ((?extra.
       FILTER (\i. ~MEM i consumed /\ MEM i.inst_opcode [CREATE; CREATE2]) srcpre = [] /\
       LENGTH extra =
         LENGTH (FILTER (\i. MEM i consumed /\ MEM i.inst_opcode [CREATE; CREATE2]) srcpost) /\
       sT.vs_requests = sS.vs_requests ++ extra /\
       sT.vs_outcomes = DROP (LENGTH extra) sS.vs_outcomes) \/
     (?extra.
       FILTER (\i. MEM i consumed /\ MEM i.inst_opcode [CREATE; CREATE2]) srcpost = [] /\
       LENGTH extra =
         LENGTH (FILTER (\i. ~MEM i consumed /\ MEM i.inst_opcode [CREATE; CREATE2]) srcpre) /\
       sS.vs_requests = sT.vs_requests ++ extra /\
       sS.vs_outcomes = DROP (LENGTH extra) sT.vs_outcomes))) \/
  (?done create rest sH.
    srcpre = done ++ create::rest /\
    inv_ev_ftrace orc p d ctx done s0 sH /\
    MEM create.inst_opcode [CREATE; CREATE2] /\
    ev_step orc p d 0 ctx create sH =
      Abort ExHalt_abort (halt_state (set_returndata [] sH)))
``;

val bindings =
  [("fn", source), ("fn'", target), ("bb", bb), ("bb'", bb'),
   ("name", ``"entry"``), ("pseudos", ``[]:instruction list``),
   ("srcpre", srcpre), ("obs", obs), ("srcpost", srcpost),
   ("consumed", ``[]:instruction list``), ("later", later),
   ("orc", oracle), ("p", ``[]:(num # num) list``), ("d", ``1:num``),
   ("ctx", ctx), ("s0", initial), ("sT", initial)];

val (core_premises, new_conclusion) = instantiate new_statement bindings;
val (old_premises, old_conclusion) = instantiate old_statement bindings;
val _ = if aconv core_premises old_premises then () else raise Fail "premises changed";

fun premise_values premises = list_mk_conj
  (map (fn premise => mk_eq (premise, T)) (strip_conj premises));

Theorem probe_d_remaining[local]:
  dft_remaining_inv ^source ^bb probe_d ^initial
Proof
  irule inv_entry_pseudo_initialized >>
  conj_tac >- EVAL_TAC >> conj_tac >- EVAL_TAC >>
  conj_tac >- (qexistsl_tac [`^ctx`, `0`, `[]`, `^initial`, `^initial`] >>
   EVAL_TAC >> rpt strip_tac >> gvs[]) >> EVAL_TAC
QED

Theorem probe_d_core_premises:
  ^(premise_values core_premises)
Proof
  rpt conj_tac >> simp[inv_ev_ftrace_def]
  >- (irule probe_dft_fn_rel >> simp[])
  >~ [`PERM _ _`] >-
    (irule PERM_ALL_DISTINCT >> EVAL_TAC >>
     metis_tac[])
  >~ [`dft_remaining_inv _ _ _ _`] >-
    (qsuff_tac `[HD probe_d] ++ EL 1 probe_d::DROP 2 probe_d = probe_d`
     >- simp[probe_d_remaining] >> EVAL_TAC) >>
  rewrite_tac[probe_schedules] >> EVAL_TAC
QED

Triviality probe_d_create_halts:
  !fuel. ev_step ^oracle [] 1 fuel ^ctx (HD probe_d) ^initial =
    Abort ExHalt_abort (halt_state (set_returndata [] ^initial))
Proof
  gen_tac >>
  `ev_step ^oracle [] 1 fuel ^ctx (HD probe_d) ^initial =
   ev_step ^oracle [] 1 0 ^ctx (HD probe_d) ^initial` by
     (irule inv_ev_noninvoke_fuel >> EVAL_TAC) >>
  pop_assum SUBST1_TAC >> EVAL_TAC
QED

Theorem probe_d_old_conclusion:
  ^old_conclusion = F
Proof
  `!s. ~inv_ev_prefix ^oracle [] 1 ^ctx ^bb (LENGTH ^srcpre) ^initial s` by
    (qsuff_tac `!s. ~inv_ev_prefix ^oracle [] 1 ^ctx ^bb (SUC 0) ^initial s`
     >- (simp[] >> EVAL_TAC) >>
     rewrite_tac[inv_ev_prefix_suc] >>
     `get_instruction ^bb (^initial).vs_inst_idx = SOME (HD probe_d)` by EVAL_TAC >>
     simp[probe_d_create_halts]) >>
  simp[]
QED

Theorem probe_d_new_conclusion:
  ^new_conclusion = T
Proof
  simp[] >> disj2_tac >>
  qexistsl_tac [`[]`, `HD probe_d`, `[]`, `^initial`] >>
  rewrite_tac[inv_ev_ftrace_def] >> EVAL_TAC
QED

val earlier_request = ``venom_create_request ^initial 1w 0w 0w NONE``;
val next_request = ``venom_create_request ^initial 0w 0w 0w NONE``;
val first_outcome = ``failed_outcome ^next_request with co_returnData := [11w]``;
val next_outcome = ``failed_outcome ^next_request with co_returnData := [22w]``;
val initial_with_outcomes = ``^initial with <|
  vs_requests := [^earlier_request];
  vs_outcomes := [^first_outcome; ^next_outcome]|>``;

Theorem probe_d_create_oracle_direction:
  (case ev_step ^oracle [] 1 0 ^ctx (HD probe_d) ^initial_with_outcomes of
     OK next =>
       next.vs_requests = [^earlier_request; ^next_request] /\
       next.vs_outcomes = [^next_outcome] /\
       next.vs_returndata = [11w]
   | _ => F) = T
Proof
  EVAL_TAC
QED
