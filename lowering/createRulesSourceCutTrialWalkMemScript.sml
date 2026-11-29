(* The Venom-only walk after a create that failed softly.  The source state
   stays at the create's paired post-state; only Venom steps, and every
   storage read returns an arbitrary word (trial_walk_step's choose).  Memory
   safety of each read on the walk comes from the checks the Venom code runs
   and from the named locals the paired state relates. *)
Theory createRulesSourceCutTrialWalkMem
Ancestors
  createRulesSourceCutTrialWalk createRulesSourceCutTrialWalkBody
  createRulesSourceCutTrialDynamic
  exprLoweringProps loweringStateRelDefs venomExecSemantics venomExecProofs
  venomState venomInst unitMemInv unitTransformDefs contextCodegenRel
  codegenRel memoryValueDefs valueEncodingDefs valueEncodingProps
  words arithmetic list finite_map

(* ===== General walk lemmas ===== *)

(* Opcodes whose step writes one output and nothing else. *)
Definition walk_output_op_def:
  walk_output_op op <=>
    MEM op [ADD; SUB; MUL; EQ; LT; GT; ISZERO; AND; OR; XOR; NOT; SHL; SHR;
            MLOAD; SLOAD; TLOAD]
End

Theorem walk_every_cons:
  EVERY P (trial_walk_trace ctx choose (i::is) s) <=>
  P (i,s) /\
  !t. trial_walk_step ctx choose i s = SOME t ==>
      EVERY P (trial_walk_trace ctx choose is t)
Proof
  simp[trial_walk_trace_def] >> Cases_on `trial_walk_step ctx choose i s` >>
  simp[]
QED

(* A walk step on an output opcode or ASSERT changes one variable at most. *)
Theorem walk_step_shape:
  trial_walk_step ctx choose inst s = SOME t /\
  (walk_output_op inst.inst_opcode \/ inst.inst_opcode = ASSERT) ==>
  (?out w. inst.inst_outputs = [out] /\
     t = update_var out w s with vs_inst_idx := SUC s.vs_inst_idx) \/
  t = s with vs_inst_idx := SUC s.vs_inst_idx
Proof
  rw[walk_output_op_def, trial_walk_step_def] >>
  gvs[AllCaseEqs(), step_inst_non_invoke, step_inst_base_opcode_eqs,
      exec_pure1_def, exec_pure2_def, exec_read1_def] >>
  metis_tac[]
QED

(* One walk step on an output opcode or ASSERT keeps the paired source
   state and moves neither memory, the frontier nor the free-memory
   pointer. *)
Theorem walk_step_keeps_pair:
  trial_walk_step ctx choose inst s = SOME t /\
  (walk_output_op inst.inst_opcode \/ inst.inst_opcode = ASSERT) /\
  stmt_state_rel H ctx f cenv cx ef s /\
  EVERY (not_local_ptr cenv ef.scopes) inst.inst_outputs ==>
  stmt_state_rel H ctx f cenv cx ef t /\ t.vs_memory = s.vs_memory /\
  t.vs_alloca_next = s.vs_alloca_next /\ t.vs_fmp = s.vs_fmp /\
  t.vs_initial_fmp = s.vs_initial_fmp
Proof
  strip_tac >> drule walk_step_shape >> simp[] >> strip_tac >>
  gvs[stmt_state_rel_inst_idx, stmt_state_rel_update_var] >>
  simp[update_var_def]
QED

(* The paired source state is kept across the whole walk, for every choice
   of loaded words, and memory, the frontier and the free-memory pointer do
   not move. *)
Theorem walk_trace_keeps_pair:
  !is s.
    stmt_state_rel H ctx f cenv cx ef s /\
    EVERY (\i. walk_output_op i.inst_opcode \/ i.inst_opcode = ASSERT) is /\
    EVERY (\i. EVERY (not_local_ptr cenv ef.scopes) i.inst_outputs) is ==>
    EVERY (\(i,u). stmt_state_rel H ctx f cenv cx ef u /\
                   u.vs_memory = s.vs_memory /\
                   u.vs_alloca_next = s.vs_alloca_next /\
                   u.vs_fmp = s.vs_fmp /\ u.vs_initial_fmp = s.vs_initial_fmp)
      (trial_walk_trace ctx choose is s)
Proof
  Induct >- simp[trial_walk_trace_def] >>
  rpt gen_tac >> strip_tac >> fs[walk_every_cons] >> rpt strip_tac >>
  drule walk_step_keeps_pair >> simp[] >>
  disch_then (qspecl_then [`f`,`ef`,`cx`,`cenv`,`H`] mp_tac) >> simp[] >>
  strip_tac >> first_x_assum (qspec_then `t` mp_tac) >> simp[]
QED

(* A named local's region, as the paired state relates it. *)
Theorem walk_local_region:
  !name e p sz.
  stmt_state_rel H ctx f cenv cx ef s /\
  lookup_scopes name ef.scopes = SOME e /\
  FLOOKUP cenv.ce_vars name = SOME (PtrVar (Var p) sz) ==>
  ?w. lookup_var p s = SOME w /\ w2n w + sz <= s.vs_alloca_next /\
      s.vs_alloca_next < dimword (:256) /\
      val_wf e.type e.value /\
      memory_value_rel e.type e.value (w2n w) s.vs_memory
Proof
  rpt strip_tac >>
  `local_ptrs_rel f cenv ef.scopes s /\ alloca_room ctx f s` by
    fs[stmt_state_rel_def, state_rel_def] >>
  `s.vs_alloca_next < dimword (:256)` by
    (fs[alloca_room_def] >> decide_tac) >>
  fs[local_ptrs_rel_def] >> first_x_assum drule_all >> strip_tac >> simp[]
QED

(* The length word of a dynamic array local is at most its capacity. *)
Theorem walk_dynarray_length:
  val_wf (ArrayTV et (Dynamic n)) v /\
  memory_value_rel (ArrayTV et (Dynamic n)) v off mem /\ n < dimword (:256) ==>
  w2n (mem_word_at off mem) <= n
Proof
  Cases_on `v` >> simp[memory_value_rel_def, val_wf_def] >>
  rename1 `ArrayV a` >> Cases_on `a` >>
  simp[memory_value_rel_def, val_wf_def] >> rpt strip_tac >>
  `LENGTH l < dimword (:256)` by decide_tac >> simp[]
QED

(* An element address the code computes after its bounds check stays inside
   the array's region. *)
Theorem walk_dynarray_element_bound:
  w2n idx < n /\ w2n a + (32 + 32 * n) <= N /\ N < dimword (:256) ==>
  w2n (a + 32w + idx * 32w : 256 word) + 32 <= N
Proof
  strip_tac >>
  `w2n a + (32 * w2n idx + 32) < dimword (:256)` by decide_tac >>
  simp[word_add_def, word_mul_def, w2n_n2w, LESS_MOD] >> decide_tac
QED

(* raw_mem_ok for an instruction that touches no memory. *)
Theorem walk_no_memory_raw_mem_ok:
  source_memory_read_ranges inst s = [] /\
  source_memory_write_ranges inst s = [] /\ inst.inst_opcode <> DALLOCA /\
  s.vs_alloca_next < dimword (:256) /\ w2n s.vs_initial_fmp <= w2n s.vs_fmp ==>
  raw_mem_ok ctx g inst s
Proof
  simp[raw_mem_ok_def, inst_mem_ok_in_fn_def, inst_mem_below_frontiers_def,
       dalloca_no_wrap_def]
QED

(* raw_mem_ok for an MLOAD below the frontier. *)
Theorem walk_mload_raw_mem_ok:
  inst.inst_opcode = MLOAD /\ inst.inst_operands = [op] /\
  eval_operand op s = SOME off /\ w2n off + 32 <= s.vs_alloca_next /\
  s.vs_alloca_next < dimword (:256) /\ w2n s.vs_initial_fmp <= w2n s.vs_fmp ==>
  raw_mem_ok ctx g inst s
Proof
  simp[raw_mem_ok_def, inst_mem_ok_in_fn_def, inst_mem_below_frontiers_def,
       dalloca_no_wrap_def, source_memory_read_ranges_def,
       source_memory_write_ranges_def]
QED

(* ===== Witness 1: index from a local, word from storage ===== *)

(* The walk steps of the witness proofs: compute one Venom step, keeping the
   state a flat record update of the start state. *)
val walk_step_ss =
  [trial_walk_step_def, step_inst_non_invoke, step_inst_base_opcode_eqs,
   exec_pure1_def, exec_pure2_def, exec_read1_def, eval_operands_def,
   eval_operand_def, lookup_var_def, update_var_def, FLOOKUP_UPDATE,
   GSYM mem_word_at_eq_mload, venomExecProofsTheory.bool_to_word_eq_0w,
   venomExecProofsTheory.bool_to_word_neq_0w, WORD_OR_CLAUSES];

val no_mem_tac =
  irule walk_no_memory_raw_mem_ok >>
  simp[source_memory_read_ranges_def, source_memory_write_ranges_def,
       update_var_def];

val mload_tac =
  irule walk_mload_raw_mem_ok >> simp walk_step_ss;

fun walk_next_with extra raw_tac =
  simp[Once walk_every_cons] >> conj_tac >- raw_tac >>
  simp (extra @ walk_step_ss) >> rpt strip_tac;

val walk_next = walk_next_with [];

(* `t != (self.b ^ a[i])` after a create that failed softly: the suffix of
   the block from the create to its terminator.  For every word the storage
   read returns, every step keeps the paired source state and is memory
   safe; the indexed read is in bounds because the code's own bounds check
   ran and the array's length word is at most its capacity. *)
Theorem walk_witness_local_index:
  MAP (\i. (i.inst_opcode,i.inst_operands,i.inst_outputs)) sfx =
    [(SLOAD,[Lit 0w],["%32"]); (MLOAD,[Var "%23"],["%33"]);
     (MLOAD,[Var "%10"],["%34"]); (LT,[Var "%33"; Var "%34"],["%35"]);
     (ISZERO,[Var "%35"],["%36"]); (OR,[Lit 0w; Var "%36"],["%37"]);
     (ISZERO,[Var "%37"],["%38"]); (ASSERT,[Var "%38"],[]);
     (ADD,[Var "%10"; Lit 32w],["%39"]); (MUL,[Var "%33"; Lit 32w],["%40"]);
     (ADD,[Var "%39"; Var "%40"],["%41"]); (MLOAD,[Var "%41"],["%42"]);
     (XOR,[Var "%32"; Var "%42"],["%43"]); (EQ,[Var "%31"; Var "%43"],["%44"]);
     (ISZERO,[Var "%44"],["%45"])] /\
  stmt_state_rel H ctx f cenv cx ef s /\
  w2n s.vs_initial_fmp <= w2n s.vs_fmp /\
  lookup_scopes "a" ef.scopes = SOME ea /\ ea.type = ArrayTV et (Dynamic 4) /\
  FLOOKUP cenv.ce_vars "a" = SOME (PtrVar (Var "%10") 160) /\
  lookup_scopes "i" ef.scopes = SOME ei /\
  FLOOKUP cenv.ce_vars "i" = SOME (PtrVar (Var "%23") 32) /\
  EVERY (\i. EVERY (not_local_ptr cenv ef.scopes) i.inst_outputs) sfx ==>
  !choose.
    EVERY (\(i,u). stmt_state_rel H ctx f cenv cx ef u /\ raw_mem_ok ctx g i u)
      (trial_walk_trace ctx choose sfx s)
Proof
  rpt strip_tac >>
  qspecl_then [`"a"`,`ea`,`"%10"`,`160`] mp_tac walk_local_region >>
  simp[] >> disch_then (qx_choose_then `ap` strip_assume_tac) >>
  qspecl_then [`"i"`,`ei`,`"%23"`,`32`] mp_tac walk_local_region >>
  simp[] >> disch_then (qx_choose_then `ip` strip_assume_tac) >>
  drule_then (drule_then mp_tac) walk_dynarray_length >> simp[] >>
  strip_tac >>
  `w2n (mem_word_at (w2n ip) s.vs_memory) <
     w2n (mem_word_at (w2n ap) s.vs_memory) ==>
   w2n (ap + 32w + mem_word_at (w2n ip) s.vs_memory * 32w) + 32 <=
     s.vs_alloca_next` by
    (strip_tac >> irule walk_dynarray_element_bound >> simp[] >>
     qexists_tac `4` >> simp[] >> decide_tac) >>
  gvs[MAP_EQ_CONS, lookup_var_def] >>
  qmatch_goalsub_abbrev_tac `trial_walk_trace ctx choose walk s` >>
  `EVERY (\(i,u). stmt_state_rel H ctx f cenv cx ef u)
     (trial_walk_trace ctx choose walk s)` by
    (qspecl_then [`walk`,`s`] mp_tac walk_trace_keeps_pair >>
     simp[Abbr`walk`, walk_output_op_def] >>
     simp[EVERY_MEM, pairTheory.FORALL_PROD] >> metis_tac[]) >>
  `EVERY (\(i,u). raw_mem_ok ctx g i u) (trial_walk_trace ctx choose walk s)`
    suffices_by
    (qpat_x_assum `EVERY (\(i,u). stmt_state_rel _ _ _ _ _ _ u) _` mp_tac >>
     simp[EVERY_MEM, pairTheory.FORALL_PROD] >> metis_tac[]) >>
  simp[Abbr`walk`] >>
  walk_next no_mem_tac >> (* SLOAD: an arbitrary word *)
  walk_next mload_tac >> (* i *)
  walk_next (mload_tac >> decide_tac) >> (* length of a *)
  walk_next no_mem_tac >> walk_next no_mem_tac >> walk_next no_mem_tac >>
  walk_next no_mem_tac >>
  walk_next_with [COND_RAND, COND_RATOR] no_mem_tac >> (* ASSERT *)
  walk_next no_mem_tac >> walk_next no_mem_tac >> walk_next no_mem_tac >>
  walk_next mload_tac >> (* a[i] *)
  walk_next no_mem_tac >>
  simp[Once walk_every_cons] >> conj_tac >- no_mem_tac >>
  Cases_on `FLOOKUP s.vs_vars "%31"` >> simp walk_step_ss >>
  simp[Once walk_every_cons] >> conj_tac >- no_mem_tac >>
  simp walk_step_ss >> simp[trial_walk_trace_def]
QED

(* ===== Witness 2: the index itself from storage ===== *)

(* `self.b ^ a[self.c]` after a create that failed softly.  Both storage
   reads return arbitrary words; the index is the second one.  The same
   general lemmas and step tactic as witness 1 close it: the bounds check
   the code runs is all the index needs. *)
Theorem walk_witness_storage_index:
  MAP (\i. (i.inst_opcode,i.inst_operands,i.inst_outputs)) sfx =
    [(SLOAD,[Lit 1w],["%29"]); (SLOAD,[Lit 0w],["%30"]);
     (MLOAD,[Var "%10"],["%31"]); (LT,[Var "%30"; Var "%31"],["%32"]);
     (ISZERO,[Var "%32"],["%33"]); (OR,[Lit 0w; Var "%33"],["%34"]);
     (ISZERO,[Var "%34"],["%35"]); (ASSERT,[Var "%35"],[]);
     (ADD,[Var "%10"; Lit 32w],["%36"]); (MUL,[Var "%30"; Lit 32w],["%37"]);
     (ADD,[Var "%36"; Var "%37"],["%38"]); (MLOAD,[Var "%38"],["%39"]);
     (XOR,[Var "%29"; Var "%39"],["%40"]); (EQ,[Var "%28"; Var "%40"],["%41"]);
     (ISZERO,[Var "%41"],["%42"])] /\
  stmt_state_rel H ctx f cenv cx ef s /\
  w2n s.vs_initial_fmp <= w2n s.vs_fmp /\
  lookup_scopes "a" ef.scopes = SOME ea /\ ea.type = ArrayTV et (Dynamic 4) /\
  FLOOKUP cenv.ce_vars "a" = SOME (PtrVar (Var "%10") 160) /\
  EVERY (\i. EVERY (not_local_ptr cenv ef.scopes) i.inst_outputs) sfx ==>
  !choose.
    EVERY (\(i,u). stmt_state_rel H ctx f cenv cx ef u /\ raw_mem_ok ctx g i u)
      (trial_walk_trace ctx choose sfx s)
Proof
  rpt strip_tac >>
  qspecl_then [`"a"`,`ea`,`"%10"`,`160`] mp_tac walk_local_region >>
  simp[] >> disch_then (qx_choose_then `ap` strip_assume_tac) >>
  drule_then (drule_then mp_tac) walk_dynarray_length >> simp[] >>
  strip_tac >>
  `!k. w2n k < w2n (mem_word_at (w2n ap) s.vs_memory) ==>
       w2n (ap + 32w + k * 32w) + 32 <= s.vs_alloca_next` by
    (rpt strip_tac >> irule walk_dynarray_element_bound >> simp[] >>
     qexists_tac `4` >> simp[] >> decide_tac) >>
  gvs[MAP_EQ_CONS, lookup_var_def] >>
  qmatch_goalsub_abbrev_tac `trial_walk_trace ctx choose walk s` >>
  `EVERY (\(i,u). stmt_state_rel H ctx f cenv cx ef u)
     (trial_walk_trace ctx choose walk s)` by
    (qspecl_then [`walk`,`s`] mp_tac walk_trace_keeps_pair >>
     simp[Abbr`walk`, walk_output_op_def] >>
     simp[EVERY_MEM, pairTheory.FORALL_PROD] >> metis_tac[]) >>
  `EVERY (\(i,u). raw_mem_ok ctx g i u) (trial_walk_trace ctx choose walk s)`
    suffices_by
    (qpat_x_assum `EVERY (\(i,u). stmt_state_rel _ _ _ _ _ _ u) _` mp_tac >>
     simp[EVERY_MEM, pairTheory.FORALL_PROD] >> metis_tac[]) >>
  simp[Abbr`walk`] >>
  walk_next no_mem_tac >> walk_next no_mem_tac >> (* two arbitrary words *)
  walk_next (mload_tac >> decide_tac) >> (* length of a *)
  walk_next no_mem_tac >> walk_next no_mem_tac >> walk_next no_mem_tac >>
  walk_next no_mem_tac >>
  walk_next_with [COND_RAND, COND_RATOR] no_mem_tac >> (* ASSERT *)
  walk_next no_mem_tac >> walk_next no_mem_tac >> walk_next no_mem_tac >>
  walk_next mload_tac >> (* a[self.c] *)
  walk_next no_mem_tac >>
  simp[Once walk_every_cons] >> conj_tac >- no_mem_tac >>
  Cases_on `FLOOKUP s.vs_vars "%28"` >> simp walk_step_ss >>
  simp[Once walk_every_cons] >> conj_tac >- no_mem_tac >>
  simp walk_step_ss >> simp[trial_walk_trace_def]
QED

(* walk_witness_local_index from the request site's exported state: the source takes the
   synthetic failed outcome at the create and stays at its paired post-state
   ef; Venom walks on from the armed successor of the create. *)
Theorem walk_witness_local_index_from_site:
  stmt_state_rel H ctx f cenv cx ee t /\
  accounts_runtime_well_typed ee.accounts /\
  storage_well_formed_on cx ee (FST H) /\
  valid_horizon cx st0 H ee.storage_trace /\
  rq = create_outcome_request CreateCall value code ee /\
  request_agree H cx.txn.target rq rq' /\
  not_local_ptr cenv ee.scopes "%31" /\
  w2n t.vs_initial_fmp <= w2n t.vs_fmp /\
  MAP (\i. (i.inst_opcode,i.inst_operands,i.inst_outputs)) sfx =
    [(SLOAD,[Lit 0w],["%32"]); (MLOAD,[Var "%23"],["%33"]);
     (MLOAD,[Var "%10"],["%34"]); (LT,[Var "%33"; Var "%34"],["%35"]);
     (ISZERO,[Var "%35"],["%36"]); (OR,[Lit 0w; Var "%36"],["%37"]);
     (ISZERO,[Var "%37"],["%38"]); (ASSERT,[Var "%38"],[]);
     (ADD,[Var "%10"; Lit 32w],["%39"]); (MUL,[Var "%33"; Lit 32w],["%40"]);
     (ADD,[Var "%39"; Var "%40"],["%41"]); (MLOAD,[Var "%41"],["%42"]);
     (XOR,[Var "%32"; Var "%42"],["%43"]); (EQ,[Var "%31"; Var "%43"],["%44"]);
     (ISZERO,[Var "%44"],["%45"])] /\
  lookup_scopes "a" ee.scopes = SOME ea /\ ea.type = ArrayTV et (Dynamic 4) /\
  FLOOKUP cenv.ce_vars "a" = SOME (PtrVar (Var "%10") 160) /\
  lookup_scopes "i" ee.scopes = SOME ei /\
  FLOOKUP cenv.ce_vars "i" = SOME (PtrVar (Var "%23") 32) /\
  EVERY (\i. EVERY (not_local_ptr cenv ee.scopes) i.inst_outputs) sfx ==>
  ?ef.
    create_oracle_result NONE value code F
      (ee with outcomes := SOME [failed_outcome rq]) =
      (INL (Value (AddressV 0w)), ef) /\
    !choose.
      EVERY (\(i,u). stmt_state_rel H ctx f cenv cx ef u /\
                     raw_mem_ok ctx g i u)
        (trial_walk_trace ctx choose sfx
           (update_var "%31" 0w (t with <|vs_outcomes := [];
              vs_requests := t.vs_requests ++ [rq']; vs_returndata := [];
              vs_inst_idx := SUC t.vs_inst_idx|>)))
Proof
  strip_tac >> drule_all soft_create_local_paired_post >> strip_tac >>
  qexists_tac `ef` >> simp[] >> gen_tac >>
  irule walk_witness_local_index >> gvs[update_var_def]
QED

(* walk_witness_storage_index from the request site's exported state: the source takes the
   synthetic failed outcome at the create and stays at its paired post-state
   ef; Venom walks on from the armed successor of the create. *)
Theorem walk_witness_storage_index_from_site:
  stmt_state_rel H ctx f cenv cx ee t /\
  accounts_runtime_well_typed ee.accounts /\
  storage_well_formed_on cx ee (FST H) /\
  valid_horizon cx st0 H ee.storage_trace /\
  rq = create_outcome_request CreateCall value code ee /\
  request_agree H cx.txn.target rq rq' /\
  not_local_ptr cenv ee.scopes "%28" /\
  w2n t.vs_initial_fmp <= w2n t.vs_fmp /\
  MAP (\i. (i.inst_opcode,i.inst_operands,i.inst_outputs)) sfx =
    [(SLOAD,[Lit 1w],["%29"]); (SLOAD,[Lit 0w],["%30"]);
     (MLOAD,[Var "%10"],["%31"]); (LT,[Var "%30"; Var "%31"],["%32"]);
     (ISZERO,[Var "%32"],["%33"]); (OR,[Lit 0w; Var "%33"],["%34"]);
     (ISZERO,[Var "%34"],["%35"]); (ASSERT,[Var "%35"],[]);
     (ADD,[Var "%10"; Lit 32w],["%36"]); (MUL,[Var "%30"; Lit 32w],["%37"]);
     (ADD,[Var "%36"; Var "%37"],["%38"]); (MLOAD,[Var "%38"],["%39"]);
     (XOR,[Var "%29"; Var "%39"],["%40"]); (EQ,[Var "%28"; Var "%40"],["%41"]);
     (ISZERO,[Var "%41"],["%42"])] /\
  lookup_scopes "a" ee.scopes = SOME ea /\ ea.type = ArrayTV et (Dynamic 4) /\
  FLOOKUP cenv.ce_vars "a" = SOME (PtrVar (Var "%10") 160) /\
  EVERY (\i. EVERY (not_local_ptr cenv ee.scopes) i.inst_outputs) sfx ==>
  ?ef.
    create_oracle_result NONE value code F
      (ee with outcomes := SOME [failed_outcome rq]) =
      (INL (Value (AddressV 0w)), ef) /\
    !choose.
      EVERY (\(i,u). stmt_state_rel H ctx f cenv cx ef u /\
                     raw_mem_ok ctx g i u)
        (trial_walk_trace ctx choose sfx
           (update_var "%28" 0w (t with <|vs_outcomes := [];
              vs_requests := t.vs_requests ++ [rq']; vs_returndata := [];
              vs_inst_idx := SUC t.vs_inst_idx|>)))
Proof
  strip_tac >> drule_all soft_create_local_paired_post >> strip_tac >>
  qexists_tac `ef` >> simp[] >> gen_tac >>
  irule walk_witness_storage_index >> gvs[update_var_def]
QED
