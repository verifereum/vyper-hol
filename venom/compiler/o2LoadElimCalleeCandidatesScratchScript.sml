Theory o2LoadElimCalleeCandidatesScratch
Ancestors
  loadElimRoundComposition loadElimDefs loadElimRoundNames loadElimSites
  loadElimPaddedNoncall loadElimMemoryRel o1PassLift contextCodegenRel
  venomExecSemantics venomWf venomInst stateEquiv passSimulationDefs
  pointerConfinedDefs o2DynRootsDefs pred_set list passSimulationProofs passSimulationProps
  loadElimPaddedCalls loadElimOccurrence loadElimOccurrenceInvariants loadElimResultComposition
  stepWriteFootprintRun venomExecProofs venomExecProps loadElimRoundHistory cfgTransformProofs

val supplied_context_premises = “
  MAP (\fn. fn.fn_name) C.ctx_functions = MAP (\fn. fn.fn_name) C'.ctx_functions /\
  EVERY (\fn. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn)) C.ctx_functions /\
  (!name f. lookup_function name C.ctx_functions = SOME f ==>
     ?f' su R. lookup_function name C'.ctx_functions = SOME f' /\
       f' = FST (load_elim_function_supplied su f) /\ le_round_name_bound f f su /\
       wf_function f /\ fn_inst_wf f /\ wf_ssa f /\ first_block_no_phi f /\
       FINITE R /\ affine_pointer_ops f R /\
       (!inst out rest.
          MEM inst (fn_insts f) /\
          (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/ inst.inst_opcode = BUMP) /\
          inst.inst_outputs = out::rest ==> out IN R) /\
       non_mem_addr_ok f R /\ non_ptr_store_ok f R) /\
  (!f cs. MEM f C.ctx_functions /\ fn_entry_state f cs /\
          fn_entry_inv (raw_reachable vs) C f cs ==>
     le_sites_ok C f cs)
”;

val candidate_B = “
  ^supplied_context_premises ==>
  !n name f f' cs ds k.
    k < n /\ lookup_function name C.ctx_functions = SOME f /\
    lookup_function name C'.ctx_functions = SOME f' /\
    fn_entry_state f cs /\ fn_entry_inv (raw_reachable vs) C f cs /\
    le_padded_control {} cs ds /\
    (cs.vs_call_ctx.cc_static ==>
       !j u. run_blocks j C f cs <> Abort ExHalt_abort u) ==>
    lift_result (padded_exec_equiv UNIV) (padded_exec_equiv UNIV)
      (padded_exec_equiv UNIV)
      (run_blocks k C f cs) (run_blocks k C' f' ds)
”;

val _ = List.app (fn (label, statement) =>
  (print (label ^ " free variables:\n");
   List.app (fn v =>
     print (fst (dest_var v) ^ " : " ^ type_to_string (type_of v) ^ "\n"))
     (free_vars statement);
   print (label ^ " resolved constants:\n");
   List.app (fn (thy, name) => print (thy ^ "$" ^ name ^ "\n"))
     (Lib.mk_set (map (fn {Thy, Name, ...} => (Thy, Name))
       (map dest_thy_const (find_terms is_const statement))))))
  [("B", candidate_B)];

Triviality le_same_body_callee_start:
  le_padded_control {} s t /\
  EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn) /\
  EVERY (\f. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts f)) C.ctx_functions ==>
  lift_result (padded_exec_equiv UNIV) (padded_exec_equiv UNIV) (padded_exec_equiv UNIV)
    (run_blocks k C fn s) (run_blocks k C fn t)
Proof
  strip_tac >>
  `le_padded_control {} t s` by fs[le_padded_control_def, padded_exec_equiv_sym] >>
  mp_tac (Q.INST [`fuel` |-> `k`] le_padded_run_blocks) >>
  mp_tac (Q.INST [`fuel` |-> `k`, `s` |-> `t`, `t` |-> `s`] le_padded_run_blocks) >>
  simp[] >>
  Cases_on `run_blocks k C fn s` >> Cases_on `run_blocks k C fn t` >>
  simp[lift_result_def, le_padded_control_def, le_padded_full_weaken]
QED

Triviality le_invoke_original_entry:
  wf_function fn /\ le_occ_prefix C fn s0 es i s /\
  fn_entry_inv (raw_reachable vs) C fn s0 /\
  (s0.vs_call_ctx.cc_static ==> !j u. run_blocks j C fn s0 <> Abort ExHalt_abort u) /\
  i.inst_opcode = INVOKE /\ decode_invoke i = SOME (name,ops) /\
  lookup_function name C.ctx_functions = SOME f /\ eval_operands ops s = SOME args /\
  setup_callee f args s = SOME c ==>
  fn_entry_state f c /\ fn_entry_inv (raw_reachable vs) C f c /\
  (c.vs_call_ctx.cc_static ==> !j u. run_blocks j C f c <> Abort ExHalt_abort u)
Proof
  strip_tac >> conj_tac >- metis_tac[setup_callee_fn_entry_state] >>
  conj_tac
  >- (irule raw_reachable_callee_entry >>
      `frame_reach C fn s0 i s` by metis_tac[le_occ_prefix_forget] >>
      `raw_reachable vs C fn i s` by
        metis_tac[frame_reach_raw_reachable, fn_entry_inv_def] >>
      metis_tac[]) >>
  `s.vs_call_ctx = s0.vs_call_ctx` by metis_tac[le_occ_prefix_call_ctx] >>
  `c.vs_call_ctx = s.vs_call_ctx` by gvs[setup_callee_def, AllCaseEqs()] >>
  rpt strip_tac >>
  `step_inst j C i s = Abort ExHalt_abort u` by simp[step_inst_def] >>
  drule_all le_occ_prefix_abort_run_blocks >> metis_tac[]
QED

Triviality le_invoke_aligned_original:
  wf_function original /\ wf_function fn /\ le_round_body_rewrites original fn /\
  (!ob bb. MEM ob original.fn_blocks /\ MEM bb fn.fn_blocks /\ ob.bb_label = bb.bb_label ==>
    LENGTH ob.bb_instructions <= LENGTH bb.bb_instructions) /\
  le_occ_prefix C original s0 oes oi os /\ le_round_position original fn H os s /\
  DISJOINT H (set (fn_all_vars original)) /\ active_inst fn i s /\
  i.inst_opcode = INVOKE /\ decode_invoke i = SOME (name,ops) ==>
  oi = i /\ eval_operands ops os = eval_operands ops s
Proof
  strip_tac >>
  `active_inst original oi os` by metis_tac[le_occ_prefix_active] >>
  `oi = i` by
    (match_mp_tac (Q.INST [`G` |-> `H`, `fn` |-> `fn`, `original` |-> `original`,
       `os` |-> `os`, `s` |-> `s`] le_round_unchanged_access_at_position) >>
     rpt conj_tac >> FIRST [first_assum ACCEPT_TAC,
       (qexistsl_tac [`bb`, `tb`] >> simp[]), simp[MEM]]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  match_mp_tac (Q.SPEC `ops` (Q.INST [`V` |-> `H`, `s` |-> `os`, `t` |-> `s`]
    le_padded_operands_agreement)) >>
  conj_tac >- fs[le_padded_control_normalized] >>
  `?b. MEM b original.fn_blocks /\ MEM oi b.bb_instructions` by
    (mp_tac (Q.INST [`fn` |-> `original`, `i` |-> `oi`, `s` |-> `os`]
       le_active_inst_lookup) >> simp[] >> metis_tac[lookup_block_MEM, EL_MEM]) >>
  qpat_x_assum `decode_invoke i = _` mp_tac >>
  simp[decode_invoke_def, AllCaseEqs()] >> rpt strip_tac >>
  `MEM (Var v) oi.inst_operands` by fs[MEM] >>
  `v IN set (fn_all_vars original)` by metis_tac[inst_operand_var_in_fn_all_vars] >>
  qpat_x_assum `le_padded_control H _ _` mp_tac >>
  simp[le_padded_control_normalized, padded_exec_equiv_def] >>
  metis_tac[IN_DISJOINT]
QED

Theorem le_load_elim_callee_lift:
  ^candidate_B
Proof
  strip_tac >> rpt gen_tac >>
  map_every qid_spec_tac [`ds`, `cs`, `f'`, `f`, `name`, `k`] >>
  completeInduct_on `k` >> rpt gen_tac >> strip_tac >>
  qpat_assum `!name f. lookup_function name C.ctx_functions = SOME f ==> _`
    (drule_then (qx_choosel_then [`out`, `su`, `R`] strip_assume_tac)) >>
  `out = f'` by metis_tac[optionTheory.SOME_11] >>
  pop_assum SUBST_ALL_TAC >>
  `MEM f C.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts f)` by
    (qpat_assum `EVERY _ C.ctx_functions` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
     disch_then (qspec_then `f` mp_tac) >> simp[EVERY_MEM]) >>
  `le_sites_ok C f cs` by metis_tac[] >>
  mp_tac (Q.INST [`fn` |-> `f`, `s` |-> `cs`, `su` |-> `su`, `R` |-> `R`]
    le_load_elim_supplied_stage) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_assum `f' = FST (load_elim_function_supplied su f)`
    (fn th => REWRITE_TAC [GSYM th]) >>
  disch_then (CONJUNCTS_THEN2 assume_tac (qx_choose_then `H` strip_assume_tac)) >>
  `lift_result (padded_exec_equiv UNIV) (padded_exec_equiv UNIV) (padded_exec_equiv UNIV)
    (run_blocks k C f cs) (run_blocks k C f' cs)` by
    (match_mp_tac (Q.SPECL [`le_padded_control H`, `padded_exec_equiv UNIV`,
       `padded_exec_equiv H`, `padded_exec_equiv UNIV`,
       `padded_exec_equiv UNIV`, `padded_exec_equiv UNIV`] lift_result_mono_proof) >>
     simp[le_padded_control_def] >> metis_tac[le_padded_exec_widen, SUBSET_UNIV]) >>
  let val trans = Q.SPEC `UNIV:string set` padded_exec_equiv_trans in
    match_mp_tac (MATCH_MP lift_result_trans (CONJ trans trans))
  end >>
  qexists_tac `run_blocks k C f' cs` >> conj_tac >- first_assum ACCEPT_TAC >>
  match_mp_tac (Q.SPECL [`le_padded_control {}:venom_state->venom_state->bool`,
    `padded_exec_equiv UNIV`, `padded_exec_equiv UNIV`, `padded_exec_equiv UNIV`]
    lift_result_mono) >> rpt conj_tac
  >- simp[le_padded_control_def, padded_exec_equiv_def] >- simp[] >>
  match_mp_tac (Q.INST [`ex` |-> `mem_check_exempt`, `original` |-> `f`, `H` |-> `H`] le_round_context_replay) >>
  qpat_x_assum `le_round_closure f f' _` strip_assume_tac >>
  `!ob bb. MEM ob f.fn_blocks /\ MEM bb f'.fn_blocks /\ ob.bb_label = bb.bb_label ==>
    LENGTH ob.bb_instructions <= LENGTH bb.bb_instructions` by
    (qpat_assum `le_round_points f f'` mp_tac >> metis_tac[]) >>
  rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, ALL_TAC]
  >- suspend "invoke" >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  match_mp_tac (Q.INST [`original` |-> `f`, `fn` |-> `f'`,
    `H` |-> `H`, `oi` |-> `oi`, `os` |-> `os`] le_round_same_body_exempt) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Resume le_load_elim_callee_lift[invoke]:
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  match_mp_tac (Q.INST [`V` |-> `{}:string set`, `s` |-> `s`, `t` |-> `t`]
    le_padded_invoke_step_between) >>
  rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, ALL_TAC]
  >- (rpt strip_tac >> match_mp_tac (Q.SPEC `ops` (Q.INST [`V` |-> `{}:string set`,
        `s` |-> `s`, `t` |-> `t`] le_padded_operands_agreement)) >>
      fs[le_padded_control_normalized, padded_exec_equiv_def])
  >- (qx_gen_tac `callee` >> strip_tac >>
      Cases_on `lookup_function callee C'.ctx_functions` >> simp[] >>
      `MEM callee (MAP (\fn. fn.fn_name) C'.ctx_functions)` by
        metis_tac[lookup_function_mem] >>
      `~MEM callee (MAP (\fn. fn.fn_name) C.ctx_functions)` by
        metis_tac[lookup_function_not_mem] >> metis_tac[]) >>
  qx_genl_tac [`callee`, `ops`, `g`] >> strip_tac >>
  qpat_assum `!name f. lookup_function name C.ctx_functions = SOME f ==> _`
    (qspecl_then [`callee`, `g`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choosel_then [`g'`, `su'`, `R'`] strip_assume_tac) >>
  qexists_tac `g'` >> conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- simp[le_supplied_entry_label] >>
  rpt gen_tac >> strip_tac >>
  `oi = i /\ eval_operands ops os = SOME args` by
    (mp_tac (Q.INST [`original` |-> `f`, `fn` |-> `f'`, `H` |-> `H`,
      `s0` |-> `cs`, `name` |-> `callee`] le_invoke_aligned_original) >>
     impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >> simp[]) >>
  `?c0. setup_callee g args os = SOME c0 /\ le_padded_control {} c c0` by
    (irule le_padded_setup_total >> qexistsl [`H`, `s`] >>
     fs[le_padded_control_normalized] >> metis_tac[padded_exec_equiv_sym]) >>
  pop_assum strip_assume_tac >>
  mp_tac (Q.INST [`fn` |-> `f`, `s0` |-> `cs`, `s` |-> `os`,
    `f` |-> `g`, `i` |-> `oi`, `es` |-> `oes`,
    `name` |-> `callee`, `c` |-> `c0`] le_invoke_original_entry) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
  strip_tac >>
  `le_padded_control {} c0 d` by
    (fs[le_padded_control_def] >> metis_tac[padded_exec_equiv_sym, padded_exec_equiv_trans]) >>
  let val trans = Q.SPEC `UNIV:string set` padded_exec_equiv_trans in
    match_mp_tac (MATCH_MP lift_result_trans (CONJ trans trans))
  end >> qexists_tac `run_blocks k' C g c0` >> conj_tac
  >- (match_mp_tac le_same_body_callee_start >>
      `MEM g C.ctx_functions` by metis_tac[lookup_function_MEM] >>
      qpat_assum `EVERY _ C.ctx_functions` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
      disch_then (qspec_then `g` mp_tac) >> simp[EVERY_MEM]) >>
  qpat_assum `!m. m < k ==> _` (qspec_then `k'` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`callee`, `g`, `g'`, `c0`, `d`] mp_tac) >>
  simp[] >> decide_tac
QED
Finalise le_load_elim_callee_lift
