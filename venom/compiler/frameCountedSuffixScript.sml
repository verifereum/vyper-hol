Theory frameCountedSuffix
Ancestors
  frameCountedExecution frameCountedPrefix frameExecutionPrefix contextCodegenRel
  frameFiniteControl frameFiniteExecution
  lowerDloadPtrRawReachable venomExecSemantics venomExecProofs venomInstProofs venomState
  venomInst venomWf venomRetProps callLayoutDefs arithmetic

Definition counted_frame_suffix_def:
  counted_frame_suffix C fn s r fuel <=>
    ?bb cost.
      lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      cost <= fuel /\
      ((counted_block C bb s r cost /\ (!post. r <> OK post)) \/
       ?post rest. counted_block C bb s (OK post) cost /\ ~post.vs_halted /\
         counted_run C fn post r rest /\ rest <= fuel)
End

Triviality counted_suffix_enters:
  enters_block fn entry s /\ counted_frame_suffix C fn s r fuel ==>
  ?cost. counted_run C fn entry r cost /\ cost <= SUC fuel
Proof
  simp[enters_block_def, counted_frame_suffix_def] >> strip_tac >>
  `s_phi.vs_current_bb = entry.vs_current_bb` by
    metis_tac[eval_phis_preserves_current_bb] >>
  gvs[] >- metis_tac[counted_step_run_exit, LESS_EQ_MONO] >>
  qexists_tac `SUC (MAX cost rest)` >> simp[MAX_LE] >>
  metis_tac[counted_step_run_next]
QED

Triviality counted_next_suffix:
  ALL_DISTINCT (fn_labels fn) /\ active_inst fn i s /\
  ~is_terminator i.inst_opcode /\ counted_step C i s (OK post) cost /\
  cost <= fuel /\
  counted_frame_suffix C fn (post with vs_inst_idx := SUC s.vs_inst_idx) r fuel ==>
  counted_frame_suffix C fn s r fuel
Proof
  strip_tac >>
  `step_inst fuel C i s = OK post` by
    metis_tac[cj 1 counted_execution_realizable] >>
  `post.vs_current_bb = s.vs_current_bb` by
    metis_tac[step_preserves_control_flow] >>
  drule_all active_inst_block_lookup >> strip_tac >>
  gvs[counted_frame_suffix_def] >>
  qexists_tac `MAX cost cost'` >> simp[MAX_LE] >>
  metis_tac[counted_step_block_next]
QED

Triviality counted_block_suffix:
  ALL_DISTINCT (fn_labels fn) /\ active_inst fn i s /\ is_terminator i.inst_opcode /\
  counted_step C i s (OK post) cost /\ cost <= SUC fuel /\ ~post.vs_halted /\
  enters_block fn post s' /\ counted_frame_suffix C fn s' r fuel ==>
  counted_frame_suffix C fn s r (SUC fuel)
Proof
  strip_tac >> drule_all active_inst_block_lookup >> strip_tac >>
  drule_all counted_suffix_enters >> strip_tac >>
  simp[counted_frame_suffix_def] >> qexists_tac `cost` >> simp[] >>
  disj2_tac >> metis_tac[counted_step_block_term]
QED

Theorem counted_execution_prefix_suffix:
  !C fn entry i s initial fuel.
    counted_execution_prefix C fn entry i s initial fuel ==>
    ALL_DISTINCT (fn_labels fn) ==>
    !r. counted_frame_suffix C fn s r fuel ==>
      ?cost. counted_run C fn entry r cost /\ cost <= initial
Proof
  ho_match_mp_tac counted_execution_prefix_ind >> rpt conj_tac >> rpt strip_tac
  >- metis_tac[counted_suffix_enters]
  >- metis_tac[counted_next_suffix] >>
  metis_tac[counted_block_suffix]
QED

Theorem counted_terminal_block_suffix:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  exec_block fuel C bb s = r /\
  ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) ==>
  counted_frame_suffix C fn s r fuel
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `(!post. r <> OK post) /\ (!e. r <> Error e)` by
    (qpat_assum `(?post. r = Halt post) \/ _` strip_assume_tac >> simp[]) >>
  `finite_block C bb s r` by (simp[finite_block_iff] >> metis_tac[]) >>
  drule (cj 2 finite_execution_counted) >> strip_tac >>
  simp[counted_frame_suffix_def] >>
  qexists_tac `n` >> simp[] >>
  metis_tac[cj 2 counted_execution_minimal]
QED

Theorem counted_execution_prefix_terminal:
  counted_execution_prefix C fn entry i s initial fuel /\
  ALL_DISTINCT (fn_labels fn) /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  exec_block fuel C bb s = r /\
  ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) ==>
  run_blocks initial C fn entry = r
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all_then assume_tac counted_terminal_block_suffix >>
  mp_tac (Q.SPECL [`C`,`fn`,`entry`,`i`,`s`,`initial`,`fuel`]
    counted_execution_prefix_suffix) >>
  asm_rewrite_tac[] >> disch_then (qspec_then `r` mp_tac) >>
  asm_rewrite_tac[] >> strip_tac >>
  metis_tac[cj 3 counted_execution_realizable]
QED

Theorem counted_execution_prefix_invoke_terminal:
  counted_execution_prefix C fn entry i s initial fuel /\
  ALL_DISTINCT (fn_labels fn) /\
  i.inst_opcode = INVOKE /\ decode_invoke i = SOME (name,ops) /\
  lookup_function name C.ctx_functions = SOME callee /\
  eval_operands ops s = SOME args /\ setup_callee callee args s = SOME cs /\
  run_blocks fuel C callee cs = r /\
  ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) ==>
  run_blocks initial C fn entry = r
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `active_inst fn i s` by
    metis_tac[counted_execution_prefix_erases, execution_prefix_active] >>
  drule_all active_inst_block_lookup >> strip_tac >>
  `step_inst fuel C i s = r` by
    (qpat_assum `(?post. r = Halt post) \/ _` strip_assume_tac >>
     simp[Once step_inst_def]) >>
  `exec_block fuel C bb s = r` by
    (qpat_assum `(?post. r = Halt post) \/ _` strip_assume_tac >>
     simp[Once exec_block_def]) >>
  drule_all_then ACCEPT_TAC counted_execution_prefix_terminal
QED
