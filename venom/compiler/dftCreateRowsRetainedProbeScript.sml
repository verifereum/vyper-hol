Theory dftCreateRowsRetainedProbe
Ancestors
  dftCreateHaltBlockFacts dftCreateHaltBlockProbe dftGasInvCrossingProbe
  dftGasOracleDefs dftRunRel dftDefs o1PassContract contextCodegenRel lowerDloadDefs unitTransformDefs
  decodeAbortDefs venomExecSemantics venomInst venomState venomCallOracleDefs extCallOracle
  finite_map list words
Libs
  wordsLib

val source = ``probe_fn probe_d``;
val target = ``dft_fn ^source``;
val source_bb = ``probe_bb probe_d``;
val target_bb = ``HD (^target).fn_blocks``;
val c7 = ``probe_ctx ^source``;
val c8 = ``probe_ctx ^target``;
val create = ``HD probe_d``;
val read = ``EL 1 probe_d``;
val base_state = ``probe_initial F``;
val request = ``venom_create_request ^base_state 0w 0w 0w NONE``;
val initial = ``^base_state with vs_outcomes := [failed_outcome ^request]``;
val orc = ``(K 0w : ((num # num) list # num # num) -> 256 word)``;
val step = EVAL ``ev_step ^orc [] 1 0 ^c7 ^create ^initial``;
val (tag, post) = dest_comb (rhs (concl step));
val () = if same_const tag ``OK`` then () else raise Fail "CREATE did not return OK";
val u = ``^post with vs_inst_idx := SUC (^initial).vs_inst_idx``;

Triviality target_visit:
  ev_reachable ^orc ^initial ^c8 [] 1 ^target ^read ^initial
Proof
  irule ev_reachable_entry >>
  rpt conj_tac
  >- (qexists_tac `"entry"` >> EVAL_TAC)
  >- (EVAL_TAC >> simp[])
  >- (qexists_tac `"entry"` >> conj_tac >- (EVAL_TAC >> simp[]) >>
      pure_rewrite_tac[enters_block_def] >>
      qexistsl_tac [`^target_bb`, `^initial`] >> EVAL_TAC)
QED

Triviality create_visit:
  ev_reachable ^orc ^initial ^c7 [] 1 ^source ^create ^initial
Proof
  irule ev_reachable_entry >>
  rpt conj_tac
  >- (qexists_tac `"entry"` >> EVAL_TAC)
  >- (EVAL_TAC >> simp[])
  >- (qexists_tac `"entry"` >> conj_tac >- (EVAL_TAC >> simp[]) >>
      pure_rewrite_tac[enters_block_def] >>
      qexistsl_tac [`^source_bb`, `^initial`] >> EVAL_TAC)
QED

Triviality source_visit:
  ev_reachable ^orc ^initial ^c7 [] 1 ^source ^read ^u
Proof
  irule ev_reachable_next >> conj_tac >- (EVAL_TAC >> simp[]) >>
  qexistsl_tac [`0`, `^create`] >> simp[create_visit, step] >> EVAL_TAC >> simp[]
QED

Triviality retained_premises:
  (LIST_REL (\fn fn'. fn' = dft_fn fn) (^c7).ctx_functions (^c8).ctx_functions /\
  LIST_REL dft_fn_rel (^c7).ctx_functions (^c8).ctx_functions /\
  (^c8).ctx_entry = (^c7).ctx_entry /\ o1_ctx_shape ^c7 /\
  ctx_labels_bound ^c7 (^initial).vs_labels /\ o1_initial_state_ok ^initial /\
  (^initial).vs_fmp = (^initial).vs_initial_fmp /\ code_layout_valid ^initial /\
  ev_reachable ^orc ^initial ^c7 [] 1 ^source ^read ^u /\
  ev_reachable ^orc ^initial ^c8 [] 1 ^target ^read ^initial /\
  ^target = dft_fn ^source /\ (^u).vs_current_bb = (^initial).vs_current_bb /\
  inv_memory_observation (^read).inst_opcode /\ (^read).inst_opcode <> DRET) = T
Proof
  simp[probe_shapes, source_visit, target_visit] >>
  simp[probe_ctx_def, mk_venom_context_def] >>
  rpt conj_tac
  >~ [`dft_fn_rel _ _`] >- (irule probe_dft_fn_rel >> simp[]) 
  >~ [`ctx_labels_bound _ _`] >-
    (simp[ctx_labels_bound_def] >> EVAL_TAC >> rpt strip_tac >> gvs[] >> EVAL_TAC)
  >~ [`code_layout_valid _`] >-
    (simp[code_layout_valid_def] >> conj_tac >- (EVAL_TAC >> simp[]) >>
     simp[wordsTheory.dimword_def] >> EVAL_TAC) >>
  EVAL_TAC
QED

Triviality retained_conclusion:
  ((!op. MEM op (^read).inst_operands ==> eval_operand op ^u = eval_operand op ^initial) /\
   (^u).vs_initial_fmp = (^initial).vs_initial_fmp /\
   (^u).vs_requests = (^initial).vs_requests /\
   (decode_read_at ^source ^read ^u ==> decode_read_at ^target ^read ^initial)) = F
Proof
  `(^u).vs_requests = [^request] /\ (^initial).vs_requests = []` by EVAL_TAC >> simp[]
QED

val () = print ("retained premises: " ^ term_to_string (rhs (concl retained_premises)) ^ "\n");
val () = print ("retained conclusion: " ^ term_to_string (rhs (concl retained_conclusion)) ^ "\n");
