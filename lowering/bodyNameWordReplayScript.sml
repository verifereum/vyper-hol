(* The local read and the unmarked MLOAD used in word-Name simulation. *)
Theory bodyNameWordReplay
Ancestors
  stateRelProj loweringStateRelDefs bodyPtrDefs entryDecodeStaticProps
  representationCleanPtr valueEncodingProps venomState words
  fragGasSeqPtr fragGasOriginPtr fragExec exprPtrCtorImmStore
  instMemFrontier wordLoadStorePtr venomInst venomExecSemantics
  unitTransformDefs exprSimProps memSafeRun list

Theorem name_word_local_load:
  stmt_state_rel H ctx func cenv cx es s /\
  ghost_inv_at D lo d cenv cx es G tn s /\
  lookup_scopes id es.scopes = SOME entry /\
  FLOOKUP cenv.ce_vars id = SOME (PtrVar (Var p) sz) /\
  is_word_type ann /\ evaluate_type (get_tenv cx) ann = SOME entry.type /\
  value_has_type entry.type entry.value ==>
  ?w. lookup_var p s = SOME w /\ ptr_covers G tn p s 32 /\
      w2n w + 32 <= s.vs_alloca_next /\
      mload (w2n w) s = typed_val_to_w256 entry.type entry.value /\
      (!i. w2n w <= i /\ i < w2n w + 32 ==> i NOTIN tn.t_mem)
Proof
  strip_tac >> drule stmt_state_rel_local_ptrs_alloca >> strip_tac >>
  `type_memory_size entry.type = 32` by metis_tac[word_type_memory_size] >>
  `?w. lookup_var p s = SOME w /\ 32 <= sz /\
       w2n w + 32 <= s.vs_alloca_next` by
    (qpat_assum `local_ptrs_rel _ _ _ _`
      (strip_assume_tac o REWRITE_RULE [local_ptrs_rel_def]) >>
     first_x_assum drule_all >> strip_tac >> qexists_tac `w` >> simp[] >> decide_tac) >>
  `ptr_covers G tn p s sz /\
   (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
      val_in_memory entry.type entry.value (w2n w) mem)` by
    (qpat_assum `ghost_inv_at _ _ _ _ _ _ _ _ _`
      (strip_assume_tac o REWRITE_RULE [ghost_inv_at_def]) >>
     first_x_assum drule_all >> simp[]) >>
  `!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
    mem_word_at (w2n w) mem = typed_val_to_w256 entry.type entry.value` by
    metis_tac[val_in_memory_word_type] >>
  drule robust_mem_word_at_clean >> strip_tac >>
  qexists_tac `w` >> simp[] >>
  conj_tac >- fs[ptr_covers_def] >>
  metis_tac[mem_word_at_eq_mload, mem_agree_outside_def]
QED

Theorem word_mload_unmarked_path:
  inst = mk_inst iid MLOAD [Var p] [out] /\
  ~s.vs_halted /\ ~u.vs_halted /\
  lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\
  lookup_var p s = SOME w /\ w2n w + 32 <= s.vs_alloca_next /\
  step_inst_base inst s = OK u /\ ptr_covers G tn p s 32 /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) ==>
  gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) []
    (OK (u with vs_inst_idx := SUC s.vs_inst_idx),
     step_prov PG G inst u,step_taint inst s u tn)
Proof
  strip_tac >>
  `inst_mem_below_frontier inst s` by
    simp[below_frontier_MLOAD, eval_operand_def] >>
  `ptr_inst_ok D lo 0 ctx func G tn inst s` by
    (simp[] >> irule ptr_inst_ok_mload_lo >> simp[]) >>
  drule_at (Pat `ptr_inst_ok _ _ _ _ _ _ _ _ _`) straight_line_origin_ptr_edge >>
  simp[mk_inst_def, is_terminator_def, inst_dload_in_section_def,
       dalloca_no_wrap_def] >>
  disch_then (qspecl_then [`explicit`, `PG`] assume_tac) >>
  once_rewrite_tac[GSYM APPEND_NIL] >>
  irule (cj 2 gas_origin_ptr_path_rules) >>
  pure_rewrite_tac[APPEND_NIL] >>
  goal_assum (drule_at Any) >> simp[gas_origin_ptr_path_rules]
QED
