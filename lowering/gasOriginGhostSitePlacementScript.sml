Theory gasOriginGhostSitePlacement
Ancestors
  fragGasOrigin fragGasOriginPtr ghostSitePlacement ptrSafeRun ptrDiscipline
  venomMemProps venomMemDefs venomExecProofs venomExecSemantics
  ctxLookupAgreeHelpers venomFnInstsProofs venomMemProofs
  fragGasFocus frameActivationSeparation
  fragGasSeqPtr exprLoweringProps instIdxIndep runtimeProvenanceSources
  venomState venomInst fragExec finite_map list arithmetic
  callLayoutDefs unitShapeDefs venomWf venomInstProofs

Theorem ghost_sites_placed_ghost_step[local]:
  ghost_sites_placed ctx G s /\ alloca_inv s /\
  step_inst fuel ctx inst s = OK t /\
  (inst.inst_opcode = DALLOCA ==>
     ctx_has_dalloca ctx /\ allocas_below_fmp s) /\
  (inst.inst_opcode = PARAM ==>
     !b sz. MEM (SOME (b,sz)) PG ==> b + sz <= s.vs_alloca_next \/
       (ctx_has_dalloca ctx /\ w2n s.vs_initial_fmp <= b)) ==>
  ghost_sites_placed ctx (FST (ghost_step fuel ctx PG G tn inst s)) t
Proof
  strip_tac >> Cases_on `inst.inst_opcode = INVOKE`
  >- (`ghost_sites_placed ctx G t` by
        (drule_all step_inst_alloca_frontier >> strip_tac >>
         drule step_inst_initial_fmp >> strip_tac >>
         metis_tac[ghost_sites_placed_mono]) >>
      qpat_x_assum `step_inst _ _ _ _ = OK _` mp_tac >>
      simp[Once step_inst_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
      drule_all ghost_step_invoke >> simp[ghost_sites_placed_restrict]) >>
  drule_all ghost_step_non_invoke >> strip_tac >> simp[] >>
  Cases_on `inst.inst_opcode = PARAM`
  >- metis_tac[ghost_sites_placed_step_prov] >>
  `step_prov PG G inst t = step_prov [] G inst t` by
    simp[step_prov_def, out_prov_def] >>
  simp[] >> irule ghost_sites_placed_step_prov >> simp[] >> metis_tac[]
QED

Theorem gas_origin_edge_ghost_sites_placed[local]:
  gas_origin_ptr_edge (D,lo,explicit,ctx,fn,PG) (s,G,tn) marks (OK t,H,u) /\
  MEM fn ctx.ctx_functions /\ alloca_inv s /\ ghost_sites_placed ctx G s /\
  (!bb inst. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    get_instruction bb s.vs_inst_idx = SOME inst /\ inst.inst_opcode = PARAM ==>
     !b sz. MEM (SOME (b,sz)) PG ==> b + sz <= s.vs_alloca_next \/
       (ctx_has_dalloca ctx /\ w2n s.vs_initial_fmp <= b)) ==>
  alloca_inv t /\ ghost_sites_placed ctx H t /\
  s.vs_alloca_next <= t.vs_alloca_next /\ t.vs_initial_fmp = s.vs_initial_fmp
Proof
  strip_tac >> drule gas_origin_ptr_edge_common_fuel >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (qx_choosel_then [`fuel`, `bb`, `inst`, `middle`]
      (fn th => let val cases :: rev_frames = rev (CONJUNCTS th)
                in map_every assume_tac (rev rev_frames) >> strip_assume_tac cases end))) >>
  rpt (qpat_x_assum `revert_forward_at _ _ \/ _` kall_tac) >>
  gvs[exit_result_def] >>
  rpt (qpat_x_assum `OK _ = step_inst _ _ _ _` (assume_tac o SYM)) >>
  gvs[exit_result_def] >>
  imp_res_tac step_inst_alloca_frontier >>
  imp_res_tac alloca_inv_step_inst >> imp_res_tac step_inst_initial_fmp >>
  imp_res_tac eval_phis_preserves_alloca_fields >>
  imp_res_tac eval_phis_initial_fmp
  >~ [`(H,u) = ghost_step _ _ _ _ _ _ _`]
  >- (`inst.inst_opcode = DALLOCA ==> ctx_has_dalloca ctx` by
        (strip_tac >> simp[ctx_has_dalloca_def, EXISTS_MEM] >>
         qexists_tac `fn` >> simp[] >> qexists_tac `inst` >> simp[] >>
         simp[fn_insts_def] >> irule mem_fn_insts_blocks >> qexists_tac `bb` >>
         fs[get_instruction_def] >> metis_tac[lookup_block_MEM, EL_MEM]) >>
      `ghost_sites_placed ctx (FST (ghost_step fuel ctx PG G tn inst s)) t'` by
        (irule ghost_sites_placed_ghost_step >>
         drule ptr_safe_step_inst_ok >>
         simp[ptr_inst_ok_def] >>
         metis_tac[]) >>
      qpat_assum `(H,u) = ghost_step _ _ _ _ _ _ _`
        (fn th => qpat_x_assum `ghost_sites_placed _ (FST _) _`
          (assume_tac o SIMP_RULE (srw_ss()) [GSYM th])) >>
      simp[alloca_inv_set_inst_idx])
  >~ [`eval_phis _ _ = OK _`]
  >- (rename1 `eval_phis mid target.bb_instructions = OK entered` >>
      `ghost_sites_placed ctx G entered` by
        (irule ghost_sites_placed_mono >> qexists_tac `s` >> simp[]) >>
      `ghost_sites_placed ctx (entry_prov fn mid G) entered` by
        metis_tac[ghost_sites_placed_entry_prov] >>
      `alloca_inv entered` by
        (fs[alloca_inv_def, alloca_next_valid_def, allocas_non_overlapping_def] >>
         metis_tac[]) >>
      simp[alloca_inv_set_inst_idx]) >>
  fs[jump_to_def, ghost_sites_placed_def, alloca_inv_def,
     alloca_next_valid_def, allocas_non_overlapping_def] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

(* Only executed PARAMs can introduce sites from PG. A successful prefix,
   its next edge and the remaining suffix identify such an instruction. *)
Theorem gas_origin_ptr_path_ghost_sites_placed_at_params:
  gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG) (s,G,tn) marks (OK t,H,u) /\
  MEM fn ctx.ctx_functions /\ alloca_inv s /\ ghost_sites_placed ctx G s /\
  (!pre q Gq tq one q' Gq' tq' post bb inst.
    gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG) (s,G,tn) pre (OK q,Gq,tq) /\
    gas_origin_ptr_edge (D,lo,explicit,ctx,fn,PG) (q,Gq,tq) one (OK q',Gq',tq') /\
    gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG) (q',Gq',tq') post (OK t,H,u) /\
    marks = pre ++ one ++ post /\
    lookup_block q.vs_current_bb fn.fn_blocks = SOME bb /\
    get_instruction bb q.vs_inst_idx = SOME inst /\ inst.inst_opcode = PARAM ==>
    !b sz. MEM (SOME (b,sz)) PG ==> b + sz <= s.vs_alloca_next \/
      (ctx_has_dalloca ctx /\ w2n s.vs_initial_fmp <= b)) ==>
  alloca_inv t /\ ghost_sites_placed ctx H t /\
  s.vs_alloca_next <= t.vs_alloca_next /\ t.vs_initial_fmp = s.vs_initial_fmp
Proof
  qsuff_tac
    `!cx st marks out. gas_origin_ptr_path cx st marks out ==>
       case (cx, st, out) of
         ((D,lo,explicit,ctx,fn,PG), (s,G,tn), (r,H,u)) =>
         !t. r = OK t /\ MEM fn ctx.ctx_functions /\
           alloca_inv s /\ ghost_sites_placed ctx G s /\
           (!pre q Gq tq one q' Gq' tq' post bb inst.
             gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG)
               (s,G,tn) pre (OK q,Gq,tq) /\
             gas_origin_ptr_edge (D,lo,explicit,ctx,fn,PG)
               (q,Gq,tq) one (OK q',Gq',tq') /\
             gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG)
               (q',Gq',tq') post (OK t,H,u) /\
             marks = pre ++ one ++ post /\
             lookup_block q.vs_current_bb fn.fn_blocks = SOME bb /\
             get_instruction bb q.vs_inst_idx = SOME inst /\ inst.inst_opcode = PARAM ==>
             !b sz. MEM (SOME (b,sz)) PG ==> b + sz <= s.vs_alloca_next \/
               (ctx_has_dalloca ctx /\ w2n s.vs_initial_fmp <= b)) ==>
           alloca_inv t /\ ghost_sites_placed ctx H t /\
           s.vs_alloca_next <= t.vs_alloca_next /\
           t.vs_initial_fmp = s.vs_initial_fmp`
  >- (strip_tac >>
      first_x_assum (qspecl_then [`(D,lo,explicit,ctx,fn,PG)`,
        `(s,G,tn)`, `marks`, `(OK t,H,u)`] mp_tac) >> simp[] >> metis_tac[]) >>
  ho_match_mp_tac gas_origin_ptr_path_strongind >>
  simp[exit_result_def] >> rpt conj_tac >>
  rpt (gen_tac ORELSE disch_then (map_every assume_tac o CONJUNCTS)) >>
  gvs[exit_result_def] >>
  drule_then (assume_tac o CONJUNCT1) gas_origin_ptr_edge_common_fuel >>
  drule gas_origin_edge_ghost_sites_placed >>
  simp[] >> impl_tac
  >- (rpt strip_tac >>
      qpat_assum `!pre q Gq tq one q' Gq' tq' post bb inst. _`
        (qspecl_then [`[]`, `s`, `G`, `tn`, `left`, `mid`, `G1`,
                      `tn1`, `marks`, `bb`, `inst`] mp_tac) >>
      simp[cj 1 gas_origin_ptr_path_rules]) >>
  strip_tac >>
  qpat_assum `_ ==> alloca_inv _ /\ ghost_sites_placed _ _ _ /\ _` mp_tac >>
  simp[] >> impl_tac
  >- (rpt strip_tac >>
      rename1 `gas_origin_ptr_edge _ (q,Gq,tq) edge_marks (OK q',Gq',tq')` >>
      qpat_assum `!pre q Gq tq one q' Gq' tq' post bb inst. _`
        (qspecl_then [`left ++ pre`, `q`, `Gq`, `tq`, `edge_marks`, `q'`,
                      `Gq'`, `tq'`, `post`, `bb`, `inst`] mp_tac) >>
      simp[APPEND_ASSOC] >>
      metis_tac[cj 2 gas_origin_ptr_path_rules, LESS_EQ_TRANS]) >>
  strip_tac >> simp[] >> decide_tac
QED

Theorem gas_origin_ptr_path_ghost_sites_placed:
  gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG) (s,G,tn) marks (OK t,H,u) /\
  MEM fn ctx.ctx_functions /\ alloca_inv s /\ ghost_sites_placed ctx G s /\
  (!b sz. MEM (SOME (b,sz)) PG ==> b + sz <= s.vs_alloca_next \/
     (ctx_has_dalloca ctx /\ w2n s.vs_initial_fmp <= b)) ==>
  alloca_inv t /\ ghost_sites_placed ctx H t /\
  s.vs_alloca_next <= t.vs_alloca_next /\ t.vs_initial_fmp = s.vs_initial_fmp
Proof
  strip_tac >> mp_tac (SPEC_ALL gas_origin_ptr_path_ghost_sites_placed_at_params) >>
  simp[] >> rpt strip_tac >> first_x_assum irule >> simp[]
QED

Theorem gas_origin_ptr_path_empty_ghost_sites_placed:
  gas_origin_ptr_path (D,lo,explicit,ctx,fn,[]) (s,FEMPTY,tn) marks (OK t,H,u) /\
  MEM fn ctx.ctx_functions /\ alloca_inv s ==>
  ghost_sites_placed ctx H t
Proof
  strip_tac >>
  drule gas_origin_ptr_path_ghost_sites_placed >> simp[]
QED

Theorem terminator_step_bb_succs[local]:
  bb_well_formed bb /\ get_instruction bb idx = SOME inst /\
  is_terminator inst.inst_opcode /\
  step_inst_base inst s = OK t /\ ~t.vs_halted ==>
  MEM t.vs_current_bb (bb_succs bb)
Proof
  rw[bb_well_formed_def, get_instruction_def, AllCaseEqs()] >>
  drule_all venomExecProofsTheory.step_inst_base_term_succs >>
  `idx = PRE (LENGTH bb.bb_instructions)` by metis_tac[] >>
  Cases_on `bb.bb_instructions` >> gvs[bb_succs_def, LAST_EL]
QED

Theorem gas_origin_edge_entry_index_increases[local]:
  EVERY bb_well_formed fn.fn_blocks /\ first_block_no_preds fn /\
  gas_origin_edge memory explicit ctx fn s marks (OK t) /\
  t.vs_current_bb = (HD fn.fn_blocks).bb_label ==>
  s.vs_current_bb = (HD fn.fn_blocks).bb_label /\ s.vs_inst_idx < t.vs_inst_idx
Proof
  strip_tac >> qpat_x_assum `gas_origin_edge _ _ _ _ _ _ _` mp_tac >>
  simp[gas_origin_edge_def, exit_result_def] >> strip_tac >> gvs[] >>
  `bb_well_formed bb /\
   ~MEM (HD fn.fn_blocks).bb_label (bb_succs bb)` by
    (fs[first_block_no_preds_def, EVERY_MEM] >> metis_tac[lookup_block_MEM])
  >- (drule_all_then strip_assume_tac step_preserves_control_flow >>
      gvs[] >> decide_tac)
  >- (drule_then assume_tac eval_phis_preserves_current_bb >>
      imp_res_tac is_terminator_not_invoke >>
      fs[step_inst_non_invoke] >>
      drule_all terminator_step_bb_succs >> simp[])
  >- (rename1 `step_inst fuel ctx inst s = OK (jump_to lbl s)` >>
      `step_inst_base inst s = OK (jump_to lbl s)` by
        metis_tac[step_inst_non_invoke] >>
      `~(jump_to lbl s).vs_halted` by simp[jump_to_def] >>
      drule_all terminator_step_bb_succs >> fs[jump_to_def]) >>
  qpat_assum `OK _ = step_inst _ _ _ _` (fn eq =>
    qpat_x_assum `exit_result _`
      (mp_tac o PURE_REWRITE_RULE [GSYM eq, exit_result_def]) >> simp[])
QED

Theorem gas_origin_path_after_entry_index[local]:
  !memory explicit ctx fn s marks r.
    gas_origin_path memory explicit ctx fn s marks r ==>
    !k t. r = OK t /\ EVERY bb_well_formed fn.fn_blocks /\
      first_block_no_preds fn /\
      (s.vs_current_bb = (HD fn.fn_blocks).bb_label ==> k <= s.vs_inst_idx) /\
      t.vs_current_bb = (HD fn.fn_blocks).bb_label ==> k <= t.vs_inst_idx
Proof
  ho_match_mp_tac gas_origin_path_ind >> simp[exit_result_def] >>
  metis_tac[gas_origin_edge_entry_index_increases, LESS_IMP_LESS_OR_EQ, LESS_EQ_TRANS]
QED

(* A path starting at a non-PARAM instruction cannot enter or go back
   to the user PARAM prefix of the first block. *)
Theorem gas_origin_ptr_path_after_params_ghost_sites_placed:
  gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG) (s,G,tn) marks (OK t,H,u) /\
  MEM fn ctx.ctx_functions /\ alloca_inv s /\ ghost_sites_placed ctx G s /\
  EVERY bb_well_formed fn.fn_blocks /\ first_block_no_preds fn /\
  canonical_param_prefix fn /\
  (s.vs_current_bb = (HD fn.fn_blocks).bb_label ==>
    ?inst. get_instruction (HD fn.fn_blocks) s.vs_inst_idx = SOME inst /\
           inst.inst_opcode <> PARAM) ==>
  ghost_sites_placed ctx H t
Proof
  strip_tac >>
  qpat_x_assum `canonical_param_prefix _`
    (qx_choosel_then [`entry`, `rest`, `users`, `fmp`, `retpc`, `body_code`]
       (map_every assume_tac o CONJUNCTS) o REWRITE_RULE [canonical_param_prefix_iff]) >>
  `EVERY (\i. i.inst_opcode <> PARAM) (fmp ++ retpc ++ body_code)` by
    (gvs[no_param_insts_def, EVERY_MEM] >> rpt strip_tac >> gvs[] >>
     res_tac >> fs[is_param_opcode_iff]) >>
  `s.vs_current_bb = entry.bb_label ==> LENGTH users <= s.vs_inst_idx` by
    (strip_tac >> CCONTR_TAC >>
     `s.vs_inst_idx < LENGTH users` by decide_tac >>
     fs[get_instruction_def, EL_APPEND_EQN, EVERY_EL, AllCaseEqs()] >>
     metis_tac[]) >>
  drule gas_origin_ptr_path_ghost_sites_placed_at_params >> simp[] >>
  impl_tac
  >- (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
      rpt gen_tac >> strip_tac >>
      `MEM bb (entry::rest)` by metis_tac[lookup_block_MEM] >>
      `MEM inst bb.bb_instructions` by
        (qpat_assum `get_instruction bb q.vs_inst_idx = SOME inst`
           (mp_tac o REWRITE_RULE [get_instruction_def]) >>
         simp[AllCaseEqs()] >> metis_tac[EL_MEM]) >>
      `bb = entry` by
        (CCONTR_TAC >> fs[no_param_insts_def, EVERY_MEM] >>
         res_tac >> fs[is_param_opcode_iff]) >>
      `q.vs_current_bb = entry.bb_label` by metis_tac[lookup_block_label] >>
      `LENGTH users <= q.vs_inst_idx` by
        (qpat_assum `gas_origin_ptr_path _ (s,G,tn) pre (OK q,Gq,tq)`
           (mp_tac o CONJUNCT1 o MATCH_MP gas_origin_ptr_path_projections) >>
         disch_then (qspecl_then [`LENGTH users`, `q`] mp_tac o
           MATCH_MP gas_origin_path_after_entry_index) >>
         simp[]) >>
      `MEM inst (fmp ++ retpc ++ body_code)` by
        (qabbrev_tac `tail_code = fmp ++ retpc ++ body_code` >>
         `entry.bb_instructions = users ++ tail_code` by
           (simp[Abbr `tail_code`, APPEND_ASSOC]) >>
         `~(q.vs_inst_idx < LENGTH users)` by decide_tac >>
         qpat_assum `get_instruction bb q.vs_inst_idx = SOME inst`
           (mp_tac o PURE_REWRITE_RULE [get_instruction_def]) >>
         qpat_assum `bb = entry` (fn bb_eq =>
           qpat_assum `entry.bb_instructions = users ++ tail_code` (fn code =>
             pure_rewrite_tac [bb_eq, code])) >>
         simp[EL_APPEND_EQN, AllCaseEqs()] >> strip_tac >>
         `q.vs_inst_idx - LENGTH users < LENGTH tail_code` by decide_tac >>
         metis_tac[EL_MEM]) >>
      qpat_assum `EVERY _ (fmp ++ retpc ++ body_code)`
        (mp_tac o Q.SPEC `inst` o REWRITE_RULE [EVERY_MEM]) >>
      simp[]) >>
  simp[]
QED

Theorem gas_origin_ptr_path_fragment_ghost_sites_placed:
  gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG) (s,G,tn) marks (OK t,H,u) /\
  MEM fn ctx.ctx_functions /\ alloca_inv s /\ ghost_sites_placed ctx G s /\
  EVERY bb_well_formed fn.fn_blocks /\ first_block_no_preds fn /\
  canonical_param_prefix fn /\
  (!bb inst. s.vs_current_bb = (HD fn.fn_blocks).bb_label /\
    (s.vs_current_bb <> t.vs_current_bb \/ s.vs_inst_idx <> t.vs_inst_idx) /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    get_instruction bb s.vs_inst_idx = SOME inst ==> inst.inst_opcode <> PARAM) ==>
  ghost_sites_placed ctx H t
Proof
  strip_tac >>
  qpat_assum `gas_origin_ptr_path _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [Once gas_origin_ptr_path_cases, exit_result_def]) >>
  gvs[] >>
  rename1 `gas_origin_ptr_edge _ (s,G,tn) left (OK mid,G1,tn1)` >>
  `gas_origin_edge T explicit ctx fn s left (OK mid)` by
    fs[gas_origin_ptr_edge_def] >>
  `t.vs_current_bb = (HD fn.fn_blocks).bb_label ==>
    s.vs_inst_idx < t.vs_inst_idx` by
    (strip_tac >>
     qpat_assum `gas_origin_ptr_path _ (mid,G1,tn1) _ (OK t,H,u)`
       (mp_tac o CONJUNCT1 o MATCH_MP gas_origin_ptr_path_projections) >>
     disch_then (qspecl_then [`SUC s.vs_inst_idx`,`t`] mp_tac o
       MATCH_MP gas_origin_path_after_entry_index) >>
     simp[] >> impl_tac
     >- (strip_tac >> drule_all gas_origin_edge_entry_index_increases >> simp[]) >>
     decide_tac) >>
  qpat_assum `gas_origin_ptr_path _ (s,G,tn) _ (OK t,H,u)`
    (fn path => irule (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO]
      gas_origin_ptr_path_after_params_ghost_sites_placed) path)) >>
  simp[] >> strip_tac >>
  `s.vs_current_bb <> t.vs_current_bb \/ s.vs_inst_idx <> t.vs_inst_idx` by
    (CCONTR_TAC >> fs[]) >>
  qpat_assum `gas_origin_edge _ _ _ _ s _ _`
    (qx_choosel_then [`fuel`,`bb`,`inst`,`middle`]
      (fn th => map_every assume_tac (List.take (CONJUNCTS th, 2))) o
      CONJUNCT2 o REWRITE_RULE [gas_origin_edge_def]) >>
  `inst.inst_opcode <> PARAM` by
    (qpat_assum `!bb inst. _ ==> inst.inst_opcode <> PARAM`
       (qspecl_then [`bb`,`inst`] mp_tac) >> simp[]) >>
  Cases_on `fn.fn_blocks`
  >- fs[canonical_param_prefix_iff] >>
  gvs[lookup_block_def, FIND_thm] >> qexists_tac `inst` >> simp[]
QED

Theorem gas_origin_ptr_path_intcall_ghost_sites_placed:
  gas_invoke_entry (ctx,caller) s fn entered /\
  ghost_sites_placed ctx G s /\
  gas_origin_ptr_path (D,lo,explicit,ctx,fn,MAP (op_prov G) ops)
    (entered,FEMPTY,tn) marks (OK t,H,u) ==>
  ghost_sites_placed ctx H t
Proof
  strip_tac >>
  drule gas_origin_ptr_path_ghost_sites_placed >>
  simp[] >> impl_tac
  >- (qpat_x_assum `gas_invoke_entry _ _ _ _`
        (strip_assume_tac o REWRITE_RULE [gas_invoke_entry_def]) >>
      drule_then strip_assume_tac setup_callee_allocation_frame >>
      drule_then strip_assume_tac eval_phis_preserves_alloca_fields >>
      drule_then assume_tac eval_phis_initial_fmp >>
      drule_then assume_tac lookup_function_MEM >>
      gvs[] >>
      conj_tac >- (irule alloca_inv_empty >> simp[]) >>
      rpt strip_tac >>
      drule_all ghost_sites_placed_params >> simp[]) >>
  simp[]
QED

Theorem ghost_sites_placed_jump_to[simp]:
  ghost_sites_placed ctx G (jump_to l s) <=> ghost_sites_placed ctx G s
Proof
  simp[ghost_sites_placed_def, jump_to_def]
QED

Theorem ghost_sites_placed_step_base_no_alloca:
  step_inst_base i s = OK t /\ ghost_sites_placed ctx G s /\
  i.inst_opcode <> INVOKE /\ i.inst_opcode <> PARAM /\
  i.inst_opcode <> ALLOCA /\ i.inst_opcode <> DALLOCA ==>
  ghost_sites_placed ctx (step_prov PG G i t) t
Proof
  strip_tac >>
  `t.vs_alloca_next = s.vs_alloca_next /\ t.vs_initial_fmp = s.vs_initial_fmp`
    by metis_tac[step_inst_base_preserves_alloca_next, step_inst_base_initial_fmp] >>
  rw[ghost_sites_placed_def] >>
  drule_all_then strip_assume_tac step_prov_source >>
  fs[ghost_sites_placed_def] >> metis_tac[]
QED

Theorem inst_seq_ptr_ghost_sites_placed:
  !code s G tn t G' tn'.
    inst_seq_ptr D lo ctx fn PG G tn code s G' tn' /\
    run_inst_seq code s = OK t /\ ghost_sites_placed ctx G s /\
    (alloca_inv s \/ EVERY (\i. i.inst_opcode <> ALLOCA /\ i.inst_opcode <> DALLOCA) code) /\
    EVERY (\i. ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
      i.inst_opcode <> PARAM /\ (i.inst_opcode = DALLOCA ==> ctx_has_dalloca ctx)) code ==>
    ghost_sites_placed ctx G' t
Proof
  Induct >> simp[inst_seq_ptr_def, run_inst_seq_def] >>
  rpt gen_tac >>
  Cases_on `step_inst_base h s` >> simp[] >>
  rename1 `step_inst_base h s = OK u` >> strip_tac >>
  `step_inst 0 ctx h s = OK u` by simp[step_inst_non_invoke] >>
  `alloca_inv s ==> alloca_inv u` by metis_tac[alloca_inv_step_inst] >>
  `ghost_sites_placed ctx (step_prov PG G h u) u` by
    (Cases_on `alloca_inv s`
     >- (`step_prov PG G h u = step_prov [] G h u` by
           simp[step_prov_def, out_prov_def] >>
         pop_assum SUBST1_TAC >> irule ghost_sites_placed_step_prov >>
         qexistsl [`0`, `s`] >> fs[ptr_inst_ok_def]) >>
     fs[] >> irule ghost_sites_placed_step_base_no_alloca >> simp[] >>
     qexists_tac `s` >> simp[]) >>
  `alloca_inv u \/ EVERY (\i. i.inst_opcode <> ALLOCA /\ i.inst_opcode <> DALLOCA) code`
    by metis_tac[] >>
  `EVERY (\i. ~is_terminator i.inst_opcode) code` by fs[EVERY_MEM] >>
  first_x_assum (qspecl_then [`u with vs_inst_idx := SUC s.vs_inst_idx`,
    `step_prov PG G h u`, `step_taint h s u tn`,
    `t with vs_inst_idx := SUC s.vs_inst_idx`, `G'`, `tn'`] mp_tac) >>
  simp[run_inst_seq_inst_idx, exec_result_map_def, alloca_inv_set_inst_idx]
QED

Theorem ghost_sites_placed_alloca:
  step_inst_base (mk_inst id ALLOCA [Lit nb] [root]) s = OK t /\
  alloca_inv s /\ ghost_sites_placed ctx G s ==>
  ghost_sites_placed ctx (step_prov PG G (mk_inst id ALLOCA [Lit nb] [root]) t)
    (t with vs_inst_idx := j)
Proof
  strip_tac >> simp[] >>
  `step_prov PG G (mk_inst id ALLOCA [Lit nb] [root]) t =
    step_prov [] G (mk_inst id ALLOCA [Lit nb] [root]) t` by
    simp[step_prov_def, out_prov_def, mk_inst_def] >>
  pop_assum SUBST1_TAC >>
  irule ghost_sites_placed_step_prov >>
  qexistsl [`0`, `s`] >> simp[step_inst_non_invoke, mk_inst_def]
QED
