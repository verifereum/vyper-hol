Theory gasOriginGhostSitePlacement
Ancestors
  fragGasOriginPtr ghostSitePlacement ptrSafeRun ptrDiscipline
  venomMemProps venomMemDefs venomExecProofs venomExecSemantics
  ctxLookupAgreeHelpers venomFnInstsProofs venomMemProofs
  fragGasFocus frameActivationSeparation
  venomState venomInst fragExec finite_map list arithmetic

Theorem ghost_sites_placed_ghost_step[local]:
  ghost_sites_placed ctx G s /\ alloca_inv s /\
  step_inst fuel ctx inst s = OK t /\
  (inst.inst_opcode = DALLOCA ==>
     ctx_has_dalloca ctx /\ allocas_below_fmp s) /\
  (!b sz. MEM (SOME (b,sz)) PG ==> b + sz <= s.vs_alloca_next \/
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
  drule_all ghost_step_non_invoke >> simp[] >>
  metis_tac[ghost_sites_placed_step_prov]
QED

Theorem gas_origin_edge_ghost_sites_placed[local]:
  gas_origin_ptr_edge (D,lo,explicit,ctx,fn,PG) (s,G,tn) marks (OK t,H,u) /\
  MEM fn ctx.ctx_functions /\ alloca_inv s /\ ghost_sites_placed ctx G s /\
  (!b sz. MEM (SOME (b,sz)) PG ==> b + sz <= s.vs_alloca_next \/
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

Theorem gas_origin_ptr_path_ghost_sites_placed:
  gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG) (s,G,tn) marks (OK t,H,u) /\
  MEM fn ctx.ctx_functions /\ alloca_inv s /\ ghost_sites_placed ctx G s /\
  (!b sz. MEM (SOME (b,sz)) PG ==> b + sz <= s.vs_alloca_next \/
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
          (!b sz. MEM (SOME (b,sz)) PG ==> b + sz <= s.vs_alloca_next \/
             (ctx_has_dalloca ctx /\ w2n s.vs_initial_fmp <= b)) ==>
          alloca_inv t /\ ghost_sites_placed ctx H t /\
          s.vs_alloca_next <= t.vs_alloca_next /\
          t.vs_initial_fmp = s.vs_initial_fmp`
  >- (rpt strip_tac >> first_x_assum drule >> simp[]) >>
  ho_match_mp_tac gas_origin_ptr_path_ind >>
  simp[exit_result_def] >> rpt strip_tac >> gvs[] >>
  drule_all gas_origin_edge_ghost_sites_placed >> strip_tac >>
  metis_tac[LESS_EQ_TRANS]
QED

Theorem gas_origin_ptr_path_empty_ghost_sites_placed:
  gas_origin_ptr_path (D,lo,explicit,ctx,fn,[]) (s,FEMPTY,tn) marks (OK t,H,u) /\
  MEM fn ctx.ctx_functions /\ alloca_inv s ==>
  ghost_sites_placed ctx H t
Proof
  strip_tac >>
  drule gas_origin_ptr_path_ghost_sites_placed >> simp[]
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
