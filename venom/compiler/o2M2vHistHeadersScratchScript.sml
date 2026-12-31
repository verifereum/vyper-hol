(* Scratch, statements only: stale membership at a substituted operand, and the
   next rule under the AssignElimination history bundle ae_hist_thread_steps.
   The next rule's conclusion is taken from the bundle's own conclusion, so it
   is that conjunct exactly.  Both Theorems are admitted. *)
Theory o2M2vHistHeadersScratch
Ancestors
  o2RunStagesScratch o2PassContract venomPassDispatcher
  contextCodegenRel venomWf venomInst venomState list
  assignElimDefs passSharedDefs frameExecutionHistory o2DseStale
  o2M2vStaleCopyScratch assignElimMap venomWfProps venomExecProofs

val (ae_premises, ae_steps) = dest_imp (concl ae_hist_thread_steps);
(* The bundle's conjuncts: lockstep form, entry, next, block, call, return. *)
val ae_next = List.nth (strip_conj ae_steps, 2);

(* ae_copy_agree's shape with the point's history: if the substituted
   operand of the reached instruction is stale, so is the operand. *)
Theorem ae_copy_stale_agree:
  ctx_pass_stage rpolicy (CFP_Simple VP_AssignElimination) view C C' /\
  o2_src_pre D lo C vs /\
  frame_history vs C stk PG G tn fn inst s hs h /\
  inst.inst_opcode <> PHI /\ MEM (Var x) inst.inst_operands /\
  subst_op_map (assign_elim_copies fn) (Var x) = Var r ==>
  r IN dse_stale_vars fn PG h ==> x IN dse_stale_vars fn PG h
Proof
  strip_tac >> strip_tac >>
  `EVERY (\f. wf_function f /\ ssa_form f /\ fn_defs_reach_uses f) C.ctx_functions` by
    fs[o2RunAssignElimTheory.o2_src_pre_def,o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  drule_all ae_copy_ghost_history >> strip_tac >>
  `wf_function fn /\ ssa_form fn /\ fn_defs_reach_uses fn` by fs[EVERY_MEM] >>
  `active_inst fn inst s` by metis_tac[frameHistoryDefinitionsTheory.frame_history_active] >>
  fs[active_inst_def] >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by
    (irule MEM_lookup_block >> fs[wf_function_def,fn_labels_def]) >>
  `EVERY wf_function C.ctx_functions` by fs[EVERY_MEM] >>
  drule frame_history_erasure >> strip_tac >>
  drule_all_then assume_tac o2AssignElimWindowTheory.ae_frame_block_reachable >>
  `def_available_at fn bb (SOME inst) x` by
    (irule def_on_all_paths_available >> fs[fn_defs_reach_uses_def] >> metis_tac[EL_MEM]) >>
  `!n v. def_available_at fn bb (SOME inst) v /\
    assign_elim_resolve (assign_elim_copy fn) n (Var v) = Var r ==> v IN dse_stale_vars fn PG h` by
    (Induct >> simp[assign_elim_resolve_def] >> rpt gen_tac >> strip_tac >>
     Cases_on `FLOOKUP (assign_elim_copy fn) v` >> fs[] >>
     rename1 `FLOOKUP (assign_elim_copy fn) v = SOME src` >> Cases_on `src` >>
     fs[assign_elim_resolve_nonvar] >>
     metis_tac[assign_elim_copy_available,ae_copy_ghost_stale_at_def]) >>
  fs[o2AssignElimPtrTheory.pin_subst_resolve] >> metis_tac[]
QED

Theorem ae_hist_thread_next:
  ctx_pass_stage rpolicy (CFP_Simple VP_AssignElimination) view C C' /\
  o2_src_pre D lo C vs /\ EVERY wf_function C'.ctx_functions ==>
  ^ae_next
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
       vs C' stk PG G tn fn inst s /\ ~decode_stop G tn fn s ==>
    frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
       vs C' stk PG (step_prov PG G inst s') (step_taint inst s s' tn)
       fn inst' (s' with vs_inst_idx := SUC s.vs_inst_idx)` by
    (strip_tac >>
     irule (SRULE [ptrDisciplineTheory.mode_step_taint_false]
       (Q.SPEC `F` ptrDisciplineTheory.frame_reachable_while_next)) >>
     metis_tac[]) >>
  Cases_on `?k. SUC k < LENGTH h /\ in_decode_abort_prefix fn (SND (EL k h))`
  >- (pop_assum strip_assume_tac >> disj1_tac >> disj1_tac >>
      qexists_tac `k` >>
      `k < LENGTH h` by decide_tac >>
      simp[rich_listTheory.EL_APPEND1] >> decide_tac) >>
  Cases_on `decode_stop G tn fn s`
  >- (`MEM fn C'.ctx_functions` by metis_tac[frame_history_erasure,ptrSafeRunTheory.frame_reachable_functions_member] >>
      `wf_function fn` by fs[EVERY_MEM] >>
      `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by
        metis_tac[wf_function_def,lowerDloadPtrRawReachableTheory.active_inst_block_lookup] >>
      `in_decode_abort_prefix fn s` by
        (simp[decodeAbortDefsTheory.in_decode_abort_prefix_def] >>
         metis_tac[decodeStopReachTheory.decode_stop_at_block]) >>
      `h <> [] /\ LAST h = (inst,s)` by metis_tac[frame_history_current_endpoint] >>
      `PRE (LENGTH h) < LENGTH h` by (Cases_on `h` >> fs[]) >>
      `EL (PRE (LENGTH h)) h = (inst,s)` by metis_tac[LAST_EL] >>
      disj1_tac >> disj1_tac >> qexists_tac `PRE (LENGTH h)` >>
      simp[rich_listTheory.EL_APPEND1] >> decide_tac) >>
  gvs[hist_thread_def] >>
  `EVERY wf_function C.ctx_functions` by
    metis_tac[o2RunAssignElimTheory.o2_src_pre_def,dftContractGasTheory.o1_ctx_shape_wf_functions_at] >>
  `~decode_stop G' tn' fn' s''` by
    (fs[o2RunAssignElimTheory.ae_keep2_pair_def,o2RunKeepBoundaryTheory.keep2_pair_def] >>
     metis_tac[o2PtrInPlaceScratchTheory.guard_of_stop_transfer,
       o2PtrInPlaceScratchTheory.stop_transfer_prefix_no_deleted,
       o2RunAssignElimTheory.ae_stop_transfer]) >>
  drule_all o2RunAssignElimCarryTheory.ae_pullback_next_history >>
  disch_then (strip_assume_tac o CONJUNCT2)
  >- (disj1_tac >> disj2_tac >> metis_tac[]) >>
  disj2_tac >>
  qexistsl_tac [`stk'`,`PG'`,`G2`,`tn2`,`fn'`,`i2`,`u`,`hs'`,`h' ++ extra`] >>
  asm_rewrite_tac[] >>
  `frame_history vs C' stk PG (step_prov PG G inst s') (step_taint inst s s' tn)
    fn inst' (s' with vs_inst_idx := SUC s.vs_inst_idx) hs
    (h ++ [(inst',s' with vs_inst_idx := SUC s.vs_inst_idx)])` by
    metis_tac[frame_history_rules] >>
  `dse_stale_vars fn PG (h ++ [(inst',s' with vs_inst_idx := SUC s.vs_inst_idx)]) =
    dse_stale_step G (dse_stale_vars fn PG h) inst s` by
    metis_tac[dse_stale_vars_append] >>
  `!v. v IN dse_stale_vars fn PG (h ++ [(inst',s' with vs_inst_idx := SUC s.vs_inst_idx)]) ==>
      MEM v (fn_ir_vars fn)` by
    (qpat_assum `frame_history vs C' stk PG (step_prov PG G inst s') _ _ _ _ _ _`
        (strip_assume_tac o MATCH_MP dse_stale_vars_have_prov) >>
     rpt strip_tac >>
     `v IN FDOM (step_prov PG G inst s')` by fs[pred_setTheory.SUBSET_DEF] >>
     qpat_assum `ae_keep2_pair C' stk' PG' G2 tn2 _ _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [o2RunAssignElimTheory.ae_keep2_pair_def,
         o2RunKeepBoundaryTheory.keep2_pair_def,o2RunKeepBoundaryTheory.keep2_frames_agree_def,
         o2RunKeepBoundaryTheory.keep2_ghosts_def]) >>
     qpat_x_assum `!w. FLOOKUP (step_prov PG G inst s') w = _` (qspec_then `v` assume_tac) >>
     CCONTR_TAC >> gvs[finite_mapTheory.FLOOKUP_DEF]) >>
  `!v. FLOOKUP G v = if MEM v (fn_ir_vars fn) then FLOOKUP G' v else NONE` by
    fs[o2RunAssignElimTheory.ae_keep2_pair_def,o2RunKeepBoundaryTheory.keep2_pair_def,
       o2RunKeepBoundaryTheory.keep2_frames_agree_def,o2RunKeepBoundaryTheory.keep2_ghosts_def] >>
  `execution_frame s'' = execution_frame s` by
    (qpat_assum `ae_keep2_pair C' stk' PG' G' tn' _ _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [o2RunAssignElimTheory.ae_keep2_pair_def,
         o2RunKeepBoundaryTheory.keep2_pair_def,o2RunKeepBoundaryTheory.keep2_frames_agree_def]) >>
     metis_tac[o2Keep2StepTheory.keep2_state_full_frame]) >>
  `s''.vs_initial_fmp = s.vs_initial_fmp /\ s''.vs_fmp = s.vs_fmp` by
    (qpat_x_assum `execution_frame s'' = execution_frame s`
       (mp_tac o AP_TERM ``\t:venom_state. (t.vs_initial_fmp,t.vs_fmp)``) >> simp[stateFrameTheory.execution_frame_def]) >>
  `MEM inst (fn_insts fn)` by metis_tac[contextActiveInstPropsTheory.active_inst_mem_fn_insts] >>
  `!op. i.inst_opcode <> PHI /\ MEM op i.inst_operands ==>
      op_prov G (subst_op_map (assign_elim_copies fn') op) = op_prov G' op /\
      (!v. subst_op_map (assign_elim_copies fn') op = Var v /\ v IN dse_stale_vars fn PG h ==>
         ?w. op = Var w /\ w IN dse_stale_vars fn' PG' h')` by
    (rpt strip_tac
     >- (`op_prov G' (subst_op_map (assign_elim_copies fn') op) = op_prov G' op` by
           metis_tac[o2RunAssignElimTheory.ae_copy_agree,frame_history_erasure] >>
         `MEM (subst_op_map (assign_elim_copies fn') op) inst.inst_operands` by
           (fs[subst_operands_map_def,MEM_MAP] >> qexists_tac `op` >> simp[]) >>
         Cases_on `subst_op_map (assign_elim_copies fn') op` >> fs[ptrDisciplineTheory.op_prov_def] >>
         metis_tac[lowerDloadPtrStaticTheory.fn_ir_vars_operand])
     >> `?w. op = Var w` by (Cases_on `op` >> fs[subst_op_map_def]) >>
     gvs[] >>
     `v IN dse_stale_vars fn' PG' h'` by fs[pred_setTheory.SUBSET_DEF] >>
     drule_all ae_copy_stale_agree >> simp[]) >>
  `!v b z. FLOOKUP G v = SOME (b,z) ==> FLOOKUP G' v = SOME (b,z)` by
    (rpt gen_tac >> qpat_x_assum `!v. FLOOKUP G v = _` (qspec_then `v` mp_tac) >>
     Cases_on `MEM v (fn_ir_vars fn)` >> simp[]) >>
  qabbrev_tac `f = subst_op_map (assign_elim_copies fn')` >>
  `!ops. (!op. MEM op ops ==> op_prov G (f op) = op_prov G' op) ==>
    FIND (\op. IS_SOME (op_prov G op)) (MAP f ops) =
    OPTION_MAP f (FIND (\op. IS_SOME (op_prov G' op)) ops)` by
    (Induct >> simp[FIND_thm,DISJ_IMP_THM,FORALL_AND_THM] >> rpt strip_tac >>
     IF_CASES_TAC >> fs[]) >>
  qabbrev_tac `stale = dse_stale_vars fn' PG' h'` >>
  qabbrev_tac `stale' = dse_stale_vars fn PG h` >>
  `inst = i with inst_operands := MAP f i.inst_operands` by
    fs[Abbr`f`,subst_operands_map_def] >>
  `!p q out.
      (!v. p = Var v /\ v IN stale' ==> ?w. q = Var w /\ w IN stale) ==>
      (case p of Var v => if v IN stale' then out INSERT (stale' DIFF {out}) else stale' DIFF {out}
       | _ => stale' DIFF {out}) SUBSET
      (case q of Var v => if v IN stale then out INSERT (stale DIFF {out}) else stale DIFF {out}
       | _ => stale DIFF {out})` by
    (qpat_assum `stale' SUBSET stale`
       (fn th => POP_ASSUM_LIST (K ALL_TAC) >> ASSUME_TAC th) >>
     rpt gen_tac >> strip_tac >> Cases_on `p` >> Cases_on `q` >>
     fs[pred_setTheory.SUBSET_DEF] >> rpt (COND_CASES_TAC >> fs[]) >> metis_tac[]) >>
  `dse_stale_step G stale' inst s SUBSET dse_stale_step G' stale i s''` by
    (qpat_x_assum `inst = subst_operands_map (assign_elim_copies fn') i` kall_tac >>
     Cases_on `i.inst_opcode = DALLOCA`
     >- (gvs[dse_stale_step_def,pred_setTheory.SUBSET_DEF] >> metis_tac[]) >>
     `stale' DIFF set i.inst_outputs SUBSET stale DIFF set i.inst_outputs` by
       fs[pred_setTheory.SUBSET_DEF] >>
     Cases_on `i.inst_opcode = ADD \/ i.inst_opcode = SUB \/ i.inst_opcode = ASSIGN`
     >- (`i.inst_opcode <> PHI` by (CCONTR_TAC >> fs[]) >>
         `FIND (\op. IS_SOME (op_prov G op)) (MAP f i.inst_operands) =
           OPTION_MAP f (FIND (\op. IS_SOME (op_prov G' op)) i.inst_operands)` by
           metis_tac[] >>
         gvs[dse_stale_step_def] >>
         Cases_on `i.inst_outputs` >> fs[] >>
         rename1 `i.inst_outputs = out::outs` >>
         (Cases_on `outs`
          >- (Cases_on `FIND (\op. IS_SOME (op_prov G' op)) i.inst_operands` >> fs[] >>
              rename1 `FIND (\op. IS_SOME (op_prov G' op)) i.inst_operands = SOME op` >>
              `MEM op i.inst_operands` by metis_tac[FIND_MEM] >>
              qpat_assum `!p q out. (!v. p = Var v /\ v IN stale' ==> _) ==> _`
                (qspecl_then [`f op`,`op`,`out:string`] mp_tac) >>
              impl_tac >- metis_tac[] >> disch_then ACCEPT_TAC) >>
          Cases_on `FIND (\op. IS_SOME (op_prov G' op)) i.inst_operands` >> fs[] >>
          rename1 `FIND (\op. IS_SOME (op_prov G' op)) i.inst_operands = SOME op` >>
          Cases_on `f op` >> Cases_on `op` >> simp[])) >>
     gvs[dse_stale_step_def]) >>
  qabbrev_tac `old = dse_stale_vars fn' PG' (h' ++ extra)` >>
  qabbrev_tac `new = dse_stale_vars fn PG (h ++ [(subst_operands_map (assign_elim_copies fn') i2,s' with vs_inst_idx := SUC s.vs_inst_idx)])` >>
  `new SUBSET old` by (gvs[pred_setTheory.SUBSET_DEF] >> metis_tac[]) >>
  asm_rewrite_tac[] >>
  `fn_inst_wf fn'` by
    (`MEM fn' C.ctx_functions` by
       metis_tac[frame_history_erasure,ptrSafeRunTheory.frame_reachable_functions_member] >>
     fs[o2RunAssignElimTheory.o2_src_pre_def,o2PassContractTheory.o1_ctx_shape_at_def,
        o2PassContractTheory.o1_fn_shape_at_def,EVERY_MEM]) >>
  `inst_wf i2` by metis_tac[frameHistoryDefinitionsTheory.frame_history_active,
       simplifyCfgSimToolsTheory.active_inst_wf] >>
  `!j. inst_wf j ==>
      (!ops. mem_read_ops j = SOME ops ==> j.inst_opcode <> PHI /\ MEM ops.iao_ofst j.inst_operands) /\
      (!ops. mem_write_ops j = SOME ops ==> j.inst_opcode <> PHI /\ MEM ops.iao_ofst j.inst_operands)` by
    (POP_ASSUM_LIST (K ALL_TAC) >> gen_tac >>
     Cases_on `j.inst_opcode` >> simp[memLocDefsTheory.mem_read_ops_def,memLocDefsTheory.mem_write_ops_def] >>
     rw[inst_wf_def,LENGTH_EQ_NUM_compute] >> gvs[AllCaseEqs(),REVERSE_APPEND] >>
     metis_tac[MEM,MEM_REVERSE]) >>
  `!op v. i2.inst_opcode <> PHI /\ MEM op i2.inst_operands /\ f op = Var v /\ v IN new ==>
      ?w. op = Var w /\ w IN old` by
    (rpt strip_tac >>
     `?w. op = Var w` by (Cases_on `op` >> fs[Abbr`f`,subst_op_map_def]) >>
     `v IN old` by fs[pred_setTheory.SUBSET_DEF] >>
     gvs[Abbr`old`,Abbr`f`] >> metis_tac[ae_copy_stale_agree]) >>
  `subst_operands_map (assign_elim_copies fn') i2 = i2 with inst_operands := MAP f i2.inst_operands` by
    simp[Abbr`f`,subst_operands_map_def] >>
  asm_rewrite_tac[o2DseStaleTheory.dse_stale_access_ok_def] >>
  strip_tac >> conj_tac >> rpt strip_tac
  >- (mp_tac (Q.INST [`inst` |-> `i2`, `f` |-> `f`] o2PtrRowBaseTheory.mem_read_address_map) >>
      asm_rewrite_tac[] >> Cases_on `mem_read_ops i2` >> simp[] >> metis_tac[]) >>
  mp_tac (Q.INST [`inst` |-> `i2`, `f` |-> `f`] o2PtrRowBaseTheory.mem_write_address_map) >>
  asm_rewrite_tac[] >> Cases_on `mem_write_ops i2` >> simp[] >> metis_tac[]
QED

(* Instance line: the header is the bundle's premises and next conjunct. *)
val () =
  if aconv (concl ae_hist_thread_next) (mk_imp (ae_premises, ae_next)) then
    print ("INSTANCE ae_hist_thread_next\n" ^
           term_to_string (concl ae_hist_thread_next) ^ "\n")
  else raise mk_HOL_ERR "o2M2vHistHeadersScratch" "ae_hist_thread_next"
         "not the bundle's conjunct";

val () = print ("HEADER ae_copy_stale_agree\n" ^
  term_to_string (concl ae_copy_stale_agree) ^ "\n");
