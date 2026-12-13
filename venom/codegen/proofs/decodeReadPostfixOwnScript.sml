(* Discharge a regular generated postfix on a substituted read result. *)
Theory decodeReadPostfixOwn
Ancestors
  deepInstSim genFrameSim asmFrame asmSymModeOwn symPostfixSim codegenSymRel
  asmSem asmSymSem asmSpliceOwn frameRel frameViewFacts contextCodegenRel
  codegenRel planExec stackPlanGen stackModel venomState venomInst finite_map list

Theorem decode_read_postfix_own:
  asm_static_wf p /\ code_labels_agree p lo /\
  fn_frame_inv ctx cpl lo fn ra rest mem0 ps u a /\
  MEM r cpl.cp_regions /\ r.sr_fn_name = fn.fn_name /\
  r.sr_spill_base <= final.ps_alloc.sa_spill_base /\
  final.ps_alloc.sa_next_offset <= r.sr_spill_end /\
  inst.inst_outputs = [out] /\ ~retpc_var fn out /\
  stack_get_depth (Var out) emitted.ps_stack = SOME 0 /\
  spill_alloc_layout_wf emitted.ps_alloc emitted.ps_spilled /\
  (if inst.inst_outputs = [] \/ halting then ([],emitted)
   else popmany_plan (MAP Var (FILTER (\x. ~MEM x live) inst.inst_outputs)) emitted) =
    (popops,popped) /\
  (if FILTER (\x. MEM x live) inst.inst_outputs = [] then ([],popped)
   else optimistic_swap_plan dfg inst live next_term popped) = (optops,tail) /\
  final = release_dead_spills live tail /\
  EVERY (\s. case s of SOSpill off => off < dimword (:256)
            | SORestore off => off < dimword (:256) | _ => T) optops /\
  (!off. MEM (SOSpill off) (popops ++ optops) ==> off < dimword (:256)) /\
  (!off b. MEM (SOSpill off) (popops ++ optops) /\ in_mem_range off 32 b ==>
     closure_spill_byte ctx cpl fn.fn_name b /\ context_spill_byte cpl b) /\
  post = execute_plan cpl.cp_initial_fmp (popops ++ optops) /\
  asm_block_at p patched.as_pc post /\
  venom_asm_rel lo emitted
    (update_var out w (frame_view fn ra u with vs_memory := a.as_memory)) patched /\
  sym_frame_inv_own lo p env own ctx cpl fn ret srest labs emitted
    (patched with as_stack := patched.as_stack ++ rest) readss ==>
  ?b bs.
    sym_steps p env (LENGTH post) readss = SymOK bs /\
    b.as_pc = patched.as_pc + LENGTH post /\
    fn_frame_inv ctx cpl lo fn ra rest mem0 final (update_var out w u) b /\
    sym_frame_inv_own lo p env own ctx cpl fn ret srest labs final b bs
Proof
  strip_tac >>
  qabbrev_tac `full = patched with as_stack := patched.as_stack ++ rest` >>
  qabbrev_tac `v = update_var out w u` >>
  qpat_assum `sym_frame_inv_own _ _ _ _ _ _ _ _ _ _ emitted full readss`
    (strip_assume_tac o REWRITE_RULE [sym_frame_inv_own_def]) >>
  `asm_block_at p readss.sym_base.as_pc post` by
    (qpat_assum `asm_sym_rel_own _ _ _ _ full readss`
       (pure_rewrite_tac o single o MATCH_MP asmSymForwardOwnTheory.asm_sym_rel_own_pc) >>
     simp_tac bool_ss [Abbr `full`, asm_state_accfupds] >>
     first_assum ACCEPT_TAC) >>
  `LENGTH inst.inst_outputs <= 1 /\
    (!x. inst.inst_outputs = [x] ==> stack_get_depth (Var x) emitted.ps_stack = SOME 0)` by simp[] >>
  qpat_x_assum `post = _` SUBST_ALL_TAC >>
  drule_all regular_generated_postfix_sim_numeric >>
  disch_then (qspec_then `build_offset_to_pc p` (qx_choose_then `fin` strip_assume_tac)) >>
  `!off b. MEM (SOSpill off) (popops ++ optops) /\ in_mem_range off 32 b ==>
     closure_spill_byte ctx cpl fn.fn_name b` by
    (rpt strip_tac >> qpat_assum `!off b. _ ==> _ /\ _`
       (qspecl_then [`off`,`b`] mp_tac) >> simp[]) >>
  `!off b. MEM (SOSpill off) (popops ++ optops) /\ in_mem_range off 32 b ==>
     context_spill_byte cpl b` by
    (rpt strip_tac >> qpat_assum `!off b. _ ==> _ /\ _`
       (qspecl_then [`off`,`b`] mp_tac) >> simp[]) >>
  drule_all (Q.INST [`R` |-> `closure_spill_byte ctx cpl fn.fn_name`]
    (SPEC_ALL sym_regular_generated_postfix_sim_marked)) >>
  disch_then (qspec_then `env` (qx_choose_then `sy` strip_assume_tac)) >>
  qabbrev_tac `endpoint = fin with as_stack := fin.as_stack ++ rest` >>
  `asm_steps lo (build_offset_to_pc p) p
    (LENGTH (execute_plan cpl.cp_initial_fmp (popops ++ optops))) full = AsmOK endpoint` by
    (simp_tac bool_ss [Abbr `endpoint`, Abbr `full`] >>
     irule (SIMP_RULE (srw_ss()) [asm_state_component_equality]
       (Q.INST [`top` |-> `s.as_stack`] (SPEC_ALL asm_steps_frame))) >>
     first_assum ACCEPT_TAC) >>
  drule_all (SIMP_RULE bool_ss [sym_steps_mode_def]
    (Q.INST [`allow_own` |-> `F`] asm_sym_steps_mode_sim)) >>
  disch_then (qx_choose_then `related` strip_assume_tac) >>
  `related = endpoint` by
    (qpat_x_assum `asm_steps _ _ _ _ full = AsmOK related` mp_tac >>
     qpat_assum `asm_steps _ _ _ _ full = AsmOK endpoint` (fn th => simp[NoAsms, th])) >>
  qpat_x_assum `related = endpoint` SUBST_ALL_TAC >>
  qexistsl_tac [`endpoint`,`sy`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- simp[Abbr `endpoint`] >>
  conj_tac
  >- (`update_var out w (frame_view fn ra u with vs_memory := a.as_memory) =
         frame_view fn ra v with vs_memory := a.as_memory` by
        simp[Abbr `v`, frame_view_update_var, update_var_def, venom_state_component_equality] >>
      `~v.vs_halted /\ n2w cpl.cp_initial_fmp = v.vs_initial_fmp` by
        (qpat_assum `fn_frame_inv _ _ _ _ _ _ _ ps u a`
           (strip_assume_tac o REWRITE_RULE [fn_frame_inv_def]) >>
         simp[Abbr `v`, update_var_def]) >>
      simp_tac bool_ss [Abbr `endpoint`] >>
      irule frame_local_result >>
      conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >- (qexists_tac `r` >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
      qexistsl_tac [`a`,`a.as_memory`,`ps`,`u`] >>
      qpat_assum `update_var out w _ = _` (pure_rewrite_tac o single o SYM) >>
      simp[Abbr `v`, update_var_def]) >>
  simp_tac bool_ss [sym_frame_inv_own_def] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  qx_gen_tac `off` >> strip_tac >>
  qpat_assum `!b. ~closure_spill_byte _ _ _ b ==> _` (qspec_then `off` mp_tac) >>
  qpat_assum `!b. context_spill_byte _ b /\ ~closure_spill_byte _ _ _ b ==> _`
    (qspec_then `off` mp_tac) >>
  simp[]
QED
