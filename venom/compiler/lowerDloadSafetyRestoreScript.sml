Theory lowerDloadSafetyRestore
Ancestors
  o1LowerDloadPtrDiscipline decodeAbortDefs
  lowerDloadSafetyRelation lowerDloadSafetyKernel lowerDloadSafetyValues
  lowerDloadSafetyAllocBounds lowerDloadSafetyAmbient lowerDloadSafetyUpdates
  lowerDloadOracleCallAssembly
  lowerDloadSourceInterface lowerDloadPtrRestore
  fmpRestoreEraseProps fmpRestoreRuntime o1SafeUpto
  ptrDiscipline ptrDisciplineEmptyTaint contextActiveInstProps unitShapeDefs
  venomState venomExecSemantics finite_map words list pred_set arithmetic

Theorem ld_unique_dalloca_not_retpc[local]:
  FILTER (\a. MEM v a.inst_outputs) (fn_insts fn) = [d] /\
  d.inst_opcode = DALLOCA ==> ~retpc_var fn v
Proof
  strip_tac >> simp[retpc_var_def] >> disch_tac >>
  qpat_x_assum `copy_phi_var RETPC_PARAM fn v` mp_tac >>
  pure_rewrite_tac[Once copy_phi_var_cases] >>
  disch_then strip_assume_tac >>
  `MEM inst (FILTER (\a. MEM v a.inst_outputs) (fn_insts fn))` by
    simp[MEM_FILTER] >> gvs[]
QED

Theorem ld_restore_word_agree[local]:
  ld_vars P A f /\ ~retpc_var f.lf_fn v /\
  ld_ghost_ok fl A f.lf_H G /\
  (!b z. FLOOKUP G v = SOME (b,z) ==> fl <= b) /\
  (!a b c z. FLOOKUP A a = SOME (b,c,z) ==> b <= c /\ c + z <= fl) /\
  op_taint tn (Var v) = {} /\ tn.t_var = f.lf_tv /\
  lookup_var v f.lf_src = SOME x /\ lookup_var v f.lf_tgt = SOME y ==>
  x = y
Proof
  simp[lookup_var_def, op_taint_def] >> strip_tac >>
  drule_all ld_vars_value >>
  Cases_on `FLOOKUP f.lf_H v` >- fs[ld_word_agree_empty] >>
  simp[ld_wordrel_SOME] >> strip_tac >>
  `FLOOKUP G v = SOME (b,n)` by
    (fs[ld_ghost_ok_def] >>
     qpat_x_assum `!u a. FLOOKUP f.lf_H u = SOME a ==> _` drule >>
     simp[ld_erase_def]) >>
  `fl <= b /\ b <= c /\ c + n <= fl` by metis_tac[] >>
  `b = c` by decide_tac >> simp[WORD_ADD_SUB]
QED

Theorem ld_sync_restore_effect_at:
  ld_sync lo P C vs0 stk PG G tn fn inst s t A (f::fs) N /\
  ld_global lo A (f::fs) /\ o1_ctx_shape C /\ mem_inv dload_headroom_ok C vs0 /\
  gas_cut n vs0 s /\ ptr_discipline_upto F lo n C vs0 /\
  inst.inst_opcode = SETFMP /\ step_inst fuel C' inst t = OK ts ==>
  ?ss H'. step_inst fuel C inst s = OK ss /\
    ld_vars P A (f with <|lf_src := ss; lf_tgt := ts; lf_H := H';
      lf_tv := (step_taint inst s ss tn).t_var|>) /\
    ld_memory lo A (step_taint inst s ss tn) ss ts /\
    ld_nonghost (step_taint inst s ss tn) ss ts /\
    ld_ghost_ok (dyn_floor C vs0) A H' (step_prov PG G inst ss) /\
    ld_dyn_agree (dyn_floor C vs0) (step_taint inst s ss tn).t_mem
      ss.vs_memory ts.vs_memory /\
    (!a. a IN FRANGE H' ==> a IN FDOM A) /\
    ss.vs_allocas = s.vs_allocas /\ ts.vs_allocas = t.vs_allocas /\
    ss.vs_alloca_next = s.vs_alloca_next /\ ts.vs_alloca_next = t.vs_alloca_next /\
    ss.vs_current_bb = s.vs_current_bb /\ ts.vs_current_bb = t.vs_current_bb /\
    ss.vs_prev_bb = s.vs_prev_bb /\ ts.vs_prev_bb = t.vs_prev_bb
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule ld_sync_source >> strip_tac >>
  drule ld_sync_ptr_ok >> strip_tac >>
  `MEM inst (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `pre_fmp_syntax_ok fn` by metis_tac[ld_fn_ptr_excluded_opcodes] >>
  drule_all pre_fmp_syntax_ok_restore >> strip_tac >>
  `ctx_has_dalloca C` by
    (drule ld_sync_head >> simp[] >> strip_tac >>
     simp[ctx_has_dalloca_def, EXISTS_MEM] >> qexists_tac `fn` >> simp[] >>
     qexists_tac `alloc` >> simp[] >> metis_tac[MEM_FILTER, MEM]) >>
  `dyn_floor C vs0 = w2n vs0.vs_initial_fmp` by simp[dyn_floor_def] >>
  drule ld_sync_active >> simp[] >> strip_tac >>
  drule ld_sync_memory >> strip_tac >>
  drule ld_sync_ghosts >> simp[] >> strip_tac >>
  drule ld_sync_dyn_agree >> strip_tac >>
  drule ld_sync_slots >> strip_tac >>
  drule ld_sync_maps >> strip_tac >>
  `t.vs_alloca_next <= w2n vs0.vs_initial_fmp` by
    (drule_all ld_sync_source_mem_inv >> strip_tac >>
     drule_all ld_sync_dalloca_room >> strip_tac >>
     `s.vs_initial_fmp = vs0.vs_initial_fmp` by metis_tac[frame_reachable_initial_fmp] >>
     fs[ld_nonghost_def] >> decide_tac) >>
  `!a b c z. FLOOKUP A a = SOME (b,c,z) ==> b <= c /\ c + z <= w2n vs0.vs_initial_fmp` by
    (rpt strip_tac >- metis_tac[ld_alloc_base_order] >>
     drule_all ld_alloc_frontiers >> simp[]) >>
  `!stk PG G tn fn inst s.
      frame_reachable F vs0 C stk PG G tn fn inst s /\
      gas_cut n vs0 s /\ inst.inst_opcode = DALLOCA ==>
      w2n vs0.vs_initial_fmp <= w2n s.vs_fmp` by
    (rpt strip_tac >>
     `!i. i.inst_opcode = DALLOCA ==>
        ~MEM i.inst_opcode [MLOAD; ILOAD; SHA3] /\
        ~pure_decode_opcode i.inst_opcode /\ i.inst_opcode <> ASSERT /\
        i.inst_opcode <> NOP` by
       simp[MEM, decodeAbortDefsTheory.pure_decode_opcode_def,
          decodeAbortDefsTheory.operand_only_opcode_def] >>
     metis_tac[ptr_discipline_upto_nonwindow, allocas_below_fmp_def,
               frame_reachable_initial_fmp]) >>
  `!b z. FLOOKUP G v = SOME (b,z) ==> w2n vs0.vs_initial_fmp <= b` by
    (rpt gen_tac >> strip_tac >> drule frame_unique_dalloca_prov_floor_upto >>
     disch_then (qspec_then `n` mp_tac) >>
     (impl_tac >- (conj_tac >> first_assum ACCEPT_TAC)) >>
     disch_then (mp_tac o Q.SPECL [`v`, `alloc`, `(b,z)`] o CONJUNCT1) >>
     simp[]) >>
  `~retpc_var fn v` by metis_tac[ld_unique_dalloca_not_retpc] >>
  `MEM v (fn_ir_vars fn)` by metis_tac[ld_inst_output_ir, MEM_FILTER, MEM] >>
  `taint_ok fn tn inst s` by (`~MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
      ~pure_decode_opcode inst.inst_opcode /\ inst.inst_opcode <> ASSERT /\
      inst.inst_opcode <> NOP` by
       simp[MEM, decodeAbortDefsTheory.pure_decode_opcode_def,
          decodeAbortDefsTheory.operand_only_opcode_def] >>
     metis_tac[ptr_discipline_upto_nonwindow]) >>
  `op_taint tn (Var v) = {}` by
    (qpat_x_assum `taint_ok fn tn inst s` mp_tac >> simp[taint_ok_def] >> metis_tac[]) >>
  `inst.inst_opcode <> INVOKE` by simp[] >>
  `!base post. step_inst_base inst base = OK post <=>
    ?w. lookup_var v base = SOME w /\ post = base with vs_fmp := w` by
    metis_tac[setfmp_var_execution] >>
  `?w. lookup_var v t = SOME w /\ ts = t with vs_fmp := w` by
    fs[step_inst_non_invoke] >>
  `?x. lookup_var v s = SOME x` by
    (mp_tac (Q.INST [`op` |-> `Var v`] ld_vars_operand_defined) >>
     simp[eval_operand_def] >> fs[ld_nonghost_def] >>
     Cases_on `lookup_var v s` >> simp[] >> metis_tac[]) >>
  `x = w` by
    (irule ld_restore_word_agree >>
     qexistsl_tac [`A`, `G`, `P`, `f`, `w2n vs0.vs_initial_fmp`, `tn`, `v`] >>
     simp[] >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `x = w` SUBST_ALL_TAC >>
  qexistsl_tac [`s with vs_fmp := w`, `f.lf_H`] >>
  simp[step_inst_non_invoke, setfmp_var_execution, setfmp_var_taint] >>
  `step_prov PG G inst (s with vs_fmp := w) = G` by
    simp[step_prov_def, set_prov_def, DRESTRICT_UNIV] >>
  simp[] >> rpt conj_tac
  >- (qpat_x_assum `ld_vars P A f` mp_tac >> simp[ld_vars_def])
  >- (qpat_x_assum `ld_memory lo A tn s t` mp_tac >> simp[ld_memory_def] >> metis_tac[])
  >- (qpat_x_assum `ld_nonghost tn s t` mp_tac >>
      simp[ld_nonghost_def] >> strip_tac >>
      qpat_assum `s.vs_call_ctx = t.vs_call_ctx` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
      conj_tac
      >- (qx_gen_tac `a` >> qpat_assum `!a. _ /\ storage_agree_except _ _ _`
            (ACCEPT_TAC o CONJUNCT2 o Q.SPEC `a`)) >>
      first_assum ACCEPT_TAC)
  >- (qpat_x_assum `ld_dyn_agree _ _ _ _` mp_tac >> simp[ld_dyn_agree_def] >> metis_tac[])
  >> metis_tac[ld_global_selected, MEM]
QED
