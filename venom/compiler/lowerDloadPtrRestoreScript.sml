Theory lowerDloadPtrRestore
Ancestors
  lowerDloadPtrAggregate lowerDloadPtrRel lowerDloadPtrCall
  lowerDloadPtrRawReachable lowerDloadPtrDalloca unitMemInv ctxLookupAgree
  runtimeProvenanceSources contextActiveInstProps unitLabelMapIdentity
  fmpRestoreRuntime frameRelocationGuardedValues ptrDiscipline
  concretizeLayoutCutSafe o1SafeUpto gasOracleReplay
  venomState venomInst venomExecProps venomExecSemantics finite_map words pred_set list

Theorem frame_raw_fmp_floor:
  EVERY (\g. ALL_DISTINCT (fn_labels g)) ctx.ctx_functions /\
  mem_inv raw_mem_ok ctx vs0 /\ frame_reachable F vs0 ctx stk PG G tn fn inst s ==>
  w2n vs0.vs_initial_fmp <= w2n s.vs_fmp
Proof
  strip_tac >>
  `raw_reachable vs0 ctx fn inst s` by metis_tac[frame_reachable_raw_certificate_labels] >>
  drule raw_reachable_initial_fmp >> strip_tac >>
  fs[mem_inv_raw_reachable, raw_mem_ok_def] >> metis_tac[]
QED

Theorem frame_unique_dalloca_prov_floor_upto:
  !vs0 ctx stk PG G tn fn inst s.
  frame_reachable F vs0 ctx stk PG G tn fn inst s ==>
  (!stk PG G tn fn inst s.
    frame_reachable F vs0 ctx stk PG G tn fn inst s /\
    gas_cut n vs0 s /\ inst.inst_opcode = DALLOCA ==>
    w2n vs0.vs_initial_fmp <= w2n s.vs_fmp) /\ gas_cut n vs0 s ==>
  (!v d site. FILTER (\a. MEM v a.inst_outputs) (fn_insts fn) = [d] /\
     d.inst_opcode = DALLOCA /\ FLOOKUP G v = SOME site ==>
     w2n vs0.vs_initial_fmp <= FST site) /\
  EVERY (\c. !v d site. FILTER (\a. MEM v a.inst_outputs) (fn_insts c.cf_fn) = [d] /\
     d.inst_opcode = DALLOCA /\ FLOOKUP c.cf_prov v = SOME site ==>
     w2n vs0.vs_initial_fmp <= FST site) stk
Proof
  ho_match_mp_tac frame_reachable_strongind >> rpt conj_tac
  >- simp[]
  >- suspend "next"
  >- suspend "block"
  >- suspend "call"
  >> suspend "ret"
QED

Resume frame_unique_dalloca_prov_floor_upto[next]:
  rpt gen_tac >> strip_tac >> strip_tac >> gvs[] >>
  `gas_cut n vs0 s` by
    (irule gas_cut_readings_mono >> qexists_tac `s'` >> fs[gas_cut_def] >>
     irule step_inst_noninvoke_readings_le >> metis_tac[]) >>
  qpat_x_assum `_ ==> _ /\ EVERY _ stk` mp_tac >>
  (impl_tac >- (conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  rpt strip_tac >> fs[step_prov_def] >> drule set_prov_source >> strip_tac
  >- metis_tac[] >>
  `MEM inst (FILTER (\a. MEM v a.inst_outputs) (fn_insts fn))` by
    (simp[MEM_FILTER] >> metis_tac[active_inst_mem_fn_insts]) >>
  `inst.inst_opcode = DALLOCA` by gvs[] >>
  `w2n vs0.vs_initial_fmp <= w2n s.vs_fmp` by metis_tac[] >>
  fs[dalloca_step_success] >>
  gvs[out_prov_def, update_var_def, lookup_var_def, FLOOKUP_UPDATE]
QED

Resume frame_unique_dalloca_prov_floor_upto[block]:
  rpt gen_tac >> strip_tac >> strip_tac >> gvs[] >>
  `gas_cut n vs0 s` by
    (drule enters_block_readings >> strip_tac >>
     irule gas_cut_readings_mono >> qexists_tac `s'` >> fs[gas_cut_def] >>
     `inst.inst_opcode <> INVOKE` by (strip_tac >> gvs[is_terminator_def]) >>
     irule step_inst_noninvoke_readings_le >> metis_tac[]) >>
  qpat_x_assum `_ ==> _ /\ EVERY _ stk` mp_tac >>
  (impl_tac >- (conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  rpt strip_tac >>
  Cases_on `lookup_block s'.vs_current_bb fn.fn_blocks` >> gvs[entry_prov_def]
  >- metis_tac[] >>
  drule phis_prov_source >> strip_tac
  >- metis_tac[] >>
  rename1 `phi.inst_opcode = PHI` >>
  `MEM phi (fn_insts fn)` by metis_tac[venomExecPropsTheory.lookup_block_MEM, fn_insts_MEM] >>
  `MEM phi (FILTER (\a. MEM v a.inst_outputs) (fn_insts fn))` by simp[MEM_FILTER] >>
  gvs[]
QED

Resume frame_unique_dalloca_prov_floor_upto[call]:
  rpt gen_tac >> strip_tac >> strip_tac >>
  drule gas_setup_callee_readings >> drule enters_block_readings >>
  rpt strip_tac >> fs[gas_cut_def] >> simp[] >> metis_tac[]
QED

Resume frame_unique_dalloca_prov_floor_upto[ret]:
  rpt gen_tac >> strip_tac >> strip_tac >> gvs[] >>
  `gas_cut n vs0 s` by
    (irule gas_cut_readings_mono >> qexists_tac `s'` >> fs[gas_cut_def] >>
     irule return_readings_le >> metis_tac[]) >>
  rpt strip_tac >> gvs[FLOOKUP_DRESTRICT] >> metis_tac[]
QED

Finalise frame_unique_dalloca_prov_floor_upto

Theorem frame_unique_dalloca_prov_floor:
  !vs0 ctx stk PG G tn fn inst s.
  frame_reachable F vs0 ctx stk PG G tn fn inst s ==>
  EVERY (\g. ALL_DISTINCT (fn_labels g)) ctx.ctx_functions /\
  mem_inv raw_mem_ok ctx vs0 ==>
  (!v d site. FILTER (\a. MEM v a.inst_outputs) (fn_insts fn) = [d] /\
     d.inst_opcode = DALLOCA /\ FLOOKUP G v = SOME site ==>
     w2n vs0.vs_initial_fmp <= FST site) /\
  EVERY (\c. !v d site. FILTER (\a. MEM v a.inst_outputs) (fn_insts c.cf_fn) = [d] /\
     d.inst_opcode = DALLOCA /\ FLOOKUP c.cf_prov v = SOME site ==>
     w2n vs0.vs_initial_fmp <= FST site) stk
Proof
  rpt gen_tac >> strip_tac >> strip_tac >>
  drule frame_unique_dalloca_prov_floor_upto >>
  disch_then (qspec_then `SUC (LENGTH vs0.vs_gas_readings)` mp_tac) >>
  simp[] >> metis_tac[frame_raw_fmp_floor]
QED

Theorem dload_boundary_core_restore:
  dload_boundary_core fl lo fs V Ws PG PH G H tn un s t cs ds /\
  fl <= w2n s.vs_fmp ==>
  dload_boundary_core fl lo fs V Ws PG PH G H
    (tn with t_mem := tn.t_mem UNION {b | w2n s.vs_fmp <= b /\ b < w2n w})
    (un with t_mem := un.t_mem UNION {b | w2n t.vs_fmp <= b /\ b < w2n w})
    (s with vs_fmp := w) (t with vs_fmp := w) cs ds
Proof
  simp[dload_boundary_core_def] >> strip_tac >>
  `s.vs_fmp = t.vs_fmp` by metis_tac[dload_equal_environment_code] >>
  `t.vs_alloca_next <= fl` by fs[dload_memory_match_def] >>
  `!owner id b c n. dload_live_site fs owner id b c n ==>
     b + n <= fl /\ c + n <= fl` by
    (rpt strip_tac >> drule_all dload_live_site_below_floor >> simp[]) >>
  gvs[dload_live_layout_def, dload_param_values_def, dload_shared_store_def,
      dload_equal_environment_def, venom_state_component_equality] >>
  rpt conj_tac
  >~ [`dload_table_stack _ _ _`]
  >- (qpat_x_assum `dload_table_stack _ _ _` mp_tac >>
      simp[dload_table_stack_def] >> strip_tac >> rpt strip_tac >>
      qpat_x_assum `!k. _ ==> (EL k fs).dr_source = _ /\ _`
        (qspec_then `k` mp_tac) >> Cases_on `k` >> gvs[])
  >~ [`dload_vars_match _ _ _ _ _ _ _ _ _`]
  >- (qpat_x_assum `dload_vars_match _ _ _ _ _ _ _ _ _` mp_tac >>
      simp[dload_vars_match_def, lookup_var_def, op_taint_def] >>
      rpt strip_tac >> first_x_assum drule >> strip_tac >> gvs[]) >>
  qpat_x_assum `dload_memory_match _ _ _ _ _ _ _` mp_tac >>
  simp[dload_memory_match_def, ld_dyn_agree_def] >> strip_tac >>
  rpt conj_tac
  >- (rpt gen_tac >> strip_tac >>
      `b + n <= fl /\ c + n <= fl` by
        (qpat_x_assum `!owner id b c n. _ ==> _ + _ <= fl /\ _` drule >> simp[]) >>
      `~(w2n t.vs_fmp <= b + k) /\ ~(w2n t.vs_fmp <= c + k)` by decide_tac >>
      qpat_x_assum `!owner id b c n k. _` (qspecl_then [`owner`,`id`,`b`,`c`,`n`,`k`] mp_tac) >>
      simp[])
  >> rpt strip_tac >>
  qpat_x_assum `!i. fl <= i /\ i < dimword (:256) ==> _` (qspec_then `i` mp_tac) >>
  qpat_x_assum `!i. fl <= i /\ i < dimword (:256) /\ _ ==> _`
    (qspec_then `i` mp_tac) >> gvs[]
QED

Theorem dload_restore_word_eq[local]:
  dload_value_word fl fs {} p q x y /\
  (!site. p = SOME site ==> fl <= FST site) /\
  (!site. q = SOME site ==> fl <= FST site) /\
  dload_live_layout lo sf tf fs /\ tf <= fl ==> x = y
Proof
  Cases_on `p` >> Cases_on `q` >> simp[dload_value_word_def, word_agree_except_empty] >>
  rename1 `dload_pointer_word fs a b x y` >>
  PairCases_on `a` >> PairCases_on `b` >>
  simp[dload_pointer_word_def] >> strip_tac >> gvs[] >>
  imp_res_tac word_agree_except_empty >> gvs[] >>
  drule_all dload_live_site_below_floor >> strip_tac >>
  `a0 = b0` by decide_tac >> simp[WORD_SUB_ADD]
QED

Theorem dload_boundary_restore_step:
  dload_boundary_core fl lo fs V Ws PG PH G H tn un s t cs ds /\
  fl <= w2n s.vs_fmp /\ v IN V /\ op_taint tn (Var v) = {} /\
  (!site. FLOOKUP G v = SOME site ==> fl <= FST site) /\
  (!site. FLOOKUP H v = SOME site ==> fl <= FST site) /\
  i.inst_opcode = SETFMP /\ i.inst_operands = [Var v] /\ i.inst_outputs = [] /\
  step_inst fuel C' i t = OK t1 ==>
  ?w. step_inst fuel C i s = OK (s with vs_fmp := w) /\
      t1 = (t with vs_fmp := w) /\
      dload_boundary_core fl lo fs V Ws PG PH G H
        (step_taint i s (s with vs_fmp := w) tn) (step_taint i t t1 un)
        (s with vs_fmp := w) t1 cs ds
Proof
  rpt strip_tac >>
  `i.inst_opcode <> INVOKE` by simp[] >>
  drule_all setfmp_var_execution >> strip_tac >> gvs[step_inst_non_invoke] >>
  drule dload_boundary_vars >> simp[dload_vars_match_def] >>
  disch_then (qspec_then `v` mp_tac) >> simp[] >> strip_tac >>
  Cases_on `lookup_var v s` >> gvs[] >>
  rename1 `lookup_var v s = SOME x` >>
  rename1 `lookup_var v t = SOME y` >>
  `dload_value_word fl fs {} (FLOOKUP G v) (FLOOKUP H v) x y` by metis_tac[] >>
  `x = y` by
    (irule dload_restore_word_eq >>
     rpt (first_assum (irule_at Any)) >>
     drule dload_boundary_layout >> strip_tac >>
     drule dload_boundary_memory >> strip_tac >>
     fs[dload_memory_match_def] >> metis_tac[]) >>
  qexists_tac `y` >> simp[setfmp_var_taint] >>
  irule dload_boundary_core_restore >> simp[]
QED
