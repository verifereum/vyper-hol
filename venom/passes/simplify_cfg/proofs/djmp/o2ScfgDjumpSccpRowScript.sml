Theory o2ScfgDjumpSccpRow
Ancestors
  o2ScfgDjumpInvariantDefs o2UnitShapeDefs o1PassContract venomPassSchedule
  venomWf venomInst simplifyCfgDefs unitShapeDefs venomWeakSsaDefs venomPassDispatcher
  o2ScfgDjumpSccpO2Shape o2ScfgDjumpSccpShape o2ScfgDjumpSccp sccpWeakSsa
  o2ScfgOpcodeAbsenceEarly o2ScfgOpcodeAbsenceLocal o2ScfgOpcodeAbsenceFrame o2ScfgOpcodeAbsenceSsa
  o2ScfgOpcodeAbsenceCfg o2ScfgOpcodeAbsenceMemMerge o2ScfgOpcodeAbsenceAlgebraic
  o2ScfgOpcodeAbsenceLoadElim
  deadStoreElimRefProps[qualified,ignore_grammar]
  copyFwdOpcodes ctxLookupAgreeHelpers simplifyCfgInvariant o1MakeSsaFormats
  loadElimRoundStructure loadElimDefs list

Theorem o2_sccp_row:
  !b rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_SCCP) unit s f out /\
    scfg_djmp_inv b f /\
    fn_shape_ok_at ShapeO2 f /\ wf_function f /\ fn_inst_wf f /\ wf_ssa f /\
    first_block_no_phi f /\ first_block_no_preds f ==>
    scfg_djmp_inv b out.fpo_function /\
    fn_shape_ok_at ShapeO2 out.fpo_function /\
    (wf_function out.fpo_function /\ fn_inst_wf out.fpo_function) /\
    (ssa_weak out.fpo_function /\ first_block_no_phi out.fpo_function /\
     simplify_cfg_fn_ok out.fpo_function) /\
    first_block_no_preds out.fpo_function
Proof
  rpt gen_tac >> strip_tac >>
  conj_tac >- metis_tac[o2_sccp_preserves_djmp_inv] >>
  qpat_x_assum `fn_pass_step _ _ _ _ _ _` mp_tac >>
  simp[fn_pass_step_def, execute_configured_fn_pass_def] >> strip_tac >>
  gvs[fn_pass_output_def] >>
  rpt conj_tac
  >- metis_tac[scfg_sccp_shape_o2]
  >- metis_tac[scfg_sccp_wf]
  >- metis_tac[scfg_sccp_wf]
  >- metis_tac[sccp_ssa_weak]
  >- metis_tac[scfg_sccp_entry_facts]
  >- metis_tac[scfg_fn_ok_weak_ssa, sccp_ssa_weak, scfg_sccp_entry_facts] >>
  metis_tac[scfg_sccp_entry_facts]
QED

Triviality forwarding_opcode_absence:
  (!inst. MEM inst (fn_insts g) ==>
    inst.inst_opcode = NOP \/
    ?src. MEM src (fn_insts f) /\ inst.inst_opcode = src.inst_opcode) ==>
  excluded <> NOP /\ EVERY (\i. i.inst_opcode <> excluded) (fn_insts f) ==>
  EVERY (\i. i.inst_opcode <> excluded) (fn_insts g)
Proof
  simp[EVERY_MEM] >> metis_tac[]
QED

Triviality dse_opcode_absence:
  excluded <> NOP /\ EVERY (\i. i.inst_opcode <> excluded) (fn_insts f) ==>
  EVERY (\i. i.inst_opcode <> excluded)
    (fn_insts (deadStoreElimRefDefs$dse_ref_function_space space f))
Proof
  simp[EVERY_MEM] >>
  metis_tac[deadStoreElimRefPropsTheory.dse_ref_function_space_inst_origin]
QED

Triviality ricf_opcode_absence:
  ricf_transform_function rule meta fns rma f = SOME g /\
  excluded <> NOP /\ EVERY (\i. i.inst_opcode <> excluded) (fn_insts f) ==>
  EVERY (\i. i.inst_opcode <> excluded) (fn_insts g)
Proof
  strip_tac >> irule (Q.INST [`f` |-> `f`] forwarding_opcode_absence) >>
  simp[] >> metis_tac[ricf_opcode_origin]
QED

Theorem execute_o2_fn_pass_opcode_absence:
  !op pass rp unit s f out.
    MEM op [MEMTOP; DJMP; ALLOCA] /\
    MEM pass o2_fn_passes /\
    (op = ALLOCA ==> MEM pass (TAKE 18 (DROP 37 o2_fn_passes))) /\
    execute_configured_fn_pass rp pass unit s f = SOME out /\
    EVERY (\i. i.inst_opcode <> op) (fn_insts f) ==>
    EVERY (\i. i.inst_opcode <> op) (fn_insts out.fpo_function)
Proof
  simp[MEM] >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `op = ALLOCA ==> _`
    (assume_tac o REWRITE_RULE [EVAL ``TAKE 18 (DROP 37 o2_fn_passes)``]) >>
  qpat_x_assum `MEM pass o2_fn_passes` mp_tac >>
  simp[o2_fn_passes_def] >>
  disch_then (REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) >>
  qpat_x_assum `execute_configured_fn_pass _ _ _ _ _ = SOME out` mp_tac >>
  simp[NoAsms, execute_configured_fn_pass_def, fn_pass_output_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  rpt (pairarg_tac >> gvs[fn_pass_output_def]) >>
  fs[scfg_opcode_absence_simplify, scfg_opcode_absence_phi_elim,
     scfg_opcode_absence_affine, scfg_opcode_absence_assign_elim,
     scfg_opcode_absence_remove_unused, scfg_opcode_absence_cse,
     scfg_opcode_absence_dft, cse_opcode_absence, remove_unused_opcode_absence] >>
  let
    fun at_opcode opcode th =
      SIMP_RULE (srw_ss()) [] (Q.INST [`excluded` |-> opcode, `op` |-> opcode] th)
    val direct = [scfg_opcode_absence_make_ssa, scfg_opcode_absence_algebraic,
      scfg_opcode_absence_sccp, scfg_opcode_absence_mem2var,
      scfg_opcode_absence_revert_to_assert, scfg_opcode_absence_lower_dload,
      scfg_opcode_absence_concretize, scfg_opcode_absence_fmp_lower,
      scfg_opcode_absence_mem_merge, scfg_opcode_absence_branch,
      scfg_opcode_absence_assert_combiner, scfg_opcode_absence_fmp_prune,
      scfg_opcode_absence_sue, scfg_opcode_absence_cfg_norm, ricf_opcode_absence]
    val from_origin = [dse_opcode_absence,
      MATCH_MP forwarding_opcode_absence (Q.GEN `inst` ircf_opcode_origin)]
    fun cases opcode =
      (first_assum (mp_tac o MATCH_MP (at_opcode opcode scfg_opcode_absence_simplify)) >>
       fs[] >> NO_TAC) ::
      map (fn th => drule_all_then ACCEPT_TAC (at_opcode opcode th)) direct @
      map (fn th => irule (at_opcode opcode th) >> first_assum ACCEPT_TAC) from_origin @
      [(qpat_assum `load_elim_function_supplied s f = (_, _)` (fn _ =>
          mp_tac (Q.INST [`su` |-> `s`, `fn` |-> `f`]
            (at_opcode opcode scfg_opcode_absence_load_elim))) >>
        fs[] >> NO_TAC)]
  in
    FIRST (cases `MEMTOP` @ cases `DJMP` @
      map (fn th => drule_all_then ACCEPT_TAC (at_opcode `ALLOCA` th))
        [scfg_opcode_absence_algebraic,scfg_opcode_absence_sccp,scfg_opcode_absence_fmp_lower,
         scfg_opcode_absence_mem_merge,scfg_opcode_absence_branch,scfg_opcode_absence_assert_combiner] @
      [ALL_TAC])
  end >>
  TRY (qpat_assum `simplify_cfg_fn_with_labels f = _` (K ALL_TAC) >>
       mp_tac (Q.INST [`f` |-> `f`,`R` |-> `\opc. opc <> ALLOCA`]
         simplify_cfg_fn_with_labels_opcodes) >> fs[]) >>
  TRY (qpat_assum `make_ssa_current_fn s f = _` (K ALL_TAC) >>
       drule (Q.INST [`P` |-> `\lbl opc. opc <> ALLOCA`] make_ssa_current_fn_opcodes) >>
       fs[fn_insts_def,fn_insts_EVERY_block]) >>
  qpat_assum `load_elim_function_supplied s f = (_, _)`
    (SUBST1_TAC o SYM o REWRITE_RULE [pairTheory.FST] o AP_TERM ``FST : ir_function # ir_supply -> ir_function``) >>
  PURE_REWRITE_TAC [load_elim_function_supplied_def,LET_THM,pairTheory.UNCURRY] >> BETA_TAC >>
  ntac 5 (irule load_elim_round_opcode_absence >> simp[])
QED

Theorem o2_fn_pass_preserves_opcode_absence:
  !op pass rp unit s f out.
    MEM op [MEMTOP; DJMP; ALLOCA] /\
    MEM pass o2_fn_passes /\
    (op = ALLOCA ==> MEM pass (TAKE 18 (DROP 37 o2_fn_passes))) /\
    fn_pass_step rp pass unit s f out /\
    EVERY (\i. i.inst_opcode <> op) (fn_insts f) ==>
    EVERY (\i. i.inst_opcode <> op) (fn_insts out.fpo_function)
Proof
  metis_tac[fn_pass_step_def, execute_o2_fn_pass_opcode_absence]
QED
