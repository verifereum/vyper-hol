(*
 * S7g for the final assembly optimizer: codegen_gas_surplus,
 * codegen_no_returndatacopy and codegen_gas_sufficient with prog' =
 * asm_opt_finalizer's output in place of prog, under
 * codegen_correct_asm_opt's hypotheses.  The unoptimized program's bounded
 * run (codegen_entry_asm_bounded_run) supplies the optimizer's step bound.
 * Decoder cuts carry a bounded protected trace through the optimizer
 * instead. The frame lemmas of asmFrameSurplus apply to either bound.
 *
 * TOP-LEVEL:
 *   codegen_gas_surplus_asm_opt - S7g's surplus bound for the optimized code
 *   codegen_no_returndatacopy_asm_opt - no RETURNDATACOPY in the optimized
 *     frame when prog has none
 *   codegen_gas_sufficient_asm_opt - S7g for the optimized code
 *)

Theory codegenGasAsmOpt
Ancestors
  asmOptFinalizerWithin asmOptFinalizerWithinOwn asmSymSemWithin
  codegenAsmOpt codegenEntryBounded asmFrameSurplus asmSymWithin asmOptNoRdc
  asmDataEnv contextCodegenRel
  venomRunBounded venomRetProps codegenAsmStaticWf codegenLabelDisciplined codegenEntryRel
  codegenCorrectness asmFrameRel asmRunBounded asmSymSem passSimulationDefs
  vfmDecreasesGas frameGas frameStep
  codegenSymOwnRel fnPlanPlaceRevertPostamble
  asmOptFinalizerOwn asmRelocDataEnv asmSymOwnStep asmSymOwnCode codegenEntrySim venomInst
  asmOwnProtectedReplay asmOwnProtectedWithin asmOptProtectedBound
  asmSymBridge codegenSymRel symFnSimSpec venomInstProps words arithmetic asmWf

Overload cut_gas[local] = ``2 * dimword (:256)``

Overload cut_suffix_steps[local] = ``\ctx prog.
  SUC (SUC (LENGTH (FLAT (MAP fn_insts ctx.ctx_functions))) * (LENGTH prog + 8))``

Triviality codegen_cut_protected_within:
  asm_static_wf p /\ code_labels_agree p lo /\
  (~allow_own ==> lo = SND (compute_label_offsets p)) /\
  (allow_own ==> target_code = b.as_code) /\
  asm_sym_rel_own lo p env b.as_code b (sym_init b) /\
  asm_run_bounded lo (build_offset_to_pc p) p cut_gas N b /\
  sym_decode_abort allow_own lo (build_offset_to_pc p) p env b.as_code
    ctx b (sym_init b) a out ==>
  sym_protected_within (sym_gas_ok cut_gas) p env target_code 1
    (N + 1 + cut_suffix_steps ctx p) (sym_init b)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `sym_decode_abort _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  simp_tac bool_ss [sym_decode_abort_def] >> strip_tac >>
  `sym_steps_own p env target_code nc (sym_init b) = SymOK scut /\ nc < N /\
   (!j t. j < nc /\ sym_steps_own p env target_code j (sym_init b) = SymOK t ==>
     t.sym_base.as_pc < LENGTH p /\ sym_gas_ok cut_gas (EL t.sym_base.as_pc p) t.sym_stack)` by
    (Cases_on `allow_own`
     >- (fs[sym_steps_mode_def] >> drule_all asm_run_bounded_own_prefix >> simp[]) >>
     fs[sym_steps_mode_def] >> qpat_x_assum `lo = _` SUBST_ALL_TAC >>
     `asm_sym_rel p env b (sym_init b)` by
       (mp_tac (Q.INST [`cs` |-> `b`, `own` |-> `b.as_code`, `ss` |-> `sym_init b`]
          asm_sym_rel_own_canonical) >> simp[]) >>
     drule_all asm_run_bounded_canonical_prefix >>
     disch_then (CONJUNCTS_THEN2 assume_tac (qspec_then `target_code` strip_assume_tac)) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `sym_protected_within (sym_gas_ok cut_gas) p env target_code 1
     (cut_suffix_steps ctx p) scut` by
    (qpat_assum `!target_code. _ ==> _` (qspec_then `target_code` mp_tac) >>
     impl_tac >- metis_tac[] >> simp[]) >>
  irule sym_protected_within_mono >> qexists_tac `nc + cut_suffix_steps ctx p` >>
  conj_tac >- decide_tac >>
  mp_tac (BETA_RULE (Q.INST [`P` |-> `sym_gas_ok cut_gas`,
    `n` |-> `nc`, `k` |-> `cut_suffix_steps ctx p`, `h` |-> `1`,
    `t` |-> `scut`, `own` |-> `target_code`, `s` |-> `sym_init b`]
    sym_protected_within_prepend)) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then ACCEPT_TAC
QED

(* The optimized program's run from the entry assembly state is bounded,
   uniformly in the entry state. *)
Theorem codegen_opt_run_bounded[local]:
  !rpolicy unit cplan prog prog' fuel M.
    generate_context_plan unit.cu_context = SOME cplan /\
    codegen_assembly rpolicy unit = SOME prog /\
    asm_opt_finalizer rpolicy prog = SOME prog' /\
    unit_shape_ok unit
    ==>
    ?N H. !Inv vs as.
      codegen_context_obligations Inv unit.cu_context cplan /\
      codegen_reachability_package Inv unit.cu_context vs /\
      label_flow_ok unit.cu_context /\ code_end_offset_ok Inv unit.cu_context /\
      sym_unit_static_ok unit /\
      vs.vs_code = assemble prog ++ vs.vs_data_section /\
      as.as_code = vs.vs_code /\
      codegen_asm_entry_rel cplan prog vs as /\
      venom_run_bounded fuel M unit.cu_context vs /\
      mem_inv (\ctx fn inst s. inst_create_size_ok inst s) unit.cu_context vs
      ==>
      asm_frame_prog_ok prog' /\
      asm_run_bounded (SND (compute_label_offsets prog'))
        (build_offset_to_pc prog') prog' H N
        (as with as_code := assemble prog' ++ vs.vs_data_section)
Proof
  rpt gen_tac >> strip_tac >>
  drule asm_opt_finalizer_refines_both >>
  disch_then (strip_assume_tac o REWRITE_RULE [relationTheory.RINTER]) >>
  (* without asm_static_wf prog the hypotheses contradict each other *)
  reverse (Cases_on `asm_static_wf prog`)
  >- (qexistsl_tac [`0`, `0`] >> rpt strip_tac >>
      `codegen_ready unit.cu_context` by
        fs[codegen_context_obligations_def] >>
      metis_tac[codegen_asm_static_wf]) >>
  drule_all asm_refines_run_bounded >>
  disch_then (qx_choose_then `c_within` assume_tac) >>
  qspecl_then [`rpolicy`, `unit`, `cplan`, `prog`, `fuel`, `M`] mp_tac
    codegen_entry_asm_bounded_run >>
  impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`N`, `H`] assume_tac) >>
  drule_all asm_opt_finalizer_protected_within >>
  disch_then (qx_choose_then `c_prot` assume_tac) >>
  qabbrev_tac `B = N + 1 + cut_suffix_steps unit.cu_context prog` >>
  qexistsl_tac [`MAX c_within c_prot * B`, `cut_gas`] >> rpt gen_tac >> strip_tac >>
  `asm_static_wf prog' /\ FILTER is_data_inst prog' = FILTER is_data_inst prog` by
    (qpat_x_assum `asm_refines _ _` mp_tac >> simp[asm_refines_def]) >>
  conj_tac >- metis_tac[asm_static_wf_frame_prog_ok] >>
  qabbrev_tac `x = vs.vs_data_section` >>
  `as.as_pc = 0` by fs[codegenEntrySimTheory.codegen_asm_entry_rel_def] >>
  (* the unoptimized run is bounded and uses its labels as labels *)
  SUBGOAL_THEN ``(?v. run_context fuel unit.cu_context vs = Halt v) \/
   (?a v. run_context fuel unit.cu_context vs = Abort a v)`` ASSUME_TAC
  >-
    (qspecl_then [`fuel`, `rpolicy`, `unit`, `cplan`, `prog`, `Inv`, `vs`,
                  `as`] mp_tac codegen_entry_asm_sim_state >>
     impl_tac >- simp[] >> strip_tac >>
     fs[venom_run_bounded_def, terminates_def] >>
     Cases_on `run_context fuel unit.cu_context vs` >>
     fs[run_context_not_ok]) >>
  qabbrev_tac `env = asm_data_env prog (assemble prog ++ x)` >>
  SUBGOAL_THEN ``label_disciplined env prog as \/
   (?a out. run_context fuel unit.cu_context vs = Abort a out /\
     sym_decode_abort F (SND (compute_label_offsets prog)) (build_offset_to_pc prog)
       prog env [] unit.cu_context as (sym_init as) a out)`` ASSUME_TAC
  >-
    (qspecl_then [`fuel`, `rpolicy`, `unit`, `cplan`, `prog`, `Inv`, `vs`,
                  `as`, `asm_data_env prog (assemble prog ++ x)`] mp_tac
       codegen_label_disciplined >>
     (impl_tac >- (rpt conj_tac >> fs[] >>
                   metis_tac[asmDataEnvTheory.asm_data_env_header_fdom,
                             asm_data_env_ok_asm_data_env])) >>
     simp[Abbr `env`]) >>
  `asm_run_bounded (SND (compute_label_offsets prog))
     (build_offset_to_pc prog) prog H N as` by
    (qpat_x_assum `!Inv vs as. _` irule >> simp[] >> metis_tac[]) >>
  `asm_run_bounded (SND (compute_label_offsets prog))
     (build_offset_to_pc prog) prog cut_gas N as` by
    metis_tac[asm_run_bounded_word_bound] >>
  qabbrev_tac `target_code = assemble prog' ++ x` >>
  qabbrev_tac `target = as with as_code := target_code` >>
  `target.as_pc = 0 /\ target.as_code = target_code /\ sym_init target = sym_init as` by
    simp[Abbr `target`, sym_init_def] >>
  qpat_x_assum `label_disciplined _ _ _ \/ _` strip_assume_tac
  >- (irule asm_run_bounded_mono >> qexists_tac `c_within * N` >> conj_tac
      >- (irule LESS_MONO_MULT2 >> simp[MAX_LE, Abbr `B`]) >>
      qpat_assum `!H k s x. _` (qspecl_then [`cut_gas`, `N`, `as`, `x`] mp_tac) >>
      fs[Abbr `target`, Abbr `target_code`, Abbr `env`]) >>
  `asm_data_env_lo_ok (SND (compute_label_offsets prog)) prog env as.as_code` by
    simp[Abbr `env`, asm_data_env_lo_ok_canonical, asm_data_env_ok_asm_data_env] >>
  `asm_sym_rel_own (SND (compute_label_offsets prog)) prog env as.as_code as (sym_init as)` by
    simp[asm_sym_rel_own_init] >>
  `asm_data_env prog' target_code = env` by
    (simp[Abbr `target_code`, Abbr `env`, EQ_SYM_EQ] >>
     irule asm_data_env_agree >> simp[]) >>
  `asm_data_env_lo_ok (SND (compute_label_offsets prog')) prog' env target_code` by
    metis_tac[asm_data_env_lo_ok_canonical, asm_data_env_ok_asm_data_env] >>
  `asm_sym_rel_own (SND (compute_label_offsets prog')) prog' env target_code target (sym_init as)` by
    metis_tac[asm_sym_rel_own_init] >>
  `sym_protected_within (sym_gas_ok cut_gas) prog env target_code 1 B (sym_init as)` by
    (mp_tac (Q.INST [`allow_own` |-> `F`, `p` |-> `prog`, `b` |-> `as`,
      `lo` |-> `SND (compute_label_offsets prog)`, `ctx` |-> `unit.cu_context`]
       codegen_cut_protected_within) >> simp[Abbr `B`]) >>
  `sym_protected_within (sym_gas_ok cut_gas) prog' env target_code 1
    (c_prot * B) (sym_init as)` by (first_x_assum irule >> simp[]) >>
  irule asm_run_bounded_mono >> qexists_tac `c_prot * B` >> conj_tac
  >- (irule LESS_MONO_MULT2 >> simp[MAX_LE]) >>
  irule asm_protected_within_run_bounded >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- simp[code_labels_agree_refl] >>
  qexistsl_tac [`env`,`1`,`target_code`,`sym_init as`] >>
  conj_tac >> first_assum ACCEPT_TAC
QED

(* TOP-LEVEL: codegen_gas_surplus for the optimized program. *)
Theorem codegen_gas_surplus_asm_opt:
  !rpolicy unit cplan prog prog' fuel M D.
    generate_context_plan unit.cu_context = SOME cplan /\
    codegen_assembly rpolicy unit = SOME prog /\
    asm_opt_finalizer rpolicy prog = SOME prog' /\
    unit_shape_ok unit
    ==>
    ?g. !g' Inv vs es s op r s'.
      g <= g' /\ wf_state (add_frame_gas g' es) /\
      g' <= frame_gas_left (add_frame_gas g' es) /\
      codegen_context_obligations Inv unit.cu_context cplan /\
      codegen_reachability_package Inv unit.cu_context vs /\
      label_flow_ok unit.cu_context /\ code_end_offset_ok Inv unit.cu_context /\
      sym_unit_static_ok unit /\
      vs.vs_code = assemble prog ++ vs.vs_data_section /\
      codegen_asm_entry_rel cplan prog vs
        (entry_asm_state vs (add_frame_gas g' es)) /\
      asm_frame_rel prog' vs.vs_data_section (add_frame_gas g' es)
        (entry_asm_state vs (add_frame_gas g' es) with
           as_code := assemble prog' ++ vs.vs_data_section)
        (add_frame_gas g' es) /\
      venom_run_bounded fuel M unit.cu_context vs /\
      mem_inv (\ctx fn inst s. inst_create_size_ok inst s) unit.cu_context vs /\
      frame_inst_at (add_frame_gas g' es) s op /\
      step_inst op s = (r, s') /\ LENGTH s'.contexts = LENGTH s.contexts
      ==>
      r <> INR (SOME OutOfGas) /\ D <= frame_gas_left s'
Proof
  rpt gen_tac >> strip_tac >>
  drule_all codegen_opt_run_bounded >>
  disch_then (qspecl_then [`fuel`, `M`] (qx_choosel_then [`N`, `H`] assume_tac)) >>
  qspecl_then [`H`, `N`, `D`] (qx_choose_then `g` assume_tac)
    asm_frame_gas_surplus >>
  qexists_tac `g` >> rpt gen_tac >> strip_tac >>
  qabbrev_tac `s0 = entry_asm_state vs (add_frame_gas g' es)` >>
  `s0.as_code = vs.vs_code` by simp[Abbr`s0`, entry_asm_state_def] >>
  `asm_frame_prog_ok prog' /\
   asm_run_bounded (SND (compute_label_offsets prog'))
     (build_offset_to_pc prog') prog' H N
     (s0 with as_code := assemble prog' ++ vs.vs_data_section)` by
    (qpat_x_assum `!Inv vs as. codegen_context_obligations _ _ _ /\ _ ==> _`
       (qspecl_then [`Inv`, `vs`, `s0`] mp_tac) >>
     impl_tac >- simp[] >> simp[]) >>
  qpat_x_assum `!prog data es0 a e s op r s'. asm_frame_prog_ok _ /\ _ ==> _`
    (qspecl_then [`prog'`, `vs.vs_data_section`, `add_frame_gas g' es`,
                  `s0 with as_code := assemble prog' ++ vs.vs_data_section`,
                  `add_frame_gas g' es`, `s`, `op`, `r`, `s'`] mp_tac) >>
  impl_tac >- simp[] >> simp[]
QED

(* TOP-LEVEL: codegen_no_returndatacopy for the optimized program. *)
Theorem codegen_no_returndatacopy_asm_opt:
  !rpolicy unit cplan prog prog' fuel M Inv vs es t.
    generate_context_plan unit.cu_context = SOME cplan /\
    codegen_assembly rpolicy unit = SOME prog /\
    asm_opt_finalizer rpolicy prog = SOME prog' /\
    unit_shape_ok unit /\
    codegen_context_obligations Inv unit.cu_context cplan /\
    codegen_reachability_package Inv unit.cu_context vs /\
    label_flow_ok unit.cu_context /\ code_end_offset_ok Inv unit.cu_context /\
    sym_unit_static_ok unit /\
    vs.vs_code = assemble prog ++ vs.vs_data_section /\
    codegen_asm_entry_rel cplan prog vs (entry_asm_state vs es) /\
    asm_frame_rel prog' vs.vs_data_section es
      (entry_asm_state vs es with
         as_code := assemble prog' ++ vs.vs_data_section) es /\
    venom_run_bounded fuel M unit.cu_context vs /\
    mem_inv (\ctx fn inst s. inst_create_size_ok inst s) unit.cu_context vs /\
    ~MEM (AsmOp "RETURNDATACOPY") prog
    ==>
    ~frame_inst_at es t ReturnDataCopy
Proof
  rpt gen_tac >> strip_tac >>
  drule_all codegen_opt_run_bounded >>
  disch_then (qspecl_then [`fuel`, `M`] (qx_choosel_then [`N`, `H`] assume_tac)) >>
  `(entry_asm_state vs es).as_code = vs.vs_code` by
    simp[entry_asm_state_def] >>
  qpat_x_assum `!Inv vs as. _`
    (qspecl_then [`Inv`, `vs`, `entry_asm_state vs es`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  qspecl_then [`N`, `prog'`, `vs.vs_data_section`, `es`,
               `entry_asm_state vs es with
                  as_code := assemble prog' ++ vs.vs_data_section`,
               `es`, `H`, `t`] mp_tac asm_frame_no_returndatacopy >>
  impl_tac >- (simp[] >> metis_tac[asm_opt_finalizer_no_returndatacopy]) >>
  simp[]
QED

(* TOP-LEVEL: codegen_gas_sufficient for the optimized program (S7g-opt):
   codegen_gas_surplus_asm_opt with D = 0. *)
Theorem codegen_gas_sufficient_asm_opt:
  !rpolicy unit cplan prog prog' fuel M.
    generate_context_plan unit.cu_context = SOME cplan /\
    codegen_assembly rpolicy unit = SOME prog /\
    asm_opt_finalizer rpolicy prog = SOME prog' /\
    unit_shape_ok unit
    ==>
    ?g. !g' Inv vs es.
      g <= g' /\ wf_state es /\
      codegen_context_obligations Inv unit.cu_context cplan /\
      codegen_reachability_package Inv unit.cu_context vs /\
      label_flow_ok unit.cu_context /\ code_end_offset_ok Inv unit.cu_context /\
      sym_unit_static_ok unit /\
      vs.vs_code = assemble prog ++ vs.vs_data_section /\
      codegen_asm_entry_rel cplan prog vs
        (entry_asm_state vs (add_frame_gas g' es)) /\
      asm_frame_rel prog' vs.vs_data_section (add_frame_gas g' es)
        (entry_asm_state vs (add_frame_gas g' es) with
           as_code := assemble prog' ++ vs.vs_data_section)
        (add_frame_gas g' es) /\
      venom_run_bounded fuel M unit.cu_context vs /\
      mem_inv (\ctx fn inst s. inst_create_size_ok inst s) unit.cu_context vs
      ==>
      ?r es'.
        run_call (add_frame_gas g' es) = SOME (r, es') /\
        ~(?op. frame_inst_raises (add_frame_gas g' es) OutOfGas op)
Proof
  rpt strip_tac >>
  drule_all codegen_gas_surplus_asm_opt >>
  disch_then (qspecl_then [`fuel`, `M`, `0`] strip_assume_tac) >>
  qexists_tac `g` >> rpt strip_tac >>
  Cases_on `run_call (add_frame_gas g' es)` >- fs[run_call_eq_tr] >>
  rename1 `run_call _ = SOME res` >> PairCases_on `res` >>
  qexistsl_tac [`res0`, `res1`] >> simp[] >>
  rpt strip_tac >> gvs[frame_inst_raises_def] >>
  `wf_state (add_frame_gas g' es) /\
   g' <= frame_gas_left (add_frame_gas g' es)` by
    metis_tac[add_frame_gas_wf_state, wf_state_frame_gas_left] >>
  `LENGTH s.contexts = LENGTH (add_frame_gas g' es).contexts` by
    fs[frame_inst_at_step] >>
  first_x_assum (qspecl_then [`g'`, `Inv`, `vs`, `es`, `s`, `op`, `s'`]
                   mp_tac) >>
  metis_tac[]
QED

(* The unoptimized assembly runs with the installed bytes and relocated
   data labels. The optimizer's symbolic bound then gives a concrete bound
   for the optimized assembly from the same state. *)
Theorem codegen_opt_run_bounded_own[local]:
  !rpolicy unit cplan prog prog' fuel M.
    generate_context_plan unit.cu_context = SOME cplan /\
    codegen_assembly rpolicy unit = SOME prog /\
    asm_opt_finalizer rpolicy prog = SOME prog' /\
    unit_shape_ok unit
    ==>
    ?N H. !Inv vs as.
      codegen_context_obligations Inv unit.cu_context cplan /\
      codegen_reachability_package Inv unit.cu_context vs /\
      label_flow_own_ok unit.cu_context /\ code_end_offset_ok Inv unit.cu_context /\
      sym_unit_static_ok unit /\
      vs.vs_code = assemble prog' ++ vs.vs_data_section /\
      as.as_code = vs.vs_code /\
      codegen_asm_entry_rel_reloc (lo_reloc prog prog') cplan prog vs as /\
      venom_run_bounded fuel M unit.cu_context vs /\
      mem_inv (\ctx fn inst s. inst_create_size_ok inst s) unit.cu_context vs
      ==>
      asm_frame_prog_ok prog' /\
      asm_run_bounded (SND (compute_label_offsets prog'))
        (build_offset_to_pc prog') prog' H N as
Proof
  rpt gen_tac >> strip_tac >>
  reverse (Cases_on `asm_static_wf prog`)
  >- (qexistsl_tac [`0`, `0`] >> rpt strip_tac >>
      metis_tac[codegen_context_obligations_def, codegen_asm_static_wf]) >>
  `asm_static_wf prog' /\ FILTER is_data_inst prog' = FILTER is_data_inst prog` by
    metis_tac[asm_opt_finalizer_refines_own, asm_refines_own_def] >>
  drule asm_opt_finalizer_within_own >> BETA_TAC >> simp[] >>
  disch_then assume_tac >>
  qspecl_then [`prog`, `prog'`] mp_tac asm_refines_run_bounded_own >>
  (impl_tac >- simp[]) >>
  disch_then (qx_choose_then `c_within` assume_tac) >>
  qspecl_then [`rpolicy`, `unit`, `cplan`, `prog`, `fuel`, `M`] mp_tac
    codegen_entry_asm_bounded_run_reloc >>
  impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`N`, `H`] assume_tac) >>
  drule_all asm_opt_finalizer_protected_within >>
  disch_then (qx_choose_then `c_prot` assume_tac) >>
  qabbrev_tac `B = N + 1 + cut_suffix_steps unit.cu_context prog` >>
  qexistsl_tac [`MAX c_within c_prot * B`, `cut_gas`] >> rpt gen_tac >> strip_tac >>
  conj_tac >- metis_tac[asm_static_wf_frame_prog_ok] >>
  qabbrev_tac `lo = lo_reloc prog prog'` >>
  qabbrev_tac `env = asm_data_env prog' as.as_code` >>
  `code_labels_agree prog lo` by simp[Abbr `lo`, lo_reloc_code_labels_agree] >>
  `(!l. MEM (AsmDataHeader l) prog ==> l IN FDOM env) /\
   asm_data_env_lo_ok lo prog env as.as_code` by
    (simp[Abbr `lo`, Abbr `env`] >> irule lo_reloc_data_env >> simp[]) >>
  `asm_data_env_lo_ok (SND (compute_label_offsets prog')) prog' env as.as_code` by
    simp[Abbr `env`, asm_data_env_lo_ok_canonical, asm_data_env_ok_asm_data_env] >>
  SUBGOAL_THEN ``(?v. run_context fuel unit.cu_context vs = Halt v) \/
   (?a v. run_context fuel unit.cu_context vs = Abort a v)`` ASSUME_TAC
  >-
    (drule_all codegen_entry_selection >> strip_tac >>
     `lookup_function fe.fn_name unit.cu_context.ctx_functions = SOME fe` by
       simp[lookup_function_def, listTheory.FIND_thm] >>
     `EVERY (\inst. ~MEM inst.inst_opcode [RET; RETFMP; DRET]) (fn_insts fe)` by
       metis_tac[codegen_entry_no_returns] >>
     `!ret v. run_context fuel unit.cu_context vs <> IntRet ret v` by
       (rpt gen_tac >> irule run_context_not_int_ret >> rpt strip_tac >> gvs[]) >>
     fs[venom_run_bounded_def, terminates_def] >>
     Cases_on `run_context fuel unit.cu_context vs` >> fs[run_context_not_ok]) >>
  SUBGOAL_THEN ``label_disciplined_own env as.as_code prog as \/
   (?a out. run_context fuel unit.cu_context vs = Abort a out /\
     sym_decode_abort T lo (build_offset_to_pc prog) prog env as.as_code
       unit.cu_context as (sym_init as) a out)`` ASSUME_TAC
  >-
    (qspecl_then [`T`, `lo`, `as.as_code`, `fuel`, `rpolicy`, `unit`,
      `cplan`, `prog`, `Inv`, `vs`, `as`, `env`] mp_tac
        codegen_label_disciplined_mode >> simp[]) >>
  `asm_run_bounded lo (build_offset_to_pc prog) prog H N as` by
    (qpat_x_assum `!lo Inv vs as. _`
      (qspecl_then [`lo`, `Inv`, `vs`, `as`] mp_tac) >> simp[]) >>
  `as.as_pc = 0` by fs[codegen_asm_entry_rel_reloc_def] >>
  `asm_run_bounded lo (build_offset_to_pc prog) prog cut_gas N as` by
    metis_tac[asm_run_bounded_word_bound] >>
  qpat_x_assum `label_disciplined_own _ _ _ _ \/ _` strip_assume_tac
  >- (irule asm_run_bounded_mono >> qexists_tac `c_within * N` >> conj_tac
      >- (irule LESS_MONO_MULT2 >> simp[MAX_LE, Abbr `B`]) >>
      qpat_assum `!H k s env lo lo'. _`
        (qspecl_then [`cut_gas`,`N`,`as`,`env`,`lo`,`SND (compute_label_offsets prog')`]
          mp_tac) >> simp[code_labels_agree_refl]) >>
  `asm_sym_rel_own lo prog env as.as_code as (sym_init as) /\
   asm_sym_rel_own (SND (compute_label_offsets prog')) prog' env as.as_code as (sym_init as)` by
    simp[asm_sym_rel_own_init] >>
  `sym_protected_within (sym_gas_ok cut_gas) prog env as.as_code 1 B (sym_init as)` by
    (mp_tac (Q.INST [`allow_own` |-> `T`, `p` |-> `prog`, `b` |-> `as`,
        `ctx` |-> `unit.cu_context`, `target_code` |-> `as.as_code`]
       codegen_cut_protected_within) >> simp[Abbr `B`]) >>
  `sym_protected_within (sym_gas_ok cut_gas) prog' env as.as_code 1
    (c_prot * B) (sym_init as)` by (first_x_assum irule >> simp[]) >>
  irule asm_run_bounded_mono >> qexists_tac `c_prot * B` >> conj_tac
  >- (irule LESS_MONO_MULT2 >> simp[MAX_LE]) >>
  irule asm_protected_within_run_bounded >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- simp[code_labels_agree_refl] >>
  qexistsl_tac [`env`,`1`,`as.as_code`,`sym_init as`] >>
  conj_tac >> first_assum ACCEPT_TAC
QED

Theorem codegen_gas_surplus_asm_opt_own:
  !rpolicy unit cplan prog prog' fuel M D.
    generate_context_plan unit.cu_context = SOME cplan /\
    codegen_assembly rpolicy unit = SOME prog /\
    asm_opt_finalizer rpolicy prog = SOME prog' /\
    unit_shape_ok unit
    ==>
    ?g. !g' Inv vs es s op r s'.
      g <= g' /\ wf_state (add_frame_gas g' es) /\
      g' <= frame_gas_left (add_frame_gas g' es) /\
      codegen_context_obligations Inv unit.cu_context cplan /\
      codegen_reachability_package Inv unit.cu_context vs /\
      label_flow_own_ok unit.cu_context /\ code_end_offset_ok Inv unit.cu_context /\
      sym_unit_static_ok unit /\
      vs.vs_code = assemble prog' ++ vs.vs_data_section /\
      codegen_asm_entry_rel_reloc (lo_reloc prog prog') cplan prog vs
        (entry_asm_state vs (add_frame_gas g' es)) /\
      asm_frame_rel prog' vs.vs_data_section (add_frame_gas g' es)
        (entry_asm_state vs (add_frame_gas g' es))
        (add_frame_gas g' es) /\
      venom_run_bounded fuel M unit.cu_context vs /\
      mem_inv (\ctx fn inst s. inst_create_size_ok inst s) unit.cu_context vs /\
      frame_inst_at (add_frame_gas g' es) s op /\
      step_inst op s = (r, s') /\ LENGTH s'.contexts = LENGTH s.contexts
      ==>
      r <> INR (SOME OutOfGas) /\ D <= frame_gas_left s'
Proof
  rpt gen_tac >> strip_tac >>
  drule_all codegen_opt_run_bounded_own >>
  disch_then (qspecl_then [`fuel`, `M`]
    (qx_choosel_then [`N`, `H`] assume_tac)) >>
  qspecl_then [`H`, `N`, `D`] (qx_choose_then `g` assume_tac)
    asm_frame_gas_surplus >>
  qexists_tac `g` >> rpt gen_tac >> strip_tac >>
  qabbrev_tac `s0 = entry_asm_state vs (add_frame_gas g' es)` >>
  `s0.as_code = vs.vs_code` by simp[Abbr`s0`, entry_asm_state_def] >>
  `asm_frame_prog_ok prog' /\
   asm_run_bounded (SND (compute_label_offsets prog'))
     (build_offset_to_pc prog') prog' H N s0` by
    (qpat_x_assum `!Inv vs as. codegen_context_obligations _ _ _ /\ _ ==> _`
       (qspecl_then [`Inv`, `vs`, `s0`] mp_tac) >>
     simp[]) >>
  qpat_x_assum `!prog data es0 a e s op r s'. asm_frame_prog_ok _ /\ _ ==> _`
    (qspecl_then [`prog'`, `vs.vs_data_section`, `add_frame_gas g' es`,
                  `s0`, `add_frame_gas g' es`, `s`, `op`, `r`, `s'`] mp_tac) >>
  impl_tac >- simp[] >>
  simp[]
QED

Theorem codegen_gas_sufficient_asm_opt_own:
  !rpolicy unit cplan prog prog' fuel M.
    generate_context_plan unit.cu_context = SOME cplan /\
    codegen_assembly rpolicy unit = SOME prog /\
    asm_opt_finalizer rpolicy prog = SOME prog' /\
    unit_shape_ok unit
    ==>
    ?g. !g' Inv vs es.
      g <= g' /\ wf_state es /\
      codegen_context_obligations Inv unit.cu_context cplan /\
      codegen_reachability_package Inv unit.cu_context vs /\
      label_flow_own_ok unit.cu_context /\ code_end_offset_ok Inv unit.cu_context /\
      sym_unit_static_ok unit /\
      vs.vs_code = assemble prog' ++ vs.vs_data_section /\
      codegen_asm_entry_rel_reloc (lo_reloc prog prog') cplan prog vs
        (entry_asm_state vs (add_frame_gas g' es)) /\
      asm_frame_rel prog' vs.vs_data_section (add_frame_gas g' es)
        (entry_asm_state vs (add_frame_gas g' es))
        (add_frame_gas g' es) /\
      venom_run_bounded fuel M unit.cu_context vs /\
      mem_inv (\ctx fn inst s. inst_create_size_ok inst s) unit.cu_context vs
      ==>
      ?r es'.
        run_call (add_frame_gas g' es) = SOME (r, es') /\
        ~(?op. frame_inst_raises (add_frame_gas g' es) OutOfGas op)
Proof
  rpt strip_tac >>
  drule_all codegen_gas_surplus_asm_opt_own >>
  disch_then (qspecl_then [`fuel`, `M`, `0`] strip_assume_tac) >>
  qexists_tac `g` >> rpt strip_tac >>
  Cases_on `run_call (add_frame_gas g' es)` >- fs[run_call_eq_tr] >>
  rename1 `run_call _ = SOME res` >> PairCases_on `res` >>
  qexistsl_tac [`res0`, `res1`] >> simp[] >>
  rpt strip_tac >> gvs[frame_inst_raises_def] >>
  `wf_state (add_frame_gas g' es) /\
   g' <= frame_gas_left (add_frame_gas g' es)` by
    metis_tac[add_frame_gas_wf_state, wf_state_frame_gas_left] >>
  `LENGTH s.contexts = LENGTH (add_frame_gas g' es).contexts` by
    fs[frame_inst_at_step] >>
  first_x_assum (qspecl_then [`g'`, `Inv`, `vs`, `es`, `s`, `op`, `s'`]
                   mp_tac) >>
  metis_tac[]
QED
