(*
 * Scratch statements: LoadElimination at 44 inside the stretch at 38 to 56,
 * from a root that may be static.  fmp_stretch_root asks that a static source
 * run does not halt exceptionally.  Every Theorem here is a statement only,
 * its proof is `cheat`.
 *)
Theory o2StretchStaticCandidates
Ancestors
  o2AbortLift o2FmpFrameInvariant
  o2FmpLoweringHandoffDefs o2MiddleStretchDefs o2PassContract o1PassContract
  o2UnitShapeDefs loadElimSites dftRunRel ctxLookupAgree fcgDefs
  gasEventPadding gasEvents gasCount venomPassSchedule venomWf
  venomExecSemantics venomInst venomState list option

(* ===== LoadElimination at 44 ===== *)

(* mid_le44_fixed_filling with a static entry state allowed. *)
Theorem mid_le44_static_filling:
  MEM g (ctx_fn_names C) /\
  lookup_function g (stretch_ctx C form 43 g).ctx_functions = SOME (form 43 g) /\
  lookup_function g (stretch_ctx C form 44 g).ctx_functions = SOME (form 44 g) /\
  fn_pass_step rpolicy (EL 43 o2_fn_passes) observed sp (form 43 g) out /\
  out.fpo_function = form 44 g /\
  o1_fn_shape_at ShapeO2 (stretch_ctx C form 43 g) (form 43 g) /\
  wf_ssa (form 43 g) /\
  fn_calls_within (\h. list_precedes h g names) (form 43 g) /\
  callee_first names (MAP (form 56) (ctx_fn_names C)) /\
  EVERY (\fn. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn))
    (stretch_ctx C form 43 g).ctx_functions /\
  (!s. Guard (stretch_ctx C form 43 g) (form 43 g) s ==>
       ctx_labels_bound (stretch_ctx C form 43 g) s.vs_labels /\
       (s.vs_call_ctx.cc_static ==>
        !fuel u. run_blocks fuel (stretch_ctx C form 43 g) (form 43 g) s <>
                 Abort ExHalt_abort u) /\
       le_sites_ok (stretch_ctx C form 43 g) (form 43 g) s) ==>
  mid_fn_rel Guard (\e. F) (stretch_ctx C form 43 g) (stretch_ctx C form 44 g)
    (form 43 g) (form 44 g)
Proof
  cheat
QED

(* ===== The guard at 44, from the relation up to 43 ===== *)

(* X1 and g1 are the stretch context and the function at 43.  The last two
   premises are the relation's own conditions on the readings;
   fmp_stretch_mid_compose hands its Guard premise the first only. *)
Theorem fmp_stretch_static_guard:
  fmp_stretch_fn_rel del X X1 vs' fmp eom g g1 /\
  fmp_stretch_root D X X1 vs' fmp eom gs /\
  fmp_stretch_entry D X (fmp_src_root vs' fmp gs) vs' fmp eom
    sm lo stk PG G tn p fl g g1 ei s u /\
  (!fuel. gas_event_pad del (gas_events_blocks fuel X g s)
            s.vs_gas_readings u.vs_gas_readings) /\
  (!fuel. (?ir v. run_blocks fuel X g s = IntRet ir v) \/
          (?v. run_blocks fuel X g s = Halt v) ==>
     DROP (gas_count_blocks fuel X g s) s.vs_gas_readings =
     DROP (LENGTH (FILTER (\e. ~del e) (gas_events_blocks fuel X g s)))
       u.vs_gas_readings) ==>
  u.vs_call_ctx.cc_static ==>
  !fuel v. run_blocks fuel X1 g1 u <> Abort ExHalt_abort v
Proof
  strip_tac >> strip_tac >>
  qpat_assum `fmp_stretch_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (MAP_EVERY assume_tac o CONJUNCTS o SRULE [fmp_stretch_entry_def, LET_THM]) >>
  `EVERY wf_function X.ctx_functions` by metis_tac[o2FmpCallEntryTheory.fmp_stretch_root_wf] >>
  `?stk1. stack_gas_variant stk stk1 /\
       frame_reachable F (fmp_src_root vs' fmp gs) X stk1 PG G tn g ei
         (s with vs_gas_readings := s.vs_gas_readings)` by
    (mp_tac (Q.INST [`root` |-> `fmp_src_root vs' fmp gs`,
        `gf` |-> `gs`, `zs0` |-> `s.vs_gas_readings`, `C` |-> `X`,
        `fn` |-> `g`, `i` |-> `ei`]
        frameContinuationReplayTheory.frame_reachable_at_filling) >>
     fs[GSYM stack_gas_variant_def, fmp_src_root_def] >> metis_tac[]) >>
  `raw_reachable (fmp_src_root vs' fmp gs) X g ei s` by
    (fs[] >> metis_tac[frameRawProjectionTheory.frame_reachable_raw]) >>
  `MEM g X.ctx_functions /\ wf_function g` by
    metis_tac[contextRawReachableTheory.raw_reachable_members, EVERY_MEM] >>
  `vs'.vs_call_ctx.cc_static` by
    (drule dftGasInvOracleFrameTheory.raw_reachable_call_ctx >>
     fs[fmp_src_root_def] >> strip_tac >> fs[]) >>
  `!fuel v. run_context fuel X (fmp_src_root vs' fmp gs) <> Abort ExHalt_abort v` by
    fs[fmp_stretch_root_def] >>
  `fn_entry_inv (raw_reachable (fmp_src_root vs' fmp gs)) X g s` by
    (simp[contextCodegenRelTheory.fn_entry_inv_def] >> rpt strip_tac >>
     fs[contextCodegenRelTheory.enters_block_def, o1PassLiftTheory.fn_entry_state_def] >>
     drule_all venomExecProofsTheory.eval_phis_no_prev >> strip_tac >>
     `s with vs_inst_idx := 0 = s` by simp[venom_state_component_equality] >>
     `s1 = s` by metis_tac[] >>
     qpat_x_assum `s1 = s` SUBST_ALL_TAC >>
     `inst = ei` by
       (qpat_x_assum `active_inst g ei s`
          (strip_assume_tac o REWRITE_RULE [contextCodegenRelTheory.active_inst_def]) >>
        qpat_x_assum `active_inst g inst s`
          (strip_assume_tac o REWRITE_RULE [contextCodegenRelTheory.active_inst_def]) >>
        metis_tac[venomExecProofsTheory.wf_lookup_block, SOME_11]) >>
     qpat_x_assum `inst = ei` SUBST_ALL_TAC >> fs[]) >>
  `!fuel v. run_blocks fuel X g s <> Abort ExHalt_abort v` by
    metis_tac[run_context_no_exceptional_halt_entry] >>
  rpt gen_tac >> strip_tac >>
  `?k. fmp_stretch_res D X (fmp_src_root vs' fmp (p ++ s.vs_gas_readings))
         eom sm fl stk g (run_blocks k X g s) (Abort ExHalt_abort v)` by
    (qpat_assum `fmp_stretch_fn_rel _ _ _ _ _ _ _ _`
       (mp_tac o SRULE [fmp_stretch_fn_rel_def, LET_THM]) >>
     disch_then (qspecl_then
       [`gs`, `sm`, `lo`, `stk`, `PG`, `G`, `tn`, `p`, `fl`, `ei`, `s`, `u`, `D`] mp_tac) >>
     impl_tac >- (simp[] >> first_assum ACCEPT_TAC) >>
     simp[runs_rel_def] >> strip_tac >>
     qpat_assum `!k. terminates (run_blocks k X1 g1 u) ==> _`
       (qspec_then `fuel` mp_tac) >>
     impl_tac >- fs[passSimulationDefsTheory.terminates_def] >>
     disch_then (qx_choose_then `k0` strip_assume_tac) >> qexists_tac `k0` >>
     qpat_assum `run_blocks fuel X1 g1 u = _` (PURE_REWRITE_TAC o single o GSYM) >>
     first_assum ACCEPT_TAC) >>
  qpat_assum `!fuel v. run_blocks fuel X g s <> Abort ExHalt_abort v`
    (qspec_then `k` mp_tac) >>
  Cases_on `run_blocks k X g s` >> fs[fmp_stretch_res_def]
QED
