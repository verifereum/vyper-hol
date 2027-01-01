(*
 * Scratch, statements only: the texts between the walk's rows and the inputs
 * of the ConcretizeMemLoc stage at position 37 (o2ConcretizeCutScratch).
 * Every Theorem whose proof is `cheat` is a statement, not a result.
 *)
Theory o2ConcretizeInputsScratch
Ancestors
  o2ConcretizeCutScratch o2GasChain o2FnRowCheck o2PassContract o1PassContract
  o2MiddleStretchDefs o1SafeUpto contextCodegenRel venomPassSchedule venomExecSemantics venomWf
  cfgWf venomInst venomState list o2ScfgDjumpAbsence venomFnInstsProofs rich_list
  o2ConcretizeSuffixMetadataScratch unitMemInv frameRawProjection[qualified]

(* view_mems_kept of o2ConcretizeCutScratch for the walk view at 37: no pass
   after ConcretizeMemLoc writes fn_mems_used. *)
Theorem o2_walk_view_mems_kept:
  walk_view_at ShapeO2 o2_fn_row_djmp_inv rpolicy 37 (DROP 37 o2_fn_passes)
    C' fn observed /\
  MEM name (fn_invoke_targets fn) /\
  lookup_function name C'.ctx_functions = SOME g' ==>
  ?g. lookup_function name observed.cu_context.ctx_functions = SOME g /\
      g.fn_name = g'.fn_name /\ g.fn_mems_used = g'.fn_mems_used
Proof
  rw[walk_view_at_def] >> first_x_assum drule_all >> strip_tac >>
  qexists_tac `g` >> simp[] >>
  conj_tac
  >- (drule fn_steps_from_fn_steps >>
      metis_tac[concretizeAnalysisMetadataScheduleTheory.fn_steps_name]) >>
  mp_tac (Q.SPECL [`DROP 37 o2_fn_passes`,`37`,`g'`,`g`]
    (Q.INST [`C` |-> `C'`] o2_suffix_mems_used)) >> simp[]
QED

(* o1_safe_upto_alloca_frontier with the O2 cut. *)
Theorem o2_safe_cut_alloca_frontier:
  EVERY wf_function C.ctx_functions /\ o2_safe_cut D lo n C vs ==>
  alloca_frontier_upto n C vs
Proof
  rw[alloca_frontier_upto_def, o2_safe_cut_def, mem_inv_raw_reachable] >>
  drule_all frameRawProjectionTheory.frame_reachable_raw >> strip_tac >>
  first_x_assum drule >> simp[raw_mem_ok_def]
QED

(* What the O1 stage read from its row before the pass. *)
Theorem o2_fn_row_36_ssa_facts:
  wf_function fn /\ o2_fn_row_djmp_inv 36 fn ==>
  ssa_form fn /\ all_reachable fn /\ fn_defs_reach_uses fn
Proof
  simp[o2_fn_row_djmp_inv_def, o2_fn_row_def] >> strip_tac >>
  metis_tac[wf_ssa_def, venomWfPropsTheory.wf_ssa_defs_reach_uses]
QED

(* The walk's row to the row the stage texts ask. *)
Theorem o2_fn_row_no_djmp_inv:
  o2_fn_row_no_djmp k fn ==> o2_fn_row_djmp_inv k fn
Proof
  simp[o2_fn_row_no_djmp_def, o2_fn_row_djmp_inv_def] >>
  rpt strip_tac >> irule scfg_djmp_inv_of_no_djmp >>
  fs[EVERY_MEM] >> metis_tac[MEM_fn_insts, MEM_LAST_NOT_NIL]
QED

Theorem o2_no_djmp_stage_view:
  ctx_pass_stage rpolicy pass
    (walk_view_at shape o2_fn_row_no_djmp rpolicy k later) C C' ==>
  ctx_pass_stage rpolicy pass
    (walk_view_at shape o2_fn_row_djmp_inv rpolicy k later) C C'
Proof
  rw[ctx_pass_stage_def] >>
  irule LIST_REL_mono >> goal_assum (drule_at Any) >>
  simp[] >> rpt strip_tac >> map_every qexists_tac [`observed`, `s`, `out`] >>
  fs[walk_view_at_def] >> rpt strip_tac >> first_x_assum drule_all >>
  strip_tac >> qexists_tac `g` >> simp[] >>
  irule fn_steps_from_mono >> goal_assum (drule_at Any) >>
  metis_tac[o2_fn_row_no_djmp_inv]
QED

(* The room cml_cut_stage asks at 37, from the room the chain has at 56.  The
   steps are those of o2_max_live_eom_37_56. *)
Theorem o2_room_37:
  (!p g. 38 <= p /\ p <= 56 /\ MEM g (ctx_fn_names C) ==>
     ?observed sp out.
       fn_pass_step rpolicy (EL (p - 1) o2_fn_passes) observed sp
         (form (p - 1) g) out /\
       out.fpo_function = form p g) /\
  fmp_variant_room (SOME fmp) (all_at C form 56) w /\
  fmp_variant (SOME fmp) vs w ==>
  fmp_variant_room NONE (all_at C form 37) vs
Proof
  strip_tac >>
  `max_live_eom (all_at C form 56) = max_live_eom (all_at C form 37)` by
    metis_tac[o2_max_live_eom_37_56] >>
  `vs.vs_initial_fmp = fmp` by
    (qpat_x_assum `fmp_variant (SOME fmp) vs w` mp_tac >>
     simp[fmp_variant_def, raw_variant_def, gas_variant_def,
          venomStateTheory.venom_state_component_equality] >> metis_tac[]) >>
  mp_tac (Q.INST [`C` |-> `all_at C form 56`, `C'` |-> `all_at C form 37`,
    `target` |-> `w`, `target'` |-> `w`, `raw` |-> `vs`, `fmp` |-> `fmp`]
    fmp_variant_room_transport) >> simp[]
QED
