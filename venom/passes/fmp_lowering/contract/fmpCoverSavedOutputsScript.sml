(* Saved call outputs: separate control identity from actual nonpublication. *)
Theory fmpCoverSavedOutputs
Ancestors
  contextActiveInstProps[qualified] fmpStageBlockSimCode[qualified] fmpStageRunnerFacts[qualified]
  fmpCoverInvokeIndex fmpCoverObservedPublish fmpCoverInvokeOrigin fmpStageRel fmpLowerProps
  fmpStepLayout fmpLowerDefs
  o1PassContract ptrDiscipline concretizePtrOwnerPath
  o1ContractSimplifyCfgSrcFrame lowerDloadPtrRawReachable
  contextCodegenRel venomExecSemantics venomWf venomInst
  mem2varProofs venomFnInstsProofs finite_map list

Theorem fmp_cover_saved_outputs:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable F vs C (f::stk) PG G tn fn rinst s /\
  fmp_stage_rel D C' sm fmp0 raw0 eom T (f::stk) PG G tn fn s lo t
    ((tc,lc)::ts) /\
  lookup_function f.cf_fn.fn_name C'.ctx_functions = SOME fc' /\
  active_inst fc' ivk' tc /\
  ivk'.inst_id = f.cf_inst.inst_id ==>
  ivk'.inst_outputs = f.cf_inst.inst_outputs
Proof
  strip_tac >>
  drule scfg_frame_reachable_functions >> simp[] >> strip_tac >>
  drule ptr_owner_frame_active >> simp[] >> strip_tac >>
  `wf_function f.cf_fn` by
    (fs[fmp_stage_ctx_def, o1_ctx_shape_def, EVERY_MEM, o1_fn_shape_def] >>
     metis_tac[]) >>
  `?tv. fmp_frame_rel sm fmp0 raw0 (fmp_frame_base raw0 stk)
      (fmp_frame_lo fmp0 ts) lc T f.cf_fn fc' f.cf_params f.cf_prov
      tv f.cf_state tc` by
    (qhdtm_x_assum `fmp_stage_rel` mp_tac >>
     simp[fmp_stage_rel_def, fmp_saved_rel_def] >> strip_tac >>
     qexists_tac `f.cf_tvar` >> simp[]) >>
  drule_all fmp_frame_invoke_at >> strip_tac >>
  drule_all fmp_cover_actual_nonpublish >> strip_tac >>
  `ALL_DISTINCT (fn_labels fc')` by
    (drule_all fmpStageRunnerFactsTheory.fmp_stage_lowered_shape >>
     simp[] >> strip_tac >> fs[wf_function_def]) >>
  `ivk'.inst_opcode = INVOKE` by
    metis_tac[fmpStageBlockSimCodeTheory.active_inst_unique] >>
  `MEM ivk' (fn_insts fc') /\ MEM f.cf_inst (fn_insts f.cf_fn)` by
    metis_tac[contextActiveInstPropsTheory.active_inst_mem_fn_insts] >>
  drule_all fmp_cover_invoke_origin >> strip_tac >>
  `i = f.cf_inst` by metis_tac[wf_fn_inst_id_inj] >> simp[]
QED
