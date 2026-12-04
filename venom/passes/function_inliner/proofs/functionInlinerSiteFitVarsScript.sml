Theory functionInlinerSiteFitVars
Ancestors
  functionInlinerSiteFitDynamic functionInlinerSiteRun functionInlinerSiteStep
  functionInlinerSiteGuard functionInlinerSiteInv functionInlinerWf
  cfgTransformProofs contextRawReachable contextCodegenRel frameRawProjection
  venomExecProofs venomExecSemantics venomState o1LowerDloadOccurrence
  finite_map pred_set string rich_list list
  functionInlinerSiteFitFreshVars functionInlinerSiteFitVarSupport

Theorem inl_fit_boundary_outputs:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_layout C C' id ist ist' site /\ inliner_site_fresh C ist /\
  EVERY wf_function C.ctx_functions /\ vs.vs_vars = FEMPTY /\
  (!g j t. raw_reachable vs C g j t ==> inst_wf j) /\
  a.ia_inst.inst_outputs = MAP f.if_var i.inst_outputs ==>
  inl_effect_outputs f fs i a.ia_inst
Proof
  strip_tac >> drule_all inl_fit_distinct_local_names >> strip_tac >>
  simp[inl_effect_outputs_def] >> metis_tac[]
QED
