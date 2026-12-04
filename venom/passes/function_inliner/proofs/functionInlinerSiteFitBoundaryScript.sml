Theory functionInlinerSiteFitBoundary
Ancestors
  functionInlinerSiteGuard functionInlinerSiteRun frameJointTransition
  o1LowerDloadOccurrence ptrDiscipline

(* Keep the occurrence annotation and the simulation on the same witnesses. *)
Definition inl_fit_live_def:
  inl_fit_live vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h) <=>
    guarded_frame_reachable vs C stk PG G tn fn i s /\
    ?n owner U B HP H f fs a suspended sites dyn.
      inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
        n owner U B HP H f fs a suspended sites dyn /\
      occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s
End
