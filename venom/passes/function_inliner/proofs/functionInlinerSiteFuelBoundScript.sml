Theory functionInlinerSiteFuelBound
Ancestors
  frameJointTrace functionInlinerSiteInv stateEquiv
  functionInlinerSiteRun functionInlinerContract functionInlinerDefs
  o1PassContract fcgDefs venomExecSemantics arithmetic

Definition inline_site_fuel_def:
  inline_site_fuel C n =
    LEAST b. n <= b /\
      !vs q0 es qs q.
        terminates (run_context n C vs) /\
        joint_trace vs C q0 es qs q ==> LENGTH es < b
End

(* Scratch statement for the counted replay. Its proof is still owed. *)
Theorem inline_site_fuel_bound:
  inline_at_site reach callee site_id C.ctx_functions ist = (fns, ist') /\
  MEM callee (reachable_ctx C).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
  o1_run_state_ok vs /\ dead_wf D /\ inliner_site_inv D C vs ist /\
  inlined_frames_fit vs (C with ctx_functions := fns) /\
  inlined_dallocas_fit vs (C with ctx_functions := fns) /\
  inliner_headroom_ok vs (C with ctx_functions := fns) /\
  terminates (run_context fuel C vs) ==>
  terminates (run_context (inline_site_fuel C fuel)
    (C with ctx_functions := fns) vs)
Proof
  cheat
QED
