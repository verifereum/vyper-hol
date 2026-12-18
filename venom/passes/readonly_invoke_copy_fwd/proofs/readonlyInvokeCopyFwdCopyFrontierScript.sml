(* A saved observer sees memory only below its own allocation frontier. *)
Theory readonlyInvokeCopyFwdCopyFrontier
Ancestors
  readonlyInvokeCopyFwdCopySteps readonlyInvokeCopyFwdMemory
  readonlyInvokeCopyFwdRel occurrenceGeometry regularCallEmitSim
  o1LowerDloadJointMemoryRead o1LowerDloadRangeTransport codegenRel
  taintAgree venomExecSemantics venomState
  finite_map list pred_set ptrDiscipline internalReturnCopyFwdSim words

(* A current-activation occurrence lies above every suspended observer cut. *)
Theorem ricf_copy_saved_observer_geometry:
  occurrence_natural_geometry lo a U B stk s /\
  FLOOKUP B id = SOME (db,z) /\ FST id = a ==>
  !j i. j < LENGTH stk /\ db <= i /\ i < db+len /\
    i < (EL j stk).cf_state.vs_alloca_next ==>
    i IN ircf_dead ids (EL j stk).cf_state (DROP (SUC j) stk)
Proof
  rw[occurrence_natural_geometry_def] >>
  `(EL j stk).cf_state.vs_alloca_next <= db` by metis_tac[] >>
  decide_tac
QED
