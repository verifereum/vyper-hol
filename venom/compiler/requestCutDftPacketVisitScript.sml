Theory requestCutDftPacketVisit
Ancestors
  requestCutDftPrefixReach dftFinitePacket dftGasFromListTraceDefs
  jointRequestCut venomExecSemantics venomState list rich_list finite_map sorting alist
  requestCutPacketOracle

(* A successful rooted C7 cut and an indexed C8 visit from the stopped
   packet are both reachable on the same event oracle. *)
(* Once the stopped walk crosses k, it contains every C8 native
   visit at the request cut. Their event oracle is fixed by the mask. *)
Theorem request_cut_observed_cover:
  EVERY wf_function C8.ctx_functions /\
  joint_trace v C8 q0 evs qs
    (JointConfig stk PG G tn f inst end8 oms om hs hist) /\
  k < LENGTH end8.vs_requests /\
  tr = trace_context N C8 v /\
  LENGTH evs < LENGTH tr /\
  obs = trace_gas (TAKE (LENGTH evs) tr) /\
  ALL_DISTINCT (MAP FST obs) /\
  (!h. h < LENGTH evs ==>
    ?p d f i t stk PG G tn oms om hs hist.
      EL h tr = ((p,d,i.inst_id),f,i,t) /\
      EL h (q0::qs) = JointConfig stk PG G tn f i t oms om hs hist) ==>
  !fn i s. raw_reachable v C8 fn i s /\ LENGTH s.vs_requests <= k ==>
    ?p d. ev_reachable
      (\key. case ALOOKUP (obs ++ filling) key of NONE => 0w | SOME w => w)
      v C8 p d fn i (s with vs_gas_readings := v.vs_gas_readings)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> rpt strip_tac >>
  drule_all raw_reachable_request_cut_visit >> strip_tac >>
  qpat_x_assum `!h. h < LENGTH evs ==> _` drule >> strip_tac >>
  `n <= LENGTH evs /\ n < LENGTH tr` by decide_tac >>
  `?p d. EL n tr = ((p,d,i.inst_id),fn,i,s)` by
    metis_tac[frameJointTransitionTheory.joint_config_11] >>
  drule_all trace_context_observed_visit >> metis_tac[]
QED
