(* Scratch run adapters over the shared O1 and O2 pointer clause. *)
Theory o2PtrAddrScratch
Ancestors
  o2PtrAddr o2PtrRowBase o2PtrRow o2PtrRunDriver o2PassContract
  o1PassContract o1SafeUpto taintAgreeReadWindow ptrDiscipline
  pointerConfinedDefs decodeStopReach memLocDefs venomPassSchedule
  passSimulationDefs venomExecSemantics venomWf venomInst venomState list
  pred_set ptrStaticDiscipline

(* ===== From one row to another ===== *)

Theorem ptr_discipline_of_mono:
  (!P fn. Q P fn ==> Q' P fn) /\ ptr_discipline_of retaint Q lo C vs ==>
  ptr_discipline_of retaint Q' lo C vs
Proof
  simp[ptr_discipline_of_run_ok, EVERY_MEM] >> metis_tac[]
QED

Theorem src_inv_of_mono:
  (!P fn. Q P fn ==> Q' P fn) /\ src_inv_of retaint Q D C vs ==>
  src_inv_of retaint Q' D C vs
Proof
  simp[src_inv_of_def] >> metis_tac[ptr_discipline_of_mono]
QED

(* ptr_discipline_upto over any row, as ptr_discipline_of is ptr_discipline
   over any row. *)
Definition ptr_discipline_upto_of_def:
  ptr_discipline_upto_of retaint Q (lo:num) n ctx vs <=>
    lo <= vs.vs_alloca_next /\
    (?P. EVERY (\fn. Q P fn /\ Q P (reachable_fn fn)) ctx.ctx_functions) /\
    !stk PG G tn fn inst s.
      frame_reachable_while retaint (\G tn fn inst s. ~decode_stop G tn fn s)
        vs ctx stk PG G tn fn inst s /\ gas_cut n vs s ==>
      (ptr_state_ok lo G tn fn inst s \/ decode_stop G tn fn s) /\
      allocas_from lo s /\
      (ctx_has_dalloca ctx ==> allocas_below_fmp s)
End

Theorem ptr_discipline_upto_of_fn_ptr_ok:
  ptr_discipline_upto_of retaint fn_ptr_ok lo n C vs <=>
  ptr_discipline_upto retaint lo n C vs
Proof
  simp[ptr_discipline_upto_of_def, ptr_discipline_upto_def]
QED

(* The rows and the per-state part are apart, so two rows that both hold of
   the code give the same discipline. *)
Theorem ptr_discipline_upto_of_rows:
  (?P. EVERY (\fn. Q P fn /\ Q P (reachable_fn fn)) C.ctx_functions) /\
  (?P. EVERY (\fn. Q' P fn /\ Q' P (reachable_fn fn)) C.ctx_functions) ==>
  (ptr_discipline_upto_of retaint Q lo n C vs <=>
   ptr_discipline_upto_of retaint Q' lo n C vs)
Proof
  simp[ptr_discipline_upto_of_def]
QED

(* ===== LowerDload, input row 26: the run half ===== *)

(* lower_dload_stage_ptr's per-state part over the shared clause.  Each
   level's own row at the output comes from its static half. *)
Theorem lower_dload_stage_ptr_run_ok:
  ctx_pass_stage rpolicy (CFP_Simple VP_LowerDload) view C C' /\
  dead_wf D /\ o1_ctx_shape_at shape C /\ o1_run_state_ok vs /\
  src_inv_of F fn_ptr_addr_ok D C vs /\ callee_first names C.ctx_functions /\
  fixed_region_reserved lo C /\ ptr_discipline_of F fn_ptr_addr_ok lo C vs ==>
  ptr_run_ok F lo C' vs
Proof
  cheat
QED
