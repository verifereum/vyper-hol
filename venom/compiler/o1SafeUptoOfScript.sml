Theory o1SafeUptoOf
Ancestors
  o1SafeUpto ptrDiscipline venomState list

Definition ptr_discipline_upto_of_def:
  ptr_discipline_upto_of retaint Q (lo:num) n ctx vs <=>
    lo <= vs.vs_alloca_next /\
    (?P. EVERY (\fn. Q P fn) ctx.ctx_functions) /\
    !stk PG G tn fn inst s.
      frame_reachable_while retaint (\G tn fn inst s. ~decode_stop G tn fn s)
        vs ctx stk PG G tn fn inst s /\ gas_cut n vs s ==>
      (ptr_state_ok lo G tn fn inst s \/ decode_stop G tn fn s) /\
      allocas_from lo s /\
      (ctx_has_dalloca ctx ==> allocas_below_fmp s)
End

Definition o1_ptr_safe_upto_of_def:
  o1_ptr_safe_upto_of Q D lo n C vs <=>
    reserved_intervals_wf C.ctx_global_reserved /\
    EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
    fmp_free_ctx C /\ fixed_region_reserved lo C /\
    ptr_discipline_upto_of F Q lo n C vs /\ taint_within_upto F D n C vs
End

Theorem ptr_discipline_upto_implies_of:
  ptr_discipline_upto retaint lo n ctx vs ==>
  ptr_discipline_upto_of retaint fn_ptr_ok lo n ctx vs
Proof
  simp[ptr_discipline_upto_def, ptr_discipline_upto_of_def, EVERY_MEM] >>
  metis_tac[]
QED

Theorem o1_ptr_safe_upto_implies_of:
  o1_ptr_safe_upto D lo n C vs ==>
  o1_ptr_safe_upto_of fn_ptr_ok D lo n C vs
Proof
  simp[o1_ptr_safe_upto_def, o1_ptr_safe_upto_of_def] >>
  metis_tac[ptr_discipline_upto_implies_of]
QED

Theorem ptr_discipline_upto_of_mono:
  (!P fn. Q P fn ==> Q' P fn) /\
  ptr_discipline_upto_of retaint Q lo n C vs ==>
  ptr_discipline_upto_of retaint Q' lo n C vs
Proof
  simp[ptr_discipline_upto_of_def, EVERY_MEM] >> metis_tac[]
QED

Theorem o1_ptr_safe_upto_of_mono:
  (!P fn. Q P fn ==> Q' P fn) /\
  o1_ptr_safe_upto_of Q D lo n C vs ==> o1_ptr_safe_upto_of Q' D lo n C vs
Proof
  simp[o1_ptr_safe_upto_of_def] >> metis_tac[ptr_discipline_upto_of_mono]
QED
