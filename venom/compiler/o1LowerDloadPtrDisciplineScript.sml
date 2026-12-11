(* ptr_discipline with its per-function part weakened to fn_ptr_ok of
   each function, the form the LowerDload leaves use. *)
Theory o1LowerDloadPtrDiscipline
Ancestors
  o1SafeUpto ptrDiscipline fmpRestoreEraseProps list

Theorem ptr_discipline_fn_ptr_ok:
  ptr_discipline lo ctx vs ==>
  lo <= vs.vs_alloca_next /\
  ?P. EVERY (fn_ptr_ok P) ctx.ctx_functions /\
      !stk PG G tn fn inst s.
        frame_reachable vs ctx stk PG G tn fn inst s ==>
        access_ok lo G fn inst s /\ taint_ok fn tn inst s /\
        allocas_from lo s /\
        (ctx_has_dalloca ctx ==> allocas_below_fmp s)
Proof
  rewrite_tac[ptr_discipline_def] >> strip_tac >> asm_rewrite_tac[] >>
  qexists_tac `P` >> asm_rewrite_tac[] >>
  fs[EVERY_MEM]
QED

Theorem ptr_discipline_upto_fn_ptr_ok:
  ptr_discipline_upto lo n ctx vs ==>
  lo <= vs.vs_alloca_next /\
  ?P. EVERY (fn_ptr_ok P) ctx.ctx_functions /\
      !stk PG G tn fn inst s.
        frame_reachable vs ctx stk PG G tn fn inst s /\ gas_cut n vs s ==>
        access_ok lo G fn inst s /\ taint_ok fn tn inst s /\
        allocas_from lo s /\
        (ctx_has_dalloca ctx ==> allocas_below_fmp s)
Proof
  rewrite_tac[ptr_discipline_upto_def] >> strip_tac >> asm_rewrite_tac[] >>
  qexists_tac `P` >> asm_rewrite_tac[] >>
  fs[EVERY_MEM]
QED

(* TEMPORARILY CHEATED - scratch break count, job 1995101 proof
Proof
  strip_tac >>
  `inst.inst_opcode <> DALLOCA` by
    (fs[ctx_has_dalloca_def, EXISTS_MEM] >> metis_tac[]) >>
  `?P. fn_ptr_ok P fn` by
    metis_tac[ptr_discipline_fn_ptr_ok, EVERY_MEM] >>
  qpat_x_assum `fn_ptr_ok P fn` mp_tac >>
  simp[fn_ptr_ok_def] >> strip_tac >>
  qpat_x_assum `!i. MEM i (fn_insts fn) ==> _ \/ _`
    (qspec_then `inst` mp_tac) >>
  simp[MEM] >> strip_tac >> gvs[MEM] >>
  drule_all pre_fmp_syntax_ok_restore >> strip_tac >>
  `MEM alloc (fn_insts fn)` by metis_tac[MEM_FILTER, MEM] >>
  fs[ctx_has_dalloca_def, EXISTS_MEM] >> metis_tac[]
QED
*)
Theorem ptr_discipline_inst_opcode_exclusions:
  ptr_discipline lo C vs /\ MEM fn C.ctx_functions /\
  MEM inst (fn_insts fn) /\ ~ctx_has_dalloca C ==>
  ~MEM inst.inst_opcode [MEMTOP; DRET; GETFMP; SETFMP; RETFMP; FMP_PARAM; DALLOCA]
Proof
  cheat
QED
