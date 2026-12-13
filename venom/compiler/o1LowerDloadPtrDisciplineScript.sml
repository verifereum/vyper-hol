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
        frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
          vs ctx stk PG G tn fn inst s ==>
        (~decode_stop G tn fn s ==>
         access_ok lo G fn inst s /\ taint_ok fn tn inst s) /\
        allocas_from lo s /\
        (ctx_has_dalloca ctx ==> allocas_below_fmp s)
Proof
  rewrite_tac[ptr_discipline_def] >> strip_tac >> asm_rewrite_tac[] >>
  qexists_tac `P` >> asm_rewrite_tac[] >>
  fs[EVERY_MEM, ptr_state_ok_def] >> metis_tac[]
QED

Theorem ptr_discipline_upto_fn_ptr_ok:
  ptr_discipline_upto lo n ctx vs ==>
  lo <= vs.vs_alloca_next /\
  ?P. EVERY (fn_ptr_ok P) ctx.ctx_functions /\
      !stk PG G tn fn inst s.
        frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
          vs ctx stk PG G tn fn inst s /\ gas_cut n vs s ==>
        (~decode_stop G tn fn s ==>
         access_ok lo G fn inst s /\ taint_ok fn tn inst s) /\
        allocas_from lo s /\
        (ctx_has_dalloca ctx ==> allocas_below_fmp s)
Proof
  rewrite_tac[ptr_discipline_upto_def] >> strip_tac >> asm_rewrite_tac[] >>
  qexists_tac `P` >> asm_rewrite_tac[] >>
  fs[EVERY_MEM, ptr_state_ok_def] >> metis_tac[]
QED

Theorem ptr_discipline_inst_opcode_exclusions:
  ptr_discipline lo C vs /\ MEM fn C.ctx_functions /\
  MEM inst (fn_insts fn) /\ ~ctx_has_dalloca C ==>
  ~MEM inst.inst_opcode [MEMTOP; DRET; GETFMP; SETFMP; RETFMP; FMP_PARAM; DALLOCA]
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

Theorem ptr_discipline_upto_nonwindow:
  ptr_discipline_upto lo n C vs /\
  frame_reachable vs C stk PG G tn fn inst s /\ gas_cut n vs s /\
  ~MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
  ~pure_decode_opcode inst.inst_opcode /\ inst.inst_opcode <> ASSERT /\ inst.inst_opcode <> NOP ==>
  access_ok lo G fn inst s /\ taint_ok fn tn inst s /\
  (ctx_has_dalloca C ==> allocas_below_fmp s)
Proof
  strip_tac >>
  drule_all_then strip_assume_tac decodeStopReachTheory.frame_reachable_while_not_decode_stop >>
  fs[ptr_discipline_upto_def, ptr_state_ok_def] >>
  metis_tac[]
QED

Theorem ld_frame_reachable_before_read:
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  mem_read_ops inst <> NONE ==>
  frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s
Proof
  strip_tac >>
  drule decodeStopReachTheory.frame_reachable_until_decode >>
  strip_tac >> simp[] >>
  `get_instruction bb s.vs_inst_idx = SOME inst` by
    (fs[contextCodegenRelTheory.active_inst_def, venomInstTheory.get_instruction_def] >>
     metis_tac[optionTheory.SOME_11]) >>
  drule_all decodeStopReachTheory.decode_pure_window >>
  fs[decodeAbortDefsTheory.pure_decode_opcode_def,
     decodeAbortDefsTheory.operand_only_opcode_def] >>
  strip_tac >> gvs[memLocDefsTheory.mem_read_ops_def]
QED
