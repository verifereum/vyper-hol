(*
 * Scratch, statements only: the one pointer clause both levels' code rows
 * imply, for the run texts that read a row and do not conclude one.  Every
 * Theorem whose proof is `cheat` is a statement, not a result.
 *
 * What fn_ptr_ok P and o2_ptr_ok P share: a pointer is used only as an
 * address, through a pointer-preserving instruction, as a call argument
 * its callee declares, or compared with another pointer.  Against
 * fn_ptr_ok: one variable may be both addresses of an instruction, and
 * there is no clause on labels in ADD and SUB or on observed definitions
 * (ptr_defs_ok, a hypothesis of its own where a proof reads it).  Against
 * o2_ptr_ok: EQ of two pointers and BUMP are allowed.
 *
 * Its conjunct fn_static_o2_ptr_ok is the FmpLowering stage input's
 * clause, which is all that ConcretizeMemLoc's output keeps of it.
 *)
Theory o2PtrAddrScratch
Ancestors
  o2FmpCallScalarScratch o2PtrRowBase o2PtrRow o2PtrRunDriver o2PassContract
  o1PassContract o1SafeUpto taintAgreeReadWindow ptrDiscipline
  pointerConfinedDefs decodeStopReach memLocDefs venomPassSchedule
  passSimulationDefs venomExecSemantics venomWf venomInst venomState list
  pred_set ptrStaticDiscipline

Theorem cmp_no_mem_record[local]:
  MEM inst.inst_opcode [LT; GT; EQ] ==>
  mem_write_ops inst = NONE /\ mem_read_ops inst = NONE
Proof
  simp[] >> strip_tac >>
  simp[memLocDefsTheory.mem_write_ops_def, memLocDefsTheory.mem_read_ops_def]
QED

Definition fn_ptr_addr_ok_def:
  fn_ptr_addr_ok P fn <=>
    fn.fn_forced_alloc_positions = FEMPTY /\
    fn_static_o2_ptr_ok P fn /\ phi_ptr_ok P fn /\
    (!inst u w.
       MEM inst (fn_insts fn) /\ MEM inst.inst_opcode [LT; GT; EQ] /\
       inst.inst_operands = [Var u; Var w] ==>
       (u IN fn_pv P fn <=> w IN fn_pv P fn)) /\
    (!inst ops v.
       MEM inst (fn_insts fn) /\ mem_write_ops inst = SOME ops /\
       ops.iao_ofst = Var v ==>
       ~(v IN pointer_derived_vars fn (alloca_roots fn) /\
         v IN pointer_derived_vars fn (ptr_roots P fn DIFF alloca_roots fn)))
End

Theorem fn_ptr_ok_addr:
  fn_ptr_ok P fn ==> fn_ptr_addr_ok P fn
Proof
  strip_tac >>
  `fn_static_o2_ptr_ok P fn` by metis_tac[fn_ptr_ok_static, fn_static_ptr_ok_o2] >>
  rewrite_tac [fn_ptr_addr_ok_def] >>
  qpat_x_assum `fn_ptr_ok _ _` (strip_assume_tac o REWRITE_RULE [fn_ptr_ok_def]) >>
  asm_rewrite_tac[] >>
  rpt gen_tac >> disch_then strip_assume_tac >>
  drule cmp_no_mem_record >> strip_tac >>
  qpat_x_assum `!inst. MEM inst (fn_insts fn) ==> _` drule >>
  qpat_x_assum `MEM inst.inst_opcode _` mp_tac >> simp[] >>
  strip_tac >> simp[] >> strip_tac >>
  qpat_x_assum `ptr_use_ok _ _ inst` mp_tac >>
  simp[ptr_use_ok_def, is_pointer_preserving_op_def] >>
  metis_tac[]
QED

Theorem o2_ptr_ok_addr:
  o2_ptr_ok P fn ==> fn_ptr_addr_ok P fn
Proof
  strip_tac >>
  `fn_static_o2_ptr_ok P fn` by
    (fs[o2_ptr_ok_def, fn_static_o2_ptr_ok_def] >> rpt strip_tac >>
     qpat_x_assum `!inst. MEM inst (fn_insts fn) ==> _` drule >>
     strip_tac >> simp[] >>
     fs[ptr_use_o2_ok_def, ptr_use_static_o2_ok_def] >> metis_tac[]) >>
  rewrite_tac [fn_ptr_addr_ok_def] >>
  qpat_x_assum `o2_ptr_ok _ _` (strip_assume_tac o REWRITE_RULE [o2_ptr_ok_def]) >>
  asm_rewrite_tac[] >>
  rpt gen_tac >> disch_then strip_assume_tac >>
  drule cmp_no_mem_record >> strip_tac >>
  qpat_x_assum `!inst. MEM inst (fn_insts fn) ==> _` drule >>
  qpat_x_assum `MEM inst.inst_opcode _` mp_tac >> simp[] >>
  strip_tac >> simp[] >> strip_tac >>
  qpat_x_assum `ptr_use_o2_ok _ _ inst` mp_tac >>
  simp[ptr_use_o2_ok_def, ptr_addr_only_def, is_pointer_preserving_op_def] >>
  metis_tac[]
QED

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
