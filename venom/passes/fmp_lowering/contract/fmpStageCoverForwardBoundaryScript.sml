(* Stage-facing backwards ASSIGN transport at a retained copy endpoint. *)
Theory fmpStageCoverForwardBoundary
Ancestors
  fmpStageCoverForwardActual fmpStageCoverForwardPrefix
  fmpRestoreErase fmpRestoreErasePlan fmpRestoreEraseShape fmpRestoreEraseProps
  contextCodegenRel o1PassContract list rich_list
  fmpStageRel fmpLowerDefs irSupply unitMemInv venomInst venomExecSemantics

Triviality restore_prefix_same_after:
  !xs a b. EVERY (\i. i.inst_opcode = SETFMP ==> i.inst_outputs = []) xs ==>
  same_after_assigns (FILTER (\i. i.inst_opcode <> SETFMP) xs) a b =
    same_after_assigns xs a b
Proof
  Induct >> simp[] >> rpt gen_tac >>
  Cases_on `h.inst_opcode = SETFMP` >> simp[] >> strip_tac
  >- (first_x_assum (qspecl_then [`a`, `b`] assume_tac) >> fs[] >>
      Cases_on `xs` >> Cases_on `a` >> Cases_on `b` >>
      gvs[same_after_assigns_def, step_back_assign_def, DISJ_ASSOC]) >>
  simp[Once same_after_assigns_def] >> simp[Once same_after_assigns_def, AllCaseEqs()]
QED

Theorem fmp_copy_prefix_erased:
  pre_fmp_syntax_ok fn /\ lookup_block lbl fn.fn_blocks = SOME bb /\
  get_instruction bb p = SOME inst /\ inst.inst_opcode = RETURNDATACOPY /\
  same_after_assigns (REVERSE (TAKE p bb.bb_instructions)) a b ==>
  ?ebb q. lookup_block lbl (strip_dalloca_restores fn).fn_blocks = SOME ebb /\
    get_instruction ebb q = SOME inst /\
    same_after_assigns (REVERSE (TAKE q ebb.bb_instructions)) a b
Proof
  strip_tac >>
  qexistsl_tac [`bb with bb_instructions :=
    FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions`,
    `fmp_erased_index bb.bb_instructions p`] >>
  simp[fmp_strip_lookup_block] >>
  fs[get_instruction_def, AllCaseEqs()] >>
  conj_tac >- simp[fmp_erased_index_insts] >>
  `FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions =
   FILTER (\i. i.inst_opcode <> SETFMP) (TAKE p bb.bb_instructions) ++
   FILTER (\i. i.inst_opcode <> SETFMP) (DROP p bb.bb_instructions)` by
    simp[GSYM FILTER_APPEND, TAKE_DROP] >>
  pop_assum (once_rewrite_tac o single) >>
  simp[fmp_erased_index_def, TAKE_APPEND1] >>
  simp[GSYM FILTER_REVERSE] >>
  drule_at (Pat `lookup_block _ _ = SOME _`) venomExecProofsTheory.lookup_block_MEM >>
  strip_tac >>
  `EVERY (\i. i.inst_opcode = SETFMP ==> i.inst_outputs = [])
     (REVERSE (TAKE p bb.bb_instructions))` by
    (simp[EVERY_MEM] >> rpt strip_tac >>
     `MEM i (fn_insts fn)` by
       (simp[fn_insts_def, fn_insts_blocks_MEM] >> qexists_tac `bb` >>
        metis_tac[MEM_TAKE]) >>
     drule_all pre_fmp_syntax_ok_restore >> strip_tac >> simp[]) >>
  drule restore_prefix_same_after >> simp[]
QED

Theorem fmp_lowered_copy_prefix_same_after:
  wf_function fn /\ fn.fn_fmp_signature = NONE /\ pre_fmp_syntax_ok fn /\
  ir_supply_covers_fn sp fn /\
  fmp_lower_function (strip_ctx_dalloca_restores ctx) sp
    (strip_dalloca_restores fn) = SOME (fn',sp') /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  lookup_block lbl fn'.fn_blocks = SOME bb' /\
  get_instruction bb p = SOME inst /\ inst.inst_opcode = RETURNDATACOPY /\
  get_instruction bb' tp = SOME inst /\
  (!v. a = Var v ==> MEM v (fn_ir_vars fn)) /\
  (!v. b = Var v ==> MEM v (fn_ir_vars fn)) /\
  same_after_assigns (REVERSE (TAKE p bb.bb_instructions)) a b ==>
  same_after_assigns (REVERSE (TAKE tp bb'.bb_instructions)) a b
Proof
  strip_tac >> drule_all fmp_lowered_target_block_ids_distinct >> strip_tac >>
  drule_all fmp_copy_prefix_erased >> strip_tac >>
  `(strip_dalloca_restores fn).fn_fmp_signature = NONE` by
    simp[strip_dalloca_restores_def] >>
  irule fmp_prefix_function_same_after >>
  conj_tac >- simp[] >>
  qexistsl_tac [`ebb`, `strip_ctx_dalloca_restores ctx`, `strip_dalloca_restores fn`,
    `fn'`, `inst`, `lbl`, `q`, `sp`, `sp'`] >>
  simp[fmp_strip_pre_fmp_syntax, fmp_strip_supply_covers] >>
  rpt strip_tac >> irule fmp_strip_has_source_var >> simp[] >> res_tac
QED

Theorem fmp_stage_copy_prefix_same_after:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  MEM fn C.ctx_functions /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  lookup_block lbl fn'.fn_blocks = SOME bb' /\
  get_instruction bb p = SOME inst /\ inst.inst_opcode = RETURNDATACOPY /\
  get_instruction bb' tp = SOME inst /\
  (!v. a = Var v ==> MEM v (fn_ir_vars fn)) /\
  (!v. b = Var v ==> MEM v (fn_ir_vars fn)) /\
  same_after_assigns (REVERSE (TAKE p bb.bb_instructions)) a b ==>
  same_after_assigns (REVERSE (TAKE tp bb'.bb_instructions)) a b
Proof
  strip_tac >> drule_all fmp_stage_covered_lowering >> strip_tac >>
  fs[o1_fn_shape_def] >> drule_all fmp_lowered_copy_prefix_same_after >> simp[]
QED
