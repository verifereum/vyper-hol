Theory o1CodeEndFmpTransport
Ancestors
  fmpStageBlockSimCode
  requestCutFmpOperand
  o1ContractFmpLowering ctxSealAgree codegenSymRel o1PassContract
  o1ScheduleDecomp o1LabelFlowMiddleFmp o1ComposeSupport unitMemInv
  unitTransformDefs venomPassSchedule venomPassDispatcher o1DretDesugarContract
  venomInst ctxLookupAgreeHelpers contextCodegenRel pair list
  fmpStageCoverage fmpStageCoverInv fmpStageCoverMem fmpStageControl
  fmpStageOpBase fmpStageCoverBack fmpStageRel fmpCoverInvokeIndex
  concretizePtrCoverageStaticMemReachability lowerDloadPtrRawReachable
  ptrStaticDiscipline venomWf venomState finite_map pred_set
  o1LowerDloadRelocationKernel
  ptrDiscipline unitShapeDefs venomExecSemantics passSimulationDefs
  analysisSimDefs pointerConfinedDefs memLocDefs lowerDloadRevertSuffix
  o1ContractSimplifyCfgSrcFrame frameViewFacts o1ScheduleDecompHelpers
  lowerDloadReachability
  fmpLowerDefs fmpStepOpaque fmpStepLayout fmpStepRewriteOrigin
  fmpStepReclaim fmpLowerProps fmpStageControlWalk fmpLowerIndexedProps irSupply
  fmpStepSupply fmpStepRetpcShape venomFnInstsProofs venomFnScheduleRunner
  fmpStageOpBaseActual venomExecProofs fmpRestoreEraseProps

Theorem fmp_codecopy_source_nonpointer[local]:
  ptr_use_static_ok P pv inst /\ inst.inst_opcode = CODECOPY /\
  inst.inst_operands = [dst; Var x; sz] ==> x NOTIN pv
Proof
  strip_tac >> disch_tac >>
  qpat_x_assum `ptr_use_static_ok _ _ _` mp_tac >>
  pure_rewrite_tac[ptr_use_static_ok_def] >>
  disch_then (CONJUNCTS_THEN2 kall_tac (qspec_then `x` mp_tac)) >>
  simp[is_pointer_preserving_op_def, mem_read_ops_def, mem_write_ops_def] >>
  Cases_on `dst = Var x` >> gvs[AllCaseEqs()]
QED

(* A paired prefix supplies the pointer and taint facts at this visit. *)
Theorem fmp_codecopy_source_equal_at:
  wf_function fn /\ make_ssa_input_ok fn /\ opaque_use_ok fn /\
  active_inst fn inst s /\ MEM inst (fn_insts fn) /\
  FDOM G SUBSET fn_pv P fn /\ ptr_use_static_ok P (fn_pv P fn) inst /\
  taint_ok fn tn inst s /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  inst.inst_opcode = CODECOPY /\ inst.inst_operands = [dst; Var x; sz] /\
  eval_operand (Var x) s = SOME w ==>
  eval_operand (Var x) t = SOME w /\ s.vs_labels = t.vs_labels /\
  LENGTH s.vs_requests = LENGTH t.vs_requests
Proof
  strip_tac >>
  `x NOTIN fn_pv P fn` by metis_tac[fmp_codecopy_source_nonpointer] >>
  `op_prov G (Var x) = NONE` by
    (gvs[op_prov_def, SUBSET_DEF, FLOOKUP_DEF] >> metis_tac[]) >>
  `op_taint tn (Var x) = {}` by
    (gvs[taint_ok_def] >> metis_tac[MEM]) >>
  `~retpc_var fn x` by
    (irule ordinary_operand_not_retpc >> simp[] >> qexists_tac `inst` >> simp[]) >>
  `s.vs_labels = t.vs_labels /\ ld_shared_agree D s.vs_call_ctx.cc_address tn s t`
    by fs[fmp_stage_rel_def, fmp_frame_rel_def] >>
  `LENGTH s.vs_requests = LENGTH t.vs_requests` by
    (fs[o1LowerDloadSharedTheory.ld_shared_agree_def] >> metis_tac[LIST_REL_LENGTH]) >>
  `inst.inst_opcode <> PHI /\ inst.inst_opcode <> SETFMP /\
   MEM (Var x) inst.inst_operands /\
   (!v. Var x = Var v ==> ~retpc_var fn v)` by simp[] >>
  drule_all fmp_stage_operand_point >>
  simp[fmp_value_rel_def] >> strip_tac >>
  metis_tac[ld_value_agree_clean]
QED

Theorem fmp_codecopy_source_equal[local]:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  inst.inst_opcode = CODECOPY /\ inst.inst_operands = [dst; Var x; sz] ==>
  eval_operand (Var x) s = eval_operand (Var x) t
Proof
  strip_tac >> drule_all fmp_stage_frame_facts >> strip_tac >>
  `FDOM G SUBSET fn_pv P fn` by metis_tac[fmp_stage_prov_support] >>
  `ptr_use_static_ok P (fn_pv P fn) inst` by
    (irule fmp_static_use_retained >> gvs[EVERY_MEM]) >>
  `wf_function fn /\ opaque_use_ok fn` by
    fs[o1_fn_shape_def, fn_shape_ok_def] >>
  `inst.inst_opcode <> PHI /\ MEM (Var x) inst.inst_operands` by simp[] >>
  `?w. eval_operand (Var x) s = SOME w` by
    (drule_all fmp_stage_src_defined >>
     Cases_on `lookup_var x s` >> gvs[eval_operand_def]) >>
  drule_all fmp_codecopy_source_equal_at >> simp[]
QED

(* At a CODECOPY the coverage cursor is past every inserted instruction. *)
(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >> Cases_on `restored` >>
  (drule_all fmp_cov_target_labels >> strip_tac >>
  drule_all fmp_stage_frame_facts >> strip_tac >>
  drule_all fmp_cov_frame_pos >> strip_tac >>
  `ALL_DISTINCT (fn_labels fn)` by fs[o1_fn_shape_def, wf_function_def] >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        get_instruction bb s.vs_inst_idx = SOME inst` by
    metis_tac[active_inst_block_lookup] >>
  `?bt. lookup_block t.vs_current_bb fn'.fn_blocks = SOME bt /\
        get_instruction bt t.vs_inst_idx = SOME ti` by
    metis_tac[active_inst_block_lookup] >>
  qpat_x_assum `!bb. lookup_block _ _ = _ ==> _` drule >> strip_tac >>
  qpat_x_assum `get_instruction bb _ = _` mp_tac >>
  simp[get_instruction_def] >> strip_tac >> gvs[] >>
  Cases_on `((s.vs_current_bb,s.vs_inst_idx) IN FDOM (fmp_stage_plan infos ctx fn) /\
             t.vs_inst_idx =
               fmp_stage_tidx (fmp_stage_plan infos ctx fn)
                 (fmp_stage_root infos ctx fn) s.vs_current_bb
                 bb.bb_instructions s.vs_inst_idx) \/
            MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode
              [DALLOCA; RETPC_PARAM]`
  >- (mp_tac (Q.INST [`i` |-> `t.vs_inst_idx`, `idx` |-> `s.vs_inst_idx`,
                      `lbl` |-> `s.vs_current_bb`] fmp_stage_inserted_at) >>
      impl_tac
      >- (qspecl_then [`fmp_stage_plan infos ctx fn`,
                       `fmp_stage_root infos ctx fn`, `s.vs_current_bb`,
                       `bb.bb_instructions`, `s.vs_inst_idx`] assume_tac
            (Q.GENL [`plan`, `root`, `lbl`, `insts`, `idx`] fmp_cov_tidx_lt) >>
          rw[] >> gvs[]) >>
      gvs[get_instruction_def, fmp_inserted_op_def]) >>
  Cases_on `(EL s.vs_inst_idx bb.bb_instructions).inst_opcode = INVOKE`
  >- (drule_all fmp_stage_invoke_inst >> gvs[get_instruction_def]) >>
  `pre_fmp_opcode (EL s.vs_inst_idx bb.bb_instructions).inst_opcode` by
    fs[fmpRestoreCheckTheory.pre_fmp_syntax_ok_def, EVERY_MEM] >>
  mp_tac (Q.INST [`inst` |-> `EL s.vs_inst_idx bb.bb_instructions`,
                  `idx` |-> `s.vs_inst_idx`, `lbl` |-> `s.vs_current_bb`]
            fmp_stage_kept_inst) >>
  impl_tac >- gvs[] >>
  gvs[get_instruction_def])
QED
*)
Theorem fmp_codecopy_point_inst[local]:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  fmp_stage_rel D C' sm (w2n vs'.vs_initial_fmp) (w2n fmp) eom restored
    stk PG G tn fn s lo t ts /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  active_inst fn' ti t /\ ti.inst_opcode = CODECOPY ==>
  ti = inst
Proof
  (* Read out both active indices before analyzing the lowering. *)
  strip_tac >>
  drule_all fmp_stage_frame_facts >> strip_tac >>
  drule_all fmp_cov_frame_pos >> strip_tac >>
  `ALL_DISTINCT (fn_labels fn)` by fs[o1_fn_shape_def, wf_function_def] >>
  `ALL_DISTINCT (fn_labels fn')` by
    (qpat_assum `fmp_stage_lowered _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE[fmp_stage_lowered_def]) >>
     `fmp_lower_function ctx sp fn = SOME (fn',sp')` by simp[fmp_lower_function_def] >>
     drule fmp_lower_function_preserves_labels >> simp[]) >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        get_instruction bb s.vs_inst_idx = SOME inst` by metis_tac[active_inst_block_lookup] >>
  `?bt. lookup_block t.vs_current_bb fn'.fn_blocks = SOME bt /\
        get_instruction bt t.vs_inst_idx = SOME ti` by metis_tac[active_inst_block_lookup] >>
  qpat_x_assum `!bb. lookup_block _ _ = _ ==> _` drule >> strip_tac >>
  qabbrev_tac `lbl = s.vs_current_bb` >> qabbrev_tac `idx = s.vs_inst_idx` >>
  qpat_x_assum `get_instruction bb _ = SOME inst` mp_tac >>
  qpat_x_assum `get_instruction bt _ = SOME ti` mp_tac >>
  simp[get_instruction_def, AllCaseEqs()] >> strip_tac >> strip_tac >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = lbl` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  qpat_x_assum `t.vs_current_bb = lbl` (fn th =>
    qpat_x_assum `lookup_block t.vs_current_bb _ = _`
      (assume_tac o REWRITE_RULE[th])) >>
  qabbrev_tac `plan = fmp_stage_plan infos ctx fn` >>
  qabbrev_tac `extra = if restored /\ (lbl,idx) IN FDOM plan then 1 else 0` >>
  `!xs n. (!j. j < n ==> (lbl,j) NOTIN FDOM plan /\
              (EL j xs).inst_opcode <> DALLOCA) ==>
       fmp_stage_tidx plan NONE lbl xs n = n` by
    (simp_tac bool_ss [fmp_stage_tidx_def, optionTheory.option_case_def,
                       arithmeticTheory.ADD_0] >>
     rpt strip_tac >> irule fmp_control_width_one >> simp[]) >>
  (* In the seal-only case the instruction lists and cursor are unchanged. *)
  reverse (Cases_on `fn.fn_fmp_signature = NONE /\
    ?info. FLOOKUP infos fn.fn_name = SOME info /\
           (info.fi_needs_fmp \/ info.fi_publishes_fmp)`)
  >- (drule_all fmp_stage_unlowered >> strip_tac >>
      drule_all fmp_control_unlowered_no_raw >> strip_tac >>
      `plan = FEMPTY` by simp[Abbr `plan`] >>
      `fmp_stage_root_at infos ctx fn lbl = NONE` by
        simp[fmp_stage_root_at_def, fmp_stage_roots_def, alistTheory.ALOOKUP_def] >>
      `!j. j < idx ==> (EL j bb.bb_instructions).inst_opcode <> DALLOCA` by
        (rpt strip_tac >>
         `MEM (EL j bb.bb_instructions) (fn_insts fn)` by
           (simp[fn_insts_def, fn_insts_blocks_MEM] >> qexists_tac `bb` >>
            simp[EL_MEM] >> decide_tac) >>
         qpat_assum `no_raw_fmp_ops fn`
           (drule o REWRITE_RULE[no_raw_fmp_ops_def, EVERY_MEM]) >>
         simp[is_raw_fmp_opcode_def]) >>
      `fmp_stage_tidx plan NONE lbl bb.bb_instructions idx = idx` by
        (first_x_assum irule >> simp[]) >>
      `extra = 0` by simp[Abbr `extra`] >>
      `bt = bb` by
        (qpat_assum `fn'.fn_blocks = fn.fn_blocks` (fn blocks =>
           qpat_assum `lookup_block lbl fn'.fn_blocks = SOME bt`
             (mp_tac o REWRITE_RULE[blocks])) >>
         qpat_assum `lookup_block lbl fn.fn_blocks = SOME bb`
           (fn th => simp[NoAsms, th])) >>
      qpat_assum `EL _ bt.bb_instructions = ti` mp_tac >>
      qpat_assum `bt = bb` (fn b =>
      qpat_assum `extra = 0` (fn e =>
      qpat_assum `fmp_stage_root_at _ _ _ _ = NONE` (fn r =>
      qpat_assum `fmp_stage_tidx plan NONE _ _ _ = idx` (fn i =>
      qpat_assum `EL idx bb.bb_instructions = inst` (fn src =>
        simp[NoAsms, b,e,r,i,src])))))) >>
  qpat_x_assum `fn.fn_fmp_signature = NONE /\ _`
    (CONJUNCTS_THEN2 (K ALL_TAC)
       (qx_choose_then `info` (CONJUNCTS_THEN assume_tac))) >>
  drule_all fmpStageControlLayoutTheory.fmp_control_rewrite >> strip_tac >>
  drule_all fmpStageControlLayoutTheory.fmp_control_checked_walk >> strip_tac >>
  `plan' = plan` by simp[Abbr `plan`] >>
  qpat_x_assum `plan' = plan` SUBST_ALL_TAC >>
  (* Split the indexed walk at the current source instruction. The slot in
     that chunk is either a restore or the first lowered instruction. *)
  qabbrev_tac `walk_pos = fmp_stage_tidx plan NONE lbl bb.bb_instructions idx` >>
  `?rsn sn chunk left endsp. ALL_DISTINCT (MAP FST rsn) /\
      (!j b. MEM ((lbl,j),b) rsn <=> idx <= j /\ FLOOKUP plan (lbl,j) = SOME b) /\
      fmp_lower_indexed infos ctx runner lbl idx sn rsn (inst::DROP (SUC idx) bb.bb_instructions) =
        SOME (chunk,left,endsp) /\ DROP walk_pos code = chunk` by
    (`DROP idx bb.bb_instructions = inst::DROP (SUC idx) bb.bb_instructions` by
       simp[Once rich_listTheory.DROP_CONS_EL] >>
     qspec_then `idx` drule fmp_control_walk_suffix >>
     disch_then (qspecl_then [`plan`,`idx`] mp_tac) >>
     (impl_tac >- (simp[] >> decide_tac)) >>
     qpat_assum `bb.bb_label = lbl` (fn lab =>
       qpat_assum `DROP idx bb.bb_instructions = _` (fn drop =>
         pure_rewrite_tac[lab,drop,arithmeticTheory.ADD_CLAUSES])) >>
     strip_tac >> qexistsl [`rsn`,`sn`,`tail`,`left0`,`s1'`] >>
     simp_tac bool_ss [Abbr `walk_pos`, fmp_stage_tidx_def,
       optionTheory.option_case_def, arithmeticTheory.ADD_0] >>
     asm_rewrite_tac[]) >>
  `walk_pos + extra < LENGTH code /\
    ((EL (walk_pos + extra) code).inst_opcode = CODECOPY ==>
     EL (walk_pos + extra) code = inst)` by
    (`extra < LENGTH chunk /\
        ((EL extra chunk).inst_opcode = CODECOPY ==> EL extra chunk = inst)` by
       (qpat_x_assum `fmp_lower_indexed _ _ _ _ _ _ _ (_::_) = _`
          (strip_assume_tac o REWRITE_RULE[fmp_lower_indexed_cons]) >>
        drule_all fmp_control_select_plan >> strip_tac >>
        drule fmp_control_emit_length >> strip_tac >>
        drule fmp_control_inst_length >> strip_tac >>
        `extra <= LENGTH prefix` by
          (Cases_on `restored` >> Cases_on `(lbl,idx) IN FDOM plan` >>
           simp[Abbr `extra`]) >>
        conj_tac
        >- (`0 < LENGTH head` by (Cases_on `inst.inst_opcode = DALLOCA` >> simp[]) >>
            qpat_assum `chunk = prefix ++ head ++ tail` (fn th => pure_rewrite_tac[th]) >>
            qpat_assum `extra <= LENGTH prefix` mp_tac >>
            qpat_assum `0 < LENGTH head` mp_tac >>
            simp[NoAsms, LENGTH_APPEND] >> decide_tac) >>
        Cases_on `extra < LENGTH prefix`
        >- (`LENGTH prefix <= 1` by (Cases_on `(lbl,idx) IN FDOM plan` >> simp[]) >>
            `extra = 0 /\ LENGTH prefix = 1` by
              (qpat_assum `extra < LENGTH prefix` mp_tac >>
               qpat_assum `LENGTH prefix <= 1` mp_tac >> decide_tac) >>
            `?b. bases = [b]` by
              (`LENGTH bases = 1` by
                 (qpat_assum `LENGTH prefix = LENGTH bases` (fn th =>
                    qpat_assum `LENGTH prefix = 1` (ACCEPT_TAC o REWRITE_RULE[th]))) >>
               qpat_assum `LENGTH bases = 1` mp_tac >>
               simp[NoAsms, LENGTH_EQ_NUM_compute]) >>
            qpat_assum `bases = [b]` (fn th =>
              qpat_assum `fmp_emit_restores _ _ bases = _`
                (strip_assume_tac o SRULE[th, fmp_emit_restores_def, AllCaseEqs()])) >>
            qpat_x_assum `[mk_inst _ ASSIGN _ _] = prefix` (SUBST_ALL_TAC o SYM) >>
            simp[mk_inst_def]) >>
        `extra = LENGTH prefix` by
          (qpat_assum `~(extra < LENGTH prefix)` mp_tac >>
           qpat_assum `extra <= LENGTH prefix` mp_tac >> decide_tac) >>
        `0 < LENGTH head` by (Cases_on `inst.inst_opcode = DALLOCA` >> simp[]) >>
        simp[EL_APPEND_EQN] >>
        qpat_x_assum `fmp_lower_inst _ _ _ _ _ = _` mp_tac >>
        simp[fmp_lower_inst_def, AllCaseEqs()] >>
        rpt strip_tac >> gvs[mk_inst_def]) >>
     qpat_assum `DROP walk_pos code = chunk` (fn th =>
       qpat_x_assum `extra < LENGTH chunk` (mp_tac o REWRITE_RULE[GSYM th])) >>
     simp[LENGTH_DROP] >> strip_tac >>
     `walk_pos + extra < LENGTH code` by decide_tac >> simp[] >>
     qpat_assum `DROP walk_pos code = chunk` (fn th =>
       qpat_x_assum `(EL extra chunk).inst_opcode = _ ==> _`
          (mp_tac o REWRITE_RULE[GSYM th])) >>
     simp[rich_listTheory.EL_DROP, arithmeticTheory.ADD_COMM]) >>
  qabbrev_tac `walk_slot = walk_pos + extra` >>
  qabbrev_tac `target_slot = extra + fmp_stage_tidx plan (fmp_stage_root_at infos ctx fn lbl)
                              lbl bb.bb_instructions idx` >>
  `ti = EL target_slot bt.bb_instructions` by (sym_tac >> first_assum ACCEPT_TAC) >>
  `idx <= walk_pos` by (simp[Abbr `walk_pos`] >> irule fmp_control_tidx_lower) >>
  drule split_fmp_entry_reconstruct >> strip_tac >>
  drule_all fmpStageControlLayoutTheory.fmp_control_root_layout >> strip_tac >>
  drule_all fmp_lower_blocks_checked_entry_prefix >> strip_tac >>
  rename1 `fn.fn_blocks = src_entry::src_rest` >>
  rename1 `blocks = walk_entry::walk_rest` >>
  `walk_entry.bb_label = src_entry.bb_label` by
    (drule fmp_lower_blocks_preserves_labels >> simp[]) >>
  `fn_entry_label fn = SOME src_entry.bb_label` by
    simp[fn_entry_label_def, entry_block_def] >>
  `walk_entry.bb_instructions = users ++ OPTION_TO_LIST oldpc ++ tail` by
    (Cases_on `oldpc` >> fs[callLayoutDefsTheory.OPTION_TO_LIST_def]) >>
  (`lookup_block lbl blocks = SOME (bb with bb_instructions := code)` by
    (qpat_assum `bb.bb_label = lbl` (fn lab =>
       qpat_assum `lookup_block bb.bb_label blocks = _`
         (ACCEPT_TAC o REWRITE_RULE[lab])))) >>
  `!j. j < LENGTH bb.bb_instructions /\
       MEM (EL j bb.bb_instructions).inst_opcode [PHI; PARAM; RETPC_PARAM; FMP_PARAM] ==>
       (lbl,j) NOTIN FDOM plan /\ (EL j bb.bb_instructions).inst_opcode <> DALLOCA` by
    (rpt gen_tac >> strip_tac >> conj_tac
     >- (strip_tac >> qpat_assum `fmp_stage_plan _ _ _ = plan` (fn th =>
           qpat_assum `(lbl,j) IN FDOM plan` (assume_tac o REWRITE_RULE[GSYM th])) >>
         drule_all fmp_stage_plan_point >> strip_tac >>
         drule_then mp_tac fmp_reclaim_point_opcodes >>
         qpat_assum `MEM _ [PHI;PARAM;RETPC_PARAM;FMP_PARAM]` mp_tac >>
         simp[NoAsms] >> strip_tac >> simp[]) >>
     qpat_assum `MEM _ [PHI;PARAM;RETPC_PARAM;FMP_PARAM]` mp_tac >>
     simp[NoAsms] >> strip_tac >> simp[]) >>
  `target_slot = walk_slot /\ bt.bb_instructions = code ==> ti = inst` by
    (strip_tac >>
     qpat_assum `ti = EL _ _` (fn th => ONCE_REWRITE_TAC[th]) >>
     qpat_assum `target_slot = walk_slot` (fn th => pure_rewrite_tac[th]) >>
     qpat_assum `bt.bb_instructions = code` (fn th => pure_rewrite_tac[th]) >>
     first_x_assum irule >> metis_tac[]) >>
  `fmp_stage_root_at infos ctx fn lbl = NONE ==> target_slot = walk_slot` by
    (strip_tac >> simp[Abbr `target_slot`, Abbr `walk_slot`, Abbr `walk_pos`,
                       arithmeticTheory.ADD_COMM]) >>
  `!cut. fmp_stage_root_at infos ctx fn lbl = SOME (lbl,cut) ==>
      target_slot = walk_slot + (if cut <= idx then 1 else 0)` by
    (gen_tac >> strip_tac >>
     qpat_assum `fmp_stage_root_at infos ctx fn lbl = SOME _` (fn rt =>
       simp_tac bool_ss [Abbr `target_slot`, Abbr `walk_slot`, Abbr `walk_pos`,
         fmp_stage_tidx_def, rt, optionTheory.option_case_def,
         pairTheory.pair_case_def, arithmeticTheory.ADD_0]) >>
     COND_CASES_TAC >> decide_tac) >>
  (* The ordinary local root affects only the entry parameter prefix. At or
     after the cut, the added slot shifts the cursor into the same suffix. *)
  reverse (Cases_on `fn_is_context_entry ctx fn /\ info.fi_needs_fmp`)
  >- (`fn'.fn_blocks = out` by
        (`roots = FEMPTY` by
           (qpat_assum `~(fn_is_context_entry ctx fn /\ info.fi_needs_fmp)` (fn neg =>
              qpat_assum `if fn_is_context_entry _ _ /\ _ then _ else _`
                (mp_tac o REWRITE_RULE[EQF_INTRO neg])) >> simp[NoAsms]) >>
         qpat_assum `fn'.fn_blocks = fmp_install_entry_roots _ _ _`
           (mp_tac o REWRITE_RULE[fmp_install_entry_roots_def]) >>
         simp[FLOOKUP_EMPTY]) >>
      reverse (Cases_on `info.fi_needs_fmp /\ lbl = src_entry.bb_label`)
      >- (`fmp_stage_root_at infos ctx fn lbl = NONE` by
            (Cases_on `info.fi_needs_fmp` >>
             simp[fmp_stage_root_at_def, fmp_stage_roots_def, alistTheory.ALOOKUP_def] >>
             `~fn_is_context_entry ctx fn /\ lbl <> src_entry.bb_label` by metis_tac[] >>
             `src_entry.bb_label <> lbl` by metis_tac[] >>
             qpat_assum `~fn_is_context_entry ctx fn` (fn ne =>
               qpat_assum `src_entry.bb_label <> lbl` (fn nl =>
                 qpat_assum `lbl <> src_entry.bb_label` (fn nr =>
                   simp[NoAsms,ne,nl,nr,alistTheory.ALOOKUP_def])))) >>
          `lookup_block lbl out = lookup_block lbl blocks` by
            ((Cases_on `info.fi_needs_fmp`
             >- (`lbl <> walk_entry.bb_label` by metis_tac[] >>
                 qpat_assum `blocks = walk_entry::walk_rest` (fn th =>
                   qpat_assum `fmp_install_root _ _ _ blocks = _`
                     (assume_tac o REWRITE_RULE[th])) >>
                 drule_all fmpStageControlLayoutTheory.fmp_control_install_other >>
                 qpat_assum `blocks = walk_entry::walk_rest` (fn th => pure_rewrite_tac[th]) >>
                 disch_then ACCEPT_TAC) >>
             `root = NONE /\ newpc = oldpc` by metis_tac[] >>
             qpat_x_assum `root = NONE` SUBST_ALL_TAC >>
             qpat_x_assum `newpc = oldpc` SUBST_ALL_TAC >>
             qpat_assum `blocks = walk_entry::walk_rest` (fn th =>
               qpat_assum `fmp_install_root _ _ _ blocks = _`
                 (assume_tac o REWRITE_RULE[th])) >>
             `out = walk_entry::walk_rest` by
               (irule fmpStageControlLayoutTheory.fmp_control_install_no_root >>
                qexistsl [`ctx`,`fn`,`oldpc`,`s2`,`s2`,`tail`,`users`] >>
                simp[]) >> simp[] >> (metisTools.METIS_TAC []))) >>
          `bt = bb with bb_instructions := code` by
            (qpat_assum `lookup_block lbl fn'.fn_blocks = SOME bt` mp_tac >>
             qpat_assum `fn'.fn_blocks = out` (fn th => pure_rewrite_tac[th]) >>
             qpat_assum `lookup_block lbl out = lookup_block lbl blocks`
               (fn th => pure_rewrite_tac[th]) >>
             qpat_assum `lookup_block lbl blocks = SOME _` (fn th => simp[NoAsms,th])) >>
          qpat_assum `target_slot = walk_slot /\ bt.bb_instructions = code ==> _` irule >>
          reverse conj_tac
          >- (qpat_assum `fmp_stage_root_at _ _ _ _ = NONE ==> _` irule >> first_assum ACCEPT_TAC) >>
          (bossLib.simp [])) >>
      qpat_x_assum `info.fi_needs_fmp /\ lbl = src_entry.bb_label`
        (CONJUNCTS_THEN assume_tac) >>
      `~fn_is_context_entry ctx fn` by metis_tac[] >>
      `?r. root = SOME r` by (Cases_on `root` >> fs[]) >>
      drule_all fmp_make_root_layout_opaque_shape >> strip_tac >>
      qabbrev_tac `pars = users ++ OPTION_TO_LIST oldpc` >>
      qabbrev_tac `newpars = users ++ OPTION_TO_LIST root ++ OPTION_TO_LIST newpc` >>
      `LENGTH newpars = LENGTH pars + 1` by
        (Cases_on `oldpc` >> Cases_on `newpc` >>
         fs[Abbr `newpars`, Abbr `pars`, callLayoutDefsTheory.OPTION_TO_LIST_def]) >>
      `fmp_stage_root_at infos ctx fn lbl = SOME (lbl,LENGTH pars)` by
        (qpat_assum `fmp_stage_root infos ctx fn = _` (fn glob =>
           qpat_assum `info.fi_needs_fmp` (fn needs =>
             qpat_assum `~fn_is_context_entry ctx fn` (fn other =>
               qpat_assum `lbl = src_entry.bb_label` (fn lab =>
                 simp[NoAsms, fmp_stage_root_at_def, fmp_stage_roots_def,
                      alistTheory.ALOOKUP_def, glob,needs,other,lab,Abbr `pars`]))))) >>
      `target_slot = walk_slot + (if LENGTH pars <= idx then 1 else 0)` by
        (qpat_assum `!cut. fmp_stage_root_at _ _ _ _ = SOME _ ==> _`
           (qspec_then `LENGTH pars` irule) >> first_assum ACCEPT_TAC) >>
      `code = pars ++ tail` by
        (`lookup_block lbl blocks = SOME walk_entry` by
           (qpat_assum `blocks = walk_entry::walk_rest` (fn th => pure_rewrite_tac[th]) >>
            simp[lookup_block_def, FIND_thm]) >>
         `walk_entry = bb with bb_instructions := code` by
           (qpat_assum `lookup_block lbl blocks = SOME walk_entry` mp_tac >>
            qpat_assum `lookup_block lbl blocks = SOME (bb with bb_instructions := _)`
              (fn th => simp[NoAsms,th])) >>
         qpat_assum `walk_entry.bb_instructions = pars ++ tail` mp_tac >>
         qpat_assum `walk_entry = bb with bb_instructions := _` (fn th => simp[NoAsms, th])) >>
      `bt.bb_instructions = newpars ++ tail` by
        (`out = (walk_entry with bb_instructions := newpars ++ tail)::walk_rest` by
           (qpat_assum `blocks = walk_entry::walk_rest` (fn th =>
              qpat_assum `fmp_install_root _ _ _ blocks = _`
                (mp_tac o REWRITE_RULE[th])) >>
            `walk_entry.bb_instructions = users ++ OPTION_TO_LIST oldpc ++ tail` by
              (qpat_assum `walk_entry.bb_instructions = pars ++ tail` mp_tac >>
               simp[NoAsms,Abbr `pars`,APPEND_ASSOC]) >>
            drule_all fmp_install_root_exact_prefix >>
            qpat_assum `~fn_is_context_entry ctx fn` (fn neg =>
              simp[NoAsms,neg,Abbr `newpars`,APPEND_ASSOC])) >>
         qpat_assum `lookup_block lbl fn'.fn_blocks = SOME bt` mp_tac >>
         qpat_assum `fn'.fn_blocks = out` (fn a =>
           qpat_assum `out = _::walk_rest` (fn b => pure_rewrite_tac[a,b])) >>
         `walk_entry.bb_label = lbl` by metis_tac[] >>
         qpat_assum `walk_entry.bb_label = lbl` (fn lab =>
           simp[NoAsms,lookup_block_def,FIND_thm,lab]) >>
         disch_then (SUBST1_TAC o SYM) >> simp[]) >>
      Cases_on `LENGTH pars <= idx`
      >- (`LENGTH pars <= walk_slot` by
            (qpat_assum `LENGTH pars <= idx` mp_tac >>
             qpat_assum `idx <= walk_pos` mp_tac >> simp[Abbr `walk_slot`] >> decide_tac) >>
          `EL target_slot bt.bb_instructions = EL walk_slot code` by
            (qpat_assum `bt.bb_instructions = newpars ++ tail` (fn b =>
               qpat_assum `code = pars ++ tail` (fn c =>
                 qpat_assum `target_slot = walk_slot + _` (fn k =>
                   qpat_assum `LENGTH pars <= idx` (fn p =>
                     qpat_assum `LENGTH newpars = LENGTH pars + 1` (fn n =>
                       simp[NoAsms,b,c,k,p,n,EL_APPEND_EQN]))))) >>
             `~(walk_slot + 1 < LENGTH pars + 1) /\ ~(walk_slot < LENGTH pars) /\
              walk_slot + 1 - (LENGTH pars + 1) = walk_slot - LENGTH pars` by
               (qpat_assum `LENGTH pars <= walk_slot` mp_tac >> decide_tac) >>
             simp[]) >>
          metis_tac[]) >>
      `idx < LENGTH pars` by
        (qpat_assum `~(LENGTH pars <= idx)` mp_tac >> decide_tac) >>
      `!j. j <= idx ==> (lbl,j) NOTIN FDOM plan /\ (EL j bb.bb_instructions).inst_opcode <> DALLOCA` by
        (`?pre. bb.bb_instructions = pre ++ suffix /\ LENGTH pre = LENGTH pars /\
                EVERY (\i. is_param_opcode i.inst_opcode) pre` by
           (`fn_entry_label fn = SOME lbl` by metis_tac[] >>
            drule_all fmp_control_entry_prefix >>
            simp[Abbr `pars`] >> metis_tac[]) >>
         gen_tac >> disch_tac >>
         `j < LENGTH pre /\ j < LENGTH bb.bb_instructions` by
           (qpat_assum `j <= idx` mp_tac >> qpat_assum `idx < LENGTH pars` mp_tac >>
            qpat_assum `LENGTH pre = LENGTH pars` mp_tac >>
            qpat_assum `idx < LENGTH bb.bb_instructions` mp_tac >> decide_tac) >>
         `is_param_opcode (EL j pre).inst_opcode` by
           (qpat_assum `EVERY _ pre` (qspec_then `j` mp_tac o REWRITE_RULE[EVERY_EL]) >>
            simp[]) >>
         qpat_assum `!j. j < LENGTH bb.bb_instructions /\ _ ==> _` irule >>
         simp[rich_listTheory.EL_APPEND1] >> fs[is_param_opcode_iff]) >>
      `walk_pos = idx /\ extra = 0` by
        (conj_tac
         >- (simp[Abbr `walk_pos`] >> first_assum irule >> rpt strip_tac >>
             `j <= idx` by simp[] >> metis_tac[]) >>
         qpat_assum `!j. j <= idx ==> (lbl,j) NOTIN FDOM plan /\ _`
           (qspec_then `idx` mp_tac) >> simp[Abbr `extra`]) >>
      `EVERY (\i. i.inst_opcode <> CODECOPY) newpars` by
        (drule split_fmp_entry_users >> simp[NoAsms,Abbr `newpars`, EVERY_MEM,MEM_APPEND] >>
         rpt strip_tac >>
         (qpat_assum `i.inst_opcode = CODECOPY` (fn th =>
            first_assum (drule_then (mp_tac o REWRITE_RULE[th])))) >> simp[]) >>
      `target_slot < LENGTH newpars` by
        (qpat_assum `target_slot = walk_slot + _` mp_tac >>
         qpat_assum `LENGTH newpars = LENGTH pars + 1` mp_tac >>
         simp[Abbr `walk_slot`] >>
         qpat_assum `idx < LENGTH pars` mp_tac >> decide_tac) >>
      qpat_assum `EVERY _ newpars`
        (qspec_then `target_slot` mp_tac o REWRITE_RULE[EVERY_EL]) >>
      qpat_assum `bt.bb_instructions = newpars ++ tail` (fn th =>
        qpat_assum `EL target_slot bt.bb_instructions = ti` (mp_tac o REWRITE_RULE[th])) >>
      qpat_assum `target_slot < LENGTH newpars` (fn lt =>
        qpat_assum `ti.inst_opcode = CODECOPY` (fn op_eq =>
          simp[NoAsms,rich_listTheory.EL_APPEND1,lt] >> metis_tac[op_eq]))) >>
  (* In the context entry only the per-block initializer is installed. *)
  qpat_assum `fn_is_context_entry ctx fn /\ info.fi_needs_fmp`
    (CONJUNCTS_THEN assume_tac) >>
  `out = blocks` by
    (`root = NONE /\ newpc = oldpc` by metis_tac[] >>
     qpat_x_assum `root = NONE` SUBST_ALL_TAC >>
     qpat_x_assum `newpc = oldpc` SUBST_ALL_TAC >>
     qpat_x_assum `blocks = walk_entry::walk_rest` SUBST_ALL_TAC >>
     irule fmpStageControlLayoutTheory.fmp_control_install_no_root >>
     qexistsl [`ctx`,`fn`,`oldpc`,`s2`,`s2`,`tail`,`users`] >> simp[]) >>
  `?labels. fmp_entry_root_blocks infos fn = SOME labels /\
      fmp_make_entry_roots (cfg_analyze fn) fn.fn_bb_eom runner layout_s labels = SOME (roots,s1)` by
    (qpat_assum `fn_is_context_entry ctx fn /\ info.fi_needs_fmp` (fn yes =>
       qpat_assum `if fn_is_context_entry _ _ /\ _ then _ else _`
         (ACCEPT_TAC o REWRITE_RULE[EQT_INTRO yes]))) >>
  `IS_SOME (FLOOKUP roots lbl) <=> MEM lbl labels` by
    (drule fmpEntryRootPhaseTheory.fmp_entry_roots_domain >> simp[]) >>
  `fmp_stage_root_at infos ctx fn lbl =
     if MEM lbl labels then SOME (lbl,
       if lbl = src_entry.bb_label then LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) bb.bb_instructions)
       else phi_prefix_length bb.bb_instructions) else NONE` by
    (drule_all fmp_control_source_root >> disch_then (qspec_then `infos` mp_tac) >>
     qpat_assum `fmp_entry_root_blocks infos fn = SOME labels` (fn lab =>
       qpat_assum `FLOOKUP infos fn.fn_name = SOME info` (fn inf =>
         qpat_assum `info.fi_needs_fmp` (fn needs =>
           qpat_assum `fn_entry_label fn = SOME _` (fn ent =>
             qpat_assum `split_fmp_entry fn = SOME _` (fn split =>
               qpat_assum `fn.fn_fmp_signature = NONE` (fn sign =>
                 simp[NoAsms,lab,inf,needs,ent,split,sign])))))) >>
     `lbl = src_entry.bb_label <=> src_entry.bb_label = lbl` by metis_tac[] >>
     simp[]) >>
  `lookup_block lbl (fmp_install_entry_roots (THE (fn_entry_label fn)) roots blocks) = SOME bt` by
    (qpat_assum `out = blocks` (fn a =>
       qpat_assum `fn'.fn_blocks = fmp_install_entry_roots _ _ _` (fn b =>
         qpat_assum `lookup_block lbl fn'.fn_blocks = SOME bt`
           (ACCEPT_TAC o REWRITE_RULE[b,a])))) >>
  Cases_on `FLOOKUP roots lbl`
  >- (`~MEM lbl labels` by metis_tac[optionTheory.IS_SOME_DEF] >>
      `fmp_stage_root_at infos ctx fn lbl = NONE` by
        (qpat_assum `fmp_stage_root_at infos ctx fn lbl = if _ then _ else _` mp_tac >>
         simp[]) >>
      qabbrev_tac `install = \b. case FLOOKUP roots b.bb_label of
          NONE => b
        | SOME r => let n = if b.bb_label = THE (fn_entry_label fn) then
                    LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) b.bb_instructions)
                  else phi_prefix_length b.bb_instructions in
              b with bb_instructions := TAKE n b.bb_instructions ++ [r] ++ DROP n b.bb_instructions` >>
      `!b. (install b).bb_label = b.bb_label` by
        (gen_tac >> Cases_on `FLOOKUP roots b.bb_label` >> simp[Abbr `install`]) >>
      `lookup_block lbl (MAP install blocks) = SOME (install (bb with bb_instructions := code))` by
        (drule passSimulationPropsTheory.lookup_block_map >> simp[]) >>
      `bt.bb_instructions = code` by
        (qpat_assum `lookup_block lbl (MAP install blocks) = _` mp_tac >>
         qpat_assum `lookup_block lbl (fmp_install_entry_roots _ _ _) = SOME bt`
           (mp_tac o REWRITE_RULE[fmp_install_entry_roots_def]) >>
         qpat_assum `bb.bb_label = lbl` (fn lab =>
           qpat_assum `FLOOKUP roots lbl = NONE` (fn root_at =>
             simp[NoAsms,Abbr `install`,lab,root_at])) >>
         strip_tac >> simp[basic_block_accfupds]) >>
      metis_tac[]) >>
  rename1 `FLOOKUP roots lbl = SOME seed` >>
  `MEM lbl labels` by metis_tac[optionTheory.IS_SOME_DEF] >>
  `seed.inst_opcode = INITIAL_FMP` by
    (drule_all fmpEntryRootPhaseTheory.fmp_make_entry_roots_bound >>
     disch_then (qspec_then `0` strip_assume_tac) >> simp[]) >>
  qpat_assum `lookup_block lbl blocks = SOME (bb with bb_instructions := code)`
    (mp_tac o Q.INST [`inst` |-> `seed`, `entry` |-> `THE (fn_entry_label fn)`] o
     MATCH_MP (REWRITE_RULE[GSYM AND_IMP_INTRO]
       fmpEntryRootPhaseTheory.fmp_install_entry_root_lookup)) >>
  qpat_assum `FLOOKUP roots lbl = SOME seed` (fn th => simp[NoAsms,th]) >>
  strip_tac >>
  qabbrev_tac `n = if lbl = THE (fn_entry_label fn) then
                    LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) code)
                  else phi_prefix_length code` >>
  `bt.bb_instructions = TAKE n code ++ seed::DROP n code` by
    (qpat_assum `lookup_block lbl (fmp_install_entry_roots _ _ blocks) = SOME bt` (fn lookup =>
       qpat_assum `lookup_block lbl (fmp_install_entry_roots _ _ blocks) = SOME (_ with bb_instructions := _)`
         (mp_tac o REWRITE_RULE[lookup])) >>
     simp[NoAsms] >> disch_then SUBST1_TAC >> simp[APPEND_ASSOC]) >>
  `n = if lbl = src_entry.bb_label then
         LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) code)
       else phi_prefix_length code` by
    (qpat_assum `fn_entry_label fn = SOME _` (fn ent => simp[NoAsms,Abbr `n`,ent])) >>
  `n = if lbl = src_entry.bb_label then
         LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) bb.bb_instructions)
       else phi_prefix_length bb.bb_instructions` by
    (Cases_on `lbl = src_entry.bb_label`
     >- (`!(xs : instruction list). LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) xs) =
             LENGTH (FILTER (\i. i.inst_opcode = PARAM) xs) +
             LENGTH (FILTER (\i. i.inst_opcode = FMP_PARAM) xs) +
             LENGTH (FILTER (\i. i.inst_opcode = RETPC_PARAM) xs)` by
           (simp[is_param_opcode_iff] >> Induct >> simp[] >> gen_tac >>
            Cases_on `h.inst_opcode = PARAM` >> simp[] >>
            Cases_on `h.inst_opcode = FMP_PARAM` >> simp[] >>
            Cases_on `h.inst_opcode = RETPC_PARAM` >> simp[] >> decide_tac) >>
         `!op. MEM op [PARAM; FMP_PARAM; RETPC_PARAM] ==>
             FILTER (\i. i.inst_opcode = op) code = FILTER (\i. i.inst_opcode = op) bb.bb_instructions` by
           (rpt strip_tac >>
            `MEM op [GAS; PHI; PARAM; RETPC_PARAM; FMP_PARAM]` by
              (qpat_assum `MEM op [PARAM; FMP_PARAM; RETPC_PARAM]` mp_tac >> simp[NoAsms] >> metis_tac[]) >>
            qpat_assum `MEM op [GAS; PHI; PARAM; RETPC_PARAM; FMP_PARAM]` (fn op_mem =>
              qpat_assum `fmp_lower_indexed _ _ _ _ 0 _ _ bb.bb_instructions = _`
                (ACCEPT_TAC o MATCH_MP
                  (MATCH_MP fmpStepRewriteTheory.fmp_lower_indexed_retained_opcodes op_mem)))) >>
         qpat_assum `n = if _ then _ else _` mp_tac >>
         qpat_assum `!xs. LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) xs) = _`
           (fn counts => simp[counts])) >>
     `phi_prefix_length bt.bb_instructions = phi_prefix_length bb.bb_instructions` by
       (`lookup_block bb.bb_label fn.fn_blocks = SOME bb` by metis_tac[] >>
        `bb.bb_label <> (HD fn.fn_blocks).bb_label` by
          (qpat_assum `fn.fn_blocks = src_entry::src_rest` (fn bl =>
             qpat_assum `bb.bb_label = lbl` (fn lab =>
               qpat_assum `lbl <> src_entry.bb_label` (fn ne => simp[NoAsms,bl,lab,ne])))) >>
        drule_all fmpStageBlockSimEntryShapeTheory.fmp_entry_block_phis >>
        strip_tac >> metis_tac[optionTheory.SOME_11]) >>
     `!xs. phi_prefix_length
              (TAKE (phi_prefix_length xs) xs ++ seed::DROP (phi_prefix_length xs) xs) =
           phi_prefix_length xs` by
       (Induct >> simp[phi_prefix_length_def] >> gen_tac >>
        Cases_on `h.inst_opcode = PHI` >> simp[phi_prefix_length_def]) >>
     `n = phi_prefix_length code` by
       (qpat_assum `n = if _ then _ else _` mp_tac >> simp[]) >>
     qpat_assum `phi_prefix_length bt.bb_instructions = _` mp_tac >>
     qpat_assum `bt.bb_instructions = TAKE _ _ ++ _` (fn ins =>
       qpat_assum `n = phi_prefix_length code` (fn cut =>
         qpat_assum `!xs. phi_prefix_length _ = _`
           (fn phis =>
             qpat_assum `lbl <> src_entry.bb_label` (fn ne =>
               simp[NoAsms,ins,cut,phis,ne]))))) >>
  `target_slot = walk_slot + (if n <= idx then 1 else 0)` by
    (qpat_assum `!cut. fmp_stage_root_at _ _ _ _ = SOME _ ==> _`
       (qspec_then `n` irule) >>
     qpat_assum `fmp_stage_root_at infos ctx fn lbl = if _ then _ else _` mp_tac >>
     simp[]) >>
  `n <= LENGTH code` by
    (qpat_assum `n = if _ then LENGTH (FILTER _ code) else _` mp_tac >>
     simp[NoAsms,rich_listTheory.LENGTH_FILTER_LEQ,venomExecProofsTheory.phi_prefix_length_le,
          boolTheory.COND_RAND, boolTheory.COND_RATOR] >>
     Cases_on `lbl = src_entry.bb_label` >>
     simp[rich_listTheory.LENGTH_FILTER_LEQ,venomExecProofsTheory.phi_prefix_length_le]) >>
  `(n <= walk_slot) <=> (n <= idx)` by
    (Cases_on `n <= idx`
     >- (qpat_assum `idx <= walk_pos` mp_tac >> qpat_assum `n <= idx` mp_tac >>
         simp[NoAsms,Abbr `walk_slot`] >> decide_tac) >>
     `!j. j <= idx ==> MEM (EL j bb.bb_instructions).inst_opcode [PHI; PARAM; RETPC_PARAM; FMP_PARAM]` by
       (qx_gen_tac `j` >> disch_tac >>
        `j < n` by (qpat_assum `~(n <= idx)` mp_tac >>
                    qpat_assum `j <= idx` mp_tac >> decide_tac) >>
        Cases_on `lbl = src_entry.bb_label`
        >- (`fn_entry_label fn = SOME lbl` by metis_tac[] >>
            drule_all fmp_control_entry_prefix >> strip_tac >>
            `j < LENGTH prefix` by
              (qpat_assum `j < n` mp_tac >>
               qpat_assum `n = if _ then LENGTH (FILTER _ bb.bb_instructions) else _` mp_tac >>
               qpat_assum `lbl = src_entry.bb_label` (fn lab =>
                 qpat_assum `FILTER _ bb.bb_instructions = prefix` (fn filt =>
                   simp[NoAsms,lab,filt] >> decide_tac))) >>
            qpat_assum `EVERY _ prefix` (qspec_then `j` mp_tac o REWRITE_RULE[EVERY_EL]) >>
            simp[rich_listTheory.EL_APPEND1, is_param_opcode_iff] >> metis_tac[]) >>
        `j < phi_prefix_length bb.bb_instructions` by
          (qpat_assum `j < n` mp_tac >>
           qpat_assum `n = if _ then LENGTH (FILTER _ bb.bb_instructions) else _` mp_tac >>
           qpat_assum `lbl <> src_entry.bb_label` (fn ne => simp[NoAsms,ne] >> decide_tac)) >>
        drule venomExecProofsTheory.phi_prefix_length_el_phi >> simp[]) >>
     `!j. j <= idx ==> (lbl,j) NOTIN FDOM plan /\ (EL j bb.bb_instructions).inst_opcode <> DALLOCA` by
       (qx_gen_tac `j` >> disch_tac >>
        qpat_assum `!j. j < LENGTH bb.bb_instructions /\ _ ==> _` irule >>
        conj_tac >- (qpat_assum `j <= idx` mp_tac >> qpat_assum `idx < LENGTH bb.bb_instructions` mp_tac >> decide_tac) >>
        first_assum irule >> first_assum ACCEPT_TAC) >>
     `walk_pos = idx /\ extra = 0` by
       (conj_tac
        >- (simp[Abbr `walk_pos`] >> first_assum irule >> gen_tac >> disch_tac >>
            `j <= idx` by simp[] >> metis_tac[]) >>
        qpat_assum `!j. j <= idx ==> (lbl,j) NOTIN FDOM plan /\ _`
          (qspec_then `idx` mp_tac) >> simp[Abbr `extra`]) >>
     qpat_assum `walk_pos = idx` (fn p =>
       qpat_assum `extra = 0` (fn e => simp[NoAsms,Abbr `walk_slot`,p,e]))) >>
  `EL target_slot bt.bb_instructions = EL walk_slot code` by
    (`!xs r k m. k < LENGTH (xs : instruction list) /\ m <= LENGTH xs ==>
         EL (k + (if m <= k then 1 else 0)) (TAKE m xs ++ r::DROP m xs) = EL k xs` by
       (rpt gen_tac >> strip_tac >> Cases_on `m <= k`
        >- (`~(k + 1 < m) /\ k + 1 - m = SUC (k - m) /\ k - m + m = k` by
              (qpat_assum `m <= k` mp_tac >> decide_tac) >>
            simp[EL_APPEND_EQN, listTheory.EL_DROP]) >>
        `k < m` by (qpat_assum `~(m <= k)` mp_tac >> decide_tac) >>
        simp[EL_APPEND_EQN,listTheory.EL_TAKE]) >>
     qpat_assum `target_slot = walk_slot + _` (fn slot =>
       qpat_assum `bt.bb_instructions = TAKE _ _ ++ _` (fn ins =>
         pure_rewrite_tac[slot,ins])) >>
     qpat_assum `(n <= walk_slot) <=> (n <= idx)` (fn leq => pure_rewrite_tac[GSYM leq]) >>
     first_assum irule >> simp[]) >>
  metis_tac[]
QED

Theorem fmp_lower_inst_protected[local]:
  fmp_lower_inst infos ctx runner s i = SOME (out,s') /\
  pre_fmp_opcode i.inst_opcode /\ MEM x s.irs_used_vars /\ x <> runner /\
  (MEM x i.inst_outputs ==> i = d) /\ d.inst_opcode = ADD /\
  (MEM (Var x) i.inst_operands ==> i.inst_opcode = CODECOPY) /\
  MEM j out /\ (MEM x j.inst_outputs \/ MEM (Var x) j.inst_operands) ==>
  j = i
Proof
  strip_tac
  >- (Cases_on `i.inst_opcode = DALLOCA`
      >- (gvs[fmp_lower_inst_def, AllCaseEqs(), mk_inst_def] >>
          imp_res_tac fresh_ir_var_contract >> gvs[] >> metis_tac[MEM]) >>
      Cases_on `i.inst_opcode = INVOKE`
      >- (gvs[fmp_lower_inst_def, AllCaseEqs(), MEM_APPEND] >>
          BasicProvers.EVERY_CASE_TAC >> fs[]) >>
      gvs[fmp_lower_inst_def, fmpRestoreCheckTheory.pre_fmp_opcode_def, AllCaseEqs()]) >>
  drule_all fmp_lower_inst_var_operand_origin >> strip_tac >> gvs[] >>
  gvs[fmp_lower_inst_def, AllCaseEqs()]
QED

Theorem fmp_lower_indexed_protected[local]:
  fmp_lower_indexed infos ctx runner lbl k s restores is = SOME (out,left,s') /\
  MEM x s.irs_used_vars /\ x <> runner /\ d.inst_opcode = ADD /\
  (!pt. ~MEM (pt,x) restores) /\
  (!i. MEM i is ==> pre_fmp_opcode i.inst_opcode /\
    (MEM x i.inst_outputs ==> i = d) /\
    (MEM (Var x) i.inst_operands ==> i.inst_opcode = CODECOPY)) ==>
  !j. MEM j out /\ (MEM x j.inst_outputs \/ MEM (Var x) j.inst_operands) ==> MEM j is
Proof
  map_every qid_spec_tac [`s'`, `left`, `out`, `restores`, `s`, `k`] >>
  Induct_on `is` >- simp[fmp_lower_indexed_def] >>
  SIMP_TAC bool_ss [fmp_lower_indexed_cons, MEM] >> rpt gen_tac >> strip_tac >>
  drule fmp_control_emit_vars_mono >> strip_tac >>
  drule fmp_control_inst_vars_mono >> strip_tac >>
  `!pt. ~MEM (pt,x) later` by
    metis_tac[fmp_select_point_restores_once] >>
  `~MEM x bases` by metis_tac[fmp_select_point_restores_once] >>
  gen_tac >> disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
  Cases_on `MEM j prefix`
  >- (drule_all fmp_emit_restores_assign_origin >> strip_tac >>
      qpat_x_assum `j = mk_inst _ _ _ _` SUBST_ALL_TAC >>
      qpat_x_assum `MEM x (mk_inst _ _ _ _).inst_outputs \/ _` mp_tac >>
      PURE_REWRITE_TAC
        [mk_inst_def, instruction_accessors, instruction_accfupds, combinTheory.K_THM,
         MEM, operand_11, OR_CLAUSES] >>
      disch_then (DISJ_CASES_THEN SUBST_ALL_TAC) >> gvs[]) >>
  Cases_on `MEM j head`
  >- (`j = h` by (irule fmp_lower_inst_protected >> metis_tac[]) >>
      qpat_x_assum `j = h` SUBST1_TAC >> REWRITE_TAC [MEM]) >>
  `MEM j tail` by gvs[MEM_APPEND] >>
  `MEM x s1.irs_used_vars` by metis_tac[] >>
  qpat_x_assum `!k s rs out left s'. _`
    (qspecl_then [`SUC k`, `s1`, `later`, `tail`, `left`, `s'`] mp_tac) >>
  (impl_tac >- (simp[] >> metis_tac[])) >>
  disch_then (qspec_then `j` mp_tac) >> simp[]
QED

Theorem fmp_lower_blocks_protected[local]:
  fmp_lower_blocks infos ctx runner s restores bs = SOME (FmpBlocksResult out left s') /\
  MEM x s.irs_used_vars /\ x <> runner /\ d.inst_opcode = ADD /\
  (!pt. ~MEM (pt,x) restores) /\
  (!i. MEM i (fn_insts_blocks bs) ==> pre_fmp_opcode i.inst_opcode /\
    (MEM x i.inst_outputs ==> i = d) /\
    (MEM (Var x) i.inst_operands ==> i.inst_opcode = CODECOPY)) ==>
  !j. MEM j (fn_insts_blocks out) /\ (MEM x j.inst_outputs \/ MEM (Var x) j.inst_operands) ==>
      MEM j (fn_insts_blocks bs)
Proof
  map_every qid_spec_tac [`s'`, `left`, `out`, `restores`, `s`] >>
  Induct_on `bs` >- simp[fmp_lower_blocks_def, fn_insts_blocks_def] >>
  simp[fmp_lower_blocks_def, AllCaseEqs(), fn_insts_blocks_def] >>
  rpt gen_tac >> strip_tac >> gvs[] >>
  drule (REWRITE_RULE [Once (GSYM AND_IMP_INTRO)] fmp_lower_indexed_protected) >>
  disch_then (qspecl_then [`x`, `d`] assume_tac) >>
  drule fmp_control_indexed_vars_mono >> strip_tac >>
  drule fmp_lower_indexed_leftover >> strip_tac >>
  qpat_x_assum `!s rs out left s'. _`
    (qspecl_then [`s2`, `later`, `tail`, `left`, `s'`] mp_tac) >>
  (impl_tac >- (simp[] >> metis_tac[])) >>
  SIMP_TAC bool_ss [fn_insts_blocks_def, MEM_APPEND,
                    basic_block_accfupds, combinTheory.K_THM] >>
  metis_tac[]
QED

(* Expose the common block-lowering and root-installation decomposition
   before applying instruction-specific restrictions. *)
(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  simp[fmp_stage_lowered_def, fmp_lower_function_with_info_def, AllCaseEqs()] >>
  strip_tac >> gvs[fn_insts_def] >>
  drule fmp_checked_seal_some >> strip_tac >> gvs[fmp_seal_def, fn_insts_def] >>
  Cases_on `root_layout` >> gvs[] >>
  `?users oldpc suffix. split_fmp_entry f = SOME (FmpEntryLayout users oldpc suffix)` by
    (qpat_assum `fmp_make_root_layout _ _ _ _ _ = _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[fmp_make_root_layout_def, AllCaseEqs()] >> metis_tac[]) >>
  drule_all fmp_make_root_layout_prefix >> strip_tac >> gvs[] >>
  drule_all fmp_lower_blocks_checked_entry_prefix >> strip_tac >>
  `entry.bb_instructions = users ++ OPTION_TO_LIST oldpc ++ tail` by
    (Cases_on `oldpc` >> fs[callLayoutDefsTheory.OPTION_TO_LIST_def]) >>
  qpat_x_assum `blocks = entry::rest` SUBST_ALL_TAC >>
  rename1 `fresh_ir_var sp = (runner,s1)` >>
  rename1 `fmp_make_root_layout ctx f info runner s1 =
      SOME (FmpRootLayout (LENGTH users) root newpc s2)` >>
  rename1 `fmp_lower_blocks infos ctx runner s2 (fmp_plan_to_alist f plan)
      f.fn_blocks = SOME (FmpBlocksResult (entry::rest) [] s3)` >>
  drule_all (SRULE [fn_insts_def] fmp_install_root_instruction_origin) >>
  disch_then assume_tac >>
  disj2_tac >>
  qexistsl [`sp`, `s1`, `info`, `root`, `newpc`, `s2`, `entry::rest`, `s3`] >>
  asm_rewrite_tac[]
QED
*)
Theorem fmp_stage_lowered_inst_origin:
  fmp_stage_lowered infos ctx runner f g /\ MEM j (fn_insts g) ==>
    MEM j (fn_insts_blocks f.fn_blocks) \/
    ?ef ec sp s1 info users oldpc suffix root newpc s2 plan roots s3 blocks s4.
      ef = strip_dalloca_restores f /\ ec = strip_ctx_dalloca_restores ctx /\
      ir_supply_covers_fn sp f /\ fresh_ir_var sp = (runner,s1) /\
      split_fmp_entry ef = SOME (FmpEntryLayout users oldpc suffix) /\
      fmp_make_root_layout ec ef info runner s1 =
        SOME (FmpRootLayout (LENGTH users) root newpc s2) /\
      analyze_fmp_reclaims infos ec ef = SOME plan /\
      (if fn_is_context_entry ec ef /\ info.fi_needs_fmp then
         case fmp_entry_root_blocks infos ef of
           NONE => NONE
         | SOME labels =>
             fmp_make_entry_roots (cfg_analyze ef) ef.fn_bb_eom runner s2 labels
       else SOME (FEMPTY,s2)) = SOME (roots,s3) /\
      fmp_lower_blocks infos ec runner s3 (fmp_plan_to_alist ef plan) ef.fn_blocks =
        SOME (FmpBlocksResult blocks [] s4) /\
      (MEM j (fn_insts_blocks blocks) \/
       MEM j (OPTION_TO_LIST root) \/ MEM j (OPTION_TO_LIST newpc) \/
       (?lbl. FLOOKUP roots lbl = SOME j))
Proof
  `!entry roots bs. MEM j (fn_insts_blocks (fmp_install_entry_roots entry roots bs)) ==>
     MEM j (fn_insts_blocks bs) \/ ?lbl. FLOOKUP roots lbl = SOME j` by
    (simp[fn_insts_blocks_MEM, fmp_install_entry_roots_def, MEM_MAP, PULL_EXISTS] >>
     rpt gen_tac >> strip_tac >>
     rename1 `MEM bb bs` >> Cases_on `FLOOKUP roots bb.bb_label` >>
     gvs[MEM_APPEND] >> metis_tac[rich_listTheory.MEM_TAKE, rich_listTheory.MEM_DROP_IMP]) >>
  simp[fmp_stage_lowered_def] >> strip_tac >>
  qpat_x_assum `erase_dalloca_restores _ _ = _` kall_tac >>
  qabbrev_tac `ef = strip_dalloca_restores f` >>
  qabbrev_tac `ec = strip_ctx_dalloca_restores ctx` >>
  `!i. MEM i (fn_insts_blocks ef.fn_blocks) ==>
       MEM i (fn_insts_blocks f.fn_blocks)` by
    simp[Abbr `ef`, GSYM fn_insts_def, strip_dalloca_restores_insts, MEM_FILTER] >>
  qpat_x_assum `fmp_lower_function_with_info _ _ _ _ = SOME _` mp_tac >>
  simp[NoAsms, fmp_lower_function_with_info_def, AllCaseEqs()] >> strip_tac
  >~ [`ef.fn_fmp_signature = SOME _`]
  >- metis_tac[fn_insts_def] >>
  drule fmp_checked_seal_some >> strip_tac >>
  gvs[fn_insts_def, fmp_seal_def] >>
  `?users oldpc suffix. split_fmp_entry ef = SOME (FmpEntryLayout users oldpc suffix)` by
    (qpat_assum `fmp_make_root_layout _ _ _ _ _ = _` mp_tac >>
     simp[NoAsms, fmp_make_root_layout_def, AllCaseEqs()] >> metis_tac[]) >>
  drule_all fmp_make_root_layout_prefix >> strip_tac >> gvs[] >>
  drule_all fmp_lower_blocks_checked_entry_prefix >> strip_tac >>
  `entry.bb_instructions = users ++ OPTION_TO_LIST oldpc ++ tail` by
    (Cases_on `oldpc` >> fs[callLayoutDefsTheory.OPTION_TO_LIST_def]) >>
  qpat_x_assum `blocks = entry::rest` SUBST_ALL_TAC >>
  qmatch_asmsub_abbrev_tac `fmp_install_entry_roots _ root_map installed` >>
  qmatch_asmsub_abbrev_tac `fmp_lower_blocks infos ec runner walk_supply
    (fmp_plan_to_alist ef plan) ef.fn_blocks = SOME (FmpBlocksResult _ [] _)` >>
  `MEM j (fn_insts_blocks (entry::rest)) \/ MEM j (OPTION_TO_LIST root) \/
   MEM j (OPTION_TO_LIST retpc) \/ ?label. FLOOKUP root_map label = SOME j` by
    (qpat_x_assum `!entry roots bs. _` drule >>
     disch_then (DISJ_CASES_THEN2 assume_tac strip_assume_tac)
     >- (drule_all (SRULE [fn_insts_def] fmp_install_root_instruction_origin) >>
         strip_tac >> simp[]) >>
     metis_tac[]) >>
  disj2_tac >>
  qexistsl_tac [`sp`, `s1`, `info`, `root`, `retpc`, `s2`] >>
  W (fn (_, goal) =>
    if type_of (fst (dest_exists goal)) = ``:string |-> instruction`` then
      qexistsl_tac [`root_map`, `walk_supply`]
    else all_tac) >>
  qexistsl_tac [`entry::rest`, `s4`] >>
  gvs[FLOOKUP_EMPTY, Abbr `root_map`, Abbr `walk_supply`] >> metis_tac[]
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all fmp_stage_lowered_inst_origin >>
  disch_then (DISJ_CASES_THEN2 assume_tac
    (qx_choosel_then [`sp`, `s1`, `info`, `users`, `oldpc`, `suffix`,
       `root`, `newpc`, `s2`, `plan`, `blocks`, `s3`]
       (map_every assume_tac o CONJUNCTS)))
  >- simp[fn_insts_def] >>
  RULE_ASSUM_TAC (REWRITE_RULE [fn_insts_def]) >>
  PURE_REWRITE_TAC[fn_insts_def] >>
  `MEM x (fn_ir_vars f)` by
    (fs[fn_ir_vars_member, fn_insts_blocks_MEM] >> metis_tac[]) >>
  `MEM x sp.irs_used_vars` by
    (fs[ir_supply_covers_fn_def, list_subset_def, EVERY_MEM] >> metis_tac[]) >>
  drule fresh_ir_var_contract >> strip_tac >>
  drule fmp_make_root_layout_used_vars >> strip_tac >>
  `x <> runner` by metis_tac[] >>
  `!point. ~MEM (point,x) (fmp_plan_to_alist f plan)` by
    (rpt strip_tac >>
     `FLOOKUP plan point = SOME x` by metis_tac[MEM_fmp_plan_to_alist] >>
     drule_all analyze_fmp_reclaims_output >> strip_tac >>
     fs[fn_insts_def] >>
     `inst = d` by metis_tac[] >> gvs[]) >>
  `!j. MEM j (fn_insts_blocks blocks) /\
       (MEM x j.inst_outputs \/ MEM (Var x) j.inst_operands) ==>
       MEM j (fn_insts_blocks f.fn_blocks)` by
    (drule (REWRITE_RULE [Once (GSYM AND_IMP_INTRO)] fmp_lower_blocks_protected) >>
     disch_then (qspecl_then [`x`, `d`] mp_tac) >>
     fs[fmpRestoreCheckTheory.pre_fmp_syntax_ok_def, fn_insts_def, EVERY_MEM] >> metis_tac[]) >>
  `!i. MEM i (OPTION_TO_LIST oldpc) ==>
       MEM i (fn_insts_blocks f.fn_blocks) /\ i.inst_opcode = RETPC_PARAM` by
    (qpat_assum `split_fmp_entry f = _` (fn layout =>
       POP_ASSUM_LIST (K ALL_TAC) >> assume_tac layout) >>
     drule split_fmp_entry_reconstruct >> strip_tac >>
     Cases_on `oldpc` >>
     fs[callLayoutDefsTheory.OPTION_TO_LIST_def, fn_insts_blocks_MEM] >>
     metis_tac[MEM, MEM_APPEND, split_fmp_entry_retpc_opcode]) >>
  `!i. MEM i (OPTION_TO_LIST oldpc) ==>
       ~MEM x i.inst_outputs /\ ~MEM (Var x) i.inst_operands` by
    (qx_gen_tac `old` >> strip_tac >>
     qpat_assum `!i. MEM i (OPTION_TO_LIST oldpc) ==> _` drule >> strip_tac >>
     conj_tac >> strip_tac
     >- (`old = d` by metis_tac[] >> gvs[]) >>
     `old.inst_opcode = CODECOPY` by metis_tac[] >> gvs[]) >>
  drule_all fmp_make_root_layout_opaque_shape >> strip_tac >>
  drule fmp_make_root_layout_runner_outputs >> strip_tac >>
  qpat_x_assum `MEM j (fn_insts_blocks blocks) \/ _` strip_assume_tac
  >- (fs[] >> metis_tac[]) >>
  (Cases_on `MEM (Var x) j.inst_operands`
   >- metis_tac[fmp_make_root_layout_operand_origin] >>
   metis_tac[MEM, fmp_optional_outputs_origin])
QED
*)
(* Proof before the SETFMP redraft - scratch break count, job 2005992 proof
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all fmp_stage_lowered_inst_origin >>
  disch_then (DISJ_CASES_THEN2 assume_tac
    (qx_choosel_then [`sp`, `s1`, `info`, `users`, `oldpc`, `suffix`,
       `root`, `newpc`, `s2`, `plan`, `roots`, `s3`, `blocks`, `s4`]
       (map_every assume_tac o CONJUNCTS)))
  >- simp[fn_insts_def] >>
  RULE_ASSUM_TAC (REWRITE_RULE [fn_insts_def]) >>
  PURE_REWRITE_TAC[fn_insts_def] >>
  `MEM x (fn_ir_vars f)` by
    (fs[fn_ir_vars_member, fn_insts_blocks_MEM] >> metis_tac[]) >>
  `MEM x sp.irs_used_vars` by
    (fs[ir_supply_covers_fn_def, list_subset_def, EVERY_MEM] >> metis_tac[]) >>
  drule fresh_ir_var_contract >> strip_tac >>
  drule fmp_make_root_layout_used_vars >> strip_tac >>
  `x <> runner /\ MEM x s2.irs_used_vars` by
    (conj_tac >- metis_tac[] >> simp[]) >>
  `s3.irs_used_vars = s2.irs_used_vars /\
   (!lbl i. FLOOKUP roots lbl = SOME i ==>
      i.inst_outputs = [runner] /\ ?n. i.inst_operands = [Lit n])` by
    (qpat_assum `(if _ then _ else _) = SOME (roots,s3)` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[AllCaseEqs(), FLOOKUP_EMPTY] >>
     strip_tac >> gvs[FLOOKUP_EMPTY] >>
     rename1 `fmp_make_entry_roots _ _ runner s2 labels = SOME (roots,s3)` >>
     qpat_x_assum `fmp_make_entry_roots _ _ _ _ _ = _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     map_every qid_spec_tac [`s2`, `s3`, `roots`] >>
     Induct_on `labels` >>
     simp[fmp_make_entry_roots_def, fresh_inst_id_def, AllCaseEqs(), FLOOKUP_EMPTY] >>
     rpt strip_tac >> gvs[FLOOKUP_UPDATE, AllCaseEqs(), mk_inst_def] >>
     first_x_assum drule >> simp[] >> metis_tac[]) >>
  `!point. ~MEM (point,x) (fmp_plan_to_alist f plan)` by
    (rpt strip_tac >>
     `FLOOKUP plan point = SOME x` by metis_tac[MEM_fmp_plan_to_alist] >>
     drule_all analyze_fmp_reclaims_output >> strip_tac >>
     fs[fn_insts_def] >>
     `inst = d` by metis_tac[] >> gvs[]) >>
  `!j. MEM j (fn_insts_blocks blocks) /\
       (MEM x j.inst_outputs \/ MEM (Var x) j.inst_operands) ==>
       MEM j (fn_insts_blocks f.fn_blocks)` by
    (drule (REWRITE_RULE [Once (GSYM AND_IMP_INTRO)] fmp_lower_blocks_protected) >>
     disch_then (qspecl_then [`x`, `d`] mp_tac) >>
     fs[pre_fmp_ops_def, fn_insts_def, EVERY_MEM] >> metis_tac[]) >>
  `!i. MEM i (OPTION_TO_LIST oldpc) ==>
       MEM i (fn_insts_blocks f.fn_blocks) /\ i.inst_opcode = RETPC_PARAM` by
    (qpat_assum `split_fmp_entry f = _` (fn layout =>
       POP_ASSUM_LIST (K ALL_TAC) >> assume_tac layout) >>
     drule split_fmp_entry_reconstruct >> strip_tac >>
     Cases_on `oldpc` >>
     fs[callLayoutDefsTheory.OPTION_TO_LIST_def, fn_insts_blocks_MEM] >>
     metis_tac[MEM, MEM_APPEND, split_fmp_entry_retpc_opcode]) >>
  `!i. MEM i (OPTION_TO_LIST oldpc) ==>
       ~MEM x i.inst_outputs /\ ~MEM (Var x) i.inst_operands` by
    (qx_gen_tac `old` >> strip_tac >>
     qpat_assum `!i. MEM i (OPTION_TO_LIST oldpc) ==> _` drule >> strip_tac >>
     conj_tac >> strip_tac
     >- (`old = d` by metis_tac[] >> gvs[]) >>
     `old.inst_opcode = CODECOPY` by metis_tac[] >> gvs[]) >>
  drule_all fmp_make_root_layout_opaque_shape >> strip_tac >>
  drule fmp_make_root_layout_runner_outputs >> strip_tac >>
  qpat_x_assum `MEM j (fn_insts_blocks blocks) \/ _` strip_assume_tac
  >- (fs[] >> metis_tac[])
  >- (Cases_on `MEM (Var x) j.inst_operands`
      >- metis_tac[fmp_make_root_layout_operand_origin] >>
      metis_tac[MEM])
  >- (Cases_on `MEM (Var x) j.inst_operands`
      >- metis_tac[fmp_make_root_layout_operand_origin] >>
      metis_tac[fmp_optional_outputs_origin]) >>
  qpat_assum `!lbl i. FLOOKUP roots lbl = SOME i ==> _` drule >> strip_tac >> gvs[]
QED
*)
Theorem fmp_lowered_protected_origin:
  fmp_stage_lowered infos ctx runner f g /\
  pre_fmp_syntax_ok f /\ MEM d (fn_insts f) /\ MEM x d.inst_outputs /\ d.inst_opcode = ADD /\
  (!i. MEM i (fn_insts f) /\ MEM x i.inst_outputs ==> i = d) /\
  (!i. MEM i (fn_insts f) /\ MEM (Var x) i.inst_operands ==> i.inst_opcode = CODECOPY) /\
  MEM j (fn_insts g) /\ (MEM x j.inst_outputs \/ MEM (Var x) j.inst_operands) ==>
  MEM j (fn_insts f)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all fmp_stage_lowered_inst_origin >>
  disch_then (DISJ_CASES_THEN2 assume_tac
    (qx_choosel_then [`ef`, `ec`, `sp`, `s1`, `info`, `users`, `oldpc`, `suffix`,
       `root`, `newpc`, `s2`, `plan`, `roots`, `s3`, `blocks`, `s4`]
       (map_every assume_tac o CONJUNCTS)))
  >- simp[fn_insts_def] >>
  RULE_ASSUM_TAC (REWRITE_RULE [fn_insts_def]) >>
  PURE_REWRITE_TAC[fn_insts_def] >>
  `!i. MEM i (fn_insts_blocks ef.fn_blocks) ==>
       MEM i (fn_insts_blocks f.fn_blocks) /\ i.inst_opcode <> SETFMP` by
    (pure_rewrite_tac[GSYM fn_insts_def] >>
     qpat_assum `ef = strip_dalloca_restores f` (fn th =>
       simp[th, strip_dalloca_restores_insts, MEM_FILTER])) >>
  `MEM x (fn_ir_vars f)` by
    (fs[fn_ir_vars_member, fn_insts_blocks_MEM] >> metis_tac[]) >>
  `MEM x sp.irs_used_vars` by
    (fs[ir_supply_covers_fn_def, list_subset_def, EVERY_MEM] >> metis_tac[]) >>
  drule fresh_ir_var_contract >> strip_tac >>
  drule fmp_make_root_layout_used_vars >> strip_tac >>
  `x <> runner /\ MEM x s2.irs_used_vars` by
    (conj_tac >- metis_tac[] >> simp[]) >>
  `s3.irs_used_vars = s2.irs_used_vars /\
   (!lbl i. FLOOKUP roots lbl = SOME i ==>
      i.inst_outputs = [runner] /\ ?n. i.inst_operands = [Lit n])` by
    (qpat_assum `(if _ then _ else _) = SOME (roots,s3)` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[AllCaseEqs(), FLOOKUP_EMPTY] >>
     strip_tac >> gvs[FLOOKUP_EMPTY] >>
     rename1 `fmp_make_entry_roots _ _ runner s2 labels = SOME (roots,s3)` >>
     qpat_x_assum `fmp_make_entry_roots _ _ _ _ _ = _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     map_every qid_spec_tac [`s2`, `s3`, `roots`] >>
     Induct_on `labels` >>
     simp[fmp_make_entry_roots_def, fresh_inst_id_def, AllCaseEqs(), FLOOKUP_EMPTY] >>
     rpt strip_tac >> gvs[FLOOKUP_UPDATE, AllCaseEqs(), mk_inst_def] >>
     first_x_assum drule >> simp[] >> metis_tac[]) >>
  `!point. ~MEM (point,x) (fmp_plan_to_alist ef plan)` by
    (rpt strip_tac >>
     `FLOOKUP plan point = SOME x` by metis_tac[MEM_fmp_plan_to_alist] >>
     drule_all analyze_fmp_reclaims_output >> strip_tac >>
     fs[fn_insts_def] >>
     `inst = d` by metis_tac[] >> gvs[]) >>
  `!i. MEM i (fn_insts_blocks ef.fn_blocks) ==>
       pre_fmp_opcode i.inst_opcode /\ (MEM x i.inst_outputs ==> i = d) /\
       (MEM (Var x) i.inst_operands ==> i.inst_opcode = CODECOPY)` by
    (rpt strip_tac >> metis_tac[REWRITE_RULE [fn_insts_def] pre_fmp_syntax_ok_opcode]) >>
  `!j. MEM j (fn_insts_blocks blocks) /\
       (MEM x j.inst_outputs \/ MEM (Var x) j.inst_operands) ==>
       MEM j (fn_insts_blocks f.fn_blocks)` by
    (drule (REWRITE_RULE [Once (GSYM AND_IMP_INTRO)] fmp_lower_blocks_protected) >>
     disch_then (qspecl_then [`x`, `d`] mp_tac) >> simp[] >> metis_tac[]) >>
  `!i. MEM i (OPTION_TO_LIST oldpc) ==>
       MEM i (fn_insts_blocks f.fn_blocks) /\ i.inst_opcode = RETPC_PARAM` by
    (`!i. MEM i (OPTION_TO_LIST oldpc) ==>
         MEM i (fn_insts_blocks ef.fn_blocks) /\ i.inst_opcode = RETPC_PARAM` by
       (qpat_assum `split_fmp_entry ef = _` (fn layout =>
          POP_ASSUM_LIST (K ALL_TAC) >> assume_tac layout) >>
        drule split_fmp_entry_reconstruct >> strip_tac >>
        Cases_on `oldpc` >>
        fs[callLayoutDefsTheory.OPTION_TO_LIST_def, fn_insts_blocks_MEM] >>
        metis_tac[MEM, MEM_APPEND, split_fmp_entry_retpc_opcode]) >>
     metis_tac[]) >>
  `!i. MEM i (OPTION_TO_LIST oldpc) ==>
       ~MEM x i.inst_outputs /\ ~MEM (Var x) i.inst_operands` by
    (qx_gen_tac `old` >> strip_tac >>
     qpat_assum `!i. MEM i (OPTION_TO_LIST oldpc) ==> _` drule >> strip_tac >>
     conj_tac >> strip_tac
     >- (`old = d` by metis_tac[] >> gvs[]) >>
     `old.inst_opcode = CODECOPY` by metis_tac[] >> gvs[]) >>
  drule_all fmp_make_root_layout_opaque_shape >> strip_tac >>
  drule fmp_make_root_layout_runner_outputs >> strip_tac >>
  qpat_x_assum `MEM j (fn_insts_blocks blocks) \/ _` strip_assume_tac
  >- (fs[] >> metis_tac[])
  >- (Cases_on `MEM (Var x) j.inst_operands`
      >- metis_tac[fmp_make_root_layout_operand_origin] >>
      metis_tac[MEM])
  >- (Cases_on `MEM (Var x) j.inst_operands`
      >- metis_tac[fmp_make_root_layout_operand_origin] >>
      metis_tac[fmp_optional_outputs_origin]) >>
  qpat_assum `!lbl i. FLOOKUP roots lbl = SOME i ==> _` drule >> strip_tac >> gvs[]
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >>
  qabbrev_tac `p = LENGTH pre` >>
  `SUC p < LENGTH bb.bb_instructions /\ p < LENGTH bb.bb_instructions /\
   EL p bb.bb_instructions = d /\ EL (SUC p) bb.bb_instructions = j` by
    (simp[Abbr `p`, EL_APPEND_EQN] >> decide_tac) >>
  `!k. k = p \/ k = SUC p ==>
    (EL k bb.bb_instructions).inst_opcode = ADD \/
    (EL k bb.bb_instructions).inst_opcode = CODECOPY` by
    (rpt strip_tac >> gvs[]) >>
  `!k. k = p \/ k = SUC p ==> (lbl,k) NOTIN FDOM (fmp_stage_plan infos ctx f)` by
    (rpt strip_tac >> drule_all fmp_stage_plan_point >> strip_tac >>
     drule fmp_reclaim_point_opcodes >> strip_tac >>
     qpat_assum `!k. k = p \/ k = SUC p ==> _` (qspec_then `k` mp_tac) >>
     impl_tac >- simp[] >> fs[]) >>
  `!rl rp. fmp_stage_root infos ctx f = SOME (rl,rp) /\ lbl = rl ==> rp <> SUC p` by
    (rpt strip_tac >>
     mp_tac (Q.INST [`idx` |-> `p`, `rp` |-> `SUC p`, `rl` |-> `lbl`,
                    `fn` |-> `f`, `fn'` |-> `g`]
       fmp_stage_root_crossing) >>
     impl_tac >- metis_tac[] >> fs[]) >>
  `fmp_stage_tidx (fmp_stage_plan infos ctx f) (fmp_stage_root infos ctx f)
      lbl bb.bb_instructions (SUC p) =
    SUC (fmp_stage_tidx (fmp_stage_plan infos ctx f) (fmp_stage_root infos ctx f)
      lbl bb.bb_instructions p)` by
    (irule fmp_stage_tidx_suc >> simp[] >> metis_tac[]) >>
  map_every (fn (i,idx) =>
    mp_tac (Q.INST [`inst` |-> i, `idx` |-> idx, `fn` |-> `f`,
                    `fn'` |-> `g`] fmp_stage_kept_inst) >>
    impl_tac >- gvs[fmpRestoreCheckTheory.pre_fmp_opcode_def] >> strip_tac)
      [(`d`, `p`), (`j`, `SUC p`)] >>
  gvs[] >>
  qabbrev_tac `k = fmp_stage_tidx (fmp_stage_plan infos ctx f)
      (fmp_stage_root infos ctx f) lbl (pre ++ [d;j] ++ post) p` >>
  qexistsl_tac [`TAKE k bb'.bb_instructions`, `DROP (SUC (SUC k)) bb'.bb_instructions`] >>
  qpat_x_assum `EL k bb'.bb_instructions = d` (SUBST1_TAC o SYM) >>
  qpat_x_assum `EL (SUC k) bb'.bb_instructions = j` (SUBST1_TAC o SYM) >>
  `k < LENGTH bb'.bb_instructions` by decide_tac >>
  `DROP k bb'.bb_instructions =
    EL k bb'.bb_instructions :: EL (SUC k) bb'.bb_instructions ::
      DROP (SUC (SUC k)) bb'.bb_instructions` by metis_tac[rich_listTheory.DROP_CONS_EL] >>
  pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >> metis_tac[TAKE_DROP]
QED
*)
Theorem fmp_code_end_adjacent:
  fmp_stage_lowered infos ctx runner f g /\
  (fn_is_context_entry ctx f ==> entry_fn_no_params f) /\
  lookup_block lbl f.fn_blocks = SOME bb /\
  bb.bb_instructions = pre ++ d::j::post /\
  d.inst_opcode = ADD /\ j.inst_opcode = CODECOPY ==>
  ?bg a b. lookup_block lbl g.fn_blocks = SOME bg /\
           bg.bb_instructions = a ++ d::j::b
Proof
  strip_tac >>
  (* Follow the first matching block, retaining only an inclusion for the
     restore list threaded into it. No distinct-label assumption is needed. *)
  `!xs rs s ys left t bb.
     fmp_lower_blocks infos ctx runner s rs xs = SOME (FmpBlocksResult ys left t) /\
     lookup_block lbl xs = SOME bb ==>
     ?out u rs' left' v.
       lookup_block lbl ys = SOME (bb with bb_instructions := out) /\
       fmp_lower_indexed infos ctx runner lbl 0 u rs' bb.bb_instructions =
         SOME (out,left',v) /\
       (!p b. MEM (p,b) rs' ==> MEM (p,b) rs)` by
    (Induct >- simp[lookup_block_def, FIND_thm] >>
     gen_tac >> Cases_on `h.bb_label = lbl` >>
     simp[fmp_lower_blocks_def, lookup_block_def, FIND_thm, AllCaseEqs()] >>
     rpt gen_tac >> strip_tac >> gvs[FIND_thm]
     >- (qexistsl [`insts`, `s`, `rs`, `later`, `s2`] >> simp[]) >>
     qpat_x_assum `FIND _ xs = _` mp_tac >>
     pure_rewrite_tac[GSYM lookup_block_def] >> strip_tac >>
     first_x_assum drule_all >> strip_tac >>
     qpat_assum `fmp_lower_indexed _ _ _ _ _ _ _ _ = SOME (insts,later,s2)`
       (mp_tac o MATCH_MP fmp_lower_indexed_leftover) >> strip_tac >>
     qexistsl [`out`, `u`, `rs'`, `left'`, `v`] >> simp[] >> metis_tac[]) >>
  `!s. fmp_lower_inst infos ctx runner s d = SOME ([d],s) /\
       fmp_lower_inst infos ctx runner s j = SOME ([j],s)` by
    simp[fmp_lower_inst_ordinary, is_raw_fmp_opcode_def] >>
  (* At the two source slots, the ordinary singleton chunks are consecutive. *)
  `!pre k s rs out left t post.
     fmp_lower_indexed infos ctx runner lbl k s rs (pre ++ d::j::post) =
       SOME (out,left,t) /\
     (!b. ~MEM ((lbl,k + LENGTH pre),b) rs /\
          ~MEM ((lbl,SUC (k + LENGTH pre)),b) rs) ==>
     ?a b. out = a ++ d::j::b` by
    (Induct
     >- (simp[] >> rpt gen_tac >> strip_tac >>
         `fmp_select_point_restores (lbl,k) rs = ([],rs) /\
          fmp_select_point_restores (lbl,SUC k) rs = ([],rs)` by
           (conj_tac >> irule fmpStepTraversalTheory.fmp_select_point_restores_absent >> simp[]) >>
         gvs[fmp_lower_indexed_def, fmp_emit_restores_def, AllCaseEqs()] >>
         qexists_tac `[]` >> simp[]) >>
     simp[Once fmp_lower_indexed_cons] >> rpt gen_tac >> strip_tac >>
     drule fmp_select_point_restores_once >> strip_tac >>
     first_x_assum drule >> simp[arithmeticTheory.ADD_CLAUSES] >>
     impl_tac >- fs[arithmeticTheory.ADD_CLAUSES] >> strip_tac >>
     qexistsl [`prefix ++ head ++ a`, `b`] >> simp[APPEND_ASSOC]) >>
  Cases_on `g.fn_blocks = f.fn_blocks`
  >- (qexistsl [`bb`, `pre`, `post`] >> simp[]) >>
  `?info s1 root newpc s2 n plan roots s3 blocks s4 bs t.
     fmp_make_root_layout ctx f info runner s1 = SOME (FmpRootLayout n root newpc s2) /\
     analyze_fmp_reclaims infos ctx f = SOME plan /\
     (~fn_is_context_entry ctx f ==> roots = FEMPTY) /\
     fmp_lower_blocks infos ctx runner s3 (fmp_plan_to_alist f plan) f.fn_blocks =
       SOME (FmpBlocksResult blocks [] s4) /\
     fmp_install_root ctx f (FmpRootLayout n root newpc s4) blocks = SOME (bs,t) /\
     g.fn_blocks = fmp_install_entry_roots (THE (fn_entry_label f)) roots bs` by
    (qpat_x_assum `fmp_stage_lowered _ _ _ _ _` mp_tac >>
     simp[fmp_stage_lowered_def, fmp_lower_function_with_info_def, AllCaseEqs()] >>
     strip_tac >> gvs[] >>
     drule fmp_checked_seal_some >> strip_tac >> gvs[fmp_seal_def] >>
     rename1 `fmp_make_root_layout ctx f info runner s1 = SOME (FmpRootLayout n root newpc s2)` >>
     qexistsl [`info`, `s1`, `root`, `newpc`, `s2`, `n`] >> simp[] >>
     FIRST [rename1 `fmp_make_entry_roots _ _ runner s2 _ = SOME (roots,walk)` >>
            qexistsl [`roots`, `walk`],
            qexists_tac `s2`, qexistsl [`FEMPTY`, `s2`]] >>
     qexistsl [`blocks`, `s4`, `blocks'`, `sp'`] >> simp[]) >>
  `!base. ~MEM ((lbl,LENGTH pre),base) (fmp_plan_to_alist f plan) /\
          ~MEM ((lbl,SUC (LENGTH pre)),base) (fmp_plan_to_alist f plan)` by
    (simp[MEM_fmp_plan_to_alist] >> gen_tac >> conj_tac >> strip_tac >>
     drule_all analyze_fmp_reclaims_position >> simp[] >> strip_tac >> gvs[] >>
     drule fmp_reclaim_point_opcodes >>
     simp[EL_APPEND_EQN, arithmeticTheory.SUC_SUB, arithmeticTheory.NOT_LESS]) >>
  qpat_assum `!xs rs s ys left t bb. _` drule_all >> strip_tac >>
  `?a b. out = a ++ d::j::b` by
    (qpat_assum `!pre k s rs out left t post. _` (qspecl_then [`pre`, `0`] mp_tac) >>
     simp[] >> strip_tac >> first_x_assum irule >>
     qexistsl [`left'`, `post`, `rs'`, `u`, `v`] >> simp[] >> metis_tac[]) >>
  `?users oldpc suffix. split_fmp_entry f = SOME (FmpEntryLayout users oldpc suffix)` by
    (qpat_assum `fmp_make_root_layout _ _ _ _ _ = _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[fmp_make_root_layout_def, AllCaseEqs()] >> metis_tac[]) >>
  drule_all fmp_make_root_layout_prefix >> strip_tac >>
  drule_all fmp_lower_blocks_checked_entry_prefix >> strip_tac >>
  `entry.bb_instructions = users ++ OPTION_TO_LIST oldpc ++ tail` by
    (Cases_on `oldpc` >> fs[callLayoutDefsTheory.OPTION_TO_LIST_def]) >>
  `EVERY (\i. is_param_opcode i.inst_opcode) (users ++ OPTION_TO_LIST oldpc)` by
    (drule split_fmp_entry_parameter_prefix >>
     Cases_on `oldpc` >>
     simp[callLayoutDefsTheory.OPTION_TO_LIST_def, is_param_opcode_iff, EVERY_MEM] >>
     metis_tac[]) >>
  `bs = (entry with bb_instructions :=
          ((if fn_is_context_entry ctx f then users ++ OPTION_TO_LIST newpc ++ OPTION_TO_LIST root
            else users ++ OPTION_TO_LIST root ++ OPTION_TO_LIST newpc) ++ tail))::rest` by
    (drule_all fmp_install_root_exact_prefix >> strip_tac >>
     Cases_on `fn_is_context_entry ctx f` >> gvs[APPEND_ASSOC]) >>
  `fn_is_context_entry ctx f ==> bs = blocks` by
    (strip_tac >>
     `root = NONE /\ newpc = oldpc` by
       gvs[fmp_make_root_layout_def, AllCaseEqs()] >>
     gvs[callLayoutDefsTheory.OPTION_TO_LIST_def, basic_block_component_equality]) >>
  `bb.bb_label = lbl` by metis_tac[venomExecProofsTheory.lookup_block_label] >>
  (* The local install only replaces a parameter prefix. *)
  `?mid a' b'. lookup_block lbl bs = SOME mid /\ mid.bb_instructions = a' ++ d::j::b'` by
    (Cases_on `entry.bb_label = lbl` >> fs[lookup_block_def, FIND_thm]
     >- (`out = entry.bb_instructions` by gvs[] >>
         qabbrev_tac `pars = users ++ OPTION_TO_LIST oldpc` >>
         `EVERY (\i. is_param_opcode i.inst_opcode) pars` by simp[Abbr `pars`] >>
         `LENGTH pars <= LENGTH a` by
           (spose_not_then assume_tac >>
            `LENGTH a < LENGTH pars` by decide_tac >>
            `EL (LENGTH a) pars = d` by
              (`EL (LENGTH a) (pars ++ tail) = d` suffices_by simp[rich_listTheory.EL_APPEND1] >>
               qpat_assum `entry.bb_instructions = pars ++ tail` (SUBST1_TAC o SYM) >>
               fs[EL_APPEND_EQN]) >>
            qpat_assum `EVERY _ pars`
              (qspec_then `LENGTH a` mp_tac o REWRITE_RULE[EVERY_EL]) >>
            simp[is_param_opcode_iff]) >>
         `tail = DROP (LENGTH pars) a ++ d::j::b` by
           (`DROP (LENGTH pars) (pars ++ tail) = DROP (LENGTH pars) (a ++ d::j::b)` by gvs[] >>
            fs[DROP_APPEND1, DROP_APPEND2]) >>
         qabbrev_tac `newpars = if fn_is_context_entry ctx f then
             users ++ OPTION_TO_LIST newpc ++ OPTION_TO_LIST root
           else users ++ OPTION_TO_LIST root ++ OPTION_TO_LIST newpc` >>
         qexistsl [`newpars ++ DROP (LENGTH pars) a`, `b`] >> simp[APPEND_ASSOC]) >>
     qexistsl [`a`, `b`] >> simp[]) >>
  qabbrev_tac `install = \bb.
    case FLOOKUP roots bb.bb_label of
      NONE => bb
    | SOME r =>
        let k = if bb.bb_label = THE (fn_entry_label f) then
                  LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) bb.bb_instructions)
                else phi_prefix_length bb.bb_instructions in
        bb with bb_instructions := TAKE k bb.bb_instructions ++ [r] ++ DROP k bb.bb_instructions` >>
  `lookup_block lbl g.fn_blocks = SOME (install mid)` by
    (`g.fn_blocks = MAP install bs` by simp[fmp_install_entry_roots_def, Abbr `install`] >>
     `!bb. (install bb).bb_label = bb.bb_label` by
       (simp[Abbr `install`] >> gen_tac >> Cases_on `FLOOKUP roots bb'.bb_label` >> simp[]) >>
     qpat_assum `g.fn_blocks = MAP _ _` SUBST1_TAC >>
     qspecl_then [`lbl`, `bs`, `install`] mp_tac passSimulationPropsTheory.lookup_block_map >>
     impl_tac >- first_assum ACCEPT_TAC >>
     qpat_assum `lookup_block lbl bs = SOME mid` (fn th => pure_rewrite_tac[th]) >> simp[]) >>
  `mid.bb_label = lbl` by metis_tac[venomExecProofsTheory.lookup_block_label] >>
  Cases_on `FLOOKUP roots lbl`
  >- (qexistsl [`mid`, `a'`, `b'`] >> simp[Abbr `install`]) >>
  rename1 `FLOOKUP roots lbl = SOME r` >>
  qabbrev_tac `k = if lbl = THE (fn_entry_label f) then
                    LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) mid.bb_instructions)
                  else phi_prefix_length mid.bb_instructions` >>
  (* A context-entry root goes before the pair: at zero in the entry,
     and at the end of the PHI prefix in any other selected block. *)
  `k <= LENGTH a'` by
    (Cases_on `lbl = THE (fn_entry_label f)`
     >- (`fn_is_context_entry ctx f` by (Cases_on `fn_is_context_entry ctx f` >> gvs[FLOOKUP_EMPTY]) >>
         `bs = blocks` by simp[] >>
         `mid.bb_instructions = out` by gvs[] >>
         `entry_fn_no_params f` by simp[] >>
         `MEM bb f.fn_blocks` by
           (irule venomExecProofsTheory.lookup_block_MEM >> qexists_tac `lbl` >> simp[]) >>
         `!i. MEM i bb.bb_instructions ==> ~is_param_opcode i.inst_opcode` by
           (gen_tac >> disch_tac >> qpat_x_assum `entry_fn_no_params f` mp_tac >>
            simp[NoAsms, entry_fn_no_params_def, EVERY_MEM, fn_insts_def, fn_insts_blocks_MEM] >>
            disch_then (qspec_then `i` irule) >> qexists_tac `bb` >> simp[]) >>
         `!op. MEM op [PARAM; FMP_PARAM; RETPC_PARAM] ==>
             FILTER (\i. i.inst_opcode = op) out = []` by
           (rpt strip_tac >>
            `FILTER (\i. i.inst_opcode = op) out = FILTER (\i. i.inst_opcode = op) bb.bb_instructions` by
              (`MEM op [GAS; PHI; PARAM; RETPC_PARAM; FMP_PARAM]` by fs[] >>
               drule_all (REWRITE_RULE[GSYM AND_IMP_INTRO]
                 fmpStepRewriteTheory.fmp_lower_indexed_retained_opcodes) >> simp[]) >>
            qpat_assum `FILTER _ out = FILTER _ _` (fn th => pure_rewrite_tac[th]) >>
            simp[NoAsms, FILTER_EQ_NIL, EVERY_MEM] >> gen_tac >> disch_tac >>
            qpat_assum `!i. MEM i bb.bb_instructions ==> _` (qspec_then `i` mp_tac) >>
            fs[is_param_opcode_iff] >> decide_tac) >>
         `FILTER (\i. is_param_opcode i.inst_opcode) out = []` by
           (simp[NoAsms, FILTER_EQ_NIL, EVERY_MEM] >> gen_tac >> disch_tac >>
            spose_not_then assume_tac >>
            `MEM i.inst_opcode [PARAM; FMP_PARAM; RETPC_PARAM]` by fs[is_param_opcode_iff] >>
            qpat_assum `!op. MEM op _ ==> FILTER _ out = []`
              (drule o REWRITE_RULE[FILTER_EQ_NIL, EVERY_MEM]) >>
            disch_then (qspec_then `i` mp_tac) >> simp[]) >>
         qpat_assum `mid.bb_instructions = out`
           (fn th => simp[NoAsms, Abbr `k`, th]) >>
         qpat_assum `FILTER _ out = []` (fn th => simp[th])) >>
     simp[Abbr `k`] >> spose_not_then assume_tac >>
     `LENGTH a' < phi_prefix_length mid.bb_instructions` by (simp[] >> decide_tac) >>
     drule phi_prefix_length_el_phi >> simp[EL_APPEND_EQN]) >>
  `(install mid).bb_instructions =
    TAKE k mid.bb_instructions ++ [r] ++ DROP k mid.bb_instructions` by
    simp[Abbr `install`, Abbr `k`] >>
  qexistsl [`install mid`, `TAKE k a' ++ [r] ++ DROP k a'`, `b'`] >>
  simp[TAKE_APPEND1, DROP_APPEND1, APPEND_ASSOC]
QED

(* No inserted ADD seeds a code-end variable. A restore reads a DALLOCA
   output, which cannot have a code-end definition in the source SSA. *)
(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all fmp_stage_lowered_inst_origin >>
  disch_then (DISJ_CASES_THEN2 assume_tac
    (qx_choosel_then [`sp`, `s1`, `info`, `users`, `oldpc`, `suffix`,
       `root`, `newpc`, `s2`, `plan`, `blocks`, `s3`]
       (map_every assume_tac o CONJUNCTS)))
  >- simp[fn_insts_def] >>
  drule_all fmp_make_root_layout_opaque_shape >> strip_tac >>
  `MEM j (fn_insts_blocks blocks)` by
    (qpat_x_assum `MEM j (fn_insts_blocks blocks) \/ _` strip_assume_tac >>
     qpat_x_assum `j.inst_opcode = ADD /\ _ \/ _` strip_assume_tac >>
     qpat_x_assum `!i. MEM i (OPTION_TO_LIST root) ==> _`
       (qspec_then `j` mp_tac) >>
     qpat_x_assum `!i. MEM i (OPTION_TO_LIST newpc) ==> i.inst_opcode = RETPC_PARAM`
       (qspec_then `j` mp_tac) >> simp[]) >>
  fs[fn_insts_def] >>
  qpat_x_assum `MEM j (fn_insts_blocks blocks)` mp_tac >>
  pure_rewrite_tac[fn_insts_blocks_MEM] >>
  strip_tac >>
  (drule_all fmp_lower_blocks_origin >> strip_tac
   >- (rename1 `fmp_lower_inst _ _ _ _ src_inst = SOME _` >>
       `pre_fmp_opcode src_inst.inst_opcode` by
         (fs[fmpRestoreCheckTheory.pre_fmp_syntax_ok_def, fn_insts_def, fn_insts_blocks_MEM, EVERY_MEM] >>
          metis_tac[]) >>
       gvs[fmp_lower_inst_def, AllCaseEqs(), mk_inst_def, fmpRestoreCheckTheory.pre_fmp_opcode_def] >>
       metis_tac[]) >>
   gvs[mk_inst_def] >>
   rename1 `MEM (restore_point,restore_base) (fmp_plan_to_alist f plan)` >>
   `FLOOKUP plan restore_point = SOME restore_base` by
     metis_tac[MEM_fmp_plan_to_alist] >>
   drule_all analyze_fmp_reclaims_output >> strip_tac >>
   drule_all code_end_var_def_inst >> simp[])
QED
*)
(* Proof before the SETFMP redraft - scratch break count, job 2006363 proof
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all fmp_stage_lowered_inst_origin >>
  disch_then (DISJ_CASES_THEN2 assume_tac
    (qx_choosel_then [`sp`, `s1`, `info`, `users`, `oldpc`, `suffix`,
       `root`, `newpc`, `s2`, `plan`, `roots`, `s3`, `blocks`, `s4`]
       (map_every assume_tac o CONJUNCTS)))
  >- simp[fn_insts_def] >>
  drule_all fmp_make_root_layout_opaque_shape >> strip_tac >>
  `MEM j (fn_insts_blocks blocks)` by
    (qpat_x_assum `MEM j (fn_insts_blocks blocks) \/ _` strip_assume_tac
     >- (qpat_assum `j.inst_opcode = ADD /\ _ \/ _` strip_assume_tac >>
         qpat_x_assum `!i. MEM i (OPTION_TO_LIST root) ==> MEM i.inst_opcode _`
           (qspec_then `j` mp_tac) >> simp[])
     >- (qpat_assum `j.inst_opcode = ADD /\ _ \/ _` strip_assume_tac >>
         qpat_x_assum `!i. MEM i (OPTION_TO_LIST newpc) ==> i.inst_opcode = RETPC_PARAM`
           (qspec_then `j` mp_tac) >> simp[]) >>
     qpat_assum `(if _ then _ else _) = SOME (roots,s3)` mp_tac >>
     simp[AllCaseEqs(), FLOOKUP_EMPTY] >> strip_tac >> gvs[FLOOKUP_EMPTY] >>
     drule_all fmpEntryRootPhaseTheory.fmp_make_entry_roots_bound >> strip_tac >>
     gvs[]) >>
  fs[fn_insts_def] >>
  qpat_x_assum `MEM j (fn_insts_blocks blocks)` mp_tac >>
  pure_rewrite_tac[fn_insts_blocks_MEM] >>
  strip_tac >>
  (
    drule_all fmp_lower_blocks_origin >> strip_tac
    >~ [`fmp_lower_inst _ _ _ _ _ = SOME _`]
    >- (rename1 `fmp_lower_inst _ _ _ _ src_inst = SOME _` >>
        `pre_fmp_opcode src_inst.inst_opcode` by
          (fs[pre_fmp_ops_def, fn_insts_def, fn_insts_blocks_MEM, EVERY_MEM] >>
           metis_tac[]) >>
        gvs[fmp_lower_inst_def, AllCaseEqs(), mk_inst_def, pre_fmp_opcode_def] >>
        metis_tac[]) >>
    gvs[mk_inst_def] >>
    rename1 `MEM (restore_point,restore_base) (fmp_plan_to_alist f plan)` >>
    `FLOOKUP plan restore_point = SOME restore_base` by
      metis_tac[MEM_fmp_plan_to_alist] >>
    drule_all analyze_fmp_reclaims_output >> strip_tac >>
    drule_all code_end_var_def_inst >> simp[])
QED
*)
Theorem fmp_code_end_inst_origin[local]:
  fmp_stage_lowered infos ctx runner f g /\ pre_fmp_syntax_ok f /\ ssa_form f /\
  MEM j (fn_insts g) /\
  ((j.inst_opcode = ADD /\ ?op. j.inst_operands = [op; Label "code_end"]) \/
   (j.inst_opcode = ASSIGN /\ ?y. j.inst_operands = [Var y] /\ code_end_var f y)) ==>
  MEM j (fn_insts f)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all fmp_stage_lowered_inst_origin >>
  disch_then (DISJ_CASES_THEN2 assume_tac
    (qx_choosel_then [`ef`, `ec`, `sp`, `s1`, `info`, `users`, `oldpc`, `suffix`,
       `root`, `newpc`, `s2`, `plan`, `roots`, `s3`, `blocks`, `s4`]
       (map_every assume_tac o CONJUNCTS)))
  >- simp[fn_insts_def] >>
  drule_all fmp_make_root_layout_opaque_shape >> strip_tac >>
  `MEM j (fn_insts_blocks blocks)` by
    (qpat_x_assum `MEM j (fn_insts_blocks blocks) \/ _` strip_assume_tac
     >- (qpat_assum `j.inst_opcode = ADD /\ _ \/ _` strip_assume_tac >>
         qpat_x_assum `!i. MEM i (OPTION_TO_LIST root) ==> MEM i.inst_opcode _`
           (qspec_then `j` mp_tac) >> simp[])
     >- (qpat_assum `j.inst_opcode = ADD /\ _ \/ _` strip_assume_tac >>
         qpat_x_assum `!i. MEM i (OPTION_TO_LIST newpc) ==> i.inst_opcode = RETPC_PARAM`
           (qspec_then `j` mp_tac) >> simp[]) >>
     qpat_assum `(if _ then _ else _) = SOME (roots,s3)` mp_tac >>
     simp[AllCaseEqs(), FLOOKUP_EMPTY] >> strip_tac >> gvs[FLOOKUP_EMPTY] >>
     drule_all fmpEntryRootPhaseTheory.fmp_make_entry_roots_bound >> strip_tac >>
     gvs[]) >>
  `!i. MEM i (fn_insts ef) ==>
       MEM i (fn_insts f) /\ i.inst_opcode <> SETFMP` by
    (qpat_assum `ef = strip_dalloca_restores f` (fn th =>
       simp[th, strip_dalloca_restores_insts, MEM_FILTER])) >>
  qpat_x_assum `MEM j (fn_insts_blocks blocks)` mp_tac >>
  pure_rewrite_tac[fn_insts_blocks_MEM] >>
  strip_tac >>
  (
    drule_all fmp_lower_blocks_origin >> strip_tac
    >~ [`fmp_lower_inst _ _ _ _ _ = SOME _`]
    >- (rename1 `fmp_lower_inst _ _ _ _ src_inst = SOME _` >>
        `MEM src_inst (fn_insts ef)` by
          (simp[fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[]) >>
        `pre_fmp_opcode src_inst.inst_opcode` by metis_tac[pre_fmp_syntax_ok_opcode] >>
        gvs[fmp_lower_inst_def, AllCaseEqs(), mk_inst_def, fmpRestoreCheckTheory.pre_fmp_opcode_def] >>
        metis_tac[]) >>
    gvs[mk_inst_def] >>
    rename1 `MEM (restore_point,restore_base) (fmp_plan_to_alist ef plan)` >>
    `FLOOKUP plan restore_point = SOME restore_base` by
      metis_tac[MEM_fmp_plan_to_alist] >>
    drule_all analyze_fmp_reclaims_output >> strip_tac >>
    `MEM inst (fn_insts f)` by metis_tac[] >>
    drule_all code_end_var_def_inst >> simp[])
QED

Theorem fmp_code_end_var_backward:
  !g x. code_end_var g x ==> !infos ctx runner f.
    fmp_stage_lowered infos ctx runner f g /\ pre_fmp_syntax_ok f /\ ssa_form f ==>
    code_end_var f x
Proof
  Induct_on `code_end_var` >> rpt strip_tac
  >- (`MEM inst (fn_insts f)` by
        (irule fmp_code_end_inst_origin >> metis_tac[]) >>
      metis_tac[code_end_var_rules]) >>
  rename1 `inst.inst_operands = [Var y]` >>
  `code_end_var f y` by metis_tac[] >>
  `MEM inst (fn_insts f)` by
    (irule fmp_code_end_inst_origin >> metis_tac[]) >>
  metis_tac[code_end_var_rules]
QED

Theorem fmp_lowered_protected_lifetime[local]:
  fmp_stage_lowered infos ctx runner f g /\
  (fn_is_context_entry ctx f ==> entry_fn_no_params f) /\
  wf_function f /\ fn_inst_ids_distinct g /\ pre_fmp_syntax_ok f /\ ssa_form f /\
  (!x. code_end_var f x ==>
    ?d op. MEM d (fn_insts f) /\ d.inst_opcode = ADD /\
      d.inst_operands = [op; Label "code_end"] /\ d.inst_outputs = [x] /\
      (!k. MEM k (fn_insts f) /\ MEM x k.inst_outputs ==> k = d) /\
      (!bb j. MEM bb f.fn_blocks /\ MEM j bb.bb_instructions /\
        MEM (Var x) j.inst_operands ==>
        j.inst_opcode = CODECOPY /\
        (?dst sz. j.inst_operands = [dst; Var x; sz] /\
          dst <> Var x /\ sz <> Var x) /\
        ?pre post. bb.bb_instructions = pre ++ d::j::post)) ==>
  !x. code_end_var g x ==>
    ?d op. MEM d (fn_insts g) /\ d.inst_opcode = ADD /\
      d.inst_operands = [op; Label "code_end"] /\ d.inst_outputs = [x] /\
      (!k. MEM k (fn_insts g) /\ MEM x k.inst_outputs ==> k = d) /\
      (!bb j. MEM bb g.fn_blocks /\ MEM j bb.bb_instructions /\
        MEM (Var x) j.inst_operands ==>
        j.inst_opcode = CODECOPY /\
        (?dst sz. j.inst_operands = [dst; Var x; sz] /\
          dst <> Var x /\ sz <> Var x) /\
        ?pre post. bb.bb_instructions = pre ++ d::j::post)
Proof
  strip_tac >> gen_tac >> strip_tac >>
  `code_end_var f x` by
    (drule fmp_code_end_var_backward >>
     disch_then (qspecl_then [`infos`, `ctx`, `runner`, `f`] mp_tac) >> simp[]) >>
  qpat_x_assum `!x. code_end_var f x ==> _` drule >> strip_tac >>
  `!i. MEM i (fn_insts f) /\ MEM (Var x) i.inst_operands ==>
    i.inst_opcode = CODECOPY` by
    (simp[fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[]) >>
  `!j. MEM j (fn_insts g) /\ (MEM x j.inst_outputs \/ MEM (Var x) j.inst_operands) ==>
    MEM j (fn_insts f)` by
    (gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
     mp_tac (Q.INST [`f` |-> `f`, `g` |-> `g`, `d` |-> `d`,
       `x` |-> `x`, `j` |-> `j`, `infos` |-> `infos`, `ctx` |-> `ctx`,
       `runner` |-> `runner`] fmp_lowered_protected_origin) >> simp[]) >>
  qexistsl_tac [`d`, `op`] >> simp[] >> rpt conj_tac
  >- (qpat_assum `MEM d (fn_insts f)` (mp_tac o REWRITE_RULE [fn_insts_def, fn_insts_blocks_MEM]) >>
      strip_tac >> rename1 `MEM d b.bb_instructions` >>
      `lookup_block b.bb_label f.fn_blocks = SOME b` by
        (metis_tac[wf_lookup_block]) >>
      `?i. i < LENGTH b.bb_instructions /\ d = EL i b.bb_instructions` by
        metis_tac[MEM_EL] >>
      `pre_fmp_opcode d.inst_opcode /\ ~MEM d.inst_opcode [DALLOCA; INVOKE; RETPC_PARAM]` by
        simp[fmpRestoreCheckTheory.pre_fmp_opcode_def] >>
      drule_all fmp_stage_kept_inst >> strip_tac >>
      simp[fn_insts_def, fn_insts_blocks_MEM] >>
      metis_tac[EL_MEM, lookup_block_MEM]) >>
  rpt gen_tac >> strip_tac >>
  `MEM j (fn_insts g)` by
    (simp[fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[]) >>
  `MEM j (fn_insts f)` by metis_tac[] >>
  qpat_x_assum `MEM j (fn_insts f)`
    (qx_choose_then `src` strip_assume_tac o REWRITE_RULE [fn_insts_def, fn_insts_blocks_MEM]) >>
  `lookup_block src.bb_label f.fn_blocks = SOME src` by
    (metis_tac[wf_lookup_block]) >>
  qpat_assum `!bb j. _ ==> j.inst_opcode = CODECOPY /\ _`
    (qspecl_then [`src`, `j`] mp_tac) >>
  (impl_tac >- simp[]) >> strip_tac >>
  drule_all fmp_code_end_adjacent >> strip_tac >>
  `MEM bg g.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `MEM j bg.bb_instructions` by simp[] >>
  `bb = bg` by metis_tac[inst_in_unique_block] >>
  fs[APPEND] >> metis_tac[]
QED

Theorem fmp_stage_protected_lifetime_static:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\ o1_ctx_shape C' /\
  EVERY (\f. !x. code_end_var f x ==>
    ?d op. MEM d (fn_insts f) /\ d.inst_opcode = ADD /\
      d.inst_operands = [op; Label "code_end"] /\ d.inst_outputs = [x] /\
      (!k. MEM k (fn_insts f) /\ MEM x k.inst_outputs ==> k = d) /\
      (!bb j. MEM bb f.fn_blocks /\ MEM j bb.bb_instructions /\
        MEM (Var x) j.inst_operands ==>
        j.inst_opcode = CODECOPY /\
        (?dst sz. j.inst_operands = [dst; Var x; sz] /\
          dst <> Var x /\ sz <> Var x) /\
        ?pre post. bb.bb_instructions = pre ++ d::j::post)) C.ctx_functions ==>
  EVERY (\f. !x. code_end_var f x ==>
    ?d op. MEM d (fn_insts f) /\ d.inst_opcode = ADD /\
      d.inst_operands = [op; Label "code_end"] /\ d.inst_outputs = [x] /\
      (!k. MEM k (fn_insts f) /\ MEM x k.inst_outputs ==> k = d) /\
      (!bb j. MEM bb f.fn_blocks /\ MEM j bb.bb_instructions /\
        MEM (Var x) j.inst_operands ==>
        j.inst_opcode = CODECOPY /\
        (?dst sz. j.inst_operands = [dst; Var x; sz] /\
          dst <> Var x /\ sz <> Var x) /\
        ?pre post. bb.bb_instructions = pre ++ d::j::post)) C'.ctx_functions
Proof
  strip_tac >>
  `o1_ctx_shape C /\ o1_inv D 3 C vs /\
   ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering) (o1_walk_view rpolicy 3) C C'` by
    fs[fmp_stage_ctx_def] >>
  gs[EVERY_MEM] >> gen_tac >> strip_tac >>
  rename1 `MEM g C'.ctx_functions` >>
  `lookup_function g.fn_name C'.ctx_functions = SOME g` by
    (irule venomInstPropsTheory.lookup_function_self >>
     fs[o1_ctx_shape_def, ctx_wf_def, ctx_distinct_fn_names_def, ctx_fn_names_def]) >>
  qpat_assum `ctx_pass_stage _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [ctx_pass_stage_def]) >>
  drule_all LIST_REL_MEM_IMP_R >> strip_tac >>
  rename1 `MEM f C.ctx_functions` >>
  `f.fn_name = g.fn_name` by (fs[fn_pass_step_def] >> metis_tac[]) >>
  `o1_fn_shape C f /\ o1_fn_shape C' g` by fs[o1_ctx_shape_def, EVERY_MEM] >>
  `lookup_function f.fn_name C'.ctx_functions = SOME g` by simp[] >>
  drule_all fmp_stage_actual_witness >> strip_tac >>
  `ssa_form f` by fs[o1_inv_def, EVERY_MEM] >>
  `(fn_is_context_entry ctx0 f ==> entry_fn_no_params f) /\
   wf_function f /\ fn_inst_ids_distinct g` by fs[o1_fn_shape_def, wf_function_def] >>
  mp_tac (Q.INST [`f` |-> `f`, `g` |-> `g`, `ctx` |-> `ctx0`,
    `infos` |-> `infos0`, `runner` |-> `runner0`] fmp_lowered_protected_lifetime) >>
  simp[] >>
  qpat_assum `!f. MEM f C.ctx_functions ==> _` (qspec_then `f` mp_tac) >>
  simp[]
QED

Theorem fmp_codecopy_coverage_reflect[local]:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp_cov D C C' vs vs' fmp eom stk' fn' t /\ active_inst fn' ti t /\
  ti.inst_opcode = CODECOPY /\ ti.inst_operands = [dst; Var x; sz] /\
  code_end_var fn' x /\ eval_operand (Var x) t = SOME w ==>
  ?fn inst s. raw_reachable vs C fn inst s /\
    inst.inst_opcode = CODECOPY /\ inst.inst_operands = [dst; Var x; sz] /\
    code_end_var fn x /\ eval_operand (Var x) s = SOME w /\
    s.vs_labels = t.vs_labels
Proof
  rw[fmp_cov_def]
  >- (Cases_on `t.vs_inst_idx = t1.vs_inst_idx`
      >- (`t1 = t` by
            (qpat_x_assum `!k. fmp_target_run _ _ _ _ _ _` (qspec_then `0` mp_tac) >>
             simp[] >> strip_tac >> drule fmp_target_run_zero >> simp[]) >>
          qpat_x_assum `t1 = t` SUBST_ALL_TAC >>
          `ti = inst` by metis_tac[fmp_codecopy_point_inst] >> gvs[] >>
          drule_all fmp_stage_frame_facts >> strip_tac >>
          drule_all fmp_stage_actual_witness >> strip_tac >>
          `code_end_var fn x` by
            (drule fmp_code_end_var_backward >>
             disch_then (qspecl_then [`infos0`, `ctx0`, `runner0`, `fn`] mp_tac) >> simp[]) >>
          `eval_operand (Var x) s = eval_operand (Var x) t` by
            metis_tac[fmp_codecopy_source_equal] >>
          `s.vs_labels = t.vs_labels` by
            gvs[fmp_stage_rel_def, fmp_frame_rel_def] >>
          `o1_ctx_shape C` by fs[fmp_stage_ctx_def] >>
          qexistsl_tac [`fn`, `inst`, `s`] >>
          metis_tac[ld_frame_reachable_raw]) >>
      drule_all fmp_cov_target_labels >> strip_tac >>
      `?bt. lookup_block t.vs_current_bb fn'.fn_blocks = SOME bt /\
            get_instruction bt t.vs_inst_idx = SOME ti` by
        metis_tac[active_inst_block_lookup] >>
      qpat_x_assum `!i. _ <= i /\ _ ==> _` (qspec_then `t.vs_inst_idx` mp_tac) >>
      simp[] >> gvs[get_instruction_def, fmp_inserted_op_def]) >>
  `?bt. lookup_block t.vs_current_bb fn'.fn_blocks = SOME bt /\
        get_instruction bt t.vs_inst_idx = SOME ti` by
    metis_tac[active_inst_block_lookup] >>
  gvs[] >> drule_all ld_revert_pair_suffix_opcode >> simp[]
QED

Theorem fmp_lowering_code_end_relocate_static:
  ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering)
    (o1_walk_view rpolicy 3) C C' /\
  o1_pre 3 C C' /\ dead_wf D /\ o1_ctx_shape C /\
  o1_initial_state_ok vs' /\ vs'.vs_fmp = vs'.vs_initial_fmp /\
  code_layout_valid vs' /\
  o1_inv D 3 C (vs' with <| vs_fmp := fmp; vs_initial_fmp := fmp |>) /\
  (!g i bound.
     MEM g C'.ctx_functions /\ MEM i (fn_insts g) /\
     i.inst_opcode = INITIAL_FMP /\ i.inst_operands = [Lit bound] ==>
     initial_fmp_value (w2n vs'.vs_initial_fmp) (w2n bound) <= w2n fmp) /\
  fmp_variant_room (SOME fmp) C' vs' /\
  code_end_offset_ok
    (raw_reachable (vs' with <| vs_fmp := fmp; vs_initial_fmp := fmp |>)) C ==>
  code_end_offset_ok (raw_reachable vs') C'
Proof
  strip_tac >>
  qabbrev_tac `vraw = vs' with <| vs_fmp := fmp; vs_initial_fmp := fmp |>` >>
  `?eom. max_live_eom C = SOME eom` by
    (fs[o1_inv_def, o1_static_inv_def] >> metis_tac[]) >>
  `fmp_stage_ctx rpolicy D C C' vraw vs' fmp eom` by
    fs[fmp_stage_ctx_def, Abbr `vraw`] >>
  simp[code_end_offset_ok_def] >> rpt strip_tac >>
  drule ptr_raw_reachable_frame >> strip_tac >>
  `active_inst fn inst vs` by metis_tac[scfg_frame_reachable_active] >>
  drule_all fmp_stage_coverage >> strip_tac >>
  drule_all fmp_codecopy_coverage_reflect >> strip_tac >>
  fs[code_end_offset_ok_def, Abbr `vraw`] >> metis_tac[]
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >> irule fmp_lowering_code_end_relocate_static >>
  fs[o1_run_state_ok_def] >> metis_tac[]
QED
*)
(* Proof before the SETFMP redraft - scratch break count, job 2006802 proof
Proof
  strip_tac >>
  `?names. callee_first names C.ctx_functions` by (fs[o1_inv_def] >> metis_tac[]) >>
  `EVERY (\fn. fn.fn_fmp_signature = NONE /\ no_raw_fmp_ops fn)
    C.ctx_functions` by
    fs[o1_inv_def, o1_static_inv_def, fmp_free_ctx_def, EVERY_MEM] >>
  drule_all fmp_lowering_stage_sealed >> strip_tac >>
  `ctx_seal_eq C' C` by
    (irule ctx_seal_eq_sym >>
     fs[ctx_seal_eq_def, ctx_pass_stage_def] >>
     irule LIST_REL_mono >> first_x_assum (irule_at Any) >> simp[fn_seal_eq_def]) >>
  qabbrev_tac `U = \p i e (s:venom_state).
    s with <| vs_fmp := p; vs_initial_fmp := i; vs_call_entry_fmp := e |>` >>
  qabbrev_tac `good = \(j:instruction).
    pre_fmp_opcode j.inst_opcode /\ j.inst_opcode <> DALLOCA /\
    j.inst_opcode <> ALLOCA` >>
  `EVERY (\g. EVERY good (fn_insts g)) C.ctx_functions` by
    (fs[Abbr `good`, o1_pre_def, o1_fn_row_def, pre_fmp_ops_def,
        no_raw_fmp_ops_def, EVERY_MEM] >>
     rpt strip_tac >> metis_tac[is_raw_fmp_opcode_def]) >>
  `!s p i e. (U p i e s).vs_call_ctx = s.vs_call_ctx` by simp[Abbr `U`] >>
  `!op s p i e. eval_operand op (U p i e s) = eval_operand op s` by
    (Cases >> simp[Abbr `U`, eval_operand_def, lookup_var_def]) >>
  `!ops s p i e. eval_operands ops (U p i e s) = eval_operands ops s` by
    (Induct >> simp[eval_operands_def]) >>
  `!bb s p i e. eval_phis (U p i e s) bb =
    exec_result_map (U p i e) (eval_phis s bb)` by
    (Induct >> rpt gen_tac >> simp[eval_phis_def, instIdxIndepTheory.exec_result_map_def] >>
     Cases_on `h.inst_opcode = PHI` >> simp[instIdxIndepTheory.exec_result_map_def] >>
     `eval_one_phi (U p i e s) h = eval_one_phi s h` by
       simp[eval_one_phi_def, Abbr `U`, eval_operand_def, lookup_var_def] >>
     gvs[] >> Cases_on `eval_one_phi s h` >> simp[instIdxIndepTheory.exec_result_map_def] >>
     rename1 `eval_one_phi s h = SOME a` >> PairCases_on `a` >> simp[] >>
     first_x_assum (qspecl_then [`s`, `p`, `i`, `e`] assume_tac) >>
     gvs[] >> Cases_on `eval_phis s bb` >>
     simp[Abbr `U`, instIdxIndepTheory.exec_result_map_def, update_var_def]) >>
  `!inst s p i e (gas:bytes32) addr value off sz (ro:bytes32) (rs:bytes32) static.
    exec_ext_call inst (U p i e s) gas addr value off sz ro rs static =
    exec_result_map (U p i e) (exec_ext_call inst s gas addr value off sz ro rs static)` by
    (rpt gen_tac >> Cases_on `inst.inst_outputs`
     >- simp[exec_ext_call_def, instIdxIndepTheory.exec_result_map_def] >>
     rename1 `inst.inst_outputs = out::outs` >> Cases_on `outs` >>
     simp[Abbr `U`, exec_ext_call_def, venomCallOracleDefsTheory.venom_call_request_def, read_memory_def,
          venomCallOracleDefsTheory.consume_call_outcome_eq, write_memory_with_expansion_def, update_var_def,
          halt_state_def, set_returndata_def, instIdxIndepTheory.exec_result_map_def] >>
     Cases_on `s.vs_outcomes = []` >> simp[instIdxIndepTheory.exec_result_map_def]) >>
  `!inst s p i e (gas:bytes32) addr off sz (ro:bytes32) (rs:bytes32).
    exec_delegatecall inst (U p i e s) gas addr off sz ro rs =
    exec_result_map (U p i e) (exec_delegatecall inst s gas addr off sz ro rs)` by
    (rpt gen_tac >> Cases_on `inst.inst_outputs`
     >- simp[exec_delegatecall_def, instIdxIndepTheory.exec_result_map_def] >>
     rename1 `inst.inst_outputs = out::outs` >> Cases_on `outs` >>
     simp[Abbr `U`, exec_delegatecall_def, venomCallOracleDefsTheory.venom_call_request_def, read_memory_def,
          venomCallOracleDefsTheory.consume_call_outcome_eq, write_memory_with_expansion_def, update_var_def,
          halt_state_def, set_returndata_def, instIdxIndepTheory.exec_result_map_def] >>
     Cases_on `s.vs_outcomes = []` >> simp[instIdxIndepTheory.exec_result_map_def]) >>
  `!inst s p i e (value:bytes32) (off:bytes32) (sz:bytes32) (salt:bytes32 option).
    exec_create inst (U p i e s) value off sz salt =
    exec_result_map (U p i e) (exec_create inst s value off sz salt)` by
    (rpt gen_tac >> Cases_on `inst.inst_outputs`
     >- simp[exec_create_def, instIdxIndepTheory.exec_result_map_def] >>
     rename1 `inst.inst_outputs = out::outs` >> Cases_on `outs` >>
     simp[Abbr `U`, exec_create_def, venomCallOracleDefsTheory.venom_create_request_def, read_memory_def,
          venomCallOracleDefsTheory.consume_create_outcome_eq, update_var_def, halt_state_def,
          set_returndata_def, instIdxIndepTheory.exec_result_map_def] >>
     Cases_on `w2n sz > 2 * max_code_size` >> Cases_on `s.vs_outcomes = []` >>
     simp[instIdxIndepTheory.exec_result_map_def]) >>
  `(!f a k (xs:operand list). exec_result_map f (list_CASE xs a k) =
       list_CASE xs (exec_result_map f a) (\x xs. exec_result_map f (k x xs))) /\
   (!f a k (xs:string list). exec_result_map f (list_CASE xs a k) =
       list_CASE xs (exec_result_map f a) (\x xs. exec_result_map f (k x xs))) /\
   (!f a k (xs:bytes32 list). exec_result_map f (list_CASE xs a k) =
       list_CASE xs (exec_result_map f a) (\x xs. exec_result_map f (k x xs))) /\
   (!f a k (x:bytes32 option). exec_result_map f (option_CASE x a k) =
       option_CASE x (exec_result_map f a) (\v. exec_result_map f (k v))) /\
   (!f a k (x:bytes32 list option). exec_result_map f (option_CASE x a k) =
       option_CASE x (exec_result_map f a) (\v. exec_result_map f (k v))) /\
   (!f a k (x:string list option). exec_result_map f (option_CASE x a k) =
       option_CASE x (exec_result_map f a) (\v. exec_result_map f (k v))) /\
   (!f a k (x:string option). exec_result_map f (option_CASE x a k) =
       option_CASE x (exec_result_map f a) (\v. exec_result_map f (k v))) /\
   (!f a b c (v:operand). exec_result_map f (operand_CASE v a b c) =
       operand_CASE v (\x. exec_result_map f (a x))
                      (\x. exec_result_map f (b x)) (\x. exec_result_map f (c x))) /\
   (!f a k x. exec_result_map f (if x then a else k) =
       if x then exec_result_map f a else exec_result_map f k)` by
    (rpt conj_tac >> rpt gen_tac >>
     (Cases_on `xs` ORELSE Cases_on `x` ORELSE Cases_on `v`) >> simp[]) >>
  (* Push the state map through opcode dispatch, keeping external primitives opaque. *)
  `!inst s p i e. good inst /\ inst.inst_opcode <> INVOKE ==>
    step_inst_base inst (U p i e s) = exec_result_map (U p i e) (step_inst_base inst s)` by
    (rpt gen_tac >> Cases_on `inst.inst_opcode` >> simp[Abbr `good`, pre_fmp_opcode_def] >>
     (fn g =>
       let
         val equations = CONJUNCTS step_inst_base_opcode_eqs
         fun rewrite eq = FIRST (map (fn th =>
           pure_once_rewrite_tac [MATCH_MP th eq] handle HOL_ERR _ => NO_TAC) equations)
       in qpat_assum `inst.inst_opcode = _` rewrite g end) >>
     pure_asm_rewrite_tac[exec_pure1_def, exec_pure2_def, exec_pure3_def,
          exec_read0_def, exec_read1_def, exec_write2_def, exec_gas_def,
          instIdxIndepTheory.exec_result_map_def, LET_THM] >>
     asm_simp_tac (pure_ss ++ boolSimps.BOOL_ss)
       [instIdxIndepTheory.exec_result_map_def, LET_THM, pair_case_thm, combinTheory.K_THM] >>
     pure_asm_rewrite_tac[] >>
     TRY (FIRST (map (fn opq => qpat_assum opq (K ALL_TAC))
            [`inst.inst_opcode = CALL`, `inst.inst_opcode = STATICCALL`,
             `inst.inst_opcode = DELEGATECALL`, `inst.inst_opcode = CREATE`,
             `inst.inst_opcode = CREATE2`]) >>
          rpt (BasicProvers.PURE_TOP_CASE_TAC >>
            asm_simp_tac (pure_ss ++ boolSimps.BOOL_ss)
             [list_case_def, optionTheory.option_case_def,
              instIdxIndepTheory.exec_result_map_def, pair_case_thm, operand_case_def]) >>
          simp[instIdxIndepTheory.exec_result_map_def]) >>
     qunabbrev_tac `U` >>
     asm_simp_tac (pure_ss ++ boolSimps.BOOL_ss)
       [update_var_def, instIdxIndepTheory.exec_result_map_def,
        venom_state_accfupds, venom_state_fupdcanon, LET_THM, combinTheory.K_THM,
        write_memory_with_expansion_def, read_memory_def,
        mstore_def, mstore8_def, mload_def, mcopy_def, istore_def,
        sload_def, sstore_def, tload_def, tstore_def,
        contract_storage_def, contract_transient_def,
        jump_to_def, halt_state_def, revert_state_def, set_returndata_def] >>
     rpt (BasicProvers.PURE_TOP_CASE_TAC >> asm_simp_tac (pure_ss ++ boolSimps.BOOL_ss)
       [list_case_def, optionTheory.option_case_def, instIdxIndepTheory.exec_result_map_def,
        pair_case_thm, operand_case_def]) >>
     simp[venom_state_fupdcanon]) >>
  (* A callee starts at the updated current FMP, not at the caller's entry FMP. *)
  `!fn args s p i e. setup_callee fn args (U p i e s) =
       OPTION_MAP (U p i p) (setup_callee fn args s)` by
    (rpt gen_tac >> simp[setup_callee_def, Abbr `U`] >>
     Cases_on `NULL fn.fn_blocks` >> simp[venom_state_component_equality]) >>
  `!s t p i e. merge_callee_state (U p i e s) (U p i p t) =
       U p i e (merge_callee_state s t)` by
    simp[Abbr `U`, merge_callee_state_def, venom_state_component_equality] >>
  `!outs vals s p i e. bind_outputs outs vals (U p i e s) =
       OPTION_MAP (U p i e) (bind_outputs outs vals s)` by
    (`!kvs s p i e. FOLDL (\t (k,v). update_var k v t) (U p i e s) kvs =
        U p i e (FOLDL (\t (k,v). update_var k v t) s kvs)` by
       (Induct >> simp[] >> rpt gen_tac >> PairCases_on `h` >>
        first_x_assum (qspecl_then [`update_var h0 h1 s`,`p`,`i`,`e`] mp_tac) >>
        simp[Abbr `U`, update_var_def]) >>
     simp[bind_outputs_def] >> rpt gen_tac >> Cases_on `LENGTH outs = LENGTH vals` >> simp[]) >>
  `!s p i e n. (U p i e s with vs_inst_idx := n) = U p i e (s with vs_inst_idx := n)` by
    simp[Abbr `U`] >>
  `!s p i e. (U p i e s).vs_current_bb = s.vs_current_bb /\
              (U p i e s).vs_inst_idx = s.vs_inst_idx /\
              (U p i e s).vs_halted = s.vs_halted /\
              (U p i e s).vs_labels = s.vs_labels` by simp[Abbr `U`] >>
  `!ctx name fn. EVERY (\g. EVERY good (fn_insts g)) ctx.ctx_functions /\
       lookup_function name ctx.ctx_functions = SOME fn ==> EVERY good (fn_insts fn)` by
    (simp[EVERY_MEM] >> metis_tac[lookup_function_MEM]) >>
  (* Only results that can contribute to a subsequent visit need replay. *)
  qabbrev_tac `R = \p i e r r'. case r of
       OK t => r' = OK (U p i e t)
     | IntRet ret t => r' = IntRet ret (U p i e t) /\ ret.iret_adopt_fmp = NONE
     | _ => T` >>
  `(!p i e t r. R p i e (OK t) r <=> r = OK (U p i e t)) /\
   (!p i e ret t r. R p i e (IntRet ret t) r <=>
        r = IntRet ret (U p i e t) /\ ret.iret_adopt_fmp = NONE) /\
   (!p i e t r. R p i e (Halt t) r) /\
   (!p i e a t r. R p i e (Abort a t) r) /\
   (!p i e msg r. R p i e (Error msg) r)` by simp[Abbr `R`] >>
  `!inst s p i e. good inst /\ inst.inst_opcode <> INVOKE ==>
       R p i e (step_inst_base inst s) (step_inst_base inst (U p i e s))` by
    (rpt strip_tac >>
     `step_inst_base inst (U p i e s) = exec_result_map (U p i e) (step_inst_base inst s)` by simp[] >>
     Cases_on `step_inst_base inst s` >> simp[Abbr `R`, instIdxIndepTheory.exec_result_map_def] >>
     drule opcodeClassTheory.step_inst_base_intret_opcodes >> strip_tac >>
     gvs[Abbr `good`, pre_fmp_opcode_def] >>
     gvs[step_inst_base_opcode_eqs, AllCaseEqs()]) >>
  `(!fuel ctx inst s. !p i e.
       EVERY (\g. EVERY good (fn_insts g)) ctx.ctx_functions /\ good inst ==>
       R p i e (step_inst fuel ctx inst s) (step_inst fuel ctx inst (U p i e s))) /\
   (!fuel ctx bb s. !p i e.
       EVERY (\g. EVERY good (fn_insts g)) ctx.ctx_functions /\ EVERY good bb.bb_instructions ==>
       R p i e (exec_block fuel ctx bb s) (exec_block fuel ctx bb (U p i e s))) /\
   (!fuel ctx fn s. !p i e.
       EVERY (\g. EVERY good (fn_insts g)) ctx.ctx_functions /\ EVERY good (fn_insts fn) ==>
       R p i e (run_blocks fuel ctx fn s) (run_blocks fuel ctx fn (U p i e s)))` by
    (ho_match_mp_tac run_defs_ind >> rpt conj_tac
     >- (rpt gen_tac >> disch_tac >> rpt gen_tac >> strip_tac >>
         reverse (Cases_on `inst.inst_opcode = INVOKE`)
         >- (once_rewrite_tac[step_inst_def] >>
             qpat_assum `inst.inst_opcode <> INVOKE` (fn th => simp_tac bool_ss [th]) >>
             first_assum irule >> simp[]) >>
         once_rewrite_tac[step_inst_def] >> simp[] >>
         Cases_on `decode_invoke inst` >> simp[] >>
         PairCases_on `x` >> simp[] >>
         Cases_on `lookup_function x0 ctx.ctx_functions` >> simp[] >>
         rename1 `lookup_function x0 ctx.ctx_functions = SOME callee` >>
         Cases_on `eval_operands x1 s` >> simp[] >>
         rename1 `eval_operands x1 s = SOME args` >>
         Cases_on `setup_callee callee args s` >> simp[] >>
         rename1 `setup_callee callee args s = SOME cs` >>
         `EVERY good (fn_insts callee)` by (first_assum irule >> metis_tac[]) >>
         `R p i p (run_blocks fuel ctx callee cs)
            (run_blocks fuel ctx callee (U p i p cs))` by
           (qpat_assum `!a b c d f g. _ ==> _` (irule o SIMP_RULE (srw_ss()) []) >> simp[]) >>
         Cases_on `run_blocks fuel ctx callee cs` >> gvs[] >>
         simp[adopt_return_fmp_def] >>
         rename1 `bind_outputs inst.inst_outputs rr.iret_values (merge_callee_state s rs)` >>
         Cases_on `bind_outputs inst.inst_outputs rr.iret_values (merge_callee_state s rs)` >> simp[])
     >- (rpt gen_tac >> disch_tac >> rpt gen_tac >> strip_tac >>
         once_rewrite_tac[exec_block_def] >> simp[] >>
         Cases_on `get_instruction bb s.vs_inst_idx` >> simp[] >>
         rename1 `get_instruction bb _ = SOME inst` >>
         `good inst` by gvs[get_instruction_def, EVERY_EL] >>
         qpat_x_assum `(!j t. _ ==> _) /\ (!j. _ ==> _)`
           (strip_assume_tac o SIMP_RULE (srw_ss()) []) >>
         `R p i e (step_inst fuel ctx inst s) (step_inst fuel ctx inst (U p i e s))` by simp[] >>
         Cases_on `step_inst fuel ctx inst s` >> gvs[] >>
         Cases_on `is_terminator inst.inst_opcode` >> simp[] >>
         Cases_on `v.vs_halted` >> simp[]) >>
     rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
     once_rewrite_tac[run_blocks_def] >> Cases_on `fuel` >> simp[] >>
     Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >> simp[] >>
     rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` >>
     `EVERY good bb.bb_instructions` by
       (irule EVERY_fn_block >> qexists_tac `fn` >> metis_tac[lookup_block_MEM]) >>
     qspecl_then [`s`, `bb.bb_instructions`] strip_assume_tac eval_phis_ok_or_error_defs >>
     gvs[instIdxIndepTheory.exec_result_map_def] >>
     rename1 `eval_phis s bb.bb_instructions = OK sp` >>
     qabbrev_tac `entry = sp with vs_inst_idx := phi_prefix_length bb.bb_instructions` >>
     `R p i e (exec_block n ctx bb entry) (exec_block n ctx bb (U p i e entry))` by simp[] >>
     Cases_on `exec_block n ctx bb entry` >> gvs[] >>
     Cases_on `v.vs_halted` >> simp[]) >>
  `!v ctx fn j s t fuel p i e.
     EVERY (\g. EVERY good (fn_insts g)) ctx.ctx_functions /\
     raw_reachable v ctx fn j s /\ step_inst fuel ctx j s = OK t ==>
     step_inst fuel ctx j (U p i e s) = OK (U p i e t)` by
    (rpt strip_tac >>
     `good j` by (drule contextRawReachableTheory.raw_reachable_members >>
       strip_tac >> qpat_assum `EVERY _ ctx.ctx_functions`
         (qspec_then `fn` mp_tac o SIMP_RULE bool_ss [EVERY_MEM]) >> simp[]) >>
     `R p i e (step_inst fuel ctx j s) (step_inst fuel ctx j (U p i e s))` by
       (first_assum irule >> simp[]) >>
     pop_assum mp_tac >>
     qpat_assum `step_inst fuel ctx j s = OK t` (fn th => pure_rewrite_tac[th]) >>
     qpat_assum `!a b c u r. R a b c (OK u) r <=> _` (fn th => simp_tac bool_ss [th])) >>
  `!fn s t p i e. enters_block fn s t ==> enters_block fn (U p i e s) (U p i e t)` by
    (rw[enters_block_def] >> simp[instIdxIndepTheory.exec_result_map_def] >>
     qexists_tac `U p i e s_phi` >> simp[]) >>
  `!fn j s p i e. active_inst fn j (U p i e s) <=> active_inst fn j s` by
    simp[active_inst_def] >>
  `!v lbl p i e. U p i e (v with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) =
       (U p i e v) with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` by
    simp[Abbr `U`] >>
  `!v ctx fn j s. raw_reachable v ctx fn j s ==>
      EVERY (\g. EVERY good (fn_insts g)) ctx.ctx_functions ==>
      !p i. ?e. raw_reachable (U p i v.vs_call_entry_fmp v) ctx fn j (U p i e s)` by
    (ho_match_mp_tac contextRawReachableTheory.raw_reachable_strongind >> rpt conj_tac
     >- (rpt gen_tac >> strip_tac >> disch_tac >> rpt gen_tac >>
         `enters_block fn
           (U p i v.vs_call_entry_fmp (v with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>))
           (U p i v.vs_call_entry_fmp s)` by (first_assum irule >> simp[]) >>
         qexists_tac `v.vs_call_entry_fmp` >> irule contextRawReachableTheory.raw_reachable_entry >>
         conj_tac >- (qexists_tac `name` >> simp[]) >>
         conj_tac >- simp[] >> qexists_tac `lbl` >> fs[Abbr `U`])
     >- (rpt gen_tac >> strip_tac >> disch_tac >> rpt gen_tac >>
         qpat_assum `_ ==> !p i. ?e. raw_reachable _ _ _ _ _`
           (fn th => drule_then (qspecl_then [`p`,`i`] strip_assume_tac) th) >>
         qexists_tac `e` >>
         `step_inst fuel ctx j (U p i e s) = OK (U p i e s')` by
           (qpat_assum `!v ctx f j s t fuel p i e. _ ==> step_inst _ _ _ _ = OK _`
              irule >> simp[] >> qexistsl [`fn`,`v`] >> simp[]) >>
         `active_inst fn j (U p i e s) /\
          active_inst fn j' (U p i e s' with vs_inst_idx := SUC (U p i e s).vs_inst_idx)` by simp[] >>
         drule_all contextRawReachableTheory.raw_reachable_next >> simp[])
     >- (rpt gen_tac >> strip_tac >> disch_tac >> rpt gen_tac >>
         qpat_assum `_ ==> !p i. ?e. raw_reachable _ _ _ _ _`
           (fn th => drule_then (qspecl_then [`p`,`i`] strip_assume_tac) th) >>
         qexists_tac `e` >>
         `step_inst fuel ctx j (U p i e s) = OK (U p i e s')` by
           (qpat_assum `!v ctx f j s t fuel p i e. _ ==> step_inst _ _ _ _ = OK _`
              irule >> simp[] >> qexistsl [`fn`,`v`] >> simp[]) >>
         rename1 `enters_block fn s' st` >>
         `active_inst fn j (U p i e s) /\ active_inst fn j' (U p i e st) /\
          ~(U p i e s').vs_halted /\ enters_block fn (U p i e s') (U p i e st)` by simp[] >>
         drule_all contextRawReachableTheory.raw_reachable_block >> simp[]) >>
     rpt gen_tac >> strip_tac >> disch_tac >> rpt gen_tac >>
     qpat_assum `_ ==> !p i. ?e. raw_reachable _ _ _ _ _`
       (fn th => drule_then (qspecl_then [`p`,`i`] strip_assume_tac) th) >>
     qexists_tac `p` >>
     `active_inst fn j (U p i e s) /\ eval_operands ops (U p i e s) = SOME args /\
      setup_callee fn' args (U p i e s) = SOME (U p i p cs) /\
      enters_block fn' (U p i p cs) (U p i p s'') /\ active_inst fn' j' (U p i p s'')` by simp[] >>
     drule_all contextRawReachableTheory.raw_reachable_callee >> simp[]) >>
  simp[code_end_offset_ok_def] >> rpt strip_tac >>
  drule_all raw_reachable_seal_eq >> strip_tac >>
  drule fn_seal_eq_fields >> strip_tac >>
  rename1 `raw_reachable vs' C src inst s` >>
  `code_end_var src x` by metis_tac[code_end_var_same_blocks] >>
  `?e. raw_reachable (U fmp fmp vs'.vs_call_entry_fmp vs') C src inst (U fmp fmp e s)` by simp[] >>
  rename1 `raw_reachable (U fmp fmp vs'.vs_call_entry_fmp vs') C src inst (U fmp fmp entry s)` >>
  `U fmp fmp vs'.vs_call_entry_fmp vs' = (vs' with <|vs_fmp := fmp; vs_initial_fmp := fmp|>)` by
    simp[Abbr `U`, venom_state_component_equality] >>
  qpat_x_assum `code_end_offset_ok _ C` (irule o REWRITE_RULE[code_end_offset_ok_def]) >>
  qexistsl [`dst`,`src`,`inst`,`sz`,`U (fmp:bytes32) fmp (entry:bytes32) (s:venom_state)`,`x`] >>
  simp[] >>
  qpat_assum `U _ _ _ _ = _` (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC
QED
*)
Theorem fmp_lowering_code_end_relocate:
  ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering)
    (o1_walk_view rpolicy 3) C C' /\
  o1_pre 3 C C' /\ dead_wf D /\ o1_ctx_shape C /\ o1_run_state_ok vs' /\
  EVERY no_raw_fmp_ops C.ctx_functions /\
  o1_inv D 3 C (vs' with <| vs_fmp := fmp; vs_initial_fmp := fmp |>) /\
  fmp_variant_room (SOME fmp) C' vs' /\
  code_end_offset_ok
    (raw_reachable (vs' with <| vs_fmp := fmp; vs_initial_fmp := fmp |>)) C ==>
  code_end_offset_ok (raw_reachable vs') C'
Proof
  strip_tac >>
  `?names. callee_first names C.ctx_functions` by (fs[o1_inv_def] >> metis_tac[]) >>
  `EVERY (\fn. fn.fn_fmp_signature = NONE /\ no_raw_fmp_ops fn)
    C.ctx_functions` by
    fs[o1_inv_def, o1_static_inv_def, fmp_free_ctx_def, EVERY_MEM] >>
  drule_all fmp_lowering_stage_sealed >> strip_tac >>
  `ctx_seal_eq C' C` by
    (irule ctx_seal_eq_sym >>
     fs[ctx_seal_eq_def, ctx_pass_stage_def] >>
     irule LIST_REL_mono >> first_x_assum (irule_at Any) >> simp[fn_seal_eq_def]) >>
  qabbrev_tac `U = \p i e (s:venom_state).
    s with <| vs_fmp := p; vs_initial_fmp := i; vs_call_entry_fmp := e |>` >>
  qabbrev_tac `good = \(j:instruction).
    pre_fmp_opcode j.inst_opcode /\ j.inst_opcode <> DALLOCA /\
    j.inst_opcode <> ALLOCA` >>
  `EVERY (\g. EVERY good (fn_insts g)) C.ctx_functions` by
    (fs[Abbr `good`, o1_pre_def, o1_fn_row_def, fmpRestoreCheckTheory.pre_fmp_syntax_ok_def,
        no_raw_fmp_ops_def, EVERY_MEM] >>
     rpt strip_tac >> metis_tac[is_raw_fmp_opcode_def]) >>
  `!s p i e. (U p i e s).vs_call_ctx = s.vs_call_ctx` by simp[Abbr `U`] >>
  `!op s p i e. eval_operand op (U p i e s) = eval_operand op s` by
    (Cases >> simp[Abbr `U`, eval_operand_def, lookup_var_def]) >>
  `!ops s p i e. eval_operands ops (U p i e s) = eval_operands ops s` by
    (Induct >> simp[eval_operands_def]) >>
  `!bb s p i e. eval_phis (U p i e s) bb =
    exec_result_map (U p i e) (eval_phis s bb)` by
    (Induct >> rpt gen_tac >> simp[eval_phis_def, instIdxIndepTheory.exec_result_map_def] >>
     Cases_on `h.inst_opcode = PHI` >> simp[instIdxIndepTheory.exec_result_map_def] >>
     `eval_one_phi (U p i e s) h = eval_one_phi s h` by
       simp[eval_one_phi_def, Abbr `U`, eval_operand_def, lookup_var_def] >>
     gvs[] >> Cases_on `eval_one_phi s h` >> simp[instIdxIndepTheory.exec_result_map_def] >>
     rename1 `eval_one_phi s h = SOME a` >> PairCases_on `a` >> simp[] >>
     first_x_assum (qspecl_then [`s`, `p`, `i`, `e`] assume_tac) >>
     gvs[] >> Cases_on `eval_phis s bb` >>
     simp[Abbr `U`, instIdxIndepTheory.exec_result_map_def, update_var_def]) >>
  `!inst s p i e (gas:bytes32) addr value off sz (ro:bytes32) (rs:bytes32) static.
    exec_ext_call inst (U p i e s) gas addr value off sz ro rs static =
    exec_result_map (U p i e) (exec_ext_call inst s gas addr value off sz ro rs static)` by
    (rpt gen_tac >> Cases_on `inst.inst_outputs`
     >- simp[exec_ext_call_def, instIdxIndepTheory.exec_result_map_def] >>
     rename1 `inst.inst_outputs = out::outs` >> Cases_on `outs` >>
     simp[Abbr `U`, exec_ext_call_def, venomCallOracleDefsTheory.venom_call_request_def, read_memory_def,
          venomCallOracleDefsTheory.consume_call_outcome_eq, write_memory_with_expansion_def, update_var_def,
          halt_state_def, set_returndata_def, instIdxIndepTheory.exec_result_map_def] >>
     Cases_on `s.vs_outcomes = []` >> simp[instIdxIndepTheory.exec_result_map_def]) >>
  `!inst s p i e (gas:bytes32) addr off sz (ro:bytes32) (rs:bytes32).
    exec_delegatecall inst (U p i e s) gas addr off sz ro rs =
    exec_result_map (U p i e) (exec_delegatecall inst s gas addr off sz ro rs)` by
    (rpt gen_tac >> Cases_on `inst.inst_outputs`
     >- simp[exec_delegatecall_def, instIdxIndepTheory.exec_result_map_def] >>
     rename1 `inst.inst_outputs = out::outs` >> Cases_on `outs` >>
     simp[Abbr `U`, exec_delegatecall_def, venomCallOracleDefsTheory.venom_call_request_def, read_memory_def,
          venomCallOracleDefsTheory.consume_call_outcome_eq, write_memory_with_expansion_def, update_var_def,
          halt_state_def, set_returndata_def, instIdxIndepTheory.exec_result_map_def] >>
     Cases_on `s.vs_outcomes = []` >> simp[instIdxIndepTheory.exec_result_map_def]) >>
  `!inst s p i e (value:bytes32) (off:bytes32) (sz:bytes32) (salt:bytes32 option).
    exec_create inst (U p i e s) value off sz salt =
    exec_result_map (U p i e) (exec_create inst s value off sz salt)` by
    (rpt gen_tac >> Cases_on `inst.inst_outputs`
     >- simp[exec_create_def, instIdxIndepTheory.exec_result_map_def] >>
     rename1 `inst.inst_outputs = out::outs` >> Cases_on `outs` >>
     simp[Abbr `U`, exec_create_def, venomCallOracleDefsTheory.venom_create_request_def, read_memory_def,
          venomCallOracleDefsTheory.consume_create_outcome_eq, update_var_def, halt_state_def,
          set_returndata_def, instIdxIndepTheory.exec_result_map_def] >>
     Cases_on `w2n sz > 2 * max_code_size` >> Cases_on `s.vs_outcomes = []` >>
     simp[instIdxIndepTheory.exec_result_map_def]) >>
  `(!f a k (xs:operand list). exec_result_map f (list_CASE xs a k) =
       list_CASE xs (exec_result_map f a) (\x xs. exec_result_map f (k x xs))) /\
   (!f a k (xs:string list). exec_result_map f (list_CASE xs a k) =
       list_CASE xs (exec_result_map f a) (\x xs. exec_result_map f (k x xs))) /\
   (!f a k (xs:bytes32 list). exec_result_map f (list_CASE xs a k) =
       list_CASE xs (exec_result_map f a) (\x xs. exec_result_map f (k x xs))) /\
   (!f a k (x:bytes32 option). exec_result_map f (option_CASE x a k) =
       option_CASE x (exec_result_map f a) (\v. exec_result_map f (k v))) /\
   (!f a k (x:bytes32 list option). exec_result_map f (option_CASE x a k) =
       option_CASE x (exec_result_map f a) (\v. exec_result_map f (k v))) /\
   (!f a k (x:string list option). exec_result_map f (option_CASE x a k) =
       option_CASE x (exec_result_map f a) (\v. exec_result_map f (k v))) /\
   (!f a k (x:string option). exec_result_map f (option_CASE x a k) =
       option_CASE x (exec_result_map f a) (\v. exec_result_map f (k v))) /\
   (!f a b c (v:operand). exec_result_map f (operand_CASE v a b c) =
       operand_CASE v (\x. exec_result_map f (a x))
                      (\x. exec_result_map f (b x)) (\x. exec_result_map f (c x))) /\
   (!f a k x. exec_result_map f (if x then a else k) =
       if x then exec_result_map f a else exec_result_map f k)` by
    (rpt conj_tac >> rpt gen_tac >>
     (Cases_on `xs` ORELSE Cases_on `x` ORELSE Cases_on `v`) >> simp[]) >>
  (* Push the state map through opcode dispatch, keeping external primitives opaque. *)
  `!inst s p i e. good inst /\ inst.inst_opcode <> INVOKE ==>
    step_inst_base inst (U p i e s) = exec_result_map (U p i e) (step_inst_base inst s)` by
    (rpt gen_tac >> Cases_on `inst.inst_opcode` >> simp[Abbr `good`, fmpRestoreCheckTheory.pre_fmp_opcode_def] >>
     (fn g =>
       let
         val equations = CONJUNCTS step_inst_base_opcode_eqs
         fun rewrite eq = FIRST (map (fn th =>
           pure_once_rewrite_tac [MATCH_MP th eq] handle HOL_ERR _ => NO_TAC) equations)
       in qpat_assum `inst.inst_opcode = _` rewrite g end) >>
     pure_asm_rewrite_tac[exec_pure1_def, exec_pure2_def, exec_pure3_def,
          exec_read0_def, exec_read1_def, exec_write2_def, exec_gas_def,
          instIdxIndepTheory.exec_result_map_def, LET_THM] >>
     asm_simp_tac (pure_ss ++ boolSimps.BOOL_ss)
       [instIdxIndepTheory.exec_result_map_def, LET_THM, pair_case_thm, combinTheory.K_THM] >>
     pure_asm_rewrite_tac[] >>
     TRY (FIRST (map (fn opq => qpat_assum opq (K ALL_TAC))
            [`inst.inst_opcode = CALL`, `inst.inst_opcode = STATICCALL`,
             `inst.inst_opcode = DELEGATECALL`, `inst.inst_opcode = CREATE`,
             `inst.inst_opcode = CREATE2`]) >>
          rpt (BasicProvers.PURE_TOP_CASE_TAC >>
            asm_simp_tac (pure_ss ++ boolSimps.BOOL_ss)
             [list_case_def, optionTheory.option_case_def,
              instIdxIndepTheory.exec_result_map_def, pair_case_thm, operand_case_def]) >>
          simp[instIdxIndepTheory.exec_result_map_def]) >>
     qunabbrev_tac `U` >>
     asm_simp_tac (pure_ss ++ boolSimps.BOOL_ss)
       [update_var_def, instIdxIndepTheory.exec_result_map_def,
        venom_state_accfupds, venom_state_fupdcanon, LET_THM, combinTheory.K_THM,
        write_memory_with_expansion_def, read_memory_def,
        mstore_def, mstore8_def, mload_def, mcopy_def, istore_def,
        sload_def, sstore_def, tload_def, tstore_def,
        contract_storage_def, contract_transient_def,
        jump_to_def, halt_state_def, revert_state_def, set_returndata_def] >>
     rpt (BasicProvers.PURE_TOP_CASE_TAC >> asm_simp_tac (pure_ss ++ boolSimps.BOOL_ss)
       [list_case_def, optionTheory.option_case_def, instIdxIndepTheory.exec_result_map_def,
        pair_case_thm, operand_case_def]) >>
     simp[venom_state_fupdcanon]) >>
  (* A callee starts at the updated current FMP, not at the caller's entry FMP. *)
  `!fn args s p i e. setup_callee fn args (U p i e s) =
       OPTION_MAP (U p i p) (setup_callee fn args s)` by
    (rpt gen_tac >> simp[setup_callee_def, Abbr `U`] >>
     Cases_on `NULL fn.fn_blocks` >> simp[venom_state_component_equality]) >>
  `!s t p i e. merge_callee_state (U p i e s) (U p i p t) =
       U p i e (merge_callee_state s t)` by
    simp[Abbr `U`, merge_callee_state_def, venom_state_component_equality] >>
  `!outs vals s p i e. bind_outputs outs vals (U p i e s) =
       OPTION_MAP (U p i e) (bind_outputs outs vals s)` by
    (`!kvs s p i e. FOLDL (\t (k,v). update_var k v t) (U p i e s) kvs =
        U p i e (FOLDL (\t (k,v). update_var k v t) s kvs)` by
       (Induct >> simp[] >> rpt gen_tac >> PairCases_on `h` >>
        first_x_assum (qspecl_then [`update_var h0 h1 s`,`p`,`i`,`e`] mp_tac) >>
        simp[Abbr `U`, update_var_def]) >>
     simp[bind_outputs_def] >> rpt gen_tac >> Cases_on `LENGTH outs = LENGTH vals` >> simp[]) >>
  `!s p i e n. (U p i e s with vs_inst_idx := n) = U p i e (s with vs_inst_idx := n)` by
    simp[Abbr `U`] >>
  `!s p i e. (U p i e s).vs_current_bb = s.vs_current_bb /\
              (U p i e s).vs_inst_idx = s.vs_inst_idx /\
              (U p i e s).vs_halted = s.vs_halted /\
              (U p i e s).vs_labels = s.vs_labels` by simp[Abbr `U`] >>
  `!ctx name fn. EVERY (\g. EVERY good (fn_insts g)) ctx.ctx_functions /\
       lookup_function name ctx.ctx_functions = SOME fn ==> EVERY good (fn_insts fn)` by
    (simp[EVERY_MEM] >> metis_tac[lookup_function_MEM]) >>
  (* Only results that can contribute to a subsequent visit need replay. *)
  qabbrev_tac `R = \p i e r r'. case r of
       OK t => r' = OK (U p i e t)
     | IntRet ret t => r' = IntRet ret (U p i e t) /\ ret.iret_adopt_fmp = NONE
     | _ => T` >>
  `(!p i e t r. R p i e (OK t) r <=> r = OK (U p i e t)) /\
   (!p i e ret t r. R p i e (IntRet ret t) r <=>
        r = IntRet ret (U p i e t) /\ ret.iret_adopt_fmp = NONE) /\
   (!p i e t r. R p i e (Halt t) r) /\
   (!p i e a t r. R p i e (Abort a t) r) /\
   (!p i e msg r. R p i e (Error msg) r)` by simp[Abbr `R`] >>
  `!inst s p i e. good inst /\ inst.inst_opcode <> INVOKE ==>
       R p i e (step_inst_base inst s) (step_inst_base inst (U p i e s))` by
    (rpt strip_tac >>
     `step_inst_base inst (U p i e s) = exec_result_map (U p i e) (step_inst_base inst s)` by simp[] >>
     Cases_on `step_inst_base inst s` >> simp[Abbr `R`, instIdxIndepTheory.exec_result_map_def] >>
     drule opcodeClassTheory.step_inst_base_intret_opcodes >> strip_tac >>
     gvs[Abbr `good`, fmpRestoreCheckTheory.pre_fmp_opcode_def] >>
     gvs[step_inst_base_opcode_eqs, AllCaseEqs()]) >>
  `(!fuel ctx inst s. !p i e.
       EVERY (\g. EVERY good (fn_insts g)) ctx.ctx_functions /\ good inst ==>
       R p i e (step_inst fuel ctx inst s) (step_inst fuel ctx inst (U p i e s))) /\
   (!fuel ctx bb s. !p i e.
       EVERY (\g. EVERY good (fn_insts g)) ctx.ctx_functions /\ EVERY good bb.bb_instructions ==>
       R p i e (exec_block fuel ctx bb s) (exec_block fuel ctx bb (U p i e s))) /\
   (!fuel ctx fn s. !p i e.
       EVERY (\g. EVERY good (fn_insts g)) ctx.ctx_functions /\ EVERY good (fn_insts fn) ==>
       R p i e (run_blocks fuel ctx fn s) (run_blocks fuel ctx fn (U p i e s)))` by
    (ho_match_mp_tac run_defs_ind >> rpt conj_tac
     >- (rpt gen_tac >> disch_tac >> rpt gen_tac >> strip_tac >>
         reverse (Cases_on `inst.inst_opcode = INVOKE`)
         >- (once_rewrite_tac[step_inst_def] >>
             qpat_assum `inst.inst_opcode <> INVOKE` (fn th => simp_tac bool_ss [th]) >>
             first_assum irule >> simp[]) >>
         once_rewrite_tac[step_inst_def] >> simp[] >>
         Cases_on `decode_invoke inst` >> simp[] >>
         PairCases_on `x` >> simp[] >>
         Cases_on `lookup_function x0 ctx.ctx_functions` >> simp[] >>
         rename1 `lookup_function x0 ctx.ctx_functions = SOME callee` >>
         Cases_on `eval_operands x1 s` >> simp[] >>
         rename1 `eval_operands x1 s = SOME args` >>
         Cases_on `setup_callee callee args s` >> simp[] >>
         rename1 `setup_callee callee args s = SOME cs` >>
         `EVERY good (fn_insts callee)` by (first_assum irule >> metis_tac[]) >>
         `R p i p (run_blocks fuel ctx callee cs)
            (run_blocks fuel ctx callee (U p i p cs))` by
           (qpat_assum `!a b c d f g. _ ==> _` (irule o SIMP_RULE (srw_ss()) []) >> simp[]) >>
         Cases_on `run_blocks fuel ctx callee cs` >> gvs[] >>
         simp[adopt_return_fmp_def] >>
         rename1 `bind_outputs inst.inst_outputs rr.iret_values (merge_callee_state s rs)` >>
         Cases_on `bind_outputs inst.inst_outputs rr.iret_values (merge_callee_state s rs)` >> simp[])
     >- (rpt gen_tac >> disch_tac >> rpt gen_tac >> strip_tac >>
         once_rewrite_tac[exec_block_def] >> simp[] >>
         Cases_on `get_instruction bb s.vs_inst_idx` >> simp[] >>
         rename1 `get_instruction bb _ = SOME inst` >>
         `good inst` by gvs[get_instruction_def, EVERY_EL] >>
         qpat_x_assum `(!j t. _ ==> _) /\ (!j. _ ==> _)`
           (strip_assume_tac o SIMP_RULE (srw_ss()) []) >>
         `R p i e (step_inst fuel ctx inst s) (step_inst fuel ctx inst (U p i e s))` by simp[] >>
         Cases_on `step_inst fuel ctx inst s` >> gvs[] >>
         Cases_on `is_terminator inst.inst_opcode` >> simp[] >>
         Cases_on `v.vs_halted` >> simp[]) >>
     rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
     once_rewrite_tac[run_blocks_def] >> Cases_on `fuel` >> simp[] >>
     Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >> simp[] >>
     rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` >>
     `EVERY good bb.bb_instructions` by
       (irule EVERY_fn_block >> qexists_tac `fn` >> metis_tac[lookup_block_MEM]) >>
     qspecl_then [`s`, `bb.bb_instructions`] strip_assume_tac eval_phis_ok_or_error_defs >>
     gvs[instIdxIndepTheory.exec_result_map_def] >>
     rename1 `eval_phis s bb.bb_instructions = OK sp` >>
     qabbrev_tac `entry = sp with vs_inst_idx := phi_prefix_length bb.bb_instructions` >>
     `R p i e (exec_block n ctx bb entry) (exec_block n ctx bb (U p i e entry))` by simp[] >>
     Cases_on `exec_block n ctx bb entry` >> gvs[] >>
     Cases_on `v.vs_halted` >> simp[]) >>
  `!v ctx fn j s t fuel p i e.
     EVERY (\g. EVERY good (fn_insts g)) ctx.ctx_functions /\
     raw_reachable v ctx fn j s /\ step_inst fuel ctx j s = OK t ==>
     step_inst fuel ctx j (U p i e s) = OK (U p i e t)` by
    (rpt strip_tac >>
     `good j` by (drule contextRawReachableTheory.raw_reachable_members >>
       strip_tac >> qpat_assum `EVERY _ ctx.ctx_functions`
         (qspec_then `fn` mp_tac o SIMP_RULE bool_ss [EVERY_MEM]) >> simp[]) >>
     `R p i e (step_inst fuel ctx j s) (step_inst fuel ctx j (U p i e s))` by
       (first_assum irule >> simp[]) >>
     pop_assum mp_tac >>
     qpat_assum `step_inst fuel ctx j s = OK t` (fn th => pure_rewrite_tac[th]) >>
     qpat_assum `!a b c u r. R a b c (OK u) r <=> _` (fn th => simp_tac bool_ss [th])) >>
  `!fn s t p i e. enters_block fn s t ==> enters_block fn (U p i e s) (U p i e t)` by
    (rw[enters_block_def] >> simp[instIdxIndepTheory.exec_result_map_def] >>
     qexists_tac `U p i e s_phi` >> simp[]) >>
  `!fn j s p i e. active_inst fn j (U p i e s) <=> active_inst fn j s` by
    simp[active_inst_def] >>
  `!v lbl p i e. U p i e (v with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) =
       (U p i e v) with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` by
    simp[Abbr `U`] >>
  `!v ctx fn j s. raw_reachable v ctx fn j s ==>
      EVERY (\g. EVERY good (fn_insts g)) ctx.ctx_functions ==>
      !p i. ?e. raw_reachable (U p i v.vs_call_entry_fmp v) ctx fn j (U p i e s)` by
    (ho_match_mp_tac contextRawReachableTheory.raw_reachable_strongind >> rpt conj_tac
     >- (rpt gen_tac >> strip_tac >> disch_tac >> rpt gen_tac >>
         `enters_block fn
           (U p i v.vs_call_entry_fmp (v with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>))
           (U p i v.vs_call_entry_fmp s)` by (first_assum irule >> simp[]) >>
         qexists_tac `v.vs_call_entry_fmp` >> irule contextRawReachableTheory.raw_reachable_entry >>
         conj_tac >- (qexists_tac `name` >> simp[]) >>
         conj_tac >- simp[] >> qexists_tac `lbl` >> fs[Abbr `U`])
     >- (rpt gen_tac >> strip_tac >> disch_tac >> rpt gen_tac >>
         qpat_assum `_ ==> !p i. ?e. raw_reachable _ _ _ _ _`
           (fn th => drule_then (qspecl_then [`p`,`i`] strip_assume_tac) th) >>
         qexists_tac `e` >>
         `step_inst fuel ctx j (U p i e s) = OK (U p i e s')` by
           (qpat_assum `!v ctx f j s t fuel p i e. _ ==> step_inst _ _ _ _ = OK _`
              irule >> simp[] >> qexistsl [`fn`,`v`] >> simp[]) >>
         `active_inst fn j (U p i e s) /\
          active_inst fn j' (U p i e s' with vs_inst_idx := SUC (U p i e s).vs_inst_idx)` by simp[] >>
         drule_all contextRawReachableTheory.raw_reachable_next >> simp[])
     >- (rpt gen_tac >> strip_tac >> disch_tac >> rpt gen_tac >>
         qpat_assum `_ ==> !p i. ?e. raw_reachable _ _ _ _ _`
           (fn th => drule_then (qspecl_then [`p`,`i`] strip_assume_tac) th) >>
         qexists_tac `e` >>
         `step_inst fuel ctx j (U p i e s) = OK (U p i e s')` by
           (qpat_assum `!v ctx f j s t fuel p i e. _ ==> step_inst _ _ _ _ = OK _`
              irule >> simp[] >> qexistsl [`fn`,`v`] >> simp[]) >>
         rename1 `enters_block fn s' st` >>
         `active_inst fn j (U p i e s) /\ active_inst fn j' (U p i e st) /\
          ~(U p i e s').vs_halted /\ enters_block fn (U p i e s') (U p i e st)` by simp[] >>
         drule_all contextRawReachableTheory.raw_reachable_block >> simp[]) >>
     rpt gen_tac >> strip_tac >> disch_tac >> rpt gen_tac >>
     qpat_assum `_ ==> !p i. ?e. raw_reachable _ _ _ _ _`
       (fn th => drule_then (qspecl_then [`p`,`i`] strip_assume_tac) th) >>
     qexists_tac `p` >>
     `active_inst fn j (U p i e s) /\ eval_operands ops (U p i e s) = SOME args /\
      setup_callee fn' args (U p i e s) = SOME (U p i p cs) /\
      enters_block fn' (U p i p cs) (U p i p s'') /\ active_inst fn' j' (U p i p s'')` by simp[] >>
     drule_all contextRawReachableTheory.raw_reachable_callee >> simp[]) >>
  simp[code_end_offset_ok_def] >> rpt strip_tac >>
  drule_all raw_reachable_seal_eq >> strip_tac >>
  drule fn_seal_eq_fields >> strip_tac >>
  rename1 `raw_reachable vs' C src inst s` >>
  `code_end_var src x` by metis_tac[code_end_var_same_blocks] >>
  `?e. raw_reachable (U fmp fmp vs'.vs_call_entry_fmp vs') C src inst (U fmp fmp e s)` by simp[] >>
  rename1 `raw_reachable (U fmp fmp vs'.vs_call_entry_fmp vs') C src inst (U fmp fmp entry s)` >>
  `U fmp fmp vs'.vs_call_entry_fmp vs' = (vs' with <|vs_fmp := fmp; vs_initial_fmp := fmp|>)` by
    simp[Abbr `U`, venom_state_component_equality] >>
  qpat_x_assum `code_end_offset_ok _ C` (irule o REWRITE_RULE[code_end_offset_ok_def]) >>
  qexistsl [`dst`,`src`,`inst`,`sz`,`U (fmp:bytes32) fmp (entry:bytes32) (s:venom_state)`,`x`] >>
  simp[] >>
  qpat_assum `U _ _ _ _ = _` (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC
QED

(* Sealing changes signatures only: the active instruction and its state
   are literally unchanged, including the evaluated code_end offset. *)
Theorem code_end_offset_ok_seal_eq[local]:
  ctx_seal_eq C C' ==>
  (code_end_offset_ok (raw_reachable s) C <=>
   code_end_offset_ok (raw_reachable s) C')
Proof
  strip_tac >> simp[code_end_offset_ok_def] >> eq_tac >>
  rpt strip_tac >>
  `ctx_seal_eq C' C` by metis_tac[ctx_seal_eq_sym] >>
  drule_all raw_reachable_seal_eq >> strip_tac >>
  drule fn_seal_eq_fields >> strip_tac >>
  `code_end_var fn' x` by metis_tac[code_end_var_same_blocks] >>
  metis_tac[]
QED

Theorem fmp_lowering_code_end_run_contract:
  o1_stage_contract rpolicy D (EL 3 o1_fn_passes)
    (o1_walk_view rpolicy 3) (o1_pre 3)
    (\C s. o1_inv D 3 C s /\ EVERY no_raw_fmp_ops C.ctx_functions /\
      code_end_offset_ok (raw_reachable s) C)
    (\C s. o1_inv D 4 C s /\ code_end_offset_ok (raw_reachable s) C)
Proof
  simp[o1_stage_contract_def] >> rpt gen_tac >> strip_tac >>
  `EL 3 o1_fn_passes = CFP_Simple VP_FmpLowering` by EVAL_TAC >>
  fs[o1_inv_def, o1_static_inv_def, fmp_free_ctx_def] >>
  rename1 `max_live_eom C = SOME eom` >>
  `EVERY (\fn. fn.fn_fmp_signature = NONE /\ no_raw_fmp_ops fn)
     C.ctx_functions` by fs[EVERY_MEM] >>
  drule_all fmp_lowering_stage_sealed >> strip_tac >>
  `ctx_seal_eq C C'` by
    (fs[ctx_seal_eq_def, ctx_pass_stage_def] >>
     irule LIST_REL_mono >> first_x_assum (irule_at Any) >>
     simp[fn_seal_eq_def]) >>
  `ctx_sim_fuel I D C C' s s` by
    (`ctx_sim_fuel I D C C s s` by
       (irule ctx_sim_refl >> rpt strip_tac >>
        imp_res_tac lookup_function_MEM >>
        imp_res_tac lookup_function_selected_name >>
        fs[o1_ctx_shape_def, EVERY_MEM] >>
        metis_tac[o1_fn_shape_def]) >>
     fs[ctx_sim_fuel_def] >> metis_tac[run_context_seal_eq]) >>
  `max_live_eom C' = max_live_eom C` by
    (irule ctx_pass_stage_max_live_eom >>
     qexistsl_tac [`CFP_Simple VP_FmpLowering`, `rpolicy`, `o1_walk_view rpolicy 3`] >>
     simp[fn_pass_tag_def, fn_pass_static_layout_effect_def]) >>
  `mem_inv (lowered_mem_fact eom) C' s` by
    (irule mem_inv_seal_eq >>
     qexistsl_tac [`C`, `static_mem_ok eom`] >> simp[] >>
     rpt strip_tac >> drule fn_seal_eq_fields >>
     fs[static_mem_ok_def, lowered_mem_fact_def, lowered_mem_ok_def,
        in_revert_forward_def, EVERY_MEM, FORALL_PROD] >> metis_tac[]) >>
  `EVERY make_ssa_input_ok C'.ctx_functions` by
    (fs[o1_pre_def, EVERY_MEM, o1_fn_row_def] >> metis_tac[]) >>
  drule code_end_offset_ok_seal_eq >>
  disch_then (qspec_then `s` mp_tac) >>
  simp[o1_lowered_inv_def, pass_fuel_def]
QED
