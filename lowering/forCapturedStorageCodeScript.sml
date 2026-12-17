(* Static code facts at the already chosen storage iterator expression cut. *)
Theory forCapturedStorageCode
Ancestors
  bodyFullForArrayRound forIterCondition copyExecution exprPtrUnwrapRuntimeFrame
  exprSafeOperand exprSafeOperandBuiltins exprLowering emitHelperProps
  exprLoweringProps exprOpenCopies[qualified] stmtLoweringMono[qualified]
  loweringPosts stmtLowering targetPlaceSim
  vyperTypeContract[qualified,ignore_grammar] loweringStateRelDefs
  fragExec context compileEnv emitHelper venomInst venomExecSemantics
  vyperAST rich_list list arithmetic ASCIInumbers

Theorem nested_iterator_operand_not_label[local]:
  compile_expr c (expr_type e) e sa0 = (vv,sbExpr) /\
  loop_iterator_place e = SOME tgt /\ target_root tgt = TopLevelNameTarget nid /\
  ~(?ty nid. e = TopLevelName ty nid) ==>
  !lbl. vv_operand vv <> Label lbl
Proof
  Cases_on `e` >>
  simp[vyperTypeContractTheory.loop_iterator_place_def, target_root_def] >>
  simp[Once compile_expr_def, compile_expr_body_def, expr_type_def] >>
  rpt strip_tac >> gvs[target_root_def]
  >- (drule compile_subscript_not_label >> simp[]) >>
  drule compile_attribute_safe_operand >> simp[safe_operand_def]
QED

Theorem captured_storage_address[local]:
  emit_op MUL [Var idx; Lit (n2w stride)] sa = (off_op,sm) /\
  (if dyn then emit_op ADD [Lit 1w;off_op] sm = (sum_op,sn)
   else sum_op = off_op /\ sn = sm) /\
  emit_op ADD [bop;sum_op] sn = (addr,saCopy) /\
  sa.cs_current_insts = [] /\ sa.cs_current_bb = bod /\
  not_fresh_at sa done_var /\ fn_has_code sa saCopy func ==>
  ?ov tot ep bb.
    off_op = Var ov /\ sum_op = Var (if dyn then tot else ov) /\ addr = Var ep /\
    saCopy.cs_current_bb = bod /\
    saCopy.cs_current_insts =
      [mk_inst sa.cs_next_id MUL [Var idx; Lit (n2w stride)] [ov]] ++
      (if dyn then [mk_inst (sa.cs_next_id + 1) ADD [Lit 1w; Var ov] [tot]]
       else []) ++
      [mk_inst (sa.cs_next_id + if dyn then 2 else 1) ADD
         [bop;Var (if dyn then tot else ov)] [ep]] /\
    lookup_block bod func.fn_blocks = SOME bb /\
    (!j. j < LENGTH saCopy.cs_current_insts ==>
         get_instruction bb j = SOME (fEL saCopy.cs_current_insts j)) /\
    ALL_DISTINCT (if dyn then [done_var;ov;tot;ep] else [done_var;ov;ep]) /\
    (!x. not_fresh_at sa x ==> ~MEM x (if dyn then [ov;tot;ep] else [ov;ep])) /\
    not_fresh_at saCopy ep
Proof
  Cases_on `dyn` >> simp[] >> strip_tac >>
  imp_res_tac emit_op_same_blocks >> imp_res_tac emitted_insts_emit_op >>
  gvs[same_blocks_def] >>
  `?bb. lookup_block sa.cs_current_bb func.fn_blocks = SOME bb /\
     !j. j < LENGTH saCopy.cs_current_insts ==>
         get_instruction bb j = SOME (fEL saCopy.cs_current_insts j)` by
    (drule fn_has_code_same_block >>
     disch_then (qspec_then `saCopy.cs_current_insts` mp_tac) >> simp[]) >>
  qexists_tac `bb` >>
  gvs[ADD_ASSOC, toString_11, not_fresh_at_def] >> metis_tac[LESS_EQ_REFL, LESS_EQ_ADD]
QED

Theorem captured_storage_copy[local]:
  compile_iter_elem_copy c addr dst stride (slot_loc tr) T fty sty
    saCopy = ((),sbCopy) ==>
  compile_slot_to_memory addr dst stride (slot_loc tr) saCopy =
    (slot_copy_body saCopy,sbCopy) /\
  sbCopy = slot_copy_final saCopy addr dst stride (if tr then TLOAD else SLOAD)
Proof
  Cases_on `tr` >>
  simp[slot_loc_def, compile_iter_elem_copy_def, compile_slot_to_memory_shape,
       comp_bind_def, comp_ignore_bind_def, comp_return_def]
QED

Theorem for_captured_storage_code:
  for_nonslot_layout (c,id,fty,e,sty,bd,ret_ty,loop_body) (func,shadow_func)
    (sa0,vv,sbExpr,shadow_sa0,shadow_sbExpr,loc,len_op,saL)
    (bc,saD,saA,xd,capacity,aidItem)
    (entry,cond,bod,incr,exit,idx,invalid,valid,done_var,next_var)
    (sa,stride,off_op,sm,sum_op,sn,addr,saCopy,sbCopy)
    (sbBody,sj,sb,shadow_sbCopy,shadow_sbBody) /\
  not_fresh_at sa done_var /\ loc = slot_loc tr /\
  ((?w. vv_operand vv = Lit w) \/
   (?tgt nid. loop_iterator_place e = SOME tgt /\ target_root tgt = TopLevelNameTarget nid /\
             ~(?ty i. e = TopLevelName ty i))) ==>
    (!lbl. vv_operand vv <> Label lbl) /\
    (case bd of Fixed cnt => len_op = Lit (n2w cnt) /\ saL = sbExpr
     | Dynamic _ => compile_ptr_load c.ce_is_ctor c.ce_imm_alloca (slot_loc tr)
                   (vv_operand vv) sbExpr = (len_op,saL)) /\
    stride = elem_size_in_location c (slot_loc tr) sty /\
    ?ov tot ep cb bb.
      off_op = Var ov /\
      sum_op = Var (if (case bd of Fixed _ => F | Dynamic _ => T) then tot else ov) /\
      addr = Var ep /\
      lookup_block cond func.fn_blocks = SOME cb /\
      cb.bb_instructions =
        iter_condition_insts tr (array_iter_rereads_length c bd (slot_loc tr) loop_body)
          sa.cs_next_id sa.cs_next_var (vv_operand vv) idx len_op done_var exit bod /\
      lookup_block bod func.fn_blocks = SOME bb /\ saCopy.cs_current_bb = bod /\
      saCopy.cs_current_insts =
        [mk_inst sa.cs_next_id MUL [Var idx; Lit (n2w stride)] [ov]] ++
        (if (case bd of Fixed _ => F | Dynamic _ => T) then
           [mk_inst (sa.cs_next_id + 1) ADD [Lit 1w;Var ov] [tot]] else []) ++
        [mk_inst (sa.cs_next_id + if (case bd of Fixed _ => F | Dynamic _ => T) then 2 else 1)
           ADD [vv_operand vv;Var (if (case bd of Fixed _ => F | Dynamic _ => T) then tot else ov)]
           [ep]] /\
      (!j. j < LENGTH saCopy.cs_current_insts ==>
           get_instruction bb j = SOME (fEL saCopy.cs_current_insts j)) /\
      ALL_DISTINCT (if (case bd of Fixed _ => F | Dynamic _ => T) then [done_var;ov;tot;ep]
                    else [done_var;ov;ep]) /\
      ~MEM idx (if (case bd of Fixed _ => F | Dynamic _ => T) then [done_var;ov;tot;ep]
                else [done_var;ov;ep]) /\
      ~MEM xd (if (case bd of Fixed _ => F | Dynamic _ => T) then [done_var;ov;tot;ep]
               else [done_var;ov;ep]) /\
      (!x. len_op = Var x \/ vv_operand vv = Var x ==>
           ~MEM x (if (case bd of Fixed _ => F | Dynamic _ => T) then [done_var;ov;tot;ep]
                   else [done_var;ov;ep])) /\
      (!x. MEM x (if (case bd of Fixed _ => F | Dynamic _ => T) then [done_var;ov;tot;ep]
                  else [done_var;ov;ep]) ==> ~not_fresh_at sa0 x) /\
      (!x. not_fresh_at sa x ==>
        ~MEM x (if (case bd of Fixed _ => F | Dynamic _ => T) then [ov;tot;ep] else [ov;ep])) /\
      (case FST (nonslot_iter_stage c loc sty fty saA) of
         NONE =>
           compile_slot_to_memory (Var ep) (Var xd) stride (slot_loc tr) saCopy =
             (slot_copy_body saCopy,sbCopy) /\
           sbCopy = slot_copy_final saCopy (Var ep) (Var xd) stride (if tr then TLOAD else SLOAD)
       | SOME p =>
           ?stagedCopy.
             compile_slot_to_memory (Var ep) p stride (slot_loc tr) saCopy =
               (slot_copy_body saCopy,stagedCopy) /\
             stagedCopy = slot_copy_final saCopy (Var ep) p stride (if tr then TLOAD else SLOAD) /\
             compile_store_memory c p (Var xd) fty sty stagedCopy = ((),sbCopy)) /\
      slot_copy_external saCopy (Var ep)
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `loc = slot_loc tr` SUBST_ALL_TAC >>
  qpat_x_assum `for_nonslot_layout _ _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [for_nonslot_layout_def, LET_THM]) >>
  qpat_x_assum `slot_loc tr = _` kall_tac >>
  conj_tac >-
    (qpat_x_assum `(?w. vv_operand vv = Lit w) \/ _` strip_assume_tac >- simp[] >>
     irule nested_iterator_operand_not_label >> metis_tac[]) >>
  conj_tac >- (Cases_on `bd` >> gvs[comp_return_def]) >>
  conj_tac >- simp[] >>
  `word_scale (slot_loc tr) = 1 /\ is_slot_addressed (slot_loc tr)` by
    (Cases_on `tr` >> simp[slot_loc_def, word_scale_def, is_slot_addressed_def]) >>
  `if (case bd of Fixed _ => F | Dynamic _ => T) then
     emit_op ADD [Lit 1w;off_op] sm = (sum_op,sn)
   else sum_op = off_op /\ sn = sm` by
    (Cases_on `bd` >> gvs[]) >>
  qpat_assum `not_fresh_at sa done_var`
    (mp_then (Pat `not_fresh_at _ _`) (drule_all_then strip_assume_tac)
       captured_storage_address) >>
  `(case FST (nonslot_iter_stage c (slot_loc tr) sty fty saA) of
      NONE =>
        compile_slot_to_memory (Var ep) (Var xd) stride (slot_loc tr) saCopy =
          (slot_copy_body saCopy,sbCopy) /\
        sbCopy = slot_copy_final saCopy (Var ep) (Var xd) stride (if tr then TLOAD else SLOAD)
    | SOME p =>
        ?sc. compile_slot_to_memory (Var ep) p stride (slot_loc tr) saCopy =
               (slot_copy_body saCopy,sc) /\
             sc = slot_copy_final saCopy (Var ep) p stride (if tr then TLOAD else SLOAD) /\
             compile_store_memory c p (Var xd) fty sty sc = ((),sbCopy))` by
    (qpat_assum `(case FST (nonslot_iter_stage _ _ _ _ _) of NONE => _ | SOME _ => _) _ = _`
       mp_tac >>
     qpat_assum `addr = Var ep` (once_rewrite_tac o single) >>
     Cases_on `FST (nonslot_iter_stage c (slot_loc tr) sty fty saA)`
     >- (qpat_assum `is_slot_addressed (slot_loc tr)` (fn th => simp[NoAsms,th]) >>
         MATCH_ACCEPT_TAC captured_storage_copy) >>
     qpat_assum `is_slot_addressed (slot_loc tr)`
       (fn th => simp[NoAsms,th,comp_bind_def,comp_ignore_bind_def,LET_THM]) >>
     pairarg_tac >> simp[] >> strip_tac >>
     rename1 `compile_iter_elem_copy c (Var ep) _ stride (slot_loc tr) T sty sty saCopy = (ignored,sc)` >>
     Cases_on `ignored:unit` >>
     drule captured_storage_copy >> strip_tac >> gvs[]) >>
  qpat_assum `not_fresh_at saCopy ep`
    (mp_then Any assume_tac slot_copy_not_fresh_external) >>
  `(slot_loc tr = LocTransient) <=> tr` by (Cases_on `tr` >> simp[slot_loc_def]) >>
  qexistsl [`ov`,`tot`,`ep`] >> simp[] >>
  `ci_mono saL sa` by (irule ci_mono_trans >> qexists `saA` >> simp[]) >>
  `sa0.cs_next_var <= saL.cs_next_var /\ saL.cs_next_var <= sa.cs_next_var` by
    fs[ci_mono_def] >>
  map_every (fn p => qpat_assum p mp_tac)
    [`!x. not_fresh_at sa x ==> _`, `not_fresh_at sa idx`, `not_fresh_at sa xd`,
     `idx <> done_var`, `xd <> done_var`, `~not_fresh_at saL done_var`,
     `!x. vv_operand vv = Var x \/ len_op = Var x ==> not_fresh_at saL x`,
     `sa0.cs_next_var <= saL.cs_next_var`, `saL.cs_next_var <= sa.cs_next_var`] >>
  POP_ASSUM_LIST (K all_tac) >> Cases_on `bd` >> simp[] >>
  metis_tac[freshWritesTheory.not_fresh_at_mono]
QED

Theorem for_captured_storage_copy_blocks:
  (case scratch of
     NONE =>
       compile_slot_to_memory src dst stride (slot_loc tr) sa =
         (slot_copy_body sa,sb)
   | SOME p =>
       ?mid. compile_slot_to_memory src p stride (slot_loc tr) sa =
         (slot_copy_body sa,mid) /\
         compile_store_memory c p dst fty sty mid = ((),sb)) /\
  fn_has_code sa sb func /\ acyclic_struct_metadata c.ce_struct_fields ==>
  ?mid.
    compile_slot_to_memory src (case scratch of NONE => dst | SOME p => p) stride (slot_loc tr) sa =
      (slot_copy_body sa,mid) /\
    ci_mono sa mid /\
    (case scratch of NONE => mid = sb
     | SOME p => compile_store_memory c p dst fty sty mid = ((),sb) /\
                 fn_has_code mid sb func) /\
    lookup_block sa.cs_current_bb func.fn_blocks =
      SOME <|bb_label := sa.cs_current_bb;
             bb_instructions := sa.cs_current_insts ++ slot_copy_init_insts sa|> /\
    lookup_block (slot_copy_cond sa) func.fn_blocks =
      SOME <|bb_label := slot_copy_cond sa;
             bb_instructions := slot_copy_cond_insts sa stride|> /\
    lookup_block (slot_copy_body sa) func.fn_blocks =
      SOME <|bb_label := slot_copy_body sa;
             bb_instructions := slot_copy_body_insts sa src (case scratch of NONE => dst | SOME p => p)
               (if tr then TLOAD else SLOAD)|> /\
    ~block_is_terminated sb
Proof
  Cases_on `scratch` >> simp[] >> strip_tac
  >-
    (`sb = slot_copy_final sa src dst stride (if tr then TLOAD else SLOAD)` by
       (qpat_assum `compile_slot_to_memory _ _ _ _ _ = _` mp_tac >>
        Cases_on `tr` >> simp[NoAsms,slot_loc_def,copyExecutionTheory.compile_slot_to_memory_shape]) >>
     `ci_mono sa sb` by
       (mp_tac (Q.SPECL [`src`,`dst`,`stride`,`slot_loc tr`,`sa`]
          (cj 3 stmtLoweringMonoTheory.ci_mono_context_helpers)) >> simp[]) >>
     qpat_x_assum `sb = _` SUBST_ALL_TAC >>
     drule_then strip_assume_tac slot_copy_lookup >>
     simp[slot_copy_final_def,block_is_terminated_def]) >>
  qexists_tac `mid` >>
  `ci_mono sa mid` by
    (mp_tac (Q.SPECL [`src`,`x`,`stride`,`slot_loc tr`,`sa`]
       (cj 3 stmtLoweringMonoTheory.ci_mono_context_helpers)) >> simp[]) >>
  `ci_mono mid sb` by
    (mp_tac (Q.SPECL [`c`,`x`,`dst`,`fty`,`sty`,`mid`]
       ci_mono_compile_store_memory) >> simp[]) >>
  `fn_has_code sa mid func /\ fn_has_code mid sb func` by
    (irule fn_has_code_split >> fs[ci_mono_def]) >>
  `mid = slot_copy_final sa src x stride (if tr then TLOAD else SLOAD)` by
    (qpat_assum `compile_slot_to_memory _ _ _ _ _ = _` mp_tac >>
     Cases_on `tr` >> simp[NoAsms,slot_loc_def,copyExecutionTheory.compile_slot_to_memory_shape]) >>
  `~block_is_terminated mid` by simp[slot_copy_final_def,block_is_terminated_def] >>
  `~block_is_terminated sb` by
    (mp_tac (Q.SPECL [`c`,`x`,`dst`,`fty`,`sty`,`mid`,`()`,`sb`]
       exprOpenCopiesTheory.compile_store_memory_open) >> simp[]) >>
  qpat_x_assum `mid = _` SUBST_ALL_TAC >>
  drule_then strip_assume_tac slot_copy_lookup >> simp[]
QED

Theorem for_captured_storage_guard_code:
  for_nonslot_layout (c,id,fty,e,sty,bd,ret_ty,loop_body) (func,shadow_func)
    (sa0,vv,sbExpr,shadow_sa0,shadow_sbExpr,loc,len_op,saL)
    (bc,saD,saA,xd,capacity,aidItem)
    (entry,cond,bod,incr,exit,idx,invalid,valid,done_var,next_var)
    (sa,stride,off_op,sm,sum_op,sn,addr,saCopy,sbCopy)
    (sbBody,sj,sb,shadow_sbCopy,shadow_sbBody) /\
  loc = slot_loc tr /\ array_iter_rereads_length c bd loc loop_body ==>
  (?cap. bd = Dynamic cap) /\
  ?cb name.
    name = (λi. STRING #"%" (toString (sa.cs_next_var - 5 + i))) /\
    lookup_block cond func.fn_blocks = SOME cb /\
    cb.bb_instructions = iter_checked_prefix tr (sa.cs_next_id - 6) name
        (vv_operand vv) idx len_op ++
      [mk_inst (sa.cs_next_id - 1) JNZ [Var (name 4); Label exit; Label bod] []] /\
    ALL_DISTINCT (idx :: MAP name [0;1;2;3;4]) /\
    ~MEM xd (MAP name [0;1;2;3;4]) /\
    (!x. len_op = Var x \/ vv_operand vv = Var x ==>
         ~MEM x (MAP name [0;1;2;3;4])) /\
    (!x. MEM x (MAP name [0;1;2;3;4]) ==>
         not_fresh_at sa x /\ ~not_fresh_at sa0 x /\
         ~not_fresh_at (SND (nonslot_iter_stage c loc sty fty saA)) x)
Proof
  strip_tac >>
  conj_tac >-
    (qpat_assum `array_iter_rereads_length c bd loc loop_body` mp_tac >>
     Cases_on `bd` >> simp[NoAsms, array_iter_rereads_length_def]) >>
  qpat_x_assum `for_nonslot_layout _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[for_nonslot_layout_def]) >>
  `(loc = LocTransient) <=> tr` by
    (qpat_assum `loc = slot_loc tr` (rewrite_tac o single) >>
     Cases_on `tr` >> simp[NoAsms, slot_loc_def]) >>
  qpat_assum `lookup_block cond func.fn_blocks = SOME _` (irule_at Any) >>
  qexists `λi. STRING #"%" (toString (sa.cs_next_var - 5 + i))` >>
  qpat_assum `array_iter_rereads_length c bd loc loop_body ==> _`
    (drule_then (map_every assume_tac o CONJUNCTS)) >>
  qpat_assum `ci_mono sa0 saL` (strip_assume_tac o REWRITE_RULE[ci_mono_def]) >>
  BETA_TAC >>
  qabbrev_tac `outs = MAP (λi. STRING #"%" (toString (sa.cs_next_var - 5 + i))) [0;1;2;3;4]` >>
  qpat_assum `EVERY _ outs` (assume_tac o BETA_RULE o REWRITE_RULE[EVERY_MEM]) >>
  simp[iter_condition_insts_def] >>
  conj_tac >-
    (rpt strip_tac >>
     qpat_assum `!x. _ \/ _ ==> not_fresh_at saL x` (qspec_then `x` mp_tac) >>
     qpat_assum `!x. MEM x outs ==> not_fresh_at sa x /\ _` (qspec_then `x` mp_tac) >>
     simp[]) >>
  rpt strip_tac >>
  qpat_assum `!x. MEM x outs ==> not_fresh_at sa x /\ _` (drule_then strip_assume_tac) >>
  simp[] >>
  qpat_assum `~not_fresh_at saL x` mp_tac >>
  metis_tac[freshWritesTheory.not_fresh_at_mono]
QED
