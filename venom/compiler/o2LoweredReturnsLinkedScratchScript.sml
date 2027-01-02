Theory o2LoweredReturnsLinkedScratch
Ancestors
  ctorCallFreeABIEncode ctorCallFreeOps arithmeticProps
  loweringShapeDefs loweringShapeProps loweringHalt fragExec venomInst list
  compilerInstructionSuffix stmtLoweringMono compileEnv exprLoweringProps
  stmtLowering emitHelper supportedStmtTraverse supportedExprTraverse vyperAST pair
  rawReturnMem context moduleLowering immutableDeployExecution[qualified]
  o2LoweredReturnBoundDefsScratch externalReturnBufferedMetadata emitHelperProps
  o2M2vReturnBoundHeadersScratch[qualified] compileVyper[qualified]
  supportedTraverseFalse[qualified] supportedStmtTraverseFalse[qualified]

val _ = Parse.hide "cond";

Definition lowered_returns_linked_def:
  lowered_returns_linked insts <=>
    !inst v rest.
      MEM inst insts /\ inst.inst_opcode = RETURN /\
      inst.inst_operands = Var v :: rest ==>
      ?d. MEM d insts /\ d.inst_outputs = [v] /\
          ((d.inst_opcode = ALLOCA /\
            ?w size. d.inst_operands = [Lit w] /\ rest = [size] /\
              (w = 32w ==> ?n. size = Lit n /\ w2n n <= 32)) \/
           (d.inst_opcode = ADD /\
            ?b e. d.inst_operands = [Var b; Lit 32w] /\
              MEM e insts /\ e.inst_opcode = ALLOCA /\
              e.inst_outputs = [b]) \/
           (d.inst_opcode = DALLOCA))
End

Theorem lowered_returns_linked_append:
  !xs ys. lowered_returns_linked xs /\ lowered_returns_linked ys ==>
          lowered_returns_linked (xs ++ ys)
Proof
  simp[lowered_returns_linked_def, MEM_APPEND] >>
  rpt strip_tac
  >- (qpat_x_assum `!inst v rest. MEM inst xs /\ _ ==> _`
        (qspecl_then [`inst`, `v`, `rest`] mp_tac) >>
      simp[] >> strip_tac >> qexists_tac `d` >> simp[] >> metis_tac[])
  >- (qpat_x_assum `!inst v rest. MEM inst ys /\ _ ==> _`
        (qspecl_then [`inst`, `v`, `rest`] mp_tac) >>
      simp[] >> strip_tac >> qexists_tac `d` >> simp[] >> metis_tac[])
QED

Theorem lowered_returns_linked_no_return:
  !xs. EVERY (\i. i.inst_opcode <> RETURN) xs ==> lowered_returns_linked xs
Proof
  simp[lowered_returns_linked_def, EVERY_MEM] >>
  metis_tac[]
QED


Theorem linked_shape_no_return[local]:
  shape_mode_extends VP static T LP a b ==>
  EVERY (\i. i.inst_opcode <> RETURN) (added_insts a b)
Proof
  simp[shape_mode_extends_def, EVERY_MEM] >> rpt strip_tac >>
  res_tac >> fs[lowered_inst_mode_ok_def, lowered_restore_ok_def]
QED

Theorem linked_segment_append[local]:
  (cs_extends a b /\ lowered_returns_linked (added_insts a b)) /\
  (cs_extends b c /\ lowered_returns_linked (added_insts b c)) ==>
  cs_extends a c /\ lowered_returns_linked (added_insts a c)
Proof
  rpt strip_tac >- metis_tac[cs_extends_trans] >>
  drule_all added_insts_append >> disch_then SUBST1_TAC >>
  irule lowered_returns_linked_append >> simp[]
QED

fun linked_segments start finish [] = asm_rewrite_tac []
  | linked_segments start finish (cut :: cuts) =
      match_mp_tac (Q.INST [`a` |-> start, `b` |-> cut, `c` |-> finish]
        linked_segment_append) >>
      conj_tac >- linked_segments start cut cuts >> asm_rewrite_tac [];

fun linked_run_shape th states =
  mp_tac (SIMP_RULE bool_ss [shape_mode_step_def, shape_fresh_names_unrestricted] th) >>
  (if boolSyntax.is_imp (concl th) then impl_tac >- fs[] else ALL_TAC) >>
  disch_then (qspecl_then states mp_tac) >> simp[] >> strip_tac;

fun linked_internal a b =
  qpat_assum (`shape_mode_extends _ _ T _ ` @ a @ ` ` @ b)
    (assume_tac o MATCH_MP linked_shape_no_return) >>
  qpat_assum (`shape_mode_extends _ _ T _ ` @ a @ ` ` @ b)
    (assume_tac o CONJUNCT1 o REWRITE_RULE [shape_mode_extends_def]) >>
  qpat_assum (`EVERY _ (added_insts ` @ a @ ` ` @ b @ `)`)
    (assume_tac o MATCH_MP lowered_returns_linked_no_return);

fun linked_stmt_shape th args states =
  linked_run_shape (Q.SPECL args
    (Q.INST [`VP` |-> `K T`] th)) states;


fun linked_control_atom th =
  gen_tac >> (fn g as (_,goal) =>
    let val call = pairSyntax.dest_snd (find_term pairSyntax.is_snd goal)
    in Cases_on `^call` g end) >> simp[] >>
  drule th >> strip_tac >> asm_rewrite_tac [EVERY_DEF, mk_inst_def] >> simp[];

val linked_control =
  FIRST [
    linked_control_atom added_insts_fresh_label,
    linked_control_atom added_insts_new_block,
    linked_control_atom added_insts_emit_inst,
    linked_control_atom added_insts_emit_op,
    gen_tac >> simp[added_insts_return_every] >> NO_TAC
  ];

Theorem linked_jmp_tail[local]:
  !start.
    ci_mono start (SND (emit_jmp_if_not_terminated lbl start)) /\
    EVERY (\i. i.inst_opcode <> RETURN)
      (added_insts start (SND (emit_jmp_if_not_terminated lbl start)))
Proof
  gen_tac >>
  simp[emit_jmp_if_not_terminated_def, comp_get_def, comp_bind_def] >>
  IF_CASES_TAC >> simp[added_insts_return_every] >>
  Cases_on `emit_inst JMP [Label lbl] [] start` >> simp[] >>
  drule added_insts_emit_inst >> simp[mk_inst_def]
QED

fun linked_control_seq g =
  (FIRST [
    match_mp_tac added_insts_bind_every >> conj_tac
      >- linked_control >> gen_tac >> BETA_TAC >> linked_control_seq,
    match_mp_tac added_insts_ignore_every >> conj_tac
      >- FIRST [MATCH_ACCEPT_TAC (GEN_ALL linked_jmp_tail), linked_control] >>
      linked_control_seq,
    linked_control
  ]) g;

Theorem linked_for_tail[local]:
  compile_for_loop_tail exit_lbl incr_lbl cond_lbl counter a = (res,b) ==>
  cs_extends a b /\ lowered_returns_linked (added_insts a b)
Proof
  strip_tac >>
  sg `!s.
    ci_mono s (SND (compile_for_loop_tail exit_lbl incr_lbl cond_lbl counter s)) /\
    EVERY (\i. i.inst_opcode <> RETURN)
      (added_insts s (SND (compile_for_loop_tail exit_lbl incr_lbl cond_lbl counter s)))`
  >- (BETA_TAC >> linked_control_seq) >>
  first_x_assum (qspec_then `a` mp_tac) >>
  simp[ci_mono_def, lowered_returns_linked_no_return]
QED

Theorem linked_if_prelude[local]:
  ~supported_expr_exists (expr_shape_root_mode static) cond /\
  shape_state a /\ loweringShapeProps$cenv_shape_mode_ok (K T) static a ce /\
  compile_if_prefix ce cond a = ((el,ex),b) ==>
  cs_extends a b /\ lowered_returns_linked (added_insts a b)
Proof
  strip_tac >>
  Cases_on `lower_value compile_expr ce (BaseT BoolT) cond a` >>
  rename1 `lower_value _ _ _ _ a = (test,mid)` >>
  linked_stmt_shape lower_value_shape_mode [`ce`,`BaseT BoolT`,`cond`,`T`]
    [`a`,`test`,`mid`] >>
  linked_internal `a` `mid` >>
  irule linked_segment_append >> qexists_tac `mid` >> asm_rewrite_tac [] >>
  qpat_x_assum `compile_if_prefix _ _ _ = _` mp_tac >>
  PURE_ONCE_REWRITE_TAC[comp_bind_def] >>
  asm_simp_tac bool_ss [pairTheory.ELIM_UNCURRY, pairTheory.FST, pairTheory.SND, LET_THM] >>
  qmatch_goalsub_abbrev_tac `compile_tail mid = _` >>
  strip_tac >>
  sg `!s. ci_mono s (SND (compile_tail s)) /\
          EVERY (\i. i.inst_opcode <> RETURN)
            (added_insts s (SND (compile_tail s)))`
  >- (simp[Abbr `compile_tail`] >> linked_control_seq) >>
  first_x_assum (qspec_then `mid` mp_tac) >>
  simp[ci_mono_def, lowered_returns_linked_no_return]
QED

fun linked_if_trailer a b start =
  linked_run_shape
    (Q.INST [`VP` |-> `K T`, `internal` |-> `T`,
             `exit` |-> `ex`, `start` |-> start] compile_if_trailer_shape)
    [a,`()`,b] >>
  linked_internal a b;

fun linked_stmt_progress th args a b =
  linked_stmt_shape th args [a,`()`,b] >>
  qpat_assum (`shape_mode_extends _ _ _ _ ` @ a @ ` ` @ b)
    (assume_tac o CONJUNCT1 o REWRITE_RULE [shape_mode_extends_def]);

fun linked_env_progress internal a b ce =
  sg (`loweringShapeProps$cenv_shape_mode_ok (K T) static ` @ b @ ` ` @ ce)
  >- (qpat_assum (`shape_mode_extends _ _ _ _ ` @ a @ ` ` @ b) mp_tac >>
      mp_tac (Q.SPECL [internal,`compiler_label`,a,b]
        (REWRITE_RULE [shape_mode_stable_def]
          (Q.SPEC ce (Q.INST [`VP` |-> `K T`] cenv_shape_ok_stable_mode)))) >>
      simp[]);

fun linked_for_open split prefix =
  qpat_x_assum `compile_stmt _ _ _ (For _ _ _ _ _) _ = _` mp_tac >>
  PURE_ONCE_REWRITE_TAC[split] >>
  Cases_on (`(` @ prefix @ `) st`) >> rename1 (`(` @ prefix @ `) st = (parts,mid)`) >>
  PairCases_on `parts` >>
  rename1 (`(` @ prefix @ `) st = ((env,exit_lbl,incr_lbl,cond_lbl,counter),mid)`) >>
  Cases_on `compile_stmts env (InLoop exit_lbl incr_lbl) ty loop_body mid` >>
  rename1 `compile_stmts env (InLoop exit_lbl incr_lbl) ty loop_body mid = (body_res,after_body)` >>
  Cases_on `body_res` >>
  asm_simp_tac bool_ss [comp_bind_def, comp_ignore_bind_def, LET_THM, pairTheory.ELIM_UNCURRY, pairTheory.FST, pairTheory.SND] >>
  strip_tac;

fun linked_for_prefix prefix_shape =
  linked_run_shape (Q.INST [`VP` |-> `K T`,`internal` |-> `T`] prefix_shape)
    [`st`,`(env,exit_lbl,incr_lbl,cond_lbl,counter)`,`mid`] >>
  linked_internal `st` `mid` >>
  `loop_ctx_shape_ok (InLoop exit_lbl incr_lbl)` by
    fs[loop_ctx_shape_ok_def, jump_label_ok_def];

fun linked_for_bind_step (asl, goal) =
  let
    val (head, args) = strip_comb (lhs (lhand goal))
  in
    case args of
      [action, _, state] =>
        let
          val unfold =
            if same_const head ``comp_ignore_bind`` then
              RATOR_CONV (REWR_CONV comp_ignore_bind_def) THENC REWR_CONV comp_bind_def
            else REWR_CONV comp_bind_def
        in
          (Cases_on [ANTIQUOTE (mk_comb (action, state))] >>
           CONV_TAC (LAND_CONV (LAND_CONV unfold)) >>
           asm_simp_tac bool_ss [LET_THM, pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND]) (asl, goal)
        end
    | _ => NO_TAC (asl, goal)
  end;

val linked_for_return_fields =
  qpat_assum `_ = ((env,exit_lbl,incr_lbl,cond_lbl,counter),mid)` mp_tac >>
  simp_tac bool_ss [LET_THM] >>
  rpt linked_for_bind_step >>
  simp_tac bool_ss [comp_return_def, pairTheory.PAIR_EQ] >> strip_tac >>
  drule (cj 1 o2M2vReturnBoundHeadersScratchTheory.o2_return_fields_kept) >> gvs[];

val linked_for_close =
  `lowered_returns_linked (added_insts mid after_body)` by
    (first_assum (fn th =>
       if length (#1 (strip_forall (concl th))) = 5 then
         qspecl_then [`env`,`exit_lbl`,`incr_lbl`,`mid`,`after_body`] mp_tac th
       else NO_TAC) >> simp[]) >>
  `cs_extends mid after_body` by
    (mp_tac (Q.SPECL [`env`,`InLoop exit_lbl incr_lbl`,`ty`,`loop_body`,`mid`]
       (CONJUNCT2 compile_stmt_ci_mono)) >> simp[ci_mono_def]) >>
  `compile_for_loop_tail exit_lbl incr_lbl cond_lbl counter after_body = ((),st')` by
    asm_simp_tac bool_ss [comp_bind_def, comp_ignore_bind_def, LET_THM,
      pairTheory.ELIM_UNCURRY, pairTheory.FST, pairTheory.SND] >>
  qpat_assum `compile_for_loop_tail exit_lbl incr_lbl cond_lbl counter after_body = _`
    (strip_assume_tac o MATCH_MP linked_for_tail) >>
  `cs_extends st st' /\ lowered_returns_linked (added_insts st st')`
    suffices_by simp[] >>
  linked_segments `st` `st'` [`after_body`,`mid`];

Theorem o2_lowered_return_none_no_return:
  !cenv lctx ty st x st'.
    loweringShapeDefs$shape_state st /\ cenv.ce_return_pc = NONE /\
    compile_stmt cenv lctx ty (Return NONE) st = (x,st') ==>
    EVERY (\i. i.inst_opcode <> RETURN) (added_insts st st')
Proof
  rpt gen_tac >> Cases_on `x` >> strip_tac >>
  qpat_x_assum `compile_stmt _ _ _ _ _ = _` mp_tac >>
  simp[Once compile_stmt_def] >>
  Cases_on `cenv.ce_ctor_exit_label` >> simp[]
  >- (Cases_on `cenv.ce_nonreentrant` >>
      rename1 `cenv.ce_nonreentrant = nr_info` >> PairCases_on `nr_info` >>
      rename1 `cenv.ce_nonreentrant = (nr,key,transient,view)` >>
      Cases_on `(if nr then compile_nonreentrant_unlock key transient view else comp_return ()) st` >>
      rename1 `_ st = (res,ready)` >> Cases_on `res` >>
      simp[comp_ignore_bind_def, comp_bind_def] >> strip_tac >>
      `cs_extends st ready /\
       EVERY (\i. i.inst_opcode <> RETURN) (added_insts st ready)` by
        (qpat_x_assum `(if nr then _ else _) st = _` mp_tac >>
         IF_CASES_TAC
         >- (strip_tac >> linked_stmt_shape compile_nonreentrant_unlock_shape_mode
               [`T`,`compiler_label`,`key`,`transient`,`view`] [`st`,`()`,`ready`] >>
             linked_internal `st` `ready` >> simp[]) >>
         simp[comp_return_def, cs_extends_refl, added_insts_def]) >>
      drule added_insts_emit_inst >> simp[ci_mono_def] >> strip_tac >>
      mp_tac (Q.INST [`a` |-> `st`,`b` |-> `ready`,`c` |-> `st'`] added_insts_append) >>
      simp[mk_inst_def, EVERY_APPEND]) >>
  strip_tac >> drule added_insts_emit_inst >> simp[mk_inst_def]
QED

Theorem linked_same_state[local,simp]:
  lowered_returns_linked (added_insts a a)
Proof
  simp[lowered_returns_linked_def, added_insts_def]
QED

Theorem linked_current_suffix[local]:
  b.cs_blocks = a.cs_blocks /\ b.cs_current_insts = a.cs_current_insts ++ xs ==>
  added_insts a b = xs
Proof
  simp[added_insts_def, state_insts_def, all_blocks_def, FLAT_APPEND,
       rich_listTheory.DROP_APPEND]
QED

Theorem linked_alloca_last[local]:
  EVERY (\i. i.inst_opcode <> RETURN) xs /\
  MEM (mk_inst id opc ops [buf]) xs /\
  (opc = DALLOCA \/ (opc = ALLOCA /\ ?w. ops = [Lit w] /\
    (w = 32w ==> ?n. len = Lit n /\ w2n n <= 32))) ==>
  lowered_returns_linked (xs ++ [mk_inst rid RETURN [Var buf; len] []])
Proof
  simp[lowered_returns_linked_def, EVERY_MEM, MEM_APPEND, mk_inst_def] >>
  rpt strip_tac
  >- metis_tac[] >>
  qexists_tac `mk_inst id opc ops [buf]` >> gvs[mk_inst_def] >> metis_tac[]
QED

Theorem linked_raw_last[local]:
  EVERY (\i. i.inst_opcode <> RETURN) xs /\
  MEM (mk_inst id ALLOCA [Lit w] [buf]) xs ==>
  lowered_returns_linked
    (xs ++ [mk_inst lid MLOAD [Var buf] [len];
            mk_inst oid ADD [Var buf; Lit 32w] [off];
            mk_inst rid RETURN [Var off; Var len] []])
Proof
  simp[lowered_returns_linked_def, EVERY_MEM, MEM_APPEND, mk_inst_def] >>
  rpt strip_tac
  >- metis_tac[] >>
  gvs[] >> qexists_tac `mk_inst oid ADD [Var buf; Lit 32w] [off]` >> simp[mk_inst_def] >>
  qexists_tac `mk_inst id ALLOCA [Lit w] [buf]` >> simp[mk_inst_def]
QED

fun linked_plain a b opn =
  sg (`loweringShapeDefs$plain_operand (K T) ` @ b @ ` ` @ opn)
  >- (match_mp_tac (Q.SPECL [`T`,`compiler_label`,a,b,opn]
          (Q.INST [`VP` |-> `K T`] plain_operand_mono_mode)) >> simp[]);

fun linked_copy args a b =
  linked_stmt_shape (CONJUNCT1 compile_typed_copy_shape_mode) (args @ [`T`])
    [a,`()`,b] >>
  linked_internal a b;

val linked_straight_line =
  simp[compile_external_return_def, compile_alloc_buffer_def, emit_op_def,
       emit_void_def, emit_inst_def, fresh_id_def, fresh_var_def, emit_def,
       comp_bind_def, comp_ignore_bind_def, comp_return_def, LET_THM] >>
  rpt strip_tac >> gvs[];

Theorem fits_unbounded[local]:
  arg_type_fits t u /\ is_inf_bytestring_type t ==> u = t
Proof
  strip_tac >>
  `t = BaseT StringInfT \/ t = BaseT BytesInfT` by
    (Cases_on `t` >> fs[vyperTypeSystemTheory.is_inf_bytestring_type_def] >>
     Cases_on `b` >> fs[vyperTypeSystemTheory.is_inf_bytestring_type_def]) >>
  gvs[] >> Cases_on `u` >> fs[vyperTypeSystemTheory.arg_type_fits_def] >>
  Cases_on `b` >> fs[vyperTypeSystemTheory.arg_type_fits_def]
QED

Triviality linked_safe_add:
  compile_safe_add x y (BaseT (UintT 256)) s = (v,t) ==>
  cs_extends s t /\ EVERY (\i. i.inst_opcode <> RETURN) (added_insts s t)
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`x`,`y`,`BaseT (UintT 256)`,`s`,`v`,`t`] arithmeticPropsTheory.compile_safe_add_unsigned_256_shape) >>
  simp[type_bits_def,is_signed_type_def] >> strip_tac >>
  conj_tac >- (rw[cs_extends_def] >> qexists_tac `[]` >> simp[]) >>
  mp_tac (Q.INST [`x` |-> `x`,`y` |-> `y`,`P` |-> `\opc. opc <> RETURN`,
    `prefix_len` |-> `LENGTH (state_insts s)`, `ty` |-> `BaseT (UintT 256)`]
    ctorCallFreeOpsTheory.outcomes_free_safe_add_sub_suffix) >>
  simp[ctorCallFreeRulesTheory.state_inst_suffix_def,added_insts_def,
       rich_listTheory.DROP_LENGTH_NIL]
QED

Triviality linked_dynamic:
  compile_external_inf_return val_op info s = ((),t) ==>
  cs_extends s t /\ lowered_returns_linked (added_insts s t)
Proof
  simp[compile_external_inf_return_def,compile_bytestring_rounded_len_def,
       compile_alloc_dynamic_def,comp_bind_def,comp_ignore_bind_def,comp_return_def] >>
  rpt (pairarg_tac >> fs[comp_bind_def,comp_ignore_bind_def,comp_return_def,LET_THM]) >> strip_tac >> gvs[] >>
  rename1 `compile_abi_encode_to_buf buf_op val_op info bufst = (encoded_len,encst)` >>
  rename1 `emit_op DALLOCA [sz] sizest = (buf_op,bufst)` >>
  mp_tac (Q.SPECL [`buf_op`,`val_op`,`info`,`bufst`] (CONJUNCT1 (CONJUNCT2 ci_mono_compile_abi_encode))) >>
  mp_tac (Q.INST [`P` |-> `\opc. opc <> RETURN`, `prefix_len` |-> `LENGTH (state_insts bufst)`]
    (CONJUNCT1 (CONJUNCT2 ctorCallFreeABIEncodeTheory.outcomes_free_abi_encode))) >>
  disch_then (qspecl_then [`buf_op`,`val_op`,`info`,`bufst`] mp_tac) >>
  simp[ctorCallFreeRulesTheory.state_inst_suffix_def,rich_listTheory.DROP_LENGTH_NIL,
       added_insts_def] >> strip_tac >> strip_tac >>
  rewrite_tac [added_insts_def] >> fs[GSYM added_insts_def] >> imp_res_tac linked_safe_add >>
  imp_res_tac added_insts_emit_op >> drule added_insts_emit_void >> strip_tac >>
  drule added_insts_emit_inst >> strip_tac >> fs[ci_mono_def] >>
  rpt (qpat_x_assum `cs_extends s mid` (fn th =>
    first_assum (fn next =>
      let val pair = CONJ th next
          val grow = MATCH_MP (SPEC_ALL cs_extends_trans) pair
          val join = MATCH_MP added_insts_append pair
      in assume_tac grow >> assume_tac join end))) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  asm_rewrite_tac [] >>
  match_mp_tac (Q.INST [`id` |-> `sizest.cs_next_id`, `opc` |-> `DALLOCA`,
    `ops` |-> `[sz]`] linked_alloca_last) >> simp[EVERY_APPEND,MEM_APPEND,mk_inst_def]
QED

Theorem o2_lowered_return_some_linked:
  !static cenv lctx ty e st x st'.
    ~supported_expr_exists (expr_shape_root_mode static) e /\
    loweringShapeDefs$shape_state st /\
    loweringShapeProps$cenv_shape_mode_ok (\v. T) static st cenv /\
    cenv.ce_return_pc = NONE /\
    cenv_return_bound_ok cenv ty /\
    compile_stmt cenv lctx ty (Return (SOME e)) st = (x,st') ==>
    lowered_returns_linked (added_insts st st')
Proof
  rpt gen_tac >> Cases_on `x` >> strip_tac >>
  `loweringShapeProps$cenv_shape_mode_ok (K T) static st cenv` by
    simp[combinTheory.K_DEF] >>
  qpat_x_assum `compile_stmt _ _ _ _ _ = _` mp_tac >>
  PURE_ONCE_REWRITE_TAC[compile_stmt_def] >>
  PURE_ONCE_REWRITE_TAC[comp_bind_def] >>
  Cases_on `lower_value compile_expr cenv ty e st` >>
  rename1 `lower_value compile_expr cenv ty e st = (val_op,val_end)` >>
  PURE_ASM_REWRITE_TAC[pairTheory.ELIM_UNCURRY, pairTheory.FST, pairTheory.SND,
    LET_THM, optionTheory.option_case_def] >>
  linked_stmt_shape lower_value_shape_mode [`cenv`,`ty`,`e`,`T`]
    [`st`,`val_op`,`val_end`] >>
  linked_internal `st` `val_end` >>
  Cases_on `is_inf_bytestring_type ty`
  >- (Cases_on `cenv.ce_raw_return`
      >- cheat (* unbounded byte string, raw return *) >>
      simp[comp_ignore_bind_def,comp_bind_def] >> pairarg_tac >> simp[] >>
      rename1 `compile_return_unlock cenv val_end = (u,unlocked)` >>
      Cases_on `u` >> strip_tac >>
      `shape_mode_stable (K T) static (λs. T)` by simp[shape_mode_stable_def] >>
      linked_stmt_shape compile_return_unlock_shape_mode [`T`,`cenv`,`λs. T`]
        [`val_end`,`()`,`unlocked`] >>
      linked_internal `val_end` `unlocked` >>
      drule linked_dynamic >> strip_tac >>
      `cs_extends st st' /\ lowered_returns_linked (added_insts st st')` suffices_by simp[] >>
      linked_segments `st` `st'` [`unlocked`,`val_end`]) >>
  qpat_assum `~is_inf_bytestring_type ty`
    (fn th => PURE_REWRITE_TAC [th, boolTheory.COND_CLAUSES]) >>
  qabbrev_tac `prim = is_word_type ty` >>
  qabbrev_tac `src_ty = lowered_value_type cenv e` >>
  qabbrev_tac `use_layout = (~cenv.ce_raw_return /\ ~prim /\ src_ty <> ty /\
      vyperTypeSystem$arg_type_fits src_ty ty)` >>
  qabbrev_tac `normalize = (~prim /\
      ~(is_bytestring_type ty /\ is_bytestring_type src_ty) /\
      src_ty <> ty /\ ~use_layout)` >>
  qabbrev_tac `sz = type_memory_bytes cenv ty` >>
  qabbrev_tac `nr = FST cenv.ce_nonreentrant` >>
  qabbrev_tac `key = FST (SND cenv.ce_nonreentrant)` >>
  qabbrev_tac `transient = FST (SND (SND cenv.ce_nonreentrant))` >>
  qabbrev_tac `view = SND (SND (SND cenv.ce_nonreentrant))` >>
  qmatch_goalsub_abbrev_tac `comp_bind norm_action _ val_end` >>
  Cases_on `norm_action val_end` >>
  rename1 `norm_action val_end = (ret_op,norm_end)` >>
  ONCE_REWRITE_TAC[comp_bind_def] >>
  asm_simp_tac bool_ss [pairTheory.ELIM_UNCURRY, LET_THM] >>
  `shape_state norm_end /\ loweringShapeDefs$plain_operand (K T) norm_end ret_op /\
   cs_extends val_end norm_end /\ lowered_returns_linked (added_insts val_end norm_end)` by
    (qpat_x_assum `norm_action val_end = _` mp_tac >>
     Cases_on `normalize` >>
     asm_simp_tac bool_ss [Abbr `norm_action`]
     >| [ALL_TAC, simp[comp_return_def, cs_extends_refl, added_insts_def,
                      lowered_returns_linked_def]] >>
     Cases_on `compile_alloc_buffer sz val_end` >>
     rename1 `compile_alloc_buffer sz val_end = (buf,alloc_end)` >>
     Cases_on `compile_store_memory_typed cenv buf.buf_operand ty val_op src_ty alloc_end` >>
     rename1 `compile_store_memory_typed _ _ _ _ _ alloc_end = (copy_res,copy_end)` >>
     PURE_ASM_REWRITE_TAC[comp_bind_def, comp_ignore_bind_def, comp_return_def,
       pairTheory.ELIM_UNCURRY, pairTheory.FST, pairTheory.SND, LET_THM] >>
     strip_tac >>
     linked_stmt_shape compile_alloc_buffer_shape_mode [`sz`,`T`]
       [`val_end`,`buf`,`alloc_end`] >>
     linked_internal `val_end` `alloc_end` >>
     linked_plain `val_end` `alloc_end` `val_op` >>
     linked_copy [`cenv`,`buf.buf_operand`,`ty`,`val_op`,`src_ty`]
       `alloc_end` `copy_end` >>
     linked_plain `alloc_end` `copy_end` `buf.buf_operand` >>
     `cs_extends val_end copy_end /\ lowered_returns_linked (added_insts val_end copy_end)` by
       linked_segments `val_end` `copy_end` [`alloc_end`] >>
     gvs[comp_bind_def, comp_ignore_bind_def, comp_return_def, LET_THM,
         pairTheory.ELIM_UNCURRY, cs_extends_refl]) >>
  Cases_on `cenv.ce_raw_return` >> simp[]
  >- (qabbrev_tac `raw_ty =
        if ~prim /\ (~is_bytestring_type ty \/ ~is_bytestring_type src_ty) /\ src_ty <> ty
        then ty else src_ty` >>
      Cases_on `(if nr then compile_nonreentrant_unlock key transient view else comp_return ()) norm_end` >>
      rename1 `_ norm_end = (unlock_res,unlock_end)` >> Cases_on `unlock_res` >>
      ONCE_REWRITE_TAC[comp_ignore_bind_def] >>
      asm_simp_tac bool_ss [comp_bind_def, pairTheory.ELIM_UNCURRY, LET_THM] >>
      `shape_state unlock_end /\ loweringShapeDefs$plain_operand (K T) unlock_end ret_op /\
       cs_extends norm_end unlock_end /\ lowered_returns_linked (added_insts norm_end unlock_end)` by
        (qpat_x_assum `(if nr then _ else _) norm_end = _` mp_tac >>
         IF_CASES_TAC
         >- (strip_tac >> linked_stmt_shape compile_nonreentrant_unlock_shape_mode
               [`T`,`compiler_label`,`key`,`transient`,`view`] [`norm_end`,`()`,`unlock_end`] >>
             linked_internal `norm_end` `unlock_end` >>
             linked_plain `norm_end` `unlock_end` `ret_op` >> simp[]) >>
         simp[comp_return_def, cs_extends_refl] >> strip_tac >> gvs[]) >>
      Cases_on `compile_alloc_buffer sz unlock_end` >>
      rename1 `compile_alloc_buffer sz unlock_end = (raw_buf,raw_alloc)` >>
      Cases_on `compile_store_memory_typed cenv raw_buf.buf_operand ty ret_op raw_ty raw_alloc` >>
      rename1 `compile_store_memory_typed _ _ _ _ _ raw_alloc = (raw_res,raw_end)` >>
      asm_simp_tac bool_ss [comp_bind_def, comp_ignore_bind_def, pairTheory.ELIM_UNCURRY, LET_THM] >>
      strip_tac >> fs[pairTheory.FST, pairTheory.SND] >>
      linked_stmt_shape compile_alloc_buffer_shape_mode [`sz`,`T`]
        [`unlock_end`,`raw_buf`,`raw_alloc`] >>
      linked_internal `unlock_end` `raw_alloc` >>
      linked_plain `unlock_end` `raw_alloc` `ret_op` >>
      linked_copy [`cenv`,`raw_buf.buf_operand`,`ty`,`ret_op`,`raw_ty`] `raw_alloc` `raw_end` >>
      drule added_insts_allocate >> strip_tac >>
      rename1 `raw_buf.buf_operand = Var buf_name` >>
      `st'.cs_blocks = raw_end.cs_blocks` by
        (qpat_x_assum `compile_external_return _ _ T _ _ F _ _ _ _ = _` mp_tac >>
         linked_straight_line) >>
      mp_tac (Q.SPECL [`Var buf_name`,`prim`,`cenv.ce_ret_enc_info`,
        `cenv.ce_max_return_size`,`F`,`key`,`transient`,`view`,`raw_end`,`()`,`st'`]
        compile_external_return_raw_mem_parts) >>
      impl_tac
      >- (qpat_x_assum `compile_external_return _ _ T _ _ F _ _ _ _ = _` mp_tac >>
          qpat_assum `raw_buf.buf_operand = Var buf_name`
            (fn eq => qpat_assum `compile_store_memory_typed _ _ _ _ _ raw_alloc = _`
              (assume_tac o REWRITE_RULE [eq])) >>
          asm_rewrite_tac [pairTheory.FST, pairTheory.SND]) >>
      simp[] >> strip_tac >>
      drule_all linked_current_suffix >> strip_tac >>
      `cs_extends unlock_end raw_end` by metis_tac[cs_extends_trans] >>
      `added_insts unlock_end raw_end = added_insts unlock_end raw_alloc ++ added_insts raw_alloc raw_end` by
        (match_mp_tac added_insts_append >> simp[]) >>
      `added_insts unlock_end st' = added_insts unlock_end raw_end ++ added_insts raw_end st'` by
        (match_mp_tac added_insts_append >> simp[]) >>
      `cs_extends unlock_end st' /\ lowered_returns_linked (added_insts unlock_end st')` by
        (conj_tac >- metis_tac[cs_extends_trans] >>
         asm_rewrite_tac [] >>
         match_mp_tac (Q.INST [`id` |-> `unlock_end.cs_next_id`, `w` |-> `n2w sz`]
           linked_raw_last) >> simp[EVERY_APPEND, mk_inst_def]) >>
      `cs_extends st st' /\ lowered_returns_linked (added_insts st st')` suffices_by simp[] >>
      linked_segments `st` `st'` [`unlock_end`,`norm_end`,`val_end`]) >>
  strip_tac >>
  drule compile_external_return_unlock >> strip_tac >>
  rename1 `(if nr then _ else _) norm_end = ((),ready)` >>
  qmatch_asmsub_abbrev_tac
    `compile_external_return (SOME ret_op) prim F info max_size F _ _ _ ready` >>
  `shape_state ready /\ loweringShapeDefs$plain_operand (K T) ready ret_op /\
   cs_extends norm_end ready /\ lowered_returns_linked (added_insts norm_end ready)` by
    (qpat_x_assum `(if nr then _ else _) norm_end = _` mp_tac >>
     IF_CASES_TAC
     >- (strip_tac >> linked_stmt_shape compile_nonreentrant_unlock_shape_mode
           [`T`,`compiler_label`,`key`,`transient`,`view`] [`norm_end`,`()`,`ready`] >>
         linked_internal `norm_end` `ready` >>
         linked_plain `norm_end` `ready` `ret_op` >> simp[]) >>
     simp[comp_return_def, cs_extends_refl] >> strip_tac >> gvs[]) >>
  `cs_extends ready st' /\ lowered_returns_linked (added_insts ready st')` by
    (Cases_on `prim`
     >- (`st'.cs_blocks = ready.cs_blocks` by
           (qpat_x_assum `compile_external_return _ T F _ _ F _ _ _ _ = _` mp_tac >>
            linked_straight_line) >>
         drule compile_external_return_word_parts >> simp[] >> strip_tac >>
         `cs_extends ready st'` by
           (mp_tac (Q.SPECL [`SOME ret_op`,`T`,`F`,`info`,`max_size`,`F`,`key`,
             `transient`,`view`,`ready`] (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 ci_mono_return_helpers)))) >>
            simp[ci_mono_def]) >>
         drule_all linked_current_suffix >>
         simp[lowered_returns_linked_def, mk_inst_def] >> rpt strip_tac >>
         qexists_tac `mk_inst ready.cs_next_id ALLOCA [Lit 32w] [v]` >> gvs[mk_inst_def, arithmeticTheory.MOD_LESS_EQ]) >>
     `~is_word_type ty` by
       (qpat_assum `Abbrev (F <=> is_word_type ty)` mp_tac >>
        simp[markerTheory.Abbrev_def]) >>
     `n2w max_size = (32w:bytes32) ==> info = AbiCopy max_size` by
       (qpat_x_assum `cenv_return_bound_ok cenv ty` mp_tac >>
        simp[cenv_return_bound_ok_def] >> strip_tac >>
        Cases_on `src_ty <> ty /\ arg_type_fits src_ty ty`
        >- (`~is_inf_bytestring_type src_ty` by metis_tac[fits_unbounded] >>
            qpat_x_assum `!c. _`
              (qspec_then `update_cenv_ret_abi cenv src_ty` mp_tac) >>
            simp[return_source_abi_fields, Abbr `info`, Abbr `max_size`] >>
            disch_then match_mp_tac >> disj2_tac >> qexists_tac `src_ty` >> simp[]) >>
        qpat_x_assum `!c. _` (qspec_then `cenv` mp_tac) >>
        simp[Abbr `info`, Abbr `max_size`]) >>
     drule compile_external_return_abi_parts >> simp[] >> strip_tac >>
     rename1 `compile_alloc_buffer max_size ready = (buf,allocated)` >>
     rename1 `compile_abi_encode_to_buf buf.buf_operand ret_op info allocated = (len,encoded)` >>
     `n2w max_size = (32w:bytes32) ==> ?n. len = Lit n /\ w2n n <= 32` by
       (strip_tac >>
        `info = AbiCopy max_size` by metis_tac[] >>
        mp_tac (Q.SPECL [`ret_op`,`max_size`,`max_size`,`F`,`key`,
          `transient`,`view`,`ready`,`()`,`st'`] compile_external_return_copy_parts) >>
        impl_tac >- (simp_tac bool_ss [GSYM (ASSUME ``info = AbiCopy max_size``)] >>
                     asm_rewrite_tac []) >>
        strip_tac >>
        qpat_assum `emit_inst RETURN _ _ encoded = _`
          (strip_assume_tac o MATCH_MP (SPEC_ALL emit_inst_extends)) >>
        qpat_assum `st'.cs_current_insts = encoded.cs_current_insts ++ _`
          (mp_tac o AP_TERM ``\xs. (LAST xs).inst_operands``) >>
        qpat_assum `st'.cs_current_insts = ready.cs_current_insts ++ _`
          (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
        simp[LAST_APPEND_CONS, LAST_CONS_cond, mk_inst_def, arithmeticTheory.MOD_LESS_EQ]) >>
     linked_stmt_shape compile_alloc_buffer_shape_mode [`max_size`,`T`] [`ready`,`buf`,`allocated`] >>
     linked_internal `ready` `allocated` >>
     linked_plain `ready` `allocated` `ret_op` >>
     linked_stmt_shape (CONJUNCT1 (CONJUNCT2 compile_abi_encode_shape_mode))
       [`buf.buf_operand`,`ret_op`,`info`,`T`] [`allocated`,`len`,`encoded`] >>
     linked_internal `allocated` `encoded` >>
     drule added_insts_allocate >> strip_tac >>
     drule added_insts_emit_inst >> simp[ci_mono_def] >> strip_tac >>
     conj_tac >- metis_tac[cs_extends_trans] >>
     `cs_extends ready encoded` by metis_tac[cs_extends_trans] >>
     `added_insts ready st' = added_insts ready encoded ++ added_insts encoded st'` by
       (match_mp_tac added_insts_append >> simp[]) >>
     `added_insts ready encoded = added_insts ready allocated ++ added_insts allocated encoded` by
       (match_mp_tac added_insts_append >> simp[]) >>
     asm_rewrite_tac [] >>
     match_mp_tac (Q.INST [`id` |-> `ready.cs_next_id`, `ops` |-> `[Lit (n2w max_size)]`, `opc` |-> `ALLOCA`]
       linked_alloca_last) >> simp[MEM_APPEND, EVERY_APPEND, mk_inst_def]) >>
  `cs_extends st st' /\ lowered_returns_linked (added_insts st st')` suffices_by simp[] >>
  linked_segments `st` `st'` [`ready`,`norm_end`,`val_end`]
QED

(* The links name no mode, and the free mode also lowers unbounded returns. *)
Theorem linked_free_mode:
  !mode. ?static. (static ==> mode) /\
    (!t. static ==> ~is_inf_bytestring_type t) /\
    (!st cenv. loweringShapeProps$cenv_shape_mode_ok (\v. T) mode st cenv ==>
               loweringShapeProps$cenv_shape_mode_ok (K T) static st cenv) /\
    (!ss. ~supported_stmts_expr_exists (expr_shape_root_mode mode) ss ==>
          ~supported_stmts_expr_exists (expr_shape_root_mode static) ss)
Proof
  gen_tac >> qexists_tac `F` >>
  `expr_shape_root_mode F = (\e. F)` by simp[FUN_EQ_THM, expr_shape_root_mode_def] >>
  simp[supportedStmtTraverseFalseTheory.supported_stmt_exists_false] >>
  simp[cenv_shape_mode_ok_def, EVERY_MEM, combinTheory.K_DEF,
       supportedTraverseFalseTheory.supported_exists_false] >>
  rpt strip_tac >> res_tac
QED

Theorem o2_lowered_returns_linked:
  (!static cenv lctx ty ss st x st'.
    ~supported_stmts_expr_exists (expr_shape_root_mode static) ss /\
    (static ==> ~EXISTS stmt_has_extend ss) /\
    loweringShapeDefs$shape_state st /\
    loweringShapeProps$cenv_shape_mode_ok (\v. T) static st cenv /\
    loop_ctx_shape_ok lctx /\
    (stmts_valued_return ss ==> cenv_return_bound_ok cenv ty) /\
    compile_stmts cenv lctx ty ss st = (x,st') ==>
    lowered_returns_linked (added_insts st st')) /\
  (!rt cap imm st x st'.
    compile_constructor_epilogue rt cap imm st = (x,st') ==>
    lowered_returns_linked (added_insts st st'))
Proof
  conj_tac
  >- (gen_tac >> rename1 `expr_shape_root_mode mode` >>
      qspec_then `mode` strip_assume_tac linked_free_mode >>
      `(!cenv lctx ty stmt st x st'.
         ~supported_stmt_expr_exists (expr_shape_root_mode static) stmt /\
         (static ==> ~stmt_has_extend stmt) /\
         shape_state st /\ loweringShapeProps$cenv_shape_mode_ok (K T) static st cenv /\
         loop_ctx_shape_ok lctx /\ cenv.ce_return_pc = NONE /\
         (stmt_valued_return stmt ==> cenv_return_bound_ok cenv ty) /\
         compile_stmt cenv lctx ty stmt st = (x,st') ==>
         lowered_returns_linked (added_insts st st')) /\
       (!cenv lctx ty ss st x st'.
         ~supported_stmts_expr_exists (expr_shape_root_mode static) ss /\
         (static ==> ~EXISTS stmt_has_extend ss) /\
         shape_state st /\ loweringShapeProps$cenv_shape_mode_ok (K T) static st cenv /\
         loop_ctx_shape_ok lctx /\ cenv.ce_return_pc = NONE /\
         (stmts_valued_return ss ==> cenv_return_bound_ok cenv ty) /\
         compile_stmts cenv lctx ty ss st = (x,st') ==>
         lowered_returns_linked (added_insts st st'))` by
        (ho_match_mp_tac compile_stmt_ind >> rpt conj_tac >> rpt gen_tac >>
         simp[supported_stmt_expr_exists_def, supported_assignment_exists_def,
              supported_iterator_exists_def, supported_assert_exists_def,
              supported_raise_exists_def, supported_expr_exists_def, stmt_has_extend_def,
              compileVyperTheory.stmt_valued_return_def, DISJ_IMP_THM] >>
         rpt strip_tac >> fs[IMP_CONJ_THM]
         >>~- ([`compile_stmt _ _ _ (Return NONE) _ = _`],
            irule lowered_returns_linked_no_return >>
            rename1 `compile_stmt ce lc rt (Return NONE) a = ((),b)` >>
            match_mp_tac (Q.SPECL [`ce`,`lc`,`rt`,`a`,`()`,`b`]
              o2_lowered_return_none_no_return) >> simp[])
         >>~- ([`compile_stmt _ _ _ (Return (SOME _)) _ = _`],
            rename1 `compile_stmt ce lc rt (Return (SOME e)) a = ((),b)` >>
            match_mp_tac (Q.SPECL [`static`,`ce`,`lc`,`rt`,`e`,`a`,`()`,`b`]
              o2_lowered_return_some_linked) >> fs[combinTheory.K_DEF])
         >>~- ([`compile_stmt _ _ _ (If _ _ _) _ = _`], rename1 `compile_stmt cenv lctx ty (If cond yes no) st = ((),st')` >>
            drule (iffLR compile_if_cut) >> rpt strip_tac >>
            rename1 `compile_if_prefix cenv cond st = ((el,ex),prefix_end)` >>
            rename1 `compile_stmts cenv lctx ty yes prefix_end = ((),yes_end)` >>
            rename1 `compile_if_trailer ex (SOME el) yes_end = ((),else_start)` >>
            rename1 `compile_stmts cenv lctx ty no else_start = ((),else_end)` >>
            `cs_extends st prefix_end /\ lowered_returns_linked (added_insts st prefix_end)` by
              (match_mp_tac (Q.INST [`cond` |-> `cond`, `ce` |-> `cenv`,
                 `el` |-> `el`, `ex` |-> `ex`] linked_if_prelude) >> simp[]) >>
            linked_run_shape
              (Q.INST [`VP` |-> `K T`,`ce` |-> `cenv`] compile_if_prefix_shape)
              [`st`,`(el,ex)`,`prefix_end`] >>
            linked_stmt_progress (CONJUNCT2 compile_stmt_shape_mode)
              [`cenv`,`lctx`,`ty`,`yes`] `prefix_end` `yes_end` >>
            `lowered_returns_linked (added_insts prefix_end yes_end)` by
              (first_x_assum irule >> simp[]) >>
            linked_env_progress `IS_SOME cenv.ce_return_pc` `prefix_end` `yes_end` `cenv` >>
            linked_if_trailer `yes_end` `else_start` `SOME el` >>
            linked_env_progress `T` `yes_end` `else_start` `cenv` >>
            linked_stmt_progress (CONJUNCT2 compile_stmt_shape_mode)
              [`cenv`,`lctx`,`ty`,`no`] `else_start` `else_end` >>
            `lowered_returns_linked (added_insts else_start else_end)` by
              (qpat_assum `!a b. shape_state a /\ _ /\ compile_stmts _ _ _ no a = _ ==> _` irule >> simp[]) >>
            Cases_on `~block_is_terminated yes_end \/ ~block_is_terminated else_end` >>
            fs[] >>
            FIRST [linked_if_trailer `else_end` `st'` `SOME ex`,
                   linked_if_trailer `else_end` `st'` `NONE`] >>
            `cs_extends st st' /\ lowered_returns_linked (added_insts st st')`
              suffices_by simp[] >>
            linked_segments `st` `st'` [`else_end`,`else_start`,`yes_end`,`prefix_end`])
         >>~- ([`compile_stmt _ _ _ (For _ _ (Range _ _) _ _) _ = _`], rename1 `compile_stmt cenv lctx ty (For id fty (Range start_e end_e) bound loop_body)
                     st = ((),st')` >>
            linked_for_open range_loop_split
              `compile_for_range_prefix cenv id fty start_e end_e bound` >>
            linked_for_prefix range_loop_prefix_shape >>
            `cenv_return_bound_ok env ty <=> cenv_return_bound_ok cenv ty` by
              (irule o2M2vReturnBoundHeadersScratchTheory.cenv_return_bound_ok_frame >>
               linked_for_return_fields) >>
            linked_for_close)
         >>~- ([`compile_stmt _ _ _ (For _ _ (Array _) _ _) _ = _`], rename1 `compile_stmt cenv lctx ty (For id fty (Array arr_e) bound loop_body)
                     st = ((),st')` >>
            linked_for_open array_loop_split
              `compile_for_array_prefix cenv id fty arr_e bound loop_body` >>
            linked_for_prefix array_loop_prefix_shape >>
            `cenv_return_bound_ok env ty <=> cenv_return_bound_ok cenv ty` by
              (irule o2M2vReturnBoundHeadersScratchTheory.cenv_return_bound_ok_frame >>
               linked_for_return_fields) >>
            linked_for_close)
         >>~- ([`compile_stmts _ _ _ [] _ = _`], qpat_x_assum `compile_stmts _ _ _ [] _ = _` mp_tac >>
            simp[Once compile_stmt_def, comp_return_def, added_insts_def,
                 lowered_returns_linked_def])
         >>~- ([`compile_stmts _ _ _ (_::_) _ = _`], rename1 `compile_stmts cenv lctx ty (s::ss) st = ((),st')` >>
            qpat_x_assum `compile_stmts _ _ _ (_::_) _ = _` mp_tac >>
            simp[Once compile_stmt_def, comp_get_def, comp_bind_def,
                 comp_ignore_bind_def, comp_return_def] >>
            IF_CASES_TAC
            >- simp[comp_return_def, added_insts_def, lowered_returns_linked_def] >>
            Cases_on `declare_stmt_local cenv s st` >>
            rename1 `declare_stmt_local cenv s st = (env,decl)` >>
            Cases_on `compile_stmt env lctx ty s decl` >>
            rename1 `compile_stmt env lctx ty s decl = (stmt_result,mid)` >>
            Cases_on `stmt_result` >>
            asm_simp_tac bool_ss [comp_bind_def, comp_ignore_bind_def, LET_THM,
              pairTheory.ELIM_UNCURRY, pairTheory.FST, pairTheory.SND] >> strip_tac >>
            linked_stmt_shape declare_stmt_local_shape_mode [`T`,`cenv`,`s`]
              [`st`,`env`,`decl`] >>
            `cenv_return_bound_ok env ty <=> cenv_return_bound_ok cenv ty` by
              (irule o2M2vReturnBoundHeadersScratchTheory.cenv_return_bound_ok_frame >>
               drule (cj 2 o2M2vReturnBoundHeadersScratchTheory.o2_return_fields_kept) >> simp[]) >>
            linked_internal `st` `decl` >>
            linked_stmt_progress (CONJUNCT1 compile_stmt_shape_mode)
              [`env`,`lctx`,`ty`,`s`] `decl` `mid` >>
            linked_env_progress `IS_SOME env.ce_return_pc` `decl` `mid` `env` >>
            `lowered_returns_linked (added_insts decl mid)` by
              (first_assum (fn th =>
                 qspecl_then [`st`,`env`] mp_tac th >> simp[] >>
                 disch_then (qspecl_then [`decl`,`mid`] mp_tac) >> simp[] >> NO_TAC)) >>
            linked_stmt_progress (CONJUNCT2 compile_stmt_shape_mode)
              [`env`,`lctx`,`ty`,`ss`] `mid` `st'` >>
            `lowered_returns_linked (added_insts mid st')` by
              (first_assum (fn th =>
                 qspecl_then [`st`,`env`] mp_tac th >> simp[] >>
                 disch_then (qspecl_then [`mid`,`st'`] mp_tac) >> simp[] >> NO_TAC)) >>
            `cs_extends st st' /\ lowered_returns_linked (added_insts st st')`
              suffices_by simp[] >>
            linked_segments `st` `st'` [`mid`,`decl`]) >>
           (rename1 `compile_stmt ce lc code_ty _ a = ((),b)` >>
            qmatch_asmsub_abbrev_tac `compile_stmt ce lc code_ty leaf a` >>
            `shape_mode_step (K T) static T compiler_label
               (\st. loweringShapeProps$cenv_shape_mode_ok (K T) static st ce /\ loop_ctx_shape_ok lc)
               (compile_stmt ce lc code_ty leaf) (\u st. T)` by
              (irule compile_leaf_stmt_shape_mode >>
               simp[supported_stmt_expr_exists_def, supported_raise_exists_def,
                    supported_assert_exists_def, supported_assignment_exists_def,
                    stmt_has_extend_def, Abbr `leaf`] >> gvs[]) >>
            qpat_assum `shape_mode_step _ _ T _ _ _ _`
              (fn th => linked_run_shape th [`a`,`()`,`b`]) >>
            linked_internal `a` `b` >> asm_rewrite_tac [])
         ) >>
      rpt strip_tac >> Cases_on `x` >>
      `loweringShapeProps$cenv_shape_mode_ok (K T) static st cenv` by res_tac >>
      `~supported_stmts_expr_exists (expr_shape_root_mode static) ss` by res_tac >>
      Cases_on `cenv.ce_return_pc`
      >- (first_assum (fn th =>
            qspecl_then [`cenv`,`lctx`,`ty`,`ss`,`st`,`()`,`st'`] match_mp_tac th) >>
          asm_simp_tac bool_ss [] >> metis_tac[]) >>
      linked_stmt_progress (CONJUNCT2 compile_stmt_shape_mode)
        [`cenv`,`lctx`,`ty`,`ss`] `st` `st'` >>
      linked_internal `st` `st'` >> asm_rewrite_tac []) >>
  rpt gen_tac >> Cases_on `x` >> strip_tac >>
  `same_blocks st st'` by
    (qpat_x_assum `compile_constructor_epilogue _ _ _ _ = _` mp_tac >>
     simp[compile_constructor_epilogue_def, compile_alloc_buffer_def, LET_THM,
          comp_bind_def, comp_ignore_bind_def, comp_return_def, same_blocks_def] >>
     IF_CASES_TAC >>
     simp[emit_op_def, emit_void_def, emit_inst_def, fresh_id_def, fresh_var_def,
          emit_def, comp_bind_def, comp_ignore_bind_def, comp_return_def, LET_THM] >>
     strip_tac >> gvs[]) >>
  `added_insts st st' = emitted_insts st st'` by
    fs[same_blocks_def, added_insts_def, emitted_insts_def, state_insts_def,
       all_blocks_def, FLAT_APPEND, rich_listTheory.DROP_APPEND] >>
  Cases_on `cap = 0`
  >- (gvs[] >> drule immutableDeployExecutionTheory.compile_constructor_epilogue_zero_insts >>
      strip_tac >> simp[lowered_returns_linked_def, mk_inst_def] >>
      rpt strip_tac >>
      qexists_tac `mk_inst st.cs_next_id ALLOCA [Lit (n2w rt)] ["%" ++ toString st.cs_next_var]` >>
      gvs[mk_inst_def, wordsTheory.dimword_def, venomLayoutTheory.dimindex_256]) >>
  `0 < cap` by decide_tac >>
  drule_all immutableDeployExecutionTheory.compile_constructor_epilogue_positive_insts >>
  strip_tac >> simp[lowered_returns_linked_def, mk_inst_def] >>
  rpt strip_tac >>
  qexists_tac `mk_inst st.cs_next_id ALLOCA [Lit (n2w (rt + cap))] ["%" ++ toString st.cs_next_var]` >>
  gvs[mk_inst_def, wordsTheory.dimword_def, venomLayoutTheory.dimindex_256]
QED
