Theory loweringInvokeStagingScratch
Ancestors
  list rich_list pair arithmetic exprLowering exprLoweringProps compileEnv
  context venomInst venomExecSemantics fragFuel emitHelper emitHelperProps
  intCallResult intCallStep fragExec

Triviality stage_args_no_flags:
  compile_stage_intcall_args cfn env es [] tys =
  compile_stage_intcall_args cfn env es [] []
Proof
  Cases_on `es` >> simp[compile_stage_intcall_args_def]
QED

Triviality stage_args_no_types:
  compile_stage_intcall_args cfn env es flags [] =
  compile_stage_intcall_args cfn env es [] []
Proof
  Cases_on `es` >> Cases_on `flags` >> simp[compile_stage_intcall_args_def] >>
  rename1 `(flag:bool)::rest_flags` >> Cases_on `flag` >>
  simp[compile_stage_intcall_args_def]
QED

Triviality stage_args_append:
  !xs ys cfn env flags tys.
    compile_stage_intcall_args cfn env (xs ++ ys) flags tys =
    comp_bind (compile_stage_intcall_args cfn env xs flags tys)
      (\left. comp_bind
         (compile_stage_intcall_args cfn env ys
            (DROP (LENGTH xs) flags) (DROP (LENGTH xs) tys))
         (\right. comp_return (left ++ right)))
Proof
  Induct
  >- (simp[compile_stage_intcall_args_def, comp_bind_return, FUN_EQ_THM,
          comp_bind_def, comp_return_def] >>
      rpt gen_tac >> pairarg_tac >> simp[]) >>
  rpt gen_tac >> Cases_on `flags` >> Cases_on `tys` >>
  TRY (rename1 `(flag:bool)::rest_flags` >> Cases_on `flag`) >>
  simp[compile_stage_intcall_args_def, comp_ignore_bind_def,
       comp_bind_assoc, comp_bind_return, stage_args_no_flags,
       stage_args_no_types]
QED

Triviality stage_args_length:
  !es cfn env flags tys start ops st.
    compile_stage_intcall_args cfn env es flags tys start = (ops,st) ==>
    LENGTH ops = LENGTH es
Proof
  Induct >- simp[compile_stage_intcall_args_def, comp_return_def] >>
  rpt gen_tac >> Cases_on `flags` >> Cases_on `tys` >>
  TRY (rename1 `(flag:bool)::rest_flags` >> Cases_on `flag`) >>
  simp[compile_stage_intcall_args_def, comp_bind_def,
       comp_ignore_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> simp[]) >> rw[] >>
  first_x_assum drule >> simp[]
QED

Triviality stage_args_head:
  compile_stage_intcall_args cfn env (e::es) flags tys start = (ops,st) ==>
  ?op rest vv after_expr.
    ops = op::rest /\ cfn env (expr_type e) e start = (vv,after_expr) /\
    (if flags <> [] /\ tys <> [] /\ ~HD flags then
       ?buf after_alloc.
         compile_alloc_buffer (MAX 32 (type_memory_bytes env (HD tys)))
           after_expr = (buf,after_alloc) /\ op = buf.buf_operand
     else ?after_value. unwrap_value env vv after_expr = (op,after_value))
Proof
  Cases_on `flags` >> Cases_on `tys` >>
  TRY (rename1 `(flag:bool)::rest_flags` >> Cases_on `flag`) >>
  simp[compile_stage_intcall_args_def, comp_bind_def,
       comp_ignore_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> simp[]) >> strip_tac >> gvs[] >> metis_tac[]
QED

Triviality stage_args_at:
  compile_stage_intcall_args cfn env es flags tys begin_stage = (ops,end_stage) /\
  j < LENGTH es ==>
  ?at_arg vv after_expr.
    compile_stage_intcall_args cfn env (TAKE j es) flags tys
      begin_stage = (TAKE j ops,at_arg) /\
    cfn env (expr_type (EL j es)) (EL j es) at_arg = (vv,after_expr) /\
    (if j < LENGTH flags /\ j < LENGTH tys /\ ~EL j flags then
       ?buf after_alloc.
         compile_alloc_buffer (MAX 32 (type_memory_bytes env (EL j tys)))
           after_expr = (buf,after_alloc) /\ EL j ops = buf.buf_operand
     else ?after_value. unwrap_value env vv after_expr = (EL j ops,after_value))
Proof
  strip_tac >>
  qspecl_then [`TAKE j es`,`DROP j es`,`cfn`,`env`,`flags`,`tys`]
    (fn th => mp_tac (Q.AP_THM th `begin_stage`)) stage_args_append >>
  simp[TAKE_DROP, comp_bind_def, comp_return_def, LESS_IMP_LESS_OR_EQ] >>
  pairarg_tac >> gvs[] >>
  pairarg_tac >> gvs[] >> strip_tac >> gvs[] >>
  rename1 `compile_stage_intcall_args cfn env (TAKE j es) flags tys begin_stage = (left,at_arg)` >>
  `LENGTH left = j` by
    (qpat_assum `compile_stage_intcall_args _ _ (TAKE _ _) _ _ _ = _`
       (mp_tac o MATCH_MP stage_args_length) >> simp[LESS_IMP_LESS_OR_EQ]) >>
  `DROP j es = EL j es :: DROP (j+1) es` by metis_tac[DROP_EL_CONS] >>
  pop_assum (fn drop_eq =>
    qpat_assum `compile_stage_intcall_args _ _ (DROP j es) _ _ _ = _`
      (strip_assume_tac o MATCH_MP stage_args_head o REWRITE_RULE [drop_eq])) >>
  qexistsl_tac [`vv`,`after_expr`] >>
  Cases_on `j < LENGTH flags` >>
  fs[listTheory.TAKE_APPEND1, EL_APPEND2, HD_DROP, NOT_LESS_EQUAL]
QED

Triviality stage_args_head_alloc:
  compile_stage_intcall_args compile_expr env (e::es) (F::flags) (ty::tys)
    start = (ops,end_stage) ==>
  ?vv after_expr buf after_alloc rest.
    compile_expr env (expr_type e) e start = (vv,after_expr) /\
    compile_alloc_buffer (MAX 32 (type_memory_bytes env ty)) after_expr = (buf,after_alloc) /\
    ops = buf.buf_operand::rest /\
    cs_extends start after_expr /\ cs_extends after_expr after_alloc /\
    cs_extends after_alloc end_stage
Proof
  simp[compile_stage_intcall_args_def, comp_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> gvs[]) >> strip_tac >>
  rename1 `compile_expr env (expr_type e) e start = (vv,after_expr)` >>
  rename1 `compile_alloc_buffer _ after_expr = (buf,after_alloc)` >>
  rename1 `unwrap_value env vv after_alloc = (val_op,after_value)` >>
  `cs_extends start after_expr /\ cs_extends after_expr after_alloc` by
    metis_tac[ci_mono_def, cj 1 compile_expr_ci_mono, ci_mono_compile_alloc_buffer, SND] >>
  `!env es flags tys st. ci_mono st
       (SND (compile_stage_intcall_args compile_expr env es flags tys st))` by
    (rpt gen_tac >> irule ci_mono_compile_stage_intcall_args >>
     simp[cj 1 compile_expr_ci_mono]) >>
  `!env ty val_op buf vv st. ci_mono st (SND
      ((if is_word_type ty then emit_void MSTORE [buf; val_op]
        else if (case ty of BaseT (BytesT (Dynamic _)) => T | BaseT (StringT _) => T | _ => F)
             then comp_ignore_bind (compile_store_bytestring val_op buf) (comp_return ())
        else compile_store_memory env val_op buf ty (vv_type vv)) st))` by
    (rpt gen_tac >> IF_CASES_TAC >> simp[ci_mono_emit_void] >>
     IF_CASES_TAC >> simp[ci_mono_compile_store_memory] >>
     ho_match_mp_tac ci_mono_ignore_bind >>
     simp[ci_mono_compile_store_bytestring, ci_mono_comp_return]) >>
  qpat_x_assum `comp_ignore_bind _ _ after_value = _` mp_tac >>
  simp[comp_ignore_bind_def, comp_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> gvs[]) >> strip_tac >> gvs[] >>
  rename1 `compile_stage_intcall_args compile_expr env es flags tys after_store = (_,after_tail)` >>
  `ci_mono after_alloc after_value` by
    (mp_tac (Q.SPECL [`env`, `vv`, `after_alloc`] ci_mono_unwrap_value) >> simp[]) >>
  `ci_mono after_value after_store` by
    (qpat_x_assum `!env ty val_op buf vv st. _`
       (qspecl_then [`env`, `ty`, `val_op`, `buf.buf_operand`, `vv`, `after_value`] mp_tac) >>
     fs[comp_ignore_bind_def]) >>
  `ci_mono after_store after_tail` by
    (qpat_x_assum `!env es flags tys st. _`
       (qspecl_then [`env`, `es`, `flags`, `tys`, `after_store`] mp_tac) >>
     simp[]) >>
  fs[ci_mono_def] >> metis_tac[cs_extends_trans]
QED

Theorem stage_args_alloc_at:
  compile_stage_intcall_args compile_expr env es flags tys begin_stage = (ops,end_stage) /\
  fn_has_code begin_stage end_stage func /\
  j < LENGTH es /\ j < LENGTH flags /\ j < LENGTH tys /\ ~EL j flags ==>
  ?at_arg vv after_expr buf after_alloc.
    compile_stage_intcall_args compile_expr env (TAKE j es) flags tys
      begin_stage = (TAKE j ops,at_arg) /\
    compile_expr env (expr_type (EL j es)) (EL j es) at_arg = (vv,after_expr) /\
    compile_alloc_buffer (MAX 32 (type_memory_bytes env (EL j tys)))
      after_expr = (buf,after_alloc) /\
    EL j ops = buf.buf_operand /\ fn_has_code after_expr after_alloc func
Proof
  strip_tac >>
  qspecl_then [`TAKE j es`,`DROP j es`,`compile_expr`,`env`,`flags`,`tys`]
    (fn th => mp_tac (Q.AP_THM th `begin_stage`)) stage_args_append >>
  simp[TAKE_DROP, comp_bind_def, comp_return_def, LESS_IMP_LESS_OR_EQ] >>
  pairarg_tac >> gvs[] >>
  pairarg_tac >> gvs[] >> strip_tac >> gvs[] >>
  rename1 `compile_stage_intcall_args compile_expr env (TAKE j es) flags tys begin_stage = (left,at_arg)` >>
  `LENGTH left = j` by
    (qpat_assum `compile_stage_intcall_args _ _ (TAKE _ _) _ _ _ = _`
       (mp_tac o MATCH_MP stage_args_length) >> simp[LESS_IMP_LESS_OR_EQ]) >>
  `DROP j es = EL j es :: DROP (j+1) es /\
     DROP j flags = F :: DROP (j+1) flags /\
     DROP j tys = EL j tys :: DROP (j+1) tys` by
    (rpt conj_tac
     >- (qspecl_then [`es`, `j`] mp_tac DROP_EL_CONS >> simp[])
     >- (qspecl_then [`flags`, `j`] mp_tac DROP_EL_CONS >> simp[])
     >- (qspecl_then [`tys`, `j`] mp_tac DROP_EL_CONS >> simp[])) >>
  qpat_x_assum `compile_stage_intcall_args compile_expr env (DROP j es) _ _ at_arg = _` mp_tac >>
  asm_rewrite_tac[] >>
  disch_then (strip_assume_tac o MATCH_MP stage_args_head_alloc) >>
  `ci_mono begin_stage at_arg` by
    (qpat_assum `compile_stage_intcall_args _ _ (TAKE _ _) _ _ _ = _`
       (fn eq => mp_tac (Q.SPECL [`compile_expr`, `env`, `TAKE j es`, `flags`, `tys`, `begin_stage`]
          ci_mono_compile_stage_intcall_args) >> simp[eq, cj 1 compile_expr_ci_mono])) >>
  qexistsl_tac [`vv`, `after_expr`, `buf`, `after_alloc`] >>
  simp[TAKE_APPEND1, EL_APPEND2] >>
  irule fn_has_code_mid >> fs[ci_mono_def] >> metis_tac[cs_extends_trans]
QED

Triviality fresh_vars_keeps_insts:
  !n st outs mid.
    fresh_vars n st = (outs,mid) ==> mid.cs_current_insts = st.cs_current_insts
Proof
  Induct >> simp[fresh_vars_def, comp_return_def, comp_bind_def, fresh_var_def] >>
  rpt gen_tac >> pairarg_tac >> simp[] >> strip_tac >> gvs[] >>
  first_x_assum drule >> simp[]
QED

Triviality decoded_multi_invoke:
  emit_multi_op INVOKE (Label label :: ops) n st = (outs,mid) ==>
  ?inst. MEM inst (emitted_insts st mid) /\ decode_invoke inst = SOME (label,ops)
Proof
  simp[emit_multi_op_def, comp_bind_def] >>
  pairarg_tac >> simp[] >>
  drule_then assume_tac fresh_vars_keeps_insts >>
  simp[emit_inst_def, fresh_id_def, emit_def, comp_ignore_bind_def,
       comp_bind_def, comp_return_def,
       emitted_insts_def, DROP_LENGTH_APPEND, mk_inst_def, decode_invoke_def] >>
  strip_tac >> gvs[DROP_LENGTH_APPEND]
QED

Triviality decoded_void_invoke:
  emit_void INVOKE (Label label :: ops) st = (u,mid) ==>
  ?inst. MEM inst (emitted_insts st mid) /\ decode_invoke inst = SOME (label,ops)
Proof
  Cases_on `u` >> strip_tac >>
  drule emitted_insts_emit_void >> simp[mk_inst_def, decode_invoke_def]
QED

Triviality lowering_invoke_staging:
  name = nsid_to_string func_id /\
  cenv.ce_func_info name = (returns_count, return_buf_size, stack_flags) /\
  LENGTH supplied <= LENGTH (cenv.ce_func_param_types name) /\
  compile_call compile_expr cenv ret_ty ty (IntCall ann func_id)
    supplied default_ret start = (call_vv, end_call) ==>
  ?defaults arg_types prefix supplied_ops default_ops after_return
   after_supplied before_invoke after_invoke inst label.
    defaults = omitted_defaults cenv name (LENGTH supplied) /\
    arg_types = TAKE (LENGTH supplied + LENGTH defaults)
                  (cenv.ce_func_param_types name) /\
    label = internal_fn_label (cenv.ce_func_ids name) name
              (cenv.ce_func_param_types name) cenv.ce_is_ctor /\
    (if returns_count = 0 /\ 0 < return_buf_size then
       ?buf. compile_alloc_buffer return_buf_size start = (buf,after_return) /\
             prefix = [buf.buf_operand]
     else if 0 < returns_count then
       ?buf. compile_alloc_buffer (32 * returns_count) start = (buf,after_return) /\
             prefix = []
     else after_return = start /\ prefix = []) /\
    compile_stage_intcall_args compile_expr cenv supplied stack_flags arg_types
      after_return = (supplied_ops,after_supplied) /\
    compile_stage_intcall_args compile_expr (cenv_without_defaults cenv name)
      defaults (DROP (LENGTH supplied) stack_flags)
      (DROP (LENGTH supplied) arg_types) after_supplied = (default_ops,before_invoke) /\
    LENGTH supplied_ops = LENGTH supplied /\ LENGTH default_ops = LENGTH defaults /\
    cs_extends after_invoke end_call /\
    MEM inst (emitted_insts before_invoke after_invoke) /\
    decode_invoke inst = SOME (label,prefix ++ supplied_ops ++ default_ops) /\
    !env es flags tys begin_stage ops j.
      ((env,es,flags,tys,begin_stage,ops) =
         (cenv,supplied,stack_flags,arg_types,after_return,supplied_ops) \/
       (env,es,flags,tys,begin_stage,ops) =
         (cenv_without_defaults cenv name,defaults,
          DROP (LENGTH supplied) stack_flags,DROP (LENGTH supplied) arg_types,
          after_supplied,default_ops)) /\ j < LENGTH es ==>
      ?at_arg vv after_expr.
        compile_stage_intcall_args compile_expr env (TAKE j es) flags tys
          begin_stage = (TAKE j ops,at_arg) /\
        compile_expr env (expr_type (EL j es)) (EL j es) at_arg = (vv,after_expr) /\
        (if j < LENGTH flags /\ j < LENGTH tys /\ ~EL j flags then
           ?buf after_alloc.
             compile_alloc_buffer (MAX 32 (type_memory_bytes env (EL j tys)))
               after_expr = (buf,after_alloc) /\ EL j ops = buf.buf_operand
         else ?after_value. unwrap_value env vv after_expr = (EL j ops,after_value))
Proof
  strip_tac >> gvs[] >>
  drule_all_then strip_assume_tac compile_call_intcall_shape >>
  rename1 `compile_stage_intcall_args compile_expr cenv supplied stack_flags _ after_return = (supplied_ops,after_supplied)` >>
  rename1 `compile_stage_intcall_args compile_expr (cenv_without_defaults cenv _) _ _ _ after_supplied = (default_ops,before_invoke)` >>
  `LENGTH supplied_ops = LENGTH supplied` by metis_tac[stage_args_length] >>
  `LENGTH default_ops = LENGTH (omitted_defaults cenv (nsid_to_string func_id) (LENGTH supplied))` by
    metis_tac[stage_args_length] >>
  `?prefix after_invoke inst.
      (if returns_count = 0 /\ 0 < return_buf_size then
         ?buf. compile_alloc_buffer return_buf_size start = (buf,after_return) /\
               prefix = [buf.buf_operand]
       else if 0 < returns_count then
         ?buf. compile_alloc_buffer (32 * returns_count) start = (buf,after_return) /\
               prefix = []
       else after_return = start /\ prefix = []) /\
      cs_extends after_invoke end_call /\
      MEM inst (emitted_insts before_invoke after_invoke) /\
      decode_invoke inst = SOME
        (internal_fn_label (cenv.ce_func_ids (nsid_to_string func_id))
          (nsid_to_string func_id) (cenv.ce_func_param_types (nsid_to_string func_id))
          cenv.ce_is_ctor, prefix ++ supplied_ops ++ default_ops)` by
    (Cases_on `returns_count = 0` >> gvs[]
     >- (Cases_on `return_buf_size = 0` >> gvs[]
         >- (drule_then strip_assume_tac decoded_void_invoke >>
             qexistsl_tac [`end_call`,`inst`] >> simp[cs_extends_refl]) >>
         drule_then strip_assume_tac decoded_void_invoke >>
         qexistsl_tac [`end_call`,`inst`] >> simp[cs_extends_refl]) >>
     drule_then strip_assume_tac decoded_multi_invoke >>
     rename1 `store_multi_results _ _ _ after_invoke = (u,end_call)` >>
     Cases_on `u` >> drule store_multi_results_shape >>
     simp[same_blocks_def] >> strip_tac >>
     qexistsl_tac [`after_invoke`,`inst`] >> simp[] >>
     irule cs_extends_same_block >> simp[] >>
     qpat_assum `end_call.cs_current_insts = _`
       (fn eq => simp[Once eq])) >>
  qexistsl_tac [`prefix`,`supplied_ops`,`default_ops`,`after_return`,
               `after_supplied`,`before_invoke`,`after_invoke`,`inst`] >>
  simp[] >> rpt strip_tac >> gvs[] >> drule_all stage_args_at >> simp[]
QED
