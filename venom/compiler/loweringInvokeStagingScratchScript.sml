Theory loweringInvokeStagingScratch
Ancestors
  exprLoweringProps venomExecSemantics

val lowering_invoke_staging_statement = ``
  name = nsid_to_string func_id /\
  cenv.ce_func_info name = (returns_count, return_bytes, stack_flags) /\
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
    (if returns_count = 0 /\ 0 < return_bytes then
       ?buf. compile_alloc_buffer return_bytes start = (buf,after_return) /\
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
``;
