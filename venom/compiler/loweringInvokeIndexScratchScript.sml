Theory loweringInvokeIndexScratch
Ancestors
  callLayoutDefs compileVyper exprLoweringProps fragExec functionInlinerPtrCheck
  vyperTypeContract

val lowering_invoke_index_statement = ``
  (if deploy then lower_vyper_deploy_unit tops rpolicy runtime_bc
   else lower_vyper_runtime_unit tops rpolicy) = SOME unit /\
  lowering_context_ok unit.cu_context /\
  check_contract deploy layouts addr [(NONE,tops)] = SOME art ==>
  !func inst.
    MEM func unit.cu_context.ctx_functions /\ MEM inst (fn_insts func) /\
    inst.inst_opcode = INVOKE ==>
    ?nm args callee P cenv func_id key ann ret_ty ty supplied defaults default_ret
     start call_vv end_call returns_count return_buf_size flags arg_types
     prefix supplied_ops default_ops after_return after_supplied before_invoke
     after_invoke.
      P = (\name. set (ctx_ptr_param_list unit.cu_context name)) /\
      decode_invoke inst = SOME (nm,args) /\
      lookup_function nm unit.cu_context.ctx_functions = SOME callee /\
      LENGTH args = LENGTH (fn_user_param_insts callee) /\
      key = nsid_to_string func_id /\
      arg_types = cenv.ce_func_param_types key /\
      defaults = omitted_defaults cenv key (LENGTH supplied) /\
      nm = internal_fn_label (cenv.ce_func_ids key) key arg_types deploy /\
      cenv.ce_is_ctor = deploy /\
      cenv.ce_func_info key = (returns_count,return_buf_size,flags) /\
      compile_call compile_expr cenv ret_ty ty (IntCall ann func_id)
        supplied default_ret start = (call_vv,end_call) /\
      fn_has_code start end_call func /\
      cs_extends start before_invoke /\ cs_extends after_invoke end_call /\
      same_blocks before_invoke after_invoke /\
      emitted_insts before_invoke after_invoke = [inst] /\
      (if returns_count = 0 /\ 0 < return_buf_size then
         ?buf. compile_alloc_buffer return_buf_size start = (buf,after_return) /\
               prefix = [buf.buf_operand]
       else if 0 < returns_count then
         ?buf. compile_alloc_buffer (32 * returns_count) start = (buf,after_return) /\
               prefix = []
       else after_return = start /\ prefix = []) /\
      compile_stage_intcall_args compile_expr cenv supplied flags arg_types
        after_return = (supplied_ops,after_supplied) /\
      compile_stage_intcall_args compile_expr (cenv_without_defaults cenv key)
        defaults (DROP (LENGTH supplied) flags) (DROP (LENGTH supplied) arg_types)
        after_supplied = (default_ops,before_invoke) /\
      args = prefix ++ supplied_ops ++ default_ops /\
      LENGTH supplied_ops = LENGTH supplied /\
      LENGTH default_ops = LENGTH defaults /\
      LENGTH supplied + LENGTH defaults = LENGTH arg_types /\
      LENGTH flags = LENGTH arg_types /\
      !k. k < LENGTH args ==>
        param_inst_at k (EL k (fn_user_param_insts callee)) /\
        (k IN P nm <=> ?v. EL k args = Var v /\ v IN fn_pv P func) /\
        (k IN P nm ==> inline_ptr_single_root P func (EL k args)) /\
        (if k < LENGTH prefix then k IN P nm
         else
           ?env es stage_flags tys stage_start ops j at_arg vv after_expr.
             (env,es,stage_flags,tys,stage_start,ops,j) =
               (if k < LENGTH prefix + LENGTH supplied then
                  (cenv,supplied,flags,arg_types,after_return,supplied_ops,
                   k - LENGTH prefix)
                else
                  (cenv_without_defaults cenv key,defaults,
                   DROP (LENGTH supplied) flags,DROP (LENGTH supplied) arg_types,
                   after_supplied,default_ops,k - (LENGTH prefix + LENGTH supplied))) /\
             j < LENGTH es /\ EL k args = EL j ops /\
             (k IN P nm <=> ~EL j stage_flags) /\
             compile_stage_intcall_args compile_expr env (TAKE j es)
               stage_flags tys stage_start = (TAKE j ops,at_arg) /\
             compile_expr env (expr_type (EL j es)) (EL j es) at_arg =
               (vv,after_expr) /\
             (if EL j stage_flags then
                ?after_value. unwrap_value env vv after_expr = (EL k args,after_value)
              else
                ?buf after_alloc.
                  compile_alloc_buffer (MAX 32 (type_memory_bytes env (EL j tys)))
                    after_expr = (buf,after_alloc) /\ EL k args = buf.buf_operand))
``;
