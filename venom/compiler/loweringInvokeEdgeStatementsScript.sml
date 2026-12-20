Theory loweringInvokeEdgeStatements
Ancestors
  stmtLowering compileUnit vyperTypeCallGraph vyperTypeContract constSubstMods
  compilerInstructionSuffix supportedStmtTraverse ctorCallFreeRules ctorCallFreeExpr
  fcgDefs functionInlinerDefs functionInlinerContract venomWf alist list

val lowering_succeeds = ``\deploy mods exps rp runtime_bc unit.
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit``;

val compile_stmts_invoke_edge = ``
  !ce lc ret stmts input inst target args.
    ~supported_stmts_expr_exists expr_short_builtin_root stmts /\
    (!ty ann sid supplied default_ret e.
      supported_stmts_expr_exists
        (\x. x = Call ty (IntCall ann sid) supplied default_ret) stmts /\
      MEM e (omitted_defaults ce (nsid_to_string sid) (LENGTH supplied)) ==>
      ~supported_expr_exists (\x. expr_call_root x \/ expr_short_builtin_root x) e) /\
    MEM inst (added_insts input (SND (compile_stmts ce lc ret stmts input))) /\
    inst.inst_opcode = INVOKE /\ inst.inst_operands = Label target :: args ==>
    ?sid. MEM sid (int_calls_stmts stmts) /\
      target = internal_fn_label (ce.ce_func_ids (nsid_to_string sid))
        (nsid_to_string sid) (ce.ce_func_param_types (nsid_to_string sid)) ce.ce_is_ctor``;

val packaged_decl_label = ``\mods deploy (src,name) target.
  ?tops vis mut nr raw formals defaults ret stmts.
    ALOOKUP mods src = SOME tops /\ vis <> External /\
    check_function_body_in_mode deploy vis /\
    MEM (FunctionDecl vis mut nr raw name formals defaults ret stmts) tops /\
    target = internal_fn_label (build_func_ids_mods 0 mods (nsid_to_string (src,name)))
      (nsid_to_string (src,name)) (MAP SND formals) deploy``;

val lower_vyper_unit_invoke_edges = ``
  !deploy mods exps rp runtime_bc unit layouts addr art caller callee.
    ^lowering_succeeds deploy mods exps rp runtime_bc unit /\
    check_contract deploy layouts addr mods = SOME art /\
    exports_ok layouts addr mods exps /\
    fn_directly_calls (reachable_ctx unit.cu_context) caller callee ==>
    caller = (if deploy then "__deploy" else "__entry") \/
    ?caller_id callee_id.
      ^packaged_decl_label mods deploy caller_id caller /\
      ^packaged_decl_label mods deploy callee_id callee /\
      MEM (caller_id,callee_id) (contract_call_edges mods)``;

val lower_vyper_unit_invoke_rank = ``
  !deploy mods exps rp runtime_bc unit layouts addr art.
    ^lowering_succeeds deploy mods exps rp runtime_bc unit /\
    check_contract deploy layouts addr mods = SOME art /\
    exports_ok layouts addr mods exps ==>
    ?rank : string -> num.
      (!caller callee. fn_directly_calls (reachable_ctx unit.cu_context) caller callee ==>
                       rank callee < rank caller) /\
      (!fn. MEM fn (reachable_ctx unit.cu_context).ctx_functions /\
        unit.cu_context.ctx_entry <> SOME fn.fn_name ==>
        rank fn.fn_name < rank (if deploy then "__deploy" else "__entry"))``;

val _ =
  case List.concat (map free_vars [compile_stmts_invoke_edge,
      lower_vyper_unit_invoke_edges, lower_vyper_unit_invoke_rank]) of
    [] => ()
  | vars => raise Fail ("Unbound names: " ^ String.concatWith ", " (map (fst o dest_var) vars));
