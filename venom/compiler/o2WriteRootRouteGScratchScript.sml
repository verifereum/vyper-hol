(* Route G scratch statements and job guard proof. *)
Theory o2WriteRootRouteGScratch
Ancestors
  loweringInvokeIndex invokeCopyFwdCommonDefs readonlyMemoryArgsDefs venomCompilerWf
  list pair pred_set runtimePeakMemoryPackage[qualified]

val external_package_guard = ``\(pack:
    string # compile_env # (string # bool # bool # num # abi_dec_info) list #
    num # bool # bool # num # bool # bool # stmt list # type option).
  case pack of (lbl,ce,args,mincd,pay,nr,key,tr,view,ss,rt) =>
    (!vars. E (ce with ce_vars := vars)) /\ ~supported_stmts_expr_exists R ss``;

val common_body_guard = ``\common.
  (!vars. E (common.ec_env with ce_vars := vars)) /\
  ~supported_stmts_expr_exists R common.ec_body``;

val group_guard = ``\group.
  case group of
    ExternalSingle sel pack => ^external_package_guard pack
  | ExternalDefaults common entries specs off =>
      ^common_body_guard common /\ E common.ec_env /\
      EVERY (\(name,ty,e). ~supported_expr_exists R e) specs``;

val job_guard = ``\job.
  case job of
    ExternalLegacyJob pack => ^external_package_guard pack
  | ExternalCommonJob common vars => ^common_body_guard common``;

Theorem group_dispatch_jobs_keep_guard:
  EVERY ^group_guard groups ==>
  (!method st. EVERY ^job_guard (FST (compile_external_groups method groups st))) /\
  (!fall st. EVERY ^job_guard (FST (compile_group_dispatch_linear groups fall st)))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  qabbrev_tac `rows = MAP (\g. ((),case g of
    ExternalSingle sel pack => []
  | ExternalDefaults common entries specs off => [common.ec_common_label])) groups` >>
  `LIST_REL (\g row. case g of
    ExternalSingle sel pack => SND row = []
  | ExternalDefaults common entries specs off =>
      SND row = [common.ec_common_label] /\ !vars. ^job_guard (ExternalCommonJob common vars))
    groups rows` by
    (simp[Abbr `rows`, LIST_REL_EL_EQN, EL_MAP] >> qx_gen_tac `i` >> strip_tac >>
     qpat_assum `EVERY _ groups` (mp_tac o Q.SPEC `i` o REWRITE_RULE [EVERY_EL]) >>
     Cases_on `EL i groups` >> simp[]) >>
  pop_assum (assume_tac o BETA_RULE) >>
  conj_tac >> rpt gen_tac >| [
    mp_tac (Q.SPECL [`groups`,`rows`,`method`,`st`] (BETA_RULE
      (Q.INST [`P` |-> `\job lbl. ^job_guard job`] (INST_TYPE [alpha |-> ``:unit``]
        runtimePeakMemoryPackageTheory.runtime_region_group_jobs_result)))),
    mp_tac (BETA_RULE (Q.INST [`P` |-> `\job lbl. ^job_guard job`, `fb` |-> `fall`, `s` |-> `st`]
      (INST_TYPE [alpha |-> ``:unit``]
        runtimePeakMemoryPackageTheory.runtime_region_dispatch_jobs_result)))
  ] >> (impl_tac >- first_assum ACCEPT_TAC >>
        simp[EVERY_EL, LIST_REL_EL_EQN])
QED

(* The row's INVOKE operand is itself the tagged root. *)
Theorem lowered_return_buffer_operand_excludes_write_destinations:
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
  check_contract deploy layouts (addr:address) mods = SOME art /\
  exports_ok layouts addr mods exps /\ unit_wf unit ==>
  !func call r.
    MEM func unit.cu_context.ctx_functions /\ MEM call (fn_insts func) /\
    call.inst_opcode = INVOKE /\ 1 < LENGTH call.inst_operands /\
    EL 1 call.inst_operands = Var r /\
    icf_invoke_has_ret_buf (icf_fn_meta_of unit.cu_context)
      unit.cu_context.ctx_functions call ==>
    r IN alloca_roots func /\
    !i ops d. MEM i (fn_insts func) /\ mem_write_ops i = SOME ops /\
      ops.iao_ofst = Var d ==> d NOTIN pointer_derived_vars func {r}
Proof
  cheat
QED
