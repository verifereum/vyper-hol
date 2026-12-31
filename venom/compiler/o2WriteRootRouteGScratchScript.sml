(* Route G statement check. These eight admissions are scratch only. *)
Theory o2WriteRootRouteGScratch
Ancestors
  loweringInvokeIndex invokeCopyFwdCommonDefs readonlyMemoryArgsDefs venomCompilerWf
  list pair pred_set

(* Writer quotations used in the strengthened child step and export. *)
val one_origin = ``\P func v.
  inline_ptr_single_root P func (Var v)``;

val unique_nonassign_definitions = ``\func.
  !i v. MEM i (fn_insts func) /\ i.inst_opcode <> ASSIGN /\ MEM v i.inst_outputs ==>
    FILTER (\j. MEM v j.inst_outputs) (fn_insts func) = [i]``;

val address_copy_or_offset = ``\P func fixed bases inst.
  (?base. bases base /\ inst.inst_opcode = ASSIGN /\
          inst.inst_operands = [Var base]) \/
  (?base offset. bases base /\
     ((inst.inst_opcode = ADD \/ inst.inst_opcode = SUB) /\
        inst.inst_operands = [Var base; offset] \/
      inst.inst_opcode = ADD /\ inst.inst_operands = [offset; Var base]) /\
     ((?w. offset = Lit w) \/
      (?x. offset = Var x /\ x NOTIN fn_pv P func /\ x NOTIN fixed)))``;

val write_root_invariant = ``\P first last func ce issued reserved st.
  ci_mono first st /\ ci_mono st last /\ fn_has_code first last func /\
  (?fixed.
    fixed SUBSET issued /\
    (!inst. MEM inst (added_insts first st) ==> MEM inst (fn_insts func)) /\
    (!v. v IN issued ==>
      ((v IN fn_pv P func /\ v NOTIN fixed) \/
       (v IN fixed /\ v NOTIN fn_pv P func /\
        !root. root IN ptr_roots P func ==>
               v NOTIN pointer_derived_vars func {root})) /\
      (?inst. MEM inst (added_insts first st) /\ inst_output inst = SOME v) /\
      (!inst. MEM inst (fn_insts func) /\ MEM v inst.inst_outputs ==>
        inst_output inst = SOME v /\
        (MEM inst (added_insts first st) \/ reserved v inst) /\
        (if v IN fixed then
           (?sz alloc_start alloc_end aid buf.
              compile_fixed_region_with_id sz alloc_start = ((aid,buf),alloc_end) /\
              buf.buf_operand = Var v /\ MEM inst (added_insts alloc_start alloc_end) /\
              ci_mono first alloc_start /\ ci_mono alloc_end st) \/
           ^address_copy_or_offset P func fixed (\base. base IN fixed) inst
         else
           (v IN ptr_roots P func /\
            (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/
             ?idx. inst.inst_opcode = PARAM /\ inst.inst_operands = [Lit idx] /\
                   w2n idx IN P func.fn_name) /\
            FILTER (\i. MEM v i.inst_outputs) (fn_insts func) = [inst]) \/
           ^address_copy_or_offset P func fixed
             (\base. base IN issued /\ base NOTIN fixed) inst))) /\
    (!v inst. reserved v inst ==>
      inst.inst_opcode = ASSIGN /\ inst_output inst = SOME v) /\
    (!v inst. v IN issued /\ MEM inst (added_insts st last) /\
              MEM v inst.inst_outputs ==> reserved v inst) /\
    (!name opnd sz. FLOOKUP ce.ce_vars name = SOME (PtrVar opnd sz) ==>
      case opnd of
        Var v => (v IN issued /\ v NOTIN fixed /\ ^one_origin P func v) \/
          (!root. root IN ptr_roots P func ==> v NOTIN pointer_derived_vars func {root})
      | _ => T) /\
    (!loc. ce.ce_return_buf = SOME loc ==>
      ?v sz. loc = PtrVar (Var v) sz /\
        ((v IN issued /\ v NOTIN fixed /\ ^one_origin P func v) \/
         (!root. root IN ptr_roots P func ==> v NOTIN pointer_derived_vars func {root}))) /\
    (!opnd. ce.ce_imm_alloca = SOME opnd ==> ?v. opnd = Var v /\ v IN fixed) /\
    (!inst ops v. MEM inst (added_insts first st) /\
         mem_write_ops inst = SOME ops /\ ops.iao_ofst = Var v ==>
       (v IN fn_pv P func ==> v IN issued) /\ ^one_origin P func v))``;

val function_write_roots = ``\P func. EVERY (\inst.
  !ops. mem_write_ops inst = SOME ops ==> inline_ptr_single_root P func ops.iao_ofst)
  (fn_insts func)``;

val module_index_env = ``\mods deploy ce.
  ce.ce_func_ids = build_func_ids_mods 0 mods /\
  ce.ce_func_param_types = build_func_param_types_mods mods /\
  ce.ce_struct_fields = make_struct_fields_map_mods mods /\
  ce.ce_func_info = build_func_info_mods
    (get_struct_fields (make_struct_fields_map_mods mods)) mods /\
  ce.ce_func_defaults = build_func_defaults_mods mods /\
  ce.ce_is_ctor = deploy``;

val excludes_write_origins = ``\func value_only inst.
  !ops d r. mem_write_ops inst = SOME ops /\ ops.iao_ofst = Var d /\
            r IN value_only ==> d NOTIN pointer_derived_vars func {r}``;

val classified_invoke_root = ``\value_only inst.
  !label args. inst.inst_opcode = INVOKE /\
    decode_invoke inst = SOME (label,args) /\ ret_buf_label label ==>
    ?r rest. args = Var r :: rest /\ r IN value_only``;

val value_only_write_invariant = ``\P first last func ce reserved roots st.
  ^write_root_invariant P first last func ce (FST roots) reserved st /\
  SND roots SUBSET FST roots /\ SND roots SUBSET alloca_roots func /\
  EVERY (^excludes_write_origins func (SND roots)) (added_insts first st) /\
  EVERY (^classified_invoke_root (SND roots)) (added_insts first st)``;

val value_only_child_step = ``\P first last func ce reserved
    (action:vyper_value compiler).
  (!st. ci_mono st (SND (action st))) /\
  !roots st v next.
    ^value_only_write_invariant P first last func ce reserved roots st /\
    action st = (v,next) /\ ci_mono next last ==>
    ?roots'. FST roots SUBSET FST roots' /\ SND roots SUBSET SND roots' /\
      ^value_only_write_invariant P first last func ce reserved roots' next``;

val internal_body_env = ``\(ce:compile_env) vars rb pc imm.
  ce with <| ce_vars := vars; ce_return_buf := rb; ce_return_pc := pc;
             ce_imm_alloca := imm; ce_alloca_locals := T |>``;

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

val classified_group_index_env = ``\mods group.
  case group of
    ExternalSingle sel pack => ^module_index_env mods F (FST (SND pack))
  | ExternalDefaults common entries specs off => ^module_index_env mods F common.ec_env``;

val classified_job_index_env = ``\mods job.
  case job of
    ExternalLegacyJob pack => ^module_index_env mods F (FST (SND pack))
  | ExternalCommonJob common vars => ^module_index_env mods F common.ec_env``;

Theorem lowered_unit_mods_write_roots_with_return_buffers:
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
  lowering_context_ok unit.cu_context /\
  (* H1: the guarded point implication for internal calls. *)
  (!ce ty ann id es dflt.
    E ce /\ ~R (Call ty (IntCall ann id) es dflt) /\
    ret_buf_label
      (internal_fn_label (ce.ce_func_ids (nsid_to_string id))
        (nsid_to_string id) (ce.ce_func_param_types (nsid_to_string id))
        ce.ce_is_ctor) ==>
    ?rbs flags. ce.ce_func_info (nsid_to_string id) = (0,rbs,flags) /\ 0 < rbs) /\
  (* H2: recurse on guarded table rows or take the selected default step. *)
  (!ce. E ce ==>
    (((!key. E (cenv_without_defaults ce key)) /\
      EVERY (\row. ~supported_exprs_exists R (SND row)) ce.ce_func_defaults) \/
     (!ty ann id es dflt e P first last func reserved.
       ~R (Call ty (IntCall ann id) es dflt) /\
       MEM e (omitted_defaults ce (nsid_to_string id) (LENGTH es)) /\
       ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
       fn_ptr_ok P func ==>
       ^value_only_child_step P first last func
         (cenv_without_defaults ce (nsid_to_string id)) reserved
         (compile_expr (cenv_without_defaults ce (nsid_to_string id))
           (expr_type e) e)))) /\
  (* H3 and H4. *)
  ((!e. ~supported_expr_exists R e) \/ (!e. expr_short_builtin_root e ==> R e)) /\
  (!ce name ty st. E ce ==> E (FST (declare_local ce name ty st))) /\
  classify_functions_unit mods exps = (exts,ints,fb,ctor,imp_ctors) /\
  (* Internal bodies, at the selected package's prologue-to-body handoff. *)
  (!source label ce params has_buf nr key tr view mode ilen ss rt.
    MEM source
      (if deploy then
         if IS_SOME ctor then
           order_internals_unit (deploy_internal_order_unit ctor (ints ++ imp_ctors))
             (ints ++ imp_ctors)
         else []
       else
         order_internals_unit
           (runtime_internal_order_unit (exported_runtime_fns mods exps)
             (main_module mods) ints) ints) /\
    set_internal_package_target rp.rpol_target
      (package_internal_fn_unit mods T (K global_nonreentrant_slot) deploy
        (if deploy then compute_immutables_len_unit
          (get_struct_fields (make_struct_fields_map_mods mods)) mods else 0)
        source) = (label,ce,params,has_buf,nr,key,tr,view,mode,ilen,ss,rt) ==>
    (!vars rb pc imm. E (^internal_body_env ce vars rb pc imm)) /\
    ~supported_stmts_expr_exists R ss) /\
  (* Linear external bodies. *)
  (!source pack. ~deploy /\ ~EXISTS (external_has_defaults o SND) exts /\
    MEM source exts /\
    set_external_package_target rp.rpol_target
      (package_external_fn_unit mods T (K global_nonreentrant_slot) source) = pack ==>
    ^external_package_guard pack) /\
  (* Group inputs and the resulting dispatch jobs. *)
  (!groups. ~deploy /\ EXISTS (external_has_defaults o SND) exts /\
    groups = MAP (package_external_group_unit mods rp.rpol_target T
                   (K global_nonreentrant_slot)) exts ==>
    EVERY ^group_guard groups /\
    (!method st. EVERY ^job_guard (FST (compile_external_groups method groups st))) /\
    (!fall st. EVERY ^job_guard (FST (compile_group_dispatch_linear groups fall st)))) /\
  (* Runtime fallback. *)
  (!ce pay nr key tr view ss rt. ~deploy /\
    set_fallback_package_target rp.rpol_target
      (package_fallback_fn_unit mods T (K global_nonreentrant_slot) fb) =
        SOME (ce,pay,nr,key,tr,view,ss,rt) ==>
    E ce /\ ~supported_stmts_expr_exists R ss) /\
  (* Constructor with the actual registered environment and any exit label. *)
  (!source ce args pay nr key tr ss rt.
    deploy /\ ctor = SOME source /\
    set_constructor_package_target rp.rpol_target
      (package_constructor_unit mods T (K global_nonreentrant_slot) source) =
        (ce,args,pay,nr,key,tr,ss,rt) ==>
    (!imm st exit.
      E ((FST (compile_register_constructor_args
        (ce with ce_imm_alloca := imm) args 0 0 st)) with ce_ctor_exit_label := SOME exit)) /\
    ~supported_stmts_expr_exists R ss) ==>
  EVERY (\func.
    ^function_write_roots (\nm. set (ctx_ptr_param_list unit.cu_context nm)) func /\
    (!call label args.
      MEM call (fn_insts func) /\ call.inst_opcode = INVOKE /\
      decode_invoke call = SOME (label,args) /\ ret_buf_label label ==>
      ?r rest. args = Var r :: rest /\ r IN alloca_roots func /\
        !i ops d. MEM i (fn_insts func) /\ mem_write_ops i = SOME ops /\
          ops.iao_ofst = Var d ==> d NOTIN pointer_derived_vars func {r}))
    unit.cu_context.ctx_functions
Proof
  cheat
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

(* Proposed restatements of the four Index carriers. *)
Theorem internal_package_invoke_module_env:
  set_internal_package_target target
    (package_internal_fn_unit mods tr keys deploy cap src) =
      (label,ce,params,has_buf,nr,key,use_trans,view,ctor,ilen,ss,rt) ==>
  ^module_index_env mods deploy ce /\
  !vars rb pc imm. ^module_index_env mods deploy (^internal_body_env ce vars rb pc imm)
Proof
  cheat
QED

Theorem packaged_group_module_env:
  ^classified_group_index_env mods
    (package_external_group_unit mods target tr keys
      (src,(mut,nr,raw,name,formals,ds,ret,ss)))
Proof
  cheat
QED

Theorem external_group_jobs_module_env:
  !groups. EVERY (^classified_group_index_env mods) groups ==>
  !mid st. EVERY (^classified_job_index_env mods) (FST (compile_external_groups mid groups st))
Proof
  cheat
QED

Theorem group_dispatch_job_environments:
  EVERY (^classified_group_index_env mods) groups ==>
  !st. EVERY (^classified_job_index_env mods) (FST (compile_group_dispatch_linear groups lbl st))
Proof
  cheat
QED

Theorem fallback_package_module_index_env:
  set_fallback_package_target target (package_fallback_fn_unit mods tr keys fb) = package ==>
  case package of
    NONE => T
  | SOME (ce,pay,nr,key,use_trans,view,ss,rt) =>
      ^module_index_env mods F ce /\
      ?src mut raw name formals ds ret.
        fb = SOME (src,(mut,nr,raw,name,formals,ds,ret,ss))
Proof
  cheat
QED

Theorem constructor_package_module_index_env:
  classify_functions_unit mods exps = (exts,ints,fb,SOME cf,imp_ctors) /\
  set_constructor_package_target target (package_constructor_unit mods tr keys cf) =
    (ce,args,pay,nr,key,use_trans,ss,rt) ==>
  (?mut raw name formals ds. cf = (mut,nr,raw,name,formals,ds,rt,ss)) /\
  !imm off size st exit.
    ^module_index_env mods T
      ((FST (compile_register_constructor_args
        (ce with ce_imm_alloca := imm) args off size st)) with ce_ctor_exit_label := SOME exit)
Proof
  cheat
QED
