(*
 * Scratch, statements only: the generator steps under o2_lowered_fn_word_kind
 * (o2WalkFirstPathScratch), each a piece its assembly asks for.  Every
 * Theorem whose proof is `cheat` is a statement, not a result.
 *
 * Givers of the premises the texts share:
 * - shape_state and the shape predicates of the packages: the landed shape
 *   walk (loweringShapeProps: compile_generate_runtime_shape_mode and its
 *   parts; runtimeUnitShapeMods, ctorDeployShapeMods at the unit);
 * - the frame premises: the previous step's word_kind_extension, and at the
 *   initial state the empty set;
 * - a package's body typing: o2_lowered_bodies_live, then
 *   live_declared_body_typed or public_getters_typed; its env_ok conjuncts
 *   from those, packaged_func_return_type and live_callee_defaults_typed;
 * - acyclic_struct_metadata: lowered_compile_env_struct_metadata_acyclic.
 * The quotations env_ok, eq_clause and frame_pre are also in o2WalkSrcInv.
 *)
Theory o2LoweredGeneratorsScratch
Ancestors
  ricfWordKindTrial loweringShapeProps loweringShapeDefs moduleLowering
  vyperCompiler compileUnit compileVyper compileEnv exprLowering
  vyperTypeContract vyperTypeSystem exprSimLayoutTransport
  context emitHelper venomInst vyperAST finite_map pred_set option pair list
  loweringPackageInsts[qualified]

val _ = Parse.hide "body";

(* ===== Quotations ===== *)

val env_ok = ``
  (!id t. FLOOKUP env.var_types id = SOME t ==>
     well_formed_type env.type_defs t) /\
  (!fid sig. FLOOKUP env.fn_sigs fid = SOME sig ==>
     cenv.ce_func_return_type (nsid_to_string fid) = sig.ret_ty) /\
  (!fid ds d. fid IN FDOM env.fn_sigs /\
     ALOOKUP cenv.ce_func_defaults (nsid_to_string fid) = SOME ds /\
     MEM d ds ==>
     ?denv. denv.fn_sigs = env.fn_sigs /\
       (!id t. FLOOKUP denv.var_types id = SOME t ==>
          well_formed_type denv.type_defs t) /\
       well_typed_expr denv d)``

val eq_clause = ``
  !i u w. MEM i (state_insts cs') /\ ~MEM i (state_insts cs) /\
          i.inst_opcode = EQ /\ i.inst_operands = [Var u; Var w] ==>
          u IN WK' \/ w IN WK'``

val frame_pre = ``
  (!v. v IN WK ==> not_fresh_at cs v) /\
  (!i x. MEM i (state_insts cs) /\ MEM x i.inst_outputs ==>
         not_fresh_at cs x) /\
  word_kind_closed Q (state_insts cs) WK``

(* What a step gives the next. *)
val step_out = ``word_kind_extension Q cs WK cs' WK' /\ ^eq_clause``

(* No location of the environment is a word-kind variable. *)
fun locs_ok WK st ce =
  ``loweringShapeProps$cenv_shape_mode_ok (\x. x NOTIN ^WK) F ^st ^ce``

fun env_ok_at ce = subst [``cenv : compile_env`` |-> ce] env_ok

(* The typing antecedent of compile_guarded_body_word_kind_eq, for a body
   compiled at ce and return type ret. *)
fun body_typed ce ret body = ``
  acyclic_struct_metadata (^ce).ce_struct_fields /\
  ?env rt. IS_SOME (type_stmts env rt ^body) /\
     (rt = (case ^ret of SOME t => t | NONE => BaseT BoolT) \/ rt = NoneT) /\
     ^(env_ok_at ce)``

val cenv = ``cenv : compile_env``
val ret = ``ret : type option``
val body = ``body : stmt list``

fun default_typed ce = ``
  ?env. well_typed_expr env (e : expr) /\ ^(env_ok_at ce)``

val external_typed = ``
  \(lbl:string, cenv:compile_env,
    pos_args:(string # bool # bool # num # abi_dec_info) list, min_cds:num,
    pay:bool, nr:bool, nkey:num, ut:bool, iv:bool, body:stmt list,
    ret:type option). ^(body_typed cenv ret body)``

val internal_typed = ``
  \(lbl:string, cenv:compile_env, params:(string # bool) list, rb:bool,
    nr:bool, nkey:num, ut:bool, iv:bool, ctor:bool, imm:num, body:stmt list,
    ret:type option). ^(body_typed cenv ret body)``

val fallback_typed = ``
  \(cenv:compile_env, pay:bool, nr:bool, nkey:num, ut:bool, iv:bool,
    body:stmt list, ret:type option). ^(body_typed cenv ret body)``

val group_typed = ``
  \g. case g of
        ExternalSingle sel package => ^external_typed package
      | ExternalDefaults common entries specs offset =>
          ^(body_typed ``common.ec_env`` ``common.ec_return`` ``common.ec_body``) /\
          EVERY (\(name:string,ty:type,e). ^(default_typed ``common.ec_env``)) specs``

val internals_ok = ``
  EVERY (internal_fn_shape_mode_ok F) internal_fns /\
  EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors internal_fns) /\
  EVERY ^internal_typed internal_fns``

(* One set for the whole run, whatever the pointer parameters. *)
val run_word_kind = ``
  ?WK. word_kind_closed UNIV (state_insts st1) WK /\
       !i u w. MEM i (state_insts st1) /\ i.inst_opcode = EQ /\
               i.inst_operands = [Var u; Var w] ==> u IN WK \/ w IN WK``

(* ===== The call sites of the bodies ===== *)

(* The external entry's argument reading, at compile_guarded_body's call: the
   environment it registers has no word-kind location, though the words it
   decodes join the set. *)
Theorem compile_register_positional_args_word_kind_eq:
  !cenv args offset cs cenv' cs' Q WK.
    compile_register_positional_args cenv args offset cs = (cenv',cs') /\
    shape_state cs /\ ^frame_pre /\ ^(locs_ok ``WK:string set`` ``cs:compile_state`` cenv) ==>
    ?WK'. ^step_out /\
          ^(locs_ok ``WK':string set`` ``cs':compile_state`` ``cenv':compile_env``)
Proof
  cheat
QED

(* The same at the constructor, whose arguments come from the data section. *)
Theorem compile_register_constructor_args_word_kind_eq:
  !cenv args offset size cs cenv' cs' Q WK.
    compile_register_constructor_args cenv args offset size cs = (cenv',cs') /\
    shape_state cs /\ ^frame_pre /\ ^(locs_ok ``WK:string set`` ``cs:compile_state`` cenv) ==>
    ?WK'. ^step_out /\
          ^(locs_ok ``WK':string set`` ``cs':compile_state`` ``cenv':compile_env``)
Proof
  cheat
QED

(* An entry point of a function with defaults: the keyword arguments it reads
   and the defaults it lowers, before the jump to the common body. *)
Theorem compile_entry_point_kwargs_word_kind_eq:
  !cenv vars offset count lbl cs r cs' Q WK.
    acyclic_struct_metadata cenv.ce_struct_fields /\
    EVERY (\(name:string,ptr:operand,ty:type,e). ^(default_typed cenv)) vars /\
    compile_entry_point_kwargs cenv vars offset count lbl cs = (r,cs') /\
    jump_label_ok lbl /\
    shape_state cs /\ ^frame_pre /\ ^(locs_ok ``WK:string set`` ``cs:compile_state`` cenv) /\
    loweringShapeProps$kwarg_vars_shape_mode (\x. x NOTIN WK) F cs vars ==>
    ?WK'. ^step_out
Proof
  cheat
QED

(* The internal prologue: a stack parameter is stored to its slot, a memory
   parameter is a location.  Neither PARAM's output joins the set. *)
Theorem compile_internal_prologue_args_word_kind_eq:
  !cenv params idx cs cenv' n cs' Q WK.
    compile_internal_prologue_args cenv params idx cs = ((cenv',n),cs') /\
    shape_state cs /\ ^frame_pre /\ ^(locs_ok ``WK:string set`` ``cs:compile_state`` cenv) ==>
    ?WK'. ^step_out /\
          ^(locs_ok ``WK':string set`` ``cs':compile_state`` ``cenv':compile_env``)
Proof
  cheat
QED

(* An internal function: the prologue, then the body, with the shape premises
   of compile_internal_function_shape_mode. *)
Theorem compile_internal_function_word_kind_eq:
  !lbl cenv params rb nr nkey ut iv ctor imm body ret cs r cs' Q WK.
    internal_fn_shape_mode_ok F
      (lbl,cenv,params,rb,nr,nkey,ut,iv,ctor,imm,body,ret) /\
    ^(body_typed cenv ret body) /\
    compile_internal_function cenv params rb nr nkey ut iv ctor imm body ret cs =
      (r,cs') /\
    internal_label_ok cs.cs_current_bb /\ shape_state cs /\ ^frame_pre ==>
    ?WK'. ^step_out
Proof
  cheat
QED

(* ===== The generators ===== *)

(* The Linear arm of compile_generate_runtime: the selector tests and the
   external bodies.  Its own EQs have a literal operand. *)
Theorem compile_linear_dispatch_word_kind_eq:
  !fallback_lbl selectors external_fns cs r cs' Q WK.
    EVERY (\(sel,lbl). isPREFIX "fn_" lbl) selectors /\
    EVERY (external_fn_shape_mode_ok F) external_fns /\
    EVERY ^external_typed external_fns /\
    comp_bind (compile_linear_dispatch_prefix fallback_lbl) (\method_id.
      comp_ignore_bind (compile_linear_fn_checks method_id selectors external_fns)
        (emit_inst JMP [Label fallback_lbl] [])) cs = (r,cs') /\
    jump_label_ok fallback_lbl /\ shape_state cs /\ ^frame_pre ==>
    ?WK'. ^step_out
Proof
  cheat
QED

(* The dispatch strategy is Linear by lowering_policy_ok in run_lowering. *)
Theorem compile_generate_runtime_word_kind_eq:
  !selectors external_fns internal_fns fallback_fn bucket_count
   fn_metadata_bytes dense_buckets entry_info st1.
    compile_generate_runtime selectors external_fns internal_fns fallback_fn
      Linear bucket_count fn_metadata_bytes dense_buckets entry_info
      (initial_compile_state "__entry") = ((),st1) /\
    EVERY (\(sel,lbl,z). isPREFIX "fn_" lbl) selectors /\
    EVERY (external_fn_shape_mode_ok F) external_fns /\
    EVERY ^external_typed external_fns /\
    fallback_shape_mode_ok F fallback_fn /\
    OPTION_ALL ^fallback_typed fallback_fn /\
    ^internals_ok ==>
    ^run_word_kind
Proof
  cheat
QED

Theorem compile_generate_grouped_runtime_word_kind_eq:
  !groups internal_fns fallback_fn st1.
    compile_generate_grouped_runtime groups internal_fns fallback_fn
      (initial_compile_state "__entry") = ((),st1) /\
    EVERY (external_group_shape_mode_ok F) groups /\
    EVERY ^group_typed groups /\
    fallback_shape_mode_ok F fallback_fn /\
    OPTION_ALL ^fallback_typed fallback_fn /\
    ^internals_ok ==>
    ^run_word_kind
Proof
  cheat
QED

(* One run's set serves each function sealed out of it, at each function's own
   pointer parameters.  Intended supplier:
   extract_context_with_internals_every (loweringPackageInsts). *)
Theorem extract_context_word_kind_eq:
  !entry internal_fns st1 ctx data WK.
    extract_context_with_internals entry internal_fns st1 = SOME (ctx,data) /\
    word_kind_closed UNIV (state_insts st1) WK /\
    (!i u w. MEM i (state_insts st1) /\ i.inst_opcode = EQ /\
             i.inst_operands = [Var u; Var w] ==> u IN WK \/ w IN WK) ==>
    !f Q. MEM f ctx.ctx_functions ==>
      word_kind_closed Q (fn_insts f) WK /\
      !i u w. MEM i (fn_insts f) /\ i.inst_opcode = EQ /\
              i.inst_operands = [Var u; Var w] ==> u IN WK \/ w IN WK
Proof
  rpt gen_tac >> strip_tac >>
  `EVERY (\i. MEM i (state_insts st1)) (state_insts st1)` by simp[EVERY_MEM] >>
  drule_all_then assume_tac
    loweringPackageInstsTheory.extract_context_with_internals_every >>
  fs[EVERY_MEM, word_kind_closed_def] >> rpt strip_tac >> metis_tac[IN_UNIV]
QED

(* ===== The typing suppliers ===== *)

(* The declared disjunct of o2_lowered_bodies_live, in the form
   public_getters_typed has for the getters, with the defaults an entry point
   lowers.  Intended suppliers: check_contract_function_body_MEM, whose
   check_function_body types the substituted body and defaults,
   function_entry_env_fn_sigs and selected_entry_formals_mods. *)
Theorem live_declared_body_typed:
  !deploy layouts addr mods art src tops vis mut nr rr name args dflts ret body.
    check_contract deploy layouts addr mods = SOME art /\
    ALOOKUP mods src = SOME tops /\
    MEM (FunctionDecl vis mut nr rr name args dflts ret body) tops /\
    function_live layouts addr mods (live_functions layouts addr mods) (src,name) /\
    check_function_body_in_mode deploy vis ==>
    (?env env'.
       env.fn_sigs = art.cta_fn_sigs /\
       (!id t. FLOOKUP env.var_types id = SOME t ==>
          well_formed_type env.type_defs t) /\
       type_stmts env ret (subst_consts_stmts_mods (consts_env_mods mods) body) =
         SOME env') /\
    ?denv.
       denv.fn_sigs = art.cta_fn_sigs /\
       (!id t. FLOOKUP denv.var_types id = SOME t ==>
          well_formed_type denv.type_defs t) /\
       well_typed_exprs denv (subst_consts_exprs_mods (consts_env_mods mods) dflts)
Proof
  cheat
QED

(* env_ok's return-type conjunct at each environment the unit lowering
   packages; an ExternalSingle group holds the first one's package.  That
   the table's entry is the signature's ret_ty is
   selected_function_tables. *)
Theorem packaged_func_return_type:
  (!target mods ut nkeys fn.
     (FST (SND (set_external_package_target target
        (package_external_fn_unit mods ut nkeys fn)))).ce_func_return_type =
     build_func_return_type_mods mods) /\
  (!target mods ut nkeys ctor imm fn.
     (FST (SND (set_internal_package_target target
        (package_internal_fn_unit mods ut nkeys ctor imm fn)))).ce_func_return_type =
     build_func_return_type_mods mods) /\
  (!target mods ut nkeys fn package.
     set_fallback_package_target target
       (package_fallback_fn_unit mods ut nkeys fn) = SOME package ==>
     (FST package).ce_func_return_type = build_func_return_type_mods mods) /\
  (!target mods ut nkeys fn.
     (FST (set_constructor_package_target target
        (package_constructor_unit mods ut nkeys fn))).ce_func_return_type =
     build_func_return_type_mods mods) /\
  (!target mods ut nkeys fn common entries specs offset.
     package_external_group_unit mods target ut nkeys fn =
       ExternalDefaults common entries specs offset ==>
     common.ec_env.ce_func_return_type = build_func_return_type_mods mods)
Proof
  cheat
QED

(* ===== The deploy wrapper ===== *)

(* A constructor body compiles at NoneT, its declared return type by
   check_contract.  install_immutable_reservation leaves the functions
   alone. *)
Theorem compile_generate_deploy_word_kind_eq:
  !has_constructor runtime_size immutables_len constructor_args data_size
   internal_fns cenv body pay nr nkey ut st1.
    compile_generate_deploy has_constructor runtime_size immutables_len
      constructor_args data_size internal_fns cenv body pay nr nkey ut
      (initial_compile_state "__deploy") = ((),st1) /\
    (has_constructor ==>
       cenv_static_mode_ok F cenv /\ cenv.ce_return_pc = NONE /\
       ~supported_stmts_expr_exists (expr_shape_root_mode F) body /\
       ^(body_typed cenv ``SOME NoneT`` body) /\
       ^internals_ok) ==>
    ^run_word_kind
Proof
  cheat
QED
