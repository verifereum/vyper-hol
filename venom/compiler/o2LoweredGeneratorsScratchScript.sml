(*
 * Scratch, statements only: the generator steps under o2_lowered_fn_word_kind
 * (o2WalkFirstPathScratch), each a piece its assembly asks for.  Every
 * Theorem whose proof is `cheat` is a statement, not a result.
 *
 * Givers of the premises the texts share:
 * - the generator equation of each premise: lowered_runtime_generator and
 *   lowered_deploy_generator;
 * - shape_state: the landed shape walk (loweringShapeProps:
 *   compile_generate_runtime_shape_mode and its parts); the packages' shape
 *   predicates: packaged_shape_ok, and package_internal_fn_unit_shape for the
 *   internals;
 * - the frame premises: the previous step's word_kind_extension, and at the
 *   initial state the empty set;
 * - a package's body typing: o2_lowered_bodies_live, then
 *   live_declared_body_typed or a getters_typed text, carried to the package
 *   by packaged_body_return; its env_ok conjuncts from those,
 *   packaged_func_return_type, declared_func_return_type and
 *   live_callee_defaults_typed;
 * - acyclic_struct_metadata: lowered_compile_env_struct_metadata_acyclic.
 * The quotations env_ok, eq_clause and frame_pre are also in
 * o2LoweredWordKindScratch.
 *)
Theory o2LoweredGeneratorsScratch
Ancestors
  ricfWordKindTrial loweringShapeProps loweringShapeDefs moduleLowering
  vyperCompiler compileUnit compileVyper compileEnv exprLowering
  runtimeUnitShapeMods loweringLabelNamespace ctorDeployShapeMods
  fragFuelRuntime[qualified]
  vyperTypeContract vyperTypeSystem exprSimLayoutTransport
  context emitHelper venomInst vyperAST finite_map pred_set option pair list
  loweringPackageInsts[qualified] vyperTypeContractContext[qualified]
  whitelistCheckerDecls[qualified] bodySelectedCheckedBodySupportEnvMods[qualified]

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

(* What a step gives the next; word_kind_extension_trans takes the first
   conjunct per link. *)
val step_out = ``
  cs.cs_next_var <= cs'.cs_next_var /\ word_kind_extension Q cs WK cs' WK' /\
  ^eq_clause``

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
   parameter is a location.  Neither PARAM's output joins the set.  The
   return pc is not placed yet, so it is masked as in
   compile_internal_prologue_args_shape_mode. *)
fun unplaced ce =
  ``^ce with <|ce_return_pc := NONE; ce_ctor_exit_label := NONE|>``

Theorem compile_internal_prologue_args_word_kind_eq:
  !cenv params idx cs cenv' n cs' Q WK.
    compile_internal_prologue_args cenv params idx cs = ((cenv',n),cs') /\
    shape_state cs /\ ^frame_pre /\
    ^(locs_ok ``WK:string set`` ``cs:compile_state`` (unplaced cenv)) ==>
    ?WK'. ^step_out /\
          ^(locs_ok ``WK':string set`` ``cs':compile_state``
                    (unplaced ``cenv':compile_env``))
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

(* The internal functions one after another: compile_internal_function's step
   over the package list.  Each list step opens the package's own block, so the
   current label is asked of the descriptors and not of cs. *)
Theorem compile_internal_fn_bodies_word_kind_eq:
  !internal_fns cs r cs' Q WK.
    ^internals_ok /\
    compile_internal_fn_bodies internal_fns cs = (r,cs') /\
    shape_state cs /\ ^frame_pre ==>
    ?WK'. ^step_out
Proof
  Induct_on `internal_fns`
  >- (simp[compile_internal_fn_bodies_def, comp_return_def] >>
      rpt strip_tac >> gvs[] >> qexists_tac `WK` >>
      metis_tac[word_kind_extension_refl]) >>
  qx_gen_tac `package` >> PairCases_on `package` >>
  simp[Once compile_internal_fn_bodies_def, internal_fn_descriptors_def] >>
  rpt gen_tac >> disch_then (CONJUNCTS_THEN assume_tac) >>
  rename1 `internal_label_ok lbl` >>
  Cases_on `new_block lbl cs` >>
  rename1 `new_block lbl cs = (old,opened)` >>
  fs[comp_ignore_bind_def, comp_bind_def] >>
  pairarg_tac >> fs[oneTheory.one] >>
  rename1 `compile_internal_fn_bodies internal_fns mid = ((),final)` >>
  `shape_state opened` by metis_tac[shape_state_new_block] >>
  `opened.cs_current_bb = lbl /\ opened.cs_next_var = cs.cs_next_var /\
   state_insts opened = state_insts cs` by
    gvs[new_block_def, state_insts_def, all_blocks_def, MAP_APPEND, FLAT_APPEND] >>
  drule_at_then (Pos (el 4))
    (mp_tac o Q.ISPECL [`lbl:string`,`Q:num -> bool`,`WK:string -> bool`])
    compile_internal_function_word_kind_eq >>
  (impl_tac >-
    (fs[loweringStateRelDefsTheory.not_fresh_at_def] >>
     rpt conj_tac >> simp[] >>
     FIRST [(rename1 `IS_SOME (type_stmts typed_env _ _)` >>
             qexistsl_tac [`typed_env`,`rt`] >> simp[] >>
             rpt conj_tac >> first_assum ACCEPT_TAC),
            (rpt strip_tac >> res_tac)])) >>
  disch_then (qx_choose_then `WM` strip_assume_tac) >>
  `shape_state mid` by
    (fs[internal_fn_shape_mode_ok_def] >>
     drule_all (SRULE [] (Q.INST [`VP` |-> `combin$K T`, `static` |-> `F`]
       compile_internal_function_shape_mode)) >>
     rewrite_tac[shape_mode_step_def] >> disch_then drule >> simp[]) >>
  qpat_x_assum `!cs cs' Q WK. _`
    (qspecl_then [`mid`,`final`,`Q`,`WM`] mp_tac) >>
  (impl_tac >- (fs[word_kind_extension_def] >> first_assum ACCEPT_TAC)) >>
  disch_then (qx_choose_then `Wout` strip_assume_tac) >>
  qexists_tac `Wout` >>
  (conj_tac >- metis_tac[arithmeticTheory.LESS_EQ_TRANS] >>
   conj_tac >-
     (irule word_kind_extension_trans >> qexistsl_tac [`WM`,`mid`] >>
      fs[word_kind_extension_def] >> rpt conj_tac >> rpt strip_tac >>
      first_x_assum (drule_all_then mp_tac) >> simp[]) >>
   rpt strip_tac >> Cases_on `MEM i (state_insts mid)` >>
   fs[word_kind_extension_def, SUBSET_DEF] >> metis_tac[])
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

(* The fallback's code, in the block opened at its label, as it stands in
   compile_generate_runtime_linear_split. *)
Theorem compile_fallback_step_word_kind_eq:
  !fallback_fn cs r cs' Q WK.
    fallback_shape_mode_ok F fallback_fn /\
    OPTION_ALL ^fallback_typed fallback_fn /\
    (case fallback_fn of
       NONE => compile_empty_revert
     | SOME (fb_cenv, fb_pay, fb_nr, fb_key, fb_trans, fb_view, fb_body,
             fb_ty) =>
         compile_fallback_body fb_cenv fb_pay fb_nr fb_key fb_trans
           fb_view fb_body fb_ty) cs = (r,cs') /\
    jump_label_ok cs.cs_current_bb /\ shape_state cs /\ ^frame_pre ==>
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
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `sa = initial_compile_state "__entry"` >>
  qpat_assum `compile_generate_runtime _ _ _ _ Linear _ _ _ _ sa = _` mp_tac >>
  ONCE_REWRITE_TAC [fragFuelRuntimeTheory.compile_generate_runtime_linear_split] >>
  simp[comp_ignore_bind_def, comp_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> fs[oneTheory.one]) >> strip_tac >> gvs[] >>
  qabbrev_tac `pairs = MAP (\(sel,lbl,z). (sel,lbl)) selectors` >>
  `EVERY (\(sel,lbl). isPREFIX "fn_" lbl) pairs` by
    (fs[Abbr `pairs`, EVERY_MAP, EVERY_MEM, FORALL_PROD] >> first_assum ACCEPT_TAC) >>
  rename1 `fresh_label "fallback" sa = (lbl,sf)` >>
  rename1 `compile_linear_fn_checks mid pairs external_fns sd = ((),sx)` >>
  rename1 `emit_inst JMP [Label lbl] [] sx = ((),jump)` >>
  rename1 `new_block lbl jump = (old,sn)` >>
  rename1 `compile_internal_fn_bodies internal_fns se = ((),st1)` >>
  `shape_state sf /\ jump_label_ok lbl /\ ~label_sfx "dispatch" lbl` by
    (mp_tac (Q.SPECL [`F`,`jump_label_ok`,`K T`,`"fallback"`]
       (Q.INST [`VP` |-> `K T`] loweringShapeRulesTheory.shape_step_fresh_label_sfx_mode)) >>
     simp[shape_mode_stable_def, shape_mode_step_def] >> disch_then drule >>
     simp[Abbr `sa`, shape_state_initial_compile_state, jump_label_ok_def] >>
     `"fallback" <> "dispatch"` by simp[] >> metis_tac[loweringShapeRulesTheory.label_sfx_distinct]) >>
  `shape_state sd /\ plain_operand (K T) sd mid` by
    (drule_all (Q.INST [`VP` |-> `K T`, `static` |-> `F`] compile_linear_dispatch_prefix_shape_mode) >>
     simp[shape_mode_step_def] >> disch_then drule >> simp[]) >>
  `shape_state sx` by
    (drule_all (Q.INST [`VP` |-> `K T`, `static` |-> `F`] compile_linear_fn_checks_shape_mode) >>
     simp[shape_mode_step_def] >> disch_then drule >> simp[]) >>
  `shape_state jump` by
    (mp_tac (Q.SPECL [`F`,`jump_label_ok`,`K T`,`JMP`,`[Label lbl]`,`[]`]
       (Q.INST [`VP` |-> `K T`, `static` |-> `F`] shape_step_emit_inst_guarded_mode)) >>
     simp[shape_mode_stable_def, label_or_plain_def, stackPlanTypesTheory.is_label_operand_def,
          lowered_inst_mode_ok_def, mk_inst_def, unitShapeDefsTheory.raw_opcode_ok_def, unitShapeDefsTheory.inst_shape_ok_def,
          inst_jump_labels_ok_def, is_param_opcode_def, unitShapeDefsTheory.is_read0_opcode_def, unitShapeDefsTheory.label_positions_ok_def,
          shape_mode_step_def] >> disch_then drule >> simp[]) >>
  `shape_state sn /\ sn.cs_current_bb = lbl /\ sn.cs_next_var = jump.cs_next_var /\
   state_insts sn = state_insts jump /\ state_insts sf = []` by
    (conj_tac >- metis_tac[shape_state_new_block] >>
     gvs[new_block_def, fresh_label_def, state_insts_def, all_blocks_def, MAP_APPEND, FLAT_APPEND, Abbr `sa`, initial_compile_state_def]) >>
  `compile_generate_runtime selectors external_fns [] fallback_fn Linear bucket_count
     fn_metadata_bytes dense_buckets entry_info sa = ((),se)` by
    (simp[fragFuelRuntimeTheory.compile_generate_runtime_linear_split, comp_ignore_bind_def,
          comp_bind_def, comp_return_def, compile_internal_fn_bodies_def, Abbr `pairs`] >> simp[]) >>
  `shape_state se` by
    (qspecl_then [`selectors`,`external_fns`,`fallback_fn`,`bucket_count`,
       `fn_metadata_bytes`,`dense_buckets`,`entry_info`] mp_tac
       (Q.INST [`VP` |-> `K T`, `static` |-> `F`] compile_linear_runtime_entry_shape_mode) >>
     simp[shape_mode_step_def] >> disch_then drule >> simp[Abbr `sa`, shape_state_initial_compile_state]) >>
  mp_tac (Q.SPECL [`lbl`,`pairs`,`external_fns`,`sf`,`()`,`jump`,`UNIV`,`{}`]
    compile_linear_dispatch_word_kind_eq |> SIMP_RULE (srw_ss()) [comp_bind_def, comp_ignore_bind_def, word_kind_closed_def]) >> fs[] >>
  disch_then (qx_choose_then `WD` strip_assume_tac) >>
  qspecl_then [`fallback_fn`,`sn`,`()`,`se`,`UNIV`,`WD`] mp_tac compile_fallback_step_word_kind_eq >>
  (impl_tac >- (fs[word_kind_extension_def, loweringStateRelDefsTheory.not_fresh_at_def] >> rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (qx_choose_then `WKf` strip_assume_tac) >>
  qspecl_then [`internal_fns`,`se`,`()`,`st1`,`UNIV`,`WKf`] mp_tac compile_internal_fn_bodies_word_kind_eq >>
  (impl_tac >- (fs[word_kind_extension_def] >> first_assum ACCEPT_TAC)) >>
  disch_then (qx_choose_then `WKout` strip_assume_tac) >> qexists_tac `WKout` >>
  fs[word_kind_extension_def, SUBSET_DEF] >>
  map_every (fn pat => qpat_assum pat mp_tac)
    [`!i u w. _ ==> _ IN WD \/ _`, `!i u w. _ ==> _ IN WKf \/ _`,
     `!i u w. _ ==> _ IN WKout \/ _`, `!x. x IN WD ==> x IN WKf`, `!x. x IN WKf ==> x IN WKout`, `state_insts sn = state_insts jump`] >>
  POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]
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
  rpt gen_tac >> strip_tac >>
  drule_all_then assume_tac
    vyperTypeContractContextTheory.check_contract_function_body_MEM >>
  drule_then strip_assume_tac
    bodySelectedCheckedBodySupportEnvModsTheory.selected_entry_formals_mods >>
  qpat_x_assum `check_function_body _ _ _ _ _ _ _ _ _ _ _ _`
    (MAP_EVERY ASSUME_TAC o CONJUNCTS o
     SIMP_RULE bool_ss [check_function_body_def, LET_THM]) >>
  conj_tac
  >- (qpat_x_assum `IS_SOME (type_stmts _ _ (subst_consts_stmts_mods _ _))`
        (strip_assume_tac o REWRITE_RULE [IS_SOME_EXISTS]) >>
      rename1 `type_stmts _ _ (subst_consts_stmts_mods _ _) = SOME body_env` >>
      qexistsl_tac [`function_entry_env art mods src vis args`, `body_env`] >>
      SIMP_TAC bool_ss [whitelistCheckerDeclsTheory.function_entry_env_fn_sigs] >>
      conj_tac
      >- (rpt strip_tac >> irule assignable_type_well_formed >>
          first_x_assum (drule_then strip_assume_tac) >> first_assum ACCEPT_TAC) >>
      first_assum ACCEPT_TAC) >>
  qexists_tac `defaults_env (function_entry_env art mods src vis args)` >>
  reverse conj_tac
  >- (conj_tac >- simp[defaults_env_def] >> first_assum ACCEPT_TAC) >>
  simp[defaults_env_def, whitelistCheckerDeclsTheory.function_entry_env_fn_sigs]
QED

(* env_ok's return-type conjunct at each environment the unit lowering
   packages; an ExternalSingle group holds the first one's package.  That
   the table's entry is the signature's ret_ty is
   declared_func_return_type. *)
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

(* The table's entry at a signature is its return type.  Intended suppliers:
   selected_function_tables (bodyIntCallArgMetadataMods, a Triviality) and
   build_contract_type_artifact_fn_sigs_declared_sound. *)
Theorem declared_func_return_type:
  !deploy layouts addr mods art fid sig.
    check_contract deploy layouts addr mods = SOME art /\
    FLOOKUP art.cta_fn_sigs fid = SOME sig ==>
    build_func_return_type_mods mods (nsid_to_string fid) = sig.ret_ty
Proof
  cheat
QED

(* ===== The packages ===== *)

(* A package holds its function's body and return type, at an environment with
   the unit's struct fields and callee defaults; a function with defaults is
   split into its common body and the default expressions. *)
val src = ``src : num option``

val packaged_ret = ``if ret = NoneT then NONE else SOME ret``

fun packaged_env src vis ce = ``
  (^ce).ce_struct_fields =
    (build_compile_env_unit mods ^src ^vis mut (name:string) args ret body ut)
      .ce_struct_fields /\
  (^ce).ce_func_defaults = build_func_defaults_mods mods``

Theorem packaged_body_return:
  (!target mods ut nkeys src mut nr rr name args dflts ret body.
     ?lbl cenv pos_args min_cds pay nkey iv.
       set_external_package_target target
         (package_external_fn_unit mods ut nkeys
            (src,mut,nr,rr,name,args,dflts,ret,body)) =
         (lbl,cenv,pos_args,min_cds,pay,nr,nkey,ut,iv,body,^packaged_ret) /\
       ^(packaged_env src ``External`` cenv)) /\
  (!target mods ut nkeys ctor imm src mut nr rr name args dflts ret body.
     ?lbl cenv params rb nkey iv.
       set_internal_package_target target
         (package_internal_fn_unit mods ut nkeys ctor imm
            (src,mut,nr,rr,name,args,dflts,ret,body)) =
         (lbl,cenv,params,rb,nr,nkey,ut,iv,ctor,(if ctor then imm else 0),
          body,^packaged_ret) /\
       ^(packaged_env src ``Internal`` cenv)) /\
  (!target mods ut nkeys src mut nr rr name args dflts ret body.
     ?cenv pay nkey iv.
       set_fallback_package_target target
         (package_fallback_fn_unit mods ut nkeys
            (SOME (src,mut,nr,rr,name,args,dflts,ret,body))) =
         SOME (cenv,pay,nr,nkey,ut,iv,body,^packaged_ret) /\
       ^(packaged_env src ``External`` cenv)) /\
  (!target mods ut nkeys mut nr rr name args dflts ret body.
     ?cenv pos_args pay nkey.
       set_constructor_package_target target
         (package_constructor_unit mods ut nkeys
            (mut,nr,rr,name,args,dflts,ret,body)) =
         (cenv,pos_args,pay,nr,nkey,ut,body,ret) /\
       ^(packaged_env ``NONE : num option`` ``Deploy`` cenv)) /\
  (!target mods ut nkeys src mut nr rr name args dflts ret body.
     (NULL dflts ==>
      ?sel.
        package_external_group_unit mods target ut nkeys
          (src,mut,nr,rr,name,args,dflts,ret,body) =
        ExternalSingle sel
          (set_external_package_target target
             (package_external_fn_unit mods ut nkeys
                (src,mut,nr,rr,name,args,dflts,ret,body)))) /\
     (~NULL dflts ==>
      ?common entries specs offset.
        package_external_group_unit mods target ut nkeys
          (src,mut,nr,rr,name,args,dflts,ret,body) =
        ExternalDefaults common entries specs offset /\
        common.ec_body = body /\ common.ec_return = ^packaged_ret /\
        ^(packaged_env src ``External`` ``common.ec_env``) /\
        !id ty e. MEM (id,ty,e) specs ==> MEM (e:expr) dflts))
Proof
  cheat
QED

(* The shape premises of the generators at the unit's packages use the
   exported runtime, fallback and constructor package shape theorems.
   The internals have package_internal_fn_unit_shape. *)
Theorem packaged_shape_ok:
  (!target mods ut nkeys fn.
     external_fn_shape_mode_ok F
       (set_external_package_target target
          (package_external_fn_unit mods ut nkeys fn))) /\
  (!target mods ut nkeys fn.
     external_group_shape_mode_ok F
       (package_external_group_unit mods target ut nkeys fn)) /\
  (!target mods ut nkeys fb.
     fallback_shape_mode_ok F
       (set_fallback_package_target target
          (package_fallback_fn_unit mods ut (nkeys : string -> num) fb))) /\
  (!target mods ut nkeys fn cenv pos_args pay nr nkey ut' body ret.
     set_constructor_package_target target
       (package_constructor_unit mods ut nkeys fn) =
       (cenv,pos_args,pay,nr,nkey,ut',body,ret) ==>
     cenv_static_mode_ok F cenv /\ cenv.ce_return_pc = NONE /\
     ~supported_stmts_expr_exists (expr_shape_root_mode F) body)
Proof
  rpt conj_tac
  >- simp[package_external_fn_unit_shape_dynamic]
  >- simp[package_external_group_unit_shape_from_package,
          package_external_fn_unit_shape_dynamic]
  >- (rpt gen_tac >> MATCH_ACCEPT_TAC packaged_fallback_shape_dynamic)
  >> metis_tac[packaged_constructor_shape_dynamic]
QED

(* ===== The lowering unfolded ===== *)

val classified = ``classify_functions_unit mods exps = (exts,ints,fb,cf,ctors)``

(* Typed as the classification has them; the packagers alone are
   polymorphic. *)
fun classified_var nm =
  first (fn v => fst (dest_var v) = nm) (free_vars classified)
val exts = classified_var "exts"
val ints = classified_var "ints"
val fb = classified_var "fb"
val cf = classified_var "cf"
val ctors = classified_var "ctors"

val nkeys = ``K global_nonreentrant_slot : string -> num``

val runtime_externals = ``
  MAP (set_external_package_target rp.rpol_target o
       package_external_fn_unit mods T ^nkeys) ^exts``

val runtime_groups = ``
  MAP (package_external_group_unit mods rp.rpol_target T ^nkeys) ^exts``

val runtime_internals = ``
  MAP (set_internal_package_target rp.rpol_target o
       package_internal_fn_unit mods T ^nkeys F 0)
    (order_internals_unit
       (runtime_internal_order_unit (exported_runtime_fns mods exps)
          (main_module mods) ^ints) ^ints)``

val runtime_fallback = ``
  set_fallback_package_target rp.rpol_target
    (package_fallback_fn_unit mods T ^nkeys ^fb)``

val runtime_selectors = ``
  build_selectors (type_env_all_modules mods) (MAP SND ^exts)``

val immutables = ``
  compute_immutables_len_unit
    (get_struct_fields (make_struct_fields_map_mods mods)) mods``

(* A deploy without a constructor packages no internals. *)
val deploy_internals = ``
  if IS_SOME ^cf then
    MAP (set_internal_package_target rp.rpol_target o
         package_internal_fn_unit mods T ^nkeys T ^immutables)
      (order_internals_unit (deploy_internal_order_unit ^cf (^ints ++ ^ctors))
         (^ints ++ ^ctors))
  else []``

val deploy_constructor = ``
  set_constructor_package_target rp.rpol_target
    (case ^cf of
       SOME g => package_constructor_unit mods T ^nkeys g
     | NONE => (ARB,[],F,F,0,F,[],NoneT))``

(* The generator is the lowering's own choice: groups when some external has
   defaults, else the selector runtime, whose dispatch is Linear by
   lowering_policy_ok. *)
Theorem lowered_runtime_generator:
  !mods exps rp unit exts ints fb cf ctors.
    lower_vyper_runtime_unit_mods mods exps rp = SOME unit /\
    ^classified ==>
    ?st1.
      (if EXISTS (external_has_defaults o SND) exts then
         compile_generate_grouped_runtime ^runtime_groups ^runtime_internals
           ^runtime_fallback (initial_compile_state "__entry") = ((),st1)
       else
         compile_generate_runtime ^runtime_selectors ^runtime_externals
           ^runtime_internals ^runtime_fallback Linear 0 0 []
           (build_dense_entry_info ^runtime_selectors ^runtime_externals)
           (initial_compile_state "__entry") = ((),st1)) /\
      extract_context_with_internals "__entry" ^runtime_internals st1 =
        SOME (unit.cu_context,unit.cu_data_segment)
Proof
  rpt gen_tac >> strip_tac >>
  Cases_on `EXISTS (external_has_defaults o SND) exts` >>
  qpat_x_assum `lower_vyper_runtime_unit_mods _ _ _ = SOME _` mp_tac >>
  simp[lower_vyper_runtime_unit_mods_def, AllCaseEqs()] >> strip_tac
  >~ [`run_grouped_lowering _ _ _ _ _ = SOME _`] >-
   (qpat_x_assum `run_grouped_lowering _ _ _ _ _ = SOME _` mp_tac >>
    simp[run_grouped_lowering_def] >> pairarg_tac >>
    simp[AllCaseEqs()] >> strip_tac >> gvs[] >>
    rename1 `extract_context_with_internals "__entry" _ final = SOME _` >>
    qexists_tac `final` >> simp[])
  >~ [`run_lowering _ _ _ _ _ _ _ _ _ _ = SOME _`] >-
   (qpat_x_assum `run_lowering _ _ _ _ _ _ _ _ _ _ = SOME _` mp_tac >>
    simp[run_lowering_def] >> pairarg_tac >>
    simp[AllCaseEqs()] >> strip_tac >> gvs[lowering_policy_ok_def] >>
    rename1 `extract_context_with_internals "__entry" _ final = SOME _` >>
    qexists_tac `final` >> simp[])
QED

Theorem lowered_deploy_generator:
  !mods exps rp runtime_bc unit exts ints fb cf ctors.
    lower_vyper_deploy_unit_mods mods exps rp runtime_bc = SOME unit /\
    ^classified ==>
    ?cenv pos_args pay nr nkey ut body ret st1 ctx data.
      ^deploy_constructor = (cenv,pos_args,pay,nr,nkey,ut,body,ret) /\
      compile_generate_deploy (IS_SOME cf) (LENGTH runtime_bc) ^immutables
        pos_args 0 ^deploy_internals cenv body pay nr nkey ut
        (initial_compile_state "__deploy") = ((),st1) /\
      extract_context_with_internals "__deploy" ^deploy_internals st1 =
        SOME (ctx,data) /\
      unit.cu_context = install_immutable_reservation ^immutables ctx
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `lower_vyper_deploy_unit_mods _ _ _ _ = SOME _` mp_tac >>
  simp[lower_vyper_deploy_unit_mods_def] >> pairarg_tac >>
  simp[AllCaseEqs()] >> strip_tac >>
  qpat_x_assum `run_deploy_lowering _ _ _ _ _ _ _ _ _ _ _ _ _ "__deploy" = SOME _` mp_tac >>
  simp[run_deploy_lowering_def] >> pairarg_tac >>
  simp[AllCaseEqs()] >> strip_tac >> gvs[] >>
  metis_tac[]
QED

(* ===== The deploy wrapper ===== *)

(* The deploy unit's functions are the extracted ones. *)
Theorem install_immutable_reservation_functions:
  !imm ctx.
    (install_immutable_reservation imm ctx).ctx_functions = ctx.ctx_functions
Proof
  cheat
QED

(* A constructor returns nothing.  Intended supplier:
   check_contract_function_header, whose function_header_ok says it of every
   Deploy declaration. *)
Theorem checked_constructor_return_type:
  !deploy layouts addr mods art exps exts ints fb mut nr rr name args dflts
   ret body ctors.
    check_contract deploy layouts addr mods = SOME art /\
    classify_functions_unit mods exps =
      (exts,ints,fb,SOME (mut,nr,rr,name,args,dflts,ret,body),ctors) ==>
    ret = NoneT
Proof
  cheat
QED

(* A constructor body compiles at NoneT, its declared return type by
   checked_constructor_return_type. *)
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
