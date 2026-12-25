(*
 * Scratch: the word-kind claims of the lowering's compilation steps and the
 * typing givers of its packaged bodies.  The texts stood in o2WalkSrcInv and
 * are verbatim; a quotation both theories read is written in both.  They are
 * below o2WalkFirstPathScratch, whose o2_lowered_fn_word_kind cites them.
 * Every placeholder is admitted with cheat.
 *)
Theory o2LoweredWordKindScratch
Ancestors
  o2WalkExprEq loweringShapeProps
  whitelistCheckerDecls exprSafeOperand defaultDispatchModsGetter vyperTypeContractGetter vyperGetter constSubstMods
  linkedGetterConstantSubstitution linkedConstantReplacementTyping linkedConstantReplacementValue
  vyperLinkedConstantSlotReplay vyperTypeEntryDefaults venomFnInstsProofs
  bodyIntCallOmittedDefaultsMods compileEnv constSubstCorrect ctorCallFreeRules
  ctorCallFreeValues exprLoweringProps loweringShapeDefs loweringStateRelDefs
  vyperTypeContractContext vyperTypeContractStaticMaps vyperTypeExternalDefaults
  vyperCompiler compileUnit linkedUnitMemory vyperTypeContract venomCompilerWf
  venomWf venomInst pointerConfinedDefs ricfWordKindTrial
  finite_map pred_set alist indexedLists rich_list list While

val lowering_succeeds = ``
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit``

val lowering_premises = ``
  ^lowering_succeeds /\
  check_contract deploy layouts addr mods = SOME art /\ unit_wf unit``

(* Typed as in lowering_premises: exports_ok alone leaves the layouts
   polymorphic. *)
fun premise_var nm =
  first (fn v => fst (dest_var v) = nm) (free_vars lowering_premises)
val checked_exports =
  ``exports_ok ^(premise_var "layouts") addr mods ^(premise_var "exps")``

(* ===== The equality line ===== *)

(* Coverage: every body the lowering packages is a public getter of the main
   module or a live, mode-checked declaration, so check_toplevel_body types
   it.  Internals: packaged_runtime_internal_live, packaged_deploy_internal_live
   and linked_live_functions_function_live.  Externals and the fallback: the
   main module's allocation (check_contract) or the export's (exports_ok). *)
Theorem o2_lowered_bodies_live:
  !deploy mods exps rp runtime_bc unit layouts addr art exts ints fb cf ctors
   src f.
    ^lowering_premises /\ ^checked_exports /\
    classify_functions_unit mods exps = (exts,ints,fb,cf,ctors) /\
    MEM (src,f)
      (if deploy then
         order_internals_unit (deploy_internal_order_unit cf (ints ++ ctors))
           (ints ++ ctors) ++
         (case cf of NONE => [] | SOME g => [(NONE,g)])
       else
         exts ++
         order_internals_unit
           (runtime_internal_order_unit (exported_runtime_fns mods exps)
              (main_module mods) ints) ints ++
         (case fb of NONE => [] | SOME p => [p])) ==>
    ((?tops decl getter.
        ALOOKUP mods src = SOME tops /\
        module_allocated layouts addr src tops /\
        MEM decl tops /\ public_getter_src src decl = SOME getter /\
        f = subst_consts_fn_mods (consts_env_mods mods) getter) \/
     (?tops vis mut nr rr name args dflts ret body.
        ALOOKUP mods src = SOME tops /\
        MEM (FunctionDecl vis mut nr rr name args dflts ret body) tops /\
        f = subst_consts_fn_mods (consts_env_mods mods)
              (mut,nr,rr,name,args,dflts,ret,body) /\
        function_live layouts addr mods (live_functions layouts addr mods)
          (src,name) /\
        check_function_body_in_mode deploy vis)) /\
    (!mut nr rr name args dflts ret body callee_src callee_name.
       f = (mut,nr,rr,name,args,dflts,ret,body) /\
       MEM (callee_src,callee_name) (function_int_calls dflts body) ==>
       ?sig callee.
         FLOOKUP art.cta_fn_sigs (callee_src,callee_name) = SOME sig /\
         venomInst$lookup_function
           (internal_fn_label
             (build_func_ids_mods 0 mods (nsid_to_string (callee_src,callee_name)))
             (nsid_to_string (callee_src,callee_name)) sig.param_types deploy)
           unit.cu_context.ctx_functions = SOME callee)
Proof
  cheat
QED

(* What every word-kind claim asks of its typing environment: well-formed
   local types, the compile env's return types, and typed defaults for every
   callee the environment can name (an IntCall compiles the omitted defaults
   in its frame).  The last conjunct is what live_callee_defaults_typed
   supplies. *)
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

(* An EQ emitted between cs and cs' compares a word-kind variable. *)
val eq_clause = ``
  !i u w. MEM i (state_insts cs') /\ ~MEM i (state_insts cs) /\
          i.inst_opcode = EQ /\ i.inst_operands = [Var u; Var w] ==>
          u IN WK' \/ w IN WK'``

(* The kernel's frame premises at cs. *)
val frame_pre = ``
  (!v. v IN WK ==> not_fresh_at cs v) /\
  (!i x. MEM i (state_insts cs) /\ MEM x i.inst_outputs ==>
         not_fresh_at cs x) /\
  word_kind_closed Q (state_insts cs) WK``

(* The strengthened word-kind claim: word_kind_general_claim with one more
   conjunct inside each typing implication, not guarded by the word type: an
   EQ the compilation emits compares a word-kind variable.  In place it is
   the new body of word_kind_general_claim_def. *)
fun word_kind_eq_clause compiled typed guard = ``
  acyclic_struct_metadata cenv.ce_struct_fields /\
  ^compiled = (vv, cs') /\ ^frame_pre ==>
  ?WK'. word_kind_extension Q cs WK cs' WK' /\
        (!env. well_typed_expr env ^typed /\ ^env_ok ==>
         (^guard ==>
          is_word_type (vv_type vv) /\
          (!t u. vv = StackValue t (Var u) ==> u IN WK')) /\
         ^eq_clause)``

Theorem compile_expr_word_kind_eq:
  (!cenv ty e cs. !vv cs' Q WK.
     ^(word_kind_eq_clause ``compile_expr cenv ty e cs`` ``e : expr``
                           ``is_word_type (expr_type e)``)) /\
  (!cenv ann ty bi args cs. !vv cs' Q WK.
     ^(word_kind_eq_clause ``compile_builtin_dispatch cenv ann ty bi args cs``
                           ``Builtin ann bi args`` ``is_word_type ann``)) /\
  (!cenv ann ty tb ret_ty args cs. !vv cs' Q WK.
     ^(word_kind_eq_clause
         ``compile_type_builtin_dispatch cenv ann ty tb ret_ty args cs``
         ``TypeBuiltin ann tb ret_ty args`` ``is_word_type ann``))
Proof
  simp_tac bool_ss [GSYM AND_IMP_INTRO] >>
  MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [GSYM AND_IMP_INTRO]
    o2WalkExprEqTheory.compile_expr_word_kind_eq_checked)
QED

(* The statement-level claim, over the mutual statement compilers, in the
   expression claim's frame; the typing antecedent is what the coverage
   gives per body (check_function_body's type_stmts).  The typing return
   type is the compile one or NoneT: a void body compiles at BaseT BoolT
   (compile_guarded_body) but types at NoneT, and only Return reads it
   (type_stmt's Return arms; compile_stmt's Return NONE arm ignores ty). *)
val ret_tie = ``rt = ty \/ rt = NoneT``

fun word_kind_stmt_clause compiled typed = ``
  acyclic_struct_metadata cenv.ce_struct_fields /\
  ^compiled = (r, cs') /\ ^frame_pre /\
  loweringShapeProps$cenv_shape_mode_ok (\x. x NOTIN WK) F cs cenv /\
  shape_state cs /\ loop_ctx_shape_ok lctx ==>
  ?WK'. word_kind_extension Q cs WK cs' WK' /\
        (!env rt. IS_SOME ^typed /\ ^ret_tie /\ ^env_ok ==> ^eq_clause)``

Theorem compile_stmt_word_kind_eq:
  (!cenv lctx ty s cs. !r cs' Q WK.
     ^(word_kind_stmt_clause ``compile_stmt cenv lctx ty s cs``
                             ``type_stmt env rt s``)) /\
  (!cenv lctx ty ss cs. !r cs' Q WK.
     ^(word_kind_stmt_clause ``compile_stmts cenv lctx ty ss cs``
                             ``type_stmts env rt ss``))
Proof
  cheat
QED

(* An omitted default of a callee the checked signatures name types, with the
   artifact's signatures and no locals (defaults_env of the callee's entry
   environment): check_signature_properties gives function_live, then
   check_toplevel_body the defaults conjuncts of check_function_body.  This
   is env_ok's last conjunct for every env with fn_sigs = art.cta_fn_sigs. *)
Theorem live_callee_defaults_typed:
  !mode layouts addr mods art cenv fid ds d.
    check_contract mode layouts addr mods = SOME art /\
    cenv.ce_func_defaults = build_func_defaults_mods mods /\
    fid IN FDOM art.cta_fn_sigs /\
    ALOOKUP cenv.ce_func_defaults (nsid_to_string fid) = SOME ds /\
    MEM d ds ==>
    ?denv. denv.fn_sigs = art.cta_fn_sigs /\
      (!id t. FLOOKUP denv.var_types id = SOME t ==>
         well_formed_type denv.type_defs t) /\
      well_typed_expr denv d
Proof
  rpt gen_tac >> PairCases_on `fid` >> strip_tac >>
  drule check_contract_artifact_fields >> strip_tac >>
  `?sig. FLOOKUP art.cta_fn_sigs (fid0,fid1) = SOME sig` by
    fs[FLOOKUP_DEF] >>
  qpat_x_assum `FLOOKUP art.cta_fn_sigs _ = SOME sig` mp_tac >>
  simp[FLOOKUP_DRESTRICT_SOME] >> strip_tac >>
  drule_all build_contract_type_artifact_fn_sigs_declared_sound >> strip_tac >>
  drule_then assume_tac check_contract_runtime_namespaces >>
  drule_all default_selected_table >>
  Cases_on `vis = Internal` >> gvs[] >> strip_tac >> gvs[] >>
  `check_function_body_in_mode mode Internal` by simp[check_function_body_in_mode_def] >>
  drule_all check_contract_function_body_MEM >>
  simp[check_function_body_def, LET_THM, defaults_env_function_entry_env] >>
  strip_tac >> qexists_tac `artifact_env art mods fid0` >>
  `well_typed_expr (artifact_env art mods fid0) d` by
    (irule frame_well_typed_exprs_member >>
     qexists_tac `subst_consts_exprs_mods (consts_env_mods mods) dflts` >> simp[]) >>
  asm_simp_tac (srw_ss()) [artifact_env_def]
QED

(* The getter disjunct of o2_lowered_bodies_live: a synthesized getter body
   types as check_function_body types a declared one, in an environment with
   the artifact's signatures and well-formed local types.  Landed only for
   one supported module (external_lookup_body_typing, via
   external_getter_tuple). *)
Theorem getter_body_without_replacement[local]:
  is_public_getter_decl name decl /\
  external_getter_tuple src decl = SOME (mut,nr,args,dflts,ret,ss) /\
  ~(?vis init g id ty slot. decl = VariableDecl vis (Constant init (SOME g)) id ty slot) /\
  ALOOKUP E (src,name) = NONE ==>
  subst_consts_stmts_mods E ss = ss
Proof
  `!e k v. subst_consts_expr_mods E (SND (SND (build_getter e k v 0))) =
       SND (SND (build_getter (subst_consts_expr_mods E e) k v 0))` by
    (rpt gen_tac >> Cases_on `build_getter e k v 0` >> Cases_on `r` >>
     drule_then (qspec_then `E` mp_tac) build_getter_subst_mods >> simp[]) >>
  Cases_on `decl` >> simp[external_getter_tuple_def, is_public_getter_decl_def] >>
  Cases_on `v` >> simp[external_getter_tuple_def, is_public_getter_decl_def] >>
  simp[variable_getter_def, getter_def, pairTheory.UNCURRY, AllCaseEqs()] >>
  rpt strip_tac >> gvs[subst_consts_stmt_mods_def, subst_consts_expr_mods_def]
QED

(* The getter disjunct of o2_lowered_bodies_live supplies the owner and
   source declaration of the synthesized getter. *)
Theorem public_getters_typed:
  !layouts (addr:160 word) mods art src tops decl mut nr rr name args dflts ret body.
    check_contract F layouts addr mods = SOME art /\
    EVERY (no_neg_exp_expr o SND) (consts_env_mods mods) /\
    ALOOKUP mods src = SOME tops /\ module_allocated layouts addr src tops /\
    MEM decl tops /\
    public_getter_src src decl = SOME (mut,nr,rr,name,args,dflts,ret,body) ==>
    ?env env'.
      env.fn_sigs = art.cta_fn_sigs /\
      (!id t. FLOOKUP env.var_types id = SOME t ==>
         well_formed_type env.type_defs t) /\
      type_stmts env ret (subst_consts_stmts_mods (consts_env_mods mods) body) =
        SOME env'
Proof
  rpt gen_tac >> simp[tagged_getter_source_tuple] >> strip_tac >>
  drule_all checked_public_getter_body_typing_package >> strip_tac >>
  drule_all checked_public_getter_args_well_formed >> strip_tac >>
  qabbrev_tac `env = function_entry_env art mods src External args` >>
  `env.type_defs = type_env_all_modules mods` by
    (simp[Abbr `env`, function_entry_env_def] >>
     `!xs en. (FOLDL (\e (id,ty). extend_local e id ty F) en xs).type_defs = en.type_defs`
       suffices_by simp[artifact_env_def] >>
     Induct >> simp[] >> Cases >> simp[vyperTypeSystemTheory.extend_local_def]) >>
  `env.fn_sigs = art.cta_fn_sigs` by simp[Abbr `env`, function_entry_env_fn_sigs] >>
  `!id t. FLOOKUP env.var_types id = SOME t ==> well_formed_type env.type_defs t` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `!n ty. FLOOKUP env.var_types n = SOME ty ==> ?id. _`
       (drule_then (qx_choose_then `arg_id` strip_assume_tac)) >>
     qpat_assum `!arg. MEM arg args ==> _` (qspec_then `(arg_id,t)` assume_tac) >>
     res_tac >> fs[pairTheory.SND] >> first_assum ACCEPT_TAC) >>
  rename1 `external_getter_tuple src decl = SOME (mut,nr,args,dflts,ret,getter_body)` >>
  `?out. type_stmts env ret (subst_consts_stmts_mods (consts_env_mods mods) getter_body) = SOME out`
    suffices_by (disch_then (qx_choose_then `out` assume_tac) >>
                 qexistsl_tac [`env`,`out`] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  Cases_on `?vis init g id ty slot. decl = VariableDecl vis (Constant init (SOME g)) id ty slot`
  >- (gvs[] >> Cases_on `vis` >> gvs[is_public_getter_decl_def] >>
      drule_all check_contract_toplevel_decl_MEM_checked >> strip_tac >>
      drule_all constant_public_getter_base_typing_mods >> simp[Abbr `env`]) >>
  Cases_on `ALOOKUP (consts_env_mods mods) (src,name)`
  >- (drule_all getter_body_without_replacement >> strip_tac >>
      qexists_tac `env_after` >> asm_rewrite_tac []) >>
  rename1 `ALOOKUP (consts_env_mods mods) (src,name) = SOME replacement` >>
  `?init last. initial_immutables (type_env_all_modules mods) mods = SOME init /\
      constants_fold mods init (constants_order mods) = SOME last` by
    (qpat_assum `check_contract F _ _ _ = _` mp_tac >>
     simp[NoAsms, check_contract_def, LET_THM, contract_constants_ok_def, AllCaseEqs()] >>
     strip_tac >> Cases_on `initial_immutables (type_env_all_modules mods) mods` >>
     gvs[optionTheory.IS_SOME_EXISTS]) >>
  `!s ts. MEM (s,ts) mods ==>
     ?cells. constants_fold_module mods last s ts FEMPTY = SOME cells /\
       cells SUBMAP get_source_immutables s last` by
    (mp_tac (Q.INST [`dst` |-> `last`, `mode` |-> `F`]
       (INST_TYPE [alpha |-> ``:160 word``] checked_ordered_fold_slot_replay_mode)) >>
     simp[]) >>
  drule_all checked_linked_constant_replacement_value >> strip_tac >>
  `well_typed_expr (artifact_env art mods src) replacement` by
    (drule_all checked_linked_constant_replacements_typed >>
     disch_then (qspec_then `src` ACCEPT_TAC)) >>
  `ts = tops` by
    (qpat_assum `ALOOKUP mods src = SOME tops` (fn owner =>
       qpat_assum `ALOOKUP mods src = SOME ts` (ACCEPT_TAC o REWRITE_RULE [owner, optionTheory.SOME_11] o SYM))) >>
  qpat_x_assum `ts = tops` SUBST_ALL_TAC >>
  `decl = VariableDecl vis (Constant init' gb) name ty slot` by
    (`ALL_DISTINCT (FLAT (MAP (toplevel_vtype_keys_toplevel src) tops))` by
       (drule_then assume_tac check_contract_runtime_namespaces >>
        irule contract_namespaces_ok_module_toplevel_vtype_keys >>
        metis_tac[ALOOKUP_MEM]) >>
     irule (INST_TYPE [beta |-> ``:num option # string``] all_distinct_flat_map_unique) >>
     qexistsl_tac [`toplevel_vtype_keys_toplevel src`,`tops`,`(src,name)`] >>
     simp[toplevel_vtype_keys_toplevel_def] >>
     qpat_x_assum `is_public_getter_decl name decl` mp_tac >>
     Cases_on `decl` >> simp[NoAsms, is_public_getter_decl_def, toplevel_vtype_keys_toplevel_def] >>
     (rename1 `is_public_getter_decl name (VariableDecl visibility _ _ _ _) ==> _` ORELSE
      rename1 `is_public_getter_decl name (HashMapDecl visibility _ _ _ _ _) ==> _`) >>
     Cases_on `visibility` >> simp[NoAsms, is_public_getter_decl_def]) >>
  `well_typed_expr env replacement` by
    (simp[Abbr `env`] >> irule constant_expr_function_entry_typing >> simp[]) >>
  `well_formed_type env.type_defs ty` by
    (qpat_assum `expr_type replacement = _` (SUBST1_TAC o SYM) >>
     irule well_typed_expr_type_well_formed >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  Cases_on `vis` >> Cases_on `gb` >> gvs[is_public_getter_decl_def] >>
  qexists_tac `env_after` >>
  rename1 `external_getter_tuple src (VariableDecl (Public guard) (Constant init' NONE) name _ slot) = _` >>
  mp_tac (Q.INST [`gb` |-> `NONE`, `init` |-> `init'`, `vis` |-> `guard`,
     `ty` |-> `expr_type replacement`, `r` |-> `replacement`, `mods` |-> `mods`,
     `src` |-> `src`, `name` |-> `name`, `slot` |-> `slot`, `args` |-> `args`,
     `mut` |-> `mut`, `nr` |-> `nr`, `fbody` |-> `getter_body`,
     `ret` |-> `ret`, `E` |-> `consts_env_mods mods`, `env` |-> `env`,
     `env'` |-> `env_after`] constant_public_getter_typing_mods) >>
  simp[] >> rpt strip_tac >>
  qpat_assum `!id ty. MEM (id,ty) args ==> _ /\ _` (drule_then (ACCEPT_TAC o CONJUNCT1))
QED

(* ----- Local EQ emitters reached outside compile_expr ----- *)

(* The nonliteral For-Range step (stmtLowering:1336-1345): the counter is
   assigned the lowered start, a word value of the kernel, before the EQ
   that ends the loop reads it.  Provable from the kernel's emit and keep
   lemmas. *)
(* TEMPORARILY CHEATED - the cited theory has no such text here
Proof
  ACCEPT_TAC ricfWordKindTrialTheory.compile_for_range_cond_word_kind_eq
QED
*)
Theorem compile_for_range_cond_word_kind_eq:
  !start_op end_op rounds bound is_signed cond_lbl cs done_op cs' Q WK.
    comp_bind fresh_var (\counter_var.
      comp_ignore_bind (emit_inst ASSIGN [start_op] [counter_var])
      (comp_ignore_bind
         (compile_range_bound_checks start_op end_op rounds bound is_signed)
      (comp_bind (emit_op ADD [start_op; rounds]) (\end_val.
         comp_ignore_bind (emit_inst JMP [Label cond_lbl] [])
         (comp_ignore_bind (new_block cond_lbl)
            (emit_op EQ [Var counter_var; end_val])))))) cs = (done_op, cs') /\
    (!u. start_op = Var u ==> u IN WK) /\
    (!v. v IN WK ==> not_fresh_at cs v) /\
    (!i x. MEM i (state_insts cs) /\ MEM x i.inst_outputs ==>
           not_fresh_at cs x) /\
    word_kind_closed Q (state_insts cs) WK ==>
    ?WK'. word_kind_extension Q cs WK cs' WK' /\
          !i u w. MEM i (state_insts cs') /\ ~MEM i (state_insts cs) /\
                  i.inst_opcode = EQ /\ i.inst_operands = [Var u; Var w] ==>
                  u IN WK' \/ w IN WK'
Proof
  cheat
QED

Triviality stmt_word_kind_frame_refl:
  ^frame_pre ==> word_kind_extension Q cs WK cs WK
Proof
  metis_tac[word_kind_extension_refl]
QED

val array_cond_tail = ``
  do emit_inst ASSIGN [Lit 0w] [idx];
     (if dyn then
        do invalid <- emit_op GT [len_op; Lit (n2w capacity)];
           valid <- emit_op ISZERO [invalid];
           emit_void ASSERT [valid]
        od
      else comp_return ());
     emit_inst JMP [Label cond_lbl] [];
     new_block cond_lbl;
     emit_op EQ [Var idx; len_op] od``

Triviality word_kind_step_array_cond_tail:
  word_kind_step Q (\WK st. not_fresh_at st idx /\ idx IN WK)
    ^array_cond_tail (\r WK st. not_fresh_at st idx /\ idx IN WK)
Proof
  simp[Once comp_ignore_bind_def] >>
  irule word_kind_step_bind_plain >> reverse conj_tac
  >- (simp[combinTheory.K_DEF] >>
      MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [word_kind_operand_def]
        (Q.INST [`P` |-> `T`, `op` |-> `Lit 0w`] word_kind_step_assign_tracked))) >>
  gen_tac >> BETA_TAC >>
  ho_match_mp_tac (SIMP_RULE (srw_ss()) []
    (Q.INST [`P` |-> `T`] word_kind_step_keep_tracked)) >>
  Cases_on `dyn` >>
  simp[comp_ignore_bind_def, word_kind_keep_return_plain] >>
  REPEAT (FIRST [
    irule word_kind_keep_bind_plain >> conj_tac, gen_tac >> BETA_TAC,
    MATCH_ACCEPT_TAC word_kind_keep_return_plain,
    MATCH_ACCEPT_TAC word_kind_keep_emit_op, MATCH_ACCEPT_TAC word_kind_keep_emit_void,
    MATCH_ACCEPT_TAC word_kind_keep_emit_inst_empty, MATCH_ACCEPT_TAC word_kind_keep_new_block])
QED

Triviality array_condition_new_eq:
  ^array_cond_tail cs = (r,cs') /\ MEM i (state_insts cs') /\
  ~MEM i (state_insts cs) /\ i.inst_opcode = EQ ==>
  i.inst_operands = [Var idx; len_op]
Proof
  Cases_on `dyn` >>
  simp[comp_bind_def, comp_ignore_bind_def, comp_return_def, emitHelperTheory.emit_op_def,
       emitHelperTheory.emit_void_def, emitHelperTheory.emit_inst_def, fresh_id_def, fresh_var_def, emit_def,
       new_block_def, state_insts_def, all_blocks_def, MAP_APPEND, FLAT_APPEND, mk_inst_def] >>
  rpt strip_tac >> gvs[]
QED

(* For-Array (stmtLowering:1421-1437): the index starts at a literal. *)
Theorem compile_for_array_cond_word_kind_eq:
  !len_op count is_dynamic cond_lbl cs at_end cs' Q WK.
    comp_bind fresh_var (\idx_var.
      comp_ignore_bind (emit_inst ASSIGN [Lit 0w] [idx_var])
      (comp_ignore_bind
         (if is_dynamic then
            comp_bind (emit_op GT [len_op; Lit (n2w count)]) (\invalid.
            comp_bind (emit_op ISZERO [invalid]) (\valid.
            emit_void ASSERT [valid]))
          else comp_return ())
      (comp_ignore_bind (emit_inst JMP [Label cond_lbl] [])
      (comp_ignore_bind (new_block cond_lbl)
         (emit_op EQ [Var idx_var; len_op]))))) cs = (at_end, cs') /\
    ^frame_pre ==>
    ?WK'. word_kind_extension Q cs WK cs' WK' /\ ^eq_clause
Proof
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  rename1 `if dynamic then comp_bind (emit_op GT [len_op; Lit (n2w cap)]) _
           else comp_return ()` >>
  drule_all stmt_word_kind_frame_refl >> strip_tac >>
  Cases_on `fresh_var cs` >>
  rename1 `fresh_var cs = (idx,mid)` >>
  `?WM. word_kind_extension Q cs WK mid WM /\ cs.cs_next_var <= mid.cs_next_var /\
       not_fresh_at mid idx /\ idx IN WM` by
    (mp_tac (Q.INST [`P` |-> `T`] word_kind_step_fresh_tracked) >>
     simp[word_kind_step_def] >> metis_tac[]) >>
  `word_kind_extension Q mid WM mid WM` by
    (fs[word_kind_extension_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  fs[Once comp_bind_def] >>
  mp_tac (Q.INST [`dyn` |-> `dynamic`, `capacity` |-> `cap`]
    word_kind_step_array_cond_tail) >>
  simp[word_kind_step_def] >>
  disch_then (qspecl_then [`mid`,`at_end`,`cs'`,`WM`] mp_tac) >>
  simp[] >>
  disch_then (qx_choose_then `Wout` strip_assume_tac) >>
  qexists_tac `Wout` >> conj_tac >- metis_tac[word_kind_extension_trans] >>
  rpt strip_tac >>
  `state_insts mid = state_insts cs` by
    gvs[fresh_var_def, state_insts_def, all_blocks_def] >>
  `~MEM i (state_insts mid)` by simp[] >>
  drule_all array_condition_new_eq >> simp[]
QED

(* Lines 4-8: compile_binop, from compile_expr and AugAssign
   (stmtLowering:1004); word-kind operands give a word-kind result. *)
Theorem compile_binop_word_kind_eq:
  !op x y ty bl el cs r cs' Q WK.
    compile_binop op x y ty bl el cs = (r, cs') /\
    (!u. x = Var u ==> u IN WK) /\ (!u. y = Var u ==> u IN WK) /\
    ^frame_pre ==>
    ?WK'. word_kind_extension Q cs WK cs' WK' /\
          (!u. r = Var u ==> u IN WK') /\ ^eq_clause
Proof
  simp_tac bool_ss [] >>
  MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] o2WalkExprEqTheory.compile_binop_word_kind_eq_checked)
QED

(* Line 1: the signed clamp compares the value with its SIGNEXTEND, a fresh
   output of a non-pointer-preserving op; from the ABI decoder of
   compile_expr and of the entry (moduleLowering:328). *)
Theorem compile_abi_clamp_basetype_word_kind_eq:
  !val_op ci cs r cs' Q WK.
    compile_abi_clamp_basetype val_op ci cs = (r, cs') /\ ^frame_pre ==>
    ?WK'. word_kind_extension Q cs WK cs' WK' /\ ^eq_clause
Proof
  simp_tac bool_ss [] >>
  MATCH_ACCEPT_TAC (SIMP_RULE bool_ss []
    o2WalkExprEqTheory.compile_abi_clamp_basetype_word_kind_eq_checked)
QED

val stmt_counter = ``\WK st. not_fresh_at st counter /\ (counter IN WK <=> tracked)``

Triviality word_kind_step_loop_inc:
  word_kind_step Q ^stmt_counter
    (do next <- emit_op ADD [Var counter; Lit 1w]; emit_inst ASSIGN [next] [counter] od)
    (K ^stmt_counter)
Proof
  irule word_kind_step_bind >>
  qexists_tac `\opv WK st. ^stmt_counter WK st /\ (tracked ==> word_kind_operand WK opv)` >>
  conj_tac
  >- (gen_tac >> simp[GSYM CONJ_ASSOC, combinTheory.K_DEF] >>
      MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [combinTheory.K_DEF]
        word_kind_step_assign_tracked)) >>
  `word_kind_step Q ^stmt_counter (emit_op ADD [Var counter; Lit 1w])
    (\op WK st. tracked ==> word_kind_operand WK op)` by
    (irule word_kind_step_emit_cond_word >> simp[]) >>
  fs[word_kind_step_def] >> rpt strip_tac >>
  qpat_x_assum `!cs v cs' WK. _ ==> ?Wout. _`
    (drule_all_then (qx_choose_then `Wout` strip_assume_tac)) >>
  qexists_tac `Wout` >> simp[] >>
  conj_tac >- metis_tac[not_fresh_at_mono] >>
  Cases_on `tracked` >> fs[] >>
  metis_tac[word_kind_extension_reserved, word_kind_extension_def, SUBSET_DEF]
QED

val word_copy_body = ``\done_op.
  do emit_inst JNZ [done_op; Label exit_lbl; Label body_lbl] [];
     new_block body_lbl;
     src_off <- (if word_scale load_loc = 1 then emit_op ADD [src; Var idx]
       else do scaled <- emit_op MUL [Var idx; Lit (n2w (word_scale load_loc))];
               emit_op ADD [src; scaled] od);
     val_loaded <- compile_ptr_load is_ctor imm load_loc src_off;
     dst_off <- (if word_scale store_loc = 1 then emit_op ADD [dst; Var idx]
       else do scaled <- emit_op MUL [Var idx; Lit (n2w (word_scale store_loc))];
               emit_op ADD [dst; scaled] od);
     compile_ptr_store is_ctor imm store_loc dst_off val_loaded;
     (do next <- emit_op ADD [Var idx; Lit 1w];
         emit_inst ASSIGN [next] [idx] od);
     emit_inst JMP [Label cond_lbl] [];
     new_block exit_lbl
  od``

val word_copy_after_index = ``
  comp_bind ^(subst [``dyn:bool`` |-> ``F``, ``len_op:operand`` |-> ``count_op:operand``]
                    array_cond_tail) ^word_copy_body``

Triviality split_word_copy_at_index:
  compile_word_copy_loop_base src dst count_op load_loc store_loc is_ctor imm =
  do cond_lbl <- fresh_label "wcopy_cond";
     body_lbl <- fresh_label "wcopy_body";
     exit_lbl <- fresh_label "wcopy_exit";
     idx <- fresh_var;
     ^word_copy_after_index
  od
Proof
  simp[FUN_EQ_THM, contextTheory.compile_word_copy_loop_base_def, LET_THM,
       comp_bind_def, comp_ignore_bind_def, comp_return_def, pairTheory.UNCURRY]
QED

Triviality word_copy_after_index_tracked:
  word_kind_step Q (\WK st. not_fresh_at st idx /\ idx IN WK)
    ^word_copy_after_index (\r WK st. not_fresh_at st idx /\ idx IN WK)
Proof
  irule word_kind_step_bind_plain >> reverse conj_tac
  >- (simp[combinTheory.K_DEF] >>
      MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) []
        (Q.INST [`dyn` |-> `F`, `len_op` |-> `count_op`] word_kind_step_array_cond_tail))) >>
  gen_tac >> BETA_TAC >> simp[comp_ignore_bind_def] >>
  REPEAT (FIRST [
    (simp[combinTheory.K_DEF] >>
     MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [combinTheory.K_DEF, comp_ignore_bind_def]
       (Q.INST [`tracked` |-> `T`, `counter` |-> `idx`] word_kind_step_loop_inc))),
    (irule word_kind_step_bind_plain >> conj_tac),
    gen_tac >> BETA_TAC,
    (simp[combinTheory.K_DEF] >>
     irule (SIMP_RULE (srw_ss()) [] (Q.INST [`P` |-> `T`] word_kind_step_keep_tracked)) >>
     simp[word_kind_keep_emit_inst_empty, word_kind_keep_new_block,
          word_kind_keep_compile_ptr_load, word_kind_keep_compile_ptr_store,
          word_kind_keep_scaled_offset] >> NO_TAC)])
QED

Triviality word_copy_after_index_eq:
  ^word_copy_after_index cs = (r,cs') /\ MEM i (state_insts cs') /\
    ~MEM i (state_insts cs) /\ i.inst_opcode = EQ ==>
    i.inst_operands = [Var idx; count_op]
Proof
  qmatch_goalsub_abbrev_tac `comp_bind init copy_rest cs` >>
  Cases_on `init cs` >> rename1 `init cs = (done_op,mid)` >>
  simp[Once comp_bind_def] >> strip_tac >>
  Cases_on `MEM i (state_insts mid)`
  >- (fs[Abbr `init`] >>
      drule_all (SIMP_RULE (srw_ss()) [] (Q.INST [`dyn` |-> `F`] array_condition_new_eq)) >>
      simp[]) >>
  `ci_mono mid (SND (copy_rest done_op mid))` by
    (simp_tac std_ss [Abbr `copy_rest`, comp_ignore_bind_def] >>
     REPEAT (FIRST [irule ci_mono_bind >> conj_tac, gen_tac >> BETA_TAC,
      simp[ci_mono_emit_op, ci_mono_emit_inst, ci_mono_new_block,
           ci_mono_compile_ptr_load, ci_mono_compile_ptr_store] >> NO_TAC, IF_CASES_TAC])) >>
  `EVERY (\j. j.inst_opcode <> EQ)
      (state_inst_suffix (LENGTH (state_insts mid)) (SND (copy_rest done_op mid)))` by
    (qunabbrev_tac `copy_rest` >> BETA_TAC >>
     REPEAT (FIRST [irule every_state_insts_bind_suffix,
      irule every_state_insts_ignore_bind_suffix, conj_tac, gen_tac >> BETA_TAC, strip_tac,
      IF_CASES_TAC,
      simp[opcode_every_emit_op_suffix, opcode_every_emit_inst_suffix,
           every_state_insts_new_block_suffix, outcomes_free_ptr_load_suffix,
           outcomes_free_ptr_store, state_inst_suffix_def,
           rich_listTheory.DROP_LENGTH_NIL] >> NO_TAC])) >>
  `SND (copy_rest done_op mid) = cs'` by simp[] >>
  fs[ci_mono_def] >> drule state_insts_cs_extends >>
  disch_then (fn th => fs[Once th, state_inst_suffix_def, EVERY_MEM,
                          rich_listTheory.DROP_LENGTH_APPEND]) >>
  metis_tac[]
QED

(* Line 3: the copy counter starts at a literal. *)
Theorem compile_word_copy_loop_base_word_kind_eq:
  !src dst count load_loc store_loc is_ctor imm cs r cs' Q WK.
    compile_word_copy_loop_base src dst count load_loc store_loc is_ctor imm cs =
      (r, cs') /\ ^frame_pre ==>
    ?WK'. word_kind_extension Q cs WK cs' WK' /\ ^eq_clause
Proof
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all stmt_word_kind_frame_refl >> strip_tac >>
  qpat_x_assum `compile_word_copy_loop_base _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp[SIMP_RULE (srw_ss()) [] split_word_copy_at_index] >>
  NTAC 3 (simp[Once comp_bind_def, fresh_label_def]) >>
  qmatch_goalsub_abbrev_tac `comp_bind fresh_var _ labelled` >>
  `word_kind_extension Q cs WK labelled WK /\
   labelled.cs_next_var = cs.cs_next_var /\ state_insts labelled = state_insts cs` by
    (fs[Abbr `labelled`, word_kind_extension_def, not_fresh_at_def, state_insts_def, all_blocks_def] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  Cases_on `fresh_var labelled` >> rename1 `fresh_var labelled = (idx,mid)` >>
  simp[Once comp_bind_def] >> strip_tac >>
  `word_kind_extension Q labelled WK labelled WK` by
    (fs[word_kind_extension_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `?WM. word_kind_extension Q labelled WK mid WM /\ labelled.cs_next_var <= mid.cs_next_var /\
       not_fresh_at mid idx /\ idx IN WM` by
    (mp_tac (Q.INST [`P` |-> `T`] word_kind_step_fresh_tracked) >>
     simp[word_kind_step_def] >> metis_tac[]) >>
  `word_kind_extension Q mid WM mid WM` by
    (fs[word_kind_extension_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  drule_all (SIMP_RULE bool_ss [word_kind_step_def] word_copy_after_index_tracked) >>
  disch_then (qx_choose_then `Wout` strip_assume_tac) >>
  `word_kind_extension Q cs WK mid WM` by
    (irule word_kind_extension_trans >> qexistsl_tac [`WK`,`labelled`] >> fs[]) >>
  qexists_tac `Wout` >> conj_tac
  >- (irule word_kind_extension_trans >> qexistsl_tac [`WM`,`mid`] >> fs[]) >>
  `state_insts mid = state_insts cs` by gvs[fresh_var_def, state_insts_def, all_blocks_def] >>
  rpt strip_tac >> `~MEM i (state_insts mid)` by simp[] >>
  drule_all (SIMP_RULE (srw_ss()) [] word_copy_after_index_eq) >> simp[]
QED

val dense_frame = ``\s. (state_insts s, s.cs_next_var)``

Triviality dense_data_emit_frame:
  ^dense_frame (SND (emit_data_item item st)) = ^dense_frame st /\
  ^dense_frame (SND (emit_data_section lbl st)) = ^dense_frame st
Proof
  Cases_on `st.cs_data_sections` >>
  simp[compileEnvTheory.emit_data_item_def, compileEnvTheory.emit_data_section_def,
       loweringShapeDefsTheory.state_insts_def, loweringShapeDefsTheory.all_blocks_def]
QED

Triviality dense_fold_frame:
  !xs k m st.
    (!acc x s. ^dense_frame (SND (k acc x s)) = ^dense_frame (SND (acc s))) ==>
    ^dense_frame (SND (FOLDL k m xs st)) = ^dense_frame (SND (m st))
Proof
  Induct >> gs[] >> metis_tac[]
QED

Triviality dense_data_sections_frame:
  !buckets sz info st.
    ^dense_frame (SND (emit_dense_data_sections buckets sz info st)) = ^dense_frame st
Proof
  Induct >> simp[moduleLoweringTheory.emit_dense_data_sections_def, compileEnvTheory.comp_return_def] >>
  rpt gen_tac >> simp[compileEnvTheory.comp_ignore_bind_def, compileEnvTheory.comp_bind_def,
    pairTheory.ELIM_UNCURRY, LET_THM] >>
  gvs[] >>
  qmatch_goalsub_abbrev_tac `FOLDL fold_body (comp_return ()) mids fold_start` >>
  qspecl_then [`mids`,`fold_body`,`comp_return ()`,`fold_start`] mp_tac dense_fold_frame >>
  impl_tac
  >- simp[Abbr `fold_body`, compileEnvTheory.comp_bind_def, pairTheory.ELIM_UNCURRY, LET_THM,
          SIMP_RULE (srw_ss()) [] dense_data_emit_frame] >>
  simp[Abbr `fold_start`, compileEnvTheory.comp_return_def,
       SIMP_RULE (srw_ss()) [] dense_data_emit_frame]
QED

val dense_eq_frame = ``\initial H WK st. H WK /\
  EVERY (\i. i.inst_opcode = EQ ==>
    !u w. i.inst_operands = [Var u; Var w] ==>
      MEM i initial \/ u IN WK \/ w IN WK) (state_insts st)``

Triviality dense_eq_keep:
  (!WK. word_kind_keep Q WK (K T) m (K (K T))) /\
  (!WK st. ^dense_eq_frame initial H WK st ==>
            ^dense_eq_frame initial H WK (SND (m st))) ==>
  word_kind_step Q (^dense_eq_frame initial H) m (K (^dense_eq_frame initial H))
Proof
  simp[word_kind_step_def, word_kind_keep_def, combinTheory.K_DEF] >>
  rpt strip_tac >> qexists_tac `WK` >> first_x_assum (drule_all_then strip_assume_tac) >>
  simp[] >> metis_tac[pairTheory.SND]
QED

Triviality dense_eq_track_shr:
  word_kind_step Q (^dense_eq_frame initial (K T)) (emit_op SHR ops)
    (\op. ^dense_eq_frame initial (\WK. word_kind_operand WK op))
Proof
  mp_tac (Q.INST [`opc` |-> `SHR`, `A` |-> `^dense_eq_frame initial (K T)`]
    word_kind_step_emit_word) >>
  simp[is_pointer_preserving_op_def, word_kind_step_def] >> rpt strip_tac >>
  first_x_assum (drule_all_then strip_assume_tac) >> qexists_tac `WK'` >> simp[] >>
  `SND (emit_op SHR ops cs) = cs'` by simp[] >>
  pop_assum (SUBST1_TAC o SYM) >>
  irule ctorCallFreeRulesTheory.every_state_insts_emit_op >>
  fs[mk_inst_def, EVERY_MEM, word_kind_extension_def, SUBSET_DEF] >> metis_tac[]
QED

fun dense_eq_atom_tac h =
  simp[combinTheory.K_DEF] >>
  irule (SIMP_RULE (srw_ss()) [combinTheory.K_DEF] (Q.INST [`H` |-> h] dense_eq_keep)) >> conj_tac
  >~ [`!WK. word_kind_keep _ WK _ _ _`] >-
  simp (map (SIMP_RULE (srw_ss()) [combinTheory.K_DEF])
    [word_kind_keep_emit_op, word_kind_keep_emit_void, word_kind_keep_emit_inst_empty,
     word_kind_keep_new_block, word_kind_keep_fresh_label]) >>
  rpt strip_tac >> simp[] >>
  FIRST [irule ctorCallFreeRulesTheory.every_state_insts_emit_op,
         irule ctorCallFreeRulesTheory.every_state_insts_emit_void,
         irule ctorCallFreeRulesTheory.every_state_insts_emit_inst,
         irule ctorCallFreeRulesTheory.every_state_insts_new_block,
         irule ctorCallFreeRulesTheory.every_state_insts_fresh_label] >>
  fs[mk_inst_def, word_kind_operand_def] >> metis_tac[]

fun dense_eq_bind_tac h = irule word_kind_step_bind_plain >>
  reverse conj_tac >- dense_eq_atom_tac h >> gen_tac >> BETA_TAC

Triviality dense_eq_data:
  (!acc x s. ^dense_frame (SND (k acc x s)) = ^dense_frame (SND (acc s))) ==>
  word_kind_step Q (^dense_eq_frame initial H)
    (comp_ignore_bind (emit_data_section lbl)
      (comp_ignore_bind (FOLDL k (comp_return ()) xs)
        (emit_dense_data_sections buckets sz info)))
    (\r. ^dense_eq_frame initial (K T))
Proof
  simp[word_kind_step_def] >> rpt strip_tac >>
  qspecl_then [`xs`, `k`, `comp_return ()`, `SND (emit_data_section lbl cs)`]
    mp_tac dense_fold_frame >>
  simp[compileEnvTheory.comp_return_def, SIMP_RULE (srw_ss()) [] dense_data_emit_frame] >> strip_tac >>
  gs[compileEnvTheory.comp_ignore_bind_def, compileEnvTheory.comp_bind_def, pairTheory.ELIM_UNCURRY] >>
  qmatch_asmsub_abbrev_tac `emit_dense_data_sections buckets sz info mid` >>
  qspecl_then [`buckets`, `sz`, `info`, `mid`] mp_tac dense_data_sections_frame >>
  simp[] >> fs[Abbr `mid`] >> strip_tac >>
  qexists_tac `WK` >> fs[word_kind_extension_def, loweringStateRelDefsTheory.not_fresh_at_def] >>
  first_assum ACCEPT_TAC
QED

(* Line 15: the dense dispatcher compares two SHR outputs. *)
Theorem compile_selector_dispatch_dense_word_kind_eq:
  !selectors bucket_count md_bytes buckets entry_info labels fallback_lbl cs r
   cs' Q WK.
    compile_selector_dispatch_dense selectors bucket_count md_bytes buckets
      entry_info labels fallback_lbl cs = (r, cs') /\ ^frame_pre ==>
    ?WK'. word_kind_extension Q cs WK cs' WK' /\ ^eq_clause
Proof
  rpt strip_tac >>
  `word_kind_step Q (^dense_eq_frame (state_insts cs) (K T))
      (compile_selector_dispatch_dense selectors bucket_count md_bytes buckets
        entry_info labels fallback_lbl)
      (\r. ^dense_eq_frame (state_insts cs) (K T))` by
    (simp_tac std_ss [moduleLoweringTheory.compile_selector_dispatch_dense_def, LET_THM] >>
     simp_tac std_ss [compileEnvTheory.comp_ignore_bind_def] >>
     NTAC 7 (dense_eq_bind_tac `K T`) >>
     irule word_kind_step_bind >> qexists_tac
       `\op. ^dense_eq_frame (state_insts cs) (\WK. word_kind_operand WK op)` >>
     simp[combinTheory.K_DEF, SIMP_RULE (srw_ss()) [combinTheory.K_DEF] dense_eq_track_shr] >>
     qx_gen_tac `method_id` >> BETA_TAC >>
     NTAC 18 (dense_eq_bind_tac `\WK. word_kind_operand WK method_id`) >>
     NTAC 19 (dense_eq_bind_tac `\WK. word_kind_operand WK method_id`) >>
     irule (SIMP_RULE (srw_ss()) [combinTheory.K_DEF, compileEnvTheory.comp_ignore_bind_def]
       (Q.INST [`H` |-> `\WK. word_kind_operand WK method_id`] dense_eq_data)) >>
     simp[compileEnvTheory.comp_bind_def, pairTheory.ELIM_UNCURRY, LET_THM,
          SIMP_RULE (srw_ss()) [] dense_data_emit_frame]) >>
  drule_all word_kind_extension_refl >> strip_tac >>
  fs[word_kind_step_def] >>
  qpat_x_assum `!cs1 cs2 W. _ ==> ?W'. _` (qspecl_then [`cs`, `cs'`, `WK`] mp_tac) >>
  simp[EVERY_MEM] >> metis_tac[]
QED

(* ----- From the claims to the unit ----- *)

(* The one body site of external, fallback and internal functions
   (moduleLowering:636-656): the statement claim plus the lock helpers. *)
Theorem compile_guarded_body_word_kind_eq:
  !cenv nr nkey ut iv body ret cs r cs' Q WK.
    acyclic_struct_metadata cenv.ce_struct_fields /\
    compile_guarded_body cenv nr nkey ut iv body ret cs = (r, cs') /\
    ^frame_pre /\
    loweringShapeProps$cenv_shape_mode_ok (\x. x NOTIN WK) F cs cenv /\
    shape_state cs ==>
    ?WK'. word_kind_extension Q cs WK cs' WK' /\
          (!env rt. IS_SOME (type_stmts env rt body) /\
             (rt = (case ret of SOME t => t | NONE => BaseT BoolT) \/
              rt = NoneT) /\
             ^env_ok ==> ^eq_clause)
Proof
  cheat
QED

(* The typed-store hypothesis of the tops above, for every environment the
   unit lowering builds: build_compile_env_unit sets ce_struct_fields to
   make_struct_fields_map_mods mods (compileUnit:519, :549), and
   check_contract_namespaces_ok, make_struct_fields_map_mods_consistent and
   checked_struct_metadata_acyclic_mods make that map acyclic. *)
Theorem lowered_compile_env_struct_metadata_acyclic:
  !deploy layouts addr mods art src vis mut name args ret body ut.
    check_contract deploy layouts addr mods = SOME art ==>
    acyclic_struct_metadata
      (build_compile_env_unit mods src vis mut name args ret body ut).ce_struct_fields
Proof
  rpt gen_tac >> strip_tac >>
  simp[compileUnitTheory.build_compile_env_unit_def, pairTheory.ELIM_UNCURRY] >>
  `contract_namespaces_ok deploy mods` by
    metis_tac[vyperTypeContractContextTheory.check_contract_namespaces_ok] >>
  drule_then assume_tac linkedStructFieldsTheory.make_struct_fields_map_mods_consistent >>
  metis_tac[linkedEntryStructAcyclicTheory.checked_struct_metadata_acyclic_mods]
QED
