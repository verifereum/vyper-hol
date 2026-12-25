(*
 * Scratch: the word-kind claims of the lowering's compilation steps and the
 * typing givers of its packaged bodies.  The texts stood in o2WalkSrcInv and
 * are verbatim; a quotation both theories read is written in both.  They are
 * below o2WalkFirstPathScratch, whose o2_lowered_fn_word_kind cites them.
 * Every placeholder is admitted with cheat.
 *)
Theory o2LoweredWordKindScratch
Ancestors
  o2WalkExprEq
  bodyIntCallOmittedDefaultsMods compileEnv constSubstCorrect ctorCallFreeRules
  ctorCallFreeValues exprLoweringProps loweringShapeDefs loweringStateRelDefs
  vyperTypeContractContext vyperTypeContractStaticMaps vyperTypeExternalDefaults
  vyperCompiler compileUnit linkedUnitMemory vyperTypeContract venomCompilerWf
  venomWf venomInst pointerConfinedDefs ricfWordKindTrial
  loweringShapeProps sourceIfFirstRepeat stmtLoweringMono stmtLowering
  vyperTypeSystem vyperTypeEnvExtension typingEnvWellFormed
  supportedStmtTraverseFalse bodyFullIntCallArgs packagedInternalLiveness
  whitelistCheckerDecls defaultDispatchModsGetter vyperTypeEntryDefaults
  linkedGetterConstantSubstitution linkedConstantReplacementTyping
  linkedConstantReplacementValue vyperLinkedConstantSlotReplay
  vyperTypeContractGetter vyperGetter constSubstMods venomFnInstsProofs
  exprSafeOperand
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

(* Checked source coverage and callee lookup within the unit that packages
   the body. A getter may come from the main module or an allocated export. *)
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
  rpt gen_tac >> strip_tac >>
  irule checked_lowered_unit_bodies_live >> simp[] >>
  rpt (goal_assum (drule_at Any)) >>
  Cases_on `deploy` >> fs[MEM_APPEND] >> metis_tac[]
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
  rename1 `ALOOKUP mods src = SOME top_decls` >>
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
  `ts = top_decls` by
    (qpat_assum `ALOOKUP mods src = SOME top_decls` (fn owner =>
       qpat_assum `ALOOKUP mods src = SOME ts` (ACCEPT_TAC o REWRITE_RULE [owner, optionTheory.SOME_11] o SYM))) >>
  qpat_x_assum `ts = top_decls` SUBST_ALL_TAC >>
  `decl = VariableDecl vis (Constant init' gb) name ty slot` by
    (`ALL_DISTINCT (FLAT (MAP (toplevel_vtype_keys_toplevel src) top_decls))` by
       (drule_then assume_tac check_contract_runtime_namespaces >>
        irule contract_namespaces_ok_module_toplevel_vtype_keys >>
        metis_tac[ALOOKUP_MEM]) >>
     irule (INST_TYPE [beta |-> ``:num option # string``] all_distinct_flat_map_unique) >>
     qexistsl_tac [`toplevel_vtype_keys_toplevel src`,`top_decls`,`(src,name)`] >>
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

(* ----- The statement walk ----- *)

Triviality cenv_shape_word_kind_extension:
  loweringShapeProps$cenv_shape_mode_ok (\x. x NOTIN WK) F a ce /\
  loweringShapeProps$cenv_shape_mode_ok VP F b ce /\
  word_kind_extension Q a WK b WM ==>
  loweringShapeProps$cenv_shape_mode_ok (\x. x NOTIN WM) F b ce
Proof
  strip_tac >>
  `!x. not_fresh_at a x /\ x NOTIN WK ==> x NOTIN WM` by
    (rpt strip_tac >> fs[word_kind_extension_def, not_fresh_at_def] >>
     metis_tac[]) >>
  `!op. loweringShapeDefs$plain_operand (\x. x NOTIN WK) a op /\
        loweringShapeDefs$plain_operand VP b op ==>
        loweringShapeDefs$plain_operand (\x. x NOTIN WM) b op` by
    (simp[plain_operand_def] >> metis_tac[]) >>
  `!loc. loc_shape_ok (\x. x NOTIN WK) a loc /\
         loc_shape_ok VP b loc ==>
         loc_shape_ok (\x. x NOTIN WM) b loc` by
    (Cases >> simp[loc_shape_ok_def]) >>
  Cases_on `ce.ce_return_pc` >> fs[cenv_shape_mode_ok_def]
  >- (rpt conj_tac >> metis_tac[]) >>
  Cases_on `x` >> gvs[retpc_operand_def] >> rpt conj_tac >> metis_tac[]
QED

Triviality emit_local_alloca_word_kind_keep:
  word_kind_keep Q WK
    (\cs. loweringShapeProps$cenv_shape_mode_ok (\x. x NOTIN WK) F cs cenv)
    (emit_local_alloca cenv id) (K (K T))
Proof
  simp[emit_local_alloca_def, word_kind_keep_def] >>
  rpt gen_tac >> BasicProvers.EVERY_CASE_TAC >> simp[comp_return_def] >>
  strip_tac >> gvs[] >>
  `!v n. FLOOKUP cenv.ce_vars id = SOME (PtrVar (Var v) n) ==>
         v NOTIN WK /\ not_fresh_at cs v` by
    (fs[cenv_shape_mode_ok_def] >>
     qpat_x_assum `!name loc. FLOOKUP cenv.ce_vars name = SOME loc ==> _`
       (qspec_then `id` mp_tac) >>
     simp[loc_shape_ok_def, plain_operand_def] >> metis_tac[]) >>
  metis_tac[SIMP_RULE (srw_ss()) [word_kind_keep_def, combinTheory.K_DEF]
    (GEN_ALL word_kind_keep_reserved)]
QED

Triviality declare_stmt_local_word_kind_frame:
  declare_stmt_local cenv s a = (ce,b) /\ word_kind_extension Q a WK a WK ==>
  word_kind_extension Q a WK b WK /\ state_insts b = state_insts a /\
  ce.ce_struct_fields = cenv.ce_struct_fields /\
  ce.ce_func_return_type = cenv.ce_func_return_type /\
  ce.ce_func_defaults = cenv.ce_func_defaults
Proof
  Cases_on `s` >> strip_tac >> gvs[declare_stmt_local_def, comp_return_def] >>
  Cases_on `cenv.ce_alloca_locals` >>
  gvs[declare_local_def, comp_bind_def, comp_return_def, fresh_var_def] >>
  fs[state_insts_def, all_blocks_def, word_kind_extension_def] >>
  rpt strip_tac >> irule loweringShapeDefsTheory.not_fresh_at_mono >>
  qexists_tac `a` >> simp[] >> metis_tac[]
QED

Triviality stmt_word_kind_declare_shape:
  declare_stmt_local ce s a = (body_ce,b) /\ shape_state a /\
  loweringShapeProps$cenv_shape_mode_ok (\x. x NOTIN WK) F a ce /\
  (!v. v IN WK ==> not_fresh_at a v) ==>
  shape_state b /\ a.cs_next_var <= b.cs_next_var /\
  loweringShapeProps$cenv_shape_mode_ok (\x. x NOTIN WK) F b body_ce
Proof
  strip_tac >>
  mp_tac (Q.INST [`VP` |-> `\x. x NOTIN WK`, `static` |-> `F`]
    (Q.SPECL [`IS_SOME ce.ce_return_pc`, `ce`, `s`] declare_stmt_local_shape_mode)) >>
  simp[shape_mode_step_def] >>
  disch_then (qspecl_then [`a`,`body_ce`,`b`] mp_tac) >>
  simp[shape_fresh_names_def, shape_mode_extends_def] >> metis_tac[]
QED

Theorem compile_stmt_word_kind_eq:
  (!cenv lctx ty s cs. !r cs' Q WK.
     ^(word_kind_stmt_clause ``compile_stmt cenv lctx ty s cs``
                             ``type_stmt env rt s``)) /\
  (!cenv lctx ty ss cs. !r cs' Q WK.
     ^(word_kind_stmt_clause ``compile_stmts cenv lctx ty ss cs``
                             ``type_stmts env rt ss``))
Proof
  ho_match_mp_tac compile_stmt_ind >> rpt conj_tac >> rpt gen_tac >>
  FIRST [
    (rename1 `compile_stmts _ _ _ (_::_)` >> suspend "cons"),
    (rename1 `compile_stmt _ _ _ (For _ _ (Range _ _) _ _)` >> suspend "range"),
    (rename1 `compile_stmt _ _ _ (For _ _ (Array _) _ _)` >> suspend "array"),
    (rename1 `compile_stmts _ _ _ []` >> suspend "nil"),
    (rename1 `compile_stmt _ _ _ Pass` >> suspend "pass"),
    (rename1 `compile_stmt _ _ _ (Expr _)` >> suspend "expr"),
    (rename1 `compile_stmt _ _ _ (AnnAssign _ _ _)` >> suspend "annassign"),
    (rename1 `compile_stmt _ _ _ (Assign (BaseTarget _) _)` >> suspend "assign"),
    (rename1 `compile_stmt _ _ _ (Assign (TupleTarget _) _)` >> suspend "tuple_assign"),
    (rename1 `compile_stmt _ _ _ (AugAssign _ _ _ _)` >> suspend "augassign"),
    (rename1 `compile_stmt _ _ _ (Assert _ AssertBare)` >> suspend "assert_bare"),
    (rename1 `compile_stmt _ _ _ (Assert _ AssertUnreachable)` >> suspend "assert_unreachable"),
    (rename1 `compile_stmt _ _ _ (Assert _ (AssertReason _))` >> suspend "assert_reason"),
    (rename1 `compile_stmt _ _ _ (Assert _ (AssertCustomError _))` >> suspend "assert_custom"),
    (rename1 `compile_stmt _ _ _ (Raise RaiseBare)` >> suspend "raise_bare"),
    (rename1 `compile_stmt _ _ _ (Raise RaiseUnreachable)` >> suspend "raise_unreachable"),
    (rename1 `compile_stmt _ _ _ (Raise (RaiseReason _))` >> suspend "raise_reason"),
    (rename1 `compile_stmt _ _ _ (Raise (RaiseCustomError _))` >> suspend "raise_custom"),
    (rename1 `compile_stmt _ _ _ (Log _ _)` >> suspend "log"),
    (rename1 `compile_stmt _ _ _ (Return NONE)` >> suspend "return_none"),
    (rename1 `compile_stmt _ _ _ (Return (SOME _))` >> suspend "return_some"),
    (rename1 `compile_stmt _ _ _ (Append _ _)` >> suspend "append"),
    (rename1 `compile_stmt _ _ _ (Extend _ _)` >> suspend "extend"),
    (rename1 `compile_stmt _ _ _ (If _ _ _)` >> suspend "if"),
    (rename1 `compile_stmt _ _ _ Break` >> suspend "break"),
    (rename1 `compile_stmt _ _ _ Continue` >> suspend "continue"),
    suspend "unsupported"]
QED

Resume compile_stmt_word_kind_eq[cons]:
  markerLib.RESUME_TAC >> rpt strip_tac >>
  qpat_x_assum `compile_stmts _ _ _ (_::_) _ = _` mp_tac >>
  simp[Once compile_stmt_def, comp_get_def, comp_bind_def, comp_return_def,
       comp_ignore_bind_def] >>
  IF_CASES_TAC
  >- (strip_tac >> gvs[comp_return_def] >> qexists_tac `WK` >>
      conj_tac >- metis_tac[word_kind_extension_refl] >> rpt strip_tac >> fs[]) >>
  suspend "cons_live"
QED

Resume compile_stmt_word_kind_eq[cons_live]:
  Cases_on `declare_stmt_local cenv s cs` >> fs[] >>
  rename1 `declare_stmt_local cenv s cs = (body_ce,decl)` >>
  Cases_on `compile_stmt body_ce lctx ty s decl` >> fs[] >>
  rename1 `compile_stmt body_ce lctx ty s decl = ((),mid)` >>
  strip_tac >>
  fs[comp_bind_def, comp_ignore_bind_def] >>
  qpat_x_assum `(\(c,st). _) (declare_stmt_local _ _ _) = _` mp_tac >>
  simp_tac std_ss [pairTheory.UNCURRY,
    ASSUME ``declare_stmt_local cenv s cs = (body_ce,decl)``,
    ASSUME ``compile_stmt body_ce lctx ty s decl = ((),mid)``,
    pairTheory.FST, pairTheory.SND] >>
  strip_tac >>
  drule_all stmt_word_kind_frame_refl >> strip_tac >>
  drule_all declare_stmt_local_word_kind_frame >> strip_tac >>
  drule_all stmt_word_kind_declare_shape >> strip_tac >>
  qpat_x_assum `!a ce. _ ==> !u v q ws. _ /\ compile_stmt _ _ _ _ _ = _ /\ _ ==> _`
    (qspecl_then [`cs`,`body_ce`] mp_tac) >>
  asm_simp_tac bool_ss [] >> disch_then (qspecl_then [`decl`,`mid`,`Q`,`WK`] mp_tac) >>
  impl_tac >- (fs[word_kind_extension_def] >> metis_tac[]) >>
  disch_then (qx_choose_then `WM` strip_assume_tac) >>
  `shape_mode_extends (\x. x NOTIN WK) F (IS_SOME body_ce.ce_return_pc)
     compiler_label decl mid /\ shape_state mid` by
    (mp_tac (Q.INST [`VP` |-> `\x. x NOTIN WK`, `static` |-> `F`]
       (Q.SPECL [`body_ce`,`lctx`,`ty`,`s`] (cj 1 compile_stmt_shape_mode))) >>
     `expr_shape_root_mode F = (\e. F)` by simp[FUN_EQ_THM, expr_shape_root_mode_def] >>
     simp[supported_stmt_exists_false, shape_mode_step_def] >>
     disch_then (qspecl_then [`decl`,`mid`] mp_tac) >>
     fs[shape_fresh_names_def, word_kind_extension_def] >> metis_tac[]) >>
  `loweringShapeProps$cenv_shape_mode_ok (\x. x NOTIN WK) F mid body_ce` by
    (mp_tac (Q.INST [`VP` |-> `\x. x NOTIN WK`, `static` |-> `F`]
       (Q.SPEC `body_ce` cenv_shape_ok_stable_mode)) >>
     simp[shape_mode_stable_def] >> metis_tac[]) >>
  drule_all cenv_shape_word_kind_extension >> strip_tac >>
  qpat_x_assum `!a ce. _ ==> !u v q ws. _ /\ compile_stmts _ _ _ _ _ = _ /\ _ ==> _`
    (qspecl_then [`cs`,`body_ce`] mp_tac) >>
  asm_simp_tac bool_ss [] >> disch_then (qspecl_then [`mid`,`cs'`,`Q`,`WM`] mp_tac) >>
  impl_tac >- (fs[word_kind_extension_def] >> metis_tac[]) >>
  disch_then (qx_choose_then `Wout` strip_assume_tac) >>
  `decl.cs_next_var <= mid.cs_next_var` by fs[shape_mode_extends_def] >>
  `mid.cs_next_var <= cs'.cs_next_var` by
    (mp_tac (Q.SPECL [`body_ce`,`lctx`,`ty`,`ss`,`mid`] (cj 2 compile_stmt_ci_mono)) >>
     simp[ci_mono_def]) >>
  qexists_tac `Wout` >> conj_tac
  >- metis_tac[word_kind_extension_trans, arithmeticTheory.LESS_EQ_TRANS] >>
  rpt gen_tac >> simp_tac bool_ss [Once type_stmt_def] >>
  Cases_on `type_stmt env rt s` >> simp[] >> rename1 `type_stmt env rt s = SOME tail_env` >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule type_stmt_preserve_nonlocal_fields >> strip_tac >>
  drule_all (cj 1 type_stmts_var_types_well_formed) >>
  disch_then (assume_tac o CONJUNCT1) >>
  rpt gen_tac >> strip_tac >>
  (Cases_on `MEM i (state_insts mid)`
   >- (qpat_x_assum `!e t. IS_SOME (type_stmt _ _ _) /\ _ ==> _`
         (qspecl_then [`env`,`rt`] mp_tac) >>
       simp[] >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
       disch_then (qspecl_then [`i`,`u`,`w`] mp_tac) >>
       simp[] >> fs[word_kind_extension_def, SUBSET_DEF] >>
       qpat_x_assum `!x. x IN WM ==> x IN Wout`
         (fn th => mp_tac (Q.SPEC `u` th) >> mp_tac (Q.SPEC `w` th)) >>
       tautLib.TAUT_TAC) >>
   `!id t. FLOOKUP tail_env.var_types id = SOME t ==>
            well_formed_type env.type_defs t` by
     (qpat_x_assum `!id t. FLOOKUP tail_env.var_types id = SOME t ==> _` mp_tac >>
      simp[]) >>
   qpat_x_assum `!e t. IS_SOME (type_stmts _ _ _) /\ _ ==> _`
     (qspecl_then [`tail_env`,`rt`] mp_tac) >>
   fs[] >>
   (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
    disch_then (qspecl_then [`i`,`u`,`w`] mp_tac) >> simp[]))
QED

val stmt_eq_step_tm = ``
  \Q P A m R. !cs (r:'a) cs' WK.
    word_kind_extension Q cs WK cs WK /\ A WK cs /\ m cs = (r, cs') ==>
    ?WK'. word_kind_extension Q cs WK cs' WK' /\
          cs.cs_next_var <= cs'.cs_next_var /\ R r WK' cs' /\ (P ==> ^eq_clause)``

fun stmt_eq_step ty = inst [Type.alpha |-> ty] stmt_eq_step_tm

Triviality stmt_eq_step_expr:
  acyclic_struct_metadata cenv.ce_struct_fields /\
  (P ==> ?env. well_typed_expr env e /\ ^env_ok) /\
  (need ==> P /\ is_word_type (expr_type e)) ==>
  ^(stmt_eq_step ``:vyper_value``) Q P (\WK st. T) (compile_expr cenv ty e)
    (\r WK st. need ==> is_word_type (vv_type r) /\
                  !t u. r = StackValue t (Var u) ==> u IN WK)
Proof
  BETA_TAC >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  rpt gen_tac >> strip_tac >>
  mp_tac (Q.SPECL [`cenv`,`ty`,`e`,`cs`,`r`,`cs'`,`Q`,`WK`]
    (cj 1 compile_expr_word_kind_eq)) >>
  impl_tac >- (fs[word_kind_extension_def] >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `Wout` strip_assume_tac) >> qexists_tac `Wout` >>
  `cs.cs_next_var <= cs'.cs_next_var` by metis_tac[compile_expr_grows] >>
  simp[] >> Cases_on `P` >> fs[] >>
  rename1 `well_typed_expr wtenv e` >>
  qpat_x_assum `!env. well_typed_expr env e /\ _ ==> _`
    (qspec_then `wtenv` mp_tac) >> simp[] >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (fn th => assume_tac (CONJUNCT1 th) >> assume_tac (CONJUNCT2 th)) >>
  simp[] >> first_assum ACCEPT_TAC
QED

Triviality stmt_eq_step_lower_value:
  acyclic_struct_metadata cenv.ce_struct_fields /\
  (P ==> ?env. well_typed_expr env e /\ ^env_ok) /\
  (need ==> P /\ is_word_type (expr_type e)) ==>
  ^(stmt_eq_step ``:operand``) Q P (\WK st. T)
    (lower_value compile_expr cenv ty e)
    (\op WK st. need ==> word_kind_operand WK op)
Proof
  strip_tac >>
  mp_tac (Q.INST [`A` |-> `\WK st. T`,
    `post` |-> `\r WK st. need ==> is_word_type (vv_type r) /\
                              !t u. r = StackValue t (Var u) ==> u IN WK`,
    `m` |-> `compile_expr cenv ty e`, `f` |-> `unwrap_value cenv`,
    `R` |-> `\op WK st. need ==> word_kind_operand WK op`]
    (INST_TYPE [Type.alpha |-> ``:vyper_value``, Type.beta |-> ``:operand``]
               o2WalkExprEqTheory.eq_step_bind)) >>
  simp[exprLoweringTheory.lower_value_def] >> impl_tac
  >- (conj_tac
      >- (mp_tac stmt_eq_step_expr >> simp[]) >>
      gen_tac >> MATCH_ACCEPT_TAC
        (SIMP_RULE (srw_ss()) [] o2WalkExprEqTheory.eq_step_unwrap)) >>
  simp[comp_bind_def, SF ETA_ss]
QED

val stmt_loop_tail = ``\exit_lbl incr_lbl cond_lbl counter.
  do emit_jmp_if_not_terminated incr_lbl;
     new_block incr_lbl;
     (do next <- emit_op ADD [Var counter; Lit 1w];
         emit_inst ASSIGN [next] [counter] od);
     emit_inst JMP [Label cond_lbl] [];
     new_block exit_lbl;
     comp_return ()
  od``

Triviality word_kind_keep_jmp_if_live:
  word_kind_keep Q WK (K T) (emit_jmp_if_not_terminated l) (K (K T))
Proof
  simp[emitHelperTheory.emit_jmp_if_not_terminated_def, word_kind_keep_def,
       comp_get_def, comp_bind_def] >>
  rpt gen_tac >> IF_CASES_TAC >>
  simp[comp_return_def] >>
  metis_tac[REWRITE_RULE [word_kind_keep_def, combinTheory.K_DEF]
                         (GEN_ALL word_kind_keep_emit_inst_empty)]
QED

Triviality stmt_eq_step_loop_tail:
  ^(stmt_eq_step ``:unit``) Q P (\WK st. not_fresh_at st counter)
    (^stmt_loop_tail exit_lbl incr_lbl cond_lbl counter) (\r WK st. T)
Proof
  mp_tac (Q.INST [`A` |-> `\WK st. not_fresh_at st counter`,
    `m` |-> `^stmt_loop_tail exit_lbl incr_lbl cond_lbl counter`,
    `R` |-> `\r WK st. T`]
    (INST_TYPE [Type.alpha |-> ``:unit``] o2WalkExprEqTheory.eq_step_no_new_eq)) >>
  BETA_TAC >> impl_tac >- (reverse conj_tac
  >- (simp[emitHelperTheory.emit_jmp_if_not_terminated_def, comp_bind_def,
          comp_ignore_bind_def, comp_get_def, comp_return_def] >>
      rpt gen_tac >> IF_CASES_TAC >>
      simp[comp_bind_def, comp_ignore_bind_def, comp_return_def, emitHelperTheory.emit_op_def,
           emitHelperTheory.emit_inst_def, fresh_var_def, fresh_id_def, emit_def, new_block_def,
           state_insts_def, all_blocks_def, MAP_APPEND, FLAT_APPEND, mk_inst_def] >>
      rpt strip_tac >> gvs[]) >>
  `!tracked. word_kind_step Q ^stmt_counter
     (^stmt_loop_tail exit_lbl incr_lbl cond_lbl counter) (K (K (K T)))` by
    (gen_tac >> BETA_TAC >> simp[comp_ignore_bind_def, combinTheory.K_DEF] >>
     REPEAT (FIRST [
       MATCH_ACCEPT_TAC word_kind_step_loop_inc,
       irule word_kind_step_bind_plain >> conj_tac,
       gen_tac >> BETA_TAC,
       (irule word_kind_step_return >> simp[combinTheory.K_DEF] >> NO_TAC),
       (simp[combinTheory.K_DEF] >> irule word_kind_step_keep_tracked >>
        simp[word_kind_keep_jmp_if_live, word_kind_keep_emit_inst_empty,
             word_kind_keep_new_block] >> NO_TAC)])) >>
  simp[word_kind_step_def] >> rpt strip_tac >>
  qpat_x_assum `!tracked. _` (qspec_then `counter IN WK` mp_tac) >>
  simp[word_kind_step_def] >>
  disch_then (qspecl_then [`st`,`st'`,`WK`] mp_tac) >> simp[]) >> simp[]
QED

(* The nonliteral For-Range step (stmtLowering:1336-1345): the counter is
   assigned the lowered start, a word value of the kernel, before the EQ
   that ends the loop reads it.  Provable from the kernel's emit and keep
   lemmas. *)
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
  ACCEPT_TAC ricfWordKindTrialTheory.compile_for_range_cond_word_kind_eq
QED

fun range_cond_core checks = ``
  do counter_var <- fresh_var;
     emit_inst ASSIGN [start_op] [counter_var];
     ^checks;
     end_val <- emit_op ADD [start_op; rounds];
     emit_inst JMP [Label cond_lbl] [];
     new_block cond_lbl;
     emit_op EQ [Var counter_var; end_val] od``

val range_cond_m = range_cond_core
  ``compile_range_bound_checks start_op end_op rounds bound is_signed``

Triviality range_cond_word_kind_keep:
  word_kind_keep Q WK (K T) ^range_cond_m (K (K T))
Proof
  simp[comp_ignore_bind_def] >> irule word_kind_keep_bind_fresh >>
  gen_tac >> BETA_TAC >> irule word_kind_keep_under_final >>
  irule word_kind_keep_bind_under >> reverse conj_tac
  >- simp[word_kind_keep_reserved] >>
  gen_tac >> BETA_TAC >> irule word_kind_keep_plain_under >>
  conj_tac >- metis_tac[not_fresh_at_mono] >>
  Cases_on `is_signed` >>
  simp[compile_range_bound_checks_def, comp_ignore_bind_def] >>
  REPEAT (FIRST [
    irule word_kind_keep_bind_plain >> conj_tac, gen_tac >> BETA_TAC,
    MATCH_ACCEPT_TAC word_kind_keep_emit_op, MATCH_ACCEPT_TAC word_kind_keep_emit_void,
    MATCH_ACCEPT_TAC word_kind_keep_emit_inst_empty, MATCH_ACCEPT_TAC word_kind_keep_new_block])
QED

Triviality stmt_eq_step_range_cond:
  ^(stmt_eq_step ``:operand``) Q P (\WK st. P ==> word_kind_operand WK start_op)
    ^range_cond_m (\r WK st. T)
Proof
  BETA_TAC >> rpt gen_tac >> strip_tac >> Cases_on `P`
  >- (fs[word_kind_extension_def, word_kind_operand_def, comp_ignore_bind_def] >>
      mp_tac (Q.SPECL [`start_op`,`end_op`,`rounds`,`bound`,`is_signed`,
          `cond_lbl`,`cs`,`r`,`cs'`,`Q`,`WK`] compile_for_range_cond_word_kind_eq) >>
      simp[comp_ignore_bind_def, word_kind_operand_def] >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then (qx_choose_then `Wout` strip_assume_tac) >>
      qexists_tac `Wout` >> fs[word_kind_extension_def] >>
      rpt conj_tac >>
      FIRST [first_assum ACCEPT_TAC,
        Cases_on `is_signed` >>
        fs[compile_range_bound_checks_def, comp_bind_def, comp_ignore_bind_def,
           comp_return_def, emitHelperTheory.emit_op_def, emitHelperTheory.emit_inst_def,
           emitHelperTheory.emit_void_def, fresh_var_def, fresh_id_def, emit_def,
           new_block_def] >> gvs[]]) >>
  mp_tac (SIMP_RULE (srw_ss()) [word_kind_keep_def] range_cond_word_kind_keep) >>
  fs[] >> disch_then (qspecl_then [`cs`,`r`,`cs'`] mp_tac) >> simp[] >>
  strip_tac >> qexists_tac `WK` >> simp[]
QED

Triviality stmt_eq_step_range_cond_optional:
  ^(stmt_eq_step ``:operand``) Q P (\WK st. P ==> word_kind_operand WK start_op)
    (^(range_cond_core ``if check_bounds then compile_range_bound_checks start_op end_op rounds bound is_signed
                         else comp_return ()``)) (\r WK st. T)
Proof
  Cases_on `check_bounds` >> simp_tac (srw_ss()) [comp_ignore_bind_def, fragFuelTheory.comp_bind_return]
  >- MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [comp_ignore_bind_def] stmt_eq_step_range_cond) >>
  rpt gen_tac >> strip_tac >>
  qmatch_asmsub_abbrev_tac `comp_bind fresh_var tail cs = _` >>
  Cases_on `fresh_var cs` >> rename1 `fresh_var cs = (ix,a)` >>
  mp_tac (Q.INST [`P` |-> `P`] word_kind_step_fresh_tracked) >>
  simp[word_kind_step_def] >> disch_then (qspecl_then [`cs`,`ix`,`a`,`WK`] mp_tac) >>
  simp[] >> disch_then (qx_choose_then `Wmid` strip_assume_tac) >>
  `word_kind_extension Q a Wmid a Wmid /\ (P ==> word_kind_operand Wmid start_op)` by
    (fs[word_kind_extension_def] >> metis_tac[word_kind_operand_mono]) >>
  `word_kind_step Q (\WK st. not_fresh_at st ix /\ (ix IN WK <=> P) /\
      (P ==> word_kind_operand WK start_op)) (tail ix) (\r WK st. ix IN WK <=> P)` by
    (simp[Abbr `tail`] >> irule word_kind_step_bind >>
     qexists_tac `\r WK st. not_fresh_at st ix /\ (ix IN WK <=> P)` >> reverse conj_tac
     >- MATCH_ACCEPT_TAC (Q.INST [`x` |-> `ix`,`op` |-> `start_op`] word_kind_step_assign_tracked) >>
     gen_tac >> BETA_TAC >> irule word_kind_step_conseq >>
     qexistsl_tac [`\WK st. not_fresh_at st ix /\ (ix IN WK <=> P)`,
                   `\r WK st. not_fresh_at st ix /\ (ix IN WK <=> P)`] >> simp[] >>
     ho_match_mp_tac (SIMP_RULE (srw_ss()) [] (Q.INST [`P` |-> `P`] word_kind_step_keep_tracked)) >>
     gen_tac >> REPEAT (FIRST [irule word_kind_keep_bind_plain >> conj_tac,
       gen_tac >> BETA_TAC, MATCH_ACCEPT_TAC word_kind_keep_emit_op,
       MATCH_ACCEPT_TAC word_kind_keep_new_block, MATCH_ACCEPT_TAC word_kind_keep_emit_inst_empty])) >>
  qpat_assum `fresh_var cs = _` (fn th => qpat_assum `comp_bind fresh_var tail cs = _`
     (assume_tac o SIMP_RULE (srw_ss()) [comp_bind_def,LET_THM,pairTheory.UNCURRY,th])) >>
  qpat_x_assum `word_kind_step Q _ (tail ix) _`
    (drule_all_then strip_assume_tac o SIMP_RULE (srw_ss()) [word_kind_step_def]) >>
  rename1 `word_kind_extension Q a Wmid cs' Wout` >>
  qexists_tac `Wout` >> simp[] >>
  conj_tac >- metis_tac[word_kind_extension_trans] >>
  rpt strip_tac >>
  `~MEM i (state_insts a)` by gvs[fresh_var_def,state_insts_def,all_blocks_def] >>
  `EVERY (\j. MEM j (state_insts a) \/ j.inst_opcode <> EQ \/
        ?v. j.inst_operands = [Var ix;v]) (state_insts cs')` by
    (qpat_assum `tail ix a = _` (SUBST1_TAC o SYM o REWRITE_RULE [pairTheory.SND] o
       AP_TERM ``SND : operand # compile_state -> compile_state``) >> qunabbrev_tac `tail` >> BETA_TAC >>
     REPEAT (FIRST [irule every_state_insts_bind, irule every_state_insts_ignore_bind,
       irule every_state_insts_emit_op, irule every_state_insts_emit_inst,
       irule every_state_insts_new_block, gen_tac >> BETA_TAC, conj_tac, strip_tac,
       simp[EVERY_MEM,mk_inst_def] >> NO_TAC])) >>
  qpat_x_assum `EVERY _ (state_insts cs')` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
  disch_then (qspec_then `i` mp_tac) >> simp[] >> disch_then (qx_choose_then `v` mp_tac) >> simp[]
QED

Resume compile_stmt_word_kind_eq[range]:
  markerLib.RESUME_TAC >> rpt strip_tac >>
  rename1 `compile_stmt cenv lctx ty (For name fty (Range start_e end_e) bound loop_body) cs = _` >>
  qpat_x_assum `compile_stmt _ _ _ (For _ _ (Range _ _) _ _) _ = _` mp_tac >>
  simp_tac std_ss [range_loop_split] >>
  qmatch_goalsub_abbrev_tac `comp_bind front _ cs = _` >>
  Cases_on `front cs` >> rename1 `front cs = (packet,mid)` >>
  PairCases_on `packet` >>
  asm_simp_tac bool_ss [Once comp_bind_def, LET_THM, pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND] >> strip_tac >>
  suspend "range_prefix_and_body"
QED

Resume compile_stmt_word_kind_eq[range_prefix_and_body]:
  rename1 `front cs = ((body_ce,exit_lbl,incr_lbl,cond_lbl,counter),mid)` >>
  `shape_state mid /\
    loweringShapeProps$cenv_shape_mode_ok (\x. x NOTIN WK) F mid body_ce /\
    loweringShapeProps$cenv_shape_mode_ok (\x. x NOTIN WK) F mid cenv /\
    body_ce.ce_struct_fields = cenv.ce_struct_fields /\
    loop_ctx_shape_ok (InLoop exit_lbl incr_lbl) /\
    not_fresh_at mid counter` by
   (mp_tac (Q.INST [`id` |-> `name`, `VP` |-> `\x. x NOTIN WK`, `static` |-> `F`,
     `internal` |-> `IS_SOME cenv.ce_return_pc`] range_loop_prefix_shape) >>
    `expr_shape_root_mode F = (\e. F)` by simp[FUN_EQ_THM, expr_shape_root_mode_def] >>
    simp[supportedTraverseFalseTheory.supported_exists_false, shape_mode_step_def] >>
    disch_then (qspecl_then [`cs`,`(body_ce,exit_lbl,incr_lbl,cond_lbl,counter)`,`mid`] mp_tac) >>
    impl_tac
    >- (fs[shape_fresh_names_def, Abbr `front`] >> rpt conj_tac >>
        FIRST [first_assum ACCEPT_TAC, rpt strip_tac >> res_tac]) >>
    simp[loop_ctx_shape_ok_def, plain_operand_def, jump_label_ok_def] >>
    strip_tac >> mp_tac (Q.SPECL [`IS_SOME cenv.ce_return_pc`, `compiler_label`, `cs`, `mid`]
      (SIMP_RULE bool_ss [shape_mode_stable_def] (Q.INST [`VP` |-> `\x. x NOTIN WK`, `static` |-> `F`]
        (Q.SPEC `cenv` cenv_shape_ok_stable_mode)))) >> simp[]) >>
  suspend "range_typed_prefix"
QED

Triviality stmt_eq_step_range_endpoints:
  acyclic_struct_metadata cenv.ce_struct_fields /\
  (P ==> ?env. well_typed_iterator env fty (Range start_e end_e) /\ ^env_ok) ==>
  ^(stmt_eq_step ``:operand``) Q P (\WK st. T)
    (lower_value compile_expr cenv fty start_e) (\op WK st. P ==> word_kind_operand WK op) /\
  ^(stmt_eq_step ``:operand``) Q P (\WK st. T)
    (lower_value compile_expr cenv fty end_e) (\op WK st. P ==> word_kind_operand WK op)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  `is_int_type fty ==> is_word_type fty` by
    (Cases_on `fty` >> simp[] >> rename1 `BaseT bt` >>
     Cases_on `bt` >> simp[is_word_type_def]) >>
  conj_tac >>
  FIRST [
    MATCH_MP_TAC (SIMP_RULE (srw_ss()) [] (Q.INST [`e` |-> `start_e`, `ty` |-> `fty`,
                                     `need` |-> `P`] stmt_eq_step_lower_value)),
    MATCH_MP_TAC (SIMP_RULE (srw_ss()) [] (Q.INST [`e` |-> `end_e`, `ty` |-> `fty`,
                                     `need` |-> `P`] stmt_eq_step_lower_value))] >>
  simp[] >> fs[well_typed_iterator_def] >> rpt conj_tac >> strip_tac >>
  qpat_x_assum `P ==> ?env. _` mp_tac >> simp[] >>
  disch_then (qx_choose_then `env` strip_assume_tac) >>
  FIRST [simp[] >> NO_TAC,
         qexists_tac `env` >> simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC]
QED

Resume compile_stmt_word_kind_eq[range_typed_prefix]:
  qabbrev_tac `P = ?env. well_typed_iterator env fty (Range start_e end_e) /\ ^env_ok` >>
  mp_tac (Q.INST [`P` |-> `P`] stmt_eq_step_range_endpoints) >>
  impl_tac >- simp[Abbr `P`] >>
  disch_then (strip_assume_tac o BETA_RULE) >> suspend "range_declare_and_cond"
QED

Resume compile_stmt_word_kind_eq[range_declare_and_cond]:
  Cases_on `lower_value compile_expr cenv fty start_e cs` >>
  rename1 `lower_value compile_expr cenv fty start_e cs = (start_op,left)` >>
  Cases_on `lower_value compile_expr cenv fty end_e left` >>
  rename1 `lower_value compile_expr cenv fty end_e left = (end_op,after_bounds)` >>
  `word_kind_extension Q cs WK cs WK` by metis_tac[word_kind_extension_refl] >>
  qpat_x_assum `!a r b W. _ /\ _ /\ lower_value _ _ _ start_e a = _ ==> _`
    (qspecl_then [`cs`,`start_op`,`left`,`WK`] mp_tac) >>
  simp[] >> disch_then (qx_choose_then `WL` strip_assume_tac) >>
  `word_kind_extension Q left WL left WL` by
    (fs[word_kind_extension_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `!a r b W. _ /\ _ /\ lower_value _ _ _ end_e a = _ ==> _`
    (qspecl_then [`left`,`end_op`,`after_bounds`,`WL`] mp_tac) >>
  simp[] >> disch_then (qx_choose_then `WB` strip_assume_tac) >>
  `word_kind_extension Q cs WK after_bounds WB` by
    metis_tac[word_kind_extension_trans] >>
  `P ==> word_kind_operand WB start_op` by
    (strip_tac >> irule word_kind_operand_mono >>
     fs[word_kind_extension_def] >> metis_tac[]) >>
  qpat_x_assum `front cs = _` mp_tac >>
  asm_simp_tac bool_ss [Abbr `front`, Once comp_bind_def, LET_THM, pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND] >>
  asm_simp_tac bool_ss [Once comp_bind_def, LET_THM, pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND] >> strip_tac >>
  suspend "range_after_bounds"
QED

Triviality declare_loop_local_word_kind_frame:
  declare_local cenv id fty a = (body_ce,b) /\
  word_kind_extension Q a WK a WK /\ shape_state a /\
  loweringShapeProps$cenv_shape_mode_ok (\x. x NOTIN WK) F a cenv ==>
  word_kind_extension Q a WK b WK /\ state_insts b = state_insts a /\
  a.cs_next_var <= b.cs_next_var /\ shape_state b /\
  loweringShapeProps$cenv_shape_mode_ok (\x. x NOTIN WK) F b body_ce /\
  body_ce.ce_struct_fields = cenv.ce_struct_fields /\
  body_ce.ce_func_return_type = cenv.ce_func_return_type /\
  body_ce.ce_func_defaults = cenv.ce_func_defaults
Proof
  strip_tac >>
  `declare_stmt_local cenv (AnnAssign id fty ARB) a = (body_ce,b)`
    by simp[declare_stmt_local_def] >>
  drule_all declare_stmt_local_word_kind_frame >> strip_tac >>
  `!v. v IN WK ==> not_fresh_at a v` by fs[word_kind_extension_def] >>
  drule_all stmt_word_kind_declare_shape >>
  fs[word_kind_extension_def] >> metis_tac[]
QED

Resume compile_stmt_word_kind_eq[range_after_bounds]:
  qpat_x_assum `comp_bind _ _ after_bounds = _` mp_tac >>
  qmatch_goalsub_abbrev_tac `comp_bind choice _ after_bounds = _` >>
  Cases_on `choice after_bounds` >> rename1 `choice after_bounds = (rounds,after_sub)` >>
  `word_kind_extension Q after_bounds WB after_bounds WB` by
    (fs[word_kind_extension_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `word_kind_extension Q after_bounds WB after_sub WB /\
    after_bounds.cs_next_var <= after_sub.cs_next_var /\
    EVERY (\i. MEM i (state_insts after_bounds) \/ i.inst_opcode <> EQ) (state_insts after_sub)` by
    (Cases_on `?at bt a b. start_e = Literal at (IntL a) /\ end_e = Literal bt (IntL b)`
     >- (gvs[Abbr `choice`, comp_return_def, EVERY_MEM]) >>
     `choice = emit_op SUB [end_op;start_op]` by
       (qunabbrev_tac `choice` >> Cases_on `start_e` >> simp[] >>
        Cases_on `end_e` >> simp[] >> BasicProvers.EVERY_CASE_TAC >> gvs[]) >>
     mp_tac (SIMP_RULE (srw_ss()) [word_kind_keep_def]
       (Q.INST [`opc` |-> `SUB`,`ops` |-> `[end_op;start_op]`,`WK` |-> `WB`] word_kind_keep_emit_op)) >>
     disch_then (qspecl_then [`after_bounds`,`rounds`,`after_sub`] mp_tac) >>
     impl_tac >- metis_tac[] >> strip_tac >> simp[] >>
     qpat_assum `choice = emit_op SUB _` (fn th =>
       qpat_assum `choice after_bounds = _` (SUBST1_TAC o SYM o REWRITE_RULE [pairTheory.SND,th] o
         AP_TERM ``SND : operand # compile_state -> compile_state``)) >>
     MATCH_MP_TAC every_state_insts_emit_op >> simp[EVERY_MEM,mk_inst_def]) >>
  pop_assum strip_assume_tac >>
  `word_kind_extension Q cs WK after_sub WB` by
    metis_tac[word_kind_extension_trans, arithmeticTheory.LESS_EQ_TRANS] >>
  `word_kind_extension Q after_sub WB after_sub WB` by
    (fs[word_kind_extension_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  asm_simp_tac bool_ss [Once comp_bind_def, LET_THM, pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND] >>
  Cases_on `declare_local cenv name fty after_sub` >>
  rename1 `declare_local cenv name fty after_sub = (local_ce,allocated)` >>
  asm_simp_tac bool_ss [Once comp_bind_def, LET_THM, pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND] >> strip_tac >>
  suspend "range_after_declare"
QED

Triviality stmt_eq_step_slot_copy:
  ^(stmt_eq_step ``:string``) Q P (\WK st. T)
    (compile_slot_to_memory src dst wc loc) (\r WK st. T)
Proof
  BETA_TAC >> rpt gen_tac >> strip_tac >>
  `cs.cs_next_var <= cs'.cs_next_var` by
    (mp_tac (Q.SPECL [`src`,`dst`,`wc`,`loc`,`LocMemory`,`F`,`cs`]
      ci_mono_compile_word_copy_loop) >>
     fs[contextTheory.compile_slot_to_memory_def, ci_mono_def]) >>
  fs[contextTheory.compile_slot_to_memory_def, contextTheory.compile_word_copy_loop_def,
     contextTheory.compile_word_copy_loop_op_def] >>
  `^frame_pre` by
    (fs[word_kind_extension_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  fs[] >>
  drule_all compile_word_copy_loop_base_word_kind_eq >>
  strip_tac >> qexists_tac `WK'` >> simp[] >> disch_tac >> first_assum ACCEPT_TAC
QED

Triviality stmt_eq_step_imm_copy:
  ^(stmt_eq_step ``:unit``) Q P (\WK st. T)
    (compile_imm_copy_to_memory ctor imm src dst n off) (\r WK st. T)
Proof
  simp[] >> ho_match_mp_tac (SIMP_RULE (srw_ss()) []
    (Q.INST [`H` |-> `\WK:string set. T`]
      (INST_TYPE [Type.alpha |-> ``:unit``] o2WalkExprEqTheory.eq_step_keep_eq_free))) >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[word_kind_keep_imm_copy] >>
  gen_tac >> irule (SIMP_RULE (srw_ss()) [] o2WalkExprEqTheory.suffix_without_eq) >>
  simp[ci_mono_compile_imm_copy_to_memory] >>
  mp_tac (Q.INST [`P` |-> `\opc. opc <> EQ`,
      `prefix_len` |-> `LENGTH (state_insts cs)`] outcomes_free_imm_copy_suffix) >>
  simp[state_inst_suffix_def, rich_listTheory.DROP_LENGTH_NIL]
QED

fun stmt_eq_void opc =
  SIMP_RULE (srw_ss()) [] (Q.INST [`opc` |-> opc] o2WalkExprEqTheory.eq_step_emit_void)

val stmt_eq_return_unit = SIMP_RULE (srw_ss()) []
  (Q.INST [`A` |-> `\WK st. T`,`R` |-> `\r WK st. T`,`r` |-> `()`]
    (INST_TYPE [Type.alpha |-> ``:unit``] o2WalkExprEqTheory.eq_step_return))

fun stmt_eq_under_metadata thm =
  MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) []
    (MATCH_MP thm (ASSUME ``acyclic_struct_metadata cenv.ce_struct_fields``)))

fun stmt_eq_bind_unit arg_type =
  qmatch_goalsub_abbrev_tac `comp_bind first_part rest_part _ = _` >>
  ho_match_mp_tac (SIMP_RULE (srw_ss()) []
    (Q.INST [`A` |-> `\WK st. T`,`post` |-> `\r WK st. T`,`R` |-> `\r WK st. T`,
             `m` |-> `first_part`,`f` |-> `rest_part`]
      (INST_TYPE [Type.alpha |-> arg_type, Type.beta |-> ``:unit``] o2WalkExprEqTheory.eq_step_bind))) >>
  qunabbrev_tac `first_part` >> qunabbrev_tac `rest_part` >> BETA_TAC >> conj_tac

Triviality stmt_eq_step_copy_memory:
  ^(stmt_eq_step ``:unit``) Q P (\WK st. T)
    (compile_copy_memory dst src sz) (\r WK st. T)
Proof
  Cases_on `sz` >>
  simp[contextTheory.compile_copy_memory_def, stmt_eq_return_unit] >>
  MATCH_ACCEPT_TAC (stmt_eq_void `MCOPY`)
QED

Triviality stmt_eq_step_iter_elem_copy:
  acyclic_struct_metadata cenv.ce_struct_fields ==>
  ^(stmt_eq_step ``:unit``) Q P (\WK st. T)
    (compile_iter_elem_copy cenv elem_ptr dst stride loc slots fty elem_ty) (\r WK st. T)
Proof
  strip_tac >> Cases_on `slots` >>
  simp[compile_iter_elem_copy_def, comp_ignore_bind_def]
  >- (stmt_eq_bind_unit ``:string`` >>
      FIRST [MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] stmt_eq_step_slot_copy),
             simp[stmt_eq_return_unit]]) >>
  IF_CASES_TAC >> simp[]
  >- (IF_CASES_TAC >> simp[]
      >- (stmt_eq_bind_unit ``:operand`` >>
          FIRST [MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] o2WalkExprEqTheory.eq_step_ptr_load_plain),
                 MATCH_ACCEPT_TAC (stmt_eq_void `MSTORE`)]) >>
      Cases_on `loc` >> simp[] >>
      FIRST [MATCH_ACCEPT_TAC (stmt_eq_void `CALLDATACOPY`),
             MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] stmt_eq_step_imm_copy),
             MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] stmt_eq_step_copy_memory)]) >>
  IF_CASES_TAC >> simp[]
  >- (stmt_eq_bind_unit ``:operand`` >>
      FIRST [MATCH_ACCEPT_TAC (stmt_eq_void `MSTORE`), MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) []
        (Q.INST [`H` |-> `\WK:string set. T`,`opc` |-> `MLOAD`] o2WalkExprEqTheory.eq_step_emit_keep))]) >>
  stmt_eq_under_metadata o2WalkExprEqTheory.eq_step_store_memory
QED

val stmt_plain : (Q.tmquote, Q.tmquote) subst = [`A` |-> `\WK st. T`, `R` |-> `\r WK st. T`]

fun stmt_plain_rule th =
  ho_match_mp_tac (SIMP_RULE (srw_ss()) [] th) >>
  CONV_TAC (DEPTH_CONV ETA_CONV)

fun stmt_eq_bind src_ty dst_ty =
  stmt_plain_rule (Q.INST stmt_plain
    (INST_TYPE [Type.alpha |-> src_ty, Type.beta |-> dst_ty] eq_step_bind_plain)) >>
  conj_tac

val assign_step_types = [``:unit``, ``:operand``, ``:operand list``, ``:buffer``, ``:string``,
  ``:vyper_value``, ``:vyper_value list``, ``:operand # data_location option # place_ty option``]

fun stmt_eq_assign_chain lemmas =
  REPEAT (FIRST [
    FIRST (map (MATCH_ACCEPT_TAC o SIMP_RULE (srw_ss()) []) lemmas),
    stmt_plain_rule (Q.INST [`H` |-> `\WK:string set. T`] eq_step_emit_keep) >> simp[],
    stmt_plain_rule eq_step_emit_void >> simp[],
    stmt_plain_rule (cj 4 eq_abi_buffer_atoms) >> simp[],
    FIRST (map (fn ty => MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) []
      (Q.INST stmt_plain (INST_TYPE [Type.alpha |-> ty] eq_step_return))))
      assign_step_types),
    FIRST (map (fn ty => FIRST (map (stmt_eq_bind ty) assign_step_types)) assign_step_types),
    first_assum (MATCH_ACCEPT_TAC o SIMP_RULE (srw_ss()) []),
    first_assum (fn th => irule (SIMP_RULE (srw_ss()) [] th) >> simp[] >> NO_TAC),
    IF_CASES_TAC >> simp[],
    (fn (asl,g) => if is_forall g andalso type_of (fst (dest_forall g)) <> ``:compile_state``
      then (gen_tac >> CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[LET_THM, fragFuelTheory.comp_bind_return]) (asl,g)
      else NO_TAC (asl,g))])

Triviality stmt_eq_step_store_at_loc:
  ^(stmt_eq_step ``:unit``) Q P (\WK st. T)
    (compile_store_at_loc imm dst value loc) (\r WK st. T)
Proof
  Cases_on `loc` >> simp[compile_store_at_loc_def]
  >- stmt_eq_assign_chain [] >>
  rename1 `SOME loc` >> Cases_on `loc` >> simp[compile_store_at_loc_def] >>
  stmt_eq_assign_chain [] >>
  Cases_on `imm` >> simp[contextTheory.compile_imm_store_word_def, comp_ignore_bind_def] >>
  stmt_eq_assign_chain []
QED

Triviality stmt_eq_step_word_copy_base:
  ^(stmt_eq_step ``:string``) Q P (\WK st. T)
    (compile_word_copy_loop_base src dst count_op load_loc store_loc is_ctor imm)
    (\r WK st. T)
Proof
  simp_tac bool_ss [] >> rpt gen_tac >> strip_tac >>
  `cs.cs_next_var <= cs'.cs_next_var` by
    (mp_tac (Q.SPECL [`src`,`dst`,`count_op`,`load_loc`,`store_loc`,`is_ctor`,`imm`,`cs`]
       ci_mono_word_copy) >> simp[ci_mono_def]) >>
  `^frame_pre` by (fs[word_kind_extension_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  drule_all compile_word_copy_loop_base_word_kind_eq >>
  disch_then (qx_choose_then `Wout` strip_assume_tac) >>
  qexists_tac `Wout` >> simp[] >> disch_tac >> first_assum ACCEPT_TAC
QED

Triviality stmt_eq_step_bytestring_word_count:
  ^(stmt_eq_step ``:operand``) Q P (\WK st. T)
    (compile_bytestring_word_count src) (\r WK st. T)
Proof
  simp[contextTheory.compile_bytestring_word_count_def] >> stmt_eq_assign_chain []
QED

Triviality stmt_eq_step_imm_store_word:
  ^(stmt_eq_step ``:unit``) Q P (\WK st. T)
    (compile_imm_store_word imm dst value) (\r WK st. T)
Proof
  simp[] >> MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [compile_store_at_loc_def]
    (Q.INST [`loc` |-> `SOME LocCode`] stmt_eq_step_store_at_loc))
QED

Triviality stmt_eq_step_lit_offset:
  ^(stmt_eq_step ``:operand``) Q P (\WK st. T)
    (compile_lit_byte_offset op off) (\r WK st. T)
Proof
  Cases_on `off = 0` >> Cases_on `op` >> simp[contextTheory.compile_lit_byte_offset_def] >>
  stmt_eq_assign_chain []
QED

Triviality stmt_eq_step_imm_store_words:
  !n off. ^(stmt_eq_step ``:unit``) Q P (\WK st. T)
    (compile_imm_store_words imm src dst n off) (\r WK st. T)
Proof
  Induct >> simp[contextTheory.compile_imm_store_words_def, comp_ignore_bind_def] >>
  stmt_eq_assign_chain [stmt_eq_step_lit_offset, stmt_eq_step_imm_store_word]
QED

Theorem stmt_eq_step_store_slots_mutual:
  (!cenv src dst ty transient.
    ^(stmt_eq_step ``:unit``) Q P (\WK st. T)
      (compile_store_slots cenv src dst ty transient) (\r WK st. T)) /\
  (!cenv src dst members mem_off slot_off transient.
    ^(stmt_eq_step ``:unit``) Q P (\WK st. T)
      (compile_store_slots_members cenv src dst members mem_off slot_off transient)
      (\r WK st. T)) /\
  (!cenv src dst elem count_op transient.
    ^(stmt_eq_step ``:unit``) Q P (\WK st. T)
      (compile_copy_elements_to_slots cenv src dst elem count_op transient) (\r WK st. T))
Proof
  simp_tac bool_ss [] >> ho_match_mp_tac contextTheory.compile_store_slots_ind >> rpt conj_tac
  >- suspend "dispatch"
  >- simp[Once contextTheory.compile_store_slots_def, stmt_eq_return_unit]
  >- suspend "members"
  >> suspend "elements"
QED

Resume stmt_eq_step_store_slots_mutual[dispatch]:
  markerLib.RESUME_TAC >> rpt gen_tac >> strip_tac >>
  Cases_on `transient` >>
  simp[Once contextTheory.compile_store_slots_def, LET_THM, comp_ignore_bind_def,
       contextTheory.compile_memory_to_storage_def, contextTheory.compile_memory_to_transient_def,
       contextTheory.compile_word_copy_loop_def, contextTheory.compile_word_copy_loop_op_def] >>
  stmt_eq_assign_chain [stmt_eq_step_bytestring_word_count, stmt_eq_step_word_copy_base] >>
  Cases_on `ty` >> gvs[is_bytestring_type_def] >>
  TRY (rename1 `ArrayT _ kind` >> Cases_on `kind` >> gvs[]) >>
  stmt_eq_assign_chain [] >>
  first_assum (fn th => mp_tac (SPEC_ALL th) >> simp[] >> NO_TAC)
QED

Resume stmt_eq_step_store_slots_mutual[members]:
  markerLib.RESUME_TAC >> rpt gen_tac >> strip_tac >>
  simp[Once contextTheory.compile_store_slots_def, comp_ignore_bind_def] >>
  stmt_eq_assign_chain [stmt_eq_step_lit_offset]
QED

val slot_loop_eq_free_tm = ``\m.
  !st ins. MEM ins (state_insts (SND (m st))) /\ ins.inst_opcode = EQ ==>
    MEM ins (state_insts st)``

fun slot_loop_eq_free ty = inst [Type.alpha |-> ty] slot_loop_eq_free_tm

fun stmt_keep_counter ctr =
  REPEAT (irule word_kind_keep_bind >>
    qexists_tac `K (\st. ^ctr NOTIN WK /\ not_fresh_at st ^ctr)` >> conj_tac >| [
      gen_tac >> simp[combinTheory.K_DEF],
      FIRST [MATCH_ACCEPT_TAC word_kind_keep_reserved,
        irule word_kind_keep_plain_under >>
        simp[word_kind_keep_emit_inst_empty, word_kind_keep_emit_op, word_kind_keep_new_block] >>
        metis_tac[not_fresh_at_mono]]]) >>
  irule word_kind_keep_return >> simp[]

Triviality stmt_slot_loop_counter_frame:
  word_kind_keep Q WK (K T) (begin_slot_loop prefix count_op)
    (\(counter,_,_) st. word_kind_reserved WK st [counter]) /\
  word_kind_keep Q WK (\st. word_kind_reserved WK st [counter])
    (end_slot_loop (counter,header,exit_lbl)) (K (K T)) /\
  ^(slot_loop_eq_free ``:string # string # string``) (begin_slot_loop prefix count_op) /\
  ^(slot_loop_eq_free ``:unit``) (end_slot_loop (counter,header,exit_lbl))
Proof
  simp_tac bool_ss [] >> rpt conj_tac
  >- (simp[contextTheory.begin_slot_loop_def, comp_ignore_bind_def, word_kind_reserved_def] >>
      NTAC 3 (irule word_kind_keep_bind >> qexists_tac `K (K T)` >>
              simp[word_kind_keep_fresh_label] >> gen_tac >> BETA_TAC) >>
      irule word_kind_keep_bind >>
      qexists_tac `\v st. v NOTIN WK /\ not_fresh_at st v` >>
      simp[word_kind_keep_fresh_var] >> qx_gen_tac `ctr` >> stmt_keep_counter ``ctr:string``)
  >- (simp[contextTheory.end_slot_loop_def, comp_ignore_bind_def, word_kind_reserved_def] >>
      stmt_keep_counter ``counter:string``) >>
  simp[contextTheory.begin_slot_loop_def, contextTheory.end_slot_loop_def,
       comp_bind_def, comp_ignore_bind_def, comp_return_def, fresh_var_def,
       fresh_label_def, new_block_def, emitHelperTheory.emit_op_def, emitHelperTheory.emit_inst_def, fresh_id_def, emit_def,
       state_insts_def, all_blocks_def, MAP_APPEND, FLAT_APPEND, MEM_APPEND, mk_inst_def] >> rpt strip_tac >> gvs[]
QED

Triviality stmt_eq_step_slot_loop:
  (!counter.
    ^(stmt_eq_step ``:unit``) Q P (\WK st. T) (slot_work counter) (\r WK st. T)) ==>
  ^(stmt_eq_step ``:unit``) Q P (\WK st. T)
    (do loop <- begin_slot_loop prefix count_op;
        slot_work (FST loop); end_slot_loop loop od) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> strip_tac >> rpt gen_tac >>
  Cases_on `begin_slot_loop prefix count_op cs` >>
  rename1 `begin_slot_loop prefix count_op cs = (slot_tuple,opened)` >>
  PairCases_on `slot_tuple` >>
  rename1 `begin_slot_loop prefix count_op cs = ((counter,header,exit_lbl),opened)` >>
  Cases_on `slot_work counter opened` >>
  rename1 `slot_work counter opened = (ignored,mid)` >> Cases_on `ignored` >>
  simp[comp_bind_def, comp_ignore_bind_def] >> strip_tac >>
  mp_tac (BETA_RULE (CONJUNCT1 (Q.INST [`WK` |-> `WK`,`Q` |-> `Q`,
    `prefix` |-> `prefix`, `count_op` |-> `count_op`] stmt_slot_loop_counter_frame))) >>
  simp[word_kind_keep_def] >>
  disch_then (qspecl_then [`cs`,`(counter,header,exit_lbl)`,`opened`] mp_tac) >>
  simp[] >> strip_tac >>
  `word_kind_extension Q opened WK opened WK` by
    (fs[word_kind_extension_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `!counter cs r cs' WK. _`
    (qspecl_then [`counter`,`opened`,`()`,`mid`,`WK`] mp_tac) >>
  simp[] >> disch_then (qx_choose_then `Wmid` strip_assume_tac) >>
  `word_kind_reserved Wmid mid [counter]` by
    (fs[word_kind_reserved_def] >> metis_tac[word_kind_extension_reserved]) >>
  `word_kind_extension Q mid Wmid mid Wmid` by
    (fs[word_kind_extension_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [`WK` |-> `Wmid`, `Q` |-> `Q`, `counter` |-> `counter`,
    `header` |-> `header`, `exit_lbl` |-> `exit_lbl`] (cj 2 stmt_slot_loop_counter_frame)) >>
  simp[word_kind_keep_def] >>
  disch_then (qspecl_then [`mid`,`cs'`] mp_tac) >>
  simp[] >> strip_tac >> qexists_tac `Wmid` >> simp[] >>
  `cs.cs_next_var <= mid.cs_next_var` by decide_tac >>
  conj_tac
  >- (irule word_kind_extension_trans >> qexistsl_tac [`Wmid`,`mid`] >> simp[] >>
      irule word_kind_extension_trans >> qexistsl_tac [`WK`,`opened`] >> simp[]) >>
  rpt strip_tac >>
  `MEM i (state_insts mid)` by
    (mp_tac (Q.INST [`counter` |-> `counter`, `header` |-> `header`, `exit_lbl` |-> `exit_lbl`]
       (cj 4 stmt_slot_loop_counter_frame)) >> simp[] >> metis_tac[]) >>
  `~MEM i (state_insts opened)` by
    (mp_tac (Q.SPECL [`cs`,`i`] (BETA_RULE (Q.INST
       [`prefix` |-> `prefix`, `count_op` |-> `count_op`]
       (cj 3 stmt_slot_loop_counter_frame)))) >> simp[]) >>
  qpat_x_assum `P ==> !i u w. _`
    (fn th => mp_tac (Q.SPECL [`i`,`u`,`w`] (MATCH_MP th (ASSUME ``P:bool``)))) >> simp[]
QED

fun stmt_slot_loop_compose prefix work =
  match_mp_tac (SIMP_RULE (srw_ss()) [comp_ignore_bind_def, comp_bind_assoc, LET_THM]
    (BETA_RULE (Q.INST [`prefix` |-> prefix, `slot_work` |-> work] stmt_eq_step_slot_loop)))

Resume stmt_eq_step_store_slots_mutual[elements]:
  markerLib.RESUME_TAC >> rpt gen_tac >> strip_tac >>
  simp[Once contextTheory.compile_store_slots_def, LET_THM, comp_ignore_bind_def] >>
  stmt_slot_loop_compose `"dyn"` `\counter.
      do src_off <- emit_op MUL [Var counter; Lit (n2w (type_memory_bytes cenv elem))];
         src_elem <- emit_op ADD [src;src_off];
         slot_off <- emit_op MUL [Var counter; Lit (n2w (type_memory_bytes cenv elem DIV 32))];
         slot_elem <- emit_op ADD [dst;slot_off];
         compile_store_slots cenv src_elem slot_elem elem transient od` >>
  gen_tac >> simp[comp_ignore_bind_def] >> stmt_eq_assign_chain [] >>
  first_assum (fn th => mp_tac (SPEC_ALL th) >> simp[] >> NO_TAC)
QED

Finalise stmt_eq_step_store_slots_mutual[local]

val stmt_eq_step_store_slots = cj 1 stmt_eq_step_store_slots_mutual

Triviality stmt_eq_step_assign_value:
  acyclic_struct_metadata cenv.ce_struct_fields ==>
  ^(stmt_eq_step ``:unit``) Q P (\WK st. T)
    (compile_assign_value cenv dst dst_loc value prim src_loc dst_ty src_ty bytes)
    (\r WK st. T)
Proof
  simp_tac bool_ss [] >> strip_tac >> Cases_on `dst_loc` >>
  simp[compile_assign_value_def, LET_THM, comp_ignore_bind_def, fragFuelTheory.comp_bind_return,
       contextTheory.compile_store_immutable_bytestring_def] >>
  stmt_eq_assign_chain [cj 1 eq_abi_buffer_atoms, stmt_eq_step_copy_memory,
    stmt_eq_step_imm_store_word, stmt_eq_step_imm_store_words,
    stmt_eq_step_store_slots, stmt_eq_step_bytestring_word_count, stmt_eq_step_word_copy_base,
    MATCH_MP eq_step_store_memory (ASSUME ``acyclic_struct_metadata cenv.ce_struct_fields``),
    cj 1 (MATCH_MP word_kind_typed_copy_eq (ASSUME ``acyclic_struct_metadata cenv.ce_struct_fields``))]
QED

Triviality stmt_eq_step_tuple_load:
  !tys offset. ^(stmt_eq_step ``:operand list``) Q P (\WK st. T)
    (compile_tuple_load_all cenv src tys offset) (\r WK st. T)
Proof
  Induct >> simp[compile_tuple_load_all_def, LET_THM, contextTheory.compile_load_memory_def] >>
  stmt_eq_assign_chain []
QED

val stmt_target_ptr_ty = ``:operand # data_location option # place_ty option``

val stmt_get_target_step = ``\Q P cenv bt.
  ^(stmt_eq_step stmt_target_ptr_ty) Q P (\WK st. T)
    (compile_get_target_ptr compile_expr cenv bt) (\r WK st. T)``

Triviality stmt_eq_step_get_target:
  acyclic_struct_metadata cenv.ce_struct_fields /\
  (P ==> ?env. IS_SOME (type_place_target env bt) /\ ^env_ok) ==>
  ^stmt_get_target_step Q P cenv bt
Proof
  simp_tac bool_ss [] >> strip_tac >> stmt_plain_rule (cj 1 eq_step_pop_atoms) >>
  gen_tac >> disch_tac >> MATCH_MP_TAC (SIMP_RULE (srw_ss()) []
    (Q.INST [`need` |-> `F`] stmt_eq_step_expr)) >>
  simp[] >> disch_tac >>
  qpat_x_assum `P ==> ?env. _` mp_tac >> asm_simp_tac bool_ss [] >>
  disch_then (qx_choose_then `tenv` strip_assume_tac) >>
  `well_typed_expr tenv e` by
    (mp_tac (Q.SPECL [`bt`,`tenv`] intcall_args_target_indices_typed) >> simp[]) >>
  qexists_tac `tenv` >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Triviality stmt_eq_step_tuple_store:
  acyclic_struct_metadata cenv.ce_struct_fields ==>
  !tys targets vals.
    (!bt. MEM (BaseTarget bt) targets ==> ^stmt_get_target_step Q P cenv bt) ==>
    ^(stmt_eq_step ``:unit``) Q P (\WK st. T)
      (compile_tuple_store_all cenv tys targets vals) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  Induct >> Cases_on `targets` >> Cases_on `vals` >>
  simp[compile_tuple_store_all_def, stmt_eq_return_unit] >>
  rename1 `target::targets` >> Cases_on `target` >>
  simp[compile_tuple_store_all_def, comp_ignore_bind_def, fragFuelTheory.comp_bind_return, LET_THM] >>
  rpt gen_tac >> strip_tac >>
  stmt_eq_assign_chain [stmt_eq_step_store_at_loc,
    MATCH_MP stmt_eq_step_assign_value (ASSUME ``acyclic_struct_metadata cenv.ce_struct_fields``)]
  >- (qpat_x_assum `!bt. _ ==> !cs r cs' WK. _ /\ compile_get_target_ptr _ _ _ _ = _ ==> _`
        (qspec_then `b` mp_tac) >> simp[]) >>
  rename1 `compile_tuple_store_all cenv tys targets vals` >>
  qpat_x_assum `!targets vals. _ ==> _` (qspecl_then [`targets`,`vals`] mp_tac) >>
  impl_tac
  >- (qx_gen_tac `bt` >> strip_tac >> first_x_assum (qspec_then `bt` mp_tac) >> simp[]) >>
  simp[] >> first_assum ACCEPT_TAC
QED

Triviality stmt_eq_step_tuple_unpack:
  acyclic_struct_metadata cenv.ce_struct_fields /\
  (!bt. MEM (BaseTarget bt) targets ==> ^stmt_get_target_step Q P cenv bt) ==>
  ^(stmt_eq_step ``:unit``) Q P (\WK st. T)
    (compile_tuple_unpack cenv src_ty stage targets src) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  simp[compile_tuple_unpack_def, LET_THM, comp_ignore_bind_def, fragFuelTheory.comp_bind_return] >>
  stmt_eq_assign_chain [cj 1 eq_abi_buffer_atoms, stmt_eq_step_tuple_load] >>
  rename1 `compile_tuple_store_all cenv _ targets vals` >>
  qmatch_goalsub_abbrev_tac `compile_tuple_store_all cenv elem_tys targets vals` >>
  mp_tac (Q.SPECL [`elem_tys`,`targets`,`vals`]
    (MATCH_MP stmt_eq_step_tuple_store (ASSUME ``acyclic_struct_metadata cenv.ce_struct_fields``))) >>
  simp[] >> impl_tac >- first_assum ACCEPT_TAC >>
  simp[Abbr `elem_tys`]
QED

Resume compile_stmt_word_kind_eq[tuple_assign]:
  markerLib.RESUME_TAC >> strip_tac >>
  rename1 `compile_stmt cenv lctx ty (Assign (TupleTarget targets) e) cs = (r,cs')` >>
  qabbrev_tac `P = ?env rt. IS_SOME (type_stmt env rt (Assign (TupleTarget targets) e)) /\
                          ^ret_tie /\ ^env_ok` >>
  `^(stmt_eq_step ``:unit``) Q P (\WK st. T)
    (compile_stmt cenv lctx ty (Assign (TupleTarget targets) e)) (\r WK st. T)` by
    (simp[Once compile_stmt_def, LET_THM] >>
     stmt_eq_assign_chain [eq_step_unwrap_plain]
     >- (MATCH_MP_TAC (SIMP_RULE (srw_ss()) [] (Q.INST [`need` |-> `F`] stmt_eq_step_expr)) >>
         simp[Abbr `P`, Once type_stmt_def, AllCaseEqs()] >>
         disch_then (qx_choose_then `tenv` strip_assume_tac) >>
         qexists_tac `tenv` >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
     MATCH_MP_TAC (SIMP_RULE (srw_ss()) [] stmt_eq_step_tuple_unpack) >> simp[] >>
     gen_tac >> disch_tac >> MATCH_MP_TAC (SIMP_RULE (srw_ss()) [] stmt_eq_step_get_target) >>
     asm_simp_tac bool_ss [] >> disch_tac >>
     qpat_x_assum `Abbrev _` (mp_tac o SIMP_RULE (srw_ss()) [markerTheory.Abbrev_def]) >>
     asm_simp_tac bool_ss [] >>
     simp[Once type_stmt_def, AllCaseEqs(), vyperTypeArgFitsTheory.atarget_accepts_iff] >>
     disch_then (qx_choose_then `tenv` strip_assume_tac) >>
     qexists_tac `tenv` >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     qpat_x_assum `well_typed_atarget _ (TupleTarget targets) _` mp_tac >>
     simp[Once well_typed_atarget_def, LIST_REL_EL_EQN] >>
     strip_tac >>
     qpat_x_assum `MEM (BaseTarget bt) targets` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
     rename1 `BaseTarget bt = EL j targets` >>
     qpat_x_assum `!n. _ ==> well_typed_atarget _ (EL n targets) _` (qspec_then `j` mp_tac) >>
     qpat_x_assum `BaseTarget bt = EL j targets` (fn th => PURE_REWRITE_TAC [SYM th]) >>
     simp[Once well_typed_atarget_def, well_typed_target_def]) >>
  drule_all stmt_word_kind_frame_refl >> strip_tac >>
  qpat_x_assum `^(stmt_eq_step ``:unit``) Q P _ (compile_stmt _ _ _ _) _`
    (qspecl_then [`cs`,`r`,`cs'`,`WK`] mp_tac o BETA_RULE) >>
  asm_simp_tac bool_ss [] >> disch_then (qx_choose_then `WK'` strip_assume_tac) >>
  qexists_tac `WK'` >> conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> strip_tac >> qpat_x_assum `P ==> !i u w. _` MATCH_MP_TAC >>
  qunabbrev_tac `P` >> qexistsl_tac [`env`,`rt`] >> rpt conj_tac >> simp[] >> first_assum ACCEPT_TAC
QED

Triviality stmt_eq_step_clear_words:
  store_op <> EQ ==>
  !n off. ^(stmt_eq_step ``:unit``) Q P (\WK st. T)
    (clear_slot_words store_op slot off n) (\r WK st. T)
Proof
  strip_tac >> Induct >> simp[contextTheory.clear_slot_words_def, comp_ignore_bind_def] >>
  stmt_eq_assign_chain []
QED

Triviality stmt_eq_step_clear_slots_mutual:
  (!cenv slot ty store_op.
    store_op <> EQ ==>
    ^(stmt_eq_step ``:unit``) Q P (\WK st. T)
      (compile_store_empty_slots cenv slot ty store_op) (\r WK st. T)) /\
  (!cenv slot tys off store_op.
    store_op <> EQ ==>
    ^(stmt_eq_step ``:unit``) Q P (\WK st. T)
      (compile_clear_slot_members cenv slot tys off store_op) (\r WK st. T))
Proof
  simp_tac bool_ss [] >> ho_match_mp_tac contextTheory.compile_store_empty_slots_ind >>
  rpt conj_tac >> rpt gen_tac >> rpt (disch_then strip_assume_tac) >>
  simp[Once contextTheory.compile_store_empty_slots_def, LET_THM, comp_ignore_bind_def] >>
  stmt_eq_assign_chain []
  >- (mp_tac (Q.SPECL [`type_memory_bytes cenv ty DIV 32`,`0`]
       (UNDISCH stmt_eq_step_clear_words)) >> simp[])
  >- (stmt_slot_loop_compose `"clear_words"` `\counter.
        do dst <- emit_op ADD [slot; Var counter]; emit_void store_op [dst; Lit 0w] od` >>
      stmt_eq_assign_chain []) >>
  Cases_on `ty` >> gvs[] >>
  TRY (rename1 `ArrayT _ kind` >> Cases_on `kind` >> gvs[]) >>
  stmt_eq_assign_chain [] >>
  stmt_slot_loop_compose `"clear_elements"` `\counter.
    do off <- emit_op MUL [Var counter; Lit (n2w (type_memory_bytes cenv elem DIV 32))];
       dst <- emit_op ADD [slot;off];
       compile_store_empty_slots cenv dst elem store_op od` >>
  stmt_eq_assign_chain []
QED

Triviality stmt_eq_step_clear_slots:
  (store_op = SSTORE \/ store_op = TSTORE) ==>
  ^(stmt_eq_step ``:unit``) Q P (\WK st. T)
    (compile_store_empty_slots cenv dst dst_ty store_op) (\r WK st. T)
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`cenv`,`dst`,`dst_ty`,`store_op`] (cj 1 stmt_eq_step_clear_slots_mutual)) >>
  simp[]
QED

Resume compile_stmt_word_kind_eq[assign]:
  markerLib.RESUME_TAC >> strip_tac >>
  rename1 `compile_stmt cenv lctx ty (Assign (BaseTarget bt) e) cs = (r,cs')` >>
  qabbrev_tac `P = ?env rt. IS_SOME (type_stmt env rt (Assign (BaseTarget bt) e)) /\
                          ^ret_tie /\ ^env_ok` >>
  `^stmt_get_target_step Q P cenv bt` by
    (simp_tac bool_ss [] >> MATCH_MP_TAC (SIMP_RULE (srw_ss()) [] stmt_eq_step_get_target) >>
     asm_simp_tac bool_ss [] >> disch_tac >>
     qpat_x_assum `Abbrev _` (mp_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     asm_simp_tac bool_ss [] >> simp[optionTheory.IS_SOME_EXISTS] >>
     disch_then (qx_choose_then `tenv` strip_assume_tac) >>
     qpat_x_assum `type_stmt tenv _ (Assign (BaseTarget bt) e) = SOME _`
       (mp_tac o MATCH_MP whitelistCheckerDeclsTheory.type_stmt_assign_base_target_value) >>
     strip_tac >> qexists_tac `tenv` >> rpt conj_tac >> simp[] >>
     first_assum ACCEPT_TAC) >>
  `^(stmt_eq_step ``:unit``) Q P (\WK st. T)
     (compile_stmt cenv lctx ty (Assign (BaseTarget bt) e)) (\r WK st. T)` by
    (asm_simp_tac (srw_ss()) [Once compile_stmt_def, LET_THM, fragFuelTheory.comp_bind_return] >>
     IF_CASES_TAC
     >- (asm_simp_tac (srw_ss()) [pairTheory.ELIM_UNCURRY] >>
         stmt_eq_assign_chain [stmt_eq_step_store_at_loc] >>
         MATCH_MP_TAC (SIMP_RULE (srw_ss()) [] stmt_eq_step_clear_slots) >>
         Cases_on `FST (SND v) = SOME LocTransient` >> simp[]) >>
     stmt_eq_assign_chain [eq_step_unwrap_plain, eq_step_snapshot_vv,
       MATCH_MP stmt_eq_step_assign_value (ASSUME ``acyclic_struct_metadata cenv.ce_struct_fields``)]
     >- (MATCH_MP_TAC (SIMP_RULE (srw_ss()) [] (Q.INST [`need` |-> `F`] stmt_eq_step_expr)) >>
         simp[Abbr `P`, Once type_stmt_def, AllCaseEqs()] >>
         disch_then (qx_choose_then `tenv` strip_assume_tac) >>
         qexists_tac `tenv` >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
     BasicProvers.PURE_TOP_CASE_TAC >> simp[] >>
     stmt_eq_assign_chain [MATCH_MP stmt_eq_step_assign_value
       (ASSUME ``acyclic_struct_metadata cenv.ce_struct_fields``)]) >>
  drule_all stmt_word_kind_frame_refl >> strip_tac >>
  qpat_x_assum `^(stmt_eq_step ``:unit``) Q P _ (compile_stmt _ _ _ _) _`
    (qspecl_then [`cs`,`r`,`cs'`,`WK`] mp_tac o BETA_RULE) >>
  asm_simp_tac bool_ss [] >> disch_then (qx_choose_then `WK'` strip_assume_tac) >>
  qexists_tac `WK'` >> conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> strip_tac >> qpat_x_assum `P ==> !i u w. _` MATCH_MP_TAC >>
  qunabbrev_tac `P` >> qexistsl_tac [`env`,`rt`] >> rpt conj_tac >> simp[] >> first_assum ACCEPT_TAC
QED

val array_elem_copy_action = ``\loc_binding.
  case loc_binding of
    SOME (MemLoc off _) =>
      (case staged of
         NONE => compile_iter_elem_copy cenv elem_ptr (Lit (n2w off))
                   stride loc (is_slot_addressed loc) fty elem_ty
       | SOME p => do compile_iter_elem_copy cenv elem_ptr p stride loc
                       (is_slot_addressed loc) elem_ty elem_ty;
                      compile_store_memory cenv p (Lit (n2w off)) fty elem_ty od)
  | SOME (PtrVar ptr_op _) =>
      (case staged of
         NONE => compile_iter_elem_copy cenv elem_ptr ptr_op
                   stride loc (is_slot_addressed loc) fty elem_ty
       | SOME p => do compile_iter_elem_copy cenv elem_ptr p stride loc
                       (is_slot_addressed loc) elem_ty elem_ty;
                      compile_store_memory cenv p ptr_op fty elem_ty od)
  | _ => emit_void INVALID []``

Theorem stmt_eq_step_array_elem_copy:
  acyclic_struct_metadata cenv.ce_struct_fields ==>
  ^(stmt_eq_step ``:unit``) Q P (\WK st. T) (^array_elem_copy_action binding) (\r WK st. T)
Proof
  strip_tac >> namedCases_on `binding` ["","binding_loc"] >> simp[]
  >- MATCH_ACCEPT_TAC (stmt_eq_void `INVALID`) >>
  Cases_on `binding_loc` >> Cases_on `staged` >> simp[comp_ignore_bind_def] >>
  FIRST [MATCH_ACCEPT_TAC (stmt_eq_void `INVALID`),
         stmt_eq_under_metadata stmt_eq_step_iter_elem_copy,
         (stmt_eq_bind_unit ``:unit`` >>
          FIRST [stmt_eq_under_metadata stmt_eq_step_iter_elem_copy,
                 stmt_eq_under_metadata o2WalkExprEqTheory.eq_step_store_memory])]
QED

val stmt_for_body_pre = ``\WK cs.
  acyclic_struct_metadata cenv.ce_struct_fields /\ shape_state cs /\
  loweringShapeProps$cenv_shape_mode_ok (\x. x NOTIN WK) F cs cenv /\
  loop_ctx_shape_ok (InLoop exit_lbl incr_lbl) /\ not_fresh_at cs counter``

Theorem stmt_eq_step_for_body_tail:
  (!cs r cs' Q WK.
     ^(subst [``lctx:loop_ctx`` |-> ``InLoop exit_lbl incr_lbl``]
        (word_kind_stmt_clause ``compile_stmts cenv (InLoop exit_lbl incr_lbl) ty loop_body cs``
                               ``type_stmts env rt loop_body``))) /\
  (P ==> ?env rt. IS_SOME (type_stmts env rt loop_body) /\ ^ret_tie /\ ^env_ok) ==>
  ^(stmt_eq_step ``:unit``) Q P ^stmt_for_body_pre
    (comp_ignore_bind (compile_stmts cenv (InLoop exit_lbl incr_lbl) ty loop_body)
                    (^stmt_loop_tail exit_lbl incr_lbl cond_lbl counter)) (\r WK st. T)
Proof
  strip_tac >> simp_tac (srw_ss()) [comp_ignore_bind_def] >>
  MATCH_MP_TAC (SIMP_RULE (srw_ss()) [comp_ignore_bind_def] (Q.INST [`A` |-> `^stmt_for_body_pre`,
     `post` |-> `\r WK cs. not_fresh_at cs counter`,
     `m` |-> `compile_stmts cenv (InLoop exit_lbl incr_lbl) ty loop_body`,
     `f` |-> `\r. ^stmt_loop_tail exit_lbl incr_lbl cond_lbl counter`,
     `R` |-> `\r WK st. T`]
    (INST_TYPE [Type.alpha |-> ``:unit``, Type.beta |-> ``:unit``] o2WalkExprEqTheory.eq_step_bind))) >>
  reverse conj_tac
  >- MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [comp_ignore_bind_def] stmt_eq_step_loop_tail) >>
  rpt strip_tac >>
  `^frame_pre` by (fs[word_kind_extension_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  first_x_assum (drule_all_then (qx_choose_then `Wout` strip_assume_tac)) >>
  `cs.cs_next_var <= cs'.cs_next_var` by
    (mp_tac (Q.SPECL [`cenv`,`InLoop exit_lbl incr_lbl`,`ty`,`loop_body`,`cs`]
      (cj 2 compile_stmt_ci_mono)) >> simp[ci_mono_def]) >>
  qexists_tac `Wout` >> simp[] >>
  conj_tac >- metis_tac[not_fresh_at_mono] >>
  strip_tac >> first_x_assum (drule_then strip_assume_tac) >>
  qpat_x_assum `!e t. IS_SOME (type_stmts e t _) /\ _ ==> _`
    (qspecl_then [`env`,`rt`] mp_tac) >>
  asm_simp_tac bool_ss [] >>
  (impl_tac >| [conj_tac >> first_assum ACCEPT_TAC, disch_then ACCEPT_TAC])
QED

val array_copy_loop_body_pre = ``\WK cs.
  ^(subst [``cenv:compile_env`` |-> ``body_ce:compile_env``] stmt_for_body_pre) WK cs /\
  acyclic_struct_metadata cenv.ce_struct_fields /\
  loweringShapeProps$cenv_shape_mode_ok (\x. x NOTIN WK) F cs cenv /\
  loweringShapeDefs$plain_operand (\x. x NOTIN WK) cs elem_ptr /\
  (case staged of NONE => T | SOME p => loweringShapeDefs$plain_operand (\x. x NOTIN WK) cs p)``

Triviality stmt_array_copy_shape:
  ^array_copy_loop_body_pre WK a /\ shape_fresh_names (\x. x NOTIN WK) a /\
  ^array_elem_copy_action (FLOOKUP body_ce.ce_vars name) a = ((),b) ==>
  shape_mode_extends (\x. x NOTIN WK) F internal compiler_label a b /\ shape_state b
Proof
  BETA_TAC >> strip_tac >>
  `!dst. loweringShapeDefs$plain_operand (\x. x NOTIN WK) a dst /\
     ^array_elem_copy_action (SOME (PtrVar dst 0)) a = ((),b) ==>
     shape_mode_extends (\x. x NOTIN WK) F internal compiler_label a b /\ shape_state b` by
    (gen_tac >> mp_tac (Q.INST [`src` |-> `elem_ptr`,`sty` |-> `elem_ty`,
      `VP` |-> `\x. x NOTIN WK`,`static` |-> `F`] compile_staged_iter_elem_copy_shape_mode) >>
     PURE_REWRITE_TAC [shape_mode_step_def] >> disch_then (qspecl_then [`a`,`()`,`b`] mp_tac) >> simp[]) >>
  `emit_void INVALID [] a = ((),b) ==>
     shape_mode_extends (\x. x NOTIN WK) F internal compiler_label a b /\ shape_state b` by
    (mp_tac (Q.INST [`VP` |-> `\x. x NOTIN WK`,`static` |-> `F`]
      (Q.SPECL [`internal`,`compiler_label`,`\s:compile_state. T`,`INVALID`,`[]`]
        loweringShapeRulesTheory.shape_step_emit_void_mode)) >>
     simp[shape_mode_stable_def,lowered_inst_mode_ok_def,mk_inst_def,
          unitShapeDefsTheory.raw_opcode_ok_def,unitShapeDefsTheory.inst_shape_ok_def,
          unitShapeDefsTheory.label_positions_ok_def,inst_jump_labels_ok_def,is_param_opcode_def] >>
     PURE_REWRITE_TAC [shape_mode_step_def] >> disch_then (qspecl_then [`a`,`()`,`b`] mp_tac) >> simp[]) >>
  namedCases_on `FLOOKUP body_ce.ce_vars name` ["","loc_binding"] >> fs[] >>
  `loc_shape_ok (\x. x NOTIN WK) a loc_binding` by (fs[cenv_shape_mode_ok_def] >> res_tac) >>
  namedCases_on `loc_binding` ["off sz","slot","slot","imm","dst_addr sz"] >> fs[loc_shape_ok_def]
  >- (qpat_assum `!dst. plain_operand _ _ dst /\ _ ==> _` (qspec_then `Lit (n2w off)` mp_tac) >>
      simp[plain_operand_def,stackPlanTypesTheory.is_label_operand_def]) >>
  qpat_assum `!dst. plain_operand _ _ dst /\ _ ==> _` (qspec_then `dst_addr` mp_tac) >> simp[]
QED

Theorem stmt_eq_step_array_body_tail:
  (!cs r cs' Q WK.
     ^(subst [``lctx:loop_ctx`` |-> ``InLoop exit_lbl incr_lbl``,
              ``cenv:compile_env`` |-> ``body_ce:compile_env``]
       (word_kind_stmt_clause ``compile_stmts cenv (InLoop exit_lbl incr_lbl) ty loop_body cs``
                              ``type_stmts env rt loop_body``))) /\
  (P ==> ?env rt. IS_SOME (type_stmts env rt loop_body) /\ ^ret_tie /\
      ^(subst [``cenv:compile_env`` |-> ``body_ce:compile_env``] env_ok)) ==>
  ^(stmt_eq_step ``:unit``) Q P ^array_copy_loop_body_pre
    (comp_ignore_bind (^array_elem_copy_action (FLOOKUP body_ce.ce_vars name))
      (comp_ignore_bind (compile_stmts body_ce (InLoop exit_lbl incr_lbl) ty loop_body)
        (^stmt_loop_tail exit_lbl incr_lbl cond_lbl counter))) (\r WK st. T)
Proof
  strip_tac >> simp_tac (srw_ss()) [comp_ignore_bind_def] >>
  MATCH_MP_TAC (SIMP_RULE (srw_ss()) [] (Q.INST [`A` |-> `^array_copy_loop_body_pre`,
    `post` |-> `\r. ^(subst [``cenv:compile_env`` |-> ``body_ce:compile_env``] stmt_for_body_pre)`,
    `R` |-> `\r WK st. T`] (INST_TYPE [Type.alpha |-> ``:unit``,Type.beta |-> ``:unit``]
                               o2WalkExprEqTheory.eq_step_bind))) >>
  reverse conj_tac >- (mp_tac (Q.INST [`cenv` |-> `body_ce`] stmt_eq_step_for_body_tail) >>
                      simp[comp_ignore_bind_def] >> disch_then MATCH_MP_TAC >> fs[]) >>
  rpt gen_tac >> strip_tac >> `shape_fresh_names (\x. x NOTIN WK) cs`
    by (fs[shape_fresh_names_def,word_kind_extension_def] >> rpt strip_tac >> res_tac) >>
  drule_all_then (qspec_then `F` strip_assume_tac)
    (SIMP_RULE (srw_ss()) [comp_ignore_bind_def] stmt_array_copy_shape) >>
  mp_tac (Q.INST [`binding` |-> `FLOOKUP body_ce.ce_vars name`] stmt_eq_step_array_elem_copy) >>
  simp[comp_ignore_bind_def] >> disch_then (qspecl_then [`cs`,`cs'`,`WK`] mp_tac) >> simp[] >>
  disch_then (qx_choose_then `WM` strip_assume_tac) >> qexists_tac `WM` >> simp[] >>
  imp_res_tac (SIMP_RULE bool_ss [shape_mode_stable_def] cenv_shape_ok_stable_mode) >>
  MAP_EVERY imp_res_tac [cenv_shape_word_kind_extension,not_fresh_at_mono] >> simp[] >> first_assum ACCEPT_TAC
QED

val stmt_array_prefix = el 6 (snd (strip_comb (snd (dest_imp (concl array_loop_pre_copy_shape)))))

val stmt_array_elem_type = ``case expr_type arr_e of ArrayT et _ => et | _ => fty``

Triviality stmt_array_loop_at_copy:
  compile_stmt cenv lctx ty (For id fty (Array arr_e) bound loop_body) =
  comp_bind ^stmt_array_prefix (\(body_ce,exit_lbl,incr_lbl,cond_lbl,counter,elem_ptr,staged,loc).
    comp_ignore_bind
      (^(subst [``stride:num`` |-> ``elem_size_in_location cenv loc ^stmt_array_elem_type``,
                 ``elem_ty:type`` |-> stmt_array_elem_type] array_elem_copy_action)
        (FLOOKUP body_ce.ce_vars id))
      (comp_ignore_bind (compile_stmts body_ce (InLoop exit_lbl incr_lbl) ty loop_body)
        (^stmt_loop_tail exit_lbl incr_lbl cond_lbl counter)))
Proof
  simp[Once array_loop_split, comp_ignore_bind_def, comp_bind_assoc,
       fragFuelTheory.comp_bind_return, LET_THM]
QED

val stmt_array_entry = ``
  do entry <- fresh_label "iter_entry";
     cond <- fresh_label "iter_cond";
     body <- fresh_label "iter_body";
     incr <- fresh_label "iter_incr";
     exit <- fresh_label "iter_exit";
     emit_inst JMP [Label entry] [];
     new_block entry;
     comp_return (cond,body,incr,exit) od``

val stmt_array_condition = ``
  comp_bind fresh_var (\idx. comp_bind ^array_cond_tail
    (\at_end. comp_return (idx,at_end)))``

Triviality stmt_array_entry_word_kind:
  ^stmt_array_entry a = (labels,b) /\ word_kind_extension Q a WK a WK ==>
  word_kind_extension Q a WK b WK /\ a.cs_next_var <= b.cs_next_var /\
  EVERY (\i. MEM i (state_insts a) \/ i.inst_opcode <> EQ) (state_insts b)
Proof
  strip_tac >>
  `word_kind_keep Q WK (K T) ^stmt_array_entry (K (K T))` by
    (simp[comp_ignore_bind_def] >>
     REPEAT (FIRST [irule word_kind_keep_bind_plain >> conj_tac,
       gen_tac >> BETA_TAC, MATCH_ACCEPT_TAC word_kind_keep_return_plain,
       MATCH_ACCEPT_TAC word_kind_keep_fresh_label, MATCH_ACCEPT_TAC word_kind_keep_new_block,
       MATCH_ACCEPT_TAC word_kind_keep_emit_inst_empty])) >>
  qpat_x_assum `word_kind_keep _ _ _ _ _`
    (drule_all_then strip_assume_tac o SIMP_RULE (srw_ss()) [word_kind_keep_def]) >> asm_simp_tac bool_ss [] >>
  qpat_assum `comp_bind _ _ a = _` (SUBST1_TAC o SYM o REWRITE_RULE [pairTheory.SND] o
    AP_TERM ``SND : (string # string # string # string) # compile_state -> compile_state``) >>
  simp_tac (srw_ss()) [comp_bind_def,comp_ignore_bind_def,comp_return_def,pairTheory.ELIM_UNCURRY,LET_THM] >>
  MATCH_MP_TAC every_state_insts_new_block >>
  MATCH_MP_TAC every_state_insts_emit_inst >> simp[mk_inst_def] >>
  REPEAT (MATCH_MP_TAC every_state_insts_fresh_label) >>
  simp[EVERY_MEM]
QED

Triviality stmt_array_condition_word_kind:
  ^stmt_array_condition a = ((counter,at_end),b) /\ word_kind_extension Q a WK a WK ==>
  ?WM. word_kind_extension Q a WK b WM /\ a.cs_next_var <= b.cs_next_var /\
       counter IN WM /\ ^(subst [``cs:compile_state`` |-> ``a:compile_state``,
         ``cs':compile_state`` |-> ``b:compile_state``,
         ``WK':string -> bool`` |-> ``WM:string -> bool``] eq_clause)
Proof
  Cases_on `fresh_var a` >> rename1 `fresh_var a = (idx,k)` >>
  Cases_on `^array_cond_tail k` >> rename1 `^array_cond_tail k = (op,z)` >>
  simp[comp_bind_def,comp_return_def] >> strip_tac >> gvs[] >>
  mp_tac (SIMP_RULE (srw_ss()) [word_kind_step_def]
    (Q.INST [`P` |-> `T`] word_kind_step_fresh_tracked)) >>
  disch_then (qspecl_then [`a`,`counter`,`k`,`WK`] mp_tac) >> simp[] >>
  disch_then (qx_choose_then `WX` strip_assume_tac) >>
  `word_kind_extension Q k WX k WX` by
    (fs[word_kind_extension_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  mp_tac (SIMP_RULE (srw_ss()) [word_kind_step_def] (Q.INST [`idx` |-> `counter`] word_kind_step_array_cond_tail)) >>
  disch_then (qspecl_then [`k`,`at_end`,`b`,`WX`] mp_tac) >> simp[] >>
  disch_then (qx_choose_then `WM` strip_assume_tac) >>
  qexists_tac `WM` >> simp[] >> conj_tac >- metis_tac[word_kind_extension_trans] >>
  rpt strip_tac >>
  `state_insts k = state_insts a` by gvs[fresh_var_def,state_insts_def,all_blocks_def] >>
  `~MEM i (state_insts k)` by simp[] >>
  drule_all array_condition_new_eq >> simp[]
QED

val stmt_array_finish = ``
  do done_op <-
       (if dyn /\ is_slot_addressed loc /\ stmts_contain_writeable_call cenv.ce_modules loop_body then
          do cur_len <- compile_ptr_load cenv.ce_is_ctor cenv.ce_imm_alloca loc arr_op;
             in_bounds <- emit_op LT [Var idx; cur_len];
             past_end <- emit_op ISZERO [in_bounds];
             emit_op OR [at_end; past_end] od
        else comp_return at_end);
     emit_inst JNZ [done_op; Label exit_lbl; Label body_lbl] [];
     new_block body_lbl;
     idx_offset <- emit_op MUL [Var idx; Lit (n2w stride)];
     total_offset <-
       (if (if dyn then word_scale loc else 0) > 0 then
          emit_op ADD [Lit (n2w (if dyn then word_scale loc else 0)); idx_offset]
        else comp_return idx_offset);
     emit_op ADD [arr_op; total_offset] od``

Triviality stmt_array_emit_output_reserved:
  emit_op opc ops a = (op,b) /\ word_kind_extension Q a WK a WK ==>
  !x. op = Var x ==> x NOTIN WK /\ not_fresh_at b x
Proof
  simp[emitHelperTheory.emit_op_def,emitHelperTheory.emit_inst_def,fresh_id_def,emit_def,
       comp_bind_def,comp_ignore_bind_def,comp_return_def,fresh_var_def] >> strip_tac >> gvs[] >>
  fs[word_kind_extension_def,not_fresh_at_def,ASCIInumbersTheory.toString_inj] >>
  metis_tac[arithmeticTheory.LESS_EQ_REFL]
QED

Triviality stmt_array_finish_word_kind:
  ^stmt_array_finish a = (op,b) /\ word_kind_extension Q a WK a WK ==>
  word_kind_extension Q a WK b WK /\ a.cs_next_var <= b.cs_next_var /\
  (!x. op = Var x ==> x NOTIN WK /\ not_fresh_at b x) /\
  EVERY (\i. MEM i (state_insts a) \/ i.inst_opcode <> EQ) (state_insts b)
Proof
  strip_tac >>
  `!args. word_kind_keep Q WK (K T) (emit_op ADD args)
       (\op st. !x. op = Var x ==> x NOTIN WK /\ not_fresh_at st x)` by
    (simp[word_kind_keep_def] >> rpt gen_tac >> strip_tac >>
     drule_all (SIMP_RULE (srw_ss()) [word_kind_keep_def] word_kind_keep_emit_op) >>
     strip_tac >> simp[] >>
     mp_tac (Q.INST [`a` |-> `cs`,`b` |-> `st`,`op` |-> `op'`,
       `opc` |-> `ADD`,`ops` |-> `args`] stmt_array_emit_output_reserved) >> simp[]) >>
  `word_kind_keep Q WK (K T) ^stmt_array_finish
       (\op st. !x. op = Var x ==> x NOTIN WK /\ not_fresh_at st x)` by
    (let val norm = SIMP_RULE (srw_ss()) [combinTheory.K_DEF]
         val keep = MAP_FIRST (MATCH_ACCEPT_TAC o norm)
           [word_kind_keep_return_plain,word_kind_keep_emit_op,word_kind_keep_compile_ptr_load,
            word_kind_keep_new_block,word_kind_keep_emit_inst_empty]
     in simp[comp_ignore_bind_def,combinTheory.K_DEF] >>
        REPEAT (FIRST [first_assum (MATCH_ACCEPT_TAC o norm), keep,
          irule (norm word_kind_keep_bind_plain) >> conj_tac,
          irule (norm (Q.INST [`R` |-> `\v st. T`] word_kind_keep_bind)) >> conj_tac,
          gen_tac >> BETA_TAC, IF_CASES_TAC])
     end) >>
  qpat_x_assum `word_kind_keep _ _ _ _ _`
    (drule_all_then strip_assume_tac o SIMP_RULE (srw_ss()) [word_kind_keep_def]) >>
  asm_simp_tac bool_ss [] >>
  `EVERY (\j. j.inst_opcode <> EQ) (state_inst_suffix (LENGTH (state_insts a)) b)` by
    (qpat_assum `comp_bind _ _ a = _` (SUBST1_TAC o SYM o REWRITE_RULE [pairTheory.SND] o
       AP_TERM ``SND : operand # compile_state -> compile_state``) >>
     REPEAT (FIRST [irule every_state_insts_bind_suffix,
       irule every_state_insts_ignore_bind_suffix, conj_tac, gen_tac >> BETA_TAC, strip_tac,
       IF_CASES_TAC, simp[opcode_every_emit_op_suffix,opcode_every_emit_inst_suffix,
         every_state_insts_new_block_suffix,outcomes_free_ptr_load_suffix,
         comp_return_def] >> NO_TAC,
       simp[state_inst_suffix_def,rich_listTheory.DROP_LENGTH_NIL] >> NO_TAC])) >>
  `ci_mono a b` by
    (qpat_assum `comp_bind _ _ a = _` (SUBST1_TAC o SYM o REWRITE_RULE [pairTheory.SND] o
       AP_TERM ``SND : operand # compile_state -> compile_state``) >>
     simp_tac std_ss [comp_ignore_bind_def] >>
     REPEAT (FIRST [irule ci_mono_bind >> conj_tac, gen_tac >> BETA_TAC, IF_CASES_TAC,
       simp[ci_mono_emit_op,ci_mono_emit_inst,ci_mono_new_block,ci_mono_compile_ptr_load,
         ci_mono_def,comp_return_def,cs_extends_def] >> NO_TAC])) >>
  fs[ci_mono_def] >> drule state_insts_cs_extends >>
  disch_then (fn th => fs[Once th,state_inst_suffix_def,EVERY_MEM,rich_listTheory.DROP_LENGTH_APPEND]) >>
  metis_tac[]
QED

Triviality stmt_array_prefix_word_kind:
  ^stmt_array_prefix cs =
    ((body_ce,exit_lbl,incr_lbl,cond_lbl,counter,elem_ptr,staged,loc),mid) /\
  acyclic_struct_metadata cenv.ce_struct_fields /\ ^frame_pre /\
  loweringShapeProps$cenv_shape_mode_ok (\x. x NOTIN WK) F cs cenv /\
  shape_state cs ==>
  ?WM. word_kind_extension Q cs WK mid WM /\ cs.cs_next_var <= mid.cs_next_var /\
       ^array_copy_loop_body_pre WM mid /\
       body_ce.ce_struct_fields = cenv.ce_struct_fields /\
       body_ce.ce_func_return_type = cenv.ce_func_return_type /\
       body_ce.ce_func_defaults = cenv.ce_func_defaults /\
       (!env. well_typed_expr env arr_e /\ ^env_ok ==>
        ^(subst [``cs':compile_state`` |-> ``mid:compile_state``,
                 ``WK':string -> bool`` |-> ``WM:string -> bool``] eq_clause))
Proof
  strip_tac >>
  `shape_state mid /\ loop_ctx_shape_ok (InLoop exit_lbl incr_lbl) /\
    loweringShapeProps$cenv_shape_mode_ok (\x. x NOTIN WK) F mid body_ce /\
    loweringShapeProps$cenv_shape_mode_ok (\x. x NOTIN WK) F mid cenv /\
    loweringShapeDefs$plain_operand (\x. x NOTIN WK) mid elem_ptr /\
    (case staged of NONE => T | SOME p => loweringShapeDefs$plain_operand (\x. x NOTIN WK) mid p)` by
    (mp_tac (Q.INST [`VP` |-> `\x. x NOTIN WK`,`static` |-> `F`] array_loop_pre_copy_shape) >>
     `expr_shape_root_mode F = (\e. F)` by simp[FUN_EQ_THM,expr_shape_root_mode_def] >>
     simp[supportedTraverseFalseTheory.supported_exists_false,shape_mode_step_def] >>
     disch_then (qspecl_then [`cs`,`(body_ce,exit_lbl,incr_lbl,cond_lbl,counter,elem_ptr,staged,loc)`,`mid`] mp_tac) >>
     impl_tac >- (simp[shape_fresh_names_def] >> metis_tac[]) >>
     simp[loop_ctx_shape_ok_def,jump_label_ok_def]) >>
  qabbrev_tac `P = ?env. well_typed_expr env arr_e /\ ^env_ok` >>
  Cases_on `compile_expr cenv (expr_type arr_e) arr_e cs` >>
  rename1 `compile_expr cenv (expr_type arr_e) arr_e cs = (arr_vv,after_expr)` >>
  drule_all stmt_word_kind_frame_refl >> strip_tac >>
  mp_tac (Q.INST [`P` |-> `P`,`need` |-> `F`,`e` |-> `arr_e`,
    `ty` |-> `expr_type arr_e`] stmt_eq_step_expr) >> simp_tac std_ss [] >>
  impl_tac >- simp[] >>
  disch_then (qspecl_then [`cs`,`arr_vv`,`after_expr`,`WK`] mp_tac) >> simp[] >>
  disch_then (qx_choose_then `WA` strip_assume_tac) >>
  qpat_x_assum `comp_bind _ _ cs = _` mp_tac >>
  simp_tac (srw_ss()) [comp_bind_assoc] >>
  qpat_assum `compile_expr _ _ _ cs = _` (fn th =>
    simp_tac bool_ss [Once comp_bind_def, th, LET_THM, pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND]) >>
  strip_tac >>
  `shape_state after_expr /\ value_shape_ok (\x. x NOTIN WK) after_expr arr_vv /\
      loweringShapeProps$cenv_shape_mode_ok (\x. x NOTIN WK) F after_expr cenv` by
    (mp_tac (Q.INST [`VP` |-> `\x. x NOTIN WK`,`static` |-> `F`]
       (Q.SPECL [`cenv`,`expr_type arr_e`,`arr_e`,`IS_SOME cenv.ce_return_pc`]
         (cj 1 compile_expr_shape_mode))) >>
     `expr_shape_root_mode F = (\e. F)` by simp[FUN_EQ_THM,expr_shape_root_mode_def] >>
     simp[supportedTraverseFalseTheory.supported_exists_false,shape_mode_step_def] >>
     disch_then (qspecl_then [`cs`,`arr_vv`,`after_expr`] mp_tac) >>
     impl_tac >- (simp[shape_fresh_names_def] >> rpt strip_tac >> res_tac) >>
     strip_tac >> simp[] >>
     imp_res_tac (SIMP_RULE bool_ss [shape_mode_stable_def] cenv_shape_ok_stable_mode) >>
     fs[SF ETA_ss]) >>
  qpat_x_assum `comp_bind _ _ after_expr = _` mp_tac >>
  qmatch_goalsub_abbrev_tac `comp_bind read_length _ after_expr = _` >>
  Cases_on `read_length after_expr` >> rename1 `read_length after_expr = (len_op,after_length)` >>
  `^(stmt_eq_step ``:operand``) Q P (\WK st. T) read_length (\r WK st. T)` by
    (qunabbrev_tac `read_length` >> IF_CASES_TAC >> simp_tac std_ss []
     >- MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] o2WalkExprEqTheory.eq_step_ptr_load_plain) >>
     map_every qx_gen_tac [`a`,`v`,`b`,`tracked`] >>
     simp[comp_return_def] >> strip_tac >> qexists_tac `tracked` >> gvs[] >> metis_tac[]) >>
  `word_kind_extension Q after_expr WA after_expr WA` by
    (fs[word_kind_extension_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `^(stmt_eq_step ``:operand``) Q P (\WK st. T) read_length (\r WK st. T)`
    (qspecl_then [`after_expr`,`len_op`,`after_length`,`WA`] mp_tac o BETA_RULE) >>
  asm_simp_tac (srw_ss()) [] >> disch_then (qx_choose_then `WLen` strip_assume_tac) >>
  asm_simp_tac bool_ss [Once comp_bind_def, LET_THM, pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND] >>
  strip_tac >> suspend "after_length"
QED

Resume stmt_array_prefix_word_kind[after_length]:
  `shape_state after_length /\
      loweringShapeProps$cenv_shape_mode_ok (\x. x NOTIN WK) F after_length cenv` by
    (qpat_assum `read_length after_expr = _` mp_tac >>
     simp_tac bool_ss [Abbr `read_length`] >> IF_CASES_TAC
     >- (mp_tac (Q.INST [`VP` |-> `\x. x NOTIN WK`,`static` |-> `F`]
          (Q.SPECL [`cenv`,`case vv_location arr_vv of NONE => LocMemory | SOME l => l`,
            `vv_operand arr_vv`,`IS_SOME cenv.ce_return_pc`] compile_ptr_load_cenv_shape_mode)) >>
         simp[shape_mode_step_def] >>
         disch_then (qspecl_then [`after_expr`,`len_op`,`after_length`] mp_tac) >>
         simp[] >> disch_then (fn th => strip_tac >> mp_tac th) >>
         simp[shape_fresh_names_def] >> impl_tac
         >- (conj_tac >- (Cases_on `arr_vv` >> fs[value_shape_ok_def,contextTheory.vv_operand_def]) >>
             rpt strip_tac >> metis_tac[not_fresh_at_mono]) >> simp[]) >>
     simp[comp_return_def] >> strip_tac >> gvs[]) >>
  `word_kind_extension Q cs WK after_length WLen` by
    metis_tac[word_kind_extension_trans,arithmeticTheory.LESS_EQ_TRANS] >>
  `loweringShapeProps$cenv_shape_mode_ok (\x. x NOTIN WLen) F after_length cenv` by
    (drule_all cenv_shape_word_kind_extension >> simp[]) >>
  `word_kind_extension Q after_length WLen after_length WLen` by
    (fs[word_kind_extension_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  Cases_on `declare_local cenv id fty after_length` >>
  rename1 `declare_local cenv id fty after_length = (local_ce,allocated)` >>
  drule_all declare_loop_local_word_kind_frame >> strip_tac >>
  qpat_x_assum `comp_bind (declare_local _ _ _) _ after_length = _` mp_tac >>
  asm_simp_tac bool_ss [Once comp_bind_def, LET_THM, pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND] >>
  strip_tac >> suspend "after_declaration"
QED

Triviality stmt_array_alloca_preserves_eq:
  emit_local_alloca ce name a = ((),b) /\
  word_kind_extension Q a WK a WK /\
  loweringShapeProps$cenv_shape_mode_ok (\x. x NOTIN WK) F a ce ==>
  word_kind_extension Q a WK b WK /\ a.cs_next_var <= b.cs_next_var /\
  EVERY (\i. MEM i (state_insts a) \/ i.inst_opcode <> EQ) (state_insts b)
Proof
  strip_tac >>
  mp_tac (SIMP_RULE (srw_ss()) [word_kind_keep_def,combinTheory.K_DEF]
    (Q.INST [`cenv` |-> `ce`,`id` |-> `name`] emit_local_alloca_word_kind_keep)) >>
  disch_then (qspecl_then [`a`,`b`] mp_tac) >> simp[] >> strip_tac >> simp[] >>
  qpat_x_assum `emit_local_alloca _ _ a = _` (SUBST1_TAC o SYM o REWRITE_RULE [pairTheory.SND] o
    AP_TERM ``SND : unit # compile_state -> compile_state``) >>
  simp[emit_local_alloca_def] >> BasicProvers.EVERY_CASE_TAC >> simp[comp_return_def] >>
  FIRST [MATCH_MP_TAC every_state_insts_emit_inst >> simp[EVERY_MEM,mk_inst_def],
         simp[EVERY_MEM]]
QED

Triviality stmt_array_stage_preserves_eq:
  (if needs_stage then do buf <- compile_alloc_buffer bytes; comp_return (SOME buf.buf_operand) od
   else comp_return NONE) a = (staged,b) /\ word_kind_extension Q a WK a WK ==>
  word_kind_extension Q a WK b WK /\ a.cs_next_var <= b.cs_next_var /\
  EVERY (\i. MEM i (state_insts a) \/ i.inst_opcode <> EQ) (state_insts b)
Proof
  Cases_on `needs_stage` >> simp[comp_return_def]
  >- (strip_tac >>
      qpat_x_assum `comp_bind _ _ a = _` (assume_tac o AP_TERM
        ``SND : operand option # compile_state -> compile_state``) >>
      fs[comp_bind_def,comp_return_def,pairTheory.ELIM_UNCURRY] >>
      mp_tac (SIMP_RULE (srw_ss()) [word_kind_keep_def,combinTheory.K_DEF]
        (Q.INST [`sz` |-> `bytes`] word_kind_keep_alloc_buffer)) >>
      disch_then (qspecl_then [`a`,`FST (compile_alloc_buffer bytes a)`,`b`] mp_tac) >>
      impl_tac >- (simp[] >> qpat_assum `SND (compile_alloc_buffer _ a) = b` (SUBST1_TAC o SYM) >>
                   simp[]) >> strip_tac >> simp[] >>
      qpat_x_assum `SND (compile_alloc_buffer _ a) = b` (SUBST1_TAC o SYM) >>
      simp[contextTheory.compile_alloc_buffer_def,comp_bind_def,comp_return_def,pairTheory.ELIM_UNCURRY] >>
      MATCH_MP_TAC every_state_insts_emit_op >> simp[EVERY_MEM,mk_inst_def]) >>
  simp[EVERY_MEM] >> metis_tac[]
QED

Resume stmt_array_prefix_word_kind[after_declaration]:
  qpat_x_assum `comp_ignore_bind _ _ allocated = _` mp_tac >>
  simp_tac std_ss [comp_ignore_bind_def,comp_bind_assoc] >>
  Cases_on `emit_local_alloca local_ce id allocated` >>
  rename1 `emit_local_alloca local_ce id allocated = (u,after_local)` >> Cases_on `u` >>
  `word_kind_extension Q allocated WLen allocated WLen` by
    (fs[word_kind_extension_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  drule_all stmt_array_alloca_preserves_eq >> strip_tac >>
  asm_simp_tac bool_ss [Once comp_bind_def, LET_THM, pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND] >>
  qmatch_goalsub_abbrev_tac `comp_bind stage _ after_local = _` >>
  Cases_on `stage after_local` >> rename1 `stage after_local = (stage_buf,after_stage)` >>
  `word_kind_extension Q after_local WLen after_local WLen` by
    (fs[word_kind_extension_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_assum `Abbrev (stage = _)` (fn th =>
    qpat_assum `stage after_local = _` (assume_tac o REWRITE_RULE [REWRITE_RULE [markerTheory.Abbrev_def] th])) >>
  drule_all stmt_array_stage_preserves_eq >> strip_tac >>
  asm_simp_tac bool_ss [Once comp_bind_def, LET_THM, pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND] >>
  strip_tac >>
  suspend "after_staging"
QED

Resume stmt_array_prefix_word_kind[after_staging]:
  qpat_x_assum `_ after_stage = ((body_ce,exit_lbl,incr_lbl,cond_lbl,counter,elem_ptr,staged,loc),mid)` mp_tac >>
  qmatch_goalsub_abbrev_tac `if arr_dyn then comp_bind (emit_op GT [len_op; Lit (n2w arr_cap)]) _
    else comp_return ()` >>
  Cases_on `^stmt_array_entry after_stage` >>
  rename1 `^stmt_array_entry after_stage = (labels,enter)` >> PairCases_on `labels` >>
  rename1 `^stmt_array_entry after_stage = ((test,iter,advance,leave),enter)` >>
  Cases_on `^(subst [``cond_lbl:string`` |-> ``test:string``, ``dyn:bool`` |-> ``arr_dyn:bool``,
      ``capacity:num`` |-> ``arr_cap:num``] stmt_array_condition) enter` >>
  rename1 `comp_bind fresh_var _ enter = (cond_result,after_cond)` >> PairCases_on `cond_result` >>
  rename1 `_ enter = ((ix,at_end),after_cond)` >>
  qabbrev_tac `arr_loc = case vv_location arr_vv of NONE => LocMemory | SOME l => l` >>
  qabbrev_tac `arr_stride = elem_size_in_location cenv arr_loc ^stmt_array_elem_type` >>
  strip_tac >>
  qabbrev_tac `addr_tail = ^(subst [``idx:string`` |-> ``ix:string``, ``dyn:bool`` |-> ``arr_dyn:bool``,
      ``arr_op:operand`` |-> ``vv_operand arr_vv``,
      ``stride:num`` |-> ``arr_stride:num``, ``loc:data_location`` |-> ``arr_loc:data_location``,
      ``exit_lbl:string`` |-> ``leave:string``, ``body_lbl:string`` |-> ``iter:string``]
      stmt_array_finish)` >>
  Cases_on `addr_tail after_cond` >> rename1 `addr_tail after_cond = (loop_addr:operand,addr_end:compile_state)` >>
  `comp_bind ^stmt_array_entry (\(test,iter,advance,leave).
     comp_bind ^(subst [``cond_lbl:string`` |-> ``test:string``,
       ``dyn:bool`` |-> ``arr_dyn:bool``, ``capacity:num`` |-> ``arr_cap:num``] stmt_array_condition)
       (\(ix,at_end). comp_bind ^(subst [``idx:string`` |-> ``ix:string``,
         ``dyn:bool`` |-> ``arr_dyn:bool``, ``arr_op:operand`` |-> ``vv_operand arr_vv``,
         ``stride:num`` |-> ``arr_stride:num``, ``loc:data_location`` |-> ``arr_loc:data_location``,
         ``exit_lbl:string`` |-> ``leave:string``, ``body_lbl:string`` |-> ``iter:string``]
         stmt_array_finish) (\addr. comp_return (local_ce,leave,advance,test,ix,addr,stage_buf,arr_loc))))
       after_stage = ((body_ce,exit_lbl,incr_lbl,cond_lbl,counter,elem_ptr,staged,loc),mid)` by
    (qunabbrev_tac `arr_stride` >> qunabbrev_tac `arr_loc` >>
     simp[comp_bind_assoc,comp_ignore_bind_def,fragFuelTheory.comp_bind_return]) >>
  pop_assum mp_tac >>
  MAP_EVERY (fn pat => qpat_assum pat (fn th =>
     simp_tac bool_ss [Once comp_bind_def,th,LET_THM,pairTheory.UNCURRY,pairTheory.FST,pairTheory.SND]))
    [`_ after_stage = ((test,iter,advance,leave),enter)`, `_ enter = ((ix,at_end),after_cond)`] >>
  qpat_assum `Abbrev (addr_tail = _)` (SUBST1_TAC o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  asm_simp_tac bool_ss [Once comp_bind_def,comp_return_def,LET_THM,pairTheory.UNCURRY,
                       pairTheory.FST,pairTheory.SND] >>
  strip_tac >>
  `word_kind_extension Q after_stage WLen after_stage WLen` by
    (fs[word_kind_extension_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  drule_all stmt_array_entry_word_kind >> strip_tac >>
  `word_kind_extension Q enter WLen enter WLen` by
    (fs[word_kind_extension_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  drule_all stmt_array_condition_word_kind >>
  disch_then (qx_choose_then `WM` strip_assume_tac) >>
  `word_kind_extension Q after_cond WM after_cond WM` by
    (fs[word_kind_extension_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_assum `Abbrev (addr_tail = _)` (fn th => qpat_assum `addr_tail after_cond = _`
    (assume_tac o REWRITE_RULE [REWRITE_RULE [markerTheory.Abbrev_def] th])) >>
  drule_all stmt_array_finish_word_kind >> strip_tac >>
  `!x. stage_buf = SOME (Var x) ==> x NOTIN WLen /\ not_fresh_at after_stage x` by
    (qx_gen_tac `buf_name` >> strip_tac >>
     qpat_assum `(if _ then _ else _) after_local = (stage_buf,after_stage)` mp_tac >>
     simp_tac std_ss [contextTheory.compile_alloc_buffer_def] >>
     IF_CASES_TAC >> simp[comp_return_def,comp_bind_def] >>
     qmatch_goalsub_abbrev_tac `emit_op ALLOCA alloc_ops after_local` >>
     Cases_on `emit_op ALLOCA alloc_ops after_local` >>
     rename1 `emit_op ALLOCA alloc_ops after_local = (alloc_ptr,alloc_state)` >>
     simp[] >> strip_tac >>
     mp_tac (Q.INST [`Q` |-> `Q`,`a` |-> `after_local`,`b` |-> `alloc_state`,
       `opc` |-> `ALLOCA`,`ops` |-> `alloc_ops`,`op` |-> `alloc_ptr`,`WK` |-> `WLen`]
       stmt_array_emit_output_reserved) >> simp[]) >>
  qpat_x_assum `((local_ce,leave,advance,test,ix,loop_addr,stage_buf,arr_loc),addr_end) = _`
    (MAP_EVERY SUBST_ALL_TAC o CONJUNCTS o REWRITE_RULE [pairTheory.PAIR_EQ]) >>
  let fun trans st names =
    MATCH_MP_TAC (Q.INST [`b` |-> st,`WB` |-> names] word_kind_extension_trans) >> simp[] >> decide_tac
  in
    `word_kind_extension Q enter WLen mid WM` by trans `after_cond` `WM` >>
    `word_kind_extension Q after_stage WLen mid WM` by trans `enter` `WLen` >>
    `word_kind_extension Q after_local WLen mid WM` by trans `after_stage` `WLen` >>
    `word_kind_extension Q allocated WLen mid WM` by trans `after_local` `WLen` >>
    `word_kind_extension Q after_length WLen mid WM` by trans `allocated` `WLen` >>
    `word_kind_extension Q cs WK mid WM` by trans `after_length` `WLen`
  end >>
  `loweringShapeProps$cenv_shape_mode_ok (\x. x NOTIN WM) F mid body_ce` by
    (MATCH_MP_TAC (Q.INST [`WK` |-> `WLen`,`a` |-> `allocated`,`Q` |-> `Q`,
       `VP` |-> `\x. x NOTIN WK`] cenv_shape_word_kind_extension) >> simp[]) >>
  `loweringShapeProps$cenv_shape_mode_ok (\x. x NOTIN WM) F mid cenv` by
    (MATCH_MP_TAC (Q.INST [`WK` |-> `WK`,`a` |-> `cs`,`Q` |-> `Q`,
       `VP` |-> `\x. x NOTIN WK`] cenv_shape_word_kind_extension) >> simp[]) >>
  `!x. staged = SOME (Var x) ==> x NOTIN WM /\ not_fresh_at mid x` by
    (qx_gen_tac `x` >> strip_tac >> MATCH_MP_TAC (Q.INST [`Q` |-> `Q`,`cs` |-> `after_stage`,
       `WK` |-> `WLen`] word_kind_extension_reserved) >> simp[] >> decide_tac) >>
  `not_fresh_at mid counter` by
    (qpat_assum `word_kind_extension Q cs WK mid WM` (mp_tac o REWRITE_RULE [word_kind_extension_def]) >>
     simp[]) >>
  qexists_tac `WM` >> simp[] >> conj_tac
  >- (simp[plain_operand_def] >> Cases_on `staged` >> gvs[plain_operand_def] >> metis_tac[]) >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `P` by (simp_tac bool_ss [Abbr `P`] >> qexists_tac `env` >>
          rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `WA SUBSET WM /\ WLen SUBSET WM` by
    (fs[word_kind_extension_def] >> metis_tac[SUBSET_TRANS]) >>
  MAP_EVERY (fn pat => qpat_assum pat mp_tac)
    [`P ==> !i u w. MEM i (state_insts after_expr) /\ _ ==> _`,
     `P ==> !i u w. MEM i (state_insts after_length) /\ _ ==> _`,
     `!i u w. MEM i (state_insts after_cond) /\ _ ==> _`,
     `state_insts allocated = state_insts after_length`, `EVERY _ (state_insts after_local)`,
     `EVERY _ (state_insts after_stage)`, `EVERY _ (state_insts enter)`,
     `EVERY _ (state_insts mid)`, `P`, `WA SUBSET WM`, `WLen SUBSET WM`] >>
  POP_ASSUM_LIST (K ALL_TAC) >> simp[EVERY_MEM,SUBSET_DEF] >> metis_tac[]
QED

Finalise stmt_array_prefix_word_kind[local]

Resume compile_stmt_word_kind_eq[array]:
  markerLib.RESUME_TAC >> simp_tac std_ss [stmt_array_loop_at_copy] >>
  rpt strip_tac >> rename1 `comp_bind _ _ cs = (r,cs')` >>
  rename1 `IS_SOME (type_stmt _ _ (For name fty (Array arr_e) bound loop_body))` >>
  qabbrev_tac ` P = ?env rt. IS_SOME (type_stmt env rt (For name fty (Array arr_e) bound loop_body)) /\
    ^ret_tie /\ ^env_ok ` >>
  `P ==> ?env. well_typed_expr env arr_e /\ ^env_ok` by
    (simp_tac bool_ss [Abbr `P`] >>
     disch_then (qx_choose_then `env` (qx_choose_then `rt` strip_assume_tac)) >>
     qpat_x_assum `IS_SOME (type_stmt _ _ _)` (strip_assume_tac o REWRITE_RULE [optionTheory.IS_SOME_EXISTS]) >>
     drule bodyFullForFactsTheory.type_stmt_for_projection >> simp[well_typed_iterator_def] >>
     strip_tac >> qexists_tac `env` >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `comp_bind _ _ cs = (r,cs')` mp_tac >>
  Cases_on `^(subst [``id:string`` |-> ``name:string``] stmt_array_prefix) cs` >>
  rename1 `^(subst [``id:string`` |-> ``name:string``] stmt_array_prefix) cs = (packet,mid)` >>
  PairCases_on `packet` >>
  rename1 `^(subst [``id:string`` |-> ``name:string``] stmt_array_prefix) cs =
    ((copy_ce,exit_lbl,incr_lbl,cond_lbl,counter,elem_ptr,copy_buf,loc),mid)` >>
  asm_simp_tac bool_ss [Once comp_bind_def, LET_THM, pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND] >>
  strip_tac >>
  mp_tac (Q.INST [`id` |-> `name`,`body_ce` |-> `copy_ce`,`staged` |-> `copy_buf`]
    stmt_array_prefix_word_kind) >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `WM` (MAP_EVERY assume_tac o CONJUNCTS)) >>
  `P ==> ?env rt. IS_SOME (type_stmts env rt loop_body) /\ ^ret_tie /\
    ^(subst [``cenv:compile_env`` |-> ``copy_ce:compile_env``] env_ok)` by
    (simp_tac bool_ss [Abbr `P`] >>
     disch_then (qx_choose_then `env` (qx_choose_then `rt` (MAP_EVERY assume_tac o CONJUNCTS))) >>
     qpat_x_assum `IS_SOME (type_stmt _ _ _)` (strip_assume_tac o REWRITE_RULE [optionTheory.IS_SOME_EXISTS]) >>
     drule bodyFullForFactsTheory.type_stmt_for_projection >> strip_tac >>
     drule assignable_type_well_formed >> strip_tac >>
     qexistsl_tac [`extend_local env name fty F`,`rt`] >>
     conj_tac >- first_assum ACCEPT_TAC >>
     asm_simp_tac (srw_ss()) [extend_local_def,FLOOKUP_UPDATE] >>
     conj_tac >- (rpt gen_tac >> IF_CASES_TAC >> simp[] >> metis_tac[]) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `word_kind_extension Q mid WM mid WM` by
    (fs[word_kind_extension_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [`body_ce` |-> `copy_ce`,`staged` |-> `copy_buf`,
    `stride` |-> `elem_size_in_location cenv loc ^stmt_array_elem_type`,
    `elem_ty` |-> `^stmt_array_elem_type`] stmt_eq_step_array_body_tail) >>
  impl_tac
  >- (conj_tac
      >- (qpat_assum `!cenv exit_lbl incr_lbl cs r cs' Q WK. _`
           (qspecl_then [`copy_ce`,`exit_lbl`,`incr_lbl`] ACCEPT_TAC)) >>
      first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`mid`,`r`,`cs'`,`WM`] mp_tac o BETA_RULE) >>
  asm_simp_tac bool_ss [] >> impl_tac
  >- (qpat_assum `(\WK cs. _) WM mid` (mp_tac o BETA_RULE) >> simp[]) >>
  disch_then (qx_choose_then `Wout` (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qexists_tac `Wout` >> conj_tac
  >- (MATCH_MP_TAC (Q.INST [`b` |-> `mid`,`WB` |-> `WM`] word_kind_extension_trans) >> simp[]) >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `P` by (simp_tac bool_ss [Abbr `P`] >> qexistsl_tac [`env`,`rt`] >>
          rpt conj_tac >> first_assum ACCEPT_TAC) >>
  rpt strip_tac >> Cases_on `MEM i (state_insts mid)`
  >- (`WM SUBSET Wout` by fs[word_kind_extension_def] >>
      qpat_assum `P ==> ?env. well_typed_expr env arr_e /\ _`
        (drule_then (qx_choose_then `arr_env` (fn th =>
          qpat_assum `!env. well_typed_expr env arr_e /\ _ ==> _`
            (qspec_then `arr_env` (assume_tac o C MATCH_MP th))))) >>
      qpat_assum `!i u w. MEM i (state_insts mid) /\ _ ==> _`
        (qspecl_then [`i`,`u`,`w`] mp_tac) >> simp[] >>
      qpat_assum `WM SUBSET Wout` (mp_tac o REWRITE_RULE [SUBSET_DEF]) >>
      POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >>
  qpat_assum `P ==> !i u w. MEM i (state_insts cs') /\ _ ==> _`
    (drule_then (qspecl_then [`i`,`u`,`w`] mp_tac)) >> simp[]
QED

val stmt_range_entry = ``
  do emit_local_alloca local_ce name;
     entry_lbl <- fresh_label "for_entry";
     cond_lbl <- fresh_label "for_cond";
     body_lbl <- fresh_label "for_body";
     incr_lbl <- fresh_label "for_incr";
     exit_lbl <- fresh_label "for_exit";
     emit_inst JMP [Label entry_lbl] [];
     new_block entry_lbl;
     comp_return (exit_lbl,incr_lbl,cond_lbl,body_lbl) od``

Triviality stmt_range_entry_word_kind:
  ^stmt_range_entry a = (labels,b) /\ word_kind_extension Q a WK a WK /\
  (!p n. FLOOKUP local_ce.ce_vars name = SOME (PtrVar (Var p) n) ==>
         p NOTIN WK /\ not_fresh_at a p) ==>
  word_kind_extension Q a WK b WK /\ a.cs_next_var <= b.cs_next_var /\
  EVERY (\i. MEM i (state_insts a) \/ i.inst_opcode <> EQ) (state_insts b)
Proof
  strip_tac >>
  qabbrev_tac `reserved = \st. !p n.
    FLOOKUP local_ce.ce_vars name = SOME (PtrVar (Var p) n) ==>
    p NOTIN WK /\ not_fresh_at st p` >>
  `word_kind_keep Q WK reserved (emit_local_alloca local_ce name) (K (K T))` by
    (simp[Abbr `reserved`, emit_local_alloca_def, word_kind_keep_def] >>
     rpt gen_tac >> BasicProvers.EVERY_CASE_TAC >> simp[comp_return_def] >>
     metis_tac[SIMP_RULE (srw_ss()) [word_kind_keep_def, combinTheory.K_DEF]
         (GEN_ALL word_kind_keep_reserved)]) >>
  `word_kind_keep Q WK reserved ^stmt_range_entry (K (K T))` by
    (simp[comp_ignore_bind_def] >> irule word_kind_keep_bind >>
     qexists_tac `K (K T)` >> simp[] >>
     REPEAT (FIRST [irule word_kind_keep_bind_plain >> conj_tac,
       gen_tac >> BETA_TAC, MATCH_ACCEPT_TAC word_kind_keep_return_plain,
       MATCH_ACCEPT_TAC word_kind_keep_fresh_label, MATCH_ACCEPT_TAC word_kind_keep_new_block,
       MATCH_ACCEPT_TAC word_kind_keep_emit_inst_empty])) >>
  fs[word_kind_keep_def, combinTheory.K_DEF] >>
  qpat_x_assum `!cs v cs'. _ ==> _`
    (qspecl_then [`a`,`labels`,`b`] mp_tac) >> simp[Abbr `reserved`] >>
  strip_tac >>
  qpat_x_assum `comp_ignore_bind _ _ a = _`
    (assume_tac o AP_TERM ``SND : (string # string # string # string) # compile_state -> compile_state``) >>
  pop_assum (SUBST1_TAC o SYM o SIMP_RULE (srw_ss()) []) >>
  simp[comp_ignore_bind_def, comp_bind_def, comp_return_def, pairTheory.UNCURRY_DEF] >>
  CONV_TAC (DEPTH_CONV pairLib.GEN_BETA_CONV) >> simp[] >>
  MATCH_MP_TAC every_state_insts_new_block >>
  MATCH_MP_TAC every_state_insts_emit_inst >> simp[mk_inst_def] >>
  REPEAT (MATCH_MP_TAC every_state_insts_fresh_label) >>
  simp[emit_local_alloca_def] >> BasicProvers.EVERY_CASE_TAC >> simp[comp_return_def] >>
  FIRST [simp[EVERY_MEM] >> NO_TAC,
         MATCH_MP_TAC every_state_insts_emit_inst >> simp[mk_inst_def,EVERY_MEM]]
QED

Triviality stmt_range_declared_reserve:
  declare_local cenv name fty a = (local_ce,b) /\
  loweringShapeProps$cenv_shape_mode_ok (\x. x NOTIN WK) F cs cenv /\
  word_kind_extension Q cs WK a WB /\ cs.cs_next_var <= a.cs_next_var ==>
  !p n. FLOOKUP local_ce.ce_vars name = SOME (PtrVar (Var p) n) ==>
        p NOTIN WB /\ not_fresh_at b p
Proof
  strip_tac >> Cases_on `cenv.ce_alloca_locals` >>
  gvs[declare_local_def, comp_bind_def, comp_return_def, fresh_var_def,
      FLOOKUP_UPDATE, word_kind_extension_def, not_fresh_at_def]
  >- metis_tac[arithmeticTheory.LESS_EQ_REFL] >>
  fs[cenv_shape_mode_ok_def] >>
  qpat_x_assum `!n loc. FLOOKUP cenv.ce_vars n = SOME loc ==> _`
    (qspec_then `name` mp_tac) >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  first_x_assum (drule_then mp_tac) >> simp[loc_shape_ok_def, plain_operand_def, not_fresh_at_def] >>
  rpt strip_tac >> qpat_x_assum `!u. u IN WB /\ _ ==> _` (qspec_then `p` mp_tac) >>
  simp[] >> rpt strip_tac >> disj1_tac >> strip_tac >> res_tac
QED

val stmt_range_post_condition = ``\done_op exit_lbl (incr_lbl:string) (cond_lbl:string) body_lbl counter.
  do emit_inst JNZ [done_op; Label exit_lbl; Label body_lbl] [];
     new_block body_lbl;
     (case FLOOKUP local_ce.ce_vars name of
        SOME (MemLoc offset _) => emit_void MSTORE [Lit (n2w offset); Var counter]
      | SOME (PtrVar ptr_op _) => emit_void MSTORE [ptr_op; Var counter]
      | _ => emit_void INVALID []);
     comp_return (local_ce,exit_lbl,incr_lbl,cond_lbl,counter) od``

Triviality stmt_range_post_condition_word_kind:
  ^stmt_range_post_condition done_op exit_lbl incr_lbl cond_lbl body_lbl counter a = (r,b) /\
  word_kind_extension Q a WK a WK ==>
  word_kind_extension Q a WK b WK /\ a.cs_next_var <= b.cs_next_var /\
  EVERY (\i. MEM i (state_insts a) \/ i.inst_opcode <> EQ) (state_insts b)
Proof
  strip_tac >>
  `word_kind_keep Q WK (K T)
      (^stmt_range_post_condition done_op exit_lbl incr_lbl cond_lbl body_lbl counter) (K (K T))` by
    (simp[comp_ignore_bind_def] >> rpt (irule word_kind_keep_bind_plain >>
      simp[word_kind_keep_emit_inst_empty,word_kind_keep_new_block,word_kind_keep_return_plain]) >>
     BasicProvers.EVERY_CASE_TAC >> simp[word_kind_keep_emit_void]) >>
  fs[word_kind_keep_def, combinTheory.K_DEF] >>
  qpat_x_assum `!cs v cs'. _ ==> _` (qspecl_then [`a`,`r`,`b`] mp_tac) >> simp[] >>
  strip_tac >> qpat_x_assum `comp_ignore_bind _ _ a = _` (assume_tac o AP_TERM ``SND : (compile_env # string # string # string # string) # compile_state -> compile_state``) >>
  pop_assum (SUBST1_TAC o SYM o SIMP_RULE (srw_ss()) []) >>
  simp[comp_ignore_bind_def, comp_bind_def, comp_return_def] >>
  CONV_TAC (DEPTH_CONV pairLib.GEN_BETA_CONV) >> simp[] >>
  BasicProvers.EVERY_CASE_TAC >> MATCH_MP_TAC every_state_insts_emit_void >>
  simp[mk_inst_def] >> MATCH_MP_TAC every_state_insts_new_block >>
  MATCH_MP_TAC every_state_insts_emit_inst >> simp[EVERY_MEM,mk_inst_def]
QED

val stmt_range_eval = [comp_bind_def,comp_ignore_bind_def,comp_return_def,pairTheory.ELIM_UNCURRY]

fun stmt_kind_trans mid tracked =
  MATCH_MP_TAC (Q.INST [`b` |-> mid,`WB` |-> tracked] word_kind_extension_trans) >>
  simp[] >> decide_tac

Resume compile_stmt_word_kind_eq[range_after_declare]:
  qpat_x_assum `_ allocated = ((body_ce,exit_lbl,incr_lbl,cond_lbl,counter),mid)` mp_tac >>
  qmatch_goalsub_abbrev_tac `comp_ignore_bind (emit_inst ASSIGN [start_op] [_])
     (comp_ignore_bind checks _)` >>
  qabbrev_tac `check_bounds = ~(?at bt a b. start_e = Literal at (IntL a) /\ end_e = Literal bt (IntL b))` >>
  `checks = if check_bounds then compile_range_bound_checks start_op end_op rounds bound (is_signed_type fty)
             else comp_return ()` by
    (simp[Abbr `check_bounds`,Abbr `checks`] >> Cases_on `start_e` >> simp[] >>
     Cases_on `end_e` >> simp[] >> BasicProvers.EVERY_CASE_TAC >> gvs[]) >>
  asm_rewrite_tac[] >>
  Cases_on `^stmt_range_entry allocated` >>
  rename1 `^stmt_range_entry allocated = (labels,enter)` >>
  PairCases_on `labels` >>
  rename1 `^stmt_range_entry allocated = ((leave,advance,test,iter),enter)` >>
  Cases_on `(^(subst [``cond_lbl:string`` |-> ``test:string``]
      (range_cond_core ``if check_bounds then compile_range_bound_checks start_op end_op rounds bound (is_signed_type fty)
                        else comp_return ()``))) enter` >>
  rename1 `_ enter = (done_op,after_cond)` >> strip_tac >>
  `^stmt_range_post_condition done_op leave advance test iter (FST (fresh_var enter))
      after_cond = ((body_ce,exit_lbl,incr_lbl,cond_lbl,counter),mid)` by
    (qpat_x_assum `_ allocated = ((body_ce,exit_lbl,incr_lbl,cond_lbl,counter),mid)`
       (mp_tac o SIMP_RULE (srw_ss()) stmt_range_eval) >>
     map_every (fn pat => qpat_assum pat (strip_assume_tac o SIMP_RULE (srw_ss()) stmt_range_eval))
       [`_ allocated = ((leave,advance,test,iter),enter)`, `_ enter = (done_op,after_cond)`] >>
     fs stmt_range_eval >> strip_tac >> gvs[]) >>
  `word_kind_extension Q after_sub WB allocated WB /\ state_insts allocated = state_insts after_sub /\
     local_ce.ce_func_return_type = cenv.ce_func_return_type /\
     local_ce.ce_func_defaults = cenv.ce_func_defaults` by
    (drule_all (SIMP_RULE (srw_ss()) [declare_stmt_local_def]
        (Q.INST [`s` |-> `AnnAssign name fty ARB`] declare_stmt_local_word_kind_frame)) >> simp[]) >>
  `word_kind_extension Q allocated WB allocated WB` by
    (fs[word_kind_extension_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `!p n. FLOOKUP local_ce.ce_vars name = SOME (PtrVar (Var p) n) ==>
     p NOTIN WB /\ not_fresh_at allocated p` by
    (`cs.cs_next_var <= after_sub.cs_next_var` by decide_tac >>
     mp_tac (Q.INST [`a` |-> `after_sub`,`b` |-> `allocated`] stmt_range_declared_reserve) >> simp[]) >>
  drule_all stmt_range_entry_word_kind >> strip_tac >>
  `word_kind_extension Q enter WB enter WB` by
    (fs[word_kind_extension_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [`is_signed` |-> `is_signed_type fty`, `cond_lbl` |-> `test`]
    (SIMP_RULE (srw_ss()) [] stmt_eq_step_range_cond_optional)) >>
  disch_then (qspecl_then [`enter`,`done_op`,`after_cond`,`WB`] mp_tac) >>
  simp[] >> disch_then (qx_choose_then `WC` strip_assume_tac) >>
  `word_kind_extension Q after_cond WC after_cond WC` by
    (fs[word_kind_extension_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  drule_all stmt_range_post_condition_word_kind >> strip_tac >>
  `after_sub.cs_next_var <= allocated.cs_next_var` by
    (Cases_on `cenv.ce_alloca_locals` >>
     gvs[declare_local_def, comp_bind_def, fresh_var_def, comp_return_def]) >>
  `word_kind_extension Q enter WB mid WC` by stmt_kind_trans `after_cond` `WC` >>
  `word_kind_extension Q allocated WB mid WC` by stmt_kind_trans `enter` `WB` >>
  `word_kind_extension Q cs WK allocated WB` by stmt_kind_trans `after_sub` `WB` >>
  `word_kind_extension Q cs WK mid WC` by stmt_kind_trans `allocated` `WB` >>
  `local_ce = body_ce` by
    (qpat_x_assum `_ after_cond = ((body_ce,exit_lbl,incr_lbl,cond_lbl,counter),mid)`
       (mp_tac o AP_TERM ``\p: (compile_env # string # string # string # string) # compile_state. FST (FST p)``) >>
     simp stmt_range_eval) >>
  `loweringShapeProps$cenv_shape_mode_ok (\x. x NOTIN WC) F mid cenv` by
    (MATCH_MP_TAC (Q.INST [`WK` |-> `WK`,`a` |-> `cs`,`Q` |-> `Q`,`VP` |-> `\x. x NOTIN WK`]
       cenv_shape_word_kind_extension) >> simp[]) >>
  `!p n. FLOOKUP body_ce.ce_vars name = SOME (PtrVar (Var p) n) ==> p NOTIN WC` by
    (rpt gen_tac >> strip_tac >>
     `p NOTIN WB /\ not_fresh_at allocated p` by
       (qpat_x_assum `!p n. FLOOKUP local_ce.ce_vars name = SOME (PtrVar (Var p) n) ==> _`
          (qspecl_then [`p`,`n`] mp_tac) >> simp[]) >>
     `allocated.cs_next_var <= mid.cs_next_var` by decide_tac >>
     mp_tac (Q.INST [`cs` |-> `allocated`, `cs'` |-> `mid`, `WK` |-> `WB`,
       `WK'` |-> `WC`, `v` |-> `p`] word_kind_extension_reserved) >> simp[]) >>
  `loweringShapeProps$cenv_shape_mode_ok (\x. x NOTIN WC) F mid body_ce` by
    (MAP_EVERY (fn pat => qpat_assum pat mp_tac)
      [`local_ce = body_ce`, `declare_local cenv name fty after_sub = _`,
       `loweringShapeProps$cenv_shape_mode_ok (\x. x NOTIN WC) F mid cenv`,
       `loweringShapeProps$cenv_shape_mode_ok (\x. x NOTIN WK) F mid body_ce`,
       `!p n. FLOOKUP body_ce.ce_vars name = SOME (PtrVar (Var p) n) ==> p NOTIN WC`] >>
     POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >> Cases_on `cenv.ce_alloca_locals` >>
     gvs[declare_local_def,comp_bind_def,fresh_var_def,comp_return_def,cenv_shape_mode_ok_def,
         EVERY_MEM,FLOOKUP_UPDATE] >> rpt strip_tac >> res_tac >>
     Cases_on `n = name` >> gvs[loc_shape_ok_def,plain_operand_def] >> res_tac) >>
  suspend "range_body_and_suffix"
QED

Resume compile_stmt_word_kind_eq[range_body_and_suffix]:
  qabbrev_tac `typed = ?env rt.
    IS_SOME (type_stmt env rt (For name fty (Range start_e end_e) bound loop_body)) /\
    ^ret_tie /\ ^env_ok` >>
  `typed ==> P /\ ?env rt. IS_SOME (type_stmts env rt loop_body) /\ ^ret_tie /\
    ^(subst [``cenv:compile_env`` |-> ``body_ce:compile_env``] env_ok)` by
    (simp_tac bool_ss [Abbr `typed`] >>
     disch_then (qx_choose_then `env` (qx_choose_then `rt` (MAP_EVERY assume_tac o CONJUNCTS))) >>
     qpat_x_assum `IS_SOME (type_stmt _ _ _)` (strip_assume_tac o REWRITE_RULE [optionTheory.IS_SOME_EXISTS]) >>
     drule bodyFullForFactsTheory.type_stmt_for_projection >> strip_tac >>
     drule assignable_type_well_formed >> strip_tac >> conj_tac
     >- (simp[Abbr `P`] >> qexists_tac `env` >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
     qexistsl_tac [`extend_local env name fty F`,`rt`] >>
     `body_ce.ce_func_return_type = cenv.ce_func_return_type /\
      body_ce.ce_func_defaults = cenv.ce_func_defaults` by
       (qpat_assum `local_ce = body_ce` (ONCE_REWRITE_TAC o single o SYM) >> simp[]) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     asm_simp_tac (srw_ss()) [extend_local_def,FLOOKUP_UPDATE] >>
     conj_tac >- (rpt gen_tac >> IF_CASES_TAC >> simp[] >> metis_tac[]) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `word_kind_extension Q mid WC mid WC` by
    (fs[word_kind_extension_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [`cenv` |-> `body_ce`,`P` |-> `typed`] stmt_eq_step_for_body_tail) >>
  impl_tac
  >- (conj_tac
      >- (qpat_assum `!is_signed cenv exit_lbl incr_lbl. _`
            (qspecl_then [`is_signed_type fty`,`body_ce`,`exit_lbl`,`incr_lbl`] mp_tac) >> simp[]) >>
      strip_tac >> qpat_assum `typed ==> P /\ _` (drule_then (ACCEPT_TAC o CONJUNCT2))) >>
  disch_then (qspecl_then [`mid`,`r`,`cs'`,`WC`] mp_tac o BETA_RULE) >>
  qpat_assum `comp_ignore_bind (compile_stmts _ _ _ _) _ mid = _`
    (assume_tac o SIMP_RULE (srw_ss()) [comp_ignore_bind_def,comp_bind_assoc]) >>
  simp[comp_ignore_bind_def,comp_bind_assoc] >>
  disch_then (qx_choose_then `Wout` strip_assume_tac) >>
  `word_kind_extension Q cs WK cs' Wout` by
    (MATCH_MP_TAC (Q.INST [`b` |-> `mid`,`WB` |-> `WC`,`WC` |-> `Wout`] word_kind_extension_trans) >>
     simp[] >> decide_tac) >>
  `WL SUBSET WB /\ WB SUBSET WC /\ WC SUBSET Wout` by fs[word_kind_extension_def] >>
  qexists_tac `Wout` >> simp[] >> rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `typed` by (simp_tac bool_ss [Abbr `typed`] >> qexistsl_tac [`env`,`rt`] >>
              rpt conj_tac >> first_assum ACCEPT_TAC) >>
  rpt strip_tac >>
  `P` by (qpat_assum `typed ==> P /\ _` (drule_then (ACCEPT_TAC o CONJUNCT1))) >>
  MAP_EVERY (fn pat => qpat_assum pat mp_tac)
    [`typed ==> !i u w. _`,`P ==> !i u w. MEM i (state_insts after_cond) /\ _ ==> _`,
     `P ==> !i u w. MEM i (state_insts after_bounds) /\ _ ==> _`,
     `P ==> !i u w. MEM i (state_insts left) /\ _ ==> _`,
     `EVERY _ (state_insts mid)`,`EVERY _ (state_insts enter)`,`EVERY _ (state_insts after_sub)`,
     `state_insts allocated = state_insts after_sub`,`WL SUBSET WB`,`WB SUBSET WC`,`WC SUBSET Wout`,
     `P:bool`,`typed:bool`,`MEM i (state_insts cs')`,`~MEM i (state_insts cs)`,
     `i.inst_opcode = EQ`,`i.inst_operands = [Var u; Var w]`] >>
  POP_ASSUM_LIST (K ALL_TAC) >> simp[EVERY_MEM,SUBSET_DEF] >> metis_tac[]
QED

val stmt_branch_pre = ``\WK cs.
  shape_state cs /\ loweringShapeProps$cenv_shape_mode_ok (\x. x NOTIN WK) F cs cenv``

Triviality stmt_if_env_unrestricted:
  loweringShapeProps$cenv_shape_mode_ok VP F st cenv ==>
  loweringShapeProps$cenv_shape_mode_ok (K T) F st cenv
Proof
  `!loc. loc_shape_ok VP st loc ==> loc_shape_ok (K T) st loc` by
    (Cases >> simp[loc_shape_ok_def, plain_operand_def] >> metis_tac[]) >>
  Cases_on `cenv.ce_return_pc` >> simp[cenv_shape_mode_ok_def] >>
  rpt strip_tac >> gvs[plain_operand_def] >>
  TRY (Cases_on `x` >> gvs[retpc_operand_def] >> NO_TAC) >>
  metis_tac[]
QED

Triviality stmt_if_body:
  (!cs r cs' Q WK. ^(word_kind_stmt_clause ``compile_stmts cenv lctx ty ss cs`` ``type_stmts env rt ss``)) /\
  (P ==> ?env rt. IS_SOME (type_stmts env rt ss) /\ ^ret_tie /\ ^env_ok) /\
  acyclic_struct_metadata cenv.ce_struct_fields /\ loop_ctx_shape_ok lctx ==>
  ^(stmt_eq_step ``:unit``) Q P ^stmt_branch_pre
    (compile_stmts cenv lctx ty ss) (\r WK cs. ^stmt_branch_pre WK cs)
Proof
  simp_tac bool_ss [] >> strip_tac >> rpt gen_tac >> strip_tac >>
  `^frame_pre` by (fs[word_kind_extension_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `!cs r cs' Q WK. _` (drule_all_then (qx_choose_then `WM` strip_assume_tac)) >>
  mp_tac (Q.INST [`VP` |-> `\x. x NOTIN WK`, `static` |-> `F`]
    (Q.SPECL [`cenv`,`lctx`,`ty`,`ss`] (cj 2 compile_stmt_shape_mode))) >>
  `expr_shape_root_mode F = (\e. F)` by simp[FUN_EQ_THM, expr_shape_root_mode_def] >>
  simp_tac bool_ss [shape_mode_step_def, ASSUME ``expr_shape_root_mode F = (\e. F)``,
    supported_stmt_exists_false, loop_ctx_shape_ok_def] >>
  disch_then (qspecl_then [`cs`,`()`,`cs'`] mp_tac) >>
  impl_tac >- (fs[shape_fresh_names_def, word_kind_extension_def] >> metis_tac[]) >>
  strip_tac >>
  `loweringShapeProps$cenv_shape_mode_ok (\x. x NOTIN WK) F cs' cenv` by
    (mp_tac (Q.INST [`VP` |-> `\x. x NOTIN WK`,`static` |-> `F`]
       (Q.SPEC `cenv` cenv_shape_ok_stable_mode)) >>
     simp[shape_mode_stable_def] >> metis_tac[]) >>
  drule_all cenv_shape_word_kind_extension >> strip_tac >>
  qexists_tac `WM` >> fs[shape_mode_extends_def] >> disch_tac >>
  qpat_x_assum `P ==> _` (drule_then strip_assume_tac) >>
  qpat_x_assum `!env rt. IS_SOME (type_stmts _ _ _) /\ _ ==> _`
    (qspecl_then [`env`,`rt`] mp_tac) >>
  asm_simp_tac bool_ss [] >>
  (impl_tac >| [rpt conj_tac >> first_assum ACCEPT_TAC, disch_then ACCEPT_TAC])
QED

Triviality stmt_if_labels:
  compiler_label (fresh_label_output sfx n) /\
  fresh_label_output "then" n <> fresh_label_output "else" (n+1)
Proof
  simp[compiler_label_def, emitHelperPropsTheory.fresh_label_output_in_future] >>
  strip_tac >> drule emitHelperPropsTheory.fresh_label_output_inj >> simp[]
QED

val stmt_if_bridge = ``\exit_lbl next_lbl.
  do emit_jmp_if_not_terminated exit_lbl; new_block next_lbl od``

Triviality stmt_eq_if_bridge:
  compiler_label exit_lbl /\ compiler_label next_lbl ==>
  ^(stmt_eq_step ``:string``) Q P ^stmt_branch_pre
    (^stmt_if_bridge exit_lbl next_lbl) (\r WK st. ^stmt_branch_pre WK st)
Proof
  simp[comp_ignore_bind_def] >> rpt strip_tac >>
  Cases_on `emit_jmp_if_not_terminated exit_lbl cs` >>
  rename1 `emit_jmp_if_not_terminated exit_lbl cs = (j,mid)` >>
  Cases_on `j` >> fs[comp_bind_def] >>
  qexists_tac `WK` >>
  mp_tac (Q.INST [`VP` |-> `\x. x NOTIN WK`, `static` |-> `F`]
    (Q.SPECL [`F`,`exit_lbl`] emit_jmp_if_not_terminated_shape_mode)) >>
  simp[jump_label_ok_def, shape_mode_step_def] >>
  disch_then (qspecl_then [`cs`,`mid`] mp_tac) >>
  impl_tac >- (fs[shape_fresh_names_def,word_kind_extension_def] >> metis_tac[]) >>
  strip_tac >>
  mp_tac (Q.INST [`VP` |-> `\x. x NOTIN WK`, `static` |-> `F`]
    (Q.SPECL [`F`,`compiler_label`,`\st. loweringShapeProps$cenv_shape_mode_ok (\x. x NOTIN WK) F st cenv`,
              `next_lbl`] loweringShapeRulesTheory.shape_step_new_block_mode)) >>
  simp[cenv_shape_ok_stable_mode,shape_mode_step_def] >>
  disch_then (qspecl_then [`mid`,`r`,`cs'`] mp_tac) >>
  impl_tac
  >- (mp_tac (Q.INST [`VP` |-> `\x. x NOTIN WK`,`static` |-> `F`]
        (Q.SPEC `cenv` cenv_shape_ok_stable_mode)) >>
      fs[shape_mode_stable_def,shape_fresh_names_def,shape_mode_extends_def,
         word_kind_extension_def] >> metis_tac[not_fresh_at_mono]) >>
  strip_tac >>
  simp[] >>
  `word_kind_extension Q cs WK mid WK` by
    (mp_tac (Q.INST [`l` |-> `exit_lbl`] word_kind_keep_jmp_if_live) >>
     simp[word_kind_keep_def] >> disch_then (qspecl_then [`cs`,`mid`] mp_tac) >> simp[]) >>
  `word_kind_extension Q mid WK mid WK` by
    (fs[word_kind_extension_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `word_kind_extension Q mid WK cs' WK` by
    (mp_tac (Q.INST [`lbl` |-> `next_lbl`] word_kind_keep_new_block) >>
     simp[word_kind_keep_def] >> disch_then (qspecl_then [`mid`,`r`,`cs'`] mp_tac) >> simp[]) >>
  `cs.cs_next_var <= mid.cs_next_var /\ mid.cs_next_var <= cs'.cs_next_var` by
    fs[shape_mode_extends_def] >>
  conj_tac >- (irule word_kind_extension_trans >> qexistsl_tac [`WK`,`mid`] >> simp[]) >>
  `cs.cs_next_var <= cs'.cs_next_var` by decide_tac >> simp[] >>
  Cases_on `block_is_terminated cs` >>
  gvs[emitHelperTheory.emit_jmp_if_not_terminated_def, comp_get_def, comp_bind_def,
      comp_return_def, new_block_def, emitHelperTheory.emit_inst_def, fresh_id_def,
      emit_def, state_insts_def, all_blocks_def, MEM_APPEND, MAP_APPEND, FLAT_APPEND, mk_inst_def] >>
  rpt strip_tac >> gvs[]
QED

Triviality stmt_eq_if_open:
  acyclic_struct_metadata cenv.ce_struct_fields /\
  (P ==> ?env. well_typed_expr env e /\ ^env_ok) /\
  ^stmt_branch_pre WK cs /\ word_kind_extension Q cs WK cs WK /\
  lower_value compile_expr cenv (BaseT BoolT) e cs = (test,scope) /\
  entry = scope with cs_next_label := scope.cs_next_label + 3 /\
  yes = fresh_label_output "then" scope.cs_next_label /\
  no = fresh_label_output "else" (scope.cs_next_label + 1) /\
  emit_inst JNZ [test;Label yes;Label no] [] entry = ((),head) /\
  new_block yes head = (old,body_start) ==>
  ?WM. word_kind_extension Q cs WK body_start WM /\ cs.cs_next_var <= body_start.cs_next_var /\
       ^stmt_branch_pre WM body_start /\
       (P ==> !i u w. MEM i (state_insts body_start) /\ ~MEM i (state_insts cs) /\
                     i.inst_opcode = EQ /\ i.inst_operands = [Var u;Var w] ==>
                     u IN WM \/ w IN WM)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  mp_tac (Q.INST [`need` |-> `F`,`ty` |-> `BaseT BoolT`] stmt_eq_step_lower_value) >>
  simp_tac bool_ss [] >> impl_tac >- simp[] >>
  disch_then (qspecl_then [`cs`,`test`,`scope`,`WK`] mp_tac) >>
  simp[] >> disch_then (qx_choose_then `WM` strip_assume_tac) >>
  `shape_mode_extends (K T) F F compiler_label cs scope /\
    shape_state scope /\ loweringShapeDefs$plain_operand (K T) scope test` by
    (mp_tac (Q.INST [`VP` |-> `\x. x NOTIN WK`,`static` |-> `F`]
       (Q.SPECL [`cenv`,`BaseT BoolT`,`e`,`F`] lower_value_shape_mode)) >>
     `expr_shape_root_mode F = (\e. F)` by simp[FUN_EQ_THM, expr_shape_root_mode_def] >>
     simp[supportedTraverseFalseTheory.supported_exists_false,shape_mode_step_def] >>
     disch_then (qspecl_then [`cs`,`test`,`scope`] mp_tac) >>
     impl_tac >- (fs[shape_fresh_names_def,word_kind_extension_def] >> metis_tac[]) >>
     rw[plain_operand_def,shape_mode_extends_def,EVERY_MEM,shape_inst_names_def] >>
     metis_tac[]) >>
  `shape_mode_extends (K T) F F compiler_label scope entry` by
    (irule loweringShapeRulesTheory.shape_extends_same_code_mode >> simp[]) >>
  `shape_state entry /\ loweringShapeDefs$plain_operand (K T) entry test` by
    (conj_tac >- (irule loweringShapeRulesTheory.shape_state_same_code >> qexists_tac `scope` >> simp[]) >>
     gvs[plain_operand_def, not_fresh_at_def,state_insts_def,all_blocks_def]) >>
  `shape_mode_extends (K T) F F compiler_label entry head /\ shape_state head` by
    (mp_tac (Q.INST [`VP` |-> `K T`,`static` |-> `F`]
      (Q.SPECL [`F`,`\st. loweringShapeDefs$plain_operand (K T) st test`,
                `test`,`yes`,`no`] stmt_shape_jnz_mode)) >>
     simp[stmt_if_labels, stmt_shape_stable_plain_mode, shape_mode_step_def] >>
     disch_then (qspecl_then [`entry`,`head`] mp_tac) >> gvs[]) >>
  `shape_mode_extends (K T) F F compiler_label head body_start /\ shape_state body_start` by
    (mp_tac (Q.INST [`VP` |-> `K T`, `static` |-> `F`]
      (Q.SPECL [`F`,`compiler_label`,`\st. T`,`yes`] loweringShapeRulesTheory.shape_step_new_block_mode)) >>
     simp[shape_mode_stable_def, shape_mode_step_def, stmt_if_labels] >>
     disch_then (qspecl_then [`head`,`old`,`body_start`] mp_tac) >> gvs[]) >>
  `state_insts entry = state_insts scope /\ entry.cs_next_var = scope.cs_next_var` by
    simp[state_insts_def, all_blocks_def] >>
  `word_kind_extension Q cs WK entry WM` by
    (fs[word_kind_extension_def,not_fresh_at_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `word_kind_extension Q entry WM entry WM` by
    (fs[word_kind_extension_def,not_fresh_at_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `word_kind_extension Q entry WM head WM` by
    (mp_tac (Q.INST [`opc` |-> `JNZ`,`ops` |-> `[test;Label yes;Label no]`,`WK` |-> `WM`]
        word_kind_keep_emit_inst_empty) >>
     simp[word_kind_keep_def] >> disch_then (qspecl_then [`entry`,`head`] mp_tac) >> gvs[]) >>
  `word_kind_extension Q head WM head WM` by
    (fs[word_kind_extension_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `word_kind_extension Q head WM body_start WM` by
    (mp_tac (Q.INST [`lbl` |-> `yes`,`WK` |-> `WM`] word_kind_keep_new_block) >>
     simp[word_kind_keep_def] >> disch_then (qspecl_then [`head`,`old`,`body_start`] mp_tac) >> gvs[]) >>
  `head.cs_next_var = entry.cs_next_var /\ body_start.cs_next_var = head.cs_next_var` by
    gvs[new_block_def,emitHelperTheory.emit_inst_def,comp_bind_def,fresh_id_def,emit_def] >>
  `word_kind_extension Q cs WK body_start WM` by
    (irule word_kind_extension_trans >> qexistsl_tac [`WM`,`head`] >> simp[] >>
     irule word_kind_extension_trans >> qexistsl_tac [`WM`,`entry`] >> simp[]) >>
  qexists_tac `WM` >> simp[] >>
  conj_tac
  >- (`shape_mode_extends (K T) F F compiler_label cs body_start` by
        (MAP_EVERY (fn pat => qpat_assum pat mp_tac)
           [`shape_mode_extends (K T) F F compiler_label cs scope`,
            `shape_mode_extends (K T) F F compiler_label scope entry`,
            `shape_mode_extends (K T) F F compiler_label entry head`,
            `shape_mode_extends (K T) F F compiler_label head body_start`] >>
         POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[shape_extends_trans_mode]) >>
      `loweringShapeProps$cenv_shape_mode_ok (K T) F body_start cenv` by
        (drule stmt_if_env_unrestricted >> strip_tac >>
         mp_tac (Q.INST [`VP` |-> `K T`,`static` |-> `F`] (Q.SPEC `cenv` cenv_shape_ok_stable_mode)) >>
         simp[shape_mode_stable_def] >> metis_tac[]) >>
      drule_all cenv_shape_word_kind_extension >> simp[]) >>
  rpt strip_tac >>
  `MEM i (state_insts scope)` by
    gvs[new_block_def,emitHelperTheory.emit_inst_def,comp_bind_def,fresh_id_def,
        emit_def,state_insts_def,all_blocks_def,MEM_APPEND,MAP_APPEND,FLAT_APPEND,mk_inst_def] >>
  qpat_x_assum `P ==> !i u w. _` (drule_then (qspecl_then [`i`,`u`,`w`] mp_tac)) >> simp[]
QED

Resume compile_stmt_word_kind_eq[if]:
  markerLib.RESUME_TAC >> rpt strip_tac >>
  rename1 `compile_stmt cenv lctx ty (If e xs ys) cs = (r,cs')` >> Cases_on `r` >>
  drule compile_if_fresh_branches >> strip_tac >>
  rename1 `lower_value compile_expr cenv (BaseT BoolT) e cs = (test,scope)` >>
  rename1 `compile_stmts cenv lctx ty xs ts = ((),tl)` >>
  rename1 `compile_stmts cenv lctx ty ys es = ((),el)` >>
  rename1 `new_block _ te = (oldt,es)` >>
  qabbrev_tac `P = ?env rt. IS_SOME (type_stmt env rt (If e xs ys)) /\ ^ret_tie /\ ^env_ok` >>
  `P ==> ?env rt. well_typed_expr env e /\ IS_SOME (type_stmts env rt xs) /\
                   IS_SOME (type_stmts env rt ys) /\ ^ret_tie /\ ^env_ok` by
    (simp_tac bool_ss [Abbr `P`] >>
     disch_then (qx_choose_then `env` (qx_choose_then `rt` strip_assume_tac)) >>
     qexistsl_tac [`env`,`rt`] >> fs[Once type_stmt_def, AllCaseEqs()] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `P ==> ?env. well_typed_expr env e /\ ^env_ok` by
    (strip_tac >> first_x_assum (drule_then strip_assume_tac) >>
     qexists_tac `env` >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  drule_all stmt_word_kind_frame_refl >> strip_tac >>
  drule_all (SIMP_RULE (srw_ss()) [] stmt_eq_if_open) >>
  disch_then (qx_choose_then `W1` strip_assume_tac) >>
  `word_kind_extension Q ts W1 ts W1` by
    (fs[word_kind_extension_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [`ss` |-> `xs`] stmt_if_body) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
    qpat_assum `P ==> ?env rt. well_typed_expr _ _ /\ _` mp_tac >>
    disch_then (fn th => disch_then (mp_tac o MATCH_MP th)) >>
    disch_then (qx_choose_then `benv` (qx_choose_then `brt` (MAP_EVERY assume_tac o CONJUNCTS))) >>
    qexistsl_tac [`benv`,`brt`] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`ts`,`()`,`tl`,`W1`] mp_tac o BETA_RULE) >>
  simp[] >> disch_then (qx_choose_then `W2` strip_assume_tac) >>
  `word_kind_extension Q tl W2 tl W2` by
    (fs[word_kind_extension_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `emit_jmp_if_not_terminated (fresh_label_output "if_exit" (scope.cs_next_label + 2))
        tl = ((),te)` by
    (fs[emitHelperTheory.emit_jmp_if_not_terminated_def,comp_bind_def,comp_get_def,comp_return_def] >>
     Cases_on `block_is_terminated tl` >> gvs[comp_return_def]) >>
  `compiler_label exit_label /\ compiler_label else_label /\
    emit_jmp_if_not_terminated exit_label tl = ((),te)` by simp[stmt_if_labels] >>
  `new_block (fresh_label_output "else" (scope.cs_next_label + 1)) te = (oldt,es)` by
    metis_tac[] >>
  mp_tac (Q.INST [`exit_lbl` |-> `exit_label`, `next_lbl` |-> `else_label`]
    stmt_eq_if_bridge) >>
  simp[comp_ignore_bind_def, comp_bind_def] >>
  disch_then (qspecl_then [`tl`,`oldt`,`es`,`W2`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> simp[]) >>
  disch_then (qx_choose_then `W3` strip_assume_tac) >>
  `word_kind_extension Q es W3 es W3` by
    (fs[word_kind_extension_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [`ss` |-> `ys`] stmt_if_body) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
    qpat_assum `P ==> ?env rt. well_typed_expr _ _ /\ _` mp_tac >>
    disch_then (fn th => disch_then (mp_tac o MATCH_MP th)) >>
    disch_then (qx_choose_then `benv` (qx_choose_then `brt` (MAP_EVERY assume_tac o CONJUNCTS))) >>
    qexistsl_tac [`benv`,`brt`] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`es`,`()`,`el`,`W3`] mp_tac o BETA_RULE) >>
  simp[] >> disch_then (qx_choose_then `W4` strip_assume_tac) >>
  `word_kind_extension Q el W4 el W4` by
    (fs[word_kind_extension_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `cs'.cs_next_var = el.cs_next_var /\
   state_insts cs' = state_insts el ++
     if block_is_terminated el then [] else [mk_inst el.cs_next_id JMP [Label exit_label] []]` by
    (MAP_EVERY (fn pat => qpat_assum pat mp_tac)
       [`if block_is_terminated el then _ else _`,
        `if ~block_is_terminated tl \/ ~block_is_terminated el then _ else _`] >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     Cases_on `block_is_terminated tl` >> Cases_on `block_is_terminated el` >>
     simp[emitHelperTheory.emit_inst_def,comp_bind_def,fresh_id_def,emit_def,new_block_def] >>
     rpt strip_tac >> gvs[state_insts_def,all_blocks_def,MAP_APPEND,FLAT_APPEND]) >>
  `word_kind_extension Q el W4 cs' W4 /\
    (!i. MEM i (state_insts cs') /\ i.inst_opcode = EQ ==> MEM i (state_insts el))` by
    (MAP_EVERY (fn pat => qpat_assum pat mp_tac)
       [`word_kind_extension Q el W4 el W4`,`cs'.cs_next_var = el.cs_next_var`,
        `state_insts cs' = _`] >> POP_ASSUM_LIST (K ALL_TAC) >>
     Cases_on `block_is_terminated el` >>
     simp[word_kind_extension_def,word_kind_closed_def,not_fresh_at_def,MEM_APPEND,mk_inst_def] >>
     rpt strip_tac >> gvs[] >> metis_tac[]) >>
  `cs.cs_next_var <= tl.cs_next_var /\ cs.cs_next_var <= es.cs_next_var /\
   cs.cs_next_var <= el.cs_next_var` by decide_tac >>
  qexists_tac `W4` >> conj_tac
  >- (irule word_kind_extension_trans >> qexistsl_tac [`W4`,`el`] >> simp[] >>
      irule word_kind_extension_trans >> qexistsl_tac [`W3`,`es`] >> simp[] >>
      irule word_kind_extension_trans >> qexistsl_tac [`W2`,`tl`] >> simp[] >>
      irule word_kind_extension_trans >> qexistsl_tac [`W1`,`ts`] >> simp[]) >>
  rpt strip_tac >>
  `P` by (simp_tac bool_ss [Abbr `P`] >> qexistsl_tac [`env`,`rt`] >>
          rpt conj_tac >> (TRY (first_assum ACCEPT_TAC) >> simp[])) >>
  `W1 SUBSET W2 /\ W2 SUBSET W3 /\ W3 SUBSET W4` by
    (fs[word_kind_extension_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  MAP_EVERY (fn pat => qpat_assum pat mp_tac)
    [`W1 SUBSET W2`,`W2 SUBSET W3`,`W3 SUBSET W4`,`P:bool`,
     `P ==> !i u w. MEM i (state_insts ts) /\ _ ==> _`,
     `P ==> !i u w. MEM i (state_insts tl) /\ _ ==> _`,
     `P ==> !i u w. MEM i (state_insts es) /\ _ ==> _`,
     `P ==> !i u w. MEM i (state_insts el) /\ _ ==> _`,
     `!i. MEM i (state_insts cs') /\ _ ==> _`,`MEM i (state_insts cs')`,
     `~MEM i (state_insts cs)`,`i.inst_opcode = EQ`,`i.inst_operands = [Var u;Var w]`] >>
  POP_ASSUM_LIST (K ALL_TAC) >> simp[SUBSET_DEF] >> metis_tac[]
QED

val stmt_aug_load = ``\loc dst. if loc = LocCode then
  compile_ptr_load cenv.ce_is_ctor cenv.ce_imm_alloca loc dst
  else emit_op (case loc of LocStorage => SLOAD | LocTransient => TLOAD | _ => MLOAD) [dst]``

val stmt_aug_store = ``\loc dst v. if loc = LocCode then
  compile_ptr_store cenv.ce_is_ctor cenv.ce_imm_alloca loc dst v
  else emit_void (case loc of LocStorage => SSTORE | LocTransient => TSTORE | _ => MSTORE) [dst;v]``

val stmt_tracked = ``\op WK (st:compile_state). P ==> word_kind_operand WK op``

val stmt_aug_operands = ``\rhs WK (st:compile_state).
  (P ==> word_kind_operand WK rhs) /\ (P ==> word_kind_operand WK cur)``

fun stmt_aug_bind pre post =
  qmatch_goalsub_abbrev_tac `comp_bind first_part rest_part _ = _` >>
  MATCH_MP_TAC (SIMP_RULE bool_ss []
    (Q.INST [`A` |-> pre,`post` |-> post,`R` |-> `\r WK st. T`,
             `m` |-> `first_part`,`f` |-> `rest_part`]
      (INST_TYPE [Type.alpha |-> ``:operand``, Type.beta |-> ``:unit``] eq_step_bind))) >>
  qunabbrev_tac `first_part` >> qunabbrev_tac `rest_part` >> BETA_TAC >> conj_tac

Triviality stmt_eq_step_augassign_update:
  ^(stmt_eq_step ``:operand``) Q P (\WK st. T)
    (lower_value compile_expr cenv aty e) ^stmt_tracked ==>
  ^(stmt_eq_step ``:unit``) Q P (\WK st. T)
    (do cur <- ^stmt_aug_load loc dst;
        rhs <- lower_value compile_expr cenv aty e;
        v <- compile_binop bop cur rhs aty NONE (if bop = Exp then expr_int_literal e else NONE);
        ^stmt_aug_store loc dst v
     od) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  stmt_aug_bind `\WK st. T` `^stmt_tracked`
  >- (Cases_on `loc` >> simp[word_kind_operand_def] >>
      FIRST [MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [word_kind_operand_def]
               (Q.INST [`needle` |-> `Lit 0w`] eq_step_ptr_load)),
             MATCH_MP_TAC (SIMP_RULE (srw_ss()) [word_kind_operand_def]
               (Q.INST [`A` |-> `\WK st. T`] eq_step_emit_tracked)) >>
             simp[pointerConfinedDefsTheory.is_pointer_preserving_op_def]]) >>
  qx_gen_tac `cur` >> stmt_aug_bind `^stmt_tracked cur` `^stmt_aug_operands`
  >- (MATCH_MP_TAC (SIMP_RULE (srw_ss()) []
        (Q.INST [`A` |-> `\WK st. T`, `H` |-> `\WK. P ==> word_kind_operand WK cur`,
                 `R` |-> `^stmt_tracked`]
          (INST_TYPE [Type.alpha |-> ``:operand``] eq_step_carry))) >>
      simp[] >> metis_tac[word_kind_operand_mono]) >>
  qx_gen_tac `rhs` >> stmt_aug_bind `^stmt_aug_operands rhs` `\r WK st. T`
  >- (mp_tac (Q.INST [`x` |-> `cur`,`y` |-> `rhs`,`op` |-> `bop`,`ty` |-> `aty`,
                      `bl` |-> `NONE`,`el` |-> `if bop = Exp then expr_int_literal e else NONE`]
               eq_step_scalar_binop) >>
      simp_tac bool_ss [] >> disch_then (fn th => rpt strip_tac >> mp_tac (Q.SPECL [`cs`,`v`,`cs'`,`WK`] th)) >>
      simp[] >> metis_tac[]) >>
  gen_tac >> Cases_on `loc` >> simp[contextTheory.compile_ptr_store_def] >>
  stmt_eq_assign_chain [stmt_eq_step_imm_store_word]
QED

Resume compile_stmt_word_kind_eq[augassign]:
  markerLib.RESUME_TAC >> strip_tac >>
  rename1 `compile_stmt cenv lctx ty (AugAssign aty bt bop e) cs = (r,cs')` >>
  qabbrev_tac `P = ?env rt. IS_SOME (type_stmt env rt (AugAssign aty bt bop e)) /\
                           ^ret_tie /\ ^env_ok` >>
  `P ==> is_word_type (expr_type e) /\
         ?env. IS_SOME (type_place_target env bt) /\ well_typed_expr env e /\ ^env_ok` by
    (simp_tac bool_ss [Abbr `P`, optionTheory.IS_SOME_EXISTS] >>
     disch_then (qx_choose_then `env` (qx_choose_then `rt` strip_assume_tac)) >>
     qpat_assum `type_stmt env rt _ = SOME _`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [Once type_stmt_def, AllCaseEqs()]) >>
     `IS_SOME (type_place_target env bt)` by fs[well_typed_target_def] >>
     `?tv. evaluate_type env.type_defs aty = SOME tv` by
       metis_tac[assignable_type_well_formed,well_formed_type_def,optionTheory.IS_SOME_EXISTS] >>
     drule_all stmtSimAugAssignTheory.well_typed_binop_augassign_is_word >>
     strip_tac >> simp[] >> qexists_tac `env` >> rpt conj_tac >>
     FIRST [first_assum ACCEPT_TAC, fs[optionTheory.IS_SOME_EXISTS]]) >>
  `^(stmt_eq_step ``:unit``) Q P (\WK st. T)
     (compile_stmt cenv lctx ty (AugAssign aty bt bop e)) (\r WK st. T)` by
    (simp[Once compile_stmt_def, LET_THM, fragFuelTheory.comp_bind_return] >>
     stmt_eq_bind stmt_target_ptr_ty ``:unit``
     >- (MATCH_MP_TAC (SIMP_RULE (srw_ss()) [] stmt_eq_step_get_target) >>
         simp[] >> strip_tac >> first_x_assum (drule_then strip_assume_tac) >>
         qexists_tac `env` >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
     gen_tac >> BasicProvers.PURE_TOP_CASE_TAC >> simp[]
     >- MATCH_ACCEPT_TAC (stmt_eq_void `INVALID`) >>
     MATCH_MP_TAC (SIMP_RULE (srw_ss()) [] stmt_eq_step_augassign_update) >>
     MATCH_MP_TAC (SIMP_RULE (srw_ss()) [] (Q.INST [`need` |-> `P`] stmt_eq_step_lower_value)) >>
     simp[] >> rpt strip_tac >> first_x_assum (drule_then strip_assume_tac) >>
     TRY (first_assum ACCEPT_TAC) >> qexists_tac `env` >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  drule_all stmt_word_kind_frame_refl >> strip_tac >>
  qpat_x_assum `^(stmt_eq_step ``:unit``) Q P _ (compile_stmt _ _ _ _) _`
    (qspecl_then [`cs`,`r`,`cs'`,`WK`] mp_tac o BETA_RULE) >>
  asm_simp_tac bool_ss [] >> disch_then (qx_choose_then `WK'` strip_assume_tac) >>
  qexists_tac `WK'` >> conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> strip_tac >> qpat_x_assum `P ==> !i u w. _` MATCH_MP_TAC >>
  qunabbrev_tac `P` >> qexistsl_tac [`env`,`rt`] >> rpt conj_tac >> simp[] >> first_assum ACCEPT_TAC
QED

Triviality stmt_eq_step_log_topics:
  !topics. ^(stmt_eq_step ``:operand list``) Q P (\WK st. T)
    (compile_log_saved_topics cenv topics) (\r WK st. T)
Proof
  Induct >> simp[compile_log_saved_topics_def]
  >- stmt_eq_assign_chain [] >> Cases_on `h` >>
  simp[compile_log_saved_topics_def, contextTheory.compile_encode_log_topic_def] >>
  stmt_eq_assign_chain [eq_step_unwrap_plain]
QED

val stmt_eq_close =
  drule_all stmt_word_kind_frame_refl >> strip_tac >>
  qpat_x_assum `^(stmt_eq_step ``:unit``) Q P _ (compile_stmt _ _ _ _) _`
    (qspecl_then [`cs`,`r`,`cs'`,`WK`] mp_tac o BETA_RULE) >>
  asm_simp_tac bool_ss [] >> disch_then (qx_choose_then `WK'` strip_assume_tac) >>
  qexists_tac `WK'` >> conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> strip_tac >> qpat_x_assum `P ==> !i u w. _` MATCH_MP_TAC >>
  qunabbrev_tac `P` >> qexistsl_tac [`env`,`rt`] >> rpt conj_tac >> simp[] >> first_assum ACCEPT_TAC

Resume compile_stmt_word_kind_eq[log]:
  markerLib.RESUME_TAC >> strip_tac >>
  rename1 `compile_stmt cenv lctx ty (Log name args) cs = (r,cs')` >>
  qabbrev_tac `P = ?env rt. IS_SOME (type_stmt env rt (Log name args)) /\ ^ret_tie /\ ^env_ok` >>
  `^(stmt_eq_step ``:unit``) Q P (\WK st. T)
     (compile_stmt cenv lctx ty (Log name args)) (\r WK st. T)` by
    (Cases_on `cenv.ce_event_info (nsid_to_string name)` >>
     simp[Once compile_stmt_def, LET_THM, fragFuelTheory.comp_bind_return] >>
     stmt_eq_assign_chain [cj 1 eq_abi_buffer_atoms] >>
     PairCases_on `x` >> simp[fragFuelTheory.comp_bind_return, LET_THM] >>
     stmt_eq_assign_chain [stmt_eq_step_log_topics, cj 1 eq_abi_buffer_atoms, eq_step_abi_encode_values] >>
     MATCH_MP_TAC (SIMP_RULE (srw_ss()) [] (Q.SPECL [`args`,`MAP (lowered_value_type cenv) args`]
       eq_step_ext_call_args)) >> rpt gen_tac >> strip_tac >>
     MATCH_MP_TAC (SIMP_RULE (srw_ss()) [] (Q.INST [`need` |-> `F`] stmt_eq_step_expr)) >>
     simp_tac bool_ss [Abbr `P`] >> simp[] >>
     disch_then (qx_choose_then `env` (qx_choose_then `rt` strip_assume_tac)) >>
     qpat_assum `IS_SOME (type_stmt env _ _)`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [Once type_stmt_def, AllCaseEqs()]) >>
     qexists_tac `env` >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     Cases_on `FLOOKUP env.event_fields name` >> fs[AllCaseEqs()] >>
     irule exprSimSourceTheory.well_typed_exprs_member >> qexists_tac `args` >> simp[]) >>
  stmt_eq_close
QED

Triviality stmt_eq_step_custom_error:
  acyclic_struct_metadata cenv.ce_struct_fields /\
  (P ==> ?env. well_typed_custom_error env err /\ ^env_ok) ==>
  ^(stmt_eq_step ``:unit``) Q P (\WK st. T) (compile_revert_with_custom_error cenv err) (\r WK st. T)
Proof
  strip_tac >> Cases_on `err` >> rename1 `CustomError name args kwargs` >>
  Cases_on `cenv.ce_error_info (nsid_to_string name)` >>
  simp[compile_revert_with_custom_error_def, LET_THM, fragFuelTheory.comp_bind_return, comp_ignore_bind_def] >>
  stmt_eq_assign_chain [cj 1 eq_abi_buffer_atoms, eq_step_abi_encode_values] >>
  qabbrev_tac `es = custom_error_exprs (CustomError name args kwargs)` >>
  MATCH_MP_TAC (SIMP_RULE (srw_ss()) [] (Q.SPECL [`es`,`MAP (lowered_value_type cenv) es`]
    eq_step_ext_call_args)) >> rpt gen_tac >> strip_tac >>
  MATCH_MP_TAC (SIMP_RULE (srw_ss()) [] (Q.INST [`need` |-> `F`] stmt_eq_step_expr)) >>
  simp[] >> strip_tac >> first_x_assum (drule_then strip_assume_tac) >>
  qexists_tac `env` >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  irule exprSimSourceTheory.well_typed_exprs_member >>
  goal_assum (drule_at Any) >> fs[well_typed_custom_error_def, Abbr `es`]
QED

Resume compile_stmt_word_kind_eq[raise_custom]:
  markerLib.RESUME_TAC >> strip_tac >>
  rename1 `compile_stmt cenv lctx ty (Raise (RaiseCustomError err)) cs = (r,cs')` >>
  qabbrev_tac `P = ?env rt. IS_SOME (type_stmt env rt (Raise (RaiseCustomError err))) /\ ^ret_tie /\ ^env_ok` >>
  `^(stmt_eq_step ``:unit``) Q P (\WK st. T)
     (compile_stmt cenv lctx ty (Raise (RaiseCustomError err))) (\r WK st. T)` by
    (simp[Once compile_stmt_def] >>
     MATCH_MP_TAC (SIMP_RULE (srw_ss()) [] stmt_eq_step_custom_error) >>
     simp[Abbr `P`, Once type_stmt_def, AllCaseEqs()] >>
     disch_then (qx_choose_then `env` strip_assume_tac) >>
     qexists_tac `env` >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  stmt_eq_close
QED

Triviality stmt_eq_step_bytelike:
  ^(stmt_eq_step ``:buffer``) Q P (\WK st. T) (compile_bytelike_literal bs n) (\r WK st. T)
Proof
  simp[] >> stmt_plain_rule (Q.INST [`H` |-> `\WK:string set. T`]
    (INST_TYPE [Type.alpha |-> ``:buffer``] eq_step_keep_eq_free)) >>
  simp[word_kind_keep_bytelike_literal] >>
  gen_tac >> irule (SIMP_RULE (srw_ss()) [] suffix_without_eq) >>
  simp[ci_mono_compile_bytelike_literal] >>
  mp_tac (Q.INST [`P` |-> `\opc. opc <> EQ`,`s` |-> `cs`,
    `prefix_len` |-> `LENGTH (state_insts cs)`] outcomes_free_bytelike_literal) >>
  simp[state_inst_suffix_def,rich_listTheory.DROP_LENGTH_NIL]
QED

Triviality stmt_eq_step_reason_message:
  acyclic_struct_metadata cenv.ce_struct_fields /\
  (P ==> ?env. well_typed_expr env e /\ ^env_ok) ==>
  ^(stmt_eq_step ``:vyper_value``) Q P (\WK st. T) (compile_reason_message cenv e) (\r WK st. T)
Proof
  strip_tac >> Cases_on `?n msg. e = Literal (BaseT (StringT n)) (StringL msg)`
  >- (gvs[compile_reason_message_def] >> stmt_eq_assign_chain [stmt_eq_step_bytelike]) >>
  `compile_reason_message cenv e = compile_expr cenv (expr_type e) e` by
    (Cases_on `e` >> simp[compile_reason_message_def] >>
     rename1 `Literal t l` >> Cases_on `l` >> simp[compile_reason_message_def] >>
     Cases_on `t` >> gvs[compile_reason_message_def] >>
     rename1 `BaseT bt` >> Cases_on `bt` >> gvs[compile_reason_message_def]) >>
  simp[] >> MATCH_MP_TAC (SIMP_RULE (srw_ss()) [] (Q.INST [`need` |-> `F`] stmt_eq_step_expr)) >> simp[]
QED

Triviality stmt_eq_step_reason:
  acyclic_struct_metadata cenv.ce_struct_fields /\
  (P ==> ?env. well_typed_expr env e /\ ^env_ok) ==>
  ^(stmt_eq_step ``:unit``) Q P (\WK st. T)
    (do v <- compile_reason_message cenv e;
        compile_revert_with_reason cenv v (expr_type e) (type_memory_bytes cenv (expr_type e))
     od) (\r WK st. T)
Proof
  simp[] >> strip_tac >> stmt_eq_bind_unit ``:vyper_value``
  >- (MATCH_MP_TAC (SIMP_RULE (srw_ss()) [] stmt_eq_step_reason_message) >> simp[]) >>
  gen_tac >> simp[compile_revert_with_reason_def, LET_THM, comp_ignore_bind_def] >>
  stmt_eq_assign_chain [cj 1 eq_abi_buffer_atoms, eq_step_unwrap_plain]
QED

Resume compile_stmt_word_kind_eq[raise_reason]:
  markerLib.RESUME_TAC >> strip_tac >>
  rename1 `compile_stmt cenv lctx ty (Raise (RaiseReason e)) cs = (r,cs')` >>
  qabbrev_tac `P = ?env rt. IS_SOME (type_stmt env rt (Raise (RaiseReason e))) /\ ^ret_tie /\ ^env_ok` >>
  `^(stmt_eq_step ``:unit``) Q P (\WK st. T)
     (compile_stmt cenv lctx ty (Raise (RaiseReason e))) (\r WK st. T)` by
    (simp[Once compile_stmt_def, LET_THM] >>
     MATCH_MP_TAC (SIMP_RULE (srw_ss()) [] stmt_eq_step_reason) >>
     simp[Abbr `P`, Once type_stmt_def, AllCaseEqs()] >>
     disch_then (qx_choose_then `env` strip_assume_tac) >>
     qexists_tac `env` >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  stmt_eq_close
QED

Triviality stmt_eq_step_local_alloca:
  ^(stmt_eq_step ``:unit``) Q P (\WK cs. cenv_shape_mode_ok (\x. x NOTIN WK) F cs cenv)
    (emit_local_alloca cenv id) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> rpt gen_tac >> Cases_on `r` >> strip_tac >>
  drule_all stmt_array_alloca_preserves_eq >> strip_tac >>
  qexists_tac `WK` >> simp[EVERY_MEM] >> fs[EVERY_MEM] >> metis_tac[]
QED

Resume compile_stmt_word_kind_eq[annassign]:
  markerLib.RESUME_TAC >> strip_tac >>
  rename1 `compile_stmt cenv lctx ty (AnnAssign id aty e) cs = (r,cs')` >>
  qabbrev_tac `P = ?env rt. IS_SOME (type_stmt env rt (AnnAssign id aty e)) /\ ^ret_tie /\ ^env_ok` >>
  `^(stmt_eq_step ``:unit``) Q P (\WK cs. cenv_shape_mode_ok (\x. x NOTIN WK) F cs cenv)
     (compile_stmt cenv lctx ty (AnnAssign id aty e)) (\r WK st. T)` by
    (simp[Once compile_stmt_def, LET_THM, comp_ignore_bind_def, fragFuelTheory.comp_bind_return] >>
     qmatch_goalsub_abbrev_tac `comp_bind first_part rest_part _ = _` >>
     MATCH_MP_TAC (SIMP_RULE bool_ss []
       (Q.INST [`A` |-> `\WK cs. cenv_shape_mode_ok (\x. x NOTIN WK) F cs cenv`,
                `post` |-> `\r WK st. T`, `R` |-> `\r WK st. T`,
                `m` |-> `first_part`, `f` |-> `rest_part`]
         (INST_TYPE [Type.alpha |-> ``:unit``,Type.beta |-> ``:unit``] eq_step_bind))) >>
     qunabbrev_tac `first_part` >> qunabbrev_tac `rest_part` >> BETA_TAC >> conj_tac
     >- (simp[] >> MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] stmt_eq_step_local_alloca)) >>
     gen_tac >> simp[] >> stmt_eq_bind_unit ``:vyper_value``
     >- (MATCH_MP_TAC (SIMP_RULE (srw_ss()) [] (Q.INST [`need` |-> `F`] stmt_eq_step_expr)) >>
         simp[Abbr `P`, Once type_stmt_def, AllCaseEqs()] >>
         disch_then (qx_choose_then `env` strip_assume_tac) >>
         qexists_tac `env` >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
     gen_tac >> Cases_on `has_length_word aty /\ is_empty_value_expr e` >> simp[] >>
     stmt_eq_assign_chain [eq_step_unwrap_plain, MATCH_MP stmt_eq_step_assign_value
       (ASSUME ``acyclic_struct_metadata cenv.ce_struct_fields``)] >>
     BasicProvers.EVERY_CASE_TAC >> simp[] >>
     stmt_eq_assign_chain [MATCH_MP stmt_eq_step_assign_value
       (ASSUME ``acyclic_struct_metadata cenv.ce_struct_fields``)]) >>
  stmt_eq_close
QED

val stmt_assert_action = ``\(failure:compile_state -> unit # compile_state).
  do cond <- lower_value compile_expr cenv (BaseT BoolT) e;
     ok <- fresh_label "assert_ok";
     bad <- fresh_label "assert_fail";
     emit_inst JNZ [cond; Label ok; Label bad] [];
     new_block bad;
     failure;
     new_block ok;
     comp_return ()
  od``

Triviality stmt_eq_step_assert_control:
  acyclic_struct_metadata cenv.ce_struct_fields /\
  (P ==> ?env. well_typed_expr env e /\ ^env_ok) /\
  ^(stmt_eq_step ``:unit``) Q P (\WK st. T) failure (\r WK st. T) ==>
  ^(stmt_eq_step ``:unit``) Q P (\WK st. T) (^stmt_assert_action failure) (\r WK st. T)
Proof
  simp[comp_ignore_bind_def] >> strip_tac >>
  stmt_eq_assign_chain (CONJUNCTS eq_abi_buffer_atoms) >>
  MATCH_MP_TAC (SIMP_RULE (srw_ss()) [] (Q.INST [`need` |-> `F`] stmt_eq_step_lower_value)) >> simp[]
QED

Triviality stmt_eq_step_assert:
  acyclic_struct_metadata cenv.ce_struct_fields /\
  (P ==> ?env rt. IS_SOME (type_stmt env rt (Assert e arm)) /\ ^env_ok) ==>
  ^(stmt_eq_step ``:unit``) Q P (\WK st. T) (compile_stmt cenv lctx ty (Assert e arm)) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  `P ==> ?env. well_typed_expr env e /\ ^env_ok` by
    (strip_tac >> first_x_assum (drule_then strip_assume_tac) >>
     qexists_tac `env` >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     Cases_on `arm` >> fs[Once type_stmt_def, AllCaseEqs()]) >>
  Cases_on `arm` >>
  FIRST [
    qmatch_goalsub_abbrev_tac `Assert e (AssertReason msg)` >>
    mp_tac (Q.INST [`failure` |-> `do v <- compile_reason_message cenv msg;
       compile_revert_with_reason cenv v (expr_type msg) (type_memory_bytes cenv (expr_type msg)) od`]
      stmt_eq_step_assert_control) >> qunabbrev_tac `msg`,
    qmatch_goalsub_abbrev_tac `Assert e (AssertCustomError err)` >>
    mp_tac (Q.INST [`failure` |-> `compile_revert_with_custom_error cenv err`]
      stmt_eq_step_assert_control) >> qunabbrev_tac `err`,
    qmatch_goalsub_abbrev_tac `Assert e AssertBare` >>
    mp_tac (Q.INST [`failure` |-> `compile_empty_revert`] stmt_eq_step_assert_control),
    mp_tac (Q.INST [`failure` |-> `emit_inst INVALID [] []`] stmt_eq_step_assert_control)] >>
  simp[Once compile_stmt_def, fragFuelTheory.comp_bind_return, comp_bind_assoc, comp_ignore_bind_def] >>
  disch_then MATCH_MP_TAC >>
  FIRST [
    MATCH_MP_TAC (SIMP_RULE (srw_ss()) [comp_ignore_bind_def, comp_bind_assoc] stmt_eq_step_reason),
    MATCH_MP_TAC (SIMP_RULE (srw_ss()) [] stmt_eq_step_custom_error),
    simp[compile_empty_revert_def] >> stmt_eq_assign_chain [cj 1 eq_abi_buffer_atoms]] >>
  simp[] >> strip_tac >>
  qpat_assum `P ==> ?env rt. IS_SOME (type_stmt _ _ _) /\ _` (drule_then strip_assume_tac) >>
  qexists_tac `env` >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  fs[Once type_stmt_def, AllCaseEqs()]
QED

val stmt_assert_tac =
  markerLib.RESUME_TAC >> strip_tac >>
  qmatch_asmsub_abbrev_tac `compile_stmt cenv lctx ty (Assert e arm) cs = (r,cs')` >>
  qabbrev_tac `P = ?env rt. IS_SOME (type_stmt env rt (Assert e arm)) /\ ^ret_tie /\ ^env_ok` >>
  `^(stmt_eq_step ``:unit``) Q P (\WK st. T)
     (compile_stmt cenv lctx ty (Assert e arm)) (\r WK st. T)` by
    (simp_tac bool_ss [] >> MATCH_MP_TAC (SIMP_RULE bool_ss [] stmt_eq_step_assert) >>
     simp[Abbr `P`] >> disch_then (qx_choose_then `env` (qx_choose_then `rt` strip_assume_tac)) >>
     qexistsl_tac [`env`,`rt`] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qunabbrev_tac `arm` >> stmt_eq_close

Resume compile_stmt_word_kind_eq[assert_bare]:
  stmt_assert_tac
QED

Resume compile_stmt_word_kind_eq[assert_unreachable]:
  stmt_assert_tac
QED

Resume compile_stmt_word_kind_eq[assert_reason]:
  stmt_assert_tac
QED

Resume compile_stmt_word_kind_eq[assert_custom]:
  stmt_assert_tac
QED

Resume compile_stmt_word_kind_eq[nil]:
  markerLib.RESUME_TAC >> simp[Once compile_stmt_def, comp_return_def] >>
  strip_tac >> qexists_tac `WK` >> gvs[word_kind_extension_def] >>
  metis_tac[]
QED

Resume compile_stmt_word_kind_eq[pass]:
  markerLib.RESUME_TAC >> simp[Once compile_stmt_def, comp_return_def] >>
  strip_tac >> qexists_tac `WK` >> gvs[word_kind_extension_def] >>
  metis_tac[]
QED

Resume compile_stmt_word_kind_eq[expr]:
  markerLib.RESUME_TAC >> strip_tac >>
  rename1 `compile_stmt cenv lctx ty (Expr e) cs = (r,cs')` >>
  qabbrev_tac `P = ?env rt. IS_SOME (type_stmt env rt (Expr e)) /\ ^ret_tie /\ ^env_ok` >>
  `^(stmt_eq_step ``:unit``) Q P (\WK st. T) (compile_stmt cenv lctx ty (Expr e)) (\r WK st. T)` by
    (simp[Once compile_stmt_def,comp_ignore_bind_def] >> stmt_eq_assign_chain [] >>
     MATCH_MP_TAC (SIMP_RULE (srw_ss()) [] (Q.INST [`need` |-> `F`] stmt_eq_step_expr)) >>
     simp[Abbr `P`, Once type_stmt_def, AllCaseEqs()] >>
     disch_then (qx_choose_then `env` strip_assume_tac) >>
     qexists_tac `env` >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  stmt_eq_close
QED

val stmt_non_eq_case =
  markerLib.RESUME_TAC >> strip_tac >>
  qmatch_asmsub_abbrev_tac `operation cs = (r,cs')` >>
  `^(stmt_eq_step ``:unit``) Q T (\WK st. T) operation (\r WK st. T)` by
    (qunabbrev_tac `operation` >>
     simp[Once compile_stmt_def, compile_empty_revert_def, comp_ignore_bind_def] >>
     REWRITE_TAC [emitHelperTheory.emit_inst_def, GSYM emitHelperTheory.emit_void_def] >>
     `(\_:unit. comp_return ()) = comp_return` by simp[FUN_EQ_THM, oneTheory.one] >>
     asm_simp_tac bool_ss [exprSimAccountsTheory.comp_bind_comp_return] >>
     let val atoms = map (Q.INST [`P` |-> `T`])
           (cj 1 eq_abi_buffer_atoms :: map stmt_eq_void [`JMP`, `INVALID`, `REVERT`])
     in stmt_eq_assign_chain atoms >>
        stmt_plain_rule (Q.INST ((`P` |-> `T`) :: stmt_plain)
          (INST_TYPE [Type.alpha |-> ``:buffer``, Type.beta |-> ``:unit``] eq_step_bind_plain)) >>
        conj_tac >> stmt_eq_assign_chain atoms
     end) >>
  drule_all stmt_word_kind_frame_refl >> strip_tac >>
  qpat_x_assum `^(stmt_eq_step ``:unit``) Q T _ operation _`
    (qspecl_then [`cs`,`r`,`cs'`,`WK`] mp_tac o BETA_RULE) >>
  simp[] >> disch_then (qx_choose_then `WK'` strip_assume_tac) >>
  qexists_tac `WK'` >> simp[] >> rpt strip_tac >>
  rename1 `j.inst_operands = [Var x; Var y]` >>
  qpat_assum `!i u w. MEM i (state_insts cs') /\ _ ==> _`
    (qspecl_then [`j`,`x`,`y`] mp_tac) >> simp[]

Resume compile_stmt_word_kind_eq[break]:
  stmt_non_eq_case
QED

Resume compile_stmt_word_kind_eq[continue]:
  stmt_non_eq_case
QED

Resume compile_stmt_word_kind_eq[unsupported]:
  stmt_non_eq_case
QED

Resume compile_stmt_word_kind_eq[raise_bare]:
  stmt_non_eq_case
QED

Resume compile_stmt_word_kind_eq[raise_unreachable]:
  stmt_non_eq_case
QED

Triviality stmt_eq_step_return_unlock:
  ^(stmt_eq_step ``:unit``) Q P (\WK st. T)
    (compile_return_unlock cenv) (\r WK st. T)
Proof
  `?nr nkey ut iv. cenv.ce_nonreentrant = (nr,nkey,ut,iv)`
    by metis_tac[pairTheory.PAIR] >>
  simp[compile_return_unlock_def, LET_THM, contextTheory.compile_nonreentrant_unlock_def] >>
  stmt_eq_assign_chain []
QED

Theorem stmt_return_none_word_kind_eq:
  !cenv lctx ty cs r cs' Q WK.
    ^(word_kind_stmt_clause ``compile_stmt cenv lctx ty (Return NONE) cs``
                            ``type_stmt env rt (Return NONE)``)
Proof
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `P = ?env rt. IS_SOME (type_stmt env rt (Return NONE)) /\
                          ^ret_tie /\ ^env_ok` >>
  `^(stmt_eq_step ``:unit``) Q P (\WK st. T)
    (compile_stmt cenv lctx ty (Return NONE)) (\r WK st. T)` by
    (`?nr nkey ut iv. cenv.ce_nonreentrant = (nr,nkey,ut,iv)`
       by metis_tac[pairTheory.PAIR] >>
     Cases_on `cenv.ce_return_pc` >|
       [ALL_TAC, rename1 `cenv.ce_return_pc = SOME return_loc` >> Cases_on `return_loc`] >>
     Cases_on `cenv.ce_ctor_exit_label` >>
     simp[Once compile_stmt_def, LET_THM, comp_ignore_bind_def,
          contextTheory.compile_nonreentrant_unlock_def] >>
     REWRITE_TAC [emitHelperTheory.emit_inst_def, GSYM emitHelperTheory.emit_void_def] >>
     stmt_eq_assign_chain [stmt_eq_step_return_unlock]) >>
  stmt_eq_close
QED

Triviality stmt_return_some_word_kind_eq:
  !cenv lctx ty e cs r cs' Q WK.
    ^(word_kind_stmt_clause ``compile_stmt cenv lctx ty (Return (SOME e)) cs``
                            ``type_stmt env rt (Return (SOME e))``)
Proof
  cheat
QED

(* Append proof attempt, stopped at the typing premise.
Triviality stmt_eq_step_recheck_target:
  !ancestors. ^(stmt_eq_step ``:unit``) Q P (\WK st. T)
    (compile_recheck_target cenv ancestors) (\r WK st. T)
Proof
  Induct >- simp[exprLoweringTheory.compile_recheck_target_def, stmt_eq_return_unit] >>
  PairCases >> simp[exprLoweringTheory.compile_recheck_target_def, comp_ignore_bind_def] >>
  stmt_eq_assign_chain [eq_step_ptr_load_plain]
QED

Theorem stmt_append_word_kind_eq:
  !cenv lctx ty target e cs r cs' Q WK.
    ^(word_kind_stmt_clause ``compile_stmt cenv lctx ty (Append target e) cs``
                            ``type_stmt env rt (Append target e)``)
Proof
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `P = ?env rt. IS_SOME (type_stmt env rt (Append target e)) /\
                          ^ret_tie /\ ^env_ok` >>
  `P ==> ?env. IS_SOME (type_place_target env target) /\
                well_typed_expr env e /\ ^env_ok` by
    (simp_tac bool_ss [Abbr `P`, optionTheory.IS_SOME_EXISTS] >>
     disch_then (qx_choose_then `env` (qx_choose_then `rt` strip_assume_tac)) >>
     qpat_assum `type_stmt env rt _ = SOME _`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [Once type_stmt_def, AllCaseEqs()]) >>
     qexists_tac `env` >> fs[optionTheory.IS_SOME_EXISTS]) >>
  `^(stmt_eq_step ``:unit``) Q P (\WK st. T)
    (compile_stmt cenv lctx ty (Append target e)) (\r WK st. T)` by
    (simp[Once compile_stmt_def, LET_THM, comp_ignore_bind_def] >>
     stmt_eq_bind ``:(operand # data_location option # place_ty option) #
       (operand # operand # data_location) list`` ``:unit``
     >- (MATCH_MP_TAC (SIMP_RULE (srw_ss()) [] eq_step_target_reference) >>
         qx_gen_tac `arg` >> strip_tac >>
         MATCH_MP_TAC (SIMP_RULE (srw_ss()) [] (Q.INST [`need` |-> `F`] stmt_eq_step_expr)) >>
         simp[] >> disch_tac >>
         qpat_x_assum `P ==> ?env. _` (drule_then strip_assume_tac) >>
         qexists_tac `env` >> simp[] >>
         metis_tac[intcall_args_target_indices_typed]) >>
     PairCases >> simp[LET_THM, comp_ignore_bind_def, fragFuelTheory.comp_bind_return] >>
     stmt_eq_bind ``:vyper_value`` ``:unit``
     >- (MATCH_MP_TAC (SIMP_RULE (srw_ss()) [] (Q.INST [`need` |-> `F`] stmt_eq_step_expr)) >>
         simp[] >> disch_tac >> qpat_x_assum `P ==> ?env. _` (drule_then strip_assume_tac) >>
         qexists_tac `env` >> simp[]) >>
     stmt_eq_assign_chain [eq_step_unwrap_plain, stmt_eq_step_recheck_target,
       cj 1 eq_abi_buffer_atoms,
       MATCH_MP eq_step_store_memory (ASSUME ``acyclic_struct_metadata cenv.ce_struct_fields``),
       MATCH_MP stmt_eq_step_dynarray_append (ASSUME ``acyclic_struct_metadata cenv.ce_struct_fields``)]) >>
  stmt_eq_close
QED
*)
Triviality stmt_append_word_kind_eq:
  !cenv lctx ty target e cs r cs' Q WK.
    ^(word_kind_stmt_clause ``compile_stmt cenv lctx ty (Append target e) cs``
                            ``type_stmt env rt (Append target e)``)
Proof
  cheat
QED

Triviality stmt_extend_word_kind_eq:
  !cenv lctx ty target e cs r cs' Q WK.
    ^(word_kind_stmt_clause ``compile_stmt cenv lctx ty (Extend target e) cs``
                            ``type_stmt env rt (Extend target e)``)
Proof
  cheat
QED

Resume compile_stmt_word_kind_eq[return_none]:
  MATCH_ACCEPT_TAC stmt_return_none_word_kind_eq
QED

Resume compile_stmt_word_kind_eq[return_some]:
  MATCH_ACCEPT_TAC stmt_return_some_word_kind_eq
QED

Resume compile_stmt_word_kind_eq[append]:
  MATCH_ACCEPT_TAC stmt_append_word_kind_eq
QED

Resume compile_stmt_word_kind_eq[extend]:
  MATCH_ACCEPT_TAC stmt_extend_word_kind_eq
QED

Finalise compile_stmt_word_kind_eq

Triviality stmt_guarded_lock_eq:
  !nr nkey ut iv.
    ^(stmt_eq_step ``:unit``) Q P (\WK st. T)
      (if nr then compile_nonreentrant_lock nkey ut iv else comp_return ())
      (\r WK st. T)
Proof
  Cases >> rpt gen_tac >> Cases_on `ut` >>
  simp[contextTheory.compile_nonreentrant_lock_def, comp_ignore_bind_def] >>
  stmt_eq_assign_chain []
QED

val guarded_body_tail = ``\nr nkey ut iv (ret:type option) mid.
  if block_is_terminated mid then comp_return () else
    comp_ignore_bind
      (if nr then compile_nonreentrant_unlock nkey ut iv else comp_return ())
      (case ret of SOME _ => emit_inst INVALID [] [] | NONE => emit_inst STOP [] [])``

Triviality stmt_guarded_tail_eq:
  !nr nkey ut iv ret mid.
    ^(stmt_eq_step ``:unit``) Q P (\WK st. T)
      (^guarded_body_tail nr nkey ut iv ret mid) (\r WK st. T)
Proof
  rpt gen_tac >> Cases_on `block_is_terminated mid` >> simp[stmt_eq_return_unit] >>
  Cases_on `ret` >> Cases_on `nr` >>
  simp[contextTheory.compile_nonreentrant_unlock_def, comp_ignore_bind_def] >>
  REWRITE_TAC [emitHelperTheory.emit_inst_def, GSYM emitHelperTheory.emit_void_def] >>
  stmt_eq_assign_chain []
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
  rpt gen_tac >> strip_tac >>
  rename1 `compile_guarded_body cenv nr nkey ut iv stmts ret cs = (r,cs')` >>
  qabbrev_tac `ty = case ret of SOME t => t | NONE => BaseT BoolT` >>
  Cases_on `(if nr then compile_nonreentrant_lock nkey ut iv else comp_return ()) cs` >>
  rename1 `(if nr then _ else _) cs = (lu,locked)` >>
  Cases_on `compile_stmts cenv NoLoop ty stmts locked` >>
  rename1 `compile_stmts cenv NoLoop ty stmts locked = (bu,mid)` >>
  `(^guarded_body_tail nr nkey ut iv ret mid) mid = (r,cs')` by
    (qpat_x_assum `compile_guarded_body _ _ _ _ _ _ _ _ = _` mp_tac >>
     qunabbrev_tac `ty` >>
     simp[moduleLoweringTheory.compile_guarded_body_def,
          comp_ignore_bind_def, comp_bind_def, comp_get_def]) >>
  drule_all stmt_word_kind_frame_refl >> strip_tac >>
  mp_tac (Q.INST [`P` |-> `T`] (Q.SPECL [`nr`,`nkey`,`ut`,`iv`] stmt_guarded_lock_eq)) >>
  disch_then (qspecl_then [`cs`,`lu`,`locked`,`WK`] mp_tac o BETA_RULE) >>
  simp[] >> disch_then (qx_choose_then `WL` strip_assume_tac) >>
  `shape_mode_extends (\x. x NOTIN WK) F F compiler_label cs locked /\ shape_state locked` by
    (Cases_on `nr` >> fs[comp_return_def, shape_extends_refl_mode] >>
     mp_tac (Q.INST [`VP` |-> `\x. x NOTIN WK`, `static` |-> `F`]
       (Q.SPECL [`F`,`compiler_label`,`nkey`,`ut`,`iv`] compile_nonreentrant_lock_shape_mode)) >>
     simp[shape_mode_step_def] >> disch_then (qspecl_then [`cs`,`locked`] mp_tac) >>
     simp[shape_fresh_names_def] >> metis_tac[]) >>
  `loweringShapeProps$cenv_shape_mode_ok (\x. x NOTIN WK) F locked cenv` by
    (mp_tac (Q.INST [`VP` |-> `\x. x NOTIN WK`, `static` |-> `F`]
       (Q.SPEC `cenv` cenv_shape_ok_stable_mode)) >>
     simp[shape_mode_stable_def] >> metis_tac[]) >>
  drule_all cenv_shape_word_kind_extension >> strip_tac >>
  mp_tac (cj 2 compile_stmt_word_kind_eq) >>
  disch_then (qspecl_then [`cenv`,`NoLoop`,`ty`,`stmts`,`locked`,`bu`,`mid`,`Q`,`WL`] mp_tac) >>
  impl_tac >- (fs[word_kind_extension_def, loop_ctx_shape_ok_def] >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `WB` strip_assume_tac) >>
  `locked.cs_next_var <= mid.cs_next_var` by
    (mp_tac (cj 2 compile_stmt_ci_mono) >>
     disch_then (qspecl_then [`cenv`,`NoLoop`,`ty`,`stmts`,`locked`] mp_tac) >>
     simp[ci_mono_def]) >>
  mp_tac (Q.INST [`P` |-> `T`] (Q.SPECL [`nr`,`nkey`,`ut`,`iv`,`ret`,`mid`] stmt_guarded_tail_eq)) >>
  disch_then (qspecl_then [`mid`,`r`,`cs'`,`WB`] mp_tac o BETA_RULE) >>
  impl_tac >- (fs[word_kind_extension_def] >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `Wout` (strip_assume_tac o SIMP_RULE bool_ss [])) >>
  qexists_tac `Wout` >> conj_tac
  >- (irule word_kind_extension_trans >> qexistsl_tac [`WB`,`mid`] >> simp[] >>
      irule word_kind_extension_trans >> qexistsl_tac [`WL`,`locked`] >> simp[]) >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >> rpt strip_tac >>
  qpat_x_assum `!env rt. IS_SOME (type_stmts _ _ _) /\ _ ==> _`
    (qspecl_then [`env`,`rt`] mp_tac) >>
  impl_tac >- (asm_simp_tac bool_ss [] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  `WL SUBSET Wout /\ WB SUBSET Wout` by
    (fs[word_kind_extension_def] >> metis_tac[SUBSET_TRANS]) >>
  reverse (Cases_on `MEM i (state_insts mid)`)
  >- (qpat_x_assum `!j a b. MEM j (state_insts cs') /\ _ ==> _`
        (qspecl_then [`i`,`u`,`w`] mp_tac) >> simp[]) >>
  Cases_on `MEM i (state_insts locked)`
  >- (qpat_x_assum `!j a b. MEM j (state_insts locked) /\ _ ==> _`
        (qspecl_then [`i`,`u`,`w`] mp_tac) >> simp[] >>
      qpat_x_assum `WL SUBSET Wout` mp_tac >> simp[SUBSET_DEF] >> metis_tac[]) >>
  qpat_x_assum `!j a b. MEM j (state_insts mid) /\ _ ==> _`
    (qspecl_then [`i`,`u`,`w`] mp_tac) >> simp[] >>
  qpat_x_assum `WB SUBSET Wout` mp_tac >> simp[SUBSET_DEF] >> metis_tac[]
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
