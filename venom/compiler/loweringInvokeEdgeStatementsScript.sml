Theory loweringInvokeEdgeStatements
Ancestors
  stmtLowering compileUnit vyperTypeCallGraph vyperTypeContract constSubstMods
  compilerInstructionSuffix supportedStmtTraverse ctorCallFreeRules ctorCallFreeExpr
  fcgDefs functionInlinerDefs functionInlinerContract venomWf venomInst alist pair list string
  relation pred_set vyperTypeCallGraphSoundness compileEnv linkedNsidProps
  linkedCheckedDeclarationNames whitelistCheckerSelectorProps supportedNames
  loweringInvokeOriginScratch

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
      !caller callee. fn_directly_calls (reachable_ctx unit.cu_context) caller callee ==>
                      rank callee < rank caller``;

val _ =
  case List.concat (map free_vars [compile_stmts_invoke_edge,
      lower_vyper_unit_invoke_edges, lower_vyper_unit_invoke_rank]) of
    [] => ()
  | vars => raise Fail ("Unbound names: " ^ String.concatWith ", " (map (fst o dest_var) vars));

Triviality contract_edges_have_decreasing_rank:
  check_contract deploy layouts addr mods = SOME art ==>
  ?rank : (num option # string) -> num.
    (!x. rank x <= CARD (set (contract_call_nodes mods))) /\
    (!x y. MEM (x,y) (contract_call_edges mods) ==> rank y < rank x)
Proof
  disch_then (assume_tac o MATCH_MP checked_contract_call_graph_irreflexive) >>
  qabbrev_tac `edges = contract_call_edges mods` >>
  `!x. {y | TC (call_edge_rel edges) x y} SUBSET set (contract_call_nodes mods)` by
    (gen_tac >> simp[SUBSET_DEF] >> ho_match_mp_tac TC_INDUCT_ALT_RIGHT >>
     simp[call_edge_rel_def, Abbr `edges`] >> metis_tac[contract_call_edge_nodes, SND]) >>
  qexists_tac `\x. CARD {y | TC (call_edge_rel edges) x y}` >>
  BETA_TAC >> conj_tac >- (gen_tac >> irule CARD_SUBSET >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  irule CARD_PSUBSET >> conj_tac
  >- (irule SUBSET_FINITE_I >> qexists_tac `set (contract_call_nodes mods)` >> simp[]) >>
  `call_edge_rel edges x y` by fs[call_edge_rel_def, Abbr `edges`] >>
  simp[PSUBSET_DEF, SUBSET_DEF, EXTENSION] >> conj_tac
  >- metis_tac[TC_SUBSET, TC_TRANSITIVE, transitive_def] >>
  qexists_tac `y` >> metis_tac[TC_SUBSET, irreflexive_def]
QED

Triviality packaged_decl_label_unique:
  check_contract deploy layouts addr mods = SOME art /\
  ^packaged_decl_label mods deploy x label /\ ^packaged_decl_label mods deploy y label ==>
  x = y
Proof
  PairCases_on `x` >> PairCases_on `y` >> simp[pairTheory.ELIM_UNCURRY] >> strip_tac >>
  `!src ts. ALOOKUP mods src = SOME ts ==> supported_declaration_names ts` by
    (rpt strip_tac >> `MEM (src,ts) mods` by metis_tac[ALOOKUP_MEM] >>
     `supported_selectors_distinct ts` by drule_all_then ACCEPT_TAC check_contract_module_selectors_distinct >>
     drule_all check_contract_supported_declaration_names_mods >> simp[]) >>
  `!src ts vis mut nr raw name formals defaults ret stmts.
      ALOOKUP mods src = SOME ts /\
      MEM (FunctionDecl vis mut nr raw name formals defaults ret stmts) ts ==>
      ~MEM #"." name` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `!src ts. ALOOKUP mods src = SOME ts ==> supported_declaration_names ts`
       drule >> simp[supported_declaration_names_def, EVERY_MEM] >> strip_tac >>
     first_x_assum drule >> simp[]) >>
  `nsid_to_string (x0,x1) = nsid_to_string (y0,y1)` by
    (irule (SPEC_ALL build_func_ids_mods_11) >>
     metis_tac[ALOOKUP_MEM, internal_fn_label_id_11]) >>
  mp_tac (Q.INST [`a` |-> `(x0,x1)`, `b` |-> `(y0,y1)`]
    nsid_to_string_dot_free_injective) >>
  simp[] >> metis_tac[]
QED

Triviality lowered_edges_supply_rank:
  ^lowering_succeeds deploy mods exps rp runtime_bc unit /\
  check_contract deploy layouts addr mods = SOME art /\
  (!caller callee. fn_directly_calls (reachable_ctx unit.cu_context) caller callee ==>
    caller = (if deploy then "__deploy" else "__entry") \/
    ?caller_id callee_id.
      ^packaged_decl_label mods deploy caller_id caller /\
      ^packaged_decl_label mods deploy callee_id callee /\
      MEM (caller_id,callee_id) (contract_call_edges mods)) ==>
  ?rank : string -> num.
    !caller callee. fn_directly_calls (reachable_ctx unit.cu_context) caller callee ==>
                    rank callee < rank caller
Proof
  BETA_TAC >> strip_tac >>
  drule contract_edges_have_decreasing_rank >> strip_tac >>
  drule (BETA_RULE (SPEC_ALL lower_vyper_unit_invoke_targets_internal)) >> strip_tac >>
  qabbrev_tac `entry = if deploy then "__deploy" else "__entry"` >>
  qabbrev_tac `ids = \label. @id. ^packaged_decl_label mods deploy id label` >>
  qexists_tac `\label. if label = entry then SUC (CARD (set (contract_call_nodes mods)))
                       else rank (ids label)` >>
  rpt gen_tac >> strip_tac >> BETA_TAC >>
  `callee <> entry` by
    (fs[fn_directly_calls_def, reachable_ctx_def] >>
     `MEM func unit.cu_context.ctx_functions` by
       metis_tac[lookup_function_MEM, MEM_FILTER] >>
     qpat_x_assum `!fn inst. _ ==> _` drule_all >> strip_tac >>
     CCONTR_TAC >> Cases_on `deploy` >> gvs[Abbr `entry`, isPREFIX_THM]) >>
  simp[] >> Cases_on `caller = entry` >> simp[]
  >- (qpat_assum `!x. rank x <= _` (qspec_then `ids callee` mp_tac) >> decide_tac) >>
  qpat_assum `!caller callee. fn_directly_calls _ _ _ ==> _`
    (qspecl_then [`caller`, `callee`] (fn th =>
      qpat_assum `fn_directly_calls _ caller callee` (strip_assume_tac o MATCH_MP th))) >>
  fs[] >>
  `!id label. ^packaged_decl_label mods deploy id label ==> ids label = id` by
    (simp[Abbr `ids`] >> metis_tac[BETA_RULE packaged_decl_label_unique, SELECT_AX]) >>
  RULE_ASSUM_TAC BETA_RULE >>
  `ids caller = caller_id /\ ids callee = callee_id` by
    (conj_tac >> qpat_assum `!id label. _ ==> ids label = id` irule >>
     first_assum ACCEPT_TAC) >>
  simp[] >> first_x_assum irule >> simp[]
QED
