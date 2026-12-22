Theory o2LateSccp
Ancestors
  o2DynRootsDefs
  o2LateRow o2LateRowShared sccpWeakSsa sccpCorrectnessProofs sccpDefs
  cfgDefs dfAnalyzeDefs pointerClosure pointerConfinedDefs ptrDiscipline
  sccpProofsBase sccpConvergence venomExecProofs venomExecSemantics venomWfProps finite_map
  venomInst venomWf venomFnInstsProofs passSharedDefs o1PassContract list rich_list indexedLists pred_set

Theorem sccp_late_inst_origins[local]:
  fn_inst_wf fn /\ sccp_function fn = SOME fn' /\ MEM j (fn_insts fn') ==>
  ?i. MEM i (fn_insts fn) /\
      (j = i \/
       (?vals. j = i with inst_operands := MAP (const_subst_op vals) i.inst_operands /\
               (i.inst_opcode = PARAM ==> j.inst_operands = i.inst_operands)) \/
       MEM j.inst_opcode [JMP; NOP])
Proof
  strip_tac >> drule sccp_block_image >> strip_tac >>
  qpat_x_assum `MEM j _` mp_tac >>
  asm_simp_tac std_ss [fn_insts_def, fn_insts_blocks_flat, MAP_MAP_o, combinTheory.o_DEF] >>
  simp[MEM_FLAT, MEM_MAP, MEM_MAPi, PULL_EXISTS] >> rpt strip_tac >> gvs[] >>
  rename1 `MEM bb fn.fn_blocks` >>
  qabbrev_tac `i = EL idx bb.bb_instructions` >>
  `MEM i (fn_insts fn)` by
    (simp[Abbr `i`, fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[EL_MEM]) >>
  qexistsl_tac [`i`,`bb`] >> simp[] >> conj_tac >- simp[Abbr `i`, EL_MEM] >>
  mp_tac (Q.INST [`inst` |-> `i`, `bb` |-> `bb`, `idx` |-> `idx`] sccp_rewrite_form) >>
  simp[] >> strip_tac >> gvs[mk_nop_inst_def] >>
  `inst_wf i` by metis_tac[fn_inst_wf_def, fn_insts_mem_block] >>
  disj2_tac >> disj1_tac >> qexists_tac `(df_at sccp_bottom (sccp_df_analyze fn) bb.bb_label idx).sl_vals` >>
  simp[] >> strip_tac >> gvs[inst_wf_def, const_subst_op_def]
QED

Theorem sccp_late_ptr_row_fn:
  fn_inst_wf fn /\ sccp_function fn = SOME fn' /\
  affine_pointer_ops fn (o2_roots P fn) /\ non_mem_addr_ok fn (o2_roots P fn) /\
  non_ptr_store_ok fn (o2_roots P fn) ==>
  affine_pointer_ops fn' (o2_roots P fn') /\ non_mem_addr_ok fn' (o2_roots P fn') /\
  non_ptr_store_ok fn' (o2_roots P fn')
Proof
  strip_tac >>
  `fn'.fn_name = fn.fn_name` by metis_tac[sccp_function_fn_name] >>
  `!j. MEM j (fn_insts fn') ==> ?i. MEM i (fn_insts fn) /\
      (j = i \/
       (?vals. j = i with inst_operands := MAP (const_subst_op vals) i.inst_operands /\
               (i.inst_opcode = PARAM ==> j.inst_operands = i.inst_operands)) \/
       MEM j.inst_opcode [JMP; NOP])` by metis_tac[sccp_late_inst_origins] >>
  `o2_roots P fn' SUBSET o2_roots P fn` by
    (simp[o2_roots_def, ptr_roots_def, alloca_roots_def, bump_roots_def, SUBSET_DEF] >>
     rpt strip_tac >> first_x_assum drule >> strip_tac >> gvs[inst_output_def] >> metis_tac[]) >>
  mp_tac (Q.INST [`f` |-> `I`, `R` |-> `o2_roots P fn`, `R'` |-> `o2_roots P fn'`,
                  `fn` |-> `fn`, `fn'` |-> `fn'`] affine_non_mem_transport) >>
  simp[FINITE_o2_roots] >> impl_tac >-
    (rpt conj_tac
     >- metis_tac[SUBSET_DEF, pointer_derived_vars_roots, FINITE_o2_roots]
     >- (rpt strip_tac >> first_x_assum drule >> strip_tac >> gvs[is_pointer_preserving_op_def, MEM_MAP, const_subst_var_preimage] >>
         irule pointer_derived_vars_closed >> simp[FINITE_o2_roots] >> metis_tac[is_pointer_preserving_op_def]) >>
     rpt strip_tac >> first_x_assum drule >> strip_tac >> gvs[le_nonmemory_opcodes_def] >>
     qexists_tac `i` >> simp[LIST_REL_refl, LIST_REL_MAP2] >>
     irule LIST_REL_refl >> simp[const_subst_var_preimage]) >> simp[]
QED

Triviality sccp_update_lookup:
  const_lookup (vals |+ (out,c)) v =
    if v = out then c else const_lookup vals v
Proof
  Cases_on `v = out` >> simp[const_lookup_def, FLOOKUP_UPDATE]
QED

Triviality sccp_join_keeps_bottom:
  const_lookup a.sl_vals v = CL_Bottom \/
  const_lookup b.sl_vals v = CL_Bottom ==>
  const_lookup (sccp_join a b).sl_vals v = CL_Bottom
Proof
  simp[const_lookup_sccp_join] >>
  Cases_on `const_lookup a.sl_vals v` >>
  Cases_on `const_lookup b.sl_vals v` >> simp[const_meet_def]
QED

Triviality sccp_fold_join_keeps_bottom:
  !edges acc v.
    const_lookup acc.sl_vals v = CL_Bottom \/
    (?a. MEM a edges /\ const_lookup a.sl_vals v = CL_Bottom) ==>
    const_lookup (FOLDL sccp_join acc edges).sl_vals v = CL_Bottom
Proof
  Induct >> simp[] >> rpt gen_tac >>
  strip_tac >> first_x_assum irule >>
  metis_tac[sccp_join_keeps_bottom]
QED

Triviality sccp_joined_keeps_bottom:
  MEM src (cfg_preds_of (cfg_analyze fn) dst) /\
  const_lookup (sccp_edge_transfer fn src dst
    (df_boundary sccp_bottom st src)).sl_vals v = CL_Bottom ==>
  const_lookup (sccp_joined fn st dst).sl_vals v = CL_Bottom
Proof
  strip_tac >>
  qabbrev_tac `edges = MAP (\nbr. sccp_edge_transfer fn nbr dst
    (df_boundary sccp_bottom st nbr)) (cfg_preds_of (cfg_analyze fn) dst)` >>
  `MEM (sccp_edge_transfer fn src dst (df_boundary sccp_bottom st src)) edges`
    by (simp[Abbr `edges`, MEM_MAP] >> metis_tac[]) >>
  `const_lookup (FOLDL sccp_join sccp_bottom edges).sl_vals v = CL_Bottom`
    by (irule sccp_fold_join_keeps_bottom >> metis_tac[]) >>
  simp[sccp_joined_def] >>
  qpat_x_assum `Abbrev (edges = _)`
    (SUBST1_TAC o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  Cases_on `edges` >> gvs[] >>
  Cases_on `fn_entry_label fn` >> simp[] >>
  IF_CASES_TAC >> gvs[] >> irule sccp_join_keeps_bottom >> simp[]
QED

Triviality sccp_operand_defined:
  sccp_values_agree vals s /\ eval_operand op s = SOME w ==>
  const_eval_operand vals op <> CL_Top
Proof
  strip_tac >> drule_all sccp_operand_agrees >>
  Cases_on `const_eval_operand vals op` >> simp[sccp_value_agrees_def]
QED

Triviality sccp_fold_pair_bottom:
  const_eval_operand vals a <> CL_Top /\
  (const_eval_operand vals a = CL_Bottom \/
   const_eval_operand vals b = CL_Bottom) ==>
  const_try_fold opc vals [a;b] = CL_Bottom
Proof
  Cases_on `const_eval_operand vals a` >> simp[const_try_fold_def, const_eval_ops_def]
QED

Triviality sccp_transfer_keeps_unwritten:
  ~MEM v inst.inst_outputs ==>
  const_lookup (sccp_transfer_inst fn inst lat).sl_vals v =
  const_lookup lat.sl_vals v
Proof
  simp[const_lookup_def, sccp_transfer_non_output_flookup]
QED

Triviality sccp_set_prov_domain:
  v IN FDOM (set_prov G outs site) <=>
    (v IN FDOM G /\ ~MEM v outs) \/ (outs = [v] /\ IS_SOME site)
Proof
  Cases_on `outs` >> simp[set_prov_def, FDOM_DRESTRICT] >>
  Cases_on `t` >> Cases_on `site` >> simp[set_prov_def, FDOM_DRESTRICT] >>
  metis_tac[]
QED

Triviality sccp_derived_root_origin:
  IS_SOME (gen_derived_root G inst) ==>
  (inst.inst_opcode = ADD \/ inst.inst_opcode = SUB \/ inst.inst_opcode = ASSIGN) /\
  ?u. MEM (Var u) inst.inst_operands /\ u IN FDOM G
Proof
  rw[gen_derived_root_def, optionTheory.IS_SOME_EXISTS, AllCaseEqs()] >>
  gvs[op_root_def, AllCaseEqs(), flookup_thm] >> metis_tac[]
QED

Triviality sccp_step_prov_bottom:
  sccp_lattice_agrees lat s /\ inst_wf inst /\
  step_inst fuel C inst s = OK t /\
  (!v. v IN FDOM R.re_vars ==> const_lookup lat.sl_vals v = CL_Bottom) /\
  v IN FDOM (gen_step inst s R).re_vars ==>
  const_lookup (sccp_transfer_inst fn inst lat).sl_vals v = CL_Bottom
Proof
  strip_tac >> Cases_on `MEM v inst.inst_outputs`
  >- (
    `~is_terminator inst.inst_opcode` by metis_tac[terminator_no_outputs, MEM] >>
    fs[sccp_lattice_agrees_def] >>
    Cases_on `is_sccp_foldable inst.inst_opcode \/ inst.inst_opcode = ASSIGN`
    >- (
      `dyn_alloc_site inst s = NONE` by
        (Cases_on `inst.inst_opcode` >> fs[dyn_alloc_site_def,is_sccp_foldable_def]) >>
      `inst.inst_outputs = [v] /\ IS_SOME (gen_derived_root R.re_vars inst)` by
        (fs[gen_step_def,sccp_set_prov_domain] >> metis_tac[]) >>
      drule_then strip_assume_tac sccp_derived_root_origin >>
      `const_lookup lat.sl_vals u = CL_Bottom` by simp[] >>
      gvs[sccp_transfer_inst_def, is_terminator_def, is_sccp_foldable_def,
          sccp_update_lookup, inst_wf_def, LENGTH_EQ_NUM_compute, const_eval_operand_def] >>
      irule sccp_fold_pair_bottom >>
      gvs[step_inst_non_invoke, step_inst_base_opcode_eqs, exec_pure2_def, AllCaseEqs()] >>
      metis_tac[sccp_operand_defined, const_eval_operand_def]) >>
    `inst.inst_opcode <> PHI` by metis_tac[step_inst_ok_imp_not_phi] >>
    simp[const_lookup_def, AllCaseEqs()] >>
    irule sccp_transfer_nonfoldable_bottom >> fs[]) >>
  `v IN FDOM R.re_vars` by
    (Cases_on `dyn_alloc_site inst s` >> fs[gen_step_def,sccp_set_prov_domain] >>
     Cases_on `inst.inst_outputs` >> fs[FDOM_DRESTRICT] >>
     qpat_x_assum `v IN FDOM (if _ then _ else _)` mp_tac >>
     IF_CASES_TAC >> simp[FDOM_DRESTRICT]) >>
  simp[sccp_transfer_keeps_unwritten]
QED

Triviality sccp_phis_keep_prov_bottom:
  !insts lat.
    (!i j. i < j /\ j < LENGTH insts /\ (EL j insts).inst_opcode = PHI ==>
       (EL i insts).inst_opcode = PHI) /\
    ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) insts)) /\
    (!u. u IN FDOM (G : string |-> num # num) ==> const_lookup vals u = CL_Bottom) /\
    (v IN FDOM G ==> const_lookup lat.sl_vals v = CL_Bottom) /\
    v IN FDOM (phis_roots (SOME src) G insts) ==>
    const_lookup (sccp_eval_phis_for_edge src vals insts lat).sl_vals v = CL_Bottom
Proof
  Induct >- simp[phis_roots_def, sccp_eval_phis_for_edge_def] >>
  rpt gen_tac >> strip_tac >>
  reverse (Cases_on `h.inst_opcode = PHI`)
  >- (
    `!i. MEM i insts ==> i.inst_opcode <> PHI` by
      (rpt strip_tac >>
       `?idx. idx < LENGTH insts /\ EL idx insts = i` by metis_tac[MEM_EL] >>
       qpat_x_assum `!i j. _` (qspecl_then [`0`, `SUC idx`] mp_tac) >> gvs[]) >>
    `FLOOKUP (sccp_eval_phis_for_edge src vals insts lat).sl_vals v =
       FLOOKUP lat.sl_vals v` by metis_tac[sccp_eval_phis_preserves_non_phi] >>
    fs[phis_roots_def, sccp_eval_phis_cons, const_lookup_def]) >>
  simp[sccp_eval_phis_cons] >>
  Cases_on `MEM v h.inst_outputs`
  >- (
    `?site. h.inst_outputs = [v] /\ phi_root (SOME src) G h = SOME site` by
      (fs[phis_roots_def, sccp_set_prov_domain, optionTheory.IS_SOME_EXISTS] >> metis_tac[]) >>
    `?u. resolve_phi src h.inst_operands = SOME (Var u) /\ u IN FDOM G` by
      (fs[phi_root_def, AllCaseEqs()] >> rename1 `op_root G op = SOME site` >> Cases_on `op` >>
       gvs[op_root_def, flookup_thm]) >>
    `sccp_eval_phi_for_edge src vals h = SOME (v,CL_Bottom)` by
      (fs[sccp_eval_phi_for_edge_def, sccp_phi_pairs_resolve, AllCaseEqs()] >>
       rename1 `FIND _ _ = SOME selected` >> Cases_on `selected` >>
       gvs[const_eval_operand_def]) >>
    `!i. MEM i insts /\ i.inst_opcode = PHI ==> ~MEM v i.inst_outputs` by
      (fs[ALL_DISTINCT_APPEND, MEM_FLAT, MEM_MAP] >> metis_tac[]) >>
    simp[const_lookup_def] >>
    dep_rewrite.DEP_REWRITE_TAC [sccp_eval_phis_preserves_non_phi] >>
    simp[FLOOKUP_UPDATE]) >>
  `!i j. i < j /\ j < LENGTH insts /\ (EL j insts).inst_opcode = PHI ==>
     (EL i insts).inst_opcode = PHI` by
    (rpt strip_tac >> qpat_x_assum `!i j. _ /\ j < LENGTH (h::insts) /\ _ ==> _`
        (qspecl_then [`SUC i`, `SUC j`] mp_tac) >> simp[]) >>
  `v IN FDOM (phis_roots (SOME src) G insts)` by
    gvs[phis_roots_def, sccp_set_prov_domain] >>
  first_x_assum irule >> asm_rewrite_tac[] >> fs[ALL_DISTINCT_APPEND] >>
  Cases_on `sccp_eval_phi_for_edge src vals h` >> simp[] >>
  rename1 `sccp_eval_phi_for_edge src vals h = SOME selected` >>
  PairCases_on `selected` >> simp[sccp_update_lookup] >>
  drule sccp_eval_phi_output_bound >> metis_tac[]
QED

(* SCCP's lattice state at an index of a block. *)
fun sccp_at lbl idx = ``
  df_at sccp_bottom (sccp_df_analyze fn) ^lbl ^idx``;

(* Every variable with a root in G is at bottom in lat. *)
fun rooted_bottom G lat = ``
  !v r. FLOOKUP ^G v = SOME (r : num # num) ==>
        const_lookup ^lat.sl_vals v = CL_Bottom``;

(* A rooted variable is at the lattice's bottom: kept across an instruction,
   from its index to the next, and across an edge, from the exit of src to the
   entry of lbl. *)
Theorem sccp_rooted_bottom:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  MEM lbl (cfg_analyze fn).cfg_dfs_pre /\
  lookup_block lbl fn.fn_blocks = SOME bb ==>
  (!idx fuel ctx s s' R.
     idx < LENGTH bb.bb_instructions /\
     step_inst fuel ctx (EL idx bb.bb_instructions) s = OK s' /\
     sccp_lattice_agrees ^(sccp_at ``lbl:string`` ``idx:num``) s /\
     ^(rooted_bottom ``R.re_vars`` (sccp_at ``lbl:string`` ``idx:num``)) ==>
     ^(rooted_bottom ``(gen_step (EL idx bb.bb_instructions) s R).re_vars``
         (sccp_at ``lbl:string`` ``SUC idx``))) /\
  (!src pb G.
     MEM src (cfg_analyze fn).cfg_dfs_pre /\
     lookup_block src fn.fn_blocks = SOME pb /\
     MEM src (cfg_preds_of (cfg_analyze fn) lbl) /\
     lbl IN FDOM ^(sccp_at ``src:string``
                     ``LENGTH pb.bb_instructions``).sl_targets /\
     ^(rooted_bottom ``G : string |-> num # num``
         (sccp_at ``src:string`` ``LENGTH pb.bb_instructions``)) ==>
     ^(rooted_bottom ``phis_roots (SOME src) (G : string |-> num # num) bb.bb_instructions``
         (sccp_at ``lbl:string`` ``0n``)))
Proof
  strip_tac >> conj_tac
  >- (rpt strip_tac >>
      `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
      `inst_wf (EL idx bb.bb_instructions)` by
        metis_tac[fn_inst_wf_every_bb,EVERY_EL] >>
      qsuff_tac `df_at sccp_bottom (sccp_df_analyze fn) lbl (SUC idx) =
        sccp_transfer_inst fn (EL idx bb.bb_instructions)
          (df_at sccp_bottom (sccp_df_analyze fn) lbl idx)`
      >- (disch_then SUBST1_TAC >> irule sccp_step_prov_bottom >>
          simp[] >> metis_tac[flookup_thm]) >>
      irule sccp_intra_fwd >> simp[]) >>
  rpt strip_tac >> qspecl_then [`fn`,`lbl`,`bb`] mp_tac sccp_inter_fwd >>
  simp[] >> disch_then SUBST1_TAC >>
  irule sccp_joined_keeps_bottom >> qexists_tac `src` >> simp[] >>
  qabbrev_tac `bound = df_boundary sccp_bottom (sccp_df_analyze fn) src` >>
  qabbrev_tac `exit = df_at sccp_bottom (sccp_df_analyze fn) src (LENGTH pb.bb_instructions)` >>
  `bound = sccp_join bound exit` by
    (unabbrev_all_tac >> metis_tac[sccp_boundary_fixpoint]) >>
  `lbl IN FDOM bound.sl_targets` by
    (qpat_x_assum `bound = _` (mp_tac o AP_TERM ``\lat:sccp_lattice. FDOM lat.sl_targets``) >>
     simp[sccp_join_def] >> disch_then (mp_tac o AP_TERM ``$IN (lbl:string)``) >> simp[]) >>
  `!u. u IN FDOM G ==> const_lookup bound.sl_vals u = CL_Bottom` by
    (rpt strip_tac >> `const_lookup exit.sl_vals u = CL_Bottom` by
       (fs[Abbr `exit`] >> metis_tac[flookup_thm]) >>
     metis_tac[sccp_join_keeps_bottom]) >>
  `bb_well_formed bb /\ ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions))` by
    metis_tac[lookup_block_MEM,wf_function_bb_well_formed,wf_ssa_def,ssa_form_block_outputs_distinct] >>
  simp[sccp_edge_transfer_def, flookup_thm] >>
  irule sccp_phis_keep_prov_bottom >> simp[] >> fs[bb_well_formed_def] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexists_tac `G` >> simp[] >> fs[flookup_thm,AllCaseEqs()]
QED
