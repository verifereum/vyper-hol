Theory o2LateSccp
Ancestors
  o2DynRootsDefs o2DynSepTransport o2DynSepGuards
  o2LateRow o2LateRowShared sccpWeakSsa sccpCorrectnessProofs sccpDefs
  cfgDefs dfAnalyzeDefs dfAnalyzeProofs pointerClosure pointerConfinedDefs ptrDiscipline passSimulationProps
  sccpProofsBase sccpConvergence venomExecProofs venomExecSemantics venomWfProps finite_map
  o2FmpHandoffDynTrace dftGasFromListTraceDefs venomInstProps cfgAnalysisProps
  o1PassLift venomState venomExecProps dretDesugarDefs o2AssignElimRevert lowerDloadConfiguredOrigins
  o2Keep2Access unitMemInv o2RunAssignElimCarry codegenRel contextCodegenRel irSupply memLocDefs
  venomInst venomWf venomFnInstsProofs passSharedDefs o1PassContract list rich_list indexedLists pred_set
  dftReadWindowFault[qualified]
Libs
  BasicProvers

Theorem sccp_late_inst_origins:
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

Theorem sccp_update_lookup:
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

Theorem sccp_operand_defined:
  sccp_values_agree vals s /\ eval_operand op s = SOME w ==>
  const_eval_operand vals op <> CL_Top
Proof
  strip_tac >> drule_all sccp_operand_agrees >>
  Cases_on `const_eval_operand vals op` >> simp[sccp_value_agrees_def]
QED

Theorem sccp_fold_pair_bottom:
  const_eval_operand vals a <> CL_Top /\
  (const_eval_operand vals a = CL_Bottom \/
   const_eval_operand vals b = CL_Bottom) ==>
  const_try_fold opc vals [a;b] = CL_Bottom
Proof
  Cases_on `const_eval_operand vals a` >> simp[const_try_fold_def, const_eval_ops_def]
QED

Theorem sccp_transfer_keeps_unwritten:
  ~MEM v inst.inst_outputs ==>
  const_lookup (sccp_transfer_inst fn inst lat).sl_vals v =
  const_lookup lat.sl_vals v
Proof
  simp[const_lookup_def, sccp_transfer_non_output_flookup]
QED

Theorem sccp_set_prov_domain:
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

Overload sccp_trace_at[local] = ``\f bb idx.
  df_at sccp_bottom (sccp_df_analyze f) bb.bb_label idx``

Overload sccp_aligned_visit[local] = ``\f (e,g,i,s) (d,h,j,t).
  e = d /\ g = f /\ h = sccp_fn f /\ s = t /\
  ?bb. lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
       get_instruction bb s.vs_inst_idx = SOME i /\
       sccp_lattice_agrees (sccp_trace_at f bb s.vs_inst_idx) s /\
       j = sccp_inst (sccp_trace_at f bb s.vs_inst_idx).sl_vals i /\
       inst_wf i /\
       (i.inst_opcode <> PHI ==> !x. MEM (Var x) i.inst_operands ==> x IN FDOM s.vs_vars)``

Triviality sccp_trace_inst_id:
  (sccp_inst vals i).inst_id = i.inst_id
Proof
  rw[sccp_inst_def,mk_nop_inst_def] >> BasicProvers.EVERY_CASE_TAC >> gvs[mk_nop_inst_def]
QED

Triviality sccp_trace_block_align:
  !n s. n = LENGTH bb.bb_instructions - s.vs_inst_idx /\
    wf_function f /\ wf_ssa f /\ fn_inst_wf f /\
    lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
    MEM s.vs_current_bb (cfg_analyze f).cfg_dfs_pre /\
    sccp_lattice_agrees (sccp_trace_at f bb s.vs_inst_idx) s /\
    strict_dom_vars_defined f s /\
    (!j v. j < s.vs_inst_idx /\ MEM v (EL j bb.bb_instructions).inst_outputs ==>
      v IN FDOM s.vs_vars) ==>
    LIST_REL (sccp_aligned_visit f)
      (frame_visits p (trace_block p d fuel X f bb s))
      (frame_visits p (trace_block p d fuel X (sccp_fn f) (sccp_transform_block f bb) s))
Proof
  completeInduct_on `n` >> rpt strip_tac >>
  `bb.bb_label = s.vs_current_bb /\ MEM bb f.fn_blocks` by
    metis_tac[lookup_block_MEM,lookup_block_label] >>
  qabbrev_tac `idx = s.vs_inst_idx` >>
  qabbrev_tac `lat = sccp_trace_at f bb idx` >>
  `lat.sl_executable /\ sccp_values_agree lat.sl_vals s` by
    fs[sccp_lattice_agrees_def,Abbr `lat`,Abbr `idx`] >>
  `get_instruction (sccp_transform_block f bb) idx =
    OPTION_MAP (sccp_inst lat.sl_vals) (get_instruction bb idx)` by
    (simp[sccp_transform_block_def,get_instruction_def,sccp_bt_length] >>
     IF_CASES_TAC >> fs[Abbr `lat`,sccp_bt_el]) >>
  Cases_on `get_instruction bb idx`
  >- (PURE_ONCE_REWRITE_TAC [cj 2 dftGasFromListTraceDefsTheory.trace_defs] >>
      simp[frame_visits_def,Abbr `idx`]) >>
  rename1 `get_instruction bb idx = SOME i` >>
  `idx < LENGTH bb.bb_instructions /\ EL idx bb.bb_instructions = i` by
    fs[get_instruction_def,AllCaseEqs()] >>
  `inst_wf i` by metis_tac[EL_MEM,fn_inst_wf_def] >>
  `i.inst_opcode <> PHI ==> !x. MEM (Var x) i.inst_operands ==> x IN FDOM s.vs_vars` by
    (qspecl_then [`f`,`bb`,`idx`,`s`] mp_tac operand_vars_in_fdom >>
     simp[Abbr `idx`] >> metis_tac[]) >>
  `step_inst fuel X (sccp_inst lat.sl_vals i) s = step_inst fuel X i s` by
    (Cases_on `i.inst_opcode = PHI` >> simp[sccp_inst_phi_identity] >>
     irule sccp_inst_step_correct_cond >> metis_tac[sccp_agree_cond_const]) >>
  `get_instruction (sccp_transform_block f bb) s.vs_inst_idx =
      SOME (sccp_inst lat.sl_vals i) /\
    get_instruction bb s.vs_inst_idx = SOME i` by fs[Abbr `idx`] >>
  qpat_assum `get_instruction bb s.vs_inst_idx = SOME i` (fn src =>
    qpat_assum `get_instruction (sccp_transform_block f bb) s.vs_inst_idx = SOME _` (fn dst =>
      PURE_ONCE_REWRITE_TAC
        (map (MATCH_MP o2FmpHandoffDynTraceTheory.fmp_dyn_trace_block) [src,dst]))) >>
  simp[sccp_trace_inst_id,sccp_inst_is_terminator] >>
  Cases_on `step_inst fuel X i s` >> simp[] >>
  rename1 `step_inst fuel X i s = OK u` >>
  Cases_on `is_terminator i.inst_opcode` >> simp[] >>
  `u.vs_current_bb = s.vs_current_bb` by metis_tac[step_preserves_control_flow] >>
  `FDOM u.vs_vars = FDOM s.vs_vars UNION set i.inst_outputs` by
    metis_tac[step_inst_fdom,step_inst_ok_imp_not_phi] >>
  `sccp_trace_at f bb (SUC idx) = sccp_transfer_inst f i lat` by
    (qspecl_then [`f`,`s.vs_current_bb`,`bb`,`idx`] mp_tac sccp_intra_fwd >>
     fs[Abbr `lat`]) >>
  `sccp_lattice_agrees (sccp_transfer_inst f i lat) (u with vs_inst_idx := SUC idx)` by
    (simp[sccp_lattice_agrees_def,sccp_transfer_executable,sccp_values_agree_def] >>
     `sccp_values_agree (sccp_transfer_inst f i lat).sl_vals u` by
       (irule sccp_transfer_values_agree >> metis_tac[]) >>
     fs[sccp_values_agree_def]) >>
  qpat_x_assum `!m. m < n ==> _`
    (qspec_then `LENGTH bb.bb_instructions - SUC idx` mp_tac) >>
  impl_tac >- decide_tac >>
  disch_then (qspec_then `u with vs_inst_idx := SUC idx` irule) >>
  simp[] >> conj_tac
  >- (rpt strip_tac >> Cases_on `j = idx` >> gvs[] >>
      `j < idx` by decide_tac >> metis_tac[]) >>
  fs[strict_dom_vars_defined_def] >> metis_tac[]
QED

Triviality sccp_trace_blocks_align:
  !fuel s. wf_function f /\ wf_ssa f /\ fn_inst_wf f /\
    sccp_function f = SOME g /\ s.vs_inst_idx = 0 /\
    strict_dom_vars_defined f s /\ fn_reachable f s.vs_current_bb /\
    sccp_state_agrees f s ==>
    !p d. LIST_REL (sccp_aligned_visit f)
      (frame_visits p (trace_blocks p d fuel X f s))
      (frame_visits p (trace_blocks p d fuel X (sccp_fn f) s))
Proof
  Induct >- simp[trace_blocks_zero,frame_visits_def] >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  PURE_ONCE_REWRITE_TAC [cj 3 dftGasFromListTraceDefsTheory.trace_defs] >>
  Cases_on `lookup_block s.vs_current_bb f.fn_blocks`
  >- simp[lookup_block_sccp_fn_none,frame_visits_def] >>
  rename1 `lookup_block s.vs_current_bb f.fn_blocks = SOME bb` >>
  `lookup_block s.vs_current_bb (sccp_fn f).fn_blocks = SOME (sccp_transform_block f bb)` by
    (drule lookup_block_sccp_fn_some >> simp[]) >>
  `bb.bb_label = s.vs_current_bb /\ MEM bb f.fn_blocks` by
    metis_tac[lookup_block_label,lookup_block_MEM] >>
  `MEM bb.bb_label (cfg_analyze f).cfg_dfs_pre` by
    fs[sccp_state_agrees_def] >>
  `eval_phis s (sccp_transform_block f bb).bb_instructions = eval_phis s bb.bb_instructions /\
    phi_prefix_length (sccp_transform_block f bb).bb_instructions =
      phi_prefix_length bb.bb_instructions` by
    simp[sccp_transform_block_def,sccp_analysis_block_eval_phis,sccp_analysis_block_phi_prefix_length] >>
  simp[] >> Cases_on `eval_phis s bb.bb_instructions` >> simp[frame_visits_def] >>
  PURE_REWRITE_TAC [GSYM frame_visits_def] >>
  rename1 `eval_phis s bb.bb_instructions = OK u` >>
  `u.vs_current_bb = s.vs_current_bb` by metis_tac[eval_phis_preserves_current_bb] >>
  qabbrev_tac `idx = phi_prefix_length bb.bb_instructions` >>
  qabbrev_tac `v = u with vs_inst_idx := idx` >>
  `sccp_lattice_agrees (sccp_trace_at f bb 0) u` by
    fs[sccp_state_agrees_def] >>
  `sccp_trace_at f bb idx = sccp_trace_at f bb 0` by
    (irule sccp_phi_prefix_df_eq >> simp[Abbr `idx`]) >>
  `sccp_lattice_agrees (sccp_trace_at f bb idx) v /\
    lookup_block v.vs_current_bb f.fn_blocks = SOME bb /\
    strict_dom_vars_defined f v` by
    (simp[Abbr `v`,sccp_lattice_agrees_def,sccp_values_agree_def,strict_dom_vars_defined_def] >>
     metis_tac[sccp_lattice_agrees_def,sccp_values_agree_def,strict_dom_vars_defined_def,
               strict_dom_vars_defined_eval_phis,eval_phis_preserves_current_bb]) >>
  `exec_block fuel X (sccp_transform_block f bb) v = exec_block fuel X bb v` by
    (sym_tac >> simp[sccp_transform_block_def,Abbr `v`,Abbr `idx`] >>
     irule (cj 1 sccp_exec_block_eq_after_eval_phis) >> simp[] >>
     fs[sccp_lattice_agrees_def] >> metis_tac[sccp_agree_cond_const]) >>
  simp[] >> irule LIST_REL_APPEND_suff >> conj_tac
  >- (irule sccp_trace_block_align >> simp[Abbr `v`] >>
      qspecl_then [`idx`,`f`,`bb`,`s`,`u`] mp_tac sccp_phi_prefix_outputs_in_fdom_post >>
      gvs[Abbr `idx`,sccp_state_agrees_def,sccp_lattice_agrees_def]) >>
  Cases_on `exec_block fuel X bb v` >> simp[frame_visits_def] >>
  rename1 `run_block_non_phis fuel X bb v = OK w` >>
  Cases_on `w.vs_halted` >> simp[] >>
  PURE_REWRITE_TAC [GSYM frame_visits_def] >>
  `run_block fuel X bb s = OK w` by simp[run_block_def,Abbr `v`,Abbr `idx`] >>
  `bb_well_formed bb /\ EVERY inst_wf bb.bb_instructions` by
    metis_tac[wf_function_bb_well_formed,fn_inst_wf_every_bb] >>
  `MEM w.vs_current_bb (bb_succs bb)` by
    (qspecl_then [`fuel`,`X`,`bb`,`s`,`w`] mp_tac run_block_current_bb_in_succs >>
     fs[bb_well_formed_def] >> impl_tac
     >- (rpt strip_tac >>
         `i = PRE (LENGTH bb.bb_instructions)` by
           (qpat_x_assum `!j. _ /\ is_terminator _ ==> _` irule >> simp[]) >>
         decide_tac) >>
     simp[]) >>
  `fn_reachable f w.vs_current_bb` by
    (irule fn_reachable_step >> qexists_tac `s.vs_current_bb` >> simp[fn_cfg_edge_def] >>
     qexists_tac `bb` >> simp[]) >>
  first_x_assum irule >> simp[] >>
  metis_tac[run_block_OK_inst_idx_0,strict_dom_vars_defined_preserved_run_block,
            wf_ssa_def,sccp_state_agrees_step]
QED

Theorem sccp_function_visits_align:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\
  sccp_function f = SOME g /\ fn_entry_state f s ==>
  LIST_REL (sccp_aligned_visit f)
    (frame_visits [] (trace_function fuel X f s))
    (frame_visits [] (trace_function fuel X g s))
Proof
  strip_tac >>
  `sccp_fn f = g` by simp[sccp_fn_def] >>
  `fn_entry_label g = fn_entry_label f` by metis_tac[sccp_fn_entry_label] >>
  `fn_entry_label f = SOME s.vs_current_bb /\
    s with <| vs_current_bb := s.vs_current_bb; vs_inst_idx := 0 |> = s` by
    fs[fn_entry_state_def,venom_state_component_equality] >>
  simp[trace_function_def] >>
  qspecl_then [`fuel`,`s`] mp_tac sccp_trace_blocks_align >>
  simp[fn_entry_state_def] >> impl_tac
  >- (`FDOM s.vs_vars = {}` by fs[fn_entry_state_def] >>
      metis_tac[callee_entry_preconditions,sccp_state_agrees_entry,fn_entry_state_def]) >>
  disch_then (qspecl_then [`[]`,`0`] ACCEPT_TAC)
QED

Overload sccp_visits_bottom[local] = ``\fn R (vs:list_visit list).
  !j e g i s. j < LENGTH vs /\ EL j vs = (e,g,i,s) ==>
    ^(rooted_bottom
      ``(visit_roots (FOLDL visit_step R (TAKE j vs)) (e,g,i,s)).re_vars``
      (sccp_at ``s.vs_current_bb`` ``s.vs_inst_idx``))``

Triviality sccp_visits_bottom_append:
  sccp_visits_bottom fn R (vs ++ ws) <=>
  sccp_visits_bottom fn R vs /\ sccp_visits_bottom fn (FOLDL visit_step R vs) ws
Proof
  simp[EL_APPEND_EQN,TAKE_APPEND,FOLDL_APPEND] >>
  eq_tac >> strip_tac
  >- (conj_tac >> rpt gen_tac >> strip_tac
      >- (first_x_assum (qspec_then `j` mp_tac) >>
          simp[DECIDE ``x < y ==> x - y = 0:num``])
      >> first_x_assum (qspec_then `LENGTH vs + j` mp_tac) >> simp[TAKE_LENGTH_TOO_LONG]) >>
  rpt gen_tac >> strip_tac >> Cases_on `j < LENGTH vs` >>
  fs[DECIDE ``x < y ==> x - y = 0:num``,TAKE_LENGTH_TOO_LONG]
  >- (qpat_x_assum `sccp_visits_bottom fn R vs` (qspec_then `j` mp_tac) >> simp[]) >>
  `j - LENGTH vs < LENGTH ws` by decide_tac >>
  qpat_x_assum `sccp_visits_bottom fn (FOLDL visit_step R vs) ws`
    (qspec_then `j - LENGTH vs` mp_tac) >> simp[]
QED

Overload sccp_enter_roots[local] = ``\f bb s R.
  if s.vs_inst_idx = phi_prefix_length bb.bb_instructions then entry_roots f s R else R``

Triviality sccp_visit_enter_roots:
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb ==>
  visit_roots R (e,f,i,s) = sccp_enter_roots f bb s R
Proof
  simp[visit_roots_def,block_entry_visit_def]
QED

Triviality sccp_visits_bottom_cons:
  sccp_visits_bottom fn R ((e,g,i,s)::vs) <=>
  ^(rooted_bottom ``(visit_roots R (e,g,i,s)).re_vars``
                    (sccp_at ``s.vs_current_bb`` ``s.vs_inst_idx``)) /\
  sccp_visits_bottom fn (visit_step R (e,g,i,s)) vs
Proof
  mp_tac (Q.INST [`vs` |-> `[(e,g,i,s)]`,`ws` |-> `vs`] sccp_visits_bottom_append) >>
  simp[arithmeticTheory.ADD1,DECIDE ``n < 1 <=> n = 0``]
QED

Triviality sccp_trace_block_rooted:
  !n s R. n = LENGTH bb.bb_instructions - s.vs_inst_idx /\
    wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    MEM s.vs_current_bb (cfg_analyze fn).cfg_dfs_pre /\
    phi_prefix_length bb.bb_instructions <= s.vs_inst_idx /\
    sccp_lattice_agrees (sccp_trace_at fn bb s.vs_inst_idx) s /\
    ^(rooted_bottom ``(sccp_enter_roots fn bb s R).re_vars``
                    (sccp_at ``s.vs_current_bb`` ``s.vs_inst_idx``)) ==>
    sccp_visits_bottom fn R (frame_visits p (trace_block p d fuel X fn bb s)) /\
    (!w. exec_block fuel X bb s = OK w ==>
      w.vs_current_bb IN FDOM (sccp_trace_at fn bb (LENGTH bb.bb_instructions)).sl_targets /\
      ^(rooted_bottom
        ``(FOLDL visit_step R (frame_visits p (trace_block p d fuel X fn bb s))).re_vars``
        (sccp_at ``s.vs_current_bb`` ``LENGTH bb.bb_instructions``)))
Proof
  completeInduct_on `n` >> rpt gen_tac >> strip_tac >>
  `bb.bb_label = s.vs_current_bb /\ MEM bb fn.fn_blocks /\ bb_well_formed bb` by
    metis_tac[lookup_block_label,lookup_block_MEM,wf_function_bb_well_formed] >>
  Cases_on `get_instruction bb s.vs_inst_idx`
  >- (PURE_ONCE_REWRITE_TAC [cj 2 dftGasFromListTraceDefsTheory.trace_defs,exec_block_def] >>
      simp[frame_visits_def]) >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME i` >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\ EL s.vs_inst_idx bb.bb_instructions = i` by
    fs[get_instruction_def,AllCaseEqs()] >>
  qpat_assum `get_instruction _ _ = SOME i` (fn th =>
    PURE_ONCE_REWRITE_TAC [MATCH_MP fmp_dyn_trace_block th,exec_block_def]) >>
  qpat_assum `lookup_block _ _ = SOME bb` (fn th =>
    ASSUME_TAC (Q.INST [`e` |-> `(p,d,i.inst_id)`, `i` |-> `i`, `R` |-> `R`]
      (MATCH_MP sccp_visit_enter_roots th))) >>
  qpat_x_assum `!m. m < n ==> _` (fn ih =>
    Cases_on `step_inst fuel X i s` >>
    ONCE_REWRITE_TAC [sccp_visits_bottom_cons] >>
    simp[] >> ASSUME_TAC ih) >>
  rename1 `step_inst fuel X i s = OK u` >>
  qabbrev_tac `N = gen_step i s (sccp_enter_roots fn bb s R)` >>
  `visit_step R ((p,d,i.inst_id),fn,i,s) = N` by
    simp[visit_step_def,sccp_visit_enter_roots,Abbr `N`] >>
  `sccp_trace_at fn bb (SUC s.vs_inst_idx) =
    sccp_transfer_inst fn i (sccp_trace_at fn bb s.vs_inst_idx)` by
    (qspecl_then [`fn`,`s.vs_current_bb`,`bb`,`s.vs_inst_idx`] mp_tac sccp_intra_fwd >> simp[]) >>
  `inst_wf i` by metis_tac[fn_inst_wf_def,EL_MEM] >>
  `!v r. FLOOKUP N.re_vars v = SOME r ==>
    const_lookup (sccp_trace_at fn bb (SUC s.vs_inst_idx)).sl_vals v = CL_Bottom` by
    (rpt strip_tac >> simp[Abbr `N`] >> irule sccp_step_prov_bottom >>
     simp[] >> metis_tac[flookup_thm]) >>
  qpat_x_assum `!m. m < n ==> _` (fn ih =>
    (Cases_on `is_terminator i.inst_opcode` >> simp[]) THENL [ALL_TAC, ASSUME_TAC ih])
  >- (
    `SUC s.vs_inst_idx = LENGTH bb.bb_instructions` by
      (fs[bb_well_formed_def] >>
       `s.vs_inst_idx = PRE (LENGTH bb.bb_instructions)` by metis_tac[] >> decide_tac) >>
    `u.vs_current_bb IN FDOM (sccp_transfer_inst fn i (sccp_trace_at fn bb s.vs_inst_idx)).sl_targets` by
      (irule sccp_term_successor >> fs[sccp_lattice_agrees_def] >> metis_tac[]) >>
    Cases_on `u.vs_halted` >> fs[] >> metis_tac[]) >>
  qabbrev_tac `v = u with vs_inst_idx := SUC s.vs_inst_idx` >>
  `v.vs_current_bb = s.vs_current_bb /\ v.vs_inst_idx = SUC s.vs_inst_idx` by
    (simp[Abbr `v`] >> metis_tac[step_preserves_control_flow]) >>
  `sccp_lattice_agrees (sccp_trace_at fn bb v.vs_inst_idx) v` by
    (simp[sccp_lattice_agrees_def,sccp_transfer_executable] >>
     `sccp_values_agree (sccp_transfer_inst fn i (sccp_trace_at fn bb s.vs_inst_idx)).sl_vals u` by
       (irule sccp_transfer_values_agree >> fs[sccp_lattice_agrees_def] >> metis_tac[]) >>
     fs[sccp_values_agree_def,Abbr `v`,sccp_lattice_agrees_def] >>
     metis_tac[sccp_transfer_executable]) >>
  `phi_prefix_length bb.bb_instructions < v.vs_inst_idx` by (fs[] >> decide_tac) >>
  qpat_x_assum `!m. m < n ==> _`
    (qspec_then `LENGTH bb.bb_instructions - v.vs_inst_idx` mp_tac) >>
  impl_tac >- decide_tac >>
  disch_then (qspecl_then [`v`,`N`] mp_tac) >>
  simp[DECIDE ``a < b ==> a <= b:num /\ b <> a``] >> fs[] >> metis_tac[]
QED

Triviality sccp_trace_blocks_rooted:
  !fuel s R p d. wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\
    sccp_state_agrees fn s /\
    ^(rooted_bottom ``(entry_roots fn s R).re_vars``
                    (sccp_at ``s.vs_current_bb`` ``0n``)) ==>
    sccp_visits_bottom fn R (frame_visits p (trace_blocks p d fuel X fn s))
Proof
  Induct >- simp[trace_blocks_zero,frame_visits_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks`
  >- (PURE_ONCE_REWRITE_TAC [cj 3 dftGasFromListTraceDefsTheory.trace_defs] >>
      simp[frame_visits_def]) >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` >>
  reverse (qspecl_then [`s`,`bb.bb_instructions`] strip_assume_tac eval_phis_ok_or_error_defs)
  >- (PURE_ONCE_REWRITE_TAC [cj 3 dftGasFromListTraceDefsTheory.trace_defs] >>
      simp[frame_visits_def]) >>
  rename1 `eval_phis s bb.bb_instructions = OK u` >>
  qabbrev_tac `idx = phi_prefix_length bb.bb_instructions` >>
  qabbrev_tac `v = u with vs_inst_idx := idx` >>
  `v.vs_current_bb = s.vs_current_bb /\ v.vs_prev_bb = s.vs_prev_bb /\ v.vs_inst_idx = idx` by
    (simp[Abbr `v`] >> metis_tac[eval_phis_preserves_current_bb,frameCfgBoundaryTheory.eval_phis_prev_bb]) >>
  `bb.bb_label = s.vs_current_bb /\ MEM bb fn.fn_blocks` by
    metis_tac[lookup_block_label,lookup_block_MEM] >>
  `MEM s.vs_current_bb (cfg_analyze fn).cfg_dfs_pre /\
    sccp_lattice_agrees (sccp_trace_at fn bb 0) u` by fs[sccp_state_agrees_def] >>
  `sccp_trace_at fn bb idx = sccp_trace_at fn bb 0` by
    (irule sccp_phi_prefix_df_eq >> simp[Abbr `idx`]) >>
  `sccp_lattice_agrees (sccp_trace_at fn bb idx) v` by
    (simp[sccp_lattice_agrees_def,sccp_values_agree_def,Abbr `v`] >>
     metis_tac[sccp_lattice_agrees_def,sccp_values_agree_def]) >>
  `sccp_enter_roots fn bb v R = entry_roots fn s R` by
    simp[entry_roots_def,Abbr `idx`] >>
  `lookup_block v.vs_current_bb fn.fn_blocks = SOME bb` by simp[] >>
  qspecl_then [`LENGTH bb.bb_instructions - idx`,`v`,`R`] mp_tac
    (Q.INST [`d` |-> `SUC d`] sccp_trace_block_rooted) >>
  qunabbrev_tac `idx` >>
  impl_tac >- (simp[] >> metis_tac[]) >> strip_tac >>
  `frame_visits p (trace_blocks p d (SUC fuel) X fn s) =
    frame_visits p (trace_block p (SUC d) fuel X fn bb v) ++
    (case exec_block fuel X bb v of
       OK w => if w.vs_halted then [] else frame_visits p (trace_blocks p (SUC d) fuel X fn w)
     | _ => [])` by (irule fmp_dyn_trace_blocks_entered >> simp[Abbr `v`] >> metis_tac[]) >>
  pop_assum (fn th => REWRITE_TAC [th,sccp_visits_bottom_append]) >>
  conj_tac
  >- (qpat_assum `sccp_visits_bottom fn R _` (ACCEPT_TAC o CONV_RULE (DEPTH_CONV BETA_CONV))) >>
  qpat_x_assum `!s R p d. _ ==> _` (fn ih =>
    Cases_on `exec_block fuel X bb v` >> fs[] >> ASSUME_TAC ih) >>
  rename1 `run_block_non_phis fuel X bb v = OK w` >>
  Cases_on `w.vs_halted` >> simp[] >>
  `run_block fuel X bb s = OK w` by simp[run_block_def,Abbr `v`] >>
  `bb_well_formed bb /\ EVERY inst_wf bb.bb_instructions` by
    metis_tac[wf_function_bb_well_formed,fn_inst_wf_every_bb] >>
  `!i. i < LENGTH bb.bb_instructions - 1 ==> ~is_terminator (EL i bb.bb_instructions).inst_opcode` by
    (rpt strip_tac >> `i < LENGTH bb.bb_instructions` by decide_tac >> fs[bb_well_formed_def] >>
     `i = PRE (LENGTH bb.bb_instructions)` by metis_tac[] >> decide_tac) >>
  `w.vs_prev_bb = SOME s.vs_current_bb /\ MEM w.vs_current_bb (bb_succs bb)` by
    metis_tac[run_block_ok_prev_bb_exact,run_block_current_bb_in_succs,bb_well_formed_def] >>
  `MEM s.vs_current_bb (cfg_preds_of (cfg_analyze fn) w.vs_current_bb)` by
    metis_tac[bb_succs_in_cfg_succs,cfg_edge_symmetry_uncond,wf_function_def] >>
  `sccp_state_agrees fn w` by metis_tac[sccp_state_agrees_step] >>
  qabbrev_tac `N = FOLDL visit_step R (frame_visits p (trace_block p (SUC d) fuel X fn bb v))` >>
  qpat_x_assum `!s R p d. _ ==> _` (qspecl_then [`w`,`N`,`p`,`SUC d`] mp_tac) >>
  impl_tac
  >- (simp[] >>
      `fn_cfg_edge fn s.vs_current_bb w.vs_current_bb` by
        (simp[fn_cfg_edge_def] >> metis_tac[]) >>
      `?sb. lookup_block w.vs_current_bb fn.fn_blocks = SOME sb` by
        metis_tac[fn_cfg_edge_target_block] >>
      mp_tac (Q.INST [`lbl` |-> `w.vs_current_bb`,`bb` |-> `sb`] sccp_rooted_bottom) >>
      simp[entry_roots_def] >> impl_tac >- fs[sccp_state_agrees_def] >>
      disch_then (mp_tac o cj 2) >>
      disch_then (qspecl_then [`s.vs_current_bb`,`bb`,`N.re_vars`] mp_tac) >>
      fs[] >> metis_tac[]) >>
  disch_then (ACCEPT_TAC o CONV_RULE (DEPTH_CONV BETA_CONV))
QED

Theorem sccp_function_visits_rooted:
  wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\ fn_entry_state fn s ==>
  sccp_visits_bottom fn empty_roots (frame_visits [] (trace_function fuel X fn s))
Proof
  strip_tac >>
  `!is. phis_roots NONE (FEMPTY : (string,num # num) fmap) is = FEMPTY` by
    (Induct >> simp[phis_roots_def,phi_root_def] >>
     Cases_on `h.inst_outputs` >> simp[set_prov_def]) >>
  `fn_entry_label fn = SOME s.vs_current_bb /\
    s with <|vs_current_bb := s.vs_current_bb; vs_inst_idx := 0|> = s /\
    s.vs_prev_bb = NONE /\ FDOM s.vs_vars = {}` by
    fs[fn_entry_state_def,venom_state_component_equality] >>
  simp[trace_function_def] >>
  qspecl_then [`fuel`,`s`,`empty_roots`,`[]`,`0`] mp_tac sccp_trace_blocks_rooted >>
  simp[] >> impl_tac
  >- (conj_tac >- metis_tac[sccp_state_agrees_entry] >>
      simp[entry_roots_def,empty_roots_def] >> CASE_TAC >> simp[]) >>
  disch_then ACCEPT_TAC
QED

Triviality sccp_subst_eval:
  sccp_values_agree vals s /\ ( !v. op = Var v ==> v IN FDOM s.vs_vars) ==>
  eval_operand (const_subst_op vals op) s = eval_operand op s
Proof
  Cases_on `op` >> simp[const_subst_op_def] >> strip_tac >>
  rename1 `v IN FDOM s.vs_vars` >>
  Cases_on `const_lookup vals v` >> simp[eval_operand_def,lookup_var_def] >>
  fs[sccp_values_agree_def,flookup_thm] >>
  first_x_assum (qspec_then `v` mp_tac) >> simp[sccp_value_agrees_def]
QED

Triviality sccp_subst_root:
  ^(rooted_bottom ``G : string |-> num # num`` ``lat:sccp_lattice``) ==>
  op_root G (const_subst_op lat.sl_vals op) = op_root G op
Proof
  Cases_on `op` >> simp[op_root_def,const_subst_op_def] >> strip_tac >>
  CASE_TAC >> simp[op_root_def] >>
  rename1 `const_lookup lat.sl_vals v = CL_Const _` >>
  Cases_on `FLOOKUP G v` >> fs[] >>
  first_x_assum (qspec_then `v` mp_tac) >> simp[]
QED

Triviality sccp_subst_gen_step:
  sccp_values_agree lat.sl_vals s /\
  (!v. MEM (Var v) i.inst_operands ==> v IN FDOM s.vs_vars) /\
  ^(rooted_bottom ``R.re_vars`` ``lat:sccp_lattice``) ==>
  gen_step (i with inst_operands := MAP (const_subst_op lat.sl_vals) i.inst_operands) s R =
    gen_step i s R
Proof
  strip_tac >>
  `!op. MEM op i.inst_operands ==> eval_operand (const_subst_op lat.sl_vals op) s = eval_operand op s` by
    (rpt strip_tac >> irule sccp_subst_eval >> metis_tac[]) >>
  `!op. op_root R.re_vars (const_subst_op lat.sl_vals op) = op_root R.re_vars op` by
    (gen_tac >> irule sccp_subst_root >> metis_tac[]) >>
  simp[gen_step_def,dyn_alloc_site_def,gen_derived_root_def] >>
  Cases_on `i.inst_operands` >> simp[] >> Cases_on `t` >> simp[] >>
  Cases_on `t'` >> fs[]
QED

Triviality sccp_gen_step_agree:
  inst_wf i /\ sccp_values_agree lat.sl_vals s /\
  (i.inst_opcode <> PHI ==> !v. MEM (Var v) i.inst_operands ==> v IN FDOM s.vs_vars) /\
  ^(rooted_bottom ``R.re_vars`` ``lat:sccp_lattice``) ==>
  gen_step (sccp_inst lat.sl_vals i) s R = gen_step i s R
Proof
  strip_tac >> Cases_on `i.inst_opcode = PHI` >> simp[sccp_inst_def] >>
  `gen_step (i with inst_operands := MAP (const_subst_op lat.sl_vals) i.inst_operands) s R =
    gen_step i s R` by (irule sccp_subst_gen_step >> metis_tac[]) >>
  BasicProvers.EVERY_CASE_TAC >> simp[] >>
  gvs[gen_step_def,dyn_alloc_site_def,gen_derived_root_def,mk_nop_inst_def,inst_wf_def,set_prov_def]
QED

Triviality sccp_phi_prefix:
  TAKE (phi_prefix_length (sccp_transform_block f bb).bb_instructions)
       (sccp_transform_block f bb).bb_instructions =
  TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions
Proof
  simp[sccp_transform_block_def,sccp_analysis_block_phi_prefix_length] >>
  simp[LIST_EQ_REWRITE,LENGTH_TAKE_EQ,sccp_bt_length,phi_prefix_length_le,EL_TAKE] >>
  rpt strip_tac >>
  rename1 `k < phi_prefix_length bb.bb_instructions` >>
  `k < LENGTH bb.bb_instructions` by
    (mp_tac (Q.SPEC `bb.bb_instructions` phi_prefix_length_le) >> decide_tac) >>
  `(EL k bb.bb_instructions).inst_opcode = PHI` by metis_tac[phi_prefix_length_el_phi] >>
  simp[sccp_bt_el,sccp_inst_phi_identity]
QED

Triviality sccp_aligned_visit_roots:
  sccp_aligned_visit f (e,g,i,s) (d,h,j,t) ==>
  visit_roots R (e,g,i,s) = visit_roots R (d,h,j,t)
Proof
  strip_tac >> gvs[] >>
  Cases_on `sccp_function f`
  >- simp[sccp_fn_def,visit_roots_def,block_entry_visit_def,entry_roots_def] >>
  `lookup_block s.vs_current_bb (sccp_fn f).fn_blocks = SOME (sccp_transform_block f bb)` by
    (drule lookup_block_sccp_fn_some >> simp[]) >>
  simp[visit_roots_def,block_entry_visit_def,entry_roots_def] >>
  `phi_prefix_length (sccp_transform_block f bb).bb_instructions = phi_prefix_length bb.bb_instructions` by
    simp[sccp_transform_block_def,sccp_analysis_block_phi_prefix_length] >>
  PURE_ONCE_REWRITE_TAC [phis_roots_take_prefix] >>
  simp[sccp_phi_prefix]
QED

Triviality sccp_aligned_visit_step:
  sccp_aligned_visit fn (e,g,i,s) (d,h,j,t) /\
  ^(rooted_bottom ``(visit_roots R (e,g,i,s)).re_vars``
    (sccp_at ``s.vs_current_bb`` ``s.vs_inst_idx``)) ==>
  visit_step R (e,g,i,s) = visit_step R (d,h,j,t)
Proof
  strip_tac >> drule sccp_aligned_visit_roots >>
  disch_then (qspec_then `R` (fn th => PURE_REWRITE_TAC [visit_step_def,GSYM th])) >>
  gvs[] >> irule EQ_SYM >> irule sccp_gen_step_agree >>
  fs[sccp_lattice_agrees_def] >> metis_tac[lookup_block_label]
QED

Triviality sccp_aligned_roots_prefix:
  !xs ys R. LIST_REL (sccp_aligned_visit fn) xs ys /\ sccp_visits_bottom fn R xs ==>
    !k. k < LENGTH xs ==>
      visit_roots (FOLDL visit_step R (TAKE k xs)) (EL k xs) =
      visit_roots (FOLDL visit_step R (TAKE k ys)) (EL k ys)
Proof
  Induct >- simp[] >> gen_tac >> Cases >- simp[] >>
  gen_tac >> rename1 `LIST_REL (sccp_aligned_visit fn) (x::xs) (y::ys)` >>
  PairCases_on `x` >> PairCases_on `y` >>
  ONCE_REWRITE_TAC [sccp_visits_bottom_cons] >> simp[] >> rpt strip_tac >>
  Cases_on `k`
  >- (simp[] >> irule sccp_aligned_visit_roots >> simp[] >> qexists_tac `bb` >> gvs[]) >>
  `visit_step R ((x0,x1,x2),x3,x4,x5) = visit_step R ((y0,y1,y2),y3,y4,y5)` by
    (irule sccp_aligned_visit_step >> gvs[] >> qexists_tac `bb` >> simp[]) >>
  simp_tac (srw_ss()) [TAKE_def] >>
  first_x_assum (qspecl_then [`ys`,`visit_step R ((x0,x1,x2),x3,x4,x5)`] mp_tac) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qspec_then `n` mp_tac) >> simp[] >> gvs[]
QED

Theorem sccp_function_visits_roots_eq:
  wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\
  sccp_function fn = SOME g /\ fn_entry_state fn s /\
  k < LENGTH (frame_visits [] (trace_function fuel X fn s)) ==>
  roots_at (frame_visits [] (trace_function fuel X fn s)) k =
  roots_at (frame_visits [] (trace_function fuel X g s)) k
Proof
  strip_tac >> simp[roots_at_def] >>
  irule sccp_aligned_roots_prefix >>
  simp[] >> metis_tac[sccp_function_visits_align,sccp_function_visits_rooted]
QED

Triviality sccp_inst_ranges_eq:
  inst_wf i /\ i.inst_opcode <> DRET /\ sccp_values_agree vals s /\
  (i.inst_opcode <> PHI ==> !v. MEM (Var v) i.inst_operands ==> v IN FDOM s.vs_vars) ==>
  inst_mem_ranges (sccp_inst vals i) s = inst_mem_ranges i s
Proof
  strip_tac >> Cases_on `i.inst_opcode = PHI` >> simp[sccp_inst_def] >>
  `inst_mem_ranges (i with inst_operands := MAP (const_subst_op vals) i.inst_operands) s =
    inst_mem_ranges i s` by
    (mp_tac (Q.INST [`f` |-> `const_subst_op vals`,`t` |-> `s`] keep2_ranges_map) >>
     simp[const_subst_op_def,inst_mem_ranges_def] >>
     impl_tac >- (rpt strip_tac >> irule sccp_subst_eval >> metis_tac[]) >>
     simp[]) >>
  BasicProvers.EVERY_CASE_TAC >> simp[] >>
  gvs[inst_mem_ranges_def,source_memory_read_ranges_def,source_memory_write_ranges_def,mk_nop_inst_def]
QED

Triviality sccp_inst_invoke_args:
  j = sccp_inst vals i /\ sccp_values_agree vals s /\
  (i.inst_opcode <> PHI ==> !v. MEM (Var v) i.inst_operands ==> v IN FDOM s.vs_vars) /\
  j.inst_opcode = INVOKE /\ decode_invoke j = SOME (nm,ops) /\
  eval_operands ops s = SOME args ==>
  i.inst_opcode = INVOKE /\
  (?src. decode_invoke i = SOME (nm,src) /\ eval_operands src s = SOME args)
Proof
  strip_tac >>
  `i.inst_opcode = INVOKE /\
    j = i with inst_operands := MAP (const_subst_op vals) i.inst_operands` by
    (Cases_on `i.inst_opcode = INVOKE` >> gvs[sccp_inst_def] >>
     BasicProvers.EVERY_CASE_TAC >> gvs[mk_nop_inst_def]) >>
  gvs[sccp_inst_def,decode_invoke_def] >>
  Cases_on `i.inst_operands` >> fs[] >>
  rename1 `i.inst_operands = hd::src` >> Cases_on `hd` >>
  fs[const_subst_op_def,AllCaseEqs()] >>
  qspecl_then [`src`] mp_tac (Q.INST [`f` |-> `const_subst_op vals`,`t` |-> `s`] ae_eval_operands_map) >>
  impl_tac >- (rpt strip_tac >> irule sccp_subst_eval >> metis_tac[]) >>
  simp[]
QED

Theorem sccp_aligned_access:
  sccp_aligned_visit f (e,g,i,s) (d,h,j,t) /\ i.inst_opcode <> DRET ==>
  inst_mem_ranges j t = inst_mem_ranges i s /\ t.vs_initial_fmp = s.vs_initial_fmp /\
  (j.inst_opcode = INVOKE ==>
    !nm ops args callee cs.
      decode_invoke j = SOME (nm,ops) /\ eval_operands ops t = SOME args /\
      setup_callee callee args t = SOME cs ==>
      i.inst_opcode = INVOKE /\
      ?src. decode_invoke i = SOME (nm,src) /\ eval_operands src s = SOME args /\
            setup_callee callee args s = SOME cs)
Proof
  strip_tac >> gvs[sccp_lattice_agrees_def] >> conj_tac
  >- (irule sccp_inst_ranges_eq >> simp[]) >>
  rpt strip_tac >> metis_tac[sccp_inst_invoke_args]
QED

Triviality sccp_block_input_in_scope:
  lookup_block lbl src.fn_blocks = SOME bb /\ MEM i bb.bb_instructions /\
  MEM (Var v) i.inst_operands ==> MEM v (fn_ir_vars src)
Proof
  strip_tac >> simp[fn_ir_vars_member] >> qexistsl_tac [`bb`,`i`] >>
  simp[] >> metis_tac[operand_var_in_inst_uses,lookup_block_MEM]
QED

Triviality sccp_inst_map_or_control:
  sccp_inst vals i = i with inst_operands := MAP (const_subst_op vals) i.inst_operands \/
  MEM (sccp_inst vals i).inst_opcode [PHI; JMP; NOP]
Proof
  simp[sccp_inst_def] >> BasicProvers.EVERY_CASE_TAC >> simp[mk_nop_inst_def]
QED

(* Two admitted statements for the SCCP late visit map (position 41), typed by
   the road by hand.  Held family: cite them by name as fixed statements; do
   not open, restate, weaken, strengthen or prove them, and do not reason
   about either visit kind beyond citing.  A consumer that needs more than
   these two give: one line to the road, nothing typed around it. *)
Overload sccp_rf_op[local] = ``\lat op.
  if lat.sl_executable then const_subst_op lat.sl_vals op else op``

Overload sccp_rf_inst[local] = ``\lat i.
  if lat.sl_executable then sccp_inst lat.sl_vals i else i``

Triviality sccp_rf_step:
  (sccp_rf_inst lat i).inst_outputs = i.inst_outputs /\
  step_back_assign i op = SOME src ==>
  step_back_assign (sccp_rf_inst lat i) (sccp_rf_op (sccp_transfer_inst fn i lat) op) =
    SOME (sccp_rf_op lat src)
Proof
  strip_tac >> Cases_on `lat.sl_executable` >> fs[sccp_transfer_executable] >>
  Cases_on `op` >> gvs[step_back_assign_def,const_subst_op_def] >>
  rename1 `const_lookup (sccp_transfer_inst fn i lat).sl_vals v` >>
  Cases_on `MEM v i.inst_outputs`
  >- (gvs[AllCaseEqs(),LENGTH_EQ_NUM_compute] >>
      simp[sccp_transfer_inst_def,is_terminator_def,sccp_inst_def,const_lookup_def,FLOOKUP_UPDATE] >>
      rename1 `i.inst_operands = [arg]` >> Cases_on `arg` >>
      simp[const_eval_operand_def,const_subst_op_def,step_back_assign_def] >>
      BasicProvers.EVERY_CASE_TAC >> gvs[step_back_assign_def,const_subst_op_def]) >>
  `const_lookup (sccp_transfer_inst fn i lat).sl_vals v = const_lookup lat.sl_vals v` by
    simp[const_lookup_def,sccp_transfer_non_output_flookup] >>
  fs[] >> BasicProvers.EVERY_CASE_TAC >> gvs[step_back_assign_def,const_subst_op_def]
QED

Triviality sccp_rf_trace_step:
  wf_function fn /\ lookup_block bb.bb_label fn.fn_blocks = SOME bb /\
  n < LENGTH bb.bb_instructions ==>
  sccp_trace_at fn bb (SUC n) =
    sccp_transfer_inst fn (EL n bb.bb_instructions) (sccp_trace_at fn bb n)
Proof
  strip_tac >>
  qabbrev_tac `fold = df_fold_block Forward (sccp_transfer_inst fn) bb.bb_label
    bb.bb_instructions (sccp_joined fn (sccp_df_analyze fn) bb.bb_label)` >>
  PairCases_on `fold` >>
  drule_all sccp_analysis_fold_submap >>
  qpat_assum `Abbrev ((_,_) = _)`
    (fn th => PURE_REWRITE_TAC[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th),pairTheory.SND]) >>
  strip_tac >> qpat_x_assum `Abbrev ((_,_) = _)`
    (mp_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  PURE_REWRITE_TAC[df_fold_block_def,direction_case_def] >>
  disch_then (strip_assume_tac o SIMP_RULE (srw_ss()) [] o MATCH_MP df_fold_forward_at o SYM) >>
  `!k. k <= LENGTH bb.bb_instructions ==>
    sccp_trace_at fn bb k = THE (FLOOKUP fold1 (bb.bb_label,k))` by
    (Cases >> strip_tac
     >- (fs[df_at_def,SUBMAP_FLOOKUP_EQN] >> res_tac >> fs[]) >>
     rename1 `SUC k <= LENGTH bb.bb_instructions` >>
     qpat_x_assum `!i. i < _ ==> FLOOKUP _ _ = _` (qspec_then `k` mp_tac) >>
     simp[] >> strip_tac >> fs[df_at_def,SUBMAP_FLOOKUP_EQN] >> res_tac >> fs[]) >>
  fs[] >> metis_tac[DECIDE ``n < m ==> SUC n <= m /\ n <= m``]
QED

Overload sccp_rf_image[local] = ``\fn bb.
  MAPi (\n. sccp_rf_inst (sccp_trace_at fn bb n)) bb.bb_instructions``

Triviality sccp_rf_step_at:
  wf_function fn /\ fn_inst_wf fn /\ lookup_block bb.bb_label fn.fn_blocks = SOME bb /\
  n < LENGTH bb.bb_instructions /\ step_back_assign (EL n bb.bb_instructions) op = SOME src ==>
  step_back_assign (EL n (sccp_rf_image fn bb)) (sccp_rf_op (sccp_trace_at fn bb (SUC n)) op) =
    SOME (sccp_rf_op (sccp_trace_at fn bb n) src)
Proof
  strip_tac >> drule_all sccp_rf_trace_step >> disch_then SUBST1_TAC >> simp[] >>
  irule sccp_rf_step >> simp[] >> mp_tac
    (Q.INST [`inst` |-> `EL n bb.bb_instructions`,`idx` |-> `n`] sccp_rewrite_form) >>
  impl_tac >- metis_tac[MEM_fn_insts,lookup_block_MEM,EL_MEM] >> simp[]
QED

Triviality sccp_rf_same_after:
  wf_function fn /\ fn_inst_wf fn /\ lookup_block bb.bb_label fn.fn_blocks = SOME bb ==>
  !n p q. n <= LENGTH bb.bb_instructions /\
    same_after_assigns (REVERSE (TAKE n bb.bb_instructions)) p q ==>
    same_after_assigns (REVERSE (TAKE n (sccp_rf_image fn bb)))
      (sccp_rf_op (sccp_trace_at fn bb n) p) (sccp_rf_op (sccp_trace_at fn bb n) q)
Proof
  strip_tac >> Induct >- simp[same_after_assigns_def] >> rpt gen_tac >> strip_tac >>
  `n < LENGTH bb.bb_instructions` by decide_tac >>
  qpat_x_assum `same_after_assigns _ _ _` mp_tac >>
  simp[SIMP_RULE std_ss [GSYM arithmeticTheory.ADD1] TAKE_EL_SNOC,
    SNOC_APPEND,REVERSE_APPEND,same_after_assigns_def] >>
  Cases_on `p = q` >> simp[] >>
  Cases_on `step_back_assign (EL n bb.bb_instructions) p` >>
  Cases_on `step_back_assign (EL n bb.bb_instructions) q` >> simp[] >> strip_tac >>
  rename1 `step_back_assign (EL n bb.bb_instructions) p = SOME a` >>
  rename1 `step_back_assign (EL n bb.bb_instructions) q = SOME b` >>
  `step_back_assign (EL n (sccp_rf_image fn bb))
     (sccp_rf_op (sccp_trace_at fn bb (SUC n)) p) = SOME (sccp_rf_op (sccp_trace_at fn bb n) a) /\
   step_back_assign (EL n (sccp_rf_image fn bb))
     (sccp_rf_op (sccp_trace_at fn bb (SUC n)) q) = SOME (sccp_rf_op (sccp_trace_at fn bb n) b)` by
    (conj_tac >> irule sccp_rf_step_at >> simp[]) >>
  `EL n (sccp_rf_image fn bb) = sccp_rf_inst (sccp_trace_at fn bb n) (EL n bb.bb_instructions)` by simp[] >>
  fs[] >> metis_tac[]
QED

Triviality sccp_rf_resolve:
  wf_function fn /\ fn_inst_wf fn /\ lookup_block bb.bb_label fn.fn_blocks = SOME bb ==>
  !n l op. l <= n /\ n <= LENGTH bb.bb_instructions /\
    EVERY (\i. i.inst_opcode = ASSIGN) (DROP l (TAKE n bb.bb_instructions)) ==>
  resolve_block_assigns (REVERSE (DROP l (TAKE n (sccp_rf_image fn bb))))
    (sccp_rf_op (sccp_trace_at fn bb n) op) =
  sccp_rf_op (sccp_trace_at fn bb l)
    (resolve_block_assigns (REVERSE (DROP l (TAKE n bb.bb_instructions))) op)
Proof
  strip_tac >> Induct >- simp[resolve_block_assigns_def] >> rpt gen_tac >> strip_tac >>
  Cases_on `l = SUC n` >- simp[DROP_TAKE,resolve_block_assigns_def] >>
  `l <= n /\ n < LENGTH bb.bb_instructions` by decide_tac >>
  `!xs:instruction list. n < LENGTH xs ==>
    DROP l (TAKE (SUC n) xs) = DROP l (TAKE n xs) ++ [EL n xs]` by
    simp[SIMP_RULE std_ss [GSYM arithmeticTheory.ADD1] TAKE_EL_SNOC,
      SNOC_APPEND,DROP_APPEND1,LENGTH_TAKE] >>
  qabbrev_tac `i = EL n bb.bb_instructions` >>
  qabbrev_tac `j = EL n (sccp_rf_image fn bb)` >>
  `DROP l (TAKE (SUC n) bb.bb_instructions) = DROP l (TAKE n bb.bb_instructions) ++ [i] /\
   DROP l (TAKE (SUC n) (sccp_rf_image fn bb)) = DROP l (TAKE n (sccp_rf_image fn bb)) ++ [j]` by
    (qpat_x_assum `!xs:instruction list. _ ==> DROP _ _ = _` (fn th =>
      mp_tac (Q.SPEC `bb.bb_instructions` th) >> mp_tac (Q.SPEC `sccp_rf_image fn bb` th)) >>
     simp[Abbr `i`,Abbr `j`]) >>
  `i.inst_opcode = ASSIGN /\ inst_wf i` by
    (fs[EVERY_APPEND,Abbr `i`] >> metis_tac[fn_inst_wf_every_bb,lookup_block_MEM,EVERY_EL]) >>
  `j = sccp_rf_inst (sccp_trace_at fn bb n) i` by simp[Abbr `i`,Abbr `j`] >>
  `j.inst_opcode = ASSIGN /\ inst_wf j` by
    (qpat_x_assum `j = _` SUBST1_TAC >> qpat_x_assum `inst_wf i` mp_tac >>
     Cases_on `(sccp_trace_at fn bb n).sl_executable` >> simp[sccp_inst_def,inst_wf_def]) >>
  mp_tac ae_rf_resolve_step >> impl_tac >- simp[] >> strip_tac >>
  mp_tac (Q.INST [`i` |-> `j`,`op` |-> `sccp_rf_op (sccp_trace_at fn bb (SUC n)) op`]
    ae_rf_resolve_step) >> impl_tac >- simp[] >> strip_tac >>
  `step_back_assign j (sccp_rf_op (sccp_trace_at fn bb (SUC n)) op) =
    SOME (sccp_rf_op (sccp_trace_at fn bb n) a)` by
    (qunabbrev_tac `j` >> irule sccp_rf_step_at >> fs[Abbr `i`]) >>
  qpat_x_assum `j = sccp_rf_inst _ _` (fn th => fs[GSYM th,REVERSE_APPEND,EVERY_APPEND]) >>
  metis_tac[]
QED

Triviality sccp_rf_operand_map:
  MEM i.inst_opcode [ASSIGN; RETURNDATACOPY; REVERT] ==>
  sccp_rf_inst lat i = i with inst_operands := MAP (sccp_rf_op lat) i.inst_operands
Proof
  simp[] >> Cases_on `lat.sl_executable` >> strip_tac >> simp[sccp_inst_def] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[]
QED

Triviality sccp_rf_pair:
  wf_function fn /\ fn_inst_wf fn /\ lookup_block bb.bb_label fn.fn_blocks = SOME bb /\
  bb'.bb_instructions = sccp_rf_image fn bb /\ revert_forward_pair bb i j ==>
  revert_forward_pair bb' i j
Proof
  strip_tac >> drule revert_forward_pair_split >> strip_tac >>
  `i < j /\ j < LENGTH bb.bb_instructions /\ EL i bb.bb_instructions = a /\
   EL j bb.bb_instructions = b /\ TAKE i bb.bb_instructions = pre /\
   DROP (SUC i) (TAKE j bb.bb_instructions) = mid` by
    (simp[EL_APPEND,TAKE_APPEND,TAKE_LENGTH_TOO_LONG,DROP_APPEND] >>
     `LENGTH pre + SUC (LENGTH mid) - LENGTH pre = SUC (LENGTH mid)` by decide_tac >>
     simp[TAKE_LENGTH_TOO_LONG,DROP_LENGTH_TOO_LONG]) >>
  qabbrev_tac `ys = sccp_rf_image fn bb` >>
  qabbrev_tac `ms = DROP (SUC i) (TAKE j ys)` >>
  `j < LENGTH ys /\ i < LENGTH (TAKE j ys)` by fs[Abbr `ys`] >>
  `EL i ys = a with inst_operands := MAP (sccp_rf_op (sccp_trace_at fn bb i)) a.inst_operands /\
   EL j ys = b with inst_operands := MAP (sccp_rf_op (sccp_trace_at fn bb j)) b.inst_operands` by
    simp[Abbr `ys`,sccp_rf_operand_map] >>
  `EVERY (\k. k.inst_opcode = ASSIGN) ms` by
    (qpat_x_assum `bb.bb_instructions = _ ++ _` (K ALL_TAC) >>
     qpat_x_assum `i = LENGTH pre` (K ALL_TAC) >> qpat_x_assum `j = LENGTH pre + _` (K ALL_TAC) >>
     qunabbrev_tac `ms` >> simp[EVERY_EL,EL_DROP,EL_TAKE,LENGTH_DROP] >> rpt strip_tac >>
     rename1 `(EL (n + SUC _) ys).inst_opcode` >>
     `n + SUC i < j /\ n + SUC i < LENGTH bb.bb_instructions` by
       (fs[LENGTH_TAKE_EQ] >> decide_tac) >>
     `n < LENGTH mid /\ EL n mid = EL (n + SUC i) bb.bb_instructions` by
       (qpat_x_assum `DROP (SUC i) (TAKE j _) = mid` (fn th => REWRITE_TAC [GSYM th]) >>
        simp[EL_DROP,EL_TAKE,LENGTH_DROP,LENGTH_TAKE] >> decide_tac) >>
     `(EL (n + SUC i) bb.bb_instructions).inst_opcode = ASSIGN` by
       (qpat_x_assum `EVERY _ mid` (qspec_then `n` mp_tac o REWRITE_RULE [EVERY_EL]) >> simp[]) >>
     simp[Abbr `ys`,EL_DROP,EL_TAKE,sccp_rf_operand_map]) >>
  `a.inst_outputs = []` by
    (`inst_wf a` by metis_tac[fn_inst_wf_every_bb,lookup_block_MEM,EVERY_EL,DECIDE ``i < j /\ j < n ==> i < n``] >>
     qpat_x_assum `inst_wf a` mp_tac >> simp[inst_wf_def]) >>
  `!op. sccp_rf_op (sccp_trace_at fn bb (SUC i)) op = sccp_rf_op (sccp_trace_at fn bb i) op` by
    (gen_tac >> mp_tac (Q.INST [`n` |-> `i`,`src` |-> `op`] sccp_rf_step_at) >>
     simp[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] (ASSUME ``Abbrev (ys = sccp_rf_image fn bb)``))] >>
     `!k op. k.inst_outputs = [] ==> step_back_assign k op = SOME op` by
       (gen_tac >> Cases >> simp[step_back_assign_def]) >>
     simp[sccp_rf_operand_map] >> decide_tac) >>
  `!op. resolve_block_assigns (REVERSE ms) (sccp_rf_op (sccp_trace_at fn bb j) op) =
    sccp_rf_op (sccp_trace_at fn bb i) (resolve_block_assigns (REVERSE mid) op)` by
    (mp_tac sccp_rf_resolve >> impl_tac >- simp[] >>
     disch_then (qspecl_then [`j`,`SUC i`] mp_tac) >>
     simp[Abbr `ms`,Abbr `ys`] >> fs[] >> decide_tac) >>
  `ys = TAKE i ys ++ EL i ys :: ms ++ EL j ys :: DROP (SUC j) ys` by
    (qpat_x_assum `i = LENGTH pre` (K ALL_TAC) >> qpat_x_assum `j = LENGTH pre + _` (K ALL_TAC) >>
     `i <= j` by decide_tac >>
     qpat_assum `j < LENGTH ys` (fn th =>
       GEN_REWRITE_TAC LAND_CONV empty_rewrites [GSYM (MATCH_MP TAKE_DROP_SUC th)]) >>
     qpat_assum `i < LENGTH (TAKE j ys)` (fn th => PURE_ONCE_REWRITE_TAC[GSYM (MATCH_MP TAKE_DROP_SUC th)]) >>
     simp[EL_TAKE,TAKE_TAKE_T,Abbr `ms`,APPEND_ASSOC]) >>
  mp_tac (Q.INST [`bb` |-> `bb'`,`pre` |-> `TAKE i ys`,`mid` |-> `ms`,
    `post` |-> `DROP (SUC j) ys`,`a` |-> `EL i ys`,`b` |-> `EL j ys`,
    `p` |-> `sccp_rf_op (sccp_trace_at fn bb i) p`,`src` |-> `sccp_rf_op (sccp_trace_at fn bb i) src`,
    `rds` |-> `sccp_rf_op (sccp_trace_at fn bb i) rds`,`p'` |-> `sccp_rf_op (sccp_trace_at fn bb j) p'`,
    `rds'` |-> `sccp_rf_op (sccp_trace_at fn bb j) rds'`] revert_forward_pair_segment) >>
  impl_tac >-
    (conj_tac >- (PURE_REWRITE_TAC[ASSUME ``bb'.bb_instructions = ys``] >> first_assum ACCEPT_TAC) >>
     qpat_x_assum `bb.bb_instructions = _ ++ _` (K ALL_TAC) >>
     qpat_x_assum `i = LENGTH pre` (K ALL_TAC) >> qpat_x_assum `j = LENGTH pre + _` (K ALL_TAC) >>
     `i <= LENGTH bb.bb_instructions` by decide_tac >>
     fs[] >> mp_tac sccp_rf_same_after >> impl_tac >- simp[] >>
     disch_then (fn th =>
       mp_tac (Q.SPECL [`i`,`src`,`Lit 0w`] th) >>
       mp_tac (Q.SPECL [`i`,`p`,`resolve_block_assigns (REVERSE mid) p'`] th) >>
       mp_tac (Q.SPECL [`i`,`rds`,`resolve_block_assigns (REVERSE mid) rds'`] th)) >>
     simp[Abbr `ys`,const_subst_op_def]) >>
  qpat_x_assum `i = LENGTH pre` (K ALL_TAC) >> qpat_x_assum `j = LENGTH pre + _` (K ALL_TAC) >>
  `i <= LENGTH ys /\ j <= LENGTH ys` by decide_tac >>
  `i + SUC (j - SUC i) = j` by decide_tac >> simp[Abbr `ms`,LENGTH_DROP]
QED

Theorem sccp_revert_forward_transfer:
  wf_function f /\ fn_inst_wf f /\ sccp_function f = SOME g /\ in_revert_forward f s ==>
  in_revert_forward g s
Proof
  simp[in_revert_forward_def] >> strip_tac >>
  `lookup_block s.vs_current_bb g.fn_blocks =
    SOME (bb with bb_instructions := sccp_rf_image f bb)` by
    (drule sccp_block_image >> disch_then SUBST1_TAC >> simp[lookup_block_map]) >>
  simp[revert_forward_at_def] >>
  `lookup_block bb.bb_label f.fn_blocks = SOME bb` by metis_tac[lookup_block_label] >>
  fs[revert_forward_at_def] >> qexists_tac `j`
  >- (disj1_tac >> irule sccp_rf_pair >> qexistsl_tac [`bb`,`f`] >> simp[]) >>
  disj2_tac >> irule sccp_rf_pair >> qexistsl_tac [`bb`,`f`] >> simp[]
QED

Theorem sccp_decode_read_window_image:
  sccp_function f = SOME g /\ fn_inst_wf f /\
  lookup_block lbl f.fn_blocks = SOME bb /\
  k < m /\ m < LENGTH bb.bb_instructions /\
  get_instruction bb k = SOME i /\ MEM i.inst_opcode [MLOAD; ILOAD; SHA3] /\
  (sccp_trace_at f bb k).sl_executable ==>
  ?bb'. lookup_block lbl g.fn_blocks = SOME bb' /\ bb'.bb_label = bb.bb_label /\
    LENGTH bb'.bb_instructions = LENGTH bb.bb_instructions /\
    k < m /\ m < LENGTH bb'.bb_instructions /\
    (!p. p < LENGTH bb.bb_instructions ==>
      EL p bb'.bb_instructions = sccp_rf_inst (sccp_trace_at f bb p) (EL p bb.bb_instructions)) /\
    get_instruction bb' k = SOME (sccp_inst (sccp_trace_at f bb k).sl_vals i) /\
    (sccp_inst (sccp_trace_at f bb k).sl_vals i).inst_opcode = i.inst_opcode /\
    (sccp_inst (sccp_trace_at f bb k).sl_vals i).inst_outputs = i.inst_outputs
Proof
  strip_tac >>
  `k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = i` by fs[get_instruction_def] >>
  `MEM i (fn_insts f)` by metis_tac[MEM_fn_insts,lookup_block_MEM,EL_MEM] >>
  qexists_tac `bb with bb_instructions := sccp_rf_image f bb` >>
  conj_tac
  >- (drule sccp_block_image >> disch_then SUBST1_TAC >> simp[lookup_block_map]) >>
  simp[get_instruction_def] >>
  mp_tac (Q.INST [`fn` |-> `f`, `idx` |-> `k`, `inst` |-> `i`] sccp_rewrite_form) >>
  simp[] >> strip_tac >> gvs[MEM,mk_nop_inst_def]
QED

Theorem sccp_decode_window_inst_shape:
  fn_inst_wf f /\ MEM i (fn_insts f) /\
  (pure_decode_opcode i.inst_opcode \/ i.inst_opcode = ASSERT \/
   (i.inst_opcode = NOP /\ i.inst_operands = [] /\ i.inst_outputs = [])) ==>
  (sccp_rf_inst (sccp_trace_at f bb p) i).inst_outputs = i.inst_outputs /\
  (pure_decode_opcode (sccp_rf_inst (sccp_trace_at f bb p) i).inst_opcode \/
   (sccp_rf_inst (sccp_trace_at f bb p) i).inst_opcode = ASSERT \/
   ((sccp_rf_inst (sccp_trace_at f bb p) i).inst_opcode = NOP /\
    (sccp_rf_inst (sccp_trace_at f bb p) i).inst_operands = [] /\
    (sccp_rf_inst (sccp_trace_at f bb p) i).inst_outputs = []))
Proof
  strip_tac >>
  `~is_terminator i.inst_opcode` by
    (mp_tac (Q.INST [`op` |-> `i.inst_opcode`] decodeAbortDefsTheory.read_window_opcode_facts) >>
     simp[MEM]) >>
  mp_tac (Q.INST [`fn` |-> `f`, `idx` |-> `p`, `inst` |-> `i`] sccp_rewrite_form) >>
  simp[] >> strip_tac >> gvs[is_terminator_def,mk_nop_inst_def]
QED

(* Place beside decodeAbortDefsTheory.pure_decode_run_first_fault_prefix on integration. *)
Theorem pure_decode_run_take_mono:
  !xs m n s. pure_decode_run (TAKE m xs) s /\ m <= n ==> pure_decode_run (TAKE n xs) s
Proof
  rpt strip_tac >> irule decodeAbortDefsTheory.pure_decode_take_prefix >>
  qexists_tac `m` >> simp[TAKE_TAKE_T]
QED

Triviality sccp_decode_base_correct:
  inst_wf i /\ i.inst_opcode <> INVOKE /\ sccp_values_agree vals s /\
  (!v. MEM (Var v) i.inst_operands ==> v IN FDOM s.vs_vars) ==>
  step_inst_base (sccp_inst vals i) s = step_inst_base i s
Proof
  strip_tac >>
  `(sccp_inst vals i).inst_opcode <> INVOKE` by
    (mp_tac (Q.INST [`vals` |-> `vals`, `i` |-> `i`] sccp_inst_map_or_control) >>
     simp[MEM] >> strip_tac >> fs[]) >>
  mp_tac (Q.SPECL [`vals`, `0`, `C:venom_context`, `i`, `s`] sccp_inst_step_correct_cond) >>
  impl_tac >- (simp[] >> metis_tac[sccp_agree_cond_const]) >>
  simp[step_inst_non_invoke]
QED

Triviality sccp_decode_fault_preserved:
  sccp_values_agree lat.sl_vals s /\ decode_fault_at i s ==>
  decode_fault_at (sccp_rf_inst lat i) s
Proof
  Cases_on `lat.sl_executable` >> simp[] >>
  simp[decodeAbortDefsTheory.decode_fault_at_def] >> strip_tac >>
  rename1 `i.inst_operands = [c]` >>
  `eval_operand (const_subst_op lat.sl_vals c) s = SOME 0w` by
    (`eval_operand (const_subst_op lat.sl_vals c) s = eval_operand c s` suffices_by simp[] >>
     irule sccp_subst_eval >> rpt strip_tac >> gvs[eval_operand_def,lookup_var_def,flookup_thm]) >>
  Cases_on `const_subst_op lat.sl_vals c` >>
  gvs[sccp_inst_def,decodeAbortDefsTheory.decode_fault_at_def,eval_operand_def]
QED

Triviality sccp_decode_step_vars_defined:
  inst_wf i /\ step_inst_base i s = OK u /\
  (pure_decode_opcode i.inst_opcode \/ i.inst_opcode = ASSERT \/
   (i.inst_opcode = NOP /\ i.inst_operands = [])) ==>
  !v. MEM (Var v) i.inst_operands ==> v IN FDOM s.vs_vars
Proof
  rpt strip_tac >> gvs[] >>
  irule step_inst_base_nonerr_var_fdom >> qexists_tac `i` >>
  simp[MEM] >>
  fs[decodeAbortDefsTheory.pure_decode_opcode_def,decodeAbortDefsTheory.operand_only_opcode_def,MEM]
QED

Theorem sccp_decode_suffix:
  !n k s.
    wf_function f /\ fn_inst_wf f /\ lookup_block bb.bb_label f.fn_blocks = SOME bb /\
    k + n <= LENGTH bb.bb_instructions /\
    sccp_lattice_agrees (sccp_trace_at f bb k) s /\
    pure_decode_run (TAKE n (DROP k bb.bb_instructions)) s ==>
    pure_decode_run (TAKE n (DROP k (sccp_rf_image f bb))) s
Proof
  Induct >> simp[decodeAbortDefsTheory.pure_decode_run_def] >>
  rpt gen_tac >> strip_tac >>
  `k < LENGTH bb.bb_instructions` by decide_tac >>
  qabbrev_tac `i = EL k bb.bb_instructions` >>
  qabbrev_tac `lat = sccp_trace_at f bb k` >>
  qabbrev_tac `j = sccp_rf_inst lat i` >>
  `DROP k bb.bb_instructions = i :: DROP (SUC k) bb.bb_instructions /\
   DROP k (sccp_rf_image f bb) = j :: DROP (SUC k) (sccp_rf_image f bb)` by
    (simp[Once DROP_CONS_EL,Abbr `i`] >>
     simp[Once DROP_CONS_EL,Abbr `j`,Abbr `lat`]) >>
  qpat_x_assum `pure_decode_run _ _` mp_tac >>
  simp[TAKE_def,decodeAbortDefsTheory.pure_decode_run_def] >> strip_tac
  >- metis_tac[sccp_decode_fault_preserved,sccp_lattice_agrees_def] >>
  rename1 `step_inst_base i s = OK s'` >>
  `MEM i (fn_insts f)` by (simp[Abbr `i`] >> metis_tac[MEM_fn_insts,lookup_block_MEM,EL_MEM]) >>
  `inst_wf i` by metis_tac[fn_inst_wf_def,fn_insts_mem_block] >>
  `i.inst_opcode <> INVOKE` by
    (mp_tac (Q.INST [`op` |-> `i.inst_opcode`] decodeAbortDefsTheory.read_window_opcode_facts) >>
     simp[MEM]) >>
  `(!v. MEM (Var v) i.inst_operands ==> v IN FDOM s.vs_vars)` by
    metis_tac[sccp_decode_step_vars_defined] >>
  `step_inst_base j s = OK s'` by
    (fs[Abbr `j`,sccp_lattice_agrees_def] >> metis_tac[sccp_decode_base_correct]) >>
  `sccp_trace_at f bb (SUC k) = sccp_transfer_inst f i lat` by
    (simp[Abbr `lat`,Abbr `i`] >> irule sccp_rf_trace_step >> simp[]) >>
  `sccp_values_agree (sccp_transfer_inst f i lat).sl_vals s'` by
    (mp_tac (Q.SPECL [`f`, `i`, `lat`, `0`, `C:venom_context`, `s`, `s'`]
       sccp_transfer_values_agree) >> fs[sccp_lattice_agrees_def,step_inst_non_invoke]) >>
  `pure_decode_run (TAKE n (DROP (SUC k) (sccp_rf_image f bb)))
      (s' with vs_inst_idx := SUC s.vs_inst_idx)` by
    (first_x_assum irule >> fs[sccp_lattice_agrees_def,sccp_transfer_executable,
       sccp_values_agree_def] >> decide_tac) >>
  simp[] >> disj2_tac >>
  mp_tac (Q.INST [`p` |-> `k`] sccp_decode_window_inst_shape) >>
  simp[Abbr `lat`,Abbr `j`]
QED

Theorem sccp_decode_read_successor_agrees:
  wf_function f /\ lookup_block bb.bb_label f.fn_blocks = SOME bb /\
  k < LENGTH bb.bb_instructions /\ i = EL k bb.bb_instructions /\
  MEM i.inst_opcode [MLOAD; ILOAD; SHA3] /\ inst_wf i /\ i.inst_outputs = [out] /\
  sccp_lattice_agrees (sccp_trace_at f bb k) s /\ step_inst_base i s = OK u ==>
  !v. sccp_lattice_agrees (sccp_trace_at f bb (SUC k))
    (update_var out v u with vs_inst_idx := SUC k)
Proof
  rpt strip_tac >>
  qabbrev_tac `lat = sccp_trace_at f bb k` >>
  `sccp_trace_at f bb (SUC k) = sccp_transfer_inst f i lat` by
    (simp[Abbr `lat`] >> irule sccp_rf_trace_step >> simp[]) >>
  `~is_terminator i.inst_opcode /\ i.inst_opcode <> PHI /\ i.inst_opcode <> ASSIGN /\
   i.inst_opcode <> INVOKE /\ ~is_sccp_foldable i.inst_opcode` by
    (qpat_assum `MEM i.inst_opcode _` (strip_assume_tac o REWRITE_RULE [MEM]) >>
     simp[is_terminator_def,is_sccp_foldable_def]) >>
  `sccp_values_agree (sccp_transfer_inst f i lat).sl_vals u` by
    (mp_tac (Q.SPECL [`f`, `i`, `lat`, `0`, `C:venom_context`, `s`, `u`]
       sccp_transfer_values_agree) >> fs[sccp_lattice_agrees_def,step_inst_non_invoke]) >>
  `FLOOKUP (sccp_transfer_inst f i lat).sl_vals out = SOME CL_Bottom` by
    (irule sccp_transfer_nonfoldable_bottom >> fs[sccp_lattice_agrees_def]) >>
  qpat_x_assum `i = EL k bb.bb_instructions` SUBST_ALL_TAC >>
  fs[sccp_lattice_agrees_def,sccp_transfer_executable,sccp_values_agree_def,
     update_var_def,FLOOKUP_UPDATE] >>
  rpt gen_tac >> Cases_on `x = out` >> fs[const_lookup_def,sccp_value_agrees_def]
QED

Overload sccp_keeps_var[local] = ``\lat v. sccp_rf_op lat (Var v) = Var v``

Triviality sccp_window_operands:
  inst_wf i /\
  (pure_decode_opcode i.inst_opcode \/ MEM i.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP]) ==>
  ((sccp_rf_inst lat i).inst_opcode = i.inst_opcode \/
   (i.inst_opcode = ASSERT /\ (sccp_rf_inst lat i).inst_opcode = NOP /\
    (sccp_rf_inst lat i).inst_operands = [])) /\
  (!v. MEM (Var v) (sccp_rf_inst lat i).inst_operands <=>
       MEM (Var v) i.inst_operands /\ sccp_keeps_var lat v)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> Cases_on `lat.sl_executable` >> simp[] >>
  `i.inst_opcode <> PHI /\ i.inst_opcode <> JNZ /\ i.inst_opcode <> ASSERT_UNREACHABLE` by
    (qpat_assum `pure_decode_opcode _ \/ _` strip_assume_tac >>
     fs[decodeAbortDefsTheory.pure_decode_opcode_def,decodeAbortDefsTheory.operand_only_opcode_def,MEM]) >>
  Cases_on `i.inst_opcode = ASSERT`
  >- (fs[inst_wf_def,LENGTH_EQ_NUM_compute] >>
      rename1 `i.inst_operands = [a]` >>
      qabbrev_tac `b = const_subst_op lat.sl_vals a` >>
      `!v. Var v = b <=>
        Var v = a /\ !w. const_lookup lat.sl_vals v <> CL_Const w` by
        (simp[Abbr `b`] >> metis_tac[const_subst_var_preimage]) >>
      `sccp_inst lat.sl_vals i =
        case b of Lit w => if w = 0w then i with inst_operands := [b]
                            else mk_nop_inst i
                | _ => i with inst_operands := [b]` by
        (simp[sccp_inst_def,Abbr `b`] >>
         Cases_on `const_subst_op lat.sl_vals a` >> simp[mk_nop_inst_def] >>
         IF_CASES_TAC >> gvs[]) >>
      simp[const_subst_var_preimage] >> Cases_on `b` >> fs[]
      >- (IF_CASES_TAC >> fs[mk_nop_inst_def]) >>
      metis_tac[]) >>
  simp[sccp_inst_def,MEM_MAP,const_subst_var_preimage,CONJ_COMM]
QED

Triviality sccp_window_outputs:
  fn_inst_wf f /\ lookup_block bb.bb_label f.fn_blocks = SOME bb ==>
  !p. p < LENGTH bb.bb_instructions ==>
    (EL p (sccp_rf_image f bb)).inst_outputs = (EL p bb.bb_instructions).inst_outputs
Proof
  rpt strip_tac >>
  mp_tac (Q.INST [`fn` |-> `f`, `idx` |-> `p`, `inst` |-> `EL p bb.bb_instructions`]
    sccp_rewrite_form) >>
  impl_tac >- metis_tac[MEM_fn_insts,lookup_block_MEM,EL_MEM] >> simp[]
QED

Triviality sccp_window_writes:
  fn_inst_wf f /\ lookup_block bb.bb_label f.fn_blocks = SOME bb ==>
  (writes_between (sccp_rf_image f bb) v a b <=> writes_between bb.bb_instructions v a b)
Proof
  simp[decodeAbortDefsTheory.writes_between_def] >> metis_tac[sccp_window_outputs]
QED

Triviality sccp_window_keeps_between:
  wf_function f /\ lookup_block bb.bb_label f.fn_blocks = SOME bb ==>
  !b a. a <= b /\ b <= LENGTH bb.bb_instructions /\
    ~writes_between bb.bb_instructions v a b ==>
    (sccp_keeps_var (sccp_trace_at f bb a) v <=> sccp_keeps_var (sccp_trace_at f bb b) v)
Proof
  strip_tac >> Induct >> simp[] >> rpt strip_tac >>
  Cases_on `a = SUC b` >> simp[] >>
  `a <= b /\ b < LENGTH bb.bb_instructions` by decide_tac >>
  `~writes_between bb.bb_instructions v a b /\
   ~MEM v (EL b bb.bb_instructions).inst_outputs` by
    (fs[decodeAbortDefsTheory.writes_between_def] >>
     metis_tac[DECIDE ``x < y ==> x < SUC y``,DECIDE ``x < SUC x``]) >>
  drule_all sccp_rf_trace_step >> disch_then SUBST1_TAC >>
  simp[sccp_transfer_executable,sccp_transfer_non_output_flookup,const_subst_op_def,const_lookup_def] >>
  metis_tac[const_subst_op_def,const_lookup_def]
QED

Triviality sccp_eval_ops_nonconstant:
  !ops. MEM (Var v) ops /\ (!w. const_lookup vals v <> CL_Const w) ==>
    !ws. const_eval_ops vals ops <> EvalConsts ws
Proof
  Induct >> simp[] >> rpt strip_tac >>
  qpat_x_assum `const_eval_ops vals (h::ops) = _` mp_tac >>
  simp[Once const_eval_ops_def] >> Cases_on `const_eval_operand vals h` >> simp[] >>
  Cases_on `const_eval_ops vals ops` >> simp[] >>
  gvs[const_eval_operand_def] >> metis_tac[]
QED

Triviality sccp_pure_keeps_output:
  inst_wf i /\ pure_decode_opcode i.inst_opcode /\ MEM (Var v) i.inst_operands /\
  MEM w i.inst_outputs /\ sccp_keeps_var lat v ==>
  sccp_keeps_var (sccp_transfer_inst f i lat) w
Proof
  strip_tac >> Cases_on `lat.sl_executable` >> simp[sccp_transfer_executable] >>
  `~is_terminator i.inst_opcode /\ i.inst_opcode <> PHI` by
    (mp_tac (Q.INST [`op` |-> `i.inst_opcode`] decodeAbortDefsTheory.read_window_opcode_facts) >>
     simp[]) >>
  `i.inst_outputs = [w]` by
    (`LENGTH i.inst_outputs = 1` by
       (qpat_x_assum `pure_decode_opcode _` mp_tac >>
        simp[decodeAbortDefsTheory.pure_decode_opcode_def,
             decodeAbortDefsTheory.operand_only_opcode_def, MEM] >>
        strip_tac >> qpat_x_assum `inst_wf i` mp_tac >> simp[inst_wf_def] >>
        strip_tac >> first_assum ACCEPT_TAC) >>
     gvs[LENGTH_EQ_NUM_compute, MEM]) >>
  Cases_on `i.inst_opcode = ASSIGN`
  >- (gvs[inst_wf_def,LENGTH_EQ_NUM_compute,MEM] >>
      fs[sccp_transfer_inst_def,const_eval_operand_def,const_subst_var_preimage,const_lookup_def,FLOOKUP_UPDATE]) >>
  `!c. const_lookup lat.sl_vals v <> CL_Const c` by fs[const_subst_var_preimage] >>
  Cases_on `is_sccp_foldable i.inst_opcode` >>
  simp[sccp_transfer_inst_def,const_subst_op_def,const_lookup_def,FLOOKUP_UPDATE] >>
  Cases_on `const_eval_ops lat.sl_vals i.inst_operands` >>
  fs[const_try_fold_def] >> metis_tac[sccp_eval_ops_nonconstant]
QED

Triviality sccp_window_point:
  fn_inst_wf f /\ lookup_block bb.bb_label f.fn_blocks = SOME bb /\
  p < LENGTH bb.bb_instructions /\ i = EL p bb.bb_instructions /\
  j = EL p (sccp_rf_image f bb) /\
  (pure_decode_opcode i.inst_opcode \/ MEM i.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP]) ==>
  (j.inst_opcode = i.inst_opcode \/
   (i.inst_opcode = ASSERT /\ j.inst_opcode = NOP /\ j.inst_operands = [])) /\
  (!v. MEM (Var v) j.inst_operands <=>
       MEM (Var v) i.inst_operands /\ sccp_keeps_var (sccp_trace_at f bb p) v)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `j = EL p _` SUBST_ALL_TAC >>
  qpat_x_assum `i = EL p _` SUBST_ALL_TAC >>
  `inst_wf (EL p bb.bb_instructions)` by metis_tac[fn_inst_wf_def,lookup_block_MEM,EL_MEM] >>
  mp_tac (Q.INST [`lat` |-> `sccp_trace_at f bb p`, `i` |-> `EL p bb.bb_instructions`]
    sccp_window_operands) >>
  simp[]
QED

Triviality sccp_window_chain:
  wf_function f /\ fn_inst_wf f /\ lookup_block bb.bb_label f.fn_blocks = SOME bb ==>
  !j u. RTC (pure_dda_step bb.bb_instructions) j u ==>
    j < LENGTH bb.bb_instructions /\
    (pure_decode_opcode (EL j bb.bb_instructions).inst_opcode \/
     MEM (EL j bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP]) /\
    (?v. MEM (Var v) (EL u bb.bb_instructions).inst_operands /\
         sccp_keeps_var (sccp_trace_at f bb u) v) ==>
    RTC (pure_dda_step (sccp_rf_image f bb)) j u /\
    ?v. MEM (Var v) (EL j bb.bb_instructions).inst_operands /\
        sccp_keeps_var (sccp_trace_at f bb j) v
Proof
  strip_tac >> ho_match_mp_tac relationTheory.RTC_INDUCT >> conj_tac >- simp[] >>
  rpt gen_tac >> strip_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  rename1 `pure_dda_step bb.bb_instructions j d` >>
  qpat_x_assum `pure_dda_step _ _ _`
    (strip_assume_tac o REWRITE_RULE [decodeAbortDefsTheory.pure_dda_step_def]) >>
  `d < LENGTH bb.bb_instructions` by decide_tac >>
  qpat_x_assum `_ ==> RTC _ d _ /\ _` mp_tac >>
  impl_tac >- (simp[] >> metis_tac[]) >> strip_tac >>
  rename1 `MEM w (EL d bb.bb_instructions).inst_outputs` >>
  `inst_wf (EL d bb.bb_instructions)` by
    metis_tac[fn_inst_wf_def,EL_MEM,lookup_block_MEM] >>
  `sccp_keeps_var (sccp_trace_at f bb (SUC d)) w` by
    (mp_tac (Q.INST [`fn` |-> `f`, `n` |-> `d`] sccp_rf_trace_step) >> impl_tac >- simp[] >>
     disch_then SUBST1_TAC >> irule sccp_pure_keeps_output >> metis_tac[]) >>
  `sccp_keeps_var (sccp_trace_at f bb j) w` by
    (mp_tac (Q.INST [`v` |-> `w`] sccp_window_keeps_between) >> simp[] >>
     disch_then (qspecl_then [`j`,`SUC d`] mp_tac) >> simp[] >> decide_tac) >>
  `MEM (Var w) (EL j (sccp_rf_image f bb)).inst_operands` by
    metis_tac[sccp_window_point] >>
  `pure_decode_opcode (EL d (sccp_rf_image f bb)).inst_opcode` by
    (`d < LENGTH bb.bb_instructions` by decide_tac >>
     `~pure_decode_opcode ASSERT` by
       simp[decodeAbortDefsTheory.pure_decode_opcode_def,decodeAbortDefsTheory.operand_only_opcode_def,MEM] >>
     metis_tac[sccp_window_point]) >>
  `(EL d (sccp_rf_image f bb)).inst_outputs = (EL d bb.bb_instructions).inst_outputs` by
    (mp_tac sccp_window_outputs >> simp[] >> disch_then (qspec_then `d` mp_tac) >> simp[]) >>
  `j < LENGTH (sccp_rf_image f bb)` by simp[] >>
  conj_tac >- (irule (CONJUNCT2 (SPEC_ALL relationTheory.RTC_RULES)) >> qexists_tac `d` >>
    asm_rewrite_tac[] >> PURE_REWRITE_TAC[decodeAbortDefsTheory.pure_dda_step_def] >>
    asm_rewrite_tac[] >> qexists_tac `w` >> asm_rewrite_tac[] >> metis_tac[sccp_window_writes]) >>
  qexists_tac `w` >> simp[]
QED

Triviality sccp_anchored_before:
  wf_function f /\ fn_inst_wf f /\ lookup_block bb.bb_label f.fn_blocks = SOME bb /\
  k < LENGTH bb.bb_instructions /\ p < LENGTH bb.bb_instructions /\
  MEM (EL k bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3] /\
  sccp_keeps_var (sccp_trace_at f bb p) v /\ anchored_before bb.bb_instructions k p v ==>
  anchored_before (sccp_rf_image f bb) k p v
Proof
  strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`xs` |-> `bb.bb_instructions`, `ys` |-> `sccp_rf_image f bb`,
    `pos` |-> `\i:num. i`, `names` |-> `\i:num (v:string). v`,
    `ready` |-> `\k p v. k < LENGTH bb.bb_instructions /\ p < LENGTH bb.bb_instructions /\
      MEM (EL k bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3] /\
      sccp_keeps_var (sccp_trace_at f bb p) v`]
    readWindowTransportTheory.map_renamed_window_anchors)) >>
  impl_tac >- (conj_tac
    >- (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
        rename1 `RTC (pure_dda_step bb.bb_instructions) j u` >>
        rename1 `j <= h` >>
        rename1 `~writes_between bb.bb_instructions a (MIN u q) (MAX u q)` >>
        `u < LENGTH bb.bb_instructions /\ j < LENGTH bb.bb_instructions` by decide_tac >>
        `sccp_keeps_var (sccp_trace_at f bb u) a` by
          (mp_tac (Q.INST [`v` |-> `a`] sccp_window_keeps_between) >> simp[] >>
           disch_then (qspecl_then [`MAX u q`,`MIN u q`] mp_tac) >>
           impl_tac >- (simp[] >> Cases_on `u < q` >>
                        simp[arithmeticTheory.MIN_DEF,arithmeticTheory.MAX_DEF] >> decide_tac) >>
           Cases_on `u < q` >> simp[arithmeticTheory.MIN_DEF,arithmeticTheory.MAX_DEF]) >>
        `RTC (pure_dda_step (sccp_rf_image f bb)) j u /\
         ?w. MEM (Var w) (EL j bb.bb_instructions).inst_operands /\
             sccp_keeps_var (sccp_trace_at f bb j) w` by
          (mp_tac sccp_window_chain >> simp[] >>
           disch_then (qspecl_then [`j`,`u`] mp_tac) >>
           simp[] >> impl_tac
           >- (conj_tac >- (Cases_on `j = h` >> gvs[MEM]) >>
               qexists_tac `a` >> simp[]) >>
           simp[]) >>
        pop_assum strip_assume_tac >>
        `pure_decode_opcode (EL u bb.bb_instructions).inst_opcode \/ u = j` by
          metis_tac[relationTheory.RTC_CASES2,decodeAbortDefsTheory.pure_dda_step_def] >>
        qexistsl_tac [`j`,`u`] >> asm_rewrite_tac[] >>
        metis_tac[sccp_window_point,sccp_window_writes,MEM,NOT_NIL_CONS]) >>
    rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
    rename1 `d < MIN _ q` >>
    `d < LENGTH bb.bb_instructions` by fs[arithmeticTheory.MIN_DEF] >>
    `~pure_decode_opcode ASSERT` by simp[decodeAbortDefsTheory.pure_decode_opcode_def,
      decodeAbortDefsTheory.operand_only_opcode_def,MEM] >>
    asm_rewrite_tac[] >>
    metis_tac[sccp_window_point,sccp_window_writes,sccp_window_outputs]) >>
  disch_then (qspecl_then [`k`,`p`,`v`] mp_tac) >> simp[]
QED

Triviality sccp_read_window_anchored:
  wf_function f /\ fn_inst_wf f /\ lookup_block bb.bb_label f.fn_blocks = SOME bb /\
  read_window_anchored bb.bb_instructions k m /\ k < p /\ p <= m /\
  (EL p (sccp_rf_image f bb)).inst_opcode = ASSERT ==>
  read_window_anchored (sccp_rf_image f bb) k p
Proof
  strip_tac >>
  qpat_x_assum `read_window_anchored bb.bb_instructions k m`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [decodeAbortDefsTheory.read_window_anchored_def]) >>
  PURE_REWRITE_TAC[decodeAbortDefsTheory.read_window_anchored_def] >>
  `k < LENGTH bb.bb_instructions /\ p < LENGTH bb.bb_instructions` by decide_tac >>
  `MEM (EL k (sccp_rf_image f bb)).inst_opcode [MLOAD; ILOAD; SHA3]` by
    (qpat_assum `MEM (EL k bb.bb_instructions).inst_opcode _`
       (strip_assume_tac o REWRITE_RULE [MEM]) >>
     Cases_on `(sccp_trace_at f bb k).sl_executable` >> simp[sccp_inst_def]) >>
  asm_rewrite_tac[LENGTH_MAPi] >>
  gen_tac >> strip_tac >> rename1 `k < q` >>
  `q < LENGTH bb.bb_instructions /\ q <= m` by decide_tac >>
  qpat_assum `!p. k < p /\ p <= m ==> _` (qspec_then `q` mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >> disch_then (map_every assume_tac o CONJUNCTS) >>
  conj_tac
  >- (`MEM (EL q bb.bb_instructions) (fn_insts f)` by metis_tac[MEM_fn_insts,lookup_block_MEM,EL_MEM] >>
      mp_tac (Q.INST [`p` |-> `q`, `i` |-> `EL q bb.bb_instructions`] sccp_decode_window_inst_shape) >> simp[] >> metis_tac[]) >>
  gen_tac >> disch_tac >>
  `(pure_decode_opcode (EL q bb.bb_instructions).inst_opcode \/
    MEM (EL q bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP])` by fs[MEM] >>
  `MEM (Var v) (EL q bb.bb_instructions).inst_operands /\
   sccp_keeps_var (sccp_trace_at f bb q) v` by metis_tac[sccp_window_point] >>
  `!i. i < q ==> (EL i (sccp_rf_image f bb)).inst_outputs = (EL i bb.bb_instructions).inst_outputs` by
    (rpt strip_tac >> `i < LENGTH bb.bb_instructions` by decide_tac >> metis_tac[sccp_window_outputs]) >>
  metis_tac[sccp_anchored_before]
QED

Theorem sccp_decode_read_transfer:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ sccp_function f = SOME g /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME i /\
  sccp_lattice_agrees
    (df_at sccp_bottom (sccp_df_analyze f) bb.bb_label s.vs_inst_idx) s /\
  inst_wf i /\
  (i.inst_opcode <> PHI ==>
     !x. MEM (Var x) i.inst_operands ==> x IN FDOM s.vs_vars) /\
  decode_read_at f i s ==>
  decode_read_at g
    (sccp_inst
       (df_at sccp_bottom (sccp_df_analyze f) bb.bb_label s.vs_inst_idx).sl_vals
       i) s
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all decodeAbortDefsTheory.decode_read_at_window >>
  disch_then (fn th => qpat_x_assum `decode_read_at f i s` (strip_assume_tac o REWRITE_RULE [th])) >>
  rename1 `read_window_anchored bb.bb_instructions s.vs_inst_idx m` >>
  rename1 `step_inst_base i s = OK u` >>
  qabbrev_tac `k = s.vs_inst_idx` >>
  qabbrev_tac `bi = sccp_rf_image f bb` >>
  qabbrev_tac `j = sccp_inst (sccp_trace_at f bb k).sl_vals i` >>
  `lookup_block bb.bb_label f.fn_blocks = SOME bb` by metis_tac[lookup_block_label] >>
  `sccp_lattice_agrees (sccp_trace_at f bb k) s` by simp[Abbr `k`] >>
  `k < m /\ m < LENGTH bb.bb_instructions` by fs[decodeAbortDefsTheory.read_window_anchored_def] >>
  `k < LENGTH bb.bb_instructions /\ i = EL k bb.bb_instructions` by fs[get_instruction_def] >>
  `(sccp_trace_at f bb k).sl_executable` by fs[sccp_lattice_agrees_def] >>
  drule_all (Q.INST [`lbl` |-> `s.vs_current_bb`] sccp_decode_read_window_image) >>
  strip_tac >> rename1 `lookup_block s.vs_current_bb g.fn_blocks = SOME bb'` >>
  `lookup_block s.vs_current_bb g.fn_blocks = SOME (bb with bb_instructions := bi)` by
    (drule sccp_block_image >> disch_then SUBST1_TAC >> simp[lookup_block_map,Abbr `bi`]) >>
  `bb' = bb with bb_instructions := bi` by metis_tac[optionTheory.SOME_11] >>
  `i.inst_opcode <> PHI /\ i.inst_opcode <> INVOKE` by fs[MEM] >>
  `step_inst_base j s = OK u` by
    (fs[Abbr `j`,sccp_lattice_agrees_def] >> metis_tac[sccp_decode_base_correct]) >>
  qabbrev_tac `start = \v. update_var out v u with vs_inst_idx := SUC k` >>
  `!v. pure_decode_run (TAKE (m - k) (DROP (SUC k) bi)) (start v)` by
    (simp[Abbr `bi`] >> gen_tac >> irule sccp_decode_suffix >> simp[Abbr `start`] >>
     `SUC k + (m - k) <= LENGTH bb.bb_instructions` by decide_tac >> simp[] >>
     metis_tac[sccp_decode_read_successor_agrees]) >>
  mp_tac (Q.INST [`bi` |-> `bi`, `k` |-> `k`, `start` |-> `start`]
    (INST_TYPE [alpha |-> ``:256 word``]
       dftReadWindowFaultTheory.read_window_uniform_faulting_prefix)) >>
  impl_tac
  >- (gen_tac >> qpat_assum `!v. pure_decode_run _ (start v)` (qspec_then `v`
        (strip_assume_tac o MATCH_MP (SPEC_ALL decodeAbortDefsTheory.pure_decode_run_first_fault_prefix))) >>
      rename1 `h < LENGTH (TAKE _ _)` >>
      `h + SUC k <= m /\ h < m - k` by (fs[LENGTH_TAKE_EQ] >> decide_tac) >>
      `h + SUC k < LENGTH bi` by (fs[Abbr `bi`] >> decide_tac) >>
      `EL h (TAKE (m - k) (DROP (SUC k) bi)) = EL (h + SUC k) bi` by
        asm_simp_tac std_ss [EL_TAKE,EL_DROP] >>
      `(EL (h + SUC k) bi).inst_opcode = ASSERT` by
        (qpat_assum `EL h (TAKE _ _) = _` (fn eq =>
           qpat_assum `decode_fault_at _ _`
             (ACCEPT_TAC o CONJUNCT1 o PURE_REWRITE_RULE [eq,decodeAbortDefsTheory.decode_fault_at_def]))) >>
      qexists_tac `h + SUC k` >> conj_tac
      >- (fs[Abbr `bi`] >> irule sccp_read_window_anchored >> simp[] >> qexists_tac `m` >> simp[]) >>
      `h + SUC k - k = SUC h` by decide_tac >>
      pop_assum SUBST1_TAC >> fs[TAKE_TAKE_T]) >>
  strip_tac >>
  mp_tac (Q.INST [`fn` |-> `g`, `inst` |-> `j`, `bb` |-> `bb'`] decodeAbortDefsTheory.decode_read_at_window) >>
  impl_tac >- fs[Abbr `j`,Abbr `k`] >>
  disch_then (fn th => ONCE_REWRITE_TAC [th]) >>
  fs[Abbr `j`,Abbr `k`,Abbr `start`] >> qexists_tac `m'` >> simp[]
QED

Theorem sccp_aligned_visit_memory:
  sccp_aligned_visit src (e,g,i,s) (d,h,j,t) /\ i.inst_opcode <> DRET /\
  a.iao_ofst = Var u /\
  ((mem_write_ops j = SOME a /\ MEM r (source_memory_write_ranges j t)) \/
   (mem_read_ops j = SOME a /\ MEM r (source_memory_read_ranges j t))) ==>
  MEM u (fn_ir_vars src) /\
  ?b. b.iao_ofst = Var u /\
    ((mem_write_ops i = SOME b /\ MEM r (source_memory_write_ranges i s)) \/
     (mem_read_ops i = SOME b /\ MEM r (source_memory_read_ranges i s)))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> gvs[sccp_lattice_agrees_def] >>
  rename1 `sccp_values_agree (sccp_trace_at src bb st.vs_inst_idx).sl_vals st` >>
  qabbrev_tac `lat = sccp_trace_at src bb st.vs_inst_idx` >>
  qabbrev_tac `opmap = const_subst_op lat.sl_vals` >>
  `sccp_inst lat.sl_vals i = i with inst_operands := MAP opmap i.inst_operands \/
    MEM (sccp_inst lat.sl_vals i).inst_opcode [PHI; JMP; NOP]` by
    simp[Abbr `opmap`,sccp_inst_map_or_control] >>
  `i.inst_opcode <> PHI /\ sccp_inst lat.sl_vals i = i with inst_operands := MAP opmap i.inst_operands` by
    (Cases_on `i.inst_opcode = PHI` >- fs[sccp_inst_def,mem_read_ops_def,mem_write_ops_def] >>
     fs[] >> rpt strip_tac >> fs[mem_read_ops_def,mem_write_ops_def]) >>
  `!op. MEM op i.inst_operands /\ opmap op = Var u ==> op = Var u /\ MEM u (fn_ir_vars src)` by
    (Cases >> simp[Abbr `opmap`,const_subst_op_def,AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
     fs[get_instruction_def,AllCaseEqs()] >>
     metis_tac[sccp_block_input_in_scope,EL_MEM]) >>
  `!v. opmap (Var v) = Var u ==> v = u` by
    (simp[Abbr `opmap`,const_subst_op_def,AllCaseEqs()] >> rpt strip_tac >> gvs[]) >>
  mp_tac (Q.INST [`f` |-> `opmap`,`V` |-> `\x y. x = y /\ MEM y (fn_ir_vars src)`,
    `s` |-> `st`,`t` |-> `st`,`j` |-> `sccp_inst lat.sl_vals i`]
    keep2_visit_memory_map) >>
  (simp[] >> impl_tac
   >- (simp[Abbr `opmap`,const_subst_op_def] >> conj_tac
       >- (rpt strip_tac >> irule sccp_subst_eval >> metis_tac[]) >>
       metis_tac[]) >>
   simp[] >> strip_tac >>
   qpat_x_assum `!v. opmap (Var v) = Var u ==> v = u` imp_res_tac >>
   first_x_assum SUBST_ALL_TAC >>
   simp[] >> rename1 `b.iao_ofst = Var _` >> qexists_tac `b` >> simp[])
QED

Theorem sccp_aligned_visit_gap:
  sccp_aligned_visit src (e,g,i,s) (d,h,j,t) ==>
  visit_gap_ok (\v u. v = u /\ u IN set (fn_ir_vars src)) [] (d,h,j,t) [] (e,g,i,s)
Proof
  strip_tac >> gvs[] >>
  rename1 `lookup_block s.vs_current_bb src.fn_blocks = SOME bb` >>
  `!i v. MEM i bb.bb_instructions /\ MEM (Var v) i.inst_operands ==>
    MEM v (fn_ir_vars src)` by
    metis_tac[sccp_block_input_in_scope] >>
  drule lookup_block_sccp_fn_some >> Cases_on `sccp_function src` >> simp[] >> strip_tac
  >- (irule (BETA_RULE bo_empty_gap) >> simp[] >> first_assum ACCEPT_TAC) >>
  `phi_prefix_length (sccp_transform_block src bb).bb_instructions =
    phi_prefix_length bb.bb_instructions` by
    simp[sccp_transform_block_def,sccp_analysis_block_phi_prefix_length] >>
  irule (BETA_RULE bo_empty_gap) >> simp[] >> metis_tac[sccp_phi_prefix]
QED

Triviality sccp_inst_alloc_site:
  sccp_values_agree vals s /\
  (!v. MEM (Var v) i.inst_operands ==> v IN FDOM s.vs_vars) ==>
  dyn_alloc_site (sccp_inst vals i) s = dyn_alloc_site i s
Proof
  strip_tac >>
  `!op. MEM op i.inst_operands ==> eval_operand (const_subst_op vals op) s = eval_operand op s` by
    (rpt strip_tac >> irule sccp_subst_eval >> metis_tac[]) >>
  Cases_on `i.inst_opcode = BUMP \/ i.inst_opcode = DALLOCA`
  >- (gvs[sccp_inst_def,dyn_alloc_site_def] >>
      Cases_on `i.inst_operands` >> simp[] >> Cases_on `t` >> simp[] >>
      Cases_on `t'` >> fs[]) >>
  mp_tac sccp_inst_map_or_control >>
  simp[] >> strip_tac >> gvs[dyn_alloc_site_def]
QED

Theorem sccp_aligned_visit_alloc:
  sccp_aligned_visit src (e,g,i,s) (d,h,j,t) ==>
  dyn_alloc_site j t = dyn_alloc_site i s /\
  (IS_SOME (dyn_alloc_site i s) ==>
     j.inst_id = i.inst_id /\
     !G A B. env_corr (\v u. v = u /\ u IN set (fn_ir_vars src)) G A.re_vars B.re_vars /\
       G (j.inst_id,SUC (option_CASE (FLOOKUP A.re_counts j.inst_id) 0 I)) =
         (i.inst_id,SUC (option_CASE (FLOOKUP B.re_counts i.inst_id) 0 I)) ==>
       env_corr (\v u. v = u /\ u IN set (fn_ir_vars src)) G
         (gen_step j t A).re_vars (gen_step i s B).re_vars)
Proof
  strip_tac >> gvs[sccp_lattice_agrees_def] >>
  rename1 `lookup_block s.vs_current_bb src.fn_blocks = SOME bb` >>
  `dyn_alloc_site (sccp_inst (sccp_trace_at src bb s.vs_inst_idx).sl_vals i) s =
    dyn_alloc_site i s` by
    (Cases_on `i.inst_opcode = PHI` >- simp[sccp_inst_def] >>
     irule sccp_inst_alloc_site >> simp[]) >>
  simp[sccp_trace_inst_id] >> strip_tac >>
  `i.inst_opcode = BUMP \/ i.inst_opcode = DALLOCA` by
    (CCONTR_TAC >> fs[dyn_alloc_site_def]) >>
  `(sccp_inst (sccp_trace_at src bb s.vs_inst_idx).sl_vals i).inst_outputs =
     i.inst_outputs` by simp[sccp_inst_def] >>
  Cases_on `dyn_alloc_site i s` >>
  fs[gen_step_def,env_corr_def,sccp_trace_inst_id] >> rpt strip_tac >> gvs[] >>
  Cases_on `i.inst_outputs` >> gvs[FLOOKUP_DRESTRICT,FLOOKUP_UPDATE] >>
  rw[FLOOKUP_DRESTRICT,FLOOKUP_UPDATE] >> gvs[] >> rpt (IF_CASES_TAC >> simp[])
QED

Theorem sccp_aligned_visit_derived:
  sccp_aligned_visit fn (e,g,i,s) (d,h,j,t) /\
  ^(rooted_bottom ``R.re_vars`` (sccp_at ``s.vs_current_bb`` ``s.vs_inst_idx``)) /\
  dyn_alloc_site i s = NONE ==>
  !G. env_corr (\v u. v = u /\ u IN set (fn_ir_vars fn)) G R.re_vars R.re_vars ==>
    env_corr (\v u. v = u /\ u IN set (fn_ir_vars fn)) G
      (set_prov R.re_vars j.inst_outputs (gen_derived_root R.re_vars j))
      (set_prov R.re_vars i.inst_outputs (gen_derived_root R.re_vars i))
Proof
  strip_tac >>
  drule sccp_aligned_visit_alloc >> strip_tac >>
  gvs[sccp_lattice_agrees_def] >>
  rename1 `lookup_block s.vs_current_bb src.fn_blocks = SOME bb` >>
  `gen_step (sccp_inst (sccp_trace_at src bb s.vs_inst_idx).sl_vals i) s R =
    gen_step i s R` by (irule sccp_gen_step_agree >> metis_tac[lookup_block_label]) >>
  qpat_x_assum `gen_step _ _ _ = gen_step _ _ _`
    (mp_tac o AP_TERM ``root_env_re_vars``) >>
  simp[gen_step_def] >> strip_tac >> simp[] >> rpt strip_tac >>
  irule dyn_set_prov_corr >> simp[] >> irule dyn_root_operands_corr >> simp[] >>
  irule LIST_REL_refl >> Cases >> simp[op_root_def] >>
  strip_tac >> fs[env_corr_def] >> first_x_assum irule >>
  fs[get_instruction_def,AllCaseEqs()] >> metis_tac[sccp_block_input_in_scope,EL_MEM]
QED

Triviality sccp_aligned_visit_pair:
  wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\
  sccp_aligned_visit fn (e,g,i,s) (d,h,j,t) /\
  sccp_function fn = SOME h /\ i.inst_opcode <> DRET /\
  ^(rooted_bottom ``R.re_vars`` (sccp_at ``s.vs_current_bb`` ``s.vs_inst_idx``)) ==>
  visit_pair_roots_ok (\v u. v = u /\ u IN set (fn_ir_vars fn)) R R (d,h,j,t) (e,g,i,s)
Proof
  strip_tac >> drule sccp_aligned_visit_alloc >> strip_tac >>
  PURE_REWRITE_TAC[visit_pair_roots_ok_def] >> rpt conj_tac
  >- first_assum ACCEPT_TAC
  >- first_assum ACCEPT_TAC
  >- (rpt strip_tac >> irule sccp_aligned_visit_derived >> simp[] >>
      qexists_tac `s` >> gvs[] >> metis_tac[]) >>
  rpt strip_tac >> rename1 `a.iao_ofst = Var v` >>
  `MEM v (fn_ir_vars fn) /\
    ?b. b.iao_ofst = Var v /\
      ((mem_write_ops i = SOME b /\ MEM r (source_memory_write_ranges i s)) \/
       (mem_read_ops i = SOME b /\ MEM r (source_memory_read_ranges i s)))` by
    (irule sccp_aligned_visit_memory >> simp[] >> qexistsl_tac [`a`,`j`] >>
     gvs[] >> metis_tac[]) >>
  qexistsl_tac [`b`,`v`] >> gvs[sccp_fn_def] >>
  (conj_tac
   >- (CCONTR_TAC >> qpat_x_assum `¬decode_read_at _ _ _` mp_tac >>
       simp[] >> irule sccp_decode_read_transfer >> simp[] >> metis_tac[]) >>
   strip_tac >> irule sccp_revert_forward_transfer >> qexists_tac `fn` >> simp[])
QED

Theorem sccp_function_visits_sim:
  wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\ no_dret fn /\
  sccp_function fn = SOME g /\ fn_entry_state fn s ==>
  dyn_visit_sim_roots (\v u. v = u /\ u IN set (fn_ir_vars fn))
    empty_roots empty_roots (K F) I
    (frame_visits [] (trace_function fuel X fn s))
    (frame_visits [] (trace_function fuel X g s))
Proof
  strip_tac >> mp_tac (Q.INST [`f` |-> `fn`] sccp_function_visits_align) >>
  simp[LIST_REL_EL_EQN] >> strip_tac >>
  irule dyn_visit_sim_roots_no_stutter >> simp[] >> rpt gen_tac >> strip_tac >>
  qabbrev_tac `vs = frame_visits [] (trace_function fuel X fn s)` >>
  qabbrev_tac `ws = frame_visits [] (trace_function fuel X g s)` >>
  `j < LENGTH vs` by metis_tac[] >>
  `roots_at vs j = roots_at ws j` by
    (qunabbrev_tac `vs` >> qunabbrev_tac `ws` >>
     irule sccp_function_visits_roots_eq >> simp[]) >>
  `sccp_visits_bottom fn empty_roots vs` by
    (qunabbrev_tac `vs` >> mp_tac sccp_function_visits_rooted >>
     impl_tac >- simp[] >> disch_then ACCEPT_TAC) >>
  `sccp_aligned_visit fn (EL j vs) (EL j ws)` by
    (qpat_x_assum `!n. n < _ ==> sccp_aligned_visit _ _ _` (qspec_then `j` mp_tac) >> simp[]) >>
  qabbrev_tac `x = EL j vs` >> qabbrev_tac `y = EL j ws` >>
  `sccp_aligned_visit fn x y` by
    (qunabbrev_tac `x` >> qunabbrev_tac `y` >> first_assum ACCEPT_TAC) >>
  PairCases_on `x` >> PairCases_on `y` >>
  `x4.inst_opcode <> DRET` by
    (fs[no_dret_def,EVERY_MEM,get_instruction_def,AllCaseEqs()] >>
     metis_tac[MEM_fn_insts,lookup_block_MEM,EL_MEM]) >>
  `y3 = g` by fs[sccp_fn_def] >>
  RULE_ASSUM_TAC (REWRITE_RULE [markerTheory.Abbrev_def]) >>
  PURE_REWRITE_TAC (map (GSYM o ASSUME)
    [``vs = frame_visits [] (trace_function fuel X fn s)``,
     ``ws = frame_visits [] (trace_function fuel X g s)``,
     ``roots_at vs j = roots_at ws j``,
     ``((x0,x1,x2),x3,x4,x5) = EL j vs``,
     ``((y0,y1,y2),y3,y4,y5) = EL j ws``]) >>
  conj_tac >-
    (irule sccp_aligned_visit_pair >> simp[] >>
     qpat_x_assum `sccp_visits_bottom _ _ _`
       (qspecl_then [`j`,`(x0,x1,x2)`,`x3`,`x4`,`x5`] mp_tac) >>
     fs[roots_at_def] >> metis_tac[]) >>
  metis_tac[sccp_aligned_visit_gap]
QED
