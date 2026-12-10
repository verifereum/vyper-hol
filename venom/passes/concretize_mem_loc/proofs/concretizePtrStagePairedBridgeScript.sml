Theory concretizePtrStagePairedBridge
Ancestors
  concretizePtrStagePlacements concretizePtrExecutedCoverage
  staticLayoutAllocatorProofs concretizeStageShape concretizePtrPairedFields
  concretizeStepStructure venomInst list finite_map
  o1PassContract venomWf venomPassDispatcher stackPlanGen unitShapeDefs
  concretizeMemLocDefs

Theorem ptr_layout_stage_lookup:
  ptr_stage_placements C' positions /\ MEM g C'.ctx_functions /\
  f.fn_eom = NONE /\
  concretize_function_fuel_in_context fuel ctx reserved f = SOME g /\
  g = apply_context_concretize_layout ctx layout f /\
  (!i. MEM i (fn_insts f) /\ i.inst_opcode = ALLOCA ==>
    IS_SOME (FLOOKUP layout.cl_positions (Allocation i.inst_id))) ==>
  !bb i. MEM bb f.fn_blocks /\ MEM i bb.bb_instructions /\
    i.inst_opcode = ALLOCA ==>
    FLOOKUP layout.cl_positions (Allocation i.inst_id) =
      OPTION_MAP FST (FLOOKUP positions (Allocation i.inst_id))
Proof
  strip_tac >>
  drule_all ptr_concretize_static_items >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  `MEM i (fn_insts f)` by
    (simp[fn_insts_def, o1PassContractTheory.fn_insts_blocks_MEM] >> metis_tac[]) >>
  drule_all static_alloca_items_ALLOCA_exact >> strip_tac >>
  rename1 `exact_static_alloca i = SOME (Allocation i.inst_id,w2n n)` >>
  `MEM (Allocation i.inst_id,w2n n) items` by
    (drule static_alloca_items_MEM >> metis_tac[]) >>
  `IS_SOME (FLOOKUP layout.cl_positions (Allocation i.inst_id))` by
    metis_tac[] >>
  Cases_on `FLOOKUP layout.cl_positions (Allocation i.inst_id)` >> gvs[] >>
  `MEM (Allocation i.inst_id,x,w2n n)
     (apply_context_concretize_layout ctx layout f).fn_mems_used` by
    (drule_all ptr_layout_own_mems >>
     disch_then (qspecl_then [`layout`,`ctx`] mp_tac) >> simp[]) >>
  `FLOOKUP positions (Allocation i.inst_id) = SOME (x,w2n n)` by
    (fs[ptr_stage_placements_def] >> metis_tac[]) >>
  simp[]
QED

Theorem ptr_list_coherent_choice[local]:
  !xs ys P Q.
    ALL_DISTINCT xs /\
    LIST_REL (\x y. ?w. P x y w /\ Q x w) xs ys ==>
    ?pick. LIST_REL (\x y. P x y (pick x)) xs ys /\
      EVERY (\x. Q x (pick x)) xs
Proof
  Induct >- simp[] >>
  Cases_on `ys` >> simp[] >> rpt gen_tac >> strip_tac >>
  first_x_assum drule >> disch_then drule >> strip_tac >>
  rename1 `~MEM head xs` >>
  qexists_tac `\x. if x = head then w else pick x` >> simp[] >>
  conj_tac
  >- (fs[LIST_REL_EL_EQN] >> rpt strip_tac >>
      `EL n xs <> head` by metis_tac[EL_MEM] >> simp[]) >>
  gvs[EVERY_MEM] >> metis_tac[]
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >>
  `?positions. ptr_stage_placements C' positions` by
    (drule_all ptr_stage_placements_exists >> simp[]) >>
  qabbrev_tac `R = \f g. ?n. n < LENGTH C.ctx_functions /\
    f = EL n C.ctx_functions /\ g = EL n C'.ctx_functions` >>
  `ALL_DISTINCT C.ctx_functions` by
    (fs[o1_ctx_shape_def, ctx_wf_def, ctx_distinct_fn_names_def,
        ctx_fn_names_def] >> metis_tac[ALL_DISTINCT_MAP]) >>
  `LIST_REL (\f g. ?p.
     ptr_paired_code R (\f. p) positions f g /\
     (!i. MEM i (fn_insts f) /\ i.inst_opcode = ALLOCA ==>
       IS_SOME (FLOOKUP p (Allocation i.inst_id))))
     C.ctx_functions C'.ctx_functions` by
    (fs[ctx_pass_stage_def, LIST_REL_EL_EQN] >> rpt strip_tac >>
     qpat_x_assum `!n. n < _ ==> ?observed s out. _`
       (qspec_then `n` mp_tac) >> impl_tac >- decide_tac >> strip_tac >>
     `MEM (EL n C.ctx_functions) C.ctx_functions` by metis_tac[EL_MEM] >>
     `MEM (EL n C'.ctx_functions) C'.ctx_functions` by metis_tac[EL_MEM] >>
     ` (EL n C.ctx_functions).fn_eom = NONE` by fs[EVERY_MEM] >>
     gvs[fn_pass_step_def, execute_configured_fn_pass_concretize, AllCaseEqs()] >>
     drule_all concretize_function_fresh_positions >> strip_tac >>
     `!bb i. MEM bb (EL n C.ctx_functions).fn_blocks /\
       MEM i bb.bb_instructions /\ i.inst_opcode = ALLOCA ==>
       FLOOKUP layout.cl_positions (Allocation i.inst_id) =
       OPTION_MAP FST (FLOOKUP positions (Allocation i.inst_id))` by
       (rpt gen_tac >> strip_tac >>
        irule ptr_layout_stage_lookup >>
        rpt (goal_assum (drule_at Any)) >> simp[]) >>
     qexists_tac `layout.cl_positions` >> simp[] >>
     simp[ptr_paired_code_def] >> conj_tac
     >- (simp[Abbr `R`] >> qexists_tac `n` >> simp[]) >>
     simp[apply_context_concretize_layout_def, apply_concretize_layout_def] >>
     conj_tac
     >- (mp_tac (Q.SPECL [`layout.cl_positions`,`EL n C.ctx_functions`]
           (GEN_ALL concretize_positions_entry_label)) >>
         simp[fn_entry_label_def, entry_block_def]) >> metis_tac[]) >>
  mp_tac (Q.ISPECL [`C.ctx_functions`, `C'.ctx_functions`,
    `\f g p. ptr_paired_code R (\f. p) (positions:allocation |-> num # num) f g`,
    `\f p. !i. MEM i (fn_insts f) /\ i.inst_opcode = ALLOCA ==>
      IS_SOME (FLOOKUP p (Allocation i.inst_id) : num option)`]
    ptr_list_coherent_choice) >>
  impl_tac >- (BETA_TAC >> asm_rewrite_tac[]) >>
  simp[] >> strip_tac >>
  qexistsl [`R`,`pick`,`positions`] >> simp[] >>
  conj_tac
  >- (fs[LIST_REL_EL_EQN, ptr_paired_code_def] >> metis_tac[]) >>
  conj_tac
  >- (gvs[o1_ctx_shape_def, o1_fn_shape_def, fn_shape_ok_def,
       wf_function_def, EVERY_MEM] >> metis_tac[]) >>
  conj_tac
  >- (fs[LIST_REL_EL_EQN, EVERY_EL, ptr_paired_code_def,
        o1_ctx_shape_def, o1_fn_shape_def, wf_function_def, EVERY_MEM] >>
      rpt strip_tac >>
      `ALL_DISTINCT (fn_labels (EL n C.ctx_functions))` by metis_tac[EL_MEM] >>
      `fn_labels (EL n C'.ctx_functions) =
         fn_labels (concretize_function_with_positions
           (pick (EL n C.ctx_functions)) (EL n C.ctx_functions))` by
        (simp[fn_labels_def] >> metis_tac[]) >>
      metis_tac[concretize_positions_labels]) >>
  rpt gen_tac >> simp[ptr_paired_code_def, Abbr `R`] >> strip_tac >>
  fs[ctx_pass_stage_def, LIST_REL_EL_EQN, fn_pass_step_def] >>
  metis_tac[]
QED
*)
Theorem ptr_stage_paired_bridge_static:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\
  o1_ctx_shape C /\ (o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\ code_layout_valid vs) /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  mem_inv raw_mem_ok C vs /\
  fixed_region_reserved lo C /\ ptr_discipline lo C vs /\
  EVERY ssa_form C.ctx_functions /\
  ctx_inst_ids_distinct C /\ (?names. callee_first names C.ctx_functions) /\
  EVERY all_reachable C.ctx_functions /\
  EVERY fn_defs_reach_uses C.ctx_functions /\ max_live_eom C' = SOME eom ==>
  ?R lp positions.
    ptr_stage_placements C' positions /\
    LIST_REL (ptr_paired_code R lp positions) C.ctx_functions C'.ctx_functions /\
    EVERY (\f. fn_inst_wf f /\ retpc_shape_ok f /\ opaque_use_ok f /\
      first_block_no_phi f /\ EVERY bb_well_formed f.fn_blocks /\
      ALL_DISTINCT (fn_labels f) /\
      (!i. MEM i (fn_insts f) /\ i.inst_opcode = ALLOCA ==>
        IS_SOME (FLOOKUP (lp f) (Allocation i.inst_id)))) C.ctx_functions /\
    EVERY (\g. ALL_DISTINCT (fn_labels g)) C'.ctx_functions /\
    (!f g. ptr_paired_code R lp positions f g ==> g.fn_name = f.fn_name)
Proof
  strip_tac >>
  `?positions. ptr_stage_placements C' positions` by
    (drule_all ptr_stage_placements_exists >> simp[]) >>
  qabbrev_tac `R = \(f:ir_function) (g:ir_function). g.fn_name = f.fn_name` >>
  `ALL_DISTINCT C.ctx_functions` by
    (fs[o1_ctx_shape_def, ctx_wf_def, ctx_distinct_fn_names_def,
        ctx_fn_names_def] >> metis_tac[ALL_DISTINCT_MAP]) >>
  (* First obtain a covering layout separately for each aligned row. *)
  `LIST_REL (\f g. ?p.
     ptr_paired_code R (\_. p) positions f g /\
     (!i. MEM i (fn_insts f) /\ i.inst_opcode = ALLOCA ==>
       IS_SOME (FLOOKUP p (Allocation i.inst_id))))
     C.ctx_functions C'.ctx_functions` by
    (qpat_assum `ctx_pass_stage _ _ _ _ _`
       (strip_assume_tac o SIMP_RULE (srw_ss ()) [ctx_pass_stage_def, LIST_REL_EL_EQN]) >>
     simp[LIST_REL_EL_EQN] >> rpt strip_tac >>
     `MEM (EL n C.ctx_functions) C.ctx_functions` by metis_tac[EL_MEM] >>
     `MEM (EL n C'.ctx_functions) C'.ctx_functions` by metis_tac[EL_MEM] >>
     qpat_x_assum `!n. n < _ ==> ?observed s out. _`
       (qspec_then `n` mp_tac) >> simp[] >> strip_tac >>
     qabbrev_tac `f = EL n C.ctx_functions` >>
     qabbrev_tac `g = EL n C'.ctx_functions` >>
     `f.fn_eom = NONE` by fs[EVERY_MEM] >>
     `g.fn_name = f.fn_name /\
      concretize_function_fuel_in_context (concretize_memloc_fuel f)
        observed.cu_context observed.cu_context.ctx_global_reserved f = SOME g` by
       (qpat_x_assum `fn_pass_step _ _ _ _ _ _` mp_tac >>
        simp[fn_pass_step_def, execute_configured_fn_pass_concretize,
             AllCaseEqs()] >> strip_tac >> gvs[]) >>
     drule_all concretize_function_fresh_positions >> strip_tac >>
     `?items. static_alloca_items f = SOME items` by
       (drule_all ptr_concretize_static_items >> strip_tac >> qexists_tac `items` >> simp[]) >>
     (* The entry-only fn_bb_eom update preserves both projections. *)
     `g.fn_blocks = (concretize_function_with_positions layout.cl_positions f).fn_blocks /\
      g.fn_mems_used = (apply_context_concretize_layout observed.cu_context layout f).fn_mems_used` by
       (qpat_x_assum `g = if _ then _ else _` SUBST1_TAC >>
        Cases_on `observed.cu_context.ctx_entry = SOME f.fn_name` >>
        simp[Abbr `R`, apply_context_concretize_layout_def, apply_concretize_layout_def]) >>
     qpat_x_assum `g = if _ then _ else _` kall_tac >>
     qexists_tac `layout.cl_positions` >> simp[ptr_paired_code_def, Abbr `R`] >>
     conj_tac
     >- (qspecl_then [`layout.cl_positions`, `f`] mp_tac
           (GEN_ALL concretize_positions_entry_label) >>
         simp[fn_entry_label_def, entry_block_def]) >>
     rpt gen_tac >> strip_tac >>
     `MEM inst (fn_insts f)` by
       (simp[fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[]) >>
     drule_all static_alloca_items_ALLOCA_exact >> strip_tac >>
     rename1 `inst.inst_operands = [Lit szw]` >>
     `MEM (Allocation inst.inst_id,w2n szw) items` by
       (drule static_alloca_items_MEM >> metis_tac[]) >>
     `IS_SOME (FLOOKUP layout.cl_positions (Allocation inst.inst_id))` by
       metis_tac[] >>
     Cases_on `FLOOKUP layout.cl_positions (Allocation inst.inst_id)` >> fs[] >>
     rename1 `FLOOKUP layout.cl_positions (Allocation inst.inst_id) = SOME pos` >>
     `MEM (Allocation inst.inst_id,pos,w2n szw) g.fn_mems_used` by
       (asm_rewrite_tac[] >> drule_all ptr_layout_own_mems >>
        disch_then (qspecl_then [`layout`,`observed.cu_context`] mp_tac) >> simp[]) >>
     `FLOOKUP positions (Allocation inst.inst_id) = SOME (pos,w2n szw)` by
       (qpat_assum `ptr_stage_placements _ _`
          (strip_assume_tac o REWRITE_RULE[ptr_stage_placements_def]) >>
        simp[] >> qexists_tac `g` >> simp[]) >> simp[]) >>
  (* Distinct source functions let those row choices define one map lp. *)
  mp_tac (Q.ISPECL [`C.ctx_functions`, `C'.ctx_functions`,
    `\f g p. ptr_paired_code R (\_. p) (positions:allocation |-> num # num) f g`,
    `\f p. !i. MEM i (fn_insts f) /\ i.inst_opcode = ALLOCA ==>
      IS_SOME (FLOOKUP p (Allocation i.inst_id) : num option)`]
    ptr_list_coherent_choice) >>
  impl_tac >- (BETA_TAC >> asm_rewrite_tac[]) >> simp[] >> strip_tac >>
  `LIST_REL (ptr_paired_code R pick positions) C.ctx_functions C'.ctx_functions` by
    (fs[LIST_REL_EL_EQN, ptr_paired_code_def] >> metis_tac[]) >>
  qexistsl [`R`,`pick`,`positions`] >> simp[] >>
  conj_tac
  >- (fs[o1_ctx_shape_def, o1_fn_shape_def, fn_shape_ok_def,
          wf_function_def, EVERY_MEM] >> metis_tac[]) >>
  conj_tac
  >- (qpat_x_assum `LIST_REL (ptr_paired_code _ _ _) _ _`
        (strip_assume_tac o SIMP_RULE (srw_ss ()) [LIST_REL_EL_EQN, ptr_paired_code_def]) >>
      simp[EVERY_EL] >> rpt strip_tac >>
      `n < LENGTH C.ctx_functions` by decide_tac >>
      `ALL_DISTINCT (fn_labels (EL n C.ctx_functions))` by
        (fs[o1_ctx_shape_def, o1_fn_shape_def, wf_function_def, EVERY_MEM] >>
         metis_tac[EL_MEM]) >>
      qpat_x_assum `!n. n < _ ==> R _ _ /\ _` (qspec_then `n` mp_tac) >>
      simp[] >> strip_tac >>
      simp[fn_labels_def, REWRITE_RULE[fn_labels_def] concretize_positions_labels] >>
      fs[fn_labels_def]) >>
  simp[ptr_paired_code_def, Abbr `R`]
QED

Theorem ptr_stage_paired_bridge:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\
  o1_ctx_shape C /\ o1_run_state_ok vs /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  mem_inv raw_mem_ok C vs /\
  fixed_region_reserved lo C /\ ptr_discipline lo C vs /\
  EVERY ssa_form C.ctx_functions /\
  ctx_inst_ids_distinct C /\ (?names. callee_first names C.ctx_functions) /\
  EVERY all_reachable C.ctx_functions /\
  EVERY fn_defs_reach_uses C.ctx_functions /\ max_live_eom C' = SOME eom ==>
  ?R lp positions.
    ptr_stage_placements C' positions /\
    LIST_REL (ptr_paired_code R lp positions) C.ctx_functions C'.ctx_functions /\
    EVERY (\f. fn_inst_wf f /\ retpc_shape_ok f /\ opaque_use_ok f /\
      first_block_no_phi f /\ EVERY bb_well_formed f.fn_blocks /\
      ALL_DISTINCT (fn_labels f) /\
      (!i. MEM i (fn_insts f) /\ i.inst_opcode = ALLOCA ==>
        IS_SOME (FLOOKUP (lp f) (Allocation i.inst_id)))) C.ctx_functions /\
    EVERY (\g. ALL_DISTINCT (fn_labels g)) C'.ctx_functions /\
    (!f g. ptr_paired_code R lp positions f g ==> g.fn_name = f.fn_name)
Proof
  rpt gen_tac >> mp_tac (SPEC_ALL ptr_stage_paired_bridge_static) >>
  pure_rewrite_tac[o1PassContractTheory.o1_run_state_ok_def] >>
  tautLib.TAUT_TAC
QED
