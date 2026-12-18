(*
 * ConcretizeMemLoc's stage contract, the memory part of row 3: every
 * access of the output is below its layout end, and the output keeps the
 * syntactic pointer discipline FmpLowering needs.
 *
 * TOP-LEVEL:
 *   concretize_stage_static_mem
 *   concretize_stage_static_ptr_ok
 *)
Theory concretizeStageStatic
Ancestors
  o1PassContract ptrDiscipline unitMemInv stackPlanGen concretizeMemLocDefs concretizeStageShape
  venomPassDispatcher cfgWf
  concretizePtrStagePairedBridge concretizePtrHistoryCoverage concretizeDecodeCutStop
  concretizePtrUniversalExtension concretizePtrCoverageStaticMem
  concretizePtrFrameRetpcShape
  concretizeAllocationFree ptrStaticDiscipline pointerConfinedDefs
  pointerConfinedProps pointerClosure lowerDloadPtrClosure passSharedDefs
  passSharedProps passTransform venomInst list pred_set

(* Why it holds (intuition, not a prescribed proof).

   The pass replaces every ALLOCA with an ASSIGN of a literal position
   from the static layout, whose end is fn_eom <= max_live_eom C'; so C'
   has no ALLOCA, its static accesses are at those positions plus the
   in-site offsets ptr_discipline lo C allows, and its PARAM and
   pointer-compare uses are the input's.  So every access of C' is below
   the layout end, or a DALLOCA access at or above the initial free
   memory pointer, which the headroom keeps above the layout end. *)
Theorem concretize_stage_static_mem_static:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\
  o1_ctx_shape C /\ (o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\ code_layout_valid vs) /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  mem_inv raw_mem_ok C vs /\
  fixed_region_reserved lo C /\ ptr_discipline F lo C vs /\
  EVERY pre_fmp_syntax_ok C.ctx_functions /\
  EVERY ssa_form C.ctx_functions /\
  ctx_inst_ids_distinct C /\ (?names. callee_first names C.ctx_functions) /\
  EVERY all_reachable C.ctx_functions /\
  EVERY fn_defs_reach_uses C.ctx_functions /\
  max_live_eom C' = SOME eom /\ eom < 2 ** 254 /\
  (ctx_has_dalloca C ==> eom <= w2n vs.vs_initial_fmp) /\
  (ctx_has_dalloca C ==> mem_inv dload_headroom_ok C vs) ==>
  mem_inv (static_mem_ok eom) C' vs
Proof
  rpt gen_tac >> strip_tac >>
  drule_all (SIMP_RULE bool_ss [PULL_EXISTS] ptr_stage_paired_bridge_static) >>
  strip_tac >>
  drule_all (SIMP_RULE bool_ss [PULL_EXISTS] ptr_stage_frame_retpc_shape_static) >>
  strip_tac >>
  `EVERY (\f. fn_inst_wf f /\ unitShapeDefs$retpc_shape_ok f /\ opaque_use_ok f /\
     first_block_no_phi f /\ EVERY bb_well_formed f.fn_blocks /\
     ALL_DISTINCT (fn_labels f) /\
     (!i. MEM i (fn_insts f) /\ i.inst_opcode = ALLOCA ==>
       IS_SOME (FLOOKUP (lp f) (Allocation i.inst_id)))) C.ctx_functions` by
    (fs[listTheory.EVERY_MEM] >> metis_tac[]) >>
  `C.ctx_entry = C'.ctx_entry` by fs[ctx_pass_stage_def] >>
  `vs.vs_vars = FEMPTY` by
    gvs[o1_run_state_ok_def, unitTransformDefsTheory.o1_initial_state_ok_def] >>
  `!ht at. ptr_chrono_history vs C' ht at ==>
     (?h a done tokens registry births PT TG saved entries H calls ws.
       ptr_paired_prefix R lp positions lo vs C C' h a ht at done tokens registry births PT TG saved entries H calls ws /\
       EVERY (\n. ~decode_stop (EL n h).po_prov (EL n h).po_taint
                              (EL n h).po_fn (EL n h).po_state) done /\
       frame_reachable_while F (\G tn f inst s. ~decode_stop G tn f s)
         vs C a.po_stack a.po_params a.po_prov a.po_taint a.po_fn a.po_inst a.po_state /\
       a.po_inst.inst_opcode <> NOP /\
       at.po_inst = concretize_inst_with_positions (lp a.po_fn) a.po_inst) \/
     (?bb i j. lookup_block at.po_state.vs_current_bb at.po_fn.fn_blocks = SOME bb /\
       revert_forward_pair bb i j /\
       i < at.po_state.vs_inst_idx /\ at.po_state.vs_inst_idx <= j) \/
     (?bb. lookup_block at.po_state.vs_current_bb at.po_fn.fn_blocks = SOME bb /\
       pure_decode_run (DROP at.po_state.vs_inst_idx bb.bb_instructions) at.po_state /\
       EXISTS (\x. decode_stop x.po_prov x.po_taint x.po_fn x.po_state) (FRONT ht))` by (
    match_mp_tac ptr_paired_history_coverage >>
    rpt conj_tac
    >~ [`ptr_chrono_step`]
    >- (rpt strip_tac >> drule_all ptr_paired_universal_extension_static >>
        disch_then ACCEPT_TAC)
    >~ [`decode_stop _ _ _ _`]
    >- (rpt strip_tac >>
        `!n. max_live_eom C' = SOME n ==> n < 2 ** 254` by fs[] >>
        drule_all ptr_paired_prefix_decode_stop_relocated >> simp[]) >>
    fs[listTheory.EVERY_MEM] >> metis_tac[]) >>
  drule_all (SIMP_RULE bool_ss [PULL_EXISTS] ptr_paired_coverage_static_mem_static) >>
  disch_then ACCEPT_TAC
QED

Theorem concretize_stage_static_mem:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\
  o1_ctx_shape C /\ o1_run_state_ok vs /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  mem_inv raw_mem_ok C vs /\
  fixed_region_reserved lo C /\ ptr_discipline F lo C vs /\
  EVERY pre_fmp_syntax_ok C.ctx_functions /\
  EVERY ssa_form C.ctx_functions /\
  ctx_inst_ids_distinct C /\ (?names. callee_first names C.ctx_functions) /\
  EVERY all_reachable C.ctx_functions /\
  EVERY fn_defs_reach_uses C.ctx_functions /\
  max_live_eom C' = SOME eom /\ eom < 2 ** 254 /\
  (ctx_has_dalloca C ==> eom <= w2n vs.vs_initial_fmp) /\
  (ctx_has_dalloca C ==> mem_inv dload_headroom_ok C vs) ==>
  mem_inv (static_mem_ok eom) C' vs
Proof
  rpt gen_tac >> mp_tac (SPEC_ALL concretize_stage_static_mem_static) >>
  pure_rewrite_tac[o1PassContractTheory.o1_run_state_ok_def] >>
  tautLib.TAUT_TAC
QED

(* ===== Row 3's syntactic pointer discipline ===== *)

(* An output instruction is an input one, or what an ALLOCA became: a NOP
   or an ASSIGN of a literal position.  Neither reads a variable. *)
Theorem concretize_inst_with_positions_cases[local]:
  concretize_inst_with_positions positions i = i \/
  ((concretize_inst_with_positions positions i).inst_opcode = NOP /\
   (concretize_inst_with_positions positions i).inst_operands = []) \/
  ((concretize_inst_with_positions positions i).inst_opcode = ASSIGN /\
   ?w. (concretize_inst_with_positions positions i).inst_operands = [Lit w])
Proof
  rw[concretize_inst_with_positions_def] >> rpt CASE_TAC >>
  simp[mk_assign_inst_def, mk_nop_inst_def]
QED

Theorem concretize_fn_pass_inst_cases[local]:
  fn_pass_step rpolicy (CFP_Simple VP_ConcretizeMemLoc) observed s fn out /\
  MEM inst (fn_insts out.fpo_function) ==>
  MEM inst (fn_insts fn) \/
  (inst.inst_opcode = NOP /\ inst.inst_operands = []) \/
  (inst.inst_opcode = ASSIGN /\ ?w. inst.inst_operands = [Lit w])
Proof
  simp[fn_pass_step_def, execute_configured_fn_pass_concretize] >>
  rpt strip_tac >> gvs[AllCaseEqs(), concretize_function_fuel_in_context_def] >>
  gvs[apply_context_concretize_layout_def, apply_concretize_layout_def] >>
  `MEM inst (fn_insts (concretize_function_with_positions
                         layout.cl_positions fn))` by fs[fn_insts_def] >>
  pop_assum mp_tac >> simp[concretize_function_with_positions_def] >>
  strip_tac >> drule clear_nops_fn_insts_subset >>
  simp[fn_insts_map_instructions, MEM_MAP] >> strip_tac >> gvs[] >>
  metis_tac[concretize_inst_with_positions_cases]
QED

Theorem concretize_fn_pass_fn_name[local]:
  fn_pass_step rpolicy (CFP_Simple VP_ConcretizeMemLoc) observed s fn out ==>
  out.fpo_function.fn_name = fn.fn_name
Proof
  simp[fn_pass_step_def, execute_configured_fn_pass_concretize] >>
  rpt strip_tac >> gvs[AllCaseEqs(), concretize_function_fuel_in_context_def] >>
  simp[apply_context_concretize_layout_def, apply_concretize_layout_def,
       concretize_function_with_positions_def, clear_nops_function_def,
       function_map_transform_def]
QED

(* The output's pointer roots are the input's: ALLOCA roots only shrink,
   and DALLOCA and PARAM instructions are kept. *)
Theorem concretize_fn_pass_fn_pv[local]:
  fn_pass_step rpolicy (CFP_Simple VP_ConcretizeMemLoc) observed s fn out ==>
  fn_pv P out.fpo_function SUBSET fn_pv P fn
Proof
  strip_tac >>
  `!inst. MEM inst (fn_insts out.fpo_function) ==>
     MEM inst (fn_insts fn) \/
     (inst.inst_opcode = NOP /\ inst.inst_operands = []) \/
     (inst.inst_opcode = ASSIGN /\ ?w. inst.inst_operands = [Lit w])` by
    metis_tac[concretize_fn_pass_inst_cases] >>
  `out.fpo_function.fn_name = fn.fn_name` by
    metis_tac[concretize_fn_pass_fn_name] >>
  `!g. FINITE (ptr_roots P g)` by
    (gen_tac >> irule SUBSET_FINITE >>
     qexists_tac `set (FLAT (MAP (\i. i.inst_outputs) (fn_insts g)))` >>
     simp[SUBSET_DEF, ptr_roots_def, alloca_roots_def, MEM_FLAT, MEM_MAP] >>
     rpt strip_tac >> gvs[inst_output_def, AllCaseEqs()] >> metis_tac[MEM]) >>
  `ptr_roots P out.fpo_function SUBSET ptr_roots P fn` by
    (simp[SUBSET_DEF, ptr_roots_def, alloca_roots_def] >>
     rpt strip_tac >> first_x_assum drule >> strip_tac >> gvs[] >>
     metis_tac[]) >>
  simp[fn_pv_def, SUBSET_DEF] >>
  ho_match_mp_tac pointer_derived_vars_induction >> simp[] >> conj_tac
  >- (rpt strip_tac >> irule roots_in_pointer_derived_vars >>
      fs[SUBSET_DEF]) >>
  rpt strip_tac >> first_x_assum drule >> strip_tac >>
  gvs[is_pointer_preserving_op_def] >>
  irule pointer_derived_vars_closed >> metis_tac[]
QED

Theorem concretize_fn_pass_static_ptr_ok:
  fn_pass_step rpolicy (CFP_Simple VP_ConcretizeMemLoc) observed s fn out /\
  fn_static_ptr_ok P fn ==>
  fn_static_ptr_ok P out.fpo_function
Proof
  strip_tac >>
  `!inst. MEM inst (fn_insts out.fpo_function) ==>
     MEM inst (fn_insts fn) \/
     (inst.inst_opcode = NOP /\ inst.inst_operands = []) \/
     (inst.inst_opcode = ASSIGN /\ ?w. inst.inst_operands = [Lit w])` by
    metis_tac[concretize_fn_pass_inst_cases] >>
  `out.fpo_function.fn_name = fn.fn_name` by
    metis_tac[concretize_fn_pass_fn_name] >>
  `fn_pv P out.fpo_function SUBSET fn_pv P fn` by
    metis_tac[concretize_fn_pass_fn_pv] >>
  `pre_fmp_syntax_ok fn ==> pre_fmp_syntax_ok out.fpo_function` by
    (strip_tac >> qpat_x_assum `fn_pass_step _ _ _ _ _ _` mp_tac >>
     simp[fn_pass_step_def, execute_configured_fn_pass_concretize, AllCaseEqs()] >>
     strip_tac >> gvs[] >>
     drule_all concretize_function_in_context_pre_fmp_syntax_ok >> simp[]) >>
  fs[fn_static_ptr_ok_def] >> conj_tac
  >- (gen_tac >> strip_tac >>
      qpat_x_assum `!i. MEM i (fn_insts out.fpo_function) ==> _`
        (drule_then strip_assume_tac)
      >- (qpat_x_assum `!i. MEM i (fn_insts fn) ==> _`
            (drule_then strip_assume_tac)
          >- simp[] >>
          fs[ptr_use_static_ok_def, SUBSET_DEF] >> metis_tac[]) >>
      fs[ptr_use_static_ok_def, is_pointer_preserving_op_def]) >>
  fs[affine_pointer_ops_def, GSYM fn_pv_def, SUBSET_DEF] >>
  rpt gen_tac >> strip_tac >>
  `MEM inst (fn_insts out.fpo_function)` by
    (simp[fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat, MEM_FLAT, MEM_MAP] >>
     metis_tac[]) >>
  first_x_assum drule >> strip_tac >> gvs[] >>
  `?bb'. MEM bb' fn.fn_blocks /\ MEM inst bb'.bb_instructions` by
    (gvs[fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat, MEM_FLAT, MEM_MAP] >>
     metis_tac[]) >>
  metis_tac[]
QED

(* Row 3's syntactic pointer fact: ConcretizeMemLoc keeps fn_static_ptr_ok
   with the same P, since it only shrinks fn_pv. *)
Theorem concretize_stage_static_ptr_ok:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc) view C C' /\
  EVERY (fn_static_ptr_ok P) C.ctx_functions ==>
  EVERY (fn_static_ptr_ok P) C'.ctx_functions
Proof
  simp[ctx_pass_stage_def] >> rpt strip_tac >>
  fs[LIST_REL_EL_EQN, EVERY_EL] >> rpt strip_tac >>
  `n < LENGTH C.ctx_functions` by simp[] >>
  qpat_x_assum `!n. _ ==> ?observed s out. _`
    (qspec_then `n` mp_tac) >> simp[] >> strip_tac >>
  metis_tac[concretize_fn_pass_static_ptr_ok]
QED
