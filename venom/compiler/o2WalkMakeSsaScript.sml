Theory o2WalkMakeSsa
Ancestors
  o2WalkCert o2WalkCertIntro o2WalkMakeSsaShape o2WalkMakeSsaNames
  o2WalkSsaOutputs o2PassContract o1PassContract o2FnRowCheck
  o2UnitShapeDefs o2UnitShapeProps unitShapeDefs icfOutputsSingle
  o1MakeSsaStructuralShape o1MakeSsaRetpcShape o1MakeSsaOpaqueShape
  o1MakeSsaFormats o1ContractMakeSsaPtrOk makeSsaPresortShape
  makeSsaCurrentProps makeSsaCurrentPlacementDefs makeSsaDefs
  makeSsaSortedBoundary fmpStepBridge rtaSupplyProofs
  venomFnScheduleRunner venomFnScheduleRunnerProps venomPassDispatcher
  venomWf venomInst cfgWf irSupply list

Theorem make_ssa_current_fn_shape_at:
  make_ssa_precondition fn /\ o1_fn_shape_at sh ctx fn /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  make_ssa_current_fn s fn = (g,s') ==> o1_fn_shape_at sh ctx g
Proof
  strip_tac >>
  `wf_function fn /\ fn_inst_wf fn /\ first_block_no_preds fn /\ first_block_no_phi fn /\
   fn_shape_ok_at sh fn /\ fn_label_refs_ok_at sh fn /\
   fn_invoke_ok (ctx_fn_names ctx) fn /\ no_dret fn /\
   (!i v. MEM i (fn_insts fn) /\ i.inst_opcode = DALLOCA /\
          MEM v i.inst_outputs ==> ~gas_var fn v /\ ~retpc_var fn v) /\
   (ctx.ctx_entry = SOME fn.fn_name ==> entry_fn_no_return fn /\ entry_fn_no_params fn) /\
   (ctx.ctx_entry <> SOME fn.fn_name ==>
      EVERY (\i. ~MEM i.inst_opcode [STOP; RETURN]) (fn_insts fn))` by
    (Cases_on `sh` >> fs[o1_fn_shape_at_def, o1_fn_shape_def, fn_label_refs_ok_at_def] >>
     metis_tac[]) >>
  fs[fn_shape_ok_at_components] >>
  drule_all make_ssa_walk_inst_syntax >> strip_tac >>
  `g.fn_name = fn.fn_name` by metis_tac[mssa_fields] >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  `wf_function g` by metis_tac[make_ssa_current_fn_wf_function] >>
  `fn_inst_wf g` by metis_tac[make_ssa_current_fn_inst_wf] >>
  `fn_shape_ok_at sh g` by
    (simp[fn_shape_ok_at_components] >> rpt conj_tac
     >- metis_tac[make_ssa_current_fn_entry_name]
     >- metis_tac[make_ssa_current_fn_opaque_use_ok]
     >- metis_tac[make_ssa_current_fn_retpc_shape_ok]
     >> metis_tac[make_ssa_current_fn_reserved_labels]) >>
  `first_block_no_preds g /\ first_block_no_phi g` by
    metis_tac[make_ssa_sorted_first_block_no_preds, make_ssa_current_fn_first_block_no_phi] >>
  `fn_invoke_ok (ctx_fn_names ctx) g /\ no_dret g` by
    metis_tac[make_ssa_current_fn_invoke_ok, make_ssa_current_fn_no_dret] >>
  `!i v. MEM i (fn_insts g) /\ i.inst_opcode = DALLOCA /\
          MEM v i.inst_outputs ==> ~gas_var g v /\ ~retpc_var g v` by
    (rpt gen_tac >> strip_tac >> drule_all make_ssa_current_fn_dalloca_exclusions >>
     disch_then irule >> simp[]) >>
  `(ctx.ctx_entry = SOME g.fn_name ==> entry_fn_no_return g /\ entry_fn_no_params g) /\
   (ctx.ctx_entry <> SOME g.fn_name ==>
      EVERY (\i. ~MEM i.inst_opcode [STOP; RETURN]) (fn_insts g))` by
    (Cases_on `ctx.ctx_entry = SOME fn.fn_name` >> gvs[]
     >- metis_tac[make_ssa_current_fn_entry_no_return, make_ssa_current_fn_entry_no_params] >>
     irule (SRULE[] make_ssa_current_fn_nonentry_termination) >> metis_tac[]) >>
  Cases_on `sh` >>
  fs[o1_fn_shape_at_def, o1_fn_shape_def, fn_label_refs_ok_at_def] >> metis_tac[]
QED

Theorem walk_cert_make_ssa:
  fn_pass_step rp (CFP_Simple VP_MakeSSA) observed s fn out /\
  o1_ctx_shape_at sh observed.cu_context /\ ir_supply_inst_ok s /\
  make_ssa_precondition fn ==>
  walk_cert sh "formal_var_" observed.cu_context s fn out /\
  icf_outputs_single_def {DALLOCA} out.fpo_function
Proof
  strip_tac >>
  drule_all_then assume_tac walk_step_input_shape >>
  `ir_supply_covers_fn s fn` by
    metis_tac[fn_pass_step_def, lookup_unique_function_member, ir_supply_covers_unit_member] >>
  `make_ssa_current_fn s fn = (out.fpo_function,out.fpo_supply) /\ out.fpo_label_map = []` by
    gvs[fn_pass_step_def, AllCaseEqs()] >>
  `o1_fn_shape_at sh observed.cu_context out.fpo_function` by
    (irule make_ssa_current_fn_shape_at >> metis_tac[]) >>
  `wf_function fn /\ fn_inst_wf fn /\ first_block_no_preds fn /\ first_block_no_phi fn` by
    (Cases_on `sh` >> fs[o1_fn_shape_at_def, o1_fn_shape_def]) >>
  drule_all mssa_wf_ssa >> strip_tac >>
  drule_all make_ssa_sorted_cfg >> strip_tac >>
  drule_all make_ssa_sorted_wf_components >> strip_tac >>
  drule make_ssa_current_fn_labels >> strip_tac >>
  `out.fpo_function.fn_name = fn.fn_name /\ first_block_no_phi out.fpo_function /\
   retpc_shape_ok out.fpo_function /\ opaque_use_ok out.fpo_function` by
    (conj_tac >- metis_tac[mssa_fields] >>
     Cases_on `sh` >>
     fs[o1_fn_shape_at_def, o1_fn_shape_def, fn_shape_ok_def, fn_shape_ok_at_def]) >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) fn.fn_blocks) /\
   ALL_DISTINCT (fn_ir_inst_ids fn)` by
    (pure_rewrite_tac[fn_ir_inst_ids_def, lambdify block_ir_inst_ids_def] >>
     fs[wf_function_def, fn_inst_ids_distinct_def, fn_labels_def]) >>
  `EVERY (\id. MEM id s.irs_used_inst_ids) (fn_ir_inst_ids fn) /\
   ssa_vars_covered s (fn_ir_vars fn)` by
    fs[ir_supply_covers_fn_def, list_subset_def, ssa_vars_covered_def, EVERY_MEM] >>
  drule_all make_ssa_current_fn_supply_ok >> strip_tac >>
  `EVERY (walk_cert_inst sh observed.cu_context fn s) (fn_insts out.fpo_function)` by
    (irule walk_cert_insts_from_shape >> simp[fn_labels_def] >>
     fs[ssa_ids_supply_ok_def, fn_ir_inst_ids_def, GSYM fn_insts_blocks_inst_ids,
        GSYM fn_insts_def, MEM_MAP] >>
     metis_tac[]) >>
  `!v. MEM v (fn_ir_vars out.fpo_function) ==>
       MEM v (fn_ir_vars fn) \/ isPREFIX "formal_var_" v` by
    metis_tac[make_ssa_walk_var_origin] >>
  fs[walk_cert_def, wf_ssa_def, ssa_form_icf_outputs_single_def,
     ssa_ids_supply_ok_def, ir_supply_inst_ok_def, EVERY_MEM, Excl "isPREFIX"]
QED

Theorem o2_fn_row_one_make_ssa_precondition:
  o2_fn_row 1 fn ==> make_ssa_precondition fn
Proof
  simp[o2_fn_row_def, make_ssa_precondition_def] >>
  fs[EVERY_MEM, mssa_mem_fn_insts, fn_phi_operands_single_def_def,
     fn_phi_outputs_single_def_def, fn_phis_cover_preds_def,
     make_ssa_retained_phis_non_degenerate_def] >> metis_tac[]
QED

Theorem o2_walk_cert_make_ssa:
  MEM k [1; 9; 38] /\ o2_fn_row k fn /\
  (MEM k [9; 38] ==> make_ssa_precondition fn) /\
  fn_pass_step rp (CFP_Simple VP_MakeSSA) observed s fn out /\
  o1_ctx_shape_at ShapeO2 observed.cu_context /\ ir_supply_inst_ok s ==>
  walk_cert ShapeO2 "formal_var_" observed.cu_context s fn out /\
  icf_outputs_single_def {DALLOCA} out.fpo_function
Proof
  strip_tac >> irule (Q.INST [`rp` |-> `rp`] walk_cert_make_ssa) >> simp[] >>
  Cases_on `k = 1` >- metis_tac[o2_fn_row_one_make_ssa_precondition] >>
  gvs[] >> metis_tac[]
QED
