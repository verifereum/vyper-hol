Theory o2WalkCert
Ancestors
  o2PassContract o1PassContract fnScheduleRowContract
  o2UnitShapeDefs unitShapeDefs venomPassSchedule venomPassDispatcher
  venomFnScheduleRunner irSupply venomWeakSsaDefs callLayoutDefs
  fmpRestoreCheck cfgWf venomWf venomInst list rich_list
  venomFnScheduleRunnerProps rtaSupplyProofs dretDesugarDefs
  o2UnitShapeProps icfOutputsSingle copyPhiVarOrigin pred_set

(* The label part of fn_label_refs_ok_at, for one instruction against the
   input's label list.  Since the certificate keeps block labels, the input's
   list is also the output's. *)
Definition inst_label_refs_ok_at_def:
  (inst_label_refs_ok_at ShapeO1 labels inst <=>
     !l. MEM (Label l) inst.inst_operands /\ inst.inst_opcode <> INVOKE ==>
         MEM l labels \/ reserved_label l) /\
  (inst_label_refs_ok_at ShapeO2 labels inst <=>
     !l. MEM (Label l) inst.inst_operands /\ inst.inst_opcode <> INVOKE ==>
         MEM l labels \/ reserved_label l \/ fn_data_label_operand inst l)
End

(* One output instruction.  ctx is the observed context, fn the input
   function, s the input supply. *)
Definition walk_cert_inst_def:
  walk_cert_inst sh ctx fn s oi <=>
    inst_wf oi /\ inst_shape_ok_at sh oi /\
    inst_label_refs_ok_at sh (fn_labels fn) oi /\
    (oi.inst_opcode = INVOKE ==>
       ?l rest. oi.inst_operands = Label l :: rest /\ MEM l (ctx_fn_names ctx)) /\
    oi.inst_opcode <> DRET /\
    (ctx.ctx_entry = SOME fn.fn_name ==>
       ~is_param_opcode oi.inst_opcode /\ ~MEM oi.inst_opcode [RET; RETFMP; DRET]) /\
    (ctx.ctx_entry <> SOME fn.fn_name ==> ~MEM oi.inst_opcode [STOP; RETURN]) /\
    (MEM oi.inst_id (fn_ir_inst_ids fn) \/ ~MEM oi.inst_id s.irs_used_inst_ids)
End

Definition walk_cert_def:
  walk_cert sh px ctx s fn out <=>
    let fn' = out.fpo_function in
    (* blocks: same labels in the same order, no label map *)
    MAP (\bb. bb.bb_label) fn'.fn_blocks = MAP (\bb. bb.bb_label) fn.fn_blocks /\
    out.fpo_label_map = [] /\
    (* CFG edges only shrink *)
    (!a b. fn_cfg_edge fn' a b ==> fn_cfg_edge fn a b) /\
    (* block form and ids: carried per pass *)
    EVERY bb_well_formed fn'.fn_blocks /\
    fn_inst_ids_distinct fn' /\
    first_block_no_phi fn' /\
    (* Opaque uses and return-PC shape are preserved. *)
    (retpc_shape_ok fn /\ opaque_use_ok fn ==>
       retpc_shape_ok fn' /\ opaque_use_ok fn') /\
    (* every output instruction *)
    EVERY (walk_cert_inst sh ctx fn s) (fn_insts fn') /\
    (* New variable names have the pass's mint prefix. *)
    (!v. MEM v (fn_ir_vars fn') ==> MEM v (fn_ir_vars fn) \/ isPREFIX px v) /\
    (* supply: an id it newly marks used is below its next id *)
    (!id. MEM id out.fpo_supply.irs_used_inst_ids ==>
          MEM id s.irs_used_inst_ids \/ id < out.fpo_supply.irs_next_inst)
End

Theorem walk_cert_block_shape[local]:
  fn_labels dst = fn_labels src /\
  (!a b. fn_cfg_edge dst a b ==> fn_cfg_edge src a b) /\
  EVERY bb_well_formed dst.fn_blocks /\ fn_inst_ids_distinct dst /\
  wf_function src /\ first_block_no_preds src ==>
  wf_function dst /\ first_block_no_preds dst /\
  fn_entry_label dst = fn_entry_label src /\
  (EVERY (\bb. ~reserved_label bb.bb_label) dst.fn_blocks <=>
   EVERY (\bb. ~reserved_label bb.bb_label) src.fn_blocks)
Proof
  strip_tac >>
  `dst.fn_blocks <> [] /\
   (HD dst.fn_blocks).bb_label = (HD src.fn_blocks).bb_label /\
   fn_entry_label dst = fn_entry_label src` by
    (fs[wf_function_def, fn_has_entry_def] >>
     Cases_on `src.fn_blocks` >> Cases_on `dst.fn_blocks` >>
     gvs[fn_labels_def, fn_entry_label_def, entry_block_def]) >>
  conj_tac
  >- (fs[wf_function_def, fn_has_entry_def, EVERY_MEM] >>
      fs[fn_succs_closed_def, fn_cfg_edge_def] >> metis_tac[]) >>
  conj_tac
  >- (fs[first_block_no_preds_def, EVERY_MEM, fn_cfg_edge_def] >>
      metis_tac[]) >>
  qpat_x_assum `fn_labels dst = fn_labels src`
    (mp_tac o AP_TERM ``EVERY (\l. ~reserved_label l)``) >>
  simp[fn_labels_def, EVERY_MAP, combinTheory.o_DEF]
QED

Theorem walk_cert_label_refs[local]:
  fn_labels dst = fn_labels src /\
  EVERY (walk_cert_inst sh ctx src s) (fn_insts dst) ==>
  fn_label_refs_ok_at sh dst
Proof
  Cases_on `sh` >>
  simp[fn_label_refs_ok_at_cases, EVERY_MEM, walk_cert_inst_def,
       inst_label_refs_ok_at_def] >>
  metis_tac[]
QED

Theorem dalloca_outputs_not_copy_phi_var[local]:
  origin <> DALLOCA /\ icf_outputs_single_def {DALLOCA} fn /\
  MEM inst (fn_insts fn) /\ inst.inst_opcode = DALLOCA /\
  MEM v inst.inst_outputs ==>
  ~copy_phi_var origin fn v
Proof
  strip_tac >> strip_tac >>
  `inst.inst_opcode IN {DALLOCA}` by simp[] >>
  `!other. MEM other (fn_insts fn) /\ MEM v other.inst_outputs ==>
           other = inst` by metis_tac[icf_outputs_single_def_writer] >>
  drule copy_phi_var_has_writer >> strip_tac >> res_tac >> gvs[]
QED

(* The DALLOCA output clause is identical at ShapeO1 and ShapeO2. *)
Theorem dalloca_outputs_not_opaque[local]:
  icf_outputs_single_def {DALLOCA} fn /\ MEM inst (fn_insts fn) /\
  inst.inst_opcode = DALLOCA /\ MEM v inst.inst_outputs ==>
  ~gas_var fn v /\ ~retpc_var fn v
Proof
  simp[gas_var_def, retpc_var_def] >> strip_tac >> conj_tac >>
  irule dalloca_outputs_not_copy_phi_var >> simp[] >> metis_tac[]
QED

(* The generic lemma.  Its premises are those of rows_step_contract_with_shape
   less the row, plus the certificate.  The row step R k ==> R (SUC k) stays
   with the per-conjunct lemmas (row-table.md).  For sh = ShapeO1 it is the
   structural half of the landed O1 contracts for the passes that keep
   their blocks: LowerDload, ConcretizeMemLoc, FmpLowering, MakeSSA, SUE
   and DFT. *)
Theorem walk_cert_structural_nonopaque_dalloca:
  !sh px rp pass observed s fn out.
    fn_pass_step rp pass observed s fn out /\
    o1_ctx_shape_at sh observed.cu_context /\ ir_supply_inst_ok s /\
    walk_cert sh px observed.cu_context s fn out /\
    (!i v. MEM i (fn_insts out.fpo_function) /\ i.inst_opcode = DALLOCA /\
           MEM v i.inst_outputs ==>
           ~gas_var out.fpo_function v /\ ~retpc_var out.fpo_function v) ==>
    o1_fn_shape_at sh observed.cu_context out.fpo_function /\
    fresh_names_ok s fn out.fpo_function /\
    label_map_sources_ok fn out.fpo_function out.fpo_label_map /\
    ir_supply_inst_ok out.fpo_supply
Proof
  rpt gen_tac >> strip_tac >>
  fs[fn_pass_step_def] >>
  drule lookup_unique_function_member >> strip_tac >>
  `o1_fn_shape_at sh observed.cu_context fn` by
    (Cases_on `sh` >>
     fs[o1_ctx_shape_at_def, o1_ctx_shape_def, EVERY_MEM]) >>
  fs[walk_cert_def] >>
  `fn_labels out.fpo_function = fn_labels fn` by simp[fn_labels_def] >>
  conj_tac
  >- (
    `fn_label_refs_ok_at sh out.fpo_function` by
      (irule walk_cert_label_refs >> metis_tac[]) >>
    `wf_function fn /\ first_block_no_preds fn /\ fn_shape_ok_at sh fn` by
      (Cases_on `sh` >> fs[o1_fn_shape_at_def, o1_fn_shape_def]) >>
    drule_all walk_cert_block_shape >> strip_tac >>
    fs[fn_shape_ok_at_components] >>
    Cases_on `sh` >>
    fs[o1_fn_shape_at_def, o1_fn_shape_def, fn_label_refs_ok_at_def,
       fn_shape_ok_at_components, fn_shape_ok_def] >>
    gvs[walk_cert_inst_def, EVERY_MEM, fn_inst_wf_def, fn_insts_def,
        fn_insts_blocks_MEM, fn_invoke_ok_def, no_dret_def,
        entry_fn_no_return_def, entry_fn_no_params_def] >>
    metis_tac[]) >>
  conj_tac
  >- (simp[fresh_names_ok_def] >>
      qpat_x_assum `EVERY (walk_cert_inst _ _ _ _) _` mp_tac >>
      simp[EVERY_MEM, walk_cert_inst_def, fn_insts_def, fn_ir_inst_ids_def,
           GSYM fn_insts_blocks_inst_ids, MEM_MAP] >>
      metis_tac[]) >>
  simp[label_map_sources_ok_def] >>
  fs[ir_supply_extends_def, ir_supply_inst_ok_def, EVERY_MEM] >>
  metis_tac[arithmeticTheory.LESS_LESS_EQ_TRANS]
QED

Theorem walk_cert_structural:
  !sh px rp pass observed s fn out.
    fn_pass_step rp pass observed s fn out /\
    o1_ctx_shape_at sh observed.cu_context /\ ir_supply_inst_ok s /\
    walk_cert sh px observed.cu_context s fn out /\
    icf_outputs_single_def {DALLOCA} out.fpo_function ==>
    o1_fn_shape_at sh observed.cu_context out.fpo_function /\
    fresh_names_ok s fn out.fpo_function /\
    label_map_sources_ok fn out.fpo_function out.fpo_label_map /\
    ir_supply_inst_ok out.fpo_supply
Proof
  rpt gen_tac >> strip_tac >>
  `!i v. MEM i (fn_insts out.fpo_function) /\ i.inst_opcode = DALLOCA /\
         MEM v i.inst_outputs ==>
         ~gas_var out.fpo_function v /\ ~retpc_var out.fpo_function v` by
    metis_tac[dalloca_outputs_not_opaque] >>
  irule walk_cert_structural_nonopaque_dalloca >> simp[] >> metis_tac[]
QED

Theorem walk_cert_no_alloca_names:
  !sh ctx s fn out.
    walk_cert sh "formal_var_" ctx s fn out /\
    EVERY (\v. ~isPREFIX "alloca_" v) (fn_ir_vars fn) ==>
    EVERY (\v. ~isPREFIX "alloca_" v) (fn_ir_vars out.fpo_function)
Proof
  simp_tac bool_ss [walk_cert_def, LET_THM, EVERY_MEM] >> rpt strip_tac >>
  `MEM v (fn_ir_vars fn) \/ isPREFIX "formal_var_" v` by metis_tac[]
  >- metis_tac[] >>
  Cases_on `v` >> fs[IS_PREFIX]
QED
