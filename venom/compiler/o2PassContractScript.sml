Theory o2PassContract
Ancestors
  o2UnitShapeDefs o1PassContract unitShapeDefs venomInst venomWf
  dretDesugarDefs irSupply venomPassSchedule list

(* The operand sites of data labels. Ownership (a section names it) and
   namespace disjointness are the unit's: unit_data_refs_ok. *)
Definition fn_data_label_operand_def:
  fn_data_label_operand inst l <=>
    ~reserved_label l /\
    ((inst.inst_opcode = OFFSET /\ ?d. inst.inst_operands = [Lit d; Label l]) \/
     (inst.inst_opcode = CODECOPY /\
      ?dst sz. inst.inst_operands = [dst; Label l; sz]))
End

Definition fn_label_refs_ok_at_def:
  fn_label_refs_ok_at ShapeO1 fn = fn_label_refs_ok fn /\
  fn_label_refs_ok_at ShapeO2 fn =
    !inst l. MEM inst (fn_insts fn) /\ MEM (Label l) inst.inst_operands /\
             inst.inst_opcode <> INVOKE ==>
      MEM l (fn_labels fn) \/ reserved_label l \/ fn_data_label_operand inst l
End

Definition o1_fn_shape_at_def:
  o1_fn_shape_at ShapeO1 ctx fn = o1_fn_shape ctx fn /\
  o1_fn_shape_at ShapeO2 ctx fn =
    (wf_function fn /\ fn_inst_wf fn /\
     fn_shape_ok_at ShapeO2 fn /\ first_block_no_preds fn /\ first_block_no_phi fn /\
     fn_invoke_ok (ctx_fn_names ctx) fn /\ fn_label_refs_ok_at ShapeO2 fn /\
     no_dret fn /\
     (!inst x. MEM inst (fn_insts fn) /\ inst.inst_opcode = DALLOCA /\
               MEM x inst.inst_outputs ==> ~gas_var fn x /\ ~retpc_var fn x) /\
     (ctx.ctx_entry = SOME fn.fn_name ==>
        entry_fn_no_return fn /\ entry_fn_no_params fn) /\
     (ctx.ctx_entry <> SOME fn.fn_name ==>
        EVERY (\inst. ~MEM inst.inst_opcode [STOP; RETURN]) (fn_insts fn)))
End

Definition o1_ctx_shape_at_def:
  o1_ctx_shape_at ShapeO1 ctx = o1_ctx_shape ctx /\
  o1_ctx_shape_at ShapeO2 ctx =
    (ctx_wf ctx /\ ctx_inst_ids_distinct ctx /\
     EVERY (o1_fn_shape_at ShapeO2 ctx) ctx.ctx_functions)
End

Definition walk_view_at_def:
  walk_view_at shape R rpolicy k later C' fn observed <=>
    !name g'.
      MEM name (fn_invoke_targets fn) /\
      lookup_function name C'.ctx_functions = SOME g' ==>
      ?g. lookup_function name observed.cu_context.ctx_functions = SOME g /\
          fn_steps_from (\m h. o1_fn_shape_at shape C' h /\ R m h) rpolicy k later g' g
End

Definition o1_step_contract_with_shape_def:
  o1_step_contract_with_shape shape rpolicy pass <=>
    !observed s fn out.
      fn_pass_step rpolicy pass observed s fn out /\
      o1_ctx_shape_at shape observed.cu_context /\ ir_supply_inst_ok s ==>
      o1_fn_shape_at shape observed.cu_context out.fpo_function /\
      fresh_names_ok s fn out.fpo_function /\
      label_map_sources_ok fn out.fpo_function out.fpo_label_map /\
      ir_supply_inst_ok out.fpo_supply
End

Definition o1_step_contract_at_with_shape_def:
  o1_step_contract_at_with_shape shape k rpolicy pass <=>
    !observed s fn out.
      fn_pass_step rpolicy pass observed s fn out /\
      o1_ctx_shape_at shape observed.cu_context /\ ir_supply_inst_ok s /\
      o1_fn_row k fn ==>
      o1_fn_shape_at shape observed.cu_context out.fpo_function /\
      fresh_names_ok s fn out.fpo_function /\
      label_map_sources_ok fn out.fpo_function out.fpo_label_map /\
      ir_supply_inst_ok out.fpo_supply /\
      o1_fn_row (SUC k) out.fpo_function
End

Definition o1_step_contracts_from_with_shape_def:
  (o1_step_contracts_from_with_shape shape rpolicy k [] <=> T) /\
  (o1_step_contracts_from_with_shape shape rpolicy k (pass::passes) <=>
     o1_step_contract_at_with_shape shape k rpolicy pass /\
     o1_step_contracts_from_with_shape shape rpolicy (SUC k) passes)
End

Definition o1_stage_contract_at_shape_def:
  o1_stage_contract_at_shape shape rpolicy D pass view pre I I' <=>
    !C C' vs.
      ctx_pass_stage rpolicy pass view C C' /\ pre C C' /\ dead_wf D /\
      o1_ctx_shape_at shape C /\ o1_run_state_ok vs /\ I C vs ==>
      ctx_sim_fuel (pass_fuel pass C') D C C' vs vs /\ I' C' vs
End

Definition o1_stage_contract_gas_at_shape_def:
  o1_stage_contract_gas_at_shape shape rpolicy D fo pass view pre I I' <=>
    !C C' vs'.
      ctx_pass_stage rpolicy pass view C C' /\ pre C C' /\ dead_wf D /\
      o1_ctx_shape_at shape C /\ o1_run_state_ok vs' ==>
      ?vs. fmp_variant fo vs vs' /\
           (I C vs /\ fmp_variant_room fo C' vs' ==>
            ctx_sim_fuel (pass_fuel pass C') D C C' vs vs' /\ I' C' vs')
End

Definition o1_walk_view_at_def:
  o1_walk_view_at shape rpolicy k =
    walk_view_at shape o1_fn_row rpolicy (SUC k) (DROP (SUC k) o1_fn_passes)
End

Definition o1_run_contract_at_shape_def:
  o1_run_contract_at_shape shape rpolicy D k <=>
    o1_stage_contract_at_shape shape rpolicy D (EL k o1_fn_passes) (o1_walk_view_at shape rpolicy k)
      (o1_pre k) (o1_inv D k) (o1_inv D (SUC k))
End

Definition o1_run_contract_gas_at_shape_def:
  o1_run_contract_gas_at_shape shape rpolicy D fmp k <=>
    o1_stage_contract_gas_at_shape shape rpolicy D (if k = 3 then SOME fmp else NONE)
      (EL k o1_fn_passes)
      (o1_walk_view_at shape rpolicy k) (o1_pre k) (o1_inv D k) (o1_inv D (SUC k))
End

Theorem fn_label_refs_ok_at_o1[simp]:
  fn_label_refs_ok_at ShapeO1 = fn_label_refs_ok
Proof
  simp[FUN_EQ_THM, fn_label_refs_ok_at_def]
QED

Theorem o1_fn_shape_at_o1[simp]:
  o1_fn_shape_at ShapeO1 = o1_fn_shape
Proof
  simp[FUN_EQ_THM, o1_fn_shape_at_def]
QED

Theorem o1_ctx_shape_at_o1[simp]:
  o1_ctx_shape_at ShapeO1 = o1_ctx_shape
Proof
  simp[FUN_EQ_THM, o1_ctx_shape_at_def]
QED

Theorem fn_label_refs_ok_at_cases:
  fn_label_refs_ok_at shape fn <=>
    !inst l. MEM inst (fn_insts fn) /\ MEM (Label l) inst.inst_operands /\
             inst.inst_opcode <> INVOKE ==>
      MEM l (fn_labels fn) \/ reserved_label l \/
      shape = ShapeO2 /\ fn_data_label_operand inst l
Proof
  Cases_on `shape` >> simp[fn_label_refs_ok_at_def, fn_label_refs_ok_def]
QED

Theorem o1_ctx_shape_at_member:
  o1_ctx_shape_at shape ctx /\ MEM fn ctx.ctx_functions ==>
  o1_fn_shape_at shape ctx fn
Proof
  Cases_on `shape` >> simp[o1_ctx_shape_at_def, o1_ctx_shape_def, listTheory.EVERY_MEM]
QED

Theorem o1_fn_shape_at_entry_facts:
  o1_fn_shape_at shape ctx fn ==>
  wf_function fn /\ fn_inst_wf fn /\ fn_shape_ok_at shape fn /\
  first_block_no_phi fn /\ fn_invoke_ok (ctx_fn_names ctx) fn
Proof
  Cases_on `shape` >> simp[o1_fn_shape_at_def, o1_fn_shape_def]
QED

Theorem walk_view_at_o1[simp]:
  walk_view_at ShapeO1 R rpolicy k later C' fn observed <=>
  walk_view R rpolicy k later C' fn observed
Proof
  simp[walk_view_at_def, walk_view_def,
       o1_fn_shape_at_def]
QED

Theorem o1_stage_contract_at_shape_o1[simp]:
  o1_stage_contract_at_shape ShapeO1 rpolicy D pass view pre stage_inv stage_inv' <=>
  o1_stage_contract rpolicy D pass view pre stage_inv stage_inv'
Proof
  simp[o1_stage_contract_at_shape_def, o1_stage_contract_def,
       o1_ctx_shape_at_def]
QED

Theorem o1_stage_contract_gas_at_shape_o1[simp]:
  o1_stage_contract_gas_at_shape ShapeO1 rpolicy D fo pass view pre stage_inv stage_inv' <=>
  o1_stage_contract_gas rpolicy D fo pass view pre stage_inv stage_inv'
Proof
  simp[o1_stage_contract_gas_at_shape_def, o1_stage_contract_gas_def,
       o1_ctx_shape_at_def]
QED

Theorem o1_step_contract_with_shape_o1[simp]:
  o1_step_contract_with_shape ShapeO1 rpolicy pass <=> o1_step_contract rpolicy pass
Proof
  simp[o1_step_contract_with_shape_def, o1_step_contract_def,
       o1_ctx_shape_at_def,
       o1_fn_shape_at_def]
QED

Theorem o1_step_contract_at_with_shape_o1[simp]:
  o1_step_contract_at_with_shape ShapeO1 k rpolicy pass <=>
  o1_step_contract_at k rpolicy pass
Proof
  simp[o1_step_contract_at_with_shape_def, o1_step_contract_at_def,
       o1_ctx_shape_at_def,
       o1_fn_shape_at_def]
QED

Theorem o1_step_contracts_from_with_shape_o1[simp]:
  !passes k. o1_step_contracts_from_with_shape ShapeO1 rpolicy k passes <=>
             o1_step_contracts_from rpolicy k passes
Proof
  Induct >> simp[o1_step_contracts_from_with_shape_def, o1_step_contracts_from_def]
QED

Theorem o1_walk_view_at_o1[simp]:
  o1_walk_view_at ShapeO1 rpolicy k = o1_walk_view rpolicy k
Proof
  simp[FUN_EQ_THM, o1_walk_view_at_def, o1_walk_view_def]
QED

Theorem o1_run_contract_at_shape_o1:
  o1_run_contract_at_shape ShapeO1 rpolicy D k <=> o1_run_contract rpolicy D k
Proof
  simp[o1_run_contract_at_shape_def, o1_run_contract_def]
QED

Theorem o1_run_contract_gas_at_shape_o1:
  o1_run_contract_gas_at_shape ShapeO1 rpolicy D fmp k <=>
  o1_run_contract_gas rpolicy D fmp k
Proof
  simp[o1_run_contract_gas_at_shape_def, o1_run_contract_gas_def]
QED
