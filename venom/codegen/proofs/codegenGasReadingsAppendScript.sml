Theory codegenGasReadingsAppend
Ancestors
  cfgNormSupplySim frameRel fnBlockBodySteps codegenSymRel asmSymBridge
  stateFrame venomState contextCodegenRel codegenRel asmSem asmSymSem list
val _ = Parse.hide "cp";

Theorem supply_state_agree_gas_readings_append:
  supply_state_agree fn st st' ==>
  supply_state_agree fn
    (st with vs_gas_readings := st.vs_gas_readings ++ pad)
    (st' with vs_gas_readings := st'.vs_gas_readings ++ pad)
Proof
  simp[supply_state_agree_def, execution_frame_def, lookup_var_def,
       venom_state_component_equality]
QED

Triviality operand_val_frame_view_gas_readings_append:
  operand_val (frame_view fn ra (vs with vs_gas_readings := vs.vs_gas_readings ++ pad)) lo op =
  operand_val (frame_view fn ra vs) lo op
Proof
  Cases_on `op` >> simp[operand_val_def, frame_view_def]
QED

Theorem fn_frame_inv_gas_readings_append:
  fn_frame_inv ctx cp lo fn ra rest mem0 ps vs as ==>
  fn_frame_inv ctx cp lo fn ra rest mem0 ps
    (vs with vs_gas_readings := vs.vs_gas_readings ++ pad)
    (as with as_gas_readings := as.as_gas_readings ++ pad)
Proof
  simp[fn_frame_inv_def, context_venom_asm_rel_def, plan_stack_rel_def, plan_spill_rel_def,
       operand_val_frame_view_gas_readings_append] >>
  simp[frame_view_def]
QED

Theorem body_plan_inv_reloc_gas_readings_append:
  body_plan_inv_reloc rpolicy unit cpl prog ctx lo o2pc i fn r liveness dfg cfg ch
    growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
    block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0 vs as
    ra pc_ret rest mem0 ==>
  body_plan_inv_reloc rpolicy unit cpl prog ctx lo o2pc i fn r liveness dfg cfg ch
    growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
    block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0
    (vs with vs_gas_readings := vs.vs_gas_readings ++ pad)
    (as with as_gas_readings := as.as_gas_readings ++ pad)
    ra pc_ret rest mem0
Proof
  simp[body_plan_inv_reloc_def, operand_val_frame_view_gas_readings_append] >>
  strip_tac >> drule_then (qspec_then `pad` assume_tac) fn_frame_inv_gas_readings_append >>
  gvs[] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem asm_sym_rel_own_gas_readings_append:
  asm_sym_rel_own lo p env own cs ss ==>
  asm_sym_rel_own lo p env own
    (cs with as_gas_readings := cs.as_gas_readings ++ pad)
    (ss with sym_base := ss.sym_base with
       as_gas_readings := ss.sym_base.as_gas_readings ++ pad)
Proof
  simp[asm_sym_rel_own_def, asm_state_component_equality] >>
  rpt strip_tac >>
  first_x_assum drule >> simp[]
QED

Theorem sym_frame_inv_own_gas_readings_append:
  sym_frame_inv_own lo p env own ctx cp fn ret srest labs0 ps cs ss ==>
  sym_frame_inv_own lo p env own ctx cp fn ret srest labs0 ps
    (cs with as_gas_readings := cs.as_gas_readings ++ pad)
    (ss with sym_base := ss.sym_base with
       as_gas_readings := ss.sym_base.as_gas_readings ++ pad)
Proof
  simp[sym_frame_inv_own_def, sym_kinds_ok_def] >>
  strip_tac >> irule asm_sym_rel_own_gas_readings_append >> first_assum ACCEPT_TAC
QED
