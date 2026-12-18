Theory o1LabelFlowSuePreservation
Ancestors
  o1LabelFlowSuePositive o1LabelFlowSueNegative o1ContractSue
  codegenSymRel

Theorem sue_expand_function_supply_label_flow_ok:
  ir_supply_inst_ok s /\ ir_supply_covers_fn s f /\
  fn_inst_ids_distinct f /\ sue_expand_function_supply s f = (g,t) /\
  label_flow_ok (ctx with ctx_functions := [f]) ==>
  label_flow_ok (ctx with ctx_functions := [g])
Proof
  strip_tac >>
  simp[label_flow_ok_def] >> gen_tac >> strip_tac >>
  drule_all sue_expand_function_supply_negative_flow >> strip_tac >>
  simp[] >> strip_tac >>
  drule_all sue_positive_codecopy_source >> simp[]
QED

Theorem sue_row_label_flow_ok:
  fn_pass_step rpolicy (CFP_Simple VP_SingleUseExpansion) observed s fn out /\
  fn_inst_ids_distinct fn /\
  label_flow_ok (ctx with ctx_functions := [fn]) ==>
  label_flow_ok (ctx with ctx_functions := [out.fpo_function])
Proof
  strip_tac >> drule sue_pass_step_replay >> strip_tac >>
  drule_all sue_expand_function_supply_label_flow_ok >> simp[]
QED
