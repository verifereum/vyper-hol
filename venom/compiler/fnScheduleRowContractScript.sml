Theory fnScheduleRowContract
Ancestors
  o2PassContract o1PassContract o1FnScheduleDecompHelpers list

Definition rows_step_contract_with_shape_def:
  rows_step_contract_with_shape shape R k rpolicy pass <=>
    !observed s fn out.
      fn_pass_step rpolicy pass observed s fn out /\
      o1_ctx_shape_at shape observed.cu_context /\ ir_supply_inst_ok s /\
      EVERY (\g. ?j. R j g) observed.cu_context.ctx_functions /\
      R k fn ==>
      o1_fn_shape_at shape observed.cu_context out.fpo_function /\
      fresh_names_ok s fn out.fpo_function /\
      label_map_sources_ok fn out.fpo_function out.fpo_label_map /\
      ir_supply_inst_ok out.fpo_supply /\
      R (SUC k) out.fpo_function
End

Definition rows_step_contracts_from_with_shape_def:
  (rows_step_contracts_from_with_shape shape R rpolicy k [] <=> T) /\
  (rows_step_contracts_from_with_shape shape R rpolicy k (pass::passes) <=>
     rows_step_contract_with_shape shape R k rpolicy pass /\
     rows_step_contracts_from_with_shape shape R rpolicy (SUC k) passes)
End

Theorem rows_step_contract_with_shape_o1:
  rows_step_contract_with_shape ShapeO1 = rows_step_contract
Proof
  simp[FUN_EQ_THM, rows_step_contract_with_shape_def, rows_step_contract_def]
QED

Theorem rows_step_contracts_from_with_shape_o1:
  !passes k. rows_step_contracts_from_with_shape ShapeO1 R rpolicy k passes <=>
             rows_step_contracts_from R rpolicy k passes
Proof
  Induct >> simp[rows_step_contracts_from_with_shape_def, rows_step_contracts_from_def,
                 rows_step_contract_with_shape_o1]
QED
