Theory o2ScfgDjumpPhiFixups
Ancestors
  simplifyCfgPhiShape simplifyCfgDefs venomWf fmpStepStructural list

Definition fn_phi_labels_preds_def:
  fn_phi_labels_preds fn <=>
    !bb inst l.
      MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
      inst.inst_opcode = PHI /\ MEM (Label l) inst.inst_operands ==>
      fn_cfg_edge fn l bb.bb_label
End

Theorem fix_all_phis_phi_labels_preds:
  wf_function f /\ fn_inst_wf f ==> fn_phi_labels_preds (fix_all_phis f)
Proof
  simp[wf_function_def, fn_inst_wf_fn_insts, GSYM EVERY_MEM,
       fn_phi_labels_preds_def, GSYM pred_labels_mem, GSYM fn_cfg_edge_def] >>
  metis_tac[fix_all_phis_phi_preds, pred_labels_mem, fn_cfg_edge_def]
QED
