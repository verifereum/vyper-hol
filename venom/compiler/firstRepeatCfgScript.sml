Theory firstRepeatCfg
Ancestors
  cfgTransform venomWf venomInst list

Definition fn_first_repeat_label_def:
  fn_first_repeat_label func lbl <=>
    ?entry tail.
      fn_entry_label func = SOME entry /\
      ALL_DISTINCT (entry :: tail) /\
      MEM lbl (entry :: tail) /\
      is_fn_path func ((entry :: tail) ++ [lbl])
End

Definition fn_first_repeat_preds_bounded_def:
  fn_first_repeat_preds_bounded func <=>
    !lbl. fn_first_repeat_label func lbl ==> num_preds func lbl <= 2
End
