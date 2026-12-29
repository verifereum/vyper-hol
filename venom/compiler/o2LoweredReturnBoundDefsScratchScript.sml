Theory o2LoweredReturnBoundDefsScratch
Ancestors
  compileVyper exprLowering vyperTypeSystem abiEncoder words

Definition cenv_return_bound_ok_def:
  cenv_return_bound_ok cenv ty <=>
    (~cenv.ce_raw_return /\ ~is_word_type ty ==>
     !c. (c = cenv \/
          ?src. src <> ty /\ arg_type_fits src ty /\ c = update_cenv_ret_abi cenv src) ==>
         n2w c.ce_max_return_size = (32w:bytes32) ==>
         c.ce_ret_enc_info = AbiCopy c.ce_max_return_size)
End
