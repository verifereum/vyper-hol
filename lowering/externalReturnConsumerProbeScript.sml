Theory externalReturnConsumerProbe
Ancestors
  externalReturnChosenWindow externalReturnPlan vyperLoweringCorrect
  loweringHalt vyperTypeABI vyperTyping vyperValue vyperABI contractABI
  e2eDefs loweringPosts bodySim compileEnv valueEncoding words list

Theorem return_consumer_frame_metadata:
  same_frame cenv cenv' /\
  abi_enc_plan env ty cenv.ce_ret_enc_info /\
  vyper_abi_size_bound env ty <= cenv.ce_max_return_size ==>
  abi_enc_plan env ty cenv'.ce_ret_enc_info /\
  vyper_abi_size_bound env ty <= cenv'.ce_max_return_size
Proof
  metis_tac[return_same_frame_plan, return_same_frame_capacity]
QED
