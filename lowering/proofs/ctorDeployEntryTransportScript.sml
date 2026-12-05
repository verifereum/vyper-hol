(* Reconstruct a creation frame for the unoptimized deployment program. *)
Theory ctorDeployEntryTransport
Ancestors
  ctorDeployDefs e2eDeployDefs e2eDefs e2eEntry vfmExecutionProp vfmTotalBalance
  vfmReturndataBound list rich_list

(* The deployment transaction's non-code checks are insensitive to the
   reconstructed code. *)
Theorem deploy_tx_code_update[local]:
  (constructor_args_encode tops (tx with code := code) args_bytes <=>
   constructor_args_encode tops tx args_bytes) /\
  (value_transfer_ok (tx with code := code) accounts <=>
   value_transfer_ok tx accounts) /\
  accounts_after_transfer (tx with code := code) accounts =
    accounts_after_transfer tx accounts /\
  (tx_block_fields_rel (tx with code := code) txp <=> tx_block_fields_rel tx txp) /\
  (layouts_agree tops am (tx with code := code) <=> layouts_agree tops am tx)
Proof
  simp[constructor_args_encode_def, value_transfer_ok_def,
       accounts_after_transfer_def, tx_block_fields_rel_def,
       loweringStateRelDefsTheory.tx_env_ok_def, layouts_agree_def]
QED

(* The reconstructed execution state is a root state. The original
   execution state may already have callers below its creation frame. *)
Theorem deploy_reconstructed_entry:
  !tops prog prog' cplan am tx es.
    deploy_state_rel tops (assemble prog') am tx es ==>
    ?es0.
      deploy_state_rel tops (assemble prog) am
        (tx with code := (opt_deploy_entry_state prog prog' cplan tops es).vs_code)
        es0 /\
      deploy_entry_state prog cplan tops es0 =
        (opt_deploy_entry_state prog prog' cplan tops es with
           <|vs_gas_readings := gas_readings es0;
             vs_outcomes := MAP SND (call_trace es0)|>)
Proof
  rpt gen_tac >> simp[deploy_state_rel_def] >> strip_tac >>
  qabbrev_tac `code0 = assemble prog ++ args_bytes` >>
  qabbrev_tac `ctxt0 = ctxt with msgParams :=
    (ctxt.msgParams with <|code := code0;
                          parsed := parse_code 0 FEMPTY code0|>)` >>
  qabbrev_tac `es0 = es with contexts := [(ctxt0,rb)]` >>
  `wf_state es0` by
    (qpat_x_assum `wf_state es` mp_tac >>
     simp[wf_state_def, wf_context_def, all_accounts_def,
          stack_room_ok_def, gas_stack_ok_def, outputTo_consistent_stack_def,
          outputTo_consistent_ctx_def, Abbr `es0`, Abbr `ctxt0`]) >>
  `returndata_bounded es0` by
    (qpat_x_assum `returndata_bounded es` mp_tac >>
     simp[returndata_bounded_def, Abbr `es0`, Abbr `ctxt0`]) >>
  `balance_bounded (2 ** 256 - 1) es0` by
    (qpat_x_assum `balance_bounded _ es` mp_tac >>
     simp[balance_bounded_def, all_accounts_def, Abbr `es0`]) >>
  `(opt_deploy_entry_state prog prog' cplan tops es).vs_code = code0` by
    simp[opt_deploy_entry_state_def, opt_entry_state_def,
         DROP_LENGTH_APPEND, Abbr `code0`] >>
  qexists_tac `es0` >> conj_tac
  >- (qexistsl [`ctxt0`, `rb`, `[]`, `args_bytes`] >>
      simp[deploy_tx_code_update] >>
      fs[Abbr `es0`, Abbr `ctxt0`, Abbr `code0`]) >>
  simp[deploy_entry_state_def, opt_deploy_entry_state_def, opt_entry_state_def,
       entry_venom_state_def, DROP_LENGTH_APPEND,
       Abbr `es0`, Abbr `ctxt0`, Abbr `code0`,
       venomStateTheory.venom_state_component_equality]
QED
