(* Creation-frame completion after the initcode has returned its bytes.
   TOP-LEVEL: deploy_frame_complete, deploy_handle_step_out_of_gas,
              deploy_run_frame_deposit_oog.
   This hook does not establish reachability of that return state. *)
Theory e2eDeployFrame
Ancestors
  frameOutcome vfmExecution vfmState list words

Theorem deploy_exception_none[local]:
  s.contexts = [(c,rb)] ==>
  handle_exception NONE s = (INR NONE,s)
Proof
  simp[handle_exception_def, get_num_contexts_def, bind_def,
       return_def, reraise_def]
QED

Theorem deploy_exception_out_of_gas[local]:
  s.contexts = [(c,rb)] /\
  t.contexts = [(d,rb')] /\ t.txParams = s.txParams /\
  handle_exception (SOME OutOfGas) t = (r,u) ==>
  creation_resource_starved s r u
Proof
  strip_tac >>
  gvs[handle_exception_def, get_gas_left_def, bind_def,
      ignore_bind_def, get_current_context_def, return_def,
      consume_gas_def, set_current_context_def, assert_def] >>
  Cases_on `d.msgParams.gasLimit - d.gasUsed + d.gasUsed <=
            d.msgParams.gasLimit` >>
  gvs[set_return_data_def, bind_def, get_current_context_def,
      return_def, set_current_context_def, get_num_contexts_def,
      reraise_def, creation_resource_starved_def, frame_outcome_def]
QED

Theorem deploy_create:
  s.contexts = (c,rb)::rest /\
  c.msgParams.outputTo = Code target /\
  (case c.returnData of h::_ => h <> n2w 0xef | [] => T) ==>
  handle_create NONE s =
    if c.gasUsed + code_deposit_cost * LENGTH c.returnData <= c.msgParams.gasLimit then
      if LENGTH c.returnData <= max_code_size then
        ((INR NONE : unit + exception option),
         s with <|
           contexts := (c with gasUsed := c.gasUsed + code_deposit_cost * LENGTH c.returnData,rb)::rest;
           rollback := s.rollback with accounts := update_account target
             (lookup_account target s.rollback.accounts with code := c.returnData)
             s.rollback.accounts |>)
      else
        (INR (SOME OutOfGas),
         s with contexts := (c with gasUsed := c.gasUsed + code_deposit_cost * LENGTH c.returnData,rb)::rest)
    else (INR (SOME OutOfGas),s)
Proof
  strip_tac >>
  simp[handle_create_def, get_return_data_def, get_output_to_def,
       bind_def, ignore_bind_def, get_current_context_def, return_def,
       assert_def, consume_gas_def, set_current_context_def] >>
  Cases_on `c.gasUsed + code_deposit_cost * LENGTH c.returnData <=
            c.msgParams.gasLimit` >>
  simp[bind_def, ignore_bind_def, return_def, update_accounts_def,
       reraise_def] >>
  Cases_on `LENGTH c.returnData <= max_code_size` >> simp[] >>
  simp[vfmContextTheory.execution_state_component_equality,
       vfmContextTheory.rollback_state_component_equality]
QED

Theorem deploy_run_frame_deposit_oog:
  LENGTH es.contexts = 1 /\
  step_inner es = (INR NONE,pre) /\
  pre.contexts = [(c,rb)] /\
  c.msgParams.outputTo = Code target /\
  (case c.returnData of h::_ => h <> n2w 0xef | [] => T) /\
  c.msgParams.gasLimit < c.gasUsed + code_deposit_cost * LENGTH c.returnData ==>
  run_frame es = SOME (INR (SOME OutOfGas),pre) /\ frame_raises es OutOfGas
Proof
  strip_tac >>
  `run_frame es = SOME (INR (SOME OutOfGas),pre)` by
    (irule frameGasTheory.run_frame_terminal >>
     qexistsl_tac [`NONE`,`pre`] >>
     drule_all deploy_create >>
     simp[vfm_abort_def, arithmeticTheory.NOT_LESS_EQUAL]) >>
  simp[frameGasTheory.frame_raises_def, vfm_abort_def] >> metis_tac[]
QED

(* Gas deposit and the runtime size limit can fail with OutOfGas, already
   covered by creation_resource_starved. The prefix guard concerns all returned
   bytes, including the immutable suffix. No gas or size bound is assumed. *)
Theorem deploy_frame_complete:
  !es ctxt rb target.
    es.contexts = [(ctxt, rb)] /\
    ctxt.msgParams.outputTo = Code target /\
    (case ctxt.returnData of h::_ => h <> n2w 0xef | [] => T) ==>
    ?r es'.
      handle_step NONE es = (r, es') /\
      (creation_resource_starved es r es' \/
       (frame_outcome es r es' NONE ctxt.returnData [] /\
        es'.rollback.accounts =
          update_account target
            (lookup_account target es.rollback.accounts with code := ctxt.returnData)
            es.rollback.accounts /\
        es'.rollback.tStorage = es.rollback.tStorage /\
        es'.rollback.toDelete = es.rollback.toDelete))
Proof
  rpt strip_tac >>
  drule_all deploy_create >> simp[] >> strip_tac >>
  simp[handle_step_def, vfm_abort_def, handle_def] >>
  reverse (Cases_on `ctxt.gasUsed + code_deposit_cost * LENGTH ctxt.returnData <=
            ctxt.msgParams.gasLimit`)
  >- (gvs[] >>
      Cases_on `handle_exception (SOME OutOfGas) es` >> asm_rewrite_tac[] >>
      simp[] >>
      disj1_tac >> irule deploy_exception_out_of_gas >>
      metis_tac[]) >>
  Cases_on `LENGTH ctxt.returnData <= max_code_size`
  >- (gvs[] >>
      simp[deploy_exception_none, frame_outcome_def] >>
      disj2_tac >> simp[] >> metis_tac[]) >>
  gvs[] >>
  qmatch_goalsub_abbrev_tac `handle_exception (SOME OutOfGas) charged` >>
  Cases_on `handle_exception (SOME OutOfGas) charged` >> gvs[] >>
  disj1_tac >> irule deploy_exception_out_of_gas >>
  conj_tac >- metis_tac[] >>
  goal_assum (drule_at Any) >> simp[Abbr `charged`]
QED

(* With gas for the largest allowed deposit, the creation frame's halt
   handler ends in OutOfGas only on an oversized deposit. *)
Theorem deploy_handle_step_out_of_gas:
  !es c rb target.
    es.contexts = [(c,rb)] /\ c.msgParams.outputTo = Code target /\
    c.gasUsed + code_deposit_cost * max_code_size <= c.msgParams.gasLimit /\
    FST (handle_step NONE es) = INR (SOME OutOfGas) ==>
    max_code_size < LENGTH c.returnData
Proof
  rpt strip_tac >> CCONTR_TAC >> gvs[arithmeticTheory.NOT_LESS] >>
  `code_deposit_cost * LENGTH c.returnData <=
   code_deposit_cost * max_code_size` by simp[] >>
  Cases_on `case c.returnData of h::_ => h <> n2w 0xef | [] => T`
  >- (drule_all deploy_create >> simp[] >> strip_tac >>
      gvs[handle_step_def, vfm_abort_def, handle_def] >>
      gvs[deploy_exception_none]) >>
  `handle_create NONE es =
     ((INR (SOME InvalidContractPrefix) : unit + exception option), es)` by
    (simp[handle_create_def, get_return_data_def, get_output_to_def,
          bind_def, ignore_bind_def, get_current_context_def, return_def,
          assert_def] >>
     Cases_on `c.returnData` >> gvs[]) >>
  `c.gasUsed <= c.msgParams.gasLimit` by decide_tac >>
  qpat_x_assum `FST _ = _` mp_tac >>
  simp[handle_step_def, vfm_abort_def, handle_def] >>
  qpat_x_assum `handle_create _ _ = _` (fn th => simp[th]) >>
  simp[handle_exception_def, get_gas_left_def, bind_def,
       ignore_bind_def, get_current_context_def, return_def,
       consume_gas_def, set_current_context_def, assert_def,
       set_return_data_def, get_num_contexts_def, reraise_def]
QED
