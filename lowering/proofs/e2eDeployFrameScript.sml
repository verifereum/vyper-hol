(* Code-deposit charging and settlement for the selected creation frame. *)
Theory e2eDeployFrame
Ancestors
  frameOutcome vfmExecution vfmState vfmRunFrame list words arithmetic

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

Theorem factory_deposit_outcome:
  wf_state es /\
  es.contexts = (entry,rb)::parent_entry::entry_rest /\
  entry.msgParams.outputTo = Code a /\
  run_frame es = SOME (handle_create NONE mid) /\
  mid.contexts = (ctxt,rb)::(parent,prb)::rest /\
  mid.txParams = es.txParams /\
  MAP FST ((parent,prb)::rest) = MAP FST (parent_entry::entry_rest) /\
  FRONT ((parent,prb)::rest) = FRONT (parent_entry::entry_rest) /\
  ctxt.msgParams.outputTo = Code a /\ ctxt.logs = entry.logs ++ lgs /\
  (case ctxt.returnData of [] => T | h::_ => h <> n2w 0xef) /\
  LENGTH ctxt.returnData <= max_code_size /\
  ctxt.gasUsed <= ctxt.msgParams.gasLimit /\
  ctxt.msgParams.gasLimit - ctxt.gasUsed <= parent.gasUsed /\
  LENGTH parent.stack < stack_limit ==>
  ?es' factory'.
    run_call es = SOME (INL (),es') /\
    es'.contexts = (factory',prb)::rest /\
    factory'.pc = SUC parent.pc /\ factory'.returnData = [] /\
    if ctxt.gasUsed + code_deposit_cost * LENGTH ctxt.returnData <=
         ctxt.msgParams.gasLimit then
      frame_outcome es (INL ()) es' NONE ctxt.returnData lgs /\
      (lookup_account a es'.rollback.accounts).code = ctxt.returnData /\
      es'.rollback.tStorage = mid.rollback.tStorage /\
      es'.rollback.toDelete = mid.rollback.toDelete /\
      factory'.stack = w2w a :: parent.stack
    else
      creation_resource_starved es (INL ()) es' /\
      es'.rollback = rb /\ factory'.stack = 0w :: parent.stack
Proof
  strip_tac >>
  drule_all (INST_TYPE [alpha |-> ``:unit``] deploy_create) >>
  simp[] >> disch_then assume_tac >>
  Cases_on `ctxt.gasUsed + code_deposit_cost * LENGTH ctxt.returnData <=
            ctxt.msgParams.gasLimit` >> fs[]
  >- (qmatch_asmsub_abbrev_tac `run_frame es = SOME (INR NONE,pre)` >>
      qabbrev_tac `charged = ctxt with gasUsed :=
        ctxt.gasUsed + code_deposit_cost * LENGTH ctxt.returnData` >>
      `pre.contexts = (charged,rb)::(parent,prb)::rest /\
       charged.msgParams.outputTo = Code a /\
       charged.gasUsed <= charged.msgParams.gasLimit /\
       charged.msgParams.gasLimit - charged.gasUsed <= parent.gasUsed` by
         (gvs[Abbr`pre`, Abbr`charged`] >> decide_tac) >>
      `~vfm_abort NONE` by simp[vfm_abort_def] >>
      drule_all run_frame_call >> strip_tac >>
      mp_tac (Q.INST [`e` |-> `NONE`, `pre` |-> `pre`, `ctxt` |-> `charged`]
                     handle_exception_factory_deposit) >>
      impl_tac >- gvs[] >> strip_tac >> gvs[] >>
      conj_tac
      >- (`pre.txParams = es.txParams` by simp[Abbr`pre`] >>
          simp[frame_outcome_def, vfm_abort_def] >>
          simp[Abbr`charged`]) >>
      simp[Abbr`pre`, vfmExecutionPropTheory.lookup_account_update_account_same]) >>
  `~vfm_abort (SOME OutOfGas)` by simp[vfm_abort_def] >>
  drule_all run_frame_call >> strip_tac >>
  mp_tac (Q.INST [`e` |-> `SOME OutOfGas`, `pre` |-> `mid`]
                 handle_exception_factory_deposit) >>
  impl_tac >- gvs[] >> strip_tac >> gvs[] >>
  simp[creation_resource_starved_def, frame_outcome_def, vfm_abort_def] >>
  metis_tac[]
QED

Theorem deploy_handle_create_out_of_gas:
  es.contexts = (c,rb)::rest /\ c.msgParams.outputTo = Code target /\
  c.gasUsed + code_deposit_cost * max_code_size <= c.msgParams.gasLimit /\
  FST (handle_create NONE es : unit execution_result) = INR (SOME OutOfGas) ==>
  max_code_size < LENGTH c.returnData
Proof
  strip_tac >> CCONTR_TAC >> gvs[arithmeticTheory.NOT_LESS] >>
  `code_deposit_cost * LENGTH c.returnData <=
   code_deposit_cost * max_code_size` by simp[] >>
  Cases_on `case c.returnData of h::_ => h <> n2w 0xef | [] => T`
  >- (drule_all (INST_TYPE [alpha |-> ``:unit``] deploy_create) >>
      simp[] >> strip_tac >> gvs[]) >>
  qpat_x_assum `FST _ = _` mp_tac >>
  simp[handle_create_def, get_return_data_def, get_output_to_def,
       bind_def, ignore_bind_def, get_current_context_def, return_def,
       assert_def, fail_def] >>
  Cases_on `c.returnData` >> gvs[]
QED

Theorem deposit_root_out_of_gas[local]:
  es.contexts = [(entry,rb)] /\ pre.contexts = [(ctxt,prb)] /\
  pre.txParams = es.txParams /\
  handle_exception (SOME OutOfGas) pre = (r,s) ==>
  creation_resource_starved es r s
Proof
  strip_tac >>
  gvs[handle_exception_def, get_gas_left_def, bind_def,
      ignore_bind_def, get_current_context_def, return_def,
      consume_gas_def, set_current_context_def, assert_def] >>
  Cases_on `ctxt.msgParams.gasLimit - ctxt.gasUsed + ctxt.gasUsed <=
            ctxt.msgParams.gasLimit` >>
  gvs[set_return_data_def, bind_def, get_current_context_def,
      return_def, set_current_context_def, get_num_contexts_def,
      reraise_def, creation_resource_starved_def, frame_outcome_def]
QED

Theorem deposit_settle[local]:
  wf_state es /\ es.contexts = (entry,rb)::rest /\
  run_frame es = SOME (INR e,pre) /\
  pre.contexts = (ctxt,mrb)::parents /\ pre.txParams = es.txParams /\
  MAP FST parents = MAP FST rest /\ FRONT parents = FRONT rest /\
  (!parent prb tail. parents = (parent,prb)::tail ==>
    mrb = rb /\ ctxt.gasUsed <= ctxt.msgParams.gasLimit /\
    ctxt.msgParams.gasLimit - ctxt.gasUsed <= parent.gasUsed /\
    LENGTH parent.stack < stack_limit) /\
  entry.msgParams.outputTo = Code a /\ ctxt.msgParams.outputTo = Code a /\
  (e = NONE ==> ctxt.logs = entry.logs ++ lgs) /\
  (e = NONE \/ e = SOME OutOfGas) ==>
  ?r s. run_call es = SOME (r,s) /\
    if e = NONE then
      frame_outcome es r s NONE ctxt.returnData lgs /\ s.rollback = pre.rollback
    else creation_resource_starved es r s
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `~vfm_abort e` by metis_tac[vfm_abort_def] >>
  drule_all run_frame_call >> strip_tac >>
  Cases_on `parents`
  >- (Cases_on `rest` >> fs[] >>
      Cases_on `e = NONE` >> gvs[]
      >- (simp[handle_exception_def, get_num_contexts_def, bind_def,
               return_def, reraise_def, frame_outcome_def] >> metis_tac[]) >>
      Cases_on `handle_exception (SOME OutOfGas) pre` >> simp[] >>
      irule deposit_root_out_of_gas >> metis_tac[]) >>
  rename1 `pre.contexts = (ctxt,mrb)::p::older` >>
  PairCases_on `p` >> Cases_on `rest` >> gvs[]
  >- (drule (Q.INST [`e` |-> `NONE`] handle_exception_factory_deposit) >>
      disch_then (qspec_then `a` mp_tac) >>
      (impl_tac >- simp[]) >> strip_tac >> gvs[] >>
      simp[frame_outcome_def] >> metis_tac[]) >>
  drule (Q.INST [`e` |-> `SOME OutOfGas`] handle_exception_factory_deposit) >>
  disch_then (qspec_then `a` mp_tac) >>
  (impl_tac >- simp[]) >> strip_tac >> gvs[] >>
  simp[creation_resource_starved_def, frame_outcome_def] >> metis_tac[]
QED

Theorem deploy_created_frame_outcome:
  wf_state es /\ es.contexts = (entry,rb)::rest /\
  entry.msgParams.outputTo = Code a /\
  run_frame es = SOME (handle_create NONE mid) /\
  mid.contexts = (ctxt,mrb)::parents /\ mid.txParams = es.txParams /\
  MAP FST parents = MAP FST rest /\ FRONT parents = FRONT rest /\
  (!parent prb tail. parents = (parent,prb)::tail ==>
    mrb = rb /\ ctxt.gasUsed <= ctxt.msgParams.gasLimit /\
    ctxt.msgParams.gasLimit - ctxt.gasUsed <= parent.gasUsed /\
    LENGTH parent.stack < stack_limit) /\
  ctxt.msgParams.outputTo = Code a /\ ctxt.returnData = out /\
  ctxt.logs = entry.logs ++ lgs /\
  (case out of [] => T | h::_ => h <> n2w 0xef) ==>
  ?r' es'. run_call es = SOME (r',es') /\
    (creation_resource_starved es r' es' \/
     frame_outcome es r' es' NONE out lgs /\
     es'.rollback.accounts =
       update_account a (lookup_account a mid.rollback.accounts with code := out)
         mid.rollback.accounts /\
     es'.rollback.tStorage = mid.rollback.tStorage /\
     es'.rollback.toDelete = mid.rollback.toDelete)
Proof
  strip_tac >>
  `(case ctxt.returnData of [] => T | h::_ => h <> n2w 0xef)` by simp[] >>
  drule_all (INST_TYPE [alpha |-> ``:unit``] deploy_create) >>
  simp[] >> strip_tac >>
  reverse (Cases_on `ctxt.gasUsed + code_deposit_cost * LENGTH out <=
                     ctxt.msgParams.gasLimit`) >> fs[]
  >- (drule_all (SIMP_RULE (srw_ss()) []
          (Q.INST [`e` |-> `SOME OutOfGas`] deposit_settle)) >> metis_tac[]) >>
  qabbrev_tac `charged = ctxt with gasUsed :=
    ctxt.gasUsed + code_deposit_cost * LENGTH out` >>
  `charged.msgParams = ctxt.msgParams /\ charged.returnData = out /\
   charged.logs = entry.logs ++ lgs /\
   charged.gasUsed <= charged.msgParams.gasLimit /\
   ctxt.gasUsed <= charged.gasUsed` by simp[Abbr `charged`] >>
  `charged.msgParams.outputTo = Code a` by simp[] >>
  `!parent prb tail. parents = (parent,prb)::tail ==>
    mrb = rb /\ charged.gasUsed <= charged.msgParams.gasLimit /\
    charged.msgParams.gasLimit - charged.gasUsed <= parent.gasUsed /\
    LENGTH parent.stack < stack_limit` by (rpt strip_tac >> fs[] >> decide_tac) >>
  Cases_on `LENGTH out <= max_code_size`
  >- (fs[] >> qmatch_asmsub_abbrev_tac `run_frame es = SOME (INR NONE, pre)` >>
      `pre.contexts = (charged,mrb)::parents /\ pre.txParams = es.txParams` by
        simp[Abbr `pre`] >>
      drule_all (SIMP_RULE (srw_ss()) []
          (Q.INST [`e` |-> `NONE`] deposit_settle)) >>
      disch_then (qx_choose_then `res` (qx_choose_then `final` strip_assume_tac)) >>
      qexistsl_tac [`res`,`final`] >> gvs[Abbr `pre`]) >>
  fs[] >> qmatch_asmsub_abbrev_tac `run_frame es = SOME (INR (SOME OutOfGas), pre)` >>
  `pre.contexts = (charged,mrb)::parents /\ pre.txParams = es.txParams` by
    simp[Abbr `pre`] >>
  drule_all (SIMP_RULE (srw_ss()) []
      (Q.INST [`e` |-> `SOME OutOfGas`] deposit_settle)) >> metis_tac[]
QED

(* Exceptional creation returns a failure word, without a memory write. *)
Theorem handle_exception_code_failure:
  pre.contexts = (ctxt,rb)::(parent,prb)::rest /\
  ctxt.msgParams.outputTo = Code a /\
  ctxt.gasUsed <= ctxt.msgParams.gasLimit /\
  ctxt.msgParams.gasLimit - ctxt.gasUsed <= parent.gasUsed /\
  LENGTH parent.stack < stack_limit ==>
  ?final. handle_exception (SOME exc) pre = (INL (),final) /\
          final.rollback = rb /\ final.txParams = pre.txParams
Proof
  strip_tac >> Cases_on `exc = Reverted` >>
  gvs[handle_exception_def, get_gas_left_def, consume_gas_def,
      get_current_context_def, set_current_context_def, get_num_contexts_def,
      pop_and_incorporate_context_def, pop_context_def, unuse_gas_def,
      set_rollback_def, get_return_data_def, get_output_to_def,
      inc_pc_def, set_return_data_def, push_stack_def, bind_def, ignore_bind_def,
      return_def, assert_def, fail_def]
QED
