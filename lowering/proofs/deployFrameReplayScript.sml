(* Replay the selected frame with a memory output destination. *)
Theory deployFrameReplay
Ancestors
  vfmExecution vfmExecutionProp vfmContext vfmState callTrace frameOutcome
  e2eDeployFrame evmStepSim frameGas list rich_list pair While
  vfmHandleStep vfmRunFrame vfmStepLength vfmSameFrame vfmStoragePredicates
  vfmRunCall vfmDecreasesGas frameRunRaises

Definition shadow_depth_contexts_def:
  shadow_depth_contexts depth [] = [] /\
  shadow_depth_contexts depth ((ctxt, rb)::rest) =
    if depth = LENGTH rest then
      (ctxt with msgParams updated_by
        (\mp. mp with outputTo := Memory <| offset := 0; size := 0 |>), rb)::rest
    else (ctxt, rb)::shadow_depth_contexts depth rest
End

Definition context_at_depth_def:
  context_at_depth depth [] = LAST [] /\
  context_at_depth depth (head::rest) =
    if depth < LENGTH rest then context_at_depth depth rest else head
End

Definition shadow_depth_def:
  shadow_depth depth es =
    es with contexts := shadow_depth_contexts depth es.contexts
End

Definition depth_output_to_def:
  depth_output_to depth es =
    (FST (context_at_depth depth es.contexts)).msgParams.outputTo
End

Theorem shadow_depth_contexts_cons:
  depth < LENGTH rest ==>
  shadow_depth_contexts depth ((ctxt, rb)::rest) =
    (ctxt, rb)::shadow_depth_contexts depth rest
Proof
  strip_tac >> `depth <> LENGTH rest` by decide_tac >>
  simp[shadow_depth_contexts_def]
QED

Theorem shadow_depth_contexts_length:
  !cs. LENGTH (shadow_depth_contexts depth cs) = LENGTH cs
Proof
  Induct >> simp[shadow_depth_contexts_def] >>
  Cases_on `h` >> simp[shadow_depth_contexts_def] >>
  IF_CASES_TAC >> simp[]
QED

Theorem shadow_depth_contexts_nil:
  !cs. shadow_depth_contexts depth cs = [] <=> cs = []
Proof
  metis_tac[shadow_depth_contexts_length, LENGTH_NIL,
            shadow_depth_contexts_def]
QED

Definition depth_replay_rel_def:
  depth_replay_rel depth d s t <=>
    depth < LENGTH s.contexts /\ depth_output_to depth s = d /\ shadow_depth depth s = t
End

Definition depth_replay_judgement_def:
  depth_replay_judgement depth d P Q f g <=>
    !s t. P s t ==>
      case (f s, g t) of
        ((INL x, s'), (INL y, t')) => Q x s' y t'
      | ((INR e, s'), (INR e', t')) =>
          e = e' /\ depth_replay_rel depth d s' t'
      | _ => F
End

Theorem depth_replay_return:
  (!s t. P s t ==> Q x s y t) ==>
  depth_replay_judgement depth d P Q (return x) (return y)
Proof
  simp[depth_replay_judgement_def, return_def]
QED

Theorem depth_replay_reraise:
  (!s t. P s t ==> depth_replay_rel depth d s t) ==>
  depth_replay_judgement depth d P Q (reraise e) (reraise e)
Proof
  simp[depth_replay_judgement_def, reraise_def]
QED

Theorem depth_replay_bind:
  depth_replay_judgement depth d P Q f g /\
  (!x y. depth_replay_judgement depth d (\s t. Q x s y t) V (k x) (l y)) ==>
  depth_replay_judgement depth d P V (bind f k) (bind g l)
Proof
  simp[depth_replay_judgement_def] >> rpt strip_tac >>
  first_x_assum drule >>
  Cases_on `f s` >> Cases_on `g t` >>
  Cases_on `q` >> Cases_on `q'` >>
  simp[bind_def] >> metis_tac[]
QED

Theorem depth_replay_consequence:
  depth_replay_judgement depth d P Q f g /\
  (!s t. P' s t ==> P s t) /\
  (!x s y t. Q x s y t ==> Q' x s y t) ==>
  depth_replay_judgement depth d P' Q' f g
Proof
  simp[depth_replay_judgement_def] >> rpt strip_tac >>
  qpat_x_assum `!s t. P s t ==> _`
    (qspecl_then [`s`, `t`] mp_tac) >>
  Cases_on `f s` >> Cases_on `g t` >>
  Cases_on `q` >> Cases_on `q'` >> simp[] >> metis_tac[]
QED

Theorem depth_replay_success_frame:
  depth_replay_judgement depth d P Q f g /\
  (!s t. P s t ==> invariant_ok s) /\
  (!s x s'. invariant_ok s /\ f s = (INL x, s') ==> invariant_ok s') ==>
  depth_replay_judgement depth d P (\x s y t. Q x s y t /\ invariant_ok s) f g
Proof
  strip_tac >> pure_rewrite_tac[depth_replay_judgement_def] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `depth_replay_judgement _ _ _ _ _ _` mp_tac >>
  pure_rewrite_tac[depth_replay_judgement_def] >>
  disch_then (qspecl_then [`s`, `t`] mp_tac) >>
  asm_rewrite_tac[] >>
  Cases_on `f s` >> Cases_on `g t` >>
  Cases_on `q` >> Cases_on `q'` >> simp[] >> metis_tac[]
QED

Theorem depth_replay_handle_invariant:
  depth_replay_judgement depth d P Q f g /\
  (!s t r s'. P s t /\ f s = (r, s') ==> invariant_ok s') /\
  (!e. depth_replay_judgement depth d
    (\s t. depth_replay_rel depth d s t /\ invariant_ok s) Q (h e) (k e)) ==>
  depth_replay_judgement depth d P Q (handle f h) (handle g k)
Proof
  simp[depth_replay_judgement_def] >> rpt strip_tac >>
  qpat_x_assum `!s t. P s t ==> _` drule >>
  Cases_on `f s` >> Cases_on `g t` >>
  Cases_on `q` >> Cases_on `q'` >> simp[handle_def] >> metis_tac[]
QED

Theorem depth_replay_context_read:
  (!c. f (c with msgParams updated_by
          (\mp. mp with outputTo := Memory <| offset := 0; size := 0 |>)) = f c) ==>
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (bind get_current_context (\c. return (f c)))
    (bind get_current_context (\c. return (f c)))
Proof
  strip_tac >>
  simp[depth_replay_judgement_def, depth_replay_rel_def] >>
  rpt strip_tac >>
  Cases_on `s.contexts` >> gvs[] >> Cases_on `h` >>
  rename1 `s.contexts = (ctxt, rb)::rest` >>
  Cases_on `depth = LENGTH rest` >>
  `depth < LENGTH rest \/ depth = LENGTH rest` by (gvs[] >> decide_tac) >>
  gvs[] >>
  gvs[bind_def, get_current_context_def, shadow_depth_def,
      shadow_depth_contexts_def, return_def]
QED

Theorem depth_replay_get_current_code:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    get_current_code get_current_code
Proof
  pure_rewrite_tac[get_current_code_def] >>
  ho_match_mp_tac depth_replay_context_read >> simp[]
QED

Theorem depth_replay_context_update:
  (!c. f (c with msgParams updated_by
          (\mp. mp with outputTo := Memory <| offset := 0; size := 0 |>)) =
        (f c) with msgParams updated_by
          (\mp. mp with outputTo := Memory <| offset := 0; size := 0 |>)) /\
  (!c. (f c).msgParams.outputTo = c.msgParams.outputTo) ==>
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (bind get_current_context (\c. set_current_context (f c)))
    (bind get_current_context (\c. set_current_context (f c)))
Proof
  strip_tac >>
  simp[depth_replay_judgement_def, depth_replay_rel_def] >>
  rpt strip_tac >>
  Cases_on `s.contexts` >> gvs[] >> Cases_on `h` >>
  rename1 `s.contexts = (ctxt, rb)::rest` >>
  Cases_on `depth = LENGTH rest` >>
  `depth < LENGTH rest \/ depth = LENGTH rest` by (gvs[] >> decide_tac) >>
  gvs[] >>
  gvs[bind_def, get_current_context_def, set_current_context_def,
      shadow_depth_def, shadow_depth_contexts_def, return_def,
      depth_output_to_def, context_at_depth_def]
QED

Theorem depth_replay_set_return_data:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (set_return_data rd) (set_return_data rd)
Proof
  pure_rewrite_tac[set_return_data_def, LET_THM] >> BETA_TAC >>
  ho_match_mp_tac depth_replay_context_update >>
  simp[context_component_equality, combinTheory.o_DEF]
QED

Theorem depth_replay_get_num_contexts:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    get_num_contexts get_num_contexts
Proof
  simp[depth_replay_judgement_def, depth_replay_rel_def,
       get_num_contexts_def, return_def, shadow_depth_def,
       shadow_depth_contexts_length]
QED

Theorem depth_replay_get_tx_params:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    get_tx_params get_tx_params
Proof
  simp[depth_replay_judgement_def, depth_replay_rel_def,
       get_tx_params_def, return_def, shadow_depth_def]
QED

Theorem depth_replay_get_accounts:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    get_accounts get_accounts
Proof
  simp[depth_replay_judgement_def, depth_replay_rel_def,
       get_accounts_def, return_def, shadow_depth_def]
QED

Theorem depth_replay_get_tStorage:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    get_tStorage get_tStorage
Proof
  simp[depth_replay_judgement_def, depth_replay_rel_def,
       get_tStorage_def, return_def, shadow_depth_def]
QED

Theorem depth_replay_get_rollback:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    get_rollback get_rollback
Proof
  simp[depth_replay_judgement_def, depth_replay_rel_def,
       get_rollback_def, return_def, shadow_depth_def]
QED

Theorem depth_replay_get_original:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    get_original get_original
Proof
  simp[depth_replay_judgement_def, depth_replay_rel_def] >>
  rpt strip_tac >>
  `s.contexts <> []` by (Cases_on `s.contexts` >> gvs[]) >>
  simp[get_original_def, return_def, shadow_depth_def,
       shadow_depth_contexts_nil]
QED

Theorem depth_replay_update_accounts:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (update_accounts f) (update_accounts f)
Proof
  simp[depth_replay_judgement_def, depth_replay_rel_def,
       update_accounts_def, return_def, shadow_depth_def,
       depth_output_to_def, execution_state_component_equality]
QED

Theorem depth_replay_set_rollback:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (set_rollback rb) (set_rollback rb)
Proof
  simp[depth_replay_judgement_def, depth_replay_rel_def,
       set_rollback_def, return_def, shadow_depth_def,
       depth_output_to_def, execution_state_component_equality]
QED

Theorem depth_replay_set_original:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (set_original a) (set_original a)
Proof
  simp[depth_replay_judgement_def, depth_replay_rel_def] >>
  rpt strip_tac >>
  `s.contexts <> []` by (Cases_on `s.contexts` >> gvs[]) >>
  gvs[set_original_def, return_def, shadow_depth_def,
       shadow_depth_contexts_nil, depth_output_to_def,
       execution_state_component_equality]
QED

Theorem depth_replay_push_context:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (push_context crb) (push_context crb)
Proof
  simp[depth_replay_judgement_def, depth_replay_rel_def] >>
  rpt strip_tac >> Cases_on `crb` >>
  gvs[push_context_def, return_def, shadow_depth_def,
       shadow_depth_contexts_cons, depth_output_to_def, context_at_depth_def,
       execution_state_component_equality, prim_recTheory.LESS_SUC]
QED

Theorem depth_replay_get_gas_left:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    get_gas_left get_gas_left
Proof
  pure_rewrite_tac[get_gas_left_def] >>
  ho_match_mp_tac depth_replay_context_read >> simp[]
QED

Theorem depth_replay_get_callee:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    get_callee get_callee
Proof
  pure_rewrite_tac[get_callee_def] >>
  ho_match_mp_tac depth_replay_context_read >> simp[]
QED

Theorem depth_replay_get_caller:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    get_caller get_caller
Proof
  pure_rewrite_tac[get_caller_def] >>
  ho_match_mp_tac depth_replay_context_read >> simp[]
QED

Theorem depth_replay_get_value:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    get_value get_value
Proof
  pure_rewrite_tac[get_value_def] >>
  ho_match_mp_tac depth_replay_context_read >> simp[]
QED

Theorem depth_replay_get_return_data:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    get_return_data get_return_data
Proof
  pure_rewrite_tac[get_return_data_def] >>
  ho_match_mp_tac depth_replay_context_read >> simp[]
QED

Theorem depth_replay_get_static:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    get_static get_static
Proof
  pure_rewrite_tac[get_static_def] >>
  ho_match_mp_tac depth_replay_context_read >> simp[]
QED

Theorem depth_replay_get_call_data:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    get_call_data get_call_data
Proof
  pure_rewrite_tac[get_call_data_def] >>
  ho_match_mp_tac depth_replay_context_read >> simp[]
QED

Theorem depth_replay_set_jump_dest:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (set_jump_dest jd) (set_jump_dest jd)
Proof
  pure_rewrite_tac[set_jump_dest_def] >>
  ho_match_mp_tac depth_replay_context_update >>
  simp[context_component_equality, combinTheory.o_DEF]
QED

Theorem depth_replay_push_logs:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (push_logs ls) (push_logs ls)
Proof
  pure_rewrite_tac[push_logs_def] >>
  ho_match_mp_tac depth_replay_context_update >>
  simp[context_component_equality, combinTheory.o_DEF]
QED

Theorem depth_replay_update_gas_refund:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (update_gas_refund refund) (update_gas_refund refund)
Proof
  Cases_on `refund` >> pure_rewrite_tac[update_gas_refund_def] >>
  ho_match_mp_tac depth_replay_context_update >>
  simp[context_component_equality, combinTheory.o_DEF]
QED

Theorem depth_replay_expand_memory:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (expand_memory n) (expand_memory n)
Proof
  pure_rewrite_tac[expand_memory_def] >>
  ho_match_mp_tac depth_replay_context_update >>
  simp[context_component_equality, combinTheory.o_DEF]
QED

Theorem depth_replay_write_memory:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (write_memory off bs) (write_memory off bs)
Proof
  pure_rewrite_tac[write_memory_def] >>
  ho_match_mp_tac depth_replay_context_update >>
  simp[context_component_equality, combinTheory.o_DEF]
QED

Theorem depth_replay_read_memory:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (read_memory off n) (read_memory off n)
Proof
  pure_rewrite_tac[read_memory_def] >>
  ho_match_mp_tac depth_replay_context_read >> simp[]
QED

Theorem depth_replay_memory_expansion_info:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (memory_expansion_info off n) (memory_expansion_info off n)
Proof
  pure_rewrite_tac[memory_expansion_info_def, LET_THM] >> BETA_TAC >>
  ho_match_mp_tac depth_replay_context_read >> simp[]
QED

Theorem depth_replay_consume_gas:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (consume_gas n) (consume_gas n)
Proof
  simp[depth_replay_judgement_def, depth_replay_rel_def] >>
  rpt strip_tac >>
  Cases_on `s.contexts` >> gvs[] >> Cases_on `h` >>
  rename1 `s.contexts = (ctxt, rb)::rest` >>
  Cases_on `depth = LENGTH rest` >>
  `depth < LENGTH rest \/ depth = LENGTH rest` by (gvs[] >> decide_tac) >>
  gvs[] >>
  gvs[consume_gas_def, bind_def, ignore_bind_def, get_current_context_def,
      set_current_context_def, shadow_depth_def, shadow_depth_contexts_def,
      return_def, assert_def, fail_def, depth_output_to_def, context_at_depth_def,
      execution_state_component_equality, context_component_equality,
      combinTheory.o_DEF] >>
  rpt IF_CASES_TAC >>
  gvs[shadow_depth_contexts_def, depth_output_to_def, context_at_depth_def,
      context_component_equality, combinTheory.o_DEF]
QED

Theorem depth_replay_unuse_gas:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (unuse_gas n) (unuse_gas n)
Proof
  simp[depth_replay_judgement_def, depth_replay_rel_def] >>
  rpt strip_tac >>
  Cases_on `s.contexts` >> gvs[] >> Cases_on `h` >>
  rename1 `s.contexts = (ctxt, rb)::rest` >>
  Cases_on `depth = LENGTH rest` >>
  `depth < LENGTH rest \/ depth = LENGTH rest` by (gvs[] >> decide_tac) >>
  gvs[] >>
  gvs[unuse_gas_def, bind_def, ignore_bind_def, get_current_context_def,
      set_current_context_def, shadow_depth_def, shadow_depth_contexts_def,
      return_def, assert_def, fail_def, depth_output_to_def, context_at_depth_def,
      execution_state_component_equality, context_component_equality,
      combinTheory.o_DEF] >>
  rpt IF_CASES_TAC >>
  gvs[shadow_depth_contexts_def, depth_output_to_def, context_at_depth_def,
      context_component_equality, combinTheory.o_DEF]
QED

Theorem depth_replay_pop_stack:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (pop_stack n) (pop_stack n)
Proof
  simp[depth_replay_judgement_def, depth_replay_rel_def] >>
  rpt strip_tac >>
  Cases_on `s.contexts` >> gvs[] >> Cases_on `h` >>
  rename1 `s.contexts = (ctxt, rb)::rest` >>
  Cases_on `depth = LENGTH rest` >>
  `depth < LENGTH rest \/ depth = LENGTH rest` by (gvs[] >> decide_tac) >>
  gvs[] >>
  gvs[pop_stack_def, bind_def, ignore_bind_def, get_current_context_def,
      set_current_context_def, shadow_depth_def, shadow_depth_contexts_def,
      return_def, assert_def, fail_def, depth_output_to_def, context_at_depth_def,
      execution_state_component_equality, context_component_equality,
      combinTheory.o_DEF] >>
  rpt IF_CASES_TAC >>
  gvs[shadow_depth_contexts_def, depth_output_to_def, context_at_depth_def,
      context_component_equality, combinTheory.o_DEF]
QED

Theorem depth_replay_push_stack:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (push_stack v) (push_stack v)
Proof
  simp[depth_replay_judgement_def, depth_replay_rel_def] >>
  rpt strip_tac >>
  Cases_on `s.contexts` >> gvs[] >> Cases_on `h` >>
  rename1 `s.contexts = (ctxt, rb)::rest` >>
  Cases_on `depth = LENGTH rest` >>
  `depth < LENGTH rest \/ depth = LENGTH rest` by (gvs[] >> decide_tac) >>
  gvs[] >>
  gvs[push_stack_def, bind_def, ignore_bind_def, get_current_context_def,
      set_current_context_def, shadow_depth_def, shadow_depth_contexts_def,
      return_def, assert_def, fail_def, depth_output_to_def, context_at_depth_def,
      execution_state_component_equality, context_component_equality,
      combinTheory.o_DEF] >>
  rpt IF_CASES_TAC >>
  gvs[shadow_depth_contexts_def, depth_output_to_def, context_at_depth_def,
      context_component_equality, combinTheory.o_DEF]
QED

Theorem depth_replay_add_to_delete:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (add_to_delete a) (add_to_delete a)
Proof
  simp[depth_replay_judgement_def, depth_replay_rel_def,
       add_to_delete_def, return_def, shadow_depth_def,
       depth_output_to_def, execution_state_component_equality]
QED

Theorem depth_replay_access_address:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (access_address a) (access_address a)
Proof
  simp[depth_replay_judgement_def, depth_replay_rel_def] >>
  rpt strip_tac >> Cases_on `s.msdomain` >>
  gvs[access_address_def, domain_check_def, set_domain_def,
      ignore_bind_def, bind_def, return_def, fail_def, shadow_depth_def,
      depth_output_to_def, execution_state_component_equality] >>
  rpt IF_CASES_TAC >> simp[shadow_depth_def]
QED

Theorem depth_replay_access_slot:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (access_slot a) (access_slot a)
Proof
  simp[depth_replay_judgement_def, depth_replay_rel_def] >>
  rpt strip_tac >> Cases_on `s.msdomain` >>
  gvs[access_slot_def, domain_check_def, set_domain_def,
      ignore_bind_def, bind_def, return_def, fail_def, shadow_depth_def,
      depth_output_to_def, execution_state_component_equality] >>
  rpt IF_CASES_TAC >> simp[shadow_depth_def]
QED

Theorem depth_replay_ensure_storage_in_domain:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (ensure_storage_in_domain a) (ensure_storage_in_domain a)
Proof
  simp[depth_replay_judgement_def, depth_replay_rel_def] >>
  rpt strip_tac >> Cases_on `s.msdomain` >>
  gvs[ensure_storage_in_domain_def, domain_check_def, set_domain_def,
      ignore_bind_def, bind_def, return_def, fail_def, shadow_depth_def,
      depth_output_to_def, execution_state_component_equality] >>
  rpt IF_CASES_TAC >> simp[shadow_depth_def]
QED

Theorem depth_replay_get_code:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (get_code a) (get_code a)
Proof
  pure_rewrite_tac[get_code_def] >>
  irule depth_replay_bind >>
  qexists_tac `\x s y t. x = y /\ depth_replay_rel depth d s t` >>
  conj_tac
  >- (rpt gen_tac >> BETA_TAC >> irule depth_replay_return >> simp[]) >>
  irule depth_replay_get_accounts
QED

Theorem depth_replay_write_storage:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (write_storage a k v) (write_storage a k v)
Proof
  pure_rewrite_tac[write_storage_def] >>
  irule depth_replay_update_accounts
QED

Theorem depth_replay_write_transient_storage:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (write_transient_storage a k v) (write_transient_storage a k v)
Proof
  pure_rewrite_tac[write_transient_storage_def, LET_THM] >> BETA_TAC >>
  irule depth_replay_bind >>
  qexists_tac `\x s y t. x = y /\ depth_replay_rel depth d s t` >>
  conj_tac
  >- (rpt gen_tac >>
      simp[depth_replay_judgement_def, depth_replay_rel_def] >>
      rpt strip_tac >> gvs[] >>
      simp[set_tStorage_def, return_def, shadow_depth_def,
           depth_output_to_def, execution_state_component_equality]) >>
  irule depth_replay_get_tStorage
QED

Theorem depth_replay_get_return_data_check:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (get_return_data_check off n) (get_return_data_check off n)
Proof
  simp[depth_replay_judgement_def, depth_replay_rel_def] >>
  rpt strip_tac >>
  Cases_on `s.contexts` >> gvs[] >> Cases_on `h` >>
  rename1 `s.contexts = (ctxt, rb)::rest` >>
  Cases_on `depth = LENGTH rest` >>
  `depth < LENGTH rest \/ depth = LENGTH rest` by (gvs[] >> decide_tac) >>
  gvs[] >>
  gvs[get_return_data_check_def, get_return_data_def, bind_def,
      ignore_bind_def, get_current_context_def,
      shadow_depth_def, shadow_depth_contexts_def,
      return_def, assert_def, fail_def, depth_output_to_def, context_at_depth_def] >>
  rpt IF_CASES_TAC >> simp[shadow_depth_def, shadow_depth_contexts_def, context_at_depth_def]
QED

Theorem depth_replay_assert_not_static:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    assert_not_static assert_not_static
Proof
  simp[depth_replay_judgement_def, depth_replay_rel_def] >>
  rpt strip_tac >>
  Cases_on `s.contexts` >> gvs[] >> Cases_on `h` >>
  rename1 `s.contexts = (ctxt, rb)::rest` >>
  Cases_on `depth = LENGTH rest` >>
  `depth < LENGTH rest \/ depth = LENGTH rest` by (gvs[] >> decide_tac) >>
  gvs[] >>
  gvs[assert_not_static_def, get_static_def, bind_def,
      get_current_context_def, shadow_depth_def, shadow_depth_contexts_def,
      return_def, assert_def, fail_def, depth_output_to_def, context_at_depth_def] >>
  rpt IF_CASES_TAC >> simp[shadow_depth_def, shadow_depth_contexts_def, context_at_depth_def]
QED

Theorem depth_replay_bind_exact:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t) f f /\
  (!x. depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t) (k x) (k x)) ==>
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (bind f k) (bind f k)
Proof
  strip_tac >> irule depth_replay_bind >>
  qexists_tac `\x s y t. x = y /\ depth_replay_rel depth d s t` >>
  simp[] >>
  qpat_x_assum `!x. _` mp_tac >>
  simp[depth_replay_judgement_def]
QED

Theorem depth_replay_ignore_bind_exact:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t) f f /\
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t) g g ==>
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (ignore_bind f g) (ignore_bind f g)
Proof
  pure_rewrite_tac[ignore_bind_def] >>
  strip_tac >> irule depth_replay_bind_exact >> simp[]
QED

Theorem depth_replay_step_binop:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (step_binop op f) (step_binop op f)
Proof
  pure_rewrite_tac[step_binop_def] >>
  irule depth_replay_bind_exact >> conj_tac
  >- (gen_tac >> BETA_TAC >> irule depth_replay_ignore_bind_exact >>
      simp[depth_replay_consume_gas, depth_replay_push_stack]) >>
  irule depth_replay_pop_stack
QED

Theorem depth_replay_step_monop:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (step_monop op f) (step_monop op f)
Proof
  pure_rewrite_tac[step_monop_def] >>
  irule depth_replay_bind_exact >> conj_tac
  >- (gen_tac >> BETA_TAC >> irule depth_replay_ignore_bind_exact >>
      simp[depth_replay_consume_gas, depth_replay_push_stack]) >>
  irule depth_replay_pop_stack
QED

Theorem depth_replay_step_modop:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (step_modop op f) (step_modop op f)
Proof
  pure_rewrite_tac[step_modop_def, LET_THM] >> BETA_TAC >>
  irule depth_replay_bind_exact >> conj_tac
  >- (gen_tac >> BETA_TAC >> irule depth_replay_ignore_bind_exact >>
      simp[depth_replay_consume_gas, depth_replay_push_stack]) >>
  irule depth_replay_pop_stack
QED

Theorem depth_replay_step_exp:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    step_exp step_exp
Proof
  pure_rewrite_tac[step_exp_def, LET_THM] >> BETA_TAC >>
  irule depth_replay_bind_exact >> conj_tac
  >- (gen_tac >> BETA_TAC >> irule depth_replay_ignore_bind_exact >>
      simp[depth_replay_consume_gas, depth_replay_push_stack]) >>
  irule depth_replay_pop_stack
QED

Theorem depth_replay_step_txParams:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (step_txParams op f) (step_txParams op f)
Proof
  pure_rewrite_tac[step_txParams_def] >>
  irule depth_replay_ignore_bind_exact >> conj_tac
  >- irule depth_replay_consume_gas >>
  irule depth_replay_bind_exact >> conj_tac
  >- (gen_tac >> BETA_TAC >> irule depth_replay_push_stack) >>
  irule depth_replay_get_tx_params
QED

Theorem depth_replay_context_apply:
  !f. (!c. f (c with msgParams updated_by
          (\mp. mp with outputTo := Memory <| offset := 0; size := 0 |>)) = f c) /\
  (!x. depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t) (k x) (k x)) ==>
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (bind get_current_context (\c. k (f c)))
    (bind get_current_context (\c. k (f c)))
Proof
  gen_tac >> strip_tac >>
  `bind get_current_context (\c. k (f c)) =
   bind (bind get_current_context (\c. return (f c))) k`
    by simp[bind_assoc] >>
  pop_assum SUBST1_TAC >>
  irule depth_replay_bind_exact >>
  conj_tac >- simp[] >>
  irule depth_replay_context_read >> simp[]
QED

Theorem depth_replay_step_context:
  (!c. f (c with msgParams updated_by
          (\mp. mp with outputTo := Memory <| offset := 0; size := 0 |>)) = f c) ==>
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (step_context op f) (step_context op f)
Proof
  strip_tac >> pure_rewrite_tac[step_context_def] >>
  irule depth_replay_ignore_bind_exact >> conj_tac
  >- irule depth_replay_consume_gas >>
  ho_match_mp_tac depth_replay_context_apply >>
  conj_tac >- simp[] >> gen_tac >> irule depth_replay_push_stack
QED

Theorem depth_replay_step_msgParams:
  (!mp. f (mp with outputTo := Memory <| offset := 0; size := 0 |>) = f mp) ==>
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (step_msgParams op f) (step_msgParams op f)
Proof
  strip_tac >> pure_rewrite_tac[step_msgParams_def] >>
  irule depth_replay_step_context >> simp[]
QED

Theorem depth_replay_step_keccak256:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    step_keccak256 step_keccak256
Proof
  pure_rewrite_tac[step_keccak256_def, LET_THM] >> BETA_TAC >>
  irule depth_replay_bind_exact >> conj_tac
  >- (gen_tac >> BETA_TAC >>
      irule depth_replay_bind_exact >> conj_tac
      >- (gen_tac >> BETA_TAC >>
          irule depth_replay_ignore_bind_exact >> conj_tac
          >- irule depth_replay_consume_gas >>
          irule depth_replay_ignore_bind_exact >> conj_tac
          >- irule depth_replay_expand_memory >>
          irule depth_replay_bind_exact >> conj_tac
          >- (gen_tac >> BETA_TAC >> irule depth_replay_push_stack) >>
          irule depth_replay_read_memory) >>
      irule depth_replay_memory_expansion_info) >>
  irule depth_replay_pop_stack
QED

Theorem depth_replay_inc_pc:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    inc_pc inc_pc
Proof
  pure_rewrite_tac[inc_pc_def] >>
  ho_match_mp_tac depth_replay_context_update >>
  simp[context_component_equality, combinTheory.o_DEF]
QED

Theorem depth_replay_inc_pc_or_jump:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (inc_pc_or_jump op) (inc_pc_or_jump op)
Proof
  Cases_on `is_call op`
  >- (pure_rewrite_tac[inc_pc_or_jump_def] >> simp[] >>
      irule depth_replay_return >> simp[]) >>
  simp[depth_replay_judgement_def, depth_replay_rel_def] >>
  rpt strip_tac >>
  Cases_on `s.contexts` >> gvs[] >> Cases_on `h` >>
  rename1 `s.contexts = (ctxt, rb)::rest` >>
  Cases_on `depth = LENGTH rest` >>
  `depth < LENGTH rest \/ depth = LENGTH rest` by (gvs[] >> decide_tac) >>
  gvs[] >> Cases_on `ctxt.jumpDest` >>
  gvs[inc_pc_or_jump_def, bind_def, ignore_bind_def, get_current_context_def,
      set_current_context_def, shadow_depth_def, shadow_depth_contexts_def,
      return_def, assert_def, fail_def, depth_output_to_def, context_at_depth_def,
      execution_state_component_equality, context_component_equality,
      combinTheory.o_DEF] >>
  rpt IF_CASES_TAC >>
  gvs[shadow_depth_contexts_def, depth_output_to_def, context_at_depth_def,
      context_component_equality, combinTheory.o_DEF]
QED

Theorem depth_replay_step_mload:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    step_mload step_mload
Proof
  pure_rewrite_tac[step_mload_def, LET_THM] >> BETA_TAC >>
  irule depth_replay_bind_exact >> conj_tac
  >- (gen_tac >> BETA_TAC >>
      irule depth_replay_bind_exact >> conj_tac
      >- (gen_tac >> BETA_TAC >>
          irule depth_replay_ignore_bind_exact >> conj_tac
          >- irule depth_replay_consume_gas >>
          irule depth_replay_ignore_bind_exact >> conj_tac
          >- irule depth_replay_expand_memory >>
          irule depth_replay_bind_exact >> conj_tac
          >- (gen_tac >> BETA_TAC >> irule depth_replay_push_stack) >>
          irule depth_replay_read_memory) >>
      irule depth_replay_memory_expansion_info) >>
  irule depth_replay_pop_stack
QED

Theorem depth_replay_step_mstore:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (step_mstore op) (step_mstore op)
Proof
  pure_rewrite_tac[step_mstore_def, LET_THM] >> BETA_TAC >>
  irule depth_replay_bind_exact >> conj_tac
  >- (gen_tac >> BETA_TAC >>
      irule depth_replay_bind_exact >> conj_tac
      >- (gen_tac >> BETA_TAC >>
          irule depth_replay_ignore_bind_exact >> conj_tac
          >- irule depth_replay_consume_gas >>
          irule depth_replay_ignore_bind_exact >> conj_tac
          >- irule depth_replay_expand_memory >>
          irule depth_replay_write_memory) >>
      irule depth_replay_memory_expansion_info) >>
  irule depth_replay_pop_stack
QED

Theorem depth_replay_step_jump:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    step_jump step_jump
Proof
  pure_rewrite_tac[step_jump_def, LET_THM] >> BETA_TAC >>
  irule depth_replay_bind_exact >> conj_tac
  >- (gen_tac >> BETA_TAC >> irule depth_replay_ignore_bind_exact >>
      simp[depth_replay_consume_gas, depth_replay_set_jump_dest]) >>
  irule depth_replay_pop_stack
QED

Theorem depth_replay_step_jumpi:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    step_jumpi step_jumpi
Proof
  pure_rewrite_tac[step_jumpi_def, LET_THM] >> BETA_TAC >>
  irule depth_replay_bind_exact >> conj_tac
  >- (gen_tac >> BETA_TAC >> irule depth_replay_ignore_bind_exact >>
      simp[depth_replay_consume_gas, depth_replay_set_jump_dest]) >>
  irule depth_replay_pop_stack
QED

Theorem depth_replay_step_push:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (step_push n ws) (step_push n ws)
Proof
  pure_rewrite_tac[step_push_def] >>
  irule depth_replay_ignore_bind_exact >>
  simp[depth_replay_consume_gas, depth_replay_push_stack]
QED

Theorem depth_replay_step_pop:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    step_pop step_pop
Proof
  pure_rewrite_tac[step_pop_def] >>
  irule depth_replay_ignore_bind_exact >>
  simp[depth_replay_pop_stack, depth_replay_consume_gas]
QED

Theorem depth_replay_assert:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (assert b e) (assert b e)
Proof
  Cases_on `b` >>
  simp[depth_replay_judgement_def, assert_def, return_def, fail_def]
QED

Theorem depth_replay_finish:
  depth_replay_judgement depth d (depth_replay_rel depth d) Q finish finish
Proof
  simp[depth_replay_judgement_def, finish_def]
QED

Theorem depth_replay_revert:
  depth_replay_judgement depth d (depth_replay_rel depth d) Q revert revert
Proof
  simp[depth_replay_judgement_def, revert_def]
QED

Theorem depth_replay_fail:
  depth_replay_judgement depth d (depth_replay_rel depth d) Q (fail e) (fail e)
Proof
  simp[depth_replay_judgement_def, fail_def]
QED

Theorem depth_replay_step_return:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (step_return b) (step_return b)
Proof
  pure_rewrite_tac[step_return_def, LET_THM] >> BETA_TAC >>
  irule depth_replay_bind_exact >> conj_tac
  >- (gen_tac >> BETA_TAC >>
      irule depth_replay_bind_exact >> conj_tac
      >- (gen_tac >> BETA_TAC >>
          irule depth_replay_ignore_bind_exact >> conj_tac
          >- irule depth_replay_consume_gas >>
          irule depth_replay_ignore_bind_exact >> conj_tac
          >- irule depth_replay_expand_memory >>
          irule depth_replay_bind_exact >> conj_tac
          >- (gen_tac >> BETA_TAC >>
              irule depth_replay_ignore_bind_exact >> conj_tac
              >- irule depth_replay_set_return_data >>
              Cases_on `b` >> simp[depth_replay_finish, depth_replay_revert]) >>
          irule depth_replay_read_memory) >>
      irule depth_replay_memory_expansion_info) >>
  irule depth_replay_pop_stack
QED

Theorem step_dup_stack_factor[local]:
  step_dup n =
    ignore_bind (consume_gas (static_gas (Dup n)))
      (bind (bind get_current_context (\c. return c.stack))
        (\stack. ignore_bind (assert (n < LENGTH stack) StackUnderflow)
                            (push_stack (EL n stack))))
Proof
  simp[step_dup_def, bind_assoc, LET_THM]
QED

Theorem depth_replay_step_dup:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (step_dup n) (step_dup n)
Proof
  pure_rewrite_tac[step_dup_stack_factor] >>
  irule depth_replay_ignore_bind_exact >> conj_tac
  >- irule depth_replay_consume_gas >>
  irule depth_replay_bind_exact >> conj_tac
  >- (gen_tac >> BETA_TAC >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_assert >> irule depth_replay_push_stack) >>
  ho_match_mp_tac depth_replay_context_read >> simp[]
QED

Theorem step_swap_stack_factor[local]:
  step_swap n =
    ignore_bind (consume_gas (static_gas (Swap n)))
      (bind (bind get_current_context (\c. return c.stack))
        (\stack. ignore_bind (assert (SUC n < LENGTH stack) StackUnderflow)
          (bind get_current_context (\c. set_current_context
            (c with stack :=
              [EL n (TL c.stack)] ++ TAKE n (TL c.stack) ++
              [HD c.stack] ++ DROP (SUC n) (TL c.stack))))))
Proof
  pure_rewrite_tac[step_swap_def, LET_THM] >> BETA_TAC >>
  AP_TERM_TAC >>
  simp[FUN_EQ_THM, bind_def, ignore_bind_def, get_current_context_def,
       return_def, assert_def, fail_def] >>
  gen_tac >> Cases_on `x.contexts` >> simp[] >>
  Cases_on `h` >> simp[] >> IF_CASES_TAC >> simp[]
QED

Theorem depth_replay_step_swap:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (step_swap n) (step_swap n)
Proof
  pure_rewrite_tac[step_swap_stack_factor] >>
  irule depth_replay_ignore_bind_exact >> conj_tac
  >- irule depth_replay_consume_gas >>
  irule depth_replay_bind_exact >> conj_tac
  >- (gen_tac >> BETA_TAC >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_assert >>
      ho_match_mp_tac depth_replay_context_update >>
      simp[context_component_equality, combinTheory.o_DEF]) >>
  ho_match_mp_tac depth_replay_context_read >> simp[]
QED

Theorem depth_replay_step_call_data_load:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    step_call_data_load step_call_data_load
Proof
  pure_rewrite_tac[step_call_data_load_def, LET_THM] >> BETA_TAC >>
  irule depth_replay_bind_exact >> conj_tac
  >- (gen_tac >> BETA_TAC >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_consume_gas >>
      irule depth_replay_bind_exact >> conj_tac
      >- (gen_tac >> BETA_TAC >> irule depth_replay_push_stack) >>
      irule depth_replay_get_call_data) >>
  irule depth_replay_pop_stack
QED

Theorem depth_replay_step_block_hash:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    step_block_hash step_block_hash
Proof
  pure_rewrite_tac[step_block_hash_def, LET_THM] >> BETA_TAC >>
  irule depth_replay_bind_exact >> conj_tac
  >- (gen_tac >> BETA_TAC >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_consume_gas >>
      irule depth_replay_bind_exact >> conj_tac
      >- (gen_tac >> BETA_TAC >> irule depth_replay_push_stack) >>
      irule depth_replay_get_tx_params) >>
  irule depth_replay_pop_stack
QED

Theorem depth_replay_step_blob_hash:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    step_blob_hash step_blob_hash
Proof
  pure_rewrite_tac[step_blob_hash_def, LET_THM] >> BETA_TAC >>
  irule depth_replay_bind_exact >> conj_tac
  >- (gen_tac >> BETA_TAC >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_consume_gas >>
      irule depth_replay_bind_exact >> conj_tac
      >- (gen_tac >> BETA_TAC >> irule depth_replay_push_stack) >>
      irule depth_replay_get_tx_params) >>
  irule depth_replay_pop_stack
QED

Theorem depth_replay_step_balance:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    step_balance step_balance
Proof
  pure_rewrite_tac[step_balance_def, LET_THM] >> BETA_TAC >>
  irule depth_replay_bind_exact >> conj_tac
  >- (gen_tac >> BETA_TAC >>
      irule depth_replay_bind_exact >> conj_tac
      >- (gen_tac >> BETA_TAC >>
          irule depth_replay_ignore_bind_exact >> conj_tac
          >- irule depth_replay_consume_gas >>
          irule depth_replay_bind_exact >> conj_tac
          >- (gen_tac >> BETA_TAC >> irule depth_replay_push_stack) >>
          irule depth_replay_get_accounts) >>
      irule depth_replay_access_address) >>
  irule depth_replay_pop_stack
QED

Theorem depth_replay_step_ext_code_size:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    step_ext_code_size step_ext_code_size
Proof
  pure_rewrite_tac[step_ext_code_size_def, LET_THM] >> BETA_TAC >>
  irule depth_replay_bind_exact >> conj_tac
  >- (gen_tac >> BETA_TAC >>
      irule depth_replay_bind_exact >> conj_tac
      >- (gen_tac >> BETA_TAC >>
          irule depth_replay_ignore_bind_exact >> conj_tac
          >- irule depth_replay_consume_gas >>
          irule depth_replay_bind_exact >> conj_tac
          >- (gen_tac >> BETA_TAC >> irule depth_replay_push_stack) >>
          irule depth_replay_get_accounts) >>
      irule depth_replay_access_address) >>
  irule depth_replay_pop_stack
QED

Theorem depth_replay_step_ext_code_hash:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    step_ext_code_hash step_ext_code_hash
Proof
  pure_rewrite_tac[step_ext_code_hash_def, LET_THM] >> BETA_TAC >>
  irule depth_replay_bind_exact >> conj_tac
  >- (gen_tac >> BETA_TAC >>
      irule depth_replay_bind_exact >> conj_tac
      >- (gen_tac >> BETA_TAC >>
          irule depth_replay_ignore_bind_exact >> conj_tac
          >- irule depth_replay_consume_gas >>
          irule depth_replay_bind_exact >> conj_tac
          >- (gen_tac >> BETA_TAC >> irule depth_replay_push_stack) >>
          irule depth_replay_get_accounts) >>
      irule depth_replay_access_address) >>
  irule depth_replay_pop_stack
QED

Theorem depth_replay_step_self_balance:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    step_self_balance step_self_balance
Proof
  pure_rewrite_tac[step_self_balance_def, LET_THM] >> BETA_TAC >>
  irule depth_replay_ignore_bind_exact >> conj_tac
  >- irule depth_replay_consume_gas >>
  irule depth_replay_bind_exact >> conj_tac
  >- (gen_tac >> BETA_TAC >>
      irule depth_replay_bind_exact >> conj_tac
      >- (gen_tac >> BETA_TAC >> irule depth_replay_push_stack) >>
      irule depth_replay_get_callee) >>
  irule depth_replay_get_accounts
QED

Theorem depth_replay_copy_to_memory:
  (!f. source = SOME f ==>
    depth_replay_judgement depth d (depth_replay_rel depth d)
      (\x s y t. x = y /\ depth_replay_rel depth d s t) f f) ==>
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (copy_to_memory gas off srcOff sz source)
    (copy_to_memory gas off srcOff sz source)
Proof
  strip_tac >> Cases_on `source`
  >- (Cases_on `max_expansion_range (off,sz) (srcOff,sz)` >>
      pure_rewrite_tac[copy_to_memory_def, LET_THM,
        REFL_CLAUSE, COND_CLAUSES, optionTheory.option_case_def] >>
      asm_rewrite_tac[] >> CONV_TAC (DEPTH_CONV pairLib.PAIRED_BETA_CONV) >> BETA_TAC >>
      irule depth_replay_bind_exact >> conj_tac
      >- (gen_tac >> BETA_TAC >>
          irule depth_replay_ignore_bind_exact >> conj_tac
          >- irule depth_replay_consume_gas >>
          irule depth_replay_bind_exact >> conj_tac
          >- (gen_tac >> BETA_TAC >> irule depth_replay_write_memory) >>
          irule depth_replay_ignore_bind_exact >> conj_tac
          >- irule depth_replay_expand_memory >>
          irule depth_replay_read_memory) >>
      irule depth_replay_memory_expansion_info) >>
  pure_rewrite_tac[copy_to_memory_def, LET_THM,
    optionTheory.NOT_SOME_NONE, COND_CLAUSES,
    optionTheory.option_case_def] >>
  CONV_TAC (DEPTH_CONV pairLib.PAIRED_BETA_CONV) >> BETA_TAC >>
  irule depth_replay_bind_exact >> conj_tac
  >- (gen_tac >> BETA_TAC >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_consume_gas >>
      irule depth_replay_bind_exact >> conj_tac
      >- (gen_tac >> BETA_TAC >> irule depth_replay_write_memory) >>
      irule depth_replay_bind_exact >> conj_tac
      >- (gen_tac >> BETA_TAC >>
          irule depth_replay_ignore_bind_exact >> conj_tac
          >- irule depth_replay_expand_memory >>
          irule depth_replay_return >> simp[]) >>
      first_x_assum irule >> simp[]) >>
  irule depth_replay_memory_expansion_info
QED

Theorem depth_replay_step_copy_to_memory:
  (!f. source = SOME f ==>
    depth_replay_judgement depth d (depth_replay_rel depth d)
      (\x s y t. x = y /\ depth_replay_rel depth d s t) f f) ==>
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (step_copy_to_memory op source) (step_copy_to_memory op source)
Proof
  strip_tac >> pure_rewrite_tac[step_copy_to_memory_def, LET_THM] >> BETA_TAC >>
  irule depth_replay_bind_exact >> conj_tac
  >- (gen_tac >> BETA_TAC >> irule depth_replay_copy_to_memory >> simp[]) >>
  irule depth_replay_pop_stack
QED

Theorem depth_replay_step_return_data_copy:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    step_return_data_copy step_return_data_copy
Proof
  pure_rewrite_tac[step_return_data_copy_def, LET_THM] >> BETA_TAC >>
  irule depth_replay_bind_exact >> conj_tac
  >- (gen_tac >> BETA_TAC >> irule depth_replay_copy_to_memory >>
      gen_tac >> strip_tac >> gvs[] >>
      irule depth_replay_get_return_data_check) >>
  irule depth_replay_pop_stack
QED

Theorem depth_replay_step_ext_code_copy:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    step_ext_code_copy step_ext_code_copy
Proof
  pure_rewrite_tac[step_ext_code_copy_def, LET_THM] >> BETA_TAC >>
  irule depth_replay_bind_exact >> conj_tac
  >- (gen_tac >> BETA_TAC >>
      irule depth_replay_bind_exact >> conj_tac
      >- (gen_tac >> BETA_TAC >> irule depth_replay_copy_to_memory >>
          gen_tac >> strip_tac >> gvs[] >> irule depth_replay_get_code) >>
      irule depth_replay_access_address) >>
  irule depth_replay_pop_stack
QED

Theorem depth_replay_step_sload:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (step_sload transient) (step_sload transient)
Proof
  pure_rewrite_tac[step_sload_def, LET_THM] >> BETA_TAC >>
  irule depth_replay_bind_exact >> conj_tac
  >- (gen_tac >> BETA_TAC >>
      irule depth_replay_bind_exact >> conj_tac
      >- (gen_tac >> BETA_TAC >>
          irule depth_replay_bind_exact >> conj_tac
          >- (gen_tac >> BETA_TAC >>
              irule depth_replay_ignore_bind_exact >> conj_tac
              >- irule depth_replay_consume_gas >>
              irule depth_replay_bind_exact >> conj_tac
              >- (gen_tac >> BETA_TAC >> irule depth_replay_push_stack) >>
              Cases_on `transient` >> pure_rewrite_tac[COND_CLAUSES]
              >- (irule depth_replay_bind_exact >> conj_tac
                  >- (gen_tac >> BETA_TAC >> irule depth_replay_return >> simp[]) >>
                  irule depth_replay_get_tStorage) >>
              irule depth_replay_bind_exact >> conj_tac
              >- (gen_tac >> BETA_TAC >> irule depth_replay_return >> simp[]) >>
              irule depth_replay_get_accounts) >>
          Cases_on `transient` >> pure_rewrite_tac[COND_CLAUSES]
          >- (irule depth_replay_return >> simp[]) >>
          irule depth_replay_access_slot) >>
      irule depth_replay_get_callee) >>
  irule depth_replay_pop_stack
QED

Theorem depth_replay_step_sstore_gas_consumption:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (step_sstore_gas_consumption address key value)
    (step_sstore_gas_consumption address key value)
Proof
  pure_rewrite_tac[step_sstore_gas_consumption_def, LET_THM] >> BETA_TAC >>
  irule depth_replay_bind_exact >> conj_tac
  >- (gen_tac >> BETA_TAC >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_assert >>
      irule depth_replay_bind_exact >> conj_tac
      >- (gen_tac >> BETA_TAC >>
          irule depth_replay_bind_exact >> conj_tac
          >- (gen_tac >> BETA_TAC >>
              irule depth_replay_bind_exact >> conj_tac
              >- (gen_tac >> BETA_TAC >>
                  irule depth_replay_ignore_bind_exact >> conj_tac
                  >- irule depth_replay_update_gas_refund >>
                  irule depth_replay_consume_gas) >>
              irule depth_replay_access_slot) >>
          irule depth_replay_get_original) >>
      irule depth_replay_get_accounts) >>
  irule depth_replay_get_gas_left
QED

Theorem depth_replay_step_sstore:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (step_sstore transient) (step_sstore transient)
Proof
  pure_rewrite_tac[step_sstore_def, LET_THM] >> BETA_TAC >>
  irule depth_replay_bind_exact >> conj_tac
  >- (gen_tac >> BETA_TAC >>
      irule depth_replay_bind_exact >> conj_tac
      >- (gen_tac >> BETA_TAC >>
          irule depth_replay_ignore_bind_exact >> conj_tac
          >- (Cases_on `transient` >> pure_rewrite_tac[COND_CLAUSES]
              >- irule depth_replay_consume_gas >>
              irule depth_replay_step_sstore_gas_consumption) >>
          irule depth_replay_ignore_bind_exact >> conj_tac
          >- irule depth_replay_assert_not_static >>
          Cases_on `transient` >> pure_rewrite_tac[COND_CLAUSES]
          >- irule depth_replay_write_transient_storage >>
          irule depth_replay_write_storage) >>
      irule depth_replay_get_callee) >>
  irule depth_replay_pop_stack
QED

Theorem depth_replay_step_log:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (step_log n) (step_log n)
Proof
  pure_rewrite_tac[step_log_def, LET_THM] >> BETA_TAC >>
  irule depth_replay_bind_exact >> conj_tac
  >- (gen_tac >> BETA_TAC >>
      irule depth_replay_bind_exact >> conj_tac
      >- (gen_tac >> BETA_TAC >>
          irule depth_replay_ignore_bind_exact >> conj_tac
          >- irule depth_replay_consume_gas >>
          irule depth_replay_ignore_bind_exact >> conj_tac
          >- irule depth_replay_expand_memory >>
          irule depth_replay_ignore_bind_exact >> conj_tac
          >- irule depth_replay_assert_not_static >>
          irule depth_replay_bind_exact >> conj_tac
          >- (gen_tac >> BETA_TAC >>
              irule depth_replay_bind_exact >> conj_tac
              >- (gen_tac >> BETA_TAC >> irule depth_replay_push_logs) >>
              irule depth_replay_read_memory) >>
          irule depth_replay_get_callee) >>
      irule depth_replay_memory_expansion_info) >>
  irule depth_replay_pop_stack
QED

Theorem depth_replay_step_self_destruct:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    step_self_destruct step_self_destruct
Proof
  pure_rewrite_tac[step_self_destruct_def, LET_THM] >> BETA_TAC >>
  irule depth_replay_bind_exact >> conj_tac
  >- (gen_tac >> BETA_TAC >>
      irule depth_replay_bind_exact >> conj_tac
      >- (gen_tac >> BETA_TAC >>
          irule depth_replay_bind_exact >> conj_tac
          >- (gen_tac >> BETA_TAC >>
              irule depth_replay_ignore_bind_exact >> conj_tac
              >- irule depth_replay_set_return_data >>
              irule depth_replay_bind_exact >> conj_tac
              >- (gen_tac >> BETA_TAC >>
                  irule depth_replay_ignore_bind_exact >> conj_tac
                  >- irule depth_replay_consume_gas >>
                  irule depth_replay_ignore_bind_exact >> conj_tac
                  >- irule depth_replay_assert_not_static >>
                  irule depth_replay_ignore_bind_exact >> conj_tac
                  >- irule depth_replay_update_accounts >>
                  irule depth_replay_bind_exact >> conj_tac
                  >- (gen_tac >> BETA_TAC >>
                      irule depth_replay_ignore_bind_exact >> conj_tac
                      >- (IF_CASES_TAC >> pure_rewrite_tac[COND_CLAUSES]
                          >- (irule depth_replay_ignore_bind_exact >> conj_tac
                              >- irule depth_replay_update_accounts >>
                              irule depth_replay_add_to_delete) >>
                          irule depth_replay_return >> simp[]) >>
                      irule depth_replay_finish) >>
                  irule depth_replay_get_original) >>
              irule depth_replay_get_accounts) >>
          irule depth_replay_get_callee) >>
      irule depth_replay_access_address) >>
  irule depth_replay_pop_stack
QED

Theorem depth_replay_abort_unuse:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (abort_unuse n) (abort_unuse n)
Proof
  pure_rewrite_tac[abort_unuse_def] >>
  irule depth_replay_ignore_bind_exact >> conj_tac
  >- irule depth_replay_unuse_gas >>
  irule depth_replay_ignore_bind_exact >> conj_tac
  >- irule depth_replay_push_stack >> irule depth_replay_inc_pc
QED

Theorem depth_replay_abort_create_exists:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (abort_create_exists address) (abort_create_exists address)
Proof
  pure_rewrite_tac[abort_create_exists_def] >>
  irule depth_replay_ignore_bind_exact >> conj_tac
  >- irule depth_replay_update_accounts >>
  irule depth_replay_ignore_bind_exact >> conj_tac
  >- irule depth_replay_push_stack >> irule depth_replay_inc_pc
QED

Theorem depth_replay_abort_call_value:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (abort_call_value stipend) (abort_call_value stipend)
Proof
  pure_rewrite_tac[abort_call_value_def] >>
  irule depth_replay_ignore_bind_exact >> conj_tac
  >- irule depth_replay_push_stack >>
  irule depth_replay_ignore_bind_exact >> conj_tac
  >- irule depth_replay_set_return_data >>
  irule depth_replay_ignore_bind_exact >> conj_tac
  >- irule depth_replay_unuse_gas >> irule depth_replay_inc_pc
QED

Theorem depth_replay_proceed_create:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (proceed_create sender address value code gas)
    (proceed_create sender address value code gas)
Proof
  pure_rewrite_tac[proceed_create_def, LET_THM] >> BETA_TAC >>
  irule depth_replay_ignore_bind_exact >> conj_tac
  >- irule depth_replay_update_accounts >>
  irule depth_replay_bind_exact >> conj_tac
  >- (gen_tac >> BETA_TAC >>
      irule depth_replay_bind_exact >> conj_tac
      >- (gen_tac >> BETA_TAC >>
          irule depth_replay_ignore_bind_exact >> conj_tac
          >- irule depth_replay_set_original >>
          irule depth_replay_ignore_bind_exact >> conj_tac
          >- irule depth_replay_update_accounts >>
          irule depth_replay_push_context) >>
      irule depth_replay_get_original) >>
  irule depth_replay_get_rollback
QED

Theorem depth_replay_step_create:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (step_create two) (step_create two)
Proof
  pure_rewrite_tac[step_create_def, LET_THM] >> BETA_TAC >>
  irule depth_replay_bind_exact >> conj_tac
  >- (gen_tac >> BETA_TAC >>
      irule depth_replay_bind_exact >> conj_tac
      >- (gen_tac >> BETA_TAC >>
          irule depth_replay_ignore_bind_exact >> conj_tac
          >- irule depth_replay_consume_gas >>
          irule depth_replay_ignore_bind_exact >> conj_tac
          >- irule depth_replay_expand_memory >>
          irule depth_replay_bind_exact >> conj_tac
          >- (gen_tac >> BETA_TAC >>
              irule depth_replay_bind_exact >> conj_tac
              >- (gen_tac >> BETA_TAC >>
                  irule depth_replay_bind_exact >> conj_tac
                  >- (gen_tac >> BETA_TAC >> suspend "setup") >>
                  irule depth_replay_get_accounts) >>
              irule depth_replay_get_callee) >>
          irule depth_replay_read_memory) >>
      irule depth_replay_memory_expansion_info) >>
  irule depth_replay_pop_stack
QED

Resume depth_replay_step_create[setup]:
  irule depth_replay_ignore_bind_exact >> conj_tac
  >- irule depth_replay_assert >>
  irule depth_replay_bind_exact >> conj_tac
  >- (gen_tac >> BETA_TAC >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_consume_gas >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_assert_not_static >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_set_return_data >>
      irule depth_replay_bind_exact >> conj_tac
      >- (gen_tac >> BETA_TAC >>
          IF_CASES_TAC >> pure_rewrite_tac[COND_CLAUSES]
          >- irule depth_replay_abort_unuse >>
          irule depth_replay_ignore_bind_exact >> conj_tac
          >- irule depth_replay_access_address >>
          irule depth_replay_ignore_bind_exact >> conj_tac
          >- irule depth_replay_ensure_storage_in_domain >>
          IF_CASES_TAC >> pure_rewrite_tac[COND_CLAUSES]
          >- irule depth_replay_abort_create_exists >>
          irule depth_replay_proceed_create) >>
      irule depth_replay_get_num_contexts) >>
  irule depth_replay_get_gas_left
QED

Finalise depth_replay_step_create

Theorem depth_replay_precompile_bls_g1add:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    precompile_bls_g1add precompile_bls_g1add
Proof
  pure_rewrite_tac[precompile_bls_g1add_def] >>
  irule depth_replay_bind_exact >> conj_tac
  >- (qx_gen_tac `input` >> BETA_TAC >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_consume_gas >>
      Cases_on `bls12381$bls_g1add input` >>
      pure_rewrite_tac[optionTheory.option_case_def] >> BETA_TAC
      >- irule depth_replay_fail >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_set_return_data >> irule depth_replay_finish) >>
  irule depth_replay_get_call_data
QED

Theorem depth_replay_precompile_bls_g1msm:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    precompile_bls_g1msm precompile_bls_g1msm
Proof
  pure_rewrite_tac[precompile_bls_g1msm_def, LET_THM] >> BETA_TAC >>
  irule depth_replay_bind_exact >> conj_tac
  >- (qx_gen_tac `input` >> BETA_TAC >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_consume_gas >>
      Cases_on `bls12381$bls_g1msm input` >>
      pure_rewrite_tac[optionTheory.option_case_def] >> BETA_TAC
      >- irule depth_replay_fail >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_set_return_data >> irule depth_replay_finish) >>
  irule depth_replay_get_call_data
QED

Theorem depth_replay_precompile_bls_g2add:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    precompile_bls_g2add precompile_bls_g2add
Proof
  pure_rewrite_tac[precompile_bls_g2add_def] >>
  irule depth_replay_bind_exact >> conj_tac
  >- (qx_gen_tac `input` >> BETA_TAC >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_consume_gas >>
      Cases_on `bls12381$bls_g2add input` >>
      pure_rewrite_tac[optionTheory.option_case_def] >> BETA_TAC
      >- irule depth_replay_fail >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_set_return_data >> irule depth_replay_finish) >>
  irule depth_replay_get_call_data
QED

Theorem depth_replay_precompile_bls_g2msm:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    precompile_bls_g2msm precompile_bls_g2msm
Proof
  pure_rewrite_tac[precompile_bls_g2msm_def, LET_THM] >> BETA_TAC >>
  irule depth_replay_bind_exact >> conj_tac
  >- (qx_gen_tac `input` >> BETA_TAC >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_consume_gas >>
      Cases_on `bls12381$bls_g2msm input` >>
      pure_rewrite_tac[optionTheory.option_case_def] >> BETA_TAC
      >- irule depth_replay_fail >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_set_return_data >> irule depth_replay_finish) >>
  irule depth_replay_get_call_data
QED

Theorem depth_replay_precompile_bls_pairing:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    precompile_bls_pairing precompile_bls_pairing
Proof
  pure_rewrite_tac[precompile_bls_pairing_def, LET_THM] >> BETA_TAC >>
  irule depth_replay_bind_exact >> conj_tac
  >- (qx_gen_tac `input` >> BETA_TAC >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_consume_gas >>
      Cases_on `bls12381$bls_pairing input` >>
      pure_rewrite_tac[optionTheory.option_case_def] >> BETA_TAC
      >- irule depth_replay_fail >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_set_return_data >> irule depth_replay_finish) >>
  irule depth_replay_get_call_data
QED

Theorem depth_replay_precompile_bls_map_fp_to_g1:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    precompile_bls_map_fp_to_g1 precompile_bls_map_fp_to_g1
Proof
  pure_rewrite_tac[precompile_bls_map_fp_to_g1_def] >>
  irule depth_replay_bind_exact >> conj_tac
  >- (qx_gen_tac `input` >> BETA_TAC >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_consume_gas >>
      Cases_on `bls12381$bls_map_fp_to_g1 input` >>
      pure_rewrite_tac[optionTheory.option_case_def] >> BETA_TAC
      >- irule depth_replay_fail >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_set_return_data >> irule depth_replay_finish) >>
  irule depth_replay_get_call_data
QED

Theorem depth_replay_precompile_bls_map_fp2_to_g2:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    precompile_bls_map_fp2_to_g2 precompile_bls_map_fp2_to_g2
Proof
  pure_rewrite_tac[precompile_bls_map_fp2_to_g2_def] >>
  irule depth_replay_bind_exact >> conj_tac
  >- (qx_gen_tac `input` >> BETA_TAC >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_consume_gas >>
      Cases_on `bls12381$bls_map_fp2_to_g2 input` >>
      pure_rewrite_tac[optionTheory.option_case_def] >> BETA_TAC
      >- irule depth_replay_fail >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_set_return_data >> irule depth_replay_finish) >>
  irule depth_replay_get_call_data
QED

Theorem depth_replay_precompile_identity:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    precompile_identity precompile_identity
Proof
  pure_rewrite_tac[precompile_identity_def, LET_THM] >> BETA_TAC >>
  irule depth_replay_bind_exact >> conj_tac
  >- (gen_tac >> BETA_TAC >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_consume_gas >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_set_return_data >> irule depth_replay_finish) >>
  irule depth_replay_get_call_data
QED

Theorem depth_replay_precompile_sha2_256:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    precompile_sha2_256 precompile_sha2_256
Proof
  pure_rewrite_tac[precompile_sha2_256_def, LET_THM] >> BETA_TAC >>
  irule depth_replay_bind_exact >> conj_tac
  >- (gen_tac >> BETA_TAC >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_consume_gas >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_set_return_data >> irule depth_replay_finish) >>
  irule depth_replay_get_call_data
QED

Theorem depth_replay_precompile_modexp:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    precompile_modexp precompile_modexp
Proof
  pure_rewrite_tac[precompile_modexp_def, LET_THM] >> BETA_TAC >>
  irule depth_replay_bind_exact >> conj_tac
  >- (gen_tac >> BETA_TAC >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_assert >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_consume_gas >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_set_return_data >> irule depth_replay_finish) >>
  irule depth_replay_get_call_data
QED

Theorem depth_replay_precompile_ripemd_160:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    precompile_ripemd_160 precompile_ripemd_160
Proof
  pure_rewrite_tac[precompile_ripemd_160_def, LET_THM] >> BETA_TAC >>
  irule depth_replay_bind_exact >> conj_tac
  >- (qx_gen_tac `input` >> BETA_TAC >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_consume_gas >>
      Cases_on `ripemd160$RIPEMD_160_bytes input` >>
      pure_rewrite_tac[optionTheory.option_case_def] >> BETA_TAC
      >- irule depth_replay_fail >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_set_return_data >> irule depth_replay_finish) >>
  irule depth_replay_get_call_data
QED

Theorem depth_replay_precompile_ecrecover:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    precompile_ecrecover precompile_ecrecover
Proof
  pure_rewrite_tac[precompile_ecrecover_def, LET_THM] >> BETA_TAC >>
  irule depth_replay_bind_exact >> conj_tac
  >- (gen_tac >> BETA_TAC >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_consume_gas >>
      qmatch_goalsub_abbrev_tac `option_CASE answer _ _` >>
      Cases_on `answer` >> pure_rewrite_tac[optionTheory.option_case_def] >> BETA_TAC
      >- irule depth_replay_finish >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_set_return_data >> irule depth_replay_finish) >>
  irule depth_replay_get_call_data
QED

Theorem depth_replay_precompile_ecadd:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    precompile_ecadd precompile_ecadd
Proof
  pure_rewrite_tac[precompile_ecadd_def, LET_THM] >> BETA_TAC >>
  irule depth_replay_bind_exact >> conj_tac
  >- (gen_tac >> BETA_TAC >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_consume_gas >>
      qmatch_goalsub_abbrev_tac `option_CASE answer _ _` >>
      Cases_on `answer` >> pure_rewrite_tac[optionTheory.option_case_def] >> BETA_TAC
      >- irule depth_replay_fail >>
      qmatch_goalsub_abbrev_tac `pair_CASE coords _` >> Cases_on `coords` >>
      pure_rewrite_tac[pairTheory.pair_case_def] >> BETA_TAC >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_set_return_data >> irule depth_replay_finish) >>
  irule depth_replay_get_call_data
QED

Theorem depth_replay_precompile_ecmul:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    precompile_ecmul precompile_ecmul
Proof
  pure_rewrite_tac[precompile_ecmul_def, LET_THM] >> BETA_TAC >>
  irule depth_replay_bind_exact >> conj_tac
  >- (gen_tac >> BETA_TAC >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_consume_gas >>
      qmatch_goalsub_abbrev_tac `option_CASE answer _ _` >>
      Cases_on `answer` >> pure_rewrite_tac[optionTheory.option_case_def] >> BETA_TAC
      >- irule depth_replay_fail >>
      qmatch_goalsub_abbrev_tac `pair_CASE coords _` >> Cases_on `coords` >>
      pure_rewrite_tac[pairTheory.pair_case_def] >> BETA_TAC >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_set_return_data >> irule depth_replay_finish) >>
  irule depth_replay_get_call_data
QED

Theorem depth_replay_precompile_ecpairing:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    precompile_ecpairing precompile_ecpairing
Proof
  pure_rewrite_tac[precompile_ecpairing_def, LET_THM] >> BETA_TAC >>
  irule depth_replay_bind_exact >> conj_tac
  >- (gen_tac >> BETA_TAC >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_consume_gas >>
      IF_CASES_TAC >> pure_rewrite_tac[COND_CLAUSES]
      >- irule depth_replay_fail >>
      qmatch_goalsub_abbrev_tac `option_CASE answer _ _` >>
      Cases_on `answer` >> pure_rewrite_tac[optionTheory.option_case_def] >> BETA_TAC
      >- irule depth_replay_fail >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_set_return_data >> irule depth_replay_finish) >>
  irule depth_replay_get_call_data
QED

Theorem depth_replay_precompile_blake2f:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    precompile_blake2f precompile_blake2f
Proof
  pure_rewrite_tac[precompile_blake2f_def, LET_THM] >> BETA_TAC >>
  irule depth_replay_bind_exact >> conj_tac
  >- (gen_tac >> BETA_TAC >>
      IF_CASES_TAC >> pure_rewrite_tac[COND_CLAUSES]
      >- irule depth_replay_fail >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_consume_gas >>
      IF_CASES_TAC >> pure_rewrite_tac[COND_CLAUSES]
      >- irule depth_replay_fail >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_set_return_data >> irule depth_replay_finish) >>
  irule depth_replay_get_call_data
QED

Theorem depth_replay_precompile_p256verify:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    precompile_p256verify precompile_p256verify
Proof
  pure_rewrite_tac[precompile_p256verify_def, LET_THM] >> BETA_TAC >>
  irule depth_replay_bind_exact >> conj_tac
  >- (gen_tac >> BETA_TAC >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_consume_gas >>
      IF_CASES_TAC >> pure_rewrite_tac[COND_CLAUSES]
      >- irule depth_replay_finish >>
      IF_CASES_TAC >> pure_rewrite_tac[COND_CLAUSES]
      >- (irule depth_replay_ignore_bind_exact >> conj_tac
          >- irule depth_replay_set_return_data >> irule depth_replay_finish) >>
      irule depth_replay_finish) >>
  irule depth_replay_get_call_data
QED

Theorem depth_replay_precompile_point_eval:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    precompile_point_eval precompile_point_eval
Proof
  pure_rewrite_tac[precompile_point_eval_def, LET_THM] >> BETA_TAC >>
  irule depth_replay_bind_exact >> conj_tac
  >- (gen_tac >> BETA_TAC >>
      IF_CASES_TAC >> pure_rewrite_tac[COND_CLAUSES]
      >- irule depth_replay_fail >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_consume_gas >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_assert >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_assert >>
      qmatch_goalsub_abbrev_tac `pair_CASE options _` >> Cases_on `options` >>
      pure_rewrite_tac[pairTheory.pair_case_def] >> BETA_TAC >>
      qmatch_goalsub_abbrev_tac `option_CASE first _ _` >>
      Cases_on `first` >> pure_rewrite_tac[optionTheory.option_case_def] >> BETA_TAC
      >- irule depth_replay_fail >>
      qmatch_goalsub_abbrev_tac `option_CASE second _ _` >>
      Cases_on `second` >> pure_rewrite_tac[optionTheory.option_case_def] >> BETA_TAC
      >- irule depth_replay_fail >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_assert >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_set_return_data >> irule depth_replay_finish) >>
  irule depth_replay_get_call_data
QED

Theorem depth_replay_dispatch_precompiles:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (dispatch_precompiles address) (dispatch_precompiles address)
Proof
  pure_rewrite_tac[dispatch_precompiles_def] >> rpt IF_CASES_TAC >>
  simp[depth_replay_precompile_ecrecover, depth_replay_precompile_sha2_256,
       depth_replay_precompile_ripemd_160, depth_replay_precompile_identity,
       depth_replay_precompile_modexp, depth_replay_precompile_ecadd,
       depth_replay_precompile_ecmul, depth_replay_precompile_ecpairing,
       depth_replay_precompile_blake2f, depth_replay_precompile_point_eval,
       depth_replay_precompile_bls_g1add, depth_replay_precompile_bls_g1msm,
       depth_replay_precompile_bls_g2add, depth_replay_precompile_bls_g2msm,
       depth_replay_precompile_bls_pairing, depth_replay_precompile_bls_map_fp_to_g1,
       depth_replay_precompile_bls_map_fp2_to_g2, depth_replay_precompile_p256verify,
       depth_replay_fail]
QED

Theorem depth_replay_proceed_call:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (proceed_call op sender address value off sz code gas output)
    (proceed_call op sender address value off sz code gas output)
Proof
  pure_rewrite_tac[proceed_call_def, LET_THM] >> BETA_TAC >>
  irule depth_replay_bind_exact >> conj_tac
  >- (gen_tac >> BETA_TAC >>
      irule depth_replay_bind_exact >> conj_tac
      >- (gen_tac >> BETA_TAC >>
          irule depth_replay_ignore_bind_exact >> conj_tac
          >- (IF_CASES_TAC >> pure_rewrite_tac[COND_CLAUSES]
              >- irule depth_replay_update_accounts >>
              irule depth_replay_return >> simp[]) >>
          irule depth_replay_bind_exact >> conj_tac
          >- (gen_tac >> BETA_TAC >>
              irule depth_replay_bind_exact >> conj_tac
              >- (gen_tac >> BETA_TAC >>
                  irule depth_replay_bind_exact >> conj_tac
                  >- (gen_tac >> BETA_TAC >>
                      irule depth_replay_ignore_bind_exact >> conj_tac
                      >- irule depth_replay_push_context >>
                      IF_CASES_TAC >> pure_rewrite_tac[COND_CLAUSES]
                      >- irule depth_replay_dispatch_precompiles >>
                      irule depth_replay_return >> simp[]) >>
                  irule depth_replay_get_static) >>
              irule depth_replay_get_value) >>
          irule depth_replay_get_caller) >>
      irule depth_replay_read_memory) >>
  irule depth_replay_get_rollback
QED

Theorem depth_replay_step_call:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (step_call op) (step_call op)
Proof
  pure_rewrite_tac[step_call_def, LET_THM] >> BETA_TAC >>
  irule depth_replay_bind_exact >> conj_tac
  >- (gen_tac >> BETA_TAC >>
      qmatch_goalsub_abbrev_tac `max_expansion_range args_range ret_range` >>
      qabbrev_tac `xr = max_expansion_range args_range ret_range` >>
      Cases_on `xr` >>
      CONV_TAC (DEPTH_CONV pairLib.PAIRED_BETA_CONV) >> BETA_TAC >>
      suspend "memory") >>
  irule depth_replay_pop_stack
QED

Resume depth_replay_step_call[memory]:
  irule depth_replay_bind_exact >> conj_tac
  >- (gen_tac >> BETA_TAC >>
      irule depth_replay_bind_exact >> conj_tac
      >- (gen_tac >> BETA_TAC >>
          irule depth_replay_bind_exact >> conj_tac
          >- (gen_tac >> BETA_TAC >>
              irule depth_replay_bind_exact >> conj_tac
              >- (gen_tac >> pairarg_tac >> asm_rewrite_tac[] >>
                  CONV_TAC (DEPTH_CONV pairLib.PAIRED_BETA_CONV) >> BETA_TAC >>
                  suspend "gas") >>
              qmatch_goalsub_abbrev_tac `option_CASE delegate _ _` >>
              Cases_on `delegate` >>
              pure_rewrite_tac[optionTheory.option_case_def] >> BETA_TAC
              >- (irule depth_replay_return >> simp[]) >>
              irule depth_replay_bind_exact >> conj_tac
              >- (gen_tac >> BETA_TAC >> irule depth_replay_return >> simp[]) >>
              irule depth_replay_access_address) >>
          irule depth_replay_get_accounts) >>
      irule depth_replay_access_address) >>
  irule depth_replay_memory_expansion_info
QED

Resume depth_replay_step_call[gas]:
  irule depth_replay_bind_exact >> conj_tac
  >- (gen_tac >> BETA_TAC >>
      qmatch_goalsub_abbrev_tac `call_gas val gas_left gas_avail mem_cost rest_cost` >>
      qabbrev_tac `cg = call_gas val gas_left gas_avail mem_cost rest_cost` >>
      Cases_on `cg` >>
      CONV_TAC (DEPTH_CONV pairLib.PAIRED_BETA_CONV) >> BETA_TAC >>
      suspend "effects") >>
  irule depth_replay_get_gas_left
QED

Resume depth_replay_step_call[effects]:
  irule depth_replay_ignore_bind_exact >> conj_tac
  >- irule depth_replay_consume_gas >>
  irule depth_replay_ignore_bind_exact >> conj_tac
  >- (IF_CASES_TAC >> pure_rewrite_tac[COND_CLAUSES]
      >- irule depth_replay_assert_not_static >>
      irule depth_replay_return >> simp[]) >>
  irule depth_replay_ignore_bind_exact >> conj_tac
  >- irule depth_replay_expand_memory >>
  irule depth_replay_bind_exact >> conj_tac
  >- (gen_tac >> BETA_TAC >>
      IF_CASES_TAC >> pure_rewrite_tac[COND_CLAUSES]
      >- irule depth_replay_abort_call_value >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_set_return_data >>
      irule depth_replay_bind_exact >> conj_tac
      >- (gen_tac >> BETA_TAC >>
          IF_CASES_TAC >> pure_rewrite_tac[COND_CLAUSES]
          >- irule depth_replay_abort_unuse >>
          irule depth_replay_proceed_call) >>
      irule depth_replay_get_num_contexts) >>
  irule depth_replay_get_callee
QED

Finalise depth_replay_step_call

Theorem depth_replay_step_inst:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (step_inst op) (step_inst op)
Proof
  Cases_on `op` >> pure_rewrite_tac[step_inst_def] >>
  simp_tac bool_ss [depth_replay_step_binop, depth_replay_step_monop,
       depth_replay_step_modop, depth_replay_step_exp,
       depth_replay_step_txParams, depth_replay_step_keccak256,
       depth_replay_step_balance, depth_replay_step_call_data_load,
       depth_replay_step_ext_code_size, depth_replay_step_ext_code_copy,
       depth_replay_step_return_data_copy, depth_replay_step_ext_code_hash,
       depth_replay_step_block_hash, depth_replay_step_self_balance,
       depth_replay_step_blob_hash, depth_replay_step_pop,
       depth_replay_step_mload, depth_replay_step_mstore,
       depth_replay_step_sload, depth_replay_step_sstore,
       depth_replay_step_jump, depth_replay_step_jumpi,
       depth_replay_consume_gas, depth_replay_step_push,
       depth_replay_step_dup, depth_replay_step_swap, depth_replay_step_log,
       depth_replay_step_create, depth_replay_step_call,
       depth_replay_step_return, depth_replay_fail,
       depth_replay_step_self_destruct]
  >- (irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_set_return_data >> irule depth_replay_finish) >>
  FIRST [irule depth_replay_step_msgParams, irule depth_replay_step_context,
         irule depth_replay_step_copy_to_memory] >>
  simp[depth_replay_get_call_data, depth_replay_get_current_code]
QED

Theorem step_body_fetch_factor[local]:
  step_inner =
    bind (bind get_current_context
      (\c. return (c.msgParams.code, c.msgParams.parsed, c.pc)))
      (\(code, parsed, pc).
        case FLOOKUP parsed pc of
        | SOME op => ignore_bind (step_inst op) (inc_pc_or_jump op)
        | NONE => if LENGTH code <= pc then step_inst Stop else step_inst Invalid)
Proof
  simp[step_inner_def, bind_assoc, LET_THM]
QED

Theorem depth_replay_step_body:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    step_inner step_inner
Proof
  pure_rewrite_tac[step_body_fetch_factor] >>
  irule depth_replay_bind_exact >> conj_tac
  >- (gen_tac >> PairCases_on `x` >>
      CONV_TAC (DEPTH_CONV pairLib.PAIRED_BETA_CONV) >> BETA_TAC >>
      Cases_on `FLOOKUP x1 x2` >>
      pure_asm_rewrite_tac[optionTheory.option_CLAUSES] >> BETA_TAC
      >- (IF_CASES_TAC >> irule depth_replay_step_inst) >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_step_inst >> irule depth_replay_inc_pc_or_jump) >>
  ho_match_mp_tac depth_replay_context_read >> simp[]
QED

Theorem depth_replay_nested_get_output_to:
  depth_replay_judgement depth d
    (\s t. depth_replay_rel depth d s t /\ SUC depth < LENGTH s.contexts)
    (\x s y t. x = y /\ depth_replay_rel depth d s t /\ SUC depth < LENGTH s.contexts)
    get_output_to get_output_to
Proof
  simp[depth_replay_judgement_def, depth_replay_rel_def] >> rpt strip_tac >>
  Cases_on `s.contexts` >> gvs[] >> PairCases_on `h` >>
  rename1 `s.contexts = (ctxt, rb)::rest` >>
  `depth < LENGTH rest` by decide_tac >>
  simp[get_output_to_def, get_current_context_def, bind_def, return_def,
       shadow_depth_def, shadow_depth_contexts_cons]
QED

Theorem depth_replay_nested_pop_context:
  depth_replay_judgement depth d
    (\s t. depth_replay_rel depth d s t /\ SUC depth < LENGTH s.contexts)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    pop_context pop_context
Proof
  simp[depth_replay_judgement_def, depth_replay_rel_def] >> rpt strip_tac >>
  Cases_on `s.contexts` >> gvs[] >> PairCases_on `h` >>
  rename1 `s.contexts = (ctxt, rb)::rest` >>
  `depth < LENGTH rest` by decide_tac >>
  simp[pop_context_def, return_def, shadow_depth_def, shadow_depth_contexts_cons,
       depth_output_to_def, context_at_depth_def]
QED

Theorem depth_replay_nested_frame[local]:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t) f f /\
  (!s x s'. f s = (INL x, s') ==> LENGTH s'.contexts = LENGTH s.contexts) ==>
  depth_replay_judgement depth d
    (\s t. depth_replay_rel depth d s t /\ SUC depth < LENGTH s.contexts)
    (\x s y t. (x = y /\ depth_replay_rel depth d s t) /\ SUC depth < LENGTH s.contexts) f f
Proof
  strip_tac >> ho_match_mp_tac depth_replay_success_frame >> rpt conj_tac
  >- (irule depth_replay_consequence >> goal_assum (drule_at Any) >> simp[])
  >- simp[] >> metis_tac[]
QED

Theorem get_gas_left_context_length[local]:
  get_gas_left s = (r, s') ==> LENGTH s'.contexts = LENGTH s.contexts
Proof
  simp[get_gas_left_def, get_current_context_def, bind_def, return_def,
       fail_def, AllCaseEqs()] >> rw[]
QED

Theorem depth_replay_nested_get_gas_left:
  depth_replay_judgement depth d
    (\s t. depth_replay_rel depth d s t /\ SUC depth < LENGTH s.contexts)
    (\x s y t. (x = y /\ depth_replay_rel depth d s t) /\ SUC depth < LENGTH s.contexts)
    get_gas_left get_gas_left
Proof
  irule depth_replay_nested_frame >>
  simp[depth_replay_get_gas_left, get_gas_left_context_length]
QED

Theorem consume_gas_context_length[local]:
  consume_gas n s = (r, s') ==> LENGTH s'.contexts = LENGTH s.contexts
Proof
  simp[consume_gas_def, get_current_context_def, set_current_context_def,
       bind_def, ignore_bind_def, return_def, assert_def, fail_def, AllCaseEqs()] >> rw[] >>
  gvs[assert_def, ignore_bind_def, bind_def, set_current_context_def,
      return_def, fail_def, AllCaseEqs()] >> Cases_on `s.contexts` >> gvs[]
QED

Theorem set_return_data_context_length[local]:
  set_return_data rd s = (r, s') ==> LENGTH s'.contexts = LENGTH s.contexts
Proof
  Cases_on `s.contexts` >>
  simp[set_return_data_def, get_current_context_def, set_current_context_def,
       bind_def, return_def, fail_def, AllCaseEqs()] >> rw[] >> gvs[]
QED

Theorem get_return_data_context_length[local]:
  get_return_data s = (r, s') ==> LENGTH s'.contexts = LENGTH s.contexts
Proof
  simp[get_return_data_def, get_current_context_def, bind_def, return_def,
       fail_def, AllCaseEqs()] >> rw[]
QED

Theorem depth_replay_nested_consume_gas:
  depth_replay_judgement depth d
    (\s t. depth_replay_rel depth d s t /\ SUC depth < LENGTH s.contexts)
    (\x s y t. (x = y /\ depth_replay_rel depth d s t) /\ SUC depth < LENGTH s.contexts)
    (consume_gas n) (consume_gas n)
Proof
  irule depth_replay_nested_frame >>
  simp[depth_replay_consume_gas] >> metis_tac[consume_gas_context_length]
QED

Theorem depth_replay_nested_set_return_data:
  depth_replay_judgement depth d
    (\s t. depth_replay_rel depth d s t /\ SUC depth < LENGTH s.contexts)
    (\x s y t. (x = y /\ depth_replay_rel depth d s t) /\ SUC depth < LENGTH s.contexts)
    (set_return_data rd) (set_return_data rd)
Proof
  irule depth_replay_nested_frame >>
  simp[depth_replay_set_return_data] >> metis_tac[set_return_data_context_length]
QED

Theorem depth_replay_nested_get_return_data:
  depth_replay_judgement depth d
    (\s t. depth_replay_rel depth d s t /\ SUC depth < LENGTH s.contexts)
    (\x s y t. (x = y /\ depth_replay_rel depth d s t) /\ SUC depth < LENGTH s.contexts)
    get_return_data get_return_data
Proof
  irule depth_replay_nested_frame >>
  simp[depth_replay_get_return_data, get_return_data_context_length]
QED

Theorem depth_replay_bind_through:
  depth_replay_judgement depth d P (\x s y t. x = y /\ Pnext s t) f f /\
  (!x. depth_replay_judgement depth d Pnext Q (k x) (k x)) ==>
  depth_replay_judgement depth d P Q (bind f k) (bind f k)
Proof
  strip_tac >> irule depth_replay_bind >>
  qexists_tac `\x s y t. x = y /\ Pnext s t` >> simp[] >>
  qpat_x_assum `!x. _` mp_tac >> simp[depth_replay_judgement_def]
QED

Theorem depth_replay_nested_pop_and_incorporate:
  depth_replay_judgement depth d
    (\s t. depth_replay_rel depth d s t /\ SUC depth < LENGTH s.contexts)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (pop_and_incorporate_context success) (pop_and_incorporate_context success)
Proof
  pure_rewrite_tac[pop_and_incorporate_context_def, LET_THM] >> BETA_TAC >>
  irule depth_replay_bind_through >>
  qexists_tac `\s t. depth_replay_rel depth d s t /\ SUC depth < LENGTH s.contexts` >>
  reverse conj_tac
  >- (BETA_TAC >> pure_rewrite_tac[CONJ_ASSOC] >>
      irule depth_replay_nested_get_gas_left) >>
  gen_tac >> BETA_TAC >>
  irule depth_replay_bind_through >> qexists_tac `depth_replay_rel depth d` >>
  reverse conj_tac >- irule depth_replay_nested_pop_context >>
  gen_tac >> BETA_TAC >>
  irule depth_replay_ignore_bind_exact >> conj_tac
  >- irule depth_replay_unuse_gas >>
  Cases_on `success` >> pure_rewrite_tac[COND_CLAUSES]
  >- (irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_push_logs >> irule depth_replay_update_gas_refund) >>
  irule depth_replay_set_rollback
QED

Theorem depth_replay_nested_num_contexts_bind[local]:
  (!n. SUC depth < n ==> depth_replay_judgement depth d
    (\s t. depth_replay_rel depth d s t /\ SUC depth < LENGTH s.contexts) Q (k n) (k n)) ==>
  depth_replay_judgement depth d
    (\s t. depth_replay_rel depth d s t /\ SUC depth < LENGTH s.contexts) Q
    (bind get_num_contexts k) (bind get_num_contexts k)
Proof
  simp_tac bool_ss[depth_replay_judgement_def] >> rpt strip_tac >>
  simp[get_num_contexts_def, bind_def, return_def] >>
  `LENGTH t.contexts = LENGTH s.contexts` by
    gvs[depth_replay_rel_def, shadow_depth_def, shadow_depth_contexts_length] >>
  asm_rewrite_tac[] >>
  first_x_assum (qspec_then `LENGTH s.contexts` mp_tac) >>
  simp[] >> disch_then (qspecl_then [`s`, `t`] mp_tac) >>
  simp[] >> Cases_on `k (LENGTH s.contexts) s` >>
  Cases_on `k (LENGTH s.contexts) t` >> simp[]
QED

Theorem depth_replay_exception_caller[local]:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (do inc_pc;
        case outputTo of
        | Code address => if success then do set_return_data []; push_stack (w2w address) od
                          else do set_return_data output; push_stack (b2w F) od
        | Memory r => do set_return_data output; push_stack (b2w success);
                         write_memory r.offset (TAKE r.size output) od od)
    (do inc_pc;
        case outputTo of
        | Code address => if success then do set_return_data []; push_stack (w2w address) od
                          else do set_return_data output; push_stack (b2w F) od
        | Memory r => do set_return_data output; push_stack (b2w success);
                         write_memory r.offset (TAKE r.size output) od od)
Proof
  irule depth_replay_ignore_bind_exact >> conj_tac
  >- irule depth_replay_inc_pc >>
  Cases_on `outputTo` >> pure_rewrite_tac[return_destination_case_def] >> BETA_TAC
  >- (irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_set_return_data >>
      irule depth_replay_ignore_bind_exact >> conj_tac
      >- irule depth_replay_push_stack >> irule depth_replay_write_memory) >>
  Cases_on `success` >> simp_tac bool_ss[] >>
  (irule depth_replay_ignore_bind_exact >> conj_tac
   >- irule depth_replay_set_return_data >> irule depth_replay_push_stack)
QED

Theorem depth_replay_nested_exception_finish[local]:
  depth_replay_judgement depth d
    (\s t. depth_replay_rel depth d s t /\ SUC depth < LENGTH s.contexts)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (do output <- get_return_data; outputTo <- get_output_to;
        pop_and_incorporate_context success; inc_pc;
        case outputTo of
        | Code address => if success then do set_return_data []; push_stack (w2w address) od
                          else do set_return_data output; push_stack (b2w F) od
        | Memory r => do set_return_data output; push_stack (b2w success);
                         write_memory r.offset (TAKE r.size output) od od)
    (do output <- get_return_data; outputTo <- get_output_to;
        pop_and_incorporate_context success; inc_pc;
        case outputTo of
        | Code address => if success then do set_return_data []; push_stack (w2w address) od
                          else do set_return_data output; push_stack (b2w F) od
        | Memory r => do set_return_data output; push_stack (b2w success);
                         write_memory r.offset (TAKE r.size output) od od)
Proof
  irule depth_replay_bind_through >>
  qexists_tac `\s t. depth_replay_rel depth d s t /\ SUC depth < LENGTH s.contexts` >>
  reverse conj_tac
  >- (BETA_TAC >> pure_rewrite_tac[CONJ_ASSOC] >> irule depth_replay_nested_get_return_data) >>
  gen_tac >> BETA_TAC >> irule depth_replay_bind_through >>
  qexists_tac `\s t. depth_replay_rel depth d s t /\ SUC depth < LENGTH s.contexts` >>
  reverse conj_tac >- (BETA_TAC >> irule depth_replay_nested_get_output_to) >>
  gen_tac >> BETA_TAC >> pure_rewrite_tac[ignore_bind_def] >>
  irule depth_replay_bind_through >> qexists_tac `depth_replay_rel depth d` >>
  reverse conj_tac >- irule depth_replay_nested_pop_and_incorporate >>
  gen_tac >> BETA_TAC >>
  pure_rewrite_tac[GSYM ignore_bind_def] >> irule depth_replay_exception_caller
QED

Theorem depth_replay_nested_exception_prepare[local]:
  depth_replay_judgement depth d
    (\s t. depth_replay_rel depth d s t /\ SUC depth < LENGTH s.contexts)
    (\x s y t. x = y /\ depth_replay_rel depth d s t /\ SUC depth < LENGTH s.contexts)
    (if ~success /\ e <> SOME Reverted then
       do gasLeft <- get_gas_left; consume_gas gasLeft; set_return_data [] od
     else return ())
    (if ~success /\ e <> SOME Reverted then
       do gasLeft <- get_gas_left; consume_gas gasLeft; set_return_data [] od
     else return ())
Proof
  Cases_on `~success /\ e <> SOME Reverted` >> asm_rewrite_tac[]
  >- (irule depth_replay_bind_through >>
      qexists_tac `\s t. depth_replay_rel depth d s t /\ SUC depth < LENGTH s.contexts` >>
      reverse conj_tac
      >- (BETA_TAC >> pure_rewrite_tac[CONJ_ASSOC] >> irule depth_replay_nested_get_gas_left) >>
      gen_tac >> BETA_TAC >> pure_rewrite_tac[ignore_bind_def] >>
      irule depth_replay_bind_through >>
      qexists_tac `\s t. depth_replay_rel depth d s t /\ SUC depth < LENGTH s.contexts` >>
      reverse conj_tac
      >- (BETA_TAC >> pure_rewrite_tac[CONJ_ASSOC] >> irule depth_replay_nested_consume_gas) >>
      gen_tac >> BETA_TAC >> pure_rewrite_tac[CONJ_ASSOC] >>
      irule depth_replay_nested_set_return_data) >>
  irule depth_replay_return >> simp[]
QED

Theorem depth_replay_nested_handle_exception:
  depth_replay_judgement depth d
    (\s t. depth_replay_rel depth d s t /\ SUC depth < LENGTH s.contexts)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (handle_exception e) (handle_exception e)
Proof
  pure_rewrite_tac[handle_exception_def, LET_THM] >> BETA_TAC >>
  pure_rewrite_tac[ignore_bind_def] >>
  irule depth_replay_bind_through >>
  qexists_tac `\s t. depth_replay_rel depth d s t /\ SUC depth < LENGTH s.contexts` >>
  reverse conj_tac
  >- (BETA_TAC >> pure_rewrite_tac[GSYM ignore_bind_def] >>
      irule depth_replay_nested_exception_prepare) >>
  gen_tac >> BETA_TAC >> irule depth_replay_nested_num_contexts_bind >>
  rpt strip_tac >> `~(n <= 1)` by decide_tac >>
  BETA_TAC >> asm_rewrite_tac[] >>
  pure_rewrite_tac[GSYM ignore_bind_def] >>
  irule depth_replay_nested_exception_finish
QED

Theorem depth_replay_create_deposit[local]:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (do assert prefix_ok InvalidContractPrefix; consume_gas gas;
        assert size_ok OutOfGas; update_accounts f; reraise e od)
    (do assert prefix_ok InvalidContractPrefix; consume_gas gas;
        assert size_ok OutOfGas; update_accounts f; reraise e od)
Proof
  irule depth_replay_ignore_bind_exact >> conj_tac
  >- irule depth_replay_assert >>
  irule depth_replay_ignore_bind_exact >> conj_tac
  >- irule depth_replay_consume_gas >>
  irule depth_replay_ignore_bind_exact >> conj_tac
  >- irule depth_replay_assert >>
  irule depth_replay_ignore_bind_exact >> conj_tac
  >- irule depth_replay_update_accounts >>
  irule depth_replay_reraise >> simp[]
QED

Theorem depth_replay_nested_weaken[local]:
  depth_replay_judgement depth d (depth_replay_rel depth d) Q f f ==>
  depth_replay_judgement depth d
    (\s t. depth_replay_rel depth d s t /\ SUC depth < LENGTH s.contexts) Q f f
Proof
  strip_tac >> irule depth_replay_consequence >>
  goal_assum (drule_at Any) >> simp[]
QED

Theorem depth_replay_nested_handle_create:
  depth_replay_judgement depth d
    (\s t. depth_replay_rel depth d s t /\ SUC depth < LENGTH s.contexts)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (handle_create e) (handle_create e)
Proof
  pure_rewrite_tac[handle_create_def] >> irule depth_replay_bind_through >>
  qexists_tac `\s t. depth_replay_rel depth d s t /\ SUC depth < LENGTH s.contexts` >>
  reverse conj_tac
  >- (BETA_TAC >> pure_rewrite_tac[CONJ_ASSOC] >> irule depth_replay_nested_get_return_data) >>
  gen_tac >> BETA_TAC >> irule depth_replay_bind_through >>
  qexists_tac `\s t. depth_replay_rel depth d s t /\ SUC depth < LENGTH s.contexts` >>
  reverse conj_tac >- (BETA_TAC >> irule depth_replay_nested_get_output_to) >>
  qx_gen_tac `outputTo` >> BETA_TAC >> irule depth_replay_nested_weaken >>
  Cases_on `e`
  >- (Cases_on `outputTo` >>
      simp_tac bool_ss[optionTheory.option_case_def, return_destination_case_def,
        pairTheory.pair_case_thm] >> BETA_TAC
      >- (irule depth_replay_reraise >> simp[]) >>
      pure_rewrite_tac[LET_THM] >> BETA_TAC >> irule depth_replay_create_deposit) >>
  Cases_on `outputTo` >>
  simp_tac bool_ss[optionTheory.option_case_def, return_destination_case_def,
    pairTheory.pair_case_thm] >> BETA_TAC >>
  (irule depth_replay_reraise >> simp[])
QED

Theorem depth_replay_nested_handle_step:
  depth_replay_judgement depth d
    (\s t. depth_replay_rel depth d s t /\ SUC depth < LENGTH s.contexts)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (handle_step e) (handle_step e)
Proof
  pure_rewrite_tac[handle_step_def] >> Cases_on `vfm_abort e` >> asm_rewrite_tac[]
  >- (irule depth_replay_reraise >> simp[]) >>
  irule depth_replay_handle_invariant >> reverse conj_tac
  >- irule depth_replay_nested_handle_create >>
  qexists_tac `\s. SUC depth < LENGTH s.contexts` >> conj_tac
  >- (BETA_TAC >> rpt strip_tac >> drule handle_create_preserves_length >> simp[]) >>
  gen_tac >> BETA_TAC >> irule depth_replay_nested_handle_exception
QED

Theorem depth_replay_length[local]:
  depth_replay_rel depth d s t ==> LENGTH t.contexts = LENGTH s.contexts
Proof
  rw[depth_replay_rel_def, shadow_depth_def] >> simp[shadow_depth_contexts_length]
QED

Theorem depth_replay_step_inner_exact[local]:
  depth_replay_rel depth d s t /\ step_inner s = (r,u) ==>
  ?v. step_inner t = (r,v) /\ depth_replay_rel depth d u v
Proof
  strip_tac >> mp_tac depth_replay_step_body >>
  simp[depth_replay_judgement_def] >> disch_then drule >>
  Cases_on `r` >> Cases_on `step_inner t` >> Cases_on `q` >> simp[]
QED

Theorem depth_replay_nested_handle_step_exact[local]:
  depth_replay_rel depth d s t /\ SUC depth < LENGTH s.contexts /\
  handle_step e s = (r,u) ==>
  ?v. handle_step e t = (r,v) /\ depth_replay_rel depth d u v
Proof
  strip_tac >> mp_tac depth_replay_nested_handle_step >>
  simp[depth_replay_judgement_def] >> disch_then drule >>
  Cases_on `r` >> Cases_on `handle_step e t` >> Cases_on `q` >> simp[]
QED

Theorem handle_create_at_shadow_boundary[local]:
  depth_replay_rel depth d s t /\ LENGTH s.contexts = SUC depth ==>
  handle_create e t = (INR e,t)
Proof
  strip_tac >> Cases_on `s.contexts` >> gvs[depth_replay_rel_def] >>
  PairCases_on `h` >> Cases_on `e` >>
  gvs[shadow_depth_def, shadow_depth_contexts_def,
      handle_create_def, get_return_data_def, get_output_to_def,
      get_current_context_def, bind_def, return_def, reraise_def]
QED

Theorem replay_bind_no_halt[local]:
  (!s t. f s <> (INR NONE,t)) /\
  (!x s t. k x s <> (INR NONE,t)) ==>
  !s t. bind f k s <> (INR NONE,t)
Proof
  rpt strip_tac >> Cases_on `f s` >> Cases_on `q` >>
  gvs[bind_def] >> metis_tac[]
QED

Theorem replay_context_read_no_halt[local]:
  !s t. get_current_context s <> (INR NONE,t)
Proof
  simp[get_current_context_def, return_def, fail_def, AllCaseEqs()]
QED

Theorem replay_context_write_no_halt[local]:
  !s t. set_current_context c s <> (INR NONE,t)
Proof
  simp[set_current_context_def, return_def, fail_def, AllCaseEqs()]
QED

Theorem replay_get_gas_left_no_halt[local]:
  !s t. get_gas_left s <> (INR NONE,t)
Proof
  pure_rewrite_tac[get_gas_left_def] >> irule replay_bind_no_halt >>
  simp[replay_context_read_no_halt, return_def]
QED

Theorem replay_consume_gas_no_halt[local]:
  !s t. consume_gas n s <> (INR NONE,t)
Proof
  pure_rewrite_tac[consume_gas_def] >> irule replay_bind_no_halt >>
  conj_tac >- simp[replay_context_read_no_halt] >>
  gen_tac >> BETA_TAC >> pure_rewrite_tac[LET_THM, ignore_bind_def] >> BETA_TAC >>
  irule replay_bind_no_halt >> simp[assert_def, return_def, fail_def,
    replay_context_write_no_halt, AllCaseEqs()]
QED

Theorem replay_set_return_data_no_halt[local]:
  !s t. set_return_data rd s <> (INR NONE,t)
Proof
  pure_rewrite_tac[set_return_data_def] >> irule replay_bind_no_halt >>
  conj_tac >- simp[replay_context_read_no_halt] >>
  gen_tac >> BETA_TAC >> pure_rewrite_tac[LET_THM] >> BETA_TAC >>
  simp[replay_context_write_no_halt]
QED

Theorem replay_get_return_data_no_halt[local]:
  !s t. get_return_data s <> (INR NONE,t)
Proof
  pure_rewrite_tac[get_return_data_def] >> irule replay_bind_no_halt >>
  simp[replay_context_read_no_halt, return_def]
QED

Theorem replay_get_output_to_no_halt[local]:
  !s t. get_output_to s <> (INR NONE,t)
Proof
  pure_rewrite_tac[get_output_to_def] >> irule replay_bind_no_halt >>
  simp[replay_context_read_no_halt, return_def]
QED

Theorem replay_inc_pc_no_halt[local]:
  !s t. inc_pc s <> (INR NONE,t)
Proof
  pure_rewrite_tac[inc_pc_def] >> irule replay_bind_no_halt >>
  simp[replay_context_read_no_halt, replay_context_write_no_halt]
QED

Theorem replay_push_stack_no_halt[local]:
  !s t. push_stack w s <> (INR NONE,t)
Proof
  simp[push_stack_def, get_current_context_def, set_current_context_def,
       bind_def, ignore_bind_def, return_def, fail_def, assert_def, AllCaseEqs()]
QED

Theorem replay_write_memory_no_halt[local]:
  !s t. write_memory offset bytes s <> (INR NONE,t)
Proof
  simp[write_memory_def, get_current_context_def, set_current_context_def,
       bind_def, return_def, fail_def, AllCaseEqs()]
QED

Theorem replay_pop_context_no_halt[local]:
  !s t. pop_context s <> (INR NONE,t)
Proof
  simp[pop_context_def, return_def, fail_def, AllCaseEqs()]
QED

Theorem replay_unuse_gas_no_halt[local]:
  !s t. unuse_gas n s <> (INR NONE,t)
Proof
  pure_rewrite_tac[unuse_gas_def] >> irule replay_bind_no_halt >>
  conj_tac >- simp[replay_context_read_no_halt] >>
  gen_tac >> BETA_TAC >> pure_rewrite_tac[ignore_bind_def] >>
  irule replay_bind_no_halt >>
  simp[assert_def, return_def, fail_def, replay_context_write_no_halt,
       LET_THM, AllCaseEqs()]
QED

Theorem replay_push_logs_no_halt[local]:
  !s t. push_logs ls s <> (INR NONE,t)
Proof
  pure_rewrite_tac[push_logs_def] >> irule replay_bind_no_halt >>
  simp[replay_context_read_no_halt, replay_context_write_no_halt]
QED

Theorem replay_update_gas_refund_no_halt[local]:
  !s t. update_gas_refund refunds s <> (INR NONE,t)
Proof
  PairCases_on `refunds` >> pure_rewrite_tac[update_gas_refund_def] >>
  irule replay_bind_no_halt >>
  simp[replay_context_read_no_halt, replay_context_write_no_halt]
QED

Theorem replay_set_rollback_no_halt[local]:
  !s t. set_rollback rb s <> (INR NONE,t)
Proof
  simp[set_rollback_def, return_def]
QED

Theorem replay_pop_and_incorporate_no_halt[local]:
  !s t. pop_and_incorporate_context success s <> (INR NONE,t)
Proof
  pure_rewrite_tac[pop_and_incorporate_context_def, LET_THM] >> BETA_TAC >>
  irule replay_bind_no_halt >> conj_tac
  >- simp[replay_get_gas_left_no_halt] >>
  gen_tac >> BETA_TAC >> irule replay_bind_no_halt >> conj_tac
  >- simp[replay_pop_context_no_halt] >>
  gen_tac >> BETA_TAC >> pure_rewrite_tac[ignore_bind_def] >>
  irule replay_bind_no_halt >> conj_tac
  >- simp[replay_unuse_gas_no_halt] >>
  gen_tac >> BETA_TAC >> Cases_on `success` >> pure_rewrite_tac[COND_CLAUSES]
  >- (irule replay_bind_no_halt >>
      simp[replay_push_logs_no_halt, replay_update_gas_refund_no_halt]) >>
  simp[replay_set_rollback_no_halt]
QED

Theorem replay_exception_caller_no_halt[local]:
  !s t. (do inc_pc;
        case outputTo of
        | Code address => if success then do set_return_data []; push_stack (w2w address) od
                          else do set_return_data output; push_stack (b2w F) od
        | Memory r => do set_return_data output; push_stack (b2w success);
                         write_memory r.offset (TAKE r.size output) od od) s <> (INR NONE,t)
Proof
  pure_rewrite_tac[ignore_bind_def] >> irule replay_bind_no_halt >> conj_tac
  >- simp[replay_inc_pc_no_halt] >>
  gen_tac >> BETA_TAC >> Cases_on `outputTo` >>
  pure_rewrite_tac[return_destination_case_def] >> BETA_TAC
  >- (irule replay_bind_no_halt >> conj_tac
      >- simp[replay_set_return_data_no_halt] >>
      gen_tac >> BETA_TAC >> irule replay_bind_no_halt >>
      simp[replay_push_stack_no_halt, replay_write_memory_no_halt]) >>
  Cases_on `success` >> pure_rewrite_tac[COND_CLAUSES] >>
  (irule replay_bind_no_halt >>
   simp[replay_set_return_data_no_halt, replay_push_stack_no_halt])
QED

Theorem replay_exception_finish_no_halt[local]:
  !s t. (do output <- get_return_data; outputTo <- get_output_to;
        pop_and_incorporate_context success; inc_pc;
        case outputTo of
        | Code address => if success then do set_return_data []; push_stack (w2w address) od
                          else do set_return_data output; push_stack (b2w F) od
        | Memory r => do set_return_data output; push_stack (b2w success);
                         write_memory r.offset (TAKE r.size output) od od) s <> (INR NONE,t)
Proof
  irule replay_bind_no_halt >> conj_tac
  >- simp[replay_get_return_data_no_halt] >>
  gen_tac >> BETA_TAC >> irule replay_bind_no_halt >> conj_tac
  >- simp[replay_get_output_to_no_halt] >>
  gen_tac >> BETA_TAC >> pure_rewrite_tac[ignore_bind_def] >>
  irule replay_bind_no_halt >> conj_tac
  >- simp[replay_pop_and_incorporate_no_halt] >>
  gen_tac >> BETA_TAC >> pure_rewrite_tac[GSYM ignore_bind_def] >>
  simp[replay_exception_caller_no_halt]
QED

Theorem replay_exception_prepare_length[local]:
  (if ~success /\ e <> SOME Reverted then
     do gasLeft <- get_gas_left; consume_gas gasLeft; set_return_data [] od
   else return ()) s = (r,s') ==>
  LENGTH s'.contexts = LENGTH s.contexts /\ r <> INR NONE
Proof
  Cases_on `~success /\ e <> SOME Reverted` >> asm_rewrite_tac[return_def]
  >- (pure_rewrite_tac[ignore_bind_def] >>
      Cases_on `get_gas_left s` >> Cases_on `q` >> simp[bind_def]
      >- (rename1 `get_gas_left s = (INL gas,smid)` >>
          Cases_on `consume_gas gas smid` >> Cases_on `q` >> simp[bind_def] >>
          metis_tac[get_gas_left_context_length, consume_gas_context_length,
            set_return_data_context_length, replay_consume_gas_no_halt,
            replay_set_return_data_no_halt]) >>
      strip_tac >> gvs[] >>
      drule get_gas_left_context_length >> strip_tac >> simp[] >>
      Cases_on `y` >> gvs[replay_get_gas_left_no_halt]) >>
  rw[]
QED

Theorem handle_exception_nested_no_halt:
  1 < LENGTH s.contexts ==> handle_exception e s <> (INR NONE,t)
Proof
  strip_tac >> pure_rewrite_tac[handle_exception_def, LET_THM] >> BETA_TAC >>
  qmatch_goalsub_abbrev_tac `ignore_bind prep _ s` >>
  `!r sp. prep s = (r,sp) ==>
      LENGTH sp.contexts = LENGTH s.contexts /\ r <> INR NONE` by
    (unabbrev_all_tac >> rpt strip_tac >>
     drule replay_exception_prepare_length >> simp[]) >>
  Cases_on `prep s` >>
  `LENGTH r.contexts = LENGTH s.contexts /\ q <> INR NONE` by metis_tac[] >>
  Cases_on `q` >>
  pure_rewrite_tac[ignore_bind_def] >> simp[Once bind_def]
  >- (rename1 `prep s = (INL x,sp)` >>
      `~(LENGTH sp.contexts <= 1)` by decide_tac >>
      simp[get_num_contexts_def, Once bind_def, return_def] >>
      pure_rewrite_tac[GSYM ignore_bind_def] >>
      qspec_then `sp` mp_tac
        (Q.INST [`success` |-> `(e:exception option) = NONE`] replay_exception_finish_no_halt) >>
      simp[]) >>
  gvs[]
QED

Theorem handle_step_nested_no_halt:
  1 < LENGTH s.contexts ==> handle_step e s <> (INR NONE,t)
Proof
  strip_tac >> pure_rewrite_tac[handle_step_def] >>
  Cases_on `vfm_abort e`
  >- (Cases_on `e` >> gvs[vfm_abort_def, reraise_def]) >>
  `?err u. handle_create e s = (INR err : unit + exception option,u)` by
    simp[handle_create_INR] >>
  simp[handle_def] >>
  irule handle_exception_nested_no_halt >>
  metis_tac[handle_create_preserves_length]
QED

Theorem depth_replay_frame_step[local]:
  depth_replay_rel depth d s t ==>
  (?r u v. step_with (handle_step_frame (SUC depth)) t = (r,v) /\
           step_with (handle_step_frame (SUC depth)) s = (r,u) /\
           step t = (r,v) /\ step s = (r,u) /\
           depth_replay_rel depth d u v /\ r <> INR NONE) \/
  (?e u v. step_with (handle_step_frame (SUC depth)) t = (INR e,v) /\
           step_with (handle_step_frame (SUC depth)) s = handle_create e u /\
           depth_replay_rel depth d u v /\
           LENGTH u.contexts = SUC depth /\ ~vfm_abort e /\
           step s = handle_step e u /\ step t = handle_exception e v)
Proof
  strip_tac >> Cases_on `step_inner s` >>
  drule_all depth_replay_step_inner_exact >> strip_tac >>
  simp[step_with_def, GSYM step_inner_def, step_eq_handle_step_inner, handle_def] >>
  Cases_on `q` >> simp[] >>
  rename1 `step_inner s = (INR e,u)` >>
  `LENGTH v.contexts = LENGTH u.contexts` by metis_tac[depth_replay_length] >>
  Cases_on `vfm_abort e` >-
    (Cases_on `e` >> fs[vfm_abort_def, handle_step_def, handle_step_frame_def, reraise_def]) >>
  simp[handle_step_frame_def, bind_def, get_num_contexts_def, return_def] >>
  Cases_on `LENGTH u.contexts = SUC depth` >> simp[] >-
    (drule_all (INST_TYPE [alpha |-> ``:unit``] handle_create_at_shadow_boundary) >>
     disch_then (qspec_then `e` assume_tac) >>
     disj2_tac >> qexistsl_tac [`e`,`u`,`v`] >>
     simp[handle_step_def, handle_def]) >>
  `SUC depth < LENGTH u.contexts` by
    (fs[depth_replay_rel_def] >> decide_tac) >>
  Cases_on `handle_step e u` >>
  `1 < LENGTH u.contexts` by decide_tac >>
  drule_all depth_replay_nested_handle_step_exact >> strip_tac >>
  `q <> INR NONE` by metis_tac[handle_step_nested_no_halt] >>
  gvs[handle_step_def] >> metis_tac[]
QED

Theorem depth_replay_frame_loop[local]:
  !p result.
    OWHILE (ISL o FST) (step_with (handle_step_frame (SUC depth)) o SND) p =
      SOME result ==>
    (~ISL (FST p) ==> p = result) /\
    !s t. p = (INL (),t) /\ depth_replay_rel depth d s t ==>
      (?e u v. result = (INR e,v) /\
        OWHILE (ISL o FST) (step_with (handle_step_frame (SUC depth)) o SND)
          (INL (),s) = SOME (INR e,u) /\ depth_replay_rel depth d u v /\ e <> NONE) \/
      (?e u v. result = (INR e,v) /\
        OWHILE (ISL o FST) (step_with (handle_step_frame (SUC depth)) o SND)
          (INL (),s) = SOME (handle_create e u) /\ depth_replay_rel depth d u v /\
        LENGTH u.contexts = SUC depth /\ ~vfm_abort e)
Proof
  ho_match_mp_tac OWHILE_IND >> conj_tac
  >- (rpt strip_tac >> gvs[]) >>
  rpt gen_tac >> strip_tac >> conj_tac >- (Cases_on `FST p` >> gvs[]) >>
  rpt gen_tac >> strip_tac >> gvs[] >>
  drule depth_replay_frame_step >> strip_tac
  >- (Cases_on `r` >> gvs[] >-
        (`OWHILE (ISL o FST) (step_with (handle_step_frame (SUC depth)) o SND)
             (INL (),s) =
           OWHILE (ISL o FST) (step_with (handle_step_frame (SUC depth)) o SND)
             (INL (),u)` by
           (CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [OWHILE_THM])) >> simp[]) >>
         first_x_assum drule >> strip_tac >> metis_tac[]) >>
      simp[Once OWHILE_THM] >>
      disj1_tac >> qexists_tac `u` >> simp[Once OWHILE_THM]) >>
  gvs[] >> simp[Once OWHILE_THM] >>
  disj2_tac >> qexists_tac `u` >>
  strip_assume_tac (Q.INST [`s` |-> `u`]
    (INST_TYPE [alpha |-> ``:unit``] handle_create_INR)) >>
  simp[Once OWHILE_THM] >> simp[Once OWHILE_THM]
QED

Theorem depth_replay_run_frame:
  depth_replay_rel depth d es shadow /\ LENGTH es.contexts = SUC depth /\
  run_frame shadow = SOME (INR e,ghost) ==>
  (?final. run_frame es = SOME (INR e,final) /\
           depth_replay_rel depth d final ghost /\ e <> NONE) \/
  (?mid. run_frame es = SOME (handle_create e mid) /\
         depth_replay_rel depth d mid ghost /\
         LENGTH mid.contexts = SUC depth /\ ~vfm_abort e)
Proof
  strip_tac >>
  `LENGTH shadow.contexts = SUC depth` by metis_tac[depth_replay_length] >>
  fs[run_frame_def] >> drule (cj 2 depth_replay_frame_loop) >>
  disch_then (qspecl_then [`d`,`es`,`shadow`] mp_tac) >> simp[] >> metis_tac[]
QED

Theorem shadow_depth_contexts_map[local]:
  (!c rb. f (c with msgParams updated_by
    (\mp. mp with outputTo := Memory <| offset := 0; size := 0 |>),rb) = f (c,rb)) ==>
  !cs. MAP f (shadow_depth_contexts depth cs) = MAP f cs
Proof
  strip_tac >> Induct >> simp[shadow_depth_contexts_def] >>
  Cases_on `h` >> Cases_on `depth = LENGTH cs` >> gvs[shadow_depth_contexts_def]
QED

Theorem shadow_depth_contexts_every[local]:
  (!c rb. P (c,rb) ==> P (c with msgParams updated_by
    (\mp. mp with outputTo := Memory <| offset := 0; size := 0 |>),rb)) ==>
  !cs. EVERY P cs ==> EVERY P (shadow_depth_contexts depth cs)
Proof
  strip_tac >> Induct >> simp[shadow_depth_contexts_def] >>
  Cases_on `h` >> Cases_on `depth = LENGTH cs` >> gvs[shadow_depth_contexts_def]
QED

Theorem shadow_depth_all_accounts[local]:
  all_accounts (shadow_depth depth es) = all_accounts es
Proof
  simp[all_accounts_def, shadow_depth_def] >> AP_TERM_TAC >>
  irule shadow_depth_contexts_map >> simp[]
QED

Theorem shadow_depth_stack_room[local]:
  stack_room_ok (shadow_depth depth es) = stack_room_ok es
Proof
  simp[stack_room_ok_def, shadow_depth_def, EVERY_MAP] >>
  Cases_on `es.contexts` >> simp[shadow_depth_contexts_def] >>
  PairCases_on `h` >> Cases_on `depth = LENGTH t` >>
  simp[shadow_depth_contexts_def] >>
  `MAP (\cr. LENGTH (FST cr).stack < stack_limit) (shadow_depth_contexts depth t) =
   MAP (\cr. LENGTH (FST cr).stack < stack_limit) t` by
    (irule shadow_depth_contexts_map >> simp[]) >>
  pop_assum (mp_tac o AP_TERM ``EVERY I``) >>
  simp[EVERY_MAP, combinTheory.o_DEF]
QED

Theorem shadow_depth_gas_stack[local]:
  gas_stack_ok (shadow_depth depth es) = gas_stack_ok es
Proof
  `MAP (\cr. (FST cr).gasUsed) (shadow_depth_contexts depth es.contexts) =
   MAP (\cr. (FST cr).gasUsed) es.contexts` by
    (irule shadow_depth_contexts_map >> simp[]) >>
  `MAP (\cr. (FST cr).msgParams.gasLimit - (FST cr).gasUsed)
     (shadow_depth_contexts depth es.contexts) =
   MAP (\cr. (FST cr).msgParams.gasLimit - (FST cr).gasUsed) es.contexts` by
    (irule shadow_depth_contexts_map >> simp[]) >>
  simp[gas_stack_ok_def, shadow_depth_def, shadow_depth_contexts_length,
       unused_gas_def, MAP_MAP_o, combinTheory.o_DEF, MAP_TAKE] >>
  eq_tac >> rpt strip_tac >> first_x_assum drule >>
  `EL (SUC i) (MAP (\cr. (FST cr).gasUsed) (shadow_depth_contexts depth es.contexts)) =
   EL (SUC i) (MAP (\cr. (FST cr).gasUsed) es.contexts)` by simp[] >>
  gvs[EL_MAP, shadow_depth_contexts_length, MAP_TAKE]
QED

Theorem shadow_depth_wf_state:
  !es. wf_state es ==> wf_state (shadow_depth depth es)
Proof
  simp_tac bool_ss[wf_state_def, shadow_depth_all_accounts,
    shadow_depth_stack_room, shadow_depth_gas_stack] >>
  gen_tac >> strip_tac >>
  gvs[outputTo_consistent_stack_def, shadow_depth_def,
      shadow_depth_contexts_nil, shadow_depth_contexts_length, EVERY_MAP] >>
  conj_tac
  >- (irule shadow_depth_contexts_every >> simp[wf_context_def]) >>
  irule shadow_depth_contexts_every >> simp[outputTo_consistent_ctx_def]
QED

Theorem shadow_depth_current_projection[local]:
  (!c. f (c with msgParams updated_by
    (\mp. mp with outputTo := Memory <| offset := 0; size := 0 |>)) = f c) ==>
  !cs. f (FST (HD (shadow_depth_contexts depth cs))) = f (FST (HD cs))
Proof
  strip_tac >> Cases >> simp[shadow_depth_contexts_def] >>
  PairCases_on `h` >> Cases_on `depth = LENGTH t` >> simp[shadow_depth_contexts_def]
QED

Theorem shadow_depth_head_observers[local]:
  next_opcode (FST (HD (shadow_depth depth es).contexts)) = next_opcode (FST (HD es.contexts)) /\
  observable_call (FST (HD (shadow_depth depth es).contexts)) = observable_call (FST (HD es.contexts)) /\
  (FST (HD (shadow_depth depth es).contexts)).stack = (FST (HD es.contexts)).stack /\
  (FST (HD (shadow_depth depth es).contexts)).logs = (FST (HD es.contexts)).logs
Proof
  simp[shadow_depth_def] >> rpt conj_tac >>
  irule shadow_depth_current_projection >> simp[next_opcode_def, observable_call_def]
QED

Theorem shadow_depth_request_of[local]:
  request_of (shadow_depth depth es) = request_of es
Proof
  Cases_on `es.contexts` >> simp[shadow_depth_def, shadow_depth_contexts_def, request_of_def] >>
  PairCases_on `h` >> Cases_on `depth = LENGTH t` >>
  simp[shadow_depth_def, shadow_depth_contexts_def, request_of_def, next_opcode_def]
QED

Theorem shadow_depth_outcome_of[local]:
  outcome_of kind (shadow_depth depth es) n m = outcome_of kind es n m
Proof
  Cases_on `es.contexts` >> simp[shadow_depth_def, shadow_depth_contexts_def, outcome_of_def] >>
  PairCases_on `h` >> Cases_on `depth = LENGTH t` >>
  simp[shadow_depth_def, shadow_depth_contexts_def, outcome_of_def]
QED

Theorem shadow_depth_context_count[local]:
  LENGTH (shadow_depth depth es).contexts = LENGTH es.contexts
Proof
  simp[shadow_depth_def, shadow_depth_contexts_length]
QED

Theorem shadow_depth_observe[local]:
  observe d (shadow_depth depth es) ((INL ():unit + vfmExecution$exception option),shadow_depth depth es') obs =
  observe d es ((INL ():unit + vfmExecution$exception option),es') obs
Proof
  simp[observe_def, shadow_depth_head_observers, shadow_depth_request_of,
       shadow_depth_outcome_of] >>
  simp[shadow_depth_def, shadow_depth_contexts_length]
QED

Theorem frame_obs_tr_terminal_at_depth[local]:
  d <= LENGTH s.contexts /\ (ISR r \/ LENGTH t.contexts < d) ==>
  frame_obs_tr d obs s (r,t) = obs
Proof
  strip_tac >> once_rewrite_tac[frame_obs_tr_def] >>
  Cases_on `r` >> gvs[observe_def] >>
  rpt (IF_CASES_TAC >> simp[]) >> decide_tac
QED

Theorem factory_boundary_stops_step[local]:
  LENGTH u.contexts = SUC depth /\ u.contexts <> [] /\
  ~vfm_abort e ==>
  (ISR (FST (handle_step e u)) \/
   LENGTH (SND (handle_step e u)).contexts < SUC depth) /\
  (ISR (FST (handle_exception e u : unit execution_result)) \/
   LENGTH (SND (handle_exception e u)).contexts < SUC depth)
Proof
  strip_tac >>
  `?err pre. handle_create e u = (INR err : unit + vfmExecution$exception option,pre)` by
    simp[handle_create_INR] >>
  `LENGTH pre.contexts = SUC depth` by metis_tac[handle_create_preserves_length] >>
  `pre.contexts <> []` by (strip_tac >> gvs[]) >>
  simp[handle_step_def, handle_def] >>
  Cases_on `(handle_exception err pre : unit execution_result)` >>
  Cases_on `(handle_exception e u : unit execution_result)` >>
  Cases_on `q` >> Cases_on `q'` >> simp[] >>
  metis_tac[handle_exception_inl_pops, arithmeticTheory.ADD1, prim_recTheory.LESS_SUC_REFL]
QED

Theorem shadow_depth_frame_obs_tr[local]:
  !n obs t r t'.
    !s depth dest. n = SUC depth /\ depth_replay_rel depth dest s t /\
      (r,t') = step t ==>
      frame_obs_tr n obs t (r,t') = frame_obs_tr n obs s (step s)
Proof
  recInduct frame_obs_tr_ind >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >> gvs[] >>
  drule depth_replay_frame_step >> strip_tac
  >- (gvs[] >> Cases_on `r` >> gvs[]
      >- (fs[depth_replay_rel_def] >>
          rpt (qpat_x_assum `shadow_depth _ _ = _` (SUBST_ALL_TAC o SYM)) >>
          once_rewrite_tac[frame_obs_tr_def] >>
          simp[shadow_depth_observe, shadow_depth_context_count] >>
          qpat_x_assum `_ ==> !s. _` mp_tac >>
          simp[shadow_depth_context_count, shadow_depth_observe] >>
          disch_then (qspec_then `u` mp_tac) >> simp[]) >>
      once_rewrite_tac[frame_obs_tr_def] >> simp[observe_def]) >>
  rename1 `step real = handle_step e u` >>
  rename1 `step shadow = handle_exception e v` >>
  `SUC depth <= LENGTH real.contexts /\ SUC depth <= LENGTH shadow.contexts /\
   u.contexts <> [] /\ v.contexts <> [] /\ LENGTH v.contexts = SUC depth` by
    (imp_res_tac depth_replay_length >> fs[depth_replay_rel_def] >>
     Cases_on `u.contexts` >> Cases_on `v.contexts` >> gvs[]) >>
  `ISR (FST (handle_step e u)) \/
   LENGTH (SND (handle_step e u)).contexts < SUC depth` by
    (irule (cj 1 factory_boundary_stops_step) >> simp[]) >>
  `ISR (FST (handle_exception e v : unit execution_result)) \/
   LENGTH (SND (handle_exception e v)).contexts < SUC depth` by
    (irule (cj 2 factory_boundary_stops_step) >> simp[]) >>
  Cases_on `handle_step e u` >> Cases_on `(handle_exception e v : unit execution_result)` >>
  gvs[] >> metis_tac[frame_obs_tr_terminal_at_depth]
QED

Theorem shadow_depth_frame_obs:
  LENGTH es.contexts = SUC depth ==>
  frame_obs (shadow_depth depth es) = frame_obs es
Proof
  strip_tac >> simp[frame_obs_def, shadow_depth_context_count] >>
  Cases_on `step (shadow_depth depth es)` >>
  irule shadow_depth_frame_obs_tr >>
  simp[depth_replay_rel_def]
QED

Definition shadow_head_def:
  shadow_head es = shadow_depth (LENGTH (TL es.contexts)) es
End

Theorem shadow_head_contexts:
  es.contexts = (ctxt,rb)::rest ==>
  (shadow_head es).contexts =
    (ctxt with msgParams updated_by
      (\p. p with outputTo := Memory <|offset := 0; size := 0|>),rb)::rest
Proof
  simp[shadow_head_def, shadow_depth_def, shadow_depth_contexts_def]
QED

Theorem shadow_head_wf_state:
  wf_state es ==> wf_state (shadow_head es)
Proof
  simp[shadow_head_def, shadow_depth_wf_state]
QED

Theorem shadow_head_frame_obs:
  es.contexts <> [] ==> frame_obs (shadow_head es) = frame_obs es
Proof
  Cases_on `es.contexts` >> simp[shadow_head_def, shadow_depth_frame_obs]
QED

Theorem shadow_head_add_frame_gas:
  shadow_head (add_frame_gas g es) = add_frame_gas g (shadow_head es)
Proof
  Cases_on `es.contexts` >> simp[shadow_head_def, shadow_depth_def, add_frame_gas_def,
    shadow_depth_contexts_def] >> PairCases_on `h` >>
  simp[shadow_depth_contexts_def, vfmContextTheory.execution_state_component_equality,
       vfmContextTheory.context_component_equality, combinTheory.o_DEF,
       vfmContextTheory.message_parameters_component_equality]
QED

Theorem run_frame_settlement_bounds[local]:
  wf_state es /\ run_frame es = SOME (INR e,pre) /\ ~vfm_abort e /\
  pre.contexts = (ctxt,rb)::(parent,prb)::rest ==>
  ctxt.gasUsed <= ctxt.msgParams.gasLimit /\
  ctxt.msgParams.gasLimit - ctxt.gasUsed <= parent.gasUsed /\
  LENGTH parent.stack < stack_limit
Proof
  strip_tac >> drule_all run_frame_end >> strip_tac >>
  `raw.contexts <> []` by (fs[wf_state_def] >> strip_tac >> gvs[]) >>
  `EVERY (wf_context o FST) raw.contexts` by
    (mp_tac decreases_gas_cred_step_inner >> simp[decreases_gas_cred_def] >>
     disch_then (qspec_then `s` mp_tac) >> gvs[wf_state_def]) >>
  drule_all step_inner_preserves_stack_room_gas_ok >> strip_tac >>
  drule_all handle_create_preserves_wf_contexts >>
  drule_all handle_create_preserves_stack_room_ok >>
  drule_all handle_create_preserves_gas_stack_ok >>
  simp[wf_context_def, stack_room_ok_def, gas_stack_ok_def, unused_gas_def] >>
  rpt strip_tac >> first_x_assum (qspec_then `0` mp_tac) >> simp[]
QED

Theorem depth_replay_at_frame_end[local]:
  depth_replay_rel depth (Code a) mid ghost /\ LENGTH mid.contexts = SUC depth /\
  ghost.contexts = (ctxt,rb)::rest ==>
  ?pre. mid.contexts = (pre,rb)::rest /\
        pre.msgParams.outputTo = Code a /\
        pre.gasUsed = ctxt.gasUsed /\ pre.msgParams.gasLimit = ctxt.msgParams.gasLimit /\
        pre.returnData = ctxt.returnData /\ pre.logs = ctxt.logs /\
        mid.txParams = ghost.txParams
Proof
  strip_tac >> Cases_on `mid.contexts` >> gvs[depth_replay_rel_def] >>
  PairCases_on `h` >>
  gvs[shadow_depth_def, shadow_depth_contexts_def, depth_output_to_def,
      context_at_depth_def]
QED

Theorem factory_shadow_halt_mid:
  es.contexts = (entry,rb)::parent_entry::entry_rest /\
  entry.msgParams.outputTo = Code a /\
  depth = LENGTH (parent_entry::entry_rest) /\
  wf_state es /\
  frame_outcome (shadow_depth depth es) r sg NONE out lgs ==>
  ?mid ctxt parent prb rest ghost.
    run_frame es = SOME (handle_create NONE mid) /\
    run_frame (shadow_depth depth es) = SOME (INR NONE,ghost) /\
    depth_replay_rel depth (Code a) mid ghost /\
    mid.contexts = (ctxt,rb)::(parent,prb)::rest /\
    mid.txParams = es.txParams /\
    MAP FST ((parent,prb)::rest) = MAP FST (parent_entry::entry_rest) /\
    FRONT ((parent,prb)::rest) = FRONT (parent_entry::entry_rest) /\
    ctxt.msgParams.outputTo = Code a /\ ctxt.logs = entry.logs ++ lgs /\
    ctxt.returnData = out /\
    ctxt.gasUsed <= ctxt.msgParams.gasLimit /\
    ctxt.msgParams.gasLimit - ctxt.gasUsed <= parent.gasUsed /\
    LENGTH parent.stack < stack_limit
Proof
  strip_tac >>
  qabbrev_tac `sh = shadow_depth depth es` >>
  `sh.contexts = (entry with msgParams updated_by
      (\mp. mp with outputTo := Memory <|offset := 0; size := 0|>),rb)::
      parent_entry::entry_rest /\ sh.txParams = es.txParams` by
    simp[Abbr`sh`, shadow_depth_def, shadow_depth_contexts_def] >>
  `depth_replay_rel depth (Code a) es sh /\ LENGTH es.contexts = SUC depth` by
    simp[depth_replay_rel_def, depth_output_to_def, context_at_depth_def, Abbr`sh`] >>
  fs[frame_outcome_def] >>
  rename1 `run_frame sh = SOME (INR NONE,ghost)` >>
  rename1 `ghost.contexts = (ret,rb)::parents` >>
  `parents <> []` by (Cases_on `parents` >> gvs[]) >>
  Cases_on `parents` >> gvs[] >> PairCases_on `h` >>
  `LENGTH es.contexts = SUC (SUC (LENGTH entry_rest))` by simp[] >>
  drule_all depth_replay_run_frame >> strip_tac >- fs[] >>
  drule_all depth_replay_at_frame_end >> strip_tac >>
  `wf_state sh` by simp[Abbr`sh`, shadow_depth_wf_state] >>
  `~vfm_abort NONE` by simp[vfm_abort_def] >>
  drule_all run_frame_settlement_bounds >> strip_tac >>
  `ghost.txParams = sh.txParams` by
    (mp_tac (Q.SPEC `ghost` (REWRITE_RULE
       [vfmTxParamsTheory.preserves_txParams_def]
       (Q.INST [`e` |-> `NONE`]
          vfmTxParamsTheory.preserves_txParams_handle_exception))) >> simp[]) >>
  qexistsl_tac [`mid`,`pre`,`h1`,`t`] >> gvs[]
QED

Theorem depth_replay_frame_rtc[local]:
  depth_replay_rel depth d es shadow ==>
  !v. RTC (\a b. LENGTH a.contexts >= SUC depth /\
                 step_with (handle_step_frame (SUC depth)) a = (INL (),b))
          shadow v ==>
  ?u. RTC (\a b. LENGTH a.contexts >= SUC depth /\
                 step_with (handle_step_frame (SUC depth)) a = (INL (),b))
          es u /\ depth_replay_rel depth d u v
Proof
  strip_tac >> ho_match_mp_tac relationTheory.RTC_ALT_RIGHT_INDUCT >>
  conj_tac >- (qexists_tac `es` >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  rename1 `step_with (handle_step_frame (SUC depth)) src = (INL (),dst)` >>
  rename1 `depth_replay_rel depth d real src` >>
  `SUC depth <= LENGTH real.contexts` by
    (qpat_assum `depth_replay_rel depth d real src`
       (mp_tac o MATCH_MP depth_replay_length) >> decide_tac) >>
  qpat_assum `depth_replay_rel depth d real src`
    (mp_tac o MATCH_MP depth_replay_frame_step) >>
  strip_tac >> gvs[] >>
  rename1 `step_with (handle_step_frame (SUC depth)) real = (INL (),next)` >>
  qexists_tac `next` >> simp[] >>
  irule (cj 2 relationTheory.RTC_RULES_RIGHT1) >>
  qexists_tac `real` >> simp[]
QED

Theorem shadow_head_frame_inst_at:
  es.contexts <> [] /\ frame_inst_at (shadow_head es) ghost op ==>
  ?s. frame_inst_at es s op
Proof
  strip_tac >>
  qabbrev_tac `depth = LENGTH (TL es.contexts)` >>
  `LENGTH es.contexts = SUC depth` by
    (Cases_on `es.contexts` >> gvs[Abbr `depth`]) >>
  `depth_replay_rel depth (depth_output_to depth es) es (shadow_head es)` by
    (simp[depth_replay_rel_def] >>
     simp_tac bool_ss[shadow_head_def, Abbr `depth`]) >>
  `LENGTH (shadow_head es).contexts = SUC depth` by
    metis_tac[depth_replay_length] >>
  fs[frame_inst_at_def] >>
  drule_all depth_replay_frame_rtc >> strip_tac >>
  `LENGTH u.contexts = SUC depth` by metis_tac[depth_replay_length] >>
  `shadow_head u = ghost` by
    (Cases_on `u.contexts` >> gvs[depth_replay_rel_def, shadow_head_def]) >>
  Cases_on `u.contexts` >- fs[] >> PairCases_on `h` >>
  rename1 `u.contexts = (ct, r)::rs` >>
  qpat_assum `u.contexts = _` (mp_tac o MATCH_MP shadow_head_contexts) >>
  simp[] >> strip_tac >>
  qexists_tac `u` >> simp[frame_inst_at_def] >>
  gvs[]
QED

Theorem depth_zero_handle_exception[local]:
  LENGTH s.contexts = 1 ==>
  ?err v. handle_exception e s = (INR err : unit + exception option,v) /\
          (err = NONE ==> e = NONE /\ v = s)
Proof
  strip_tac >> Cases_on `s.contexts` >> gvs[] >> PairCases_on `h` >>
  Cases_on `e = NONE` >> Cases_on `e = SOME Reverted` >> gvs[] >>
  simp[handle_exception_def, get_gas_left_def, consume_gas_def,
       get_current_context_def, set_current_context_def, get_num_contexts_def,
       set_return_data_def, bind_def, ignore_bind_def, return_def, reraise_def,
       assert_def, fail_def] >>
  IF_CASES_TAC >>
  simp[bind_def, set_current_context_def, get_current_context_def,
       get_num_contexts_def, return_def, reraise_def, fail_def]
QED

Theorem depth_zero_shadow_step[local]:
  depth_replay_rel 0 d s t ==>
  (?u v. step t = (INL (),v) /\
         step_with (handle_step_frame 1) t = (INL (),v) /\
         depth_replay_rel 0 d u v) \/
  (?e v. step t = (INR e,v) /\
         (e = NONE ==> step_with (handle_step_frame 1) t = (INR NONE,v)))
Proof
  strip_tac >> drule depth_replay_frame_step >> simp[] >> strip_tac
  >- (Cases_on `r` >> gvs[] >> metis_tac[]) >>
  `LENGTH v.contexts = 1` by metis_tac[depth_replay_length] >>
  drule depth_zero_handle_exception >> disch_then (qspec_then `e` strip_assume_tac) >>
  disj2_tac >> metis_tac[]
QED

(* The handler stays indexed at one even during calls pushed above the
   bottom frame. Only a successful terminal step needs to agree. *)
Theorem depth_zero_shadow_loop[local]:
  !p result.
    OWHILE (ISL o FST) (step o SND) p = SOME result ==>
    (~ISL (FST p) ==> p = result) /\
    !s t ghost. p = (INL (),t) /\ result = (INR NONE,ghost) /\
      depth_replay_rel 0 d s t ==>
      OWHILE (ISL o FST) (step_with (handle_step_frame 1) o SND)
        (INL (),t) = SOME (INR NONE,ghost)
Proof
  ho_match_mp_tac OWHILE_IND >> conj_tac
  >- (rpt strip_tac >> gvs[]) >>
  rpt gen_tac >> strip_tac >> conj_tac >- (Cases_on `FST p` >> gvs[]) >>
  rpt gen_tac >> strip_tac >> gvs[] >>
  drule depth_zero_shadow_step >> strip_tac
  >- (gvs[] >> first_x_assum drule >> strip_tac >> simp[Once OWHILE_THM]) >>
  gvs[] >> simp[Once OWHILE_THM] >> simp[Once OWHILE_THM]
QED

Theorem depth_zero_shadow_run_frame[local]:
  depth_replay_rel 0 d s t /\ LENGTH t.contexts = 1 /\
  run t = SOME (INR NONE,ghost) ==>
  run_frame t = SOME (INR NONE,ghost)
Proof
  simp[run_frame_def, run_def] >> strip_tac >>
  drule (cj 2 depth_zero_shadow_loop) >> simp[] >> metis_tac[]
QED

Theorem deploy_shadow_halt_single_boundary[local]:
  es.contexts = [(entry,rb)] /\
  entry.msgParams.outputTo = Code a /\
  run_call (shadow_head es) = SOME (r,sg) /\
  frame_outcome (shadow_head es) r sg NONE out lgs ==>
  ?mid ctxt mrb.
    run_frame es = SOME (handle_create NONE mid) /\
    mid.contexts = [(ctxt,mrb)] /\ mid.txParams = es.txParams /\
    mid.rollback = sg.rollback /\ ctxt.msgParams.outputTo = Code a /\
    ctxt.returnData = out /\ ctxt.logs = entry.logs ++ lgs
Proof
  strip_tac >> qabbrev_tac `sh = shadow_head es` >>
  `sh.contexts = [(entry with msgParams updated_by
      (\mp. mp with outputTo := Memory <|offset := 0; size := 0|>),rb)] /\
   sh.txParams = es.txParams` by
    simp[Abbr `sh`, shadow_head_def, shadow_depth_def, shadow_depth_contexts_def] >>
  `depth_replay_rel 0 (Code a) es sh` by
    simp[Abbr `sh`, shadow_head_def, depth_replay_rel_def,
         depth_output_to_def, context_at_depth_def] >>
  `LENGTH sh.contexts = 1 /\ LENGTH es.contexts = SUC 0` by simp[] >>
  drule_all frame_outcome_single_frame_run >> strip_tac >>
  drule_all depth_zero_shadow_run_frame >> strip_tac >>
  drule_all depth_replay_run_frame >> strip_tac >- fs[] >>
  fs[frame_outcome_def] >>
  drule_all (SIMP_RULE (srw_ss()) []
    (Q.INST [`depth` |-> `0`] depth_replay_at_frame_end)) >> strip_tac >>
  `mid.rollback = sg.rollback` by
    (fs[depth_replay_rel_def, shadow_depth_def] >>
     qpat_x_assum `_ = sg` (SUBST1_TAC o SYM) >> simp[]) >>
  qexistsl_tac [`mid`,`pre`] >> simp[]
QED

Theorem shadow_head_nested_success_rollback[local]:
  es.contexts = (entry,rb)::parent::rest /\
  frame_outcome (shadow_head es) r sg NONE out lgs /\
  run_frame (shadow_head es) = SOME (INR NONE,ghost) ==>
  sg.rollback = ghost.rollback
Proof
  strip_tac >> drule shadow_head_contexts >> strip_tac >>
  fs[frame_outcome_def] >>
  rename1 `ghost.contexts = (ret,rb)::parents` >>
  Cases_on `parents` >> gvs[] >>
  drule_all handle_exception_pop_success_memory_effect >> simp[]
QED

Theorem deploy_shadow_halt:
  wf_state es /\ es.contexts = (entry,rb)::rest /\
  entry.msgParams.outputTo = Code a /\
  run_call (shadow_head es) = SOME (r,sg) /\
  frame_outcome (shadow_head es) r sg NONE out lgs /\
  (case out of [] => T | h::_ => h <> n2w 0xef) ==>
  ?r' es'. run_call es = SOME (r',es') /\
    (creation_resource_starved es r' es' \/
     frame_outcome es r' es' NONE out lgs /\
     es'.rollback.accounts =
       update_account a (lookup_account a sg.rollback.accounts with code := out)
         sg.rollback.accounts /\
     es'.rollback.tStorage = sg.rollback.tStorage /\
     es'.rollback.toDelete = sg.rollback.toDelete)
Proof
  strip_tac >> Cases_on `rest`
  >- (drule_all deploy_shadow_halt_single_boundary >> strip_tac >>
      drule_all (SIMP_RULE (srw_ss()) []
        (Q.INST [`rest` |-> `[]`, `parents` |-> `[]`]
            deploy_created_frame_outcome)) >> simp[]) >>
  rename1 `es.contexts = (entry,rb)::parent_entry::entry_rest` >>
  `shadow_head es = shadow_depth (LENGTH (parent_entry::entry_rest)) es` by
    simp[shadow_head_def] >>
  `frame_outcome (shadow_depth (LENGTH (parent_entry::entry_rest)) es)
     r sg NONE out lgs` by metis_tac[] >>
  drule_all (PURE_REWRITE_RULE [REFL_CLAUSE, AND_CLAUSES]
    (Q.INST [`depth` |-> `LENGTH (parent_entry::entry_rest)`]
       factory_shadow_halt_mid)) >> strip_tac >>
  `run_frame (shadow_head es) = SOME (INR NONE,ghost)` by metis_tac[] >>
  `sg.rollback = ghost.rollback` by metis_tac[shadow_head_nested_success_rollback] >>
  `mid.rollback = sg.rollback` by
    (fs[depth_replay_rel_def, shadow_depth_def] >>
     qpat_x_assum `_ = ghost` (SUBST1_TAC o SYM) >> simp[]) >>
  rename1 `mid.contexts = (ctxt,rb)::(parent,prb)::older` >>
  `!p b t. (parent,prb)::older = (p,b)::t ==>
     ctxt.gasUsed <= ctxt.msgParams.gasLimit /\
     ctxt.msgParams.gasLimit - ctxt.gasUsed <= p.gasUsed /\
     LENGTH p.stack < stack_limit` by (rpt strip_tac >> gvs[]) >>
  drule_all (PURE_REWRITE_RULE [REFL_CLAUSE, AND_CLAUSES]
    (Q.INST [`mrb` |-> `rb`] deploy_created_frame_outcome)) >> simp[]
QED

Theorem depth_replay_singleton_settlement[local]:
  depth_replay_rel 0 d u v /\ LENGTH u.contexts = 1 ==>
  ?e' u' v'. handle_exception e u = (INR e',u') /\
             handle_exception e v = (INR e',v') /\
             depth_replay_rel 0 d u' v' /\ (e = NONE ==> e' = NONE)
Proof
  strip_tac >>
  `?ctxt rb. u.contexts = [(ctxt,rb)]` by
    (Cases_on `u.contexts` >> gvs[LENGTH_EQ_NUM_compute] >>
     PairCases_on `h` >> simp[]) >>
  gvs[depth_replay_rel_def, depth_output_to_def, context_at_depth_def,
      shadow_depth_def, shadow_depth_contexts_def] >>
  Cases_on `e <> NONE /\ e <> SOME Reverted` >>
  gvs[handle_exception_def, get_gas_left_def, consume_gas_def, assert_def,
      get_current_context_def, set_current_context_def, set_return_data_def,
      get_num_contexts_def, bind_def, ignore_bind_def, return_def, reraise_def,
      fail_def, shadow_depth_contexts_def, context_at_depth_def] >>
  Cases_on `ctxt.msgParams.gasLimit - ctxt.gasUsed + ctxt.gasUsed <=
            ctxt.msgParams.gasLimit` >>
  gvs[] >>
  simp[shadow_depth_contexts_def, context_at_depth_def,
       context_component_equality, execution_state_component_equality]
QED

Theorem depth_replay_singleton_run_loop[local]:
  !p result. OWHILE (ISL o FST) (step o SND) p = SOME result ==>
    (~ISL (FST p) ==> p = result) /\
    !s t exc ghost. p = (INL (),t) /\ depth_replay_rel 0 d s t /\
      result = (INR (SOME exc),ghost) ==>
      ?final. run s = SOME (INR (SOME exc),final) /\
              depth_replay_rel 0 d final ghost
Proof
  ho_match_mp_tac OWHILE_IND >> conj_tac
  >- (rpt strip_tac >> gvs[]) >>
  rpt gen_tac >> strip_tac >> conj_tac >- (Cases_on `FST p` >> gvs[]) >>
  rpt gen_tac >> strip_tac >> gvs[] >>
  drule depth_replay_frame_step >> strip_tac
  >- (Cases_on `r` >> gvs[]
      >- (first_x_assum drule >> strip_tac >>
          qexists_tac `final` >> metis_tac[run_step_inl]) >>
      qexists_tac `u` >> simp[] >> irule run_step_inr >> simp[]) >>
  `?e' u' v'. handle_exception e u = (INR e',u') /\
              handle_exception e v = (INR e',v') /\
              depth_replay_rel 0 d u' v' /\ (e = NONE ==> e' = NONE)` by
    (irule depth_replay_singleton_settlement >> simp[]) >>
  gvs[] >>
  `e <> NONE` by metis_tac[] >>
  `u.contexts <> []` by (strip_tac >> gvs[]) >>
  `handle_step e u = (INR (SOME exc),u')` by
    simp[handle_step_def, handle_create_reraises_when_some, handle_def, reraise_def] >>
  qexists_tac `u'` >> metis_tac[run_step_inr]
QED

Theorem depth_replay_singleton_run_exception[local]:
  depth_replay_rel 0 d s t /\ run t = SOME (INR (SOME exc),ghost) ==>
  ?final. run s = SOME (INR (SOME exc),final) /\
          depth_replay_rel 0 d final ghost
Proof
  strip_tac >> fs[run_def] >>
  drule (cj 2 depth_replay_singleton_run_loop) >>
  disch_then (qspecl_then [`d`,`s`,`t`,`exc`,`ghost`] mp_tac) >>
  simp[GSYM run_def]
QED

Theorem depth_replay_exception_run_frame[local]:
  wf_state es /\ depth_replay_rel depth d es shadow /\
  LENGTH es.contexts = SUC depth /\
  run_frame shadow = SOME (INR (SOME exc),ghost) /\ ~vfm_abort (SOME exc) ==>
  ?mid. run_frame es = SOME (INR (SOME exc),mid) /\
        depth_replay_rel depth d mid ghost /\ LENGTH mid.contexts = SUC depth
Proof
  strip_tac >> drule_all depth_replay_run_frame >> strip_tac
  >- (qexists_tac `final` >> simp[] >>
      drule_all run_frame_length >> simp[]) >>
  `mid.contexts <> []` by (strip_tac >> gvs[]) >>
  fs[handle_create_reraises_when_some, reraise_def] >> metis_tac[]
QED

Theorem deploy_shadow_nested_exception_mid[local]:
  wf_state es /\ es.contexts = (entry,rb)::parent_entry::entry_rest /\
  entry.msgParams.outputTo = Code a /\
  frame_outcome (shadow_head es) r sg (SOME exc) out lgs ==>
  r = INL () /\ ~vfm_abort (SOME exc) /\
  ?mid ctxt parent prb tail.
    run_frame es = SOME (INR (SOME exc),mid) /\
    mid.contexts = (ctxt,rb)::(parent,prb)::tail /\
    mid.txParams = es.txParams /\
    MAP FST ((parent,prb)::tail) = MAP FST (parent_entry::entry_rest) /\
    FRONT ((parent,prb)::tail) = FRONT (parent_entry::entry_rest) /\
    ctxt.msgParams.outputTo = Code a /\
    out = (if exc = Reverted then ctxt.returnData else []) /\
    ctxt.gasUsed <= ctxt.msgParams.gasLimit /\
    ctxt.msgParams.gasLimit - ctxt.gasUsed <= parent.gasUsed /\
    LENGTH parent.stack < stack_limit
Proof
  strip_tac >> qabbrev_tac `depth = LENGTH (parent_entry::entry_rest)` >>
  qabbrev_tac `sh = shadow_head es` >>
  `sh.contexts = (entry with msgParams updated_by
      (\mp. mp with outputTo := Memory <|offset := 0; size := 0|>),rb)::
      parent_entry::entry_rest /\ sh.txParams = es.txParams` by
    simp[Abbr`sh`, shadow_head_def, shadow_depth_def, shadow_depth_contexts_def] >>
  `depth_replay_rel depth (Code a) es sh /\ LENGTH es.contexts = SUC depth` by
    simp[depth_replay_rel_def, depth_output_to_def, context_at_depth_def,
         Abbr`depth`, Abbr`sh`, shadow_head_def] >>
  fs[frame_outcome_def] >>
  rename1 `run_frame sh = SOME (INR (SOME exc),ghost)` >>
  rename1 `ghost.contexts = (ret,rb)::parents` >>
  drule_all depth_replay_exception_run_frame >> strip_tac >>
  drule_all depth_replay_at_frame_end >> strip_tac >>
  `ghost.txParams = sh.txParams` by
    metis_tac[REWRITE_RULE [vfmTxParamsTheory.preserves_txParams_def]
                           vfmTxParamsTheory.preserves_txParams_handle_exception] >>
  Cases_on `parents` >> gvs[] >> PairCases_on `h` >> gvs[] >>
  drule_all run_frame_settlement_bounds >> gvs[vfmConstantsTheory.stack_limit_def]
QED

Theorem deploy_shadow_exception:
  wf_state es /\ es.contexts = (entry,rb)::rest /\
  entry.msgParams.outputTo = Code a /\
  run_call (shadow_head es) = SOME (r,sg) /\
  frame_outcome (shadow_head es) r sg (SOME exc) out lgs ==>
  ?es'. run_call es = SOME (r,es') /\
        frame_outcome es r es' (SOME exc) out lgs
Proof
  strip_tac >> Cases_on `rest`
  >- (qabbrev_tac `sh = shadow_head es` >>
      `depth_replay_rel 0 (Code a) es sh` by
        simp[depth_replay_rel_def, depth_output_to_def, context_at_depth_def,
             Abbr`sh`, shadow_head_def] >>
      `sh.contexts = [(entry with msgParams updated_by
          (\mp. mp with outputTo := Memory <|offset := 0; size := 0|>),rb)] /\
       sh.txParams = es.txParams` by
        simp[Abbr`sh`, shadow_head_def, shadow_depth_def, shadow_depth_contexts_def] >>
      `run_call sh = run sh` by (irule run_call_eq_run_single_context >> simp[]) >>
      `run_call es = run es` by (irule run_call_eq_run_single_context >> simp[]) >>
      fs[frame_outcome_def] >>
      drule_all depth_replay_singleton_run_exception >> strip_tac >>
      `LENGTH final.contexts = SUC 0` by
        (qpat_assum `depth_replay_rel 0 (Code a) final sg`
           (mp_tac o MATCH_MP depth_replay_length) >> simp[]) >>
      drule_all depth_replay_at_frame_end >> strip_tac >>
      qexists_tac `final` >> simp[frame_outcome_def]) >>
  drule_all deploy_shadow_nested_exception_mid >> strip_tac >>
  drule_all handle_exception_code_failure >>
  disch_then (qspec_then `exc` strip_assume_tac) >>
  drule_all run_frame_call >> strip_tac >>
  qexists_tac `final` >> simp[frame_outcome_def]
QED
