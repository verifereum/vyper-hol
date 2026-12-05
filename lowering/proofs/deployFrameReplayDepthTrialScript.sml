Theory deployFrameReplayDepthTrial
Ancestors
  vfmExecution vfmExecutionProp vfmContext vfmState callTrace frameOutcome
  e2eDeployFrame evmStepSim list rich_list pair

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

(* The pinned root definition, kept here to check depth zero without an import. *)
Definition baseline_shadow_contexts_def:
  baseline_shadow_contexts [] = [] /\
  baseline_shadow_contexts ((ctxt, rb)::rest) =
    if rest = [] then
      [(ctxt with msgParams updated_by
          (\mp. mp with outputTo := Memory <| offset := 0; size := 0 |>), rb)]
    else (ctxt, rb)::baseline_shadow_contexts rest
End

Theorem shadow_depth_contexts_zero:
  !cs. shadow_depth_contexts 0 cs = baseline_shadow_contexts cs
Proof
  Induct >> simp[shadow_depth_contexts_def, baseline_shadow_contexts_def] >>
  Cases_on `h` >>
  Cases_on `cs = []` >>
  gvs[shadow_depth_contexts_def, baseline_shadow_contexts_def, LENGTH_NIL]
QED

Theorem context_at_depth_zero:
  !cs. context_at_depth 0 cs = LAST cs
Proof
  Induct >> simp[context_at_depth_def] >>
  Cases_on `cs = []` >>
  gvs[context_at_depth_def, LAST_DEF, LENGTH_NON_NIL]
QED

Theorem shadow_depth_zero:
  shadow_depth 0 s = s with contexts := baseline_shadow_contexts s.contexts
Proof
  simp[shadow_depth_def, shadow_depth_contexts_zero]
QED

Theorem depth_output_to_zero:
  depth_output_to 0 s = (FST (LAST s.contexts)).msgParams.outputTo
Proof
  simp[depth_output_to_def, context_at_depth_zero]
QED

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

Theorem depth_replay_rel_zero:
  depth_replay_rel 0 d s t <=>
    s.contexts <> [] /\
    (FST (LAST s.contexts)).msgParams.outputTo = d /\
    (s with contexts := baseline_shadow_contexts s.contexts) = t
Proof
  simp[depth_replay_rel_def, depth_output_to_zero, shadow_depth_zero,
       LENGTH_NON_NIL]
QED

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

Theorem root_step_body_fetch_factor[local]:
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
  pure_rewrite_tac[root_step_body_fetch_factor] >>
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

Theorem depth_replay_bind_through[local]:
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
