Theory midAc49Suffix
Ancestors
  midAc49LiveEmission midAc49ListEvents
  acMergeCursorDefs acMergeSimulationProofs acMergeRuntimeProofs acMergeStepProofs
  acChainProofs assertCombinerDefs acBlockSimulationProofs
  stateEquiv stateEquivProps venomExecSemantics venomState venomInst
  analysisSimDefs venomWf runInstsProps gasEvents list rich_list arithmetic

Theorem ac_changed_emission_silent:
  ac_merge_emission_form dfg X i pin pout out /\ out <> [i] ==>
  i.inst_opcode = ASSERT /\
  EVERY (\j. ~is_terminator j.inst_opcode /\ j.inst_opcode <> GAS /\ j.inst_opcode <> INVOKE) out
Proof
  rw[ac_merge_emission_form_def] >> gvs[] >>
  Cases_on `more` >> gvs[is_terminator_def]
QED

Theorem gas_events_silent_list:
  !xs s.
    EVERY (\i. i.inst_opcode <> GAS /\ i.inst_opcode <> INVOKE) xs ==>
    gas_events_block fuel C owner (bb with bb_instructions := xs)
      (s with vs_inst_idx := 0) = []
Proof
  Induct >> simp[gas_events_block_no_instructions] >>
  rpt strip_tac >> simp[gas_events_block_cons,gas_events_step_def] >>
  Cases_on `step_inst fuel C h s` >> simp[] >>
  Cases_on `is_terminator h.inst_opcode` >> simp[]
QED

Theorem ac_assert_normal:
  i.inst_opcode = ASSERT /\ (!s'. step_inst fuel C i s <> OK s') ==>
  (!s'. step_inst fuel C i s <> Halt s') /\ (!v s'. step_inst fuel C i s <> IntRet v s')
Proof
  simp[step_inst_non_invoke,step_inst_base_def] >>
  BasicProvers.every_case_tac >> simp[]
QED

Theorem ac_merge_suffix_event_prefix:
  wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\ ir_supply_covers_fn supply fn /\
  xs = DROP offset bb.bb_instructions /\
  EVERY (\i. i.inst_opcode <> PHI) xs /\
  X = ac_fresh_vars supply fn /\ dfg = dfg_build_function fn /\
  ac_merge_cursor_laws xs dfg cs X su0 shape pending /\
  (!i s t. MEM i xs /\ state_equiv X s t ==>
    ?extra. gas_events_step fuel D owner i t = gas_events_step fuel C owner i s ++ extra /\
    (case step_inst fuel C i s of
       OK u => extra = [] /\ ?v. step_inst fuel D i t = OK v /\ state_equiv X u v
     | Halt u => extra = [] /\ ?v. step_inst fuel D i t = Halt v /\ execution_equiv X u v
     | IntRet a u => extra = [] /\ ?v. step_inst fuel D i t = IntRet a v /\ execution_equiv X u v
     | _ => T)) ==>
  !rest n mp su s t.
    rest = DROP n xs /\ n <= LENGTH xs /\
    ac_merge_live X (ac_merge_runtime fn bb offset) shape pending n mp su s t ==>
    ?extra.
      gas_events_block fuel D owner (bb with bb_instructions := FST (ac_merge_insts cs mp su rest))
        (t with vs_inst_idx := 0) =
      gas_events_block fuel C owner (bb with bb_instructions := rest)
        (s with vs_inst_idx := 0) ++ extra /\
      (case run_insts fuel C rest s of
         OK u => extra = [] /\ ?v. run_insts fuel D (FST (ac_merge_insts cs mp su rest)) t = OK v /\
           ac_merge_runtime fn bb offset (LENGTH xs) u /\ state_equiv X u v
       | Halt u => extra = [] /\ ?v. run_insts fuel D (FST (ac_merge_insts cs mp su rest)) t = Halt v /\ execution_equiv X u v
       | IntRet a u => extra = [] /\ ?v. run_insts fuel D (FST (ac_merge_insts cs mp su rest)) t = IntRet a v /\ execution_equiv X u v
       | _ => T)
Proof
  strip_tac >> Induct
  >- (rpt strip_tac >> `n = LENGTH xs` by (gvs[DROP_EQ_NIL,LENGTH_DROP] >> decide_tac) >>
      gvs[ac_merge_insts_def,run_insts_def,gas_events_block_no_instructions,ac_merge_live_def]) >>
  rpt strip_tac >>
  `n < LENGTH xs` by (qpat_x_assum `h::rest = DROP n xs` (mp_tac o AP_TERM ``LENGTH:instruction list -> num``) >> simp[LENGTH_DROP]) >>
  `EL n xs = h /\ DROP (SUC n) xs = rest` by gvs[DROP_CONS_EL] >>
  `MEM h xs` by metis_tac[EL_MEM] >>
  Cases_on `ac_merge_inst cs mp su h` >>
  rename1 `ac_merge_inst cs mp su h = (mp',pair)` >>
  Cases_on `pair` >>
  rename1 `ac_merge_inst cs mp su h = (mp',out,su')` >>
  `FST (ac_merge_insts cs mp su (h::rest)) = out ++ FST (ac_merge_insts cs mp' su' rest)` by
    (simp[Once ac_merge_insts_def] >> Cases_on `ac_merge_insts cs mp' su' rest` >> simp[]) >>
  `state_equiv X s t` by fs[ac_merge_live_def] >>
  `ac_merge_emission_form dfg X h (pending n mp su) (pending (SUC n) mp' su') out` by
    (fs[ac_merge_live_def,ac_merge_cursor_laws_def] >> metis_tac[]) >>
  qpat_x_assum `!i s t. MEM i xs /\ _ ==> _` (qspecl_then [`h`,`s`,`t`] mp_tac) >> impl_tac >- metis_tac[] >> strip_tac >>
  Cases_on `step_inst fuel C h s`
  >- suspend "ok"
  >- suspend "halt"
  >- suspend "abort"
  >- suspend "intret"
  >> suspend "error"
QED

Resume ac_merge_suffix_event_prefix[ok]:
  rename1 `step_inst fuel C h s = OK u` >>
  `?v. run_insts fuel D out t = OK v /\
    ac_merge_live X (ac_merge_runtime fn bb offset) shape pending (SUC n) mp' su' u v` by
    (mp_tac (Q.INST [`b` |-> `bb`, `C'` |-> `D`, `s'` |-> `u`] ac_live_successful_emission) >>
     gvs[] >> metis_tac[]) >>
  `SUC n <= LENGTH xs` by decide_tac >>
  qpat_x_assum `!n mp su s t. _ ==> _` (qspecl_then [`SUC n`,`mp'`,`su'`,`u`,`v`] mp_tac) >>
  impl_tac >- metis_tac[] >> strip_tac >>
  qpat_x_assum `h::rest = DROP n xs` kall_tac >>
  qpat_x_assum `EL n xs = h` kall_tac >>
  qpat_x_assum `DROP (SUC n) xs = rest` kall_tac >>
  Cases_on `out = [h]`
  >- suspend "ok_unchanged" >>
  suspend "ok_changed"
QED

Resume ac_merge_suffix_event_prefix[ok_unchanged]:
  gvs[run_insts_def] >>
  simp[run_insts_def,gas_events_block_cons] >>
  Cases_on `step_inst fuel D h t` >> gvs[] >>
  Cases_on `is_terminator h.inst_opcode` >> gvs[] >>
  Cases_on `run_insts fuel C rest u` >> gvs[]
QED

Resume ac_merge_suffix_event_prefix[ok_changed]:
  drule_all ac_changed_emission_silent >> strip_tac >>
  `EVERY (\j. ~is_terminator j.inst_opcode) out /\
    EVERY (\j. j.inst_opcode <> GAS /\ j.inst_opcode <> INVOKE) out` by fs[EVERY_MEM] >>
  mp_tac (Q.INST [`C` |-> `D`] (Q.SPECL
    [`out`,`FST (ac_merge_insts cs mp' su' rest)`,`t`,`v`] gas_events_block_append_ok)) >>
  simp[gas_events_silent_list] >> strip_tac >>
  simp[run_insts_def,run_insts_append,gas_events_block_cons,gas_events_step_def,is_terminator_def] >>
  Cases_on `run_insts fuel C rest u` >> gvs[]
QED

Resume ac_merge_suffix_event_prefix[halt]:
  qpat_x_assum `h::rest = DROP n xs` kall_tac >>
  qpat_x_assum `EL n xs = h` kall_tac >>
  qpat_x_assum `DROP (SUC n) xs = rest` kall_tac >>
  Cases_on `out = [h]`
  >- gvs[run_insts_def,gas_events_block_cons] >>
  drule_all ac_changed_emission_silent >> strip_tac >>
  `!u. step_inst fuel C h s <> OK u` by simp[] >>
  metis_tac[ac_assert_normal]
QED

Resume ac_merge_suffix_event_prefix[abort]:
  qpat_x_assum `h::rest = DROP n xs` kall_tac >>
  qpat_x_assum `EL n xs = h` kall_tac >>
  qpat_x_assum `DROP (SUC n) xs = rest` kall_tac >>
  Cases_on `out = [h]`
  >- (gvs[run_insts_def,gas_events_block_cons] >>
      Cases_on `step_inst fuel D h t` >> gvs[] >> metis_tac[APPEND_ASSOC]) >>
  drule_all ac_changed_emission_silent >> strip_tac >>
  simp[run_insts_def,gas_events_block_cons,gas_events_step_def]
QED

Resume ac_merge_suffix_event_prefix[intret]:
  qpat_x_assum `h::rest = DROP n xs` kall_tac >>
  qpat_x_assum `EL n xs = h` kall_tac >>
  qpat_x_assum `DROP (SUC n) xs = rest` kall_tac >>
  Cases_on `out = [h]`
  >- gvs[run_insts_def,gas_events_block_cons] >>
  drule_all ac_changed_emission_silent >> strip_tac >>
  `!u. step_inst fuel C h s <> OK u` by simp[] >>
  metis_tac[ac_assert_normal]
QED

Resume ac_merge_suffix_event_prefix[error]:
  qpat_x_assum `h::rest = DROP n xs` kall_tac >>
  qpat_x_assum `EL n xs = h` kall_tac >>
  qpat_x_assum `DROP (SUC n) xs = rest` kall_tac >>
  Cases_on `out = [h]`
  >- (gvs[run_insts_def,gas_events_block_cons] >>
      Cases_on `step_inst fuel D h t` >> gvs[] >> metis_tac[APPEND_ASSOC]) >>
  drule_all ac_changed_emission_silent >> strip_tac >>
  simp[run_insts_def,gas_events_block_cons,gas_events_step_def]
QED

Finalise ac_merge_suffix_event_prefix
