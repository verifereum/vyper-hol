Theory callRawVariant
Ancestors
  e2eDefs e2eEntry vyperLoweringCorrect o1PassContract
  lowerDloadDefs stackPlanGen vyperCompiler venomState venomLayout
  vyperTypeContractSoundness words arithmetic list rich_list

Theorem raw_variant_outcomes:
  raw_variant fmp si so ==> si.vs_outcomes = so.vs_outcomes
Proof
  simp[raw_variant_def, gas_variant_def, venom_state_component_equality]
QED

Theorem raw_variant_call_ctx:
  raw_variant fmp si so ==> si.vs_call_ctx = so.vs_call_ctx
Proof
  simp[raw_variant_def, gas_variant_def, venom_state_component_equality]
QED

Theorem raw_variant_initial_venom_state_rel:
  raw_variant fmp si so /\ initial_venom_state_rel tops am tx so ==>
  initial_venom_state_rel tops am tx si
Proof
  simp[raw_variant_def, gas_variant_def, venom_state_component_equality,
       initial_venom_state_rel_def, venom_env_rel_def] >>
  rpt strip_tac >> gvs[]
QED

Theorem raw_fmp_choice:
  !tops rpolicy unit out cp prog prog' es fmp.
    lower_vyper_runtime_unit tops rpolicy = SOME unit /\
    generate_context_plan out.po_unit.cu_context = SOME cp /\
    fmp = (n2w (MAX cp.cp_initial_fmp
                  (unit_alloca_budget unit.cu_context +
                   32 * ctx_dload_count unit.cu_context)) : bytes32) ==>
    w2n (opt_entry_state prog prog' cp es).vs_initial_fmp <= w2n fmp /\
    w2n fmp < 2 ** 254 /\
    unit_alloca_budget unit.cu_context +
      32 * ctx_dload_count unit.cu_context <= w2n fmp
Proof
  rpt gen_tac >> strip_tac >>
  rename1 `generate_context_plan _ = SOME cplan` >>
  drule lower_vyper_runtime_unit_context_entry >> strip_tac >>
  drule lowering_context_ok_static_headroom >> strip_tac >>
  `cplan.cp_initial_fmp < 2 ** 254` by
    (fs[generate_context_plan_def] >>
     drule generate_context_plan_with_headroom >> simp[]) >>
  `unit_alloca_budget unit.cu_context +
   32 * ctx_dload_count unit.cu_context < 2 ** 254` by
    fs[ctx_dload_count_def, FILTER_FLAT, LENGTH_FLAT, MAP_MAP_o,
       combinTheory.o_DEF] >>
  `MAX cplan.cp_initial_fmp
     (unit_alloca_budget unit.cu_context +
      32 * ctx_dload_count unit.cu_context) < dimword (:256)` by
    (fs[MAX_DEF, dimword_def, dimindex_256] >> decide_tac) >>
  gvs[opt_entry_state_def, entry_venom_state_def, w2n_n2w, MAX_DEF] >>
  decide_tac
QED

Theorem raw_variant_opt_entry_calldata_bound_own:
  !tops bc am tx prog prog' cp es fmp vs.
    call_state_rel tops bc am tx es /\
    raw_variant fmp vs (opt_entry_state_own prog prog' cp es) ==>
    LENGTH vs.vs_call_ctx.cc_calldata < 2 ** 64
Proof
  rpt strip_tac >>
  drule raw_variant_call_ctx >> strip_tac >>
  gvs[opt_entry_state_own_def, entry_venom_state_def,
      call_state_rel_def, frame_fresh_def, frame_tx_rel_def, world_rel_def,
      evm_state_ok_def, vfmCalldataBoundTheory.calldata_bounded_def] >>
  metis_tac[vfmBufferTheory.LENGTH_buffer_to_list]
QED

Theorem raw_fmp_choice_own:
  !tops rpolicy unit out cp prog prog' es fmp.
    lower_vyper_runtime_unit tops rpolicy = SOME unit /\
    generate_context_plan out.po_unit.cu_context = SOME cp /\
    fmp = (n2w (MAX cp.cp_initial_fmp
                  (unit_alloca_budget unit.cu_context +
                   32 * ctx_dload_count unit.cu_context)) : bytes32) ==>
    w2n (opt_entry_state_own prog prog' cp es).vs_initial_fmp <= w2n fmp /\
    w2n fmp < 2 ** 254 /\
    unit_alloca_budget unit.cu_context +
      32 * ctx_dload_count unit.cu_context <= w2n fmp
Proof
  rpt gen_tac >> strip_tac >>
  rename1 `generate_context_plan _ = SOME cplan` >>
  qspecl_then [`tops`, `rpolicy`, `unit`, `out`, `cplan`, `prog`, `prog'`, `es`, `fmp`]
    mp_tac raw_fmp_choice >>
  simp[opt_entry_state_own_def, opt_entry_state_def, entry_venom_state_def]
QED

Theorem generated_context_raw_fmp:
  generate_context_plan C = SOME cplan /\
  s.vs_initial_fmp = n2w cplan.cp_initial_fmp /\
  budget < 2 ** 254 ==>
  ?fmp. fmp_variant_room (SOME fmp) C s /\
        w2n fmp < 2 ** 254 /\ budget <= w2n fmp
Proof
  rpt strip_tac >>
  `max_live_eom C = SOME cplan.cp_max_static_eom /\
    initial_fmp_value cplan.cp_initial_fmp cplan.cp_max_static_eom < 2 ** 254` by
    (qpat_x_assum `generate_context_plan C = SOME cplan` mp_tac >>
     simp[generate_context_plan_def, generate_context_plan_with_def, AllCaseEqs()] >>
     strip_tac >> gvs[finish_context_plan_def]) >>
  `cplan.cp_initial_fmp <= initial_fmp_value cplan.cp_initial_fmp cplan.cp_max_static_eom /\
   cplan.cp_max_static_eom <= initial_fmp_value cplan.cp_initial_fmp cplan.cp_max_static_eom` by
    (simp[initial_fmp_value_def] >>
     mp_tac (Q.INST [`n` |-> `MAX cplan.cp_max_static_eom cplan.cp_initial_fmp`] ceil32_ge) >>
     simp[MAX_DEF] >> decide_tac) >>
  qabbrev_tac `seed = initial_fmp_value cplan.cp_initial_fmp cplan.cp_max_static_eom` >>
  `MAX seed budget < 2 ** 254` by simp[MAX_DEF] >>
  `cplan.cp_initial_fmp < dimword (:256) /\ MAX seed budget < dimword (:256)` by
    (fs[dimword_def, dimindex_256, MAX_DEF] >> decide_tac) >>
  qexists_tac `n2w (MAX seed budget)` >>
  simp[fmp_variant_room_def, w2n_n2w, LESS_MOD] >> fs[MAX_DEF] >> decide_tac
QED

Theorem raw_fmp_choice_own_room:
  lower_vyper_runtime_unit tops rpolicy = SOME unit /\
  generate_context_plan out.po_unit.cu_context = SOME cplan ==>
  ?fmp. fmp_variant_room (SOME fmp) out.po_unit.cu_context
           (opt_entry_state_own prog prog' cplan es) /\
        w2n fmp < 2 ** 254 /\
        unit_alloca_budget unit.cu_context +
          32 * ctx_dload_count unit.cu_context <= w2n fmp
Proof
  strip_tac >> irule generated_context_raw_fmp >> conj_tac
  >- (drule lower_vyper_runtime_unit_context_entry >> strip_tac >>
      drule lowering_context_ok_static_headroom >>
      simp[ctx_dload_count_def, FILTER_FLAT, LENGTH_FLAT, MAP_MAP_o, combinTheory.o_DEF]) >>
  qexists_tac `cplan` >> simp[opt_entry_state_own_def, entry_venom_state_def]
QED
