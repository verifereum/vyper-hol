Theory e2eWitnessTrace
Ancestors
  callTrace callTraceEntryProvenance callTraceRootMetadata frameGas
  vfmExecutionProp rich_list

(* A trace entry must originate at a call or create opcode at the entry
   frame's depth, where the code and parsed opcode map are preserved. *)
Theorem call_trace_empty_without_call_opcodes:
  wf_state es /\
  (FST (HD es.contexts)).msgParams.code = code /\
  EVERY (\pc. ~MEM (FLOOKUP (parse_code 0 FEMPTY code) pc)
    [SOME Call; SOME StaticCall; SOME DelegateCall; SOME Create; SOME Create2])
    (COUNT_LIST (LENGTH code)) ==>
  call_trace es = [] /\ !g. call_trace (add_frame_gas g es) = []
Proof
  simp[listTheory.EVERY_MEM, MEM_COUNT_LIST] >> strip_tac >>
  `!s. wf_state s /\ (FST (HD s.contexts)).msgParams.code = code ==>
       call_trace s = []` by (
    rpt strip_tac >>
    Cases_on `call_trace s` >> simp[] >>
    rename1 `call_trace s = entry :: _` >>
    PairCases_on `entry` >>
    rename1 `call_trace s = (rq, oc) :: _` >>
    `MEM (rq, oc) (call_trace s)` by simp[] >>
    drule_all call_trace_entry_origin >> strip_tac >>
    rename1 `run_call_reaches s reached` >>
    `(FST (HD reached.contexts)).msgParams = (FST (HD s.contexts)).msgParams`
      by (irule run_call_reaches_root_msgParams >> asm_rewrite_tac[]) >>
    `(FST (HD s.contexts)).msgParams.parsed = parse_code 0 FEMPTY code`
      by (Cases_on `s.contexts` >> gvs[wf_state_def, wf_context_def]) >>
    qpat_x_assum `observable_call _` mp_tac >>
    simp[observable_call_def, next_opcode_def] >>
    IF_CASES_TAC >> simp[] >>
    qpat_x_assum `!pc. pc < LENGTH code ==> _`
      (qspec_then `(FST (HD reached.contexts)).pc` mp_tac) >>
    fs[arithmeticTheory.NOT_LE] >> metis_tac[]) >>
  conj_tac >- (first_x_assum irule >> simp[]) >>
  gen_tac >> first_x_assum irule >>
  simp[add_frame_gas_wf_state] >>
  Cases_on `es.contexts` >- fs[wf_state_def] >>
  PairCases_on `h` >> gvs[add_frame_gas_def]
QED
