Theory createFrontierGuardCallerCheck
Ancestors
  requestCutFrontierGuards createHaltDefs unitMemInv contextCodegenRel
  staticAbortDefs o1PassContract decodeAbortDefs venomState list

val goal = snd (dest_imp (concl request_cut_frontier_guards_reloc));

val retained_guard_result = ``
  ((decode_read_at fn7 inst8 u \/ decode_read_at fn9 inst9 s9 \/
    source_memory_reads_disjoint cpl inst9 s9) /\
   context_source_memory_writes_disjoint cpl inst9 s9) \/
  (?pad. ~in_static_abort_prefix fn9 s9 /\
    create_halt_exempt (lowered_mem_fact eom C9) fn9
      (s9 with <|vs_gas_readings := s9.vs_gas_readings ++ pad;
                 vs_outcomes := TAKE (k - LENGTH s9.vs_requests) s9.vs_outcomes|>))``;

val frontier_guard_pad = snd (dest_disj retained_guard_result);

Theorem frontier_guard_stage9_decode_case:
  ^retained_guard_result /\
  ~decode_read_at fn7 inst8 u /\ ~source_memory_reads_disjoint cpl inst9 s9 ==>
  ^goal \/ ^frontier_guard_pad
Proof
  strip_tac >>
  Cases_on `decode_read_at fn9 inst9 s9` >> metis_tac[]
QED
