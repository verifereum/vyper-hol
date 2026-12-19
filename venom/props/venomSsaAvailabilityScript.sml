Theory venomSsaAvailability
Ancestors
  venomWf venomWfProps venomInst venomExecProofs list

Theorem ssa_output_unavailable_at_definition:
  wf_function fn /\ ssa_form fn /\ MEM bb fn.fn_blocks /\
  MEM inst bb.bb_instructions /\ MEM v inst.inst_outputs ==>
  ~def_available_at fn bb (SOME inst) v
Proof
  strip_tac >> spose_not_then assume_tac >>
  fs[def_available_at_def] >>
  `def_inst = inst` by metis_tac[ssa_form_output_unique] >>
  `def_bb = bb` by metis_tac[wf_function_instruction_block] >> gvs[] >>
  `i = j` by
    (irule inst_ids_el_eq >> qexistsl [`bb`,`fn`] >>
     gvs[wf_function_def] >> decide_tac) >> decide_tac
QED
