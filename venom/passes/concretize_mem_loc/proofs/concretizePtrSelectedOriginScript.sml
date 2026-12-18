Theory concretizePtrSelectedOrigin
Ancestors concretizePtrRuntimeGeneration concretizePtrActivationSupport
  concretizePtrClosure pointerClosure concretizePtrFrameOrigins concretizePtrBPOrigins
  concretizePtrRuntimeOrigins concretizeAnalysisScanCoverage
  ptrDiscipline pointerConfinedDefs venomWf venomInst list pred_set finite_map words

(* Well-formed outputs are needed: frame roots use MEM outputs, whereas BP
   allocation roots use inst_output (the singleton output selector). *)
Theorem ptr_selected_origin:
  EVERY inst_wf (fn_insts fn) /\
  ptr_site_supported (pointer_derived_vars fn (ptr_frame_site_roots dyn fn A PG site)) G site /\
  FLOOKUP G v = SOME site ==>
  (?aid. FLOOKUP A aid = SOME site /\
    v IN pointer_derived_vars fn (ptr_bp_alloc_roots fn aid)) \/
  (?i idx r. MEM i (fn_insts fn) /\ i.inst_opcode = PARAM /\
    i.inst_operands = [Lit idx] /\ MEM r i.inst_outputs /\
    w2n idx < LENGTH PG /\ EL (w2n idx) PG = SOME site /\
    v IN pointer_derived_vars fn {r}) \/
  (?i r. MEM i (fn_insts fn) /\ i.inst_opcode = DALLOCA /\
    MEM r i.inst_outputs /\ dyn <= FST site /\
    v IN pointer_derived_vars fn {r})
Proof
  strip_tac >>
  `v IN pointer_derived_vars fn (ptr_frame_site_roots dyn fn A PG site)` by
    fs[ptr_site_supported_def] >>
  `?r. r IN ptr_frame_site_roots dyn fn A PG site /\
       v IN pointer_derived_vars fn {r}` by
    metis_tac[ptr_derived_root_witness, ptr_frame_site_roots_finite] >>
  qpat_x_assum `r IN ptr_frame_site_roots _ _ _ _ _` mp_tac >>
  simp[ptr_frame_site_roots_def] >>
  disch_then (qx_choose_then `i` strip_assume_tac)
  >- (disj1_tac >> qexists `i.inst_id` >> simp[] >>
      `inst_wf i` by fs[EVERY_MEM] >>
      `inst_output i = SOME r` by
        (gvs[inst_wf_def] >> Cases_on `i.inst_outputs` >>
         gvs[inst_output_def] >> Cases_on `t` >> gvs[]) >>
      `pointer_derived_vars fn {r} SUBSET
        pointer_derived_vars fn (ptr_bp_alloc_roots fn i.inst_id)` by
        (irule ptr_derived_mono >> simp[ptr_bp_alloc_roots_finite] >>
         simp[SUBSET_DEF, ptr_bp_alloc_roots_def] >> qexists `i` >> simp[]) >>
      fs[SUBSET_DEF]) >>
  disj2_tac >> metis_tac[]
QED
