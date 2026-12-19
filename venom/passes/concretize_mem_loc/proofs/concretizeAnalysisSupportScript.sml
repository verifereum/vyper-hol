Theory concretizeAnalysisSupport
Ancestors concretizeAnalysisRoots concretizeAnalysisBoundary pointerClosure
  ptrDiscipline pointerConfinedDefs basePtrDefs basePtrProofs
  concretizeMemLocDefs cfgNormBase execEquivParamBase fmpRestoreCheck
  list pred_set finite_map venomInst

Definition bp_supported_def:
  bp_supported pv r <=> !v. bp_get_ptrs r v <> [] ==> v IN pv
End

Theorem bp_supported_outside:
  bp_supported pv r /\ v NOTIN pv ==> bp_get_ptrs r v = []
Proof
  metis_tac[bp_supported_def]
QED

Theorem bp_supported_update:
  bp_supported pv r /\ (ps <> [] ==> out IN pv) ==>
  bp_supported pv (r |+ (out, ps))
Proof
  rw[bp_supported_def, bp_get_ptrs_update] >> metis_tac[]
QED

Theorem bp_supported_join[local]:
  bp_supported pv r /\ (ps <> [] ==> out IN pv) ==>
  bp_supported pv (SND (bp_add_possible_ptrs r out ps))
Proof
  strip_tac >> simp[bp_add_possible_ptrs_def] >>
  rpt IF_CASES_TAC >> simp[] >> irule bp_supported_update >> simp[]
QED

Theorem bp_supported_inst:
  bp_supported pv r /\ MEM inst (fn_insts fn) /\
  (MEM inst.inst_opcode [ALLOCA; DALLOCA; BUMP] ==>
     !v. bp_inst_output inst = SOME v ==> v IN pv) /\
  (!i u v. MEM i (fn_insts fn) /\
     is_pointer_preserving_op i.inst_opcode /\
     MEM (Var u) i.inst_operands /\ u IN pv /\
     MEM v i.inst_outputs ==> v IN pv) ==>
  bp_supported pv (SND (bp_handle_inst r inst))
Proof
  strip_tac >>
  Cases_on `bp_inst_output inst`
  >- simp[bp_handle_inst_def] >>
  rename1 `bp_inst_output inst = SOME out` >>
  `MEM out inst.inst_outputs` by metis_tac[bp_inst_output_member] >>
  `!u. MEM (Var u) inst.inst_operands /\ bp_get_ptrs r u <> [] /\
       is_pointer_preserving_op inst.inst_opcode ==> out IN pv` by
    metis_tac[bp_supported_def] >>
  simp[bp_handle_inst_def] >> irule bp_supported_join >> simp[] >>
  Cases_on `inst.inst_opcode` >> gvs[is_pointer_preserving_op_def]
  >~ [`phi_pairs _`] >- (
    simp[FLAT_EQ_NIL, EVERY_MAP, EVERY_MEM] >>
    rpt strip_tac >> PairCases_on `x` >> gvs[] >>
    metis_tac[phi_pairs_mem_var]) >>
  Cases_on `inst.inst_operands` >> simp[] >>
  rename1 `inst.inst_operands = a::args` >>
  Cases_on `a` >> Cases_on `args` >> fs[list_case_def] >>
  BasicProvers.EVERY_CASE_TAC >> gvs[] >> metis_tac[]
QED

Theorem bp_supported_fn_inst:
  pre_fmp_syntax_ok fn /\
  bp_supported (fn_pv P fn) r /\ MEM inst (fn_insts fn) ==>
  bp_supported (fn_pv P fn) (SND (bp_handle_inst r inst))
Proof
  strip_tac >>
  `inst.inst_opcode <> BUMP` by
    (qpat_x_assum `pre_fmp_syntax_ok _` mp_tac >>
     simp[pre_fmp_syntax_ok_def, EVERY_MEM] >>
     disch_then (qspec_then `inst` mp_tac) >>
     CCONTR_TAC >> gvs[pre_fmp_opcode_def]) >>
  irule bp_supported_inst >> simp[] >>
  conj_tac
  >- (simp[fn_pv_def] >> rpt strip_tac >>
      `v IN ptr_roots P fn` by
        (gvs[bp_inst_output_def, ptr_roots_def, alloca_roots_def] >> metis_tac[]) >>
      metis_tac[pointer_derived_vars_roots, ptr_roots_finite, SUBSET_DEF]) >>
  qexists `fn` >> simp[fn_pv_def] >>
  metis_tac[pointer_derived_vars_closed, ptr_roots_finite]
QED

Theorem bp_supported_block:
  (!r i. bp_supported pv r /\ MEM i (fn_insts fn) ==>
    bp_supported pv (SND (bp_handle_inst r i))) ==>
  !insts r. bp_supported pv r /\
    EVERY (\i. MEM i (fn_insts fn)) insts ==>
    bp_supported pv (SND (bp_process_block r insts))
Proof
  strip_tac >> Induct >> simp[bp_process_block_def] >> rpt strip_tac >>
  `bp_supported pv (SND (bp_handle_inst r h))` by metis_tac[] >>
  first_x_assum drule >>
  Cases_on `bp_handle_inst r h` >> simp[] >>
  pairarg_tac >> simp[]
QED

Theorem bp_supported_pass_aux:
  (!r i. bp_supported pv r /\ MEM i (fn_insts fn) ==>
    bp_supported pv (SND (bp_handle_inst r i))) ==>
  !order r. bp_supported pv r ==>
    bp_supported pv (SND (bp_one_pass_aux fn r order))
Proof
  strip_tac >> Induct >> simp[bp_one_pass_aux_def] >> rpt strip_tac >>
  Cases_on `FIND (\bb. bb.bb_label = h) fn.fn_blocks`
  >- (simp[] >> first_x_assum irule >> simp[]) >>
  rename1 `_ = SOME bb` >>
  `MEM bb fn.fn_blocks` by metis_tac[execEquivParamBaseTheory.FIND_MEM] >>
  `EVERY (\i. MEM i (fn_insts fn)) bb.bb_instructions` by
    (simp[EVERY_MEM] >> metis_tac[allocaRemapSSATheory.mem_fn_insts_intro]) >>
  `bp_supported pv (SND (bp_process_block r bb.bb_instructions))` by
    (irule bp_supported_block >> metis_tac[]) >>
  Cases_on `bp_process_block r bb.bb_instructions` >> gvs[] >>
  pairarg_tac >> simp[] >> first_x_assum drule >> simp[]
QED

Theorem bp_supported_fuel:
  (!r i. bp_supported pv r /\ MEM i (fn_insts fn) ==>
    bp_supported pv (SND (bp_handle_inst r i))) ==>
  !n r. bp_supported pv r ==>
    bp_supported pv (bp_iterate_fuel n fn order r)
Proof
  strip_tac >> Induct >> simp[bp_iterate_fuel_def] >> rpt strip_tac >>
  `bp_supported pv (SND (bp_one_pass fn order r))` by
    (simp[bp_one_pass_def] >> irule bp_supported_pass_aux >> metis_tac[]) >>
  Cases_on `bp_one_pass fn order r` >> gvs[] >>
  Cases_on `q` >> simp[]
QED

Theorem bp_supported_fn_block:
  !insts r. pre_fmp_syntax_ok fn /\ bp_supported (fn_pv P fn) r /\
    EVERY (\i. MEM i (fn_insts fn)) insts ==>
    bp_supported (fn_pv P fn) (SND (bp_process_block r insts))
Proof
  rpt strip_tac >> irule bp_supported_block >> metis_tac[bp_supported_fn_inst]
QED

Theorem bp_supported_fn_pass_aux:
  !order r. pre_fmp_syntax_ok fn /\ bp_supported (fn_pv P fn) r ==>
    bp_supported (fn_pv P fn) (SND (bp_one_pass_aux fn r order))
Proof
  rpt strip_tac >> irule bp_supported_pass_aux >> metis_tac[bp_supported_fn_inst]
QED

Theorem bp_supported_fn_fuel:
  !n r. pre_fmp_syntax_ok fn /\ bp_supported (fn_pv P fn) r ==>
    bp_supported (fn_pv P fn) (bp_iterate_fuel n fn order r)
Proof
  rpt strip_tac >> irule bp_supported_fuel >> metis_tac[bp_supported_fn_inst]
QED

Theorem bp_supported_production:
  pre_fmp_syntax_ok fn ==>
  bp_supported (fn_pv P fn) (bp_iterate_fuel n fn order FEMPTY)
Proof
  strip_tac >> irule bp_supported_fn_fuel >> simp[bp_supported_def, bp_get_ptrs_def]
QED
