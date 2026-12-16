Theory dftCreateHaltBlockFacts
Ancestors
  dftCreateHaltBlockProbe dftAbortOrder dftRunRel dftGasOracleDefs
  dftGasSimLocalBoundary contextCodegenRel
  o1PassContract unitTransformDefs unitShapeDefs lowerDloadDefs
  venomExecSemantics venomInst venomState venomEffects venomWf
  dftScheduleOrder functionInlinerShapeCheck finite_map words list
Libs
  wordsLib numLib

Theorem probe_source_entry:
  !input static.
    MEM input [probe_a; probe_b; probe_c; probe_d; probe_static] ==>
    !orc vs ctx p d fn inst t.
      ev_reachable orc vs ctx p d fn inst t ==>
      vs = probe_initial static /\ ctx = probe_ctx (probe_fn input) ==>
      fn = probe_fn input /\ inst = HD input /\ t = probe_initial static
Proof
  ntac 2 gen_tac >> disch_tac >>
  ho_match_mp_tac ev_reachable_ind >> rpt conj_tac >> rpt gen_tac >>
  strip_tac >> strip_tac >> fs[MEM] >> gvs[] >>
  rpt (pop_assum mp_tac) >> EVAL_TAC >> rw[] >>
  rpt (pop_assum mp_tac) >> EVAL_TAC >> rw[] >>
  rpt (pop_assum mp_tac) >> EVAL_TAC >> rw[] >>
  Cases_on `static` >> EVAL_TAC
QED

val target_entry_tac =
  rewrite_tac[probe_schedules] >>
  irule ev_reachable_entry >> conj_tac
  >- (qexists_tac `"entry"` >> EVAL_TAC) >>
  conj_tac >- (EVAL_TAC >> simp[]) >>
  qexists_tac `"entry"` >> conj_tac >- EVAL_TAC >>
  rewrite_tac[enters_block_def] >>
  qmatch_goalsub_abbrev_tac `lookup_block _ blocks` >>
  qexistsl_tac [`HD blocks`, `probe_initial static`] >>
  Cases_on `static` >> unabbrev_all_tac >> EVAL_TAC;

Theorem probe_target_entry:
  !input static.
    MEM input [probe_a; probe_c; probe_d; probe_static] ==>
    ev_reachable (K 0w) (probe_initial static)
      (probe_ctx (dft_fn (probe_fn input))) [] 1
      (dft_fn (probe_fn input)) (HD (HD (dft_fn (probe_fn input)).fn_blocks).bb_instructions)
      (probe_initial static)
Proof
  rpt gen_tac >> simp[MEM] >> strip_tac >> gvs[] >> target_entry_tac
QED

fun finite_num_conv tm =
  (numLib.BOUNDED_FORALL_CONV
     (EVAL THENC TRY_CONV (ONCE_DEPTH_CONV
         (numLib.BOUNDED_EXISTS_CONV EVAL))) ORELSEC
   numLib.BOUNDED_EXISTS_CONV EVAL) tm;

val finite_numeric_tac =
  CONV_TAC (REPEATC (CHANGED_CONV (ONCE_DEPTH_CONV finite_num_conv)));

Theorem probe_shapes:
  o1_ctx_shape (probe_ctx (probe_fn probe_a)) /\
  o1_ctx_shape (probe_ctx (probe_fn probe_b)) /\
  o1_ctx_shape (probe_ctx (probe_fn probe_c)) /\
  o1_ctx_shape (probe_ctx (probe_fn probe_d)) /\
  o1_ctx_shape (probe_ctx (probe_fn probe_static))
Proof
  rpt conj_tac >> irule o1_ctx_shape_check_sound >> EVAL_TAC
QED

Theorem probe_input_wf:
  !input. MEM input [probe_a; probe_b; probe_c; probe_d; probe_static] ==>
    wf_function (probe_fn input) /\ fn_inst_wf (probe_fn input) /\
    fn_pseudos_prefix (probe_fn input) /\
    EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts (probe_fn input))
Proof
  simp[MEM] >> rpt strip_tac >> gvs[] >> EVAL_TAC >>
  rpt strip_tac >> gvs[] >>
  qpat_x_assum `is_pseudo _` mp_tac >>
  qmatch_goalsub_abbrev_tac `EL j instructions` >>
  `EVERY (\inst. ~is_pseudo inst.inst_opcode) instructions` by
    (unabbrev_all_tac >> EVAL_TAC) >>
  qpat_x_assum `EVERY _ _` (mp_tac o REWRITE_RULE [EVERY_EL]) >>
  disch_then (qspec_then `j` mp_tac) >>
  unabbrev_all_tac >> EVAL_TAC >> simp[]
QED

Theorem probe_input_ssa:
  !input. MEM input [probe_a; probe_b; probe_c; probe_d; probe_static] ==>
    wf_ssa (probe_fn input)
Proof
  `!path. path <> [] /\ HD path = "entry" ==> MEM "entry" path` by
    (Cases >> simp[]) >>
  simp[MEM] >> rpt strip_tac >> gvs[] >>
  EVAL_TAC >> rpt strip_tac >> gvs[fn_dominates_def] >>
  EVAL_TAC >> rpt strip_tac >> gvs[] >> finite_numeric_tac >> EVAL_TAC
QED

Theorem probe_dft_fn_rel:
  !input. MEM input [probe_a; probe_b; probe_c; probe_d; probe_static] ==>
    dft_fn_rel (probe_fn input) (dft_fn (probe_fn input))
Proof
  rpt strip_tac >>
  drule_then strip_assume_tac probe_input_wf >>
  drule_then assume_tac probe_input_ssa >>
  imp_res_tac dftScheduleOrderTheory.dft_fn_block_rel >>
  simp[dft_fn_rel_def] >>
  irule dft_fn_fallible_order_kept >> simp[]
QED
