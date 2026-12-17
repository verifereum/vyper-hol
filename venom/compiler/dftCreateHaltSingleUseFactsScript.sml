Theory dftCreateHaltSingleUseFacts
Ancestors
  dftCreateHaltBlockProbe dftCreateHaltSingleUsePrograms dftDefs dftAbortOrder dftRunRel dftGasOracleDefs
  dftGasSimLocalBoundary contextCodegenRel
  o1PassContract unitTransformDefs unitShapeDefs lowerDloadDefs
  venomExecSemantics venomInst venomState venomEffects venomWf
  dftScheduleOrder functionInlinerShapeCheck finite_map words list
Libs
  wordsLib numLib

fun finite_num_conv tm =
  (numLib.BOUNDED_FORALL_CONV
     (EVAL THENC TRY_CONV (ONCE_DEPTH_CONV
         (numLib.BOUNDED_EXISTS_CONV EVAL))) ORELSEC
   numLib.BOUNDED_EXISTS_CONV EVAL) tm;

val finite_numeric_tac =
  CONV_TAC (REPEATC (CHANGED_CONV (ONCE_DEPTH_CONV finite_num_conv)));

Theorem single_use_shapes:
  o1_ctx_shape (probe_ctx (probe_fn single_use_a)) /\
  o1_ctx_shape (probe_ctx (probe_fn single_use_b)) /\
  o1_ctx_shape (probe_ctx (probe_fn single_use_c)) /\
  o1_ctx_shape (probe_ctx (probe_fn single_use_d))
Proof
  rpt conj_tac >> irule o1_ctx_shape_check_sound >> EVAL_TAC
QED

Theorem single_use_wf:
  !input. MEM input [single_use_a; single_use_b; single_use_c; single_use_d] ==>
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

Theorem single_use_ssa:
  !input. MEM input [single_use_a; single_use_b; single_use_c; single_use_d] ==>
    wf_ssa (probe_fn input)
Proof
  `!path. path <> [] /\ HD path = "entry" ==> MEM "entry" path` by
    (Cases >> simp[]) >>
  simp[MEM] >> rpt strip_tac >> gvs[] >>
  EVAL_TAC >> rpt strip_tac >> gvs[fn_dominates_def] >>
  EVAL_TAC >> rpt strip_tac >> gvs[] >> finite_numeric_tac >> EVAL_TAC
QED

Theorem single_use_dft_fn_rel:
  !input. MEM input [single_use_a; single_use_b; single_use_c; single_use_d] ==>
    dft_fn_rel (probe_fn input) (dft_fn (probe_fn input))
Proof
  rpt strip_tac >>
  drule_then strip_assume_tac single_use_wf >>
  drule_then assume_tac single_use_ssa >>
  imp_res_tac dftScheduleOrderTheory.dft_fn_block_rel >>
  simp[dft_fn_rel_def] >>
  irule dft_fn_fallible_order_kept >> simp[]
QED


val functions = [``probe_fn single_use_a``, ``probe_fn single_use_b``,
  ``probe_fn single_use_c``, ``probe_fn single_use_d``,
  ``dft_fn (probe_fn single_use_b)``];
val concrete = map EVAL (functions @ map (fn fn_tm => ``probe_ctx ^fn_tm``) functions);

fun evaluate_active th =
  if same_const (fst (strip_comb (concl th))) ``active_inst``
  then EVAL_RULE (REWRITE_RULE concrete th)
  else th;

val active_tac = RULE_ASSUM_TAC evaluate_active >> gvs[];

val normalize_prefix =
  rpt (pop_assum mp_tac) >> rewrite_tac concrete >> EVAL_TAC >> rw[];

fun source_prefix func =
  ``!orc vs ctx p d fn inst t.
    ev_reachable orc vs ctx p d fn inst t ==>
    vs = probe_initial F /\ ctx = probe_ctx ^func ==>
    fn = ^func /\
    active_inst ^func inst t /\
    MEM t [probe_initial F;
           update_var "1" 0w (probe_initial F) with vs_inst_idx := 1;
           update_var "2" 0w (update_var "1" 0w (probe_initial F)) with vs_inst_idx := 2;
           update_var "3" 0w
             (update_var "2" 0w (update_var "1" 0w (probe_initial F))) with vs_inst_idx := 3]``;

Theorem single_use_a_source_prefix:
  ^(source_prefix ``probe_fn single_use_a``)
Proof
  ho_match_mp_tac ev_reachable_ind >> rpt conj_tac >> rpt gen_tac >>
  strip_tac >> strip_tac >> gvs[MEM]
  >| [normalize_prefix >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix]
QED

Theorem single_use_b_source_prefix:
  ^(source_prefix ``probe_fn single_use_b``)
Proof
  ho_match_mp_tac ev_reachable_ind >> rpt conj_tac >> rpt gen_tac >>
  strip_tac >> strip_tac >> gvs[MEM]
  >| [normalize_prefix >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix]
QED

Theorem single_use_c_source_prefix:
  ^(source_prefix ``probe_fn single_use_c``)
Proof
  ho_match_mp_tac ev_reachable_ind >> rpt conj_tac >> rpt gen_tac >>
  strip_tac >> strip_tac >> gvs[MEM]
  >| [normalize_prefix >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix]
QED

Theorem single_use_d_source_prefix:
  ^(source_prefix ``probe_fn single_use_d``)
Proof
  ho_match_mp_tac ev_reachable_ind >> rpt conj_tac >> rpt gen_tac >>
  strip_tac >> strip_tac >> gvs[MEM]
  >| [normalize_prefix >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix]
QED

Theorem single_use_b_target_source_prefix:
  ^(source_prefix ``dft_fn (probe_fn single_use_b)``)
Proof
  ho_match_mp_tac ev_reachable_ind >> rpt conj_tac >> rpt gen_tac >>
  strip_tac >> strip_tac >> gvs[MEM]
  >| [normalize_prefix >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix,
      active_tac >> normalize_prefix >> normalize_prefix]
QED
