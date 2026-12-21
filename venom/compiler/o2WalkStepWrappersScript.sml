Theory o2WalkStepWrappers
Ancestors
  fnScheduleRowContract o2FnRowCheck o2PassContract o1PassContract
  o2UnitShapeDefs venomPassSchedule venomFnScheduleRunnerProps
  o2ScfgDjumpSccpRow o2WalkCertIntro venomInst list arithmetic

Theorem o2_walk_step_memtop_absent:
  MEM pass o2_fn_passes /\ o2_fn_row k fn /\ fn_pass_step rp pass observed s fn out ==>
  EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts out.fpo_function)
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`MEMTOP`, `pass`, `rp`, `observed`, `s`, `fn`, `out`]
    o2_fn_pass_preserves_opcode_absence) >>
  fs[o2_fn_row_def]
QED

Theorem o2_walk_step_linear:
  MEM pass o2_fn_passes /\
  rows_step_contract_with_shape ShapeO2 o2_fn_row k rp pass ==>
  rows_step_contract_with_shape ShapeO2 o2_fn_row_no_djmp k rp pass
Proof
  simp[rows_step_contract_with_shape_def, o2_fn_row_no_djmp_def] >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  `EVERY (\g. ?j. o2_fn_row j g) observed.cu_context.ctx_functions` by
    (fs[EVERY_MEM] >> metis_tac[]) >>
  res_tac >> simp[] >>
  drule_all (Q.SPEC `DJMP` o2_fn_pass_preserves_opcode_absence |> SIMP_RULE (srw_ss()) []) >>
  simp[]
QED

Theorem o2_walk_step_djmp_tail:
  41 <= k /\ rows_step_contract_with_shape ShapeO2 o2_fn_row k rp pass ==>
  rows_step_contract_with_shape ShapeO2 o2_fn_row_djmp_inv k rp pass
Proof
  simp[rows_step_contract_with_shape_def, o2_fn_row_djmp_inv_def] >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  `EVERY (\g. ?j. o2_fn_row j g) observed.cu_context.ctx_functions` by
    (fs[EVERY_MEM] >> metis_tac[]) >>
  `~(SUC k <= 41)` by decide_tac >>
  fs[] >> metis_tac[]
QED
