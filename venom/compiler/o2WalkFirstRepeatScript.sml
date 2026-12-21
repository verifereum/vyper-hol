Theory o2WalkFirstRepeat
Ancestors
  firstRepeatLine o2FnRowCheck o2PassContract o1PassContract
  venomPassSchedule venomPassDispatcher venomWf list arithmetic

Theorem o2_walk_first_repeat_facts:
  !k rp observed s fn out pass.
    fn_pass_step rp pass observed s fn out /\
    o1_fn_shape_at ShapeO2 observed.cu_context fn /\ ir_supply_inst_ok s /\
    o2_fn_row k fn /\ ~MEM k [23; 24] /\ (k < 38 ==> EL k o2_fn_passes = pass) /\
    (k = 9 ==> wf_ssa out.fpo_function) ==>
    (SUC k <= 37 ==> fn_first_repeat_preds_bounded out.fpo_function) /\
    (SUC k <= 38 ==> fn_first_repeat_phis_non_degenerate out.fpo_function) /\
    (2 <= SUC k /\ SUC k <= 15 ==> fn_phi_operand_defs_assign_or_phi out.fpo_function) /\
    (MEM (SUC k) [1; 9] ==> fn_nonassign_outputs_single_def out.fpo_function)
Proof
  rpt gen_tac >> strip_tac >> Cases_on `k < 38`
  >- (mp_tac (Q.SPECL [`k`, `rp`, `observed`, `s`, `fn`, `out`]
        o2_first_repeat_line_step) >> simp[] >> metis_tac[]) >>
  `~(SUC k <= 37) /\ ~(SUC k <= 38) /\ ~(SUC k <= 15) /\
    k <> 0 /\ SUC k <> 9` by decide_tac >>
  simp[]
QED
