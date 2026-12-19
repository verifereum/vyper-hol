Theory o2ForwardingPreFmp
Ancestors
  fmpRestoreCheck o2RowCopyForwarding venomInst venomWf venomWfProps venomInstIdsProps
  readonlyInvokeCopyFwdPlan internalReturnCopyFwdDefs passSharedDefs unitShapeDefs list rich_list

val pre_fmp_origin = ``\old new.
  old.inst_opcode = MCOPY /\ new.inst_opcode = NOP \/
  new.inst_opcode = old.inst_opcode /\
  (new.inst_opcode = SETFMP ==> new = old)``

Triviality pre_fmp_single_writer:
  FILTER (\i. MEM v i.inst_outputs) insts = [d] ==>
  MEM d insts /\ MEM v d.inst_outputs /\
  (!i. MEM i insts /\ MEM v i.inst_outputs ==> i = d)
Proof
  disch_then (mp_tac o AP_TERM ``\xs : instruction list. \i. MEM i xs``) >>
  simp[FUN_EQ_THM, MEM_FILTER] >> metis_tac[]
QED

Triviality pre_fmp_setfmp_writer:
  pre_fmp_syntax_ok f /\ MEM i (fn_insts f) /\ i.inst_opcode = SETFMP ==>
  ?v d. i.inst_operands = [Var v] /\ i.inst_outputs = [] /\
    FILTER (\j. MEM v j.inst_outputs) (fn_insts f) = [d] /\
    d.inst_opcode = DALLOCA /\ d.inst_outputs = [v]
Proof
  simp[pre_fmp_syntax_ok_def, EVERY_MEM] >> strip_tac >>
  qpat_x_assum `!inst. MEM inst (fn_insts f) ==> _` (qspec_then `i` mp_tac) >>
  simp[pre_fmp_opcode_def] >>
  namedCases_on `i.inst_operands` ["", "operand rest"] >> gvs[] >>
  namedCases_on `operand` ["word", "v", "label"] >> gvs[] >>
  namedCases_on `rest` ["", "next rest"] >> gvs[] >>
  namedCases_on `FILTER (\j. MEM v j.inst_outputs) (fn_insts f)` ["", "d tail"] >> gvs[] >>
  namedCases_on `tail` ["", "next tail"] >> gvs[]
QED

Theorem pre_fmp_syntax_from_outputs:
  pre_fmp_syntax_ok f /\
  MAP (\i. i.inst_outputs) (fn_insts g) = MAP (\i. i.inst_outputs) (fn_insts f) /\
  (!new. MEM new (fn_insts g) ==>
    ?old. MEM old (fn_insts f) /\ new.inst_outputs = old.inst_outputs /\
      ^pre_fmp_origin old new) ==>
  pre_fmp_syntax_ok g
Proof
  BETA_TAC >> strip_tac >>
  simp[pre_fmp_syntax_ok_def, EVERY_MEM] >>
  gen_tac >> disch_tac >> rename1 `MEM new (fn_insts g)` >>
  qpat_assum `!new. MEM new (fn_insts g) ==> _`
    (qspec_then `new` (fn th =>
      qpat_assum `MEM new (fn_insts g)` (strip_assume_tac o MATCH_MP th)))
  >- simp[pre_fmp_opcode_def, mk_nop_inst_def] >>
  `pre_fmp_opcode old.inst_opcode \/ old.inst_opcode = SETFMP` by
    (qpat_assum `pre_fmp_syntax_ok f` (mp_tac o REWRITE_RULE [pre_fmp_syntax_ok_def]) >>
     simp[EVERY_MEM] >> disch_then (qspec_then `old` mp_tac) >> simp[] >>
     metis_tac[]) >>
  pop_assum strip_assume_tac >- simp[] >>
  `new = old` by gvs[] >>
  drule_all_then strip_assume_tac pre_fmp_setfmp_writer >>
  gvs[] >>
  drule_then strip_assume_tac pre_fmp_single_writer >>
  `LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts g)) = 1` by
    (qpat_x_assum `MAP _ _ = MAP _ _`
      (mp_tac o AP_TERM ``\outs : string list list. LENGTH (FILTER (MEM v) outs)``) >>
     simp[FILTER_MAP, combinTheory.o_DEF]) >>
  `?j. FILTER (\i. MEM v i.inst_outputs) (fn_insts g) = [j]` by
    (Cases_on `FILTER (\i. MEM v i.inst_outputs) (fn_insts g)` >>
     gvs[] >> Cases_on `t` >> gvs[]) >>
  qpat_assum `FILTER _ (fn_insts g) = [j]`
    (strip_assume_tac o MATCH_MP pre_fmp_single_writer) >> simp[] >>
  qpat_x_assum `!new. MEM new (fn_insts g) ==> _` (qspec_then `j` mp_tac) >>
  simp[] >> strip_tac >>
  `old = d` by metis_tac[] >> gvs[]
QED

Theorem forwarding_replace_block_pre_fmp:
  pre_fmp_syntax_ok f /\
  f.fn_blocks = pre ++ [bb] ++ post /\
  g = f with fn_blocks := pre ++ [bb with bb_instructions := xs] ++ post /\
  MAP (\i. i.inst_outputs) (fn_insts g) = MAP (\i. i.inst_outputs) (fn_insts f) /\
  LIST_REL (^pre_fmp_origin) bb.bb_instructions xs ==>
  pre_fmp_syntax_ok g
Proof
  BETA_TAC >> strip_tac >> irule pre_fmp_syntax_from_outputs >>
  qexists_tac `f` >> simp[] >>
  gen_tac >> disch_tac >> rename1 `MEM new (fn_insts _)` >>
  `MEM new (fn_insts f) \/ MEM new xs` by
    (fs[fn_insts_def, fn_insts_blocks_flat, MAP_APPEND, FLAT_APPEND, MEM_APPEND] >>
     metis_tac[]) >>
  pop_assum strip_assume_tac >- (qexists_tac `new` >> simp[]) >>
  `MAP (\i. i.inst_outputs) xs = MAP (\i. i.inst_outputs) bb.bb_instructions` by
    (qpat_x_assum `MAP _ (fn_insts _) = _` mp_tac >>
     simp[fn_insts_def, fn_insts_blocks_flat, MAP_APPEND, FLAT_APPEND]) >>
  qpat_x_assum `MEM new xs` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  rename1 `new = EL n xs` >>
  `n < LENGTH bb.bb_instructions` by fs[LIST_REL_EL_EQN] >>
  qexists_tac `EL n bb.bb_instructions` >>
  conj_tac
  >- (simp[fn_insts_def, fn_insts_blocks_flat, MAP_APPEND, FLAT_APPEND, EL_MEM]) >>
  qpat_x_assum `MAP _ xs = _`
    (mp_tac o AP_TERM ``EL (n : num) : string list list -> string list``) >>
  qpat_x_assum `LIST_REL _ bb.bb_instructions xs` (mp_tac o REWRITE_RULE [LIST_REL_EL_EQN]) >>
  simp[EL_MAP] >> metis_tac[]
QED

Theorem ircf_pre_fmp_block_edit:
  pre_fmp_syntax_ok f /\ MEM bb f.fn_blocks /\
  ctx.icf_dfg = dfg_build_function f /\ ircf_try_forward ctx bb k = SOME xs ==>
  LIST_REL (^pre_fmp_origin) bb.bb_instructions xs
Proof
  BETA_TAC >> strip_tac >>
  drule_then strip_assume_tac ircf_try_forward_prefix_and_copy >>
  simp[LIST_REL_EL_EQN] >> gen_tac >> disch_tac >>
  rename1 `n < LENGTH bb.bb_instructions` >>
  Cases_on `n = k` >- gvs[mk_nop_inst_def] >>
  drule_then (qspec_then `n` strip_assume_tac) ircf_try_forward_inst_fields >>
  simp[] >> strip_tac >>
  `MEM (EL n bb.bb_instructions) (fn_insts f)` by
    metis_tac[MEM_fn_insts_blocks_iff, EL_MEM, fn_insts_def] >>
  drule_all_then strip_assume_tac pre_fmp_setfmp_writer >>
  drule_then strip_assume_tac pre_fmp_single_writer >>
  mp_tac (Q.INST [`live` |-> `f`, `n` |-> `n`] ircf_try_forward_setfmp_single_writer) >>
  simp[] >> metis_tac[]
QED

Theorem ricf_pre_fmp_block_edit:
  wf_function f /\ MEM bb f.fn_blocks /\ edit.rfe_ctx.icf_dfg = dfg_build_function f /\
  ricf_event_ok edit bb ==>
  LIST_REL (^pre_fmp_origin) bb.bb_instructions (ricf_event_apply edit bb).bb_instructions
Proof
  BETA_TAC >> strip_tac >>
  `ricf_block_edit bb (ricf_event_apply edit bb)` by
    (irule ricf_event_block_edit >> simp[] >>
     mp_tac (Q.INST [`old` |-> `bb`, `cur` |-> `bb`, `fn` |-> `f`, `e` |-> `edit`]
       ricf_event_current_sites) >>
     fs[wf_function_def, fn_inst_ids_distinct_all_distinct]) >>
  fs[ricf_block_edit_def] >> irule LIST_REL_mono >> goal_assum (drule_at Any) >>
  simp[ricf_inst_edit_def] >> rpt gen_tac >> strip_tac >>
  Cases_on `x.inst_opcode = MCOPY` >> Cases_on `x.inst_opcode = SETFMP` >> gvs[]
QED
