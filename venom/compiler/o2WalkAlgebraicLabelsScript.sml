Theory o2WalkAlgebraicLabels
Ancestors
  o2WalkAlgebraic o2WalkCert o2PassContract o1PassContract
  algebraicOptDefs algebraicOptWfProofs algebraicOptMainShapeProofs
  algebraicOptShapeProofs algebraicOptSupplyProofs algebraicOptChainProofs
  algebraicOptSsaCmpProofs algebraicOptCmpCoherenceProofs
  o2UnitShapeDefs unitShapeDefs irSupply venomInst venomWf venomFnScheduleRunner unitLabelMapIdentity
  list rich_list pred_set alist option pair stackPlanTypes dretDesugarDefs passSharedDefs

Overload ao_guard[local] =
  ``\ctx fn i.
    inst_label_refs_ok_at ShapeO2 (fn_labels fn) i /\
    (i.inst_opcode = INVOKE ==>
       ?l rest. i.inst_operands = Label l :: rest /\ MEM l (ctx_fn_names ctx)) /\
    i.inst_opcode <> DRET /\
    (ctx.ctx_entry = SOME fn.fn_name ==>
       ~is_param_opcode i.inst_opcode /\ ~MEM i.inst_opcode [RET; RETFMP; DRET]) /\
    (ctx.ctx_entry <> SOME fn.fn_name ==> ~MEM i.inst_opcode [STOP; RETURN])``

Theorem ao_offset_guard[local]:
  ao_guard ctx fn i ==> ao_guard ctx fn (ao_handle_offset_inst i)
Proof
  Cases_on `ao_handle_offset_inst i = i` >- simp[] >>
  `i.inst_opcode = ADD /\
    ?l d. i.inst_operands = [Label l; Lit d] /\ ao_handle_offset_inst i =
      i with <|inst_opcode := OFFSET; inst_operands := [Lit d; Label l]|>` by
    (qpat_x_assum `ao_handle_offset_inst i <> i` mp_tac >>
     simp[ao_handle_offset_inst_def] >>
     rpt CASE_TAC >> gvs[]) >>
  simp[inst_label_refs_ok_at_def, fn_data_label_operand_def, is_param_opcode_def] >>
  metis_tac[]
QED

Theorem ao_label_mem[local]:
  MEM l (inst_ir_labels i) <=> MEM (Label l) i.inst_operands
Proof
  simp[inst_ir_labels_def, MEM_operand_ir_labels]
QED

Theorem ao_main_guard_inst[local]:
  ao_guard ctx fn i /\ inst_wf i /\
  (!v chn op. ALOOKUP targets v = SOME chn /\ MEM op chn ==> ~is_label_operand op) /\
  MEM j (ao_transform_inst dfg ra lbl idx targets fr i) ==>
  ao_guard ctx fn j
Proof
  strip_tac >>
  `MEM j.inst_opcode [RET; RETFMP; DRET; RETPC_PARAM; PHI; INVOKE;
                      PARAM; FMP_PARAM; RETURN; STOP; OFFSET; CODECOPY] ==>
    j = ao_resolve_iszero_inst targets i` by metis_tac[ao_transform_inst_protected_origin] >>
  `MEM i.inst_opcode [INVOKE; OFFSET; CODECOPY] ==> j = ao_resolve_iszero_inst targets i` by
    (simp[MEM] >> strip_tac >>
     `~MEM i.inst_opcode [SHL; SHR; SAR; SIGNEXTEND; Exp; ADD; SUB; XOR; AND; MUL;
         Div; SDIV; Mod; SMOD; OR; EQ; GT; LT; SGT; SLT; ISZERO; BALANCE; EXTCODESIZE]` by
       gvs[] >>
     metis_tac[ao_transform_inst_residual_singleton, MEM]) >>
  conj_tac
  >- (simp_tac bool_ss [inst_label_refs_ok_at_def] >> gen_tac >> strip_tac >>
      `MEM (Label l) i.inst_operands` by
        (drule ao_transform_inst_labels >> simp[SUBSET_DEF, ao_label_mem] >> metis_tac[]) >>
      `i.inst_opcode <> INVOKE` by
        (strip_tac >> gvs[ao_resolve_iszero_inst_fields]) >>
      `MEM l (fn_labels fn) \/ reserved_label l \/ fn_data_label_operand i l` by
        fs[inst_label_refs_ok_at_def] >>
      asm_simp_tac bool_ss [] >>
      qpat_x_assum `fn_data_label_operand i l` mp_tac >>
      simp_tac bool_ss [fn_data_label_operand_def] >> strip_tac >>
      `j = ao_resolve_iszero_inst targets i` by simp[] >>
      simp[ao_resolve_iszero_inst_def, ao_resolve_iszero_op_def, fn_data_label_operand_def]) >>
  conj_tac
  >- (strip_tac >>
      `j = ao_resolve_iszero_inst targets i` by simp[] >>
      `i.inst_opcode = INVOKE` by fs[ao_resolve_iszero_inst_fields] >>
      `?l rest. i.inst_operands = Label l :: rest /\ MEM l (ctx_fn_names ctx)` by simp[] >>
      simp[ao_resolve_iszero_inst_def, ao_resolve_iszero_op_def] >> metis_tac[]) >>
  simp[is_param_opcode_iff] >> rpt conj_tac >> rpt strip_tac >>
  `j = ao_resolve_iszero_inst targets i` by fs[is_param_opcode_iff] >>
  gvs[is_param_opcode_iff, ao_resolve_iszero_inst_fields]
QED

Theorem ao_cmp_guard_from_shape[local]:
  inst_shape_ok_at ShapeO2 i /\
  (is_comparator i.inst_opcode \/ MEM i.inst_opcode [ASSIGN; ISZERO; ASSERT]) ==>
  ao_guard ctx fn i
Proof
  simp_tac bool_ss [is_comparator_def, MEM, inst_shape_ok_at_def] >>
  rpt strip_tac >>
  fs[Once o2_label_positions_ok_def] >>
  fs[Once label_positions_ok_def] >>
  fs[EVERY_MEM, is_label_operand_def, is_param_opcode_iff, inst_label_refs_ok_at_def] >>
  rpt strip_tac >> res_tac >> fs[is_label_operand_def, is_param_opcode_iff]
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  strip_tac >>
  Cases_on `j = i` >- gvs[] >>
  `is_comparator j.inst_opcode \/ MEM j.inst_opcode [ASSIGN; ISZERO; ASSERT]` suffices_by
    metis_tac[ao_cmp_guard_from_shape] >>
  Cases_on `ALOOKUP flips i.inst_id`
  >- (Cases_on `MEM i.inst_id removes` >- fs[ao_cmp_flip_apply_inst_def] >>
      Cases_on `ALOOKUP named i.inst_id` >- fs[ao_cmp_flip_apply_inst_def] >>
      PairCases_on `x` >>
      rename1 `ALOOKUP named i.inst_id = SOME (v,id,z)` >>
      `?c. MEM (i.inst_id,v,c) inserts` by metis_tac[ALOOKUP_MEM, ao_cmp_named_origin] >>
      `i.inst_opcode = ASSERT` by
        (fs[ao_fn_inst_ids_distinct_alt] >> drule_all ao_cmp_insert_lookup_cert >> strip_tac >> asm_rewrite_tac[]) >>
      fs[ao_cmp_flip_apply_inst_def] >> gvs[]) >>
  PairCases_on `x` >>
  drule_all ao_cmp_flip_scan_lookup_safety >> strip_tac >>
  fs[ao_cmp_flip_apply_inst_def] >> metis_tac[]
QED
*)
Theorem ao_cmp_guard_inst[local]:
  ao_guard ctx fn i /\
  fn_inst_ids_distinct mid /\ MEM i (fn_insts mid) /\
  set insts SUBSET set (fn_insts mid) /\
  ao_cmp_flip_scan (dfg_build_function mid) insts = (flips,removes,inserts) /\
  ao_name_inserts_supply s inserts = (named,t) /\
  MEM j (ao_cmp_flip_apply_inst flips removes named i) /\ inst_shape_ok_at ShapeO2 j ==>
  ao_guard ctx fn j
Proof
  cheat
QED

Theorem ao_post_guard_inst[local]:
  ao_guard ctx fn i /\ inst_shape_ok_at ShapeO2 (ao_post_flip_cmp_inst i) ==>
  ao_guard ctx fn (ao_post_flip_cmp_inst i)
Proof
  strip_tac >>
  Cases_on `ao_post_flip_cmp_inst i = i` >- gvs[] >>
  irule ao_cmp_guard_from_shape >>
  asm_simp_tac bool_ss [] >>
  simp[ao_post_flip_cmp_inst_def] >>
  rpt CASE_TAC >> gvs[ao_post_flip_cmp_inst_def, ao_flip_comparison_comparator]
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  strip_tac >>
  `EVERY o2_label_positions_ok (fn_insts fn)` by
    (fs[EVERY_MEM, inst_shape_ok_at_def] >> metis_tac[]) >>
  drule_all ao_offset_function_label_contract >> strip_tac >>
  `!v chn op. ALOOKUP (ao_compute_fn_iszero_targets fn0) v = SOME chn /\
                 MEM op chn ==> ~is_label_operand op` by
    metis_tac[ao_compute_iszero_targets_no_labels, ao_compute_fn_iszero_targets_def] >>
  `fn_insts fn0 = MAP ao_handle_offset_inst (fn_insts fn)` by
    metis_tac[ao_offset_function_insts] >>
  irule ao_transform_blocks_supply_every >>
  qexistsl_tac [`fn0.fn_blocks`, `dfg_build_function fn0`, `range_analyze fn0`,
    `s`, `s1`, `ao_compute_fn_iszero_targets fn0`] >>
  asm_simp_tac bool_ss [GSYM fn_insts_def, EVERY_MAP, combinTheory.o_DEF] >>
  simp_tac bool_ss [EVERY_MEM] >>
  qx_gen_tac `i` >> disch_tac >> rpt gen_tac >> disch_tac >> gen_tac >> disch_tac >>
  rename1 `MEM j (ao_transform_inst _ _ lbl idx _ fr (ao_handle_offset_inst i))` >>
  `inst_wf i /\ ao_guard ctx fn i` by
    (qpat_x_assum `EVERY (\i. inst_wf i /\ _) (fn_insts fn)` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
     disch_then (qspec_then `i` mp_tac) >> asm_simp_tac bool_ss [MEM]) >>
  mp_tac (Q.INST [`i` |-> `ao_handle_offset_inst i`, `j` |-> `j`,
    `dfg` |-> `dfg_build_function fn0`, `ra` |-> `range_analyze fn0`,
    `targets` |-> `ao_compute_fn_iszero_targets fn0`] ao_main_guard_inst) >>
  impl_tac
  >- (asm_simp_tac bool_ss [ao_handle_offset_inst_wf] >> conj_tac
      >- (irule ao_offset_guard >> asm_simp_tac bool_ss []) >>
      qpat_x_assum `!v chn op. ALOOKUP (ao_compute_fn_iszero_targets fn0) v = _ /\ _ ==> _`
        mp_tac >> asm_simp_tac bool_ss []) >>
  simp[]
QED
*)
Theorem ao_main_guards[local]:
  EVERY (\i. inst_wf i /\ inst_shape_ok_at ShapeO2 i /\ ao_guard ctx fn i) (fn_insts fn) /\
  fn_inst_ids_distinct fn /\
  EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts fn) /\
  fn0 = fn with fn_blocks :=
      MAP (\bb. bb with bb_instructions :=
        MAP ao_handle_offset_inst bb.bb_instructions) fn.fn_blocks /\
    FOLDL (ao_visit (range_analyze fn) (ao_compute_fn_iszero_targets fn0))
      (fn0,s) (ao_places fn0) = (mid,s1) ==>
  EVERY (ao_guard ctx fn) (fn_insts mid)
Proof
  cheat
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  strip_tac >>
  Cases_on `ao_cmp_flip_scan (dfg_build_function mid) (fn_insts mid)` >> PairCases_on `r` >>
  fs[ao_cmp_flip_function_supply_def] >>
  Cases_on `NULL q` >> gvs[] >>
  Cases_on `ao_name_inserts_supply s r1` >> gvs[ao_cmp_flip_apply_fn_insts] >>
  simp_tac bool_ss [EVERY_MEM, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  map_every qx_gen_tac [`j`,`i`] >> strip_tac >>
  `inst_shape_ok_at ShapeO2 j` by
    (qpat_x_assum `EVERY (inst_shape_ok_at _) _`
       (mp_tac o SIMP_RULE bool_ss [EVERY_MEM, MEM_FLAT, MEM_MAP, PULL_EXISTS]) >>
     disch_then (qspecl_then [`j`,`i`] mp_tac) >> asm_simp_tac bool_ss []) >>
  mp_tac (Q.INST [`i` |-> `i`, `j` |-> `j`, `flips` |-> `q`, `removes` |-> `r0`,
    `inserts` |-> `r1`, `named` |-> `q'`, `t` |-> `r`] ao_cmp_guard_inst) >>
  impl_tac
  >- (asm_simp_tac bool_ss [] >>
      qpat_x_assum `EVERY (\i. inst_label_refs_ok_at _ _ i /\ _) (fn_insts mid)`
        (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
      disch_then (qspec_then `i` mp_tac) >> asm_simp_tac bool_ss [MEM]) >>
  simp[]
QED
*)
Theorem ao_cmp_guards[local]:
  EVERY (ao_guard ctx fn) (fn_insts mid) /\
  EVERY (inst_shape_ok_at ShapeO2) (fn_insts cmp) /\
  fn_inst_ids_distinct mid /\
  set insts SUBSET set (fn_insts mid) /\
  ao_cmp_flip_function_supply (dfg_build_function mid) s insts mid = (cmp,t) ==>
  EVERY (ao_guard ctx fn) (fn_insts cmp)
Proof
  cheat
QED

(* PARKED FOR A TYPECHECK ONLY
Proof
  strip_tac >>
  `wf_function fn /\ fn_inst_wf fn /\ fn_shape_ok_at ShapeO2 fn` by
    fs[o1_fn_shape_at_def] >>
  `EVERY (\i. inst_wf i /\ inst_shape_ok_at ShapeO2 i /\ ao_guard ctx fn i) (fn_insts fn)` by
    (fs[o1_fn_shape_at_def, fn_shape_ok_at_def, fn_label_refs_ok_at_def, fn_invoke_ok_def,
        no_dret_def, entry_fn_no_params_def, entry_fn_no_return_def] >>
     simp[EVERY_MEM, inst_label_refs_ok_at_def] >>
     fs[EVERY_MEM, fn_inst_wf_def] >> metis_tac[fn_insts_MEM]) >>
  `EVERY o2_label_positions_ok (fn_insts fn)` by
    (fs[EVERY_MEM, inst_shape_ok_at_def] >> metis_tac[]) >>
  qabbrev_tac `fn0 = fn with fn_blocks := MAP (\bb. bb with bb_instructions :=
    MAP ao_handle_offset_inst bb.bb_instructions) fn.fn_blocks` >>
  Cases_on `ao_transform_blocks_supply (dfg_build_function fn0) (range_analyze fn0)
      (ao_compute_fn_iszero_targets fn0) s fn0.fn_blocks` >>
  rename1 `ao_transform_blocks_supply _ _ _ s _ = (bbs,s1)` >>
  qabbrev_tac `mid = fn0 with fn_blocks := bbs` >>
  Cases_on `ao_cmp_flip_function_supply (dfg_build_function mid) s1 mid` >>
  rename1 `ao_cmp_flip_function_supply _ _ mid = (cmp,s2)` >>
  `dst = ao_post_flip_cmp_function cmp` by gvs[ao_transform_function_supply_def] >>
  `fn_insts mid = fn_insts_blocks bbs` by simp[Abbr `mid`, fn_insts_def] >>
  `EVERY (ao_guard ctx fn) (fn_insts mid)` by
    (mp_tac (Q.INST [`ctx` |-> `ctx`, `fn` |-> `fn`, `fn0` |-> `fn0`, `bbs` |-> `bbs`,
      `s` |-> `s`, `s1` |-> `s1`] ao_main_guards) >>
     impl_tac >- asm_simp_tac bool_ss [Abbr `fn0`] >>
     asm_simp_tac bool_ss []) >>
  `EVERY (\i. inst_wf i /\ inst_shape_ok_at ShapeO2 i) (fn_insts mid)` by
    (simp[] >> irule ao_main_inst_shape_o2 >>
     qexistsl_tac [`fn`, `fn0`, `s`, `s1`] >>
     simp[Abbr `fn0`, EVERY_MEM] >>
     fs[EVERY_MEM] >> metis_tac[]) >>
  `fn_inst_ids_distinct mid` by
    (mp_tac (Q.SPECL [`fn`,`fn0`,`s`,`bbs`,`s1`,`mid`]
      ao_main_function_wf_and_bound) >>
     impl_tac >- simp[Abbr `fn0`, Abbr `mid`] >> simp[wf_function_def]) >>
  `EVERY (inst_shape_ok_at ShapeO2) (fn_insts cmp)` by
    (drule_all ao_cmp_flip_function_inst_shape_o2 >> simp[EVERY_MEM]) >>
  `EVERY (ao_guard ctx fn) (fn_insts cmp)` by metis_tac[ao_cmp_guards] >>
  `EVERY (\i. inst_wf i /\ inst_shape_ok_at ShapeO2 i) (fn_insts dst)` by
    (irule ao_transform_function_supply_inst_shape_o2 >>
     qexistsl_tac [`fn`,`s`,`t`] >> fs[EVERY_MEM] >> metis_tac[]) >>
  asm_simp_tac bool_ss [ao_post_cmp_function_insts, EVERY_MAP, combinTheory.o_DEF] >>
  simp_tac bool_ss [EVERY_MEM] >> qx_gen_tac `i` >> disch_tac >>
  mp_tac (Q.INST [`i` |-> `i`] ao_post_guard_inst) >> impl_tac
  >- (conj_tac
      >- (qpat_x_assum `EVERY (\i. inst_label_refs_ok_at _ _ i /\ _) (fn_insts cmp)`
            (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
          disch_then (qspec_then `i` mp_tac) >> asm_simp_tac bool_ss []) >>
      qpat_x_assum `EVERY (\i. inst_wf i /\ _) (fn_insts dst)` mp_tac >>
      asm_simp_tac bool_ss [ao_post_cmp_function_insts, EVERY_MAP, combinTheory.o_DEF] >>
      simp_tac bool_ss [EVERY_MEM] >>
      disch_then (qspec_then `i` mp_tac) >> asm_simp_tac bool_ss []) >>
  simp[]
QED
*)
Theorem ao_transform_function_supply_guards:
  o1_fn_shape_at ShapeO2 ctx fn /\ ir_supply_covers_fn s fn /\
  EVERY (\i. i.inst_opcode = ADD ==> ~(?a l. i.inst_operands = [a; Label l])) (fn_insts fn) /\
  ao_transform_function_supply s fn = (dst,t) ==>
  EVERY (ao_guard ctx fn) (fn_insts dst)
Proof
  strip_tac >>
  `wf_function fn /\ fn_inst_wf fn /\ fn_shape_ok_at ShapeO2 fn` by
    fs[o1_fn_shape_at_def] >>
  `EVERY (\i. inst_wf i /\ inst_shape_ok_at ShapeO2 i /\ ao_guard ctx fn i) (fn_insts fn)` by
    (fs[o1_fn_shape_at_def, fn_shape_ok_at_def, fn_label_refs_ok_at_def, fn_invoke_ok_def,
        no_dret_def, entry_fn_no_params_def, entry_fn_no_return_def] >>
     simp[EVERY_MEM, inst_label_refs_ok_at_def] >>
     fs[EVERY_MEM, fn_inst_wf_def] >> metis_tac[fn_insts_MEM]) >>
  `EVERY o2_label_positions_ok (fn_insts fn)` by
    (fs[EVERY_MEM, inst_shape_ok_at_def] >> metis_tac[]) >>
  `fn_inst_ids_distinct fn` by fs[wf_function_def] >>
  drule ao_initial_inst_id_bound >> strip_tac >>

  qabbrev_tac `fn0 = fn with fn_blocks := MAP (\bb. bb with bb_instructions :=
    MAP ao_handle_offset_inst bb.bb_instructions) fn.fn_blocks` >>
  Cases_on `FOLDL (ao_visit (range_analyze fn) (ao_compute_fn_iszero_targets fn0))
    (fn0,s) (ao_places fn0)` >>
  rename1 `_ = (mid,s1)` >>
  `dst = ao_post_flip_cmp_function mid` by
    fs[ao_transform_function_supply_def, Abbr `fn0`] >>
  `EVERY (ao_guard ctx fn) (fn_insts mid)` by
    (mp_tac (Q.INST [`ctx` |-> `ctx`, `fn` |-> `fn`, `fn0` |-> `fn0`,
      `mid` |-> `mid`, `s` |-> `s`, `s1` |-> `s1`] ao_main_guards) >>
     simp[Abbr `fn0`]) >>
  `EVERY (\i. inst_wf i /\ inst_shape_ok_at ShapeO2 i) (fn_insts dst)` by
    (irule ao_transform_function_supply_inst_shape_o2 >>
     qexistsl_tac [`fn`,`s`,`t`] >> fs[EVERY_MEM] >> metis_tac[]) >>
  asm_simp_tac bool_ss [ao_post_cmp_function_insts, EVERY_MAP, combinTheory.o_DEF] >>
  simp_tac bool_ss [EVERY_MEM] >> qx_gen_tac `i` >> disch_tac >>
  mp_tac (Q.INST [`i` |-> `i`] ao_post_guard_inst) >> impl_tac
  >- (conj_tac
      >- (qpat_x_assum `EVERY (\i. inst_label_refs_ok_at _ _ i /\ _) (fn_insts mid)`
            (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
          disch_then (qspec_then `i` mp_tac) >> asm_simp_tac bool_ss []) >>
      qpat_x_assum `EVERY (\i. inst_wf i /\ _) (fn_insts dst)` mp_tac >>
      asm_simp_tac bool_ss [ao_post_cmp_function_insts, EVERY_MAP, combinTheory.o_DEF] >>
      simp_tac bool_ss [EVERY_MEM] >>
      disch_then (qspec_then `i` mp_tac) >> asm_simp_tac bool_ss []) >>
  simp[]
QED
