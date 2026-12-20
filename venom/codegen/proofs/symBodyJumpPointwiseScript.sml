(* Paired symbolic jump prefixes, independent of global function simulation. *)
Theory symBodyJumpPointwise
Ancestors
  symFrameControlOwn fnBlockBodyClasses fnBlockBodySteps
  fnBlockBodyHelpers contextCodegenRelProps fnBlockPlanStaticRegion
  fnPlanLineageEntryProduction codegenSymRel codegenSymOwnRel fnAliasStep
  frameRel contextCodegenRel codegenRel unitShapeDefs venomExecSemantics
  venomState venomInst asmSymBridge asmSymSem
  o2UnitShapeDefs codegenSymO2Mode codegenSymO2Rel codegenSymStaticAt asmSymTable asmSymTableProps
  symFnSimSpec symControlJumpOwn codegenO2Layout o2DataLabelRefs

Theorem sym_body_jmp_prefix_pointwise_at:
  body_plan_inv_reloc_at sh rpolicy unit cpl prog ctx lo o2pc i fn r liveness dfg cfg ch
    growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
    block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0 vs as
    ra pc_ret rest mem0 /\
  k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst /\
  inst.inst_opcode = JMP /\ step_inst fuel ctx inst vs = OK vs1 /\
  (if allow_own then label_flow_own_ok_at sh ctx else sh = ShapeO1 /\ label_flow_ok ctx) /\
  asm_static_wf_tbl prog /\
  (?target. inst.inst_operands = [Label target] /\ inst.inst_outputs = [] /\
    is_terminator inst.inst_opcode /\ MEM target (get_successors inst)) /\
  (!t. MEM t (get_successors inst) ==> MEM (AsmLabel t) prog) /\
  sym_frame_inv_own_at sh lo prog env own ctx cpl fn ret srest labs0 ps as ss ==>
  ?n as1 ss1 t off.
    0 < n /\ n <= LENGTH prog /\
    asm_steps lo o2pc prog n as = AsmOK as1 /\
    sym_steps_mode_at sh allow_own prog env own n ss = SymOK ss1 /\
    fn_frame_inv ctx cpl lo fn ra rest mem0 ps_after vs1 as1 /\
    sym_frame_inv_own_at sh lo prog env own ctx cpl fn ret srest labs0 ps_after as1 ss1 /\
    (!at. MEM at ps_after.ps_stack \/ at IN FDOM ps_after.ps_spilled ==>
      operand_val (frame_view fn ra vs1) lo at =
      operand_val (frame_view fn ra vs1) lo (normalize_operand dfg [] at)) /\
    is_terminator inst.inst_opcode /\ MEM t (get_successors inst) /\
    vs1 = jump_to t vs /\
    FLOOKUP lo t = SOME off /\ FLOOKUP o2pc off = SOME as1.as_pc
Proof
  strip_tac >> drule body_plan_inv_facts_at >> strip_tac >>
  drule_all body_plan_inv_inst_at >> strip_tac >>
  drule_all body_plan_inv_step_at >> strip_tac >>
  drule_all body_plan_inv_static_at >> strip_tac >>
  drule body_plan_inv_equiv_at >> disch_then drule >> disch_then drule >> strip_tac >>
  drule_all body_plan_terminator_last_reloc >> strip_tac >>
  drule_all body_plan_succ_placed_reloc >> strip_tac >>
  `MEM (AsmLabel target) prog` by metis_tac[] >>
  `pending_inventory_wf
    (MAP Var (input_vars_from bb.bb_label tbb.bb_instructions
      (live_vars_at liveness target 0))) ps` by metis_tac[] >>
  `!op at. MEM op (MAP Var (input_vars_from bb.bb_label tbb.bb_instructions
      (live_vars_at liveness target 0))) /\
      (MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled) /\ operand_equiv dfg op at ==>
      operand_val (frame_view fn ra vs) lo op = operand_val (frame_view fn ra vs) lo at` by
    (match_mp_tac mem_operand_equiv >> conj_tac
      >- metis_tac[pending_inventory_wf_owned] >> gvs[body_plan_inv_reloc_at_def]) >>
  `!off. MEM (SORestore off) (FST (restore_spilled_plan
      (MAP Var (input_vars_from bb.bb_label tbb.bb_instructions
        (live_vars_at liveness target 0))) ps)) ==> off < dimword (:256)` by
    (rpt strip_tac >> drule_all jmp_plan_restore_ops >> simp[]) >>
  qhdtm_assum `body_plan_inv_reloc_at`
    (strip_assume_tac o REWRITE_RULE [body_plan_inv_reloc_at_def]) >>
  `fn_shape_ok_at sh fn` by
    (Cases_on `sh` >> fs[unit_shape_ok_at_def, unit_shape_ok_def, listTheory.EVERY_MEM] >> metis_tac[]) >>
  `?n as1 ss1. 0 < n /\ n <= LENGTH prog /\
    asm_steps lo o2pc prog n as = AsmOK as1 /\
    fn_frame_inv ctx cpl lo fn ra rest mem0 ps' vs1 as1 /\
    as1.as_pc = tpc /\ vs1 = jump_to target vs /\
    sym_steps_mode_at sh allow_own prog env own n ss = SymOK ss1 /\
    sym_frame_inv_own_at sh lo prog env own ctx cpl fn ret srest labs0 ps' as1 ss1` by
    (irule (INST_TYPE [alpha |-> ``:cfg_analysis``] sym_jmp_frame_sim_deep_own_at) >> simp[] >>
     conj_tac >- metis_tac[] >>
     qexistsl [`spill_base`, `bb.bb_label`, `cfg`, `fuel`, `inst`,
       `bb_is_halting bb`, `liveness`,
       `k + 1 < LENGTH bb.bb_instructions /\
        is_terminator (EL (k + 1) bb.bb_instructions).inst_opcode`,
       `live_vars_at liveness bb.bb_label (k + 1)`, `ops`, `ps`] >>
     gvs[] >> metis_tac[]) >>
  `!at. MEM at ps'.ps_stack \/ at IN FDOM ps'.ps_spilled ==>
      operand_val (frame_view fn ra vs1) lo at =
      operand_val (frame_view fn ra vs1) lo (normalize_operand dfg [] at)` by
    ((match_mp_tac (INST_TYPE [alpha |-> ``:cfg_analysis``] alias_step_preserve) >>
     qexistsl [`fuel`, `ctx`, `liveness`, `cfg`, `inst`,
       `live_vars_at liveness bb.bb_label (k + 1)`, `bb_is_halting bb`,
       `k + 1 < LENGTH bb.bb_instructions /\
        is_terminator (EL (k + 1) bb.bb_instructions).inst_opcode`,
       `bb.bb_label`, `ps`, `ops`, `vs`] >> gvs[] >> (metis_tac[INST_TYPE [alpha |-> ``:cfg_analysis``] alias_step_preserve]))) >>
  qexistsl [`n`, `as1`, `ss1`, `target`, `toff`] >> gvs[] >> metis_tac[]
QED

Theorem sym_body_jnz_prefix_pointwise_at:
  body_plan_inv_reloc_at sh rpolicy unit cpl prog ctx lo o2pc i fn r liveness dfg cfg ch
    growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
    block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0 vs as
    ra pc_ret rest mem0 /\
  k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst /\
  inst.inst_opcode = JNZ /\ step_inst fuel ctx inst vs = OK vs1 /\
  (if allow_own then label_flow_own_ok_at sh ctx else sh = ShapeO1 /\ label_flow_ok ctx) /\
  asm_static_wf_tbl prog /\
  (?c l1 l2. inst.inst_operands = [c; Label l1; Label l2] /\
    inst.inst_outputs = [] /\ ~is_label_operand c /\
    is_terminator inst.inst_opcode /\ MEM c (compute_operands inst) /\
    MEM l1 (get_successors inst) /\ MEM l2 (get_successors inst)) /\
  (!c l1 l2. inst.inst_operands = [c; Label l1; Label l2] ==>
    eval_operand c vs = eval_operand c (frame_view fn ra vs)) /\
  (!t. MEM t (get_successors inst) ==> MEM (AsmLabel t) prog) /\
  sym_frame_inv_own_at sh lo prog env own ctx cpl fn ret srest labs0 ps as ss ==>
  ?n as1 ss1 t off.
    0 < n /\ n <= LENGTH prog /\
    asm_steps lo o2pc prog n as = AsmOK as1 /\
    sym_steps_mode_at sh allow_own prog env own n ss = SymOK ss1 /\
    fn_frame_inv ctx cpl lo fn ra rest mem0 ps_after vs1 as1 /\
    sym_frame_inv_own_at sh lo prog env own ctx cpl fn ret srest labs0 ps_after as1 ss1 /\
    (!at. MEM at ps_after.ps_stack \/ at IN FDOM ps_after.ps_spilled ==>
      operand_val (frame_view fn ra vs1) lo at =
      operand_val (frame_view fn ra vs1) lo (normalize_operand dfg [] at)) /\
    is_terminator inst.inst_opcode /\ MEM t (get_successors inst) /\
    vs1 = jump_to t vs /\
    FLOOKUP lo t = SOME off /\ FLOOKUP o2pc off = SOME as1.as_pc
Proof
  strip_tac >> drule body_plan_inv_facts_at >> strip_tac >>
  drule_all body_plan_inv_inst_at >> strip_tac >>
  drule_all body_plan_inv_step_at >> strip_tac >>
  drule_all body_plan_inv_static_at >> strip_tac >>
  drule body_plan_inv_equiv_at >> disch_then drule >> disch_then drule >> strip_tac >>
  `eval_operand c vs = operand_val (frame_view fn ra vs) lo c` by metis_tac[] >>
  drule_all body_plan_terminator_last_reloc >> strip_tac >>
  `?off1 pc1. FLOOKUP lo l1 = SOME off1 /\ off1 < dimword (:256) /\
    FLOOKUP o2pc off1 = SOME pc1 /\ MEM (AsmLabel l1) prog` by
    (qpat_assum `MEM l1 (get_successors inst)`
       (mp_then (Pat `MEM t (get_successors inst)`) mp_tac body_plan_succ_placed_reloc) >>
     disch_then drule >> simp[] >> strip_tac >>
     qexistsl [`toff`, `tpc`] >> simp[]) >>
  `?off2 pc2. FLOOKUP lo l2 = SOME off2 /\ off2 < dimword (:256) /\
    FLOOKUP o2pc off2 = SOME pc2 /\ MEM (AsmLabel l2) prog` by
    (qpat_assum `MEM l2 (get_successors inst)`
       (mp_then (Pat `MEM t (get_successors inst)`) mp_tac body_plan_succ_placed_reloc) >>
     disch_then drule >> simp[] >> strip_tac >>
     qexistsl [`toff`, `tpc`] >> simp[]) >>
  qhdtm_assum `body_plan_inv_reloc_at`
    (strip_assume_tac o REWRITE_RULE [body_plan_inv_reloc_at_def]) >>
  `fn_shape_ok_at sh fn` by
    (Cases_on `sh` >> fs[unit_shape_ok_at_def, unit_shape_ok_def, listTheory.EVERY_MEM] >> metis_tac[]) >>
  `?n as1 ss1. 0 < n /\ n <= LENGTH prog /\
    asm_steps lo o2pc prog n as = AsmOK as1 /\
    fn_frame_inv ctx cpl lo fn ra rest mem0 ps' vs1 as1 /\
    ((vs1 = jump_to l1 vs /\ as1.as_pc = pc1) \/
     (vs1 = jump_to l2 vs /\ as1.as_pc = pc2)) /\
    sym_steps_mode_at sh allow_own prog env own n ss = SymOK ss1 /\
    sym_frame_inv_own_at sh lo prog env own ctx cpl fn ret srest labs0 ps' as1 ss1` by
    (irule (INST_TYPE [alpha |-> ``:cfg_analysis``] sym_jnz_frame_sim_deep_own_at) >>
     simp[] >>
     conj_tac >- metis_tac[] >>
     qexistsl [`spill_base`, `bb.bb_label`, `cfg`, `c`, `fuel`, `inst`,
       `bb_is_halting bb`, `liveness`,
       `k + 1 < LENGTH bb.bb_instructions /\
        is_terminator (EL (k + 1) bb.bb_instructions).inst_opcode`,
       `live_vars_at liveness bb.bb_label (k + 1)`, `ops`, `ps`] >>
     gvs[] >> metis_tac[]) >>
  `!at. MEM at ps'.ps_stack \/ at IN FDOM ps'.ps_spilled ==>
      operand_val (frame_view fn ra vs1) lo at =
      operand_val (frame_view fn ra vs1) lo (normalize_operand dfg [] at)` by
    (match_mp_tac (INST_TYPE [alpha |-> ``:cfg_analysis``] alias_step_preserve) >>
     qexistsl [`fuel`, `ctx`, `liveness`, `cfg`, `inst`,
       `live_vars_at liveness bb.bb_label (k + 1)`, `bb_is_halting bb`,
       `k + 1 < LENGTH bb.bb_instructions /\
        is_terminator (EL (k + 1) bb.bb_instructions).inst_opcode`,
       `bb.bb_label`, `ps`, `ops`, `vs`] >> gvs[] >> metis_tac[]) >>
  qexistsl [`n`, `as1`, `ss1`] >> gvs[] >> metis_tac[]
QED

Theorem sym_body_jmp_prefix_pointwise:
  body_inv_reloc rpolicy unit cpl prog ctx lo o2pc i fn r liveness dfg cfg ch
    growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
    block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0 vs as Inv
    ra pc_ret rest mem0 /\
  k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst /\
  inst.inst_opcode = JMP /\ step_inst fuel ctx inst vs = OK vs1 /\
  (if allow_own then label_flow_own_ok ctx else label_flow_ok ctx) /\
  code_end_offset_ok Inv ctx /\
  sym_unit_static_ok unit /\ asm_static_wf prog /\
  (!l. MEM (AsmDataHeader l) prog ==> l IN FDOM env) /\
  asm_data_env_lo_ok lo prog env own /\ vs.vs_code = own /\
  (?target. inst.inst_operands = [Label target] /\ inst.inst_outputs = [] /\
    is_terminator inst.inst_opcode /\ MEM target (get_successors inst)) /\
  (!t. MEM t (get_successors inst) ==> MEM (AsmLabel t) prog) /\
  sym_frame_inv_own lo prog env own ctx cpl fn ret srest labs0 ps as ss ==>
  ?n as1 ss1 t off.
    asm_steps lo o2pc prog n as = AsmOK as1 /\
    sym_steps_mode allow_own prog env own n ss = SymOK ss1 /\
    fn_frame_inv ctx cpl lo fn ra rest mem0 ps_after vs1 as1 /\
    sym_frame_inv_own lo prog env own ctx cpl fn ret srest labs0 ps_after as1 ss1 /\
    (!at. MEM at ps_after.ps_stack \/ at IN FDOM ps_after.ps_spilled ==>
      operand_val (frame_view fn ra vs1) lo at =
      operand_val (frame_view fn ra vs1) lo (normalize_operand dfg [] at)) /\
    is_terminator inst.inst_opcode /\ MEM t (get_successors inst) /\
    vs1 = jump_to t vs /\
    FLOOKUP lo t = SOME off /\ FLOOKUP o2pc off = SOME as1.as_pc
Proof
  pure_rewrite_tac[body_inv_reloc_o1_alias_def, body_inv_reloc_at_def] >> disch_then assume_tac >>
  rpt (qpat_x_assum `_ /\ _` (CONJUNCTS_THEN assume_tac)) >>
  drule_then assume_tac asm_static_wf_tbl_of_wf >>
  mp_tac (Q.INST [`sh` |-> `ShapeO1`] sym_body_jmp_prefix_pointwise_at) >>
  pure_rewrite_tac[sym_steps_mode_at_o1, label_flow_own_ok_at_o1, sym_unit_static_ok_at_o1,
    code_end_offset_ok_at_o1, GSYM sym_frame_inv_own_o1_def, REFL_CLAUSE, AND_CLAUSES] >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`n`, `out`, `sout`, `tgt`, `off`]
    (assume_tac o CONJUNCT2 o CONJUNCT2)) >>
  qexistsl_tac [`n`, `out`, `sout`, `tgt`, `off`] >> first_assum ACCEPT_TAC
QED

Theorem sym_body_jnz_prefix_pointwise:
  body_inv_reloc rpolicy unit cpl prog ctx lo o2pc i fn r liveness dfg cfg ch
    growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
    block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0 vs as Inv
    ra pc_ret rest mem0 /\
  k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst /\
  inst.inst_opcode = JNZ /\ step_inst fuel ctx inst vs = OK vs1 /\
  (if allow_own then label_flow_own_ok ctx else label_flow_ok ctx) /\
  code_end_offset_ok Inv ctx /\
  sym_unit_static_ok unit /\ asm_static_wf prog /\
  (!l. MEM (AsmDataHeader l) prog ==> l IN FDOM env) /\
  asm_data_env_lo_ok lo prog env own /\ vs.vs_code = own /\
  (?c l1 l2. inst.inst_operands = [c; Label l1; Label l2] /\
    inst.inst_outputs = [] /\ ~is_label_operand c /\
    is_terminator inst.inst_opcode /\ MEM c (compute_operands inst) /\
    MEM l1 (get_successors inst) /\ MEM l2 (get_successors inst)) /\
  (!c l1 l2. inst.inst_operands = [c; Label l1; Label l2] ==>
    eval_operand c vs = eval_operand c (frame_view fn ra vs)) /\
  (!t. MEM t (get_successors inst) ==> MEM (AsmLabel t) prog) /\
  sym_frame_inv_own lo prog env own ctx cpl fn ret srest labs0 ps as ss ==>
  ?n as1 ss1 t off.
    asm_steps lo o2pc prog n as = AsmOK as1 /\
    sym_steps_mode allow_own prog env own n ss = SymOK ss1 /\
    fn_frame_inv ctx cpl lo fn ra rest mem0 ps_after vs1 as1 /\
    sym_frame_inv_own lo prog env own ctx cpl fn ret srest labs0 ps_after as1 ss1 /\
    (!at. MEM at ps_after.ps_stack \/ at IN FDOM ps_after.ps_spilled ==>
      operand_val (frame_view fn ra vs1) lo at =
      operand_val (frame_view fn ra vs1) lo (normalize_operand dfg [] at)) /\
    is_terminator inst.inst_opcode /\ MEM t (get_successors inst) /\
    vs1 = jump_to t vs /\
    FLOOKUP lo t = SOME off /\ FLOOKUP o2pc off = SOME as1.as_pc
Proof
  pure_rewrite_tac[body_inv_reloc_o1_alias_def, body_inv_reloc_at_def] >> disch_then assume_tac >>
  rpt (qpat_x_assum `_ /\ _` (CONJUNCTS_THEN assume_tac)) >>
  drule_then assume_tac asm_static_wf_tbl_of_wf >>
  mp_tac (Q.INST [`sh` |-> `ShapeO1`] sym_body_jnz_prefix_pointwise_at) >>
  pure_rewrite_tac[sym_steps_mode_at_o1, label_flow_own_ok_at_o1, sym_unit_static_ok_at_o1,
    code_end_offset_ok_at_o1, GSYM sym_frame_inv_own_o1_def, REFL_CLAUSE, AND_CLAUSES] >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`n`, `out`, `sout`, `tgt`, `off`]
    (assume_tac o CONJUNCT2 o CONJUNCT2)) >>
  qexistsl_tac [`n`, `out`, `sout`, `tgt`, `off`] >> first_assum ACCEPT_TAC
QED

Theorem body_plan_symbolic_djmp_step_own:
  body_plan_inv_reloc_at sh rpolicy unit cpl prog ctx lo o2pc i fn r liveness dfg cfg ch
      growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
      block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0 vs as
      ra pc_ret rest mem0 /\
  k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst /\
  inst.inst_opcode = DJMP /\ step_inst fuel ctx inst vs = OK vs1 /\
  focus_s7_symbolic_context_own_at sh allow_own unit prog /\
  sym_frame_inv_own_at sh lo prog env own ctx cpl fn ret srest labs0 ps as ss /\
  (!l. MEM (AsmDataHeader l) prog ==> l IN FDOM env) ==>
  ?target n as1 off ss1.
    0 < n /\ vs1 = jump_to target vs /\ MEM target (get_successors inst) /\
    asm_steps lo o2pc prog n as = AsmOK as1 /\
    fn_frame_inv ctx cpl lo fn ra rest mem0 ps_after vs1 as1 /\
    (!at. MEM at ps_after.ps_stack \/ at IN FDOM ps_after.ps_spilled ==>
       operand_val (frame_view fn ra vs1) lo at =
       operand_val (frame_view fn ra vs1) lo (normalize_operand dfg [] at)) /\
    FLOOKUP lo target = SOME off /\ FLOOKUP o2pc off = SOME as1.as_pc /\
    sym_steps_mode_at sh allow_own prog env own n ss = SymOK ss1 /\
    sym_frame_inv_own_at sh lo prog env own ctx cpl fn ret srest labs0 ps_after as1 ss1 /\
    n <= LENGTH prog
Proof
  strip_tac >> drule_all body_plan_djmp_ready_reloc >> strip_tac >>
  fs[focus_s7_symbolic_context_own_at_def, unit_data_refs_ok_def] >>
  `!l. MEM l tgts ==> MEM (AsmLabel l) prog /\
     ?h k. MEM (h,k,l) (data_label_slots "" 0 (FILTER is_data_inst prog)) /\ h IN FDOM env` by
    (gen_tac >> strip_tac >>
     `ctx_djmp_listed unit.cu_context l` by
       (simp[ctx_djmp_listed_def] >>
        qexistsl_tac [`fn`, `inst`, `sel`, `MAP Label tgts`] >>
         simp[listTheory.MEM_MAP] >> metis_tac[]) >>
     `MEM l (unit_data_label_refs unit)` by
       (qpat_x_assum `!l. ctx_djmp_listed _ l ==> _` drule >>
        simp[venomCompilerWfTheory.unit_data_label_refs_def]) >>
     conj_tac >- (first_x_assum irule >> simp[]) >>
     drule_all_then ACCEPT_TAC djmp_listed_slot_in_env) >>
  qspecl_then
    [`fuel`, `ctx`, `cpl`, `lo`, `o2pc`, `prog`, `liveness`, `dfg`, `cfg`,
     `fn`, `inst`, `live_vars_at liveness bb.bb_label (k + 1)`, `bb_is_halting bb`,
     `k + 1 < LENGTH bb.bb_instructions /\
       is_terminator (EL (k + 1) bb.bb_instructions).inst_opcode`,
     `bb.bb_label`, `spill_base`, `ps`, `vs`, `as`, `rest_ops`, `ps_after`,
     `r`, `ra`, `rest`, `mem0`, `sel`, `tgts`]
    (mp_tac o Q.INST [`vs'` |-> `vs1`]) sym_djmp_frame_sim_deep_own >>
  asm_rewrite_tac[] >>
  impl_tac >- (gvs[] >> metis_tac[]) >>
  strip_tac >>
  rename1 `sym_steps_mode_at ShapeO2 T prog env own steps ss = SymOK next_ss` >>
  rename1 `asm_steps lo o2pc prog steps as = AsmOK next_as` >>
  rename1 `vs1 = jump_to dest vs` >>
  rename1 `FLOOKUP lo dest = SOME dest_offset` >>
  qexistsl_tac [`dest`, `steps`, `next_as`, `dest_offset`, `next_ss`] >> gvs[] >>
  metis_tac[asmSemTheory.asm_block_at_length]
QED
