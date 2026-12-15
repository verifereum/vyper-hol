(* Ordinary and GAS body prefixes at supplied offsets and fixed own code. *)
Theory symBodyOrdinaryOwn
Ancestors
  decodeReadGuard frameRel
  symFrameInstOwn symFrameControlDischargeOwn fnBlockBodySteps codegenSymRel
  codegenSymOwnRel unitShapeDefs stackPlanGen planExec venomInst
  decodeAbortDefs[qualified]

Theorem sym_body_ordinary_ok_own_kernel:
  !allow_own own fuel rpolicy unit cpl prog ctx lo o2pc i fn r liveness dfg cfg ch growth
   spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs block_ops
   ps_dfs_after ps_after prefix_ops rest_ops k ps pc0 vs as Inv ra pc_ret
   rest mem0 inst vs1 env ret srest labs0 ss.
  body_inv_reloc rpolicy unit cpl prog ctx lo o2pc i fn r liveness dfg cfg ch
    growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
    block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0 vs as Inv
    ra pc_ret rest mem0 /\
  k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst /\
  inst.inst_opcode <> INVOKE /\ inst.inst_opcode <> GAS /\
  ~is_terminator inst.inst_opcode /\ (!j. ~revert_forward_pair bb k j) /\
  (decode_read_at fn inst vs ==>
   EVERY (\(off,len). len = 0 \/ off + len <= cpl.cp_max_static_eom \/
                     w2n vs.vs_initial_fmp <= off)
     (inst_mem_ranges inst vs)) /\
  LENGTH (compute_operands inst) <= 16 /\
  (inst.inst_opcode = LOG ==>
     ?tc args. inst.inst_operands = Lit tc :: args /\ w2n tc <= 4) /\
  step_inst fuel ctx inst vs = OK vs1 /\
  (if allow_own then label_flow_own_ok ctx else label_flow_ok ctx) /\
  code_end_offset_ok Inv ctx /\ sym_unit_static_ok unit /\
  asm_static_wf prog /\ (!l. MEM (AsmDataHeader l) prog ==> l IN FDOM env) /\
  asm_data_env_lo_ok lo prog env own /\ vs.vs_code = own /\
  sym_data_label prog env "code_end" /\
  (MEM (Label "runtime_begin") inst.inst_operands ==>
    sym_data_label prog env "runtime_begin") /\
  sym_frame_inv_own lo prog env own ctx cpl fn ret srest labs0 ps as ss ==>
  ?ops ps' rest' n as1 ss1.
    generate_inst_plan liveness dfg cfg fn inst
      (live_vars_at liveness bb.bb_label (k + 1)) (bb_is_halting bb)
      (k + 1 < LENGTH bb.bb_instructions /\
       is_terminator (EL (k + 1) bb.bb_instructions).inst_opcode)
      bb.bb_label ps = SOME (ops, ps') /\
    generate_block_insts_plan liveness dfg cfg fn bb.bb_label
      (bb_is_halting bb) (LENGTH (get_params bb.bb_instructions))
      (LENGTH bb.bb_instructions)
      (SUC k - LENGTH (get_params bb.bb_instructions))
      (DROP (SUC k - LENGTH (get_params bb.bb_instructions)) (non_param_insts bb))
      ps' = SOME (rest', ps_after) /\
    rest_ops = ops ++ rest' /\
    asm_steps lo o2pc prog n as = AsmOK as1 /\
    fn_frame_inv ctx cpl lo fn ra rest mem0 ps' vs1 as1 /\
    as1.as_pc = as.as_pc + LENGTH (execute_plan cpl.cp_initial_fmp ops) /\
    sym_steps_mode allow_own prog env own n ss = SymOK ss1 /\
    sym_frame_inv_own lo prog env own ctx cpl fn ret srest labs0 ps' as1 ss1
Proof
  rpt gen_tac >> strip_tac >>
  drule body_inv_facts_reloc >> strip_tac >>
  drule_all body_inv_inst_reloc >> strip_tac >>
  drule_all body_inv_step_reloc >> strip_tac >>
  drule_all body_inv_static_reloc >> strip_tac >>
  drule body_inv_equiv_reloc >> disch_then drule >> disch_then drule >> strip_tac >>
  drule_all body_inv_not_in_rf_reloc >> strip_tac >>
  drule_all body_inv_memory_reloc >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `generate_context_plan ctx = SOME cpl /\
   n2w cpl.cp_initial_fmp = vs.vs_initial_fmp` by
    fs[body_inv_reloc_def, fn_frame_inv_def] >>
  drule_all decode_read_guard_disjoint >> strip_tac >>
  `!e. step_inst fuel ctx inst vs <> Error e` by simp[] >>
  drule body_inv_label_resolve_reloc >> disch_then drule >> disch_then drule >>
  disch_then drule >> disch_then drule >> strip_tac >>
  qhdtm_assum `body_inv_reloc`
    (strip_assume_tac o REWRITE_RULE [body_inv_reloc_def]) >>
  `fn_shape_ok fn` by
    (gvs[unit_shape_ok_def, listTheory.EVERY_MEM] >> metis_tac[]) >>
  `(inst.inst_opcode = CODESIZE ==> allow_own)` by
    (Cases_on `allow_own` >> gvs[] >> metis_tac[symEmitSimTheory.label_flow_inst_not_codesize]) >>
  `!dst x sz w off. inst.inst_opcode = CODECOPY /\
    inst.inst_operands = [dst; Var x; sz] /\ code_end_var fn x /\
    eval_operand (Var x) vs = SOME w /\ FLOOKUP lo "code_end" = SOME off ==>
    w2n (w - n2w off) < dimword (:256) DIV 2` by
    (rpt strip_tac >>
     `FLOOKUP vs.vs_labels "code_end" = SOME (n2w off)` by simp[] >>
     metis_tac[code_end_offset_ok_def]) >>
  qexistsl_tac [`ops`, `ps'`, `rest'`] >>
  qhdtm_assum `generate_inst_plan` (fn th => simp_tac bool_ss [th]) >>
  qpat_assum `generate_block_insts_plan _ _ _ _ _ _ _ _ _ _ ps' = SOME (rest', ps_after)`
    (fn th => simp_tac bool_ss [th]) >>
  qpat_assum `rest_ops = ops ++ rest'` (fn th => simp_tac bool_ss [th]) >>
  irule (INST_TYPE [alpha |-> ``:cfg_analysis``] sym_inst_frame_sim_deep_own) >>
  asm_simp_tac bool_ss [] >>
  conj_tac >- (qexists_tac `r` >> asm_simp_tac bool_ss []) >>
  fs[] >>
  qhdtm_assum `generate_inst_plan` (irule_at Any) >>
  qhdtm_assum `step_inst` (irule_at Any) >>
  qexists_tac `spill_base` >> gvs[] >> metis_tac[]
QED

Theorem sym_body_gas_ok_own_kernel:
  body_inv_reloc rpolicy unit cpl prog ctx lo o2pc i fn r liveness dfg cfg ch
    growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
    block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0 vs as Inv
    ra pc_ret rest mem0 /\
  k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst /\
  inst.inst_opcode = GAS /\ (!j. ~revert_forward_pair bb k j) /\
  LENGTH (compute_operands inst) <= 16 /\
  step_inst fuel ctx inst vs = OK vs1 /\
  (if allow_own then label_flow_own_ok ctx else label_flow_ok ctx) /\
  asm_static_wf prog /\ asm_data_env_lo_ok lo prog env own /\ vs.vs_code = own /\
  sym_frame_inv_own lo prog env own ctx cpl fn ret srest labs0 ps as ss ==>
  ?ops ps' rest' n as1 ss1.
    generate_inst_plan liveness dfg cfg fn inst
      (live_vars_at liveness bb.bb_label (k + 1)) (bb_is_halting bb)
      (k + 1 < LENGTH bb.bb_instructions /\
       is_terminator (EL (k + 1) bb.bb_instructions).inst_opcode)
      bb.bb_label ps = SOME (ops, ps') /\
    generate_block_insts_plan liveness dfg cfg fn bb.bb_label
      (bb_is_halting bb) (LENGTH (get_params bb.bb_instructions))
      (LENGTH bb.bb_instructions)
      (SUC k - LENGTH (get_params bb.bb_instructions))
      (DROP (SUC k - LENGTH (get_params bb.bb_instructions)) (non_param_insts bb))
      ps' = SOME (rest', ps_after) /\
    rest_ops = ops ++ rest' /\
    asm_steps lo o2pc prog n as = AsmOK as1 /\
    fn_frame_inv ctx cpl lo fn ra rest mem0 ps' vs1 as1 /\
    as1.as_pc = as.as_pc + LENGTH (execute_plan cpl.cp_initial_fmp ops) /\
    sym_steps_mode allow_own prog env own n ss = SymOK ss1 /\
    sym_frame_inv_own lo prog env own ctx cpl fn ret srest labs0 ps' as1 ss1
Proof
  strip_tac >>
  `inst.inst_opcode <> INVOKE` by simp[] >>
  drule body_inv_facts_reloc >> strip_tac >>
  drule_all body_inv_inst_reloc >> strip_tac >>
  drule_all body_inv_step_reloc >> strip_tac >>
  drule_all body_inv_static_reloc >> strip_tac >>
  drule_all body_inv_not_in_rf_reloc >> strip_tac >>
  `~decode_read_at fn inst vs` by
    (strip_tac >> drule decodeAbortDefsTheory.decode_read_at_opcode >> simp[]) >>
  drule_all_then
    (strip_assume_tac o REWRITE_RULE [ASSUME ``~decode_read_at fn inst vs``])
    body_inv_memory_reloc >>
  `!e. step_inst fuel ctx inst vs <> Error e` by simp[] >>
  drule body_inv_label_resolve_reloc >> disch_then drule >> disch_then drule >>
  disch_then drule >> disch_then drule >> strip_tac >>
  qhdtm_assum `body_inv_reloc`
    (strip_assume_tac o REWRITE_RULE [body_inv_reloc_def]) >>
  `fn_shape_ok fn` by
    (gvs[unit_shape_ok_def, listTheory.EVERY_MEM] >> metis_tac[]) >>
  `context_spill_step_safe cpl vs vs1` by metis_tac[] >>
  qexistsl_tac [`ops`, `ps'`, `rest'`] >>
  qhdtm_assum `generate_inst_plan` (fn th => simp_tac bool_ss [th]) >>
  qpat_assum `generate_block_insts_plan _ _ _ _ _ _ _ _ _ _ ps' = SOME (rest', ps_after)`
    (fn th => simp_tac bool_ss [th]) >>
  qpat_assum `rest_ops = ops ++ rest'` (fn th => simp_tac bool_ss [th]) >>
  irule (INST_TYPE [alpha |-> ``:cfg_analysis``] sym_gas_frame_sim_deep_own) >>
  asm_simp_tac bool_ss [] >>
  conj_tac >- (qexists_tac `r` >> asm_simp_tac bool_ss []) >>
  fs[] >>
  qhdtm_assum `generate_inst_plan` (irule_at Any) >>
  qhdtm_assum `step_inst` (irule_at Any) >>
  qexists_tac `spill_base` >> gvs[is_terminator_def] >> metis_tac[]
QED
