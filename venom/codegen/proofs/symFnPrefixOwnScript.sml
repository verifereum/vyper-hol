(* Body-independent relocated symbolic function-prefix boundaries. *)
Theory symFnPrefixOwn
Ancestors
  symFrameBoundaryOwn symFrameBoundary codegenSymRel fnBlockStepHelpers
  fnPlanLineageEntryProduction asmSymBridge asmSymSem frameRel
  contextCodegenRel codegenRel venomExecSemantics venomState planExec stackOpSim
  symShuffleSim codegenSymO2Rel codegenSymO2Mode codegenSymStaticAt fnPlanPlaceRevertPostamble
  o2UnitShapeDefs asmSymTable codeJumpMap
Libs
  prefixContractLib

val _ = Theory.add_ML_dependency "prefixContractLib";
val _ = Parse.hide "base";
val _ = Parse.hide "body";

Theorem sym_frame_inv_cleanup_fields_own_at:
  !sh lo prog env own ctx cp fn ret srest labs0 ps h promised as ss.
    sym_frame_inv_own_at sh lo prog env own ctx cp fn ret srest labs0
      (ps with <| ps_cleanup_height := h; ps_cleanup_promised := promised |>)
      as ss <=>
    sym_frame_inv_own_at sh lo prog env own ctx cp fn ret srest labs0 ps as ss
Proof
  simp[sym_frame_inv_own_at_def, sym_kinds_ok_at_def]
QED

Theorem sym_label_block_steps_own_at:
  !sh allow_own own lo o2pc prog as fmp lbl ops env ctx cp fn ret srest labs0 ps ss.
    asm_block_at prog as.as_pc (execute_plan fmp (SOLabel lbl :: ops)) /\
    sym_frame_inv_own_at sh lo prog env own ctx cp fn ret srest labs0 ps as ss ==>
    asm_steps lo o2pc prog 1 as = AsmOK (as with as_pc := as.as_pc + 1) /\
    sym_steps_mode_at sh allow_own prog env own 1 ss =
      SymOK (ss with sym_base := ss.sym_base with as_pc := as.as_pc + 1) /\
    sym_frame_inv_own_at sh lo prog env own ctx cp fn ret srest labs0 ps
      (as with as_pc := as.as_pc + 1)
      (ss with sym_base := ss.sym_base with as_pc := as.as_pc + 1) /\
    asm_block_at prog (as.as_pc + 1) (execute_plan fmp ops)
Proof
  rpt gen_tac >> strip_tac >> drule label_block_steps >> strip_tac >> simp[] >>
  Cases_on `sh` >>
  gvs[sym_frame_inv_own_at_def, asm_sym_rel_own_at_def, asm_sym_rel_own_def] >>
  gvs[execute_plan_def, exec_stack_op_def, asm_block_at_cons] >>
  (conj_tac
   >- ((irule sym_steps_mode_ok ORELSE irule sym_steps_at_from_canonical) >>
       CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [numLib.num_CONV ``1:num``])) >>
       simp[asmSpliceTheory.sym_steps_def, sym_step_def, sym_lift_def,
            asmSemTheory.asm_step_def, asmSemTheory.asm_next_def,
            sym_state_component_equality]) >>
   simp[sym_kinds_ok_at_def, sym_kinds_ok_def] >>
   gvs[sym_kinds_ok_at_def, sym_kinds_ok_def] >> metis_tac[])
QED

Theorem sym_block_prefix_step_exact_own_at:
  !sh allow_own own ctx cp lo o2pc prog liveness dfg cfg ch growth spill_base lbl_ctr fn bb
   pred ps_l h promised vs as s_phi clean_ops ps2 ops ps3 r ra rest mem0
   env ret srest labs0 ss.
    code_jump_map_ok prog lo o2pc /\
    liveness = liveness_analyze fn /\ dfg = dfg_build_function fn /\
    cfg = cfg_analyze fn /\
    codegen_ready_fn fn /\ retpc_shape_ok fn /\ opaque_use_ok fn /\
    lookup_block vs.vs_current_bb fn.fn_blocks = SOME bb /\
    bb <> HD fn.fn_blocks /\ vs.vs_prev_bb = SOME pred /\
    lineage_entry liveness dfg cfg fn
      (init_cleanup_plan_state ch growth spill_base lbl_ctr)
      pred bb.bb_label ps_l /\
    generated_plan_state_wf_marked spill_base ps_l /\
    (!op v. (MEM op ps_l.ps_stack \/ op IN FDOM ps_l.ps_spilled) /\
       ~MEM op (FLAT (MAP (\inst. inst.inst_operands)
                       (collect_phis bb.bb_instructions))) /\
       (op = Var v \/ normalize_operand dfg [] op = Var v) ==>
       ~MEM v (FLAT (MAP (\inst. inst.inst_outputs) bb.bb_instructions))) /\
    (LENGTH (cfg_preds_of cfg bb.bb_label) <= 1 ==>
     !op v. (MEM op ps_l.ps_stack \/ op IN FDOM ps_l.ps_spilled) /\
            (op = Var v \/ normalize_operand dfg [] op = Var v) ==>
            ~MEM v (FLAT (MAP (\inst. inst.inst_outputs) bb.bb_instructions))) /\
    MEM r cp.cp_regions /\ r.sr_fn_name = fn.fn_name /\
    r.sr_spill_base <= ps3.ps_alloc.sa_spill_base /\
    ps3.ps_alloc.sa_next_offset <= r.sr_spill_end /\
    (!off. MEM (SOSpill off) (clean_ops ++ ops) \/
           MEM (SORestore off) (clean_ops ++ ops) ==> off < dimword (:256)) /\
    (!at. MEM at ps_l.ps_stack \/ at IN FDOM ps_l.ps_spilled ==>
       operand_val (frame_view fn ra vs) lo at =
       operand_val (frame_view fn ra vs) lo (normalize_operand dfg [] at)) /\
    fn_frame_inv ctx cp lo fn ra rest mem0 ps_l vs as /\
    eval_phis vs bb.bb_instructions = OK s_phi /\
    non_param_insts bb = bb.bb_instructions /\
    (if LENGTH (cfg_preds_of cfg bb.bb_label) = 1
     then clean_stack_plan liveness cfg fn bb
            (ps_l with <| ps_cleanup_height := h; ps_cleanup_promised := promised |>)
     else ([], ps_l with <| ps_cleanup_height := h;
                            ps_cleanup_promised := promised |>)) =
      (clean_ops, ps2) /\
    generate_block_insts_plan liveness dfg cfg fn bb.bb_label
      (bb_is_halting bb) (LENGTH (get_params bb.bb_instructions))
      (LENGTH bb.bb_instructions) 0 (non_param_insts bb) ps2 = SOME (ops, ps3) /\
    asm_block_at prog as.as_pc (execute_plan cp.cp_initial_fmp (clean_ops ++ ops)) /\
    MEM fn ctx.ctx_functions /\ fn_shape_ok_at sh fn /\ label_flow_own_ok_at sh ctx /\
    asm_static_wf_tbl prog /\
    sym_frame_inv_own_at sh lo prog env own ctx cp fn ret srest labs0 ps_l as ss ==>
    ?phi_ops ps1 body_ops n as' ss'.
      ops = phi_ops ++ body_ops /\
      generate_block_insts_prefix liveness dfg cfg fn bb.bb_label
        (bb_is_halting bb) (LENGTH (get_params bb.bb_instructions))
        (LENGTH bb.bb_instructions) 0 (phi_prefix_length bb.bb_instructions)
        (non_param_insts bb) ps2 = SOME (phi_ops, ps1) /\
      generate_block_insts_plan liveness dfg cfg fn bb.bb_label
        (bb_is_halting bb) (LENGTH (get_params bb.bb_instructions))
        (LENGTH bb.bb_instructions) (phi_prefix_length bb.bb_instructions)
        (DROP (phi_prefix_length bb.bb_instructions) (non_param_insts bb))
        ps1 = SOME (body_ops, ps3) /\
      asm_steps lo o2pc prog n as = AsmOK as' /\
      as'.as_pc = as.as_pc +
        LENGTH (execute_plan cp.cp_initial_fmp (clean_ops ++ phi_ops)) /\
      fn_frame_inv ctx cp lo fn ra rest mem0 ps1
        (s_phi with vs_inst_idx := phi_prefix_length bb.bb_instructions) as' /\
      (!at. MEM at ps1.ps_stack \/ at IN FDOM ps1.ps_spilled ==>
         operand_val (frame_view fn ra s_phi) lo at =
         operand_val (frame_view fn ra s_phi) lo (normalize_operand dfg [] at)) /\
      sym_steps_mode_at sh allow_own prog env own n ss = SymOK ss' /\
      sym_frame_inv_own_at sh lo prog env own ctx cp fn ret srest labs0 ps1 as' ss' /\
      n = LENGTH (execute_plan cp.cp_initial_fmp (clean_ops ++ phi_ops))
Proof
  rpt gen_tac >> strip_tac >>
  drule take_drop_phi_prefix >> strip_tac >>
  Cases_on `LENGTH (cfg_preds_of cfg bb.bb_label) = 1`
  >- suspend "single"
  >> suspend "join"
QED

Resume sym_block_prefix_step_exact_own_at[single]:
  qpat_assum `LENGTH (TAKE _ _) = _` (fn len =>
  prefix_contract_tac REWRITE_RULE irule
    [`ps` |-> `ps_l with <|ps_cleanup_height := h; ps_cleanup_promised := promised|>`,
     `base:num` |-> `spill_base:num`,
     `phis:instruction list` |-> `TAKE (phi_prefix_length bb.bb_instructions) (non_param_insts bb)`,
     `body:instruction list` |-> `DROP (phi_prefix_length bb.bb_instructions) (non_param_insts bb)`]
    [len, listTheory.TAKE_DROP, stackPlanTypesTheory.plan_state_accfupds,
     combinTheory.K_THM, fnPlanPrefixTheory.wf_marked_cleanup_fields,
     fn_frame_inv_cleanup_fields, sym_frame_inv_cleanup_fields_own_at]
    sym_single_pred_prefix_frame_sim_exact_own_at) >> simp[] >>
  conj_tac >- gvs[listTheory.MEM_APPEND] >>
  conj_tac >- metis_tac[] >>
  qexistsl_tac [`ch`, `growth`, `h`, `lbl_ctr`, `pred`, `promised`, `ps_l`, `spill_base`, `vs`] >>
  gvs[] >> metis_tac[]
QED

Resume sym_block_prefix_step_exact_own_at[join]:
  gvs[] >>
  qpat_assum `non_param_insts _ = _` (fn np =>
  prefix_contract_tac (SRULE o cons listTheory.TAKE_DROP)
    (drule_at (Pat `generate_block_insts_plan _ _ _ _ _ _ _ _ _ _ _ = _`))
    [`ps` |-> `ps_l with <|ps_cleanup_height := h; ps_cleanup_promised := promised|>`,
     `base:num` |-> `spill_base:num`,
     `phis:instruction list` |-> `TAKE (phi_prefix_length bb.bb_instructions) (non_param_insts bb)`,
     `body:instruction list` |-> `DROP (phi_prefix_length bb.bb_instructions) (non_param_insts bb)`]
    [np, stackPlanTypesTheory.plan_state_accfupds, combinTheory.K_THM,
     fnPlanPrefixTheory.wf_marked_cleanup_fields,
     fn_frame_inv_cleanup_fields, sym_frame_inv_cleanup_fields_own_at]
    sym_phi_prefix_frame_sim_exact_own_at) >>
  disch_then (drule_at (Pat `sym_frame_inv_own_at sh _ _ _ _ _ _ _ _ _ _ _ _`)) >>
  disch_then (drule_at (Pat `fn_frame_inv _ _ _ _ _ _ _ _ _ _`)) >>
  disch_then (drule_at (Pat `lineage_entry _ _ _ _ _ _ _ _`)) >>
  disch_then (drule_at (Pat `MEM _ _.cp_regions`)) >>
  disch_then (qspecl_then [`s_phi`, `o2pc`, `allow_own`] mp_tac) >> simp[] >>
  impl_tac >- (pure_asm_rewrite_tac[] >> simp[]) >>
  strip_tac >> qexistsl_tac [`phi_ops`, `ps1`, `body_ops`, `as'`, `ss'`] >>
  pure_asm_rewrite_tac[] >> simp[]
QED

Finalise sym_block_prefix_step_exact_own_at

Theorem sym_block_prefix_step_exact_own:
  !allow_own own ctx cp lo o2pc prog liveness dfg cfg ch growth spill_base lbl_ctr fn bb
   pred ps_l h promised vs as s_phi clean_ops ps2 ops ps3 r ra rest mem0
   env ret srest labs0 ss.
    code_labels_agree prog lo /\
    o2pc = build_offset_to_pc prog /\
    liveness = liveness_analyze fn /\ dfg = dfg_build_function fn /\
    cfg = cfg_analyze fn /\
    codegen_ready_fn fn /\ retpc_shape_ok fn /\ opaque_use_ok fn /\
    lookup_block vs.vs_current_bb fn.fn_blocks = SOME bb /\
    bb <> HD fn.fn_blocks /\ vs.vs_prev_bb = SOME pred /\
    lineage_entry liveness dfg cfg fn
      (init_cleanup_plan_state ch growth spill_base lbl_ctr)
      pred bb.bb_label ps_l /\
    generated_plan_state_wf_marked spill_base ps_l /\
    (!op v. (MEM op ps_l.ps_stack \/ op IN FDOM ps_l.ps_spilled) /\
       ~MEM op (FLAT (MAP (\inst. inst.inst_operands)
                       (collect_phis bb.bb_instructions))) /\
       (op = Var v \/ normalize_operand dfg [] op = Var v) ==>
       ~MEM v (FLAT (MAP (\inst. inst.inst_outputs) bb.bb_instructions))) /\
    (LENGTH (cfg_preds_of cfg bb.bb_label) <= 1 ==>
     !op v. (MEM op ps_l.ps_stack \/ op IN FDOM ps_l.ps_spilled) /\
            (op = Var v \/ normalize_operand dfg [] op = Var v) ==>
            ~MEM v (FLAT (MAP (\inst. inst.inst_outputs) bb.bb_instructions))) /\
    MEM r cp.cp_regions /\ r.sr_fn_name = fn.fn_name /\
    r.sr_spill_base <= ps3.ps_alloc.sa_spill_base /\
    ps3.ps_alloc.sa_next_offset <= r.sr_spill_end /\
    (!off. MEM (SOSpill off) (clean_ops ++ ops) \/
           MEM (SORestore off) (clean_ops ++ ops) ==> off < dimword (:256)) /\
    (!at. MEM at ps_l.ps_stack \/ at IN FDOM ps_l.ps_spilled ==>
       operand_val (frame_view fn ra vs) lo at =
       operand_val (frame_view fn ra vs) lo (normalize_operand dfg [] at)) /\
    fn_frame_inv ctx cp lo fn ra rest mem0 ps_l vs as /\
    eval_phis vs bb.bb_instructions = OK s_phi /\
    non_param_insts bb = bb.bb_instructions /\
    (if LENGTH (cfg_preds_of cfg bb.bb_label) = 1
     then clean_stack_plan liveness cfg fn bb
            (ps_l with <| ps_cleanup_height := h; ps_cleanup_promised := promised |>)
     else ([], ps_l with <| ps_cleanup_height := h;
                            ps_cleanup_promised := promised |>)) =
      (clean_ops, ps2) /\
    generate_block_insts_plan liveness dfg cfg fn bb.bb_label
      (bb_is_halting bb) (LENGTH (get_params bb.bb_instructions))
      (LENGTH bb.bb_instructions) 0 (non_param_insts bb) ps2 = SOME (ops, ps3) /\
    asm_block_at prog as.as_pc (execute_plan cp.cp_initial_fmp (clean_ops ++ ops)) /\
    MEM fn ctx.ctx_functions /\ fn_shape_ok fn /\ label_flow_own_ok ctx /\
    asm_static_wf prog /\
    sym_frame_inv_own lo prog env own ctx cp fn ret srest labs0 ps_l as ss ==>
    ?phi_ops ps1 body_ops n as' ss'.
      ops = phi_ops ++ body_ops /\
      generate_block_insts_prefix liveness dfg cfg fn bb.bb_label
        (bb_is_halting bb) (LENGTH (get_params bb.bb_instructions))
        (LENGTH bb.bb_instructions) 0 (phi_prefix_length bb.bb_instructions)
        (non_param_insts bb) ps2 = SOME (phi_ops, ps1) /\
      generate_block_insts_plan liveness dfg cfg fn bb.bb_label
        (bb_is_halting bb) (LENGTH (get_params bb.bb_instructions))
        (LENGTH bb.bb_instructions) (phi_prefix_length bb.bb_instructions)
        (DROP (phi_prefix_length bb.bb_instructions) (non_param_insts bb))
        ps1 = SOME (body_ops, ps3) /\
      asm_steps lo o2pc prog n as = AsmOK as' /\
      as'.as_pc = as.as_pc +
        LENGTH (execute_plan cp.cp_initial_fmp (clean_ops ++ phi_ops)) /\
      fn_frame_inv ctx cp lo fn ra rest mem0 ps1
        (s_phi with vs_inst_idx := phi_prefix_length bb.bb_instructions) as' /\
      (!at. MEM at ps1.ps_stack \/ at IN FDOM ps1.ps_spilled ==>
         operand_val (frame_view fn ra s_phi) lo at =
         operand_val (frame_view fn ra s_phi) lo (normalize_operand dfg [] at)) /\
      sym_steps_mode allow_own prog env own n ss = SymOK ss' /\
      sym_frame_inv_own lo prog env own ctx cp fn ret srest labs0 ps1 as' ss' /\
      n = LENGTH (execute_plan cp.cp_initial_fmp (clean_ops ++ phi_ops))
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `code_jump_map_ok prog lo o2pc` by
    (gvs[] >> irule code_jump_map_ok_at_static_wf >> fs[code_labels_agree_def]) >>
  `asm_static_wf_tbl prog` by fs[asm_static_wf_iff_tbl] >>
  rename1 `asm_block_at prog _ (execute_plan cplan.cp_initial_fmp _)` >>
  qspecl_then [`ShapeO1`, `allow_own`, `own`, `ctx`, `cplan`, `lo`, `o2pc`,
    `prog`, `liveness`, `dfg`, `cfg`, `ch`, `growth`, `spill_base`, `lbl_ctr`,
    `fn`, `bb`, `pred`, `ps_l`, `h`, `promised`, `vs`, `as`, `s_phi`,
    `clean_ops`, `ps2`, `ops`, `ps3`, `r`, `ra`, `rest`, `mem0`, `env`,
    `ret`, `srest`, `labs0`, `ss`] mp_tac sym_block_prefix_step_exact_own_at >>
  asm_rewrite_tac[GSYM sym_frame_inv_own_o1_def, sym_steps_mode_at_o1,
    fn_shape_ok_at_o1, label_flow_own_ok_at_o1]
QED

Theorem sym_block_prefix_step_own_at:
  !sh allow_own own ctx cp lo o2pc prog liveness dfg cfg ch growth spill_base lbl_ctr fn bb
   pred ps_l h promised vs as s_phi clean_ops ps2 ops ps3 r ra rest mem0
   env ret srest labs0 ss.
    code_jump_map_ok prog lo o2pc /\
    liveness = liveness_analyze fn /\ dfg = dfg_build_function fn /\
    cfg = cfg_analyze fn /\
    codegen_ready_fn fn /\ retpc_shape_ok fn /\ opaque_use_ok fn /\
    lookup_block vs.vs_current_bb fn.fn_blocks = SOME bb /\
    bb <> HD fn.fn_blocks /\ vs.vs_prev_bb = SOME pred /\
    lineage_entry liveness dfg cfg fn
      (init_cleanup_plan_state ch growth spill_base lbl_ctr)
      pred bb.bb_label ps_l /\
    generated_plan_state_wf_marked spill_base ps_l /\
    (!op v. (MEM op ps_l.ps_stack \/ op IN FDOM ps_l.ps_spilled) /\
       ~MEM op (FLAT (MAP (\inst. inst.inst_operands)
                       (collect_phis bb.bb_instructions))) /\
       (op = Var v \/ normalize_operand dfg [] op = Var v) ==>
       ~MEM v (FLAT (MAP (\inst. inst.inst_outputs) bb.bb_instructions))) /\
    (LENGTH (cfg_preds_of cfg bb.bb_label) <= 1 ==>
     !op v. (MEM op ps_l.ps_stack \/ op IN FDOM ps_l.ps_spilled) /\
            (op = Var v \/ normalize_operand dfg [] op = Var v) ==>
            ~MEM v (FLAT (MAP (\inst. inst.inst_outputs) bb.bb_instructions))) /\
    MEM r cp.cp_regions /\ r.sr_fn_name = fn.fn_name /\
    r.sr_spill_base <= ps3.ps_alloc.sa_spill_base /\
    ps3.ps_alloc.sa_next_offset <= r.sr_spill_end /\
    (!off. MEM (SOSpill off) (clean_ops ++ ops) \/
           MEM (SORestore off) (clean_ops ++ ops) ==> off < dimword (:256)) /\
    (!at. MEM at ps_l.ps_stack \/ at IN FDOM ps_l.ps_spilled ==>
       operand_val (frame_view fn ra vs) lo at =
       operand_val (frame_view fn ra vs) lo (normalize_operand dfg [] at)) /\
    fn_frame_inv ctx cp lo fn ra rest mem0 ps_l vs as /\
    eval_phis vs bb.bb_instructions = OK s_phi /\
    non_param_insts bb = bb.bb_instructions /\
    (if LENGTH (cfg_preds_of cfg bb.bb_label) = 1
     then clean_stack_plan liveness cfg fn bb
            (ps_l with <| ps_cleanup_height := h; ps_cleanup_promised := promised |>)
     else ([], ps_l with <| ps_cleanup_height := h;
                            ps_cleanup_promised := promised |>)) =
      (clean_ops, ps2) /\
    generate_block_insts_plan liveness dfg cfg fn bb.bb_label
      (bb_is_halting bb) (LENGTH (get_params bb.bb_instructions))
      (LENGTH bb.bb_instructions) 0 (non_param_insts bb) ps2 = SOME (ops, ps3) /\
    asm_block_at prog as.as_pc (execute_plan cp.cp_initial_fmp (clean_ops ++ ops)) /\
    MEM fn ctx.ctx_functions /\ fn_shape_ok_at sh fn /\ label_flow_own_ok_at sh ctx /\
    asm_static_wf_tbl prog /\
    sym_frame_inv_own_at sh lo prog env own ctx cp fn ret srest labs0 ps_l as ss ==>
    ?phi_ops ps1 body_ops n as' ss'.
      ops = phi_ops ++ body_ops /\
      generate_block_insts_prefix liveness dfg cfg fn bb.bb_label
        (bb_is_halting bb) (LENGTH (get_params bb.bb_instructions))
        (LENGTH bb.bb_instructions) 0 (phi_prefix_length bb.bb_instructions)
        (non_param_insts bb) ps2 = SOME (phi_ops, ps1) /\
      generate_block_insts_plan liveness dfg cfg fn bb.bb_label
        (bb_is_halting bb) (LENGTH (get_params bb.bb_instructions))
        (LENGTH bb.bb_instructions) (phi_prefix_length bb.bb_instructions)
        (DROP (phi_prefix_length bb.bb_instructions) (non_param_insts bb))
        ps1 = SOME (body_ops, ps3) /\
      asm_steps lo o2pc prog n as = AsmOK as' /\
      as'.as_pc = as.as_pc +
        LENGTH (execute_plan cp.cp_initial_fmp (clean_ops ++ phi_ops)) /\
      fn_frame_inv ctx cp lo fn ra rest mem0 ps1
        (s_phi with vs_inst_idx := phi_prefix_length bb.bb_instructions) as' /\
      (!at. MEM at ps1.ps_stack \/ at IN FDOM ps1.ps_spilled ==>
         operand_val (frame_view fn ra s_phi) lo at =
         operand_val (frame_view fn ra s_phi) lo (normalize_operand dfg [] at)) /\
      sym_steps_mode_at sh allow_own prog env own n ss = SymOK ss' /\
      sym_frame_inv_own_at sh lo prog env own ctx cp fn ret srest labs0 ps1 as' ss'
Proof
  rpt gen_tac >> strip_tac >> drule_all sym_block_prefix_step_exact_own_at >>
  disch_then (qspec_then `allow_own` strip_assume_tac) >>
  qexistsl [`phi_ops`, `ps1`, `body_ops`, `n`, `as'`, `ss'`] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED
