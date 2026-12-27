(*
 * Scratch: code rows of the O2 walk that had no text.  Every Theorem whose
 * proof is `cheat` is a statement only, not a result.
 *
 * - the O2 pointer row at the output of LowerDload (27), MakeSSA (2, 10),
 *   Mem2Var (9), AffineFolding (4, 15) and SCCP (6, 12, 20), each at the
 *   input's own P;
 * - ctx_invoke_param_arity_ok at rows 1 and 9.
 *)
Theory o2CodeRowsScratch
Ancestors
  ptrStaticDiscipline
  basePtrConvergenceOrbit allocaRemapSSA[qualified] dfgAnalysisProps o2DynSepGuards pointerClosure
  o2PassContract o1PassContract o2FnRowCheck o2PtrRow o2PtrRowBase o2UnitShapeDefs
  o2FunctionInlinerContract functionInlinerDefs o2MiddleStretchDefs
  unitTransformDefs venomPassSchedule venomInst list
  o1ContractMakeSsaPtrOk o1ContractMakeSsaReplay o2PtrAddr
  o2WalkMakeSsa firstRepeatMakeSsaRetained makeSsaCurrentOrigin
  makeSsaCurrentInputOk makeSsaCurrentPlacementDefs makeSsaDefs
  ptrDiscipline rich_list mem2varDefs mem2varProofs irSupply
  venomFnScheduleRunner venomPassDispatcher venomWf venomFnInstsProofs
  pointerConfinedDefs pointerConfinedProps lowerDloadPtrClosure pred_set memLocDefs
  o2RowMem2Var o2WalkReachable o2SccpPtr
  firstRepeatPhiOrigins phiTransform o2WalkAffine affineFoldingDefs affineFoldingProofs
  o2WalkAlgebraic algebraicOptDefs algebraicOptMainShapeProofs
  algebraicOptWfProofs algebraicOptCmpCoherenceProofs algebraicOptSsaCmpProofs
  algebraicOptSupplyProofs alist
  algebraicOptCmpScanProofs algebraicOptShapeProofs
  lowerDloadPtrStatic lowerDloadPtrReachableStatic lowerDloadDefs fmpRestoreCheck unitShapeDefs
  o2LateSccp sccpDefs assignElimDefs assignElimStructure passSharedDefs
  o1PassLift o1ContractSimplifyCfg simplifyCfgInvariant simplifyCfgDefs cfgTransform
  ctxLookupAgreeHelpers stackPlanGen paramLayout callLayoutDefs fnFrameBoundaryEntryParams venomExecSemantics words

Theorem m2v_dloadbytes_read_ops:
  inst.inst_opcode = DLOADBYTES ==> mem_read_ops inst = NONE
Proof
  simp[memLocDefsTheory.mem_read_ops_def]
QED

Theorem ptr_use_o2_ok_dload[local]:
  (i.inst_opcode = DLOAD \/ i.inst_opcode = DLOADBYTES) /\
  ptr_use_o2_ok P pv i ==> ptr_use_ok P pv i
Proof
  simp[ptr_use_ok_def] >> rpt strip_tac >>
  gvs[ptr_use_o2_ok_def, is_pointer_preserving_op_def, ptr_addr_only_def,
      m2v_dloadbytes_read_ops, mem_read_ops_def] >>
  metis_tac[]
QED

Theorem ptr_use_o2_ok_cong[local]:
  (!v. MEM (Var v) i.inst_operands ==> (v IN pv <=> v IN qv)) ==>
  (ptr_use_o2_ok P pv i <=> ptr_use_o2_ok P qv i)
Proof
  strip_tac >> simp[ptr_use_o2_ok_def] >>
  eq_tac >> rpt strip_tac >> metis_tac[decode_invoke_arg_var_mem, MEM]
QED

Overload ld_o2_inst_ok[local] = ``\P pv restore_ok i.
  i.inst_opcode <> BUMP /\
  ((i.inst_opcode = SETFMP /\ restore_ok) \/
   i.inst_opcode <> MEMTOP /\ i.inst_opcode <> DRET /\ i.inst_opcode <> GETFMP /\
   i.inst_opcode <> SETFMP /\ i.inst_opcode <> RETFMP /\ i.inst_opcode <> FMP_PARAM /\
   ((i.inst_opcode = ISTORE \/ i.inst_opcode = ILOAD) ==>
    !v. MEM (Var v) i.inst_operands ==> v NOTIN pv) /\
   ptr_use_o2_ok P pv i)``

Theorem lower_dload_inst_dload_output[local]:
  lower_dload_inst_supply s i = (xs,t) /\ MEM j xs /\
  MEM i.inst_opcode [DLOAD; DLOADBYTES] ==>
  MEM j.inst_opcode [DLOAD; DLOADBYTES; ALLOCA; ADD; CODECOPY; MLOAD]
Proof
  simp[] >> strip_tac >>
  gvs[lower_dload_inst_supply_def, AllCaseEqs(), fresh_inst_id_def]
QED

Theorem lower_dload_inst_o2_ptr[local]:
  lower_dload_inst_supply s i = (xs,t) /\ MEM j xs /\
  (!v. MEM (Var v) i.inst_operands ==> (v IN pv <=> v IN qv)) /\
  (MEM i.inst_opcode [DLOAD; DLOADBYTES] ==>
   !k v. MEM k xs /\ k.inst_opcode = ADD /\ MEM v k.inst_outputs ==> v NOTIN qv) /\
  ld_o2_inst_ok P pv restore_ok i ==>
  ld_o2_inst_ok P qv restore_ok j
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `ptr_use_o2_ok P pv i <=> ptr_use_o2_ok P qv i` by
    metis_tac[ptr_use_o2_ok_cong] >>
  Cases_on `MEM i.inst_opcode [DLOAD; DLOADBYTES]`
  >- (`!k v. MEM k xs /\ k.inst_opcode = ADD /\ MEM v k.inst_outputs ==> v NOTIN qv`
        by metis_tac[] >>
      `ptr_use_ok P qv i` by
        (gvs[] >> metis_tac[ptr_use_o2_ok_dload]) >>
      drule_all lower_dload_inst_dload_output >> strip_tac >>
      `ptr_use_ok P qv j` by
        (drule_all lower_dload_inst_supply_ptr_use >> simp[EVERY_MEM]) >>
      `j.inst_opcode <> EQ` by fs[] >>
      `ptr_use_o2_ok P qv j` by metis_tac[ptr_use_ok_o2] >>
      gvs[]) >>
  `j = i` by gvs[lower_dload_inst_supply_def] >>
  gvs[] >> metis_tac[]
QED

Theorem o2_ptr_ok_dload_use:
  o2_ptr_ok P f /\ MEM i (fn_insts f) /\ MEM i.inst_opcode [DLOAD; DLOADBYTES] ==>
  ptr_use_ok P (fn_pv P f) i
Proof
  simp[o2_ptr_ok_def] >> strip_tac >>
  qpat_x_assum `!inst. MEM inst (fn_insts f) ==> _` drule >>
  fs[] >> metis_tac[ptr_use_o2_ok_dload]
QED

Theorem lower_dload_o2_inst_ready[local]:
  o2_ptr_ok P f /\ MEM i (fn_insts f) /\
  (pre_fmp_syntax_ok f ==> restore_ok) ==>
  ld_o2_inst_ok P (fn_pv P f) restore_ok i
Proof
  simp[o2_ptr_ok_def] >> rpt strip_tac >>
  qpat_x_assum `!inst. MEM inst (fn_insts f) ==> _` drule >>
  metis_tac[]
QED

Theorem lower_dload_fresh_add_output[local]:
  lower_dload_inst_supply s i = (xs,t) /\ MEM j xs /\
  MEM i.inst_opcode [DLOAD; DLOADBYTES] /\ j.inst_opcode = ADD /\
  MEM v j.inst_outputs ==> ~MEM v s.irs_used_vars
Proof
  simp[] >> strip_tac >> strip_tac >>
  `inst_output j = SOME v` by metis_tac[lower_dload_inst_supply_add_output] >>
  `j.inst_opcode <> MLOAD` by simp[] >>
  `j = i` by metis_tac[lower_dload_inst_supply_reserved_output] >>
  gvs[]
QED

Theorem lower_dload_function_o2_ptr[local]:
  lower_dload_function_supply s f = (g,t) /\ ir_supply_covers_fn s f /\
  o2_ptr_ok P f ==> o2_ptr_ok P g
Proof
  strip_tac >>
  `!i. MEM i (fn_insts f) /\ MEM i.inst_opcode [DLOAD; DLOADBYTES] ==>
       ptr_use_ok P (fn_pv P f) i` by metis_tac[o2_ptr_ok_dload_use] >>
  `g.fn_forced_alloc_positions = FEMPTY` by
    gvs[o2_ptr_ok_def, lower_dload_function_supply_def, AllCaseEqs()] >>
  simp[o2_ptr_ok_def] >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >>
      `ld_o2_inst_ok P (fn_pv P g) (pre_fmp_syntax_ok g) inst` suffices_by simp[] >>
      drule_all lower_dload_function_supply_member_covered >> strip_tac >>
      `ld_o2_inst_ok P (fn_pv P f) (pre_fmp_syntax_ok g) i` by
        (match_mp_tac lower_dload_o2_inst_ready >> simp[] >>
         metis_tac[lower_dload_function_supply_pre_fmp_syntax_ok]) >>
      match_mp_tac (Q.INST [`i` |-> `i`, `pv` |-> `fn_pv P f`,
        `s` |-> `u`, `t` |-> `w`, `xs` |-> `ys`] lower_dload_inst_o2_ptr) >>
      asm_rewrite_tac[] >> (conj_tac
       >- metis_tac[lower_dload_function_supply_old_pv_from_dloads, fn_ir_vars_operand] >>
       strip_tac >> rpt gen_tac >> disch_then strip_assume_tac >> fs[] >>
       `k.inst_opcode <> ALLOCA` by simp[] >>
       `~MEM v (fn_ir_vars f)` by
         (strip_tac >>
          `MEM v u.irs_used_vars` by fs[EVERY_MEM] >>
          metis_tac[SIMP_RULE (srw_ss()) [] lower_dload_fresh_add_output]) >>
       `MEM k (fn_insts g)` by fs[EVERY_MEM] >>
       drule_all (SIMP_RULE (srw_ss()) []
         lower_dload_function_supply_fresh_nonalloca_pv_from_dloads) >> simp[]))
  >- (irule lower_dload_function_supply_affine_from_dloads >>
      qexistsl [`f`, `s`, `t`] >> fs[o2_ptr_ok_def] >> asm_rewrite_tac[])
  >- (irule lower_dload_function_supply_phi_from_dloads >>
      qexistsl [`f`, `s`, `t`] >> fs[o2_ptr_ok_def] >> asm_rewrite_tac[]) >>
  mp_tac (Q.INST [`f` |-> `f`, `s` |-> `s`, `t` |-> `t`]
    lower_dload_function_supply_no_mixed_write_from_dloads) >>
  impl_tac >- (fs[o2_ptr_ok_def] >> asm_rewrite_tac[]) >> simp[]
QED

Theorem lower_dload_reachable_o2_ptr[local]:
  lower_dload_function_supply s f = (g,t) /\ ir_supply_covers_fn s f /\
  o2_ptr_ok P (reachable_fn f) ==> o2_ptr_ok P (reachable_fn g)
Proof
  strip_tac >>
  `!i. MEM i (fn_insts (reachable_fn f)) /\ MEM i.inst_opcode [DLOAD; DLOADBYTES] ==>
       ptr_use_ok P (fn_pv P (reachable_fn f)) i` by metis_tac[o2_ptr_ok_dload_use] >>
  `(reachable_fn g).fn_forced_alloc_positions = FEMPTY` by
    gvs[o2_ptr_ok_def, lower_dload_function_supply_def, reachable_fn_def, AllCaseEqs()] >>
  simp[o2_ptr_ok_def] >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >>
      `ld_o2_inst_ok P (fn_pv P (reachable_fn g))
         (pre_fmp_syntax_ok (reachable_fn g)) inst` suffices_by simp[] >>
      drule_all lower_dload_function_supply_reachable_covered >> strip_tac >>
      drule lower_dload_inst_supply_reachable_inst >>
      disch_then (qspecl_then [`lbl`, `f`] assume_tac) >>
      `ld_o2_inst_ok P (fn_pv P (reachable_fn f)) (pre_fmp_syntax_ok (reachable_fn g))
         (reachable_inst f lbl i)` by
        (match_mp_tac lower_dload_o2_inst_ready >> simp[] >>
         metis_tac[lower_dload_reachable_pre_fmp_syntax_ok]) >>
      match_mp_tac (Q.INST [`i` |-> `reachable_inst f lbl i`,
        `pv` |-> `fn_pv P (reachable_fn f)`, `s` |-> `u`,
        `t` |-> `w`, `xs` |-> `MAP (reachable_inst f lbl) ys`] lower_dload_inst_o2_ptr) >>
      asm_rewrite_tac[] >> (conj_tac
       >- (gen_tac >> strip_tac >>
           `MEM v (fn_ir_vars (reachable_fn f))` by metis_tac[fn_ir_vars_operand] >>
           `MEM v (fn_ir_vars f)` by metis_tac[reachable_fn_ir_vars_subset, SUBSET_DEF, MEM] >>
           drule_all lower_dload_reachable_old_pv_from_dloads >> simp[]) >>
       strip_tac >> rpt gen_tac >> disch_then strip_assume_tac >> fs[] >>
       `k.inst_opcode <> ALLOCA` by simp[] >>
       `~MEM v (fn_ir_vars f)` by
         (strip_tac >>
          `MEM v u.irs_used_vars` by fs[EVERY_MEM] >>
          metis_tac[SIMP_RULE (srw_ss()) [] lower_dload_fresh_add_output]) >>
       `MEM k (fn_insts (reachable_fn g))` by fs[EVERY_MEM] >>
       drule_all (SIMP_RULE (srw_ss()) []
         lower_dload_reachable_fresh_nonalloca_pv_from_dloads) >> simp[]))
  >- (irule lower_dload_reachable_affine_from_dloads >>
      qexistsl [`f`, `s`, `t`] >> fs[o2_ptr_ok_def] >> asm_rewrite_tac[])
  >- (irule lower_dload_reachable_phi_from_dloads >>
      qexistsl [`f`, `s`, `t`] >> fs[o2_ptr_ok_def] >> asm_rewrite_tac[]) >>
  mp_tac (Q.INST [`f` |-> `f`, `s` |-> `s`, `t` |-> `t`]
    lower_dload_reachable_no_mixed_write_from_dloads) >>
  impl_tac >- (fs[o2_ptr_ok_def] >> asm_rewrite_tac[]) >> simp[]
QED

Theorem lower_dload_stage_static_o2_ptr_ok:
  ctx_pass_stage rpolicy (CFP_Simple VP_LowerDload) view C C' /\
  EVERY (\fn. o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn)) C.ctx_functions ==>
  EVERY (\fn. o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn)) C'.ctx_functions
Proof
  strip_tac >> irule lower_dload_stage_every_covered >>
  qexistsl [`C`, `\fn. o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn)`, `rpolicy`, `view`] >>
  simp[] >> metis_tac[lower_dload_function_o2_ptr, lower_dload_reachable_o2_ptr]
QED

Theorem mssa_origin_filter[local]:
  (!u. MEM (Var u) ops /\ orig u = orig v ==> u = v) ==>
  FILTER ($= (Var (orig v)))
    (MAP (\op. case op of Var u => Var (orig u) | _ => op) ops) =
  MAP (\op. case op of Var u => Var (orig u) | _ => op)
    (FILTER ($= (Var v)) ops)
Proof
  strip_tac >> simp[FILTER_MAP] >> AP_TERM_TAC >>
  simp[FILTER_EQ, combinTheory.o_DEF] >>
  gen_tac >> rename1 `MEM op ops` >> Cases_on `op` >> simp[] >> metis_tac[]
QED

Theorem mssa_renamed_addr_only_o2[local]:
  inst'.inst_opcode = inst.inst_opcode /\
  MAP (\op. case op of Var u => Var (orig u) | _ => op)
    inst'.inst_operands = inst.inst_operands /\
  (!u. MEM (Var u) inst'.inst_operands /\ orig u = orig v ==> u = v) /\
  MEM (Var v) inst'.inst_operands /\ ptr_addr_only (orig v) inst ==>
  ptr_addr_only v inst'
Proof
  strip_tac >> rewrite_tac [ptr_addr_only_def] >>
  qpat_x_assum `ptr_addr_only _ _`
    (DISJ_CASES_TAC o REWRITE_RULE [ptr_addr_only_def])
  >- (pop_assum strip_assume_tac >> disj1_tac >>
      `FILTER ($= (Var (orig v)))
         (MAP (\op. case op of Var u => Var (orig u) | _ => op)
             inst'.inst_operands) = [Var (orig v)]` by metis_tac[] >>
      drule_all mssa_ren_filter >> strip_tac >> asm_rewrite_tac[] >>
      metis_tac[mssa_renamed_write_var, mssa_renamed_read_var]) >>
  pop_assum strip_assume_tac >> disj2_tac >>
  `LENGTH (FILTER ($= (Var v)) inst'.inst_operands) = 2` by
    (drule mssa_origin_filter >>
     disch_then (mp_tac o AP_TERM ``LENGTH : operand list -> num``) >> simp[]) >>
  drule_all mssa_renamed_write_var >> strip_tac >>
  drule_all mssa_renamed_read_var >> strip_tac >>
  metis_tac[]
QED

Theorem mssa_renamed_use_o2[local]:
  inst'.inst_opcode = inst.inst_opcode /\
  MAP (\op. case op of Var u => Var (orig u) | _ => op)
    inst'.inst_operands = inst.inst_operands /\
  (!u v. MEM (Var u) inst'.inst_operands /\ MEM (Var v) inst'.inst_operands /\
         orig u = orig v ==> u = v) /\
  (!v. MEM (Var v) inst'.inst_operands ==> (v IN pv' <=> orig v IN pv)) /\
  ptr_use_o2_ok P pv inst ==>
  ptr_use_o2_ok P pv' inst'
Proof
  rewrite_tac [ptr_use_o2_ok_def] >> strip_tac >> conj_tac
  >- (strip_tac >>
      `inst.inst_opcode = INVOKE` by metis_tac[] >>
      qpat_x_assum `inst.inst_opcode = INVOKE ==> _` drule >>
      strip_tac >> irule mssa_renamed_invoke >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >>
  `orig v IN pv` by metis_tac[] >>
  `MEM (Var (orig v)) inst.inst_operands` by metis_tac[mssa_map_var_mem] >>
  `~((inst.inst_opcode = LT \/ inst.inst_opcode = GT) /\
     ?u w. inst.inst_operands = [Var u; Var w] /\ u IN pv /\ w IN pv)` by
    (strip_tac >>
     `MAP (\op. case op of Var u => Var (orig u) | _ => op)
        inst'.inst_operands = [Var u; Var w]` by metis_tac[] >>
     drule mssa_map_two_vars >> strip_tac >>
     `a' IN pv' /\ b' IN pv'` by
       (qpat_x_assum `!v. MEM (Var v) inst'.inst_operands ==> _`
          (fn th => MAP_EVERY mp_tac [Q.SPEC `a'` th, Q.SPEC `b'` th]) >>
        simp_tac (srw_ss()) [ASSUME ``inst'.inst_operands = [Var a'; Var b']``] >>
        metis_tac[]) >>
     metis_tac[]) >>
  qpat_x_assum `!v. MEM (Var v) inst.inst_operands /\ _ ==> _`
    (qspec_then `orig v` mp_tac) >>
  impl_tac >- metis_tac[] >>
  strip_tac >> irule mssa_renamed_addr_only_o2 >> metis_tac[]
QED

Theorem mssa_target_inst_o2:
  o2_ptr_ok P fn /\ mssa_inst_origin orig fn inst' /\
  (!u v. MEM (Var u) inst'.inst_operands /\ MEM (Var v) inst'.inst_operands /\
         orig u = orig v ==> u = v) /\
  (!v. MEM (Var v) inst'.inst_operands /\
       inst'.inst_opcode <> ASSIGN /\ inst'.inst_opcode <> PHI ==>
       (v IN pv' <=> orig v IN fn_pv P fn)) ==>
  inst'.inst_opcode <> BUMP /\
  ((inst'.inst_opcode = SETFMP /\ pre_fmp_syntax_ok fn) \/
   inst'.inst_opcode <> MEMTOP /\ inst'.inst_opcode <> DRET /\
   inst'.inst_opcode <> GETFMP /\ inst'.inst_opcode <> SETFMP /\
   inst'.inst_opcode <> RETFMP /\ inst'.inst_opcode <> FMP_PARAM /\
   ((inst'.inst_opcode = ISTORE \/ inst'.inst_opcode = ILOAD) ==>
    !v. MEM (Var v) inst'.inst_operands ==> v NOTIN pv') /\
   ptr_use_o2_ok P pv' inst')
Proof
  strip_tac >>
  Cases_on `inst'.inst_opcode = ASSIGN \/ inst'.inst_opcode = PHI`
  >- (pop_assum strip_assume_tac >>
      simp[ptr_use_o2_ok_def, pointerConfinedDefsTheory.is_pointer_preserving_op_def]) >>
  `!v. MEM (Var v) inst'.inst_operands ==> (v IN pv' <=> orig v IN fn_pv P fn)`
    by metis_tac[] >>
  qpat_x_assum `mssa_inst_origin _ _ _`
    (strip_assume_tac o REWRITE_RULE [mssa_inst_origin_def])
  >- (qpat_x_assum `o2_ptr_ok _ _` (strip_assume_tac o REWRITE_RULE [o2_ptr_ok_def]) >>
      qpat_x_assum `!inst. MEM inst (fn_insts fn) ==> _` drule >>
      strip_tac >> gvs[] >>
      `ptr_use_o2_ok P pv' inst'` by
        (irule mssa_renamed_use_o2 >> metis_tac[]) >>
      simp[] >> rpt strip_tac >> metis_tac[mssa_map_var_mem]) >>
  gvs[ptr_use_o2_ok_def, pointerConfinedDefsTheory.is_pointer_preserving_op_def]
QED

Theorem make_ssa_current_fn_ptr_ok_o2:
  make_ssa_precondition fn /\ fn_inst_wf fn /\ wf_function fn /\
  first_block_no_preds fn /\ first_block_no_phi fn /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  make_ssa_current_fn s fn = (fn',s') /\ o2_ptr_ok P fn /\ ptr_defs_ok P fn ==>
  o2_ptr_ok P fn' /\ o2_ptr_ok P (reachable_fn fn')
Proof
  strip_tac >>
  drule_all mssa_reachable_output_identity >> disch_then (fn th => simp[th]) >>
  drule o2_ptr_ok_addr >> strip_tac >>
  drule mssa_fields >> strip_tac >>
  drule_all mssa_wf_ssa >> strip_tac >>
  drule_all make_ssa_current_fn_input_ok >> strip_tac >>
  `?orig. (!i. MEM i (fn_insts fn') ==> mssa_inst_origin orig fn i) /\
     (!i. MEM i (fn_insts fn') /\ i.inst_opcode <> PHI ==>
       !u v. MEM (Var u) i.inst_operands /\ MEM (Var v) i.inst_operands /\
             orig u = orig v ==> u = v)` by
    (rewrite_tac [mssa_inst_origin_def] >>
     irule make_ssa_current_fn_origin_consistency >> fs[make_ssa_precondition_def] >>
     metis_tac[]) >>
  `!bb inst. MEM bb fn'.fn_blocks /\ MEM inst bb.bb_instructions /\
       fn_entry_label fn' = SOME bb.bb_label ==> inst.inst_opcode <> PHI` by
    (rpt strip_tac >> drule_all mssa_entry_no_phi >> simp[]) >>
  `!inst v. MEM inst (fn_insts fn') /\ MEM (Var v) inst.inst_operands /\
       v IN fn_obs fn' ==> (v IN fn_pv P fn' <=> orig v IN fn_pv P fn)` by
    (rpt strip_tac >> eq_tac >> strip_tac
     >- (irule mssa_pv_forward >> metis_tac[]) >>
     drule_all mssa_pointer_operand_backward >> simp[]) >>
  `!inst v. MEM inst (fn_insts fn') /\ MEM (Var v) inst.inst_operands /\
       inst.inst_opcode <> ASSIGN /\ inst.inst_opcode <> PHI ==>
       (v IN fn_pv P fn' <=> orig v IN fn_pv P fn)` by
    (rpt strip_tac >> qpat_assum `!i v. MEM i (fn_insts fn') /\ _ ==> _`
       (qspecl_then [`inst`, `v`] match_mp_tac) >> simp[IN_DEF] >>
     irule (cj 1 fn_obs_rules) >> qexists_tac `inst` >> simp[]) >>
  rewrite_tac [o2_ptr_ok_def] >> rpt conj_tac
  >- fs[o2_ptr_ok_def]
  >- (gen_tac >> strip_tac >>
      Cases_on `inst.inst_opcode = ASSIGN \/ inst.inst_opcode = PHI`
      >- (pop_assum strip_assume_tac >>
          simp[ptr_use_o2_ok_def, pointerConfinedDefsTheory.is_pointer_preserving_op_def]) >>
      `mssa_inst_origin orig fn inst` by metis_tac[] >>
      mp_tac (Q.INST [`inst'` |-> `inst`, `pv'` |-> `fn_pv P fn'`] mssa_target_inst_o2) >>
      impl_tac >- metis_tac[] >>
      Cases_on `inst.inst_opcode = SETFMP` >> simp[] >> strip_tac >>
      drule_all make_ssa_current_fn_pre_fmp_syntax_ok >> simp[])
  >- (irule mssa_affine >> qexistsl_tac [`fn`, `orig`] >>
      simp[] >> rpt strip_tac >>
      qpat_assum `!i v. MEM i (fn_insts fn') /\ _ /\ i.inst_opcode <> ASSIGN /\ _ ==> _`
        (qspecl_then [`inst`, `v`] match_mp_tac) >> simp[])
  >- (irule mssa_phi_all_var >> metis_tac[]) >>
  rpt strip_tac >> drule_at Any mssa_write_disjoint >> metis_tac[]
QED

(* MakeSSA at 2 and 10: make_ssa_current_fn_ptr_ok over the O2 row.
   - ptr_defs_ok P: O1's observed-definition conjunct, a named hypothesis
     (ruling of 2026-12-22).  Supplier at row 1: the inliner's O2 output
     (inliner_stage_inv_at ShapeO2), then simplify_cfg_ptr_defs_ok_o2; at
     row 9: m2v_stage_static_o2_ptr_ok.
   - Not concluded at the output: rows 2 and 10 are wf_ssa (R8), and
     ssa_form gives it at any P.
   - reachable_fn: mssa_reachable_output_identity. *)
Theorem make_ssa_stage_static_o2_ptr_ok:
  MEM j [1; 9] /\
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_djmp_inv j) C.ctx_functions /\
  EVERY (\fn. o2_ptr_ok P fn /\ ptr_defs_ok P fn) C.ctx_functions ==>
  EVERY (\fn. o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn)) C'.ctx_functions
Proof
  strip_tac >> drule make_ssa_stage_functions >> strip_tac >>
  fs[LIST_REL_EL_EQN, EVERY_EL, o1_ctx_shape_at_def] >>
  gen_tac >> strip_tac >>
  qabbrev_tac `fn = EL n C.ctx_functions` >>
  `o1_fn_shape_at ShapeO2 C fn /\ o2_fn_row j fn /\
    o2_ptr_ok P fn /\ ptr_defs_ok P fn` by
    (simp[Abbr `fn`] >> metis_tac[o2_fn_row_djmp_inv_def]) >>
  `make_ssa_precondition fn` by
    (fs[] >> metis_tac[o2_fn_row_one_make_ssa_precondition, o2_make_ssa_input_precondition,
                       MEM]) >>
  `?s s'. ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
       make_ssa_current_fn s fn = (EL n C'.ctx_functions,s')` by
    (simp[Abbr `fn`] >> metis_tac[]) >>
  qpat_x_assum `o1_fn_shape_at ShapeO2 C fn`
    (strip_assume_tac o REWRITE_RULE [o1_fn_shape_at_def]) >>
  drule_all make_ssa_current_fn_ptr_ok_o2 >> simp[]
QED

Theorem m2v_mstore_read_ops:
  inst.inst_opcode = MSTORE ==> mem_read_ops inst = NONE
Proof
  simp[memLocDefsTheory.mem_read_ops_def]
QED

Theorem cmp_no_mem_record:
  MEM inst.inst_opcode [LT; GT; EQ] ==>
  mem_write_ops inst = NONE /\ mem_read_ops inst = NONE
Proof
  simp[] >> strip_tac >>
  simp[memLocDefsTheory.mem_write_ops_def, memLocDefsTheory.mem_read_ops_def]
QED

Overload m2v_inst_origin[local] = ``\f i j.
  j = i \/
  (?ao pv value. pv IN m2v_fresh_vars f /\ i.inst_opcode = MSTORE /\
    i.inst_operands = [Var ao; value] /\
    j = i with <| inst_opcode := ASSIGN; inst_operands := [value];
                  inst_outputs := [pv] |>) \/
  (?ao pv. pv IN m2v_fresh_vars f /\ i.inst_opcode = MLOAD /\
    i.inst_operands = [Var ao] /\
    j = i with <| inst_opcode := ASSIGN; inst_operands := [Var pv] |>) \/
  (?ao pv sz size. MEM (ao,pv,sz) (m2v_promo_list f) /\
    pv IN m2v_fresh_vars f /\ i.inst_opcode = RETURN /\
    i.inst_operands = [Var ao; size] /\
    j.inst_opcode = MSTORE /\ j.inst_operands = [Var ao; Var pv] /\
    j.inst_outputs = [])``

Theorem m2v_rewrite_pointer_cases[local]:
  m2v_rewrite_inst_supply (m2v_promo_list f) s i = (out,t) ==>
  (i.inst_opcode <> MSTORE /\ i.inst_opcode <> MLOAD ==> MEM i out) /\
  (!j. MEM j out ==> m2v_inst_origin f i j)
Proof
  simp[m2v_rewrite_inst_supply_def] >> CASE_TAC >> simp[]
  >- (strip_tac >> gvs[]) >>
  PairCases_on `x` >> strip_tac >>
  drule venomInstTheory.FIND_MEM >> strip_tac >>
  drule m2v_promo_list_in_fresh_vars >> strip_tac >>
  gvs[m2v_promote_inst_supply_def, m2v_promote_inst_def, fresh_inst_id_def] >>
  rpt (IF_CASES_TAC >> gvs[]) >>
  gvs[AllCaseEqs()]
  >- (disj2_tac >> qexists_tac `x1` >> simp[])
  >- (disj2_tac >> qexists_tac `x1` >> simp[]) >>
  gen_tac >> strip_tac >> gvs[] >>
  disj2_tac >> qexists_tac `x2` >> simp[]
QED

Theorem m2v_pointer_block_rewrites[local]:
  !bs s bs' t. m2v_rewrite_blocks_supply (m2v_promo_list f) s bs = (bs',t) ==>
  LIST_REL (\b b'. ?r r'. b'.bb_label = b.bb_label /\
    m2v_rewrite_insts_supply (m2v_promo_list f) r b.bb_instructions =
           (b'.bb_instructions,r')) bs bs'
Proof
  Induct >> simp[m2v_rewrite_blocks_supply_def] >> rpt gen_tac >>
  Cases_on `m2v_rewrite_insts_supply (m2v_promo_list f) s h.bb_instructions` >>
  Cases_on `m2v_rewrite_blocks_supply (m2v_promo_list f) r bs` >>
  simp[] >> strip_tac >> gvs[] >>
  metis_tac[]
QED

Theorem m2v_pointer_inst_rewrites[local]:
  !xs s ys t. m2v_rewrite_insts_supply (m2v_promo_list f) s xs = (ys,t) ==>
  (!i. MEM i xs ==> ?r zs r'.
     m2v_rewrite_inst_supply (m2v_promo_list f) r i = (zs,r') /\
     !j. MEM j zs ==> MEM j ys) /\
  (!j. MEM j ys ==> ?i r zs r'. MEM i xs /\ MEM j zs /\
     m2v_rewrite_inst_supply (m2v_promo_list f) r i = (zs,r'))
Proof
  Induct >> simp[m2v_rewrite_insts_supply_def] >> rpt gen_tac >>
  Cases_on `m2v_rewrite_inst_supply (m2v_promo_list f) s h` >>
  Cases_on `m2v_rewrite_insts_supply (m2v_promo_list f) r xs` >>
  simp[] >> strip_tac >> gvs[MEM_APPEND] >>
  first_x_assum drule >> strip_tac >>
  simp[PULL_EXISTS] >> metis_tac[]
QED

Theorem m2v_pointer_step_rewrites[local]:
  fn_pass_step rp (CFP_Simple VP_Mem2Var) unit s f out ==>
  out.fpo_function.fn_name = f.fn_name /\
  out.fpo_function.fn_forced_alloc_positions = f.fn_forced_alloc_positions /\
  LIST_REL (\b b'. ?r r'. b'.bb_label = b.bb_label /\
    m2v_rewrite_insts_supply (m2v_promo_list f) r b.bb_instructions =
           (b'.bb_instructions,r')) f.fn_blocks out.fpo_function.fn_blocks
Proof
  simp[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def,
       m2v_transform_function_supply_def, m2v_transform_function_supply_checked_def,
       m2v_transform_function_supply_raw_def, AllCaseEqs(), PULL_EXISTS] >>
  rpt strip_tac >> gvs[] >> drule m2v_pointer_block_rewrites >> simp[]
QED

Theorem m2v_pointer_step_inst_origin[local]:
  fn_pass_step rp (CFP_Simple VP_Mem2Var) unit s f out /\
  MEM b' out.fpo_function.fn_blocks /\ MEM j b'.bb_instructions ==>
  ?b i. MEM b f.fn_blocks /\ b.bb_label = b'.bb_label /\
        MEM i b.bb_instructions /\ m2v_inst_origin f i j
Proof
  strip_tac >> drule m2v_pointer_step_rewrites >> strip_tac >>
  drule_all_then strip_assume_tac LIST_REL_MEM_IMP_R >> gvs[] >>
  drule m2v_pointer_inst_rewrites >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  drule m2v_rewrite_pointer_cases >> strip_tac >>
  first_x_assum drule >> metis_tac[]
QED

Theorem m2v_pointer_step_inst_keep[local]:
  fn_pass_step rp (CFP_Simple VP_Mem2Var) unit s f out /\
  MEM i (fn_insts f) /\ i.inst_opcode <> MSTORE /\ i.inst_opcode <> MLOAD ==>
  MEM i (fn_insts out.fpo_function)
Proof
  strip_tac >> drule m2v_pointer_step_rewrites >> strip_tac >>
  qpat_x_assum `MEM i (fn_insts f)` (strip_assume_tac o
    REWRITE_RULE [fn_insts_def, fn_insts_blocks_MEM]) >>
  drule_all_then strip_assume_tac LIST_REL_MEM_IMP >> gvs[] >>
  drule m2v_pointer_inst_rewrites >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  drule m2v_rewrite_pointer_cases >> strip_tac >>
  simp[fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[]
QED

Theorem m2v_pointer_mem_origin[local]:
  fn_pass_step rp (CFP_Simple VP_Mem2Var) unit s f out /\
  MEM j (fn_insts out.fpo_function) ==>
  ?i. MEM i (fn_insts f) /\ m2v_inst_origin f i j
Proof
  simp[fn_insts_def, fn_insts_blocks_MEM] >> strip_tac >>
  drule_all m2v_pointer_step_inst_origin >> metis_tac[]
QED

Theorem m2v_pointer_kept_opcode[local]:
  fn_pass_step rp (CFP_Simple VP_Mem2Var) unit s f out /\
  ~MEM i.inst_opcode [ASSIGN; MSTORE; MLOAD] ==>
  (MEM i (fn_insts out.fpo_function) <=> MEM i (fn_insts f))
Proof
  simp[] >> strip_tac >> eq_tac >> strip_tac
  >- (drule_all m2v_pointer_mem_origin >> strip_tac >> gvs[]) >>
  drule_all m2v_pointer_step_inst_keep >> simp[]
QED

Theorem m2v_pointer_roots[local]:
  fn_pass_step rp (CFP_Simple VP_Mem2Var) unit s f out ==>
  alloca_roots out.fpo_function = alloca_roots f /\
  ptr_roots P out.fpo_function = ptr_roots P f
Proof
  strip_tac >> drule m2v_pointer_step_rewrites >> strip_tac >>
  `!i. i.inst_opcode = ALLOCA \/ i.inst_opcode = DALLOCA \/ i.inst_opcode = PARAM ==>
       (MEM i (fn_insts out.fpo_function) <=> MEM i (fn_insts f))` by
    (simp[] >> rpt strip_tac >> irule m2v_pointer_kept_opcode >> simp[] >>
     metis_tac[]) >>
  `alloca_roots out.fpo_function = alloca_roots f` by
    (simp[alloca_roots_def, EXTENSION] >> metis_tac[]) >>
  simp[ptr_roots_def, EXTENSION] >> metis_tac[]
QED

Theorem m2v_store_value_scalar[local]:
  o2_ptr_ok P f /\ MEM i (fn_insts f) /\ i.inst_opcode = MSTORE /\
  i.inst_operands = [addr; Var v] ==> v NOTIN fn_pv P f
Proof
  strip_tac >> strip_tac >>
  qpat_x_assum `o2_ptr_ok P f` (strip_assume_tac o REWRITE_RULE [o2_ptr_ok_def]) >>
  qpat_x_assum `!i. MEM i (fn_insts f) ==> _` (qspec_then `i` mp_tac) >>
  simp[ptr_use_o2_ok_def, is_pointer_preserving_op_def] >>
  qexists_tac `v` >> Cases_on `addr = Var v` >>
  simp[ptr_addr_only_def, m2v_mstore_read_ops, memLocDefsTheory.mem_write_ops_def]
QED

Theorem m2v_fresh_scalar[local]:
  m2v_fresh_names_disjoint f /\ v IN m2v_fresh_vars f ==> v NOTIN fn_pv P f
Proof
  strip_tac >> strip_tac >>
  fs[fn_pv_def] >> drule_then strip_assume_tac
    (SIMP_RULE bool_ss [mssa_ptr_roots_finite]
      (Q.INST [`roots` |-> `ptr_roots P f`] mssa_derived_producer))
  >- (fs[ptr_roots_def, alloca_roots_def, m2v_fresh_names_disjoint_def] >>
      metis_tac[basePtrConvergenceOrbitTheory.inst_output_member]) >>
  fs[m2v_fresh_names_disjoint_def, fn_pv_def] >> metis_tac[]
QED

Theorem m2v_pointer_closure[local]:
  fn_pass_step rp (CFP_Simple VP_Mem2Var) unit s f out /\
  o2_ptr_ok P f /\ m2v_fresh_names_disjoint f /\
  FINITE roots /\ roots SUBSET ptr_roots P f ==>
  pointer_derived_vars out.fpo_function roots = pointer_derived_vars f roots
Proof
  strip_tac >>
  `pointer_derived_vars f roots SUBSET fn_pv P f` by
    (simp[fn_pv_def] >> irule pointer_derived_vars_mono >>
     simp[mssa_ptr_roots_finite]) >>
  irule SUBSET_ANTISYM >> conj_tac >> irule mssa_derived_least >>
  simp[SUBSET_DEF, roots_in_pointer_derived_vars] >>
  rpt gen_tac >> strip_tac
  >- (drule_all m2v_pointer_mem_origin >> strip_tac >> gvs[is_pointer_preserving_op_def]
      >- (drule_at Any mssa_derived_closed >> metis_tac[])
      >- metis_tac[SUBSET_DEF, m2v_store_value_scalar] >>
      metis_tac[SUBSET_DEF, m2v_fresh_scalar]) >>
  `inst.inst_opcode <> MSTORE /\ inst.inst_opcode <> MLOAD` by
    (Cases_on `inst.inst_opcode = MSTORE` >> fs[is_pointer_preserving_op_def] >>
     Cases_on `inst.inst_opcode = MLOAD` >> fs[is_pointer_preserving_op_def]) >>
  drule_all m2v_pointer_step_inst_keep >>
  metis_tac[mssa_derived_closed]
QED

Theorem m2v_pointer_reachable_identity[local]:
  fn_pass_step rp (CFP_Simple VP_Mem2Var) unit s f out /\
  wf_function f /\ wf_ssa f /\ all_reachable f ==>
  reachable_fn out.fpo_function = out.fpo_function
Proof
  strip_tac >> drule m2v_row_function >> strip_tac >>
  drule_all m2v_row_cfg >> strip_tac >>
  irule walk_reachable_preserved_phis >> qexists_tac `f` >> simp[] >>
  rpt strip_tac >> drule_all m2v_pointer_step_inst_origin >> strip_tac >>
  gvs[] >> metis_tac[]
QED

Theorem m2v_pointer_observed_back[local]:
  fn_pass_step rp (CFP_Simple VP_Mem2Var) unit s f out /\
  o2_ptr_ok P f /\ m2v_fresh_names_disjoint f /\
  fn_obs out.fpo_function v /\ v IN fn_pv P f ==> fn_obs f v
Proof
  strip_tac >>
  `!g v. fn_obs g v ==> g = out.fpo_function ==> v IN fn_pv P f ==> fn_obs f v`
    suffices_by metis_tac[] >>
  let
    val copy_back =
      rename1 `MEM src (fn_insts f)` >>
      rename1 `MEM w src.inst_outputs` >> rename1 `fn_obs f u` >>
      `w IN fn_pv P f` by
        (simp[fn_pv_def] >> irule mssa_derived_closed >>
         qexistsl_tac [`src`, `u`] >>
         fs[fn_pv_def, is_pointer_preserving_op_def]) >>
      irule (cj 3 fn_obs_rules) >> qexistsl_tac [`src`, `w`] >>
      metis_tac[]
  in
    ho_match_mp_tac fn_obs_ind >> rpt conj_tac >> rpt strip_tac >> gvs[]
    >- (drule_all m2v_pointer_mem_origin >> strip_tac >> gvs[]
        >- (rename1 `MEM src (fn_insts f)` >>
            irule (cj 1 fn_obs_rules) >> qexists_tac `src` >> simp[]) >>
        imp_res_tac m2v_fresh_scalar >> gvs[] >>
        rename1 `MEM src (fn_insts f)` >>
        irule (cj 1 fn_obs_rules) >> qexists_tac `src` >> simp[])
    >- (drule_all m2v_pointer_mem_origin >> strip_tac >> gvs[] >>
        rename1 `MEM src (fn_insts f)` >>
        irule (cj 2 fn_obs_rules) >> qexists_tac `src` >> simp[]) >>
    drule_all m2v_pointer_mem_origin >> strip_tac >> gvs[]
    >- copy_back
    >- metis_tac[m2v_store_value_scalar]
    >- metis_tac[m2v_fresh_scalar] >>
    copy_back
  end
QED

Theorem m2v_promo_alloca_only[local]:
  ssa_form f /\ MEM (ao,pv,sz) (m2v_promo_list f) ==>
  ao NOTIN pointer_derived_vars f (ptr_roots P f DIFF alloca_roots f)
Proof
  strip_tac >> drule m2v_promo_list_is_alloca >> strip_tac >>
  strip_tac >>
  `ao IN alloca_roots f` by
    (simp[alloca_roots_def] >> qexists_tac `inst` >> simp[inst_output_def]) >>
  mp_tac (Q.INST [`fn` |-> `f`, `v` |-> `ao`, `inst` |-> `inst`,
                  `roots` |-> `ptr_roots P f DIFF alloca_roots f`]
    mssa_derived_definition) >>
  simp[mssa_nonalloca_roots_finite, is_pointer_preserving_op_def]
QED

Theorem m2v_inserted_mstore_use[local]:
  i.inst_opcode = MSTORE /\ i.inst_operands = [Var ao; Var pv] /\
  pv NOTIN roots /\ ao <> pv ==> ptr_use_o2_ok P roots i
Proof
  simp[ptr_use_o2_ok_def, is_pointer_preserving_op_def, ptr_addr_only_def,
       m2v_mstore_read_ops, mem_write_ops_def] >> metis_tac[]
QED

Theorem m2v_target_pointer_use[local]:
  fn_pass_step rp (CFP_Simple VP_Mem2Var) unit s f out /\
  o2_ptr_ok P f /\ m2v_fresh_names_disjoint f /\
  pre_fmp_syntax_ok out.fpo_function /\
  MEM j (fn_insts out.fpo_function) ==>
  j.inst_opcode <> BUMP /\
  ((j.inst_opcode = SETFMP /\ pre_fmp_syntax_ok out.fpo_function) \/
   j.inst_opcode <> MEMTOP /\ j.inst_opcode <> DRET /\
   j.inst_opcode <> GETFMP /\ j.inst_opcode <> SETFMP /\
   j.inst_opcode <> RETFMP /\ j.inst_opcode <> FMP_PARAM /\
   ((j.inst_opcode = ISTORE \/ j.inst_opcode = ILOAD) ==>
     !v. MEM (Var v) j.inst_operands ==> v NOTIN fn_pv P f) /\
   ptr_use_o2_ok P (fn_pv P f) j)
Proof
  strip_tac >>
  drule_all m2v_pointer_mem_origin >> strip_tac >> gvs[]
  >- (qpat_x_assum `o2_ptr_ok _ _` (mp_tac o cj 2 o REWRITE_RULE [o2_ptr_ok_def]) >>
      disch_then drule >> simp[] >> metis_tac[])
  >- simp[ptr_use_o2_ok_def, is_pointer_preserving_op_def]
  >- simp[ptr_use_o2_ok_def, is_pointer_preserving_op_def] >>
  irule m2v_inserted_mstore_use >> simp[] >>
  conj_tac
  >- metis_tac[m2v_fresh_names_disjoint_def, MEM] >>
  metis_tac[m2v_fresh_scalar]
QED

Theorem m2v_pointer_defs_step[local]:
  fn_pass_step rp (CFP_Simple VP_Mem2Var) unit s f out /\
  o2_ptr_ok P f /\ m2v_fresh_names_disjoint f /\ ssa_form f /\
  fn_pv P out.fpo_function = fn_pv P f ==>
  ptr_defs_ok P out.fpo_function
Proof
  strip_tac >>
  drule ssa_form_implies_ptr_defs_ok >> disch_then (qspec_then `P` assume_tac) >>
  drule m2v_pointer_step_rewrites >> strip_tac >>
  drule m2v_pointer_roots >> strip_tac >>
  simp[ptr_defs_ok_def] >> rpt strip_tac >>
  `fn_obs out.fpo_function v` by fs[IN_DEF] >>
  drule_all m2v_pointer_observed_back >> strip_tac >>
  drule_all m2v_pointer_mem_origin >> strip_tac >> gvs[]
  >- (qpat_x_assum `ptr_defs_ok _ _` (mp_tac o REWRITE_RULE [ptr_defs_ok_def]) >>
      disch_then (qspecl_then [`i`, `v`] mp_tac) >> fs[IN_DEF])
  >- metis_tac[m2v_fresh_scalar] >>
  qpat_x_assum `ptr_defs_ok _ _` (mp_tac o REWRITE_RULE [ptr_defs_ok_def]) >>
  disch_then (qspecl_then [`i`, `v`] mp_tac) >>
  fs[is_pointer_preserving_op_def, IN_DEF]
QED

Theorem m2v_fn_static_o2_ptr_ok[local]:
  fn_pass_step rp (CFP_Simple VP_Mem2Var) unit s f out /\
  wf_function f /\ wf_ssa f /\ all_reachable f /\
  pre_fmp_syntax_ok f /\ EVERY (\v. ~isPREFIX "alloca_" v) (fn_ir_vars f) /\
  o2_ptr_ok P f ==>
  o2_ptr_ok P out.fpo_function /\ o2_ptr_ok P (reachable_fn out.fpo_function) /\
  ptr_defs_ok P out.fpo_function
Proof
  strip_tac >> drule_all m2v_pointer_reachable_identity >> strip_tac >>
  drule_all m2v_row_fresh_names_disjoint >> strip_tac >>
  drule_all o2_mem2var_pre_fmp_syntax_ok >> strip_tac >>
  drule m2v_pointer_step_rewrites >> strip_tac >>
  drule m2v_pointer_roots >> strip_tac >>
  `ssa_form f` by fs[wf_ssa_def] >>
  `!roots. FINITE roots /\ roots SUBSET ptr_roots P f ==>
     pointer_derived_vars out.fpo_function roots = pointer_derived_vars f roots` by
    (rpt strip_tac >> drule_all m2v_pointer_closure >> simp[]) >>
  `alloca_roots f SUBSET ptr_roots P f` by simp[ptr_roots_def, SUBSET_DEF] >>
  `pointer_derived_vars out.fpo_function (ptr_roots P f) =
    pointer_derived_vars f (ptr_roots P f)` by simp[mssa_ptr_roots_finite] >>
  `fn_pv P out.fpo_function = fn_pv P f` by simp[fn_pv_def] >>
  `pointer_derived_vars out.fpo_function (alloca_roots f) =
    pointer_derived_vars f (alloca_roots f)` by simp[FINITE_alloca_roots] >>
  `pointer_derived_vars out.fpo_function (ptr_roots P f DIFF alloca_roots f) =
    pointer_derived_vars f (ptr_roots P f DIFF alloca_roots f)` by
    simp[mssa_nonalloca_roots_finite] >>
  `o2_ptr_ok P out.fpo_function` by
    (rewrite_tac [o2_ptr_ok_def] >> rpt conj_tac
      >- fs[o2_ptr_ok_def]
      >- (simp[] >> rpt strip_tac >> drule_all m2v_target_pointer_use >> simp[])
      >- (fs[o2_ptr_ok_def, affine_pointer_ops_def] >>
          rpt gen_tac >> strip_tac >> drule_all m2v_pointer_step_inst_origin >>
          strip_tac >> gvs[] >> metis_tac[])
      >- (qpat_assum `o2_ptr_ok P f`
            (assume_tac o REWRITE_RULE [phi_ptr_ok_def] o cj 4 o
              REWRITE_RULE [o2_ptr_ok_def]) >>
          simp[phi_ptr_ok_def] >> rpt gen_tac >> strip_tac >> drule_all m2v_pointer_step_inst_origin >>
          strip_tac >> gvs[] >>
          qpat_x_assum `!bb inst. MEM bb f.fn_blocks /\ _ ==> _`
            (qspecl_then [`b`, `i`] mp_tac) >>
          impl_tac >- metis_tac[] >>
          strip_tac >> simp[] >> strip_tac >>
          `w IN fn_pv P f` by
            (simp[fn_pv_def] >> irule mssa_derived_closed >>
             qexistsl_tac [`i`, `v`] >>
             fs[fn_pv_def, is_pointer_preserving_op_def, fn_insts_def,
                fn_insts_blocks_MEM] >> metis_tac[]) >>
          `fn_obs f w` by (irule m2v_pointer_observed_back >> metis_tac[IN_DEF]) >>
          metis_tac[IN_DEF]) >>
      simp[] >> rpt strip_tac >> drule_all m2v_pointer_mem_origin >>
      strip_tac >> gvs[]
      >- (fs[o2_ptr_ok_def] >> metis_tac[]) >>
      gvs[mem_write_ops_def] >> metis_tac[m2v_promo_alloca_only]) >>
  simp[] >> drule_all m2v_pointer_defs_step >> simp[]
QED

(* Mem2Var at 9.  Its output is not in SSA form, so ptr_defs_ok is owed
   here; its input is (R8 at 8), so the input owes none.  P is the input's:
   at another P the row can hold at the output and ptr_defs_ok fail. *)
Theorem m2v_stage_static_o2_ptr_ok:
  ctx_pass_stage rpolicy (CFP_Simple VP_Mem2Var) view C C' /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_djmp_inv 8) C.ctx_functions /\
  EVERY (\fn. o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn)) C.ctx_functions ==>
  EVERY (\fn. o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn) /\ ptr_defs_ok P fn)
    C'.ctx_functions
Proof
  simp[ctx_pass_stage_def, o1_ctx_shape_at_def, EVERY_MEM] >>
  strip_tac >> gen_tac >> disch_tac >>
  drule_all_then strip_assume_tac LIST_REL_MEM_IMP_R >> gvs[] >>
  qpat_assum `!f. MEM f C.ctx_functions ==> o1_fn_shape_at _ _ _`
    (drule_then assume_tac) >>
  qpat_assum `!f. MEM f C.ctx_functions ==> o2_fn_row_djmp_inv _ _`
    (drule_then assume_tac) >>
  qpat_assum `!f. MEM f C.ctx_functions ==> o2_ptr_ok _ _ /\ _`
    (drule_then strip_assume_tac) >>
  fs[o2_fn_row_djmp_inv_def, o2_fn_row_def, o1_fn_shape_at_def, Excl "isPREFIX"] >>
  drule_all m2v_fn_static_o2_ptr_ok >> simp[]
QED

Theorem af_ptr_inst_map[local]:
  MEM t (fn_insts (af_transform_function fn)) <=>
  ?i. MEM i (fn_insts fn) /\
      t = af_transform_inst (dfg_build_function fn) (af_compute_fn_var_info fn) i
Proof
  simp[fn_insts_def, fn_insts_blocks_flat, af_transform_function_def,
       af_transform_block_def, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  eq_tac >> rw[] >> gvs[MEM_MAP] >> metis_tac[]
QED

Theorem af_extract_var_input[local]:
  af_extract_val_lit i = SOME (src,lit) \/
  af_extract_sub_val_lit i = SOME (src,lit) ==>
  !v. MEM (Var v) i.inst_operands <=> src = Var v
Proof
  rw[af_extract_val_lit_def, af_extract_sub_val_lit_def, AllCaseEqs()] >>
  Cases_on `lit` >> gvs[is_lit_op_def] >> metis_tac[]
QED

Theorem af_ptr_rewrite_operands[local]:
  af_rewrite_inst dfg vi i = SOME t ==>
  ?src base.
    (i.inst_opcode = ADD \/ i.inst_opcode = SUB) /\
    (t.inst_opcode = ADD \/ t.inst_opcode = ASSIGN) /\
    t.inst_outputs = i.inst_outputs /\
    (!v. MEM (Var v) i.inst_operands <=> src = Var v) /\
    (!v. MEM (Var v) t.inst_operands <=>
         af_effective_base dfg {} src base = Var v)
Proof
  simp[af_rewrite_inst_def, AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  FIRST [rename1 `af_extract_val_lit i = SOME (src,lit)`,
         rename1 `af_extract_sub_val_lit i = SOME (src,lit)`] >>
  qexists_tac `src` >>
  qpat_assum `vi_base _ = SOME _` (EXISTS_TAC o rand o rhs o concl) >>
  simp[] >> metis_tac[af_extract_var_input]
QED

Theorem af_effective_base_property:
  !dfg seen cur base.
    (!v prod src. dfg_get_def dfg v = SOME prod /\
      (prod.inst_opcode = ASSIGN \/ prod.inst_opcode = ADD) /\
      (!w. MEM (Var w) prod.inst_operands <=> src = Var w) /\
      P (Var v) ==> P src) /\ P cur ==>
    P (af_effective_base dfg seen cur base)
Proof
  ho_match_mp_tac af_effective_base_ind >> rpt gen_tac >> strip_tac >>
  strip_tac >> rename1 `P (af_effective_base dfg seen cur goal_base)` >>
  ONCE_REWRITE_TAC[af_effective_base_def] >>
  Cases_on `cur = goal_base` >> gvs[] >>
  Cases_on `cur` >> gvs[] >>
  rename1 `P (Var u)` >>
  Cases_on `LENGTH (dfg_get_uses dfg u) > 1` >> simp[] >>
  Cases_on `dfg_get_def dfg u` >> fs[] >>
  rename1 `dfg_get_def dfg u = SOME prod` >>
  Cases_on `prod.inst_id IN seen` >> fs[] >>
  Cases_on `prod.inst_opcode = ASSIGN` >> fs[]
  >- (Cases_on `prod.inst_operands` >> fs[] >>
      Cases_on `t` >> fs[] >>
      qpat_assum `_ /\ P h ==> _` irule >> conj_tac
      >- (qpat_assum `!v prod src. _ ==> P src`
            (qspecl_then [`u`,`prod`,`h`] mp_tac) >>
          asm_simp_tac bool_ss [MEM, EQ_SYM_EQ]) >>
      first_assum ACCEPT_TAC) >>
  Cases_on `prod.inst_opcode = ADD` >> fs[] >>
  Cases_on `af_extract_val_lit prod` >> fs[] >>
  PairCases_on `x` >> fs[] >>
  rename1 `P (af_effective_base dfg _ src goal_base)` >>
  (sg `!w. MEM (Var w) prod.inst_operands <=> src = Var w` >-
     (Cases_on `prod.inst_opcode = ADD` >> gvs[af_extract_val_lit_def, AllCaseEqs()] >>
      rpt gen_tac >> eq_tac >> strip_tac >> gvs[is_lit_op_def])) >>
  `P src` by
    (qpat_assum `!v prod src. _ ==> P src`
       (qspecl_then [`u`,`prod`,`src`] mp_tac) >>
     impl_tac >- metis_tac[] >>
     simp[]) >>
  qpat_assum `_ /\ P src ==> P (af_effective_base _ _ src _)` mp_tac >>
  metis_tac[]
QED

Theorem af_ptr_inst_cases:
  t = af_transform_inst (dfg_build_function fn) (af_compute_fn_var_info fn) i ==>
  t = i \/
  ?src base.
    (i.inst_opcode = ADD \/ i.inst_opcode = SUB) /\
    (t.inst_opcode = ADD \/ t.inst_opcode = ASSIGN) /\
    t.inst_outputs = i.inst_outputs /\
    (!v. MEM (Var v) i.inst_operands <=> src = Var v) /\
    (!v. MEM (Var v) t.inst_operands <=>
         af_effective_base (dfg_build_function fn) {} src base = Var v)
Proof
  rw[af_transform_inst_def, AllCaseEqs()] >>
  disj2_tac >> drule af_ptr_rewrite_operands >> simp[]
QED

Theorem af_ptr_root_insts[local]:
  (i.inst_opcode = ALLOCA \/ i.inst_opcode = DALLOCA \/ i.inst_opcode = PARAM) ==>
  (MEM i (fn_insts (af_transform_function fn)) <=> MEM i (fn_insts fn))
Proof
  simp[af_ptr_inst_map] >> disch_tac >> eq_tac
  >- (strip_tac >> drule af_ptr_inst_cases >> strip_tac >>
      qpat_x_assum `i.inst_opcode = ALLOCA \/ _` strip_assume_tac >> gvs[]) >>
  strip_tac >> qexists_tac `i` >>
  qpat_x_assum `i.inst_opcode = ALLOCA \/ _` strip_assume_tac >>
  gvs[af_transform_inst_def, af_rewrite_inst_def]
QED

Theorem af_effective_base_observed[local]:
  af_effective_base (dfg_build_function fn) seen src target = Var w ==>
  (!v. src = Var v ==> fn_obs fn v) ==> fn_obs fn w
Proof
  rpt disch_tac >>
  qspec_then `dfg_build_function fn` mp_tac
    (Q.INST [`P` |-> `\op. !v. op = Var v ==> v IN fn_obs fn`]
       af_effective_base_property) >>
  disch_then (qspecl_then [`seen`,`src`,`target`] mp_tac) >>
  simp[IN_DEF] >> disch_then irule >> rpt strip_tac >>
  drule dfg_build_function_correct >> strip_tac >>
  metis_tac[fn_obs_output_operand, IN_DEF]
QED

Theorem af_effective_base_derived:
  FINITE roots /\
  af_effective_base (dfg_build_function fn) seen src target = Var w /\
  w IN pointer_derived_vars fn roots ==>
  ?v. src = Var v /\ v IN pointer_derived_vars fn roots
Proof
  strip_tac >> CCONTR_TAC >> gvs[] >>
  mp_tac (Q.INST [`P` |-> `\op. !v. op = Var v ==> v NOTIN pointer_derived_vars fn roots`]
    af_effective_base_property |> Q.SPECL [`dfg_build_function fn`,`seen`,`src`,`target`]
    |> CONV_RULE (DEPTH_CONV BETA_CONV)) >>
  impl_tac >- (
    reverse conj_tac >- metis_tac[] >>
    rpt strip_tac >> drule dfg_build_function_correct >> strip_tac >>
    gvs[is_pointer_preserving_op_def] >>
    metis_tac[pointer_derived_vars_edge, is_pointer_preserving_op_def]) >>
  simp[]
QED

Theorem af_ptr_derived_subset[local]:
  FINITE roots ==>
  pointer_derived_vars (af_transform_function fn) roots SUBSET
  pointer_derived_vars fn roots
Proof
  strip_tac >> irule ptr_derived_least >>
  simp[pointer_derived_vars_roots, af_ptr_inst_map, PULL_EXISTS] >>
  rpt strip_tac >>
  qabbrev_tac `t = af_transform_inst (dfg_build_function fn) (af_compute_fn_var_info fn) i` >>
  `t = af_transform_inst (dfg_build_function fn) (af_compute_fn_var_info fn) i` by simp[Abbr `t`] >>
  drule af_ptr_inst_cases >> strip_tac >> gvs[] >>
  metis_tac[af_effective_base_derived, pointer_derived_vars_edge,
            is_pointer_preserving_op_def]
QED

Theorem af_ptr_obs_subset[local]:
  fn_obs (af_transform_function fn) SUBSET fn_obs fn
Proof
  `!g v. fn_obs g v ==> !fn. g = af_transform_function fn ==> fn_obs fn v`
    suffices_by (simp[SUBSET_DEF, IN_DEF] >> metis_tac[]) >>
  ho_match_mp_tac fn_obs_ind >>
  simp[af_ptr_inst_map, PULL_EXISTS] >>
  rpt strip_tac >> gvs[af_ptr_inst_map] >>
  qabbrev_tac `t = af_transform_inst (dfg_build_function fn) (af_compute_fn_var_info fn) i` >>
  `t = af_transform_inst (dfg_build_function fn) (af_compute_fn_var_info fn) i` by simp[Abbr `t`] >>
  drule af_ptr_inst_cases >> qpat_x_assum `t = af_transform_inst _ _ _` kall_tac >>
  qunabbrev_tac `t` >> strip_tac >> gvs[] >>
  FIRST [qpat_assum `af_effective_base _ _ _ _ = Var _`
           (irule o MATCH_MP af_effective_base_observed), ALL_TAC] >>
  rpt strip_tac >>
  FIRST [
    irule (el 1 (CONJUNCTS fn_obs_rules)) >> qexists_tac `i` >> gvs[] >> NO_TAC,
    irule (el 2 (CONJUNCTS fn_obs_rules)) >> qexists_tac `i` >> gvs[] >> NO_TAC,
    rename1 `MEM out i.inst_outputs` >> irule (el 3 (CONJUNCTS fn_obs_rules)) >>
    qexistsl_tac [`i`,`out`] >> gvs[] >> metis_tac[]]
QED

Theorem af_effective_base_nrc_path[local]:
  ssa_form fn /\
  MEM root (fn_insts fn) /\ MEM r root.inst_outputs /\
  (root.inst_opcode = ALLOCA \/ root.inst_opcode = DALLOCA \/
   root.inst_opcode = PARAM) /\
  (!u v. R u v <=> ?i. MEM i (fn_insts fn) /\
    is_pointer_preserving_op i.inst_opcode /\ MEM (Var u) i.inst_operands /\
    MEM v i.inst_outputs) /\ NRC R n r v ==>
  ?k u. k <= n /\ NRC R k r u /\
    af_effective_base (dfg_build_function fn) seen (Var v) target = Var u
Proof
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  mp_tac (Q.INST [`P` |-> `\op. ?k u. k <= n /\ NRC R k r u /\ op = Var u`]
    af_effective_base_property |> Q.SPECL [`dfg_build_function fn`,`seen`,`Var v`,`target`]
    |> CONV_RULE (DEPTH_CONV BETA_CONV)) >>
  impl_tac >- (
    reverse conj_tac >- metis_tac[arithmeticTheory.LESS_EQ_REFL] >>
    rpt gen_tac >> DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
    drule dfg_build_function_correct >> strip_tac >>
    qpat_x_assum `?k u. _` strip_assume_tac >> gvs[] >>
    (Cases_on `k`
     >- (gvs[] >> sg `root = prod` >- metis_tac[allocaRemapSSATheory.ssa_unique_output] >> gvs[]) >>
     fs[arithmeticTheory.NRC_SUC_RECURSE_LEFT] >>
     qpat_assum `!u v. R u v <=> _` (qspecl_then [`z`,`u`] mp_tac) >>
     simp[] >> strip_tac >>
     sg `i = prod` >- metis_tac[allocaRemapSSATheory.ssa_unique_output] >>
     gvs[] >> metis_tac[arithmeticTheory.LESS_EQ_SUC_REFL, arithmeticTheory.LESS_EQ_TRANS])) >>
  simp[]
QED

Theorem af_ptr_path_carry[local]:
  ssa_form fn /\ FINITE roots /\ r IN roots /\
  MEM root (fn_insts fn) /\ MEM r root.inst_outputs /\
  (root.inst_opcode = ALLOCA \/ root.inst_opcode = DALLOCA \/
   root.inst_opcode = PARAM) /\
  (!u v. R u v <=> ?i. MEM i (fn_insts fn) /\
    is_pointer_preserving_op i.inst_opcode /\ MEM (Var u) i.inst_operands /\
    MEM v i.inst_outputs) ==>
  !n v. NRC R n r v ==> v IN pointer_derived_vars (af_transform_function fn) roots
Proof
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  completeInduct_on `n` >> Cases_on `n`
  >- (simp[] >> metis_tac[pointer_derived_vars_roots, SUBSET_DEF]) >>
  fs[arithmeticTheory.NRC_SUC_RECURSE_LEFT] >>
  rpt strip_tac >>
  qabbrev_tac `t = af_transform_inst (dfg_build_function fn) (af_compute_fn_var_info fn) i` >>
  `t = af_transform_inst (dfg_build_function fn) (af_compute_fn_var_info fn) i` by simp[Abbr `t`] >>
  `MEM t (fn_insts (af_transform_function fn))` by metis_tac[af_ptr_inst_map] >>
  (Cases_on `t = i` >-
     (gvs[] >> irule pointer_derived_vars_edge >> simp[] >> qexistsl_tac [`i`,`z`] >>
      simp[] >> metis_tac[prim_recTheory.LESS_SUC_REFL]) >>
   drule af_ptr_inst_cases >> strip_tac >> gvs[] >>
   rename1 `!u. MEM (Var u) t.inst_operands <=>
                af_effective_base (dfg_build_function fn) {} (Var z) lattice = Var u` >>
   (mp_tac (Q.INST [`n` |-> `n'`, `v` |-> `z`, `seen` |-> `{}:num set`,
                    `target` |-> `lattice`] af_effective_base_nrc_path) >>
    impl_tac >- simp[] >> strip_tac >>
    rename1 `NRC R k r u` >>
    irule pointer_derived_vars_edge >> simp[] >> qexistsl_tac [`t`,`u`] >>
    simp[is_pointer_preserving_op_def] >>
    metis_tac[arithmeticTheory.LESS_EQ_IFF_LESS_SUC]))
QED

Theorem af_ptr_closure:
  ssa_form fn /\ FINITE roots /\
  (!r. r IN roots ==> ?i. MEM i (fn_insts fn) /\ MEM r i.inst_outputs /\
    (i.inst_opcode = ALLOCA \/ i.inst_opcode = DALLOCA \/ i.inst_opcode = PARAM)) ==>
  pointer_derived_vars (af_transform_function fn) roots = pointer_derived_vars fn roots
Proof
  strip_tac >> irule SUBSET_ANTISYM >> simp[af_ptr_derived_subset] >>
  qabbrev_tac `R = \u v. ?i. MEM i (fn_insts fn) /\
    is_pointer_preserving_op i.inst_opcode /\ MEM (Var u) i.inst_operands /\
    MEM v i.inst_outputs` >>
  `!u v. R u v <=> ?i. MEM i (fn_insts fn) /\
    is_pointer_preserving_op i.inst_opcode /\ MEM (Var u) i.inst_operands /\
    MEM v i.inst_outputs` by simp[Abbr `R`] >>
  `!v. v IN pointer_derived_vars fn roots ==> ?r n. r IN roots /\ NRC R n r v` by
    (mp_tac (Q.INST [`X` |-> `\v. ?r n. r IN roots /\ NRC R n r v`]
       pointer_derived_vars_induction |> CONV_RULE (DEPTH_CONV BETA_CONV)) >>
     impl_tac >- (simp[] >> conj_tac
       >- (rpt strip_tac >> qexistsl_tac [`v`,`0`] >> simp[]) >>
       metis_tac[arithmeticTheory.NRC_SUC_RECURSE_LEFT]) >> simp[]) >>
  rw[SUBSET_DEF] >>
  qpat_assum `!v. v IN pointer_derived_vars fn roots ==> _` (drule_then strip_assume_tac) >>
  qpat_assum `!r. r IN roots ==> _` (drule_then strip_assume_tac) >>
  metis_tac[af_ptr_path_carry]
QED

(* The between-text of af_stage_static_o2_ptr_ok's first conjunct.  The pass
   keeps the pointer-derived variables of o2_ptr_ok's three root sets, each
   taken at the function's own roots, and adds no observed variable; the
   PHIs are the input's.  Givers at af_stage_static_o2_ptr_ok: wf_function
   and fn_inst_wf the shape, wf_ssa the row (R8 at 3 and 14). *)
Theorem af_transform_function_ptr_vars:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn ==>
  fn_pv P (af_transform_function fn) = fn_pv P fn /\
  pointer_derived_vars (af_transform_function fn)
      (alloca_roots (af_transform_function fn)) =
    pointer_derived_vars fn (alloca_roots fn) /\
  pointer_derived_vars (af_transform_function fn)
      (ptr_roots P (af_transform_function fn) DIFF
       alloca_roots (af_transform_function fn)) =
    pointer_derived_vars fn (ptr_roots P fn DIFF alloca_roots fn) /\
  fn_obs (af_transform_function fn) SUBSET fn_obs fn
Proof
  strip_tac >>
  `alloca_roots (af_transform_function fn) = alloca_roots fn` by
    (simp[EXTENSION, alloca_roots_def] >> metis_tac[af_ptr_root_insts]) >>
  `(af_transform_function fn).fn_name = fn.fn_name` by simp[af_transform_function_def] >>
  `ptr_roots P (af_transform_function fn) = ptr_roots P fn` by
    (simp[ptr_roots_def, EXTENSION] >> metis_tac[af_ptr_root_insts]) >>
  `!roots. roots SUBSET ptr_roots P fn ==>
     pointer_derived_vars (af_transform_function fn) roots =
       pointer_derived_vars fn roots` by
    (rpt strip_tac >> irule af_ptr_closure >> simp[] >>
     conj_tac >-
       (fs[SUBSET_DEF, ptr_roots_def, alloca_roots_def] >>
        metis_tac[inst_output_member]) >>
     metis_tac[wf_ssa_def, SUBSET_FINITE, mssa_ptr_roots_finite]) >>
  simp[fn_pv_def, af_ptr_obs_subset] >>
  first_x_assum irule >> simp[ptr_roots_def, SUBSET_DEF]
QED

Theorem inliner_param_index_before_retpc[local]:
  param_layout_ok f /\ IS_SOME (fn_retpc_param f) /\
  MEM param (fn_insts f) /\ MEM param.inst_opcode [PARAM; FMP_PARAM] /\
  param.inst_operands = [Lit idx] ==>
  w2n idx + 1 <
    LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts f))
Proof
  Cases_on `f.fn_blocks` >>
  simp[param_layout_ok_def, fn_entry_insts_def, entry_block_def,
       fn_retpc_param_def, fn_insts_def, fn_insts_blocks_MEM] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `is_param_opcode param.inst_opcode` by (fs[is_param_opcode_iff] >> metis_tac[]) >>
  `MEM param h.bb_instructions` by
    (fs[no_param_insts_def, EVERY_MEM] >> metis_tac[]) >>
  qabbrev_tac `params = FILTER (\i. is_param_opcode i.inst_opcode) h.bb_instructions` >>
  `MEM param params` by simp[Abbr `params`, MEM_FILTER, is_param_opcode_def] >>
  `?r. MEM r params /\ r.inst_opcode = RETPC_PARAM` by
    (qpat_x_assum `IS_SOME (FIND _ _)` mp_tac >>
     Cases_on `FIND (\inst. inst.inst_opcode = RETPC_PARAM) h.bb_instructions` >>
     simp[] >> drule stackPlanGenTheory.FIND_SOME_MEM >>
     strip_tac >> fs[BETA_THM] >> rename1 `r.inst_opcode = RETPC_PARAM` >>
     qexists_tac `r` >>
     simp_tac bool_ss [Abbr `params`, MEM_FILTER, is_param_opcode_iff] >> simp[]) >>
  drule_then (qx_choosel_then [`users`, `fmp`, `retpc`, `tail`]
    (map_every assume_tac o CONJUNCTS)) canonical_entry_params_from_sound >>
  `EVERY (\i. is_param_opcode i.inst_opcode) params` by
    simp[Abbr `params`, EVERY_MEM, MEM_FILTER] >>
  `tail = []` by
    (Cases_on `tail` >> simp[] >>
     rename1 `no_param_insts (j :: js)` >>
     `MEM j params` by (qpat_assum `params = _` (fn th => simp[th, MEM_APPEND])) >>
     fs[no_param_insts_def, EVERY_MEM] >>
     qpat_assum `!i. MEM i params ==> _` (qspec_then `j` mp_tac) >> simp[]) >>
  `retpc <> []` by
    (strip_tac >>
     qpat_assum `fmp = [] \/ _` strip_assume_tac >>
     gvs[MEM_APPEND, EVERY_MEM] >>
     qpat_assum `!inst. MEM inst users ==> _` (drule_then mp_tac) >> simp[]) >>
  `MEM param (users ++ fmp)` by
    (qpat_x_assum `MEM param params` mp_tac >>
     qpat_assum `retpc = [] \/ _` strip_assume_tac >>
     simp[MEM_APPEND] >> rpt strip_tac >> gvs[]) >>
  `param_insts_from 0 (users ++ fmp)` by
    (qpat_x_assum `param_insts_from 0 (users ++ fmp ++ retpc)` mp_tac >>
     simp[param_insts_from_append]) >>
  qpat_x_assum `MEM param (users ++ fmp)` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  drule_all param_insts_from_el >> simp[param_inst_at_def] >> strip_tac >>
  `w2n (n2w n : 256 word) <= n` by simp[word_n2w_le2] >>
  Cases_on `retpc` >> gvs[] >> decide_tac
QED

(* The call arity at the walk's input, the reachable part of the inliner's
   output.  The O2 inliner shape has every INVOKE pass one value per
   parameter instruction of its callee, a return-pc one included, and the
   parameters numbered from 0 with the return pc last. *)
Theorem inliner_shape_invoke_param_arity:
  inliner_shape_ok_at ShapeO2 C ==> ctx_invoke_param_arity_ok (reachable_ctx C)
Proof
  simp[inliner_shape_ok_at_def, ctx_invoke_param_arity_ok_def] >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  drule lookup_function_MEM >> strip_tac >>
  rename1 `decode_invoke calli = SOME (name,args)` >>
  drule lookup_function_selected_name >> strip_tac >>
  `calli.inst_operands = Label callee.fn_name :: args` by
    gvs[decode_invoke_def, AllCaseEqs()] >>
  qpat_assum `!caller inst callee args. _ ==> IS_SOME _ /\ _`
    (drule_all_then strip_assume_tac) >>
  `param_layout_ok callee` by
    (qpat_x_assum `EVERY (\fn. param_layout_ok fn /\ _) _` mp_tac >>
     simp[EVERY_MEM] >> disch_then drule >> simp[]) >>
  `MEM param.inst_opcode [PARAM; FMP_PARAM]` by simp[] >>
  drule_all inliner_param_index_before_retpc >>
  fs[rotate_invoke_ops_def] >> decide_tac
QED

Overload arity_opcode[local] =
  ``\opc. MEM opc [INVOKE; PARAM; FMP_PARAM]``

Overload arity_origin[local] =
  ``\f j. arity_opcode j.inst_opcode ==>
     ?i. MEM i (fn_insts f) /\ i.inst_opcode = j.inst_opcode /\
         TAKE 1 i.inst_operands = TAKE 1 j.inst_operands /\
         LENGTH i.inst_operands = LENGTH j.inst_operands``

Theorem arity_origin_same[local]:
  MEM i (fn_insts f) ==> arity_origin f i
Proof
  metis_tac[]
QED

Theorem scfg_arity_collapse[local]:
  !f lm vis lbl. EVERY (arity_origin source) (fn_insts f) ==>
    EVERY (arity_origin source) (fn_insts (FST (collapse_dfs f lm vis lbl)))
Proof
  qabbrev_tac `P = arity_origin source` >>
  `!old new i. P i /\ is_terminator i.inst_opcode ==>
     P (canon_jnz_inst (subst_label_inst old new i))` by
    (simp[Abbr `P`] >> rpt gen_tac >> strip_tac >> Cases_on `i.inst_opcode` >>
     gvs[is_terminator_def, subst_label_inst_def, canon_jnz_inst_def] >>
     rpt CASE_TAC >> gvs[]) >>
  `!al bl i. P i ==> P (update_phi_bypass al bl i)` by
    (simp[Abbr `P`] >> rpt gen_tac >> Cases_on `i.inst_opcode = PHI` >>
     rw[update_phi_bypass_def] >> gvs[]) >>
  `!old new i. P i /\ i.inst_opcode = PHI ==>
     P (subst_label_inst old new i)` by simp[Abbr `P`, subst_label_inst_def] >>
  ho_match_mp_tac collapse_dfs_preserves_predicate >> simp[] >> conj_tac
  >- (rpt strip_tac >> irule do_merge_jump_every >> asm_simp_tac bool_ss [] >>
      qexistsl_tac [`a`, `b`, `f`, `lm`, `lm'`] >> simp[]) >>
  rpt strip_tac >> irule chain_merge_every >> asm_simp_tac bool_ss []
QED

Theorem scfg_arity_round[local]:
  EVERY (arity_origin source) (fn_insts f) ==>
  EVERY (arity_origin source) (fn_insts (FST (simplify_cfg_round_with_labels f)))
Proof
  qabbrev_tac `P = arity_origin source` >> strip_tac >>
  `!ps i. P i ==> P (fix_phi_inst ps i)` by
    (simp[Abbr `P`] >> rpt gen_tac >> Cases_on `i.inst_opcode = PHI` >>
     simp[fix_phi_inst_def] >> rpt CASE_TAC >> simp[]) >>
  `EVERY P (fn_insts (fix_all_phis (remove_unreachable_blocks f)))` by
    (irule fix_all_phis_every >> simp[] >> irule remove_unreachable_blocks_every >> simp[]) >>
  simp[simplify_cfg_round_with_labels_def] >>
  Cases_on `fn_entry_label f` >> simp[] >>
  Cases_on `collapse_dfs (fix_all_phis (remove_unreachable_blocks f)) [] [] x` >>
  rename1 `collapse_dfs _ _ _ _ = (g,lm)` >> simp[] >>
  `EVERY P (fn_insts g)` by
    (mp_tac (Q.SPECL [`fix_all_phis (remove_unreachable_blocks f)`, `[]`, `[]`, `x`]
       scfg_arity_collapse) >> fs[Abbr `P`]) >>
  PairCases_on `lm` >> gvs[] >>
  rename1 `collapse_dfs _ _ _ _ = (g,labels,seen)` >>
  irule fix_all_phis_every >> simp[] >>
  irule remove_unreachable_blocks_every >>
  Cases_on `labels = []` >> simp[] >>
  irule subst_block_labels_fn_every >> simp[] >>
  simp[Abbr `P`] >> rpt gen_tac >> Cases_on `i.inst_opcode` >>
  simp[subst_block_labels_inst_def, subst_label_map_inst_def,
       is_block_label_opcode_def, is_terminator_def]
QED

Theorem scfg_arity_iter[local]:
  !n f. EVERY (arity_origin source) (fn_insts f) ==>
    EVERY (arity_origin source) (fn_insts (FST (simplify_cfg_iter_with_labels n f)))
Proof
  qabbrev_tac `P = arity_origin source` >>
  Induct >> simp[simplify_cfg_iter_with_labels_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `simplify_cfg_round_with_labels f` >>
  rename1 `simplify_cfg_round_with_labels f = (g,lm)` >> simp[] >>
  Cases_on `g.fn_blocks = f.fn_blocks` >> simp[] >>
  `EVERY P (fn_insts g)` by (mp_tac scfg_arity_round >> fs[Abbr `P`]) >>
  Cases_on `simplify_cfg_iter_with_labels n g` >>
  qpat_x_assum `!f. EVERY _ _ ==> _` (qspec_then `g` mp_tac) >> simp[]
QED

Theorem scfg_arity[local]:
  EVERY (arity_origin f) (fn_insts (simplify_cfg_fn f))
Proof
  simp[simplify_cfg_fn_def, simplify_cfg_fn_with_labels_def] >>
  irule (SIMP_RULE (srw_ss()) [] scfg_arity_iter) >> simp[EVERY_MEM] >> metis_tac[]
QED

Theorem arity_origin_map[local]:
  MEM i (fn_insts f) /\ inst_wf i /\
  (!l. h (Label l) = Label l) /\ (!w. h (Lit w) = Lit w) ==>
  arity_origin f (i with inst_operands := MAP h i.inst_operands)
Proof
  strip_tac >> simp[] >> strip_tac >>
  qexists_tac `i` >> gvs[inst_wf_def]
QED

Theorem phi_arity[local]:
  EVERY (arity_origin f) (fn_insts (phiTransform$transform_function f))
Proof
  simp_tac bool_ss [EVERY_MEM] >> gen_tac >> disch_tac >>
  drule phi_transform_instruction_origin >> strip_tac >> gvs[arity_origin_same] >>
  Cases_on `phi_single_origin (dfg_build_function f) src` >>
  simp[phiTransformTheory.transform_inst_def, arity_origin_same]
QED

Theorem affine_arity[local]:
  EVERY (arity_origin f) (fn_insts (af_transform_function f))
Proof
  simp[affine_fn_insts, EVERY_MAP] >> simp_tac bool_ss [EVERY_MEM] >>
  qx_gen_tac `i` >> disch_tac >>
  simp[af_transform_inst_def, arity_origin_same] >>
  Cases_on `af_rewrite_inst (dfg_build_function f) (af_compute_fn_var_info f) i` >>
  simp[arity_origin_same] >> drule af_rewrite_inst_cases >> strip_tac >> gvs[]
QED

Theorem sccp_arity[local]:
  fn_inst_wf f /\ sccp_function f = SOME g ==>
  EVERY (arity_origin f) (fn_insts g)
Proof
  strip_tac >> simp_tac bool_ss [EVERY_MEM] >>
  rpt gen_tac >> disch_tac >>
  drule_all sccp_late_inst_origins >> strip_tac >> gvs[arity_origin_same] >>
  `inst_wf i` by metis_tac[fn_inst_wf_def, fn_insts_mem_block] >>
  mp_tac (Q.INST [`h` |-> `const_subst_op vals`] arity_origin_map) >>
  simp[const_subst_op_def]
QED

Theorem assign_elim_arity[local]:
  fn_inst_wf f ==> EVERY (arity_origin f) (fn_insts (assign_elim_function f))
Proof
  strip_tac >> simp_tac bool_ss [EVERY_MEM] >>
  rpt gen_tac >> disch_tac >> drule assign_elim_output_inst >> strip_tac >>
  Cases_on `i.inst_opcode = PHI` >> gvs[arity_origin_same, subst_operands_map_def] >>
  `inst_wf i` by metis_tac[fn_inst_wf_def, fn_insts_mem_block] >>
  qmatch_goalsub_rename_tac `MAP (subst_op_map sub) i.inst_operands` >>
  mp_tac (Q.INST [`h` |-> `subst_op_map sub`] arity_origin_map) >>
  simp[subst_op_map_def]
QED

Theorem make_ssa_step_arity[local]:
  fn_pass_step rp (CFP_Simple VP_MakeSSA) observed s f out /\
  o1_fn_shape_at ShapeO2 C f /\ o2_fn_row 1 f ==>
  EVERY (arity_origin f) (fn_insts out.fpo_function)
Proof
  strip_tac >> drule make_ssa_pass_step_replay >> strip_tac >>
  drule o2_fn_row_one_make_ssa_precondition >> strip_tac >>
  fs[o1_fn_shape_at_def] >>
  drule_all mssa_origin >> strip_tac >>
  simp_tac bool_ss [EVERY_MEM] >> qx_gen_tac `e` >> disch_tac >>
  qpat_x_assum `!i. _ ==> mssa_inst_origin _ _ i` drule >>
  simp[mssa_inst_origin_def] >> strip_tac >> gvs[] >>
  strip_tac >>
  `inst_wf inst` by metis_tac[fn_inst_wf_def, fn_insts_mem_block] >>
  `LENGTH inst.inst_operands = LENGTH e.inst_operands` by
    (qpat_assum `MAP _ e.inst_operands = inst.inst_operands`
       (mp_tac o AP_TERM ``LENGTH : operand list -> num``) >> simp[]) >>
  qexists_tac `inst` >> simp[] >>
  qpat_x_assum `inst_wf inst` mp_tac >> simp[inst_wf_def] >>
  Cases_on `e.inst_operands` >> gvs[] >>
  rename1 `e.inst_operands = op :: ops` >>
  Cases_on `op` >> strip_tac >> gvs[]
QED

Theorem mem2var_step_arity[local]:
  fn_pass_step rp (CFP_Simple VP_Mem2Var) observed s f out ==>
  EVERY (arity_origin f) (fn_insts out.fpo_function)
Proof
  strip_tac >> simp_tac bool_ss [EVERY_MEM] >> qx_gen_tac `e` >>
  disch_tac >> disch_tac >>
  `~MEM e.inst_opcode [ASSIGN; MSTORE; MLOAD]` by gvs[] >>
  drule_all (Q.INST [`i` |-> `e`] m2v_pointer_kept_opcode) >>
  simp[] >> strip_tac >> qexists_tac `e` >> simp[]
QED

Theorem ao_handle_offset_arity_inst[local]:
  arity_opcode (ao_handle_offset_inst i).inst_opcode ==>
  ao_handle_offset_inst i = i
Proof
  simp[ao_handle_offset_inst_def] >> rpt CASE_TAC >> gvs[]
QED

(* RETIRED: the statement names a definition that is gone.
Theorem ao_arity_main[local]:
  fn_inst_wf f /\
  f0 = f with fn_blocks := MAP (\bb. bb with bb_instructions :=
    MAP ao_handle_offset_inst bb.bb_instructions) f.fn_blocks /\
  ao_transform_blocks_supply (dfg_build_function f0) (range_analyze f0)
    (ao_compute_fn_iszero_targets f0) s f0.fn_blocks = (bbs,t) ==>
  EVERY (arity_origin f) (fn_insts_blocks bbs)
Proof
  strip_tac >> drule ao_offset_function_insts >> strip_tac >>
  irule ao_transform_blocks_supply_every >>
  qexistsl_tac [`f0.fn_blocks`, `dfg_build_function f0`, `range_analyze f0`,
    `s`, `t`, `ao_compute_fn_iszero_targets f0`] >>
  asm_simp_tac bool_ss [GSYM fn_insts_def, EVERY_MAP, combinTheory.o_DEF] >>
  simp_tac bool_ss [EVERY_MEM] >> qx_gen_tac `i` >> disch_tac >>
  rpt gen_tac >> disch_tac >> gen_tac >> strip_tac >>
  rename1 `MEM j (ao_transform_inst _ _ lbl idx targets fr (ao_handle_offset_inst i))` >>
  disch_tac >>
  `inst_wf i` by metis_tac[fn_inst_wf_def, fn_insts_mem_block] >>
  `j = ao_resolve_iszero_inst targets (ao_handle_offset_inst i)` by
    (irule ao_transform_inst_protected_origin >>
     simp[ao_handle_offset_inst_wf] >> conj_tac
     >- (qexistsl_tac [`dfg_build_function f0`, `fr`, `idx`, `lbl`, `range_analyze f0`] >>
         gvs[]) >>
     gvs[]) >>
  `ao_handle_offset_inst i = i` by
    (irule ao_handle_offset_arity_inst >> gvs[ao_resolve_iszero_inst_def]) >>
  gvs[ao_resolve_iszero_inst_def] >>
  mp_tac (Q.INST [`h` |-> `ao_resolve_iszero_op targets i.inst_opcode`] arity_origin_map) >>
  simp[ao_resolve_iszero_op_def]
QED
*)
Theorem ao_arity_main[local]:
  fn_inst_wf f /\ fn_inst_ids_distinct f /\
  EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts f) /\
  f0 = f with fn_blocks := MAP (\bb. bb with bb_instructions :=
    MAP ao_handle_offset_inst bb.bb_instructions) f.fn_blocks /\
  FOLDL (ao_visit (range_analyze f) (ao_compute_fn_iszero_targets f0))
    (f0,s) (ao_places f0) = (mid,t) ==>
  EVERY (arity_origin f) (fn_insts mid)
Proof
  strip_tac >> drule ao_offset_function_insts >> strip_tac >>
  qabbrev_tac `P = \i. inst_wf i /\ arity_origin f i` >>
  `EVERY P (fn_insts f0)` by
    (simp[Abbr `P`, EVERY_MAP, combinTheory.o_DEF] >> simp_tac bool_ss [EVERY_MEM] >>
     gen_tac >> disch_tac >> conj_tac >- metis_tac[fn_inst_wf_def, fn_insts_mem_block, ao_handle_offset_inst_wf] >>
     metis_tac[SIMP_RULE (srw_ss()) [] ao_handle_offset_arity_inst]) >>
  `EVERY P (fn_insts mid)` suffices_by simp[Abbr `P`, EVERY_CONJ] >>
  mp_tac (Q.SPECL [`ao_places f0`, `f0`, `s`, `mid`, `t`] (Q.INST
    [`Q` |-> `\ps g t. EVERY P (fn_insts g)`, `ra` |-> `range_analyze f`,
     `targets` |-> `ao_compute_fn_iszero_targets f0`] ao_fold_ids)) >>
  impl_tac >- (conj_tac >- (simp_tac bool_ss [] >> qx_gen_tac `p` >> rpt gen_tac >> strip_tac >>
    rename1 `ao_visit _ _ (g,cur) p = (g1,after)` >> PairCases_on `p` >>
    Cases_on `FIND (\i. i.inst_id = p2) (fn_insts g)` >- gvs[ao_visit_def] >>
    rename1 `FIND _ _ = SOME i` >> Cases_on `ao_alloc_fresh cur` >> rename1 `ao_alloc_fresh _ = (fr,next)` >>
    qabbrev_tac `live = ao_live_targets (dfg_build_function g) (ao_compute_fn_iszero_targets f0)` >>
    qabbrev_tac `out = ao_transform_inst
      (dfg_build_function (ao_put p2 [ao_resolve_iszero_inst live i] g)) (range_analyze f) p0 p1 live fr i` >>
    qabbrev_tac `put = ao_put p2 out g` >>
    imp_res_tac venomInstTheory.FIND_MEM >> imp_res_tac venomInstTheory.FIND_P >>
    `inst_wf i` by fs[EVERY_MEM, Abbr `P`] >>
    `EVERY P out` by
      (simp[Abbr `P`, EVERY_CONJ] >> conj_tac
       >- (simp[Abbr `out`] >> irule ao_transform_inst_wf >> simp[] >>
           qexists_tac `fn_insts f0` >> simp[Abbr `live`, ao_compute_fn_iszero_targets_def, algebraicOptChainProofsTheory.ao_live_targets_subset]) >>
       simp[EVERY_MEM] >> rpt strip_tac >> rename1 `MEM j out` >>
       `j = ao_resolve_iszero_inst live i` by
         (irule ao_transform_inst_protected_origin >> simp[] >> metis_tac[Abbr `out`]) >>
       `arity_origin g j` by
         (mp_tac (Q.INST [`f` |-> `g`, `h` |-> `ao_resolve_iszero_op live i.inst_opcode`]
                    arity_origin_map) >> fs[ao_resolve_iszero_inst_def, ao_resolve_iszero_op_def]) >>
       fs[EVERY_MEM] >> metis_tac[]) >>
    `fn_insts put = FLAT (MAP (\j. if j.inst_id = p2 then out else [j]) (fn_insts g))` by
      simp[Abbr `put`, ao_put_def, fn_insts_def, fn_insts_blocks_flat,
           MAP_MAP_o, combinTheory.o_DEF, MAP_FLAT, rich_listTheory.FLAT_FLAT] >>
    `EVERY P (fn_insts put) /\ set out SUBSET set (fn_insts put)` by
      (fs[EVERY_FLAT, EVERY_MAP, EVERY_MEM, SUBSET_DEF, MEM_FLAT, MEM_MAP, PULL_EXISTS,
          COND_RAND, COND_EXPAND] >> metis_tac[MEM]) >>
    drule ao_alloc_fresh_props >> strip_tac >>
    `fn_inst_ids_distinct put` by (simp[Abbr `put`] >> irule ao_put_ids_distinct >>
      simp[] >> qexistsl_tac [`fr`, `cur`, `next`] >> simp[Abbr `out`, ao_transform_inst_layout]) >>
    `ao_cmp_flip_function_supply (dfg_build_function put) next out put = (g1,after)` by
      (gvs[ao_visit_def, Abbr `put`, Abbr `out`, Abbr `live`] >> metis_tac[ao_visit_flip_dfg]) >>
    cheat) >> qpat_assum `EVERY P (fn_insts f0)` (fn th => REWRITE_TAC [th]) >>
    fs[ao_fn_inst_ids_distinct_alt, EVERY_MAP, MAP_MAP_o, combinTheory.o_DEF, ao_handle_offset_inst_shape]) >> simp[]
QED

(* RETIRED: the statement applies ao_cmp_flip_function_supply with its old arguments.
Theorem ao_arity_comparators[local]:
  fn_inst_ids_distinct f /\ EVERY (arity_origin source) (fn_insts f) /\
  ao_cmp_flip_function_supply (dfg_build_function f) s f = (g,t) ==>
  EVERY (arity_origin source) (fn_insts g)
Proof
  strip_tac >>
  Cases_on `ao_cmp_flip_scan (dfg_build_function f) (fn_insts f)` >>
  PairCases_on `r` >>
  rename1 `ao_cmp_flip_scan _ _ = (flips,removes,inserts)` >>
  fs[ao_cmp_flip_function_supply_def] >>
  Cases_on `NULL flips` >> gvs[] >>
  Cases_on `ao_name_inserts_supply s inserts` >>
  gvs[ao_cmp_flip_apply_fn_insts] >>
  drule_all_then strip_assume_tac ao_cmp_flip_scan_lookup_safety >>
  rename1 `ao_name_inserts_supply s inserts = (named,t)` >>
  simp_tac bool_ss [EVERY_MEM, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  map_every qx_gen_tac [`j`,`i`] >> strip_tac >> disch_tac >>
  `j = i` by
    (Cases_on `ALOOKUP flips i.inst_id`
     >- (fs[ao_cmp_flip_apply_inst_def] >>
         Cases_on `MEM i.inst_id removes` >> gvs[] >>
         Cases_on `ALOOKUP named i.inst_id` >> gvs[] >>
         rename1 `ALOOKUP named i.inst_id = SOME entry` >>
         PairCases_on `entry` >> gvs[] >>
         rename1 `ALOOKUP named i.inst_id = SOME (v,id,z)` >>
         `?c. MEM (i.inst_id,v,c) inserts` by metis_tac[ALOOKUP_MEM, ao_cmp_named_origin] >>
         fs[ao_fn_inst_ids_distinct_alt] >>
         drule_all ao_cmp_insert_lookup_cert >> simp[]) >>
     rename1 `ALOOKUP flips i.inst_id = SOME flip_spec` >>
     PairCases_on `flip_spec` >>
     rename1 `ALOOKUP flips i.inst_id = SOME (opc,w,arg)` >>
     `is_comparator opc` by metis_tac[] >>
     gvs[ao_cmp_flip_apply_inst_def, is_comparator_def]) >>
  gvs[EVERY_MEM]
QED
*)

Theorem ao_arity_post[local]:
  EVERY (arity_origin source) (fn_insts f) ==>
  EVERY (arity_origin source) (fn_insts (ao_post_flip_cmp_function f))
Proof
  simp_tac bool_ss [ao_post_cmp_function_insts, EVERY_MAP, combinTheory.o_DEF] >>
  simp_tac bool_ss [EVERY_MEM] >>
  strip_tac >> qx_gen_tac `i` >> disch_tac >> disch_tac >>
  `ao_post_flip_cmp_inst i = i` by
    (fs[ao_post_flip_cmp_inst_def] >>
     rpt CASE_TAC >> gvs[is_comparator_def,
                         flip_comparison_opcode_def]) >>
  fs[]
QED

(* TEMPORARILY CHEATED - the proof predates the ordered AlgebraicOptimization definition
Proof
  strip_tac >>
  drule fn_pass_step_input_covers_fn >> strip_tac >>
  `wf_function f /\ fn_inst_wf f /\ fn_shape_ok_at ShapeO2 f` by fs[o1_fn_shape_at_def] >>
  `EVERY o2_label_positions_ok (fn_insts f)` by
    fs[fn_shape_ok_at_def, inst_shape_ok_at_def, EVERY_MEM] >>
  `?t. ao_transform_function_supply s f = (out.fpo_function,t)` by
    (Cases_on `ao_transform_function_supply s f` >>
     gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def]) >>
  qabbrev_tac `f0 = f with fn_blocks := MAP (\bb. bb with bb_instructions :=
    MAP ao_handle_offset_inst bb.bb_instructions) f.fn_blocks` >>
  Cases_on `ao_transform_blocks_supply (dfg_build_function f0) (range_analyze f0)
    (ao_compute_fn_iszero_targets f0) s f0.fn_blocks` >>
  rename1 `ao_transform_blocks_supply _ _ _ _ _ = (bbs,s1)` >>
  qabbrev_tac `mid = f0 with fn_blocks := bbs` >>
  Cases_on `ao_cmp_flip_function_supply (dfg_build_function mid) s1 mid` >>
  rename1 `ao_cmp_flip_function_supply _ _ mid = (cmp,s2)` >>
  `out.fpo_function = ao_post_flip_cmp_function cmp` by gvs[ao_transform_function_supply_def] >>
  `fn_inst_ids_distinct mid` by
    (mp_tac (Q.SPECL [`f`, `f0`, `s`, `bbs`, `s1`, `mid`]
        ao_main_function_wf_and_bound) >>
     simp[Abbr `f0`, Abbr `mid`, wf_function_def]) >>
  `EVERY (arity_origin f) (fn_insts mid)` by
    (mp_tac (Q.INST [`t` |-> `s1`] ao_arity_main) >>
     simp[Abbr `f0`, Abbr `mid`, fn_insts_def]) >>
  mp_tac (Q.INST [`f` |-> `cmp`, `source` |-> `f`] ao_arity_post) >>
  impl_tac
  >- (mp_tac (Q.INST [`f` |-> `mid`, `g` |-> `cmp`, `s` |-> `s1`,
                     `t` |-> `s2`, `source` |-> `f`] ao_arity_comparators) >> simp[]) >>
  simp[]
QED
*)
Theorem ao_step_arity[local]:
  o1_fn_shape_at ShapeO2 C f /\
  fn_pass_step rp (CFP_Simple VP_AlgebraicOptimization) observed s f out ==>
  EVERY (arity_origin f) (fn_insts out.fpo_function)
Proof
  strip_tac >>
  drule fn_pass_step_input_covers_fn >> strip_tac >>
  `wf_function f /\ fn_inst_wf f` by fs[o1_fn_shape_at_def] >>
  `?t. ao_transform_function_supply s f = (out.fpo_function,t)` by
    (Cases_on `ao_transform_function_supply s f` >>
     gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def]) >>
  qabbrev_tac `f0 = f with fn_blocks := MAP (\bb. bb with bb_instructions :=
    MAP ao_handle_offset_inst bb.bb_instructions) f.fn_blocks` >>
  Cases_on `FOLDL (ao_visit (range_analyze f) (ao_compute_fn_iszero_targets f0)) (f0,s) (ao_places f0)` >>
  rename1 `FOLDL _ _ _ = (mid,s1)` >>
  `out.fpo_function = ao_post_flip_cmp_function mid` by gvs[ao_transform_function_supply_def] >>
  drule ao_initial_inst_id_bound >> drule ao_initial_inst_ids_distinct >> rpt strip_tac >>
  asm_rewrite_tac[] >> irule ao_arity_post >> mp_tac (Q.INST [`f0` |-> `f0`, `t` |-> `s1`] ao_arity_main) >>
  simp[ao_fn_inst_ids_distinct_alt] >> fs[Abbr `f0`]
QED

Theorem o2_early_arity_function[local]:
  k < 9 /\ o1_fn_shape_at ShapeO2 C f /\ o2_fn_row_djmp_inv k f /\
  fn_pass_step rp (EL k o2_fn_passes) observed s f out ==>
  EVERY (arity_origin f) (fn_insts out.fpo_function)
Proof
  strip_tac >>
  `k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7 \/ k = 8` by decide_tac >>
  gvs[o2_fn_passes_def, o2_fn_row_djmp_inv_def]
  >- (drule simplify_cfg_pass_step_function >> simp[SIMP_RULE (srw_ss()) [] scfg_arity])
  >- (irule (SIMP_RULE (srw_ss()) [] make_ssa_step_arity) >> metis_tac[])
  >- gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def,
         SIMP_RULE (srw_ss()) [] phi_arity]
  >- gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def,
         SIMP_RULE (srw_ss()) [] affine_arity]
  >- (irule (SIMP_RULE (srw_ss()) [] ao_step_arity) >> metis_tac[])
  >- (gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def,
          o1_fn_shape_at_def, AllCaseEqs()] >> irule (SIMP_RULE (srw_ss()) [] sccp_arity) >> simp[])
  >- (drule simplify_cfg_pass_step_function >> simp[SIMP_RULE (srw_ss()) [] scfg_arity])
  >- gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def,
         o1_fn_shape_at_def, SIMP_RULE (srw_ss()) [] assign_elim_arity] >>
  irule (SIMP_RULE (srw_ss()) [] mem2var_step_arity) >> metis_tac[]
QED

Theorem arity_origin_invoke[local]:
  EVERY (arity_origin f) (fn_insts g) /\
  MEM j (fn_insts g) /\ j.inst_opcode = INVOKE /\
  decode_invoke j = SOME (name,args) ==>
  ?i src_args. MEM i (fn_insts f) /\ i.inst_opcode = INVOKE /\
    decode_invoke i = SOME (name,src_args) /\ LENGTH src_args = LENGTH args
Proof
  strip_tac >>
  `arity_origin f j` by gvs[EVERY_MEM] >>
  gvs[decode_invoke_def, AllCaseEqs()] >>
  Cases_on `i.inst_operands` >> gvs[] >> metis_tac[]
QED

Theorem arity_origin_param[local]:
  EVERY (arity_origin f) (fn_insts g) /\
  MEM j (fn_insts g) /\ (j.inst_opcode = PARAM \/ j.inst_opcode = FMP_PARAM) /\
  j.inst_operands = [Lit idx] ==>
  ?i. MEM i (fn_insts f) /\ (i.inst_opcode = PARAM \/ i.inst_opcode = FMP_PARAM) /\
    i.inst_operands = [Lit idx]
Proof
  strip_tac >>
  `arity_origin f j` by gvs[EVERY_MEM] >> gvs[] >>
  Cases_on `i.inst_operands` >> gvs[LENGTH_NIL] >> metis_tac[]
QED

Theorem list_rel_invoke_param_arity[local]:
  LIST_REL (\f g. g.fn_name = f.fn_name /\ EVERY (arity_origin f) (fn_insts g))
    C.ctx_functions C'.ctx_functions /\ ctx_invoke_param_arity_ok C ==>
  ctx_invoke_param_arity_ok C'
Proof
  strip_tac >>
  simp[ctx_invoke_param_arity_ok_def] >> rpt gen_tac >> strip_tac >>
  drule_all LIST_REL_MEM_IMP_R >> simp_tac bool_ss [] >> strip_tac >>
  rename1 `MEM source_caller C.ctx_functions` >>
  drule_all arity_origin_invoke >> strip_tac >>
  rename1 `decode_invoke source_inv = SOME (name,src_args)` >>
  drule list_rel_lookup_function >> simp[] >>
  disch_then (qspec_then `name` mp_tac) >>
  Cases_on `lookup_function name C.ctx_functions` >>
  simp[optionTheory.OPTREL_def] >> strip_tac >>
  rename1 `lookup_function name C.ctx_functions = SOME source_callee` >>
  mp_tac (Q.INST [`f` |-> `source_callee`, `g` |-> `callee`, `j` |-> `param`]
    arity_origin_param) >> simp[] >>
  strip_tac >> rename1 `MEM source_param (fn_insts source_callee)` >>
  qpat_x_assum `ctx_invoke_param_arity_ok C` (mp_tac o REWRITE_RULE [ctx_invoke_param_arity_ok_def]) >>
  disch_then (qspecl_then [`source_caller`, `source_inv`, `name`, `src_args`,
                         `source_callee`, `source_param`, `idx`] mp_tac) >> simp[]
QED

(* One pass of the walk up to Mem2Var, forward: every INVOKE and parameter
   instruction of the output is one of the input, with the same callee,
   argument count and index.  O1's step goes backward from FmpLowering
   (ctx_pass_stage_invoke_param_arity_back) and asks the converse, which
   SimplifyCFG lacks: it drops the INVOKEs of unreachable blocks. *)
Theorem o2_early_stage_invoke_param_arity:
  k < 9 /\
  ctx_pass_stage rpolicy (EL k o2_fn_passes) view C C' /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_djmp_inv k) C.ctx_functions /\
  ctx_invoke_param_arity_ok C ==>
  ctx_invoke_param_arity_ok C'
Proof
  strip_tac >> irule list_rel_invoke_param_arity >> qexists_tac `C` >> simp[] >>
  fs[ctx_pass_stage_def, o1_ctx_shape_at_def, LIST_REL_EL_EQN] >>
  gen_tac >> strip_tac >>
  qpat_x_assum `!n. n < LENGTH C.ctx_functions ==> _` (qspec_then `n` mp_tac) >>
  simp[] >> strip_tac >>
  `MEM (EL n C.ctx_functions) C.ctx_functions` by metis_tac[EL_MEM] >>
  gvs[] >>
  conj_tac >- metis_tac[fn_pass_step_def] >>
  qpat_assum `out.fpo_function = _` (SUBST1_TAC o SYM) >>
  irule (SIMP_RULE (srw_ss()) [] o2_early_arity_function) >>
  fs[EVERY_MEM] >> metis_tac[]
QED

(* The antecedent of o2_run_stage_family and o2_prefix_stage. *)
Theorem o2_walk_invoke_param_arity:
  (!k. k < 9 ==>
     ?view. ctx_pass_stage rpolicy (EL k o2_fn_passes) view
              (all_at C form k) (all_at C form (SUC k))) /\
  (!k. k < 9 ==> o1_ctx_shape_at ShapeO2 (all_at C form k)) /\
  (!k. k < 9 ==> EVERY (o2_fn_row_djmp_inv k) (all_at C form k).ctx_functions) /\
  ctx_invoke_param_arity_ok (all_at C form 0) ==>
  !k. MEM k [1; 9] ==> ctx_invoke_param_arity_ok (all_at C form k)
Proof
  strip_tac >>
  `!k. k <= 9 ==> ctx_invoke_param_arity_ok (all_at C form k)` by
    (Induct >> simp[] >> rpt strip_tac >>
     `k < 9 /\ k <= 9` by decide_tac >> fs[] >>
     qpat_assum `!k. k < 9 ==> ?view. _` (qspec_then `k` mp_tac) >>
     impl_tac >- simp[] >> strip_tac >>
     irule o2_early_stage_invoke_param_arity >>
     qexistsl_tac [`all_at C form k`, `k`, `rpolicy`, `view`] >> simp[]) >>
  simp[] >> metis_tac[DECIDE ``1 <= 9 /\ 9 <= (9:num)``]
QED
