(*
 * Scratch: code rows of the O2 walk that had no text.  Every Theorem whose
 * proof is `cheat` is a statement only, not a result.
 *
 * - the O2 pointer row at the output of LowerDload (27), MakeSSA (2, 10)
 *   and Mem2Var (9), each at the input's own P;
 * - ctx_invoke_param_arity_ok at rows 1 and 9.
 *)
Theory o2CodeRowsScratch
Ancestors
  o2PassContract o1PassContract o2FnRowCheck o2PtrRow o2PtrRowBase
  o2FunctionInlinerContract functionInlinerDefs o2MiddleStretchDefs
  unitTransformDefs venomPassSchedule venomInst list
  o1ContractMakeSsaPtrOk o1ContractMakeSsaReplay o2PtrAddr
  o2WalkMakeSsa firstRepeatMakeSsaRetained makeSsaCurrentOrigin
  makeSsaCurrentInputOk makeSsaCurrentPlacementDefs makeSsaDefs
  ptrDiscipline rich_list

(* LowerDload at 27: lower_dload_stage_static_ptr_ok over the O2 row.  Of
   fn_ptr_ok's clauses its proof reads two that o2_ptr_ok lacks: an ADD on a
   pointer has no label, and an observed pointer's definitions are pointers. *)
Theorem lower_dload_stage_static_o2_ptr_ok:
  ctx_pass_stage rpolicy (CFP_Simple VP_LowerDload) view C C' /\
  EVERY (\fn. o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn)) C.ctx_functions ==>
  EVERY (\fn. o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn)) C'.ctx_functions
Proof
  cheat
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

Theorem m2v_dloadbytes_read_ops:
  inst.inst_opcode = DLOADBYTES ==> mem_read_ops inst = NONE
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
  cheat
QED

(* The call arity at the walk's input, the reachable part of the inliner's
   output.  The O2 inliner shape has every INVOKE pass one value per
   parameter instruction of its callee, a return-pc one included, and the
   parameters numbered from 0 with the return pc last. *)
Theorem inliner_shape_invoke_param_arity:
  inliner_shape_ok_at ShapeO2 C ==> ctx_invoke_param_arity_ok (reachable_ctx C)
Proof
  cheat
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
  cheat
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
  cheat
QED
