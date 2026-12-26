(*
 * Scratch statements: the late pointer row over a whole context, from the
 * input of ConcretizeMemLoc (index 36) to LoadElimination's input (43).
 *)
Theory o2LateRowJoinScratch
Ancestors
  ptrStaticDiscipline
  o2DynRootsDefs o2LateRow o2PtrRow o2FnRowCheck o1PassContract o2PassContract unitShapeDefs
  venomPassSchedule venomPassDispatcher venomFnScheduleRunner irSupply
  fmpRestoreCheck pointerConfinedDefs ptrDiscipline venomInst list
  concretizeStageStatic memLocDefs pred_set
  o2LateFmp lowerDloadPtrStatic
  o2LateMakeSsa o2LatePhiElim o2LateSccp o2LateSimplifyCfg o2LateMemMerge
  firstRepeatMakeSsaRetained

Theorem o2_ptr_ok_addr_only_at_entry[local]:
  o2_ptr_ok P fn /\ MEM inst (fn_insts fn) /\
  MEM (Var v) inst.inst_operands /\ v IN fn_pv P fn /\
  inst.inst_opcode <> SETFMP /\ inst.inst_opcode <> INVOKE /\
  ~is_pointer_preserving_op inst.inst_opcode /\
  inst.inst_opcode <> LT /\ inst.inst_opcode <> GT ==>
  ptr_addr_only v inst
Proof
  strip_tac >>
  `ptr_use_o2_ok P (fn_pv P fn) inst` by
    (fs[o2_ptr_ok_def] >>
     qpat_x_assum `!i. MEM i (fn_insts fn) ==> _` (qspec_then `inst` mp_tac) >>
     simp[]) >>
  fs[ptr_use_o2_ok_def]
QED

Theorem o2_ptr_ok_entry_exclusions[local]:
  o2_ptr_ok P fn ==>
  non_mem_addr_ok fn (ptr_roots P fn) /\
  non_ptr_store_ok fn (ptr_roots P fn) /\
  (!inst v. MEM inst (fn_insts fn) /\ inst.inst_opcode = DALLOCA /\
            MEM (Var v) inst.inst_operands ==> v NOTIN fn_pv P fn)
Proof
  strip_tac >>
  simp[non_mem_addr_ok_def, non_ptr_store_ok_def, GSYM fn_pv_def] >>
  conj_tac >-
   (rpt strip_tac >>
    rename1 `addr_inst.inst_operands = Var addr_var :: rest_ops` >>
    `ptr_addr_only addr_var addr_inst` by
      (irule o2_ptr_ok_addr_only_at_entry >>
       fs[le_nonmemory_opcodes_def, is_pointer_preserving_op_def] >>
       qexistsl_tac [`P`,`fn`] >> simp[]) >>
    gvs[le_nonmemory_opcodes_def, ptr_addr_only_def,
        mem_write_ops_def, mem_read_ops_def]) >>
  conj_tac >-
   (rpt strip_tac >>
    rename1 `store_inst.inst_operands = [addr0; Var stored]` >>
    `ptr_addr_only stored store_inst` by
      (irule o2_ptr_ok_addr_only_at_entry >>
       simp[is_pointer_preserving_op_def] >> qexistsl_tac [`P`,`fn`] >> simp[]) >>
    Cases_on `addr0 = Var stored` >>
    gvs[ptr_addr_only_def, mem_write_ops_def, mem_read_ops_def]) >>
  rpt strip_tac >>
  rename1 `MEM (Var dyn_var) dyn_inst.inst_operands` >>
  `ptr_addr_only dyn_var dyn_inst` by
    (irule o2_ptr_ok_addr_only_at_entry >>
     simp[is_pointer_preserving_op_def] >> qexistsl_tac [`P`,`fn`] >> simp[]) >>
  gvs[ptr_addr_only_def, mem_write_ops_def, mem_read_ops_def]
QED

Theorem concretize_entry_fn[local]:
  fn_pass_step rp (CFP_Simple VP_ConcretizeMemLoc) observed supply fn out /\
  o2_ptr_ok P fn ==>
  affine_pointer_ops out.fpo_function (ptr_roots P out.fpo_function) /\
  non_mem_addr_ok out.fpo_function (ptr_roots P out.fpo_function) /\
  non_ptr_store_ok out.fpo_function (ptr_roots P out.fpo_function) /\
  (!inst v. MEM inst (fn_insts out.fpo_function) /\ inst.inst_opcode = DALLOCA /\
            MEM (Var v) inst.inst_operands ==> v NOTIN fn_pv P out.fpo_function)
Proof
  strip_tac >>
  drule_then strip_assume_tac o2_ptr_ok_entry_exclusions >>
  `affine_pointer_ops fn (ptr_roots P fn)` by fs[o2_ptr_ok_def] >>
  `!v. v IN fn_pv P out.fpo_function ==> v IN fn_pv P fn` by
    (drule concretize_fn_pass_fn_pv >> simp[SUBSET_DEF]) >>
  `!inst. MEM inst (fn_insts out.fpo_function) /\
          inst.inst_opcode <> NOP /\ inst.inst_opcode <> ASSIGN ==>
          MEM inst (fn_insts fn)` by
    (rpt strip_tac >> drule_all concretize_fn_pass_inst_cases >> simp[]) >>
  fs[affine_pointer_ops_def, non_mem_addr_ok_def, non_ptr_store_ok_def,
     GSYM fn_pv_def] >>
  conj_tac >-
    (rpt strip_tac >>
     rename1 `MEM arith_inst arith_bb.bb_instructions` >>
     `MEM arith_inst (fn_insts out.fpo_function)` by
       metis_tac[fn_insts_def, fn_insts_blocks_MEM] >>
     `MEM arith_inst (fn_insts fn)` by
       (qpat_x_assum `!i. MEM i (fn_insts out.fpo_function) /\ _ ==> _`
          (qspec_then `arith_inst` mp_tac) >> gvs[]) >>
     fs[fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[]) >>
  conj_tac >-
    (rpt strip_tac >>
     rename1 `MEM addr_inst (fn_insts out.fpo_function)` >>
     `MEM addr_inst (fn_insts fn)` by fs[le_nonmemory_opcodes_def] >> metis_tac[]) >>
  conj_tac >-
    (rpt strip_tac >>
     rename1 `MEM store_inst (fn_insts out.fpo_function)` >>
     `MEM store_inst (fn_insts fn)` by
       (qpat_x_assum `!i. MEM i (fn_insts out.fpo_function) /\ _ ==> _`
          (qspec_then `store_inst` mp_tac) >> simp[]) >>
     metis_tac[]) >>
  rpt strip_tac >>
  rename1 `MEM dyn_inst (fn_insts out.fpo_function)` >>
  `MEM dyn_inst (fn_insts fn)` by
    (qpat_x_assum `!i. MEM i (fn_insts out.fpo_function) /\ _ ==> _`
       (qspec_then `dyn_inst` mp_tac) >> simp[]) >>
  metis_tac[]
QED

Theorem concretize_late_ptr_entry:
  ctx_pass_stage rp (CFP_Simple VP_ConcretizeMemLoc) view C C' /\
  EVERY (o2_ptr_ok P) C.ctx_functions ==>
  EVERY (\fn. affine_pointer_ops fn (ptr_roots P fn) /\
              non_mem_addr_ok fn (ptr_roots P fn) /\
              non_ptr_store_ok fn (ptr_roots P fn) /\
              (!inst v. MEM inst (fn_insts fn) /\ inst.inst_opcode = DALLOCA /\
                        MEM (Var v) inst.inst_operands ==> v NOTIN fn_pv P fn)) C'.ctx_functions
Proof
  simp[ctx_pass_stage_def, EVERY_MEM] >> strip_tac >>
  gen_tac >> disch_tac >>
  drule_all_then strip_assume_tac LIST_REL_MEM_IMP_R >>
  gvs[] >>
  drule_then (qspec_then `P` mp_tac) concretize_entry_fn >>
  metis_tac[]
QED

Theorem fmp_lower_late_ptr_row:
  LIST_REL
    (\fn fn'. ?observed s out.
       fn_pass_step rp (CFP_Simple VP_FmpLowering) observed s fn out /\
       out.fpo_function = fn')
    C.ctx_functions C'.ctx_functions /\
  EVERY pre_fmp_syntax_ok C.ctx_functions /\
  EVERY (\fn. affine_pointer_ops fn (ptr_roots P fn) /\
              non_mem_addr_ok fn (ptr_roots P fn) /\
              non_ptr_store_ok fn (ptr_roots P fn) /\
              (!inst v. MEM inst (fn_insts fn) /\ inst.inst_opcode = DALLOCA /\
                        MEM (Var v) inst.inst_operands ==> v NOTIN fn_pv P fn)) C.ctx_functions ==>
  o2_late_ptr_row C'
Proof
  simp[o2_late_ptr_row_def, EVERY_MEM] >> strip_tac >>
  qexists_tac `P` >> gen_tac >> disch_tac >>
  drule_all_then strip_assume_tac LIST_REL_MEM_IMP_R >> gvs[] >>
  drule_then assume_tac lowerDloadPtrStaticTheory.fn_pass_step_input_covers_fn >>
  qpat_x_assum `fn_pass_step _ _ _ _ _ _` mp_tac >>
  simp[fn_pass_step_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  irule o2LateFmpTheory.fmp_lower_late_ptr_row_fn >>
  metis_tac[]
QED

Theorem late_ptr_row_step_fn[local]:
  MEM k [38; 39; 40; 41; 42] /\
  fn_pass_step rp (EL k o2_fn_passes) observed supply fn out /\
  (k = 38 ==> ir_supply_inst_ok supply) /\
  o1_fn_shape_at ShapeO2 C fn /\ o2_fn_row k fn /\
  affine_pointer_ops fn (o2_roots P fn) /\
  non_mem_addr_ok fn (o2_roots P fn) /\ non_ptr_store_ok fn (o2_roots P fn) ==>
  affine_pointer_ops out.fpo_function (o2_roots P out.fpo_function) /\
  non_mem_addr_ok out.fpo_function (o2_roots P out.fpo_function) /\
  non_ptr_store_ok out.fpo_function (o2_roots P out.fpo_function)
Proof
  strip_tac >>
  drule_then assume_tac lowerDloadPtrStaticTheory.fn_pass_step_input_covers_fn >>
  fs[MEM] >> gvs[o2_fn_passes_def]
  >- (`MEM 38 [9; 38]` by simp[] >>
      drule_all_then assume_tac o2_make_ssa_input_precondition >>
      fs[o1_fn_shape_at_def] >>
      qpat_x_assum `fn_pass_step _ _ _ _ _ _` mp_tac >>
      simp[fn_pass_step_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
      irule o2LateMakeSsaTheory.make_ssa_late_ptr_row_fn >> metis_tac[])
  >- (qpat_x_assum `fn_pass_step _ _ _ _ _ _` mp_tac >>
      simp[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def] >>
      strip_tac >> gvs[] >> irule o2LatePhiElimTheory.phi_elim_late_ptr_row_fn >> simp[])
  >- (fs[o1_fn_shape_at_def] >>
      qpat_x_assum `fn_pass_step _ _ _ _ _ _` mp_tac >>
      simp[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def,
           AllCaseEqs()] >> strip_tac >> gvs[] >>
      irule o2LateSccpTheory.sccp_late_ptr_row_fn >> qexists_tac `fn` >> simp[])
  >- (qpat_x_assum `fn_pass_step _ _ _ _ _ _` mp_tac >>
      simp[fn_pass_step_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
      irule o2LateSimplifyCfgTheory.simplify_cfg_late_ptr_row_fn >> metis_tac[]) >>
  qpat_x_assum `fn_pass_step _ _ _ _ _ _` mp_tac >>
  simp[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def,
       AllCaseEqs()] >> strip_tac >> gvs[] >>
  irule o2LateMemMergeTheory.mem_merge_late_ptr_row_fn >> metis_tac[]
QED

(* Of the five passes only MakeSSA, at 38, asks the supply fact. *)
Theorem o2_late_ptr_row_step:
  MEM k [38; 39; 40; 41; 42] /\
  LIST_REL
    (\fn fn'. ?observed s out.
       fn_pass_step rp (EL k o2_fn_passes) observed s fn out /\
       (k = 38 ==> ir_supply_inst_ok s) /\ out.fpo_function = fn')
    C.ctx_functions C'.ctx_functions /\
  EVERY (o1_fn_shape_at ShapeO2 C) C.ctx_functions /\
  EVERY (o2_fn_row k) C.ctx_functions /\
  o2_late_ptr_row C ==>
  o2_late_ptr_row C'
Proof
  pure_rewrite_tac[o2_late_ptr_row_def, EVERY_MEM] >> BETA_TAC >> strip_tac >>
  rename1 `!row_fn. MEM row_fn C.ctx_functions ==>
                    affine_pointer_ops row_fn (o2_roots roots_witness row_fn) /\
                    non_mem_addr_ok row_fn (o2_roots roots_witness row_fn) /\
                    non_ptr_store_ok row_fn (o2_roots roots_witness row_fn)` >>
  qexists_tac `roots_witness` >> gen_tac >> disch_tac >>
  drule_all LIST_REL_MEM_IMP_R >> BETA_TAC >> strip_tac >>
  metis_tac[late_ptr_row_step_fn]
QED

(* The step at 37 is per function: o2_stretch_stage holds it in that form. *)
Theorem o2_late_ptr_row_entry:
  ctx_pass_stage rp (EL 36 o2_fn_passes) view (stage 36) (stage 37) /\
  LIST_REL
    (\fn fn'. ?observed s out.
       fn_pass_step rp (EL 37 o2_fn_passes) observed s fn out /\
       out.fpo_function = fn')
    (stage 37).ctx_functions (stage 38).ctx_functions /\
  (!k. MEM k [36; 37] ==>
     o1_ctx_shape_at ShapeO2 (stage k) /\
     EVERY (o2_fn_row k) (stage k).ctx_functions) /\
  (?P. EVERY (o2_ptr_ok P) (stage 36).ctx_functions) ==>
  o2_late_ptr_row (stage 38)
Proof
  strip_tac >> fs[o2_fn_passes_def] >>
  qpat_x_assum `!k. _ ==> _` (qspec_then `37` mp_tac) >> simp[] >> strip_tac >>
  `EVERY pre_fmp_syntax_ok (stage 37).ctx_functions` by
    (qpat_x_assum `EVERY (o2_fn_row 37) _` mp_tac >>
     simp[EVERY_MEM, o2_fn_row_def]) >>
  drule_all_then assume_tac concretize_late_ptr_entry >>
  drule_all_then ACCEPT_TAC fmp_lower_late_ptr_row
QED
