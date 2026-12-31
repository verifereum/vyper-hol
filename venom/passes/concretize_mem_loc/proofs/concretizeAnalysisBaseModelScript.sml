(* Proof-only base-set model; offsets are intentionally abstracted away. *)
Theory concretizeAnalysisBaseModel
Ancestors
  concretizePtrRow
  singleWriterScan concretizeAnalysisAffine concretizeAnalysisSupport
  concretizeAnalysisBoundary basePtrDefs basePtrProofs ptrDiscipline
  list pred_set combin finite_map venomInst fmpRestoreCheck

Definition bp_descriptor_def:
  bp_descriptor inst =
    case bp_inst_output inst of
      NONE => NONE
    | SOME out =>
      case inst.inst_opcode of
        ALLOCA => SOME (out,{Allocation inst.inst_id},{})
      | DALLOCA => SOME (out,{Allocation inst.inst_id},{})
      | BUMP => SOME (out,{Allocation inst.inst_id},{})
      | ASSIGN => (case inst.inst_operands of
          [Var x] => SOME (out,{},{x}) | _ => NONE)
      | ADD => (case inst.inst_operands of
          [Var x; Lit n] => SOME (out,{},{x})
        | [Lit n; Var x] => SOME (out,{},{x})
        | [Var x; Label _] => SOME (out,{},{x})
        | [Label _; Var x] => SOME (out,{},{x})
        | [Var x; Var y] => SOME (out,{},{x;y}) | _ => NONE)
      | SUB => (case inst.inst_operands of
          [Var x; Lit n] => SOME (out,{},{x})
        | [Var x; Label _] => SOME (out,{},{x})
        | [Var x; Var y] => SOME (out,{},{x}) | _ => NONE)
      | PHI => SOME (out,{},out INSERT set (MAP SND (phi_pairs inst.inst_operands)))
      | _ => NONE
End

Definition bp_descriptor_step_def:
  bp_descriptor_step inst X =
    case bp_descriptor inst of NONE => X | SOME d => sw_update d X
End

Theorem bp_bases_empty:
  bp_bases r v = {} <=> bp_get_ptrs r v = []
Proof
  simp[bp_bases_def]
QED

(* Admissibility is exactly what rules out stale skipped destinations. *)
Theorem sw_empty_rhs_identity:
  MEM d ds /\ sw_admissible ds X /\ sw_rhs d X = {} ==>
  sw_update d X = X
Proof
  rpt strip_tac >>
  `X (sw_out d) = {}` by metis_tac[sw_admissible_def, SUBSET_EMPTY] >>
  simp[FUN_EQ_THM, sw_update_def] >> metis_tac[]
QED

Theorem bp_offset_base_set:
  set (MAP ptr_base (MAP (\p. offset_by p off) ps)) =
  set (MAP ptr_base ps)
Proof
  simp[MAP_MAP_o, o_DEF] >> AP_TERM_TAC >> irule MAP_CONG >> simp[] >>
  Cases >> rename1 `Ptr a ofs` >> Cases_on `ofs` >> Cases_on `off` >>
  simp[offset_by_dimword, ptr_base_def] >> IF_CASES_TAC >> simp[ptr_base_def]
QED

Theorem bp_sub_offset_base_set:
  set (MAP ptr_base (MAP (\p. sub_offset_by p off) ps)) =
  set (MAP ptr_base ps)
Proof
  simp[MAP_MAP_o, o_DEF] >> AP_TERM_TAC >> irule MAP_CONG >> simp[] >>
  Cases >> rename1 `Ptr a ofs` >> Cases_on `ofs` >> Cases_on `off` >>
  simp[sub_offset_by_def, ptr_base_def] >>
  strip_tac >> IF_CASES_TAC >> simp[ptr_base_def]
QED

Theorem bp_literal_base_transfer:
  inst_output inst = SOME out /\
  ((inst.inst_opcode = ADD /\ inst.inst_operands = [Var x; Lit n]) \/
   (inst.inst_opcode = ADD /\ inst.inst_operands = [Lit n; Var x]) \/
   (inst.inst_opcode = SUB /\ inst.inst_operands = [Var x; Lit n]) \/
   (inst.inst_opcode = ADD /\ inst.inst_operands = [Var x; Label l]) \/
   (inst.inst_opcode = ADD /\ inst.inst_operands = [Label l; Var x]) \/
   (inst.inst_opcode = SUB /\ inst.inst_operands = [Var x; Label l])) /\
  bp_get_ptrs r x <> [] ==>
  bp_bases (SND (bp_handle_inst r inst)) out = bp_bases r out UNION bp_bases r x
Proof
  rpt strip_tac >>
  simp[bp_handle_inst_def, bp_inst_output_def, bp_bases_join] >>
  simp[bp_bases_def, bp_offset_base_set, bp_sub_offset_base_set]
QED

Theorem bp_bases_other_var:
  bp_inst_output inst <> SOME v ==>
  bp_bases (SND (bp_handle_inst r inst)) v = bp_bases r v
Proof
  strip_tac >>
  `bp_get_ptrs (SND (bp_handle_inst r inst)) v = bp_get_ptrs r v` by
    (irule bp_handle_inst_other_var_proof >> simp[] >>
     qexists_tac `FST (bp_handle_inst r inst)` >>
     qexists_tac `inst` >> simp[]) >>
  simp[bp_bases_def]
QED

Theorem bp_descriptor_union_absorb[local]:
  bp_descriptor inst = SOME d /\ MEM d ds /\ sw_admissible ds X ==>
  (\v. X v UNION bp_descriptor_step inst X v) = bp_descriptor_step inst X
Proof
  strip_tac >>
  `X (sw_out d) SUBSET sw_rhs d X` by metis_tac[sw_admissible_def] >>
  rw[FUN_EQ_THM, bp_descriptor_step_def, sw_update_def] >>
  fs[SUBSET_DEF, IN_APP] >> metis_tac[]
QED

(* Universal boundary probes, including empty sources and PHI feedback. *)
Theorem bp_assign_descriptor_refines:
  inst_output inst = SOME out /\ inst.inst_opcode = ASSIGN /\
  inst.inst_operands = [Var x] ==>
  bp_bases (SND (bp_handle_inst r inst)) =
    (\v. bp_bases r v UNION bp_descriptor_step inst (bp_bases r) v)
Proof
  strip_tac >> irule EQ_EXT >> qx_gen_tac `v` >>
  simp[bp_descriptor_step_def, bp_descriptor_def, bp_inst_output_def,
    sw_update_def, sw_out_def, sw_rhs_def] >>
  Cases_on `v = out`
  >- (gvs[] >> drule_all bp_assign_base_transfer >> simp[]) >>
  simp[bp_bases_other_var, bp_inst_output_def, IN_APP]
QED

Theorem bp_phi_descriptor_refines:
  inst_output inst = SOME out /\ inst.inst_opcode = PHI ==>
  bp_bases (SND (bp_handle_inst r inst)) = bp_descriptor_step inst (bp_bases r)
Proof
  rpt strip_tac >> irule EQ_EXT >> qx_gen_tac `v` >>
  simp[bp_descriptor_step_def, bp_descriptor_def, bp_inst_output_def,
    sw_update_def, sw_out_def, sw_rhs_def] >>
  Cases_on `v = out`
  >- (gvs[] >> drule_all bp_phi_base_transfer >>
      simp[LIST_TO_SET_MAP]) >>
  simp[bp_bases_other_var, bp_inst_output_def, IN_APP]
QED


Theorem bp_root_descriptor_refines:
  bp_inst_output inst = SOME out /\ MEM inst.inst_opcode [ALLOCA; DALLOCA; BUMP] ==>
  bp_bases (SND (bp_handle_inst r inst)) =
    (\v. bp_bases r v UNION bp_descriptor_step inst (bp_bases r) v)
Proof
  strip_tac >> irule EQ_EXT >> qx_gen_tac `v` >>
  Cases_on `v = out`
  >- gvs[bp_descriptor_step_def, bp_descriptor_def, bp_handle_inst_def,
         bp_bases_join, sw_update_def, sw_out_def, sw_rhs_def,
         ptr_from_alloca_def, ptr_base_def] >>
  gvs[bp_descriptor_step_def, bp_descriptor_def, sw_update_def, sw_out_def] >>
  simp[bp_bases_other_var, IN_APP]
QED

Theorem sw_rhs_covers_output[local]:
  MEM (out,seed,sources) ds /\ sw_admissible ds X ==>
  X out UNION sw_rhs (out,seed,sources) X = sw_rhs (out,seed,sources) X
Proof
  simp[GSYM SUBSET_UNION_ABSORPTION] >> metis_tac[sw_admissible_def, sw_out_def]
QED

Theorem bp_add_descriptor_refines:
  fn_concretize_ptr_ok P fn /\ MEM inst (fn_insts fn) /\
  bp_supported (fn_pv P fn) r /\
  inst_output inst = SOME out /\ inst.inst_opcode = ADD /\
  inst.inst_operands = [Var x; Var y] /\
  MEM (out,{},{x;y}) ds /\ sw_admissible ds (bp_bases r) ==>
  bp_bases (SND (bp_handle_inst r inst)) = bp_descriptor_step inst (bp_bases r)
Proof
  rpt strip_tac >>
  drule_all sw_rhs_covers_output >> strip_tac >>
  irule EQ_EXT >> qx_gen_tac `v` >>
  simp[bp_descriptor_step_def, bp_descriptor_def, bp_inst_output_def,
    sw_update_def, sw_out_def, sw_rhs_def] >>
  Cases_on `v = out`
  >- (gvs[] >>
      Cases_on `bp_get_ptrs r x = []`
      >- (Cases_on `bp_get_ptrs r y = []`
          >- gvs[bp_handle_inst_def, bp_inst_output_def, bp_add_possible_ptrs_def,
                 bp_bases_def, sw_rhs_def] >>
          drule_all bp_affine_add_right_base_transfer >>
          gvs[sw_rhs_def, bp_bases_def]) >>
      `bp_get_ptrs r y = []` by
        (irule bp_supported_add_right_empty >> metis_tac[bp_supported_def]) >>
      drule_all bp_affine_add_base_transfer >>
      gvs[sw_rhs_def, bp_bases_def]) >>
  simp[bp_bases_other_var, bp_inst_output_def, IN_APP]
QED

Theorem bp_literal_descriptor_refines:
  inst_output inst = SOME out /\
  ((inst.inst_opcode = ADD /\ inst.inst_operands = [Var x; Lit n]) \/
   (inst.inst_opcode = ADD /\ inst.inst_operands = [Lit n; Var x]) \/
   (inst.inst_opcode = SUB /\ inst.inst_operands = [Var x; Lit n]) \/
   (inst.inst_opcode = ADD /\ inst.inst_operands = [Var x; Label l]) \/
   (inst.inst_opcode = ADD /\ inst.inst_operands = [Label l; Var x]) \/
   (inst.inst_opcode = SUB /\ inst.inst_operands = [Var x; Label l])) /\
  MEM (out,{},{x}) ds /\ sw_admissible ds (bp_bases r) ==>
  bp_bases (SND (bp_handle_inst r inst)) = bp_descriptor_step inst (bp_bases r)
Proof
  rpt strip_tac >>
  drule_all sw_rhs_covers_output >> strip_tac >>
  irule EQ_EXT >> qx_gen_tac `v` >>
  simp[bp_descriptor_step_def, bp_descriptor_def, bp_inst_output_def,
    sw_update_def, sw_out_def, sw_rhs_def] >>
  (Cases_on `v = out`
  >- (gvs[] >>
      Cases_on `bp_get_ptrs r x = []`
      >- gvs[bp_handle_inst_def, bp_inst_output_def, bp_add_possible_ptrs_def,
             bp_bases_def, sw_rhs_def] >>
      gvs[sw_rhs_def] >> metis_tac[bp_literal_base_transfer]) >>
   simp[bp_bases_other_var, bp_inst_output_def, IN_APP])
QED

Theorem bp_sub_descriptor_refines:
  fn_concretize_ptr_ok P fn /\ MEM inst (fn_insts fn) /\
  bp_supported (fn_pv P fn) r /\
  inst_output inst = SOME out /\ inst.inst_opcode = SUB /\
  inst.inst_operands = [Var x; Var y] /\
  MEM (out,{},{x}) ds /\ sw_admissible ds (bp_bases r) ==>
  bp_bases (SND (bp_handle_inst r inst)) = bp_descriptor_step inst (bp_bases r)
Proof
  rpt strip_tac >>
  `bp_get_ptrs r y = []` by
    (irule bp_supported_sub_right_empty >> metis_tac[]) >>
  drule_all sw_rhs_covers_output >> strip_tac >>
  irule EQ_EXT >> qx_gen_tac `v` >>
  simp[bp_descriptor_step_def, bp_descriptor_def, bp_inst_output_def,
    sw_update_def, sw_out_def, sw_rhs_def] >>
  Cases_on `v = out`
  >- (gvs[] >>
      Cases_on `bp_get_ptrs r x = []`
      >- gvs[bp_handle_inst_def, bp_inst_output_def, bp_add_possible_ptrs_def,
             bp_bases_def, sw_rhs_def] >>
      drule_all bp_affine_sub_base_transfer >> gvs[sw_rhs_def]) >>
  simp[bp_bases_other_var, bp_inst_output_def, IN_APP]
QED

Theorem bp_descriptor_none:
  bp_descriptor inst = NONE ==> bp_handle_inst r inst = (F,r)
Proof
  Cases_on `bp_inst_output inst` >> simp[bp_add_possible_ptrs_def, bp_descriptor_def, bp_handle_inst_def] >>
  Cases_on `inst.inst_opcode` >> simp[bp_add_possible_ptrs_def] >> (
  Cases_on `inst.inst_operands` >> simp[bp_add_possible_ptrs_def] >>
  rename1 `inst.inst_operands = h::t` >>
  Cases_on `t`
  >- (Cases_on `h` >> simp[bp_add_possible_ptrs_def]) >> simp[bp_add_possible_ptrs_def] >>
  rename1 `inst.inst_operands = h::h2::t2` >>
  Cases_on `t2` >> simp[bp_add_possible_ptrs_def] >>
  Cases_on `h` >> Cases_on `h2` >> simp[bp_add_possible_ptrs_def])
QED

Theorem bp_descriptor_refines:
  fn_concretize_ptr_ok P fn /\ MEM inst (fn_insts fn) /\
  bp_supported (fn_pv P fn) r /\
  (!d. bp_descriptor inst = SOME d ==> MEM d ds) /\
  sw_admissible ds (bp_bases r) ==>
  bp_bases (SND (bp_handle_inst r inst)) = bp_descriptor_step inst (bp_bases r)
Proof
  rpt strip_tac >> Cases_on `bp_descriptor inst`
  >- (drule bp_descriptor_none >>
      simp[bp_descriptor_step_def]) >>
  `(\v. bp_bases r v UNION bp_descriptor_step inst (bp_bases r) v) =
    bp_descriptor_step inst (bp_bases r)` by metis_tac[bp_descriptor_union_absorb] >>
  Cases_on `bp_inst_output inst`
  >- gvs[bp_descriptor_def] >>
  rename1 `bp_inst_output inst = SOME out` >>
  Cases_on `MEM inst.inst_opcode [ALLOCA; DALLOCA; BUMP]`
  >- metis_tac[bp_root_descriptor_refines] >>
  Cases_on `inst.inst_opcode` >> gvs[bp_descriptor_def, bp_inst_output_def]
  >~ [`inst.inst_opcode = PHI`]
  >- (irule bp_phi_descriptor_refines >> simp[]) >>
  (Cases_on `inst.inst_operands` >> gvs[] >>
   rename1 `inst.inst_operands = h::t` >> Cases_on `t`
   >- (Cases_on `h` >> gvs[] >>
       metis_tac[bp_assign_descriptor_refines]) >>
   rename1 `inst.inst_operands = h::h2::t2` >>
   Cases_on `t2` >> gvs[] >>
   Cases_on `h` >> Cases_on `h2` >> gvs[] >>
   metis_tac[bp_literal_descriptor_refines,
             bp_add_descriptor_refines, bp_sub_descriptor_refines])
QED

Definition bp_descriptor_stream_def:
  bp_descriptor_stream [] = [] /\
  bp_descriptor_stream (i::is) =
    case bp_descriptor i of
      NONE => bp_descriptor_stream is
    | SOME d => d::bp_descriptor_stream is
End

Theorem bp_descriptor_step_admissible:
  sw_consistent ds /\ sw_admissible ds X /\
  (!d. bp_descriptor inst = SOME d ==> MEM d ds) ==>
  sw_admissible ds (bp_descriptor_step inst X)
Proof
  rpt strip_tac >> Cases_on `bp_descriptor inst` >>
  simp[bp_descriptor_step_def] >> irule sw_update_admissible >> simp[]
QED

Theorem bp_process_block_descriptor_refines:
  !insts r.
  fn_concretize_ptr_ok P fn /\ pre_fmp_syntax_ok fn /\ EVERY (\i. MEM i (fn_insts fn)) insts /\
  bp_supported (fn_pv P fn) r /\ sw_consistent ds /\
  EVERY (\d. MEM d ds) (bp_descriptor_stream insts) /\
  sw_admissible ds (bp_bases r) ==>
  bp_bases (SND (bp_process_block r insts)) =
    sw_scan (bp_descriptor_stream insts) (bp_bases r)
Proof
  Induct >> simp[bp_process_block_def, bp_descriptor_stream_def, sw_scan_def] >>
  rpt strip_tac >>
  `!d. bp_descriptor h = SOME d ==> MEM d ds` by
    (Cases_on `bp_descriptor h` >> gvs[bp_descriptor_stream_def]) >>
  `EVERY (\d. MEM d ds) (bp_descriptor_stream insts)` by
    (Cases_on `bp_descriptor h` >> gvs[bp_descriptor_stream_def]) >>
  `bp_bases (SND (bp_handle_inst r h)) = bp_descriptor_step h (bp_bases r)` by
    (irule bp_descriptor_refines >> metis_tac[]) >>
  `sw_admissible ds (bp_bases (SND (bp_handle_inst r h)))` by
    (simp[] >> irule bp_descriptor_step_admissible >> simp[]) >>
  `bp_supported (fn_pv P fn) (SND (bp_handle_inst r h))` by
    (irule bp_supported_fn_inst >> simp[]) >>
  first_x_assum (qspec_then `SND (bp_handle_inst r h)` mp_tac) >>
  simp[] >> strip_tac >>
  Cases_on `bp_handle_inst r h` >> simp[] >>
  pairarg_tac >> simp[] >>
  Cases_on `bp_descriptor h` >>
  gvs[bp_descriptor_stream_def, sw_scan_def, bp_descriptor_step_def]
QED

Theorem bp_process_block_descriptor_admissible:
  fn_ptr_ok P fn /\ pre_fmp_syntax_ok fn /\ EVERY (\i. MEM i (fn_insts fn)) insts /\
  bp_supported (fn_pv P fn) r /\ sw_consistent ds /\
  EVERY (\d. MEM d ds) (bp_descriptor_stream insts) /\
  sw_admissible ds (bp_bases r) ==>
  sw_admissible ds (bp_bases (SND (bp_process_block r insts)))
Proof
  strip_tac >> imp_res_tac fn_ptr_ok_concretize_ptr_ok >>
  drule_all bp_process_block_descriptor_refines >>
  disch_then SUBST1_TAC >> irule sw_scan_admissible >> simp[]
QED

Theorem bp_process_block_descriptor_bottom:
  fn_ptr_ok P fn /\ pre_fmp_syntax_ok fn /\ EVERY (\i. MEM i (fn_insts fn)) insts /\
  sw_consistent ds /\ EVERY (\d. MEM d ds) (bp_descriptor_stream insts) ==>
  bp_bases (SND (bp_process_block FEMPTY insts)) =
    sw_scan (bp_descriptor_stream insts) (\v. {})
Proof
  strip_tac >> imp_res_tac fn_ptr_ok_concretize_ptr_ok >>
  `bp_bases FEMPTY = (\v. {})` by
    simp[FUN_EQ_THM, bp_bases_def, bp_get_ptrs_def] >>
  `bp_bases (SND (bp_process_block FEMPTY insts)) =
   sw_scan (bp_descriptor_stream insts) (bp_bases FEMPTY)` suffices_by simp[] >>
  irule bp_process_block_descriptor_refines >>
  conj_tac
  >- (qexistsl [`P`, `fn`] >> simp[bp_supported_def, bp_get_ptrs_def]) >>
  qexists `ds` >> simp[sw_bottom_admissible]
QED
