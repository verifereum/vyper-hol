Theory o2InstanceKeepGasDload
Ancestors
  o2InstanceKeepGasDloadFixture o2TransportKeepTrial o2TransportKeepCutsTrial
  o2FramePullbackTrial o1PassContract ptrDiscipline contextCodegenRel unitMemInv
  decodeAbortDefs lowerDloadDefs unitTransformDefs removeUnusedDefs removeUnusedProofs
  stateFrame venomState venomInst venomExecSemantics finite_map list words While

val () = computeLib.temp_set_EVAL_skip boolSyntax.conditional (SOME 1);
val () = computeLib.add_funs [FLOOKUP_EMPTY, FLOOKUP_UPDATE, active_inst_def,
  enters_block_def, lookup_block_def, FIND_thm, lookup_function_def, eval_phis_def,
  phi_prefix_length_def, WHILE, OWHILE_THM, numTheory.NOT_SUC, prim_recTheory.PRE,
  FUNION_FEMPTY_1, FUNION_FEMPTY_2, FUNION_FUPDATE_1, FLOOKUP_FUNION];

(* The real ALLOCA-keeping RemoveUnused keeps entry, deletes helper's ADD,
   and eliminates the name x. *)
Theorem gas_dload_actual_pass:
  remove_unused_context_with remove_unused_keep_alloca_op (gas_dload_context T) =
    gas_dload_context F /\
  remove_unused_all_eliminated_with remove_unused_keep_alloca_op (gas_dload_context T) =
    set ["x"]
Proof
  EVAL_TAC >> simp[remove_unused_eliminated_vars_with_def] >> EVAL_TAC >> simp[]
QED

Theorem gas_dload_start_ok:
  o1_run_state_ok (gas_dload_start gas_dload_max) /\
  gas_variant (gas_dload_start 0w) (gas_dload_start gas_dload_max)
Proof
  simp[o1_run_state_ok_def, o1_initial_state_ok_def, code_layout_valid_def,
       gas_variant_def, gas_dload_start_def] >>
  EVAL_TAC >> simp[dimword_def]
QED

Triviality gas_dload_entry_data:
  !src w.
    (gas_dload_context src).ctx_entry = SOME "entry" /\
    lookup_function "entry" (gas_dload_context src).ctx_functions = SOME gas_dload_entry /\
    fn_entry_label gas_dload_entry = SOME "entry" /\
    enters_block gas_dload_entry
      (gas_dload_start w with <|vs_prev_bb := NONE; vs_current_bb := "entry"; vs_inst_idx := 0|>)
      (gas_dload_start w) /\
    active_inst gas_dload_entry gas_dload_gas (gas_dload_start w) /\
    active_inst gas_dload_entry gas_dload_read (gas_dload_cut w)
Proof
  Cases >> gen_tac >> EVAL_TAC >> simp[eval_phis_def, phi_prefix_length_def]
QED

Triviality gas_dload_gas_step:
  !src w fuel.
    step_inst fuel (gas_dload_context src) gas_dload_gas (gas_dload_start w) =
      OK (update_var "x" w (gas_dload_start w with vs_gas_readings := []))
Proof
  rpt gen_tac >> EVAL_TAC >> simp[]
QED

Triviality gas_dload_gas_guard:
  !w. ~decode_stop FEMPTY entry_taint gas_dload_entry (gas_dload_start w)
Proof
  simp[decode_stop_def, in_decode_abort_prefix_def] >>
  EVAL_TAC >> simp[decode_abort_prefix_at_def, pure_decode_run_def, decode_fault_at_def,
    pure_decode_opcode_def, operand_only_opcode_def] >> EVAL_TAC
QED

Definition gas_dload_prov_def:
  gas_dload_prov w = step_prov [] FEMPTY gas_dload_gas
    (update_var "x" w (gas_dload_start w with vs_gas_readings := []))
End

Definition gas_dload_taint_def:
  gas_dload_taint w = step_taint gas_dload_gas (gas_dload_start w)
    (update_var "x" w (gas_dload_start w with vs_gas_readings := [])) entry_taint
End

Triviality gas_dload_cut_eq:
  !w. gas_dload_cut w =
      update_var "x" w (gas_dload_start w with vs_gas_readings := []) with
        vs_inst_idx := SUC (gas_dload_start w).vs_inst_idx
Proof
  rw[gas_dload_cut_def] >> EVAL_TAC
QED

(* On either side, from either start, the DLOAD state is reached under the
   guard. *)
Theorem gas_dload_reaches_read:
  !src w.
    frame_reachable_while (\G tn fn i s. ~decode_stop G tn fn s)
      (gas_dload_start w) (gas_dload_context src)
      [] [] (gas_dload_prov w) (gas_dload_taint w) gas_dload_entry gas_dload_read
      (gas_dload_cut w)
Proof
  rpt gen_tac >>
  ONCE_REWRITE_TAC[gas_dload_cut_eq] >>
  REWRITE_TAC[gas_dload_prov_def, gas_dload_taint_def] >>
  irule frame_reachable_while_next >>
  `~is_terminator gas_dload_gas.inst_opcode /\ gas_dload_gas.inst_opcode <> INVOKE` by EVAL_TAC >>
  ONCE_REWRITE_TAC[GSYM gas_dload_cut_eq] >>
  simp[gas_dload_gas_step, gas_dload_gas_guard, gas_dload_entry_data] >>
  irule frame_reachable_while_entry >> simp[gas_dload_entry_data, PULL_EXISTS] >>
  qexistsl_tac [`"entry"`, `"entry"`] >> simp[gas_dload_entry_data]
QED

(* The target's DLOAD state, from the start whose GAS reads UINT_MAX, pulls
   back to the source's DLOAD state from the start whose GAS reads 0:
   keep_frame_agrees ignores x, an eliminated name, even in entry where
   it is live. *)
Theorem gas_dload_read_pulls_back:
  pullback_at (\G tn fn i s. ~decode_stop G tn fn s) (gas_dload_start 0w) (gas_dload_context T)
    (keep_case_pair ["x"] $=)
    [] [] (gas_dload_prov gas_dload_max) (gas_dload_taint gas_dload_max)
    gas_dload_entry gas_dload_read (gas_dload_cut gas_dload_max)
Proof
  simp[pullback_at_def] >>
  qexistsl_tac [`[]`, `[]`, `gas_dload_prov 0w`, `gas_dload_taint 0w`, `gas_dload_entry`,
    `gas_dload_read`, `gas_dload_cut 0w`] >>
  simp[gas_dload_reaches_read, keep_case_pair_def, keep_ghosts_agree_def,
       keep_frame_agrees_def, keep_gas_frame_def, execution_frame_def] >>
  EVAL_TAC >> simp[]
QED

(* The paired states disagree on the DLOAD's offset bound. *)
Theorem gas_dload_offsets:
  dload_offset_ok (gas_dload_context T) gas_dload_entry gas_dload_read (gas_dload_cut 0w) /\
  ~dload_offset_ok (gas_dload_context F) gas_dload_entry gas_dload_read
     (gas_dload_cut gas_dload_max)
Proof
  simp[dload_offset_ok_def, gas_dload_read_def, mk_inst_def] >>
  EVAL_TAC >> simp[dimword_def]
QED

(* So the target fails the DLOAD offset row of o1_inv D 2. *)
Theorem gas_dload_target_row_fails:
  ~mem_inv dload_offset_ok (gas_dload_context F) (gas_dload_start gas_dload_max)
Proof
  rewrite_tac[mem_inv_def] >> strip_tac >>
  `Inv (gas_dload_context F) gas_dload_entry gas_dload_read (gas_dload_cut gas_dload_max)`
    suffices_by metis_tac[gas_dload_offsets] >>
  fs[codegen_reachability_package_def, fn_entry_inv_def, reachability_closed_def] >>
  gvs[gas_dload_entry_data] >>
  first_x_assum (qspecl_then [`gas_dload_start gas_dload_max`, `gas_dload_gas`] mp_tac) >>
  impl_tac >- simp[gas_dload_entry_data] >> strip_tac >>
  ONCE_REWRITE_TAC[gas_dload_cut_eq] >>
  first_x_assum (qspecl_then [`gas_dload_entry`, `gas_dload_gas`, `gas_dload_read`,
    `gas_dload_start gas_dload_max`,
    `update_var "x" gas_dload_max (gas_dload_start gas_dload_max with vs_gas_readings := [])`,
    `0`] mp_tac) >>
  impl_tac
  >- (ONCE_REWRITE_TAC[GSYM gas_dload_cut_eq] >>
      fs[gas_dload_gas_step, gas_dload_entry_data] >> EVAL_TAC) >>
  simp[]
QED
