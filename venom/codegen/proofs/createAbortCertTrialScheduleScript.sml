(* Trial: with Vyper's own CREATE rows (no memory write, not an aborting
   instruction in DFT), the real scheduler puts a memory read and the bounds
   ASSERT it feeds above a succeeding CREATE and an oversized CREATE; and no
   static code-generation premise constrains where that read lands. *)
Theory createAbortCertTrialSchedule
Ancestors
  createAbortBlockTrial dftDefs venomEffects contextCodegenRel staticAbortDefs
  venomInst venomState finite_map words list

(* The block in source order: the read and its assert follow both creates. *)
Definition cert_gt_def:
  cert_gt = mk_inst 3 GT [Var "loaded"; Var "bound"] ["ok"]
End

Definition cert_assert_def:
  cert_assert = mk_inst 4 ASSERT [Var "ok"] []
End

Definition cert_return_def:
  cert_return = mk_inst 5 RETURN [Var "raw_result"; Lit 32w] []
End

Definition cert_block_def:
  cert_block =
    [proxy_create; raw_create_inst; hoisted_load; cert_gt; cert_assert;
     cert_return]
End

Definition cert_scheduled_def:
  cert_scheduled =
    [hoisted_load; cert_gt; cert_assert; proxy_create; raw_create_inst;
     cert_return]
End

(* The effect and abort-run analyses of dftDefs, over a given effect table
   and abort-kind table.  At HOL's own tables they are dft_eda (below). *)
Definition gen_compute_effect_deps_def:
  gen_compute_effect_deps wfx et inst =
    let w_effs = effects_to_list (wfx inst.inst_opcode) in
    let r_effs = effects_to_list (read_effects inst.inst_opcode) in
    let write_deps = FLAT (MAP (\weff.
      let war = et_get_reads et weff in
      let waw = case FLOOKUP et.et_last_write weff of
                      SOME w => [w] | NONE => [] in
      war ++ waw) w_effs) in
    let raw_deps = MAP THE (FILTER IS_SOME (MAP (\reff.
      if MEM reff w_effs then NONE
      else case FLOOKUP et.et_last_write reff of
        SOME writer => if writer.inst_id <> inst.inst_id
                       then SOME writer else NONE
      | NONE => NONE) r_effs)) in
    let deps = nub_first (write_deps ++ raw_deps) in
    let et' = FOLDL (\acc weff.
      acc with <|
        et_last_write := acc.et_last_write |+ (weff, inst);
        et_all_reads := acc.et_all_reads |+ (weff, [])
      |>) et w_effs in
    let et'' = FOLDL (\acc reff.
      acc with et_all_reads :=
        acc.et_all_reads |+ (reff, et_get_reads acc reff ++ [inst]))
      et' r_effs in
    (deps, et'')
End

Definition gen_build_eda_def:
  gen_build_eda wfx block_insts =
    let non_phis = FILTER (\i. ~is_pseudo i.inst_opcode) block_insts in
    FST (FOLDL (\(acc_map, et) inst.
      let (deps, et') = gen_compute_effect_deps wfx et inst in
      (acc_map |+ (inst.inst_id, deps), et'))
    (FEMPTY, empty_effect_track) non_phis)
End

Definition gen_abort_run_step_def:
  gen_abort_run_step ak (prev_run, run) inst =
    if run = [] \/ ak inst.inst_opcode = AnyFail \/
       ak inst.inst_opcode <> ak (HD run).inst_opcode
    then (run, [inst])
    else (prev_run, run ++ [inst])
End

Definition gen_abort_run_dep_step_def:
  gen_abort_run_dep_step ak (acc, runs) inst =
    if ak inst.inst_opcode = NoFail then (acc, runs)
    else
      let runs' = gen_abort_run_step ak runs inst in
      let old_deps = case FLOOKUP acc inst.inst_id of
                       NONE => [] | SOME ds => ds in
      (acc |+ (inst.inst_id, nub_first (FST runs' ++ old_deps)), runs')
End

Definition gen_dft_eda_def:
  gen_dft_eda wfx ak block_insts =
    let non_phis = FILTER (\i. ~is_pseudo i.inst_opcode) block_insts in
    FST (FOLDL (gen_abort_run_dep_step ak)
      (gen_build_eda wfx block_insts, ([], [])) non_phis)
End

Theorem gen_dft_eda_main:
  gen_dft_eda write_effects dft_abort_kind = dft_eda
Proof
  `gen_compute_effect_deps write_effects = compute_effect_deps` by
    simp[FUN_EQ_THM, gen_compute_effect_deps_def, compute_effect_deps_def] >>
  `gen_abort_run_step dft_abort_kind = abort_run_step` by
    simp[FUN_EQ_THM, pairTheory.FORALL_PROD, gen_abort_run_step_def,
         abort_run_step_def] >>
  `gen_abort_run_dep_step dft_abort_kind = abort_run_dep_step` by
    simp[FUN_EQ_THM, pairTheory.FORALL_PROD, gen_abort_run_dep_step_def,
         abort_run_dep_step_def] >>
  simp[FUN_EQ_THM, gen_dft_eda_def, dft_eda_def, add_abort_run_deps_def,
       gen_build_eda_def, build_eda_def]
QED

(* Vyper's own rows: CREATE/CREATE2 write neither memory nor immutables,
   and DFT does not count them as aborting instructions. *)
Definition up_write_effects_def:
  up_write_effects op =
    if op = CREATE \/ op = CREATE2 then
      all_effects DIFF {Eff_MEMORY; Eff_IMMUTABLES}
    else write_effects op
End

Definition up_abort_kind_def:
  up_abort_kind op =
    if op = CREATE \/ op = CREATE2 then NoFail else dft_abort_kind op
End

(* Vyper's rows: the read, its GT and the ASSERT go above both creates.
   Every instruction here has at most one dependency, so the child costs
   (which read dft_abort_kind) order nothing. *)
Theorem cert_trial_dft_upstream:
  schedule_from_entries cert_block []
    (gen_dft_eda up_write_effects up_abort_kind cert_block)
    (build_offspring_map cert_block [])
    (entry_instructions cert_block []
      (gen_dft_eda up_write_effects up_abort_kind cert_block)) =
  cert_scheduled
Proof
  EVAL_TAC
QED

(* HOL's current rows keep the source order. *)
Theorem cert_trial_dft_main:
  schedule_from_entries cert_block [] (dft_eda cert_block)
    (build_offspring_map cert_block [])
    (entry_instructions cert_block [] (dft_eda cert_block)) = cert_block
Proof
  EVAL_TAC
QED

(* No static premise sees the read's address.  The one premise that does,
   the context's memory obligation, fails at the hoisted read once its
   pointer lands in any planned spill region; in a non-static context the
   present static-abort prefix does not waive it. *)
Theorem cert_trial_read_in_spill:
  MEM r cpl.cp_regions /\ r.sr_spill_base < r.sr_spill_end /\
  eval_operand (Var "load_ptr") s = SOME p /\ w2n p = r.sr_spill_base ==>
  ~source_memory_reads_disjoint cpl hoisted_load s
Proof
  strip_tac >>
  simp[source_memory_reads_disjoint_def, source_memory_read_ranges_def,
       hoisted_load_def, mk_inst_def] >>
  qexists_tac `r` >> simp[]
QED

Theorem cert_trial_not_static_prefix:
  ~s.vs_call_ctx.cc_static ==> ~in_static_abort_prefix fn s
Proof
  simp[in_static_abort_prefix_def]
QED
