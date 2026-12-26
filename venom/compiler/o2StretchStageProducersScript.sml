(*
 * Scratch producer texts for the antecedents of the O2 gas stretch stage
 * (positions 38 to 56).  Every Theorem whose proof is `cheat` below is a
 * statement still to be supplied, not a result.
 *)
Theory o2StretchStageProducers
Ancestors
  o2DataLabelRefs o2PassDataRefs o2CfgNormPrimitive dftRunRel
  o1PassContract venomFnScheduleRunner venomPassSchedule venomInst
  venomPassDispatcher
  finite_map list

(* ===== Labels ===== *)

(* Every label operand a run reads at a unit is "code_end" or a data
   section's label, so a state binding those binds them all. *)
Theorem o2_unit_labels_bound:
  unit_data_refs_ok unit /\ "code_end" IN FDOM L /\
  (!ds. MEM ds unit.cu_data_segment ==> ds.ds_label IN FDOM L) ==>
  ctx_labels_bound unit.cu_context L
Proof
  rw[ctx_labels_bound_def] >>
  `inst.inst_opcode <> JMP /\ inst.inst_opcode <> JNZ /\
   inst.inst_opcode <> DJMP /\ inst.inst_opcode <> PHI` by
    (rpt strip_tac >> gvs[is_terminator_def, is_pseudo_def]) >>
  `MEM (Label l) (inst_value_operands inst)` by simp[o2_plain_value_operands] >>
  gvs[unit_data_refs_ok_def] >> metis_tac[]
QED

(* The label fact at every schedule stage, for both gas stages: the stage
   unit's references are checked by o2_schedule_stages, and relabelling
   changes section items, never section labels.  The layout fact on L is
   the one the shape does not carry. *)
Theorem o2_stage_labels_bound:
  unit_data_refs_ok
    (u with <| cu_context := X;
               cu_data_segment := (apply_unit_data_relabels rl u).cu_data_segment |>) /\
  "code_end" IN FDOM L /\
  (!ds. MEM ds u.cu_data_segment ==> ds.ds_label IN FDOM L) ==>
  ctx_labels_bound X L
Proof
  strip_tac >>
  mp_tac (Q.INST [
    `unit` |-> `u with <| cu_context := X;
                         cu_data_segment := (apply_unit_data_relabels rl u).cu_data_segment |>`]
    o2_unit_labels_bound) >>
  simp[] >> disch_then irule >>
  rpt strip_tac >>
  `MEM ds.ds_label
     (MAP (\d. d.ds_label) (apply_unit_data_relabels rl u).cu_data_segment)` by
    (simp[MEM_MAP] >> metis_tac[]) >>
  pop_assum mp_tac >> PURE_REWRITE_TAC[apply_unit_data_relabels_headers] >>
  simp[MEM_MAP] >> metis_tac[]
QED

(* What o2PassDataRefsTheory.pass_data_refs_ok says of each stretch pass,
   for a step whose incoming supply satisfies ir_supply_inst_ok.  The
   MakeSSA step at 39 needs that premise: make_ssa_data_refs_ok has it.
   o2ScheduleDecompTheory.o2_schedule_stages exports it for the final
   supply only, and still takes the form without it.

   The supply entering position p is the one the step at p - 1 returns.
   Its supplier, given ir_supply_inst_ok before that step:
     38  walk_cert_concretize_nonopaque, then
         walk_cert_structural_nonopaque_dalloca
     39  fmp_fn_pass_step_result, then fmp_lower_function_inst_ok
     40  o2_walk_cert_make_ssa, then walk_cert_structural
     41  o2_walk_cert_phi_elimination, then walk_cert_structural
     42  o2_walk_sccp_table_steps             (row 40)
     43  o2_walk_simplify_cfg_table_step      (row 41)
     44  o2_walk_mem_merge_table              (row 42)
     45  o2_walk_load_elim_table_step         (row 43)
     46  o2_walk_remove_unused_table_steps    (row 44)
     47  o2_walk_branch_opt_table             (row 45)
     48  o2_walk_affine_table_step            (row 46)
     49  o2_walk_algebraic_table_step         (row 47)
     50  o2_walk_assert_combiner_table        (row 48)
     51  o2_walk_remove_unused_table_steps    (row 49)
     52  o2_walk_phi_elimination_table_step   (row 50)
     53  o2_walk_assign_table_steps           (row 51)
     54  o2_walk_cse_table_step               (row 52)
     55  o2_walk_assign_table_steps           (row 53)
     56  o2_walk_remove_unused_table_steps    (row 54)
   From 42 on the supplier is a rows_step_contract_with_shape at
   ShapeO2 and o2_fn_row_djmp_inv; the linear theorem beside each covers
   o2_fn_row_no_djmp.  40 and 41 also need o2_fn_row, and 40 needs
   make_ssa_precondition.  38 and 39 need no row.

   No theorem gives the conclusion yet at 38 FmpLowering,
   42 SimplifyCFG, 43 MemMerge, 46 BranchOptimization,
   49 AssertCombiner, 53 CSE and 56 FmpPrune.  Those seven are unowned
   and priced apart. *)
Theorem o2_stretch_pass_data_refs:
  38 <= p /\ p <= 56 ==>
  !observed s fn out resolved.
    fn_pass_step rpolicy (EL (p - 1) o2_fn_passes) observed s fn out /\
    o1_ctx_shape_at ShapeO2 observed.cu_context /\ ir_supply_inst_ok s /\
    resolve_label_map out.fpo_label_map = SOME resolved ==>
    (!l. MEM l (fn_labels out.fpo_function) /\ ~MEM l (fn_labels fn) ==>
         ~MEM l s.irs_used_labels /\ ~reserved_label l) /\
    (!inst l. MEM inst (fn_insts out.fpo_function) /\
              MEM (Label l) (inst_value_operands inst) ==>
       l = "code_end" \/
       ?inst0. MEM inst0 (fn_insts fn) /\
               MEM (Label l) (inst_value_operands inst0)) /\
    (!inst sel ops l.
       MEM inst (fn_insts out.fpo_function) /\ inst.inst_opcode = DJMP /\
       inst.inst_operands = sel :: ops /\ MEM (Label l) ops ==>
       ?inst0 sel0 ops0 l0.
         MEM inst0 (fn_insts fn) /\ inst0.inst_opcode = DJMP /\
         inst0.inst_operands = sel0 :: ops0 /\ MEM (Label l0) ops0 /\
         l = relabel_label (resolved ++ out.fpo_data_relabels) l0) /\
    EVERY (\e. MEM (FST e) (fn_labels fn) /\ FST e <> fn.fn_name)
      (resolved ++ out.fpo_data_relabels)
Proof
  cheat
QED

(* ===== Callee order ===== *)

Theorem fn_pass_step_invoke_targets[local]:
  fn_pass_step rpolicy pass observed s fn out /\
  MEM nm (fn_invoke_targets out.fpo_function) ==>
  MEM nm (fn_invoke_targets fn)
Proof
  rw[fn_pass_step_def, introduces_no_invoke_edges_def, fn_invoke_targets_def,
     EVERY_MEM]
QED

(* fn_pass_step carries introduces_no_invoke_edges, so callee order at
   position a holds at every later position up to b. *)
Theorem callee_first_carry:
  callee_first names (MAP (form a) gs) /\
  (!p g. a <= p /\ p <= b /\ MEM g gs ==> (form p g).fn_name = g) /\
  (!p g. a < p /\ p <= b /\ MEM g gs ==>
     ?observed sp out.
       fn_pass_step rpolicy (EL (p - 1) passes) observed sp
         (form (p - 1) g) out /\
       out.fpo_function = form p g) ==>
  !p. a <= p /\ p <= b ==> callee_first names (MAP (form p) gs)
Proof
  strip_tac >> Induct
  >- (rpt strip_tac >> `a = 0` by decide_tac >> gvs[]) >>
  rpt strip_tac >>
  Cases_on `SUC p = a` >- gvs[] >>
  `a <= p /\ p <= b` by decide_tac >>
  simp[callee_first_def, MEM_MAP, PULL_EXISTS] >> rpt strip_tac >>
  rename1 `MEM nm (fn_invoke_targets (form (SUC p) g))` >>
  `MEM nm (fn_invoke_targets (form p g))` by
    (qpat_assum `!p g. a < p /\ _ ==> _` (qspecl_then [`SUC p`, `g`] mp_tac) >>
     rewrite_tac [arithmeticTheory.SUC_SUB1] >> impl_tac >- simp[] >>
     strip_tac >> metis_tac[fn_pass_step_invoke_targets]) >>
  `(form (SUC p) g).fn_name = g /\ (form p g).fn_name = g` by simp[] >>
  qpat_x_assum `a <= p /\ p <= b ==> _` mp_tac >>
  simp[callee_first_def, MEM_MAP, PULL_EXISTS] >>
  disch_then drule_all >> simp[]
QED

(* callee_first_carry along the walk's stages: callee order at the walk's
   input holds after every pass, so at the inputs of LowerDload (26),
   ConcretizeMemLoc (36) and FmpLowering (37).  The first antecedent of
   o2_prefix_stage gives the steps, at stage = all_at C form and n = 37;
   o2_walk_stages_idle_fwd gives them at its own stages.
   Giver at stage 0, the pruned output of the pre-walk passes:
   walk_callee_first_reachable (o1PipelineCompose, admitted) at the names
   fcg_postorder (fcg_analyze pre.cu_context) entry.  Of its premises,
   reachable_fcg_acyclic is checked by the successful run; ctx_wf and
   wf_invoke_targets are the O2 shape of the pruned context, which
   o2_walk_input_current_entry (o2SeedRowsScratch) concludes. *)
Theorem callee_first_stages:
  callee_first names (stage 0).ctx_functions /\
  (!k. k < n ==>
     ?view. ctx_pass_stage rpolicy (EL k passes) view (stage k) (stage (SUC k))) ==>
  !k. k <= n ==> callee_first names (stage k).ctx_functions
Proof
  strip_tac >> Induct >- simp[] >>
  strip_tac >>
  `k < n /\ k <= n` by decide_tac >>
  qpat_assum `!k. k < n ==> _`
    (qspec_then `k` (drule_then strip_assume_tac)) >>
  fs[ctx_pass_stage_def, callee_first_def] >>
  rpt strip_tac >>
  drule_all_then strip_assume_tac LIST_REL_MEM_IMP_R >> gvs[] >>
  rename1 `fn_pass_step _ _ _ _ old out` >>
  `MEM callee (fn_invoke_targets old)` by metis_tac[fn_pass_step_invoke_targets] >>
  fs[fn_pass_step_def] >> metis_tac[]
QED

(* ===== Frame ends ===== *)

Theorem o2_stretch_static_layout_preserve[local]:
  !k. k < 18 ==>
    fn_pass_static_layout_effect (fn_pass_tag (EL (38 + k) o2_fn_passes)) =
    FSLE_Preserve
Proof
  rpt (CONV_TAC (numLib.BOUNDED_FORALL_CONV EVAL)) >> simp[]
QED

(* Every pass at 39..56 keeps fn_eom: fn_pass_step carries the static
   layout effect, which is FSLE_Preserve there. *)
Theorem o2_stretch_pass_keeps_eom:
  39 <= p /\ p <= 56 /\
  fn_pass_step rpolicy (EL (p - 1) o2_fn_passes) observed sp fn out ==>
  out.fpo_function.fn_eom = fn.fn_eom
Proof
  strip_tac >>
  qspec_then `p - 39` mp_tac o2_stretch_static_layout_preserve >>
  impl_tac >- decide_tac >>
  `38 + (p - 39) = p - 1` by decide_tac >> pop_assum SUBST1_TAC >>
  strip_tac >> gvs[fn_pass_step_def, fn_pass_effects_hold_def,
      fn_static_layout_effect_holds_def, fn_static_layout_eq_def]
QED
