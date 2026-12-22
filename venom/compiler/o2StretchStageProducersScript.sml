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
  cheat
QED

(* The stretch's slice of the hypothesis `EVERY (pass_data_refs_ok rp)
   passes` that o2ScheduleDecompTheory.o2_schedule_stages already takes. *)
Theorem o2_stretch_pass_data_refs:
  38 <= p /\ p <= 56 ==> pass_data_refs_ok rpolicy (EL (p - 1) o2_fn_passes)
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
