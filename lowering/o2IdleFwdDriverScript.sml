(*
 * Scratch statements: the O2 driver texts for a guarded run, over the pass
 * list without the two copy forwarding passes.  STATED, NOT PROVED: every
 * Theorem here ends in `cheat`.
 *
 * Each text is read off the one it restates, so nothing but the named parts
 * differs; variables the original leaves free are quantified.  Where a text
 * names the pass list, the list is first a variable `passes`.  Positions are
 * those of the full list.
 *)
Theory o2IdleFwdDriver
Ancestors
  o2IdleFwdTexts o2NoFwdList o2StaticHeadlineStatements o2DriverOwedRows
  o2PipelineStatements o2CodeEndTransport o2PassContract o1PassContract
  o2CompileEntry venomPipelineDriver venomPassSchedule list

(* tm with old replaced by new; fails where old is absent. *)
fun replace old new tm =
  let val tm' = subst [old |-> new] tm in
    if aconv tm tm' then raise Fail ("absent: " ^ term_to_string old) else tm'
  end;

val passes = mk_var ("passes", type_of ``o2_fn_passes``);

(* A driver text over any pass list: its chain of stages runs over `passes`,
   and the stage that reaches the CREATE is the input of the last pass but
   one, DFT, which the full list has at 58. *)
val any_list =
  replace ``58n`` ``LENGTH ^passes - 2`` o replace ``o2_fn_passes`` passes;

(* The list without the two passes. *)
val no_fwd = replace passes ``o2_fn_passes_no_fwd``;

(* Guarded success in place of ordinary success. *)
val guarded_run =
  replace ``run_venom_pipeline`` ``run_venom_pipeline_with idle_fwd_runner``;
val guarded_unit_run =
  replace ``o2_unit_pipeline`` ``o2_unit_pipeline_with idle_fwd_runner``;

(* ===== The driver ===== *)

Theorem o2_run_venom_pipeline_fuel_idle_fwd:
  ^(guarded_run (no_fwd (any_list (concl o2_run_venom_pipeline_fuel))))
Proof
  cheat
QED

Theorem o2_run_venom_pipeline_correct_idle_fwd:
  ^(guarded_run (no_fwd (any_list (concl o2_run_venom_pipeline_correct))))
Proof
  cheat
QED

(* This one and the two output texts name no pass list. *)
Theorem o2_run_venom_pipeline_run_bounded_idle_fwd:
  ^(guarded_run (concl o2_run_venom_pipeline_run_bounded))
Proof
  cheat
QED

(* The compile equation stays the ordinary one. *)
Theorem o2_run_venom_pipeline_static_row_idle_fwd:
  ^(gen_all (guarded_unit_run
      (no_fwd (any_list (concl o2_run_venom_pipeline_static_row)))))
Proof
  cheat
QED

(* ===== The walk's output ===== *)

Theorem o2_output_shape_idle_fwd:
  ^(gen_all (guarded_run (concl o2_output_shape)))
Proof
  cheat
QED

Theorem o2_output_data_refs_ok_idle_fwd:
  ^(gen_all (guarded_run (concl o2_output_data_refs_ok)))
Proof
  cheat
QED

(* ===== Steps for any pass list ===== *)

(* o2_stage_no_djmp for any list of the walk's passes. *)
Theorem o2_stage_no_djmp_any_list:
  !^passes rpolicy stage.
    EVERY (\pass. MEM pass o2_fn_passes) passes ==>
    ^(replace ``o2_fn_passes`` passes (concl o2_stage_no_djmp))
Proof
  cheat
QED

(* o2_no_label_pointer_step at any view of the callees, so for any list of
   later passes. *)
val full_list_view =
  ``walk_view_at ShapeO2 o2_fn_row_no_djmp rpolicy (SUC k)
      (DROP (SUC k) o2_fn_passes)``;

Theorem o2_no_label_pointer_step_any_view:
  ^(gen_all (replace full_list_view (mk_var ("view", type_of full_list_view))
      (concl o2_no_label_pointer_step)))
Proof
  cheat
QED
