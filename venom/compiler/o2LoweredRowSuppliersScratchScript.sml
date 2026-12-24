(*
 * Scratch, statements only: suppliers for premises of o2LoweredRowScratch.
 * A Theorem whose proof is `cheat` is a statement, not a result.  Positions
 * count from 1, as there: position p takes form (p - 1) to form p by
 * EL (p - 1) o2_fn_passes, and form 56 is FmpPrune's output.
 *)
Theory o2LoweredRowSuppliersScratch
Ancestors
  o2LoweredRowScratch o1PassContract venomPassSchedule venomInst
  o2DynRootsDefs dftGasFromListTraceDefs gasEvents contextCodegenRel
  o2RunKeepBoundary venomState list

(* Reader: fmp_stretch_root_all_at_56, its premise on g's static end.
   Supplier: fn_pass_step has fn_pass_effects_hold, and every pass at 39 to 56
   is FSLE_Preserve (fn_pass_static_layout_effect_def), so each step keeps
   fn_eom by fn_static_layout_effect_holds_def.  The same argument, on a whole
   context, is inside ctx_pass_stage_max_live_eom (o1ComposeSupport).  The
   premise is the step clause of the stretch, at g and after p only. *)
Theorem stretch_fn_eom_56:
  38 <= p /\ p <= 56 /\
  (!q. p < q /\ q <= 56 ==>
     ?observed sp out.
       fn_pass_step rpolicy (EL (q - 1) o2_fn_passes) observed sp
         ((form : num -> string -> ir_function) (q - 1) g) out /\
       out.fpo_function = form q g) ==>
  (form p g).fn_eom = (form 56 g).fn_eom
Proof
  cheat
QED
