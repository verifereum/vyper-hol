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
  strip_tac >>
  `!q. p < q /\ q <= 56 ==> (form (q-1) g).fn_eom = (form q g).fn_eom` by
    (rpt strip_tac >>
     `fn_pass_static_layout_effect (fn_pass_tag (EL (q-1) o2_fn_passes)) =
       FSLE_Preserve` by
       (qabbrev_tac `ps = TAKE 18 (DROP 38 o2_fn_passes)` >>
        `LENGTH ps = 18` by simp[Abbr`ps`,o2_fn_passes_def] >>
        `q-39 < LENGTH ps /\ 38 + (q-39) = q-1` by decide_tac >>
        `EL (q-39) ps = EL (q-1) o2_fn_passes` by
          (`LENGTH o2_fn_passes = 60` by simp[o2_fn_passes_def] >>
           `q-39 + 38 < LENGTH o2_fn_passes /\ q-39+38 = q-1` by decide_tac >>
           simp[Abbr`ps`,rich_listTheory.EL_TAKE,EL_DROP]) >>
        `EVERY (\pass. fn_pass_static_layout_effect (fn_pass_tag pass) = FSLE_Preserve) ps` by
          simp[Abbr`ps`,o2_fn_passes_def,fn_pass_tag_def,
               venomPassDispatcherTheory.fn_pass_static_layout_effect_def] >>
        qpat_assum `EVERY _ ps` (mp_tac o REWRITE_RULE[EVERY_EL]) >>
        disch_then (qspec_then `q-39` mp_tac) >> simp[] >> decide_tac) >>
     qpat_assum `!q. p < q /\ q <= 56 ==> ?observed sp out. _` (qspec_then `q` mp_tac) >>
     impl_tac >- simp[] >> strip_tac >>
     gvs[fn_pass_step_def,venomPassDispatcherTheory.fn_pass_effects_hold_def,
        venomPassDispatcherTheory.fn_static_layout_effect_holds_def,fn_static_layout_eq_def]) >>
  `!k. p + k <= 56 ==> (form p g).fn_eom = (form (p+k) g).fn_eom` by
    (Induct >> simp[] >> strip_tac >>
     `p + k <= 56 /\ p < SUC (p+k) /\ SUC (p+k) <= 56 /\
       SUC (p+k)-1 = p+k` by decide_tac >>
     `k+p = p+k /\ p+SUC k = SUC (p+k)` by decide_tac >>
     metis_tac[]) >>
  first_x_assum (qspec_then `56-p` mp_tac) >>
  `p + (56-p) = 56` by decide_tac >> simp[]
QED
