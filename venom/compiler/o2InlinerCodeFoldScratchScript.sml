(*
 * Scratch, statements only: the walk over the inliner's loop, once, for facts
 * of the code.  A Theorem whose proof is `cheat` is a statement, not a result.
 *)
Theory o2InlinerCodeFoldScratch
Ancestors
  o2FunctionInlinerContract o2PassContract functionInlinerContract
  functionInlinerDefs fcgDefs venomInst list

(* Inv is any predicate on a context and the inliner's name counters.  It has
   to give the shape: the side conditions of the site step hold at every site
   of a snapshot only by candidate_snapshot_step_at, which asks it. *)
Theorem inliner_code_fold:
  !Inv : venom_context -> inline_state -> bool.
    (!C ist. Inv C ist ==> inliner_shape_ok_at ShapeO2 C) /\
    (!C ist reach callee site_id fns ist'.
       Inv C ist /\
       inline_at_site reach callee site_id C.ctx_functions ist = (fns,ist') /\
       MEM callee (functionInlinerContract$reachable_ctx C).ctx_functions /\
       EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach ==>
       Inv (C with ctx_functions := fns) ist') /\
    (!C ist name.
       Inv C ist /\ ~fcg_is_reachable (fcg_analyze C) name ==>
       Inv (remove_function name C) ist) ==>
    !C threshold.
      Inv C
        <| is_inline_count := 0; is_label_counter := 0;
           is_next_inst_id := FOLDL (\n id. MAX n (SUC id)) 0
             (FLAT (MAP fn_ir_inst_ids C.ctx_functions)) |> ==>
      ?ist. Inv (function_inliner_ctx threshold C) ist
Proof
  cheat
QED
