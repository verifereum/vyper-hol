(*
 * The fuel map of the whole function inliner: the one-site map
 * inline_site_fuel composed over the sites of a round (as inline_candidate
 * folds them) and over the rounds (as function_inliner_loop runs them).
 * It is fixed by the threshold, the input context and the fuel, before any
 * state.  Removing the inlined function keeps the fuel.
 *)
Theory functionInlinerFuel
Ancestors
  functionInlinerSiteFuelBound functionInlinerDefs fcgDefs

(* One round: the map of each site, at the functions the sites before it
   left. *)
Definition inline_candidate_fuel_def:
  inline_candidate_fuel ctx fcg callee ist =
    SND (FOLDL (\((fns,st),f) site.
                  (inline_at_site fcg.fcg_reachable callee site.inst_id fns st,
                   inline_site_fuel (ctx with ctx_functions := fns) o f))
               ((ctx.ctx_functions,ist), I)
               (fcg_get_call_sites fcg callee.fn_name))
End

Definition function_inliner_loop_fuel_def:
  function_inliner_loop_fuel 0 ctx walk threshold ist = I /\
  function_inliner_loop_fuel (SUC n) ctx walk threshold ist =
    case function_inliner_round ctx walk threshold ist of
      NONE => I
    | SOME (ctx',walk',ist') =>
        function_inliner_loop_fuel n ctx' walk' threshold ist' o
        inline_candidate_fuel ctx (fcg_analyze ctx)
          (THE (lookup_function
                  (THE (select_inline_candidate ctx (fcg_analyze ctx)
                          threshold walk)) ctx.ctx_functions)) ist
End

(* The walk and the initial counters are function_inliner_ctx's. *)
Definition function_inliner_fuel_def:
  function_inliner_fuel threshold ctx =
    function_inliner_loop_fuel (LENGTH ctx.ctx_functions) ctx
      (case ctx.ctx_entry of
         NONE => []
       | SOME entry => build_call_walk (fcg_analyze ctx) entry)
      threshold
      <| is_inline_count := 0; is_label_counter := 0;
         is_next_inst_id :=
           FOLDL (\n id. MAX n (SUC id)) 0
             (FLAT (MAP fn_ir_inst_ids ctx.ctx_functions)) |>
End
