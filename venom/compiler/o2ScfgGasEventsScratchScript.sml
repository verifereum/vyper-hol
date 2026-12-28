(*
 * Scratch statements: SimplifyCFG's GAS events at the O2 shape and the same
 * fuel, across one chain step, one bypass step and the whole function.
 * Every Theorem here is a statement only, its proof is `cheat`.
 *)
Theory o2ScfgGasEventsScratch
Ancestors
  o2ScfgDjumpMergeRun o2ScfgDjumpBypassRun o2RunGasPrefixScratch
  o2ScfgDjumpInvariantDefs o2UnitShapeDefs simplifyCfgDefs
  simplifyCfgMergePaths unitShapeDefs gasEvents o1PassLift cfgTransform venomExecSemantics venomWf venomInst
  venomState list

(* merge_input local f a b and bypass_input local f a b g, the first
   hypotheses of the same-fuel run texts. *)
val first_hyp = fst o dest_conj o fst o dest_imp o concl o SPEC_ALL;
val merge_input = first_hyp scfg_djmp_chain_runs_forward_fuel;
val bypass_input = first_hyp scfg_djmp_bypass_runs_forward_fuel;

(* The clause prefix_in_of_fn_events asks of f and g, in ctx, at fuel n and
   from the entry state s. *)
fun same_fuel_events g = let
    val pair = prefix_in_of_fn_events |> SPEC_ALL |> concl |> dest_imp |> fst
                 |> strip_conj |> hd |> rator |> rator |> rand
    val ([v,v'],body) = strip_abs pair
    val (vs,clause) = strip_forall (last (strip_conj body))
  in subst (ListPair.mapEq (op |->)
       (v::v'::vs, [``f:ir_function``,g,``ctx:venom_context``,``n:num``,
                    ``s:venom_state``])) (snd (dest_imp clause))
  end;

Theorem scfg_djmp_chain_gas_events_same_fuel:
  ^merge_input /\ fn_entry_state f s ==>
  ^(same_fuel_events ``scfg_chain f a b``)
Proof
  cheat
QED

Theorem scfg_djmp_bypass_gas_events_same_fuel:
  ^bypass_input /\ fn_entry_state f s ==>
  ^(same_fuel_events ``g:ir_function``)
Proof
  cheat
QED

(* On the hypotheses of simplify_cfg_djmp_bisim_o2. *)
Theorem scfg_fn_gas_events_same_fuel:
  wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\
  simplify_cfg_fn_ok f /\ EVERY o2_label_positions_ok (fn_insts f) /\
  scfg_djmp_inv local f /\ fn_entry_state f s ==>
  ^(same_fuel_events ``simplify_cfg_fn f``)
Proof
  cheat
QED
