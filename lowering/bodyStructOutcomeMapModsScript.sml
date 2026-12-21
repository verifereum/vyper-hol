(* A struct result maps the values of the field fold, not its execution. *)
Theory bodyStructOutcomeMapMods
Ancestors
  gasOutcomeFullMapMods gasOutcomeFullMods exprSimAggregateSource vyperInterpreter
  vyperAST vyperValue list

Theorem gas_outcome_full_mods_struct_lit:
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (eval_exprs cx (MAP SND fields)) (es,s,G,tn) Q R ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (eval_expr cx (StructLit ann nsid fields)) (es,s,G,tn)
    (\H raw ee g th z. ?res.
      raw = (case res of INL vs => INL (Value (StructV (ZIP (MAP FST fields,vs))))
                    | INR exc => INR exc) /\ Q H res ee g th z)
    (\H raw ee gt r. ?res.
      raw = (case res of INL vs => INL (Value (StructV (ZIP (MAP FST fields,vs))))
                    | INR exc => INR exc) /\ R H res ee gt r)
Proof
  strip_tac >>
  ho_match_mp_tac (GEN_ALL gas_outcome_full_mods_source_map) >>
  qexists `eval_exprs cx (MAP SND fields)` >> simp[] >>
  qx_gen_tac `st` >> Cases_on `eval_exprs cx (MAP SND fields) st` >>
  drule aggregate_eval_struct >> disch_then (qspecl_then [`nsid`, `ann`] mp_tac) >> simp[]
QED
