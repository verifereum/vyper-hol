Theory dftCreateCoreUptoDefCheck
Ancestors
  dftGasAheadDefs

val () =
  let
    fun split th =
      let
        val (vars, body) = strip_forall (rhs (concl (SPEC_ALL th)))
        val (antecedent, conclusion) = dest_imp body
      in
        (map (fn t => list_mk_abs (vars, t)) (strip_conj antecedent),
         list_mk_abs (vars, conclusion))
      end
    val (old_antecedents, old_conclusion) = split gas_ahead_agree_def
    val (new_antecedents, new_conclusion) = split gas_ahead_agree_upto_def
    val old_length = length old_antecedents
  in
    if length new_antecedents = old_length + 2 andalso
       ListPair.allEq (fn (old, new) => aconv old new)
         (old_antecedents, List.take (new_antecedents, old_length)) andalso
       aconv old_conclusion new_conclusion
    then ()
    else raise Fail "Counted GAS agreement changes the original antecedents or conclusion"
  end
