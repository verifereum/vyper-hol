(*
 * Candidate for review, not an adopted form: dyn_visit_sim with its
 * derived-root and gap clauses asked only at the roots computed from the
 * two visit lists.  Nothing is proved under it.  Every Theorem whose
 * proof is `cheat` is a statement only, not a result.
 *)
Theory o2DynVisitSimAtScratch
Ancestors
  o2DynSepTransport o2FmpLoweringHandoffDefs o2DynRootsDefs
  dftGasFromListTraceDefs decodeAbortDefs memLocDefs codegenRel
  venomExecSemantics venomState venomInst finite_map list

(* visit_pair_ok with its third clause at the given roots R' and R; the
   other clauses are its own. *)
Definition visit_pair_at_def:
  visit_pair_at V (R' : root_env) (R : root_env)
      ((e',f',i',u') : list_visit) ((e,f,i,u) : list_visit) <=>
    dyn_alloc_site i' u' = dyn_alloc_site i u /\
    (IS_SOME (dyn_alloc_site i u) ==>
       i'.inst_id = i.inst_id /\
       !G S' S.
         env_corr V G S'.re_vars S.re_vars /\
         G (i'.inst_id, SUC (option_CASE (FLOOKUP S'.re_counts i'.inst_id) 0 I)) =
           (i.inst_id, SUC (option_CASE (FLOOKUP S.re_counts i.inst_id) 0 I)) ==>
         env_corr V G (gen_step i' u' S').re_vars (gen_step i u S).re_vars) /\
    (dyn_alloc_site i u = NONE ==>
       !G. env_corr V G R'.re_vars R.re_vars ==>
         env_corr V G (set_prov R'.re_vars i'.inst_outputs (gen_derived_root R'.re_vars i'))
           (set_prov R.re_vars i.inst_outputs (gen_derived_root R.re_vars i))) /\
    !ops' v' r.
      ((mem_write_ops i' = SOME ops' /\ MEM r (source_memory_write_ranges i' u')) \/
       (mem_read_ops i' = SOME ops' /\ MEM r (source_memory_read_ranges i' u'))) /\
      ops'.iao_ofst = Var v' /\ ~decode_read_at f' i' u' ==>
      ?ops v. V v' v /\ ~decode_read_at f i u /\
        (in_revert_forward f u ==> in_revert_forward f' u') /\ ops.iao_ofst = Var v /\
        ((mem_write_ops i = SOME ops /\ MEM r (source_memory_write_ranges i u)) \/
         (mem_read_ops i = SOME ops /\ MEM r (source_memory_read_ranges i u)))
End

Definition dyn_visit_sim_at_def:
  dyn_visit_sim_at V St m (vs : list_visit list) (ws : list_visit list) <=>
    (!j. j < LENGTH ws ==> m j < LENGTH vs) /\
    (!i j. i <= j /\ j < LENGTH ws ==> m i <= m j) /\
    (!i j. i < j /\ j < LENGTH ws /\ ~St i /\ ~St j ==> m i < m j) /\
    (!j. j < LENGTH ws /\ ~St j ==>
       visit_pair_at V (roots_at ws j) (roots_at vs (m j)) (EL j ws) (EL (m j) vs)) /\
    (!j. j < LENGTH ws /\ St j ==> visit_stutter_ok (EL j ws)) /\
    (!j. j < LENGTH ws /\ ~St j /\ (!k. k < j ==> St k) ==>
       !G. env_corr V G (roots_at ws j).re_vars (roots_at vs (m j)).re_vars) /\
    !i j. i < j /\ j < LENGTH ws /\ ~St i /\ ~St j /\ (!k. i < k /\ k < j ==> St k) ==>
      !G. env_corr V G (FOLDL visit_step empty_roots (TAKE (SUC i) ws)).re_vars
            (FOLDL visit_step empty_roots (TAKE (SUC (m i)) vs)).re_vars ==>
          env_corr V G (roots_at ws j).re_vars (roots_at vs (m j)).re_vars
End

Theorem dyn_visit_sim_at_weaken:
  dyn_visit_sim V St m vs ws ==> dyn_visit_sim_at V St m vs ws
Proof
  cheat
QED

Theorem dyn_sep_visit_transport_at:
  dyn_visit_sim_at V St m vs ws /\ dyn_sep vs ==> dyn_sep ws
Proof
  cheat
QED
