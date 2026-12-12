(* A live site extending above a saved allocation base must alias one of
   the allocations at or above that cut in the newest-first analysis stack. *)
Theory fmpSourceSiteCuts
Ancestors
  fmpReclaimDefs fmpAliasDefs fmpAliasProps venomState venomInst
  finite_map list words arithmetic

Definition fmp_source_site_cuts_def:
  fmp_source_site_cuts efn env eb live G s marks <=>
    EVERY (\m. (?i. MEM i (fn_insts efn) /\ i.inst_opcode = DALLOCA /\
                    i.inst_outputs = [m]) /\
                ?a. lookup_var m s = SOME a /\ eb <= w2n a) marks /\
    (!pre m rest a v b z.
       marks = pre ++ m::rest /\ lookup_var m s = SOME a /\
       MEM v live /\ FLOOKUP G v = SOME (b,z) /\ 0 < z /\ w2n a < b+z ==>
       ?x i. MEM x (pre ++ [m]) /\ MEM i (fn_insts efn) /\
             i.inst_opcode = DALLOCA /\ i.inst_outputs = [x] /\
             MEM i.inst_id (fmp_bases env v))
End

Theorem fmp_source_cuts_nil[simp]:
  fmp_source_site_cuts efn env eb live G s []
Proof
  simp[fmp_source_site_cuts_def]
QED

(* At a dead mark the query has a singleton result. The producer's ID
   belongs to that singleton by propagation, so no extra SSA premise is
   needed to identify the query result with the producer. *)
Theorem dead_dalloca_output_excludes[local]:
  fmp_base_analyze insts = SOME env /\ fmp_mark_dead insts env live m /\
  MEM i insts /\ i.inst_opcode = DALLOCA /\ i.inst_outputs = [m] /\
  MEM v live ==>
  ~MEM i.inst_id (fmp_bases env v)
Proof
  strip_tac >>
  `MEM i.inst_id (fmp_bases env m)` by
    (irule fmp_base_analyze_propagates >> qexistsl_tac [`i`, `insts`] >>
     simp[fmp_base_output_def, fmp_single_output_def, fmp_generated_bases_def]) >>
  Cases_on `fmp_dalloca_query insts env m` >>
  gvs[fmp_mark_dead_def, fmp_dalloca_query_exact] >>
  metis_tac[fmp_allocation_live_variable]
QED

Theorem fmp_source_cuts_dead_head:
  fmp_base_analyze (fn_insts efn) = SOME env /\
  fmp_source_site_cuts efn env eb live G s (m::rest) /\
  fmp_mark_dead (fn_insts efn) env live m ==>
  ?a. lookup_var m s = SOME a /\ eb <= w2n a /\
      !v b z. MEM v live /\ FLOOKUP G v = SOME (b,z) /\ 0 < z ==>
              b+z <= w2n a
Proof
  simp[fmp_source_site_cuts_def] >> strip_tac >>
  qexists_tac `a` >> simp[] >> rpt strip_tac >>
  CCONTR_TAC >> fs[NOT_LESS_EQUAL] >>
  qpat_x_assum `!pre m' rest' a' v' b' z'. _`
    (qspec_then `[]` mp_tac) >> simp[] >>
  qexistsl_tac [`v`, `b`, `z`] >> simp[] >>
  metis_tac[dead_dalloca_output_excludes]
QED

Theorem fmp_source_cuts_drop_dead:
  fmp_base_analyze (fn_insts efn) = SOME env /\
  fmp_source_site_cuts efn env eb live G s (dead ++ kept) /\
  EVERY (fmp_mark_dead (fn_insts efn) env live) dead ==>
  fmp_source_site_cuts efn env eb live G s kept
Proof
  simp[fmp_source_site_cuts_def, EVERY_APPEND] >>
  strip_tac >> rpt gen_tac >> strip_tac >> gvs[] >>
  qpat_x_assum `!pre' m' rest' a' v' b' z'. _`
    (qspec_then `dead ++ pre` mp_tac) >>
  simp[GSYM APPEND_ASSOC] >> disch_then (drule_all_then strip_assume_tac) >>
  gvs[EVERY_MEM, MEM_APPEND] >> metis_tac[dead_dalloca_output_excludes]
QED

Theorem fmp_source_cuts_take_prefix:
  fmp_source_site_cuts efn env eb live G s (kept ++ tail) ==>
  fmp_source_site_cuts efn env eb live G s kept
Proof
  simp[fmp_source_site_cuts_def, EVERY_APPEND] >>
  strip_tac >> rpt gen_tac >> strip_tac >> gvs[] >>
  qpat_x_assum `!pre' m' rest' a' v' b' z'. _`
    (qspecl_then [`pre`, `m`, `rest ++ tail`] mp_tac) >>
  simp[GSYM APPEND_ASSOC] >> metis_tac[]
QED
