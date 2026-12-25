Theory frameCountedPrefix
Ancestors frameCountedExecution frameExecutionPrefix contextCodegenRel venomState venomInst arithmetic

(* The indices record entry fuel and fuel at the active instruction. *)
Inductive counted_execution_prefix:
[~entry:]
  (!C fn entry i s fuel.
    enters_block fn entry s /\ active_inst fn i s ==>
    counted_execution_prefix C fn entry i s (SUC fuel) fuel)
[~next:]
  (!C fn entry i s i' post initial fuel cost.
    counted_execution_prefix C fn entry i s initial fuel /\ active_inst fn i s /\
    ~is_terminator i.inst_opcode /\ counted_step C i s (OK post) cost /\ cost <= fuel /\
    active_inst fn i' (post with vs_inst_idx := SUC s.vs_inst_idx) ==>
    counted_execution_prefix C fn entry i'
      (post with vs_inst_idx := SUC s.vs_inst_idx) initial fuel)
[~block:]
  (!C fn entry i s i' post s' initial fuel cost.
    counted_execution_prefix C fn entry i s initial (SUC fuel) /\ active_inst fn i s /\
    is_terminator i.inst_opcode /\ counted_step C i s (OK post) cost /\ cost <= SUC fuel /\
    ~post.vs_halted /\ enters_block fn post s' /\ active_inst fn i' s' ==>
    counted_execution_prefix C fn entry i' s' initial fuel)
End

Theorem counted_execution_prefix_entry_fuel:
  !C fn entry i s initial fuel.
    counted_execution_prefix C fn entry i s initial fuel ==> fuel < initial
Proof
  ho_match_mp_tac counted_execution_prefix_ind >> simp[] >> decide_tac
QED

Theorem counted_execution_prefix_erases:
  !C fn entry i s initial fuel.
    counted_execution_prefix C fn entry i s initial fuel ==>
    execution_prefix C fn entry i s
Proof
  ho_match_mp_tac counted_execution_prefix_ind >> rpt conj_tac >> rpt strip_tac
  >- metis_tac[execution_prefix_entry]
  >- (irule execution_prefix_next >> metis_tac[counted_step_ok_iff])
  >> irule execution_prefix_block >> metis_tac[counted_step_ok_iff]
QED

Theorem execution_prefix_counted:
  !C fn entry i s. execution_prefix C fn entry i s ==>
  ?min_fuel. !fuel. min_fuel <= fuel ==>
    ?initial. counted_execution_prefix C fn entry i s initial fuel
Proof
  ho_match_mp_tac execution_prefix_ind >> rpt conj_tac
  >- (rpt strip_tac >> qexists_tac `0` >> rpt strip_tac >>
      qexists_tac `SUC fuel` >> irule counted_execution_prefix_entry >>
      simp[])
  >- (rpt strip_tac >>
      rename1 `step_inst fuel C i s = OK post` >>
      `?cost. counted_step C i s (OK post) cost` by
        (simp[GSYM counted_step_ok_iff] >> qexists_tac `fuel` >> simp[]) >>
      qexists_tac `MAX min_fuel cost` >> simp[MAX_LE] >> rpt strip_tac >>
      rename1 `cost <= residual` >>
      qpat_x_assum `!fuel. _ ==> ?initial. counted_execution_prefix _ _ _ _ _ initial fuel`
        (qspec_then `residual` mp_tac) >> simp[] >> strip_tac >>
      qexists_tac `initial` >> irule counted_execution_prefix_next >>
      metis_tac[])
  >> rpt strip_tac >>
  rename1 `step_inst fuel C i s = OK post` >>
  `?cost. counted_step C i s (OK post) cost` by
    (simp[GSYM counted_step_ok_iff] >> qexists_tac `fuel` >> simp[]) >>
  qexists_tac `MAX min_fuel cost` >> simp[MAX_LE] >> rpt strip_tac >>
  rename1 `cost <= residual` >>
  `min_fuel <= SUC residual /\ cost <= SUC residual` by decide_tac >>
  qpat_x_assum `!fuel. _ ==> ?initial. counted_execution_prefix _ _ _ _ _ initial fuel`
    (qspec_then `SUC residual` mp_tac) >> simp[] >> strip_tac >>
  qexists_tac `initial` >> irule counted_execution_prefix_block >>
  metis_tac[]
QED

Theorem counted_execution_prefix_add_fuel:
  !C fn entry i s initial fuel.
    counted_execution_prefix C fn entry i s initial fuel ==>
    !extra. counted_execution_prefix C fn entry i s
      (initial + extra) (fuel + extra)
Proof
  ho_match_mp_tac counted_execution_prefix_ind >> rpt conj_tac >> rpt strip_tac
  >- (simp[ADD_CLAUSES] >> irule counted_execution_prefix_entry >> simp[])
  >- (irule counted_execution_prefix_next >> simp[] >>
      qexistsl_tac [`cost`, `i`] >> simp[] >>
      first_x_assum (qspec_then `extra` mp_tac) >> simp[ADD_COMM])
  >> irule counted_execution_prefix_block >> simp[] >>
  qexistsl_tac [`cost`, `i`, `post`, `s`] >> simp[] >>
  first_x_assum (qspec_then `extra` mp_tac) >> simp[ADD_CLAUSES, ADD_COMM]
QED
