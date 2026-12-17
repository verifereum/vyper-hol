Theory dftCreateHaltStopSelection
Ancestors
  dftCreateHaltSchedule dftGasInvInversion dftSsaPreserve venomInst
  list sorting arithmetic

Triviality filter_index_split:
  !l n. n < LENGTH (FILTER P l) ==>
    ?u h v. l = u ++ h::v /\ P h /\ LENGTH (FILTER P u) = n
Proof
  Induct >> simp[] >> qx_genl_tac [`a`, `n`] >> Cases_on `P a` >> simp[]
  >- (Cases_on `n` >> simp[]
      >- (qexistsl_tac [`[]`, `a`, `l`] >> simp[]) >>
      strip_tac >> first_x_assum drule >> strip_tac >>
      rename1 `l = u ++ hit::v` >>
      qexistsl_tac [`a::u`, `hit`, `v`] >> simp[]) >>
  strip_tac >> first_x_assum drule >> strip_tac >>
  rename1 `l = u ++ hit::v` >>
  qexistsl_tac [`a::u`, `hit`, `v`] >> simp[]
QED

(* Cut both schedules at the budget-exhausted CREATE, or retain the natural stop. *)
Theorem create_halt_select_before_stop:
  PERM (consumed ++ (window ++ x::back)) (pre ++ x::after) /\
  ALL_DISTINCT (pre ++ x::after) /\ MEM x.inst_opcode [CREATE; CREATE2] /\
  (!i z. id_before (pre ++ x::after) i z /\
         id_before (consumed ++ (window ++ x::back)) z i ==>
         dft_gas_swap_pair i z) ==>
  ?cp c cs ws bs.
    pre ++ x::after = cp ++ c::cs /\
    window ++ x::back = ws ++ c::bs /\
    MEM c.inst_opcode [CREATE; CREATE2] /\
    ((c = x /\ cp = pre /\ ws = window /\
      LENGTH (FILTER (\i. MEM i.inst_opcode [CREATE; CREATE2]) window) <= n) \/
     ((?post. pre = cp ++ c::post) /\
      LENGTH (FILTER (\i. MEM i.inst_opcode [CREATE; CREATE2]) ws) = n))
Proof
  strip_tac >>
  Cases_on `LENGTH (FILTER (\i. MEM i.inst_opcode [CREATE; CREATE2]) window) <= n`
  >- (qexistsl_tac [`pre`, `x`, `after`, `window`, `back`] >> simp[]) >>
  `n < LENGTH (FILTER (\i. MEM i.inst_opcode [CREATE; CREATE2]) window)` by
    simp[GSYM NOT_LESS_EQUAL] >>
  drule filter_index_split >> disch_then (strip_assume_tac o BETA_RULE) >>
  rename1 `window = ws ++ c::tail` >>
  `MEM c (FILTER (\i. MEM i.inst_opcode [CREATE; CREATE2]) window)` by
    simp[MEM_FILTER, MEM_APPEND] >>
  `MEM c pre` by
    (drule_all create_halt_count_creates >>
     disch_then (mp_tac o Q.SPEC `c` o MATCH_MP PERM_MEM_EQ) >>
     simp[MEM_FILTER]) >>
  qpat_x_assum `MEM c pre`
    (qx_choosel_then [`src_before`, `src_after`] assume_tac o
     REWRITE_RULE [Once MEM_SPLIT]) >>
  qexistsl_tac [`src_before`, `c`, `src_after ++ x::after`,
                `ws`, `tail ++ x::back`] >>
  (rw [])
QED
