Theory fragFuelIfExpMerge
Ancestors
  fragFuel exprLowering compileEnv venomInst pred_set list

(* The allocated names stay writable throughout k, including any blocks
   entered on the then edge of the conditional. *)
Theorem fuel_ok_merge_else_edge_bind:
  !xs ys k Wv L E.
    (!vs. fuel_ok (Wv UNION {x | MEM (SOME x) vs}) L E (k vs)) ==>
    fuel_ok Wv L E (comp_bind (merge_else_edge xs ys) k)
Proof
  Induct_on `xs` >> Cases_on `ys` >> rpt gen_tac >> strip_tac >>
  simp[Once merge_else_edge_def, comp_bind_return]
  >- (first_x_assum (qspec_then `[]` mp_tac) >> simp[])
  >- (first_x_assum (qspec_then `[]` mp_tac) >> simp[])
  >- (first_x_assum (qspec_then `[]` mp_tac) >> simp[]) >>
  IF_CASES_TAC >> simp[comp_ignore_bind_def, comp_bind_assoc, comp_bind_return]
  >- (first_x_assum match_mp_tac >> gen_tac >> BETA_TAC >>
      first_x_assum (qspec_then `NONE::vs` mp_tac) >> simp[]) >>
  match_mp_tac fuel_ok_fresh_var >> qx_gen_tac `x` >> BETA_TAC >>
  match_mp_tac fuel_ok_bind0 >> conj_tac
  >- (match_mp_tac fuel_ok_emit_inst >> simp[is_terminator_def]) >>
  gen_tac >> BETA_TAC >> first_x_assum match_mp_tac >>
  qx_gen_tac `vs` >> BETA_TAC >>
  first_x_assum (qspec_then `SOME x::vs` mp_tac) >>
  `Wv UNION {y | MEM (SOME y) (SOME x::vs)} =
   (x INSERT Wv) UNION {y | MEM (SOME y) vs}` by (simp[EXTENSION] >> metis_tac[]) >>
  simp[]
QED

Theorem fuel_ok_merge_then_edge:
  !vs xs Wv E.
    (!x. MEM (SOME x) vs ==> x IN Wv) ==>
    fuel_ok Wv {} E (merge_then_edge vs xs)
Proof
  Induct_on `vs` >- (Cases >> simp[merge_then_edge_def, fuel_ok_return]) >>
  Cases_on `h` >> Cases_on `xs` >>
  simp[merge_then_edge_def, fuel_ok_return] >> rpt strip_tac
  >- (match_mp_tac fuel_ok_ignore_bind0 >> conj_tac
      >- (match_mp_tac fuel_ok_emit_inst >> simp[is_terminator_def]) >>
      first_x_assum match_mp_tac >> metis_tac[]) >>
  first_x_assum match_mp_tac >> simp[]
QED
