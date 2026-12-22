Theory frameCountedExecution
Ancestors frameFiniteExecution venomExecSemantics venomState venomInst arithmetic

(* A block entry consumes one unit. Instruction sequencing and the
   continuation after a block reuse the residual fuel. *)
Inductive counted_step:
[~base:]
  (!C i s r. i.inst_opcode <> INVOKE /\ step_inst_base i s = r /\
    (!e. r <> Error e) ==> counted_step C i s r 0)
[~invoke_return:]
  (!C i s name ops fn args cs ret post out cost.
    i.inst_opcode = INVOKE /\ decode_invoke i = SOME (name,ops) /\
    lookup_function name C.ctx_functions = SOME fn /\
    eval_operands ops s = SOME args /\ setup_callee fn args s = SOME cs /\
    counted_run C fn cs (IntRet ret post) cost /\
    bind_outputs i.inst_outputs ret.iret_values
      (adopt_return_fmp ret (merge_callee_state s post)) = SOME out ==>
    counted_step C i s (OK out) cost)
[~invoke_exit:]
  (!C i s name ops fn args cs r cost.
    i.inst_opcode = INVOKE /\ decode_invoke i = SOME (name,ops) /\
    lookup_function name C.ctx_functions = SOME fn /\
    eval_operands ops s = SOME args /\ setup_callee fn args s = SOME cs /\
    counted_run C fn cs r cost /\
    ((?post. r = Halt post) \/ (?a post. r = Abort a post)) ==>
    counted_step C i s r cost)
[~block_term:]
  (!C bb s i post cost.
    get_instruction bb s.vs_inst_idx = SOME i /\
    counted_step C i s (OK post) cost /\ is_terminator i.inst_opcode ==>
    counted_block C bb s (if post.vs_halted then Halt post else OK post) cost)
[~block_next:]
  (!C bb s i post r inst_cost rest_cost.
    get_instruction bb s.vs_inst_idx = SOME i /\
    counted_step C i s (OK post) inst_cost /\ ~is_terminator i.inst_opcode /\
    counted_block C bb (post with vs_inst_idx := SUC s.vs_inst_idx) r rest_cost ==>
    counted_block C bb s r (MAX inst_cost rest_cost))
[~block_exit:]
  (!C bb s i r cost.
    get_instruction bb s.vs_inst_idx = SOME i /\ counted_step C i s r cost /\
    (!post. r <> OK post) ==> counted_block C bb s r cost)
[~run_next:]
  (!C fn s bb phi post r block_cost rest_cost.
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    eval_phis s bb.bb_instructions = OK phi /\
    counted_block C bb (phi with vs_inst_idx :=
      phi_prefix_length bb.bb_instructions) (OK post) block_cost /\
    ~post.vs_halted /\ counted_run C fn post r rest_cost ==>
    counted_run C fn s r (SUC (MAX block_cost rest_cost)))
[~run_exit:]
  (!C fn s bb phi r cost.
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    eval_phis s bb.bb_instructions = OK phi /\
    counted_block C bb (phi with vs_inst_idx :=
      phi_prefix_length bb.bb_instructions) r cost /\
    (!post. r <> OK post) ==> counted_run C fn s r (SUC cost))
End

Triviality counted_block_ok_not_halted:
  (!C i s r n. counted_step C i s r n ==> T) /\
  (!C bb s r n. counted_block C bb s r n ==>
    !post. r = OK post ==> ~post.vs_halted) /\
  (!C fn s r n. counted_run C fn s r n ==> T)
Proof
  ho_match_mp_tac counted_step_ind >> simp[] >>
  rpt strip_tac >> gvs[AllCaseEqs()]
QED

Theorem finite_execution_counted:
  (!C i s r. finite_step C i s r ==> ?n. counted_step C i s r n) /\
  (!C bb s r. finite_block C bb s r ==> ?n. counted_block C bb s r n) /\
  (!C fn s r. finite_run C fn s r ==> ?n. counted_run C fn s r n)
Proof
  ho_match_mp_tac finite_step_ind >> rpt conj_tac
  >- (rpt strip_tac >> metis_tac[counted_step_base])
  >- (rpt strip_tac >> metis_tac[counted_step_invoke_return])
  >- (rpt strip_tac >> metis_tac[counted_step_invoke_exit])
  >- (rpt strip_tac >> metis_tac[counted_step_block_term])
  >- (rpt strip_tac >> metis_tac[counted_step_block_next])
  >- (rpt strip_tac >> metis_tac[counted_step_block_exit])
  >- (rpt strip_tac >> metis_tac[counted_step_run_next])
  >- (rpt strip_tac >> metis_tac[cj 2 counted_block_ok_not_halted])
  >> rpt strip_tac >> metis_tac[counted_step_run_exit]
QED

Theorem counted_execution_realizable:
  (!C i s r n. counted_step C i s r n ==>
    !k. n <= k ==> step_inst k C i s = r) /\
  (!C bb s r n. counted_block C bb s r n ==>
    !k. n <= k ==> exec_block k C bb s = r) /\
  (!C fn s r n. counted_run C fn s r n ==>
    !k. n <= k ==> run_blocks k C fn s = r)
Proof
  ho_match_mp_tac counted_step_ind >> rpt conj_tac
  >- simp[step_inst_def]
  >- (rpt strip_tac >> simp[step_inst_def])
  >- (rpt strip_tac >> simp[step_inst_def])
  >- (rpt strip_tac >> simp[Once exec_block_def])
  >- (rw[MAX_LE] >> simp[Once exec_block_def])
  >- (rpt strip_tac >> simp[Once exec_block_def] >> Cases_on `r` >> gvs[])
  >- (rpt gen_tac >> strip_tac >> Cases >>
      simp[MAX_LE] >> strip_tac >> simp[Once run_blocks_def])
  >> rpt gen_tac >> strip_tac >> Cases >> simp[] >> strip_tac >>
  simp[Once run_blocks_def] >> Cases_on `r` >> gvs[]
QED

Theorem finite_execution_realizable_from_count:
  (!C i s r. finite_step C i s r ==>
    ?n. !k. n <= k ==> step_inst k C i s = r) /\
  (!C bb s r. finite_block C bb s r ==>
    ?n. !k. n <= k ==> exec_block k C bb s = r) /\
  (!C fn s r. finite_run C fn s r ==>
    ?n. !k. n <= k ==> run_blocks k C fn s = r)
Proof
  rpt conj_tac >> rpt gen_tac >> disch_tac
  >- (drule (cj 1 finite_execution_counted) >> metis_tac[cj 1 counted_execution_realizable])
  >- (drule (cj 2 finite_execution_counted) >> metis_tac[cj 2 counted_execution_realizable])
  >> drule (cj 3 finite_execution_counted) >> metis_tac[cj 3 counted_execution_realizable]
QED

Theorem counted_step_ok_iff:
  (?fuel. step_inst fuel C i s = OK post) <=>
  ?cost. counted_step C i s (OK post) cost
Proof
  eq_tac
  >- (strip_tac >>
      `finite_step C i s (OK post)` by
        (simp[finite_step_iff] >> metis_tac[]) >>
      metis_tac[cj 1 finite_execution_counted])
  >> strip_tac >> qexists_tac `cost` >>
  metis_tac[cj 1 counted_execution_realizable, LESS_EQ_REFL]
QED

Theorem counted_execution_erases:
  (!C i s r cost. counted_step C i s r cost ==> finite_step C i s r) /\
  (!C bb s r cost. counted_block C bb s r cost ==> finite_block C bb s r) /\
  (!C fn s r cost. counted_run C fn s r cost ==> finite_run C fn s r)
Proof
  ho_match_mp_tac counted_step_ind >> rpt conj_tac >> rpt strip_tac
  >- metis_tac[finite_step_base]
  >- metis_tac[finite_step_invoke_return]
  >- metis_tac[finite_step_invoke_exit]
  >- metis_tac[finite_step_invoke_exit]
  >- metis_tac[finite_step_block_term]
  >- metis_tac[finite_step_block_next]
  >- metis_tac[finite_step_block_exit]
  >- metis_tac[finite_step_run_next] >>
  metis_tac[finite_step_run_exit]
QED

Theorem counted_execution_minimal:
  (!C i s r cost. counted_step C i s r cost ==>
    !fuel. step_inst fuel C i s = r ==> cost <= fuel) /\
  (!C bb s r cost. counted_block C bb s r cost ==>
    !fuel. exec_block fuel C bb s = r ==> cost <= fuel) /\
  (!C fn s r cost. counted_run C fn s r cost ==>
    !fuel. run_blocks fuel C fn s = r ==> cost <= fuel)
Proof
  ho_match_mp_tac counted_step_strongind >> simp[] >> rpt conj_tac
  >- (rpt strip_tac >> first_x_assum irule >>
      metis_tac[finite_invoke_return_fuel_inv, cj 3 counted_execution_erases])
  >- (rpt strip_tac >> first_x_assum irule >>
      metis_tac[finite_invoke_exit_fuel_inv, cj 3 counted_execution_erases])
  >- (rpt strip_tac >>
      `!e. (if post.vs_halted then Halt post else OK post) <> Error e` by (Cases_on `post.vs_halted` >> simp[]) >>
      metis_tac[finite_block_step_fuel_inv, cj 1 counted_execution_erases])
  >- (rpt strip_tac >> simp[MAX_LE] >>
      `!e. r <> Error e` by metis_tac[cj 2 counted_execution_erases,
        cj 2 finite_execution_nonerror] >>
      `step_inst fuel C i s = OK post` by
        metis_tac[finite_block_step_fuel_inv, cj 1 counted_execution_erases] >>
      qpat_x_assum `exec_block fuel C bb s = r` mp_tac >>
      simp[Once exec_block_def])
  >- (rpt strip_tac >> metis_tac[finite_block_step_fuel_inv,
        cj 1 counted_execution_erases, cj 1 finite_execution_nonerror])
  >- (rpt strip_tac >>
      `!e. r <> Error e` by metis_tac[cj 3 counted_execution_erases,
        cj 3 finite_execution_nonerror] >>
      Cases_on `fuel`
      >- (qpat_x_assum `run_blocks 0 _ _ _ = _` mp_tac >>
          simp[Once run_blocks_def] >> metis_tac[]) >>
      rename1 `counted_block C bb _ (OK mid) cost` >>
      `finite_block C bb
         (phi with vs_inst_idx := phi_prefix_length bb.bb_instructions) (OK mid)` by
        metis_tac[cj 2 counted_execution_erases] >>
      drule_all finite_run_next_fuel_inv >> simp[MAX_LE] >> metis_tac[])
  >> rpt strip_tac >>
  `!e. r <> Error e` by metis_tac[cj 2 counted_execution_erases,
    cj 2 finite_execution_nonerror] >>
  `finite_block C bb
     (phi with vs_inst_idx := phi_prefix_length bb.bb_instructions) r` by
    metis_tac[cj 2 counted_execution_erases] >>
  drule_all finite_run_block_fuel_inv >> strip_tac >> simp[]
QED

Theorem counted_step_fits:
  step_inst fuel C i s = OK post ==>
  ?cost. counted_step C i s (OK post) cost /\ cost <= fuel
Proof
  strip_tac >>
  `finite_step C i s (OK post)` by
    (simp[finite_step_iff] >> metis_tac[]) >>
  metis_tac[cj 1 finite_execution_counted, cj 1 counted_execution_minimal]
QED

Theorem counted_block_fits:
  exec_block fuel C bb s = OK post ==>
  ?cost. counted_block C bb s (OK post) cost /\ cost <= fuel
Proof
  strip_tac >>
  `finite_block C bb s (OK post)` by
    (simp[finite_block_iff] >> metis_tac[]) >>
  metis_tac[cj 2 finite_execution_counted, cj 2 counted_execution_minimal]
QED
