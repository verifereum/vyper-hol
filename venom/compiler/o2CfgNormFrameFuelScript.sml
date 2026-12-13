(* Recursive frame execution from cut-delimited, call-parametric chunks. *)
Theory o2CfgNormFrameFuel
Ancestors
  o2CfgNormCallOracle o2DataLayout o1PassLift venomExecSemantics venomExecProps
  venomState passSimulationDefs calleeTransport frameGasEvents option arithmetic list finite_map

Definition o2_frame_observation_def:
  o2_frame_observation r t <=>
    frame_result_rel (result_with_labels FEMPTY r) (result_with_labels FEMPTY t)
End

Definition o2_chunk_tail_def:
  o2_chunk_tail k C f r = case r of OK s => run_blocks k C f s | _ => r
End

Definition o2_chunk_no_invoke_def:
  o2_chunk_no_invoke f cuts <=>
    !s bb. ~MEM s.vs_current_bb cuts /\
           lookup_block s.vs_current_bb f.fn_blocks = SOME bb ==>
           EVERY (\i. i.inst_opcode <> INVOKE) bb.bb_instructions
End

Theorem o2_chunk_run_blocks[local]:
  run_blocks (SUC k) C f s =
  o2_chunk_tail k C f (o2_oracle_iter (o2_real_oracle C s.vs_labels k) f s)
Proof
  simp[o2_oracle_iter_run_blocks, o2_chunk_tail_def] >> CASE_TAC >> simp[]
QED

Theorem o2_chunk_tail_success[local]:
  terminates (o2_chunk_tail k C f r) ==> terminates r
Proof
  Cases_on `r` >> simp[o2_chunk_tail_def, terminates_def]
QED

Theorem o2_chunk_offcut_iter[local]:
  !oracle other f cuts s. o2_chunk_no_invoke f cuts /\ ~MEM s.vs_current_bb cuts ==>
  o2_oracle_iter oracle f s = o2_oracle_iter other f s
Proof
  simp[o2_chunk_no_invoke_def] >> rpt gen_tac >> strip_tac >>
  irule o2_oracle_iter_no_invoke >> metis_tac[]
QED

(* With its first iteration realized, a chunk determines the entire prefix
   of the real run. Remaining iterations are off-cut and call-free. *)
Theorem o2_chunk_replay_exact[local]:
  !d k C f cuts oracle s r.
    o2_chunk_no_invoke f cuts /\ o2_cut_chunk oracle f cuts d s r /\ d <= SUC k /\
    o2_oracle_iter oracle f s = o2_oracle_iter (o2_real_oracle C s.vs_labels k) f s ==>
    run_blocks (SUC k) C f s = o2_chunk_tail (SUC k - d) C f r
Proof
  Induct >> simp[o2_cut_chunk_def] >> rpt gen_tac >> strip_tac >>
  pure_once_rewrite_tac[o2_chunk_run_blocks] >>
  qpat_x_assum `o2_oracle_iter oracle f s = _`
    (fn th => pure_once_rewrite_tac[GSYM th]) >>
  Cases_on `o2_oracle_iter oracle f s` >> gvs[] >>
  rename1 `o2_oracle_iter oracle f s = OK u` >>
  Cases_on `MEM u.vs_current_bb cuts` >> gvs[] >>
  Cases_on `k` >> gvs[o2_cut_chunk_def] >>
  simp[SimpLHS, o2_chunk_tail_def] >>
  first_x_assum irule >> simp[] >> qexistsl_tac [`cuts`,`oracle`] >> simp[] >>
  metis_tac[o2_chunk_offcut_iter]
QED

Theorem o2_chunk_extract_exact[local]:
  !k C f cuts oracle s.
    o2_chunk_no_invoke f cuts /\ terminates (run_blocks (SUC k) C f s) /\
    o2_oracle_iter oracle f s = o2_oracle_iter (o2_real_oracle C s.vs_labels k) f s ==>
    ?d r. d <= SUC k /\ o2_cut_chunk oracle f cuts d s r /\
          run_blocks (SUC k) C f s = o2_chunk_tail (SUC k - d) C f r
Proof
  Induct >> rpt gen_tac >> strip_tac
  >- (`run_blocks (SUC 0) C f s = o2_chunk_tail 0 C f (o2_oracle_iter oracle f s)`
         by simp[o2_chunk_run_blocks] >>
      qpat_x_assum `o2_oracle_iter oracle f s = o2_oracle_iter _ _ _` kall_tac >>
      Cases_on `o2_oracle_iter oracle f s` >>
      gvs[o2_chunk_tail_def, run_blocks_zero_error, terminates_def] >>
      qexists_tac `1` >> simp[o2_cut_chunk_one, o2_chunk_tail_def, terminates_def]) >>
  `run_blocks (SUC (SUC k)) C f s =
     o2_chunk_tail (SUC k) C f (o2_oracle_iter oracle f s)` by simp[o2_chunk_run_blocks] >>
  qpat_x_assum `o2_oracle_iter oracle f s = o2_oracle_iter _ _ _` kall_tac >>
  Cases_on `o2_oracle_iter oracle f s` >>
  gvs[o2_chunk_tail_def, terminates_def]
  >- (rename1 `o2_oracle_iter oracle f s = OK u` >>
      Cases_on `MEM u.vs_current_bb cuts`
      >- (qexistsl_tac [`1`,`OK u`] >> simp[o2_cut_chunk_one, o2_chunk_tail_def, terminates_def]) >>
      first_x_assum (qspecl_then [`C`,`f`,`cuts`,`oracle`,`u`] mp_tac) >>
      impl_tac >- (simp[] >> metis_tac[o2_chunk_offcut_iter]) >> strip_tac >>
      qexistsl_tac [`SUC d`,`r`] >> simp[o2_cut_chunk_def]) >>
  qexists_tac `1` >> simp[o2_cut_chunk_one, o2_chunk_tail_def, terminates_def]
QED

Theorem o2_chunk_tail_rel[local]:
  o2_cut_result_rel R a b /\
  (!s t. a = OK s /\ b = OK t /\ R s t ==>
         o2_frame_observation (run_blocks k C f s) (run_blocks h D g t)) ==>
  o2_frame_observation (o2_chunk_tail k C f a) (o2_chunk_tail h D g b)
Proof
  Cases_on `a` >> Cases_on `b` >>
  simp[o2_chunk_tail_def, o2_cut_result_rel_def, o2_frame_observation_def,
       frame_result_rel_def, result_with_labels_def]
QED

Theorem o2_step_rel_OK[local,simp]:
  (step_result_rel (OK s) r <=> r = OK s) /\
  (step_result_rel r (OK s) <=> r = OK s)
Proof
  Cases_on `r` >> simp[step_result_rel_def, frame_result_rel_def] >> metis_tac[]
QED

Theorem o2_cut_rel_step_right[local]:
  o2_cut_result_rel R a b /\ step_result_rel b c ==> o2_cut_result_rel R a c
Proof
  rpt strip_tac >> Cases_on `?s. b = OK s` >- gvs[] >>
  `!s. a <> OK s` by metis_tac[o2_cut_result_rel_OK] >>
  fs[o2_cut_result_rel_terminal] >>
  drule o2_cut_result_rel_step >> simp[o2_cut_result_rel_terminal] >>
  metis_tac[frame_result_rel_trans]
QED

Theorem o2_cut_rel_step_left[local]:
  o2_cut_result_rel R a b /\ step_result_rel a c ==> o2_cut_result_rel R c b
Proof
  rpt strip_tac >> Cases_on `?s. a = OK s` >- gvs[] >>
  `!s. c <> OK s` by metis_tac[o2_step_rel_OK] >>
  fs[o2_cut_result_rel_terminal] >>
  drule o2_cut_result_rel_step >> simp[o2_cut_result_rel_terminal] >>
  metis_tac[frame_result_rel_sym, frame_result_rel_trans]
QED

Theorem o2_offcut_chunk_transfer[local]:
  !d f cuts oracle other s r.
    o2_chunk_no_invoke f cuts /\ ~MEM s.vs_current_bb cuts /\
    o2_cut_chunk oracle f cuts d s r ==> o2_cut_chunk other f cuts d s r
Proof
  Induct >> simp[o2_cut_chunk_def] >> rpt gen_tac >> rpt strip_tac >>
  `o2_oracle_iter other f s = o2_oracle_iter oracle f s` by metis_tac[o2_chunk_offcut_iter] >>
  Cases_on `o2_oracle_iter oracle f s` >> fs[] >>
  CASE_TAC >> gvs[] >> metis_tac[]
QED

Theorem o2_chunk_oracle_transfer[local]:
  !d f cuts oracle other s r.
    o2_chunk_no_invoke f cuts /\ o2_cut_chunk oracle f cuts d s r /\
    step_result_rel (o2_oracle_iter oracle f s) (o2_oracle_iter other f s) ==>
    ?r'. o2_cut_chunk other f cuts d s r' /\ step_result_rel r r'
Proof
  Cases_on `d` >> simp[o2_cut_chunk_def] >> rpt gen_tac >> strip_tac >>
  Cases_on `o2_oracle_iter oracle f s` >> gvs[]
  >- (rename1 `o2_oracle_iter oracle f s = OK u` >>
      Cases_on `MEM u.vs_current_bb cuts` >> gvs[] >>
      qexists_tac `r` >> simp[] >>
      `o2_cut_chunk other f cuts n u r` by metis_tac[o2_offcut_chunk_transfer] >>
      Cases_on `r` >> fs[step_result_rel_def, frame_result_rel_def] >>
      drule o2_cut_chunk_complete >> simp[terminates_def]) >>
  qexists_tac `o2_oracle_iter other f s` >> simp[] >>
  Cases_on `o2_oracle_iter other f s` >> gvs[step_result_rel_def, frame_result_rel_def]
QED

Theorem o2_chunk_replay[local]:
  !d k C f cuts oracle s r.
    o2_chunk_no_invoke f cuts /\ o2_cut_chunk oracle f cuts d s r /\ d <= SUC k /\
    o2_oracle_agree oracle (o2_real_oracle C s.vs_labels k) ==>
    ?r'. step_result_rel r r' /\
         run_blocks (SUC k) C f s = o2_chunk_tail (SUC k - d) C f r'
Proof
  rpt gen_tac >> strip_tac >>
  `terminates (o2_oracle_iter oracle f s)` by
    (Cases_on `d` >> fs[o2_cut_chunk_def] >>
     Cases_on `o2_oracle_iter oracle f s` >> gvs[terminates_def]) >>
  drule_all o2_oracle_iter_success >> strip_tac >>
  drule_all o2_chunk_oracle_transfer >> strip_tac >>
  qexists_tac `r'` >> simp[] >> irule o2_chunk_replay_exact >>
  simp[] >> metis_tac[]
QED

(* One uniform budget and a function-indexed cut relation. Only paired
   successful lookups require this per-function contract. *)
Definition o2_fn_chunk_ok_def:
  o2_fn_chunk_ok M R m n f g <=>
    fn_entry_label f = fn_entry_label g /\
    (!s. fn_entry_state f s /\ s.vs_labels = m ==> R f g s (s with vs_labels := n)) /\
    (!s t. R f g s t ==> s.vs_labels = m /\ t.vs_labels = n) /\
    o2_chunk_sim M (R f g) f g /\ o2_chunk_no_invoke g (fn_labels f)
End

Definition o2_ctx_chunk_ok_def:
  o2_ctx_chunk_ok M R C D m n <=>
    0 < M /\
    !name. OPTREL (o2_fn_chunk_ok M R m n)
             (lookup_function name C.ctx_functions) (lookup_function name D.ctx_functions)
End

Definition o2_ctx_frame_at_def:
  o2_ctx_frame_at R C D k h <=>
    !name f g s t.
      lookup_function name C.ctx_functions = SOME f /\
      lookup_function name D.ctx_functions = SOME g /\ R f g s t /\
      terminates (run_blocks k C f s) ==>
      o2_frame_observation (run_blocks k C f s) (run_blocks h D g t)
End

Theorem o2_frame_at_apply[local]:
  o2_ctx_frame_at R C D k h /\
  lookup_function name C.ctx_functions = SOME f /\
  lookup_function name D.ctx_functions = SOME g /\ R f g s t /\
  terminates (run_blocks k C f s) ==>
  o2_frame_observation (run_blocks k C f s) (run_blocks h D g t)
Proof
  simp[o2_ctx_frame_at_def] >> metis_tac[]
QED

Theorem o2_ctx_chunk_ok_pair:
  o2_ctx_chunk_ok M R C D m n /\
  lookup_function name C.ctx_functions = SOME f /\
  lookup_function name D.ctx_functions = SOME g ==>
  o2_fn_chunk_ok M R m n f g
Proof
  simp[o2_ctx_chunk_ok_def] >> strip_tac >> first_x_assum (qspec_then `name` mp_tac) >> simp[]
QED

Definition o2_ctx_chunk_entries_def:
  o2_ctx_chunk_entries R C D m n <=>
    !name f s. lookup_function name C.ctx_functions = SOME f /\
               fn_entry_state f s /\ s.vs_labels = m ==>
      ?g. lookup_function name D.ctx_functions = SOME g /\
          fn_entry_label f = fn_entry_label g /\ R f g s (s with vs_labels := n)
End

Theorem o2_ctx_chunk_entries_fwd[local]:
  o2_ctx_chunk_ok M R C D m n ==> o2_ctx_chunk_entries R C D m n
Proof
  simp[o2_ctx_chunk_ok_def, o2_ctx_chunk_entries_def] >> rpt strip_tac >>
  first_x_assum (qspec_then `name` mp_tac) >> simp[OPTREL_SOME, o2_fn_chunk_ok_def] >>
  strip_tac >> qexists_tac `z` >> simp[]
QED

Theorem o2_ctx_chunk_entries_rev[local]:
  o2_ctx_chunk_ok M R C D m n ==>
  o2_ctx_chunk_entries (\g f t s. R f g s t) D C n m
Proof
  simp[o2_ctx_chunk_ok_def, o2_ctx_chunk_entries_def] >> rpt strip_tac >>
  first_x_assum (qspec_then `name` mp_tac) >> simp[OPTREL_SOME, o2_fn_chunk_ok_def] >>
  strip_tac >> qexists_tac `z` >> simp[] >>
  `fn_entry_state z (t with vs_labels := m)` by fs[fn_entry_state_def] >>
  `t with vs_labels := n = t` by simp[] >>
  qpat_x_assum `!v. fn_entry_state z v /\ v.vs_labels = m ==> R z g v _`
    (qspec_then `t with vs_labels := m` mp_tac) >> simp[]
QED

Theorem o2_setup_callee_relabel[local]:
  setup_callee f args (s with vs_labels := m) = SOME u ==>
  setup_callee f args (s with vs_labels := n) = SOME (u with vs_labels := n)
Proof
  simp[setup_callee_def, AllCaseEqs()] >> strip_tac >> gvs[]
QED

Theorem o2_real_oracle_entry_agree[local]:
  o2_ctx_chunk_entries R C D m n /\ o2_ctx_frame_at R C D k h ==>
  o2_oracle_agree (o2_real_oracle C m k) (o2_real_oracle D n h)
Proof
  simp[o2_oracle_agree_def] >> strip_tac >> rpt gen_tac >>
  simp[o2_real_oracle_def] >> Cases_on `lookup_function name C.ctx_functions`
  >- simp[frame_result_rel_def] >>
  rename1 `lookup_function name C.ctx_functions = SOME f` >> simp[] >>
  Cases_on `setup_callee f args (frame with vs_labels := m)`
  >- simp[frame_result_rel_def] >> simp[] >>
  rename1 `setup_callee f args (frame with vs_labels := m) = SOME s` >>
  strip_tac >>
  `fn_entry_state f s /\ s.vs_labels = m` by
    (conj_tac >- metis_tac[setup_callee_fn_entry_state] >>
     drule setup_callee_shared_fields >> simp[]) >>
  fs[o2_ctx_chunk_entries_def] >>
  first_x_assum (qspecl_then [`name`,`f`,`s`] mp_tac) >> simp[] >> strip_tac >>
  `setup_callee g args (frame with vs_labels := n) = SOME (s with vs_labels := n)` by
    (drule o2_setup_callee_relabel >> metis_tac[setup_callee_entry_label]) >>
  simp[] >>
  `terminates (run_blocks k C f s)` by metis_tac[frame_result_rel_terminates] >>
  pure_rewrite_tac[GSYM o2_frame_observation_def] >>
  irule o2_frame_at_apply >> metis_tac[]
QED

(* Expand one driving block. The predecessor fuel is used both by INVOKE
   in the image block and (separately) by the next source cut. *)
Theorem o2_ctx_forward_step[local]:
  o2_fn_chunk_ok M R m n f g /\ R f g s t /\ M + j <= SUC h /\
  o2_oracle_agree (o2_real_oracle C m k) (o2_real_oracle D n h) /\
  (!l u v. j <= l /\ R f g u v /\ terminates (run_blocks k C f u) ==>
           o2_frame_observation (run_blocks k C f u) (run_blocks l D g v)) /\
  terminates (run_blocks (SUC k) C f s) ==>
  o2_frame_observation (run_blocks (SUC k) C f s) (run_blocks (SUC h) D g t)
Proof
  strip_tac >> fs[o2_fn_chunk_ok_def] >>
  `s.vs_labels = m /\ t.vs_labels = n` by metis_tac[] >>
  qabbrev_tac `oracle = o2_real_oracle C m k` >>
  qabbrev_tac `a = o2_oracle_iter oracle f s` >>
  `run_blocks (SUC k) C f s = o2_chunk_tail k C f a` by
    simp[SimpLHS, o2_chunk_run_blocks, Abbr `a`, Abbr `oracle`] >>
  `terminates a` by metis_tac[o2_chunk_tail_success] >>
  `?d b. d <= M /\ o2_cut_chunk oracle g (fn_labels f) d t b /\
         o2_cut_result_rel (R f g) a b` by
    (qpat_assum `o2_chunk_sim M _ _ _` (mp_tac o REWRITE_RULE [o2_chunk_sim_def]) >>
     disch_then (qspecl_then [`oracle`,`s`,`t`] mp_tac) >>
     fs[Abbr `a`] >> metis_tac[]) >>
  `d <= SUC h` by decide_tac >>
  `?b'. step_result_rel b b' /\ run_blocks (SUC h) D g t = o2_chunk_tail (SUC h - d) D g b'` by
    (irule o2_chunk_replay >> simp[] >> qexistsl_tac [`fn_labels f`,`oracle`] >> simp[]) >>
  simp[] >> irule o2_chunk_tail_rel >> qexists_tac `R f g` >>
  reverse conj_tac >- (drule_all o2_cut_rel_step_right >> simp[]) >>
  rpt strip_tac >> fs[o2_chunk_tail_def] >>
  first_x_assum irule >> simp[] >> decide_tac
QED

Theorem o2_frame_observation_sym[local]:
  o2_frame_observation a b ==> o2_frame_observation b a
Proof
  simp[o2_frame_observation_def] >> metis_tac[frame_result_rel_sym]
QED

Theorem o2_chunk_extract[local]:
  o2_chunk_no_invoke g cuts /\ terminates (run_blocks (SUC k) D g t) ==>
  ?d r. d <= SUC k /\
        o2_cut_chunk (o2_real_oracle D t.vs_labels k) g cuts d t r /\
        run_blocks (SUC k) D g t = o2_chunk_tail (SUC k - d) D g r
Proof
  simp[o2_chunk_extract_exact]
QED

(* Contract a first chunk extracted from the driving run. The positive
   length of the chunk makes the normalized suffix strictly smaller. *)
Theorem o2_ctx_reverse_step[local]:
  o2_fn_chunk_ok M R m n f g /\ R f g s t /\
  o2_oracle_agree (o2_real_oracle D n k) (o2_real_oracle C m h) /\
  (!l u v. l <= k /\ R f g u v /\ terminates (run_blocks l D g v) ==>
           o2_frame_observation (run_blocks l D g v) (run_blocks h C f u)) /\
  terminates (run_blocks (SUC k) D g t) ==>
  o2_frame_observation (run_blocks (SUC k) D g t) (run_blocks (SUC h) C f s)
Proof
  strip_tac >> fs[o2_fn_chunk_ok_def] >>
  `s.vs_labels = m /\ t.vs_labels = n` by metis_tac[] >>
  qabbrev_tac `oracle = o2_real_oracle D n k` >>
  `?d b. d <= SUC k /\ o2_cut_chunk oracle g (fn_labels f) d t b /\
         run_blocks (SUC k) D g t = o2_chunk_tail (SUC k - d) D g b` by
    (drule_all o2_chunk_extract >> simp[Abbr `oracle`]) >>
  qabbrev_tac `a = o2_oracle_iter oracle f s` >>
  `o2_cut_result_rel (R f g) a b` by
    (fs[o2_chunk_sim_def, Abbr `a`] >> metis_tac[]) >>
  `terminates a` by metis_tac[o2_cut_result_rel_terminates] >>
  qabbrev_tac `a' = o2_oracle_iter (o2_real_oracle C m h) f s` >>
  `step_result_rel a a'` by (fs[Abbr `a`, Abbr `a'`] >> metis_tac[o2_oracle_iter_success]) >>
  `run_blocks (SUC h) C f s = o2_chunk_tail h C f a'` by
    simp[SimpLHS, o2_chunk_run_blocks, Abbr `a'`] >>
  simp[] >> irule o2_frame_observation_sym >> irule o2_chunk_tail_rel >>
  qexists_tac `R f g` >>
  reverse conj_tac >- (drule_all o2_cut_rel_step_left >> simp[]) >>
  `0 < d` by (drule o2_cut_chunk_complete >> simp[]) >>
  `SUC k - d <= k` by decide_tac >>
  rpt strip_tac >> fs[o2_chunk_tail_def] >> irule o2_frame_observation_sym >>
  first_x_assum irule >> simp[]
QED

Theorem o2_ctx_forward_fuel[local]:
  o2_ctx_chunk_ok M R C D m n ==>
  !k h. M * k <= h ==> o2_ctx_frame_at R C D k h
Proof
  strip_tac >>
  `0 < M` by fs[o2_ctx_chunk_ok_def] >>
  `o2_ctx_chunk_entries R C D m n` by metis_tac[o2_ctx_chunk_entries_fwd] >>
  Induct >- simp[o2_ctx_frame_at_def, run_blocks_zero_error, terminates_def] >>
  Cases_on `h` >- (simp[MULT_CLAUSES] >> decide_tac) >>
  rename1 `M * SUC k <= SUC h` >> strip_tac >>
  `M + M * k <= SUC h` by fs[MULT_CLAUSES, ADD_COMM] >>
  `M * k <= h` by decide_tac >>
  `o2_ctx_frame_at R C D k h` by metis_tac[] >>
  `o2_oracle_agree (o2_real_oracle C m k) (o2_real_oracle D n h)` by
    metis_tac[o2_real_oracle_entry_agree] >>
  simp[o2_ctx_frame_at_def] >> rpt gen_tac >> strip_tac >>
  drule_all o2_ctx_chunk_ok_pair >> strip_tac >>
  irule o2_ctx_forward_step >> simp[] >>
  qexistsl_tac [`M`,`R`,`M * k`,`m`,`n`] >> simp[] >>
  rpt strip_tac >> irule o2_frame_at_apply >> metis_tac[]
QED

Theorem o2_ctx_reverse_fuel[local]:
  o2_ctx_chunk_ok M R C D m n ==>
  !k h. k <= h ==> o2_ctx_frame_at (\g f t s. R f g s t) D C k h
Proof
  strip_tac >>
  `o2_ctx_chunk_entries (\g f t s. R f g s t) D C n m` by
    metis_tac[o2_ctx_chunk_entries_rev] >>
  completeInduct_on `k` >> rpt gen_tac >>
  Cases_on `k` >- simp[o2_ctx_frame_at_def, run_blocks_zero_error, terminates_def] >>
  Cases_on `h` >- simp[] >>
  rename1 `SUC k <= SUC h` >> simp[] >> strip_tac >>
  `o2_ctx_frame_at (\g f t s. R f g s t) D C k h` by
    (first_x_assum irule >> simp[]) >>
  `o2_oracle_agree (o2_real_oracle D n k) (o2_real_oracle C m h)` by
    metis_tac[o2_real_oracle_entry_agree] >>
  simp[o2_ctx_frame_at_def] >> rpt gen_tac >> strip_tac >>
  drule_all o2_ctx_chunk_ok_pair >> strip_tac >>
  irule o2_ctx_reverse_step >> simp[] >>
  qexistsl_tac [`M`,`R`,`m`,`n`] >> simp[] >>
  rpt strip_tac >>
  `o2_ctx_frame_at (\g f t s. R f g s t) D C l h` by
    (first_x_assum irule >> decide_tac) >>
  irule o2_frame_at_apply >> simp[] >>
  conj_tac >- (qexists_tac `name` >> simp[]) >>
  qexists_tac `\g f t s. R f g s t` >> simp[]
QED

Theorem o2_frame_observation_restore[local]:
  o2_frame_observation (run_blocks k C f s) r ==>
  frame_result_rel (run_blocks k C f s) (result_with_labels s.vs_labels r)
Proof
  simp[o2_frame_observation_def] >> strip_tac >>
  `frame_result_rel (result_with_labels s.vs_labels (run_blocks k C f s))
     (result_with_labels s.vs_labels r)` by (irule o2_frame_result_labels >> simp[]) >>
  fs[o2_run_blocks_labels]
QED

(* Both inductions quantify over every successful lookup, so recursive
   and mutually recursive INVOKEs require no call-graph hypothesis. *)
Theorem o2_ctx_chunk_frames:
  o2_ctx_chunk_ok M R C D m n /\
  lookup_function name C.ctx_functions = SOME f /\
  lookup_function name D.ctx_functions = SOME g /\ R f g s t ==>
  (!k. terminates (run_blocks k C f s) ==>
       frame_result_rel (run_blocks k C f s)
         (result_with_labels s.vs_labels (run_blocks (M * k) D g t))) /\
  (!k. terminates (run_blocks k D g t) ==>
       frame_result_rel (run_blocks k C f s)
         (result_with_labels s.vs_labels (run_blocks k D g t)))
Proof
  strip_tac >> conj_tac
  >- (rpt strip_tac >> irule o2_frame_observation_restore >>
      drule o2_ctx_forward_fuel >> disch_then (qspecl_then [`k`,`M * k`] mp_tac) >>
      simp[o2_ctx_frame_at_def] >> metis_tac[]) >>
  rpt strip_tac >> irule o2_frame_observation_restore >> irule o2_frame_observation_sym >>
  drule o2_ctx_reverse_fuel >> disch_then (qspecl_then [`k`,`k`] mp_tac) >>
  simp[o2_ctx_frame_at_def] >> metis_tac[]
QED

Theorem o2_ctx_chunk_reverse_oracle_agree:
  o2_ctx_chunk_ok M R C D m n ==>
  o2_oracle_agree (o2_real_oracle D n k) (o2_real_oracle C m k)
Proof
  strip_tac >> irule o2_real_oracle_entry_agree >>
  qexists_tac `\g f t s. R f g s t` >>
  conj_tac >- (irule o2_ctx_chunk_entries_rev >> metis_tac[]) >>
  drule o2_ctx_reverse_fuel >>
  disch_then (qspecl_then [`k`,`k`] mp_tac) >> simp[]
QED
