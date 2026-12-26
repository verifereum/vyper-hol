(* Transport the on-path ADD occurrence and its read-to-ADD window. *)
Theory o2M2vInlineOnPathAddScratch
Ancestors bool[qualified,ignore_grammar] arithmetic[qualified,ignore_grammar]
  list rich_list cfgTransform venomWf venomInst venomExecProps

Theorem onpath_slice_el[local]:
  hi <= LENGTH xs ==>
  (EVERY p (TAKE (hi - lo) (DROP lo xs)) <=>
   !k. lo <= k /\ k < hi ==> p (EL k xs))
Proof
  strip_tac >> `hi - lo <= LENGTH xs - lo` by decide_tac >>
  simp[EVERY_EL] >> eq_tac
  >- (rpt strip_tac >> first_x_assum (qspec_then `k - lo` mp_tac) >>
      `k - lo < hi - lo /\ k - lo + lo = k /\ k < LENGTH xs` by decide_tac >>
      simp[EL_TAKE,EL_DROP]) >>
  rpt strip_tac >> rename1 `h < hi - lo` >>
  `h + lo < hi /\ lo <= h + lo /\ h + lo < LENGTH xs` by decide_tac >>
  simp[EL_TAKE,EL_DROP]
QED

Theorem onpath_window_shift[local]:
  (!u. u < LENGTH xs /\ EL u xs = i /\ j + d < u ==>
       EVERY (\x. x.inst_opcode <> INVOKE)
         (TAKE (u - (j + d)) (DROP (j + d) xs))) /\
  (!t. t < LENGTH ys /\ EL t ys = i ==>
       t + d < LENGTH xs /\ EL (t + d) xs = i /\
       !k. k < t ==> (EL k ys).inst_opcode = (EL (k + d) xs).inst_opcode) ==>
  !t. t < LENGTH ys /\ EL t ys = i /\ j < t ==>
      EVERY (\x. x.inst_opcode <> INVOKE) (TAKE (t - j) (DROP j ys))
Proof
  strip_tac >> rpt strip_tac >>
  `t + d < LENGTH xs /\ EL (t + d) xs = i /\
    !k. k < t ==> (EL k ys).inst_opcode = (EL (k + d) xs).inst_opcode` by metis_tac[] >>
  `EVERY (\x. x.inst_opcode <> INVOKE)
     (TAKE ((t + d) - (j + d)) (DROP (j + d) xs))` by
    (first_x_assum irule >> simp[]) >>
  `t <= LENGTH ys /\ t + d <= LENGTH xs` by decide_tac >>
  fs[onpath_slice_el] >> rpt strip_tac >>
  `j + d <= k + d /\ k + d < t + d` by decide_tac >> metis_tac[]
QED

Theorem onpath_phi_layout[local]:
  i.inst_opcode = ADD /\
  (ys = zs \/ ys = MAP (\x. if x.inst_opcode <> PHI then x
                            else subst_label_inst a r x) zs) ==>
  LENGTH ys = LENGTH zs /\
  !t. t < LENGTH zs ==>
      (EL t ys = i <=> EL t zs = i) /\
      (EL t ys).inst_opcode = (EL t zs).inst_opcode
Proof
  strip_tac >> gvs[] >> rpt strip_tac >>
  simp[EL_MAP] >> IF_CASES_TAC >> gvs[subst_label_inst_def] >>
  eq_tac >> strip_tac >>
  first_x_assum (mp_tac o AP_TERM ``instruction_inst_opcode``) >> gvs[]
QED

Theorem onpath_prefix_layout[local]:
  n <= LENGTH xs /\ i.inst_opcode = ADD /\ ~MEM i tail /\
  (ys = TAKE n xs ++ tail \/ ys = MAP
       (\x. if x.inst_opcode <> PHI then x else subst_label_inst a r x)
       (TAKE n xs ++ tail)) ==>
  LENGTH ys = n + LENGTH tail /\
  (!t. t < n /\ EL t xs = i ==> t < LENGTH ys /\ EL t ys = i) /\
  (!t. t < LENGTH ys /\ EL t ys = i ==>
       t < n /\ EL t xs = i /\
       !k. k < t ==> (EL k ys).inst_opcode = (EL k xs).inst_opcode)
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac
    (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac assume_tac))) >>
  `LENGTH (TAKE n xs) = n` by simp[] >>
  drule_all onpath_phi_layout >> simp[] >> strip_tac >>
  simp[] >> conj_tac
  >- (rpt strip_tac >> `t < n + LENGTH tail` by decide_tac >>
      fs[EL_APPEND_EQN,EL_TAKE]) >>
  gen_tac >> strip_tac >>
  `t < n + LENGTH tail` by metis_tac[] >>
  `EL t (TAKE n xs ++ tail) = i` by metis_tac[] >>
  `t < n` by
    (CCONTR_TAC >> `t - n < LENGTH tail` by decide_tac >>
     qpat_x_assum `EL t (TAKE n xs ++ tail) = i` mp_tac >>
     simp[EL_APPEND_EQN] >> metis_tac[EL_MEM]) >>
  `EL t xs = i` by
    (qpat_x_assum `EL t (TAKE n xs ++ tail) = i` mp_tac >>
     simp[EL_APPEND_EQN,EL_TAKE]) >>
  simp[] >> rpt strip_tac >>
  `k < n /\ k < n + LENGTH tail` by decide_tac >>
  `(EL k ys).inst_opcode = (EL k (TAKE n xs ++ tail)).inst_opcode` by metis_tac[] >>
  simp[EL_APPEND_EQN,EL_TAKE]
QED

Theorem onpath_mem_front_last[local]:
  xs <> [] ==> (MEM x xs <=> MEM x (FRONT xs) \/ x = LAST xs)
Proof
  metis_tac[MEM_APPEND,APPEND_FRONT_LAST,MEM]
QED

Theorem onpath_cut_suffix[local]:
  k < LENGTH xs /\ EL k xs = i /\ idx < k ==>
  MEM i (DROP (SUC idx) xs)
Proof
  strip_tac >> simp[Once MEM_EL] >> qexists_tac `k - SUC idx` >>
  `k - SUC idx + SUC idx = k /\ k - SUC idx < LENGTH xs - SUC idx` by decide_tac >>
  simp[EL_DROP]
QED

Theorem onpath_cut_excludes_window[local]:
  idx < k /\ k < LENGTH xs /\ (EL idx xs).inst_opcode = INVOKE /\
  EL k xs = i /\ j0 <= idx /\
  (!t. t < LENGTH xs /\ EL t xs = i /\ j0 < t ==>
       EVERY (\x. x.inst_opcode <> INVOKE) (TAKE (t - j0) (DROP j0 xs))) ==> F
Proof
  strip_tac >>
  `j0 < k /\ k <= LENGTH xs` by decide_tac >>
  `EVERY (\x. x.inst_opcode <> INVOKE) (TAKE (k - j0) (DROP j0 xs))` by metis_tac[] >>
  fs[onpath_slice_el] >> metis_tac[]
QED

Theorem onpath_suffix_window[local]:
  (!t. t < LENGTH xs /\ EL t xs = i /\ j + d < t ==>
       EVERY (\x. x.inst_opcode <> INVOKE) (TAKE (t - (j + d)) (DROP (j + d) xs))) ==>
  !t. t < LENGTH (DROP d xs) /\ EL t (DROP d xs) = i /\ j < t ==>
      EVERY (\x. x.inst_opcode <> INVOKE) (TAKE (t - j) (DROP j (DROP d xs)))
Proof
  strip_tac >>
  `!t. t < LENGTH (DROP d xs) /\ EL t (DROP d xs) = i ==>
       t + d < LENGTH xs /\ EL (t + d) xs = i /\
       !k. k < t ==> (EL k (DROP d xs)).inst_opcode = (EL (k + d) xs).inst_opcode` by
    (gen_tac >> simp[] >> strip_tac >>
     `t + d < LENGTH xs` by decide_tac >> fs[EL_DROP] >> rpt strip_tac >>
     `k + d < LENGTH xs` by decide_tac >> simp[EL_DROP]) >>
  metis_tac[onpath_window_shift]
QED

Theorem onpath_preserved_label[local]:
  MEM ob out.fn_blocks /\ ob.bb_label = l /\ MEM l path /\
  (MEM l (FRONT cpath) ==> MEM l (FRONT path)) /\
  (~MEM l (FRONT path) ==> j0 = j) /\
  (!t. ~MEM l (FRONT cpath) /\ t < LENGTH xs /\ EL t xs = i /\ j0 < t ==>
       EVERY (\x. x.inst_opcode <> INVOKE) (TAKE (t - j0) (DROP j0 xs))) /\
  MEM i ob.bb_instructions /\ n <= LENGTH xs /\
  (!t. t < LENGTH ob.bb_instructions /\ EL t ob.bb_instructions = i ==>
       t < n /\ EL t xs = i /\
       !k. k < t ==> (EL k ob.bb_instructions).inst_opcode = (EL k xs).inst_opcode) ==>
  ?wb. MEM wb out.fn_blocks /\ MEM i wb.bb_instructions /\ MEM wb.bb_label path /\
       (!t. ~MEM wb.bb_label (FRONT path) /\ t < LENGTH wb.bb_instructions /\
            EL t wb.bb_instructions = i /\ j < t ==>
            EVERY (\x. x.inst_opcode <> INVOKE) (TAKE (t - j) (DROP j wb.bb_instructions)))
Proof
  strip_tac >> qexists_tac `ob` >> simp[] >> rpt strip_tac >>
  `~MEM l (FRONT cpath) /\ j0 = j` by metis_tac[] >>
  `!u. u < LENGTH xs /\ EL u xs = i /\ j + 0 < u ==>
       EVERY (\x. x.inst_opcode <> INVOKE) (TAKE (u - (j + 0)) (DROP (j + 0) xs))` by fs[] >>
  `!v. v < LENGTH ob.bb_instructions /\ EL v ob.bb_instructions = i ==>
       v + 0 < LENGTH xs /\ EL (v + 0) xs = i /\
       !k. k < v ==> (EL k ob.bb_instructions).inst_opcode = (EL (k + 0) xs).inst_opcode` by
    (simp[] >> rpt strip_tac >> `v < n` by metis_tac[] >>
     `v < LENGTH xs` by decide_tac >> metis_tac[]) >>
  metis_tac[onpath_window_shift,arithmeticTheory.ADD_0]
QED

Theorem onpath_relocated_label[local]:
  MEM rb out.fn_blocks /\ rb.bb_label = r /\ rb.bb_instructions = DROP (SUC idx) xs /\
  idx < k /\ k < LENGTH xs /\ EL k xs = i /\ (EL idx xs).inst_opcode = INVOKE /\
  (MEM (l:string) (FRONT cpath) ==> MEM r (FRONT path)) /\
  (LAST path = r ==> j0 = SUC idx + j) /\
  (~MEM l (FRONT cpath) /\ LAST path <> r ==> j0 <= idx) /\
  path <> [] /\
  (!t. ~MEM l (FRONT cpath) /\ t < LENGTH xs /\ EL t xs = i /\ j0 < t ==>
       EVERY (\x. x.inst_opcode <> INVOKE) (TAKE (t - j0) (DROP j0 xs))) ==>
  ?wb. MEM wb out.fn_blocks /\ MEM i wb.bb_instructions /\ MEM wb.bb_label path /\
       (!t. ~MEM wb.bb_label (FRONT path) /\ t < LENGTH wb.bb_instructions /\
            EL t wb.bb_instructions = i /\ j < t ==>
            EVERY (\x. x.inst_opcode <> INVOKE) (TAKE (t - j) (DROP j wb.bb_instructions)))
Proof
  strip_tac >>
  `MEM i (DROP (SUC idx) xs)` by metis_tac[onpath_cut_suffix] >>
  Cases_on `MEM l (FRONT cpath)`
  >- (`MEM r (FRONT path)` by metis_tac[] >> qexists_tac `rb` >>
      simp[] >> metis_tac[MEM_FRONT_NOT_NIL]) >>
  Cases_on `LAST path = r`
  >- (`j0 = SUC idx + j` by metis_tac[] >> qexists_tac `rb` >>
      `MEM r path` by metis_tac[onpath_mem_front_last] >>
      simp[] >> fs[arithmeticTheory.ADD_COMM] >>
      drule onpath_suffix_window >> simp[]) >>
  `j0 <= idx` by metis_tac[] >>
  metis_tac[onpath_cut_excludes_window]
QED

Theorem onpath_projected_read[local]:
  path <> [] /\ cpath <> [] /\ MEM l cpath /\
  MEM l (fn_labels caller) /\ ~MEM r (fn_labels caller) /\
  LAST cpath = (if MEM (LAST path) (fn_labels caller) then LAST path else cut) /\
  j0 = (if MEM (LAST path) (fn_labels caller) then j
        else if LAST path = r then SUC idx + j else idx) /\
  (l = cut /\ LAST path = cut ==> j <= idx) ==>
  (MEM l path /\ ~MEM l (FRONT path) ==> j0 = j) /\
  (LAST path = r ==> j0 = SUC idx + j) /\
  (l = cut /\ ~MEM l (FRONT cpath) /\ LAST path <> r ==> j0 <= idx)
Proof
  strip_tac >> conj_tac
  >- (strip_tac >> `l = LAST path` by metis_tac[onpath_mem_front_last] >> fs[]) >>
  conj_tac >- (strip_tac >> fs[]) >>
  strip_tac >> `l = LAST cpath` by metis_tac[onpath_mem_front_last] >>
  Cases_on `MEM (LAST path) (fn_labels caller)` >> fs[]
QED

Theorem m2v_inline_on_path_add_from_layout:
  wf_function caller /\ MEM cb caller.fn_blocks /\ MEM wbb caller.fn_blocks /\
  idx < LENGTH cb.bb_instructions /\ (EL idx cb.bb_instructions).inst_opcode = INVOKE /\
  (?rb. MEM rb out.fn_blocks /\ rb.bb_label = r /\
        rb.bb_instructions = DROP (SUC idx) cb.bb_instructions) /\
  (?jmp. jmp.inst_opcode = JMP /\
    !bb. MEM bb caller.fn_blocks ==>
      ?ob. MEM ob out.fn_blocks /\ ob.bb_label = bb.bb_label /\
        (!other. MEM other out.fn_blocks /\ other.bb_label = bb.bb_label ==> other = ob) /\
        let xs = if bb.bb_label = cb.bb_label then TAKE idx cb.bb_instructions ++ [jmp]
                 else bb.bb_instructions in
        ob.bb_instructions = xs \/ ob.bb_instructions = MAP
          (\i. if i.inst_opcode <> PHI then i else subst_label_inst cb.bb_label r i) xs) /\
  path <> [] /\ ~MEM r (fn_labels caller) /\
  cpath = FILTER (\l. MEM l (fn_labels caller)) path /\ cpath <> [] /\
  LAST cpath = (if MEM (LAST path) (fn_labels caller) then LAST path else cb.bb_label) /\
  (!l. MEM l (FRONT cpath) ==>
       MEM l (FRONT path) /\ (l = cb.bb_label ==> MEM r (FRONT path))) /\
  (?b. MEM b out.fn_blocks /\ b.bb_label = LAST path /\ j < LENGTH b.bb_instructions) /\
  j0 = (if MEM (LAST path) (fn_labels caller) then j
        else if LAST path = r then SUC idx + j else idx) /\
  MEM wbb.bb_label cpath /\ MEM i wbb.bb_instructions /\ i.inst_opcode = ADD /\
  (!t. ~MEM wbb.bb_label (FRONT cpath) /\ t < LENGTH wbb.bb_instructions /\
       EL t wbb.bb_instructions = i /\ j0 < t ==>
       EVERY (\x. x.inst_opcode <> INVOKE) (TAKE (t - j0) (DROP j0 wbb.bb_instructions))) ==>
  ?wb. MEM wb out.fn_blocks /\ MEM i wb.bb_instructions /\ MEM wb.bb_label path /\
       (!t. ~MEM wb.bb_label (FRONT path) /\ t < LENGTH wb.bb_instructions /\
            EL t wb.bb_instructions = i /\ j < t ==>
            EVERY (\x. x.inst_opcode <> INVOKE) (TAKE (t - j) (DROP j wb.bb_instructions)))
Proof
  strip_tac >>
  qabbrev_tac `cut = cb.bb_label` >> qabbrev_tac `l = wbb.bb_label` >>
  qabbrev_tac `xs = wbb.bb_instructions` >>
  `MEM l path /\ MEM l (fn_labels caller)` by
    (qpat_x_assum `MEM l cpath` mp_tac >> simp[MEM_FILTER]) >>
  `l = cut ==> wbb = cb` by
    (strip_tac >> fs[wf_function_def,fn_labels_def,Abbr `l`,Abbr `cut`] >>
     metis_tac[MEM_lookup_block,optionTheory.SOME_11]) >>
  qpat_x_assum `!bb. MEM bb caller.fn_blocks ==> _` (qspec_then `wbb` mp_tac) >>
  simp[LET_THM] >> disch_then (qx_choose_then `ob` (map_every assume_tac o CONJUNCTS)) >>
  qabbrev_tac `n = if l = cut then idx else LENGTH xs` >>
  qabbrev_tac `tail = if l = cut then [jmp] else []` >>
  `i <> jmp` by (strip_tac >> gvs[]) >>
  `n <= LENGTH xs /\ ~MEM i tail` by
    (Cases_on `l = cut` >> gvs[Abbr `n`,Abbr `tail`,Abbr `xs`] >> decide_tac) >>
  Q.SUBGOAL_THEN `ob.bb_instructions = TAKE n xs ++ tail \/
    ob.bb_instructions = MAP (\x. if x.inst_opcode <> PHI then x else subst_label_inst cut r x)
      (TAKE n xs ++ tail)` assume_tac
  >- (Cases_on `l = cut` >> gvs[Abbr `n`,Abbr `tail`,Abbr `xs`]) >>
  drule_all onpath_prefix_layout >> strip_tac >>
  qpat_x_assum `MEM i xs` (mp_tac o REWRITE_RULE [MEM_EL]) >>
  disch_then (qx_choose_then `k` strip_assume_tac) >>
  `l = cut /\ LAST path = cut ==> j <= idx` by
    (strip_tac >> `b = ob` by metis_tac[] >>
     `LENGTH ob.bb_instructions = SUC idx` by fs[Abbr `n`,Abbr `tail`] >>
     `j < SUC idx` by metis_tac[] >> decide_tac) >>
  ` (MEM l path /\ ~MEM l (FRONT path) ==> j0 = j) /\
    (LAST path = r ==> j0 = SUC idx + j) /\
    (l = cut /\ ~MEM l (FRONT cpath) /\ LAST path <> r ==> j0 <= idx)` by
    (match_mp_tac onpath_projected_read >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  Cases_on `k < n`
  >- (`MEM i ob.bb_instructions` by metis_tac[EL_MEM] >>
      match_mp_tac onpath_preserved_label >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[]) >>
  `l = cut` by (CCONTR_TAC >> fs[Abbr `n`]) >>
  `wbb = cb` by metis_tac[] >>
  `idx < k` by (Cases_on `k = idx` >> gvs[Abbr `n`,Abbr `xs`] >> decide_tac) >>
  match_mp_tac onpath_relocated_label >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[Abbr `xs`]
QED
