(* Transport the ADD prefix and the forcing point independently: only the
   latter can move from the split block to the continuation. *)
Theory o2M2vInlineForcedAddScratch
Ancestors
  list rich_list cfgTransform venomInst venomWf venomExecProps
  o2M2vStoreLineScratch

Theorem forced_cut_keeps_add[local]:
  idx < LENGTH (pre ++ i::post) /\
  (EL idx (pre ++ i::post)).inst_opcode = INVOKE /\
  i.inst_opcode = ADD /\ EVERY (\x. x.inst_opcode <> INVOKE) pre ==>
  TAKE idx (pre ++ i::post) ++ [jmp] =
    pre ++ i::(TAKE (idx - SUC (LENGTH pre)) post ++ [jmp])
Proof
  strip_tac >>
  `LENGTH pre < idx` by
    (CCONTR_TAC >> Cases_on `idx = LENGTH pre`
     >- gvs[EL_LENGTH_APPEND_0] >>
     `idx < LENGTH pre` by decide_tac >>
     fs[EL_APPEND_EQN, EVERY_EL]) >>
  `LENGTH pre <= idx /\ 0 < idx - LENGTH pre /\
   idx - LENGTH pre - 1 = idx - SUC (LENGTH pre)` by decide_tac >>
  once_rewrite_tac[rich_listTheory.TAKE_APPEND] >> simp[TAKE_LENGTH_TOO_LONG]
QED

Theorem forced_phi_keeps_add[local]:
  i.inst_opcode = ADD /\ EVERY (\x. x.inst_opcode <> INVOKE) pre /\
  (ys = pre ++ i::post \/ ys = MAP
    (\x. if x.inst_opcode <> PHI then x else subst_label_inst cut r x)
    (pre ++ i::post)) ==>
  ?pre' post'. ys = pre' ++ [i] ++ post' /\
               EVERY (\x. x.inst_opcode <> INVOKE) pre'
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac
    (CONJUNCTS_THEN2 assume_tac DISJ_CASES_TAC))
  >- (qexistsl [`pre`,`post`] >> simp[]) >>
  qexistsl [`MAP (\x. if x.inst_opcode <> PHI then x else subst_label_inst cut r x) pre`,
            `MAP (\x. if x.inst_opcode <> PHI then x else subst_label_inst cut r x) post`] >>
  simp[MAP_APPEND, EVERY_MAP, EVERY_MEM, subst_label_inst_def] >>
  rpt strip_tac >> Cases_on `x.inst_opcode = PHI` >> gvs[EVERY_MEM]
QED

Theorem m2v_inline_forced_add_block_from_layout:
  wf_function caller /\ MEM cb caller.fn_blocks /\ MEM wbb caller.fn_blocks /\
  idx < LENGTH cb.bb_instructions /\ (EL idx cb.bb_instructions).inst_opcode = INVOKE /\
  (?jmp. jmp.inst_opcode = JMP /\
    !bb. MEM bb caller.fn_blocks ==>
      ?ob. MEM ob out.fn_blocks /\ ob.bb_label = bb.bb_label /\
        (!other. MEM other out.fn_blocks /\ other.bb_label = bb.bb_label ==> other = ob) /\
        let xs = if bb.bb_label = cb.bb_label then TAKE idx cb.bb_instructions ++ [jmp]
                 else bb.bb_instructions in
        ob.bb_instructions = xs \/ ob.bb_instructions = MAP
          (\i. if i.inst_opcode <> PHI then i else subst_label_inst cb.bb_label r i) xs) /\
  i.inst_opcode = ADD /\ wbb.bb_instructions = pre ++ [i] ++ post /\
  EVERY (\x. x.inst_opcode <> INVOKE) pre ==>
  ?wb. MEM wb out.fn_blocks /\ wb.bb_label = wbb.bb_label /\
       MEM i wb.bb_instructions /\
       ?pre' post'. wb.bb_instructions = pre' ++ [i] ++ post' /\
                    EVERY (\x. x.inst_opcode <> INVOKE) pre'
Proof
  strip_tac >>
  qpat_x_assum `!bb. MEM bb caller.fn_blocks ==> _` (qspec_then `wbb` mp_tac) >>
  simp[LET_THM] >> disch_then (qx_choose_then `ob` (map_every assume_tac o CONJUNCTS)) >>
  qexists_tac `ob` >> simp[] >>
  qabbrev_tac `xs = if wbb.bb_label = cb.bb_label then
    TAKE idx cb.bb_instructions ++ [jmp] else wbb.bb_instructions` >>
  `?suffix. xs = pre ++ i::suffix` by
    (Cases_on `wbb.bb_label = cb.bb_label` >> simp[Abbr `xs`]
     >- (`wbb = cb` by
           (fs[wf_function_def,fn_labels_def] >> metis_tac[MEM_lookup_block,optionTheory.SOME_11]) >>
         qexists_tac `TAKE (idx - SUC (LENGTH pre)) post ++ [jmp]` >>
         qpat_x_assum `wbb = cb` SUBST_ALL_TAC >>
         qpat_x_assum `cb.bb_instructions = _`
           (SUBST_ALL_TAC o REWRITE_RULE [GSYM listTheory.APPEND_ASSOC, APPEND]) >>
         pure_rewrite_tac[GSYM listTheory.APPEND_ASSOC, APPEND] >>
         irule forced_cut_keeps_add >> simp[]) >>
     qexists_tac `post` >> fs[GSYM listTheory.APPEND_ASSOC]) >>
  `?pre' post'. ob.bb_instructions = pre' ++ [i] ++ post' /\
                 EVERY (\x. x.inst_opcode <> INVOKE) pre'` by
    (irule forced_phi_keeps_add >> metis_tac[]) >>
  conj_tac >- simp[] >> metis_tac[]
QED

Theorem forced_distinct_destination[local]:
  wf_function caller /\ MEM cb caller.fn_blocks /\
  idx < LENGTH cb.bb_instructions /\ (EL idx cb.bb_instructions).inst_opcode = INVOKE /\
  u <> v /\ branch_forces T caller u v w ==> v <> cb.bb_label
Proof
  strip_tac >> strip_tac >>
  `lookup_block cb.bb_label caller.fn_blocks = SOME cb` by
    (fs[wf_function_def,fn_labels_def] >> metis_tac[MEM_lookup_block]) >>
  qpat_x_assum `branch_forces T _ _ _ _`
    (mp_tac o REWRITE_RULE [branch_forces_def,LET_THM]) >>
  disch_then strip_assume_tac >> gvs[EVERY_EL]
QED

Theorem m2v_inline_force_at_projected_index:
  wf_function caller /\ MEM cb caller.fn_blocks /\
  idx < LENGTH cb.bb_instructions /\ (EL idx cb.bb_instructions).inst_opcode = INVOKE /\
  (!n. n < LENGTH cpath - 1 ==>
    ?t. t < LENGTH path - 1 /\
        EL t path = (if EL n cpath = cb.bb_label then r else EL n cpath) /\
        (0 < n /\ EL n cpath <> cb.bb_label ==>
          0 < t /\ EL (t - 1) path =
            (if EL (n - 1) cpath = cb.bb_label then r else EL (n - 1) cpath))) /\
  (!u v. branch_forces T caller u v w ==>
     branch_forces T out (if u = cb.bb_label then r else u)
                         (if v = cb.bb_label then r else v) w) ==>
  (?n. n < LENGTH cpath - 1 /\
       (branch_forces T caller (EL n cpath) (EL n cpath) w \/
        0 < n /\ branch_forces T caller (EL (n - 1) cpath) (EL n cpath) w)) ==>
  ?t. t < LENGTH path - 1 /\
       (branch_forces T out (EL t path) (EL t path) w \/
        0 < t /\ branch_forces T out (EL (t - 1) path) (EL t path) w)
Proof
  strip_tac >>
  disch_then (qx_choose_then `n` (CONJUNCTS_THEN2 assume_tac (mk_asm "force"))) >>
  qpat_x_assum `!n. n < LENGTH cpath - 1 ==> _` drule >>
  disch_then (qx_choose_then `t` strip_assume_tac) >>
  qexists_tac `t` >> conj_tac >- first_assum ACCEPT_TAC >>
  asm_x "force" DISJ_CASES_TAC
  >- (disj1_tac >> metis_tac[]) >>
  Cases_on `EL (n - 1) cpath = EL n cpath`
  >- (disj1_tac >> metis_tac[]) >>
  `EL n cpath <> cb.bb_label` by metis_tac[forced_distinct_destination] >>
  disj2_tac >> metis_tac[]
QED
