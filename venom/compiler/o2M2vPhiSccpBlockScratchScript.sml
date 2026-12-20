Theory o2M2vPhiSccpBlockScratch
Ancestors
  o2M2vMssaSccpOrderScratch o2M2vMssaSccpBodyScratch o2M2vStoreTrialScratch
  phiTransform phiOrigins dfgDefs sccpDefs sccpProofsBase
  venomWf venomWfProps venomInst simplifyCfgStruct finite_map pred_set list rich_list

Theorem m2v_phi_sccp_origin_shape:
  phi_single_origin dfg i = SOME root ==>
  i.inst_opcode = PHI /\ ?x. i.inst_outputs = [x]
Proof
  metis_tac[phi_single_origin_boundary,is_phi_inst_def]
QED

Theorem m2v_phi_sccp_regulars:
  !xs.
    (!k l. k < l /\ l < LENGTH xs /\ (EL l xs).inst_opcode = PHI ==>
           (EL k xs).inst_opcode = PHI) ==>
    FILTER (\i. ~is_pseudo i.inst_opcode) (MAP (phiTransform$transform_inst dfg) xs) =
      MAP (phiTransform$transform_inst dfg)
          (FILTER (\i. ?r. phi_single_origin dfg i = SOME r) xs) ++
      FILTER (\i. ~is_pseudo i.inst_opcode) xs
Proof
  Induct >> simp[] >> rpt strip_tac >>
  `!k l. k < l /\ l < LENGTH xs /\ (EL l xs).inst_opcode = PHI ==>
         (EL k xs).inst_opcode = PHI` by
    (rpt strip_tac >>
     qpat_x_assum `!k l. _ ==> (EL k (h::xs)).inst_opcode = PHI`
       (qspecl_then [`SUC k`,`SUC l`] mp_tac) >> simp[]) >>
  qpat_x_assum `_ ==> FILTER _ (MAP _ xs) = _` (drule_then assume_tac) >>
  Cases_on `phi_single_origin dfg h`
  >- (simp[transform_inst_identity] >>
      Cases_on `is_pseudo h.inst_opcode` >> simp[] >>
      `EVERY (\i. i.inst_opcode <> PHI) xs` by
        (simp[EVERY_EL] >> rpt strip_tac >>
         qpat_x_assum `!k l. _ ==> (EL k (h::xs)).inst_opcode = PHI`
           (qspecl_then [`0`,`SUC n`] mp_tac) >> simp[] >>
         metis_tac[is_pseudo_def]) >>
      `FILTER (\i. ?r. phi_single_origin dfg i = SOME r) xs = []` by
        (fs[FILTER_EQ_NIL,EVERY_MEM] >> metis_tac[m2v_phi_sccp_origin_shape]) >>
      simp[]) >>
  `h.inst_opcode = PHI` by metis_tac[m2v_phi_sccp_origin_shape] >>
  simp[transform_inst_single_origin_not_pseudo,is_pseudo_def]
QED

Theorem m2v_phi_sccp_kept_pseudos:
  !xs.
    FILTER (\i. is_pseudo i.inst_opcode) (MAP (phiTransform$transform_inst dfg) xs) =
    FILTER (\i. is_pseudo i.inst_opcode /\ phi_single_origin dfg i = NONE) xs
Proof
  Induct >> simp[] >> strip_tac >> Cases_on `phi_single_origin dfg h` >>
  fs[transform_inst_def,is_pseudo_def]
QED

Theorem m2v_phi_sccp_partition_front:
  EVERY (\i. ~is_terminator i.inst_opcode) xs /\ is_terminator j.inst_opcode ==>
  phi_partition_insts (xs ++ [j]) =
    FILTER (\i. is_pseudo i.inst_opcode) xs ++
    FILTER (\i. ~is_pseudo i.inst_opcode) xs ++ [j]
Proof
  strip_tac >>
  `~is_pseudo j.inst_opcode` by metis_tac[m2v_order_sccp_pseudo_shape] >>
  `FILTER (\i. is_terminator i.inst_opcode) xs = []` by simp[FILTER_EQ_NIL] >>
  `FILTER (\i. ~is_pseudo i.inst_opcode /\ ~is_terminator i.inst_opcode) xs =
   FILTER (\i. ~is_pseudo i.inst_opcode) xs` by
    (simp[rich_listTheory.FILTER_EQ] >> fs[EVERY_MEM]) >>
  simp[phi_partition_insts_def,FILTER_APPEND_DISTRIB]
QED

Theorem m2v_phi_sccp_layout:
  bb_well_formed bb ==>
  ?xs j ps cs.
    bb.bb_instructions = xs ++ [j] /\ j = LAST bb.bb_instructions /\
    EVERY (\i. ~is_terminator i.inst_opcode) xs /\
    EVERY (\i. is_pseudo i.inst_opcode /\ MEM i bb.bb_instructions) ps /\
    (!i. MEM i cs <=>
      MEM i bb.bb_instructions /\ ?r. phi_single_origin dfg i = SOME r) /\
    (phiTransform$transform_block dfg bb).bb_instructions =
    ps ++ MAP (phiTransform$transform_inst dfg) cs ++
    FILTER (\i. ~is_pseudo i.inst_opcode) xs ++ [j]
Proof
  strip_tac >> qabbrev_tac `xs = FRONT bb.bb_instructions` >>
  qabbrev_tac `j = LAST bb.bb_instructions` >>
  `bb.bb_instructions = xs ++ [j] /\ is_terminator j.inst_opcode` by
    fs[Abbr `xs`,Abbr `j`,bb_well_formed_def,APPEND_FRONT_LAST] >>
  `EVERY (\i. ~is_terminator i.inst_opcode) xs` by
    metis_tac[bb_well_formed_front_nonterminators] >>
  `(!k l. k < l /\ l < LENGTH xs /\ (EL l xs).inst_opcode = PHI ==>
         (EL k xs).inst_opcode = PHI)` by
    (fs[bb_well_formed_def] >> rpt strip_tac >>
     first_x_assum (qspecl_then [`k`,`l`] mp_tac) >>
     simp[rich_listTheory.EL_APPEND1] >> decide_tac) >>
  `phi_single_origin dfg j = NONE` by
    (Cases_on `phi_single_origin dfg j` >>
     metis_tac[m2v_phi_sccp_origin_shape,is_terminator_not_phi]) >>
  `EVERY (\i. ~is_terminator i.inst_opcode) (MAP (phiTransform$transform_inst dfg) xs)` by
    simp[EVERY_MAP,combinTheory.o_DEF,transform_inst_preserves_terminator] >>
  qexistsl [`xs`,`j`, `FILTER (\i. is_pseudo i.inst_opcode /\
                           phi_single_origin dfg i = NONE) xs`,
            `FILTER (\i. ?r. phi_single_origin dfg i = SOME r) xs`] >>
  simp[EVERY_MEM,MEM_FILTER,transform_block_def,transform_insts_def,
       transform_inst_identity,m2v_phi_sccp_partition_front,m2v_phi_sccp_kept_pseudos,
       APPEND_ASSOC] >>
  conj_tac >- metis_tac[optionTheory.NOT_SOME_NONE] >>
  irule m2v_phi_sccp_regulars >> first_assum ACCEPT_TAC
QED

Theorem m2v_phi_sccp_transfer_fn:
  !f g. sccp_transfer_inst f = sccp_transfer_inst g
Proof
  simp[FUN_EQ_THM,sccp_transfer_inst_def]
QED

Theorem m2v_phi_sccp_run_executable:
  !xs a. (FOLDL (\lat i. sccp_transfer_inst f i lat) a xs).sl_executable = a.sl_executable
Proof
  Induct >> simp[sccp_transfer_executable]
QED

Theorem m2v_phi_sccp_step_frame:
  (i.inst_opcode = PHI \/ ~MEM x i.inst_outputs) ==>
  const_lookup (sccp_transfer_inst f i a).sl_vals x = const_lookup a.sl_vals x
Proof
  strip_tac >> simp[sccp_transfer_phi_identity,const_lookup_def,
                    sccp_transfer_non_output_flookup]
QED

Theorem m2v_phi_sccp_run_frame:
  !xs a.
    (!i. MEM i xs /\ MEM x i.inst_outputs ==> i.inst_opcode = PHI) ==>
    const_lookup (FOLDL (\lat i. sccp_transfer_inst f i lat) a xs).sl_vals x =
    const_lookup a.sl_vals x
Proof
  Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  first_x_assum (qspec_then `sccp_transfer_inst f h a` mp_tac) >>
  impl_tac >- metis_tac[] >>
  disch_then SUBST1_TAC >> irule m2v_phi_sccp_step_frame >> metis_tac[]
QED

Theorem m2v_phi_sccp_run_copy_word:
  !xs a.
    a.sl_executable /\ const_lookup a.sl_vals root = CL_Const c /\
    (!i. MEM i xs ==> ~MEM root i.inst_outputs) /\
    (!i. MEM i xs /\ MEM x i.inst_outputs ==>
      i.inst_opcode = ASSIGN /\ i.inst_outputs = [x] /\ i.inst_operands = [Var root]) /\
    (const_lookup a.sl_vals x = CL_Const c \/ ?i. MEM i xs /\ MEM x i.inst_outputs) ==>
    const_lookup (FOLDL (\lat i. sccp_transfer_inst f i lat) a xs).sl_vals x = CL_Const c
Proof
  Induct >> simp[] >> rpt gen_tac >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  qabbrev_tac `b = sccp_transfer_inst f h a` >>
  `b.sl_executable` by simp[Abbr `b`,sccp_transfer_executable] >>
  `const_lookup b.sl_vals root = CL_Const c` by
    (`~MEM root h.inst_outputs` by metis_tac[] >>
     simp[Abbr `b`,m2v_phi_sccp_step_frame]) >>
  first_x_assum (qspec_then `b` irule) >>
  simp[] >> Cases_on `MEM x h.inst_outputs`
  >- (`h.inst_opcode = ASSIGN /\ h.inst_outputs = [x] /\ h.inst_operands = [Var root]` by
        metis_tac[] >>
      simp[Abbr `b`,m2v_mssa_sccp_written_lookup,is_terminator_def,const_eval_operand_def]) >>
  `const_lookup b.sl_vals x = const_lookup a.sl_vals x` by
    simp[Abbr `b`,m2v_phi_sccp_step_frame] >>
  metis_tac[]
QED

(* Restore one old word at the start of the common ordinary body. The frame condition
   on a root is needed only when the removed PHI actually had a word. *)
Theorem m2v_phi_sccp_prefix_word:
  ssa_form fn /\ MEM bb fn.fn_blocks /\
  (!j. MEM j ps ==> MEM j bb.bb_instructions) /\
  (!j. MEM j cs ==> MEM j bb.bb_instructions /\ ?r. phi_single_origin dfg j = SOME r) /\
  (!j. MEM j ps /\ MEM x j.inst_outputs ==> j.inst_opcode = PHI) /\
  b.sl_executable /\ p = FOLDL (\lat i. sccp_transfer_inst f i lat) b ps /\
  (~(?i. MEM i cs /\ MEM x i.inst_outputs) ==> const_lookup b.sl_vals x = CL_Const c) /\
  (!i root. MEM i cs /\ phi_single_origin dfg i = SOME root /\ MEM x i.inst_outputs ==>
    const_lookup b.sl_vals root = CL_Const c /\
    (!j. MEM j bb.bb_instructions ==> ~MEM root j.inst_outputs)) ==>
  const_lookup
    (FOLDL (\lat i. sccp_transfer_inst f i lat) p
       (MAP (phiTransform$transform_inst dfg) cs)).sl_vals x = CL_Const c
Proof
  strip_tac >>
  Cases_on `?i. MEM i cs /\ MEM x i.inst_outputs`
  >- (gvs[] >>
      `?root. phi_single_origin dfg i = SOME root /\
              const_lookup b.sl_vals root = CL_Const c /\
              (!j. MEM j bb.bb_instructions ==> ~MEM root j.inst_outputs)` by metis_tac[] >>
      irule m2v_phi_sccp_run_copy_word >> simp[m2v_phi_sccp_run_executable] >>
      conj_tac
      >- (qexists `root` >> simp[MEM_MAP,transform_inst_preserves_outputs] >>
          conj_tac
          >- (rpt strip_tac >> gvs[transform_inst_preserves_outputs] >>
              rename1 `MEM j cs` >>
              `j = i` by metis_tac[ssa_form_output_unique] >>
              `i.inst_outputs = [x]` by
                (drule m2v_phi_sccp_origin_shape >> strip_tac >> gvs[]) >>
              gvs[transform_inst_def]) >>
          conj_tac >- metis_tac[transform_inst_preserves_outputs] >>
          `const_lookup (FOLDL (\lat i. sccp_transfer_inst f i lat) b ps).sl_vals root =
            const_lookup b.sl_vals root` by (irule m2v_phi_sccp_run_frame >> metis_tac[]) >>
          simp[]) >>
      disj2_tac >> qexists `phiTransform$transform_inst dfg i` >>
      simp[MEM_MAP,transform_inst_preserves_outputs] >> metis_tac[]) >>
  `const_lookup b.sl_vals x = CL_Const c` by metis_tac[] >>
  `const_lookup p.sl_vals x = const_lookup b.sl_vals x` by
    (qpat_assum `p = _` SUBST1_TAC >> irule m2v_phi_sccp_run_frame >> first_assum ACCEPT_TAC) >>
  `const_lookup (FOLDL (\lat i. sccp_transfer_inst f i lat) p
         (MAP (phiTransform$transform_inst dfg) cs)).sl_vals x = const_lookup p.sl_vals x` by
    (irule m2v_phi_sccp_run_frame >>
     simp[MEM_MAP] >> rpt strip_tac >>
     gvs[transform_inst_preserves_outputs] >> metis_tac[]) >>
  simp[]
QED

Theorem m2v_phi_sccp_filter_front:
  ssa_form fn /\ MEM bb fn.fn_blocks /\
  EVERY (\i. ~is_terminator i.inst_opcode /\ MEM i bb.bb_instructions) xs /\
  (!x p j. MEM p fn.fn_blocks /\ MEM j p.bb_instructions /\
    is_pseudo j.inst_opcode /\ j.inst_opcode <> PHI /\ MEM x j.inst_outputs ==>
    const_lookup a.sl_vals x = CL_Top \/ const_lookup a.sl_vals x = CL_Bottom) /\
  t = FOLDL (\lat i. sccp_transfer_inst fn i lat) a xs /\
  u = FOLDL (\lat i. sccp_transfer_inst fn i lat) a (FILTER (\i. ~is_pseudo i.inst_opcode) xs) ==>
  t.sl_executable = u.sl_executable /\ t.sl_targets = u.sl_targets /\
  (!x c. c <> CL_Top /\ c <> CL_Bottom ==>
    (const_lookup t.sl_vals x = c <=> const_lookup u.sl_vals x = c))
Proof
  strip_tac >>
  qabbrev_tac `P = \x. ?p j. MEM p fn.fn_blocks /\ MEM j p.bb_instructions /\
                        is_pseudo j.inst_opcode /\ j.inst_opcode <> PHI /\ MEM x j.inst_outputs` >>
  `EVERY (\i. ~is_terminator i.inst_opcode /\
       (!x. MEM x i.inst_outputs ==>
          (if i.inst_opcode = PHI then T else is_pseudo i.inst_opcode = P x))) xs` by
    (fs[EVERY_MEM] >> rpt strip_tac >> Cases_on `i.inst_opcode = PHI` >> simp[Abbr `P`] >>
     irule m2v_order_sccp_ssa_body_shape >> metis_tac[]) >>
  qspecl_then [`xs`,`a`,`a`] mp_tac
    (Q.INST [`f` |-> `fn`, `g` |-> `fn`] m2v_order_sccp_filter) >>
  simp[] >> impl_tac >- (simp[Abbr `P`] >> metis_tac[]) >> simp[]
QED

Theorem m2v_phi_sccp_jmp_targets:
  i.inst_opcode = JMP /\ a.sl_executable = b.sl_executable /\ a.sl_targets = b.sl_targets ==>
  (sccp_transfer_inst fn i a).sl_targets = (sccp_transfer_inst fn i b).sl_targets
Proof
  strip_tac >> Cases_on `a.sl_executable` >> Cases_on `b.sl_executable` >>
  gvs[sccp_transfer_inst_def,is_terminator_def]
QED

Theorem m2v_phi_sccp_ordinary_run:
  EVERY (\i. ~is_terminator i.inst_opcode) xs /\
  (j.inst_opcode = JMP \/ j.inst_opcode = JNZ) /\
  a.sl_executable /\ b.sl_executable /\ a.sl_targets = FEMPTY /\ b.sl_targets = FEMPTY /\
  (!x c. const_lookup a.sl_vals x = CL_Const c ==> const_lookup b.sl_vals x = CL_Const c) /\
  t = FOLDL (\lat i. sccp_transfer_inst fn i lat) a (xs ++ [j]) /\
  r = FOLDL (\lat i. sccp_transfer_inst fn i lat) b (xs ++ [j]) ==>
  t.sl_executable /\ r.sl_executable /\
  (!x c. const_lookup t.sl_vals x = CL_Const c ==> const_lookup r.sl_vals x = CL_Const c) /\
  (!w. FDOM t.sl_targets = {w} ==> FDOM r.sl_targets = {w})
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `EVERY (\i. i.inst_opcode <> DJMP) (xs ++ [j])` by
    (fs[EVERY_MEM] >> metis_tac[is_terminator_def]) >>
  conj_tac >- simp[m2v_phi_sccp_run_executable] >>
  conj_tac >- simp[m2v_phi_sccp_run_executable] >>
  conj_tac
  >- (qspecl_then [`fn`,`xs ++ [j]`,`a`,`b`] mp_tac sccp_run_const_refine >> simp[]) >>
  rpt gen_tac >> strip_tac >> Cases_on `j.inst_opcode = JNZ`
  >- (simp[] >> irule trial_sccp_jnz_run_singleton_refine >> simp[] >> qexists `a` >> gvs[]) >>
  `j.inst_opcode = JMP` by metis_tac[] >>
  `t.sl_targets = r.sl_targets` by
    (simp[m2v_order_sccp_run_snoc] >> irule m2v_phi_sccp_jmp_targets >>
     simp[m2v_phi_sccp_run_executable,trial_sccp_nonterm_targets]) >>
  metis_tac[]
QED

Theorem m2v_phi_sccp_filter_run:
  ssa_form fn /\ MEM bb fn.fn_blocks /\ bb.bb_instructions = xs ++ [j] /\
  EVERY (\i. ~is_terminator i.inst_opcode) xs /\ (j.inst_opcode = JMP \/ j.inst_opcode = JNZ) /\
  (!x p i. MEM p fn.fn_blocks /\ MEM i p.bb_instructions /\
    is_pseudo i.inst_opcode /\ i.inst_opcode <> PHI /\ MEM x i.inst_outputs ==>
    const_lookup a.sl_vals x = CL_Top \/ const_lookup a.sl_vals x = CL_Bottom) /\
  t = FOLDL (\lat i. sccp_transfer_inst fn i lat) a bb.bb_instructions /\
  u = FOLDL (\lat i. sccp_transfer_inst fn i lat) a
       (FILTER (\i. ~is_pseudo i.inst_opcode) xs ++ [j]) ==>
  t.sl_targets = u.sl_targets /\
  (!x c. const_lookup t.sl_vals x = CL_Const c <=> const_lookup u.sl_vals x = CL_Const c)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  qabbrev_tac `a0 = FOLDL (\lat i. sccp_transfer_inst fn i lat) a xs` >>
  qabbrev_tac `a1 = FOLDL (\lat i. sccp_transfer_inst fn i lat) a
                    (FILTER (\i. ~is_pseudo i.inst_opcode) xs)` >>
  `a0.sl_executable = a1.sl_executable /\ a0.sl_targets = a1.sl_targets /\
   (!x c. c <> CL_Top /\ c <> CL_Bottom ==>
     (const_lookup a0.sl_vals x = c <=> const_lookup a1.sl_vals x = c))` by
    (irule m2v_phi_sccp_filter_front >> qexistsl [`a`,`bb`,`fn`,`xs`] >>
     fs[Abbr `a0`,Abbr `a1`,EVERY_MEM] >> first_assum ACCEPT_TAC) >>
  `t = sccp_transfer_inst fn j a0 /\ u = sccp_transfer_inst fn j a1` by
    simp[Abbr `a0`,Abbr `a1`,m2v_order_sccp_run_snoc] >>
  qpat_x_assum `t = FOLDL _ _ _` kall_tac >> qpat_x_assum `u = FOLDL _ _ _` kall_tac >>
  mp_tac (Q.INST [`f` |-> `fn`, `g` |-> `fn`, `i` |-> `j`, `a` |-> `a0`, `b` |-> `a1`]
            m2v_order_sccp_last_transfer) >>
  simp[const_val_distinct]
QED

Theorem m2v_phi_sccp_block_refine:
  wf_function fn /\ wf_ssa fn /\ MEM bb fn.fn_blocks /\
  ((LAST bb.bb_instructions).inst_opcode = JMP \/ (LAST bb.bb_instructions).inst_opcode = JNZ) /\
  a.sl_executable /\ b.sl_executable /\ a.sl_targets = FEMPTY /\ b.sl_targets = FEMPTY /\
  (!x p i. MEM p fn.fn_blocks /\ MEM i p.bb_instructions /\
    is_pseudo i.inst_opcode /\ i.inst_opcode <> PHI /\ MEM x i.inst_outputs ==>
    const_lookup a.sl_vals x = CL_Top \/ const_lookup a.sl_vals x = CL_Bottom) /\
  (!x c. const_lookup a.sl_vals x = CL_Const c /\
    ~(?i root. MEM i bb.bb_instructions /\ phi_single_origin (dfg_build_function fn) i = SOME root /\
               MEM x i.inst_outputs) ==> const_lookup b.sl_vals x = CL_Const c) /\
  (!i root x c. MEM i bb.bb_instructions /\ phi_single_origin (dfg_build_function fn) i = SOME root /\
      MEM x i.inst_outputs /\ const_lookup a.sl_vals x = CL_Const c ==>
    const_lookup b.sl_vals root = CL_Const c /\
    (!j. MEM j bb.bb_instructions ==> ~MEM root j.inst_outputs)) /\
  t = FOLDL (\lat i. sccp_transfer_inst fn i lat) a bb.bb_instructions /\
  r = FOLDL (\lat i. sccp_transfer_inst (phiTransform$transform_function fn) i lat) b
       (phiTransform$transform_block (dfg_build_function fn) bb).bb_instructions ==>
  t.sl_executable /\ r.sl_executable /\
  (!x c. const_lookup t.sl_vals x = CL_Const c ==> const_lookup r.sl_vals x = CL_Const c) /\
  (!w. FDOM t.sl_targets = {w} ==> FDOM r.sl_targets = {w})
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `ssa_form fn /\ bb_well_formed bb` by metis_tac[wf_ssa_def,wf_function_def] >>
  qabbrev_tac `dfg = dfg_build_function fn` >>
  mp_tac (Q.INST [`dfg` |-> `dfg`] m2v_phi_sccp_layout) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  rename1 `j = LAST bb.bb_instructions` >>
  qpat_x_assum `j = LAST bb.bb_instructions` (fn th =>
    qpat_x_assum `(LAST bb.bb_instructions).inst_opcode = JMP \/ _`
      (assume_tac o REWRITE_RULE [GSYM th])) >>
  qabbrev_tac `ordinary_front = FILTER (\i. ~is_pseudo i.inst_opcode) xs` >>
  qabbrev_tac `u = FOLDL (\lat i. sccp_transfer_inst fn i lat) a (ordinary_front ++ [j])` >>
  `t.sl_targets = u.sl_targets /\
   (!x c. const_lookup t.sl_vals x = CL_Const c <=> const_lookup u.sl_vals x = CL_Const c)` by
    (irule m2v_phi_sccp_filter_run >> qexistsl [`a`,`bb`,`fn`,`j`,`xs`] >>
     simp[Abbr `u`,Abbr `ordinary_front`] >> metis_tac[]) >>
  qabbrev_tac `copies = MAP (phiTransform$transform_inst dfg) cs` >>
  qabbrev_tac `p = FOLDL (\lat i. sccp_transfer_inst fn i lat) b ps` >>
  qabbrev_tac `q = FOLDL (\lat i. sccp_transfer_inst fn i lat) p copies` >>
  `!x c. const_lookup a.sl_vals x = CL_Const c ==> const_lookup q.sl_vals x = CL_Const c` by
    (rpt strip_tac >> simp[Abbr `q`,Abbr `copies`] >>
     irule m2v_phi_sccp_prefix_word >>
     qexistsl [`b`,`bb`,`fn`,`ps`] >>
     simp[Abbr `p`] >>
     conj_tac
     >- (qx_gen_tac `k` >> strip_tac >> fs[EVERY_MEM] >>
         qpat_x_assum `!x p i. _ ==> const_lookup a.sl_vals x = CL_Top \/ _`
           (qspecl_then [`x`,`bb`,`k`] mp_tac) >>
         metis_tac[const_val_distinct]) >>
     conj_tac
     >- (rpt gen_tac >> strip_tac >>
         qpat_assum `!i root y c. _ ==> const_lookup b.sl_vals root = CL_Const c /\ _`
           (qspecl_then [`i`,`root`,`x`,`c`] mp_tac) >>
         simp[] >> disch_then (ACCEPT_TAC o CONJUNCT2)) >>
     conj_tac
     >- (qx_gen_tac `k` >> strip_tac >>
         qpat_assum `EVERY _ ps` (qspec_then `k` mp_tac o REWRITE_RULE [EVERY_MEM]) >>
         simp[]) >>
     strip_tac >>
     qpat_assum `!x c. _ ==> const_lookup b.sl_vals x = CL_Const c`
       (qspecl_then [`x`,`c`] irule) >> simp[] >> metis_tac[]) >>
  `q.sl_executable /\ q.sl_targets = FEMPTY` by
    (simp[Abbr `q`,Abbr `p`,m2v_phi_sccp_run_executable] >>
     `EVERY (\i. ~is_terminator i.inst_opcode) ps /\
      EVERY (\i. ~is_terminator i.inst_opcode) copies` by
       (fs[Abbr `copies`,EVERY_MEM,EVERY_MAP,combinTheory.o_DEF] >>
        metis_tac[m2v_order_sccp_pseudo_shape,transform_inst_single_origin_not_terminator]) >>
     simp[trial_sccp_nonterm_targets]) >>
  `r = FOLDL (\lat i. sccp_transfer_inst fn i lat) q (ordinary_front ++ [j])` by
    simp[Abbr `dfg`,Abbr `q`,Abbr `p`,Abbr `copies`,Abbr `ordinary_front`,FOLDL_APPEND,
         Q.SPECL [`phiTransform$transform_function fn`,`fn`] m2v_phi_sccp_transfer_fn] >>
  `EVERY (\i. ~is_terminator i.inst_opcode) ordinary_front` by fs[Abbr `ordinary_front`,EVERY_MEM,MEM_FILTER] >>
  `u.sl_executable /\ r.sl_executable /\
   (!x c. const_lookup u.sl_vals x = CL_Const c ==> const_lookup r.sl_vals x = CL_Const c) /\
   (!w. FDOM u.sl_targets = {w} ==> FDOM r.sl_targets = {w})` by
    (irule m2v_phi_sccp_ordinary_run >> qexistsl [`a`,`q`,`fn`,`j`,`ordinary_front`] >>
     simp[Abbr `u`] >> metis_tac[]) >>
  simp[m2v_phi_sccp_run_executable] >> metis_tac[]
QED
