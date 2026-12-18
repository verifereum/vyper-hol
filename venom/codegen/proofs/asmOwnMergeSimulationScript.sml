Theory asmOwnMergeSimulation
Ancestors
  asmSpliceSimulation asmOptMergeJumpdests asmSplice asmSymSem asmSem
  asmOptimizer asmWf asmIR list rich_list

Theorem rename_run_by_steps:
  splice_run_equations p srcStep srcRun /\
  splice_run_equations (MAP (rename_push_label x y) p) dstStep dstRun /\
  INDEX_OF (AsmLabel x) p = SOME i /\
  (!ss inst t. ss.sym_base.as_stack = [] /\ srcStep inst ss = SymOK t ==>
    t.sym_base.as_stack = []) /\
  (!ss ss' inst. rn_rel x y ss ss' ==>
    case srcStep inst ss of
      SymOK t =>
        (?t'. dstStep (rename_push_label x y inst) ss' = SymOK t' /\
              rn_rel x y t t') \/
        (INDEX_OF (AsmLabel x) p = SOME t.sym_base.as_pc /\
         !j. INDEX_OF (AsmLabel y) p = SOME j ==>
           ?t'. dstStep (rename_push_label x y inst) ss' = SymOK t' /\
                rn_rel x y (t with sym_base := t.sym_base with as_pc := j) t')
    | r => res_rel x y r (dstStep (rename_push_label x y inst) ss')) /\
  (!t fuel. t.sym_base.as_pc = i /\ t.sym_base.as_stack = [] /\
            sym_terminal (srcRun fuel t) ==>
            ?j fuel2. INDEX_OF (AsmLabel y) p = SOME j /\ fuel2 < fuel /\
              srcRun fuel t =
              srcRun fuel2 (t with sym_base := t.sym_base with as_pc := j)) ==>
  !fuel ss ss'. rn_rel x y ss ss' /\ sym_terminal (srcRun fuel ss) ==>
    ?fuel'. sym_result_rel (srcRun fuel ss) (dstRun fuel' ss')
Proof
  strip_tac >> completeInduct_on `fuel` >> rpt strip_tac >>
  Cases_on `fuel` >- gvs[sym_terminal_def] >>
  rename1 `sym_terminal (srcRun (SUC remaining) ss)` >>
  `ss.sym_base.as_pc < LENGTH p`
    by (spose_not_then assume_tac >> gvs[sym_terminal_def]) >>
  `ss'.sym_base = ss.sym_base` by fs[rn_rel_def] >>
  `!n. dstRun (SUC n) ss' =
    case dstStep (rename_push_label x y (EL ss.sym_base.as_pc p)) ss' of
      SymOK t' => dstRun n t' | r => r` by simp[EL_MAP] >>
  qpat_x_assum `!ss ss' inst. rn_rel _ _ _ _ ==> _`
    (qspecl_then [`ss`, `ss'`, `EL ss.sym_base.as_pc p`] mp_tac) >>
  qpat_x_assum `sym_terminal _` mp_tac >> simp[] >>
  Cases_on `srcStep (EL ss.sym_base.as_pc p) ss` >>
  simp[res_rel_def, sym_terminal_def] >> rpt (disch_then assume_tac)
  >- (
    rename1 `srcStep _ ss = SymOK t` >>
    `t.sym_base.as_stack = []`
      by (qpat_x_assum `!ss inst t. _` irule >>
          goal_assum (drule_at Any) >> fs[rn_rel_def]) >>
    qpat_x_assum `(?t'. _) \/ _` strip_assume_tac
    >- (qpat_x_assum `!m. m < SUC remaining ==> _`
          (qspec_then `remaining` mp_tac) >>
        simp[] >> disch_then drule_all >> strip_tac >>
        qexists_tac `SUC fuel'` >> simp[]) >>
    gvs[] >>
    qpat_x_assum `!t fuel. _ ==> ?j fuel2. _`
      (qspecl_then [`t`, `remaining`] mp_tac) >>
    simp[] >> strip_tac >>
    qpat_x_assum `!j. _ ==> ?t'. _` drule >> strip_tac >>
    qpat_x_assum `srcRun remaining t = _` (fn th => fs[th]) >>
    qpat_x_assum `!m. m < SUC remaining ==> _` (qspec_then `fuel2` mp_tac) >>
    simp[] >> disch_then drule_all >> strip_tac >>
    qexists_tac `SUC fuel'` >> simp[]) >>
  qpat_x_assum `!n. dstRun (SUC n) ss' = _` (qspec_then `0` assume_tac) >>
  qexists_tac `SUC 0` >> gvs[sym_result_rel_def, sym_obs_def]
QED

Theorem rename_run_after_label[local]:
  splice_run_equations p srcStep srcRun /\
  (!ss. srcStep (AsmLabel x) ss = sym_step p env (AsmLabel x) ss) /\
  t.sym_base.as_pc < LENGTH p /\ EL t.sym_base.as_pc p = AsmLabel x /\
  t.sym_base.as_stack = [] ==>
  !n. srcRun (SUC n) t =
      srcRun n (t with sym_base := t.sym_base with as_pc := t.sym_base.as_pc + 1)
Proof
  strip_tac >> simp[sym_step_label_skip]
QED

Theorem rename_run_skip_jump[local]:
  splice_run_equations p srcStep srcRun /\
  (!ss. srcStep (AsmLabel x) ss = sym_step p env (AsmLabel x) ss) /\
  (!ss. srcStep (AsmPushLabel y) ss = sym_step p env (AsmPushLabel y) ss) /\
  (!ss stk. ss.sym_stack = Lab y 0 :: stk ==>
    srcStep (AsmOp "JUMP") ss = sym_step p env (AsmOp "JUMP") ss) /\
  p = pre ++ AsmLabel x :: AsmPushLabel y :: AsmOp "JUMP" :: more /\
  t.sym_base.as_pc = LENGTH pre /\ t.sym_base.as_stack = [] /\
  sym_terminal (srcRun fuel t) ==>
  ?j fuel2. INDEX_OF (AsmLabel y) p = SOME j /\ fuel2 < fuel /\
    srcRun fuel t = srcRun fuel2 (t with sym_base := t.sym_base with as_pc := j)
Proof
  strip_tac >>
  `LENGTH pre < LENGTH p /\ EL (LENGTH pre) p = AsmLabel x /\
   LENGTH pre + 1 < LENGTH p /\ EL (LENGTH pre + 1) p = AsmPushLabel y /\
   LENGTH pre + 2 < LENGTH p /\ EL (LENGTH pre + 2) p = AsmOp "JUMP"`
    by simp[EL_APPEND_EQN] >>
  qpat_x_assum `p = _` kall_tac >>
  qabbrev_tac `t1 = t with sym_base := t.sym_base with as_pc := LENGTH pre + 1` >>
  qabbrev_tac `t2 = t1 with <|sym_base := asm_next t1.sym_base;
                              sym_stack := Lab y 0 :: t.sym_stack|>` >>
  `!n. srcRun (SUC n) t = srcRun n t1`
    by (mp_tac (Q.INST [`p` |-> `p`, `srcStep` |-> `srcStep`, `x` |-> `x`]
          rename_run_after_label) >> simp[Abbr `t1`]) >>
  `t1.sym_base.as_pc = LENGTH pre + 1 /\ t2.sym_base.as_pc = LENGTH pre + 2 /\
   t2.sym_stack = Lab y 0 :: t.sym_stack`
    by simp[Abbr `t1`, Abbr `t2`, asm_next_def] >>
  `!n. srcRun (SUC n) t1 = srcRun n t2`
    by (simp[sym_step_push_label] >> simp[Abbr `t2`, Abbr `t1`]) >>
  `srcStep (AsmOp "JUMP") t2 =
      case INDEX_OF (AsmLabel y) p of
        NONE => SymBad "jump target"
      | SOME j => SymOK (t with sym_base := t.sym_base with as_pc := j)`
    by (simp[sym_step_def, sym_step_op_def, sym_jump_def, sym_jump_dest_def] >>
        Cases_on `INDEX_OF (AsmLabel y) p` >>
        simp[Abbr `t1`, Abbr `t2`, asm_next_def, sym_state_component_equality,
             asm_state_component_equality]) >>
  Cases_on `fuel` >- gvs[sym_terminal_def] >>
  rename1 `SUC after_label` >> Cases_on `after_label` >- gvs[sym_terminal_def] >>
  rename1 `SUC (SUC after_push)` >>
  Cases_on `after_push` >- gvs[sym_terminal_def] >>
  rename1 `SUC (SUC (SUC after_jump))` >>
  Cases_on `INDEX_OF (AsmLabel y) p` >- gvs[sym_terminal_def] >>
  rename1 `_ = SOME j` >> qexistsl_tac [`j`, `after_jump`] >> simp[]
QED

Theorem rename_skip_by_steps:
  splice_run_equations p srcStep srcRun /\
  (!ss. srcStep (AsmLabel x) ss = sym_step p env (AsmLabel x) ss) /\
  (!ss. srcStep (AsmPushLabel y) ss = sym_step p env (AsmPushLabel y) ss) /\
  (!ss stk. ss.sym_stack = Lab y 0 :: stk ==>
    srcStep (AsmOp "JUMP") ss = sym_step p env (AsmOp "JUMP") ss) /\
  p = pre ++ AsmLabel x :: next :: sfx /\ asm_labels_unique p /\
  (next = AsmLabel y /\ y <> x \/
   next = AsmPushLabel y /\ ?more. sfx = AsmOp "JUMP" :: more) /\
  t.sym_base.as_pc = LENGTH pre /\ t.sym_base.as_stack = [] /\
  sym_terminal (srcRun fuel t) ==>
  ?j fuel2. INDEX_OF (AsmLabel y) p = SOME j /\ fuel2 < fuel /\
    srcRun fuel t = srcRun fuel2 (t with sym_base := t.sym_base with as_pc := j)
Proof
  strip_tac >> qpat_x_assum `p = _` SUBST_ALL_TAC
  >- (
    `~MEM (AsmLabel y) pre`
      by (irule asm_labels_unique_append_not_mem >>
          qexists_tac `AsmLabel x :: AsmLabel y :: sfx` >> fs[]) >>
    `INDEX_OF (AsmLabel y) (pre ++ AsmLabel x :: AsmLabel y :: sfx) =
     SOME (LENGTH pre + 1)`
      by simp[INDEX_OF_APPEND, INDEX_OF_CONS] >>
    Cases_on `fuel` >- gvs[sym_terminal_def] >>
    rename1 `SUC remaining` >>
    qexistsl_tac [`LENGTH pre + 1`, `remaining`] >> simp[] >>
    mp_tac (Q.INST [`p` |-> `pre ++ AsmLabel x :: AsmLabel y :: sfx`,
      `srcStep` |-> `srcStep`, `x` |-> `x`] rename_run_after_label) >>
    simp[EL_APPEND_EQN]) >>
  irule rename_run_skip_jump >> gvs[] >> metis_tac[]
QED

Theorem rename_site_facts:
  p = pre ++ AsmLabel x :: next :: third :: more /\ asm_labels_unique p /\
  (next = AsmLabel y /\ y <> x \/
   next = AsmPushLabel y /\ third = AsmOp "JUMP") ==>
  INDEX_OF (AsmLabel x) p = SOME (LENGTH pre) /\
  (MEM (AsmLabel y) p \/ MEM y (asm_label_refs p))
Proof
  strip_tac >> qpat_x_assum `p = _` SUBST_ALL_TAC >>
  (`~MEM (AsmLabel x) pre`
    by (irule asm_labels_unique_append_not_mem >>
        goal_assum (drule_at Any) >> simp[])) >>
  simp[INDEX_OF_APPEND, INDEX_OF_CONS, asm_label_refs_def,
       MEM_FLAT, MEM_MAP, PULL_EXISTS]
QED
