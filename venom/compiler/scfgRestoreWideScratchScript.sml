(*
 * Scratch statements: the SimplifyCFG part of functionInlinerRestoreDiscipline
 * under hypotheses that both landed ends and the O2 transform carry can give.
 * Every Theorem whose proof is `cheat` is a statement only, not a result.
 *
 * The landed part is to be generalised in place: a text here names the landed
 * lemma it serves, and that lemma stays as it is until the text is proved.
 * Line numbers are functionInlinerRestoreDisciplineScript.sml's.  No constant
 * is defined here; the ML values below are notation.
 *)
Theory scfgRestoreWideScratch
Ancestors
  functionInlinerRestoreDiscipline functionInlinerRestoreContract
  extendRestoreGeometry loweringCallBudgetHistory loweringBudgetDallocaWindows pointerConfinedDefs
  simplifyCfgMergeExec simplifyCfgShapeCore simplifyCfgStaticInterface
  simplifyCfgDefs simplifyCfgReachuses simplifyCfgBypassClosure simplifyCfgPhiProps
  simplifyCfgMergePaths simplifyCfgStruct o2ScfgDjumpPhiFixups
  simplifyCfgShape simplifyCfgReferences simplifyCfgLabelProps
  simplifyCfgMergeClosure simplifyCfgBypassPrecondition simplifyCfgBypassShape simplifyCfgPhiRepair
  firstRepeatTargetScope o2WalkSimplifyCfgShape simplifyCfgWfssa venomFnInstsProofs
  makeSsaOrder simplifyCfgFixupStatic simplifyCfgPhiBlockSemantics
  makeSsaRestoreCarryScratch o2RestoreInterfaceScratch venomExecProofs runtimePeakMemoryCode
  o2UnitShapeDefs unitShapeDefs stackPlanTypes cfgTransform cfgWf
  venomInst venomState venomWf arithmetic list rich_list pred_set relation

fun nb tm = rhs (concl (QCONV (REDEPTH_CONV BETA_CONV) tm));

(* ===== The hypothesis package ===== *)

(* Target equality comes from inl_restore_scfg_block_shape at O1 and
   o2_label_positions_ok_full_targets at O2. *)
val edge_fact = ``\fn. EVERY (\bb. bb_well_formed bb /\
  extend_window_targets (LAST bb.bb_instructions) =
  get_successors (LAST bb.bb_instructions)) fn.fn_blocks``;

(* What the step lemmas read of scfg_normalized. *)
val facts = nb ``\fn.
  wf_function fn /\ fn_inst_wf fn /\ first_block_no_preds fn /\
  all_reachable fn /\ fn_phi_labels_preds fn /\ scfg_jnz_condition_ok fn /\
  ^edge_fact fn``;

(* scfg_bypass_hyp and scfg_chain_hyp with the package, at the input and at
   the output, in place of scfg_normalized. *)
val bypass_hyp = nb ``\fn a b out.
  ^facts fn /\ ^facts out /\
  lookup_block a.bb_label fn.fn_blocks = SOME a /\
  lookup_block b.bb_label fn.fn_blocks = SOME b /\
  can_bypass_jump fn a b /\
  ?target t lm lm'. bb_succs b = [target] /\
    lookup_block target fn.fn_blocks = SOME t /\
    phi_values_agree a.bb_label b.bb_label t.bb_instructions /\
    do_merge_jump fn a b lm = SOME (out,lm')``;

val chain_hyp = nb ``\fn a b.
  ^facts fn /\ ^facts (scfg_chain fn a b) /\
  lookup_block a.bb_label fn.fn_blocks = SOME a /\
  lookup_block b.bb_label fn.fn_blocks = SOME b /\ can_merge_blocks fn a b``;

(* An invariant Inv of the collapse, closed under its two edits.  Inv is a
   variable: scfg_normalized at the landed ends, o2_collapse_inv e at O2. *)
val collapse_closed = ``\Inv:ir_function -> bool.
  (!f a b. Inv f /\
     lookup_block a.bb_label f.fn_blocks = SOME a /\
     lookup_block b.bb_label f.fn_blocks = SOME b /\ can_merge_blocks f a b ==>
     Inv (scfg_chain f a b)) /\
  (!f a b target lm g lm'. Inv f /\
     lookup_block a.bb_label f.fn_blocks = SOME a /\
     lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
     lookup_block (HD (bb_succs b)) f.fn_blocks = SOME target /\
     phi_values_agree a.bb_label b.bb_label target.bb_instructions /\
     do_merge_jump f a b lm = SOME (g,lm') ==> Inv g)``;

(* Pre holds before a round, Inv after its first cleanup. *)
val round_supply = nb ``\Pre Inv.
  ^collapse_closed Inv /\ (!f. Inv f ==> Pre f /\ ^facts f) /\
  (!f. Pre f ==> wf_function f /\ ^edge_fact f /\
     Inv (fix_all_phis (remove_unreachable_blocks f)))``;

(* A PHI emptied by the cleanup becomes a NOP and loses its write.  The row
   gives this at each position: ssa_weak at 6, 12 and 22, no PHI at 0. *)
val phi_supply = ``\fn. ssa_form fn \/ EVERY no_phis fn.fn_blocks``;

(* ===== The window ===== *)

(* One window for both ends, read off inl_restore_window_cfg (:625).  With
   phis = F it is the landed window; with phis = T a PHI inside may stay if it
   reads no name derived from the window's pointer. *)
val window = nb ``\phis fn opening a mids closing r v.
  MEM opening fn.fn_blocks /\ MEM closing fn.fn_blocks /\
  EVERY (\b. MEM b fn.fn_blocks) mids /\
  a < LENGTH opening.bb_instructions /\ r < LENGTH closing.bb_instructions /\
  (EL a opening.bb_instructions).inst_opcode = DALLOCA /\
  (EL a opening.bb_instructions).inst_outputs = [v] /\
  (EL r closing.bb_instructions).inst_opcode = SETFMP /\
  (EL r closing.bb_instructions).inst_operands = [Var v] /\
  EVERY (\i. ~MEM v i.inst_outputs /\
      ~MEM i.inst_opcode
        [DALLOCA; CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2;
         INVOKE; RET; DRET; RETFMP; SETFMP; GETFMP; MEMTOP] /\
      (i.inst_opcode = PHI ==>
       phis /\ !w. w IN pointer_derived_vars fn {v} ==>
                   ~MEM (Var w) i.inst_operands))
    (inl_restore_interior opening a mids closing r) /\
  (if opening = closing then mids = [] /\ a < r
   else inl_restore_cfg_region fn.fn_blocks opening mids closing)``;

val discipline = nb ``\phis fn.
  !closing r. MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
      (EL r closing.bb_instructions).inst_opcode = SETFMP ==>
    ?opening a mids v.
      ^window phis fn opening a mids closing r v /\
      inl_restore_confined fn opening a mids closing r /\
      inl_restore_redefined_before_use fn closing r (pointer_derived_vars fn {v})``;

(* The O2 templates, copied from o2RunStagesScratch. *)
val phi_region = ``\(b0:basic_block) a mids bk r b j.
  if b0 = bk then b = b0 /\ a < j /\ j <= r
  else (b = b0 /\ a < j) \/ MEM b mids \/ (b = bk /\ j <= r)``;

val phi_clean = ``\fn v (i:instruction).
  ~MEM v i.inst_outputs /\
  ~MEM i.inst_opcode
    [DALLOCA; CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2;
     INVOKE; RET; DRET; RETFMP; SETFMP; GETFMP; MEMTOP] /\
  (i.inst_opcode = PHI ==>
   !w. w IN pointer_derived_vars fn {v} ==> ~MEM (Var w) i.inst_operands)``;

val phi_window = nb ``\fn b0 a mids bk r v.
  MEM b0 fn.fn_blocks /\ MEM bk fn.fn_blocks /\ EVERY (\b. MEM b fn.fn_blocks) mids /\
  a < LENGTH b0.bb_instructions /\ r < LENGTH bk.bb_instructions /\
  (EL a b0.bb_instructions).inst_opcode = DALLOCA /\
  (EL a b0.bb_instructions).inst_outputs = [v] /\
  (EL r bk.bb_instructions).inst_opcode = SETFMP /\
  (EL r bk.bb_instructions).inst_operands = [Var v] /\
  ~MEM bk mids /\ ~MEM b0 mids /\
  (b0 = bk ==> a < r) /\
  (!b j. j < LENGTH b.bb_instructions /\
     ^phi_region b0 a mids bk r b j /\ ~(b = bk /\ j = r) ==>
     ^phi_clean fn v (EL j b.bb_instructions)) /\
  (!b j. j < LENGTH b.bb_instructions /\
     ^phi_region b0 a mids bk r b j /\ (b0 = bk \/ b = bk) ==>
     ~MEM (EL j b.bb_instructions).inst_opcode [JMP; JNZ; DJMP]) /\
  (b0 <> bk ==>
    ~MEM (HD fn.fn_blocks) (bk::mids) /\
    !b j lbl. MEM b fn.fn_blocks /\ j < LENGTH b.bb_instructions /\
      MEM (EL j b.bb_instructions).inst_opcode [JMP; JNZ; DJMP] /\
      MEM lbl (extend_window_targets (EL j b.bb_instructions)) ==>
      (lbl IN (bk.bb_label INSERT set (MAP (\b. b.bb_label) mids)) <=>
       ^phi_region b0 a mids bk r b j))``;

val o2_restore_discipline = nb ``\fn.
  !closing r. MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
      (EL r closing.bb_instructions).inst_opcode = SETFMP ==>
    ?opening a mids v.
      ^phi_window fn opening a mids closing r v /\
      inl_restore_confined fn opening a mids closing r /\
      inl_restore_redefined_before_use fn closing r (pointer_derived_vars fn {v})``;

(* The O2 template is the instance phis = T.  In the one-block case the
   template leaves mids free; the interior does not read it
   (restore_interior_as_positions with inl_restore_inside_by_label). *)
Theorem scfg_wide_discipline_o2:
  ^(nb ``
  wf_function fn /\ ^edge_fact fn ==>
  (^o2_restore_discipline fn <=> ^discipline T fn)``)
Proof
  strip_tac >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  `!b. MEM b fn.fn_blocks ==> bb_well_formed b /\
       extend_window_targets (LAST b.bb_instructions) = get_successors (LAST b.bb_instructions)` by
    (qpat_assum `EVERY _ fn.fn_blocks` (ACCEPT_TAC o SIMP_RULE (srw_ss()) [EVERY_MEM])) >>
  `!b c. MEM b fn.fn_blocks /\ MEM c fn.fn_blocks ==>
        (b.bb_label = c.bb_label <=> b = c)` by metis_tac[same_label_same_block] >>
  `!op. MEM op [JMP; JNZ; DJMP] ==> is_terminator op` by
    (simp[NoAsms, DISJ_IMP_THM, FORALL_AND_THM, is_terminator_def]) >>
  `!b j. MEM b fn.fn_blocks /\ j < LENGTH b.bb_instructions /\
         is_terminator (EL j b.bb_instructions).inst_opcode ==>
         j = PRE (LENGTH b.bb_instructions)` by
    (rpt strip_tac >> `bb_well_formed b` by metis_tac[] >>
     qpat_assum `bb_well_formed b` (qspec_then `j:num` mp_tac o
       CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o REWRITE_RULE [bb_well_formed_def]) >>
     ASM_REWRITE_TAC[]) >>
  `!opening closing mids b a r k. MEM opening fn.fn_blocks /\ MEM closing fn.fn_blocks /\
       EVERY (\d. MEM d fn.fn_blocks) mids /\ MEM b fn.fn_blocks /\ k < LENGTH b.bb_instructions ==>
       (MEM (EL k b.bb_instructions) (inl_restore_interior opening a mids closing r) <=>
        if opening = closing then b = opening /\ a < k /\ k < r
        else b = opening /\ a < k \/ MEM b mids \/ b = closing /\ k < r)` by
    (rpt gen_tac >> strip_tac >>
     mp_tac (Q.INST [`fn` |-> `fn:ir_function`, `bb` |-> `b:basic_block`,
       `opening` |-> `opening:basic_block`, `closing` |-> `closing:basic_block`,
       `a` |-> `a:num`, `r` |-> `r:num`, `mids` |-> `mids:basic_block list`,
       `k` |-> `k:num`] restore_interior_position) >>
     ASM_REWRITE_TAC[] >> disch_then SUBST1_TAC >>
     mp_tac (Q.INST [`fn` |-> `fn:ir_function`, `bb` |-> `b:basic_block`,
       `opening` |-> `opening:basic_block`, `closing` |-> `closing:basic_block`,
       `j` |-> `a:num`, `r` |-> `r:num`, `mids` |-> `mids:basic_block list`,
       `k` |-> `k:num`] inl_restore_inside_by_label) >>
     ASM_REWRITE_TAC[] >> disch_then SUBST1_TAC >>
     fs[MEM_MAP, EVERY_MEM] >> metis_tac[]) >>
  `!b k. MEM b fn.fn_blocks /\ k < LENGTH b.bb_instructions /\
         ~is_terminator (EL k b.bb_instructions).inst_opcode ==>
         k < PRE (LENGTH b.bb_instructions)` by
    (rpt strip_tac >> `bb_well_formed b` by metis_tac[] >>
     fs[bb_well_formed_def] >>
     `LAST b.bb_instructions = EL (PRE (LENGTH b.bb_instructions)) b.bb_instructions` by
       metis_tac[LAST_EL] >>
     metis_tac[DECIDE “k < n:num /\ k <> PRE n ==> k < PRE n”]) >>
  reverse eq_tac
  >- (disch_then (fn supply => rpt gen_tac >> strip_tac >>
        mp_tac (Q.SPECL [`closing:basic_block`, `r:num`] supply)) >>
      impl_tac >- ASM_REWRITE_TAC[] >>
      disch_then (Q.X_CHOOSE_THEN `opening` (Q.X_CHOOSE_THEN `a`
        (Q.X_CHOOSE_THEN `mids` (Q.X_CHOOSE_THEN `v` strip_assume_tac)))) >>
      `opening = closing ==> mids = [] /\ a < r` by
        (strip_tac >> fs[]) >>
      `opening = closing ==> a < r` by metis_tac[] >>
      `opening <> closing ==>
       opening.bb_label NOTIN (closing.bb_label INSERT set (MAP (\b. b.bb_label) mids)) /\
       (HD fn.fn_blocks).bb_label NOTIN (closing.bb_label INSERT set (MAP (\b. b.bb_label) mids)) /\
       !b d. fn_cfg_edge fn b d ==>
         (d IN (closing.bb_label INSERT set (MAP (\b. b.bb_label) mids)) <=>
          b = opening.bb_label \/ b IN set (MAP (\b. b.bb_label) mids))` by
        (strip_tac >>
         `inl_restore_cfg_region fn.fn_blocks opening mids closing` by fs[] >>
         metis_tac[inl_restore_cfg_region_by_label]) >>
      `~MEM closing mids` by
        (Cases_on `opening = closing` >- fs[] >>
         strip_tac >>
         `MEM (EL r closing.bb_instructions) (inl_restore_interior opening a mids closing r)` by
           metis_tac[] >>
         qpat_assum `EVERY _ (inl_restore_interior _ _ _ _ _)`
           (qspec_then `EL r closing.bb_instructions` mp_tac o REWRITE_RULE [EVERY_MEM]) >>
         asm_simp_tac (srw_ss()) []) >>
      `~MEM opening mids` by (Cases_on `opening = closing` >> fs[MEM_MAP] >> metis_tac[]) >>
      `a < PRE (LENGTH opening.bb_instructions) /\ r < PRE (LENGTH closing.bb_instructions)` by
        metis_tac[REWRITE_CONV [is_terminator_def] “is_terminator DALLOCA”,
                  REWRITE_CONV [is_terminator_def] “is_terminator SETFMP”] >>
      qexistsl_tac [`opening`, `a:num`, `mids:basic_block list`, `v:string`] >>
      ASM_REWRITE_TAC[] >> rpt conj_tac
      >- (rpt gen_tac >> strip_tac >>
          `MEM b fn.fn_blocks` by (fs[EVERY_MEM] >> metis_tac[]) >>
          `MEM (EL j b.bb_instructions) (inl_restore_interior opening a mids closing r)` by
            (Cases_on `opening = closing` >> fs[] >>
             metis_tac[DECIDE “j <= r:num /\ j <> r ==> j < r”]) >>
          qpat_assum `EVERY _ (inl_restore_interior _ _ _ _ _)`
            (qspecl_then [`EL j b.bb_instructions`] mp_tac o REWRITE_RULE [EVERY_MEM]) >>
          ASM_REWRITE_TAC[] >> simp[])
      >- (rpt gen_tac >> strip_tac >>
          `b = closing /\ j <= r` by (Cases_on `opening = closing` >> gvs[]) >>
          CCONTR_TAC >>
          `is_terminator (EL j b.bb_instructions).inst_opcode` by metis_tac[] >>
          `j = PRE (LENGTH closing.bb_instructions)` by metis_tac[] >>
          metis_tac[DECIDE “r < j:num ==> ~(j <= r)”]) >>
      strip_tac >> conj_tac >- (fs[MEM_MAP] >> metis_tac[]) >>
      rpt gen_tac >> strip_tac >>
      `bb_well_formed b` by metis_tac[] >>
      `is_terminator (EL j b.bb_instructions).inst_opcode` by
        metis_tac[] >>
      `j = PRE (LENGTH b.bb_instructions) /\
       EL j b.bb_instructions = LAST b.bb_instructions` by
        metis_tac[bb_well_formed_def, bb_well_formed_terminator_last, EL_MEM] >>
      `fn_cfg_edge fn b.bb_label lbl` by
        (irule (iffRL fn_cfg_edge_def) >> qexists_tac `b` >>
         `b.bb_instructions <> []` by fs[bb_well_formed_def] >>
         Cases_on `b.bb_instructions` >>
         fs[bb_succs_def, MEM_REVERSE, MEM_nub] >> metis_tac[]) >>
      `(lbl IN (closing.bb_label INSERT set (MAP (\b. b.bb_label) mids)) <=>
         b.bb_label = opening.bb_label \/ b.bb_label IN set (MAP (\b. b.bb_label) mids))` by metis_tac[] >>
      fs[MEM_MAP, EVERY_MEM] >>
      metis_tac[DECIDE “r < j:num ==> ~(j <= r)”]) >>
  disch_then (fn supply => rpt gen_tac >> strip_tac >>
    mp_tac (Q.SPECL [`closing:basic_block`, `r:num`] supply)) >>
  impl_tac >- ASM_REWRITE_TAC[] >>
  disch_then (Q.X_CHOOSE_THEN `opening` (Q.X_CHOOSE_THEN `a`
    (Q.X_CHOOSE_THEN `mids` (Q.X_CHOOSE_THEN `v` strip_assume_tac)))) >>
  qabbrev_tac `middle = if opening = closing then [] else mids` >>
  `EVERY (\b. MEM b fn.fn_blocks) middle` by
    (Cases_on `opening = closing` >> simp[Abbr `middle`]) >>
  `inl_restore_confined fn opening a middle closing r` by
    (Cases_on `opening = closing` >> gvs[Abbr `middle`] >>
     qpat_assum `inl_restore_confined fn closing a mids closing r`
       (mp_tac o REWRITE_RULE [inl_restore_confined_at_positions]) >>
     disch_then (Q.X_CHOOSE_THEN `root` strip_assume_tac) >>
     REWRITE_TAC[inl_restore_confined_at_positions] >>
     qexists_tac `root:string` >> ASM_REWRITE_TAC[] >>
     rpt gen_tac >> strip_tac >>
     qpat_assum `!b k w. MEM b fn.fn_blocks /\ _ ==> _` (qspecl_then [`b`, `k:num`, `w:string`] mp_tac) >>
     ASM_REWRITE_TAC[] >>
     qpat_assum `!oa oc ms b a r k. _ ==> _` (fn positions =>
       mp_tac (Q.SPECL [`closing:basic_block`, `closing:basic_block`, `mids:basic_block list`,
                        `b:basic_block`, `a:num`, `r:num`, `k:num`] positions) >>
       mp_tac (Q.SPECL [`closing:basic_block`, `closing:basic_block`, `[]:basic_block list`,
                        `b:basic_block`, `a:num`, `r:num`, `k:num`] positions)) >>
     asm_simp_tac (srw_ss()) [] >> metis_tac[]) >>
  qexistsl_tac [`opening`, `a:num`, `middle:basic_block list`, `v:string`] >>
  ASM_REWRITE_TAC[] >> conj_tac >-
    (REWRITE_TAC[EVERY_MEM] >> gen_tac >> strip_tac >>
     qpat_assum `MEM i (inl_restore_interior _ _ _ _ _)`
       (strip_assume_tac o REWRITE_RULE [restore_interior_as_positions]) >>
     rename1 `inl_restore_inside opening a middle closing r b k` >>
     `!d. MEM d middle ==> MEM d fn.fn_blocks` by fs[EVERY_MEM] >>
     `MEM b fn.fn_blocks` by
       (CCONTR_TAC >>
        `b <> opening /\ b <> closing /\ ~MEM b middle` by metis_tac[] >>
        `?lbl:string. lbl NOTIN set (fn_labels fn)` by
          (mp_tac (ISPECL [“UNIV:string set”, “set (fn_labels (fn:ir_function))”] IN_INFINITE_NOT_FINITE) >>
           simp[stringTheory.INFINITE_STR_UNIV]) >>
        qabbrev_tac `fresh = b with bb_label := lbl` >>
        `fresh.bb_label = lbl /\ ~MEM fresh fn.fn_blocks` by
          (simp[Abbr `fresh`] >> fs[fn_labels_def, MEM_MAP] >> metis_tac[]) >>
        `inl_restore_inside opening a middle closing r fresh k` by
          (mp_tac (Q.INST [`oa` |-> `opening:basic_block`, `ta` |-> `opening:basic_block`,
             `oc` |-> `closing:basic_block`, `tc` |-> `closing:basic_block`,
             `om` |-> `middle:basic_block list`, `tm` |-> `middle:basic_block list`,
             `ob` |-> `b:basic_block`, `tb` |-> `fresh:basic_block`,
             `a'` |-> `a:num`, `r'` |-> `r:num`, `i` |-> `k:num`, `j` |-> `k:num`]
             (INST_TYPE [alpha |-> “:basic_block”, beta |-> “:basic_block”] restore_inside_at_rank)) >>
           ASM_REWRITE_TAC[] >> metis_tac[]) >>
        mp_tac (Q.INST [`fn` |-> `fn with fn_blocks := fresh::fn.fn_blocks`,
          `bb` |-> `fresh:basic_block`, `mids` |-> `middle:basic_block list`, `j` |-> `a:num`]
          inl_restore_inside_by_label) >>
        fs[fn_labels_def, EVERY_MEM, MEM_MAP] >> metis_tac[]) >>
     `if opening = closing then b = opening /\ a < k /\ k < r
      else b = opening /\ a < k \/ MEM b middle \/ b = closing /\ k < r` by
       (qpat_assum `!oa oc ms b a r k. _ ==> _`
          (qspecl_then [`opening`, `closing`, `middle`, `b`, `a`, `r`, `k`] mp_tac) >>
        impl_tac >- ASM_REWRITE_TAC[] >> metis_tac[]) >>
     Cases_on `opening = closing` >> fs[Abbr `middle`] >>
     metis_tac[DECIDE “k < r:num ==> k <= r /\ k <> r”]) >>
    Cases_on `opening = closing` >- fs[Abbr `middle`] >>
     simp[Abbr `middle`] >>
     mp_tac (Q.INST [`fn` |-> `fn:ir_function`, `mids` |-> `mids:basic_block list`]
       inl_restore_cfg_region_by_label) >>
     ASM_REWRITE_TAC[] >> disch_then SUBST1_TAC >>
     `MEM (HD fn.fn_blocks) fn.fn_blocks` by
       (Cases_on `fn.fn_blocks` >> fs[wf_function_def, fn_has_entry_def]) >>
     `!b. MEM b mids ==> MEM b fn.fn_blocks` by fs[EVERY_MEM] >>
     `~MEM (HD fn.fn_blocks) (closing::mids)` by metis_tac[] >>
     conj_tac >- (simp[MEM_MAP] >> metis_tac[]) >>
     conj_tac >- (fs[MEM_MAP] >> metis_tac[]) >>
     rpt gen_tac >> simp[fn_cfg_edge_def, PULL_EXISTS] >> rpt strip_tac >>
     rename1 `MEM lbl (bb_succs bb)` >>
     `bb_well_formed bb /\ MEM lbl (extend_window_targets (LAST bb.bb_instructions))` by
       (`bb_well_formed bb` by metis_tac[] >>
        `bb.bb_instructions <> []` by fs[bb_well_formed_def] >>
        Cases_on `bb.bb_instructions` >>
        fs[bb_succs_def, MEM_REVERSE, MEM_nub] >> metis_tac[]) >>
     qabbrev_tac `k = PRE (LENGTH bb.bb_instructions)` >>
     `k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = LAST bb.bb_instructions` by
       (Cases_on `bb.bb_instructions` >> fs[bb_well_formed_def, Abbr `k`, LAST_EL]) >>
     `MEM (EL k bb.bb_instructions).inst_opcode [JMP; JNZ; DJMP]` by
       metis_tac[peak_window_targets_branch_free, MEM] >>
     `a < PRE (LENGTH opening.bb_instructions) /\ r < PRE (LENGTH closing.bb_instructions)` by
       metis_tac[REWRITE_CONV [is_terminator_def] “is_terminator DALLOCA”,
                 REWRITE_CONV [is_terminator_def] “is_terminator SETFMP”] >>
     qpat_assum `opening <> closing ==> _ /\ (!b j lbl. _)`
       (fn targets => qpat_assum `opening <> closing` (mp_tac o CONJUNCT2 o MATCH_MP targets)) >>
     disch_then (qspecl_then [`bb:basic_block`, `k:num`, `lbl:string`] mp_tac) >>
     fs[MEM_MAP, Abbr `k`] >> metis_tac[DECIDE “r < k:num ==> ~(k <= r)”]
QED

(* ===== The PHI fix-up ===== *)

(* The three outcomes: fewer operands, ASSIGN of one, NOP.  Only the NOP drops
   the outputs, and none reads a new name. *)
Theorem scfg_wide_fix_phi_outcomes:
  i.inst_opcode = PHI /\ j = fix_phi_inst ps i ==>
  (j.inst_opcode = PHI /\ j.inst_outputs = i.inst_outputs \/
   j.inst_opcode = ASSIGN /\ j.inst_outputs = i.inst_outputs /\
     (?l op. filter_phi_ops ps i.inst_operands = [l;op] /\
             j.inst_operands = [op]) \/
   j.inst_opcode = NOP /\ j.inst_outputs = [] /\ j.inst_operands = []) /\
  !w. MEM (Var w) j.inst_operands ==> MEM (Var w) i.inst_operands
Proof
  strip_tac >> gvs[] >> conj_tac
  >- (simp[fix_phi_inst_def] >>
      Cases_on `filter_phi_ops ps i.inst_operands` >> simp[] >>
      rename1 `filter_phi_ops _ _ = l::rest` >>
      Cases_on `rest` >> simp[] >>
      rename1 `filter_phi_ops _ _ = l::x::rest` >>
      Cases_on `rest` >> simp[]) >>
  metis_tac[fix_phi_inst_var_subset]
QED

(* The fix-up of one block, position by position: PHIs may trade places among
   themselves, every other instruction stays where it is. *)
Theorem fix_phis_in_block_origin:
  bb_well_formed bb ==>
  LENGTH (fix_phis_in_block ps bb).bb_instructions =
    LENGTH bb.bb_instructions /\
  (!k. k < LENGTH bb.bb_instructions ==>
     ?k'. k' < LENGTH bb.bb_instructions /\
       (k' = k \/
        (EL k bb.bb_instructions).inst_opcode = PHI /\
        (EL k' bb.bb_instructions).inst_opcode = PHI) /\
       EL k (fix_phis_in_block ps bb).bb_instructions =
         fix_phi_inst ps (EL k' bb.bb_instructions)) /\
  (!k'. k' < LENGTH bb.bb_instructions ==>
     ?k. k < LENGTH bb.bb_instructions /\
       (k' = k \/
        (EL k bb.bb_instructions).inst_opcode = PHI /\
        (EL k' bb.bb_instructions).inst_opcode = PHI) /\
       EL k (fix_phis_in_block ps bb).bb_instructions =
         fix_phi_inst ps (EL k' bb.bb_instructions))
Proof
  strip_tac >> drule make_ssa_order_block_phi_split >>
  disch_then (qx_choose_then `phis` (qx_choose_then `tail` strip_assume_tac)) >>
  qabbrev_tac `pre = MAP (fix_phi_inst ps) (FILTER (\i. (fix_phi_inst ps i).inst_opcode = PHI) phis) ++
    MAP (fix_phi_inst ps) (FILTER (\i. (fix_phi_inst ps i).inst_opcode <> PHI) phis)` >>
  `(fix_phis_in_block ps bb).bb_instructions = pre ++ tail` by
    (simp[Abbr`pre`, APPEND_ASSOC] >> irule scfg_fix_phis_partition_instructions >> metis_tac[]) >>
  `LENGTH (fix_phis_in_block ps bb).bb_instructions = LENGTH bb.bb_instructions` by
    (irule scfg_fix_phis_length >> qexistsl_tac [`phis`,`tail`] >> ASM_REWRITE_TAC[]) >>
  `LENGTH pre = LENGTH phis` by
    (qpat_x_assum `LENGTH (fix_phis_in_block _ _).bb_instructions = _` mp_tac >> simp[]) >>
  `!x. MEM x pre <=> ?n. n < LENGTH phis /\ x = fix_phi_inst ps (EL n phis)` by
    (simp[Abbr`pre`, MEM_APPEND, MEM_MAP, MEM_FILTER, MEM_EL] >> metis_tac[]) >>
  `!n. n < LENGTH phis ==> (EL n phis).inst_opcode = PHI` by fs[EVERY_EL] >>
  `!n. n < LENGTH bb.bb_instructions /\ LENGTH phis <= n ==>
     EL n (fix_phis_in_block ps bb).bb_instructions = fix_phi_inst ps (EL n bb.bb_instructions)` by
    (rpt strip_tac >>
     qpat_x_assum `LENGTH phis <= n` (qx_choose_then `k` SUBST_ALL_TAC o REWRITE_RULE [LESS_EQ_EXISTS]) >>
     qpat_assum `EVERY _ tail` (mp_tac o Q.SPEC `k:num` o REWRITE_RULE [EVERY_EL]) >>
     qpat_x_assum `_ + _ < LENGTH bb.bb_instructions` mp_tac >>
     simp[EL_APPEND_EQN, fix_phi_inst_def, AC ADD_ASSOC ADD_COMM]) >>
  conj_tac >- ASM_REWRITE_TAC[] >>
  conj_tac >> qx_gen_tac `n` >> strip_tac >> Cases_on `n < LENGTH phis`
  >- (`MEM (EL n pre) pre` by simp[EL_MEM] >>
      qpat_assum `!x. MEM x pre <=> _` (mp_tac o Q.SPEC `EL n pre`) >>
      ASM_REWRITE_TAC[] >> disch_then (qx_choose_then `m` strip_assume_tac) >>
      qexists_tac `m` >> fs[EL_APPEND_EQN])
  >- (qexists_tac `n` >> fs[NOT_LESS])
  >- (`MEM (fix_phi_inst ps (EL n phis)) pre` by
        (qpat_assum `!x. MEM x pre <=> _` (fn th => REWRITE_TAC[th]) >>
         qexists_tac `n` >> ASM_REWRITE_TAC[]) >>
      qpat_assum `MEM _ pre` (qx_choose_then `m` strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
      qexists_tac `m` >> fs[EL_APPEND_EQN]) >>
  qexists_tac `n` >> fs[NOT_LESS]
QED

(* Serves inl_restore_fix_interior (:5871), without its "no PHI inside". *)
Theorem scfg_wide_fix_interior:
  wf_function fn /\ MEM opening fn.fn_blocks /\ MEM closing fn.fn_blocks /\
  EVERY (\bb. MEM bb fn.fn_blocks) mids /\
  j < LENGTH opening.bb_instructions /\ r < LENGTH closing.bb_instructions /\
  (EL j opening.bb_instructions).inst_opcode <> PHI /\
  (EL r closing.bb_instructions).inst_opcode <> PHI ==>
  (MEM i (inl_restore_interior (inl_restore_fix_block fn opening) j
     (MAP (inl_restore_fix_block fn) mids) (inl_restore_fix_block fn closing) r) <=>
   ?bb k. MEM bb fn.fn_blocks /\ k < LENGTH bb.bb_instructions /\
     inl_restore_inside opening j mids closing r bb k /\
     i = fix_phi_inst (pred_labels fn bb.bb_label) (EL k bb.bb_instructions))
Proof
  strip_tac >> qabbrev_tac `repair = inl_restore_fix_block fn` >>
  `!bb. MEM bb fn.fn_blocks ==> bb_well_formed bb` by fs[wf_function_def] >>
  `!bb. (repair bb).bb_label = bb.bb_label` by
    simp[Abbr`repair`, inl_restore_fix_block_def, simplifyCfgLabelPropsTheory.bb_label_fix_phis_in_block] >>
  `!b c. MEM b fn.fn_blocks /\ MEM c fn.fn_blocks ==> (repair b = repair c <=> b = c)` by
    (rpt strip_tac >> eq_tac >> strip_tac >> simp[] >>
     `b.bb_label = c.bb_label` by metis_tac[] >>
     metis_tac[same_label_same_block, wf_function_def]) >>
  `!bb k. MEM bb fn.fn_blocks ==>
      (inl_restore_inside opening j mids closing r bb k <=>
       inl_restore_inside (repair opening) j (MAP repair mids) (repair closing) r (repair bb) k)` by
    (rpt strip_tac >>
     `MEM (repair bb) (MAP repair mids) <=> MEM bb mids` by
       (simp[MEM_MAP] >> fs[EVERY_MEM] >> metis_tac[]) >>
     irule restore_inside_at_rank >> simp[]) >>
  `!bb p q. MEM bb fn.fn_blocks /\ p < LENGTH bb.bb_instructions /\
       (EL p bb.bb_instructions).inst_opcode = PHI /\
       (EL q bb.bb_instructions).inst_opcode <> PHI ==> p < q` by
    (rpt strip_tac >> CCONTR_TAC >>
     `q < p` by (Cases_on `q = p` >> fs[] >> decide_tac) >>
     `bb_well_formed bb` by simp[] >>
     qpat_assum `bb_well_formed bb` (mp_tac o REWRITE_RULE [bb_well_formed_def]) >>
     metis_tac[]) >>
  `!bb p q. MEM bb fn.fn_blocks /\ p < LENGTH bb.bb_instructions /\
       q < LENGTH bb.bb_instructions /\ (p = q \/
        (EL p bb.bb_instructions).inst_opcode = PHI /\
        (EL q bb.bb_instructions).inst_opcode = PHI) ==>
       (inl_restore_inside opening j mids closing r bb p <=>
        inl_restore_inside opening j mids closing r bb q)` by
    (rpt strip_tac >> simp[] >> irule restore_inside_at_rank >> simp[] >>
     conj_tac >> strip_tac >> gvs[] >> metis_tac[LESS_ANTISYM]) >>
  `!bb. MEM bb fn.fn_blocks ==>
       LENGTH (repair bb).bb_instructions = LENGTH bb.bb_instructions` by
    (simp[Abbr`repair`, inl_restore_fix_block_def] >> metis_tac[fix_phis_in_block_origin]) >>
  simp[restore_interior_as_positions] >>
  eq_tac >> strip_tac
  >- (rename1 `inl_restore_inside _ _ _ _ _ b k` >>
      `?bb. MEM bb fn.fn_blocks /\ b = repair bb` by
        (qpat_assum `inl_restore_inside _ _ _ _ _ b k`
           (mp_tac o MATCH_MP inl_restore_inside_block) >>
         simp[MEM_MAP] >> fs[EVERY_MEM] >> metis_tac[]) >>
      `k < LENGTH bb.bb_instructions` by metis_tac[] >>
      `bb_well_formed bb` by simp[] >>
      mp_tac (Q.INST [`bb` |-> `bb:basic_block`, `ps` |-> `pred_labels fn bb.bb_label`]
        fix_phis_in_block_origin) >>
      (impl_tac >- ASM_REWRITE_TAC[]) >>
      disch_then (mp_tac o Q.SPEC `k:num` o CONJUNCT1 o CONJUNCT2) >>
      (impl_tac >- ASM_REWRITE_TAC[]) >> disch_then (qx_choose_then `q` strip_assume_tac) >>
      qexistsl_tac [`bb`, `q`] >>
      `inl_restore_inside opening j mids closing r bb k` by metis_tac[] >>
      `inl_restore_inside opening j mids closing r bb q` by metis_tac[] >>
      fs[Abbr`repair`, inl_restore_fix_block_def]) >>
  rename1 `inl_restore_inside opening j mids closing r bb k` >>
  `bb_well_formed bb` by simp[] >>
  mp_tac (Q.INST [`bb` |-> `bb:basic_block`, `ps` |-> `pred_labels fn bb.bb_label`]
    fix_phis_in_block_origin) >>
  (impl_tac >- ASM_REWRITE_TAC[]) >>
  disch_then (mp_tac o Q.SPEC `k:num` o CONJUNCT2 o CONJUNCT2) >>
  (impl_tac >- ASM_REWRITE_TAC[]) >> disch_then (qx_choose_then `q` strip_assume_tac) >>
  qexistsl_tac [`repair bb`, `q`] >>
  `inl_restore_inside opening j mids closing r bb q` by metis_tac[] >>
  `inl_restore_inside (repair opening) j (MAP repair mids) (repair closing) r (repair bb) q` by
    metis_tac[] >>
  fs[Abbr`repair`, inl_restore_fix_block_def]
QED

(* Serves inl_restore_fix_window (:5907). *)
Theorem scfg_wide_fix_window:
  ^(nb ``
  wf_function fn /\
  ^edge_fact fn /\
  ^edge_fact (fix_all_phis fn) /\
  ^window phis fn opening j mids closing r v ==>
  ^window phis (fix_all_phis fn)
    (inl_restore_fix_block fn opening) j (MAP (inl_restore_fix_block fn) mids)
    (inl_restore_fix_block fn closing) r v``)
Proof
  cheat
QED

(* Serves inl_restore_window_phi_no_write (:5960). *)
Theorem scfg_wide_window_phi_no_write:
  ^(nb ``
  ^phi_supply fn /\ ^window phis fn opening j mids closing r v /\
  inl_restore_confined fn opening j mids closing r /\
  (EL j opening.bb_instructions).inst_outputs = [v] /\
  MEM i (fn_insts fn) /\ i.inst_opcode = PHI /\ w IN pointer_derived_vars fn {v} ==>
  ~MEM w i.inst_outputs``)
Proof
  cheat
QED

(* Serves inl_restore_fix_redefined (:6074). *)
Theorem scfg_wide_fix_redefined:
  ^(nb ``
  wf_function fn /\ ^phi_supply fn /\ ^window phis fn opening j mids closing r v /\
  inl_restore_confined fn opening j mids closing r /\
  (EL j opening.bb_instructions).inst_outputs = [v] /\
  inl_restore_redefined_before_use fn closing r (pointer_derived_vars fn {v}) ==>
  inl_restore_redefined_before_use (fix_all_phis fn) (inl_restore_fix_block fn closing) r
    (pointer_derived_vars (fix_all_phis fn) {v})``)
Proof
  cheat
QED

(* Serves inl_restore_fix_confined (:6098). *)
Theorem scfg_wide_fix_confined:
  ^(nb ``
  wf_function fn /\ ^window phis fn opening j mids closing r v /\
  inl_restore_confined fn opening j mids closing r /\ (EL j opening.bb_instructions).inst_outputs = [v] ==>
  inl_restore_confined (fix_all_phis fn) (inl_restore_fix_block fn opening) j
    (MAP (inl_restore_fix_block fn) mids) (inl_restore_fix_block fn closing) r``)
Proof
  cheat
QED

(* Serves inl_restore_discipline_fix_all_phis (:6160). *)
Theorem scfg_wide_discipline_fix_all_phis:
  ^(nb ``
  wf_function fn /\ ^phi_supply fn /\
  ^edge_fact fn /\
  ^edge_fact (fix_all_phis fn) /\
  ^discipline phis fn ==>
  ^discipline phis (fix_all_phis fn)``)
Proof
  cheat
QED

(* ===== The round and the pass ===== *)

(* Serves inl_restore_collapse_dfs (:5691).  collapse_property_joint
   (simplifyCfgStruct) drives it, in place of scfg_collapse_joint_relation;
   try_bypass_phi_choice (o2ScfgDjumpStickyShape) in place of
   scfg_try_bypass_choice. *)
Theorem scfg_wide_collapse_dfs:
  ^(nb ``
  ^collapse_closed Inv /\ (!f. Inv f ==> ^facts f) /\
  Inv fn /\ ^discipline phis fn ==>
  Inv (FST (collapse_dfs fn lm visited lbl)) /\
  ^discipline phis (FST (collapse_dfs fn lm visited lbl))``)
Proof
  cheat
QED

(* In place of scfg_collapse_subst_identity.  From
   phi_preds_subst_block_labels_identity (simplifyCfgReferences) and
   collapse_dfs_empty_log_sources_absent (simplifyCfgLabelProps). *)
Theorem scfg_wide_collapse_subst_identity:
  ^(nb ``
  ALL_DISTINCT (fn_labels fn) /\
  collapse_dfs fn [] visited lbl = (fn',lm,visited') /\ ^facts fn' ==>
  subst_block_labels_fn lm fn' = fn'``)
Proof
  strip_tac >>
  drule_all collapse_dfs_empty_log_sources_absent >> strip_tac >>
  irule phi_preds_subst_block_labels_identity >>
  gvs[wf_function_def, EVERY_MEM, fn_phi_labels_preds_def, GSYM pred_labels_edge] >>
  metis_tac[pairTheory.FST]
QED

(* Serves inl_restore_discipline_cleanup_ssa (:6187). *)
Theorem scfg_wide_discipline_cleanup:
  ^(nb ``
  ^round_supply Pre Inv /\ Pre fn /\ ^phi_supply fn /\ ^discipline phis fn ==>
  ^discipline phis (fix_all_phis (remove_unreachable_blocks fn))``)
Proof
  strip_tac >>
  qpat_assum `!f. Pre f ==> _` (mp_tac o Q.SPEC `fn`) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  qpat_assum `!f. Inv f ==> _`
    (mp_tac o Q.SPEC `fix_all_phis (remove_unreachable_blocks fn)`) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  `^(nb “^edge_fact (remove_unreachable_blocks fn)”)` by
    (fs[EVERY_MEM] >> metis_tac[remove_unreachable_blocks_member]) >>
  `^(nb “^discipline phis (remove_unreachable_blocks fn)”)` by
    (MATCH_MP_TAC scfg_wide_discipline_remove_unreachable >> ASM_REWRITE_TAC[]) >>
  mp_tac (Q.INST [`fn` |-> `remove_unreachable_blocks fn`] scfg_wide_discipline_fix_all_phis) >>
  (impl_tac >-
    (ASM_REWRITE_TAC[] >> conj_tac >- (irule remove_unreachable_blocks_wf >> simp[]) >>
     Cases_on `ssa_form fn` >- (disj1_tac >> irule remove_unreachable_blocks_ssa >> simp[]) >>
     disj2_tac >> irule remove_unreachable_blocks_no_phi >> fs[])) >>
  disch_then ACCEPT_TAC
QED

(* Serves inl_restore_discipline_round_no_phis (:5707) and
   inl_restore_discipline_round_ssa (:6205). *)
Theorem scfg_wide_discipline_round:
  ^(nb ``
  ^round_supply Pre Inv /\ Pre fn /\ ^phi_supply fn /\ ^discipline phis fn /\
  out = FST (simplify_cfg_round_with_labels fn) ==>
  Pre out /\ ^phi_supply out /\ ^discipline phis out``)
Proof
  DISCH_THEN (MAP_EVERY ASSUME_TAC o CONJUNCTS) >>
  (Cases_on `fn_entry_label fn` >- fs[simplify_cfg_round_with_labels_def]) >>
  qpat_assum `!f. Pre f ==> _` (mp_tac o Q.SPEC `fn`) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  qabbrev_tac `clean = fix_all_phis (remove_unreachable_blocks fn)` >>
  `Inv clean /\ ^(nb “^discipline phis clean”)` by
    (conj_tac >- simp[Abbr `clean`] >> unabbrev_all_tac >>
     mp_tac scfg_wide_discipline_cleanup >>
     (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> disch_then ACCEPT_TAC) >>
  `wf_function clean` by
    (qpat_assum `!f. Inv f ==> _` (mp_tac o Q.SPEC `clean`) >> simp[]) >>
  Cases_on `collapse_dfs clean [] [] x` >> PairCases_on `r` >>
  `Inv q /\ ^(nb “^discipline phis q”)` by
    (mp_tac (Q.INST [`fn` |-> `clean:ir_function`, `lm` |-> `[]`,
                     `visited` |-> `[]`, `lbl` |-> `x`] scfg_wide_collapse_dfs) >>
     (impl_tac >- (ASM_REWRITE_TAC[] >> metis_tac[])) >> simp[]) >>
  qpat_assum `!f. Inv f ==> _` (mp_tac o Q.SPEC `q`) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  `subst_block_labels_fn r0 q = q` by
    (mp_tac (Q.INST [`fn` |-> `clean:ir_function`, `fn'` |-> `q:ir_function`,
      `lm` |-> `r0`, `lbl` |-> `x`, `visited` |-> `[]`, `visited'` |-> `r1`]
      scfg_wide_collapse_subst_identity) >> fs[wf_function_def]) >>
  `^(nb “^phi_supply q”)` by
    (Cases_on `ssa_form fn`
     >- (disj1_tac >> mp_tac (Q.SPECL [`clean`,`[]`,`[]`,`x`] (CONJUNCT1 collapse_ssa_joint)) >>
         simp[] >> fs[Abbr `clean`, fix_all_phis_ssa, remove_unreachable_blocks_ssa]) >>
     disj2_tac >> mp_tac (Q.INST [`fn` |-> `clean:ir_function`, `lm` |-> `[]`,
                                 `vis` |-> `[]`, `lbl` |-> `x`] collapse_dfs_no_phi) >>
     simp[] >> fs[Abbr `clean`, fix_all_phis_no_phi, remove_unreachable_blocks_no_phi]) >>
  qpat_assum `!f. Pre f ==> _` (mp_tac o Q.SPEC `q`) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  `^(nb “^discipline phis (fix_all_phis (remove_unreachable_blocks q))”)` by
    (mp_tac (Q.INST [`fn` |-> `q:ir_function`] scfg_wide_discipline_cleanup) >>
     (impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[]))) >> disch_then ACCEPT_TAC) >>
  `out = fix_all_phis (remove_unreachable_blocks q)` by
    (Cases_on `r0 = []` >> fs[simplify_cfg_round_with_labels_def, GSYM (Abbr `clean`)]) >>
  `Pre out` by
    (qpat_assum `!f. Inv f ==> _` (mp_tac o Q.SPEC `out`) >>
     (impl_tac >- (qpat_assum `out = _` SUBST1_TAC >> first_assum ACCEPT_TAC)) >> simp[]) >>
  qpat_x_assum `out = FST _` (K ALL_TAC) >> qpat_x_assum `out = _` SUBST_ALL_TAC >>
  ASM_REWRITE_TAC[] >> Cases_on `ssa_form q` >>
  fs[fix_all_phis_ssa, remove_unreachable_blocks_ssa, fix_all_phis_no_phi, remove_unreachable_blocks_no_phi]
QED

(* Serves inl_restore_iter_from_round (:5733). *)
Theorem scfg_wide_iter_from_round:
  (!fn. P fn ==> P (FST (simplify_cfg_round_with_labels fn))) ==>
  !n fn. P fn ==> P (FST (simplify_cfg_iter_with_labels n fn))
Proof
  strip_tac >> Induct >- simp[simplify_cfg_iter_with_labels_def] >>
  gen_tac >> strip_tac >>
  Cases_on `simplify_cfg_round_with_labels fn` >>
  `P q` by metis_tac[pairTheory.FST] >>
  Cases_on `q.fn_blocks = fn.fn_blocks` >- simp[simplify_cfg_iter_with_labels_def] >>
  Cases_on `simplify_cfg_iter_with_labels n q` >>
  simp[simplify_cfg_iter_with_labels_def] >>
  metis_tac[pairTheory.FST]
QED

(* Serves inl_restore_discipline_simplify_cfg_no_phis (:5749) and
   inl_restore_discipline_simplify_cfg_ssa (:6228) at Pre = scfg_static,
   Inv = scfg_normalized, phis = F.  Pre at the result gives the edge fact that
   scfg_wide_discipline_o2 asks there. *)
Theorem scfg_wide_discipline_simplify_cfg:
  ^(nb ``
  ^round_supply Pre Inv /\ Pre fn /\ ^phi_supply fn /\ ^discipline phis fn ==>
  Pre (simplify_cfg_fn fn) /\ ^discipline phis (simplify_cfg_fn fn)``)
Proof
  DISCH_THEN (MAP_EVERY ASSUME_TAC o CONJUNCTS) >>
  mp_tac (INST [“P:ir_function -> bool” |-> nb “\f. Pre f /\ ^phi_supply f /\ ^discipline phis f”]
    scfg_wide_iter_from_round) >>
  BETA_TAC >> (impl_tac >-
    (qx_gen_tac `f` >> DISCH_THEN (MAP_EVERY ASSUME_TAC o CONJUNCTS) >>
     mp_tac (Q.INST [`fn` |-> `f:ir_function`, `out` |-> `FST (simplify_cfg_round_with_labels f)`]
       scfg_wide_discipline_round) >>
     (impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE REFL_TAC))) >> disch_then ACCEPT_TAC)) >>
  disch_then (qspecl_then [`LENGTH fn.fn_blocks`, `fn`] mp_tac) >>
  simp[simplify_cfg_fn_def, simplify_cfg_fn_with_labels_def]
QED

(* ===== The two givers of the package ===== *)

(* Serves inl_restore_scfg_block_shape (:4331) and
   inl_restore_static_lookup_shape (:4422). *)
Theorem scfg_wide_supply_static:
  ^(nb ``^round_supply scfg_static scfg_normalized``)
Proof
  `!i. scfg_label_positions i ==> scfg_jnz_inst_ok i` by
    (simp[scfg_jnz_inst_ok_def, scfg_label_positions_def] >>
     rpt strip_tac >> gvs[] >> BasicProvers.every_case_tac >> fs[]) >>
  rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> irule scfg_chain_normalized >> simp[scfg_chain_hyp_def])
  >- (rpt gen_tac >> strip_tac >> irule scfg_bypass_normalized >>
      qexistsl_tac [`a`, `b`] >> simp[scfg_bypass_hyp_def] >>
      `LENGTH (bb_succs b) = 1` by fs[can_bypass_jump_def, num_succs_def] >>
      Cases_on `bb_succs b` >> fs[] >> rename1 `bb_succs b = h::ts` >>
      Cases_on `ts` >> fs[] >> metis_tac[])
  >- (rpt gen_tac >> strip_tac >> imp_res_tac scfg_normalized_static >>
      imp_res_tac inl_restore_scfg_block_shape >>
      fs[scfg_normalized_def, scfg_static_def, all_reachable_def] >>
      conj_tac
      >- (simp[fn_phi_labels_preds_def, GSYM pred_labels_edge] >> metis_tac[]) >>
      fs[scfg_shape_def, scfg_inst_shape_def, scfg_jnz_condition_ok_def, EVERY_MEM] >>
      metis_tac[MEM_fn_insts]) >>
  simp[scfg_static_wf, inl_restore_scfg_block_shape, scfg_normalized_cleanup]
QED

(* The round invariant local in o2WalkSimplifyCfgShape, same clauses. *)
val o2_shape_core = ``\e f.
  wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\
  (HD f.fn_blocks).bb_label = e /\
  EVERY o2_label_positions_ok (fn_insts f) /\
  (!i. MEM i (fn_insts f) /\ i.inst_opcode = PHI ==>
       ALL_DISTINCT (MAP FST (phi_pairs i.inst_operands))) /\
  retpc_shape_ok f``;

val o2_collapse_inv = nb ``\e f.
  ^o2_shape_core e f /\ all_reachable f /\ fn_phi_labels_preds f``;

Theorem scfg_wide_supply_o2:
  ^(nb ``^round_supply (^o2_shape_core e) (^o2_collapse_inv e)``)
Proof
  `^(nb ``!f. wf_function f /\ EVERY o2_label_positions_ok (fn_insts f) ==> ^edge_fact f``)` by
    (simp[EVERY_MEM] >> rpt strip_tac
     >- metis_tac[wf_function_def] >>
     `bb_well_formed bb` by metis_tac[wf_function_def] >>
     `MEM (LAST bb.bb_instructions) (fn_insts f)` by
       metis_tac[MEM_fn_insts, LAST_MEM, bb_well_formed_def] >>
     metis_tac[o2_label_positions_ok_full_targets]) >>
  rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> REWRITE_TAC[scfg_chain_def] >>
      match_mp_tac (BETA_RULE chain_shape) >> ASM_REWRITE_TAC[])
  >- (rpt gen_tac >> strip_tac >>
      mp_tac (Q.INST [`f` |-> `f:ir_function`, `a` |-> `a:basic_block`,
        `b` |-> `b:basic_block`, `lm` |-> `lm:(string # string) list`,
        `lm'` |-> `lm':(string # string) list`, `g` |-> `g:ir_function`,
        `target` |-> `target:basic_block`] (BETA_RULE bypass_shape)) >>
      ASM_REWRITE_TAC[])
  >- (rpt gen_tac >> strip_tac >> ASM_REWRITE_TAC[] >>
      metis_tac[o2_label_positions_ok_jnz_condition_ok]) >>
  rpt gen_tac >> strip_tac >> ASM_REWRITE_TAC[] >> conj_tac
  >- metis_tac[] >>
  match_mp_tac (BETA_RULE fix_reachable_shape) >> ASM_REWRITE_TAC[]
QED

(* What scfg_fn_o2_restore_discipline (o2RunStagesScratch) asks: the shape
   core from o1_fn_shape_at ShapeO2, phi_supply from the row: ssa_weak at 6, 12
   and 22, no PHI at 0. *)
Theorem scfg_wide_o2_restore_discipline:
  ^(nb ``
  ^o2_shape_core e fn /\ ^phi_supply fn /\ ^o2_restore_discipline fn ==>
  ^o2_restore_discipline (FST (simplify_cfg_fn_with_labels fn))``)
Proof
  cheat
QED
