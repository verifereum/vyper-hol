Theory removeUnusedKeepPair
Ancestors removeUnusedDefs removeUnusedProofs

val keep_op = ``remove_unused_keep_alloca_op``;
val alloca_reads_none = ``\i. i.inst_opcode = ALLOCA ==> inst_uses i = []``;
val paired = ``\live i j. i = j \/
  i.inst_opcode = ALLOCA /\ inst_uses i = [] /\ j = mk_nop_inst i /\
  EVERY (\v. ~MEM v live) i.inst_outputs``;
val erase = ``\inst i. if i = inst then mk_nop_inst inst else i``;
val push = ``\insts work vs.
  FOLDL (\work v. REVERSE (FILTER (\i. MEM v (inst_uses i) /\ ~MEM i work) insts) ++ work)
    work vs``;

Triviality nop_uses[simp]:
  inst_uses (mk_nop_inst i) = []
Proof
  simp[passSharedDefsTheory.mk_nop_inst_def, venomInstTheory.inst_uses_def,
       venomInstTheory.operand_vars_def]
QED

Triviality paired_readers:
  !ks fs. LIST_REL (^paired live) ks fs ==>
    MAP inst_uses ks = MAP inst_uses fs /\
    !work v. FILTER (\i. MEM v (inst_uses i) /\ ~MEM i work) ks =
             FILTER (\i. MEM v (inst_uses i) /\ ~MEM i work) fs
Proof
  Induct >> Cases_on `fs` >> simp[] >>
  rpt strip_tac >> gvs[] >> res_tac >> fs[]
QED

Triviality uses_after_erase:
  MEM v (FLAT (MAP inst_uses (MAP (^erase inst) ks))) ==>
  MEM v (FLAT (MAP inst_uses ks))
Proof
  simp[listTheory.MEM_FLAT, listTheory.MEM_MAP, listTheory.MAP_MAP_o,
       combinTheory.o_DEF, PULL_EXISTS] >>
  rpt strip_tac >> rename1 `MEM candidate ks` >>
  Cases_on `candidate = inst` >> gvs[] >> metis_tac[]
QED

Triviality erase_paired:
  LIST_REL (^paired live) ks fs /\ inst.inst_outputs <> [] /\
  (^alloca_reads_none) inst /\ EVERY (\v. ~MEM v live) inst.inst_outputs ==>
  LIST_REL (^paired live)
    (MAP (\i. if inst.inst_opcode = ALLOCA then i else ^erase inst i) ks)
    (MAP (^erase inst) fs)
Proof
  simp[listTheory.LIST_REL_MAP1, listTheory.LIST_REL_MAP2] >>
  rpt strip_tac >>
  `!i. mk_nop_inst i <> inst` by
    (rpt strip_tac >> pop_assum (mp_tac o Q.AP_TERM `\i. i.inst_outputs`) >>
     simp[passSharedDefsTheory.mk_nop_inst_def]) >>
  irule listTheory.LIST_REL_mono >>
  goal_assum (drule_at Any) >>
  rpt strip_tac >> gvs[] >>
  rpt (IF_CASES_TAC >> gvs[])
QED

Triviality paired_fewer_uses:
  LIST_REL (^paired live) ks fs /\
  (!v. MEM v live' ==> MEM v live) ==>
  LIST_REL (^paired live') ks fs
Proof
  strip_tac >> irule listTheory.LIST_REL_mono >>
  goal_assum (drule_at Any) >>
  simp[listTheory.EVERY_MEM] >> metis_tac[]
QED

Triviality alloca_erase:
  EVERY (^alloca_reads_none) ks ==>
  EVERY (^alloca_reads_none) (MAP (^erase inst) ks)
Proof
  simp[listTheory.EVERY_MAP, listTheory.EVERY_MEM, combinTheory.o_DEF] >>
  rpt strip_tac >> Cases_on `x = inst` >>
  gvs[passSharedDefsTheory.mk_nop_inst_def] >> metis_tac[]
QED

Triviality alloca_push:
  !vs work. EVERY (^alloca_reads_none) ks /\ EVERY (^alloca_reads_none) work ==>
    EVERY (^alloca_reads_none) (^push ks work vs)
Proof
  BETA_TAC >> Induct >> simp[] >>
  rpt strip_tac >> first_x_assum irule >>
  simp[listTheory.EVERY_APPEND, rich_listTheory.EVERY_REVERSE] >>
  irule listTheory.EVERY_FILTER_IMP >> simp[]
QED

Triviality paired_push:
  LIST_REL (^paired live) ks fs ==> ^push ks work vs = ^push fs work vs
Proof
  strip_tac >> BETA_TAC >> irule listTheory.FOLDL_CONG >> simp[] >>
  metis_tac[paired_readers]
QED

Triviality full_changed:
  remove_unused_inst live inst <> inst ==>
  remove_unused_inst live inst = mk_nop_inst inst /\ inst.inst_outputs <> [] /\
  EVERY (\v. ~MEM v live) inst.inst_outputs
Proof
  rw[remove_unused_inst_def, passSharedDefsTheory.is_removable_def] >> gvs[]
QED

Triviality keep_inst:
  remove_unused_inst_with ^keep_op live inst =
  if inst.inst_opcode = ALLOCA then inst else remove_unused_inst live inst
Proof
  Cases_on `inst.inst_opcode = ALLOCA` >>
  simp[remove_unused_keep_alloca_op_def, remove_unused_inst_with_def, remove_unused_inst_def]
QED

(* Both runs pop the same records and enqueue the same readers. Only the full
   run can erase an ALLOCA, and that cannot enqueue a reader. *)
Theorem remove_unused_keep_pair:
  !full work keep.
    LIST_REL (^paired (fn_used_vars keep)) (fn_insts keep) (fn_insts full) /\
    EVERY (^alloca_reads_none) (fn_insts keep ++ work) ==>
    LIST_REL
      (^paired (fn_used_vars (remove_unused_iterate_with ^keep_op keep work)))
      (fn_insts (remove_unused_iterate_with ^keep_op keep work))
      (fn_insts (remove_unused_iterate full work)) /\
    fn_used_vars (remove_unused_iterate_with ^keep_op keep work) =
    fn_used_vars (remove_unused_iterate full work)
Proof
  ho_match_mp_tac remove_unused_iterate_ind >>
  conj_tac
  >- (simp[remove_unused_iterate_def, remove_unused_iterate_with_def,
            passSharedDefsTheory.fn_used_vars_def] >> metis_tac[paired_readers]) >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  `fn_used_vars full = fn_used_vars keep` by
    (fs[passSharedDefsTheory.fn_used_vars_def] >> metis_tac[paired_readers]) >>
  Cases_on `remove_unused_inst (fn_used_vars keep) inst = inst`
  >- (qpat_x_assum `!next. _ /\ next = inst ==> _` (qspec_then `inst` mp_tac) >>
      impl_tac >- simp[] >>
      disch_then (qspec_then `keep` mp_tac) >>
      gvs[remove_unused_iterate_def, remove_unused_iterate_with_def,
          keep_inst, listTheory.EVERY_APPEND] >> strip_tac >> gvs[]) >>
  drule full_changed >> strip_tac >>
  fs[listTheory.EVERY_APPEND] >>
  qabbrev_tac `fk = if inst.inst_opcode = ALLOCA then keep else
    function_map_transform (block_map_transform (^erase inst)) keep` >>
  qabbrev_tac `ff = function_map_transform (block_map_transform (^erase inst)) full` >>
  `fn_insts fk = MAP (\i. if inst.inst_opcode = ALLOCA then i else ^erase inst i)
                     (fn_insts keep)` by
    (Cases_on `inst.inst_opcode = ALLOCA` >> simp[Abbr `fk`, fn_insts_map_transform]) >>
  `LIST_REL (^paired (fn_used_vars keep)) (fn_insts fk) (fn_insts ff)` by
    (simp[Abbr `ff`, fn_insts_map_transform] >> irule (BETA_RULE erase_paired) >> simp[]) >>
  `LIST_REL (^paired (fn_used_vars fk)) (fn_insts fk) (fn_insts ff)` by
    (irule paired_fewer_uses >> qexists_tac `fn_used_vars keep` >> simp[] >>
     Cases_on `inst.inst_opcode = ALLOCA` >>
     gvs[passSharedDefsTheory.fn_used_vars_def] >> metis_tac[uses_after_erase]) >>
  `EVERY (^alloca_reads_none) (fn_insts fk)` by
    (Cases_on `inst.inst_opcode = ALLOCA` >> gvs[] >>
     irule (BETA_RULE alloca_erase) >> simp[]) >>
  qabbrev_tac `wk = ^push (fn_insts fk) work (ordered_inst_uses inst)` >>
  `EVERY (^alloca_reads_none) wk` by
    (qpat_assum `Abbrev (wk = _)`
       (fn th => PURE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
     BETA_TAC >> irule (BETA_RULE alloca_push) >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `wk = ^push (fn_insts ff) work (ordered_inst_uses inst)` by
    (simp[Abbr `wk`] >> metis_tac[paired_push]) >>
  qpat_x_assum `!keep'. LIST_REL _ _ _ /\ _ ==> _` (qspec_then `fk` mp_tac) >>
  Cases_on `inst.inst_opcode = ALLOCA`
  >- (`ordered_inst_uses inst = []` by
        (PURE_REWRITE_TAC [rich_listTheory.NIL_NO_MEM, livenessDefsTheory.MEM_ordered_inst_uses] >>
         simp[]) >>
      gvs[Abbr `wk`, Abbr `fk`, Abbr `ff`, remove_unused_iterate_def,
          remove_unused_iterate_with_def, keep_inst] >> strip_tac >> gvs[]) >>
  gvs[Abbr `wk`, Abbr `fk`, Abbr `ff`, remove_unused_iterate_def,
      remove_unused_iterate_with_def, keep_inst] >> strip_tac >> gvs[]
QED
