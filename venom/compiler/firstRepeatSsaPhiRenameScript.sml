Theory firstRepeatSsaPhiRename
Ancestors
  makeSsaOriginRename makeSsaOriginInvariant makeSsaOriginInsert makeSsaDefs makeSsaCurrentProps
  makeSsaCurrentInduct irSupply venomInst list

Definition current_phi_var_classes_def:
  current_phi_var_classes safe (orig : string -> string) i <=>
    (i.inst_opcode = PHI ==>
       !v. MEM (Var v) i.inst_operands ==> safe (orig v)) /\
    (i.inst_opcode <> PHI /\ i.inst_opcode <> ASSIGN ==>
       !v. MEM v i.inst_outputs ==> ~safe (orig v))
End

Triviality phi_var_classes_transport:
  origin_agrees s orig orig' /\ origin_inst_covered s i /\
  current_phi_var_classes safe orig i ==>
  current_phi_var_classes safe orig' i
Proof
  simp[current_phi_var_classes_def, origin_agrees_def, origin_inst_covered_def] >>
  metis_tac[]
QED

Triviality phi_var_classes_list_transport:
  origin_agrees s orig orig' /\ EVERY (origin_inst_covered s) insts /\
  EVERY (current_phi_var_classes safe orig) insts ==>
  EVERY (current_phi_var_classes safe orig') insts
Proof
  simp[EVERY_MEM] >> metis_tac[phi_var_classes_transport]
QED

Triviality phi_var_classes_rename_inst:
  rename_current_inst s rs i = (rs',s',i') /\
  origin_inst_covered s i /\ current_phi_var_classes safe orig i /\
  origin_coherent orig (SND rs) /\ origin_stacks_covered s (SND rs) ==>
  ?orig'. origin_agrees s orig orig' /\
    current_phi_var_classes safe orig' i' /\ origin_inst_covered s' i' /\
    origin_coherent orig' (SND rs') /\ origin_stacks_covered s' (SND rs') /\
    ssa_supply_extends s s'
Proof
  rpt strip_tac >>
  `ssa_vars_covered s (inst_ir_vars i)` by metis_tac[origin_inst_covered_iff] >>
  `ssa_stacks_covered s (SND rs)` by metis_tac[origin_stacks_values_covered] >>
  drule_all rename_current_inst_covered >> strip_tac >>
  `ssa_vars_covered s i.inst_outputs` by
    gvs[inst_ir_vars_def, ssa_vars_covered_def] >>
  qpat_x_assum `rename_current_inst _ _ _ = _` mp_tac >>
  simp[rename_current_inst_def] >> IF_CASES_TAC >>
  pairarg_tac >> simp[] >> strip_tac >> gvs[] >>
  drule_all origin_rename_outputs >> strip_tac >>
  qexists_tac `orig'` >> simp[origin_inst_covered_iff, current_phi_var_classes_def] >>
  fs[current_phi_var_classes_def, origin_agrees_def, origin_inst_covered_def] >>
  rpt strip_tac
  >- (`MEM (orig' v) (MAP orig' outs')` by (simp[MEM_MAP] >> qexists `v` >> simp[]) >>
      qpat_assum `MAP orig' outs' = _` (fn th =>
        qpat_x_assum `MEM _ (MAP orig' outs')` (mp_tac o PURE_REWRITE_RULE [th])) >>
      simp[MEM_MAP] >> metis_tac[]) >>
  metis_tac[]
QED

Triviality phi_var_classes_update_inst:
  origin_coherent orig (SND rs) /\ current_phi_var_classes safe orig i ==>
  current_phi_var_classes safe orig
    (if i.inst_opcode <> PHI then i else
      i with inst_operands := update_current_phi_for_pred rs cur i.inst_operands)
Proof
  strip_tac >> IF_CASES_TAC >> simp[current_phi_var_classes_def] >>
  rpt strip_tac >>
  `MEM (Var (orig v))
    (MAP (\op. case op of Var u => Var (orig u) | _ => op)
      (update_current_phi_for_pred rs cur i.inst_operands))` by
    (simp[origin_mapped_var_member] >> metis_tac[]) >>
  qspecl_then [`rs`,`cur`,`i.inst_operands`,`orig`] mp_tac origin_update_phi_operands >>
  impl_tac >- simp[] >>
  disch_then (fn th => qpat_x_assum `MEM (Var (orig v)) (MAP _ _)`
    (mp_tac o PURE_REWRITE_RULE [th])) >>
  simp[origin_mapped_var_member] >> fs[current_phi_var_classes_def] >> metis_tac[]
QED

Triviality phi_var_classes_rename_insts:
  !insts s rs rs' s' insts' safe orig.
  rename_current_block_insts s rs insts = (rs',s',insts') /\
  EVERY (origin_inst_covered s) insts /\
  EVERY (current_phi_var_classes safe orig) insts /\
  origin_coherent orig (SND rs) /\ origin_stacks_covered s (SND rs) ==>
  ?orig'. origin_agrees s orig orig' /\
    EVERY (origin_inst_covered s') insts' /\
    EVERY (current_phi_var_classes safe orig') insts' /\
    origin_coherent orig' (SND rs') /\ origin_stacks_covered s' (SND rs') /\
    ssa_supply_extends s s'
Proof
  Induct
  >- (simp[rename_current_block_insts_def] >> rpt strip_tac >> gvs[] >>
      qexists_tac `orig` >> simp[origin_agrees_refl, ssa_supply_extends_refl]) >>
  pop_assum $ mk_asm "ih" >> rpt gen_tac >>
  simp[rename_current_block_insts_def] >>
  pairarg_tac >> gvs[] >> pairarg_tac >> gvs[] >> rpt strip_tac >>
  drule_all phi_var_classes_rename_inst >> strip_tac >>
  gvs[] >>
  `EVERY (origin_inst_covered s'') insts` by
    (gvs[EVERY_MEM] >> metis_tac[origin_inst_covered_extends]) >>
  `EVERY (current_phi_var_classes safe orig') insts` by
    metis_tac[phi_var_classes_list_transport] >>
  asm "ih" drule >> disch_then (qspecl_then [`safe`, `orig'`] mp_tac) >>
  (impl_tac >- simp[]) >> strip_tac >>
  asm_x "ih" kall_tac >>
  qexists_tac `orig''` >> simp[] >>
  rpt conj_tac
  >- metis_tac[origin_agrees_trans, origin_agrees_restrict]
  >- metis_tac[origin_inst_covered_extends]
  >- metis_tac[phi_var_classes_transport] >>
  metis_tac[ssa_supply_extends_trans]
QED

Triviality phi_var_classes_update_succ:
  !succs bbs. origin_coherent orig (SND rs) /\
  EVERY (\bb. EVERY (current_phi_var_classes safe orig) bb.bb_instructions) bbs ==>
  EVERY (\bb. EVERY (current_phi_var_classes safe orig) bb.bb_instructions)
    (update_current_succ_phis rs cur bbs succs)
Proof
  Induct >> gvs[update_current_succ_phis_def] >> rpt strip_tac >>
  first_x_assum irule >> simp[] >>
  Cases_on `lookup_block h bbs` >> simp[] >>
  irule origin_replace_block_every >> simp[] >>
  `MEM x bbs` by metis_tac[venomExecPropsTheory.lookup_block_MEM] >>
  gvs[EVERY_MEM, MEM_MAP] >> rpt strip_tac >> gvs[] >>
  irule phi_var_classes_update_inst >> metis_tac[]
QED

Theorem current_rename_phi_var_classes:
  (!tree s rs bbs sm ctrs' s' bbs' safe orig.
    rename_current_blocks s rs bbs sm tree = (ctrs',s',bbs') /\
    EVERY (\bb. EVERY (current_phi_var_classes safe orig) bb.bb_instructions) bbs /\
    EVERY (\bb. EVERY (origin_inst_covered s) bb.bb_instructions) bbs /\
    origin_coherent orig (SND rs) /\ origin_stacks_covered s (SND rs) ==>
    ?orig'. origin_agrees s orig orig' /\ ssa_supply_extends s s' /\
      EVERY (\bb. EVERY (current_phi_var_classes safe orig') bb.bb_instructions) bbs' /\
      EVERY (\bb. EVERY (origin_inst_covered s') bb.bb_instructions) bbs') /\
  (!trees s ctrs stacks bbs sm ctrs' s' bbs' safe orig.
    rename_current_children s ctrs stacks bbs sm trees = (ctrs',s',bbs') /\
    EVERY (\bb. EVERY (current_phi_var_classes safe orig) bb.bb_instructions) bbs /\
    EVERY (\bb. EVERY (origin_inst_covered s) bb.bb_instructions) bbs /\
    origin_coherent orig stacks /\ origin_stacks_covered s stacks ==>
    ?orig'. origin_agrees s orig orig' /\ ssa_supply_extends s s' /\
      EVERY (\bb. EVERY (current_phi_var_classes safe orig') bb.bb_instructions) bbs' /\
      EVERY (\bb. EVERY (origin_inst_covered s') bb.bb_instructions) bbs')
Proof
  ho_match_mp_tac current_dom_tree_induction >> rpt conj_tac
  >- suspend "node"
  >- (simp[rename_current_blocks_def] >> rpt strip_tac >> gvs[] >>
      qexists_tac `orig` >> simp[origin_agrees_refl, ssa_supply_extends_refl]) >>
  suspend "children"
QED

Resume current_rename_phi_var_classes[node]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  simp[rename_current_blocks_def] >>
  Cases_on `lookup_block lbl bbs` >> simp[]
  >- (rpt strip_tac >> gvs[] >> qexists_tac `orig` >>
      simp[origin_agrees_refl, ssa_supply_extends_refl]) >>
  pairarg_tac >> gvs[] >> rpt strip_tac >>
  `MEM x bbs` by metis_tac[venomExecPropsTheory.lookup_block_MEM] >>
  `EVERY (current_phi_var_classes safe orig) x.bb_instructions /\
   EVERY (origin_inst_covered s) x.bb_instructions` by
    (gvs[EVERY_MEM] >> metis_tac[]) >>
  drule_all phi_var_classes_rename_insts >> strip_tac >>
  `EVERY (\bb. EVERY (current_phi_var_classes safe orig') bb.bb_instructions) bbs` by
    (gvs[EVERY_MEM] >> metis_tac[phi_var_classes_transport]) >>
  `EVERY (\bb. EVERY (origin_inst_covered s1) bb.bb_instructions) bbs` by
    (gvs[EVERY_MEM] >> metis_tac[origin_inst_covered_extends]) >>
  qabbrev_tac `bs1 = replace_block lbl (x with bb_instructions := insts') bbs` >>
  `EVERY (\bb. EVERY (current_phi_var_classes safe orig') bb.bb_instructions) bs1` by
    (simp[Abbr `bs1`] >> irule origin_replace_block_every >> simp[]) >>
  `EVERY (\bb. EVERY (origin_inst_covered s1) bb.bb_instructions) bs1` by
    (simp[Abbr `bs1`] >> irule origin_replace_block_every >> simp[]) >>
  qmatch_asmsub_abbrev_tac `update_current_succ_phis rs1 lbl bs1 succs` >>
  `EVERY (\bb. EVERY (current_phi_var_classes safe orig') bb.bb_instructions)
      (update_current_succ_phis rs1 lbl bs1 succs)` by
    (irule phi_var_classes_update_succ >> simp[]) >>
  `EVERY (\bb. EVERY (origin_inst_covered s1) bb.bb_instructions)
      (update_current_succ_phis rs1 lbl bs1 succs)` by
    (irule origin_update_succ_phis_covered >> simp[]) >>
  first_x_assum drule >> disch_then (qspecl_then [`safe`, `orig'`] mp_tac) >>
  (impl_tac >- simp[]) >> strip_tac >>
  qexists_tac `orig''` >> simp[] >>
  metis_tac[origin_agrees_trans, origin_agrees_restrict, ssa_supply_extends_trans]
QED

Resume current_rename_phi_var_classes[children]:
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!s rs bbs sm ctrs' s' bbs' safe orig.
    rename_current_blocks _ _ _ _ _ = _ /\ _ ==> _` $ mk_asm "child" >>
  qpat_x_assum `!s ctrs stacks bbs sm ctrs' s' bbs' safe orig.
    rename_current_children _ _ _ _ _ _ = _ /\ _ ==> _` $ mk_asm "rest" >>
  rpt gen_tac >> simp[rename_current_blocks_def] >>
  pairarg_tac >> gvs[] >> rpt strip_tac >>
  asm "child" drule >> disch_then (qspecl_then [`safe`, `orig`] mp_tac) >>
  (impl_tac >- simp[]) >> strip_tac >>
  `origin_coherent orig' stacks` by metis_tac[origin_coherent_transport] >>
  `origin_stacks_covered s'' stacks` by metis_tac[origin_stacks_covered_extends] >>
  asm "rest" drule >> disch_then (qspecl_then [`safe`, `orig'`] mp_tac) >>
  (impl_tac >- simp[]) >> strip_tac >>
  asm_x "child" kall_tac >> asm_x "rest" kall_tac >>
  qexists_tac `orig''` >> simp[] >>
  metis_tac[origin_agrees_trans, origin_agrees_restrict, ssa_supply_extends_trans]
QED

Finalise current_rename_phi_var_classes
