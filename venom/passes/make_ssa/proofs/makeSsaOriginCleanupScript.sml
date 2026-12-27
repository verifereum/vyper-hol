Theory makeSsaOriginCleanup
Ancestors
  makeSsaOriginInvariant makeSsaDefs venomInst list

Theorem origin_before_after:
  origin_before_cleanup fn orig i ==> origin_after_cleanup fn orig i
Proof
  simp[origin_before_cleanup_def, origin_after_cleanup_def] >> metis_tac[]
QED

Theorem origin_phi_change_id:
  origin_phi fn orig i ==> origin_phi fn orig (i with inst_id := id)
Proof
  simp[origin_phi_def]
QED

Theorem origin_remove_self_member:
  !out ops op. MEM op (remove_current_phi_self out ops) ==> MEM op ops
Proof
  ho_match_mp_tac remove_current_phi_self_ind >>
  simp[remove_current_phi_self_def] >> rpt strip_tac >>
  gvs[] >> Cases_on `out' = out` >> gvs[] >> metis_tac[]
QED

Theorem origin_phi_values_member:
  !ops vs. current_phi_values ops = SOME vs ==>
  !v. MEM v vs ==> MEM (Var v) ops
Proof
  ho_match_mp_tac current_phi_values_ind >>
  simp[current_phi_values_def] >> rpt gen_tac >>
  rpt CASE_TAC >> gvs[] >> metis_tac[]
QED

Theorem origin_simplify_raw:
  i.inst_opcode = PHI /\ origin_phi fn orig i ==>
  ((simplify_current_phi_raw i).inst_opcode = NOP /\
   (simplify_current_phi_raw i).inst_outputs = [] /\
   (simplify_current_phi_raw i).inst_operands = []) \/
  (((simplify_current_phi_raw i).inst_opcode = PHI \/
    (simplify_current_phi_raw i).inst_opcode = ASSIGN) /\
   origin_phi fn orig (simplify_current_phi_raw i))
Proof
  rpt strip_tac >> simp[simplify_current_phi_raw_def] >>
  Cases_on `current_phi_output i.inst_outputs` >> simp[] >>
  Cases_on `current_phi_values (remove_current_phi_self x i.inst_operands)` >> simp[] >>
  Cases_on `x'` >> simp[] >> IF_CASES_TAC >> simp[] >>
  simp[origin_phi_def] >>
  gvs[origin_phi_def] >> qexists_tac `inst` >> simp[] >>
  `MEM (Var h) i.inst_operands` by
    (irule origin_remove_self_member >>
     qexists_tac `x` >>
     drule origin_phi_values_member >> simp[]) >>
  metis_tac[]
QED

Theorem origin_simplify_phi:
  i.inst_opcode = PHI /\ origin_before_cleanup fn orig i ==>
  !id. origin_after_cleanup fn orig (simplify_current_phi i with inst_id := id)
Proof
  rpt strip_tac >>
  `origin_phi fn orig i` by
    (gvs[origin_before_cleanup_def, origin_ordinary_def]) >>
  drule_all origin_simplify_raw >> strip_tac >>
  simp[simplify_current_phi_def, keep_current_phi_vars_def] >>
  IF_CASES_TAC >> simp[origin_after_cleanup_def] >>
  metis_tac[origin_phi_change_id]
QED

Theorem origin_simplify_phi_consistency[local]:
  i.inst_opcode = PHI /\ origin_before_cleanup fn orig i ==>
  !id. origin_after_cleanup fn orig (simplify_current_phi i with inst_id := id) /\
       (check /\ (simplify_current_phi i).inst_opcode <> PHI ==>
        !u v. MEM (Var u) (simplify_current_phi i).inst_operands /\ MEM (Var v) (simplify_current_phi i).inst_operands /\
              orig u = orig v ==> u = v)
Proof
  strip_tac >> gen_tac >> conj_tac >- metis_tac[origin_simplify_phi] >>
  `origin_phi fn orig i` by gvs[origin_before_cleanup_def, origin_ordinary_def] >>
  drule_all origin_simplify_raw >> strip_tac >>
  simp[simplify_current_phi_def, keep_current_phi_vars_def] >>
  IF_CASES_TAC >> gvs[origin_phi_def]
QED

Theorem origin_reassign_suffix:
  !ids pre suffix. LENGTH ids = LENGTH pre ==>
    reassign_current_inst_ids (ids ++ MAP (\i. i.inst_id) suffix) (pre ++ suffix) =
    reassign_current_inst_ids ids pre ++ suffix
Proof
  Induct >> Cases_on `pre` >> simp[reassign_current_inst_ids_def] >>
  Induct_on `suffix` >> simp[reassign_current_inst_ids_def]
QED

Theorem origin_reassign_every_consistency[local]:
  !insts ids. EVERY (\i. !id. origin_after_cleanup fn orig (i with inst_id := id) /\
                     (check /\ i.inst_opcode <> PHI ==>
                      !u v. MEM (Var u) i.inst_operands /\ MEM (Var v) i.inst_operands /\
                            orig u = orig v ==> u = v)) insts ==>
  EVERY (origin_after_cleanup fn orig) (reassign_current_inst_ids ids insts) /\
  EVERY (\i. check /\ i.inst_opcode <> PHI ==>
    !u v. MEM (Var u) i.inst_operands /\ MEM (Var v) i.inst_operands /\
          orig u = orig v ==> u = v) (reassign_current_inst_ids ids insts)
Proof
  Induct >> Cases_on `ids` >> simp[reassign_current_inst_ids_def] >>
  rpt strip_tac >> simp[] >>
  `origin_after_cleanup fn orig h /\
    (check /\ h.inst_opcode <> PHI ==>
     !u v. MEM (Var u) h.inst_operands /\ MEM (Var v) h.inst_operands /\
           orig u = orig v ==> u = v)` by
    (qpat_x_assum `!id. _` (qspec_then `h.inst_id` mp_tac) >> simp[]) >>
  simp[EVERY_MEM] >> rpt strip_tac >> rename1 `MEM e insts` >>
  qpat_assum `EVERY _ insts` (drule o REWRITE_RULE [EVERY_MEM]) >>
  BETA_TAC >> disch_then (qspec_then `e.inst_id` mp_tac) >>
  simp_tac (srw_ss ()) [] >> metis_tac[]
QED

Theorem origin_reassign_every:
  !insts ids. EVERY (\i. !id. origin_after_cleanup fn orig (i with inst_id := id)) insts ==>
  EVERY (origin_after_cleanup fn orig) (reassign_current_inst_ids ids insts)
Proof
  mp_tac (GEN_ALL (Q.INST [`check` |-> `F`]
    (SPEC_ALL origin_reassign_every_consistency))) >> simp[]
QED

Theorem origin_cleanup_parts_consistency[local]:
  !insts phis ordinary.
  simplify_current_phi_prefix_parts insts = (phis,ordinary) /\
  EVERY (origin_before_cleanup fn orig) insts /\
  EVERY (\i. check /\ i.inst_opcode <> PHI ==>
    !u v. MEM (Var u) i.inst_operands /\ MEM (Var v) i.inst_operands /\
          orig u = orig v ==> u = v) insts ==>
  ?pre suffix changed.
    insts = pre ++ suffix /\ ordinary = changed ++ suffix /\
    LENGTH pre = LENGTH phis + LENGTH changed /\
    EVERY (\i. !id. origin_after_cleanup fn orig (i with inst_id := id) /\
                     (check /\ i.inst_opcode <> PHI ==>
                      !u v. MEM (Var u) i.inst_operands /\ MEM (Var v) i.inst_operands /\
                            orig u = orig v ==> u = v)) (phis ++ changed) /\
    EVERY (origin_before_cleanup fn orig) suffix /\
    EVERY (\i. check /\ i.inst_opcode <> PHI ==>
      !u v. MEM (Var u) i.inst_operands /\ MEM (Var v) i.inst_operands /\
            orig u = orig v ==> u = v) suffix
Proof
  Induct
  >- (simp[simplify_current_phi_prefix_parts_def] >> rpt strip_tac >> gvs[] >>
      qexistsl [`[]`, `[]`, `[]`] >> simp[]) >>
  rpt gen_tac >> Cases_on `h.inst_opcode <> PHI`
  >- (simp[simplify_current_phi_prefix_parts_def] >> rpt strip_tac >> gvs[] >>
      qexistsl [`[]`, `h::insts`, `[]`] >> simp[]) >>
  simp[simplify_current_phi_prefix_parts_def] >> pairarg_tac >> gvs[] >>
  Cases_on `(simplify_current_phi h).inst_opcode = PHI` >>
  simp[] >> rpt strip_tac >> gvs[]
  >- (qexistsl [`h::pre`, `suffix`, `changed`] >>
      simp[] >> metis_tac[origin_simplify_phi_consistency]) >>
  qexistsl [`h::pre`, `suffix`, `simplify_current_phi h::changed`] >>
  simp[] >> metis_tac[origin_simplify_phi_consistency]
QED

Theorem origin_cleanup_parts:
  !insts phis ordinary.
  simplify_current_phi_prefix_parts insts = (phis,ordinary) /\
  EVERY (origin_before_cleanup fn orig) insts ==>
  ?pre suffix changed.
    insts = pre ++ suffix /\ ordinary = changed ++ suffix /\
    LENGTH pre = LENGTH phis + LENGTH changed /\
    EVERY (\i. !id. origin_after_cleanup fn orig (i with inst_id := id)) (phis ++ changed) /\
    EVERY (origin_before_cleanup fn orig) suffix
Proof
  mp_tac (GEN_ALL (Q.INST [`check` |-> `F`]
    (SPEC_ALL origin_cleanup_parts_consistency))) >> simp[]
QED

Theorem origin_cleanup_prefix_consistency[local]:
  EVERY (origin_before_cleanup fn orig) insts /\
  EVERY (\i. check /\ i.inst_opcode <> PHI ==>
    !u v. MEM (Var u) i.inst_operands /\ MEM (Var v) i.inst_operands /\
          orig u = orig v ==> u = v) insts ==>
  EVERY (origin_after_cleanup fn orig) (simplify_current_phi_prefix insts) /\
  EVERY (\i. check /\ i.inst_opcode <> PHI ==>
    !u v. MEM (Var u) i.inst_operands /\ MEM (Var v) i.inst_operands /\
          orig u = orig v ==> u = v) (simplify_current_phi_prefix insts)
Proof
  strip_tac >> simp[simplify_current_phi_prefix_def] >>
  pairarg_tac >> gvs[] >> drule_all origin_cleanup_parts_consistency >> strip_tac >>
  gvs[MAP_APPEND] >>
  `LENGTH (MAP (\i. i.inst_id) pre) = LENGTH (phis ++ changed)` by simp[] >>
  `phis ++ (changed ++ suffix) = (phis ++ changed) ++ suffix` by simp[] >>
  mp_tac (Q.SPECL [`phis ++ changed`, `MAP (\i. i.inst_id) pre`]
    origin_reassign_every_consistency) >>
  impl_tac >- (simp[EVERY_APPEND] >> first_assum ACCEPT_TAC) >> strip_tac >>
  simp[GSYM APPEND_ASSOC, origin_reassign_suffix] >>
  irule EVERY_MONOTONIC >> qexists_tac `origin_before_cleanup fn orig` >>
  simp[origin_before_after]
QED

Theorem origin_cleanup_prefix:
  EVERY (origin_before_cleanup fn orig) insts ==>
  EVERY (origin_after_cleanup fn orig) (simplify_current_phi_prefix insts)
Proof
  mp_tac (GEN_ALL (Q.INST [`check` |-> `F`] (SPEC_ALL origin_cleanup_prefix_consistency))) >> simp[]
QED

Theorem origin_cleanup_block_consistency[local]:
  EVERY (origin_before_cleanup fn orig) bb.bb_instructions /\
  EVERY (\i. check /\ i.inst_opcode <> PHI ==>
    !u v. MEM (Var u) i.inst_operands /\ MEM (Var v) i.inst_operands /\
          orig u = orig v ==> u = v) bb.bb_instructions ==>
  EVERY (origin_after_cleanup fn orig)
    (simplify_current_phi_block bb).bb_instructions /\
  EVERY (\i. check /\ i.inst_opcode <> PHI ==>
    !u v. MEM (Var u) i.inst_operands /\ MEM (Var v) i.inst_operands /\
          orig u = orig v ==> u = v) (simplify_current_phi_block bb).bb_instructions
Proof
  simp[simplify_current_phi_block_def] >>
  Cases_on `bb.bb_instructions` >> simp[] >>
  IF_CASES_TAC >> strip_tac
  >- (mp_tac (Q.INST [`insts` |-> `h::t`] origin_cleanup_prefix_consistency) >>
      simp[]) >>
  `EVERY (origin_after_cleanup fn orig) bb.bb_instructions` by
    (irule EVERY_MONOTONIC >> qexists_tac `origin_before_cleanup fn orig` >>
     simp[origin_before_after]) >>
  fs[]
QED

Theorem origin_cleanup_block:
  EVERY (origin_before_cleanup fn orig) bb.bb_instructions ==>
  EVERY (origin_after_cleanup fn orig)
    (simplify_current_phi_block bb).bb_instructions
Proof
  mp_tac (GEN_ALL (Q.INST [`check` |-> `F`] (SPEC_ALL origin_cleanup_block_consistency))) >> simp[]
QED

Theorem origin_cleanup_blocks_consistency:
  EVERY (\bb. EVERY (origin_before_cleanup fn orig) bb.bb_instructions) bbs /\
  EVERY (\bb. EVERY (\i. check /\ i.inst_opcode <> PHI ==>
      !u v. MEM (Var u) i.inst_operands /\ MEM (Var v) i.inst_operands /\
            orig u = orig v ==> u = v) bb.bb_instructions) bbs ==>
  EVERY (\bb. EVERY (origin_after_cleanup fn orig) bb.bb_instructions)
    (simplify_current_phis_if enabled bbs) /\
  EVERY (\bb. EVERY (\i. check /\ i.inst_opcode <> PHI ==>
      !u v. MEM (Var u) i.inst_operands /\ MEM (Var v) i.inst_operands /\
            orig u = orig v ==> u = v) bb.bb_instructions) (simplify_current_phis_if enabled bbs)
Proof
  Cases_on `enabled` >> Cases_on `blocks_have_leading_phi bbs` >>
  asm_simp_tac bool_ss [simplify_current_phis_if_def, simplify_current_phis_def,
                       EVERY_MAP, GSYM EVERY_CONJ] >>
  match_mp_tac EVERY_MONOTONIC >> gen_tac >> simp_tac bool_ss [EVERY_CONJ] >>
  CONV_TAC (DEPTH_CONV ETA_CONV)
  >- ACCEPT_TAC (Q.INST [`bb` |-> `x`] origin_cleanup_block_consistency) >>
  strip_tac >> asm_rewrite_tac [] >>
  irule EVERY_MONOTONIC >> qexists_tac `origin_before_cleanup fn orig` >>
  simp[origin_before_after]
QED

Theorem origin_cleanup_blocks:
  EVERY (\bb. EVERY (origin_before_cleanup fn orig) bb.bb_instructions) bbs ==>
  EVERY (\bb. EVERY (origin_after_cleanup fn orig) bb.bb_instructions)
    (simplify_current_phis_if enabled bbs)
Proof
  mp_tac (GEN_ALL (Q.INST [`check` |-> `F`] (SPEC_ALL origin_cleanup_blocks_consistency))) >> simp[]
QED
