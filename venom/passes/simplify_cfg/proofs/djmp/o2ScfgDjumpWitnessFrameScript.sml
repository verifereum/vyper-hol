Theory o2ScfgDjumpWitnessFrame
Ancestors
  o2ScfgDjumpInvariantDefs o2ScfgDjumpWitnessSteps simplifyCfgStruct simplifyCfgDefs
  simplifyCfgChainDataflow simplifyCfgBypassDataflow cfgTransform venomInst
  venomWf venomExecProps simplifyCfgShape simplifyCfgWfssa list rich_list pred_set

Triviality same_djmp_last:
  lookup_block d g.fn_blocks = SOME bb /\
  lookup_block old_d f.fn_blocks = SOME old /\
  bb.bb_instructions <> [] /\ old.bb_instructions <> [] /\
  LAST bb.bb_instructions = LAST old.bb_instructions ==>
  bb_succs bb = bb_succs old /\
  (!l. djmp_lists g d l <=> djmp_lists f old_d l)
Proof
  Cases_on `bb.bb_instructions` >> Cases_on `old.bb_instructions` >>
  simp[bb_succs_def, djmp_lists_def]
QED

Theorem merge_djmp_origin:
  wf_function f /\ MEM a f.fn_blocks /\ MEM b f.fn_blocks /\
  can_merge_blocks f a b /\ is_djmp_block g d bb /\
  g = f with fn_blocks :=
    update_succ_phi_labels b.bb_label a.bb_label
      (replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label f.fn_blocks))
      (bb_succs (merge_blocks a b)) ==>
  ?old. is_djmp_block f old.bb_label old /\
    d = (if old.bb_label = b.bb_label then a.bb_label else old.bb_label) /\
    bb_succs bb = bb_succs old /\ (!l. djmp_lists g d l <=> djmp_lists f old.bb_label l)
Proof
  strip_tac >>
  `lookup_block d g.fn_blocks = SOME bb /\ bb.bb_instructions <> [] /\
    (LAST bb.bb_instructions).inst_opcode = DJMP` by fs[is_djmp_block_def] >>
  `MEM bb g.fn_blocks /\ d = bb.bb_label` by metis_tac[lookup_block_member_label] >>
  qabbrev_tac `mid = replace_block a.bb_label (merge_blocks a b)
    (remove_block b.bb_label f.fn_blocks)` >>
  `ALL_DISTINCT (MAP (\q. q.bb_label) mid)` by
    (simp[Abbr `mid`] >> irule chain_merge_base_labels >> fs[wf_function_def]) >>
  sg `?prebb. MEM prebb mid /\ prebb.bb_label = bb.bb_label /\
   prebb.bb_instructions <> [] /\ LAST bb.bb_instructions = LAST prebb.bb_instructions`
  >-
    (qpat_x_assum `MEM bb g.fn_blocks` mp_tac >> asm_rewrite_tac[] >>
     simp[update_succ_phi_labels_exact, MEM_MAP] >>
     disch_then (qx_choose_then `prior:basic_block` strip_assume_tac) >>
     qexists_tac `prior` >> Cases_on `MEM prior.bb_label (bb_succs (merge_blocks a b))` >>
     gvs[MAP_EQ_NIL, LAST_MAP] >>
     Cases_on `(LAST prior.bb_instructions).inst_opcode = PHI` >>
     gvs[subst_label_inst_def]) >>
  sg `?old. MEM old f.fn_blocks /\ old.bb_instructions <> [] /\
    bb.bb_label = (if old.bb_label = b.bb_label then a.bb_label else old.bb_label) /\
    LAST prebb.bb_instructions = LAST old.bb_instructions`
  >- (qpat_x_assum `MEM prebb mid` mp_tac >>
     simp[Abbr `mid`, replace_block_def, remove_block_def, MEM_MAP, MEM_FILTER] >>
     disch_then (qx_choose_then `src:basic_block` strip_assume_tac) >>
     Cases_on `src.bb_label = a.bb_label` >> gvs[merge_blocks_def]
     >- (qexists_tac `b` >>
         `b.bb_instructions <> []` by metis_tac[wf_function_def, bb_well_formed_def] >>
         Cases_on `b.bb_instructions` >> gvs[]) >>
     qexists_tac `prebb` >> metis_tac[wf_function_def, bb_well_formed_def]) >>
  `lookup_block old.bb_label f.fn_blocks = SOME old` by
    (irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
  qexists_tac `old` >> conj_tac >- fs[is_djmp_block_def] >>
  metis_tac[same_djmp_last]
QED

Triviality bypass_term_djmp_opcode:
  (canon_jnz_inst (subst_label_inst old new i)).inst_opcode = DJMP ==>
  i.inst_opcode = DJMP
Proof
  rpt strip_tac >> Cases_on `i.inst_opcode = DJMP` >> simp[] >>
  Cases_on `canon_jnz_inst (subst_label_inst old new i) = subst_label_inst old new i`
  >- fs[subst_label_inst_def] >>
  drule canon_jnz_inst_changed >> strip_tac >> gvs[]
QED

Theorem bypass_djmp_origin:
  wf_function f /\ lookup_block a.bb_label f.fn_blocks = SOME a /\
  ~is_djmp_block f a.bb_label a /\ is_djmp_block g d bb /\
  do_merge_jump f a b lm = SOME (g,lm') ==>
  ?old. is_djmp_block f d old /\ bb_succs bb = bb_succs old /\
    (!l. djmp_lists g d l <=> djmp_lists f d l)
Proof
  strip_tac >>
  `lookup_block d g.fn_blocks = SOME bb` by fs[is_djmp_block_def] >>
  `MEM bb g.fn_blocks /\ d = bb.bb_label` by metis_tac[lookup_block_member_label] >>
  drule_all do_merge_jump_block_map >>
  disch_then (qx_choose_then `old:basic_block` (qx_choose_then `target` strip_assume_tac)) >>
  `lookup_block old.bb_label f.fn_blocks = SOME old` by
    (irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
  `old.bb_instructions <> [] /\ is_terminator (LAST old.bb_instructions).inst_opcode` by
    metis_tac[wf_function_def, bb_well_formed_def] >>
  `bb.bb_instructions <> [] /\ (LAST bb.bb_instructions).inst_opcode = DJMP` by
    fs[is_djmp_block_def] >>
  sg `old.bb_label <> a.bb_label`
  >- (strip_tac >> `old = a` by gvs[] >> gvs[] >>
      Cases_on `target = a.bb_label` >>
      fs[is_djmp_block_def, LAST_MAP, update_phi_bypass_shape, combinTheory.I_DEF] >>
      metis_tac[bypass_term_djmp_opcode]) >>
  `LAST bb.bb_instructions = LAST old.bb_instructions` by
    (rw[LAST_MAP, update_phi_bypass_def] >> fs[is_terminator_def]) >>
  qexists_tac `old` >> conj_tac >- fs[is_djmp_block_def] >>
  metis_tac[same_djmp_last]
QED

Theorem merge_djmp_arity_coverage:
  wf_function f /\ MEM a f.fn_blocks /\ MEM b f.fn_blocks /\ can_merge_blocks f a b /\
  (!d bb. is_djmp_block f d bb ==> 2 <= LENGTH (bb_succs bb)) /\
  (!d bb l. is_djmp_block f d bb /\ LENGTH (bb_succs bb) = 2 /\ djmp_lists f d l ==> l IN P) /\
  (!d. ~djmp_lists f d b.bb_label) /\
  g = f with fn_blocks :=
    update_succ_phi_labels b.bb_label a.bb_label
      (replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label f.fn_blocks))
      (bb_succs (merge_blocks a b)) ==>
  (!d bb. is_djmp_block g d bb ==> 2 <= LENGTH (bb_succs bb)) /\
  (!d bb l. is_djmp_block g d bb /\ LENGTH (bb_succs bb) = 2 /\ djmp_lists g d l ==>
     l IN IMAGE (\l. if l = b.bb_label then a.bb_label else l) P)
Proof
  strip_tac >> conj_tac >> rpt strip_tac >>
  drule_all merge_djmp_origin >> strip_tac
  >- metis_tac[] >>
  simp[IN_IMAGE] >> qexists_tac `l` >> metis_tac[]
QED

Theorem bypass_djmp_arity_coverage:
  wf_function f /\ lookup_block a.bb_label f.fn_blocks = SOME a /\
  ~is_djmp_block f a.bb_label a /\ do_merge_jump f a b lm = SOME (g,lm') /\
  (!d bb. is_djmp_block f d bb ==> 2 <= LENGTH (bb_succs bb)) /\
  (!d bb l. is_djmp_block f d bb /\ LENGTH (bb_succs bb) = 2 /\ djmp_lists f d l ==> l IN P) ==>
  (!d bb. is_djmp_block g d bb ==> 2 <= LENGTH (bb_succs bb)) /\
  (!d bb l. is_djmp_block g d bb /\ LENGTH (bb_succs bb) = 2 /\ djmp_lists g d l ==> l IN P)
Proof
  strip_tac >> conj_tac >> rpt strip_tac >>
  drule_all bypass_djmp_origin >> strip_tac >> metis_tac[]
QED
