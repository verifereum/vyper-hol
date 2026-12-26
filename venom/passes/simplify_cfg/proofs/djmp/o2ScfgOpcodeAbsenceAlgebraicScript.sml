Theory o2ScfgOpcodeAbsenceAlgebraic
Ancestors
  venomInst unitShapeDefs ctxLookupAgreeHelpers algebraicOptDefs
  algebraicOptCmpScanProofs algebraicOptMainShapeProofs passSharedDefs list rich_list alist pair

Overload opcode_absent[local] = ``\excluded is. EVERY (\i. i.inst_opcode <> excluded) is``
Overload blocks_opcode_absent[local] = ``\excluded bbs. EVERY (\bb. opcode_absent excluded bb.bb_instructions) bbs``

Triviality comparator_flip_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA \/ excluded = ADDRESS \/ excluded = SIGNEXTEND) /\
  is_comparator op ==> flip_comparison_opcode op <> excluded
Proof
  Cases_on `op` >> rw[is_comparator_def, flip_comparison_opcode_def]
QED

Triviality offset_inst_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA \/ excluded = ADDRESS \/ excluded = SIGNEXTEND) /\
  i.inst_opcode <> excluded ==> (ao_handle_offset_inst i).inst_opcode <> excluded
Proof
  rw[ao_handle_offset_inst_def] >> rpt CASE_TAC >> gvs[]
QED

Triviality pre_flip_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA \/ excluded = ADDRESS \/ excluded = SIGNEXTEND) /\
  i.inst_opcode <> excluded ==> (ao_pre_flip_inst i).inst_opcode <> excluded
Proof
  rw[ao_pre_flip_inst_def] >> rpt CASE_TAC >>
  fs[comparator_flip_opcode_absence]
QED

Triviality post_flip_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA \/ excluded = ADDRESS \/ excluded = SIGNEXTEND) /\
  i.inst_opcode <> excluded ==> (ao_post_flip_inst i).inst_opcode <> excluded
Proof
  rw[ao_post_flip_inst_def] >> rpt CASE_TAC >> gvs[]
QED

Triviality post_flip_cmp_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA \/ excluded = ADDRESS \/ excluded = SIGNEXTEND) /\
  i.inst_opcode <> excluded ==> (ao_post_flip_cmp_inst i).inst_opcode <> excluded
Proof
  rw[ao_post_flip_cmp_inst_def] >> rpt CASE_TAC >>
  fs[comparator_flip_opcode_absence]
QED

Triviality post_flip_result_opcode_absence:
  !is. (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA \/ excluded = ADDRESS \/ excluded = SIGNEXTEND) /\ opcode_absent excluded is ==> opcode_absent excluded (ao_post_flip_result is)
Proof
  recInduct ao_post_flip_result_ind >> simp[ao_post_flip_result_def, SF CONJ_ss] >>
  rw[] >> fs[post_flip_opcode_absence] >> metis_tac[post_flip_opcode_absence]
QED

Triviality opt_producer_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA \/ excluded = ADDRESS \/ excluded = SIGNEXTEND) /\
  i.inst_opcode <> excluded /\ ao_opt_producer dfg i = SOME is ==> opcode_absent excluded is
Proof
  simp[ao_opt_producer_def] >> rpt CASE_TAC >> rw[] >> simp[]
QED

Triviality opt_scalar_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA \/ excluded = ADDRESS \/ excluded = SIGNEXTEND) /\
  i.inst_opcode <> excluded ==>
  opcode_absent excluded (ao_opt_shift i) /\ opcode_absent excluded (ao_opt_signextend ra lbl idx i) /\
  opcode_absent excluded (ao_opt_exp i) /\ opcode_absent excluded (ao_opt_addsub i) /\ opcode_absent excluded (ao_opt_and i) /\
  opcode_absent excluded (ao_opt_muldiv i) /\ opcode_absent excluded (ao_opt_or dfg i) /\ opcode_absent excluded (ao_opt_eq dfg fr i)
Proof
  rw[ao_opt_shift_def, ao_opt_signextend_def, ao_opt_exp_def, ao_opt_addsub_def, ao_opt_and_def,
       ao_opt_muldiv_def, ao_opt_or_def, ao_opt_eq_def] >>
  rpt CASE_TAC >> gvs[] >> rpt (pairarg_tac >> gvs[])
QED

Triviality opt_cmp_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA \/ excluded = ADDRESS \/ excluded = SIGNEXTEND) /\
  i.inst_opcode <> excluded ==> opcode_absent excluded (ao_opt_comparator dfg ra lbl idx fr i)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> simp[ao_opt_comparator_def] >>
  Cases_on `i.inst_operands` >> simp[] >>
  Cases_on `t` >> simp[] >> Cases_on `t'` >> simp[] >>
  IF_CASES_TAC >> simp[] >>
  Cases_on `ao_opt_cmp_range ra lbl idx i (i.inst_opcode = GT \/ i.inst_opcode = SGT)
      (i.inst_opcode = SGT \/ i.inst_opcode = SLT)` >> fs[] >>
  pairarg_tac >> simp[] >>
  Cases_on `fr "iz"` >> Cases_on `fr "not"` >> Cases_on `fr "xor"` >>
  simp[ao_cmp_prefer_iz_zero_def, ao_cmp_prefer_iz_max_def, ao_cmp_prefer_iz_general_def] >>
  rpt (IF_CASES_TAC >> gvs[]) >> gvs[]
QED

Triviality peephole_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA \/ excluded = ADDRESS \/ excluded = SIGNEXTEND) /\
  i.inst_opcode <> excluded ==> opcode_absent excluded (ao_peephole_inst dfg ra lbl idx fr i)
Proof
  strip_tac >> simp[ao_peephole_inst_def] >>
  rpt IF_CASES_TAC >> gvs[opt_scalar_opcode_absence, opt_cmp_opcode_absence]
QED

Theorem transform_inst_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA \/ excluded = ADDRESS \/ excluded = SIGNEXTEND) /\
  i.inst_opcode <> excluded ==> opcode_absent excluded (ao_transform_inst dfg ra lbl idx targets fr i)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> simp[ao_transform_inst_def] >>
  qabbrev_tac `i0 = ao_resolve_iszero_inst targets i` >>
  `i0.inst_opcode <> excluded` by gvs[Abbr `i0`, ao_resolve_iszero_inst_def] >>
  rpt IF_CASES_TAC >> simp[] >> CASE_TAC >> simp[] >>
  irule post_flip_result_opcode_absence >>
  metis_tac[opt_producer_opcode_absence, peephole_opcode_absence, pre_flip_opcode_absence]
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  Induct >> simp[ao_transform_insts_supply_def] >> rpt strip_tac >>
  Cases_on `ao_alloc_fresh s` >>
  rename1 `ao_alloc_fresh s = (fr,s1)` >>
  Cases_on `ao_transform_insts_supply dfg ra lbl targets s1 (SUC idx) is` >>
  gvs[EVERY_APPEND] >> metis_tac[transform_inst_opcode_absence, FST]
QED
*)
(* TO DELETE - it is stated over a removed definition.
Triviality block_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA) /\
  opcode_absent excluded bb.bb_instructions ==>
  opcode_absent excluded (FST (ao_transform_block_supply dfg ra targets s bb)).bb_instructions
Proof
  simp[ao_transform_block_supply_def] >> CASE_TAC >> simp[] >>
  metis_tac[sequence_opcode_absence, FST]
QED
*)

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  Induct >> simp[ao_transform_blocks_supply_def] >> rpt strip_tac >>
  Cases_on `ao_transform_block_supply dfg ra targets s h` >>
  rename1 `ao_transform_block_supply dfg ra targets s h = (bb,s1)` >>
  Cases_on `ao_transform_blocks_supply dfg ra targets s1 bbs` >>
  gvs[] >> metis_tac[block_opcode_absence, FST]
QED
*)
Theorem cmp_flip_scan_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA \/ excluded = ADDRESS \/ excluded = SIGNEXTEND) /\
  ao_cmp_flip_scan dfg xs = (flips,removes,inserts) ==>
  !id op w orig. MEM (id,op,w,orig) flips ==> op <> excluded
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  drule_all ao_cmp_flip_scan_flip_origin >> strip_tac >>
  metis_tac[comparator_flip_opcode_absence]
QED

Theorem apply_flip_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA \/ excluded = ADDRESS \/ excluded = SIGNEXTEND) /\
  (!id op w orig. MEM (id,op,w,orig) flips ==> op <> excluded) /\ i.inst_opcode <> excluded ==>
  opcode_absent excluded (ao_cmp_flip_apply_inst flips removes inserts i)
Proof
  simp[ao_cmp_flip_apply_inst_def] >> strip_tac >> rpt CASE_TAC >> gvs[] >>
  imp_res_tac ALOOKUP_MEM >> metis_tac[]
QED

Triviality blocks_opcode_absence_supply:
  !ps fn s.
    (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA) /\
    blocks_opcode_absent excluded fn.fn_blocks ==>
    blocks_opcode_absent excluded
      (FST (FOLDL (ao_visit ra targets) (fn,s) ps)).fn_blocks
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `FOLDL (ao_visit ra targets) (fn,s) ps` >> simp[] >>
  rename1 `FOLDL (ao_visit ra targets) (fn,s) ps = (fn1,s1)` >>
  mp_tac (BETA_RULE (Q.INST [`P` |-> `\i. i.inst_opcode <> excluded`,
    `fn'` |-> `fn1`, `s'` |-> `s1`] ao_transform_blocks_supply_every)) >>
  impl_tac
  >- (rpt conj_tac
      >- (rpt strip_tac >> irule transform_inst_opcode_absence >> metis_tac[])
      >- (rpt strip_tac >> irule apply_flip_opcode_absence >> metis_tac[cmp_flip_scan_opcode_absence])
      >- (fs[EVERY_MEM, fn_insts_def, MEM_fn_insts_blocks_iff] >> rpt strip_tac >> res_tac >> gvs[])
      >> first_assum ACCEPT_TAC) >>
  fs[EVERY_MEM, fn_insts_def, MEM_fn_insts_blocks_iff] >> rpt strip_tac >> res_tac >> gvs[]
QED

(* The scan's own flips never carry an excluded opcode. *)
(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  simp[ao_cmp_flip_function_supply_def] >> pairarg_tac >> simp[] >>
  IF_CASES_TAC >> simp[SF CONJ_ss] >>
  Cases_on `ao_name_inserts_supply s inserts` >> simp[] >>
  disch_then (map_every assume_tac o CONJUNCTS) >> gvs[ao_cmp_flip_apply_fn_def] >>
  `!id op w orig. MEM (id,op,w,orig) flips ==> op <> MEMTOP /\ op <> DJMP /\ op <> ALLOCA` by
    (rpt strip_tac >> drule_all ao_cmp_flip_scan_flip_origin >>
     strip_tac >> metis_tac[comparator_flip_opcode_absence]) >>
  gvs[EVERY_FLAT, EVERY_MAP, combinTheory.o_DEF] >>
  simp[Once EVERY_MEM] >> rpt strip_tac >>
  gvs[EVERY_MEM] >> metis_tac[apply_flip_opcode_absence, REWRITE_RULE [EVERY_MEM] apply_flip_opcode_absence]
QED
*)
(* PARKED FOR A TYPECHECK ONLY
Proof
  simp[ao_transform_function_supply_def, fn_insts_def, fn_insts_EVERY_block, AllCaseEqs()] >>
  rpt strip_tac >>
  qmatch_asmsub_abbrev_tac `ao_transform_blocks_supply _ _ _ _ bbs0` >>
  `blocks_opcode_absent excluded bbs0` by
    (fs[Abbr `bbs0`, EVERY_MAP, combinTheory.o_DEF, EVERY_MEM, MEM_MAP] >>
     metis_tac[offset_inst_opcode_absence]) >>
  `blocks_opcode_absent excluded bbs` by
    metis_tac[blocks_opcode_absence_supply, FST] >>
  rename1 `ao_cmp_flip_function_supply _ _ (f with fn_blocks := bbs) = (fn2,s')` >>
  `blocks_opcode_absent excluded fn2.fn_blocks` by
    (irule cmp_flip_supply_opcode_absence >> simp[] >>
     qexistsl_tac [`dfg_build_function (f with fn_blocks := bbs)`,
       `f with fn_blocks := bbs`, `s1`, `s'`] >> gvs[]) >>
  gvs[ao_post_flip_cmp_function_def, EVERY_MAP, combinTheory.o_DEF, EVERY_MEM, MEM_MAP] >>
  rpt strip_tac >> gvs[MEM_MAP] >> metis_tac[post_flip_cmp_opcode_absence]
QED
*)
Theorem scfg_opcode_absence_algebraic:
  MEM excluded [MEMTOP; DJMP; ALLOCA] /\
  opcode_absent excluded (fn_insts f) /\ ao_transform_function_supply s f = (g,s') ==>
  opcode_absent excluded (fn_insts g)
Proof
  strip_tac >> qpat_x_assum `ao_transform_function_supply _ _ = _` mp_tac >>
  simp[ao_transform_function_supply_def] >>
  qabbrev_tac `f0 = f with fn_blocks := MAP (\bb. bb with bb_instructions :=
    MAP ao_handle_offset_inst bb.bb_instructions) f.fn_blocks` >>
  Cases_on `FOLDL (ao_visit (range_analyze f) (ao_compute_fn_iszero_targets f0))
    (f0,s) (ao_places f0)` >> simp[] >> strip_tac >>
  `blocks_opcode_absent excluded f0.fn_blocks` by
    (simp[Abbr `f0`, EVERY_MAP, combinTheory.o_DEF, EVERY_MEM] >>
     gvs[MEM, EVERY_MEM, MEM_MAP, PULL_EXISTS, fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[offset_inst_opcode_absence]) >>
  mp_tac (Q.SPECL [`ao_places f0`,`f0`,`s`] (Q.INST [`ra` |-> `range_analyze f`,
    `targets` |-> `ao_compute_fn_iszero_targets f0`] blocks_opcode_absence_supply)) >>
  gvs[MEM, algebraicOptSsaCmpProofsTheory.ao_post_cmp_function_insts, EVERY_MAP, combinTheory.o_DEF] >>
  fs[EVERY_MEM, fn_insts_def, MEM_fn_insts_blocks_iff] >>
  metis_tac[post_flip_cmp_opcode_absence]
QED
