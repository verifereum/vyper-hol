Theory o2ScfgOpcodeAbsenceAlgebraic
Ancestors
  venomInst unitShapeDefs ctxLookupAgreeHelpers algebraicOptDefs
  algebraicOptCmpScanProofs algebraicOptMainShapeProofs passSharedDefs list rich_list alist pair

Overload opcode_absent[local] = ``\excluded is. EVERY (\i. i.inst_opcode <> excluded) is``
Overload blocks_opcode_absent[local] = ``\excluded bbs. EVERY (\bb. opcode_absent excluded bb.bb_instructions) bbs``

Theorem comparator_flip_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA \/
   excluded = ADDRESS \/ excluded = SIGNEXTEND \/
   MEM excluded [DALLOCA; CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2;
                 INVOKE; RET; DRET; RETFMP; SETFMP; GETFMP; DLOAD]) /\
  is_comparator op ==> flip_comparison_opcode op <> excluded
Proof
  Cases_on `op` >> rw[is_comparator_def, flip_comparison_opcode_def]
QED

Theorem offset_inst_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA \/
   excluded = ADDRESS \/ excluded = SIGNEXTEND \/ excluded = DALLOCA \/
   excluded = CALL \/ excluded = STATICCALL \/ excluded = DELEGATECALL \/
   excluded = CREATE \/ excluded = CREATE2 \/ excluded = INVOKE \/
   excluded = RET \/ excluded = DRET \/ excluded = RETFMP \/
   excluded = SETFMP \/ excluded = GETFMP \/ excluded = PHI) /\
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

Theorem post_flip_cmp_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA \/
   excluded = ADDRESS \/ excluded = SIGNEXTEND \/
   MEM excluded [DALLOCA; CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2;
                 INVOKE; RET; DRET; RETFMP; SETFMP; GETFMP; DLOAD]) /\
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


Theorem cmp_flip_scan_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA \/
   excluded = ADDRESS \/ excluded = SIGNEXTEND \/
   MEM excluded [DALLOCA; CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2;
                 INVOKE; RET; DRET; RETFMP; SETFMP; GETFMP; DLOAD]) /\
  ao_cmp_flip_scan dfg xs = (flips,removes,inserts) ==>
  !id op w orig. MEM (id,op,w,orig) flips ==> op <> excluded
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  drule_all ao_cmp_flip_scan_flip_origin >> strip_tac >>
  metis_tac[comparator_flip_opcode_absence]
QED

Theorem apply_flip_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA \/
   excluded = ADDRESS \/ excluded = SIGNEXTEND \/
   MEM excluded [DALLOCA; CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2;
                 INVOKE; RET; DRET; RETFMP; SETFMP; GETFMP; DLOAD]) /\
  (!id op w orig. MEM (id,op,w,orig) flips ==> op <> excluded) /\ i.inst_opcode <> excluded ==>
  opcode_absent excluded (ao_cmp_flip_apply_inst flips removes inserts i)
Proof
  simp[ao_cmp_flip_apply_inst_def] >> strip_tac >> rpt CASE_TAC >> gvs[] >>
  imp_res_tac ALOOKUP_MEM >> metis_tac[]
QED

Theorem ao_cmp_flip_dload_count:
  LENGTH (FILTER (\i. i.inst_opcode = DLOAD)
    (fn_insts (FST (ao_cmp_flip_function_supply dfg s out g)))) <=
  LENGTH (FILTER (\i. i.inst_opcode = DLOAD) (fn_insts g))
Proof
  Cases_on `ao_cmp_flip_function_supply dfg s out g` >>
  drule algebraicOptSsaCmpProofsTheory.ao_cmp_flip_function_supply_cases >>
  strip_tac >- gvs[] >>
  gvs[] >>
  rename1 `ao_cmp_flip_scan dfg out = (flips,removes,inserts)` >>
  rename1 `ao_name_inserts_supply s inserts = (named,_)` >>
  `!id op w orig. MEM (id,op,w,orig) flips ==> op <> DLOAD` by
    (mp_tac (Q.INST [`excluded` |-> `DLOAD`, `xs` |-> `out`]
       cmp_flip_scan_opcode_absence) >> simp[]) >>
  `!i. LENGTH (FILTER (\j. j.inst_opcode = DLOAD)
          (ao_cmp_flip_apply_inst flips removes named i)) <=
       LENGTH (FILTER (\j. j.inst_opcode = DLOAD) [i])` by
    (gen_tac >> Cases_on `i.inst_opcode = DLOAD`
     >- (simp[ao_cmp_flip_apply_inst_def] >> rpt CASE_TAC >> gvs[] >>
         IF_CASES_TAC >> simp[]) >>
     simp[FILTER_EQ_NIL] >> irule apply_flip_opcode_absence >> fs[]) >>
  `!xs. LENGTH (FILTER (\i. i.inst_opcode = DLOAD)
          (FLAT (MAP (ao_cmp_flip_apply_inst flips removes named) xs))) <=
        LENGTH (FILTER (\i. i.inst_opcode = DLOAD) xs)` by
    (Induct >> simp[FILTER_APPEND_DISTRIB] >> strip_tac >>
     qpat_x_assum `!i. LENGTH _ <= LENGTH _` (qspec_then `h` mp_tac) >>
     Cases_on `h.inst_opcode = DLOAD` >> fs[] >> decide_tac) >>
  simp[algebraicOptSsaCmpProofsTheory.ao_cmp_flip_apply_fn_insts]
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
