Theory functionInlinerSiteShape
Ancestors
  functionInlinerSiteInv functionInlinerSiteLayout functionInlinerOrigin
  functionInlinerWf functionInlinerDefs ptrDiscipline unitShapeDefs venomInst
  callLayoutDefs pointerConfinedDefs o1LowerDloadClosure venomWf
  list option rich_list arithmetic pred_set

Theorem inline_at_site_split:
  !fns reach callee site ist fns' ist'.
    inline_at_site reach callee site fns ist = (fns',ist') ==>
    (fns' = fns /\ ist' = ist) \/
    ?before caller caller' after.
      fns = before ++ caller::after /\
      fns' = before ++ caller'::after /\
      MEM caller.fn_name reach /\
      inline_one_site caller callee site ist = SOME (caller',ist')
Proof
  Induct >- simp[inline_at_site_def] >>
  rpt gen_tac >> simp[Once inline_at_site_def] >>
  Cases_on `if MEM h.fn_name reach then inline_one_site h callee site ist
            else NONE`
  >- (pairarg_tac >> simp[] >> strip_tac >> gvs[] >>
      first_x_assum (drule_then strip_assume_tac) >> simp[] >>
      rename1 `inline_one_site caller callee site ist = SOME (caller',ist')` >>
      disj2_tac >> qexistsl_tac [`h::before`, `caller`, `caller'`, `after`] >>
      simp[]) >>
  PairCases_on `x` >> strip_tac >> gvs[AllCaseEqs()] >>
  disj2_tac >> qexistsl_tac [`[]`, `h`, `x0`, `fns`] >> simp[]
QED

Theorem inline_call_site_retains_noninvoke[local]:
  b < LENGTH caller.fn_blocks /\
  i < LENGTH (EL b caller.fn_blocks).bb_instructions /\
  (EL i (EL b caller.fn_blocks).bb_instructions).inst_opcode = INVOKE /\
  MEM inst (fn_insts caller) /\ inst.inst_opcode <> INVOKE ==>
  MEM inst (fn_insts (SND (inline_call_site p ret n caller callee b i)))
Proof
  strip_tac >>
  `oEL b caller.fn_blocks = SOME (EL b caller.fn_blocks)` by simp[oEL_THM] >>
  drule inline_call_site_blocks >>
  disch_then (qspecl_then [`ret`, `p`, `n`, `i`, `callee`] assume_tac) >>
  fs[fn_insts_def, MEM_fn_insts_blocks_iff] >>
  rename1 `MEM bb caller.fn_blocks` >>
  simp[MEM_APPEND] >>
  qmatch_goalsub_abbrev_tac `LUPDATE moved b caller.fn_blocks` >>
  Cases_on `bb = EL b caller.fn_blocks` >> gvs[]
  >- (`MEM inst (TAKE i (EL b caller.fn_blocks).bb_instructions ++
                 [EL i (EL b caller.fn_blocks).bb_instructions] ++
                 DROP (SUC i) (EL b caller.fn_blocks).bb_instructions)` by
        asm_simp_tac bool_ss [TAKE_DROP_SUC] >>
      gvs[MEM_APPEND] >>
      TRY (qexists_tac `moved` >> simp[MEM_LUPDATE, Abbr `moved`] >> NO_TAC) >>
      qexists_tac `<|bb_label := ret;
        bb_instructions := DROP (SUC i) (EL b caller.fn_blocks).bb_instructions|>` >>
      simp[]) >>
  qexists_tac `bb` >> simp[] >>
  disj1_tac >> disj1_tac >>
  qpat_x_assum `MEM bb caller.fn_blocks` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  simp[MEM_LUPDATE] >> metis_tac[]
QED

Theorem fix_inline_phis_retains_nonphi[local]:
  MEM inst (fn_insts fn) /\ inst.inst_opcode <> PHI ==>
  MEM inst (fn_insts (fix_inline_phis old new ret fn))
Proof
  simp[fix_inline_phis_def, fn_insts_def, MEM_fn_insts_blocks_iff,
       MEM_MAP, PULL_EXISTS] >> rpt strip_tac >>
  rename1 `MEM bb fn.fn_blocks` >> qexists_tac `bb` >>
  Cases_on `MEM bb.bb_label (bb_succs ret)` >> gvs[MEM_MAP] >>
  qexists_tac `inst` >> simp[]
QED

Theorem inline_one_site_retains_dalloca[local]:
  inline_one_site caller callee site ist = SOME (caller',ist') /\
  MEM inst (fn_insts caller) /\ inst.inst_opcode = DALLOCA ==>
  MEM inst (fn_insts caller')
Proof
  Cases_on `find_invoke_site callee.fn_name site caller.fn_blocks 0` >>
  simp[inline_one_site_def, pairTheory.UNCURRY] >> PairCases_on `x` >>
  rename1 `find_invoke_site _ _ _ 0 = SOME (b,i)` >>
  drule find_invoke_site_indices >> drule find_invoke_site_signature >>
  simp[] >> rpt strip_tac >>
  qabbrev_tac `spliced = SND (inline_call_site
    (inline_prefix ist.is_inline_count)
    (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
    ist.is_next_inst_id caller callee b i)` >>
  `MEM inst (fn_insts spliced)` by
    (unabbrev_all_tac >> irule inline_call_site_retains_noninvoke >> simp[]) >>
  gvs[AllCaseEqs()] >> irule fix_inline_phis_retains_nonphi >> simp[]
QED

Theorem inline_at_site_has_dalloca:
  inline_at_site reach callee site C.ctx_functions ist = (fns,ist') /\
  ctx_has_dalloca C ==>
  ctx_has_dalloca (C with ctx_functions := fns)
Proof
  strip_tac >> drule inline_at_site_split >> strip_tac >>
  gvs[ctx_has_dalloca_def, EXISTS_MEM, MEM_APPEND] >>
  metis_tac[inline_one_site_retains_dalloca]
QED

Theorem inline_call_site_entry_length[local]:
  b < LENGTH caller.fn_blocks /\
  i < LENGTH (EL b caller.fn_blocks).bb_instructions ==>
  LENGTH (fn_entry_insts (SND (inline_call_site p ret n caller callee b i))) <=
  LENGTH (fn_entry_insts caller)
Proof
  Cases_on `caller.fn_blocks` >> simp[] >>
  Cases_on `b` >>
  simp[inline_call_site_def, oEL_THM, LUPDATE_def, pairTheory.UNCURRY,
       fn_entry_insts_def, entry_block_def, LENGTH_TAKE_EQ]
QED

Theorem fix_inline_phis_entry_length[local]:
  LENGTH (fn_entry_insts (fix_inline_phis old new ret fn)) =
  LENGTH (fn_entry_insts fn)
Proof
  Cases_on `fn.fn_blocks` >>
  simp[fix_inline_phis_def, fn_entry_insts_def, entry_block_def] >>
  CASE_TAC >> simp[]
QED

Theorem inline_one_site_entry_length:
  inline_one_site caller callee site ist = SOME (caller',ist') ==>
  LENGTH (fn_entry_insts caller') <= LENGTH (fn_entry_insts caller)
Proof
  Cases_on `find_invoke_site callee.fn_name site caller.fn_blocks 0` >>
  simp[inline_one_site_def, pairTheory.UNCURRY] >> PairCases_on `x` >>
  drule find_invoke_site_indices >> simp[] >> strip_tac >>
  Cases_on `lookup_block
    (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
    (SND (inline_call_site (inline_prefix ist.is_inline_count)
      (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
      ist.is_next_inst_id caller callee x0 x1)).fn_blocks` >>
  simp[] >> strip_tac >> gvs[fix_inline_phis_entry_length] >>
  irule inline_call_site_entry_length >> simp[]
QED

Theorem copy_phi_var_not_pointer[local]:
  !origin fn x.
    copy_phi_var origin fn x ==>
    (origin = GAS \/ origin = RETPC_PARAM) /\ fn_ptr_ok P fn ==>
    x NOTIN fn_pv P fn
Proof
  Induct_on `copy_phi_var` >> rw[] >> CCONTR_TAC >> gvs[] >>
  qpat_x_assum `fn_ptr_ok _ _`
    (strip_assume_tac o REWRITE_RULE [fn_ptr_ok_def]) >>
  qpat_x_assum `!inst v. MEM inst _ /\ MEM v inst.inst_outputs /\ _ ==> _`
    (drule_all_then strip_assume_tac) >>
  gvs[is_pointer_preserving_op_def] >>
  rename1 `MEM inst (fn_insts fn)` >>
  `?bb. MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions` by
    (fs[fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  fs[phi_pv_all_var_def, GSYM fn_pv_def] >> metis_tac[]
QED

Theorem inline_dalloca_not_opaque:
  fn_ptr_ok P fn /\ MEM inst (fn_insts fn) /\ inst_wf inst /\
  inst.inst_opcode = DALLOCA /\ MEM x inst.inst_outputs ==>
  ~gas_var fn x /\ ~retpc_var fn x
Proof
  strip_tac >>
  `inst_output inst = SOME x` by
    (fs[inst_wf_def] >> Cases_on `inst.inst_outputs` >>
     gvs[inst_output_def, LENGTH_EQ_NUM_compute]) >>
  `x IN ptr_roots P fn` by (simp[ptr_roots_def] >> metis_tac[]) >>
  `x IN fn_pv P fn` by metis_tac[ptr_roots_subset_fn_pv, SUBSET_DEF] >>
  simp[gas_var_def, retpc_var_def] >> metis_tac[copy_phi_var_not_pointer]
QED
