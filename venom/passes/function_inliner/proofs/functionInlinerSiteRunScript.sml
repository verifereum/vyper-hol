Theory functionInlinerSiteRun
Ancestors
  functionInlinerSiteRel functionInlinerSiteStep functionInlinerSiteCall
  frameRelocationCleanValueSteps frameRelocationScalarSteps
  o1LowerDloadRangeTransport
  o1LowerDloadJointRelation o1LowerDloadRelocationKernel o1LowerDloadShared o1PassContract functionInlinerSiteInv
  o1ContractSimplifyCfgSrcFrame lowerDloadConfiguredOrigins contextCodegenRel
  functionInlinerPhiTransport functionInlinerSiteLayout
  ptrDiscipline list rich_list venomExecSemantics venomExecProofs venomState
  venomInst words frameRelocationDemand frameFiniteExecution returndataForwardReadback
  venomInstProps
  frameExecutionPrefix frameInvokeReturn lowerDloadPtrRawReachable venomInstProofs passSimulationDefs
  contextRawReachable allocaCacheProps allocaFrontierBound lowerDloadFrontier
  venomMemProofs vyperCompiler
  ctxLookupAgree ctxLookupAgreeHelpers fcgCorrectnessProof frameRawProjection
  o1ContractSimplifyCfg o1PassLift frameDecoratedEndpoints
  cfgTransform frameFiniteControl frameFiniteJointTrace frameFiniteJointDecoration
  frameJointTransition frameJointRevert frameDecorationComplete o1LowerDloadRootEntry
  o1LowerDloadOccurrence occurrenceGeometry o1LowerDloadStackFrontier
  o1LowerDloadHaltResult o1LowerDloadGhost o1LowerDloadJointScalar
  functionInlinerContract venomWf finite_map pred_set frameRelocationPhi
  ptrPhiUpdate simplifyCfgFragments functionInlinerOrigin functionInlinerDefs
  functionInlinerWf arithmetic string indexedLists stackPlanTypes unitShapeDefs codegenRel

Theorem inl_site_context_lookup:
  !fns fns' ist'.
    inline_at_site reach callee id fns ist = (fns',ist') /\
    ALL_DISTINCT (MAP (\fn. fn.fn_name) fns) ==>
    fns' = fns /\ ist' = ist \/
    ?caller caller'. MEM caller.fn_name reach /\
      inline_one_site caller callee id ist = SOME (caller',ist') /\
      lookup_function caller.fn_name fns = SOME caller /\
      caller'.fn_name = caller.fn_name /\
      !nm. lookup_function nm fns' =
        if nm = caller.fn_name then SOME caller' else lookup_function nm fns
Proof
  Induct >> simp[inline_at_site_def] >> rpt gen_tac >> strip_tac >>
  Cases_on `if MEM h.fn_name reach then inline_one_site h callee id ist else NONE`
  >- (Cases_on `inline_at_site reach callee id fns ist` >>
      qpat_x_assum `(case _ of NONE => _ | SOME _ => _) = _` mp_tac >>
      simp[pairTheory.UNCURRY] >> strip_tac >> gvs[] >>
      disj2_tac >> qexistsl_tac [`caller`, `caller'`] >>
      `h.fn_name <> caller.fn_name` by metis_tac[lookup_function_mem] >>
      rw[lookup_function_def, FIND_thm] >> fs[lookup_function_def] >> metis_tac[]) >>
  PairCases_on `x` >>
  `MEM h.fn_name reach /\ inline_one_site h callee id ist = SOME (x0,x1)` by
    gvs[AllCaseEqs()] >>
  gvs[] >> drule inline_one_site_name >> strip_tac >>
  disj2_tac >> qexists_tac `h` >> simp[lookup_function_def, FIND_thm] >>
  metis_tac[]
QED

Theorem inl_site_fetch_nonphi:
  inline_one_site caller callee site_id ist = SOME (fn',ist') /\
  find_invoke_site callee.fn_name site_id caller.fn_blocks 0 = SOME (b,i) /\
  oEL b caller.fn_blocks = SOME source_bb /\
  p = inline_prefix ist.is_inline_count /\ r = return_block_label p ist.is_label_counter /\
  ~MEM r (fn_labels caller) /\
  lookup_block lbl (SND (inline_call_site p r ist.is_next_inst_id caller callee b i)).fn_blocks =
    SOME raw /\ get_instruction raw k = SOME inst /\ inst.inst_opcode <> PHI ==>
  ?bb. lookup_block lbl fn'.fn_blocks = SOME bb /\ get_instruction bb k = SOME inst
Proof
  strip_tac >>
  `lookup_block r (SND (inline_call_site p r ist.is_next_inst_id caller callee b i)).fn_blocks =
   SOME <|bb_label := r; bb_instructions := DROP (SUC i) source_bb.bb_instructions|>` by
    (irule inline_call_site_lookup_return >> simp[]) >>
  fs[oEL_THM] >>
  qpat_x_assum `inline_one_site caller callee site_id ist = SOME (fn',ist')` mp_tac >>
  simp[inline_one_site_def, pairTheory.UNCURRY, inline_fix_phis_lookup] >>
  strip_tac >> gvs[inline_fix_phis_lookup] >>
  fs[get_instruction_def, AllCaseEqs()] >>
  IF_CASES_TAC >> simp[EL_MAP]
QED

Triviality inl_site_raw_call_block:
  oEL b caller.fn_blocks = SOME source /\ ALL_DISTINCT (fn_labels caller) ==>
  lookup_block source.bb_label (SND (inline_call_site p r n caller callee b i)).fn_blocks =
  SOME (source with bb_instructions := TAKE i source.bb_instructions ++
    [<|inst_id := n; inst_opcode := JMP;
       inst_operands := [Label (case (clone_function p callee).fn_blocks of
         [] => "" | eb::_ => eb.bb_label)]; inst_outputs := []|>])
Proof
  strip_tac >> drule inline_call_site_lookup_call >>
  disch_then (qspecl_then [`r`, `p`, `n`, `i`, `callee`] (fn th => PURE_REWRITE_TAC [th])) >>
  Cases_on `lookup_block source.bb_label (TAKE b caller.fn_blocks)` >> simp[] >>
  drule_all lookup_block_label >> strip_tac >>
  drule lookup_block_MEM >> strip_tac >> fs[oEL_THM, MEM_EL] >>
  `n' < b /\ EL n' caller.fn_blocks = x` by fs[LENGTH_TAKE_EQ, EL_TAKE] >>
  `n' < LENGTH caller.fn_blocks` by decide_tac >>
  qpat_x_assum `ALL_DISTINCT (fn_labels caller)`
    (mp_tac o REWRITE_RULE [fn_labels_def, EL_ALL_DISTINCT_EL_EQ]) >>
  disch_then (qspecl_then [`n'`, `b`] mp_tac) >>
  simp_tac (srw_ss()) [EL_MAP, ASSUME ``n' < LENGTH caller.fn_blocks``,
    ASSUME ``b < LENGTH caller.fn_blocks``, ASSUME ``EL n' caller.fn_blocks = x``,
    ASSUME ``EL b caller.fn_blocks = source``, ASSUME ``x.bb_label = source.bb_label``] >>
  strip_tac >> fs[]
QED

Theorem inl_site_caller_fetch:
  inline_one_site caller callee site_id ist = SOME (fn',ist') /\
  find_invoke_site callee.fn_name site_id caller.fn_blocks 0 = SOME (b,i) /\
  oEL b caller.fn_blocks = SOME source /\ ALL_DISTINCT (fn_labels caller) /\
  p = inline_prefix ist.is_inline_count /\ r = return_block_label p ist.is_label_counter /\
  ~MEM r (fn_labels caller) /\ i < LENGTH source.bb_instructions /\
  lookup_block l caller.fn_blocks = SOME bb /\ get_instruction bb k = SOME inst /\
  inst.inst_opcode <> PHI /\ (l = source.bb_label ==> k <> i) ==>
  let after_call = (l = source.bb_label /\ i < k) in
  ?tb. lookup_block (if after_call then r else l) fn'.fn_blocks = SOME tb /\
       get_instruction tb (if after_call then k - SUC i else k) = SOME inst
Proof
  simp_tac (srw_ss()) [LET_THM] >> strip_tac >>
  Cases_on `l = source.bb_label`
  >- (`lookup_block source.bb_label caller.fn_blocks = SOME source` by
       (irule MEM_lookup_block >> fs[oEL_THM, fn_labels_def] >> metis_tac[EL_MEM]) >>
      `bb = source` by metis_tac[optionTheory.SOME_11] >>
      `k < LENGTH source.bb_instructions /\ EL k source.bb_instructions = inst` by
        gvs[get_instruction_def, AllCaseEqs()] >>
      Cases_on `i < k`
      >- (simp_tac (srw_ss()) [ASSUME ``l = source.bb_label``, ASSUME ``i < k``] >>
          qabbrev_tac `ret = <|bb_label := r;
                                bb_instructions := DROP (SUC i) source.bb_instructions|>` >>
          `lookup_block r (SND (inline_call_site p r ist.is_next_inst_id caller callee b i)).fn_blocks =
           SOME ret` by (simp_tac (srw_ss()) [Abbr`ret`] >> metis_tac[inline_call_site_lookup_return]) >>
          `get_instruction ret (k - SUC i) = SOME inst` by
            (`k - SUC i < LENGTH source.bb_instructions - SUC i /\ SUC i + (k - SUC i) = k`
               by decide_tac >> simp[Abbr`ret`, get_instruction_def, EL_DROP]) >>
          irule inl_site_fetch_nonphi >> metis_tac[]) >>
      simp_tac (srw_ss()) [ASSUME ``l = source.bb_label``, ASSUME ``~(i < k)``] >>
      qabbrev_tac `raw = source with bb_instructions := TAKE i source.bb_instructions ++
        [<|inst_id := ist.is_next_inst_id; inst_opcode := JMP;
           inst_operands := [Label (case (clone_function p callee).fn_blocks of
             [] => "" | eb::_ => eb.bb_label)]; inst_outputs := []|>]` >>
      `lookup_block l (SND (inline_call_site p r ist.is_next_inst_id caller callee b i)).fn_blocks =
       SOME raw` by (simp_tac (srw_ss()) [Abbr`raw`] >> metis_tac[inl_site_raw_call_block]) >>
      `k < i` by (res_tac >> decide_tac) >>
      `get_instruction raw k = SOME inst` by
        simp[Abbr`raw`, get_instruction_def, LENGTH_TAKE_EQ, EL_APPEND1, EL_TAKE] >>
      irule inl_site_fetch_nonphi >> metis_tac[]) >>
  simp_tac (srw_ss()) [ASSUME ``l <> source.bb_label``] >>
  drule_all inline_call_site_lookup_other >>
  disch_then (qspecl_then [`r`, `p`, `ist.is_next_inst_id`, `i`, `callee`] assume_tac) >>
  irule inl_site_fetch_nonphi >> metis_tac[]
QED

Theorem inl_site_invoke_fetch:
  inline_one_site caller callee site_id ist = SOME (fn',ist') /\
  find_invoke_site callee.fn_name site_id caller.fn_blocks 0 = SOME (b,i) /\
  oEL b caller.fn_blocks = SOME source /\ ALL_DISTINCT (fn_labels caller) /\
  p = inline_prefix ist.is_inline_count /\ r = return_block_label p ist.is_label_counter /\
  ~MEM r (fn_labels caller) /\ i <= LENGTH source.bb_instructions /\
  fn_entry_label callee = SOME entry ==>
  ?bb jmp. lookup_block source.bb_label fn'.fn_blocks = SOME bb /\
           get_instruction bb i = SOME jmp /\ jmp.inst_opcode = JMP /\
           jmp.inst_operands = [Label (STRCAT p entry)]
Proof
  strip_tac >>
  qabbrev_tac `jmp = <|inst_id := ist.is_next_inst_id; inst_opcode := JMP;
                        inst_operands := [Label (STRCAT p entry)]; inst_outputs := []|>` >>
  `case (clone_function p callee).fn_blocks of
     [] => F | eb::_ => eb.bb_label = STRCAT p entry` by
    (Cases_on `callee.fn_blocks` >>
     gvs[fn_entry_label_def, entry_block_def, clone_function_def, clone_basic_block_def]) >>
  qabbrev_tac `raw = source with bb_instructions := TAKE i source.bb_instructions ++ [jmp]` >>
  `lookup_block source.bb_label
    (SND (inline_call_site p r ist.is_next_inst_id caller callee b i)).fn_blocks = SOME raw` by
    (drule_all inl_site_raw_call_block >>
     disch_then (qspecl_then [`r`, `p`, `ist.is_next_inst_id`, `i`, `callee`] mp_tac) >>
     Cases_on `(clone_function p callee).fn_blocks` >> gvs[Abbr`raw`, Abbr`jmp`]) >>
  `get_instruction raw i = SOME jmp` by
    simp[Abbr`raw`, get_instruction_def, LENGTH_TAKE_EQ, EL_APPEND2] >>
  `jmp.inst_opcode = JMP /\ jmp.inst_operands = [Label (STRCAT p entry)]` by simp[Abbr`jmp`] >>
  `?bb. lookup_block source.bb_label fn'.fn_blocks = SOME bb /\
        get_instruction bb i = SOME jmp` by
     (irule inl_site_fetch_nonphi >> conj_tac >- simp[] >> metis_tac[]) >>
  metis_tac[]
QED

Definition inl_caller_pc_def:
  inl_caller_pc split idx ret s t <=>
    let after_call = (s.vs_current_bb = split /\ idx < s.vs_inst_idx)
    in t.vs_current_bb = (if after_call then ret else s.vs_current_bb) /\
       t.vs_inst_idx = (if after_call then s.vs_inst_idx - SUC idx else s.vs_inst_idx)
End

Theorem inl_site_caller_active:
  inline_one_site caller callee site_id ist = SOME (fn',ist') /\
  find_invoke_site callee.fn_name site_id caller.fn_blocks 0 = SOME (b,i) /\
  oEL b caller.fn_blocks = SOME source /\ ALL_DISTINCT (fn_labels caller) /\
  p = inline_prefix ist.is_inline_count /\ r = return_block_label p ist.is_label_counter /\
  ~MEM r (fn_labels caller) /\ i < LENGTH source.bb_instructions /\
  fn_entry_label callee = SOME lbl /\
  active_inst caller inst s /\ inst.inst_opcode <> PHI /\
  inl_caller_pc source.bb_label i r s t ==>
  ?j. active_inst fn' j t /\
    (if s.vs_current_bb = source.bb_label /\ s.vs_inst_idx = i then
       j.inst_opcode = JMP /\ j.inst_operands = [Label (STRCAT p lbl)]
     else j = inst)
Proof
  strip_tac >>
  qpat_x_assum `inl_caller_pc _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_caller_pc_def, LET_THM]) >>
  Cases_on `s.vs_current_bb = source.bb_label /\ s.vs_inst_idx = i`
  >- (mp_tac (Q.INST [`entry` |-> `lbl`] (SPEC_ALL inl_site_invoke_fetch)) >>
      impl_tac >- simp[] >>
      simp_tac (srw_ss()) [] >> strip_tac >>
      qexists_tac `jmp` >> simp[] >>
      irule contextCodegenRelPropsTheory.lookup_instruction_active >> qexists_tac `bb` >> fs[]) >>
  drule_all active_inst_block_lookup >> strip_tac >>
  rename1 `lookup_block s.vs_current_bb caller.fn_blocks = SOME bb` >>
  mp_tac (Q.INST [`l` |-> `s.vs_current_bb`, `k` |-> `s.vs_inst_idx`]
    (SPEC_ALL inl_site_caller_fetch)) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
  simp_tac (srw_ss()) [LET_THM] >> strip_tac >>
  qexists_tac `inst` >> simp[] >>
  irule contextCodegenRelPropsTheory.lookup_instruction_active >> metis_tac[]
QED

Theorem inl_caller_pc_next:
  inl_caller_pc split idx ret s t /\
  ~(s.vs_current_bb = split /\ s.vs_inst_idx = idx) ==>
  inl_caller_pc split idx ret (next_inst s) (next_inst t)
Proof
  simp[inl_caller_pc_def, LET_THM, next_inst_def] >>
  rpt strip_tac >> Cases_on `s.vs_current_bb = split` >>
  Cases_on `idx < s.vs_inst_idx` >> gvs[] >> decide_tac
QED

Theorem inl_site_caller_next:
  inline_one_site caller callee site_id ist = SOME (fn',ist') /\
  find_invoke_site callee.fn_name site_id caller.fn_blocks 0 = SOME (b,i) /\
  oEL b caller.fn_blocks = SOME source /\ ALL_DISTINCT (fn_labels caller) /\
  p = inline_prefix ist.is_inline_count /\ r = return_block_label p ist.is_label_counter /\
  ~MEM r (fn_labels caller) /\ i < LENGTH source.bb_instructions /\
  fn_entry_label callee = SOME lbl /\
  inl_caller_pc source.bb_label i r s t /\
  ~(s.vs_current_bb = source.bb_label /\ s.vs_inst_idx = i) /\
  execution_prefix C' fn' entry inst t /\ ~is_terminator inst.inst_opcode /\
  step_inst fuel C inst s = OK sp /\ step_inst fuel' C' inst t = OK tp /\
  active_inst caller next (sp with vs_inst_idx := SUC s.vs_inst_idx) /\
  next.inst_opcode <> PHI ==>
  ?j. execution_prefix C' fn' entry j (tp with vs_inst_idx := SUC t.vs_inst_idx) /\
      inl_caller_pc source.bb_label i r
        (sp with vs_inst_idx := SUC s.vs_inst_idx)
        (tp with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `sp.vs_current_bb = s.vs_current_bb /\ tp.vs_current_bb = t.vs_current_bb` by
    metis_tac[step_preserves_control_flow] >>
  qabbrev_tac `sn = sp with vs_inst_idx := SUC s.vs_inst_idx` >>
  qabbrev_tac `tn = tp with vs_inst_idx := SUC t.vs_inst_idx` >>
  `inl_caller_pc source.bb_label i r sn tn` by
    (drule_all inl_caller_pc_next >>
     simp[inl_caller_pc_def, LET_THM, next_inst_def, Abbr`sn`, Abbr`tn`, ADD1]) >>
  mp_tac (Q.INST [`inst` |-> `next`, `s` |-> `sn`, `t` |-> `tn`]
    (SPEC_ALL inl_site_caller_active)) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, simp[Abbr`sn`]]) >>
  disch_then (qx_choose_then `j` (assume_tac o cj 1)) >>
  qexists_tac `j` >> asm_rewrite_tac[] >>
  `active_inst fn' inst t` by metis_tac[execution_prefix_active] >>
  metis_tac[execution_prefix_next]
QED

Theorem inl_site_clone_fetch:
  inline_one_site caller callee site_id ist = SOME (fn',ist') /\
  find_invoke_site callee.fn_name site_id caller.fn_blocks 0 = SOME (b,i) /\
  oEL b caller.fn_blocks = SOME source /\ wf_function caller /\
  p = inline_prefix ist.is_inline_count /\ r = return_block_label p ist.is_label_counter /\
  ~MEM r (fn_labels caller) /\ i < LENGTH source.bb_instructions /\
  (EL i source.bb_instructions).inst_opcode = INVOKE /\
  lookup_block lbl callee.fn_blocks = SOME cb /\
  ~MEM (STRCAT p lbl) (fn_labels caller) /\ STRCAT p lbl <> r /\
  cb.bb_instructions = pre ++ inst::post ==>
  let args = rotate_invoke_ops (EL i source.bb_instructions).inst_operands;
      outs = (EL i source.bb_instructions).inst_outputs;
      labs = fn_labels callee;
      a = rewrite_inline_insts args outs r (MAP (clone_instruction p labs) pre) 0;
      w = rewrite_inline_inst args outs r (clone_instruction p labs inst) (SND a);
      c = rewrite_inline_insts args outs r (MAP (clone_instruction p labs) post) (SND w)
  in ?tb. lookup_block (STRCAT p lbl) fn'.fn_blocks = SOME tb /\
          MAP inline_inst_fields tb.bb_instructions =
            MAP inline_inst_fields (FST a ++ FST w ++ FST c)
Proof
  strip_tac >>
  `MEM source caller.fn_blocks` by (fs[oEL_THM] >> metis_tac[EL_MEM]) >>
  `bb_well_formed source /\ fn_succs_closed caller` by fs[wf_function_def] >>
  `SUC i < LENGTH source.bb_instructions` by
    metis_tac[invoke_before_terminator, ADD1] >>
  `bb_succs <|bb_label := r; bb_instructions := DROP (SUC i) source.bb_instructions|> =
   bb_succs source` by metis_tac[inline_return_succs, ADD1] >>
  `~MEM (STRCAT p lbl) (bb_succs source)` by metis_tac[fn_succs_closed_def] >>
  mp_tac (Q.INST [`bb` |-> `source`, `cl` |-> `lbl`, `n` |-> `ist.is_next_inst_id`]
    (SPEC_ALL inline_call_site_lookup_clone_focus)) >>
  impl_tac >- asm_rewrite_tac[] >>
  simp_tac (srw_ss()) [] >> disch_then (qx_choose_then `raw` strip_assume_tac) >>
  mp_tac (Q.INST [`ret` |-> `r`, `l` |-> `STRCAT p lbl`, `lbl` |-> `source.bb_label`,
      `bb` |-> `raw`, `source_bb` |-> `source`] (SPEC_ALL inline_one_site_lookup_fields)) >>
  impl_tac >- asm_rewrite_tac[] >>
  simp_tac (srw_ss()) [LET_THM, ASSUME ``raw.bb_label = STRCAT p lbl``,
    ASSUME ``bb_succs <|bb_label := r; bb_instructions := DROP (SUC i) source.bb_instructions|> =
              bb_succs source``, ASSUME ``~MEM (STRCAT p lbl) (bb_succs source)``] >>
  metis_tac[]
QED

Triviality inl_rewrite_clone_prefix_length:
  !pre k.
    EVERY (\i. i.inst_opcode <> RET /\ i.inst_opcode <> RETFMP) pre ==>
    LENGTH (FST (rewrite_inline_insts args outs r
      (MAP (clone_instruction p labels) pre) k)) = LENGTH pre
Proof
  Induct >> simp[rewrite_inline_insts_def, pairTheory.UNCURRY] >>
  rpt strip_tac >>
  simp[rewrite_inline_inst_def, clone_instruction_def, SF boolSimps.COND_elim_ss]
QED

Triviality inl_drop_rewritten_prefix:
  LENGTH pre = k ==> DROP k ((pre ++ w) ++ c) = w ++ c
Proof
  strip_tac >> qpat_x_assum `LENGTH pre = k` (SUBST_ALL_TAC o GSYM) >>
  PURE_ONCE_REWRITE_TAC [GSYM APPEND_ASSOC] >>
  PURE_REWRITE_TAC [MATCH_MP
    (Q.SPECL [`pre`, `LENGTH pre`] DROP_APPEND2)
    (Q.SPEC `LENGTH pre` LESS_EQ_REFL)] >>
  simp[]
QED

Theorem inl_site_clone_rewrite:
  inline_one_site caller callee site_id ist = SOME (fn',ist') /\
  find_invoke_site callee.fn_name site_id caller.fn_blocks 0 = SOME (b,i) /\
  oEL b caller.fn_blocks = SOME source /\ wf_function caller /\
  p = inline_prefix ist.is_inline_count /\ r = return_block_label p ist.is_label_counter /\
  ~MEM r (fn_labels caller) /\ i < LENGTH source.bb_instructions /\
  (EL i source.bb_instructions).inst_opcode = INVOKE /\
  lookup_block lbl callee.fn_blocks = SOME cb /\ bb_well_formed cb /\
  ~MEM (STRCAT p lbl) (fn_labels caller) /\ STRCAT p lbl <> r /\
  get_instruction cb k = SOME inst ==>
  let args = rotate_invoke_ops (EL i source.bb_instructions).inst_operands;
      outs = (EL i source.bb_instructions).inst_outputs;
      labs = fn_labels callee;
      a = rewrite_inline_insts args outs r
            (MAP (clone_instruction p labs) (TAKE k cb.bb_instructions)) 0;
      w = rewrite_inline_inst args outs r (clone_instruction p labs inst) (SND a);
      c = rewrite_inline_insts args outs r
            (MAP (clone_instruction p labs) (DROP (SUC k) cb.bb_instructions)) (SND w)
  in ?tb. lookup_block (STRCAT p lbl) fn'.fn_blocks = SOME tb /\
    MAP inline_inst_fields (DROP k tb.bb_instructions) = MAP inline_inst_fields (FST w ++ FST c)
Proof
  simp_tac (srw_ss()) [LET_THM] >> strip_tac >>
  fs[get_instruction_def, AllCaseEqs()] >>
  `cb.bb_instructions = TAKE k cb.bb_instructions ++ inst::DROP (SUC k) cb.bb_instructions` by
    metis_tac[TAKE_DROP, DROP_CONS_EL] >>
  `EVERY (\j. j.inst_opcode <> RET /\ j.inst_opcode <> RETFMP)
     (TAKE k cb.bb_instructions)` by
    (simp[EVERY_EL, LENGTH_TAKE_EQ, EL_TAKE] >> rpt strip_tac >>
     fs[bb_well_formed_def] >>
     qpat_x_assum `!j. _ /\ is_terminator _ ==> _` (qspec_then `n` mp_tac) >>
     simp[is_terminator_def] >> decide_tac) >>
  mp_tac (Q.INST [`pre` |-> `TAKE k cb.bb_instructions`,
       `post` |-> `DROP (SUC k) cb.bb_instructions`] (SPEC_ALL inl_site_clone_fetch)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `cb.bb_instructions = TAKE _ _ ++ _` (K ALL_TAC) >>
  simp_tac (srw_ss()) [LET_THM] >>
  disch_then (qx_choose_then `tb` strip_assume_tac) >>
  qexists_tac `tb` >> conj_tac >- metis_tac[] >>
  `!args outs r p labs n. LENGTH (FST (rewrite_inline_insts args outs r
    (MAP (clone_instruction p labs) (TAKE k cb.bb_instructions)) n)) = k` by
    (rpt gen_tac >> irule EQ_TRANS >> qexists_tac `LENGTH (TAKE k cb.bb_instructions)` >>
     simp[LENGTH_TAKE_EQ] >>
     metis_tac[inl_rewrite_clone_prefix_length, LENGTH_TAKE_EQ, LESS_IMP_LESS_OR_EQ]) >>
  qpat_x_assum `MAP inline_inst_fields tb.bb_instructions = _`
    (mp_tac o Q.AP_TERM `DROP k`) >>
  rewrite_tac[MAP_DROP] >>
  simp[inl_drop_rewritten_prefix]
QED

Definition inl_clone_pc_def:
  inl_clone_pc prefix s t <=>
    t.vs_current_bb = STRCAT prefix s.vs_current_bb /\ t.vs_inst_idx = s.vs_inst_idx
End

Triviality inl_rewrite_inst_nonempty:
  FST (rewrite_inline_inst args outs r j n) <> []
Proof
  simp[rewrite_inline_inst_def, LET_THM] >> rpt IF_CASES_TAC >> simp[]
QED

Theorem inl_site_clone_active:
  inline_one_site caller callee site_id ist = SOME (fn',ist') /\
  find_invoke_site callee.fn_name site_id caller.fn_blocks 0 = SOME (b,i) /\
  oEL b caller.fn_blocks = SOME source /\ wf_function caller /\ wf_function callee /\
  p = inline_prefix ist.is_inline_count /\ r = return_block_label p ist.is_label_counter /\
  ~MEM r (fn_labels caller) /\ i < LENGTH source.bb_instructions /\
  (EL i source.bb_instructions).inst_opcode = INVOKE /\
  active_inst callee inst s /\ inl_clone_pc p s t /\
  ~MEM t.vs_current_bb (fn_labels caller) /\ t.vs_current_bb <> r ==>
  ?j. active_inst fn' j t
Proof
  strip_tac >>
  `ALL_DISTINCT (fn_labels callee)` by fs[wf_function_def] >>
  drule_all active_inst_block_lookup >> strip_tac >>
  `bb_well_formed bb` by
    (drule lookup_block_MEM >> fs[wf_function_def, EVERY_MEM]) >>
  fs[inl_clone_pc_def] >>
  mp_tac (Q.INST [`lbl` |-> `s.vs_current_bb`, `k` |-> `s.vs_inst_idx`,
      `cb` |-> `bb`] (SPEC_ALL inl_site_clone_rewrite)) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
  simp_tac (srw_ss()) [LET_THM] >>
  disch_then (qx_choose_then `tb` strip_assume_tac) >>
  Cases_on `DROP s.vs_inst_idx tb.bb_instructions`
  >- fs[inl_rewrite_inst_nonempty] >>
  qexists_tac `h` >> irule contextCodegenRelPropsTheory.lookup_instruction_active >>
  qexists_tac `tb` >> fs[] >>
  metis_tac[inl_get_instruction_at_suffix]
QED

Theorem inl_site_clone_next:
  inline_one_site caller callee site_id ist = SOME (fn',ist') /\
  find_invoke_site callee.fn_name site_id caller.fn_blocks 0 = SOME (b,i) /\
  oEL b caller.fn_blocks = SOME source /\ wf_function caller /\ wf_function callee /\
  p = inline_prefix ist.is_inline_count /\ r = return_block_label p ist.is_label_counter /\
  ~MEM r (fn_labels caller) /\ i < LENGTH source.bb_instructions /\
  (EL i source.bb_instructions).inst_opcode = INVOKE /\
  inl_clone_pc p s t /\ ~MEM t.vs_current_bb (fn_labels caller) /\ t.vs_current_bb <> r /\
  execution_prefix C' fn' entry j t /\
  ~is_terminator inst.inst_opcode /\ ~is_terminator j.inst_opcode /\
  step_inst fuel C inst s = OK sp /\ step_inst fuel' C' j t = OK tp /\
  active_inst callee next (sp with vs_inst_idx := SUC s.vs_inst_idx) ==>
  ?j'. execution_prefix C' fn' entry j' (tp with vs_inst_idx := SUC t.vs_inst_idx) /\
       inl_clone_pc p (sp with vs_inst_idx := SUC s.vs_inst_idx)
         (tp with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  strip_tac >>
  `sp.vs_current_bb = s.vs_current_bb /\ tp.vs_current_bb = t.vs_current_bb` by
    metis_tac[step_preserves_control_flow] >>
  qabbrev_tac `sn = sp with vs_inst_idx := SUC s.vs_inst_idx` >>
  qabbrev_tac `tn = tp with vs_inst_idx := SUC t.vs_inst_idx` >>
  `inl_clone_pc p sn tn` by fs[inl_clone_pc_def, Abbr`sn`, Abbr`tn`] >>
  mp_tac (Q.INST [`inst` |-> `next`, `s` |-> `sn`, `t` |-> `tn`]
    (SPEC_ALL inl_site_clone_active)) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC,
    (simp_tac (srw_ss()) [Abbr`sn`, Abbr`tn`] >> metis_tac[])]) >>
  disch_then (qx_choose_then `j'` assume_tac) >>
  `active_inst fn' j t` by metis_tac[execution_prefix_active] >>
  qexists_tac `j'` >> asm_rewrite_tac[] >>
  fs[Abbr`tn`] >> metis_tac[execution_prefix_next]
QED

Theorem inl_site_clone_inst:
  inline_one_site caller callee site_id ist = SOME (fn',ist') /\
  find_invoke_site callee.fn_name site_id caller.fn_blocks 0 = SOME (b,i) /\
  oEL b caller.fn_blocks = SOME source /\ wf_function caller /\
  p = inline_prefix ist.is_inline_count /\ r = return_block_label p ist.is_label_counter /\
  ~MEM r (fn_labels caller) /\ i < LENGTH source.bb_instructions /\
  (EL i source.bb_instructions).inst_opcode = INVOKE /\
  lookup_block lbl callee.fn_blocks = SOME cb /\ bb_well_formed cb /\
  ~MEM (STRCAT p lbl) (fn_labels caller) /\ STRCAT p lbl <> r /\
  get_instruction cb k = SOME inst /\
  ~is_param_opcode inst.inst_opcode /\ inst.inst_opcode <> RET /\ inst.inst_opcode <> RETFMP ==>
  ?tb j. lookup_block (STRCAT p lbl) fn'.fn_blocks = SOME tb /\
         get_instruction tb k = SOME j /\
         inline_inst_fields j = inline_inst_fields (clone_instruction p (fn_labels callee) inst)
Proof
  strip_tac >>
  mp_tac (SPEC_ALL inl_site_clone_rewrite) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `(clone_instruction p (fn_labels callee) inst).inst_opcode = inst.inst_opcode` by
    simp[clone_instruction_def] >>
  simp_tac (srw_ss()) [LET_THM, rewrite_inline_inst_def,
    ASSUME ``(clone_instruction p (fn_labels callee) inst).inst_opcode = inst.inst_opcode``,
    ASSUME ``~is_param_opcode inst.inst_opcode``,
    ASSUME ``inst.inst_opcode <> RET``, ASSUME ``inst.inst_opcode <> RETFMP``] >>
  disch_then (qx_choose_then `tb` strip_assume_tac) >>
  qpat_x_assum `MAP inline_inst_fields (DROP _ _) = _`
    (strip_assume_tac o REWRITE_RULE [MAP_EQ_CONS]) >>
  rename1 `DROP k tb.bb_instructions = h::tail` >>
  qexistsl_tac [`tb`, `h`] >> metis_tac[inl_get_instruction_at_suffix]
QED

Triviality inl_rewrite_param_index:
  !pre j.
    EVERY (\i. is_param_opcode i.inst_opcode) pre /\
    j + LENGTH pre <= LENGTH args ==>
    SND (rewrite_inline_insts args outs r (MAP (clone_instruction p labs) pre) j) =
    j + LENGTH pre
Proof
  Induct >> simp[rewrite_inline_insts_def, pairTheory.UNCURRY] >>
  rpt strip_tac >>
  `j < LENGTH args /\ (j+1) + LENGTH pre <= LENGTH args` by decide_tac >>
  simp[rewrite_inline_inst_def, clone_instruction_def]
QED

Theorem inl_site_clone_param:
  inline_one_site caller callee site_id ist = SOME (fn',ist') /\
  find_invoke_site callee.fn_name site_id caller.fn_blocks 0 = SOME (b,i) /\
  oEL b caller.fn_blocks = SOME source /\ wf_function caller /\
  p = inline_prefix ist.is_inline_count /\ r = return_block_label p ist.is_label_counter /\
  ~MEM r (fn_labels caller) /\ i < LENGTH source.bb_instructions /\
  (EL i source.bb_instructions).inst_opcode = INVOKE /\
  lookup_block lbl callee.fn_blocks = SOME cb /\ bb_well_formed cb /\
  ~MEM (STRCAT p lbl) (fn_labels caller) /\ STRCAT p lbl <> r /\
  get_instruction cb k = SOME inst /\ is_param_opcode inst.inst_opcode /\
  EVERY (\j. is_param_opcode j.inst_opcode) (TAKE k cb.bb_instructions) /\
  args = rotate_invoke_ops (EL i source.bb_instructions).inst_operands /\ k < LENGTH args ==>
  ?tb j. lookup_block (STRCAT p lbl) fn'.fn_blocks = SOME tb /\
         get_instruction tb k = SOME j /\ j.inst_opcode = ASSIGN /\
         j.inst_operands = [EL k args] /\
         j.inst_outputs = MAP (STRCAT p) inst.inst_outputs
Proof
  strip_tac >>
  `k < LENGTH cb.bb_instructions` by fs[get_instruction_def, AllCaseEqs()] >>
  `SND (rewrite_inline_insts args (EL i source.bb_instructions).inst_outputs r
      (MAP (clone_instruction p (fn_labels callee)) (TAKE k cb.bb_instructions)) 0) = k` by
    (irule EQ_TRANS >> qexists_tac `0 + LENGTH (TAKE k cb.bb_instructions)` >>
     conj_tac >- (irule inl_rewrite_param_index >> simp[LENGTH_TAKE_EQ] >>
                  metis_tac[LESS_IMP_LESS_OR_EQ]) >>
     simp[LENGTH_TAKE_EQ]) >>
  `is_param_opcode (clone_instruction p (fn_labels callee) inst).inst_opcode` by
    simp[clone_instruction_def] >>
  mp_tac (SPEC_ALL inl_site_clone_rewrite) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  simp_tac (srw_ss()) [LET_THM, rewrite_inline_inst_def,
    GSYM (ASSUME ``args = rotate_invoke_ops (EL i source.bb_instructions).inst_operands``),
    ASSUME ``is_param_opcode (clone_instruction p (fn_labels callee) inst).inst_opcode``,
    ASSUME ``k < LENGTH (args:operand list)``,
    ASSUME ``SND (rewrite_inline_insts args (EL i source.bb_instructions).inst_outputs r
      (MAP (clone_instruction p (fn_labels callee)) (TAKE k cb.bb_instructions)) 0) = k``] >>
  disch_then (qx_choose_then `tb` strip_assume_tac) >>
  qpat_x_assum `MAP inline_inst_fields (DROP _ _) = _`
    (strip_assume_tac o REWRITE_RULE [MAP_EQ_CONS]) >>
  rename1 `DROP k tb.bb_instructions = h::tail` >>
  drule inl_get_instruction_at_suffix >> strip_tac >>
  qexistsl_tac [`tb`, `h`] >>
  fs[inline_inst_fields_def, clone_instruction_def, ETA_THM] >>
  metis_tac[]
QED

Theorem inl_site_clone_return_suffix:
  inline_one_site caller callee site_id ist = SOME (fn',ist') /\
  find_invoke_site callee.fn_name site_id caller.fn_blocks 0 = SOME (b,i) /\
  oEL b caller.fn_blocks = SOME source /\ wf_function caller /\
  p = inline_prefix ist.is_inline_count /\ r = return_block_label p ist.is_label_counter /\
  ~MEM r (fn_labels caller) /\ i < LENGTH source.bb_instructions /\
  (EL i source.bb_instructions).inst_opcode = INVOKE /\
  lookup_block lbl callee.fn_blocks = SOME cb /\ bb_well_formed cb /\
  ~MEM (STRCAT p lbl) (fn_labels caller) /\ STRCAT p lbl <> r /\
  get_instruction cb k = SOME inst /\
  (inst.inst_opcode = RET \/ inst.inst_opcode = RETFMP) ==>
  ?tb. lookup_block (STRCAT p lbl) fn'.fn_blocks = SOME tb /\
    MAP inline_inst_fields (DROP k tb.bb_instructions) =
    MAP inline_inst_fields
      (FST (rewrite_inline_inst []
         (EL i source.bb_instructions).inst_outputs r
         (clone_instruction p (fn_labels callee) inst) 0))
Proof
  strip_tac >>
  `k < LENGTH cb.bb_instructions /\ EL k cb.bb_instructions = inst` by
    fs[get_instruction_def, AllCaseEqs()] >>
  `SUC k = LENGTH cb.bb_instructions` by
    (fs[bb_well_formed_def] >>
     qpat_x_assum `!j. _ /\ is_terminator _ ==> _` (qspec_then `k` mp_tac) >>
     simp[is_terminator_def] >> decide_tac) >>
  mp_tac (SPEC_ALL inl_site_clone_rewrite) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  simp[LET_THM, rewrite_inline_inst_def, rewrite_inline_insts_def,
       is_param_opcode_def, clone_instruction_def]
QED

Triviality inl_get_instruction_member:
  lookup_block l bbs = SOME bb /\ get_instruction bb k = SOME inst ==>
  MEM inst.inst_id
    (FLAT (MAP (\b. MAP (\j. j.inst_id) b.bb_instructions) bbs))
Proof
  strip_tac >>
  `MEM bb bbs` by metis_tac[lookup_block_MEM] >>
  fs[get_instruction_def, AllCaseEqs(), MEM_FLAT, MEM_MAP] >>
  qexists_tac `MAP (\j. j.inst_id) bb.bb_instructions` >>
  simp[MEM_MAP] >> metis_tac[EL_MEM]
QED

Theorem inl_distinct_instruction_location:
  !bbs l m lb mb k j inst tgt.
  ALL_DISTINCT (FLAT (MAP (\b. MAP (\i. i.inst_id) b.bb_instructions) bbs)) /\
  lookup_block l bbs = SOME lb /\ lookup_block m bbs = SOME mb /\
  get_instruction lb k = SOME inst /\ get_instruction mb j = SOME tgt /\
  inst.inst_id = tgt.inst_id ==>
  l = m /\ k = j
Proof
  Induct >> simp_tac (srw_ss()) [lookup_block_def, FIND_thm, ALL_DISTINCT_APPEND] >>
  rpt gen_tac >> Cases_on `h.bb_label = l` >> Cases_on `h.bb_label = m` >>
  simp[] >> strip_tac
  >- (gvs[get_instruction_def, AllCaseEqs()] >>
      qspecl_then [`MAP (\i. i.inst_id) h.bb_instructions`, `k`, `j`]
        mp_tac ALL_DISTINCT_EL_IMP >> simp[EL_MAP])
  >- (`MEM tgt.inst_id
         (FLAT (MAP (\b. MAP (\i. i.inst_id) b.bb_instructions) bbs))` by
        metis_tac[inl_get_instruction_member, lookup_block_def] >>
      fs[get_instruction_def, AllCaseEqs(), MEM_MAP] >> metis_tac[EL_MEM])
  >- (`MEM inst.inst_id
         (FLAT (MAP (\b. MAP (\i. i.inst_id) b.bb_instructions) bbs))` by
        metis_tac[inl_get_instruction_member, lookup_block_def] >>
      fs[get_instruction_def, AllCaseEqs(), MEM_MAP] >> metis_tac[EL_MEM]) >>
  metis_tac[lookup_block_def]
QED

Theorem inl_site_clone_alloca_ids:
  inline_one_site caller callee site_id ist = SOME (fn',ist') /\
  find_invoke_site callee.fn_name site_id caller.fn_blocks 0 = SOME (b,i) /\
  oEL b caller.fn_blocks = SOME source /\ wf_function caller /\ wf_function callee /\
  fn_inst_ids_distinct fn' /\
  p = inline_prefix ist.is_inline_count /\ r = return_block_label p ist.is_label_counter /\
  ~MEM r (fn_labels caller) /\ i < LENGTH source.bb_instructions /\
  (EL i source.bb_instructions).inst_opcode = INVOKE /\
  (!l. MEM l (fn_labels callee) ==> ~MEM (STRCAT p l) (fn_labels caller) /\ STRCAT p l <> r) ==>
  ?rename.
    (!l bb k inst. lookup_block l callee.fn_blocks = SOME bb /\
      get_instruction bb k = SOME inst /\ inst.inst_opcode = ALLOCA ==>
      ?tb j. lookup_block (STRCAT p l) fn'.fn_blocks = SOME tb /\
             get_instruction tb k = SOME j /\ j.inst_id = rename inst.inst_id /\
             inline_inst_fields j = inline_inst_fields (clone_instruction p (fn_labels callee) inst)) /\
    INJ rename {inst.inst_id | MEM inst (fn_insts callee) /\ inst.inst_opcode = ALLOCA} UNIV /\
    DISJOINT (IMAGE rename {inst.inst_id | MEM inst (fn_insts callee) /\ inst.inst_opcode = ALLOCA})
      {inst.inst_id | MEM inst (fn_insts caller) /\ inst.inst_opcode = ALLOCA}
Proof
  strip_tac >>
  `!l bb k inst. lookup_block l callee.fn_blocks = SOME bb /\
      get_instruction bb k = SOME inst /\ inst.inst_opcode = ALLOCA ==>
      ?tb j. lookup_block (STRCAT p l) fn'.fn_blocks = SOME tb /\
             get_instruction tb k = SOME j /\
             inline_inst_fields j = inline_inst_fields (clone_instruction p (fn_labels callee) inst)` by
    (rpt strip_tac >> irule inl_site_clone_inst >>
     `MEM bb callee.fn_blocks /\ bb.bb_label = l` by metis_tac[lookup_block_MEM, lookup_block_label] >>
     `MEM l (fn_labels callee)` by metis_tac[fn_labels_def, MEM_MAP] >>
     `bb_well_formed bb` by metis_tac[wf_function_def] >>
     simp[is_param_opcode_def] >> qexistsl_tac [`b`, `caller`, `i`, `ist`, `ist'`, `site_id`, `source`] >>
     simp[] >> metis_tac[]) >>
  `!f inst. wf_function f /\ MEM inst (fn_insts f) ==>
     ?l bb k. lookup_block l f.fn_blocks = SOME bb /\ get_instruction bb k = SOME inst` by
    (rpt strip_tac >>
     qpat_x_assum `MEM inst (fn_insts f)`
       (strip_assume_tac o REWRITE_RULE [fn_insts_def, fn_insts_blocks_MEM]) >>
     qpat_x_assum `MEM inst _.bb_instructions`
       (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
     rename1 `inst = EL k bb.bb_instructions` >>
     qexistsl_tac [`bb.bb_label`, `bb`, `k`] >> simp[get_instruction_def] >>
     irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
  `!aid. ?jid. !l bb k inst. lookup_block l callee.fn_blocks = SOME bb /\
    get_instruction bb k = SOME inst /\ inst.inst_opcode = ALLOCA /\ inst.inst_id = aid ==>
    ?tb j. lookup_block (STRCAT p l) fn'.fn_blocks = SOME tb /\
           get_instruction tb k = SOME j /\ j.inst_id = jid /\
           inline_inst_fields j = inline_inst_fields (clone_instruction p (fn_labels callee) inst)` by
    (gen_tac >>
     Cases_on `?l bb k inst. lookup_block l callee.fn_blocks = SOME bb /\
          get_instruction bb k = SOME inst /\ inst.inst_opcode = ALLOCA /\ inst.inst_id = aid`
     >- (pop_assum strip_assume_tac >>
         `?tb j. lookup_block (STRCAT p l) fn'.fn_blocks = SOME tb /\
             get_instruction tb k = SOME j /\
             inline_inst_fields j = inline_inst_fields (clone_instruction p (fn_labels callee) inst)`
           by metis_tac[] >>
         pop_assum strip_assume_tac >> qexists_tac `j.inst_id` >>
         rpt strip_tac >>
         `fn_inst_ids_distinct callee` by fs[wf_function_def] >>
         `l = l' /\ k = k'` by
           (irule inl_distinct_instruction_location >> fs[fn_inst_ids_distinct_def] >> metis_tac[]) >>
         gvs[] >> metis_tac[]) >>
     qexists_tac `aid` >> metis_tac[]) >>
  pop_assum (qx_choose_then `rename` assume_tac o CONV_RULE SKOLEM_CONV) >>
  qexists_tac `rename` >> conj_tac >- metis_tac[] >>
  conj_tac
  >- (simp[INJ_DEF, PULL_EXISTS] >> rpt strip_tac >>
      rename1 `rename inst.inst_id = rename inst'.inst_id` >>
      `?l bb k. lookup_block l callee.fn_blocks = SOME bb /\ get_instruction bb k = SOME inst`
        by metis_tac[] >>
      `?l' bb' k'. lookup_block l' callee.fn_blocks = SOME bb' /\ get_instruction bb' k' = SOME inst'`
        by metis_tac[] >>
      `?tb j. lookup_block (STRCAT p l) fn'.fn_blocks = SOME tb /\
        get_instruction tb k = SOME j /\ j.inst_id = rename inst.inst_id`
        by metis_tac[] >>
      `?tb' j'. lookup_block (STRCAT p l') fn'.fn_blocks = SOME tb' /\
        get_instruction tb' k' = SOME j' /\ j'.inst_id = rename inst'.inst_id`
        by metis_tac[] >>
      `STRCAT p l = STRCAT p l' /\ k = k'` by
        (irule inl_distinct_instruction_location >> fs[fn_inst_ids_distinct_def] >> metis_tac[]) >>
      fs[STRCAT_11] >> gvs[]) >>
  simp[DISJOINT_ALT, IN_IMAGE, PULL_EXISTS] >> rpt strip_tac >>
  rename1 `rename inst.inst_id = ci.inst_id` >>
  `?l bb k. lookup_block l callee.fn_blocks = SOME bb /\ get_instruction bb k = SOME inst`
    by metis_tac[] >>
  `?m cb d. lookup_block m caller.fn_blocks = SOME cb /\ get_instruction cb d = SOME ci`
    by metis_tac[] >>
  `?tb j. lookup_block (STRCAT p l) fn'.fn_blocks = SOME tb /\
    get_instruction tb k = SOME j /\ j.inst_id = rename inst.inst_id`
    by metis_tac[] >>
  `m = source.bb_label ==> d <> i` by
    (rpt strip_tac >> fs[oEL_THM, get_instruction_def, AllCaseEqs()] >>
     `lookup_block source.bb_label caller.fn_blocks = SOME source` by
       (irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def] >> metis_tac[EL_MEM]) >>
     gvs[]) >>
  qabbrev_tac `dest = if m = source.bb_label /\ i < d then r else m` >>
  qabbrev_tac `didx = if m = source.bb_label /\ i < d then d - SUC i else d` >>
  `?db. lookup_block dest fn'.fn_blocks = SOME db /\ get_instruction db didx = SOME ci` by
    (mp_tac (Q.INST [`l` |-> `m`, `bb` |-> `cb`, `k` |-> `d`, `inst` |-> `ci`]
       (SPEC_ALL inl_site_caller_fetch)) >>
     impl_tac >- fs[wf_function_def] >>
     simp_tac (srw_ss()) [LET_THM, Abbr`dest`, Abbr`didx`]) >>
  `STRCAT p l = dest /\ k = didx` by
    (irule inl_distinct_instruction_location >> simp[fn_inst_ids_distinct_def] >>
     qexistsl_tac [`fn'.fn_blocks`, `j`, `tb`, `db`, `ci`] >>
     rpt conj_tac >> metis_tac[fn_inst_ids_distinct_def]) >>
  `MEM l (fn_labels callee) /\ MEM m (fn_labels caller)` by
    (simp_tac (srw_ss()) [fn_labels_def, MEM_MAP] >> conj_tac
     >- (qexists_tac `bb` >> metis_tac[lookup_block_MEM, lookup_block_label]) >>
     qexists_tac `cb` >> metis_tac[lookup_block_MEM, lookup_block_label]) >>
  qpat_x_assum `!l. MEM l (fn_labels callee) ==> _` (qspec_then `l` mp_tac) >>
  Cases_on `m = source.bb_label` >> Cases_on `i < d` >> gvs[Abbr`dest`]
QED

Theorem inl_site_caller_phi_prefix:
  inline_one_site caller callee site_id ist = SOME (fn',ist') /\
  find_invoke_site callee.fn_name site_id caller.fn_blocks 0 = SOME (b,i) /\
  oEL b caller.fn_blocks = SOME source /\
  r = return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter /\
  ~MEM r (fn_labels caller) /\
  lookup_block lbl caller.fn_blocks = SOME bb ==>
  ?tb. lookup_block lbl fn'.fn_blocks = SOME tb /\
    MAP inline_inst_fields (TAKE (phi_prefix_length tb.bb_instructions) tb.bb_instructions) =
    MAP inline_inst_fields
      (if MEM bb.bb_label
            (bb_succs <|bb_label := r;
                        bb_instructions := DROP (SUC i) source.bb_instructions|>) then
         MAP (subst_label_inst source.bb_label r)
           (TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions)
       else TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions)
Proof
  strip_tac >>
  `i < LENGTH source.bb_instructions /\
   (EL i source.bb_instructions).inst_opcode = INVOKE` by
    (drule find_invoke_site_indices >> fs[oEL_THM]) >>
  `lookup_block r
      (SND (inline_call_site (inline_prefix ist.is_inline_count)
         r ist.is_next_inst_id caller callee b i)).fn_blocks =
    SOME <|bb_label := r; bb_instructions := DROP (SUC i) source.bb_instructions|>` by
    (irule inline_call_site_lookup_return >> simp[]) >>
  drule_all inline_caller_produced_phi_prefix_fields >>
  disch_then (qspecl_then
    [`r`, `<|bb_label := r; bb_instructions := DROP (SUC i) source.bb_instructions|>`,
     `inline_prefix ist.is_inline_count`, `ist.is_next_inst_id`, `callee`] mp_tac) >>
  qpat_x_assum `r = _` SUBST_ALL_TAC >>
  qpat_x_assum `inline_one_site _ _ _ _ = _` mp_tac >>
  fs[inline_one_site_def, pairTheory.UNCURRY, oEL_THM] >> strip_tac >> gvs[]
QED

Theorem inl_site_caller_entry:
  inline_one_site caller callee site_id ist = SOME (fn',ist') /\
  wf_function fn' /\ fn_entry_label caller = SOME lbl /\
  ~MEM (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
    (fn_labels caller) /\
  entry.vs_current_bb = lbl /\ entry.vs_prev_bb = NONE /\
  enters_block caller entry s ==>
  fn_entry_label fn' = SOME lbl /\ enters_block fn' entry s /\
  ?j. active_inst fn' j s
Proof
  strip_tac >>
  `caller.fn_blocks <> []` by
    (Cases_on `caller.fn_blocks` >> gvs[fn_entry_label_def, entry_block_def]) >>
  drule_all inline_one_site_first_label >> strip_tac >>
  `fn_entry_label fn' = SOME lbl` by
    (Cases_on `caller.fn_blocks` >> Cases_on `fn'.fn_blocks` >>
     gvs[fn_entry_label_def, entry_block_def]) >>
  fs[enters_block_def] >>
  drule_all eval_phis_no_prev >> strip_tac >>
  Cases_on `find_invoke_site callee.fn_name site_id caller.fn_blocks 0`
  >- fs[inline_one_site_def] >>
  PairCases_on `x` >>
  drule find_invoke_site_indices >> simp[] >> strip_tac >>
  mp_tac (Q.INST [`b` |-> `x0`, `i` |-> `x1`,
    `source` |-> `EL x0 caller.fn_blocks`, `r` |->
      `return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter`]
    (SPEC_ALL inl_site_caller_phi_prefix)) >>
  impl_tac >- (simp[oEL_THM] >> metis_tac[]) >>
  simp[TAKE_EQ_NIL] >> strip_tac >>
  rename1 `lookup_block lbl fn'.fn_blocks = SOME tb` >>
  `phi_prefix_length tb.bb_instructions = 0` by
    fs[TAKE_EQ_NIL, phi_prefix_length_def, AllCaseEqs()] >>
  `MEM tb fn'.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `tb.bb_label = lbl` by metis_tac[lookup_block_label] >>
  `tb.bb_instructions <> []` by fs[wf_function_def, bb_well_formed_def] >>
  qpat_x_assum `s = _` SUBST1_TAC >>
  simp_tac (srw_ss()) [ASSUME ``entry.vs_current_bb = lbl``] >>
  simp[] >>
  conj_tac
  >- (PURE_ONCE_REWRITE_TAC [scfg_eval_phis_take_prefix] >> simp[eval_phis_def]) >>
  simp[active_inst_def] >> qexists_tac `tb` >>
  Cases_on `tb.bb_instructions` >> gvs[]
QED

Definition inl_active_result_def:
  inl_active_result C fn s r <=>
    ?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      ((finite_block C bb s r /\ (!u. r <> OK u)) \/
       ?u. finite_block C bb s (OK u) /\ ~u.vs_halted /\ finite_run C fn u r)
End

Theorem inl_active_result_entry:
  enters_block fn s a /\ inl_active_result C fn a r ==> finite_run C fn s r
Proof
  simp[enters_block_def, inl_active_result_def] >> rpt strip_tac >>
  `s_phi.vs_current_bb = s.vs_current_bb` by
    metis_tac[eval_phis_preserves_current_bb] >>
  gvs[] >> metis_tac[finite_step_run_exit, finite_step_run_next]
QED

Theorem inl_active_result_next:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\
  finite_step C inst s (OK u) /\ ~is_terminator inst.inst_opcode /\
  u.vs_current_bb = s.vs_current_bb /\
  inl_active_result C fn (u with vs_inst_idx := SUC s.vs_inst_idx) r ==>
  inl_active_result C fn s r
Proof
  simp[inl_active_result_def] >> rpt strip_tac >>
  gvs[] >> metis_tac[finite_step_block_next]
QED

Theorem inl_active_result_jump:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  finite_block C bb s (OK u) /\ ~u.vs_halted /\
  enters_block fn u a /\ inl_active_result C fn a r ==>
  inl_active_result C fn s r
Proof
  strip_tac >> simp[inl_active_result_def] >>
  metis_tac[inl_active_result_entry]
QED

Theorem inl_active_result_exit:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  finite_block C bb s r /\ (!u. r <> OK u) ==>
  inl_active_result C fn s r
Proof
  simp[inl_active_result_def] >> metis_tac[]
QED

Theorem inl_active_result_prefix:
  !C fn entry inst s. execution_prefix C fn entry inst s ==>
    ALL_DISTINCT (fn_labels fn) /\ inl_active_result C fn s r ==>
    finite_run C fn entry r
Proof
  ho_match_mp_tac execution_prefix_ind >> rpt conj_tac
  >- metis_tac[inl_active_result_entry]
  >- (rpt strip_tac >> first_x_assum irule >> simp[] >>
      mp_tac (SPEC_ALL active_inst_block_lookup) >>
      impl_tac >- asm_rewrite_tac [] >> strip_tac >>
      irule inl_active_result_next >>
      qexistsl_tac [`bb`, `inst`, `post`] >>
      drule_all_then strip_assume_tac step_preserves_control_flow >> simp[finite_step_iff] >>
      qexists_tac `fuel` >> simp[]) >>
  rpt strip_tac >> first_x_assum irule >> simp[] >>
  mp_tac (SPEC_ALL active_inst_block_lookup) >>
  impl_tac >- asm_rewrite_tac [] >> strip_tac >>
  irule inl_active_result_jump >>
  goal_assum (drule_at Any) >> qexistsl_tac [`s''`, `post`] >> simp[] >>
  `finite_step C inst s (OK post)` by (simp[finite_step_iff] >> metis_tac[]) >>
  mp_tac (Q.INST [`i` |-> `inst`] (SPEC_ALL finite_step_block_term)) >> simp[]
QED

Theorem inl_active_result_context:
  C.ctx_entry = SOME name /\ lookup_function name C.ctx_functions = SOME fn /\
  fn_entry_label fn = SOME lbl /\
  execution_prefix C fn
    (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) inst s /\
  ALL_DISTINCT (fn_labels fn) /\ inl_active_result C fn s r ==>
  ?fuel. run_context fuel C vs = r
Proof
  strip_tac >> drule_all inl_active_result_prefix >> strip_tac >>
  drule (cj 3 finite_execution_realizable) >> strip_tac >>
  qexists_tac `n` >> simp[run_context_def, run_function_def]
QED

Theorem inl_active_result_invoke_exit:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\
  inst.inst_opcode = INVOKE /\ decode_invoke inst = SOME (name,ops) /\
  lookup_function name C.ctx_functions = SOME callee /\
  eval_operands ops s = SOME args /\ setup_callee callee args s = SOME cs /\
  finite_run C callee cs r /\
  ((?post. r = Halt post) \/ (?a post. r = Abort a post)) ==>
  inl_active_result C fn s r
Proof
  strip_tac >> irule inl_active_result_exit >> simp[] >>
  irule finite_step_block_exit >> simp[] >>
  irule finite_step_invoke_exit >> metis_tac[]
QED

Definition inl_pending_context_def:
  inl_pending_context vs C fn entry <=>
    (!inst s. enters_block fn entry s /\ active_inst fn inst s ==>
      raw_reachable vs C fn inst s) /\
    (!r. finite_run C fn entry r /\
         ((?post. r = Halt post) \/ (?a post. r = Abort a post)) ==>
         ?fuel. run_context fuel C vs = r)
End

Theorem inl_pending_context_reachable:
  !C fn entry inst s. execution_prefix C fn entry inst s ==>
  !vs. inl_pending_context vs C fn entry ==> raw_reachable vs C fn inst s
Proof
  ho_match_mp_tac execution_prefix_ind >>
  simp[inl_pending_context_def] >>
  metis_tac[raw_reachable_next, raw_reachable_block]
QED

Triviality inl_cache_enter:
  alloca_cache_matches fn s /\ enters_block fn s t ==> alloca_cache_matches fn t
Proof
  metis_tac[enters_block_alloca_fields, alloca_cache_matches_fields]
QED

Theorem inl_raw_alloca_cache:
  !vs C fn inst s. raw_reachable vs C fn inst s ==>
    vs.vs_allocas = FEMPTY ==> alloca_cache_matches fn s
Proof
  ho_match_mp_tac raw_reachable_ind >> rpt conj_tac >> rpt strip_tac
  >- (irule alloca_cache_matches_empty >>
      drule enters_block_alloca_fields >> simp[])
  >- (`alloca_cache_matches fn s'` by
        metis_tac[alloca_cache_matches_step, active_inst_mem_fn_insts] >>
      irule alloca_cache_matches_fields >>
      qexists_tac `s'` >> simp[])
  >- metis_tac[inl_cache_enter, alloca_cache_matches_step, active_inst_mem_fn_insts] >>
  `cs.vs_allocas = FEMPTY` by gvs[setup_callee_def, AllCaseEqs()] >>
  metis_tac[inl_cache_enter, alloca_cache_matches_empty]
QED

Triviality inl_alloca_next_step:
  step_inst fuel C inst s = OK s' ==>
  s'.vs_alloca_next =
    if inst.inst_opcode = ALLOCA /\ FLOOKUP s.vs_allocas inst.inst_id = NONE
    then s.vs_alloca_next + alloca_size inst else s.vs_alloca_next
Proof
  strip_tac >> Cases_on `inst.inst_opcode = INVOKE`
  >- (drule_all step_inst_invoke_alloca_fields >> simp[]) >>
  fs[step_inst_non_invoke] >> Cases_on `inst.inst_opcode = ALLOCA`
  >- (drule_all_then strip_assume_tac alloca_success_literal >>
      gvs[step_inst_base_opcode_eqs, exec_alloca_def, eval_operand_def,
         update_var_def, alloca_size_def, AllCaseEqs()]) >>
  simp[] >> metis_tac[step_inst_base_preserves_alloca_fields]
QED

Triviality inl_alloca_bound_after_step:
  raw_reachable vs C fn inst s /\ inlined_frames_fit vs C /\
  s.vs_alloca_next < dimword (:256) /\
  (ctx_has_dalloca C ==> s.vs_alloca_next <= w2n vs.vs_initial_fmp) /\
  step_inst fuel C inst s = OK s' ==>
  s'.vs_alloca_next < dimword (:256) /\
  (ctx_has_dalloca C ==> s'.vs_alloca_next <= w2n vs.vs_initial_fmp)
Proof
  strip_tac >> drule inl_alloca_next_step >> disch_then SUBST1_TAC >>
  Cases_on `inst.inst_opcode = ALLOCA /\ FLOOKUP s.vs_allocas inst.inst_id = NONE` >>
  simp[] >> fs[inlined_frames_fit_def] >> metis_tac[]
QED

Theorem inl_raw_alloca_next_bound:
  !vs0 ctx fn inst s. raw_reachable vs0 ctx fn inst s ==> inlined_frames_fit vs0 ctx ==>
    s.vs_alloca_next < dimword (:256) /\
    (ctx_has_dalloca ctx ==> s.vs_alloca_next <= w2n vs0.vs_initial_fmp)
Proof
  ho_match_mp_tac raw_reachable_strongind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> strip_tac
  >- (drule enters_block_alloca_fields >> simp[] >> strip_tac >>
      `raw_reachable vs0 ctx fn inst s` by metis_tac[raw_reachable_entry] >>
      fs[inlined_frames_fit_def] >> metis_tac[])
  >- (fs[] >> drule_all inl_alloca_bound_after_step >> simp[])
  >- (fs[] >> drule_all inl_alloca_bound_after_step >>
      drule ld_enters_block_frontier >> simp[]) >>
  fs[] >> metis_tac[ld_enters_block_frontier, ld_setup_callee_frontier]
QED

Theorem inl_pending_context_root:
  C.ctx_entry = SOME name /\ lookup_function name C.ctx_functions = SOME fn /\
  fn_entry_label fn = SOME lbl ==>
  inl_pending_context vs C fn
    (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)
Proof
  simp[inl_pending_context_def] >> strip_tac >> conj_tac
  >- metis_tac[raw_reachable_entry] >>
  rpt strip_tac >>
  drule (cj 3 finite_execution_realizable) >> strip_tac >>
  qexists_tac `n` >> simp[run_context_def, run_function_def]
QED

Theorem inl_pending_context_call:
  inl_pending_context vs C fn entry /\ ALL_DISTINCT (fn_labels fn) /\
  execution_prefix C fn entry inst s /\
  inst.inst_opcode = INVOKE /\ decode_invoke inst = SOME (name,ops) /\
  lookup_function name C.ctx_functions = SOME callee /\
  eval_operands ops s = SOME args /\ setup_callee callee args s = SOME cs ==>
  inl_pending_context vs C callee cs
Proof
  strip_tac >>
  `raw_reachable vs C fn inst s` by metis_tac[inl_pending_context_reachable] >>
  `active_inst fn inst s` by metis_tac[execution_prefix_active] >>
  simp[inl_pending_context_def] >> conj_tac
  >- metis_tac[raw_reachable_callee] >>
  qx_gen_tac `r` >> disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `inl_active_result C fn s r` by
    (drule_all active_inst_block_lookup >> strip_tac >>
     metis_tac[inl_active_result_invoke_exit]) >>
  `finite_run C fn entry r` by metis_tac[inl_active_result_prefix] >>
  fs[inl_pending_context_def]
QED

Theorem inl_retained_return_prefix:
  execution_prefix C fn entry callinst t /\
  callinst.inst_opcode = INVOKE /\ decode_invoke callinst = SOME (name,ops) /\
  lookup_function name C.ctx_functions = SOME callee /\
  eval_operands ops t = SOME args /\ setup_callee callee args t = SOME cs /\
  wf_function callee /\ execution_prefix C callee cs ri u /\
  step_inst k C ri u = IntRet ret send /\
  bind_outputs callinst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state t send)) = SOME post /\
  active_inst fn next (post with vs_inst_idx := SUC t.vs_inst_idx) ==>
  execution_prefix C fn entry next (post with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  strip_tac >>
  drule_all execution_prefix_return >> strip_tac >>
  drule_all matched_run_invoke_return >> strip_tac >>
  irule (cj 2 execution_prefix_rules) >> simp[is_terminator_def] >>
  qexistsl_tac [`n`, `callinst`] >> simp[is_terminator_def] >>
  metis_tac[execution_prefix_active]
QED

Theorem inl_pending_context_finish:
  inl_pending_context vs C fn entry /\ ALL_DISTINCT (fn_labels fn) /\
  execution_prefix C fn entry inst s /\ inl_active_result C fn s r /\
  ((?post. r = Halt post) \/ (?a post. r = Abort a post)) ==>
  ?fuel. run_context fuel C vs = r
Proof
  simp[inl_pending_context_def] >> metis_tac[inl_active_result_prefix]
QED

Theorem inl_site_root:
  inline_one_site caller callee site_id ist = SOME (fn',ist') /\
  wf_function fn' /\
  ~MEM (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
    (fn_labels caller) /\
  C'.ctx_entry = SOME name /\ lookup_function name C'.ctx_functions = SOME fn' /\
  fn_entry_label caller = SOME lbl /\
  entry = (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) /\
  enters_block caller entry s /\ vs.vs_vars = FEMPTY /\ vs.vs_allocas = FEMPTY ==>
  ?j. inl_pending_context vs C' fn' entry /\
      execution_prefix C' fn' entry j s /\
      inl_R lo D entry_taint FEMPTY FEMPTY clone_ids
        [<|if_fn := caller; if_state := s; if_owner := 0; if_var := I;
           if_alloca_id := I; if_occ := FEMPTY; if_prov := FEMPTY;
           if_tvar := FEMPTY |>] s
Proof
  strip_tac >>
  mp_tac (SPEC_ALL inl_site_caller_entry) >>
  impl_tac >- simp[] >> strip_tac >>
  qexists_tac `j` >> rpt conj_tac
  >- metis_tac[inl_pending_context_root]
  >- metis_tac[execution_prefix_entry] >>
  `s.vs_vars = FEMPTY /\ s.vs_allocas = FEMPTY` by
    (`entry.vs_prev_bb = NONE` by simp[] >>
     fs[enters_block_def] >> drule_all eval_phis_no_prev >> simp[]) >>
  mp_tac (Q.INST [`f` |-> `<|if_fn := caller; if_state := s; if_owner := 0;
     if_var := I; if_alloca_id := I; if_occ := FEMPTY; if_prov := FEMPTY;
     if_tvar := FEMPTY|>`, `tn` |-> `entry_taint`] (SPEC_ALL inl_R_initial)) >>
  simp[]
QED

Theorem inl_finite_context_start:
  run_context fuel C vs = r /\ terminates r /\ inliner_shape_ok C ==>
  ?fn entry q w qe d.
    joint_initial vs C q /\ decorated_run C fn entry r q 0 w qe d
Proof
  strip_tac >> drule_all ld_run_context_entry >> strip_tac >>
  `finite_run C fn s0 r` by
    (qpat_x_assum `run_blocks fuel C fn s0 = r` (SUBST_ALL_TAC o SYM) >>
     irule (cj 3 finite_execution_complete) >>
     Cases_on `run_blocks fuel C fn s0` >> gvs[terminates_def]) >>
  drule finite_run_entry_active >> strip_tac >>
  `p = s1` by gvs[enters_block_def] >>
  qabbrev_tac `q = JointConfig [] [] FEMPTY entry_taint fn inst' s1 [] FEMPTY []
    [OriginInitial s0; OriginObserve (OriginSnapshot fn [] FEMPTY FEMPTY inst' s1)]` >>
  `joint_initial vs C q` by
    (simp[Abbr`q`] >> metis_tac[joint_initial_entry]) >>
  `ALL_DISTINCT (fn_labels fn) /\ EVERY (\f. ALL_DISTINCT (fn_labels f)) C.ctx_functions`
    by (fs[inliner_shape_ok_def, EVERY_MEM, wf_function_def] >>
        metis_tac[lookup_function_MEM]) >>
  qpat_assum `finite_run C fn s0 r`
    (mp_tac o MATCH_MP (cj 3 finite_decoration_complete)) >>
  disch_then (qspecl_then [`q`, `0`, `s1`] mp_tac) >>
  simp[Abbr`q`, decoration_entry_def, decoration_at_def] >>
  metis_tac[]
QED

Theorem inl_terminating_context_path:
  run_context fuel C vs = r /\ terminates r /\ inliner_shape_ok C ==>
  ?q w qe.
    joint_initial vs C q /\ joint_segment C q w qe /\ decoration_finish C r qe
Proof
  strip_tac >> drule_all inl_finite_context_start >> strip_tac >>
  metis_tac[cj 3 decorated_execution_segment, cj 3 decorated_execution_finish]
QED

Definition inl_occurrence_at_def:
  inl_occurrence_at vs C (JointConfig stk PG G tn fn inst s oms om hs h)
    n a U B HP H <=>
    occ_frame_reachable vs C stk PG G tn fn inst s n a U B HP H
End

Theorem inl_occurrence_initial:
  joint_initial vs C q ==> inl_occurrence_at vs C q 1 0 [] FEMPTY [] FEMPTY
Proof
  simp[Once joint_initial_cases] >> rpt strip_tac >>
  simp[inl_occurrence_at_def] >> metis_tac[occ_frame_reachable_entry]
QED

Theorem inl_occurrence_transition:
  inl_occurrence_at vs C q n a U B HP H /\ joint_transition C q ev q' ==>
  ?n' a' U' B' HP' H'. inl_occurrence_at vs C q' n' a' U' B' HP' H'
Proof
  simp[Once joint_transition_cases] >> rpt strip_tac >>
  gvs[inl_occurrence_at_def]
  >- metis_tac[occ_frame_reachable_next]
  >- metis_tac[occ_frame_reachable_block]
  >- metis_tac[occ_frame_reachable_call] >>
  Cases_on `U`
  >- (drule occ_frame_reachable_stack_length >> simp[]) >>
  metis_tac[occ_frame_reachable_ret]
QED

Theorem inl_occurrence_segment:
  !w q qe n a U B HP H.
    inl_occurrence_at vs C q n a U B HP H /\ joint_segment C q w qe ==>
    ?n' a' U' B' HP' H'. inl_occurrence_at vs C qe n' a' U' B' HP' H'
Proof
  Induct >> simp[joint_segment_def] >- metis_tac[] >>
  Cases_on `h` >>
  simp[joint_segment_def] >> metis_tac[inl_occurrence_transition]
QED

Theorem inl_occurrence_geometry:
  !vs C stk PG G tn fn inst s n a U B HP H.
    occ_frame_reachable vs C stk PG G tn fn inst s n a U B HP H ==>
    vs.vs_allocas = FEMPTY /\ ptr_discipline lo C vs ==>
    occurrence_natural_geometry lo a U B stk s
Proof
  ho_match_mp_tac occ_frame_reachable_strongind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> strip_tac
  >- simp[occurrence_natural_geometry_empty]
  >- (`occurrence_annotation_ok (dyn_floor C vs) n a U B HP H stk PG G s` by
        (drule occ_frame_reachable_annotation >>
         disch_then (qspec_then `lo` mp_tac) >> simp[]) >>
      `lo <= s.vs_alloca_next` by
        (drule occ_frame_reachable_projection >> strip_tac >>
         drule ld_frame_reachable_current_initial_frontier >>
         fs[ptr_discipline_def] >> decide_tac) >>
      fs[] >> drule_all occurrence_geometry_next >> simp[])
  >- (fs[] >> metis_tac[occurrence_geometry_block])
  >- (drule occ_frame_reachable_annotation >> disch_then (qspec_then `lo` mp_tac) >>
      simp[] >> strip_tac >>
      fs[] >> drule_all occurrence_geometry_call >> simp[]) >>
  drule occ_frame_reachable_annotation >> disch_then (qspec_then `lo` mp_tac) >>
  simp[] >> strip_tac >>
  fs[] >> drule_all occurrence_geometry_return >> simp[]
QED

Theorem inl_scalar_operand_provenance:
  occ_frame_reachable vs C stk PG G tn fn inst s n a U B HP H /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (a::MAP (\u. u.of_owner) U) H G /\
  active_inst fn inst s /\ MEM op inst.inst_operands /\
  ~MEM inst.inst_opcode [INVOKE;LT;GT;EQ] /\
  ~is_pointer_preserving_op inst.inst_opcode /\
  (FILTER ($= op) inst.inst_operands = [op] ==>
    !ops. mem_read_ops inst = SOME ops \/ mem_write_ops inst = SOME ops ==>
      ops.iao_ofst <> op) ==>
  op_prov G op = NONE /\ op_prov H op = NONE
Proof
  strip_tac >>
  drule occ_frame_reachable_projection >> strip_tac >>
  drule frame_reachable_prov_support >> disch_then (qspec_then `P` mp_tac) >>
  simp[] >> strip_tac >>
  `ptr_use_ok P (fn_pv P fn) inst` by
    (fs[EVERY_MEM, fn_ptr_ok_def] >>
     metis_tac[active_inst_mem_fn_insts]) >>
  `op_prov G op = NONE` by
    (Cases_on `op` >> simp[op_prov_def] >> rename1 `FLOOKUP G v` >>
     Cases_on `FLOOKUP G v` >> simp[] >>
     `v IN fn_pv P fn` by (fs[SUBSET_DEF, FLOOKUP_DEF] >> metis_tac[]) >>
     fs[ptr_use_ok_def] >> metis_tac[]) >>
  drule occurrence_op_erasure >> disch_then (qspec_then `op` mp_tac) >>
  Cases_on `op_prov H op` >> simp[occurrence_param_ok_def]
QED

Triviality inl_clone_reserved_label:
  label_positions_ok inst /\ MEM (Label l) inst.inst_operands /\
  ~MEM inst.inst_opcode [JMP;JNZ;PHI;INVOKE] ==> reserved_label l
Proof
  strip_tac >>
  Cases_on `inst.inst_opcode = CODECOPY`
  >- (qpat_x_assum `label_positions_ok _` mp_tac >>
      simp[label_positions_ok_def, CasePreds ["list", "operand"]] >>
      strip_tac >> gvs[EVERY_MEM] >> res_tac >>
      fs[is_label_operand_def, reserved_label_def]) >>
  qpat_x_assum `label_positions_ok _` mp_tac >>
  Cases_on `inst.inst_opcode` >> gvs[label_positions_ok_def, MEM] >>
  rpt strip_tac
  >~ [`inst.inst_opcode = ADD`]
  >- (BasicProvers.every_case_tac >> gvs[EVERY_MEM] >> res_tac >>
      fs[is_label_operand_def, reserved_label_def]) >>
  gvs[EVERY_MEM] >> res_tac >> fs[is_label_operand_def]
QED

Theorem inl_clone_value_operands:
  fn_shape_ok fn /\ active_inst fn inst s /\
  ~MEM inst.inst_opcode [JMP;JNZ;PHI;INVOKE] ==>
  MAP (clone_operand p (fn_labels fn)) inst.inst_operands =
  MAP (\op. case op of Var v => Var (STRCAT p v) | _ => op) inst.inst_operands
Proof
  strip_tac >>
  `label_positions_ok inst` by
    (fs[fn_shape_ok_def, inst_shape_ok_def, EVERY_MEM] >>
     metis_tac[active_inst_mem_fn_insts]) >>
  irule MAP_CONG >> simp[] >> Cases >> simp[clone_operand_def] >>
  rpt strip_tac >> drule_all inl_clone_reserved_label >>
  fs[fn_labels_def, fn_shape_ok_def, MEM_MAP, EVERY_MEM] >> metis_tac[]
QED

Theorem inl_context_result_cases:
  run_context fuel C vs = r /\ terminates r /\ inliner_shape_ok C ==>
  (?post. r = Halt post) \/ (?tag post. r = Abort tag post)
Proof
  strip_tac >> drule_all ld_run_context_entry >> strip_tac >>
  `fn.fn_name = name` by metis_tac[lookup_function_selected_name] >>
  `ctx_wf C` by
    (fs[inliner_shape_ok_def, LET_THM, ctx_wf_def, ctx_has_entry_def,
        ctx_distinct_fn_names_def, ctx_fn_names_def, MEM_MAP] >>
     metis_tac[lookup_function_MEM]) >>
  `MEM fn (reachable_ctx C).ctx_functions` by
    (simp[reachable_ctx_def, MEM_FILTER] >>
     metis_tac[fcg_analyze_entry_reachable, lookup_function_MEM]) >>
  `entry_fn_no_return fn` by
    (fs[inliner_shape_ok_def, LET_THM, o1_ctx_shape_def, EVERY_MEM] >>
     qpat_x_assum `!e. MEM e _ ==> o1_fn_shape _ e` (drule_then mp_tac) >>
     simp[o1_fn_shape_def, reachable_ctx_def]) >>
  `!ret post. run_context fuel C vs <> IntRet ret post` by
    (rpt gen_tac >> irule venomRetPropsTheory.run_context_not_int_ret >>
     gvs[entry_fn_no_return_def] >> metis_tac[optionTheory.SOME_11]) >>
  Cases_on `r` >> gvs[terminates_def] >> metis_tac[run_blocks_not_OK]
QED

Theorem inl_execution_prefix_after_block:
  (!C i s r. finite_step C i s r ==> T) /\
  (!C bb s r. finite_block C bb s r ==> !fn entry inst dest next post.
    r = OK post /\
    ALL_DISTINCT (fn_labels fn) /\
    execution_prefix C fn entry inst s /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    enters_block fn post dest /\ active_inst fn next dest ==>
    execution_prefix C fn entry next dest) /\
  (!C fn s r. finite_run C fn s r ==> T)
Proof
  ho_match_mp_tac finite_step_strongind >> simp[] >> rpt conj_tac
  >- (rpt strip_tac >> Cases_on `post.vs_halted` >> gvs[] >>
      `inst = i` by
        (drule execution_prefix_active >> strip_tac >>
         drule_all active_inst_block_lookup >> gvs[]) >>
      fs[finite_step_iff] >> metis_tac[execution_prefix_block,execution_prefix_active]) >>
  rpt strip_tac >> gvs[] >>
  rename1 `finite_step C i s (OK mid)` >>
  `inst = i` by
    (drule execution_prefix_active >> strip_tac >>
     drule_all active_inst_block_lookup >> gvs[]) >>
  drule_all_then strip_assume_tac finite_step_nonterminator_control >>
  `?j. active_inst fn j (mid with vs_inst_idx := SUC s.vs_inst_idx)` by
    metis_tac[finite_block_next_active] >>
  first_x_assum irule >> simp[] >>
  irule_at Any execution_prefix_next >>
  fs[finite_step_iff] >> metis_tac[execution_prefix_active]
QED

Triviality inl_invoke_suffix_nonphi:
  bb_well_formed bb /\ i < LENGTH bb.bb_instructions /\
  (EL i bb.bb_instructions).inst_opcode = INVOKE ==>
  EVERY (\inst. inst.inst_opcode <> PHI) (DROP (i+1) bb.bb_instructions)
Proof
  simp[EVERY_MEM, MEM_EL] >> rpt strip_tac >>
  `n + (i+1) < LENGTH bb.bb_instructions` by decide_tac >>
  `EL n (DROP (i+1) bb.bb_instructions) = EL (n + (i+1)) bb.bb_instructions` by
    (irule EL_DROP >> decide_tac) >>
  fs[bb_well_formed_def] >>
  qpat_assum `!i j. _` (qspecl_then [`i`, `n + (i+1)`] mp_tac) >>
  `i < n + (i+1)` by decide_tac >>
  `n + (i+1) = i + (n+1)` by decide_tac >>
  impl_tac >- metis_tac[] >> asm_simp_tac (srw_ss()) []
QED

Theorem inl_enter_return_block:
  inline_one_site caller callee site_id ist = SOME (fn',ist') /\
  find_invoke_site callee.fn_name site_id caller.fn_blocks 0 = SOME (b,i) /\
  oEL b caller.fn_blocks = SOME source_bb /\
  bb_well_formed source_bb /\ i < LENGTH source_bb.bb_instructions /\
  (EL i source_bb.bb_instructions).inst_opcode = INVOKE /\
  r = return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter /\
  ~MEM r (fn_labels caller) ==>
  ?tb. lookup_block r fn'.fn_blocks = SOME tb /\
       MAP inline_inst_fields tb.bb_instructions =
         MAP inline_inst_fields (DROP (SUC i) source_bb.bb_instructions) /\
       enters_block fn' (jump_to r t) (jump_to r t)
Proof
  strip_tac >>
  qabbrev_tac `suffix = DROP (SUC i) source_bb.bb_instructions` >>
  `lookup_block r (SND (inline_call_site (inline_prefix ist.is_inline_count)
      r ist.is_next_inst_id caller callee b i)).fn_blocks =
      SOME <|bb_label := r; bb_instructions := suffix|>` by
    (simp[Abbr`suffix`] >> irule inline_call_site_lookup_return >> simp[] >>
     metis_tac[]) >>
  mp_tac (Q.INST [`l` |-> `r`, `ret` |-> `r`, `p` |-> `inline_prefix ist.is_inline_count`,
      `lbl` |-> `source_bb.bb_label`, `bb` |-> `<|bb_label := r; bb_instructions := suffix|>`]
    (SPEC_ALL inline_one_site_lookup_fields)) >>
  impl_tac >- (asm_rewrite_tac []) >>
  disch_then (qx_choose_then `tb` strip_assume_tac) >>
  qpat_x_assum `r = return_block_label _ _` (K ALL_TAC) >>
  `!inst. MEM inst suffix ==> inst.inst_opcode <> PHI` by
    (simp[Abbr`suffix`, GSYM EVERY_MEM, ADD1] >>
     irule inl_invoke_suffix_nonphi >> simp[]) >>
  `MAP (\inst. if inst.inst_opcode <> PHI then inst
               else subst_label_inst source_bb.bb_label r inst) suffix = suffix` by
    (CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [GSYM (CONJUNCT1 MAP_ID)])) >>
     PURE_REWRITE_TAC [MAP_EQ_f] >> simp[]) >>
  `MAP inline_inst_fields tb.bb_instructions = MAP inline_inst_fields suffix` by
    (qpat_x_assum `MAP inline_inst_fields tb.bb_instructions = _` mp_tac >>
     simp[] >>
     Cases_on `MEM r (bb_succs <|bb_label := r; bb_instructions := suffix|>)` >> simp[]) >>
  `EVERY (\inst. inst.inst_opcode <> PHI) tb.bb_instructions` by
    (qpat_assum `MAP inline_inst_fields tb.bb_instructions = MAP inline_inst_fields suffix`
      (mp_tac o AP_TERM
        ``EVERY (\x. FST x <> PHI) : (opcode # operand list # string list) list -> bool``) >>
     simp[EVERY_MAP, combinTheory.o_DEF, inline_inst_fields_def, EVERY_MEM]) >>
  qexists_tac `tb` >>
  simp[enters_block_def, jump_to_def, eval_phis_no_phis, no_phis_phi_prefix_length_zero]
QED

Theorem inl_eval_caller_phi:
  inl_vars_agree sites dyn f t /\ f.if_var = I /\
  f.if_state.vs_labels = t.vs_labels /\
  f.if_state.vs_prev_bb = SOME prev /\
  t.vs_prev_bb = SOME (if repair /\ prev = old then fresh else prev) /\
  inline_inst_fields target =
    inline_inst_fields (if repair then subst_label_inst old fresh phi else phi) /\
  phi_well_formed phi.inst_operands /\
  EVERY (\op. !l. op = Label l ==> MEM l labels) phi.inst_operands /\
  MEM prev labels /\ ~MEM fresh labels /\
  (!w x. lookup_var w f.if_state = SOME x /\ retpc_var f.if_fn w ==>
         ?y. lookup_var w t = SOME y) /\
  MEM phi (fn_insts f.if_fn) /\ phi.inst_opcode = PHI /\
  eval_one_phi f.if_state phi = SOME (v,x) ==>
  ?y. eval_one_phi t target = SOME (f.if_var v,y) /\
      (~retpc_var f.if_fn v ==>
       inl_value_agree sites dyn (phi_prov f.if_state.vs_prev_bb f.if_occ phi)
         (phi_prov f.if_state.vs_prev_bb f.if_prov phi)
         (phi_taint f.if_state.vs_prev_bb (tn with t_var := f.if_tvar) phi) x y)
Proof
  strip_tac >>
  mp_tac (Q.INST [`ops` |-> `phi.inst_operands`]
    (SPEC_ALL inline_resolve_phi_supported_repair)) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `target.inst_outputs = phi.inst_outputs /\
   target.inst_operands =
     (if repair then MAP (subst_label_op old fresh) phi.inst_operands
      else phi.inst_operands)` by
    (Cases_on `repair` >> gvs[inline_inst_fields_def, subst_label_inst_def]) >>
  qpat_x_assum `eval_one_phi f.if_state phi = SOME (v,x)` mp_tac >>
  simp[eval_one_phi_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  rename1 `eval_operand op f.if_state = SOME x` >>
  rename1 `phi.inst_outputs = [dest]` >>
  simp[eval_one_phi_def, phi_prov_def, phi_taint_def] >>
  mp_tac (Q.INST [`out` |-> `dest`] (SPEC_ALL inl_eval_copy_operand)) >>
  impl_tac
  >- (simp[] >> rpt strip_tac >> gvs[eval_operand_def] >>
      metis_tac[guarded_phi_classification, MEM]) >>
  Cases_on `op` >> simp[]
QED

Triviality inl_clone_resolve_phi:
  !ops. phi_well_formed ops /\
    EVERY (\op. !l. op = Label l ==> MEM l labels) ops /\
    resolve_phi prev ops = SOME op ==>
    ?v. op = Var v /\
        resolve_phi (STRCAT p prev) (MAP (clone_operand p labels) ops) =
          SOME (Var (STRCAT p v))
Proof
  recInduct phi_well_formed_ind >>
  rw[phi_well_formed_def, resolve_phi_def, clone_operand_def] >>
  gvs[resolve_phi_def, STRCAT_11] >> metis_tac[]
QED

Theorem inl_eval_clone_phi:
  inl_vars_agree sites dyn f t /\ f.if_var = STRCAT p /\
  f.if_state.vs_labels = t.vs_labels /\
  f.if_state.vs_prev_bb = SOME prev /\
  t.vs_prev_bb = SOME (STRCAT p prev) /\
  inline_inst_fields target = inline_inst_fields (clone_instruction p labels phi) /\
  phi_well_formed phi.inst_operands /\
  EVERY (\op. !l. op = Label l ==> MEM l labels) phi.inst_operands /\
  (!w x. lookup_var w f.if_state = SOME x /\ retpc_var f.if_fn w ==>
         ?y. lookup_var (f.if_var w) t = SOME y) /\
  MEM phi (fn_insts f.if_fn) /\ phi.inst_opcode = PHI /\
  eval_one_phi f.if_state phi = SOME (v,x) ==>
  ?y. eval_one_phi t target = SOME (f.if_var v,y) /\
      (~retpc_var f.if_fn v ==>
       inl_value_agree sites dyn (phi_prov f.if_state.vs_prev_bb f.if_occ phi)
         (phi_prov f.if_state.vs_prev_bb f.if_prov phi)
         (phi_taint f.if_state.vs_prev_bb (tn with t_var := f.if_tvar) phi) x y)
Proof
  strip_tac >>
  qpat_x_assum `eval_one_phi f.if_state phi = SOME (v,x)` mp_tac >>
  simp[eval_one_phi_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  drule_all inl_clone_resolve_phi >>
  disch_then (qspec_then `p` strip_assume_tac) >> gvs[] >>
  rename1 `eval_operand (Var u) f.if_state = SOME x` >>
  rename1 `phi.inst_outputs = [dest]` >>
  fs[inline_inst_fields_def, clone_instruction_def] >>
  simp[eval_one_phi_def, phi_prov_def, phi_taint_def] >>
  mp_tac (Q.INST [`out` |-> `dest`, `op` |-> `Var u`] (SPEC_ALL inl_eval_copy_operand)) >>
  impl_tac
  >- (simp[] >> rpt strip_tac >> gvs[eval_operand_def] >>
      metis_tac[guarded_phi_classification, MEM]) >>
  simp[]
QED

Theorem inl_parallel_phis:
  !instrs tinstrs post.
    inl_R lo D tn sites dyn clone_ids (f::rest) t /\ INJ f.if_var UNIV UNIV /\
    eval_phis f.if_state instrs = OK post /\
    (!inst v g u. MEM inst instrs /\ v IN set inst.inst_outputs /\
      MEM g rest /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> f.if_var v) /\
    LIST_REL (\i j. (i.inst_opcode = PHI <=> j.inst_opcode = PHI) /\
      (i.inst_opcode = PHI ==> !v x. eval_one_phi f.if_state i = SOME (v,x) ==>
        ?y. eval_one_phi t j = SOME (f.if_var v,y) /\
          (~retpc_var f.if_fn v ==>
            inl_value_agree sites dyn (phi_prov f.if_state.vs_prev_bb f.if_occ i)
              (phi_prov f.if_state.vs_prev_bb f.if_prov i)
              (phi_taint f.if_state.vs_prev_bb (tn with t_var := f.if_tvar) i) x y)))
      instrs tinstrs ==>
    ?target. eval_phis t tinstrs = OK target /\
      inl_R lo D tn sites dyn clone_ids
        ((f with <| if_state := post;
           if_occ := phis_prov f.if_state.vs_prev_bb f.if_occ instrs;
           if_prov := phis_prov f.if_state.vs_prev_bb f.if_prov instrs;
           if_tvar := phis_taint f.if_state.vs_prev_bb
             (tn with t_var := f.if_tvar) instrs |>)::rest) target
Proof
  Induct >> Cases_on `tinstrs` >> simp[eval_phis_def, phis_prov_def, phis_taint_def] >>
  rpt gen_tac >> strip_tac >>
  rename1 `sphi.inst_opcode = PHI <=> tphi.inst_opcode = PHI` >>
  Cases_on `sphi.inst_opcode = PHI` >> gvs[AllCaseEqs()] >>
  rename1 `eval_one_phi f.if_state sphi = SOME (dest,value)` >>
  `sphi.inst_outputs = [dest]` by fs[eval_one_phi_def, AllCaseEqs()] >>
  qpat_x_assum `!tt. _ ==> ?target. _` (qspec_then `t'` mp_tac) >>
  impl_tac >- (simp[] >> metis_tac[]) >>
  disch_then (qx_choose_then `target` strip_assume_tac) >>
  qexists_tac `update_var (f.if_var dest) y target` >>
  simp[] >>
  qmatch_goalsub_abbrev_tac `inl_R _ _ _ _ _ _ (next::rest) _` >>
  qabbrev_tac `mid = f with <|if_state := s'';
    if_occ := phis_prov f.if_state.vs_prev_bb f.if_occ instrs;
    if_prov := phis_prov f.if_state.vs_prev_bb f.if_prov instrs;
    if_tvar := phis_taint f.if_state.vs_prev_bb (tn with t_var := f.if_tvar) instrs|>` >>
  mp_tac (Q.INST [`f` |-> `mid`, `f'` |-> `next`, `t` |-> `target`,
    `v` |-> `dest`, `x` |-> `value`, `fs` |-> `rest`] (SPEC_ALL inl_R_write)) >>
  impl_tac
  >- (simp[Abbr`next`, Abbr`mid`, INJ_DEF, set_prov_def, set_var_taint_def,
        FLOOKUP_UPDATE, FLOOKUP_DRESTRICT, op_taint_def, AllCaseEqs()] >>
      Cases_on `phi_prov f.if_state.vs_prev_bb f.if_occ sphi` >>
      Cases_on `phi_prov f.if_state.vs_prev_bb f.if_prov sphi` >>
      gvs[FLOOKUP_UPDATE, FLOOKUP_DRESTRICT, INJ_DEF] >> metis_tac[]) >>
  simp[Abbr`mid`]
QED

Triviality inl_mapped_phis:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\
  INJ f.if_var UNIV UNIV /\
  (!g u v. MEM g rest /\ u IN FDOM g.if_state.vs_vars ==>
           g.if_var u <> f.if_var v) /\
  eval_phis f.if_state instrs = OK post /\
  (!i. (rewrite i).inst_opcode = i.inst_opcode) /\
  (!i j v x. MEM i instrs /\ i.inst_opcode = PHI /\
    inline_inst_fields j = inline_inst_fields (rewrite i) /\
    eval_one_phi f.if_state i = SOME (v,x) ==>
    ?y. eval_one_phi t j = SOME (f.if_var v,y) /\
        (~retpc_var f.if_fn v ==>
         inl_value_agree sites dyn (phi_prov f.if_state.vs_prev_bb f.if_occ i)
           (phi_prov f.if_state.vs_prev_bb f.if_prov i)
           (phi_taint f.if_state.vs_prev_bb (tn with t_var := f.if_tvar) i) x y)) /\
  MAP inline_inst_fields (TAKE (phi_prefix_length tinstrs) tinstrs) =
  MAP (inline_inst_fields o rewrite) (TAKE (phi_prefix_length instrs) instrs) ==>
  ?target. eval_phis t tinstrs = OK target /\
    inl_R lo D tn sites dyn clone_ids
      ((f with <| if_state := post;
         if_occ := phis_prov f.if_state.vs_prev_bb f.if_occ instrs;
         if_prov := phis_prov f.if_state.vs_prev_bb f.if_prov instrs;
         if_tvar := phis_taint f.if_state.vs_prev_bb
           (tn with t_var := f.if_tvar) instrs |>)::rest) target
Proof
  strip_tac >>
  qabbrev_tac `phis = TAKE (phi_prefix_length instrs) instrs` >>
  qabbrev_tac `tphis = TAKE (phi_prefix_length tinstrs) tinstrs` >>
  qpat_x_assum `MAP _ tphis = MAP _ phis` mp_tac >>
  simp[LIST_EQ_REWRITE, EL_MAP] >> strip_tac >>
  qpat_x_assum `eval_phis f.if_state instrs = _` mp_tac >>
  PURE_ONCE_REWRITE_TAC [scfg_eval_phis_take_prefix, phis_prov_prefix, phis_taint_prefix] >>
  EVERY_ASSUM (fn th => if can (match_term ``Abbrev (_ = _)``) (concl th) then
    PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)] else ALL_TAC) >>
  strip_tac >>
  mp_tac (Q.SPECL [`phis`, `tphis`, `post`] inl_parallel_phis) >>
  asm_simp_tac (srw_ss()) [LIST_REL_EL_EQN] >> disch_then irule >>
  gen_tac >> strip_tac >>
  rename1 `k < LENGTH phis` >>
  `MEM (EL k phis) instrs` by (simp[Abbr`phis`] >> metis_tac[EL_MEM, MEM_TAKE]) >>
  `inline_inst_fields (EL k tphis) = inline_inst_fields (rewrite (EL k phis))`
    by (first_x_assum (qspec_then `k` mp_tac) >> simp[EL_MAP]) >>
  `(EL k tphis).inst_opcode = (EL k phis).inst_opcode` by
    fs[inline_inst_fields_def] >>
  simp[] >> metis_tac[]
QED

Theorem inl_caller_phis:
  inl_R lo D tn sites dyn clone_ids [f] t /\ f.if_var = I /\
  f.if_state.vs_prev_bb = SOME prev /\
  t.vs_prev_bb = SOME (if repair /\ prev = old then fresh else prev) /\
  MEM prev labels /\ ~MEM fresh labels /\
  (!w x. lookup_var w f.if_state = SOME x /\ retpc_var f.if_fn w ==>
         ?y. lookup_var w t = SOME y) /\
  eval_phis f.if_state instrs = OK post /\
  EVERY (\i. MEM i (fn_insts f.if_fn) /\
    (i.inst_opcode = PHI ==> phi_well_formed i.inst_operands /\
     EVERY (\op. !l. op = Label l ==> MEM l labels) i.inst_operands)) instrs /\
  MAP inline_inst_fields (TAKE (phi_prefix_length tinstrs) tinstrs) =
  MAP (\i. inline_inst_fields (if repair then subst_label_inst old fresh i else i))
    (TAKE (phi_prefix_length instrs) instrs) ==>
  ?target. eval_phis t tinstrs = OK target /\
    inl_R lo D tn sites dyn clone_ids
      [f with <| if_state := post;
         if_occ := phis_prov f.if_state.vs_prev_bb f.if_occ instrs;
         if_prov := phis_prov f.if_state.vs_prev_bb f.if_prov instrs;
         if_tvar := phis_taint f.if_state.vs_prev_bb
           (tn with t_var := f.if_tvar) instrs |>] target
Proof
  strip_tac >>
  `inl_vars_agree sites dyn f t /\ f.if_state.vs_labels = t.vs_labels` by
    fs[inl_R_def, LET_THM] >>
  `!i. (if repair then subst_label_inst old fresh i else i).inst_opcode =
       i.inst_opcode` by (Cases_on `repair` >> simp[subst_label_inst_def]) >>
  mp_tac (Q.INST [`rest` |-> `[]`,
    `rewrite` |-> `\i. if repair then subst_label_inst old fresh i else i`]
    (SPEC_ALL inl_mapped_phis)) >>
  simp[combinTheory.o_DEF, INJ_DEF] >>
  disch_then irule >> rpt strip_tac >>
  mp_tac (Q.INST [`target` |-> `j`, `phi` |-> `i`]
    (SPEC_ALL inl_eval_caller_phi)) >>
  impl_tac >- (simp[subst_label_inst_def, EVERY_MEM] >> fs[EVERY_MEM] >> metis_tac[]) >>
  simp[]
QED

Theorem inl_clone_phis:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_var = STRCAT p /\
  (!g u v. MEM g rest /\ u IN FDOM g.if_state.vs_vars ==>
           g.if_var u <> STRCAT p v) /\
  f.if_state.vs_prev_bb = SOME prev /\ t.vs_prev_bb = SOME (STRCAT p prev) /\
  (!w x. lookup_var w f.if_state = SOME x /\ retpc_var f.if_fn w ==>
         ?y. lookup_var (STRCAT p w) t = SOME y) /\
  eval_phis f.if_state instrs = OK post /\
  EVERY (\i. MEM i (fn_insts f.if_fn) /\
    (i.inst_opcode = PHI ==> phi_well_formed i.inst_operands /\
     EVERY (\op. !l. op = Label l ==> MEM l labels) i.inst_operands)) instrs /\
  MAP inline_inst_fields (TAKE (phi_prefix_length tinstrs) tinstrs) =
  MAP (inline_inst_fields o clone_instruction p labels)
    (TAKE (phi_prefix_length instrs) instrs) ==>
  ?target. eval_phis t tinstrs = OK target /\
    inl_R lo D tn sites dyn clone_ids
      ((f with <| if_state := post;
         if_occ := phis_prov f.if_state.vs_prev_bb f.if_occ instrs;
         if_prov := phis_prov f.if_state.vs_prev_bb f.if_prov instrs;
         if_tvar := phis_taint f.if_state.vs_prev_bb
           (tn with t_var := f.if_tvar) instrs |>)::rest) target
Proof
  strip_tac >>
  `inl_vars_agree sites dyn f t /\ f.if_state.vs_labels = t.vs_labels` by
    fs[inl_R_def, LET_THM] >>
  mp_tac (Q.INST [`rewrite` |-> `clone_instruction p labels`] (SPEC_ALL inl_mapped_phis)) >>
  simp[INJ_DEF, STRCAT_11, clone_instruction_def] >>
  disch_then irule >> rpt strip_tac >>
  mp_tac (Q.INST [`target` |-> `j`, `phi` |-> `i`] (SPEC_ALL inl_eval_clone_phi)) >>
  impl_tac >- (simp[clone_instruction_def, EVERY_MEM] >> fs[EVERY_MEM] >> metis_tac[]) >>
  simp[]
QED

Triviality inl_rewrite_nonphi:
  i.inst_opcode <> PHI ==>
  FST (rewrite_inline_inst args outs r i k) <> [] /\
  EVERY (\j. j.inst_opcode <> PHI) (FST (rewrite_inline_inst args outs r i k))
Proof
  Cases_on `is_param_opcode i.inst_opcode` >> Cases_on `k < LENGTH args` >>
  Cases_on `i.inst_opcode = RET \/ i.inst_opcode = RETFMP` >>
  rw[rewrite_inline_inst_def, LET_THM, EVERY_MEM, MEM_MAPi] >> gvs[]
QED

Triviality inl_rewrite_clone_phis:
  !instrs k.
    let target = FST (rewrite_inline_insts args outs r
      (MAP (clone_instruction p labels) instrs) k) in
    TAKE (phi_prefix_length target) target =
    MAP (clone_instruction p labels) (TAKE (phi_prefix_length instrs) instrs)
Proof
  Induct >> simp[LET_THM, rewrite_inline_insts_def, phi_prefix_length_def, pairTheory.UNCURRY] >>
  gen_tac >> gen_tac >>
  Cases_on `h.inst_opcode = PHI`
  >- (simp[rewrite_inline_inst_def, clone_instruction_def, is_param_opcode_def,
           phi_prefix_length_def] >> first_x_assum (qspec_then `k` mp_tac) >>
      simp[clone_instruction_def]) >>
  qabbrev_tac `head_insts = FST (rewrite_inline_inst args outs r
                                           (clone_instruction p labels h) k)` >>
  `head_insts <> [] /\ EVERY (\j. j.inst_opcode <> PHI) head_insts` by
    (simp[Abbr`head_insts`] >> irule inl_rewrite_nonphi >> simp[clone_instruction_def]) >>
  Cases_on `head_insts` >> gvs[phi_prefix_length_def]
QED

Theorem inl_site_clone_phi_prefix:
  inline_one_site caller callee site_id ist = SOME (fn',ist') /\
  find_invoke_site callee.fn_name site_id caller.fn_blocks 0 = SOME (b,i) /\
  oEL b caller.fn_blocks = SOME source /\ wf_function caller /\
  p = inline_prefix ist.is_inline_count /\ r = return_block_label p ist.is_label_counter /\
  ~MEM r (fn_labels caller) /\ i < LENGTH source.bb_instructions /\
  (EL i source.bb_instructions).inst_opcode = INVOKE /\
  lookup_block lbl callee.fn_blocks = SOME cb /\
  ~MEM (STRCAT p lbl) (fn_labels caller) /\ STRCAT p lbl <> r /\
  cb.bb_instructions <> [] ==>
  ?tb. lookup_block (STRCAT p lbl) fn'.fn_blocks = SOME tb /\
    MAP inline_inst_fields (TAKE (phi_prefix_length tb.bb_instructions) tb.bb_instructions) =
    MAP (inline_inst_fields o clone_instruction p (fn_labels callee))
      (TAKE (phi_prefix_length cb.bb_instructions) cb.bb_instructions)
Proof
  strip_tac >>
  Cases_on `cb.bb_instructions` >- fs[] >>
  mp_tac (Q.INST [`pre` |-> `[]`, `inst` |-> `h`, `post` |-> `t`]
    (SPEC_ALL inl_site_clone_fetch)) >>
  impl_tac >- (asm_rewrite_tac[] >> simp[]) >>
  simp_tac (srw_ss()) [LET_THM, rewrite_inline_insts_def, pairTheory.UNCURRY,
                         Excl "MAP_APPEND"] >>
  disch_then (qx_choose_then `tb` strip_assume_tac) >>
  qexists_tac `tb` >> asm_rewrite_tac[] >>
  drule inline_fields_phi_prefix_contents >> disch_then (fn th => PURE_REWRITE_TAC [th]) >>
  mp_tac (Q.SPECL [`h::t`, `0`] (Q.INST
    [`args` |-> `rotate_invoke_ops (EL i source.bb_instructions).inst_operands`,
     `outs` |-> `(EL i source.bb_instructions).inst_outputs`,
     `labels` |-> `fn_labels callee`] inl_rewrite_clone_phis)) >>
  simp[LET_THM, rewrite_inline_insts_def, pairTheory.UNCURRY, MAP_MAP_o]
QED

Triviality inl_block_phi_length:
  LENGTH (TAKE (phi_prefix_length xs) xs) = phi_prefix_length xs
Proof
  simp[LENGTH_TAKE_EQ, phi_prefix_length_le]
QED

Triviality inl_entered_phis:
  lookup_block t.vs_current_bb fn.fn_blocks = SOME tb /\
  eval_phis t tb.bb_instructions = OK tp /\
  inl_R lo D tn sites dyn clone_ids (f::rest) tp ==>
  enters_block fn t (tp with vs_inst_idx := phi_prefix_length tb.bb_instructions) /\
  inl_R lo D tn sites dyn clone_ids
    ((f with if_state := f.if_state with vs_inst_idx := k)::rest)
    (tp with vs_inst_idx := phi_prefix_length tb.bb_instructions)
Proof
  strip_tac >> conj_tac >- metis_tac[enters_block_def] >>
  `f.if_state with <|vs_prev_bb := f.if_state.vs_prev_bb;
      vs_current_bb := f.if_state.vs_current_bb; vs_inst_idx := k|> =
    f.if_state with vs_inst_idx := k` by simp[venom_state_component_equality] >>
  `tp with <|vs_prev_bb := tp.vs_prev_bb; vs_current_bb := tp.vs_current_bb;
              vs_inst_idx := phi_prefix_length tb.bb_instructions|> =
    tp with vs_inst_idx := phi_prefix_length tb.bb_instructions` by
    simp[venom_state_component_equality] >>
  metis_tac[inl_R_set_pc]
QED

Theorem inl_site_caller_block:
  inline_one_site caller callee site_id ist = SOME (fn',ist') /\
  find_invoke_site callee.fn_name site_id caller.fn_blocks 0 = SOME (b,i) /\
  oEL b caller.fn_blocks = SOME source /\
  r = return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter /\
  ~MEM r (fn_labels caller) /\
  f.if_fn = caller /\ f.if_var = I /\
  inl_R lo D tn sites dyn clone_ids [f] t /\
  f.if_state.vs_current_bb = lbl /\ t.vs_current_bb = lbl /\
  lookup_block lbl caller.fn_blocks = SOME bb /\
  f.if_state.vs_prev_bb = SOME pred /\ MEM pred (fn_labels caller) /\
  t.vs_prev_bb = SOME (if pred = source.bb_label then r else pred) /\
  (pred = source.bb_label ==>
    MEM bb.bb_label (bb_succs <|bb_label := r;
      bb_instructions := DROP (SUC i) source.bb_instructions|>)) /\
  (lbl = source.bb_label ==> phi_prefix_length bb.bb_instructions <= i) /\
  (!w x. lookup_var w f.if_state = SOME x /\ retpc_var caller w ==>
         ?y. lookup_var w t = SOME y) /\
  EVERY (\j. MEM j (fn_insts caller) /\
    (j.inst_opcode = PHI ==> phi_well_formed j.inst_operands /\
      EVERY (\op. !l. op = Label l ==> MEM l (fn_labels caller)) j.inst_operands))
    bb.bb_instructions /\
  eval_phis f.if_state bb.bb_instructions = OK post ==>
  ?target.
    enters_block fn' t target /\
    inl_caller_pc source.bb_label i r
      (post with vs_inst_idx := phi_prefix_length bb.bb_instructions) target /\
    inl_R lo D tn sites dyn clone_ids
      [f with <|if_state := post with vs_inst_idx := phi_prefix_length bb.bb_instructions;
         if_occ := phis_prov f.if_state.vs_prev_bb f.if_occ bb.bb_instructions;
         if_prov := phis_prov f.if_state.vs_prev_bb f.if_prov bb.bb_instructions;
         if_tvar := phis_taint f.if_state.vs_prev_bb
           (tn with t_var := f.if_tvar) bb.bb_instructions|>] target
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all inl_site_caller_phi_prefix >> strip_tac >>
  qabbrev_tac `repair = MEM bb.bb_label (bb_succs <|bb_label := r;
    bb_instructions := DROP (SUC i) source.bb_instructions|>)` >>
  `t.vs_prev_bb = SOME (if repair /\ pred = source.bb_label then r else pred)` by
    metis_tac[] >>
  mp_tac (Q.INST [`prev` |-> `pred`, `fresh` |-> `r`,
    `old` |-> `source.bb_label`, `labels` |-> `fn_labels caller`,
    `instrs` |-> `bb.bb_instructions`, `tinstrs` |-> `tb.bb_instructions`]
    (SPEC_ALL inl_caller_phis)) >>
  impl_tac >- (Cases_on `repair` >> gvs[MAP_MAP_o, combinTheory.o_DEF, ETA_THM]) >>
  disch_then (qx_choose_then `tp` strip_assume_tac) >>
  qexists_tac `tp with vs_inst_idx := phi_prefix_length tb.bb_instructions` >>
  `phi_prefix_length tb.bb_instructions = phi_prefix_length bb.bb_instructions` by
    (Cases_on `repair` >> gvs[MAP_MAP_o] >>
     qpat_x_assum `MAP _ _ = MAP _ _` (mp_tac o Q.AP_TERM `LENGTH`) >>
     simp[inl_block_phi_length]) >>
  conj_tac >- (simp[enters_block_def] >> metis_tac[]) >>
  conj_tac
  >- (qpat_assum `eval_phis _ _ = OK post`
        (assume_tac o MATCH_MP eval_phis_preserves_current_bb) >>
      qpat_assum `eval_phis t _ = OK tp`
        (assume_tac o MATCH_MP eval_phis_preserves_current_bb) >>
      Cases_on `lbl = source.bb_label` >> gvs[inl_caller_pc_def, LET_THM]) >>
  `lookup_block t.vs_current_bb fn'.fn_blocks = SOME tb` by simp[] >>
  drule_all inl_entered_phis >> simp[]
QED

Theorem inl_site_clone_block:
  inline_one_site caller callee site_id ist = SOME (fn',ist') /\
  find_invoke_site callee.fn_name site_id caller.fn_blocks 0 = SOME (b,i) /\
  oEL b caller.fn_blocks = SOME source /\ wf_function caller /\
  p = inline_prefix ist.is_inline_count /\ r = return_block_label p ist.is_label_counter /\
  ~MEM r (fn_labels caller) /\ i < LENGTH source.bb_instructions /\
  (EL i source.bb_instructions).inst_opcode = INVOKE /\
  f.if_fn = callee /\ f.if_var = STRCAT p /\
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\
  (!g u v. MEM g rest /\ u IN FDOM g.if_state.vs_vars ==>
           g.if_var u <> STRCAT p v) /\
  f.if_state.vs_current_bb = lbl /\ t.vs_current_bb = STRCAT p lbl /\
  lookup_block lbl callee.fn_blocks = SOME cb /\
  ~MEM (STRCAT p lbl) (fn_labels caller) /\ STRCAT p lbl <> r /\
  cb.bb_instructions <> [] /\
  f.if_state.vs_prev_bb = SOME pred /\ t.vs_prev_bb = SOME (STRCAT p pred) /\
  (!w x. lookup_var w f.if_state = SOME x /\ retpc_var callee w ==>
         ?y. lookup_var (STRCAT p w) t = SOME y) /\
  EVERY (\j. MEM j (fn_insts callee) /\
    (j.inst_opcode = PHI ==> phi_well_formed j.inst_operands /\
      EVERY (\op. !l. op = Label l ==> MEM l (fn_labels callee)) j.inst_operands))
    cb.bb_instructions /\
  eval_phis f.if_state cb.bb_instructions = OK post ==>
  ?target.
    enters_block fn' t target /\
    inl_clone_pc p (post with vs_inst_idx := phi_prefix_length cb.bb_instructions) target /\
    inl_R lo D tn sites dyn clone_ids
      ((f with <|if_state := post with vs_inst_idx := phi_prefix_length cb.bb_instructions;
          if_occ := phis_prov f.if_state.vs_prev_bb f.if_occ cb.bb_instructions;
          if_prov := phis_prov f.if_state.vs_prev_bb f.if_prov cb.bb_instructions;
          if_tvar := phis_taint f.if_state.vs_prev_bb
            (tn with t_var := f.if_tvar) cb.bb_instructions|>)::rest) target
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all inl_site_clone_phi_prefix >> strip_tac >>
  mp_tac (Q.INST [`prev` |-> `pred`, `labels` |-> `fn_labels callee`,
    `instrs` |-> `cb.bb_instructions`, `tinstrs` |-> `tb.bb_instructions`]
    (SPEC_ALL inl_clone_phis)) >>
  impl_tac >- simp[] >>
  disch_then (qx_choose_then `tp` strip_assume_tac) >>
  qexists_tac `tp with vs_inst_idx := phi_prefix_length tb.bb_instructions` >>
  `phi_prefix_length tb.bb_instructions = phi_prefix_length cb.bb_instructions` by
    (qpat_x_assum `MAP _ _ = MAP _ _` (mp_tac o Q.AP_TERM `LENGTH`) >>
     simp[inl_block_phi_length]) >>
  conj_tac >- (simp[enters_block_def] >> metis_tac[]) >>
  conj_tac
  >- (qpat_assum `eval_phis _ _ = OK post`
        (assume_tac o MATCH_MP eval_phis_preserves_current_bb) >>
      qpat_assum `eval_phis t _ = OK tp`
        (assume_tac o MATCH_MP eval_phis_preserves_current_bb) >>
      simp[inl_clone_pc_def]) >>
  `lookup_block t.vs_current_bb fn'.fn_blocks = SOME tb` by metis_tac[] >>
  drule_all inl_entered_phis >> simp[]
QED

Theorem inl_site_invoke_entry:
  inline_one_site caller callee site_id ist = SOME (fn',ist') /\
  find_invoke_site callee.fn_name site_id caller.fn_blocks 0 = SOME (b,i) /\
  oEL b caller.fn_blocks = SOME source /\ wf_function caller /\ wf_function fn' /\
  p = inline_prefix ist.is_inline_count /\ r = return_block_label p ist.is_label_counter /\
  ~MEM r (fn_labels caller) /\ i < LENGTH source.bb_instructions /\
  (EL i source.bb_instructions).inst_opcode = INVOKE /\
  fn_entry_label callee = SOME lbl /\ lookup_block lbl callee.fn_blocks = SOME cb /\
  ~MEM (STRCAT p lbl) (fn_labels caller) /\ STRCAT p lbl <> r /\
  cb.bb_instructions <> [] /\ phi_prefix_length cb.bb_instructions = 0 /\
  setup_callee callee args f.if_state = SOME s /\
  t.vs_current_bb = source.bb_label /\ t.vs_inst_idx = i /\ ~t.vs_halted /\
  execution_prefix C' fn' entry j t /\ inl_R lo D tn sites dyn clone_ids [f] t ==>
  ?first.
    execution_prefix C' fn' entry first (jump_to (STRCAT p lbl) t) /\
    inl_clone_pc p s (jump_to (STRCAT p lbl) t) /\
    inl_R lo D tn sites dyn clone_ids
      [<|if_fn := callee; if_state := s; if_owner := owner; if_var := STRCAT p;
         if_alloca_id := alloc_id; if_occ := FEMPTY; if_prov := FEMPTY;
         if_tvar := FEMPTY|>; f] (jump_to (STRCAT p lbl) t)
Proof
  strip_tac >>
  mp_tac (Q.INST [`entry` |-> `lbl`] (SPEC_ALL inl_site_invoke_fetch)) >>
  impl_tac >- fs[wf_function_def] >> strip_tac >>
  `j = jmp` by
    (`ALL_DISTINCT (fn_labels fn')` by fs[wf_function_def] >>
     drule execution_prefix_active >> strip_tac >>
     drule_all active_inst_block_lookup >> strip_tac >> gvs[]) >>
  mp_tac (SPEC_ALL inl_site_clone_phi_prefix) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  simp_tac (srw_ss()) [ASSUME ``phi_prefix_length cb.bb_instructions = 0``,
     TAKE_EQ_NIL] >> strip_tac >>
  rename1 `lookup_block (STRCAT p lbl) fn'.fn_blocks = SOME tb` >>
  `tb.bb_instructions <> []` by
    (drule lookup_block_MEM >> fs[wf_function_def, bb_well_formed_def]) >>
  `enters_block fn' (jump_to (STRCAT p lbl) t) (jump_to (STRCAT p lbl) t)` by
    (qabbrev_tac `u = jump_to (STRCAT p lbl) t` >>
     `u.vs_current_bb = STRCAT p lbl /\ u.vs_inst_idx = 0` by
       simp_tac (srw_ss()) [Abbr`u`, jump_to_def] >>
     `eval_phis u tb.bb_instructions = OK u` by
       (PURE_ONCE_REWRITE_TAC [scfg_eval_phis_take_prefix] >>
        simp[eval_phis_def]) >>
     PURE_REWRITE_TAC [enters_block_def] >> qexistsl_tac [`tb`, `u`] >>
     PURE_REWRITE_TAC [ASSUME ``u.vs_current_bb = STRCAT p lbl``,
       ASSUME ``lookup_block (STRCAT p lbl) fn'.fn_blocks = SOME tb``,
       ASSUME ``eval_phis u tb.bb_instructions = OK u``] >>
     simp[venom_state_component_equality]) >>
  `?first. active_inst fn' first (jump_to (STRCAT p lbl) t)` by
    (`MEM tb fn'.fn_blocks /\ tb.bb_label = STRCAT p lbl` by
       metis_tac[lookup_block_MEM, lookup_block_label] >>
     Cases_on `tb.bb_instructions` >- fs[] >>
     simp[active_inst_def, jump_to_def] >> qexists_tac `tb` >> simp[]) >>
  mp_tac (Q.INST [`fn` |-> `callee`, `caller` |-> `f`, `entry` |-> `STRCAT p lbl`,
    `rename` |-> `STRCAT p`] (SPEC_ALL inl_invoke_entry)) >>
  impl_tac >- metis_tac[] >> strip_tac >>
  `inl_clone_pc p s (jump_to (STRCAT p lbl) t)` by
    gvs[inl_clone_pc_def, jump_to_def, setup_callee_def,
        fn_entry_label_def, entry_block_def, AllCaseEqs()] >>
  qexists_tac `first` >> asm_rewrite_tac[] >>
  irule execution_prefix_block >>
  conj_tac >- metis_tac[] >>
  qexistsl_tac [`0`, `jmp`, `jump_to (STRCAT p lbl) t`, `t`] >>
  simp[step_inst_non_invoke, is_terminator_def, jump_to_def] >>
  metis_tac[execution_prefix_active, jump_to_def]
QED

Triviality inl_site_return_continue:
  inline_one_site caller callee site_id ist = SOME (fn',ist') /\
  find_invoke_site callee.fn_name site_id caller.fn_blocks 0 = SOME (b,i) /\
  oEL b caller.fn_blocks = SOME source /\ wf_function caller /\ wf_function fn' /\
  p = inline_prefix ist.is_inline_count /\ r = return_block_label p ist.is_label_counter /\
  ~MEM r (fn_labels caller) /\ i < LENGTH source.bb_instructions /\
  (EL i source.bb_instructions).inst_opcode = INVOKE /\
  get_instruction source (SUC i) = SOME next /\
  execution_prefix C' fn' entry j t /\
  lookup_block t.vs_current_bb fn'.fn_blocks = SOME tb /\
  exec_block fuel C' tb t = OK (jump_to r u) ==>
  execution_prefix C' fn' entry next (jump_to r u)
Proof
  strip_tac >>
  `MEM source caller.fn_blocks` by (fs[oEL_THM] >> metis_tac[EL_MEM]) >>
  `bb_well_formed source /\ ALL_DISTINCT (fn_labels caller) /\
   ALL_DISTINCT (fn_labels fn')` by fs[wf_function_def] >>
  `lookup_block source.bb_label caller.fn_blocks = SOME source` by
    (irule MEM_lookup_block >> fs[fn_labels_def]) >>
  `next.inst_opcode <> PHI` by
    (`SUC i < LENGTH source.bb_instructions /\
      EL (SUC i) source.bb_instructions = next` by fs[get_instruction_def, AllCaseEqs()] >>
     `MEM next (DROP (SUC i) source.bb_instructions)` by
       (`0 < LENGTH (DROP (SUC i) source.bb_instructions)` by
          (simp[LENGTH_DROP] >> decide_tac) >>
        drule EL_MEM >> simp[HD_DROP]) >>
     drule_all inl_invoke_suffix_nonphi >>
     simp[EVERY_MEM, GSYM ADD1] >> metis_tac[]) >>
  mp_tac (Q.INST [`l` |-> `source.bb_label`, `bb` |-> `source`,
                  `k` |-> `SUC i`, `inst` |-> `next`] (SPEC_ALL inl_site_caller_fetch)) >>
  impl_tac >- simp[] >> simp_tac (srw_ss()) [LET_THM] >> strip_tac >>
  `active_inst fn' next (jump_to r u)` by
    (simp[active_inst_def, jump_to_def] >>
     rename1 `lookup_block r fn'.fn_blocks = SOME after` >>
     qexists_tac `after` >> fs[get_instruction_def, AllCaseEqs()] >>
     metis_tac[lookup_block_label, lookup_block_MEM]) >>
  `enters_block fn' (jump_to r u) (jump_to r u)` by
    metis_tac[inl_enter_return_block] >>
  `finite_block C' tb t (OK (jump_to r u))` by
    (simp[finite_block_iff] >> qexists_tac `fuel` >> simp[]) >>
  metis_tac[cj 2 inl_execution_prefix_after_block]
QED

Triviality inl_site_clone_return_effect:
  inline_one_site caller callee site_id ist = SOME (fn',ist') /\
  find_invoke_site callee.fn_name site_id caller.fn_blocks 0 = SOME (b,i) /\
  oEL b caller.fn_blocks = SOME source /\ wf_function caller /\ wf_function fn' /\
  p = inline_prefix ist.is_inline_count /\ r = return_block_label p ist.is_label_counter /\
  ~MEM r (fn_labels caller) /\ i < LENGTH source.bb_instructions /\
  (EL i source.bb_instructions).inst_opcode = INVOKE /\
  outs = (EL i source.bb_instructions).inst_outputs /\
  get_instruction source (SUC i) = SOME next /\
  lookup_block lbl callee.fn_blocks = SOME cb /\ bb_well_formed cb /\
  ~MEM (STRCAT p lbl) (fn_labels caller) /\ STRCAT p lbl <> r /\
  get_instruction cb t.vs_inst_idx = SOME inst /\ t.vs_current_bb = STRCAT p lbl /\
  execution_prefix C' fn' entry j t /\
  inl_R lo D tn sites dyn clone_ids [f;g] t /\
  f.if_fn = callee /\ f.if_var = STRCAT p /\ g.if_var = I /\
  g.if_state.vs_current_bb = source.bb_label /\ g.if_state.vs_inst_idx = i /\
  (inst.inst_opcode = RET \/ inst.inst_opcode = RETFMP) /\
  inst.inst_operands = ops ++ [pc] /\ EVERY (\op. ~is_label_op op) ops /\
  (!v. MEM (Var v) ops ==> ~retpc_var callee v /\
    FLOOKUP f.if_occ v = NONE /\ FLOOKUP f.if_prov v = NONE /\
    op_taint (entry_taint with t_var := f.if_tvar) (Var v) = {}) /\
  step_inst_base inst f.if_state = IntRet ret s /\
  ALL_DISTINCT outs /\ ~g.if_state.vs_halted /\ ~t.vs_halted /\
  (!v. MEM v outs ==> ~MEM (Var v) (MAP (clone_operand p (fn_labels callee)) ops)) /\
  w2n g.if_state.vs_fmp <= w2n t.vs_fmp /\
  g.if_state.vs_initial_fmp = f.if_state.vs_initial_fmp /\
  g.if_state.vs_call_ctx = f.if_state.vs_call_ctx /\
  g.if_state.vs_tx_ctx = f.if_state.vs_tx_ctx /\
  g.if_state.vs_block_ctx = f.if_state.vs_block_ctx /\
  g.if_state.vs_data_section = f.if_state.vs_data_section /\
  g.if_state.vs_labels = f.if_state.vs_labels /\
  g.if_state.vs_code = f.if_state.vs_code /\
  g.if_state.vs_prev_hashes = f.if_state.vs_prev_hashes /\
  f.if_state.vs_alloca_next =
    g.if_state.vs_alloca_next + inl_alloca_bytes f.if_state.vs_allocas /\
  INJ f.if_alloca_id (FDOM f.if_state.vs_allocas) UNIV /\
  DISJOINT (IMAGE f.if_alloca_id (FDOM f.if_state.vs_allocas)) (inl_paid_allocas [g]) /\
  IMAGE f.if_alloca_id (FDOM f.if_state.vs_allocas) SUBSET clone_ids /\
  bind_outputs outs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state g.if_state s)) = SOME s' ==>
  ?t'. execution_prefix C' fn' entry next t' /\
       t'.vs_fmp = t.vs_fmp /\ t'.vs_params = t.vs_params /\
       t'.vs_labels = t.vs_labels /\ FDOM t'.vs_vars = FDOM t.vs_vars UNION set outs /\
       inl_caller_pc source.bb_label i r
         (s' with vs_inst_idx := SUC g.if_state.vs_inst_idx) t' /\
       inl_R lo D tn sites dyn clone_ids
         [g with <| if_state := s' with vs_inst_idx := SUC g.if_state.vs_inst_idx;
           if_occ := DRESTRICT g.if_occ (COMPL (set outs));
           if_prov := DRESTRICT g.if_prov (COMPL (set outs));
           if_tvar := DRESTRICT g.if_tvar (COMPL (set outs)) |>] t'
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `s = f.if_state /\
   ret.iret_adopt_fmp =
     (if inst.inst_opcode = RET then NONE else SOME f.if_state.vs_fmp)` by
    (drule_all inl_ret_values >> simp[]) >>
  mp_tac (Q.INST [`k` |-> `t.vs_inst_idx`] (SPEC_ALL inl_site_clone_return_suffix)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `tb` strip_assume_tac) >>
  qabbrev_tac `labs = fn_labels callee` >>
  mp_tac (Q.INST [`fuel` |-> `0`, `idx` |-> `0`, `args` |-> `[]:operand list`,
     `callee` |-> `f`, `caller` |-> `g`, `prefix` |-> `p`, `dest` |-> `r`,
     `labels` |-> `labs`, `result` |-> `ret`, `C` |-> `C'`, `bb` |-> `tb`]
    (SPEC_ALL inl_return_step)) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, simp[Abbr`labs`]]) >>
  disch_then (qx_choose_then `u` strip_assume_tac) >>
  `lookup_block t.vs_current_bb fn'.fn_blocks = SOME tb` by metis_tac[] >>
  `(jump_to r u).vs_fmp = t.vs_fmp /\ (jump_to r u).vs_params = t.vs_params /\
    (jump_to r u).vs_labels = t.vs_labels /\
    FDOM (jump_to r u).vs_vars = FDOM t.vs_vars UNION set outs` by
    (qpat_assum `bind_outputs _ _ t = SOME u`
       (strip_assume_tac o MATCH_MP (SPEC_ALL bind_outputs_fdom)) >>
     qpat_assum `bind_outputs _ _ t = SOME u`
       (mp_tac o MATCH_MP (SPEC_ALL o1LowerDloadJointRestoreTheory.ld_bind_outputs_vars_only)) >>
     simp[jump_to_def] >> disch_then (fn th => PURE_ONCE_REWRITE_TAC [th]) >> simp[]) >>
  qexists_tac `jump_to r u` >>
  PURE_REWRITE_TAC
    [ASSUME ``(jump_to r u).vs_fmp = t.vs_fmp``,
     ASSUME ``(jump_to r u).vs_params = t.vs_params``,
     ASSUME ``(jump_to r u).vs_labels = t.vs_labels``,
     ASSUME ``FDOM (jump_to r u).vs_vars = FDOM t.vs_vars UNION set outs``] >>
  simp_tac bool_ss [] >> conj_tac
  >- (mp_tac (Q.INST [`fuel` |-> `0`] (SPEC_ALL inl_site_return_continue)) >>
      impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, simp[]]) >>
      simp[]) >>
  conj_tac
  >- (`s'.vs_current_bb = g.if_state.vs_current_bb` by
       (qpat_assum `bind_outputs _ _ (adopt_return_fmp _ _) = SOME s'`
          (mp_tac o Q.AP_TERM `\x:venom_state. x.vs_current_bb` o
           MATCH_MP o1LowerDloadJointRestoreTheory.ld_bind_outputs_vars_only) >>
        Cases_on `inst.inst_opcode = RET` >>
        simp[adopt_return_fmp_def, merge_callee_state_def]) >>
      simp[inl_caller_pc_def, LET_THM, jump_to_def]) >>
  qabbrev_tac `g' = g with <| if_state := s';
    if_occ := DRESTRICT g.if_occ (COMPL (set outs));
    if_prov := DRESTRICT g.if_prov (COMPL (set outs));
    if_tvar := DRESTRICT g.if_tvar (COMPL (set outs)) |>` >>
  `inl_R lo D tn sites dyn clone_ids [g'] (jump_to r u)` by
    (simp_tac (srw_ss()) [Abbr`g'`] >>
     mp_tac (Q.INST [`callee` |-> `f`, `caller` |-> `g`, `vals` |-> `ret.iret_values`,
       `dest` |-> `r`, `t'` |-> `u`] (SPEC_ALL inl_return_restore)) >>
     impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC,
       (Cases_on `inst.inst_opcode = RET` >> gvs[])]) >>
     simp[]) >>
  `s' with <|vs_prev_bb := s'.vs_prev_bb; vs_current_bb := s'.vs_current_bb;
      vs_inst_idx := SUC g.if_state.vs_inst_idx|> =
    s' with vs_inst_idx := SUC g.if_state.vs_inst_idx` by
    simp[venom_state_component_equality] >>
  `!a:venom_state. a with <|vs_prev_bb := a.vs_prev_bb;
      vs_current_bb := a.vs_current_bb; vs_inst_idx := a.vs_inst_idx|> = a` by
    simp[venom_state_component_equality] >>
  mp_tac (Q.INST [`f` |-> `g'`, `rest` |-> `[]:inl_frame list`,
      `t` |-> `jump_to r u`, `sp` |-> `s'.vs_prev_bb`, `sb` |-> `s'.vs_current_bb`,
      `si` |-> `SUC g.if_state.vs_inst_idx`, `tp` |-> `(jump_to r u).vs_prev_bb`,
      `tb` |-> `(jump_to r u).vs_current_bb`, `ti` |-> `(jump_to r u).vs_inst_idx`]
    (SPEC_ALL inl_R_set_pc)) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  simp_tac (srw_ss()) [Abbr`g'`,
    ASSUME ``s' with <|vs_prev_bb := s'.vs_prev_bb; vs_current_bb := s'.vs_current_bb;
      vs_inst_idx := SUC g.if_state.vs_inst_idx|> =
      s' with vs_inst_idx := SUC g.if_state.vs_inst_idx``,
    ASSUME ``!a:venom_state. a with <|vs_prev_bb := a.vs_prev_bb;
      vs_current_bb := a.vs_current_bb; vs_inst_idx := a.vs_inst_idx|> = a``]
QED

Theorem inl_site_clone_return:
  inline_one_site caller callee site_id ist = SOME (fn',ist') /\
  find_invoke_site callee.fn_name site_id caller.fn_blocks 0 = SOME (b,i) /\
  oEL b caller.fn_blocks = SOME source /\ wf_function caller /\ wf_function fn' /\
  p = inline_prefix ist.is_inline_count /\ r = return_block_label p ist.is_label_counter /\
  ~MEM r (fn_labels caller) /\ i < LENGTH source.bb_instructions /\
  (EL i source.bb_instructions).inst_opcode = INVOKE /\
  outs = (EL i source.bb_instructions).inst_outputs /\
  get_instruction source (SUC i) = SOME next /\
  lookup_block lbl callee.fn_blocks = SOME cb /\ bb_well_formed cb /\
  ~MEM (STRCAT p lbl) (fn_labels caller) /\ STRCAT p lbl <> r /\
  get_instruction cb t.vs_inst_idx = SOME inst /\ t.vs_current_bb = STRCAT p lbl /\
  execution_prefix C' fn' entry j t /\
  inl_R lo D tn sites dyn clone_ids [f;g] t /\
  f.if_fn = callee /\ f.if_var = STRCAT p /\ g.if_var = I /\
  g.if_state.vs_current_bb = source.bb_label /\ g.if_state.vs_inst_idx = i /\
  (inst.inst_opcode = RET \/ inst.inst_opcode = RETFMP) /\
  inst.inst_operands = ops ++ [pc] /\ EVERY (\op. ~is_label_op op) ops /\
  (!v. MEM (Var v) ops ==> ~retpc_var callee v /\
    FLOOKUP f.if_occ v = NONE /\ FLOOKUP f.if_prov v = NONE /\
    op_taint (entry_taint with t_var := f.if_tvar) (Var v) = {}) /\
  step_inst_base inst f.if_state = IntRet ret s /\
  ALL_DISTINCT outs /\ ~g.if_state.vs_halted /\ ~t.vs_halted /\
  (!v. MEM v outs ==> ~MEM (Var v) (MAP (clone_operand p (fn_labels callee)) ops)) /\
  w2n g.if_state.vs_fmp <= w2n t.vs_fmp /\
  g.if_state.vs_initial_fmp = f.if_state.vs_initial_fmp /\
  g.if_state.vs_call_ctx = f.if_state.vs_call_ctx /\
  g.if_state.vs_tx_ctx = f.if_state.vs_tx_ctx /\
  g.if_state.vs_block_ctx = f.if_state.vs_block_ctx /\
  g.if_state.vs_data_section = f.if_state.vs_data_section /\
  g.if_state.vs_labels = f.if_state.vs_labels /\
  g.if_state.vs_code = f.if_state.vs_code /\
  g.if_state.vs_prev_hashes = f.if_state.vs_prev_hashes /\
  f.if_state.vs_alloca_next =
    g.if_state.vs_alloca_next + inl_alloca_bytes f.if_state.vs_allocas /\
  INJ f.if_alloca_id (FDOM f.if_state.vs_allocas) UNIV /\
  DISJOINT (IMAGE f.if_alloca_id (FDOM f.if_state.vs_allocas)) (inl_paid_allocas [g]) /\
  IMAGE f.if_alloca_id (FDOM f.if_state.vs_allocas) SUBSET clone_ids /\
  bind_outputs outs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state g.if_state s)) = SOME s' ==>
  ?t'. execution_prefix C' fn' entry next t' /\
       inl_caller_pc source.bb_label i r
         (s' with vs_inst_idx := SUC g.if_state.vs_inst_idx) t' /\
       inl_R lo D tn sites dyn clone_ids
         [g with <| if_state := s' with vs_inst_idx := SUC g.if_state.vs_inst_idx;
           if_occ := DRESTRICT g.if_occ (COMPL (set outs));
           if_prov := DRESTRICT g.if_prov (COMPL (set outs));
           if_tvar := DRESTRICT g.if_tvar (COMPL (set outs)) |>] t'
Proof
  disch_tac >> mp_tac (SPEC_ALL inl_site_clone_return_effect) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  strip_tac >> qexists_tac `t'` >> asm_rewrite_tac[]
QED

Theorem inl_read_memory:
  inl_site_memory_agree sites dyn lo mask s.vs_memory t.vs_memory /\
  (!j. j < z ==> inl_memory_demand sites dyn lo mask (p+j) (q+j)) ==>
  read_memory p z s = read_memory q z t
Proof
  strip_tac >>
  irule read_memory_eq_from_bytes >> rpt strip_tac >>
  fs[inl_site_memory_demand, demand_agree_def] >>
  metis_tac[arithmeticTheory.ADD_COMM]
QED

Definition inl_param_values_def:
  inl_param_values sites dyn HP PG src dst <=>
    LENGTH src = LENGTH dst /\
    !k. k < LENGTH src ==>
      inl_value_agree sites dyn
        (if k < LENGTH HP then EL k HP else NONE)
        (if k < LENGTH PG then EL k PG else NONE)
        {} (EL k src) (EL k dst)
End

Theorem inl_retained_param_step:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f rest i j /\ j.inst_opcode = i.inst_opcode /\
  i.inst_operands = [Lit idx] /\ j.inst_operands = [Lit idx] /\
  i.inst_outputs = [v] /\
  (i.inst_opcode = PARAM /\
     inl_param_values sites dyn HP PG f.if_state.vs_params t.vs_params \/
   i.inst_opcode = RETPC_PARAM /\ retpc_var f.if_fn v) /\
  step_inst_base i f.if_state = OK s' ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i (OK s')
    (step_inst_base j t)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qabbrev_tac `x = if i.inst_opcode = PARAM
      then EL (w2n idx) f.if_state.vs_params else f.if_state.vs_return_pc_token` >>
  qabbrev_tac `y = if i.inst_opcode = PARAM
      then EL (w2n idx) t.vs_params else t.vs_return_pc_token` >>
  `s' = update_var v x f.if_state /\
   step_inst_base j t = OK (update_var (f.if_var v) y t)` by
    (Cases_on `i.inst_opcode = PARAM` >>
     gvs[Abbr`x`, Abbr`y`, step_inst_base_opcode_eqs, AllCaseEqs(),
         inl_effect_outputs_def, inl_param_values_def]) >>
  asm_simp_tac (srw_ss()) [inl_effect_result_def, LET_THM] >>
  mp_tac (SPEC_ALL inl_R_write_result) >>
  impl_tac
  >- (Cases_on `i.inst_opcode = PARAM` >|
      [`w2n idx < LENGTH f.if_state.vs_params` by
         (qpat_x_assum `step_inst_base i _ = _` mp_tac >>
          simp[step_inst_base_opcode_eqs, AllCaseEqs()]) >>
       gvs[Abbr`x`, Abbr`y`, source_memory_write_ranges_def, inl_effect_outputs_def,
           inl_param_values_def, occurrence_out_def, out_prov_def, out_taint_def,
           eval_operand_def] >>
       metis_tac[],
       gvs[Abbr`x`, Abbr`y`, source_memory_write_ranges_def, inl_effect_outputs_def]]) >>
  simp[LET_THM]
QED

Definition inl_halt_taint_at_def:
  inl_halt_taint_at D tn i s <=>
    !post. step_inst_base i s = Halt post ==>
      let tn' = step_taint i s post tn in
        tn'.t_stor SUBSET D.d_stor post.vs_call_ctx.cc_address
                               (post.vs_accounts post.vs_call_ctx.cc_address).storage /\
        tn'.t_trans SUBSET D.d_trans post.vs_call_ctx.cc_address
                                 (post.vs_transient post.vs_call_ctx.cc_address) /\
        tn'.t_imm SUBSET D.d_imm post.vs_immutables /\
        ret_taint tn i s SUBSET D.d_ret post.vs_returndata
End

Theorem inl_halt_taint:
  taint_within D C vs /\ frame_reachable vs C stk PG G tn fn i s /\
  active_inst fn i s /\ i.inst_opcode <> INVOKE ==>
  inl_halt_taint_at D tn i s
Proof
  simp[inl_halt_taint_at_def] >> rpt strip_tac >>
  `final_taint vs C post (step_taint i s post tn) (ret_taint tn i s)` by
    (simp[final_taint_def] >>
     qexistsl_tac [`stk`, `PG`, `G`, `tn`, `fn`, `i`, `s`, `0`] >>
     simp[step_inst_non_invoke]) >>
  fs[taint_within_def] >> metis_tac[]
QED

Theorem inl_stop_sink_step:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\
  inl_halt_taint_at D tn i f.if_state /\
  (i.inst_opcode = STOP \/ i.inst_opcode = SINK) /\ j.inst_opcode = i.inst_opcode ==>
  ?s' t'. step_inst_base i f.if_state = Halt s' /\ step_inst_base j t = Halt t' /\
          dead_result_rel D (Halt s') (Halt t')
Proof
  strip_tac >>
  qabbrev_tac `s = f.if_state` >>
  qabbrev_tac `sx = halt_state (if i.inst_opcode = STOP then s with vs_returndata := [] else s)` >>
  qabbrev_tac `ty = halt_state (if i.inst_opcode = STOP then t with vs_returndata := [] else t)` >>
  `step_inst_base i s = Halt sx /\ step_inst_base j t = Halt ty` by
    gvs[step_inst_base_opcode_eqs, Abbr`sx`, Abbr`ty`] >>
  qexistsl_tac [`sx`, `ty`] >> simp[] >>
  `ld_shared_agree D s.vs_call_ctx.cc_address tn s t /\ s.vs_returndata = t.vs_returndata` by
    fs[inl_R_def, LET_THM, Abbr`s`] >>
  qpat_x_assum `inl_halt_taint_at D tn i _`
    (qspec_then `sx` mp_tac o PURE_REWRITE_RULE [inl_halt_taint_at_def]) >>
  simp[LET_THM, step_taint_def, store_taint_def, adopt_reset_def, imm_taint_def] >>
  strip_tac >>
  mp_tac (Q.INST [`s` |-> `sx`, `t` |-> `ty`, `A` |-> `s.vs_call_ctx.cc_address`,
    `R` |-> `{}:num set`] (SPEC_ALL ld_shared_halt_result)) >>
  Cases_on `i.inst_opcode = STOP` >>
  gvs[Abbr`sx`, Abbr`ty`, halt_state_def, ld_shared_agree_def]
QED

Theorem inl_return_memory_step:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\
  inl_halt_taint_at D tn i f.if_state /\
  i.inst_opcode = RETURN /\ i.inst_operands = [a;n] /\
  j.inst_opcode = RETURN /\ j.inst_operands = [b;n'] /\
  eval_operand a f.if_state = SOME x /\ eval_operand b t = SOME y /\
  eval_operand n f.if_state = SOME z /\ eval_operand n' t = SOME z /\
  (!k. k < w2n z /\ w2n x+k NOTIN tn.t_mem ==>
       inl_memory_demand sites dyn lo tn.t_mem (w2n x+k) (w2n y+k)) ==>
  ?s' t'. step_inst_base i f.if_state = Halt s' /\ step_inst_base j t = Halt t' /\
          dead_result_rel D (Halt s') (Halt t')
Proof
  strip_tac >>
  qabbrev_tac `s = f.if_state` >>
  qabbrev_tac `sx = halt_state (set_returndata (read_memory (w2n x) (w2n z) s) s)` >>
  qabbrev_tac `ty = halt_state (set_returndata (read_memory (w2n y) (w2n z) t) t)` >>
  `step_inst_base i s = Halt sx /\ step_inst_base j t = Halt ty` by
    simp[step_inst_base_opcode_eqs, read_memory_def, Abbr`sx`, Abbr`ty`] >>
  qexistsl_tac [`sx`, `ty`] >> simp[] >>
  `ld_shared_agree D s.vs_call_ctx.cc_address tn s t /\
   inl_site_memory_agree sites dyn lo tn.t_mem s.vs_memory t.vs_memory` by
    fs[inl_R_def, LET_THM, Abbr`s`] >>
  `ld_shared_agree D s.vs_call_ctx.cc_address tn sx ty` by
    (qpat_x_assum `ld_shared_agree _ _ _ s t` mp_tac >>
     simp[ld_shared_agree_def, halt_state_def, set_returndata_def, Abbr`sx`, Abbr`ty`]) >>
  qpat_x_assum `inl_halt_taint_at D tn i _`
    (qspec_then `sx` mp_tac o PURE_REWRITE_RULE [inl_halt_taint_at_def]) >>
  simp[LET_THM, step_taint_def, store_taint_def, adopt_reset_def, imm_taint_def,
       ret_taint_def] >> strip_tac >>
  mp_tac (Q.INST [`s` |-> `sx`, `t` |-> `ty`, `A` |-> `s.vs_call_ctx.cc_address`,
    `R` |-> `{k | k < w2n (z:bytes32) /\ w2n (x:bytes32)+k IN tn.t_mem}`]
    (SPEC_ALL ld_shared_halt_result)) >>
  `sx.vs_call_ctx = s.vs_call_ctx /\ sx.vs_halted /\ ty.vs_halted` by
    simp[Abbr`sx`, Abbr`ty`, halt_state_def, set_returndata_def] >>
  impl_tac
  >- (simp[Abbr`sx`, Abbr`ty`, halt_state_def, set_returndata_def,
           ld_read_memory_length, ld_read_memory_element] >>
      fs[set_returndata_def, halt_state_def, inl_site_memory_demand, demand_agree_def] >>
      metis_tac[]) >>
  simp[]
QED

Theorem inl_terminal_effect_step:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\
  inl_halt_taint_at D tn i f.if_state /\
  j.inst_opcode = i.inst_opcode /\
  (i.inst_opcode = INVALID \/
   i.inst_opcode = SELFDESTRUCT /\
   eval_operands i.inst_operands f.if_state = SOME [addr] /\
   eval_operands j.inst_operands t = SOME [addr]) /\
  step_inst_base i f.if_state = r ==>
  dead_result_rel D r (step_inst_base j t)
Proof
  strip_tac
  >- gvs[step_inst_base_opcode_eqs, dead_result_rel_def] >>
  qpat_x_assum `step_inst_base i _ = r` (SUBST_ALL_TAC o SYM) >>
  qabbrev_tac `s = f.if_state` >>
  `ld_shared_agree D s.vs_call_ctx.cc_address tn s t /\ s.vs_call_ctx = t.vs_call_ctx` by
    fs[inl_R_def, LET_THM, Abbr`s`] >>
  Cases_on `s.vs_call_ctx.cc_static`
  >- (`t.vs_call_ctx.cc_static` by metis_tac[] >>
      simp[step_inst_base_opcode_eqs, dead_result_rel_def]) >>
  `~t.vs_call_ctx.cc_static` by metis_tac[] >>
  (* Normalize only execution, keeping the original instruction for reachability. *)
  `!ops u. eval_operands ops u = SOME [addr] ==>
           ?p. ops = [p] /\ eval_operand p u = SOME addr` by
    (Cases >> simp[eval_operands_def, AllCaseEqs()] >>
     rename1 `eval_operands tail _ = SOME []` >>
     Cases_on `tail` >> simp[eval_operands_def, AllCaseEqs()]) >>
  qabbrev_tac `k = i with inst_operands := [Lit addr]` >>
  `!inst u. inst.inst_opcode = SELFDESTRUCT /\ ~u.vs_call_ctx.cc_static /\
            eval_operands inst.inst_operands u = SOME [addr] ==>
            step_inst_base inst u = step_inst_base k u` by
    (rpt strip_tac >> first_x_assum drule >> strip_tac >>
     simp[Abbr`k`, step_inst_base_opcode_eqs, eval_operand_def]) >>
  `step_inst_base i s = step_inst_base k s /\
   step_inst_base j t = step_inst_base k t` by metis_tac[] >>
  `k.inst_opcode = SELFDESTRUCT /\
   (!op. MEM op k.inst_operands ==> eval_operand op s = eval_operand op t)` by
    simp[Abbr`k`, eval_operand_def] >>
  `?sx. step_inst_base k s = Halt sx` by
    simp[Abbr`k`, step_inst_base_opcode_eqs, eval_operand_def] >>
  pop_assum strip_assume_tac >>
  `step_inst 0 C k s = Halt sx` by simp[step_inst_non_invoke] >>
  drule_all ld_shared_selfdestruct_step >>
  disch_then (qspec_then `C` strip_assume_tac) >>
  qpat_x_assum `inl_halt_taint_at D tn i _`
    (qspec_then `sx` mp_tac o PURE_REWRITE_RULE [inl_halt_taint_at_def]) >>
  simp[LET_THM, step_taint_def, store_taint_def, adopt_reset_def, imm_taint_def] >>
  strip_tac >>
  `step_inst_base k t = Halt t1` by
    (qpat_x_assum `step_inst 0 C k t = _` mp_tac >> simp[step_inst_non_invoke]) >>
  simp[] >> irule ld_shared_halt_result >> simp[] >>
  conj_tac >- (qexists_tac `{}` >> simp[]) >>
  qexistsl_tac [`sx.vs_call_ctx.cc_address`, `step_taint k s sx tn`] >> simp[] >>
  simp[step_taint_def, LET_THM, store_taint_def, adopt_reset_def, imm_taint_def]
QED

Theorem inl_revert_step:
  inl_site_memory_agree sites dyn lo mask s.vs_memory t.vs_memory /\
  i.inst_opcode = REVERT /\ i.inst_operands = [p_op;z_op] /\
  j.inst_opcode = REVERT /\ j.inst_operands = [q_op;z_op'] /\
  eval_operand p_op s = SOME p /\ eval_operand q_op t = SOME q /\
  eval_operand z_op s = SOME z /\ eval_operand z_op' t = SOME z /\
  (!k. k < w2n z ==>
     inl_memory_demand sites dyn lo mask (w2n p+k) (w2n q+k)) ==>
  ?s' t'. step_inst_base i s = Abort Revert_abort s' /\
           step_inst_base j t = Abort Revert_abort t' /\
           dead_result_rel D (Abort Revert_abort s') (Abort Revert_abort t') /\
           s'.vs_returndata = t'.vs_returndata
Proof
  strip_tac >>
  `read_memory (w2n p) (w2n z) s = read_memory (w2n q) (w2n z) t` by
    (irule inl_read_memory >> metis_tac[]) >>
  qexistsl_tac [`revert_state (set_returndata (read_memory (w2n p) (w2n z) s) s)`,
                `revert_state (set_returndata (read_memory (w2n q) (w2n z) t) t)`] >>
  conj_tac >- fs[step_inst_base_opcode_eqs, read_memory_def] >>
  conj_tac >- fs[step_inst_base_opcode_eqs, read_memory_def] >>
  simp[dead_result_rel_def, revert_state_def, set_returndata_def]
QED

Theorem inl_assert_abort:
  (i.inst_opcode = ASSERT \/ i.inst_opcode = ASSERT_UNREACHABLE) /\
  i.inst_opcode = j.inst_opcode /\
  i.inst_operands = [a] /\ j.inst_operands = [b] /\
  eval_operand a s = SOME 0w /\ eval_operand b t = SOME 0w ==>
  ?tag s' t'. step_inst_base i s = Abort tag s' /\ step_inst_base j t = Abort tag t' /\
    dead_result_rel D (Abort tag s') (Abort tag t') /\
    s'.vs_returndata = t'.vs_returndata
Proof
  rpt strip_tac >> gvs[step_inst_base_opcode_eqs] >>
  simp[dead_result_rel_def, revert_state_def, set_returndata_def, halt_state_def]
QED

Theorem inl_revert_forward_suffix:
  rfp_cut_safe_at fn s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  revert_forward_pair bb i j /\
  (s.vs_inst_idx = i \/ s.vs_inst_idx = j) /\ n <= i ==>
  revert_forward_pair
    (bb with bb_instructions := DROP n bb.bb_instructions) (i-n) (j-n)
Proof
  strip_tac >>
  `revert_forward_pair (bb with bb_instructions := DROP i bb.bb_instructions)
    0 (j-i)` by metis_tac[rfp_cut_safe_at_def] >>
  `i < LENGTH bb.bb_instructions /\ i < j` by
    (qpat_assum `revert_forward_pair bb i j`
       (mp_tac o MATCH_MP revert_forward_pair_split) >>
     strip_tac >> simp[] >> decide_tac) >>
  qabbrev_tac `pre = TAKE (i-n) (DROP n bb.bb_instructions)` >>
  `LENGTH pre = i-n` by
    (simp[Abbr`pre`, LENGTH_TAKE_EQ] >> decide_tac) >>
  `pre ++ DROP i bb.bb_instructions = DROP n bb.bb_instructions` by
    (`DROP (i-n) (DROP n bb.bb_instructions) = DROP i bb.bb_instructions` by
       (simp[DROP_DROP_T] >> `i-n+n = i` by decide_tac >> simp[]) >>
     metis_tac[TAKE_DROP]) >>
  qpat_assum `revert_forward_pair (_ with bb_instructions := DROP i _) 0 _`
    (mp_tac o MATCH_MP (Q.SPEC `pre` scfg_revert_forward_pair_prefix)) >>
  `i-n + (j-i) = j-n` by decide_tac >>
  simp[]
QED

Theorem inl_revert_forward_payload:
  get_instruction bb s.vs_inst_idx = SOME i /\
  get_instruction tb t.vs_inst_idx = SOME ti /\
  i.inst_opcode = RETURNDATACOPY /\ i.inst_operands = [d;src;n] /\
  ti.inst_opcode = RETURNDATACOPY /\ ti.inst_operands = [td;tsrc;tn] /\
  DROP (SUC s.vs_inst_idx) bb.bb_instructions = mid ++ rev::tail /\
  DROP (SUC t.vs_inst_idx) tb.bb_instructions = tmid ++ trev::ttail /\
  EVERY (\x. x.inst_opcode = ASSIGN) mid /\
  EVERY (\x. x.inst_opcode = ASSIGN) tmid /\
  rev.inst_opcode = REVERT /\ rev.inst_operands = [p;z] /\
  trev.inst_opcode = REVERT /\ trev.inst_operands = [tp;tz] /\
  eval_operand d s = eval_operand (resolve_block_assigns (REVERSE mid) p) s /\
  eval_operand n s = eval_operand (resolve_block_assigns (REVERSE mid) z) s /\
  eval_operand td t = eval_operand (resolve_block_assigns (REVERSE tmid) tp) t /\
  eval_operand tn t = eval_operand (resolve_block_assigns (REVERSE tmid) tz) t /\
  eval_operand src s = eval_operand tsrc t /\
  eval_operand n s = eval_operand tn t /\ s.vs_returndata = t.vs_returndata /\
  exec_block fuel C bb s = Abort Revert_abort u /\
  exec_block tfuel C' tb t = Abort Revert_abort v ==>
  u.vs_returndata = v.vs_returndata
Proof
  strip_tac >>
  mp_tac (Q.INST [`k` |-> `fuel`, `dst` |-> `d`, `sz` |-> `n`,
      `ptr_op` |-> `p`, `len` |-> `z`, `se` |-> `u`]
    (SPEC_ALL exec_block_returndatacopy_assign_revert)) >>
  simp[] >> strip_tac >>
  mp_tac (Q.INST [`k` |-> `tfuel`, `C` |-> `C'`, `bb` |-> `tb`, `s` |-> `t`,
      `i` |-> `ti`, `dst` |-> `td`, `src` |-> `tsrc`, `sz` |-> `tn`,
      `mid` |-> `tmid`, `rev` |-> `trev`, `tail` |-> `ttail`,
      `ptr_op` |-> `tp`, `len` |-> `tz`, `se` |-> `v`]
    (SPEC_ALL exec_block_returndatacopy_assign_revert)) >>
  simp[] >> strip_tac >> gvs[]
QED

Definition inl_map_operand_def:
  inl_map_operand f (Lit w) = Lit w /\
  inl_map_operand f (Var v) = Var (f v) /\
  inl_map_operand f (Label l) = Label l
End

Triviality inl_map_operand_case:
  inl_map_operand f op = (case op of Var v => Var (f v) | _ => op)
Proof
  Cases_on `op` >> simp[inl_map_operand_def]
QED

Definition inl_operands_mapped_def:
  inl_operands_mapped f i j <=>
    j.inst_operands = MAP (inl_map_operand f) i.inst_operands
End

Definition inl_available_def:
  inl_available f s t <=>
    s.vs_labels = t.vs_labels /\
    !v. IS_SOME (lookup_var v s) ==> IS_SOME (lookup_var (f v) t)
End

Triviality inl_available_operand:
  inl_available f s t /\ IS_SOME (eval_operand op s) ==>
  IS_SOME (eval_operand (case op of Var v => Var (f v) | _ => op) t)
Proof
  Cases_on `op` >> rw[inl_available_def, eval_operand_def] >> gvs[eval_operand_def]
QED

Triviality inl_available_update:
  inl_available f s t /\ INJ f UNIV UNIV ==>
  inl_available f (update_var v x s) (update_var (f v) y t)
Proof
  rw[inl_available_def, lookup_var_def, update_var_def, FLOOKUP_UPDATE] >>
  Cases_on `v = v'` >> gvs[INJ_DEF] >>
  `f v <> f v'` by metis_tac[] >> simp[]
QED

Triviality inl_suffix_after_head:
  DROP k bb.bb_instructions = i::suffix ==>
  DROP (SUC k) bb.bb_instructions = suffix
Proof
  strip_tac >>
  `k < LENGTH bb.bb_instructions` by
    (spose_not_then assume_tac >> gvs[DROP_LENGTH_TOO_LONG, arithmeticTheory.NOT_LESS]) >>
  drule DROP_BY_DROP_SUC >> simp[]
QED

Theorem inl_revert_forward_assigns:
  !mid tmid s t.
    DROP s.vs_inst_idx bb.bb_instructions = mid ++ rev::tail /\
    DROP t.vs_inst_idx tb.bb_instructions = tmid ++ trev::ttail /\
    LIST_REL (\i j. i.inst_opcode = ASSIGN /\ j.inst_opcode = ASSIGN /\
                   inl_operands_mapped f i j /\
                   j.inst_outputs = MAP f i.inst_outputs) mid tmid /\
    rev.inst_opcode = REVERT /\ trev.inst_opcode = REVERT /\
    inl_operands_mapped f rev trev /\
    inl_available f s t /\ INJ f UNIV UNIV /\
    exec_block fuel C bb s = Abort Revert_abort u ==>
    ?v. exec_block tfuel C' tb t = Abort Revert_abort v
Proof
  Induct >> Cases_on `tmid` >>
  simp[FORALL_AND_THM] >> rpt gen_tac >> strip_tac
  >- (`get_instruction bb s.vs_inst_idx = SOME rev /\
       get_instruction tb t.vs_inst_idx = SOME trev` by
       metis_tac[inl_get_instruction_at_suffix] >>
      qpat_x_assum `exec_block fuel C bb s = _` mp_tac >>
      simp[Once exec_block_def, step_inst_non_invoke, step_inst_base_opcode_eqs,
           AllCaseEqs()] >> strip_tac >>
      fs[inl_operands_mapped_def, inl_map_operand_case] >>
      drule inl_available_operand >>
      disch_then (fn th => mp_tac (Q.SPEC `off_op` th) >>
                           mp_tac (Q.SPEC `sz_op` th)) >>
      simp[optionTheory.IS_SOME_EXISTS] >> rpt strip_tac >>
      simp[Once exec_block_def, step_inst_non_invoke, step_inst_base_opcode_eqs]) >>
  rename1 `DROP s.vs_inst_idx bb.bb_instructions = si::_` >>
  rename1 `inl_operands_mapped f si ti` >>
  rename1 `DROP dst.vs_inst_idx tb.bb_instructions = ti::_` >>
  `get_instruction bb s.vs_inst_idx = SOME si /\
   get_instruction tb dst.vs_inst_idx = SOME ti` by metis_tac[inl_get_instruction_at_suffix] >>
  qpat_x_assum `exec_block fuel C bb s = _` mp_tac >>
  simp[Once exec_block_def, step_inst_non_invoke, step_inst_base_opcode_eqs,
       is_terminator_def, AllCaseEqs()] >> strip_tac >> gvs[inl_operands_mapped_def, inl_map_operand_case] >>
  rename1 `eval_operand arg s = SOME x` >>
  qabbrev_tac `arg' = case arg of Var v => Var (f v) | _ => arg` >>
  `?y. eval_operand arg' dst = SOME y` by
    (simp[Abbr`arg'`, GSYM optionTheory.IS_SOME_EXISTS] >>
     irule inl_available_operand >> metis_tac[optionTheory.IS_SOME_EXISTS]) >>
  first_x_assum (qspecl_then
    [`t:instruction list`, `update_var out x s with vs_inst_idx := SUC s.vs_inst_idx`,
     `update_var (f out) y dst with vs_inst_idx := SUC dst.vs_inst_idx`] mp_tac) >>
  simp[] >> impl_tac
  >- (rpt conj_tac
      >- (qpat_assum `DROP s.vs_inst_idx _ = _`
            (ACCEPT_TAC o MATCH_MP inl_suffix_after_head))
      >- (qpat_assum `DROP dst.vs_inst_idx _ = _`
            (ACCEPT_TAC o MATCH_MP inl_suffix_after_head)) >>
      mp_tac (Q.INST [`t` |-> `dst`, `v` |-> `out`] (SPEC_ALL inl_available_update)) >>
      simp[inl_available_def, lookup_var_def]) >>
  strip_tac >> qexists_tac `v` >>
  simp[Once exec_block_def, step_inst_non_invoke, step_inst_base_opcode_eqs,
       is_terminator_def]
QED

Theorem inl_revert_forward_replay:
  DROP s.vs_inst_idx bb.bb_instructions = i::(mid ++ rev::tail) /\
  DROP t.vs_inst_idx tb.bb_instructions = ti::(tmid ++ trev::ttail) /\
  i.inst_opcode = RETURNDATACOPY /\ i.inst_operands = [d;src;n] /\
  ti.inst_opcode = RETURNDATACOPY /\ ti.inst_operands = [td;tsrc;tn] /\
  LIST_REL (\i j. i.inst_opcode = ASSIGN /\ j.inst_opcode = ASSIGN /\
                 inl_operands_mapped f i j /\
                 j.inst_outputs = MAP f i.inst_outputs) mid tmid /\
  rev.inst_opcode = REVERT /\ rev.inst_operands = [p;z] /\
  trev.inst_opcode = REVERT /\ trev.inst_operands = [tp;tz] /\
  inl_operands_mapped f rev trev /\ inl_operands_mapped f i ti /\
  d = resolve_block_assigns (REVERSE mid) p /\
  n = resolve_block_assigns (REVERSE mid) z /\
  td = resolve_block_assigns (REVERSE tmid) tp /\
  tn = resolve_block_assigns (REVERSE tmid) tz /\
  eval_operand src s = eval_operand tsrc t /\
  eval_operand n s = eval_operand tn t /\ s.vs_returndata = t.vs_returndata /\
  inl_available f s t /\ INJ f UNIV UNIV /\
  exec_block fuel C bb s = Abort Revert_abort u ==>
  ?v. exec_block tfuel C' tb t = Abort Revert_abort v /\
      v.vs_returndata = u.vs_returndata
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `get_instruction bb s.vs_inst_idx = SOME i /\
   get_instruction tb t.vs_inst_idx = SOME ti /\
   DROP (SUC s.vs_inst_idx) bb.bb_instructions = mid ++ rev::tail /\
   DROP (SUC t.vs_inst_idx) tb.bb_instructions = tmid ++ trev::ttail` by
    (rpt conj_tac >> FIRST
      [first_assum (ACCEPT_TAC o MATCH_MP inl_get_instruction_at_suffix),
       first_assum (ACCEPT_TAC o MATCH_MP inl_suffix_after_head)]) >>
  drule_all exec_block_returndatacopy_revert_head >> strip_tac >>
  rename1 `eval_operand d s = SOME x` >>
  rename1 `eval_operand n s = SOME len` >>
  rename1 `eval_operand src s = SOME off` >>
  `td = (case d of Var v => Var (f v) | _ => d)` by
    (qpat_assum `inl_operands_mapped f i ti` mp_tac >>
     simp_tac (srw_ss()) [inl_operands_mapped_def, inl_map_operand_case,
       ASSUME ``i.inst_operands = [d;src;n]``,
       ASSUME ``ti.inst_operands = [td;tsrc;tn]``] >> metis_tac[]) >>
  `?y. eval_operand td t = SOME y` by
    (qpat_assum `td = _` (fn th => PURE_REWRITE_TAC [th]) >>
     simp[GSYM optionTheory.IS_SOME_EXISTS] >>
     irule inl_available_operand >> qexists_tac `s` >>
     qpat_assum `d = _` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
     asm_rewrite_tac[optionTheory.IS_SOME_EXISTS] >> metis_tac[]) >>
  qabbrev_tac `bytes = TAKE (w2n len) (DROP (w2n off) s.vs_returndata)` >>
  qabbrev_tac `cs = write_memory_with_expansion (w2n x) bytes s with
    vs_inst_idx := SUC s.vs_inst_idx` >>
  qabbrev_tac `ct = write_memory_with_expansion (w2n y) bytes t with
    vs_inst_idx := SUC t.vs_inst_idx` >>
  `inl_available f cs ct` by
    (qpat_assum `inl_available f s t` mp_tac >>
     simp[NoAsms, Abbr`cs`, Abbr`ct`, inl_available_def, lookup_var_def,
          write_memory_with_expansion_def, write_memory_def]) >>
  qspecl_then [`mid`, `tmid`, `cs`, `ct`] mp_tac inl_revert_forward_assigns >>
  impl_tac
  >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, simp[Abbr`cs`, Abbr`ct`]]) >>
  strip_tac >>
  `eval_operand tsrc t = SOME off /\ eval_operand tn t = SOME len` by
    metis_tac[] >>
  `w2n (off:bytes32) + w2n (len:bytes32) <= LENGTH t.vs_returndata` by
    (qpat_assum `s.vs_returndata = t.vs_returndata`
       (fn th => PURE_REWRITE_TAC [GSYM th]) >>
     first_assum ACCEPT_TAC) >>
  `step_inst tfuel C' ti t = OK (write_memory_with_expansion (w2n y) bytes t)` by
    (simp_tac (srw_ss()) [ASSUME ``ti.inst_opcode = RETURNDATACOPY``,
       ASSUME ``ti.inst_operands = [td;tsrc;tn]``,
       step_inst_non_invoke, step_inst_base_opcode_eqs,
       ASSUME ``eval_operand td t = SOME (y:bytes32)``,
       ASSUME ``eval_operand tsrc t = SOME (off:bytes32)``,
       ASSUME ``eval_operand tn t = SOME (len:bytes32)``] >>
     simp[Abbr`bytes`, arithmeticTheory.NOT_GREATER, arithmeticTheory.ADD_COMM]) >>
  `exec_block tfuel C' tb t = Abort Revert_abort v` by
    (simp[Once exec_block_def, is_terminator_def] >>
     qpat_assum `exec_block tfuel C' tb ct = _` mp_tac >>
     simp[NoAsms, Abbr`ct`]) >>
  `EVERY (\i. i.inst_opcode = ASSIGN) mid /\
   EVERY (\i. i.inst_opcode = ASSIGN) tmid` by
    (fs[LIST_REL_EL_EQN, EVERY_EL] >> metis_tac[]) >>
  qexists_tac `v` >> simp[] >>
  mp_tac (SPEC_ALL inl_revert_forward_payload) >>
  impl_tac
  >- (rpt conj_tac >> FIRST
      [first_assum ACCEPT_TAC,
       simp_tac (srw_ss()) [
         ASSUME ``d = resolve_block_assigns (REVERSE mid) p``,
         ASSUME ``n = resolve_block_assigns (REVERSE mid) z``,
         ASSUME ``td = resolve_block_assigns (REVERSE tmid) tp``,
         ASSUME ``tn = resolve_block_assigns (REVERSE tmid) tz``]]) >>
  simp[Once EQ_SYM_EQ]
QED

Triviality inl_revert_forward_source_next:
  inst.inst_opcode <> INVOKE /\ ~is_terminator inst.inst_opcode /\
  (!ret post. step_inst_base inst s <> IntRet ret post) /\
  joint_transition C (JointConfig stk PG G tn fn inst s oms om hs h) ev q' ==>
  ?inst' post oms' om' hs' h'.
    step_inst_base inst s = OK post /\
    active_inst fn inst' (post with vs_inst_idx := SUC s.vs_inst_idx) /\
    q' = JointConfig stk PG (step_prov PG G inst post)
      (step_taint inst s post tn) fn inst' (post with vs_inst_idx := SUC s.vs_inst_idx)
      oms' om' hs' h'
Proof
  simp[Once joint_transition_cases] >> rpt strip_tac >>
  gvs[step_inst_non_invoke] >> metis_tac[]
QED

Theorem inl_revert_forward_source:
  !w q qe. joint_segment C q w qe /\ decoration_finish C r qe ==>
  !stk PG G tn fn inst s oms om hs h bb mid rev tail.
    q = JointConfig stk PG G tn fn inst s oms om hs h /\
    active_inst fn inst s /\ ALL_DISTINCT (fn_labels fn) /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    DROP s.vs_inst_idx bb.bb_instructions = mid ++ rev::tail /\
    EVERY (\j. MEM j.inst_opcode [ASSIGN; RETURNDATACOPY]) mid /\
    rev.inst_opcode = REVERT /\ ~s.vs_halted /\
    ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) ==>
    exec_block 0 C bb s = r
Proof
  Induct
  >- (simp[joint_segment_def] >> rpt gen_tac >> strip_tac >>
      rpt gen_tac >> disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
      qpat_x_assum `decoration_finish _ _ _` mp_tac >>
      simp[decoration_finish_def, local_pending_def, finite_step_iff] >>
      `get_instruction bb s.vs_inst_idx = SOME inst` by
        metis_tac[active_inst_block_lookup, optionTheory.SOME_11] >>
      `inst.inst_opcode <> INVOKE` by
        (Cases_on `mid` >> gvs[EVERY_DEF] >>
         drule_all inl_get_instruction_at_suffix >> simp[]) >>
      simp[step_inst_non_invoke] >> strip_tac
      >- (qpat_x_assum `(?post. r = Halt post) \/ _` strip_assume_tac >>
          simp[Once exec_block_def, step_inst_non_invoke]) >>
      metis_tac[step_inst_base_OK_preserves_halted]) >>
  Cases_on `h` >> simp[joint_segment_def] >>
  rpt gen_tac >> disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  rpt gen_tac >> disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_x_assum `_ = JointConfig _ _ _ _ _ _ _ _ _ _ _` SUBST_ALL_TAC >>
  `get_instruction bb s.vs_inst_idx = SOME inst` by
    metis_tac[active_inst_block_lookup, optionTheory.SOME_11] >>
  Cases_on `mid`
  >- (`inst = rev` by metis_tac[APPEND, inl_get_instruction_at_suffix, optionTheory.SOME_11] >>
      qpat_x_assum `joint_transition _ _ _ _` mp_tac >>
      simp[Once joint_transition_cases] >> rpt strip_tac >>
      gvs[step_inst_non_invoke, step_inst_base_opcode_eqs, is_terminator_def, AllCaseEqs()]) >>
  rename1 `EVERY _ (cur::more)` >>
  `inst = cur` by
    (qpat_assum `DROP s.vs_inst_idx _ = _`
       (mp_tac o SIMP_RULE (srw_ss()) []) >>
     metis_tac[inl_get_instruction_at_suffix, optionTheory.SOME_11]) >>
  `inst.inst_opcode <> INVOKE /\ ~is_terminator inst.inst_opcode /\
   (!ret post. step_inst_base inst s <> IntRet ret post)` by
    gvs[is_terminator_def, step_inst_base_opcode_eqs, AllCaseEqs()] >>
  drule_all inl_revert_forward_source_next >> strip_tac >>
  rename1 `step_inst_base inst s = OK post` >>
  qabbrev_tac `s' = post with vs_inst_idx := SUC s.vs_inst_idx` >>
  `s'.vs_current_bb = s.vs_current_bb /\ ~s'.vs_halted` by
    (simp[Abbr`s'`] >> conj_tac
     >- (fs[] >> gvs[step_inst_base_opcode_eqs, AllCaseEqs(), update_var_def,
          write_memory_with_expansion_def, write_memory_def]) >>
     metis_tac[step_inst_base_OK_preserves_halted]) >>
  `DROP s'.vs_inst_idx bb.bb_instructions = more ++ rev::tail` by
    (simp_tac (srw_ss()) [Abbr`s'`] >>
     qpat_assum `DROP s.vs_inst_idx _ = _`
       (ACCEPT_TAC o MATCH_MP inl_suffix_after_head o SIMP_RULE (srw_ss()) [])) >>
  `active_inst fn inst' s'` by simp[Abbr`s'`] >>
  `exec_block 0 C bb s' = r` by
    (first_x_assum (drule_at (Pat `joint_segment _ _ _ _`)) >>
     disch_then drule >>
     disch_then (qspecl_then
      [`stk`, `PG`, `step_prov PG G inst post`, `step_taint inst s post tn`, `fn`, `inst'`,
       `s'`, `oms'`, `om'`, `hs'`, `h'`, `bb`, `more`, `rev`, `tail`] mp_tac) >>
     fs[]) >>
  qpat_x_assum `inst = cur` SUBST_ALL_TAC >>
  simp[Once exec_block_def, step_inst_non_invoke, Abbr`s'`]
QED

Triviality inl_resolve_mapped:
  !xs ys op.
    LIST_REL (\i j. j.inst_opcode = i.inst_opcode /\
      inl_operands_mapped f i j /\ j.inst_outputs = MAP f i.inst_outputs) xs ys /\
    INJ f UNIV UNIV ==>
    resolve_block_assigns ys (inl_map_operand f op) =
      inl_map_operand f (resolve_block_assigns xs op)
Proof
  Induct >- (Cases >> simp[resolve_block_assigns_def]) >>
  gen_tac >> Cases_on `ys` >> simp[] >>
  Cases >> simp[resolve_block_assigns_def, inl_map_operand_def, inl_operands_mapped_def] >>
  rpt strip_tac >>
  `!a b. f a = f b <=> a = b` by metis_tac[INJ_DEF, IN_UNIV] >>
  fs[inl_operands_mapped_def] >>
  `MEM (f s) (MAP f h.inst_outputs) <=> MEM s h.inst_outputs` by
    simp[MEM_MAP] >>
  `MAP f h.inst_outputs = [f s] <=> h.inst_outputs = [s]` by
    (Cases_on `h.inst_outputs` >> simp[] >> metis_tac[]) >>
  fs[] >>
  Cases_on `MEM s h.inst_outputs` >> simp[] >>
  Cases_on `h.inst_operands` >> simp[inl_map_operand_def] >>
  rpt IF_CASES_TAC >> simp[inl_map_operand_def]
QED

Triviality inl_revert_forward_window:
  DROP si bb.bb_instructions = a::(mid ++ b::post) /\
  (!k. k < SUC (SUC (LENGTH mid)) ==> ?i j.
    get_instruction bb (si+k) = SOME i /\
    get_instruction tb (ti+k) = SOME j /\ R i j) ==>
  ?ta tm tb' tt. DROP ti tb.bb_instructions = ta::(tm ++ tb'::tt) /\
    R a ta /\ LIST_REL R mid tm /\ R b tb'
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qabbrev_tac `m = SUC (SUC (LENGTH mid))` >>
  `LENGTH (a::(mid ++ [b])) = m` by simp[Abbr`m`] >>
  `ti + SUC (LENGTH mid) < LENGTH tb.bb_instructions` by
    (first_x_assum (qspec_then `SUC (LENGTH mid)` mp_tac) >>
     simp[Abbr`m`, get_instruction_def, AllCaseEqs()]) >>
  qabbrev_tac `ts = TAKE m (DROP ti tb.bb_instructions)` >>
  `LENGTH ts = m` by (simp[Abbr`ts`, LENGTH_TAKE_EQ, LENGTH_DROP, Abbr`m`] >>
                      decide_tac) >>
  `LIST_REL R (a::(mid ++ [b])) ts` by
    (PURE_ONCE_REWRITE_TAC [LIST_REL_EL_EQN] >>
     `LENGTH (a::(mid ++ [b])) = LENGTH ts` by metis_tac[] >>
     asm_rewrite_tac[] >> qx_gen_tac `k` >> strip_tac >>
     first_x_assum drule >> strip_tac >>
     `k + si < LENGTH bb.bb_instructions /\ k + ti < LENGTH tb.bb_instructions` by
       fs[get_instruction_def, AllCaseEqs()] >>
     `EL k (a::(mid ++ [b])) = EL k (DROP si bb.bb_instructions)` by
       (qpat_assum `DROP si _ = _` (fn th => PURE_REWRITE_TAC [th]) >>
        Cases_on `k` >> fs[Abbr`m`, EL_APPEND_EQN, EL_CONS] >>
        IF_CASES_TAC >> simp[] >>
        `n - LENGTH mid = 0` by decide_tac >> simp[]) >>
     fs[get_instruction_def, EL_DROP, Abbr`ts`, EL_TAKE, ADD_COMM]) >>
  `?ta tm tb'. ts = ta::(tm ++ [tb']) /\ R a ta /\ LIST_REL R mid tm /\ R b tb'` by
    (Cases_on `ts` >> fs[] >>
     fs[GSYM SNOC_APPEND, LIST_REL_SNOC]) >>
  qexistsl_tac [`ta`, `tm`, `tb'`, `DROP m (DROP ti tb.bb_instructions)`] >>
  qpat_assum `Abbrev (ts = _)` (mp_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  simp[] >> metis_tac[TAKE_DROP, CONS_APPEND, APPEND_ASSOC]
QED

Theorem inl_revert_forward_pair_window:
  revert_forward_pair (bb with bb_instructions := DROP si bb.bb_instructions) 0 j /\
  (!k. k < SUC j ==> ?i inst'.
    get_instruction bb (si+k) = SOME i /\
    get_instruction tb (ti+k) = SOME inst' /\
    inst'.inst_opcode = i.inst_opcode /\ inl_operands_mapped f i inst' /\
    inst'.inst_outputs = MAP f i.inst_outputs) /\
  INJ f UNIV UNIV ==>
  ?a mid b post ta tmid tb' tpost p n q m.
    DROP si bb.bb_instructions = a::(mid ++ b::post) /\
    DROP ti tb.bb_instructions = ta::(tmid ++ tb'::tpost) /\
    a.inst_opcode = RETURNDATACOPY /\ a.inst_operands = [p; Lit 0w; n] /\
    b.inst_opcode = REVERT /\ b.inst_operands = [q; m] /\
    ta.inst_opcode = RETURNDATACOPY /\
    ta.inst_operands = [inl_map_operand f p; Lit 0w; inl_map_operand f n] /\
    tb'.inst_opcode = REVERT /\
    tb'.inst_operands = [inl_map_operand f q; inl_map_operand f m] /\
    LIST_REL (\i j. i.inst_opcode = ASSIGN /\ j.inst_opcode = ASSIGN /\
                    inl_operands_mapped f i j /\
                    j.inst_outputs = MAP f i.inst_outputs) mid tmid /\
    p = resolve_block_assigns (REVERSE mid) q /\
    n = resolve_block_assigns (REVERSE mid) m /\
    inl_map_operand f p = resolve_block_assigns (REVERSE tmid) (inl_map_operand f q) /\
    inl_map_operand f n = resolve_block_assigns (REVERSE tmid) (inl_map_operand f m) /\
    revert_forward_pair (tb with bb_instructions := DROP ti tb.bb_instructions) 0 j
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule revert_forward_pair_split >> strip_tac >>
  `pre = []` by (Cases_on `pre` >> fs[]) >>
  qpat_x_assum `pre = []` SUBST_ALL_TAC >> fs[same_after_assigns_def] >>
  qpat_x_assum `j = SUC _` SUBST_ALL_TAC >>
  mp_tac (Q.INST [`R` |-> `\i j. j.inst_opcode = i.inst_opcode /\
      inl_operands_mapped f i j /\ j.inst_outputs = MAP f i.inst_outputs`]
    (SPEC_ALL inl_revert_forward_window)) >>
  impl_tac >- (simp[] >> metis_tac[ADD_COMM]) >>
  strip_tac >>
  rename1 `DROP ti tb.bb_instructions = ta::(tmid ++ tb'::tpost)` >>
  `EVERY (\i. i.inst_opcode = ASSIGN) tmid /\
    LIST_REL (\i j. i.inst_opcode = ASSIGN /\ j.inst_opcode = ASSIGN /\
                    inl_operands_mapped f i j /\
                    j.inst_outputs = MAP f i.inst_outputs) mid tmid` by
    (fs[LIST_REL_EL_EQN, EVERY_EL] >> metis_tac[]) >>
  `LIST_REL (\i j. j.inst_opcode = i.inst_opcode /\ inl_operands_mapped f i j /\
         j.inst_outputs = MAP f i.inst_outputs) (REVERSE mid) (REVERSE tmid)` by
    metis_tac[LIST_REL_REVERSE] >>
  drule_all inl_resolve_mapped >>
  disch_then (fn th => assume_tac (Q.SPEC `p'` th) >> assume_tac (Q.SPEC `rds'` th)) >>
  `LENGTH tmid = LENGTH mid` by metis_tac[LIST_REL_LENGTH] >>
  `revert_forward_pair (tb with bb_instructions := DROP ti tb.bb_instructions) 0
    (SUC (LENGTH mid))` by
    (mp_tac (Q.INST [`bb` |-> `tb with bb_instructions := DROP ti tb.bb_instructions`,
      `pre` |-> `[]:instruction list`, `a` |-> `ta`, `b` |-> `tb'`, `mid` |-> `tmid`,
      `post` |-> `tpost`, `p` |-> `inl_map_operand f p`,
      `p'` |-> `inl_map_operand f p'`, `rds` |-> `inl_map_operand f rds`,
      `rds'` |-> `inl_map_operand f rds'`, `src` |-> `Lit 0w`]
      (SPEC_ALL revert_forward_pair_segment)) >>
     fs[inl_operands_mapped_def, inl_map_operand_def, same_after_assigns_def,
        LIST_REL_LENGTH]) >>
  qexistsl_tac [`mid`, `b`, `post`, `ta`, `tmid`, `tb'`, `tpost`,
    `p'`, `rds'`] >>
  fs[inl_operands_mapped_def, inl_map_operand_def]
QED

Triviality inl_revert_forward_assigns_result:
  !mid s.
    DROP s.vs_inst_idx bb.bb_instructions = mid ++ rev::tail /\
    EVERY (\i. i.inst_opcode = ASSIGN) mid /\ rev.inst_opcode = REVERT /\
    exec_block fuel C bb s = r /\
    ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) ==>
    ?post. r = Abort Revert_abort post
Proof
  Induct >- (simp[] >> rpt gen_tac >>
      disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
      drule inl_get_instruction_at_suffix >> strip_tac >>
      qpat_x_assum `exec_block _ _ _ _ = _` mp_tac >>
      simp[Once exec_block_def, step_inst_non_invoke, step_inst_base_opcode_eqs,
           AllCaseEqs()] >> strip_tac >> gvs[]) >>
  simp[] >> rpt gen_tac >> disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule inl_get_instruction_at_suffix >> strip_tac >>
  qpat_x_assum `exec_block _ _ _ _ = _` mp_tac >>
  simp[Once exec_block_def, step_inst_non_invoke, step_inst_base_opcode_eqs,
       is_terminator_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  rename1 `eval_operand _ s = SOME x` >>
  first_x_assum (qspec_then `update_var out x s with vs_inst_idx := SUC s.vs_inst_idx` mp_tac) >>
  simp[] >>
  drule inl_suffix_after_head >> simp[]
QED

Triviality inl_revert_forward_head:
  get_instruction bb s.vs_inst_idx = SOME a /\ a.inst_opcode = RETURNDATACOPY /\
  a.inst_operands = [p; Lit 0w; n] /\ exec_block fuel C bb s = r /\
  ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) ==>
  ?x z. eval_operand p s = SOME x /\ eval_operand n s = SOME z
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  Cases_on `eval_operand p s` >> Cases_on `eval_operand n s` >> simp[] >>
  qpat_x_assum `(?post. r = Halt post) \/ _` strip_assume_tac >>
  qpat_x_assum `exec_block fuel C bb s = r` mp_tac >>
  simp[Once exec_block_def, step_inst_non_invoke, step_inst_base_opcode_eqs,
       eval_operand_def]
QED

Theorem inl_revert_forward_block:
  revert_forward_pair (bb with bb_instructions := DROP s.vs_inst_idx bb.bb_instructions) 0 j /\
  (!k. k < SUC j ==> ?i i'.
    get_instruction bb (s.vs_inst_idx+k) = SOME i /\
    get_instruction tb (t.vs_inst_idx+k) = SOME i' /\
    i'.inst_opcode = i.inst_opcode /\ inl_operands_mapped f i i' /\
    i'.inst_outputs = MAP f i.inst_outputs) /\
  INJ f UNIV UNIV /\ inl_available f s t /\ s.vs_returndata = t.vs_returndata /\
  (!p n i. get_instruction bb s.vs_inst_idx = SOME i /\
       i.inst_operands = [p; Lit 0w; n] ==>
       eval_operand n s = eval_operand (inl_map_operand f n) t) /\
  exec_block fuel C bb s = r /\
  ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) ==>
  ?tag t'. exec_block tfuel C' tb t = Abort tag t' /\
    dead_result_rel D r (Abort tag t') /\
    !s'. r = Abort Revert_abort s' ==>
      tag = Revert_abort /\ s'.vs_returndata = t'.vs_returndata
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all inl_revert_forward_pair_window >> strip_tac >>
  rename1 `DROP s.vs_inst_idx bb.bb_instructions = a::(mid ++ b::post)` >>
  rename1 `DROP t.vs_inst_idx tb.bb_instructions = ta::(tmid ++ tb'::tpost)` >>
  `get_instruction bb s.vs_inst_idx = SOME a /\
    get_instruction tb t.vs_inst_idx = SOME ta` by
    metis_tac[inl_get_instruction_at_suffix] >>
  `EVERY (\i. i.inst_opcode = ASSIGN) mid` by
    (fs[LIST_REL_EL_EQN, EVERY_EL] >> metis_tac[]) >>
  `eval_operand n s = eval_operand (inl_map_operand f n) t` by metis_tac[] >>
  drule_all inl_revert_forward_head >> strip_tac >>
  `?y. eval_operand (inl_map_operand f p) t = SOME y` by
    (PURE_REWRITE_TAC [GSYM optionTheory.IS_SOME_EXISTS, inl_map_operand_case] >>
     irule inl_available_operand >> metis_tac[optionTheory.IS_SOME_EXISTS]) >>
  pop_assum strip_assume_tac >>
  `eval_operand (inl_map_operand f n) t = SOME z` by metis_tac[] >>
  Cases_on `LENGTH t.vs_returndata < w2n (z:bytes32)`
  >- (qexistsl_tac [`ExHalt_abort`, `halt_state (set_returndata [] t)`] >>
      `r = Abort ExHalt_abort (halt_state (set_returndata [] s))` by
        (qpat_x_assum `exec_block fuel C bb s = r` mp_tac >>
         simp[Once exec_block_def, step_inst_non_invoke,
              step_inst_base_opcode_eqs, eval_operand_def] >> gvs[]) >>
      simp[Once exec_block_def, step_inst_non_invoke,
           step_inst_base_opcode_eqs, eval_operand_def, dead_result_rel_def] >> gvs[]) >>
  qabbrev_tac `cs = write_memory_with_expansion (w2n x) (TAKE (w2n z) s.vs_returndata) s with
    vs_inst_idx := SUC s.vs_inst_idx` >>
  `exec_block fuel C bb cs = r` by
    (qpat_x_assum `exec_block fuel C bb s = r` mp_tac >>
     simp[Once exec_block_def, step_inst_non_invoke, step_inst_base_opcode_eqs,
          eval_operand_def, is_terminator_def, arithmeticTheory.NOT_GREATER] >>
     gvs[Abbr`cs`]) >>
  `?u. r = Abort Revert_abort u` by
    (mp_tac (Q.SPECL [`mid`, `cs`] (Q.INST [`rev` |-> `b`, `tail` |-> `post`]
       inl_revert_forward_assigns_result)) >>
     impl_tac >- (simp[Abbr`cs`] >>
       qpat_assum `DROP s.vs_inst_idx bb.bb_instructions = _`
         (mp_tac o MATCH_MP inl_suffix_after_head) >> simp[]) >>
     simp[]) >>
  pop_assum strip_assume_tac >>
  mp_tac (Q.INST [`i` |-> `a`, `ti` |-> `ta`, `rev` |-> `b`, `trev` |-> `tb'`,
    `d` |-> `p`, `src` |-> `Lit 0w`, `n` |-> `n`,
    `td` |-> `inl_map_operand f p`, `tsrc` |-> `Lit 0w`, `tn` |-> `inl_map_operand f n`,
    `p` |-> `q`, `z` |-> `m`, `tp` |-> `inl_map_operand f q`,
    `tz` |-> `inl_map_operand f m`, `ttail` |-> `tpost`, `tail` |-> `post`]
    (SPEC_ALL inl_revert_forward_replay)) >>
  impl_tac
  >- (fs[inl_operands_mapped_def, inl_map_operand_def, eval_operand_def] >>
      conj_tac
      >- (qpat_assum `p = resolve_block_assigns _ _`
            (fn th => PURE_ONCE_REWRITE_TAC [GSYM th]) >>
          qpat_assum `inl_map_operand f p = _` (ACCEPT_TAC o GSYM)) >>
      qpat_assum `n = resolve_block_assigns _ _`
        (fn th => PURE_ONCE_REWRITE_TAC [GSYM th]) >>
      qpat_assum `inl_map_operand f n = _` (ACCEPT_TAC o GSYM)) >>
  strip_tac >> qexistsl_tac [`Revert_abort`, `v`] >>
  simp[dead_result_rel_def]
QED

Datatype:
  inl_site = <| site_caller : ir_function;
                site_callee : ir_function;
                site_target : ir_function;
                site_block : basic_block;
                site_index : num;
                site_prefix : string;
                site_return : string;
                site_alloca : num -> num |>
End

Datatype:
  inl_activation = <| ia_fn : ir_function;
                      ia_entry : venom_state;
                      ia_inst : instruction;
                      ia_state : venom_state |>
End

Definition inl_at_activation_def:
  inl_at_activation vs C a <=>
    inl_pending_context vs C a.ia_fn a.ia_entry /\
    execution_prefix C a.ia_fn a.ia_entry a.ia_inst a.ia_state
End

Definition inl_site_clone_ids_def:
  inl_site_clone_ids site =
    IMAGE site.site_alloca
      {inst.inst_id | MEM inst (fn_insts site.site_callee) /\ inst.inst_opcode = ALLOCA}
End

Definition inl_site_frame_position_def:
  (inl_site_frame_position site f [] a <=>
    f.if_var = I /\ f.if_alloca_id = I /\
    if f.if_fn = site.site_caller then
      a.ia_fn = site.site_target /\
      inl_caller_pc site.site_block.bb_label site.site_index site.site_return
        f.if_state a.ia_state
    else
      a.ia_fn = f.if_fn /\ a.ia_state.vs_current_bb = f.if_state.vs_current_bb /\
      a.ia_state.vs_inst_idx = f.if_state.vs_inst_idx) /\
  (inl_site_frame_position site f (g::gs) a <=>
    gs = [] /\ f.if_fn = site.site_callee /\ g.if_fn = site.site_caller /\
    g.if_state.vs_current_bb = site.site_block.bb_label /\
    g.if_state.vs_inst_idx = site.site_index /\
    f.if_var = STRCAT site.site_prefix /\ f.if_alloca_id = site.site_alloca /\
    g.if_var = I /\ g.if_alloca_id = I /\ a.ia_fn = site.site_target /\
    inl_clone_pc site.site_prefix f.if_state a.ia_state)
End

Definition inl_saved_frame_def:
  inl_saved_frame f cf ofr <=>
    f.if_fn = cf.cf_fn /\ f.if_state = cf.cf_state /\ f.if_owner = ofr.of_owner /\
    f.if_occ = ofr.of_prov /\ f.if_prov = cf.cf_prov /\ f.if_tvar = cf.cf_tvar
End

Definition inl_target_call_def:
  inl_target_call C a b <=>
    a.ia_inst.inst_opcode = INVOKE /\
    ?name ops args. decode_invoke a.ia_inst = SOME (name,ops) /\
      lookup_function name C.ctx_functions = SOME b.ia_fn /\
      eval_operands ops a.ia_state = SOME args /\
      setup_callee b.ia_fn args a.ia_state = SOME b.ia_entry
End

Definition inl_saved_activations_def:
  (inl_saved_activations vs C lo D site sites dyn child stk U [] <=> stk = [] /\ U = []) /\
  (inl_saved_activations vs C lo D site sites dyn child stk U ((f,fs,a)::rest) <=>
    ?cf stk' ofr U' tn sites0 dyn0.
      stk = cf::stk' /\ U = ofr::U' /\ inl_saved_frame f cf ofr /\
      inl_at_activation vs C a /\ inl_target_call C a child /\
      inl_site_frame_position site f fs a /\
      inl_R lo D tn sites0 dyn0 (inl_site_clone_ids site) (f::fs) a.ia_state /\
      sites0 SUBMAP sites /\ dyn0 SUBMAP dyn /\
      (!k. k IN FDOM sites0 ==> MEM (FST k) (MAP (\u. u.of_owner) U)) /\
      (!b z c. FLOOKUP dyn0 (b,z) = SOME c ==>
        b+z <= w2n f.if_state.vs_fmp /\ c+z <= w2n a.ia_state.vs_fmp) /\
      EVERY (\p. inl_available p.if_var p.if_state a.ia_state) (f::fs) /\
      case fs of
        [] => inl_param_values sites0 dyn0 ofr.of_params cf.cf_params f.if_state.vs_params
                a.ia_state.vs_params /\
              inl_saved_activations vs C lo D site sites dyn0 a stk' U' rest
      | [g] => ?cf' stk'' ofr' U''.
          stk' = cf'::stk'' /\ U' = ofr'::U'' /\ inl_saved_frame g cf' ofr' /\
          inl_param_values sites0 dyn0 ofr'.of_params cf'.cf_params g.if_state.vs_params
            a.ia_state.vs_params /\
          inl_saved_activations vs C lo D site sites dyn0 a stk'' U'' rest
      | _ => F)
End

Definition inl_dynamic_geometry_def:
  inl_dynamic_geometry fl dyn s t <=>
    (!b z c. FLOOKUP dyn (b,z) = SOME c ==>
       0 < z /\ fl <= b /\ fl <= c /\
       b+z <= w2n s.vs_fmp /\ c+z <= w2n t.vs_fmp) /\
    (!b z c d w e. FLOOKUP dyn (b,z) = SOME c /\
       FLOOKUP dyn (d,w) = SOME e /\ (b,z) <> (d,w) ==>
       (b+z <= d \/ d+w <= b) /\ (c+z <= e \/ e+w <= c))
End

Definition inl_site_boundary_def:
  inl_site_boundary vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h) n owner U B HP H
    (f:inl_frame) fs active suspended sites dyn <=>
    occ_frame_reachable vs C stk PG G tn fn i s n owner U B HP H /\
    f.if_fn = fn /\ f.if_state = s /\ f.if_owner = owner /\
    f.if_occ = H /\ f.if_prov = G /\ f.if_tvar = tn.t_var /\
    inl_at_activation vs C' active /\
    inl_site_frame_position site f fs active /\
    inl_R lo D tn sites dyn (inl_site_clone_ids site) (f::fs) active.ia_state /\
    EVERY (\p. inl_available p.if_var p.if_state active.ia_state) (f::fs) /\
    (fs = [] ==> inl_param_values sites dyn HP PG s.vs_params active.ia_state.vs_params) /\
    ld_joint_erasure sites B /\
    ld_joint_geometry sites (FEMPTY : (num # num) |-> (num # num)) lo (owner::MAP (\u. u.of_owner) U) /\
    (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites (FEMPTY : (num # num) |-> (num # num))) /\
    inl_dynamic_geometry (dyn_floor C vs) dyn s active.ia_state /\
    (case fs of
       [] => inl_saved_activations vs C' lo D site sites dyn active stk U suspended
     | [g] => ?cf stk' ofr U'.
          stk = cf::stk' /\ U = ofr::U' /\ inl_saved_frame g cf ofr /\
          inl_param_values sites dyn ofr.of_params cf.cf_params g.if_state.vs_params
            active.ia_state.vs_params /\
          inl_saved_activations vs C' lo D site sites dyn active stk' U' suspended
     | _ => F)
End

Triviality inl_result_refl:
  inliner_shape_ok C /\ terminates (run_context fuel C vs) ==>
  dead_result_rel D (run_context fuel C vs) (run_context fuel C vs)
Proof
  strip_tac >>
  mp_tac (Q.INST [`r` |-> `run_context fuel C vs`] (SPEC_ALL inl_context_result_cases)) >>
  impl_tac >- simp[] >> strip_tac >>
  irule unit_result_rel_dead_result_rel >>
  simp[unitTransformDefsTheory.unit_result_rel_def, stateEquivTheory.observable_equiv_def]
QED

Definition inl_target_result_def:
  inl_target_result D C' vs r <=>
    ?fuel. dead_result_rel D r (run_context fuel C' vs) /\
      !s. r = Abort Revert_abort s ==>
        ?t. run_context fuel C' vs = Abort Revert_abort t /\
            t.vs_returndata = s.vs_returndata
End

Triviality inl_target_result_finish:
  inl_at_activation vs C' a /\ ALL_DISTINCT (fn_labels a.ia_fn) /\
  inl_active_result C' a.ia_fn a.ia_state r' /\
  ((?post. r' = Halt post) \/ (?tag post. r' = Abort tag post)) /\
  dead_result_rel D r r' /\
  (!s. r = Abort Revert_abort s ==> ?t. r' = Abort Revert_abort t /\
                                       t.vs_returndata = s.vs_returndata) ==>
  inl_target_result D C' vs r
Proof
  simp[inl_at_activation_def, inl_target_result_def] >>
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all inl_pending_context_finish >> metis_tac[]
QED


Theorem inl_site_boundary_initial:
  joint_initial vs C q /\ vs.vs_vars = FEMPTY /\ vs.vs_allocas = FEMPTY /\
  C'.ctx_entry = C.ctx_entry /\
  lookup_function caller.fn_name C.ctx_functions = SOME caller /\
  (!nm. lookup_function nm C'.ctx_functions =
    if nm = caller.fn_name then SOME caller' else lookup_function nm C.ctx_functions) /\
  inline_one_site caller callee site_id ist = SOME (caller',ist') /\
  wf_function caller' /\
  p = inline_prefix ist.is_inline_count /\ r = return_block_label p ist.is_label_counter /\
  ~MEM (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
    (fn_labels caller) /\
  (ctx_has_dalloca C ==> lo <= dyn_floor C vs) /\
  site = <|site_caller := caller; site_callee := callee; site_target := caller';
           site_block := bb; site_index := idx; site_prefix := p; site_return := r;
           site_alloca := aid|> ==>
  ?f a. inl_site_boundary vs C C' lo D site q 1 0 [] FEMPTY [] FEMPTY
         f [] a [] FEMPTY FEMPTY
Proof
  PURE_ONCE_REWRITE_TAC [joint_initial_cases] >>
  disch_then (fn th => MAP_EVERY strip_assume_tac (CONJUNCTS th)) >>
  qabbrev_tac `entry = vs with <|vs_prev_bb := NONE; vs_current_bb := lbl;
                                vs_inst_idx := 0|>` >>
  rename1 `enters_block src _ s` >>
  `enters_block src entry s` by simp[Abbr`entry`] >>
  `s.vs_inst_idx = 0 /\ s.vs_vars = FEMPTY /\ s.vs_allocas = FEMPTY` by
    (qpat_x_assum `enters_block src entry s` mp_tac >>
     simp_tac (srw_ss()) [enters_block_def, Abbr`entry`] >> strip_tac >>
     drule_at (Pat `eval_phis _ _ = OK _`) eval_phis_no_prev >> simp[]) >>
  qabbrev_tac `f = <|if_fn := src; if_state := s; if_owner := 0; if_var := I;
                     if_alloca_id := I; if_occ := FEMPTY; if_prov := FEMPTY;
                     if_tvar := FEMPTY|>` >>
  `src.fn_name = name` by metis_tac[lookup_function_selected_name] >>
  qabbrev_tac `dst = if src = caller then caller' else src` >>
  `name = caller.fn_name <=> src = caller` by metis_tac[optionTheory.SOME_11] >>
  `lookup_function name C'.ctx_functions = SOME dst` by
    (qpat_assum `!nm. lookup_function nm C'.ctx_functions = _`
       (SUBST1_TAC o Q.SPEC `name`) >> Cases_on `src = caller` >> simp[Abbr`dst`]) >>
  `?j. inl_pending_context vs C' dst entry /\ execution_prefix C' dst entry j s /\
    inl_R lo D entry_taint FEMPTY FEMPTY (inl_site_clone_ids site) [f] s` by
    (Cases_on `src = caller`
     >- (mp_tac (Q.INST [`fn'` |-> `caller'`, `clone_ids` |-> `inl_site_clone_ids site`]
           (SPEC_ALL inl_site_root)) >>
         impl_tac >- fs[Abbr`entry`, Abbr`dst`] >>
         simp[Abbr`f`, Abbr`dst`]) >>
     qexists_tac `inst` >> simp[Abbr`dst`] >>
     conj_tac
     >- (simp[Abbr`entry`] >> irule inl_pending_context_root >>
         simp[] >> metis_tac[]) >>
     conj_tac >- metis_tac[execution_prefix_entry] >>
     mp_tac (Q.INST [`tn` |-> `entry_taint`, `clone_ids` |-> `inl_site_clone_ids site`]
       (SPEC_ALL inl_R_initial)) >> simp[Abbr`f`]) >>
  pop_assum strip_assume_tac >>
  `occ_frame_reachable vs C [] [] FEMPTY entry_taint src inst s 1 0 [] FEMPTY [] FEMPTY` by
    (irule occ_frame_reachable_entry >> fs[Abbr`entry`] >> metis_tac[]) >>
  qexistsl_tac [`f`, `<|ia_fn := dst; ia_entry := entry; ia_inst := j; ia_state := s|>`] >>
  qpat_x_assum `q = JointConfig _ _ _ _ _ _ _ _ _ _ _` SUBST_ALL_TAC >>
  simp_tac (srw_ss()) [inl_site_boundary_def, inl_at_activation_def,
    inl_saved_activations_def, inl_site_frame_position_def, inl_param_values_def,
    inl_dynamic_geometry_def, ld_dyn_floor_ok_def, ld_joint_erasure_def,
    ld_joint_geometry_def, inl_available_def, lookup_var_def,
    inl_caller_pc_def, LET_THM, Abbr`f`, Abbr`dst`] >>
  Cases_on `src = caller` >> simp[entry_taint_def, inl_value_agree_def, word_agree_except_def]
QED

Definition inl_site_layout_def:
  inl_site_layout C C' id ist ist' site <=>
    let caller = site.site_caller;
        callee = site.site_callee;
        dst = site.site_target;
        bb = site.site_block;
        i = site.site_index;
        p = site.site_prefix;
        r = site.site_return in
    C'.ctx_entry = C.ctx_entry /\
    lookup_function caller.fn_name C.ctx_functions = SOME caller /\
    (!nm. lookup_function nm C'.ctx_functions =
      if nm = caller.fn_name then SOME dst
      else lookup_function nm C.ctx_functions) /\
    MEM caller (reachable_ctx C).ctx_functions /\
    MEM callee (reachable_ctx C).ctx_functions /\
    wf_function caller /\ wf_function callee /\ wf_function dst /\
    inline_one_site caller callee id ist = SOME (dst,ist') /\
    (?b. find_invoke_site callee.fn_name id caller.fn_blocks 0 = SOME (b,i) /\
      oEL b caller.fn_blocks = SOME bb) /\
    lookup_block bb.bb_label caller.fn_blocks = SOME bb /\
    (?call args. get_instruction bb i = SOME call /\
      call.inst_id = id /\ call.inst_opcode = INVOKE /\
      call.inst_operands = Label callee.fn_name::args) /\
    SUC i < LENGTH bb.bb_instructions /\
    p = inline_prefix ist.is_inline_count /\
    r = return_block_label p ist.is_label_counter /\
    ~MEM r (fn_labels caller) /\
    (!j v. MEM j (fn_insts caller) /\ MEM v j.inst_outputs ==> ~isPREFIX p v) /\
    (!l. MEM l (fn_labels callee) ==>
       ~MEM (STRCAT p l) (fn_labels caller) /\ STRCAT p l <> r) /\
    (!l cb k inst. lookup_block l callee.fn_blocks = SOME cb /\
      get_instruction cb k = SOME inst /\ inst.inst_opcode = ALLOCA ==>
      ?tb j. lookup_block (STRCAT p l) dst.fn_blocks = SOME tb /\
             get_instruction tb k = SOME j /\ j.inst_id = site.site_alloca inst.inst_id /\
             inline_inst_fields j = inline_inst_fields (clone_instruction p (fn_labels callee) inst)) /\
    INJ site.site_alloca
      {inst.inst_id | MEM inst (fn_insts callee) /\ inst.inst_opcode = ALLOCA} UNIV /\
    DISJOINT (inl_site_clone_ids site)
      {inst.inst_id | MEM inst (fn_insts caller) /\ inst.inst_opcode = ALLOCA}
End

Theorem inl_site_layout:
  inline_at_site reach callee id C.ctx_functions ist = (fns,ist') /\
  inliner_shape_ok C /\ inliner_site_fresh C ist /\
  MEM callee (reachable_ctx C).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach ==>
  fns = C.ctx_functions /\ ist' = ist \/
  ?site. site.site_callee = callee /\
    inl_site_layout C (C with ctx_functions := fns) id ist ist' site
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `EVERY wf_function C.ctx_functions /\
    ALL_DISTINCT (MAP (\fn. fn.fn_name) C.ctx_functions)` by
    fs[inliner_shape_ok_def, LET_THM] >>
  drule_all inl_site_context_lookup >> strip_tac >> simp[] >>
  disj2_tac >>
  `MEM caller C.ctx_functions /\ MEM callee C.ctx_functions /\
    MEM caller (reachable_ctx C).ctx_functions` by
    (fs[reachable_ctx_def, MEM_FILTER, EVERY_MEM] >>
     metis_tac[lookup_function_MEM]) >>
  `wf_function caller /\ wf_function callee` by fs[EVERY_MEM] >>
  `(!k. MEM k (fn_ir_inst_ids caller) ==> k < ist.is_next_inst_id) /\
    (!f l. MEM f (reachable_ctx C).ctx_functions /\
           (MEM l (fn_labels f) \/ ?j. MEM j (fn_insts f) /\ MEM l j.inst_outputs) ==>
       ~isPREFIX "inl" l \/ ?k. k < ist.is_inline_count /\ isPREFIX (inline_prefix k) l)` by
    (fs[inliner_site_fresh_def, EVERY_MEM, MEM_FLAT, MEM_MAP, MEM_APPEND,
        cfgTransformPropsTheory.fn_all_vars_in, cfgTransformPropsTheory.inst_vars_in_operands] >>
     metis_tac[]) >>
  `!f bb. MEM f (reachable_ctx C).ctx_functions /\ MEM bb f.fn_blocks ==>
    ~isPREFIX "inl" bb.bb_label \/
    ?k. k < ist.is_inline_count /\ isPREFIX (inline_prefix k) bb.bb_label` by
    (rpt strip_tac >>
     qpat_assum `!f l. MEM f (reachable_ctx C).ctx_functions /\ _ ==> _`
       (qspecl_then [`f`, `bb.bb_label`] mp_tac) >>
     simp[MEM_APPEND, fn_labels_def, MEM_MAP] >> metis_tac[]) >>
  `wf_function caller'` by
    (qspecl_then [`caller`, `callee`, `id`, `ist`, `caller'`, `ist'`] mp_tac
       inline_one_site_structure >>
     impl_tac >- (PURE_REWRITE_TAC [EVERY_MEM] >> metis_tac[]) >>
     simp[]) >>
  Cases_on `find_invoke_site callee.fn_name id caller.fn_blocks 0`
  >- fs[inline_one_site_def] >>
  PairCases_on `x` >>
  drule find_invoke_site_indices >> simp[] >> strip_tac >>
  qabbrev_tac `bb = EL x0 caller.fn_blocks` >>
  `oEL x0 caller.fn_blocks = SOME bb /\ MEM bb caller.fn_blocks` by
    simp[oEL_THM, EL_MEM, Abbr`bb`] >>
  `lookup_block bb.bb_label caller.fn_blocks = SOME bb /\ bb_well_formed bb` by
    (conj_tac >- (irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
     metis_tac[wf_function_def]) >>
  `SUC x1 < LENGTH bb.bb_instructions` by
    metis_tac[invoke_before_terminator, ADD1] >>
  qabbrev_tac `p = inline_prefix ist.is_inline_count` >>
  qabbrev_tac `r = return_block_label p ist.is_label_counter` >>
  `!v. MEM v (fn_labels caller) ==> ~isPREFIX p v` by
    (simp_tac bool_ss [Abbr`p`] >> metis_tac[inline_label_bound_fresh]) >>
  `!j v. MEM j (fn_insts caller) /\ MEM v j.inst_outputs ==> ~isPREFIX p v` by
    (simp_tac bool_ss [Abbr`p`] >> metis_tac[inline_label_bound_fresh]) >>
  `!l. ~MEM (STRCAT p l) (fn_labels caller)` by
    (strip_tac >> strip_tac >>
     `isPREFIX p (STRCAT p l)` by
       (PURE_REWRITE_TAC [isPREFIX_STRCAT] >> qexists_tac `l` >> REFL_TAC) >>
     metis_tac[]) >>
  `~MEM r (fn_labels caller) /\ (!l. MEM l (fn_labels callee) ==>
       ~MEM (STRCAT p l) (fn_labels caller) /\ STRCAT p l <> r)` by
    (conj_tac
     >- (simp_tac bool_ss [Abbr`r`, return_block_label_def] >> metis_tac[]) >>
     simp_tac bool_ss [Abbr`r`, Abbr`p`] >>
     metis_tac[inline_return_clone_distinct]) >>
  `fn_inst_ids_distinct caller'` by fs[wf_function_def] >>
  mp_tac (Q.INST [`fn'` |-> `caller'`, `site_id` |-> `id`, `b` |-> `x0`,
    `i` |-> `x1`, `source` |-> `bb`] (SPEC_ALL inl_site_clone_alloca_ids)) >>
  impl_tac >- simp[Abbr`p`, Abbr`r`] >>
  strip_tac >>
  qexists_tac `<|site_caller := caller; site_callee := callee; site_target := caller';
    site_block := bb; site_index := x1; site_prefix := p; site_return := r;
    site_alloca := rename|>` >>
  simp[inl_site_layout_def, LET_THM, inl_site_clone_ids_def] >>
  conj_tac >- (qexistsl_tac [`EL x1 bb.bb_instructions`, `args`] >>
               simp[get_instruction_def]) >>
  metis_tac[]
QED

Theorem inl_site_layout_clone_inst:
  inl_site_layout C C' id ist ist' site /\
  lookup_block l site.site_callee.fn_blocks = SOME bb /\
  get_instruction bb k = SOME inst /\
  ~is_param_opcode inst.inst_opcode /\
  inst.inst_opcode <> RET /\ inst.inst_opcode <> RETFMP ==>
  ?tb j. lookup_block (STRCAT site.site_prefix l) site.site_target.fn_blocks = SOME tb /\
     get_instruction tb k = SOME j /\
     inline_inst_fields j =
       inline_inst_fields (clone_instruction site.site_prefix (fn_labels site.site_callee) inst) /\
     (inst.inst_opcode = ALLOCA ==> j.inst_id = site.site_alloca inst.inst_id)
Proof
  simp_tac (srw_ss()) [inl_site_layout_def, LET_THM] >>
  disch_then (fn th => MAP_EVERY strip_assume_tac (CONJUNCTS th)) >>
  Cases_on `inst.inst_opcode = ALLOCA`
  >- metis_tac[] >>
  `MEM bb site.site_callee.fn_blocks /\ bb.bb_label = l` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `MEM l (fn_labels site.site_callee)` by metis_tac[fn_labels_def, MEM_MAP] >>
  `bb_well_formed bb` by metis_tac[wf_function_def] >>
  rename1 `find_invoke_site _ _ _ _ = SOME (b,_)` >>
  mp_tac (Q.INST [`caller` |-> `site.site_caller`, `callee` |-> `site.site_callee`,
    `site_id` |-> `id`, `fn'` |-> `site.site_target`, `i` |-> `site.site_index`,
    `p` |-> `site.site_prefix`, `r` |-> `site.site_return`, `lbl` |-> `l`,
    `source` |-> `site.site_block`, `cb` |-> `bb`] (SPEC_ALL inl_site_clone_inst)) >>
  impl_tac >- (fs[get_instruction_def, AllCaseEqs()] >> metis_tac[]) >>
  simp[]
QED

Theorem inl_site_layout_caller_inst:
  inl_site_layout C C' id ist ist' site /\
  lookup_block l site.site_caller.fn_blocks = SOME bb /\
  get_instruction bb k = SOME inst /\
  inst.inst_opcode <> PHI /\
  (l = site.site_block.bb_label ==> k <> site.site_index) ==>
  let after_call = (l = site.site_block.bb_label /\ site.site_index < k) in
  ?tb. lookup_block (if after_call then site.site_return else l)
         site.site_target.fn_blocks = SOME tb /\
       get_instruction tb (if after_call then k - SUC site.site_index else k) = SOME inst
Proof
  simp_tac (srw_ss()) [inl_site_layout_def, LET_THM] >>
  disch_then (fn th => MAP_EVERY strip_assume_tac (CONJUNCTS th)) >>
  rename1 `find_invoke_site _ _ _ _ = SOME (b,_)` >>
  mp_tac (Q.INST [`caller` |-> `site.site_caller`, `callee` |-> `site.site_callee`,
    `site_id` |-> `id`, `fn'` |-> `site.site_target`, `i` |-> `site.site_index`,
    `p` |-> `site.site_prefix`, `r` |-> `site.site_return`,
    `source` |-> `site.site_block`] (SPEC_ALL inl_site_caller_fetch)) >>
  impl_tac >- (fs[wf_function_def] >> decide_tac) >>
  simp[LET_THM]
QED

Triviality inl_identity_operands:
  inl_operands_mapped I i i
Proof
  `inl_map_operand I = I` by (simp[FUN_EQ_THM] >> Cases >> simp[inl_map_operand_def]) >>
  simp[inl_operands_mapped_def]
QED

Theorem inl_site_layout_value_inst:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inl_site_frame_position site f fs a /\
  wf_function f.if_fn /\ active_inst f.if_fn inst f.if_state /\
  ~MEM inst.inst_opcode [JMP; JNZ; PHI; INVOKE; RET; RETFMP] /\
  ~is_param_opcode inst.inst_opcode ==>
  ?j. active_inst a.ia_fn j a.ia_state /\ j.inst_opcode = inst.inst_opcode /\
      inl_operands_mapped f.if_var inst j /\
      j.inst_outputs = MAP f.if_var inst.inst_outputs /\
      (inst.inst_opcode = ALLOCA ==> j.inst_id = f.if_alloca_id inst.inst_id)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `ALL_DISTINCT (fn_labels f.if_fn)` by fs[wf_function_def] >>
  drule_all active_inst_block_lookup >> strip_tac >>
  Cases_on `fs`
  >- (fs[inl_site_frame_position_def] >> Cases_on `f.if_fn = site.site_caller`
      >- (fs[] >>
          `f.if_state.vs_current_bb = site.site_block.bb_label ==>
             f.if_state.vs_inst_idx <> site.site_index` by
             (qpat_assum `inl_site_layout C C' id ist ist' site` mp_tac >>
              PURE_REWRITE_TAC [inl_site_layout_def, LET_THM] >>
              strip_tac >> strip_tac >>
              fs[] >> metis_tac[optionTheory.SOME_11]) >>
          mp_tac (Q.INST [`l` |-> `f.if_state.vs_current_bb`, `k` |-> `f.if_state.vs_inst_idx`]
            (SPEC_ALL inl_site_layout_caller_inst)) >>
          impl_tac >- fs[] >>
          simp[inl_caller_pc_def, LET_THM] >> strip_tac >>
          qexists_tac `inst` >> simp[inl_identity_operands] >>
          irule contextCodegenRelPropsTheory.lookup_instruction_active >>
          fs[inl_caller_pc_def, LET_THM] >> metis_tac[]) >>
      fs[] >> qexists_tac `inst` >> simp[inl_identity_operands] >>
      irule contextCodegenRelPropsTheory.lookup_instruction_active >>
      metis_tac[]) >>
  fs[inl_site_frame_position_def] >>
  qpat_assum `f.if_fn = site.site_callee` (RULE_ASSUM_TAC o ONCE_REWRITE_RULE o single) >>
  mp_tac (Q.INST [`l` |-> `f.if_state.vs_current_bb`, `k` |-> `f.if_state.vs_inst_idx`]
    (SPEC_ALL inl_site_layout_clone_inst)) >>
  impl_tac >- fs[] >> strip_tac >>
  `fn_shape_ok site.site_callee` by
    (fs[inliner_shape_ok_def, o1_ctx_shape_def, LET_THM, EVERY_MEM] >>
     qpat_assum `inl_site_layout C C' id ist ist' site` mp_tac >>
     simp_tac (srw_ss()) [inl_site_layout_def, LET_THM] >>
     metis_tac[o1_fn_shape_def]) >>
  `MAP (clone_operand site.site_prefix (fn_labels site.site_callee)) inst.inst_operands =
    MAP (inl_map_operand (STRCAT site.site_prefix)) inst.inst_operands` by
    (`inl_map_operand (STRCAT site.site_prefix) =
       (\op. case op of Var v => Var (STRCAT site.site_prefix v) | _ => op)` by
       simp[FUN_EQ_THM, inl_map_operand_case] >>
     qpat_assum `inl_map_operand (STRCAT site.site_prefix) = _`
       (PURE_ONCE_REWRITE_TAC o single) >>
     irule inl_clone_value_operands >>
     simp[] >> metis_tac[]) >>
  qexists_tac `j` >>
  simp[inl_operands_mapped_def] >>
  conj_tac
  >- (irule contextCodegenRelPropsTheory.lookup_instruction_active >>
      fs[inl_clone_pc_def] >> metis_tac[]) >>
  fs[inline_inst_fields_def, clone_instruction_def] >>
  irule MAP_CONG >> simp[]
QED

Triviality inl_revert_forward_ops:
  revert_forward_pair bb i j ==>
    i < j /\ j < LENGTH bb.bb_instructions /\
    !k. i <= k /\ k <= j ==>
      ?inst. get_instruction bb k = SOME inst /\
             MEM inst.inst_opcode [RETURNDATACOPY; ASSIGN; REVERT]
Proof
  simp[revert_forward_pair_def] >> strip_tac >>
  `j < LENGTH bb.bb_instructions` by fs[get_instruction_def, AllCaseEqs()] >>
  simp[] >> rpt strip_tac >>
  Cases_on `k = i` >- fs[] >>
  Cases_on `k = j` >- fs[] >>
  `k < LENGTH bb.bb_instructions /\ i < k /\ k < j` by decide_tac >>
  `get_instruction bb k = SOME (EL k bb.bb_instructions)` by simp[get_instruction_def] >>
  metis_tac[]
QED

Triviality inl_forward_position:
  inl_site_frame_position site f fs a /\
  (!k. k < SUC sz ==> ?inst. get_instruction bb (f.if_state.vs_inst_idx + k) = SOME inst /\
                            inst.inst_opcode <> INVOKE) /\
  (f.if_fn = site.site_caller /\ f.if_state.vs_current_bb = site.site_block.bb_label ==>
    bb = site.site_block /\ ?inv. get_instruction bb site.site_index = SOME inv /\
           inv.inst_opcode = INVOKE) /\ k < SUC sz ==>
  inl_site_frame_position site
    (f with if_state := f.if_state with vs_inst_idx := f.if_state.vs_inst_idx + k) fs
    (a with ia_state := a.ia_state with vs_inst_idx := a.ia_state.vs_inst_idx + k)
Proof
  Cases_on `fs` >- (
    simp[inl_site_frame_position_def] >> strip_tac >>
    Cases_on `f.if_fn = site.site_caller` >> fs[] >>
    fs[inl_caller_pc_def, LET_THM] >>
    Cases_on `f.if_state.vs_current_bb = site.site_block.bb_label` >> fs[] >>
    Cases_on `site.site_index < f.if_state.vs_inst_idx`
    >- (`site.site_index < f.if_state.vs_inst_idx + k` by decide_tac >> fs[] >> TRY decide_tac) >>
    fs[] >>
    `f.if_state.vs_inst_idx + k < site.site_index` by
      (spose_not_then assume_tac >>
       `(site.site_index - f.if_state.vs_inst_idx) < SUC sz /\
        f.if_state.vs_inst_idx + (site.site_index - f.if_state.vs_inst_idx) = site.site_index`
         by decide_tac >>
       qpat_x_assum `!k. k < SUC sz ==> _`
         (qspec_then `site.site_index - f.if_state.vs_inst_idx` mp_tac) >>
       simp[] >> metis_tac[optionTheory.SOME_11]) >>
    `~(site.site_index < f.if_state.vs_inst_idx + k)` by decide_tac >>
    simp[]) >>
  simp[inl_site_frame_position_def, inl_clone_pc_def]
QED

Triviality inl_site_position_wf:
  inl_site_layout C C' id ist ist' site /\ wf_function f.if_fn /\
  inl_site_frame_position site f fs a ==>
  wf_function a.ia_fn
Proof
  simp_tac (srw_ss()) [inl_site_layout_def, LET_THM] >> strip_tac >>
  Cases_on `fs` >> fs[inl_site_frame_position_def] >>
  Cases_on `f.if_fn = site.site_caller` >> fs[]
QED

Theorem inl_site_forward_window:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inl_site_frame_position site f fs a /\ wf_function f.if_fn /\
  lookup_block f.if_state.vs_current_bb f.if_fn.fn_blocks = SOME bb /\
  revert_forward_pair bb f.if_state.vs_inst_idx (f.if_state.vs_inst_idx + sz) ==>
  ?tb. lookup_block a.ia_state.vs_current_bb a.ia_fn.fn_blocks = SOME tb /\
    !k. k < SUC sz ==> ?i j.
      get_instruction bb (f.if_state.vs_inst_idx + k) = SOME i /\
      get_instruction tb (a.ia_state.vs_inst_idx + k) = SOME j /\
      j.inst_opcode = i.inst_opcode /\ inl_operands_mapped f.if_var i j /\
      j.inst_outputs = MAP f.if_var i.inst_outputs
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `wf_function a.ia_fn` by metis_tac[inl_site_position_wf] >>
  `ALL_DISTINCT (fn_labels a.ia_fn)` by fs[wf_function_def] >>
  `!k. k < SUC sz ==> ?inst. get_instruction bb (f.if_state.vs_inst_idx + k) = SOME inst /\
                            MEM inst.inst_opcode [RETURNDATACOPY; ASSIGN; REVERT]` by
    (drule inl_revert_forward_ops >> strip_tac >>
     rpt strip_tac >> first_x_assum irule >> decide_tac) >>
  `!k. k < SUC sz ==> ?tb i j.
     lookup_block a.ia_state.vs_current_bb a.ia_fn.fn_blocks = SOME tb /\
     get_instruction bb (f.if_state.vs_inst_idx + k) = SOME i /\
     get_instruction tb (a.ia_state.vs_inst_idx + k) = SOME j /\
     j.inst_opcode = i.inst_opcode /\ inl_operands_mapped f.if_var i j /\
     j.inst_outputs = MAP f.if_var i.inst_outputs` by
    (rpt strip_tac >>
     qabbrev_tac `f' = f with if_state :=
       f.if_state with vs_inst_idx := f.if_state.vs_inst_idx + k` >>
     qabbrev_tac `a' = a with ia_state :=
       a.ia_state with vs_inst_idx := a.ia_state.vs_inst_idx + k` >>
     `inl_site_frame_position site f' fs a'` by
       (mp_tac (SPEC_ALL inl_forward_position) >>
        impl_tac
        >- (simp[] >> conj_tac >- (rpt strip_tac >> res_tac >> fs[] >> metis_tac[]) >>
            strip_tac >>
            qpat_assum `inl_site_layout C C' id ist ist' site` mp_tac >>
            simp_tac (srw_ss()) [inl_site_layout_def, LET_THM] >>
            strip_tac >> fs[] >> metis_tac[optionTheory.SOME_11]) >>
        simp[Abbr`f'`, Abbr`a'`]) >>
     qpat_assum `!k. k < SUC sz ==> _` (drule_then strip_assume_tac) >>
     `active_inst f'.if_fn inst f'.if_state` by
       (simp[Abbr`f'`] >> irule contextCodegenRelPropsTheory.lookup_instruction_active >>
        qexists_tac `bb` >> simp[] >> metis_tac[ADD_COMM]) >>
     mp_tac (Q.INST [`f` |-> `f'`, `a` |-> `a'`] (SPEC_ALL inl_site_layout_value_inst)) >>
     impl_tac >- (simp[Abbr`f'`] >> gvs[is_param_opcode_def]) >>
     strip_tac >>
     `ALL_DISTINCT (fn_labels a'.ia_fn)` by simp[Abbr`a'`] >>
     drule_all active_inst_block_lookup >> strip_tac >>
     rename1 `lookup_block a'.ia_state.vs_current_bb a'.ia_fn.fn_blocks = SOME tb` >>
     qexistsl_tac [`tb`, `inst`, `j`] >>
     fs[Abbr`f'`, Abbr`a'`]) >>
  qpat_assum `!k. k < SUC sz ==> ?tb i j. _`
    (qspec_then `0` (strip_assume_tac o (fn th => MATCH_MP th (DECIDE ``0 < SUC sz``)))) >>
  qexists_tac `tb` >> simp[] >> metis_tac[optionTheory.SOME_11, ADD_COMM]
QED

Triviality inl_scalar_operand_value:
  inl_R lo D tn sites dyn clone_ids (f::fs) t /\
  f.if_prov = G /\ f.if_occ = H /\ f.if_tvar = tn.t_var /\
  op_prov G op = NONE /\ op_prov H op = NONE /\ op_taint tn op = {} /\
  (!v. op = Var v ==> ~retpc_var f.if_fn v) /\
  eval_operand op f.if_state = SOME x ==>
  eval_operand (inl_map_operand f.if_var op) t = SOME x
Proof
  simp[inl_R_def, LET_THM] >> rpt strip_tac >>
  mp_tac (SPEC_ALL inl_eval_operand) >>
  impl_tac >- simp[] >>
  `(tn with t_var := f.if_tvar) = tn` by simp[taint_component_equality] >>
  simp[inl_map_operand_case, inl_value_agree_def] >>
  metis_tac[frameRelocationGuardedValuesTheory.word_agree_except_empty]
QED

Triviality inl_forward_size_value:
  occ_frame_reachable vs C stk PG G tn fn inst s n owner U B HP H /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  taint_ok fn tn inst s /\ active_inst fn inst s /\ opaque_use_ok fn /\
  inst.inst_opcode = RETURNDATACOPY /\ inst.inst_operands = [p; Lit 0w; szop] /\
  inl_R lo D tn sites dyn clone_ids (f::fs) t /\
  f.if_state = s /\ f.if_fn = fn /\ f.if_prov = G /\ f.if_occ = H /\ f.if_tvar = tn.t_var /\
  eval_operand szop s = SOME x ==>
  eval_operand (inl_map_operand f.if_var szop) t = SOME x
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `op_prov G szop = NONE /\ op_prov H szop = NONE` by
    (mp_tac (Q.INST [`a` |-> `owner`, `op` |-> `szop`]
         (SPEC_ALL inl_scalar_operand_provenance)) >>
     simp[pointerConfinedDefsTheory.is_pointer_preserving_op_def,
          memLocDefsTheory.mem_read_ops_def, memLocDefsTheory.mem_write_ops_def] >>
     Cases_on `szop = Lit 0w` >> Cases_on `szop = p` >> fs[op_prov_def]) >>
  `op_taint tn szop = {}` by
    (spose_not_then assume_tac >>
     qpat_assum `taint_ok fn tn inst s`
       (qspec_then `szop` mp_tac o CONJUNCT1 o PURE_REWRITE_RULE [taint_ok_def]) >>
     simp[]) >>
  `!v. szop = Var v ==> ~retpc_var fn v` by
    (gen_tac >> disch_tac >> irule ld_active_operand_non_retpc >>
     simp[] >> qexistsl_tac [`inst`, `s`] >> simp[retpc_use_ok_def] >> metis_tac[]) >>
  mp_tac (Q.INST [`op` |-> `szop`] (SPEC_ALL inl_scalar_operand_value)) >>
  impl_tac >- fs[] >>
  simp[]
QED

Theorem inl_site_forward_result:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn inst s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  taint_ok fn tn inst s /\ wf_function fn /\ opaque_use_ok fn /\ active_inst fn inst s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  revert_forward_pair bb s.vs_inst_idx (s.vs_inst_idx + sz) /\
  rfp_cut_safe_at fn s /\
  joint_segment C (JointConfig stk PG G tn fn inst s oms om hs h) w qe /\
  decoration_finish C r qe /\ ~vs.vs_halted /\
  ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) ==>
  inl_target_result D C' vs r
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_x_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_def]) >>
  `~s.vs_halted` by
    metis_tac[occ_frame_reachable_projection, reachableNonhaltedTheory.frame_reachable_not_halted] >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  `exec_block 0 C bb s = r` by
    (drule revert_forward_pair_split >> strip_tac >>
     rename1 `bb.bb_instructions = pre ++ cur::mid ++ rev::post` >>
     mp_tac (Q.SPECL [`w`, `JointConfig stk PG G tn fn inst s oms om hs h`, `qe`]
       inl_revert_forward_source) >>
     impl_tac >- simp[] >>
     disch_then (qspecl_then [`stk`, `PG`, `G`, `tn`, `fn`, `inst`, `s`,
        `oms`, `om`, `hs`, `h`, `bb`, `cur::mid`, `rev`, `post`] mp_tac) >>
     impl_tac
     >- (`DROP s.vs_inst_idx bb.bb_instructions = (cur::mid) ++ rev::post` by
           (qpat_assum `bb.bb_instructions = _` (PURE_ONCE_REWRITE_TAC o single) >>
            asm_rewrite_tac[] >>
            PURE_REWRITE_TAC [GSYM APPEND_ASSOC, rich_listTheory.DROP_LENGTH_APPEND] >>
            simp[]) >>
         simp[EVERY_MEM] >> fs[EVERY_MEM]) >>
     simp[]) >>
  `revert_forward_pair (bb with bb_instructions := DROP s.vs_inst_idx bb.bb_instructions)
     0 sz` by
    (qpat_assum `rfp_cut_safe_at fn s`
       (qspecl_then [`bb`, `s.vs_inst_idx`, `s.vs_inst_idx + sz`] mp_tac o
        PURE_REWRITE_RULE [rfp_cut_safe_at_def]) >>
     simp[]) >>
  `wf_function a.ia_fn` by metis_tac[inl_site_position_wf] >>
  `ALL_DISTINCT (fn_labels a.ia_fn)` by fs[wf_function_def] >>
  `INJ f.if_var UNIV UNIV` by
    (Cases_on `fs` >> fs[inl_site_frame_position_def] >>
     simp[INJ_DEF, STRCAT_11]) >>
  `get_instruction bb s.vs_inst_idx = SOME inst` by
    metis_tac[active_inst_block_lookup, wf_function_def, optionTheory.SOME_11] >>
  `inst.inst_opcode = RETURNDATACOPY` by
    (qpat_assum `revert_forward_pair bb _ _`
       (mp_tac o PURE_REWRITE_RULE [revert_forward_pair_def]) >>
     strip_tac >> metis_tac[optionTheory.SOME_11]) >>
  `inl_available f.if_var s a.ia_state /\ s.vs_returndata = a.ia_state.vs_returndata` by
    (qpat_assum `inl_R _ _ _ _ _ _ _ _`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_R_def, LET_THM]) >>
     qpat_assum `EVERY _ (f::fs)`
       (strip_assume_tac o REWRITE_RULE [EVERY_DEF, BETA_THM]) >>
     metis_tac[]) >>
  `?tb. lookup_block a.ia_state.vs_current_bb a.ia_fn.fn_blocks = SOME tb /\
     !k. k < SUC sz ==> ?i j.
       get_instruction bb (s.vs_inst_idx + k) = SOME i /\
       get_instruction tb (a.ia_state.vs_inst_idx + k) = SOME j /\
       j.inst_opcode = i.inst_opcode /\ inl_operands_mapped f.if_var i j /\
       j.inst_outputs = MAP f.if_var i.inst_outputs` by
    (mp_tac (SPEC_ALL inl_site_forward_window) >> impl_tac >- fs[] >> fs[]) >>
  pop_assum strip_assume_tac >>
  `!p szop i. get_instruction bb s.vs_inst_idx = SOME i /\
       i.inst_operands = [p; Lit 0w; szop] ==>
       eval_operand szop s = eval_operand (inl_map_operand f.if_var szop) a.ia_state` by
    (rpt gen_tac >> strip_tac >>
     `i = inst` by metis_tac[optionTheory.SOME_11] >>
     qpat_x_assum `i = inst` SUBST_ALL_TAC >>
     `?x y. eval_operand p s = SOME x /\ eval_operand szop s = SOME y` by
       metis_tac[inl_revert_forward_head] >>
     pop_assum strip_assume_tac >>
     mp_tac (Q.INST [`t` |-> `a.ia_state`, `x` |-> `y`,
         `clone_ids` |-> `inl_site_clone_ids site`] (SPEC_ALL inl_forward_size_value)) >>
     simp[]) >>
  qabbrev_tac `ren = f.if_var` >>
  mp_tac (Q.INST [`f` |-> `ren`, `t` |-> `a.ia_state`,
       `j` |-> `sz`, `fuel` |-> `0`, `tfuel` |-> `0`] (SPEC_ALL inl_revert_forward_block)) >>
  impl_tac >- simp[] >> strip_tac >>
  irule inl_target_result_finish >>
  qexistsl_tac [`a`, `Abort tag t'`] >> simp[] >>
  irule inl_active_result_exit >>
  simp[finite_block_iff] >> metis_tac[]
QED

Theorem inl_site_boundary_frontier:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn inst s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn ==>
  raw_reachable vs C' a.ia_fn a.ia_inst a.ia_state /\
  s.vs_alloca_next <= a.ia_state.vs_alloca_next
Proof
  simp_tac (srw_ss()) [inl_site_boundary_def, inl_at_activation_def] >>
  metis_tac[inl_pending_context_reachable, inl_R_alloca_next]
QED

Definition inl_config_frontier_def:
  inl_config_frontier (JointConfig stk PG G tn fn inst s oms om hs h) =
    s.vs_alloca_next
End

Triviality inl_revert_forward_frontier_step:
  ALL_DISTINCT (fn_labels fn) /\
  joint_revert_suffix fn bb i j q /\
  joint_transition C q ev q' ==>
  inl_config_frontier q' = inl_config_frontier q
Proof
  Cases_on `q` >> simp[frameJointRevertTheory.joint_revert_suffix_def] >>
  rpt strip_tac >>
  `active_inst fn i0 v` by
    (qpat_x_assum `joint_transition C _ _ _` mp_tac >>
     simp_tac (srw_ss()) [Once joint_transition_cases] >>
     rpt strip_tac >> gvs[]) >>
  `get_instruction bb v.vs_inst_idx = SOME i0` by
    metis_tac[frameJointRevertTheory.forwarding_active_lookup] >>
  `MEM i0.inst_opcode [RETURNDATACOPY; ASSIGN; REVERT]` by
    metis_tac[inl_revert_forward_ops, optionTheory.SOME_11] >>
  qpat_x_assum `joint_transition C _ _ _` mp_tac >>
  simp[Once joint_transition_cases] >> rpt strip_tac >>
  gvs[inl_config_frontier_def, is_terminator_def, step_inst_non_invoke] >>
  TRY (qpat_assum `step_inst_base _ _ = IntRet _ _`
         (mp_tac o MATCH_MP opcodeClassTheory.step_inst_base_intret_opcodes) >>
       simp[] >> NO_TAC) >>
  qspecl_then [`i0`, `v`, `s'`] mp_tac step_inst_base_preserves_alloca_next >>
  simp[] >> strip_tac >>
  qpat_assum `enters_block _ _ _` (mp_tac o MATCH_MP ld_enters_block_frontier) >>
  simp[]
QED

Theorem inl_revert_forward_frontier_segment:
  !w q qe.
    joint_segment C q w qe /\ ALL_DISTINCT (fn_labels fn) /\
    joint_revert_suffix fn bb i j q ==>
    inl_config_frontier qe = inl_config_frontier q
Proof
  Induct >> simp[joint_segment_def] >>
  Cases_on `h` >> simp[joint_segment_def] >>
  metis_tac[frameJointRevertTheory.joint_revert_suffix_step,
            inl_revert_forward_frontier_step]
QED

Theorem inl_site_layout_active:
  inl_site_layout C C' id ist ist' site /\ wf_function f.if_fn /\
  inl_site_frame_position site f fs a /\ active_inst f.if_fn inst f.if_state /\
  inst.inst_opcode <> PHI ==>
  ?j. active_inst a.ia_fn j a.ia_state
Proof
  simp_tac (srw_ss()) [inl_site_layout_def, LET_THM] >>
  disch_then (fn th => MAP_EVERY strip_assume_tac (CONJUNCTS th)) >>
  rename1 `find_invoke_site _ _ _ _ = SOME (b,_)` >>
  Cases_on `fs`
  >- (fs[inl_site_frame_position_def] >>
      Cases_on `f.if_fn = site.site_caller`
      >- (fs[] >>
          `?lbl. fn_entry_label site.site_callee = SOME lbl` by
            (fs[wf_function_def, fn_has_entry_def, fn_entry_label_def] >>
             Cases_on `site.site_callee.fn_blocks` >> fs[entry_block_def]) >>
          pop_assum strip_assume_tac >>
          mp_tac (Q.INST [`caller` |-> `site.site_caller`, `callee` |-> `site.site_callee`,
            `site_id` |-> `id`, `fn'` |-> `site.site_target`, `i` |-> `site.site_index`,
            `p` |-> `site.site_prefix`, `r` |-> `site.site_return`, `source` |-> `site.site_block`,
            `s` |-> `f.if_state`, `t` |-> `a.ia_state`] (SPEC_ALL inl_site_caller_active)) >>
          impl_tac >- (fs[wf_function_def] >> decide_tac) >>
          metis_tac[]) >>
      fs[] >>
      `ALL_DISTINCT (fn_labels f.if_fn)` by fs[wf_function_def] >>
      drule_all active_inst_block_lookup >> strip_tac >>
      qexists_tac `inst` >>
      irule contextCodegenRelPropsTheory.lookup_instruction_active >>
      metis_tac[]) >>
  fs[inl_site_frame_position_def] >>
  qpat_assum `f.if_fn = site.site_callee` (RULE_ASSUM_TAC o ONCE_REWRITE_RULE o single) >>
  `MEM f.if_state.vs_current_bb (fn_labels site.site_callee)` by
    (`ALL_DISTINCT (fn_labels site.site_callee)` by fs[wf_function_def] >>
     drule_all active_inst_block_lookup >> strip_tac >>
     fs[fn_labels_def, MEM_MAP] >> metis_tac[lookup_block_MEM, lookup_block_label]) >>
  mp_tac (Q.INST [`caller` |-> `site.site_caller`, `callee` |-> `site.site_callee`,
    `site_id` |-> `id`, `fn'` |-> `site.site_target`, `i` |-> `site.site_index`,
    `p` |-> `site.site_prefix`, `r` |-> `site.site_return`, `source` |-> `site.site_block`,
    `s` |-> `f.if_state`, `t` |-> `a.ia_state`] (SPEC_ALL inl_site_clone_active)) >>
  impl_tac >- (fs[inl_clone_pc_def, get_instruction_def, AllCaseEqs()] >> metis_tac[]) >>
  simp[]
QED

Theorem inl_site_layout_next:
  inl_site_layout C C' id ist ist' site /\ wf_function f.if_fn /\
  inl_site_frame_position site f fs a /\ inl_at_activation vs C' a /\
  (fs = [] /\ f.if_fn = site.site_caller ==>
    ~(f.if_state.vs_current_bb = site.site_block.bb_label /\
      f.if_state.vs_inst_idx = site.site_index)) /\
  ~is_terminator inst.inst_opcode /\ ~is_terminator a.ia_inst.inst_opcode /\
  step_inst fuel C inst f.if_state = OK sp /\
  step_inst tfuel C' a.ia_inst a.ia_state = OK tp /\
  active_inst f.if_fn next (sp with vs_inst_idx := SUC f.if_state.vs_inst_idx) /\
  next.inst_opcode <> PHI ==>
  ?b. b.ia_fn = a.ia_fn /\ b.ia_entry = a.ia_entry /\
      b.ia_state = (tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx) /\
      inl_at_activation vs C' b /\
      inl_site_frame_position site
        (f with if_state := sp with vs_inst_idx := SUC f.if_state.vs_inst_idx) fs b
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `sp.vs_current_bb = f.if_state.vs_current_bb /\
   tp.vs_current_bb = a.ia_state.vs_current_bb` by
    metis_tac[step_preserves_control_flow] >>
  qabbrev_tac `g = f with if_state := sp with vs_inst_idx := SUC f.if_state.vs_inst_idx` >>
  qabbrev_tac `b0 = a with ia_state := tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx` >>
  `inl_site_frame_position site g fs b0` by
    (Cases_on `fs` >- (
      Cases_on `f.if_fn = site.site_caller` >>
      fs[inl_site_frame_position_def, Abbr`g`, Abbr`b0`] >>
      drule inl_caller_pc_next >>
      simp[inl_caller_pc_def, LET_THM, next_inst_def, ADD1]) >>
     fs[inl_site_frame_position_def, inl_clone_pc_def, Abbr`g`, Abbr`b0`]) >>
  `wf_function g.if_fn /\ active_inst g.if_fn next g.if_state` by simp[Abbr`g`] >>
  `?j. active_inst b0.ia_fn j b0.ia_state` by
    metis_tac[inl_site_layout_active] >>
  pop_assum strip_assume_tac >>
  `execution_prefix C' a.ia_fn a.ia_entry a.ia_inst a.ia_state` by
    fs[inl_at_activation_def] >>
  `active_inst a.ia_fn a.ia_inst a.ia_state` by metis_tac[execution_prefix_active] >>
  `active_inst a.ia_fn j (tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx)` by
    fs[Abbr`b0`] >>
  `execution_prefix C' a.ia_fn a.ia_entry j
     (tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx)` by
    metis_tac[execution_prefix_next] >>
  qexists_tac `b0 with ia_inst := j` >>
  simp[Abbr`b0`, inl_at_activation_def] >>
  conj_tac >- fs[inl_at_activation_def] >>
  qpat_x_assum `inl_site_frame_position site g fs b0` mp_tac >>
  Cases_on `fs` >> simp[inl_site_frame_position_def]
QED

Definition inl_vars_owned_def:
  inl_vars_owned fn s <=>
    !v. v IN FDOM s.vs_vars ==> ?j. MEM j (fn_insts fn) /\ MEM v j.inst_outputs
End

Triviality inl_enters_vars_owned:
  enters_block fn s t /\ inl_vars_owned fn s ==> inl_vars_owned fn t
Proof
  rw[enters_block_def, inl_vars_owned_def] >>
  CCONTR_TAC >>
  `!i. MEM i (TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions) ==>
         ~MEM v i.inst_outputs` by
    metis_tac[rich_listTheory.MEM_TAKE, lookup_block_MEM, venomFnInstsProofsTheory.MEM_fn_insts] >>
  `lookup_var v s_phi = lookup_var v s` by
    metis_tac[venomExecPropsTheory.eval_phis_lookup_frame] >>
  gvs[lookup_var_def, FLOOKUP_DEF] >> metis_tac[]
QED

Theorem inl_reachable_vars_owned:
  !vs C stk PG G tn fn inst s.
    frame_reachable vs C stk PG G tn fn inst s ==>
    vs.vs_vars = FEMPTY ==>
    inl_vars_owned fn s /\
    EVERY (\f. inl_vars_owned f.cf_fn f.cf_state /\ MEM f.cf_inst (fn_insts f.cf_fn)) stk
Proof
  ho_match_mp_tac frame_reachable_ind >> rpt conj_tac
  >- (simp[] >> rpt strip_tac >> irule inl_enters_vars_owned >>
      qexists_tac `vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` >>
      simp[inl_vars_owned_def])
  >- (rpt strip_tac >> gs[] >>
      fs[inl_vars_owned_def] >> rpt strip_tac >>
      Cases_on `MEM v inst.inst_outputs`
      >- metis_tac[active_inst_mem_fn_insts] >>
      `lookup_var v s' = lookup_var v s` by
        metis_tac[step_preserves_non_output_vars] >>
      Cases_on `v IN FDOM s.vs_vars` >> gvs[lookup_var_def, FLOOKUP_DEF] >> metis_tac[])
  >- (rpt strip_tac >> gs[] >>
      irule inl_enters_vars_owned >> qexists_tac `s'` >> simp[] >>
      fs[inl_vars_owned_def] >> rpt strip_tac >>
      `lookup_var v s' = lookup_var v s` by
        metis_tac[step_terminator_preserves_vars] >>
      Cases_on `v IN FDOM s.vs_vars` >> gvs[lookup_var_def, FLOOKUP_DEF] >> metis_tac[])
  >- (rpt strip_tac >> gs[]
      >- (irule inl_enters_vars_owned >> qexists_tac `cs` >> simp[] >>
          gvs[setup_callee_def, AllCaseEqs(), inl_vars_owned_def] >>
          qpat_assum `_ = cs` (simp o single o GSYM)) >>
      metis_tac[active_inst_mem_fn_insts]) >>
  rpt strip_tac >> gs[] >>
  drule bind_outputs_fdom >>
  Cases_on `ret.iret_adopt_fmp` >>
  simp[adopt_return_fmp_def, merge_callee_state_def, inl_vars_owned_def] >>
  fs[inl_vars_owned_def] >> metis_tac[]
QED

Theorem inl_site_clone_namespace:
  inl_site_layout C C' id ist ist' site /\
  inl_site_frame_position site f (g::gs) a /\
  inl_vars_owned g.if_fn g.if_state /\
  v IN FDOM g.if_state.vs_vars ==>
  g.if_var v <> f.if_var u
Proof
  simp_tac (srw_ss()) [inl_site_layout_def, LET_THM, inl_site_frame_position_def,
                      inl_vars_owned_def] >>
  rpt strip_tac >> gvs[] >>
  `isPREFIX (inline_prefix ist.is_inline_count)
      (STRCAT (inline_prefix ist.is_inline_count) u)` by
    (PURE_REWRITE_TAC [isPREFIX_STRCAT] >> qexists_tac `u` >> REFL_TAC) >>
  metis_tac[]
QED

Theorem inl_saved_activations_step:
  !suspended child stk U sites dyn child' sites' dyn'.
    inl_saved_activations vs C lo D site sites dyn child stk U suspended /\
    child'.ia_fn = child.ia_fn /\ child'.ia_entry = child.ia_entry /\
    sites SUBMAP sites' /\ dyn SUBMAP dyn' ==>
    inl_saved_activations vs C lo D site sites' dyn' child' stk U suspended
Proof
  Induct >> simp[inl_saved_activations_def] >>
  gen_tac >> PairCases_on `h` >>
  simp_tac (srw_ss()) [inl_saved_activations_def, inl_target_call_def] >>
  rpt gen_tac >> strip_tac >>
  rpt (goal_assum drule) >> simp[] >>
  qexistsl_tac [`tn`, `sites0`, `dyn0`] >> simp[] >>
  conj_tac >- metis_tac[SUBMAP_TRANS] >>
  conj_tac >- metis_tac[SUBMAP_TRANS] >>
  Cases_on `h1` >> gvs[]
  >- (first_x_assum (qspecl_then [`h2`, `stk'`, `U'`, `sites`, `dyn0`, `h2`,
        `sites'`, `dyn0`] mp_tac) >> simp[SUBMAP_REFL] >> metis_tac[]) >>
  Cases_on `t` >> gvs[] >>
  rpt (goal_assum drule) >> simp[] >>
  conj_tac >- metis_tac[] >>
  first_x_assum (qspecl_then [`h2`, `stk''`, `U''`, `sites`, `dyn0`, `h2`,
    `sites'`, `dyn0`] mp_tac) >> simp[SUBMAP_REFL]
QED


Triviality inl_revert_forward_unique:
  bb_well_formed bb /\ revert_forward_pair bb i j /\ revert_forward_pair bb i' j' ==>
  i = i' /\ j = j'
Proof
  simp[revert_forward_pair_def] >> strip_tac >>
  `j = PRE (LENGTH bb.bb_instructions) /\ j' = PRE (LENGTH bb.bb_instructions)` by
    (fs[bb_well_formed_def, get_instruction_def, AllCaseEqs()] >>
     metis_tac[is_terminator_def]) >>
  `j = j'` by simp[] >>
  Cases_on `i < i'` >- (
    `ASSIGN = RETURNDATACOPY` by metis_tac[] >> fs[]) >>
  Cases_on `i' < i` >- (
    `ASSIGN = RETURNDATACOPY` by metis_tac[] >> fs[]) >>
  decide_tac
QED

Definition inl_cut_tail_def:
  inl_cut_tail fn s <=>
    ?bb i j. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      revert_forward_pair bb i j /\ i < s.vs_inst_idx /\ s.vs_inst_idx <= j /\
      revert_forward_pair
        (bb with bb_instructions := DROP i bb.bb_instructions) 0 (j - i)
End

Theorem inl_cut_tail_entry:
  enters_block fn s t ==> ~inl_cut_tail fn t
Proof
  strip_tac >> CCONTR_TAC >> fs[] >>
  fs[enters_block_def, inl_cut_tail_def] >> rfs[] >>
  drule eval_phis_preserves_current_bb >> strip_tac >> gvs[] >>
  fs[revert_forward_pair_def, get_instruction_def, AllCaseEqs()] >>
  `RETURNDATACOPY = PHI` by metis_tac[phi_prefix_length_el_phi] >>
  fs[]
QED

Theorem inl_copy_cut_safe:
  wf_function fn /\ lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  revert_forward_pair bb s.vs_inst_idx j /\
  revert_forward_pair
    (bb with bb_instructions := DROP s.vs_inst_idx bb.bb_instructions)
    0 (j - s.vs_inst_idx) ==>
  rfp_cut_safe_at fn s
Proof
  simp[rfp_cut_safe_at_def] >> rpt strip_tac >> gvs[] >>
  `bb_well_formed bb` by metis_tac[lookup_block_MEM, wf_function_def] >>
  metis_tac[inl_revert_forward_unique]
QED

Theorem inl_cut_tail_next:
  ~inl_cut_tail fn s /\ wf_function fn /\ t.vs_current_bb = s.vs_current_bb /\
  t.vs_inst_idx = SUC s.vs_inst_idx /\ inl_cut_tail fn t ==>
  ?bb sz. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    revert_forward_pair bb s.vs_inst_idx (s.vs_inst_idx + sz) /\
    rfp_cut_safe_at fn s
Proof
  simp[inl_cut_tail_def] >> rpt strip_tac >>
  `i = s.vs_inst_idx` by
    (spose_not_then assume_tac >> `i < s.vs_inst_idx /\ s.vs_inst_idx <= j` by decide_tac >>
     metis_tac[]) >>
  `j = s.vs_inst_idx + (j - s.vs_inst_idx)` by decide_tac >>
  `rfp_cut_safe_at fn s` by metis_tac[inl_copy_cut_safe] >>
  qexistsl_tac [`bb`, `j-s.vs_inst_idx`] >> metis_tac[ADD_COMM]
QED

Theorem inl_revert_cut_tail:
  wf_function fn /\ active_inst fn inst s /\ inst.inst_opcode = REVERT /\
  in_revert_forward fn s /\ rfp_cut_safe_at fn s ==>
  inl_cut_tail fn s
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  qpat_x_assum `in_revert_forward fn s`
    (strip_assume_tac o PURE_REWRITE_RULE [in_revert_forward_def, revert_forward_at_def])
  >- (`get_instruction bb s.vs_inst_idx = SOME inst` by
        metis_tac[frameJointRevertTheory.forwarding_active_lookup] >>
      gvs[revert_forward_pair_def]) >>
  simp_tac (srw_ss()) [inl_cut_tail_def] >>
  metis_tac[rfp_cut_safe_at_def, revert_forward_pair_def, LESS_EQ_REFL]
QED

Theorem inl_param_values_extend:
  inl_param_values sites dyn HP PG src dst /\
  sites SUBMAP sites' /\ dyn SUBMAP dyn' ==>
  inl_param_values sites' dyn' HP PG src dst
Proof
  simp[inl_param_values_def] >> strip_tac >>
  rpt strip_tac >> first_x_assum (qspec_then `k` mp_tac) >> simp[] >>
  Cases_on `if k < LENGTH PG then EL k PG else NONE` >>
  Cases_on `if k < LENGTH HP then EL k HP else NONE` >>
  fs[inl_value_agree_def, ld_value_agree_def, SUBMAP_FLOOKUP_EQN,
     pairTheory.pair_CASE_def] >> rpt strip_tac >> res_tac >> metis_tac[]
QED

Theorem inl_eval_invoke_args:
  !ops src. eval_operands ops f.if_state = SOME src /\
    inl_vars_agree sites dyn f t /\ f.if_state.vs_labels = t.vs_labels /\
    f.if_tvar = tn.t_var /\
    (!v. MEM (Var v) ops ==> ~retpc_var f.if_fn v) /\
    (!op. MEM op ops ==> op_taint tn op = {}) ==>
    ?dst. eval_operands (MAP (inl_map_operand f.if_var) ops) t = SOME dst /\
      inl_param_values sites dyn (MAP (op_prov f.if_occ) ops)
        (MAP (op_prov f.if_prov) ops) src dst
Proof
  Induct >> simp[eval_operands_def, inl_param_values_def, AllCaseEqs()] >>
  rpt gen_tac >> strip_tac >>
  rename1 `eval_operand h f.if_state = SOME x` >>
  rename1 `eval_operands ops f.if_state = SOME xs` >>
  `?y. eval_operand (inl_map_operand f.if_var h) t = SOME y /\
       inl_value_agree sites dyn (op_prov f.if_occ h) (op_prov f.if_prov h)
         {} x y` by
    (mp_tac (Q.INST [`op` |-> `h`] (SPEC_ALL inl_eval_operand)) >>
     impl_tac >- metis_tac[] >>
     simp[inl_map_operand_case] >>
     `tn with t_var := f.if_tvar = tn` by simp[taint_component_equality] >>
     simp[]) >>
  pop_assum strip_assume_tac >>
  first_x_assum (qspec_then `xs` mp_tac) >>
  impl_tac >- metis_tac[] >> strip_tac >>
  rename1 `eval_operands (MAP _ ops) t = SOME ys` >>
  qexists_tac `y::ys` >> gvs[inl_param_values_def] >>
  Cases >> simp[]
QED

Theorem inl_dynamic_geometry_fresh:
  inl_dynamic_geometry fl dyn s t /\ 0 < z ==>
  FLOOKUP dyn (w2n s.vs_fmp,z) = NONE
Proof
  rw[inl_dynamic_geometry_def] >>
  Cases_on `FLOOKUP dyn (w2n s.vs_fmp,z)` >> simp[] >>
  res_tac >> decide_tac
QED

Theorem inl_dynamic_geometry_extend:
  inl_dynamic_geometry fl dyn s t /\
  fl <= w2n s.vs_fmp /\ fl <= w2n t.vs_fmp /\
  w2n sp.vs_fmp = w2n s.vs_fmp + z /\
  w2n tp.vs_fmp = w2n t.vs_fmp + z /\
  dyn' = (if z = 0 then dyn else dyn |+ ((w2n s.vs_fmp,z),w2n t.vs_fmp)) ==>
  dyn SUBMAP dyn' /\ inl_dynamic_geometry fl dyn' sp tp
Proof
  strip_tac >>
  Cases_on `z = 0` >- (gvs[inl_dynamic_geometry_def] >> metis_tac[]) >>
  `FLOOKUP dyn (w2n s.vs_fmp,z) = NONE` by
    metis_tac[inl_dynamic_geometry_fresh, NOT_ZERO_LT_ZERO] >>
  fs[inl_dynamic_geometry_def, SUBMAP_FLOOKUP_EQN] >>
  rpt conj_tac
  >- (rpt strip_tac >> simp[FLOOKUP_UPDATE] >> metis_tac[optionTheory.NOT_SOME_NONE])
  >- (rpt strip_tac >> gvs[FLOOKUP_UPDATE, AllCaseEqs()] >> res_tac >> decide_tac) >>
  rpt gen_tac >> strip_tac >>
  Cases_on `(b,z') = (w2n s.vs_fmp,z)` >>
  Cases_on `(d,w) = (w2n s.vs_fmp,z)` >>
  FULL_SIMP_TAC bool_ss [FLOOKUP_UPDATE, pairTheory.PAIR_EQ,
    optionTheory.SOME_11] >> gvs[] >>
  metis_tac[]
QED

Theorem inl_site_layout_callee:
  inl_site_layout C C' id ist ist' site /\ wf_function fn /\
  lookup_function name C.ctx_functions = SOME fn /\
  tfn = (if fn = site.site_caller then site.site_target else fn) ==>
  lookup_function name C'.ctx_functions = SOME tfn /\
  wf_function tfn /\ fn_entry_label tfn = fn_entry_label fn
Proof
  simp_tac (srw_ss()) [inl_site_layout_def, LET_THM] >> strip_tac >>
  `name = site.site_caller.fn_name <=> fn = site.site_caller` by
    metis_tac[lookup_function_selected_name, optionTheory.SOME_11] >>
  Cases_on `fn = site.site_caller` >> simp[] >>
  `site.site_caller.fn_blocks <> []` by fs[wf_function_def, fn_has_entry_def] >>
  drule_all inline_one_site_first_label >> strip_tac >>
  Cases_on `site.site_caller.fn_blocks` >> Cases_on `site.site_target.fn_blocks` >>
  fs[fn_entry_label_def, entry_block_def, wf_function_def, fn_has_entry_def]
QED

Theorem inl_R_update_tvar:
  inl_R lo D (tn with t_var := tv) sites dyn clone_ids frames t <=>
  inl_R lo D tn sites dyn clone_ids frames t
Proof
  simp[inl_R_def, LET_THM, ld_shared_agree_def]
QED

Theorem inl_site_layout_call_entry:
  inl_site_layout C C' id ist ist' site /\ wf_function fn /\
  lookup_function name C.ctx_functions = SOME fn /\
  setup_callee fn args f.if_state = SOME cs /\
  enters_block fn cs s /\
  inl_R lo D tn sites dyn (inl_site_clone_ids site) (f::fs) a.ia_state /\
  inl_at_activation vs C' a /\
  wf_function a.ia_fn /\ a.ia_inst.inst_opcode = INVOKE /\
  decode_invoke a.ia_inst = SOME (name,ops) /\
  eval_operands ops a.ia_state = SOME targs ==>
  ?b. inl_at_activation vs C' b /\ inl_target_call C' a b /\
    b.ia_state = b.ia_entry /\ b.ia_state.vs_params = targs /\
    inl_site_frame_position site
      <|if_fn := fn; if_state := s; if_owner := owner; if_var := I;
        if_alloca_id := I; if_occ := FEMPTY; if_prov := FEMPTY; if_tvar := FEMPTY|> [] b /\
    inl_R lo D (tn with t_var := FEMPTY) sites dyn (inl_site_clone_ids site)
      [<|if_fn := fn; if_state := s; if_owner := owner; if_var := I;
         if_alloca_id := I; if_occ := FEMPTY; if_prov := FEMPTY; if_tvar := FEMPTY|>]
      b.ia_state
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qabbrev_tac `tfn = if fn = site.site_caller then site.site_target else fn` >>
  `lookup_function name C'.ctx_functions = SOME tfn /\
    wf_function tfn /\ fn_entry_label tfn = fn_entry_label fn` by
    (mp_tac (SPEC_ALL inl_site_layout_callee) >> simp[Abbr`tfn`]) >>
  `cs.vs_prev_bb = NONE /\ cs.vs_inst_idx = 0` by
    gvs[setup_callee_def, AllCaseEqs()] >>
  `s = cs /\ ?bb. lookup_block cs.vs_current_bb fn.fn_blocks = SOME bb /\
      phi_prefix_length bb.bb_instructions = 0` by
    (qpat_x_assum `enters_block fn cs s` mp_tac >>
     simp[enters_block_def] >> strip_tac >> drule_all eval_phis_no_prev >> simp[]) >>
  pop_assum strip_assume_tac >>
  `~NULL tfn.fn_blocks` by fs[wf_function_def, fn_has_entry_def, NULL_EQ] >>
  mp_tac (Q.INST [`s` |-> `cs`, `t` |-> `a.ia_state`, `caller` |-> `f`,
       `alloc_id` |-> `I:num -> num`, `child_clone_ids` |-> `inl_site_clone_ids site`,
       `clone_ids` |-> `inl_site_clone_ids site`] (SPEC_ALL inl_retained_invoke_entry)) >>
  impl_tac >- simp[] >> disch_then (qx_choose_then `u` strip_assume_tac) >>
  `u.vs_prev_bb = NONE /\ u.vs_inst_idx = 0 /\ u.vs_params = targs /\
    u.vs_current_bb = cs.vs_current_bb /\
    fn_entry_label fn = SOME cs.vs_current_bb` by
    (qpat_x_assum `setup_callee fn _ _ = SOME cs` mp_tac >>
     qpat_x_assum `setup_callee tfn _ _ = SOME u` mp_tac >>
     Cases_on `fn.fn_blocks` >> Cases_on `tfn.fn_blocks` >>
     simp[setup_callee_def, fn_entry_label_def, entry_block_def, AllCaseEqs()] >>
     fs[fn_entry_label_def, entry_block_def] >> rpt strip_tac >> gvs[]) >>
  `enters_block fn u u` by
    (simp[enters_block_def] >> qexists_tac `u` >> conj_tac
     >- (PURE_ONCE_REWRITE_TAC [scfg_eval_phis_take_prefix] >> simp[eval_phis_def]) >>
     simp[venom_state_component_equality]) >>
  `enters_block tfn u u` by
    (Cases_on `fn = site.site_caller` >- (
       fs[Abbr`tfn`, inl_site_layout_def, LET_THM] >>
       mp_tac (Q.INST [`caller` |-> `site.site_caller`, `callee` |-> `site.site_callee`,
            `fn'` |-> `site.site_target`, `site_id` |-> `id`, `entry` |-> `u`,
            `s` |-> `u`, `lbl` |-> `cs.vs_current_bb`] (SPEC_ALL inl_site_caller_entry)) >>
       gvs[]) >>
     simp[Abbr`tfn`]) >>
  `?j. active_inst tfn j u` by
    (qpat_x_assum `enters_block tfn u u` mp_tac >>
     simp_tac (srw_ss()) [enters_block_def] >> strip_tac >>
     rename1 `lookup_block u.vs_current_bb tfn.fn_blocks = SOME tb` >>
     `MEM tb tfn.fn_blocks /\ tb.bb_label = u.vs_current_bb` by
       metis_tac[lookup_block_MEM, lookup_block_label] >>
     `tb.bb_instructions <> []` by metis_tac[wf_function_def, bb_well_formed_def] >>
     Cases_on `tb.bb_instructions` >> gvs[active_inst_def] >>
     qexists_tac `tb` >> simp[]) >>
  pop_assum strip_assume_tac >>
  `inl_pending_context vs C' tfn u` by
    (fs[inl_at_activation_def] >>
     metis_tac[inl_pending_context_call, wf_function_def]) >>
  `execution_prefix C' tfn u j u` by metis_tac[execution_prefix_entry] >>
  qpat_x_assum `s = cs` SUBST_ALL_TAC >>
  qexists_tac `<|ia_fn := tfn; ia_entry := u; ia_inst := j; ia_state := u|>` >>
  simp[inl_at_activation_def, inl_target_call_def,
       inl_site_frame_position_def, inl_caller_pc_def, inl_R_update_tvar, LET_THM, Abbr`tfn`]
QED

Theorem inl_site_terminal_result:
  inl_at_activation vs C' a /\ wf_function a.ia_fn /\
  a.ia_inst.inst_opcode <> INVOKE /\ step_inst_base a.ia_inst a.ia_state = r' /\
  ((?post. r' = Halt post) \/ (?tag post. r' = Abort tag post)) /\
  dead_result_rel D r r' /\
  (!s. r = Abort Revert_abort s ==>
     ?t. r' = Abort Revert_abort t /\ t.vs_returndata = s.vs_returndata) ==>
  inl_target_result D C' vs r
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `ALL_DISTINCT (fn_labels a.ia_fn) /\
   active_inst a.ia_fn a.ia_inst a.ia_state` by
    metis_tac[wf_function_def, inl_at_activation_def, execution_prefix_active] >>
  drule_all active_inst_block_lookup >> strip_tac >>
  `finite_step C' a.ia_inst a.ia_state r'` by
    (simp[finite_step_iff] >> qexists_tac `0` >> simp[step_inst_non_invoke] >>
     qpat_assum `(∃post. r' = Halt post) \/ _` strip_assume_tac >> simp[]) >>
  `inl_active_result C' a.ia_fn a.ia_state r'` by
    (irule inl_active_result_exit >> simp[] >>
     qpat_assum `(∃post. r' = Halt post) \/ _` strip_assume_tac >> simp[] >>
     irule finite_step_block_exit >> gvs[] >> metis_tac[]) >>
  irule inl_target_result_finish >> metis_tac[]
QED

Theorem inl_available_outputs:
  inl_available f s t /\ sp.vs_labels = tp.vs_labels /\
  FDOM sp.vs_vars SUBSET FDOM s.vs_vars UNION set outs /\
  FDOM t.vs_vars UNION set (MAP f outs) SUBSET FDOM tp.vs_vars ==>
  inl_available f sp tp
Proof
  simp[inl_available_def, lookup_var_def, FLOOKUP_DEF, COND_RAND,
       SUBSET_DEF, MEM_MAP] >>
  metis_tac[]
QED

Theorem inl_site_alloca_headroom:
  inl_R lo D tn sites dyn clone_ids (f::fs) a.ia_state /\
  inl_at_activation vs C' a /\ inlined_frames_fit vs C' /\
  (ctx_has_dalloca C ==> ctx_has_dalloca C') /\
  i.inst_opcode = ALLOCA /\ a.ia_inst.inst_opcode = ALLOCA /\
  alloca_size i = alloca_size a.ia_inst /\
  a.ia_inst.inst_id NOTIN inl_paid_allocas (f::fs) /\
  (!b z. FLOOKUP a.ia_state.vs_allocas a.ia_inst.inst_id = SOME (b,z) ==>
         z = alloca_size a.ia_inst) ==>
  f.if_state.vs_alloca_next + alloca_size i < dimword (:256) /\
  (ctx_has_dalloca C ==>
   f.if_state.vs_alloca_next + alloca_size i <= w2n vs.vs_initial_fmp)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `raw_reachable vs C' a.ia_fn a.ia_inst a.ia_state` by
    metis_tac[inl_at_activation_def, inl_pending_context_reachable] >>
  Cases_on `FLOOKUP a.ia_state.vs_allocas a.ia_inst.inst_id`
  >- (`f.if_state.vs_alloca_next <= a.ia_state.vs_alloca_next` by
         metis_tac[inl_R_alloca_next] >>
      fs[inlined_frames_fit_def] >>
      Cases_on `ctx_has_dalloca C` >> gs[] >> res_tac >> decide_tac) >>
  PairCases_on `x` >>
  `inl_frontier (f::fs) f.if_state a.ia_state` by fs[inl_R_def, LET_THM] >>
  drule_all inl_frontier_cached_alloca >> strip_tac >>
  drule_all inl_raw_alloca_next_bound >> strip_tac >>
  Cases_on `ctx_has_dalloca C` >> gvs[] >> decide_tac
QED

Theorem inl_site_dalloca_headroom:
  inl_R lo D tn sites dyn clone_ids (f::fs) a.ia_state /\
  inl_at_activation vs C' a /\ inlined_dallocas_fit vs C' /\
  i.inst_opcode = DALLOCA /\ a.ia_inst.inst_opcode = DALLOCA /\
  i.inst_operands = [op] /\ a.ia_inst.inst_operands = [top] /\
  eval_operand top a.ia_state = eval_operand op f.if_state ==>
  dalloca_no_wrap i f.if_state /\ dalloca_no_wrap a.ia_inst a.ia_state
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `raw_reachable vs C' a.ia_fn a.ia_inst a.ia_state` by
    metis_tac[inl_at_activation_def, inl_pending_context_reachable] >>
  `dalloca_no_wrap a.ia_inst a.ia_state` by metis_tac[inlined_dallocas_fit_def] >>
  simp[] >> fs[unitTransformDefsTheory.dalloca_no_wrap_def, inl_R_def, LET_THM] >>
  rpt strip_tac >>
  `venomLayout$ceil32 (w2n (sz:bytes32)) + w2n a.ia_state.vs_fmp < dimword (:256)` by
    (qpat_x_assum `a.ia_inst.inst_opcode = DALLOCA ==> _` mp_tac >> simp[]) >>
  decide_tac
QED

Theorem inl_site_effect_outputs:
  inl_site_layout C C' id ist ist' site /\ vs.vs_vars = FEMPTY /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  j.inst_outputs = MAP f.if_var i.inst_outputs ==>
  inl_effect_outputs f fs i j
Proof
  simp_tac (srw_ss()) [inl_site_boundary_def, inl_effect_outputs_def] >>
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  Cases_on `fs` >- fs[inl_site_frame_position_def, INJ_I] >>
  rename1 `inl_site_frame_position site f (g::gs) a` >>
  `gs = [] /\ f.if_var = STRCAT site.site_prefix` by fs[inl_site_frame_position_def] >>
  gvs[] >>
  `inl_vars_owned g.if_fn g.if_state` by
    (drule occ_frame_reachable_projection >> strip_tac >>
     drule inl_reachable_vars_owned >> simp[] >>
     fs[inl_saved_frame_def] >> metis_tac[]) >>
  conj_tac >- simp[INJ_DEF, STRCAT_11] >>
  simp_tac (srw_ss()) [] >>
  metis_tac[inl_site_clone_namespace]
QED


Theorem inl_site_boundary_next:
  inl_site_layout C C' id ist ist' site /\ wf_function fn /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  (fs = [] /\ fn = site.site_caller ==>
    ~(s.vs_current_bb = site.site_block.bb_label /\ s.vs_inst_idx = site.site_index)) /\
  active_inst fn i s /\ active_inst fn next (sp with vs_inst_idx := SUC s.vs_inst_idx) /\
  i.inst_opcode <> INVOKE /\ i.inst_opcode <> PHI /\ next.inst_opcode <> PHI /\
  ~is_terminator i.inst_opcode /\ ~is_terminator a.ia_inst.inst_opcode /\
  a.ia_inst.inst_opcode <> PHI /\ inst_wf i /\ inst_wf a.ia_inst /\
  a.ia_inst.inst_outputs = MAP f.if_var i.inst_outputs /\
  step_inst fuel C i s = OK sp /\
  step_inst tfuel C' a.ia_inst a.ia_state = OK tp /\
  tn' = step_taint i s sp tn /\ G' = step_prov PG G i sp /\
  H' = occurrence_step owner HP H i sp /\ B' = occurrence_sites_step owner B i sp /\
  f' = f with <|if_state := sp; if_tvar := tn'.t_var; if_prov := G'; if_occ := H'|> /\
  inl_R lo D tn' sites' dyn' (inl_site_clone_ids site) (f'::fs) tp /\
  sites SUBMAP sites' /\ dyn SUBMAP dyn' /\
  ld_joint_erasure sites' B' /\
  ld_joint_geometry sites' (FEMPTY : (num # num) |-> (num # num)) lo
    (owner::MAP (\u. u.of_owner) U) /\
  (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites'
    (FEMPTY : (num # num) |-> (num # num))) /\
  inl_dynamic_geometry (dyn_floor C vs) dyn' sp tp ==>
  ?b. inl_site_boundary vs C C' lo D site
        (JointConfig stk PG G' tn' fn next (sp with vs_inst_idx := SUC s.vs_inst_idx) oms' om' hs' h')
        n owner U B' HP H' (f' with if_state := sp with vs_inst_idx := SUC s.vs_inst_idx) fs
        b suspended sites' dyn'
Proof
  simp_tac (srw_ss()) [inl_site_boundary_def] >>
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `sp.vs_inst_idx = s.vs_inst_idx /\ tp.vs_inst_idx = a.ia_state.vs_inst_idx` by
    metis_tac[step_preserves_control_flow] >>
  `sp.vs_params = s.vs_params /\ tp.vs_params = a.ia_state.vs_params` by
    metis_tac[step_preserves_params] >>
  `FDOM sp.vs_vars = FDOM s.vs_vars UNION set i.inst_outputs /\
    FDOM tp.vs_vars = FDOM a.ia_state.vs_vars UNION set (MAP f.if_var i.inst_outputs)` by
    metis_tac[step_inst_fdom] >>
  `sp.vs_labels = tp.vs_labels` by
    (qpat_assum `inl_R _ _ _ _ _ _ (f'::fs) tp`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_R_def, LET_THM]) >>
     qpat_x_assum `f' = _` SUBST_ALL_TAC >> fs[]) >>
  `inl_available f.if_var sp tp /\
   EVERY (\p. inl_available p.if_var p.if_state tp) fs` by
    (conj_tac
     >- (irule inl_available_outputs >> simp[] >>
         qexistsl_tac [`i.inst_outputs`, `s`, `a.ia_state`] >> simp[] >> metis_tac[]) >>
     simp_tac (srw_ss()) [EVERY_MEM] >> rpt strip_tac >>
     `inl_available p.if_var p.if_state a.ia_state` by fs[EVERY_MEM] >>
     `p.if_state.vs_labels = tp.vs_labels` by
       metis_tac[inl_available_def, step_inst_preserves_labels_always] >>
     irule inl_available_outputs >> simp[] >>
     qexistsl_tac [`[]`, `p.if_state`, `a.ia_state`] >> simp[]) >>
  mp_tac (Q.INST [`inst` |-> `i`] (SPEC_ALL inl_site_layout_next)) >>
  impl_tac >- simp[] >> strip_tac >>
  `occ_frame_reachable vs C stk PG G' tn' fn next
    (sp with vs_inst_idx := SUC s.vs_inst_idx) n owner U B' HP H'` by
    metis_tac[occ_frame_reachable_next] >>
  `inl_R lo D tn' sites' dyn' (inl_site_clone_ids site)
     ((f' with if_state := sp with vs_inst_idx := SUC s.vs_inst_idx)::fs) b.ia_state` by
    (drule inl_R_next_inst >> simp[next_inst_def, ADD1]) >>
  `inl_site_frame_position site
     (f' with if_state := sp with vs_inst_idx := SUC s.vs_inst_idx) fs b` by
    (qpat_x_assum `f' = _` SUBST_ALL_TAC >>
     qpat_x_assum `inl_site_frame_position site (f with if_state := _) fs b` mp_tac >>
     Cases_on `fs` >> simp[inl_site_frame_position_def]) >>
  qexists_tac `b` >>
  MAP_EVERY (fn pat => qpat_x_assum pat SUBST_ALL_TAC)
    [`f' = _`, `B' = _`, `H' = _`, `G' = _`, `tn' = _`] >>
  `inl_dynamic_geometry (dyn_floor C vs) dyn'
      (sp with vs_inst_idx := SUC s.vs_inst_idx) b.ia_state` by
    (qpat_assum `b.ia_state = _` SUBST1_TAC >>
     qpat_assum `inl_dynamic_geometry _ dyn' sp tp` mp_tac >>
     REWRITE_TAC[inl_dynamic_geometry_def, venom_state_accfupds]) >>
  fs[inl_available_def, lookup_var_def] >>
  Cases_on `fs` >> fs[]
  >- (conj_tac >- (drule_all inl_param_values_extend >> simp[]) >>
      irule inl_saved_activations_step >> qexistsl_tac [`a`, `dyn`, `sites`] >> simp[]) >>
  Cases_on `t` >> fs[] >>
  rpt (goal_assum drule) >> conj_tac
  >- (drule_all inl_param_values_extend >> simp[]) >>
  irule inl_saved_activations_step >> qexistsl_tac [`a`, `dyn`, `sites`] >> simp[]
QED

Triviality inl_mapped_inst_wf:
  inst_wf i /\ j.inst_opcode = i.inst_opcode /\
  inl_operands_mapped ren i j /\ j.inst_outputs = MAP ren i.inst_outputs /\
  ~MEM i.inst_opcode [DRET; JMP; JNZ; DJMP; PHI] ==>
  inst_wf j
Proof
  simp_tac (srw_ss()) [inl_operands_mapped_def] >>
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_x_assum `j.inst_opcode = _` (fn th => PURE_REWRITE_TAC [inst_wf_def, th]) >>
  qpat_x_assum `inst_wf i` (mp_tac o PURE_REWRITE_RULE [inst_wf_def]) >>
  Cases_on `i.inst_opcode` >>
  fs[MEM, LENGTH_MAP, inl_map_operand_def] >>
  rpt strip_tac >> fs[inl_map_operand_def]
QED

Theorem inl_site_boundary_effect:
  inl_site_layout C C' id ist ist' site /\ wf_function fn /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  ~MEM i.inst_opcode [INVOKE; PHI; ALLOCA; DALLOCA; SETFMP; DRET; JMP; JNZ; DJMP] /\
  ~is_terminator i.inst_opcode /\ inst_wf i /\ next.inst_opcode <> PHI /\
  active_inst fn i s /\ active_inst fn next (sp with vs_inst_idx := SUC s.vs_inst_idx) /\
  a.ia_inst.inst_opcode = i.inst_opcode /\ inl_operands_mapped f.if_var i a.ia_inst /\
  a.ia_inst.inst_outputs = MAP f.if_var i.inst_outputs /\
  step_inst_base i s = OK sp /\
  inl_effect_result lo D tn sites dyn (inl_site_clone_ids site) f fs HP PG i (OK sp)
    (step_inst_base a.ia_inst a.ia_state) ==>
  ?b. inl_site_boundary vs C C' lo D site
        (JointConfig stk PG (step_prov PG G i sp) (step_taint i s sp tn) fn
          next (sp with vs_inst_idx := SUC s.vs_inst_idx) oms' om' hs' h')
        n owner U B HP (occurrence_step owner HP H i sp)
        (f with <|if_state := sp with vs_inst_idx := SUC s.vs_inst_idx;
          if_tvar := (step_taint i s sp tn).t_var;
          if_prov := step_prov PG G i sp; if_occ := occurrence_step owner HP H i sp|>)
        fs b suspended sites dyn
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
  qpat_x_assum `inl_effect_result _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  simp_tac (srw_ss()) [inl_effect_result_def, LET_THM] >> strip_tac >>
  `sp.vs_fmp = s.vs_fmp /\ t.vs_fmp = a.ia_state.vs_fmp` by
    (conj_tac >> irule taintAgreeTheory.step_inst_base_OK_fmp_frame >>
     asm_simp_tac (srw_ss()) [] >> fs[MEM] >> metis_tac[]) >>
  `inl_dynamic_geometry (dyn_floor C vs) dyn sp t` by
    (qpat_x_assum `inl_dynamic_geometry _ dyn s _` mp_tac >>
     ASM_REWRITE_TAC[inl_dynamic_geometry_def]) >>
  `inst_wf a.ia_inst` by (irule inl_mapped_inst_wf >> qexistsl_tac [`i`, `f.if_var`] >> fs[MEM]) >>
  `fs = [] /\ fn = site.site_caller ==>
    ~(s.vs_current_bb = site.site_block.bb_label /\ s.vs_inst_idx = site.site_index)` by
    (strip_tac >> CCONTR_TAC >> fs[MEM] >>
     qpat_assum `inl_site_layout _ _ _ _ _ _`
       (mp_tac o BETA_RULE o PURE_REWRITE_RULE [inl_site_layout_def, LET_THM]) >>
     strip_tac >>
     `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
     mp_tac (Q.INST [`inst` |-> `i`] (SPEC_ALL active_inst_block_lookup)) >>
     impl_tac >- simp[] >> strip_tac >>
     `bb = site.site_block` by
       (qpat_x_assum `lookup_block s.vs_current_bb _ = SOME bb` mp_tac >> simp[]) >>
     gvs[MEM]) >>
  mp_tac (Q.INST [`fuel` |-> `0`, `tfuel` |-> `0`,
      `tp` |-> `t`, `sites'` |-> `sites`, `dyn'` |-> `dyn`,
      `tn'` |-> `step_taint i s sp tn`, `G'` |-> `step_prov PG G i sp`,
      `H'` |-> `occurrence_step owner HP H i sp`, `B'` |-> `B`,
      `f'` |-> `f with <|if_state := sp; if_tvar := (step_taint i s sp tn).t_var;
        if_prov := step_prov PG G i sp; if_occ := occurrence_step owner HP H i sp|>`]
      (SPEC_ALL inl_site_boundary_next)) >>
  impl_tac
  >- (fs[MEM, occurrence_sites_step_def, step_inst_non_invoke] >>
      qpat_x_assum `inl_R _ _ (step_taint _ _ _ _) _ _ _ _ _` mp_tac >>
      ASM_REWRITE_TAC []) >>
  simp[]
QED

Triviality inl_active_operand_value:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  active_inst f.if_fn i f.if_state /\ opaque_use_ok f.if_fn /\
  ~MEM i.inst_opcode [ASSIGN; PHI; RET; RETFMP; DRET] /\
  MEM op i.inst_operands /\ eval_operand op f.if_state = SOME x ==>
  ?y. eval_operand (inl_map_operand f.if_var op) t = SOME y /\
      inl_value_agree sites dyn (op_prov f.if_occ op) (op_prov f.if_prov op)
        (op_taint tn op) x y
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `!v. op = Var v ==> ~retpc_var f.if_fn v` by
    (gen_tac >> disch_tac >> irule ld_active_operand_non_retpc >> simp[] >>
     qexistsl_tac [`i`, `f.if_state`] >> fs[retpc_use_ok_def, MEM]) >>
  `inl_vars_agree sites dyn f t /\ f.if_state.vs_labels = t.vs_labels` by
    fs[inl_R_def, LET_THM] >>
  mp_tac (SPEC_ALL inl_eval_operand) >> impl_tac >- simp[] >>
  `(tn with t_var := f.if_tvar) = tn` by simp[taint_component_equality] >>
  simp[inl_map_operand_case]
QED


Triviality inl_active_clean_operands:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  active_inst f.if_fn i f.if_state /\ opaque_use_ok f.if_fn /\
  ~MEM i.inst_opcode [ASSIGN; PHI; RET; RETFMP; DRET] /\
  EVERY (\op. op_prov f.if_occ op = NONE /\ op_prov f.if_prov op = NONE /\
              op_taint tn op = {}) i.inst_operands /\
  inl_operands_mapped f.if_var i j ==>
  LIST_REL (\op op'. !x. eval_operand op f.if_state = SOME x ==> eval_operand op' t = SOME x)
    i.inst_operands j.inst_operands
Proof
  simp[inl_operands_mapped_def, listTheory.LIST_REL_EL_EQN, EL_MAP, EVERY_MEM] >>
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  `MEM (EL n i.inst_operands) i.inst_operands` by simp[EL_MEM] >>
  mp_tac (Q.INST [`op` |-> `EL n i.inst_operands`] (SPEC_ALL inl_active_operand_value)) >>
  impl_tac >- simp[] >>
  first_x_assum (qspec_then `EL n i.inst_operands` mp_tac) >> simp[] >>
  strip_tac >>
  simp[inl_value_agree_def] >>
  metis_tac[frameRelocationGuardedValuesTheory.word_agree_except_empty]
QED


Triviality inl_clean_arithmetic_inputs:
  occ_frame_reachable vs C stk PG G tn fn i s n owner U B HP H /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  taint_ok fn tn i s /\ active_inst fn i s /\
  clean_value_shape i /\ ~MEM i.inst_opcode [ADD; SUB; MUL; EQ; LT; GT] ==>
  EVERY (\op. op_prov H op = NONE /\ op_prov G op = NONE /\ op_taint tn op = {})
    i.inst_operands
Proof
  simp_tac (srw_ss()) [EVERY_MEM] >>
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  gen_tac >> strip_tac >>
  `op_prov G op = NONE /\ op_prov H op = NONE` by
    (mp_tac (Q.INST [`a` |-> `owner`, `inst` |-> `i`] (SPEC_ALL inl_scalar_operand_provenance)) >>
     impl_tac
     >- (fs[clean_value_shape_def, scalar_binary_opcode_def, MEM,
            pointerConfinedDefsTheory.is_pointer_preserving_op_def,
            memLocDefsTheory.mem_read_ops_def, memLocDefsTheory.mem_write_ops_def] >>
         qexists_tac `P` >> fs[EVERY_MEM]) >>
     simp[]) >>
  qpat_assum `taint_ok fn tn i s`
    (qspec_then `op` mp_tac o CONJUNCT1 o PURE_REWRITE_RULE [taint_ok_def]) >>
  fs[clean_value_shape_def, scalar_binary_opcode_def, MEM]
QED

Theorem inl_site_clean_value:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  taint_ok fn tn i s /\ active_inst fn i s /\ opaque_use_ok fn /\
  clean_value_shape i /\ ~MEM i.inst_opcode [ADD; SUB; MUL; EQ; LT; GT] /\
  i.inst_outputs = [v] /\ a.ia_inst.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i a.ia_inst /\ inl_effect_outputs f fs i a.ia_inst /\
  step_inst_base i s = OK sp ==>
  inl_effect_result lo D tn sites dyn (inl_site_clone_ids site) f fs HP PG i (OK sp)
    (step_inst_base a.ia_inst a.ia_state)
Proof
  simp_tac (srw_ss()) [inl_effect_result_def, LET_THM] >>
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
  drule_all (SIMP_RULE (srw_ss()) [MEM] inl_clean_arithmetic_inputs) >> strip_tac >>
  `LIST_REL (\op op'. !x. eval_operand op f.if_state = SOME x ==> eval_operand op' a.ia_state = SOME x)
       i.inst_operands a.ia_inst.inst_operands` by
    (mp_tac (Q.INST [`clone_ids` |-> `inl_site_clone_ids site`, `rest` |-> `fs`,
         `t` |-> `a.ia_state`, `j` |-> `a.ia_inst`] (SPEC_ALL inl_active_clean_operands)) >>
     impl_tac >- fs[clean_value_shape_def, scalar_binary_opcode_def, MEM] >>
     simp[]) >>
  mp_tac (Q.INST [`clone_ids` |-> `inl_site_clone_ids site`, `rest` |-> `fs`,
      `t` |-> `a.ia_state`, `target` |-> `a.ia_inst`,
      `inst` |-> `i`, `s'` |-> `sp`] (SPEC_ALL inl_clean_value_step)) >>
  simp_tac (srw_ss()) [LET_THM] >>
  impl_tac
  >- (fs[inl_effect_outputs_def] >>
      qpat_x_assum `EVERY _ i.inst_operands` mp_tac >> ASM_REWRITE_TAC []) >>
  simp[]
QED

Triviality inl_site_read0:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  is_read0_opcode i.inst_opcode /\ i.inst_opcode <> MEMTOP /\
  j.inst_opcode = i.inst_opcode /\ i.inst_operands = [] /\
  inl_operands_mapped f.if_var i j /\ i.inst_outputs = [v] /\
  inl_effect_outputs f rest i j /\ step_inst_base i f.if_state = OK sp ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i (OK sp)
    (step_inst_base j t)
Proof
  simp[inl_operands_mapped_def, inl_effect_outputs_def, inl_effect_result_def, LET_THM] >>
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  Cases_on `i.inst_opcode = GAS`
  >- (mp_tac (Q.INST [`s'` |-> `sp`] (SPEC_ALL inl_gas_step)) >> simp[LET_THM]) >>
  mp_tac (Q.INST [`s'` |-> `sp`] (SPEC_ALL inl_read0_step)) >> simp[LET_THM]
QED

Triviality inl_site_assign:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  active_inst f.if_fn i f.if_state /\ inst_wf i /\
  i.inst_opcode = ASSIGN /\ j.inst_opcode = ASSIGN /\
  inl_available f.if_var f.if_state t /\
  inl_operands_mapped f.if_var i j /\ inl_effect_outputs f rest i j /\
  step_inst_base i f.if_state = OK sp ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i (OK sp)
    (step_inst_base j t)
Proof
  simp_tac (srw_ss()) [inl_effect_outputs_def, inl_operands_mapped_def, inl_effect_result_def, LET_THM] >>
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `MEM i (fn_insts f.if_fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `?op v x. i.inst_operands = [op] /\ i.inst_outputs = [v] /\
             eval_operand op f.if_state = SOME x` by
    (fs[inst_wf_def, LENGTH_EQ_NUM_compute] >>
     qpat_x_assum `step_inst_base i _ = _` mp_tac >>
     simp[step_inst_base_opcode_eqs, AllCaseEqs()] >> metis_tac[]) >>
  `!u w. lookup_var u f.if_state = SOME w /\ retpc_var f.if_fn u ==>
         ?y. lookup_var (f.if_var u) t = SOME y` by
    (fs[inl_available_def, optionTheory.IS_SOME_EXISTS] >> metis_tac[]) >>
  mp_tac (Q.INST [`a` |-> `op`] (SPEC_ALL inl_assign_step)) >>
  simp[LET_THM, inl_map_operand_case]
QED

Triviality inl_site_read1:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  active_inst f.if_fn i f.if_state /\ opaque_use_ok f.if_fn /\
  MEM i.inst_opcode [DLOAD;BLOCKHASH;BLOBHASH;BALANCE;EXTCODESIZE;EXTCODEHASH;CALLDATALOAD] /\
  j.inst_opcode = i.inst_opcode /\ i.inst_operands = [op] /\
  i.inst_outputs = [v] /\ inl_operands_mapped f.if_var i j /\
  inl_effect_outputs f rest i j /\
  op_prov f.if_occ op = NONE /\ op_prov f.if_prov op = NONE /\ op_taint tn op = {} /\
  step_inst_base i f.if_state = OK sp ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i (OK sp)
    (step_inst_base j t)
Proof
  simp_tac (srw_ss()) [inl_effect_result_def, LET_THM] >>
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `?x. eval_operand op f.if_state = SOME x` by
    (qpat_x_assum `step_inst_base i _ = _` mp_tac >>
     fs[MEM, step_inst_base_opcode_eqs, exec_read1_def, AllCaseEqs()] >> metis_tac[]) >>
  `LIST_REL (\a b. !x. eval_operand a f.if_state = SOME x ==> eval_operand b t = SOME x)
       i.inst_operands j.inst_operands` by
    (mp_tac (SPEC_ALL inl_active_clean_operands) >> impl_tac >- fs[MEM] >> simp[]) >>
  mp_tac (Q.INST [`a` |-> `op`, `b` |-> `inl_map_operand f.if_var op`,
      `s'` |-> `sp`] (SPEC_ALL inl_read1_step)) >>
  qpat_x_assum `LIST_REL _ _ _` mp_tac >>
  simp[inl_operands_mapped_def] >>
  fs[inl_effect_outputs_def, inl_operands_mapped_def, LET_THM]
QED


Triviality inl_reachable_ctx_names:
  MEM name (ctx_fn_names (reachable_ctx C)) ==>
  MEM name (ctx_fn_names C) /\ fcg_is_reachable (fcg_analyze C) name
Proof
  simp[ctx_fn_names_def, reachable_ctx_def, MEM_MAP, MEM_FILTER] >>
  metis_tac[]
QED

Triviality inl_site_raw_reachable_member:
  inliner_shape_ok C /\ raw_reachable vs C fn i s ==>
  MEM fn (reachable_ctx C).ctx_functions
Proof
  simp_tac (srw_ss()) [inliner_shape_ok_def, LET_THM] >> strip_tac >>
  `ctx_wf C` by
    (fs[o1_ctx_shape_def, ctx_wf_def, ctx_distinct_fn_names_def, ctx_has_entry_def,
        ctx_fn_names_def, reachable_ctx_def, MEM_MAP, MEM_FILTER] >>
     metis_tac[]) >>
  `ctx_agree (fcg_is_reachable (fcg_analyze C)) C C` by
    (rw[ctx_agree_def, fn_calls_within_def, inst_calls_within_def, EVERY_MEM] >>
     `MEM fn' (reachable_ctx C).ctx_functions` by
       (simp[reachable_ctx_def, MEM_FILTER] >>
        metis_tac[lookup_function_MEM, lookup_function_selected_name]) >>
     `fn_invoke_ok (ctx_fn_names (reachable_ctx C)) fn'` by
       (fs[o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM] >> metis_tac[]) >>
     qpat_x_assum `fn_invoke_ok _ _` (mp_tac o REWRITE_RULE [fn_invoke_ok_def]) >>
     disch_then (qspec_then `e` mp_tac) >> simp[] >>
     strip_tac >> gvs[decode_invoke_def] >>
     drule inl_reachable_ctx_names >> simp[]) >>
  qspecl_then [`fcg_is_reachable (fcg_analyze C)`, `C`, `C`, `vs`]
    mp_tac raw_reachable_ctx_agree >>
  impl_tac >- simp[fcg_analyze_entry_reachable] >>
  disch_then (qspecl_then [`fn`, `i`, `s`] mp_tac) >> simp[] >>
  strip_tac >>
  simp[reachable_ctx_def, MEM_FILTER] >> metis_tac[lookup_function_MEM]
QED

Theorem inl_site_reachable_source:
  inliner_shape_ok C /\ occ_frame_reachable vs C stk PG G tn fn i s n owner U B HP H ==>
  raw_reachable vs C fn i s /\ active_inst fn i s /\
  lookup_function fn.fn_name C.ctx_functions = SOME fn /\
  MEM fn (reachable_ctx C).ctx_functions /\ o1_fn_shape (reachable_ctx C) fn
Proof
  strip_tac >>
  `EVERY wf_function C.ctx_functions` by fs[inliner_shape_ok_def, LET_THM] >>
  `raw_reachable vs C fn i s` by
    metis_tac[occ_frame_reachable_projection, frameRawProjectionTheory.frame_reachable_raw] >>
  `MEM fn (reachable_ctx C).ctx_functions` by metis_tac[inl_site_raw_reachable_member] >>
  fs[inliner_shape_ok_def, LET_THM, o1_ctx_shape_def, EVERY_MEM] >>
  metis_tac[contextRawReachableTheory.raw_reachable_active, raw_reachable_lookup]
QED


Triviality inl_active_ordinary_shape:
  o1_fn_shape C fn /\ active_inst fn i s ==>
  inst_wf i /\ inst_shape_ok i /\ opaque_use_ok fn /\ wf_function fn
Proof
  simp[o1_fn_shape_def, fn_shape_ok_def, EVERY_MEM] >> strip_tac >>
  `MEM i (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
  conj_tac >- (fs[fn_inst_wf_def, active_inst_def] >> metis_tac[MEM_EL]) >>
  simp[]
QED

Triviality inl_read1_inputs:
  occ_frame_reachable vs C stk PG G tn fn i s n owner U B HP H /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  taint_ok fn tn i s /\ active_inst fn i s /\ i.inst_operands = [op] /\
  MEM i.inst_opcode [DLOAD;BLOCKHASH;BLOBHASH;BALANCE;EXTCODESIZE;EXTCODEHASH;CALLDATALOAD] ==>
  op_prov H op = NONE /\ op_prov G op = NONE /\ op_taint tn op = {}
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `op_prov G op = NONE /\ op_prov H op = NONE` by
    (mp_tac (Q.INST [`a` |-> `owner`, `inst` |-> `i`] (SPEC_ALL inl_scalar_operand_provenance)) >>
     impl_tac
     >- (fs[MEM, pointerConfinedDefsTheory.is_pointer_preserving_op_def,
            memLocDefsTheory.mem_read_ops_def, memLocDefsTheory.mem_write_ops_def] >>
         qexists_tac `P` >> simp[]) >>
     simp[]) >>
  qpat_assum `taint_ok fn tn i s`
    (qspec_then `op` mp_tac o CONJUNCT1 o PURE_REWRITE_RULE [taint_ok_def]) >>
  fs[MEM]
QED

Triviality inl_site_active_value_inst:
  inliner_shape_ok C /\ inl_site_layout C C' id ist ist' site /\
  inl_site_frame_position site f fs a /\ inl_at_activation vs C' a /\
  wf_function f.if_fn /\ active_inst f.if_fn i f.if_state /\
  ~MEM i.inst_opcode [JMP; JNZ; PHI; INVOKE; RET; RETFMP] /\
  ~is_param_opcode i.inst_opcode ==>
  a.ia_inst.inst_opcode = i.inst_opcode /\ inl_operands_mapped f.if_var i a.ia_inst /\
  a.ia_inst.inst_outputs = MAP f.if_var i.inst_outputs /\
  (i.inst_opcode = ALLOCA ==> a.ia_inst.inst_id = f.if_alloca_id i.inst_id)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `?j. active_inst a.ia_fn j a.ia_state /\ j.inst_opcode = i.inst_opcode /\
       inl_operands_mapped f.if_var i j /\ j.inst_outputs = MAP f.if_var i.inst_outputs /\
       (i.inst_opcode = ALLOCA ==> j.inst_id = f.if_alloca_id i.inst_id)` by
    (mp_tac (Q.INST [`inst` |-> `i`] (SPEC_ALL inl_site_layout_value_inst)) >>
     impl_tac >- simp[] >> disch_then strip_assume_tac >>
     qexists_tac `j` >> simp[]) >>
  `j = a.ia_inst` by
    (qpat_assum `inl_at_activation _ _ _`
       (strip_assume_tac o REWRITE_RULE [inl_at_activation_def]) >>
     `wf_function a.ia_fn` by metis_tac[inl_site_position_wf] >>
     `ALL_DISTINCT (fn_labels a.ia_fn) /\
      active_inst a.ia_fn a.ia_inst a.ia_state` by
       metis_tac[wf_function_def, execution_prefix_active] >>
     mp_tac (Q.INST [`fn` |-> `a.ia_fn`, `inst` |-> `j`, `s` |-> `a.ia_state`]
       (SPEC_ALL active_inst_block_lookup)) >> simp[] >> strip_tac >>
     mp_tac (Q.INST [`fn` |-> `a.ia_fn`, `inst` |-> `a.ia_inst`, `s` |-> `a.ia_state`]
       (SPEC_ALL active_inst_block_lookup)) >> simp[] >> strip_tac >> gvs[]) >>
  gvs[]
QED

Theorem inl_site_scalar_effect:
  inliner_shape_ok C /\ inl_site_layout C C' id ist ist' site /\ vs.vs_vars = FEMPTY /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  taint_ok fn tn i s /\ step_inst_base i s = OK sp /\
  (i.inst_opcode = ASSIGN \/ is_read0_opcode i.inst_opcode \/
   MEM i.inst_opcode [DLOAD;BLOCKHASH;BLOBHASH;BALANCE;EXTCODESIZE;EXTCODEHASH;CALLDATALOAD] \/
   clean_value_shape i /\ ~MEM i.inst_opcode [ADD;SUB;MUL;EQ;LT;GT]) ==>
  a.ia_inst.inst_opcode = i.inst_opcode /\ inl_operands_mapped f.if_var i a.ia_inst /\
  a.ia_inst.inst_outputs = MAP f.if_var i.inst_outputs /\
  inl_effect_result lo D tn sites dyn (inl_site_clone_ids site) f fs HP PG i (OK sp)
    (step_inst_base a.ia_inst a.ia_state)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
  drule_all inl_site_reachable_source >> strip_tac >>
  drule_all inl_active_ordinary_shape >> strip_tac >>
  `i.inst_opcode <> MEMTOP` by
    (qpat_x_assum `?P. EVERY (fn_ptr_ok P) C.ctx_functions` strip_assume_tac >>
     `MEM fn C.ctx_functions /\ MEM i (fn_insts fn)` by
       metis_tac[lookup_function_MEM, active_inst_mem_fn_insts] >>
     fs[EVERY_MEM, fn_ptr_ok_def] >> metis_tac[]) >>
  `a.ia_inst.inst_opcode = i.inst_opcode /\ inl_operands_mapped f.if_var i a.ia_inst /\
   a.ia_inst.inst_outputs = MAP f.if_var i.inst_outputs` by
    (mp_tac (SPEC_ALL inl_site_active_value_inst) >> impl_tac
     >- fs[is_read0_opcode_def, clean_value_shape_def, scalar_binary_opcode_def, MEM,
           is_param_opcode_def] >>
     simp[]) >>
  `inl_effect_outputs f fs i a.ia_inst` by metis_tac[inl_site_effect_outputs] >>
  asm_rewrite_tac[] >>
  qpat_x_assum `_ \/ is_read0_opcode _ \/ _` strip_assume_tac
  >- (mp_tac (Q.INST [`t` |-> `a.ia_state`, `j` |-> `a.ia_inst`,
         `rest` |-> `fs`, `clone_ids` |-> `inl_site_clone_ids site`] (SPEC_ALL inl_site_assign)) >>
     fs[]) >>
  `?v. i.inst_outputs = [v]` by
    (fs[is_read0_opcode_def, clean_value_shape_def, scalar_binary_opcode_def, MEM] >>
     qpat_x_assum `inst_wf i` mp_tac >> simp[inst_wf_def, LENGTH_EQ_NUM_compute])
  >- (mp_tac (Q.INST [`t` |-> `a.ia_state`, `j` |-> `a.ia_inst`,
         `rest` |-> `fs`, `clone_ids` |-> `inl_site_clone_ids site`] (SPEC_ALL inl_site_read0)) >>
     fs[inst_shape_ok_def])
  >- (`?op. i.inst_operands = [op]` by (fs[MEM] >> fs[inst_wf_def, LENGTH_EQ_NUM_compute]) >>
     drule_all inl_read1_inputs >> strip_tac >>
     mp_tac (Q.INST [`t` |-> `a.ia_state`, `j` |-> `a.ia_inst`,
         `rest` |-> `fs`, `clone_ids` |-> `inl_site_clone_ids site`] (SPEC_ALL inl_site_read1)) >>
     fs[]) >>
  mp_tac (SPEC_ALL inl_site_clean_value) >> simp[]
QED

Triviality inl_successor_nonphi:
  wf_function fn /\ active_inst fn inst s /\
  inst.inst_opcode <> PHI /\
  active_inst fn next (sp with vs_inst_idx := SUC s.vs_inst_idx) /\
  sp.vs_current_bb = s.vs_current_bb ==>
  next.inst_opcode <> PHI
Proof
  simp[wf_function_def] >> disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  mp_tac (Q.INST [`inst` |-> `next`,
    `s` |-> `sp with vs_inst_idx := SUC s.vs_inst_idx`] (SPEC_ALL active_inst_block_lookup)) >>
  impl_tac >- simp[] >> simp[] >> strip_tac >>
  mp_tac (SPEC_ALL active_inst_block_lookup) >> impl_tac >- simp[] >> strip_tac >>
  `bb_well_formed bb` by metis_tac[lookup_block_MEM] >>
  gvs[get_instruction_def, AllCaseEqs(), bb_well_formed_def] >>
  rpt strip_tac >>
  qpat_x_assum `!i j. i < j /\ _ ==> _`
    (qspecl_then [`s.vs_inst_idx`, `SUC s.vs_inst_idx`] mp_tac) >> simp[]
QED

Theorem inl_site_effect_next:
  inliner_shape_ok C /\ inl_site_layout C C' id ist ist' site /\ vs.vs_vars = FEMPTY /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  ~inl_cut_tail fn s /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginOrdinary fuel sp)) q /\
  ~MEM i.inst_opcode [INVOKE; PHI; ALLOCA; DALLOCA; SETFMP; DRET; JMP; JNZ; DJMP] /\
  (i.inst_opcode <> RETURNDATACOPY \/ ~rfp_cut_safe_at fn s) /\
  (step_inst_base i s = OK sp ==>
   a.ia_inst.inst_opcode = i.inst_opcode /\ inl_operands_mapped f.if_var i a.ia_inst /\
   a.ia_inst.inst_outputs = MAP f.if_var i.inst_outputs /\
   inl_effect_result lo D tn sites dyn (inl_site_clone_ids site) f fs HP PG i (OK sp)
      (step_inst_base a.ia_inst a.ia_state)) ==>
  ?b. inl_site_boundary vs C C' lo D site q n owner U B HP (occurrence_step owner HP H i sp)
       (f with <|if_state := sp with vs_inst_idx := SUC s.vs_inst_idx;
         if_tvar := (step_taint i s sp tn).t_var;
         if_prov := step_prov PG G i sp; if_occ := occurrence_step owner HP H i sp|>)
       fs b suspended sites dyn /\
      ~inl_cut_tail fn (sp with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  PURE_REWRITE_TAC [joint_transition_ordinary] >>
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_x_assum `?inst'. active_inst fn inst' _ /\ _` strip_assume_tac >>
  rename1 `active_inst fn next (sp with vs_inst_idx := SUC s.vs_inst_idx)` >>
  `sp.vs_current_bb = s.vs_current_bb` by metis_tac[step_preserves_control_flow] >>
  `step_inst_base i s = OK sp` by metis_tac[step_inst_non_invoke] >>
  qpat_x_assum `step_inst_base i s = OK sp ==> _`
    (fn th => drule th >> strip_tac) >>
  `wf_function fn /\ inst_wf i` by
    (qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
     drule_all inl_site_reachable_source >> strip_tac >>
     mp_tac (Q.INST [`C` |-> `reachable_ctx C`] (SPEC_ALL inl_active_ordinary_shape)) >> simp[]) >>
  `i.inst_opcode <> PHI` by metis_tac[step_inst_ok_imp_not_phi] >>
  `next.inst_opcode <> PHI` by (drule_all inl_successor_nonphi >> simp[]) >>
  `~inl_cut_tail fn (sp with vs_inst_idx := SUC s.vs_inst_idx)` by
    (CCONTR_TAC >> pop_assum (assume_tac o REWRITE_RULE []) >>
     mp_tac (Q.INST [`t` |-> `sp with vs_inst_idx := SUC s.vs_inst_idx`]
       (SPEC_ALL inl_cut_tail_next)) >>
     impl_tac >- asm_simp_tac (srw_ss()) [] >>
     disch_then strip_assume_tac >>
     `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
     `get_instruction bb s.vs_inst_idx = SOME i` by
       (mp_tac (Q.INST [`inst` |-> `i`] (SPEC_ALL active_inst_block_lookup)) >> simp[]) >>
     gvs[revert_forward_pair_def]) >>
  qpat_x_assum `q = _` SUBST_ALL_TAC >>
  asm_rewrite_tac[] >>
  irule inl_site_boundary_effect >> asm_rewrite_tac[] >> conj_tac
  >- (qexistsl_tac [`id`, `ist`, `ist'`] >> asm_rewrite_tac[]) >>
  qexistsl_tac [`a`, `h`, `hs`, `om`, `oms`] >> asm_rewrite_tac[]
QED

Theorem inl_site_scalar_next:
  inliner_shape_ok C /\ inl_site_layout C C' id ist ist' site /\ vs.vs_vars = FEMPTY /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  taint_ok fn tn i s /\ ~inl_cut_tail fn s /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginOrdinary fuel sp)) q /\
  (i.inst_opcode = ASSIGN \/ is_read0_opcode i.inst_opcode \/
   MEM i.inst_opcode [DLOAD;BLOCKHASH;BLOBHASH;BALANCE;EXTCODESIZE;EXTCODEHASH;CALLDATALOAD] \/
   clean_value_shape i /\ ~MEM i.inst_opcode [ADD;SUB;MUL;EQ;LT;GT]) ==>
  ?b. inl_site_boundary vs C C' lo D site q n owner U B HP (occurrence_step owner HP H i sp)
       (f with <|if_state := sp with vs_inst_idx := SUC s.vs_inst_idx;
         if_tvar := (step_taint i s sp tn).t_var;
         if_prov := step_prov PG G i sp; if_occ := occurrence_step owner HP H i sp|>)
       fs b suspended sites dyn /\
      ~inl_cut_tail fn (sp with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  mp_tac (SPEC_ALL inl_site_effect_next) >>
  impl_tac
  >- (asm_rewrite_tac[] >> conj_tac
      >- (qpat_assum `_ \/ is_read0_opcode _ \/ _` strip_assume_tac >>
          fs[is_read0_opcode_def, clean_value_shape_def, scalar_binary_opcode_def, MEM]) >>
      conj_tac
      >- (qpat_assum `_ \/ is_read0_opcode _ \/ _` strip_assume_tac >>
          fs[is_read0_opcode_def, clean_value_shape_def, scalar_binary_opcode_def, MEM]) >>
      disch_tac >> drule_all inl_site_scalar_effect >> simp[]) >>
  simp[]
QED

Triviality inl_site_identity_effect:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  active_inst fn i s /\ opaque_use_ok fn /\ inst_wf i /\ taint_ok fn tn i s /\
  MEM i.inst_opcode [NOP; ASSERT; ASSERT_UNREACHABLE] /\
  a.ia_inst.inst_opcode = i.inst_opcode /\ inl_operands_mapped f.if_var i a.ia_inst /\
  step_inst_base i s = OK sp ==>
  inl_effect_result lo D tn sites dyn (inl_site_clone_ids site) f fs HP PG i (OK sp)
    (step_inst_base a.ia_inst a.ia_state)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
  `EVERY (\op. op_prov H op = NONE /\ op_prov G op = NONE /\ op_taint tn op = {})
      i.inst_operands` by
    (simp[EVERY_MEM] >> gen_tac >> strip_tac >>
     mp_tac (Q.INST [`a` |-> `owner`, `inst` |-> `i`] (SPEC_ALL inl_scalar_operand_provenance)) >>
     impl_tac
     >- (fs[MEM, pointerConfinedDefsTheory.is_pointer_preserving_op_def,
            memLocDefsTheory.mem_read_ops_def, memLocDefsTheory.mem_write_ops_def] >>
         qexists_tac `P` >> simp[]) >>
     qpat_assum `taint_ok fn tn i s`
       (qspec_then `op` mp_tac o CONJUNCT1 o PURE_REWRITE_RULE [taint_ok_def]) >>
     fs[MEM]) >>
  `LIST_REL (\op op'. !x. eval_operand op s = SOME x ==> eval_operand op' a.ia_state = SOME x)
       i.inst_operands a.ia_inst.inst_operands` by
    (mp_tac (Q.INST [`clone_ids` |-> `inl_site_clone_ids site`, `rest` |-> `fs`,
         `t` |-> `a.ia_state`, `j` |-> `a.ia_inst`] (SPEC_ALL inl_active_clean_operands)) >>
     impl_tac >- fs[MEM] >> simp[]) >>
  `sp = s /\ step_inst_base a.ia_inst a.ia_state = OK a.ia_state` by
    (Cases_on `i.inst_opcode = NOP`
     >- fs[step_inst_base_opcode_eqs] >>
     `LIST_REL (\op op'. eval_operand op s = eval_operand op' a.ia_state)
        i.inst_operands a.ia_inst.inst_operands` by
       (qpat_x_assum `step_inst_base i s = OK sp` mp_tac >>
        fs[MEM] >> simp[step_inst_base_opcode_eqs, AllCaseEqs()] >>
        disch_then strip_assume_tac >> gvs[LIST_REL_CONS1]) >>
     mp_tac (Q.INST [`clone_ids` |-> `inl_site_clone_ids site`, `rest` |-> `fs`,
         `t` |-> `a.ia_state`, `target` |-> `a.ia_inst`,
         `inst` |-> `i`, `s'` |-> `sp`] (SPEC_ALL inl_identity_step)) >>
     impl_tac >- simp[] >> simp[]) >>
  `step_prov PG G i s = G /\ occurrence_step owner HP H i s = H /\
    step_taint i s s tn = tn` by
    (mp_tac (Q.INST [`a` |-> `owner`, `inst` |-> `i`]
       (SPEC_ALL o1LowerDloadJointIdentityTheory.ld_joint_identity_annotations)) >> simp[]) >>
  `f with <|if_state := f.if_state; if_occ := f.if_occ; if_prov := f.if_prov;
      if_tvar := tn.t_var|> = f` by simp[inl_frame_component_equality] >>
  gvs[inl_effect_result_def, LET_THM]
QED

Theorem inl_site_value_next:
  inliner_shape_ok C /\ inl_site_layout C C' id ist ist' site /\ vs.vs_vars = FEMPTY /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  ~inl_cut_tail fn s /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginOrdinary fuel sp)) q /\
  ~MEM i.inst_opcode
    [INVOKE; PHI; ALLOCA; DALLOCA; SETFMP; DRET; JMP; JNZ; DJMP; RET; RETFMP] /\
  ~is_param_opcode i.inst_opcode /\
  (i.inst_opcode <> RETURNDATACOPY \/ ~rfp_cut_safe_at fn s) /\
  (active_inst fn i s /\ opaque_use_ok fn /\ inst_wf i /\
   a.ia_inst.inst_opcode = i.inst_opcode /\ inl_operands_mapped f.if_var i a.ia_inst /\
   inl_effect_outputs f fs i a.ia_inst /\ step_inst_base i s = OK sp ==>
   inl_effect_result lo D tn sites dyn (inl_site_clone_ids site) f fs HP PG i (OK sp)
      (step_inst_base a.ia_inst a.ia_state)) ==>
  ?b. inl_site_boundary vs C C' lo D site q n owner U B HP (occurrence_step owner HP H i sp)
       (f with <|if_state := sp with vs_inst_idx := SUC s.vs_inst_idx;
         if_tvar := (step_taint i s sp tn).t_var;
         if_prov := step_prov PG G i sp; if_occ := occurrence_step owner HP H i sp|>)
       fs b suspended sites dyn /\
      ~inl_cut_tail fn (sp with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  mp_tac (SPEC_ALL inl_site_effect_next) >>
  impl_tac
  >- (asm_rewrite_tac[] >> conj_tac >- fs[MEM] >>
      disch_tac >>
      `active_inst fn i s` by fs[joint_transition_ordinary] >>
      qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
        (strip_assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
      drule_all inl_site_reachable_source >> strip_tac >>
      drule_all inl_active_ordinary_shape >> strip_tac >>
      mp_tac (SPEC_ALL inl_site_active_value_inst) >> impl_tac >- fs[MEM] >>
      strip_tac >> drule_all inl_site_effect_outputs >> simp[])
  >> simp[]
QED

Theorem inl_site_identity_next:
  inliner_shape_ok C /\ inl_site_layout C C' id ist ist' site /\ vs.vs_vars = FEMPTY /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  taint_ok fn tn i s /\ ~inl_cut_tail fn s /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginOrdinary fuel sp)) q /\
  MEM i.inst_opcode [NOP; ASSERT; ASSERT_UNREACHABLE] ==>
  ?b. inl_site_boundary vs C C' lo D site q n owner U B HP (occurrence_step owner HP H i sp)
       (f with <|if_state := sp with vs_inst_idx := SUC s.vs_inst_idx;
         if_tvar := (step_taint i s sp tn).t_var;
         if_prov := step_prov PG G i sp; if_occ := occurrence_step owner HP H i sp|>)
       fs b suspended sites dyn /\
      ~inl_cut_tail fn (sp with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  mp_tac (SPEC_ALL inl_site_value_next) >> impl_tac
  >- (asm_rewrite_tac[] >> rpt conj_tac
      >- fs[MEM]
      >- fs[MEM, is_param_opcode_def]
      >- fs[MEM] >>
      disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
      drule_all inl_site_identity_effect >> simp[]) >>
  simp[]
QED

Triviality inl_site_access_demands:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  access_ok lo G (fn with fn_blocks := []) i s /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  inl_value_agree sites dyn (op_prov H op) (op_prov G op) {} x y /\
  ((MEM (w2n x,len) (source_memory_write_ranges i s) /\ mem_write_ops i = SOME io) \/
   (MEM (w2n x,len) (source_memory_read_ranges i s) /\ mem_read_ops i = SOME io)) /\
  io.iao_ofst = op ==>
  !mask k. k < len /\ w2n x + k NOTIN mask ==>
    inl_memory_demand sites dyn lo mask (w2n x + k) (w2n y + k)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
  `!b c z. FLOOKUP dyn (b,z) = SOME c ==>
     b + z < dimword (:256) /\ c + z < dimword (:256)` by
    (fs[inl_dynamic_geometry_def] >>
     rpt strip_tac >>
     qpat_x_assum `!b z c. FLOOKUP dyn (b,z) = SOME c ==> _`
       (qspecl_then [`b`,`z`,`c`] mp_tac) >> simp[] >>
     mp_tac (Q.ISPEC `s.vs_fmp` w2n_lt) >>
     mp_tac (Q.ISPEC `a.ia_state.vs_fmp` w2n_lt) >> decide_tac) >>
  mp_tac (Q.INST [`inst` |-> `i`, `fn` |-> `fn with fn_blocks := []`,
     `fl` |-> `dyn_floor C vs`, `owners` |-> `owner::MAP (\u. u.of_owner) U`]
     (SPEC_ALL inl_access_range)) >>
  impl_tac
  >- (asm_rewrite_tac[] >> rpt conj_tac
      >- simp[in_revert_forward_def, lookup_block_def, FIND_def, INDEX_FIND_def]
      >- (qpat_x_assum `ld_joint_geometry _ _ _ _` mp_tac >>
          simp_tac (srw_ss()) [ld_joint_geometry_def] >> disch_then strip_assume_tac >>
          asm_rewrite_tac[]) >>
      metis_tac[]) >>
  disch_then assume_tac >> rpt gen_tac >> strip_tac >>
  irule inl_range_demands >> asm_rewrite_tac[] >> qexists_tac `len` >> asm_rewrite_tac[]
QED


Triviality inl_site_operand_value:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  active_inst fn i s /\ opaque_use_ok fn /\
  ~MEM i.inst_opcode [ASSIGN; PHI; RET; RETFMP; DRET] /\
  MEM op i.inst_operands /\ eval_operand op s = SOME x ==>
  ?y. eval_operand (inl_map_operand f.if_var op) a.ia_state = SOME y /\
      inl_value_agree sites dyn (op_prov H op) (op_prov G op) (op_taint tn op) x y
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
  mp_tac (Q.INST [`clone_ids` |-> `inl_site_clone_ids site`, `rest` |-> `fs`,
     `t` |-> `a.ia_state`] (SPEC_ALL inl_active_operand_value)) >> simp[]
QED

Theorem inl_site_mload_effect:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  access_ok lo G (fn with fn_blocks := []) i s /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  active_inst fn i s /\ opaque_use_ok fn /\ taint_ok fn tn i s /\
  i.inst_opcode = MLOAD /\ a.ia_inst.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i a.ia_inst /\ inl_effect_outputs f fs i a.ia_inst /\
  step_inst_base i s = OK sp ==>
  inl_effect_result lo D tn sites dyn (inl_site_clone_ids site) f fs HP PG i (OK sp)
    (step_inst_base a.ia_inst a.ia_state)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `?op v x. i.inst_operands = [op] /\ i.inst_outputs = [v] /\ eval_operand op s = SOME x` by
    (qpat_x_assum `step_inst_base i s = OK sp` mp_tac >>
     simp[step_inst_base_opcode_eqs, exec_read1_def, AllCaseEqs()] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  `op_taint tn op = {}` by
    (qpat_assum `taint_ok fn tn i s`
       (qspec_then `op` mp_tac o CONJUNCT1 o PURE_REWRITE_RULE [taint_ok_def]) >> simp[]) >>
  mp_tac (Q.INST [`op` |-> `op`] (SPEC_ALL inl_site_operand_value)) >>
  impl_tac >- simp[] >> disch_then strip_assume_tac >>
  `!k. k < 32 /\ w2n x+k NOTIN tn.t_mem ==>
    inl_memory_demand sites dyn lo tn.t_mem (w2n x+k) (w2n y+k)` by
    (mp_tac (Q.INST [`op` |-> `op`, `len` |-> `32`,
         `io` |-> `<|iao_ofst := op; iao_size := SOME (Lit 32w);
                   iao_max_size := SOME (Lit 32w)|>`]
        (SPEC_ALL inl_site_access_demands)) >>
     impl_tac
     >- (qpat_assum `op_taint tn op = {}` (fn eq =>
           qpat_x_assum `inl_value_agree _ _ _ _ (op_taint _ _) _ _`
             (assume_tac o PURE_REWRITE_RULE [eq])) >>
         simp[source_memory_read_ranges_def, memLocDefsTheory.mem_read_ops_def]) >>
     disch_then (qspec_then `tn.t_mem` ACCEPT_TAC)) >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
  mp_tac (Q.INST [`t` |-> `a.ia_state`, `j` |-> `a.ia_inst`,
      `rest` |-> `fs`, `clone_ids` |-> `inl_site_clone_ids site`]
    (Q.INST [`a` |-> `op`, `b` |-> `inl_map_operand f.if_var op`]
      (SPEC_ALL inl_mload_step))) >>
  impl_tac >- fs[inl_effect_outputs_def, inl_operands_mapped_def] >>
  simp[inl_effect_result_def, LET_THM]
QED

Theorem inl_site_layout_clone_entry:
  inl_site_layout C C' id ist ist' site /\
  inl_site_frame_position site f [] a /\
  f.if_fn = site.site_caller /\ f.if_state.vs_current_bb = site.site_block.bb_label /\
  f.if_state.vs_inst_idx = site.site_index /\
  inl_at_activation vs C' a /\ ~a.ia_state.vs_halted /\
  inl_R lo D tn sites dyn (inl_site_clone_ids site) [f] a.ia_state /\
  setup_callee site.site_callee args f.if_state = SOME cs /\
  enters_block site.site_callee cs s ==>
  ?b. inl_at_activation vs C' b /\
    b.ia_fn = a.ia_fn /\ b.ia_entry = a.ia_entry /\
    b.ia_state.vs_params = a.ia_state.vs_params /\
    b.ia_state.vs_fmp = a.ia_state.vs_fmp /\
    b.ia_state.vs_vars = a.ia_state.vs_vars /\
    b.ia_state.vs_labels = a.ia_state.vs_labels /\
    s.vs_fmp = f.if_state.vs_fmp /\ s.vs_vars = FEMPTY /\
    inl_site_frame_position site
      <| if_fn := site.site_callee; if_state := s; if_owner := owner;
         if_var := STRCAT site.site_prefix; if_alloca_id := site.site_alloca;
         if_occ := FEMPTY; if_prov := FEMPTY; if_tvar := FEMPTY |> [f] b /\
    inl_R lo D (tn with t_var := FEMPTY) sites dyn (inl_site_clone_ids site)
      [<| if_fn := site.site_callee; if_state := s; if_owner := owner;
          if_var := STRCAT site.site_prefix; if_alloca_id := site.site_alloca;
          if_occ := FEMPTY; if_prov := FEMPTY; if_tvar := FEMPTY |>; f] b.ia_state
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_assum `inl_site_layout _ _ _ _ _ _`
    (strip_assume_tac o BETA_RULE o PURE_REWRITE_RULE [inl_site_layout_def, LET_THM]) >>
  `cs.vs_prev_bb = NONE /\ cs.vs_vars = FEMPTY /\ cs.vs_inst_idx = 0 /\
    cs.vs_fmp = f.if_state.vs_fmp` by
    gvs[setup_callee_def, AllCaseEqs()] >>
  `fn_entry_label site.site_callee = SOME cs.vs_current_bb` by
    (qpat_assum `setup_callee _ _ _ = SOME cs` (mp_tac o MATCH_MP venomExecPropsTheory.setup_callee_props) >> simp[]) >>
  `s = cs /\ ?cb. lookup_block cs.vs_current_bb site.site_callee.fn_blocks = SOME cb /\
     phi_prefix_length cb.bb_instructions = 0` by
    (qpat_x_assum `enters_block site.site_callee cs s` mp_tac >>
     simp[enters_block_def] >> disch_then strip_assume_tac >>
     drule_all eval_phis_no_prev >> simp[venom_state_component_equality]) >>
  pop_assum strip_assume_tac >>
  `MEM cb site.site_callee.fn_blocks /\ cb.bb_label = cs.vs_current_bb` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `cb.bb_instructions <> [] /\ MEM cs.vs_current_bb (fn_labels site.site_callee)` by
    (fs[wf_function_def, fn_labels_def, bb_well_formed_def, EVERY_MEM, MEM_MAP] >>
     metis_tac[]) >>
  `site.site_index < LENGTH site.site_block.bb_instructions` by simp[] >>
  `(EL site.site_index site.site_block.bb_instructions).inst_opcode = INVOKE` by
    fs[get_instruction_def] >>
  fs[inl_site_frame_position_def, inl_caller_pc_def, LET_THM, inl_at_activation_def] >>
  mp_tac (Q.INST [`caller` |-> `site.site_caller`, `callee` |-> `site.site_callee`,
       `site_id` |-> `id`, `fn'` |-> `site.site_target`, `i` |-> `site.site_index`,
       `source` |-> `site.site_block`, `p` |-> `site.site_prefix`,
       `r` |-> `site.site_return`, `alloc_id` |-> `site.site_alloca`,
       `t` |-> `a.ia_state`, `j` |-> `a.ia_inst`, `entry` |-> `a.ia_entry`,
       `lbl` |-> `cs.vs_current_bb`, `clone_ids` |-> `inl_site_clone_ids site`,
       `s` |-> `cs`] (SPEC_ALL inl_site_invoke_entry)) >>
  impl_tac >- (simp[] >> metis_tac[]) >>
  disch_then strip_assume_tac >>
  qexists_tac `a with <|ia_inst := first;
       ia_state := jump_to (STRCAT site.site_prefix cs.vs_current_bb) a.ia_state|>` >>
  simp[inl_site_frame_position_def, inl_R_update_tvar] >> gvs[jump_to_def]
QED


Theorem inl_site_selected_call:
  inliner_shape_ok C /\ inl_site_layout C C' id ist ist' site /\ ~vs.vs_halted /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f [] a suspended sites dyn /\
  fn = site.site_caller /\ s.vs_current_bb = site.site_block.bb_label /\
  s.vs_inst_idx = site.site_index /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h) NONE q ==>
  ?b ops callee_state.
    inl_site_boundary vs C C' lo D site q (SUC n) n
      (<|of_owner := owner; of_prov := H; of_params := HP|> :: U) B
      (MAP (op_prov H) ops) FEMPTY
      <| if_fn := site.site_callee; if_state := callee_state; if_owner := n;
         if_var := STRCAT site.site_prefix; if_alloca_id := site.site_alloca;
         if_occ := FEMPTY; if_prov := FEMPTY; if_tvar := FEMPTY |> [f]
      b suspended sites dyn /\
    ~inl_cut_tail site.site_callee callee_state
Proof
  PURE_REWRITE_TAC [joint_transition_call_iff] >>
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_x_assum `?nm ops callee args cs s1 inst. _` strip_assume_tac >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
  `ALL_DISTINCT (fn_labels fn) /\
    ALL_DISTINCT (MAP (\p. p.fn_name) C.ctx_functions)` by
    (mp_tac (SPEC_ALL inl_site_reachable_source) >> simp[] >> strip_tac >>
     fs[inliner_shape_ok_def, LET_THM, o1_fn_shape_def, wf_function_def]) >>
  `decode_invoke i = SOME (site.site_callee.fn_name,ops) /\
    callee = site.site_callee` by
    (qpat_assum `inl_site_layout _ _ _ _ _ _`
       (strip_assume_tac o BETA_RULE o PURE_REWRITE_RULE [inl_site_layout_def, LET_THM]) >>
     mp_tac (Q.INST [`inst` |-> `i`] (SPEC_ALL active_inst_block_lookup)) >>
     impl_tac >- simp[] >> simp[] >> disch_then strip_assume_tac >>
     `i = call` by simp[] >>
     `decode_invoke i = SOME (site.site_callee.fn_name,args')` by
       (qpat_x_assum `i = call` SUBST1_TAC >> simp[decode_invoke_def]) >>
     `nm = site.site_callee.fn_name` by
       (qpat_x_assum `decode_invoke i = SOME (nm,ops)` mp_tac >> simp[]) >>
     `MEM site.site_callee C.ctx_functions` by
       (qpat_x_assum `MEM site.site_callee (reachable_ctx C).ctx_functions` mp_tac >>
        simp[reachable_ctx_def, MEM_FILTER]) >>
     `lookup_function nm C.ctx_functions = SOME site.site_callee` by
       (mp_tac (Q.INST [`fns` |-> `C.ctx_functions`, `fn` |-> `site.site_callee`,
           `name` |-> `nm`] (SPEC_ALL o1ScheduleDecompHelpersTheory.lookup_function_member_iff)) >>
        simp[]) >>
     qpat_x_assum `lookup_function nm _ = SOME callee` mp_tac >> simp[]) >>
  qpat_x_assum `callee = site.site_callee` SUBST_ALL_TAC >>
  `~a.ia_state.vs_halted` by
    (`~s.vs_halted` by
       (drule occ_frame_reachable_projection >>
        disch_then (fn th => irule reachableNonhaltedTheory.frame_reachable_not_halted >>
          mp_tac th >> metis_tac[])) >>
     qpat_x_assum `inl_R _ _ _ _ _ _ _ _` mp_tac >>
     simp[inl_R_def, LET_THM]) >>
  rename1 `enters_block site.site_callee cs callee_state` >>
  mp_tac (Q.INST [`owner` |-> `n`, `s` |-> `callee_state`]
    (SPEC_ALL inl_site_layout_clone_entry)) >>
  impl_tac >- simp[] >> disch_then (qx_choose_then `active` strip_assume_tac) >>
  qexistsl_tac [`active`, `ops`, `callee_state`] >>
  conj_tac >- (
    qpat_x_assum `q = _` SUBST_ALL_TAC >>
    gvs[inl_site_boundary_def, inl_saved_frame_def] >>
    rpt conj_tac
    >- (irule occ_frame_reachable_call >> metis_tac[])
    >- (qpat_x_assum `inl_R _ _ (tn with t_var := FEMPTY) _ _ _ _ _` mp_tac >>
        simp[inl_R_def, LET_THM, inl_available_def, lookup_var_def])
    >- fs[inl_available_def, lookup_var_def]
    >- (qpat_x_assum `ld_joint_geometry _ _ _ _` mp_tac >>
        simp[ld_joint_geometry_def] >> metis_tac[])
    >- (qpat_x_assum `inl_dynamic_geometry _ dyn f.if_state a.ia_state` mp_tac >>
        ASM_REWRITE_TAC [inl_dynamic_geometry_def])
    >> (irule inl_saved_activations_step >> metis_tac[SUBMAP_REFL])) >>
  metis_tac[inl_cut_tail_entry]
QED

Triviality inl_invoke_label_external:
  inliner_shape_ok C /\ MEM fn (reachable_ctx C).ctx_functions /\
  o1_fn_shape (reachable_ctx C) fn /\ MEM i (fn_insts fn) /\
  i.inst_opcode = INVOKE /\ i.inst_operands = Label name::ops ==>
  ~MEM name (fn_labels fn) /\ EVERY (\op. ~is_label_operand op) ops
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `MEM name (ctx_fn_names (reachable_ctx C))` by
    (fs[o1_fn_shape_def, fn_invoke_ok_def] >>
     qpat_x_assum `!inst. MEM inst _ /\ _ ==> _` (qspec_then `i` mp_tac) >> simp[]) >>
  fs[inliner_shape_ok_def, LET_THM] >>
  `name <> fn.fn_name` by
    (strip_tac >>
     `lookup_function fn.fn_name (reachable_ctx C).ctx_functions = SOME fn` by
       (`ALL_DISTINCT (MAP (\p. p.fn_name) (reachable_ctx C).ctx_functions)` by
          fs[o1_ctx_shape_def, ctx_wf_def, ctx_distinct_fn_names_def, ctx_fn_names_def] >>
        drule o1ScheduleDecompHelpersTheory.lookup_function_member_iff >> simp[]) >>
     `fn_directly_calls (reachable_ctx C) fn.fn_name fn.fn_name` by
       (simp[fcgDefsTheory.fn_directly_calls_def] >> metis_tac[]) >>
     res_tac >> fs[]) >>
  conj_tac
  >- (qpat_x_assum `MEM name (ctx_fn_names _)` mp_tac >>
      simp[ctx_fn_names_def, MEM_MAP] >> metis_tac[]) >>
  `label_positions_ok i` by
    (qpat_x_assum `EVERY (\g. canonical_param_prefix g /\ _) _`
       (qspec_then `fn` mp_tac o PURE_REWRITE_RULE [EVERY_MEM]) >>
     simp[] >> strip_tac >> qpat_x_assum `!j. MEM j (fn_insts fn) ==> _`
       (qspec_then `i` mp_tac) >> simp[]) >>
  qpat_x_assum `label_positions_ok i` mp_tac >>
  ASM_REWRITE_TAC [label_positions_ok_def] >> simp[]
QED

Triviality inl_retained_invoke_inst:
  inliner_shape_ok C /\ inl_site_layout C C' id ist ist' site /\
  inl_site_frame_position site f fs a /\ inl_at_activation vs C' a /\
  MEM f.if_fn (reachable_ctx C).ctx_functions /\
  o1_fn_shape (reachable_ctx C) f.if_fn /\ active_inst f.if_fn i f.if_state /\
  i.inst_opcode = INVOKE /\ i.inst_operands = Label name::ops /\
  (fs = [] /\ f.if_fn = site.site_caller /\
    f.if_state.vs_current_bb = site.site_block.bb_label ==>
    f.if_state.vs_inst_idx <> site.site_index) ==>
  a.ia_inst.inst_opcode = INVOKE /\
  decode_invoke a.ia_inst = SOME (name,MAP (inl_map_operand f.if_var) ops) /\
  a.ia_inst.inst_outputs = MAP f.if_var i.inst_outputs
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `wf_function f.if_fn` by fs[o1_fn_shape_def] >>
  `ALL_DISTINCT (fn_labels f.if_fn)` by fs[wf_function_def] >>
  drule_all active_inst_block_lookup >> strip_tac >>
  `?j. active_inst a.ia_fn j a.ia_state /\ j.inst_opcode = INVOKE /\
       decode_invoke j = SOME (name,MAP (inl_map_operand f.if_var) ops) /\
       j.inst_outputs = MAP f.if_var i.inst_outputs` by (

    Cases_on `fs` >- (
      `inl_map_operand I = I` by (simp[FUN_EQ_THM] >> Cases >> simp[inl_map_operand_def]) >>
      fs[inl_site_frame_position_def] >>
      Cases_on `f.if_fn = site.site_caller`
      >- (fs[] >>
          mp_tac (Q.INST [`l` |-> `f.if_state.vs_current_bb`, `k` |-> `f.if_state.vs_inst_idx`,
            `inst` |-> `i`] (SPEC_ALL inl_site_layout_caller_inst)) >>
          impl_tac >- simp[] >>
          fs[inl_caller_pc_def, LET_THM] >> strip_tac >>
          qexists_tac `i` >>
          simp[decode_invoke_def] >>
          irule contextCodegenRelPropsTheory.lookup_instruction_active >>
          metis_tac[]) >>
      fs[] >> qexists_tac `i` >> simp[decode_invoke_def, inl_map_operand_case] >>
      irule contextCodegenRelPropsTheory.lookup_instruction_active >> metis_tac[]) >>
    `~MEM name (fn_labels f.if_fn) /\ EVERY (\op. ~is_label_operand op) ops` by
      (mp_tac (Q.INST [`fn` |-> `f.if_fn`] (SPEC_ALL inl_invoke_label_external)) >>
       impl_tac >- metis_tac[active_inst_mem_fn_insts] >> simp[]) >>
    fs[inl_site_frame_position_def] >>
    qpat_assum `f.if_fn = site.site_callee` (RULE_ASSUM_TAC o ONCE_REWRITE_RULE o single) >>
    mp_tac (Q.INST [`l` |-> `f.if_state.vs_current_bb`, `k` |-> `f.if_state.vs_inst_idx`,
      `inst` |-> `i`] (SPEC_ALL inl_site_layout_clone_inst)) >>
    impl_tac >- simp[is_param_opcode_def] >> strip_tac >>
    `MAP (clone_operand site.site_prefix (fn_labels site.site_callee)) ops =
      MAP (inl_map_operand (STRCAT site.site_prefix)) ops` by
      (irule MAP_CONG >> fs[EVERY_MEM] >> gen_tac >> Cases_on `x` >>
       simp[clone_operand_def, inl_map_operand_def] >>
       qpat_x_assum `!op. MEM op ops ==> _`
         (qspec_then `Label s` mp_tac) >> simp[is_label_operand_def]) >>
    qexists_tac `j` >> conj_tac
    >- (irule contextCodegenRelPropsTheory.lookup_instruction_active >>
        fs[inl_clone_pc_def] >> metis_tac[]) >>
    gvs[inline_inst_fields_def, clone_instruction_def, clone_operand_def, decode_invoke_def] >>
    irule MAP_CONG >> simp[]) >>
  pop_assum strip_assume_tac >>
  `wf_function a.ia_fn` by metis_tac[inl_site_position_wf] >>
  `active_inst a.ia_fn a.ia_inst a.ia_state` by
    metis_tac[inl_at_activation_def, execution_prefix_active] >>
  `j = a.ia_inst` by
    metis_tac[wf_function_def, active_inst_block_lookup, optionTheory.SOME_11] >>
  gvs[]
QED


Triviality inl_invoke_args:
  active_inst f.if_fn i f.if_state /\ opaque_use_ok f.if_fn /\
  taint_ok f.if_fn tn i f.if_state /\ i.inst_opcode = INVOKE /\
  i.inst_operands = Label name::ops /\ eval_operands ops f.if_state = SOME args /\
  f.if_tvar = tn.t_var /\ inl_R lo D tn sites dyn clone_ids (f::fs) t ==>
  ?dst. eval_operands (MAP (inl_map_operand f.if_var) ops) t = SOME dst /\
    inl_param_values sites dyn (MAP (op_prov f.if_occ) ops)
      (MAP (op_prov f.if_prov) ops) args dst
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  mp_tac (Q.INST [`src` |-> `args`, `ops` |-> `ops`] (SPEC_ALL inl_eval_invoke_args)) >>
  impl_tac >- (
    qpat_x_assum `inl_R _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [inl_R_def, LET_THM]) >>
    gvs[] >> rpt conj_tac
    >- (rpt strip_tac >>
        `MEM i (fn_insts f.if_fn)` by metis_tac[active_inst_mem_fn_insts] >>
        qpat_x_assum `opaque_use_ok f.if_fn`
          (qspecl_then [`i`,`v`] mp_tac o REWRITE_RULE [opaque_use_ok_def]) >>
        simp[retpc_use_ok_def])
    >> (gen_tac >> qpat_x_assum `taint_ok _ _ _ _`
          (qspec_then `op` mp_tac o CONJUNCT1 o REWRITE_RULE [taint_ok_def]) >>
        simp[] >> metis_tac[])) >>
  simp[]
QED

Theorem inl_site_retained_call:
  inliner_shape_ok C /\ inl_site_layout C C' id ist ist' site /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  taint_ok fn tn i s /\
  (fs = [] /\ fn = site.site_caller /\ s.vs_current_bb = site.site_block.bb_label ==>
    s.vs_inst_idx <> site.site_index) /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h) NONE q ==>
  ?b ops callee cs.
    inl_site_boundary vs C C' lo D site q (SUC n) n
      (<|of_owner := owner; of_prov := H; of_params := HP|> :: U) B
      (MAP (op_prov H) ops) FEMPTY
      <| if_fn := callee; if_state := cs; if_owner := n; if_var := I;
         if_alloca_id := I; if_occ := FEMPTY; if_prov := FEMPTY; if_tvar := FEMPTY |>
      [] b ((f,fs,a)::suspended) sites dyn /\ ~inl_cut_tail callee cs
Proof
  PURE_REWRITE_TAC [joint_transition_call_iff] >>
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_x_assum `?nm ops callee args cs s1 j. _` strip_assume_tac >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
  mp_tac (SPEC_ALL inl_site_reachable_source) >> impl_tac >- simp[] >> strip_tac >>
  `opaque_use_ok fn /\ wf_function fn` by fs[o1_fn_shape_def, fn_shape_ok_def] >>
  `i.inst_operands = Label nm::ops` by gvs[decode_invoke_def, AllCaseEqs()] >>
  `a.ia_inst.inst_opcode = INVOKE /\
    decode_invoke a.ia_inst = SOME (nm,MAP (inl_map_operand f.if_var) ops)` by
    (mp_tac (Q.INST [`name` |-> `nm`] (SPEC_ALL inl_retained_invoke_inst)) >>
     impl_tac >- simp[] >> simp[]) >>
  `?dst. eval_operands (MAP (inl_map_operand f.if_var) ops) a.ia_state = SOME dst /\
     inl_param_values sites dyn (MAP (op_prov H) ops) (MAP (op_prov G) ops) args dst` by
    (mp_tac (Q.INST [`name` |-> `nm`, `clone_ids` |-> `inl_site_clone_ids site`,
       `t` |-> `a.ia_state`] (SPEC_ALL inl_invoke_args)) >>
     impl_tac >- simp[] >> simp[]) >>
  pop_assum strip_assume_tac >>
  `wf_function a.ia_fn /\ wf_function callee` by
    (conj_tac >- metis_tac[inl_site_position_wf] >>
     `MEM callee C.ctx_functions` by metis_tac[lookup_function_MEM] >>
     fs[inliner_shape_ok_def, LET_THM, EVERY_MEM]) >>
  rename1 `enters_block callee cs callee_state` >>
  rename1 `eval_operands (MAP (inl_map_operand f.if_var) ops) a.ia_state = SOME dst` >>
  mp_tac (Q.INST [`fn` |-> `callee`, `s` |-> `callee_state`, `owner` |-> `n`,
      `name` |-> `nm`, `targs` |-> `dst`, `ops` |-> `MAP (inl_map_operand f.if_var) ops`]
    (SPEC_ALL inl_site_layout_call_entry)) >>
  impl_tac >- simp[] >> disch_then (qx_choose_then `active` strip_assume_tac) >>
  `callee_state.vs_fmp = f.if_state.vs_fmp /\ callee_state.vs_params = args /\
    callee_state.vs_vars = FEMPTY` by
    (`cs.vs_prev_bb = NONE /\ cs.vs_inst_idx = 0` by gvs[setup_callee_def, AllCaseEqs()] >>
     `callee_state = cs` by
       (qpat_x_assum `enters_block callee cs callee_state` mp_tac >>
        simp[enters_block_def] >> strip_tac >> drule_all eval_phis_no_prev >>
        simp[venom_state_component_equality]) >>
     gvs[setup_callee_def, AllCaseEqs()]) >>
  `active.ia_state.vs_fmp = a.ia_state.vs_fmp` by
    (qpat_assum `inl_target_call C' a active`
       (strip_assume_tac o REWRITE_RULE [inl_target_call_def]) >>
     qpat_x_assum `setup_callee _ _ _ = SOME active.ia_entry`
       (mp_tac o AP_TERM ``OPTION_MAP (\st:venom_state. st.vs_fmp)``) >>
     simp[setup_callee_def, AllCaseEqs()]) >>
  `!k. k IN FDOM sites ==> MEM (FST k) (owner::MAP (\u. u.of_owner) U)` by
    fs[ld_joint_geometry_def] >>
  `!b z c. FLOOKUP dyn (b,z) = SOME c ==>
      b+z <= w2n f.if_state.vs_fmp /\ c+z <= w2n a.ia_state.vs_fmp` by
    (fs[inl_dynamic_geometry_def] >> metis_tac[]) >>
  qexistsl_tac [`active`, `ops`, `callee`, `callee_state`] >>
  conj_tac >- (
    qpat_x_assum `q = _` SUBST_ALL_TAC >>
    gvs[inl_site_boundary_def, inl_saved_activations_def, inl_saved_frame_def] >>
    rpt conj_tac
    >- (irule occ_frame_reachable_call >> metis_tac[])
    >- (qpat_x_assum `inl_R _ _ (tn with t_var := FEMPTY) _ _ _ _ _` mp_tac >>
        simp[inl_R_def, LET_THM, inl_available_def, lookup_var_def])
    >- (qpat_x_assum `ld_joint_geometry _ _ _ _` mp_tac >>
        simp[ld_joint_geometry_def] >> metis_tac[])
    >- (qpat_x_assum `inl_dynamic_geometry _ dyn f.if_state a.ia_state` mp_tac >>
        ASM_REWRITE_TAC [inl_dynamic_geometry_def])
    >> (qexistsl_tac [`tn`,`sites`,`dyn`] >> simp[SUBMAP_REFL] >>
        Cases_on `fs` >- (fs[] >> metis_tac[]) >>
        Cases_on `t` >> fs[] >> metis_tac[])) >>
  metis_tac[inl_cut_tail_entry]
QED

Triviality inl_site_demand_injective:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs active suspended sites dyn /\
  (ctx_has_dalloca C \/ dyn = FEMPTY) /\
  inl_memory_demand sites dyn lo {} x y /\ inl_memory_demand sites dyn lo {} u v ==>
  (x = u <=> y = v)
Proof
  simp_tac (srw_ss()) [inl_site_boundary_def] >>
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  Cases_on `ctx_has_dalloca C`
  >- (irule (INST_TYPE [alpha |-> ``:num``, beta |-> ``:num``] inl_memory_demand_injective) >>
      qexistsl_tac [`dyn`, `dyn_floor C vs`, `lo`, `owner::MAP (\ofr. ofr.of_owner) U`, `sites`] >>
      fs[inl_dynamic_geometry_def, ld_dyn_floor_ok_def, ld_joint_geometry_def] >> metis_tac[]) >>
  fs[] >>
  irule (INST_TYPE [alpha |-> ``:num``, beta |-> ``:num``] inl_memory_demand_injective) >>
  qexistsl_tac [`FEMPTY : (num # num) |-> num`, `MAX lo (dimword (:256))`, `lo`,
    `owner::MAP (\ofr. ofr.of_owner) U`, `sites`] >>
  fs[ld_dyn_floor_ok_def, ld_joint_geometry_def, arithmeticTheory.MAX_LE] >>
  metis_tac[arithmeticTheory.LESS_IMP_LESS_OR_EQ]
QED

Triviality inl_site_scalar_at:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  active_inst fn i s /\ opaque_use_ok fn /\
  ~MEM i.inst_opcode [INVOKE;LT;GT;EQ;ASSIGN;PHI;RET;RETFMP;DRET] /\
  ~is_pointer_preserving_op i.inst_opcode /\
  MEM op i.inst_operands /\ eval_operand op s = SOME x /\
  (FILTER ($= op) i.inst_operands = [op] ==>
    !io. mem_read_ops i = SOME io \/ mem_write_ops i = SOME io ==>
         io.iao_ofst <> op) ==>
  ?y. eval_operand (inl_map_operand f.if_var op) a.ia_state = SOME y /\
      word_agree_except (op_taint tn op) x y
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
  `op_prov G op = NONE /\ op_prov H op = NONE` by
    (mp_tac (Q.INST [`inst` |-> `i`, `a` |-> `owner`]
       (SPEC_ALL inl_scalar_operand_provenance)) >>
     impl_tac >- (fs[MEM] >> metis_tac[]) >> simp[]) >>
  mp_tac (SPEC_ALL inl_site_operand_value) >>
  impl_tac >- fs[MEM] >> simp[inl_value_agree_def, ld_value_agree_def]
QED

Theorem inl_site_mstore_effect:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  access_ok lo G (fn with fn_blocks := []) i s /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  (ctx_has_dalloca C \/ dyn = FEMPTY) /\
  active_inst fn i s /\ opaque_use_ok fn /\ taint_ok fn tn i s /\ inst_wf i /\
  i.inst_opcode = MSTORE /\ a.ia_inst.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i a.ia_inst /\ step_inst_base i s = OK sp ==>
  inl_effect_result lo D tn sites dyn (inl_site_clone_ids site) f fs HP PG i (OK sp)
    (step_inst_base a.ia_inst a.ia_state)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `?d v x z. i.inst_operands = [d;v] /\ i.inst_outputs = [] /\
    eval_operand d s = SOME x /\ eval_operand v s = SOME z` by
    (qpat_x_assum `step_inst_base i s = OK sp` mp_tac >>
     qpat_x_assum `inst_wf i` mp_tac >>
     simp[step_inst_base_opcode_eqs, exec_write2_def, inst_wf_def, AllCaseEqs()] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  `op_taint tn d = {}` by
    metis_tac[lowerDloadReachableDisciplineTheory.ld_taint_store_address_clean, MEM] >>
  mp_tac (Q.INST [`op` |-> `d`, `x` |-> `x`] (SPEC_ALL inl_site_operand_value)) >>
  impl_tac >- simp[] >> disch_then strip_assume_tac >>
  `?w. eval_operand (inl_map_operand f.if_var v) a.ia_state = SOME w /\
       word_agree_except (op_taint tn v) z w` by
    (mp_tac (Q.INST [`op` |-> `v`, `x` |-> `z`] (SPEC_ALL inl_site_scalar_at)) >>
     impl_tac >- (
       simp[pointerConfinedDefsTheory.is_pointer_preserving_op_def,
            memLocDefsTheory.mem_read_ops_def, memLocDefsTheory.mem_write_ops_def] >>
       Cases_on `d = v` >> simp[]) >>
     simp[]) >>
  pop_assum strip_assume_tac >>
  `!k. k < 32 ==> inl_memory_demand sites dyn lo {} (w2n x+k) (w2n y+k)` by
    (mp_tac (Q.INST [`op` |-> `d`, `len` |-> `32`,
         `io` |-> `<|iao_ofst := d; iao_size := SOME (Lit 32w);
                   iao_max_size := SOME (Lit 32w)|>`]
        (SPEC_ALL inl_site_access_demands)) >>
     impl_tac
     >- (qpat_assum `op_taint tn d = {}` (fn eq =>
           qpat_x_assum `inl_value_agree _ _ _ _ (op_taint _ _) _ _`
             (assume_tac o PURE_REWRITE_RULE [eq])) >>
         simp[source_memory_write_ranges_def, fixed_source_write_range_def,
              memLocDefsTheory.mem_write_ops_def]) >>
     disch_then (qspec_then `{}:num set` mp_tac) >> simp[]) >>
  `!p q r t. inl_memory_demand sites dyn lo {} p q /\
     inl_memory_demand sites dyn lo {} r t ==> (p = r <=> q = t)` by
    (rpt strip_tac >> irule inl_site_demand_injective >> metis_tac[]) >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
  mp_tac (Q.INST [`t` |-> `a.ia_state`, `inst` |-> `i`, `target` |-> `a.ia_inst`,
      `rest` |-> `fs`, `clone_ids` |-> `inl_site_clone_ids site`, `addr` |-> `x`,
      `addr'` |-> `y`, `value` |-> `z`, `value'` |-> `w`,
      `d'` |-> `inl_map_operand f.if_var d`, `v'` |-> `inl_map_operand f.if_var v`]
    (SPEC_ALL inl_mstore_step)) >>
  impl_tac >- gvs[inl_operands_mapped_def] >>
  disch_then strip_assume_tac >>
  simp[inl_effect_result_def, LET_THM] >>
  `s' = sp` by (qpat_x_assum `step_inst_base i f.if_state = OK s'` mp_tac >> simp[]) >>
  `f with <|if_state := sp; if_occ := occurrence_step f.if_owner HP f.if_occ i sp;
      if_prov := step_prov PG f.if_prov i sp; if_tvar := (step_taint i s sp tn).t_var|> =
    f with if_state := sp` by
    simp[inl_frame_component_equality, occurrence_step_def, step_prov_def,
         set_prov_def, step_taint_def, set_var_taint_def, DRESTRICT_UNIV] >>
  gvs[]
QED


Theorem inl_site_storage_effect:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  active_inst fn i s /\ opaque_use_ok fn /\ taint_ok fn tn i s /\ inst_wf i /\
  MEM i.inst_opcode [SLOAD;TLOAD;SSTORE;TSTORE] /\
  a.ia_inst.inst_opcode = i.inst_opcode /\ inl_operands_mapped f.if_var i a.ia_inst /\
  inl_effect_outputs f fs i a.ia_inst /\ step_inst_base i s = OK sp ==>
  inl_effect_result lo D tn sites dyn (inl_site_clone_ids site) f fs HP PG i (OK sp)
    (step_inst_base a.ia_inst a.ia_state)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `!op x. MEM op i.inst_operands /\ eval_operand op s = SOME x ==>
     ?y. eval_operand (inl_map_operand f.if_var op) a.ia_state = SOME y /\
         word_agree_except (op_taint tn op) x y` by
    (rpt gen_tac >> strip_tac >>
     mp_tac (SPEC_ALL inl_site_scalar_at) >>
     impl_tac
     >- (asm_rewrite_tac[] >>
         qpat_assum `MEM i.inst_opcode _` strip_assume_tac >>
         fs[MEM, pointerConfinedDefsTheory.is_pointer_preserving_op_def,
            memLocDefsTheory.mem_read_ops_def, memLocDefsTheory.mem_write_ops_def]) >>
     simp[]) >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
  Cases_on `MEM i.inst_opcode [SLOAD;TLOAD]`
  >- (`?op v x. i.inst_operands = [op] /\ i.inst_outputs = [v] /\ eval_operand op s = SOME x` by
        (qpat_x_assum `step_inst_base i s = OK sp` mp_tac >>
         fs[MEM, step_inst_base_opcode_eqs, exec_read1_def, AllCaseEqs()] >> metis_tac[]) >>
      pop_assum strip_assume_tac >>
      `op_taint tn op = {}` by
        (irule (INST_TYPE [alpha |-> ``:ir_function``] lowerDloadReachableDisciplineTheory.ld_taint_operand_clean) >>
         qexistsl_tac [`fn`,`i`,`s`] >> fs[MEM]) >>
      `eval_operand (inl_map_operand f.if_var op) a.ia_state = SOME x` by
        (qpat_x_assum `!op x. MEM op _ /\ _ ==> _` (qspecl_then [`op`,`x`] mp_tac) >>
         simp[] >> metis_tac[frameRelocationGuardedValuesTheory.word_agree_except_empty]) >>
      irule inl_storage_step >>
      simp[] >>
      qexists_tac `x` >>
      fs[inl_operands_mapped_def, eval_operands_def]) >>
  `MEM i.inst_opcode [SSTORE;TSTORE]` by fs[MEM] >>
  `?key value x z. i.inst_operands = [key;value] /\ i.inst_outputs = [] /\
    eval_operand key s = SOME x /\ eval_operand value s = SOME z` by
    (qpat_x_assum `step_inst_base i s = OK sp` mp_tac >>
     qpat_x_assum `inst_wf i` mp_tac >>
     fs[MEM, inst_wf_def, step_inst_base_opcode_eqs, exec_write2_def, AllCaseEqs()] >>
     metis_tac[]) >>
  pop_assum strip_assume_tac >>
  `op_taint tn key = {}` by
    (irule (INST_TYPE [alpha |-> ``:ir_function``] lowerDloadReachableDisciplineTheory.ld_taint_store_address_clean) >>
     qexistsl_tac [`fn`,`i`,`s`,`value`] >> fs[MEM]) >>
  `eval_operand (inl_map_operand f.if_var key) a.ia_state = SOME x /\
    ?w. eval_operand (inl_map_operand f.if_var value) a.ia_state = SOME w /\
        word_agree_except (op_taint tn value) z w` by
    (conj_tac
     >- (qpat_assum `!op x. MEM op _ /\ _ ==> _` (qspecl_then [`key`,`x`] mp_tac) >>
         impl_tac >- simp[] >> strip_tac >>
         `word_agree_except {} x y` by (qpat_x_assum `word_agree_except _ x y` mp_tac >> simp[]) >>
         drule frameRelocationGuardedValuesTheory.word_agree_except_empty >> simp[]) >>
     qpat_x_assum `!op x. MEM op _ /\ _ ==> _` (qspecl_then [`value`,`z`] mp_tac) >> simp[]) >>
  pop_assum strip_assume_tac >>
  irule inl_storage_step >>
  simp[] >>
  qexistsl_tac [`x`, `z`, `w`] >>
  fs[inl_operands_mapped_def, eval_operands_def]
QED

Triviality inl_site_dalloca_step:
  inl_site_layout C C' id ist ist' site /\ vs.vs_vars = FEMPTY /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  taint_ok fn tn i s /\ active_inst fn i s /\ opaque_use_ok fn /\ inst_wf i /\
  dyn_floor C vs <= w2n s.vs_fmp /\ inlined_dallocas_fit vs C' /\
  i.inst_opcode = DALLOCA /\ a.ia_inst.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i a.ia_inst /\
  a.ia_inst.inst_outputs = MAP f.if_var i.inst_outputs /\
  step_inst_base i s = OK sp ==>
  dalloca_no_wrap i s /\
  ?tp dyn'. step_inst_base a.ia_inst a.ia_state = OK tp /\
     dyn SUBMAP dyn' /\ inl_dynamic_geometry (dyn_floor C vs) dyn' sp tp /\
     inl_R lo D (step_taint i s sp tn) sites dyn' (inl_site_clone_ids site)
       ((f with <|if_state := sp; if_tvar := (step_taint i s sp tn).t_var;
         if_prov := step_prov PG G i sp; if_occ := occurrence_step owner HP H i sp|>)::fs) tp
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `?op v x. i.inst_operands = [op] /\ i.inst_outputs = [v] /\ eval_operand op s = SOME x` by
    (qpat_x_assum `step_inst_base i s = OK sp` mp_tac >>
     simp[step_inst_base_opcode_eqs, AllCaseEqs()] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  `a.ia_inst.inst_operands = [inl_map_operand f.if_var op]` by
    fs[inl_operands_mapped_def] >>
  `op_taint tn op = {}` by
    (mp_tac ((INST_TYPE [alpha |-> ``:ir_function``] lowerDloadReachableDisciplineTheory.ld_taint_operand_clean)
       |> Q.INST [`i` |-> `i`,`s` |-> `s`,`fn` |-> `fn`]) >> simp[]) >>
  `eval_operand (inl_map_operand f.if_var op) a.ia_state = SOME x` by
    (mp_tac (Q.INST [`op` |-> `op`, `x` |-> `x`] (SPEC_ALL inl_site_scalar_at)) >>
     impl_tac >- simp[pointerConfinedDefsTheory.is_pointer_preserving_op_def,
       memLocDefsTheory.mem_read_ops_def, memLocDefsTheory.mem_write_ops_def] >>
     simp[] >> metis_tac[frameRelocationGuardedValuesTheory.word_agree_except_empty]) >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
  `dalloca_no_wrap i s /\ dalloca_no_wrap a.ia_inst a.ia_state` by
    (mp_tac (Q.INST [`clone_ids` |-> `inl_site_clone_ids site`, `top` |-> `inl_map_operand f.if_var op`]
       (SPEC_ALL inl_site_dalloca_headroom)) >>
     impl_tac >- simp[] >> simp[]) >>
  `w2n s.vs_fmp <= w2n a.ia_state.vs_fmp` by
    (qpat_assum `inl_R _ _ _ _ _ _ _ _`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_R_def, LET_THM]) >> gvs[]) >>
  `inl_effect_outputs f fs i a.ia_inst` by
    (mp_tac (Q.INST [`j` |-> `a.ia_inst`] (SPEC_ALL inl_site_effect_outputs)) >> simp[]) >>
  qabbrev_tac `z = venomLayout$ceil32 (w2n x)` >>
  qabbrev_tac `dyn' = if z = 0 then dyn else dyn |+ ((w2n s.vs_fmp,z),w2n a.ia_state.vs_fmp)` >>
  mp_tac (Q.INST [`inst` |-> `i`, `target` |-> `a.ia_inst`, `sz` |-> `x`,
      `rop` |-> `inl_map_operand f.if_var op`, `t` |-> `a.ia_state`,
      `clone_ids` |-> `inl_site_clone_ids site`] (SPEC_ALL inl_dalloca_relation_step)) >>
  impl_tac
  >- (simp[Abbr`z`] >> fs[inl_effect_outputs_def, INJ_DEF] >>
      disch_tac >> irule inl_dynamic_geometry_fresh >> simp[] >>
      qexistsl_tac [`dyn_floor C vs`,`a.ia_state`] >> simp[]) >>
  simp[LET_THM] >>
  strip_tac >>
  rename1 `step_inst_base a.ia_inst a.ia_state = OK tp` >>
  `w2n sp.vs_fmp = w2n s.vs_fmp + z /\
    w2n tp.vs_fmp = w2n a.ia_state.vs_fmp + z` by
    (mp_tac (Q.INST [`inst` |-> `i`, `target` |-> `a.ia_inst`, `sz` |-> `x`,
        `rop` |-> `inl_map_operand f.if_var op`, `t` |-> `a.ia_state`, `w` |-> `f.if_var v`]
        (SPEC_ALL inl_dalloca_step)) >>
     impl_tac >- simp[] >> simp[LET_THM, Abbr`z`]) >>
  `dyn SUBMAP dyn' /\ inl_dynamic_geometry (dyn_floor C vs) dyn' sp tp` by
    (mp_tac (Q.INST [`fl` |-> `dyn_floor C vs`, `t` |-> `a.ia_state`]
       (SPEC_ALL inl_dynamic_geometry_extend)) >>
     impl_tac >- simp[Abbr`dyn'`] >> simp[]) >>
  qexistsl_tac [`tp`,`dyn'`] >> fs[Abbr`dyn'`]
QED


Theorem inl_site_dalloca_next:
  inliner_shape_ok C /\ inl_site_layout C C' id ist ist' site /\ vs.vs_vars = FEMPTY /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  allocas_below_fmp s /\ inlined_dallocas_fit vs C' /\
  taint_ok fn tn i s /\ ~inl_cut_tail fn s /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginOrdinary fuel sp)) q /\ i.inst_opcode = DALLOCA ==>
  dalloca_no_wrap i s /\
  ?b dyn'. inl_site_boundary vs C C' lo D site q n owner U B HP
       (occurrence_step owner HP H i sp)
       (f with <|if_state := sp with vs_inst_idx := SUC s.vs_inst_idx;
         if_tvar := (step_taint i s sp tn).t_var;
         if_prov := step_prov PG G i sp; if_occ := occurrence_step owner HP H i sp|>)
       fs b suspended sites dyn' /\ dyn SUBMAP dyn' /\
      ~inl_cut_tail fn (sp with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  PURE_REWRITE_TAC [joint_transition_ordinary] >>
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_x_assum `?inst'. active_inst fn inst' _ /\ _` strip_assume_tac >>
  rename1 `active_inst fn next (sp with vs_inst_idx := SUC s.vs_inst_idx)` >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
  drule_all inl_site_reachable_source >> strip_tac >>
  mp_tac (Q.INST [`C` |-> `reachable_ctx C`] (SPEC_ALL inl_active_ordinary_shape)) >>
  simp[] >> strip_tac >>
  `sp.vs_current_bb = s.vs_current_bb` by metis_tac[step_preserves_control_flow] >>
  `step_inst_base i s = OK sp` by metis_tac[step_inst_non_invoke] >>
  `next.inst_opcode <> PHI` by
    (mp_tac (Q.INST [`inst` |-> `i`] (SPEC_ALL inl_successor_nonphi)) >> simp[]) >>
  `~inl_cut_tail fn (sp with vs_inst_idx := SUC s.vs_inst_idx)` by
    (CCONTR_TAC >> pop_assum (assume_tac o REWRITE_RULE []) >>
     mp_tac (Q.INST [`t` |-> `sp with vs_inst_idx := SUC s.vs_inst_idx`]
       (SPEC_ALL inl_cut_tail_next)) >>
     impl_tac >- asm_simp_tac (srw_ss()) [] >>
     disch_then strip_assume_tac >>
     `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
     `get_instruction bb s.vs_inst_idx = SOME i` by
       (mp_tac (Q.INST [`inst` |-> `i`] (SPEC_ALL active_inst_block_lookup)) >> simp[]) >>
     gvs[revert_forward_pair_def]) >>
  `ctx_has_dalloca C` by
    (simp[ctx_has_dalloca_def, EXISTS_MEM] >>
     metis_tac[lookup_function_MEM, active_inst_mem_fn_insts]) >>
  `s.vs_initial_fmp = vs.vs_initial_fmp` by
    (drule occ_frame_reachable_projection >> strip_tac >>
     drule ptrDisciplineEmptyTaintTheory.frame_reachable_initial_fmp >> simp[]) >>
  `dyn_floor C vs <= w2n s.vs_fmp` by fs[dyn_floor_def, allocas_below_fmp_def] >>
  mp_tac (SPEC_ALL inl_site_active_value_inst) >>
  impl_tac >- simp[is_param_opcode_def] >> strip_tac >>
  mp_tac (SPEC_ALL inl_site_dalloca_step) >> impl_tac >- simp[] >> strip_tac >>
  `inst_wf a.ia_inst` by
    (irule inl_mapped_inst_wf >> qexistsl_tac [`i`,`f.if_var`] >> simp[]) >>
  `fs = [] /\ fn = site.site_caller ==>
    ~(s.vs_current_bb = site.site_block.bb_label /\ s.vs_inst_idx = site.site_index)` by
    (strip_tac >> CCONTR_TAC >> fs[] >>
     qpat_assum `inl_site_layout _ _ _ _ _ _`
       (mp_tac o BETA_RULE o PURE_REWRITE_RULE [inl_site_layout_def, LET_THM]) >>
     strip_tac >>
     `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
     mp_tac (Q.INST [`inst` |-> `i`] (SPEC_ALL active_inst_block_lookup)) >>
     impl_tac >- simp[] >> strip_tac >>
     `bb = site.site_block` by
       (qpat_x_assum `lookup_block s.vs_current_bb _ = SOME bb` mp_tac >> simp[]) >>
     gvs[]) >>
  qpat_x_assum `q = _` SUBST_ALL_TAC >>
  asm_rewrite_tac[] >>
  CONV_TAC SWAP_EXISTS_CONV >> qexists_tac `dyn'` >>
  asm_rewrite_tac[] >>
  mp_tac (Q.INST [`tfuel` |-> `0`, `sites'` |-> `sites`,
      `tn'` |-> `step_taint i s sp tn`, `G'` |-> `step_prov PG G i sp`,
      `H'` |-> `occurrence_step owner HP H i sp`, `B'` |-> `B`,
      `f'` |-> `f with <|if_state := sp; if_tvar := (step_taint i s sp tn).t_var;
        if_prov := step_prov PG G i sp; if_occ := occurrence_step owner HP H i sp|>`,
      `oms'` |-> `oms`, `om'` |-> `origin_step PG om i sp`, `hs'` |-> `hs`,
      `h'` |-> `h ++ [OriginOrdinary fuel sp; OriginObserve
       (OriginSnapshot fn PG (step_prov PG G i sp) (origin_step PG om i sp) next
          (sp with vs_inst_idx := SUC s.vs_inst_idx))]`]
      (SPEC_ALL inl_site_boundary_next)) >>
  impl_tac >- fs[occurrence_sites_step_def, step_inst_non_invoke] >> simp[]
QED

Triviality inl_site_return_operands:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  access_ok lo G (fn with fn_blocks := []) i s /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  active_inst fn i s /\ opaque_use_ok fn /\ taint_ok fn tn i s /\ inst_wf i /\
  MEM i.inst_opcode [RETURN;REVERT] /\ inl_operands_mapped f.if_var i a.ia_inst /\
  i.inst_operands = [p;sz] /\ eval_operand p s = SOME x /\ eval_operand sz s = SOME z ==>
  ?y. a.ia_inst.inst_operands = [inl_map_operand f.if_var p;inl_map_operand f.if_var sz] /\
      eval_operand (inl_map_operand f.if_var p) a.ia_state = SOME y /\
      eval_operand (inl_map_operand f.if_var sz) a.ia_state = SOME z /\
      !k. k < w2n z /\ w2n x+k NOTIN tn.t_mem ==>
        inl_memory_demand sites dyn lo tn.t_mem (w2n x+k) (w2n y+k)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `op_taint tn p = {} /\ op_taint tn sz = {}` by
    (qpat_assum `taint_ok fn tn i s`
       (fn th => MAP_EVERY mp_tac (map (fn t => Q.SPEC t
         (CONJUNCT1 (PURE_REWRITE_RULE [taint_ok_def] th))) [`p`,`sz`])) >>
     fs[MEM]) >>
  `eval_operand (inl_map_operand f.if_var sz) a.ia_state = SOME z` by
    (mp_tac (Q.INST [`op` |-> `sz`, `x` |-> `z`] (SPEC_ALL inl_site_scalar_at)) >>
     impl_tac
     >- (Cases_on `p = sz` >>
         fs[MEM, pointerConfinedDefsTheory.is_pointer_preserving_op_def,
            memLocDefsTheory.mem_read_ops_def, memLocDefsTheory.mem_write_ops_def] >>
         qexists_tac `P` >> simp[]) >>
     simp[] >> metis_tac[frameRelocationGuardedValuesTheory.word_agree_except_empty]) >>
  mp_tac (Q.INST [`op` |-> `p`] (SPEC_ALL inl_site_operand_value)) >>
  impl_tac >- fs[MEM] >> simp[] >> strip_tac >>
  qexists_tac `y` >>
  simp[] >>
  conj_tac >- fs[inl_operands_mapped_def] >>
  mp_tac (Q.INST [`op` |-> `p`,`len` |-> `w2n (z:bytes32)`,
    `io` |-> `<|iao_ofst := p; iao_size := SOME sz; iao_max_size := SOME sz|>`]
    (SPEC_ALL inl_site_access_demands)) >>
  impl_tac >- fs[MEM, source_memory_read_ranges_def, memory_range_of_operands_def,
                 memLocDefsTheory.mem_read_ops_def] >>
  disch_then (qspec_then `tn.t_mem` mp_tac) >> simp[]
QED

Theorem inl_site_return_exit:
  inl_site_layout C C' id ist ist' site /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  access_ok lo G (fn with fn_blocks := []) i s /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  active_inst fn i s /\ opaque_use_ok fn /\ taint_ok fn tn i s /\ inst_wf i /\
  wf_function fn /\ inl_halt_taint_at D tn i s /\ MEM i.inst_opcode [RETURN;REVERT] /\
  a.ia_inst.inst_opcode = i.inst_opcode /\ inl_operands_mapped f.if_var i a.ia_inst /\
  step_inst_base i s = r /\ ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) ==>
  inl_target_result D C' vs r
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `?p sz x z. i.inst_operands = [p;sz] /\ eval_operand p s = SOME x /\
               eval_operand sz s = SOME z` by
    (qpat_x_assum `step_inst_base i s = r` mp_tac >>
     qpat_assum `MEM i.inst_opcode _` strip_assume_tac >>
     qpat_assum `(?post. r = Halt post) \/ _` strip_assume_tac >>
     fs[MEM, step_inst_base_opcode_eqs, AllCaseEqs()] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  mp_tac (SPEC_ALL inl_site_return_operands) >> impl_tac >- simp[] >> strip_tac >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
  `wf_function a.ia_fn` by metis_tac[inl_site_position_wf] >>
  Cases_on `i.inst_opcode = RETURN`
  >- (mp_tac (Q.INST [`t` |-> `a.ia_state`,`j` |-> `a.ia_inst`,
         `b` |-> `inl_map_operand f.if_var p`,`n` |-> `sz`,
         `n'` |-> `inl_map_operand f.if_var sz`,`rest` |-> `fs`,
         `clone_ids` |-> `inl_site_clone_ids site`]
         (Q.INST [`a` |-> `p`] (SPEC_ALL inl_return_memory_step))) >>
      impl_tac >- simp[] >> strip_tac >>
      irule inl_site_terminal_result >>
      qexistsl_tac [`a`,`Halt t'`] >> gvs[]) >>
  `i.inst_opcode = REVERT` by fs[MEM] >>
  `!k. k < w2n z ==> w2n x+k NOTIN tn.t_mem` by
    (gen_tac >> disch_tac >>
     qpat_assum `taint_ok fn tn i s`
       (qspecl_then [`w2n x`,`w2n z`,`w2n x+k`] mp_tac o CONJUNCT2 o
         PURE_REWRITE_RULE [taint_ok_def]) >>
     simp[source_memory_read_ranges_def, memory_range_of_operands_def]) >>
  `inl_site_memory_agree sites dyn lo tn.t_mem s.vs_memory a.ia_state.vs_memory` by
    (qpat_assum `inl_R _ _ _ _ _ _ _ _` (mp_tac o REWRITE_RULE [inl_R_def, LET_THM]) >> simp[]) >>
  mp_tac (Q.INST [`t` |-> `a.ia_state`,`j` |-> `a.ia_inst`,`p_op` |-> `p`,
      `q_op` |-> `inl_map_operand f.if_var p`,`q` |-> `y`,
      `z_op` |-> `sz`,`z_op'` |-> `inl_map_operand f.if_var sz`,`mask` |-> `tn.t_mem`]
    (Q.INST [`p` |-> `x`] (SPEC_ALL inl_revert_step))) >>
  impl_tac >- simp[] >> strip_tac >>
  irule inl_site_terminal_result >>
  qexistsl_tac [`a`,`Abort Revert_abort t'`] >> gvs[]
QED


Triviality inl_decoration_terminal_step:
  ~vs.vs_halted /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  decoration_finish C r (JointConfig stk PG G tn fn i s oms om hs h) ==>
  active_inst fn i s /\ i.inst_opcode <> INVOKE /\ step_inst_base i s = r
Proof
  PURE_REWRITE_TAC [decoration_finish_def, local_pending_def, finite_step_iff] >>
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_x_assum `_ \/ ?post. _` strip_assume_tac
  >- (qpat_x_assum `step_inst _ _ _ _ = r` mp_tac >> simp[step_inst_non_invoke]) >>
  `~s.vs_halted` by
    (fs[inl_site_boundary_def] >>
     metis_tac[occ_frame_reachable_projection, reachableNonhaltedTheory.frame_reachable_not_halted]) >>
  qpat_x_assum `step_inst _ _ _ _ = OK _` mp_tac >> simp[step_inst_non_invoke] >>
  metis_tac[venomExecProofsTheory.step_inst_base_OK_preserves_halted]
QED

Theorem inl_site_forward_cut:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  taint_ok fn tn i s /\ ~vs.vs_halted /\
  (?bb j. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
          revert_forward_pair bb s.vs_inst_idx j) /\ rfp_cut_safe_at fn s /\
  joint_segment C (JointConfig stk PG G tn fn i s oms om hs h) w qe /\
  decoration_finish C r qe /\ ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) ==>
  inl_target_result D C' vs r
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_x_assum `?bb j. _` strip_assume_tac >>
  `s.vs_inst_idx <= j` by fs[revert_forward_pair_def] >>
  `revert_forward_pair bb s.vs_inst_idx (s.vs_inst_idx + (j - s.vs_inst_idx))` by simp[] >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
  drule_all inl_site_reachable_source >> strip_tac >>
  drule_all inl_active_ordinary_shape >> strip_tac >>
  mp_tac (Q.INST [`inst` |-> `i`,`sz` |-> `j - s.vs_inst_idx`]
    (SPEC_ALL inl_site_forward_result)) >>
  simp[]
QED

Theorem inl_site_return_finish:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\ vs.vs_vars = FEMPTY /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  access_ok lo G (fn with fn_blocks := []) i s /\
  taint_ok fn tn i s /\ inl_halt_taint_at D tn i s /\ MEM i.inst_opcode [RETURN;REVERT] /\
  ~vs.vs_halted /\ decoration_finish C r (JointConfig stk PG G tn fn i s oms om hs h) /\
  ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) ==>
  inl_target_result D C' vs r
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all inl_decoration_terminal_step >> strip_tac >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
  drule_all inl_site_reachable_source >> strip_tac >>
  drule_all inl_active_ordinary_shape >> strip_tac >>
  mp_tac (SPEC_ALL inl_site_active_value_inst) >>
  impl_tac >- fs[MEM, is_param_opcode_def] >> strip_tac >>
  drule_all inl_site_return_exit >> simp[]
QED


Triviality inl_site_nonrevert_exit:
  inl_at_activation vs C' a /\ wf_function a.ia_fn /\
  a.ia_inst.inst_opcode <> INVOKE /\ step_inst_base a.ia_inst a.ia_state = r' /\
  dead_result_rel D r r' /\ (!s. r <> Abort Revert_abort s) ==>
  inl_target_result D C' vs r
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  irule inl_site_terminal_result >>
  qexistsl_tac [`a`,`r'`] >> simp[] >>
  Cases_on `r` >> Cases_on `r'` >> fs[dead_result_rel_def]
QED

Triviality inl_site_simple_exit:
  inl_site_layout C C' id ist ist' site /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  active_inst fn i s /\ opaque_use_ok fn /\ taint_ok fn tn i s /\ inst_wf i /\
  wf_function fn /\ inl_halt_taint_at D tn i s /\
  MEM i.inst_opcode [STOP;SINK;INVALID;ASSERT;ASSERT_UNREACHABLE;SELFDESTRUCT] /\
  a.ia_inst.inst_opcode = i.inst_opcode /\ inl_operands_mapped f.if_var i a.ia_inst /\
  step_inst_base i s = r /\ ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) ==>
  inl_target_result D C' vs r
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
  `wf_function a.ia_fn` by metis_tac[inl_site_position_wf] >>
  Cases_on `i.inst_opcode = STOP \/ i.inst_opcode = SINK`
  >- (mp_tac (Q.INST [`t` |-> `a.ia_state`,`j` |-> `a.ia_inst`,`rest` |-> `fs`,
         `clone_ids` |-> `inl_site_clone_ids site`] (SPEC_ALL inl_stop_sink_step)) >>
      impl_tac >- simp[] >> strip_tac >>
      `r = Halt s'` by metis_tac[] >>
      irule inl_site_nonrevert_exit >> simp[] >>
      qexists_tac `a` >> gvs[]) >>
  Cases_on `i.inst_opcode = ASSERT \/ i.inst_opcode = ASSERT_UNREACHABLE`
  >- (`?op. i.inst_operands = [op] /\ eval_operand op s = SOME 0w` by
        (qpat_x_assum `step_inst_base i s = r` mp_tac >>
         qpat_assum `(?post. r = Halt post) \/ _` strip_assume_tac >>
         qpat_assum `i.inst_opcode = ASSERT \/ _` strip_assume_tac >>
         simp[step_inst_base_opcode_eqs, AllCaseEqs()] >> metis_tac[]) >>
      pop_assum strip_assume_tac >>
      `op_taint tn op = {}` by
        (qpat_assum `taint_ok fn tn i s`
           (qspec_then `op` mp_tac o CONJUNCT1 o PURE_REWRITE_RULE [taint_ok_def]) >>
         fs[]) >>
      `eval_operand (inl_map_operand f.if_var op) a.ia_state = SOME 0w` by
        (mp_tac (Q.INST [`x` |-> `0w:bytes32`] (SPEC_ALL inl_site_scalar_at)) >>
         impl_tac
         >- (fs[MEM, pointerConfinedDefsTheory.is_pointer_preserving_op_def,
                 memLocDefsTheory.mem_read_ops_def, memLocDefsTheory.mem_write_ops_def] >>
             qexists_tac `P` >> simp[]) >>
         simp[] >> metis_tac[frameRelocationGuardedValuesTheory.word_agree_except_empty]) >>
      mp_tac (Q.INST [`j` |-> `a.ia_inst`,`t` |-> `a.ia_state`,
         `b` |-> `inl_map_operand f.if_var op`] (Q.INST [`a` |-> `op`] (SPEC_ALL inl_assert_abort))) >>
      impl_tac >- fs[inl_operands_mapped_def] >> strip_tac >>
      irule inl_site_terminal_result >>
      qexistsl_tac [`a`,`Abort tag t'`] >> gvs[]) >>
  Cases_on `i.inst_opcode = INVALID`
  >- (irule inl_site_nonrevert_exit >>
      `r = Abort ExHalt_abort (halt_state (set_returndata [] s))` by
        (qpat_x_assum `step_inst_base i s = r` mp_tac >> simp[step_inst_base_opcode_eqs]) >>
      simp[] >> qexists_tac `a` >> simp[step_inst_base_opcode_eqs, dead_result_rel_def]) >>
  `i.inst_opcode = SELFDESTRUCT` by fs[MEM] >>
  `?op. i.inst_operands = [op]` by
    (`LENGTH i.inst_operands = 1` by fs[inst_wf_def] >>
     Cases_on `i.inst_operands` >> fs[]) >>
  pop_assum strip_assume_tac >>
  `?x. eval_operand op s = SOME x` by
    (Cases_on `eval_operand op s` >> simp[] >>
     qpat_x_assum `step_inst_base i s = r` mp_tac >>
     qpat_assum `(?post. r = Halt post) \/ _` strip_assume_tac >>
     simp[step_inst_base_opcode_eqs, eval_operands_def]) >>
  pop_assum strip_assume_tac >>
  `!s'. r <> Abort Revert_abort s'` by
    (qpat_x_assum `step_inst_base i s = r` mp_tac >>
     Cases_on `s.vs_call_ctx.cc_static` >> simp[step_inst_base_opcode_eqs, eval_operands_def] >>
     disch_then (SUBST1_TAC o SYM) >> simp[]) >>
  irule inl_site_nonrevert_exit >> asm_rewrite_tac[] >>
  qexistsl_tac [`a`,`step_inst_base a.ia_inst a.ia_state`] >>
  simp[] >>
  `op_taint tn op = {}` by
    (qpat_assum `taint_ok fn tn i s`
       (qspec_then `op` mp_tac o CONJUNCT1 o PURE_REWRITE_RULE [taint_ok_def]) >> simp[]) >>
  `eval_operand (inl_map_operand f.if_var op) a.ia_state = SOME x` by
    (mp_tac (SPEC_ALL inl_site_scalar_at) >>
     impl_tac >- simp[MEM, pointerConfinedDefsTheory.is_pointer_preserving_op_def,
                     memLocDefsTheory.mem_read_ops_def, memLocDefsTheory.mem_write_ops_def] >>
     simp[] >> metis_tac[frameRelocationGuardedValuesTheory.word_agree_except_empty]) >>
  mp_tac (Q.INST [`t` |-> `a.ia_state`,`j` |-> `a.ia_inst`,`addr` |-> `x`,`rest` |-> `fs`,
       `clone_ids` |-> `inl_site_clone_ids site`] (SPEC_ALL inl_terminal_effect_step)) >>
  impl_tac >- fs[inl_operands_mapped_def, eval_operands_def] >> simp[]
QED


Theorem inl_site_simple_finish:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\ vs.vs_vars = FEMPTY /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  taint_ok fn tn i s /\ inl_halt_taint_at D tn i s /\
  MEM i.inst_opcode [STOP;SINK;INVALID;ASSERT;ASSERT_UNREACHABLE;SELFDESTRUCT] /\
  ~vs.vs_halted /\ decoration_finish C r (JointConfig stk PG G tn fn i s oms om hs h) /\
  ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) ==>
  inl_target_result D C' vs r
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all inl_decoration_terminal_step >> strip_tac >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
  drule_all inl_site_reachable_source >> strip_tac >>
  drule_all inl_active_ordinary_shape >> strip_tac >>
  mp_tac (SPEC_ALL inl_site_active_value_inst) >>
  impl_tac >- fs[MEM, is_param_opcode_def] >> strip_tac >>
  drule_all inl_site_simple_exit >> simp[]
QED

Triviality inl_active_pre_fmp:
  fmp_free_ctx C /\ lookup_function fn.fn_name C.ctx_functions = SOME fn /\
  active_inst fn i s ==>
  pre_fmp_opcode i.inst_opcode
Proof
  simp[fmp_free_ctx_def, pre_fmp_ops_def, EVERY_MEM] >>
  metis_tac[lookup_function_MEM, active_inst_mem_fn_insts]
QED

Theorem inl_site_ret_operands:
  inliner_shape_ok C /\ fmp_free_ctx C /\
  occ_frame_reachable vs C stk PG G tn fn i s n owner U B HP H /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  taint_ok fn tn i s /\ step_inst fuel C i s = IntRet ret send ==>
  i.inst_opcode = RET /\ ret.iret_adopt_fmp = NONE /\ send = s /\
  ?ops pc. i.inst_operands = ops ++ [pc] /\ EVERY (\op. ~is_label_op op) ops /\
    (?x. eval_operand pc s = SOME x) /\
    (!v. MEM (Var v) ops ==> ~retpc_var fn v /\
      FLOOKUP H v = NONE /\ FLOOKUP G v = NONE /\ op_taint tn (Var v) = {})
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all inl_site_reachable_source >> strip_tac >>
  drule_all inl_active_pre_fmp >> strip_tac >>
  `i.inst_opcode = RET` by
    (drule step_inst_intret_opcodes >> fs[pre_fmp_opcode_def, MEM]) >>
  `step_inst_base i s = IntRet ret send` by
    (qpat_x_assum `step_inst fuel C i s = _` mp_tac >> simp[step_inst_non_invoke]) >>
  `?ops pc x. i.inst_operands = ops ++ [pc] /\ eval_operand pc s = SOME x` by
    (qpat_x_assum `step_inst_base i s = _`
       (mp_tac o SIMP_RULE (srw_ss()) [ASSUME ``i.inst_opcode = RET``, step_inst_base_opcode_eqs]) >>
     STRUCT_CASES_TAC (Q.ISPEC `i.inst_operands` SNOC_CASES) >>
     simp[SNOC_APPEND, venomOperandPropsTheory.eval_operands_append,
          eval_operands_def, AllCaseEqs()] >>
     metis_tac[]) >>
  pop_assum strip_assume_tac >>
  mp_tac (Q.INST [`inst` |-> `i`,`s'` |-> `send`] (SPEC_ALL inl_ret_values)) >>
  impl_tac >- simp[] >> strip_tac >>
  asm_rewrite_tac[] >> qexistsl_tac [`ops`,`pc`] >> simp[] >>
  `MEM i (fn_insts fn) /\ MEM fn C.ctx_functions` by
    metis_tac[active_inst_mem_fn_insts, lookup_function_MEM] >>
  `label_positions_ok i /\ opaque_use_ok fn` by
    (drule_all inl_active_ordinary_shape >>
     simp[inst_shape_ok_def]) >>
  conj_tac
  >- (qpat_x_assum `label_positions_ok i` mp_tac >>
      simp[label_positions_ok_def, EVERY_MEM] >> strip_tac >>
      Cases >> simp[is_label_op_def] >>
      rename1 `~MEM (Label l) ops` >>
      qpat_x_assum `!op. _ ==> ~is_label_operand op` (qspec_then `Label l` mp_tac) >>
      simp[is_label_operand_def]) >>
  gen_tac >> disch_tac >>
  `MEM (Var v) i.inst_operands` by simp[] >>
  `~retpc_var fn v` by
    (strip_tac >> drule_all opaque_use_ok_retpc_use >>
     simp[retpc_use_ok_def] >> metis_tac[APPEND_11_LENGTH, LENGTH_APPEND]) >>
  drule occ_frame_reachable_projection >> strip_tac >>
  drule frame_reachable_prov_support >>
  qpat_x_assum `?P. EVERY (fn_ptr_ok P) C.ctx_functions` strip_assume_tac >>
  disch_then (qspec_then `P` mp_tac) >> simp[] >> strip_tac >>
  `ptr_use_ok P (fn_pv P fn) i` by fs[fn_ptr_ok_def, EVERY_MEM] >>
  `op_prov G (Var v) = NONE /\ op_taint tn (Var v) = {}` by
    (mp_tac ((INST_TYPE [alpha |-> ``:ir_function``] lowerDloadPtrReturnTheory.dload_ret_operand_clean)
       |> Q.INST [`op` |-> `Var v`,`pv` |-> `fn_pv P fn`]) >> simp[]) >>
  `FLOOKUP G v = NONE` by fs[op_prov_def] >>
  drule occurrence_op_erasure >>
  disch_then (qspec_then `Var v` mp_tac) >>
  Cases_on `FLOOKUP H v` >> simp[op_prov_def, occurrence_param_ok_def]
QED


Triviality inl_site_uncloned_inst:
  inl_site_layout C C' id ist ist' site /\ wf_function f.if_fn /\
  inl_site_frame_position site f [] a /\ inl_at_activation vs C' a /\
  active_inst f.if_fn i f.if_state /\ i.inst_opcode <> PHI /\
  (f.if_fn = site.site_caller /\ f.if_state.vs_current_bb = site.site_block.bb_label ==>
    f.if_state.vs_inst_idx <> site.site_index) ==>
  a.ia_inst = i
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `wf_function a.ia_fn` by metis_tac[inl_site_position_wf] >>
  `ALL_DISTINCT (fn_labels a.ia_fn) /\
   active_inst a.ia_fn a.ia_inst a.ia_state` by
    metis_tac[wf_function_def, inl_at_activation_def, execution_prefix_active] >>
  mp_tac (Q.INST [`inst` |-> `a.ia_inst`,`s` |-> `a.ia_state`,`fn` |-> `a.ia_fn`]
    (SPEC_ALL active_inst_block_lookup)) >> simp[] >> strip_tac >>
  `ALL_DISTINCT (fn_labels f.if_fn)` by fs[wf_function_def] >>
  mp_tac (Q.INST [`inst` |-> `i`,`s` |-> `f.if_state`,`fn` |-> `f.if_fn`]
    (SPEC_ALL active_inst_block_lookup)) >> simp[] >> strip_tac >>
  Cases_on `f.if_fn = site.site_caller`
  >- (mp_tac (Q.INST [`inst` |-> `i`, `bb` |-> `bb'`, `l` |-> `f.if_state.vs_current_bb`,
          `k` |-> `f.if_state.vs_inst_idx`] (SPEC_ALL inl_site_layout_caller_inst)) >>
      impl_tac >- fs[] >>
      fs[inl_site_frame_position_def, inl_caller_pc_def, LET_THM] >> strip_tac >> gvs[]) >>
  gvs[inl_site_frame_position_def]
QED

Theorem inl_site_retained_ret:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\ fmp_free_ctx C /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f [] a suspended sites dyn /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  taint_ok fn tn i s /\ step_inst fuel C i s = IntRet ret send ==>
  a.ia_inst = i /\ step_inst_base a.ia_inst a.ia_state = IntRet ret a.ia_state /\
  ret.iret_adopt_fmp = NONE /\ send = s
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
  drule_all inl_site_ret_operands >> strip_tac >>
  drule_all inl_site_reachable_source >> strip_tac >>
  drule_all inl_active_ordinary_shape >> strip_tac >>
  `f.if_fn = site.site_caller /\ f.if_state.vs_current_bb = site.site_block.bb_label ==>
      f.if_state.vs_inst_idx <> site.site_index` by
    (strip_tac >> CCONTR_TAC >> fs[] >>
     qpat_assum `inl_site_layout _ _ _ _ _ _`
       (mp_tac o BETA_RULE o PURE_REWRITE_RULE [inl_site_layout_def, LET_THM]) >>
     strip_tac >>
     `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
     mp_tac (Q.INST [`inst` |-> `i`] (SPEC_ALL active_inst_block_lookup)) >>
     impl_tac >- simp[] >> strip_tac >> gvs[]) >>
  `a.ia_inst = i` by
    (mp_tac (SPEC_ALL inl_site_uncloned_inst) >> simp[]) >>
  `f.if_var = I` by fs[inl_site_frame_position_def] >>
  `inl_vars_agree sites dyn f a.ia_state /\ s.vs_labels = a.ia_state.vs_labels` by
    (qpat_assum `inl_R _ _ _ _ _ _ _ _`
       (mp_tac o REWRITE_RULE [inl_R_def, LET_THM]) >> simp[]) >>
  `?token. eval_operand pc a.ia_state = SOME token` by
    (Cases_on `pc` >> gvs[eval_operand_def, inl_available_def, FLOOKUP_DEF, optionTheory.IS_SOME_EQ_NOT_NONE] >>
     metis_tac[optionTheory.option_CASES]) >>
  pop_assum strip_assume_tac >>
  mp_tac (Q.INST [`inst` |-> `i`, `t` |-> `a.ia_state`] (SPEC_ALL inl_retained_ret_step)) >>
  impl_tac
  >- (fs[step_inst_non_invoke, op_taint_def] >>
      qpat_x_assum `step_inst _ _ _ _ = IntRet _ _` mp_tac >>
      simp[step_inst_non_invoke, op_taint_def]) >>
  simp[]
QED

Triviality inl_site_branch_fetch:
  inl_site_layout C C' id ist ist' site /\ wf_function f.if_fn /\
  inl_site_frame_position site f fs a /\ inl_at_activation vs C' a /\
  active_inst f.if_fn i f.if_state /\ MEM i.inst_opcode [JMP; JNZ] /\
  EVERY (\op. !l. op = Label l ==> MEM l (fn_labels f.if_fn)) i.inst_operands ==>
  a.ia_inst.inst_opcode = i.inst_opcode /\
  a.ia_inst.inst_operands =
    MAP (\op. case op of Label l =>
              Label (if fs = [] then l else STRCAT site.site_prefix l)
             | _ => inl_map_operand f.if_var op) i.inst_operands
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `i.inst_opcode <> PHI /\ i.inst_opcode <> INVOKE /\ ~is_param_opcode i.inst_opcode /\
    i.inst_opcode <> RET /\ i.inst_opcode <> RETFMP` by
    (fs[MEM, is_param_opcode_def]) >>
  qpat_x_assum `MEM i.inst_opcode [JMP; JNZ]` (K ALL_TAC) >>
  Cases_on `fs = []`
  >- (`f.if_fn = site.site_caller /\ f.if_state.vs_current_bb = site.site_block.bb_label ==>
        f.if_state.vs_inst_idx <> site.site_index` by
        (strip_tac >>
         `ALL_DISTINCT (fn_labels f.if_fn)` by fs[wf_function_def] >>
         drule_all active_inst_block_lookup >> strip_tac >>
         qpat_assum `inl_site_layout _ _ _ _ _ _`
           (strip_assume_tac o BETA_RULE o PURE_REWRITE_RULE [inl_site_layout_def, LET_THM]) >>
         CCONTR_TAC >> gvs[MEM]) >>
      `a.ia_inst = i` by
        (mp_tac (SPEC_ALL inl_site_uncloned_inst) >> fs[MEM]) >>
      `f.if_var = I` by fs[inl_site_frame_position_def] >>
      simp[] >>
      `(\op. case op of Label l => Label l | _ => inl_map_operand I op) = I` by
        (simp[FUN_EQ_THM] >> Cases >> simp[inl_map_operand_def]) >>
      simp[]) >>
  Cases_on `fs` >> fs[] >>
  `f.if_fn = site.site_callee /\ a.ia_fn = site.site_target /\
    f.if_var = STRCAT site.site_prefix /\
    inl_clone_pc site.site_prefix f.if_state a.ia_state` by fs[inl_site_frame_position_def] >>
  `ALL_DISTINCT (fn_labels f.if_fn) /\ ALL_DISTINCT (fn_labels a.ia_fn) /\
   active_inst a.ia_fn a.ia_inst a.ia_state` by
    metis_tac[wf_function_def, inl_site_position_wf, inl_at_activation_def, execution_prefix_active] >>
  mp_tac (Q.INST [`inst` |-> `i`, `fn` |-> `f.if_fn`, `s` |-> `f.if_state`]
    (SPEC_ALL active_inst_block_lookup)) >> simp[] >> strip_tac >>
  mp_tac (Q.INST [`inst` |-> `i`, `l` |-> `f.if_state.vs_current_bb`,
      `k` |-> `f.if_state.vs_inst_idx`] (SPEC_ALL inl_site_layout_clone_inst)) >>
  impl_tac >- simp[] >> strip_tac >>
  `active_inst a.ia_fn j a.ia_state` by
    (irule contextCodegenRelPropsTheory.lookup_instruction_active >>
     fs[inl_clone_pc_def] >> metis_tac[]) >>
  `a.ia_inst = j` by metis_tac[active_inst_block_lookup, optionTheory.SOME_11] >>
  fs[inline_inst_fields_def, clone_instruction_def, MAP_EQ_f, EVERY_MEM] >>
  rpt strip_tac >> Cases_on `op` >>
  simp[clone_operand_def, inl_map_operand_def] >> metis_tac[]
QED

Triviality inl_active_terminator_layout:
  wf_function fn /\ active_inst fn i s /\ is_terminator i.inst_opcode ==>
  ?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
       MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb /\
       LAST bb.bb_instructions = i /\ bb.bb_instructions <> [] /\
       s.vs_inst_idx = PRE (LENGTH bb.bb_instructions) /\
       (!l. MEM (Label l) i.inst_operands ==> MEM l (fn_labels fn))
Proof
  strip_tac >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  drule_all active_inst_block_lookup >> strip_tac >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `bb_well_formed bb` by fs[wf_function_def] >>
  `s.vs_inst_idx = PRE (LENGTH bb.bb_instructions)` by
    (fs[bb_well_formed_def, get_instruction_def, AllCaseEqs()] >> metis_tac[]) >>
  `LAST bb.bb_instructions = i /\ bb.bb_instructions <> []` by
    gvs[bb_well_formed_def, get_instruction_def, AllCaseEqs(), LAST_EL] >>
  qexists_tac `bb` >> simp[] >>
  rpt strip_tac >>
  `MEM l (bb_succs bb)` by
    (Cases_on `bb.bb_instructions` >> fs[bb_succs_def, get_successors_def, MEM_MAP, MEM_FILTER] >>
     qexists_tac `SOME l` >> simp[] >>
     qexists_tac `Label l` >> simp[get_label_def]) >>
  fs[wf_function_def, fn_succs_closed_def] >> metis_tac[]
QED

Theorem inl_site_branch_jump:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  taint_ok fn tn i s /\ is_terminator i.inst_opcode /\
  step_inst fuel C i s = OK sp ==>
  ?l tp.
    sp = jump_to l s /\ step_inst_base a.ia_inst a.ia_state = OK tp /\
    tp = jump_to (if fs = [] then l else STRCAT site.site_prefix l) a.ia_state /\
    is_terminator a.ia_inst.inst_opcode /\
    inl_R lo D tn sites dyn (inl_site_clone_ids site)
      ((f with if_state := sp)::fs) tp
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
  drule_all inl_site_reachable_source >> strip_tac >>
  drule_all inl_active_ordinary_shape >> strip_tac >>
  `MEM i.inst_opcode [JMP; JNZ]` by
    (drule_all step_inst_ok_terminator_jump >>
     fs[inst_shape_ok_def, MEM]) >>
  `step_inst_base i s = OK sp` by
    (`i.inst_opcode <> INVOKE` by fs[MEM] >> fs[step_inst_non_invoke]) >>
  `EVERY (\op. !l. op = Label l ==> MEM l (fn_labels fn)) i.inst_operands` by
    (drule_all inl_active_terminator_layout >> simp[EVERY_MEM] >> metis_tac[]) >>
  mp_tac (SPEC_ALL inl_site_branch_fetch) >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  qabbrev_tac `ren = \l. if fs = [] then l else STRCAT site.site_prefix l` >>
  `?l. (i.inst_opcode = JMP /\ i.inst_operands = [Label l] /\
         a.ia_inst.inst_operands = [Label (ren l)] \/
       i.inst_opcode = JNZ /\ ?sc tc m x.
         i.inst_operands = [sc; Label l; Label m] /\
         a.ia_inst.inst_operands = [tc; Label (ren l); Label (ren m)] /\
         eval_operand sc s = SOME x /\ eval_operand tc a.ia_state = SOME x)` by
    (Cases_on `i.inst_opcode = JMP`
     >- (qpat_x_assum `step_inst_base i s = OK sp` mp_tac >>
         simp[step_inst_base_opcode_eqs, AllCaseEqs(), Abbr`ren`] >> metis_tac[]) >>
     `i.inst_opcode = JNZ` by fs[MEM] >>
     `?sc l m x. i.inst_operands = [sc; Label l; Label m] /\
        eval_operand sc s = SOME x` by
       (qpat_x_assum `step_inst_base i s = OK sp` mp_tac >>
        simp[ASSUME ``i.inst_opcode = JNZ``, step_inst_base_opcode_eqs, AllCaseEqs()] >>
        metis_tac[]) >>
     pop_assum strip_assume_tac >>
     `~is_label_operand sc` by fs[inst_shape_ok_def, label_positions_ok_def] >>
     `a.ia_inst.inst_operands = [inl_map_operand f.if_var sc; Label (ren l); Label (ren m)]` by
       (Cases_on `sc` >> gvs[Abbr`ren`, is_label_operand_def]) >>
     `op_taint tn sc = {}` by
       (mp_tac ((INST_TYPE [alpha |-> ``:ir_function``]
          lowerDloadReachableDisciplineTheory.ld_taint_operand_clean)
          |> Q.INST [`op` |-> `sc`]) >> simp[]) >>
     mp_tac (Q.INST [`op` |-> `sc`] (SPEC_ALL inl_site_scalar_at)) >>
     impl_tac >- simp[MEM, pointerConfinedDefsTheory.is_pointer_preserving_op_def,
                      memLocDefsTheory.mem_read_ops_def, memLocDefsTheory.mem_write_ops_def] >>
     strip_tac >>
     `y = x` by metis_tac[frameRelocationGuardedValuesTheory.word_agree_except_empty] >>
     metis_tac[]) >>
  mp_tac (Q.INST [`t` |-> `a.ia_state`, `j` |-> `a.ia_inst`, `s'` |-> `sp`,
    `rename` |-> `ren`, `rest` |-> `fs`, `clone_ids` |-> `inl_site_clone_ids site`]
    (Q.INST [`a` |-> `l`] (SPEC_ALL inl_branch_step))) >>
  impl_tac >- simp[] >> strip_tac >>
  `is_terminator a.ia_inst.inst_opcode` by fs[MEM, is_terminator_def] >>
  fs[Abbr`ren`] >> metis_tac[]
QED

Triviality inl_site_phi_format:
  inliner_shape_ok C /\ MEM fn (reachable_ctx C).ctx_functions /\
  MEM bb fn.fn_blocks ==>
  EVERY (\j. MEM j (fn_insts fn) /\
    (j.inst_opcode = PHI ==> phi_well_formed j.inst_operands /\
      EVERY (\op. !l. op = Label l ==> MEM l (fn_labels fn)) j.inst_operands))
    bb.bb_instructions
Proof
  strip_tac >>
  `fn_inst_wf fn` by
    fs[inliner_shape_ok_def, LET_THM, o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM] >>
  simp[EVERY_MEM] >> gen_tac >> strip_tac >>
  `MEM j (fn_insts fn)` by
    metis_tac[fn_insts_def, MEM_fn_insts_blocks] >>
  `inst_wf j` by metis_tac[fn_inst_wf_def] >>
  simp[] >> strip_tac >>
  fs[inst_wf_def, inliner_shape_ok_def, LET_THM, EVERY_MEM] >> metis_tac[]
QED

Triviality inl_site_phi_split_bound:
  inl_site_layout C C' id ist ist' site ==>
  phi_prefix_length site.site_block.bb_instructions <= site.site_index
Proof
  simp_tac (srw_ss()) [inl_site_layout_def, LET_THM] >> strip_tac >>
  CCONTR_TAC >> qpat_x_assum `get_instruction _ _ = SOME _` mp_tac >>
  simp[get_instruction_def, AllCaseEqs()] >> strip_tac >>
  `site.site_index < phi_prefix_length site.site_block.bb_instructions` by decide_tac >>
  drule phi_prefix_length_el_phi >> gvs[]
QED

Triviality inl_unchanged_block:
  inl_R lo D tn sites dyn clone_ids [f] t /\ f.if_var = I /\
  f.if_state.vs_current_bb = t.vs_current_bb /\
  f.if_state.vs_prev_bb = SOME pred /\ t.vs_prev_bb = SOME pred /\
  MEM pred (fn_labels f.if_fn) /\ ~MEM "code_end" (fn_labels f.if_fn) /\
  (!w x. lookup_var w f.if_state = SOME x /\ retpc_var f.if_fn w ==>
         ?y. lookup_var w t = SOME y) /\
  lookup_block f.if_state.vs_current_bb f.if_fn.fn_blocks = SOME bb /\
  EVERY (\j. MEM j (fn_insts f.if_fn) /\
    (j.inst_opcode = PHI ==> phi_well_formed j.inst_operands /\
      EVERY (\op. !l. op = Label l ==> MEM l (fn_labels f.if_fn)) j.inst_operands))
    bb.bb_instructions /\
  eval_phis f.if_state bb.bb_instructions = OK post ==>
  ?target.
    enters_block f.if_fn t target /\
    target.vs_current_bb = f.if_state.vs_current_bb /\
    target.vs_inst_idx = phi_prefix_length bb.bb_instructions /\
    inl_R lo D tn sites dyn clone_ids
      [f with <|if_state := post with vs_inst_idx := phi_prefix_length bb.bb_instructions;
         if_occ := phis_prov f.if_state.vs_prev_bb f.if_occ bb.bb_instructions;
         if_prov := phis_prov f.if_state.vs_prev_bb f.if_prov bb.bb_instructions;
         if_tvar := phis_taint f.if_state.vs_prev_bb
           (tn with t_var := f.if_tvar) bb.bb_instructions|>] target
Proof
  strip_tac >>
  mp_tac (Q.INST [`prev` |-> `pred`, `repair` |-> `F`, `fresh` |-> `"code_end"`,
    `labels` |-> `fn_labels f.if_fn`, `instrs` |-> `bb.bb_instructions`,
    `tinstrs` |-> `bb.bb_instructions`] (SPEC_ALL inl_caller_phis)) >>
  impl_tac >- simp[ETA_THM] >> strip_tac >>
  `lookup_block t.vs_current_bb f.if_fn.fn_blocks = SOME bb` by metis_tac[] >>
  drule_all inl_entered_phis >>
  disch_then (qspec_then `phi_prefix_length bb.bb_instructions`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [])) >>
  `target.vs_current_bb = t.vs_current_bb` by
    metis_tac[eval_phis_preserves_current_bb] >>
  qexists_tac `target with vs_inst_idx := phi_prefix_length bb.bb_instructions` >>
  gvs[]
QED


Triviality inl_phi_available:
  inl_available ren s t /\ eval_phis s xs = OK sp /\ eval_phis t ys = OK tp /\
  MAP (\i. i.inst_outputs) (TAKE (phi_prefix_length ys) ys) =
    MAP (\i. MAP ren i.inst_outputs) (TAKE (phi_prefix_length xs) xs) ==>
  inl_available ren (sp with vs_inst_idx := k) (tp with vs_inst_idx := m)
Proof
  strip_tac >>
  `sp.vs_labels = tp.vs_labels` by
    metis_tac[inl_available_def, venomExecPropsTheory.eval_phis_preserves_labels] >>
  simp[inl_available_def, lookup_var_def, FLOOKUP_DEF] >>
  gen_tac >> strip_tac >>
  Cases_on `v IN FDOM s.vs_vars`
  >- (`ren v IN FDOM t.vs_vars` by
        (fs[inl_available_def, lookup_var_def, FLOOKUP_DEF] >> metis_tac[]) >>
      drule eval_phis_vars_grow >>
      qpat_assum `eval_phis t ys = OK tp`
        (assume_tac o MATCH_MP eval_phis_vars_grow) >>
      fs[SUBSET_DEF]) >>
  `?i. MEM i (TAKE (phi_prefix_length xs) xs) /\ MEM v i.inst_outputs` by
    (CCONTR_TAC >> fs[] >>
     `eval_phis s (TAKE (phi_prefix_length xs) xs) = OK sp` by
       metis_tac[scfg_eval_phis_take_prefix] >>
     mp_tac (Q.INST [`x` |-> `v`, `insts` |-> `TAKE (phi_prefix_length xs) xs`,
       `s'` |-> `sp`] (SPEC_ALL eval_phis_flookup_not_phi_output)) >>
     gvs[FLOOKUP_DEF] >> metis_tac[]) >>
  `MEM (MAP ren i.inst_outputs)
      (MAP (\j. j.inst_outputs) (TAKE (phi_prefix_length ys) ys))` by
    (qpat_assum `MAP _ _ = MAP _ _` (fn th => PURE_REWRITE_TAC [th]) >>
     simp[MEM_MAP] >> metis_tac[]) >>
  fs[MEM_MAP] >>
  irule (SPEC_ALL eval_phis_outputs_in_fdom_mem) >>
  qexistsl_tac [`j`, `ys`, `t`] >>
  qpat_x_assum `MAP ren i.inst_outputs = j.inst_outputs`
    (fn th => PURE_REWRITE_TAC [GSYM th]) >>
  simp[MEM_MAP] >> metis_tac[]
QED

Triviality inl_phi_output_map:
  MAP inline_inst_fields ys = MAP (inline_inst_fields o rewrite) xs /\
  (!i. (rewrite i).inst_outputs = MAP ren i.inst_outputs) ==>
  MAP (\i. i.inst_outputs) ys = MAP (\i. MAP ren i.inst_outputs) xs
Proof
  strip_tac >>
  qpat_x_assum `MAP _ ys = _` (mp_tac o Q.AP_TERM `MAP (\p. SND (SND p))`) >>
  simp[MAP_MAP_o, combinTheory.o_DEF, inline_inst_fields_def]
QED

Triviality inl_entered_available:
  inl_available ren sp tp /\ eval_phis sp bb.bb_instructions = OK post /\
  lookup_block tp.vs_current_bb fn.fn_blocks = SOME tb /\
  enters_block fn tp target /\
  MAP (\i. i.inst_outputs) (TAKE (phi_prefix_length tb.bb_instructions) tb.bb_instructions) =
    MAP (\i. MAP ren i.inst_outputs) (TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions) ==>
  inl_available ren (post with vs_inst_idx := k) target
Proof
  strip_tac >> gvs[enters_block_def] >>
  irule (SPEC_ALL inl_phi_available) >>
  rpt (goal_assum drule)
QED

Triviality inl_site_block_entry:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\ vs.vs_vars = FEMPTY /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  is_terminator i.inst_opcode /\ step_inst_base i s = OK sp /\ ~sp.vs_halted /\
  sp = jump_to l s /\
  tp = jump_to (if fs = [] then l else STRCAT site.site_prefix l) a.ia_state /\
  inl_R lo D tn sites dyn (inl_site_clone_ids site) ((f with if_state := sp)::fs) tp /\
  enters_block fn sp s1 ==>
  ?target.
    enters_block a.ia_fn tp target /\
    inl_available f.if_var s1 target /\
    inl_site_frame_position site (f with if_state := s1) fs (a with ia_state := target) /\
    inl_R lo D (entry_taint_vars fn sp tn) sites dyn (inl_site_clone_ids site)
      ((f with <|if_state := s1; if_occ := entry_prov fn sp H;
         if_prov := entry_prov fn sp G; if_tvar := (entry_taint_vars fn sp tn).t_var|>)::fs)
      target
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
  drule_all inl_site_reachable_source >> strip_tac >>
  `wf_function fn /\ fn_shape_ok fn` by fs[o1_fn_shape_def] >>
  qpat_x_assum `enters_block fn sp s1`
    (strip_assume_tac o PURE_REWRITE_RULE [enters_block_def]) >>
  rename1 `eval_phis sp bb.bb_instructions = OK post` >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = sp.vs_current_bb` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  drule_all inl_site_phi_format >> strip_tac >>
  qabbrev_tac `g = f with if_state := sp` >>
  `g.if_fn = fn /\ g.if_state = sp /\ g.if_var = f.if_var /\
    g.if_occ = H /\ g.if_prov = G /\ g.if_tvar = tn.t_var` by simp[Abbr`g`] >>
  `inl_available f.if_var sp tp` by
    (gvs[inl_available_def, lookup_var_def, jump_to_def]) >>
  `!w x. lookup_var w sp = SOME x ==> ?y. lookup_var (f.if_var w) tp = SOME y` by
    (fs[inl_available_def, optionTheory.IS_SOME_EQ_NOT_NONE] >>
     metis_tac[optionTheory.option_CASES]) >>
  `MEM s.vs_current_bb (fn_labels fn)` by
    (drule_all inl_active_terminator_layout >> strip_tac >>
     simp[fn_labels_def, MEM_MAP] >> metis_tac[]) >>
  `sp.vs_prev_bb = SOME s.vs_current_bb /\ sp.vs_current_bb = l` by
    simp[jump_to_def] >>
  `tn with t_var := g.if_tvar = tn` by simp[taint_component_equality] >>
  simp_tac (srw_ss()) [entry_prov_def, entry_taint_vars_def] >>
  `!st. inl_R lo D tn sites dyn (inl_site_clone_ids site)
       ((f with <|if_state := post with vs_inst_idx := phi_prefix_length bb.bb_instructions;
                 if_occ := phis_prov sp.vs_prev_bb H bb.bb_instructions;
                 if_prov := phis_prov sp.vs_prev_bb G bb.bb_instructions;
                 if_tvar := phis_taint sp.vs_prev_bb tn bb.bb_instructions|>)::fs) st ==>
       inl_R lo D (tn with t_var := phis_taint sp.vs_prev_bb tn bb.bb_instructions)
         sites dyn (inl_site_clone_ids site)
       ((f with <|if_state := post with vs_inst_idx := phi_prefix_length bb.bb_instructions;
                 if_occ := phis_prov sp.vs_prev_bb H bb.bb_instructions;
                 if_prov := phis_prov sp.vs_prev_bb G bb.bb_instructions;
                 if_tvar := phis_taint sp.vs_prev_bb tn bb.bb_instructions|>)::fs) st` by
    metis_tac[inl_R_update_tvar] >>
  Cases_on `fs = []`
  >- (Cases_on `fn = site.site_caller`
      >- (qpat_assum `inl_site_layout _ _ _ _ _ _`
            (strip_assume_tac o BETA_RULE o PURE_REWRITE_RULE [inl_site_layout_def, LET_THM]) >>
          `f.if_var = I /\ a.ia_fn = site.site_target /\
           inl_caller_pc site.site_block.bb_label site.site_index site.site_return s a.ia_state` by
            (`f.if_fn = site.site_caller` by metis_tac[] >>
             qpat_x_assum `inl_site_frame_position site f _ a` mp_tac >>
             ASM_REWRITE_TAC [inl_site_frame_position_def] >> simp[]) >>
          `tp.vs_prev_bb =
            SOME (if s.vs_current_bb = site.site_block.bb_label then site.site_return
                  else s.vs_current_bb)` by
            (`s.vs_current_bb = site.site_block.bb_label ==> site.site_index < s.vs_inst_idx` by
               (strip_tac >> drule_all inl_active_terminator_layout >> strip_tac >>
                `bb' = site.site_block` by metis_tac[optionTheory.SOME_11] >>
                gvs[] >> decide_tac) >>
             simp[jump_to_def, inl_caller_pc_def, LET_THM] >> fs[inl_caller_pc_def, LET_THM] >>
             metis_tac[]) >>
          `s.vs_current_bb = site.site_block.bb_label ==>
            MEM bb.bb_label (bb_succs <|bb_label := site.site_return;
              bb_instructions := DROP (SUC site.site_index) site.site_block.bb_instructions|>)` by
            (strip_tac >> drule_all inl_active_terminator_layout >> strip_tac >>
             `bb' = site.site_block` by metis_tac[optionTheory.SOME_11] >>
             `MEM sp.vs_current_bb (get_successors i)` by metis_tac[step_inst_base_term_succs] >>
             `LAST site.site_block.bb_instructions = i /\ site.site_block.bb_instructions <> []` by
               metis_tac[] >>
             `MEM sp.vs_current_bb (bb_succs site.site_block)` by
               (qpat_x_assum `MEM sp.vs_current_bb (get_successors i)` mp_tac >>
                Cases_on `site.site_block.bb_instructions` >> gvs[bb_succs_def]) >>
             metis_tac[inline_return_succs, ADD1]) >>
          `l = site.site_block.bb_label ==> phi_prefix_length bb.bb_instructions <= site.site_index` by
            (strip_tac >> `bb = site.site_block` by metis_tac[optionTheory.SOME_11] >>
             metis_tac[inl_site_phi_split_bound]) >>
          mp_tac (Q.INST [`f` |-> `g`, `t` |-> `tp`, `caller` |-> `site.site_caller`,
             `callee` |-> `site.site_callee`, `source` |-> `site.site_block`,
             `site_id` |-> `id`, `i` |-> `site.site_index`, `r` |-> `site.site_return`,
             `lbl` |-> `l`, `pred` |-> `s.vs_current_bb`, `fn'` |-> `site.site_target`,
             `clone_ids` |-> `inl_site_clone_ids site`] (SPEC_ALL inl_site_caller_block)) >>
          impl_tac
          >- (gvs[jump_to_def] >> metis_tac[]) >>
          strip_tac >>
          mp_tac (Q.INST [`caller` |-> `site.site_caller`, `callee` |-> `site.site_callee`,
             `source` |-> `site.site_block`, `site_id` |-> `id`, `i` |-> `site.site_index`,
             `r` |-> `site.site_return`, `lbl` |-> `l`, `fn'` |-> `site.site_target`]
             (SPEC_ALL inl_site_caller_phi_prefix)) >>
          impl_tac >- gvs[] >> strip_tac >>
          `tp.vs_current_bb = l` by simp[jump_to_def] >>
          `inl_available f.if_var s1 target` by
            (qpat_x_assum `s1 = _` SUBST1_TAC >>
             irule (SPEC_ALL inl_entered_available) >>
             qexistsl_tac [`bb`, `a.ia_fn`, `sp`, `tb`, `tp`] >>
             gvs[] >>
             qpat_x_assum `MAP inline_inst_fields _ = _`
               (mp_tac o Q.AP_TERM `MAP (\p. SND (SND p))`) >>
             simp[COND_RAND, MAP_MAP_o, combinTheory.o_DEF,
                  inline_inst_fields_def, subst_label_inst_def]) >>
          qexists_tac `target` >>
          gvs[inl_site_frame_position_def, Abbr`g`] >> metis_tac[]) >>
      `f.if_var = I /\ a.ia_fn = fn /\ s.vs_current_bb = a.ia_state.vs_current_bb` by
        (`f.if_fn <> site.site_caller` by metis_tac[] >>
         qpat_x_assum `inl_site_frame_position site f _ a` mp_tac >>
         ASM_REWRITE_TAC [inl_site_frame_position_def] >> metis_tac[]) >>
      `~MEM "code_end" (fn_labels fn)` by
        (fs[fn_shape_ok_def, fn_labels_def, EVERY_MEM, MEM_MAP] >>
         metis_tac[reserved_label_def]) >>
      mp_tac (Q.INST [`f` |-> `g`, `t` |-> `tp`, `pred` |-> `s.vs_current_bb`,
        `clone_ids` |-> `inl_site_clone_ids site`] (SPEC_ALL inl_unchanged_block)) >>
      impl_tac >- (gvs[jump_to_def] >> metis_tac[]) >>
      strip_tac >>
      `tp.vs_current_bb = l` by simp[jump_to_def] >>
      `inl_available f.if_var s1 target` by
        (qpat_x_assum `s1 = _` SUBST1_TAC >>
         irule (SPEC_ALL inl_entered_available) >>
         qexistsl_tac [`bb`, `a.ia_fn`, `sp`, `bb`, `tp`] >>
         gvs[MAP_ID]) >>
      qexists_tac `target` >>
      gvs[inl_site_frame_position_def, Abbr`g`] >>
      metis_tac[eval_phis_preserves_current_bb]) >>
  Cases_on `fs` >> fs[] >>
  rename1 `inl_site_frame_position site f (saved::rest) a` >>
  `rest = [] /\ fn = site.site_callee /\ a.ia_fn = site.site_target /\
    f.if_var = STRCAT site.site_prefix /\ inl_clone_pc site.site_prefix s a.ia_state` by
    gvs[inl_site_frame_position_def] >>
  `!u v. u IN FDOM saved.if_state.vs_vars ==> saved.if_var u <> STRCAT site.site_prefix v` by
    (rpt strip_tac >>
     `inl_vars_owned saved.if_fn saved.if_state` by
       (drule occ_frame_reachable_projection >> strip_tac >>
        drule inl_reachable_vars_owned >> simp[] >>
        fs[inl_saved_frame_def] >> metis_tac[]) >>
     drule_all inl_site_clone_namespace >> simp[]) >>
  qpat_assum `inl_site_layout _ _ _ _ _ _`
    (strip_assume_tac o BETA_RULE o PURE_REWRITE_RULE [inl_site_layout_def, LET_THM]) >>
  `MEM l (fn_labels fn) /\ bb.bb_instructions <> []` by
    (fs[fn_labels_def, MEM_MAP, wf_function_def, bb_well_formed_def] >> metis_tac[]) >>
  mp_tac (Q.INST [`f` |-> `g`, `t` |-> `tp`, `cb` |-> `bb`,
    `caller` |-> `site.site_caller`, `callee` |-> `site.site_callee`,
    `source` |-> `site.site_block`, `site_id` |-> `id`, `i` |-> `site.site_index`,
    `r` |-> `site.site_return`, `p` |-> `site.site_prefix`, `lbl` |-> `l`,
    `pred` |-> `s.vs_current_bb`, `fn'` |-> `site.site_target`,
    `rest` |-> `[saved]`, `clone_ids` |-> `inl_site_clone_ids site`]
    (SPEC_ALL inl_site_clone_block)) >>
  impl_tac
  >- (gvs[inl_clone_pc_def, jump_to_def, get_instruction_def, AllCaseEqs()] >>
      rpt conj_tac >> metis_tac[]) >>
  strip_tac >>
  mp_tac (Q.INST [`cb` |-> `bb`, `caller` |-> `site.site_caller`,
    `callee` |-> `site.site_callee`, `source` |-> `site.site_block`,
    `site_id` |-> `id`, `i` |-> `site.site_index`, `r` |-> `site.site_return`,
    `p` |-> `site.site_prefix`, `lbl` |-> `l`, `fn'` |-> `site.site_target`]
    (SPEC_ALL inl_site_clone_phi_prefix)) >>
  impl_tac >- (gvs[get_instruction_def, AllCaseEqs()] >> metis_tac[]) >>
  strip_tac >>
  `tp.vs_current_bb = STRCAT site.site_prefix l` by simp[jump_to_def] >>
  `inl_available f.if_var s1 target` by
    (qpat_x_assum `s1 = _` SUBST1_TAC >>
     irule (SPEC_ALL inl_entered_available) >>
     qexistsl_tac [`bb`, `a.ia_fn`, `sp`, `tb`, `tp`] >>
     gvs[] >>
     irule (SPEC_ALL inl_phi_output_map) >>
     qexists_tac `clone_instruction (inline_prefix ist.is_inline_count) (fn_labels site.site_callee)` >>
     simp[clone_instruction_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[]) >>
  qexists_tac `target` >>
  simp[inl_site_frame_position_def, Abbr`g`] >>
  fs[inl_site_frame_position_def] >> metis_tac[]
QED



Triviality inl_entered_nonphi:
  wf_function fn /\ enters_block fn sp s' /\ active_inst fn next s' ==>
  next.inst_opcode <> PHI
Proof
  strip_tac >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  drule_all active_inst_block_lookup >> strip_tac >>
  gvs[enters_block_def] >>
  `s_phi.vs_current_bb = sp.vs_current_bb` by
    metis_tac[eval_phis_preserves_current_bb] >>
  gvs[] >>
  `bb_well_formed bb` by metis_tac[wf_function_bb_well_formed, lookup_block_MEM] >>
  `EVERY (\i. i.inst_opcode <> PHI)
    (DROP (phi_prefix_length bb.bb_instructions) bb.bb_instructions)` by
    (irule simplifyCfgFixupStaticTheory.scfg_phi_suffix_nonphi >> fs[bb_well_formed_def]) >>
  fs[get_instruction_def, EVERY_EL, AllCaseEqs()] >>
  qpat_x_assum `!k. k < LENGTH _ - _ ==> _` (qspec_then `0` mp_tac) >>
  simp[LENGTH_DROP, EL_DROP]
QED

Triviality inl_jump_entry_fields:
  enters_block fn (jump_to l s) u ==>
  u.vs_labels = s.vs_labels /\ u.vs_params = s.vs_params /\
  u.vs_fmp = s.vs_fmp /\ FDOM s.vs_vars SUBSET FDOM u.vs_vars
Proof
  simp[enters_block_def, jump_to_def] >> strip_tac >> gvs[] >>
  drule eval_phis_vars_grow >>
  drule eval_phis_only_updates_vs_vars >>
  disch_then (fn th => once_rewrite_tac[th]) >> simp[]
QED

Theorem inl_site_block_next:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\ vs.vs_vars = FEMPTY /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  taint_ok fn tn i s /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginBlock fuel sp)) q ==>
  ?f' b. inl_site_boundary vs C C' lo D site q
    n owner U B HP (entry_prov fn sp H) f' fs b suspended sites dyn /\
    ~inl_cut_tail fn f'.if_state
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_x_assum `joint_transition _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [joint_transition_block_iff]) >>
  drule_all inl_site_branch_jump >> strip_tac >>
  `i.inst_opcode <> INVOKE /\ a.ia_inst.inst_opcode <> INVOKE` by
    metis_tac[is_terminator_def] >>
  `step_inst_base i s = OK sp` by fs[step_inst_non_invoke] >>
  drule_all inl_site_block_entry >> strip_tac >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
  drule_all inl_site_reachable_source >> strip_tac >>
  `wf_function fn` by fs[o1_fn_shape_def] >>
  rename1 `active_inst fn next s1` >>
  `next.inst_opcode <> PHI` by metis_tac[inl_entered_nonphi] >>
  qabbrev_tac `g = f with if_state := s1` >>
  qabbrev_tac `b0 = a with ia_state := target` >>
  `inl_site_frame_position site g fs b0 /\ wf_function g.if_fn /\
    active_inst g.if_fn next g.if_state` by simp[Abbr`g`, Abbr`b0`] >>
  `?j. active_inst b0.ia_fn j b0.ia_state` by metis_tac[inl_site_layout_active] >>
  pop_assum strip_assume_tac >>
  `inl_at_activation vs C' (b0 with ia_inst := j)` by
    (fs[inl_at_activation_def, Abbr`b0`] >>
     irule execution_prefix_block >>
     conj_tac >- simp[] >>
     qexistsl_tac [`0`, `a.ia_inst`, `tp`, `a.ia_state`] >>
     `~a.ia_state.vs_halted` by
       (qpat_assum `inl_R _ _ _ _ _ _ (f::fs) a.ia_state`
          (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_R_def, LET_THM]) >>
        metis_tac[]) >>
     simp[step_inst_non_invoke] >>
     gvs[jump_to_def] >> metis_tac[execution_prefix_active]) >>
  `s1.vs_params = s.vs_params /\ target.vs_params = a.ia_state.vs_params /\
    s1.vs_fmp = s.vs_fmp /\ target.vs_fmp = a.ia_state.vs_fmp /\
    target.vs_labels = a.ia_state.vs_labels /\ FDOM a.ia_state.vs_vars SUBSET FDOM target.vs_vars` by
    (qpat_assum `enters_block fn sp s1` (strip_assume_tac o MATCH_MP
       (REWRITE_RULE [GSYM (ASSUME ``sp = jump_to l s``)] inl_jump_entry_fields)) >>
     qpat_assum `enters_block a.ia_fn tp target` mp_tac >>
     qpat_assum `tp = _` (fn th => PURE_REWRITE_TAC [th]) >>
     disch_then (strip_assume_tac o MATCH_MP inl_jump_entry_fields) >> simp[]) >>
  `EVERY (\p. inl_available p.if_var p.if_state target) fs` by
    (fs[EVERY_MEM, inl_available_def, lookup_var_def, FLOOKUP_DEF, SUBSET_DEF] >>
     metis_tac[]) >>
  `occ_frame_reachable vs C stk PG (entry_prov fn sp G) (entry_taint_vars fn sp tn)
    fn next s1 n owner U B HP (entry_prov fn sp H)` by
    (irule occ_frame_reachable_block >> metis_tac[]) >>
  qexistsl_tac [`g with <|if_occ := entry_prov fn sp H; if_prov := entry_prov fn sp G;
     if_tvar := (entry_taint_vars fn sp tn).t_var|>`, `b0 with ia_inst := j`] >>
  simp[inl_site_boundary_def, Abbr`g`, Abbr`b0`] >>
  `~inl_cut_tail fn s1` by metis_tac[inl_cut_tail_entry] >>
  `inl_dynamic_geometry (dyn_floor C vs) dyn s1 target` by
    (qpat_x_assum `inl_dynamic_geometry _ dyn s _` mp_tac >>
     ASM_REWRITE_TAC [inl_dynamic_geometry_def]) >>
  `inl_site_frame_position site
    (f with <|if_state := s1; if_occ := entry_prov fn sp H; if_prov := entry_prov fn sp G;
       if_tvar := (entry_taint_vars fn sp tn).t_var|>) fs
    (a with <|ia_state := target; ia_inst := j|>)` by
    (qpat_assum `inl_site_frame_position site (f with if_state := s1) fs (a with ia_state := target)`
       mp_tac >> Cases_on `fs` >>
     simp_tac (srw_ss()) [inl_site_frame_position_def]) >>
  qpat_x_assum `sp = jump_to l s` SUBST_ALL_TAC >>
  simp[] >>
  Cases_on `fs` >> fs[]
  >- (irule inl_saved_activations_step >> qexistsl_tac [`a`, `dyn`, `sites`] >> simp[]) >>
  Cases_on `t` >> fs[] >>
  rpt (goal_assum drule) >>
  irule inl_saved_activations_step >> qexistsl_tac [`a`, `dyn`, `sites`] >> simp[]
QED

Triviality inl_active_off_site:
  inl_site_layout C C' id ist ist' site /\ wf_function fn /\
  active_inst fn i s /\ i.inst_opcode <> INVOKE /\
  fn = site.site_caller /\ s.vs_current_bb = site.site_block.bb_label ==>
  s.vs_inst_idx <> site.site_index
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_x_assum `inl_site_layout _ _ _ _ _ _`
    (strip_assume_tac o BETA_RULE o PURE_REWRITE_RULE [inl_site_layout_def, LET_THM]) >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  drule_all active_inst_block_lookup >> strip_tac >>
  `bb = site.site_block` by metis_tac[optionTheory.SOME_11] >>
  CCONTR_TAC >> gs[]
QED

Theorem inl_site_retained_param_next:
  inliner_shape_ok C /\ inl_site_layout C C' id ist ist' site /\ vs.vs_vars = FEMPTY /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f [] a suspended sites dyn /\
  ~inl_cut_tail fn s /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginOrdinary fuel sp)) q /\
  MEM i.inst_opcode [PARAM; RETPC_PARAM] ==>
  ?b. inl_site_boundary vs C C' lo D site q n owner U B HP (occurrence_step owner HP H i sp)
       (f with <|if_state := sp with vs_inst_idx := SUC s.vs_inst_idx;
         if_tvar := (step_taint i s sp tn).t_var;
         if_prov := step_prov PG G i sp; if_occ := occurrence_step owner HP H i sp|>)
       [] b suspended sites dyn /\
      ~inl_cut_tail fn (sp with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  mp_tac (Q.INST [`fs` |-> `[] : inl_frame list`] (SPEC_ALL inl_site_effect_next)) >>
  impl_tac >- (
    asm_rewrite_tac[] >> conj_tac >- fs[MEM] >>
    conj_tac >- fs[MEM] >> disch_tac >>
    qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
      (strip_assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
    drule_all inl_site_reachable_source >> strip_tac >>
    drule_all inl_active_ordinary_shape >> strip_tac >>
    `f.if_var = I` by fs[inl_site_frame_position_def] >>
    `a.ia_inst = i` by
      (mp_tac (SPEC_ALL inl_site_uncloned_inst) >> impl_tac
       >- (asm_rewrite_tac[] >> conj_tac >- fs[MEM] >>
           strip_tac >> mp_tac (SPEC_ALL inl_active_off_site) >> fs[MEM]) >> simp[]) >>
    `inl_map_operand I = I` by (simp[FUN_EQ_THM] >> Cases >> simp[inl_map_operand_def]) >>
    asm_simp_tac (srw_ss()) [inl_operands_mapped_def, MAP_ID] >>
    `?idx v. i.inst_operands = [Lit idx] /\ i.inst_outputs = [v]` by
      (Cases_on `i.inst_opcode = PARAM` >> fs[MEM] >>
       qpat_x_assum `inst_wf i` mp_tac >>
       asm_simp_tac (srw_ss()) [inst_wf_def, LENGTH_EQ_NUM_compute] >> metis_tac[]) >>
    mp_tac (Q.INST [`j` |-> `a.ia_inst`, `t` |-> `a.ia_state`, `s'` |-> `sp`,
      `rest` |-> `[] : inl_frame list`, `clone_ids` |-> `inl_site_clone_ids site`]
      (SPEC_ALL inl_retained_param_step)) >>
    impl_tac >- (fs[inl_effect_outputs_def, MEM, INJ_I] >>
                 simp[retpc_var_def] >> irule (cj 1 copy_phi_var_rules) >>
                 qexists_tac `i` >> simp[] >> metis_tac[active_inst_mem_fn_insts]) >>
    simp[]) >>
  simp[]
QED


Triviality inl_site_cached_alloca_size:
  inl_site_layout C C' id ist ist' site /\ wf_function f.if_fn /\
  inl_site_frame_position site f fs a /\ inl_at_activation vs C' a /\
  vs.vs_allocas = FEMPTY /\ a.ia_inst.inst_opcode = ALLOCA /\
  a.ia_inst.inst_operands = [Lit sz] /\
  FLOOKUP a.ia_state.vs_allocas a.ia_inst.inst_id = SOME (b,z) ==>
  z = w2n sz
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `wf_function a.ia_fn` by metis_tac[inl_site_position_wf] >>
  fs[inl_at_activation_def] >>
  `raw_reachable vs C' a.ia_fn a.ia_inst a.ia_state /\
    active_inst a.ia_fn a.ia_inst a.ia_state` by
    metis_tac[inl_pending_context_reachable, execution_prefix_active] >>
  drule_all inl_raw_alloca_cache >> strip_tac >>
  `fn_inst_ids_distinct a.ia_fn /\ MEM a.ia_inst (fn_insts a.ia_fn)` by
    metis_tac[wf_function_def, active_inst_mem_fn_insts] >>
  drule_all alloca_cache_literal_size >> simp[]
QED

Triviality inl_site_alloca_unpaid:
  inl_site_layout C C' id ist ist' site /\
  occ_frame_reachable vs C stk PG G tn f.if_fn i f.if_state n f.if_owner U B HP H /\
  vs.vs_allocas = FEMPTY /\ inl_site_frame_position site f fs a /\
  active_inst f.if_fn i f.if_state /\ i.inst_opcode = ALLOCA /\
  a.ia_inst.inst_id = f.if_alloca_id i.inst_id /\
  FLOOKUP f.if_state.vs_allocas i.inst_id = NONE /\
  (case fs of [] => T | [g] => ?cf stk' ofr U'.
     stk = cf::stk' /\ U = ofr::U' /\ inl_saved_frame g cf ofr | _ => F) ==>
  a.ia_inst.inst_id NOTIN inl_paid_allocas (f::fs)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `i.inst_id NOTIN FDOM f.if_state.vs_allocas` by fs[FLOOKUP_DEF] >>
  Cases_on `fs` >- fs[inl_site_frame_position_def, inl_paid_allocas_def] >>
  rename1 `inl_site_frame_position site f (g::gs) a` >>
  `gs = [] /\ f.if_fn = site.site_callee /\ f.if_alloca_id = site.site_alloca /\
    g.if_fn = site.site_caller /\ g.if_alloca_id = I` by fs[inl_site_frame_position_def] >>
  gs[] >>
  qpat_assum `inl_site_layout _ _ _ _ _ _`
    (strip_assume_tac o BETA_RULE o PURE_REWRITE_RULE [inl_site_layout_def, LET_THM]) >>
  `MEM i (fn_insts site.site_callee)` by metis_tac[active_inst_mem_fn_insts] >>
  `!aid. aid IN FDOM f.if_state.vs_allocas ==>
     ?k. MEM k (fn_insts site.site_callee) /\ k.inst_id = aid /\ k.inst_opcode = ALLOCA` by
    (rpt strip_tac >>
     `?b z. FLOOKUP f.if_state.vs_allocas aid = SOME (b,z)` by
       (fs[FLOOKUP_DEF] >> Cases_on `f.if_state.vs_allocas ' aid` >> metis_tac[]) >>
     drule_all frameAllocationHistoryTheory.occ_frame_reachable_current_allocation_syntax >>
     metis_tac[]) >>
  `!aid. aid IN FDOM g.if_state.vs_allocas ==>
     ?k. MEM k (fn_insts site.site_caller) /\ k.inst_id = aid /\ k.inst_opcode = ALLOCA` by
    (rpt strip_tac >>
     `?b z. FLOOKUP g.if_state.vs_allocas aid = SOME (b,z)` by
       (fs[FLOOKUP_DEF] >> Cases_on `g.if_state.vs_allocas ' aid` >> metis_tac[]) >>
     `MEM cf (cf::stk') /\ cf.cf_fn = site.site_caller /\
       cf.cf_state = g.if_state` by fs[inl_saved_frame_def] >>
     `FLOOKUP cf.cf_state.vs_allocas aid = SOME (b',z)` by metis_tac[] >>
     drule_all frameAllocationHistoryTheory.occ_frame_reachable_saved_allocation_syntax >>
     metis_tac[]) >>
  simp[inl_paid_allocas_cons, inl_paid_allocas_def, IN_IMAGE] >>
  conj_tac
  >- (CCONTR_TAC >> gs[] >>
      `?k. MEM k (fn_insts site.site_callee) /\ k.inst_id = x /\ k.inst_opcode = ALLOCA` by
        metis_tac[] >>
      `site.site_alloca i.inst_id = site.site_alloca k.inst_id` by metis_tac[] >>
      fs[INJ_DEF] >> metis_tac[]) >>
  strip_tac >>
  `site.site_alloca i.inst_id IN inl_site_clone_ids site` by
    (simp[inl_site_clone_ids_def, IN_IMAGE] >> metis_tac[]) >>
  `?k. MEM k (fn_insts site.site_caller) /\ k.inst_id = site.site_alloca i.inst_id /\
       k.inst_opcode = ALLOCA` by metis_tac[] >>
  fs[DISJOINT_DEF, EXTENSION] >> metis_tac[]
QED


Triviality inl_alloca_inst_shape:
  i.inst_opcode = ALLOCA /\ inst_wf i ==>
  ?sz v. i.inst_operands = [Lit sz] /\ i.inst_outputs = [v]
Proof
  strip_tac >> qpat_x_assum `inst_wf i` mp_tac >>
  ASM_SIMP_TAC (srw_ss()) [inst_wf_def, LENGTH_EQ_NUM_compute] >> metis_tac[]
QED

Triviality inl_site_erasure_update:
  ld_joint_erasure sites B ==>
  ld_joint_erasure (sites |+ (id,(b,c,z))) (B |+ (id,(b,z)))
Proof
  simp[ld_joint_erasure_def, FLOOKUP_UPDATE] >>
  rpt strip_tac >> CASE_TAC >> gvs[]
QED

Triviality inl_alloca_exec:
  i.inst_opcode = ALLOCA /\ i.inst_operands = [Lit sz] ==>
  step_inst_base i s = exec_alloca i s sz
Proof
  strip_tac >>
  PURE_REWRITE_TAC [MATCH_MP (valOf (List.find (fn th =>
    aconv (rhs (#1 (dest_imp (#2 (strip_forall (concl th)))))) ``ALLOCA``)
    (CONJUNCTS step_inst_base_opcode_eqs))) (ASSUME ``i.inst_opcode = ALLOCA``)] >>
  simp[eval_operand_def]
QED

Theorem inl_site_alloca_pair:
  inliner_shape_ok C /\ inl_site_layout C C' id ist ist' site /\
  vs.vs_vars = FEMPTY /\ vs.vs_allocas = FEMPTY /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  occurrence_allocas_ok B owner s /\ inlined_frames_fit vs C' /\
  (ctx_has_dalloca C ==> ctx_has_dalloca C') /\
  i.inst_opcode = ALLOCA /\ step_inst_base i s = OK sp ==>
  (FLOOKUP s.vs_allocas i.inst_id = NONE ==>
     s.vs_alloca_next + alloca_size i < dimword (:256) /\
     (ctx_has_dalloca C ==> s.vs_alloca_next + alloca_size i <= w2n vs.vs_initial_fmp)) /\
  ?tp sites' b c z.
    step_inst_base a.ia_inst a.ia_state = OK tp /\
    FLOOKUP sp.vs_allocas i.inst_id = SOME (b,z) /\
    FLOOKUP tp.vs_allocas a.ia_inst.inst_id = SOME (c,z) /\
    sites' = sites |+ ((owner,i.inst_id),(b,c,z)) /\ sites SUBMAP sites' /\
    ld_joint_erasure sites' (occurrence_sites_step owner B i sp) /\
    inl_R lo D (step_taint i s sp tn) sites' dyn (inl_site_clone_ids site)
      ((f with <|if_state := sp; if_tvar := (step_taint i s sp tn).t_var;
         if_prov := step_prov PG G i sp; if_occ := occurrence_step owner HP H i sp|>)::fs) tp
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
  drule_all inl_site_reachable_source >> strip_tac >>
  drule_all inl_active_ordinary_shape >> strip_tac >>
  drule_all inl_alloca_inst_shape >> strip_tac >>
  mp_tac (SPEC_ALL inl_site_active_value_inst) >>
  impl_tac >- simp[is_param_opcode_def] >> strip_tac >>
  `a.ia_inst.inst_opcode = ALLOCA /\ a.ia_inst.inst_operands = [Lit sz] /\
    a.ia_inst.inst_id = f.if_alloca_id i.inst_id` by
    fs[inl_operands_mapped_def, inl_map_operand_def] >>
  `inl_effect_outputs f fs i a.ia_inst` by
    (mp_tac (Q.INST [`j` |-> `a.ia_inst`] (SPEC_ALL inl_site_effect_outputs)) >> simp[]) >>
  `!b z. FLOOKUP a.ia_state.vs_allocas a.ia_inst.inst_id = SOME (b,z) ==> z = w2n sz` by
    (rpt strip_tac >> mp_tac (SPEC_ALL inl_site_cached_alloca_size) >> simp[]) >>
  `FLOOKUP s.vs_allocas i.inst_id = NONE ==> a.ia_inst.inst_id NOTIN inl_paid_allocas (f::fs)` by
    (strip_tac >> mp_tac (SPEC_ALL inl_site_alloca_unpaid) >>
     impl_tac
     >- (asm_rewrite_tac[] >> Cases_on `fs` >> fs[] >>
         Cases_on `t` >> fs[] >> metis_tac[]) >> simp[]) >>
  conj_tac
  >- (strip_tac >>
      mp_tac (Q.INST [`clone_ids` |-> `inl_site_clone_ids site`] (SPEC_ALL inl_site_alloca_headroom)) >>
      impl_tac >- simp[alloca_size_def] >> simp[]) >>
  `FLOOKUP s.vs_allocas i.inst_id = NONE ==> FLOOKUP sites (owner,i.inst_id) = NONE` by
    (strip_tac >>
     qpat_assum `occurrence_allocas_ok B owner s`
       (qspec_then `i.inst_id` assume_tac o REWRITE_RULE [occurrence_allocas_ok_def]) >>
     fs[ld_joint_erasure_def, FLOOKUP_DEF] >>
     Cases_on `(owner,i.inst_id) IN FDOM B` >> fs[]) >>
  mp_tac (Q.INST [`inst` |-> `i`, `target` |-> `a.ia_inst`, `t` |-> `a.ia_state`,
    `clone_ids` |-> `inl_site_clone_ids site`] (SPEC_ALL inl_alloca_step)) >>
  impl_tac >- (fs[inl_effect_outputs_def, INJ_DEF] >> metis_tac[]) >>
  simp_tac (srw_ss()) [LET_THM] >> strip_tac >>
  rename1 `FLOOKUP s'.vs_allocas i.inst_id = SOME (b,z)` >>
  rename1 `step_inst_base a.ia_inst a.ia_state = OK tp` >>
  `s' = sp` by metis_tac[exec_result_11] >>
  `FLOOKUP s.vs_allocas i.inst_id <> NONE ==> FLOOKUP sites (owner,i.inst_id) = SOME (b,c,z)` by
    (Cases_on `FLOOKUP s.vs_allocas i.inst_id` >> simp[] >>
     PairCases_on `x` >>
     `sp.vs_allocas = s.vs_allocas` by
       (`exec_alloca i s sz = OK sp` by metis_tac[inl_alloca_exec] >>
        drule_all frameRelocationMemoryTheory.exec_alloca_cached_fields >> simp[]) >>
     qpat_assum `inl_R _ _ _ _ _ _ (f::fs) a.ia_state`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_R_def, LET_THM]) >>
     `?c0. FLOOKUP sites (owner,i.inst_id) = SOME (x0,c0,x1) /\
           FLOOKUP a.ia_state.vs_allocas a.ia_inst.inst_id = SOME (c0,x1)` by metis_tac[] >>
     `tp.vs_allocas = a.ia_state.vs_allocas` by
       (`exec_alloca a.ia_inst a.ia_state sz = OK tp` by metis_tac[inl_alloca_exec] >>
        drule_all frameRelocationMemoryTheory.exec_alloca_cached_fields >> simp[]) >>
     gvs[]) >>
  `sites SUBMAP sites |+ ((owner,i.inst_id),(b,c,z))` by
    (PURE_REWRITE_TAC [SUBMAP_FUPDATE_FLOOKUP] >> metis_tac[]) >>
  `ld_joint_erasure (sites |+ ((owner,i.inst_id),(b,c,z)))
      (occurrence_sites_step owner B i sp)` by
    (qpat_assum `s' = sp` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
     asm_simp_tac (srw_ss()) [occurrence_sites_step_def] >>
     irule inl_site_erasure_update >> simp[]) >>
  qpat_x_assum `s' = sp` SUBST_ALL_TAC >>
  qexistsl_tac [`tp`, `b`, `c`, `z`] >>
  ASM_REWRITE_TAC [] >>
  gvs[occurrence_step_def, occurrence_out_def, step_prov_def,
      out_prov_def, set_prov_def, LET_THM]
QED

Triviality inl_prefix_allocas_floor:
  execution_prefix C fn entry i t /\ allocas_from lo entry /\
  lo <= entry.vs_alloca_next ==> allocas_from lo t /\ lo <= t.vs_alloca_next
Proof
  `!C fn entry i t. execution_prefix C fn entry i t ==> frame_reach C fn entry i t` by
    (ho_match_mp_tac execution_prefix_ind >> metis_tac[frame_reach_rules]) >>
  metis_tac[lowerDloadReachableFloorTheory.ld_frame_reach_floor]
QED

Triviality inl_prefix_alloca_frontier:
  !C fn entry i t. execution_prefix C fn entry i t ==>
    entry.vs_alloca_next <= t.vs_alloca_next
Proof
  ho_match_mp_tac execution_prefix_ind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac
  >- (drule enters_block_alloca_fields >> simp[])
  >- (simp[] >> metis_tac[lowerDloadReachableFloorTheory.ld_step_frontier_floor]) >>
  drule enters_block_alloca_fields >>
  metis_tac[lowerDloadReachableFloorTheory.ld_step_frontier_floor]
QED

Triviality inl_target_call_entry_alloca:
  inl_target_call C a child ==>
  child.ia_entry.vs_allocas = FEMPTY /\
  child.ia_entry.vs_alloca_next = a.ia_state.vs_alloca_next
Proof
  simp[inl_target_call_def] >> metis_tac[frameActivationSeparationTheory.setup_callee_allocation_frame]
QED

Triviality inl_target_call_allocas_floor:
  inl_target_call C a child /\ inl_at_activation vs C child ==>
  allocas_from a.ia_state.vs_alloca_next child.ia_state /\
  a.ia_state.vs_alloca_next <= child.ia_state.vs_alloca_next
Proof
  simp[inl_at_activation_def] >> strip_tac >>
  drule inl_target_call_entry_alloca >> strip_tac >>
  irule inl_prefix_allocas_floor >>
  qexistsl_tac [`C`, `child.ia_entry`, `child.ia_fn`, `child.ia_inst`] >>
  simp[allocas_from_def]
QED

Triviality inl_raw_allocas_floor:
  !vs C fn i s. raw_reachable vs C fn i s ==> vs.vs_allocas = FEMPTY ==>
    allocas_from vs.vs_alloca_next s /\ vs.vs_alloca_next <= s.vs_alloca_next
Proof
  ho_match_mp_tac raw_reachable_strongind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> strip_tac
  >- (drule enters_block_alloca_fields >> simp[allocas_from_def])
  >- (fs[] >> drule_all lowerDloadReachableFloorTheory.ld_step_floor_total >>
      strip_tac >> fs[allocas_from_def] >> first_assum ACCEPT_TAC)
  >- (fs[] >> drule_all lowerDloadReachableFloorTheory.ld_step_floor_total >>
      strip_tac >> drule enters_block_alloca_fields >> strip_tac >>
      gvs[allocas_from_def] >> first_assum ACCEPT_TAC) >>
  drule frameActivationSeparationTheory.setup_callee_allocation_frame >>
  drule enters_block_alloca_fields >> rpt strip_tac >> fs[allocas_from_def]
QED

Triviality inl_site_alloca_cache_member:
  inl_R lo D tn sites dyn clone_ids frames t /\ MEM f frames /\
  FLOOKUP f.if_state.vs_allocas aid = SOME (b,z) ==>
  ?c. FLOOKUP sites (f.if_owner,aid) = SOME (b,c,z) /\
      FLOOKUP t.vs_allocas (f.if_alloca_id aid) = SOME (c,z)
Proof
  simp[inl_R_def, LET_THM, EVERY_MEM] >> metis_tac[]
QED

Triviality inl_site_saved_frame_cache:
  inl_saved_frame f cf ofr /\ occurrence_allocas_ok B ofr.of_owner cf.cf_state /\
  FLOOKUP B (ofr.of_owner,aid) = SOME (b,z) ==>
  FLOOKUP f.if_state.vs_allocas aid = SOME (b,z) /\ f.if_owner = ofr.of_owner
Proof
  simp[inl_saved_frame_def, occurrence_allocas_ok_def] >> metis_tac[]
QED

Triviality inl_site_saved_cache_bound:
  inl_R lo D tn snapshot dyn clone_ids frames t /\ MEM f frames /\
  inl_saved_frame f cf ofr /\ occurrence_allocas_ok B ofr.of_owner cf.cf_state /\
  snapshot SUBMAP sites /\ alloca_inv t /\
  FLOOKUP B (ofr.of_owner,aid) = SOME (b,z) /\
  FLOOKUP sites (ofr.of_owner,aid) = SOME (b,c,z) ==>
  c+z <= t.vs_alloca_next
Proof
  strip_tac >> drule_all inl_site_saved_frame_cache >> strip_tac >>
  drule_all inl_site_alloca_cache_member >> strip_tac >>
  drule_all FLOOKUP_SUBMAP >> strip_tac >>
  fs[venomMemDefsTheory.alloca_inv_def, venomMemDefsTheory.alloca_next_valid_def] >>
  qpat_assum `!aid b z. FLOOKUP t.vs_allocas aid = SOME (b,z) ==> _`
    (drule_then assume_tac) >>
  gvs[]
QED

Triviality inl_site_saved_alloca_bound:
  !suspended child stk U dyn.
    inl_saved_activations vs C lo D site sites dyn child stk U suspended /\
    vs.vs_allocas = FEMPTY /\ occurrence_saved_ok fl B U stk /\
    MEM owner (MAP (\u. u.of_owner) U) /\
    FLOOKUP B (owner,aid) = SOME (b,z) /\
    FLOOKUP sites (owner,aid) = SOME (b,c,z) ==>
    c+z <= child.ia_entry.vs_alloca_next
Proof
  Induct >> simp[inl_saved_activations_def] >> gen_tac >> PairCases_on `h` >>
  rpt gen_tac >>
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_x_assum `inl_saved_activations _ _ _ _ _ _ _ _ _ _ (_::_)`
    (strip_assume_tac o REWRITE_RULE [inl_saved_activations_def]) >>
  rename1 `inl_at_activation vs C parent` >>
  `child.ia_entry.vs_alloca_next = parent.ia_state.vs_alloca_next` by
    (drule inl_target_call_entry_alloca >> strip_tac >> first_assum ACCEPT_TAC) >>
  `alloca_inv parent.ia_state` by
    (fs[inl_at_activation_def] >>
     drule_all inl_pending_context_reachable >> strip_tac >>
     drule lowerDloadReachableAllocaTheory.ld_raw_reachable_alloca_inv >>
     simp[venomMemPropsTheory.alloca_inv_empty]) >>
  `parent.ia_entry.vs_alloca_next <= parent.ia_state.vs_alloca_next` by
    metis_tac[inl_at_activation_def, inl_prefix_alloca_frontier] >>
  gvs[occurrence_saved_ok_def]
  >- (irule inl_site_saved_cache_bound >> metis_tac[MEM]) >>
  Cases_on `h1` >> gvs[]
  >- (first_x_assum drule_all >> decide_tac) >>
  Cases_on `t` >> gvs[occurrence_saved_ok_def]
  >- (irule inl_site_saved_cache_bound >> metis_tac[MEM]) >>
  first_x_assum drule_all >> decide_tac
QED


Triviality inl_saved_activations_call:
  inl_saved_activations vs C lo D site sites dyn a stk U suspended /\ U <> [] ==>
  ?parent. inl_target_call C parent a
Proof
  Cases_on `suspended`
  >- (simp[inl_saved_activations_def] >> metis_tac[]) >>
  PairCases_on `h` >> simp[inl_saved_activations_def] >> metis_tac[]
QED

Triviality inl_site_old_target_alloca:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  occurrence_annotation_ok fl n owner U B HP H stk PG G s /\
  vs.vs_allocas = FEMPTY /\ FLOOKUP sites (ow,aid) = SOME (b,c,z) ==>
  (?j. j IN inl_paid_allocas (f::fs) /\ FLOOKUP a.ia_state.vs_allocas j = SOME (c,z)) \/
  (c+z <= a.ia_entry.vs_alloca_next /\ ?parent. inl_target_call C' parent a)
Proof
  simp_tac (srw_ss()) [inl_site_boundary_def, occurrence_annotation_ok_def] >>
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `FLOOKUP B (ow,aid) = SOME (b,z)` by
    (fs[ld_joint_erasure_def] >> metis_tac[]) >>
  `MEM ow (owner::MAP (\u. u.of_owner) U)` by
    (`(ow,aid) IN FDOM B` by fs[FLOOKUP_DEF] >>
     qpat_assum `!id. id IN FDOM B ==> _`
       (fn th => qpat_assum `(ow,aid) IN FDOM B` (mp_tac o MATCH_MP th)) >>
     simp_tac (srw_ss()) []) >>
  Cases_on `ow = owner`
  >- (gvs[occurrence_allocas_ok_def] >>
      `FLOOKUP f.if_state.vs_allocas aid = SOME (b,z)` by metis_tac[] >>
      `MEM f (f::fs)` by simp[] >>
      drule_all inl_site_alloca_cache_member >> strip_tac >>
      disj1_tac >> qexists_tac `f.if_alloca_id aid` >>
      gvs[inl_paid_allocas_cons, IN_IMAGE, FLOOKUP_DEF] >> metis_tac[]) >>
  `MEM ow (MAP (\u. u.of_owner) U)` by fs[] >>
  Cases_on `fs` >> fs[]
  >- (disj2_tac >>
      conj_tac >- (drule_all inl_site_saved_alloca_bound >> simp[]) >>
      irule inl_saved_activations_call >>
      qexistsl_tac [`D`, `U`, `dyn`, `lo`, `site`, `sites`, `stk`, `suspended`, `vs`] >>
      Cases_on `U` >> fs[]) >>
  Cases_on `t` >> gvs[occurrence_saved_ok_def]
  >- (drule_all inl_site_saved_frame_cache >> strip_tac >>
      `MEM h [f;h]` by simp[] >>
      drule_all inl_site_alloca_cache_member >> strip_tac >>
      disj1_tac >> qexists_tac `h.if_alloca_id aid` >>
      gvs[inl_paid_allocas_cons, IN_IMAGE, FLOOKUP_DEF] >> metis_tac[]) >>
  disj2_tac >>
  conj_tac >- (drule_all inl_site_saved_alloca_bound >> simp[]) >>
  irule inl_saved_activations_call >>
  qexistsl_tac [`D`, `U'`, `dyn`, `lo`, `site`, `sites`, `stk'`, `suspended`, `vs`] >>
  Cases_on `U'` >> fs[]
QED


Triviality inl_exec_alloca_cache:
  exec_alloca i s sz = OK t ==>
  t.vs_fmp = s.vs_fmp /\ s.vs_allocas SUBMAP t.vs_allocas /\
  (!b z. FLOOKUP s.vs_allocas i.inst_id = NONE /\
     FLOOKUP t.vs_allocas i.inst_id = SOME (b,z) ==> b = s.vs_alloca_next)
Proof
  Cases_on `FLOOKUP s.vs_allocas i.inst_id` >> strip_tac
  >- (drule_all frameRelocationMemoryTheory.exec_alloca_fresh_fields >>
      simp[FLOOKUP_UPDATE, SUBMAP_FUPDATE_FLOOKUP]) >>
  drule_all frameRelocationMemoryTheory.exec_alloca_cached_fields >> simp[]
QED

Triviality inl_site_alloca_geometry_extend:
  ld_joint_geometry sites (FEMPTY : (num # num) |-> (num # num)) lo (owner::owners) /\
  (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites
    (FEMPTY : (num # num) |-> (num # num))) /\
  ld_joint_erasure sites B /\ occurrence_natural_geometry lo owner U B stk s /\
  FLOOKUP sites (owner,aid) = NONE /\
  b = s.vs_alloca_next /\ lo <= b /\ lo <= c /\
  b+z < dimword (:256) /\ c+z < dimword (:256) /\
  (ctx_has_dalloca C ==> b+z <= dyn_floor C vs /\ c+z <= dyn_floor C vs) /\
  (!ow oid d e w. FLOOKUP sites (ow,oid) = SOME (d,e,w) ==>
     c+z <= e \/ e+w <= c) ==>
  ld_joint_geometry (sites |+ ((owner,aid),(b,c,z)))
     (FEMPTY : (num # num) |-> (num # num)) lo (owner::owners) /\
  (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo
     (sites |+ ((owner,aid),(b,c,z))) (FEMPTY : (num # num) |-> (num # num)))
Proof
  strip_tac >> conj_tac
  >- (`(owner,aid) NOTIN FDOM sites` by fs[FLOOKUP_DEF] >>
      drule_all o1LowerDloadJointGeometryTheory.ld_joint_geometry_extend_iff >>
      disch_then (irule o iffRL) >> simp[] >>
      gen_tac >> PairCases_on `jd` >> rpt strip_tac >>
      `FLOOKUP B (jd0,jd1) = SOME (d,w)` by
        (fs[ld_joint_erasure_def] >> metis_tac[]) >>
      fs[occurrence_natural_geometry_def] >> metis_tac[]) >>
  fs[ld_dyn_floor_ok_def, FLOOKUP_UPDATE] >>
  rpt strip_tac >> Cases_on `(owner,aid) = id` >> gvs[] >> metis_tac[]
QED

Triviality inl_site_alloca_target_geometry:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  occurrence_annotation_ok fl n owner U B HP H stk PG G s /\
  vs.vs_allocas = FEMPTY /\ lo <= vs.vs_alloca_next /\
  inlined_frames_fit vs C' /\ (ctx_has_dalloca C ==> ctx_has_dalloca C') /\
  a.ia_inst.inst_opcode = ALLOCA /\ a.ia_inst.inst_operands = [Lit sz] /\
  step_inst_base a.ia_inst a.ia_state = OK tp /\
  FLOOKUP tp.vs_allocas a.ia_inst.inst_id = SOME (c,z) /\
  a.ia_inst.inst_id NOTIN inl_paid_allocas (f::fs) ==>
  lo <= c /\ c+z < dimword (:256) /\
  (ctx_has_dalloca C ==> c+z <= dyn_floor C vs) /\
  (!ow oid d e w. FLOOKUP sites (ow,oid) = SOME (d,e,w) ==>
     c+z <= e \/ e+w <= c)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `inl_at_activation vs C' a` by metis_tac[inl_site_boundary_def] >>
  `raw_reachable vs C' a.ia_fn a.ia_inst a.ia_state` by
    metis_tac[inl_at_activation_def, inl_pending_context_reachable] >>
  `step_inst 0 C' a.ia_inst a.ia_state = OK tp` by simp[step_inst_non_invoke] >>
  drule_all inl_raw_allocas_floor >> strip_tac >>
  drule_all inl_raw_alloca_next_bound >> strip_tac >>
  drule_all inl_alloca_bound_after_step >> strip_tac >>
  `alloca_inv tp` by
    (drule lowerDloadReachableAllocaTheory.ld_raw_reachable_alloca_inv >>
     simp[venomMemPropsTheory.alloca_inv_empty] >> strip_tac >>
     metis_tac[venomMemPropsTheory.alloca_inv_step_inst]) >>
  `exec_alloca a.ia_inst a.ia_state sz = OK tp` by metis_tac[inl_alloca_exec] >>
  drule inl_exec_alloca_cache >> strip_tac >>
  `allocas_from vs.vs_alloca_next tp` by
    (drule_all lowerDloadReachableFloorTheory.ld_step_floor_total >> simp[]) >>
  `vs.vs_alloca_next <= c` by
    (qpat_assum `allocas_from vs.vs_alloca_next tp`
       (fn th => irule (REWRITE_RULE [allocas_from_def] th)) >> metis_tac[]) >>
  `c+z <= tp.vs_alloca_next` by
    (qpat_assum `alloca_inv tp`
       (fn th => irule (CONJUNCT2 (REWRITE_RULE [venomMemDefsTheory.alloca_inv_def,
        venomMemDefsTheory.alloca_next_valid_def] th))) >> metis_tac[]) >>
  rpt conj_tac
  >- decide_tac
  >- decide_tac
  >- (strip_tac >> `ctx_has_dalloca C'` by metis_tac[] >>
      `tp.vs_alloca_next <= w2n vs.vs_initial_fmp` by metis_tac[] >>
      asm_simp_tac (srw_ss()) [dyn_floor_def] >> decide_tac) >>
  rpt gen_tac >> disch_tac >>
  drule_all inl_site_old_target_alloca >> strip_tac
  >- (Cases_on `j = a.ia_inst.inst_id` >- fs[] >>
      drule_all FLOOKUP_SUBMAP >> strip_tac >>
      qpat_assum `alloca_inv tp`
        (fn th => irule (CONJUNCT1 (REWRITE_RULE [venomMemDefsTheory.alloca_inv_def,
          venomMemDefsTheory.allocas_non_overlapping_def] th))) >>
      qexistsl_tac [`a.ia_inst.inst_id`,`j`] >> conj_tac
      >- (once_rewrite_tac [EQ_SYM_EQ] >> first_assum ACCEPT_TAC) >>
      conj_tac >> first_assum ACCEPT_TAC) >>
  drule_all inl_target_call_allocas_floor >> strip_tac >>
  `allocas_from parent.ia_state.vs_alloca_next tp` by
    (drule_all lowerDloadReachableFloorTheory.ld_step_floor_total >> simp[]) >>
  `a.ia_entry.vs_alloca_next = parent.ia_state.vs_alloca_next` by
    (drule inl_target_call_entry_alloca >> strip_tac >> first_assum ACCEPT_TAC) >>
  `parent.ia_state.vs_alloca_next <= c` by
    (qpat_assum `allocas_from parent.ia_state.vs_alloca_next tp`
       (fn th => irule (REWRITE_RULE [allocas_from_def] th)) >> metis_tac[]) >>
  decide_tac
QED


Triviality inl_site_alloca_geometry:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  occurrence_annotation_ok fl n owner U B HP H stk PG G s /\
  occurrence_natural_geometry lo owner U B stk s /\
  lo <= s.vs_alloca_next /\ lo <= vs.vs_alloca_next /\ vs.vs_allocas = FEMPTY /\
  i.inst_opcode = ALLOCA /\ a.ia_inst.inst_opcode = ALLOCA /\
  i.inst_operands = [Lit sz] /\ a.ia_inst.inst_operands = [Lit sz] /\
  step_inst_base i s = OK sp /\ step_inst_base a.ia_inst a.ia_state = OK tp /\
  FLOOKUP sp.vs_allocas i.inst_id = SOME (b,z) /\
  FLOOKUP tp.vs_allocas a.ia_inst.inst_id = SOME (c,z) /\
  sites' = sites |+ ((owner,i.inst_id),(b,c,z)) /\ sites SUBMAP sites' /\
  inlined_frames_fit vs C' /\ (ctx_has_dalloca C ==> ctx_has_dalloca C') /\
  (FLOOKUP s.vs_allocas i.inst_id = NONE ==>
    a.ia_inst.inst_id NOTIN inl_paid_allocas (f::fs) /\
    s.vs_alloca_next + alloca_size i < dimword (:256) /\
    (ctx_has_dalloca C ==> s.vs_alloca_next + alloca_size i <= w2n vs.vs_initial_fmp)) ==>
  ld_joint_geometry sites' (FEMPTY : (num # num) |-> (num # num)) lo
    (owner::MAP (\u. u.of_owner) U) /\
  (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites'
    (FEMPTY : (num # num) |-> (num # num))) /\
  inl_dynamic_geometry (dyn_floor C vs) dyn sp tp
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
  `exec_alloca i s sz = OK sp /\ exec_alloca a.ia_inst a.ia_state sz = OK tp` by
    metis_tac[inl_alloca_exec] >>
  `sp.vs_fmp = s.vs_fmp /\ tp.vs_fmp = a.ia_state.vs_fmp` by
    metis_tac[inl_exec_alloca_cache] >>
  `inl_dynamic_geometry (dyn_floor C vs) dyn sp tp` by
    (qpat_x_assum `inl_dynamic_geometry _ dyn s _` mp_tac >>
     ASM_REWRITE_TAC [inl_dynamic_geometry_def]) >>
  asm_rewrite_tac[] >>
  Cases_on `FLOOKUP s.vs_allocas i.inst_id`
  >- (
    qpat_x_assum `NONE = NONE ==> _`
      (strip_assume_tac o SIMP_RULE (srw_ss()) []) >>
    `FLOOKUP sites (owner,i.inst_id) = NONE` by
      (fs[occurrence_annotation_ok_def, occurrence_allocas_ok_def, ld_joint_erasure_def] >>
       CCONTR_TAC >> Cases_on `FLOOKUP sites (owner,i.inst_id)` >> fs[] >>
       PairCases_on `x` >> metis_tac[optionTheory.NOT_SOME_NONE]) >>
    drule_all frameRelocationMemoryTheory.exec_alloca_fresh_fields >> strip_tac >>
    `b = s.vs_alloca_next /\ z = alloca_size i` by
      (qpat_x_assum `FLOOKUP sp.vs_allocas i.inst_id = SOME (b,z)` mp_tac >>
       asm_simp_tac (srw_ss()) [FLOOKUP_UPDATE, alloca_size_def]) >>
    drule_all inl_site_alloca_target_geometry >> strip_tac >>
    qpat_x_assum `sites' = _` SUBST_ALL_TAC >>
    mp_tac (Q.INST [`aid` |-> `i.inst_id`, `owners` |-> `MAP (\u. u.of_owner) U`]
      (SPEC_ALL inl_site_alloca_geometry_extend)) >>
    impl_tac >- (
      asm_rewrite_tac[] >> strip_tac >>
      qpat_assum `ctx_has_dalloca C ==> c+z <= dyn_floor C vs` (drule_then assume_tac) >>
      asm_simp_tac (srw_ss()) [dyn_floor_def] >>
      qpat_x_assum `c+z <= dyn_floor C vs` mp_tac >>
      PURE_REWRITE_TAC [dyn_floor_def] >>
      qpat_assum `ctx_has_dalloca C` (fn th => PURE_REWRITE_TAC [th, COND_CLAUSES]) >>
      qpat_assum `z = alloca_size i` (fn th => PURE_REWRITE_TAC [th]) >>
      disch_then ACCEPT_TAC) >>
    disch_then ACCEPT_TAC) >>
  `sites |+ ((owner,i.inst_id),(b,c,z)) = sites` by (
    `MEM f (f::fs)` by simp[] >>
    drule_all frameRelocationMemoryTheory.exec_alloca_cached_fields >> strip_tac >>
    `FLOOKUP f.if_state.vs_allocas i.inst_id = SOME (b,z)` by metis_tac[] >>
    `FLOOKUP sites (owner,i.inst_id) <> NONE` by
      (drule_all inl_site_alloca_cache_member >> strip_tac >> gvs[]) >>
    `FLOOKUP sites (owner,i.inst_id) = SOME (b,c,z)` by
      metis_tac[SUBMAP_FUPDATE_FLOOKUP] >>
    irule FUPDATE_ELIM >> fs[FLOOKUP_DEF]) >>
  asm_rewrite_tac[]
QED


Theorem inl_site_alloca_next:
  inliner_shape_ok C /\ inl_site_layout C C' id ist ist' site /\
  vs.vs_vars = FEMPTY /\ vs.vs_allocas = FEMPTY /\ lo <= vs.vs_alloca_next /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  occurrence_natural_geometry lo owner U B stk s /\
  inlined_frames_fit vs C' /\ (ctx_has_dalloca C ==> ctx_has_dalloca C') /\
  ~inl_cut_tail fn s /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginOrdinary fuel sp)) q /\ i.inst_opcode = ALLOCA ==>
  (FLOOKUP s.vs_allocas i.inst_id = NONE ==>
    s.vs_alloca_next + alloca_size i < dimword (:256) /\
    (ctx_has_dalloca C ==> s.vs_alloca_next + alloca_size i <= w2n vs.vs_initial_fmp)) /\
  ?b sites'. inl_site_boundary vs C C' lo D site q
       n owner U (occurrence_sites_step owner B i sp) HP (occurrence_step owner HP H i sp)
       (f with <|if_state := sp with vs_inst_idx := SUC s.vs_inst_idx;
         if_tvar := (step_taint i s sp tn).t_var;
         if_prov := step_prov PG G i sp; if_occ := occurrence_step owner HP H i sp|>)
       fs b suspended sites' dyn /\ sites SUBMAP sites' /\
      ~inl_cut_tail fn (sp with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  PURE_REWRITE_TAC [joint_transition_ordinary] >>
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_x_assum `?inst'. active_inst fn inst' _ /\ _` strip_assume_tac >>
  rename1 `active_inst fn next (sp with vs_inst_idx := SUC s.vs_inst_idx)` >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
  drule_all inl_site_reachable_source >> strip_tac >>
  mp_tac (Q.INST [`C` |-> `reachable_ctx C`, `i` |-> `i`]
    (SPEC_ALL inl_active_ordinary_shape)) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `sp.vs_current_bb = s.vs_current_bb` by metis_tac[step_preserves_control_flow] >>
  `step_inst_base i s = OK sp` by metis_tac[step_inst_non_invoke] >>
  `next.inst_opcode <> PHI` by
    (mp_tac (Q.INST [`inst` |-> `i`] (SPEC_ALL inl_successor_nonphi)) >> simp[]) >>
  `~inl_cut_tail fn (sp with vs_inst_idx := SUC s.vs_inst_idx)` by
    (CCONTR_TAC >> pop_assum (assume_tac o REWRITE_RULE []) >>
     mp_tac (Q.INST [`t` |-> `sp with vs_inst_idx := SUC s.vs_inst_idx`]
       (SPEC_ALL inl_cut_tail_next)) >>
     impl_tac >- asm_simp_tac (srw_ss()) [] >>
     disch_then strip_assume_tac >>
     `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
     `get_instruction bb s.vs_inst_idx = SOME i` by
       (mp_tac (Q.INST [`inst` |-> `i`] (SPEC_ALL active_inst_block_lookup)) >> simp[]) >>
     gvs[revert_forward_pair_def]) >>
  drule_all inl_alloca_inst_shape >> strip_tac >>
  mp_tac (SPEC_ALL inl_site_active_value_inst) >>
  impl_tac >- simp[is_param_opcode_def] >> strip_tac >>
  `a.ia_inst.inst_opcode = ALLOCA /\ a.ia_inst.inst_operands = [Lit sz] /\
    a.ia_inst.inst_id = f.if_alloca_id i.inst_id` by
    fs[inl_operands_mapped_def, inl_map_operand_def] >>
  `FLOOKUP s.vs_allocas i.inst_id = NONE ==> a.ia_inst.inst_id NOTIN inl_paid_allocas (f::fs)` by
    (strip_tac >> mp_tac (SPEC_ALL inl_site_alloca_unpaid) >>
     impl_tac
     >- (asm_rewrite_tac[] >> Cases_on `fs` >> fs[] >>
         Cases_on `t` >> fs[] >> metis_tac[]) >> simp[]) >>
  `occurrence_allocas_ok B owner s` by metis_tac[occurrence_annotation_ok_def] >>
  drule_all inl_site_alloca_pair >> strip_tac >>
  asm_rewrite_tac[] >>
  `lo <= s.vs_alloca_next` by
    (drule occ_frame_reachable_projection >> strip_tac >>
     drule ld_frame_reachable_current_initial_frontier >> decide_tac) >>
  `FLOOKUP s.vs_allocas i.inst_id = NONE ==>
    a.ia_inst.inst_id NOTIN inl_paid_allocas (f::fs) /\
    s.vs_alloca_next + alloca_size i < dimword (:256) /\
    (ctx_has_dalloca C ==> s.vs_alloca_next + alloca_size i <= w2n vs.vs_initial_fmp)` by
    (strip_tac >> conj_tac
     >- (qpat_assum `FLOOKUP s.vs_allocas i.inst_id = NONE ==> a.ia_inst.inst_id NOTIN _`
           (drule_then ACCEPT_TAC)) >>
     qpat_assum `FLOOKUP s.vs_allocas i.inst_id = NONE ==> s.vs_alloca_next + _ < _ /\ _`
       (drule_then ACCEPT_TAC)) >>
  drule_all inl_site_alloca_geometry >> strip_tac >>
  `inst_wf a.ia_inst` by
    (irule inl_mapped_inst_wf >> qexistsl_tac [`i`,`f.if_var`] >> simp[]) >>
  `fs = [] /\ fn = site.site_caller ==>
    ~(s.vs_current_bb = site.site_block.bb_label /\ s.vs_inst_idx = site.site_index)` by
    (strip_tac >> strip_tac >> mp_tac (SPEC_ALL inl_active_off_site) >> asm_rewrite_tac[]) >>
  qpat_x_assum `q = _` SUBST_ALL_TAC >>
  CONV_TAC SWAP_EXISTS_CONV >> rename1 `sites0 = sites |+ _` >>
  qexists_tac `sites0` >> asm_rewrite_tac[] >>
  rename1 `step_inst_base a.ia_inst a.ia_state = OK tp` >>
  mp_tac (Q.INST [`tfuel` |-> `0`, `sites'` |-> `sites0`, `dyn'` |-> `dyn`,
      `tn'` |-> `step_taint i s sp tn`, `G'` |-> `step_prov PG G i sp`,
      `H'` |-> `occurrence_step owner HP H i sp`, `B'` |-> `occurrence_sites_step owner B i sp`,
      `f'` |-> `f with <|if_state := sp; if_tvar := (step_taint i s sp tn).t_var;
        if_prov := step_prov PG G i sp; if_occ := occurrence_step owner HP H i sp|>`,
      `oms'` |-> `oms`, `om'` |-> `origin_step PG om i sp`, `hs'` |-> `hs`,
      `h'` |-> `h ++ [OriginOrdinary fuel sp; OriginObserve
       (OriginSnapshot fn PG (step_prov PG G i sp) (origin_step PG om i sp) next
          (sp with vs_inst_idx := SUC s.vs_inst_idx))]`]
      (SPEC_ALL inl_site_boundary_next)) >>
  impl_tac
  >- (asm_simp_tac (srw_ss()) [step_inst_non_invoke, is_terminator_def] >>
      qpat_x_assum `fs = [] /\ fn = site.site_caller ==> _` mp_tac >>
      simp_tac (srw_ss()) []) >>
  simp[]
QED

Definition inl_source_calls_def:
  (inl_source_calls C fn xs PG HP [] U <=> U = []) /\
  (inl_source_calls C fn xs PG HP (cf::stk) U <=>
    ?u U' name ops.
      U = u::U' /\
      active_inst cf.cf_fn cf.cf_inst cf.cf_state /\ cf.cf_inst.inst_opcode = INVOKE /\
      decode_invoke cf.cf_inst = SOME (name,ops) /\
      lookup_function name C.ctx_functions = SOME fn /\
      eval_operands ops cf.cf_state = SOME xs /\
      MAP (op_prov cf.cf_prov) ops = PG /\ MAP (op_prov u.of_prov) ops = HP /\
      inl_source_calls C cf.cf_fn cf.cf_state.vs_params cf.cf_params u.of_params stk U')
End

Triviality inl_enters_block_params:
  enters_block fn s t ==> t.vs_params = s.vs_params
Proof
  simp[enters_block_def] >> strip_tac >> gvs[] >>
  drule eval_phis_only_updates_vs_vars >>
  disch_then (fn th => PURE_ONCE_REWRITE_TAC [th]) >> simp[]
QED

Triviality inl_return_params:
  bind_outputs outs vals (adopt_return_fmp ret (merge_callee_state caller callee)) = SOME sp ==>
  sp.vs_params = caller.vs_params
Proof
  strip_tac >>
  drule (venomInstProofs1Theory.bind_outputs_preserves |> Q.ISPEC `\s. s.vs_params` |>
    SIMP_RULE (srw_ss()) [update_var_def]) >>
  Cases_on `ret.iret_adopt_fmp` >> simp[adopt_return_fmp_def, merge_callee_state_def]
QED

Triviality inl_occ_source_calls:
  !vs C stk PG G tn fn i s n owner U B HP H.
    occ_frame_reachable vs C stk PG G tn fn i s n owner U B HP H ==>
    inl_source_calls C fn s.vs_params PG HP stk U
Proof
  ho_match_mp_tac occ_frame_reachable_ind >> rpt conj_tac
  >- simp[inl_source_calls_def]
  >- (rpt gen_tac >> strip_tac >> drule step_preserves_params >> simp[])
  >- (rpt gen_tac >> strip_tac >>
      rename1 `step_inst fuel C j s = OK post` >>
      `j.inst_opcode <> INVOKE` by metis_tac[is_terminator_not_invoke] >>
      `post.vs_params = s.vs_params` by
        (drule_all step_inst_ok_terminator_jump >>
         strip_tac >>
         qpat_x_assum `step_inst _ _ j s = OK post` mp_tac >>
         asm_simp_tac (srw_ss()) [step_inst_non_invoke,
           step_inst_base_opcode_eqs, AllCaseEqs()] >>
         strip_tac >> gvs[jump_to_def, AllCaseEqs()]) >>
      drule inl_enters_block_params >> simp[])
  >- (rpt gen_tac >> strip_tac >>
      `cs.vs_params = args` by gvs[setup_callee_def, AllCaseEqs()] >>
      drule inl_enters_block_params >>
      simp[inl_source_calls_def] >> metis_tac[]) >>
  rpt gen_tac >> simp[inl_source_calls_def] >> strip_tac >>
  drule inl_return_params >> simp[] >> metis_tac[]
QED


Triviality inl_active_parameter_layout:
  wf_function fn /\ pre_fmp_ops fn /\ canonical_param_prefix fn /\
  IS_SOME (fn_retpc_param fn) /\ active_inst fn i s /\ is_param_opcode i.inst_opcode ==>
  ?bb users retpc body v.
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    get_instruction bb s.vs_inst_idx = SOME i /\
    bb_well_formed bb /\
    bb.bb_instructions = users ++ [retpc] ++ body /\
    fn_entry_insts fn = bb.bb_instructions /\
    get_params (fn_entry_insts fn) = users ++ [retpc] /\
    s.vs_inst_idx <= LENGTH users /\
    EVERY (\j. is_param_opcode j.inst_opcode) (TAKE s.vs_inst_idx bb.bb_instructions) /\
    i.inst_opcode = (if s.vs_inst_idx < LENGTH users then PARAM else RETPC_PARAM) /\
    i.inst_operands = [Lit (n2w s.vs_inst_idx)] /\ i.inst_outputs = [v]
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  drule_all active_inst_block_lookup >> strip_tac >>
  qpat_assum `canonical_param_prefix fn`
    (qx_choosel_then [`entry`, `rest`, `users`, `fmp`, `retpc`, `body'`]
       (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) o
      REWRITE_RULE [callLayoutDefsTheory.canonical_param_prefix_iff]) >>
  `MEM bb fn.fn_blocks /\ bb_well_formed bb` by
    metis_tac[lookup_block_MEM, wf_function_bb_well_formed] >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\
    EL s.vs_inst_idx bb.bb_instructions = i` by fs[get_instruction_def, AllCaseEqs()] >>
  `MEM i bb.bb_instructions` by metis_tac[MEM_EL] >>
  `bb = entry` by
    (CCONTR_TAC >>
     `MEM bb rest` by metis_tac[MEM] >>
     fs[EVERY_MEM, callLayoutDefsTheory.no_param_insts_def] >> metis_tac[]) >>
  `fmp = []` by
    (CCONTR_TAC >>
     `?j. fmp = [j] /\ j.inst_opcode = FMP_PARAM` by metis_tac[] >>
     `MEM j (fn_insts fn)` by
       (irule venomFnInstsProofsTheory.MEM_fn_insts >>
        qexists_tac `entry` >> simp[]) >>
     fs[pre_fmp_ops_def, pre_fmp_opcode_def, EVERY_MEM] >> metis_tac[]) >>
  `?ret. retpc = [ret] /\ ret.inst_opcode = RETPC_PARAM` by
    (drule_all callLayoutDefsTheory.canonical_param_prefix_queries >>
     Cases_on `fn_retpc_param fn` >> fs[callLayoutDefsTheory.OPTION_TO_LIST_def] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  `fn_entry_insts fn = bb.bb_instructions` by
    simp[callLayoutDefsTheory.fn_entry_insts_def, entry_block_def] >>
  `get_params (fn_entry_insts fn) = users ++ [ret]` by
    (qpat_assum `entry.bb_instructions = _`
       (fn th => ASM_REWRITE_TAC [th, APPEND_ASSOC, APPEND_NIL]) >>
     irule fnPlanLineageDemandTheory.get_params_canonical_prefix >>
     simp[] >> qexists_tac `0` >> fs[]) >>
  `bb.bb_instructions = (users ++ [ret]) ++ body'` by simp[] >>
  `i = if s.vs_inst_idx < LENGTH (users ++ [ret]) then
          EL s.vs_inst_idx (users ++ [ret])
        else EL (s.vs_inst_idx - LENGTH (users ++ [ret])) body'` by
    (qpat_assum `EL s.vs_inst_idx bb.bb_instructions = i` (SUBST1_TAC o SYM) >>
     qpat_assum `bb.bb_instructions = _` (fn th => PURE_REWRITE_TAC [th, EL_APPEND_EQN]) >>
     REFL_TAC) >>
  `s.vs_inst_idx < LENGTH (users ++ [ret])` by
    (CCONTR_TAC >>
     `s.vs_inst_idx - LENGTH (users ++ [ret]) < LENGTH body'` by
       (qpat_assum `s.vs_inst_idx < LENGTH bb.bb_instructions` mp_tac >>
        qpat_assum `¬(s.vs_inst_idx < LENGTH (users ++ [ret]))` mp_tac >>
        qpat_assum `bb.bb_instructions = _` (fn th => PURE_REWRITE_TAC [th, LENGTH_APPEND]) >>
        decide_tac) >>
     `MEM i body'` by (irule (snd (EQ_IMP_RULE (Q.SPECL [`i`, `body'`] MEM_EL))) >>
       qexists_tac `s.vs_inst_idx - LENGTH (users ++ [ret])` >> simp[]) >>
     fs[callLayoutDefsTheory.no_param_insts_def, EVERY_MEM] >> metis_tac[]) >>
  `i = EL s.vs_inst_idx (users ++ [ret])` by simp[] >>
  `param_inst_at s.vs_inst_idx i` by
    (`users ++ [ret] = TAKE s.vs_inst_idx (users ++ [ret]) ++
         (i :: DROP (SUC s.vs_inst_idx) (users ++ [ret]))` by
       metis_tac[TAKE_DROP, DROP_CONS_EL] >>
     `param_insts_from 0 (users ++ [ret])` by fs[] >>
     pop_assum mp_tac >>
     qpat_assum `users ++ [ret] = TAKE _ _ ++ _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
     `LENGTH (TAKE s.vs_inst_idx (users ++ [ret])) = s.vs_inst_idx` by
       metis_tac[LENGTH_TAKE, LESS_IMP_LESS_OR_EQ] >>
     simp[callLayoutDefsTheory.param_insts_from_append,
          callLayoutDefsTheory.param_insts_from_def]) >>
  `s.vs_inst_idx <= LENGTH users` by fs[] >>
  `EVERY (\j. is_param_opcode j.inst_opcode) (TAKE s.vs_inst_idx bb.bb_instructions)` by
    (`bb.bb_instructions = users ++ (ret::body')` by
       (qpat_assum `bb.bb_instructions = _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
        PURE_REWRITE_TAC [GSYM APPEND_ASSOC, APPEND] >> REFL_TAC) >>
     pop_assum (fn th => PURE_REWRITE_TAC [th]) >>
     asm_simp_tac (srw_ss()) [TAKE_APPEND1] >>
     irule EVERY_TAKE >> fs[EVERY_MEM] >> simp[is_param_opcode_def]) >>
  `i.inst_opcode = (if s.vs_inst_idx < LENGTH users then PARAM else RETPC_PARAM)` by
    (qpat_assum `i = EL s.vs_inst_idx (users ++ [ret])` (fn th => PURE_REWRITE_TAC [th]) >>
     Cases_on `s.vs_inst_idx < LENGTH users`
     >- (asm_simp_tac (srw_ss()) [EL_APPEND_EQN] >> fs[EVERY_EL]) >>
     `s.vs_inst_idx = LENGTH users` by decide_tac >>
     asm_simp_tac (srw_ss()) [EL_APPEND_EQN]) >>
  qpat_assum `param_inst_at _ _`
    (strip_assume_tac o REWRITE_RULE [callLayoutDefsTheory.param_inst_at_def,
                                    LENGTH_EQ_NUM_compute]) >>
  qexistsl_tac [`bb`, `users`, `ret`, `body'`, `h`] >> fs[]
QED


Triviality inl_site_clone_parameter_fetch:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\ inliner_input_guard C /\
  fmp_free_ctx C /\ inl_site_frame_position site f [g] a /\ inl_at_activation vs C' a /\
  active_inst f.if_fn i f.if_state /\ active_inst g.if_fn call_inst g.if_state /\
  is_param_opcode i.inst_opcode ==>
  ?ops v.
    call_inst.inst_operands = Label f.if_fn.fn_name :: ops /\
    i.inst_opcode =
      (if f.if_state.vs_inst_idx < LENGTH ops then PARAM else RETPC_PARAM) /\
    i.inst_operands = [Lit (n2w f.if_state.vs_inst_idx)] /\ i.inst_outputs = [v] /\
    f.if_state.vs_inst_idx <= LENGTH ops /\ f.if_state.vs_inst_idx < dimword (:256) /\
    a.ia_inst.inst_opcode = ASSIGN /\
    a.ia_inst.inst_operands = [EL f.if_state.vs_inst_idx (ops ++ [Lit 0w])] /\
    a.ia_inst.inst_outputs = [f.if_var v]
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_assum `inl_site_layout _ _ _ _ _ _`
    (strip_assume_tac o BETA_RULE o PURE_REWRITE_RULE [inl_site_layout_def, LET_THM]) >>
  fs[inl_site_frame_position_def] >>
  `ALL_DISTINCT (fn_labels g.if_fn) /\ ALL_DISTINCT (fn_labels a.ia_fn)` by
    metis_tac[wf_function_def] >>
  mp_tac (Q.INST [`fn` |-> `g.if_fn`, `inst` |-> `call_inst`, `s` |-> `g.if_state`]
    (SPEC_ALL active_inst_block_lookup)) >> simp[] >> strip_tac >>
  `call_inst.inst_operands = Label f.if_fn.fn_name::args /\ call_inst.inst_opcode = INVOKE` by
    metis_tac[optionTheory.SOME_11] >>
  `canonical_param_prefix f.if_fn /\ IS_SOME (fn_retpc_param f.if_fn) /\
    LENGTH (get_params (fn_entry_insts f.if_fn)) = LENGTH args + 1` by
    (`MEM call_inst (fn_insts g.if_fn)` by metis_tac[active_inst_mem_fn_insts] >>
     qpat_assum `inliner_shape_ok C`
       (fn th => MAP_EVERY assume_tac
          (CONJUNCTS (BETA_RULE (PURE_REWRITE_RULE [inliner_shape_ok_def, LET_THM] th)))) >>
     `canonical_param_prefix f.if_fn` by (fs[EVERY_MEM] >> metis_tac[]) >>
     qpat_assum `!caller inst callee args. _`
       (qspecl_then [`g.if_fn`, `call_inst`, `f.if_fn`, `args`] mp_tac) >>
     simp[rotate_invoke_ops_def]) >>
  `pre_fmp_ops f.if_fn` by
    (fs[fmp_free_ctx_def, reachable_ctx_def, MEM_FILTER, EVERY_MEM] >> metis_tac[]) >>
  `wf_function f.if_fn` by simp[] >>
  drule_all inl_active_parameter_layout >>
  disch_then (qx_choosel_then [`cb`, `users`, `rpc`, `body'`, `v`] strip_assume_tac) >>
  `LENGTH users = LENGTH args` by fs[] >>
  `LENGTH (fn_entry_insts f.if_fn) < dimword (:256)` by
    (fs[inliner_input_guard_def, EVERY_MEM] >> metis_tac[]) >>
  `f.if_state.vs_inst_idx < LENGTH (fn_entry_insts f.if_fn)` by
    fs[get_instruction_def, AllCaseEqs()] >>
  `MEM f.if_state.vs_current_bb (fn_labels f.if_fn)` by
    metis_tac[lookup_block_label, lookup_block_MEM, fn_labels_def, MEM_MAP] >>
  `?j. active_inst a.ia_fn j a.ia_state /\ j.inst_opcode = ASSIGN /\
    j.inst_operands = [EL f.if_state.vs_inst_idx (args ++ [Lit 0w])] /\
    j.inst_outputs = [f.if_var v]` by
    (mp_tac (Q.INST [`caller` |-> `site.site_caller`, `callee` |-> `site.site_callee`,
       `site_id` |-> `id`, `fn'` |-> `site.site_target`, `source` |-> `site.site_block`,
       `inst` |-> `i`, `lbl` |-> `f.if_state.vs_current_bb`,
       `k` |-> `f.if_state.vs_inst_idx`, `p` |-> `site.site_prefix`,
       `r` |-> `site.site_return`, `args` |-> `args ++ [Lit 0w]`]
       (Q.INST [`i` |-> `site.site_index`] (SPEC_ALL inl_site_clone_param))) >>
     impl_tac
     >- (fs[get_instruction_def, rotate_invoke_ops_def, AllCaseEqs()] >> metis_tac[]) >>
     strip_tac >>
     qexists_tac `j` >> simp[] >>
     fs[inl_clone_pc_def] >>
     simp[active_inst_def] >> qexists_tac `tb` >>
     fs[get_instruction_def, AllCaseEqs()] >> metis_tac[lookup_block_MEM, lookup_block_label]) >>
  pop_assum strip_assume_tac >>
  `active_inst a.ia_fn a.ia_inst a.ia_state` by
    metis_tac[inl_at_activation_def, execution_prefix_active] >>
  `j = a.ia_inst` by
    (qpat_assum `active_inst a.ia_fn j a.ia_state`
       (strip_assume_tac o (fn th => MATCH_MP active_inst_block_lookup
        (CONJ (ASSUME ``ALL_DISTINCT (fn_labels a.ia_fn)``) th))) >>
     qpat_assum `active_inst a.ia_fn a.ia_inst a.ia_state`
       (fn th => mp_tac (MATCH_MP active_inst_block_lookup
        (CONJ (ASSUME ``ALL_DISTINCT (fn_labels a.ia_fn)``) th))) >>
     simp[]) >>
  qpat_x_assum `j = a.ia_inst` SUBST_ALL_TAC >>
  `f.if_state.vs_inst_idx < dimword (:256)` by
    metis_tac[LESS_TRANS] >>
  qexistsl_tac [`args`, `v`] >> gvs[]
QED


Triviality inl_clone_parameter_effect:
  inl_R lo D tn sites dyn clone_ids [f;g] t /\ f.if_tvar = tn.t_var /\
  inl_available g.if_var g.if_state t /\ g.if_var = I /\
  inl_effect_outputs f [g] i j /\
  i.inst_opcode = (if k < LENGTH ops then PARAM else RETPC_PARAM) /\
  i.inst_operands = [Lit (n2w k)] /\ i.inst_outputs = [v] /\
  k <= LENGTH ops /\ k < dimword (:256) /\
  j.inst_opcode = ASSIGN /\ j.inst_operands = [EL k (ops ++ [Lit 0w])] /\
  eval_operands ops g.if_state = SOME f.if_state.vs_params /\
  MAP (op_prov g.if_occ) ops = HP /\ MAP (op_prov g.if_prov) ops = PG /\
  (!w. MEM (Var w) ops ==> ~retpc_var g.if_fn w) /\
  (!op. MEM op ops ==> op_taint (entry_taint with t_var := g.if_tvar) op = {}) /\
  (i.inst_opcode = RETPC_PARAM ==> retpc_var f.if_fn v) /\
  step_inst_base i f.if_state = OK sp ==>
  inl_effect_result lo D tn sites dyn clone_ids f [g] HP PG i (OK sp)
    (step_inst_base j t)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `w2n ((n2w k):bytes32) = k` by
    (PURE_REWRITE_TAC [w2n_n2w] >> irule LESS_MOD >> first_assum ACCEPT_TAC) >>
  qpat_assum `inl_effect_outputs f [g] i j`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_effect_outputs_def, MEM]) >>
  `j.inst_outputs = [f.if_var v]` by simp[] >>
  `f.if_var v NOTIN FDOM g.if_state.vs_vars` by
    (qpat_assum `!u w. u IN FDOM g.if_state.vs_vars /\ _ ==> _`
       (qspecl_then [`f.if_var v`, `v`] mp_tac) >>
     simp_tac (srw_ss()) [ASSUME ``i.inst_outputs = [v]``, ASSUME ``g.if_var = I``]) >>
  Cases_on `k < LENGTH ops`
  >- (`i.inst_opcode = PARAM /\ j.inst_operands = [EL k ops]` by fs[EL_APPEND_EQN] >>
      `LENGTH f.if_state.vs_params = LENGTH ops` by
        metis_tac[tupleLoadPropsTheory.eval_operands_length] >>
      `eval_operand (EL k ops) g.if_state = SOME (EL k f.if_state.vs_params)` by
        metis_tac[tupleLoadPropsTheory.eval_operands_index] >>
      qabbrev_tac `g' = g with if_state := g.if_state with vs_memory := f.if_state.vs_memory` >>
      `?y. eval_operand (EL k ops) t = SOME y` by
        (mp_tac (Q.INST [`f` |-> `g'`, `op` |-> `EL k (ops:operand list)`,
                `mask` |-> `tn.t_mem`, `x` |-> `EL k f.if_state.vs_params`]
                (SPEC_ALL inl_caller_arg)) >>
         impl_tac
         >- (fs[inl_available_def, inl_R_def, LET_THM, Abbr`g'`, inl_vars_agree_def,
                 EL_APPEND_EQN, lookup_var_def] >>
             conj_tac >- (Cases_on `EL k ops` >> fs[eval_operand_def, lookup_var_def] >> metis_tac[]) >>
             metis_tac[EL_MEM]) >>
         simp[]) >>
      pop_assum strip_assume_tac >>
      `sp = update_var v (EL k f.if_state.vs_params) f.if_state /\
        step_inst_base j t = OK (update_var (f.if_var v) y t)` by
        (mp_tac (Q.INST [`param` |-> `i`, `i` |-> `j`, `idx` |-> `n2w k : bytes32`,
                         `arg` |-> `EL k (ops:operand list)`] (SPEC_ALL inl_param_assign)) >>
         impl_tac >- simp[] >> simp[]) >>
      asm_simp_tac (srw_ss()) [inl_effect_result_def, LET_THM] >>
      mp_tac (Q.INST [`s'` |-> `sp`, `x` |-> `EL k f.if_state.vs_params`, `rest` |-> `[g]`]
        (SPEC_ALL inl_R_write_result)) >>
      impl_tac
      >- (asm_simp_tac (srw_ss()) [source_memory_write_ranges_def, inl_effect_outputs_def,
           occurrence_out_def, out_prov_def, out_taint_def, eval_operand_def, EL_MAP] >>
          disch_tac >>
          qpat_assum `MAP (op_prov g.if_occ) ops = HP` (SUBST1_TAC o SYM) >>
          qpat_assum `MAP (op_prov g.if_prov) ops = PG` (SUBST1_TAC o SYM) >>
          simp[EL_MAP] >>
          `inl_map_operand (\v. v) (EL k ops) = EL k ops` by
            (Cases_on `EL k ops` >> simp[inl_map_operand_def]) >>
          `op_taint (tn with t_var := g.if_tvar) (EL k ops) = {}` by
            (`op_taint (entry_taint with t_var := g.if_tvar) (EL k ops) = {}` by
               metis_tac[EL_MEM] >>
             Cases_on `EL k ops` >> fs[op_taint_def]) >>
          mp_tac (Q.INST [`f` |-> `g`, `op` |-> `EL k (ops:operand list)`,
                `x` |-> `EL k f.if_state.vs_params`] (SPEC_ALL inl_eval_operand)) >>
          impl_tac >- (fs[inl_R_def, LET_THM, inl_available_def] >> metis_tac[EL_MEM]) >>
          asm_simp_tac (srw_ss()) [GSYM inl_map_operand_case]) >>
      simp[LET_THM]) >>
  `k = LENGTH ops` by decide_tac >>
  `i.inst_opcode = RETPC_PARAM /\ j.inst_operands = [Lit 0w] /\ retpc_var f.if_fn v` by
    asm_simp_tac (srw_ss()) [EL_APPEND_EQN] >>
  `sp = update_var v f.if_state.vs_return_pc_token f.if_state /\
    step_inst_base j t = OK (update_var (f.if_var v) 0w t)` by
    gvs[step_inst_base_opcode_eqs, eval_operand_def] >>
  asm_simp_tac (srw_ss()) [inl_effect_result_def, LET_THM] >>
  mp_tac (Q.INST [`s'` |-> `sp`, `x` |-> `f.if_state.vs_return_pc_token`, `rest` |-> `[g]`,
                  `y` |-> `0w : bytes32`] (SPEC_ALL inl_R_write_result)) >>
  simp[LET_THM, source_memory_write_ranges_def, inl_effect_outputs_def]
QED


Theorem inl_site_clone_parameter_next:
  inliner_shape_ok C /\ inliner_input_guard C /\ fmp_free_ctx C /\
  inl_site_layout C C' id ist ist' site /\ vs.vs_vars = FEMPTY /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f [g] a suspended sites dyn /\
  (!cf op. MEM cf stk /\ MEM op cf.cf_inst.inst_operands ==>
    op_taint (entry_taint with t_var := cf.cf_tvar) op = {}) /\
  ~inl_cut_tail fn s /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginOrdinary fuel sp)) q /\
  is_param_opcode i.inst_opcode ==>
  ?b. inl_site_boundary vs C C' lo D site q n owner U B HP (occurrence_step owner HP H i sp)
       (f with <|if_state := sp with vs_inst_idx := SUC s.vs_inst_idx;
         if_tvar := (step_taint i s sp tn).t_var;
         if_prov := step_prov PG G i sp; if_occ := occurrence_step owner HP H i sp|>)
       [g] b suspended sites dyn /\
      ~inl_cut_tail fn (sp with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  PURE_REWRITE_TAC [joint_transition_ordinary] >>
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_x_assum `?inst'. active_inst fn inst' _ /\ _` strip_assume_tac >>
  rename1 `active_inst fn next (sp with vs_inst_idx := SUC s.vs_inst_idx)` >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_site_boundary_def]) >>
  drule_all inl_site_reachable_source >> strip_tac >>
  mp_tac (Q.INST [`C` |-> `reachable_ctx C`, `i` |-> `i`, `s` |-> `s`]
    (SPEC_ALL inl_active_ordinary_shape)) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `sp.vs_current_bb = s.vs_current_bb` by metis_tac[step_preserves_control_flow] >>
  `step_inst_base i s = OK sp` by metis_tac[step_inst_non_invoke] >>
  `i.inst_opcode <> PHI` by metis_tac[step_inst_ok_imp_not_phi] >>
  `next.inst_opcode <> PHI` by
    (mp_tac (Q.INST [`inst` |-> `i`] (SPEC_ALL inl_successor_nonphi)) >> simp[]) >>
  `~inl_cut_tail fn (sp with vs_inst_idx := SUC s.vs_inst_idx)` by
    (CCONTR_TAC >> pop_assum (assume_tac o REWRITE_RULE []) >>
     mp_tac (Q.INST [`t` |-> `sp with vs_inst_idx := SUC s.vs_inst_idx`]
       (SPEC_ALL inl_cut_tail_next)) >>
     impl_tac >- asm_simp_tac (srw_ss()) [] >>
     strip_tac >>
     `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
     `get_instruction bb s.vs_inst_idx = SOME i` by
       (mp_tac (Q.INST [`inst` |-> `i`] (SPEC_ALL active_inst_block_lookup)) >> simp[]) >>
     gvs[revert_forward_pair_def, is_param_opcode_def]) >>
  qpat_assum `occ_frame_reachable _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (assume_tac o MATCH_MP (SPEC_ALL inl_occ_source_calls)) >>
  `active_inst g.if_fn cf.cf_inst g.if_state /\ cf.cf_inst.inst_opcode = INVOKE /\
    ?nm ops. decode_invoke cf.cf_inst = SOME (nm,ops) /\
      eval_operands ops g.if_state = SOME s.vs_params /\
      MAP (op_prov g.if_occ) ops = HP /\ MAP (op_prov g.if_prov) ops = PG` by
    (qpat_assum `inl_source_calls _ _ _ _ _ _ _` mp_tac >>
     qpat_assum `stk = cf::stk'` (fn st =>
       qpat_assum `U = ofr::U'` (fn ut => PURE_REWRITE_TAC [st, ut, inl_source_calls_def])) >>
     strip_tac >> gvs[inl_saved_frame_def] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  mp_tac (Q.INST [`call_inst` |-> `cf.cf_inst`] (SPEC_ALL inl_site_clone_parameter_fetch)) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `cf.cf_inst.inst_operands = Label f.if_fn.fn_name::ops` by
    fs[decode_invoke_def, AllCaseEqs()] >>
  `g.if_var = I` by fs[inl_site_frame_position_def] >>
  `opaque_use_ok g.if_fn` by
    (qpat_assum `inl_site_layout _ _ _ _ _ _`
       (strip_assume_tac o BETA_RULE o PURE_REWRITE_RULE [inl_site_layout_def, LET_THM]) >>
     fs[inl_site_frame_position_def, inliner_shape_ok_def, LET_THM, EVERY_MEM] >>
     metis_tac[]) >>
  `!w. MEM (Var w) ops ==> ~retpc_var g.if_fn w` by
    (gen_tac >> strip_tac >> strip_tac >>
     `retpc_use_ok cf.cf_inst w` by
       metis_tac[opaque_use_ok_retpc_use, active_inst_mem_fn_insts, MEM] >>
     gvs[retpc_use_ok_def]) >>
  `!op. MEM op ops ==> op_taint (entry_taint with t_var := g.if_tvar) op = {}` by
    (rpt strip_tac >> fs[inl_saved_frame_def] >> metis_tac[MEM]) >>
  `i.inst_opcode = RETPC_PARAM ==> retpc_var f.if_fn v` by
    (strip_tac >> simp[retpc_var_def] >> irule (cj 1 copy_phi_var_rules) >>
     qexists_tac `i` >> metis_tac[active_inst_mem_fn_insts, MEM]) >>
  `a.ia_inst.inst_outputs = MAP f.if_var i.inst_outputs` by simp[] >>
  `inl_effect_outputs f [g] i a.ia_inst` by
    metis_tac[inl_site_effect_outputs] >>
  `inl_effect_result lo D tn sites dyn (inl_site_clone_ids site) f [g] HP PG i (OK sp)
      (step_inst_base a.ia_inst a.ia_state)` by
    (mp_tac (Q.INST [`k` |-> `s.vs_inst_idx`, `j` |-> `a.ia_inst`, `t` |-> `a.ia_state`,
       `clone_ids` |-> `inl_site_clone_ids site`, `v` |-> `v`, `ops` |-> `ops`]
       (SPEC_ALL inl_clone_parameter_effect)) >>
     impl_tac >- gvs[] >> simp[]) >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_effect_result_def, LET_THM]) >>
  rename1 `step_inst_base a.ia_inst a.ia_state = OK tp` >>
  `inl_dynamic_geometry (dyn_floor C vs) dyn sp tp` by
    (`sp.vs_fmp = s.vs_fmp /\ tp.vs_fmp = a.ia_state.vs_fmp` by
       (conj_tac >> irule taintAgreeTheory.step_inst_base_OK_fmp_frame
        >- (qexists_tac `i` >> Cases_on `s.vs_inst_idx < LENGTH ops'` >> simp[]) >>
        qexists_tac `a.ia_inst` >> simp[]) >>
     qpat_assum `inl_dynamic_geometry (dyn_floor C vs) dyn s a.ia_state`
       (fn th => PURE_REWRITE_TAC [inl_dynamic_geometry_def,
          ASSUME ``sp.vs_fmp = s.vs_fmp``, ASSUME ``tp.vs_fmp = a.ia_state.vs_fmp``] >>
          ACCEPT_TAC (REWRITE_RULE [inl_dynamic_geometry_def] th))) >>
  `inst_wf a.ia_inst` by
    simp[inst_wf_def] >>
  qpat_x_assum `q = _` SUBST_ALL_TAC >>
  asm_rewrite_tac[] >>
  mp_tac (Q.INST [`tfuel` |-> `0`, `fs` |-> `[g]`, `sites'` |-> `sites`, `dyn'` |-> `dyn`,
      `tn'` |-> `step_taint i s sp tn`, `G'` |-> `step_prov PG G i sp`,
      `H'` |-> `occurrence_step owner HP H i sp`, `B'` |-> `B`,
      `f'` |-> `f with <|if_state := sp; if_tvar := (step_taint i s sp tn).t_var;
        if_prov := step_prov PG G i sp; if_occ := occurrence_step owner HP H i sp|>`,
      `oms'` |-> `oms`, `om'` |-> `origin_step PG om i sp`, `hs'` |-> `hs`,
      `h'` |-> `h ++ [OriginOrdinary fuel sp; OriginObserve
       (OriginSnapshot fn PG (step_prov PG G i sp) (origin_step PG om i sp) next
          (sp with vs_inst_idx := SUC s.vs_inst_idx))]`]
      (SPEC_ALL inl_site_boundary_next)) >>
  impl_tac >-
    (Cases_on `s.vs_inst_idx < LENGTH ops'` >>
     fs[step_inst_non_invoke, is_terminator_def, is_param_opcode_def,
        occurrence_sites_step_def] >>
     qpat_assum `inl_R _ _ _ _ _ _ [_; g] tp`
       (fn th => PURE_REWRITE_TAC [GSYM (ASSUME ``f.if_state = s``),
         GSYM (ASSUME ``f.if_owner = owner``), GSYM (ASSUME ``f.if_occ = H``),
         GSYM (ASSUME ``f.if_prov = G``)] >> ACCEPT_TAC th)) >>
  simp[]
QED

Triviality inl_saved_source_state:
  inliner_shape_ok C /\ ~vs.vs_halted /\
  frame_reachable vs C (cf::stk) PG G tn fn i s ==>
  raw_reachable vs C cf.cf_fn cf.cf_inst cf.cf_state /\
  ~s.vs_halted /\ ~cf.cf_state.vs_halted /\
  s.vs_initial_fmp = cf.cf_state.vs_initial_fmp /\
  s.vs_call_ctx = cf.cf_state.vs_call_ctx /\
  s.vs_tx_ctx = cf.cf_state.vs_tx_ctx /\
  s.vs_block_ctx = cf.cf_state.vs_block_ctx /\
  s.vs_code = cf.cf_state.vs_code /\
  s.vs_data_section = cf.cf_state.vs_data_section /\
  s.vs_labels = cf.cf_state.vs_labels /\
  s.vs_prev_hashes = cf.cf_state.vs_prev_hashes
Proof
  strip_tac >>
  `EVERY wf_function C.ctx_functions` by fs[inliner_shape_ok_def, LET_THM] >>
  drule_all frame_reachable_prefix_stack >> strip_tac >>
  drule frameRawProjectionTheory.matched_prefix_stack_raw >> strip_tac >>
  qpat_assum `frame_reachable _ _ _ _ _ _ _ _ _` (fn th =>
    MAP_EVERY (fn lemma => strip_assume_tac (MATCH_MP lemma th))
      [ptrDisciplineEmptyTaintTheory.frame_reachable_initial_fmp,
       o1FrameLockstepTheory.frame_reachable_labels,
       frameExecutionHistoryTheory.frame_reachable_has_history]) >>
  drule reachableNonhaltedTheory.frame_reachable_nonhalted_stack >>
  simp[] >> strip_tac >>
  drule fnFramePrefixStackTheory.frame_history_readonly >> strip_tac >>
  `s.vs_data_section = cf.cf_state.vs_data_section` by
    (qpat_assum `EVERY _ (cf::stk)` (K ALL_TAC) >>
     fs[] >> metis_tac[o1SafeUptoTheory.raw_reachable_code_data]) >>
  fs[]
QED

Triviality inl_alloca_cache_ids:
  alloca_cache_matches fn s ==>
  FDOM s.vs_allocas SUBSET
    {inst.inst_id | MEM inst (fn_insts fn) /\ inst.inst_opcode = ALLOCA}
Proof
  simp[alloca_cache_matches_def, SUBSET_DEF, FLOOKUP_DEF] >> rpt strip_tac >>
  Cases_on `s.vs_allocas ' x` >> metis_tac[]
QED



Triviality inl_site_return_ids:
  inl_site_layout C C' id ist ist' site /\
  inl_site_frame_position site f [g] a /\
  alloca_cache_matches f.if_fn f.if_state /\
  alloca_cache_matches g.if_fn g.if_state ==>
  INJ f.if_alloca_id (FDOM f.if_state.vs_allocas) UNIV /\
  DISJOINT (IMAGE f.if_alloca_id (FDOM f.if_state.vs_allocas)) (inl_paid_allocas [g]) /\
  IMAGE f.if_alloca_id (FDOM f.if_state.vs_allocas) SUBSET inl_site_clone_ids site
Proof
  simp_tac (srw_ss()) [inl_site_frame_position_def, inl_site_layout_def, LET_THM] >>
  strip_tac >>
  `inl_paid_allocas [g] = FDOM g.if_state.vs_allocas` by
    (qpat_assum `g.if_alloca_id = I` (fn th =>
       simp_tac (srw_ss()) [inl_paid_allocas_def, EXTENSION, th])) >>
  `FDOM f.if_state.vs_allocas SUBSET
     {inst.inst_id | MEM inst (fn_insts site.site_callee) /\ inst.inst_opcode = ALLOCA}` by
    (irule inl_alloca_cache_ids >>
     PURE_ONCE_REWRITE_TAC [GSYM (ASSUME ``f.if_fn = site.site_callee``)] >>
     first_assum ACCEPT_TAC) >>
  `FDOM g.if_state.vs_allocas SUBSET
     {inst.inst_id | MEM inst (fn_insts site.site_caller) /\ inst.inst_opcode = ALLOCA}` by
    (irule inl_alloca_cache_ids >>
     PURE_ONCE_REWRITE_TAC [GSYM (ASSUME ``g.if_fn = site.site_caller``)] >>
     first_assum ACCEPT_TAC) >>
  `IMAGE site.site_alloca (FDOM f.if_state.vs_allocas) SUBSET inl_site_clone_ids site` by
    (PURE_REWRITE_TAC [inl_site_clone_ids_def] >> irule IMAGE_SUBSET >>
     first_assum ACCEPT_TAC) >>
  conj_tac >- (irule INJ_SUBSET >> goal_assum drule >> qexists_tac `UNIV:num set` >> simp[]) >>
  asm_rewrite_tac[] >> irule SUBSET_DISJOINT >> goal_assum drule >> asm_rewrite_tac[]
QED

Triviality inl_site_return_bindings:
  ret.iret_adopt_fmp = NONE /\
  bind_outputs outs ret.iret_values (adopt_return_fmp ret (merge_callee_state s w)) = SOME u ==>
  u.vs_current_bb = s.vs_current_bb /\ u.vs_inst_idx = s.vs_inst_idx /\
  u.vs_labels = s.vs_labels /\ u.vs_params = s.vs_params /\
  u.vs_fmp = s.vs_fmp /\ u.vs_allocas = s.vs_allocas /\
  u.vs_alloca_next = s.vs_alloca_next /\
  FDOM u.vs_vars = FDOM s.vs_vars UNION set outs
Proof
  simp_tac (srw_ss()) [adopt_return_fmp_def] >>
  strip_tac >>
  qpat_assum `bind_outputs _ _ _ = SOME u`
    (strip_assume_tac o MATCH_MP (SPEC_ALL bind_outputs_fdom)) >>
  qpat_assum `bind_outputs _ _ _ = SOME u`
    (mp_tac o MATCH_MP (SPEC_ALL o1LowerDloadJointRestoreTheory.ld_bind_outputs_vars_only)) >>
  disch_then (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
  fs[merge_callee_state_def]
QED

Triviality inl_site_clone_resume_effect:
  inliner_shape_ok C /\ fmp_free_ctx C /\ ~vs.vs_halted /\
  vs.vs_allocas = FEMPTY /\ vs.vs_vars = FEMPTY /\
  inl_site_layout C C' id ist ist' site /\
  inl_site_boundary vs C C' lo D site (JointConfig (cf::stk) PG G tn fn i s oms om hs h)
    n owner (ofr::U) B HP H f [g] a suspended sites dyn /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) (ofr::U)) H G /\
  taint_ok fn tn i s /\ w2n cf.cf_state.vs_fmp <= w2n a.ia_state.vs_fmp /\
  joint_transition C (JointConfig (cf::stk) PG G tn fn i s oms om hs h)
    (SOME (OriginResume fuel fn i s ret send post)) q ==>
  ?next t.
    active_inst cf.cf_fn next (post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx) /\
    ret.iret_adopt_fmp = NONE /\ send = s /\
    t.vs_fmp = a.ia_state.vs_fmp /\ t.vs_params = a.ia_state.vs_params /\
    inl_available I (post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx) t /\
    inl_at_activation vs C' (a with <|ia_inst := next; ia_state := t|>) /\
    inl_site_frame_position site
      (g with if_state := post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx)
      [] (a with <|ia_inst := next; ia_state := t|>) /\
    inl_R lo D tn sites dyn (inl_site_clone_ids site)
      [g with <|if_state := post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx;
        if_occ := DRESTRICT g.if_occ (COMPL (set cf.cf_inst.inst_outputs));
        if_prov := DRESTRICT g.if_prov (COMPL (set cf.cf_inst.inst_outputs));
        if_tvar := DRESTRICT g.if_tvar (COMPL (set cf.cf_inst.inst_outputs))|>] t
Proof
  PURE_REWRITE_TAC [joint_transition_return] >>
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  pop_assum strip_assume_tac >>
  gvs[] >>
  rename1 `active_inst cf.cf_fn next (post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx)` >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_site_boundary_def]) >>
  mp_tac (Q.INST [`stk` |-> `cf::stk`, `U` |-> `ofr::U`] (SPEC_ALL inl_site_ret_operands)) >>
  impl_tac >- (simp[] >> qexists_tac `P` >> simp[]) >> strip_tac >>
  drule_all inl_site_reachable_source >> strip_tac >>
  qpat_assum `occ_frame_reachable _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o MATCH_MP (SPEC_ALL occ_frame_reachable_projection)) >>
  drule_all inl_saved_source_state >> strip_tac >>
  drule inl_reachable_stack_frontier >> simp[inl_stack_frontier_def] >> strip_tac >>
  `inl_saved_frame g cf ofr` by fs[] >>
  `alloca_cache_matches f.if_fn f.if_state /\ alloca_cache_matches g.if_fn g.if_state` by
    (fs[inl_saved_frame_def] >> metis_tac[inl_raw_alloca_cache]) >>
  drule_all inl_site_return_ids >> strip_tac >>
  qpat_assum `inl_site_layout _ _ _ _ _ _`
    (strip_assume_tac o BETA_RULE o PURE_REWRITE_RULE [inl_site_layout_def, LET_THM]) >>
  qpat_assum `inl_site_frame_position site f [g] a`
    (strip_assume_tac o REWRITE_RULE [inl_site_frame_position_def]) >>
  qpat_assum `inl_saved_frame g cf ofr`
    (strip_assume_tac o REWRITE_RULE [inl_saved_frame_def]) >>
  qpat_assum `inl_clone_pc _ _ _` (strip_assume_tac o REWRITE_RULE [inl_clone_pc_def]) >>
  qpat_assum `inl_at_activation _ _ a`
    (strip_assume_tac o REWRITE_RULE [inl_at_activation_def]) >>
  `wf_function fn /\ wf_function cf.cf_fn` by
    (conj_tac >- fs[o1_fn_shape_def] >>
     qpat_assum `wf_function site.site_caller` mp_tac >>
     qpat_assum `g.if_fn = site.site_caller` (fn h1 =>
       qpat_assum `g.if_fn = cf.cf_fn` (fn h2 =>
         PURE_ONCE_REWRITE_TAC [GSYM h1] >> PURE_REWRITE_TAC [h2])) >>
     simp[]) >>
  `ALL_DISTINCT (fn_labels fn) /\ ALL_DISTINCT (fn_labels cf.cf_fn)` by
    (qpat_assum `wf_function fn` (assume_tac o cj 1 o REWRITE_RULE [wf_function_def]) >>
     qpat_assum `wf_function cf.cf_fn` (assume_tac o cj 1 o REWRITE_RULE [wf_function_def]) >>
     asm_rewrite_tac[]) >>
  mp_tac (Q.INST [`inst` |-> `i`] (SPEC_ALL active_inst_block_lookup)) >>
  impl_tac >- simp[] >> strip_tac >>
  `MEM s.vs_current_bb (fn_labels fn) /\ bb_well_formed bb` by
    (conj_tac >- (simp[fn_labels_def] >> metis_tac[stackPlanGenTheory.lookup_block_mem_fn_labels]) >>
     qpat_assum `wf_function fn` (mp_tac o cj 3 o REWRITE_RULE [wf_function_def]) >>
     metis_tac[lookup_block_MEM]) >>
  `post.vs_current_bb = cf.cf_state.vs_current_bb` by
    (qpat_assum `bind_outputs _ _ _ = SOME post`
       (mp_tac o Q.AP_TERM `\x:venom_state. x.vs_current_bb` o
        MATCH_MP o1LowerDloadJointRestoreTheory.ld_bind_outputs_vars_only) >>
     simp[adopt_return_fmp_def, merge_callee_state_def]) >>
  `cf.cf_fn = site.site_caller /\
    cf.cf_state.vs_current_bb = site.site_block.bb_label /\
    cf.cf_state.vs_inst_idx = site.site_index` by metis_tac[] >>
  `get_instruction site.site_block (SUC site.site_index) = SOME next` by
    (mp_tac (Q.INST [`inst` |-> `next`,
        `s` |-> `post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx`,
        `fn` |-> `cf.cf_fn`] (SPEC_ALL active_inst_block_lookup)) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     simp[] >> strip_tac >> gvs[]) >>
  `active_inst cf.cf_fn cf.cf_inst cf.cf_state` by
    metis_tac[contextRawReachableTheory.raw_reachable_active] >>
  `get_instruction site.site_block site.site_index = SOME cf.cf_inst` by
    (mp_tac (Q.INST [`inst` |-> `cf.cf_inst`, `fn` |-> `cf.cf_fn`,
          `s` |-> `cf.cf_state`] (SPEC_ALL active_inst_block_lookup)) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     simp[] >> strip_tac >> gvs[]) >>
  `cf.cf_inst.inst_opcode = INVOKE` by gvs[] >>
  `ALL_DISTINCT cf.cf_inst.inst_outputs /\
    !v. MEM v cf.cf_inst.inst_outputs ==> ~isPREFIX site.site_prefix v` by
    (`MEM cf.cf_inst (fn_insts cf.cf_fn)` by metis_tac[active_inst_mem_fn_insts] >>
     fs[inliner_shape_ok_def, LET_THM, EVERY_MEM] >> metis_tac[]) >>
  `!v. MEM v cf.cf_inst.inst_outputs ==>
        ~MEM (Var v) (MAP (clone_operand site.site_prefix (fn_labels fn)) ops)` by
    (simp[MEM_MAP] >> rpt strip_tac >>
     Cases_on `y` >> gvs[clone_operand_def, AllCaseEqs()] >>
     metis_tac[isPREFIX_STRCAT]) >>
  `~a.ia_state.vs_halted` by
    (qpat_assum `inl_R _ _ _ _ _ _ _ _`
       (mp_tac o SIMP_RULE (srw_ss()) [inl_R_def, LET_THM]) >> simp[]) >>
  mp_tac (Q.INST [`inst` |-> `i:instruction`]
    (Q.INST [`caller` |-> `cf.cf_fn`, `callee` |-> `fn`, `fn'` |-> `a.ia_fn`,
       `site_id` |-> `id`, `i` |-> `site.site_index`, `source` |-> `site.site_block`,
       `cb` |-> `bb`, `lbl` |-> `s.vs_current_bb`, `t` |-> `a.ia_state`,
       `outs` |-> `cf.cf_inst.inst_outputs`, `s'` |-> `post`, `entry` |-> `a.ia_entry`,
       `j` |-> `a.ia_inst`, `clone_ids` |-> `inl_site_clone_ids site`,
       `p` |-> `site.site_prefix`, `r` |-> `site.site_return`] (SPEC_ALL inl_site_clone_return_effect))) >>
  impl_tac >-
    (qpat_assum `get_instruction site.site_block site.site_index = SOME cf.cf_inst`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [get_instruction_def, AllCaseEqs()]) >>
     fs[step_inst_non_invoke, op_taint_def] >> metis_tac[ADD_COMM]) >>
  strip_tac >>
  `inl_available I (post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx) t'` by
    (mp_tac (Q.INST [`sp` |-> `post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx`,
        `f` |-> `I:string -> string`, `s` |-> `cf.cf_state`,
        `t` |-> `a.ia_state`, `tp` |-> `t'`, `outs` |-> `cf.cf_inst.inst_outputs`]
       (SPEC_ALL inl_available_outputs)) >>
     impl_tac
     >- (`post.vs_labels = cf.cf_state.vs_labels /\
            FDOM post.vs_vars = FDOM cf.cf_state.vs_vars UNION set cf.cf_inst.inst_outputs` by
           metis_tac[inl_site_return_bindings] >>
         `cf.cf_state.vs_labels = a.ia_state.vs_labels` by metis_tac[inl_available_def] >>
         fs[]) >>
     simp[]) >>
  qexistsl_tac [`next`,`t'`] >>
  simp_tac (srw_ss()) [inl_at_activation_def, inl_site_frame_position_def,
     ASSUME ``g.if_fn = site.site_caller``, ASSUME ``g.if_state = cf.cf_state``] >>
  rpt conj_tac >> FIRST [first_assum ACCEPT_TAC,
    qpat_assum `inl_caller_pc _ _ _ _ t'`
      (ACCEPT_TAC o PURE_REWRITE_RULE [ASSUME ``g.if_state = cf.cf_state``]),
    qpat_assum `inl_R _ _ _ _ _ _ [_] t'`
      (ACCEPT_TAC o PURE_REWRITE_RULE [ASSUME ``g.if_state = cf.cf_state``])]
QED

Theorem inl_site_clone_resume_prefix:
  inliner_shape_ok C /\ fmp_free_ctx C /\ ~vs.vs_halted /\
  vs.vs_allocas = FEMPTY /\ vs.vs_vars = FEMPTY /\
  inl_site_layout C C' id ist ist' site /\
  inl_site_boundary vs C C' lo D site (JointConfig (cf::stk) PG G tn fn i s oms om hs h)
    n owner (ofr::U) B HP H f [g] a suspended sites dyn /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) (ofr::U)) H G /\
  taint_ok fn tn i s /\ w2n cf.cf_state.vs_fmp <= w2n a.ia_state.vs_fmp /\
  joint_transition C (JointConfig (cf::stk) PG G tn fn i s oms om hs h)
    (SOME (OriginResume fuel fn i s ret send post)) q ==>
  ?next t.
    active_inst cf.cf_fn next (post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx) /\
    ret.iret_adopt_fmp = NONE /\ send = s /\
    inl_at_activation vs C' (a with <|ia_inst := next; ia_state := t|>) /\
    inl_site_frame_position site
      (g with if_state := post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx)
      [] (a with <|ia_inst := next; ia_state := t|>) /\
    inl_R lo D tn sites dyn (inl_site_clone_ids site)
      [g with <|if_state := post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx;
        if_occ := DRESTRICT g.if_occ (COMPL (set cf.cf_inst.inst_outputs));
        if_prov := DRESTRICT g.if_prov (COMPL (set cf.cf_inst.inst_outputs));
        if_tvar := DRESTRICT g.if_tvar (COMPL (set cf.cf_inst.inst_outputs))|>] t
Proof
  disch_tac >> mp_tac (SPEC_ALL inl_site_clone_resume_effect) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  strip_tac >> qexistsl_tac [`next`,`t`] >> asm_rewrite_tac[]
QED

Triviality inl_site_return_geometry:
  inl_dynamic_geometry fl dyn s t /\
  w2n t.vs_fmp <= w2n v.vs_fmp ==>
  inl_dynamic_geometry fl
    (DRESTRICT dyn {k | FST k + SND k <= w2n u.vs_fmp}) u v
Proof
  simp[inl_dynamic_geometry_def, FLOOKUP_DRESTRICT] >>
  rpt strip_tac >> gvs[AllCaseEqs()] >> metis_tac[LESS_EQ_TRANS]
QED

Triviality inl_site_return_static_maps:
  ld_joint_erasure sites B /\
  ld_joint_geometry sites (FEMPTY : (num # num) |-> (num # num)) lo (owner::older) /\
  (active ==> ld_dyn_floor_ok fl lo sites (FEMPTY : (num # num) |-> (num # num))) ==>
  ld_joint_erasure (DRESTRICT sites {k | FST k <> owner}) (DRESTRICT B {k | FST k <> owner}) /\
  ld_joint_geometry (DRESTRICT sites {k | FST k <> owner})
    (FEMPTY : (num # num) |-> (num # num)) lo older /\
  (active ==> ld_dyn_floor_ok fl lo (DRESTRICT sites {k | FST k <> owner})
    (FEMPTY : (num # num) |-> (num # num)))
Proof
  strip_tac >> conj_tac >- metis_tac[o1LowerDloadJointPopTheory.ld_joint_erasure_restrict] >>
  conj_tac
  >- (drule o1LowerDloadJointPopTheory.ld_joint_geometry_drop_owner >> simp[]) >>
  simp[ld_dyn_floor_ok_def, FLOOKUP_DRESTRICT] >>
  rpt strip_tac >> gvs[ld_dyn_floor_ok_def, AllCaseEqs()] >> metis_tac[]
QED

Triviality inl_saved_activations_drop_owner:
  !suspended child stk U sites dyn owner.
    inl_saved_activations vs C lo D site sites dyn child stk U suspended /\
    ~MEM owner (MAP (\u. u.of_owner) U) ==>
    inl_saved_activations vs C lo D site (DRESTRICT sites {k | FST k <> owner})
      dyn child stk U suspended
Proof
  Induct >> simp[inl_saved_activations_def] >>
  gen_tac >> PairCases_on `h` >>
  simp_tac (srw_ss()) [inl_saved_activations_def] >>
  rpt gen_tac >> strip_tac >>
  rpt (goal_assum drule) >> simp[] >>
  conj_tac
  >- (simp[SUBMAP_FLOOKUP_EQN, FLOOKUP_DRESTRICT] >> rpt strip_tac >>
      `x IN FDOM sites0` by fs[FLOOKUP_DEF] >>
      fs[SUBMAP_FLOOKUP_EQN] >> metis_tac[]) >>
  conj_tac >- metis_tac[] >>
  Cases_on `h1` >> gvs[] >>
  Cases_on `t` >> gvs[] >>
  rpt (goal_assum drule) >> simp[]
QED

Triviality inl_saved_activations_cap_dyn:
  inl_saved_activations vs C lo D site sites dyn child stk U suspended /\
  EVERY (\cf. w2n cf.cf_state.vs_fmp <= cap) stk ==>
  inl_saved_activations vs C lo D site sites
    (DRESTRICT dyn {k | FST k + SND k <= cap}) child stk U suspended
Proof
  Cases_on `suspended` >> simp[inl_saved_activations_def] >> PairCases_on `h` >>
  simp_tac (srw_ss()) [inl_saved_activations_def] >> strip_tac >>
  rpt (goal_assum drule) >> simp[] >>
  conj_tac
  >- (simp[SUBMAP_FLOOKUP_EQN, FLOOKUP_DRESTRICT] >>
      Cases >> rpt strip_tac >> fs[SUBMAP_FLOOKUP_EQN, inl_saved_frame_def] >>
      `w2n h0.if_state.vs_fmp <= cap` by gvs[] >>
      `q + r <= w2n h0.if_state.vs_fmp` by
        (qpat_assum `!b z c. FLOOKUP dyn0 (b,z) = SOME c ==> _`
          (qspecl_then [`q`, `r`, `y`] mp_tac) >> simp[]) >>
      decide_tac) >>
  metis_tac[]
QED

Triviality inl_saved_activations_restrict:
  inl_saved_activations vs C lo D site sites dyn child stk U suspended /\
  ~MEM owner (MAP (\u. u.of_owner) U) /\
  EVERY (\cf. w2n cf.cf_state.vs_fmp <= cap) stk ==>
  inl_saved_activations vs C lo D site (DRESTRICT sites {k | FST k <> owner})
    (DRESTRICT dyn {k | FST k + SND k <= cap}) child stk U suspended
Proof
  metis_tac[inl_saved_activations_drop_owner, inl_saved_activations_cap_dyn]
QED

Triviality inl_param_values_restrict:
  inl_param_values sites dyn HP PG src dst /\
  (!id. MEM (SOME id) HP ==> id IN keep) /\
  (!k b z. k < LENGTH PG /\ EL k PG = SOME (b,z) /\
    (LENGTH HP <= k \/ EL k HP = NONE) /\ z <> 0 ==> (b,z) IN live) ==>
  inl_param_values (DRESTRICT sites keep) (DRESTRICT dyn live) HP PG src dst
Proof
  simp[inl_param_values_def] >> strip_tac >>
  gen_tac >> strip_tac >>
  qabbrev_tac `h = if k < LENGTH HP then EL k HP else NONE` >>
  qabbrev_tac `p = if k < LENGTH PG then EL k PG else NONE` >>
  `!id. h = SOME id ==> id IN keep` by
    (simp[Abbr`h`, AllCaseEqs()] >> metis_tac[EL_MEM]) >>
  `!b z. h = NONE /\ p = SOME (b,z) /\ z <> 0 ==> (b,z) IN live` by
    (simp[Abbr`h`, Abbr`p`, AllCaseEqs()] >>
     rpt strip_tac >> first_x_assum irule >> metis_tac[NOT_LESS]) >>
  qpat_assum `!k. k < LENGTH src ==> _` (qspec_then `k` mp_tac) >>
  qpat_x_assum `Abbrev (h = _)` (PURE_REWRITE_TAC o single o GSYM o
    REWRITE_RULE [markerTheory.Abbrev_def]) >>
  qpat_x_assum `Abbrev (p = _)` (PURE_REWRITE_TAC o single o GSYM o
    REWRITE_RULE [markerTheory.Abbrev_def]) >>
  impl_tac >- simp[] >>
  Cases_on `h` >> Cases_on `p` >>
  gvs[inl_value_agree_def, ld_value_agree_def, FLOOKUP_DRESTRICT,
    pairTheory.pair_CASE_def] >> PairCases_on `x` >> fs[] >> metis_tac[]
QED


Theorem inl_site_clone_resume_next:
  inliner_shape_ok C /\ fmp_free_ctx C /\ ~vs.vs_halted /\
  vs.vs_allocas = FEMPTY /\ vs.vs_vars = FEMPTY /\
  inl_site_layout C C' id ist ist' site /\
  inl_site_boundary vs C C' lo D site (JointConfig (cf::stk) PG G tn fn i s oms om hs h)
    n owner (ofr::U) B HP H f [g] a suspended sites dyn /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_annotation_ok (dyn_floor C vs) n owner (ofr::U) B HP H (cf::stk) PG G s /\
  taint_ok fn tn i s /\ w2n cf.cf_state.vs_fmp <= w2n a.ia_state.vs_fmp /\
  EVERY (\fr. w2n fr.cf_state.vs_fmp <= w2n cf.cf_state.vs_fmp) stk /\
  (!v b z. FLOOKUP ofr.of_prov v = NONE /\ FLOOKUP cf.cf_prov v = SOME (b,z) /\
           z <> 0 ==> b+z <= w2n cf.cf_state.vs_fmp) /\
  (!k b z. k < LENGTH cf.cf_params /\ EL k cf.cf_params = SOME (b,z) /\
    (LENGTH ofr.of_params <= k \/ EL k ofr.of_params = NONE) /\ z <> 0 ==>
    b+z <= w2n cf.cf_state.vs_fmp) /\
  joint_transition C (JointConfig (cf::stk) PG G tn fn i s oms om hs h)
    (SOME (OriginResume fuel fn i s ret send post)) q ==>
  ?b. inl_site_boundary vs C C' lo D site q n ofr.of_owner U
      (DRESTRICT B {k | FST k <> owner}) ofr.of_params
      (DRESTRICT ofr.of_prov (COMPL (set cf.cf_inst.inst_outputs)))
      (g with <|if_state := post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx;
        if_occ := DRESTRICT ofr.of_prov (COMPL (set cf.cf_inst.inst_outputs));
        if_prov := DRESTRICT cf.cf_prov (COMPL (set cf.cf_inst.inst_outputs));
        if_tvar := DRESTRICT cf.cf_tvar (COMPL (set cf.cf_inst.inst_outputs))|>)
      [] b suspended (DRESTRICT sites {k | FST k <> owner})
      (DRESTRICT dyn {k | FST k + SND k <= w2n cf.cf_state.vs_fmp})
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) (ofr::U)) H G` by
    fs[occurrence_annotation_ok_def] >>
  mp_tac (SPEC_ALL inl_site_clone_resume_effect) >>
  impl_tac >- (simp[] >> qexists_tac `P` >> simp[]) >>
  disch_then (qx_choosel_then [`j`,`t`] strip_assume_tac) >>
  qpat_assum `joint_transition _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [joint_transition_return]) >>
  gvs[] >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_site_boundary_def]) >>
  `inl_saved_frame g cf ofr` by fs[] >>
  `wf_function cf.cf_fn` by
    (drule_all inl_site_reachable_source >> strip_tac >>
     drule occ_frame_reachable_projection >> strip_tac >>
     `raw_reachable vs C cf.cf_fn cf.cf_inst cf.cf_state` by
       metis_tac[inl_saved_source_state] >>
     `MEM cf.cf_fn C.ctx_functions` by
       metis_tac[raw_reachable_lookup, lookup_function_MEM] >>
     fs[inliner_shape_ok_def, LET_THM, EVERY_MEM]) >>
  `j = inst'` by
    (`ALL_DISTINCT (fn_labels cf.cf_fn)` by fs[wf_function_def] >>
     MAP_EVERY (fn v => qpat_assum v (fn h =>
       strip_assume_tac (MATCH_MP active_inst_block_lookup
         (CONJ (ASSUME ``ALL_DISTINCT (fn_labels cf.cf_fn)``) h))))
       [`active_inst cf.cf_fn j _`, `active_inst cf.cf_fn inst' _`] >>
     metis_tac[optionTheory.SOME_11]) >>
  qabbrev_tac `sp = post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx` >>
  qabbrev_tac `st = DRESTRICT sites {k | FST k <> owner}` >>
  qabbrev_tac `dy = DRESTRICT dyn {k | FST k + SND k <= w2n cf.cf_state.vs_fmp}` >>
  `sp.vs_fmp = cf.cf_state.vs_fmp /\ sp.vs_params = cf.cf_state.vs_params` by
    (simp[Abbr`sp`] >> metis_tac[inl_site_return_bindings]) >>
  `~MEM owner (MAP (\u. u.of_owner) (ofr::U))` by fs[occurrence_annotation_ok_def] >>
  qpat_assum `inl_saved_frame g cf ofr`
    (strip_assume_tac o REWRITE_RULE [inl_saved_frame_def]) >>
  `!key. MEM (SOME key) ofr.of_params ==> FST key <> owner` by
    (fs[occurrence_annotation_ok_def, occurrence_saved_ok_def] >>
     simp[MEM_EL] >> rpt strip_tac >>
     qpat_assum `LIST_REL _ ofr.of_params cf.cf_params`
       (mp_tac o REWRITE_RULE [LIST_REL_EL_EQN]) >>
     disch_then (fn th => mp_tac (Q.SPEC `n'` (cj 2 th))) >>
     `EL n' ofr.of_params = SOME key` by metis_tac[] >>
     impl_tac >- first_assum ACCEPT_TAC >>
     simp_tac (srw_ss()) [occurrence_param_ok_def,
       ASSUME ``EL n' ofr.of_params = SOME key``] >> metis_tac[]) >>
  `inl_param_values st dy ofr.of_params cf.cf_params sp.vs_params t.vs_params` by
    (simp_tac (srw_ss()) [Abbr`st`, Abbr`dy`,
        ASSUME ``sp.vs_params = cf.cf_state.vs_params``,
        ASSUME ``t.vs_params = a.ia_state.vs_params``] >>
     irule inl_param_values_restrict >> simp[] >> metis_tac[]) >>
  qabbrev_tac `gp = g with <|if_state := sp;
        if_occ := DRESTRICT ofr.of_prov (COMPL (set cf.cf_inst.inst_outputs));
        if_prov := DRESTRICT cf.cf_prov (COMPL (set cf.cf_inst.inst_outputs));
        if_tvar := DRESTRICT cf.cf_tvar (COMPL (set cf.cf_inst.inst_outputs))|>` >>
  `inl_R lo D tn st dy (inl_site_clone_ids site) [gp] t` by
    (simp_tac (srw_ss()) [Abbr`st`, Abbr`dy`] >>
     irule inl_R_restrict_maps >>
     simp[Abbr`gp`, FLOOKUP_DRESTRICT] >>
     conj_tac >- (rpt strip_tac >> fs[] >> metis_tac[]) >>
     fs[occurrence_annotation_ok_def, occurrence_saved_ok_def, occurrence_env_ok_def] >>
     rpt strip_tac >> gvs[AllCaseEqs()] >> metis_tac[]) >>
  `ld_joint_erasure st (DRESTRICT B {k | FST k <> owner}) /\
    ld_joint_geometry st (FEMPTY : (num # num) |-> (num # num)) lo
      (ofr.of_owner::MAP (\u. u.of_owner) U) /\
    (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo st
      (FEMPTY : (num # num) |-> (num # num)))` by
    (mp_tac (Q.INST [`older` |-> `ofr.of_owner::MAP (\u. u.of_owner) U`,
        `active` |-> `ctx_has_dalloca C`, `fl` |-> `dyn_floor C vs`]
       (SPEC_ALL inl_site_return_static_maps)) >>
     simp_tac (srw_ss()) [Abbr`st`] >> impl_tac >- asm_rewrite_tac[] >> simp[]) >>
  qexists_tac `a with <|ia_inst := j; ia_state := t|>` >>
  simp_tac (srw_ss()) [inl_site_boundary_def, Abbr`gp`, inl_R_update_tvar] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (simp_tac (srw_ss()) [Abbr`sp`] >>
      irule occ_frame_reachable_ret >> metis_tac[])
  >- (qpat_assum `inl_site_frame_position site (g with if_state := _) [] _`
        mp_tac >> simp_tac (srw_ss()) [inl_site_frame_position_def,
          ASSUME ``g.if_fn = cf.cf_fn``, ASSUME ``j = inst'``])
  >- (qpat_assum `inl_site_frame_position site (g with if_state := _) [] _`
        mp_tac >> simp_tac (srw_ss()) [inl_site_frame_position_def] >>
        strip_tac >> asm_rewrite_tac[])
  >- (simp_tac (srw_ss()) [Abbr`dy`, GSYM (ASSUME ``sp.vs_fmp = cf.cf_state.vs_fmp``)] >>
      irule inl_site_return_geometry >> qexistsl_tac [`s`, `a.ia_state`] >> simp[]) >>
  simp_tac (srw_ss()) [Abbr`st`, Abbr`dy`] >>
  irule inl_saved_activations_restrict >>
  fs[] >> irule inl_saved_activations_step >>
  qexistsl_tac [`a`, `dyn`, `sites`] >> simp[]
QED

Triviality inl_site_retained_ret_effect:
  inliner_shape_ok C /\ fmp_free_ctx C /\
  inl_site_layout C C' id ist ist' site /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f [] a suspended sites dyn /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  taint_ok fn tn i s /\ step_inst fuel C i s = IntRet ret send ==>
  step_inst_base a.ia_inst a.ia_state = IntRet ret a.ia_state /\
  ret.iret_adopt_fmp = NONE /\ send = s /\ wf_function a.ia_fn
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
  drule_all inl_site_reachable_source >> strip_tac >>
  `wf_function fn /\ active_inst fn i s` by
    (fs[o1_fn_shape_def] >> metis_tac[contextRawReachableTheory.raw_reachable_active]) >>
  `wf_function a.ia_fn` by metis_tac[inl_site_position_wf] >>
  mp_tac (SPEC_ALL inl_site_ret_operands) >>
  impl_tac >- (simp[] >> qexists_tac `P` >> simp[]) >>
  strip_tac >>
  `?j. active_inst a.ia_fn j a.ia_state /\ j = i` by
    (qpat_assum `inl_site_frame_position site f [] a`
       (mp_tac o REWRITE_RULE [inl_site_frame_position_def]) >>
     Cases_on `fn = site.site_caller`
     >- (simp[] >> strip_tac >>
         `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
         drule_all active_inst_block_lookup >> strip_tac >>
         `s.vs_current_bb = site.site_block.bb_label ==> s.vs_inst_idx <> site.site_index` by
           (qpat_assum `inl_site_layout _ _ _ _ _ _`
              (strip_assume_tac o BETA_RULE o PURE_REWRITE_RULE [inl_site_layout_def, LET_THM]) >>
            strip_tac >> strip_tac >> gvs[]) >>
         mp_tac (Q.INST [`inst` |-> `i`, `l` |-> `s.vs_current_bb`, `k` |-> `s.vs_inst_idx`]
           (SPEC_ALL inl_site_layout_caller_inst)) >>
         impl_tac >- gvs[] >>
         fs[LET_THM, inl_caller_pc_def] >> metis_tac[contextCodegenRelPropsTheory.lookup_instruction_active]) >>
     simp[] >> strip_tac >> fs[active_inst_def] >> metis_tac[]) >>
  `a.ia_inst = i` by
    (gvs[inl_at_activation_def] >>
     `ALL_DISTINCT (fn_labels a.ia_fn) /\
      active_inst a.ia_fn a.ia_inst a.ia_state` by
       metis_tac[wf_function_def, execution_prefix_active] >>
     metis_tac[active_inst_block_lookup, optionTheory.SOME_11]) >>
  `?token. eval_operand pc a.ia_state = SOME token` by
    (qpat_assum `EVERY _ [f]` mp_tac >>
     fs[inl_site_frame_position_def, inl_available_def, eval_operand_def, lookup_var_def] >>
     Cases_on `pc` >> gvs[eval_operand_def, lookup_var_def, AllCaseEqs(), FLOOKUP_DEF] >>
     metis_tac[]) >>
  mp_tac (Q.INST [`inst` |-> `i`,`t` |-> `a.ia_state`] (SPEC_ALL inl_retained_ret_step)) >>
  impl_tac >-
    (qpat_assum `inl_R _ _ _ _ _ _ _ _`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_R_def, LET_THM]) >>
     fs[inl_site_frame_position_def, step_inst_non_invoke, op_taint_def]) >>
  simp[]
QED


Triviality inl_memory_agree_submaps:
  inl_site_memory_agree sites dyn lo mask sm tm /\
  sites0 SUBMAP sites /\ dyn0 SUBMAP dyn ==>
  inl_site_memory_agree sites0 dyn0 lo mask sm tm
Proof
  simp[inl_site_memory_agree_def, ld_memory_agree_def, SUBMAP_FLOOKUP_EQN] >>
  metis_tac[]
QED

Triviality inl_R_restore_static:
  inl_R lo D tn sites0 dyn clone_ids frames t /\ sites0 SUBMAP sites /\
  inl_site_memory_agree sites dyn lo tn.t_mem (HD frames).if_state.vs_memory t.vs_memory ==>
  inl_R lo D tn sites dyn clone_ids frames t
Proof
  simp_tac (srw_ss()) [inl_R_def, LET_THM, EVERY_MEM] >>
  strip_tac >> qpat_x_assum `frames = _` SUBST_ALL_TAC >>
  asm_rewrite_tac[] >> gen_tac >> strip_tac >> rename1 `MEM frm _` >>
  qpat_assum `!g. MEM g _ ==> _` (drule_then strip_assume_tac) >>
  conj_tac
  >- (mp_tac (Q.INST [`f'` |-> `frm:inl_frame`, `f` |-> `frm:inl_frame`,
       `t'` |-> `t:venom_state`, `sites` |-> `sites0`, `next` |-> `sites`,
       `next_dyn` |-> `dyn`] (SPEC_ALL inl_vars_agree_extend_maps)) >>
      simp[SUBMAP_REFL]) >>
  rpt strip_tac >> metis_tac[SUBMAP_FLOOKUP_EQN]
QED


Triviality inl_site_retained_bind:
  inl_R lo D saved sites0 dyn0 clone_ids (p::ps) b.ia_state /\
  inl_R lo D tn sites dyn clone_ids [f] a.ia_state /\
  sites0 SUBMAP sites /\ dyn0 SUBMAP dyn /\
  sites0 SUBMAP sites' /\ sites' SUBMAP sites /\
  p.if_state.vs_call_ctx = f.if_state.vs_call_ctx /\
  ret.iret_adopt_fmp = NONE /\
  b.ia_inst.inst_outputs = MAP p.if_var outs /\ ALL_DISTINCT outs /\
  INJ p.if_var UNIV UNIV /\
  (!g v k. MEM g ps /\ MEM v outs /\ k IN FDOM g.if_state.vs_vars ==>
    g.if_var k <> p.if_var v) /\
  bind_outputs outs ret.iret_values (merge_callee_state p.if_state f.if_state) =
    SOME post ==>
  ?tp. bind_outputs b.ia_inst.inst_outputs ret.iret_values
          (merge_callee_state b.ia_state a.ia_state) = SOME tp /\
       inl_R lo D tn sites' dyn0 clone_ids
        ((p with <|if_state := post;
            if_occ := DRESTRICT p.if_occ (COMPL (set outs));
            if_prov := DRESTRICT p.if_prov (COMPL (set outs));
            if_tvar := DRESTRICT p.if_tvar (COMPL (set outs))|>)::ps) tp /\
       post.vs_memory = f.if_state.vs_memory /\ tp.vs_memory = a.ia_state.vs_memory
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_assum `inl_R _ _ _ _ _ _ [f] _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_R_def, LET_THM]) >>
  `inl_site_memory_agree sites' dyn0 lo tn.t_mem f.if_state.vs_memory a.ia_state.vs_memory` by
    metis_tac[inl_memory_agree_submaps] >>
  `inl_site_memory_agree sites0 dyn0 lo tn.t_mem f.if_state.vs_memory a.ia_state.vs_memory` by
    metis_tac[inl_memory_agree_submaps] >>
  mp_tac (Q.INST [`before` |-> `saved`, `sites` |-> `sites0`, `dyn` |-> `dyn0`,
      `s` |-> `f.if_state`,`u` |-> `a.ia_state`,`t` |-> `b.ia_state`,
      `caller` |-> `p`,`fs` |-> `ps`,`s'` |-> `post`] (SPEC_ALL inl_retained_return)) >>
  impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >> strip_tac >>
  `post.vs_memory = f.if_state.vs_memory /\ t'.vs_memory = a.ia_state.vs_memory` by
    (conj_tac
     >- (qpat_assum `bind_outputs outs _ _ = SOME post`
           (mp_tac o Q.AP_TERM `\x:venom_state. x.vs_memory` o
             MATCH_MP (SPEC_ALL o1LowerDloadJointRestoreTheory.ld_bind_outputs_vars_only)) >>
         simp_tac (srw_ss()) [merge_callee_state_def]) >>
     qpat_assum `bind_outputs (MAP p.if_var outs) _ _ = SOME t'`
       (mp_tac o Q.AP_TERM `\x:venom_state. x.vs_memory` o
         MATCH_MP (SPEC_ALL o1LowerDloadJointRestoreTheory.ld_bind_outputs_vars_only)) >>
     simp_tac (srw_ss()) [merge_callee_state_def]) >>
  qexists_tac `t'` >> simp[] >>
  irule inl_R_restore_static >> conj_tac >- simp[] >> qexists_tac `sites0` >> simp[]
QED


Triviality inl_site_retained_position:
  inl_site_layout C C' id ist ist' site /\ wf_function p.if_fn /\
  inl_site_frame_position site p ps b /\ inl_at_activation vs C' b /\
  b.ia_inst.inst_opcode = INVOKE /\
  active_inst p.if_fn call p.if_state /\ call.inst_opcode = INVOKE ==>
  (ps = [] /\ p.if_fn = site.site_caller ==>
    ~(p.if_state.vs_current_bb = site.site_block.bb_label /\
      p.if_state.vs_inst_idx = site.site_index)) /\
  b.ia_inst.inst_outputs = MAP p.if_var call.inst_outputs
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `wf_function b.ia_fn` by metis_tac[inl_site_position_wf] >>
  `active_inst b.ia_fn b.ia_inst b.ia_state` by
    metis_tac[inl_at_activation_def, execution_prefix_active] >>
  `ALL_DISTINCT (fn_labels b.ia_fn) /\ ALL_DISTINCT (fn_labels p.if_fn)` by
    fs[wf_function_def] >>
  `!j. active_inst b.ia_fn j b.ia_state ==> j = b.ia_inst` by
    metis_tac[active_inst_block_lookup, optionTheory.SOME_11] >>
  `ps = [] /\ p.if_fn = site.site_caller ==>
    ~(p.if_state.vs_current_bb = site.site_block.bb_label /\
      p.if_state.vs_inst_idx = site.site_index)` by
    (strip_tac >> strip_tac >>
     `b.ia_fn = site.site_target /\
       b.ia_state.vs_current_bb = site.site_block.bb_label /\
       b.ia_state.vs_inst_idx = site.site_index` by
       fs[inl_site_frame_position_def, inl_caller_pc_def] >>
     qpat_assum `inl_site_layout _ _ _ _ _ _`
       (strip_assume_tac o BETA_RULE o PURE_REWRITE_RULE [inl_site_layout_def, LET_THM]) >>
     `?entry. fn_entry_label site.site_callee = SOME entry` by
       (fs[wf_function_def, fn_has_entry_def, fn_entry_label_def, entry_block_def] >>
        Cases_on `site.site_callee.fn_blocks` >> fs[]) >>
     rename1 `oEL k site.site_caller.fn_blocks = SOME site.site_block` >>
     mp_tac (Q.INST [`caller` |-> `site.site_caller`, `callee` |-> `site.site_callee`,
       `site_id` |-> `id`, `fn'` |-> `site.site_target`, `i` |-> `site.site_index`, `b` |-> `k`,
       `source` |-> `site.site_block`, `p` |-> `site.site_prefix`, `r` |-> `site.site_return`]
       (SPEC_ALL inl_site_invoke_fetch)) >>
     impl_tac >- (fs[wf_function_def] >> decide_tac) >>
     strip_tac >>
     `active_inst b.ia_fn jmp b.ia_state` by
       (irule contextCodegenRelPropsTheory.lookup_instruction_active >> metis_tac[]) >>
     res_tac >> gvs[]) >>
  asm_rewrite_tac[] >>
  qpat_assum `active_inst p.if_fn call p.if_state` (fn th =>
    strip_assume_tac (MATCH_MP active_inst_block_lookup
      (CONJ (ASSUME ``ALL_DISTINCT (fn_labels p.if_fn)``) th))) >>
  Cases_on `ps`
  >- (Cases_on `p.if_fn = site.site_caller`
      >- (mp_tac (Q.INST [`inst` |-> `call`, `l` |-> `p.if_state.vs_current_bb`,
            `k` |-> `p.if_state.vs_inst_idx`] (SPEC_ALL inl_site_layout_caller_inst)) >>
          impl_tac >- (fs[] >> metis_tac[]) >>
          strip_tac >> fs[inl_site_frame_position_def, inl_caller_pc_def, LET_THM] >>
          `active_inst b.ia_fn call b.ia_state` by
            (irule contextCodegenRelPropsTheory.lookup_instruction_active >> metis_tac[]) >>
          res_tac >> gvs[]) >>
      fs[inl_site_frame_position_def] >>
      `active_inst b.ia_fn call b.ia_state` by
        (irule contextCodegenRelPropsTheory.lookup_instruction_active >> metis_tac[]) >>
      res_tac >> gvs[]) >>
  fs[inl_site_frame_position_def, inl_clone_pc_def] >>
  qpat_assum `p.if_fn = site.site_callee` (RULE_ASSUM_TAC o ONCE_REWRITE_RULE o single) >>
  mp_tac (Q.INST [`inst` |-> `call`, `l` |-> `p.if_state.vs_current_bb`,
    `k` |-> `p.if_state.vs_inst_idx`] (SPEC_ALL inl_site_layout_clone_inst)) >>
  impl_tac >- simp[is_param_opcode_def] >> strip_tac >>
  `active_inst b.ia_fn j b.ia_state` by
    (irule contextCodegenRelPropsTheory.lookup_instruction_active >> metis_tac[]) >>
  res_tac >> gvs[inline_inst_fields_def, clone_instruction_def] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >> REFL_TAC
QED


Triviality inl_site_source_return_call:
  inliner_shape_ok C /\ frame_reachable vs C (cf::stk) PG G tn fn i s /\
  step_inst fuel C i s = IntRet ret send /\
  bind_outputs cf.cf_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state cf.cf_state send)) = SOME post ==>
  wf_function cf.cf_fn /\ active_inst cf.cf_fn cf.cf_inst cf.cf_state /\
  cf.cf_inst.inst_opcode = INVOKE /\
  ?k. step_inst k C cf.cf_inst cf.cf_state = OK post
Proof
  strip_tac >>
  `EVERY wf_function C.ctx_functions` by fs[inliner_shape_ok_def, LET_THM] >>
  drule_all frame_reachable_prefix_stack >> strip_tac >>
  fs[matched_prefix_stack_def] >>
  drule_all execution_prefix_return >> strip_tac >>
  drule_all matched_run_invoke_return >> simp[] >> metis_tac[]
QED

Triviality inl_site_target_return_call:
  inl_target_call C b a /\ inl_at_activation vs C a /\ wf_function a.ia_fn /\
  step_inst_base a.ia_inst a.ia_state = IntRet ret a.ia_state /\
  ret.iret_adopt_fmp = NONE /\
  bind_outputs b.ia_inst.inst_outputs ret.iret_values
    (merge_callee_state b.ia_state a.ia_state) = SOME tp ==>
  ?k. step_inst k C b.ia_inst b.ia_state = OK tp
Proof
  simp_tac (srw_ss()) [inl_target_call_def, inl_at_activation_def] >>
  strip_tac >>
  `a.ia_inst.inst_opcode <> INVOKE` by (strip_tac >> gvs[step_inst_base_opcode_eqs]) >>
  `step_inst 0 C a.ia_inst a.ia_state = IntRet ret a.ia_state` by
    simp[step_inst_non_invoke] >>
  drule_all execution_prefix_return >> strip_tac >>
  `bind_outputs b.ia_inst.inst_outputs ret.iret_values
      (adopt_return_fmp ret (merge_callee_state b.ia_state a.ia_state)) = SOME tp` by
    simp[adopt_return_fmp_def] >>
  drule_all matched_run_invoke_return >> metis_tac[]
QED


Theorem inl_site_retained_resume_next:
  inliner_shape_ok C /\ fmp_free_ctx C /\ ~vs.vs_halted /\ vs.vs_vars = FEMPTY /\
  inl_site_layout C C' id ist ist' site /\
  inl_site_boundary vs C C' lo D site (JointConfig (cf::stk) PG G tn fn i s oms om hs h)
    n owner (ofr::U) B HP H f [] a ((p,ps,b)::suspended) sites dyn /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_annotation_ok (dyn_floor C vs) n owner (ofr::U) B HP H (cf::stk) PG G s /\
  taint_ok fn tn i s /\
  joint_transition C (JointConfig (cf::stk) PG G tn fn i s oms om hs h)
    (SOME (OriginResume fuel fn i s ret send post)) q ==>
  ?b' dyn0. inl_site_boundary vs C C' lo D site q n ofr.of_owner U
      (DRESTRICT B {k | FST k <> owner}) ofr.of_params
      (DRESTRICT ofr.of_prov (COMPL (set cf.cf_inst.inst_outputs)))
      (p with <|if_state := post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx;
        if_occ := DRESTRICT ofr.of_prov (COMPL (set cf.cf_inst.inst_outputs));
        if_prov := DRESTRICT cf.cf_prov (COMPL (set cf.cf_inst.inst_outputs));
        if_tvar := DRESTRICT cf.cf_tvar (COMPL (set cf.cf_inst.inst_outputs))|>)
      ps b' suspended (DRESTRICT sites {k | FST k <> owner}) dyn0 /\
      dyn0 SUBMAP dyn
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) (ofr::U)) H G` by
    fs[occurrence_annotation_ok_def] >>
  `step_inst fuel C i s = IntRet ret send` by metis_tac[joint_transition_return, joint_config_11] >>
  mp_tac (Q.INST [`stk` |-> `cf::stk`, `U` |-> `ofr::U`,
      `suspended` |-> `(p,ps,b)::suspended`] (SPEC_ALL inl_site_retained_ret_effect)) >>
  impl_tac >- asm_rewrite_tac[] >>
  strip_tac >>
  qpat_assum `joint_transition _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [joint_transition_return]) >>
  gvs[] >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_site_boundary_def]) >>
  qpat_assum `inl_saved_activations _ _ _ _ _ _ _ a _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_saved_activations_def]) >>
  `inl_saved_frame p cf ofr` by fs[] >>
  qpat_assum `inl_saved_frame p cf ofr`
    (strip_assume_tac o REWRITE_RULE [inl_saved_frame_def]) >>
  `frame_reachable vs C (cf::stk) PG G tn fn i s` by
    metis_tac[occ_frame_reachable_projection] >>
  `wf_function cf.cf_fn /\ active_inst cf.cf_fn cf.cf_inst cf.cf_state /\
    cf.cf_inst.inst_opcode = INVOKE /\
    ?k. step_inst k C cf.cf_inst cf.cf_state = OK post` by
    metis_tac[inl_site_source_return_call] >>
  pop_assum strip_assume_tac >>
  `s.vs_call_ctx = cf.cf_state.vs_call_ctx` by metis_tac[inl_saved_source_state] >>
  `b.ia_inst.inst_opcode = INVOKE` by fs[inl_target_call_def] >>
  `(ps = [] /\ p.if_fn = site.site_caller ==>
    ~(p.if_state.vs_current_bb = site.site_block.bb_label /\
      p.if_state.vs_inst_idx = site.site_index)) /\
    b.ia_inst.inst_outputs = MAP p.if_var cf.cf_inst.inst_outputs` by
    (mp_tac (Q.INST [`call` |-> `cf.cf_inst`] (SPEC_ALL inl_site_retained_position)) >>
     impl_tac >- simp[] >> simp[]) >>
  `ALL_DISTINCT cf.cf_inst.inst_outputs` by
    (`MEM cf.cf_inst (fn_insts cf.cf_fn) /\ MEM cf.cf_fn (reachable_ctx C).ctx_functions` by
       (conj_tac >- metis_tac[active_inst_mem_fn_insts] >>
        metis_tac[inl_saved_source_state, inl_site_raw_reachable_member]) >>
     fs[inliner_shape_ok_def, LET_THM, EVERY_MEM] >> metis_tac[]) >>
  `INJ p.if_var UNIV UNIV /\
    !g v k. MEM g ps /\ MEM v cf.cf_inst.inst_outputs /\ k IN FDOM g.if_state.vs_vars ==>
      g.if_var k <> p.if_var v` by
    (Cases_on `ps` >- fs[inl_site_frame_position_def, INJ_I] >>
     rename1 `inl_site_frame_position site p (g::gs) b` >>
     `gs = [] /\ p.if_var = STRCAT site.site_prefix` by fs[inl_site_frame_position_def] >>
     `inl_vars_owned g.if_fn g.if_state` by
       (drule inl_reachable_vars_owned >> simp[] >>
        Cases_on `stk` >> gvs[inl_saved_frame_def] >> metis_tac[]) >>
     simp[INJ_DEF, STRCAT_11] >>
     metis_tac[inl_site_clone_namespace]) >>
  qabbrev_tac `st = DRESTRICT sites {k | FST k <> owner}` >>
  `~MEM owner (MAP (\u. u.of_owner) (ofr::U))` by fs[occurrence_annotation_ok_def] >>
  `sites0 SUBMAP st /\ st SUBMAP sites` by
    (conj_tac
     >- (simp[Abbr`st`, SUBMAP_FLOOKUP_EQN, FLOOKUP_DRESTRICT] >>
         rpt strip_tac >>
         `x IN FDOM sites0` by fs[FLOOKUP_DEF] >>
         fs[SUBMAP_FLOOKUP_EQN] >> metis_tac[]) >>
     simp[Abbr`st`, SUBMAP_FLOOKUP_EQN, FLOOKUP_DRESTRICT] >>
     rpt strip_tac >> gvs[AllCaseEqs()]) >>
  `bind_outputs cf.cf_inst.inst_outputs ret.iret_values (merge_callee_state p.if_state f.if_state) =
    SOME post` by
    (qpat_assum `bind_outputs _ _ (adopt_return_fmp _ _) = SOME post`
       (mp_tac o SIMP_RULE (srw_ss()) [adopt_return_fmp_def,
         ASSUME ``ret.iret_adopt_fmp = NONE``]) >>
     simp[]) >>
  mp_tac (Q.INST [`outs` |-> `cf.cf_inst.inst_outputs`, `sites'` |-> `st`,
     `saved` |-> `tn'`, `clone_ids` |-> `inl_site_clone_ids site`]
    (SPEC_ALL inl_site_retained_bind)) >>
  impl_tac >- (simp[] >> metis_tac[]) >>
  disch_then (qx_choose_then `tp` strip_assume_tac) >>
  `?tfuel. step_inst tfuel C' b.ia_inst b.ia_state = OK tp` by
    metis_tac[inl_site_target_return_call] >>
  pop_assum strip_assume_tac >>
  `~is_terminator cf.cf_inst.inst_opcode /\ ~is_terminator b.ia_inst.inst_opcode` by
    simp[is_terminator_def] >>
  `post.vs_current_bb = cf.cf_state.vs_current_bb` by metis_tac[step_preserves_control_flow] >>
  `inst'.inst_opcode <> PHI` by
    (irule inl_successor_nonphi >> qexistsl_tac [`cf.cf_fn`,`cf.cf_inst`,`cf.cf_state`,`post`] >>
     simp[]) >>
  mp_tac (Q.INST [`inst` |-> `cf.cf_inst`, `f` |-> `p`, `fs` |-> `ps`,
     `a` |-> `b`, `next` |-> `inst'`, `sp` |-> `post`, `fuel` |-> `k`]
    (SPEC_ALL inl_site_layout_next)) >>
  impl_tac >- (simp[is_terminator_def] >> metis_tac[]) >>
  disch_then (qx_choose_then `b'` strip_assume_tac) >>
  qabbrev_tac `sp = post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx` >>
  qabbrev_tac `pp = p with <|if_state := sp;
        if_occ := DRESTRICT ofr.of_prov (COMPL (set cf.cf_inst.inst_outputs));
        if_prov := DRESTRICT cf.cf_prov (COMPL (set cf.cf_inst.inst_outputs));
        if_tvar := DRESTRICT cf.cf_tvar (COMPL (set cf.cf_inst.inst_outputs))|>` >>
  `bind_outputs b.ia_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state b.ia_state a.ia_state)) = SOME tp` by
    (simp_tac (srw_ss()) [adopt_return_fmp_def, ASSUME ``ret.iret_adopt_fmp = NONE``] >>
     metis_tac[]) >>
  `sp.vs_fmp = p.if_state.vs_fmp /\ sp.vs_labels = p.if_state.vs_labels /\
    sp.vs_params = p.if_state.vs_params /\
    FDOM sp.vs_vars = FDOM p.if_state.vs_vars UNION set cf.cf_inst.inst_outputs` by
    (simp_tac (srw_ss()) [Abbr`sp`] >> metis_tac[inl_site_return_bindings]) >>
  `b'.ia_state.vs_fmp = b.ia_state.vs_fmp /\ b'.ia_state.vs_labels = b.ia_state.vs_labels /\
    b'.ia_state.vs_params = b.ia_state.vs_params /\
    FDOM b'.ia_state.vs_vars =
      FDOM b.ia_state.vs_vars UNION set (MAP p.if_var cf.cf_inst.inst_outputs)` by
    (qpat_assum `b'.ia_state = _` (fn eq => PURE_ONCE_REWRITE_TAC [eq]) >>
     simp_tac (srw_ss()) [] >> metis_tac[inl_site_return_bindings]) >>
  `EVERY (\r. inl_available r.if_var r.if_state b'.ia_state) (pp::ps)` by
    (simp_tac (srw_ss()) [Abbr`pp`, EVERY_MEM] >> conj_tac
     >- (mp_tac (Q.INST [`f` |-> `p.if_var`, `outs` |-> `cf.cf_inst.inst_outputs`,
           `s` |-> `p.if_state`, `t` |-> `b.ia_state`, `tp` |-> `b'.ia_state`]
           (SPEC_ALL inl_available_outputs)) >>
         impl_tac >- fs[inl_available_def] >> simp[]) >>
     rpt strip_tac >>
     `inl_available r.if_var r.if_state b.ia_state` by fs[EVERY_MEM] >>
     mp_tac (Q.INST [`f` |-> `r.if_var`, `outs` |-> `[]:string list`,
       `s` |-> `r.if_state`, `sp` |-> `r.if_state`, `t` |-> `b.ia_state`,
       `tp` |-> `b'.ia_state`] (SPEC_ALL inl_available_outputs)) >>
     impl_tac >- fs[inl_available_def] >> simp[]) >>
  `inl_dynamic_geometry (dyn_floor C vs) dyn0 sp b'.ia_state` by
    (fs[inl_dynamic_geometry_def, SUBMAP_FLOOKUP_EQN] >> metis_tac[]) >>
  `ld_joint_erasure st (DRESTRICT B {k | FST k <> owner}) /\
    ld_joint_geometry st (FEMPTY : (num # num) |-> (num # num)) lo
      (ofr.of_owner::MAP (\u. u.of_owner) U) /\
    (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo st
      (FEMPTY : (num # num) |-> (num # num)))` by
    (mp_tac (Q.INST [`older` |-> `ofr.of_owner::MAP (\u. u.of_owner) U`,
        `active` |-> `ctx_has_dalloca C`, `fl` |-> `dyn_floor C vs`]
       (SPEC_ALL inl_site_return_static_maps)) >>
     simp_tac (srw_ss()) [Abbr`st`] >> impl_tac >- asm_rewrite_tac[] >> simp[]) >>
  qexistsl_tac [`b'`,`dyn0`] >>
  simp_tac (srw_ss()) [inl_site_boundary_def, Abbr`pp`, inl_R_update_tvar] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (simp_tac (srw_ss()) [Abbr`sp`] >>
      irule occ_frame_reachable_ret >> metis_tac[])
  >- (qpat_x_assum `inl_site_frame_position site (p with if_state := _) ps b'` mp_tac >>
      Cases_on `ps` >>
      simp_tac (srw_ss()) [inl_site_frame_position_def, Abbr`sp`,
        ASSUME ``p.if_state = cf.cf_state``])
  >- (qpat_assum `b'.ia_state = _` (fn eq => PURE_ONCE_REWRITE_TAC [eq]) >>
      `post.vs_inst_idx = cf.cf_state.vs_inst_idx /\ tp.vs_inst_idx = b.ia_state.vs_inst_idx` by
        metis_tac[step_preserves_control_flow] >>
      qpat_assum `inl_R _ _ _ st dyn0 _ (_::ps) tp`
        (mp_tac o MATCH_MP (SPEC_ALL inl_R_next_inst)) >>
      simp[Abbr`sp`, next_inst_def, ADD1])
  >- (qpat_assum `EVERY _ (_::ps)` mp_tac >> simp_tac (srw_ss()) [])
  >- (qpat_assum `EVERY _ (_::ps)` mp_tac >> simp_tac (srw_ss()) [])
  >- (strip_tac >> fs[] >>
      irule inl_param_values_extend >> metis_tac[SUBMAP_REFL])
  >> qpat_x_assum `list_CASE ps _ _` mp_tac >>
  Cases_on `ps` >> simp_tac (srw_ss()) [] >> strip_tac
  >- (simp_tac (srw_ss()) [Abbr`st`] >>
      irule inl_saved_activations_drop_owner >> conj_tac >- fs[] >>
      irule inl_saved_activations_step >> metis_tac[SUBMAP_REFL]) >>
  Cases_on `t` >> fs[] >>
  rpt (goal_assum drule) >> simp[] >>
  conj_tac
  >- (irule inl_param_values_extend >> metis_tac[SUBMAP_REFL]) >>
  simp_tac (srw_ss()) [Abbr`st`] >>
  irule inl_saved_activations_drop_owner >> conj_tac >- fs[] >>
  irule inl_saved_activations_step >> metis_tac[SUBMAP_REFL]
QED

Triviality inl_invoke_continuation_no_cut:
  ALL_DISTINCT (fn_labels fn) /\ active_inst fn call s /\
  call.inst_opcode = INVOKE /\ t.vs_current_bb = s.vs_current_bb /\
  t.vs_inst_idx = SUC s.vs_inst_idx ==>
  ~inl_cut_tail fn t
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  CCONTR_TAC >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_cut_tail_def]) >>
  `get_instruction bb s.vs_inst_idx = SOME call` by
    metis_tac[active_inst_block_lookup, optionTheory.SOME_11] >>
  `i <= s.vs_inst_idx /\ s.vs_inst_idx <= j` by decide_tac >>
  qpat_assum `revert_forward_pair bb i j`
    (strip_assume_tac o MATCH_MP inl_revert_forward_ops) >>
  qpat_x_assum `!k. _` (qspec_then `s.vs_inst_idx` mp_tac) >>
  simp[MEM]
QED

Theorem inl_site_resume_no_cut:
  inliner_shape_ok C /\ occ_frame_reachable vs C (cf::stk) PG G tn fn i s n owner (ofr::U) B HP H /\
  joint_transition C (JointConfig (cf::stk) PG G tn fn i s oms om hs h)
    (SOME (OriginResume fuel fn i s ret send post)) q ==>
  ~inl_cut_tail cf.cf_fn (post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx)
Proof
  simp_tac (srw_ss()) [joint_transition_return] >> strip_tac >> gvs[] >>
  `frame_reachable vs C (cf::stk) PG G tn fn i s` by
    metis_tac[occ_frame_reachable_projection] >>
  drule_all inl_site_source_return_call >> strip_tac >>
  irule inl_invoke_continuation_no_cut >>
  conj_tac >- fs[wf_function_def] >>
  qexistsl_tac [`cf.cf_inst`, `cf.cf_state`] >> simp[] >>
  `~is_terminator cf.cf_inst.inst_opcode` by simp[is_terminator_def] >>
  metis_tac[step_preserves_control_flow]
QED


Triviality inl_site_immutable_operand:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  active_inst fn i s /\ opaque_use_ok fn /\ MEM i.inst_opcode [ILOAD;ISTORE] /\
  MEM op i.inst_operands /\ eval_operand op s = SOME x ==>
  op_prov G op = NONE /\ op_prov H op = NONE /\
  ?y. eval_operand (inl_map_operand f.if_var op) a.ia_state = SOME y /\
      word_agree_except (op_taint tn op) x y
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
  `op_prov G op = NONE` by
    (qpat_x_assum `?P. _` (qx_choose_then `P` assume_tac) >>
     drule occ_frame_reachable_projection >> strip_tac >>
     drule frame_reachable_prov_support >> disch_then (qspec_then `P` mp_tac) >>
     simp[] >> strip_tac >>
     `fn_ptr_ok P fn /\ MEM i (fn_insts fn)` by
       metis_tac[EVERY_MEM, active_inst_mem_fn_insts] >>
     Cases_on `op` >> simp[op_prov_def] >> CCONTR_TAC >>
     fs[SUBSET_DEF, FLOOKUP_DEF, fn_ptr_ok_def, MEM] >> metis_tac[]) >>
  `op_prov H op = NONE` by
    (drule occurrence_op_erasure >> disch_then (qspec_then `op` mp_tac) >>
     Cases_on `op_prov H op` >> simp[occurrence_param_ok_def]) >>
  mp_tac (SPEC_ALL inl_site_operand_value) >>
  impl_tac >- fs[MEM] >> simp[inl_value_agree_def, ld_value_agree_def]
QED

Triviality inl_site_immutable_range:
  access_ok lo G (fn with fn_blocks := []) i s /\
  ((i.inst_opcode = ILOAD /\ i.inst_operands = [op]) \/
   (i.inst_opcode = ISTORE /\ i.inst_operands = [op;v] /\
    ?x. eval_operand v s = SOME x)) /\
  eval_operand op s = SOME off /\ op_prov G op = NONE ==>
  !k. k < 32 ==> inl_memory_demand sites dyn lo {} (w2n off+k) (w2n off+k)
Proof
  simp[access_ok_def, in_revert_forward_def, lookup_block_def, FIND_def, INDEX_FIND_def,
    source_memory_read_ranges_def, source_memory_write_ranges_def, fixed_source_write_range_def,
    memLocDefsTheory.mem_read_ops_def, memLocDefsTheory.mem_write_ops_def, inl_memory_demand_def] >>
  rpt strip_tac >> gvs[op_prov_def] >>
  `~(lo < w2n off + 32)` by
    (strip_tac >> res_tac >> gvs[op_prov_def, AllCaseEqs()]) >>
  disj1_tac >> decide_tac
QED

Theorem inl_site_immutable_effect:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  access_ok lo G (fn with fn_blocks := []) i s /\ (ctx_has_dalloca C \/ dyn = FEMPTY) /\
  active_inst fn i s /\ opaque_use_ok fn /\ taint_ok fn tn i s /\ inst_wf i /\
  MEM i.inst_opcode [ILOAD;ISTORE] /\
  a.ia_inst.inst_opcode = i.inst_opcode /\ inl_operands_mapped f.if_var i a.ia_inst /\
  inl_effect_outputs f fs i a.ia_inst /\ step_inst_base i s = OK sp ==>
  inl_effect_result lo D tn sites dyn (inl_site_clone_ids site) f fs HP PG i (OK sp)
      (step_inst_base a.ia_inst a.ia_state)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `!op x. MEM op i.inst_operands /\ eval_operand op s = SOME x ==>
     op_prov G op = NONE /\
     ?y. eval_operand (inl_map_operand f.if_var op) a.ia_state = SOME y /\
          word_agree_except (op_taint tn op) x y` by
    (rpt gen_tac >> strip_tac >>
     mp_tac (SPEC_ALL inl_site_immutable_operand) >> impl_tac >- asm_rewrite_tac[] >> simp[]) >>
  `!u v w z. inl_memory_demand sites dyn lo {} u v /\
      inl_memory_demand sites dyn lo {} w z ==> (u = w <=> v = z)` by
    metis_tac[inl_site_demand_injective] >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
  Cases_on `i.inst_opcode = ILOAD`
  >- (`?op v off. i.inst_operands = [op] /\ i.inst_outputs = [v] /\
         eval_operand op s = SOME off` by
        (qpat_x_assum `step_inst_base i s = OK sp` mp_tac >>
         simp[step_inst_base_opcode_eqs, exec_read1_def, AllCaseEqs()] >> metis_tac[]) >>
      pop_assum strip_assume_tac >>
      `op_taint tn op = {}` by
        (qpat_assum `taint_ok fn tn i s`
           (qspec_then `op` mp_tac o CONJUNCT1 o PURE_REWRITE_RULE [taint_ok_def]) >>
         simp[]) >>
      `op_prov G op = NONE /\
        eval_operand (inl_map_operand f.if_var op) a.ia_state = SOME off` by
        (qpat_x_assum `!op x. _ ==> _` (qspecl_then [`op`,`off`] mp_tac) >>
         simp[frameRelocationGuardedValuesTheory.word_agree_except_empty] >>
         metis_tac[frameRelocationGuardedValuesTheory.word_agree_except_empty]) >>
      `!k. k < 32 ==> inl_memory_demand sites dyn lo {} (w2n off+k) (w2n off+k)` by
        (rpt strip_tac >> irule inl_site_immutable_range >> metis_tac[]) >>
      irule inl_immutable_step >> gvs[inl_operands_mapped_def, eval_operands_def]) >>
  `i.inst_opcode = ISTORE` by fs[MEM] >>
  `?op w off x. i.inst_operands = [op;w] /\ i.inst_outputs = [] /\
       eval_operand op s = SOME off /\ eval_operand w s = SOME x` by
    (qpat_x_assum `step_inst_base i s = OK sp` mp_tac >>
     fs[step_inst_base_opcode_eqs, exec_write2_def, inst_wf_def, AllCaseEqs()] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  `op_taint tn op = {}` by
    (irule (INST_TYPE [alpha |-> ``:ir_function``]
       lowerDloadReachableDisciplineTheory.ld_taint_store_address_clean) >>
     qexistsl_tac [`fn`,`i`,`s`,`w`] >> simp[MEM]) >>
  `op_prov G op = NONE /\
    eval_operand (inl_map_operand f.if_var op) a.ia_state = SOME off` by
    (qpat_x_assum `!op x. _ ==> _` (qspecl_then [`op`,`off`] mp_tac) >> simp[] >>
     metis_tac[frameRelocationGuardedValuesTheory.word_agree_except_empty]) >>
  `?y. eval_operand (inl_map_operand f.if_var w) a.ia_state = SOME y /\
        word_agree_except (op_taint tn w) x y` by
    (qpat_x_assum `!op x. _ ==> _` (qspecl_then [`w`,`x`] mp_tac) >> simp[]) >>
  pop_assum strip_assume_tac >>
  `!k. k < 32 ==> inl_memory_demand sites dyn lo {} (w2n off+k) (w2n off+k)` by
    (rpt strip_tac >> irule inl_site_immutable_range >> metis_tac[]) >>
  irule inl_immutable_step >> gvs[inl_operands_mapped_def, eval_operands_def] >>
  metis_tac[]
QED

Triviality inl_site_pure2_inputs:
  MEM i.inst_opcode [ADD;SUB;EQ;LT;GT;SHL;SHR;SAR;MUL] /\
  step_inst_base i s = OK sp ==>
  ?p q v x z. i.inst_operands = [p;q] /\ i.inst_outputs = [v] /\
    eval_operand p s = SOME x /\ eval_operand q s = SOME z
Proof
  simp[MEM] >> strip_tac >>
  qpat_x_assum `step_inst_base i s = OK sp` mp_tac >>
  simp[step_inst_base_opcode_eqs, exec_pure2_def, AllCaseEqs()] >> metis_tac[]
QED

Triviality inl_site_mul_selector:
  taint_ok fn tn i s /\ i.inst_opcode = MUL /\
  (i.inst_operands = [p;q] \/ i.inst_operands = [q;p]) /\
  eval_operand q s = SOME z ==>
  op_taint tn p = {} \/ (op_taint tn q = {} /\ (z = 0w \/ z = 1w))
Proof
  simp[taint_ok_def] >> strip_tac >>
  first_x_assum (qspec_then `p` mp_tac) >> simp[] >>
  metis_tac[optionTheory.SOME_11]
QED

Theorem inl_site_masked_binary_effect:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  active_inst fn i s /\ opaque_use_ok fn /\ taint_ok fn tn i s /\
  MEM i.inst_opcode [SHL;SHR;SAR;MUL] /\
  a.ia_inst.inst_opcode = i.inst_opcode /\ inl_operands_mapped f.if_var i a.ia_inst /\
  inl_effect_outputs f fs i a.ia_inst /\ step_inst_base i s = OK sp ==>
  inl_effect_result lo D tn sites dyn (inl_site_clone_ids site) f fs HP PG i (OK sp)
    (step_inst_base a.ia_inst a.ia_state)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `?p q v x z. i.inst_operands = [p;q] /\ i.inst_outputs = [v] /\
    eval_operand p s = SOME x /\ eval_operand q s = SOME z` by
    (irule inl_site_pure2_inputs >> simp[] >> fs[MEM]) >>
  pop_assum strip_assume_tac >>
  `!op w. MEM op i.inst_operands /\ eval_operand op s = SOME w ==>
     ?y. eval_operand (inl_map_operand f.if_var op) a.ia_state = SOME y /\
         word_agree_except (op_taint tn op) w y` by
    (rpt gen_tac >> strip_tac >>
     mp_tac (Q.INST [`x` |-> `w`] (SPEC_ALL inl_site_scalar_at)) >>
     impl_tac
     >- (fs[MEM, pointerConfinedDefsTheory.is_pointer_preserving_op_def,
            memLocDefsTheory.mem_read_ops_def, memLocDefsTheory.mem_write_ops_def] >>
         metis_tac[]) >>
     simp[]) >>
  `?y. eval_operand (inl_map_operand f.if_var p) a.ia_state = SOME y /\
         word_agree_except (op_taint tn p) x y` by
    (first_x_assum (qspecl_then [`p`,`x`] mp_tac) >> simp[]) >>
  pop_assum strip_assume_tac >>
  `?w. eval_operand (inl_map_operand f.if_var q) a.ia_state = SOME w /\
         word_agree_except (op_taint tn q) z w` by
    (qpat_x_assum `!op w. _` (qspecl_then [`q`,`z`] mp_tac) >> simp[]) >>
  pop_assum strip_assume_tac >>
  `i.inst_opcode <> MUL ==> x = y` by
    (strip_tac >>
     `op_taint tn p = {}` by
       (irule (INST_TYPE [alpha |-> ``:ir_function``]
          lowerDloadReachableDisciplineTheory.ld_taint_shift_amount_clean) >>
        qexistsl_tac [`fn`,`i`,`s`,`q`] >> fs[MEM]) >>
     metis_tac[frameRelocationGuardedValuesTheory.word_agree_except_empty]) >>
  `i.inst_opcode = MUL ==>
    (op_taint tn p = {} \/ (op_taint tn q = {} /\ (z = 0w \/ z = 1w))) /\
    (op_taint tn q = {} \/ (op_taint tn p = {} /\ (x = 0w \/ x = 1w)))` by
     metis_tac[inl_site_mul_selector] >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
  mp_tac (Q.INST [`t` |-> `a.ia_state`, `j` |-> `a.ia_inst`, `rest` |-> `fs`,
     `s'` |-> `sp`, `clone_ids` |-> `inl_site_clone_ids site`]
    (Q.INST [`a` |-> `p`, `b` |-> `q`,
         `a'` |-> `inl_map_operand f.if_var p`, `b'` |-> `inl_map_operand f.if_var q`]
       (SPEC_ALL inl_masked_binary_step))) >>
  impl_tac >- fs[inl_effect_outputs_def, inl_operands_mapped_def] >>
  simp[inl_effect_result_def, LET_THM]
QED

Triviality inl_site_affine_scalar:
  frame_reachable vs C stk PG G tn fn i s /\ active_inst fn i s /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  MEM i.inst_opcode [ADD;SUB] /\ i.inst_operands = [p;q] ==>
  op_prov G q = NONE \/ i.inst_opcode = ADD /\ op_prov G p = NONE
Proof
  strip_tac >>
  drule frame_reachable_prov_support >> disch_then (qspec_then `P` mp_tac) >>
  simp[] >> strip_tac >>
  `fn_ptr_ok P fn /\ MEM i (fn_insts fn)` by
    metis_tac[EVERY_MEM, active_inst_mem_fn_insts] >>
  `!v. FLOOKUP G v <> NONE ==> v IN fn_pv P fn` by
    fs[SUBSET_DEF, FLOOKUP_DEF] >>
  Cases_on `p` >> Cases_on `q` >> gvs[op_prov_def, MEM] >>
  metis_tac[frameRelocationArithmeticClassificationTheory.resolved_sub_right_absent,
            frameRelocationArithmeticClassificationTheory.resolved_add_right_absent]
QED

Theorem inl_site_affine_effect:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  active_inst fn i s /\ opaque_use_ok fn /\ taint_ok fn tn i s /\
  MEM i.inst_opcode [ADD;SUB] /\
  a.ia_inst.inst_opcode = i.inst_opcode /\ inl_operands_mapped f.if_var i a.ia_inst /\
  inl_effect_outputs f fs i a.ia_inst /\ step_inst_base i s = OK sp ==>
  inl_effect_result lo D tn sites dyn (inl_site_clone_ids site) f fs HP PG i (OK sp)
    (step_inst_base a.ia_inst a.ia_state)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `?p q v x z. i.inst_operands = [p;q] /\ i.inst_outputs = [v] /\
    eval_operand p s = SOME x /\ eval_operand q s = SOME z` by
    (irule inl_site_pure2_inputs >> simp[] >> fs[MEM]) >>
  pop_assum strip_assume_tac >>
  `!op w. MEM op i.inst_operands /\ eval_operand op s = SOME w ==>
     ?y. eval_operand (inl_map_operand f.if_var op) a.ia_state = SOME y /\
         inl_value_agree sites dyn (op_prov H op) (op_prov G op) {} w y` by
    (rpt gen_tac >> strip_tac >>
     `op_taint tn op = {}` by
       (qpat_assum `taint_ok fn tn i s`
          (qspec_then `op` mp_tac o CONJUNCT1 o PURE_REWRITE_RULE [taint_ok_def]) >>
        fs[MEM]) >>
     mp_tac (Q.INST [`x` |-> `w`] (SPEC_ALL inl_site_operand_value)) >>
     impl_tac >- fs[MEM] >> simp[]) >>
  `?y. eval_operand (inl_map_operand f.if_var p) a.ia_state = SOME y /\
       inl_value_agree sites dyn (op_prov H p) (op_prov G p) {} x y` by
    (first_x_assum (qspecl_then [`p`,`x`] mp_tac) >> simp[]) >>
  pop_assum strip_assume_tac >>
  `?w. eval_operand (inl_map_operand f.if_var q) a.ia_state = SOME w /\
       inl_value_agree sites dyn (op_prov H q) (op_prov G q) {} z w` by
    (qpat_x_assum `!op w. _` (qspecl_then [`q`,`z`] mp_tac) >> simp[]) >>
  pop_assum strip_assume_tac >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
  `frame_reachable vs C stk PG G tn fn i s` by
    metis_tac[occ_frame_reachable_projection] >>
  `op_prov G q <> NONE ==> i.inst_opcode = ADD /\ op_prov G p = NONE` by
    metis_tac[inl_site_affine_scalar] >>
  `!op. op_prov G op = NONE ==> op_prov H op = NONE` by
    (drule occurrence_op_erasure >>
     disch_then (fn th => gen_tac >> mp_tac (Q.SPEC `op` th)) >>
     Cases_on `op_prov H op` >> simp[occurrence_param_ok_def] >>
     metis_tac[optionTheory.NOT_SOME_NONE]) >>
  mp_tac (Q.INST [`t` |-> `a.ia_state`, `j` |-> `a.ia_inst`, `rest` |-> `fs`,
     `s'` |-> `sp`, `clone_ids` |-> `inl_site_clone_ids site`]
    (Q.INST [`a` |-> `p`, `b` |-> `q`,
         `a'` |-> `inl_map_operand f.if_var p`, `b'` |-> `inl_map_operand f.if_var q`]
       (SPEC_ALL inl_affine_step))) >>
  impl_tac
  >- (Cases_on `op_prov G q = NONE` >>
      fs[inl_effect_outputs_def, inl_operands_mapped_def, MEM] >>
      metis_tac[]) >>
  simp[inl_effect_result_def, LET_THM]
QED

Triviality inl_site_compare_words:
  frame_reachable vs C stk PG G tn fn i s /\ active_inst fn i s /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  access_ok lo G fn i s /\ MEM i.inst_opcode [EQ;LT;GT] /\
  i.inst_operands = [p;q] /\ eval_operand p s = SOME x /\ eval_operand q s = SOME z /\
  (op_prov G p <> NONE \/ op_prov G q <> NONE) ==>
  ?b sz. op_prov G p = SOME (b,sz) /\ op_prov G q = SOME (b,sz) /\
    0 < sz /\ b <= w2n x /\ w2n x <= b + sz /\ b <= w2n z /\ w2n z <= b + sz
Proof
  strip_tac >>
  drule frame_reachable_prov_support >> disch_then (qspec_then `P` mp_tac) >>
  simp[] >> strip_tac >>
  `ptr_use_ok P (fn_pv P fn) i` by
    (fs[EVERY_MEM, fn_ptr_ok_def] >> metis_tac[active_inst_mem_fn_insts]) >>
  `?u w. p = Var u /\ q = Var w /\ (u IN FDOM G \/ w IN FDOM G)` by
    (Cases_on `p` >> Cases_on `q` >>
     gvs[op_prov_def, FLOOKUP_DEF, SUBSET_DEF, ptr_use_ok_def,
         memLocDefsTheory.mem_read_ops_def, memLocDefsTheory.mem_write_ops_def,
         pointerConfinedDefsTheory.is_pointer_preserving_op_def, MEM] >>
     metis_tac[]) >>
  qpat_x_assum `access_ok _ _ _ _ _` mp_tac >>
  gvs[access_ok_def, MEM, op_prov_def] >> metis_tac[optionTheory.SOME_11]
QED

Theorem inl_site_compare_effect:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  lo <= dyn_floor C vs /\ access_ok lo G fn i s /\
  active_inst fn i s /\ opaque_use_ok fn /\ taint_ok fn tn i s /\
  MEM i.inst_opcode [EQ;LT;GT] /\
  a.ia_inst.inst_opcode = i.inst_opcode /\ inl_operands_mapped f.if_var i a.ia_inst /\
  inl_effect_outputs f fs i a.ia_inst /\ step_inst_base i s = OK sp ==>
  inl_effect_result lo D tn sites dyn (inl_site_clone_ids site) f fs HP PG i (OK sp)
    (step_inst_base a.ia_inst a.ia_state)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `?p q v x z. i.inst_operands = [p;q] /\ i.inst_outputs = [v] /\
    eval_operand p s = SOME x /\ eval_operand q s = SOME z` by
    (irule inl_site_pure2_inputs >> simp[] >> fs[MEM]) >>
  pop_assum strip_assume_tac >>
  `!op w. MEM op i.inst_operands /\ eval_operand op s = SOME w ==>
     ?y. eval_operand (inl_map_operand f.if_var op) a.ia_state = SOME y /\
         inl_value_agree sites dyn (op_prov H op) (op_prov G op) {} w y` by
    (rpt gen_tac >> strip_tac >>
     `op_taint tn op = {}` by
       (qpat_assum `taint_ok fn tn i s`
          (qspec_then `op` mp_tac o CONJUNCT1 o PURE_REWRITE_RULE [taint_ok_def]) >>
        fs[MEM]) >>
     mp_tac (Q.INST [`x` |-> `w`] (SPEC_ALL inl_site_operand_value)) >>
     impl_tac >- fs[MEM] >> simp[]) >>
  `?y. eval_operand (inl_map_operand f.if_var p) a.ia_state = SOME y /\
       inl_value_agree sites dyn (op_prov H p) (op_prov G p) {} x y` by
    (first_x_assum (qspecl_then [`p`,`x`] mp_tac) >> simp[]) >>
  pop_assum strip_assume_tac >>
  `?w. eval_operand (inl_map_operand f.if_var q) a.ia_state = SOME w /\
       inl_value_agree sites dyn (op_prov H q) (op_prov G q) {} z w` by
    (qpat_x_assum `!op w. _` (qspecl_then [`q`,`z`] mp_tac) >> simp[]) >>
  pop_assum strip_assume_tac >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
  `!o1. occurrence_param_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U)
      (op_prov H o1) (op_prov G o1)` by
    metis_tac[occurrence_op_erasure] >>
  `(x = z <=> y = w) /\ (w2n x < w2n z <=> w2n y < w2n w) /\
    (w2n z < w2n x <=> w2n w < w2n y)` by
    (Cases_on `op_prov G p = NONE /\ op_prov G q = NONE`
     >- (`!op. op_prov G op = NONE ==> op_prov H op = NONE` by
           (qpat_assum `!o1. _` mp_tac >>
            simp_tac (srw_ss()) [occurrence_param_ok_def] >>
            metis_tac[optionTheory.NOT_SOME_NONE]) >>
         `x = y /\ z = w` by
           (fs[inl_value_agree_def] >>
            metis_tac[frameRelocationGuardedValuesTheory.word_agree_except_empty]) >>
         simp[]) >>
     `frame_reachable vs C stk PG G tn fn i s` by
       metis_tac[occ_frame_reachable_projection] >>
     `?b sz. op_prov G p = SOME (b,sz) /\ op_prov G q = SOME (b,sz) /\
         0 < sz /\ b <= w2n x /\ w2n x <= b + sz /\ b <= w2n z /\ w2n z <= b + sz` by
       (irule inl_site_compare_words >> rpt (goal_assum drule) >> metis_tac[]) >>
     pop_assum strip_assume_tac >>
     `ld_dyn_floor_ok (dyn_floor C vs) lo sites FEMPTY` by
       (Cases_on `ctx_has_dalloca C` >> simp[] >>
        fs[dyn_floor_def, ld_dyn_floor_ok_def, ld_joint_geometry_def] >>
        metis_tac[arithmeticTheory.LESS_IMP_LESS_OR_EQ]) >>
     `!b c sz. FLOOKUP dyn (b,sz) = SOME c ==>
          b+sz < dimword (:256) /\ c+sz < dimword (:256)` by
       (qpat_x_assum `inl_dynamic_geometry _ _ _ _` mp_tac >>
        simp_tac (srw_ss()) [inl_dynamic_geometry_def] >> strip_tac >>
        rpt gen_tac >> strip_tac >>
        qpat_x_assum `!b z c. FLOOKUP dyn (b,z) = SOME c ==> _`
          (drule_then strip_assume_tac) >>
        mp_tac (Q.ISPEC `s.vs_fmp` w2n_lt) >>
        mp_tac (Q.ISPEC `a.ia_state.vs_fmp` w2n_lt) >> decide_tac) >>
     mp_tac (Q.INST [`u` |-> `z:bytes32`,`v` |-> `w:bytes32`]
       (Q.INST [`z` |-> `sz:num`, `fl` |-> `dyn_floor C vs`,
           `owners` |-> `owner::MAP (\u. u.of_owner) U`,
           `h1` |-> `op_prov H p`,`h2` |-> `op_prov H q`]
         (SPEC_ALL inl_same_site_comparisons))) >>
     impl_tac
     >- (qpat_assum `!o1. _` (fn th =>
           mp_tac (Q.SPEC `p` th) >> mp_tac (Q.SPEC `q` th)) >>
         fs[ld_joint_geometry_def, ld_dyn_floor_ok_def] >>
         metis_tac[]) >>
     simp[]) >>
  mp_tac (Q.INST [`t` |-> `a.ia_state`, `j` |-> `a.ia_inst`, `rest` |-> `fs`,
     `s'` |-> `sp`, `clone_ids` |-> `inl_site_clone_ids site`, `v` |-> `v`]
    (Q.INST [`a` |-> `p`, `b` |-> `q`,
         `a'` |-> `inl_map_operand f.if_var p`, `b'` |-> `inl_map_operand f.if_var q`]
       (SPEC_ALL inl_compare_step))) >>
  impl_tac >- fs[inl_effect_outputs_def, inl_operands_mapped_def] >>
  simp[inl_effect_result_def, LET_THM]
QED

Triviality inl_site_access_value:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  access_ok lo G (fn with fn_blocks := []) i s /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  active_inst fn i s /\ opaque_use_ok fn /\
  ~MEM i.inst_opcode [ASSIGN; PHI; RET; RETFMP; DRET] /\
  MEM op i.inst_operands /\ op_taint tn op = {} /\ eval_operand op s = SOME x /\
  ((MEM (w2n x,len) (source_memory_write_ranges i s) /\ mem_write_ops i = SOME io) \/
   (MEM (w2n x,len) (source_memory_read_ranges i s) /\ mem_read_ops i = SOME io)) /\
  io.iao_ofst = op ==>
  ?y. eval_operand (inl_map_operand f.if_var op) a.ia_state = SOME y /\
      !mask k. k < len /\ w2n x + k NOTIN mask ==>
        inl_memory_demand sites dyn lo mask (w2n x + k) (w2n y + k)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  mp_tac (SPEC_ALL inl_site_operand_value) >> impl_tac >- simp[] >>
  disch_then (qx_choose_then `y` strip_assume_tac) >>
  qexists_tac `y` >> simp[] >>
  qpat_assum `op_taint tn op = {}` (fn eq =>
    qpat_x_assum `inl_value_agree _ _ _ _ _ _ _` (assume_tac o PURE_REWRITE_RULE [eq])) >>
  mp_tac (SPEC_ALL inl_site_access_demands) >> simp[]
QED

Triviality inl_site_clean_scalar_at:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  active_inst fn i s /\ opaque_use_ok fn /\
  ~MEM i.inst_opcode [INVOKE;LT;GT;EQ;ASSIGN;PHI;RET;RETFMP;DRET] /\
  ~is_pointer_preserving_op i.inst_opcode /\
  MEM op i.inst_operands /\ op_taint tn op = {} /\ eval_operand op s = SOME x /\
  (FILTER ($= op) i.inst_operands = [op] ==>
    !io. mem_read_ops i = SOME io \/ mem_write_ops i = SOME io ==>
         io.iao_ofst <> op) ==>
  eval_operand (inl_map_operand f.if_var op) a.ia_state = SOME x
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  mp_tac (SPEC_ALL inl_site_scalar_at) >> impl_tac >- asm_rewrite_tac[] >>
  simp[] >> metis_tac[frameRelocationGuardedValuesTheory.word_agree_except_empty]
QED

Theorem inl_site_mcopy_effect:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  access_ok lo G (fn with fn_blocks := []) i s /\ (ctx_has_dalloca C \/ dyn = FEMPTY) /\
  active_inst fn i s /\ opaque_use_ok fn /\ taint_ok fn tn i s /\ inst_wf i /\
  i.inst_opcode = MCOPY /\ a.ia_inst.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i a.ia_inst /\ step_inst_base i s = OK sp ==>
  inl_effect_result lo D tn sites dyn (inl_site_clone_ids site) f fs HP PG i (OK sp)
      (step_inst_base a.ia_inst a.ia_state)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `?dst src sz p q nbytes. i.inst_operands = [dst;src;sz] /\ i.inst_outputs = [] /\
    eval_operand dst s = SOME p /\ eval_operand src s = SOME q /\ eval_operand sz s = SOME nbytes` by
    (qpat_x_assum `step_inst_base i s = OK sp` mp_tac >>
     fs[step_inst_base_opcode_eqs, inst_wf_def, AllCaseEqs()] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  `!op. MEM op i.inst_operands ==> op_taint tn op = {}` by
    (rpt strip_tac >>
     qpat_assum `taint_ok fn tn i s`
       (qspec_then `op` mp_tac o CONJUNCT1 o PURE_REWRITE_RULE [taint_ok_def]) >> simp[]) >>
  `eval_operand (inl_map_operand f.if_var sz) a.ia_state = SOME nbytes` by
    (mp_tac (Q.INST [`op` |-> `sz`, `x` |-> `nbytes`]
        (SPEC_ALL inl_site_clean_scalar_at)) >>
     impl_tac
     >- (simp[MEM, pointerConfinedDefsTheory.is_pointer_preserving_op_def,
              memLocDefsTheory.mem_read_ops_def, memLocDefsTheory.mem_write_ops_def] >>
         Cases_on `sz = dst` >> Cases_on `sz = src` >> simp[] >>
         rw[] >> gvs[]) >> simp[]) >>
  `?p'. eval_operand (inl_map_operand f.if_var dst) a.ia_state = SOME p' /\
      !k. k < w2n nbytes ==> inl_memory_demand sites dyn lo {} (w2n p+k) (w2n p'+k)` by
    (mp_tac (Q.INST [`op` |-> `dst`, `x` |-> `p`, `len` |-> `w2n (nbytes:bytes32)`,
        `io` |-> `<|iao_ofst := dst; iao_size := SOME sz; iao_max_size := SOME sz|>`]
         (SPEC_ALL inl_site_access_value)) >>
     impl_tac
     >- simp[source_memory_write_ranges_def, sized_source_write_range_def,
             memLocDefsTheory.mem_write_ops_def] >>
     disch_then (qx_choose_then `p'` strip_assume_tac) >>
     qexists_tac `p'` >> simp[]) >>
  pop_assum strip_assume_tac >>
  `?q'. eval_operand (inl_map_operand f.if_var src) a.ia_state = SOME q' /\
      !k. k < w2n nbytes /\ w2n q+k NOTIN tn.t_mem ==>
        inl_memory_demand sites dyn lo tn.t_mem (w2n q+k) (w2n q'+k)` by
    (mp_tac (Q.INST [`op` |-> `src`, `x` |-> `q`, `len` |-> `w2n (nbytes:bytes32)`,
         `io` |-> `<|iao_ofst := src; iao_size := SOME sz; iao_max_size := SOME sz|>`]
         (SPEC_ALL inl_site_access_value)) >>
     impl_tac
     >- simp[source_memory_read_ranges_def, memLocDefsTheory.mem_read_ops_def] >>
     disch_then (qx_choose_then `q'` strip_assume_tac) >>
     qexists_tac `q'` >> simp[]) >>
  pop_assum strip_assume_tac >>
  `!u v w z. inl_memory_demand sites dyn lo {} u v /\
      inl_memory_demand sites dyn lo {} w z ==> (u = w <=> v = z)` by
    metis_tac[inl_site_demand_injective] >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
  mp_tac (Q.INST [`inst` |-> `i`, `target` |-> `a.ia_inst`, `t` |-> `a.ia_state`,
     `rest` |-> `fs`, `clone_ids` |-> `inl_site_clone_ids site`, `len` |-> `nbytes`,
     `d` |-> `dst`, `r` |-> `src`, `l` |-> `sz`,
     `d'` |-> `inl_map_operand f.if_var dst`, `r'` |-> `inl_map_operand f.if_var src`,
     `l'` |-> `inl_map_operand f.if_var sz`, `dst'` |-> `p'`, `src'` |-> `q'`]
    (Q.INST [`dst` |-> `p`, `src` |-> `q`] (SPEC_ALL inl_mcopy_step))) >>
  impl_tac >- gvs[inl_operands_mapped_def] >>
  disch_then strip_assume_tac >>
  `f with <|if_state := sp; if_occ := f.if_occ; if_prov := f.if_prov; if_tvar := tn.t_var|> =
   f with if_state := sp` by
    simp[inl_frame_component_equality] >>
  gvs[inl_effect_result_def, LET_THM, occurrence_step_def, step_prov_def,
      set_prov_def, DRESTRICT_UNIV, step_taint_def, set_var_taint_def, adopt_reset_def]
QED

Triviality inl_site_clean_write_inputs:
  inst_wf i /\ MEM i.inst_opcode [MSTORE8;CALLDATACOPY;CODECOPY;RETURNDATACOPY;
                                DLOADBYTES;EXTCODECOPY] /\
  ((?sp. step_inst_base i s = OK sp) \/ (?tag sp. step_inst_base i s = Abort tag sp)) ==>
  i.inst_outputs = [] /\
  ?op tail p ws len io.
    eval_operand op s = SOME p /\ eval_operands tail s = SOME ws /\
    mem_write_ops i = SOME io /\ io.iao_ofst = op /\
    MEM (w2n p,len) (source_memory_write_ranges i s) /\
    ((i.inst_opcode = MSTORE8 /\ i.inst_operands = op::tail /\
      ?w. ws = [w] /\ len = 1) \/
     (MEM i.inst_opcode [CALLDATACOPY;CODECOPY;RETURNDATACOPY;DLOADBYTES] /\
      i.inst_operands = op::tail /\ ?w z. ws = [w;z] /\ len = w2n z) \/
     (i.inst_opcode = EXTCODECOPY /\
      ?addr args v w z. i.inst_operands = addr::op::args /\ tail = addr::args /\
        ws = [v;w;z] /\ len = w2n z))
Proof
  simp[MEM] >> strip_tac >>
  qpat_x_assum `step_inst_base i s = _` mp_tac >>
  simp[step_inst_base_opcode_eqs, exec_write2_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[inst_wf_def] >>
  simp[eval_operands_def, source_memory_write_ranges_def, fixed_source_write_range_def,
       sized_source_write_range_def, memLocDefsTheory.mem_write_ops_def] >>
  qexistsl_tac [`[op_addr;op_src;op_size]`,`[addr;src;size_val]`] >>
  simp[eval_operands_def]
QED

Triviality inl_eval_operands_map:
  !ops ws. eval_operands ops s = SOME ws /\
    (!u x. MEM u ops /\ eval_operand u s = SOME x ==> eval_operand (f u) t = SOME x) ==>
  eval_operands (MAP f ops) t = SOME ws
Proof
  Induct >> simp[eval_operands_def, AllCaseEqs()] >> rpt strip_tac >>
  `eval_operand (f h) t = SOME v` by metis_tac[] >>
  `eval_operands (MAP f ops) t = SOME vs` by
    (first_x_assum irule >> metis_tac[]) >>
  simp[eval_operands_def]
QED

Theorem inl_site_clean_write_effect:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  access_ok lo G (fn with fn_blocks := []) i s /\ (ctx_has_dalloca C \/ dyn = FEMPTY) /\
  active_inst fn i s /\ opaque_use_ok fn /\ taint_ok fn tn i s /\ inst_wf i /\
  MEM i.inst_opcode [MSTORE8;CALLDATACOPY;CODECOPY;RETURNDATACOPY;DLOADBYTES;EXTCODECOPY] /\
  a.ia_inst.inst_opcode = i.inst_opcode /\ inl_operands_mapped f.if_var i a.ia_inst /\
  step_inst_base i s = r /\ ((?sp. r = OK sp) \/ (?tag sp. r = Abort tag sp)) ==>
  inl_effect_result lo D tn sites dyn (inl_site_clone_ids site) f fs HP PG i r
      (step_inst_base a.ia_inst a.ia_state)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  mp_tac (SPEC_ALL inl_site_clean_write_inputs) >>
  impl_tac >- (simp[] >> metis_tac[]) >>
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_x_assum `?op tail p ws len io. _`
    (qx_choose_then `op` (qx_choose_then `tail` (qx_choose_then `p`
      (qx_choose_then `ws` (qx_choose_then `len` (qx_choose_then `io`
        (MAP_EVERY assume_tac o CONJUNCTS))))))) >>
  `!a. MEM a tail ==> MEM a i.inst_operands /\ (a = op ==>
      FILTER ($= a) i.inst_operands <> [a])` by
    (qpat_assum `(_ /\ _ /\ (?w. _)) \/ _` strip_assume_tac >>
     simp[GSYM FILTER_EQ_NIL] >>
     rw[] >> gvs[FILTER_EQ_NIL, EVERY_MEM] >> metis_tac[]) >>
  `MEM op i.inst_operands` by
    (qpat_assum `(_ /\ _ /\ (?w. _)) \/ _` strip_assume_tac >> simp[]) >>
  `!u. MEM u i.inst_operands ==> op_taint tn u = {}` by
    (gen_tac >> strip_tac >>
     qpat_assum `taint_ok fn tn i s`
       (qspec_then `u` mp_tac o CONJUNCT1 o PURE_REWRITE_RULE [taint_ok_def]) >>
     fs[MEM]) >>
  `?q. eval_operand (inl_map_operand f.if_var op) a.ia_state = SOME q /\
     !k. k < len ==> inl_memory_demand sites dyn lo {} (w2n p+k) (w2n q+k)` by
    (mp_tac (Q.INST [`x` |-> `p`] (SPEC_ALL inl_site_access_value)) >>
     impl_tac >- fs[MEM] >>
     disch_then (qx_choose_then `q` strip_assume_tac) >>
     qexists_tac `q` >> simp[]) >>
  pop_assum strip_assume_tac >>
  `~MEM i.inst_opcode [INVOKE;LT;GT;EQ;ASSIGN;PHI;RET;RETFMP;DRET] /\
    ~is_pointer_preserving_op i.inst_opcode /\ mem_read_ops i = NONE` by
    fs[MEM, pointerConfinedDefsTheory.is_pointer_preserving_op_def,
       memLocDefsTheory.mem_read_ops_def] >>
  `!u x. MEM u tail /\ eval_operand u s = SOME x ==>
     eval_operand (inl_map_operand f.if_var u) a.ia_state = SOME x` by
    (rpt gen_tac >> strip_tac >>
     drule_then strip_assume_tac (ASSUME
       ``!a. MEM a tail ==> MEM a i.inst_operands /\ (a = op ==>
                          FILTER ($= a) i.inst_operands <> [a])``) >>
     mp_tac (Q.INST [`op` |-> `u`] (SPEC_ALL inl_site_clean_scalar_at)) >>
     impl_tac
     >- (asm_rewrite_tac[] >> conj_tac
         >- metis_tac[] >>
         strip_tac >> gen_tac >> simp[] >>
         disch_then (SUBST1_TAC o SYM) >> metis_tac[]) >>
     simp[]) >>
  `eval_operands (MAP (inl_map_operand f.if_var) tail) a.ia_state = SOME ws` by
    metis_tac[inl_eval_operands_map] >>
  `!u v w z. inl_memory_demand sites dyn lo {} u v /\
      inl_memory_demand sites dyn lo {} w z ==> (u = w <=> v = z)` by
    metis_tac[inl_site_demand_injective] >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
  `a.ia_inst.inst_operands = MAP (inl_map_operand f.if_var) i.inst_operands` by
    fs[inl_operands_mapped_def] >>
  qpat_x_assum `(_ /\ _ /\ (?w. _)) \/ _` strip_assume_tac
  >- (mp_tac (Q.INST [`value` |-> `w:bytes32`,
         `t` |-> `a.ia_state`, `j` |-> `a.ia_inst`, `rest` |-> `fs`,
         `clone_ids` |-> `inl_site_clone_ids site`] (SPEC_ALL inl_clean_write_step)) >>
      gvs[eval_operands_def])
  >- (mp_tac (Q.INST [`src` |-> `w:bytes32`, `n` |-> `z:bytes32`,
         `t` |-> `a.ia_state`, `j` |-> `a.ia_inst`, `rest` |-> `fs`,
         `clone_ids` |-> `inl_site_clone_ids site`] (SPEC_ALL inl_clean_write_step)) >>
      gvs[eval_operands_def]) >>
  mp_tac (Q.INST [`addr` |-> `v:bytes32`, `src` |-> `w:bytes32`, `n` |-> `z:bytes32`,
      `t` |-> `a.ia_state`, `j` |-> `a.ia_inst`, `rest` |-> `fs`,
      `clone_ids` |-> `inl_site_clone_ids site`] (SPEC_ALL inl_clean_write_step)) >>
  gvs[eval_operands_def, AllCaseEqs()]
QED
