Theory functionInlinerSiteRun
Ancestors
  fcgReachableContext
  venomInstructionLookup contextActiveInstProps
  pointerConfinedDefs[qualified,ignore_grammar] memLocDefs[qualified,ignore_grammar]
  functionInlinerSiteRel functionInlinerSiteStep functionInlinerSiteCall
  functionInlinerSiteShape venomRetProps
  o1LowerDloadRangeTransport frameRelocationCleanOperands
  o1LowerDloadJointRelation o1LowerDloadRelocationKernel o1LowerDloadShared o1PassContract functionInlinerSiteInv
  o1ContractSimplifyCfgSrcFrame lowerDloadConfiguredOrigins contextCodegenRel
  functionInlinerPhiTransport functionInlinerSiteLayout
  ptrDiscipline list rich_list venomExecSemantics venomExecProofs venomState
  venomInst words frameRelocationDemand frameFiniteExecution returndataForwardReadback
  venomInstProps
  frameExecutionPrefix frameInvokeReturn lowerDloadPtrRawReachable venomInstProofs passSimulationDefs
  contextRawReachable allocaCacheProps allocaFrontierBound lowerDloadFrontier
  venomMemProofs vyperCompiler
  ctxLookupAgree ctxLookupAgreeHelpers o1ContractSimplifyCfg o1PassLift frameDecoratedEndpoints
  cfgTransform frameFiniteControl frameFiniteJointTrace frameFiniteJointDecoration
  frameJointTransition frameJointRevert frameDecorationComplete o1LowerDloadRootEntry
  o1LowerDloadOccurrence occurrenceGeometry o1LowerDloadStackFrontier
  o1LowerDloadHaltResult o1LowerDloadGhost o1LowerDloadJointScalar
  functionInlinerContract o2FunctionInlinerContract o2PassContract venomWf finite_map pred_set frameRelocationPhi
  ptrPhiUpdate simplifyCfgFragments functionInlinerOrigin functionInlinerDefs
  functionInlinerWf arithmetic string indexedLists stackPlanTypes unitShapeDefs codegenRel
  decodeAbortDefs functionInlinerDecodeHeadroom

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

Triviality inl_site_fetch_fields:
  inline_one_site caller callee site_id ist = SOME (fn',ist') /\
  find_invoke_site callee.fn_name site_id caller.fn_blocks 0 = SOME (b,i) /\
  oEL b caller.fn_blocks = SOME source_bb /\
  p = inline_prefix ist.is_inline_count /\ r = return_block_label p ist.is_label_counter /\
  ~MEM r (fn_labels caller) /\
  lookup_block lbl (SND (inline_call_site p r ist.is_next_inst_id caller callee b i)).fn_blocks =
    SOME raw /\ get_instruction raw k = SOME inst ==>
  ?bb j. lookup_block lbl fn'.fn_blocks = SOME bb /\ get_instruction bb k = SOME j /\
    j.inst_opcode = inst.inst_opcode /\ j.inst_outputs = inst.inst_outputs /\
    (inst.inst_opcode <> PHI ==> j = inst)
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
  IF_CASES_TAC >> simp[EL_MAP, cfgTransformTheory.subst_label_inst_def, COND_RAND] >>
  rw[]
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
  strip_tac >> drule_all inl_site_fetch_fields >> simp[] >> metis_tac[]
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

Triviality inl_site_caller_fields:
  inline_one_site caller callee site_id ist = SOME (fn',ist') /\
  find_invoke_site callee.fn_name site_id caller.fn_blocks 0 = SOME (b,i) /\
  oEL b caller.fn_blocks = SOME source /\ ALL_DISTINCT (fn_labels caller) /\
  p = inline_prefix ist.is_inline_count /\ r = return_block_label p ist.is_label_counter /\
  ~MEM r (fn_labels caller) /\ i < LENGTH source.bb_instructions /\
  lookup_block l caller.fn_blocks = SOME bb /\ get_instruction bb k = SOME inst /\
  (l = source.bb_label ==> k <> i) ==>
  ?tb j. lookup_block (if ((l = source.bb_label /\ i < k)) then r else l) fn'.fn_blocks = SOME tb /\
       get_instruction tb (if ((l = source.bb_label /\ i < k)) then k - SUC i else k) = SOME j /\
       j.inst_opcode = inst.inst_opcode /\ j.inst_outputs = inst.inst_outputs /\
       (inst.inst_opcode <> PHI ==> j = inst)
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
          irule inl_site_fetch_fields >> metis_tac[]) >>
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
      irule inl_site_fetch_fields >> metis_tac[]) >>
  simp_tac (srw_ss()) [ASSUME ``l <> source.bb_label``] >>
  drule_all inline_call_site_lookup_other >>
  disch_then (qspecl_then [`r`, `p`, `ist.is_next_inst_id`, `i`, `callee`] assume_tac) >>
  irule inl_site_fetch_fields >> metis_tac[]
QED

Theorem inl_site_caller_fetch:
  inline_one_site caller callee site_id ist = SOME (fn',ist') /\
  find_invoke_site callee.fn_name site_id caller.fn_blocks 0 = SOME (b,i) /\
  oEL b caller.fn_blocks = SOME source /\ ALL_DISTINCT (fn_labels caller) /\
  p = inline_prefix ist.is_inline_count /\ r = return_block_label p ist.is_label_counter /\
  ~MEM r (fn_labels caller) /\ i < LENGTH source.bb_instructions /\
  lookup_block l caller.fn_blocks = SOME bb /\ get_instruction bb k = SOME inst /\
  inst.inst_opcode <> PHI /\ (l = source.bb_label ==> k <> i) ==>
  ?tb. lookup_block (if ((l = source.bb_label /\ i < k)) then r else l) fn'.fn_blocks = SOME tb /\
       get_instruction tb (if ((l = source.bb_label /\ i < k)) then k - SUC i else k) = SOME inst
Proof
  strip_tac >> drule_all inl_site_caller_fields >> simp[] >> metis_tac[]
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

val clone_rewrite_drop_tac =
  disch_then (qx_choose_then `tb` strip_assume_tac) >>
  qpat_x_assum `MAP inline_inst_fields (DROP _ _) = _`
    (strip_assume_tac o REWRITE_RULE [MAP_EQ_CONS]) >>
  rename1 `DROP k tb.bb_instructions = h::tail`;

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
  ?tb. lookup_block (STRCAT p lbl) fn'.fn_blocks = SOME tb /\
          MAP inline_inst_fields tb.bb_instructions =
            MAP inline_inst_fields (FST (rewrite_inline_insts (rotate_invoke_ops (EL i
              source.bb_instructions).inst_operands) ((EL i source.bb_instructions).inst_outputs) r (MAP
              (clone_instruction p (fn_labels callee)) pre) 0) ++ FST (rewrite_inline_inst
              (rotate_invoke_ops (EL i source.bb_instructions).inst_operands) ((EL i
              source.bb_instructions).inst_outputs) r (clone_instruction p (fn_labels callee) inst) (SND
              (rewrite_inline_insts (rotate_invoke_ops (EL i source.bb_instructions).inst_operands) ((EL
              i source.bb_instructions).inst_outputs) r (MAP (clone_instruction p (fn_labels callee))
              pre) 0))) ++ FST (rewrite_inline_insts (rotate_invoke_ops (EL i
              source.bb_instructions).inst_operands) ((EL i source.bb_instructions).inst_outputs) r (MAP
              (clone_instruction p (fn_labels callee)) post) (SND (rewrite_inline_inst
              (rotate_invoke_ops (EL i source.bb_instructions).inst_operands) ((EL i
              source.bb_instructions).inst_outputs) r (clone_instruction p (fn_labels callee) inst) (SND
              (rewrite_inline_insts (rotate_invoke_ops (EL i source.bb_instructions).inst_operands) ((EL
              i source.bb_instructions).inst_outputs) r (MAP (clone_instruction p (fn_labels callee))
              pre) 0))))))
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
  ?tb. lookup_block (STRCAT p lbl) fn'.fn_blocks = SOME tb /\
    MAP inline_inst_fields (DROP k tb.bb_instructions) = MAP inline_inst_fields (FST
      (rewrite_inline_inst (rotate_invoke_ops (EL i source.bb_instructions).inst_operands) ((EL i
      source.bb_instructions).inst_outputs) r (clone_instruction p (fn_labels callee) inst) (SND
      (rewrite_inline_insts (rotate_invoke_ops (EL i source.bb_instructions).inst_operands) ((EL i
      source.bb_instructions).inst_outputs) r (MAP (clone_instruction p (fn_labels callee)) (TAKE k
      cb.bb_instructions)) 0))) ++ FST (rewrite_inline_insts (rotate_invoke_ops (EL i
      source.bb_instructions).inst_operands) ((EL i source.bb_instructions).inst_outputs) r (MAP
      (clone_instruction p (fn_labels callee)) (DROP (SUC k) cb.bb_instructions)) (SND
      (rewrite_inline_inst (rotate_invoke_ops (EL i source.bb_instructions).inst_operands) ((EL i
      source.bb_instructions).inst_outputs) r (clone_instruction p (fn_labels callee) inst) (SND
      (rewrite_inline_insts (rotate_invoke_ops (EL i source.bb_instructions).inst_operands) ((EL i
      source.bb_instructions).inst_outputs) r (MAP (clone_instruction p (fn_labels callee)) (TAKE k
      cb.bb_instructions)) 0))))))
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
  metis_tac[get_instruction_drop]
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

Triviality inl_site_clone_fields:
  inline_one_site caller callee site_id ist = SOME (fn',ist') /\
  find_invoke_site callee.fn_name site_id caller.fn_blocks 0 = SOME (b,i) /\
  oEL b caller.fn_blocks = SOME source /\ wf_function caller /\
  p = inline_prefix ist.is_inline_count /\ r = return_block_label p ist.is_label_counter /\
  ~MEM r (fn_labels caller) /\ i < LENGTH source.bb_instructions /\
  (EL i source.bb_instructions).inst_opcode = INVOKE /\
  lookup_block lbl callee.fn_blocks = SOME cb /\ bb_well_formed cb /\
  ~MEM (STRCAT p lbl) (fn_labels caller) /\ STRCAT p lbl <> r /\
  get_instruction cb k = SOME inst /\
  inst.inst_opcode <> RET /\ inst.inst_opcode <> RETFMP ==>
  ?tb j. lookup_block (STRCAT p lbl) fn'.fn_blocks = SOME tb /\
         get_instruction tb k = SOME j /\
         j.inst_outputs = MAP (STRCAT p) inst.inst_outputs /\
         (j.inst_opcode = INVOKE <=> inst.inst_opcode = INVOKE) /\
         (~is_param_opcode inst.inst_opcode ==>
          inline_inst_fields j = inline_inst_fields (clone_instruction p (fn_labels callee) inst))
Proof
  strip_tac >>
  mp_tac (SPEC_ALL inl_site_clone_rewrite) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `(clone_instruction p (fn_labels callee) inst).inst_opcode = inst.inst_opcode` by
    simp[clone_instruction_def] >>
  qabbrev_tac `args = rotate_invoke_ops (EL i source.bb_instructions).inst_operands` >>
  qabbrev_tac `idx = SND (rewrite_inline_insts args (EL i source.bb_instructions).inst_outputs r
    (MAP (clone_instruction p (fn_labels callee)) (TAKE k cb.bb_instructions)) 0)` >>
  Cases_on `is_param_opcode inst.inst_opcode` >>
  Cases_on `idx < LENGTH args` >>
  asm_simp_tac (srw_ss()) [LET_THM, rewrite_inline_inst_def] >>
  (clone_rewrite_drop_tac >>
   drule get_instruction_drop >> strip_tac >>
   qexistsl_tac [`tb`, `h`] >>
   fs[inline_inst_fields_def, clone_instruction_def] >>
   RULE_ASSUM_TAC (CONV_RULE (DEPTH_CONV ETA_CONV)) >>
   simp[] >>
   disch_tac >> spose_not_then assume_tac >> fs[is_param_opcode_def])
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
  strip_tac >> drule_all inl_site_clone_fields >> metis_tac[]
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
    (mp_tac (Q.SPECL [`MAP (clone_instruction p (fn_labels callee))
                          (TAKE k cb.bb_instructions)`, `0`]
       (Q.INST [`outs` |-> `(EL i source.bb_instructions).inst_outputs`,
                `ret` |-> `r`] rewrite_inline_param_prefix)) >>
     impl_tac
     >- (simp[EVERY_MAP, clone_instruction_def, LENGTH_TAKE_EQ] >>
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
  clone_rewrite_drop_tac >>
  drule get_instruction_drop >> strip_tac >>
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

Theorem inl_finite_context_start_at:
  run_context fuel C vs = r /\ terminates r /\ inliner_shape_ok_at shape C ==>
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
    by (drule_then strip_assume_tac inliner_shape_context_functions_at >>
        fs[EVERY_MEM, wf_function_def] >> metis_tac[lookup_function_MEM]) >>
  qpat_assum `finite_run C fn s0 r`
    (mp_tac o MATCH_MP (cj 3 finite_decoration_complete)) >>
  disch_then (qspecl_then [`q`, `0`, `s1`] mp_tac) >>
  simp[Abbr`q`, decoration_entry_def, decoration_at_def] >>
  metis_tac[]
QED

Theorem inl_finite_context_start:
  run_context fuel C vs = r /\ terminates r /\ inliner_shape_ok C ==>
  ?fn entry q w qe d.
    joint_initial vs C q /\ decorated_run C fn entry r q 0 w qe d
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_finite_context_start_at))
QED

Theorem inl_terminating_context_path_at:
  run_context fuel C vs = r /\ terminates r /\ inliner_shape_ok_at shape C ==>
  ?q w qe.
    joint_initial vs C q /\ joint_segment C q w qe /\ decoration_finish C r qe
Proof
  strip_tac >> drule_all inl_finite_context_start_at >> strip_tac >>
  metis_tac[cj 3 decorated_execution_segment, cj 3 decorated_execution_finish]
QED

Theorem inl_terminating_context_path:
  run_context fuel C vs = r /\ terminates r /\ inliner_shape_ok C ==>
  ?q w qe.
    joint_initial vs C q /\ joint_segment C q w qe /\ decoration_finish C r qe
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_terminating_context_path_at))
QED

Theorem inl_scalar_operand_provenance:
  occ_frame_reachable vs C stk PG G tn fn inst s n a U B HP H /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (a::MAP (\u. u.of_owner) U) H G /\
  active_inst fn inst s /\ MEM op inst.inst_operands /\
  ~MEM inst.inst_opcode [INVOKE;LT;GT;EQ;SETFMP] /\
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
    (`fn_ptr_ok P fn` by fs[EVERY_MEM] >>
     `MEM inst (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
     `inst.inst_opcode <> SETFMP` by fs[MEM] >>
     drule_all fn_ptr_ok_non_setfmp >> simp[]) >>
  `op_prov G op = NONE` by
    (Cases_on `op` >> simp[op_prov_def] >> rename1 `FLOOKUP G v` >>
     Cases_on `FLOOKUP G v` >> simp[] >>
     `v IN fn_pv P fn` by (fs[SUBSET_DEF, FLOOKUP_DEF] >> metis_tac[]) >>
     fs[ptr_use_ok_def] >> metis_tac[]) >>
  drule occurrence_op_erasure >> disch_then (qspec_then `op` mp_tac) >>
  Cases_on `op_prov H op` >> simp[occurrence_param_ok_def]
QED

Theorem inl_annotated_scalar_operand_provenance:
  occ_frame_reachable vs C stk PG G tn fn inst s n a U B HP H /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_annotation_ok (dyn_floor C vs) n a U B HP H stk PG G s /\
  active_inst fn inst s /\ MEM op inst.inst_operands /\
  ~MEM inst.inst_opcode [INVOKE;LT;GT;EQ;SETFMP] /\
  ~is_pointer_preserving_op inst.inst_opcode /\
  (FILTER ($= op) inst.inst_operands = [op] ==>
    !ops. mem_read_ops inst = SOME ops \/ mem_write_ops inst = SOME ops ==>
      ops.iao_ofst <> op) ==>
  op_prov G op = NONE /\ op_prov H op = NONE
Proof
  strip_tac >> irule inl_scalar_operand_provenance >>
  fs[occurrence_annotation_ok_def] >> metis_tac[]
QED

Theorem inl_fit_immutable_operand_prov:
  frame_reachable vs C stk PG G tn fn i s /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\ active_inst fn i s /\
  MEM i.inst_opcode [ILOAD;ISTORE] ==>
  !op. MEM op i.inst_operands ==> op_prov G op = NONE
Proof
  strip_tac >> gen_tac >> disch_tac >>
  drule frame_reachable_prov_support >> disch_then (qspec_then `P` mp_tac) >>
  simp[] >> strip_tac >>
  `fn_ptr_ok P fn` by fs[EVERY_MEM] >>
  `MEM i (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
  Cases_on `op` >> simp[op_prov_def] >> rename1 `FLOOKUP G v = NONE` >>
  `v NOTIN fn_pv P fn` by
    (`i.inst_opcode <> SETFMP` by fs[MEM] >>
     drule_all fn_ptr_ok_non_setfmp >> fs[MEM] >> metis_tac[]) >>
  fs[SUBSET_DEF, FLOOKUP_DEF] >> metis_tac[]
QED

Theorem inl_fit_storage_operand_prov:
  occ_frame_reachable vs C stk PG G tn fn i s n owner U B HP H /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  active_inst fn i s /\ MEM op i.inst_operands /\
  MEM i.inst_opcode [SLOAD;SSTORE;TLOAD;TSTORE;ILOAD;ISTORE] ==>
  op_prov G op = NONE /\ op_prov H op = NONE
Proof
  strip_tac >> Cases_on `MEM i.inst_opcode [ILOAD;ISTORE]`
  >- (drule occ_frame_reachable_projection >> strip_tac >>
      `op_prov G op = NONE` by
       (drule_all inl_fit_immutable_operand_prov >> disch_then irule >> simp[]) >>
      drule occurrence_op_erasure >> disch_then (qspec_then `op` mp_tac) >>
      Cases_on `op_prov H op` >> simp[occurrence_param_ok_def]) >>
  drule inl_scalar_operand_provenance >> disch_then (qspec_then `op` mp_tac) >>
  (impl_tac >- (fs[MEM] >> simp[pointerConfinedDefsTheory.is_pointer_preserving_op_def, memLocDefsTheory.mem_read_ops_def,
                                memLocDefsTheory.mem_write_ops_def] >> metis_tac[])) >> simp[]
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

Theorem inl_context_result_cases_at:
  run_context fuel C vs = r /\ terminates r /\ inliner_shape_ok_at shape C ==>
  (?post. r = Halt post) \/ (?tag post. r = Abort tag post)
Proof
  strip_tac >>
  `!vals t. run_context fuel C vs <> IntRet vals t` by
    (rpt gen_tac >> irule run_context_not_int_ret >> rpt strip_tac >>
     `fn.fn_name = name` by metis_tac[lookup_function_selected_name] >>
     `ctx_wf C` by metis_tac[inliner_shape_ctx_wf_at] >>
     `MEM fn (reachable_ctx C).ctx_functions` by
       (simp[reachable_ctx_def, MEM_FILTER] >>
        metis_tac[fcg_analyze_entry_reachable, lookup_function_MEM]) >>
     `o1_fn_shape_at shape (reachable_ctx C) fn` by metis_tac[inliner_reachable_fn_shape_at] >>
     Cases_on `shape` >>
     gvs[o1_fn_shape_at_def, o1_fn_shape_def, entry_fn_no_return_def, reachable_ctx_def]) >>
  Cases_on `r` >> gvs[terminates_def] >> metis_tac[run_context_not_ok]
QED

Theorem inl_context_result_cases:
  run_context fuel C vs = r /\ terminates r /\ inliner_shape_ok C ==>
  (?post. r = Halt post) \/ (?tag post. r = Abort tag post)
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_context_result_cases_at))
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
    (simp[Abbr`suffix`, GSYM EVERY_MEM] >>
     irule inline_invoke_suffix_nonphi >> simp[]) >>
  `MAP (\inst. if inst.inst_opcode <> PHI then inst
               else subst_label_inst source_bb.bb_label r inst) suffix = suffix` by
    (CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [GSYM (CONJUNCT1 MAP_ID)])) >>
     PURE_REWRITE_TAC [MAP_EQ_f] >> simp[]) >>
  `MAP inline_inst_fields tb.bb_instructions = MAP inline_inst_fields suffix` by
    (qpat_x_assum `MAP inline_inst_fields tb.bb_instructions = _` mp_tac >>
     simp[] >>
     Cases_on `MEM r (bb_succs <|bb_label := r; bb_instructions := suffix|>)` >> simp[]) >>
  `EVERY (\inst. inst.inst_opcode <> PHI) tb.bb_instructions` by
    (qpat_assum `MAP inline_inst_fields tb.bb_instructions = _`
       (mp_tac o Q.AP_TERM `EVERY (\fields. FST fields <> PHI)`) >>
     simp[EVERY_MAP, inline_inst_fields_def, EVERY_MEM]) >>
  `phi_prefix_length tb.bb_instructions = 0` by
    simp[no_phis_phi_prefix_length_zero] >>
  qexists_tac `tb` >> simp[enters_block_def, jump_to_def] >>
  Cases_on `tb.bb_instructions` >> gvs[phi_prefix_length_def, eval_phis_def] >>
  Cases_on `h.inst_opcode = PHI` >> gvs[]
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
       inl_value_agree_bounded sites dyn (w2n t.vs_fmp) (phi_prov f.if_state.vs_prev_bb f.if_occ phi)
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
       inl_value_agree_bounded sites dyn (w2n t.vs_fmp) (phi_prov f.if_state.vs_prev_bb f.if_occ phi)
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
            inl_value_agree_bounded sites dyn (w2n t.vs_fmp) (phi_prov f.if_state.vs_prev_bb f.if_occ i)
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
  `target.vs_fmp = t.vs_fmp` by
    (drule eval_phis_only_updates_vs_vars >>
     disch_then (mp_tac o Q.AP_TERM `\s. s.vs_fmp`) >> simp[]) >>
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
         inl_value_agree_bounded sites dyn (w2n t.vs_fmp) (phi_prov f.if_state.vs_prev_bb f.if_occ i)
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
    (drule inl_R_vars_labels >> simp[]) >>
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
    (drule inl_R_vars_labels >> simp[]) >>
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
    TAKE (phi_prefix_length (FST (rewrite_inline_insts args outs r (MAP (clone_instruction p labels)
      instrs) k))) (FST (rewrite_inline_insts args outs r (MAP (clone_instruction p labels) instrs) k))
      =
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
  inl_param_values sites dyn bound HP PG src dst <=>
    LENGTH src = LENGTH dst /\
    !k. k < LENGTH src ==>
      inl_value_agree_bounded sites dyn bound
        (if k < LENGTH HP then EL k HP else NONE)
        (if k < LENGTH PG then EL k PG else NONE)
        {} (EL k src) (EL k dst)
End

Theorem inl_param_values_extend_maps:
  inl_param_values sites dyn bound HP PG ps qs /\ sites SUBMAP sites' /\ dyn SUBMAP dyn' /\
  bound <= bound' ==>
  inl_param_values sites' dyn' bound' HP PG ps qs
Proof
  simp[inl_param_values_def] >> strip_tac >>
  rpt strip_tac >> first_x_assum (qspec_then `k` mp_tac) >>
  simp[] >>
  qmatch_goalsub_abbrev_tac `inl_value_agree_bounded sites dyn bound hp pg _ _ _` >>
  Cases_on `hp` >- (Cases_on `pg` >> simp[inl_value_agree_bounded_def, inl_value_agree_def, pairTheory.UNCURRY] >>
    PairCases_on `x` >> Cases_on `x1 = 0` >>
    simp[inl_value_agree_bounded_def, inl_value_agree_def] >>
    metis_tac[SUBMAP_FLOOKUP_EQN, LESS_EQ_TRANS]) >>
  simp[inl_value_agree_bounded_def, inl_value_agree_def, ld_value_agree_def] >> metis_tac[SUBMAP_FLOOKUP_EQN]
QED

Theorem inl_retained_param_step:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f rest i j /\ j.inst_opcode = i.inst_opcode /\
  i.inst_operands = [Lit idx] /\ j.inst_operands = [Lit idx] /\
  i.inst_outputs = [v] /\
  (i.inst_opcode = PARAM /\
     inl_param_values sites dyn (w2n t.vs_fmp) HP PG f.if_state.vs_params t.vs_params \/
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
  qabbrev_tac `k = i with inst_operands := [Lit addr]` >>
  `!inst u. inst.inst_opcode = SELFDESTRUCT /\ ~u.vs_call_ctx.cc_static /\
            eval_operands inst.inst_operands u = SOME [addr] ==>
            step_inst_base inst u = step_inst_base k u` by
    (rpt strip_tac >>
     qpat_x_assum `eval_operands inst.inst_operands u = SOME [addr]`
       (strip_assume_tac o MATCH_MP inl_eval_storage_key) >>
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

Theorem inl_map_operand_case:
  inl_map_operand f op = (case op of Var v => Var (f v) | _ => op)
Proof
  Cases_on `op` >> simp[inl_map_operand_def]
QED

Theorem inl_map_operand_fn:
  inl_map_operand f = (\op. case op of Var v => Var (f v) | _ => op)
Proof
  simp[FUN_EQ_THM, inl_map_operand_case]
QED

Theorem inl_clone_operand_case:
  clone_operand p labs op =
    case op of Label l => Label (if MEM l labs then STRCAT p l else l)
    | _ => inl_map_operand (STRCAT p) op
Proof
  Cases_on `op` >> simp[clone_operand_def, inl_map_operand_def] >>
  IF_CASES_TAC >> simp[]
QED

Theorem inl_clone_unrenamed_label_operands:
  (!l. MEM (Label l) ops ==> ~MEM l labs) ==>
  MAP (clone_operand p labs) ops = MAP (inl_map_operand (STRCAT p)) ops
Proof
  strip_tac >> irule MAP_CONG >> simp[] >>
  Cases >> simp[inl_clone_operand_case, inl_map_operand_def] >>
  strip_tac >> res_tac >> simp[]
QED

Theorem inl_allocation_value_opcode:
  MEM opc [ALLOCA;DALLOCA] ==>
  ~MEM opc [JMP;JNZ;PHI;INVOKE;RET;RETFMP] /\ ~is_param_opcode opc
Proof
  simp[MEM] >> strip_tac >> simp[is_param_opcode_def]
QED

Theorem inl_map_operand_id:
  inl_map_operand I = I
Proof
  simp[FUN_EQ_THM] >> Cases >> simp[inl_map_operand_def]
QED

Theorem inl_eval_mapped_operand_vars_bounded:
  inl_vars_agree sites dyn f t /\ f.if_state.vs_labels = t.vs_labels /\
  f.if_tvar = tn.t_var /\ (!v. op = Var v ==> ~retpc_var f.if_fn v) /\
  eval_operand op f.if_state = SOME x ==>
  ?y. eval_operand (inl_map_operand f.if_var op) t = SOME y /\
      inl_value_agree_bounded sites dyn (w2n t.vs_fmp) (op_prov f.if_occ op) (op_prov f.if_prov op)
        (op_taint tn op) x y
Proof
  strip_tac >>
  drule_all inl_eval_operand_bounded >> disch_then (qspec_then `tn` mp_tac) >>
  `(tn with t_var := f.if_tvar) = tn` by simp[taint_component_equality] >>
  simp[inl_map_operand_case]
QED

Theorem inl_eval_mapped_operand_bounded:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\
  f.if_tvar = tn.t_var /\ (!v. op = Var v ==> ~retpc_var f.if_fn v) /\
  eval_operand op f.if_state = SOME x ==>
  ?y. eval_operand (inl_map_operand f.if_var op) t = SOME y /\
      inl_value_agree_bounded sites dyn (w2n t.vs_fmp) (op_prov f.if_occ op) (op_prov f.if_prov op)
        (op_taint tn op) x y
Proof
  strip_tac >>
  `inl_vars_agree sites dyn f t /\ f.if_state.vs_labels = t.vs_labels` by
    (drule inl_R_vars_labels >> simp[]) >>
  drule_all inl_eval_mapped_operand_vars_bounded >> simp[]
QED

Theorem inl_eval_mapped_operand_vars:
  inl_vars_agree sites dyn f t /\ f.if_state.vs_labels = t.vs_labels /\
  f.if_tvar = tn.t_var /\ (!v. op = Var v ==> ~retpc_var f.if_fn v) /\
  eval_operand op f.if_state = SOME x ==>
  ?y. eval_operand (inl_map_operand f.if_var op) t = SOME y /\
      inl_value_agree sites dyn (op_prov f.if_occ op) (op_prov f.if_prov op)
        (op_taint tn op) x y
Proof
  strip_tac >> drule_all inl_eval_mapped_operand_vars_bounded >>
  metis_tac[inl_value_agree_bounded_imp]
QED

Theorem inl_eval_mapped_operand:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\
  f.if_tvar = tn.t_var /\ (!v. op = Var v ==> ~retpc_var f.if_fn v) /\
  eval_operand op f.if_state = SOME x ==>
  ?y. eval_operand (inl_map_operand f.if_var op) t = SOME y /\
      inl_value_agree sites dyn (op_prov f.if_occ op) (op_prov f.if_prov op)
        (op_taint tn op) x y
Proof
  strip_tac >> drule_all inl_eval_mapped_operand_bounded >>
  metis_tac[inl_value_agree_bounded_imp]
QED

Theorem inl_mapped_regular_operand:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  opaque_use_ok f.if_fn /\ active_inst f.if_fn i f.if_state /\
  ~MEM i.inst_opcode [ASSIGN;PHI;RET;RETFMP;DRET] /\ MEM op i.inst_operands /\
  eval_operand op f.if_state = SOME x ==>
  ?y. eval_operand (inl_map_operand f.if_var op) t = SOME y /\
      inl_value_agree sites dyn (op_prov f.if_occ op) (op_prov f.if_prov op) (op_taint tn op) x y
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `!v. ~retpc_use_ok i v` by fs[retpc_use_ok_def] >>
  irule inl_eval_mapped_operand >> simp[] >> metis_tac[ld_active_operand_non_retpc]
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

Theorem inl_mapped_eval_defined_back:
  s.vs_labels = t.vs_labels /\
  (!v. op = Var v ==> IS_SOME (lookup_var v s)) /\
  IS_SOME (eval_operand (inl_map_operand ren op) t) ==>
  IS_SOME (eval_operand op s)
Proof
  Cases_on `op` >> simp[inl_map_operand_def, eval_operand_def]
QED

Theorem inl_available_lookup:
  inl_available f s t ==>
  !w x. lookup_var w s = SOME x ==> ?y. lookup_var (f w) t = SOME y
Proof
  simp[inl_available_def, optionTheory.IS_SOME_EXISTS] >> metis_tac[]
QED

Theorem inl_available_operand:
  inl_available f s t /\ IS_SOME (eval_operand op s) ==>
  IS_SOME (eval_operand (case op of Var v => Var (f v) | _ => op) t)
Proof
  Cases_on `op` >> rw[inl_available_def, eval_operand_def] >> gvs[eval_operand_def]
QED

Theorem inl_available_update:
  inl_available f s t /\ INJ f UNIV UNIV ==>
  inl_available f (update_var v x s) (update_var (f v) y t)
Proof
  rw[inl_available_def, lookup_var_def, update_var_def, FLOOKUP_UPDATE] >>
  Cases_on `v = v'` >> gvs[INJ_DEF] >>
  `f v <> f v'` by metis_tac[] >> simp[]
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
       metis_tac[get_instruction_drop] >>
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
   get_instruction tb dst.vs_inst_idx = SOME ti` by metis_tac[get_instruction_drop] >>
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
            (ACCEPT_TAC o CONJUNCT2 o MATCH_MP get_instruction_drop))
      >- (qpat_assum `DROP dst.vs_inst_idx _ = _`
            (ACCEPT_TAC o CONJUNCT2 o MATCH_MP get_instruction_drop)) >>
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
      [first_assum (ACCEPT_TAC o CONJUNCT1 o MATCH_MP get_instruction_drop),
       first_assum (ACCEPT_TAC o CONJUNCT2 o MATCH_MP get_instruction_drop)]) >>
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

Theorem inl_decoration_base_exit:
  decoration_finish C r (JointConfig stk PG G tn fn i s oms om hs h) /\
  ~s.vs_halted /\ ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) ==>
  i.inst_opcode <> INVOKE /\ step_inst_base i s = r
Proof
  simp[decoration_finish_def, local_pending_def, finite_step_iff] >>
  rpt strip_tac >> gvs[step_inst_non_invoke] >>
  metis_tac[step_inst_base_OK_preserves_halted]
QED

Theorem inl_straight_segment_result:
  (!i s. P s /\ get_instruction bb s.vs_inst_idx = SOME i ==>
    i.inst_opcode <> INVOKE /\
    (!ret post. step_inst_base i s <> IntRet ret post) /\
    (!post. step_inst_base i s = OK post ==>
      ~is_terminator i.inst_opcode /\ post.vs_current_bb = s.vs_current_bb /\
      P (post with vs_inst_idx := SUC s.vs_inst_idx))) ==>
  !w q. joint_segment C q w qe /\ decoration_finish C r qe /\
    ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) /\
    (case q of JointConfig stk PG G tn fn i s oms om hs h =>
      active_inst fn i s /\ ALL_DISTINCT (fn_labels fn) /\
      lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\ P s /\ ~s.vs_halted) ==>
    case q of JointConfig stk PG G tn fn i s oms om hs h => exec_block 0 C bb s = r
Proof
  disch_tac >> Induct
  >- (qx_gen_tac `q` >> Cases_on `q` >> simp[joint_segment_def] >>
      disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
      qpat_x_assum `qe = JointConfig _ _ _ _ _ _ _ _ _ _ _` SUBST_ALL_TAC >>
      drule_all inl_decoration_base_exit >> strip_tac >>
      `get_instruction bb v.vs_inst_idx = SOME i0` by
        metis_tac[active_inst_block_lookup, optionTheory.SOME_11] >>
      simp[Once exec_block_def, step_inst_non_invoke] >>
      qpat_assum `(?post. r = Halt post) \/ _` strip_assume_tac >> gvs[]) >>
  qx_gen_tac `edge` >> PairCases_on `edge` >>
  qx_gen_tac `q` >> namedCases_on `q` ["stk PG G tn fn i s oms om hs hist"] >>
  simp[joint_segment_def] >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `get_instruction bb s.vs_inst_idx = SOME i` by
    metis_tac[active_inst_block_lookup, optionTheory.SOME_11] >>
  qpat_assum `!i s. P s /\ get_instruction bb s.vs_inst_idx = SOME i ==> _`
    (qspecl_then [`i`,`s`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  mp_tac (Q.INST [`inst` |-> `i`, `h` |-> `hist`, `ev` |-> `edge0`,
    `q` |-> `edge1`] joint_transition_straight) >>
  impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >> strip_tac >>
  qpat_x_assum `edge0 = SOME _` SUBST_ALL_TAC >>
  qpat_x_assum `joint_transition _ _ _ _` mp_tac >>
  simp_tac bool_ss [joint_transition_ordinary] >> strip_tac >>
  `step_inst_base i s = OK post` by metis_tac[step_inst_non_invoke] >>
  `post.vs_current_bb = s.vs_current_bb /\ ~post.vs_halted /\
    P (post with vs_inst_idx := SUC s.vs_inst_idx)` by
    metis_tac[step_inst_base_OK_preserves_halted] >>
  qpat_x_assum `edge1 = JointConfig _ _ _ _ _ _ _ _ _ _ _` SUBST_ALL_TAC >>
  first_x_assum (drule_at (Pat `joint_segment _ _ _ _`)) >>
  simp[] >> strip_tac >> simp[Once exec_block_def, step_inst_non_invoke] >>
  metis_tac[]
QED

Triviality inl_revert_forward_window_step:
  (?mid rev tail. DROP s.vs_inst_idx bb.bb_instructions = mid ++ rev::tail /\
    EVERY (\j. MEM j.inst_opcode [ASSIGN; RETURNDATACOPY]) mid /\
    rev.inst_opcode = REVERT) /\ get_instruction bb s.vs_inst_idx = SOME i ==>
  i.inst_opcode <> INVOKE /\
  (!ret post. step_inst_base i s <> IntRet ret post) /\
  (!post. step_inst_base i s = OK post ==>
    ~is_terminator i.inst_opcode /\ post.vs_current_bb = s.vs_current_bb /\
    ?mid rev tail. DROP (SUC s.vs_inst_idx) bb.bb_instructions = mid ++ rev::tail /\
      EVERY (\j. MEM j.inst_opcode [ASSIGN; RETURNDATACOPY]) mid /\
      rev.inst_opcode = REVERT)
Proof
  strip_tac >> Cases_on `mid` >> gvs[EVERY_DEF]
  >- (`i = rev` by metis_tac[get_instruction_drop, optionTheory.SOME_11] >>
      gvs[step_inst_base_opcode_eqs, AllCaseEqs()]) >>
  rename1 `EVERY _ rest` >>
  drule_all get_instruction_drop >> strip_tac >>
  rpt strip_tac >> gvs[is_terminator_def, step_inst_base_opcode_eqs, AllCaseEqs(),
    update_var_def, write_memory_with_expansion_def, write_memory_def] >> metis_tac[]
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
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (BETA_RULE (Q.INST [`P` |-> `\s:venom_state.
    ?mid rev tail. DROP s.vs_inst_idx bb.bb_instructions = mid ++ rev::tail /\
      EVERY (\j. MEM j.inst_opcode [ASSIGN; RETURNDATACOPY]) mid /\
      rev.inst_opcode = REVERT`] inl_straight_segment_result)) >>
  impl_tac
  >- (simp_tac bool_ss [venom_state_accfupds, combinTheory.K_THM] >>
      metis_tac[inl_revert_forward_window_step]) >>
  disch_then (qspecl_then [`w`, `JointConfig stk PG G tn fn inst s oms om hs h`] mp_tac) >>
  qpat_x_assum `q = JointConfig _ _ _ _ _ _ _ _ _ _ _` SUBST_ALL_TAC >>
  simp_tac bool_ss [joint_config_case_def] >>
  impl_tac
  >- (rpt (conj_tac >- first_assum ACCEPT_TAC) >> conj_tac
      >- (qexistsl_tac [`mid`, `rev`, `tail`] >>
          rpt conj_tac >> first_assum ACCEPT_TAC) >>
      first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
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
      drule get_instruction_drop >> strip_tac >>
      qpat_x_assum `exec_block _ _ _ _ = _` mp_tac >>
      simp[Once exec_block_def, step_inst_non_invoke, step_inst_base_opcode_eqs,
           AllCaseEqs()] >> strip_tac >> gvs[]) >>
  simp[] >> rpt gen_tac >> disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule get_instruction_drop >> strip_tac >>
  qpat_x_assum `exec_block _ _ _ _ = _` mp_tac >>
  simp[Once exec_block_def, step_inst_non_invoke, step_inst_base_opcode_eqs,
       is_terminator_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  rename1 `eval_operand _ s = SOME x` >>
  first_x_assum (qspec_then `update_var out x s with vs_inst_idx := SUC s.vs_inst_idx` mp_tac) >>
  simp[] >>
  drule get_instruction_drop >> simp[]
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
    metis_tac[get_instruction_drop] >>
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
         (mp_tac o CONJUNCT2 o MATCH_MP get_instruction_drop) >> simp[]) >>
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

Definition inl_frame_projection_def:
  inl_frame_projection discarded (f:inl_frame) s G H tv <=>
    f.if_state = s /\
    f.if_prov = DRESTRICT G (COMPL discarded) /\
    f.if_occ = DRESTRICT H (COMPL discarded) /\
    f.if_tvar = inl_decode_mask_tvar discarded s tv
End

Definition inl_saved_frame_projected_def:
  inl_saved_frame_projected discarded f cf ofr <=>
    f.if_fn = cf.cf_fn /\ f.if_owner = ofr.of_owner /\
    inl_frame_projection (discarded ofr.of_owner)
      f cf.cf_state cf.cf_prov ofr.of_prov cf.cf_tvar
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

Definition inl_saved_activations_projected_def:
  (inl_saved_activations_projected discarded vs C lo D site sites dyn child stk U [] <=> stk = [] /\ U = []) /\
  (inl_saved_activations_projected discarded vs C lo D site sites dyn child stk U ((f,fs,a)::rest) <=>
    ?cf stk' ofr U' tn sites0 dyn0.
      stk = cf::stk' /\ U = ofr::U' /\ inl_saved_frame_projected discarded f cf ofr /\
      inl_at_activation vs C a /\ inl_target_call C a child /\
      inl_site_frame_position site f fs a /\
      inl_R lo D tn sites0 dyn0 (inl_site_clone_ids site) (f::fs) a.ia_state /\
      sites0 SUBMAP sites /\ dyn0 SUBMAP dyn /\
      EVERY (\p. inl_available p.if_var p.if_state a.ia_state) (f::fs) /\
      case fs of
        [] => inl_saved_activations_projected discarded vs C lo D site sites dyn a stk' U' rest
      | [g] => ?cf' stk'' ofr' U''.
          stk' = cf'::stk'' /\ U' = ofr'::U'' /\ inl_saved_frame_projected discarded g cf' ofr' /\
          inl_saved_activations_projected discarded vs C lo D site sites dyn a stk'' U'' rest
      | _ => F)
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
      EVERY (\p. inl_available p.if_var p.if_state a.ia_state) (f::fs) /\
      case fs of
        [] => inl_saved_activations vs C lo D site sites dyn a stk' U' rest
      | [g] => ?cf' stk'' ofr' U''.
          stk' = cf'::stk'' /\ U' = ofr'::U'' /\ inl_saved_frame g cf' ofr' /\
          inl_saved_activations vs C lo D site sites dyn a stk'' U'' rest
      | _ => F)
End

Theorem inl_saved_activations_update:
  inl_saved_activations vs C lo D site sites dyn a stk U suspended /\
  b.ia_fn = a.ia_fn /\ b.ia_entry = a.ia_entry ==>
  inl_saved_activations vs C lo D site sites dyn b stk U suspended
Proof
  Cases_on `suspended` >> simp[inl_saved_activations_def] >>
  PairCases_on `h` >> simp[inl_saved_activations_def, inl_target_call_def] >> metis_tac[]
QED

Definition inl_dynamic_geometry_def:
  inl_dynamic_geometry fl dyn s t <=>
    (!b z c. FLOOKUP dyn (b,z) = SOME c ==>
       0 < z /\ fl <= b /\ fl <= c /\
       b+z <= w2n s.vs_fmp /\ c+z <= w2n t.vs_fmp) /\
    (!b z c d w e. FLOOKUP dyn (b,z) = SOME c /\
       FLOOKUP dyn (d,w) = SOME e /\ (b,z) <> (d,w) ==>
       (b+z <= d \/ d+w <= b) /\ (c+z <= e \/ e+w <= c))
End

Theorem inl_advance_dynamic_ranges_bound:
  inl_dynamic_geometry fl dyn s t ==>
  !b c z. FLOOKUP dyn (b,z) = SOME c ==> b+z < dimword (:256) /\ c+z < dimword (:256)
Proof
  disch_then (assume_tac o CONJUNCT1 o REWRITE_RULE [inl_dynamic_geometry_def]) >>
  rpt gen_tac >> strip_tac >> first_x_assum drule >> strip_tac >>
  metis_tac[w2n_lt, LESS_EQ_LESS_TRANS]
QED

Theorem inl_fit_static_floor:
  ld_joint_geometry sites FEMPTY lo owners ==>
  ld_dyn_floor_ok (MAX lo (dimword (:256))) lo sites FEMPTY
Proof
  simp[ld_dyn_floor_ok_def, ld_joint_geometry_def] >>
  rpt strip_tac >> res_tac >> decide_tac
QED

Theorem inl_empty_mask_injective:
  ld_joint_geometry sites FEMPTY lo owners /\
  (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites FEMPTY) /\
  inl_dynamic_geometry (dyn_floor C vs) dyn s t ==>
  !a b a' b'. inl_memory_demand sites dyn lo {} a b /\
                inl_memory_demand sites dyn lo {} a' b' ==>
                (a = a' <=> b = b')
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  irule inl_memory_demand_injective >>
  qexistsl_tac [`dyn`, `if ctx_has_dalloca C then dyn_floor C vs else MAX lo (dimword (:256))`,
                `lo`, `owners`, `sites`] >> simp[] >>
  Cases_on `ctx_has_dalloca C`
  >- (fs[inl_dynamic_geometry_def] >> metis_tac[]) >>
  `!b z c. FLOOKUP dyn (b,z) <> SOME c` by
    (qpat_x_assum `inl_dynamic_geometry _ _ _ _` mp_tac >>
     simp[inl_dynamic_geometry_def, dyn_floor_def] >> strip_tac >>
     rpt gen_tac >> strip_tac >>
     qpat_x_assum `!b z c. FLOOKUP dyn (b,z) = SOME c ==> _` (drule_then strip_assume_tac) >>
     mp_tac (Q.ISPEC `s.vs_fmp` w2n_lt) >> decide_tac) >>
  simp[] >> metis_tac[inl_fit_static_floor]
QED

Theorem inl_dynamic_geometry_resume:
  dyn0 SUBMAP dyn /\ inl_dynamic_geometry fl dyn0 saved ts /\
  inl_dynamic_geometry fl dyn s t /\
  s'.vs_fmp = saved.vs_fmp /\ t'.vs_fmp = t.vs_fmp ==>
  inl_dynamic_geometry fl dyn0 s' t'
Proof
  simp[inl_dynamic_geometry_def] >> metis_tac[FLOOKUP_SUBMAP]
QED

Theorem inl_ordinary_range_demands:
  inl_value_agree sites dyn (op_prov H op) (op_prov G op) {} x y /\
  ((MEM (w2n x,len) (source_memory_write_ranges inst s) /\ mem_write_ops inst = SOME io) \/
   (MEM (w2n x,len) (source_memory_read_ranges inst s) /\ mem_read_ops inst = SOME io)) /\
  io.iao_ofst = op /\ access_ok lo G fn inst s /\ ~in_revert_forward fn s /\
  occurrence_env_ok fl B owners H G /\ ld_joint_erasure sites B /\
  ld_joint_geometry sites FEMPTY lo owners /\ inl_dynamic_geometry fl dyn s t ==>
  !k. k < len /\ w2n x+k NOTIN mask ==>
      inl_memory_demand sites dyn lo mask (w2n x+k) (w2n y+k)
Proof
  strip_tac >> rpt strip_tac >>
  drule_then assume_tac inl_advance_dynamic_ranges_bound >>
  irule inl_range_demands >> (conj_tac >- first_assum ACCEPT_TAC) >>
  qexists_tac `len` >> (conj_tac >- first_assum ACCEPT_TAC) >>
  irule inl_access_range >> (conj_tac >- first_assum ACCEPT_TAC) >>
  qexistsl_tac [`B`,`G`,`H`,`fl`,`fn`,`inst`,`io`,`op`,`owners`,`s`] >> simp[]
QED

Theorem inl_fit_ordinary_range_demands:
  inl_value_agree sites dyn (op_prov H op) (op_prov G op) {} x y /\
  ((MEM (w2n x,len) (source_memory_write_ranges inst s) /\ mem_write_ops inst = SOME io) \/
   (MEM (w2n x,len) (source_memory_read_ranges inst s) /\ mem_read_ops inst = SOME io)) /\
  io.iao_ofst = op /\ access_ok lo G (fn with fn_blocks := []) inst s /\
  occurrence_env_ok fl B owners H G /\ ld_joint_erasure sites B /\
  ld_joint_geometry sites FEMPTY lo owners /\ inl_dynamic_geometry fl dyn s t ==>
  !k. k < len /\ w2n x+k NOTIN mask ==>
      inl_memory_demand sites dyn lo mask (w2n x+k) (w2n y+k)
Proof
  strip_tac >>
  `~in_revert_forward (fn with fn_blocks := []) s` by
    simp[in_revert_forward_def, revert_forward_at_def, lookup_block_def, FIND_def, INDEX_FIND_def] >>
  rpt strip_tac >> irule inl_ordinary_range_demands >>
  (conj_tac >- first_assum ACCEPT_TAC) >>
  qexistsl_tac [`B`, `G`, `H`, `fl`, `fn with fn_blocks := []`,
                `inst`, `io`, `len`, `op`, `owners`, `s`, `t`] >> simp[]
QED

Theorem inl_matched_alloca_cache:
  inl_R lo D tn sites0 dyn ids fs t /\ sites0 SUBMAP sites /\ MEM f fs /\
  FLOOKUP f.if_state.vs_allocas aid = SOME (b,z) /\
  FLOOKUP sites (f.if_owner,aid) = SOME (b,c,z) ==>
  FLOOKUP t.vs_allocas (f.if_alloca_id aid) = SOME (c,z) /\
  f.if_alloca_id aid IN inl_paid_allocas fs
Proof
  strip_tac >> reverse conj_tac
  >- (simp[inl_paid_allocas_def] >> qexistsl_tac [`f`,`aid`] >>
      fs[FLOOKUP_DEF]) >>
  qhdtm_x_assum `inl_R` (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_R_def, LET_THM, EVERY_MEM]) >>
  first_x_assum (drule_then strip_assume_tac) >>
  first_x_assum (drule_then strip_assume_tac) >>
  fs[SUBMAP_FLOOKUP_EQN] >> metis_tac[optionTheory.SOME_11, pairTheory.PAIR_EQ]
QED

Theorem inl_joint_erasure_insert:
  ld_joint_erasure sites B ==>
  ld_joint_erasure (sites |+ (id,(b,c,z))) (B |+ (id,(b,z)))
Proof
  strip_tac >> fs[ld_joint_erasure_def, FLOOKUP_UPDATE] >>
  rpt gen_tac >> IF_CASES_TAC >> fs[]
QED

Theorem inl_joint_geometry_push_owner:
  ld_joint_geometry sites X lo owners ==>
  ld_joint_geometry sites X lo (n::owners)
Proof
  simp[ld_joint_geometry_def] >> metis_tac[]
QED

Theorem inl_dynamic_geometry_fresh:
  inl_dynamic_geometry fl dyn s t /\ z <> 0 ==>
  FLOOKUP dyn (w2n s.vs_fmp,z) = NONE
Proof
  simp[inl_dynamic_geometry_def] >> strip_tac >>
  Cases_on `FLOOKUP dyn (w2n s.vs_fmp,z)` >> simp[] >>
  qpat_assum `!b z c. FLOOKUP dyn (b,z) = SOME c ==> _`
    (drule_then strip_assume_tac) >> decide_tac
QED

Theorem inl_dynamic_geometry_advance:
  inl_dynamic_geometry fl dyn s t /\ fl <= w2n s.vs_fmp /\ fl <= w2n t.vs_fmp /\
  w2n s'.vs_fmp = w2n s.vs_fmp + z /\ w2n t'.vs_fmp = w2n t.vs_fmp + z ==>
  dyn SUBMAP (if z = 0 then dyn else dyn |+ ((w2n s.vs_fmp,z),w2n t.vs_fmp)) /\ inl_dynamic_geometry
    fl (if z = 0 then dyn else dyn |+ ((w2n s.vs_fmp,z),w2n t.vs_fmp)) s' t'
Proof
  strip_tac >> Cases_on `z = 0`
  >- (simp[LET_THM] >> fs[inl_dynamic_geometry_def] >> metis_tac[]) >>
  simp[LET_THM] >>
  `FLOOKUP dyn (w2n s.vs_fmp,z) = NONE` by metis_tac[inl_dynamic_geometry_fresh] >>
  conj_tac >- (simp[SUBMAP_FLOOKUP_EQN, FLOOKUP_UPDATE] >> fs[FLOOKUP_DEF]) >>
  qpat_x_assum `inl_dynamic_geometry _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_dynamic_geometry_def]) >>
  PURE_REWRITE_TAC [inl_dynamic_geometry_def] >> conj_tac
  >- (rpt gen_tac >> simp[FLOOKUP_UPDATE] >> IF_CASES_TAC >> strip_tac >> fs[] >>
      qpat_assum `!b z c. FLOOKUP dyn (b,z) = SOME c ==> _`
        (drule_then strip_assume_tac) >> decide_tac) >>
  rpt gen_tac >> simp[FLOOKUP_UPDATE] >>
  IF_CASES_TAC >> IF_CASES_TAC >> strip_tac >> fs[]
  >- (qpat_assum `!b z c. FLOOKUP dyn (b,z) = SOME c ==> _`
        (drule_then strip_assume_tac) >> decide_tac)
  >- (qpat_assum `!b z c. FLOOKUP dyn (b,z) = SOME c ==> _`
        (drule_then strip_assume_tac) >> decide_tac) >>
  metis_tac[]
QED

Definition inl_site_boundary_projected_def:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h) n owner U B HP H
    (f:inl_frame) fs active suspended sites dyn <=>
    occ_frame_reachable vs C stk PG G tn fn i s n owner U B HP H /\
    f.if_fn = fn /\ f.if_owner = owner /\
    inl_frame_projection (discarded owner) f s G H tn.t_var /\
    inl_at_activation vs C' active /\
    inl_site_frame_position site f fs active /\
    inl_R lo D tn sites dyn (inl_site_clone_ids site) (f::fs) active.ia_state /\
    EVERY (\p. inl_available p.if_var p.if_state active.ia_state) (f::fs) /\
    (fs = [] ==> inl_param_values sites dyn (w2n active.ia_state.vs_fmp) HP PG s.vs_params active.ia_state.vs_params) /\
    ld_joint_erasure sites B /\
    ld_joint_geometry sites (FEMPTY : (num # num) |-> (num # num)) lo (owner::MAP (\u. u.of_owner) U) /\
    (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites (FEMPTY : (num # num) |-> (num # num))) /\
    inl_dynamic_geometry (dyn_floor C vs) dyn s active.ia_state /\
    (case fs of
       [] => inl_saved_activations_projected discarded vs C' lo D site sites dyn active stk U suspended
     | [g] => ?cf stk' ofr U'.
          stk = cf::stk' /\ U = ofr::U' /\ inl_saved_frame_projected discarded g cf ofr /\
          inl_param_values sites dyn (w2n active.ia_state.vs_fmp) ofr.of_params cf.cf_params
            g.if_state.vs_params
            active.ia_state.vs_params /\
          inl_saved_activations_projected discarded vs C' lo D site sites dyn active stk' U' suspended
     | _ => F)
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
    (fs = [] ==> inl_param_values sites dyn (w2n active.ia_state.vs_fmp) HP PG s.vs_params active.ia_state.vs_params) /\
    ld_joint_erasure sites B /\
    ld_joint_geometry sites (FEMPTY : (num # num) |-> (num # num)) lo (owner::MAP (\u. u.of_owner) U) /\
    (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites (FEMPTY : (num # num) |-> (num # num))) /\
    inl_dynamic_geometry (dyn_floor C vs) dyn s active.ia_state /\
    (case fs of
       [] => inl_saved_activations vs C' lo D site sites dyn active stk U suspended
     | [g] => ?cf stk' ofr U'.
          stk = cf::stk' /\ U = ofr::U' /\ inl_saved_frame g cf ofr /\
          inl_param_values sites dyn (w2n active.ia_state.vs_fmp) ofr.of_params cf.cf_params
            g.if_state.vs_params
            active.ia_state.vs_params /\
          inl_saved_activations vs C' lo D site sites dyn active stk' U' suspended
     | _ => F)
End

Triviality inl_fit_empty_saved_projection:
  inl_saved_frame_projected (\serial. {}) f cf ofr <=> inl_saved_frame f cf ofr
Proof
  simp[inl_saved_frame_projected_def, inl_saved_frame_def, inl_frame_projection_def,
       DRESTRICT_UNIV, functionInlinerDecodeHeadroomTheory.inl_decode_mask_tvar_empty] >>
  metis_tac[]
QED

Triviality inl_fit_empty_saved_activations:
  !suspended a stk U.
  inl_saved_activations_projected (\serial. {}) vs C lo D site sites dyn a stk U suspended <=>
  inl_saved_activations vs C lo D site sites dyn a stk U suspended
Proof
  Induct >> simp[inl_saved_activations_projected_def,inl_saved_activations_def] >>
  gen_tac >> PairCases_on `h` >> Cases_on `h1` >>
  simp[inl_saved_activations_projected_def,inl_saved_activations_def,
       inl_fit_empty_saved_projection] >>
  Cases_on `t` >> simp[]
QED

Theorem inl_fit_empty_boundary:
  inl_site_boundary_projected (\serial. {}) vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn <=>
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn
Proof
  simp[inl_site_boundary_projected_def,inl_site_boundary_def,
       inl_frame_projection_def,DRESTRICT_UNIV,
       functionInlinerDecodeHeadroomTheory.inl_decode_mask_tvar_empty] >>
  EQ_TAC >> strip_tac >> asm_rewrite_tac[] >>
  Cases_on `fs` >> fs[inl_fit_empty_saved_activations] >>
  Cases_on `t` >> fs[inl_fit_empty_saved_activations,inl_fit_empty_saved_projection]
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


Theorem inl_site_boundary_initial_state:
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
         f [] a [] FEMPTY FEMPTY /\
        (case q of JointConfig stk PG G tn fn i s oms om hs h =>
           a.ia_state = s)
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
  Cases_on `src = caller` >>
  simp[entry_taint_def, inl_value_agree_bounded_def, inl_value_agree_def, word_agree_except_def]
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
  strip_tac >> drule_all inl_site_boundary_initial_state >> metis_tac[]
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

Theorem inl_site_layout_has_dalloca_distinct:
  inl_site_layout C C' id ist ist' site /\ ALL_DISTINCT (MAP (\fn. fn.fn_name) C.ctx_functions) /\
  ctx_has_dalloca C ==> ctx_has_dalloca C'
Proof
  simp[inl_site_layout_def, LET_THM, ctx_has_dalloca_def, EXISTS_MEM] >>
  strip_tac >>
  rename1 `MEM f C.ctx_functions` >>
  `lookup_function f.fn_name C.ctx_functions = SOME f` by
    metis_tac[venomInstPropsTheory.lookup_function_self] >>
  Cases_on `f.fn_name = site.site_caller.fn_name`
  >- (gvs[] >> qexists_tac `site.site_target` >> simp[] >>
      metis_tac[lookup_function_MEM, inline_one_site_retains_dalloca]) >>
  qexists_tac `f` >> simp[] >> metis_tac[lookup_function_MEM]
QED

Theorem inl_site_layout_has_dalloca:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  ctx_has_dalloca C ==> ctx_has_dalloca C'
Proof
  metis_tac[inl_site_layout_has_dalloca_distinct, inliner_shape_distinct_fn_names]
QED

Theorem inl_site_selected_invoke:
  inl_site_layout C C' id ist ist' site ==>
  site.site_index < LENGTH site.site_block.bb_instructions /\
  (EL site.site_index site.site_block.bb_instructions).inst_opcode = INVOKE
Proof
  rw[inl_site_layout_def, LET_THM] >>
  fs[get_instruction_def, AllCaseEqs()]
QED

Theorem inl_site_non_invoke_pc:
  inl_site_layout C C' id ist ist' site /\
  active_inst site.site_caller i s /\ i.inst_opcode <> INVOKE ==>
  (s.vs_current_bb = site.site_block.bb_label ==> s.vs_inst_idx <> site.site_index)
Proof
  strip_tac >>
  qpat_assum `inl_site_layout _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_layout_def, LET_THM]) >>
  `ALL_DISTINCT (fn_labels site.site_caller)` by fs[wf_function_def] >>
  drule_all active_inst_block_lookup >> strip_tac >>
  metis_tac[optionTheory.SOME_11]
QED

Theorem inliner_site_callee_entry_label:
  inliner_shape_ok C /\ inl_site_layout C C' id ist ist' site ==>
  fn_entry_label site.site_callee = SOME site.site_callee.fn_name
Proof
  strip_tac >>
  `MEM site.site_callee (reachable_ctx C).ctx_functions` by
    fs[inl_site_layout_def, LET_THM] >>
  drule_all inliner_reachable_fn_shape >> simp[o1_fn_shape_def, fn_shape_ok_def]
QED

Theorem inl_site_caller_fetch_at:
  inl_site_layout C C' id ist ist' site /\ fn_entry_label site.site_callee = SOME lbl /\
  active_inst site.site_caller i s /\ i.inst_opcode <> PHI /\
  inl_caller_pc site.site_block.bb_label site.site_index site.site_return s t /\
  active_inst site.site_target j t ==>
  if s.vs_current_bb = site.site_block.bb_label /\ s.vs_inst_idx = site.site_index
  then j.inst_opcode = JMP /\ j.inst_operands = [Label (STRCAT site.site_prefix lbl)]
  else j = i
Proof
  strip_tac >>
  `?k. active_inst site.site_target k t /\
    (if s.vs_current_bb = site.site_block.bb_label /\ s.vs_inst_idx = site.site_index
     then k.inst_opcode = JMP /\ k.inst_operands = [Label (STRCAT site.site_prefix lbl)]
     else k = i)` by
    (irule inl_site_caller_active >>
     fs[inl_site_layout_def, LET_THM, wf_function_def] >> metis_tac[DECIDE ``SUC n < m ==> n < m``]) >>
  `ALL_DISTINCT (fn_labels site.site_target)` by
    fs[inl_site_layout_def, LET_THM, wf_function_def] >>
  `k = j` by metis_tac[active_inst_block_lookup, optionTheory.SOME_11] >>
  metis_tac[]
QED

Theorem inl_after_nonphi:
  wf_function fn /\ active_inst fn i s /\
  active_inst fn j (s' with vs_inst_idx := SUC s.vs_inst_idx) /\
  s'.vs_current_bb = s.vs_current_bb /\ i.inst_opcode <> PHI ==>
  j.inst_opcode <> PHI
Proof
  strip_tac >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  imp_res_tac active_inst_block_lookup >> gvs[] >>
  `bb_well_formed bb` by metis_tac[wf_function_def, lookup_block_MEM] >>
  fs[bb_well_formed_def, get_instruction_def, AllCaseEqs()] >>
  first_x_assum (qspecl_then [`s.vs_inst_idx`, `SUC s.vs_inst_idx`] mp_tac) >>
  simp[]
QED

Theorem inl_site_position_wf:
  inl_site_layout C C' id ist ist' site /\
  inl_site_frame_position site f fs a /\ wf_function f.if_fn ==>
  wf_function a.ia_fn /\ INJ f.if_var UNIV UNIV
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `wf_function site.site_target` by fs[inl_site_layout_def, LET_THM] >>
  Cases_on `fs` >> fs[inl_site_frame_position_def, INJ_DEF, STRCAT_11] >>
  Cases_on `f.if_fn = site.site_caller` >> fs[]
QED

Theorem inl_occurrence_env_of_reachable:
  occ_frame_reachable vs C stk PG G tn fn i s n owner U B HP H /\
  vs.vs_allocas = FEMPTY /\ ptr_discipline lo C vs ==>
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G
Proof
  strip_tac >> drule occ_frame_reachable_annotation >>
  disch_then (qspec_then `lo` mp_tac) >> simp[occurrence_annotation_ok_def]
QED

Theorem inl_site_layout_from_context_functions:
  inline_at_site reach callee id C.ctx_functions ist = (fns,ist') /\
  EVERY wf_function C.ctx_functions /\
  ALL_DISTINCT (MAP (\fn. fn.fn_name) C.ctx_functions) /\ inliner_site_fresh C ist /\
  MEM callee (reachable_ctx C).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach ==>
  fns = C.ctx_functions /\ ist' = ist \/
  ?site. site.site_callee = callee /\
    inl_site_layout C (C with ctx_functions := fns) id ist ist' site
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all inl_site_context_lookup >> strip_tac >> simp[] >>
  disj2_tac >>
  `MEM caller C.ctx_functions /\ MEM callee C.ctx_functions /\
    MEM caller (reachable_ctx C).ctx_functions` by
    (fs[reachable_ctx_def, MEM_FILTER, EVERY_MEM] >>
     metis_tac[lookup_function_MEM]) >>
  `wf_function caller /\ wf_function callee` by fs[EVERY_MEM] >>
  `(!k. MEM k (fn_ir_inst_ids caller) ==> k < ist.is_next_inst_id) /\
    (!f l. MEM f (reachable_ctx C).ctx_functions /\
           MEM l (fn_labels f) ==>
       ~isPREFIX "inl" l \/ ?k. k < ist.is_inline_count /\ isPREFIX (inline_prefix k) l)` by
    (fs[inliner_site_fresh_def, EVERY_MEM, MEM_FLAT, MEM_MAP] >>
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
  qexistsl_tac [`EL x1 bb.bb_instructions`, `args`] >>
  simp[get_instruction_def]
QED

Theorem inl_site_layout:
  inline_at_site reach callee id C.ctx_functions ist = (fns,ist') /\
  inliner_shape_ok C /\ inliner_site_fresh C ist /\
  MEM callee (reachable_ctx C).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach ==>
  fns = C.ctx_functions /\ ist' = ist \/
  ?site. site.site_callee = callee /\
    inl_site_layout C (C with ctx_functions := fns) id ist ist' site
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_then (MAP_EVERY assume_tac o CONJUNCTS) inliner_shape_context_functions >>
  drule_all_then ACCEPT_TAC inl_site_layout_from_context_functions
QED

Triviality inl_site_layout_clone_fields:
  inl_site_layout C C' id ist ist' site /\
  lookup_block l site.site_callee.fn_blocks = SOME bb /\
  get_instruction bb k = SOME inst /\
  inst.inst_opcode <> RET /\ inst.inst_opcode <> RETFMP ==>
  ?tb j. lookup_block (STRCAT site.site_prefix l) site.site_target.fn_blocks = SOME tb /\
         get_instruction tb k = SOME j /\
         j.inst_outputs = MAP (STRCAT site.site_prefix) inst.inst_outputs /\
         (j.inst_opcode = INVOKE <=> inst.inst_opcode = INVOKE) /\
         (~is_param_opcode inst.inst_opcode ==>
          inline_inst_fields j = inline_inst_fields
            (clone_instruction site.site_prefix (fn_labels site.site_callee) inst))
Proof
  simp_tac (srw_ss()) [inl_site_layout_def, LET_THM] >>
  disch_then (MAP_EVERY strip_assume_tac o CONJUNCTS) >>
  `MEM bb site.site_callee.fn_blocks /\ bb.bb_label = l` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `MEM l (fn_labels site.site_callee)` by metis_tac[fn_labels_def, MEM_MAP] >>
  `bb_well_formed bb` by metis_tac[wf_function_def] >>
  rename1 `find_invoke_site _ _ _ _ = SOME (b,_)` >>
  mp_tac (Q.INST [`caller` |-> `site.site_caller`, `callee` |-> `site.site_callee`,
    `site_id` |-> `id`, `fn'` |-> `site.site_target`, `i` |-> `site.site_index`,
    `p` |-> `site.site_prefix`, `r` |-> `site.site_return`, `lbl` |-> `l`,
    `source` |-> `site.site_block`, `cb` |-> `bb`] (SPEC_ALL inl_site_clone_fields)) >>
  impl_tac >- (fs[get_instruction_def, AllCaseEqs()] >> metis_tac[]) >>
  simp[]
QED

Triviality inl_site_layout_caller_fields:
  inl_site_layout C C' id ist ist' site /\
  lookup_block l site.site_caller.fn_blocks = SOME bb /\
  get_instruction bb k = SOME inst /\
  (l = site.site_block.bb_label ==> k <> site.site_index) ==>
  ?tb j. lookup_block (if l = site.site_block.bb_label /\ site.site_index < k
                      then site.site_return else l)
          site.site_target.fn_blocks = SOME tb /\
         get_instruction tb (if l = site.site_block.bb_label /\ site.site_index < k
                             then k - SUC site.site_index else k) = SOME j /\
         j.inst_opcode = inst.inst_opcode /\ j.inst_outputs = inst.inst_outputs /\
         (inst.inst_opcode <> PHI ==> j = inst)
Proof
  simp_tac (srw_ss()) [inl_site_layout_def, LET_THM] >>
  disch_then (MAP_EVERY strip_assume_tac o CONJUNCTS) >>
  rename1 `find_invoke_site _ _ _ _ = SOME (b,_)` >>
  mp_tac (Q.INST [`caller` |-> `site.site_caller`, `callee` |-> `site.site_callee`,
    `site_id` |-> `id`, `fn'` |-> `site.site_target`, `i` |-> `site.site_index`,
    `p` |-> `site.site_prefix`, `r` |-> `site.site_return`,
    `source` |-> `site.site_block`] (SPEC_ALL inl_site_caller_fields)) >>
  impl_tac >- (fs[wf_function_def] >> decide_tac) >>
  simp[LET_THM]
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
  strip_tac >>
  Cases_on `inst.inst_opcode = ALLOCA`
  >- (fs[inl_site_layout_def, LET_THM] >> metis_tac[]) >>
  drule_all inl_site_layout_clone_fields >> metis_tac[]
QED

Theorem inl_site_layout_caller_inst:
  inl_site_layout C C' id ist ist' site /\
  lookup_block l site.site_caller.fn_blocks = SOME bb /\
  get_instruction bb k = SOME inst /\
  inst.inst_opcode <> PHI /\
  (l = site.site_block.bb_label ==> k <> site.site_index) ==>
  ?tb. lookup_block (if ((l = site.site_block.bb_label /\ site.site_index < k)) then site.site_return
    else l)
         site.site_target.fn_blocks = SOME tb /\
       get_instruction tb (if ((l = site.site_block.bb_label /\ site.site_index < k)) then k - SUC
         site.site_index else k) = SOME inst
Proof
  strip_tac >> drule_all inl_site_layout_caller_fields >> metis_tac[]
QED

Triviality inl_identity_operands:
  inl_operands_mapped I i i
Proof
  `inl_map_operand I = I` by simp[inl_map_operand_id] >>
  simp[inl_operands_mapped_def]
QED

Theorem inl_site_djmp_retained:
  inliner_shape_ok_at shape C /\
  MEM f.if_fn (reachable_ctx C).ctx_functions /\ MEM i (fn_insts f.if_fn) /\
  inl_site_layout C C' id ist ist' site /\ inl_site_frame_position site f fs a /\
  i.inst_opcode = DJMP ==>
  fs = []
Proof
  strip_tac >> drule_all inliner_reachable_djmp_entry_at >> strip_tac >>
  Cases_on `fs` >- simp[] >>
  fs[inl_site_frame_position_def] >>
  qpat_x_assum `inl_site_layout _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE bool_ss [inl_site_layout_def, LET_THM]) >>
  `MEM call (fn_insts site.site_caller)` by
    (simp[fn_insts_def, MEM_fn_insts_blocks_iff] >>
     qexists_tac `site.site_block` >>
     conj_tac >- metis_tac[lookup_block_MEM] >>
     qpat_x_assum `get_instruction _ _ = SOME call` mp_tac >>
     simp_tac (srw_ss()) [get_instruction_def, AllCaseEqs()] >> metis_tac[EL_MEM]) >>
  metis_tac[inliner_reachable_invoke_not_entry_at]
QED

Theorem inl_site_layout_value_inst_at:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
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
             metis_tac[inl_site_non_invoke_pc] >>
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
  `MEM site.site_callee (reachable_ctx C).ctx_functions` by
    fs[inl_site_layout_def, LET_THM] >>
  `f.if_fn = site.site_callee` by fs[inl_site_frame_position_def] >>
  `MEM inst (fn_insts site.site_callee)` by
    metis_tac[active_inst_mem_fn_insts] >>
  `inst.inst_opcode <> DJMP` by metis_tac[inl_site_djmp_retained, NOT_CONS_NIL] >>
  fs[inl_site_frame_position_def] >>
  qpat_assum `f.if_fn = site.site_callee` (RULE_ASSUM_TAC o ONCE_REWRITE_RULE o single) >>
  mp_tac (Q.INST [`l` |-> `f.if_state.vs_current_bb`, `k` |-> `f.if_state.vs_inst_idx`]
    (SPEC_ALL inl_site_layout_clone_inst)) >>
  impl_tac >- fs[] >> strip_tac >>
  `MAP (clone_operand site.site_prefix (fn_labels site.site_callee)) inst.inst_operands =
    MAP (inl_map_operand (STRCAT site.site_prefix)) inst.inst_operands` by
    (irule inl_clone_unrenamed_label_operands >> rpt strip_tac >>
     mp_tac (Q.INST [`fn` |-> `site.site_callee`] (SPEC_ALL inline_source_value_label_at)) >>
     simp[MEM]) >>
  qexists_tac `j` >>
  simp[inl_operands_mapped_def] >>
  conj_tac
  >- (irule contextCodegenRelPropsTheory.lookup_instruction_active >>
      fs[inl_clone_pc_def] >> metis_tac[]) >>
  fs[inline_inst_fields_def, clone_instruction_def] >>
  irule MAP_CONG >> simp[]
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
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_site_layout_value_inst_at))
QED

Overload decode_window_opcode[local] =
  ``\op. pure_decode_opcode op \/ MEM op [MLOAD; ILOAD; SHA3; ASSERT]``

Triviality inl_decode_window_regular:
  decode_window_opcode op ==>
  ~MEM op [JMP; JNZ; DJMP; PHI; INVOKE; RET; RETFMP] /\ ~is_param_opcode op
Proof
  simp[pure_decode_opcode_def, operand_only_opcode_def, is_param_opcode_def] >>
  rpt strip_tac >> gvs[is_param_opcode_def]
QED

Theorem inl_site_decode_window_layout_at:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inl_site_frame_position site f fs a /\ wf_function f.if_fn /\
  lookup_block f.if_state.vs_current_bb f.if_fn.fn_blocks = SOME bb /\
  f.if_state.vs_inst_idx <= m /\ m < LENGTH bb.bb_instructions /\
  (!k. f.if_state.vs_inst_idx <= k /\ k <= m ==>
      decode_window_opcode (EL k bb.bb_instructions).inst_opcode) ==>
  ?tb cut. lookup_block a.ia_state.vs_current_bb a.ia_fn.fn_blocks = SOME tb /\
    INJ f.if_var UNIV UNIV /\
    cut <= f.if_state.vs_inst_idx /\ a.ia_state.vs_inst_idx = f.if_state.vs_inst_idx - cut /\
    (cut = 0 \/ (EL (PRE cut) bb.bb_instructions).inst_opcode = INVOKE) /\
    !k. cut <= k /\ k <= m ==>
      k - cut < LENGTH tb.bb_instructions /\
      (EL (k - cut) tb.bb_instructions).inst_outputs = MAP f.if_var (EL k bb.bb_instructions).inst_outputs /\
      ((EL (k - cut) tb.bb_instructions).inst_opcode = INVOKE <=>
       (EL k bb.bb_instructions).inst_opcode = INVOKE) /\
      (decode_window_opcode (EL k bb.bb_instructions).inst_opcode ==>
        (EL (k - cut) tb.bb_instructions).inst_opcode = (EL k bb.bb_instructions).inst_opcode /\
        inl_operands_mapped f.if_var (EL k bb.bb_instructions) (EL (k - cut) tb.bb_instructions))
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `ALL_DISTINCT (fn_labels a.ia_fn)` by
    metis_tac[inl_site_position_wf, wf_function_def] >>
  Cases_on `fs`
  >- (fs[inl_site_frame_position_def] >>
      Cases_on `f.if_fn = site.site_caller`
      >- (fs[] >>
          qabbrev_tac `lbl = f.if_state.vs_current_bb` >>
          qabbrev_tac `idx = site.site_index` >>
          qabbrev_tac `split = site.site_block.bb_label` >>
          `lbl = split ==> bb = site.site_block` by
            (qpat_assum `inl_site_layout _ _ _ _ _ _` mp_tac >>
             simp_tac (srw_ss()) [inl_site_layout_def, LET_THM] >>
             fs[Abbr `lbl`, Abbr `split`] >> metis_tac[optionTheory.SOME_11]) >>
          `lbl = split ==> idx < f.if_state.vs_inst_idx \/ m < idx` by
            (spose_not_then strip_assume_tac >>
             `f.if_state.vs_inst_idx <= idx /\ idx <= m` by decide_tac >>
             `(EL idx bb.bb_instructions).inst_opcode = INVOKE` by
               (fs[Abbr `idx`] >> metis_tac[inl_site_selected_invoke]) >>
             qpat_assum `!k. f.if_state.vs_inst_idx <= k /\ k <= m ==> _`
               (qspec_then `idx` mp_tac) >>
             simp[pure_decode_opcode_def, operand_only_opcode_def]) >>
          qabbrev_tac `cut = if lbl = split /\ idx < f.if_state.vs_inst_idx then SUC idx else 0` >>
          `cut <= f.if_state.vs_inst_idx` by rw[Abbr `cut`] >>
          `a.ia_state.vs_inst_idx = f.if_state.vs_inst_idx - cut` by
            (fs[inl_caller_pc_def, LET_THM, Abbr `cut`, Abbr `idx`, Abbr `split`, Abbr `lbl`] >> rw[]) >>
          `!k. cut <= k /\ k <= m ==>
            ?tb j. lookup_block a.ia_state.vs_current_bb a.ia_fn.fn_blocks = SOME tb /\
             get_instruction tb (k - cut) = SOME j /\
             j.inst_opcode = (EL k bb.bb_instructions).inst_opcode /\
             j.inst_outputs = (EL k bb.bb_instructions).inst_outputs /\
             ((EL k bb.bb_instructions).inst_opcode <> PHI ==> j = EL k bb.bb_instructions)` by
            (rpt strip_tac >>
             `k < LENGTH bb.bb_instructions /\ (lbl = split ==> k <> idx)` by
               (Cases_on `lbl = split` >> fs[Abbr `cut`, AllCaseEqs()] >> decide_tac) >>
             `(lbl = split /\ idx < k) <=> (lbl = split /\ idx < f.if_state.vs_inst_idx)` by
               (Cases_on `lbl = split` >> fs[Abbr `cut`, AllCaseEqs()] >> decide_tac) >>
             `get_instruction bb k = SOME (EL k bb.bb_instructions)` by simp[get_instruction_def] >>
             mp_tac (Q.INST [`l` |-> `lbl`, `k` |-> `k`, `inst` |-> `EL k bb.bb_instructions`]
               (SPEC_ALL inl_site_layout_caller_fields)) >>
             impl_tac >- fs[Abbr `lbl`, Abbr `split`, Abbr `idx`] >>
             fs[Abbr `cut`, Abbr `idx`, Abbr `split`, Abbr `lbl`, inl_caller_pc_def, LET_THM] >>
             rw[]) >>
          qpat_assum `!k. cut <= k /\ k <= m ==> _` (qspec_then `m` mp_tac) >>
          impl_tac >- decide_tac >>
          disch_then (qx_choose_then `tb` strip_assume_tac) >>
          `cut <> 0 ==> (EL (PRE cut) bb.bb_instructions).inst_opcode = INVOKE` by
            (fs[Abbr `cut`, Abbr `idx`] >> rw[] >> metis_tac[inl_site_selected_invoke]) >>
          qexistsl_tac [`tb`, `cut`] >> simp[INJ_DEF] >>
          rpt strip_tac
          >- metis_tac[] >>
          qpat_assum `!k. cut <= k /\ k <= m ==> _` (drule_all_then strip_assume_tac) >>
          rename1 `lookup_block a.ia_state.vs_current_bb a.ia_fn.fn_blocks = SOME tb'` >>
          `tb' = tb` by metis_tac[optionTheory.SOME_11] >>
          gvs[get_instruction_def, AllCaseEqs()] >>
          qpat_assum `!k. cut <= k /\ k <= m ==> _` (qspec_then `k` mp_tac) >>
          simp[inl_operands_mapped_def, inl_map_operand_id] >>
          fs[pure_decode_opcode_def, operand_only_opcode_def] >> metis_tac[]) >>
      gvs[] >> qexists_tac `0` >> simp[INJ_DEF, inl_identity_operands] >>
      metis_tac[LESS_LESS_EQ_TRANS]) >>
  fs[inl_site_frame_position_def, inl_clone_pc_def] >>
  `bb_well_formed bb` by
    (fs[wf_function_def] >> metis_tac[lookup_block_MEM]) >>
  `!k. k <= m ==> ?tb j. lookup_block a.ia_state.vs_current_bb a.ia_fn.fn_blocks = SOME tb /\
    get_instruction tb k = SOME j /\
    j.inst_outputs = MAP (STRCAT site.site_prefix) (EL k bb.bb_instructions).inst_outputs /\
    (j.inst_opcode = INVOKE <=> (EL k bb.bb_instructions).inst_opcode = INVOKE) /\
    (decode_window_opcode (EL k bb.bb_instructions).inst_opcode ==>
     j.inst_opcode = (EL k bb.bb_instructions).inst_opcode /\
     inl_operands_mapped (STRCAT site.site_prefix) (EL k bb.bb_instructions) j)` by
    (rpt strip_tac >>
     `get_instruction bb k = SOME (EL k bb.bb_instructions)` by
       (simp[get_instruction_def] >> metis_tac[LESS_LESS_EQ_TRANS]) >>
     `~MEM (EL m bb.bb_instructions).inst_opcode [RET; RETFMP]` by
       (qpat_assum `!k. f.if_state.vs_inst_idx <= k /\ k <= m ==> _` (qspec_then `m` mp_tac) >>
        impl_tac >- simp[] >> disch_then (mp_tac o MATCH_MP (SIMP_RULE (srw_ss()) [] inl_decode_window_regular)) >> simp[]) >>
     `(EL k bb.bb_instructions).inst_opcode <> RET /\
      (EL k bb.bb_instructions).inst_opcode <> RETFMP` by
       (Cases_on `k = m` >- fs[] >>
        `k < m /\ k < LENGTH bb.bb_instructions` by decide_tac >>
        `~is_terminator (EL k bb.bb_instructions).inst_opcode` by
          (strip_tac >>
           `k = PRE (LENGTH bb.bb_instructions)` by
             (qpat_assum `bb_well_formed bb`
               (MAP_EVERY assume_tac o CONJUNCTS o REWRITE_RULE [bb_well_formed_def]) >>
              metis_tac[]) >>
           decide_tac) >>
        conj_tac >> strip_tac >> fs[is_terminator_def]) >>
     qpat_assum `f.if_fn = site.site_callee`
       (RULE_ASSUM_TAC o PURE_REWRITE_RULE o single) >>
     drule_all inl_site_layout_clone_fields >>
     disch_then (qx_choosel_then [`tb`, `j`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
     qexistsl_tac [`tb`, `j`] >> fs[] >>
     disch_then (strip_assume_tac o MATCH_MP (SIMP_RULE (srw_ss()) [] inl_decode_window_regular)) >>
     `MEM site.site_callee (reachable_ctx C).ctx_functions` by
       fs[inl_site_layout_def, LET_THM] >>
     `MEM (EL k bb.bb_instructions) (fn_insts site.site_callee)` by
       metis_tac[fragFuelTheory.lookup_block_get_instruction_fn_insts] >>
     qpat_assum `_ ==> inline_inst_fields j = _` (drule_then assume_tac) >>
     simp[inl_operands_mapped_def] >>
     qpat_x_assum `inline_inst_fields j = _`
       (MAP_EVERY assume_tac o CONJUNCTS o
        SIMP_RULE (srw_ss()) [inline_inst_fields_def, clone_instruction_def]) >>
     asm_rewrite_tac[] >>
     irule inl_clone_unrenamed_label_operands >> rpt strip_tac >>
     mp_tac (Q.INST [`fn` |-> `site.site_callee`, `inst` |-> `EL k bb.bb_instructions`]
       (SPEC_ALL inline_source_value_label_at)) >>
     fs[MEM]) >>
  qpat_assum `!k. k <= m ==> _` (qspec_then `m` mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`tb`, `last`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`tb`, `0`] >>
  simp[INJ_DEF, stringTheory.STRCAT_11] >>
  rpt gen_tac >> strip_tac >>
  qpat_assum `!k. k <= m ==> _` (drule_then
    (qx_choosel_then [`tb'`, `j`] (MAP_EVERY assume_tac o CONJUNCTS))) >>
  `tb' = tb` by metis_tac[optionTheory.SOME_11] >>
  gvs[get_instruction_def, AllCaseEqs()] >>
  gen_tac >> disch_tac >>
  qpat_assum `!k. k <= m ==> k < LENGTH tb.bb_instructions /\ _`
    (drule_then (mp_tac o last o CONJUNCTS)) >> simp[]
QED

Theorem inl_site_decode_window_layout:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inl_site_frame_position site f fs a /\ wf_function f.if_fn /\
  lookup_block f.if_state.vs_current_bb f.if_fn.fn_blocks = SOME bb /\
  f.if_state.vs_inst_idx <= m /\ m < LENGTH bb.bb_instructions /\
  (!k. f.if_state.vs_inst_idx <= k /\ k <= m ==>
      decode_window_opcode (EL k bb.bb_instructions).inst_opcode) ==>
  ?tb cut. lookup_block a.ia_state.vs_current_bb a.ia_fn.fn_blocks = SOME tb /\
    INJ f.if_var UNIV UNIV /\
    cut <= f.if_state.vs_inst_idx /\ a.ia_state.vs_inst_idx = f.if_state.vs_inst_idx - cut /\
    (cut = 0 \/ (EL (PRE cut) bb.bb_instructions).inst_opcode = INVOKE) /\
    !k. cut <= k /\ k <= m ==>
      k - cut < LENGTH tb.bb_instructions /\
      (EL (k - cut) tb.bb_instructions).inst_outputs = MAP f.if_var (EL k bb.bb_instructions).inst_outputs /\
      ((EL (k - cut) tb.bb_instructions).inst_opcode = INVOKE <=>
       (EL k bb.bb_instructions).inst_opcode = INVOKE) /\
      (decode_window_opcode (EL k bb.bb_instructions).inst_opcode ==>
        (EL (k - cut) tb.bb_instructions).inst_opcode = (EL k bb.bb_instructions).inst_opcode /\
        inl_operands_mapped f.if_var (EL k bb.bb_instructions) (EL (k - cut) tb.bb_instructions))
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_site_decode_window_layout_at))
QED

Theorem inl_revert_forward_ops:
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
    >- (`site.site_index < f.if_state.vs_inst_idx + k` by decide_tac >> fs[] >> decide_tac) >>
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

Theorem inl_site_value_window_at:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inl_site_frame_position site f fs a /\ wf_function f.if_fn /\
  lookup_block f.if_state.vs_current_bb f.if_fn.fn_blocks = SOME bb /\
  (!k. k < SUC sz ==> ?inst.
     get_instruction bb (f.if_state.vs_inst_idx + k) = SOME inst /\
     ~MEM inst.inst_opcode [JMP; JNZ; PHI; INVOKE; RET; RETFMP] /\
     ~is_param_opcode inst.inst_opcode) ==>
  ?tb. lookup_block a.ia_state.vs_current_bb a.ia_fn.fn_blocks = SOME tb /\
    !k. k < SUC sz ==> ?i j.
      get_instruction bb (f.if_state.vs_inst_idx + k) = SOME i /\
      get_instruction tb (a.ia_state.vs_inst_idx + k) = SOME j /\
      j.inst_opcode = i.inst_opcode /\ inl_operands_mapped f.if_var i j /\
      j.inst_outputs = MAP f.if_var i.inst_outputs
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `ALL_DISTINCT (fn_labels a.ia_fn)` by
    metis_tac[inl_site_position_wf, wf_function_def] >>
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
     mp_tac (Q.INST [`f` |-> `f'`, `a` |-> `a'`] (SPEC_ALL inl_site_layout_value_inst_at)) >>
     impl_tac >- simp[Abbr`f'`] >>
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

Theorem inl_site_value_window:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inl_site_frame_position site f fs a /\ wf_function f.if_fn /\
  lookup_block f.if_state.vs_current_bb f.if_fn.fn_blocks = SOME bb /\
  (!k. k < SUC sz ==> ?inst.
     get_instruction bb (f.if_state.vs_inst_idx + k) = SOME inst /\
     ~MEM inst.inst_opcode [JMP; JNZ; PHI; INVOKE; RET; RETFMP] /\
     ~is_param_opcode inst.inst_opcode) ==>
  ?tb. lookup_block a.ia_state.vs_current_bb a.ia_fn.fn_blocks = SOME tb /\
    !k. k < SUC sz ==> ?i j.
      get_instruction bb (f.if_state.vs_inst_idx + k) = SOME i /\
      get_instruction tb (a.ia_state.vs_inst_idx + k) = SOME j /\
      j.inst_opcode = i.inst_opcode /\ inl_operands_mapped f.if_var i j /\
      j.inst_outputs = MAP f.if_var i.inst_outputs
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_site_value_window_at))
QED

Theorem inl_site_forward_window_at:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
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
  strip_tac >> irule inl_site_value_window_at >> simp[] >>
  reverse conj_tac >- (qexistsl_tac [`C`, `C'`, `fs`, `id`, `ist`, `ist'`, `shape`, `site`] >> simp[]) >>
  drule inl_revert_forward_ops >> strip_tac >>
  rpt strip_tac >>
  `f.if_state.vs_inst_idx <= f.if_state.vs_inst_idx + k /\
   f.if_state.vs_inst_idx + k <= f.if_state.vs_inst_idx + sz` by decide_tac >>
  first_x_assum drule_all >> strip_tac >> qexists_tac `inst` >> fs[is_param_opcode_def]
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
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_site_forward_window_at))
QED

Theorem inl_scalar_operand_value:
  inl_R lo D tn sites dyn clone_ids (f::fs) t /\
  f.if_prov = G /\ f.if_occ = H /\ f.if_tvar = tn.t_var /\
  op_prov G op = NONE /\ op_prov H op = NONE /\ op_taint tn op = {} /\
  (!v. op = Var v ==> ~retpc_var f.if_fn v) /\
  eval_operand op f.if_state = SOME x ==>
  eval_operand (inl_map_operand f.if_var op) t = SOME x
Proof
  strip_tac >> drule_all inl_eval_mapped_operand >>
  simp[inl_value_agree_def] >>
  metis_tac[frameRelocationGuardedValuesTheory.word_agree_except_empty]
QED

Theorem inl_first_cut_projected_operands:
  inl_frame_projection discarded f s G H tv /\
  (!v. v IN discarded ==> ~MEM (Var v) i.inst_operands) ==>
  !op. MEM op i.inst_operands ==>
    eval_operand op f.if_state = eval_operand op s /\
    op_prov f.if_prov op = op_prov G op /\
    op_prov f.if_occ op = op_prov H op /\
    op_taint (entry_taint with t_var := f.if_tvar) op =
      op_taint (entry_taint with t_var := tv) op
Proof
  strip_tac >> Cases >> fs[inl_frame_projection_def, eval_operand_def,
    op_prov_def, op_taint_def, FLOOKUP_DRESTRICT] >>
  rpt strip_tac >> rename1 `MEM (Var v) i.inst_operands` >>
  `v NOTIN discarded` by metis_tac[] >>
  simp[inl_decode_mask_tvar_unmasked]
QED

Triviality inl_forward_size_value:
  occ_frame_reachable vs C stk PG G tn fn inst s n owner U B HP H /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  taint_ok fn tn inst s /\ active_inst fn inst s /\ opaque_use_ok fn /\
  inst.inst_opcode = RETURNDATACOPY /\ inst.inst_operands = [p; Lit 0w; szop] /\
  inl_R lo D tn sites dyn clone_ids (f::fs) t /\
  f.if_fn = fn /\ inl_frame_projection omitted f s G H tn.t_var /\
  (!v. v IN omitted ==> ~MEM (Var v) inst.inst_operands) /\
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
    (irule (INST_TYPE [alpha |-> ``:ir_function``] taint_ok_operand_exclusion) >>
     qexistsl [`fn`, `inst`, `s`] >> simp[]) >>
  `!v. szop = Var v ==> ~retpc_var fn v` by
    (gen_tac >> disch_tac >> irule ld_active_operand_non_retpc >>
     simp[] >> qexistsl_tac [`inst`, `s`] >> simp[retpc_use_ok_def] >> metis_tac[]) >>
  `op_prov f.if_prov szop = NONE /\ op_prov f.if_occ szop = NONE /\
   op_taint (tn with t_var := f.if_tvar) szop = {} /\ eval_operand szop f.if_state = SOME x` by
    (mp_tac (Q.INST [`tv` |-> `tn.t_var`, `discarded` |-> `omitted`, `i` |-> `inst`]
       (SPEC_ALL inl_first_cut_projected_operands)) >> simp[] >>
     disch_then (qspec_then `szop` mp_tac) >> Cases_on `szop` >> fs[op_taint_def]) >>
  mp_tac (Q.INST [`op` |-> `szop`, `tn` |-> `tn with t_var := f.if_tvar`,
    `G` |-> `f.if_prov`, `H` |-> `f.if_occ`] (SPEC_ALL inl_scalar_operand_value)) >>
  impl_tac >- simp[inl_R_var_taint] >>
  simp[]
QED

Theorem inl_site_projected_forward_result_at:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inl_site_boundary_projected discarded vs C C' lo D site (JointConfig stk PG G tn fn inst s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  (!v. v IN discarded owner ==> ~MEM (Var v) inst.inst_operands) /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  taint_ok fn tn inst s /\ wf_function fn /\ opaque_use_ok fn /\ active_inst fn inst s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  revert_forward_pair bb s.vs_inst_idx (s.vs_inst_idx + sz) /\
  rfp_cut_safe_at fn s /\
  exec_block fuel C bb s = r /\
  ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) ==>
  inl_target_result D C' vs r
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qhdtm_x_assum `inl_site_boundary_projected`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  `revert_forward_pair (bb with bb_instructions := DROP s.vs_inst_idx bb.bb_instructions)
     0 sz` by
    (qpat_assum `rfp_cut_safe_at fn s`
       (qspecl_then [`bb`, `s.vs_inst_idx`, `s.vs_inst_idx + sz`] mp_tac o
        PURE_REWRITE_RULE [rfp_cut_safe_at_def]) >>
     simp[]) >>
  `wf_function f.if_fn` by simp[] >>
  drule_all inl_site_position_wf >> strip_tac >>
  `ALL_DISTINCT (fn_labels a.ia_fn)` by fs[wf_function_def] >>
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
    (mp_tac (SPEC_ALL inl_site_forward_window_at) >> impl_tac >- fs[] >> fs[]) >>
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
         `omitted` |-> `discarded owner`,
         `clone_ids` |-> `inl_site_clone_ids site`] (SPEC_ALL inl_forward_size_value)) >>
     simp[]) >>
  qabbrev_tac `ren = f.if_var` >>
  mp_tac (Q.INST [`f` |-> `ren`, `t` |-> `a.ia_state`,
       `j` |-> `sz`, `tfuel` |-> `0`] (SPEC_ALL inl_revert_forward_block)) >>
  impl_tac >- simp[] >> strip_tac >>
  irule inl_target_result_finish >>
  qexistsl_tac [`a`, `Abort tag t'`] >> simp[] >>
  irule inl_active_result_exit >>
  simp[finite_block_iff] >> metis_tac[]
QED

Theorem inl_site_projected_forward_result:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inl_site_boundary_projected discarded vs C C' lo D site (JointConfig stk PG G tn fn inst s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  (!v. v IN discarded owner ==> ~MEM (Var v) inst.inst_operands) /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  taint_ok fn tn inst s /\ wf_function fn /\ opaque_use_ok fn /\ active_inst fn inst s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  revert_forward_pair bb s.vs_inst_idx (s.vs_inst_idx + sz) /\
  rfp_cut_safe_at fn s /\
  exec_block fuel C bb s = r /\
  ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) ==>
  inl_target_result D C' vs r
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_site_projected_forward_result_at))
QED

Theorem inl_site_forward_result:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn inst s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  taint_ok fn tn inst s /\ wf_function fn /\ opaque_use_ok fn /\ active_inst fn inst s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  revert_forward_pair bb s.vs_inst_idx (s.vs_inst_idx + sz) /\ rfp_cut_safe_at fn s /\
  exec_block fuel C bb s = r /\
  ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) ==>
  inl_target_result D C' vs r
Proof
  strip_tac >>
  mp_tac (Q.INST [`discarded` |-> `\serial. {}`] (SPEC_ALL inl_site_projected_forward_result)) >>
  simp[inl_fit_empty_boundary] >> metis_tac[]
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
