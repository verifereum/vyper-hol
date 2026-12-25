(* Block identity and edge information for the Mem2Var ADD witness.
   Only caller labels must remain unique; the continuation label may
   also occur on a cloned block. *)
Theory o2M2vInlineWitnessLayoutScratch
Ancestors
  functionInlinerSiteShape functionInlinerSiteLayout functionInlinerWf
  functionInlinerDefs simplifyCfgDefs cfgTransform venomWf venomInst
  list rich_list string

Theorem witness_return_succs[local]:
  SUC idx < LENGTH cb.bb_instructions ==>
  bb_succs <|bb_label := r; bb_instructions := DROP (SUC idx) cb.bb_instructions|> =
  bb_succs cb
Proof
  strip_tac >>
  qabbrev_tac `xs = DROP (SUC idx) cb.bb_instructions` >>
  `xs <> []` by simp[Abbr `xs`, DROP_EQ_NIL] >>
  `LAST xs = LAST cb.bb_instructions` by simp[Abbr `xs`, last_drop] >>
  Cases_on `xs` >> Cases_on `cb.bb_instructions` >> gvs[bb_succs_def] >>
  fs[Abbr `xs`]
QED

Theorem witness_site_setup[local]:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,idx) /\
  wf_function caller /\
  EVERY (\l. !s. l <> STRCAT p s) (fn_labels caller) /\
  p = inline_prefix ist.is_inline_count /\
  r = return_block_label p ist.is_label_counter /\
  cb = EL b caller.fn_blocks /\
  rb = <|bb_label := r; bb_instructions := DROP (SUC idx) cb.bb_instructions|> /\
  raw = SND (inline_call_site p r ist.is_next_inst_id caller callee b idx) ==>
  b < LENGTH caller.fn_blocks /\ MEM cb caller.fn_blocks /\
  oEL b caller.fn_blocks = SOME cb /\
  SUC idx < LENGTH cb.bb_instructions /\
  (EL idx cb.bb_instructions).inst_opcode = INVOKE /\
  ~MEM r (fn_labels caller) /\
  (!l. ~MEM (STRCAT p l) (fn_labels caller)) /\
  bb_succs rb = bb_succs cb /\
  (!d. MEM d (bb_succs rb) ==> MEM d (fn_labels caller)) /\
  out = fix_inline_phis cb.bb_label r rb raw
Proof
  strip_tac >> drule find_invoke_site_indices >> simp[] >> strip_tac >>
  `MEM cb caller.fn_blocks /\ oEL b caller.fn_blocks = SOME cb` by simp[EL_MEM,oEL_THM] >>
  `bb_well_formed cb` by metis_tac[wf_function_def] >>
  `SUC idx < LENGTH cb.bb_instructions` by
    metis_tac[invoke_before_terminator, arithmeticTheory.ADD1] >>
  `!l. ~MEM (STRCAT p l) (fn_labels caller)` by (fs[EVERY_MEM] >> metis_tac[]) >>
  `~MEM r (fn_labels caller)` by
    metis_tac[return_block_label_def] >>
  `bb_succs rb = bb_succs cb` by metis_tac[witness_return_succs] >>
  `!d. MEM d (bb_succs rb) ==> MEM d (fn_labels caller)` by
    metis_tac[wf_function_def, fn_succs_closed_def] >>
  `lookup_block r raw.fn_blocks = SOME rb` by
    metis_tac[inline_call_site_lookup_return] >>
  gvs[inline_one_site_def,pairTheory.UNCURRY]
QED

Theorem witness_renumber_block_origin[local]:
  MEM tb (SND (renumber_inline_blocks n bbs)) ==>
  ?bb. MEM bb bbs /\ bb.bb_label = tb.bb_label /\ bb_succs bb = bb_succs tb
Proof
  strip_tac >>
  `(!i k. inline_inst_fields (i with inst_id := k) = inline_inst_fields i)` by
    simp[inline_inst_fields_def] >>
  drule renumber_inline_blocks_projection >>
  disch_then (qspecl_then [`bbs`,`n`] assume_tac) >>
  `MEM (tb.bb_label, MAP inline_inst_fields tb.bb_instructions)
       (MAP (\bb. (bb.bb_label, MAP inline_inst_fields bb.bb_instructions)) bbs)` by
    (qpat_x_assum `MAP _ _ = MAP _ _` (SUBST1_TAC o SYM) >>
     simp[MEM_MAP] >> metis_tac[]) >>
  pop_assum mp_tac >> simp[MEM_MAP] >> metis_tac[inline_cfg_succs_fields]
QED

Theorem witness_clone_blocks[local]:
  wf_function callee /\
  MEM tb (SND (renumber_inline_blocks n
    (FST (rewrite_inline_blocks ops outs r (clone_function p callee).fn_blocks q)))) ==>
  (?l. MEM l (fn_labels callee) /\ tb.bb_label = STRCAT p l) /\
  (!d. MEM d (bb_succs tb) ==> d = r \/ ?l. MEM l (fn_labels callee) /\ d = STRCAT p l)
Proof
  strip_tac >> drule witness_renumber_block_origin >> strip_tac >>
  Cases_on `rewrite_inline_blocks ops outs r (clone_function p callee).fn_blocks q` >>
  drule_all clone_rewrite_blocks_structure >> strip_tac >> fs[] >>
  conj_tac
  >- (`MEM tb.bb_label (MAP (\bb. bb.bb_label) q')` by
        (simp[MEM_MAP] >> metis_tac[]) >>
      qpat_x_assum `MAP _ _ = MAP _ _`
        (fn th => pop_assum mp_tac >> pure_rewrite_tac[th]) >>
      simp[MEM_MAP] >> metis_tac[]) >>
  metis_tac[]
QED

Theorem witness_raw_layout[local]:
  oEL b caller.fn_blocks = SOME cb /\ wf_function callee /\
  (!l. ~MEM (STRCAT p l) (fn_labels caller)) /\
  rb = <|bb_label := r; bb_instructions := DROP (SUC idx) cb.bb_instructions|> /\
  raw = SND (inline_call_site p r n caller callee b idx) ==>
  ?tb jmp clones.
    raw.fn_blocks = LUPDATE tb b caller.fn_blocks ++ rb::clones /\
    tb.bb_label = cb.bb_label /\
    tb.bb_instructions = TAKE idx cb.bb_instructions ++ [jmp] /\
    jmp.inst_opcode = JMP /\
    bb_succs tb = [STRCAT p (HD callee.fn_blocks).bb_label] /\
    (!cl. MEM cl clones ==>
      ~MEM cl.bb_label (fn_labels caller) /\
      !d. MEM d (bb_succs cl) ==> d = r \/ ~MEM d (fn_labels caller))
Proof
  strip_tac >> drule inline_call_site_blocks >>
  disch_then (qspecl_then [`r`,`p`,`n`,`idx`,`callee`] mp_tac) >>
  simp[] >> strip_tac >>
  qmatch_asmsub_abbrev_tac `LUPDATE tb b caller.fn_blocks` >>
  qabbrev_tac `clones = SND (renumber_inline_blocks (SUC n)
    (FST (rewrite_inline_blocks (rotate_invoke_ops (EL idx cb.bb_instructions).inst_operands)
      (EL idx cb.bb_instructions).inst_outputs r (clone_function p callee).fn_blocks 0)))` >>
  qexistsl [`tb`,
    `<|inst_id := n; inst_opcode := JMP;
       inst_operands := [Label (case (clone_function p callee).fn_blocks of
         [] => "" | eb::_ => eb.bb_label)]; inst_outputs := [];
       inst_error_msg := NONE; inst_alloc_pin := NONE|>`, `clones`] >>
  conj_tac >- fs[Abbr `clones`] >>
  simp[Abbr `tb`] >>
  conj_tac
  >- (irule inline_cfg_call_jump >> metis_tac[wf_function_def,fn_has_entry_def]) >>
  rpt strip_tac >> rfs[Abbr `clones`] >>
  drule_all witness_clone_blocks >> metis_tac[]
QED

Theorem witness_labels_injective[local]:
  !bbs x y.
    ALL_DISTINCT (MAP (\bb. bb.bb_label) bbs) /\
    MEM x bbs /\ MEM y bbs /\ x.bb_label = y.bb_label ==> x = y
Proof
  Induct >> simp[] >> rpt strip_tac >> gvs[] >> metis_tac[MEM_MAP]
QED

Theorem witness_updated_labels[local]:
  oEL b xs = SOME cb /\ tb.bb_label = cb.bb_label ==>
  MAP (\bb. bb.bb_label) (LUPDATE tb b xs) = MAP (\bb. bb.bb_label) xs
Proof
  simp[oEL_THM, AllCaseEqs()] >> strip_tac >>
  simp[LUPDATE_MAP] >>
  `cb.bb_label = EL b (MAP (\bb. bb.bb_label) xs)` by simp[EL_MAP] >>
  pop_assum SUBST1_TAC >> irule LUPDATE_SAME >> simp[]
QED

Theorem witness_updated_member[local]:
  oEL b xs = SOME cb /\ MEM bb xs ==>
  MEM (if bb = cb then tb else bb) (LUPDATE tb b xs)
Proof
  simp[oEL_THM, AllCaseEqs(),MEM_LUPDATE] >> strip_tac >>
  Cases_on `bb = cb` >> simp[] >>
  qpat_x_assum `MEM bb xs` mp_tac >> simp[MEM_EL] >>
  metis_tac[]
QED

Theorem witness_fixed_member[local]:
  (MEM ob (fix_inline_phis cut r rb raw).fn_blocks /\ ob.bb_label = l <=>
   ?bb. MEM bb raw.fn_blocks /\ bb.bb_label = l /\
     ob = if MEM l (bb_succs rb) then
        bb with bb_instructions := MAP
          (\i. if i.inst_opcode <> PHI then i else subst_label_inst cut r i)
          bb.bb_instructions
      else bb)
Proof
  simp[fix_inline_phis_def, MEM_MAP] >>
  eq_tac
  >- (rpt strip_tac >> rename1 `MEM bb raw.fn_blocks` >> qexists_tac `bb` >>
      Cases_on `MEM bb.bb_label (bb_succs rb)` >> gvs[]) >>
  rpt strip_tac >> rename1 `MEM bb raw.fn_blocks` >> gvs[]
  >- (qexists_tac `bb` >> simp[]) >>
  Cases_on `MEM bb.bb_label (bb_succs rb)` >> simp[]
QED

Theorem witness_splice_layout[local]:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,idx) /\
  wf_function caller /\ wf_function callee /\
  EVERY (\l. !s. l <> STRCAT p s) (fn_labels caller) /\
  p = inline_prefix ist.is_inline_count /\
  r = return_block_label p ist.is_label_counter /\ cb = EL b caller.fn_blocks ==>
  oEL b caller.fn_blocks = SOME cb /\ MEM cb caller.fn_blocks /\
  SUC idx < LENGTH cb.bb_instructions /\ (EL idx cb.bb_instructions).inst_opcode = INVOKE /\
  ~MEM r (fn_labels caller) /\ (!l. ~MEM (STRCAT p l) (fn_labels caller)) /\
  ?rb raw tb jmp clones.
    rb.bb_label = r /\ rb.bb_instructions = DROP (SUC idx) cb.bb_instructions /\
    (!d. MEM d (bb_succs rb) ==> MEM d (fn_labels caller)) /\
    out = fix_inline_phis cb.bb_label r rb raw /\
    raw.fn_blocks = LUPDATE tb b caller.fn_blocks ++ rb::clones /\
    ALL_DISTINCT (MAP (\bb. bb.bb_label) (LUPDATE tb b caller.fn_blocks)) /\
    tb.bb_label = cb.bb_label /\
    tb.bb_instructions = TAKE idx cb.bb_instructions ++ [jmp] /\ jmp.inst_opcode = JMP /\
    bb_succs tb = [STRCAT p (HD callee.fn_blocks).bb_label] /\
    (!cl. MEM cl clones ==>
      ~MEM cl.bb_label (fn_labels caller) /\
      !d. MEM d (bb_succs cl) ==> d = r \/ ~MEM d (fn_labels caller))
Proof
  strip_tac >>
  qabbrev_tac `rb = <|bb_label := r; bb_instructions := DROP (SUC idx) cb.bb_instructions|>` >>
  qabbrev_tac `raw = SND (inline_call_site p r ist.is_next_inst_id caller callee b idx)` >>
  qpat_x_assum `Abbrev (rb = _)` (assume_tac o REWRITE_RULE[markerTheory.Abbrev_def]) >>
  qpat_x_assum `Abbrev (raw = _)` (assume_tac o REWRITE_RULE[markerTheory.Abbrev_def]) >>
  drule_all witness_site_setup >> strip_tac >>
  drule_all witness_raw_layout >> strip_tac >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) (LUPDATE tb b caller.fn_blocks))` by
    (drule_all witness_updated_labels >> strip_tac >> simp[GSYM fn_labels_def] >>
     fs[wf_function_def]) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qexistsl [`rb`,`raw`,`tb`,`jmp`,`clones`] >> simp[] >> metis_tac[]
QED

Theorem witness_entry_label[local]:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  wf_function caller /\ fn_entry_label out = SOME e ==> MEM e (fn_labels caller)
Proof
  strip_tac >>
  `caller.fn_blocks <> []` by metis_tac[wf_function_def,fn_has_entry_def] >>
  drule_all inline_one_site_first_label >> strip_tac >>
  fs[fn_entry_label_def,entry_block_def,NULL_EQ] >>
  metis_tac[inline_cfg_head_label]
QED

Theorem m2v_inline_witness_edge_classes:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,idx) /\
  wf_function caller /\ wf_function callee /\
  EVERY (\l. !s. l <> STRCAT (inline_prefix ist.is_inline_count) s)
    (fn_labels caller) /\
  cut = (EL b caller.fn_blocks).bb_label /\
  r = return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter ==>
  (!e. fn_entry_label out = SOME e ==> MEM e (fn_labels caller)) /\
  MEM cut (fn_labels caller) /\ ~MEM r (fn_labels caller) /\
  !s d. fn_cfg_edge out s d ==>
    (MEM s (fn_labels caller) /\ s <> cut ==> MEM d (fn_labels caller)) /\
    (s = cut ==> ~MEM d (fn_labels caller)) /\
    (~MEM s (fn_labels caller) /\ MEM d (fn_labels caller) ==> s = r)
Proof
  strip_tac >>
  qabbrev_tac `cb = EL b caller.fn_blocks` >>
  qabbrev_tac `p = inline_prefix ist.is_inline_count` >>
  `cb = EL b caller.fn_blocks /\ p = inline_prefix ist.is_inline_count /\
   r = return_block_label p ist.is_label_counter` by simp[Abbr `cb`,Abbr `p`] >>
  drule_all witness_splice_layout >> strip_tac >>
  `cut = cb.bb_label /\ MEM cut (fn_labels caller)` by
    (simp[fn_labels_def,MEM_MAP,Abbr `cb`] >> metis_tac[]) >>
  conj_tac >- metis_tac[witness_entry_label] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  `fn_cfg_edge out = fn_cfg_edge raw` by
    metis_tac[inline_cfg_fix_phis_edges] >>
  pop_assum (pure_rewrite_tac o single) >>
  pure_rewrite_tac[fn_cfg_edge_def] >> rpt gen_tac >> strip_tac >>
  rename1 `MEM sb raw.fn_blocks` >>
  Cases_on `MEM sb (LUPDATE tb b caller.fn_blocks)`
  >- (Cases_on `sb = tb` >- metis_tac[MEM] >>
      `MEM sb caller.fn_blocks` by metis_tac[MEM_LUPDATE_E] >>
      `MEM tb (LUPDATE tb b caller.fn_blocks)` by
        (qpat_x_assum `oEL b _ = _` mp_tac >>
         SIMP_TAC (srw_ss()) [MEM_LUPDATE,oEL_THM,AllCaseEqs()]) >>
      `sb.bb_label <> cut` by metis_tac[witness_labels_injective] >>
      `MEM sb.bb_label (fn_labels caller)` by (simp[fn_labels_def,MEM_MAP] >> metis_tac[]) >>
      `MEM d (fn_labels caller)` by metis_tac[wf_function_def,fn_succs_closed_def] >>
      metis_tac[]) >>
  `sb = rb \/ MEM sb clones` by metis_tac[MEM_APPEND,MEM]
  >- metis_tac[] >>
  `~MEM sb.bb_label (fn_labels caller) /\
    (d = r \/ ~MEM d (fn_labels caller))` by metis_tac[] >>
  metis_tac[]
QED

Theorem witness_raw_old_label[local]:
  raw.fn_blocks = LUPDATE tb b caller.fn_blocks ++ rb::clones /\
  ALL_DISTINCT (MAP (\bb. bb.bb_label) (LUPDATE tb b caller.fn_blocks)) /\
  oEL b caller.fn_blocks = SOME cb /\ tb.bb_label = cb.bb_label /\
  ~MEM rb.bb_label (fn_labels caller) /\
  (!cl. MEM cl clones ==> ~MEM cl.bb_label (fn_labels caller)) /\
  MEM bb caller.fn_blocks /\ basebb = (if bb = cb then tb else bb) ==>
  MEM basebb raw.fn_blocks /\ basebb.bb_label = bb.bb_label /\
  !other. MEM other raw.fn_blocks /\ other.bb_label = bb.bb_label ==> other = basebb
Proof
  strip_tac >>
  `MEM bb.bb_label (fn_labels caller)` by (simp[fn_labels_def,MEM_MAP] >> metis_tac[]) >>
  `MEM basebb (LUPDATE tb b caller.fn_blocks)` by metis_tac[witness_updated_member] >>
  `basebb.bb_label = bb.bb_label` by (Cases_on `bb = cb` >> fs[]) >>
  conj_tac >- metis_tac[MEM_APPEND] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rpt strip_tac >>
  `MEM other (LUPDATE tb b caller.fn_blocks)` by metis_tac[MEM_APPEND,MEM] >>
  metis_tac[witness_labels_injective]
QED

Theorem witness_fix_old_label[local]:
  MEM basebb raw.fn_blocks /\
  (!other. MEM other raw.fn_blocks /\ other.bb_label = basebb.bb_label ==> other = basebb) ==>
  ?ob. (MEM ob (fix_inline_phis cut r rb raw).fn_blocks /\ ob.bb_label = basebb.bb_label) /\
       (!other. MEM other (fix_inline_phis cut r rb raw).fn_blocks /\
                other.bb_label = basebb.bb_label ==> other = ob) /\
       (ob.bb_instructions = basebb.bb_instructions \/
        ob.bb_instructions = MAP
          (\i. if i.inst_opcode <> PHI then i else subst_label_inst cut r i)
          basebb.bb_instructions)
Proof
  strip_tac >>
  qexists_tac `if MEM basebb.bb_label (bb_succs rb) then
     basebb with bb_instructions := MAP
       (\i. if i.inst_opcode <> PHI then i else subst_label_inst cut r i)
       basebb.bb_instructions else basebb` >>
  conj_tac >- (pure_rewrite_tac[witness_fixed_member] >> metis_tac[]) >>
  conj_tac >- (pure_rewrite_tac[witness_fixed_member] >> metis_tac[]) >>
  Cases_on `MEM basebb.bb_label (bb_succs rb)` >> simp[]
QED

Theorem witness_base_instructions[local]:
  (bb.bb_label = cb.bb_label ==> bb = cb) /\
  basebb = (if bb = cb then tb else bb) /\
  tb.bb_instructions = TAKE idx cb.bb_instructions ++ [jmp] ==>
  basebb.bb_instructions = if bb.bb_label = cb.bb_label
    then TAKE idx cb.bb_instructions ++ [jmp] else bb.bb_instructions
Proof
  strip_tac >> Cases_on `bb = cb` >> fs[]
QED

Theorem m2v_inline_witness_block_lists:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,idx) /\
  wf_function caller /\ wf_function callee /\
  EVERY (\l. !s. l <> STRCAT (inline_prefix ist.is_inline_count) s)
    (fn_labels caller) /\
  cb = EL b caller.fn_blocks /\
  r = return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter ==>
  idx < LENGTH cb.bb_instructions /\ (EL idx cb.bb_instructions).inst_opcode = INVOKE /\
  (?rb. MEM rb out.fn_blocks /\ rb.bb_label = r /\
        rb.bb_instructions = DROP (SUC idx) cb.bb_instructions) /\
  ?jmp. jmp.inst_opcode = JMP /\
    !bb. MEM bb caller.fn_blocks ==>
      ?ob. MEM ob out.fn_blocks /\ ob.bb_label = bb.bb_label /\
        (!other. MEM other out.fn_blocks /\ other.bb_label = bb.bb_label ==> other = ob) /\
        let xs = if bb.bb_label = cb.bb_label then TAKE idx cb.bb_instructions ++ [jmp]
                 else bb.bb_instructions in
        ob.bb_instructions = xs \/ ob.bb_instructions = MAP
          (\i. if i.inst_opcode <> PHI then i else subst_label_inst cb.bb_label r i) xs
Proof
  strip_tac >> qabbrev_tac `p = inline_prefix ist.is_inline_count` >>
  `p = inline_prefix ist.is_inline_count /\ r = return_block_label p ist.is_label_counter` by
    simp[Abbr `p`] >>
  drule_all witness_splice_layout >> strip_tac >>
  conj_tac >- decide_tac >> conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac
  >- (qexists_tac `rb` >> reverse conj_tac >- metis_tac[] >>
      `MEM rb raw.fn_blocks` by metis_tac[MEM_APPEND,MEM] >>
      `~MEM r (bb_succs rb)` by metis_tac[] >>
      `MEM rb (fix_inline_phis cb.bb_label r rb raw).fn_blocks /\ rb.bb_label = r` suffices_by
        metis_tac[] >>
      pure_rewrite_tac[witness_fixed_member] >> metis_tac[]) >>
  qexists_tac `jmp` >> conj_tac >- first_assum ACCEPT_TAC >>
  rpt strip_tac >> qabbrev_tac `basebb = if bb = cb then tb else bb` >>
  `MEM basebb raw.fn_blocks /\ basebb.bb_label = bb.bb_label /\
   (!other. MEM other raw.fn_blocks /\ other.bb_label = bb.bb_label ==> other = basebb)` by
    (irule witness_raw_old_label >> qexistsl [`b`,`caller`,`cb`,`clones`,`rb`,`tb`] >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     metis_tac[markerTheory.Abbrev_def]) >>
  `basebb.bb_instructions = if bb.bb_label = cb.bb_label
    then TAKE idx cb.bb_instructions ++ [jmp] else bb.bb_instructions` by
    (`bb.bb_label = cb.bb_label ==> bb = cb` by
       metis_tac[witness_labels_injective, wf_function_def, fn_labels_def] >>
     metis_tac[witness_base_instructions,markerTheory.Abbrev_def]) >>
  `!other. MEM other raw.fn_blocks /\ other.bb_label = basebb.bb_label ==> other = basebb` by
    metis_tac[] >>
  drule_all witness_fix_old_label >>
  disch_then (qspecl_then [`rb`,`r`,`cb.bb_label`] strip_assume_tac) >>
  pure_rewrite_tac[LET_THM] >> metis_tac[]
QED
