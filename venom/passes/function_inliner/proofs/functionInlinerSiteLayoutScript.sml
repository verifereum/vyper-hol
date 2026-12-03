(* Located one-site layout, with raw assembly and final semantic projections. *)
Theory functionInlinerSiteLayout
Ancestors
  functionInlinerDefs functionInlinerWf
  cfgTransformProps cfgTransform cfgNormSim passSimulationProps
  venomInst venomExecProofs venomWfProps list rich_list indexedLists arithmetic pred_set

Theorem rewrite_inline_blocks_map:
  !bbs args outs r k.
    FST (rewrite_inline_blocks args outs r bbs k) =
    MAP (\bb. FST (rewrite_inline_block args outs r bb k)) bbs
Proof
  Induct >> simp[rewrite_inline_blocks_def] >> rpt gen_tac >>
  rpt (pairarg_tac >> gvs[]) >>
  first_x_assum (qspecl_then [`args`, `outs`, `r`, `k`] mp_tac) >>
  simp[]
QED

Theorem rewrite_inline_block_label[simp]:
  (FST (rewrite_inline_block args outs r bb k)).bb_label = bb.bb_label
Proof
  simp[rewrite_inline_block_def] >> pairarg_tac >> simp[]
QED

Theorem rewrite_inline_blocks_lookup:
  !bbs args outs r k l.
    lookup_block l (FST (rewrite_inline_blocks args outs r bbs k)) =
    OPTION_MAP (\bb. FST (rewrite_inline_block args outs r bb k))
      (lookup_block l bbs)
Proof
  simp[rewrite_inline_blocks_map] >> Induct >>
  simp[lookup_block_def, FIND_thm] >> rpt gen_tac >>
  Cases_on `h.bb_label = l` >> gvs[lookup_block_def]
QED

Theorem inline_clone_lookup:
  !bbs p labels l.
    lookup_block (STRCAT p l) (MAP (clone_basic_block p labels) bbs) =
    OPTION_MAP (clone_basic_block p labels) (lookup_block l bbs)
Proof
  Induct >> simp[lookup_block_def, FIND_thm, clone_basic_block_def] >>
  rpt gen_tac >> Cases_on `h.bb_label = l` >>
  gvs[lookup_block_def, clone_basic_block_def]
QED

Theorem renumber_insts_projection[local]:
  !insts n acc n' res f.
    (!i k. f (i with inst_id := k) = f i) /\
    FOLDL (\(id,acc) i. (id + 1n, acc ++ [i with inst_id := id]))
      (n,acc) insts = (n',res) ==>
    MAP f res = MAP f (acc ++ insts)
Proof
  Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  first_x_assum drule_all >> simp[MAP_APPEND, APPEND_ASSOC]
QED

Theorem renumber_block_projection:
  !n bb f.
    (!i k. f (i with inst_id := k) = f i) ==>
    MAP f (SND (renumber_block_inst_ids n bb)).bb_instructions =
      MAP f bb.bb_instructions
Proof
  rpt gen_tac >> strip_tac >>
  simp[renumber_block_inst_ids_def] >> pairarg_tac >> simp[] >>
  drule_all renumber_insts_projection >> simp[]
QED

Theorem renumber_inline_blocks_projection:
  !bbs n f.
    (!i k. f (i with inst_id := k) = f i) ==>
    MAP (\bb. (bb.bb_label, MAP f bb.bb_instructions))
      (SND (renumber_inline_blocks n bbs)) =
    MAP (\bb. (bb.bb_label, MAP f bb.bb_instructions)) bbs
Proof
  Induct >> simp[renumber_inline_blocks_def, pairTheory.UNCURRY] >>
  rpt strip_tac >>
  simp[renumber_block_structure, renumber_block_projection]
QED

Theorem inline_renumber_lookup_projection:
  !bbs n l f.
    (!i k. f (i with inst_id := k) = f i) ==>
    OPTION_MAP (\bb. (bb.bb_label, MAP f bb.bb_instructions))
      (lookup_block l (SND (renumber_inline_blocks n bbs))) =
    OPTION_MAP (\bb. (bb.bb_label, MAP f bb.bb_instructions))
      (lookup_block l bbs)
Proof
  Induct >> simp[renumber_inline_blocks_def, pairTheory.UNCURRY] >>
  rpt strip_tac >>
  simp[lookup_block_def, FIND_thm, renumber_block_structure] >>
  Cases_on `h.bb_label = l` >> simp[renumber_block_projection, renumber_block_structure] >>
  rewrite_tac[GSYM lookup_block_def] >> simp[]
QED

Theorem inline_renumber_inst_projection:
  !bbs n f.
    (!i k. f (i with inst_id := k) = f i) ==>
    MAP f (fn_insts_blocks (SND (renumber_inline_blocks n bbs))) =
    MAP f (fn_insts_blocks bbs)
Proof
  rpt strip_tac >> drule renumber_inline_blocks_projection >>
  disch_then (qspecl_then [`bbs`, `n`]
    (mp_tac o Q.AP_TERM `\xs. FLAT (MAP SND xs)`)) >>
  simp[fn_insts_blocks_flat, MAP_FLAT, MAP_MAP_o, combinTheory.o_DEF]
QED

Definition inline_inst_fields_def:
  inline_inst_fields i = (i.inst_opcode, i.inst_operands, i.inst_outputs)
End

Theorem inline_call_site_blocks:
  oEL b caller.fn_blocks = SOME bb ==>
  (SND (inline_call_site p r n caller callee b i)).fn_blocks =
    LUPDATE (bb with bb_instructions := TAKE i bb.bb_instructions ++
      [<|inst_id := n; inst_opcode := JMP;
         inst_operands := [Label (case (clone_function p callee).fn_blocks of
           [] => "" | eb::_ => eb.bb_label)]; inst_outputs := []|>])
      b caller.fn_blocks ++
    [<|bb_label := r; bb_instructions := DROP (SUC i) bb.bb_instructions|>] ++
    SND (renumber_inline_blocks (SUC n)
      (FST (rewrite_inline_blocks
        (rotate_invoke_ops (EL i bb.bb_instructions).inst_operands)
        (EL i bb.bb_instructions).inst_outputs r
        (clone_function p callee).fn_blocks 0)))
Proof
  simp[inline_call_site_def, pairTheory.UNCURRY, ADD1]
QED

Theorem inline_call_site_index_call:
  oEL b caller.fn_blocks = SOME bb ==>
  oEL b (SND (inline_call_site p r n caller callee b i)).fn_blocks =
    SOME (bb with bb_instructions := TAKE i bb.bb_instructions ++
      [<|inst_id := n; inst_opcode := JMP;
         inst_operands := [Label (case (clone_function p callee).fn_blocks of
           [] => "" | eb::_ => eb.bb_label)]; inst_outputs := []|>])
Proof
  strip_tac >> drule inline_call_site_blocks >> strip_tac >>
  fs[oEL_THM] >> simp[oEL_THM, EL_APPEND1, EL_LUPDATE]
QED

Theorem inline_lookup_lupdate_same[local]:
  !bbs b bb next.
    oEL b bbs = SOME bb /\ next.bb_label = bb.bb_label ==>
    lookup_block bb.bb_label (LUPDATE next b bbs) =
      case lookup_block bb.bb_label (TAKE b bbs) of
        NONE => SOME next
      | SOME earlier => SOME earlier
Proof
  Induct >> Cases_on `b` >>
  simp[oEL_THM, lookup_block_def, FIND_thm, LUPDATE_def] >>
  rpt strip_tac >> gvs[GSYM lookup_block_def] >>
  Cases_on `h.bb_label = (EL n bbs).bb_label` >> simp[] >>
  first_x_assum (qspecl_then [`n`, `EL n bbs`, `next`] mp_tac) >> simp[oEL_THM]
QED

Theorem inline_call_site_lookup_call:
  oEL b caller.fn_blocks = SOME bb ==>
  lookup_block bb.bb_label (SND (inline_call_site p r n caller callee b i)).fn_blocks =
    case lookup_block bb.bb_label (TAKE b caller.fn_blocks) of
      NONE => SOME (bb with bb_instructions := TAKE i bb.bb_instructions ++
        [<|inst_id := n; inst_opcode := JMP;
           inst_operands := [Label (case (clone_function p callee).fn_blocks of
             [] => "" | eb::_ => eb.bb_label)]; inst_outputs := []|>])
    | SOME earlier => SOME earlier
Proof
  strip_tac >> drule inline_call_site_blocks >>
  disch_then (qspecl_then [`r`, `p`, `n`, `i`, `callee`] assume_tac) >>
  simp[lookup_block_APPEND] >>
  qmatch_goalsub_abbrev_tac `LUPDATE next b caller.fn_blocks` >>
  `next.bb_label = bb.bb_label` by simp[Abbr `next`] >>
  drule_all inline_lookup_lupdate_same >>
  Cases_on `lookup_block bb.bb_label (TAKE b caller.fn_blocks)` >> simp[]
QED

Theorem inline_lookup_lupdate_other[local]:
  !bbs b repl l.
    b < LENGTH bbs /\ l <> (EL b bbs).bb_label /\ l <> repl.bb_label ==>
    lookup_block l (LUPDATE repl b bbs) = lookup_block l bbs
Proof
  Induct >> Cases_on `b` >>
  simp[LUPDATE_def, lookup_block_def, FIND_thm] >>
  rewrite_tac[GSYM lookup_block_def] >>
  metis_tac[]
QED

Theorem inline_call_site_lookup_other:
  oEL b caller.fn_blocks = SOME bb /\
  l <> bb.bb_label /\ lookup_block l caller.fn_blocks = SOME old ==>
  lookup_block l (SND (inline_call_site p r n caller callee b i)).fn_blocks = SOME old
Proof
  strip_tac >> drule inline_call_site_blocks >> strip_tac >>
  fs[oEL_THM] >>
  simp[lookup_block_APPEND, inline_lookup_lupdate_other]
QED

Theorem inline_call_site_lookup_new[local]:
  oEL b caller.fn_blocks = SOME bb /\ ~MEM l (fn_labels caller) ==>
  lookup_block l (SND (inline_call_site p r n caller callee b i)).fn_blocks =
    if l = r then SOME <|bb_label := r;
      bb_instructions := DROP (SUC i) bb.bb_instructions|>
    else lookup_block l
      (SND (renumber_inline_blocks (SUC n)
        (FST (rewrite_inline_blocks
          (rotate_invoke_ops (EL i bb.bb_instructions).inst_operands)
          (EL i bb.bb_instructions).inst_outputs r
          (clone_function p callee).fn_blocks 0))))
Proof
  strip_tac >> drule inline_call_site_blocks >> strip_tac >>
  fs[oEL_THM] >>
  `l <> bb.bb_label` by
    (fs[fn_labels_def, MEM_MAP] >> metis_tac[EL_MEM]) >>
  `lookup_block l caller.fn_blocks = NONE` by
    (Cases_on `lookup_block l caller.fn_blocks` >> simp[] >>
     metis_tac[lookup_block_MEM, lookup_block_label, fn_labels_def, MEM_MAP]) >>
  simp[lookup_block_APPEND, inline_lookup_lupdate_other] >>
  Cases_on `l = r` >> simp[Once lookup_block_def, FIND_thm]
QED

Theorem inline_call_site_lookup_return:
  oEL b caller.fn_blocks = SOME bb /\
  ~MEM r (fn_labels caller) ==>
  lookup_block r (SND (inline_call_site p r n caller callee b i)).fn_blocks =
    SOME <|bb_label := r; bb_instructions := DROP (SUC i) bb.bb_instructions|>
Proof
  strip_tac >> drule_all inline_call_site_lookup_new >> simp[]
QED

Theorem inline_call_site_lookup_clone:
  oEL b caller.fn_blocks = SOME bb /\
  lookup_block cl callee.fn_blocks = SOME cb /\
  ~MEM (STRCAT p cl) (fn_labels caller) /\ STRCAT p cl <> r ==>
  ?tb. lookup_block (STRCAT p cl)
         (SND (inline_call_site p r n caller callee b i)).fn_blocks = SOME tb /\
    tb.bb_label = STRCAT p cl /\
    MAP inline_inst_fields tb.bb_instructions =
      MAP inline_inst_fields
        (FST (rewrite_inline_block
          (rotate_invoke_ops (EL i bb.bb_instructions).inst_operands)
          (EL i bb.bb_instructions).inst_outputs r
          (clone_basic_block p (fn_labels callee) cb) 0)).bb_instructions
Proof
  strip_tac >> drule_all inline_call_site_lookup_new >> simp[] >>
  disch_then (qspecl_then [`r`, `p`, `n`, `i`, `callee`] mp_tac) >>
  simp[] >> disch_then SUBST1_TAC >>
  qmatch_goalsub_abbrev_tac `lookup_block _ (SND (renumber_inline_blocks _ raw))` >>
  `lookup_block (STRCAT p cl) raw =
    SOME (FST (rewrite_inline_block
          (rotate_invoke_ops (EL i bb.bb_instructions).inst_operands)
          (EL i bb.bb_instructions).inst_outputs r
          (clone_basic_block p (fn_labels callee) cb) 0))` by
    simp[Abbr `raw`, rewrite_inline_blocks_lookup, clone_function_def,
         inline_clone_lookup] >>
  qspecl_then [`raw`, `SUC n`, `STRCAT p cl`, `inline_inst_fields`] mp_tac
    inline_renumber_lookup_projection >>
  impl_tac >- simp[inline_inst_fields_def] >>
  Cases_on `lookup_block (STRCAT p cl) (SND (renumber_inline_blocks (SUC n) raw))` >>
  simp[clone_basic_block_def] >> metis_tac[lookup_block_label]
QED

Theorem inline_call_site_prefix_getter:
  oEL b caller.fn_blocks = SOME bb /\
  oEL b (SND (inline_call_site p r n caller callee b i)).fn_blocks = SOME tb /\
  i <= LENGTH bb.bb_instructions /\ k < i ==>
  k < LENGTH tb.bb_instructions /\
  EL k tb.bb_instructions = EL k bb.bb_instructions
Proof
  strip_tac >>
  mp_tac (Q.INST [`r` |-> `r`, `p` |-> `p`, `n` |-> `n`,
    `i` |-> `i`, `callee` |-> `callee`] inline_call_site_index_call) >>
  simp[] >> strip_tac >> gvs[] >> simp[EL_APPEND1, EL_TAKE]
QED

Theorem inline_call_site_return_getter:
  oEL b caller.fn_blocks = SOME bb /\
  ~MEM r (fn_labels caller) /\
  lookup_block r (SND (inline_call_site p r n caller callee b i)).fn_blocks = SOME rb /\
  k < LENGTH bb.bb_instructions - SUC i ==>
  k < LENGTH rb.bb_instructions /\
  EL k rb.bb_instructions = EL (SUC i+k) bb.bb_instructions
Proof
  strip_tac >> drule_all inline_call_site_lookup_return >>
  disch_then (qspecl_then [`p`, `n`, `i`, `callee`] mp_tac) >>
  strip_tac >> gvs[] >> simp[EL_DROP]
QED

Theorem rewrite_inline_insts_append:
  !pre args outs r rest k.
  rewrite_inline_insts args outs r (pre ++ rest) k =
    (FST (rewrite_inline_insts args outs r pre k) ++
     FST (rewrite_inline_insts args outs r rest
       (SND (rewrite_inline_insts args outs r pre k))),
     SND (rewrite_inline_insts args outs r rest
       (SND (rewrite_inline_insts args outs r pre k))))
Proof
  Induct >> simp[rewrite_inline_insts_def, pairTheory.UNCURRY] >>
  rpt gen_tac >> simp[APPEND_ASSOC]
QED

Theorem rewrite_inline_insts_focus:
  rewrite_inline_insts args outs r (pre ++ inst::post) k =
    (FST (rewrite_inline_insts args outs r pre k) ++
     FST (rewrite_inline_inst args outs r inst
       (SND (rewrite_inline_insts args outs r pre k))) ++
     FST (rewrite_inline_insts args outs r post
       (SND (rewrite_inline_inst args outs r inst
         (SND (rewrite_inline_insts args outs r pre k))))),
     SND (rewrite_inline_insts args outs r post
       (SND (rewrite_inline_inst args outs r inst
         (SND (rewrite_inline_insts args outs r pre k))))))
Proof
  simp[rewrite_inline_insts_append, rewrite_inline_insts_def, pairTheory.UNCURRY]
QED

Theorem inline_call_site_lookup_clone_focus:
  oEL b caller.fn_blocks = SOME bb /\
  lookup_block cl callee.fn_blocks = SOME cb /\
  ~MEM (STRCAT p cl) (fn_labels caller) /\ STRCAT p cl <> r /\
  cb.bb_instructions = pre ++ inst::post ==>
  let args = rotate_invoke_ops (EL i bb.bb_instructions).inst_operands;
      outs = (EL i bb.bb_instructions).inst_outputs;
      labs = fn_labels callee;
      a = rewrite_inline_insts args outs r (MAP (clone_instruction p labs) pre) 0;
      w = rewrite_inline_inst args outs r (clone_instruction p labs inst) (SND a);
      c = rewrite_inline_insts args outs r (MAP (clone_instruction p labs) post) (SND w)
  in ?tb. lookup_block (STRCAT p cl)
            (SND (inline_call_site p r n caller callee b i)).fn_blocks = SOME tb /\
       tb.bb_label = STRCAT p cl /\
       MAP inline_inst_fields tb.bb_instructions =
         MAP inline_inst_fields (FST a ++ FST w ++ FST c)
Proof
  strip_tac >> drule_all inline_call_site_lookup_clone >>
  simp[rewrite_inline_block_def, clone_basic_block_def, pairTheory.UNCURRY,
       MAP_APPEND, rewrite_inline_insts_focus]
QED

Theorem inline_rewrite_focus_getter:
  instrs = FST a ++ FST b ++ FST c /\ j < LENGTH (FST b) ==>
  LENGTH (FST a) + j < LENGTH instrs /\
  EL (LENGTH (FST a) + j) instrs = EL j (FST b)
Proof
  strip_tac >> gvs[] >> simp[EL_APPEND2, EL_APPEND1]
QED

Theorem inline_fields_get_instruction:
  MAP inline_inst_fields bb'.bb_instructions = MAP inline_inst_fields bb.bb_instructions ==>
  OPTION_MAP inline_inst_fields (get_instruction bb' k) =
  OPTION_MAP inline_inst_fields (get_instruction bb k)
Proof
  strip_tac >>
  `LENGTH bb'.bb_instructions = LENGTH bb.bb_instructions` by
    metis_tac[LENGTH_MAP] >>
  simp[get_instruction_def] >> IF_CASES_TAC >> simp[] >>
  gvs[LIST_EQ_REWRITE, EL_MAP]
QED

(* Fetched semantic fields retain a concrete block and instruction witness. *)
Definition inline_fetched_fields_def:
  inline_fetched_fields fn b j fields <=>
    ?bb inst. lookup_block b fn.fn_blocks = SOME bb /\
      get_instruction bb j = SOME inst /\ inline_inst_fields inst = fields
End

Theorem inline_fetched_fields_elim:
  inline_fetched_fields fn b j fields ==>
  ?bb inst. lookup_block b fn.fn_blocks = SOME bb /\
    get_instruction bb j = SOME inst /\ inline_inst_fields inst = fields
Proof
  simp[inline_fetched_fields_def]
QED

Theorem inline_fetched_invoke_embedding:
  oEL b caller.fn_blocks = SOME callbb /\
  lookup_block l callee.fn_blocks = SOME cb /\
  cb.bb_instructions = pre ++ call::post /\ call.inst_opcode = INVOKE /\
  ~MEM (STRCAT p l) (fn_labels caller) /\ STRCAT p l <> ret ==>
  let args = rotate_invoke_ops (EL i callbb.bb_instructions).inst_operands;
      outs = (EL i callbb.bb_instructions).inst_outputs;
      k = LENGTH (FST (rewrite_inline_insts args outs ret
            (MAP (clone_instruction p (fn_labels callee)) pre) 0));
      final = SND (inline_call_site p ret n caller callee b i)
  in inline_fetched_fields final (STRCAT p l) k
       (inline_inst_fields (clone_instruction p (fn_labels callee) call))
Proof
  strip_tac >> simp[LET_THM] >>
  qabbrev_tac `a = rewrite_inline_insts
    (rotate_invoke_ops (EL i callbb.bb_instructions).inst_operands)
    (EL i callbb.bb_instructions).inst_outputs ret
    (MAP (clone_instruction p (fn_labels callee)) pre) 0` >>
  drule_all inline_call_site_lookup_clone_focus >>
  disch_then (qspecl_then [`n`, `i`] mp_tac) >>
  `(clone_instruction p (fn_labels callee) call).inst_opcode = INVOKE` by
    simp[clone_instruction_def] >>
  qpat_x_assum `Abbrev (a = _)`
    (assume_tac o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  simp[rewrite_inline_inst_def, is_param_opcode_def] >>
  strip_tac >> simp[inline_fetched_fields_def] >>
  qpat_x_assum `MAP inline_inst_fields _ = _` mp_tac >>
  simp[LIST_EQ_REWRITE, EL_MAP, EL_APPEND_EQN, get_instruction_def] >>
  strip_tac >> simp[] >>
  first_x_assum (qspec_then `LENGTH (FST a)` mp_tac) >> simp[]
QED

Theorem inline_clone_fields_cong:
  inline_inst_fields a = inline_inst_fields b ==>
  inline_inst_fields (clone_instruction p labs a) =
  inline_inst_fields (clone_instruction p labs b)
Proof
  simp[inline_inst_fields_def, clone_instruction_def]
QED


Theorem inline_fetched_invoke_embedding_indexed:
  inline_fetched_fields callee b j (inline_inst_fields call) /\
  call.inst_opcode = INVOKE /\
  oEL bidx caller.fn_blocks = SOME callbb /\
  ~MEM (STRCAT p b) (fn_labels caller) /\ STRCAT p b <> ret ==>
  ?cb. lookup_block b callee.fn_blocks = SOME cb /\
    inline_fetched_fields
      (SND (inline_call_site p ret n caller callee bidx i))
      (STRCAT p b)
      (LENGTH (FST (rewrite_inline_insts
        (rotate_invoke_ops (EL i callbb.bb_instructions).inst_operands)
        (EL i callbb.bb_instructions).inst_outputs ret
        (MAP (clone_instruction p (fn_labels callee))
          (TAKE j cb.bb_instructions)) 0)))
      (inline_inst_fields (clone_instruction p (fn_labels callee) call))
Proof
  strip_tac >> drule inline_fetched_fields_elim >> strip_tac >>
  fs[get_instruction_def] >>
  `bb.bb_instructions = TAKE j bb.bb_instructions ++
      EL j bb.bb_instructions :: DROP (SUC j) bb.bb_instructions` by
    metis_tac[TAKE_DROP, DROP_CONS_EL] >>
  `(EL j bb.bb_instructions).inst_opcode = INVOKE` by
    gvs[inline_inst_fields_def] >>
  drule_all inline_fetched_invoke_embedding >>
  simp[] >> strip_tac >>
  drule inline_clone_fields_cong >>
  disch_then (qspecl_then [`p`, `fn_labels callee`] assume_tac) >>
  gvs[]
QED

Theorem inline_fetched_invoke_two_embeddings:
  inline_fetched_fields callee b j (inline_inst_fields call) /\
  call.inst_opcode = INVOKE /\
  oEL bidx1 caller1.fn_blocks = SOME callbb1 /\
  ~MEM (STRCAT p1 b) (fn_labels caller1) /\ STRCAT p1 b <> ret1 /\
  oEL bidx2 caller2.fn_blocks = SOME callbb2 /\
  ~MEM (STRCAT p2 (STRCAT p1 b)) (fn_labels caller2) /\
  STRCAT p2 (STRCAT p1 b) <> ret2 ==>
  let mid = SND (inline_call_site p1 ret1 n1 caller1 callee bidx1 i1);
      final = SND (inline_call_site p2 ret2 n2 caller2 mid bidx2 i2)
  in ?cb1 k1 cb2 k2.
    lookup_block b callee.fn_blocks = SOME cb1 /\
    k1 = LENGTH (FST (rewrite_inline_insts
      (rotate_invoke_ops (EL i1 callbb1.bb_instructions).inst_operands)
      (EL i1 callbb1.bb_instructions).inst_outputs ret1
      (MAP (clone_instruction p1 (fn_labels callee))
        (TAKE j cb1.bb_instructions)) 0)) /\
    lookup_block (STRCAT p1 b) mid.fn_blocks = SOME cb2 /\
    k2 = LENGTH (FST (rewrite_inline_insts
      (rotate_invoke_ops (EL i2 callbb2.bb_instructions).inst_operands)
      (EL i2 callbb2.bb_instructions).inst_outputs ret2
      (MAP (clone_instruction p2 (fn_labels mid))
        (TAKE k1 cb2.bb_instructions)) 0)) /\
    inline_fetched_fields mid (STRCAT p1 b) k1
      (inline_inst_fields (clone_instruction p1 (fn_labels callee) call)) /\
    inline_fetched_fields final (STRCAT p2 (STRCAT p1 b)) k2
      (inline_inst_fields (clone_instruction p2 (fn_labels mid)
        (clone_instruction p1 (fn_labels callee) call)))
Proof
  strip_tac >> simp[LET_THM] >>
  drule_all inline_fetched_invoke_embedding_indexed >>
  disch_then (qspecl_then [`n1`, `i1`] strip_assume_tac) >>
  qpat_x_assum `inline_fetched_fields callee b j _` kall_tac >>
  `(clone_instruction p1 (fn_labels callee) call).inst_opcode = INVOKE` by
    simp[clone_instruction_def] >>
  drule_all inline_fetched_invoke_embedding_indexed >>
  disch_then (qspecl_then [`n2`, `i2`] strip_assume_tac) >>
  gvs[]
QED

Theorem inline_one_site_first_label:
  caller.fn_blocks <> [] /\
  inline_one_site caller callee site_id ist = SOME (final,next) ==>
  final.fn_blocks <> [] /\
  (HD final.fn_blocks).bb_label = (HD caller.fn_blocks).bb_label
Proof
  strip_tac >>
  Cases_on `find_invoke_site callee.fn_name site_id caller.fn_blocks 0`
  >- gvs[inline_one_site_def] >>
  PairCases_on `x` >>
  drule find_invoke_site_indices >> simp[] >> strip_tac >>
  `fn_labels final = fn_labels caller ++
     [return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter] ++
     MAP (STRCAT (inline_prefix ist.is_inline_count)) (fn_labels callee)` by
    (qpat_x_assum `inline_one_site _ _ _ _ = _` mp_tac >>
     simp[inline_one_site_def, pairTheory.UNCURRY] >>
     CASE_TAC >> strip_tac >>
     gvs[inline_call_site_labels, fix_inline_phis_structure]) >>
  Cases_on `caller.fn_blocks` >> Cases_on `final.fn_blocks` >>
  gvs[fn_labels_def]
QED

(* Only PHI operands are subject to this namespace closure. INVOKE targets
   intentionally remain external to the current function. *)
Definition inliner_phi_labels_closed_def:
  inliner_phi_labels_closed fn <=>
    !inst l. MEM inst (fn_insts fn) /\ inst.inst_opcode = PHI /\
      MEM (Label l) inst.inst_operands ==> MEM l (fn_labels fn)
End

Theorem inliner_phi_labels_fresh:
  inliner_phi_labels_closed fn /\ MEM inst (fn_insts fn) /\
  inst.inst_opcode = PHI /\ ~MEM fresh (fn_labels fn) ==>
  ~MEM (Label fresh) inst.inst_operands
Proof
  metis_tac[inliner_phi_labels_closed_def]
QED
