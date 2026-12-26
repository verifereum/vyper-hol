(* The splice preserves writer multiplicity, without assuming unique ids
   or distinct block labels in the spliced function. *)
Theory o2M2vInlineWriterCountScratch
Ancestors
  functionInlinerSiteLayout functionInlinerNamespace functionInlinerReturnBoundary
  functionInlinerDefs functionInlinerWf functionInlinerOrigin callLayoutDefs venomInst venomWf
  venomWfProps cfgTransform passSharedList list rich_list string

Theorem rewrite_inline_inst_writer_count[local]:
  ~MEM x outs /\
  ((inst.inst_opcode = RET \/ inst.inst_opcode = RETFMP) ==>
    raw_return_user_arity inst = SOME (LENGTH outs) /\
    ~MEM x inst.inst_outputs) ==>
  LENGTH (FILTER (\i. MEM x i.inst_outputs)
    (FST (rewrite_inline_inst args outs ret inst par_idx))) =
  LENGTH (FILTER (\i. MEM x i.inst_outputs) [inst])
Proof
  strip_tac >>
  Cases_on `inst.inst_opcode = RET \/ inst.inst_opcode = RETFMP`
  >- (`FILTER (\i. MEM x i.inst_outputs)
          (FST (rewrite_inline_inst args outs ret inst par_idx)) = []` by
        (simp[FILTER_EQ_NIL, EVERY_MEM] >>
         metis_tac[inline_return_static_write_boundary]) >>
      gvs[]) >>
  simp[rewrite_inline_inst_def] >> rpt IF_CASES_TAC >> simp[]
QED

Theorem rewrite_inline_insts_writer_count[local]:
  !insts par_idx.
    ~MEM x outs /\
    EVERY (\inst. (inst.inst_opcode = RET \/ inst.inst_opcode = RETFMP) ==>
      raw_return_user_arity inst = SOME (LENGTH outs) /\
      ~MEM x inst.inst_outputs) insts ==>
    LENGTH (FILTER (\i. MEM x i.inst_outputs)
      (FST (rewrite_inline_insts args outs ret insts par_idx))) =
    LENGTH (FILTER (\i. MEM x i.inst_outputs) insts)
Proof
  Induct >> simp[rewrite_inline_insts_def] >> rpt strip_tac >>
  `LENGTH (FILTER (\i. MEM x i.inst_outputs)
     (FST (rewrite_inline_inst args outs ret h par_idx))) =
   LENGTH (FILTER (\i. MEM x i.inst_outputs) [h])` by
    (irule rewrite_inline_inst_writer_count >> simp[] >>
     metis_tac[]) >>
  fs[pairTheory.UNCURRY, FILTER_APPEND] >>
  Cases_on `MEM x h.inst_outputs` >> gvs[]
QED

Theorem rewrite_inline_blocks_writer_count[local]:
  !bbs par_idx.
    ~MEM x outs /\
    (!bb inst. MEM bb bbs /\ MEM inst bb.bb_instructions /\
      (inst.inst_opcode = RET \/ inst.inst_opcode = RETFMP) ==>
      raw_return_user_arity inst = SOME (LENGTH outs) /\
      ~MEM x inst.inst_outputs) ==>
    LENGTH (FILTER (\i. MEM x i.inst_outputs)
      (fn_insts_blocks (FST (rewrite_inline_blocks args outs ret bbs par_idx)))) =
    LENGTH (FILTER (\i. MEM x i.inst_outputs) (fn_insts_blocks bbs))
Proof
  Induct >> simp[rewrite_inline_blocks_def, fn_insts_blocks_def] >>
  rpt strip_tac >> simp[rewrite_inline_block_def, pairTheory.UNCURRY,
                        fn_insts_blocks_def, FILTER_APPEND] >>
  `LENGTH (FILTER (\i. MEM x i.inst_outputs)
     (FST (rewrite_inline_insts args outs ret h.bb_instructions par_idx))) =
   LENGTH (FILTER (\i. MEM x i.inst_outputs) h.bb_instructions)` by
    (irule rewrite_inline_insts_writer_count >> simp[EVERY_MEM] >> metis_tac[]) >>
  simp[] >> first_x_assum irule >> metis_tac[]
QED

Theorem writer_count_projection[local]:
  MAP (\i. i.inst_outputs) is = MAP (\i. i.inst_outputs) js ==>
  LENGTH (FILTER (\i. MEM x i.inst_outputs) is) =
  LENGTH (FILTER (\i. MEM x i.inst_outputs) js)
Proof
  disch_then (mp_tac o Q.AP_TERM `\xs. LENGTH (FILTER (MEM x) xs)`) >>
  simp[FILTER_MAP, combinTheory.o_DEF]
QED

Theorem fix_inline_phis_outputs[local]:
  MAP (\i. i.inst_outputs) (fn_insts (fix_inline_phis old new ret fn)) =
  MAP (\i. i.inst_outputs) (fn_insts fn)
Proof
  simp[fix_inline_phis_def, fn_insts_def, fn_insts_blocks_flat,
       MAP_FLAT, MAP_MAP_o, combinTheory.o_DEF] >>
  AP_TERM_TAC >> irule MAP_CONG >> simp[] >>
  rpt strip_tac >> IF_CASES_TAC >> simp[MAP_MAP_o, combinTheory.o_DEF] >>
  irule MAP_CONG >> simp[subst_label_inst_def] >>
  rpt strip_tac >> IF_CASES_TAC >> simp[subst_label_inst_def]
QED

Theorem fn_insts_blocks_append_count[local]:
  !bs cs.
    LENGTH (FILTER (\i. MEM x i.inst_outputs) (fn_insts_blocks (bs ++ cs))) =
    LENGTH (FILTER (\i. MEM x i.inst_outputs) (fn_insts_blocks bs)) +
    LENGTH (FILTER (\i. MEM x i.inst_outputs) (fn_insts_blocks cs))
Proof
  simp[fn_insts_blocks_flat, FLAT_APPEND, FILTER_APPEND]
QED

Theorem split_block_writer_count[local]:
  b < LENGTH bbs /\ k < LENGTH (EL b bbs).bb_instructions /\
  ~MEM x (EL k (EL b bbs).bb_instructions).inst_outputs /\
  ~MEM x ins.inst_outputs ==>
  LENGTH (FILTER (\i. MEM x i.inst_outputs)
    (fn_insts_blocks (LUPDATE ((EL b bbs) with bb_instructions :=
      TAKE k (EL b bbs).bb_instructions ++ [ins]) b bbs))) +
  LENGTH (FILTER (\i. MEM x i.inst_outputs)
    (DROP (SUC k) (EL b bbs).bb_instructions)) =
  LENGTH (FILTER (\i. MEM x i.inst_outputs) (fn_insts_blocks bbs))
Proof
  strip_tac >> simp[lupdate_take_drop, fn_insts_blocks_append_count, fn_insts_blocks_def,
                    FILTER_APPEND] >>
  qspecl_then [`b`, `bbs`] mp_tac TAKE_DROP_SUC >> simp[] >>
  disch_then (mp_tac o Q.AP_TERM
    `\bs. LENGTH (FILTER (\i. MEM x i.inst_outputs) (fn_insts_blocks bs))`) >>
  simp[fn_insts_blocks_append_count, fn_insts_blocks_def] >> disch_then (SUBST1_TAC o SYM) >>
  qspecl_then [`k`, `(EL b bbs).bb_instructions`] mp_tac TAKE_DROP_SUC >> simp[] >>
  disch_then (mp_tac o Q.AP_TERM `\xs. LENGTH (FILTER (\i. MEM x i.inst_outputs) xs)`) >>
  simp[FILTER_APPEND] >> decide_tac
QED

Theorem raw_inline_writer_count[local]:
  b < LENGTH caller.fn_blocks /\ idx < LENGTH (EL b caller.fn_blocks).bb_instructions /\
  ~MEM x (EL idx (EL b caller.fn_blocks).bb_instructions).inst_outputs ==>
  let call = EL idx (EL b caller.fn_blocks).bb_instructions in
  LENGTH (FILTER (\i. MEM x i.inst_outputs)
    (fn_insts (SND (inline_call_site p ret n caller callee b idx)))) =
  LENGTH (FILTER (\i. MEM x i.inst_outputs) (fn_insts caller)) +
  LENGTH (FILTER (\i. MEM x i.inst_outputs)
    (fn_insts_blocks (FST (rewrite_inline_blocks
      (rotate_invoke_ops call.inst_operands) call.inst_outputs ret
      (clone_function p callee).fn_blocks 0))))
Proof
  simp[] >> strip_tac >>
  `oEL b caller.fn_blocks = SOME (EL b caller.fn_blocks)` by simp[oEL_THM] >>
  drule inline_call_site_blocks >>
  disch_then (qspecl_then [`ret`, `p`, `n`, `idx`, `callee`] assume_tac) >>
  asm_rewrite_tac[fn_insts_def] >>
  simp[fn_insts_blocks_append_count, fn_insts_blocks_def] >>
  qmatch_goalsub_abbrev_tac `SND (renumber_inline_blocks _ rewritten)` >>
  `LENGTH (FILTER (\i. MEM x i.inst_outputs)
     (fn_insts_blocks (SND (renumber_inline_blocks (SUC n) rewritten)))) =
   LENGTH (FILTER (\i. MEM x i.inst_outputs) (fn_insts_blocks rewritten))` by
    (irule writer_count_projection >> irule inline_renumber_inst_projection >> simp[]) >>
  simp[GSYM arithmeticTheory.ADD_ASSOC] >>
  irule split_block_writer_count >> simp[]
QED

Theorem inline_one_site_repair_writer_count[local]:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,idx) ==>
  LENGTH (FILTER (\i. MEM x i.inst_outputs) (fn_insts out)) =
  LENGTH (FILTER (\i. MEM x i.inst_outputs)
    (fn_insts (SND (inline_call_site (inline_prefix ist.is_inline_count)
      (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
      ist.is_next_inst_id caller callee b idx))))
Proof
  strip_tac >> drule inline_one_site_cases >> simp[] >> rpt strip_tac >> gvs[] >>
  irule writer_count_projection >> simp[fix_inline_phis_outputs]
QED

Theorem clone_fn_insts_map[local]:
  fn_insts (clone_function p fn) =
  MAP (clone_instruction p (fn_labels fn)) (fn_insts fn)
Proof
  simp[fn_insts_def, clone_function_def] >>
  qabbrev_tac `labs = fn_labels fn` >>
  qspec_tac (`fn.fn_blocks`, `bbs`) >>
  Induct >> simp[fn_insts_blocks_def, clone_basic_block_def]
QED

Theorem clone_writer_count_outside_prefix[local]:
  (!s. x <> STRCAT p s) ==>
  LENGTH (FILTER (\i. MEM x i.inst_outputs) (fn_insts (clone_function p fn))) = 0
Proof
  simp[clone_fn_insts_map, LENGTH_NIL, FILTER_EQ_NIL, EVERY_MAP,
       clone_instruction_def] >>
  simp[EVERY_MEM, MEM_MAP] >> metis_tac[]
QED

Theorem clone_writer_count_inside_prefix[local]:
  LENGTH (FILTER (\i. MEM (STRCAT p x) i.inst_outputs) (fn_insts (clone_function p fn))) =
  LENGTH (FILTER (\i. MEM x i.inst_outputs) (fn_insts fn))
Proof
  `!xs. MEM (STRCAT p x) (MAP (\v. STRCAT p v) xs) <=> MEM x xs` by
    (Induct >> simp[STRCAT_11]) >>
  simp[clone_fn_insts_map, FILTER_MAP, combinTheory.o_DEF, clone_instruction_def]
QED

Theorem clone_returns_have_no_outputs[local]:
  fn_inst_wf callee /\ MEM bb (clone_function p callee).fn_blocks /\
  MEM inst bb.bb_instructions /\ (inst.inst_opcode = RET \/ inst.inst_opcode = RETFMP) ==>
  inst.inst_outputs = []
Proof
  strip_tac >>
  `MEM inst (fn_insts (clone_function p callee))` by
    (simp[fn_insts_def, fn_insts_blocks_flat, MEM_FLAT, MEM_MAP] >> metis_tac[]) >>
  drule clone_function_inst_origin >> strip_tac >> gvs[clone_instruction_def] >>
  `inst_wf orig` by
    (fs[fn_inst_wf_def, fn_insts_def, fn_insts_blocks_flat, MEM_FLAT, MEM_MAP] >>
     metis_tac[]) >>
  gvs[inst_wf_def]
QED

(* An absent call-result name sees the sum of its original caller and clone
   occurrences. The only removed caller occurrence and the new cut JMP do not
   write it; the cloned returns neither write it nor expand to writes of it. *)
Theorem inline_writer_count_sum[local]:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,idx) /\
  ~MEM x (EL idx (EL b caller.fn_blocks).bb_instructions).inst_outputs /\
  EVERY (\r. raw_return_user_arity r =
     SOME (LENGTH (EL idx (EL b caller.fn_blocks).bb_instructions).inst_outputs))
     (fn_return_insts callee) /\
  (!bb ri. MEM bb (clone_function (inline_prefix ist.is_inline_count) callee).fn_blocks /\
     MEM ri bb.bb_instructions /\ (ri.inst_opcode = RET \/ ri.inst_opcode = RETFMP) ==>
     ~MEM x ri.inst_outputs) ==>
  LENGTH (FILTER (\i. MEM x i.inst_outputs) (fn_insts out)) =
  LENGTH (FILTER (\i. MEM x i.inst_outputs) (fn_insts caller)) +
  LENGTH (FILTER (\i. MEM x i.inst_outputs)
    (fn_insts (clone_function (inline_prefix ist.is_inline_count) callee)))
Proof
  strip_tac >>
  drule_all inline_one_site_repair_writer_count >> disch_then (once_rewrite_tac o single) >>
  drule find_invoke_site_indices >> simp[] >> strip_tac >>
  drule_all (SIMP_RULE bool_ss [LET_THM] raw_inline_writer_count) >>
  disch_then (once_rewrite_tac o single) >>
  `!r. MEM r (fn_insts callee) /\ (r.inst_opcode = RET \/ r.inst_opcode = RETFMP) ==>
       raw_return_user_arity r =
       SOME (LENGTH (EL idx (EL b caller.fn_blocks).bb_instructions).inst_outputs)` by
    (fs[fn_return_insts_def, fn_insts_def, fn_insts_blocks_flat,
        EVERY_MEM, MEM_FILTER, is_raw_return_opcode_def] >> metis_tac[]) >>
  drule clone_blocks_return_arity >> strip_tac >>
  simp[fn_insts_def] >> irule rewrite_inline_blocks_writer_count >>
  metis_tac[]
QED

Theorem m2v_inline_old_writer_count:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,idx) /\
  EVERY (\r. raw_return_user_arity r =
    SOME (LENGTH (EL idx (EL b caller.fn_blocks).bb_instructions).inst_outputs))
    (fn_return_insts callee) /\
  ~MEM x (EL idx (EL b caller.fn_blocks).bb_instructions).inst_outputs /\
  (!s. x <> STRCAT (inline_prefix ist.is_inline_count) s) ==>
  LENGTH (FILTER (\i. MEM x i.inst_outputs) (fn_insts out)) =
  LENGTH (FILTER (\i. MEM x i.inst_outputs) (fn_insts caller))
Proof
  strip_tac >>
  `LENGTH (FILTER (\i. MEM x i.inst_outputs)
     (fn_insts (clone_function (inline_prefix ist.is_inline_count) callee))) = 0` by
    (irule clone_writer_count_outside_prefix >> simp[]) >>
  `!bb ri. MEM bb (clone_function (inline_prefix ist.is_inline_count) callee).fn_blocks /\
     MEM ri bb.bb_instructions /\ (ri.inst_opcode = RET \/ ri.inst_opcode = RETFMP) ==>
     ~MEM x ri.inst_outputs` by
    (fs[LENGTH_NIL, FILTER_EQ_NIL, EVERY_MEM, fn_insts_def] >>
     metis_tac[fmp_fn_insts_blocks_intro]) >>
  drule_all inline_writer_count_sum >> simp[]
QED

Theorem m2v_inline_prefixed_writer_count:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,idx) /\
  EVERY (\r. raw_return_user_arity r =
    SOME (LENGTH (EL idx (EL b caller.fn_blocks).bb_instructions).inst_outputs))
    (fn_return_insts callee) /\
  fn_inst_wf callee /\
  (!i. MEM i (fn_insts caller) ==> ~MEM (STRCAT (inline_prefix ist.is_inline_count) x) i.inst_outputs) ==>
  LENGTH (FILTER (\i. MEM (STRCAT (inline_prefix ist.is_inline_count) x) i.inst_outputs)
    (fn_insts out)) =
  LENGTH (FILTER (\i. MEM x i.inst_outputs) (fn_insts callee))
Proof
  strip_tac >>
  `MEM (EL idx (EL b caller.fn_blocks).bb_instructions) (fn_insts caller)` by
    (drule find_invoke_site_indices >>
     simp[fn_insts_def, fn_insts_blocks_flat, MEM_FLAT, MEM_MAP] >>
     metis_tac[EL_MEM]) >>
  `!bb ri. MEM bb (clone_function (inline_prefix ist.is_inline_count) callee).fn_blocks /\
     MEM ri bb.bb_instructions /\ (ri.inst_opcode = RET \/ ri.inst_opcode = RETFMP) ==>
     ~MEM (STRCAT (inline_prefix ist.is_inline_count) x) ri.inst_outputs` by
    (metis_tac[clone_returns_have_no_outputs, MEM]) >>
  drule inline_writer_count_sum >> disch_then drule >>
  disch_then (qspec_then `STRCAT (inline_prefix ist.is_inline_count) x` mp_tac) >>
  impl_tac >- metis_tac[] >>
  `FILTER (\i. MEM (STRCAT (inline_prefix ist.is_inline_count) x) i.inst_outputs)
    (fn_insts caller) = []` by simp[FILTER_EQ_NIL, EVERY_MEM] >>
  simp[clone_writer_count_inside_prefix]
QED
