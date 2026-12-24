Theory functionInlinerSnapshotCalls
Ancestors
  functionInlinerSiteShape functionInlinerSiteLayout functionInlinerOrigin
  functionInlinerWf functionInlinerDefs functionInlinerContract
  functionInlinerPhiInvokeProjection o1PassContract o1FnScheduleDecompHelpers
  passSharedList venomWfProps venomWf unitShapeDefs venomInst list rich_list

Theorem rewrite_inline_blocks_invoke_mem[local]:
  i.inst_opcode = INVOKE ==>
  (MEM i (fn_insts_blocks (FST (rewrite_inline_blocks ops outs r bbs k))) <=>
   MEM i (fn_insts_blocks bbs))
Proof
  strip_tac >> simp[MEM_fn_insts_blocks_iff] >> eq_tac
  >- (rpt strip_tac >> `i.inst_opcode <> ASSIGN /\ i.inst_opcode <> JMP` by simp[] >>
      metis_tac[rewrite_inline_blocks_survivor]) >>
  simp[rewrite_inline_blocks_map, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >> first_assum (irule_at Any) >>
  simp[rewrite_inline_block_def, pairTheory.UNCURRY] >>
  irule rewrite_inline_insts_keeps_body >> simp[]
QED

Theorem inline_rewritten_invoke_fields[local]:
  i.inst_opcode = INVOKE ==>
  ((?j. MEM j (fn_insts_blocks (SND (renumber_inline_blocks n
                 (FST (rewrite_inline_blocks ops outs r bbs k))))) /\
        inline_inst_fields j = inline_inst_fields i) <=>
   (?j. MEM j (fn_insts_blocks bbs) /\
        inline_inst_fields j = inline_inst_fields i))
Proof
  strip_tac >>
  `MAP inline_inst_fields
       (fn_insts_blocks (SND (renumber_inline_blocks n
             (FST (rewrite_inline_blocks ops outs r bbs k))))) =
   MAP inline_inst_fields (fn_insts_blocks (FST (rewrite_inline_blocks ops outs r bbs k)))`
    by (irule inline_renumber_inst_projection >> simp[inline_inst_fields_def]) >>
  qpat_x_assum `MAP _ _ = MAP _ _`
    (mp_tac o Q.AP_TERM `MEM (inline_inst_fields i)`) >>
  simp[MEM_MAP, inline_inst_fields_def] >>
  metis_tac[rewrite_inline_blocks_invoke_mem]
QED

(* Work at the instruction-list split to distinguish equal IDs from equal
   instruction fields: only the cloned side goes through renumbering. *)
Theorem inline_call_site_invoke_mem[local]:
  b < LENGTH caller.fn_blocks /\ idx < LENGTH (EL b caller.fn_blocks).bb_instructions /\
  ALL_DISTINCT (MAP (\j. j.inst_id) (fn_insts caller)) ==>
  ?copies. !i. i.inst_opcode = INVOKE ==>
    (MEM i (fn_insts (SND (inline_call_site p r n caller callee b idx))) <=>
     (MEM i (fn_insts caller) /\
      i.inst_id <> (EL idx (EL b caller.fn_blocks).bb_instructions).inst_id) \/
     MEM i copies) /\
    ((?j. MEM j copies /\ inline_inst_fields j = inline_inst_fields i) <=>
     (?j. MEM j (fn_insts (clone_function p callee)) /\
          inline_inst_fields j = inline_inst_fields i))
Proof
  strip_tac >> qabbrev_tac `bb = EL b caller.fn_blocks` >>
  qabbrev_tac `call = EL idx bb.bb_instructions` >>
  qabbrev_tac `pre = TAKE idx bb.bb_instructions` >>
  qabbrev_tac `post = DROP (SUC idx) bb.bb_instructions` >>
  qabbrev_tac `before = TAKE b caller.fn_blocks` >>
  qabbrev_tac `after = DROP (SUC b) caller.fn_blocks` >>
  `oEL b caller.fn_blocks = SOME bb` by simp[oEL_THM, Abbr `bb`] >>
  `before ++ bb::after = caller.fn_blocks` by
    (simp[Abbr `before`, Abbr `bb`, Abbr `after`] >>
     qspecl_then [`b`, `caller.fn_blocks`] mp_tac TAKE_DROP_SUC >> simp[]) >>
  `pre ++ call::post = bb.bb_instructions` by
    (simp[Abbr `pre`, Abbr `call`, Abbr `post`] >>
     qspecl_then [`idx`, `bb.bb_instructions`] mp_tac TAKE_DROP_SUC >> simp[]) >>
  `fn_insts caller = fn_insts_blocks before ++ pre ++
                    call::(post ++ fn_insts_blocks after)` by
    (pure_once_rewrite_tac[fn_insts_def] >>
     qpat_x_assum `before ++ bb::after = _` (SUBST1_TAC o SYM) >>
     pure_rewrite_tac[fn_insts_blocks_flat, MAP_APPEND, MAP, FLAT_APPEND, FLAT] >>
     BETA_TAC >>
     qpat_x_assum `pre ++ call::post = _` (SUBST1_TAC o SYM) >>
     pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >> REFL_TAC) >>
  drule inline_call_site_blocks >>
  disch_then (qspecl_then [`r`, `p`, `n`, `idx`, `callee`] assume_tac) >>
  qmatch_asmsub_abbrev_tac `SND (renumber_inline_blocks (SUC n) rewritten)` >>
  qmatch_asmsub_abbrev_tac
    `LUPDATE (bb with bb_instructions := TAKE idx bb.bb_instructions ++ [jump]) b _` >>
  `jump.inst_opcode = JMP` by simp[Abbr `jump`] >>
  `fn_insts (SND (inline_call_site p r n caller callee b idx)) =
    fn_insts_blocks before ++ pre ++ jump::(fn_insts_blocks after ++ post ++
      fn_insts_blocks (SND (renumber_inline_blocks (SUC n) rewritten)))` by
    (simp[fn_insts_def, lupdate_take_drop, fn_insts_blocks_flat,
          Abbr `before`, Abbr `after`, Abbr `pre`, Abbr `post`]) >>
  `~MEM call.inst_id (MAP (\j. j.inst_id)
        (fn_insts_blocks before ++ pre ++ post ++ fn_insts_blocks after))` by
    fs[MAP_APPEND, ALL_DISTINCT_APPEND, MEM_APPEND] >>
  qexists_tac `fn_insts_blocks (SND (renumber_inline_blocks (SUC n) rewritten))` >>
  gen_tac >> strip_tac >> conj_tac
  >- (`i <> jump` by (strip_tac >> gvs[]) >>
      fs[MEM_APPEND, MEM_MAP] >> metis_tac[]) >>
  simp[Abbr `rewritten`, fn_insts_def, inline_rewritten_invoke_fields]
QED

Theorem inline_one_site_invoke_mem[local]:
  inline_one_site caller callee sid ist = SOME (out,ist') /\
  ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts caller)) ==>
  ?copies. !i. i.inst_opcode = INVOKE ==>
    (MEM i (fn_insts out) <=>
     (MEM i (fn_insts caller) /\ i.inst_id <> sid) \/ MEM i copies) /\
    ((?j. MEM j copies /\ inline_inst_fields j = inline_inst_fields i) <=>
     (?j. MEM j (fn_insts (clone_function (inline_prefix ist.is_inline_count) callee)) /\
          inline_inst_fields j = inline_inst_fields i))
Proof
  strip_tac >> drule inline_one_site_cases >> simp[] >>
  disch_then (REPEAT_TCL CHOOSE_THEN (MAP_EVERY assume_tac o CONJUNCTS)) >>
  drule find_invoke_site_indices >> simp[] >> strip_tac >>
  drule_all inline_call_site_invoke_mem >>
  disch_then (qspecl_then
    [`return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter`,
     `inline_prefix ist.is_inline_count`, `ist.is_next_inst_id`, `callee`]
    strip_assume_tac) >>
  qexists_tac `copies` >> gen_tac >> strip_tac >>
  first_x_assum drule >> simp[] >> strip_tac >>
  qpat_x_assum `(_ /\ out = _) \/ _` strip_assume_tac >> gvs[] >>
  metis_tac[SIMP_RULE bool_ss [MEM_FILTER]
    (Q.AP_TERM `MEM j` fix_inline_phis_filter_invoke)]
QED

Theorem clone_function_invoke_targets_at[local]:
  inliner_shape_ok_at shape G /\ MEM callee (reachable_ctx G).ctx_functions ==>
  ((?i args. MEM i (fn_insts (clone_function p callee)) /\ i.inst_opcode = INVOKE /\
             i.inst_operands = Label target::args) <=>
   (?i args. MEM i (fn_insts callee) /\ i.inst_opcode = INVOKE /\
             i.inst_operands = Label target::args))
Proof
  strip_tac >> eq_tac
  >- (rpt strip_tac >> drule clone_function_inst_origin >> strip_tac >>
      `orig.inst_opcode = INVOKE` by fs[clone_instruction_def] >>
      drule_all inliner_root_invoke_at >> strip_tac >>
      drule_all inliner_reachable_clone_call_signature_at >> strip_tac >>
      gvs[] >> metis_tac[]) >>
  rpt strip_tac >>
  drule_all inliner_reachable_clone_call_signature_at >>
  disch_then (qspec_then `p` strip_assume_tac) >>
  rename1 `MEM src (fn_insts callee)` >>
  qexists_tac `clone_instruction p (fn_labels callee) src` >>
  simp[clone_function_def, fn_insts_def, MEM_fn_insts_blocks_iff, MEM_MAP,
       clone_basic_block_def, PULL_EXISTS] >>
  fs[fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]
QED

Theorem callee_clone_no_self_invoke_at[local]:
  inliner_shape_ok_at shape G /\ MEM callee (reachable_ctx G).ctx_functions ==>
  ~(?i args. MEM i (fn_insts (clone_function p callee)) /\ i.inst_opcode = INVOKE /\
             i.inst_operands = Label callee.fn_name::args)
Proof
  strip_tac >>
  `~(?i args. MEM i (fn_insts callee) /\ i.inst_opcode = INVOKE /\
              i.inst_operands = Label callee.fn_name::args)` suffices_by
    metis_tac[clone_function_invoke_targets_at] >>
  rpt strip_tac >>
  metis_tac[inliner_reachable_call_target_not_self_at]
QED

Theorem inline_one_site_snapshot_calls_at:
  inline_one_site caller callee sid ist = SOME (out,ist') /\
  ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts caller)) /\
  inliner_shape_ok_at shape G /\ MEM callee (reachable_ctx G).ctx_functions ==>
  (!i. MEM i (fn_insts caller) /\ i.inst_opcode = INVOKE /\ i.inst_id <> sid ==>
       MEM i (fn_insts out)) /\
  (!i args. MEM i (fn_insts out) /\ i.inst_opcode = INVOKE /\
            i.inst_operands = Label callee.fn_name::args ==>
       MEM i (fn_insts caller) /\ i.inst_id <> sid) /\
  (!i target args. MEM i (fn_insts callee) /\ i.inst_opcode = INVOKE /\
                   i.inst_operands = Label target::args ==>
       ?j args'. MEM j (fn_insts out) /\ j.inst_opcode = INVOKE /\
                 j.inst_operands = Label target::args')
Proof
  strip_tac >> drule_all inline_one_site_invoke_mem >> strip_tac >>
  qabbrev_tac `p = inline_prefix ist.is_inline_count` >>
  conj_tac >- metis_tac[] >> conj_tac
  >- (rpt strip_tac >>
      `~(?j ops. MEM j (fn_insts (clone_function p callee)) /\
                 j.inst_opcode = INVOKE /\ j.inst_operands = Label callee.fn_name::ops)`
        by metis_tac[callee_clone_no_self_invoke_at] >>
      `~MEM i copies` by
        (strip_tac >>
         `?j. MEM j copies /\ inline_inst_fields j = inline_inst_fields i` by
           (qexists_tac `i` >> simp[]) >>
         `?j. MEM j (fn_insts (clone_function p callee)) /\
              inline_inst_fields j = inline_inst_fields i` by
           (qpat_x_assum `!j. j.inst_opcode = INVOKE ==> _` (qspec_then `i` mp_tac) >>
            simp[] >> metis_tac[]) >>
         fs[inline_inst_fields_def] >> metis_tac[]) >>
      metis_tac[]) >>
  rpt strip_tac >>
  `?src ops. MEM src (fn_insts (clone_function p callee)) /\
            src.inst_opcode = INVOKE /\ src.inst_operands = Label target::ops` by
    (qpat_x_assum `!j. j.inst_opcode = INVOKE ==> _` kall_tac >>
     metis_tac[clone_function_invoke_targets_at]) >>
  `?j. MEM j copies /\ inline_inst_fields j = inline_inst_fields src` by
    (qpat_x_assum `!j. j.inst_opcode = INVOKE ==> _` (qspec_then `src` mp_tac) >>
     simp[] >> metis_tac[]) >>
  fs[inline_inst_fields_def] >>
  rename1 `MEM j copies` >> qexistsl_tac [`j`, `ops`] >> simp[] >>
  first_x_assum drule >> simp[]
QED

Theorem inline_one_site_snapshot_calls:
  inline_one_site caller callee sid ist = SOME (out,ist') /\
  ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts caller)) /\
  inliner_shape_ok G /\ MEM callee (reachable_ctx G).ctx_functions ==>
  (!i. MEM i (fn_insts caller) /\ i.inst_opcode = INVOKE /\ i.inst_id <> sid ==>
       MEM i (fn_insts out)) /\
  (!i args. MEM i (fn_insts out) /\ i.inst_opcode = INVOKE /\
            i.inst_operands = Label callee.fn_name::args ==>
       MEM i (fn_insts caller) /\ i.inst_id <> sid) /\
  (!i target args. MEM i (fn_insts callee) /\ i.inst_opcode = INVOKE /\
                   i.inst_operands = Label target::args ==>
       ?j args'. MEM j (fn_insts out) /\ j.inst_opcode = INVOKE /\
                 j.inst_operands = Label target::args')
Proof
  ACCEPT_TAC (REWRITE_RULE [o2FunctionInlinerContractTheory.inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inline_one_site_snapshot_calls_at))
QED
