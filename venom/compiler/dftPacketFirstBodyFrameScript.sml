Theory dftPacketFirstBodyFrame
Ancestors
  dftRunRel dftScheduleOrder dftSsaPreserve dftWf dftIndexedExec dftCorrectness
  venomInstProofs venomExecProps ctxLookupAgreeHelpers gasOracleReplay
  dftPacketSameLevelCompose dftPacketLiteralRowExtend
  venomInst venomState venomExecSemantics finite_map pred_set sorting list rich_list

(* No source instruction preceding the first scheduled instruction can
   define an operand of that instruction (or have any must-order edge to it). *)
Theorem dft_packet_first_body_prefix_unordered:
  dft_fn_rel sf tf /\ MEM bb sf.fn_blocks /\
  lookup_block name sf.fn_blocks = SOME bb /\
  lookup_block name tf.fn_blocks = SOME bt /\
  bb.bb_instructions = ps ++ xs /\ bt.bb_instructions = ps ++ i::ys /\
  EVERY (\x. is_pseudo x.inst_opcode) ps /\
  EVERY (\x. ~is_pseudo x.inst_opcode) xs /\
  q < LENGTH xs /\ EL q xs = i ==>
  EVERY (\x. ~dft_must_order x i) (TAKE q xs)
Proof
  strip_tac >> drule_all dft_fn_rel_lookup_order >> strip_tac >>
  `FILTER (\x. is_pseudo x.inst_opcode) bb.bb_instructions = ps /\
   FILTER (\x. ~is_pseudo x.inst_opcode) bb.bb_instructions = xs` by
    (`FILTER (\x. is_pseudo x.inst_opcode) ps = ps /\
      FILTER (\x. is_pseudo x.inst_opcode) xs = [] /\
      FILTER (\x. ~is_pseudo x.inst_opcode) ps = [] /\
      FILTER (\x. ~is_pseudo x.inst_opcode) xs = xs` by
       simp[FILTER_EQ_ID, FILTER_EQ_NIL] >> simp[FILTER_APPEND_DISTRIB]) >>
  `ALL_DISTINCT (MAP (\x. x.inst_id) xs)` by
    (`wf_function sf` by fs[dft_fn_rel_def] >>
     drule_all wf_fn_block_inst_ids_distinct >> simp[ALL_DISTINCT_APPEND]) >>
  qpat_x_assum `dft_block_rel bb bt` mp_tac >> simp[dft_block_rel_def] >> strip_tac >>
  `ALL_DISTINCT (i.inst_id::MAP (\x. x.inst_id) ys)` by
    (qpat_assum `PERM _ _` (mp_tac o MATCH_MP ALL_DISTINCT_PERM) >> simp[]) >>
  simp[EVERY_EL, EL_TAKE, LENGTH_TAKE] >> rpt strip_tac >>
  `n < q /\ n < LENGTH xs` by decide_tac >>
  `MEM (EL n xs) bb.bb_instructions /\ MEM i bb.bb_instructions` by
    metis_tac[MEM_EL, MEM_APPEND] >>
  `~is_pseudo (EL n xs).inst_opcode /\ ~is_pseudo i.inst_opcode` by
    (qpat_assum `EVERY _ xs` (mp_tac o REWRITE_RULE [EVERY_EL]) >>
     disch_then (fn th => mp_tac (Q.SPEC `q` th) >> mp_tac (Q.SPEC `n` th)) >> simp[]) >>
  `id_before (MAP (\x. x.inst_id) bb.bb_instructions) (EL n xs).inst_id i.inst_id` by
    (simp[] >> irule id_before_append_right >> simp[id_before_def] >>
     qexistsl [`n`,`q`] >> simp[EL_MAP]) >>
  `id_before (i.inst_id::MAP (\x. x.inst_id) ys) (EL n xs).inst_id i.inst_id` by
    (qpat_assum `!x y. _ ==> id_before (_::_) _ _` irule >>
     pure_rewrite_tac[GSYM MEM_APPEND, GSYM MAP_APPEND] >>
     qpat_assum `bb.bb_instructions = ps ++ xs`
       (fn th => pure_rewrite_tac[GSYM th]) >>
     simp[]) >>
  fs[dftScheduleOrderTheory.id_before_cons] >> metis_tac[id_before_mem]
QED

(* This is a frame property of a successful prefix, not a claim that the
   prefix must succeed. In particular it does not need a shape hypothesis. *)
Theorem dft_packet_native_prefix_observation_frame:
  !pre s t.
    EVERY (\x. ~is_terminator x.inst_opcode /\ ~dft_must_order x y) pre /\
    FOLDR (dft_exec_cons fuel C) OK pre s = OK t ==>
    (!op. MEM op y.inst_operands ==> eval_operand op t = eval_operand op s) /\
    t.vs_initial_fmp = s.vs_initial_fmp
Proof
  Induct >- simp[] >> rpt gen_tac >>
  simp[dft_exec_cons_def] >> strip_tac >>
  Cases_on `step_inst fuel C h s` >> gvs[] >>
  first_x_assum drule_all >> strip_tac >>
  conj_tac >-
   (gen_tac >> strip_tac >> first_x_assum drule >> disch_then SUBST1_TAC >>
    Cases_on `op` >> simp[eval_operand_def, lookup_var_def] >-
     (rename1 `FLOOKUP _ var = FLOOKUP _ var` >>
      `~MEM var h.inst_outputs` by
        (gvs[dft_must_order_def, inst_defs_def, DISJOINT_DEF, EXTENSION] >>
         metis_tac[operand_var_in_inst_uses]) >>
      drule_all step_preserves_non_output_vars >> simp[lookup_var_def]) >>
    drule step_inst_preserves_labels_always >> simp[]) >>
  drule_all step_inst_initial_fmp >> simp[]
QED

(* Compare two successful cuts at the same last row by executing just the
   new native suffix. The old cut need not have succeeded independently. *)
Theorem dft_packet_rooted_success_extension:
  row_eval = (\owner (b,e,z) ent.
    case eval_phis ent b.bb_instructions of
      OK sp =>
        (gas_events_block (fuel-e) C owner
          (b with bb_instructions := TAKE (phi_prefix_length b.bb_instructions) b.bb_instructions ++ z)
          (sp with vs_inst_idx := phi_prefix_length b.bb_instructions),
         FOLDR (dft_exec_cons (fuel-e) C) OK z
          (sp with vs_inst_idx := phi_prefix_length b.bb_instructions))
    | other => ([],other)) /\
  plan_eval = (\owner plan ent.
    FOLDL (\(ev,r) row. case r of
      OK v => (ev ++ FST (row_eval owner row v),SND (row_eval owner row v))
    | other => (ev,other)) ([],OK ent) plan) /\
  rooted_eval = (\levels ent.
    FOLDL (\(prior,r) (f,plan,call). case r of
      OK v => (prior ++ FST (plan_eval f.fn_name plan v),
        case SND (plan_eval f.fn_name plan v) of
          OK caller => (case call of NONE => OK caller | SOME (c:instruction) => call_setup c caller)
        | other => other)
      | other => (prior,other)) ([],OK ent) levels) /\
  l = phi_prefix_length bb.bb_instructions /\
  z1 = z0 ++ segment /\
  z1 = TAKE (LENGTH z1) (DROP l bb.bb_instructions) /\
  LENGTH z1 <= LENGTH (DROP l bb.bb_instructions) /\
  EVERY (\i. ~is_terminator i.inst_opcode) z1 /\
  levels0 = pre ++ [(sf,rows ++ [(bb,d,z0)],NONE)] /\
  levels1 = pre ++ [(sf,rows ++ [(bb,d,z1)],NONE)] /\
  (!ev w. rooted_eval levels0 entry = (ev,OK w) ==> w = s) /\
  rooted_eval levels1 entry = (events,OK v) ==>
  FOLDR (dft_exec_cons (fuel-d) C) OK segment s = OK v
Proof
  strip_tac >>
  qabbrev_tac `H = (\w. (gas_events_block (fuel-d) C sf.fn_name
    (bb with bb_instructions := TAKE l bb.bb_instructions ++ z1) w,
    FOLDR (dft_exec_cons (fuel-d) C) OK segment w))` >>
  `!ent. row_eval sf.fn_name (bb,d,z1) ent =
    (case SND (row_eval sf.fn_name (bb,d,z0) ent) of
       OK w => (FST (row_eval sf.fn_name (bb,d,z0) ent) ++ FST (H w),SND (H w))
     | other => (FST (row_eval sf.fn_name (bb,d,z0) ent),other))` by
    (qpat_assum `z1 = z0 ++ segment`
       (mp_then (Pat `z1 = z0 ++ segment`) mp_tac dft_packet_literal_row_extend) >>
     disch_then (qspecl_then [`l`,`bb`,`fuel-d`,`C`,`sf.fn_name`,
       `\z ent. row_eval sf.fn_name (bb,d,z) ent`,`H`] mp_tac) >>
     (impl_tac >- (rpt (conj_tac >- first_assum ACCEPT_TAC) >>
       (conj_tac >- (qpat_x_assum `row_eval = _` SUBST1_TAC >>
                     qpat_x_assum `l = _` SUBST1_TAC >> simp[NoAsms])) >>
       simp[NoAsms,Abbr `H`])) >> simp[NoAsms]) >>
  `rooted_eval levels1 entry =
    (case SND (rooted_eval levels0 entry) of
       OK w => (FST (rooted_eval levels0 entry) ++ FST (H w),SND (H w))
     | other => (FST (rooted_eval levels0 entry),other))` by
    (map_every (fn pat => qpat_assum pat SUBST1_TAC) [`levels1 = _`,`levels0 = _`] >>
     irule dft_packet_rooted_row_extend >> qexistsl [`plan_eval`,`call_setup`,`row_eval`] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  Cases_on `rooted_eval levels0 entry` >> rename1 `rooted_eval levels0 entry = (ev,result)` >>
  Cases_on `result` >> gvs[Abbr `H`] >> metis_tac[]
QED

Theorem dft_packet_last_pseudo_source_suffix:
  is_pseudo i.inst_opcode /\ s.vs_inst_idx = k /\
  step_inst g C' i s = OK t /\ s1 = t with vs_inst_idx := SUC k /\
  FOLDR (dft_exec_cons f C) OK (i::suffix) (s with vs_gas_readings := gs) = OK v ==>
  FOLDR (dft_exec_cons f C) OK suffix (s1 with vs_gas_readings := gs) = OK v
Proof
  strip_tac >>
  `i.inst_opcode <> INVOKE /\ i.inst_opcode <> GAS /\ ~is_terminator i.inst_opcode` by
    (Cases_on `i.inst_opcode` >> gvs[is_pseudo_def,is_terminator_def]) >>
  `step_inst f C i (s with vs_gas_readings := gs) = OK (t with vs_gas_readings := gs)` by
    (qpat_assum `step_inst g C' i s = OK t` mp_tac >>
     qpat_assum `i.inst_opcode <> INVOKE` (fn th => simp[NoAsms,th,step_inst_non_invoke]) >>
     strip_tac >> drule gas_base_non_gas >>
     disch_then (qspec_then `s` mp_tac) >> simp[NoAsms,gas_replay_at_def] >>
     disch_then (qspec_then `gs` mp_tac) >>
     Cases_on `step_inst_base i (s with vs_gas_readings := gs)` >>
     simp[stateEquivTheory.lift_result_def]) >>
  qpat_x_assum `FOLDR _ _ (_::_) _ = _` mp_tac >> simp[dft_exec_cons_def]
QED

Theorem dft_packet_last_pseudo_geometry:
  bb.bb_instructions = ps ++ xs /\ l <= k /\ SUC k = LENGTH ps /\ q <= LENGTH xs /\
  EVERY (\i. is_pseudo i.inst_opcode) ps /\
  EVERY (\i. ~is_terminator i.inst_opcode) (TAKE q xs) /\
  z0 = DROP l (TAKE k ps) /\ z1 = DROP l ps ++ TAKE q xs ==>
  z1 = z0 ++ (EL k ps::TAKE q xs) /\
  z1 = TAKE (LENGTH z1) (DROP l bb.bb_instructions) /\
  LENGTH z1 <= LENGTH (DROP l bb.bb_instructions) /\
  EVERY (\i. ~is_terminator i.inst_opcode) z1
Proof
  strip_tac >>
  `l <= LENGTH ps /\ k < LENGTH ps` by decide_tac >>
  `EVERY (\i. ~is_terminator i.inst_opcode) ps` by
    (qpat_assum `EVERY _ ps` mp_tac >> simp[NoAsms,EVERY_MEM] >> rpt strip_tac >>
     first_x_assum drule >> Cases_on `i.inst_opcode` >> gvs[is_pseudo_def,is_terminator_def]) >>
  `DROP l ps = DROP l (TAKE k ps) ++ [EL k ps]` by
    (`ps = TAKE k ps ++ [EL k ps]` by
       (sym_tac >> irule vyperMiscTheory.TAKE_SNOC_EL >> simp[]) >>
     pop_assum (fn th => GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) empty_rewrites [th]) >>
     simp[DROP_APPEND1,LENGTH_TAKE]) >>
  conj_tac >- simp[APPEND_ASSOC] >>
  qpat_x_assum `DROP l ps = _` kall_tac >>
  simp[DROP_APPEND1,TAKE_APPEND,LENGTH_DROP,LENGTH_TAKE,EVERY_DROP]
QED

Theorem dft_packet_first_body_rooted_replay:
  !(fuel:num). eval_row = (\owner (b,e,z) ent.
    case eval_phis ent b.bb_instructions of
      OK sp =>
        (gas_events_block (fuel-e) C7 owner
          (b with bb_instructions := TAKE (phi_prefix_length b.bb_instructions) b.bb_instructions ++ z)
          (sp with vs_inst_idx := phi_prefix_length b.bb_instructions),
         FOLDR (dft_exec_cons (fuel-e) C7) OK z
          (sp with vs_inst_idx := phi_prefix_length b.bb_instructions))
    | other => ([],other)) /\
  eval_plan = (\owner plan ent.
    FOLDL (\(ev,r) row. case r of
      OK v => (ev ++ FST(eval_row owner row v),SND(eval_row owner row v))
    | other => (ev,other)) ([],OK ent) plan) /\
  eval_root = (\levels ent.
    FOLDL (\(prior,r) (f,plan,call). case r of
      OK v => (prior ++ FST(eval_plan f.fn_name plan v),
        case SND(eval_plan f.fn_name plan v) of
          OK caller => (case call of NONE => OK caller | SOME (c:instruction) => setup_call c caller)
        | other => other)
    | other => (prior,other)) ([],OK ent) levels) /\
  dft_fn_rel sf tf /\ MEM bb sf.fn_blocks /\
  lookup_block name sf.fn_blocks = SOME bb /\
  lookup_block name tf.fn_blocks = SOME bt /\
  bb.bb_instructions = ps ++ xs /\ bt.bb_instructions = ps ++ ys /\
  EVERY (\i. is_pseudo i.inst_opcode) ps /\
  EVERY (\i. ~is_pseudo i.inst_opcode) xs /\
  l = phi_prefix_length bb.bb_instructions /\ l <= k /\ k < LENGTH ps /\
  SUC k = LENGTH ps /\ s.vs_inst_idx = k /\
  step_inst g C8 (EL k ps) s = OK t /\ s1 = t with vs_inst_idx := SUC k /\
  q < LENGTH xs /\ ys <> [] /\ EL q xs = HD ys /\
  EVERY (\i. ~is_terminator i.inst_opcode) (TAKE q xs) /\
  z0 = DROP l (TAKE k ps) /\ z1 = DROP l ps ++ TAKE q xs /\
  levels0 = pre ++ [(sf,rows ++ [(bb,d,z0)],NONE)] /\
  levels1 = pre ++ [(sf,rows ++ [(bb,d,z1)],NONE)] /\
  (!ev v. eval_root levels0 entry = (ev,OK v) ==>
    v = s with vs_gas_readings := gs) /\
  eval_root levels1 entry = (events,OK u) ==>
  FOLDR (dft_exec_cons (fuel-d) C7) OK (TAKE q xs)
    (s1 with vs_gas_readings := gs) = OK u /\
  (!op. MEM op (EL q xs).inst_operands ==>
    eval_operand op u = eval_operand op s1) /\
  u.vs_initial_fmp = s1.vs_initial_fmp
Proof
  qx_gen_tac `fuel` >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `q <= LENGTH xs` by decide_tac >>
  `z1 = z0 ++ (EL k ps::TAKE q xs) /\
   z1 = TAKE (LENGTH z1) (DROP l bb.bb_instructions) /\
   LENGTH z1 <= LENGTH (DROP l bb.bb_instructions) /\
   EVERY (\i. ~is_terminator i.inst_opcode) z1` by
    (irule dft_packet_last_pseudo_geometry >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `FOLDR (dft_exec_cons (fuel-d) C7) OK (EL k ps::TAKE q xs)
      (s with vs_gas_readings := gs) = OK u` by
    (irule dft_packet_rooted_success_extension >>
     qexistsl [`bb`,`setup_call`,`entry`,`events`,`l`,`levels0`,`levels1`,
       `eval_plan`,`pre`,`eval_root`,`eval_row`,`rows`,`sf`,`z0`,`z1`] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `is_pseudo (EL k ps).inst_opcode` by
    (qpat_assum `EVERY (\i. is_pseudo i.inst_opcode) ps`
       (qspec_then `k` mp_tac o REWRITE_RULE [EVERY_EL]) >>
     qpat_assum `k < LENGTH ps` (fn th => simp[NoAsms,th])) >>
  drule_all_then assume_tac dft_packet_last_pseudo_source_suffix >>
  conj_tac >- first_assum ACCEPT_TAC >>
  `bt.bb_instructions = ps ++ EL q xs::TL ys` by
    (map_every (fn pat => qpat_assum pat mp_tac)
       [`bt.bb_instructions = ps ++ ys`, `EL q xs = HD ys`, `ys <> []`] >>
     rpt (pop_assum kall_tac) >> Cases_on `ys` >> simp[]) >>
  `EVERY (\i. ~dft_must_order i (EL q xs)) (TAKE q xs)` by
    (mp_tac (Q.INST [`i` |-> `EL q xs`, `ys` |-> `TL ys`]
       dft_packet_first_body_prefix_unordered) >>
     impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE REFL_TAC)) >>
     simp[NoAsms]) >>
  `EVERY (\i. ~is_terminator i.inst_opcode /\ ~dft_must_order i (EL q xs))
     (TAKE q xs)` by simp[EVERY_CONJ] >>
  drule_all dft_packet_native_prefix_observation_frame >>
  simp[NoAsms,gas_eval_operand]
QED
