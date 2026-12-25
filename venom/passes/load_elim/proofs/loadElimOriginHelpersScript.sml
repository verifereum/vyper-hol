Theory loadElimOriginHelpers
Ancestors
  loadElimDefs venomInst venomWf list rich_list finite_map indexedLists pred_set

Theorem phi_action_lookup_member:
  phi_action_lookup actions id = SOME out ==>
  ?pa. MEM pa actions /\ pa.pa_load_id = id /\ pa.pa_phi_out = out
Proof
  simp[phi_action_lookup_def] >>
  Cases_on `FILTER (\pa. pa.pa_load_id = id) actions` >> simp[] >>
  strip_tac >>
  `MEM h (FILTER (\pa. pa.pa_load_id = id) actions)` by simp[] >>
  gvs[MEM_FILTER] >> metis_tac[]
QED

Theorem phis_for_block_member:
  MEM inst (phis_for_block actions lbl) ==>
  ?pa. MEM pa actions /\ pa.pa_join_lbl = lbl /\
    inst = <| inst_id := pa.pa_phi_id; inst_opcode := PHI;
              inst_operands := pa.pa_phi_ops; inst_outputs := [pa.pa_phi_out]; inst_error_msg := NONE; inst_alloc_pin := NONE |>
Proof
  simp[phis_for_block_def, MEM_MAP, MEM_FILTER] >> metis_tac[]
QED

Theorem compute_phi_action_origin:
  compute_phi_action su max_id cfg result key lbl inst = SOME (pa,su') ==>
  pa.pa_load_id = inst.inst_id /\ pa.pa_load_lbl = lbl /\
  pa.pa_phi_out = FST (fresh_phi_var su) /\
  pa.pa_phi_id = fresh_phi_id max_id inst.inst_id
Proof
  Cases_on `fresh_phi_var su` >>
  simp[compute_phi_action_def] >> strip_tac >> gvs[]
QED

Triviality le_visit_fold_member_origin:
  !P Q advance.
    (!acc item. P (advance acc item) ==> P acc \/ Q item) ==>
    !items acc. P (FOLDL advance acc items) ==> P acc \/ EXISTS Q items
Proof
  rpt gen_tac >> strip_tac >> Induct >> simp[] >> metis_tac[]
QED

Theorem collect_phi_actions_member:
  MEM pa (FST (collect_phi_actions su max_id ctx cfg result original fn)) ==>
  ?bb inserted idx inst addr out vs visit_dfg visit_supply visit_supply'.
    MEM bb fn.fn_blocks /\
    inserted = (case lookup_block bb.bb_label original.fn_blocks of
                  NONE => 0
                | SOME orig =>
                    LENGTH bb.bb_instructions - LENGTH orig.bb_instructions) /\
    idx < LENGTH (DROP inserted bb.bb_instructions) /\
    EL idx (DROP inserted bb.bb_instructions) = inst /\
    inst.inst_opcode = ctx.lctx_config.lc_load /\
    inst.inst_operands = [addr] /\ inst.inst_outputs = [out] /\
    FLOOKUP (unwrap_load_lattice (df_at NONE result bb.bb_label idx))
      (load_get_read_key visit_dfg ctx.lctx_bp ctx.lctx_addr_space
        (normalize_operand visit_dfg []) inst) = SOME vs /\
    LENGTH vs > 1 /\
    compute_phi_action visit_supply max_id cfg result
      (load_get_read_key visit_dfg ctx.lctx_bp ctx.lctx_addr_space
        (normalize_operand visit_dfg []) inst) bb.bb_label inst = SOME (pa,visit_supply')
Proof
  qabbrev_tac `omitted = \bb.
    case lookup_block bb.bb_label original.fn_blocks of
      NONE => 0
    | SOME orig => LENGTH bb.bb_instructions - LENGTH orig.bb_instructions` >>
  qabbrev_tac `advance = \(actions,s,dfg,blocks) bb.
    let (actions',s',dfg',insts) =
      FOLDL (load_elim_visit_inst ctx cfg result max_id bb.bb_label)
        (actions,s,dfg,REVERSE (TAKE (omitted bb) bb.bb_instructions))
        (MAPi (\i inst. (i,inst)) (DROP (omitted bb) bb.bb_instructions)) in
    (actions',s',dfg',(bb with bb_instructions := REVERSE insts)::blocks)` >>
  `FST (collect_phi_actions su max_id ctx cfg result original fn) =
   FST (FOLDL advance ([],su,ctx.lctx_dfg,[]) fn.fn_blocks)` by
    simp[collect_phi_actions_def, Abbr `advance`, Abbr `omitted`, pairTheory.UNCURRY] >>
  pop_assum SUBST1_TAC >>
  qabbrev_tac `receipt = \lbl (idx,inst).
    ?addr out vs visit_dfg visit_supply visit_supply'.
      inst.inst_opcode = ctx.lctx_config.lc_load /\
      inst.inst_operands = [addr] /\ inst.inst_outputs = [out] /\
      FLOOKUP (unwrap_load_lattice (df_at NONE result lbl idx))
        (load_get_read_key visit_dfg ctx.lctx_bp ctx.lctx_addr_space
          (normalize_operand visit_dfg []) inst) = SOME vs /\
      LENGTH vs > 1 /\
      compute_phi_action visit_supply max_id cfg result
        (load_get_read_key visit_dfg ctx.lctx_bp ctx.lctx_addr_space
          (normalize_operand visit_dfg []) inst) lbl inst = SOME (pa,visit_supply')` >>
  `!lbl cur item. MEM pa (FST (load_elim_visit_inst ctx cfg result max_id lbl cur item)) ==>
                  MEM pa (FST cur) \/ receipt lbl item` by
    (rpt gen_tac >> PairCases_on `cur` >> PairCases_on `item` >>
     simp[load_elim_visit_inst_def, pairTheory.UNCURRY, Abbr `receipt`] >>
     rpt (BasicProvers.TOP_CASE_TAC >> fs[]) >>
     strip_tac >> gvs[AllCaseEqs()] >> metis_tac[]) >>
  qabbrev_tac `items = \bb. MAPi (\i inst. (i,inst)) (DROP (omitted bb) bb.bb_instructions)` >>
  `!acc bb. MEM pa (FST (advance acc bb)) ==>
            MEM pa (FST acc) \/ EXISTS (receipt bb.bb_label) (items bb)` by
    (rpt gen_tac >> PairCases_on `acc` >>
     rename1 `MEM pa (FST (advance (actions,supply,graph,blocks) bb)) ==> _` >>
     simp[Abbr `advance`, pairTheory.UNCURRY] >>
     mp_tac (Q.ISPECL [`\cur:phi_action list # ir_supply # dfg_analysis # instruction list.
                          MEM pa (FST cur)`,
                       `(receipt:string -> num # instruction -> bool) bb.bb_label`,
                       `load_elim_visit_inst ctx cfg result max_id bb.bb_label`]
                      le_visit_fold_member_origin) >>
     simp[] >>
     disch_then (qspecl_then
       [`items bb`, `(actions,supply,graph,REVERSE (TAKE (omitted bb) bb.bb_instructions))`] mp_tac) >>
     simp[Abbr `items`]) >>
  mp_tac (Q.ISPECL [`\acc:phi_action list # ir_supply # dfg_analysis # basic_block list.
                       MEM pa (FST acc)`,
                    `\bb. EXISTS ((receipt:string -> num # instruction -> bool) bb.bb_label)
                                 ((items:basic_block -> (num # instruction) list) bb)`,
                    `advance:(phi_action list # ir_supply # dfg_analysis # basic_block list) ->
                              basic_block -> phi_action list # ir_supply # dfg_analysis # basic_block list`] le_visit_fold_member_origin) >>
  simp[] >>
  disch_then (qspecl_then [`fn.fn_blocks`, `([],su,ctx.lctx_dfg,[])`] mp_tac) >>
  simp[EXISTS_MEM, Abbr `items`, MEM_MAPi, Abbr `receipt`, Abbr `omitted`, pairTheory.UNCURRY] >>
  disch_then (fn th => disch_then (strip_assume_tac o MATCH_MP th)) >>
  gvs[] >> metis_tac[]
QED

Theorem load_elim_inst_invoke[simp]:
  inst.inst_opcode = INVOKE ==> load_elim_inst ctx actions ll inst = inst
Proof
  simp[load_elim_inst_def]
QED

Theorem load_elim_inst_unchanged:
  inst.inst_opcode <> ctx.lctx_config.lc_load /\
  (!st. ctx.lctx_config.lc_store = SOME st ==> inst.inst_opcode <> st) ==>
  load_elim_inst ctx actions ll inst = inst
Proof
  strip_tac >> simp[load_elim_inst_def] >>
  Cases_on `ctx.lctx_config.lc_store` >> simp[]
QED

Theorem load_elim_inst_changed:
  load_elim_inst ctx actions ll inst = transformed /\ transformed <> inst ==>
  inst.inst_opcode <> INVOKE /\
  ((?addr out v.
      inst.inst_opcode = ctx.lctx_config.lc_load /\
      inst.inst_operands = [addr] /\ inst.inst_outputs = [out] /\
      FLOOKUP (unwrap_load_lattice ll)
        (load_get_read_key ctx.lctx_dfg ctx.lctx_bp ctx.lctx_addr_space
          (normalize_operand ctx.lctx_dfg []) inst) = SOME [v] /\
      transformed = mk_assign_inst inst v) \/
   (?addr out vs phi_out.
      inst.inst_opcode = ctx.lctx_config.lc_load /\
      inst.inst_operands = [addr] /\ inst.inst_outputs = [out] /\
      FLOOKUP (unwrap_load_lattice ll)
        (load_get_read_key ctx.lctx_dfg ctx.lctx_bp ctx.lctx_addr_space
          (normalize_operand ctx.lctx_dfg []) inst) = SOME vs /\
      LENGTH vs > 1 /\ phi_action_lookup actions inst.inst_id = SOME phi_out /\
      transformed = mk_assign_inst inst (Var phi_out)) \/
   (?st addr value vs.
      ctx.lctx_config.lc_store = SOME st /\
      inst.inst_opcode <> ctx.lctx_config.lc_load /\ inst.inst_opcode = st /\
      inst.inst_operands = [addr; value] /\
      FLOOKUP (unwrap_load_lattice ll)
        (load_get_write_key ctx.lctx_dfg ctx.lctx_bp ctx.lctx_addr_space
          (normalize_operand ctx.lctx_dfg []) inst) = SOME vs /\
      vs <> [] /\
      EVERY (\v. case (v,value) of
        (Var _,Var _) => normalize_operand ctx.lctx_dfg [] v =
                         normalize_operand ctx.lctx_dfg [] value
        | _ => v = value) vs /\
      transformed = mk_nop_inst inst))
Proof
  Cases_on `inst.inst_opcode = INVOKE` >- simp[load_elim_inst_def] >>
  Cases_on `inst.inst_opcode = ctx.lctx_config.lc_load` >>
  simp[load_elim_inst_def] >> rpt strip_tac >>
  gvs[AllCaseEqs()]
QED

Triviality le_visit_inst_body:
  load_elim_visit_inst ctx cfg result m lbl (actions,su,dfg,insts) (n,i) =
    (actions',su',dfg',insts') ==>
  ?selected. set actions SUBSET set actions' /\ set selected SUBSET set actions' /\
    (!pa. MEM pa selected ==>
      ?recv recv'. compute_phi_action recv m cfg result
        (load_get_read_key dfg ctx.lctx_bp ctx.lctx_addr_space
          (normalize_operand dfg []) i) lbl i = SOME (pa,recv')) /\
    insts' = load_elim_inst (ctx with lctx_dfg := dfg) selected
               (df_at NONE result lbl n) i :: insts
Proof
  simp[load_elim_visit_inst_def, pairTheory.UNCURRY] >>
  rpt (BasicProvers.TOP_CASE_TAC >> fs[]) >> strip_tac >> gvs[] >>
  FIRST [qmatch_goalsub_abbrev_tac `load_elim_inst _ [pa] _ _` >> qexists_tac `[pa]`,
         qexists_tac `[]`] >> simp[SUBSET_DEF] >> gvs[markerTheory.Abbrev_def, AllCaseEqs()] >> metis_tac[]
QED

Triviality le_visit_body_list_invariant:
  (!item rest actions su live insts a s d body.
    MEM item allowed /\ P (MAP SND (item::rest) ++ pending) su live /\
    load_elim_visit_inst ctx cfg result m lbl (actions,su,live,insts) item =
      (a,s,d,body) ==>
    P (MAP SND rest ++ pending) s d /\ Q item live) ==>
  !items actions su live insts a s d body.
    EVERY (\item. MEM item allowed) items /\
    P (MAP SND items ++ pending) su live /\
    FOLDL (load_elim_visit_inst ctx cfg result m lbl)
      (actions,su,live,insts) items = (a,s,d,body) ==>
    P pending s d /\ set actions SUBSET set a /\
    ?tail. REVERSE body = REVERSE insts ++ tail /\
      LIST_REL (\(n,i) j. ?graph selected.
        Q (n,i) graph /\ set selected SUBSET set a /\
        (!pa. MEM pa selected ==>
          ?recv recv'. compute_phi_action recv m cfg result
            (load_get_read_key graph ctx.lctx_bp ctx.lctx_addr_space
              (normalize_operand graph []) i) lbl i = SOME (pa,recv')) /\
        j = load_elim_inst (ctx with lctx_dfg := graph) selected
              (df_at NONE result lbl n) i) items tail
Proof
  strip_tac >> Induct >> simp[] >> gen_tac >> PairCases_on `h` >> rpt gen_tac >>
  qabbrev_tac `next = load_elim_visit_inst ctx cfg result m lbl
    (actions,su,live,insts) (h0,h1)` >>
  PairCases_on `next` >> fs[markerTheory.Abbrev_def] >>
  qpat_x_assum `_ = load_elim_visit_inst _ _ _ _ _ _ _`
    (fn th => assume_tac (MATCH_MP le_visit_inst_body (SYM th)) >>
              assume_tac (SYM th) >> ONCE_REWRITE_TAC [SYM th]) >>
  strip_tac >>
  `P (MAP SND items ++ pending) next1 next2 /\ Q (h0,h1) live` by
    (first_x_assum (qspecl_then [`(h0,h1)`, `items`] mp_tac) >> simp[] >> metis_tac[]) >>
  qpat_x_assum `!actions su live insts a s d body. _ ==> _`
    (drule_at (Pat `FOLDL _ _ _ = _`)) >>
  simp[] >> strip_tac >> gvs[] >>
  conj_tac >- metis_tac[SUBSET_TRANS] >>
  qexistsl [`live`, `selected`] >> simp[] >> metis_tac[SUBSET_TRANS]
QED

Overload "le_visit_prefix_length"[local] = ``
  \original bb.
    case lookup_block bb.bb_label original.fn_blocks of
      NONE => 0
    | SOME orig => LENGTH bb.bb_instructions - LENGTH orig.bb_instructions
``

Overload "le_body_visits"[local] = ``
  \original bb. MAPi (\n i. (n,i))
    (DROP (le_visit_prefix_length original bb) bb.bb_instructions)``

Triviality le_visited_outputs_sublist:
  !bs. sublist
    (FLAT (MAP (\i. i.inst_outputs)
      (FLAT (MAP (\bb. MAP SND (le_body_visits original bb)) bs))))
    (FLAT (MAP (\i. i.inst_outputs) (fn_insts_blocks bs)))
Proof
  Induct >> simp[fn_insts_blocks_def, MAP_APPEND, FLAT_APPEND, sublist_refl,
                 combinTheory.o_DEF] >> fs[combinTheory.o_DEF] >>
  gen_tac >> irule sublist_append_pair >> simp[] >>
  qabbrev_tac `cut = le_visit_prefix_length original h` >>
  qspecl_then [`cut`, `h.bb_instructions`] (mp_tac o AP_TERM
    ``\xs:instruction list. FLAT (MAP (\i. i.inst_outputs) xs)``) TAKE_DROP >>
  simp[MAP_APPEND, FLAT_APPEND] >> strip_tac >>
  qpat_x_assum `_ ++ _ = _` (fn th => pure_rewrite_tac [GSYM th]) >>
  simp[sublist_append_include, sublist_refl]
QED

Theorem le_visited_outputs_distinct:
  ssa_form fn ==>
  ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs)
    (FLAT (MAP (\bb. MAP SND (le_body_visits original bb)) fn.fn_blocks))))
Proof
  pure_rewrite_tac [ssa_form_def, fn_insts_def] >>
  metis_tac[sublist_ALL_DISTINCT, le_visited_outputs_sublist]
QED

Theorem le_collected_block_bodies_invariant:
  (!bb item rest actions s live insts a s' d body.
    MEM bb fn.fn_blocks /\ MEM item (le_body_visits original bb) /\
    P (SND item::rest) s live /\
    load_elim_visit_inst ctx cfg result m bb.bb_label (actions,s,live,insts) item =
      (a,s',d,body) ==> P rest s' d /\ Q bb item live) /\
  P (FLAT (MAP (\bb. MAP SND (le_body_visits original bb)) fn.fn_blocks)) su ctx.lctx_dfg /\
  collect_phi_actions su m ctx cfg result original fn = (actions,su',blocks) ==>
  LIST_REL (\bb b.
    ?tail.
      b.bb_label = bb.bb_label /\
      b.bb_instructions = TAKE (le_visit_prefix_length original bb) bb.bb_instructions ++ tail /\
      LIST_REL (\(n,i) j. ?graph selected.
        Q bb (n,i) graph /\
        set selected SUBSET set actions /\
        (!pa. MEM pa selected ==>
          ?recv recv'. compute_phi_action recv m cfg result
            (load_get_read_key graph ctx.lctx_bp ctx.lctx_addr_space
              (normalize_operand graph []) i) bb.bb_label i = SOME (pa,recv')) /\
        j = load_elim_inst (ctx with lctx_dfg := graph) selected
              (df_at NONE result bb.bb_label n) i)
        (le_body_visits original bb) tail) fn.fn_blocks blocks
Proof
  strip_tac >>
  qpat_x_assum `collect_phi_actions _ _ _ _ _ _ _ = _` mp_tac >>
  simp[collect_phi_actions_def, pairTheory.UNCURRY] >>
  qmatch_goalsub_abbrev_tac `FOLDL advance ([],su,ctx.lctx_dfg,[]) _` >>
  qmatch_goalsub_abbrev_tac `LIST_REL related _ blocks` >>
  qabbrev_tac `pending = \bs. FLAT (MAP (\bb. MAP SND (le_body_visits original bb)) bs)` >>
  `!bs previous s graph past a s' graph' result'.
    EVERY (\bb. MEM bb fn.fn_blocks) bs /\
    P (pending bs) s graph /\
    FOLDL advance (previous,s,graph,past) bs = (a,s',graph',result') /\
    set a SUBSET set actions ==>
    set previous SUBSET set a /\
    ?out. REVERSE result' = REVERSE past ++ out /\ LIST_REL related bs out` suffices_by
    (disch_then (qspecl_then [`fn.fn_blocks`, `[]`, `su`, `ctx.lctx_dfg`, `[]`] mp_tac) >>
     qabbrev_tac `final = FOLDL advance ([],su,ctx.lctx_dfg,[]) fn.fn_blocks` >>
     PairCases_on `final` >> simp[Abbr `pending`, EVERY_MEM] >> rpt strip_tac >> gvs[]) >>
  Induct >> simp[] >> rpt gen_tac >>
  simp[Abbr `advance`, pairTheory.UNCURRY] >>
  qmatch_goalsub_abbrev_tac `REVERSE (SND (SND (SND visited)))` >>
  PairCases_on `visited` >> fs[markerTheory.Abbrev_def] >>
  strip_tac >> suspend "block"
QED

Resume le_collected_block_bodies_invariant[block]:
  rename1 `MEM bb fn.fn_blocks` >>
  qabbrev_tac `items = le_body_visits original bb` >>
  `P (MAP SND items ++ pending bs) s graph` by
    (qpat_assum `pending = _` (fn th => simp[th, Abbr `items`])) >>
  qpat_x_assum `_ = FOLDL (load_elim_visit_inst _ _ _ _ _) _ _`
    (assume_tac o SYM) >>
  mp_tac (le_visit_body_list_invariant |>
    Q.GENL [`Q`, `allowed`, `pending`, `lbl`] |>
    Q.SPECL [`Q (bb:basic_block)`, `items`, `pending (bs:basic_block list)`, `bb.bb_label`]) >>
  impl_tac
  >- (qx_genl_tac [`item`, `rest`, `acts`, `cur`, `live`, `insts`,
        `a'`, `s''`, `d`, `out_insts`] >> strip_tac >>
      qpat_assum `!bb item rest actions s live insts a s' d body. _ ==> _`
        (qspecl_then [`bb`, `item`, `MAP SND rest ++ pending bs`,
          `acts`, `cur`, `live`, `insts`, `a'`, `s''`, `d`, `out_insts`] mp_tac) >>
      fs[Abbr `items`]) >>
  disch_then (qspecl_then [`items`, `previous`, `s`, `graph`,
    `REVERSE (TAKE (le_visit_prefix_length original bb) bb.bb_instructions)`,
    `visited0`, `visited1`, `visited2`, `visited3`] mp_tac) >>
  impl_tac >- fs[EVERY_MEM, Abbr `items`] >> strip_tac >>
  qpat_x_assum `!previous s graph past a s' graph' result'. _ ==> _`
    (drule_at (Pat `FOLDL _ _ _ = _`)) >>
  simp[] >> strip_tac >> gvs[] >>
  conj_tac >- metis_tac[SUBSET_TRANS] >>
  irule LIST_REL_mono >> goal_assum (drule_at Any) >>
  rpt gen_tac >> PairCases_on `x` >> simp[] >> metis_tac[SUBSET_TRANS]
QED
Finalise le_collected_block_bodies_invariant

Theorem le_collected_block_bodies:
  collect_phi_actions su m ctx cfg result original fn = (actions,su',blocks) ==>
  LIST_REL (\bb b.
    ?tail.
      b.bb_label = bb.bb_label /\
      b.bb_instructions =
        TAKE (case lookup_block bb.bb_label original.fn_blocks of
                NONE => 0
              | SOME orig => LENGTH bb.bb_instructions - LENGTH orig.bb_instructions)
             bb.bb_instructions ++ tail /\
      LIST_REL (\(n,i) j. ?graph selected.
        set selected SUBSET set actions /\
        j = load_elim_inst (ctx with lctx_dfg := graph) selected
              (df_at NONE result bb.bb_label n) i)
        (MAPi (\n i. (n,i))
          (DROP (case lookup_block bb.bb_label original.fn_blocks of
                   NONE => 0
                 | SOME orig => LENGTH bb.bb_instructions - LENGTH orig.bb_instructions)
                bb.bb_instructions)) tail) fn.fn_blocks blocks
Proof
  mp_tac (Q.INST [`P` |-> `\is:instruction list su:ir_supply g:dfg_analysis. T`,
    `Q` |-> `\bb:basic_block item:num # instruction g:dfg_analysis. T`]
    le_collected_block_bodies_invariant) >>
  simp[] >> rpt strip_tac >> first_x_assum (drule_then assume_tac) >>
  irule LIST_REL_mono >> goal_assum (drule_at Any) >>
  qx_genl_tac [`bb`, `b`] >> BETA_TAC >> strip_tac >>
  qexists `tail` >> simp[] >>
  irule LIST_REL_mono >> goal_assum (drule_at Any) >>
  qx_genl_tac [`item`, `j`] >> PairCases_on `item` >> simp[] >>
  metis_tac[]
QED

Theorem le_collected_blocks_related:
  collect_phi_actions su m ctx cfg result original fn = (actions,su',blocks) ==>
  LIST_REL (\bb b. b.bb_label = bb.bb_label /\
    LIST_REL (\i j. i = j \/ ?graph selected ll.
      j = load_elim_inst (ctx with lctx_dfg := graph) selected ll i)
      bb.bb_instructions b.bb_instructions) fn.fn_blocks blocks
Proof
  strip_tac >> drule le_collected_block_bodies >>
  disch_then (fn th => irule LIST_REL_mono >> irule_at Any th) >>
  rpt gen_tac >> BETA_TAC >> strip_tac >> simp[] >>
  rename1 `LIST_REL _ (MAPi _ (DROP _ bb.bb_instructions)) tail` >>
  qmatch_asmsub_abbrev_tac `DROP omitted bb.bb_instructions` >>
  qabbrev_tac `prefix = TAKE omitted bb.bb_instructions` >>
  qabbrev_tac `suffix = DROP omitted bb.bb_instructions` >>
  `bb.bb_instructions = prefix ++ suffix` by simp[Abbr `prefix`, Abbr `suffix`] >>
  qpat_x_assum `bb.bb_instructions = _` (fn th => CONV_TAC (LAND_CONV (REWR_CONV th))) >>
  irule LIST_REL_APPEND_suff >> conj_tac
  >- simp[LIST_REL_EL_EQN] >>
  fs[LIST_REL_EL_EQN, LENGTH_MAPi, EL_MAPi, pairTheory.UNCURRY] >> metis_tac[]
QED
