(*
 * Remove Unused — Structural preservation (wf_function) by single pass.
 *
 * Key theorems:
 *   rusp_preserves_wf_function             — wf_function invariant survives (labels, succs, bb_wf, inst_ids)
 *   rusp_preserves_entry_label             — fn_entry_label unchanged (pass never relabels the entry block)
 *   rusp_preserves_labels                  — fn_labels unchanged (every block retains its label)
 *   rusp_preserves_fn_inst_wf              — fn_inst_wf survives (NOP is still well-formed)
 *   rusp_preserves_all                     — composite: all structural + SSA properties preserved in one step
 *
 * Also exports helpers needed by removeUnusedSsaPreservation:
 *   filter_el_original, filter_el_mono, map_inst_id_mapi_rui,
 *   rusp_preserves_ssa_form, rusp_dominates_eq, rusp_mem_inst_original
 *)

Theory removeUnusedStructProofs
Ancestors
  removeUnusedSsaProofs venomWfProps
  removeUnusedProofs removeUnusedDefs
  passSimulationDefs
  venomWf
  passSharedDefs
  venomInst
  indexedLists pointerConfinedDefs pointerConfinedProps
  list rich_list combin
  passTransform passSharedCleanupCfg

(* ===== Structural preservation: remove_unused_single_pass_with preserve ===== *)

(* Entry label unchanged: pass never relabels the entry block *)
Theorem rusp_preserves_entry_label:
  !fn. fn_entry_label (remove_unused_single_pass_with preserve fn) = fn_entry_label fn
Proof
  rw[remove_unused_single_pass_with_def, LET_THM,
     clear_nops_function_def, function_map_transform_def,
     fn_entry_label_def, entry_block_def] >>
  Cases_on `fn.fn_blocks` >> simp[] >>
  simp[clear_nops_block_def, remove_unused_block_label]
QED

(* Block labels unchanged: every block retains its label through the transform *)
Theorem rusp_preserves_labels:
  !fn. fn_labels (remove_unused_single_pass_with preserve fn) = fn_labels fn
Proof
  rw[remove_unused_single_pass_with_def, LET_THM,
     clear_nops_function_def, function_map_transform_def,
     fn_labels_def, MAP_MAP_o, combinTheory.o_DEF] >>
  irule MAP_CONG >> simp[] >>
  rpt strip_tac >>
  simp[clear_nops_block_def, remove_unused_block_label]
QED

Theorem rui_preserves_inst_id[local]:
  !live inst. (remove_unused_inst_with preserve live inst).inst_id = inst.inst_id
Proof
  rpt strip_tac >>
  qspecl_then [`live`, `inst`] strip_assume_tac
    remove_unused_inst_cases >>
  gvs[mk_nop_inst_def]
QED

Theorem rui_identity_on_terminator[local]:
  !live inst.
    is_terminator inst.inst_opcode ==>
    remove_unused_inst_with preserve live inst = inst
Proof
  rw[remove_unused_inst_with_def, is_removable_def]
QED

(* Exported: FILTER index correspondence *)
Theorem filter_el_original:
  !P l i. i < LENGTH (FILTER P l) ==>
    ?j. j < LENGTH l /\ P (EL j l) /\ EL i (FILTER P l) = EL j l
Proof
  rpt strip_tac >>
  `MEM (EL i (FILTER P l)) (FILTER P l)` by (irule EL_MEM >> simp[]) >>
  gvs[MEM_FILTER] >>
  gvs[MEM_EL] >>
  qexists_tac `n` >> simp[]
QED

(* Exported: monotone FILTER index correspondence *)
Theorem filter_el_mono:
  !P l i1 i2. i1 < i2 /\ i2 < LENGTH (FILTER P l) ==>
    ?j1 j2. j1 < j2 /\ j2 < LENGTH l /\
             P (EL j1 l) /\ P (EL j2 l) /\
             EL i1 (FILTER P l) = EL j1 l /\
             EL i2 (FILTER P l) = EL j2 l
Proof
  Induct_on `l` >> simp[] >> rpt strip_tac >>
  Cases_on `P h` >> gvs[FILTER] >>
  FIRST [
    Cases_on `i1` >> gvs[]
    >- (Cases_on `i2` >> gvs[] >>
        `n < LENGTH (FILTER P l)` by gvs[] >>
        drule_at (Pos last) filter_el_original >> strip_tac >>
        qexistsl_tac [`0`, `SUC j`] >> simp[])
    >- (Cases_on `i2` >> gvs[] >>
        `n < n' /\ n' < LENGTH (FILTER P l)` by gvs[] >>
        first_x_assum (qspecl_then [`P`, `n`, `n'`] mp_tac) >> simp[] >>
        strip_tac >>
        qexistsl_tac [`SUC j1`, `SUC j2`] >> simp[]),
    `i1 < i2 /\ i2 < LENGTH (FILTER P l)` by gvs[] >>
    first_x_assum (qspecl_then [`P`, `i1`, `i2`] mp_tac) >> simp[] >>
    strip_tac >>
    qexistsl_tac [`SUC j1`, `SUC j2`] >> simp[]]
QED

Theorem filter_last_when_last_passes[local]:
  !P l. l <> [] /\ P (LAST l) ==>
        FILTER P l <> [] /\ LAST (FILTER P l) = LAST l
Proof
  Induct_on `l` >> simp[] >> rpt strip_tac >>
  Cases_on `l` >> gvs[] >>
  Cases_on `P h` >> gvs[LAST_DEF] >>
  first_x_assum (qspec_then `P` mp_tac) >> simp[]
QED

Theorem filter_nop_preserves_only_last_terminator[local]:
  !mapped.
    mapped <> [] /\
    (!i. i < LENGTH mapped /\ is_terminator (EL i mapped).inst_opcode ==>
         i = PRE (LENGTH mapped)) ==>
    !i. i < LENGTH (FILTER (\inst. inst.inst_opcode <> NOP) mapped) /\
        is_terminator
          (EL i (FILTER (\inst. inst.inst_opcode <> NOP) mapped)).inst_opcode
    ==>
        i = PRE (LENGTH (FILTER (\inst. inst.inst_opcode <> NOP) mapped))
Proof
  rpt strip_tac >> CCONTR_TAC >>
  `i < PRE (LENGTH (FILTER (\inst. inst.inst_opcode <> NOP) mapped))` by
    gvs[] >>
  `0 < LENGTH (FILTER (\inst. inst.inst_opcode <> NOP) mapped)` by
    (Cases_on `FILTER (\inst. inst.inst_opcode <> NOP) mapped` >> gvs[]) >>
  `PRE (LENGTH (FILTER (\inst. inst.inst_opcode <> NOP) mapped)) <
   LENGTH (FILTER (\inst. inst.inst_opcode <> NOP) mapped)` by gvs[] >>
  drule_all filter_el_mono >> strip_tac >>
  `is_terminator (EL j1 mapped).inst_opcode` by metis_tac[] >>
  `j1 < LENGTH mapped` by gvs[] >>
  `j1 = PRE (LENGTH mapped)` by metis_tac[] >>
  gvs[]
QED

Theorem rui_mapi_only_last_terminator[local]:
  !lr insts.
    (!i. i < LENGTH insts /\ is_terminator (EL i insts).inst_opcode ==>
         i = PRE (LENGTH insts)) ==>
    !i. i < LENGTH (MAPi (\idx inst. remove_unused_inst_with preserve
            (lr idx) inst) insts) /\
        is_terminator (EL i (MAPi (\idx inst. remove_unused_inst_with preserve
            (lr idx) inst) insts)).inst_opcode ==>
        i = PRE (LENGTH (MAPi (\idx inst. remove_unused_inst_with preserve
            (lr idx) inst) insts))
Proof
  rpt strip_tac >> gvs[EL_MAPi, LENGTH_MAPi] >>
  qspecl_then [`lr i`, `EL i insts`] strip_assume_tac
    remove_unused_inst_cases >>
  gvs[mk_nop_inst_def, EL_MAPi, EVAL ``is_terminator NOP``]
QED

Theorem filter_rui_preserves_phi_prefix[local]:
  !lr insts.
    (!i j. i < j /\ j < LENGTH insts /\
           (EL j insts).inst_opcode = PHI ==>
           (EL i insts).inst_opcode = PHI) ==>
    !filtered. filtered = FILTER (\inst. inst.inst_opcode <> NOP)
      (MAPi (\idx inst. remove_unused_inst_with preserve (lr idx) inst) insts) ==>
    !i j. i < j /\ j < LENGTH filtered /\
          (EL j filtered).inst_opcode = PHI ==>
          (EL i filtered).inst_opcode = PHI
Proof
  rpt strip_tac >> gvs[] >>
  drule_all filter_el_mono >> strip_tac >>
  `(EL j2 (MAPi (\idx inst. remove_unused_inst_with preserve (lr idx) inst)
      insts)).inst_opcode = PHI` by metis_tac[] >>
  gvs[EL_MAPi, LENGTH_MAPi] >>
  qspecl_then [`lr j2`, `EL j2 insts`] strip_assume_tac
    remove_unused_inst_cases >>
  gvs[mk_nop_inst_def, EVAL ``NOP = PHI``] >>
  `j1 < LENGTH insts` by gvs[] >>
  `(EL j1 insts).inst_opcode = PHI` by metis_tac[] >>
  qspecl_then [`lr j1`, `EL j1 insts`] strip_assume_tac
    remove_unused_inst_cases >> gvs[mk_nop_inst_def] >>
  `MEM (EL i (FILTER (\inst. inst.inst_opcode <> NOP)
      (MAPi (\idx inst. remove_unused_inst_with preserve (lr idx) inst) insts)))
    (FILTER (\inst. inst.inst_opcode <> NOP)
      (MAPi (\idx inst. remove_unused_inst_with preserve (lr idx) inst) insts))`
    by (irule EL_MEM >> gvs[]) >>
  gvs[MEM_FILTER]
QED

Theorem rui_mapi_preserves_last[local]:
  !lr insts.
    insts <> [] /\
    is_terminator (LAST insts).inst_opcode ==>
    LAST (MAPi (\idx inst. remove_unused_inst_with preserve
            (lr idx) inst) insts) = LAST insts
Proof
  rpt strip_tac >>
  `0 < LENGTH insts` by (Cases_on `insts` >> gvs[]) >>
  `MAPi (\idx inst. remove_unused_inst_with preserve (lr idx) inst) insts <> []`
    by (Cases_on `insts` >> gvs[]) >>
  simp[LAST_EL, LENGTH_MAPi] >>
  simp[EL_MAPi] >>
  irule rui_identity_on_terminator >>
  gvs[LAST_EL]
QED

Theorem rui_filter_nonempty_last[local]:
  !lr insts.
    insts <> [] /\ is_terminator (LAST insts).inst_opcode ==>
    FILTER (\inst. inst.inst_opcode <> NOP)
      (MAPi (\idx inst. remove_unused_inst_with preserve (lr idx) inst) insts)
      <> [] /\
    LAST (FILTER (\inst. inst.inst_opcode <> NOP)
      (MAPi (\idx inst. remove_unused_inst_with preserve (lr idx) inst) insts))
      = LAST insts
Proof
  rpt gen_tac >> strip_tac >>
  `LAST (MAPi (\idx inst. remove_unused_inst_with preserve (lr idx) inst) insts)
    = LAST insts` by (irule rui_mapi_preserves_last >> simp[]) >>
  `MAPi (\idx inst. remove_unused_inst_with preserve (lr idx) inst) insts <> []`
    by (Cases_on `insts` >> gvs[]) >>
  qpat_assum `LAST (MAPi _ insts) = LAST insts` (SUBST1_TAC o SYM) >>
  irule filter_last_when_last_passes >>
  gvs[] >> CCONTR_TAC >> gvs[EVAL ``is_terminator NOP``]
QED

Theorem filter_rui_bb_wf[local]:
  !lr insts.
    insts <> [] /\
    is_terminator (LAST insts).inst_opcode /\
    (!i. i < LENGTH insts /\ is_terminator (EL i insts).inst_opcode ==>
         i = PRE (LENGTH insts)) /\
    (!i j. i < j /\ j < LENGTH insts /\
           (EL j insts).inst_opcode = PHI ==>
           (EL i insts).inst_opcode = PHI) ==>
    !result. result = FILTER (\inst. inst.inst_opcode <> NOP)
      (MAPi (\idx inst. remove_unused_inst_with preserve (lr idx) inst) insts) ==>
    result <> [] /\
    is_terminator (LAST result).inst_opcode /\
    (!i. i < LENGTH result /\ is_terminator (EL i result).inst_opcode ==>
         i = PRE (LENGTH result)) /\
    (!i j. i < j /\ j < LENGTH result /\
           (EL j result).inst_opcode = PHI ==>
           (EL i result).inst_opcode = PHI)
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> disch_then SUBST1_TAC >> simp[] >>
  mp_tac (Q.SPECL [`lr`, `insts`] rui_filter_nonempty_last) >>
  simp[] >> strip_tac >>
  conj_tac
  >- (match_mp_tac filter_nop_preserves_only_last_terminator >> conj_tac
      >- (simp[LENGTH_NIL, LENGTH_MAPi] >> Cases_on `insts` >> gvs[])
      >- (match_mp_tac rui_mapi_only_last_terminator >> simp[]))
  >- (mp_tac (SRULE [] (Q.SPECL [`lr`, `insts`]
        filter_rui_preserves_phi_prefix)) >>
      simp[] >> disch_then match_mp_tac >> metis_tac[])
QED

Theorem bb_wf_preserved[local]:
  !lr bb.
    bb_well_formed bb ==>
    bb_well_formed
      (clear_nops_block (remove_unused_block_with preserve lr bb))
Proof
  rpt strip_tac >> fs[bb_well_formed_def] >>
  simp[clear_nops_block_def, remove_unused_block_with_def, LET_THM,
       bb_well_formed_def] >>
  mp_tac (SRULE [] (Q.SPECL [`\idx. live_after_at lr bb.bb_label idx
      (LENGTH bb.bb_instructions)`, `bb.bb_instructions`]
    filter_rui_bb_wf)) >>
  disch_then irule >> metis_tac[]
QED

Theorem rusp_preserves_bb_succs[local]:
  !lr bb.
    bb_well_formed bb ==>
    bb_succs (clear_nops_block (remove_unused_block_with preserve lr bb)) =
    bb_succs bb
Proof
  rw[bb_succs_def, bb_well_formed_def,
     clear_nops_block_def, remove_unused_block_with_def, LET_THM] >>
  mp_tac (Q.SPECL [`\idx. live_after_at lr bb.bb_label idx
    (LENGTH bb.bb_instructions)`, `bb.bb_instructions`]
    rui_filter_nonempty_last) >>
  simp[] >> strip_tac >>
  Cases_on `bb.bb_instructions` >> gvs[] >>
  Cases_on `FILTER (\inst. inst.inst_opcode <> NOP)
    (MAPi (\idx inst. remove_unused_inst_with preserve
      (live_after_at lr bb.bb_label idx (LENGTH (h::t)))
      inst) (h::t))` >> gvs[]
QED

Theorem rusp_preserves_fn_succs_closed[local]:
  !fn. wf_function fn ==>
       fn_succs_closed (remove_unused_single_pass_with preserve fn)
Proof
  rw[fn_succs_closed_def, remove_unused_single_pass_with_def, LET_THM,
     clear_nops_function_def, function_map_transform_def,
     MEM_MAP, fn_labels_def, MAP_MAP_o] >>
  rpt strip_tac >> gvs[] >>
  fs[wf_function_def, fn_succs_closed_def] >>
  `bb_well_formed y` by metis_tac[] >>
  `bb_succs (clear_nops_block
      (remove_unused_block_with preserve
        (protect_liveness fn (remove_unused_phi_vars fn) (liveness_analyze fn))
        y)) =
   bb_succs y` by
    (irule rusp_preserves_bb_succs >> simp[]) >>
  `MEM succ (bb_succs y)` by gvs[] >>
  `MEM succ (fn_labels fn)` by metis_tac[] >>
  gvs[fn_labels_def, MEM_MAP] >>
  qexists_tac `bb` >> gvs[clear_nops_block_def, remove_unused_block_label]
QED

Theorem all_distinct_flat_sublist[local]:
  !(f:'a -> 'b list) g l.
    ALL_DISTINCT (FLAT (MAP f l)) /\
    (!x. MEM x l ==> sublist (g x) (f x)) ==>
    ALL_DISTINCT (FLAT (MAP g l))
Proof
  gen_tac >> gen_tac >> Induct >> simp[] >>
  rpt strip_tac >>
  fs[ALL_DISTINCT_APPEND] >> rpt conj_tac >>
  FIRST [
    irule sublist_ALL_DISTINCT >> qexists_tac `f h` >> metis_tac[],
    rpt strip_tac >>
    `sublist (g h) (f h)` by metis_tac[] >>
    fs[MEM_FLAT, MEM_MAP] >> gvs[] >>
    `MEM e (f h)` by metis_tac[sublist_mem] >>
    `MEM e (f y)` by metis_tac[sublist_mem] >>
    metis_tac[],
    first_x_assum irule >> metis_tac[]]
QED

(* Exported: MAPi rui preserves inst_id *)
Theorem map_inst_id_mapi_rui:
  !lr lbl n insts.
    MAP (\i. i.inst_id)
      (MAPi (\idx inst. remove_unused_inst_with preserve
        (live_after_at lr lbl idx n) inst) insts) =
    MAP (\i. i.inst_id) insts
Proof
  Induct_on `insts` >>
  simp[MAPi_def, rui_preserves_inst_id, combinTheory.o_DEF] >>
  simp[SF ETA_ss]
QED

Theorem rusp_block_inst_ids_sublist[local]:
  !lr bb.
    sublist (MAP (\i. i.inst_id)
               (clear_nops_block (remove_unused_block_with preserve lr bb)).bb_instructions)
            (MAP (\i. i.inst_id) bb.bb_instructions)
Proof
  rw[clear_nops_block_def, remove_unused_block_with_def, LET_THM] >>
  irule sublist_trans >>
  qexists_tac `MAP (\i. i.inst_id)
    (MAPi (\idx inst. remove_unused_inst_with preserve
      (live_after_at lr bb.bb_label idx (LENGTH bb.bb_instructions))
      inst) bb.bb_instructions)` >>
  conj_tac
  >- (irule MAP_SUBLIST >> simp[FILTER_sublist])
  >- simp[map_inst_id_mapi_rui, sublist_refl]
QED

Theorem rusp_preserves_fn_inst_ids_distinct[local]:
  !fn. fn_inst_ids_distinct fn ==>
       fn_inst_ids_distinct (remove_unused_single_pass_with preserve fn)
Proof
  rw[fn_inst_ids_distinct_def, remove_unused_single_pass_with_def, LET_THM,
     clear_nops_function_def, function_map_transform_def, MAP_MAP_o] >>
  irule all_distinct_flat_sublist >>
  qexists_tac `\bb. MAP (\i. i.inst_id) bb.bb_instructions` >>
  simp[] >> rpt strip_tac >>
  simp[rusp_block_inst_ids_sublist]
QED

Theorem rusp_preserves_fn_has_entry[local]:
  !fn. fn_has_entry fn ==> fn_has_entry (remove_unused_single_pass_with preserve fn)
Proof
  rpt strip_tac >>
  gvs[fn_has_entry_def, remove_unused_single_pass_with_def, LET_THM,
      clear_nops_function_def, function_map_transform_def] >>
  Cases_on `fn.fn_blocks` >> gvs[]
QED

Theorem rusp_preserves_blocks_wf[local]:
  !fn bb.
    (!bb. MEM bb fn.fn_blocks ==> bb_well_formed bb) /\
    MEM bb (remove_unused_single_pass_with preserve fn).fn_blocks ==>
    bb_well_formed bb
Proof
  rpt strip_tac >>
  gvs[remove_unused_single_pass_with_def, LET_THM,
      clear_nops_function_def, function_map_transform_def, MEM_MAP] >>
  rpt strip_tac >> gvs[] >>
  irule bb_wf_preserved >> metis_tac[]
QED

Theorem rusp_preserves_wf_function:
  !fn. wf_function fn ==> wf_function (remove_unused_single_pass_with preserve fn)
Proof
  metis_tac[wf_function_def, rusp_preserves_labels,
            rusp_preserves_fn_has_entry, rusp_preserves_blocks_wf,
            rusp_preserves_fn_succs_closed, rusp_preserves_fn_inst_ids_distinct]
QED

Theorem flat_map_flat_map[local]:
  !(f:'b -> 'c list) (g:'a -> 'b list) l.
    FLAT (MAP f (FLAT (MAP g l))) =
    FLAT (MAP (\x. FLAT (MAP f (g x))) l)
Proof
  gen_tac >> gen_tac >> Induct >> simp[]
QED

Theorem flat_map_sublist[local]:
  !(f:'a -> 'b list) l1 l2.
    sublist l1 l2 ==> sublist (FLAT (MAP f l1)) (FLAT (MAP f l2))
Proof
  gen_tac >> ho_match_mp_tac sublist_induct >>
  simp[sublist_nil] >> rpt strip_tac
  >- simp[GSYM sublist_prefix]
  >- simp[sublist_append_include]
QED

Theorem filter_mapi_sublist[local]:
  !P (l:'a list) f.
    (!i. i < LENGTH l ==> f i (EL i l) = EL i l \/ ~P (f i (EL i l))) ==>
    sublist (FILTER P (MAPi f l)) l
Proof
  gen_tac >> Induct >- simp[sublist_refl] >>
  simp[MAPi_def, combinTheory.o_DEF] >> rpt strip_tac >>
  `sublist (FILTER P (MAPi (\i. f (SUC i)) l)) l` by
    (first_x_assum irule >> rpt strip_tac >>
     first_x_assum (qspec_then `SUC i` mp_tac) >> simp[EL]) >>
  `f 0 h = h \/ ~P (f 0 h)` by
    (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  Cases_on `f 0 h = h` >> gvs[]
  >- (Cases_on `P h` >> simp[]
      >- simp[GSYM sublist_cons]
      >- (irule sublist_cons_include >> simp[])) >>
  simp[] >> irule sublist_cons_include >> simp[]
QED

Theorem rusp_block_insts_sublist:
  !lr bb.
    sublist
      (clear_nops_block (remove_unused_block_with preserve lr bb)).bb_instructions
      bb.bb_instructions
Proof
  rw[clear_nops_block_def, remove_unused_block_with_def, LET_THM] >>
  irule filter_mapi_sublist >>
  rpt strip_tac >>
  qspecl_then [`live_after_at lr bb.bb_label i (LENGTH bb.bb_instructions)`,
               `EL i bb.bb_instructions`]
    strip_assume_tac remove_unused_inst_cases >>
  gvs[mk_nop_inst_def]
QED

(* Exported *)
Theorem rusp_preserves_ssa_form:
  !fn. ssa_form fn ==>
       ssa_form (remove_unused_single_pass_with preserve fn)
Proof
  rw[ssa_form_def, fn_insts_def, fn_insts_blocks_flat,
     remove_unused_single_pass_with_def, LET_THM,
     clear_nops_function_def, function_map_transform_def] >>
  `!bbs. FLAT (MAP (\i:instruction. i.inst_outputs)
     (FLAT (MAP (\bb:basic_block. bb.bb_instructions) bbs))) =
   FLAT (MAP (\bb. FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions))
     bbs)` by simp[flat_map_flat_map] >>
  fs[] >> pop_assum kall_tac >>
  simp[MAP_MAP_o, combinTheory.o_DEF] >>
  irule all_distinct_flat_sublist >>
  qexists_tac `\bb. FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions)` >>
  simp[] >> rpt strip_tac >>
  match_mp_tac flat_map_sublist >>
  simp[rusp_block_insts_sublist]
QED

Theorem rusp_cfg_edge_eq:
  !fn. wf_function fn ==>
       fn_cfg_edge (remove_unused_single_pass_with preserve fn) = fn_cfg_edge fn
Proof
  rw[FUN_EQ_THM, fn_cfg_edge_def, remove_unused_single_pass_with_def, LET_THM,
     clear_nops_function_def, function_map_transform_def, MEM_MAP,
     PULL_EXISTS] >>
  rpt gen_tac >> eq_tac >> strip_tac >> gvs[] >|
  [rename1 `MEM bk _.fn_blocks`,
   rename1 `MEM bk _.fn_blocks`] >>
  qexists_tac `bk` >>
  `bb_well_formed bk` by gvs[wf_function_def] >>
  gvs[clear_nops_block_def, remove_unused_block_label,
      rusp_preserves_bb_succs]
QED

Theorem rusp_reachable_eq[local]:
  !fn. wf_function fn ==>
       fn_reachable (remove_unused_single_pass_with preserve fn) = fn_reachable fn
Proof
  rpt strip_tac >>
  simp[FUN_EQ_THM, fn_reachable_def, rusp_preserves_entry_label] >>
  `fn_cfg_edge (remove_unused_single_pass_with preserve fn) = fn_cfg_edge fn` by
    metis_tac[rusp_cfg_edge_eq] >>
  simp[]
QED

(* Exported *)
Theorem rusp_dominates_eq:
  !fn. wf_function fn ==>
       fn_dominates (remove_unused_single_pass_with preserve fn) = fn_dominates fn
Proof
  rpt strip_tac >>
  `fn_cfg_edge (remove_unused_single_pass_with preserve fn) = fn_cfg_edge fn` by
    metis_tac[rusp_cfg_edge_eq] >>
  `!path. is_fn_path (remove_unused_single_pass_with preserve fn) path <=>
          is_fn_path fn path` by
    (Induct >> simp[is_fn_path_def] >>
     Cases_on `path` >> gvs[is_fn_path_def]) >>
  simp[FUN_EQ_THM, fn_dominates_def, rusp_preserves_entry_label] >>
  metis_tac[rusp_reachable_eq]
QED

(* Exported *)
Theorem rusp_block_image[local]:
  !fn bb.
    MEM bb fn.fn_blocks ==>
    ?bb'. MEM bb' (remove_unused_single_pass_with preserve fn).fn_blocks /\
          bb'.bb_label = bb.bb_label
Proof
  rw[remove_unused_single_pass_with_def, LET_THM,
     clear_nops_function_def, function_map_transform_def, MEM_MAP] >>
  qexists_tac `clear_nops_block
    (remove_unused_block_with preserve
      (protect_liveness fn (remove_unused_phi_vars fn) (liveness_analyze fn))
      bb)` >>
  simp[clear_nops_block_def, remove_unused_block_label] >>
  qexists_tac `remove_unused_block_with preserve
    (protect_liveness fn (remove_unused_phi_vars fn) (liveness_analyze fn))
    bb` >> simp[] >>
  qexists_tac `bb` >> simp[]
QED

Theorem rusp_mem_inst_original:
  !fn bb' inst.
    MEM bb' (remove_unused_single_pass_with preserve fn).fn_blocks /\
    MEM inst bb'.bb_instructions ==>
    ?bb. MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
         bb'.bb_label = bb.bb_label
Proof
  rw[remove_unused_single_pass_with_def, LET_THM,
     clear_nops_function_def, function_map_transform_def, MEM_MAP] >>
  rename1 `MEM bk _.fn_blocks` >> qexists_tac `bk` >>
  simp[clear_nops_block_def, remove_unused_block_label] >>
  gvs[clear_nops_block_def, remove_unused_block_with_def, LET_THM,
      MEM_FILTER, MEM_MAPi] >>
  qspecl_then [`live_after_at
    (protect_liveness fn (remove_unused_phi_vars fn) (liveness_analyze fn))
    bk.bb_label idx (LENGTH bk.bb_instructions)`,
    `EL idx bk.bb_instructions`] strip_assume_tac
    remove_unused_inst_cases >>
  gvs[mk_nop_inst_def] >>
  metis_tac[MEM_EL]
QED

(* ===== SSA preservation by remove_unused_single_pass_with preserve ===== *)

(* FILTER preserves relative order of surviving elements (forward direction). *)
Theorem filter_preserves_el_order[local]:
  !P l i j. i < j /\ j < LENGTH l /\ P (EL i l) /\ P (EL j l) ==>
    ?i' j'. i' < j' /\ j' < LENGTH (FILTER P l) /\
            EL i' (FILTER P l) = EL i l /\
            EL j' (FILTER P l) = EL j l
Proof
  gen_tac >> Induct_on `l` >> simp[] >> rpt strip_tac >>
  Cases_on `i` >> Cases_on `j` >> gvs[]
  >- (Cases_on `P h` >> gvs[] >>
      `MEM (EL n l) (FILTER P l)` by (simp[MEM_FILTER, MEM_EL] >> metis_tac[]) >>
      gvs[MEM_EL] >> qexistsl_tac [`0`, `SUC n'`] >> simp[])
  >- (first_x_assum (qspecl_then [`n`, `n'`] mp_tac) >> simp[] >>
      strip_tac >>
      Cases_on `P h` >> gvs[]
      >- (qexistsl_tac [`SUC i'`, `SUC j'`] >> simp[])
      >- (qexistsl_tac [`i'`, `j'`] >> simp[]))
QED

(* NOP instructions in the result have empty outputs.
   This is implied by fn_inst_wf (inst_wf requires NOP outputs = []).
   Kept as internal helper for proof convenience. *)
Definition nop_outputs_empty_def:
  nop_outputs_empty func <=>
  !bb inst. MEM bb func.fn_blocks /\ MEM inst bb.bb_instructions /\
            inst.inst_opcode = NOP ==> inst.inst_outputs = []
End

Theorem rusp_nop_outputs_empty[local]:
  !func. nop_outputs_empty (remove_unused_single_pass_with preserve func)
Proof
  rw[nop_outputs_empty_def] >> rpt strip_tac >>
  gvs[remove_unused_single_pass_with_def, LET_THM,
      clear_nops_function_def, function_map_transform_def, MEM_MAP,
      clear_nops_block_def] >>
  gvs[MEM_FILTER]
QED

(* Key contrapositive: if a variable's output is NOT in single_pass_nop_outputs preserve,
   then rui at that variable's defining position returns the instruction unchanged. *)
Theorem rui_identity_when_output_not_nopd[local]:
  !func bb k v.
    MEM bb func.fn_blocks /\ k < LENGTH bb.bb_instructions /\
    MEM v (EL k bb.bb_instructions).inst_outputs /\
    v NOTIN single_pass_nop_outputs preserve func ==>
    remove_unused_inst_with preserve
      (live_after_at
        (protect_liveness func (remove_unused_phi_vars func)
          (liveness_analyze func))
        bb.bb_label k (LENGTH bb.bb_instructions))
      (EL k bb.bb_instructions) = EL k bb.bb_instructions
Proof
  rpt strip_tac >> CCONTR_TAC >>
  qspecl_then
    [`live_after_at
        (protect_liveness func (remove_unused_phi_vars func)
          (liveness_analyze func))
        bb.bb_label k (LENGTH bb.bb_instructions)`,
     `EL k bb.bb_instructions`] strip_assume_tac
    remove_unused_inst_cases >> gvs[] >>
  qpat_x_assum `v NOTIN _` mp_tac >>
  simp[single_pass_nop_outputs_def, LET_THM,
       pred_setTheory.IN_BIGUNION, PULL_EXISTS, MEM_MAP] >>
  qexists_tac `bb` >> simp[] >>
  simp[block_nop_outputs_def, LET_THM] >>
  simp[MEM_FLAT, MEM_MAPi, PULL_EXISTS] >>
  qexists_tac `k` >> simp[] >>
  gvs[remove_unused_inst_with_def] >>
  Cases_on `is_removable (EL k bb.bb_instructions)` >> gvs[mk_nop_inst_def] >>
  rpt IF_CASES_TAC >> gvs[] >>
  qpat_x_assum `(if _ then _ else _) = _` mp_tac >>
  rpt IF_CASES_TAC >> gvs[] >>
  gvs[listTheory.EXISTS_MEM, listTheory.EVERY_MEM]
QED

(* Helper: instruction with a used output variable survives in rusp block *)
Theorem inst_with_used_var_survives[local]:
  !func ob k v.
    MEM ob func.fn_blocks /\ k < LENGTH ob.bb_instructions /\
    MEM v (EL k ob.bb_instructions).inst_outputs /\
    v NOTIN single_pass_nop_outputs preserve func /\
    (EL k ob.bb_instructions).inst_opcode <> NOP ==>
    ?bk. MEM bk (remove_unused_single_pass_with preserve func).fn_blocks /\
         MEM (EL k ob.bb_instructions) bk.bb_instructions /\
         bk.bb_label = ob.bb_label
Proof
  rw[remove_unused_single_pass_with_def, LET_THM,
     clear_nops_function_def, function_map_transform_def, MEM_MAP,
     clear_nops_block_def, remove_unused_block_with_def] >>
  rpt strip_tac >>
  drule_all rui_identity_when_output_not_nopd >> strip_tac >>
  qexists_tac `ob with bb_instructions :=
    FILTER (\i. i.inst_opcode <> NOP)
      (MAPi (\idx i. remove_unused_inst_with preserve
        (live_after_at
          (protect_liveness func (remove_unused_phi_vars func)
            (liveness_analyze func))
          ob.bb_label idx (LENGTH ob.bb_instructions)) i)
      ob.bb_instructions)` >>
  simp[MEM_FILTER, MEM_MAPi] >>
  conj_tac >- (
    qexists_tac `ob with bb_instructions :=
      MAPi (\idx i. remove_unused_inst_with preserve
        (live_after_at
          (protect_liveness func (remove_unused_phi_vars func)
            (liveness_analyze func))
          ob.bb_label idx (LENGTH ob.bb_instructions)) i)
      ob.bb_instructions` >>
    simp[] >> qexists_tac `ob` >> simp[]
  ) >>
  qexists_tac `k` >> simp[EL_MAPi]
QED

(* If ALL_DISTINCT (MAP f l) then f is injective on MEM elements *)
Theorem all_distinct_map_inj_mem[local]:
  !f l x y. ALL_DISTINCT (MAP f l) /\ MEM x l /\ MEM y l /\ (f x = f y)
    ==> (x = y)
Proof
  metis_tac[MEM_EL, EL_MAP, ALL_DISTINCT_EL_IMP, LENGTH_MAP]
QED

Theorem phi_pairs_mem_var_rusp[local]:
  !ops l v. MEM (l,v) (phi_pairs ops) ==> MEM (Var v) ops
Proof
  ho_match_mp_tac phi_pairs_ind >> rw[phi_pairs_def] >> gvs[] >> metis_tac[]
QED

(* def_dominates_uses survives: surviving definitions still dominate their uses *)
Theorem rusp_preserves_def_dominates_uses[local]:
  !func.
    wf_function func /\ wf_ssa func /\ ssa_form func /\
    nop_outputs_empty func ==>
    def_dominates_uses (remove_unused_single_pass_with preserve func)
Proof
  rpt strip_tac >>
  simp[def_dominates_uses_def] >> rpt strip_tac >>
  rename1 `MEM bb' (remove_unused_single_pass_with preserve _).fn_blocks` >>
  drule_all rusp_mem_inst_original >> strip_tac >>
  rename1 `MEM bb_orig func.fn_blocks` >>
  (`def_dominates_uses func` by gvs[wf_ssa_def]) >>
  pop_assum (mp_tac o SRULE [def_dominates_uses_def]) >>
  disch_then (qspecl_then [`bb_orig`, `inst`] mp_tac) >>
  Cases_on `inst.inst_opcode = PHI`
  >- (
    simp[] >> strip_tac >>
    fs[phi_edge_uses_wf_def] >> conj_tac
    >- (`fn_cfg_edge (remove_unused_single_pass_with preserve func) = fn_cfg_edge func` by
          metis_tac[rusp_cfg_edge_eq] >> gvs[])
    >- (rpt strip_tac >>
        qpat_x_assum `!pred v. MEM (pred,v) _ ==> _`
          (qspecl_then [`pred`, `v`] mp_tac) >> simp[] >>
        strip_tac >>
        rename1 `MEM pred_orig func.fn_blocks` >>
            rename1 `def_available_at func pred_orig NONE v` >>
            drule rusp_block_image >>
            disch_then (qspec_then `preserve` strip_assume_tac) >>
            rename1 `MEM pred_new (remove_unused_single_pass_with preserve func).fn_blocks` >>
            qexists_tac `pred_new` >> simp[] >>
            conj_tac >- metis_tac[rusp_cfg_edge_eq] >>
            fs[def_available_at_def] >>
            rename1 `MEM def_bb func.fn_blocks` >>
            rename1 `MEM def_inst def_bb.bb_instructions` >>
            `v NOTIN single_pass_nop_outputs preserve func` by (
              CCONTR_TAC >> gvs[GSYM pred_setTheory.IN_COMPL] >>
              metis_tac[nop_output_not_used_as_operand,
                        phi_pairs_mem_var_rusp]) >>
            `def_inst.inst_opcode <> NOP` by (
              CCONTR_TAC >> gvs[nop_outputs_empty_def] >> res_tac >>
              gvs[MEM]) >>
            `?k_def. k_def < LENGTH def_bb.bb_instructions /\
                     def_inst = EL k_def def_bb.bb_instructions` by
              metis_tac[MEM_EL] >>
            qspecl_then [`func`, `def_bb`, `k_def`, `v`] mp_tac
              inst_with_used_var_survives >>
            impl_tac >- gvs[] >> strip_tac >>
            rename1 `MEM def_new
              (remove_unused_single_pass_with preserve func).fn_blocks` >>
            qexistsl_tac [`def_new`, `def_inst`] >> simp[] >>
            `fn_dominates (remove_unused_single_pass_with preserve func) =
             fn_dominates func` by metis_tac[rusp_dominates_eq] >>
            gvs[])) >>
  simp[] >> rpt strip_tac >>
  qpat_x_assum `!w. MEM (Var w) inst.inst_operands ==> _`
    (qspec_then `v` mp_tac) >>
  simp[def_available_at_def] >> strip_tac >>
  rename1 `MEM def_bb func.fn_blocks` >>
  rename1 `MEM def_inst def_bb.bb_instructions` >>
  (`def_inst.inst_opcode <> NOP` by (
    CCONTR_TAC >> gvs[nop_outputs_empty_def] >> res_tac >> gvs[MEM])) >>
  (`v NOTIN single_pass_nop_outputs preserve func` by (
    CCONTR_TAC >> gvs[GSYM pred_setTheory.IN_COMPL] >>
    metis_tac[nop_output_not_used_as_operand])) >>
  (`?k_def. k_def < LENGTH def_bb.bb_instructions /\
    (def_inst = EL k_def def_bb.bb_instructions)` by metis_tac[MEM_EL]) >>
  qspecl_then [`func`, `def_bb`, `k_def`, `v`] mp_tac
    inst_with_used_var_survives >>
  (impl_tac >- gvs[]) >> strip_tac >>
  rename1 `MEM bk (remove_unused_single_pass_with preserve func).fn_blocks` >>
  qexistsl_tac [`bk`, `def_inst`] >> simp[] >>
  conj_tac >- (
    (`fn_dominates (remove_unused_single_pass_with preserve func) = fn_dominates func` by
      (irule rusp_dominates_eq >> gvs[])) >> gvs[]) >>
  strip_tac >>
  (`ALL_DISTINCT (MAP (\b. b.bb_label) func.fn_blocks)` by
    gvs[wf_function_def, fn_labels_def]) >>
  `wf_function (remove_unused_single_pass_with preserve func)` by
    (irule rusp_preserves_wf_function >> gvs[]) >>
  (`def_bb = bb_orig` by (
    gvs[wf_function_def, fn_labels_def] >>
    metis_tac[all_distinct_map_inj_mem])) >>
  `bk = bb'` by (
    gvs[wf_function_def, fn_labels_def] >>
    metis_tac[all_distinct_map_inj_mem]) >>
  gvs[] >>
  (`bb'.bb_instructions = FILTER (\i. i.inst_opcode <> NOP)
    (MAPi (\idx i. remove_unused_inst_with preserve
      (live_after_at
        (protect_liveness func (remove_unused_phi_vars func)
          (liveness_analyze func))
        bb_orig.bb_label idx (LENGTH bb_orig.bb_instructions)) i)
    bb_orig.bb_instructions)` by (
    gvs[remove_unused_single_pass_with_def, LET_THM,
        clear_nops_function_def, function_map_transform_def, MEM_MAP,
        clear_nops_block_def, remove_unused_block_with_def] >>
    metis_tac[all_distinct_map_inj_mem])) >>
  qabbrev_tac `mapi_list = MAPi (\idx i. remove_unused_inst_with preserve
    (live_after_at
      (protect_liveness func (remove_unused_phi_vars func)
        (liveness_analyze func))
      bb_orig.bb_label idx (LENGTH bb_orig.bb_instructions)) i)
    bb_orig.bb_instructions` >>
  (`EL k_def mapi_list = EL k_def bb_orig.bb_instructions` by (
    simp[Abbr `mapi_list`, EL_MAPi] >>
    qspecl_then [`func`, `bb_orig`, `k_def`, `v`] mp_tac
      rui_identity_when_output_not_nopd >>
    simp[])) >>
  (`ALL_DISTINCT (MAP (\i. i.inst_id) bb_orig.bb_instructions)` by (
    qspecl_then [`\bb. MAP (\i. i.inst_id) bb.bb_instructions`,
      `func.fn_blocks`, `bb_orig`]
      (mp_tac o SRULE []) all_distinct_flat_map_member >>
    gvs[wf_function_def, fn_inst_ids_distinct_def])) >>
  (`MAP (\i. i.inst_id) mapi_list =
    MAP (\i. i.inst_id) bb_orig.bb_instructions` by
    simp[Abbr `mapi_list`, map_inst_id_mapi_rui]) >>
  (`k_def = i` by (
    `i < LENGTH bb_orig.bb_instructions` by simp[] >>
    qspecl_then [`MAP (\i. i.inst_id) bb_orig.bb_instructions`, `k_def`, `i`]
      mp_tac ALL_DISTINCT_EL_IMP >>
    simp[EL_MAP])) >>
  pop_assum (fn th => SUBST_ALL_TAC th) >>
  (`MEM (EL j bb_orig.bb_instructions) mapi_list` by
    fs[MEM_FILTER]) >>
  pop_assum (strip_assume_tac o SRULE [MEM_EL]) >>
  rename1 `m < LENGTH mapi_list` >>
  (`m = j` by (
    `LENGTH mapi_list = LENGTH bb_orig.bb_instructions`
      by simp[Abbr `mapi_list`, LENGTH_MAPi] >>
    `(EL m mapi_list).inst_id = (EL m bb_orig.bb_instructions).inst_id` by (
      qpat_x_assum `MAP _ mapi_list = MAP _ _`
        (fn th => ASSUME_TAC (Q.AP_TERM `\l. EL m l` th)) >>
      gvs[EL_MAP]) >>
    qspecl_then [`MAP (\i. i.inst_id) bb_orig.bb_instructions`, `m`, `j`]
      mp_tac ALL_DISTINCT_EL_IMP >>
    simp[EL_MAP, LENGTH_MAP] >> gvs[])) >>
  (`EL j mapi_list = EL j bb_orig.bb_instructions` by gvs[]) >>
  (`(EL i mapi_list).inst_opcode <> NOP` by fs[]) >>
  (`(EL j mapi_list).inst_opcode <> NOP` by fs[MEM_FILTER]) >>
  (`i < LENGTH mapi_list /\ j < LENGTH mapi_list` by
    simp[Abbr `mapi_list`, LENGTH_MAPi]) >>
  qspecl_then [`\inst. inst.inst_opcode <> NOP`, `mapi_list`, `i`, `j`]
    mp_tac filter_preserves_el_order >>
  (impl_tac >- simp[]) >> strip_tac >>
  qexistsl_tac [`i'`, `j'`] >> fs[]
QED

(* wf_ssa survives: both ssa_form and def_dominates_uses are preserved *)
Theorem rusp_preserves_wf_ssa[local]:
  !fn. wf_function fn /\ wf_ssa fn /\ ssa_form fn /\
       nop_outputs_empty fn ==>
       wf_ssa (remove_unused_single_pass_with preserve fn)
Proof
  rpt strip_tac >> simp[wf_ssa_def] >> rpt conj_tac
  >- metis_tac[rusp_preserves_ssa_form, wf_ssa_def]
  >- metis_tac[rusp_preserves_def_dominates_uses]
QED

Theorem remove_unused_single_pass_with_every:
  !preserve property fn.
    EVERY property (fn_insts fn) ==>
    EVERY property (fn_insts (remove_unused_single_pass_with preserve fn))
Proof
  simp[EVERY_MEM] >>
  metis_tac[venomFnInstsProofsTheory.fn_insts_mem_block,
            rusp_mem_inst_original, venomFnInstsProofsTheory.MEM_fn_insts]
QED

Theorem rusp_preserves_fn_inst_wf:
  !fn. fn_inst_wf fn ==> fn_inst_wf (remove_unused_single_pass_with preserve fn)
Proof
  `!func. fn_inst_wf func <=> EVERY inst_wf (fn_insts func)` by
    (simp[fn_inst_wf_def, EVERY_MEM] >>
     metis_tac[venomFnInstsProofsTheory.fn_insts_mem_block,
               venomFnInstsProofsTheory.MEM_fn_insts]) >>
  pop_assum (fn th => simp[th, remove_unused_single_pass_with_every])
QED

(* Forward preservation: all structural + SSA properties are preserved
   by remove_unused_single_pass_with preserve in one step *)
Theorem rusp_preserves_all:
  !fn.
    wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
    ssa_form fn /\ nop_outputs_empty fn ==>
    wf_function (remove_unused_single_pass_with preserve fn) /\
    fn_inst_wf (remove_unused_single_pass_with preserve fn) /\
    wf_ssa (remove_unused_single_pass_with preserve fn) /\
    ssa_form (remove_unused_single_pass_with preserve fn) /\
    nop_outputs_empty (remove_unused_single_pass_with preserve fn)
Proof
  gen_tac >> strip_tac >>
  simp[rusp_preserves_wf_function, rusp_preserves_fn_inst_wf,
       rusp_preserves_wf_ssa, rusp_preserves_ssa_form,
       rusp_nop_outputs_empty]
QED


Theorem remove_unused_single_pass_with_cong:
  !p1 p2 fn.
    EVERY (\i. p1 i.inst_opcode = p2 i.inst_opcode) (fn_insts fn) ==>
    remove_unused_single_pass_with p1 fn = remove_unused_single_pass_with p2 fn
Proof
  rpt gen_tac >>
  simp[EVERY_MEM, fn_insts_def, fn_insts_blocks_flat, MEM_FLAT, MEM_MAP,
       PULL_EXISTS] >>
  strip_tac >>
  simp[remove_unused_single_pass_with_def, LET_THM, function_map_transform_def] >>
  AP_TERM_TAC >>
  simp[ir_function_component_equality] >>
  irule MAP_CONG >> simp[] >> rpt strip_tac >>
  simp[remove_unused_block_with_def, LET_THM, basic_block_component_equality] >>
  irule MAPi_CONG >> simp[] >> rpt strip_tac >>
  rename1 `MEM inst bb.bb_instructions` >>
  `p1 inst.inst_opcode = p2 inst.inst_opcode` by metis_tac[] >>
  simp[remove_unused_inst_with_def]
QED

val erase_inst = ``\inst i. if i = inst then mk_nop_inst inst else i``;
val kept_inst = ``\inst i. i.inst_opcode <> NOP /\ i <> inst``;
val filter_bb = ``\keep bb. bb with bb_instructions := FILTER keep bb.bb_instructions``;
val filter_fn = ``\keep fn. fn with fn_blocks := MAP (^filter_bb keep) fn.fn_blocks``;

Theorem remove_unused_clear_replacement:
  clear_nops_function
    (function_map_transform (block_map_transform (^erase_inst inst)) fn) =
  ^filter_fn (^kept_inst inst) fn
Proof
  simp[clear_nops_function_def, function_map_transform_def, MAP_MAP_o,
       combinTheory.o_DEF, block_map_transform_def, clear_nops_block_def,
       ir_function_component_equality] >>
  irule MAP_CONG >> simp[] >> rpt strip_tac >>
  rename1 `MEM bb fn.fn_blocks` >>
  simp[basic_block_component_equality] >>
  pop_assum kall_tac >> qspec_tac (`bb.bb_instructions`, `insts`) >>
  Induct >> simp[] >>
  rw[mk_nop_inst_def] >> gvs[]
QED

Theorem remove_unused_replace_as_round:
  ssa_form fn /\ ~preserve inst.inst_opcode /\ is_removable inst ==>
  ?lr. !bb. MEM bb fn.fn_blocks ==>
    remove_unused_block_with preserve lr bb = block_map_transform (^erase_inst inst) bb
Proof
  strip_tac >>
  qabbrev_tac `protected = FLAT (MAP (\i. if i = inst then [] else i.inst_outputs)
                                    (fn_insts fn))` >>
  qexists_tac `protect_liveness fn protected (dfAnalyzeDefs$init_df_state [] [])` >>
  rpt strip_tac >>
  simp[remove_unused_block_with_def, block_map_transform_def, basic_block_component_equality] >>
  PURE_REWRITE_TAC [GSYM MAPi_EQ_MAP] >>
  irule MAPi_CONG' >> simp[] >> rpt strip_tac >>
  qmatch_goalsub_abbrev_tac `remove_unused_inst_with _ _ i` >>
  `MEM i bb.bb_instructions` by simp[Abbr `i`, EL_MEM] >>
  `MEM i (fn_insts fn)` by metis_tac[venomFnInstsProofsTheory.MEM_fn_insts] >>
  rename1 `n < LENGTH bb.bb_instructions` >>
  drule_all (Q.SPECL [`fn`, `protected`, `dfAnalyzeDefs$init_df_state [] []`,
                     `bb`, `n`] live_after_protect_liveness) >>
  disch_then (fn th => simp[th, live_after_at_def, livenessDefsTheory.live_vars_at_def,
                            dfAnalyzeDefsTheory.init_df_state_def, dfAnalyzeDefsTheory.df_at_def]) >>
  Cases_on `i = inst`
  >- (`EVERY (\v. ~MEM v protected) i.inst_outputs` suffices_by
        simp[remove_unused_inst_with_def] >>
      simp[Abbr `protected`, EVERY_MEM, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
      rpt strip_tac >> Cases_on `i' = inst` >> gvs[] >>
      metis_tac[ssa_form_output_unique, venomFnInstsProofsTheory.fn_insts_mem_block]) >>
  Cases_on `preserve i.inst_opcode` >> simp[remove_unused_inst_with_def] >>
  Cases_on `is_removable i` >> simp[] >>
  `?v. MEM v i.inst_outputs` by
    (fs[is_removable_def] >> Cases_on `i.inst_outputs` >> gvs[] >> qexists_tac `h` >> simp[]) >>
  `MEM v protected` by
    (simp[Abbr `protected`, MEM_FLAT, MEM_MAP, PULL_EXISTS] >> qexists_tac `i` >> simp[]) >>
  `~EVERY (\w. ~MEM w protected) i.inst_outputs` by (simp[EXISTS_MEM] >> qexists_tac `v` >> simp[]) >> simp[]
QED

Theorem remove_unused_round_outputs:
  remove_unused_block_with preserve lr bb = block_map_transform (^erase_inst inst) bb ==>
  v IN block_nop_outputs preserve lr bb ==> MEM inst bb.bb_instructions /\ MEM v inst.inst_outputs
Proof
  simp[block_nop_outputs_def, MEM_FLAT, MEM_MAPi, PULL_EXISTS] >>
  rpt strip_tac >>
  rename1 `n < LENGTH bb.bb_instructions` >>
  qabbrev_tac `current = EL n bb.bb_instructions` >>
  qpat_x_assum `MEM v (if _ then _ else _)` mp_tac >>
  IF_CASES_TAC >> simp[] >> strip_tac >>
  `remove_unused_inst_with preserve
     (live_after_at lr bb.bb_label n (LENGTH bb.bb_instructions)) current = mk_nop_inst current` by
    simp[remove_unused_inst_with_def] >>
  qpat_x_assum `remove_unused_block_with _ _ _ = _`
    (mp_tac o Q.AP_TERM `\b. EL n b.bb_instructions`) >>
  simp[remove_unused_block_with_def, block_map_transform_def, EL_MAP] >>
  qpat_assum `Abbrev (current = _)`
    (fn th => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  simp[] >>
  IF_CASES_TAC >> gvs[mk_nop_inst_def, instruction_component_equality] >>
  rpt strip_tac >> gvs[] >> `current = inst` by simp[instruction_component_equality] >> gvs[Abbr `current`, EL_MEM]
QED

Triviality kept_available:
  def_available_at fn bb site v /\ ALL_DISTINCT (fn_labels fn) /\ MEM bb fn.fn_blocks /\
  fn' = ^filter_fn keep fn /\ fn_dominates fn' = fn_dominates fn /\
  (!d. MEM d (fn_insts fn) /\ MEM v d.inst_outputs ==> keep d) /\
  OPTION_ALL keep site ==>
  def_available_at fn' (^filter_bb keep bb) site v
Proof
  simp[def_available_at_def, MEM_MAP, PULL_EXISTS] >> rpt strip_tac >>
  rename1 `MEM d db.bb_instructions` >>
  qexistsl_tac [`d`, `db`] >>
  `keep d` by metis_tac[venomFnInstsProofsTheory.MEM_fn_insts] >>
  simp[MEM_FILTER, basic_block_component_equality] >> strip_tac >>
  `db = bb` by (fs[fn_labels_def] >> metis_tac[all_distinct_map_inj_mem]) >>
  gvs[] >> Cases_on `site` >> gvs[] >>
  drule_all filter_preserves_el_order >> simp[]
QED

Triviality filtered_def_dominates_uses:
  wf_function fn /\ def_dominates_uses fn /\
  fn' = ^filter_fn keep fn /\ fn_dominates fn' = fn_dominates fn /\
  fn_cfg_edge fn' = fn_cfg_edge fn /\
  (!i d v. MEM i (fn_insts fn) /\ keep i /\ MEM (Var v) i.inst_operands /\
           MEM d (fn_insts fn) /\ MEM v d.inst_outputs ==> keep d) ==>
  def_dominates_uses fn'
Proof
  strip_tac >>
  `fn_cfg_edge (^filter_fn keep fn) = fn_cfg_edge fn` by metis_tac[] >>
  RULE_ASSUM_TAC BETA_RULE >>
  fs[def_dominates_uses_def] >>
  simp[def_dominates_uses_def, MEM_MAP, MEM_FILTER, PULL_EXISTS] >> rpt strip_tac >>
  rename1 `MEM bb fn.fn_blocks` >>
  rename1 `MEM i bb.bb_instructions` >>
  `MEM i (fn_insts fn) /\ ALL_DISTINCT (fn_labels fn)` by
    metis_tac[wf_function_def, venomFnInstsProofsTheory.MEM_fn_insts] >>
  qpat_x_assum `!b i. MEM b _ /\ MEM i _ ==> _`
    (qspecl_then [`bb`, `i`] mp_tac) >>
  simp[] >> Cases_on `i.inst_opcode = PHI`
  >- (simp[phi_edge_uses_wf_def] >> rpt strip_tac >>
      qpat_x_assum `!pred v. MEM (pred,v) _ ==> _` drule >> strip_tac >>
      rename1 `MEM pred_bb fn.fn_blocks` >>
      qexists_tac `^filter_bb keep pred_bb` >> simp_tac (srw_ss()) [MEM_MAP] >>
      rpt conj_tac >- (qexists_tac `pred_bb` >> simp[])
      >- first_assum ACCEPT_TAC
      >- (qexists_tac `(pred,v)` >> simp[]) >>
      simp[] >> irule (BETA_RULE kept_available) >> simp[] >>
      qexists_tac `fn` >> simp[] >> metis_tac[phi_pairs_mem_var_rusp]) >>
  fs[] >> rpt strip_tac >> irule (BETA_RULE kept_available) >> simp[] >> qexists_tac `fn` >> simp[] >> metis_tac[]
QED

Triviality filter_block_structure:
  bb_well_formed bb /\ keep (LAST bb.bb_instructions) ==>
  bb_well_formed (^filter_bb keep bb) /\ bb_succs (^filter_bb keep bb) = bb_succs bb
Proof
  strip_tac >> fs[bb_well_formed_def] >>
  drule_all filter_last_when_last_passes >> strip_tac >>
  simp[bb_well_formed_def] >> conj_tac
  >- (conj_tac
      >- (rpt strip_tac >> CCONTR_TAC >>
          `i < PRE (LENGTH (FILTER keep bb.bb_instructions)) /\
           PRE (LENGTH (FILTER keep bb.bb_instructions)) < LENGTH (FILTER keep bb.bb_instructions)` by
            (Cases_on `FILTER keep bb.bb_instructions` >> gvs[]) >>
          drule_all filter_el_mono >> strip_tac >>
          `is_terminator (EL j1 bb.bb_instructions).inst_opcode` by metis_tac[] >>
          `j1 = PRE (LENGTH bb.bb_instructions)` by metis_tac[arithmeticTheory.LESS_TRANS] >>
          decide_tac) >>
      rpt strip_tac >> drule_all filter_el_mono >> strip_tac >> metis_tac[]) >>
  simp[bb_succs_def] >> Cases_on `bb.bb_instructions` >>
  Cases_on `FILTER keep bb.bb_instructions` >> gvs[]
QED

Triviality filtered_structure:
  wf_function fn /\ fn' = ^filter_fn keep fn /\
  (!bb. MEM bb fn.fn_blocks ==> keep (LAST bb.bb_instructions)) ==>
  wf_function fn' /\ fn_cfg_edge fn' = fn_cfg_edge fn /\
  fn_dominates fn' = fn_dominates fn
Proof
  BETA_TAC >> strip_tac >>
  `!bb. MEM bb fn.fn_blocks ==>
     bb_well_formed (^filter_bb keep bb) /\ bb_succs (^filter_bb keep bb) = bb_succs bb` by
    metis_tac[BETA_RULE filter_block_structure, wf_function_def] >>
  `fn_labels fn' = fn_labels fn /\ fn_entry_label fn' = fn_entry_label fn` by
    (fs[fn_labels_def, fn_entry_label_def, entry_block_def, MAP_MAP_o, combinTheory.o_DEF] >>
     Cases_on `fn.fn_blocks` >> gvs[]) >>
  `fn_cfg_edge fn' = fn_cfg_edge fn` by
    (simp[FUN_EQ_THM, fn_cfg_edge_def, MEM_MAP, PULL_EXISTS] >>
     rpt gen_tac >> eq_tac >> strip_tac >> metis_tac[]) >>
  `!path. is_fn_path fn' path = is_fn_path fn path` by
    (Induct >> simp[is_fn_path_def] >> Cases_on `path` >> gvs[is_fn_path_def]) >>
  `fn_dominates fn' = fn_dominates fn` by
    simp[FUN_EQ_THM, fn_dominates_def, fn_reachable_def] >>
  simp[] >> fs[wf_function_def, fn_has_entry_def] >> rpt conj_tac
  >- metis_tac[]
  >- (simp[MEM_MAP, PULL_EXISTS] >> metis_tac[])
  >- (fs[fn_succs_closed_def] >> simp[MEM_MAP, PULL_EXISTS] >> metis_tac[]) >>
  fs[fn_inst_ids_distinct_def, MAP_MAP_o, combinTheory.o_DEF] >>
  irule all_distinct_flat_sublist >>
  qexists_tac `\bb. MAP (\i. i.inst_id) bb.bb_instructions` >>
  simp[MAP_SUBLIST, FILTER_sublist]
QED

Theorem remove_unused_clear_replacement_commutes:
  clear_nops_function
    (function_map_transform (block_map_transform (^erase_inst inst)) fn) =
  clear_nops_function
    (function_map_transform (block_map_transform (^erase_inst inst)) (clear_nops_function fn))
Proof
  simp[remove_unused_clear_replacement, clear_nops_function_def, clear_nops_block_def,
       ir_function_component_equality, MAP_MAP_o, combinTheory.o_DEF, FILTER_FILTER] >>
  irule MAP_CONG >> simp[basic_block_component_equality, FILTER_EQ] >> metis_tac[]
QED

Triviality filtered_wf_ssa:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ fn' = ^filter_fn keep fn /\
  fn_dominates fn' = fn_dominates fn /\ fn_cfg_edge fn' = fn_cfg_edge fn /\
  (!i d v. MEM i (fn_insts fn) /\ keep i /\ MEM (Var v) i.inst_operands /\
           MEM d (fn_insts fn) /\ MEM v d.inst_outputs ==> keep d) ==>
  fn_inst_wf fn' /\ wf_ssa fn'
Proof
  BETA_TAC >> strip_tac >> fs[wf_ssa_def] >>
  `def_dominates_uses fn'` by metis_tac[BETA_RULE filtered_def_dominates_uses] >>
  gvs[] >> conj_tac
  >- (fs[fn_inst_wf_def] >> simp[MEM_MAP, MEM_FILTER, PULL_EXISTS] >> metis_tac[]) >>
  fs[ssa_form_def, fn_insts_def, fn_insts_blocks_flat, flat_map_flat_map, MAP_MAP_o,
     combinTheory.o_DEF] >>
  irule all_distinct_flat_sublist >>
  qexists_tac `\bb. FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions)` >>
  simp[flat_map_sublist, FILTER_sublist]
QED

Theorem remove_unused_clean_step_structure:
  remove_unused_inst_with preserve (fn_used_vars fn) inst <> inst /\
  clean = clear_nops_function fn /\
  clean' = clear_nops_function
    (function_map_transform (block_map_transform (^erase_inst inst)) fn) ==>
  (wf_function clean ==> wf_function clean' /\ fn_cfg_edge clean' = fn_cfg_edge clean) /\
  (wf_function clean /\ fn_inst_wf clean /\ wf_ssa clean ==> fn_inst_wf clean' /\ wf_ssa clean')
Proof
  BETA_TAC >> strip_tac >>
  `~is_terminator inst.inst_opcode /\ EVERY (\v. ~MEM v (fn_used_vars fn)) inst.inst_outputs` by
    (qpat_x_assum `remove_unused_inst_with _ _ _ <> _` mp_tac >>
     rw[remove_unused_inst_with_def, is_removable_def] >> gvs[]) >>
  `clean' = ^filter_fn (^kept_inst inst) clean` by
    metis_tac[BETA_RULE remove_unused_clear_replacement, BETA_RULE remove_unused_clear_replacement_commutes] >>
  RULE_ASSUM_TAC BETA_RULE >>
  `wf_function clean ==> wf_function clean' /\ fn_cfg_edge clean' = fn_cfg_edge clean /\
                      fn_dominates clean' = fn_dominates clean` by
    (strip_tac >>
     `!bb. MEM bb clean.fn_blocks ==>
       (LAST bb.bb_instructions).inst_opcode <> NOP /\ LAST bb.bb_instructions <> inst` by
       (rpt strip_tac >>
        `is_terminator (LAST bb.bb_instructions).inst_opcode` by
          metis_tac[wf_function_def, bb_well_formed_def] >> gvs[EVAL ``is_terminator NOP``]) >>
     mp_tac (BETA_RULE (Q.INST [`fn` |-> `clean`, `fn'` |-> `clean'`,
         `keep` |-> `\i. i.inst_opcode <> NOP /\ i <> inst`] filtered_structure)) >>
     impl_tac >- metis_tac[] >> strip_tac >> metis_tac[]) >>
  conj_tac >- metis_tac[] >> strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`fn` |-> `clean`, `fn'` |-> `clean'`,
        `keep` |-> `\i. i.inst_opcode <> NOP /\ i <> inst`] filtered_wf_ssa)) >>
  impl_tac >- (rpt conj_tac >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC
    >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC >- metis_tac[] >- metis_tac[] >>
    rpt strip_tac
    >- (`inst_wf d` by metis_tac[fn_inst_wf_def, venomFnInstsProofsTheory.fn_insts_mem_block] >>
        gvs[inst_wf_def]) >>
    `MEM i (fn_insts fn)` by metis_tac[passSharedPropsTheory.clear_nops_fn_insts_subset] >>
    fs[EVERY_MEM, MEM_fn_used_vars] >> metis_tac[]) >>
  simp[]
QED

Theorem remove_unused_cleanup_wf_ssa:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn ==>
  fn_inst_wf (clear_nops_function fn) /\ wf_ssa (clear_nops_function fn)
Proof
  strip_tac >>
  `fn_cfg_edge (clear_nops_function fn) = fn_cfg_edge fn /\
   fn_dominates (clear_nops_function fn) = fn_dominates fn` by
    metis_tac[passSharedCleanupCfgTheory.clear_nops_cfg] >>
  mp_tac (BETA_RULE (Q.INST [`fn'` |-> `clear_nops_function fn`,
    `keep` |-> `\i. i.inst_opcode <> NOP`] filtered_wf_ssa)) >>
  impl_tac >- (simp[] >> conj_tac
    >- (simp[clear_nops_function_def, ir_function_component_equality] >>
        irule MAP_CONG >> simp[clear_nops_block_def]) >>
    rpt strip_tac >>
    `inst_wf d` by metis_tac[fn_inst_wf_def, venomFnInstsProofsTheory.fn_insts_mem_block] >>
    gvs[inst_wf_def]) >> simp[]
QED

Theorem remove_unused_worklist_structure:
  fn' = remove_unused_function_with preserve fn ==>
  (wf_function fn ==> wf_function fn' /\ fn_cfg_edge fn' = fn_cfg_edge fn) /\
  (wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn ==> fn_inst_wf fn' /\ wf_ssa fn')
Proof
  strip_tac >>
  qabbrev_tac `R = \x y.
    (wf_function (clear_nops_function x) ==>
       wf_function (clear_nops_function y) /\
       fn_cfg_edge (clear_nops_function y) = fn_cfg_edge (clear_nops_function x)) /\
    (wf_function (clear_nops_function x) /\ fn_inst_wf (clear_nops_function x) /\
     wf_ssa (clear_nops_function x) ==>
       fn_inst_wf (clear_nops_function y) /\ wf_ssa (clear_nops_function y))` >>
  `!x work. R x (remove_unused_iterate_with preserve x work)` by
    (irule remove_unused_iterate_with_invariant >> simp[Abbr `R`] >>
     rpt gen_tac >> strip_tac >>
     metis_tac[BETA_RULE remove_unused_clean_step_structure]) >>
  qpat_x_assum `!x work. R _ _`
    (qspecl_then [`fn`, `REVERSE (FILTER (\i. i.inst_outputs <> []) (fn_insts fn))`] mp_tac) >>
  simp[Abbr `R`, GSYM remove_unused_function_with_def] >>
  metis_tac[passSharedPropsTheory.clear_nops_function_preserves_wf,
            passSharedCleanupCfgTheory.clear_nops_cfg, remove_unused_cleanup_wf_ssa]
QED

Theorem remove_unused_worklist_filter:
  ?keep. remove_unused_function_with preserve fn = ^filter_fn keep fn /\
    (!i. i.inst_opcode <> NOP /\ (preserve i.inst_opcode \/ ~is_removable i) ==> keep i)
Proof
  qabbrev_tac `R = \x y. ?keep. clear_nops_function y = ^filter_fn keep x /\
    (!i. keep i ==> i.inst_opcode <> NOP) /\
    (!i. i.inst_opcode <> NOP /\ (preserve i.inst_opcode \/ ~is_removable i) ==> keep i)` >>
  `!x work. R x (remove_unused_iterate_with preserve x work)` by
    (irule remove_unused_iterate_with_invariant >> simp[Abbr `R`] >> conj_tac
     >- (rpt strip_tac >>
         `~keep (mk_nop_inst inst)` by
           (qpat_x_assum `!i. keep i ==> _` (qspec_then `mk_nop_inst inst` mp_tac) >>
            simp[mk_nop_inst_def]) >>
         qexists_tac `\i. i.inst_opcode <> NOP /\ i <> inst /\ keep i` >> rpt conj_tac
         >- (qpat_assum `clear_nops_function _ = _` (fn th => CONV_TAC (LHS_CONV (REWR_CONV th))) >>
             simp[ir_function_component_equality, function_map_transform_def, MAP_MAP_o, combinTheory.o_DEF] >>
             irule MAP_CONG >> simp[basic_block_component_equality, block_map_transform_def] >> rpt strip_tac >>
             rename1 `MEM bb fn.fn_blocks` >> simp[FILTER_MAP, combinTheory.o_DEF] >>
             `FILTER (\i. keep (if i = inst then mk_nop_inst inst else i)) bb.bb_instructions =
              FILTER (\i. i.inst_opcode <> NOP /\ i <> inst /\ keep i) bb.bb_instructions` by
               (simp[FILTER_EQ] >> rpt strip_tac >> rename1 `MEM i bb.bb_instructions` >>
                Cases_on `i = inst` >> gvs[] >> metis_tac[]) >>
             simp[] >> irule map_id_on >> simp[MEM_FILTER]) >>
         simp[] >> rpt strip_tac >> gvs[remove_unused_inst_with_def]) >>
     gen_tac >> qexists_tac `\i. i.inst_opcode <> NOP` >>
     simp[clear_nops_function_def, ir_function_component_equality] >>
     irule MAP_CONG >> simp[clear_nops_block_def]) >>
  qpat_x_assum `!x work. R _ _`
    (qspecl_then [`fn`, `REVERSE (FILTER (\i. i.inst_outputs <> []) (fn_insts fn))`] mp_tac) >>
  simp[Abbr `R`, GSYM remove_unused_function_with_def] >> metis_tac[]
QED

Theorem remove_unused_worklist_flat_filter:
  ?keep. fn_insts (remove_unused_function_with preserve fn) = FILTER keep (fn_insts fn) /\
    (!i. i.inst_opcode <> NOP /\ (preserve i.inst_opcode \/ ~is_removable i) ==> keep i)
Proof
  mp_tac remove_unused_worklist_filter >>
  disch_then (qx_choose_then `keep` strip_assume_tac) >>
  qexists_tac `keep` >>
  simp[fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat,
       FILTER_FLAT, MAP_MAP_o, combinTheory.o_DEF] >>
  first_assum ACCEPT_TAC
QED
