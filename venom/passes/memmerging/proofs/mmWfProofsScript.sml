(*
 * Memmerging — Well-formedness Preservation (Proofs)
 *
 * All proof infrastructure for bb_well_formed / wf_function preservation.
 *)

Theory mmWfProofs
Ancestors
  venomFnInstsProofs allocaRemapSSA venomInstIdsProps
  mmTransform irSupply cfgWf
  venomExecSemantics venomInst venomState venomWf venomInstProofs
  pred_set finite_map list rich_list arithmetic words alist
  mmCopyEquiv mmCopy mmScan passSharedField
  dfgAnalysisProps dfgDefs passSimulationDefs passSimulationProps
  venomExecProofs
  passTransform

(* Label preservation: transforms don't change block labels *)
Theorem mm_transform_mode_label[simp]:
  (FST (mm_transform_mode apply mode (bb,dfg,s))).bb_label = bb.bb_label
Proof
  simp[mm_transform_mode_def] >> pairarg_tac >> simp[]
QED

Theorem mm_transform_modes_label:
  !modes bb dfg s.
    (FST (FOLDL (\acc mode. mm_transform_mode apply mode acc)
      (bb,dfg,s) modes)).bb_label = bb.bb_label
Proof
  Induct >> simp[] >> rpt gen_tac >>
  qabbrev_tac `phase = mm_transform_mode apply h (bb,dfg,s)` >>
  PairCases_on `phase` >> simp[] >>
  qpat_x_assum `Abbrev _` (assume_tac o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  mp_tac (Q.INST [`mode` |-> `h`] mm_transform_mode_label) >>
  asm_rewrite_tac[] >> simp[]
QED

Theorem transform_block_mode_label[simp]:
  !dfg mode bb.
    (transform_block_mode dfg mode bb).bb_label = bb.bb_label
Proof
  simp[transform_block_mode_def]
QED

Theorem transform_block_memzero_label[simp]:
  !dfg bb.
    (transform_block_memzero dfg bb).bb_label = bb.bb_label
Proof
  rpt gen_tac >> simp[transform_block_memzero_def] >> pairarg_tac >> simp[]
QED

Theorem transform_block_dload_label[simp]:
  !dfg bb.
    (transform_block_dload dfg bb).bb_label = bb.bb_label
Proof
  simp[transform_block_dload_def]
QED

Theorem transform_block_label[simp]:
  !dfg bb.
    (transform_block dfg bb).bb_label = bb.bb_label
Proof
  rpt gen_tac >>
  simp_tac std_ss [transform_block_def, mm_transform_block_def, LET_THM] >>
  pairarg_tac >> simp[] >>
  qpat_x_assum `FOLDL _ _ _ = _` (mp_tac o AP_TERM ``\t:(basic_block # dfg_analysis # unit). (FST t).bb_label``) >>
  simp[mm_transform_modes_label]
QED

(* ===== inst_wf preservation ===== *)

Theorem inst_wf_mk_nop_from[simp]:
  !inst. inst_wf (mk_nop_from inst)
Proof
  simp[EVAL ``inst_wf (mk_nop_from inst)``]
QED

Theorem inst_wf_mk_dloadbytes_inst[local,simp]:
  !inst src dst. inst_wf (mk_dloadbytes_inst inst src dst)
Proof
  simp[EVAL ``inst_wf (mk_dloadbytes_inst inst src dst)``]
QED

Theorem inst_wf_mk_bulk_copy_inst[simp]:
  !mode inst cg. inst_wf (mk_bulk_copy_inst mode inst cg)
Proof
  Cases_on `mode` >> simp[EVAL ``inst_wf (mk_bulk_copy_inst CalldataMerge inst cg)``,
                          EVAL ``inst_wf (mk_bulk_copy_inst DloadMerge inst cg)``,
                          EVAL ``inst_wf (mk_bulk_copy_inst Mem2Mem inst cg)``]
QED

Theorem inst_wf_mk_load_inst[simp]:
  !mode inst src out. inst_wf (mk_load_inst mode inst src out)
Proof
  Cases_on `mode` >> simp[EVAL ``inst_wf (mk_load_inst CalldataMerge inst src out)``,
                          EVAL ``inst_wf (mk_load_inst DloadMerge inst src out)``,
                          EVAL ``inst_wf (mk_load_inst Mem2Mem inst src out)``]
QED

Theorem inst_wf_mk_mstore_from_load[simp]:
  !inst dst load_var. inst_wf (mk_mstore_from_load inst dst load_var)
Proof
  simp[EVAL ``inst_wf (mk_mstore_from_load inst dst load_var)``]
QED

Theorem transform_block_dload_inst_wf:
  !dfg bb. EVERY inst_wf bb.bb_instructions ==>
    EVERY inst_wf (transform_block_dload dfg bb).bb_instructions
Proof
  rw[transform_block_dload_def, EVERY_MEM, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >> rw[] >>
  simp[transform_dload_inst_def] >>
  IF_CASES_TAC >- simp[] >>
  CASE_TAC >> simp[] >> metis_tac[]
QED

Theorem inst_wf_mk_zero_store_inst[simp]:
  !inst dst. inst_wf (mk_zero_store_inst inst dst)
Proof
  simp[EVAL ``inst_wf (mk_zero_store_inst inst dst)``]
QED

Theorem inst_wf_mk_calldatasize_inst[local,simp]:
  !id. inst_wf (mk_calldatasize_inst id)
Proof
  rw[mk_calldatasize_inst_def, inst_wf_def]
QED

Theorem inst_wf_mk_memzero_calldatacopy[simp]:
  !inst cg cds_var. inst_wf (mk_memzero_calldatacopy inst cg cds_var)
Proof
  rw[mk_memzero_calldatacopy_def, inst_wf_def]
QED

(* ===== Structural helpers for wf preservation ===== *)

(* General: LAST of FLAT MAP when last element maps to singleton *)
Theorem last_flat_map_singleton:
  !f l. l <> [] /\ (!x. f x <> []) /\ f (LAST l) = [LAST l] ==>
        LAST (FLAT (MAP f l)) = LAST l
Proof
  Induct_on `l` >> simp[] >> rpt strip_tac >>
  Cases_on `l = []`
  >- (gvs[LAST_DEF] >> Cases_on `f h` >> fs[])
  >> gvs[LAST_DEF] >>
     `FLAT (MAP f l) <> []` by
       (Cases_on `l` >> fs[FLAT_EQ_NIL, EVERY_MAP, EVERY_MEM] >>
        metis_tac[list_CASES, NOT_NIL_CONS]) >>
     simp[LAST_APPEND_NOT_NIL]
QED

(* General: FLAT MAP preserves non-empty when all elements map to non-empty *)
Theorem flat_map_nonempty[local]:
  !f l. l <> [] /\ (!x. f x <> []) ==> FLAT (MAP f l) <> []
Proof
  Cases_on `l` >> simp[FLAT_EQ_NIL, EVERY_MAP, EVERY_MEM] >>
  rpt strip_tac >> Cases_on `f h` >> fs[]
QED

(* ===== FLAT MAP well-formedness toolkit ===== *)

(* General: FLAT (MAP f insts) preserves bb_well_formed when f satisfies:
   1. f maps each inst to a non-empty list
   2. f maps the terminator (LAST) to [same_terminator]
   3. f maps non-terminators to lists of non-terminators
   4. f maps PHIs to lists of PHIs, non-PHIs to lists of non-PHIs *)
(* Helper: EL in FLAT (MAP f l) corresponds to some EL in f (EL k l) *)
Theorem el_flat_map_decompose[local]:
  !f l i. i < LENGTH (FLAT (MAP f l)) ==>
    ?k j. k < LENGTH l /\ j < LENGTH (f (EL k l)) /\
          EL i (FLAT (MAP f l)) = EL j (f (EL k l))
Proof
  Induct_on `l` >> simp[] >> rpt strip_tac >>
  Cases_on `i < LENGTH (f h)`
  >- (qexistsl_tac [`0`, `i`] >> simp[EL_APPEND1])
  >> `i - LENGTH (f h) < LENGTH (FLAT (MAP f l))` by
       (fs[LENGTH_FLAT, MAP_MAP_o, NOT_LESS] >>
        fs[LENGTH_APPEND]) >>
     first_x_assum drule >> strip_tac >>
     qexistsl_tac [`SUC k`, `j`] >>
     simp[EL_APPEND2]
QED

(*  FLAT (MAP f insts) = FLAT (MAP f (FRONT insts)) ++ f (LAST insts) *)
Theorem flat_map_front_last[local]:
  !f l. l <> [] ==>
    FLAT (MAP f l) = FLAT (MAP f (FRONT l)) ++ f (LAST l)
Proof
  Induct_on `l` >> simp[] >> rpt strip_tac >>
  Cases_on `l` >> simp[FRONT_DEF, LAST_DEF]
QED

(* Every element of FRONT l satisfies P when only the last of l doesn't *)
Theorem every_front[local]:
  !(P:'a -> bool) l. l <> [] /\
    (!k. k < LENGTH l /\ ~P (EL k l) ==> k = PRE (LENGTH l))
    ==> EVERY P (FRONT l)
Proof
  rpt strip_tac >> simp[EVERY_EL] >> rpt strip_tac >>
  `n < LENGTH l` by
    (Cases_on `l` >> gvs[LENGTH_FRONT_CONS]) >>
  `EL n (FRONT l) = EL n l` by
    (irule EL_FRONT >> simp[NULL_EQ]) >>
  gvs[] >> CCONTR_TAC >> gvs[] >>
  `n = PRE (LENGTH l)` by metis_tac[] >>
  Cases_on `l` >> gvs[LENGTH_FRONT_CONS]
QED

(* PHI prefix preserved by FLAT MAP when f preserves PHI/non-PHI *)
Theorem flat_map_phi_prefix[local]:
  !f l i j.
    (!x. MEM x l /\ x.inst_opcode = PHI ==>
      EVERY (\y. y.inst_opcode = PHI) (f x)) /\
    (!x. MEM x l /\ x.inst_opcode <> PHI ==>
      EVERY (\y. y.inst_opcode <> PHI) (f x)) /\
    (!p q. p < q /\ q < LENGTH l /\ (EL q l).inst_opcode = PHI ==>
      (EL p l).inst_opcode = PHI) /\
    i < j /\ j < LENGTH (FLAT (MAP f l)) /\
    (EL j (FLAT (MAP f l))).inst_opcode = PHI
    ==>
    (EL i (FLAT (MAP f l))).inst_opcode = PHI
Proof
  gen_tac >> Induct >- simp[] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `j < LENGTH (f h)`
  >- (* j in f h, so i also in f h. h must be PHI. *)
     (`i < LENGTH (f h)` by simp[] >>
      Cases_on `h.inst_opcode = PHI`
      >- (fs[EVERY_EL, EL_APPEND1] >> metis_tac[MEM])
      >> fs[EVERY_EL, EL_APPEND1] >> metis_tac[MEM])
  >> Cases_on `i < LENGTH (f h)`
  >- (* i in f h, j in FLAT (MAP f l). h must be PHI. *)
     (`j - LENGTH (f h) < LENGTH (FLAT (MAP f l))` by
        (fs[NOT_LESS, LENGTH_APPEND]) >>
      drule el_flat_map_decompose >> strip_tac >>
      `(EL (j - LENGTH (f h)) (FLAT (MAP f l))).inst_opcode = PHI` by
        (fs[NOT_LESS] >> gvs[EL_APPEND2]) >>
      `(EL k l).inst_opcode = PHI` by
        (CCONTR_TAC >> `MEM (EL k l) l` by metis_tac[MEM_EL] >>
         `EVERY (\y. y.inst_opcode <> PHI) (f (EL k l))` by
           (first_x_assum irule >> simp[]) >>
         fs[EVERY_EL] >> first_x_assum (qspec_then `j'` mp_tac) >> gvs[]) >>
      `h.inst_opcode = PHI` by
        (first_x_assum (qspecl_then [`0`, `SUC k`] mp_tac) >> simp[]) >>
      `EVERY (\y. y.inst_opcode = PHI) (f h)` by
        (first_x_assum irule >> simp[]) >>
      fs[EVERY_EL, EL_APPEND1])
  >> (* both i and j in FLAT (MAP f l), apply IH *)
     (fs[NOT_LESS] >>
      `i - LENGTH (f h) < j - LENGTH (f h)` by simp[] >>
      `j - LENGTH (f h) < LENGTH (FLAT (MAP f l))` by
        (gvs[LENGTH_APPEND]) >>
      `(EL (j - LENGTH (f h)) (FLAT (MAP f l))).inst_opcode = PHI` by
        gvs[EL_APPEND2] >>
      `(EL (i - LENGTH (f h)) (FLAT (MAP f l))).inst_opcode = PHI` by
        (qpat_x_assum `!i' j'. _ /\ i' < j' /\ _ ==> _`
           (qspecl_then [`i - LENGTH (f h)`, `j - LENGTH (f h)`] mp_tac) >>
         impl_tac >- (rpt conj_tac >> simp[] >>
           rpt strip_tac >>
           qpat_x_assum `!p q. p < q /\ q < SUC _ /\ _ ==> _`
             (qspecl_then [`SUC p`, `SUC q`] mp_tac) >> simp[]) >>
         simp[]) >>
      gvs[EL_APPEND2])
QED

(* Helper: EVERY distributes over FLAT MAP FRONT *)
Theorem every_flat_map_front[local]:
  !(P:'a -> bool) Q (f:'a -> 'a list) l.
    l <> [] /\ EVERY P (FRONT l) /\
    (!x. MEM x l /\ P x ==> EVERY Q (f x)) ==>
    EVERY Q (FLAT (MAP f (FRONT l)))
Proof
  rpt strip_tac >>
  simp[EVERY_FLAT, EVERY_MAP, EVERY_MEM] >> rpt strip_tac >>
  `MEM x l` by metis_tac[rich_listTheory.MEM_FRONT_NOT_NIL] >>
  `P x` by (fs[EVERY_MEM] >> metis_tac[]) >>
  `EVERY Q (f x)` by metis_tac[] >>
  fs[EVERY_MEM]
QED

(* Conjunct 3: only last is terminator in FLAT (MAP f l) *)
Theorem flat_map_only_last_terminator[local]:
  !f l i.
    l <> [] /\ (!x. f x <> []) /\
    (!x. MEM x l /\ ~is_terminator x.inst_opcode ==>
      EVERY (\y. ~is_terminator y.inst_opcode) (f x)) /\
    is_terminator (LAST l).inst_opcode /\
    (!k. k < LENGTH l /\ is_terminator (EL k l).inst_opcode ==>
      k = PRE (LENGTH l)) /\
    f (LAST l) = [LAST l] /\
    i < LENGTH (FLAT (MAP f l)) /\
    is_terminator (EL i (FLAT (MAP f l))).inst_opcode
    ==>
    i = PRE (LENGTH (FLAT (MAP f l)))
Proof
  rpt gen_tac >> strip_tac >>
  `EVERY (\x. ~is_terminator x.inst_opcode) (FRONT l)` by
    (irule every_front >> simp[]) >>
  `EVERY (\x. ~is_terminator x.inst_opcode)
     (FLAT (MAP f (FRONT l)))` by
    (irule every_flat_map_front >> simp[] >>
     qexists_tac `\x. ~is_terminator x.inst_opcode` >> simp[]) >>
  `FLAT (MAP f l) = FLAT (MAP f (FRONT l)) ++ [LAST l]` by
    metis_tac[flat_map_front_last] >>
  qpat_x_assum `is_terminator (EL i _).inst_opcode` mp_tac >>
  qpat_x_assum `i < LENGTH _` mp_tac >>
  simp[] >>
  Cases_on `i < LENGTH (FLAT (MAP f (FRONT l)))`
  >- (simp[EL_APPEND1] >>
      fs[EVERY_EL] >> metis_tac[]) >>
  simp[EL_APPEND2]
QED

Theorem flat_map_bb_well_formed:
  !f bb.
    bb_well_formed bb /\
    (!inst. f inst <> []) /\
    (is_terminator (LAST bb.bb_instructions).inst_opcode ==>
      f (LAST bb.bb_instructions) = [LAST bb.bb_instructions]) /\
    (!inst. MEM inst bb.bb_instructions /\
            ~is_terminator inst.inst_opcode ==>
      EVERY (\i. ~is_terminator i.inst_opcode) (f inst)) /\
    (!inst. MEM inst bb.bb_instructions /\
            inst.inst_opcode = PHI ==>
      EVERY (\i. i.inst_opcode = PHI) (f inst)) /\
    (!inst. MEM inst bb.bb_instructions /\
            inst.inst_opcode <> PHI ==>
      EVERY (\i. i.inst_opcode <> PHI) (f inst))
    ==>
    bb_well_formed (bb with bb_instructions := FLAT (MAP f bb.bb_instructions))
Proof
  rpt strip_tac >>
  qabbrev_tac `insts = bb.bb_instructions` >>
  fs[bb_well_formed_def] >>
  rpt conj_tac
  (* 1. Non-empty *)
  >- (irule flat_map_nonempty >> simp[])
  (* 2. LAST is terminator *)
  >- (drule last_flat_map_singleton >> simp[])
  (* 3. Only last is terminator *)
  >- (rpt strip_tac >>
      irule flat_map_only_last_terminator >> simp[] >> metis_tac[])
  (* 4. PHI prefix *)
  >> (rpt strip_tac >>
      irule flat_map_phi_prefix >> simp[] >> metis_tac[])
QED


Theorem bb_succs_same_last_general[local]:
  !bb1 bb2. bb1.bb_instructions <> [] /\ bb2.bb_instructions <> [] /\
    LAST bb1.bb_instructions = LAST bb2.bb_instructions ==>
    bb_succs bb1 = bb_succs bb2
Proof
  rpt strip_tac >> simp[bb_succs_def] >>
  Cases_on `bb1.bb_instructions` >> Cases_on `bb2.bb_instructions` >> fs[]
QED

(* ===== Scan ID tracking: IDs in scan results come from fn_insts ===== *)

(* find_dload_mstore_pair results come from DLOAD instructions *)
Theorem find_dload_pair_dload_id:
  !dfg inst dp. find_dload_mstore_pair dfg inst = SOME dp ==>
    dp.dp_dload_id = inst.inst_id /\ inst.inst_opcode = DLOAD
Proof
  rpt strip_tac >> gvs[find_dload_mstore_pair_def, AllCaseEqs()]
QED

(* find_dload_mstore_pair: dp_mstore_id comes from dfg_get_uses *)
Theorem find_dload_pair_mstore_in_uses:
  !dfg inst dp. find_dload_mstore_pair dfg inst = SOME dp ==>
    ?use_inst out_var. dfg_get_uses dfg out_var = [use_inst] /\
      use_inst.inst_opcode = MSTORE /\ dp.dp_mstore_id = use_inst.inst_id
Proof
  rpt strip_tac >>
  gvs[find_dload_mstore_pair_def, AllCaseEqs()] >>
  qexistsl_tac [`use_inst`,`out_var`] >>
  fs[dload_store_destination_def, AllCaseEqs()]
QED

(* apply_groups_inst/apply_memzero_inst identity when not in nop_set/rep_map *)
Theorem apply_groups_inst_identity:
  !mode nop_set rep_map inst.
    ~MEM inst.inst_id nop_set /\ ALOOKUP rep_map inst.inst_id = NONE ==>
    apply_groups_inst mode nop_set rep_map inst = [inst]
Proof
  simp[apply_groups_inst_def]
QED

Theorem apply_memzero_inst_identity[local]:
  !nop_set rep_map inst.
    ~MEM inst.inst_id nop_set /\ ALOOKUP rep_map inst.inst_id = NONE ==>
    apply_memzero_inst nop_set rep_map inst = [inst]
Proof
  simp[apply_memzero_inst_def]
QED

(* ===== Non-terminator bridge lemmas ===== *)

Theorem mode_load_not_term[local]:
  !mode. ~is_terminator (mode_load_opcode mode)
Proof Cases >> EVAL_TAC
QED

Theorem mode_copy_not_term[local]:
  !mode. ~is_terminator (mode_copy_opcode mode)
Proof Cases >> EVAL_TAC
QED

Theorem mstore_not_term[local]:
  ~is_terminator MSTORE
Proof EVAL_TAC
QED

(* IDs in sort_ids_by_block come from the input ids list *)
Theorem sort_ids_by_block_mem[local]:
  !insts ids x. MEM x (sort_ids_by_block insts ids) ==> MEM x ids
Proof
  rw[sort_ids_by_block_def, LET_THM, MEM_FILTER]
QED

(* IDs in nop_ids_of_group come from cg_inst_ids *)
Theorem nop_ids_of_group_subset[local]:
  !dfg mode insts cg.
    set (nop_ids_of_group dfg mode insts cg) SUBSET set cg.cg_inst_ids
Proof
  rw[nop_ids_of_group_def, LET_THM, SUBSET_DEF] >>
  Cases_on `REVERSE (sort_ids_by_block insts cg.cg_inst_ids)` >> simp[] >>
  rpt strip_tac >> fs[MEM_FILTER, MEM_REVERSE] >>
  metis_tac[sort_ids_by_block_mem, MEM, MEM_REVERSE]
QED

(* IDs in nop_ids_of_groups come from cg_inst_ids of some group *)
Theorem nop_ids_mem[local]:
  !dfg mode insts groups id.
    MEM id (nop_ids_of_groups dfg mode insts groups) ==>
    ?cg. MEM cg groups /\ MEM id cg.cg_inst_ids
Proof
  rw[nop_ids_of_groups_def, MEM_FLAT, MEM_MAP] >>
  qexists_tac `y` >> simp[] >>
  metis_tac[nop_ids_of_group_subset, SUBSET_DEF]
QED

(* IDs in rep_map_of_groups come from cg_inst_ids of some group *)
Theorem rep_map_mem[local]:
  !insts groups id cg.
    ALOOKUP (rep_map_of_groups insts groups) id = SOME cg ==>
    ?cg'. MEM cg' groups /\ MEM id cg'.cg_inst_ids
Proof
  rw[rep_map_of_groups_def] >>
  imp_res_tac ALOOKUP_MEM >>
  fs[MEM_MAP, MEM_FILTER] >>
  Cases_on `rep_of_group insts y'` >> gvs[] >>
  fs[rep_of_group_def, LET_THM] >>
  Cases_on `REVERSE (sort_ids_by_block insts y'.cg_inst_ids)` >> gvs[] >>
  metis_tac[sort_ids_by_block_mem, MEM_REVERSE, MEM]
QED

(* ===== ALL_DISTINCT injectivity helper ===== *)

Theorem all_distinct_map_neq[local]:
  !f l x y. ALL_DISTINCT (MAP f l) /\ MEM x l /\ MEM y l /\
             x <> y ==> f x <> f y
Proof
  rpt strip_tac >> gvs[MEM_EL] >>
  `n < LENGTH (MAP f l) /\ n' < LENGTH (MAP f l)` by simp[] >>
  `EL n (MAP f l) = EL n' (MAP f l)` by gvs[EL_MAP] >>
  `n = n'` by metis_tac[ALL_DISTINCT_EL_IMP] >>
  gvs[]
QED

(* ===== Scan invariant: all IDs in scan results trace to fn_insts ===== *)

(* Helper: merge_adjacent preserves the set of all cg_inst_ids *)
Theorem merge_adjacent_ids[local]:
  !copies id. (?cg. MEM cg (merge_adjacent copies) /\ MEM id cg.cg_inst_ids) <=>
              (?cg. MEM cg copies /\ MEM id cg.cg_inst_ids)
Proof
  ho_match_mp_tac merge_adjacent_ind >> rw[]
  >- simp[merge_adjacent_def]
  >- simp[merge_adjacent_def]
  >> simp[Once merge_adjacent_def] >>
  IF_CASES_TAC >> simp[]
  >- (
    (* merge case *)
    EQ_TAC >> rpt strip_tac >> gvs[]
    >- (
      (* -> : cg = copy_merge c1 c2 *)
      gvs[copy_merge_def, MEM_APPEND] >> metis_tac[])
    >- (
      (* -> : MEM cg rest, use IH *)
      `?cg'. (cg' = copy_merge c1 c2 \/ MEM cg' rest) /\ MEM id cg'.cg_inst_ids`
        by metis_tac[] >>
      gvs[copy_merge_def, MEM_APPEND] >> metis_tac[])
    >- (
      (* <- : cg = c1 *)
      `MEM id (copy_merge c1 c2).cg_inst_ids` by simp[copy_merge_def] >>
      metis_tac[])
    >- (
      (* <- : cg = c2 *)
      `MEM id (copy_merge c1 c2).cg_inst_ids` by simp[copy_merge_def] >>
      metis_tac[])
    >> (* <- : MEM cg rest *)
    metis_tac[])
  >> (* no merge case *)
  EQ_TAC >> rpt strip_tac >> gvs[] >> metis_tac[]
QED

(* Helper: insert_sorted preserves IDs + adds new_cg *)
Theorem insert_sorted_ids[local]:
  !copies new_cg id.
    (?cg. MEM cg (insert_sorted copies new_cg) /\ MEM id cg.cg_inst_ids) <=>
    MEM id new_cg.cg_inst_ids \/
    (?cg. MEM cg copies /\ MEM id cg.cg_inst_ids)
Proof
  Induct
  >- simp[insert_sorted_def]
  >> simp[insert_sorted_def] >> rpt gen_tac >>
  IF_CASES_TAC >> simp[] >> metis_tac[merge_adjacent_ids]
QED

(* add_copy preserves IDs + adds new_cg *)
Theorem add_copy_ids[local]:
  !copies new_cg id.
    (?cg. MEM cg (add_copy copies new_cg) /\ MEM id cg.cg_inst_ids) <=>
    MEM id new_cg.cg_inst_ids \/
    (?cg. MEM cg copies /\ MEM id cg.cg_inst_ids)
Proof
  simp[add_copy_def, merge_adjacent_ids, insert_sorted_ids]
QED

(* flush_copies preserves the total set of IDs (copies + flushed) *)
Theorem flush_copies_ids[local]:
  !ss to_flush id.
    (!cg. MEM cg to_flush ==> MEM cg ss.ss_copies) ==>
    (((?cg. MEM cg (flush_copies ss to_flush).ss_copies /\ MEM id cg.cg_inst_ids) \/
      (?cg. MEM cg (flush_copies ss to_flush).ss_flushed /\ MEM id cg.cg_inst_ids)) <=>
     ((?cg. MEM cg ss.ss_copies /\ MEM id cg.cg_inst_ids) \/
      (?cg. MEM cg ss.ss_flushed /\ MEM id cg.cg_inst_ids)))
Proof
  simp[flush_copies_def, MEM_FILTER, MEM_APPEND] >> rpt gen_tac >>
  disch_tac >> EQ_TAC >> rpt strip_tac >> gvs[] >>
  Cases_on `MEM cg to_flush` >> gvs[] >> metis_tac[]
QED

(* hard_barrier preserves total IDs *)
Theorem hard_barrier_ids[local]:
  !ss id.
    ((?cg. MEM cg (hard_barrier ss).ss_copies /\ MEM id cg.cg_inst_ids) \/
     (?cg. MEM cg (hard_barrier ss).ss_flushed /\ MEM id cg.cg_inst_ids)) <=>
    ((?cg. MEM cg ss.ss_copies /\ MEM id cg.cg_inst_ids) \/
     (?cg. MEM cg ss.ss_flushed /\ MEM id cg.cg_inst_ids))
Proof
  rw[hard_barrier_def] >> simp[] >>
  EQ_TAC >> rpt strip_tac >> gvs[MEM_APPEND] >> metis_tac[]
QED

(* Abbreviation for "id is in some group's cg_inst_ids in ss" *)
Definition scan_has_id_def:
  scan_has_id ss id <=>
    (?cg. MEM cg ss.ss_copies /\ MEM id cg.cg_inst_ids) \/
    (?cg. MEM cg ss.ss_flushed /\ MEM id cg.cg_inst_ids)
End

(* hard_barrier preserves scan_has_id *)
Theorem hard_barrier_has_id[local]:
  !ss id. scan_has_id (hard_barrier ss) id <=> scan_has_id ss id
Proof
  simp[scan_has_id_def, hard_barrier_ids]
QED

Theorem flush_copies_has_id[local]:
  !ss to_flush id.
    (!cg. MEM cg to_flush ==> MEM cg ss.ss_copies) ==>
    (scan_has_id (flush_copies ss to_flush) id <=> scan_has_id ss id)
Proof
  simp[scan_has_id_def, flush_copies_ids]
QED

Theorem flush_hazards_has_id[local]:
  !mode ss new_cg id.
    scan_has_id (flush_hazards mode ss new_cg) id <=> scan_has_id ss id
Proof
  rpt gen_tac >> simp[flush_hazards_def, LET_THM,
    waw_hazards_def, raw_hazards_def, war_hazards_def,
    copies_that_overwrite_def] >>
  rpt (IF_CASES_TAC >> gvs[]) >>
  simp[flush_copies_has_id, MEM_FILTER]
QED

Theorem invalidate_loads_has_id[local]:
  !ss iv id. scan_has_id (invalidate_loads ss iv) id <=> scan_has_id ss id
Proof
  simp[scan_has_id_def, invalidate_loads_def]
QED

Theorem scan_has_id_loads_irrel[local]:
  !ss x id. scan_has_id (ss with ss_loads := x) id <=> scan_has_id ss id
Proof
  simp[scan_has_id_def]
QED

Theorem scan_load_has_id[local]:
  !mode ss inst id.
    scan_has_id (scan_load mode ss inst) id ==> scan_has_id ss id
Proof
  rpt gen_tac >>
  Cases_on `inst.inst_operands` >>
  simp[scan_load_def, hard_barrier_has_id] >>
  rename1 `inst.inst_operands = src::rest` >>
  Cases_on `rest` >> simp[hard_barrier_has_id] >>
  Cases_on `operand_lit_val src` >> simp[hard_barrier_has_id] >>
  Cases_on `inst.inst_outputs` >> simp[hard_barrier_has_id] >>
  rename1 `inst.inst_outputs = out::outs` >>
  Cases_on `outs` >> simp[hard_barrier_has_id] >>
  simp[scan_has_id_loads_irrel] >>
  rpt (IF_CASES_TAC >> simp[]) >>
  simp[flush_copies_has_id, MEM_FILTER, copies_that_overwrite_def]
QED


(* Bridge: scan_has_id after adding a copy group to ss_copies *)
Theorem scan_has_id_add_copy[local]:
  !ss new_cg id.
    scan_has_id (ss with ss_copies := add_copy ss.ss_copies new_cg) id <=>
    MEM id new_cg.cg_inst_ids \/ scan_has_id ss id
Proof
  simp[scan_has_id_def, add_copy_ids] >> metis_tac[]
QED

Theorem scan_store_has_id[local]:
  !dfg mode ss inst id.
    scan_has_id (scan_store dfg mode ss inst) id ==>
    scan_has_id ss id \/
    inst.inst_id = id \/
    (?v li. dfg_get_def dfg v = SOME li /\ li.inst_id = id)
Proof
  rpt gen_tac >>
  namedCases_on `inst.inst_operands` ["", "dst rest"] >>
  simp[scan_store_def, hard_barrier_has_id] >>
  namedCases_on `rest` ["", "value tail"] >> simp[hard_barrier_has_id] >>
  Cases_on `tail` >> simp[hard_barrier_has_id] >>
  namedCases_on `operand_var value` ["", "var"] >> simp[hard_barrier_has_id] >>
  Cases_on `operand_lit_val dst` >> simp[hard_barrier_has_id] >>
  Cases_on `FLOOKUP ss.ss_loads var` >> simp[hard_barrier_has_id] >>
  Cases_on `dfg_get_def dfg var` >> simp[] >>
  rpt (IF_CASES_TAC >> simp[]) >>
  simp[scan_has_id_add_copy, flush_hazards_has_id, invalidate_loads_has_id] >>
  strip_tac >> gvs[MEM_APPEND] >> metis_tac[]
QED

Theorem scan_bulk_copy_has_id[local]:
  !mode ss inst id.
    scan_has_id (scan_bulk_copy mode ss inst) id ==>
    scan_has_id ss id \/ inst.inst_id = id
Proof
  rpt gen_tac >>
  namedCases_on `inst.inst_operands` ["", "dst rest"] >>
  simp[scan_bulk_copy_def, hard_barrier_has_id] >>
  namedCases_on `rest` ["", "src rest2"] >> simp[hard_barrier_has_id] >>
  namedCases_on `rest2` ["", "szop tail"] >> simp[hard_barrier_has_id] >>
  Cases_on `tail` >> simp[hard_barrier_has_id] >>
  Cases_on `operand_lit_val dst` >> simp[hard_barrier_has_id] >>
  Cases_on `operand_lit_val src` >> simp[hard_barrier_has_id] >>
  Cases_on `operand_lit_val szop` >> simp[hard_barrier_has_id] >>
  rpt (IF_CASES_TAC >> simp[]) >>
  simp[scan_has_id_add_copy, flush_hazards_has_id, invalidate_loads_has_id] >>
  strip_tac >> gvs[]
QED

(* Per-step: scan_inst preserves scan_has_id or adds inst/dfg id *)
Theorem scan_inst_has_id[local]:
  !dfg mode ss inst id.
    scan_has_id (scan_inst dfg mode ss inst) id ==>
    scan_has_id ss id \/
    (inst.inst_id = id /\ ~is_terminator inst.inst_opcode) \/
    (?v li. dfg_get_def dfg v = SOME li /\ li.inst_id = id)
Proof
  rpt gen_tac >> simp[scan_inst_def] >>
  rpt IF_CASES_TAC >> gvs[] >> strip_tac >>
  imp_res_tac scan_load_has_id >>
  imp_res_tac scan_store_has_id >>
  imp_res_tac scan_bulk_copy_has_id >>
  gvs[hard_barrier_has_id] >>
  metis_tac[mstore_not_term, mode_copy_not_term, mode_load_not_term]
QED

(* FOLDL invariant for main scan: ids in scan result come from acc or instructions *)
Theorem scan_foldl_ids_inv[local]:
  !dfg mode insts ss id.
    scan_has_id (FOLDL (scan_inst dfg mode) ss insts) id ==>
    scan_has_id ss id \/
    (?inst. MEM inst insts /\ inst.inst_id = id /\
            ~is_terminator inst.inst_opcode) \/
    (?v li. dfg_get_def dfg v = SOME li /\ li.inst_id = id)
Proof
  Induct_on `insts` >> simp[] >>
  rpt gen_tac >> strip_tac >>
  first_x_assum drule >> strip_tac >> gvs[]
  >- (drule scan_inst_has_id >> strip_tac >> gvs[] >> metis_tac[]) >>
  metis_tac[]
QED

(* ===== ss_loads invariant: variables in ss_loads were loaded by
   mode_load_opcode instructions in the processed prefix ===== *)

(* scan_load: either adds load output or hard_barriers *)
Theorem scan_load_loads_inv[local]:
  !mode ss inst var.
    var IN FDOM (scan_load mode ss inst).ss_loads ==>
    var IN FDOM ss.ss_loads \/ MEM var inst.inst_outputs
Proof
  rpt gen_tac >>
  namedCases_on `inst.inst_operands` ["", "src rest"] >>
  simp[scan_load_def, hard_barrier_def] >>
  Cases_on `rest` >> simp[hard_barrier_def] >>
  Cases_on `operand_lit_val src` >> simp[hard_barrier_def] >>
  namedCases_on `inst.inst_outputs` ["", "out outs"] >> simp[hard_barrier_def] >>
  Cases_on `outs` >> simp[hard_barrier_def] >>
  rpt (IF_CASES_TAC >> simp[flush_copies_def, FDOM_DRESTRICT,
       FLOOKUP_UPDATE, FDOM_FUPDATE]) >>
  strip_tac >> gvs[FDOM_FUPDATE]
QED

(* Helper: flush_hazards doesn't change ss_loads *)
Theorem flush_hazards_loads[local]:
  !mode ss cg. (flush_hazards mode ss cg).ss_loads = ss.ss_loads
Proof
  rw[flush_hazards_def, LET_THM, flush_copies_def]
QED

(* scan_store: only removes from ss_loads or hard_barriers *)
Theorem scan_store_loads_inv[local]:
  !dfg mode ss inst var.
    var IN FDOM (scan_store dfg mode ss inst).ss_loads ==>
    var IN FDOM ss.ss_loads
Proof
  rpt gen_tac >>
  namedCases_on `inst.inst_operands` ["", "dst rest"] >>
  simp[scan_store_def, hard_barrier_def] >>
  namedCases_on `rest` ["", "value tail"] >> simp[hard_barrier_def] >>
  Cases_on `tail` >> simp[hard_barrier_def] >>
  namedCases_on `operand_var value` ["", "vname"] >> simp[hard_barrier_def] >>
  Cases_on `operand_lit_val dst` >> simp[hard_barrier_def] >>
  Cases_on `FLOOKUP ss.ss_loads vname` >> simp[hard_barrier_def] >>
  rpt (IF_CASES_TAC >> simp[]) >>
  simp[flush_hazards_loads, invalidate_loads_def, FDOM_DRESTRICT]
QED

(* scan_bulk_copy: only removes from ss_loads or hard_barriers *)
Theorem scan_bulk_copy_loads_inv[local]:
  !mode ss inst var.
    var IN FDOM (scan_bulk_copy mode ss inst).ss_loads ==>
    var IN FDOM ss.ss_loads
Proof
  rpt gen_tac >>
  namedCases_on `inst.inst_operands` ["", "dst rest"] >>
  simp[scan_bulk_copy_def, hard_barrier_def] >>
  namedCases_on `rest` ["", "src rest2"] >> simp[hard_barrier_def] >>
  namedCases_on `rest2` ["", "szop tail"] >> simp[hard_barrier_def] >>
  Cases_on `tail` >> simp[hard_barrier_def] >>
  Cases_on `operand_lit_val dst` >> simp[hard_barrier_def] >>
  Cases_on `operand_lit_val src` >> simp[hard_barrier_def] >>
  Cases_on `operand_lit_val szop` >> simp[hard_barrier_def] >>
  rpt (IF_CASES_TAC >> simp[]) >>
  simp[flush_hazards_loads, invalidate_loads_def, FDOM_DRESTRICT]
QED

(* scan_inst: ss_loads vars come from prior state or load instructions *)
Theorem scan_inst_loads_inv[local]:
  !dfg mode ss inst var.
    var IN FDOM (scan_inst dfg mode ss inst).ss_loads ==>
    var IN FDOM ss.ss_loads \/
    (inst.inst_opcode = mode_load_opcode mode /\ MEM var inst.inst_outputs)
Proof
  rpt gen_tac >> simp[scan_inst_def] >>
  rpt (IF_CASES_TAC >> simp[]) >>
  simp[hard_barrier_def]
  >- (strip_tac >> drule scan_load_loads_inv >> metis_tac[])
  >- (strip_tac >> drule scan_store_loads_inv >> metis_tac[]) >>
  strip_tac >> drule scan_bulk_copy_loads_inv >> metis_tac[]
QED

(* Per-step memzero helper *)
Definition memzero_has_id_def:
  memzero_has_id mz id <=>
    (?cg. MEM cg mz.mz_copies /\ MEM id cg.cg_inst_ids) \/
    (?cg. MEM cg mz.mz_flushed /\ MEM id cg.cg_inst_ids)
End

Theorem memzero_has_id_barrier[local]:
  !mz id. memzero_has_id (memzero_barrier mz) id <=> memzero_has_id mz id
Proof
  simp[memzero_has_id_def, memzero_barrier_def, MEM_APPEND] >> metis_tac[]
QED

Theorem memzero_has_id_add_copy[local]:
  !mz d l ids id.
    memzero_has_id
      (mz with mz_copies := add_copy mz.mz_copies (copy_memzero d l ids)) id <=>
    MEM id ids \/ memzero_has_id mz id
Proof
  simp[memzero_has_id_def, add_copy_ids, copy_memzero_def] >> metis_tac[]
QED

(* scan_inst_memzero: direct adds have specific opcodes *)
Theorem scan_inst_memzero_has_id_strong[local]:
  !dfg mz inst id.
    memzero_has_id (scan_inst_memzero dfg mz inst) id ==>
    memzero_has_id mz id \/
    (inst.inst_id = id /\
     (inst.inst_opcode = MSTORE \/ inst.inst_opcode = CALLDATACOPY))
Proof
  rw[scan_inst_memzero_def] >> BasicProvers.every_case_tac >>
  gvs[memzero_has_id_barrier, memzero_has_id_add_copy, LET_THM] >>
  gvs[is_zero_store_def, is_calldatasize_copy_def]
QED

Theorem scan_inst_memzero_has_id[local]:
  !dfg mz inst id.
    memzero_has_id (scan_inst_memzero dfg mz inst) id ==>
    memzero_has_id mz id \/
    (inst.inst_id = id /\ ~is_terminator inst.inst_opcode)
Proof
  rpt strip_tac >> drule scan_inst_memzero_has_id_strong >>
  rw[] >> simp[is_terminator_def]
QED

(* Memzero scan invariant (simpler: no dfg_get_def).
   Strengthened: inst case includes ~is_terminator. *)
Theorem scan_memzero_foldl_ids_inv[local]:
  !dfg insts mz id.
    ((?cg. MEM cg (FOLDL (scan_inst_memzero dfg) mz insts).mz_copies /\
           MEM id cg.cg_inst_ids) \/
     (?cg. MEM cg (FOLDL (scan_inst_memzero dfg) mz insts).mz_flushed /\
           MEM id cg.cg_inst_ids)) ==>
    ((?cg. MEM cg mz.mz_copies /\ MEM id cg.cg_inst_ids) \/
     (?cg. MEM cg mz.mz_flushed /\ MEM id cg.cg_inst_ids)) \/
    (?inst. MEM inst insts /\ inst.inst_id = id /\
            ~is_terminator inst.inst_opcode)
Proof
  Induct_on `insts` >> simp[] >>
  rpt gen_tac >> disch_then assume_tac >>
  `memzero_has_id (FOLDL (scan_inst_memzero dfg)
     (scan_inst_memzero dfg mz h) insts) id`
    by (simp[memzero_has_id_def] >> metis_tac[]) >>
  first_x_assum drule >> simp[memzero_has_id_def] >>
  metis_tac[scan_inst_memzero_has_id, memzero_has_id_def]
QED

(* ===== Key bridge: terminator ID not in scan results ===== *)

(* fn_inst_wf + MEM in fn_insts => inst_wf *)
Theorem fn_inst_wf_mem[local]:
  !fn inst. fn_inst_wf fn /\ MEM inst (fn_insts fn) ==> inst_wf inst
Proof
  rpt strip_tac >> imp_res_tac venomFnInstsProofsTheory.fn_insts_mem_block >>
  fs[fn_inst_wf_def] >> metis_tac[]
QED

(* Terminators in fn_insts have no outputs *)
Theorem fn_inst_wf_terminator_no_outputs[local]:
  !fn inst.
    fn_inst_wf fn /\ MEM inst (fn_insts fn) /\
    is_terminator inst.inst_opcode ==>
    inst.inst_outputs = []
Proof
  rpt strip_tac >> imp_res_tac fn_inst_wf_mem >>
  imp_res_tac terminator_no_outputs >> gvs[]
QED

(* fn_inst_ids_distinct implies per-block ALL_DISTINCT *)
Theorem all_distinct_flat_imp[local]:
  !xss xs. ALL_DISTINCT (FLAT xss) /\ MEM xs xss ==> ALL_DISTINCT xs
Proof
  Induct >> simp[] >> rpt strip_tac >> gvs[ALL_DISTINCT_APPEND]
QED

Theorem fn_inst_ids_distinct_block:
  !fn bb. fn_inst_ids_distinct fn /\ MEM bb fn.fn_blocks ==>
    ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions)
Proof
  rw[fn_inst_ids_distinct_def] >>
  drule_then (qspec_then `MAP (\i. i.inst_id) bb.bb_instructions` mp_tac)
    all_distinct_flat_imp >>
  impl_tac >- (simp[MEM_MAP] >> metis_tac[]) >>
  simp[]
QED

(* General: MEM in MAP THE (FILTER IS_SOME (MAP f l)) gives SOME witness *)
Theorem mem_map_the_filter_some[local]:
  !f l x. MEM x (MAP THE (FILTER IS_SOME (MAP f l))) ==>
    ?y. MEM y l /\ f y = SOME x
Proof
  gen_tac >> Induct >> rw[] >>
  Cases_on `f h` >> gvs[] >> metis_tac[]
QED

(* Bridge: MEM in find_dload_pairs gives back the SOME witness *)
Theorem find_dload_pairs_mem[local]:
  !dfg insts dp.
    MEM dp (find_dload_pairs dfg insts) ==>
    ?inst. MEM inst insts /\ find_dload_mstore_pair dfg inst = SOME dp
Proof
  rw[find_dload_pairs_def] >> imp_res_tac mem_map_the_filter_some >> metis_tac[]
QED

(* ALL_DISTINCT (MAP f xs) implies f-injectivity on xs *)
Theorem all_distinct_map_inv:
  !f xs a b. ALL_DISTINCT (MAP f xs) /\ MEM a xs /\ MEM b xs /\
             f a = f b ==> a = b
Proof
  Induct_on `xs` >> rw[MEM_MAP, ALL_DISTINCT] >> gvs[MEM_MAP] >>
  metis_tac[]
QED

(* PHI ID not in dload_nops: PHI opcode ≠ DLOAD *)
Theorem phi_id_not_in_dload_nops:
  !dfg fn bb insts inst.
    fn_inst_ids_distinct fn /\ MEM bb fn.fn_blocks /\
    (!i. MEM i insts ==> MEM i bb.bb_instructions) /\
    MEM inst bb.bb_instructions /\ inst.inst_opcode = PHI ==>
    ~MEM inst.inst_id
      (MAP (\dp. dp.dp_dload_id) (find_dload_pairs dfg insts))
Proof
  rpt strip_tac >> gvs[MEM_MAP] >>
  imp_res_tac find_dload_pairs_mem >>
  imp_res_tac find_dload_pair_dload_id >> gvs[] >>
  imp_res_tac fn_inst_ids_distinct_block >>
  `inst' = inst` by metis_tac[all_distinct_map_inv] >> gvs[]
QED

(* PHI ID not in mstore_map: PHI opcode ≠ MSTORE *)
Theorem phi_id_not_in_mstore_map:
  !fn bb insts phi_inst.
    fn_inst_ids_distinct fn /\ MEM bb fn.fn_blocks /\
    (!i. MEM i insts ==> MEM i bb.bb_instructions) /\
    MEM phi_inst bb.bb_instructions /\ phi_inst.inst_opcode = PHI ==>
    ALOOKUP (MAP (\dp. (dp.dp_mstore_id, dp))
      (find_dload_pairs (dfg_build_function fn) insts))
      phi_inst.inst_id = NONE
Proof
  rpt strip_tac >> SPOSE_NOT_THEN strip_assume_tac >>
  qpat_x_assum `_ <> NONE` (mp_tac o REWRITE_RULE [ALOOKUP_NONE]) >>
  simp[MAP_MAP_o, combinTheory.o_DEF, MEM_MAP] >> rpt strip_tac >>
  drule find_dload_pairs_mem >> strip_tac >>
  drule find_dload_pair_mstore_in_uses >> strip_tac >>
  `MEM use_inst (dfg_get_uses (dfg_build_function fn) out_var)` by simp[] >>
  drule dfg_build_function_uses_sound >> strip_tac >>
  `MEM phi_inst (fn_insts fn)` by (
    irule MEM_fn_insts >> metis_tac[]) >>
  `phi_inst.inst_id = use_inst.inst_id` by gvs[] >>
  `phi_inst = use_inst` by metis_tac[fn_insts_id_unique] >>
  gvs[]
QED

(* scan_block result groups have IDs from non-terminator fn_insts *)
Theorem scan_block_ids_from_fn[local]:
  !dfg mode fn bb cg id.
    dfg = dfg_build_function fn /\
    MEM cg (scan_block dfg mode bb).ss_flushed /\
    MEM id cg.cg_inst_ids ==>
    (?inst. MEM inst bb.bb_instructions /\ inst.inst_id = id /\
            ~is_terminator inst.inst_opcode) \/
    (?inst v. MEM inst (fn_insts fn) /\ inst.inst_id = id /\
              MEM v inst.inst_outputs)
Proof
  rpt strip_tac >> gvs[scan_block_def, LET_THM] >>
  `scan_has_id (hard_barrier (FOLDL (scan_inst (dfg_build_function fn) mode)
    empty_scan_state bb.bb_instructions)) id` by (
    fs[scan_has_id_def, hard_barrier_def, MEM_APPEND] >>
    metis_tac[]) >>
  gvs[hard_barrier_has_id] >>
  drule scan_foldl_ids_inv >> strip_tac
  >- gvs[scan_has_id_def, empty_scan_state_def]
  >- metis_tac[]
  >> imp_res_tac dfg_build_function_correct >> metis_tac[]
QED

(* scan_block_memzero result groups have IDs from non-terminator bb insts *)
Theorem scan_block_memzero_ids_from_bb[local]:
  !dfg bb cg id.
    MEM cg (scan_block_memzero dfg bb).mz_flushed /\
    MEM id cg.cg_inst_ids ==>
    ?inst. MEM inst bb.bb_instructions /\ inst.inst_id = id /\
           ~is_terminator inst.inst_opcode
Proof
  rw[scan_block_memzero_def, LET_THM] >>
  gvs[memzero_barrier_def, MEM_APPEND] >>
  mp_tac (Q.SPECL [`dfg`, `bb.bb_instructions`,
    `empty_memzero_state`, `id`] scan_memzero_foldl_ids_inv) >>
  (impl_tac >- metis_tac[]) >>
  strip_tac >> gvs[empty_memzero_state_def] >> metis_tac[]
QED

(* ===== Sub-transform LAST preservation via term_unique ===== *)

(* Uses terminator uniqueness instead of ALL_DISTINCT. *)
Theorem term_unique_contradiction[local]:
  !insts inst term.
    LAST insts = term /\
    (!i. MEM i insts /\ i.inst_id = term.inst_id ==> i = term) /\
    MEM inst insts /\
    inst.inst_id = term.inst_id /\
    ~is_terminator inst.inst_opcode /\
    is_terminator term.inst_opcode ==> F
Proof
  metis_tac[]
QED

(* ALL_DISTINCT implies terminator ID uniqueness *)
Theorem all_distinct_term_unique[local]:
  !insts.
    ALL_DISTINCT (MAP (\i. i.inst_id) insts) /\
    insts <> [] ==>
    !i. MEM i insts /\ i.inst_id = (LAST insts).inst_id ==> i = LAST insts
Proof
  rpt strip_tac >>
  `MEM (LAST insts) insts` by metis_tac[MEM_LAST_NOT_NIL] >>
  CCONTR_TAC >> imp_res_tac all_distinct_map_neq >> gvs[]
QED

(* Weakened memzero scan: terminator ID not in scan results *)
Theorem term_id_not_in_memzero_scan_weak:
  !dfg bb.
    bb.bb_instructions <> [] /\
    is_terminator (LAST bb.bb_instructions).inst_opcode /\
    (!i. MEM i bb.bb_instructions /\
         i.inst_id = (LAST bb.bb_instructions).inst_id ==>
         i = LAST bb.bb_instructions) ==>
    let scan_result = scan_block_memzero dfg bb;
        groups = scan_result.mz_flushed;
        nop_set = nop_ids_of_groups dfg Mem2Mem bb.bb_instructions groups;
        rep_map = rep_map_of_groups bb.bb_instructions groups
    in ~MEM (LAST bb.bb_instructions).inst_id nop_set /\
       ALOOKUP rep_map (LAST bb.bb_instructions).inst_id = NONE
Proof
  rw[LET_THM] >> rpt conj_tac
  >- (strip_tac >> imp_res_tac nop_ids_mem >>
      drule scan_block_memzero_ids_from_bb >> disch_then drule >> strip_tac >>
      metis_tac[term_unique_contradiction])
  >> (qmatch_goalsub_abbrev_tac `ALOOKUP rm key = NONE` >>
      Cases_on `ALOOKUP rm key` >> simp[] >>
      gvs[Abbr `rm`, Abbr `key`] >>
      imp_res_tac rep_map_mem >>
      drule scan_block_memzero_ids_from_bb >> disch_then drule >> strip_tac >>
      metis_tac[term_unique_contradiction])
QED

(* Weakened mode scan: terminator ID not in scan results *)
(* Core lemma: scan group IDs never include the terminator's ID *)
Theorem scan_group_id_not_terminator[local]:
  !dfg fn bb mode cg id.
    dfg = dfg_build_function fn /\
    fn_inst_wf fn /\ fn_inst_ids_distinct fn /\
    bb.bb_instructions <> [] /\
    is_terminator (LAST bb.bb_instructions).inst_opcode /\
    (!i. MEM i bb.bb_instructions /\
         i.inst_id = (LAST bb.bb_instructions).inst_id ==>
         i = LAST bb.bb_instructions) /\
    MEM (LAST bb.bb_instructions) (fn_insts fn) /\
    MEM cg (scan_block dfg mode bb).ss_flushed /\
    MEM id cg.cg_inst_ids ==>
    id <> (LAST bb.bb_instructions).inst_id
Proof
  rpt strip_tac >>
  drule_all scan_block_ids_from_fn >> strip_tac
  >- metis_tac[term_unique_contradiction]
  >> (`inst = LAST bb.bb_instructions`
        by metis_tac[fn_insts_id_unique] >>
      gvs[] >> imp_res_tac fn_inst_wf_terminator_no_outputs >> gvs[])
QED

Theorem term_id_not_in_mode_scan_weak:
  !dfg fn bb mode.
    dfg = dfg_build_function fn /\
    fn_inst_wf fn /\ wf_function fn /\ fn_inst_ids_distinct fn /\
    bb.bb_instructions <> [] /\
    is_terminator (LAST bb.bb_instructions).inst_opcode /\
    (!i. MEM i bb.bb_instructions /\
         i.inst_id = (LAST bb.bb_instructions).inst_id ==>
         i = LAST bb.bb_instructions) /\
    MEM (LAST bb.bb_instructions) (fn_insts fn) ==>
    let scan_result = scan_block dfg mode bb;
        groups = scan_result.ss_flushed;
        nop_set = nop_ids_of_groups dfg mode bb.bb_instructions groups;
        rep_map = rep_map_of_groups bb.bb_instructions groups
    in ~MEM (LAST bb.bb_instructions).inst_id nop_set /\
       ALOOKUP rep_map (LAST bb.bb_instructions).inst_id = NONE
Proof
  rpt gen_tac >> strip_tac >>
  CONV_TAC (SIMP_CONV (srw_ss()) [LET_THM]) >>
  rpt conj_tac
  >- (
    strip_tac >> imp_res_tac nop_ids_mem >>
    metis_tac[scan_group_id_not_terminator])
  >> (
    qmatch_goalsub_abbrev_tac `ALOOKUP rm key = NONE` >>
    Cases_on `ALOOKUP rm key` >> simp[] >>
    gvs[Abbr `rm`, Abbr `key`] >>
    imp_res_tac rep_map_mem >>
    metis_tac[scan_group_id_not_terminator])
QED

(* Helper: dload transform preserves instruction IDs *)
Theorem dload_preserves_ids:
  !dfg bb.
    MAP (\i. i.inst_id) (transform_block_dload dfg bb).bb_instructions =
    MAP (\i. i.inst_id) bb.bb_instructions
Proof
  rw[transform_block_dload_def, LET_THM, MAP_MAP_o, combinTheory.o_DEF,
     transform_dload_inst_def] >>
  simp[MAP_EQ_f] >> rpt strip_tac >>
  rpt IF_CASES_TAC >> gvs[mk_nop_from_def] >>
  rpt CASE_TAC >> gvs[mk_dloadbytes_inst_def]
QED

Theorem transform_dload_inst_unchanged:
  !pairs inst.
    (!dp. MEM dp pairs ==> dp.dp_dload_id <> inst.inst_id /\
                              dp.dp_mstore_id <> inst.inst_id) ==>
    transform_dload_inst pairs inst = inst
Proof
  rpt strip_tac >>
  `!ps. (!dp. MEM dp ps ==> dp.dp_mstore_id <> inst.inst_id) ==>
        FIND (\dp. dp.dp_mstore_id = inst.inst_id) ps = NONE` by
    (Induct >> simp[FIND_thm] >> metis_tac[]) >>
  simp[transform_dload_inst_def, EXISTS_MEM] >> metis_tac[]
QED

Theorem selected_dload_inst_unchanged:
  !fn src insts inst.
    fn_inst_ids_distinct fn /\ MEM src fn.fn_blocks /\
    (!i. MEM i insts ==> MEM i src.bb_instructions) /\
    MEM inst (fn_insts fn) /\ inst.inst_opcode <> DLOAD /\
    inst.inst_opcode <> MSTORE ==>
    transform_dload_inst
      (find_dload_pairs (dfg_build_function fn) insts) inst = inst
Proof
  rpt strip_tac >> irule transform_dload_inst_unchanged >>
  gen_tac >> disch_tac >> conj_tac
  >- (drule find_dload_pairs_mem >> strip_tac >>
      drule find_dload_pair_dload_id >> strip_tac >>
      `MEM inst' (fn_insts fn)` by metis_tac[MEM_fn_insts] >>
      metis_tac[fn_insts_id_unique]) >>
  drule find_dload_pairs_mem >> strip_tac >>
  drule find_dload_pair_mstore_in_uses >> strip_tac >>
  `MEM use_inst (dfg_get_uses (dfg_build_function fn) out_var)` by simp[] >>
  drule dfg_build_function_uses_sound >> strip_tac >>
  metis_tac[fn_insts_id_unique]
QED

Theorem transform_block_dload_last:
  !fn src insts bb.
    fn_inst_ids_distinct fn /\ MEM src fn.fn_blocks /\
    (!i. MEM i insts ==> MEM i src.bb_instructions) /\
    MEM bb fn.fn_blocks /\ bb_well_formed bb ==>
    LAST (transform_block_dload
      (find_dload_pairs (dfg_build_function fn) insts) bb).bb_instructions =
    LAST bb.bb_instructions
Proof
  rpt strip_tac >>
  `bb.bb_instructions <> []` by fs[bb_well_formed_def] >>
  simp[transform_block_dload_def, LAST_MAP] >>
  irule selected_dload_inst_unchanged >> simp[] >>
  `MEM (LAST bb.bb_instructions) (fn_insts fn)` by
    metis_tac[MEM_fn_insts, MEM_LAST_NOT_NIL] >>
  `is_terminator (LAST bb.bb_instructions).inst_opcode` by
    fs[bb_well_formed_def] >>
  metis_tac[is_terminator_def]
QED

(* apply_memzero_inst always returns a non-empty list *)
Theorem apply_memzero_inst_nonempty:
  !nop_set rep_map x. apply_memzero_inst nop_set rep_map x <> []
Proof
  rw[apply_memzero_inst_def] >> rpt CASE_TAC
QED

(* apply_groups_inst always returns a non-empty list *)
Theorem apply_groups_inst_nonempty:
  !mode nop_set rep_map x. apply_groups_inst mode nop_set rep_map x <> []
Proof
  rw[apply_groups_inst_def] >> rpt CASE_TAC
QED

Theorem map_bb_well_formed[local]:
  !f bb.
    bb_well_formed bb /\
    (!inst. (f inst).inst_id = inst.inst_id) /\
    (is_terminator (LAST bb.bb_instructions).inst_opcode ==>
      f (LAST bb.bb_instructions) = LAST bb.bb_instructions) /\
    (!inst. MEM inst bb.bb_instructions /\
            ~is_terminator inst.inst_opcode ==>
      ~is_terminator (f inst).inst_opcode) /\
    (!inst. MEM inst bb.bb_instructions /\
            inst.inst_opcode = PHI ==> (f inst).inst_opcode = PHI) /\
    (!inst. MEM inst bb.bb_instructions /\
            inst.inst_opcode <> PHI ==> (f inst).inst_opcode <> PHI)
    ==>
    bb_well_formed (bb with bb_instructions := MAP f bb.bb_instructions)
Proof
  rw[bb_well_formed_def] >>
  gvs[LAST_MAP, EL_MAP] >>
  rpt strip_tac >| [
    (* Goal 1: i = PRE (LENGTH ...) — contrapositive of terminator *)
    first_x_assum irule >> simp[] >>
    CCONTR_TAC >> fs[] >>
    imp_res_tac EL_MEM >> res_tac,
    (* Goal 2: (f ...❲i❳).inst_opcode = PHI — PHI prefix transfer *)
    CCONTR_TAC >> fs[] >>
    imp_res_tac LESS_TRANS >>
    imp_res_tac EL_MEM >>
    res_tac >> metis_tac[]
  ]
QED

Theorem transform_block_dload_wf:
  !fn src insts bb.
    fn_inst_ids_distinct fn /\ MEM src fn.fn_blocks /\
    (!i. MEM i insts ==> MEM i src.bb_instructions) /\
    MEM bb fn.fn_blocks /\ bb_well_formed bb ==>
    bb_well_formed (transform_block_dload
      (find_dload_pairs (dfg_build_function fn) insts) bb)
Proof
  rpt strip_tac >> simp[transform_block_dload_def] >>
  irule map_bb_well_formed >> simp[] >> rpt conj_tac
  >- (gen_tac >> simp[transform_dload_inst_def] >>
      IF_CASES_TAC >> simp[mk_nop_from_def] >>
      CASE_TAC >> simp[mk_dloadbytes_inst_def])
  >- (gen_tac >> strip_tac >> simp[transform_dload_inst_def] >>
      IF_CASES_TAC >> simp[mk_nop_from_def, is_terminator_def] >>
      CASE_TAC >> simp[mk_dloadbytes_inst_def, is_terminator_def])
  >- (gen_tac >> strip_tac >> simp[transform_dload_inst_def] >>
      IF_CASES_TAC >> simp[mk_nop_from_def] >>
      CASE_TAC >> simp[mk_dloadbytes_inst_def])
  >- (rpt strip_tac >>
      `transform_dload_inst
        (find_dload_pairs (dfg_build_function fn) insts) inst = inst` by
        (irule selected_dload_inst_unchanged >> simp[] >>
         metis_tac[MEM_fn_insts]) >> simp[])
  >> strip_tac >> irule selected_dload_inst_unchanged >> simp[] >>
     `MEM (LAST bb.bb_instructions) (fn_insts fn)` by
       metis_tac[MEM_fn_insts, MEM_LAST_NOT_NIL, bb_well_formed_def] >>
     metis_tac[is_terminator_def]
QED

Theorem dload_function_insts:
  !pairs fn.
    fn_insts (fn with fn_blocks := MAP (transform_block_dload pairs) fn.fn_blocks) =
    MAP (transform_dload_inst pairs) (fn_insts fn)
Proof
  rpt gen_tac >> simp[fn_insts_def] >>
  Q.SPEC_TAC (`fn.fn_blocks`, `bbs`) >> Induct >>
  simp[fn_insts_blocks_def, transform_block_dload_def]
QED

Theorem dload_function_ids:
  !pairs fn.
    fn_inst_ids_distinct
      (fn with fn_blocks := MAP (transform_block_dload pairs) fn.fn_blocks) =
    fn_inst_ids_distinct fn
Proof
  simp[fn_inst_ids_distinct_def, MAP_MAP_o, combinTheory.o_DEF,
       dload_preserves_ids]
QED

Theorem dload_function_labels:
  !pairs fn.
    fn_labels (fn with fn_blocks := MAP (transform_block_dload pairs) fn.fn_blocks) =
    fn_labels fn
Proof
  simp[fn_labels_def, MAP_MAP_o, combinTheory.o_DEF]
QED

Theorem dload_function_el:
  !pairs fn n.
    n < LENGTH fn.fn_blocks ==>
    EL n (fn with fn_blocks := MAP (transform_block_dload pairs) fn.fn_blocks).fn_blocks =
    transform_block_dload pairs (EL n fn.fn_blocks)
Proof
  simp[EL_MAP]
QED

Theorem dload_function_inst_wf:
  !pairs fn.
    fn_inst_wf fn ==>
    fn_inst_wf (fn with fn_blocks := MAP (transform_block_dload pairs) fn.fn_blocks)
Proof
  rw[fn_inst_wf_def, MEM_MAP] >>
  `EVERY inst_wf y.bb_instructions` by metis_tac[EVERY_MEM] >>
  drule transform_block_dload_inst_wf >>
  simp[EVERY_MEM] >> metis_tac[]
QED

Theorem selected_dload_succs:
  !fn src insts bb.
    fn_inst_ids_distinct fn /\ MEM src fn.fn_blocks /\
    (!i. MEM i insts ==> MEM i src.bb_instructions) /\
    MEM bb fn.fn_blocks /\ bb_well_formed bb ==>
    bb_succs (transform_block_dload
      (find_dload_pairs (dfg_build_function fn) insts) bb) = bb_succs bb
Proof
  rpt strip_tac >> irule bb_succs_same_last_general >>
  `LAST (transform_block_dload
     (find_dload_pairs (dfg_build_function fn) insts) bb).bb_instructions =
   LAST bb.bb_instructions` by
    (irule transform_block_dload_last >> simp[] >> qexists_tac `src` >> simp[]) >>
  gvs[transform_block_dload_def, bb_well_formed_def]
QED

Theorem selected_dload_all_reachable:
  wf_function fn /\ all_reachable fn /\ MEM src fn.fn_blocks /\
  (!i. MEM i insts ==> MEM i src.bb_instructions) ==>
  all_reachable (fn with fn_blocks := MAP
    (transform_block_dload
      (find_dload_pairs (dfg_build_function fn) insts)) fn.fn_blocks)
Proof
  strip_tac >>
  qabbrev_tac `bt = transform_block_dload
    (find_dload_pairs (dfg_build_function fn) insts)` >>
  `!bb. MEM bb fn.fn_blocks ==> bb_succs (bt bb) = bb_succs bb` by
    (rpt strip_tac >> simp[Abbr `bt`] >> irule selected_dload_succs >>
     fs[wf_function_def, EVERY_MEM] >> qexists_tac `src` >> simp[]) >>
  `fn_cfg_edge (fn with fn_blocks := MAP bt fn.fn_blocks) = fn_cfg_edge fn` by
    (simp[FUN_EQ_THM, fn_cfg_edge_def, MEM_MAP, PULL_EXISTS, Abbr `bt`,
          transform_block_dload_label] >> metis_tac[]) >>
  `fn_entry_label (fn with fn_blocks := MAP bt fn.fn_blocks) = fn_entry_label fn` by
    (Cases_on `fn.fn_blocks` >>
     simp[fn_entry_label_def, entry_block_def, Abbr `bt`, transform_block_dload_label]) >>
  fs[all_reachable_def, fn_reachable_def, MEM_MAP] >>
  rpt strip_tac >> gvs[Abbr `bt`, transform_block_dload_label] >> metis_tac[]
QED

Theorem selected_dload_function_wf:
  !fn src insts.
    wf_function fn /\ MEM src fn.fn_blocks /\
    (!i. MEM i insts ==> MEM i src.bb_instructions) ==>
    wf_function (fn with fn_blocks := MAP
      (transform_block_dload
        (find_dload_pairs (dfg_build_function fn) insts)) fn.fn_blocks)
Proof
  rpt strip_tac >>
  fs[wf_function_def] >>
  simp[wf_function_def, dload_function_ids, dload_function_labels,
       fn_has_entry_def] >>
  conj_tac >- fs[fn_has_entry_def] >>
  conj_tac >- (rw[MEM_MAP] >> metis_tac[transform_block_dload_wf]) >>
  fs[fn_succs_closed_def] >> rw[MEM_MAP, dload_function_labels] >>
  metis_tac[selected_dload_succs]
QED

Theorem transform_dload_inst_outputs:
  !pairs inst.
    (transform_dload_inst pairs inst).inst_outputs = [] \/
    (transform_dload_inst pairs inst).inst_outputs = inst.inst_outputs
Proof
  rpt gen_tac >> simp[transform_dload_inst_def] >>
  IF_CASES_TAC >> simp[mk_nop_from_def] >>
  CASE_TAC >> simp[mk_dloadbytes_inst_def]
QED

Theorem dload_function_output_mem:
  !pairs fn v.
    MEM v (FLAT (MAP (\i. i.inst_outputs)
      (fn_insts (fn with fn_blocks := MAP (transform_block_dload pairs) fn.fn_blocks)))) ==>
    MEM v (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn)))
Proof
  rw[dload_function_insts, MEM_FLAT, MEM_MAP] >>
  metis_tac[transform_dload_inst_outputs, MEM]
QED

Theorem dload_ssa_insts[local]:
  !insts pairs.
    ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) insts)) ==>
    ALL_DISTINCT (FLAT (MAP (\i. (transform_dload_inst pairs i).inst_outputs) insts))
Proof
  Induct >> simp[ALL_DISTINCT_APPEND] >> gen_tac >> strip_tac >>
  Cases_on `(transform_dload_inst pairs h).inst_outputs = []` >> simp[] >>
  `(transform_dload_inst pairs h).inst_outputs = h.inst_outputs` by
    metis_tac[transform_dload_inst_outputs] >> simp[] >>
  rpt strip_tac >> gvs[MEM_FLAT, MEM_MAP] >>
  metis_tac[transform_dload_inst_outputs, MEM]
QED

Theorem dload_function_ssa:
  !pairs fn.
    ssa_form fn ==>
    ssa_form (fn with fn_blocks := MAP (transform_block_dload pairs) fn.fn_blocks)
Proof
  simp[ssa_form_def, dload_function_insts, MAP_MAP_o, combinTheory.o_DEF,
       dload_ssa_insts]
QED

(* ===== PHI exclusion from scan groups ===== *)

(* Stronger scan_store_has_id: dfg lookups come from ss_loads *)
Theorem scan_store_has_id_strong[local]:
  !dfg mode ss inst id.
    scan_has_id (scan_store dfg mode ss inst) id ==>
    scan_has_id ss id \/
    inst.inst_id = id \/
    (?v li. v IN FDOM ss.ss_loads /\
            dfg_get_def dfg v = SOME li /\ li.inst_id = id)
Proof
  rpt gen_tac >>
  namedCases_on `inst.inst_operands` ["", "dst rest"] >>
  simp[scan_store_def, hard_barrier_has_id] >>
  namedCases_on `rest` ["", "value tail"] >> simp[hard_barrier_has_id] >>
  Cases_on `tail` >> simp[hard_barrier_has_id] >>
  namedCases_on `operand_var value` ["", "vname"] >> simp[hard_barrier_has_id] >>
  Cases_on `operand_lit_val dst` >> simp[hard_barrier_has_id] >>
  Cases_on `FLOOKUP ss.ss_loads vname` >> simp[hard_barrier_has_id] >>
  Cases_on `dfg_get_def dfg vname` >> simp[] >>
  rpt (IF_CASES_TAC >> simp[]) >>
  simp[scan_has_id_add_copy, flush_hazards_has_id, invalidate_loads_has_id] >>
  strip_tac >> gvs[MEM_APPEND, flookup_thm] >> metis_tac[]
QED

(* Stronger scan_inst_has_id: direct adds have specific opcodes,
   dfg lookups connected to ss_loads *)
Theorem scan_inst_has_id_strong[local]:
  !dfg mode ss inst id.
    scan_has_id (scan_inst dfg mode ss inst) id ==>
    scan_has_id ss id \/
    (inst.inst_id = id /\ inst.inst_opcode = MSTORE) \/
    (inst.inst_id = id /\ inst.inst_opcode = mode_copy_opcode mode) \/
    (?v li. v IN FDOM ss.ss_loads /\
            dfg_get_def dfg v = SOME li /\ li.inst_id = id)
Proof
  rpt gen_tac >> simp[scan_inst_def] >>
  rpt IF_CASES_TAC >> gvs[] >> strip_tac >>
  imp_res_tac scan_load_has_id >>
  imp_res_tac scan_store_has_id_strong >>
  imp_res_tac scan_bulk_copy_has_id >>
  gvs[hard_barrier_has_id] >>
  metis_tac[]
QED

(* FOLDL version: IDs come from MSTORE/copy insts, or from dfg lookups
   where the variable was in ss_loads at that point *)
Theorem scan_foldl_ids_inv_strong[local]:
  !dfg mode insts ss id.
    scan_has_id (FOLDL (scan_inst dfg mode) ss insts) id ==>
    scan_has_id ss id \/
    (?inst. MEM inst insts /\ inst.inst_id = id /\
            (inst.inst_opcode = MSTORE \/
             inst.inst_opcode = mode_copy_opcode mode)) \/
    (?v li. dfg_get_def dfg v = SOME li /\ li.inst_id = id /\
            (v IN FDOM ss.ss_loads \/
             (?load_inst. MEM load_inst insts /\
                          load_inst.inst_opcode = mode_load_opcode mode /\
                          MEM v load_inst.inst_outputs)))
Proof
  Induct_on `insts` >> simp[] >>
  rpt gen_tac >> strip_tac >>
  first_x_assum drule >> strip_tac >> gvs[]
  >- (drule scan_inst_has_id_strong >> strip_tac >> gvs[] >> metis_tac[])
  >- metis_tac[]
  >- metis_tac[]
  >- (drule scan_inst_loads_inv >> strip_tac >> gvs[] >> metis_tac[]) >>
  metis_tac[]
QED

Theorem mm_scan_group_id_source:
  MEM cg (scan_block dfg mode bb).ss_flushed /\
  MEM id cg.cg_inst_ids ==>
  (?i. MEM i bb.bb_instructions /\ i.inst_id = id /\
       (i.inst_opcode = MSTORE \/ i.inst_opcode = mode_copy_opcode mode)) \/
  (?v i load. dfg_get_def dfg v = SOME i /\ i.inst_id = id /\
      MEM load bb.bb_instructions /\ load.inst_opcode = mode_load_opcode mode /\
      MEM v load.inst_outputs)
Proof
  rw[scan_block_def, LET_THM] >>
  `scan_has_id (hard_barrier (FOLDL (scan_inst dfg mode)
    empty_scan_state bb.bb_instructions)) id` by
    (fs[scan_has_id_def, hard_barrier_def, MEM_APPEND] >> metis_tac[]) >>
  gvs[hard_barrier_has_id] >>
  drule scan_foldl_ids_inv_strong >>
  simp[scan_has_id_def, empty_scan_state_def, FDOM_FEMPTY] >> metis_tac[]
QED

(* Scan block IDs: strong version with opcode + ss_loads connection *)
Theorem scan_block_ids_from_fn_strong[local]:
  !dfg mode fn bb cg id.
    dfg = dfg_build_function fn /\
    MEM cg (scan_block dfg mode bb).ss_flushed /\
    MEM id cg.cg_inst_ids ==>
    (?inst. MEM inst bb.bb_instructions /\ inst.inst_id = id /\
            (inst.inst_opcode = MSTORE \/
             inst.inst_opcode = mode_copy_opcode mode)) \/
    (?inst v load_inst. MEM inst (fn_insts fn) /\ inst.inst_id = id /\
              MEM v inst.inst_outputs /\
              MEM load_inst bb.bb_instructions /\
              load_inst.inst_opcode = mode_load_opcode mode /\
              MEM v load_inst.inst_outputs)
Proof
  rpt strip_tac >> gvs[] >>
  drule_all mm_scan_group_id_source >> strip_tac >> gvs[] >>
  imp_res_tac dfg_build_function_correct >> metis_tac[]
QED

(* FOLDL version for memzero *)
Theorem scan_memzero_foldl_ids_inv_strong[local]:
  !dfg insts mz id.
    memzero_has_id (FOLDL (scan_inst_memzero dfg) mz insts) id ==>
    memzero_has_id mz id \/
    (?inst. MEM inst insts /\ inst.inst_id = id /\
            (inst.inst_opcode = MSTORE \/ inst.inst_opcode = CALLDATACOPY))
Proof
  Induct_on `insts` >> simp[] >>
  rpt gen_tac >> strip_tac >>
  `memzero_has_id (FOLDL (scan_inst_memzero dfg)
     (scan_inst_memzero dfg mz h) insts) id`
    by (simp[memzero_has_id_def] >> metis_tac[]) >>
  first_x_assum drule >> simp[memzero_has_id_def] >>
  metis_tac[scan_inst_memzero_has_id_strong, memzero_has_id_def]
QED

(* Memzero scan group IDs come from MSTORE/CALLDATACOPY instructions *)
Theorem scan_block_memzero_ids_from_bb_strong[local]:
  !dfg bb cg id.
    MEM cg (scan_block_memzero dfg bb).mz_flushed /\
    MEM id cg.cg_inst_ids ==>
    ?inst. MEM inst bb.bb_instructions /\ inst.inst_id = id /\
           (inst.inst_opcode = MSTORE \/ inst.inst_opcode = CALLDATACOPY)
Proof
  rw[scan_block_memzero_def, LET_THM] >>
  gvs[memzero_barrier_def, MEM_APPEND] >>
  mp_tac (Q.SPECL [`dfg`, `bb.bb_instructions`,
    `empty_memzero_state`, `id`] scan_memzero_foldl_ids_inv_strong) >>
  (impl_tac >- (simp[memzero_has_id_def] >> metis_tac[])) >>
  strip_tac >> gvs[empty_memzero_state_def, memzero_has_id_def] >>
  metis_tac[]
QED

(* ALL_DISTINCT on FLAT: elements from different sublists are disjoint *)
(* PHI IDs never appear in mode scan groups.
   Works for intermediate blocks where ALL_DISTINCT may be lost:
   requires per-PHI uniqueness + mode_load with outputs in fn_insts.
   The inst_outputs <> [] weakening is safe because scan_block_ids_from_fn_strong
   case 3 requires MEM v load_inst.inst_outputs (so outputs must be non-empty). *)
Theorem phi_id_not_in_mode_scan_gen[local]:
  !dfg fn mode bb cg id.
    dfg = dfg_build_function fn /\
    ssa_form fn /\ fn_inst_ids_distinct fn /\
    (* PHI instructions have unique IDs in the block *)
    (!phi_inst i. MEM phi_inst bb.bb_instructions /\
                  phi_inst.inst_opcode = PHI /\
                  MEM i bb.bb_instructions /\
                  i.inst_id = phi_inst.inst_id ==> i = phi_inst) /\
    (* PHI instructions are in fn_insts *)
    (!i. MEM i bb.bb_instructions /\ i.inst_opcode = PHI ==>
         MEM i (fn_insts fn)) /\
    (* mode_load instructions with outputs are in fn_insts *)
    (!i. MEM i bb.bb_instructions /\
         i.inst_opcode = mode_load_opcode mode /\
         i.inst_outputs <> [] ==>
         MEM i (fn_insts fn)) /\
    MEM cg (scan_block dfg mode bb).ss_flushed /\
    MEM id cg.cg_inst_ids ==>
    !phi_inst. MEM phi_inst bb.bb_instructions /\
               phi_inst.inst_opcode = PHI ==>
    phi_inst.inst_id <> id
Proof
  rpt strip_tac >>
  drule_all scan_block_ids_from_fn_strong >> strip_tac
  >- (CCONTR_TAC >> gvs[] >>
      `inst = phi_inst` by metis_tac[] >> gvs[])
  >- (CCONTR_TAC >> gvs[] >>
      `inst = phi_inst` by metis_tac[] >> gvs[] >>
      Cases_on `mode` >> gvs[mode_copy_opcode_def]) >>
  (* Case 3: id from dfg_get_def — inst is in fn_insts, load_inst has
     mode_load_opcode so also in fn_insts by precondition *)
  CCONTR_TAC >> gvs[] >>
  `MEM phi_inst (fn_insts fn)` by metis_tac[] >>
  `load_inst.inst_outputs <> []` by
    (Cases_on `load_inst.inst_outputs` >> fs[]) >>
  `MEM load_inst (fn_insts fn)` by metis_tac[] >>
  `inst = phi_inst` by metis_tac[fn_insts_id_unique] >>
  pop_assum SUBST_ALL_TAC >>
  `load_inst = phi_inst` by (
    match_mp_tac ssa_unique_output >> qexistsl_tac [`fn`, `v`] >>
    fs[]) >>
  gvs[] >>
  Cases_on `mode` >> gvs[mode_load_opcode_def]
QED

(* PHI IDs never appear in memzero scan groups *)
Theorem phi_id_not_in_memzero_scan[local]:
  !dfg bb cg id.
    ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
    MEM cg (scan_block_memzero dfg bb).mz_flushed /\
    MEM id cg.cg_inst_ids ==>
    !phi_inst. MEM phi_inst bb.bb_instructions /\
               phi_inst.inst_opcode = PHI ==>
    phi_inst.inst_id <> id
Proof
  rpt strip_tac >>
  drule_all scan_block_memzero_ids_from_bb_strong >>
  strip_tac >> CCONTR_TAC >> gvs[] >>
  `inst = phi_inst` by metis_tac[all_distinct_map_inv] >>
  gvs[]
QED

Theorem mm_memzero_group_edits_avoids:
  (!cg. MEM cg groups ==> ~MEM id cg.cg_inst_ids) /\
  memzero_group_edits groups = (ns,rs) ==>
  ~MEM id ns /\ ALOOKUP rs id = NONE
Proof
  simp[memzero_group_edits_def] >>
  `!gs nops reps nops' reps'.
    (!cg. MEM cg gs ==> ~MEM id cg.cg_inst_ids) /\
    ~MEM id nops /\ ALOOKUP reps id = NONE /\
    FOLDL (\(nops,reps) cg.
      case REVERSE cg.cg_inst_ids of
        [] => (nops,reps)
      | rep :: earlier => (REVERSE earlier ++ nops,(rep,cg)::reps))
      (nops,reps) gs = (nops',reps') ==>
    ~MEM id nops' /\ ALOOKUP reps' id = NONE` by
    (Induct >> simp[] >> rpt gen_tac >>
     Cases_on `REVERSE h.cg_inst_ids` >> simp[]
     >- (strip_tac >>
         first_x_assum (qspecl_then [`nops`,`reps`,`nops'`,`reps'`] mp_tac) >> simp[]) >>
     rename1 `REVERSE h.cg_inst_ids = rep::earlier` >> strip_tac >>
     `~MEM id (rep::earlier)` by metis_tac[MEM_REVERSE] >>
     first_x_assum (qspecl_then
       [`REVERSE earlier ++ nops`,`(rep,h)::reps`,`nops'`,`reps'`] mp_tac) >>
     fs[MEM_APPEND]) >>
  disch_tac >> first_x_assum (qspecl_then [`groups`,`[]`,`[]`,`ns`,`rs`] mp_tac) >>
  simp[]
QED

Theorem mm_memzero_groups_protected:
  (!i. MEM i bb.bb_instructions /\ i.inst_id = inst.inst_id ==> i = inst) /\
  MEM inst bb.bb_instructions /\
  (inst.inst_opcode = PHI \/ is_terminator inst.inst_opcode) /\
  MEM cg (scan_block_memzero dfg bb).mz_flushed ==>
  ~MEM inst.inst_id cg.cg_inst_ids
Proof
  rpt strip_tac >>
  drule_all scan_block_memzero_ids_from_bb_strong >> strip_tac >>
  `inst' = inst` by metis_tac[] >>
  gvs[is_terminator_def]
QED

(* Memzero sub-transform preserves bb_well_formed *)
Theorem transform_block_memzero_wf:
  !dfg bb.
    ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
    bb_well_formed bb ==>
    bb_well_formed (transform_block_memzero dfg bb)
Proof
  rpt strip_tac >>
  `bb.bb_instructions <> []` by fs[bb_well_formed_def] >>
  simp[transform_block_memzero_def, LET_THM] >>
  pairarg_tac >> simp[] >>
  irule flat_map_bb_well_formed >> simp[] >> rpt conj_tac >| [
    simp[apply_memzero_inst_nonempty],
    rw[apply_memzero_inst_def, EVERY_DEF] >> rpt CASE_TAC >>
    simp[mk_nop_from_def, is_terminator_def, mk_zero_store_inst_def,
         mk_calldatasize_inst_def, mk_memzero_calldatacopy_def, LET_THM],
    rw[apply_memzero_inst_def, EVERY_DEF] >> rpt CASE_TAC >>
    simp[mk_nop_from_def, mk_zero_store_inst_def,
         mk_calldatasize_inst_def, mk_memzero_calldatacopy_def, LET_THM],
    rpt strip_tac >>
    rename1 `memzero_group_edits _ = (ns,rs)` >>
    `apply_memzero_inst ns rs inst = [inst]` suffices_by simp[] >>
    irule apply_memzero_inst_identity >>
    irule mm_memzero_group_edits_avoids >>
    goal_assum (drule_at Any) >> metis_tac[mm_memzero_groups_protected, all_distinct_map_inv],
    rpt strip_tac >> irule apply_memzero_inst_identity >>
    irule mm_memzero_group_edits_avoids >>
    goal_assum (drule_at Any) >>
    metis_tac[mm_memzero_groups_protected, all_distinct_map_inv, MEM_LAST_NOT_NIL]
  ]
QED

(* Wrapper around phi_id_not_in_mode_scan_gen with fewer hypotheses.
   Bundles fn-level facts so callers only provide block-level facts.
   This avoids metis_tac timeout when used inside proof branches. *)
Theorem mode_phi_exclusion[local]:
  !fn dfg mode bb phi_inst cg id'.
    dfg = dfg_build_function fn /\
    ssa_form fn /\ fn_inst_ids_distinct fn /\
    (!phi_inst i. MEM phi_inst bb.bb_instructions /\
                  phi_inst.inst_opcode = PHI /\
                  MEM i bb.bb_instructions /\
                  i.inst_id = phi_inst.inst_id ==> i = phi_inst) /\
    (!i. MEM i bb.bb_instructions /\ i.inst_opcode = PHI ==>
         MEM i (fn_insts fn)) /\
    (!i. MEM i bb.bb_instructions /\
         i.inst_opcode = mode_load_opcode mode /\
         i.inst_outputs <> [] ==>
         MEM i (fn_insts fn)) /\
    MEM phi_inst bb.bb_instructions /\ phi_inst.inst_opcode = PHI /\
    MEM cg (scan_block dfg mode bb).ss_flushed /\
    MEM id' cg.cg_inst_ids ==>
    phi_inst.inst_id <> id'
Proof
  rpt gen_tac >> strip_tac >>
  irule phi_id_not_in_mode_scan_gen >>
  conj_tac >- fs[] >>
  qexistsl_tac [`bb`, `cg`, `dfg`, `fn`, `mode`] >> fs[]
QED

(* Mode sub-transform preserves bb_well_formed.
   Weakened: mode_load precondition requires inst_outputs <> [] (needed for
   intermediate blocks where dload creates empty-output DLOADBYTES). *)
Theorem mm_copy_group_block_wf[local]:
  (!st rep out u.
    apply mode [(rep.inst_id,cg)] st rep = (out,u) /\
    rep.inst_opcode <> PHI /\ ~is_terminator rep.inst_opcode ==>
    out <> [] /\ EVERY (\i. i.inst_opcode <> PHI /\ ~is_terminator i.inst_opcode) out) /\
  bb_well_formed bb /\
  (!i. MEM i bb.bb_instructions /\ (i.inst_opcode = PHI \/ is_terminator i.inst_opcode) ==>
       ~MEM i.inst_id cg.cg_inst_ids) /\
  mm_apply_copy_group apply mode (bb.bb_instructions,dfg,s) cg = (ys,g,t) ==>
  bb_well_formed (bb with bb_instructions := ys) /\
  LAST ys = LAST bb.bb_instructions /\
  (!i. MEM i ys /\ i.inst_opcode = PHI ==> MEM i bb.bb_instructions)
Proof
  strip_tac >>
  qpat_x_assum `mm_apply_copy_group _ _ _ _ = _` mp_tac >>
  simp[mm_apply_copy_group_def] >>
  Cases_on `FIND (\i. MEM i.inst_id cg.cg_inst_ids) (REVERSE bb.bb_instructions)` >>
  simp[] >- (strip_tac >> gvs[] >> Cases_on `bb` >> fs[]) >>
  rename1 `FIND _ _ = SOME rep` >>
  `MEM rep bb.bb_instructions /\ MEM rep.inst_id cg.cg_inst_ids` by
    (qpat_x_assum `FIND _ _ = SOME _` (fn th =>
      assume_tac (MATCH_MP FIND_P th) >> assume_tac (MATCH_MP FIND_MEM th)) >>
     fs[MEM_REVERSE]) >>
  `rep.inst_opcode <> PHI /\ ~is_terminator rep.inst_opcode` by metis_tac[] >>
  Cases_on `apply mode [(rep.inst_id,cg)] s rep` >> simp[] >>
  rename1 `apply mode _ s rep = (out,u)` >>
  strip_tac >> gvs[] >>
  qmatch_goalsub_abbrev_tac `FLAT (MAP emit bb.bb_instructions)` >>
  `out <> [] /\ EVERY (\i. i.inst_opcode <> PHI /\ ~is_terminator i.inst_opcode) out` by
    (qpat_x_assum `!st rep out u. _` drule >> simp[]) >>
  `!i. ~MEM i.inst_id cg.cg_inst_ids ==> emit i = [i]` by
    (simp[Abbr `emit`] >> gen_tac >> strip_tac >>
     `i.inst_id <> rep.inst_id` by metis_tac[] >> simp[] >>
     metis_tac[nop_ids_of_group_subset, SUBSET_DEF]) >>
  `!i. emit i = [i] \/
    emit i <> [] /\ EVERY (\j. j.inst_opcode <> PHI /\ ~is_terminator j.inst_opcode) (emit i)` by
    (simp[Abbr `emit`] >> rw[mk_nop_from_def, is_terminator_def]) >>
  `!i. emit i <> []` by
    (gen_tac >> qpat_assum `!i. emit i = [i] \/ _` (qspec_then `i` strip_assume_tac) >> simp[]) >>
  `!i. MEM i bb.bb_instructions /\ i.inst_opcode = PHI ==> emit i = [i]` by
    metis_tac[] >>
  `bb.bb_instructions <> [] /\ is_terminator (LAST bb.bb_instructions).inst_opcode` by
    fs[bb_well_formed_def] >>
  `emit (LAST bb.bb_instructions) = [LAST bb.bb_instructions]` by
    metis_tac[MEM_LAST_NOT_NIL] >>
  conj_tac
  >- (irule flat_map_bb_well_formed >> simp[] >>
      conj_tac
      >- (rpt strip_tac >>
          qpat_assum `!i. emit i = [i] \/ _` (qspec_then `inst` strip_assume_tac) >>
          fs[EVERY_MEM]) >>
      rpt strip_tac >>
      qpat_assum `!i. emit i = [i] \/ _` (qspec_then `inst` strip_assume_tac) >>
      fs[EVERY_MEM]) >>
  conj_tac
  >- (irule last_flat_map_singleton >> simp[]) >>
  rw[MEM_FLAT, MEM_MAP] >>
  qpat_x_assum `!i. emit i = [i] \/ _` (qspec_then `y` strip_assume_tac) >>
  fs[EVERY_MEM] >> metis_tac[]
QED

Theorem mm_copy_groups_block_wf:
  !groups bb dfg s ys g t.
    (!cg st rep out u.
      apply mode [(rep.inst_id,cg)] st rep = (out,u) /\
      rep.inst_opcode <> PHI /\ ~is_terminator rep.inst_opcode ==>
      out <> [] /\ EVERY (\i. i.inst_opcode <> PHI /\ ~is_terminator i.inst_opcode) out) /\
    bb_well_formed bb /\
    (!i. MEM i bb.bb_instructions /\ (i.inst_opcode = PHI \/ i = LAST bb.bb_instructions) ==>
         !cg. MEM cg groups ==> ~MEM i.inst_id cg.cg_inst_ids) /\
    FOLDL (mm_apply_copy_group apply mode) (bb.bb_instructions,dfg,s) groups = (ys,g,t) ==>
    bb_well_formed (bb with bb_instructions := ys) /\ LAST ys = LAST bb.bb_instructions
Proof
  Induct >- simp[] >>
  simp[] >> rpt gen_tac >> strip_tac >>
  qabbrev_tac `mid = mm_apply_copy_group apply mode (bb.bb_instructions,dfg,s) h` >>
  PairCases_on `mid` >>
  qpat_x_assum `Abbrev _` (assume_tac o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  `!i. MEM i bb.bb_instructions /\ is_terminator i.inst_opcode ==> i = LAST bb.bb_instructions` by
    (rpt strip_tac >>
     qpat_x_assum `MEM i _` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
     qpat_x_assum `bb_well_formed bb` (strip_assume_tac o REWRITE_RULE [bb_well_formed_def]) >>
     gvs[] >> qpat_x_assum `!i. i < LENGTH _ /\ is_terminator _ ==> _` drule_all >>
     simp[LAST_EL]) >>
  `!i. MEM i bb.bb_instructions /\ (i.inst_opcode = PHI \/ is_terminator i.inst_opcode) ==>
       ~MEM i.inst_id h.cg_inst_ids` by metis_tac[] >>
  qpat_assum `!cg st rep out u. _` (qspec_then `h` assume_tac) >>
  drule_all mm_copy_group_block_wf >> strip_tac >>
  first_x_assum (qspecl_then [`bb with bb_instructions := mid0`,`mid1`,`mid2`,`ys`,`g`,`t`] mp_tac) >>
  simp[] >> impl_tac
  >- (rpt strip_tac
      >- metis_tac[] >>
      `bb.bb_instructions <> []` by fs[bb_well_formed_def] >>
      metis_tac[MEM_LAST_NOT_NIL]) >>
  strip_tac >> gvs[]
QED

Theorem transform_block_mode_wf:
  !fn dfg mode bb.
    dfg = dfg_build_function fn /\
    fn_inst_wf fn /\ wf_function fn /\
    fn_inst_ids_distinct fn /\ ssa_form fn /\
    bb_well_formed bb /\
    (!i. MEM i bb.bb_instructions /\
         i.inst_id = (LAST bb.bb_instructions).inst_id ==>
         i = LAST bb.bb_instructions) /\
    (!phi_inst i. MEM phi_inst bb.bb_instructions /\
                  phi_inst.inst_opcode = PHI /\
                  MEM i bb.bb_instructions /\
                  i.inst_id = phi_inst.inst_id ==> i = phi_inst) /\
    (!i. MEM i bb.bb_instructions /\ i.inst_opcode = PHI ==>
         MEM i (fn_insts fn)) /\
    (!i. MEM i bb.bb_instructions /\
         i.inst_opcode = mode_load_opcode mode /\
         i.inst_outputs <> [] ==>
         MEM i (fn_insts fn)) /\
    MEM (LAST bb.bb_instructions) (fn_insts fn) ==>
    bb_well_formed (transform_block_mode dfg mode bb)
Proof
  rpt strip_tac >>
  `bb.bb_instructions <> [] /\
    is_terminator (LAST bb.bb_instructions).inst_opcode` by fs[bb_well_formed_def] >>
  `!i. MEM i bb.bb_instructions /\ (i.inst_opcode = PHI \/ i = LAST bb.bb_instructions) ==>
    !cg. MEM cg (scan_block dfg mode bb).ss_flushed ==> ~MEM i.inst_id cg.cg_inst_ids` by
    (rpt strip_tac
     >- (drule_all mode_phi_exclusion >> simp[]) >>
     drule_all scan_group_id_not_terminator >> simp[]) >>
  `!cg (st:unit) rep out u.
    (\m reps st inst. (apply_groups_inst m [] reps inst,st))
       mode [(rep.inst_id,cg)] st rep = (out,u) /\
    rep.inst_opcode <> PHI /\ ~is_terminator rep.inst_opcode ==>
    out <> [] /\ EVERY (\i. i.inst_opcode <> PHI /\ ~is_terminator i.inst_opcode) out` by
    (rpt gen_tac >> Cases_on `mode` >> simp[apply_groups_inst_def] >>
     rpt IF_CASES_TAC >>
     simp[mk_bulk_copy_inst_def, mk_load_inst_def, mk_mstore_from_load_def,
          mode_copy_opcode_def, mode_load_opcode_def] >>
     strip_tac >> gvs[is_terminator_def]) >>
  simp[transform_block_mode_def, mm_transform_mode_def] >>
  pairarg_tac >> simp[] >>
  drule_at (Pat `FOLDL _ _ _ = _`) mm_copy_groups_block_wf >> gvs[] >>
  disch_then (fn th =>
    qpat_assum `!i. MEM i bb.bb_instructions /\ _ ==> !cg. _`
      (strip_assume_tac o MATCH_MP th)) >> simp[]
QED

(* ===== General FLAT MAP predicate toolkit ===== *)

(* PHI in dload output came from input — dload is MAP, identity on PHI *)
Theorem dload_phi_from:
  !fn bb insts inst.
    fn_inst_ids_distinct fn /\ MEM bb fn.fn_blocks /\
    MEM inst (transform_block_dload
      (find_dload_pairs (dfg_build_function fn) insts) bb).bb_instructions /\
    inst.inst_opcode = PHI ==>
    MEM inst bb.bb_instructions
Proof
  rpt strip_tac >>
  gvs[transform_block_dload_def, transform_dload_inst_def, LET_THM, MEM_MAP] >>
  rpt IF_CASES_TAC >> gvs[mk_nop_from_def, mk_dloadbytes_inst_def] >>
  rpt (CASE_TAC >> gvs[mk_dloadbytes_inst_def])
QED

(* Dload doesn't create mode_load opcodes with non-empty outputs *)
Theorem dload_mode_load_passthrough:
  !fn bb insts inst m.
    fn_inst_ids_distinct fn /\ MEM bb fn.fn_blocks /\
    MEM inst (transform_block_dload
      (find_dload_pairs (dfg_build_function fn) insts) bb).bb_instructions /\
    inst.inst_opcode = mode_load_opcode m /\ inst.inst_outputs <> [] ==>
    MEM inst bb.bb_instructions
Proof
  rpt strip_tac >>
  gvs[transform_block_dload_def, transform_dload_inst_def, LET_THM, MEM_MAP] >>
  rpt IF_CASES_TAC >> gvs[mk_nop_from_def, mk_dloadbytes_inst_def] >>
  rpt (CASE_TAC >> gvs[mk_dloadbytes_inst_def])
QED

Theorem block_outputs_projection:
  !bbs. FLAT (MAP (\i. i.inst_outputs) (fn_insts_blocks bbs)) =
    FLAT (MAP (\bb. FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions)) bbs)
Proof
  Induct >> simp[fn_insts_blocks_def, MAP_APPEND, FLAT_APPEND]
QED

Theorem indexed_replacement_wf:
  !fn n b.
    n < LENGTH fn.fn_blocks /\ wf_function fn /\ bb_well_formed b /\
    b.bb_label = (EL n fn.fn_blocks).bb_label /\
    bb_succs b = bb_succs (EL n fn.fn_blocks) /\
    fn_inst_ids_distinct (fn with fn_blocks := LUPDATE b n fn.fn_blocks) ==>
    wf_function (fn with fn_blocks := LUPDATE b n fn.fn_blocks)
Proof
  rpt strip_tac >>
  `MAP (\bb. bb.bb_label) (LUPDATE b n fn.fn_blocks) =
   MAP (\bb. bb.bb_label) fn.fn_blocks` by
    (simp[LUPDATE_MAP] >> irule LIST_EQ >> simp[EL_LUPDATE, EL_MAP] >>
     rpt strip_tac >> IF_CASES_TAC >> gvs[]) >>
  fs[wf_function_def, fn_labels_def, fn_has_entry_def, fn_succs_closed_def] >>
  simp[] >> conj_tac >- (rw[MEM_LUPDATE] >> metis_tac[MEM_EL]) >>
  rw[MEM_LUPDATE] >> metis_tac[MEM_EL]
QED
