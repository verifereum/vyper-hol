Theory mmDfgProofs
Ancestors
  mmTransform callLayoutDefs dfgCorrectnessProof allocaRemapSSA venomInstIdsProps
  venomInst venomWf venomFnInstsProofs dfgDefs list finite_map sorting dfgUpdateProps

Definition mm_dfg_matches_def:
  mm_dfg_matches dfg insts <=>
    (!v i. dfg_get_def dfg v = SOME i <=>
       MEM i insts /\ MEM v i.inst_outputs) /\
    (!v i. MEM i (dfg_get_uses dfg v) <=>
       MEM i insts /\ MEM v (operand_vars i.inst_operands)) /\
    (!id i. dfg_get_inst_by_id dfg id = SOME i <=>
       MEM i insts /\ i.inst_id = id)
End

Theorem mm_dfg_add_uses[local]:
  !vs dfg. MEM i (dfg_get_uses (dfg_add_uses dfg vs j) v) <=>
    MEM i (dfg_get_uses dfg v) \/ (MEM v vs /\ i = j)
Proof
  Induct >> simp[dfg_add_uses_def, dfg_add_use_mem] >> metis_tac[]
QED

Theorem mm_dfg_add_defs_fields[local]:
  !vs dfg.
    (dfg_add_defs dfg vs i).dfg_uses = dfg.dfg_uses /\
    (dfg_add_defs dfg vs i).dfg_ids = dfg.dfg_ids /\
    dfg_get_def (dfg_add_defs dfg vs i) v =
      if MEM v vs /\ dfg_get_def dfg v = NONE then SOME i else dfg_get_def dfg v
Proof
  Induct >> rw[dfg_add_defs_def] >>
  Cases_on `h IN FDOM dfg.dfg_defs` >> Cases_on `h = v` >>
  fs[dfg_get_def_def, FLOOKUP_UPDATE] >> fs[FLOOKUP_DEF]
QED

Theorem mm_dfg_add_uses_ids[local]:
  !vs dfg. (dfg_add_uses dfg vs i).dfg_ids = dfg.dfg_ids
Proof
  Induct >> simp[dfg_add_uses_def] >> rw[dfg_add_use_def]
QED

Theorem mm_dfg_add_inst_queries[local]:
  (dfg_get_def (dfg_add_inst dfg j) v =
     if MEM v j.inst_outputs /\ dfg_get_def dfg v = NONE then SOME j
     else dfg_get_def dfg v) /\
  (MEM i (dfg_get_uses (dfg_add_inst dfg j) v) <=>
     MEM i (dfg_get_uses dfg v) \/
     (MEM v (operand_vars j.inst_operands) /\ i = j)) /\
  (dfg_get_inst_by_id (dfg_add_inst dfg j) id =
     if j.inst_id = id then SOME j else dfg_get_inst_by_id dfg id)
Proof
  conj_tac >-
    simp[dfg_add_inst_get_def, mm_dfg_add_defs_fields, dfg_add_uses_get_def] >>
  conj_tac >-
    (simp[dfg_add_inst_def, dfg_get_uses_def, mm_dfg_add_defs_fields] >>
     simp[GSYM dfg_get_uses_def, mm_dfg_add_uses]) >>
  simp[dfg_add_inst_def, dfg_get_inst_by_id_def, FLOOKUP_UPDATE,
       mm_dfg_add_defs_fields, mm_dfg_add_uses_ids]
QED

Theorem mm_dfg_remove_use_queries[local]:
  (dfg_get_def (dfg_remove_use dfg u id) v = dfg_get_def dfg v) /\
  (MEM i (dfg_get_uses (dfg_remove_use dfg u id) v) <=>
     MEM i (dfg_get_uses dfg v) /\ (v = u ==> i.inst_id <> id)) /\
  (dfg_get_inst_by_id (dfg_remove_use dfg u id) n = dfg_get_inst_by_id dfg n)
Proof
  Cases_on `u = v` >> gvs[dfg_remove_use_def, dfg_get_def_def,
    dfg_get_inst_by_id_def, dfg_get_uses_def, FLOOKUP_UPDATE, MEM_FILTER, CONJ_COMM]
QED

Theorem mm_dfg_remove_uses_queries[local]:
  !vs dfg.
    (dfg_get_def (FOLDL (\g u. dfg_remove_use g u id) dfg vs) v =
      dfg_get_def dfg v) /\
    (MEM i (dfg_get_uses (FOLDL (\g u. dfg_remove_use g u id) dfg vs) v) <=>
      MEM i (dfg_get_uses dfg v) /\ (MEM v vs ==> i.inst_id <> id)) /\
    (dfg_get_inst_by_id (FOLDL (\g u. dfg_remove_use g u id) dfg vs) n =
      dfg_get_inst_by_id dfg n)
Proof
  Induct >> simp[mm_dfg_remove_use_queries] >> metis_tac[]
QED

Theorem mm_dfg_remove_def_queries[local]:
  (dfg_get_def (dfg_remove_def dfg u) v =
     if v = u then NONE else dfg_get_def dfg v) /\
  (dfg_get_uses (dfg_remove_def dfg u) v = dfg_get_uses dfg v) /\
  (dfg_get_inst_by_id (dfg_remove_def dfg u) n = dfg_get_inst_by_id dfg n)
Proof
  simp[dfg_remove_def_def, dfg_get_uses_def, dfg_get_inst_by_id_def,
       dfg_get_def_def, FLOOKUP_FDIFF]
QED

Theorem mm_dfg_remove_defs_queries[local]:
  !vs dfg.
    (dfg_get_def (FOLDL dfg_remove_def dfg vs) v =
      if MEM v vs then NONE else dfg_get_def dfg v) /\
    (dfg_get_uses (FOLDL dfg_remove_def dfg vs) v = dfg_get_uses dfg v) /\
    (dfg_get_inst_by_id (FOLDL dfg_remove_def dfg vs) n =
      dfg_get_inst_by_id dfg n)
Proof
  Induct >> simp[mm_dfg_remove_def_queries] >>
  Cases_on `v = h` >> simp[]
QED

Theorem mm_dfg_remove_queries[local]:
  !old dfg.
    ((dfg_get_def (FOLDL (\g j.
        FOLDL dfg_remove_def
          (FOLDL (\a u. dfg_remove_use a u j.inst_id) g
            (operand_vars j.inst_operands)) j.inst_outputs) dfg old) v) =
      if EXISTS (\j. MEM v j.inst_outputs) old then NONE else dfg_get_def dfg v) /\
    (MEM i (dfg_get_uses (FOLDL (\g j.
        FOLDL dfg_remove_def
          (FOLDL (\a u. dfg_remove_use a u j.inst_id) g
            (operand_vars j.inst_operands)) j.inst_outputs) dfg old) v) <=>
      MEM i (dfg_get_uses dfg v) /\
      (!j. MEM j old /\ MEM v (operand_vars j.inst_operands) ==> i.inst_id <> j.inst_id)) /\
    (dfg_get_inst_by_id (FOLDL (\g j.
        FOLDL dfg_remove_def
          (FOLDL (\a u. dfg_remove_use a u j.inst_id) g
            (operand_vars j.inst_operands)) j.inst_outputs) dfg old) n =
      dfg_get_inst_by_id dfg n)
Proof
  Induct >> simp[mm_dfg_remove_defs_queries, mm_dfg_remove_uses_queries] >>
  Cases_on `MEM v h.inst_outputs` >> simp[] >> metis_tac[]
QED

Theorem mm_dfg_add_insts_queries[local]:
  !xs dfg.
    (dfg_get_def (FOLDL dfg_add_inst dfg xs) v =
       case dfg_get_def dfg v of
         NONE => FIND (\j. MEM v j.inst_outputs) xs | SOME j => SOME j) /\
    (MEM i (dfg_get_uses (FOLDL dfg_add_inst dfg xs) v) <=>
       MEM i (dfg_get_uses dfg v) \/
       (MEM i xs /\ MEM v (operand_vars i.inst_operands))) /\
    (dfg_get_inst_by_id (FOLDL dfg_add_inst dfg xs) id =
       case FIND (\j. j.inst_id = id) (REVERSE xs) of
         NONE => dfg_get_inst_by_id dfg id | SOME j => SOME j)
Proof
  Induct >> simp[FIND_APPEND_CASE, FIND_thm, mm_dfg_add_inst_queries]
  >- (gen_tac >> Cases_on `dfg_get_def dfg v` >> simp[]) >>
  rpt gen_tac >> rpt conj_tac
  >- (Cases_on `dfg_get_def dfg v` >> simp[] >>
      Cases_on `MEM v h.inst_outputs` >> simp[])
  >- metis_tac[] >>
  Cases_on `FIND (\j. j.inst_id = id) (REVERSE xs)` >> simp[] >>
  Cases_on `h.inst_id = id` >> simp[]
QED

Theorem mm_dfg_find_some[local]:
  !xs P i.
  (!i j. MEM i xs /\ MEM j xs /\ P i /\ P j ==> i = j) ==>
  (FIND P xs = SOME i <=> MEM i xs /\ P i)
Proof
  rpt gen_tac >> strip_tac >> eq_tac >- metis_tac[venomInstTheory.FIND_MEM, venomInstTheory.FIND_P] >>
  Induct_on `xs` >> rw[FIND_thm] >> metis_tac[]
QED

Theorem mm_dfg_find_none:
  !xs. FIND P xs = NONE <=> ~EXISTS P xs
Proof
  Induct >> simp[FIND_thm] >> IF_CASES_TAC >> simp[]
QED

Theorem mm_dfg_replace_def[local]:
  mm_dfg_matches dfg (old ++ rest) /\
  (!j k v. MEM j old /\ MEM k rest /\ MEM v j.inst_outputs ==>
     ~MEM v k.inst_outputs) /\
  (!j k v. MEM j new /\ MEM k rest /\ MEM v j.inst_outputs ==>
     ~MEM v k.inst_outputs) /\
  (!j k v. MEM j new /\ MEM k new /\ MEM v j.inst_outputs /\ MEM v k.inst_outputs ==>
     j = k) ==>
  (dfg_get_def (mm_replace_dfg_insts dfg old new) v = SOME i <=>
   MEM i (new ++ rest) /\ MEM v i.inst_outputs)
Proof
  strip_tac >>
  simp[mm_replace_dfg_insts_def, mm_dfg_add_insts_queries, mm_dfg_remove_queries] >>
  `!j. FIND (\k. MEM v k.inst_outputs) new = SOME j <=>
       MEM j new /\ MEM v j.inst_outputs` by
    (gen_tac >> mp_tac (Q.ISPECL
       [`new:instruction list`, `\k:instruction. MEM v k.inst_outputs`,
        `j:instruction`] mm_dfg_find_some) >> simp[] >> metis_tac[]) >>
  `!j. (if EXISTS (\k. MEM v k.inst_outputs) old then NONE
        else dfg_get_def dfg v) = SOME j <=>
       MEM j rest /\ MEM v j.inst_outputs` by
    (gen_tac >> IF_CASES_TAC >>
     fs[EXISTS_MEM, mm_dfg_matches_def, MEM_APPEND, EVERY_MEM, combinTheory.o_DEF]
     >- (rename1 `MEM old_prod old` >>
         qpat_x_assum `!a b w. MEM a old /\ MEM b rest /\ MEM w a.inst_outputs ==> _`
           (qspecl_then [`old_prod`, `j`, `v`] mp_tac) >>
         simp[] >> tautLib.TAUT_TAC) >>
     qpat_x_assum `!a. MEM a old ==> ~MEM v a.inst_outputs`
       (qspec_then `j` mp_tac) >> tautLib.TAUT_TAC) >>
  Cases_on `if EXISTS (\k. MEM v k.inst_outputs) old then NONE
            else dfg_get_def dfg v` >> gvs[] >> metis_tac[]
QED

Theorem mm_dfg_replace_use[local]:
  mm_dfg_matches dfg (old ++ rest) /\
  (!j k. MEM j old /\ MEM k rest ==> j.inst_id <> k.inst_id) ==>
  (MEM i (dfg_get_uses (mm_replace_dfg_insts dfg old new) v) <=>
   MEM i (new ++ rest) /\ MEM v (operand_vars i.inst_operands))
Proof
  simp[mm_replace_dfg_insts_def, mm_dfg_add_insts_queries, mm_dfg_remove_queries,
       mm_dfg_matches_def, MEM_APPEND] >> metis_tac[]
QED

Theorem mm_dfg_replace_id[local]:
  mm_dfg_matches dfg (old ++ rest) /\
  (!j k. MEM j new /\ MEM k rest ==> j.inst_id <> k.inst_id) /\
  (!j k. MEM j new /\ MEM k new /\ j.inst_id = k.inst_id ==> j = k) /\
  (!j. MEM j old ==> MEM j.inst_id (MAP (\k. k.inst_id) new)) ==>
  (dfg_get_inst_by_id (mm_replace_dfg_insts dfg old new) id = SOME i <=>
   MEM i (new ++ rest) /\ i.inst_id = id)
Proof
  strip_tac >>
  simp[mm_replace_dfg_insts_def, mm_dfg_add_insts_queries, mm_dfg_remove_queries] >>
  `!j. FIND (\k. k.inst_id = id) (REVERSE new) = SOME j <=>
       MEM j new /\ j.inst_id = id` by
    (gen_tac >> mp_tac (Q.ISPECL
       [`REVERSE (new:instruction list)`, `\k:instruction. k.inst_id = id`,
        `j:instruction`] mm_dfg_find_some) >> simp[] >> metis_tac[]) >>
  Cases_on `FIND (\k. k.inst_id = id) (REVERSE new)`
  >- (fs[mm_dfg_find_none, EXISTS_MEM, mm_dfg_matches_def, MEM_APPEND, MEM_MAP] >>
      metis_tac[]) >>
  gvs[mm_dfg_matches_def, MEM_APPEND] >> metis_tac[]
QED

Theorem build_ids_key:
  !xs dfg.
  (!id i. dfg_get_inst_by_id dfg id = SOME i ==> i.inst_id = id) ==>
  !id i. dfg_get_inst_by_id (dfg_build_insts_rev dfg xs) id = SOME i ==>
    i.inst_id = id
Proof
  Induct >> simp[dfgDefsTheory.dfg_build_insts_rev_def] >> rpt strip_tac >>
  qpat_x_assum `!dfg. _` (qspec_then `dfg_add_inst dfg h` mp_tac) >>
  impl_tac
  >- metis_tac[dfgCorrectnessProofTheory.dfg_add_inst_ids_sound] >>
  disch_then drule >> simp[]
QED

Theorem function_ids_key:
  dfg_get_inst_by_id (dfg_build_function fn0) id = SOME i ==> i.inst_id = id
Proof
  simp[dfgDefsTheory.dfg_build_function_def, dfgDefsTheory.dfg_build_insts_def] >>
  strip_tac >> irule build_ids_key >>
  qexistsl_tac [`dfg_empty`, `REVERSE (fn_insts fn0)`] >>
  simp[dfgDefsTheory.dfg_get_inst_by_id_def, dfgDefsTheory.dfg_empty_def]
QED

Theorem mm_dfg_build_matches:
  wf_function fn /\ ssa_form fn ==>
  mm_dfg_matches (dfg_build_function fn) (fn_insts fn)
Proof
  strip_tac >> simp[mm_dfg_matches_def] >> rpt conj_tac >> rpt gen_tac
  >- (eq_tac >- metis_tac[dfg_build_function_correct_proof] >>
      strip_tac >> drule_all dfg_build_function_defs_complete_proof >>
      strip_tac >> drule dfg_build_function_correct_proof >>
      metis_tac[ssa_unique_output])
  >- metis_tac[dfg_build_function_uses_sound_proof, dfg_build_function_uses_complete_proof] >>
  eq_tac
  >- metis_tac[dfg_build_function_ids_sound, function_ids_key] >>
  strip_tac >> drule dfg_build_function_ids_complete >> strip_tac >>
  `inst'.inst_id = i.inst_id` by metis_tac[function_ids_key] >>
  `MEM inst' (fn_insts fn)` by metis_tac[dfg_build_function_ids_sound] >>
  `inst' = i` by
    metis_tac[wf_function_def, fn_inst_ids_distinct_inj] >>
  gvs[]
QED

Theorem mm_dfg_replace_matches:
  mm_dfg_matches dfg (old ++ rest) /\
  ALL_DISTINCT (MAP (\j. j.inst_id) (old ++ rest)) /\
  ALL_DISTINCT (MAP (\j. j.inst_id) (new ++ rest)) /\
  ALL_DISTINCT (FLAT (MAP (\j. j.inst_outputs) (old ++ rest))) /\
  ALL_DISTINCT (FLAT (MAP (\j. j.inst_outputs) (new ++ rest))) /\
  (!j. MEM j old ==> MEM j.inst_id (MAP (\k. k.inst_id) new)) ==>
  mm_dfg_matches (mm_replace_dfg_insts dfg old new) (new ++ rest)
Proof
  strip_tac >>
  `!j k. MEM j old /\ MEM k rest ==> j.inst_id <> k.inst_id` by
    (fs[MAP_APPEND, ALL_DISTINCT_APPEND, MEM_MAP] >> metis_tac[]) >>
  `!j k. MEM j new /\ MEM k rest ==> j.inst_id <> k.inst_id` by
    (fs[MAP_APPEND, ALL_DISTINCT_APPEND, MEM_MAP] >> metis_tac[]) >>
  `!j k v. MEM j old /\ MEM k rest /\ MEM v j.inst_outputs ==>
     ~MEM v k.inst_outputs` by
    (fs[MAP_APPEND, FLAT_APPEND, ALL_DISTINCT_APPEND, MEM_FLAT, MEM_MAP] >>
     metis_tac[]) >>
  `!j k v. MEM j new /\ MEM k rest /\ MEM v j.inst_outputs ==>
     ~MEM v k.inst_outputs` by
    (fs[MAP_APPEND, FLAT_APPEND, ALL_DISTINCT_APPEND, MEM_FLAT, MEM_MAP] >>
     metis_tac[]) >>
  `!j k v. MEM j new /\ MEM k new /\ MEM v j.inst_outputs /\ MEM v k.inst_outputs ==>
     j = k` by
    (rpt strip_tac >>
     mp_tac (Q.ISPECL [`new:instruction list`, `\a:instruction. a.inst_outputs`,
                      `j:instruction`, `k:instruction`, `v:string`]
       venomFnInstsProofsTheory.all_distinct_flat_map_unique) >>
     fs[MAP_APPEND, FLAT_APPEND, ALL_DISTINCT_APPEND]) >>
  `!j k. MEM j new /\ MEM k new /\ j.inst_id = k.inst_id ==> j = k` by
    (rpt strip_tac >>
     `ALL_DISTINCT (MAP (\j. j.inst_id) new)` by fs[MAP_APPEND, ALL_DISTINCT_APPEND] >>
     qpat_x_assum `MEM j new` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
     qpat_x_assum `MEM k new` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
     gvs[] >>
     `EL n (MAP (\j. j.inst_id) new) = EL n' (MAP (\j. j.inst_id) new)`
       by simp[EL_MAP] >>
     `n = n'` by metis_tac[ALL_DISTINCT_EL_IMP, LENGTH_MAP] >> simp[]) >>
  PURE_REWRITE_TAC[mm_dfg_matches_def] >>
  rpt conj_tac >> rpt gen_tac
  >- (irule mm_dfg_replace_def >> asm_rewrite_tac[])
  >- (irule mm_dfg_replace_use >> asm_rewrite_tac[]) >>
  irule mm_dfg_replace_id >> asm_rewrite_tac[]
QED

Theorem mm_dfg_matches_defines:
  mm_dfg_matches dfg insts /\ MEM i insts /\ MEM v i.inst_outputs ==>
  dfg_get_def dfg v = SOME i
Proof
  simp[mm_dfg_matches_def]
QED

Theorem mm_dfg_matches_perm:
  PERM xs ys ==> (mm_dfg_matches dfg xs <=> mm_dfg_matches dfg ys)
Proof
  strip_tac >> drule PERM_MEM_EQ >> strip_tac >> simp[mm_dfg_matches_def]
QED

Theorem mm_dfg_nop_insts:
  mm_dfg_matches dfg (xs ++ rest) /\
  ALL_DISTINCT (MAP (\j. j.inst_id) (xs ++ rest)) /\
  ALL_DISTINCT (FLAT (MAP (\j. j.inst_outputs) (xs ++ rest))) ==>
  mm_dfg_matches
    (mm_replace_dfg_insts dfg (FILTER P xs) (MAP mk_nop_from (FILTER P xs)))
    (MAP (\i. if P i then mk_nop_from i else i) xs ++ rest)
Proof
  strip_tac >>
  qmatch_goalsub_abbrev_tac `mm_replace_dfg_insts dfg removed nops` >>
  qabbrev_tac `keep = FILTER ($~ o P) xs` >>
  `PERM xs (removed ++ keep)` by simp[Abbr `removed`, Abbr `keep`, PERM_SPLIT] >>
  `PERM (xs ++ rest) (removed ++ (keep ++ rest))` by
    metis_tac[PERM_CONG, PERM_REFL, APPEND_ASSOC] >>
  `ALL_DISTINCT (MAP (\j. j.inst_id) (removed ++ (keep ++ rest)))` by
    metis_tac[PERM_MAP, ALL_DISTINCT_PERM] >>
  `ALL_DISTINCT (FLAT (MAP (\j. j.inst_outputs) (removed ++ (keep ++ rest))))` by
    metis_tac[PERM_MAP, PERM_FLAT, ALL_DISTINCT_PERM] >>
  `MAP (\j. j.inst_id) nops = MAP (\j. j.inst_id) removed /\
    FLAT (MAP (\j. j.inst_outputs) nops) = []` by
    simp[Abbr `nops`, MAP_MAP_o, combinTheory.o_DEF, mk_nop_from_def, FLAT_EQ_NIL, EVERY_MAP] >>
  `mm_dfg_matches dfg (removed ++ (keep ++ rest))` by
    metis_tac[mm_dfg_matches_perm] >>
  `!j. MEM j removed ==> MEM j.inst_id (MAP (\k. k.inst_id) nops)` by
    (asm_rewrite_tac[] >> simp[MEM_MAP] >> metis_tac[]) >>
  `ALL_DISTINCT (MAP (\j. j.inst_id) (nops ++ (keep ++ rest)))` by
    fs[MAP_APPEND] >>
  `ALL_DISTINCT (FLAT (MAP (\j. j.inst_outputs) (nops ++ (keep ++ rest))))` by
    fs[MAP_APPEND, FLAT_APPEND, ALL_DISTINCT_APPEND] >>
  `mm_dfg_matches (mm_replace_dfg_insts dfg removed nops) (nops ++ (keep ++ rest))` by
    (irule mm_dfg_replace_matches >> asm_rewrite_tac[]) >>
  `PERM (MAP (\i. if P i then mk_nop_from i else i) xs)
    (MAP (\i. if P i then mk_nop_from i else i) (removed ++ keep))` by
    metis_tac[PERM_MAP] >>
  `MAP (\i. if P i then mk_nop_from i else i) removed = MAP mk_nop_from removed` by
    (irule MAP_CONG >> simp[Abbr `removed`, MEM_FILTER]) >>
  `MAP (\i. if P i then mk_nop_from i else i) keep = MAP (\i. i) keep` by
    (irule MAP_CONG >> simp[Abbr `keep`, MEM_FILTER]) >>
  `PERM (MAP (\i. if P i then mk_nop_from i else i) xs ++ rest)
    (nops ++ (keep ++ rest))` by
    (qpat_x_assum `PERM (MAP _ xs) (MAP _ _)` mp_tac >>
     simp[MAP_APPEND, Abbr `nops`] >> metis_tac[PERM_CONG, PERM_REFL, APPEND_ASSOC]) >>
  metis_tac[mm_dfg_matches_perm]
QED
