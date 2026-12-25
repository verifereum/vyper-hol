Theory o2StaticChargeTransform
Ancestors
  o2StaticWalkBudget vyperCompiler venomInst list indexedLists arithmetic sorting rich_list
  venomWf algebraicOptSupplyProofs

Overload alloca_literals[local] =
  ``EVERY (\i. i.inst_opcode = ALLOCA ==> ?sz. i.inst_operands = [Lit sz])``

Definition o2_static_list_carry_def:
  o2_static_list_carry before after <=>
    alloca_literals before ==>
      alloca_literals after /\
      SUM (MAP alloca_size (FILTER (\i. i.inst_opcode = ALLOCA) after)) +
        32 * LENGTH (FILTER (\i. i.inst_opcode = DLOAD) after) <=
      SUM (MAP alloca_size (FILTER (\i. i.inst_opcode = ALLOCA) before)) +
        32 * LENGTH (FILTER (\i. i.inst_opcode = DLOAD) before)
End

Theorem o2_static_list_carry_refl[simp]:
  o2_static_list_carry is is
Proof
  simp[o2_static_list_carry_def]
QED

Theorem o2_static_list_carry_trans:
  o2_static_list_carry is js /\ o2_static_list_carry js ks ==>
  o2_static_list_carry is ks
Proof
  simp[o2_static_list_carry_def] >> metis_tac[LESS_EQ_TRANS]
QED

Theorem o2_static_list_carry_append:
  o2_static_list_carry is js /\ o2_static_list_carry ks ls ==>
  o2_static_list_carry (is ++ ks) (js ++ ls)
Proof
  simp[o2_static_list_carry_def, rich_listTheory.FILTER_APPEND, SUM_APPEND,
       MAP_APPEND, LEFT_ADD_DISTRIB, EVERY_APPEND] >>
  rpt strip_tac >> gvs[] >> decide_tac
QED

Theorem o2_static_list_carry_cons:
  o2_static_list_carry [i] head /\ o2_static_list_carry rest tail ==>
  o2_static_list_carry (i::rest) (head ++ tail)
Proof
  mp_tac (Q.INST [`is` |-> `[i]`, `js` |-> `head`,
                 `ks` |-> `rest`, `ls` |-> `tail`]
    o2_static_list_carry_append) >> simp[]
QED

Theorem o2_static_list_carry_filter:
  !insts. o2_static_list_carry insts (FILTER keep insts)
Proof
  Induct >> simp[] >> gen_tac >> IF_CASES_TAC >> simp[]
  >- (mp_tac (Q.INST [`i` |-> `h`, `head` |-> `[h]`,
                     `rest` |-> `insts`, `tail` |-> `FILTER keep insts`]
        o2_static_list_carry_cons) >> simp[])
  >> irule o2_static_list_carry_trans >> qexists_tac `insts` >>
  simp[o2_static_list_carry_def] >>
  Cases_on `h.inst_opcode = ALLOCA` >> Cases_on `h.inst_opcode = DLOAD` >>
  gvs[MULT_CLAUSES] >> decide_tac
QED

Theorem o2_static_list_carry_flat_mapi:
  !insts f.
    (!n i. MEM i insts ==> o2_static_list_carry [i] (f n i)) ==>
    o2_static_list_carry insts (FLAT (MAPi f insts))
Proof
  Induct >> simp[] >> rpt strip_tac >>
  irule o2_static_list_carry_cons >> conj_tac
  >- (first_x_assum (qspec_then `f o SUC` mp_tac) >>
      simp[combinTheory.o_DEF] >> metis_tac[]) >>
  metis_tac[]
QED

Theorem o2_static_list_carry_flat_map:
  !insts f.
    (!i. MEM i insts ==> o2_static_list_carry [i] (f i)) ==>
    o2_static_list_carry insts (FLAT (MAP f insts))
Proof
  Induct >> simp[] >> rpt strip_tac >>
  irule o2_static_list_carry_cons >> metis_tac[]
QED

Theorem o2_static_list_carry_map:
  !insts f.
    (!i. MEM i insts ==> o2_static_list_carry [i] [f i]) ==>
    o2_static_list_carry insts (MAP f insts)
Proof
  Induct >> simp[] >> rpt strip_tac >>
  mp_tac (Q.INST [`i` |-> `h`, `head` |-> `[(f:instruction -> instruction) h]`,
                 `rest` |-> `insts`, `tail` |-> `MAP (f:instruction -> instruction) insts`]
    o2_static_list_carry_cons) >> simp[] >> metis_tac[]
QED

Theorem o2_static_list_carry_mapi:
  !insts f.
    (!n i. MEM i insts ==> o2_static_list_carry [i] [f n i]) ==>
    o2_static_list_carry insts (MAPi f insts)
Proof
  Induct >> simp[] >> rpt strip_tac >>
  first_x_assum (qspec_then `f o SUC` mp_tac) >>
  simp[combinTheory.o_DEF] >> strip_tac >>
  mp_tac (Q.INST [`i` |-> `h`, `head` |-> `[(f:num -> instruction -> instruction) 0 h]`,
                 `rest` |-> `insts`,
                 `tail` |-> `MAPi ((f:num -> instruction -> instruction) o SUC) insts`]
    o2_static_list_carry_cons) >> simp[] >> metis_tac[]
QED

Theorem o2_static_list_carry_perm:
  PERM is js ==> o2_static_list_carry is js
Proof
  strip_tac >> simp[o2_static_list_carry_def] >> strip_tac >> conj_tac
  >- metis_tac[PERM_EVERY] >>
  `LENGTH (FILTER (\i. i.inst_opcode = DLOAD) js) =
   LENGTH (FILTER (\i. i.inst_opcode = DLOAD) is)` by
    metis_tac[PERM_FILTER, PERM_LENGTH] >>
  `SUM (MAP alloca_size (FILTER (\i. i.inst_opcode = ALLOCA) js)) =
   SUM (MAP alloca_size (FILTER (\i. i.inst_opcode = ALLOCA) is))` by
    metis_tac[PERM_FILTER, PERM_MAP, PERM_SUM] >>
  simp[]
QED

Theorem o2_static_list_carry_map_blocks:
  !bbs.
    (!bb. MEM bb bbs ==> o2_static_list_carry bb.bb_instructions
        (rewrite bb).bb_instructions) ==>
    o2_static_list_carry (fn_insts_blocks bbs) (fn_insts_blocks (MAP rewrite bbs))
Proof
  Induct >> simp[fn_insts_blocks_def] >> rpt strip_tac >>
  irule o2_static_list_carry_append >> metis_tac[]
QED

Theorem o2_static_list_carry_function:
  o2_static_list_carry (fn_insts fn) (fn_insts fn') /\ alloca_literals (fn_insts fn) ==>
  o2_fn_static_charge fn' <= o2_fn_static_charge fn /\ alloca_literals (fn_insts fn')
Proof
  simp[o2_static_list_carry_def, o2_fn_static_charge_def] >> metis_tac[]
QED

Theorem o2_static_distinct_subset_sum:
  ALL_DISTINCT src /\ ALL_DISTINCT dst /\ (!i. MEM i dst ==> MEM i src) ==>
  SUM (MAP weight dst) <= SUM (MAP weight src)
Proof
  strip_tac >>
  `PERM (FILTER (\i. MEM i dst) src) dst` by
    (irule PERM_ALL_DISTINCT >> simp[FILTER_ALL_DISTINCT, MEM_FILTER] >>
     metis_tac[]) >>
  `SUM (MAP weight (FILTER (\i. MEM i dst) src)) = SUM (MAP weight dst)` by
    metis_tac[PERM_MAP, PERM_SUM] >>
  `!insts. SUM (MAP weight (FILTER (\i. MEM i dst) insts)) <=
            SUM (MAP weight insts)` by
    (Induct >> simp[] >> gen_tac >> IF_CASES_TAC >> simp[] >> decide_tac) >>
  metis_tac[]
QED

Theorem o2_static_wf_fn_insts_distinct:
  wf_function f ==> ALL_DISTINCT (fn_insts f)
Proof
  metis_tac[ao_initial_inst_ids_distinct, ALL_DISTINCT_MAP]
QED
