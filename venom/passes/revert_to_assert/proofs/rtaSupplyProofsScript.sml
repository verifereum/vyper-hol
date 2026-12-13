(*
 * Revert-to-Assert Pass — structural properties of the supply-threaded
 * transform: it keeps SSA form and function well-formedness, because the
 * inserted ISZERO output and ISZERO/ASSERT ids come fresh from the supply.
 *)

Theory rtaSupplyProofs
Ancestors
  rtaDefs irSupply venomFnScheduleRunner fmpStepChunk fmpStepList venomWf
  venomInst venomState list
Libs
  listTheory

(* ===== Freshness bookkeeping ===== *)

(* Going from supply list u to u', the list xs became xs': every new
   member was outside u and is recorded in u', and distinctness of xs
   (when xs is covered by u) carries over to xs'. *)
Definition rta_fresh_ext_def:
  rta_fresh_ext (u:'a list) u' xs xs' <=>
    (!v. MEM v u ==> MEM v u') /\
    (!v. MEM v xs' ==> MEM v xs \/ (~MEM v u /\ MEM v u')) /\
    (ALL_DISTINCT xs /\ (!v. MEM v xs ==> MEM v u) ==> ALL_DISTINCT xs')
End

Theorem rta_fresh_ext_refl:
  rta_fresh_ext u u xs xs
Proof
  simp[rta_fresh_ext_def]
QED

Theorem rta_fresh_ext_append:
  rta_fresh_ext u u1 xs1 ys1 /\ rta_fresh_ext u1 u2 xs2 ys2 ==>
  rta_fresh_ext u u2 (xs1 ++ xs2) (ys1 ++ ys2)
Proof
  rewrite_tac[rta_fresh_ext_def, ALL_DISTINCT_APPEND, MEM_APPEND] >>
  strip_tac >> rpt conj_tac
  >- metis_tac[]
  >- metis_tac[]
  >> strip_tac >>
  `ALL_DISTINCT ys1` by metis_tac[] >>
  `ALL_DISTINCT ys2` by metis_tac[] >>
  simp[] >> metis_tac[]
QED

(* ===== Single instruction ===== *)

Theorem rta_transform_inst_supply_non_jnz:
  inst.inst_opcode <> JNZ ==> rta_transform_inst_supply fn s inst = ([inst],s)
Proof
  simp[rta_transform_inst_supply_def]
QED

Theorem rta_transform_inst_supply_cases:
  rta_transform_inst_supply fn s inst = (out,s') ==>
  (out = [inst] /\ s' = s) \/
  (?c a b tmp s1 iz s2 as.
     inst.inst_opcode = JNZ /\
     inst.inst_operands = [c; Label a; Label b] /\
     fresh_ir_var s = (tmp,s1) /\ fresh_inst_id s1 = (iz,s2) /\
     fresh_inst_id s2 = (as,s') /\
     out = [mk_iszero_inst iz c tmp; mk_assert_inst as (Var tmp);
            mk_jmp_inst inst.inst_id b]) \/
  (?c a b as.
     inst.inst_opcode = JNZ /\
     inst.inst_operands = [c; Label a; Label b] /\
     fresh_inst_id s = (as,s') /\
     out = [mk_assert_inst as c; mk_jmp_inst inst.inst_id a])
Proof
  simp[rta_transform_inst_supply_def] >>
  Cases_on `inst.inst_opcode = JNZ` >> simp[] >>
  Cases_on `?c a b. inst.inst_operands = [c; Label a; Label b]`
  >- (gvs[] >> rw[] >> gvs[AllCaseEqs()]) >>
  BasicProvers.EVERY_CASE_TAC >> gvs[]
QED

Theorem rta_transform_inst_supply_fresh:
  rta_transform_inst_supply fn s inst = (out,s') ==>
  rta_fresh_ext s.irs_used_vars s'.irs_used_vars inst.inst_outputs
    (FLAT (MAP (\i. i.inst_outputs) out)) /\
  (ir_supply_inst_ok s ==>
   ir_supply_inst_ok s' /\
   rta_fresh_ext s.irs_used_inst_ids s'.irs_used_inst_ids [inst.inst_id]
     (MAP (\i. i.inst_id) out))
Proof
  strip_tac >> drule rta_transform_inst_supply_cases >> strip_tac
  >- gvs[rta_fresh_ext_refl]
  >- (drule fresh_ir_var_contract >> strip_tac >>
      `s2.irs_used_vars = s1.irs_used_vars /\
       s'.irs_used_vars = s2.irs_used_vars` by gvs[fresh_inst_id_def] >>
      conj_tac
      >- gvs[mk_iszero_inst_def, mk_assert_inst_def, mk_jmp_inst_def,
             rta_fresh_ext_def] >>
      strip_tac >>
      `ir_supply_inst_ok s1` by gvs[ir_supply_inst_ok_def] >>
      qspecl_then [`s1`,`iz`,`s2`] mp_tac
        (Q.GENL [`s`,`id`,`s'`] fresh_inst_id_contract) >>
      simp[] >> strip_tac >>
      qspecl_then [`s2`,`as`,`s'`] mp_tac
        (Q.GENL [`s`,`id`,`s'`] fresh_inst_id_contract) >>
      simp[] >> strip_tac >>
      gvs[mk_iszero_inst_def, mk_assert_inst_def, mk_jmp_inst_def,
          rta_fresh_ext_def] >>
      rpt strip_tac >> gvs[] >> metis_tac[])
  >> `s'.irs_used_vars = s.irs_used_vars` by gvs[fresh_inst_id_def] >>
  conj_tac
  >- gvs[mk_assert_inst_def, mk_jmp_inst_def, rta_fresh_ext_def] >>
  strip_tac >>
  qspecl_then [`s`,`as`,`s'`] mp_tac
    (Q.GENL [`s`,`id`,`s'`] fresh_inst_id_contract) >>
  simp[] >> strip_tac >>
  gvs[mk_assert_inst_def, mk_jmp_inst_def, rta_fresh_ext_def] >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED

(* Every result instruction is the original one, or JNZ's rewrite: no PHIs,
   a single terminator at the end, whose targets are among the JNZ's. *)
Theorem rta_transform_inst_supply_shape:
  rta_transform_inst_supply fn s inst = (out,s') ==>
  out = [inst] \/
  (inst.inst_opcode = JNZ /\
   EVERY (\j. j.inst_opcode <> PHI) out /\
   list_terminal (\j. is_terminator j.inst_opcode) out /\
   !l. MEM l (get_successors (LAST out)) ==> MEM l (get_successors inst))
Proof
  strip_tac >> drule rta_transform_inst_supply_cases >> strip_tac >>
  gvs[mk_iszero_inst_def, mk_assert_inst_def, mk_jmp_inst_def,
      list_terminal_def, is_terminator_def, get_successors_def, get_label_def] >>
  rw[]
QED

(* ===== Instruction lists ===== *)

Triviality rta_transform_insts_supply_append:
  !xs s ys. ys <> [] ==>
    rta_transform_insts_supply fn s (xs ++ ys) =
    (case rta_transform_insts_supply fn s ys of (out,s') => (xs ++ out,s'))
Proof
  rpt gen_tac >> Cases_on `ys` using SNOC_CASES >>
  gvs[GSYM SNOC_APPEND, rta_transform_insts_supply_def] >>
  Cases_on `rta_transform_inst_supply fn s (LAST (SNOC x l))` >>
  gvs[]
QED

Theorem rta_transform_insts_supply_fresh:
  !insts s out s'.
    rta_transform_insts_supply fn s insts = (out,s') ==>
    rta_fresh_ext s.irs_used_vars s'.irs_used_vars
      (FLAT (MAP (\i. i.inst_outputs) insts))
      (FLAT (MAP (\i. i.inst_outputs) out)) /\
    (ir_supply_inst_ok s ==>
     ir_supply_inst_ok s' /\
     rta_fresh_ext s.irs_used_inst_ids s'.irs_used_inst_ids
       (MAP (\i. i.inst_id) insts) (MAP (\i. i.inst_id) out))
Proof
  Induct using SNOC_INDUCT >-
    simp[rta_transform_insts_supply_def, rta_fresh_ext_refl] >>
  simp[SNOC_APPEND, rta_transform_insts_supply_append] >>
  rpt gen_tac >>
  simp[Once rta_transform_insts_supply_def] >>
  Cases_on `rta_transform_inst_supply fn s x` >> simp[] >> strip_tac >> gvs[] >>
  drule rta_transform_inst_supply_fresh >> strip_tac >>
  simp[MAP_APPEND, FLAT_APPEND] >>
  metis_tac[rta_fresh_ext_append, rta_fresh_ext_refl]
QED

Theorem rta_transform_insts_supply_nonempty:
  !insts s out s'.
    rta_transform_insts_supply fn s insts = (out,s') ==>
    (out = [] <=> insts = [])
Proof
  Cases using SNOC_CASES >>
  simp[rta_transform_insts_supply_def] >>
  rpt gen_tac >>
  Cases_on `rta_transform_inst_supply fn s x` >> simp[] >> strip_tac >> gvs[] >>
  drule rta_transform_inst_supply_shape >> strip_tac >> simp[] >>
  Cases_on `q` >> gvs[list_terminal_def]
QED

Theorem rta_transform_insts_supply_no_phi:
  !insts s out s'.
    rta_transform_insts_supply fn s insts = (out,s') /\
    EVERY (\j. j.inst_opcode <> PHI) insts ==>
    EVERY (\j. j.inst_opcode <> PHI) out
Proof
  Cases using SNOC_CASES >>
  simp[SNOC_APPEND, rta_transform_insts_supply_append] >>
  rpt gen_tac >> simp[Once rta_transform_insts_supply_def] >>
  Cases_on `rta_transform_inst_supply fn s x` >> simp[] >>
  strip_tac >> gvs[] >>
  drule rta_transform_inst_supply_shape >> strip_tac >> gvs[]
QED

Theorem rta_transform_insts_supply_phi_prefix:
  !insts s out s'.
    rta_transform_insts_supply fn s insts = (out,s') /\
    list_prefix (\j. j.inst_opcode = PHI) insts ==>
    list_prefix (\j. j.inst_opcode = PHI) out
Proof
  Cases using SNOC_CASES >>
  simp[SNOC_APPEND, rta_transform_insts_supply_append] >>
  rpt gen_tac >> simp[Once rta_transform_insts_supply_def] >>
  Cases_on `rta_transform_inst_supply fn s x` >> simp[] >>
  strip_tac >> gvs[list_prefix_append, list_prefix_def] >>
  drule rta_transform_inst_supply_shape >> strip_tac >> gvs[list_prefix_def] >>
  simp[list_prefix_append, EVERY_MEM] >>
  metis_tac[list_prefix_none, EVERY_MEM]
QED

Theorem rta_transform_insts_supply_terminal:
  !insts s out s'.
    rta_transform_insts_supply fn s insts = (out,s') /\
    list_terminal (\j. is_terminator j.inst_opcode) insts ==>
    list_terminal (\j. is_terminator j.inst_opcode) out /\
    !l. MEM l (get_successors (LAST out)) ==>
        MEM l (get_successors (LAST insts))
Proof
  Cases using SNOC_CASES >> simp[list_terminal_def] >>
  simp[SNOC_APPEND, rta_transform_insts_supply_append, list_terminal_append,
       list_terminal_def] >>
  rpt gen_tac >> simp[Once rta_transform_insts_supply_def] >>
  Cases_on `rta_transform_inst_supply fn s x` >> simp[] >>
  strip_tac >> gvs[] >>
  drule rta_transform_inst_supply_shape >> strip_tac >> gvs[list_terminal_def, list_terminal_append] >>
  rename1 `rta_transform_inst_supply fn s x = (out,s')` >>
  Cases_on `out` >> gvs[list_terminal_def, list_terminal_append]
QED

(* ===== Blocks ===== *)

Theorem rta_transform_insts_supply_bb_well_formed:
  bb_well_formed bb /\
  rta_transform_insts_supply fn s bb.bb_instructions = (bb'.bb_instructions,s') ==>
  bb_well_formed bb' /\
  !l. MEM l (bb_succs bb') ==> MEM l (bb_succs bb)
Proof
  rewrite_tac[bb_well_formed_list] >> strip_tac >>
  drule_all rta_transform_insts_supply_terminal >> strip_tac >>
  drule_all rta_transform_insts_supply_phi_prefix >> strip_tac >>
  simp[bb_succs_def] >>
  Cases_on `bb'.bb_instructions` >> gvs[list_terminal_def] >>
  Cases_on `bb.bb_instructions` >> gvs[list_terminal_def, MEM_nub]
QED

Triviality rta_transform_blocks_supply_insts:
  !bbs s bbs' s'.
    rta_transform_blocks_supply fn s bbs = (bbs',s') ==>
    rta_fresh_ext s.irs_used_vars s'.irs_used_vars
      (FLAT (MAP (\i. i.inst_outputs) (fn_insts_blocks bbs)))
      (FLAT (MAP (\i. i.inst_outputs) (fn_insts_blocks bbs'))) /\
    (ir_supply_inst_ok s ==>
     ir_supply_inst_ok s' /\
     rta_fresh_ext s.irs_used_inst_ids s'.irs_used_inst_ids
       (MAP (\i. i.inst_id) (fn_insts_blocks bbs))
       (MAP (\i. i.inst_id) (fn_insts_blocks bbs')))
Proof
  Induct >> simp[rta_transform_blocks_supply_def, fn_insts_blocks_def,
                 rta_fresh_ext_refl] >>
  rpt gen_tac >>
  Cases_on `rta_transform_insts_supply fn s h.bb_instructions` >>
  rename1 `_ = (is1,s1)` >>
  Cases_on `rta_transform_blocks_supply fn s1 bbs` >>
  rename1 `_ = (bbs1,s2)` >> simp[] >> strip_tac >> gvs[] >>
  drule rta_transform_insts_supply_fresh >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  simp[fn_insts_blocks_def, MAP_APPEND, FLAT_APPEND] >>
  metis_tac[rta_fresh_ext_append]
QED

Theorem rta_transform_blocks_supply_rel:
  !bbs s bbs' s'.
    rta_transform_blocks_supply fn s bbs = (bbs',s') ==>
    LIST_REL (\bb bb'. bb'.bb_label = bb.bb_label /\
                       ?s1 s2. rta_transform_insts_supply fn s1 bb.bb_instructions =
                               (bb'.bb_instructions,s2)) bbs bbs'
Proof
  Induct >> simp[rta_transform_blocks_supply_def] >>
  rpt gen_tac >> Cases_on `rta_transform_insts_supply fn s h.bb_instructions` >>
  rename1 `rta_transform_insts_supply fn s h.bb_instructions = (is1,s1)` >>
  Cases_on `rta_transform_blocks_supply fn s1 bbs` >>
  rename1 `rta_transform_blocks_supply fn s1 bbs = (bbs1,s2)` >> simp[] >> strip_tac >> gvs[] >>
  metis_tac[]
QED

Theorem rta_list_rel_labels[local]:
  !xs ys.
    LIST_REL (\bb bb'. bb'.bb_label = bb.bb_label /\
                       ?s1 s2. rta_transform_insts_supply fn s1 bb.bb_instructions =
                               (bb'.bb_instructions,s2)) xs ys ==>
          MAP (\bb. bb.bb_label) ys = MAP (\bb. bb.bb_label) xs
Proof
  Induct >> simp[] >> rpt strip_tac >> gvs[] >> metis_tac[]
QED

(* ===== Covered names ===== *)

Theorem fn_insts_blocks_outputs_ir_vars:
  !bbs v. MEM v (FLAT (MAP (\i. i.inst_outputs) (fn_insts_blocks bbs))) ==>
          MEM v (FLAT (MAP block_ir_vars bbs))
Proof
  Induct >> simp[fn_insts_blocks_def, MAP_APPEND, FLAT_APPEND] >>
  rw[] >> gvs[block_ir_vars_def, inst_ir_vars_def, MEM_FLAT, MEM_MAP] >>
  metis_tac[MEM_APPEND]
QED

Theorem fn_insts_blocks_inst_ids:
  !bbs. MAP (\i. i.inst_id) (fn_insts_blocks bbs) =
        FLAT (MAP block_ir_inst_ids bbs)
Proof
  Induct >> simp[fn_insts_blocks_def, block_ir_inst_ids_def]
QED

Theorem rta_inst_ids_blocks[local]:
  !bbs. FLAT (MAP (\bb. MAP (\i. i.inst_id) bb.bb_instructions) bbs) =
        FLAT (MAP block_ir_inst_ids bbs)
Proof
  Induct >> simp[block_ir_inst_ids_def]
QED

(* ===== Function-level obligations ===== *)

Triviality rta_fresh_ext_trans:
  rta_fresh_ext u u1 xs ys /\ rta_fresh_ext u1 u2 ys zs ==>
  rta_fresh_ext u u2 xs zs
Proof
  rewrite_tac[rta_fresh_ext_def] >> strip_tac >>
  rpt conj_tac
  >- metis_tac[]
  >- metis_tac[]
  >> strip_tac >>
  `ALL_DISTINCT ys /\ (!v. MEM v ys ==> MEM v u1)` by metis_tac[] >>
  metis_tac[]
QED

Triviality rta_revert_fold_fresh:
  !rs bbs s bbs' s'.
    FOLDL (\(blocks,sup) revert_bb.
      rta_transform_blocks_supply (fn with fn_blocks := [revert_bb]) sup blocks)
      (bbs,s) rs = (bbs',s') ==>
    rta_fresh_ext s.irs_used_vars s'.irs_used_vars
      (FLAT (MAP (\i. i.inst_outputs) (fn_insts_blocks bbs)))
      (FLAT (MAP (\i. i.inst_outputs) (fn_insts_blocks bbs'))) /\
    (ir_supply_inst_ok s ==>
     ir_supply_inst_ok s' /\
     rta_fresh_ext s.irs_used_inst_ids s'.irs_used_inst_ids
       (MAP (\i. i.inst_id) (fn_insts_blocks bbs))
       (MAP (\i. i.inst_id) (fn_insts_blocks bbs')))
Proof
  Induct >> simp[rta_fresh_ext_refl] >>
  rpt gen_tac >>
  Cases_on `rta_transform_blocks_supply (fn with fn_blocks := [h]) s bbs` >>
  rename1 `_ = (mid,smid)` >>
  strip_tac >>
  drule rta_transform_blocks_supply_insts >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  metis_tac[rta_fresh_ext_trans]
QED

Theorem rta_transform_function_supply_ssa_form:
  !s fn. ssa_form fn /\ ir_supply_covers_fn s fn ==>
         ssa_form (FST (rta_transform_function_supply s fn))
Proof
  rpt strip_tac >> simp[rta_transform_function_supply_def] >>
  gvs[AllCaseEqs()] >> pairarg_tac >> simp[] >>
  drule rta_revert_fold_fresh >> simp[rta_fresh_ext_def] >>
  strip_tac >> gvs[ssa_form_def, fn_insts_def] >>
  first_x_assum irule >> simp[] >>
  gvs[ir_supply_covers_fn_def, list_subset_def, EVERY_MEM, fn_ir_vars_def] >>
  metis_tac[fn_insts_blocks_outputs_ir_vars]
QED

Triviality rta_transform_blocks_supply_cfg:
  rta_transform_blocks_supply source s bbs = (bbs',s') /\
  (!bb. MEM bb bbs ==> bb_well_formed bb) /\
  fn_succs_closed (fn with fn_blocks := bbs) ==>
  MAP (\bb. bb.bb_label) bbs' = MAP (\bb. bb.bb_label) bbs /\
  (!bb. MEM bb bbs' ==> bb_well_formed bb) /\
  fn_succs_closed (fn with fn_blocks := bbs')
Proof
  strip_tac >>
  drule rta_transform_blocks_supply_rel >> strip_tac >>
  `MAP (\bb. bb.bb_label) bbs' = MAP (\bb. bb.bb_label) bbs` by
    (drule rta_list_rel_labels >> simp[]) >>
  `!bb'. MEM bb' bbs' ==>
         bb_well_formed bb' /\
         ?bb. MEM bb bbs /\ !l. MEM l (bb_succs bb') ==> MEM l (bb_succs bb)` by
    (rpt strip_tac >>
     drule_all LIST_REL_MEM_IMP_R >> strip_tac >> gvs[] >>
     `bb_well_formed x` by metis_tac[] >>
     drule_all rta_transform_insts_supply_bb_well_formed >> metis_tac[]) >>
  gvs[fn_succs_closed_def, fn_labels_def] >> metis_tac[]
QED

Triviality rta_revert_fold_cfg:
  !rs bbs s bbs' s'.
    FOLDL (\(blocks,sup) revert_bb.
      rta_transform_blocks_supply (fn with fn_blocks := [revert_bb]) sup blocks)
      (bbs,s) rs = (bbs',s') /\
    (!bb. MEM bb bbs ==> bb_well_formed bb) /\
    fn_succs_closed (fn with fn_blocks := bbs) ==>
    MAP (\bb. bb.bb_label) bbs' = MAP (\bb. bb.bb_label) bbs /\
    (!bb. MEM bb bbs' ==> bb_well_formed bb) /\
    fn_succs_closed (fn with fn_blocks := bbs')
Proof
  Induct >> simp[] >> rpt gen_tac >>
  Cases_on `rta_transform_blocks_supply (fn with fn_blocks := [h]) s bbs` >>
  rpt strip_tac >>
  drule_all rta_transform_blocks_supply_cfg >> strip_tac >>
  first_x_assum drule_all >> simp[]
QED

Theorem rta_transform_function_supply_wf_function:
  !s fn. wf_function fn /\ ir_supply_inst_ok s /\ ir_supply_covers_fn s fn ==>
         wf_function (FST (rta_transform_function_supply s fn))
Proof
  rpt strip_tac >> simp[rta_transform_function_supply_def] >>
  pairarg_tac >> simp[] >>
  drule rta_revert_fold_fresh >> strip_tac >>
  gvs[wf_function_def, fn_has_entry_def, fn_labels_def] >>
  qspecl_then [`rta_revert_blocks fn`, `fn.fn_blocks`, `s`, `bbs`, `s1`]
    mp_tac rta_revert_fold_cfg >>
  impl_tac >- simp[] >> strip_tac >>
  `bbs <> []` by (strip_tac >> gvs[]) >>
  simp[] >>
  gvs[fn_inst_ids_distinct_def, rta_inst_ids_blocks, fn_insts_blocks_inst_ids,
      ir_supply_covers_fn_def, list_subset_def, EVERY_MEM, fn_ir_inst_ids_def,
      rta_fresh_ext_def] >>
  metis_tac[]
QED
