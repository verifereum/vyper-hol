(*
 * Revert-to-Assert Pass — structural properties of the supply-threaded
 * transform: it keeps SSA form and function well-formedness, because the
 * inserted ISZERO output and ISZERO/ASSERT ids come fresh from the supply.
 *)

Theory rtaSupplyProofs
Ancestors
  rtaDefs irSupply venomFnScheduleRunner fmpStepChunk fmpStepList venomWf
  venomInst venomState list cfgTransform cfgTransformProps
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

Triviality rta_transform_insts_supply_cases:
  rta_transform_insts_supply label s insts = (out,s') ==>
  (insts = [] /\ out = [] /\ s' = s) \/
  (?prefix term tail.
     insts = prefix ++ [term] /\
     rta_transform_inst_supply label s term = (tail,s') /\
     out = prefix ++ tail)
Proof
  qspec_then `insts` strip_assume_tac SNOC_CASES >>
  gvs[rta_transform_insts_supply_def, SNOC_APPEND, REVERSE_APPEND] >>
  BasicProvers.TOP_CASE_TAC >> gvs[] >> metis_tac[]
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
  rpt strip_tac >> drule rta_transform_insts_supply_cases >> strip_tac >>
  gvs[rta_fresh_ext_refl, MAP_APPEND, FLAT_APPEND] >>
  drule rta_transform_inst_supply_fresh >> strip_tac >>
  metis_tac[rta_fresh_ext_append, rta_fresh_ext_refl]
QED

Theorem rta_transform_insts_supply_nonempty:
  !insts s out s'.
    rta_transform_insts_supply fn s insts = (out,s') ==>
    (out = [] <=> insts = [])
Proof
  rpt strip_tac >> drule rta_transform_insts_supply_cases >> strip_tac >>
  gvs[] >> drule rta_transform_inst_supply_shape >>
  Cases_on `tail` >> simp[list_terminal_def]
QED

Theorem rta_transform_insts_supply_no_phi:
  !insts s out s'.
    rta_transform_insts_supply fn s insts = (out,s') /\
    EVERY (\j. j.inst_opcode <> PHI) insts ==>
    EVERY (\j. j.inst_opcode <> PHI) out
Proof
  rpt strip_tac >> drule rta_transform_insts_supply_cases >> strip_tac >>
  gvs[EVERY_APPEND] >> drule rta_transform_inst_supply_shape >>
  strip_tac >> gvs[]
QED

Theorem rta_transform_insts_supply_phi_prefix:
  !insts s out s'.
    rta_transform_insts_supply fn s insts = (out,s') /\
    list_prefix (\j. j.inst_opcode = PHI) insts ==>
    list_prefix (\j. j.inst_opcode = PHI) out
Proof
  rpt strip_tac >> drule rta_transform_insts_supply_cases >> strip_tac >>
  gvs[list_prefix_append, list_prefix_def] >>
  drule rta_transform_inst_supply_shape >> strip_tac >> gvs[list_prefix_def] >>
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
  rpt strip_tac >> drule rta_transform_insts_supply_cases >> strip_tac >>
  gvs[list_terminal_def] >>
  drule rta_transform_inst_supply_shape >> strip_tac >> gvs[] >>
  `tail <> []` by (strip_tac >> gvs[list_terminal_def]) >>
  Cases_on `tail` >> gvs[list_terminal_append, list_terminal_def]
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

Triviality rta_transform_insts_supply_no_change:
  rta_transform_insts_supply label s insts = (insts,s') ==> s' = s
Proof
  strip_tac >> drule rta_transform_insts_supply_cases >> strip_tac >>
  gvs[] >> drule rta_transform_inst_supply_cases >> simp[] >> metis_tac[]
QED

val foldl_invariant = let
  val th = rich_listTheory.FOLDL_CONG_invariant
  val args = fst (strip_forall (concl th))
  val same_step = List.take (args,2) @ (List.nth (args,1) :: List.drop (args,3))
in
  GEN_ALL (SIMP_RULE (srw_ss()) [] (SPECL same_step th))
end;

Triviality rta_transform_blocks_supply_preserves:
  P (bbs,s) /\
  (!blocks supply pred bb label insts supply'.
     P (blocks,supply) /\ lookup_block pred blocks = SOME bb /\
     rta_transform_insts_supply label supply bb.bb_instructions = (insts,supply') ==>
     P (replace_block pred (bb with bb_instructions := insts) blocks,supply')) ==>
  P (rta_transform_blocks_supply fn s bbs)
Proof
  strip_tac >> Cases_on `FILTER is_simple_revert_block fn.fn_blocks` >>
  simp[rta_transform_blocks_supply_def, Excl "FOLDL"] >>
  irule foldl_invariant >> simp[] >>
  rpt strip_tac >> PairCases_on `a` >> gvs[] >>
  irule foldl_invariant >> simp[] >>
  rpt strip_tac >> PairCases_on `a` >> gvs[] >>
  BasicProvers.TOP_CASE_TAC >> gvs[] >>
  pairarg_tac >> gvs[] >>
  IF_CASES_TAC >> gvs[] >>
  metis_tac[rta_transform_insts_supply_no_change]
QED

Triviality rta_transform_blocks_supply_every:
  (!label supply inst out supply'.
     P inst /\ rta_transform_inst_supply label supply inst = (out,supply') ==>
     EVERY P out) /\
  EVERY (\bb. EVERY P bb.bb_instructions) bbs /\
  rta_transform_blocks_supply fn s bbs = (bbs',s') ==>
  EVERY (\bb. EVERY P bb.bb_instructions) bbs'
Proof
  strip_tac >>
  qspec_then `(\(blocks,sp). EVERY (\bb. EVERY P bb.bb_instructions) blocks)`
    (mp_tac o SIMP_RULE (srw_ss()) []) (Q.GEN `P` rta_transform_blocks_supply_preserves) >>
  simp[] >> disch_then irule >> rpt strip_tac >>
  `MEM bb blocks` by metis_tac[venomExecPropsTheory.lookup_block_MEM] >>
  `EVERY P bb.bb_instructions` by
    (qpat_x_assum `EVERY (\b. EVERY P b.bb_instructions) blocks`
       (qspec_then `bb` mp_tac o ONCE_REWRITE_RULE [EVERY_MEM]) >> simp[]) >>
  `EVERY P insts` by
    (drule rta_transform_insts_supply_cases >> strip_tac >>
     gvs[EVERY_APPEND] >> metis_tac[]) >>
  simp[replace_block_def, EVERY_MAP] >> simp[EVERY_MEM] >>
  rpt gen_tac >> strip_tac >> IF_CASES_TAC >> gvs[EVERY_MEM] >> metis_tac[]
QED

Theorem rta_transform_blocks_supply_property_origin:
  (!label supply inst out supply' j.
     rta_transform_inst_supply label supply inst = (out,supply') /\ MEM j out /\ Q j ==>
     Q inst) /\
  rta_transform_blocks_supply fn s bbs = (bbs',s') /\
  MEM bb bbs' /\ MEM j bb.bb_instructions /\ Q j ==>
  ?source inst. MEM source bbs /\ MEM inst source.bb_instructions /\ Q inst
Proof
  strip_tac >> CCONTR_TAC >>
  `EVERY (\b. EVERY (\i. ~Q i) b.bb_instructions) bbs` by
    (simp[EVERY_MEM] >> metis_tac[]) >>
  `!label supply inst out supply'.
     ~Q inst /\ rta_transform_inst_supply label supply inst = (out,supply') ==>
     EVERY (\i. ~Q i) out` by
    (simp[EVERY_MEM] >> metis_tac[]) >>
  drule_all (SIMP_RULE (srw_ss()) []
    (Q.INST [`P` |-> `\i. ~Q i`] rta_transform_blocks_supply_every)) >>
  disch_then (qspec_then `bb` mp_tac o ONCE_REWRITE_RULE [EVERY_MEM]) >> simp[] >>
  simp[EXISTS_MEM] >> qexists_tac `j` >> simp[]
QED

Triviality rta_replace_block_absent:
  !blocks. ~MEM pred (MAP (\bb. bb.bb_label) blocks) ==>
  replace_block pred bb' blocks = blocks
Proof
  Induct >> simp[replace_block_def] >> fs[replace_block_def]
QED

Triviality rta_replace_block_fresh_ext:
  ALL_DISTINCT (MAP (\bb. bb.bb_label) blocks) /\
  lookup_block pred blocks = SOME bb /\
  rta_fresh_ext u u' (fields bb.bb_instructions) (fields insts) ==>
  rta_fresh_ext u u' (FLAT (MAP (\b. fields b.bb_instructions) blocks))
    (FLAT (MAP (\b. fields b.bb_instructions)
        (replace_block pred (bb with bb_instructions := insts) blocks)))
Proof
  strip_tac >> drule venomExecPropsTheory.lookup_block_label >> strip_tac >>
  drule venomExecPropsTheory.lookup_block_MEM >> strip_tac >>
  drule (iffLR MEM_SPLIT) >> strip_tac >> gvs[ALL_DISTINCT_APPEND] >>
  rename1 `lookup_block _ (left ++ _ :: right) = SOME bb` >>
  `replace_block bb.bb_label (bb with bb_instructions := insts) left = left /\
   replace_block bb.bb_label (bb with bb_instructions := insts) right = right` by
    metis_tac[rta_replace_block_absent] >>
  fs[replace_block_def] >> simp[replace_block_def, MAP_APPEND, FLAT_APPEND] >>
  metis_tac[rta_fresh_ext_append, rta_fresh_ext_refl]
QED

Triviality rta_fresh_ext_trans:
  rta_fresh_ext u v xs ys /\ rta_fresh_ext v w ys zs ==>
  rta_fresh_ext u w xs zs
Proof
  rw[rta_fresh_ext_def] >> metis_tac[]
QED

Theorem rta_transform_blocks_supply_fresh:
  ALL_DISTINCT (MAP (\bb. bb.bb_label) bbs) /\
  rta_transform_blocks_supply fn s bbs = (bbs',s') ==>
  MAP (\bb. bb.bb_label) bbs' = MAP (\bb. bb.bb_label) bbs /\
  rta_fresh_ext s.irs_used_vars s'.irs_used_vars
    (FLAT (MAP (\bb. FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions)) bbs))
    (FLAT (MAP (\bb. FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions)) bbs')) /\
  (ir_supply_inst_ok s ==>
   ir_supply_inst_ok s' /\
   rta_fresh_ext s.irs_used_inst_ids s'.irs_used_inst_ids
     (FLAT (MAP (\bb. MAP (\i. i.inst_id) bb.bb_instructions) bbs))
     (FLAT (MAP (\bb. MAP (\i. i.inst_id) bb.bb_instructions) bbs')))
Proof
  strip_tac >>
  qspec_then `\(blocks,sp).
      MAP (\bb. bb.bb_label) blocks = MAP (\bb. bb.bb_label) bbs /\
      rta_fresh_ext s.irs_used_vars sp.irs_used_vars
        (FLAT (MAP (\bb. FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions)) bbs))
        (FLAT (MAP (\bb. FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions)) blocks)) /\
      (ir_supply_inst_ok s ==>
       ir_supply_inst_ok sp /\
       rta_fresh_ext s.irs_used_inst_ids sp.irs_used_inst_ids
         (FLAT (MAP (\bb. MAP (\i. i.inst_id) bb.bb_instructions) bbs))
         (FLAT (MAP (\bb. MAP (\i. i.inst_id) bb.bb_instructions) blocks)))`
    mp_tac (Q.GEN `P` rta_transform_blocks_supply_preserves) >>
  simp[rta_fresh_ext_refl] >> disch_then irule >>
  rpt strip_tac >> gs[] >>
  imp_res_tac venomExecPropsTheory.lookup_block_label >>
  gs[fn_labels_replace_block] >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) blocks)` by metis_tac[] >>
  drule rta_transform_insts_supply_fresh >> strip_tac
  >~ [`rta_fresh_ext s.irs_used_vars _ _ _`] >-
    (drule_all (SIMP_RULE (srw_ss()) []
       (Q.ISPEC `\is. FLAT (MAP (\i:instruction. i.inst_outputs) is)`
          (Q.GEN `fields` rta_replace_block_fresh_ext))) >>
     qpat_x_assum `rta_fresh_ext s.irs_used_vars supply.irs_used_vars _ _` (fn prior =>
       disch_then (ACCEPT_TAC o MATCH_MP rta_fresh_ext_trans o CONJ prior)))
  >~ [`ir_supply_inst_ok supply'`] >- fs[] >>
  qpat_x_assum `ir_supply_inst_ok supply ==> _` (drule_then strip_assume_tac) >>
  drule_all (SIMP_RULE (srw_ss()) []
    (Q.ISPEC `MAP (\i:instruction. i.inst_id)` (Q.GEN `fields` rta_replace_block_fresh_ext))) >>
  qpat_x_assum `rta_fresh_ext s.irs_used_inst_ids supply.irs_used_inst_ids _ _` (fn prior =>
    disch_then (ACCEPT_TAC o MATCH_MP rta_fresh_ext_trans o CONJ prior))
QED

Theorem rta_transform_blocks_supply_well_formed:
  EVERY (\bb. bb_well_formed bb /\ EVERY (\l. MEM l labels) (bb_succs bb)) bbs /\
  rta_transform_blocks_supply fn s bbs = (bbs',s') ==>
  EVERY (\bb. bb_well_formed bb /\ EVERY (\l. MEM l labels) (bb_succs bb)) bbs'
Proof
  strip_tac >>
  qspec_then `(\(blocks,sp).
      EVERY (\bb. bb_well_formed bb /\ EVERY (\l. MEM l labels) (bb_succs bb)) blocks)`
    mp_tac (Q.GEN `P` rta_transform_blocks_supply_preserves) >>
  simp[] >> disch_then irule >> rpt strip_tac >>
  `MEM bb blocks` by metis_tac[venomExecPropsTheory.lookup_block_MEM] >>
  `bb_well_formed bb /\ EVERY (\l. MEM l labels) (bb_succs bb)` by
    (qpat_x_assum `EVERY (\b. bb_well_formed b /\ EVERY (\l. MEM l labels) (bb_succs b)) blocks`
       (qspec_then `bb` mp_tac o ONCE_REWRITE_RULE [EVERY_MEM]) >> simp[]) >>
  qspecl_then [`bb`, `label`, `supply`, `bb with bb_instructions := insts`, `supply'`]
    mp_tac (Q.GENL [`bb`, `fn`, `s`, `bb'`, `s'`] rta_transform_insts_supply_bb_well_formed) >>
  simp[] >> strip_tac >>
  simp[replace_block_def, EVERY_MAP] >> rw[EVERY_MEM] >> fs[EVERY_MEM] >> metis_tac[]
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

Triviality rta_outputs_blocks:
  !bbs. FLAT (MAP (\bb. FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions)) bbs) =
        FLAT (MAP (\i. i.inst_outputs) (fn_insts_blocks bbs))
Proof
  Induct >> simp[fn_insts_blocks_def, MAP_APPEND, FLAT_APPEND]
QED

Theorem rta_transform_function_supply_ssa_form:
  !s fn. ALL_DISTINCT (fn_labels fn) /\ ssa_form fn /\ ir_supply_covers_fn s fn ==>
         ssa_form (FST (rta_transform_function_supply s fn))
Proof
  rpt strip_tac >> simp[rta_transform_function_supply_def] >>
  Cases_on `rta_transform_blocks_supply fn s fn.fn_blocks` >> simp[] >>
  fs[fn_labels_def] >> drule_all rta_transform_blocks_supply_fresh >>
  simp[rta_outputs_blocks, rta_fresh_ext_def, ssa_form_def, fn_insts_def] >> strip_tac >>
  fs[ir_supply_covers_fn_def, list_subset_def, EVERY_MEM, fn_ir_vars_def,
     ssa_form_def, fn_insts_def] >>
  qpat_x_assum `(_ ==> ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) (fn_insts_blocks _))))`
    irule >> metis_tac[fn_insts_blocks_outputs_ir_vars]
QED

Theorem rta_transform_function_supply_wf_function:
  !s fn. wf_function fn /\ ir_supply_inst_ok s /\ ir_supply_covers_fn s fn ==>
         wf_function (FST (rta_transform_function_supply s fn))
Proof
  rpt strip_tac >> simp[rta_transform_function_supply_def] >>
  Cases_on `rta_transform_blocks_supply fn s fn.fn_blocks` >> simp[] >>
  rename1 `rta_transform_blocks_supply fn s fn.fn_blocks = (bbs',s')` >>
  `EVERY (\bb. bb_well_formed bb /\ EVERY (\l. MEM l (fn_labels fn)) (bb_succs bb)) fn.fn_blocks` by
    (fs[wf_function_def, fn_succs_closed_def, EVERY_MEM] >> metis_tac[]) >>
  fs[wf_function_def, fn_labels_def, fn_succs_closed_def] >>
  drule_all rta_transform_blocks_supply_fresh >> simp[] >> strip_tac >>
  drule_all rta_transform_blocks_supply_well_formed >> simp[EVERY_MEM] >> strip_tac >>
  `bbs' <> []` by (strip_tac >> gvs[fn_has_entry_def]) >>
  gvs[wf_function_def, fn_labels_def, fn_has_entry_def, fn_succs_closed_def] >>
  gvs[rta_fresh_ext_def, fn_inst_ids_distinct_def] >>
  fs[ir_supply_covers_fn_def, list_subset_def, EVERY_MEM, fn_ir_inst_ids_def,
     rta_inst_ids_blocks] >> metis_tac[]
QED
