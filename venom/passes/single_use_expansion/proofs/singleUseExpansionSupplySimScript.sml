(* Supply expansion: structural and semantic segment interfaces. *)
Theory singleUseExpansionSupplySim
Ancestors cfgNormBase[qualified,ignore_grammar]
  singleUseExpansionSupplyProofs singleUseExpansionDefs irSupply
  stateFrame stateEquiv venomExecProps venomExecProofs
  venomExecSemantics venomWf venomInst venomState
  analysisSimDefs instIdxIndep execEquivParamProofs passSharedSubst
  venomFnScheduleRunner ctxLookupAgreeHelpers cfgWf contextCodegenRelProps
  venomWfProps singleUseExpansionBlockSegments singleUseExpansionJoinEdges
  singleUseExpansionJoinFold singleUseExpansionJoinUses

(* Control indices are related separately by segment alignment. *)
Definition sue_state_rel_def:
  sue_state_rel protected st tt <=>
    execution_frame st = execution_frame tt /\
    st.vs_current_bb = tt.vs_current_bb /\
    st.vs_prev_bb = tt.vs_prev_bb /\
    (!v. v IN protected ==> FLOOKUP st.vs_vars v = FLOOKUP tt.vs_vars v)
End

Theorem sue_state_rel_refl[simp]:
  sue_state_rel protected st st
Proof
  simp[sue_state_rel_def]
QED

Theorem sue_state_rel_trans:
  sue_state_rel protected st tt /\ sue_state_rel protected tt uu ==>
  sue_state_rel protected st uu
Proof
  simp[sue_state_rel_def] >> metis_tac[]
QED

Theorem sue_state_rel_fresh_write:
  sue_state_rel protected st tt /\ ~(v IN protected) ==>
  sue_state_rel protected st (tt with vs_vars := tt.vs_vars |+ (v,w))
Proof
  simp[sue_state_rel_def, finite_mapTheory.FLOOKUP_UPDATE] >>
  metis_tac[]
QED

(* The copies execute in allocation order, while the supply conses the
   most recently allocated name onto the front. *)
Theorem sue_expand_ops_supply_prefix:
  !dfg inst s ops k assigns new_ops s'.
    ir_supply_inst_ok s /\
    sue_expand_ops_supply dfg inst s ops k = (assigns,new_ops,s') ==>
    EVERY (\a. a.inst_opcode = ASSIGN /\ LENGTH a.inst_outputs = 1) assigns /\
    s'.irs_used_vars = REVERSE (FLAT (MAP (\a. a.inst_outputs) assigns)) ++
                       s.irs_used_vars /\
    ALL_DISTINCT (FLAT (MAP (\a. a.inst_outputs) assigns)) /\
    EVERY (\v. ~MEM v s.irs_used_vars)
          (FLAT (MAP (\a. a.inst_outputs) assigns))
Proof
  Induct_on `ops`
  >- simp[sue_expand_ops_supply_def] >>
  rpt gen_tac >> simp[Once sue_expand_ops_supply_def] >>
  Cases_on `sue_needs_assign dfg inst k` >> simp[]
  >- (Cases_on `sue_alloc_assign_supply s h` >> PairCases_on `r` >>
      rename1 `sue_alloc_assign_supply s h = (a,new_op,s1)` >>
      Cases_on `sue_expand_ops_supply dfg inst s1 ops (k + 1)` >>
      PairCases_on `r` >> simp[] >> strip_tac >> gvs[] >>
      drule singleUseExpansionSupplyProofsTheory.sue_alloc_assign_supply_shape >> strip_tac >>
      drule_all sue_alloc_assign_supply_contract >> strip_tac >>
      first_x_assum drule_all >> strip_tac >>
      gvs[listTheory.EVERY_MEM] >> metis_tac[]) >>
  Cases_on `sue_expand_ops_supply dfg inst s ops (k + 1)` >>
  PairCases_on `r` >> simp[] >> strip_tac >> gvs[] >>
  first_x_assum drule_all >> simp[]
QED

Theorem sue_expand_inst_supply_skip:
  sue_should_skip inst.inst_opcode ==>
  sue_expand_inst_supply dfg s inst = ([inst],s)
Proof
  simp[sue_expand_inst_supply_def]
QED

Theorem sue_expand_inst_supply_segment:
  ir_supply_inst_ok s /\
  sue_expand_inst_supply dfg s inst = (out,s') ==>
  ?assigns new_ops.
    out = assigns ++ [inst with inst_operands := new_ops] /\
    EVERY (\a. a.inst_opcode = ASSIGN /\ LENGTH a.inst_outputs = 1) assigns /\
    s'.irs_used_vars = REVERSE (FLAT (MAP (\a. a.inst_outputs) assigns)) ++
                       s.irs_used_vars /\
    ALL_DISTINCT (FLAT (MAP (\a. a.inst_outputs) assigns)) /\
    EVERY (\v. ~MEM v s.irs_used_vars)
          (FLAT (MAP (\a. a.inst_outputs) assigns))
Proof
  strip_tac >> Cases_on `sue_should_skip inst.inst_opcode`
  >- (gvs[sue_expand_inst_supply_def] >>
      qexists_tac `inst.inst_operands` >> simp[]) >>
  qabbrev_tac `stored = python_stack_operands inst.inst_opcode inst.inst_operands` >>
  Cases_on `sue_expand_ops_supply dfg (inst with inst_operands := stored) s stored 0` >>
  PairCases_on `r` >>
  rename1 `sue_expand_ops_supply _ _ _ _ _ = (pre,rewritten,s1)` >>
  gvs[sue_expand_inst_supply_def] >>
  drule_all sue_expand_ops_supply_prefix >> strip_tac >>
  qexists_tac `python_stack_operands inst.inst_opcode rewritten` >> simp[]
QED

Theorem sue_expand_inst_supply_nonempty:
  sue_expand_inst_supply dfg s inst = (out,s') ==> out <> []
Proof
  strip_tac >>
  drule singleUseExpansionOperandSyntaxTheory.sue_expand_inst_supply_syntax >>
  strip_tac >> simp[]
QED

Theorem sue_expand_inst_supply_last:
  sue_expand_inst_supply dfg s inst = (out,s') ==>
  (LAST out).inst_opcode = inst.inst_opcode /\
  (LAST out).inst_outputs = inst.inst_outputs /\
  (LAST out).inst_id = inst.inst_id
Proof
  strip_tac >>
  drule singleUseExpansionOperandSyntaxTheory.sue_expand_inst_supply_syntax >>
  strip_tac >> simp[]
QED

(* This interface is independent of the tail and of supply well-formedness. *)
Theorem sue_expand_ops_supply_preserved_head:
  ~sue_needs_assign dfg inst k /\
  sue_expand_ops_supply dfg inst s (op::ops) k = (assigns,new_ops,s') ==>
  ?rest. new_ops = op::rest /\
    sue_expand_ops_supply dfg inst s ops (k + 1) = (assigns,rest,s')
Proof
  strip_tac >>
  Cases_on `sue_expand_ops_supply dfg inst s ops (k + 1)` >>
  PairCases_on `r` >> gvs[sue_expand_ops_supply_def]
QED

Theorem sue_expand_ops_supply_structural_head:
  (inst.inst_opcode = LOG \/ inst.inst_opcode = DRET) /\
  inst.inst_operands = op::ops /\
  sue_expand_ops_supply dfg inst s inst.inst_operands 0 =
    (assigns,new_ops,s') ==>
  ?rest. new_ops = op::rest /\
    sue_expand_ops_supply dfg inst s ops 1 = (assigns,rest,s')
Proof
  strip_tac >>
  `~sue_needs_assign dfg inst 0` by simp[sue_needs_assign_def] >>
  gvs[] >> drule_all sue_expand_ops_supply_preserved_head >> simp[]
QED

Theorem sue_expand_inst_supply_labels:
  sue_expand_inst_supply dfg s inst = (out,s') ==>
  MAP sue_operand_label (LAST out).inst_operands =
  MAP sue_operand_label inst.inst_operands
Proof
  strip_tac >> Cases_on `sue_should_skip inst.inst_opcode`
  >- gvs[sue_expand_inst_supply_def] >>
  qabbrev_tac `stored = python_stack_operands inst.inst_opcode inst.inst_operands` >>
  Cases_on `sue_expand_ops_supply dfg (inst with inst_operands := stored) s stored 0` >>
  PairCases_on `r` >>
  rename1 `sue_expand_ops_supply _ _ _ _ _ = (pre,rewritten,s1)` >>
  gvs[sue_expand_inst_supply_def] >>
  drule singleUseExpansionOperandSyntaxTheory.sue_expand_ops_supply_syntax >> strip_tac >>
  `MAP sue_operand_label rewritten = MAP sue_operand_label stored` by
    (irule sue_expand_ops_supply_operand_labels >> goal_assum (drule_at Any) >> simp[]) >>
  Cases_on `LENGTH inst.inst_operands < 2 \/ ir_specific_operand_order inst.inst_opcode` >>
  fs[Abbr `stored`, python_stack_operands_def, listTheory.MAP_REVERSE]
QED

Theorem sue_expand_inst_supply_structural_head:
  (inst.inst_opcode = LOG \/ inst.inst_opcode = DRET) /\
  inst.inst_operands = op::ops /\
  sue_expand_inst_supply dfg s inst = (out,s') ==>
  ?rest. (LAST out).inst_operands = op::rest
Proof
  strip_tac >> Cases_on `sue_should_skip inst.inst_opcode`
  >- gvs[sue_expand_inst_supply_def] >>
  Cases_on `sue_expand_ops_supply dfg inst s (op::ops) 0` >>
  PairCases_on `r` >>
  `inst with inst_operands := op::ops = inst` by simp[instruction_component_equality] >>
  gvs[sue_expand_inst_supply_def, python_stack_operands_def,
      ir_specific_operand_order_def] >>
  metis_tac[sue_expand_ops_supply_structural_head]
QED

(* Retain segment boundaries rather than recovering them from transformed IR. *)
Definition sue_segments_supply_def:
  sue_segments_supply dfg s [] = ([],s) /\
  sue_segments_supply dfg s (inst::insts) =
    case sue_expand_inst_supply dfg s inst of (out,s1) =>
    case sue_segments_supply dfg s1 insts of (segs,s2) =>
      (out::segs,s2)
End

Definition sue_segment_offset_def:
  sue_segment_offset segs i = LENGTH (FLAT (TAKE i segs))
End

Theorem sue_segments_supply_flat:
  !insts dfg s segs s'.
    sue_segments_supply dfg s insts = (segs,s') ==>
    sue_expand_insts_supply dfg s insts = (FLAT segs,s')
Proof
  Induct >> rpt gen_tac >> strip_tac
  >- gvs[sue_segments_supply_def, sue_expand_insts_supply_def] >>
  Cases_on `sue_expand_inst_supply dfg s h` >>
  Cases_on `sue_segments_supply dfg r insts` >>
  gvs[sue_segments_supply_def, sue_expand_insts_supply_def] >>
  first_x_assum drule >> simp[]
QED

Theorem sue_segments_supply_length:
  !insts dfg s segs s'.
    sue_segments_supply dfg s insts = (segs,s') ==>
    LENGTH segs = LENGTH insts
Proof
  Induct >> rpt gen_tac >> strip_tac
  >- gvs[sue_segments_supply_def] >>
  Cases_on `sue_expand_inst_supply dfg s h` >>
  Cases_on `sue_segments_supply dfg r insts` >>
  gvs[sue_segments_supply_def] >> metis_tac[]
QED

Theorem sue_segments_supply_nonempty:
  !insts dfg s segs s'.
    sue_segments_supply dfg s insts = (segs,s') ==>
    EVERY (\seg. seg <> []) segs
Proof
  Induct >> rpt gen_tac >> strip_tac
  >- gvs[sue_segments_supply_def] >>
  Cases_on `sue_expand_inst_supply dfg s h` >>
  Cases_on `sue_segments_supply dfg r insts` >>
  gvs[sue_segments_supply_def] >>
  metis_tac[sue_expand_inst_supply_nonempty]
QED

Theorem sue_segments_supply_index:
  !insts dfg s segs s' i.
    sue_segments_supply dfg s insts = (segs,s') /\ i < LENGTH insts ==>
    ?si sj. sue_expand_inst_supply dfg si (EL i insts) = (EL i segs,sj) /\
            (ir_supply_inst_ok s ==> sue_supply_extends s si)
Proof
  Induct >> rpt gen_tac >> strip_tac
  >- gvs[sue_segments_supply_def] >>
  Cases_on `sue_expand_inst_supply dfg s h` >>
  Cases_on `sue_segments_supply dfg r insts` >>
  gvs[sue_segments_supply_def] >>
  Cases_on `i`
  >- (gvs[] >> qexistsl [`s`,`r`] >>
      simp[sue_supply_extends_refl]) >>
  gvs[] >> first_x_assum drule_all >> strip_tac >>
  qexistsl [`si`,`sj`] >> simp[] >> strip_tac >>
  `sue_supply_extends s r` by metis_tac[sue_expand_inst_supply_extends] >>
  `ir_supply_inst_ok r` by gvs[sue_supply_extends_def] >>
  metis_tac[sue_supply_extends_trans]
QED

Theorem sue_segment_offset_zero[simp]:
  sue_segment_offset segs 0 = 0
Proof
  simp[sue_segment_offset_def]
QED

Theorem sue_segment_offset_cons[simp]:
  sue_segment_offset (seg::segs) (SUC i) =
    LENGTH seg + sue_segment_offset segs i
Proof
  simp[sue_segment_offset_def]
QED

Theorem sue_segment_offset_end[simp]:
  sue_segment_offset segs (LENGTH segs) = LENGTH (FLAT segs)
Proof
  simp[sue_segment_offset_def]
QED

Theorem sue_segment_offset_suc:
  !segs i. i < LENGTH segs ==>
    sue_segment_offset segs (SUC i) =
      sue_segment_offset segs i + LENGTH (EL i segs)
Proof
  Induct >> Cases_on `i` >> simp[]
QED

Theorem sue_segment_offset_el:
  !segs i j. i < LENGTH segs /\ j < LENGTH (EL i segs) ==>
    EL (sue_segment_offset segs i + j) (FLAT segs) = EL j (EL i segs)
Proof
  Induct >> rpt gen_tac >> strip_tac
  >- gvs[] >>
  Cases_on `i` >> gvs[listTheory.EL_APPEND_EQN]
QED

Theorem sue_segment_offset_bound:
  !segs i. i <= LENGTH segs ==>
    sue_segment_offset segs i <= LENGTH (FLAT segs)
Proof
  Induct >> Cases_on `i` >> simp[]
QED

Theorem sue_segment_interior:
  !segs k. k < LENGTH (FLAT segs) ==>
    ?i j. i < LENGTH segs /\ j < LENGTH (EL i segs) /\
          k = sue_segment_offset segs i + j
Proof
  Induct >> rpt gen_tac >> strip_tac
  >- gvs[] >>
  gvs[] >> Cases_on `k < LENGTH h`
  >- (qexistsl [`0`,`k`] >> simp[]) >>
  first_x_assum (qspec_then `k - LENGTH h` mp_tac) >>
  simp[] >> strip_tac >>
  qexistsl [`SUC i`,`j`] >> simp[]
QED

Theorem sue_segment_offset_strict:
  !segs i j. EVERY (\seg. seg <> []) segs /\
    i < j /\ j <= LENGTH segs ==>
    sue_segment_offset segs i < sue_segment_offset segs j
Proof
  Induct >> rpt gen_tac >> strip_tac
  >- gvs[] >>
  Cases_on `i` >> Cases_on `j` >> gvs[] >>
  Cases_on `h` >> gvs[]
QED

Theorem sue_segment_offset_mono:
  !segs i j. i <= j /\ j <= LENGTH segs ==>
    sue_segment_offset segs i <= sue_segment_offset segs j
Proof
  Induct >> rpt gen_tac >> strip_tac
  >- gvs[] >>
  Cases_on `i` >> Cases_on `j` >> gvs[]
QED

Theorem sue_segment_interior_unique:
  i < LENGTH segs /\ i' < LENGTH segs /\
  j < LENGTH (EL i segs) /\ j' < LENGTH (EL i' segs) /\
  sue_segment_offset segs i + j = sue_segment_offset segs i' + j' ==>
  i = i' /\ j = j'
Proof
  strip_tac >>
  Cases_on `i = i'` >- gvs[] >>
  `sue_segment_offset segs (SUC i) =
   sue_segment_offset segs i + LENGTH (EL i segs)` by
    simp[sue_segment_offset_suc] >>
  `sue_segment_offset segs (SUC i') =
   sue_segment_offset segs i' + LENGTH (EL i' segs)` by
    simp[sue_segment_offset_suc] >>
  Cases_on `i < i'`
  >- (`sue_segment_offset segs (SUC i) <= sue_segment_offset segs i'` by
        (irule sue_segment_offset_mono >> simp[]) >> gvs[]) >>
  `sue_segment_offset segs (SUC i') <= sue_segment_offset segs i` by
    (irule sue_segment_offset_mono >> simp[]) >> gvs[]
QED

Theorem sue_expand_block_supply_label:
  sue_expand_block_supply dfg s bb = (bb',s') ==>
  bb'.bb_label = bb.bb_label
Proof
  Cases_on `sue_expand_insts_supply dfg s bb.bb_instructions` >>
  simp[sue_expand_block_supply_def] >> strip_tac >> gvs[]
QED

Theorem sue_expand_blocks_supply_labels:
  !bbs dfg s bbs' s'.
    sue_expand_blocks_supply dfg s bbs = (bbs',s') ==>
    MAP (\bb. bb.bb_label) bbs' = MAP (\bb. bb.bb_label) bbs
Proof
  Induct >> rpt gen_tac >> strip_tac
  >- gvs[sue_expand_blocks_supply_def] >>
  Cases_on `sue_expand_block_supply dfg s h` >>
  Cases_on `sue_expand_blocks_supply dfg r bbs` >>
  gvs[sue_expand_blocks_supply_def] >>
  metis_tac[sue_expand_block_supply_label]
QED

Theorem sue_expand_blocks_supply_lookup:
  !bbs dfg s bbs' s' lbl bb.
    sue_expand_blocks_supply dfg s bbs = (bbs',s') /\
    lookup_block lbl bbs = SOME bb ==>
    ?bb' si sj. lookup_block lbl bbs' = SOME bb' /\
                sue_expand_block_supply dfg si bb = (bb',sj) /\
                (ir_supply_inst_ok s ==> sue_supply_extends s si)
Proof
  Induct >> rpt gen_tac >> strip_tac
  >- gvs[lookup_block_def, listTheory.FIND_thm] >>
  Cases_on `sue_expand_block_supply dfg s h` >>
  Cases_on `sue_expand_blocks_supply dfg r bbs` >>
  gvs[sue_expand_blocks_supply_def] >>
  drule sue_expand_block_supply_label >> strip_tac >>
  `ir_supply_inst_ok s ==> sue_supply_extends s r /\ ir_supply_inst_ok r` by
    (strip_tac >> drule_all sue_expand_block_supply_extends >>
     simp[sue_supply_extends_def] >> metis_tac[]) >>
  Cases_on `h.bb_label = lbl`
  >- (gvs[lookup_block_def, listTheory.FIND_thm] >>
      metis_tac[sue_supply_extends_refl]) >>
  gvs[lookup_block_def, listTheory.FIND_thm] >>
  first_x_assum drule_all >> strip_tac >>
  qexistsl_tac [`bb''`, `si`, `sj`] >> simp[] >>
  strip_tac >> irule sue_supply_extends_trans >>
  qexists_tac `r` >> simp[]
QED

Theorem sue_expand_inst_supply_nonphi:
  ir_supply_inst_ok s /\ inst.inst_opcode <> PHI /\
  sue_expand_inst_supply dfg s inst = (out,s') ==>
  EVERY (\i. i.inst_opcode <> PHI) out
Proof
  strip_tac >> drule_all sue_expand_inst_supply_segment >> strip_tac >>
  gvs[listTheory.EVERY_APPEND, listTheory.EVERY_MEM] >> metis_tac[]
QED

Theorem sue_nonphi_prefix:
  EVERY (\i. i.inst_opcode <> PHI) out /\ out <> [] ==>
  phi_prefix_length (out ++ tail) = 0 /\
  eval_phis st (out ++ tail) = OK st
Proof
  Cases_on `out` >> simp[phi_prefix_length_def, eval_phis_def] >>
  strip_tac >> simp[phi_prefix_length_def, eval_phis_def]
QED

Theorem sue_expand_insts_supply_phis:
  !insts dfg s out s' st.
    ir_supply_inst_ok s /\
    sue_expand_insts_supply dfg s insts = (out,s') ==>
    phi_prefix_length out = phi_prefix_length insts /\
    eval_phis st out = eval_phis st insts
Proof
  Induct >> rpt gen_tac >> strip_tac
  >- gvs[sue_expand_insts_supply_def] >>
  Cases_on `sue_expand_inst_supply dfg s h` >>
  rename1 `sue_expand_inst_supply dfg s h = (head_out,s1)` >>
  Cases_on `sue_expand_insts_supply dfg s1 insts` >>
  rename1 `sue_expand_insts_supply dfg s1 insts = (tail_out,s2)` >>
  gvs[sue_expand_insts_supply_def] >>
  `sue_supply_extends s s1` by metis_tac[sue_expand_inst_supply_extends] >>
  `ir_supply_inst_ok s1` by gvs[sue_supply_extends_def] >>
  Cases_on `h.inst_opcode = PHI`
  >- (`sue_should_skip h.inst_opcode` by simp[sue_should_skip_def] >>
      drule_all sue_expand_inst_supply_skip >> strip_tac >>
      gvs[] >> first_x_assum drule_all >>
      disch_then (qspec_then `st` assume_tac) >>
      simp[phi_prefix_length_def, eval_phis_def]) >>
  `EVERY (\i. i.inst_opcode <> PHI) head_out` by
    metis_tac[sue_expand_inst_supply_nonphi] >>
  `head_out <> []` by metis_tac[sue_expand_inst_supply_nonempty] >>
  drule_all sue_nonphi_prefix >> simp[phi_prefix_length_def, eval_phis_def]
QED

Theorem sue_expand_function_supply_labels:
  sue_expand_function_supply s fn = (fn',s') ==>
  MAP (\bb. bb.bb_label) fn'.fn_blocks = MAP (\bb. bb.bb_label) fn.fn_blocks
Proof
  strip_tac >> Cases_on `EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn)`
  >- (Cases_on `sue_expand_blocks_supply (dfg_build_function fn) s fn.fn_blocks` >>
      gvs[sue_expand_function_supply_def] >> metis_tac[sue_expand_blocks_supply_labels]) >>
  Cases_on `sue_join_fold fn s` >> PairCases_on `r` >>
  drule_all sue_expand_function_supply_join >>
  disch_then (fn th => gvs[th, listTheory.MAP_MAP_o, combinTheory.o_DEF])
QED

Theorem sue_expand_function_supply_identity:
  sue_expand_function_supply s fn = (fn',s') ==>
  fn'.fn_name = fn.fn_name /\ fn_entry_label fn' = fn_entry_label fn
Proof
  strip_tac >> conj_tac
  >- (drule sue_expand_function_supply_structural >> simp[fn_identity_metadata_eq_def]) >>
  drule sue_expand_function_supply_labels >>
  Cases_on `fn.fn_blocks` >> Cases_on `fn'.fn_blocks` >>
  simp[fn_entry_label_def, entry_block_def]
QED

Theorem sue_expand_function_supply_lookup_no_phi:
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn) /\
  sue_expand_function_supply s fn = (fn',s') /\
  lookup_block lbl fn.fn_blocks = SOME bb ==>
  ?bb' si sj. lookup_block lbl fn'.fn_blocks = SOME bb' /\
              sue_expand_block_supply (dfg_build_function fn) si bb = (bb',sj) /\
              (ir_supply_inst_ok s ==> sue_supply_extends s si)
Proof
  strip_tac >>
  Cases_on `sue_expand_blocks_supply (dfg_build_function fn) s fn.fn_blocks` >>
  gvs[sue_expand_function_supply_def] >>
  drule_all sue_expand_blocks_supply_lookup >> simp[]
QED

Theorem sue_expand_block_supply_segments:
  sue_expand_block_supply dfg s bb = (bb',s') ==>
  ?segs. sue_segments_supply dfg s bb.bb_instructions = (segs,s') /\
         bb' = bb with bb_instructions := FLAT segs
Proof
  strip_tac >>
  Cases_on `sue_segments_supply dfg s bb.bb_instructions` >>
  drule sue_segments_supply_flat >> strip_tac >>
  gvs[sue_expand_block_supply_def]
QED

(* At PHI entry the two indices agree; later segment positions need not. *)
Theorem sue_state_rel_entry_equiv:
  sue_state_rel protected st tt /\ st.vs_inst_idx = tt.vs_inst_idx <=>
  state_equiv (COMPL protected) st tt
Proof
  simp[sue_state_rel_def, state_equiv_def, execution_equiv_def,
       lookup_var_def] >> metis_tac[]
QED

Theorem sue_eval_phis_entry:
  sue_state_rel protected st tt /\ st.vs_inst_idx = tt.vs_inst_idx /\
  EVERY (\inst. inst.inst_opcode = PHI ==>
    !v. MEM (Var v) inst.inst_operands ==> v IN protected) insts /\
  eval_phis st insts = OK st' ==>
  ?tt'. eval_phis tt insts = OK tt' /\
    sue_state_rel protected st' tt' /\ st'.vs_inst_idx = tt'.vs_inst_idx
Proof
  strip_tac >>
  `state_equiv (COMPL protected) st tt` by
    simp[GSYM sue_state_rel_entry_equiv] >>
  drule eval_phis_state_equiv >>
  disch_then (qspec_then `insts` mp_tac) >>
  simp[] >> strip_tac >>
  qexists_tac `s2'` >> simp[sue_state_rel_entry_equiv]
QED

Theorem sue_expand_blocks_supply_lookup_back:
  !bbs dfg s bbs' s' lbl bb'.
    sue_expand_blocks_supply dfg s bbs = (bbs',s') /\
    lookup_block lbl bbs' = SOME bb' ==>
    ?bb si sj. lookup_block lbl bbs = SOME bb /\
               sue_expand_block_supply dfg si bb = (bb',sj) /\
                (ir_supply_inst_ok s ==> sue_supply_extends s si)
Proof
  Induct >> rpt gen_tac >> strip_tac
  >- gvs[sue_expand_blocks_supply_def, lookup_block_def, listTheory.FIND_thm] >>
  Cases_on `sue_expand_block_supply dfg s h` >>
  Cases_on `sue_expand_blocks_supply dfg r bbs` >>
  gvs[sue_expand_blocks_supply_def] >>
  drule sue_expand_block_supply_label >> strip_tac >>
  `ir_supply_inst_ok s ==> sue_supply_extends s r /\ ir_supply_inst_ok r` by
    (strip_tac >> drule_all sue_expand_block_supply_extends >>
     simp[sue_supply_extends_def] >> metis_tac[]) >>
  Cases_on `h.bb_label = lbl`
  >- (gvs[lookup_block_def, listTheory.FIND_thm] >>
      metis_tac[sue_supply_extends_refl]) >>
  gvs[lookup_block_def, listTheory.FIND_thm] >>
  first_x_assum drule_all >> strip_tac >>
  qexistsl_tac [`bb`, `si`, `sj`] >> simp[] >>
  strip_tac >> irule sue_supply_extends_trans >>
  qexists_tac `r` >> simp[]
QED

Theorem sue_operand_label_get_label:
  sue_operand_label = get_label
Proof
  simp[FUN_EQ_THM] >> Cases >>
  simp[sue_operand_label_def, get_label_def]
QED

Theorem sue_expand_inst_supply_successors:
  sue_expand_inst_supply dfg s inst = (out,s') ==>
  get_successors (LAST out) = get_successors inst
Proof
  strip_tac >>
  drule sue_expand_inst_supply_last >> strip_tac >>
  drule sue_expand_inst_supply_labels >>
  simp[sue_operand_label_get_label, get_successors_def]
QED


Theorem sue_segment_last_index:
  i < LENGTH segs /\ SUC i = LENGTH segs /\ EL i segs <> [] ==>
  LAST (FLAT segs) = LAST (EL i segs)
Proof
  strip_tac >>
  `0 < LENGTH (EL i segs)` by (Cases_on `EL i segs` >> gvs[]) >>
  `sue_segment_offset segs i + LENGTH (EL i segs) = LENGTH (FLAT segs)` by
    (drule sue_segment_offset_suc >> simp[]) >>
  `0 < LENGTH (FLAT segs)` by decide_tac >>
  `sue_segment_offset segs i + (LENGTH (EL i segs) - 1) =
   LENGTH (FLAT segs) - 1` by decide_tac >>
  `LENGTH (EL i segs) - 1 < LENGTH (EL i segs)` by decide_tac >>
  `EL (LENGTH (FLAT segs) - 1) (FLAT segs) =
   EL (LENGTH (EL i segs) - 1) (EL i segs)` by
    metis_tac[sue_segment_offset_el] >>
  `FLAT segs <> []` by (strip_tac >> gvs[]) >>
  simp[listTheory.LAST_EL, arithmeticTheory.PRE_SUB1]
QED

Theorem sue_expand_block_supply_successors:
  sue_expand_block_supply dfg s bb = (bb',s') /\
  bb.bb_instructions <> [] ==>
  get_successors (LAST bb'.bb_instructions) =
  get_successors (LAST bb.bb_instructions)
Proof
  strip_tac >> drule sue_expand_block_supply_segments >> strip_tac >>
  `LENGTH segs = LENGTH bb.bb_instructions` by
    metis_tac[sue_segments_supply_length] >>
  `0 < LENGTH bb.bb_instructions` by
    (Cases_on `bb.bb_instructions` >> gvs[]) >>
  drule sue_segments_supply_index >>
  disch_then (qspec_then `LENGTH bb.bb_instructions - 1` mp_tac) >>
  simp[] >> strip_tac >>
  `EVERY (\seg. seg <> []) segs` by
    metis_tac[sue_segments_supply_nonempty] >>
  `EL (LENGTH bb.bb_instructions - 1) segs <> []` by
    gvs[listTheory.EVERY_EL] >>
  `LAST (FLAT segs) = LAST (EL (LENGTH bb.bb_instructions - 1) segs)` by
    (irule sue_segment_last_index >> simp[]) >>
  drule sue_expand_inst_supply_successors >>
  gvs[listTheory.LAST_EL, arithmeticTheory.PRE_SUB1]
QED

(* The execution invariant at a source instruction boundary.  PHIs have
   already executed; idx is independent of the state's control index so
   this same interface applies to partial exec_block calls. *)
Definition sue_boundary_defined_def:
  sue_boundary_defined f bb idx st <=>
    strict_dom_vars_defined f st /\
    (!j v. j < idx /\ MEM v (EL j bb.bb_instructions).inst_outputs ==>
           v IN FDOM st.vs_vars)
End

Theorem sue_boundary_operand_defined:
  wf_ssa f /\ wf_function f /\ fn_inst_wf f /\
  MEM bb f.fn_blocks /\ bb.bb_label = st.vs_current_bb /\
  idx < LENGTH bb.bb_instructions /\
  (EL idx bb.bb_instructions).inst_opcode <> PHI /\
  sue_boundary_defined f bb idx st /\
  MEM (Var v) (EL idx bb.bb_instructions).inst_operands ==>
  v IN FDOM st.vs_vars
Proof
  simp[sue_boundary_defined_def] >> metis_tac[operand_vars_in_fdom]
QED

Theorem sue_boundary_defined_phis:
  strict_dom_vars_defined f st /\
  eval_phis st bb.bb_instructions = OK st_phi ==>
  sue_boundary_defined f bb (phi_prefix_length bb.bb_instructions)
    (st_phi with vs_inst_idx := phi_prefix_length bb.bb_instructions)
Proof
  strip_tac >> simp[sue_boundary_defined_def] >> conj_tac
  >- (drule eval_phis_preserves_current_bb >> strip_tac >>
      drule eval_phis_vars_grow >> strip_tac >>
      gvs[strict_dom_vars_defined_def] >> metis_tac[pred_setTheory.SUBSET_DEF]) >>
  metis_tac[eval_phis_outputs_in_fdom_idx]
QED

Theorem sue_boundary_defined_step:
  sue_boundary_defined f bb idx st /\
  idx < LENGTH bb.bb_instructions /\
  inst = EL idx bb.bb_instructions /\ inst_wf inst /\
  inst.inst_opcode <> PHI /\ ~is_terminator inst.inst_opcode /\
  step_inst fuel ctx inst st = OK st' ==>
  sue_boundary_defined f bb (SUC idx)
    (st' with vs_inst_idx := SUC idx)
Proof
  strip_tac >>
  `FDOM st'.vs_vars = FDOM st.vs_vars UNION set inst.inst_outputs` by
    metis_tac[step_inst_fdom] >>
  `st'.vs_current_bb = st.vs_current_bb` by
    metis_tac[venomInstPropsTheory.step_preserves_control_flow] >>
  gvs[sue_boundary_defined_def, strict_dom_vars_defined_def] >>
  conj_tac
  >- metis_tac[pred_setTheory.IN_UNION] >>
  rpt strip_tac >> Cases_on `j = idx` >> gvs[] >>
  `j < idx` by decide_tac >> metis_tac[pred_setTheory.IN_UNION]
QED

Theorem sue_boundary_defined_exit:
  wf_function f /\ MEM bb f.fn_blocks /\ bb_well_formed bb /\
  EVERY inst_wf bb.bb_instructions /\
  bb.bb_label = st.vs_current_bb /\ idx < LENGTH bb.bb_instructions /\
  is_terminator (EL idx bb.bb_instructions).inst_opcode /\
  sue_boundary_defined f bb idx st /\
  fn_reachable f st.vs_current_bb /\
  fn_cfg_edge f st.vs_current_bb st'.vs_current_bb /\
  FDOM st.vs_vars SUBSET FDOM st'.vs_vars ==>
  strict_dom_vars_defined f st'
Proof
  strip_tac >>
  `idx = PRE (LENGTH bb.bb_instructions)` by
    metis_tac[bb_well_formed_def] >>
  fs[sue_boundary_defined_def] >>
  rw[strict_dom_vars_defined_def] >>
  Cases_on `d_bb.bb_label = bb.bb_label`
  >- (`d_bb = bb` by metis_tac[same_label_same_block] >> gvs[] >>
      `?j. j < LENGTH bb.bb_instructions /\
           EL j bb.bb_instructions = d_inst` by metis_tac[listTheory.MEM_EL] >>
      `inst_wf d_inst` by metis_tac[listTheory.EVERY_MEM] >>
      `~is_terminator d_inst.inst_opcode` by
        metis_tac[terminator_no_outputs, listTheory.MEM] >>
      `j < PRE (LENGTH bb.bb_instructions)` by
        (Cases_on `j = PRE (LENGTH bb.bb_instructions)` >> gvs[] >> decide_tac) >>
      `v IN FDOM st.vs_vars` by metis_tac[] >>
      metis_tac[pred_setTheory.SUBSET_DEF]) >>
  `fn_dominates f d_bb.bb_label st.vs_current_bb` by
    metis_tac[fn_dominates_predecessor] >>
  fs[strict_dom_vars_defined_def] >>
  `v IN FDOM st.vs_vars` by metis_tac[] >>
  metis_tac[pred_setTheory.SUBSET_DEF]
QED

Theorem sue_phi_prefix_boundary_nonphi:
  !insts. phi_prefix_length insts < LENGTH insts ==>
    (EL (phi_prefix_length insts) insts).inst_opcode <> PHI
Proof
  Induct >- simp[phi_prefix_length_def] >>
  gen_tac >> Cases_on `h.inst_opcode = PHI` >>
  simp[phi_prefix_length_def]
QED

Theorem sue_phi_suffix_nonphi:
  bb_well_formed bb /\ phi_prefix_length bb.bb_instructions <= idx /\
  idx < LENGTH bb.bb_instructions ==>
  (EL idx bb.bb_instructions).inst_opcode <> PHI
Proof
  strip_tac >>
  `phi_prefix_length bb.bb_instructions < LENGTH bb.bb_instructions` by
    decide_tac >>
  drule sue_phi_prefix_boundary_nonphi >> strip_tac >>
  spose_not_then assume_tac >>
  drule_all phi_before_non_phi >> decide_tac
QED

Theorem sue_terminator_cfg_edge:
  MEM bb f.fn_blocks /\ bb.bb_label = st.vs_current_bb /\
  bb_well_formed bb /\ EVERY inst_wf bb.bb_instructions /\
  idx < LENGTH bb.bb_instructions /\ inst = EL idx bb.bb_instructions /\
  is_terminator inst.inst_opcode /\
  step_inst fuel ctx inst st = OK st' /\ ~st'.vs_halted ==>
  fn_cfg_edge f st.vs_current_bb st'.vs_current_bb
Proof
  strip_tac >>
  `inst.inst_opcode <> INVOKE` by (strip_tac >> gvs[is_terminator_def]) >>
  `step_inst_base inst st = OK st'` by
    gvs[Once step_inst_def] >>
  `inst_wf inst` by metis_tac[listTheory.EVERY_EL] >>
  `MEM st'.vs_current_bb (get_successors inst)` by
    metis_tac[step_inst_base_term_succs] >>
  `idx = PRE (LENGTH bb.bb_instructions)` by
    metis_tac[bb_well_formed_def] >>
  `LAST bb.bb_instructions = inst` by
    (gvs[bb_well_formed_def] >> simp[listTheory.LAST_EL]) >>
  simp[fn_cfg_edge_def] >> qexists_tac `bb` >>
  Cases_on `bb.bb_instructions` >>
  gvs[venomInstTheory.bb_succs_def, listTheory.MEM_nub]
QED

Theorem sue_terminator_domain_mono:
  step_inst fuel ctx inst st = OK st' /\ is_terminator inst.inst_opcode ==>
  FDOM st.vs_vars SUBSET FDOM st'.vs_vars
Proof
  strip_tac >> simp[pred_setTheory.SUBSET_DEF] >>
  metis_tac[lookup_var_fdom, step_terminator_preserves_vars]
QED

Theorem sue_state_rel_eval_operand:
  sue_state_rel protected st tt /\
  (!v. op = Var v ==> v IN protected) ==>
  eval_operand op tt = eval_operand op st
Proof
  Cases_on `op` >>
  simp[sue_state_rel_def, eval_operand_def, lookup_var_def] >>
  rpt strip_tac >>
  `st.vs_labels = tt.vs_labels` by
    (irule execution_frame_projection >> simp[execution_frame_def]) >> simp[]
QED

Theorem sue_assign_step:
  inst.inst_opcode = ASSIGN /\ inst.inst_operands = [op] /\
  inst.inst_outputs = [v] /\ eval_operand op st = SOME w ==>
  step_inst fuel ctx inst st = OK (st with vs_vars := st.vs_vars |+ (v,w))
Proof
  simp[Once step_inst_def] >>
  simp[Once step_inst_base_def, update_var_def]
QED

Theorem sue_assign_prefix_success:
  !assigns protected st tt fuel ctx.
    sue_state_rel protected st tt /\
    EVERY (\a. ?op dst.
      a.inst_opcode = ASSIGN /\ a.inst_operands = [op] /\
      a.inst_outputs = [dst] /\ ~(dst IN protected) /\
      (!v. op = Var v ==> v IN protected) /\
      IS_SOME (eval_operand op st)) assigns ==>
    ?tt'. run_insts fuel ctx assigns tt = OK tt' /\
          sue_state_rel protected st tt' /\ tt'.vs_inst_idx = tt.vs_inst_idx
Proof
  Induct >> rpt gen_tac
  >- simp[analysisSimDefsTheory.run_insts_def] >>
  strip_tac >> fs[listTheory.EVERY_DEF] >>
  `eval_operand op tt = eval_operand op st` by
    metis_tac[sue_state_rel_eval_operand] >>
  Cases_on `eval_operand op st` >> gvs[] >>
  `step_inst fuel ctx h tt = OK (tt with vs_vars := tt.vs_vars |+ (dst,x))` by
    metis_tac[sue_assign_step] >>
  `sue_state_rel protected st (tt with vs_vars := tt.vs_vars |+ (dst,x))` by
    metis_tac[sue_state_rel_fresh_write] >>
  first_x_assum drule >> disch_then drule >>
  disch_then (qspecl_then [`fuel`, `ctx`] strip_assume_tac) >>
  qexists_tac `tt'` >> simp[analysisSimDefsTheory.run_insts_def] >>
  metis_tac[]
QED

Theorem sue_alloc_assign_supply_shape:
  sue_alloc_assign_supply s op = (a,newop,s') ==>
  a.inst_opcode = ASSIGN /\ a.inst_operands = [op]
Proof
  simp[sue_alloc_assign_supply_def, AllCaseEqs()] >> rpt strip_tac >> gvs[]
QED

Theorem sue_expand_ops_supply_copy_sources:
  !ops dfg inst s k assigns new_ops s'.
    ops = DROP k inst.inst_operands /\
    sue_expand_ops_supply dfg inst s ops k = (assigns,new_ops,s') ==>
    EVERY (\a. ?op. MEM op ops /\ (!l. op <> Label l) /\
                       a.inst_opcode = ASSIGN /\ a.inst_operands = [op]) assigns
Proof
  rpt strip_tac >> drule_all sue_expand_ops_supply_copies >>
  simp[listTheory.EVERY_MEM] >> strip_tac >> rpt strip_tac >>
  first_x_assum drule >> strip_tac >> gvs[]
QED

Theorem sue_expand_ops_supply_copies_ready:
  ir_supply_inst_ok s /\ ops = DROP k inst.inst_operands /\
  sue_expand_ops_supply dfg inst s ops k = (assigns,new_ops,s') /\
  protected SUBSET set s.irs_used_vars /\
  (!v. MEM (Var v) ops ==> v IN protected) /\
  (!a v. MEM a assigns /\ a.inst_operands = [Var v] ==>
         v IN FDOM st.vs_vars) ==>
  EVERY (\a. ?op dst.
    a.inst_opcode = ASSIGN /\ a.inst_operands = [op] /\
    a.inst_outputs = [dst] /\ ~(dst IN protected) /\
    (!v. op = Var v ==> v IN protected) /\
    IS_SOME (eval_operand op st)) assigns
Proof
  strip_tac >>
  drule_all sue_expand_ops_supply_prefix >> strip_tac >>
  drule sue_expand_ops_supply_copy_sources >> strip_tac >>
  fs[listTheory.EVERY_MEM] >> rpt strip_tac >>
  rename1 `MEM a assigns` >>
  `?op. MEM op ops /\ (!l. op <> Label l) /\
        a.inst_opcode = ASSIGN /\ a.inst_operands = [op]` by metis_tac[] >>
  `LENGTH a.inst_outputs = 1` by metis_tac[] >>
  `?dst. a.inst_outputs = [dst]` by
    (Cases_on `a.inst_outputs` >> gvs[] >>
     rename1 `LENGTH tail = 0` >> Cases_on `tail` >> gvs[]) >>
  `~(dst IN protected)` by
    (fs[pred_setTheory.SUBSET_DEF, listTheory.MEM_FLAT, listTheory.MEM_MAP] >>
     metis_tac[listTheory.MEM]) >>
  qexistsl_tac [`op`, `dst`] >> simp[] >> conj_tac
  >- metis_tac[] >>
  Cases_on `op` >> gvs[eval_operand_def, lookup_var_def] >>
  rename1 `a.inst_operands = [Var v]` >>
  `v IN FDOM st.vs_vars` by metis_tac[] >>
  simp[finite_mapTheory.FLOOKUP_DEF]
QED

Theorem sue_expand_ops_supply_prefix_success:
  ir_supply_inst_ok s /\ ops = DROP k inst.inst_operands /\
  sue_expand_ops_supply dfg inst s ops k = (assigns,new_ops,s') /\
  protected SUBSET set s.irs_used_vars /\
  (!v. MEM (Var v) ops ==> v IN protected) /\
  (!a v. MEM a assigns /\ a.inst_operands = [Var v] ==>
         v IN FDOM st.vs_vars) /\ sue_state_rel protected st tt ==>
  ?tt'. run_insts fuel ctx (TAKE n assigns) tt = OK tt' /\
        sue_state_rel protected st tt' /\ tt'.vs_inst_idx = tt.vs_inst_idx
Proof
  strip_tac >> irule sue_assign_prefix_success >> simp[] >>
  irule rich_listTheory.EVERY_TAKE >>
  irule sue_expand_ops_supply_copies_ready >> metis_tac[]
QED

Theorem sue_run_insts_preserves_lookup:
  !insts fuel ctx st tt v.
    EVERY (\a. ~MEM v a.inst_outputs /\ ~is_terminator a.inst_opcode) insts /\
    run_insts fuel ctx insts st = OK tt ==>
    lookup_var v tt = lookup_var v st
Proof
  Induct >> rpt gen_tac
  >- simp[analysisSimDefsTheory.run_insts_def] >>
  strip_tac >> fs[listTheory.EVERY_DEF, analysisSimDefsTheory.run_insts_def] >>
  Cases_on `step_inst fuel ctx h st` >> gvs[] >>
  metis_tac[venomInstPropsTheory.step_preserves_non_output_vars]
QED

Theorem sue_assign_prefix_rel:
  !assigns fuel ctx st tt uu protected.
    EVERY (\a. a.inst_opcode = ASSIGN /\
               EVERY (\v. ~(v IN protected)) a.inst_outputs) assigns /\
    sue_state_rel protected st tt /\
    run_insts fuel ctx assigns tt = OK uu ==>
    sue_state_rel protected st uu
Proof
  Induct >> rpt gen_tac
  >- (simp[analysisSimDefsTheory.run_insts_def] >> metis_tac[]) >>
  strip_tac >> fs[listTheory.EVERY_DEF, analysisSimDefsTheory.run_insts_def] >>
  Cases_on `step_inst fuel ctx h tt` >> gvs[] >>
  gvs[Once step_inst_def, Once step_inst_base_def, AllCaseEqs(), update_var_def] >>
  metis_tac[sue_state_rel_fresh_write]
QED

Theorem sue_expand_ops_supply_outputs[local]:
  ir_supply_inst_ok s /\
  sue_expand_ops_supply dfg inst s ops k = (assigns,new_ops,s') /\
  MEM a assigns ==>
  a.inst_opcode = ASSIGN /\
  (!v. MEM v s.irs_used_vars ==> ~MEM v a.inst_outputs)
Proof
  strip_tac >> drule_all sue_expand_ops_supply_prefix >> strip_tac >>
  fs[listTheory.EVERY_MEM, listTheory.MEM_FLAT, listTheory.MEM_MAP] >>
  metis_tac[]
QED

Theorem sue_assign_step_result:
  a.inst_opcode = ASSIGN /\ a.inst_operands = [op] /\ a.inst_outputs = [v] ==>
  step_inst fuel ctx a t =
    case eval_operand op t of
      NONE => Error "undefined operand"
    | SOME w => OK (t with vs_vars := t.vs_vars |+ (v,w))
Proof
  strip_tac >> simp[Once step_inst_def] >>
  simp[Once step_inst_base_def, update_var_def] >>
  Cases_on `eval_operand op t` >> simp[]
QED

Theorem sue_expand_ops_supply_eval:
  !ops dfg inst s k assigns new_ops s' protected st tt uu fuel ctx.
    ir_supply_inst_ok s /\
    sue_expand_ops_supply dfg inst s ops k = (assigns,new_ops,s') /\
    protected SUBSET set s.irs_used_vars /\
    (!v. MEM (Var v) ops ==> v IN protected) /\
    sue_state_rel protected st tt /\
    run_insts fuel ctx assigns tt = OK uu ==>
    LIST_REL (\op newop. eval_operand newop uu = eval_operand op st) ops new_ops
Proof
  Induct >- simp[sue_expand_ops_supply_def] >>
  rpt gen_tac >> strip_tac >>
  `!v. MEM (Var v) ops ==> v IN protected` by metis_tac[listTheory.MEM] >>
  `!v. h = Var v ==> v IN protected` by metis_tac[listTheory.MEM] >>
  Cases_on `sue_needs_assign dfg inst k`
  >- suspend "eval_copy" >>
  Cases_on `sue_expand_ops_supply dfg inst s ops (k + 1)` >> PairCases_on `r` >>
  gvs[Once sue_expand_ops_supply_def] >> conj_tac
  >- suspend "eval_keep" >>
  `!v. MEM (Var v) ops ==> v IN protected` by metis_tac[] >>
  first_x_assum drule_all >> simp[]
QED

Resume sue_expand_ops_supply_eval[eval_keep]:
  `EVERY (\a. a.inst_opcode = ASSIGN /\
                EVERY (\v. v NOTIN protected) a.inst_outputs) assigns` by
    (simp[listTheory.EVERY_MEM] >> rpt strip_tac >>
     drule_all sue_expand_ops_supply_outputs >>
     fs[pred_setTheory.SUBSET_DEF] >> metis_tac[]) >>
  drule_all sue_assign_prefix_rel >> strip_tac >>
  irule sue_state_rel_eval_operand >> metis_tac[]
QED

Resume sue_expand_ops_supply_eval[eval_copy]:
  Cases_on `sue_alloc_assign_supply s h` >> PairCases_on `r` >>
  rename1 `sue_alloc_assign_supply s h = (a,newop,s1)` >>
  Cases_on `sue_expand_ops_supply dfg inst s1 ops (k + 1)` >> PairCases_on `r` >>
  rename1 `sue_expand_ops_supply dfg inst s1 ops (k + 1) = (tail_as,tail_ops,s2)` >>
  gvs[Once sue_expand_ops_supply_def] >>
  drule_all sue_alloc_assign_supply_contract >> strip_tac >>
  drule sue_alloc_assign_supply_shape >> strip_tac >>
  `eval_operand h tt = eval_operand h st` by
    (irule sue_state_rel_eval_operand >> metis_tac[]) >>
  drule_all sue_assign_step_result >> strip_tac >>
  Cases_on `eval_operand h st` >> gvs[run_insts_def] >>
  rename1 `a.inst_outputs = [dst]` >>
  `dst NOTIN protected /\ protected SUBSET set s1.irs_used_vars` by
    (fs[pred_setTheory.SUBSET_DEF] >> metis_tac[]) >>
  conj_tac
  >- (`EVERY (\a. ~MEM dst a.inst_outputs /\ ~is_terminator a.inst_opcode) tail_as` by
        (simp[listTheory.EVERY_MEM] >> rpt strip_tac >>
         drule_all sue_expand_ops_supply_outputs >> strip_tac >>
         gvs[is_terminator_def] >> metis_tac[]) >>
      drule_all sue_run_insts_preserves_lookup >>
      simp[eval_operand_def, lookup_var_def, finite_mapTheory.FLOOKUP_UPDATE]) >>
  `sue_state_rel protected st (tt with vs_vars := tt.vs_vars |+ (dst,x))` by
    (irule sue_state_rel_fresh_write >> simp[]) >>
  `!v. MEM (Var v) ops ==> v IN protected` by metis_tac[] >>
  first_x_assum drule_all >> simp[]
QED

Finalise sue_expand_ops_supply_eval
Theorem sue_expand_ops_supply_sim:
  ir_supply_inst_ok s /\ ops = DROP k inst.inst_operands /\
  sue_expand_ops_supply dfg inst s ops k = (assigns,new_ops,s') /\
  protected SUBSET set s.irs_used_vars /\
  (!v. MEM (Var v) ops ==> v IN protected) /\
  (!a v. MEM a assigns /\ a.inst_operands = [Var v] ==>
         v IN FDOM st.vs_vars) /\ sue_state_rel protected st tt ==>
  ?uu. run_insts fuel ctx assigns tt = OK uu /\
       sue_state_rel protected st uu /\ uu.vs_inst_idx = tt.vs_inst_idx /\
       LIST_REL (\op newop. eval_operand newop uu = eval_operand op st) ops new_ops
Proof
  strip_tac >> drule_all sue_expand_ops_supply_prefix_success >>
  disch_then (qspecl_then [`LENGTH assigns`, `fuel`, `ctx`] strip_assume_tac) >>
  gvs[] >>
  drule_all sue_expand_ops_supply_eval >> simp[]
QED

Definition sue_term_rel_def:
  sue_term_rel protected st tt <=>
    execution_frame st = execution_frame tt /\
    (!v. v IN protected ==> FLOOKUP st.vs_vars v = FLOOKUP tt.vs_vars v)
End

Definition sue_result_rel_def:
  sue_result_rel protected r r' <=>
    lift_result (sue_state_rel protected) (sue_term_rel protected)
                (sue_term_rel protected) r r'
End

Theorem sue_term_rel_execution_equiv:
  sue_term_rel protected st tt <=> execution_equiv (COMPL protected) st tt
Proof
  simp[sue_term_rel_def, execution_equiv_def, lookup_var_def] >> metis_tac[]
QED

Theorem sue_state_rel_idx[simp]:
  sue_state_rel protected (st with vs_inst_idx := n) (tt with vs_inst_idx := m) <=>
  sue_state_rel protected st tt
Proof
  simp[sue_state_rel_def]
QED

Theorem sue_term_rel_idx[simp]:
  sue_term_rel protected (st with vs_inst_idx := n) (tt with vs_inst_idx := m) <=>
  sue_term_rel protected st tt
Proof
  simp[sue_term_rel_def]
QED

Theorem sue_state_rel_state_equiv:
  sue_state_rel protected st tt <=>
  state_equiv (COMPL protected) (st with vs_inst_idx := 0) (tt with vs_inst_idx := 0)
Proof
  simp[state_equiv_def, execution_equiv_def, sue_state_rel_def, lookup_var_def] >>
  metis_tac[]
QED

Theorem sue_result_rel_idx[simp]:
  sue_result_rel protected
    (exec_result_map (\u. u with vs_inst_idx := n) r)
    (exec_result_map (\u. u with vs_inst_idx := m) r') <=>
  sue_result_rel protected r r'
Proof
  Cases_on `r` >> Cases_on `r'` >>
  simp[sue_result_rel_def, lift_result_def, exec_result_map_def]
QED

Theorem sue_setup_callee_idx[local]:
  setup_callee fn args (s with vs_inst_idx := n) = setup_callee fn args s
Proof
  simp[setup_callee_def]
QED

Theorem sue_fold_updates_idx[local]:
  !xs s. FOLDL (\st (v,w). update_var v w st)
    (s with vs_inst_idx := n) xs =
    (FOLDL (\st (v,w). update_var v w st) s xs) with vs_inst_idx := n
Proof
  Induct >> simp[] >> Cases_on `h` >> gen_tac >>
  `update_var q r (s with vs_inst_idx := n) =
   (update_var q r s) with vs_inst_idx := n` by simp[update_var_def] >>
  simp[]
QED

Theorem sue_bind_outputs_idx[local]:
  bind_outputs outs vals (s with vs_inst_idx := n) =
  OPTION_MAP (\st. st with vs_inst_idx := n) (bind_outputs outs vals s)
Proof
  Cases_on `LENGTH outs = LENGTH vals` >>
  simp[bind_outputs_def, sue_fold_updates_idx]
QED

Theorem sue_merge_callee_idx[local]:
  merge_callee_state (s with vs_inst_idx := n) t =
  (merge_callee_state s t) with vs_inst_idx := n
Proof
  simp[merge_callee_state_def]
QED

Theorem sue_adopt_return_idx[local]:
  adopt_return_fmp ret (s with vs_inst_idx := n) =
  (adopt_return_fmp ret s) with vs_inst_idx := n
Proof
  Cases_on `ret.iret_adopt_fmp` >> simp[adopt_return_fmp_def]
QED

Theorem sue_step_inst_idx_norm:
  !fuel ctx inst s n.
  exec_result_map (\u. u with vs_inst_idx := 0)
    (step_inst fuel ctx inst (s with vs_inst_idx := n)) =
  exec_result_map (\u. u with vs_inst_idx := 0)
    (step_inst fuel ctx inst s)
Proof
  rpt gen_tac >> Cases_on `inst.inst_opcode = INVOKE`
  >- (simp[Once step_inst_def] >>
      simp[Once step_inst_def, eval_ops_inst_idx, sue_setup_callee_idx,
           sue_merge_callee_idx, sue_adopt_return_idx, sue_bind_outputs_idx] >>
      Cases_on `decode_invoke inst` >> simp[] >>
      rename1 `SOME p` >> PairCases_on `p` >> simp[] >>
      Cases_on `lookup_function p0 ctx.ctx_functions` >> simp[] >>
      Cases_on `eval_operands p1 s` >> simp[] >>
      rename1 `setup_callee fn args s` >>
      Cases_on `setup_callee fn args s` >> simp[] >>
      rename1 `run_blocks fuel ctx fn callee` >>
      Cases_on `run_blocks fuel ctx fn callee` >> simp[exec_result_map_def] >>
      rename1 `bind_outputs inst.inst_outputs ret.iret_values st` >>
      Cases_on `bind_outputs inst.inst_outputs ret.iret_values st` >>
      simp[exec_result_map_def]) >>
  simp[step_inst_non_invoke] >>
  Cases_on `is_terminator inst.inst_opcode`
  >- metis_tac[terminator_step_inst_base_idx_norm0] >>
  simp[step_inst_inst_idx_indep] >>
  Cases_on `step_inst_base inst s` >> simp[exec_result_map_def]
QED

Theorem sue_lift_result_state_equiv[local]:
  lift_result (state_equiv (COMPL P)) (execution_equiv (COMPL P))
    (execution_equiv (COMPL P)) r r' ==>
  sue_result_rel P r r'
Proof
  Cases_on `r` >> Cases_on `r'` >>
  simp[lift_result_def, sue_result_rel_def, sue_term_rel_execution_equiv] >>
  simp[state_equiv_def, execution_equiv_def, sue_state_rel_def, lookup_var_def] >>
  metis_tac[]
QED

Theorem sue_step_inst_preserves:
  sue_state_rel P s t /\
  (!x. MEM (Var x) inst.inst_operands ==> x IN P) ==>
  sue_result_rel P (step_inst fuel ctx inst s) (step_inst fuel ctx inst t)
Proof
  rpt strip_tac >>
  `state_equiv (COMPL P) (s with vs_inst_idx := 0)
                         (t with vs_inst_idx := 0)` by
    simp[GSYM sue_state_rel_state_equiv] >>
  `!x. MEM (Var x) inst.inst_operands ==>
       lookup_var x (s with vs_inst_idx := 0) =
       lookup_var x (t with vs_inst_idx := 0)` by
    (gvs[sue_state_rel_def, lookup_var_def] >> metis_tac[]) >>
  `sue_result_rel P (step_inst fuel ctx inst (s with vs_inst_idx := 0))
                    (step_inst fuel ctx inst (t with vs_inst_idx := 0))` by
    (irule sue_lift_result_state_equiv >>
     irule step_inst_preserves_R_proof >>
     simp[state_equiv_execution_equiv_valid_state_rel_proof]) >>
  `sue_result_rel P
     (exec_result_map (\u. u with vs_inst_idx := 0)
       (step_inst fuel ctx inst (s with vs_inst_idx := 0)))
     (exec_result_map (\u. u with vs_inst_idx := 0)
       (step_inst fuel ctx inst (t with vs_inst_idx := 0)))` by simp[] >>
  qpat_x_assum `sue_result_rel _ (exec_result_map _ _) _` mp_tac >>
  pure_rewrite_tac[sue_step_inst_idx_norm] >> simp[]
QED

Theorem sue_step_inst_rewritten:
  sue_state_rel P s t /\
  (!x. MEM (Var x) inst.inst_operands ==> x IN P) /\
  inst_wf inst /\ ~is_alloca_op inst.inst_opcode /\
  inst.inst_opcode <> PARAM /\ inst.inst_opcode <> FMP_PARAM /\
  inst.inst_opcode <> RETPC_PARAM /\ inst.inst_opcode <> PHI /\
  LENGTH ops = LENGTH inst.inst_operands /\
  (inst.inst_opcode = INITIAL_FMP ==> ops = inst.inst_operands) /\
  (inst.inst_opcode = DRET ==>
    parse_dret_shape (inst with inst_operands := ops) = parse_dret_shape inst) /\
  (!i. i < LENGTH inst.inst_operands ==>
    eval_operand (EL i ops) t = eval_operand (EL i inst.inst_operands) t) /\
  (!i. i < LENGTH inst.inst_operands ==>
    !lbl. EL i inst.inst_operands = Label lbl ==> EL i ops = Label lbl) /\
  (inst.inst_opcode = LOG ==> HD ops = HD inst.inst_operands) ==>
  sue_result_rel P (step_inst fuel ctx inst s)
    (step_inst fuel ctx (inst with inst_operands := ops) t)
Proof
  strip_tac >>
  `(inst.inst_opcode = LOG \/ inst.inst_opcode = INITIAL_FMP) ==>
   HD ops = HD inst.inst_operands` by (strip_tac >> simp[]) >>
  `step_inst fuel ctx (inst with inst_operands := ops) t =
   step_inst fuel ctx inst t` by
    (irule passSharedSubstTheory.step_inst_operands_equiv >> simp[] >>
     first_assum ACCEPT_TAC) >>
  simp[] >> irule sue_step_inst_preserves >> simp[]
QED

Theorem sue_expand_ops_supply_structure:
  sue_expand_ops_supply dfg inst s inst.inst_operands 0 = (assigns,ops,s') ==>
  LENGTH ops = LENGTH inst.inst_operands /\
  (!i. i < LENGTH inst.inst_operands ==>
    !lbl. EL i inst.inst_operands = Label lbl ==> EL i ops = Label lbl) /\
  (inst.inst_opcode = LOG ==> HD ops = HD inst.inst_operands) /\
  (inst.inst_opcode = DRET ==>
    parse_dret_shape (inst with inst_operands := ops) = parse_dret_shape inst)
Proof
  strip_tac >>
  `MAP sue_operand_label ops = MAP sue_operand_label inst.inst_operands` by
    (irule sue_expand_ops_supply_operand_labels >> goal_assum (drule_at Any) >> simp[]) >>
  `LENGTH ops = LENGTH inst.inst_operands` by
    metis_tac[listTheory.LENGTH_MAP] >> simp[] >>
  conj_tac
  >- (rpt strip_tac >>
      `EL i (MAP sue_operand_label ops) =
       EL i (MAP sue_operand_label inst.inst_operands)` by simp[] >>
      gvs[listTheory.EL_MAP, sue_operand_label_def] >>
      Cases_on `EL i ops` >> gvs[sue_operand_label_def]) >>
  `inst.inst_opcode = LOG \/ inst.inst_opcode = DRET ==>
   HD ops = HD inst.inst_operands` by
    (disch_tac >> Cases_on `inst.inst_operands`
     >- gvs[sue_expand_ops_supply_def] >>
     `?rest. ops = h::rest` by metis_tac[sue_expand_ops_supply_structural_head] >>
     simp[]) >>
  simp[] >> strip_tac >>
  Cases_on `inst.inst_operands`
  >- gvs[sue_expand_ops_supply_def, dretShapeDefsTheory.parse_dret_shape_def] >>
  `?rest. ops = h::rest` by metis_tac[sue_expand_ops_supply_structural_head] >>
  gvs[dretShapeDefsTheory.parse_dret_shape_def]
QED

Theorem sue_expand_ops_supply_step_sim:
  ir_supply_inst_ok supply /\
  sue_expand_ops_supply dfg inst supply inst.inst_operands 0 = (assigns,ops,supply') /\
  P SUBSET set supply.irs_used_vars /\
  (!v. MEM (Var v) inst.inst_operands ==> v IN P) /\
  (!a v. MEM a assigns /\ a.inst_operands = [Var v] ==> v IN FDOM s.vs_vars) /\
  sue_state_rel P s t /\ inst_wf inst /\
  ~is_alloca_op inst.inst_opcode /\ ~sue_should_skip inst.inst_opcode ==>
  ?u. run_insts fuel ctx assigns t = OK u /\ sue_state_rel P s u /\
      u.vs_inst_idx = t.vs_inst_idx /\
      sue_result_rel P (step_inst fuel ctx inst s)
        (step_inst fuel ctx (inst with inst_operands := ops) u)
Proof
  strip_tac >>
  `inst.inst_operands = DROP 0 inst.inst_operands` by simp[] >>
  drule_all sue_expand_ops_supply_sim >>
  disch_then (qspecl_then [`fuel`, `ctx`] strip_assume_tac) >>
  qexists_tac `uu` >> simp[] >>
  drule sue_expand_ops_supply_structure >> strip_tac >>
  gvs[sue_should_skip_def, is_param_opcode_iff] >>
  irule sue_step_inst_rewritten >> simp[] >>
  rpt strip_tac >>
  `eval_operand (EL i ops) uu = eval_operand (EL i inst.inst_operands) s` by
    (fs[listTheory.LIST_REL_EL_EQN] >> metis_tac[]) >>
  `eval_operand (EL i inst.inst_operands) s =
   eval_operand (EL i inst.inst_operands) uu` by
    (sym_tac >> irule sue_state_rel_eval_operand >> qexists_tac `P` >> simp[] >>
     rpt strip_tac >> first_x_assum irule >>
     simp[listTheory.MEM_EL] >> qexists_tac `i` >> simp[]) >> simp[]
QED

Theorem sue_segments_supply_index_ready:
  sue_segments_supply dfg supply insts = (segs,supply') /\
  ir_supply_inst_ok supply /\ P SUBSET set supply.irs_used_vars /\ i < LENGTH insts ==>
  ?si sj. sue_expand_inst_supply dfg si (EL i insts) = (EL i segs,sj) /\
          ir_supply_inst_ok si /\ P SUBSET set si.irs_used_vars
Proof
  strip_tac >> drule_all sue_segments_supply_index >> strip_tac >>
  qexistsl [`si`, `sj`] >> simp[] >>
  gvs[sue_supply_extends_def] >>
  fs[pred_setTheory.SUBSET_DEF] >> metis_tac[listTheory.MEM_APPEND]
QED

(* Only edge insertions can extend another instruction's prefix. *)
Definition sue_edge_extension_def:
  sue_edge_extension i out0 seg <=>
    ?cs. seg = FRONT out0 ++ cs ++ [LAST out0] /\
         (cs <> [] ==> is_terminator i.inst_opcode) /\
         EVERY (\a. a.inst_opcode = ASSIGN /\
                   ?w v. a.inst_operands = [Var w] /\ a.inst_outputs = [v]) cs
End

Theorem sue_edge_extension_refl[local]:
  out <> [] ==> sue_edge_extension i out out
Proof
  strip_tac >> simp[sue_edge_extension_def] >> qexists_tac `[]` >>
  simp[listTheory.APPEND_FRONT_LAST]
QED

Theorem sue_edge_extension_append[local]:
  sue_edge_extension i out0 seg /\ is_terminator i.inst_opcode /\
  a.inst_opcode = ASSIGN /\ a.inst_operands = [Var w] /\ a.inst_outputs = [v] ==>
  sue_edge_extension i out0 (FRONT seg ++ [a; LAST seg])
Proof
  simp[sue_edge_extension_def] >> strip_tac >>
  qexists_tac `cs ++ [a]` >> simp[rich_listTheory.FRONT_APPEND_NOT_NIL,
    rich_listTheory.LAST_APPEND_NOT_NIL, listTheory.EVERY_APPEND] >> metis_tac[]
QED

Theorem sue_phi_edge_extension[local]:
  wf_function fn /\ MEM i (fn_insts fn) /\
  sue_edge_extension i out0 (sue_join_segment (FST (SND (SND st))) i) ==>
  sue_edge_extension i out0
    (sue_join_segment
      (FST (SND (SND (sue_expand_phi_edge_supply fn.fn_blocks ids live st edge)))) i)
Proof
  PairCases_on `st` >> PairCases_on `edge` >>
  simp[sue_expand_phi_edge_supply_def] >> strip_tac >>
  IF_CASES_TAC >> simp[] >>
  Cases_on `lookup_block edge1 fn.fn_blocks` >> simp[] >>
  drule_all sue_join_edge_pred_term >> strip_tac >>
  Cases_on `REVERSE x.bb_instructions` >> gvs[] >>
  `h = LAST x.bb_instructions` by metis_tac[listTheory.HD_REVERSE, listTheory.HD] >>
  gvs[] >>
  Cases_on `sue_alloc_assign_supply st3 (Var edge2)` >> PairCases_on `r` >>
  simp[sue_join_segment_update] >>
  Cases_on `i.inst_id = (LAST x.bb_instructions).inst_id` >> simp[] >>
  `i = LAST x.bb_instructions` by
    metis_tac[wf_function_def, venomInstIdsPropsTheory.fn_inst_ids_distinct_inj] >>
  gvs[] >>
  irule sue_edge_extension_append >>
  gvs[sue_join_segment_def, sue_alloc_assign_supply_def, AllCaseEqs()] >> metis_tac[]
QED

Theorem sue_phi_edges_extension[local]:
  wf_function fn /\ MEM i (fn_insts fn) /\
  sue_edge_extension i out0 (sue_join_segment (FST (SND (SND st))) i) ==>
  sue_edge_extension i out0
    (sue_join_segment
      (FST (SND (SND (FOLDL (sue_expand_phi_edge_supply fn.fn_blocks ids live) st edges)))) i)
Proof
  qid_spec_tac `st` >> Induct_on `edges` >> simp[] >> rpt strip_tac >>
  first_x_assum irule >> metis_tac[sue_phi_edge_extension]
QED

Theorem sue_other_join_inst_extension[local]:
  wf_function fn /\ MEM i (fn_insts fn) /\ j.inst_id <> i.inst_id /\
  sue_edge_extension i out0 (sue_join_segment (FST (SND st)) i) ==>
  sue_edge_extension i out0
    (sue_join_segment
      (FST (SND (sue_expand_join_inst_supply fn.fn_blocks ids live st j))) i)
Proof
  PairCases_on `st` >> simp[sue_expand_join_inst_supply_def] >> strip_tac >>
  Cases_on `j.inst_opcode = PHI`
  >- (Cases_on `FOLDL (sue_expand_phi_edge_supply fn.fn_blocks ids live)
                   (j,st0,st1,st2) (MAPi (\k e. (k,e)) (phi_pairs j.inst_operands))` >>
      PairCases_on `r` >> simp[sue_join_segment_update] >>
      mp_tac (Q.INST [`st` |-> `(j,st0,st1,st2)`,
                      `edges` |-> `MAPi (\k e. (k,e)) (phi_pairs j.inst_operands)`]
                 sue_phi_edges_extension) >> simp[]) >>
  Cases_on `sue_should_skip j.inst_opcode` >> simp[] >>
  Cases_on `sue_expand_inst_supply st0 st2 j` >> simp[sue_join_segment_update]
QED

Theorem sue_other_join_insts_extension[local]:
  wf_function fn /\ MEM i (fn_insts fn) /\ EVERY (\j. j.inst_id <> i.inst_id) is /\
  sue_edge_extension i out0 (sue_join_segment (FST (SND st)) i) ==>
  sue_edge_extension i out0
    (sue_join_segment
      (FST (SND (FOLDL (sue_expand_join_inst_supply fn.fn_blocks ids live) st is))) i)
Proof
  qid_spec_tac `st` >> Induct_on `is` >> simp[] >> rpt strip_tac >>
  first_x_assum irule >> simp[] >> metis_tac[sue_other_join_inst_extension]
QED

Theorem sue_other_join_blocks_extension[local]:
  wf_function fn /\ MEM i (fn_insts fn) /\
  EVERY (\j. j.inst_id <> i.inst_id) (fn_insts_blocks bbs) /\
  sue_edge_extension i out0 (sue_join_segment (FST (SND st)) i) ==>
  sue_edge_extension i out0
    (sue_join_segment (FST (SND (FOLDL (sue_join_block_step fn) st bbs))) i)
Proof
  qid_spec_tac `st` >> Induct_on `bbs` >> simp[] >>
  simp[fn_insts_blocks_def, listTheory.EVERY_APPEND] >> rpt strip_tac >>
  first_x_assum irule >> simp[] >>
  simp[sue_join_block_step_def] >> irule sue_other_join_insts_extension >> simp[]
QED

Theorem sue_join_prefix_extends[local]:
  ir_supply_inst_ok s ==>
  sue_supply_extends s (SND (SND (sue_join_prefix fn s before bb done)))
Proof
  strip_tac >> simp[sue_join_prefix_def] >>
  `!st j ids live. sue_supply_extends s (SND (SND st)) ==>
      sue_supply_extends s
        (SND (SND (sue_expand_join_inst_supply fn.fn_blocks ids live st j)))` by
    suspend "join_step_extends" >>
  `!is st ids live. sue_supply_extends s (SND (SND st)) ==>
      sue_supply_extends s
        (SND (SND (FOLDL (sue_expand_join_inst_supply fn.fn_blocks ids live) st is)))` by
    (Induct >> simp[]) >>
  `!bbs st. sue_supply_extends s (SND (SND st)) ==>
     sue_supply_extends s (SND (SND (FOLDL (sue_join_block_step fn) st bbs)))` by
    (Induct >> simp[] >> rpt strip_tac >> first_x_assum irule >>
     simp[sue_join_block_step_def]) >>
  first_x_assum irule >> simp[sue_supply_extends_refl]
QED

Resume sue_join_prefix_extends[join_step_extends]:
  rpt gen_tac >> PairCases_on `st` >> simp[] >> strip_tac >>
  simp[sue_expand_join_inst_supply_def] >> Cases_on `j.inst_opcode = PHI` >> simp[]
  >- suspend "join_phi_extends" >>
  Cases_on `sue_should_skip j.inst_opcode` >> simp[] >>
  Cases_on `sue_expand_inst_supply st0 st2 j` >> simp[] >>
  `ir_supply_inst_ok st2` by fs[sue_supply_extends_def] >>
  metis_tac[sue_supply_extends_trans, sue_expand_inst_supply_extends]
QED

Resume sue_join_prefix_extends[join_phi_extends]:
  `!edges phi dfg edits t. sue_supply_extends s t ==>
     sue_supply_extends s
       (SND (SND (SND
         (FOLDL (sue_expand_phi_edge_supply fn.fn_blocks ids live) (phi,dfg,edits,t) edges))))` by
    (Induct >> simp[] >> rpt gen_tac >> strip_tac >> PairCases_on `h` >>
     simp[sue_expand_phi_edge_supply_def] >> IF_CASES_TAC >> simp[] >>
     Cases_on `lookup_block h1 fn.fn_blocks` >> simp[] >>
     Cases_on `REVERSE x.bb_instructions` >> simp[] >>
     Cases_on `sue_alloc_assign_supply t (Var h2)` >> PairCases_on `r` >> simp[] >>
     `ir_supply_inst_ok t` by fs[sue_supply_extends_def] >>
     metis_tac[sue_supply_extends_trans, sue_alloc_assign_supply_extends]) >>
  first_x_assum (qspecl_then [`MAPi (\k e. (k,e)) (phi_pairs j.inst_operands)`,
                            `j`, `st0`, `st1`, `st2`] mp_tac) >>
  Cases_on `FOLDL (sue_expand_phi_edge_supply fn.fn_blocks ids live) (j,st0,st1,st2)
               (MAPi (\k e. (k,e)) (phi_pairs j.inst_operands))` >>
  PairCases_on `r` >> simp[]
QED

Finalise sue_join_prefix_extends[local]

Theorem sue_join_segment_at_prefix[local]:
  wf_function fn /\ fn.fn_blocks = before ++ bb::after /\
  bb.bb_instructions = done ++ i::todo /\
  sue_join_prefix fn s before bb done = (g,m,t) /\
  sue_join_fold fn s = (g',m',t') /\ i.inst_opcode <> PHI /\
  sue_expand_inst_supply g t i = (out,t1) ==>
  ?cs1 cs2. sue_join_segment m' i = cs1 ++ FRONT out ++ cs2 ++ [LAST out] /\
    (cs1 ++ cs2 <> [] ==> is_terminator i.inst_opcode) /\
    EVERY (\a. a.inst_opcode = ASSIGN /\
              ?w v. a.inst_operands = [Var w] /\ a.inst_outputs = [v]) (cs1 ++ cs2)
Proof
  strip_tac >>
  `fn_insts fn = fn_insts_blocks before ++ done ++ [i] ++ todo ++ fn_insts_blocks after` by
    simp[fn_insts_def, venomFnInstsProofsTheory.fn_insts_blocks_flat, listTheory.MAP_APPEND,
         listTheory.FLAT_APPEND, listTheory.APPEND_ASSOC] >>
  `MEM i (fn_insts fn)` by simp[] >>
  `EVERY (\j. j.inst_id <> i.inst_id) (fn_insts_blocks before) /\
   EVERY (\j. j.inst_id <> i.inst_id) done /\ EVERY (\j. j.inst_id <> i.inst_id) todo /\
   EVERY (\j. j.inst_id <> i.inst_id) (fn_insts_blocks after)` by
    (`ALL_DISTINCT (MAP (\j. j.inst_id) (fn_insts fn))` by
       metis_tac[wf_function_def, venomInstIdsPropsTheory.fn_inst_ids_distinct_all_distinct] >>
     qpat_x_assum `ALL_DISTINCT (MAP _ (fn_insts fn))` mp_tac >>
     simp[listTheory.MAP_APPEND, listTheory.ALL_DISTINCT_APPEND, listTheory.MEM_MAP,
          listTheory.EVERY_MEM] >> metis_tac[]) >>
  qabbrev_tac `jadvance = sue_expand_join_inst_supply fn.fn_blocks (block_ir_inst_ids bb)
      (live_vars_at (liveness_analyze fn) bb.bb_label (phi_prefix_length bb.bb_instructions))` >>
  qabbrev_tac `bstart = FOLDL (sue_join_block_step fn) (dfg_build_function fn,FEMPTY,s) before` >>
  `sue_edge_extension i [i] (sue_join_segment (FST (SND bstart)) i)` by
    (simp[Abbr `bstart`] >> irule sue_other_join_blocks_extension >>
     simp[sue_join_segment_def, sue_edge_extension_refl]) >>
  `FOLDL jadvance bstart done = (g,m,t)` by fs[sue_join_prefix_def, Abbr `jadvance`, Abbr `bstart`] >>
  `!is st out0. EVERY (\j. j.inst_id <> i.inst_id) is /\
     sue_edge_extension i out0 (sue_join_segment (FST (SND st)) i) ==>
     sue_edge_extension i out0 (sue_join_segment (FST (SND (FOLDL jadvance st is))) i)` by
    simp[Abbr `jadvance`, sue_other_join_insts_extension] >>
  `sue_edge_extension i [i] (sue_join_segment m i)` by
    (qpat_x_assum `!is st out0. _` (qspecl_then [`done`, `bstart`, `[i]`] mp_tac) >> simp[]) >>
  suspend "join_segment_suffix"
QED

Resume sue_join_segment_at_prefix[join_segment_suffix]:
  `sue_join_block_step fn bstart bb = FOLDL jadvance bstart bb.bb_instructions` by
    simp[sue_join_block_step_def, Abbr `jadvance`] >>
  `FOLDL (sue_join_block_step fn) (sue_join_block_step fn bstart bb) after =
     (g',m',t')` by
    (qpat_x_assum `sue_join_fold fn s = _` mp_tac >>
     qpat_assum `Abbrev (bstart = _)` (fn th =>
       simp[sue_join_fold_def, rich_listTheory.FOLDL_APPEND, GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)])) >>
  `FOLDL (sue_join_block_step fn) (FOLDL jadvance (jadvance (g,m,t) i) todo) after =
     (g',m',t')` by
    (qpat_x_assum `FOLDL _ (sue_join_block_step _ _ _) _ = _` mp_tac >>
     simp[rich_listTheory.FOLDL_APPEND]) >>
  `out <> []` by metis_tac[sue_expand_inst_supply_nonempty] >>
  qabbrev_tac `jnext = jadvance (g,m,t) i` >>
  qabbrev_tac `bend = FOLDL jadvance jnext todo` >>
  `sue_join_segment (FST (SND jnext)) i = FRONT (sue_join_segment m i) ++ out` by
    (simp[Abbr `jnext`, Abbr `jadvance`, sue_expand_join_inst_supply_def] >>
     Cases_on `sue_should_skip i.inst_opcode`
     >- (drule sue_expand_inst_supply_skip >> strip_tac >>
         `out = [i]` by gvs[] >>
         fs[sue_edge_extension_def, rich_listTheory.FRONT_APPEND_NOT_NIL]) >>
     simp[sue_join_segment_update, sue_join_segment_front_lookup]) >>
  `sue_edge_extension i (FRONT (sue_join_segment m i) ++ out)
      (sue_join_segment (FST (SND bend)) i)` by
    (qpat_x_assum `!is st out0. _`
       (qspecl_then [`todo`, `jnext`, `FRONT (sue_join_segment m i) ++ out`] mp_tac) >>
     simp[Abbr `bend`, sue_edge_extension_refl]) >>
  `sue_edge_extension i (FRONT (sue_join_segment m i) ++ out) (sue_join_segment m' i)` by
    (mp_tac (Q.INST [`st` |-> `bend`, `bbs` |-> `after`,
                     `out0` |-> `FRONT (sue_join_segment m i) ++ out`]
      sue_other_join_blocks_extension) >> simp[]) >>
  fs[sue_edge_extension_def] >>
  rename1 `sue_join_segment m i = cs1 ++ [i]` >>
  rename1 `sue_join_segment m' i = _ ++ cs2 ++ [_]` >>
  qexistsl [`cs1`, `cs2`] >>
  fs[rich_listTheory.FRONT_APPEND_NOT_NIL, rich_listTheory.LAST_APPEND_NOT_NIL,
     listTheory.EVERY_APPEND, listTheory.APPEND_ASSOC] >> metis_tac[]
QED

Finalise sue_join_segment_at_prefix[local]

Theorem sue_join_segment_relation[local]:
  wf_function fn /\ fn_inst_wf fn /\ ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  sue_expand_function_supply s fn = (fn',s') /\
  ~EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn) /\ sue_join_fold fn s = (g,m,s') /\
  MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions ==>
  sue_block_seg_rel (dfg_build_function fn) s fn' i (sue_join_segment m i)
Proof
  strip_tac >> `MEM i (fn_insts fn)` by metis_tac[venomFnInstsProofsTheory.MEM_fn_insts] >>
  Cases_on `i.inst_opcode = PHI`
  >- (drule_all sue_join_fold_phi_edge_copy >> strip_tac >>
      drule_all sue_join_phi_alignment_project >> simp[sue_block_seg_rel_def] >>
      strip_tac >> qexists_tac `ops` >> simp[]) >>
  qpat_assum `MEM bb fn.fn_blocks`
    (strip_assume_tac o REWRITE_RULE [Once listTheory.MEM_SPLIT]) >>
  qpat_assum `MEM i bb.bb_instructions`
    (strip_assume_tac o REWRITE_RULE [Once listTheory.MEM_SPLIT]) >>
  rename1 `fn.fn_blocks = before ++ bb::after` >>
  rename1 `bb.bb_instructions = done ++ i::todo` >>
  Cases_on `sue_join_prefix fn s before bb done` >> PairCases_on `r` >>
  rename1 `sue_join_prefix _ _ _ _ _ = (g0,m0,t)` >>
  `fn_inst_ids_distinct fn` by fs[wf_function_def] >>
  drule_all sue_join_prefix_expand_inst >> strip_tac >>
  Cases_on `sue_expand_inst_supply (dfg_build_function fn) t i` >>
  rename1 `sue_expand_inst_supply (dfg_build_function fn) t i = (out,t1)` >>
  `sue_expand_inst_supply g0 t i = (out,t1)` by simp[] >>
  drule_all sue_join_segment_at_prefix >> strip_tac >>
  `sue_supply_extends s t` by
    (mp_tac (Q.INST [`s` |-> `s`, `fn` |-> `fn`, `before` |-> `before`,
                     `bb` |-> `bb`, `done` |-> `done`] sue_join_prefix_extends) >> simp[]) >>
  simp[sue_block_seg_rel_def] >>
  qexistsl [`t`, `t1`, `out`, `cs1`, `cs2`] >> simp[] >>
  qpat_x_assum `EVERY _ (cs1 ++ cs2)` mp_tac >>
  simp[listTheory.EVERY_MEM] >> rpt strip_tac >>
  first_x_assum drule >> strip_tac >>
  `MEM a (FRONT (sue_join_segment m i))` by
    (simp[rich_listTheory.FRONT_APPEND_NOT_NIL] >> metis_tac[listTheory.MEM_APPEND]) >>
  `MEM v a.inst_outputs` by simp[] >>
  drule_all sue_join_fold_copy_fresh >> metis_tac[]
QED

Theorem sue_segments_supply_relation[local]:
  sue_supply_extends s si /\ EVERY (\i. i.inst_opcode <> PHI) insts /\
  sue_segments_supply dfg si insts = (segs,sj) ==>
  LIST_REL (sue_block_seg_rel dfg s fn') insts segs
Proof
  strip_tac >> drule sue_segments_supply_length >> strip_tac >>
  simp[listTheory.LIST_REL_EL_EQN] >> rpt strip_tac >>
  `ir_supply_inst_ok si` by fs[sue_supply_extends_def] >>
  drule_all sue_segments_supply_index >> strip_tac >>
  `sue_supply_extends s si'` by metis_tac[sue_supply_extends_trans] >>
  `(EL n insts).inst_opcode <> PHI` by fs[listTheory.EVERY_EL] >>
  simp[sue_block_seg_rel_def] >>
  qexistsl [`si'`, `sj'`, `EL n segs`, `[]`, `[]`] >> simp[] >>
  drule sue_expand_inst_supply_nonempty >> simp[listTheory.APPEND_FRONT_LAST]
QED

Theorem sue_expand_function_supply_lookup:
  wf_function fn /\ fn_inst_wf fn /\ ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  sue_expand_function_supply s fn = (fn',s') /\
  lookup_block lbl fn.fn_blocks = SOME bb ==>
  ?segs. lookup_block lbl fn'.fn_blocks = SOME (bb with bb_instructions := FLAT segs) /\
         LIST_REL (sue_block_seg_rel (dfg_build_function fn) s fn') bb.bb_instructions segs
Proof
  strip_tac >> `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  Cases_on `EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn)`
  >- (drule_all sue_expand_function_supply_lookup_no_phi >> strip_tac >>
      drule sue_expand_block_supply_segments >> strip_tac >>
      qexists_tac `segs` >> simp[] >> irule sue_segments_supply_relation >>
      reverse conj_tac >- (qexistsl [`si`, `sj`] >> simp[]) >>
      fs[listTheory.EVERY_MEM] >> metis_tac[venomFnInstsProofsTheory.MEM_fn_insts]) >>
  Cases_on `sue_join_fold fn s` >> PairCases_on `r` >>
  rename1 `sue_join_fold fn s = (g,m,t)` >>
  `t = s'` by (drule_all sue_expand_function_supply_join >> simp[]) >>
  pop_assum SUBST_ALL_TAC >>
  qexists_tac `MAP (sue_join_segment m) bb.bb_instructions` >>
  conj_tac
  >- (drule_all sue_expand_function_supply_join >> strip_tac >>
      gvs[passSimulationPropsTheory.lookup_block_map]) >>
  simp[listTheory.LIST_REL_EL_EQN, listTheory.EL_MAP] >>
  rpt strip_tac >> irule sue_join_segment_relation >>
  metis_tac[listTheory.MEM_EL]
QED

Theorem sue_function_lookup_ready:
  wf_function fn /\ fn_inst_wf fn /\
  sue_expand_function_supply supply fn = (fn',supply') /\
  ir_supply_inst_ok supply /\ ir_supply_covers_fn supply fn /\
  lookup_block lbl fn.fn_blocks = SOME bb ==>
  ?bb' segs. lookup_block lbl fn'.fn_blocks = SOME bb' /\
    LIST_REL (sue_block_seg_rel (dfg_build_function fn) supply fn') bb.bb_instructions segs /\
    bb' = bb with bb_instructions := FLAT segs
Proof
  strip_tac >> drule_all sue_expand_function_supply_lookup >> metis_tac[]
QED

Theorem sue_segment_offset_drop:
  !segs i. i < LENGTH segs ==>
  DROP (sue_segment_offset segs i) (FLAT segs) =
    EL i segs ++ FLAT (DROP (SUC i) segs)
Proof
  Induct >> Cases_on `i` >> simp[sue_segment_offset_cons,
    listTheory.DROP_APPEND, listTheory.DROP_LENGTH_TOO_LONG] >>
  rpt strip_tac >> first_x_assum irule >> simp[]
QED

Theorem sue_assign_step_idx[local]:
  a.inst_opcode = ASSIGN ==>
  step_inst fuel ctx a (t with vs_inst_idx := k) =
  exec_result_map (\u. u with vs_inst_idx := k) (step_inst fuel ctx a t)
Proof
  strip_tac >> simp[Once step_inst_def] >>
  simp[Once step_inst_def] >>
  irule step_inst_inst_idx_indep >> simp[is_terminator_def]
QED

Theorem sue_drop_cons_index[local]:
  !xs k. DROP k xs = h::tail ==>
    k < LENGTH xs /\ EL k xs = h /\ DROP (SUC k) xs = tail
Proof
  Induct >> Cases_on `k` >> simp[] >> metis_tac[]
QED

Theorem sue_exec_block_assign_prefix:
  !assigns k bb tail t u.
  EVERY (\a. a.inst_opcode = ASSIGN) assigns /\
  DROP k bb.bb_instructions = assigns ++ tail /\
  run_insts fuel ctx assigns t = OK u ==>
  exec_block fuel ctx bb (t with vs_inst_idx := k) =
  exec_block fuel ctx bb (u with vs_inst_idx := k + LENGTH assigns)
Proof
  Induct >> rpt gen_tac
  >- simp[run_insts_def] >>
  strip_tac >> fs[] >>
  `k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = h` by
    metis_tac[sue_drop_cons_index] >>
  `DROP (SUC k) bb.bb_instructions = assigns ++ tail` by
    metis_tac[sue_drop_cons_index] >>
  Cases_on `step_inst fuel ctx h t` >>
  gvs[run_insts_def] >>
  simp[Once exec_block_def, get_instruction_def, sue_assign_step_idx,
       is_terminator_def, exec_result_map_def] >>
  first_x_assum (qspec_then `SUC k` mp_tac) >>
  pure_rewrite_tac[arithmeticTheory.ADD_CLAUSES] >>
  disch_then irule >> simp[]
QED

Theorem sue_segments_phi_offset:
  !insts dfg supply segs supply'.
    ir_supply_inst_ok supply /\
    sue_segments_supply dfg supply insts = (segs,supply') ==>
    sue_segment_offset segs (phi_prefix_length insts) = phi_prefix_length insts
Proof
  Induct >> rpt gen_tac >> strip_tac
  >- gvs[sue_segments_supply_def, phi_prefix_length_def] >>
  Cases_on `sue_expand_inst_supply dfg supply h` >>
  Cases_on `sue_segments_supply dfg r insts` >>
  gvs[sue_segments_supply_def] >>
  Cases_on `h.inst_opcode = PHI`
  >- (`sue_should_skip h.inst_opcode` by simp[sue_should_skip_def] >>
      drule_all sue_expand_inst_supply_skip >> strip_tac >> gvs[] >>
      first_x_assum drule_all >> simp[phi_prefix_length_def]) >>
  simp[phi_prefix_length_def]
QED

Theorem sue_eval_phis_idx[local]:
  !insts s n.
    eval_phis (s with vs_inst_idx := n) insts =
    exec_result_map (\u. u with vs_inst_idx := n) (eval_phis s insts)
Proof
  Induct >> rpt gen_tac >> simp[eval_phis_def, exec_result_map_def] >>
  `!op. eval_operand op (s with vs_inst_idx := n) = eval_operand op s` by
    (Cases >> simp[eval_operand_def, lookup_var_def]) >>
  `eval_one_phi (s with vs_inst_idx := n) h = eval_one_phi s h` by
    simp[eval_one_phi_def] >>
  simp[] >> Cases_on `h.inst_opcode = PHI` >> simp[] >>
  Cases_on `eval_one_phi s h` >> simp[exec_result_map_def] >>
  PairCases_on `x` >> simp[] >>
  Cases_on `eval_phis s insts` >>
  simp[exec_result_map_def, update_var_def]
QED

Theorem sue_eval_phis_shape[local]:
  !insts s. (?u. eval_phis s insts = OK u) \/
    eval_phis s insts = Error "phi evaluation failed"
Proof
  Induct >> simp[eval_phis_def] >> rpt gen_tac >>
  Cases_on `h.inst_opcode = PHI` >> simp[] >>
  Cases_on `eval_one_phi s h` >> simp[] >> PairCases_on `x` >>
  first_x_assum (qspec_then `s` strip_assume_tac) >> simp[]
QED

Theorem sue_eval_phis_rel_normalized[local]:
  sue_state_rel P s t /\ s.vs_inst_idx = t.vs_inst_idx /\
  EVERY (\inst. inst.inst_opcode = PHI ==>
    !v. MEM (Var v) inst.inst_operands ==> v IN P) insts ==>
  sue_result_rel P (eval_phis s insts) (eval_phis t insts)
Proof
  strip_tac >>
  qspecl_then [`insts`,`s`] strip_assume_tac sue_eval_phis_shape
  >- (drule_all sue_eval_phis_entry >> strip_tac >>
      simp[sue_result_rel_def, lift_result_def]) >>
  qspecl_then [`insts`,`t`] strip_assume_tac sue_eval_phis_shape
  >- (`sue_state_rel P t s` by
        (gvs[sue_state_rel_def] >> metis_tac[]) >>
      `t.vs_inst_idx = s.vs_inst_idx` by simp[] >>
      drule_all sue_eval_phis_entry >> strip_tac >> gvs[]) >>
  simp[sue_result_rel_def, lift_result_def]
QED

Theorem sue_expanded_phi_entry:
  ir_supply_inst_ok supply /\
  sue_segments_supply dfg supply bb.bb_instructions = (segs,supply') /\
  EVERY (\inst. inst.inst_opcode = PHI ==>
    !v. MEM (Var v) inst.inst_operands ==> v IN P) bb.bb_instructions /\
  sue_state_rel P s t ==>
  sue_result_rel P (eval_phis s bb.bb_instructions) (eval_phis t (FLAT segs))
Proof
  strip_tac >> drule sue_segments_supply_flat >> strip_tac >>
  drule_all sue_expand_insts_supply_phis >>
  disch_then (qspec_then `t` strip_assume_tac) >> simp[] >>
  `sue_result_rel P
     (eval_phis (s with vs_inst_idx := 0) bb.bb_instructions)
     (eval_phis (t with vs_inst_idx := 0) bb.bb_instructions)` by
    (irule sue_eval_phis_rel_normalized >> simp[]) >>
  gvs[sue_eval_phis_idx]
QED

Theorem sue_expanded_phi_entry_ok:
  ir_supply_inst_ok supply /\
  sue_segments_supply dfg supply bb.bb_instructions = (segs,supply') /\
  EVERY (\inst. inst.inst_opcode = PHI ==>
    !v. MEM (Var v) inst.inst_operands ==> v IN P) bb.bb_instructions /\
  sue_state_rel P s t /\
  eval_phis s bb.bb_instructions = OK u /\
  eval_phis t (FLAT segs) = OK v ==>
  sue_state_rel P
    (u with vs_inst_idx := phi_prefix_length bb.bb_instructions)
    (v with vs_inst_idx := sue_segment_offset segs (phi_prefix_length bb.bb_instructions))
Proof
  strip_tac >> drule_all sue_expanded_phi_entry >>
  simp[sue_result_rel_def, lift_result_def]
QED

Theorem sue_exec_block_defined_exit:
  !i st u.
  wf_ssa fn /\ fn_inst_wf fn /\ wf_function fn /\
  MEM bb fn.fn_blocks /\ bb.bb_label = st.vs_current_bb /\
  fn_reachable fn st.vs_current_bb /\
  phi_prefix_length bb.bb_instructions <= i /\ i <= LENGTH bb.bb_instructions /\
  st.vs_inst_idx = i /\ sue_boundary_defined fn bb i st /\
  exec_block fuel ctx bb st = OK u /\ ~u.vs_halted ==>
  fn_reachable fn u.vs_current_bb /\ strict_dom_vars_defined fn u
Proof
  measureInduct_on `LENGTH bb.bb_instructions - i` >> rpt gen_tac >> strip_tac >>
  `bb_well_formed bb` by metis_tac[wf_function_def] >>
  `EVERY inst_wf bb.bb_instructions` by
    (fs[fn_inst_wf_def, listTheory.EVERY_MEM] >> metis_tac[]) >>
  qpat_x_assum `exec_block _ _ _ _ = _` mp_tac >>
  simp[Once exec_block_def, get_instruction_def] >>
  Cases_on `i < LENGTH bb.bb_instructions` >> simp[] >>
  Cases_on `step_inst fuel ctx (EL i bb.bb_instructions) st` >> simp[] >>
  rename1 `step_inst fuel ctx (EL i bb.bb_instructions) st = OK next` >>
  Cases_on `is_terminator (EL i bb.bb_instructions).inst_opcode` >> simp[]
  >- (Cases_on `next.vs_halted` >> simp[] >> strip_tac >> gvs[] >>
      `fn_cfg_edge fn st.vs_current_bb next.vs_current_bb` by
        metis_tac[sue_terminator_cfg_edge] >>
      conj_tac >- metis_tac[fn_reachable_step] >>
      irule sue_boundary_defined_exit >>
      metis_tac[sue_terminator_domain_mono]) >>
  strip_tac >>
  `sue_boundary_defined fn bb (SUC i) (next with vs_inst_idx := SUC i)` by
    (irule sue_boundary_defined_step >>
     metis_tac[sue_phi_suffix_nonphi, listTheory.EVERY_EL]) >>
  `next.vs_current_bb = st.vs_current_bb` by
    metis_tac[venomInstPropsTheory.step_preserves_control_flow] >>
  first_x_assum (qspec_then `SUC i` mp_tac) >> simp[] >>
  disch_then (qspecl_then [`next with vs_inst_idx := SUC i`, `u`] mp_tac) >>
  simp[]
QED

Theorem sue_result_step_indices[local]:
  sue_result_rel P (step_inst fuel ctx inst s)
    (step_inst fuel ctx inst' (t with vs_inst_idx := k)) <=>
  sue_result_rel P (step_inst fuel ctx inst s) (step_inst fuel ctx inst' t)
Proof
  once_rewrite_tac[GSYM (Q.INST [`n` |-> `0`, `m` |-> `0`] sue_result_rel_idx)] >>
  pure_rewrite_tac[sue_step_inst_idx_norm] >> simp[]
QED

Theorem sue_drop_prefix_index:
  !prefix xs k inst tail. DROP k xs = prefix ++ inst::tail ==>
    k + LENGTH prefix < LENGTH xs /\ EL (k + LENGTH prefix) xs = inst
Proof
  Induct >> rpt gen_tac >> simp[]
  >- metis_tac[sue_drop_cons_index] >>
  strip_tac >> drule sue_drop_cons_index >> strip_tac >>
  RULE_ASSUM_TAC (PURE_REWRITE_RULE [GSYM listTheory.APPEND_ASSOC, listTheory.APPEND]) >>
  first_x_assum (qspecl_then [`xs`, `SUC k`, `inst`, `tail`] mp_tac) >>
  simp[arithmeticTheory.ADD_CLAUSES]
QED

Theorem sue_stack_operands_length[simp]:
  LENGTH (python_stack_operands opc xs) = LENGTH xs
Proof
  simp[python_stack_operands_def] >> IF_CASES_TAC >> simp[]
QED

Theorem sue_stack_operands_rel:
  LENGTH xs = LENGTH ys ==>
  (LIST_REL R (python_stack_operands opc xs) ys <=>
   LIST_REL R xs (python_stack_operands opc ys))
Proof
  strip_tac >> simp[python_stack_operands_def] >>
  IF_CASES_TAC >> simp[rich_listTheory.LIST_REL_REVERSE1]
QED

Theorem sue_expand_inst_supply_step_values:
  sue_expand_inst_supply dfg supply inst = (out,supply') /\
  inst_wf inst /\ ~is_alloca_op inst.inst_opcode /\
  (!v. MEM (Var v) inst.inst_operands ==> v IN P) /\ sue_state_rel P s u /\
  LIST_REL (\op nop. eval_operand nop u = eval_operand op s)
      inst.inst_operands (LAST out).inst_operands ==>
  sue_result_rel P (step_inst fuel ctx inst s) (step_inst fuel ctx (LAST out) u)
Proof
  strip_tac >> Cases_on `sue_should_skip inst.inst_opcode`
  >- (drule_all sue_expand_inst_supply_skip >> strip_tac >> gvs[] >>
      irule sue_step_inst_preserves >> fs[]) >>
  drule_then strip_assume_tac singleUseExpansionOperandSyntaxTheory.sue_expand_inst_supply_syntax >>
  rename1 `out = pre ++ [inst with inst_operands := ops]` >>
  `LENGTH ops = LENGTH inst.inst_operands` by fs[listTheory.LIST_REL_EL_EQN] >>
  `!i. i < LENGTH inst.inst_operands ==> !lbl. EL i inst.inst_operands = Label lbl ==>
           EL i ops = Label lbl` by fs[listTheory.LIST_REL_EL_EQN] >>
  `!h ts. (inst.inst_opcode = LOG \/ inst.inst_opcode = DRET) /\
      inst.inst_operands = h::ts ==> ?ts'. ops = h::ts'` by
    (rpt strip_tac >>
     `?ts'. (LAST out).inst_operands = h::ts'` by
       metis_tac[sue_expand_inst_supply_structural_head] >>
     qpat_x_assum `(LAST out).inst_operands = _` mp_tac >> simp[] >> metis_tac[]) >>
  `inst.inst_opcode = LOG ==> HD ops = HD inst.inst_operands` by
    (strip_tac >> Cases_on `inst.inst_operands` >- gvs[] >>
     `?ts'. ops = h::ts'` by metis_tac[] >> simp[]) >>
  `inst.inst_opcode = DRET ==>
     parse_dret_shape (inst with inst_operands := ops) = parse_dret_shape inst` by
    (strip_tac >> Cases_on `inst.inst_operands`
     >- gvs[dretShapeDefsTheory.parse_dret_shape_def] >>
     `?ts'. ops = h::ts'` by metis_tac[] >>
     Cases_on `h` >> gvs[dretShapeDefsTheory.parse_dret_shape_def]) >>
  `!i. i < LENGTH inst.inst_operands ==>
      eval_operand (EL i inst.inst_operands) u = eval_operand (EL i inst.inst_operands) s` by
    (rpt strip_tac >> irule sue_state_rel_eval_operand >>
     qexists_tac `P` >> simp[] >> metis_tac[listTheory.MEM_EL]) >>
  simp[] >> irule sue_step_inst_rewritten >>
  fs[listTheory.LIST_REL_EL_EQN, sue_should_skip_def, is_param_opcode_iff]
QED

Theorem sue_expand_inst_supply_prefix_sim:
  sue_expand_inst_supply dfg supply inst = (out,supply') /\
  ir_supply_inst_ok supply /\ P SUBSET set supply.irs_used_vars /\
  (!v. MEM (Var v) inst.inst_operands ==> v IN P) /\
  (~sue_should_skip inst.inst_opcode ==>
   !v. MEM (Var v) inst.inst_operands ==> v IN FDOM s.vs_vars) /\
  inst_wf inst /\ ~is_alloca_op inst.inst_opcode /\ sue_state_rel P s t ==>
  ?u. run_insts fuel ctx (FRONT out) t = OK u /\ u.vs_inst_idx = t.vs_inst_idx /\
      sue_state_rel P s u /\
      sue_result_rel P (step_inst fuel ctx inst s) (step_inst fuel ctx (LAST out) u)
Proof
  strip_tac >> Cases_on `sue_should_skip inst.inst_opcode`
  >- (drule_all sue_expand_inst_supply_skip >> strip_tac >> gvs[run_insts_def] >>
      irule sue_step_inst_preserves >> simp[]) >>
  qabbrev_tac `stored = python_stack_operands inst.inst_opcode inst.inst_operands` >>
  qabbrev_tac `ist = inst with inst_operands := stored` >>
  Cases_on `sue_expand_ops_supply dfg ist supply stored 0` >> PairCases_on `r` >>
  rename1 `sue_expand_ops_supply dfg ist supply stored 0 = (assigns,ops,t1)` >>
  `stored = DROP 0 ist.inst_operands` by simp[Abbr `ist`] >>
  `!v. MEM (Var v) stored ==> v IN P` by simp[Abbr `stored`] >>
  `!a v. MEM a assigns /\ a.inst_operands = [Var v] ==> v IN FDOM s.vs_vars` by
    (drule_all sue_expand_ops_supply_copy_sources >> simp[listTheory.EVERY_MEM, Abbr `stored`] >>
     metis_tac[listTheory.CONS_11]) >>
  drule_all sue_expand_ops_supply_sim >>
  disch_then (qspecl_then [`fuel`,`ctx`] strip_assume_tac) >>
  `out = assigns ++ [inst with inst_operands := python_stack_operands inst.inst_opcode ops]` by
    fs[sue_expand_inst_supply_def, Abbr `ist`, Abbr `stored`] >>
  `LIST_REL (\op nop. eval_operand nop uu = eval_operand op s)
     inst.inst_operands (LAST out).inst_operands` by
    (`LENGTH ops = LENGTH inst.inst_operands` by
       (drule sue_expand_ops_supply_length >> simp[Abbr `stored`]) >>
     qpat_x_assum `LIST_REL _ stored ops` mp_tac >>
     simp[Abbr `stored`, sue_stack_operands_rel]) >>
  drule_all sue_expand_inst_supply_step_values >> strip_tac >>
  qexists_tac `uu` >> fs[rich_listTheory.FRONT_APPEND_NOT_NIL]
QED

Theorem sue_segment_indexed_step:
  ir_supply_inst_ok supply /\ P SUBSET set supply.irs_used_vars /\
  sue_segments_supply dfg supply bb.bb_instructions = (segs,supply') /\
  i < LENGTH bb.bb_instructions /\ bb' = bb with bb_instructions := FLAT segs /\
  inst = EL i bb.bb_instructions /\ inst_wf inst /\ ~is_alloca_op inst.inst_opcode /\
  (!v. MEM (Var v) inst.inst_operands ==> v IN P) /\
  (~sue_should_skip inst.inst_opcode ==>
    !v. MEM (Var v) inst.inst_operands ==> v IN FDOM s.vs_vars) /\
  sue_state_rel P s t /\ t.vs_inst_idx = sue_segment_offset segs i ==>
  ?k u inst'.
    exec_block fuel ctx bb' t = exec_block fuel ctx bb' u /\
    u.vs_inst_idx = k /\ k < LENGTH bb'.bb_instructions /\
    EL k bb'.bb_instructions = inst' /\ inst'.inst_opcode = inst.inst_opcode /\
    SUC k = sue_segment_offset segs (SUC i) /\
    sue_result_rel P (step_inst fuel ctx inst s) (step_inst fuel ctx inst' u)
Proof
  strip_tac >> drule_all sue_segments_supply_index_ready >> strip_tac >>
  `i < LENGTH segs` by metis_tac[sue_segments_supply_length] >>
  `EL i segs <> []` by metis_tac[sue_expand_inst_supply_nonempty] >>
  qpat_x_assum `inst = EL _ _` SUBST_ALL_TAC >>
  drule_all sue_expand_inst_supply_prefix_sim >>
  disch_then (qspecl_then [`fuel`,`ctx`] strip_assume_tac) >>
  `EVERY (\a. a.inst_opcode = ASSIGN) (FRONT (EL i segs))` by
    (drule_then strip_assume_tac singleUseExpansionOperandSyntaxTheory.sue_expand_inst_supply_syntax >>
     fs[rich_listTheory.FRONT_APPEND_NOT_NIL, listTheory.EVERY_MEM] >>
     metis_tac[]) >>
  drule sue_segment_offset_drop >> strip_tac >>
  `EL i segs = FRONT (EL i segs) ++ [LAST (EL i segs)]` by
    simp[listTheory.APPEND_FRONT_LAST] >>
  `DROP (sue_segment_offset segs i) bb'.bb_instructions =
    FRONT (EL i segs) ++ LAST (EL i segs)::FLAT (DROP (SUC i) segs)` by
    (simp[] >> pop_assum (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th]))) >>
     simp[listTheory.APPEND_ASSOC]) >>
  `t with vs_inst_idx := sue_segment_offset segs i = t` by
    (qpat_x_assum `t.vs_inst_idx = _` (SUBST1_TAC o SYM) >> simp[]) >>
  drule_all sue_exec_block_assign_prefix >> strip_tac >>
  qabbrev_tac `k = sue_segment_offset segs i + LENGTH (FRONT (EL i segs))` >>
  `k < LENGTH bb'.bb_instructions /\ EL k bb'.bb_instructions = LAST (EL i segs)` by
    (qpat_assum `DROP _ bb'.bb_instructions = _ ++ _::_` (mp_tac o MATCH_MP sue_drop_prefix_index) >>
     simp[Abbr `k`]) >>
  `0 < LENGTH (EL i segs)` by (Cases_on `EL i segs` >> fs[]) >>
  `SUC k = sue_segment_offset segs (SUC i)` by
    (simp[Abbr `k`, sue_segment_offset_suc, rich_listTheory.LENGTH_FRONT] >>
     decide_tac) >>
  qexistsl [`k`, `u with vs_inst_idx := k`, `LAST (EL i segs)`] >>
  simp[Abbr `k`, sue_result_step_indices] >>
  metis_tac[sue_expand_inst_supply_last, arithmeticTheory.ADD_COMM]
QED

Theorem sue_original_operand_covered:
  MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
  MEM (Var v) inst.inst_operands ==> v IN set (fn_ir_vars fn)
Proof
  strip_tac >>
  `!ops. MEM (Var v) ops ==> MEM v (venomInst$operand_vars ops)` by
    (Induct >> simp[venomInstTheory.operand_vars_def] >> Cases_on `h` >>
     simp[venomInstTheory.operand_vars_def, venomInstTheory.operand_var_def] >> metis_tac[]) >>
  simp[fn_ir_vars_def, block_ir_vars_def, listTheory.MEM_FLAT,
       listTheory.MEM_MAP] >>
  qexists_tac `block_ir_vars bb` >> conj_tac
  >- (qexists_tac `bb` >> simp[block_ir_vars_def]) >>
  simp[block_ir_vars_def, listTheory.MEM_FLAT, listTheory.MEM_MAP] >>
  qexists_tac `inst_ir_vars inst` >> conj_tac
  >- metis_tac[] >>
  simp[inst_ir_vars_def, venomInstTheory.inst_uses_def] >> metis_tac[]
QED

(* PHIs read the entry snapshot.  Guard agreement by the source opcode
   so the same interface applies to the complete list of segments. *)
Definition sue_phi_values_agree_def:
  sue_phi_values_agree s t insts segs <=>
    LIST_REL (\i seg. i.inst_opcode = PHI ==>
      eval_one_phi s i = eval_one_phi t (LAST seg)) insts segs
End

Theorem sue_phi_values_agree_no_prev:
  LENGTH insts = LENGTH segs /\ s.vs_prev_bb = NONE /\ t.vs_prev_bb = NONE ==>
  sue_phi_values_agree s t insts segs
Proof
  simp[sue_phi_values_agree_def, listTheory.LIST_REL_EL_EQN, eval_one_phi_def] >>
  rpt strip_tac >>
  Cases_on `(EL n insts).inst_outputs` >> Cases_on `(LAST (EL n segs)).inst_outputs` >> simp[]
QED

Theorem sue_joined_phi_entry:
  !insts segs.
  LIST_REL (sue_block_seg_rel dfg supply fn') insts segs /\
  sue_phi_values_agree s t insts segs /\ sue_state_rel P s t ==>
  sue_result_rel P (eval_phis s insts) (eval_phis t (FLAT segs))
Proof
  Induct >> Cases_on `segs` >> simp[sue_phi_values_agree_def] >>
  simp[eval_phis_def, sue_result_rel_def, lift_result_def] >>
  rpt strip_tac >> rename1 `sue_block_seg_rel dfg supply fn' i seg` >>
  Cases_on `i.inst_opcode = PHI`
  >- (drule_all sue_block_seg_phi >> strip_tac >> gvs[eval_phis_def] >>
      qpat_x_assum `eval_one_phi s i = _` (fn th => rewrite_tac[GSYM th]) >>
      Cases_on `eval_one_phi s i` >> simp[sue_result_rel_def, lift_result_def] >>
      PairCases_on `x` >> simp[] >>
      first_x_assum drule >> simp[sue_phi_values_agree_def] >> strip_tac >>
      Cases_on `eval_phis s insts` >> Cases_on `eval_phis t (FLAT t')` >>
      gvs[sue_result_rel_def, lift_result_def, sue_state_rel_def, execution_frame_def,
          update_var_def, finite_mapTheory.FLOOKUP_UPDATE] >> metis_tac[]) >>
  `seg <> []` by metis_tac[sue_block_seg_shape] >>
  drule_all sue_block_seg_nonphi >> Cases_on `seg` >>
  gvs[eval_phis_def, sue_result_rel_def, lift_result_def]
QED

Theorem sue_available_before_terminator:
  wf_function fn /\ fn_inst_wf fn /\ MEM bb fn.fn_blocks /\
  def_available_at fn bb NONE v ==>
  def_available_at fn bb (SOME (LAST bb.bb_instructions)) v
Proof
  strip_tac >>
  `bb_well_formed bb` by metis_tac[wf_function_def] >>
  `bb.bb_instructions <> [] /\ is_terminator (LAST bb.bb_instructions).inst_opcode` by
    fs[bb_well_formed_def] >>
  `MEM (LAST bb.bb_instructions) bb.bb_instructions` by simp[rich_listTheory.MEM_LAST_NOT_NIL] >>
  `inst_wf (LAST bb.bb_instructions)` by
    (fs[fn_inst_wf_def, listTheory.EVERY_MEM] >> metis_tac[]) >>
  ` (LAST bb.bb_instructions).inst_outputs = []` by metis_tac[terminator_no_outputs] >>
  fs[def_available_at_def] >> qexistsl [`def_bb`, `def_inst`] >> simp[] >>
  strip_tac >> gvs[] >>
  qpat_x_assum `MEM def_inst bb.bb_instructions` mp_tac >>
  simp[Once listTheory.MEM_EL] >> strip_tac >>
  qexistsl [`n`, `PRE (LENGTH bb.bb_instructions)`] >>
  `0 < LENGTH bb.bb_instructions` by (Cases_on `bb.bb_instructions` >> fs[]) >>
  simp[GSYM listTheory.LAST_EL] >>
  `n <> PRE (LENGTH bb.bb_instructions)` by
    (strip_tac >> gvs[GSYM listTheory.LAST_EL]) >> decide_tac
QED

Theorem sue_boundary_available:
  wf_function fn /\ MEM bb fn.fn_blocks /\ bb.bb_label = st.vs_current_bb /\
  i < LENGTH bb.bb_instructions /\ fn_inst_ids_distinct fn /\
  def_available_at fn bb (SOME (EL i bb.bb_instructions)) v /\
  sue_boundary_defined fn bb i st ==>
  v IN FDOM st.vs_vars
Proof
  strip_tac >> fs[def_available_at_def] >> Cases_on `def_bb = bb`
  >- (gvs[] >>
      `ALL_DISTINCT (MAP (\a. a.inst_id) bb.bb_instructions)` by
        (match_mp_tac venomFnInstsProofsTheory.all_distinct_flat_mem >>
         qexists_tac `MAP (\b. MAP (\a. a.inst_id) b.bb_instructions) fn.fn_blocks` >>
         fs[fn_inst_ids_distinct_def, listTheory.MEM_MAP] >>
         qexists_tac `bb` >> simp[]) >>
      `j = i` by
        (drule listTheory.ALL_DISTINCT_EL_IMP >>
         disch_then (qspecl_then [`j`, `i`] mp_tac) >> simp[listTheory.EL_MAP]) >>
      fs[sue_boundary_defined_def] >> metis_tac[]) >>
  `def_bb.bb_label <> bb.bb_label` by
    (strip_tac >> fs[wf_function_def, fn_labels_def] >>
     metis_tac[MEM_lookup_block, optionTheory.SOME_11]) >>
  fs[sue_boundary_defined_def, strict_dom_vars_defined_def] >> metis_tac[]
QED

Theorem sue_phi_source_available:
  def_dominates_uses fn /\ MEM p (fn_insts fn) /\ p.inst_opcode = PHI /\
  MEM (lbl,w) (phi_pairs p.inst_operands) /\ wf_function fn /\
  lookup_block lbl fn.fn_blocks = SOME bb ==>
  def_available_at fn bb NONE w
Proof
  strip_tac >>
  `?dest. MEM dest fn.fn_blocks /\ MEM p dest.bb_instructions` by
    (fs[fn_insts_def] >> metis_tac[venomFnInstsProofsTheory.mem_fn_insts_blocks_rev]) >>
  `phi_edge_uses_wf fn dest p` by (fs[def_dominates_uses_def] >> metis_tac[]) >>
  fs[phi_edge_uses_wf_def] >>
  qpat_x_assum `!pred v. MEM (pred,v) _ ==> _` drule >> strip_tac >>
  `lookup_block lbl fn.fn_blocks = SOME pred_bb` by
    (irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
  gvs[]
QED

Definition sue_join_prefix_vars_def[local]:
  sue_join_prefix_vars m k =
    case FLOOKUP m k of NONE => []
    | SOME seg => FLAT (MAP (\a. a.inst_outputs) (FRONT seg))
End

Definition sue_join_vars_owned_def[local]:
  sue_join_vars_owned s0 (g:dfg_analysis,m,s) <=>
    sue_supply_extends s0 s /\
    (!k. ALL_DISTINCT (sue_join_prefix_vars m k) /\
         EVERY (\v. MEM v s.irs_used_vars) (sue_join_prefix_vars m k)) /\
    (!k l v. k <> l /\ MEM v (sue_join_prefix_vars m k) ==>
              ~MEM v (sue_join_prefix_vars m l))
End

Theorem sue_join_prefix_vars_update[local]:
  sue_join_prefix_vars (m |+ (k,out)) l =
    if l = k then FLAT (MAP (\a. a.inst_outputs) (FRONT out))
    else sue_join_prefix_vars m l
Proof
  simp[sue_join_prefix_vars_def, finite_mapTheory.FLOOKUP_UPDATE] >>
  IF_CASES_TAC >> fs[]
QED

Theorem sue_join_segment_prefix_vars[local]:
  FLAT (MAP (\a. a.inst_outputs) (FRONT (sue_join_segment m i))) =
  sue_join_prefix_vars m i.inst_id
Proof
  simp[sue_join_prefix_vars_def, sue_join_segment_def] >> Cases_on `FLOOKUP m i.inst_id` >> simp[]
QED

Theorem sue_join_vars_owned_store[local]:
  sue_join_vars_owned s0 (g,m,s) /\ sue_supply_extends s t /\
  FLAT (MAP (\a. a.inst_outputs) (FRONT out)) =
    (if retain then sue_join_prefix_vars m k else []) ++ fresh /\
  ALL_DISTINCT fresh /\
  EVERY (\v. ~MEM v s.irs_used_vars /\ MEM v t.irs_used_vars) fresh ==>
  sue_join_vars_owned s0 (g',m |+ (k,out),t)
Proof
  simp[sue_join_vars_owned_def] >> strip_tac >>
  drule_then strip_assume_tac sue_supply_extends_members >>
  conj_tac >- metis_tac[sue_supply_extends_trans] >>
  simp[sue_join_prefix_vars_update] >>
  conj_tac
  >- (gen_tac >> IF_CASES_TAC >> Cases_on `retain` >>
      fs[listTheory.ALL_DISTINCT_APPEND, listTheory.EVERY_MEM] >> metis_tac[]) >>
  rpt gen_tac >> Cases_on `k' = k` >> Cases_on `l = k` >> Cases_on `retain` >>
  fs[listTheory.EVERY_MEM] >> metis_tac[]
QED

Theorem sue_join_phi_edge_vars_owned[local]:
  sue_join_vars_owned s0 (g,m,s) ==>
  case sue_expand_phi_edge_supply bbs ids live (p,g,m,s) edge of
    (_,g',m',t) => sue_join_vars_owned s0 (g',m',t)
Proof
  PairCases_on `edge` >> strip_tac >> simp[sue_expand_phi_edge_supply_def] >>
  IF_CASES_TAC >> simp[] >> Cases_on `lookup_block edge1 bbs` >> simp[] >>
  rename1 `lookup_block _ _ = SOME pred` >>
  Cases_on `REVERSE pred.bb_instructions` >> simp[] >>
  rename1 `REVERSE pred.bb_instructions = i::rest` >>
  Cases_on `sue_alloc_assign_supply s (Var edge2)` >> PairCases_on `r` >>
  rename1 `sue_alloc_assign_supply s (Var _) = (a,nop,t)` >>
  `ir_supply_inst_ok s` by fs[sue_join_vars_owned_def, sue_supply_extends_def] >>
  drule_all sue_alloc_assign_supply_contract >> strip_tac >>
  drule_all sue_alloc_assign_supply_extends >> strip_tac >>
  simp[GSYM sue_join_segment_def] >> irule sue_join_vars_owned_store >>
  qexistsl [`a.inst_outputs`, `g`, `T`, `s`] >>
  simp[rich_listTheory.FRONT_APPEND_NOT_NIL, sue_join_segment_prefix_vars]
QED

Theorem sue_join_phi_edges_vars_owned[local]:
  sue_join_vars_owned s0 (g,m,s) ==>
  case FOLDL (sue_expand_phi_edge_supply bbs ids live) (p,g,m,s) edges of
    (_,g',m',t) => sue_join_vars_owned s0 (g',m',t)
Proof
  strip_tac >>
  match_mp_tac (CONV_RULE (DEPTH_CONV BETA_CONV) (Q.ISPEC
    `\st : instruction # dfg_analysis # (num |-> instruction list) # ir_supply.
       case st of (_,g',m',t) => sue_join_vars_owned s0 (g',m',t)` sue_join_foldl_preserves)) >>
  simp[] >> rpt gen_tac >> PairCases_on `st` >> simp[] >>
  metis_tac[sue_join_phi_edge_vars_owned]
QED

Theorem sue_join_inst_vars_owned[local]:
  sue_join_vars_owned s0 (g,m,s) ==>
  sue_join_vars_owned s0 (sue_expand_join_inst_supply bbs ids live (g,m,s) i)
Proof
  strip_tac >> Cases_on `i.inst_opcode = PHI` >> simp[sue_expand_join_inst_supply_def]
  >- (qmatch_goalsub_abbrev_tac `FOLDL _ _ edges` >>
      Cases_on `FOLDL (sue_expand_phi_edge_supply bbs ids live) (i,g,m,s) edges` >>
      PairCases_on `r` >> simp[] >> rename1 `FOLDL _ _ edges = (p,g',m',t)` >>
      `sue_join_vars_owned s0 (g',m',t)` by
        (drule sue_join_phi_edges_vars_owned >>
         disch_then (qspecl_then [`i`, `live`, `ids`, `edges`, `bbs`] mp_tac) >> simp[]) >>
      `ir_supply_inst_ok t` by fs[sue_join_vars_owned_def, sue_supply_extends_def] >>
      irule sue_join_vars_owned_store >>
      qexistsl [`[]`,`g'`,`F`,`t`] >> simp[sue_supply_extends_refl]) >>
  Cases_on `sue_should_skip i.inst_opcode` >> simp[] >>
  Cases_on `sue_expand_inst_supply g s i` >>
  rename1 `sue_expand_inst_supply g s i = (out,t)` >>
  simp[GSYM sue_join_segment_front_lookup] >>
  `ir_supply_inst_ok s` by fs[sue_join_vars_owned_def, sue_supply_extends_def] >>
  drule_all sue_expand_inst_supply_extends >> strip_tac >>
  drule_all sue_expand_inst_supply_segment >> strip_tac >>
  irule sue_join_vars_owned_store >>
  qexistsl [`FLAT (MAP (\a. a.inst_outputs) assigns)`,`g`,`T`,`s`] >>
  fs[rich_listTheory.FRONT_APPEND_NOT_NIL, sue_join_segment_prefix_vars,
     listTheory.EVERY_MEM]
QED

Theorem sue_join_fold_vars_owned[local]:
  ir_supply_inst_ok s /\ sue_join_fold fn s = (g,m,t) ==>
  sue_join_vars_owned s (g,m,t)
Proof
  strip_tac >> `sue_join_vars_owned s (sue_join_fold fn s)` suffices_by simp[] >>
  irule sue_join_fold_preserves >> conj_tac
  >- simp[sue_join_vars_owned_def, sue_supply_extends_refl, sue_join_prefix_vars_def] >>
  rpt gen_tac >> PairCases_on `st` >> simp[sue_join_inst_vars_owned]
QED

Definition sue_copies_ready_def:
  sue_copies_ready P st xs <=>
    EVERY (\a. ?op dst.
      a.inst_opcode = ASSIGN /\ a.inst_operands = [op] /\
      a.inst_outputs = [dst] /\ ~(dst IN P) /\
      (!v. op = Var v ==> v IN P) /\ IS_SOME (eval_operand op st)) xs
End

Theorem sue_run_insts_copies:
  !xs tt.
  sue_copies_ready P st xs /\ sue_state_rel P st tt /\
  ALL_DISTINCT (FLAT (MAP (\a. a.inst_outputs) xs)) ==>
  ?u. run_insts fuel ctx xs tt = OK u /\
      sue_state_rel P st u /\ u.vs_inst_idx = tt.vs_inst_idx /\
      (!a op v. MEM a xs /\ a.inst_operands = [op] /\ a.inst_outputs = [v] ==>
         lookup_var v u = eval_operand op st)
Proof
  Induct >- simp[analysisSimDefsTheory.run_insts_def] >>
  gen_tac >> simp[Once sue_copies_ready_def] >> rpt strip_tac >>
  rename1 `h.inst_outputs = [dst]` >>
  `eval_operand op tt = eval_operand op st` by metis_tac[sue_state_rel_eval_operand] >>
  Cases_on `eval_operand op st` >> gvs[] >>
  qabbrev_tac `t1 = tt with vs_vars := tt.vs_vars |+ (dst,x)` >>
  `step_inst fuel ctx h tt = OK t1` by
    (simp[Abbr `t1`] >> metis_tac[sue_assign_step]) >>
  `sue_state_rel P st t1` by
    (simp[Abbr `t1`] >> metis_tac[sue_state_rel_fresh_write]) >>
  `sue_copies_ready P st xs` by fs[sue_copies_ready_def] >>
  first_x_assum (qspec_then `t1` mp_tac) >> simp[] >> strip_tac >>
  `lookup_var dst u = lookup_var dst t1` by
    (irule sue_run_insts_preserves_lookup >> qexistsl [`ctx`,`fuel`,`xs`] >> simp[] >>
     simp[listTheory.EVERY_MEM] >> gen_tac >> strip_tac >> conj_tac
     >- (strip_tac >> qpat_x_assum `~MEM dst (FLAT _)` mp_tac >>
         simp[listTheory.MEM_FLAT, listTheory.MEM_MAP] >>
         qexists_tac `a.inst_outputs` >> simp[] >> qexists_tac `a` >> simp[]) >>
     fs[sue_copies_ready_def, listTheory.EVERY_MEM] >>
     qpat_assum `!a. MEM a xs ==> ?op dst. _` drule >> strip_tac >> simp[is_terminator_def]) >>
  `lookup_var dst t1 = SOME x` by simp[Abbr `t1`, lookup_var_def, finite_mapTheory.FLOOKUP_UPDATE] >>
  qexists_tac `u` >> simp[Once analysisSimDefsTheory.run_insts_def, Abbr `t1`] >>
  rpt gen_tac >> strip_tac >> gvs[] >> metis_tac[]
QED

Theorem sue_expand_inst_supply_copy_provenance:
  sue_expand_inst_supply dfg s i = (out,t) ==>
  LIST_REL (\op nop. nop = op \/ ?a v. MEM a (FRONT out) /\
    a.inst_opcode = ASSIGN /\ a.inst_operands = [op] /\
    a.inst_outputs = [v] /\ nop = Var v)
    i.inst_operands (LAST out).inst_operands /\
  EVERY (\a. ?op v. MEM op i.inst_operands /\
    ((?w. op = Var w) \/ (?w. op = Lit w)) /\
    a.inst_opcode = ASSIGN /\ a.inst_operands = [op] /\ a.inst_outputs = [v]) (FRONT out)
Proof
  Cases_on `sue_should_skip i.inst_opcode`
  >- (simp[sue_expand_inst_supply_def] >> strip_tac >> gvs[listTheory.LIST_REL_refl]) >>
  qabbrev_tac `ops = python_stack_operands i.inst_opcode i.inst_operands` >>
  Cases_on `sue_expand_ops_supply dfg (i with inst_operands := ops) s ops 0` >>
  PairCases_on `r` >> simp[sue_expand_inst_supply_def] >> strip_tac >>
  gvs[rich_listTheory.FRONT_APPEND, rich_listTheory.LAST_APPEND] >>
  drule singleUseExpansionOperandSyntaxTheory.sue_expand_ops_supply_syntax >> simp[] >> strip_tac >>
  conj_tac
  >- (`LENGTH r0 = LENGTH i.inst_operands` by fs[Abbr `ops`] >>
      qpat_x_assum `LIST_REL _ ops r0` mp_tac >>
      simp[Abbr `ops`, sue_stack_operands_rel] >> strip_tac >>
      irule listTheory.LIST_REL_mono >> goal_assum (drule_at Any) >>
      rpt strip_tac >> metis_tac[]) >>
  qpat_x_assum `EVERY _ _` mp_tac >>
  simp[Abbr `ops`, python_stack_operands_def] >> IF_CASES_TAC >> simp[]
QED

Definition sue_copy_origin_def:
  sue_copy_origin fn i op <=>
    (i.inst_opcode <> PHI /\ MEM op i.inst_operands /\
     ((?w. op = Var w) \/ (?c. op = Lit c))) \/
    (?l w pred p. op = Var w /\ lookup_block l fn.fn_blocks = SOME pred /\
      i = LAST pred.bb_instructions /\ MEM p (fn_insts fn) /\
      p.inst_opcode = PHI /\ MEM (l,w) (phi_pairs p.inst_operands))
End

Definition sue_segment_copies_def:
  sue_segment_copies fn s i seg <=>
    ALL_DISTINCT (FLAT (MAP (\a. a.inst_outputs) (FRONT seg))) /\
    EVERY (\a. ?op v. a.inst_opcode = ASSIGN /\
      a.inst_operands = [op] /\ a.inst_outputs = [v] /\
      ~MEM v s.irs_used_vars /\ sue_copy_origin fn i op) (FRONT seg)
End

Theorem sue_segment_copies_independent[local]:
  ir_supply_inst_ok si /\ sue_supply_extends s si /\ i.inst_opcode <> PHI /\
  sue_expand_inst_supply dfg si i = (seg,t) ==> sue_segment_copies fn s i seg
Proof
  strip_tac >> drule_all sue_expand_inst_supply_segment >> strip_tac >>
  qpat_x_assum `seg = _` SUBST_ALL_TAC >>
  drule sue_expand_inst_supply_copy_provenance >>
  simp[rich_listTheory.FRONT_APPEND, listTheory.EVERY_MEM] >> strip_tac >>
  drule sue_supply_extends_members >> strip_tac >>
  simp[sue_segment_copies_def, rich_listTheory.FRONT_APPEND, listTheory.EVERY_MEM] >>
  rpt strip_tac >> fs[listTheory.EVERY_MEM, rich_listTheory.FRONT_APPEND] >>
  qpat_x_assum `!e. MEM e assigns ==> ?op v. _` drule >> strip_tac >>
  qexistsl [`op`,`v`] >> simp[sue_copy_origin_def] >>
  `MEM v (FLAT (MAP (\a. a.inst_outputs) assigns))` by
    (simp[listTheory.MEM_FLAT, listTheory.MEM_MAP] >>
     qexists_tac `[v]` >> simp[] >> qexists_tac `a` >> simp[]) >>
  metis_tac[]
QED

Theorem sue_segment_copies_join[local]:
  wf_function fn /\ ir_supply_inst_ok s /\ sue_join_fold fn s = (g,m,t) /\
  MEM i (fn_insts fn) ==> sue_segment_copies fn s i (sue_join_segment m i)
Proof
  strip_tac >> simp[sue_segment_copies_def] >> conj_tac
  >- (drule_all sue_join_fold_vars_owned >>
      simp[sue_join_vars_owned_def, sue_join_segment_prefix_vars]) >>
  simp[listTheory.EVERY_MEM] >> rpt strip_tac >>
  drule_all sue_join_fold_edge_copy_origin >> strip_tac >>
  qexistsl [`op`,`v`] >> simp[sue_copy_origin_def] >>
  `MEM v a.inst_outputs` by simp[] >>
  drule_all sue_join_fold_copy_fresh >> simp[] >> metis_tac[]
QED

Definition sue_exec_split_def:
  sue_exec_split fn s bb segs <=>
    (~EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn) ==>
      !g m t. sue_join_fold fn s = (g,m,t) ==>
        segs = MAP (sue_join_segment m) bb.bb_instructions)
End

Theorem sue_function_exec_segments:
  wf_function fn /\ fn_inst_wf fn /\ ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  sue_expand_function_supply s fn = (fn',s') /\
  lookup_block lbl fn.fn_blocks = SOME bb ==>
  ?segs. lookup_block lbl fn'.fn_blocks = SOME (bb with bb_instructions := FLAT segs) /\
    LIST_REL (sue_block_seg_rel (dfg_build_function fn) s fn') bb.bb_instructions segs /\
    LIST_REL (sue_segment_copies fn s) bb.bb_instructions segs /\
    sue_exec_split fn s bb segs
Proof
  strip_tac >> `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  Cases_on `EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn)`
  >- (drule_all sue_expand_function_supply_lookup_no_phi >> strip_tac >>
      drule sue_expand_block_supply_segments >> strip_tac >>
      `EVERY (\i. i.inst_opcode <> PHI) bb.bb_instructions` by
        (fs[listTheory.EVERY_MEM] >> metis_tac[venomFnInstsProofsTheory.MEM_fn_insts]) >>
      qexists_tac `segs` >> simp[sue_exec_split_def, Excl "NOT_EVERY"] >> conj_tac
      >- (irule sue_segments_supply_relation >> simp[] >> qexistsl [`si`,`sj`] >> simp[]) >>
      drule sue_segments_supply_length >> strip_tac >>
      simp[listTheory.LIST_REL_EL_EQN] >> rpt strip_tac >>
      `sue_supply_extends s si` by simp[] >>
      `ir_supply_inst_ok si` by fs[sue_supply_extends_def] >>
      drule_all sue_segments_supply_index >> strip_tac >>
      `sue_supply_extends s si'` by metis_tac[sue_supply_extends_trans] >>
      `ir_supply_inst_ok si'` by fs[sue_supply_extends_def] >>
      irule sue_segment_copies_independent >>
      conj_tac >- fs[listTheory.EVERY_EL] >>
      qexistsl [`dfg_build_function fn`,`si'`,`sj'`] >> simp[]) >>
  Cases_on `sue_join_fold fn s` >> PairCases_on `r` >>
  rename1 `sue_join_fold fn s = (g,m,t)` >>
  `t = s'` by (drule_all sue_expand_function_supply_join >> simp[]) >>
  pop_assum SUBST_ALL_TAC >>
  qexists_tac `MAP (sue_join_segment m) bb.bb_instructions` >>
  conj_tac
  >- (drule_all sue_expand_function_supply_join >> strip_tac >>
      gvs[passSimulationPropsTheory.lookup_block_map]) >>
  simp[sue_exec_split_def, listTheory.LIST_REL_EL_EQN, listTheory.EL_MAP] >>
  rpt conj_tac >> rpt strip_tac
  >- (irule sue_join_segment_relation >> metis_tac[listTheory.MEM_EL]) >>
  irule sue_segment_copies_join >>
  metis_tac[listTheory.MEM_EL, venomFnInstsProofsTheory.MEM_fn_insts]
QED

Theorem sue_available_covered:
  def_available_at fn bb loc v ==> v IN set (fn_ir_vars fn)
Proof
  strip_tac >> fs[def_available_at_def] >>
  simp[fn_ir_vars_def, listTheory.MEM_FLAT, listTheory.MEM_MAP] >>
  qexists_tac `block_ir_vars def_bb` >> conj_tac
  >- (qexists_tac `def_bb` >> simp[]) >>
  simp[block_ir_vars_def, listTheory.MEM_FLAT, listTheory.MEM_MAP] >>
  qexists_tac `inst_ir_vars def_inst` >>
  simp[inst_ir_vars_def, listTheory.MEM_MAP] >> metis_tac[]
QED

(* Edge copies read a PHI's incoming value in its predecessor. The
   predecessor's terminator does not itself define that value. *)
Theorem sue_copy_origin_available:
  wf_function fn /\ fn_inst_wf fn /\ def_dominates_uses fn /\
  MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
  sue_copy_origin fn inst (Var v) ==>
  def_available_at fn bb (SOME inst) v
Proof
  strip_tac >> fs[sue_copy_origin_def]
  >- (qpat_assum `def_dominates_uses fn` (mp_tac o REWRITE_RULE [def_dominates_uses_def]) >>
      disch_then (qspecl_then [`bb`,`inst`] mp_tac) >> simp[]) >>
  gvs[] >>
  `fn_inst_ids_distinct fn` by fs[wf_function_def] >>
  `MEM pred fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `bb_well_formed pred` by metis_tac[wf_function_def] >>
  `MEM (LAST pred.bb_instructions) pred.bb_instructions` by
    fs[bb_well_formed_def, rich_listTheory.MEM_LAST_NOT_NIL] >>
  `pred = bb` by
    (fs[fn_inst_ids_distinct_def] >>
     irule (INST_TYPE [beta |-> numSyntax.num]
                    venomFnInstsProofsTheory.all_distinct_flat_map_unique) >>
     qexistsl [`\b. MAP (\a. a.inst_id) b.bb_instructions`,`fn.fn_blocks`,
               `(LAST pred.bb_instructions).inst_id`] >>
     simp[listTheory.MEM_MAP] >> metis_tac[]) >>
  `def_available_at fn bb NONE v` by metis_tac[sue_phi_source_available] >>
  gvs[] >> irule sue_available_before_terminator >> simp[]
QED

Theorem sue_copy_origin_ready:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ MEM bb fn.fn_blocks /\
  bb.bb_label = st.vs_current_bb /\ i < LENGTH bb.bb_instructions /\
  inst = EL i bb.bb_instructions /\ sue_boundary_defined fn bb i st /\
  sue_copy_origin fn inst op ==>
  IS_SOME (eval_operand op st) /\ (!v. op = Var v ==> MEM v (fn_ir_vars fn))
Proof
  strip_tac >> fs[sue_copy_origin_def] >> gvs[eval_operand_def]
  >- (`w IN FDOM st.vs_vars` by metis_tac[sue_boundary_operand_defined] >>
      simp[lookup_var_def, finite_mapTheory.FLOOKUP_DEF] >>
      metis_tac[sue_original_operand_covered,listTheory.MEM_EL]) >>
  `fn_inst_ids_distinct fn` by fs[wf_function_def] >>
  `MEM pred fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `bb_well_formed pred` by metis_tac[wf_function_def] >>
  `MEM (LAST pred.bb_instructions) pred.bb_instructions` by
    fs[bb_well_formed_def, rich_listTheory.MEM_LAST_NOT_NIL] >>
  `pred = bb` by
    (qpat_x_assum `LAST pred.bb_instructions = _` mp_tac >>
     fs[fn_inst_ids_distinct_def] >>
     strip_tac >> irule (INST_TYPE [beta |-> numSyntax.num]
                          venomFnInstsProofsTheory.all_distinct_flat_map_unique) >>
     qexistsl [`\b. MAP (\a. a.inst_id) b.bb_instructions`,`fn.fn_blocks`,
               `(LAST pred.bb_instructions).inst_id`] >>
     simp[listTheory.MEM_MAP] >> metis_tac[listTheory.MEM_EL]) >>
  `def_dominates_uses fn` by fs[wf_ssa_def] >>
  `def_available_at fn bb NONE w` by metis_tac[sue_phi_source_available] >>
  `def_available_at fn bb (SOME (EL i bb.bb_instructions)) w` by
    metis_tac[sue_available_before_terminator] >>
  `w IN FDOM st.vs_vars` by metis_tac[sue_boundary_available] >>
  simp[lookup_var_def, finite_mapTheory.FLOOKUP_DEF] >>
  metis_tac[sue_available_covered]
QED

Theorem sue_block_seg_operand_provenance:
  i.inst_opcode <> PHI /\ sue_block_seg_rel dfg s fn' i seg ==>
  LIST_REL (\op nop. nop = op \/ ?a v. MEM a (FRONT seg) /\
    a.inst_opcode = ASSIGN /\ a.inst_operands = [op] /\
    a.inst_outputs = [v] /\ nop = Var v)
    i.inst_operands (LAST seg).inst_operands
Proof
  simp[sue_block_seg_rel_def] >> strip_tac >> gvs[] >>
  drule sue_expand_inst_supply_copy_provenance >>
  simp[rich_listTheory.LAST_APPEND_NOT_NIL, rich_listTheory.FRONT_APPEND_NOT_NIL] >>
  strip_tac >> irule listTheory.LIST_REL_mono >> goal_assum (drule_at Any) >>
  simp[] >> metis_tac[]
QED

Theorem sue_joined_segment_prefix_step:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ MEM bb fn.fn_blocks /\
  bb.bb_label = st.vs_current_bb /\ i < LENGTH bb.bb_instructions /\
  inst = EL i bb.bb_instructions /\ inst_wf inst /\
  inst.inst_opcode <> PHI /\ ~is_alloca_op inst.inst_opcode /\
  sue_boundary_defined fn bb i st /\ ir_supply_covers_fn supply fn /\
  sue_block_seg_rel (dfg_build_function fn) supply fn' inst seg /\
  sue_segment_copies fn supply inst seg /\ sue_state_rel (set (fn_ir_vars fn)) st tt ==>
  ?u. run_insts fuel ctx (FRONT seg) tt = OK u /\ u.vs_inst_idx = tt.vs_inst_idx /\
    sue_state_rel (set (fn_ir_vars fn)) st u /\
    (!a op v. MEM a (FRONT seg) /\ a.inst_operands = [op] /\ a.inst_outputs = [v] ==>
       lookup_var v u = eval_operand op st) /\
    sue_result_rel (set (fn_ir_vars fn)) (step_inst fuel ctx inst st)
      (step_inst fuel ctx (LAST seg) u)
Proof
  strip_tac >>
  `MEM inst bb.bb_instructions` by
    (simp[Once listTheory.MEM_EL] >> qexists_tac `i` >> simp[]) >>
  `sue_copies_ready (set (fn_ir_vars fn)) st (FRONT seg)` by
    (fs[sue_segment_copies_def, sue_copies_ready_def, listTheory.EVERY_MEM] >>
     rpt strip_tac >> qpat_assum `!a. MEM a (FRONT seg) ==> ?op v. _` drule >> strip_tac >>
     qexistsl [`op`,`v`] >> simp[] >> conj_tac
     >- (fs[ir_supply_covers_fn_def, list_subset_def, listTheory.EVERY_MEM] >> metis_tac[]) >>
     drule_all sue_copy_origin_ready >> simp[] >> metis_tac[]) >>
  `ALL_DISTINCT (FLAT (MAP (\a. a.inst_outputs) (FRONT seg)))` by fs[sue_segment_copies_def] >>
  drule_all sue_run_insts_copies >> disch_then (qspecl_then [`fuel`,`ctx`] strip_assume_tac) >>
  qexists_tac `u` >> simp[] >>
  `LIST_REL (\op nop. eval_operand nop u = eval_operand op st)
      inst.inst_operands (LAST seg).inst_operands` by
    (drule_all sue_block_seg_operand_provenance >>
     simp[listTheory.LIST_REL_EL_EQN] >> strip_tac >> rpt strip_tac >>
     qpat_x_assum `!n. n < LENGTH _ ==> _ \/ _` (qspec_then `n` mp_tac) >>
     impl_tac >- decide_tac >> strip_tac
     >- (simp[] >> irule sue_state_rel_eval_operand >> goal_assum (drule_at Any) >>
         rpt strip_tac >> irule sue_original_operand_covered >>
         qexistsl [`bb`,`EL i bb.bb_instructions`] >> simp[] >> metis_tac[listTheory.MEM_EL]) >>
     fs[eval_operand_def] >> metis_tac[]) >>
  conj_tac >- metis_tac[] >>
  qpat_x_assum `sue_block_seg_rel _ _ _ _ _` mp_tac >>
  simp[sue_block_seg_rel_def] >> strip_tac >>
  `LAST seg = LAST out` by simp[rich_listTheory.LAST_APPEND_NOT_NIL] >>
  qpat_x_assum `inst = _` (fn th =>
    pure_once_rewrite_tac[GSYM th] >> rule_assum_tac (ONCE_REWRITE_RULE [GSYM th])) >>
  simp[] >> irule sue_expand_inst_supply_step_values >> simp[] >>
  conj_tac
  >- (rpt strip_tac >> irule sue_original_operand_covered >>
      qexistsl [`bb`,`inst`] >> simp[]) >>
  conj_tac
  >- (qexistsl [`dfg_build_function fn`,`si`,`sj`] >> simp[]) >>
  qpat_x_assum `LIST_REL _ _ (LAST seg).inst_operands` mp_tac >> simp[]
QED

Theorem sue_joined_segment_indexed_step:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ MEM bb fn.fn_blocks /\
  bb.bb_label = st.vs_current_bb /\ i < LENGTH bb.bb_instructions /\
  inst = EL i bb.bb_instructions /\ inst_wf inst /\
  inst.inst_opcode <> PHI /\ ~is_alloca_op inst.inst_opcode /\
  sue_boundary_defined fn bb i st /\ ir_supply_covers_fn supply fn /\
  LIST_REL (sue_block_seg_rel (dfg_build_function fn) supply fn') bb.bb_instructions segs /\
  LIST_REL (sue_segment_copies fn supply) bb.bb_instructions segs /\
  bb' = bb with bb_instructions := FLAT segs /\
  tt.vs_inst_idx = sue_segment_offset segs i /\ sue_state_rel (set (fn_ir_vars fn)) st tt ==>
  ?k u j.
    exec_block fuel ctx bb' tt = exec_block fuel ctx bb' u /\
    u.vs_inst_idx = k /\ k < LENGTH bb'.bb_instructions /\ EL k bb'.bb_instructions = j /\
    j = LAST (EL i segs) /\ j.inst_opcode = inst.inst_opcode /\
    SUC k = sue_segment_offset segs (SUC i) /\
    sue_state_rel (set (fn_ir_vars fn)) st u /\
    (!a op v. MEM a (FRONT (EL i segs)) /\ a.inst_operands = [op] /\ a.inst_outputs = [v] ==>
       lookup_var v u = eval_operand op st) /\
    sue_result_rel (set (fn_ir_vars fn)) (step_inst fuel ctx inst st) (step_inst fuel ctx j u)
Proof
  strip_tac >> drule sue_block_segs_shape >> strip_tac >>
  `i < LENGTH segs` by simp[] >>
  `sue_block_seg_rel (dfg_build_function fn) supply fn' inst (EL i segs) /\
   sue_segment_copies fn supply inst (EL i segs)` by
    (qpat_x_assum `inst = _` SUBST_ALL_TAC >> fs[listTheory.LIST_REL_EL_EQN]) >>
  drule sue_block_seg_shape >> strip_tac >>
  drule_all sue_joined_segment_prefix_step >>
  disch_then (qspecl_then [`fuel`,`ctx`] strip_assume_tac) >>
  `EVERY (\a. a.inst_opcode = ASSIGN) (FRONT (EL i segs))` by
    fs[listTheory.EVERY_MEM] >>
  `DROP (sue_segment_offset segs i) bb'.bb_instructions =
     FRONT (EL i segs) ++ LAST (EL i segs)::FLAT (DROP (SUC i) segs)` by
    (simp[sue_segment_offset_drop] >> metis_tac[listTheory.APPEND_FRONT_LAST, listTheory.APPEND_ASSOC, listTheory.APPEND]) >>
  `tt with vs_inst_idx := sue_segment_offset segs i = tt` by
    simp[venom_state_component_equality] >>
  drule_all sue_exec_block_assign_prefix >> strip_tac >>
  qabbrev_tac `k = sue_segment_offset segs i + LENGTH (FRONT (EL i segs))` >>
  `k < LENGTH bb'.bb_instructions /\ EL k bb'.bb_instructions = LAST (EL i segs)` by
    (qpat_assum `DROP _ bb'.bb_instructions = _ ++ _::_`
       (mp_tac o MATCH_MP sue_drop_prefix_index) >> simp[Abbr `k`]) >>
  `0 < LENGTH (EL i segs)` by (Cases_on `EL i segs` >> fs[]) >>
  `SUC k = sue_segment_offset segs (SUC i)` by
    (simp[Abbr `k`, sue_segment_offset_suc, rich_listTheory.LENGTH_FRONT] >> decide_tac) >>
  qexistsl [`k`,`u with vs_inst_idx := k`,`LAST (EL i segs)`] >>
  simp[Abbr `k`, sue_result_step_indices, lookup_var_def] >>
  rpt conj_tac
  >- (qpat_x_assum `exec_block fuel ctx bb' (tt with vs_inst_idx := _) = _` mp_tac >> simp[])
  >- (qpat_x_assum `sue_state_rel _ st u` mp_tac >> simp[sue_state_rel_def]) >>
  fs[lookup_var_def] >> metis_tac[]
QED

Definition sue_block_exit_values_def:
  sue_block_exit_values bb segs v v' <=>
    v.vs_prev_bb = SOME bb.bb_label /\
    v'.vs_prev_bb = SOME bb.bb_label /\
    (!a w dst. MEM a (FRONT (LAST segs)) /\
      a.inst_operands = [Var w] /\ a.inst_outputs = [dst] ==>
      lookup_var dst v' = lookup_var w v)
End

Theorem sue_exec_block_supply_sim:
  !i s t.
  wf_ssa fn /\ fn_inst_wf fn /\ wf_function fn /\ MEM bb fn.fn_blocks /\
  bb.bb_label = s.vs_current_bb /\ fn_reachable fn s.vs_current_bb /\
  EVERY (\inst. inst.inst_opcode <> ALLOCA) (fn_insts fn) /\
  ir_supply_covers_fn supply fn /\
  LIST_REL (sue_block_seg_rel (dfg_build_function fn) supply fn') bb.bb_instructions segs /\
  LIST_REL (sue_segment_copies fn supply) bb.bb_instructions segs /\
  bb' = bb with bb_instructions := FLAT segs /\
  phi_prefix_length bb.bb_instructions <= i /\ i <= LENGTH bb.bb_instructions /\
  s.vs_inst_idx = i /\ t.vs_inst_idx = sue_segment_offset segs i /\
  sue_boundary_defined fn bb i s /\ sue_state_rel (set (fn_ir_vars fn)) s t ==>
  sue_result_rel (set (fn_ir_vars fn))
    (exec_block fuel ctx bb s) (exec_block fuel ctx bb' t) /\
  (!v v'. exec_block fuel ctx bb s = OK v /\ exec_block fuel ctx bb' t = OK v' ==>
    sue_block_exit_values bb segs v v')
Proof
  measureInduct_on `LENGTH bb.bb_instructions - i` >> rpt gen_tac >> strip_tac >>
  Cases_on `i = LENGTH bb.bb_instructions`
  >- (`LENGTH segs = LENGTH bb.bb_instructions` by metis_tac[sue_block_segs_shape] >>
      `sue_segment_offset segs i = LENGTH (FLAT segs)` by metis_tac[sue_segment_offset_end] >>
      gvs[] >>
      pure_once_rewrite_tac[exec_block_def] >>
      simp[get_instruction_def, sue_result_rel_def, lift_result_def]) >>
  `i < LENGTH bb.bb_instructions` by decide_tac >>
  `bb_well_formed bb` by metis_tac[wf_function_def] >>
  `EVERY inst_wf bb.bb_instructions` by
    (fs[fn_inst_wf_def, listTheory.EVERY_MEM] >> metis_tac[]) >>
  `inst_wf (EL i bb.bb_instructions)` by metis_tac[listTheory.EVERY_EL] >>
  `!v. MEM (Var v) (EL i bb.bb_instructions).inst_operands ==>
       v IN set (fn_ir_vars fn)` by metis_tac[sue_original_operand_covered, listTheory.MEM_EL] >>
  `(EL i bb.bb_instructions).inst_opcode <> PHI` by metis_tac[sue_phi_suffix_nonphi] >>
  `!v. MEM (Var v) (EL i bb.bb_instructions).inst_operands ==> v IN FDOM s.vs_vars` by
    metis_tac[sue_boundary_operand_defined] >>
  `MEM (EL i bb.bb_instructions) (fn_insts fn)` by
    (`!bbs. MEM bb bbs ==> MEM (EL i bb.bb_instructions) (fn_insts_blocks bbs)` by
       (Induct >> simp[fn_insts_blocks_def] >> metis_tac[listTheory.MEM_EL]) >>
     simp[fn_insts_def]) >>
  `(EL i bb.bb_instructions).inst_opcode <> ALLOCA` by
    (qpat_x_assum `EVERY (\inst. inst.inst_opcode <> ALLOCA) _` mp_tac >>
     simp[listTheory.EVERY_MEM] >> disch_then drule >> simp[]) >>
  `~is_alloca_op (EL i bb.bb_instructions).inst_opcode` by
    (qpat_x_assum `(EL i bb.bb_instructions).inst_opcode <> ALLOCA` mp_tac >>
     Cases_on `(EL i bb.bb_instructions).inst_opcode` >> simp[is_alloca_op_def]) >>
  `?k u inst'.
    exec_block fuel ctx bb' t = exec_block fuel ctx bb' u /\
    u.vs_inst_idx = k /\ k < LENGTH bb'.bb_instructions /\
    EL k bb'.bb_instructions = inst' /\
    inst' = LAST (EL i segs) /\ inst'.inst_opcode = (EL i bb.bb_instructions).inst_opcode /\
    SUC k = sue_segment_offset segs (SUC i) /\
    sue_state_rel (set (fn_ir_vars fn)) s u /\
    (!a op v. MEM a (FRONT (EL i segs)) /\ a.inst_operands = [op] /\ a.inst_outputs = [v] ==>
        lookup_var v u = eval_operand op s) /\
    sue_result_rel (set (fn_ir_vars fn))
      (step_inst fuel ctx (EL i bb.bb_instructions) s) (step_inst fuel ctx inst' u)` by
    (irule sue_joined_segment_indexed_step >> simp[] >> metis_tac[]) >>
  qpat_x_assum `exec_block fuel ctx bb' t = _` SUBST1_TAC >>
  `get_instruction bb s.vs_inst_idx = SOME (EL i bb.bb_instructions)` by
    simp[get_instruction_def] >>
  `get_instruction bb' u.vs_inst_idx = SOME inst'` by
    gvs[get_instruction_def] >>
  pure_once_rewrite_tac[exec_block_def] >>
  qpat_x_assum `get_instruction bb _ = _` (fn th => rewrite_tac[th]) >>
  qpat_x_assum `get_instruction bb' _ = _` (fn th => rewrite_tac[th]) >>
  Cases_on `step_inst fuel ctx (EL i bb.bb_instructions) s` >>
  Cases_on `step_inst fuel ctx inst' u` >>
  fs[sue_result_rel_def, lift_result_def] >>
  rename1 `sue_state_rel (set (fn_ir_vars fn)) v v'` >>
  Cases_on `is_terminator (EL i bb.bb_instructions).inst_opcode`
  >- (`v.vs_halted = v'.vs_halted` by
        (fs[sue_state_rel_def] >>
         qpat_x_assum `execution_frame v = _` mp_tac >>
         simp[execution_frame_def, venom_state_component_equality]) >>
      Cases_on `v'.vs_halted`
      >- fs[lift_result_def, sue_term_rel_def, sue_state_rel_def] >>
      fs[lift_result_def] >>
      `is_terminator inst'.inst_opcode` by metis_tac[] >>
      `i = PRE (LENGTH bb.bb_instructions)` by metis_tac[bb_well_formed_def] >>
      `LAST segs = EL i segs` by
        (drule sue_block_segs_shape >> strip_tac >>
         `segs <> []` by (Cases_on `segs` >> fs[]) >> simp[listTheory.LAST_EL]) >>
      `u.vs_current_bb = s.vs_current_bb` by fs[sue_state_rel_def] >>
      `(EL i bb.bb_instructions).inst_opcode <> INVOKE /\ inst'.inst_opcode <> INVOKE` by
        (conj_tac >> strip_tac >> gvs[is_terminator_def]) >>
      simp[sue_block_exit_values_def] >> rpt conj_tac
      >- metis_tac[step_inst_non_invoke, step_inst_base_term_prev_bb]
      >- metis_tac[step_inst_non_invoke, step_inst_base_term_prev_bb] >>
      rpt strip_tac >>
      `lookup_var dst v' = lookup_var dst u` by
        (irule step_terminator_preserves_vars >> qexistsl [`ctx`,`fuel`,`inst'`] >> simp[]) >>
      `lookup_var w v = lookup_var w s` by
        (irule step_terminator_preserves_vars >>
         qexistsl [`ctx`,`fuel`,`EL i bb.bb_instructions`] >> metis_tac[]) >>
      simp[] >> qpat_x_assum `!a op v. _ ==> lookup_var v u = _`
        (qspecl_then [`a`,`Var w`,`dst`] mp_tac) >> simp[eval_operand_def]) >>
  simp[] >>
  `v.vs_current_bb = s.vs_current_bb` by
    metis_tac[venomInstPropsTheory.step_preserves_control_flow] >>
  `sue_boundary_defined fn bb (SUC i) (v with vs_inst_idx := SUC i)` by
    (irule sue_boundary_defined_step >> simp[] >> metis_tac[]) >>
  first_x_assum (qspec_then `SUC i` mp_tac) >>
  impl_tac >- decide_tac >>
  disch_then (qspecl_then [`v with vs_inst_idx := SUC i`,
    `v' with vs_inst_idx := sue_segment_offset segs (SUC i)`] mp_tac) >>
  simp[]
QED

Theorem sue_phi_lookup_rel[local]:
  !xs ys. LIST_REL (\(k,w) (l,v). l = k /\
     (v = w \/ ?a. sue_join_edge_placed fn m k a /\ a.inst_opcode = ASSIGN /\
          a.inst_operands = [Var w] /\ a.inst_outputs = [v])) xs ys ==>
    OPTREL (\w v. v = w \/ ?a. sue_join_edge_placed fn m lbl a /\
       a.inst_opcode = ASSIGN /\ a.inst_operands = [Var w] /\ a.inst_outputs = [v])
      (ALOOKUP xs lbl) (ALOOKUP ys lbl)
Proof
  Induct >> simp[] >> qx_gen_tac `left` >> Cases_on `ys` >> simp[] >>
  PairCases_on `left` >> PairCases_on `h` >>
  simp[alistTheory.ALOOKUP_def] >> strip_tac >> gvs[] >> IF_CASES_TAC >> gvs[] >>
  disj2_tac >> qexists_tac `a` >> simp[]
QED

Theorem sue_join_alignment_eval:
  sue_join_phi_alignment fn m inst.inst_operands ops /\
  phi_well_formed inst.inst_operands /\
  v.vs_prev_bb = SOME l /\ v'.vs_prev_bb = SOME l /\
  (!w. MEM (l,w) (phi_pairs inst.inst_operands) ==> lookup_var w v' = lookup_var w v) /\
  (!a w dst. sue_join_edge_placed fn m l a /\ a.inst_operands = [Var w] /\
    a.inst_outputs = [dst] ==> lookup_var dst v' = lookup_var w v) ==>
  eval_one_phi v inst = eval_one_phi v' (inst with inst_operands := ops)
Proof
  strip_tac >> fs[sue_join_phi_alignment_def] >>
  Cases_on `inst.inst_outputs` >> simp[eval_one_phi_def] >>
  rename1 `inst.inst_outputs = out::rest` >> Cases_on `rest` >> simp[] >>
  simp[cfgNormBaseTheory.resolve_phi_phi_pairs] >>
  drule sue_phi_lookup_rel >> disch_then (qspec_then `l` mp_tac) >>
  Cases_on `ALOOKUP (phi_pairs inst.inst_operands) l` >>
  Cases_on `ALOOKUP (phi_pairs ops) l` >> simp[eval_operand_def] >>
  metis_tac[alistTheory.ALOOKUP_MEM]
QED

Definition sue_function_phi_ready_def:
  sue_function_phi_ready fn supply st tt <=>
    !bb segs. lookup_block st.vs_current_bb fn.fn_blocks = SOME bb /\
              sue_exec_split fn supply bb segs /\
              LENGTH bb.bb_instructions = LENGTH segs ==>
      sue_phi_values_agree st tt bb.bb_instructions segs
End

Theorem sue_function_phi_ready_no_prev:
  st.vs_prev_bb = NONE /\ tt.vs_prev_bb = NONE ==>
  sue_function_phi_ready fn supply st tt
Proof
  simp[sue_function_phi_ready_def, sue_phi_values_agree_no_prev]
QED

Theorem sue_exit_copy_value[local]:
  lookup_block bb.bb_label fn.fn_blocks = SOME bb /\ bb.bb_instructions <> [] /\
  sue_block_exit_values bb (MAP (sue_join_segment m) bb.bb_instructions) v v' /\
  sue_join_edge_placed fn m bb.bb_label a /\
  a.inst_operands = [Var w] /\ a.inst_outputs = [dst] ==>
  lookup_var dst v' = lookup_var w v
Proof
  rw[sue_block_exit_values_def, sue_join_edge_placed_def] >> gvs[] >>
  first_x_assum (qspecl_then [`a`,`w`,`dst`] mp_tac) >> simp[]
QED

Theorem sue_block_exit_phi_ready:
  wf_ssa fn /\ fn_inst_wf fn /\ wf_function fn /\
  lookup_block bb.bb_label fn.fn_blocks = SOME bb /\
  sue_exec_split fn supply bb segs /\ sue_block_exit_values bb segs v v' /\
  sue_state_rel (set (fn_ir_vars fn)) v v' ==>
  sue_function_phi_ready fn supply v v'
Proof
  strip_tac >> simp[sue_function_phi_ready_def, sue_phi_values_agree_def,
                    listTheory.LIST_REL_EL_EQN] >>
  rpt strip_tac >> rename1 `(EL i next.bb_instructions).inst_opcode = PHI` >>
  `i < LENGTH next.bb_instructions` by decide_tac >>
  qabbrev_tac `p = EL i next.bb_instructions` >>
  `MEM p (fn_insts fn)` by
    (irule fragExecTheory.lookup_block_fn_insts >>
     goal_assum (drule_at Any) >> simp[Abbr `p`, listTheory.EL_MEM]) >>
  `~EVERY (\j. j.inst_opcode <> PHI) (fn_insts fn)` by
    (simp[listTheory.NOT_EVERY,listTheory.EXISTS_MEM] >> qexists_tac `p` >> simp[]) >>
  `bb.bb_instructions <> []` by
    metis_tac[lookup_block_MEM,wf_function_def,bb_well_formed_def] >>
  Cases_on `sue_join_fold fn supply` >> rename1 `sue_join_fold fn supply = (g,rest)` >>
  PairCases_on `rest` >> rename1 `sue_join_fold fn supply = (g,m,s')` >>
  fs[sue_exec_split_def] >>
  drule_all sue_join_fold_phi_edge_copy >> strip_tac >>
  `phi_well_formed p.inst_operands` by metis_tac[sue_fn_inst_wf_phi] >>
  `EL i (MAP (sue_join_segment m) next.bb_instructions) =
     sue_join_segment m p` by simp[listTheory.EL_MAP, Abbr `p`] >>
  simp[] >>
  irule sue_join_alignment_eval >> simp[] >>
  qexistsl [`fn`,`bb.bb_label`,`m`] >> simp[] >>
  conj_tac >- metis_tac[sue_exit_copy_value] >>
  conj_tac
  >- (rpt strip_tac >>
      `def_available_at fn bb NONE w` by
        metis_tac[sue_phi_source_available,wf_ssa_def] >>
      drule sue_available_covered >> simp[sue_state_rel_def,lookup_var_def] >>
      fs[sue_state_rel_def] >> metis_tac[]) >>
  fs[sue_block_exit_values_def]
QED

Theorem sue_run_blocks_supply_sim:
  !fuel st tt.
  wf_ssa fn /\ fn_inst_wf fn /\ wf_function fn /\
  EVERY (\inst. inst.inst_opcode <> ALLOCA) (fn_insts fn) /\
  ir_supply_covers_fn supply fn /\ ir_supply_inst_ok supply /\
  sue_expand_function_supply supply fn = (fn',supply') /\
  fn_reachable fn st.vs_current_bb /\ strict_dom_vars_defined fn st /\
  sue_state_rel (set (fn_ir_vars fn)) st tt /\
  sue_function_phi_ready fn supply st tt ==>
  sue_result_rel (set (fn_ir_vars fn)) (run_blocks fuel ctx fn st)
    (run_blocks fuel ctx fn' tt)
Proof
  Induct >> rpt gen_tac >> strip_tac
  >- (pure_once_rewrite_tac[run_blocks_def] >>
      simp[sue_result_rel_def, lift_result_def]) >>
  `tt.vs_current_bb = st.vs_current_bb` by fs[sue_state_rel_def] >>
  Cases_on `lookup_block st.vs_current_bb fn.fn_blocks`
  >- suspend "missing" >>
  rename1 `lookup_block st.vs_current_bb fn.fn_blocks = SOME bb` >>
  drule_all sue_function_exec_segments >> strip_tac >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = st.vs_current_bb` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `sue_phi_values_agree st tt bb.bb_instructions segs` by
    (fs[sue_function_phi_ready_def] >>
     first_x_assum irule >> fs[listTheory.LIST_REL_EL_EQN]) >>
  `sue_result_rel (set (fn_ir_vars fn))
     (eval_phis st bb.bb_instructions) (eval_phis tt (FLAT segs))` by
    (irule sue_joined_phi_entry >> simp[] >>
     qexistsl [`dfg_build_function fn`, `fn'`, `supply`] >> simp[]) >>
  suspend "phis"
QED

Resume sue_run_blocks_supply_sim[missing]:
  `lookup_block st.vs_current_bb fn'.fn_blocks = NONE` by
    (drule sue_expand_function_supply_labels >>
     fs[cfgTransformPropsTheory.lookup_block_NONE]) >>
  pure_once_rewrite_tac[run_blocks_def] >>
  simp[sue_result_rel_def, lift_result_def]
QED

Resume sue_run_blocks_supply_sim[phis]:
  drule sue_block_segs_phi_prefix >> strip_tac >>
  `sue_segment_offset segs (phi_prefix_length bb.bb_instructions) =
    phi_prefix_length bb.bb_instructions` by simp[sue_segment_offset_def] >>
  pure_once_rewrite_tac[run_blocks_def] >> simp[] >>
  qspecl_then [`bb.bb_instructions`, `st`] strip_assume_tac sue_eval_phis_shape >>
  Cases_on `eval_phis tt (FLAT segs)` >>
  gvs[sue_result_rel_def, lift_result_def] >>
  suspend "block"

QED

Resume sue_run_blocks_supply_sim[block]:
  `sue_boundary_defined fn bb (phi_prefix_length bb.bb_instructions)
    (u with vs_inst_idx := phi_prefix_length bb.bb_instructions)` by
    metis_tac[sue_boundary_defined_phis] >>
  `u.vs_current_bb = st.vs_current_bb` by
    metis_tac[eval_phis_preserves_current_bb] >>
  `sue_result_rel (set (fn_ir_vars fn))
    (exec_block fuel ctx bb (u with vs_inst_idx := phi_prefix_length bb.bb_instructions))
    (exec_block fuel ctx (bb with bb_instructions := FLAT segs)
      (v with vs_inst_idx := phi_prefix_length bb.bb_instructions)) /\
    (!x y. exec_block fuel ctx bb
        (u with vs_inst_idx := phi_prefix_length bb.bb_instructions) = OK x /\
      exec_block fuel ctx (bb with bb_instructions := FLAT segs)
        (v with vs_inst_idx := phi_prefix_length bb.bb_instructions) = OK y ==>
      sue_block_exit_values bb segs x y)` by
    (irule sue_exec_block_supply_sim >> simp[phi_prefix_length_le] >>
     metis_tac[]) >>
  Cases_on `exec_block fuel ctx bb
    (u with vs_inst_idx := phi_prefix_length bb.bb_instructions)` >>
  Cases_on `exec_block fuel ctx (bb with bb_instructions := FLAT segs)
    (v with vs_inst_idx := phi_prefix_length bb.bb_instructions)` >>
  gvs[sue_result_rel_def, lift_result_def] >>
  suspend "exit"
QED

Resume sue_run_blocks_supply_sim[exit]:
  `v'.vs_halted = v''.vs_halted` by
    (fs[sue_state_rel_def] >>
     qpat_x_assum `execution_frame v' = _` mp_tac >>
     simp[execution_frame_def, venom_state_component_equality]) >>
  Cases_on `v'.vs_halted`
  >- fs[lift_result_def, sue_term_rel_def, sue_state_rel_def] >>
  fs[] >> first_x_assum irule >> simp[] >>
  `fn_reachable fn v'.vs_current_bb /\ strict_dom_vars_defined fn v'` by
    (irule sue_exec_block_defined_exit >> simp[] >>
     qexistsl [`bb`, `ctx`, `fuel`,
       `u with vs_inst_idx := phi_prefix_length bb.bb_instructions`] >>
     simp[phi_prefix_length_le]) >>
  simp[] >> irule sue_block_exit_phi_ready >> simp[] >>
  qexistsl [`bb`, `segs`] >> simp[]
QED

Finalise sue_run_blocks_supply_sim


Definition sue_idx0_def:
  sue_idx0 st = st with vs_inst_idx := 0
End

Theorem sue_idx0_update[simp]:
  sue_idx0 (st with vs_inst_idx := k) = sue_idx0 st
Proof
  simp[sue_idx0_def]
QED

Theorem sue_assign_step_fuel:
  a.inst_opcode = ASSIGN ==>
  step_inst fuel ctx a t = step_inst 0 ctx a t
Proof
  strip_tac >> simp[Once step_inst_def] >>
  simp[Once step_inst_def] >> simp[step_inst_base_def]
QED

Theorem sue_assign_step_normalized:
  a.inst_opcode = ASSIGN /\ step_inst fuel ctx a t = OK v ==>
  step_inst 0 ctx a (sue_idx0 t) = OK (sue_idx0 v)
Proof
  strip_tac >> simp[sue_idx0_def, sue_assign_step_idx] >>
  drule sue_assign_step_fuel >> disch_then (qspecl_then [`t`, `fuel`, `ctx`] assume_tac) >>
  gvs[exec_result_map_def]
QED

Theorem sue_assign_prefix_advance:
  EVERY (\a. a.inst_opcode = ASSIGN) assigns /\ j < LENGTH assigns /\
  b.vs_inst_idx = 0 /\
  run_insts 0 ctx (TAKE j assigns) b = OK (sue_idx0 t) /\
  step_inst fuel ctx (EL j assigns) t = OK v ==>
  run_insts 0 ctx (TAKE (SUC j) assigns) b =
    OK (sue_idx0 (v with vs_inst_idx := SUC t.vs_inst_idx))
Proof
  strip_tac >>
  ` (EL j assigns).inst_opcode = ASSIGN` by
    fs[listTheory.EVERY_EL] >>
  drule_all sue_assign_step_normalized >> strip_tac >>
  simp[rich_listTheory.TAKE_SUC_BY_TAKE, listTheory.SNOC_APPEND,
       analysisSimProofsBaseTheory.run_insts_append,
       analysisSimProofsBaseTheory.run_insts_singleton]
QED

Theorem sue_assign_prefix_empty:
  b.vs_inst_idx = 0 ==>
  run_insts 0 ctx (TAKE 0 assigns) b = OK (sue_idx0 b)
Proof
  simp[run_insts_def, sue_idx0_def, venom_state_component_equality]
QED

Theorem sue_assign_prefix_complete:
  run_insts 0 ctx (TAKE (LENGTH assigns) assigns) b = OK (sue_idx0 t) <=>
  run_insts 0 ctx assigns b = OK (sue_idx0 t)
Proof
  simp[]
QED

Theorem sue_state_rel_idx0[simp]:
  sue_state_rel protected st (sue_idx0 tt) <=> sue_state_rel protected st tt
Proof
  simp[sue_idx0_def, sue_state_rel_def, execution_frame_def]
QED

Theorem sue_eval_operand_idx0[simp]:
  eval_operand op (sue_idx0 t) = eval_operand op t
Proof
  Cases_on `op` >> simp[sue_idx0_def, eval_operand_def, lookup_var_def]
QED

Theorem sue_assign_prefix_normalized_rel:
  EVERY (\a. a.inst_opcode = ASSIGN /\
             EVERY (\v. ~(v IN protected)) a.inst_outputs) assigns /\
  sue_state_rel protected st b /\
  run_insts 0 ctx (TAKE j assigns) b = OK (sue_idx0 t) ==>
  sue_state_rel protected st t
Proof
  strip_tac >>
  `sue_state_rel protected st (sue_idx0 t)` suffices_by simp[] >>
  irule sue_assign_prefix_rel >> goal_assum (drule_at Any) >>
  simp[] >> irule rich_listTheory.EVERY_TAKE >> simp[]
QED

Theorem sue_expand_ops_supply_normalized_eval:
  ir_supply_inst_ok s /\ ops = DROP k inst.inst_operands /\
  sue_expand_ops_supply dfg inst s ops k = (assigns,new_ops,s') /\
  protected SUBSET set s.irs_used_vars /\
  (!v. MEM (Var v) ops ==> v IN protected) /\
  sue_state_rel protected st b /\
  run_insts 0 ctx assigns b = OK (sue_idx0 t) ==>
  LIST_REL (\op newop. eval_operand newop t = eval_operand op st) ops new_ops
Proof
  strip_tac >> drule_all sue_expand_ops_supply_eval >> simp[]
QED

Theorem sue_function_lookup_ready_back:
  wf_function fn /\ fn_inst_wf fn /\
  sue_expand_function_supply supply fn = (fn',supply') /\
  ir_supply_inst_ok supply /\ ir_supply_covers_fn supply fn /\
  lookup_block lbl fn'.fn_blocks = SOME bb' ==>
  ?bb segs. lookup_block lbl fn.fn_blocks = SOME bb /\
    bb' = bb with bb_instructions := FLAT segs /\
    LIST_REL (sue_block_seg_rel (dfg_build_function fn) supply fn')
      bb.bb_instructions segs
Proof
  strip_tac >>
  `?bb. lookup_block lbl fn.fn_blocks = SOME bb` by
    (Cases_on `lookup_block lbl fn.fn_blocks` >> simp[] >>
     `lookup_block lbl fn'.fn_blocks = NONE` by
       (drule sue_expand_function_supply_labels >>
        fs[cfgTransformPropsTheory.lookup_block_NONE]) >> gvs[]) >>
  drule_all sue_function_lookup_ready >> strip_tac >>
  qexistsl [`bb`, `segs`] >> gvs[]
QED

(* A successful completed copy prefix is enough for final-step simulation;
   no separate operand-definedness premise is needed here. *)
Theorem sue_expand_inst_supply_final_step:
  ir_supply_inst_ok supply /\
  sue_expand_inst_supply dfg supply inst = (segment,supply') /\
  P SUBSET set supply.irs_used_vars /\
  (!x. MEM (Var x) inst.inst_operands ==> x IN P) /\
  inst_wf inst /\ ~is_alloca_op inst.inst_opcode /\
  sue_state_rel P s b /\
  run_insts 0 ctx (BUTLAST segment) b = OK (sue_idx0 t) ==>
  sue_result_rel P (step_inst fuel ctx inst s)
    (step_inst fuel ctx (LAST segment) t)
Proof
  strip_tac >> Cases_on `sue_should_skip inst.inst_opcode`
  >- (drule_all sue_expand_inst_supply_skip >> strip_tac >>
      gvs[analysisSimDefsTheory.run_insts_def] >>
      irule sue_step_inst_preserves >> fs[]) >>
  qabbrev_tac `stored = python_stack_operands inst.inst_opcode inst.inst_operands` >>
  qabbrev_tac `ist = inst with inst_operands := stored` >>
  Cases_on `sue_expand_ops_supply dfg ist supply stored 0` >> PairCases_on `r` >>
  rename1 `sue_expand_ops_supply dfg ist supply stored 0 = (assigns,ops,t1)` >>
  `stored = DROP 0 ist.inst_operands` by simp[Abbr `ist`] >>
  `!v. MEM (Var v) stored ==> v IN P` by simp[Abbr `stored`] >>
  `segment = assigns ++ [inst with inst_operands := python_stack_operands inst.inst_opcode ops]` by
    fs[sue_expand_inst_supply_def, Abbr `ist`, Abbr `stored`] >>
  `run_insts 0 ctx assigns b = OK (sue_idx0 t)` by fs[rich_listTheory.FRONT_APPEND_NOT_NIL] >>
  drule_all sue_expand_ops_supply_normalized_eval >> strip_tac >>
  `LIST_REL (\op nop. eval_operand nop t = eval_operand op s)
     inst.inst_operands (LAST segment).inst_operands` by
    (`LENGTH ops = LENGTH inst.inst_operands` by
       (drule sue_expand_ops_supply_length >> simp[Abbr `stored`]) >>
     qpat_x_assum `LIST_REL _ stored ops` mp_tac >>
     simp[Abbr `stored`, sue_stack_operands_rel]) >>
  `sue_state_rel P s t` by
    (`sue_state_rel P s (sue_idx0 t)` suffices_by simp[] >>
     irule sue_assign_prefix_rel >> goal_assum (drule_at Any) >> simp[] >>
     drule sue_expand_ops_supply_prefix >>
     fs[listTheory.EVERY_MEM, listTheory.MEM_FLAT,
        listTheory.MEM_MAP, pred_setTheory.SUBSET_DEF] >> metis_tac[]) >>
  irule sue_expand_inst_supply_step_values >> simp[] >>
  qexistsl [`dfg`,`supply`,`supply'`] >> simp[]
QED

Theorem sue_assign_shape_wf:
  a.inst_opcode = ASSIGN /\ a.inst_operands = [op] /\ a.inst_outputs = [v] /\
  ((?w. op = Var w) \/ (?w. op = Lit w)) ==> inst_wf a
Proof
  rw[inst_wf_def]
QED

Theorem sue_expand_ops_supply_copies_wf:
  sue_expand_ops_supply dfg inst s ops k = (assigns,new_ops,s') ==>
  EVERY inst_wf assigns
Proof
  qid_spec_tac `s'` >> qid_spec_tac `new_ops` >> qid_spec_tac `assigns` >>
  qid_spec_tac `k` >> qid_spec_tac `s` >> Induct_on `ops`
  >- simp[sue_expand_ops_supply_def] >>
  rpt gen_tac >> simp[Once sue_expand_ops_supply_def] >>
  Cases_on `sue_needs_assign dfg inst k` >> simp[]
  >- (Cases_on `sue_alloc_assign_supply s h` >> PairCases_on `r` >>
      rename1 `sue_alloc_assign_supply s h = (copy,next,s1)` >>
      Cases_on `sue_expand_ops_supply dfg inst s1 ops (k + 1)` >> PairCases_on `r` >>
      first_x_assum drule >>
      drule singleUseExpansionOperandSyntaxTheory.sue_alloc_assign_supply_payload >>
      simp[inst_wf_def] >> rpt strip_tac >> gvs[inst_wf_def]) >>
  Cases_on `sue_expand_ops_supply dfg inst s ops (k + 1)` >> PairCases_on `r` >>
  first_x_assum (drule_then assume_tac) >> strip_tac >> gvs[]
QED

(* Unlike parser-significant counts, ALLOCA's literal is copied.  Consumers
   must retain their no-ALLOCA premise. *)
Theorem sue_inst_wf_from_operand_shape:
  inst_wf inst /\ inst.inst_opcode <> ALLOCA /\
  inst.inst_opcode <> DRET /\ ~sue_should_skip inst.inst_opcode /\
  LENGTH new_ops = LENGTH inst.inst_operands /\
  MAP sue_operand_label new_ops = MAP sue_operand_label inst.inst_operands /\
  (!h ts. inst.inst_opcode = LOG /\ inst.inst_operands = h::ts ==>
      ?ts'. new_ops = h::ts') ==>
  inst_wf (inst with inst_operands := new_ops)
Proof
  strip_tac >>
  fs[sue_should_skip_def, is_param_opcode_def] >>
  qpat_x_assum `inst_wf inst` mp_tac >>
  simp[inst_wf_def] >>
  Cases_on `inst.inst_opcode` >>
  simp[] >> rpt strip_tac >> gvs[is_param_opcode_def]
  >- (Cases_on `x0` >> gvs[sue_operand_label_def])
  >- (Cases_on `new_ops` >> gvs[] >>
      rename1 `MAP sue_operand_label tail = [_; _]` >>
      Cases_on `tail` >> gvs[] >>
      rename1 `sue_operand_label op1 = sue_operand_label (Label l1)` >>
      Cases_on `op1` >> gvs[sue_operand_label_def] >>
      gvs[AllCaseEqs()])
  >- (Cases_on `new_ops` >> gvs[] >>
      gvs[GSYM sue_operand_label_get_label] >>
      `EVERY IS_SOME (MAP sue_operand_label label_ops)` by
        gvs[listTheory.EVERY_MAP, combinTheory.o_DEF] >>
      metis_tac[listTheory.EVERY_MAP, combinTheory.o_DEF])
  >- (Cases_on `new_ops` >> gvs[] >>
      rename1 `sue_operand_label op = sue_operand_label (Label lbl)` >>
      Cases_on `op` >> gvs[sue_operand_label_def]) >>
  `?rest'. new_ops = Lit tc::rest'` by
    metis_tac[] >>
  gvs[]
QED

Theorem sue_expand_ops_supply_inst_wf:
  inst_wf inst /\ inst.inst_opcode <> ALLOCA /\
  inst.inst_opcode <> DRET /\ ~sue_should_skip inst.inst_opcode /\
  sue_expand_ops_supply dfg inst s inst.inst_operands 0 = (assigns,new_ops,s') ==>
  inst_wf (inst with inst_operands := new_ops)
Proof
  strip_tac >> drule sue_expand_ops_supply_length >> strip_tac >>
  `MAP sue_operand_label new_ops = MAP sue_operand_label inst.inst_operands` by
    (irule sue_expand_ops_supply_operand_labels >> goal_assum (drule_at Any) >> simp[]) >>
  irule sue_inst_wf_from_operand_shape >> simp[] >> rpt strip_tac >>
  metis_tac[sue_expand_ops_supply_structural_head]
QED

Theorem sue_expand_inst_supply_inst_wf:
  inst_wf inst /\ inst.inst_opcode <> ALLOCA /\
  inst.inst_opcode <> DRET /\
  sue_expand_inst_supply dfg s inst = (out,s') ==>
  EVERY inst_wf out
Proof
  strip_tac >> Cases_on `sue_should_skip inst.inst_opcode`
  >- gvs[sue_expand_inst_supply_def] >>
  drule_then strip_assume_tac singleUseExpansionOperandSyntaxTheory.sue_expand_inst_supply_syntax >>
  simp[] >> conj_tac
  >- (fs[listTheory.EVERY_MEM] >> metis_tac[sue_assign_shape_wf]) >>
  irule sue_inst_wf_from_operand_shape >> simp[] >>
  drule sue_expand_inst_supply_labels >> simp[] >> strip_tac >>
  reverse conj_tac >- fs[listTheory.LIST_REL_EL_EQN] >>
  rpt strip_tac >>
  `?rest. (LAST out).inst_operands = h::rest` by
    (irule sue_expand_inst_supply_structural_head >> simp[] >>
     metis_tac[]) >> gvs[]
QED

Theorem sue_expand_insts_supply_inst_wf:
  !insts s outs s'.
    EVERY (\i. inst_wf i /\ i.inst_opcode <> ALLOCA /\
               i.inst_opcode <> DRET) insts /\
    sue_expand_insts_supply dfg s insts = (outs,s') ==>
    EVERY inst_wf outs
Proof
  Induct_on `insts` >> rpt strip_tac
  >- gvs[sue_expand_insts_supply_def] >>
  Cases_on `sue_expand_inst_supply dfg s h` >>
  Cases_on `sue_expand_insts_supply dfg r insts` >>
  gvs[sue_expand_insts_supply_def] >>
  metis_tac[sue_expand_inst_supply_inst_wf]
QED

Theorem sue_expand_blocks_supply_inst_wf:
  !bbs s bbs' s'.
    EVERY (\bb. EVERY (\i. inst_wf i /\ i.inst_opcode <> ALLOCA /\
                          i.inst_opcode <> DRET) bb.bb_instructions) bbs /\
    sue_expand_blocks_supply dfg s bbs = (bbs',s') ==>
    EVERY (\bb. EVERY inst_wf bb.bb_instructions) bbs'
Proof
  Induct_on `bbs` >> rpt strip_tac
  >- gvs[sue_expand_blocks_supply_def] >>
  Cases_on `sue_expand_block_supply dfg s h` >>
  Cases_on `sue_expand_blocks_supply dfg r bbs` >>
  gvs[sue_expand_blocks_supply_def] >> conj_tac
  >- (Cases_on `sue_expand_insts_supply dfg s h.bb_instructions` >>
      gvs[sue_expand_block_supply_def] >>
      metis_tac[sue_expand_insts_supply_inst_wf]) >>
  metis_tac[]
QED

Theorem sue_expand_inst_supply_opcodes:
  P ASSIGN /\ P inst.inst_opcode /\
  sue_expand_inst_supply dfg s inst = (out,s') ==>
  EVERY (\i. P i.inst_opcode) out
Proof
  strip_tac >>
  drule_then strip_assume_tac singleUseExpansionOperandSyntaxTheory.sue_expand_inst_supply_syntax >>
  simp[] >> fs[listTheory.EVERY_MEM] >> metis_tac[]
QED

Theorem sue_expand_insts_supply_opcodes:
  !insts s outs s'.
    P ASSIGN /\ EVERY (\i. P i.inst_opcode) insts /\
    sue_expand_insts_supply dfg s insts = (outs,s') ==>
    EVERY (\i. P i.inst_opcode) outs
Proof
  Induct_on `insts` >> rpt strip_tac
  >- gvs[sue_expand_insts_supply_def] >>
  Cases_on `sue_expand_inst_supply dfg s h` >>
  Cases_on `sue_expand_insts_supply dfg r insts` >>
  gvs[sue_expand_insts_supply_def] >>
  metis_tac[sue_expand_inst_supply_opcodes]
QED

Theorem sue_expand_block_supply_opcodes:
  P ASSIGN /\ EVERY (\i. P i.inst_opcode) bb.bb_instructions /\
  sue_expand_block_supply dfg s bb = (bb',s') ==>
  EVERY (\i. P i.inst_opcode) bb'.bb_instructions
Proof
  strip_tac >>
  Cases_on `sue_expand_insts_supply dfg s bb.bb_instructions` >>
  gvs[sue_expand_block_supply_def] >>
  metis_tac[sue_expand_insts_supply_opcodes]
QED

Theorem sue_expand_blocks_supply_opcodes:
  !bbs s bbs' s'.
    P ASSIGN /\
    EVERY (\bb. EVERY (\i. P i.inst_opcode) bb.bb_instructions) bbs /\
    sue_expand_blocks_supply dfg s bbs = (bbs',s') ==>
    EVERY (\bb. EVERY (\i. P i.inst_opcode) bb.bb_instructions) bbs'
Proof
  Induct_on `bbs` >> rpt strip_tac
  >- gvs[sue_expand_blocks_supply_def] >>
  Cases_on `sue_expand_block_supply dfg s h` >>
  Cases_on `sue_expand_blocks_supply dfg r bbs` >>
  gvs[sue_expand_blocks_supply_def] >>
  metis_tac[sue_expand_block_supply_opcodes]
QED

Theorem sue_expand_function_supply_opcodes:
  P ASSIGN /\ EVERY (\i. P i.inst_opcode) (fn_insts fn) /\
  sue_expand_function_supply s fn = (fn',s') ==>
  EVERY (\i. P i.inst_opcode) (fn_insts fn')
Proof
  strip_tac >> Cases_on `EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn)`
  >- (Cases_on `sue_expand_blocks_supply (dfg_build_function fn) s fn.fn_blocks` >>
      gvs[sue_expand_function_supply_def, fn_insts_def, fn_insts_EVERY_block] >>
      drule_all sue_expand_blocks_supply_opcodes >> simp[]) >>
  Cases_on `sue_join_fold fn s` >> PairCases_on `r` >>
  drule_all sue_expand_function_supply_join >> strip_tac >> gvs[] >>
  simp[fn_insts_def, fn_insts_blocks_flat, listTheory.MAP_MAP_o, combinTheory.o_DEF,
       listTheory.EVERY_MEM,listTheory.MEM_FLAT,listTheory.MEM_MAP] >>
  rpt strip_tac >> gvs[] >>
  fs[listTheory.MEM_FLAT,listTheory.MEM_MAP] >>
  rpt strip_tac >> gvs[] >> rename1 `MEM j bb.bb_instructions` >>
  `MEM j (fn_insts fn)` by metis_tac[venomFnInstsProofsTheory.MEM_fn_insts] >>
  drule_all singleUseExpansionJoinOriginTheory.sue_join_fold_segment_origin >>
  strip_tac >> gvs[]
  >- (fs[listTheory.EVERY_MEM] >> metis_tac[]) >>
  fs[listTheory.EVERY_MEM]
QED

Theorem sue_block_seg_inst_wf:
  inst_wf inst /\ inst.inst_opcode <> ALLOCA /\ inst.inst_opcode <> DRET /\
  sue_block_seg_rel dfg s fn' inst seg ==> EVERY inst_wf seg
Proof
  strip_tac >> Cases_on `inst.inst_opcode = PHI`
  >- (gvs[sue_block_seg_rel_def,inst_wf_def]) >>
  fs[sue_block_seg_rel_def] >> rpt strip_tac >>
  drule_all sue_expand_inst_supply_inst_wf >> strip_tac >>
  `out <> []` by metis_tac[sue_expand_inst_supply_nonempty] >>
  `EVERY inst_wf (FRONT out) /\ inst_wf (LAST out)` by
    (qpat_x_assum `EVERY inst_wf out` mp_tac >>
     `FRONT out ++ [LAST out] = out` by simp[listTheory.APPEND_FRONT_LAST] >>
     pop_assum (fn th => simp[SimpLHS, Once (GSYM th)]) >> simp[]) >>
  fs[listTheory.EVERY_MEM] >> metis_tac[sue_assign_shape_wf]
QED

Theorem sue_expand_function_supply_inst_wf:
  wf_function fn /\ fn_inst_wf fn /\ ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  EVERY (\i. i.inst_opcode <> ALLOCA /\ i.inst_opcode <> DRET) (fn_insts fn) /\
  sue_expand_function_supply s fn = (fn',s') ==>
  fn_inst_wf fn'
Proof
  strip_tac >> simp[fn_inst_wf_def] >> rpt strip_tac >>
  `lookup_block bb.bb_label fn'.fn_blocks = SOME bb` by
    (irule MEM_lookup_block >> simp[] >>
     drule sue_expand_function_supply_labels >> fs[wf_function_def,fn_labels_def]) >>
  drule_all sue_function_lookup_ready_back >> strip_tac >>
  `MEM bb' fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `EVERY (\i. inst_wf i /\ i.inst_opcode <> ALLOCA /\ i.inst_opcode <> DRET)
       bb'.bb_instructions` by
    (fs[fn_inst_wf_def,listTheory.EVERY_MEM] >>
     metis_tac[venomFnInstsProofsTheory.MEM_fn_insts]) >>
  `EVERY (EVERY inst_wf) segs` by
    (qsuff_tac `!xs ys. LIST_REL (sue_block_seg_rel (dfg_build_function fn) s fn') xs ys /\
       EVERY (\i. inst_wf i /\ i.inst_opcode <> ALLOCA /\ i.inst_opcode <> DRET) xs ==>
       EVERY (EVERY inst_wf) ys` >- metis_tac[] >>
     Induct >> Cases_on `ys` >> simp[] >> metis_tac[sue_block_seg_inst_wf]) >>
  gvs[listTheory.MEM_FLAT,listTheory.EVERY_MEM] >> metis_tac[]
QED

Theorem sue_bb_well_formed_cons[local]:
  bb_well_formed (bb with bb_instructions := h::t) <=>
  if t = [] then is_terminator h.inst_opcode
  else ~is_terminator h.inst_opcode /\
       bb_well_formed (bb with bb_instructions := t) /\
       (h.inst_opcode = PHI \/ EVERY (\i. i.inst_opcode <> PHI) t)
Proof
  Cases_on `t = []` >- gvs[bb_well_formed_def] >>
  `LAST (h::t) = LAST t` by (Cases_on `t` >> gvs[]) >>
  simp[bb_well_formed_def] >>
  eq_tac
  >- (rpt disch_tac >> gvs[] >> rpt conj_tac
      >- (rpt strip_tac >>
          qpat_x_assum `!i. _ /\ is_terminator _ ==> _`
            (qspec_then `0` mp_tac) >> simp[] >>
          Cases_on `t` >> gvs[])
      >- (rpt strip_tac >>
          qpat_x_assum `!i. _ /\ is_terminator _ ==> _`
            (qspec_then `SUC i` mp_tac) >> simp[] >> decide_tac)
      >- (rpt strip_tac >>
          first_x_assum (qspecl_then [`SUC i`, `SUC j`] mp_tac) >> simp[])
      >> Cases_on `h.inst_opcode = PHI` >> simp[] >>
      simp[listTheory.EVERY_EL] >> rpt strip_tac >>
      first_x_assum (qspecl_then [`0`, `SUC n`] mp_tac) >> simp[])
  >> rpt disch_tac >> gvs[] >>
  (conj_tac >- (Cases >> simp[] >> metis_tac[])) >>
     qx_gen_tac `a` >> qx_gen_tac `b` >>
     Cases_on `b` >> simp[] >> Cases_on `a` >> simp[] >>
     fs[listTheory.EVERY_EL] >> metis_tac[]
QED

Theorem sue_bb_nonphi_head[local]:
  bb_well_formed (bb with bb_instructions := h::t) /\
  h.inst_opcode <> PHI ==>
  EVERY (\i. i.inst_opcode <> PHI) (h::t)
Proof
  Cases_on `t = []` >> simp[sue_bb_well_formed_cons] >> metis_tac[]
QED

Theorem sue_bb_assign_prefix[local]:
  !assigns. EVERY (\a. a.inst_opcode = ASSIGN) assigns /\
    bb_well_formed (bb with bb_instructions := h::t) /\
    h.inst_opcode <> PHI ==>
    bb_well_formed (bb with bb_instructions := assigns ++ h::t)
Proof
  Induct >> simp[] >> rpt strip_tac >>
  `bb_well_formed (bb with bb_instructions := assigns ++ h::t)` by metis_tac[] >>
  `EVERY (\i. i.inst_opcode <> PHI) (assigns ++ h::t)` by
    (simp[listTheory.EVERY_APPEND] >> conj_tac
     >- (gvs[listTheory.EVERY_MEM] >> metis_tac[]) >>
     drule_all sue_bb_nonphi_head >> simp[]) >>
  simp[sue_bb_well_formed_cons, is_terminator_def]
QED

Theorem sue_expand_insts_supply_nonempty:
  sue_expand_insts_supply dfg s insts = (outs,s') ==>
  (outs = [] <=> insts = [])
Proof
  Cases_on `insts` >> simp[sue_expand_insts_supply_def] >>
  Cases_on `sue_expand_inst_supply dfg s h` >>
  Cases_on `sue_expand_insts_supply dfg r t` >>
  strip_tac >> gvs[] >>
  drule sue_expand_inst_supply_nonempty >> simp[]
QED

Theorem sue_expand_insts_supply_bb_well_formed:
  !insts s outs s'.
    bb_well_formed (bb with bb_instructions := insts) /\
    ir_supply_inst_ok s /\
    sue_expand_insts_supply dfg s insts = (outs,s') ==>
    bb_well_formed (bb with bb_instructions := outs)
Proof
  Induct_on `insts`
  >- simp[bb_well_formed_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `sue_expand_inst_supply dfg s h` >>
  Cases_on `sue_expand_insts_supply dfg r insts` >>
  gvs[sue_expand_insts_supply_def] >>
  `ir_supply_inst_ok r` by
    metis_tac[sue_expand_inst_supply_extends, sue_supply_extends_def] >>
  Cases_on `h.inst_opcode = PHI`
  >- (gvs[sue_expand_inst_supply_def, sue_should_skip_def] >>
      `insts <> []` by
        (strip_tac >> gvs[sue_bb_well_formed_cons, is_terminator_def]) >>
      `bb_well_formed (bb with bb_instructions := insts)` by
        gvs[sue_bb_well_formed_cons] >>
      `bb_well_formed (bb with bb_instructions := q')` by metis_tac[] >>
      `q' <> []` by metis_tac[sue_expand_insts_supply_nonempty] >>
      simp[sue_bb_well_formed_cons, is_terminator_def]) >>
  drule_all sue_expand_inst_supply_segment >> strip_tac >> gvs[] >>
  `EVERY (\a. a.inst_opcode = ASSIGN) assigns` by
    gvs[listTheory.EVERY_MEM] >>
  pure_rewrite_tac[GSYM listTheory.APPEND_ASSOC, listTheory.APPEND] >>
  irule sue_bb_assign_prefix >> simp[] >>
  Cases_on `insts = []`
  >- (gvs[sue_expand_insts_supply_def, sue_bb_well_formed_cons]) >>
  `bb_well_formed (bb with bb_instructions := insts)` by
    gvs[sue_bb_well_formed_cons] >>
  `bb_well_formed (bb with bb_instructions := q')` by metis_tac[] >>
  `q' <> []` by metis_tac[sue_expand_insts_supply_nonempty] >>
  `EVERY (\i. i.inst_opcode <> PHI) insts` by
    gvs[sue_bb_well_formed_cons] >>
  `EVERY (\i. i.inst_opcode <> PHI) q'` by
    (ho_match_mp_tac sue_expand_insts_supply_opcodes >>
     goal_assum (drule_at Any) >> simp[] >> metis_tac[]) >>
  gvs[sue_bb_well_formed_cons]
QED

Theorem sue_expand_block_supply_bb_well_formed:
  bb_well_formed bb /\ ir_supply_inst_ok s /\
  sue_expand_block_supply dfg s bb = (bb',s') ==>
  bb_well_formed bb'
Proof
  strip_tac >>
  Cases_on `sue_expand_insts_supply dfg s bb.bb_instructions` >>
  gvs[sue_expand_block_supply_def] >>
  irule sue_expand_insts_supply_bb_well_formed >>
  goal_assum (drule_at Any) >> simp[]
QED

Theorem sue_expand_blocks_supply_bb_well_formed:
  !bbs s bbs' s'.
    EVERY bb_well_formed bbs /\ ir_supply_inst_ok s /\
    sue_expand_blocks_supply dfg s bbs = (bbs',s') ==>
    EVERY bb_well_formed bbs'
Proof
  Induct_on `bbs` >> rpt strip_tac
  >- gvs[sue_expand_blocks_supply_def] >>
  Cases_on `sue_expand_block_supply dfg s h` >>
  Cases_on `sue_expand_blocks_supply dfg r bbs` >>
  gvs[sue_expand_blocks_supply_def] >>
  `ir_supply_inst_ok r` by
    metis_tac[sue_expand_block_supply_extends, sue_supply_extends_def] >>
  conj_tac >- metis_tac[sue_expand_block_supply_bb_well_formed] >>
  metis_tac[]
QED

Theorem sue_expand_blocks_supply_member:
  !bbs s bbs' s' bb'.
    sue_expand_blocks_supply dfg s bbs = (bbs',s') /\ MEM bb' bbs' ==>
    ?bb si sj. MEM bb bbs /\ sue_expand_block_supply dfg si bb = (bb',sj)
Proof
  Induct_on `bbs` >> rpt strip_tac
  >- gvs[sue_expand_blocks_supply_def] >>
  Cases_on `sue_expand_block_supply dfg s h` >>
  Cases_on `sue_expand_blocks_supply dfg r bbs` >>
  gvs[sue_expand_blocks_supply_def] >> metis_tac[]
QED

Theorem sue_expand_block_supply_bb_succs:
  sue_expand_block_supply dfg s bb = (bb',s') ==>
  bb_succs bb' = bb_succs bb
Proof
  strip_tac >> Cases_on `bb.bb_instructions = []`
  >- gvs[sue_expand_block_supply_def, sue_expand_insts_supply_def, bb_succs_def] >>
  drule_all sue_expand_block_supply_successors >> strip_tac >>
  `bb'.bb_instructions <> []` by
    (Cases_on `sue_expand_insts_supply dfg s bb.bb_instructions` >>
     gvs[sue_expand_block_supply_def] >>
     metis_tac[sue_expand_insts_supply_nonempty]) >>
  Cases_on `bb.bb_instructions` >> Cases_on `bb'.bb_instructions` >>
  gvs[bb_succs_def]
QED

(* Shape without any supply or DFG-agreement hypotheses. *)
Definition sue_seg_syntax_def:
  sue_seg_syntax i seg <=>
    ?pre ops. seg = pre ++ [i with inst_operands := ops] /\
      EVERY (\a. a.inst_opcode = ASSIGN) pre /\
      (i.inst_opcode = PHI ==> pre = []) /\
      (i.inst_opcode <> PHI ==>
        LIST_REL (\x y. !l. x = Label l <=> y = Label l) i.inst_operands ops)
End

Theorem sue_seg_syntax_nonempty[simp]:
  sue_seg_syntax i seg ==> seg <> []
Proof
  simp[sue_seg_syntax_def] >> rpt strip_tac >> gvs[listTheory.APPEND_eq_NIL]
QED

Theorem sue_join_seg_syntax:
  wf_function fn /\ sue_join_fold fn s = (g,m,t) /\ MEM i (fn_insts fn) ==>
  sue_seg_syntax i (sue_join_segment m i)
Proof
  strip_tac >> Cases_on `i.inst_opcode = PHI`
  >- (drule_all sue_join_fold_phi_edge_copy >> rw[sue_seg_syntax_def] >>
      qexists_tac `ops` >> simp[]) >>
  `fn_inst_ids_distinct fn` by fs[wf_function_def] >>
  drule_all singleUseExpansionJoinOriginTheory.sue_join_fold_segment_source >>
  rw[sue_seg_syntax_def] >>
  qexistsl [`pre`,`ops`] >> simp[] >> fs[listTheory.EVERY_MEM] >> metis_tac[]
QED

Theorem sue_expand_inst_seg_syntax:
  sue_expand_inst_supply dfg s i = (seg,t) ==> sue_seg_syntax i seg
Proof
  strip_tac >> Cases_on `i.inst_opcode = PHI`
  >- (fs[sue_expand_inst_supply_def,sue_should_skip_def] >>
      simp[sue_seg_syntax_def] >> qexists_tac `i.inst_operands` >> gvs[]) >>
  drule_then strip_assume_tac singleUseExpansionOperandSyntaxTheory.sue_expand_inst_supply_syntax >>
  pure_rewrite_tac[sue_seg_syntax_def] >>
  qexistsl [`pre`,`ops`] >> simp[] >> fs[listTheory.EVERY_MEM] >> metis_tac[]
QED

Theorem sue_segments_supply_syntax:
  !xs s ys t. sue_segments_supply dfg s xs = (ys,t) ==> LIST_REL sue_seg_syntax xs ys
Proof
  Induct >> simp[sue_segments_supply_def] >> rpt gen_tac >>
  Cases_on `sue_expand_inst_supply dfg s h` >>
  Cases_on `sue_segments_supply dfg r xs` >> simp[] >>
  metis_tac[sue_expand_inst_seg_syntax]
QED

Theorem sue_function_lookup_syntax:
  wf_function fn /\ sue_expand_function_supply s fn = (fn',t) /\
  lookup_block l fn.fn_blocks = SOME bb ==>
  ?segs. lookup_block l fn'.fn_blocks = SOME (bb with bb_instructions := FLAT segs) /\
         LIST_REL sue_seg_syntax bb.bb_instructions segs
Proof
  strip_tac >> Cases_on `EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn)`
  >- (drule_all sue_expand_function_supply_lookup_no_phi >> strip_tac >>
      drule sue_expand_block_supply_segments >> strip_tac >>
      qexists_tac `segs` >> simp[] >> metis_tac[sue_segments_supply_syntax]) >>
  Cases_on `sue_join_fold fn s` >> PairCases_on `r` >>
  rename1 `sue_join_fold fn s = (g,m,tj)` >>
  drule_all sue_expand_function_supply_join >> strip_tac >> gvs[] >>
  qexists_tac `MAP (sue_join_segment m) bb.bb_instructions` >>
  simp[passSimulationPropsTheory.lookup_block_map, listTheory.LIST_REL_EL_EQN,
       listTheory.EL_MAP] >> rpt strip_tac >>
  irule sue_join_seg_syntax >> qexistsl [`fn`,`g`,`s`,`t`] >> simp[] >>
  metis_tac[fragExecTheory.lookup_block_fn_insts,listTheory.EL_MEM]
QED

Theorem sue_segs_syntax_nonempty:
  LIST_REL sue_seg_syntax xs segs ==> (FLAT segs = [] <=> xs = [])
Proof
  qid_spec_tac `segs` >> Induct_on `xs` >> Cases_on `segs` >>
  simp[listTheory.APPEND_eq_NIL] >> metis_tac[sue_seg_syntax_nonempty]
QED

Theorem sue_segs_syntax_opcodes:
  !xs segs. LIST_REL sue_seg_syntax xs segs /\
      EVERY (\i. P i.inst_opcode) xs /\ P ASSIGN ==>
    EVERY (\i. P i.inst_opcode) (FLAT segs)
Proof
  Induct >> Cases_on `segs` >> simp[] >> rpt strip_tac >>
  fs[sue_seg_syntax_def] >> simp[] >>
  fs[listTheory.EVERY_MEM] >> metis_tac[]
QED

Theorem sue_segs_syntax_bb_well_formed:
  !xs segs. LIST_REL sue_seg_syntax xs segs /\
    bb_well_formed (bb with bb_instructions := xs) ==>
    bb_well_formed (bb with bb_instructions := FLAT segs)
Proof
  Induct >> Cases_on `segs` >> simp[] >> rpt strip_tac >>
  rename1 `sue_seg_syntax i seg` >>
  qpat_x_assum `sue_seg_syntax i seg` (strip_assume_tac o REWRITE_RULE [sue_seg_syntax_def]) >>
  Cases_on `i.inst_opcode = PHI`
  >- (`xs <> []` by
        (strip_tac >> gvs[sue_bb_well_formed_cons,is_terminator_def]) >>
      `FLAT t <> []` by metis_tac[sue_segs_syntax_nonempty] >>
      fs[sue_bb_well_formed_cons,is_terminator_def]) >>
  simp[] >> pure_rewrite_tac[GSYM listTheory.APPEND_ASSOC,listTheory.APPEND] >>
  irule sue_bb_assign_prefix >> simp[] >> Cases_on `xs = []`
  >- gvs[sue_bb_well_formed_cons] >>
  `FLAT t <> []` by metis_tac[sue_segs_syntax_nonempty] >>
  fs[sue_bb_well_formed_cons] >>
  ho_match_mp_tac sue_segs_syntax_opcodes >> qexists_tac `xs` >> simp[]
QED

Theorem sue_seg_syntax_successors:
  sue_seg_syntax i seg ==> get_successors (LAST seg) = get_successors i
Proof
  rw[sue_seg_syntax_def] >> simp[get_successors_def] >>
  Cases_on `is_terminator i.inst_opcode` >> simp[] >>
  `i.inst_opcode <> PHI` by (strip_tac >> gvs[is_terminator_def]) >>
  `MAP get_label ops = MAP get_label i.inst_operands` suffices_by simp[] >>
  qpat_x_assum `i.inst_opcode <> PHI ==> _` mp_tac >> simp[] >>
  qid_spec_tac `ops` >> qspec_tac (`i.inst_operands`,`xs`) >>
  Induct >> Cases_on `ops` >> simp[] >> rpt strip_tac >>
  rename1 `!l. a = Label l <=> b = Label l` >>
  Cases_on `a` >> Cases_on `b` >> fs[get_label_def] >>
  qpat_x_assum `!l. (_:string) = l <=> _` (qspec_then `s` mp_tac) >> simp[]
QED

Theorem sue_segs_syntax_last_successors[local]:
  !xs segs. LIST_REL sue_seg_syntax xs segs /\ xs <> [] ==>
    get_successors (LAST (FLAT segs)) = get_successors (LAST xs)
Proof
  Induct >> Cases_on `segs` >> simp[] >> rpt strip_tac >>
  Cases_on `xs = []`
  >- gvs[sue_seg_syntax_successors] >>
  `FLAT t <> []` by metis_tac[sue_segs_syntax_nonempty] >>
  `get_successors (LAST (FLAT t)) = get_successors (LAST xs)` by metis_tac[] >>
  simp[rich_listTheory.LAST_APPEND_NOT_NIL] >> Cases_on `xs` >> simp[] >> fs[]
QED

Theorem sue_segs_syntax_bb_succs:
  LIST_REL sue_seg_syntax bb.bb_instructions segs ==>
  bb_succs (bb with bb_instructions := FLAT segs) = bb_succs bb
Proof
  strip_tac >> Cases_on `bb.bb_instructions = []`
  >- (`FLAT segs = []` by metis_tac[sue_segs_syntax_nonempty] >> simp[bb_succs_def]) >>
  `FLAT segs <> []` by metis_tac[sue_segs_syntax_nonempty] >>
  `get_successors (LAST (FLAT segs)) = get_successors (LAST bb.bb_instructions)` by
    metis_tac[sue_segs_syntax_last_successors] >>
  simp[bb_succs_def] >> Cases_on `bb.bb_instructions` >> Cases_on `FLAT segs` >> fs[]
QED

Theorem sue_expand_function_supply_wf_function:
  wf_function fn /\ ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  sue_expand_function_supply s fn = (fn',s') ==>
  wf_function fn'
Proof
  strip_tac >>
  `ALL_DISTINCT (fn_ir_inst_ids fn)` by
    gvs[wf_function_def, fn_inst_ids_distinct_def, fn_ir_inst_ids_def,
        lambdify block_ir_inst_ids_def] >>
  `EVERY (\id. MEM id s.irs_used_inst_ids) (fn_ir_inst_ids fn)` by
    gvs[ir_supply_covers_fn_def, list_subset_def] >>
  drule_all sue_expand_function_supply_ids_ok >>
  simp[sue_ids_supply_ok_def] >> strip_tac >>
  `fn_labels fn' = fn_labels fn` by
    (drule sue_expand_function_supply_labels >> simp[fn_labels_def]) >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  `fn.fn_blocks <> []` by fs[wf_function_def, fn_has_entry_def] >>
  `fn'.fn_blocks <> []` by
    (strip_tac >> gvs[fn_labels_def,listTheory.MAP_EQ_NIL]) >>
  `!bb'. MEM bb' fn'.fn_blocks ==>
     ?bb segs. MEM bb fn.fn_blocks /\
       bb' = bb with bb_instructions := FLAT segs /\
       LIST_REL sue_seg_syntax bb.bb_instructions segs` by
    (rpt strip_tac >>
     `lookup_block bb'.bb_label fn'.fn_blocks = SOME bb'` by
       (irule MEM_lookup_block >> fs[fn_labels_def]) >>
     `?bb. lookup_block bb'.bb_label fn.fn_blocks = SOME bb` by
       (Cases_on `lookup_block bb'.bb_label fn.fn_blocks` >> simp[] >>
        `lookup_block bb'.bb_label fn'.fn_blocks = NONE` by
          fs[cfgTransformPropsTheory.lookup_block_NONE,GSYM fn_labels_def] >> gvs[]) >>
     drule_all sue_function_lookup_syntax >> strip_tac >>
     qexistsl [`bb`,`segs`] >> gvs[] >> metis_tac[lookup_block_MEM]) >>
  simp[wf_function_def,fn_has_entry_def] >> rpt conj_tac
  >- (rpt strip_tac >> first_x_assum drule >> strip_tac >> gvs[] >>
      irule sue_segs_syntax_bb_well_formed >> goal_assum (drule_at Any) >>
      fs[wf_function_def] >> metis_tac[basic_block_updates_eq_literal])
  >- (simp[fn_succs_closed_def] >> rpt strip_tac >>
      first_x_assum drule >> strip_tac >> gvs[sue_segs_syntax_bb_succs] >>
      fs[wf_function_def,fn_succs_closed_def] >> metis_tac[]) >>
  gvs[fn_inst_ids_distinct_def, fn_ir_inst_ids_def, lambdify block_ir_inst_ids_def]
QED

Theorem sue_expand_blocks_supply_head:
  bbs <> [] /\ sue_expand_blocks_supply dfg s bbs = (bbs',s') ==>
  bbs' <> [] /\
  ?si. sue_expand_block_supply dfg s (HD bbs) = (HD bbs',si)
Proof
  Cases_on `bbs` >> simp[sue_expand_blocks_supply_def] >>
  Cases_on `sue_expand_block_supply dfg s h` >>
  Cases_on `sue_expand_blocks_supply dfg r t` >> simp[] >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED

Theorem sue_copies_origins:
  !assigns.
    EVERY (\a. ?op v. P op /\ a.inst_opcode = ASSIGN /\
      a.inst_operands = [op] /\ a.inst_outputs = [v]) assigns ==>
    ?cs. MAP FST cs = FLAT (MAP (\a. a.inst_outputs) assigns) /\
      (!v op. MEM (v,op) cs ==> P op) /\
      (!a. MEM a assigns ==>
        ?v op. MEM (v,op) cs /\ a.inst_opcode = ASSIGN /\
               a.inst_operands = [op] /\ a.inst_outputs = [v])
Proof
  Induct >> simp[] >>
  rpt strip_tac >> first_x_assum drule >> strip_tac >>
  qexists_tac `(v,op)::cs` >> simp[] >> metis_tac[]
QED

Theorem sue_expand_ops_supply_origins:
  ir_supply_inst_ok s /\ ops = DROP k inst.inst_operands /\
  sue_expand_ops_supply dfg inst s ops k = (assigns,new_ops,s') ==>
  ?cs. ALL_DISTINCT (MAP FST cs) /\
    s'.irs_used_vars = MAP FST cs ++ s.irs_used_vars /\
    (!v op. MEM (v,op) cs ==> ~MEM v s.irs_used_vars /\ MEM op ops /\
      ((?w. op = Var w) \/ (?c. op = Lit c))) /\
    (!a. MEM a assigns ==>
      ?v op. MEM (v,op) cs /\ a.inst_opcode = ASSIGN /\
             a.inst_operands = [op] /\ a.inst_outputs = [v]) /\
    LIST_REL (\op nop. nop = op \/ ?v. MEM (v,op) cs /\ nop = Var v)
      ops new_ops
Proof
  strip_tac >> drule_all sue_expand_ops_supply_prefix >> strip_tac >>
  drule_all sue_expand_ops_supply_copies >> strip_tac >>
  `EVERY (\a. ?op v. (MEM op ops /\ ((?w. op = Var w) \/ (?c. op = Lit c))) /\
    a.inst_opcode = ASSIGN /\ a.inst_operands = [op] /\ a.inst_outputs = [v]) assigns` by
    (fs[listTheory.EVERY_MEM] >> metis_tac[]) >>
  drule (sue_copies_origins |>
    Q.INST [`P` |-> `\op. MEM op ops /\ ((?w. op = Var w) \/ (?c. op = Lit c))`] |>
    BETA_RULE) >> strip_tac >>
  drule_all sue_expand_ops_supply_provenance >> strip_tac >>
  qpat_x_assum `ops = DROP k inst.inst_operands` kall_tac >>
  qexists_tac `REVERSE cs` >>
  simp[rich_listTheory.MAP_REVERSE, listTheory.ALL_DISTINCT_REVERSE] >> conj_tac
  >- (rpt strip_tac >>
      `MEM v (MAP FST cs)` by (simp[listTheory.MEM_MAP] >> metis_tac[pairTheory.FST]) >>
      gvs[listTheory.EVERY_MEM] >> metis_tac[]) >>
  irule listTheory.LIST_REL_mono >> goal_assum (drule_at Any) >>
  rpt strip_tac >> gvs[] >>
  `?v' op'. MEM (v',op') cs /\ a.inst_opcode = ASSIGN /\
     a.inst_operands = [op'] /\ a.inst_outputs = [v']` by metis_tac[] >>
  gvs[] >> metis_tac[]
QED

Theorem sue_expand_inst_supply_origins:
  ir_supply_inst_ok s /\
  sue_expand_inst_supply dfg s i = (out,s') ==>
  ?cs. ALL_DISTINCT (MAP FST cs) /\
    s'.irs_used_vars = MAP FST cs ++ s.irs_used_vars /\
    (!v op. MEM (v,op) cs ==> ~MEM v s.irs_used_vars /\ MEM op i.inst_operands /\
      ((?w. op = Var w) \/ (?c. op = Lit c))) /\
    (!j. MEM j out ==>
      (?v op. MEM (v,op) cs /\ j.inst_opcode = ASSIGN /\
        j.inst_outputs = [v] /\ j.inst_operands = [op]) \/
      (j.inst_opcode = i.inst_opcode /\ j.inst_id = i.inst_id /\ j.inst_outputs = i.inst_outputs /\
       LIST_REL (\op nop. nop = op \/ ?v. MEM (v,op) cs /\ nop = Var v)
         i.inst_operands j.inst_operands))
Proof
  strip_tac >> Cases_on `sue_should_skip i.inst_opcode`
  >- (gvs[sue_expand_inst_supply_def] >>
      `!xs : operand list. LIST_REL (\op nop. nop = op) xs xs` by
        (Induct >> simp[]) >> simp[]) >>
  qabbrev_tac `stored = python_stack_operands i.inst_opcode i.inst_operands` >>
  qabbrev_tac `ist = i with inst_operands := stored` >>
  Cases_on `sue_expand_ops_supply dfg ist s stored 0` >> PairCases_on `r` >>
  rename1 `sue_expand_ops_supply dfg ist s stored 0 = (assigns,ops,t)` >>
  `stored = DROP 0 ist.inst_operands` by simp[Abbr `ist`] >>
  drule_all sue_expand_ops_supply_origins >> strip_tac >>
  `LENGTH ops = LENGTH i.inst_operands` by
    (drule sue_expand_ops_supply_length >> simp[Abbr `stored`]) >>
  `LIST_REL (\op nop. nop = op \/ ?v. MEM (v,op) cs /\ nop = Var v)
     i.inst_operands (python_stack_operands i.inst_opcode ops)` by
    (qpat_x_assum `LIST_REL _ stored ops` mp_tac >>
     simp[Abbr `stored`, sue_stack_operands_rel]) >>
  `out = assigns ++ [i with inst_operands := python_stack_operands i.inst_opcode ops] /\ s' = t` by
    fs[sue_expand_inst_supply_def, Abbr `ist`, Abbr `stored`] >>
  qexists_tac `cs` >> simp[] >>
  conj_tac >- (rpt strip_tac >> fs[Abbr `stored`] >> metis_tac[]) >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED

Theorem sue_origin_rel_mono:
  LIST_REL (\op nop. nop = op \/ ?v. MEM (v,op) cs /\ nop = Var v) ops nops /\
  (!p. MEM p cs ==> MEM p ds) ==>
  LIST_REL (\op nop. nop = op \/ ?v. MEM (v,op) ds /\ nop = Var v) ops nops
Proof
  strip_tac >> irule listTheory.LIST_REL_mono >>
  goal_assum (drule_at Any) >> simp[] >> metis_tac[]
QED

Theorem sue_expand_insts_supply_origins:
  !insts s out s'.
  ir_supply_inst_ok s /\
  (!w. MEM w protected ==> MEM w s.irs_used_vars) /\
  (!i w. MEM i insts /\ MEM (Var w) i.inst_operands ==> MEM w protected) /\
  sue_expand_insts_supply dfg s insts = (out,s') ==>
  ?cs. ALL_DISTINCT (MAP FST cs) /\
    s'.irs_used_vars = MAP FST cs ++ s.irs_used_vars /\
    (!v op. MEM (v,op) cs ==> ~MEM v s.irs_used_vars /\
      ((?w. op = Var w /\ MEM w protected) \/ (?c. op = Lit c))) /\
    (!j. MEM j out ==>
      (?v op. MEM (v,op) cs /\ j.inst_opcode = ASSIGN /\
        j.inst_outputs = [v] /\ j.inst_operands = [op]) \/
      (?i. MEM i insts /\ j.inst_opcode = i.inst_opcode /\ j.inst_id = i.inst_id /\
       j.inst_outputs = i.inst_outputs /\
       LIST_REL (\op nop. nop = op \/ ?v. MEM (v,op) cs /\ nop = Var v)
         i.inst_operands j.inst_operands))
Proof
  Induct >> rpt strip_tac
  >- gvs[sue_expand_insts_supply_def] >>
  Cases_on `sue_expand_inst_supply dfg s h` >>
  Cases_on `sue_expand_insts_supply dfg r insts` >>
  gvs[sue_expand_insts_supply_def] >>
  drule_all sue_expand_inst_supply_origins >> strip_tac >>
  `ir_supply_inst_ok r` by
    metis_tac[sue_expand_inst_supply_extends, sue_supply_extends_def] >>
  `!w. MEM w protected ==> MEM w r.irs_used_vars` by simp[] >>
  `!i w. MEM i insts /\ MEM (Var w) i.inst_operands ==> MEM w protected` by
    metis_tac[] >>
  first_x_assum drule_all >> strip_tac >>
  qexists_tac `cs' ++ cs` >>
  simp[listTheory.MAP_APPEND, listTheory.ALL_DISTINCT_APPEND] >>
  conj_tac
  >- (gvs[listTheory.MEM_MAP, pairTheory.EXISTS_PROD] >> metis_tac[]) >>
  conj_tac >- (rpt strip_tac >> gvs[] >> metis_tac[]) >>
  `!ops nops. LIST_REL (\op nop. nop = op \/ ?v. MEM (v,op) cs /\ nop = Var v) ops nops ==>
    LIST_REL (\op nop. nop = op \/ ?v. MEM (v,op) (cs' ++ cs) /\ nop = Var v) ops nops` by
    (rpt strip_tac >> irule sue_origin_rel_mono >> goal_assum (drule_at Any) >> simp[]) >>
  `!ops nops. LIST_REL (\op nop. nop = op \/ ?v. MEM (v,op) cs' /\ nop = Var v) ops nops ==>
    LIST_REL (\op nop. nop = op \/ ?v. MEM (v,op) (cs' ++ cs) /\ nop = Var v) ops nops` by
    (rpt strip_tac >> irule sue_origin_rel_mono >> goal_assum (drule_at Any) >> simp[]) >>
  fs[] >> metis_tac[]
QED

Theorem sue_expand_insts_supply_append:
  !xs s ys.
  sue_expand_insts_supply dfg s (xs ++ ys) =
    case sue_expand_insts_supply dfg s xs of (xs',s1) =>
    case sue_expand_insts_supply dfg s1 ys of (ys',s2) => (xs' ++ ys',s2)
Proof
  Induct
  >- (rpt gen_tac >> simp[sue_expand_insts_supply_def] >>
      Cases_on `sue_expand_insts_supply dfg s ys` >> simp[]) >>
  rpt gen_tac >> simp[sue_expand_insts_supply_def] >>
  Cases_on `sue_expand_inst_supply dfg s h` >>
  Cases_on `sue_expand_insts_supply dfg r xs` >> simp[] >>
  Cases_on `sue_expand_insts_supply dfg r'' ys` >> simp[]
QED

Theorem sue_expand_blocks_supply_flat:
  !bbs s bbs' s'.
  sue_expand_blocks_supply dfg s bbs = (bbs',s') ==>
  sue_expand_insts_supply dfg s (FLAT (MAP (\bb. bb.bb_instructions) bbs)) =
    (FLAT (MAP (\bb. bb.bb_instructions) bbs'),s')
Proof
  Induct >> rpt strip_tac
  >- gvs[sue_expand_blocks_supply_def, sue_expand_insts_supply_def] >>
  Cases_on `sue_expand_insts_supply dfg s h.bb_instructions` >>
  Cases_on `sue_expand_blocks_supply dfg r bbs` >>
  gvs[sue_expand_blocks_supply_def, sue_expand_block_supply_def,
      sue_expand_insts_supply_append] >>
  first_x_assum drule >> simp[]
QED

Theorem sue_phi_pairs_reconstruct[local]:
  !ops. phi_well_formed ops ==>
    FLAT (MAP (\(l,w). [Label l; Var w]) (phi_pairs ops)) = ops
Proof
  recInduct phi_well_formed_ind >> simp[phi_well_formed_def,phi_pairs_def]
QED

Theorem sue_phi_pairs_flat_rel[local]:
  !ps qs. LIST_REL (\(l,w) (l',v). l' = l /\ R (Var w) (Var v)) ps qs /\
    (!l. R (Label l) (Label l)) ==>
    LIST_REL R (FLAT (MAP (\(l,w). [Label l; Var w]) ps))
               (FLAT (MAP (\(l,w). [Label l; Var w]) qs))
Proof
  Induct >> Cases_on `qs` >> simp[] >>
  qx_gen_tac `p` >> rename1 `(\(l,w) (l',v). l' = l /\ R (Var w) (Var v)) p q` >>
  PairCases_on `p` >> PairCases_on `q` >> simp[] >> metis_tac[]
QED

Theorem sue_phi_pair_list_rel:
  !ops ops'. phi_well_formed ops /\ phi_well_formed ops' /\
    LIST_REL (\(l,w) (l',v). l' = l /\ R (Var w) (Var v))
      (phi_pairs ops) (phi_pairs ops') /\ (!l. R (Label l) (Label l)) ==>
    LIST_REL R ops ops'
Proof
  rpt strip_tac >> drule_all sue_phi_pairs_flat_rel >> simp[sue_phi_pairs_reconstruct]
QED

Definition sue_join_prefix_copy_def[local]:
  sue_join_prefix_copy fn m a <=> ?i. MEM i (fn_insts fn) /\
    MEM a (FRONT (sue_join_segment m i))
End

Theorem sue_join_prefix_copy_unique[local]:
  ir_supply_inst_ok s /\ sue_join_fold fn s = (g,m,t) /\
  sue_join_prefix_copy fn m a /\ sue_join_prefix_copy fn m b /\
  MEM v a.inst_outputs /\ MEM v b.inst_outputs ==> a = b
Proof
  strip_tac >> drule_all sue_join_fold_vars_owned >> strip_tac >>
  fs[sue_join_prefix_copy_def,sue_join_vars_owned_def] >>
  `!j. sue_join_prefix_vars m j.inst_id =
      FLAT (MAP (\c. c.inst_outputs) (FRONT (sue_join_segment m j)))` by
    (gen_tac >> Cases_on `FLOOKUP m j.inst_id` >>
     simp[sue_join_prefix_vars_def,sue_join_segment_def]) >>
  `i.inst_id = i'.inst_id` by
    (CCONTR_TAC >>
     qpat_assum `!k l v. _` (qspecl_then [`i.inst_id`,`i'.inst_id`,`v`] mp_tac) >>
     simp[listTheory.MEM_FLAT,listTheory.MEM_MAP] >> metis_tac[]) >>
  `FRONT (sue_join_segment m i) = FRONT (sue_join_segment m i')` by
    (simp[sue_join_segment_def] >> Cases_on `FLOOKUP m i'.inst_id` >> simp[]) >>
  `ALL_DISTINCT (FLAT (MAP (\c. c.inst_outputs) (FRONT (sue_join_segment m i))))` by
    metis_tac[] >>
  qpat_x_assum `MEM a (FRONT _)` mp_tac >> qpat_x_assum `MEM b (FRONT _)` mp_tac >>
  simp[listTheory.MEM_EL] >> rpt strip_tac >>
  metis_tac[venomWfPropsTheory.all_distinct_outputs_unique_pos]
QED

Theorem sue_join_prefix_copy_source[local]:
  wf_function fn /\ ir_supply_covers_fn s fn /\
  sue_join_fold fn s = (g,m,t) /\ sue_join_prefix_copy fn m a ==>
  ?v op. a.inst_opcode = ASSIGN /\ a.inst_outputs = [v] /\ a.inst_operands = [op] /\
    ((?w. op = Var w /\ MEM w s.irs_used_vars) \/ (?c. op = Lit c))
Proof
  strip_tac >> fs[sue_join_prefix_copy_def] >>
  drule_all sue_join_fold_edge_copy_origin >> strip_tac >>
  qexistsl [`v`,`op`] >> simp[] >> fs[] >>
  `!i w. MEM i (fn_insts fn) /\ MEM (Var w) i.inst_operands ==> MEM w s.irs_used_vars` by
    (rpt strip_tac >>
     drule venomFnInstsProofsTheory.fn_insts_mem_block >> strip_tac >>
     drule_all sue_original_operand_covered >>
     fs[ir_supply_covers_fn_def,list_subset_def,listTheory.EVERY_MEM]) >>
  metis_tac[cfgNormBaseTheory.phi_pairs_mem_var]
QED

Theorem sue_join_prefix_copy_origins[local]:
  wf_function fn /\ ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  sue_join_fold fn s = (g,m,t) ==>
  ?cs. ALL_DISTINCT (MAP FST cs) /\ t.irs_used_vars = MAP FST cs ++ s.irs_used_vars /\
    (!v op. MEM (v,op) cs ==> ~MEM v s.irs_used_vars /\
      ((?w. op = Var w /\ MEM w s.irs_used_vars) \/ (?c. op = Lit c))) /\
    (!a v op. sue_join_prefix_copy fn m a /\ a.inst_outputs = [v] /\
       a.inst_operands = [op] ==> MEM (v,op) cs)
Proof
  strip_tac >> drule_all sue_join_fold_vars_owned >>
  rw[sue_join_vars_owned_def,sue_supply_extends_def] >>
  `!v. ?op. ((?w. op = Var w /\ MEM w s.irs_used_vars) \/ (?c. op = Lit c)) /\
      (!a. sue_join_prefix_copy fn m a /\ a.inst_outputs = [v] ==> a.inst_operands = [op])` by
    (gen_tac >> Cases_on `?a. sue_join_prefix_copy fn m a /\ a.inst_outputs = [v]`
     >- (fs[] >> drule_all sue_join_prefix_copy_source >> strip_tac >>
         qexists_tac `op` >> gvs[] >> rpt strip_tac >>
         `a' = a` suffices_by simp[] >>
         irule sue_join_prefix_copy_unique >> simp[] >>
         qexistsl [`fn`,`g`,`m`,`s`,`t`] >> simp[]) >>
     qexists_tac `Lit 0w` >> fs[] >> metis_tac[]) >>
  pop_assum (qx_choose_then `op_of` assume_tac o SIMP_RULE bool_ss [SKOLEM_THM]) >>
  qexists_tac `MAP (\v. (v,op_of v)) new_vars` >>
  simp[listTheory.MAP_MAP_o,combinTheory.o_DEF,listTheory.MAP_ID,listTheory.MEM_MAP] >>
  conj_tac >- (fs[listTheory.EVERY_MEM] >> metis_tac[pairTheory.FST,pairTheory.SND]) >>
  rpt strip_tac
  >- (qpat_x_assum `!v. _ /\ _` (qspec_then `v` strip_assume_tac) >>
      metis_tac[listTheory.CONS_11]) >>
  `MEM v t.irs_used_vars /\ ~MEM v s.irs_used_vars` by
    (fs[sue_join_prefix_copy_def] >>
     `MEM v a.inst_outputs` by simp[] >>
     drule_all sue_join_fold_copy_fresh >> simp[]) >>
  qpat_x_assum `MEM v t.irs_used_vars` mp_tac >> simp[]
QED

Theorem sue_join_mem_projected[local]:
  MEM j (fn_insts (fn with fn_blocks :=
      MAP (\bb. bb with bb_instructions := FLAT (MAP (sue_join_segment m) bb.bb_instructions))
          fn.fn_blocks)) <=>
  ?bb i. MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions /\ MEM j (sue_join_segment m i)
Proof
  simp[fn_insts_def, fn_insts_blocks_flat, listTheory.MAP_MAP_o, combinTheory.o_DEF] >>
  simp[listTheory.MEM_FLAT,listTheory.MEM_MAP] >> eq_tac
  >- (rpt strip_tac >> gvs[listTheory.MEM_FLAT,listTheory.MEM_MAP] >>
      qexistsl [`bb`,`y`] >> simp[]) >>
  rpt strip_tac >> qexists_tac `FLAT (MAP (sue_join_segment m) bb.bb_instructions)` >>
  simp[listTheory.MEM_FLAT,listTheory.MEM_MAP] >>
  conj_tac >- (qexists_tac `bb` >> simp[]) >>
  qexists_tac `sue_join_segment m i` >> simp[] >> qexists_tac `i` >> simp[]
QED

Theorem sue_join_phi_operand_origins[local]:
  wf_function fn /\ phi_well_formed xs /\ sue_join_phi_alignment fn m xs ys /\
  (!a v op. sue_join_prefix_copy fn m a /\ a.inst_outputs = [v] /\
      a.inst_operands = [op] ==> MEM (v,op) cs) ==>
  LIST_REL (\op nop. nop = op \/ ?v. MEM (v,op) cs /\ nop = Var v) xs ys
Proof
  strip_tac >> fs[sue_join_phi_alignment_def] >>
  qpat_x_assum `phi_well_formed xs ==> _` mp_tac >> simp[] >> strip_tac >>
  irule sue_phi_pair_list_rel >> simp[] >>
  irule listTheory.LIST_REL_mono >> goal_assum (drule_at Any) >>
  PairCases >> PairCases >> simp[] >>
  rpt strip_tac >> simp[] >> disj2_tac >> first_x_assum irule >>
  fs[sue_join_prefix_copy_def,sue_join_edge_placed_def] >>
  qexists_tac `a` >> simp[] >> qexists_tac `LAST pred.bb_instructions` >> simp[] >>
  irule fragExecTheory.lookup_block_fn_insts >> goal_assum (drule_at Any) >>
  irule rich_listTheory.MEM_LAST_NOT_NIL >>
  metis_tac[lookup_block_MEM,wf_function_def,bb_well_formed_def]
QED

Theorem sue_expand_function_supply_origins:
  wf_function fn /\ fn_inst_wf fn /\ ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  sue_expand_function_supply s fn = (fn',s') ==>
  ?cs. ALL_DISTINCT (MAP FST cs) /\
    s'.irs_used_vars = MAP FST cs ++ s.irs_used_vars /\
    (!v op. MEM (v,op) cs ==> ~MEM v s.irs_used_vars /\
      ((?w. op = Var w /\ MEM w s.irs_used_vars) \/ (?c. op = Lit c))) /\
    (!j. MEM j (fn_insts fn') ==>
      (?v op. MEM (v,op) cs /\ j.inst_opcode = ASSIGN /\
        j.inst_outputs = [v] /\ j.inst_operands = [op]) \/
      (?i. MEM i (fn_insts fn) /\ j.inst_opcode = i.inst_opcode /\ j.inst_id = i.inst_id /\
       j.inst_outputs = i.inst_outputs /\
       LIST_REL (\op nop. nop = op \/ ?v. MEM (v,op) cs /\ nop = Var v)
         i.inst_operands j.inst_operands))
Proof
  strip_tac >> Cases_on `EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn)`
  >- ((Cases_on `sue_expand_blocks_supply (dfg_build_function fn) s fn.fn_blocks` >>
      gvs[sue_expand_function_supply_def] >>
      drule sue_expand_blocks_supply_flat >> strip_tac >>
      `!i w. MEM i (FLAT (MAP (\bb. bb.bb_instructions) fn.fn_blocks)) /\
          MEM (Var w) i.inst_operands ==> MEM w s.irs_used_vars` by
        (rpt strip_tac >> gvs[listTheory.MEM_FLAT, listTheory.MEM_MAP] >>
         drule_all sue_original_operand_covered >>
         gvs[ir_supply_covers_fn_def, list_subset_def, listTheory.EVERY_MEM]) >>
      drule_at (Pat `sue_expand_insts_supply _ _ _ = _`)
        (sue_expand_insts_supply_origins |> Q.INST [`protected` |-> `s.irs_used_vars`]) >>
      disch_then (qspec_then `s` mp_tac) >>
      (impl_tac >- metis_tac[]) >> strip_tac >>
      qexists_tac `cs` >> fs[fn_insts_def,fn_insts_blocks_flat] >> (bossLib.gvs []))) >>
  Cases_on `sue_join_fold fn s` >> PairCases_on `r` >>
  rename1 `sue_join_fold fn s = (g,m,t)` >>
  drule_all sue_expand_function_supply_join >> strip_tac >>
  drule_all sue_join_prefix_copy_origins >> strip_tac >>
  qexists_tac `cs` >> asm_rewrite_tac[] >>
  gvs[Excl "NOT_EVERY",sue_join_mem_projected] >> rpt strip_tac >>
  `MEM i (fn_insts fn)` by metis_tac[venomFnInstsProofsTheory.MEM_fn_insts] >>
  drule_all sue_join_seg_syntax >> strip_tac >> fs[sue_seg_syntax_def] >>
  Cases_on `MEM j pre`
  >- (`sue_join_prefix_copy fn m j` by
        (simp[sue_join_prefix_copy_def] >> qexists_tac `i` >>
         simp[rich_listTheory.FRONT_APPEND_NOT_NIL]) >>
      drule_all sue_join_prefix_copy_source >> strip_tac >>
      disj1_tac >> qexistsl [`v`,`op`] >> simp[] >> metis_tac[]) >>
  `j = LAST (sue_join_segment m i) /\ j.inst_id = i.inst_id` by fs[sue_seg_syntax_def] >>
  disj2_tac >> qexists_tac `i` >> simp[] >>
  Cases_on `i.inst_opcode = PHI`
  >- (drule_all sue_join_fold_phi_edge_copy >> strip_tac >>
      `phi_well_formed i.inst_operands` by metis_tac[sue_fn_inst_wf_phi] >>
      irule sue_join_phi_operand_origins >> simp[] >>
      qexistsl [`fn`,`m`] >>
      `ops' = ops` by
        (qpat_x_assum `sue_join_segment m i = pre ++ _` mp_tac >>
         simp[] >> disch_then (mp_tac o AP_TERM ``\i:instruction. i.inst_operands``) >> simp[]) >>
      gvs[] >> asm_rewrite_tac[]) >>
  `~EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn)` by fs[] >>
  drule_all sue_join_segment_relation >> strip_tac >>
  drule_all sue_block_seg_operand_provenance >> strip_tac >>
  `LIST_REL (\op nop. nop = op \/ ?v. MEM (v,op) cs /\ nop = Var v)
     i.inst_operands (LAST (sue_join_segment m i)).inst_operands` suffices_by simp[] >>
  irule listTheory.LIST_REL_mono >> goal_assum (drule_at Any) >>
  rpt gen_tac >> BETA_TAC >> strip_tac >> simp[] >>
  disj2_tac >>
  qpat_assum `!a v op. sue_join_prefix_copy _ _ a /\ _ ==> _` irule >>
  qexists_tac `a` >> simp[sue_join_prefix_copy_def] >> qexists_tac `i` >> simp[]
QED

Theorem sue_origins_projection_exists:
  !cs. ALL_DISTINCT (MAP FST cs) /\
    (!v op. MEM (v,op) cs ==> ~(v IN P)) ==>
  ?rho. (!v. v IN P ==> rho v = Var v) /\
    (!v op. MEM (v,op) cs ==> rho v = op)
Proof
  Induct
  >- (simp[] >> qexists_tac `Var` >> simp[]) >>
  gen_tac >> PairCases_on `h` >> simp[] >> rpt strip_tac >>
  `!v op. MEM (v,op) cs ==> ~(v IN P)` by metis_tac[] >>
  first_x_assum drule_all >> strip_tac >>
  qexists_tac `\v. if v = h0 then h1 else rho' v` >> simp[] >>
  conj_tac >- metis_tac[] >>
  rpt strip_tac >> gvs[] >>
  `MEM v (MAP FST cs)` by (simp[listTheory.MEM_MAP] >> metis_tac[pairTheory.FST]) >>
  metis_tac[]
QED

Theorem sue_origin_rel_projection:
  !ops nops.
  LIST_REL (\op nop. nop = op \/ ?v. MEM (v,op) cs /\ nop = Var v) ops nops /\
  (!v op. MEM (v,op) cs ==> project v = op) /\
  (!v. MEM (Var v) ops ==> project v = Var v) ==>
  MAP (\op. case op of Var v => project v | other => other) nops = ops
Proof
  Induct
  >- (Cases_on `nops` >> simp[]) >>
  gen_tac >> Cases_on `nops`
  >- simp[] >>
  rewrite_tac[listTheory.LIST_REL_def, listTheory.MAP, listTheory.CONS_11] >>
  strip_tac >>
  (conj_tac
  >- (gvs[] >> Cases_on `h` >> gvs[] >> metis_tac[]) >>
  first_x_assum irule >> gvs[] >> metis_tac[])
QED

Theorem sue_expand_function_supply_projection_identity:
  wf_function fn /\ fn_inst_wf fn /\
  ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  sue_expand_function_supply s fn = (fn',s') ==>
  ?project.
    (!v. MEM v s.irs_used_vars ==> project v = Var v) /\
    (!j. MEM j (fn_insts fn') ==>
      (j.inst_opcode = ASSIGN /\ ?v. j.inst_outputs = [v] /\
        MAP (\op. case op of Var w => project w | other => other)
          j.inst_operands = [project v]) \/
      (?i. MEM i (fn_insts fn) /\ j.inst_opcode = i.inst_opcode /\ j.inst_id = i.inst_id /\
        j.inst_outputs = i.inst_outputs /\
        (!v. MEM v i.inst_outputs ==> project v = Var v) /\
        MAP (\op. case op of Var w => project w | other => other)
          j.inst_operands = i.inst_operands))
Proof
  strip_tac >> drule_all sue_expand_function_supply_origins >> strip_tac >>
  drule_at (Pat `ALL_DISTINCT _`) sue_origins_projection_exists >>
  disch_then (qspec_then `set s.irs_used_vars` mp_tac) >>
  (impl_tac >- (simp[] >> metis_tac[])) >> strip_tac >>
  rename1 `!v. MEM v s.irs_used_vars ==> project v = Var v` >>
  `!i v. MEM i (fn_insts fn) /\
    (MEM v i.inst_outputs \/ MEM (Var v) i.inst_operands) ==>
    project v = Var v` by
    (rpt strip_tac >>
     gvs[fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat,
         listTheory.MEM_FLAT, listTheory.MEM_MAP]
     >- (`MEM v (fn_ir_vars fn)` by
       (simp[fn_ir_vars_def, listTheory.MEM_FLAT, listTheory.MEM_MAP] >>
        qexists_tac `block_ir_vars bb` >> conj_tac >- metis_tac[] >>
        simp[block_ir_vars_def, listTheory.MEM_FLAT, listTheory.MEM_MAP] >>
        qexists_tac `inst_ir_vars i` >> simp[inst_ir_vars_def] >> metis_tac[]) >>
         gvs[ir_supply_covers_fn_def, list_subset_def, listTheory.EVERY_MEM]) >>
     drule_all sue_original_operand_covered >>
     gvs[ir_supply_covers_fn_def, list_subset_def, listTheory.EVERY_MEM]) >>
  qexists_tac `project` >> conj_tac >- simp[] >> rpt strip_tac >>
  qpat_x_assum `!j. MEM j (fn_insts fn') ==> _` drule >> strip_tac
  >- (disj1_tac >> simp[] >>
      `((?w. op = Var w /\ MEM w s.irs_used_vars) \/ (?c. op = Lit c))` by metis_tac[] >>
      gvs[] >> metis_tac[]) >>
  disj2_tac >> qexists_tac `i` >> simp[] >> conj_tac
  >- metis_tac[] >>
  irule sue_origin_rel_projection >> conj_tac >- metis_tac[] >>
  qexists_tac `cs` >> metis_tac[]
QED

Theorem sue_expand_function_supply_projection:
  wf_function fn /\ fn_inst_wf fn /\
  ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  sue_expand_function_supply s fn = (fn',s') ==>
  ?project.
    (!j. MEM j (fn_insts fn') ==>
      (j.inst_opcode = ASSIGN /\ ?v. j.inst_outputs = [v] /\
        MAP (\op. case op of Var w => project w | other => other)
          j.inst_operands = [project v]) \/
      (?i. MEM i (fn_insts fn) /\ j.inst_opcode = i.inst_opcode /\
        j.inst_outputs = i.inst_outputs /\
        (!v. MEM v i.inst_outputs ==> project v = Var v) /\
        MAP (\op. case op of Var w => project w | other => other)
          j.inst_operands = i.inst_operands))
Proof
  strip_tac >> drule_all sue_expand_function_supply_projection_identity >>
  disch_then (qx_choose_then `project` strip_assume_tac) >>
  qexists_tac `project` >> rpt strip_tac >> first_x_assum drule >> metis_tac[]
QED

Theorem sue_origin_rel_label_projection:
  !xs ys.
  (!v op. MEM (v,op) cs ==> get_label op = NONE) /\
  LIST_REL (\op nop. nop = op \/ ?v. MEM (v,op) cs /\ nop = Var v) xs ys ==>
  MAP get_label ys = MAP get_label xs
Proof
  Induct_on `xs` >> Cases_on `ys` >>
  simp[] >> rpt strip_tac >> gvs[] >>
  simp[venomStateTheory.get_label_def] >> metis_tac[]
QED

Theorem sue_expand_function_supply_label_projection:
  wf_function fn /\ fn_inst_wf fn /\
  ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  sue_expand_function_supply s fn = (fn',s') ==>
  !j. MEM j (fn_insts fn') ==>
    (j.inst_opcode = ASSIGN /\ ?op v. j.inst_operands = [op] /\
      j.inst_outputs = [v] /\ get_label op = NONE) \/
    (?i. MEM i (fn_insts fn) /\ j.inst_opcode = i.inst_opcode /\
      j.inst_outputs = i.inst_outputs /\
      MAP get_label j.inst_operands = MAP get_label i.inst_operands)
Proof
  strip_tac >> drule_all sue_expand_function_supply_origins >> strip_tac >>
  `!v op. MEM (v,op) cs ==> get_label op = NONE` by
    (rpt strip_tac >> first_x_assum drule >>
     strip_tac >> gvs[venomStateTheory.get_label_def]) >>
  rpt strip_tac >> qpat_x_assum `!j. MEM j (fn_insts fn') ==> _` drule >>
  strip_tac
  >- (disj1_tac >> simp[] >> metis_tac[]) >>
  disj2_tac >> qexists_tac `i` >> simp[] >>
  irule sue_origin_rel_label_projection >> goal_assum (drule_at Any) >>
  metis_tac[]
QED

Theorem sue_expand_insts_supply_last:
  !insts s outs s'.
  insts <> [] /\ sue_expand_insts_supply dfg s insts = (outs,s') ==>
  outs <> [] /\
  (LAST outs).inst_opcode = (LAST insts).inst_opcode /\
  MAP get_label (LAST outs).inst_operands =
    MAP get_label (LAST insts).inst_operands
Proof
  Induct_on `insts` >> rpt gen_tac >> strip_tac
  >- gvs[] >>
  Cases_on `sue_expand_inst_supply dfg s h` >>
  Cases_on `sue_expand_insts_supply dfg r insts` >>
  gvs[sue_expand_insts_supply_def] >>
  drule sue_expand_inst_supply_nonempty >> strip_tac >>
  Cases_on `insts = []`
  >- (gvs[sue_expand_insts_supply_def] >>
      drule sue_expand_inst_supply_last >>
      drule sue_expand_inst_supply_labels >>
      simp[sue_operand_label_get_label]) >>
  first_x_assum drule_all >> strip_tac >>
  Cases_on `q'` >> gvs[] >>
  pure_rewrite_tac[GSYM listTheory.APPEND_ASSOC, listTheory.APPEND,
    listTheory.LAST_APPEND_CONS] >>
  simp[listTheory.LAST_DEF]
QED

Theorem sue_expand_block_supply_last:
  bb.bb_instructions <> [] /\
  sue_expand_block_supply dfg s bb = (bb',s') ==>
  bb'.bb_instructions <> [] /\
  (LAST bb'.bb_instructions).inst_opcode = (LAST bb.bb_instructions).inst_opcode /\
  MAP get_label (LAST bb'.bb_instructions).inst_operands =
    MAP get_label (LAST bb.bb_instructions).inst_operands
Proof
  strip_tac >>
  Cases_on `sue_expand_insts_supply dfg s bb.bb_instructions` >>
  gvs[sue_expand_block_supply_def] >>
  metis_tac[sue_expand_insts_supply_last]
QED

Theorem sue_expand_blocks_supply_member_forward:
  !bbs s bbs' s' bb.
  sue_expand_blocks_supply dfg s bbs = (bbs',s') /\ MEM bb bbs ==>
  ?bb' si sj. MEM bb' bbs' /\ sue_expand_block_supply dfg si bb = (bb',sj)
Proof
  Induct_on `bbs` >> rpt gen_tac >> strip_tac
  >- gvs[] >>
  Cases_on `sue_expand_block_supply dfg s h` >>
  Cases_on `sue_expand_blocks_supply dfg r bbs` >>
  gvs[sue_expand_blocks_supply_def] >> metis_tac[]
QED

(* Replay changes only the used-ID field of each accumulator. *)
Theorem sue_join_edge_used_ids[local]:
  sue_expand_phi_edge_supply bbs block_ids live (p,g,m,s) e = (q,h,n,t) ==>
  ?js. sue_expand_phi_edge_supply bbs block_ids live
    (p,g,m,s with irs_used_inst_ids := ids) e =
    (q,h,n,t with irs_used_inst_ids := js)
Proof
  PairCases_on `e` >> simp[sue_expand_phi_edge_supply_def] >>
  IF_CASES_TAC >- (strip_tac >> gvs[] >> qexists_tac `ids` >> simp[]) >>
  Cases_on `lookup_block e1 bbs` >> simp[]
  >- (strip_tac >> gvs[] >> qexists_tac `ids` >> simp[]) >>
  Cases_on `REVERSE x.bb_instructions` >> simp[]
  >- (strip_tac >> gvs[] >> qexists_tac `ids` >> simp[]) >>
  Cases_on `sue_alloc_assign_supply s (Var e2)` >> PairCases_on `r` >>
  drule sue_alloc_assign_supply_used_inst_ids >>
  disch_then (qspec_then `ids` assume_tac) >> strip_tac >> gvs[] >>
  qexists_tac `s.irs_next_inst :: ids` >> simp[]
QED

Theorem sue_join_edges_used_ids[local]:
  !es p g m s q h n t ids.
  FOLDL (sue_expand_phi_edge_supply bbs block_ids live) (p,g,m,s) es = (q,h,n,t) ==>
  ?js. FOLDL (sue_expand_phi_edge_supply bbs block_ids live)
    (p,g,m,s with irs_used_inst_ids := ids) es = (q,h,n,t with irs_used_inst_ids := js)
Proof
  Induct >> simp[] >- (rpt gen_tac >> qexists_tac `ids` >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  Cases_on `sue_expand_phi_edge_supply bbs block_ids live (p,g,m,s) h` >>
  PairCases_on `r` >>
  drule sue_join_edge_used_ids >> disch_then (qspec_then `ids` strip_assume_tac) >>
  gvs[] >> first_x_assum irule >> simp[]
QED

Theorem sue_join_inst_used_ids[local]:
  sue_expand_join_inst_supply bbs block_ids live (g,m,s) i = (h,n,t) ==>
  ?js. sue_expand_join_inst_supply bbs block_ids live
    (g,m,s with irs_used_inst_ids := ids) i = (h,n,t with irs_used_inst_ids := js)
Proof
  simp[sue_expand_join_inst_supply_def] >> IF_CASES_TAC
  >- (Cases_on `FOLDL (sue_expand_phi_edge_supply bbs block_ids live) (i,g,m,s)
         (MAPi (\i edge. (i,edge)) (phi_pairs i.inst_operands))` >>
      PairCases_on `r` >> drule sue_join_edges_used_ids >>
      disch_then (qspec_then `ids` strip_assume_tac) >> simp[] >> strip_tac >>
      gvs[] >> qexists_tac `js` >> simp[]) >>
  IF_CASES_TAC >- (strip_tac >> gvs[] >> qexists_tac `ids` >> simp[]) >>
  Cases_on `sue_expand_inst_supply g s i` >>
  drule sue_expand_inst_supply_used_inst_ids >>
  disch_then (qspec_then `ids` strip_assume_tac) >> simp[] >> strip_tac >>
  gvs[] >> qexists_tac `ids'` >> simp[]
QED

Theorem sue_join_fold_used_ids_gen[local]:
  (!g m s x h n t ids. f (g,m,s) x = (h,n,t) ==>
    ?js. f (g,m,s with irs_used_inst_ids := ids) x =
      (h,n,t with irs_used_inst_ids := js)) ==>
  !xs g m s h n t ids. FOLDL f (g,m,s) xs = (h,n,t) ==>
    ?js. FOLDL f (g,m,s with irs_used_inst_ids := ids) xs =
      (h,n,t with irs_used_inst_ids := js)
Proof
  strip_tac >> Induct >> simp[] >- (rpt gen_tac >> qexists_tac `ids` >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  Cases_on `f (g,m,s) h` >> PairCases_on `r` >>
  `?js. f (g,m,s with irs_used_inst_ids := ids) h =
         (q,r0,r1 with irs_used_inst_ids := js)` by metis_tac[] >>
  gvs[] >> first_x_assum irule >> simp[]
QED

Theorem sue_join_block_used_ids[local]:
  sue_join_block_step fn (g,m,s) bb = (h,n,t) ==>
  ?js. sue_join_block_step fn (g,m,s with irs_used_inst_ids := ids) bb =
    (h,n,t with irs_used_inst_ids := js)
Proof
  simp[sue_join_block_step_def] >> strip_tac >>
  drule_at (Pat `FOLDL _ _ _ = _`) sue_join_fold_used_ids_gen >>
  simp[sue_join_inst_used_ids]
QED

(* Replaying allocation with a repaired used instruction-ID set. *)
Theorem sue_expand_function_supply_used_inst_ids:
  FST (sue_expand_function_supply (s with irs_used_inst_ids := ids) fn) =
  FST (sue_expand_function_supply s fn)
Proof
  Cases_on `EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn)`
  >- (Cases_on `sue_expand_blocks_supply (dfg_build_function fn) s fn.fn_blocks` >>
      drule sue_expand_blocks_supply_used_inst_ids >>
      disch_then (qspec_then `ids` strip_assume_tac) >>
      simp[sue_expand_function_supply_def]) >>
  Cases_on `sue_join_fold fn s` >> PairCases_on `r` >>
  `?js. sue_join_fold fn (s with irs_used_inst_ids := ids) =
      (q,r0,r1 with irs_used_inst_ids := js)` by
    (gvs[sue_join_fold_def, Excl "NOT_EVERY"] >>
     drule_at (Pat `FOLDL _ _ _ = _`) sue_join_fold_used_ids_gen >>
     simp[sue_join_block_used_ids]) >>
  qpat_assum `sue_join_fold fn s = _`
    (mp_then (Pat `sue_join_fold _ _ = _`) mp_tac sue_expand_function_supply_join) >>
  (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
  qpat_assum `sue_join_fold fn (s with irs_used_inst_ids := ids) = _`
    (mp_then (Pat `sue_join_fold _ _ = _`) mp_tac sue_expand_function_supply_join) >>
  (impl_tac >- asm_rewrite_tac[]) >> simp[]
QED

Theorem sue_supply_replay:
  ir_supply_covers_fn s fn /\
  sue_expand_function_supply s fn = (fn',s') ==>
  ?t t'. ir_supply_covers_fn t fn /\ ir_supply_inst_ok t /\
    sue_expand_function_supply t fn = (fn',t')
Proof
  strip_tac >>
  qexists_tac `s with irs_used_inst_ids := fn_ir_inst_ids fn` >>
  mp_tac (Q.INST [`ids` |-> `fn_ir_inst_ids fn`]
    sue_expand_function_supply_used_inst_ids) >>
  Cases_on `sue_expand_function_supply
    (s with irs_used_inst_ids := fn_ir_inst_ids fn) fn` >>
  gvs[ir_supply_covers_fn_def, list_subset_def, ir_supply_inst_ok_def,
      listTheory.EVERY_MEM]
QED

Theorem sue_expand_ops_supply_use_origin:
  sue_expand_ops_supply dfg inst s ops idx = (assigns,new_ops,s') /\
  MEM (Var v) new_ops ==>
  MEM (Var v) ops \/ ?a. MEM a assigns /\ MEM v a.inst_outputs
Proof
  qid_spec_tac `s'` >> qid_spec_tac `new_ops` >> qid_spec_tac `assigns` >>
  qid_spec_tac `idx` >> qid_spec_tac `s` >> Induct_on `ops` >>
  simp[sue_expand_ops_supply_def] >> rpt gen_tac >> IF_CASES_TAC
  >- (Cases_on `sue_alloc_assign_supply s h` >> PairCases_on `r` >>
      Cases_on `sue_expand_ops_supply dfg inst r1 ops (idx+1)` >>
      PairCases_on `r` >> strip_tac >> gvs[] >> pop_assum strip_assume_tac
      >- (drule sue_alloc_assign_supply_copy >> strip_tac >> gvs[] >>
          disj2_tac >> qexists_tac `q` >> simp[]) >>
      metis_tac[]) >>
  Cases_on `sue_expand_ops_supply dfg inst s ops (idx+1)` >> PairCases_on `r` >>
  strip_tac >> gvs[] >> metis_tac[]
QED

Theorem sue_expand_inst_supply_use_origin:
  sue_expand_inst_supply dfg s inst = (out,s') /\
  k < LENGTH out /\ MEM (Var v) (EL k out).inst_operands ==>
  MEM (Var v) inst.inst_operands \/
  ?h. h < k /\ MEM v (EL h out).inst_outputs
Proof
  strip_tac >> drule sue_expand_inst_supply_copy_provenance >> strip_tac >>
  `out <> []` by metis_tac[sue_expand_inst_supply_nonempty] >>
  `out = FRONT out ++ [LAST out]` by simp[listTheory.APPEND_FRONT_LAST] >>
  qabbrev_tac `pre = FRONT out` >>
  `k < LENGTH pre \/ k = LENGTH pre` by
    (qpat_x_assum `k < LENGTH out` mp_tac >>
     qpat_x_assum `out = pre ++ _` (fn th => simp[Once th])) >>
  pop_assum strip_assume_tac
  >- (`MEM (EL k out) pre` by
        (qpat_x_assum `out = pre ++ _` (fn th => simp[Once th,listTheory.EL_APPEND_EQN]) >>
         metis_tac[listTheory.MEM_EL]) >>
      gvs[listTheory.EVERY_MEM] >> first_x_assum drule >> strip_tac >> gvs[]) >>
  `EL k out = LAST out` by
    (qpat_x_assum `out = pre ++ _` (fn th => simp[Once th,listTheory.EL_APPEND_EQN])) >>
  `MEM (Var v) (LAST out).inst_operands` by metis_tac[] >>
  drule_all listTheory.LIST_REL_MEM_IMP_R >> BETA_TAC >> strip_tac
  >- gvs[] >>
  disj2_tac >> qpat_x_assum `MEM a pre` mp_tac >> simp[Once listTheory.MEM_EL] >>
  disch_then (qx_choose_then `h` strip_assume_tac) >> qexists_tac `h` >> simp[] >>
  qpat_x_assum `out = pre ++ _` (fn th => simp[Once th,listTheory.EL_APPEND_EQN]) >> gvs[]
QED

Theorem sue_expand_inst_supply_phi:
  sue_expand_inst_supply dfg s inst = (out,s') /\
  MEM a out /\ a.inst_opcode = PHI ==>
  out = [inst] /\ a = inst /\ inst.inst_opcode = PHI
Proof
  strip_tac >>
  `inst.inst_opcode = PHI` by
    (CCONTR_TAC >> drule_at (Pat `sue_expand_inst_supply _ _ _ = _`)
      (Q.INST [`P` |-> `\x. x <> PHI`] sue_expand_inst_supply_opcodes) >>
     simp[listTheory.EXISTS_MEM] >> qexists_tac `a` >> simp[]) >>
  gvs[sue_expand_inst_supply_def,sue_should_skip_def]
QED

Theorem sue_expand_inst_supply_outputs_distinct:
  ir_supply_inst_ok s /\ ALL_DISTINCT inst.inst_outputs /\
  EVERY (\v. MEM v s.irs_used_vars) inst.inst_outputs /\
  sue_expand_inst_supply dfg s inst = (out,s') ==>
  ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) out)) /\
  !v. MEM v (FLAT (MAP (\i. i.inst_outputs) out)) /\
      MEM v s.irs_used_vars ==> MEM v inst.inst_outputs
Proof
  strip_tac >> drule_all sue_expand_inst_supply_segment >> strip_tac >>
  gvs[listTheory.MAP_APPEND, listTheory.FLAT_APPEND,
      listTheory.ALL_DISTINCT_APPEND, listTheory.EVERY_MEM] >>
  metis_tac[]
QED

Theorem sue_expand_inst_supply_outputs_covered:
  ir_supply_inst_ok s /\
  EVERY (\v. MEM v s.irs_used_vars) inst.inst_outputs /\
  sue_expand_inst_supply dfg s inst = (out,s') ==>
  EVERY (\v. MEM v s'.irs_used_vars)
    (FLAT (MAP (\i. i.inst_outputs) out))
Proof
  strip_tac >> drule_all sue_expand_inst_supply_segment >> strip_tac >>
  gvs[listTheory.MAP_APPEND, listTheory.FLAT_APPEND,
      listTheory.EVERY_MEM] >> metis_tac[]
QED

Theorem sue_expand_insts_supply_outputs_distinct:
  !insts dfg s out s'.
  ir_supply_inst_ok s /\
  ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) insts)) /\
  EVERY (\v. MEM v s.irs_used_vars)
    (FLAT (MAP (\i. i.inst_outputs) insts)) /\
  sue_expand_insts_supply dfg s insts = (out,s') ==>
  ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) out)) /\
  !v. MEM v (FLAT (MAP (\i. i.inst_outputs) out)) /\
      MEM v s.irs_used_vars ==>
      MEM v (FLAT (MAP (\i. i.inst_outputs) insts))
Proof
  Induct >> simp[sue_expand_insts_supply_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `sue_expand_inst_supply dfg s h` >>
  rename1 `sue_expand_inst_supply dfg s h = (head_out,s1)` >>
  Cases_on `sue_expand_insts_supply dfg s1 insts` >>
  rename1 `sue_expand_insts_supply dfg s1 insts = (tail_out,s2)` >>
  gvs[sue_expand_insts_supply_def, listTheory.ALL_DISTINCT_APPEND,
      listTheory.EVERY_APPEND] >>
  `sue_supply_extends s s1` by
    metis_tac[sue_expand_inst_supply_extends] >>
  `ir_supply_inst_ok s1` by gvs[sue_supply_extends_def] >>
  `!v. MEM v s.irs_used_vars ==> MEM v s1.irs_used_vars` by
    metis_tac[sue_supply_extends_members] >>
  `EVERY (\v. MEM v s1.irs_used_vars)
     (FLAT (MAP (\i. i.inst_outputs) insts))` by
    (gvs[listTheory.EVERY_MEM] >> metis_tac[]) >>
  drule_all sue_expand_inst_supply_outputs_distinct >> strip_tac >>
  drule_all sue_expand_inst_supply_outputs_covered >> strip_tac >>
  first_x_assum (qspecl_then [`dfg`,`s1`,`tail_out`,`s'`] mp_tac) >>
  simp[] >> strip_tac >>
  gvs[listTheory.MAP_APPEND, listTheory.FLAT_APPEND,
      listTheory.ALL_DISTINCT_APPEND, listTheory.EVERY_MEM] >>
  metis_tac[]
QED

Theorem sue_expand_insts_supply_outputs_covered:
  !insts dfg s out s'.
  ir_supply_inst_ok s /\
  EVERY (\v. MEM v s.irs_used_vars)
    (FLAT (MAP (\i. i.inst_outputs) insts)) /\
  sue_expand_insts_supply dfg s insts = (out,s') ==>
  EVERY (\v. MEM v s'.irs_used_vars)
    (FLAT (MAP (\i. i.inst_outputs) out))
Proof
  Induct >> simp[sue_expand_insts_supply_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `sue_expand_inst_supply dfg s h` >>
  rename1 `sue_expand_inst_supply dfg s h = (head_out,s1)` >>
  Cases_on `sue_expand_insts_supply dfg s1 insts` >>
  rename1 `sue_expand_insts_supply dfg s1 insts = (tail_out,s2)` >>
  gvs[sue_expand_insts_supply_def, listTheory.EVERY_APPEND] >>
  `sue_supply_extends s s1` by
    metis_tac[sue_expand_inst_supply_extends] >>
  `ir_supply_inst_ok s1` by gvs[sue_supply_extends_def] >>
  `!v. MEM v s.irs_used_vars ==> MEM v s1.irs_used_vars` by
    metis_tac[sue_supply_extends_members] >>
  `EVERY (\v. MEM v s1.irs_used_vars)
     (FLAT (MAP (\i. i.inst_outputs) insts))` by
    (gvs[listTheory.EVERY_MEM] >> metis_tac[]) >>
  drule_all sue_expand_inst_supply_outputs_covered >> strip_tac >>
  first_x_assum (qspecl_then [`dfg`,`s1`,`tail_out`,`s'`] mp_tac) >>
  simp[] >> strip_tac >>
  `sue_supply_extends s1 s'` by
    metis_tac[sue_expand_insts_supply_extends] >>
  drule sue_supply_extends_members >> strip_tac >>
  gvs[listTheory.MAP_APPEND, listTheory.FLAT_APPEND,
      listTheory.EVERY_MEM] >> metis_tac[]
QED

Theorem sue_expand_block_supply_outputs_distinct:
  ir_supply_inst_ok s /\
  ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions)) /\
  EVERY (\v. MEM v s.irs_used_vars)
    (FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions)) /\
  sue_expand_block_supply dfg s bb = (out,s') ==>
  ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) out.bb_instructions)) /\
  (!v. MEM v (FLAT (MAP (\i. i.inst_outputs) out.bb_instructions)) /\
       MEM v s.irs_used_vars ==>
       MEM v (FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions))) /\
  EVERY (\v. MEM v s'.irs_used_vars)
    (FLAT (MAP (\i. i.inst_outputs) out.bb_instructions))
Proof
  strip_tac >>
  Cases_on `sue_expand_insts_supply dfg s bb.bb_instructions` >>
  gvs[sue_expand_block_supply_def] >>
  metis_tac[sue_expand_insts_supply_outputs_distinct,
            sue_expand_insts_supply_outputs_covered]
QED

Theorem sue_expand_blocks_supply_outputs_distinct:
  !bbs dfg s out s'.
  ir_supply_inst_ok s /\
  ALL_DISTINCT (FLAT (MAP (\bb.
    FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions)) bbs)) /\
  EVERY (\v. MEM v s.irs_used_vars) (FLAT (MAP (\bb.
    FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions)) bbs)) /\
  sue_expand_blocks_supply dfg s bbs = (out,s') ==>
  ALL_DISTINCT (FLAT (MAP (\bb.
    FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions)) out)) /\
  !v. MEM v (FLAT (MAP (\bb.
        FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions)) out)) /\
      MEM v s.irs_used_vars ==>
      MEM v (FLAT (MAP (\bb.
        FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions)) bbs))
Proof
  Induct >> simp[sue_expand_blocks_supply_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `sue_expand_block_supply dfg s h` >>
  rename1 `sue_expand_block_supply dfg s h = (head_out,s1)` >>
  Cases_on `sue_expand_blocks_supply dfg s1 bbs` >>
  rename1 `sue_expand_blocks_supply dfg s1 bbs = (tail_out,s2)` >>
  gvs[sue_expand_blocks_supply_def, listTheory.ALL_DISTINCT_APPEND,
      listTheory.EVERY_APPEND] >>
  `sue_supply_extends s s1` by
    metis_tac[sue_expand_block_supply_extends] >>
  `ir_supply_inst_ok s1` by gvs[sue_supply_extends_def] >>
  `!v. MEM v s.irs_used_vars ==> MEM v s1.irs_used_vars` by
    metis_tac[sue_supply_extends_members] >>
  `EVERY (\v. MEM v s1.irs_used_vars) (FLAT (MAP (\bb.
     FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions)) bbs))` by
    (gvs[listTheory.EVERY_MEM] >> metis_tac[]) >>
  drule_all sue_expand_block_supply_outputs_distinct >> strip_tac >>
  first_x_assum (qspecl_then [`dfg`,`s1`,`tail_out`,`s'`] mp_tac) >>
  simp[] >> strip_tac >>
  gvs[listTheory.ALL_DISTINCT_APPEND, listTheory.EVERY_MEM] >>
  metis_tac[]
QED

Theorem sue_join_project_insts[local]:
  fn'.fn_blocks = MAP (\bb. bb with bb_instructions :=
    FLAT (MAP (sue_join_segment m) bb.bb_instructions)) fn.fn_blocks ==>
  fn_insts fn' = FLAT (MAP (sue_join_segment m) (fn_insts fn))
Proof
  simp[fn_insts_def, fn_insts_blocks_flat, listTheory.MAP_MAP_o,
       combinTheory.o_DEF, listTheory.MAP_FLAT, rich_listTheory.FLAT_FLAT]
QED

Theorem sue_flat_map_interleaved_distinct[local]:
  !xs. ALL_DISTINCT (MAP key xs) /\ ALL_DISTINCT (FLAT (MAP old xs)) /\
    (!i. MEM i xs ==> ALL_DISTINCT (fresh (key i))) /\
    (!k l v. k <> l /\ MEM v (fresh k) ==> ~MEM v (fresh l)) /\
    (!i j v. MEM i xs /\ MEM j xs /\ MEM v (fresh (key i)) ==> ~MEM v (old j)) ==>
  ALL_DISTINCT (FLAT (MAP (\i. fresh (key i) ++ old i) xs))
Proof
  Induct >> simp[listTheory.ALL_DISTINCT_APPEND,listTheory.MEM_MAP] >>
  rpt gen_tac >> strip_tac >> conj_tac
  >- (first_x_assum irule >> simp[] >> metis_tac[]) >>
  rpt strip_tac >> gvs[listTheory.MEM_FLAT,listTheory.MEM_MAP] >> metis_tac[]
QED

Theorem sue_expand_function_supply_ssa_form:
  fn_inst_ids_distinct fn /\
  ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\ ssa_form fn /\
  sue_expand_function_supply s fn = (fn',s') ==> ssa_form fn'
Proof
  strip_tac >>
  `!bbs. fn_insts_blocks bbs = FLAT (MAP (\bb. bb.bb_instructions) bbs)` by
    (Induct >> simp[fn_insts_blocks_def]) >>
  `EVERY (\v. MEM v s.irs_used_vars)
     (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn)))` by
    (gvs[ir_supply_covers_fn_def, list_subset_def, fn_ir_vars_def,
         block_ir_vars_def, inst_ir_vars_def, fn_insts_def,
         listTheory.EVERY_MEM, listTheory.MEM_FLAT,
         listTheory.MEM_MAP] >>
     metis_tac[inst_ir_vars_def, listTheory.MEM_FLAT,
               listTheory.MEM_MAP, listTheory.MEM_APPEND]) >>
  Cases_on `EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn)`
  >- (Cases_on `sue_expand_blocks_supply (dfg_build_function fn) s fn.fn_blocks` >>
      gvs[sue_expand_function_supply_def, ssa_form_def, fn_insts_def] >>
      drule sue_expand_blocks_supply_flat >> strip_tac >>
      drule_all sue_expand_insts_supply_outputs_distinct >> simp[]) >>
  Cases_on `sue_join_fold fn s` >> PairCases_on `r` >>
  rename1 `sue_join_fold fn s = (g,m,t)` >>
  drule_all sue_expand_function_supply_join >> strip_tac >>
  `fn_insts fn' = FLAT (MAP (sue_join_segment m) (fn_insts fn))` by
    (irule sue_join_project_insts >> gvs[]) >>
  `!i. MEM i (fn_insts fn) ==>
    FLAT (MAP (\a. a.inst_outputs) (sue_join_segment m i)) =
      sue_join_prefix_vars m i.inst_id ++ i.inst_outputs` by
    (rpt strip_tac >> drule_all singleUseExpansionJoinOriginTheory.sue_join_fold_segment_source >>
     strip_tac >> simp[GSYM sue_join_segment_prefix_vars,rich_listTheory.FRONT_APPEND_NOT_NIL]) >>
  `MAP (\x. FLAT (MAP (\a. a.inst_outputs) (sue_join_segment m x))) (fn_insts fn) =
   MAP (\x. sue_join_prefix_vars m x.inst_id ++ x.inst_outputs) (fn_insts fn)` by
    (irule listTheory.MAP_CONG >> simp[]) >>
  simp[ssa_form_def, listTheory.MAP_FLAT, rich_listTheory.FLAT_FLAT,
       listTheory.MAP_MAP_o, combinTheory.o_DEF] >>
  irule sue_flat_map_interleaved_distinct >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts fn))` by
    fs[fn_inst_ids_distinct_def, fn_insts_def, listTheory.MAP_FLAT,
       listTheory.MAP_MAP_o, combinTheory.o_DEF] >>
  drule_all sue_join_fold_vars_owned >> strip_tac >>
  fs[ssa_form_def, sue_join_vars_owned_def, listTheory.EVERY_MEM] >>
  reverse conj_tac >- metis_tac[] >>
  rpt strip_tac >>
  `MEM v s.irs_used_vars` by
    (first_x_assum irule >> simp[listTheory.MEM_FLAT,listTheory.MEM_MAP] >> metis_tac[]) >>
  `MEM v (FLAT (MAP (\a. a.inst_outputs) (FRONT (sue_join_segment m i))))` by
    simp[sue_join_segment_prefix_vars] >>
  qpat_x_assum `MEM v (FLAT _)` (strip_assume_tac o
    SIMP_RULE std_ss [listTheory.MEM_FLAT,listTheory.MEM_MAP]) >>
  gvs[] >> drule_all sue_join_fold_copy_fresh >> simp[]
QED

Theorem sue_function_syntax_member:
  wf_function fn /\ sue_expand_function_supply s fn = (fn',s') /\
  MEM bb fn.fn_blocks ==>
  ?segs. MEM (bb with bb_instructions := FLAT segs) fn'.fn_blocks /\
    LIST_REL sue_seg_syntax bb.bb_instructions segs
Proof
  strip_tac >> `lookup_block bb.bb_label fn.fn_blocks = SOME bb` by
    (irule MEM_lookup_block >> fs[fn_labels_def,wf_function_def]) >>
  drule_all sue_function_lookup_syntax >> strip_tac >>
  qexists_tac `segs` >> simp[] >> metis_tac[lookup_block_MEM]
QED

Theorem sue_function_syntax_member_back:
  wf_function fn /\ sue_expand_function_supply s fn = (fn',s') /\
  MEM bb' fn'.fn_blocks ==>
  ?bb segs. MEM bb fn.fn_blocks /\
    bb' = bb with bb_instructions := FLAT segs /\
    LIST_REL sue_seg_syntax bb.bb_instructions segs
Proof
  strip_tac >> drule sue_expand_function_supply_labels >> strip_tac >>
  `lookup_block bb'.bb_label fn'.fn_blocks = SOME bb'` by
    (irule MEM_lookup_block >> fs[fn_labels_def,wf_function_def]) >>
  `?bb. lookup_block bb'.bb_label fn.fn_blocks = SOME bb` by
    (Cases_on `lookup_block bb'.bb_label fn.fn_blocks` >> simp[] >>
     `lookup_block bb'.bb_label fn'.fn_blocks = NONE` by
       fs[cfgTransformPropsTheory.lookup_block_NONE,GSYM fn_labels_def] >> gvs[]) >>
  drule_all sue_function_lookup_syntax >> strip_tac >>
  qexistsl [`bb`,`segs`] >> gvs[] >> metis_tac[lookup_block_MEM]
QED

Theorem sue_expand_function_supply_cfg_edge:
  wf_function fn /\ sue_expand_function_supply s fn = (fn',s') ==>
  !a b. fn_cfg_edge fn' a b <=> fn_cfg_edge fn a b
Proof
  rpt strip_tac >> simp[fn_cfg_edge_def] >> eq_tac >> strip_tac
  >- (drule_all sue_function_syntax_member_back >> strip_tac >>
      qexists_tac `bb'` >> gvs[sue_segs_syntax_bb_succs]) >>
  drule_all sue_function_syntax_member >> strip_tac >>
  qexists_tac `bb with bb_instructions := FLAT segs` >>
  gvs[sue_segs_syntax_bb_succs]
QED

Theorem sue_expand_function_supply_entry_label:
  sue_expand_function_supply s fn = (fn',s') ==>
  fn_entry_label fn' = fn_entry_label fn
Proof
  strip_tac >> drule sue_expand_function_supply_labels >> strip_tac >>
  Cases_on `fn.fn_blocks` >> Cases_on `fn'.fn_blocks` >>
  gvs[fn_labels_def,fn_entry_label_def,entry_block_def]
QED

Theorem sue_expand_function_supply_reachable:
  wf_function fn /\ sue_expand_function_supply s fn = (fn',s') ==>
  !lbl. fn_reachable fn' lbl <=> fn_reachable fn lbl
Proof
  strip_tac >> drule_all sue_expand_function_supply_cfg_edge >> strip_tac >>
  drule sue_expand_function_supply_entry_label >> strip_tac >>
  `fn_cfg_edge fn' = fn_cfg_edge fn` by simp[FUN_EQ_THM] >>
  simp[fn_reachable_def]
QED

Theorem sue_expand_function_supply_path:
  wf_function fn /\ sue_expand_function_supply s fn = (fn',s') ==>
  !path. is_fn_path fn' path <=> is_fn_path fn path
Proof
  strip_tac >> drule_all sue_expand_function_supply_cfg_edge >> strip_tac >>
  Induct >> simp[is_fn_path_def] >>
  Cases_on `path` >> gvs[is_fn_path_def]
QED

Theorem sue_expand_function_supply_dominates:
  wf_function fn /\ sue_expand_function_supply s fn = (fn',s') ==>
  !d n. fn_dominates fn' d n <=> fn_dominates fn d n
Proof
  strip_tac >>
  drule_all sue_expand_function_supply_reachable >> strip_tac >>
  drule sue_expand_function_supply_entry_label >> strip_tac >>
  drule_all sue_expand_function_supply_path >> strip_tac >>
  simp[fn_dominates_def]
QED

Theorem sue_expand_function_supply_all_reachable:
  wf_function fn /\ all_reachable fn /\ sue_expand_function_supply s fn = (fn',s') ==>
  all_reachable fn'
Proof
  strip_tac >> drule_all sue_expand_function_supply_reachable >> strip_tac >>
  simp[all_reachable_def] >> rpt strip_tac >>
  drule_all sue_function_syntax_member_back >> strip_tac >>
  gvs[all_reachable_def]
QED

Theorem sue_reachable_self_dominates:
  fn_reachable fn lbl ==> fn_dominates fn lbl lbl
Proof
  simp[fn_dominates_def] >> rpt strip_tac >>
  Cases_on `path` >> gvs[rich_listTheory.MEM_LAST]
QED

Theorem sue_segment_position_bound:
  i < LENGTH segs /\ j < LENGTH (EL i segs) ==>
  sue_segment_offset segs i + j < LENGTH (FLAT segs)
Proof
  strip_tac >>
  `sue_segment_offset segs (SUC i) <= LENGTH (FLAT segs)` by
    (irule sue_segment_offset_bound >> simp[]) >>
  drule sue_segment_offset_suc >> simp[]
QED

Theorem sue_segment_positions_ordered:
  i < j /\ j < LENGTH segs /\
  h < LENGTH (EL i segs) ==>
  sue_segment_offset segs i + h < sue_segment_offset segs j + k
Proof
  strip_tac >>
  `sue_segment_offset segs (SUC i) <= sue_segment_offset segs j` by
    (irule sue_segment_offset_mono >> simp[]) >>
  `i < LENGTH segs` by decide_tac >>
  drule sue_segment_offset_suc >> simp[]
QED

Theorem sue_segments_supply_last_outputs:
  sue_segments_supply dfg s insts = (segs,s') /\ i < LENGTH insts ==>
  sue_segment_offset segs i + (LENGTH (EL i segs) - 1) < LENGTH (FLAT segs) /\
  (EL (sue_segment_offset segs i + (LENGTH (EL i segs) - 1))
      (FLAT segs)).inst_outputs = (EL i insts).inst_outputs
Proof
  strip_tac >>
  drule sue_segments_supply_length >> strip_tac >>
  drule_all sue_segments_supply_index >> strip_tac >>
  drule sue_expand_inst_supply_nonempty >> strip_tac >>
  `LENGTH (EL i segs) - 1 < LENGTH (EL i segs)` by
    (Cases_on `EL i segs` >> gvs[]) >>
  conj_tac
  >- (irule sue_segment_position_bound >> simp[]) >>
  simp[sue_segment_offset_el] >>
  drule sue_expand_inst_supply_last >> strip_tac >>
  gvs[listTheory.LAST_EL, arithmeticTheory.PRE_SUB1]
QED

Theorem sue_segments_supply_use_origin:
  sue_segments_supply dfg s insts = (segs,s') /\
  k < LENGTH (FLAT segs) /\
  MEM (Var v) (EL k (FLAT segs)).inst_operands ==>
  (?i j. i < LENGTH insts /\ j < LENGTH (EL i segs) /\
     k = sue_segment_offset segs i + j /\
     MEM (Var v) (EL i insts).inst_operands) \/
  ?h. h < k /\ MEM v (EL h (FLAT segs)).inst_outputs
Proof
  strip_tac >> drule_all sue_segment_interior >> strip_tac >>
  drule sue_segments_supply_length >> strip_tac >>
  `i < LENGTH insts` by decide_tac >>
  drule_all sue_segments_supply_index >> strip_tac >>
  `EL k (FLAT segs) = EL j (EL i segs)` by
    metis_tac[sue_segment_offset_el] >>
  qpat_x_assum `MEM (Var v) (EL k (FLAT segs)).inst_operands` mp_tac >>
  asm_rewrite_tac[] >> strip_tac >>
  drule_all sue_expand_inst_supply_use_origin >> strip_tac
  >- (disj1_tac >> qexistsl [`i`,`j`] >> simp[]) >>
  disj2_tac >> qexists_tac `sue_segment_offset segs i + h` >>
  `h < LENGTH (EL i segs)` by decide_tac >>
  simp[sue_segment_offset_el]
QED

Theorem sue_segments_supply_definition_before:
  sue_segments_supply dfg s insts = (segs,s') /\
  i < j /\ j < LENGTH insts /\ k < LENGTH (EL j segs) ==>
  ?h. h < sue_segment_offset segs j + k /\
      h < LENGTH (FLAT segs) /\
      (EL h (FLAT segs)).inst_outputs = (EL i insts).inst_outputs
Proof
  strip_tac >>
  drule sue_segments_supply_length >> strip_tac >>
  `i < LENGTH insts` by decide_tac >>
  drule_all sue_segments_supply_last_outputs >> strip_tac >>
  qexists_tac `sue_segment_offset segs i + (LENGTH (EL i segs) - 1)` >>
  `LENGTH (EL i segs) - 1 < LENGTH (EL i segs)` by
    (drule_all sue_segments_supply_index >> strip_tac >>
     drule sue_expand_inst_supply_nonempty >>
     Cases_on `EL i segs` >> simp[]) >>
  metis_tac[sue_segment_positions_ordered]
QED

Theorem sue_segments_supply_endpoint_outputs:
  sue_segments_supply dfg s insts = (segs,s') /\
  MEM inst insts /\ MEM v inst.inst_outputs ==>
  ?h. h < LENGTH (FLAT segs) /\ MEM v (EL h (FLAT segs)).inst_outputs
Proof
  strip_tac >>
  qpat_x_assum `MEM inst insts` mp_tac >> simp[Once listTheory.MEM_EL] >>
  disch_then (qx_choose_then `i` strip_assume_tac) >>
  drule_all sue_segments_supply_last_outputs >> strip_tac >>
  qexists_tac `sue_segment_offset segs i + (LENGTH (EL i segs) - 1)` >>
  gvs[]
QED

Theorem sue_segments_supply_phi:
  sue_segments_supply dfg s insts = (segs,s') /\
  k < LENGTH (FLAT segs) /\ (EL k (FLAT segs)).inst_opcode = PHI ==>
  ?i. i < LENGTH insts /\ EL k (FLAT segs) = EL i insts /\
      EL i segs = [EL i insts]
Proof
  strip_tac >> drule_all sue_segment_interior >> strip_tac >>
  drule sue_segments_supply_length >> strip_tac >>
  `i < LENGTH insts` by decide_tac >>
  drule_all sue_segments_supply_index >> strip_tac >>
  `EL k (FLAT segs) = EL j (EL i segs)` by
    metis_tac[sue_segment_offset_el] >>
  `MEM (EL k (FLAT segs)) (EL i segs)` by
    metis_tac[listTheory.MEM_EL] >>
  drule_all sue_expand_inst_supply_phi >> strip_tac >>
  qexists_tac `i` >> simp[]
QED

Theorem sue_expand_block_supply_output_member:
  sue_expand_block_supply dfg s bb = (bb',s') /\
  MEM inst bb.bb_instructions /\ MEM v inst.inst_outputs ==>
  ?inst'. MEM inst' bb'.bb_instructions /\ MEM v inst'.inst_outputs
Proof
  strip_tac >> Cases_on `sue_segments_supply dfg s bb.bb_instructions` >>
  drule sue_segments_supply_flat >> strip_tac >>
  gvs[sue_expand_block_supply_def] >>
  drule_all sue_segments_supply_endpoint_outputs >> strip_tac >>
  qexists_tac `EL h (FLAT q)` >> simp[] >>
  metis_tac[listTheory.MEM_EL]
QED

Theorem sue_syntax_last_outputs:
  LIST_REL sue_seg_syntax insts segs /\ i < LENGTH insts ==>
  i < LENGTH segs /\
  LENGTH (EL i segs) - 1 < LENGTH (EL i segs) /\
  sue_segment_offset segs i + (LENGTH (EL i segs) - 1) < LENGTH (FLAT segs) /\
  (EL (sue_segment_offset segs i + (LENGTH (EL i segs) - 1))
    (FLAT segs)).inst_outputs = (EL i insts).inst_outputs
Proof
  simp[listTheory.LIST_REL_EL_EQN] >> strip_tac >>
  first_x_assum (qspec_then `i` mp_tac) >> simp[sue_seg_syntax_def] >> strip_tac >>
  `i < LENGTH segs` by decide_tac >>
  `LENGTH (EL i segs) - 1 < LENGTH (EL i segs)` by simp[] >>
  `sue_segment_offset segs i + (LENGTH (EL i segs) - 1) < LENGTH (FLAT segs)` by
    (irule sue_segment_position_bound >> asm_rewrite_tac[]) >>
  `EL (sue_segment_offset segs i + (LENGTH (EL i segs) - 1)) (FLAT segs) =
    EL (LENGTH (EL i segs) - 1) (EL i segs)` by
    (irule sue_segment_offset_el >> asm_rewrite_tac[]) >>
  simp[listTheory.EL_APPEND_EQN]
QED

Theorem sue_syntax_output_member:
  LIST_REL sue_seg_syntax insts segs /\ MEM i insts ==>
  ?j. MEM j (FLAT segs) /\ j.inst_outputs = i.inst_outputs
Proof
  simp[Once listTheory.MEM_EL] >> strip_tac >> gvs[] >>
  drule_all sue_syntax_last_outputs >> strip_tac >>
  goal_assum (drule_at Any) >> irule listTheory.EL_MEM >> asm_rewrite_tac[]
QED

Theorem sue_function_output_member:
  wf_function fn /\ sue_expand_function_supply s fn = (fn',s') /\
  MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions ==>
  ?bb' j. MEM bb' fn'.fn_blocks /\ bb'.bb_label = bb.bb_label /\
    MEM j bb'.bb_instructions /\ j.inst_outputs = i.inst_outputs
Proof
  strip_tac >> drule_all sue_function_syntax_member >> strip_tac >>
  drule_all sue_syntax_output_member >> strip_tac >>
  qexistsl [`bb with bb_instructions := FLAT segs`,`j`] >> simp[]
QED

Theorem sue_expand_function_supply_available_endpoint:
  wf_function fn /\ sue_expand_function_supply s fn = (fn',s') /\
  target'.bb_label = target.bb_label /\
  def_available_at fn target NONE v ==>
  def_available_at fn' target' NONE v
Proof
  strip_tac >> drule_all sue_expand_function_supply_dominates >> strip_tac >>
  qpat_x_assum `def_available_at fn target NONE v` mp_tac >>
  simp[def_available_at_def] >> strip_tac >>
  drule_all sue_function_output_member >> strip_tac >>
  qexistsl [`bb'`,`j`] >> simp[]
QED

Theorem sue_available_local:
  MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label /\
  h < k /\ k < LENGTH bb.bb_instructions /\
  MEM v (EL h bb.bb_instructions).inst_outputs ==>
  def_available_at fn bb (SOME (EL k bb.bb_instructions)) v
Proof
  strip_tac >> drule sue_reachable_self_dominates >> strip_tac >>
  simp[def_available_at_def] >>
  qexistsl [`bb`,`EL h bb.bb_instructions`] >> simp[] >>
  conj_tac >- metis_tac[listTheory.MEM_EL, arithmeticTheory.LESS_TRANS] >>
  qexistsl [`h`,`k`] >> simp[]
QED

Theorem sue_phi_pair_labels:
  !ps qs. LIST_REL R ps qs /\ (!p q. R p q ==> FST q = FST p) ==>
    MAP FST qs = MAP FST ps
Proof
  Induct >> Cases_on `qs` >> simp[] >> metis_tac[]
QED

Theorem sue_phi_label_member[local]:
  (?p. MEM p ps /\ FST p = l) <=> MEM l (MAP FST ps)
Proof
  simp[listTheory.MEM_MAP] >> metis_tac[]
QED

Theorem sue_phi_edge_uses_transport[local]:
  wf_function fn /\ sue_expand_function_supply s fn = (fn',s') /\
  bb'.bb_label = bb.bb_label /\ phi_edge_uses_wf fn bb inst /\
  phi_well_formed j.inst_operands /\
  LIST_REL (\p q. FST q = FST p /\ (SND q = SND p \/
    ?a pred. lookup_block (FST p) fn'.fn_blocks = SOME pred /\
             MEM a pred.bb_instructions /\ a.inst_outputs = [SND q]))
    (phi_pairs inst.inst_operands) (phi_pairs j.inst_operands) ==>
  phi_edge_uses_wf fn' bb' j
Proof
  strip_tac >> drule_all sue_expand_function_supply_cfg_edge >> strip_tac >>
  drule sue_phi_pair_labels >> simp[] >> strip_tac >>
  fs[phi_edge_uses_wf_def,sue_phi_label_member] >>
  rpt strip_tac >> drule_all listTheory.LIST_REL_MEM_IMP_R >>
  BETA_TAC >> strip_tac >> PairCases_on `x` >> gvs[]
  >- (qpat_assum `!pred v. MEM (pred,v) _ ==> _` drule >> strip_tac >>
      drule_all sue_function_syntax_member >> strip_tac >>
      qexists_tac `pred_bb with bb_instructions := FLAT segs` >> simp[] >>
      irule sue_expand_function_supply_available_endpoint >>
      qexistsl [`fn`,`s`,`s'`,`pred_bb`] >> simp[]) >>
  `MEM pred' fn'.fn_blocks /\ pred'.bb_label = pred` by
    metis_tac[lookup_block_MEM,lookup_block_label] >>
  qpat_assum `!p w. MEM (p,w) (phi_pairs inst.inst_operands) ==> _`
    (qspecl_then [`pred`,`x1`] mp_tac) >>
  (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
  qexists_tac `pred'` >> simp[] >>
  simp[def_available_at_def] >> qexistsl [`pred'`,`a`] >> simp[] >>
  irule sue_reachable_self_dominates >>
  drule_all sue_expand_function_supply_reachable >> simp[] >>
  qpat_x_assum `def_available_at fn pred_bb NONE x1` mp_tac >>
  rw[def_available_at_def,fn_dominates_def] >> asm_rewrite_tac[]
QED

Theorem sue_expand_function_supply_phi_edge_uses:
  wf_function fn /\
  sue_expand_function_supply s fn = (fn',s') /\
  MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
  inst.inst_opcode = PHI /\ phi_edge_uses_wf fn bb inst /\
  MEM bb' fn'.fn_blocks /\ bb'.bb_label = bb.bb_label /\
  MEM inst' bb'.bb_instructions /\ inst'.inst_id = inst.inst_id /\
  inst'.inst_opcode = PHI ==>
  phi_edge_uses_wf fn' bb' inst'
Proof
  strip_tac >>
  `MEM inst (fn_insts fn) /\ MEM inst' (fn_insts fn')` by
    metis_tac[venomFnInstsProofsTheory.MEM_fn_insts] >>
  `~EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn)` by
    (simp[listTheory.EXISTS_MEM] >> qexists_tac `inst` >> simp[]) >>
  Cases_on `sue_join_fold fn s` >> PairCases_on `r` >>
  rename1 `sue_join_fold fn s = (g,m,t)` >>
  drule_all sue_expand_function_supply_join >> strip_tac >>
  `?i. MEM i (fn_insts fn) /\ MEM inst' (sue_join_segment m i)` by
    (qpat_x_assum `MEM inst' (fn_insts fn')` mp_tac >>
     gvs[sue_join_mem_projected] >> metis_tac[venomFnInstsProofsTheory.MEM_fn_insts]) >>
  `i = inst` by
    (drule_all sue_join_seg_syntax >>
     disch_then (strip_assume_tac o REWRITE_RULE [sue_seg_syntax_def]) >>
     `~MEM inst' pre` by
       (strip_tac >> qpat_x_assum `EVERY _ pre`
          (qspec_then `inst'` mp_tac o REWRITE_RULE [listTheory.EVERY_MEM]) >> simp[]) >>
     `inst'.inst_id = i.inst_id` by gvs[] >>
     fs[wf_function_def] >> metis_tac[venomInstIdsPropsTheory.fn_inst_ids_distinct_inj]) >>
  qpat_x_assum `i = inst` SUBST_ALL_TAC >>
  `t = s'` by metis_tac[pairTheory.PAIR_EQ] >>
  qpat_x_assum `t = s'` SUBST_ALL_TAC >>
  drule_all sue_join_fold_phi_edge_copy >> strip_tac >>
  `inst'.inst_operands = ops` by
    (qpat_x_assum `MEM inst' (sue_join_segment m inst)` mp_tac >> simp[] >>
     disch_then SUBST1_TAC >> simp[]) >>
  `phi_well_formed inst.inst_operands` by fs[phi_edge_uses_wf_def] >>
  fs[sue_join_phi_alignment_def,Excl "NOT_EVERY"] >>
  irule sue_phi_edge_uses_transport >> simp[] >>
  qexistsl [`bb`,`fn`,`inst`,`s`,`s'`] >> simp[] >>
  irule listTheory.LIST_REL_mono >> goal_assum (drule_at Any) >>
  qx_genl_tac [`p`,`q`] >> PairCases_on `p` >> PairCases_on `q` >>
  simp[] >> strip_tac >> simp[] >>
  drule_all sue_join_edge_placed_expanded >> strip_tac >>
  `lookup_block p0 fn'.fn_blocks = SOME bb''` by metis_tac[] >>
  `MEM bb'' fn'.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `?old segs. MEM old fn.fn_blocks /\
      bb'' = old with bb_instructions := FLAT segs /\
      LIST_REL sue_seg_syntax old.bb_instructions segs` by
    (irule sue_function_syntax_member_back >> asm_rewrite_tac[] >>
     qexistsl [`fn'`,`s`,`s'`] >> asm_rewrite_tac[]) >>
  `bb''.bb_instructions <> []` by
    (gvs[] >> drule sue_segs_syntax_nonempty >>
     fs[wf_function_def,bb_well_formed_def] >> metis_tac[]) >>
  disj2_tac >> qexistsl [`a`,`bb''`] >> simp[] >>
  irule rich_listTheory.MEM_FRONT_NOT_NIL >> gvs[]
QED

Theorem sue_function_available_at_segment:
  sue_expand_function_supply s fn = (fn',s') /\ wf_function fn /\
  MEM bb fn.fn_blocks /\ MEM bb' fn'.fn_blocks /\
  bb'.bb_label = bb.bb_label /\
  LIST_REL sue_seg_syntax bb.bb_instructions segs /\
  bb'.bb_instructions = FLAT segs /\
  j < LENGTH bb.bb_instructions /\ k < LENGTH (EL j segs) /\
  def_available_at fn bb (SOME (EL j bb.bb_instructions)) v ==>
  def_available_at fn' bb'
    (SOME (EL (sue_segment_offset segs j + k) bb'.bb_instructions)) v
Proof
  strip_tac >> drule_all sue_expand_function_supply_dominates >> strip_tac >>
  `!a b. MEM a fn.fn_blocks /\ MEM b fn.fn_blocks /\
     a.bb_label = b.bb_label ==> a = b` by
    metis_tac[venomExecProofsTheory.same_label_same_block] >>
  `fn_inst_ids_distinct fn` by fs[wf_function_def] >>
  `j < LENGTH segs` by fs[listTheory.LIST_REL_EL_EQN] >>
  `sue_segment_offset segs j + k < LENGTH (FLAT segs)` by
    (irule sue_segment_position_bound >> simp[]) >>
  qpat_x_assum `def_available_at fn bb _ v` mp_tac >>
  simp[def_available_at_def] >> strip_tac >>
  Cases_on `def_bb = bb`
  >- (gvs[] >>
      `j' = j` by metis_tac[venomExecProofsTheory.inst_ids_el_eq] >>
      qpat_x_assum `j' = j` SUBST_ALL_TAC >>
      `i < LENGTH bb.bb_instructions` by Omega.OMEGA_TAC >>
      qpat_assum `i < LENGTH bb.bb_instructions` (mp_then Any mp_tac sue_syntax_last_outputs) >>
      disch_then (qspec_then `segs` mp_tac) >>
      (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
      qabbrev_tac `h = sue_segment_offset segs i + (LENGTH (EL i segs) - 1)` >>
      `h < sue_segment_offset segs j + k` by
        (qpat_x_assum `Abbrev (h = _)` (SUBST1_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
         irule sue_segment_positions_ordered >> asm_rewrite_tac[]) >>
      qexistsl [`bb'`,`EL h (FLAT segs)`] >> gvs[] >>
      conj_tac >- (irule listTheory.EL_MEM >> Omega.OMEGA_TAC) >>
      qexistsl [`h`,`sue_segment_offset segs j + k`] >>
      asm_rewrite_tac[] >> simp[]) >>
  drule_all sue_function_output_member >> strip_tac >>
  qexistsl [`bb''`,`j'`] >> simp[] >> metis_tac[]
QED

Theorem sue_expand_function_supply_available_ordinary:
  sue_expand_function_supply s fn = (fn',s') /\ wf_function fn /\
  MEM bb fn.fn_blocks /\ MEM bb' fn'.fn_blocks /\
  bb'.bb_label = bb.bb_label /\
  sue_segments_supply (dfg_build_function fn) si bb.bb_instructions = (segs,sj) /\
  bb'.bb_instructions = FLAT segs /\
  j < LENGTH bb.bb_instructions /\ k < LENGTH (EL j segs) /\
  def_available_at fn bb (SOME (EL j bb.bb_instructions)) v ==>
  def_available_at fn' bb'
    (SOME (EL (sue_segment_offset segs j + k) bb'.bb_instructions)) v
Proof
  strip_tac >> drule sue_segments_supply_syntax >> strip_tac >>
  irule sue_function_available_at_segment >> asm_rewrite_tac[] >>
  qexistsl [`bb`,`fn`,`s`,`s'`] >> asm_rewrite_tac[]
QED

Theorem sue_block_seg_syntax:
  sue_block_seg_rel dfg s fn' i seg ==> sue_seg_syntax i seg
Proof
  Cases_on `i.inst_opcode = PHI` >> simp[sue_block_seg_rel_def]
  >- (strip_tac >> pure_rewrite_tac[sue_seg_syntax_def] >>
      qexistsl [`[]`,`ops`] >> simp[]) >>
  strip_tac >> drule sue_expand_inst_seg_syntax >>
  simp[sue_seg_syntax_def] >> strip_tac >>
  qexists_tac `ops` >>
  fs[rich_listTheory.FRONT_APPEND,rich_listTheory.LAST_APPEND,
     listTheory.EVERY_APPEND,listTheory.EVERY_MEM] >>
  metis_tac[]
QED

Theorem sue_seg_index_use[local]:
  sue_block_seg_rel dfg s fn' i seg /\ sue_segment_copies fn s i seg /\
  k < LENGTH seg /\ (EL k seg).inst_opcode <> PHI /\
  MEM (Var v) (EL k seg).inst_operands ==>
  sue_copy_origin fn i (Var v) \/
  ?h. h < k /\ MEM v (EL h seg).inst_outputs
Proof
  strip_tac >> drule sue_block_seg_shape >> strip_tac >>
  Cases_on `k < LENGTH (FRONT seg)`
  >- (`EL k (FRONT seg) = EL k seg` by (irule rich_listTheory.EL_FRONT >> simp[listTheory.NULL_EQ]) >>
      fs[sue_segment_copies_def,listTheory.EVERY_MEM] >>
      qpat_assum `!a. MEM a (FRONT seg) ==> ?op v'. _`
        (qspec_then `EL k (FRONT seg)` mp_tac) >>
      (impl_tac >- simp[listTheory.EL_MEM]) >> strip_tac >> gvs[]) >>
  `k = LENGTH seg - 1` by (fs[listTheory.LENGTH_FRONT] >> Omega.OMEGA_TAC) >>
  `LAST seg = EL k seg` by simp[listTheory.LAST_EL, arithmeticTheory.PRE_SUB1] >>
  `i.inst_opcode <> PHI` by metis_tac[] >>
  drule_all sue_block_seg_operand_provenance >> strip_tac >>
  `MEM (Var v) (LAST seg).inst_operands` by
    (qpat_assum `LAST seg = _` (fn th => rewrite_tac[th]) >> FIRST_ASSUM ACCEPT_TAC) >>
  drule_all listTheory.LIST_REL_MEM_IMP_R >> BETA_TAC >> strip_tac
  >- simp[sue_copy_origin_def] >>
  disj2_tac >> qpat_x_assum `MEM a (FRONT seg)` mp_tac >>
  simp[Once listTheory.MEM_EL] >> disch_then (qx_choose_then `h` strip_assume_tac) >>
  `EL h (FRONT seg) = EL h seg` by (irule rich_listTheory.EL_FRONT >> simp[listTheory.NULL_EQ]) >>
  qexists_tac `h` >> fs[listTheory.LENGTH_FRONT] >> Omega.OMEGA_TAC
QED

Theorem sue_segment_phi_index[local]:
  sue_block_seg_rel dfg s fn' i seg /\ j < LENGTH seg /\
  (EL j seg).inst_opcode = PHI ==>
  i.inst_opcode = PHI /\ (EL j seg).inst_id = i.inst_id
Proof
  strip_tac >> Cases_on `i.inst_opcode = PHI`
  >- (drule_all sue_block_seg_phi >> strip_tac >> gvs[]) >>
  drule_all sue_block_seg_nonphi >> rewrite_tac[listTheory.EVERY_EL] >>
  disch_then (qspec_then `j` mp_tac) >> simp[]
QED

Theorem sue_segment_use_available[local]:
  wf_function fn /\ fn_inst_wf fn /\ def_dominates_uses fn /\
  sue_expand_function_supply s fn = (fn',s') /\
  MEM bb fn.fn_blocks /\ MEM bb' fn'.fn_blocks /\
  bb'.bb_label = bb.bb_label /\ fn_reachable fn' bb'.bb_label /\
  bb'.bb_instructions = FLAT segs /\
  LIST_REL (sue_block_seg_rel (dfg_build_function fn) s fn') bb.bb_instructions segs /\
  i < LENGTH bb.bb_instructions /\ j < LENGTH (EL i segs) /\
  sue_segment_copies fn s (EL i bb.bb_instructions) (EL i segs) /\
  (EL j (EL i segs)).inst_opcode <> PHI /\
  MEM (Var v) (EL j (EL i segs)).inst_operands ==>
  def_available_at fn' bb'
    (SOME (EL (sue_segment_offset segs i + j) bb'.bb_instructions)) v
Proof
  strip_tac >> drule sue_block_segs_shape >> strip_tac >>
  `sue_block_seg_rel (dfg_build_function fn) s fn'
     (EL i bb.bb_instructions) (EL i segs)` by fs[listTheory.LIST_REL_EL_EQN] >>
  drule_all sue_seg_index_use >> strip_tac
  >- (`def_available_at fn bb (SOME (EL i bb.bb_instructions)) v` by
        (irule sue_copy_origin_available >> simp[listTheory.EL_MEM]) >>
      irule sue_function_available_at_segment >> asm_rewrite_tac[] >>
      qexistsl [`bb`,`fn`,`s`,`s'`] >> asm_rewrite_tac[] >>
      irule listTheory.LIST_REL_mono >> goal_assum (drule_at Any) >>
      rpt strip_tac >> drule sue_block_seg_syntax >> simp[]) >>
  `i < LENGTH segs /\ h < LENGTH (EL i segs)` by Omega.OMEGA_TAC >>
  irule sue_available_local >> asm_rewrite_tac[] >>
  conj_tac >- (irule sue_segment_position_bound >> asm_rewrite_tac[]) >>
  qexists_tac `sue_segment_offset segs i + h` >>
  `EL (sue_segment_offset segs i + h) (FLAT segs) = EL h (EL i segs)` by
    (irule sue_segment_offset_el >> asm_rewrite_tac[]) >>
  simp[] >> Omega.OMEGA_TAC
QED

Theorem sue_function_dominance_valid[local]:
  wf_function fn /\ fn_inst_wf fn /\ all_reachable fn /\ def_dominates_uses fn /\
  ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  sue_expand_function_supply s fn = (fn',s') ==>
  def_dominates_uses fn'
Proof
  strip_tac >> drule_all sue_expand_function_supply_all_reachable >> strip_tac >>
  drule_all sue_expand_function_supply_wf_function >> strip_tac >>
  simp[def_dominates_uses_def] >> qx_gen_tac `bb'` >> qx_gen_tac `inst'` >> strip_tac >>
  `lookup_block bb'.bb_label fn'.fn_blocks = SOME bb'` by
    (irule MEM_lookup_block >> fs[wf_function_def,fn_labels_def]) >>
  drule sue_expand_function_supply_labels >> strip_tac >>
  `?bb. lookup_block bb'.bb_label fn.fn_blocks = SOME bb` by
    (Cases_on `lookup_block bb'.bb_label fn.fn_blocks` >> simp[] >>
     `lookup_block bb'.bb_label fn'.fn_blocks = NONE` by
       fs[cfgTransformPropsTheory.lookup_block_NONE,GSYM fn_labels_def] >> gvs[]) >>
  `?ps. lookup_block bb'.bb_label fn'.fn_blocks =
          SOME (bb with bb_instructions := FLAT ps) /\
        LIST_REL (sue_block_seg_rel (dfg_build_function fn) s fn') bb.bb_instructions ps /\
        LIST_REL (sue_segment_copies fn s) bb.bb_instructions ps /\
        sue_exec_split fn s bb ps` by
    (irule sue_function_exec_segments >> asm_rewrite_tac[] >>
     qexists_tac `s'` >> asm_rewrite_tac[]) >>
  `bb'.bb_instructions = FLAT ps /\ bb'.bb_label = bb.bb_label` by gvs[] >>
  `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `fn_reachable fn' bb'.bb_label` by fs[all_reachable_def] >>
  qpat_assum `MEM inst' bb'.bb_instructions`
    (strip_assume_tac o REWRITE_RULE [Once listTheory.MEM_EL]) >>
  rename1 `inst' = EL k bb'.bb_instructions` >>
  `k < LENGTH (FLAT ps)` by metis_tac[] >>
  drule sue_segment_interior >> strip_tac >>
  qpat_assum `LIST_REL (sue_block_seg_rel _ _ _) _ ps` (mp_then Any strip_assume_tac sue_block_segs_shape) >>
  `i < LENGTH bb.bb_instructions` by Omega.OMEGA_TAC >>
  `EL k (FLAT ps) = EL j (EL i ps)` by
    (qpat_assum `k = _` SUBST1_TAC >> irule sue_segment_offset_el >> asm_rewrite_tac[]) >>
  `sue_block_seg_rel (dfg_build_function fn) s fn'
     (EL i bb.bb_instructions) (EL i ps) /\
   sue_segment_copies fn s (EL i bb.bb_instructions) (EL i ps)` by
    fs[listTheory.LIST_REL_EL_EQN] >>
  `inst' = EL j (EL i ps)` by metis_tac[] >>
  Cases_on `inst'.inst_opcode = PHI`
  >- (`(EL j (EL i ps)).inst_opcode = PHI` by metis_tac[] >>
      drule_all sue_segment_phi_index >> strip_tac >>
      `MEM (EL i bb.bb_instructions) bb.bb_instructions` by simp[listTheory.EL_MEM] >>
      `phi_edge_uses_wf fn bb (EL i bb.bb_instructions)` by
        (qpat_assum `def_dominates_uses fn`
          (mp_tac o REWRITE_RULE [def_dominates_uses_def]) >>
         disch_then (qspecl_then [`bb`,`EL i bb.bb_instructions`] mp_tac) >> simp[]) >>
      `inst'.inst_id = (EL i bb.bb_instructions).inst_id` by metis_tac[] >>
      qpat_assum `inst'.inst_opcode = PHI` (fn th => rewrite_tac[th]) >>
      irule sue_expand_function_supply_phi_edge_uses >>
      qpat_x_assum `inst' = EL _ _` kall_tac >>
      qpat_x_assum `inst' = EL _ _` kall_tac >>
      asm_rewrite_tac[] >>
      qexistsl [`bb`,`fn`,`EL i bb.bb_instructions`,`s`,`s'`] >> simp[]) >>
  qpat_assum `inst'.inst_opcode <> PHI` (fn th => rewrite_tac[th]) >>
  rpt strip_tac >>
  `inst' = EL (sue_segment_offset ps i + j) bb'.bb_instructions` by metis_tac[] >>
  qpat_assum `inst' = EL (_ + _) bb'.bb_instructions` SUBST1_TAC >>
  `(EL j (EL i ps)).inst_opcode <> PHI /\
   MEM (Var v) (EL j (EL i ps)).inst_operands` by metis_tac[] >>
  irule sue_segment_use_available >> asm_rewrite_tac[] >>
  qexistsl [`bb`,`fn`,`s`,`s'`] >> asm_rewrite_tac[]
QED

Theorem sue_expand_function_supply_def_dominates_uses:
  wf_function fn /\ fn_inst_wf fn /\ all_reachable fn /\ def_dominates_uses fn /\
  ir_supply_covers_fn s fn /\ sue_expand_function_supply s fn = (fn',s') ==>
  def_dominates_uses fn'
Proof
  strip_tac >> drule_all sue_supply_replay >> strip_tac >>
  irule sue_function_dominance_valid >> qexistsl [`fn`,`t`,`t'`] >> simp[]
QED

(* Counterexample: expansion creates variable uses in an unreachable block. *)
Definition sue_ce_fn_def:
  sue_ce_fn = mk_raw_function "ce"
    [<| bb_label := "e"; bb_instructions := [mk_inst 0 STOP [] []] |>;
     <| bb_label := "u"; bb_instructions :=
       [mk_inst 1 ADD [Lit 0w; Lit 1w] ["x"]; mk_inst 2 STOP [] []] |>]
End

Definition sue_ce_supply_def:
  sue_ce_supply = <| irs_next_inst := 3; irs_next_var := 0;
    irs_next_label := 0; irs_used_inst_ids := [0;1;2];
    irs_used_vars := ["x"]; irs_used_labels := ["ce";"e";"u"] |>
End

Definition sue_ce_out_def:
  sue_ce_out = mk_raw_function "ce"
    [<| bb_label := "e"; bb_instructions := [mk_inst 0 STOP [] []] |>;
     <| bb_label := "u"; bb_instructions :=
       [mk_inst 3 ASSIGN [Lit 1w] ["formal_var_0"];
        mk_inst 4 ASSIGN [Lit 0w] ["formal_var_1"];
        mk_inst 1 ADD [Var "formal_var_1"; Var "formal_var_0"] ["x"];
        mk_inst 2 STOP [] []] |>]
End

Theorem sue_ce_input:
  wf_ssa sue_ce_fn /\ fn_inst_wf sue_ce_fn /\
  wf_function sue_ce_fn /\ ir_supply_covers_fn sue_ce_supply sue_ce_fn
Proof
  simp[wf_ssa_def, ssa_form_def, def_dominates_uses_def,
       fn_inst_wf_def, wf_function_def, sue_ce_fn_def, mk_raw_function_def,
       mk_inst_def, fn_succs_closed_def, fn_inst_ids_distinct_def,
       listTheory.MEM, GSYM AND_IMP_INTRO, DISJ_IMP_THM, FORALL_AND_THM] >>
  EVAL_TAC >> simp[]
QED

Theorem sue_ce_expansion:
  sue_expand_function_supply sue_ce_supply sue_ce_fn =
    (sue_ce_out, sue_ce_supply with <| irs_next_inst := 5;
      irs_next_var := 2; irs_used_inst_ids := [4;3;0;1;2];
      irs_used_vars := ["formal_var_1";"formal_var_0";"x"] |>)
Proof
  EVAL_TAC
QED

Theorem sue_ce_no_edges:
  !a b. ~fn_cfg_edge sue_ce_out a b
Proof
  rewrite_tac[fn_cfg_edge_def] >> rpt strip_tac >>
  gvs[sue_ce_out_def, mk_raw_function_def, listTheory.MEM] >>
  pop_assum mp_tac >> EVAL_TAC
QED

Theorem sue_ce_unreachable:
  ~fn_reachable sue_ce_out "u"
Proof
  simp[fn_reachable_def, Once relationTheory.RTC_CASES1,
       sue_ce_no_edges] >> EVAL_TAC
QED

Theorem sue_ce_not_ssa:
  ~wf_ssa sue_ce_out
Proof
  `!bb use v. bb.bb_label = "u" ==>
     ~def_available_at sue_ce_out bb use v` by
    metis_tac[def_available_at_def, fn_dominates_def, sue_ce_unreachable] >>
  strip_tac >> fs[wf_ssa_def, def_dominates_uses_def] >>
  qpat_x_assum `!bb inst. _` (qspecl_then
    [`EL 1 sue_ce_out.fn_blocks`,
     `mk_inst 1 ADD [Var "formal_var_1"; Var "formal_var_0"] ["x"]`] mp_tac) >>
  impl_tac >- EVAL_TAC >>
  simp[mk_inst_def] >>
  qexists_tac `"formal_var_1"` >> simp[] >>
  `((EL 1 sue_ce_out.fn_blocks).bb_label = "u")` by EVAL_TAC >>
  metis_tac[]
QED

Theorem sue_expand_function_supply_wf_ssa_counterexample:
  ?s'. wf_ssa sue_ce_fn /\ fn_inst_wf sue_ce_fn /\
    wf_function sue_ce_fn /\ ir_supply_covers_fn sue_ce_supply sue_ce_fn /\
    sue_expand_function_supply sue_ce_supply sue_ce_fn = (sue_ce_out,s') /\
    ~wf_ssa sue_ce_out
Proof
  metis_tac[sue_ce_input, sue_ce_expansion, sue_ce_not_ssa]
QED

(* The counterexample above shows why reachability is needed: inserted
   copies in unreachable blocks cannot have dominating definitions. *)
(* The inserted copies define fresh variables, each right before the one
   instruction that reads it, and read what that instruction read there. *)
Theorem sue_expand_function_supply_wf_ssa:
  wf_ssa fn /\ fn_inst_wf fn /\ wf_function fn /\ all_reachable fn /\
  ir_supply_covers_fn s fn /\
  sue_expand_function_supply s fn = (fn',s') ==>
  wf_ssa fn'
Proof
  strip_tac >> fs[wf_ssa_def] >> conj_tac
  >- (drule_all sue_supply_replay >> strip_tac >>
      `fn_inst_ids_distinct fn` by fs[wf_function_def] >>
      irule sue_expand_function_supply_ssa_form >>
      qexistsl [`fn`,`t`,`t'`] >> simp[]) >>
  irule sue_expand_function_supply_def_dominates_uses >>
  qexistsl [`fn`,`s`,`s'`] >> simp[]
QED

Theorem sue_expand_inst_supply_operand_copies:
  sue_expand_inst_supply dfg s i = (out,s') ==>
  ?j. MEM j out /\ j.inst_opcode = i.inst_opcode /\
    j.inst_outputs = i.inst_outputs /\
    (sue_should_skip i.inst_opcode ==> j = i) /\
    LIST_REL (\op nop. nop = op \/
      ?a v. MEM a out /\ a.inst_opcode = ASSIGN /\
        a.inst_operands = [op] /\ a.inst_outputs = [v] /\ nop = Var v)
      i.inst_operands j.inst_operands
Proof
  strip_tac >> drule sue_expand_inst_supply_nonempty >> strip_tac >>
  drule sue_expand_inst_supply_last >> strip_tac >>
  drule sue_expand_inst_supply_copy_provenance >> strip_tac >>
  qexists_tac `LAST out` >>
  `MEM (LAST out) out` by simp[rich_listTheory.MEM_LAST_NOT_NIL] >>
  `sue_should_skip i.inst_opcode ==> LAST out = i` by
    (strip_tac >> gvs[sue_expand_inst_supply_def]) >>
  asm_rewrite_tac[] >>
  irule listTheory.LIST_REL_mono >> goal_assum (drule_at Any) >>
  simp[] >> metis_tac[rich_listTheory.MEM_FRONT_NOT_NIL]
QED

Theorem sue_expand_insts_supply_skip_member:
  !insts s out s' i.
  sue_expand_insts_supply dfg s insts = (out,s') /\
  MEM i insts /\ sue_should_skip i.inst_opcode ==> MEM i out
Proof
  Induct >> rpt strip_tac
  >- gvs[] >>
  Cases_on `sue_expand_inst_supply dfg s h` >>
  Cases_on `sue_expand_insts_supply dfg r insts` >>
  gvs[sue_expand_insts_supply_def]
  >- gvs[sue_expand_inst_supply_def] >>
  disj2_tac >> first_x_assum irule >> metis_tac[]
QED

Theorem sue_expand_block_supply_skip_member:
  sue_expand_block_supply dfg s bb = (bb',s') /\
  MEM i bb.bb_instructions /\ sue_should_skip i.inst_opcode ==>
  MEM i bb'.bb_instructions
Proof
  Cases_on `sue_expand_insts_supply dfg s bb.bb_instructions` >>
  simp[sue_expand_block_supply_def] >> strip_tac >> gvs[] >>
  irule sue_expand_insts_supply_skip_member >> metis_tac[]
QED

Theorem sue_expand_insts_supply_operand_copies:
  !insts s out s' i.
  sue_expand_insts_supply dfg s insts = (out,s') /\ MEM i insts ==>
  ?j. MEM j out /\ j.inst_opcode = i.inst_opcode /\
    j.inst_outputs = i.inst_outputs /\
    (sue_should_skip i.inst_opcode ==> j = i) /\
    LIST_REL (\op nop. nop = op \/
      ?a v. MEM a out /\ a.inst_opcode = ASSIGN /\
        a.inst_operands = [op] /\ a.inst_outputs = [v] /\ nop = Var v)
      i.inst_operands j.inst_operands
Proof
  Induct >> rpt strip_tac
  >- gvs[] >>
  Cases_on `sue_expand_inst_supply dfg s h` >>
  Cases_on `sue_expand_insts_supply dfg r insts` >>
  gvs[sue_expand_insts_supply_def]
  >- (drule sue_expand_inst_supply_operand_copies >> strip_tac >>
      qexists_tac `j` >> simp[] >>
      irule listTheory.LIST_REL_mono >> goal_assum (drule_at Any) >>
      simp[] >> metis_tac[]) >>
  first_x_assum drule_all >> strip_tac >>
  qexists_tac `j` >> simp[] >>
  irule listTheory.LIST_REL_mono >> goal_assum (drule_at Any) >>
  simp[] >> metis_tac[]
QED

Theorem sue_expand_block_supply_operand_copies:
  sue_expand_block_supply dfg s bb = (bb',s') /\
  MEM i bb.bb_instructions ==>
  ?j. MEM j bb'.bb_instructions /\ j.inst_opcode = i.inst_opcode /\
    j.inst_outputs = i.inst_outputs /\
    (sue_should_skip i.inst_opcode ==> j = i) /\
    LIST_REL (\op nop. nop = op \/
      ?a v. MEM a bb'.bb_instructions /\ a.inst_opcode = ASSIGN /\
        a.inst_operands = [op] /\ a.inst_outputs = [v] /\ nop = Var v)
      i.inst_operands j.inst_operands
Proof
  Cases_on `sue_expand_insts_supply dfg s bb.bb_instructions` >>
  simp[sue_expand_block_supply_def] >> strip_tac >> gvs[] >>
  drule_all sue_expand_insts_supply_operand_copies >> simp[]
QED

Theorem sue_expand_inst_supply_old_output:
  ir_supply_inst_ok s /\ sue_expand_inst_supply dfg s i = (out,s') /\
  MEM j out /\ MEM v j.inst_outputs /\ MEM v s.irs_used_vars ==>
  ?ops. j = i with inst_operands := ops /\
    (sue_should_skip i.inst_opcode ==> j = i)
Proof
  strip_tac >> Cases_on `sue_should_skip i.inst_opcode`
  >- (gvs[sue_expand_inst_supply_def] >>
      qexists_tac `i.inst_operands` >> simp[]) >>
  drule_all sue_expand_inst_supply_segment >> strip_tac >>
  gvs[listTheory.MEM_APPEND, listTheory.MEM] >>
  gvs[listTheory.EVERY_MEM, listTheory.MEM_FLAT, listTheory.MEM_MAP] >>
  metis_tac[]
QED

Theorem sue_distinct_outputs_unique[local]:
  !xs i j v. ALL_DISTINCT (FLAT (MAP (\a. a.inst_outputs) xs)) /\
    MEM i xs /\ MEM j xs /\ MEM v i.inst_outputs /\ MEM v j.inst_outputs ==>
    i = j
Proof
  Induct >> simp[] >> rpt strip_tac >>
  gvs[listTheory.ALL_DISTINCT_APPEND, listTheory.MEM_FLAT,
      listTheory.MEM_MAP] >> metis_tac[]
QED

Theorem sue_expand_inst_supply_fresh_unique:
  ir_supply_inst_ok s /\
  EVERY (\v. MEM v s.irs_used_vars) inst.inst_outputs /\
  sue_expand_inst_supply dfg s inst = (out,s') /\
  ~MEM v s.irs_used_vars /\ MEM i out /\ MEM j out /\
  MEM v i.inst_outputs /\ MEM v j.inst_outputs ==> i = j
Proof
  strip_tac >> drule_all sue_expand_inst_supply_segment >> strip_tac >>
  gvs[listTheory.EVERY_MEM] >>
  `MEM i assigns /\ MEM j assigns` by (gvs[] >> metis_tac[]) >>
  irule sue_distinct_outputs_unique >> metis_tac[]
QED

Theorem sue_expand_insts_supply_old_output:
  !insts s out s' j v.
  ir_supply_inst_ok s /\
  sue_expand_insts_supply dfg s insts = (out,s') /\
  MEM j out /\ MEM v j.inst_outputs /\ MEM v s.irs_used_vars ==>
  ?i. MEM i insts /\ MEM v i.inst_outputs
Proof
  Induct >> rpt strip_tac
  >- gvs[sue_expand_insts_supply_def] >>
  Cases_on `sue_expand_inst_supply dfg s h` >>
  Cases_on `sue_expand_insts_supply dfg r insts` >>
  gvs[sue_expand_insts_supply_def]
  >- (drule_all sue_expand_inst_supply_old_output >> strip_tac >>
      qexists_tac `h` >> gvs[]) >>
  `sue_supply_extends s r` by metis_tac[sue_expand_inst_supply_extends] >>
  `ir_supply_inst_ok r /\ MEM v r.irs_used_vars` by
    metis_tac[sue_supply_extends_def, sue_supply_extends_members] >>
  first_x_assum drule_all >> strip_tac >>
  qexists_tac `i` >> simp[]
QED

Theorem sue_expand_insts_supply_fresh_unique:
  !insts s out s' i j v.
  ir_supply_inst_ok s /\
  EVERY (\v. MEM v s.irs_used_vars)
    (FLAT (MAP (\a. a.inst_outputs) insts)) /\
  sue_expand_insts_supply dfg s insts = (out,s') /\
  ~MEM v s.irs_used_vars /\ MEM i out /\ MEM j out /\
  MEM v i.inst_outputs /\ MEM v j.inst_outputs ==> i = j
Proof
  Induct >> rpt strip_tac
  >- gvs[sue_expand_insts_supply_def] >>
  Cases_on `sue_expand_inst_supply dfg s h` >>
  Cases_on `sue_expand_insts_supply dfg r insts` >>
  gvs[sue_expand_insts_supply_def, listTheory.EVERY_APPEND] >>
  `sue_supply_extends s r` by metis_tac[sue_expand_inst_supply_extends] >>
  `ir_supply_inst_ok r` by gvs[sue_supply_extends_def] >>
  `!w. MEM w s.irs_used_vars ==> MEM w r.irs_used_vars` by
    metis_tac[sue_supply_extends_members] >>
  `EVERY (\w. MEM w r.irs_used_vars)
    (FLAT (MAP (\a. a.inst_outputs) insts))` by
    (gvs[listTheory.EVERY_MEM] >> metis_tac[]) >>
  `EVERY (\w. MEM w r.irs_used_vars)
    (FLAT (MAP (\a. a.inst_outputs) q))` by
    metis_tac[sue_expand_inst_supply_outputs_covered] >>
  `!a w. MEM a insts /\ MEM w a.inst_outputs ==> MEM w s.irs_used_vars` by
    (gvs[listTheory.EVERY_MEM, listTheory.MEM_FLAT, listTheory.MEM_MAP] >>
     metis_tac[]) >>
  `!a. MEM a q' /\ MEM v a.inst_outputs /\ MEM v r.irs_used_vars ==>
    MEM v s.irs_used_vars` by
    (rpt strip_tac >> drule_all sue_expand_insts_supply_old_output >>
     strip_tac >> metis_tac[]) 
  >~ [`i = j`, `sue_expand_inst_supply dfg s h = (head_out,mid)`,
       `MEM i head_out`, `MEM j head_out`, `MEM v i.inst_outputs`]
  >- (irule sue_expand_inst_supply_fresh_unique >>
      qexistsl_tac [`dfg`,`h`,`head_out`,`s`,`mid`,`v`] >> simp[])
  >~ [`i = j`, `sue_expand_insts_supply dfg mid insts = (tail_out,last_supply)`,
       `MEM i tail_out`, `MEM j tail_out`, `MEM v i.inst_outputs`]
  >- (Cases_on `MEM v mid.irs_used_vars`
      >- (first_x_assum (qspec_then `i` mp_tac) >> simp[]) >>
      first_x_assum irule >> metis_tac[]) >>
  gvs[listTheory.EVERY_MEM, listTheory.MEM_FLAT, listTheory.MEM_MAP] >>
  metis_tac[]
QED

Theorem sue_supply_output_covered:
  ir_supply_covers_fn s fn /\ MEM i (fn_insts fn) /\
  MEM v i.inst_outputs ==> MEM v s.irs_used_vars
Proof
  strip_tac >>
  gvs[ir_supply_covers_fn_def, list_subset_def, fn_ir_vars_def,
      block_ir_vars_def, inst_ir_vars_def, fn_insts_def, fn_insts_blocks_flat,
      listTheory.EVERY_MEM, listTheory.MEM_FLAT, listTheory.MEM_MAP] >>
  metis_tac[inst_ir_vars_def, listTheory.MEM_FLAT,
            listTheory.MEM_MAP, listTheory.MEM_APPEND]
QED

Theorem sue_join_fresh_in_prefix[local]:
  ir_supply_covers_fn s fn /\ sue_join_fold fn s = (g,m,t) /\
  MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions /\
  MEM a (sue_join_segment m i) /\ MEM v a.inst_outputs /\
  ~MEM v s.irs_used_vars ==> sue_join_prefix_copy fn m a
Proof
  strip_tac >>
  `MEM i (fn_insts fn)` by metis_tac[venomFnInstsProofsTheory.MEM_fn_insts] >>
  drule_all singleUseExpansionJoinOriginTheory.sue_join_fold_segment_origin >>
  strip_tac >> simp[sue_join_prefix_copy_def] >> qexists_tac `i` >>
  fs[rich_listTheory.FRONT_APPEND] >>
  gvs[] >> metis_tac[sue_supply_output_covered]
QED

Theorem sue_expand_function_supply_fresh_unique:
  ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  sue_expand_function_supply s fn = (fn',s') /\
  ~MEM v s.irs_used_vars /\ MEM i (fn_insts fn') /\ MEM j (fn_insts fn') /\
  MEM v i.inst_outputs /\ MEM v j.inst_outputs ==> i = j
Proof
  strip_tac >> Cases_on `EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn)`
  >- (`EVERY (\v. MEM v s.irs_used_vars)
         (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn)))` by
        (simp[listTheory.EVERY_MEM,listTheory.MEM_FLAT,listTheory.MEM_MAP] >>
         metis_tac[sue_supply_output_covered]) >>
      Cases_on `sue_expand_blocks_supply (dfg_build_function fn) s fn.fn_blocks` >>
      fs[sue_expand_function_supply_def] >> gvs[] >>
      drule sue_expand_blocks_supply_flat >> strip_tac >>
      irule sue_expand_insts_supply_fresh_unique >>
      qexistsl [`dfg_build_function fn`,`fn_insts fn`,`fn_insts (fn with fn_blocks := q)`,`s`,`r`,`v`] >>
      fs[fn_insts_def,fn_insts_blocks_flat]) >>
  Cases_on `sue_join_fold fn s` >> PairCases_on `r` >>
  rename1 `sue_join_fold fn s = (g,m,t)` >>
  drule_all sue_expand_function_supply_join >> strip_tac >>
  fs[] >> qpat_x_assum `_ = fn'` (SUBST_ALL_TAC o SYM) >> fs[sue_join_mem_projected] >>
  `sue_join_prefix_copy fn m i /\ sue_join_prefix_copy fn m j` by
    metis_tac[sue_join_fresh_in_prefix] >>
  irule sue_join_prefix_copy_unique >> conj_tac
  >- (qexists_tac `v` >> simp[]) >>
  qexistsl [`fn`,`g`,`m`,`s`,`t`] >> simp[]
QED

Theorem sue_expand_insts_supply_old_skip:
  !insts s out s' j v.
  ir_supply_inst_ok s /\
  sue_expand_insts_supply dfg s insts = (out,s') /\
  MEM j out /\ MEM v j.inst_outputs /\ MEM v s.irs_used_vars /\
  sue_should_skip j.inst_opcode ==> MEM j insts
Proof
  Induct >> rpt strip_tac
  >- gvs[sue_expand_insts_supply_def] >>
  Cases_on `sue_expand_inst_supply dfg s h` >>
  Cases_on `sue_expand_insts_supply dfg r insts` >>
  gvs[sue_expand_insts_supply_def]
  >- (drule_all sue_expand_inst_supply_old_output >> strip_tac >>
      gvs[] >> metis_tac[]) >>
  `sue_supply_extends s r` by metis_tac[sue_expand_inst_supply_extends] >>
  `ir_supply_inst_ok r /\ MEM v r.irs_used_vars` by
    metis_tac[sue_supply_extends_def, sue_supply_extends_members] >>
  disj2_tac >> first_x_assum irule >> metis_tac[]
QED

Theorem sue_join_edge_preserves_last[local]:
  fn_inst_ids_distinct fn /\ MEM i (fn_insts fn) /\
  sue_expand_phi_edge_supply fn.fn_blocks ids live (phi,g,m,s) edge =
    (phi',g',m',s') ==>
  LAST (sue_join_segment m' i) = LAST (sue_join_segment m i)
Proof
  PairCases_on `edge` >> simp[sue_expand_phi_edge_supply_def] >>
  IF_CASES_TAC >> simp[] >>
  Cases_on `lookup_block edge1 fn.fn_blocks` >> simp[] >>
  rename1 `lookup_block _ _ = SOME pred` >>
  Cases_on `REVERSE pred.bb_instructions` >> simp[] >>
  rename1 `REVERSE pred.bb_instructions = term::_` >>
  Cases_on `sue_alloc_assign_supply s (Var edge2)` >> PairCases_on `r` >>
  simp[GSYM sue_join_segment_def] >> strip_tac >> gvs[sue_join_segment_update] >>
  Cases_on `i.inst_id = term.inst_id` >> simp[rich_listTheory.LAST_APPEND] >>
  `MEM term (fn_insts fn)` by
    (irule venomFnInstsProofsTheory.MEM_fn_insts >> qexists_tac `pred` >>
     conj_tac >- metis_tac[lookup_block_MEM] >>
     `MEM term (REVERSE pred.bb_instructions)` by asm_rewrite_tac[listTheory.MEM] >>
     fs[]) >>
  `term = i` by metis_tac[venomInstIdsPropsTheory.fn_inst_ids_distinct_inj] >> simp[]
QED

Theorem sue_join_edges_preserve_last[local]:
  !edges phi g m s. fn_inst_ids_distinct fn /\ MEM i (fn_insts fn) ==>
    LAST (sue_join_segment
      (FST (SND (SND (FOLDL (sue_expand_phi_edge_supply fn.fn_blocks ids live)
                                             (phi,g,m,s) edges)))) i) =
    LAST (sue_join_segment m i)
Proof
  Induct >> simp[] >> rpt strip_tac >>
  Cases_on `sue_expand_phi_edge_supply fn.fn_blocks ids live (phi,g,m,s) h` >>
  PairCases_on `r` >> fs[] >> metis_tac[sue_join_edge_preserves_last]
QED

Definition sue_join_last_is_def[local]:
  sue_join_last_is i (g : dfg_analysis,m,s : ir_supply) <=>
    LAST (sue_join_segment m i) = i
End

Theorem sue_join_fold_skip_last[local]:
  fn_inst_ids_distinct fn /\ MEM i (fn_insts fn) /\
  i.inst_opcode <> PHI /\ sue_should_skip i.inst_opcode /\
  sue_join_fold fn s = (g,m,t) ==> LAST (sue_join_segment m i) = i
Proof
  strip_tac >>
  `sue_join_last_is i (sue_join_fold fn s)` suffices_by simp[sue_join_last_is_def] >>
  irule sue_join_fold_preserves >>
  conj_tac >- simp[sue_join_last_is_def,sue_join_segment_def] >>
  rpt gen_tac >> PairCases_on `st` >> strip_tac >>
  Cases_on `i = i'` >- gvs[sue_expand_join_inst_supply_def] >>
  `i.inst_id <> i'.inst_id` by metis_tac[venomInstIdsPropsTheory.fn_inst_ids_distinct_inj] >>
  Cases_on `i'.inst_opcode = PHI`
  >- (simp[sue_expand_join_inst_supply_def] >>
      qmatch_goalsub_abbrev_tac `FOLDL _ _ edges` >>
      mp_tac (Q.SPECL [`edges`,`i'`,`st0`,`st1`,`st2`] sue_join_edges_preserve_last) >>
      Cases_on `FOLDL (sue_expand_phi_edge_supply fn.fn_blocks ids live)
                  (i',st0,st1,st2) edges` >> PairCases_on `r` >>
      fs[sue_join_last_is_def,sue_join_segment_update]) >>
  Cases_on `sue_should_skip i'.inst_opcode` >> simp[sue_expand_join_inst_supply_def] >>
  Cases_on `sue_expand_inst_supply st0 st2 i'` >>
  fs[sue_join_last_is_def,sue_join_segment_update]
QED

Theorem sue_expand_function_supply_skip_member:
  fn_inst_ids_distinct fn /\ sue_expand_function_supply s fn = (fn',s') /\
  MEM i (fn_insts fn) /\ sue_should_skip i.inst_opcode /\ i.inst_opcode <> PHI ==>
  MEM i (fn_insts fn')
Proof
  strip_tac >> Cases_on `EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn)`
  >- (Cases_on `sue_expand_blocks_supply (dfg_build_function fn) s fn.fn_blocks` >>
      fs[sue_expand_function_supply_def] >> gvs[] >>
      drule sue_expand_blocks_supply_flat >> strip_tac >>
      irule sue_expand_insts_supply_skip_member >> simp[] >>
      qexistsl [`dfg_build_function fn`,`fn_insts fn`,`s`,`r`] >>
      fs[fn_insts_def,fn_insts_blocks_flat]) >>
  Cases_on `sue_join_fold fn s` >> PairCases_on `r` >>
  rename1 `sue_join_fold fn s = (g,m,t)` >>
  drule_all sue_join_fold_skip_last >> strip_tac >>
  drule_all sue_expand_function_supply_join >> strip_tac >>
  fs[] >> qpat_x_assum `_ = fn'` (SUBST_ALL_TAC o SYM) >>
  simp[sue_join_mem_projected] >>
  drule venomFnInstsProofsTheory.fn_insts_mem_block >> strip_tac >>
  qexistsl [`bb`,`i`] >> simp[] >>
  `sue_join_segment m i <> []` by
    (drule_all singleUseExpansionJoinOriginTheory.sue_join_fold_segment_origin >>
     strip_tac >> simp[]) >>
  metis_tac[rich_listTheory.MEM_LAST_NOT_NIL]
QED

Theorem sue_expand_function_supply_old_skip:
  fn_inst_ids_distinct fn /\ ir_supply_inst_ok s /\ sue_expand_function_supply s fn = (fn',s') /\
  MEM j (fn_insts fn') /\ MEM v j.inst_outputs /\ MEM v s.irs_used_vars /\
  sue_should_skip j.inst_opcode /\ j.inst_opcode <> PHI ==> MEM j (fn_insts fn)
Proof
  strip_tac >> Cases_on `EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn)`
  >- (Cases_on `sue_expand_blocks_supply (dfg_build_function fn) s fn.fn_blocks` >>
      fs[sue_expand_function_supply_def] >> gvs[] >>
      drule sue_expand_blocks_supply_flat >> strip_tac >>
      irule sue_expand_insts_supply_old_skip >> simp[] >>
      qexistsl [`dfg_build_function fn`,`fn_insts (fn with fn_blocks := q)`,`s`,`r`,`v`] >>
      fs[fn_insts_def,fn_insts_blocks_flat]) >>
  Cases_on `sue_join_fold fn s` >> PairCases_on `r` >>
  rename1 `sue_join_fold fn s = (g,m,t)` >>
  drule_all sue_expand_function_supply_join >> strip_tac >>
  fs[] >> qpat_x_assum `_ = fn'` (SUBST_ALL_TAC o SYM) >> fs[sue_join_mem_projected] >>
  `MEM i (fn_insts fn)` by metis_tac[venomFnInstsProofsTheory.MEM_fn_insts] >>
  drule_all singleUseExpansionJoinOriginTheory.sue_join_fold_segment_source >> strip_tac >>
  `~MEM j pre` by
    (strip_tac >> `MEM j (FRONT (sue_join_segment m i))` by simp[rich_listTheory.FRONT_APPEND] >>
     drule_all sue_join_fold_copy_fresh >> simp[]) >>
  `j = i with inst_operands := ops` by fs[] >>
  `i.inst_opcode <> PHI /\ sue_should_skip i.inst_opcode` by gvs[] >>
  drule_all sue_join_fold_skip_last >> simp[rich_listTheory.LAST_APPEND] >> metis_tac[]
QED

Theorem sue_supply_operand_covered:
  ir_supply_covers_fn s fn /\ MEM i (fn_insts fn) /\
  MEM (Var v) i.inst_operands ==> MEM v s.irs_used_vars
Proof
  strip_tac >>
  `!bbs. fn_insts_blocks bbs = FLAT (MAP (\bb. bb.bb_instructions) bbs)` by
    (Induct >> simp[fn_insts_blocks_def]) >>
  gvs[fn_insts_def, listTheory.MEM_FLAT, listTheory.MEM_MAP] >>
  drule_all sue_original_operand_covered >>
  gvs[ir_supply_covers_fn_def, list_subset_def, listTheory.EVERY_MEM]
QED

Theorem sue_expand_block_supply_old_skip:
  ir_supply_inst_ok s /\ sue_expand_block_supply dfg s bb = (bb',s') /\
  MEM j bb'.bb_instructions /\ MEM v j.inst_outputs /\ MEM v s.irs_used_vars /\
  sue_should_skip j.inst_opcode ==> MEM j bb.bb_instructions
Proof
  Cases_on `sue_expand_insts_supply dfg s bb.bb_instructions` >>
  simp[sue_expand_block_supply_def] >> strip_tac >> gvs[] >>
  irule sue_expand_insts_supply_old_skip >> metis_tac[]
QED

Theorem sue_expand_blocks_supply_member_extends:
  !bbs s bbs' s' bb'.
  ir_supply_inst_ok s /\
  sue_expand_blocks_supply dfg s bbs = (bbs',s') /\ MEM bb' bbs' ==>
  ?bb si sj. MEM bb bbs /\ sue_expand_block_supply dfg si bb = (bb',sj) /\
    sue_supply_extends s si
Proof
  Induct >> rpt strip_tac
  >- gvs[sue_expand_blocks_supply_def] >>
  Cases_on `sue_expand_block_supply dfg s h` >>
  Cases_on `sue_expand_blocks_supply dfg r bbs` >>
  gvs[sue_expand_blocks_supply_def]
  >- (qexistsl_tac [`h`,`s`,`r`] >> simp[sue_supply_extends_refl]) >>
  `sue_supply_extends s r` by metis_tac[sue_expand_block_supply_extends] >>
  `ir_supply_inst_ok r` by gvs[sue_supply_extends_def] >>
  first_x_assum drule_all >> strip_tac >>
  qexistsl_tac [`bb`,`si`,`sj`] >> simp[] >>
  irule sue_supply_extends_trans >> metis_tac[]
QED

Theorem sue_expand_inst_supply_operand_copies_back:
  ir_supply_inst_ok s /\
  sue_expand_inst_supply dfg s i = (out,s') /\
  MEM j out /\ j.inst_opcode <> ASSIGN ==>
  j.inst_opcode = i.inst_opcode /\ j.inst_outputs = i.inst_outputs /\
  (sue_should_skip i.inst_opcode ==> j = i) /\
  LIST_REL (\op nop. nop = op \/
    ?a v. MEM a out /\ a.inst_opcode = ASSIGN /\
      a.inst_operands = [op] /\ a.inst_outputs = [v] /\ nop = Var v)
    i.inst_operands j.inst_operands
Proof
  strip_tac >>
  drule_all sue_expand_inst_supply_segment >> strip_tac >>
  `j = i with inst_operands := new_ops` by
    (gvs[listTheory.MEM_APPEND, listTheory.MEM, listTheory.EVERY_MEM] >> metis_tac[]) >>
  drule sue_expand_inst_supply_operand_copies >> strip_tac >>
  `j' = j` by
    (gvs[listTheory.MEM_APPEND, listTheory.MEM, listTheory.EVERY_MEM] >> metis_tac[]) >>
  gvs[]
QED

Theorem sue_expand_insts_supply_operand_copies_back:
  !insts s out s' j.
  ir_supply_inst_ok s /\ sue_expand_insts_supply dfg s insts = (out,s') /\
  MEM j out /\ j.inst_opcode <> ASSIGN ==>
  ?i. MEM i insts /\ j.inst_opcode = i.inst_opcode /\
    j.inst_outputs = i.inst_outputs /\
    (sue_should_skip i.inst_opcode ==> j = i) /\
    LIST_REL (\op nop. nop = op \/
      ?a v. MEM a out /\ a.inst_opcode = ASSIGN /\
        a.inst_operands = [op] /\ a.inst_outputs = [v] /\ nop = Var v)
      i.inst_operands j.inst_operands
Proof
  Induct >> rpt strip_tac >- gvs[sue_expand_insts_supply_def] >>
  Cases_on `sue_expand_inst_supply dfg s h` >>
  Cases_on `sue_expand_insts_supply dfg r insts` >>
  gvs[sue_expand_insts_supply_def]
  >- (drule_all sue_expand_inst_supply_operand_copies_back >> strip_tac >>
      qexists_tac `h` >> simp[] >>
      irule listTheory.LIST_REL_mono >> goal_assum (drule_at Any) >>
      simp[] >> metis_tac[]) >>
  `sue_supply_extends s r` by metis_tac[sue_expand_inst_supply_extends] >>
  `ir_supply_inst_ok r` by gvs[sue_supply_extends_def] >>
  first_x_assum drule_all >> strip_tac >>
  qexists_tac `i` >> simp[] >>
  irule listTheory.LIST_REL_mono >> goal_assum (drule_at Any) >>
  simp[] >> metis_tac[]
QED

Theorem sue_expand_block_supply_operand_copies_back:
  ir_supply_inst_ok s /\ sue_expand_block_supply dfg s bb = (bb',s') /\
  MEM j bb'.bb_instructions /\ j.inst_opcode <> ASSIGN ==>
  ?i. MEM i bb.bb_instructions /\ j.inst_opcode = i.inst_opcode /\
    j.inst_outputs = i.inst_outputs /\
    (sue_should_skip i.inst_opcode ==> j = i) /\
    LIST_REL (\op nop. nop = op \/
      ?a v. MEM a bb'.bb_instructions /\ a.inst_opcode = ASSIGN /\
        a.inst_operands = [op] /\ a.inst_outputs = [v] /\ nop = Var v)
      i.inst_operands j.inst_operands
Proof
  Cases_on `sue_expand_insts_supply dfg s bb.bb_instructions` >>
  simp[sue_expand_block_supply_def] >> strip_tac >> gvs[] >>
  drule_all sue_expand_insts_supply_operand_copies_back >> simp[]
QED

(* Raw recursion records the copied operand even for an unaligned caller.
   Only the stronger claim that copies do not read labels needs alignment. *)
Theorem sue_expand_ops_supply_raw_copies:
  !ops dfg inst s k assigns new_ops s'.
    sue_expand_ops_supply dfg inst s ops k = (assigns,new_ops,s') ==>
    EVERY (\a. ?op v. a.inst_opcode = ASSIGN /\
      a.inst_operands = [op] /\ a.inst_outputs = [v]) assigns /\
    LIST_REL (\op nop. nop = op \/ ?a v. MEM a assigns /\
      a.inst_opcode = ASSIGN /\ a.inst_operands = [op] /\
      a.inst_outputs = [v] /\ nop = Var v) ops new_ops
Proof
  Induct >- simp[sue_expand_ops_supply_def] >> rpt gen_tac >>
  simp[Once sue_expand_ops_supply_def] >> IF_CASES_TAC >> simp[]
  >- (Cases_on `sue_alloc_assign_supply s h` >> PairCases_on `r` >>
      rename1 `sue_alloc_assign_supply s h = (a,nop,t)` >>
      Cases_on `sue_expand_ops_supply dfg inst t ops (k + 1)` >> PairCases_on `r` >>
      rename1 `sue_expand_ops_supply dfg inst t ops (k + 1) = (pre,nops,t')` >>
      strip_tac >> gvs[] >> drule sue_alloc_assign_supply_copy >> strip_tac >>
      first_x_assum drule >> strip_tac >> simp[] >>
      conj_tac >- (disj2_tac >> qexists_tac `a` >> simp[]) >>
      irule listTheory.LIST_REL_mono >> goal_assum (drule_at Any) >>
      simp[] >> metis_tac[]) >>
  Cases_on `sue_expand_ops_supply dfg inst s ops (k + 1)` >> PairCases_on `r` >>
  strip_tac >> gvs[] >> first_x_assum drule >> simp[]
QED

(* Syntactic inverse of the fresh operand-copy prefix. *)
Theorem sue_expand_ops_supply_copy_shape:
  ir_supply_inst_ok s /\
  sue_expand_ops_supply dfg inst s ops k = (assigns,new_ops,s') ==>
  EVERY (\a. a.inst_opcode = ASSIGN /\ LENGTH a.inst_outputs = 1 /\
              LENGTH a.inst_operands = 1) assigns
Proof
  strip_tac >> drule sue_expand_ops_supply_raw_copies >> strip_tac >>
  fs[listTheory.EVERY_MEM] >> rpt strip_tac >> first_x_assum drule >>
  strip_tac >> simp[]
QED

Theorem sue_expand_ops_supply_resolve_protected:
  ir_supply_inst_ok s /\
  sue_expand_ops_supply dfg inst s ops k = (assigns,new_ops,s') /\
  (!v. op = Var v ==> MEM v s.irs_used_vars) ==>
  resolve_block_assigns (REVERSE assigns) op = op
Proof
  strip_tac >> drule_all sue_expand_ops_supply_prefix >> strip_tac >>
  irule resolve_block_assigns_no_write >>
  Cases_on `op` >> simp[listTheory.EVERY_MEM] >>
  rpt strip_tac >>
  fs[listTheory.EVERY_MEM, listTheory.MEM_FLAT, listTheory.MEM_MAP] >>
  metis_tac[listTheory.MEM_REVERSE]
QED

Theorem sue_resolve_unique_copy[local]:
  !xs. ALL_DISTINCT (FLAT (MAP (\a. a.inst_outputs) xs)) /\
  MEM a xs /\ a.inst_opcode = ASSIGN /\ a.inst_operands = [op] /\
  a.inst_outputs = [v] /\
  (!w. op = Var w ==> ~MEM w (FLAT (MAP (\a. a.inst_outputs) xs))) ==>
  resolve_block_assigns xs (Var v) = op
Proof
  Induct >> simp[listTheory.ALL_DISTINCT_APPEND] >> rpt strip_tac
  >- (gvs[contextCodegenRelTheory.resolve_block_assigns_def] >>
      irule resolve_block_assigns_no_write >> Cases_on `op` >> simp[] >>
      fs[listTheory.EVERY_MEM,listTheory.MEM_FLAT,listTheory.MEM_MAP] >> metis_tac[]) >>
  `MEM v (FLAT (MAP (\a. a.inst_outputs) xs))` by
    (simp[listTheory.MEM_FLAT,listTheory.MEM_MAP] >>
     qexists_tac `[v]` >> simp[] >> qexists_tac `a` >> simp[]) >>
  `~MEM v h.inst_outputs` by
    (qpat_assum `!e. MEM e h.inst_outputs ==> _`
       (qspec_then `v` mp_tac) >> simp[]) >>
  simp[contextCodegenRelTheory.resolve_block_assigns_def]
QED

Theorem sue_expand_ops_supply_resolve:
  !ops dfg inst s k assigns new_ops s'.
  ir_supply_inst_ok s /\
  (!v. MEM (Var v) ops ==> MEM v s.irs_used_vars) /\
  sue_expand_ops_supply dfg inst s ops k = (assigns,new_ops,s') ==>
  LIST_REL (\op op'. resolve_block_assigns (REVERSE assigns) op' = op)
           ops new_ops
Proof
  rpt strip_tac >> drule sue_expand_ops_supply_raw_copies >> strip_tac >>
  drule_all sue_expand_ops_supply_prefix >> strip_tac >>
  qpat_x_assum `LIST_REL _ ops new_ops` (mp_tac o REWRITE_RULE [listTheory.LIST_REL_EL_EQN]) >>
  strip_tac >> simp[listTheory.LIST_REL_EL_EQN] >> qx_gen_tac `n` >> strip_tac >>
  `MEM (EL n ops) ops` by simp[listTheory.EL_MEM] >>
  qpat_x_assum `!n. n < LENGTH ops ==> _` (qspec_then `n` mp_tac) >>
  (impl_tac >- asm_rewrite_tac[]) >> BETA_TAC >> strip_tac
  >- (asm_rewrite_tac[] >> irule sue_expand_ops_supply_resolve_protected >>
      qexistsl [`dfg`,`inst`,`k`,`new_ops`,`ops`,`s`,`s'`] >> simp[] >> metis_tac[]) >>
  asm_rewrite_tac[] >> irule sue_resolve_unique_copy >> simp[listTheory.MAP_REVERSE] >>
  reverse conj_tac >- (qexists_tac `a` >> simp[]) >>
  simp[listTheory.MEM_FLAT] >> rpt strip_tac >>
  fs[listTheory.EVERY_MEM,listTheory.MEM_FLAT] >> metis_tac[]
QED

Theorem sue_expand_inst_supply_resolve:
  ir_supply_inst_ok s /\
  (!v. MEM (Var v) inst.inst_operands ==> MEM v s.irs_used_vars) /\
  sue_expand_inst_supply dfg s inst = (out,s') ==>
  EVERY (\a. a.inst_opcode = ASSIGN /\ LENGTH a.inst_outputs = 1 /\
              LENGTH a.inst_operands = 1) (BUTLAST out) /\
  LIST_REL (\op op'. resolve_block_assigns (REVERSE (BUTLAST out)) op' = op)
           inst.inst_operands (LAST out).inst_operands /\
  (!op. (!v. op = Var v ==> MEM v s.irs_used_vars) ==>
        resolve_block_assigns (REVERSE (BUTLAST out)) op = op)
Proof
  strip_tac >> Cases_on `sue_should_skip inst.inst_opcode`
  >- (gvs[sue_expand_inst_supply_def,
          contextCodegenRelTheory.resolve_block_assigns_def,
          listTheory.LIST_REL_EL_EQN]) >>
  qabbrev_tac `xs = python_stack_operands inst.inst_opcode inst.inst_operands` >>
  `!v. MEM (Var v) xs ==> MEM v s.irs_used_vars` by simp[Abbr `xs`] >>
  Cases_on `sue_expand_ops_supply dfg (inst with inst_operands := xs) s xs 0` >>
  PairCases_on `r` >> gvs[sue_expand_inst_supply_def] >>
  rename1 `sue_expand_ops_supply _ _ _ _ _ = (pre,ys,t)` >>
  drule_all sue_expand_ops_supply_copy_shape >> strip_tac >>
  drule_all sue_expand_ops_supply_resolve >> strip_tac >>
  `LENGTH inst.inst_operands = LENGTH ys` by
    (imp_res_tac listTheory.LIST_REL_LENGTH >> fs[Abbr `xs`]) >>
  simp[rich_listTheory.FRONT_APPEND,rich_listTheory.LAST_APPEND] >> conj_tac
  >- (drule (iffLR sue_stack_operands_rel) >> fs[Abbr `xs`]) >>
  rpt strip_tac >> irule sue_expand_ops_supply_resolve_protected >>
  qexistsl [`dfg`,`inst with inst_operands := xs`,`0`,`ys`,`xs`,`s`,`t`] >> simp[]
QED

Theorem sue_expand_inst_supply_step_back:
  sue_expand_inst_supply dfg s inst = (out,s') ==>
  step_back_assign (LAST out) op = step_back_assign inst op
Proof
  strip_tac >> Cases_on `sue_should_skip inst.inst_opcode`
  >- gvs[sue_expand_inst_supply_def] >>
  drule sue_expand_inst_supply_last >> strip_tac >>
  `inst.inst_opcode <> ASSIGN` by gvs[sue_should_skip_def] >>
  Cases_on `op` >> simp[contextCodegenRelTheory.step_back_assign_def]
QED

Theorem sue_segments_supply_append:
  !xs dfg s ys segs s'.
  sue_segments_supply dfg s (xs ++ ys) = (segs,s') ==>
  ?sx sy sm. sue_segments_supply dfg s xs = (sx,sm) /\
             sue_segments_supply dfg sm ys = (sy,s') /\ segs = sx ++ sy
Proof
  Induct >> rpt gen_tac >> strip_tac
  >- (gvs[sue_segments_supply_def] >> metis_tac[]) >>
  Cases_on `sue_expand_inst_supply dfg s h` >>
  Cases_on `sue_segments_supply dfg r (xs ++ ys)` >>
  gvs[sue_segments_supply_def] >>
  first_x_assum drule >> strip_tac >>
  qexistsl [`q::sx`, `sy`, `sm`] >> simp[sue_segments_supply_def]
QED

Theorem sue_segments_supply_same_after_assigns:
  !insts dfg s segs s' P p q.
  sue_segments_supply dfg s insts = (segs,s') /\ ir_supply_inst_ok s /\
  P SUBSET set s.irs_used_vars /\
  (!inst v. MEM inst insts /\ MEM (Var v) inst.inst_operands ==> v IN P) /\
  (!v. p = Var v ==> v IN P) /\ (!v. q = Var v ==> v IN P) /\
  same_after_assigns (REVERSE insts) p q ==>
  same_after_assigns (REVERSE (FLAT segs)) p q
Proof
  Induct using listTheory.SNOC_INDUCT
  >- simp[sue_segments_supply_def,
          contextCodegenRelTheory.same_after_assigns_def] >>
  rpt gen_tac >> strip_tac >> Cases_on `p = q` >- simp[] >>
  fs[listTheory.SNOC_APPEND] >>
  drule sue_segments_supply_append >> strip_tac >>
  gvs[sue_segments_supply_def, AllCaseEqs()] >>
  rename1 `sue_expand_inst_supply dfg sm x = (out,s')` >>
  `ir_supply_inst_ok sm /\ P SUBSET set sm.irs_used_vars` by
    (drule sue_segments_supply_flat >> strip_tac >>
     drule_all sue_expand_insts_supply_extends >> strip_tac >>
     gvs[sue_supply_extends_def, pred_setTheory.SUBSET_DEF] >> metis_tac[]) >>
  `!v. MEM (Var v) x.inst_operands ==> v IN P` by metis_tac[listTheory.MEM_APPEND, listTheory.MEM] >>
  `!v. MEM (Var v) x.inst_operands ==> MEM v sm.irs_used_vars` by
    metis_tac[pred_setTheory.SUBSET_DEF, listTheory.MEM] >>
  drule_all sue_expand_inst_supply_resolve >> strip_tac >>
  `!op. step_back_assign (LAST out) op = step_back_assign x op` by
    metis_tac[sue_expand_inst_supply_step_back] >>
  drule_all sue_expand_inst_supply_segment >> strip_tac >>
  gvs[rich_listTheory.FRONT_APPEND_NOT_NIL] >>
  gvs[listTheory.REVERSE_APPEND, listTheory.APPEND_ASSOC,
      contextCodegenRelTheory.same_after_assigns_def, AllCaseEqs()] >>
  Cases_on `step_back_assign x p` >- gvs[] >>
  Cases_on `step_back_assign x q` >- gvs[] >> gvs[] >>
  rename1 `step_back_assign x p = SOME p1` >>
  rename1 `step_back_assign x q = SOME q1` >>
  `(!v. p1 = Var v ==> v IN P) /\ (!v. q1 = Var v ==> v IN P)` by
    (qpat_x_assum `!dfg s segs s' P p q. _` kall_tac >>
     metis_tac[step_back_assign_preserves_vars]) >>
  irule same_after_assigns_copy_prefix >>
  simp[listTheory.EVERY_MEM, listTheory.MEM_REVERSE] >>
  `resolve_block_assigns (REVERSE assigns) p1 = p1 /\
   resolve_block_assigns (REVERSE assigns) q1 = q1` by
    (conj_tac >> first_x_assum irule >> metis_tac[pred_setTheory.SUBSET_DEF]) >>
  simp[] >> first_x_assum irule >>
  goal_assum (drule_at Any) >> qexists_tac `P` >> simp[] >> metis_tac[]
QED

Theorem sue_segments_supply_take:
  sue_segments_supply dfg s insts = (segs,s') /\ i <= LENGTH insts ==>
  ?sm. sue_segments_supply dfg s (TAKE i insts) = (TAKE i segs,sm)
Proof
  strip_tac >>
  `sue_segments_supply dfg s (TAKE i insts ++ DROP i insts) = (segs,s')` by simp[] >>
  drule sue_segments_supply_append >> strip_tac >>
  qpat_assum `sue_segments_supply _ _ (TAKE _ _) = _`
    (mp_then Any assume_tac sue_segments_supply_length) >>
  qexists_tac `sm` >> gvs[] >>
  simp[listTheory.TAKE_APPEND1]
QED

Theorem sue_segments_supply_same_after_assigns_take:
  sue_segments_supply dfg s insts = (segs,s') /\ ir_supply_inst_ok s /\
  i <= LENGTH insts /\ P SUBSET set s.irs_used_vars /\
  (!inst v. MEM inst insts /\ MEM (Var v) inst.inst_operands ==> v IN P) /\
  (!v. p = Var v ==> v IN P) /\ (!v. q = Var v ==> v IN P) /\
  same_after_assigns (REVERSE (TAKE i insts)) p q ==>
  same_after_assigns
    (REVERSE (TAKE (sue_segment_offset segs i) (FLAT segs))) p q
Proof
  strip_tac >> drule_all sue_segments_supply_take >> strip_tac >>
  `TAKE (sue_segment_offset segs i) (FLAT segs) = FLAT (TAKE i segs)` by
    (simp[sue_segment_offset_def] >>
     `FLAT segs = FLAT (TAKE i segs) ++ FLAT (DROP i segs)` by
       metis_tac[listTheory.TAKE_DROP, listTheory.FLAT_APPEND] >>
     pop_assum SUBST1_TAC >> simp[listTheory.TAKE_APPEND1]) >>
  simp[] >> irule sue_segments_supply_same_after_assigns >>
  goal_assum (drule_at Any) >> qexists_tac `P` >> simp[] >>
  metis_tac[listTheory.MEM_APPEND, listTheory.TAKE_DROP]
QED

Theorem sue_segments_supply_assigns:
  !insts dfg s segs s'.
  EVERY (\inst. inst.inst_opcode = ASSIGN) insts /\
  sue_segments_supply dfg s insts = (segs,s') ==>
  segs = MAP (\inst. [inst]) insts /\ s' = s
Proof
  Induct >> rpt gen_tac >> strip_tac
  >- gvs[sue_segments_supply_def] >>
  `sue_should_skip h.inst_opcode` by gvs[sue_should_skip_def] >>
  gvs[sue_segments_supply_def, sue_expand_inst_supply_skip, AllCaseEqs()] >>
  first_x_assum drule_all >> simp[]
QED

Theorem sue_segments_supply_endpoint_lookup:
  sue_segments_supply dfg s bb.bb_instructions = (segs,s') /\
  i < LENGTH bb.bb_instructions ==>
  get_instruction (bb with bb_instructions := FLAT segs)
    (sue_segment_offset segs i + LENGTH (EL i segs) - 1) =
  SOME (LAST (EL i segs))
Proof
  strip_tac >> drule sue_segments_supply_length >> strip_tac >>
  drule sue_segments_supply_nonempty >> strip_tac >>
  `i < LENGTH segs /\ EL i segs <> []` by
    (fs[listTheory.EVERY_EL] >> metis_tac[]) >>
  `LENGTH (EL i segs) > 0` by (Cases_on `EL i segs` >> gvs[]) >>
  `sue_segment_offset segs i + LENGTH (EL i segs) - 1 =
   sue_segment_offset segs i + (LENGTH (EL i segs) - 1)` by decide_tac >>
  `sue_segment_offset segs (SUC i) <= LENGTH (FLAT segs)` by
    (irule sue_segment_offset_bound >> simp[]) >>
  `sue_segment_offset segs (SUC i) =
   sue_segment_offset segs i + LENGTH (EL i segs)` by
    (irule sue_segment_offset_suc >> simp[]) >>
  `sue_segment_offset segs i + (LENGTH (EL i segs) - 1) < LENGTH (FLAT segs)` by decide_tac >>
  `EL (sue_segment_offset segs i + (LENGTH (EL i segs) - 1)) (FLAT segs) =
   EL (LENGTH (EL i segs) - 1) (EL i segs)` by
    (irule sue_segment_offset_el >> simp[]) >>
  simp[get_instruction_def, listTheory.LAST_EL, arithmeticTheory.PRE_SUB1] >>
  metis_tac[arithmeticTheory.ADD_COMM]
QED

Theorem sue_segment_endpoint_prefix:
  !segs i. i < LENGTH segs /\ EL i segs <> [] ==>
  TAKE (sue_segment_offset segs i + LENGTH (EL i segs) - 1) (FLAT segs) =
  FLAT (TAKE i segs) ++ BUTLAST (EL i segs)
Proof
  Induct >> simp[] >> gen_tac >> Cases_on `i` >> simp[]
  >- simp[rich_listTheory.FRONT_BY_TAKE, arithmeticTheory.PRE_SUB1, listTheory.TAKE_APPEND1] >>
  strip_tac >>
  `LENGTH (EL n segs) > 0` by (Cases_on `EL n segs` >> gvs[]) >>
  `LENGTH h <= LENGTH h + sue_segment_offset segs n + LENGTH (EL n segs) - 1` by decide_tac >>
  simp[rich_listTheory.TAKE_APPEND2] >>
  first_x_assum (qspec_then `n` mp_tac) >> simp[] >>
  disch_then SUBST1_TAC >> simp[listTheory.APPEND_ASSOC]
QED

Theorem sue_segment_endpoint_gap:
  !segs k j. k <= j /\ j < LENGTH segs /\ EL j segs <> [] ==>
  TAKE ((sue_segment_offset segs j + LENGTH (EL j segs) - 1) -
        sue_segment_offset segs k)
    (DROP (sue_segment_offset segs k) (FLAT segs)) =
  FLAT (TAKE (j-k) (DROP k segs)) ++ BUTLAST (EL j segs)
Proof
  Induct >> simp[] >> rpt gen_tac >> Cases_on `k`
  >- (strip_tac >> mp_tac (Q.SPECL [`h::segs`, `j`] sue_segment_endpoint_prefix) >>
      pure_rewrite_tac[listTheory.LENGTH, sue_segment_offset_zero,
        listTheory.DROP_0, listTheory.FLAT, arithmeticTheory.SUB_0,
        arithmeticTheory.ADD_CLAUSES] >> metis_tac[arithmeticTheory.ADD_COMM]) >>
  Cases_on `j` >> simp[] >> strip_tac >>
  `LENGTH (EL n' segs) > 0` by (Cases_on `EL n' segs` >> gvs[]) >>
  `LENGTH h + sue_segment_offset segs n' + LENGTH (EL n' segs) - 1 -
      (LENGTH h + sue_segment_offset segs n) =
   sue_segment_offset segs n' + LENGTH (EL n' segs) - 1 -
      sue_segment_offset segs n` by decide_tac >>
  simp[listTheory.DROP_APPEND, listTheory.DROP_LENGTH_TOO_LONG] >>
  first_x_assum (qspecl_then [`n`, `n'`] mp_tac) >>
  simp[NoAsms] >> metis_tac[]
QED

Theorem sue_segments_supply_assign_interval:
  sue_segments_supply dfg s insts = (segs,s') /\
  k <= LENGTH insts /\ n <= LENGTH (DROP k insts) /\
  EVERY (\inst. inst.inst_opcode = ASSIGN) (TAKE n (DROP k insts)) ==>
  FLAT (TAKE n (DROP k segs)) = TAKE n (DROP k insts)
Proof
  strip_tac >>
  `sue_segments_supply dfg s (TAKE k insts ++ DROP k insts) = (segs,s')` by simp[] >>
  drule sue_segments_supply_append >> strip_tac >>
  qpat_assum `sue_segments_supply _ _ (TAKE _ _) = _`
    (mp_then Any assume_tac sue_segments_supply_length) >>
  `DROP k segs = sy` by (gvs[] >> simp[listTheory.DROP_APPEND]) >>
  `?sm'. sue_segments_supply dfg sm (TAKE n (DROP k insts)) = (TAKE n sy,sm')` by
    (irule sue_segments_supply_take >> goal_assum (drule_at Any) >> simp[]) >>
  drule_all sue_segments_supply_assigns >> strip_tac >>
  gvs[] >> qmatch_goalsub_abbrev_tac `FLAT (MAP f xs)` >>
  `FLAT (MAP (\inst. [inst]) xs) = xs` by (rpt (pop_assum kall_tac) >> Induct_on `xs` >> simp[]) >>
  gvs[Abbr `f`]
QED

Theorem sue_segments_supply_endpoint_resolve:
  sue_segments_supply dfg s insts = (segs,s') /\ ir_supply_inst_ok s /\
  P SUBSET set s.irs_used_vars /\ i < LENGTH insts /\
  (!inst v. MEM inst insts /\ MEM (Var v) inst.inst_operands ==> v IN P) ==>
  EVERY (\a. a.inst_opcode = ASSIGN /\ LENGTH a.inst_outputs = 1 /\
              LENGTH a.inst_operands = 1) (BUTLAST (EL i segs)) /\
  LIST_REL (\op op'. resolve_block_assigns (REVERSE (BUTLAST (EL i segs))) op' = op)
    (EL i insts).inst_operands (LAST (EL i segs)).inst_operands /\
  (!op. (!v. op = Var v ==> v IN P) ==>
        resolve_block_assigns (REVERSE (BUTLAST (EL i segs))) op = op)
Proof
  strip_tac >> drule_all sue_segments_supply_index_ready >> strip_tac >>
  `!v. MEM (Var v) (EL i insts).inst_operands ==> MEM v si.irs_used_vars` by
    metis_tac[listTheory.EL_MEM, pred_setTheory.SUBSET_DEF, listTheory.MEM] >>
  drule_all sue_expand_inst_supply_resolve >> strip_tac >> simp[] >>
  rpt strip_tac >> first_x_assum irule >>
  metis_tac[pred_setTheory.SUBSET_DEF, listTheory.MEM]
QED

Theorem sue_segments_supply_pair_layout:
  sue_segments_supply dfg s insts = (segs,s') /\
  i < j /\ j < LENGTH insts /\
  EVERY (\inst. inst.inst_opcode = ASSIGN) (TAKE (j-SUC i) (DROP (SUC i) insts)) ==>
  sue_segment_offset segs i + LENGTH (EL i segs) - 1 <
    sue_segment_offset segs j + LENGTH (EL j segs) - 1 /\
  TAKE ((sue_segment_offset segs j + LENGTH (EL j segs) - 1) -
        SUC (sue_segment_offset segs i + LENGTH (EL i segs) - 1))
    (DROP (SUC (sue_segment_offset segs i + LENGTH (EL i segs) - 1)) (FLAT segs)) =
  TAKE (j-SUC i) (DROP (SUC i) insts) ++ BUTLAST (EL j segs)
Proof
  strip_tac >> drule sue_segments_supply_length >> strip_tac >>
  drule sue_segments_supply_nonempty >> strip_tac >>
  `i < LENGTH segs /\ j < LENGTH segs /\ EL i segs <> [] /\ EL j segs <> []` by
    (gvs[listTheory.EVERY_EL] >> metis_tac[]) >>
  `LENGTH (EL i segs) > 0 /\ LENGTH (EL j segs) > 0` by
    (Cases_on `EL i segs` >> Cases_on `EL j segs` >> gvs[]) >>
  `sue_segment_offset segs (SUC i) = sue_segment_offset segs i + LENGTH (EL i segs)` by
    (irule sue_segment_offset_suc >> simp[]) >>
  `sue_segment_offset segs (SUC i) <= sue_segment_offset segs j` by
    (irule sue_segment_offset_mono >> simp[]) >>
  `SUC (sue_segment_offset segs i + LENGTH (EL i segs) - 1) =
   sue_segment_offset segs (SUC i)` by decide_tac >>
  conj_tac >- decide_tac >>
  `FLAT (TAKE (j-SUC i) (DROP (SUC i) segs)) =
   TAKE (j-SUC i) (DROP (SUC i) insts)` by
    (irule sue_segments_supply_assign_interval >>
     simp[] >> qexistsl [`dfg`, `s`, `s'`] >> simp[]) >>
  qspecl_then [`segs : instruction list list`, `SUC i`, `j`] mp_tac sue_segment_endpoint_gap >> simp[]
QED

Theorem sue_segments_supply_endpoint_compare:
  sue_segments_supply dfg s insts = (segs,s') /\ ir_supply_inst_ok s /\
  P SUBSET set s.irs_used_vars /\ i < LENGTH insts /\
  (!inst v. MEM inst insts /\ MEM (Var v) inst.inst_operands ==> v IN P) /\
  (!v. p = Var v ==> v IN P) /\ (!v. q = Var v ==> v IN P) /\
  resolve_block_assigns (REVERSE (BUTLAST (EL i segs))) p' = p /\
  same_after_assigns (REVERSE (TAKE i insts)) p q ==>
  same_after_assigns
    (REVERSE (TAKE (sue_segment_offset segs i + LENGTH (EL i segs) - 1) (FLAT segs))) p' q
Proof
  strip_tac >> drule_all sue_segments_supply_endpoint_resolve >> strip_tac >>
  drule sue_segments_supply_length >> strip_tac >>
  drule sue_segments_supply_nonempty >> strip_tac >>
  `i < LENGTH segs /\ EL i segs <> []` by
    (gvs[listTheory.EVERY_EL] >> metis_tac[]) >>
  qspecl_then [`segs : instruction list list`, `i`] mp_tac sue_segment_endpoint_prefix >>
  simp[] >> disch_then SUBST1_TAC >> simp[listTheory.REVERSE_APPEND] >>
  irule same_after_assigns_copy_prefix >>
  simp[listTheory.EVERY_MEM, listTheory.MEM_REVERSE] >>
  `resolve_block_assigns (REVERSE (BUTLAST (EL i segs))) q = q` by metis_tac[] >>
  simp[] >>
  `?sm. sue_segments_supply dfg s (TAKE i insts) = (TAKE i segs,sm)` by
    (irule sue_segments_supply_take >> simp[] >> qexists_tac `s'` >> simp[]) >>
  irule sue_segments_supply_same_after_assigns >>
  qexists_tac `P` >> goal_assum (drule_at Any) >> simp[] >>
  metis_tac[listTheory.MEM_APPEND, listTheory.TAKE_DROP]
QED

Theorem sue_segments_supply_endpoint_operands_two:
  sue_segments_supply dfg s insts = (segs,s') /\ ir_supply_inst_ok s /\
  P SUBSET set s.irs_used_vars /\ i < LENGTH insts /\
  (!inst v. MEM inst insts /\ MEM (Var v) inst.inst_operands ==> v IN P) /\
  (EL i insts).inst_operands = [a;b] ==>
  ?a' b'. (LAST (EL i segs)).inst_operands = [a';b'] /\
    resolve_block_assigns (REVERSE (BUTLAST (EL i segs))) a' = a /\
    resolve_block_assigns (REVERSE (BUTLAST (EL i segs))) b' = b
Proof
  strip_tac >> drule_all sue_segments_supply_endpoint_resolve >>
  simp[listTheory.LIST_REL_CONS1] >> metis_tac[]
QED

Theorem sue_segments_supply_endpoint_operands_three:
  sue_segments_supply dfg s insts = (segs,s') /\ ir_supply_inst_ok s /\
  P SUBSET set s.irs_used_vars /\ i < LENGTH insts /\
  (!inst v. MEM inst insts /\ MEM (Var v) inst.inst_operands ==> v IN P) /\
  (EL i insts).inst_operands = [a;b;c] ==>
  ?a' b' c'. (LAST (EL i segs)).inst_operands = [a';b';c'] /\
    resolve_block_assigns (REVERSE (BUTLAST (EL i segs))) a' = a /\
    resolve_block_assigns (REVERSE (BUTLAST (EL i segs))) b' = b /\
    resolve_block_assigns (REVERSE (BUTLAST (EL i segs))) c' = c
Proof
  strip_tac >> drule_all sue_segments_supply_endpoint_resolve >>
  simp[listTheory.LIST_REL_CONS1] >> metis_tac[]
QED

Theorem sue_segments_supply_revert_forward_pair:
  sue_segments_supply dfg s bb.bb_instructions = (segs,s') /\
  ir_supply_inst_ok s /\ P SUBSET set s.irs_used_vars /\
  (!inst v. MEM inst bb.bb_instructions /\ MEM (Var v) inst.inst_operands ==> v IN P) /\
  revert_forward_pair bb i j ==>
  revert_forward_pair (bb with bb_instructions := FLAT segs)
    (sue_segment_offset segs i + LENGTH (EL i segs) - 1)
    (sue_segment_offset segs j + LENGTH (EL j segs) - 1)
Proof
  strip_tac >>
  qpat_x_assum `revert_forward_pair bb i j`
    (strip_assume_tac o SIMP_RULE (srw_ss())
      [contextCodegenRelTheory.revert_forward_pair_def, get_instruction_def]) >>
  `EVERY (\inst. inst.inst_opcode = ASSIGN)
     (TAKE (j-SUC i) (DROP (SUC i) bb.bb_instructions))` by
    (simp[listTheory.EVERY_EL, listTheory.EL_TAKE, listTheory.EL_DROP] >>
     rpt strip_tac >> first_x_assum irule >> decide_tac) >>
  drule_all sue_segments_supply_endpoint_operands_three >> strip_tac >>
  drule_all sue_segments_supply_endpoint_operands_two >> strip_tac >>
  drule_all sue_segments_supply_pair_layout >> strip_tac >>
  qmatch_goalsub_abbrev_tac `revert_forward_pair _ ii jj` >>
  qmatch_asmsub_abbrev_tac `EVERY _ gap` >>
  rename1 `(LAST (EL i segs)).inst_operands = [pa;sa;ra]` >>
  rename1 `(LAST (EL j segs)).inst_operands = [pb;rb]` >>
  qpat_x_assum `!k. _` kall_tac >>
  `get_instruction (bb with bb_instructions := FLAT segs) ii = SOME (LAST (EL i segs)) /\
   get_instruction (bb with bb_instructions := FLAT segs) jj = SOME (LAST (EL j segs))` by
    (simp[Abbr `ii`, Abbr `jj`] >>
     metis_tac[sue_segments_supply_endpoint_lookup, arithmeticTheory.ADD_COMM]) >>
  `(LAST (EL i segs)).inst_opcode = RETURNDATACOPY /\
   (LAST (EL j segs)).inst_opcode = REVERT` by
    metis_tac[sue_segments_supply_index, sue_expand_inst_supply_last] >>
  pure_rewrite_tac[contextCodegenRelTheory.revert_forward_pair_def] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- suspend "gap_assigns" >>
  qexistsl [`LAST (EL i segs)`, `LAST (EL j segs)`, `pa`, `sa`, `ra`, `pb`, `rb`] >>
  asm_rewrite_tac[] >>
  suspend "comparisons"
QED

Resume sue_segments_supply_revert_forward_pair[comparisons]:
  qpat_x_assum `get_instruction _ ii = _` kall_tac >>
  qpat_x_assum `get_instruction _ jj = _` kall_tac >>
  qpat_x_assum `(LAST (EL i segs)).inst_opcode = _` kall_tac >>
  qpat_x_assum `(LAST (EL j segs)).inst_opcode = _` kall_tac >>
  `EVERY (\a. a.inst_opcode = ASSIGN /\ LENGTH a.inst_outputs = 1 /\
              LENGTH a.inst_operands = 1) (BUTLAST (EL j segs))` by
    (mp_tac (Q.INST [`i` |-> `j`, `insts` |-> `bb.bb_instructions`]
       sue_segments_supply_endpoint_resolve) >> simp[] >> metis_tac[]) >>
  asm_rewrite_tac[basic_block_accessors, listTheory.REVERSE_APPEND] >>
  `!op. resolve_block_assigns
     (REVERSE (BUTLAST (EL j segs)) ++ REVERSE gap) op =
     resolve_block_assigns (REVERSE gap)
       (resolve_block_assigns (REVERSE (BUTLAST (EL j segs))) op)` by
    (irule resolve_block_assigns_copy_append >>
     gvs[listTheory.EVERY_MEM, listTheory.MEM_REVERSE]) >>
  simp_tac (srw_ss()) [] >>
  simp[listTheory.REVERSE_APPEND] >>
  `!op v. MEM op [p;src;rds;p';rds'] /\ op = Var v ==> v IN P` by
    (rpt strip_tac >>
     `MEM (EL i bb.bb_instructions) bb.bb_instructions /\
      MEM (EL j bb.bb_instructions) bb.bb_instructions` by
       metis_tac[listTheory.EL_MEM] >>
     metis_tac[listTheory.MEM]) >>
  `EVERY (\inst. !v. MEM (Var v) inst.inst_operands ==> v IN P) (REVERSE gap)` by
    (simp[listTheory.EVERY_MEM, listTheory.MEM_REVERSE, Abbr `gap`] >>
     metis_tac[listTheory.MEM_APPEND, listTheory.TAKE_DROP]) >>
  `(!v. resolve_block_assigns (REVERSE gap) p' = Var v ==> v IN P) /\
   (!v. resolve_block_assigns (REVERSE gap) rds' = Var v ==> v IN P)` by
    (metis_tac[resolve_block_assigns_preserves_vars, listTheory.MEM]) >>
  rpt conj_tac >>
  simp[Abbr `ii`] >>
  metis_tac[sue_segments_supply_endpoint_compare, arithmeticTheory.ADD_COMM,
            listTheory.MEM, operand_distinct]
QED

Resume sue_segments_supply_revert_forward_pair[gap_assigns]:
  `EVERY (\a. a.inst_opcode = ASSIGN /\ LENGTH a.inst_outputs = 1 /\
              LENGTH a.inst_operands = 1) (BUTLAST (EL j segs))` by
    (mp_tac (Q.INST [`i` |-> `j`, `insts` |-> `bb.bb_instructions`]
       sue_segments_supply_endpoint_resolve) >> simp[] >> metis_tac[]) >>
  `EVERY (\inst. inst.inst_opcode = ASSIGN)
    (TAKE (jj-SUC ii) (DROP (SUC ii) (FLAT segs)))` by
    (asm_rewrite_tac[listTheory.EVERY_APPEND] >>
     gvs[listTheory.EVERY_MEM]) >>
  qpat_x_assum `TAKE _ _ = _` kall_tac >>
  rpt strip_tac >>
  gvs[get_instruction_def] >>
  qpat_x_assum `EVERY _ (TAKE _ _)` mp_tac >>
  simp[listTheory.EVERY_EL, listTheory.EL_TAKE, listTheory.EL_DROP] >>
  disch_then (qspec_then `k-SUC ii` mp_tac) >> simp[] >>
  `SUC ii + (k-SUC ii) = k /\ k-SUC ii < jj-SUC ii /\
   k-SUC ii < LENGTH (FLAT segs) - SUC ii` by decide_tac >> simp[]
QED

Finalise sue_segments_supply_revert_forward_pair

(* end pair transport *)
