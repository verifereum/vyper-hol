(* Numeric SCCP observations for the offset phase of AlgebraicOptimization. *)
Theory o2M2vAoWalkOffsetScratch
Ancestors
  algebraicOptDefs sccpDefs sccpProofsBase venomInst list rich_list finite_map
  passSimulationProps

Theorem m2v_ao_walk_operand_const:
  (!x n. const_lookup a x = CL_Const n ==> const_lookup b x = CL_Const n) /\
  const_eval_operand a op = CL_Const n ==>
  const_eval_operand b op = CL_Const n
Proof
  Cases_on `op` >> simp[const_eval_operand_def]
QED

Theorem m2v_ao_walk_fold_const:
  (!x n. const_lookup a x = CL_Const n ==> const_lookup b x = CL_Const n) /\
  const_try_fold opc a ops = CL_Const n ==>
  const_try_fold opc b ops = CL_Const n
Proof
  qsuff_tac `!ops ws. const_eval_ops a ops = EvalConsts ws /\
    (!x n. const_lookup a x = CL_Const n ==> const_lookup b x = CL_Const n) ==>
    const_eval_ops b ops = EvalConsts ws`
  >- (strip_tac >> simp[const_try_fold_def,AllCaseEqs()] >> metis_tac[]) >>
  Induct >> simp[const_eval_ops_def] >> rpt strip_tac >>
  Cases_on `const_eval_operand a h` >> gvs[] >>
  Cases_on `const_eval_ops a ops` >> gvs[] >>
  imp_res_tac m2v_ao_walk_operand_const >> simp[]
QED

Theorem m2v_ao_walk_update_const:
  (!x n. const_lookup a x = CL_Const n ==> const_lookup b x = CL_Const n) /\
  (!n. av = CL_Const n ==> bv = CL_Const n) ==>
  !x n. const_lookup (a |+ (out,av)) x = CL_Const n ==>
        const_lookup (b |+ (out,bv)) x = CL_Const n
Proof
  strip_tac >> rpt gen_tac >> Cases_on `x = out` >>
  gvs[const_lookup_def,FLOOKUP_UPDATE]
QED

Theorem m2v_ao_walk_forget_const:
  (!x n. const_lookup a x = CL_Const n ==> const_lookup b x = CL_Const n) ==>
  !x n. const_lookup (FOLDL (\l v. l |+ (v,CL_Bottom)) a outs) x = CL_Const n ==>
        const_lookup (FOLDL (\l v. l |+ (v,CL_Bottom)) b outs) x = CL_Const n
Proof
  strip_tac >> rpt gen_tac >> Cases_on `MEM x outs` >>
  gvs[const_lookup_def,foldl_fupdate_bottom]
QED

Theorem m2v_ao_walk_transfer_const:
  a.sl_executable = b.sl_executable /\
  (!x n. const_lookup a.sl_vals x = CL_Const n ==>
         const_lookup b.sl_vals x = CL_Const n) ==>
  !x n. const_lookup (sccp_transfer_inst f i a).sl_vals x = CL_Const n ==>
        const_lookup (sccp_transfer_inst g i b).sl_vals x = CL_Const n
Proof
  strip_tac >> Cases_on `a.sl_executable` >> Cases_on `i.inst_opcode = PHI` >>
  gvs[sccp_transfer_inst_def,LET_THM] >> IF_CASES_TAC >> simp[] >>
  Cases_on `i.inst_outputs` >> simp[] >> Cases_on `i.inst_opcode = ASSIGN` >> simp[] >>
  BasicProvers.EVERY_CASE_TAC >> simp[] >>
  rpt (match_mp_tac m2v_ao_walk_update_const >> simp[]) >>
  rpt (match_mp_tac m2v_ao_walk_forget_const >> simp[]) >>
  rpt strip_tac >>
  FIRST [irule m2v_ao_walk_operand_const >> qexists_tac `a.sl_vals` >> simp[],
         irule m2v_ao_walk_fold_const >> qexists_tac `a.sl_vals` >> simp[],
         gvs[const_lookup_def,FLOOKUP_UPDATE,AllCaseEqs()]]
QED

(* The sole changed ADD has a label operand, so SCCP records Bottom both
   for the original ADD and for its non-foldable OFFSET image. *)
Theorem m2v_ao_walk_offset_transfer_const:
  a.sl_executable = b.sl_executable /\
  (!x n. const_lookup a.sl_vals x = CL_Const n ==>
         const_lookup b.sl_vals x = CL_Const n) ==>
  !x n. const_lookup (sccp_transfer_inst f i a).sl_vals x = CL_Const n ==>
        const_lookup (sccp_transfer_inst g (ao_handle_offset_inst i) b).sl_vals x =
        CL_Const n
Proof
  strip_tac >>
  Cases_on `ao_handle_offset_inst i = i`
  >- (simp[] >> match_mp_tac m2v_ao_walk_transfer_const >> simp[]) >>
  `i.inst_opcode = ADD /\ ?l w. i.inst_operands = [Label l; Lit w]` by
    (Cases_on `i.inst_opcode = ADD` >> gvs[ao_handle_offset_inst_def] >>
     Cases_on `i.inst_operands` >> gvs[] >>
     rename1 `i.inst_operands = a0 :: rest` >> Cases_on `a0` >> gvs[] >>
     Cases_on `rest` >> gvs[] >>
     rename1 `i.inst_operands = Label l :: b0 :: rest` >>
     Cases_on `b0` >> Cases_on `rest` >> gvs[]) >>
  `(sccp_transfer_inst g (ao_handle_offset_inst i) b).sl_vals =
   (sccp_transfer_inst g i b).sl_vals` by
    (simp[ao_handle_offset_inst_def,sccp_transfer_inst_def,is_terminator_def,
          is_sccp_foldable_def,const_try_fold_def,const_eval_ops_def,const_eval_operand_def] >>
     BasicProvers.EVERY_CASE_TAC >> simp[]) >>
  simp[] >> match_mp_tac m2v_ao_walk_transfer_const >> simp[]
QED

Theorem m2v_ao_walk_offset_prefix_const:
  !xs a b.
    a.sl_executable = b.sl_executable /\
    (!x n. const_lookup a.sl_vals x = CL_Const n ==>
           const_lookup b.sl_vals x = CL_Const n) ==>
    (FOLDL (\lat j. sccp_transfer_inst f j lat) a xs).sl_executable =
    (FOLDL (\lat j. sccp_transfer_inst g j lat) b
      (MAP ao_handle_offset_inst xs)).sl_executable /\
    !x n. const_lookup (FOLDL (\lat j. sccp_transfer_inst f j lat) a xs).sl_vals x =
          CL_Const n ==>
          const_lookup (FOLDL (\lat j. sccp_transfer_inst g j lat) b
            (MAP ao_handle_offset_inst xs)).sl_vals x = CL_Const n
Proof
  Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  first_x_assum irule >> simp[sccp_transfer_executable] >>
  match_mp_tac m2v_ao_walk_offset_transfer_const >> simp[]
QED

Theorem m2v_ao_walk_offset_phi_shape:
  ((ao_handle_offset_inst i).inst_opcode = PHI <=> i.inst_opcode = PHI) /\
  (i.inst_opcode = PHI ==> ao_handle_offset_inst i = i)
Proof
  Cases_on `i.inst_opcode = ADD` >> simp[ao_handle_offset_inst_def] >>
  BasicProvers.EVERY_CASE_TAC >> simp[]
QED

Theorem m2v_ao_walk_offset_phis_const:
  !xs va vb a b.
    a.sl_executable = b.sl_executable /\
    (!x n. const_lookup va x = CL_Const n ==> const_lookup vb x = CL_Const n) /\
    (!x n. const_lookup a.sl_vals x = CL_Const n ==>
           const_lookup b.sl_vals x = CL_Const n) ==>
    (sccp_eval_phis_for_edge u va xs a).sl_executable =
    (sccp_eval_phis_for_edge u vb (MAP ao_handle_offset_inst xs) b).sl_executable /\
    !x n. const_lookup (sccp_eval_phis_for_edge u va xs a).sl_vals x = CL_Const n ==>
          const_lookup (sccp_eval_phis_for_edge u vb
            (MAP ao_handle_offset_inst xs) b).sl_vals x = CL_Const n
Proof
  Induct >> simp[sccp_eval_phis_for_edge_def] >> rpt gen_tac >> strip_tac >>
  PURE_REWRITE_TAC[GSYM sccp_eval_phis_for_edge_def] >>
  first_x_assum irule >> simp[m2v_ao_walk_offset_phi_shape] >>
  rename1 `inst.inst_opcode = PHI` >>
  Cases_on `inst.inst_opcode = PHI` >>
  simp[m2v_ao_walk_offset_phi_shape,sccp_eval_phi_for_edge_def] >>
  BasicProvers.EVERY_CASE_TAC >> gvs[] >>
  match_mp_tac m2v_ao_walk_update_const >> simp[] >>
  rpt strip_tac >> irule m2v_ao_walk_operand_const >> qexists_tac `va` >> simp[]
QED

Theorem m2v_ao_walk_offset_run_const:
  let z = sccp_bottom with sl_executable := T in
  let p = FOLDL (\lat i. sccp_transfer_inst f i lat) z (FRONT ps) in
  let p' = FOLDL (\lat i. sccp_transfer_inst g i lat) z
             (FRONT (MAP ao_handle_offset_inst ps)) in
  let a = if u = v then z else
    sccp_eval_phis_for_edge u p.sl_vals bs (p with sl_targets := FEMPTY) in
  let b = if u = v then z else
    sccp_eval_phis_for_edge u p'.sl_vals (MAP ao_handle_offset_inst bs)
      (p' with sl_targets := FEMPTY) in
  let r = FOLDL (\lat i. sccp_transfer_inst f i lat) a (FRONT bs) in
  let r' = FOLDL (\lat i. sccp_transfer_inst g i lat) b
             (FRONT (MAP ao_handle_offset_inst bs)) in
  const_eval_operand r.sl_vals c = CL_Const n ==>
  const_eval_operand r'.sl_vals c = CL_Const n
Proof
  simp[LET_THM,GSYM MAP_FRONT] >>
  qabbrev_tac `z = sccp_bottom with sl_executable := T` >>
  qabbrev_tac `p = FOLDL (\lat i. sccp_transfer_inst f i lat) z (FRONT ps)` >>
  qabbrev_tac `q = FOLDL (\lat i. sccp_transfer_inst g i lat) z
                         (MAP ao_handle_offset_inst (FRONT ps))` >>
  `p.sl_executable = q.sl_executable /\
   (!x n. const_lookup p.sl_vals x = CL_Const n ==>
          const_lookup q.sl_vals x = CL_Const n)` by
    (simp[Abbr `p`,Abbr `q`] >> match_mp_tac m2v_ao_walk_offset_prefix_const >> simp[]) >>
  qabbrev_tac `a = if u = v then z else
    sccp_eval_phis_for_edge u p.sl_vals bs (p with sl_targets := FEMPTY)` >>
  qabbrev_tac `b = if u = v then z else
    sccp_eval_phis_for_edge u q.sl_vals (MAP ao_handle_offset_inst bs)
      (q with sl_targets := FEMPTY)` >>
  `a.sl_executable = b.sl_executable /\
   (!x n. const_lookup a.sl_vals x = CL_Const n ==>
          const_lookup b.sl_vals x = CL_Const n)` by
    (simp[Abbr `a`,Abbr `b`] >> Cases_on `u = v` >> simp[] >>
     match_mp_tac m2v_ao_walk_offset_phis_const >> simp[]) >>
  qabbrev_tac `r = FOLDL (\lat i. sccp_transfer_inst f i lat) a (FRONT bs)` >>
  qabbrev_tac `r' = FOLDL (\lat i. sccp_transfer_inst g i lat) b
                          (MAP ao_handle_offset_inst (FRONT bs))` >>
  `r.sl_executable = r'.sl_executable /\
   (!x n. const_lookup r.sl_vals x = CL_Const n ==>
          const_lookup r'.sl_vals x = CL_Const n)` by
    (simp[Abbr `r`,Abbr `r'`] >> match_mp_tac m2v_ao_walk_offset_prefix_const >> simp[]) >>
  metis_tac[m2v_ao_walk_operand_const]
QED

Theorem m2v_ao_walk_offset_lookup:
  lookup_block l bbs = SOME bb /\ bb.bb_instructions <> [] /\
  (LAST bb.bb_instructions).inst_opcode <> ADD ==>
  let edit = \b. b with bb_instructions := MAP ao_handle_offset_inst b.bb_instructions in
  lookup_block l (MAP edit bbs) = SOME (edit bb) /\
  (edit bb).bb_instructions <> [] /\
  LAST (edit bb).bb_instructions = LAST bb.bb_instructions
Proof
  strip_tac >> simp[LET_THM,lookup_block_map,ao_handle_offset_inst_def]
QED

Theorem m2v_ao_walk_offset_observes:
  g = f with fn_blocks := MAP
      (\b. b with bb_instructions := MAP ao_handle_offset_inst b.bb_instructions)
      f.fn_blocks /\
  lookup_block v f.fn_blocks = SOME B /\ B.bb_instructions <> [] /\
  (LAST B.bb_instructions).inst_opcode = JNZ /\
  (LAST B.bb_instructions).inst_operands = [c; Label t; Label e] /\
  (u <> v ==> lookup_block u f.fn_blocks = SOME P /\ P.bb_instructions <> [] /\
     (LAST P.bb_instructions).inst_opcode = JMP /\
     (LAST P.bb_instructions).inst_operands = [Label v]) ==>
  ?P' B' c'.
    lookup_block v g.fn_blocks = SOME B' /\ B'.bb_instructions <> [] /\
    (LAST B'.bb_instructions).inst_opcode = JNZ /\
    (LAST B'.bb_instructions).inst_operands = [c'; Label t; Label e] /\
    (u <> v ==> lookup_block u g.fn_blocks = SOME P' /\ P'.bb_instructions <> [] /\
       (LAST P'.bb_instructions).inst_opcode = JMP /\
       (LAST P'.bb_instructions).inst_operands = [Label v]) /\
    let z = sccp_bottom with sl_executable := T in
    let p = FOLDL (\lat i. sccp_transfer_inst f i lat) z (FRONT P.bb_instructions) in
    let p' = FOLDL (\lat i. sccp_transfer_inst g i lat) z (FRONT P'.bb_instructions) in
    let a = if u = v then z else
      sccp_eval_phis_for_edge u p.sl_vals B.bb_instructions (p with sl_targets := FEMPTY) in
    let b = if u = v then z else
      sccp_eval_phis_for_edge u p'.sl_vals B'.bb_instructions (p' with sl_targets := FEMPTY) in
    let r = FOLDL (\lat i. sccp_transfer_inst f i lat) a (FRONT B.bb_instructions) in
    let r' = FOLDL (\lat i. sccp_transfer_inst g i lat) b (FRONT B'.bb_instructions) in
    !n. const_eval_operand r.sl_vals c = CL_Const n ==>
        ?n'. const_eval_operand r'.sl_vals c' = CL_Const n' /\ (n = 0w <=> n' = 0w)
Proof
  strip_tac >>
  qexistsl [`P with bb_instructions := MAP ao_handle_offset_inst P.bb_instructions`,
            `B with bb_instructions := MAP ao_handle_offset_inst B.bb_instructions`, `c`] >>
  `lookup_block v g.fn_blocks = SOME
     (B with bb_instructions := MAP ao_handle_offset_inst B.bb_instructions) /\
   MAP ao_handle_offset_inst B.bb_instructions <> [] /\
   LAST (MAP ao_handle_offset_inst B.bb_instructions) = LAST B.bb_instructions` by
    (drule m2v_ao_walk_offset_lookup >> simp[LET_THM]) >>
  simp[] >> conj_tac
  >- (strip_tac >> res_tac >> simp[lookup_block_map,ao_handle_offset_inst_def]) >>
  simp[LET_THM] >> rpt strip_tac >>
  qexists_tac `n` >> simp[] >>
  drule (SIMP_RULE bool_ss [LET_THM] m2v_ao_walk_offset_run_const) >> simp[]
QED
