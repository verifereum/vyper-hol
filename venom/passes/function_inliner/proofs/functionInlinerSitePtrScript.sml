Theory functionInlinerSitePtr
Ancestors
  ptrStaticDiscipline
  functionInlinerSiteFitFreshVars
  lowerDloadPtrStatic
  functionInlinerSiteShape functionInlinerSiteInv functionInlinerContract
  functionInlinerDefs functionInlinerPtrCheck ptrDiscipline callLayoutDefs paramLayout
  fnFrameBoundaryEntryParams concretizeAnalysisRoots fnPlanLineageDemand
  unitShapeDefs venomInst fcgDefs words pred_set list o1ContractMakeSsaPtrOk pointerClosure simplifyCfgPhiRepair venomWfProps pointerConfinedDefs venomExecSemantics pointerConfinedProps o1LowerDloadClosure venomWf simplifyCfgDefs simplifyCfgShape o1PassContract venomExecProofs arithmetic functionInlinerOrigin functionInlinerSiteLayout

  fmpRestoreEraseProps fmpRestoreCheck venomInstIdsProps o2PtrRowBase o2PtrRow o2PtrAddr

Definition inline_ptr_fields_def:
  inline_ptr_fields i =
    (i.inst_opcode,
     if i.inst_opcode = PHI then FILTER (\op. ?v. op = Var v) i.inst_operands
     else i.inst_operands,
     i.inst_outputs)
End

Theorem inline_ptr_filter_vars[local]:
  FILTER (\op. ?v. op = Var v) ops = MAP Var (operand_vars ops)
Proof
  Induct_on `ops` >> simp[operand_vars_def] >> Cases_on `h` >>
  simp[operand_vars_def, operand_var_def]
QED

Theorem inline_ptr_fields_subst_phi[local]:
  i.inst_opcode = PHI ==>
  inline_ptr_fields (subst_label_inst old new i) = inline_ptr_fields i
Proof
  simp[inline_ptr_fields_def, cfgTransformTheory.subst_label_inst_def,
       inline_ptr_filter_vars, cfgNormSupplyProofsTheory.operand_vars_subst_label_ops]
QED

Theorem inline_ptr_fields_fix_phis:
  MAP inline_ptr_fields (fn_insts (fix_inline_phis old new ret fn)) =
  MAP inline_ptr_fields (fn_insts fn)
Proof
  simp[fix_inline_phis_def, fn_insts_def, venomFnInstsProofsTheory.fn_insts_blocks_flat,
       MAP_FLAT, MAP_MAP_o, combinTheory.o_DEF] >>
  AP_TERM_TAC >> irule MAP_CONG >> simp[] >> rpt strip_tac >>
  IF_CASES_TAC >> simp[MAP_MAP_o, combinTheory.o_DEF] >>
  irule MAP_CONG >> simp[] >> rpt strip_tac >>
  Cases_on `x'.inst_opcode = PHI` >> simp[inline_ptr_fields_subst_phi]
QED

Definition inline_ptr_edge_def:
  inline_ptr_edge fn u v <=>
    ?i. MEM i (fn_insts fn) /\
        is_pointer_preserving_op i.inst_opcode /\
        MEM (Var u) i.inst_operands /\ MEM v i.inst_outputs
End

Theorem inline_ptr_edge_fields:
  inline_ptr_edge fn u v <=>
  ?op args outs. MEM (op,args,outs) (MAP inline_ptr_fields (fn_insts fn)) /\
     is_pointer_preserving_op op /\ MEM (Var u) args /\ MEM v outs
Proof
  simp[inline_ptr_edge_def, MEM_MAP, inline_ptr_fields_def] >>
  eq_tac >> rpt strip_tac >> gvs[]
  >- (qexistsl_tac [`i.inst_opcode`,
        `if i.inst_opcode = PHI then FILTER (\op. ?v. op = Var v) i.inst_operands
         else i.inst_operands`, `i.inst_outputs`] >>
      conj_tac >- (qexists_tac `i` >> simp[]) >>
      IF_CASES_TAC >> simp[MEM_FILTER]) >>
  rename1 `MEM j (fn_insts fn)` >> qexists_tac `j` >>
  Cases_on `j.inst_opcode = PHI` >> gvs[MEM_FILTER]
QED

Definition inline_param_roots_def:
  inline_param_roots P fn =
    {v | ?i k. MEM i (fn_insts fn) /\ i.inst_opcode = PARAM /\
      i.inst_operands = [Lit k] /\ w2n k IN P fn.fn_name /\
      inst_output i = SOME v}
End

Definition inline_dalloca_roots_def:
  inline_dalloca_roots fn =
    {v | ?i. MEM i (fn_insts fn) /\ i.inst_opcode = DALLOCA /\
      inst_output i = SOME v}
End

Theorem inline_ptr_roots_split:
  ptr_roots P fn = alloca_roots fn UNION inline_dalloca_roots fn UNION
                  inline_param_roots P fn
Proof
  simp[ptr_roots_def, inline_dalloca_roots_def, inline_param_roots_def]
QED

Theorem inline_ptr_root_fields:
  (?i. MEM i (fn_insts fn) /\ i.inst_opcode = opc /\ inst_output i = SOME v /\
       (opc = PARAM ==> i.inst_operands = [Lit k])) <=>
  ?ops. MEM (opc,ops,[v]) (MAP inline_ptr_fields (fn_insts fn)) /\
        (opc = PARAM ==> ops = [Lit k])
Proof
  simp[inline_ptr_fields_def, inst_output_def, MEM_MAP, AllCaseEqs()] >>
  eq_tac >> rpt strip_tac >> gvs[]
  >- (qexists_tac `if i.inst_opcode = PHI then
        FILTER (\op. ?v. op = Var v) i.inst_operands else i.inst_operands` >>
      conj_tac >- (qexists_tac `i` >> Cases_on `i.inst_opcode = PHI` >> simp[]) >>
      strip_tac >> gvs[]) >>
  rename1 `MEM j (fn_insts fn)` >> qexists_tac `j` >> simp[]
QED

Theorem inline_ptr_edges_close[local]:
  FINITE A /\ A SUBSET B /\
  (!u v. inline_ptr_edge fn u v /\ u IN B ==> v IN B) ==>
  pointer_derived_vars fn A SUBSET B
Proof
  strip_tac >> irule o1LowerDloadClosureTheory.pointer_derived_vars_least >>
  simp[] >> fs[inline_ptr_edge_def] >> metis_tac[]
QED

Theorem inline_ptr_edge_forward[local]:
  FINITE A /\ inline_ptr_edge fn u v /\ u IN pointer_derived_vars fn A ==>
  v IN pointer_derived_vars fn A
Proof
  rw[inline_ptr_edge_def] >>
  metis_tac[o1LowerDloadClosureTheory.pointer_derived_vars_forward]
QED

Theorem inline_ptr_rewrite_body[local]:
  !body args outs ret p labs q.
    no_param_insts body ==>
    rewrite_inline_insts args outs ret (MAP (clone_instruction p labs) body) q =
      (FLAT (MAP (\i. FST (rewrite_inline_inst args outs ret
                          (clone_instruction p labs i) 0)) body),q)
Proof
  Induct >> simp[rewrite_inline_insts_def, no_param_insts_def,
                 pairTheory.UNCURRY] >> rpt strip_tac >>
  simp[Once rewrite_inline_inst_def, clone_instruction_def, LET_THM] >>
  simp[Once rewrite_inline_inst_def, clone_instruction_def, LET_THM] >>
  IF_CASES_TAC >> simp[]
QED

Definition inline_ptr_bind_def:
  inline_ptr_bind args p labs k i =
    (clone_instruction p labs i) with
      <| inst_opcode := ASSIGN; inst_operands := [EL k args] |>
End

Theorem inline_ptr_mem_bind[local]:
  param_insts_from 0 ps /\ LENGTH ps < dimword (:256) ==>
  (MEM ri (MAPi (inline_ptr_bind args p labs) ps) <=>
   ?i k. k < LENGTH ps /\ MEM i ps /\ param_inst_at k i /\
         ri = inline_ptr_bind args p labs k i)
Proof
  strip_tac >> simp[indexedListsTheory.MEM_MAPi] >> eq_tac >> rpt strip_tac
  >- (qexistsl_tac [`EL n ps`,`n`] >> simp[EL_MEM] >>
      drule_all fnFrameBoundaryEntryParamsTheory.param_insts_from_el >> simp[]) >>
  fs[MEM_EL] >> rename1 `i = EL j ps` >> gvs[] >>
  `param_inst_at j (EL j ps)` by
    (qspec_then `ps` (qspecl_then [`0`,`j`] mp_tac) fnFrameBoundaryEntryParamsTheory.param_insts_from_el >> simp[]) >>
  `j = k` by
    (`j < dimword (:256) /\ k < dimword (:256)` by decide_tac >>
     gvs[param_inst_at_def, arithmeticTheory.LESS_MOD]) >>
  gvs[] >> metis_tac[]
QED

Theorem inline_ptr_rewrite_members[local]:
  !L q. q + LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) L) <= LENGTH args ==>
  (MEM ri (FST (rewrite_inline_insts args outs ret (MAP (clone_instruction p labs) L) q)) <=>
   (?i. MEM i L /\ ~is_param_opcode i.inst_opcode /\
        MEM ri (FST (rewrite_inline_inst args outs ret (clone_instruction p labs i) 0))) \/
   MEM ri (MAPi (\k i. inline_ptr_bind args p labs (q + k) i)
               (FILTER (\i. is_param_opcode i.inst_opcode) L)))
Proof
  Induct_on `L` >- simp[rewrite_inline_insts_def, indexedListsTheory.MAPi_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `is_param_opcode h.inst_opcode`
  >- (`q < LENGTH args /\ SUC q + LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) L) <= LENGTH args` by
        (fs[] >> decide_tac) >>
      `rewrite_inline_inst args outs ret (clone_instruction p labs h) q =
        ([inline_ptr_bind args p labs q h],SUC q)` by
        simp[rewrite_inline_inst_def, clone_instruction_def, inline_ptr_bind_def, ADD1] >>
      first_x_assum (qspec_then `SUC q` mp_tac) >> simp[] >>
      simp[Once rewrite_inline_insts_def, pairTheory.UNCURRY,
           indexedListsTheory.MAPi_def, combinTheory.o_DEF, ADD_CLAUSES] >>
      `MAPi (\k i. inline_ptr_bind args p labs (SUC (k + q)) i)
            (FILTER (\i. is_param_opcode i.inst_opcode) L) =
       MAPi (\k i. inline_ptr_bind args p labs (SUC (q + k)) i)
            (FILTER (\i. is_param_opcode i.inst_opcode) L)` by
        (irule indexedListsTheory.MAPi_CONG >> simp[] >> metis_tac[ADD_COMM]) >>
      pop_assum (fn th => PURE_ONCE_REWRITE_TAC[th]) >>
      metis_tac[]) >>
  `rewrite_inline_inst args outs ret (clone_instruction p labs h) q =
    (FST (rewrite_inline_inst args outs ret (clone_instruction p labs h) 0),q)` by
    (simp[rewrite_inline_inst_def, clone_instruction_def] >> IF_CASES_TAC >> simp[]) >>
  first_x_assum (qspec_then `q` mp_tac) >> fs[] >>
  simp[Once rewrite_inline_insts_def, pairTheory.UNCURRY] >> metis_tac[]

QED

Theorem inline_ptr_filtered_params[local]:
  canonical_entry_params_from 0 (FILTER (\i. is_param_opcode i.inst_opcode) L) ==>
  param_insts_from 0 (FILTER (\i. is_param_opcode i.inst_opcode) L)
Proof
  strip_tac >>
  qabbrev_tac `ps = FILTER (\i. is_param_opcode i.inst_opcode) L` >>
  `EVERY (\i. is_param_opcode i.inst_opcode) ps` by
    simp[Abbr`ps`, EVERY_MEM, MEM_FILTER] >>
  drule_then (qx_choosel_then [`users`,`fmp`,`retpc`,`body0`]
    (MAP_EVERY assume_tac o CONJUNCTS)) canonical_entry_params_from_sound >>
  `body0 = []` by
    (qpat_x_assum `EVERY (\i. is_param_opcode i.inst_opcode) ps` mp_tac >>
     qpat_x_assum `ps = users ++ fmp ++ retpc ++ body0` (fn th => REWRITE_TAC[th]) >>
     simp[EVERY_APPEND] >> Cases_on `body0` >> fs[no_param_insts_def]) >>
  metis_tac[APPEND_NIL]
QED

Theorem inline_ptr_rewrite_entry[local]:
  canonical_entry_params_from 0 (FILTER (\i. is_param_opcode i.inst_opcode) L) /\
  LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) L) = LENGTH args /\
  LENGTH L < dimword (:256) ==>
  (MEM ri (FST (rewrite_inline_insts args outs ret (MAP (clone_instruction p labs) L) 0)) <=>
   (?i. MEM i L /\ ~is_param_opcode i.inst_opcode /\
        MEM ri (FST (rewrite_inline_inst args outs ret (clone_instruction p labs i) 0))) \/
   (?i k. MEM i L /\ param_inst_at k i /\ k < LENGTH args /\
          ri = inline_ptr_bind args p labs k i))
Proof
  strip_tac >>
  `param_insts_from 0 (FILTER (\i. is_param_opcode i.inst_opcode) L)` by
    metis_tac[inline_ptr_filtered_params] >>
  `LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) L) < dimword (:256)` by
    (irule LESS_EQ_LESS_TRANS >> qexists_tac `LENGTH L` >>
     simp[rich_listTheory.LENGTH_FILTER_LEQ]) >>
  mp_tac (Q.SPECL [`L`,`0`] inline_ptr_rewrite_members) >> simp[] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  simp[inline_ptr_mem_bind, MEM_FILTER, param_inst_at_def] >> metis_tac[]
QED

Theorem inline_ptr_mem_mapped_blocks[local]:
  MEM i (fn_insts_blocks (MAP f bbs)) <=>
  ?bb. MEM bb bbs /\ MEM i (f bb).bb_instructions
Proof
  simp[venomFnInstsProofsTheory.fn_insts_blocks_flat, MAP_MAP_o,
       combinTheory.o_DEF, MEM_FLAT, MEM_MAP, PULL_EXISTS] >> metis_tac[]
QED

Theorem inline_ptr_cloned_block_map[local]:
  FST (rewrite_inline_blocks args outs ret (clone_function p fn).fn_blocks 0) =
  MAP (\bb. FST (rewrite_inline_block args outs ret
                  (clone_basic_block p (fn_labels fn) bb) 0)) fn.fn_blocks
Proof
  simp[functionInlinerWfTheory.rewrite_inline_blocks_map,
       clone_function_def, MAP_MAP_o, combinTheory.o_DEF]
QED

Theorem inline_ptr_clone_parts[local]:
  param_layout_ok fn /\ IS_SOME (fn_retpc_param fn) /\
  LENGTH (fn_entry_insts fn) < dimword (:256) /\
  LENGTH args = LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts fn)) ==>
  (MEM ri (fn_insts_blocks (FST (rewrite_inline_blocks args outs ret
                    (clone_function p fn).fn_blocks 0))) <=>
   (?i. MEM i (fn_insts fn) /\ ~is_param_opcode i.inst_opcode /\
        MEM ri (FST (rewrite_inline_inst args outs ret
                    (clone_instruction p (fn_labels fn) i) 0))) \/
   (?i k. MEM i (fn_insts fn) /\ param_inst_at k i /\ k < LENGTH args /\
          ri = inline_ptr_bind args p (fn_labels fn) k i))
Proof
  strip_tac >>
  Cases_on `fn.fn_blocks` >> fs[param_layout_ok_def] >>
  rename1 `fn.fn_blocks = entry::rest` >>
  `fn_entry_insts fn = entry.bb_instructions` by fs[fn_entry_insts_def, entry_block_def] >>
  pure_rewrite_tac[inline_ptr_cloned_block_map, inline_ptr_mem_mapped_blocks] >>
  simp[MEM_fn_insts_blocks_iff, fn_insts_def, rewrite_inline_block_def,
       clone_basic_block_def, pairTheory.UNCURRY] >>
  qmatch_goalsub_abbrev_tac `MAP (clone_instruction p labs) _` >>
  `MEM ri (FST (rewrite_inline_insts args outs ret
     (MAP (clone_instruction p labs) entry.bb_instructions) 0)) <=>
    (?i. MEM i entry.bb_instructions /\ ~is_param_opcode i.inst_opcode /\
         MEM ri (FST (rewrite_inline_inst args outs ret (clone_instruction p labs i) 0))) \/
    (?i k. MEM i entry.bb_instructions /\ param_inst_at k i /\ k < LENGTH args /\
           ri = inline_ptr_bind args p labs k i)` by
    (irule inline_ptr_rewrite_entry >> metis_tac[]) >>
  `!bb. MEM bb rest ==>
    (MEM ri (FST (rewrite_inline_insts args outs ret (MAP (clone_instruction p labs)
      bb.bb_instructions) 0)) <=>
     ?i. MEM i bb.bb_instructions /\ MEM ri (FST (rewrite_inline_inst args outs ret
                  (clone_instruction p labs i) 0)))` by
    (fs[EVERY_MEM] >> simp[inline_ptr_rewrite_body, MEM_FLAT, MEM_MAP] >> metis_tac[]) >>
  simp[RIGHT_AND_OVER_OR, EXISTS_OR_THM, PULL_EXISTS] >>
  fs[EVERY_MEM, no_param_insts_def, param_inst_at_def] >> metis_tac[]
QED

Theorem inline_ptr_exists_split[local]:
  !b bbs bb i jmp Q.
  oEL b bbs = SOME bb /\ i < LENGTH bb.bb_instructions /\
  ~Q (EL i bb.bb_instructions) /\ ~Q jmp ==>
  ((EXISTS Q (fn_insts_blocks (LUPDATE
       (bb with bb_instructions := TAKE i bb.bb_instructions ++ [jmp]) b bbs)) \/
    EXISTS Q (DROP (SUC i) bb.bb_instructions)) <=>
   EXISTS Q (fn_insts_blocks bbs))
Proof
  Induct >> Cases_on `bbs` >>
  simp[oEL_THM, LUPDATE_def, venomFnInstsProofsTheory.fn_insts_blocks_flat,
       EXISTS_APPEND] >>
  rpt strip_tac
  >- (`h.bb_instructions = TAKE i h.bb_instructions ++
         EL i h.bb_instructions :: DROP (SUC i) h.bb_instructions` by
       metis_tac[TAKE_DROP, rich_listTheory.DROP_CONS_EL] >>
      qpat_x_assum `h.bb_instructions = _` (fn th => CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [th]))) >>
      simp[EXISTS_APPEND] >> metis_tac[]) >>
  first_x_assum (qspecl_then [`t`,`EL b t`,`i`,`jmp`,`Q`] mp_tac) >>
  simp[oEL_THM, venomFnInstsProofsTheory.fn_insts_blocks_flat] >> metis_tac[]
QED

Theorem inline_ptr_call_fields[local]:
  oEL b caller.fn_blocks = SOME bb /\ i < LENGTH bb.bb_instructions /\
  (EL i bb.bb_instructions).inst_opcode = INVOKE /\
  opc <> INVOKE /\ opc <> JMP ==>
  (MEM (opc,ops,outs) (MAP inline_ptr_fields
                 (fn_insts (SND (inline_call_site p ret n caller callee b i)))) <=>
   MEM (opc,ops,outs) (MAP inline_ptr_fields (fn_insts caller)) \/
   MEM (opc,ops,outs) (MAP inline_ptr_fields (fn_insts_blocks
        (FST (rewrite_inline_blocks
          (rotate_invoke_ops (EL i bb.bb_instructions).inst_operands)
          (EL i bb.bb_instructions).inst_outputs ret
          (clone_function p callee).fn_blocks 0)))))
Proof
  strip_tac >> drule functionInlinerSiteLayoutTheory.inline_call_site_blocks >>
  disch_then (qspecl_then [`ret`,`p`,`n`,`i`,`callee`] assume_tac) >>
  `!xs ys. fn_insts_blocks (xs ++ ys) = fn_insts_blocks xs ++ fn_insts_blocks ys` by
    simp[venomFnInstsProofsTheory.fn_insts_blocks_flat, FLAT_APPEND, MAP_APPEND] >>
  `!xs. fn_insts_blocks [xs] = xs.bb_instructions` by
    simp[venomFnInstsProofsTheory.fn_insts_blocks_flat] >>
  `!bs. MAP inline_ptr_fields (fn_insts_blocks (SND (renumber_inline_blocks (SUC n) bs))) =
         MAP inline_ptr_fields (fn_insts_blocks bs)` by
    (strip_tac >> irule functionInlinerSiteLayoutTheory.inline_renumber_inst_projection >>
     simp[inline_ptr_fields_def]) >>
  simp[fn_insts_def, MAP_APPEND] >>
  qmatch_goalsub_abbrev_tac `LUPDATE (bb with bb_instructions := TAKE i _ ++ [jmp]) b _` >>
  qspecl_then [`b`,`caller.fn_blocks`,`bb`,`i`,`jmp`,
               `\j. (opc,ops,outs) = inline_ptr_fields j`]
    mp_tac inline_ptr_exists_split >>
  simp[EXISTS_MEM, MEM_MAP] >>
  impl_tac >- simp[inline_ptr_fields_def, Abbr `jmp`] >> metis_tac[]
QED

Theorem inline_ptr_one_site_fields[local]:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,i) /\
  call = EL i (EL b caller.fn_blocks).bb_instructions /\
  opc <> INVOKE /\ opc <> JMP ==>
  (MEM (opc,ops,outs) (MAP inline_ptr_fields (fn_insts out)) <=>
      MEM (opc,ops,outs) (MAP inline_ptr_fields (fn_insts caller)) \/
      MEM (opc,ops,outs) (MAP inline_ptr_fields (fn_insts_blocks
        (FST (rewrite_inline_blocks (rotate_invoke_ops call.inst_operands)
          call.inst_outputs
          (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
          (clone_function (inline_prefix ist.is_inline_count) callee).fn_blocks 0)))))
Proof
  strip_tac >>
  `b < LENGTH caller.fn_blocks /\
    i < LENGTH (EL b caller.fn_blocks).bb_instructions /\
    (EL i (EL b caller.fn_blocks).bb_instructions).inst_opcode = INVOKE` by
    (drule functionInlinerWfTheory.find_invoke_site_indices >> simp[]) >>
  qpat_x_assum `inline_one_site _ _ _ _ = _` mp_tac >>
  simp[inline_one_site_def, pairTheory.UNCURRY] >> CASE_TAC >>
  simp[] >> strip_tac >> gvs[inline_ptr_fields_fix_phis] >>
  irule inline_ptr_call_fields >> simp[oEL_THM]
QED

Theorem inline_ptr_bind_fields[local,simp]:
  inline_ptr_fields (inline_ptr_bind args p labs k i) =
  (ASSIGN,[EL k args],MAP (STRCAT p) i.inst_outputs)
Proof
  simp[inline_ptr_bind_def, inline_ptr_fields_def, clone_instruction_def, SF ETA_ss]
QED

Theorem inline_ptr_clone_operand_var[local,simp]:
  (clone_operand p labs op = Var x <=> ?v. op = Var v /\ x = STRCAT p v)
Proof
  mp_tac (Q.INST [`ops` |-> `[op]`, `v` |-> `x`]
    functionInlinerSiteShapeTheory.inline_da_clone_operand_var) >>
  simp[] >> metis_tac[]
QED

Theorem inline_ptr_nonparam_rewrite[local]:
  ~is_param_opcode i.inst_opcode ==>
  (MEM ri (FST (rewrite_inline_inst args outs ret i 0)) <=>
   (i.inst_opcode <> RET /\ i.inst_opcode <> RETFMP /\ ri = i) \/
   ((i.inst_opcode = RET \/ i.inst_opcode = RETFMP) /\
    (ri = i with <| inst_opcode := JMP; inst_operands := [Label ret]; inst_outputs := [] |> \/
     ?k. k < LENGTH (FILTER (\op. ~is_label_op op)
                     (TAKE (LENGTH i.inst_operands - 1) i.inst_operands)) /\
         ri = <| inst_id := 0; inst_opcode := ASSIGN;
                 inst_operands := [EL k (FILTER (\op. ~is_label_op op)
                     (TAKE (LENGTH i.inst_operands - 1) i.inst_operands))];
                 inst_outputs := [EL k outs];
                 inst_error_msg := NONE; inst_alloc_pin := NONE |>)))
Proof
  simp[rewrite_inline_inst_def, indexedListsTheory.MEM_MAPi,
       SF boolSimps.COND_elim_ss] >> metis_tac[]
QED

Theorem inline_ptr_no_fmp_param[local]:
  fn_ptr_ok P fn ==> !i. MEM i (fn_insts fn) ==> i.inst_opcode <> FMP_PARAM
Proof
  strip_tac >> gen_tac >> strip_tac >>
  Cases_on `i.inst_opcode = SETFMP` >> simp[] >>
  drule_all fn_ptr_ok_non_setfmp >> simp[]
QED

Theorem inline_ptr_splice_fields_from_clauses[local]:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,i) /\
  call = EL i (EL b caller.fn_blocks).bb_instructions /\
  args = rotate_invoke_ops call.inst_operands /\
  param_layout_ok callee /\ IS_SOME (fn_retpc_param callee) /\
  (!j. MEM j (fn_insts callee) ==> j.inst_opcode <> FMP_PARAM) /\
  LENGTH (fn_entry_insts callee) < dimword (:256) /\
  LENGTH args = LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts callee)) /\
  opc <> INVOKE /\ opc <> JMP ==>
  (MEM (opc,ops,outs) (MAP inline_ptr_fields (fn_insts out)) <=>
    MEM (opc,ops,outs) (MAP inline_ptr_fields (fn_insts caller)) \/
    (?j rj. MEM j (fn_insts callee) /\ ~is_param_opcode j.inst_opcode /\
      MEM rj (FST (rewrite_inline_inst args call.inst_outputs
        (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
        (clone_instruction (inline_prefix ist.is_inline_count) (fn_labels callee) j) 0)) /\
      (opc,ops,outs) = inline_ptr_fields rj) \/
    (?j k. MEM j (fn_insts callee) /\ param_inst_at k j /\ k < LENGTH args /\
      (opc,ops,outs) = (ASSIGN,[EL k args],MAP (STRCAT (inline_prefix ist.is_inline_count)) j.inst_outputs)))
Proof
  strip_tac >> drule_all inline_ptr_one_site_fields >>
  disch_then (qspecl_then [`outs`,`ops`] (fn th => pure_once_rewrite_tac [SIMP_RULE bool_ss [LET_THM] th])) >>
  drule_all inline_ptr_clone_parts >>
  disch_then (strip_assume_tac o GEN_ALL) >>
  gvs[MEM_MAP, LEFT_AND_OVER_OR, EXISTS_OR_THM, PULL_EXISTS] >> metis_tac[]
QED

Theorem inline_ptr_splice_fields:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,i) /\
  call = EL i (EL b caller.fn_blocks).bb_instructions /\
  args = rotate_invoke_ops call.inst_operands /\
  param_layout_ok callee /\ IS_SOME (fn_retpc_param callee) /\
  fn_ptr_ok P callee /\ LENGTH (fn_entry_insts callee) < dimword (:256) /\
  LENGTH args = LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts callee)) /\
  opc <> INVOKE /\ opc <> JMP ==>
  (MEM (opc,ops,outs) (MAP inline_ptr_fields (fn_insts out)) <=>
    MEM (opc,ops,outs) (MAP inline_ptr_fields (fn_insts caller)) \/
    (?j rj. MEM j (fn_insts callee) /\ ~is_param_opcode j.inst_opcode /\
      MEM rj (FST (rewrite_inline_inst args call.inst_outputs
        (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
        (clone_instruction (inline_prefix ist.is_inline_count) (fn_labels callee) j) 0)) /\
      (opc,ops,outs) = inline_ptr_fields rj) \/
    (?j k. MEM j (fn_insts callee) /\ param_inst_at k j /\ k < LENGTH args /\
      (opc,ops,outs) = (ASSIGN,[EL k args],MAP (STRCAT (inline_prefix ist.is_inline_count)) j.inst_outputs)))
Proof
  strip_tac >>
  drule_then assume_tac inline_ptr_no_fmp_param >>
  drule_all inline_ptr_splice_fields_from_clauses >> simp[]
QED

Theorem inline_ptr_retpc_binding[local]:
  param_layout_ok fn /\ IS_SOME (fn_retpc_param fn) /\ (!j. MEM j (fn_insts fn) ==> j.inst_opcode <> FMP_PARAM) /\
  LENGTH (fn_entry_insts fn) < dimword (:256) /\
  n = LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts fn)) /\
  MEM i (fn_insts fn) /\ param_inst_at k i /\ k < dimword (:256) ==>
  (i.inst_opcode = PARAM /\ k + 1 < n) \/
  (i.inst_opcode = RETPC_PARAM /\ k + 1 = n)
Proof
  strip_tac >>
  Cases_on `fn.fn_blocks` >> fs[param_layout_ok_def] >>
  rename1 `fn.fn_blocks = entry::rest` >>
  `fn_entry_insts fn = entry.bb_instructions` by fs[fn_entry_insts_def, entry_block_def] >>
  `MEM i entry.bb_instructions` by
    (fs[fn_insts_def, MEM_fn_insts_blocks_iff, EVERY_MEM, no_param_insts_def,
        param_inst_at_def] >> metis_tac[]) >>
  qabbrev_tac `ps = FILTER (\i. is_param_opcode i.inst_opcode) entry.bb_instructions` >>
  `MEM i ps` by fs[Abbr`ps`, MEM_FILTER, param_inst_at_def] >>
  `n = LENGTH ps` by metis_tac[] >>
  `LENGTH ps < dimword (:256)` by
    (irule LESS_EQ_LESS_TRANS >> qexists_tac `LENGTH entry.bb_instructions` >>
     fs[Abbr`ps`, rich_listTheory.LENGTH_FILTER_LEQ]) >>
  `canonical_entry_params_from 0 ps` by metis_tac[] >>
  `param_insts_from 0 ps` by metis_tac[inline_ptr_filtered_params] >>
  `EVERY (\i. is_param_opcode i.inst_opcode) ps` by simp[Abbr`ps`, EVERY_MEM, MEM_FILTER] >>
  drule_then (qx_choosel_then [`users`,`fmp`,`retpc`,`body0`]
    (MAP_EVERY assume_tac o CONJUNCTS)) canonical_entry_params_from_sound >>
  `body0 = []` by
    (qpat_x_assum `EVERY (\i. is_param_opcode i.inst_opcode) ps` mp_tac >>
     qpat_x_assum `ps = users ++ fmp ++ retpc ++ body0` (fn th => REWRITE_TAC[th]) >>
     simp[EVERY_APPEND] >> Cases_on `body0` >> fs[no_param_insts_def]) >>
  `!j. MEM j ps ==> j.inst_opcode <> FMP_PARAM` by
    (rpt strip_tac >>
     `MEM j (fn_insts fn)` by
       (fs[Abbr`ps`, MEM_FILTER, fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[MEM]) >>
     metis_tac[]) >>
  `fmp = []` by
    (qpat_x_assum `fmp = [] \/ _` strip_assume_tac >> fs[] >>
     qpat_x_assum `!j. MEM j ps ==> _` (qspec_then `inst` mp_tac) >> simp[]) >>
  `?pc. retpc = [pc] /\ pc.inst_opcode = RETPC_PARAM` by
    (qpat_x_assum `retpc = [] \/ _` strip_assume_tac >> simp[] >>
     fs[fn_retpc_param_def] >>
     `!xs. FIND (\j. j.inst_opcode = RETPC_PARAM)
         (FILTER (\j. is_param_opcode j.inst_opcode) xs) =
         FIND (\j. j.inst_opcode = RETPC_PARAM) xs` by
       (Induct >> simp[FIND_thm] >> rw[FIND_thm, is_param_opcode_def] >> gvs[is_param_opcode_def]) >>
     `FIND (\j. j.inst_opcode = RETPC_PARAM) ps = NONE` by
       (fs[] >> metis_tac[every_user_param_queries]) >>
     `FIND (\j. j.inst_opcode = RETPC_PARAM) entry.bb_instructions = NONE` by
       (fs[Abbr`ps`] >> metis_tac[]) >> gvs[]) >>
  `ps = users ++ [pc]` by fs[] >>
  `MEM i users \/ i = pc` by metis_tac[MEM_APPEND, MEM] >>
  pop_assum strip_assume_tac
  >- (qpat_x_assum `MEM i users` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
      rename1 `i = EL j users` >>
      `i.inst_opcode = PARAM` by fs[EVERY_MEM, EL_MEM] >>
      `param_inst_at j i` by
        (mp_tac (Q.SPECL [`users`,`0`,`j`] param_insts_from_el) >>
         fs[param_insts_from_append]) >>
      `j < dimword (:256)` by fs[] >>
      `j = k` by gvs[param_inst_at_def, arithmeticTheory.LESS_MOD] >>
      fs[] >> decide_tac) >>
  gvs[param_insts_from_append, param_insts_from_def, param_inst_at_def,
      arithmeticTheory.LESS_MOD] >> decide_tac
QED

Triviality inline_ptr_retpc_binding_args:
  param_layout_ok fn /\ IS_SOME (fn_retpc_param fn) /\ (!j. MEM j (fn_insts fn) ==> j.inst_opcode <> FMP_PARAM) /\
  LENGTH (fn_entry_insts fn) < dimword (:256) /\
  len + 1 = LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts fn)) /\
  MEM i (fn_insts fn) /\ param_inst_at k i /\ k < len + 1 ==>
  k < dimword (:256) /\
  ((i.inst_opcode = PARAM /\ k < len) \/
   (i.inst_opcode = RETPC_PARAM /\ k = len))
Proof
  strip_tac >>
  `len + 1 < dimword (:256)` by
    (irule LESS_EQ_LESS_TRANS >> qexists_tac `LENGTH (fn_entry_insts fn)` >>
     simp[rich_listTheory.LENGTH_FILTER_LEQ]) >>
  `k < dimword (:256)` by decide_tac >>
  drule_all inline_ptr_retpc_binding >> simp[]
QED

Definition inline_ptr_field_edge_def:
  inline_ptr_field_edge (opc,ops,outs) u v <=>
    is_pointer_preserving_op opc /\ MEM (Var u) ops /\ MEM v outs
End

Theorem inline_ptr_field_edge_inst[local]:
  inline_ptr_field_edge (inline_ptr_fields i) u v <=>
    is_pointer_preserving_op i.inst_opcode /\ MEM (Var u) i.inst_operands /\
    MEM v i.inst_outputs
Proof
  simp[inline_ptr_fields_def, inline_ptr_field_edge_def] >> IF_CASES_TAC >>
  simp[MEM_FILTER]
QED

Theorem inline_ptr_field_edge_clone[local]:
  inline_ptr_field_edge (inline_ptr_fields (clone_instruction p labs i)) u v <=>
  ?x y. u = STRCAT p x /\ v = STRCAT p y /\
        inline_ptr_field_edge (inline_ptr_fields i) x y
Proof
  simp[inline_ptr_field_edge_inst, clone_instruction_def, functionInlinerSiteShapeTheory.inline_da_clone_operand_var,
       MEM_MAP, PULL_EXISTS] >> metis_tac[]
QED

Theorem inline_ptr_field_edge_ret[local]:
  ~is_param_opcode i.inst_opcode /\ (i.inst_opcode = RET \/ i.inst_opcode = RETFMP) /\
  MEM rj (FST (rewrite_inline_inst args outs ret (clone_instruction p labs i) 0)) /\
  inline_ptr_field_edge (inline_ptr_fields rj) u v ==>
  ?x. u = STRCAT p x /\ MEM (Var x) i.inst_operands
Proof
  strip_tac >>
  `~is_param_opcode (clone_instruction p labs i).inst_opcode` by simp[clone_instruction_def, is_param_opcode_def] >>
  qpat_x_assum `MEM rj (FST (rewrite_inline_inst _ _ _ _ _))` mp_tac >>
  asm_simp_tac bool_ss [inline_ptr_nonparam_rewrite] >>
  simp[clone_instruction_def] >> strip_tac >>
  gvs[inline_ptr_field_edge_inst, pointerConfinedDefsTheory.is_pointer_preserving_op_def] >>
  qabbrev_tac `vs = FILTER (\op. ~is_label_op op)
    (TAKE (LENGTH i.inst_operands - 1) (MAP (clone_operand p labs) i.inst_operands))` >>
  `MEM (Var u) vs` by
    (qpat_assum `Var u = _` (pure_once_rewrite_tac o single) >> simp[EL_MEM]) >>
  `MEM (Var u) (MAP (clone_operand p labs) i.inst_operands)` by
    (fs[Abbr `vs`, MEM_FILTER] >> metis_tac[rich_listTheory.MEM_TAKE]) >>
  fs[functionInlinerSiteShapeTheory.inline_da_clone_operand_var]
QED

Theorem inline_ptr_edge_field_exists[local]:
  inline_ptr_edge fn u v <=>
  ?f. MEM f (MAP inline_ptr_fields (fn_insts fn)) /\ inline_ptr_field_edge f u v
Proof
  simp[inline_ptr_edge_def, MEM_MAP, PULL_EXISTS, inline_ptr_field_edge_inst] >> metis_tac[]
QED

(* Closed ordinary instructions contribute exactly old or prefixed edges.
   The two remaining transitions cross the namespaces in opposite directions. *)

Definition inline_ptr_binding_edge_def:
  inline_ptr_binding_edge callee args u x <=>
  ?j k. MEM j (fn_insts callee) /\ param_inst_at k j /\ k < LENGTH args /\
        EL k args = Var u /\ MEM x j.inst_outputs
End

Theorem inline_ptr_splice_edge_from_clauses[local]:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,i) /\
  call = EL i (EL b caller.fn_blocks).bb_instructions /\
  args = rotate_invoke_ops call.inst_operands /\
  param_layout_ok callee /\ IS_SOME (fn_retpc_param callee) /\
  (!j. MEM j (fn_insts callee) ==> j.inst_opcode <> FMP_PARAM) /\
  LENGTH (fn_entry_insts callee) < dimword (:256) /\
  LENGTH args = LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts callee)) ==>
  (!u v. inline_ptr_edge out u v ==>
      inline_ptr_edge caller u v \/
      (?x y. u = STRCAT (inline_prefix ist.is_inline_count) x /\
             v = STRCAT (inline_prefix ist.is_inline_count) y /\ inline_ptr_edge callee x y) \/
      (?x. v = STRCAT (inline_prefix ist.is_inline_count) x /\ inline_ptr_binding_edge callee args u x) \/
      (?x j. u = STRCAT (inline_prefix ist.is_inline_count) x /\ MEM j (fn_insts callee) /\
        (j.inst_opcode = RET \/ j.inst_opcode = RETFMP) /\ MEM (Var x) j.inst_operands)) /\
    (!u v. inline_ptr_edge caller u v ==> inline_ptr_edge out u v) /\
    (!x y. inline_ptr_edge callee x y ==>
      inline_ptr_edge out (STRCAT (inline_prefix ist.is_inline_count) x) (STRCAT (inline_prefix ist.is_inline_count) y)) /\
    (!u x. inline_ptr_binding_edge callee args u x ==>
      inline_ptr_edge out u (STRCAT (inline_prefix ist.is_inline_count) x))
Proof
  strip_tac >> pure_rewrite_tac[LET_THM] >> BETA_TAC >>
  `!op. is_pointer_preserving_op op ==> ~is_param_opcode op /\ op <> INVOKE /\
    op <> JMP /\ op <> RET /\ op <> RETFMP` by
     (Cases_on `op` >> simp[pointerConfinedDefsTheory.is_pointer_preserving_op_def,
                            is_param_opcode_def]) >>
  `!opc ops outs. opc <> INVOKE /\ opc <> JMP ==>
     (MEM (opc,ops,outs) (MAP inline_ptr_fields (fn_insts out)) <=>
      MEM (opc,ops,outs) (MAP inline_ptr_fields (fn_insts caller)) \/
      (?j rj. MEM j (fn_insts callee) /\ ~is_param_opcode j.inst_opcode /\
       MEM rj (FST (rewrite_inline_inst args call.inst_outputs
          (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
          (clone_instruction (inline_prefix ist.is_inline_count) (fn_labels callee) j) 0)) /\
       (opc,ops,outs) = inline_ptr_fields rj) \/
      (?j k. MEM j (fn_insts callee) /\ param_inst_at k j /\ k < LENGTH args /\
        (opc,ops,outs) = (ASSIGN,[EL k args],MAP (STRCAT (inline_prefix ist.is_inline_count)) j.inst_outputs)))` by
    (rpt strip_tac >> drule_all inline_ptr_splice_fields_from_clauses >> simp[]) >>
  qabbrev_tac `p = inline_prefix ist.is_inline_count` >>
  qabbrev_tac `ret = return_block_label p ist.is_label_counter` >>
  qpat_x_assum `args = _` kall_tac >> qpat_x_assum `call = _` kall_tac >>
  rpt conj_tac
  >- (rpt strip_tac >>
      qpat_x_assum `inline_ptr_edge out _ _`
        (strip_assume_tac o REWRITE_RULE [inline_ptr_edge_fields]) >>
      `op <> INVOKE /\ op <> JMP` by metis_tac[] >>
      qpat_x_assum `!opc ops outs. _`
        (qspecl_then [`op`,`args'`,`outs`] mp_tac) >>
      simp[] >> strip_tac
      >- metis_tac[inline_ptr_edge_fields]
      >- (`inline_ptr_field_edge (inline_ptr_fields rj) u v` by
           (qpat_assum `(op,args',outs) = _` (pure_once_rewrite_tac o single o SYM) >>
            simp[inline_ptr_field_edge_def]) >>
          Cases_on `j.inst_opcode = RET \/ j.inst_opcode = RETFMP`
          >- metis_tac[inline_ptr_field_edge_ret] >>
          `rj = clone_instruction p (fn_labels callee) j` by
            (qpat_x_assum `MEM rj (FST (rewrite_inline_inst _ _ _ _ _))` mp_tac >>
             simp[rewrite_inline_inst_def, clone_instruction_def]) >>
          gvs[inline_ptr_field_edge_clone] >>
          metis_tac[inline_ptr_field_edge_inst, inline_ptr_edge_def]) >>
      gvs[MEM_MAP, inline_ptr_binding_edge_def] >> metis_tac[])
  >- (rpt strip_tac >> fs[inline_ptr_edge_fields] >>
      qexistsl_tac [`op`,`args'`,`outs`] >> simp[] >> metis_tac[])
  >- (rpt strip_tac >>
      qpat_x_assum `inline_ptr_edge callee _ _`
        (strip_assume_tac o REWRITE_RULE [inline_ptr_edge_def]) >>
      rename1 `MEM j (fn_insts callee)` >>
      simp[inline_ptr_edge_field_exists] >>
      qexists_tac `inline_ptr_fields (clone_instruction p (fn_labels callee) j)` >>
      conj_tac
      >- (`~is_param_opcode j.inst_opcode /\ j.inst_opcode <> INVOKE /\
           j.inst_opcode <> JMP /\ j.inst_opcode <> RET /\ j.inst_opcode <> RETFMP` by
           metis_tac[] >>
          simp[inline_ptr_fields_def, clone_instruction_def] >>
          disj2_tac >> disj1_tac >>
          qexistsl_tac [`j`,`clone_instruction p (fn_labels callee) j`] >>
          simp[rewrite_inline_inst_def, inline_ptr_fields_def, clone_instruction_def]) >>
      simp[inline_ptr_field_edge_clone, inline_ptr_field_edge_inst]) >>
  rw[inline_ptr_binding_edge_def, inline_ptr_edge_field_exists] >>
  qexists_tac `(ASSIGN,[Var u],MAP (STRCAT p) j.inst_outputs)` >>
  simp[inline_ptr_field_edge_def, pointerConfinedDefsTheory.is_pointer_preserving_op_def, MEM_MAP] >>
  metis_tac[]
QED

Theorem inline_ptr_splice_edge:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,i) /\
  call = EL i (EL b caller.fn_blocks).bb_instructions /\
  args = rotate_invoke_ops call.inst_operands /\
  param_layout_ok callee /\ IS_SOME (fn_retpc_param callee) /\
  fn_ptr_ok P callee /\ LENGTH (fn_entry_insts callee) < dimword (:256) /\
  LENGTH args = LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts callee)) ==>
  (!u v. inline_ptr_edge out u v ==>
      inline_ptr_edge caller u v \/
      (?x y. u = STRCAT (inline_prefix ist.is_inline_count) x /\
             v = STRCAT (inline_prefix ist.is_inline_count) y /\ inline_ptr_edge callee x y) \/
      (?x. v = STRCAT (inline_prefix ist.is_inline_count) x /\ inline_ptr_binding_edge callee args u x) \/
      (?x j. u = STRCAT (inline_prefix ist.is_inline_count) x /\ MEM j (fn_insts callee) /\
        (j.inst_opcode = RET \/ j.inst_opcode = RETFMP) /\ MEM (Var x) j.inst_operands)) /\
    (!u v. inline_ptr_edge caller u v ==> inline_ptr_edge out u v) /\
    (!x y. inline_ptr_edge callee x y ==>
      inline_ptr_edge out (STRCAT (inline_prefix ist.is_inline_count) x) (STRCAT (inline_prefix ist.is_inline_count) y)) /\
    (!u x. inline_ptr_binding_edge callee args u x ==>
      inline_ptr_edge out u (STRCAT (inline_prefix ist.is_inline_count) x))
Proof
  strip_tac >>
  drule_then assume_tac inline_ptr_no_fmp_param >>
  drule_all inline_ptr_splice_edge_from_clauses >> simp[]
QED

Definition inline_ptr_root_at_def:
  inline_ptr_root_at opc k fn v <=>
  ?i. MEM i (fn_insts fn) /\ i.inst_opcode = opc /\ inst_output i = SOME v /\
      (opc = PARAM ==> i.inst_operands = [Lit k])
End

Theorem inline_ptr_root_at_fields[local]:
  inline_ptr_root_at opc k fn v <=>
  ?ops. MEM (opc,ops,[v]) (MAP inline_ptr_fields (fn_insts fn)) /\
        (opc = PARAM ==> ops = [Lit k])
Proof
  simp[inline_ptr_root_at_def, inline_ptr_root_fields]
QED

Theorem inline_ptr_splice_root_at_from_clauses[local]:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,i) /\
  call = EL i (EL b caller.fn_blocks).bb_instructions /\
  args = rotate_invoke_ops call.inst_operands /\
  param_layout_ok callee /\ IS_SOME (fn_retpc_param callee) /\
  (!j. MEM j (fn_insts callee) ==> j.inst_opcode <> FMP_PARAM) /\
  LENGTH (fn_entry_insts callee) < dimword (:256) /\
  LENGTH args = LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts callee)) ==>
  !opc k v. (opc = ALLOCA \/ opc = DALLOCA \/ opc = PARAM) ==>
    (inline_ptr_root_at opc k out v <=> inline_ptr_root_at opc k caller v \/
     opc <> PARAM /\
     ?x. v = STRCAT (inline_prefix ist.is_inline_count) x /\
         inline_ptr_root_at opc k callee x)
Proof
  strip_tac >> qx_genl_tac [`opc`,`k`,`v`] >>
  `opc = ALLOCA \/ opc = DALLOCA \/ opc = PARAM ==>
   opc <> INVOKE /\ opc <> JMP /\ opc <> ASSIGN /\
   opc <> RET /\ opc <> RETFMP /\ (is_param_opcode opc <=> opc = PARAM)` by
    (strip_tac >> simp[is_param_opcode_def]) >>
  disch_tac >> `opc <> INVOKE /\ opc <> JMP` by metis_tac[] >>
  drule_all inline_ptr_splice_fields_from_clauses >>
  simp[LET_THM, inline_ptr_root_at_fields] >> strip_tac >>
  qabbrev_tac `p = inline_prefix ist.is_inline_count` >>
  qpat_x_assum `args = _` kall_tac >> qpat_x_assum `call = _` kall_tac >>
  `opc <> ASSIGN /\ opc <> RET /\ opc <> RETFMP /\
   (is_param_opcode opc <=> opc = PARAM)` by metis_tac[] >>
  qpat_x_assum `(opc = ALLOCA \/ _) ==> _` kall_tac >>
  eq_tac
  >- (disch_then (qx_choose_then `qs` strip_assume_tac) >>
      qpat_x_assum `!outs ops. _` (qspecl_then [`[v]`,`qs`] mp_tac) >>
      simp[] >> disch_then strip_assume_tac
      >- (disj1_tac >> qexists_tac `qs` >> simp[]) >>
      `rj.inst_opcode = opc /\ rj.inst_outputs = [v]` by fs[inline_ptr_fields_def] >>
      `rj = clone_instruction p (fn_labels callee) j` by
        metis_tac[functionInlinerOriginTheory.rewrite_inline_inst_survivor] >>
      fs[clone_instruction_def, MAP_EQ_CONS, SF ETA_ss] >>
      gvs[] >> disj2_tac >> simp[MEM_MAP, PULL_EXISTS] >>
      metis_tac[inline_ptr_fields_def]) >>
  disch_then strip_assume_tac
  >- (qexists_tac `ops` >> simp[]) >>
  qpat_x_assum `MEM (opc,ops,[x]) _` (strip_assume_tac o REWRITE_RULE [MEM_MAP]) >>
  rename1 `(opc,ops,[x]) = inline_ptr_fields j` >>
  `j.inst_opcode = opc /\ j.inst_outputs = [x]` by fs[inline_ptr_fields_def] >>
  qexists_tac `MAP (clone_operand p (fn_labels callee)) j.inst_operands` >>
  simp[] >> disj2_tac >> qexistsl_tac [`j`,`clone_instruction p (fn_labels callee) j`] >>
  simp[rewrite_inline_inst_def, inline_ptr_fields_def, clone_instruction_def] >>
  qpat_x_assum `opc = ALLOCA \/ _` strip_assume_tac >> gvs[is_param_opcode_def]
QED

Theorem inline_ptr_splice_roots_from_clauses[local]:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,i) /\
  call = EL i (EL b caller.fn_blocks).bb_instructions /\
  args = rotate_invoke_ops call.inst_operands /\
  param_layout_ok callee /\ IS_SOME (fn_retpc_param callee) /\
  (!j. MEM j (fn_insts callee) ==> j.inst_opcode <> FMP_PARAM) /\
  LENGTH (fn_entry_insts callee) < dimword (:256) /\
  LENGTH args = LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts callee)) ==>
  alloca_roots out = alloca_roots caller UNION
    IMAGE (STRCAT (inline_prefix ist.is_inline_count)) (alloca_roots callee) /\
  inline_dalloca_roots out = inline_dalloca_roots caller UNION
    IMAGE (STRCAT (inline_prefix ist.is_inline_count)) (inline_dalloca_roots callee) /\
  inline_param_roots P out = inline_param_roots P caller
Proof
  strip_tac >> mp_tac inline_ptr_splice_root_at_from_clauses >> (impl_tac >- simp[]) >> strip_tac >>
  `out.fn_name = caller.fn_name` by metis_tac[functionInlinerOriginTheory.inline_one_site_name] >>
  `!fn v. v IN alloca_roots fn <=> inline_ptr_root_at ALLOCA 0w fn v` by
    simp[pointerConfinedDefsTheory.alloca_roots_def, inline_ptr_root_at_def] >>
  `!fn v. v IN inline_dalloca_roots fn <=> inline_ptr_root_at DALLOCA 0w fn v` by
    simp[inline_dalloca_roots_def, inline_ptr_root_at_def] >>
  `!fn v. v IN inline_param_roots P fn <=>
     ?k. w2n k IN P fn.fn_name /\ inline_ptr_root_at PARAM k fn v` by
    (simp[inline_param_roots_def, inline_ptr_root_at_def] >> metis_tac[]) >>
  simp[LET_THM, EXTENSION] >> metis_tac[]
QED

Theorem inline_ptr_splice_roots:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,i) /\
  call = EL i (EL b caller.fn_blocks).bb_instructions /\
  args = rotate_invoke_ops call.inst_operands /\
  param_layout_ok callee /\ IS_SOME (fn_retpc_param callee) /\
  fn_ptr_ok P callee /\ LENGTH (fn_entry_insts callee) < dimword (:256) /\
  LENGTH args = LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts callee)) ==>
  alloca_roots out = alloca_roots caller UNION
    IMAGE (STRCAT (inline_prefix ist.is_inline_count)) (alloca_roots callee) /\
  inline_dalloca_roots out = inline_dalloca_roots caller UNION
    IMAGE (STRCAT (inline_prefix ist.is_inline_count)) (inline_dalloca_roots callee) /\
  inline_param_roots P out = inline_param_roots P caller
Proof
  strip_tac >>
  drule_then assume_tac inline_ptr_no_fmp_param >>
  drule_all inline_ptr_splice_roots_from_clauses >> simp[]
QED

(* Two namespaces, with a one-way bridge from caller values to callee seeds. *)

Theorem inline_ptr_closure_glue[local]:
  FINITE A /\ FINITE B /\ A SUBSET old UNION IMAGE r B /\
  (!u v. inline_ptr_edge caller u v ==> inline_ptr_edge out u v) /\
  (!x y. inline_ptr_edge callee x y ==> inline_ptr_edge out (r x) (r y)) /\
  (!x. x IN B ==> r x IN A \/
     ?u. u IN pointer_derived_vars caller (A INTER old) /\ inline_ptr_edge out u (r x)) /\
  (!u v. inline_ptr_edge out u v ==>
     (u IN pointer_derived_vars caller (A INTER old) /\
      (inline_ptr_edge caller u v \/ ?x. v = r x /\ x IN B)) \/
     (?x y. u = r x /\ v = r y /\ inline_ptr_edge callee x y) \/
     (u NOTIN pointer_derived_vars caller (A INTER old) /\
      !x. r x = u ==> x NOTIN pointer_derived_vars callee B)) /\
  (!x. r x NOTIN pointer_derived_vars caller (A INTER old)) /\
  (!x y. r x = r y ==> x = y) ==>
  pointer_derived_vars out A = pointer_derived_vars caller (A INTER old) UNION
                               IMAGE r (pointer_derived_vars callee B)
Proof
  strip_tac >> qabbrev_tac `U = pointer_derived_vars out A` >>
  qabbrev_tac `V = pointer_derived_vars caller (A INTER old)` >>
  qabbrev_tac `Y = pointer_derived_vars callee B` >>
  `FINITE (A INTER old)` by simp[FINITE_INTER] >>
  `V SUBSET U` by
    (simp[Abbr `V`] >> irule inline_ptr_edges_close >>
     simp[SUBSET_DEF] >> metis_tac[inline_ptr_edge_forward, roots_in_pointer_derived_vars,
                                 markerTheory.Abbrev_def]) >>
  `IMAGE r Y SUBSET U` by
    (`Y SUBSET {x | r x IN U}` suffices_by (simp[SUBSET_DEF] >> metis_tac[]) >>
     simp[Abbr `Y`] >> irule inline_ptr_edges_close >> simp[SUBSET_DEF] >>
     metis_tac[inline_ptr_edge_forward, roots_in_pointer_derived_vars, SUBSET_DEF,
               markerTheory.Abbrev_def]) >>
  simp[SET_EQ_SUBSET, UNION_SUBSET] >> qunabbrev_tac `U` >>
  irule inline_ptr_edges_close >> simp[SUBSET_DEF] >>
  reverse conj_tac
  >- (rpt strip_tac >>
      `x IN old \/ x IN IMAGE r B` by
        (qpat_x_assum `A SUBSET _` mp_tac >> simp[SUBSET_DEF] >> metis_tac[]) >>
      pop_assum strip_assume_tac
      >- (disj1_tac >> simp[Abbr `V`] >> irule roots_in_pointer_derived_vars >> simp[]) >>
      disj2_tac >> fs[] >> qexists_tac `x'` >>
      simp[Abbr `Y`] >> irule roots_in_pointer_derived_vars >> simp[]) >>
  rpt strip_tac >>
  qpat_x_assum `!u v. inline_ptr_edge out _ _ ==> _`
    (drule_then strip_assume_tac) >> gvs[]
  >- (disj1_tac >> fs[Abbr `V`] >> irule inline_ptr_edge_forward >>
      simp[FINITE_INTER] >> qexists_tac `u` >> simp[])
  >- (qexists_tac `x` >> simp[Abbr `Y`] >> irule roots_in_pointer_derived_vars >> simp[]) >>
  `x' = x` by metis_tac[] >> qexists_tac `y` >> gvs[Abbr `Y`] >>
  irule inline_ptr_edge_forward >> metis_tac[]
QED

Definition inline_ptr_param_origin_def:
  inline_ptr_param_origin P fn s k <=>
    ?i idx. MEM i (fn_insts fn) /\ i.inst_opcode = PARAM /\
      i.inst_operands = [Lit idx] /\ w2n idx IN P fn.fn_name /\
      inst_output i = SOME s /\ k = w2n idx
End

Theorem inline_ptr_param_origin_roots:
  inline_param_roots P fn = {s | ?k. inline_ptr_param_origin P fn s k}
Proof
  simp[EXTENSION, inline_param_roots_def, inline_ptr_param_origin_def] >> metis_tac[]
QED

Theorem inline_ptr_out_root_union_from_clauses[local]:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,i) /\
  call = EL i (EL b caller.fn_blocks).bb_instructions /\
  args = rotate_invoke_ops call.inst_operands /\
  param_layout_ok callee /\ IS_SOME (fn_retpc_param callee) /\
  (!j. MEM j (fn_insts callee) ==> j.inst_opcode <> FMP_PARAM) /\
  LENGTH (fn_entry_insts callee) < dimword (:256) /\
  LENGTH args = LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts callee)) ==>
  ptr_roots P out = ptr_roots P caller UNION
     IMAGE (STRCAT (inline_prefix ist.is_inline_count))
       (alloca_roots callee UNION inline_dalloca_roots callee)
Proof
  strip_tac >> drule_all inline_ptr_splice_roots_from_clauses >>
  simp[LET_THM, inline_ptr_roots_split, IMAGE_UNION, AC UNION_ASSOC UNION_COMM]
QED

Theorem inline_ptr_out_root_union:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,i) /\
  call = EL i (EL b caller.fn_blocks).bb_instructions /\
  args = rotate_invoke_ops call.inst_operands /\
  param_layout_ok callee /\ IS_SOME (fn_retpc_param callee) /\
  fn_ptr_ok P callee /\ LENGTH (fn_entry_insts callee) < dimword (:256) /\
  LENGTH args = LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts callee)) ==>
  ptr_roots P out = ptr_roots P caller UNION
     IMAGE (STRCAT (inline_prefix ist.is_inline_count))
       (alloca_roots callee UNION inline_dalloca_roots callee)
Proof
  strip_tac >>
  drule_then assume_tac inline_ptr_no_fmp_param >>
  drule_all inline_ptr_out_root_union_from_clauses >> simp[]
QED

Theorem inline_ptr_roots_are_outputs[local]:
  v IN ptr_roots P fn ==> ?i. MEM i (fn_insts fn) /\ MEM v i.inst_outputs
Proof
  strip_tac >>
  drule (REWRITE_RULE [SUBSET_DEF] concretizeAnalysisRootsTheory.ptr_roots_output_bound) >>
  simp[MEM_FLAT, MEM_MAP, PULL_EXISTS] >> metis_tac[]
QED

Theorem inline_ptr_closure_on_outputs[local]:
  FINITE A /\ A SUBSET ptr_roots P fn ==>
  pointer_derived_vars fn A SUBSET {v | ?i. MEM i (fn_insts fn) /\ MEM v i.inst_outputs}
Proof
  strip_tac >> irule inline_ptr_edges_close >> simp[SUBSET_DEF] >>
  conj_tac >- (simp[inline_ptr_edge_def, PULL_EXISTS] >> metis_tac[]) >>
  fs[SUBSET_DEF] >> metis_tac[inline_ptr_roots_are_outputs]
QED

Theorem inline_ptr_call_insts[local]:
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,i) /\
  call = EL i (EL b caller.fn_blocks).bb_instructions ==>
  MEM call (fn_insts caller) /\ call.inst_opcode = INVOKE
Proof
  strip_tac >> drule functionInlinerWfTheory.find_invoke_site_indices >>
  simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[EL_MEM]
QED

Theorem inline_ptr_return_nonpointer[local]:
  fn_ptr_ok P fn /\ MEM j (fn_insts fn) /\
  (j.inst_opcode = RET \/ j.inst_opcode = RETFMP) /\ MEM (Var x) j.inst_operands ==>
  x NOTIN fn_pv P fn
Proof
  strip_tac >>
  `j.inst_opcode <> RETFMP /\ ptr_use_ok P (fn_pv P fn) j` by
    (`j.inst_opcode <> SETFMP` by gvs[] >>
     drule_all fn_ptr_ok_non_setfmp >> simp[]) >>
  gvs[] >>
  qpat_x_assum `ptr_use_ok _ _ _` mp_tac >>
  simp[ptr_use_ok_def, pointerConfinedDefsTheory.is_pointer_preserving_op_def,
       memLocDefsTheory.mem_write_ops_def, memLocDefsTheory.mem_read_ops_def] >>
  metis_tac[]
QED

Theorem inline_ptr_binding_origin[local]:
  param_layout_ok fn /\ IS_SOME (fn_retpc_param fn) /\
  (!j. MEM j (fn_insts fn) ==> j.inst_opcode <> FMP_PARAM) /\
  LENGTH (fn_entry_insts fn) < dimword (:256) /\
  LENGTH args + 1 = LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts fn)) /\
  (!k. k < LENGTH args /\ EL k args = Var u ==> k IN P fn.fn_name) ==>
  (inline_ptr_binding_edge fn (args ++ [Lit 0w]) u s <=>
   ?k. inline_ptr_param_origin P fn s k /\ k < LENGTH args /\ EL k args = Var u)
Proof
  strip_tac >> eq_tac
  >- (simp[inline_ptr_binding_edge_def] >> strip_tac >>
      `k < LENGTH args /\ EL k args = Var u` by
        (fs[EL_APPEND_EQN] >> Cases_on `k < LENGTH args` >> gvs[] >>
         `k = LENGTH args` by decide_tac >> gvs[]) >>
      `k < LENGTH args + 1` by decide_tac >>
      drule_all inline_ptr_retpc_binding_args >> strip_tac
      >- (qexists_tac `k` >> simp[inline_ptr_param_origin_def] >>
          qexistsl_tac [`j`,`n2w k`] >>
          gvs[param_inst_at_def, arithmeticTheory.LESS_MOD,
              inst_output_def, LENGTH_EQ_NUM_compute]) >>
      fs[]) >>
  simp[inline_ptr_param_origin_def, inline_ptr_binding_edge_def] >> strip_tac >>
  qexistsl_tac [`i`,`w2n idx`] >>
  gvs[param_inst_at_def, is_param_opcode_def, inst_output_def, AllCaseEqs(), EL_APPEND_EQN]
QED

Theorem inline_ptr_param_origin_bound_from_clauses[local]:
  param_layout_ok fn /\ IS_SOME (fn_retpc_param fn) /\ (!j. MEM j (fn_insts fn) ==> j.inst_opcode <> FMP_PARAM) /\
  LENGTH (fn_entry_insts fn) < dimword (:256) /\
  len + 1 = LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts fn)) /\
  inline_ptr_param_origin P fn s k ==> k < len
Proof
  simp[inline_ptr_param_origin_def] >> strip_tac >>
  `param_inst_at k i` by
    gvs[param_inst_at_def, is_param_opcode_def, inst_output_def, AllCaseEqs()] >>
  `k < dimword (:256)` by gvs[w2n_lt] >>
  mp_tac (Q.INST [`n` |-> `len + 1`] inline_ptr_retpc_binding) >>
  simp[]
QED

Theorem inline_ptr_param_origin_bound:
  param_layout_ok fn /\ IS_SOME (fn_retpc_param fn) /\ fn_ptr_ok P fn /\
  LENGTH (fn_entry_insts fn) < dimword (:256) /\
  len + 1 = LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts fn)) /\
  inline_ptr_param_origin P fn s k ==> k < len
Proof
  strip_tac >> drule_then assume_tac inline_ptr_no_fmp_param >>
  drule_all inline_ptr_param_origin_bound_from_clauses >> simp[]
QED

Theorem inline_ptr_closure_not_prefixed[local]:
  FINITE A /\ A SUBSET ptr_roots P fn /\
  (!i v. MEM i (fn_insts fn) /\ MEM v i.inst_outputs ==> !s. v <> STRCAT p s) ==>
  !s. STRCAT p s NOTIN pointer_derived_vars fn A
Proof
  strip_tac >> drule_all inline_ptr_closure_on_outputs >>
  simp[SUBSET_DEF] >> metis_tac[]
QED

Theorem inline_ptr_binding_operand[local]:
  inline_ptr_binding_edge fn (users ++ [Lit 0w]) u x ==> MEM (Var u) users
Proof
  simp[inline_ptr_binding_edge_def, MEM_EL] >> strip_tac >>
  Cases_on `k < LENGTH users` >> gvs[EL_APPEND_EQN]
  >- metis_tac[] >>
  `k = LENGTH users` by decide_tac >> gvs[]
QED

Definition inline_ptr_splice_seeds_def:
  inline_ptr_splice_seeds P callee r A args V =
    {s | ((s IN alloca_roots callee \/ s IN inline_dalloca_roots callee) /\ r s IN A) \/
         ?k u. inline_ptr_param_origin P callee s k /\ k < LENGTH args /\
               EL k args = Var u /\ u IN V}
End

Theorem inline_ptr_seeds_subset:
  inline_ptr_splice_seeds P callee r A args V SUBSET ptr_roots P callee
Proof
  simp[inline_ptr_splice_seeds_def, SUBSET_DEF, inline_ptr_roots_split,
       inline_ptr_param_origin_roots] >> metis_tac[]
QED

(* Roots in the caller are unchanged. Allocations become fresh roots; a
   callee pointer parameter contributes only if its actual is reached from A. *)

Theorem inline_one_site_ptr_closure_from_clauses[local]:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,i) /\
  call = EL i (EL b caller.fn_blocks).bb_instructions /\
  decode_invoke call = SOME (callee.fn_name,users) /\
  param_layout_ok callee /\ IS_SOME (fn_retpc_param callee) /\
  (!j. MEM j (fn_insts callee) ==> j.inst_opcode <> FMP_PARAM) /\
  (!u k. u IN fn_pv P caller /\ k < LENGTH users /\ EL k users = Var u ==>
    k IN P callee.fn_name) /\
  (!j x. MEM j (fn_insts callee) /\
    (j.inst_opcode = RET \/ j.inst_opcode = RETFMP) /\ MEM (Var x) j.inst_operands ==>
    x NOTIN fn_pv P callee) /\
  LENGTH (fn_entry_insts callee) < dimword (:256) /\
  LENGTH users + 1 = LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts callee)) /\
  (!j v. MEM j (fn_insts caller) /\ (MEM v j.inst_outputs \/ MEM (Var v) j.inst_operands) ==>
    !s. v <> STRCAT (inline_prefix ist.is_inline_count) s) /\
  A SUBSET ptr_roots P out ==>
  pointer_derived_vars out A =
    pointer_derived_vars caller (A INTER ptr_roots P caller) UNION
    IMAGE (STRCAT (inline_prefix ist.is_inline_count))
      (pointer_derived_vars callee (inline_ptr_splice_seeds P callee
        (STRCAT (inline_prefix ist.is_inline_count)) A users
        (pointer_derived_vars caller (A INTER ptr_roots P caller))))
Proof
  strip_tac >> pure_rewrite_tac[LET_THM] >> BETA_TAC >>
  qabbrev_tac `p = inline_prefix ist.is_inline_count` >>
  qabbrev_tac `V = pointer_derived_vars caller (A INTER ptr_roots P caller)` >>
  qabbrev_tac `B = inline_ptr_splice_seeds P callee (STRCAT p) A users V` >>
  `call.inst_operands = Label callee.fn_name :: users` by
    fs[venomExecSemanticsTheory.decode_invoke_def, AllCaseEqs()] >>
  qabbrev_tac `args = users ++ [Lit 0w]` >>
  `args = rotate_invoke_ops call.inst_operands /\
   LENGTH args = LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts callee))` by
    simp[Abbr `args`, rotate_invoke_ops_def] >>
  drule_all inline_ptr_splice_edge_from_clauses >> pure_rewrite_tac[LET_THM] >> BETA_TAC >>
  qpat_assum `Abbrev (p = _)`
    (fn th => pure_once_rewrite_tac [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  strip_tac >>
  `ptr_roots P out = ptr_roots P caller UNION
     IMAGE (STRCAT p) (alloca_roots callee UNION inline_dalloca_roots callee)` by
    (drule_all inline_ptr_out_root_union_from_clauses >> simp[Abbr `p`]) >>
  qpat_x_assum `args = rotate_invoke_ops _` kall_tac >>
  qpat_x_assum `LENGTH args = _` kall_tac >>
  `FINITE A /\ FINITE (A INTER ptr_roots P caller)` by
    metis_tac[SUBSET_FINITE, FINITE_INTER, o1LowerDloadClosureTheory.FINITE_ptr_roots] >>
  `B SUBSET ptr_roots P callee` by
    simp[Abbr `B`, inline_ptr_seeds_subset] >>
  `FINITE B` by metis_tac[SUBSET_FINITE, o1LowerDloadClosureTheory.FINITE_ptr_roots] >>
  `V SUBSET fn_pv P caller /\ pointer_derived_vars callee B SUBSET fn_pv P callee` by
    (simp[Abbr `V`, fn_pv_def] >> conj_tac >> irule pointerClosureTheory.ptr_derived_mono >>
     simp[o1LowerDloadClosureTheory.FINITE_ptr_roots, INTER_SUBSET]) >>
  `!s. STRCAT p s NOTIN V` by
    (simp[Abbr `V`] >> irule inline_ptr_closure_not_prefixed >>
     simp[INTER_SUBSET] >> conj_tac >- metis_tac[] >>
     qexists_tac `P` >> simp[INTER_SUBSET]) >>
  `MEM call (fn_insts caller) /\ call.inst_opcode = INVOKE` by
    metis_tac[inline_ptr_call_insts] >>
  `!u x. u IN V ==> (inline_ptr_binding_edge callee args u x <=>
    ?k. inline_ptr_param_origin P callee x k /\ k < LENGTH users /\ EL k users = Var u)` by
    (rpt strip_tac >> simp[Abbr `args`, rotate_invoke_ops_def] >>
     irule inline_ptr_binding_origin >> simp[] >> metis_tac[SUBSET_DEF]) >>
  `!u v s. inline_ptr_edge caller u v ==> u <> STRCAT p s` by
    (simp[inline_ptr_edge_def, PULL_EXISTS] >> metis_tac[]) >>
  `!s x. ~inline_ptr_binding_edge callee args (STRCAT p s) x` by
    (simp[Abbr `args`] >> qx_genl_tac [`s`,`x`] >> disch_tac >>
     drule_then assume_tac inline_ptr_binding_operand >>
     qpat_assum `!j v. MEM j (fn_insts caller) /\ _ ==> _`
       (qspecl_then [`call`,`STRCAT p s`] mp_tac) >> simp[]) >>
  simp[Abbr `V`] >> irule inline_ptr_closure_glue >> simp[] >>
  conj_tac
  >- (rpt gen_tac >> disch_tac >>
      qpat_x_assum `!u v. inline_ptr_edge out u v ==> _` (drule_then strip_assume_tac)
      >- (Cases_on `u IN pointer_derived_vars caller (A INTER ptr_roots P caller)` >>
          simp[] >> metis_tac[])
      >- (disj2_tac >> disj1_tac >> metis_tac[])
      >- (Cases_on `u IN pointer_derived_vars caller (A INTER ptr_roots P caller)`
          >- (disj1_tac >> simp[] >> disj2_tac >> simp[Abbr `B`, inline_ptr_splice_seeds_def] >>
              qpat_assum `!u x. u IN _ ==> (inline_ptr_binding_edge _ _ _ _ <=> _)`
                (qspecl_then [`u`,`x`] mp_tac) >> simp[] >> metis_tac[]) >>
          simp[] >> metis_tac[]) >>
      `x NOTIN fn_pv P callee` by
        metis_tac[] >>
      `x NOTIN pointer_derived_vars callee B` by
        (qpat_assum `pointer_derived_vars callee B SUBSET _`
           (qspec_then `x` mp_tac o REWRITE_RULE [SUBSET_DEF]) >> simp[]) >>
      gvs[]) >>
  conj_tac
  >- (simp[Abbr `B`, inline_ptr_splice_seeds_def] >> rpt strip_tac >> simp[] >>
      metis_tac[]) >>
  qpat_x_assum `A SUBSET _` mp_tac >>
  simp[SUBSET_DEF, Abbr `B`, inline_ptr_splice_seeds_def] >> metis_tac[]
QED

Theorem inline_one_site_ptr_closure:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,i) /\
  call = EL i (EL b caller.fn_blocks).bb_instructions /\
  decode_invoke call = SOME (callee.fn_name,users) /\
  param_layout_ok callee /\ IS_SOME (fn_retpc_param callee) /\
  fn_ptr_ok P caller /\ fn_ptr_ok P callee /\
  LENGTH (fn_entry_insts callee) < dimword (:256) /\
  LENGTH users + 1 = LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts callee)) /\
  (!j v. MEM j (fn_insts caller) /\ (MEM v j.inst_outputs \/ MEM (Var v) j.inst_operands) ==>
    !s. v <> STRCAT (inline_prefix ist.is_inline_count) s) /\
  A SUBSET ptr_roots P out ==>
  pointer_derived_vars out A =
    pointer_derived_vars caller (A INTER ptr_roots P caller) UNION
    IMAGE (STRCAT (inline_prefix ist.is_inline_count))
      (pointer_derived_vars callee (inline_ptr_splice_seeds P callee
        (STRCAT (inline_prefix ist.is_inline_count)) A users
        (pointer_derived_vars caller (A INTER ptr_roots P caller))))
Proof
  strip_tac >> drule_then assume_tac inline_ptr_no_fmp_param >>
  `!u k. u IN fn_pv P caller /\ k < LENGTH users /\ EL k users = Var u ==>
    k IN P callee.fn_name` by
    (rpt strip_tac >>
     `MEM call (fn_insts caller) /\ call.inst_opcode = INVOKE` by
       metis_tac[inline_ptr_call_insts] >>
     `call.inst_opcode <> SETFMP` by simp[] >>
     drule_all fn_ptr_ok_non_setfmp >> strip_tac >>
     qpat_x_assum `ptr_use_ok _ _ call` mp_tac >>
     simp[ptr_use_ok_def] >>
     disch_then (qx_choosel_then [`nm`,`args`] strip_assume_tac) >> gvs[]) >>
  mp_tac inline_one_site_ptr_closure_from_clauses >> asm_rewrite_tac[] >>
  metis_tac[inline_ptr_return_nonpointer]
QED

Theorem inline_ptr_map_var[local]:
  (!x. (f (Var x) = Var (r x))) /\ (!x. f (Lit x) = Lit x) /\
  (!x. ?y. f (Label x) = Label y) /\ (!u w. r u = r w ==> u = w) ==>
  ((!op v. f op = Var (r v) <=> op = Var v) /\
   (!op w. f op = Lit w <=> op = Lit w) /\
   (!op. (?w. f op = Label w) <=> ?l. op = Label l))
Proof
  strip_tac >> rpt conj_tac >> rpt gen_tac >> Cases_on `op` >> fs[] >>
  TRY (qpat_x_assum `!x. ?y. f (Label x) = Label y`
     (qspec_then `s` strip_assume_tac) >> simp[] >> NO_TAC) >>
  metis_tac[]
QED

Theorem inline_ptr_map_filter[local]:
  (!op. f op = Var (r v) <=> op = Var v) ==>
  FILTER ($= (Var (r v))) (MAP f xs) = MAP f (FILTER ($= (Var v)) xs)
Proof
  strip_tac >> Induct_on `xs` >> simp[] >> gen_tac >>
  Cases_on `Var v = h` >> gvs[] >>
  Cases_on `Var (r v) = f h` >> fs[] >> metis_tac[]
QED

Theorem inline_ptr_map_use[local]:
  j.inst_opcode = i.inst_opcode /\ j.inst_operands = MAP f i.inst_operands /\
  (!v. f (Var v) = Var (r v)) /\
  (!op v. f op = Var v ==> ?u. op = Var u /\ v = r u) /\
  (!op v. f op = Var (r v) <=> op = Var v) /\
  (!v. MEM (Var v) i.inst_operands ==> (r v IN pv' <=> v IN pv)) /\
  (i.inst_opcode = INVOKE ==>
   !nm args. decode_invoke i = SOME (nm,args) ==>
             decode_invoke j = SOME (nm, MAP f args) /\
             !op. MEM op args ==> MEM op i.inst_operands) /\
  ptr_use_ok P pv i ==> ptr_use_ok P pv' j
Proof
  rewrite_tac[ptr_use_ok_def] >> strip_tac >> conj_tac
  >- (strip_tac >> gvs[] >> rpt strip_tac >> fs[EL_MAP] >>
      (metis_tac [EL_MAP, EL_MEM])) >>
  gen_tac >> disch_then (CONJUNCTS_THEN assume_tac) >>
  `?u. v = r u /\ MEM (Var u) i.inst_operands` by
     (qpat_x_assum `MEM (Var v) j.inst_operands` mp_tac >>
      simp[MEM_MAP] >> strip_tac >>
      qpat_x_assum `!op v. f op = Var v ==> _`
        (qspecl_then [`y`,`v`] mp_tac) >> simp[] >> metis_tac[]) >>
  qpat_x_assum `v = r u` SUBST_ALL_TAC >>
  qpat_x_assum `!v. MEM (Var v) i.inst_operands /\ _ ==> _`
     (qspec_then `u` mp_tac) >>
  impl_tac
  >- (qpat_x_assum `r u IN pv' /\ _`
        (CONJUNCTS_THEN2 assume_tac
          (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac assume_tac))) >>
      `u IN pv` by metis_tac[] >>
      gvs[] >> disj2_tac >> rpt gen_tac >>
      disch_tac >> CCONTR_TAC >> gvs[] >>
      rename1 `i.inst_operands = [Var x; Var y]` >>
      qpat_x_assum `!a b. f (Var x) = Var a /\ f (Var y) = Var b ==> _`
        (qspecl_then [`r x`,`r y`] mp_tac) >> simp[]) >>
  disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
  `f (Var u) = Var (r u)` by simp[] >>
  (conj_tac
  >- (`FILTER ($= (Var (r u))) (MAP f i.inst_operands) =
        MAP f (FILTER ($= (Var u)) i.inst_operands)` by
       (irule inline_ptr_map_filter >> simp[]) >> simp[]) >>
  `i.inst_opcode = j.inst_opcode` by simp[] >>
  `MAP f i.inst_operands = j.inst_operands` by simp[] >>
  qpat_x_assum `?ops. _` strip_assume_tac
  >- (drule_all_then mp_tac o1ContractMakeSsaPtrOkTheory.mssa_write_offset_map >>
      Cases_on `mem_write_ops j` >> gvs[] >> metis_tac[]) >>
  drule_all_then mp_tac o1ContractMakeSsaPtrOkTheory.mssa_read_offset_map >>
  Cases_on `mem_read_ops j` >> gvs[] >> metis_tac[])
QED

Definition inline_ptr_instruction_def:
  inline_ptr_instruction P fn i <=>
    let pv = fn_pv P fn in
    i.inst_opcode <> MEMTOP /\ i.inst_opcode <> DRET /\
    i.inst_opcode <> GETFMP /\ i.inst_opcode <> SETFMP /\
    i.inst_opcode <> RETFMP /\ i.inst_opcode <> FMP_PARAM /\
    ((i.inst_opcode = ISTORE \/ i.inst_opcode = ILOAD) ==>
      !v. MEM (Var v) i.inst_operands ==> v NOTIN pv) /\
    ((i.inst_opcode = ADD \/ i.inst_opcode = SUB) /\
     (?v. MEM (Var v) i.inst_operands /\ v IN pv) ==>
      !l. ~MEM (Label l) i.inst_operands) /\
    ptr_use_ok P pv i /\
    (!a b. (i.inst_opcode = ADD \/ i.inst_opcode = SUB) /\ i.inst_operands = [a;b] ==>
       ~(?u v. a = Var u /\ b = Var v /\ u IN pv /\ v IN pv) /\
       (i.inst_opcode = SUB ==> !v. b = Var v ==> v NOTIN pv)) /\
    (i.inst_opcode = PHI /\ (?v. MEM (Var v) i.inst_operands /\ v IN pv) ==>
       (!op. MEM op i.inst_operands ==> (?v. op = Var v) \/ (?l. op = Label l)) /\
       ((?w. MEM w i.inst_outputs /\ w IN fn_obs fn) ==>
        !v. MEM (Var v) i.inst_operands ==> v IN pv)) /\
    (!ops v. mem_write_ops i = SOME ops /\ ops.iao_ofst = Var v ==>
       ~(v IN pointer_derived_vars fn (alloca_roots fn) /\
         v IN pointer_derived_vars fn (ptr_roots P fn DIFF alloca_roots fn))) /\
    (!v. MEM v i.inst_outputs /\ v IN pv /\ v IN fn_obs fn ==>
       i.inst_opcode = ALLOCA \/
       ((i.inst_opcode = DALLOCA \/
         (i.inst_opcode = PARAM /\
          ?idx. i.inst_operands = [Lit idx] /\ w2n idx IN P fn.fn_name)) /\
          v NOTIN alloca_roots fn) \/
       (is_pointer_preserving_op i.inst_opcode /\
        ?u. MEM (Var u) i.inst_operands /\ u IN pv))
End

Theorem inline_fn_ptr_instruction:
  (fn_ptr_ok P fn /\ EVERY (\i. i.inst_opcode <> SETFMP) (fn_insts fn)) <=>
  fn.fn_forced_alloc_positions = FEMPTY /\
    !i. MEM i (fn_insts fn) ==> inline_ptr_instruction P fn i
Proof
  simp[fn_ptr_ok_def, inline_ptr_instruction_def, affine_pointer_ops_def,
       phi_ptr_ok_def, GSYM fn_pv_def, mssa_mem_fn_insts, EVERY_MEM] >>
  eq_tac >> strip_tac >> simp[]
  >- (rpt gen_tac >> strip_tac >>
      qpat_x_assum `!inst. _ ==> inst.inst_opcode = SETFMP /\ _ \/ _`
        (qspec_then `i` mp_tac) >>
      qpat_x_assum `!inst. _ ==> inst.inst_opcode <> SETFMP`
        (qspec_then `i` mp_tac) >>
      simp[] >>
      `?bb. MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions` by metis_tac[] >>
      simp[] >> rpt strip_tac >> metis_tac[]) >>
  rpt conj_tac >> rpt gen_tac >> strip_tac >>
  rename1 `MEM j bb.bb_instructions` >>
  qpat_x_assum `!j. _ ==> j.inst_opcode <> MEMTOP /\ _`
    (qspec_then `j` mp_tac) >>
  (impl_tac >- metis_tac[]) >> strip_tac >> simp[] >> metis_tac[]
QED

Theorem inline_ptr_instruction_jmp[local]:
  i.inst_opcode = JMP /\ i.inst_operands = [Label l] /\ i.inst_outputs = [] ==>
  inline_ptr_instruction P fn i
Proof
  simp[inline_ptr_instruction_def, ptr_use_ok_def, memLocDefsTheory.mem_write_ops_def]
QED

Theorem inline_ptr_instruction_assign[local]:
  i.inst_opcode = ASSIGN /\ i.inst_operands = [op] /\
  (!v. MEM v i.inst_outputs /\ v IN fn_pv P fn /\ v IN fn_obs fn ==>
    ?u. op = Var u /\ u IN fn_pv P fn) ==>
  inline_ptr_instruction P fn i
Proof
  simp[inline_ptr_instruction_def, ptr_use_ok_def, is_pointer_preserving_op_def,
       memLocDefsTheory.mem_write_ops_def] >> metis_tac[]
QED

Theorem inline_ptr_operand_image[local]:
  (!v. f (Var v) = Var (r v)) /\ (!w. f (Lit w) = Lit w) /\
  (!l. ?l'. f (Label l) = Label l') ==>
  !op v. f op = Var v ==> ?u. op = Var u /\ v = r u
Proof
  strip_tac >> rpt gen_tac >> Cases_on `op` >> simp[] >>
  first_x_assum (qspec_then `s` strip_assume_tac) >> simp[]
QED

Theorem inline_ptr_mapped_var_mem[local]:
  (!v. f (Var v) = Var (r v)) /\
  (!op v. f op = Var v ==> ?u. op = Var u /\ v = r u) ==>
  (MEM (Var v) (MAP f xs) <=> ?u. v = r u /\ MEM (Var u) xs)
Proof
  simp[MEM_MAP] >> metis_tac[]
QED

Theorem inline_ptr_map_use_o2[local]:
  j.inst_opcode = i.inst_opcode /\ j.inst_operands = MAP f i.inst_operands /\
  (!v. f (Var v) = Var (r v)) /\
  (!op v. f op = Var v ==> ?u. op = Var u /\ v = r u) /\
  (!op v. f op = Var (r v) <=> op = Var v) /\
  (!v. MEM (Var v) i.inst_operands ==> (r v IN pv' <=> v IN pv)) /\
  (i.inst_opcode = INVOKE ==>
   !nm args. decode_invoke i = SOME (nm,args) ==>
             decode_invoke j = SOME (nm, MAP f args) /\
             !op. MEM op args ==> MEM op i.inst_operands) /\
  ptr_use_o2_ok P pv i ==> ptr_use_o2_ok P pv' j
Proof
  rewrite_tac[ptr_use_o2_ok_def] >> strip_tac >> conj_tac
  >- (strip_tac >> gvs[] >> rpt strip_tac >> fs[EL_MAP] >>
      metis_tac[EL_MAP, EL_MEM]) >>
  qx_gen_tac `v` >> strip_tac >>
  `?u. v = r u /\ MEM (Var u) i.inst_operands` by
    (qpat_x_assum `MEM (Var v) j.inst_operands` mp_tac >>
     simp[MEM_MAP] >> metis_tac[]) >>
  qpat_x_assum `v = r u` SUBST_ALL_TAC >>
  qpat_x_assum `!v. MEM (Var v) i.inst_operands /\ _ ==> ptr_addr_only v i`
    (qspec_then `u` mp_tac) >>
  impl_tac
  >- (`u IN pv /\ i.inst_opcode <> INVOKE /\
       ~is_pointer_preserving_op i.inst_opcode` by metis_tac[] >>
      asm_rewrite_tac[] >> strip_tac >>
      rename1 `i.inst_operands = [Var a; Var b]` >>
      `j.inst_operands = [Var (r a); Var (r b)] /\
       r a IN pv' /\ r b IN pv'` by (gvs[] >> metis_tac[]) >>
      metis_tac[]) >>
  `FILTER ($= (Var (r u))) j.inst_operands =
    MAP f (FILTER ($= (Var u)) i.inst_operands)` by
    (qpat_assum `j.inst_operands = _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
     irule inline_ptr_map_filter >> asm_rewrite_tac[]) >>
  `OPTREL (\new old. new.iao_ofst = f old.iao_ofst /\
                     MEM old.iao_ofst i.inst_operands)
      (mem_write_ops j) (mem_write_ops i)` by
    (irule mssa_write_offset_map >> simp[]) >>
  `OPTREL (\new old. new.iao_ofst = f old.iao_ofst /\
                     MEM old.iao_ofst i.inst_operands)
      (mem_read_ops j) (mem_read_ops i)` by
    (irule mssa_read_offset_map >> simp[]) >>
  Cases_on `mem_write_ops i` >> Cases_on `mem_write_ops j` >>
  Cases_on `mem_read_ops i` >> Cases_on `mem_read_ops j` >>
  gvs[ptr_addr_only_def] >> metis_tac[]
QED

Theorem inline_ptr_mapped_write:
  j.inst_opcode = i.inst_opcode /\ j.inst_operands = MAP f i.inst_operands /\
  (!op v. f op = Var v ==> ?u. op = Var u /\ v = r u) /\
  mem_write_ops j = SOME ops /\ ops.iao_ofst = Var v ==>
  ?os u. mem_write_ops i = SOME os /\ os.iao_ofst = Var u /\
         MEM (Var u) i.inst_operands /\ v = r u
Proof
  strip_tac >> `i.inst_opcode = j.inst_opcode` by simp[] >>
  `MAP f i.inst_operands = j.inst_operands` by simp[] >>
  drule_all_then mp_tac mssa_write_offset_map >>
  Cases_on `mem_write_ops i` >> gvs[] >> metis_tac[]
QED

Theorem inline_ptr_mapped_instruction[local]:
  inline_ptr_instruction P fn i /\
  j.inst_opcode = i.inst_opcode /\ j.inst_operands = MAP f i.inst_operands /\
  j.inst_outputs = MAP r i.inst_outputs /\
  (!v. f (Var v) = Var (r v)) /\ (!w. f (Lit w) = Lit w) /\
  (!l. ?l'. f (Label l) = Label l') /\ (!u v. r u = r v ==> u = v) /\
  (!v. MEM (Var v) i.inst_operands \/ MEM v i.inst_outputs ==>
       (r v IN fn_pv P g <=> v IN fn_pv P fn)) /\
  (!v. MEM v i.inst_outputs /\ r v IN fn_obs g ==> v IN fn_obs fn) /\
  (!v. MEM v i.inst_outputs /\ r v IN alloca_roots g ==> v IN alloca_roots fn) /\
  (i.inst_opcode = PARAM ==> g.fn_name = fn.fn_name) /\
  (i.inst_opcode = INVOKE ==>
   !nm args. decode_invoke i = SOME (nm,args) ==>
             decode_invoke j = SOME (nm, MAP f args) /\
             !op. MEM op args ==> MEM op i.inst_operands) /\
  (!ops u. mem_write_ops i = SOME ops /\ ops.iao_ofst = Var u ==>
     ~(r u IN pointer_derived_vars g (alloca_roots g) /\
       r u IN pointer_derived_vars g (ptr_roots P g DIFF alloca_roots g))) ==>
  inline_ptr_instruction P g j
Proof
  strip_tac >>
  `!op v. f op = Var v ==> ?u. op = Var u /\ v = r u` by
     (mp_tac inline_ptr_operand_image >> simp[]) >>
  drule_all_then strip_assume_tac inline_ptr_map_var >>
  `!xs v. MEM (Var v) (MAP f xs) <=> ?u. v = r u /\ MEM (Var u) xs` by
    (rpt gen_tac >> irule inline_ptr_mapped_var_mem >> simp[]) >>
  `!v. MEM (Var v) i.inst_operands ==> (r v IN fn_pv P g <=> v IN fn_pv P fn)` by
    simp[] >>
  fs[inline_ptr_instruction_def] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY (simp[] >> NO_TAC)
  >- (rpt strip_tac >> gvs[] >> metis_tac[])
  >- (strip_tac >> rpt gen_tac >> strip_tac >> fs[MEM_MAP] >> metis_tac[])
  >- (irule inline_ptr_map_use >> qexistsl_tac [`f`,`i`,`fn_pv P fn`,`r`] >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[])
  >- (rpt gen_tac >> strip_tac >>
      qpat_x_assum `MAP f i.inst_operands = [_; _]` mp_tac >>
      simp[MAP_EQ_CONS, PULL_EXISTS] >> rpt strip_tac >> gvs[] >>
      qpat_assum `!op v. f op = Var v ==> _` imp_res_tac >> gvs[])
  >- (strip_tac >> gvs[] >> simp[MEM_MAP] >> map_every (fn pat => qpat_assum pat mp_tac)
          [`((?v. MEM (Var v) i.inst_operands /\ v IN fn_pv P fn) ==> _)`,
           `!op v. f op = Var (r v) <=> op = Var v`,
           `!op. (?w. f op = Label w) <=> (?l. op = Label l)`,
           `!v. MEM (Var v) i.inst_operands \/ MEM v i.inst_outputs ==>
                (r v IN fn_pv P g <=> v IN fn_pv P fn)`,
           `!v. MEM v i.inst_outputs /\ r v IN fn_obs g ==> v IN fn_obs fn`,
           `MEM (Var u) i.inst_operands`, `u IN fn_pv P fn`] >>
        POP_ASSUM_LIST kall_tac >> metis_tac[])
  >- (rpt strip_tac >> drule_all_then strip_assume_tac inline_ptr_mapped_write >>
      metis_tac[])
  >> simp[MEM_MAP, PULL_EXISTS] >> gen_tac >> strip_tac >>
  `y IN fn_pv P fn /\ y IN fn_obs fn` by metis_tac[] >>
  qpat_x_assum `!v. MEM v i.inst_outputs /\ v IN fn_pv P fn /\ v IN fn_obs fn ==> _`
    (drule_all_then strip_assume_tac) >> gvs[] >>
  metis_tac[]
QED

(* The write disciplines ask about singleton origins, not a unique root
   for every value. Distinct categories cannot both reach a single-root use. *)

Theorem inline_ptr_single_root_separated:
  inline_ptr_single_root P fn (Var v) ==>
  ~(v IN pointer_derived_vars fn (alloca_roots fn) /\
    v IN pointer_derived_vars fn (ptr_roots P fn DIFF alloca_roots fn))
Proof
  simp[inline_ptr_single_root_def] >> disch_tac >> CCONTR_TAC >> gvs[] >>
  `FINITE (alloca_roots fn) /\ FINITE (ptr_roots P fn DIFF alloca_roots fn) /\
   alloca_roots fn SUBSET ptr_roots P fn` by
    (simp[pointerConfinedPropsTheory.FINITE_alloca_roots,
          o1LowerDloadClosureTheory.FINITE_ptr_roots] >>
     simp[ptr_roots_def, SUBSET_DEF]) >>
  `?r. r IN alloca_roots fn /\ v IN pointer_derived_vars fn {r}` by
    (irule ptr_derived_root_witness >> simp[]) >>
  `?r. r IN ptr_roots P fn DIFF alloca_roots fn /\ v IN pointer_derived_vars fn {r}` by
    (irule ptr_derived_root_witness >> simp[]) >>
  fs[SUBSET_DEF] >> metis_tac[]
QED

Theorem inline_ptr_clone_write_separation:
  !W.
  inline_ptr_single_root P callee (Var v) /\
  inline_param_reach_ok P W callee (Var v) /\
  (!k. k < LENGTH args /\ k IN W callee.fn_name ==>
       inline_ptr_single_root P caller (EL k args)) /\
  (!s k l. inline_ptr_param_origin P callee s k /\
    inline_ptr_param_origin P callee s l ==> k = l) /\
  (!s k. inline_ptr_param_origin P callee s k ==> rename s NOTIN ptr_roots P g) /\
  (!r. r IN ptr_roots P g /\ rename v IN pointer_derived_vars g {r} ==>
    ?s. s IN ptr_roots P callee /\ v IN pointer_derived_vars callee {s} /\
       (r = rename s \/ ?k u. inline_ptr_param_origin P callee s k /\
               k < LENGTH args /\ EL k args = Var u /\
               r IN ptr_roots P caller /\ u IN pointer_derived_vars caller {r})) ==>
  ~(rename v IN pointer_derived_vars g (alloca_roots g) /\
    rename v IN pointer_derived_vars g (ptr_roots P g DIFF alloca_roots g))
Proof
  qx_gen_tac `writes` >> pure_rewrite_tac[inline_ptr_param_origin_def] >> strip_tac >>
  irule inline_ptr_single_root_separated >>
  simp[inline_ptr_single_root_def] >>
  qx_gen_tac `r1` >> qx_gen_tac `r2` >> strip_tac >>
  qpat_assum `!r. _ IN _ /\ _ ==> ?s. _` (qspec_then `r1` mp_tac) >>
  (impl_tac >- simp[]) >> disch_then (qx_choose_then `s` strip_assume_tac) >>
  qpat_assum `!r. _ IN _ /\ _ ==> ?s. _` (qspec_then `r2` mp_tac) >>
  (impl_tac >- simp[]) >> disch_then (qx_choose_then `s'` strip_assume_tac) >>
  `s = s'` by (qpat_x_assum `inline_ptr_single_root _ _ _` mp_tac >>
               simp[inline_ptr_single_root_def] >> metis_tac[]) >>
  qpat_x_assum `s = s'` SUBST_ALL_TAC
  >- metis_tac[]
  >- (qpat_x_assum `!s k. _ ==> rename s NOTIN ptr_roots P g` mp_tac >> metis_tac[])
  >- (qpat_x_assum `!s k. _ ==> rename s NOTIN ptr_roots P g` mp_tac >> metis_tac[]) >>
  `k = k'` by metis_tac[] >> qpat_x_assum `k = k'` (SUBST_ALL_TAC o SYM) >>
  `k IN writes callee.fn_name` by
     (qpat_x_assum `inline_param_reach_ok _ _ _ _` mp_tac >>
      simp[inline_param_reach_ok_def] >> metis_tac[]) >>
  `u = u'` by
     (qpat_assum `EL k args = Var u` mp_tac >> simp[]) >>
  qpat_x_assum `u = u'` SUBST_ALL_TAC >>
  qpat_x_assum `!k. k < LENGTH args /\ k IN writes callee.fn_name ==> _`
    (qspec_then `k` mp_tac) >> simp[inline_ptr_single_root_def] >> metis_tac[]
QED

Definition inline_ptr_instruction_map_def:
  inline_ptr_instruction_map r i j <=>
    ?f. j.inst_opcode = i.inst_opcode /\ j.inst_operands = MAP f i.inst_operands /\
        j.inst_outputs = MAP r i.inst_outputs /\
        (!v. f (Var v) = Var (r v)) /\ (!w. f (Lit w) = Lit w) /\
        (!l. ?l'. f (Label l) = Label l') /\
        (i.inst_opcode = INVOKE ==>
         !nm args. decode_invoke i = SOME (nm,args) ==> f (Label nm) = Label nm)
End

Theorem inline_ptr_map_decode:
  j.inst_operands = MAP f i.inst_operands /\
  decode_invoke i = SOME (nm,args) /\ f (Label nm) = Label nm ==>
  decode_invoke j = SOME (nm, MAP f args) /\
  !op. MEM op args ==> MEM op i.inst_operands
Proof
  simp[decode_invoke_def, AllCaseEqs()] >> metis_tac[]
QED

Theorem inline_ptr_instruction_map_ok[local]:
  fn_ptr_ok P fn /\ EVERY (\i. i.inst_opcode <> SETFMP) (fn_insts fn) /\
  MEM i (fn_insts fn) /\ inline_ptr_instruction_map r i j /\
  (!u v. r u = r v ==> u = v) /\
  (!v. MEM (Var v) i.inst_operands \/ MEM v i.inst_outputs ==>
       (r v IN fn_pv P g <=> v IN fn_pv P fn)) /\
  (!v. MEM v i.inst_outputs /\ r v IN fn_obs g ==> v IN fn_obs fn) /\
  (!v. MEM v i.inst_outputs /\ r v IN alloca_roots g ==> v IN alloca_roots fn) /\
  (i.inst_opcode = PARAM ==> g.fn_name = fn.fn_name) /\
  (!ops u. mem_write_ops i = SOME ops /\ ops.iao_ofst = Var u ==>
     ~(r u IN pointer_derived_vars g (alloca_roots g) /\
       r u IN pointer_derived_vars g (ptr_roots P g DIFF alloca_roots g))) ==>
  inline_ptr_instruction P g j
Proof
  strip_tac >> fs[inline_ptr_instruction_map_def] >>
  `inline_ptr_instruction P fn i` by metis_tac[inline_fn_ptr_instruction] >>
  irule inline_ptr_mapped_instruction >> qexistsl_tac [`f`,`fn`,`i`,`r`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  TRY (rpt gen_tac >> disch_tac >> fs[] >> NO_TAC) >>
  disch_tac >> rpt gen_tac >> disch_tac >>
  `f (Label nm) = Label nm` by metis_tac[] >>
  drule_all inline_ptr_map_decode >> simp[]
QED

Theorem inline_ptr_parameter_def[local]:
  fn_ptr_ok P fn /\ MEM i (fn_insts fn) /\ MEM v i.inst_outputs /\ v IN fn_obs fn /\
  v IN fn_pv P fn /\ i.inst_opcode = PARAM /\ i.inst_operands = [Lit idx] ==>
  w2n idx IN P fn.fn_name
Proof
  strip_tac >> drule fn_ptr_ok_ptr_defs_ok >> strip_tac >>
  drule_all_then strip_assume_tac mssa_input_pointer_definition >>
  gvs[is_pointer_preserving_op_def]
QED

Theorem inline_ptr_control_output[local]:
  fn_ptr_ok P fn /\ MEM i (fn_insts fn) /\ MEM v i.inst_outputs /\ v IN fn_obs fn /\
  (i.inst_opcode = RETPC_PARAM \/ i.inst_opcode = INVOKE) ==>
  v NOTIN fn_pv P fn
Proof
  strip_tac >> strip_tac >> drule fn_ptr_ok_ptr_defs_ok >> strip_tac >>
  drule_all_then strip_assume_tac mssa_input_pointer_definition >>
  gvs[is_pointer_preserving_op_def]
QED

Theorem inline_ptr_parameter_binding[local]:
  fn_ptr_ok P callee /\ MEM i (fn_insts callee) /\
  j.inst_opcode = ASSIGN /\ j.inst_operands = [op] /\
  j.inst_outputs = MAP r i.inst_outputs /\
  (!v. MEM v i.inst_outputs /\ r v IN fn_obs g ==> v IN fn_obs callee) /\
  (!v. MEM v i.inst_outputs ==> (r v IN fn_pv P g <=> v IN fn_pv P callee)) /\
  (i.inst_opcode = RETPC_PARAM \/
   i.inst_opcode = PARAM /\ ?idx. i.inst_operands = [Lit idx] /\
      (w2n idx IN P callee.fn_name ==> ?u. op = Var u /\ u IN fn_pv P g)) ==>
  inline_ptr_instruction P g j
Proof
  strip_tac >> irule inline_ptr_instruction_assign >> simp[] >>
  simp[MEM_MAP, PULL_EXISTS] >> rpt strip_tac >>
  metis_tac[inline_ptr_parameter_def, inline_ptr_control_output]
QED

Theorem inline_ptr_return_copy[local]:
  fn_ptr_ok P caller /\ MEM siteinst (fn_insts caller) /\ siteinst.inst_opcode = INVOKE /\
  j.inst_opcode = ASSIGN /\ j.inst_operands = [op] /\
  (!v. MEM v j.inst_outputs ==> MEM v siteinst.inst_outputs) /\
  (!v. MEM v j.inst_outputs /\ v IN fn_obs g ==> v IN fn_obs caller) /\
  (!v. MEM v siteinst.inst_outputs ==> (v IN fn_pv P g <=> v IN fn_pv P caller)) ==>
  inline_ptr_instruction P g j
Proof
  strip_tac >> irule inline_ptr_instruction_assign >> simp[] >>
  metis_tac[inline_ptr_control_output]
QED

Theorem inline_ptr_caller_instruction[local]:
  fn_ptr_ok P caller /\ EVERY (\i. i.inst_opcode <> SETFMP) (fn_insts caller) /\
  MEM i (fn_insts caller) /\
  inline_ptr_instruction_map I i j /\ g.fn_name = caller.fn_name /\
  (!v. MEM (Var v) i.inst_operands \/ MEM v i.inst_outputs ==>
       (v IN fn_pv P g <=> v IN fn_pv P caller)) /\
  (!v. MEM v i.inst_outputs /\ v IN fn_obs g ==> v IN fn_obs caller) /\
  (!v. MEM v i.inst_outputs /\ v IN alloca_roots g ==> v IN alloca_roots caller) /\
  (!v. MEM (Var v) i.inst_operands ==>
    (v IN pointer_derived_vars g (alloca_roots g) ==>
     v IN pointer_derived_vars caller (alloca_roots caller)) /\
    (v IN pointer_derived_vars g (ptr_roots P g DIFF alloca_roots g) ==>
     v IN pointer_derived_vars caller (ptr_roots P caller DIFF alloca_roots caller))) ==>
  inline_ptr_instruction P g j
Proof
  strip_tac >> irule inline_ptr_instruction_map_ok >>
  qexistsl_tac [`caller`,`i`,`I`] >> simp[] >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  qx_gen_tac `ops` >> qx_gen_tac `addr` >> disch_tac >>
  `MEM (Var addr) i.inst_operands` by
     metis_tac[lowerDloadDescriptorObservationTheory.ld_descriptor_offset_operand] >>
  metis_tac[mssa_ok_write, fn_ptr_ok_addr]
QED

(* Consume the closure boundary by splitting the output instructions into
   ordinary caller instructions, cloned instructions, and synthetic ones.
   The write-origin condition is only demanded of cloned write addresses. *)

val inline_ptr_row = ``\shape P fn.
  if shape = ShapeO2 then o2_ptr_ok P fn /\ ptr_defs_ok P fn
  else fn_ptr_ok P fn``;

val inline_ptr_clauses = ``\(shape:shape_level) P fn i.
    ((shape = ShapeO2) ==> i.inst_opcode <> BUMP) /\ i.inst_opcode <> MEMTOP /\ i.inst_opcode <> DRET /\
    i.inst_opcode <> GETFMP /\ i.inst_opcode <> SETFMP /\
    i.inst_opcode <> RETFMP /\ i.inst_opcode <> FMP_PARAM /\
    ((i.inst_opcode = ISTORE \/ i.inst_opcode = ILOAD) ==>
      !v. MEM (Var v) i.inst_operands ==> v NOTIN (fn_pv P fn)) /\
    (shape = ShapeO1 /\ (i.inst_opcode = ADD \/ i.inst_opcode = SUB) /\
     (?v. MEM (Var v) i.inst_operands /\ v IN (fn_pv P fn)) ==>
      !l. ~MEM (Label l) i.inst_operands) /\
    (if (shape = ShapeO2) then ptr_use_o2_ok P (fn_pv P fn) i else ptr_use_ok P (fn_pv P fn) i) /\
    (!a b. (i.inst_opcode = ADD \/ i.inst_opcode = SUB) /\ i.inst_operands = [a;b] ==>
       ~(?u v. a = Var u /\ b = Var v /\ u IN (fn_pv P fn) /\ v IN (fn_pv P fn)) /\
       (i.inst_opcode = SUB ==> !v. b = Var v ==> v NOTIN (fn_pv P fn))) /\
    (i.inst_opcode = PHI /\ (?v. MEM (Var v) i.inst_operands /\ v IN (fn_pv P fn)) ==>
       (!op. MEM op i.inst_operands ==> (?v. op = Var v) \/ (?l. op = Label l)) /\
       ((?w. MEM w i.inst_outputs /\ w IN fn_obs fn) ==>
        !v. MEM (Var v) i.inst_operands ==> v IN (fn_pv P fn))) /\
    (!ops v. mem_write_ops i = SOME ops /\ ops.iao_ofst = Var v ==>
       ~(v IN pointer_derived_vars fn (alloca_roots fn) /\
         v IN pointer_derived_vars fn (ptr_roots P fn DIFF alloca_roots fn))) /\
    (!v. MEM v i.inst_outputs /\ v IN (fn_pv P fn) /\ v IN fn_obs fn ==>
       i.inst_opcode = ALLOCA \/
       ((i.inst_opcode = DALLOCA \/
         (i.inst_opcode = PARAM /\
          ?idx. i.inst_operands = [Lit idx] /\ w2n idx IN P fn.fn_name)) /\
          v NOTIN alloca_roots fn) \/
       (is_pointer_preserving_op i.inst_opcode /\
        ?u. MEM (Var u) i.inst_operands /\ u IN (fn_pv P fn)))``;


Theorem inline_fn_ptr_clauses[local]:
  ^inline_ptr_row shape P fn <=>
  fn.fn_forced_alloc_positions = FEMPTY /\
  !i. MEM i (fn_insts fn) ==> (i.inst_opcode = SETFMP /\ pre_fmp_syntax_ok fn) \/
      ^inline_ptr_clauses shape P fn i
Proof
  Cases_on `shape` >>
  simp[fn_ptr_ok_def, o2_ptr_ok_def, ptr_defs_ok_def, affine_pointer_ops_def,
       phi_ptr_ok_def, GSYM fn_pv_def, mssa_mem_fn_insts, EVERY_MEM] >>
  eq_tac >> strip_tac >> simp[]
  >- (rpt gen_tac >> strip_tac >>
      qpat_x_assum `!inst. (?bb. MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions) ==> _`
        (qspec_then `i` mp_tac) >>
      Cases_on `i.inst_opcode = SETFMP` >> simp[] >>
      `?bb. MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions` by metis_tac[] >>
      simp[] >> rpt strip_tac >> metis_tac[]) >>
  `!i. MEM i (fn_insts fn) /\ i.inst_opcode = SETFMP /\ pre_fmp_syntax_ok fn ==>
       i.inst_outputs = [] /\ mem_write_ops i = NONE` by
    (rpt strip_tac >> simp[memLocDefsTheory.mem_write_ops_def] >>
     metis_tac[pre_fmp_syntax_ok_restore]) >>
  pop_assum (assume_tac o REWRITE_RULE [mssa_mem_fn_insts]) >>
  rpt conj_tac >> rpt gen_tac >> strip_tac >>
  rename1 `MEM j bb.bb_instructions` >>
  qpat_x_assum `!i. (?bb. MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions) ==> _`
    (qspec_then `j` mp_tac) >>
  (impl_tac >- (qexists_tac `bb` >> simp[])) >>
  disch_tac >>
  (Cases_on `j.inst_opcode = SETFMP`
   >- (fs[] >>
       `j.inst_outputs = [] /\ mem_write_ops j = NONE` by metis_tac[] >>
       fs[])) >>
  fs[] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED

Theorem inline_ptr_instruction_jmp_at[local]:
  i.inst_opcode = JMP /\ i.inst_operands = [Label l] /\ i.inst_outputs = [] ==>
  ^inline_ptr_clauses shape P fn i
Proof
  simp[ptr_use_ok_def, ptr_use_o2_ok_def, memLocDefsTheory.mem_write_ops_def]
QED

Theorem inline_ptr_instruction_assign_at[local]:
  i.inst_opcode = ASSIGN /\ i.inst_operands = [op] /\
  (!v. MEM v i.inst_outputs /\ v IN fn_pv P fn /\ v IN fn_obs fn ==>
    ?u. op = Var u /\ u IN fn_pv P fn) ==>
  ^inline_ptr_clauses shape P fn i
Proof
  simp[ptr_use_ok_def, ptr_use_o2_ok_def, is_pointer_preserving_op_def,
       memLocDefsTheory.mem_write_ops_def] >> metis_tac[]
QED

Theorem inline_ptr_mapped_instruction_at[local]:
  ^inline_ptr_clauses shape P fn i /\
  j.inst_opcode = i.inst_opcode /\ j.inst_operands = MAP f i.inst_operands /\
  j.inst_outputs = MAP r i.inst_outputs /\
  (!v. f (Var v) = Var (r v)) /\ (!w. f (Lit w) = Lit w) /\
  (!l. ?l'. f (Label l) = Label l') /\ (!u v. r u = r v ==> u = v) /\
  (!v. MEM (Var v) i.inst_operands \/ MEM v i.inst_outputs ==>
       (r v IN fn_pv P g <=> v IN fn_pv P fn)) /\
  (!v. MEM v i.inst_outputs /\ r v IN fn_obs g ==> v IN fn_obs fn) /\
  (!v. MEM v i.inst_outputs /\ r v IN alloca_roots g ==> v IN alloca_roots fn) /\
  (i.inst_opcode = PARAM ==> g.fn_name = fn.fn_name) /\
  (i.inst_opcode = INVOKE ==>
   !nm args. decode_invoke i = SOME (nm,args) ==>
             decode_invoke j = SOME (nm, MAP f args) /\
             !op. MEM op args ==> MEM op i.inst_operands) /\
  (!ops u. mem_write_ops i = SOME ops /\ ops.iao_ofst = Var u ==>
     ~(r u IN pointer_derived_vars g (alloca_roots g) /\
       r u IN pointer_derived_vars g (ptr_roots P g DIFF alloca_roots g))) ==>
  ^inline_ptr_clauses shape P g j
Proof
  strip_tac >>
  `!op v. f op = Var v ==> ?u. op = Var u /\ v = r u` by
     (mp_tac inline_ptr_operand_image >> simp[]) >>
  drule_all_then strip_assume_tac inline_ptr_map_var >>
  `!xs v. MEM (Var v) (MAP f xs) <=> ?u. v = r u /\ MEM (Var u) xs` by
    (rpt gen_tac >> irule inline_ptr_mapped_var_mem >> simp[]) >>
  `!v. MEM (Var v) i.inst_operands ==> (r v IN fn_pv P g <=> v IN fn_pv P fn)` by
    simp[] >>
  fs[LET_THM] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY (simp[] >> NO_TAC)
  >- (rpt strip_tac >> gvs[] >> metis_tac[])
  >- (strip_tac >> rpt gen_tac >> strip_tac >> fs[MEM_MAP] >> metis_tac[])
  >- (Cases_on `shape` >> fs[]
      >- (irule inline_ptr_map_use >> qexistsl_tac [`f`,`i`,`fn_pv P fn`,`r`] >>
          simp[]) >>
      irule inline_ptr_map_use_o2 >> qexistsl_tac [`f`,`i`,`fn_pv P fn`,`r`] >>
      simp[])
  >- (rpt gen_tac >> strip_tac >>
      qpat_x_assum `MAP f i.inst_operands = [_; _]` mp_tac >>
      simp[MAP_EQ_CONS, PULL_EXISTS] >> rpt strip_tac >> gvs[] >>
      qpat_assum `!op v. f op = Var v ==> _` imp_res_tac >> gvs[])
  >- (strip_tac >> gvs[] >> simp[MEM_MAP] >> map_every (fn pat => qpat_assum pat mp_tac)
          [`((?v. MEM (Var v) i.inst_operands /\ v IN fn_pv P fn) ==> _)`,
           `!op v. f op = Var (r v) <=> op = Var v`,
           `!op. (?w. f op = Label w) <=> (?l. op = Label l)`,
           `!v. MEM (Var v) i.inst_operands \/ MEM v i.inst_outputs ==>
                (r v IN fn_pv P g <=> v IN fn_pv P fn)`,
           `!v. MEM v i.inst_outputs /\ r v IN fn_obs g ==> v IN fn_obs fn`,
           `MEM (Var u) i.inst_operands`, `u IN fn_pv P fn`] >>
        POP_ASSUM_LIST kall_tac >> metis_tac[])
  >- (rpt strip_tac >> drule_all_then strip_assume_tac inline_ptr_mapped_write >>
      metis_tac[])
  >> simp[MEM_MAP, PULL_EXISTS] >> gen_tac >> strip_tac >>
  `y IN fn_pv P fn /\ y IN fn_obs fn` by metis_tac[] >>
  qpat_x_assum `!v. MEM v i.inst_outputs /\ v IN fn_pv P fn /\ v IN fn_obs fn ==> _`
    (drule_all_then strip_assume_tac) >> gvs[] >>
  metis_tac[]
QED

Theorem inline_ptr_instruction_map_ok_at[local]:
  ^inline_ptr_row shape P fn /\ i.inst_opcode <> SETFMP /\
  MEM i (fn_insts fn) /\ inline_ptr_instruction_map r i j /\
  (!u v. r u = r v ==> u = v) /\
  (!v. MEM (Var v) i.inst_operands \/ MEM v i.inst_outputs ==>
       (r v IN fn_pv P g <=> v IN fn_pv P fn)) /\
  (!v. MEM v i.inst_outputs /\ r v IN fn_obs g ==> v IN fn_obs fn) /\
  (!v. MEM v i.inst_outputs /\ r v IN alloca_roots g ==> v IN alloca_roots fn) /\
  (i.inst_opcode = PARAM ==> g.fn_name = fn.fn_name) /\
  (!ops u. mem_write_ops i = SOME ops /\ ops.iao_ofst = Var u ==>
     ~(r u IN pointer_derived_vars g (alloca_roots g) /\
       r u IN pointer_derived_vars g (ptr_roots P g DIFF alloca_roots g))) ==>
  ^inline_ptr_clauses shape P g j
Proof
  BETA_TAC >> strip_tac >>
  qpat_x_assum `inline_ptr_instruction_map r i j`
    (strip_assume_tac o REWRITE_RULE [inline_ptr_instruction_map_def]) >>
  `^inline_ptr_clauses shape P fn i` by
    (mp_tac (Q.INST [`shape` |-> `shape`, `P` |-> `P`, `fn` |-> `fn`]
               (iffLR inline_fn_ptr_clauses)) >>
     BETA_TAC >> impl_tac >- asm_rewrite_tac[] >>
     disch_then (mp_tac o Q.SPEC `i` o CONJUNCT2) >> asm_rewrite_tac[]) >>
  `i.inst_opcode = INVOKE ==>
    !nm args. decode_invoke i = SOME (nm,args) ==>
      decode_invoke j = SOME (nm, MAP f args) /\
      !op. MEM op args ==> MEM op i.inst_operands` by
    (rpt strip_tac >>
     `f (Label nm) = Label nm` by metis_tac[] >>
     drule_all inline_ptr_map_decode >> simp[]) >>
  RULE_ASSUM_TAC BETA_RULE >>
  irule (BETA_RULE inline_ptr_mapped_instruction_at) >> qexistsl_tac [`f`,`fn`,`i`,`r`] >>
  asm_rewrite_tac[]
QED

Theorem inline_ptr_parameter_def_at[local]:
  ptr_defs_ok P fn /\ MEM i (fn_insts fn) /\ MEM v i.inst_outputs /\ v IN fn_obs fn /\
  v IN fn_pv P fn /\ i.inst_opcode = PARAM /\ i.inst_operands = [Lit idx] ==>
  w2n idx IN P fn.fn_name
Proof
  strip_tac >> qpat_x_assum `ptr_defs_ok P fn` (strip_assume_tac o REWRITE_RULE [ptr_defs_ok_def]) >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  gvs[is_pointer_preserving_op_def]
QED

Theorem inline_ptr_control_output_at[local]:
  ptr_defs_ok P fn /\ MEM i (fn_insts fn) /\ MEM v i.inst_outputs /\ v IN fn_obs fn /\
  (i.inst_opcode = RETPC_PARAM \/ i.inst_opcode = INVOKE) ==>
  v NOTIN fn_pv P fn
Proof
  strip_tac >> strip_tac >>
  qpat_x_assum `ptr_defs_ok P fn` (strip_assume_tac o REWRITE_RULE [ptr_defs_ok_def]) >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  gvs[is_pointer_preserving_op_def]
QED

Theorem inline_ptr_parameter_binding_at[local]:
  ptr_defs_ok P callee /\ MEM i (fn_insts callee) /\
  j.inst_opcode = ASSIGN /\ j.inst_operands = [op] /\
  j.inst_outputs = MAP r i.inst_outputs /\
  (!v. MEM v i.inst_outputs /\ r v IN fn_obs g ==> v IN fn_obs callee) /\
  (!v. MEM v i.inst_outputs ==> (r v IN fn_pv P g <=> v IN fn_pv P callee)) /\
  (i.inst_opcode = RETPC_PARAM \/
   i.inst_opcode = PARAM /\ ?idx. i.inst_operands = [Lit idx] /\
      (w2n idx IN P callee.fn_name ==> ?u. op = Var u /\ u IN fn_pv P g)) ==>
  ^inline_ptr_clauses shape P g j
Proof
  strip_tac >> irule inline_ptr_instruction_assign_at >> simp[] >>
  simp[MEM_MAP, PULL_EXISTS] >> rpt strip_tac >>
  metis_tac[inline_ptr_parameter_def_at, inline_ptr_control_output_at]
QED

Theorem inline_ptr_return_copy_at[local]:
  ptr_defs_ok P caller /\ MEM siteinst (fn_insts caller) /\ siteinst.inst_opcode = INVOKE /\
  j.inst_opcode = ASSIGN /\ j.inst_operands = [op] /\
  (!v. MEM v j.inst_outputs ==> MEM v siteinst.inst_outputs) /\
  (!v. MEM v j.inst_outputs /\ v IN fn_obs g ==> v IN fn_obs caller) /\
  (!v. MEM v siteinst.inst_outputs ==> (v IN fn_pv P g <=> v IN fn_pv P caller)) ==>
  ^inline_ptr_clauses shape P g j
Proof
  strip_tac >> irule inline_ptr_instruction_assign_at >> simp[] >>
  metis_tac[inline_ptr_control_output_at]
QED

Theorem inline_ptr_caller_instruction_at[local]:
  ^inline_ptr_row shape P caller /\ i.inst_opcode <> SETFMP /\
  MEM i (fn_insts caller) /\
  inline_ptr_instruction_map I i j /\ g.fn_name = caller.fn_name /\
  (!v. MEM (Var v) i.inst_operands \/ MEM v i.inst_outputs ==>
       (v IN fn_pv P g <=> v IN fn_pv P caller)) /\
  (!v. MEM v i.inst_outputs /\ v IN fn_obs g ==> v IN fn_obs caller) /\
  (!v. MEM v i.inst_outputs /\ v IN alloca_roots g ==> v IN alloca_roots caller) /\
  (!v. MEM (Var v) i.inst_operands ==>
    (v IN pointer_derived_vars g (alloca_roots g) ==>
     v IN pointer_derived_vars caller (alloca_roots caller)) /\
    (v IN pointer_derived_vars g (ptr_roots P g DIFF alloca_roots g) ==>
     v IN pointer_derived_vars caller (ptr_roots P caller DIFF alloca_roots caller))) ==>
  ^inline_ptr_clauses shape P g j
Proof
  strip_tac >> irule inline_ptr_instruction_map_ok_at >>
  qexistsl_tac [`caller`,`i`,`I`] >> simp[] >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  qx_gen_tac `ops` >> qx_gen_tac `addr` >> disch_tac >>
  `MEM (Var addr) i.inst_operands` by
     metis_tac[lowerDloadDescriptorObservationTheory.ld_descriptor_offset_operand] >>
  Cases_on `shape` >> fs[] >>
  metis_tac[mssa_ok_write, fn_ptr_ok_addr, o2_ptr_ok_addr]
QED

Theorem inline_splice_ptr_from_closure:
  !W.
  ^inline_ptr_row shape P caller /\ ^inline_ptr_row shape P callee /\
  (EXISTS (\i. i.inst_opcode = SETFMP) (fn_insts g) ==> pre_fmp_syntax_ok g) /\
  g.fn_forced_alloc_positions = caller.fn_forced_alloc_positions /\
  g.fn_name = caller.fn_name /\ (!u v. r u = r v ==> u = v) /\
  MEM siteinst (fn_insts caller) /\ siteinst.inst_opcode = INVOKE /\
  decode_invoke siteinst = SOME (callee.fn_name,args) /\
  (!k. k < LENGTH args ==> (k IN P callee.fn_name <=>
     ?u. EL k args = Var u /\ u IN fn_pv P caller)) /\
  (!k. k < LENGTH args /\ k IN W callee.fn_name ==>
       inline_ptr_single_root P caller (EL k args)) /\
  (!i ops v. MEM i (fn_insts callee) /\ mem_write_ops i = SOME ops /\
     ops.iao_ofst = Var v ==>
     inline_ptr_single_root P callee (Var v) /\ inline_param_reach_ok P W callee (Var v)) /\
  (!s k l. inline_ptr_param_origin P callee s k /\
    inline_ptr_param_origin P callee s l ==> k = l) /\
  (!s k. inline_ptr_param_origin P callee s k ==> r s NOTIN ptr_roots P g) /\
  (!i v. MEM i (fn_insts caller) /\ (MEM (Var v) i.inst_operands \/ MEM v i.inst_outputs) ==>
      (v IN fn_pv P g <=> v IN fn_pv P caller) /\
      (v IN alloca_roots g ==> v IN alloca_roots caller) /\
      (v IN pointer_derived_vars g (alloca_roots g) ==>
       v IN pointer_derived_vars caller (alloca_roots caller)) /\
      (v IN pointer_derived_vars g (ptr_roots P g DIFF alloca_roots g) ==>
       v IN pointer_derived_vars caller (ptr_roots P caller DIFF alloca_roots caller))) /\
  (!i v. MEM i (fn_insts caller) /\ MEM v i.inst_outputs /\
      v IN fn_obs g ==> v IN fn_obs caller) /\
  (!i v. MEM i (fn_insts callee) /\ MEM v i.inst_outputs /\
      r v IN fn_obs g ==> v IN fn_obs callee) /\
  (!i v. MEM i (fn_insts callee) /\ (MEM (Var v) i.inst_operands \/ MEM v i.inst_outputs) ==>
      (r v IN fn_pv P g <=> v IN fn_pv P callee) /\
      (r v IN alloca_roots g ==> v IN alloca_roots callee)) /\
  (!i ops v a. MEM i (fn_insts callee) /\ mem_write_ops i = SOME ops /\
      ops.iao_ofst = Var v /\ a IN ptr_roots P g /\
      r v IN pointer_derived_vars g {a} ==>
      ?s. s IN ptr_roots P callee /\ v IN pointer_derived_vars callee {s} /\
        (a = r s \/ ?k u. inline_ptr_param_origin P callee s k /\
               k < LENGTH args /\ EL k args = Var u /\
                     a IN ptr_roots P caller /\ u IN pointer_derived_vars caller {a})) /\
  (!j. MEM j (fn_insts g) ==>
     (?i. MEM i (fn_insts caller) /\ inline_ptr_instruction_map I i j) \/
     (?i. MEM i (fn_insts callee) /\ i.inst_opcode <> PARAM /\
          inline_ptr_instruction_map r i j) \/
     (j.inst_opcode = JMP /\ j.inst_outputs = [] /\ ?l. j.inst_operands = [Label l]) \/
     (j.inst_opcode = ASSIGN /\ (?op. j.inst_operands = [op]) /\
      (!v. MEM v j.inst_outputs ==> MEM v siteinst.inst_outputs)) \/
     (?i. MEM i (fn_insts callee) /\ j.inst_opcode = ASSIGN /\
          j.inst_outputs = MAP r i.inst_outputs /\
          (i.inst_opcode = RETPC_PARAM /\ j.inst_operands = [Lit 0w] \/
           i.inst_opcode = PARAM /\ ?idx. i.inst_operands = [Lit idx] /\
            w2n idx < LENGTH args /\ j.inst_operands = [EL (w2n idx) args]))) ==>
  ^inline_ptr_row shape P g
Proof
  qx_gen_tac `writes` >> BETA_TAC >> pure_rewrite_tac[inline_ptr_param_origin_def] >> strip_tac >>
  CONV_TAC (REWR_CONV (BETA_RULE inline_fn_ptr_clauses)) >>
  conj_tac >- (Cases_on `shape` >> fs[fn_ptr_ok_def, o2_ptr_ok_def]) >>
  qx_gen_tac `j` >> strip_tac >>
  Cases_on `j.inst_opcode = SETFMP`
  >- (simp[] >> fs[EXISTS_MEM] >> metis_tac[]) >>
  disj2_tac >>
  `ptr_defs_ok P caller /\ ptr_defs_ok P callee` by
    (Cases_on `shape` >> fs[fn_ptr_ok_ptr_defs_ok]) >>
  qpat_x_assum `!j. MEM j (fn_insts g) ==> _`
    (drule_then strip_assume_tac)
  >- (irule (BETA_RULE inline_ptr_caller_instruction_at) >> qexistsl_tac [`caller`,`i`] >>
      fs[inline_ptr_instruction_map_def] >> metis_tac[])
  >- (irule (BETA_RULE inline_ptr_instruction_map_ok_at) >> qexistsl_tac [`callee`,`i`,`r`] >>
      `i.inst_opcode <> SETFMP` by
        (qpat_assum `inline_ptr_instruction_map r i j`
           (strip_assume_tac o REWRITE_RULE [inline_ptr_instruction_map_def]) >>
         qpat_assum `j.inst_opcode = i.inst_opcode` (rewrite_tac o single o SYM) >>
         first_assum ACCEPT_TAC) >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
      >- (rpt gen_tac >> disch_tac >>
          mp_tac (Q.SPEC `writes` (Q.INST [`rename` |-> `r`, `v` |-> `u`]
            inline_ptr_clone_write_separation)) >>
          pure_rewrite_tac[inline_ptr_param_origin_def] >> disch_then irule >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
          TRY (qx_gen_tac `root` >> strip_tac >>
               qpat_x_assum `!i ops v a. _ ==> ?s. _`
                 (qspecl_then [`i`,`ops`,`u`,`root`] mp_tac) >>
               impl_tac >- simp[] >> disch_then ACCEPT_TAC >> NO_TAC) >>
          metis_tac[]) >>
      simp[] >> rpt strip_tac >> metis_tac[])
  >- (irule (BETA_RULE inline_ptr_instruction_jmp_at) >> simp[])
  >- (irule (BETA_RULE inline_ptr_return_copy_at) >> simp[] >>
      qexistsl_tac [`caller`,`siteinst`] >> simp[] >> metis_tac[]) >>
  irule (BETA_RULE inline_ptr_parameter_binding_at) >> simp[]
  >- (qexistsl_tac [`callee`,`i`,`r`] >> simp[] >> metis_tac[]) >>
  qexistsl_tac [`callee`,`i`,`r`] >> simp[] >>
  `!u. EL (w2n idx) args = Var u /\ u IN fn_pv P caller ==> u IN fn_pv P g` by
    (gen_tac >> strip_tac >>
     `MEM (Var u) args` by metis_tac[EL_MEM] >>
     fs[decode_invoke_def, AllCaseEqs()] >>
     qpat_x_assum `!i v. MEM i (fn_insts caller) /\ _ ==> _ /\ _`
       (qspecl_then [`siteinst`,`u`] mp_tac) >> simp[]) >>
  metis_tac[]
QED

Theorem inline_splice_fn_ptr_from_closure_with_restore:
  !W.
  fn_ptr_ok P caller /\ fn_ptr_ok P callee /\
  (EXISTS (\i. i.inst_opcode = SETFMP) (fn_insts g) ==> pre_fmp_syntax_ok g) /\
  g.fn_forced_alloc_positions = caller.fn_forced_alloc_positions /\
  g.fn_name = caller.fn_name /\ (!u v. r u = r v ==> u = v) /\
  MEM siteinst (fn_insts caller) /\ siteinst.inst_opcode = INVOKE /\
  decode_invoke siteinst = SOME (callee.fn_name,args) /\
  (!k. k < LENGTH args ==> (k IN P callee.fn_name <=>
     ?u. EL k args = Var u /\ u IN fn_pv P caller)) /\
  (!k. k < LENGTH args /\ k IN W callee.fn_name ==>
       inline_ptr_single_root P caller (EL k args)) /\
  (!i ops v. MEM i (fn_insts callee) /\ mem_write_ops i = SOME ops /\
     ops.iao_ofst = Var v ==>
     inline_ptr_single_root P callee (Var v) /\ inline_param_reach_ok P W callee (Var v)) /\
  (!s k l. inline_ptr_param_origin P callee s k /\
    inline_ptr_param_origin P callee s l ==> k = l) /\
  (!s k. inline_ptr_param_origin P callee s k ==> r s NOTIN ptr_roots P g) /\
  (!i v. MEM i (fn_insts caller) /\ (MEM (Var v) i.inst_operands \/ MEM v i.inst_outputs) ==>
      (v IN fn_pv P g <=> v IN fn_pv P caller) /\
      (v IN alloca_roots g ==> v IN alloca_roots caller) /\
      (v IN pointer_derived_vars g (alloca_roots g) ==>
       v IN pointer_derived_vars caller (alloca_roots caller)) /\
      (v IN pointer_derived_vars g (ptr_roots P g DIFF alloca_roots g) ==>
       v IN pointer_derived_vars caller (ptr_roots P caller DIFF alloca_roots caller))) /\
  (!i v. MEM i (fn_insts caller) /\ MEM v i.inst_outputs /\
      v IN fn_obs g ==> v IN fn_obs caller) /\
  (!i v. MEM i (fn_insts callee) /\ MEM v i.inst_outputs /\
      r v IN fn_obs g ==> v IN fn_obs callee) /\
  (!i v. MEM i (fn_insts callee) /\ (MEM (Var v) i.inst_operands \/ MEM v i.inst_outputs) ==>
      (r v IN fn_pv P g <=> v IN fn_pv P callee) /\
      (r v IN alloca_roots g ==> v IN alloca_roots callee)) /\
  (!i ops v a. MEM i (fn_insts callee) /\ mem_write_ops i = SOME ops /\
      ops.iao_ofst = Var v /\ a IN ptr_roots P g /\
      r v IN pointer_derived_vars g {a} ==>
      ?s. s IN ptr_roots P callee /\ v IN pointer_derived_vars callee {s} /\
        (a = r s \/ ?k u. inline_ptr_param_origin P callee s k /\
               k < LENGTH args /\ EL k args = Var u /\
                     a IN ptr_roots P caller /\ u IN pointer_derived_vars caller {a})) /\
  (!j. MEM j (fn_insts g) ==>
     (?i. MEM i (fn_insts caller) /\ inline_ptr_instruction_map I i j) \/
     (?i. MEM i (fn_insts callee) /\ i.inst_opcode <> PARAM /\
          inline_ptr_instruction_map r i j) \/
     (j.inst_opcode = JMP /\ j.inst_outputs = [] /\ ?l. j.inst_operands = [Label l]) \/
     (j.inst_opcode = ASSIGN /\ (?op. j.inst_operands = [op]) /\
      (!v. MEM v j.inst_outputs ==> MEM v siteinst.inst_outputs)) \/
     (?i. MEM i (fn_insts callee) /\ j.inst_opcode = ASSIGN /\
          j.inst_outputs = MAP r i.inst_outputs /\
          (i.inst_opcode = RETPC_PARAM /\ j.inst_operands = [Lit 0w] \/
           i.inst_opcode = PARAM /\ ?idx. i.inst_operands = [Lit idx] /\
            w2n idx < LENGTH args /\ j.inst_operands = [EL (w2n idx) args]))) ==>
  fn_ptr_ok P g
Proof
  mp_tac (Q.INST [`shape` |-> `ShapeO1`] inline_splice_ptr_from_closure) >>
  simp[]
QED

Theorem inline_splice_fn_ptr_from_closure:
  !W.
  fn_ptr_ok P caller /\ fn_ptr_ok P callee /\
  EVERY (\i. i.inst_opcode <> SETFMP) (fn_insts caller) /\
  EVERY (\i. i.inst_opcode <> SETFMP) (fn_insts callee) /\
  g.fn_forced_alloc_positions = caller.fn_forced_alloc_positions /\
  g.fn_name = caller.fn_name /\ (!u v. r u = r v ==> u = v) /\
  MEM siteinst (fn_insts caller) /\ siteinst.inst_opcode = INVOKE /\
  decode_invoke siteinst = SOME (callee.fn_name,args) /\
  (!k. k < LENGTH args ==> (k IN P callee.fn_name <=>
     ?u. EL k args = Var u /\ u IN fn_pv P caller)) /\
  (!k. k < LENGTH args /\ k IN W callee.fn_name ==>
       inline_ptr_single_root P caller (EL k args)) /\
  (!i ops v. MEM i (fn_insts callee) /\ mem_write_ops i = SOME ops /\
     ops.iao_ofst = Var v ==>
     inline_ptr_single_root P callee (Var v) /\ inline_param_reach_ok P W callee (Var v)) /\
  (!s k l. inline_ptr_param_origin P callee s k /\
    inline_ptr_param_origin P callee s l ==> k = l) /\
  (!s k. inline_ptr_param_origin P callee s k ==> r s NOTIN ptr_roots P g) /\
  (!i v. MEM i (fn_insts caller) /\ (MEM (Var v) i.inst_operands \/ MEM v i.inst_outputs) ==>
      (v IN fn_pv P g <=> v IN fn_pv P caller) /\
      (v IN alloca_roots g ==> v IN alloca_roots caller) /\
      (v IN pointer_derived_vars g (alloca_roots g) ==>
       v IN pointer_derived_vars caller (alloca_roots caller)) /\
      (v IN pointer_derived_vars g (ptr_roots P g DIFF alloca_roots g) ==>
       v IN pointer_derived_vars caller (ptr_roots P caller DIFF alloca_roots caller))) /\
  (!i v. MEM i (fn_insts caller) /\ MEM v i.inst_outputs /\
      v IN fn_obs g ==> v IN fn_obs caller) /\
  (!i v. MEM i (fn_insts callee) /\ MEM v i.inst_outputs /\
      r v IN fn_obs g ==> v IN fn_obs callee) /\
  (!i v. MEM i (fn_insts callee) /\ (MEM (Var v) i.inst_operands \/ MEM v i.inst_outputs) ==>
      (r v IN fn_pv P g <=> v IN fn_pv P callee) /\
      (r v IN alloca_roots g ==> v IN alloca_roots callee)) /\
  (!i ops v a. MEM i (fn_insts callee) /\ mem_write_ops i = SOME ops /\
      ops.iao_ofst = Var v /\ a IN ptr_roots P g /\
      r v IN pointer_derived_vars g {a} ==>
      ?s. s IN ptr_roots P callee /\ v IN pointer_derived_vars callee {s} /\
        (a = r s \/ ?k u. inline_ptr_param_origin P callee s k /\
               k < LENGTH args /\ EL k args = Var u /\
                     a IN ptr_roots P caller /\ u IN pointer_derived_vars caller {a})) /\
  (!j. MEM j (fn_insts g) ==>
     (?i. MEM i (fn_insts caller) /\ inline_ptr_instruction_map I i j) \/
     (?i. MEM i (fn_insts callee) /\ i.inst_opcode <> PARAM /\
          inline_ptr_instruction_map r i j) \/
     (j.inst_opcode = JMP /\ j.inst_outputs = [] /\ ?l. j.inst_operands = [Label l]) \/
     (j.inst_opcode = ASSIGN /\ (?op. j.inst_operands = [op]) /\
      (!v. MEM v j.inst_outputs ==> MEM v siteinst.inst_outputs)) \/
     (?i. MEM i (fn_insts callee) /\ j.inst_opcode = ASSIGN /\
          j.inst_outputs = MAP r i.inst_outputs /\
          (i.inst_opcode = RETPC_PARAM /\ j.inst_operands = [Lit 0w] \/
           i.inst_opcode = PARAM /\ ?idx. i.inst_operands = [Lit idx] /\
            w2n idx < LENGTH args /\ j.inst_operands = [EL (w2n idx) args]))) ==>
  fn_ptr_ok P g
Proof
  qx_gen_tac `writes` >> pure_rewrite_tac[inline_ptr_param_origin_def] >> strip_tac >>
  `fn_ptr_ok P g /\ EVERY (\i. i.inst_opcode <> SETFMP) (fn_insts g)` suffices_by simp[] >>
  simp[Once inline_fn_ptr_instruction] >>
  conj_tac >- fs[fn_ptr_ok_def] >>
  qx_gen_tac `j` >> strip_tac >>
  qpat_x_assum `!j. MEM j (fn_insts g) ==> _`
    (drule_then strip_assume_tac)
  >- (irule inline_ptr_caller_instruction >> qexistsl_tac [`caller`,`i`] >>
      simp[] >> metis_tac[])
  >- (irule inline_ptr_instruction_map_ok >> qexistsl_tac [`callee`,`i`,`r`] >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
      >- (rpt gen_tac >> disch_tac >>
          mp_tac (Q.SPEC `writes` (Q.INST [`rename` |-> `r`, `v` |-> `u`]
            inline_ptr_clone_write_separation)) >>
          pure_rewrite_tac[inline_ptr_param_origin_def] >> disch_then irule >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
          TRY (qx_gen_tac `root` >> strip_tac >>
               qpat_x_assum `!i ops v a. _ ==> ?s. _`
                 (qspecl_then [`i`,`ops`,`u`,`root`] mp_tac) >>
               impl_tac >- simp[] >> disch_then ACCEPT_TAC >> NO_TAC) >>
          metis_tac[]) >>
      simp[] >> rpt strip_tac >> metis_tac[])
  >- (irule inline_ptr_instruction_jmp >> simp[])
  >- (irule inline_ptr_return_copy >> simp[] >>
      qexistsl_tac [`caller`,`siteinst`] >> simp[] >> metis_tac[]) >>
  irule inline_ptr_parameter_binding >> simp[]
  >- (qexistsl_tac [`callee`,`i`,`r`] >> simp[] >> metis_tac[]) >>
  qexistsl_tac [`callee`,`i`,`r`] >> simp[] >>
  `!u. EL (w2n idx) args = Var u /\ u IN fn_pv P caller ==> u IN fn_pv P g` by
    (gen_tac >> strip_tac >>
     `MEM (Var u) args` by metis_tac[EL_MEM] >>
     fs[decode_invoke_def, AllCaseEqs()] >>
     qpat_x_assum `!i v. MEM i (fn_insts caller) /\ _ ==> _ /\ _`
       (qspecl_then [`siteinst`,`u`] mp_tac) >> simp[]) >>
  metis_tac[]
QED

Theorem inline_pruned_name[local,simp]:
  (reachable_fn fn).fn_name = fn.fn_name
Proof
  simp[reachable_fn_def]
QED

Theorem inline_ptr_definition[local]:
  ptr_defs_ok P fn /\ MEM inst (fn_insts fn) /\
  MEM v inst.inst_outputs /\ v IN fn_pv P fn /\ v IN fn_obs fn ==>
  inst.inst_opcode = ALLOCA \/
  ((inst.inst_opcode = DALLOCA \/
    (inst.inst_opcode = PARAM /\
     ?idx. inst.inst_operands = [Lit idx] /\ w2n idx IN P fn.fn_name)) /\
   v NOTIN alloca_roots fn) \/
  (is_pointer_preserving_op inst.inst_opcode /\
   ?u. MEM (Var u) inst.inst_operands /\ u IN fn_pv P fn)
Proof
  simp[ptr_defs_ok_def] >> metis_tac[]
QED

Theorem inline_ptr_phi_operand[local]:
  ptr_defs_ok P fn /\ phi_ptr_ok P fn /\ MEM inst (fn_insts fn) /\
  MEM v inst.inst_outputs /\ v IN fn_pv P fn /\ v IN fn_obs fn /\
  inst.inst_opcode = PHI /\ MEM (Var u) inst.inst_operands ==>
  u IN fn_pv P fn
Proof
  strip_tac >> drule_all inline_ptr_definition >> simp[] >> strip_tac >>
  qpat_x_assum `phi_ptr_ok _ _` mp_tac >>
  simp[phi_ptr_ok_def] >>
  gvs[fn_insts_def, MEM_fn_insts_blocks_iff, fn_pv_def] >> metis_tac[]
QED

Theorem inline_pruned_output_cases[local]:
  fn_inst_wf fn /\ ptr_defs_ok P fn /\ phi_ptr_ok P fn /\
  MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label /\
  MEM inst bb.bb_instructions /\ MEM v inst.inst_outputs /\ v IN fn_obs fn /\ v IN fn_pv P fn ==>
  v IN ptr_roots P (reachable_fn fn) \/
  (inst.inst_opcode <> PHI /\ is_pointer_preserving_op inst.inst_opcode /\
   ?u. MEM (Var u) inst.inst_operands /\ u IN fn_pv P fn) \/
  (inst.inst_opcode = PHI /\
   !u. MEM (Var u) inst.inst_operands ==> u IN fn_pv P fn)
Proof
  strip_tac >>
  `MEM inst (fn_insts fn)` by metis_tac[fn_insts_def, MEM_fn_insts_blocks_iff] >>
  Cases_on `inst.inst_opcode = PHI`
  >- (simp[] >> metis_tac[inline_ptr_phi_operand]) >>
  drule_all inline_ptr_definition >> strip_tac >> simp[] >>
  metis_tac[reachable_seed_from_inst]
QED

Theorem inline_pruned_path_endpoint[local]:
  is_fn_path fn path /\ path <> [] /\ fn_entry_label fn = SOME (HD path) ==>
  fn_reachable fn (LAST path)
Proof
  strip_tac >> irule functionInlinerSiteShapeTheory.inline_retpc_entry_path_reachable >>
  qexists_tac `path` >> simp[functionInlinerSiteShapeTheory.inline_da_entry_path_def]
QED

(* Select a definition at an earlier instruction on the chosen execution
   path, or (for PHIs) move to the end of the actual predecessor. This
   decreases one of the two indices even in the presence of CFG cycles. *)

Theorem inline_pruned_output_on_path[local]:
  wf_function fn /\ fn_inst_wf fn /\ ptr_defs_ok P fn /\ phi_ptr_ok P fn /\
  fn_defs_reach_uses fn /\ fn_phis_cover_preds fn /\ first_block_no_phi fn ==>
  !n j path bb v.
    LENGTH path = n /\ is_fn_path fn path /\ path <> [] /\
    fn_entry_label fn = SOME (HD path) /\ LAST path = bb.bb_label /\
    MEM bb fn.fn_blocks /\ j < LENGTH bb.bb_instructions /\
    MEM v (EL j bb.bb_instructions).inst_outputs /\
    v IN fn_pv P fn /\ v IN fn_obs (reachable_fn fn) ==>
    v IN fn_pv P (reachable_fn fn)
Proof
  strip_tac >> ho_match_mp_tac functionInlinerSiteShapeTheory.inline_path_writer_induct >>
  map_every qx_gen_tac [`n`, `j`] >> strip_tac >> rpt strip_tac >>
  `MEM (EL j bb.bb_instructions) bb.bb_instructions` by simp[EL_MEM] >>
  `fn_reachable fn bb.bb_label` by metis_tac[inline_pruned_path_endpoint] >>
  `v IN fn_obs fn` by metis_tac[reachable_observation, IN_DEF] >>
  drule_all inline_pruned_output_cases >> strip_tac
  >- metis_tac[ptr_roots_subset_fn_pv, SUBSET_DEF]
  >- (`u IN fn_obs (reachable_fn fn)` by
        (irule reachable_observed_operand >>
         qexistsl [`bb`, `EL j bb.bb_instructions`, `v`] >>
         simp[reachable_inst_fields]) >>
      `inline_da_entry_path fn path bb.bb_label` by
        simp[functionInlinerSiteShapeTheory.inline_da_entry_path_def] >>
      drule_all functionInlinerSiteShapeTheory.inline_da_source_use >> strip_tac
      >- (drule_all functionInlinerSiteShapeTheory.inline_retpc_past_writer >>
          simp[functionInlinerSiteShapeTheory.inline_da_entry_path_def] >> strip_tac >>
          rename1 `MEM u (EL di db.bb_instructions).inst_outputs` >>
          `u IN fn_pv P (reachable_fn fn)` by
            (qpat_x_assum `!m. m < n ==> _`
               (qspec_then `LENGTH pre` mp_tac) >>
             impl_tac >- decide_tac >>
             disch_then (qspecl_then [`di`, `pre`, `db`, `u`] mp_tac) >> simp[]) >>
          irule reachable_ptr_propagate >> metis_tac[reachable_inst_fields]) >>
      fs[functionInlinerSiteShapeTheory.inline_da_local_def] >>
      `u IN fn_pv P (reachable_fn fn)` by
        (qpat_x_assum `!m. m < j ==> _` (qspec_then `i` mp_tac) >> simp[] >>
         disch_then (qspecl_then [`path`, `bb`, `u`] mp_tac) >> simp[]) >>
      irule reachable_ptr_propagate >> metis_tac[reachable_inst_fields]) >>
  qpat_x_assum `!m. m < n ==> _` (mk_asm "outer") >>
  qpat_x_assum `!m. m < j ==> _` kall_tac >>
  Cases_on `path` using SNOC_CASES >- gvs[] >>
  rename1 `SNOC last prefix` >> Cases_on `prefix = []`
  >- (gvs[] >> metis_tac[reachable_entry_nonphi]) >>
  `!xs. HD (prefix ++ xs) = HD prefix` by (Cases_on `prefix` >> gvs[]) >>
  gvs[SNOC_APPEND] >>
  drule_all mssa_phi_earlier_def >> strip_tac >>
  `u IN fn_pv P fn` by metis_tac[cfgNormBaseTheory.phi_pairs_mem_var] >>
  drule_all mssa_path_last_edge >> strip_tac >>
  `MEM (LAST prefix) (reachable_preds fn bb.bb_label)` by
    simp[reachable_pred_membership, inline_pruned_path_endpoint] >>
  `phi_well_formed (EL j bb.bb_instructions).inst_operands` by
    (fs[fn_inst_wf_def] >> metis_tac[cfgNormBaseTheory.inst_wf_phi_well_formed]) >>
  `MEM (Var u) (reachable_inst fn bb.bb_label (EL j bb.bb_instructions)).inst_operands` by
    (simp[reachable_phi_operand] >> metis_tac[]) >>
  `u IN fn_obs (reachable_fn fn)` by metis_tac[reachable_observed_operand] >>
  `u IN fn_pv P (reachable_fn fn)` by
    (asm "outer" (qspec_then `LENGTH pre` mp_tac) >>
     impl_tac >- gvs[] >>
     disch_then (qspecl_then [`di`, `pre`, `db`, `u`] mp_tac) >> simp[]) >>
  irule reachable_ptr_propagate >> simp[] >>
  qexistsl_tac [`bb`, `EL j bb.bb_instructions`, `u`] >>
  simp[is_pointer_preserving_op_def, reachable_phi_operand] >> metis_tac[]
QED

Theorem inline_pruned_pv_available[local]:
  wf_function fn /\ fn_inst_wf fn /\ ptr_defs_ok P fn /\ phi_ptr_ok P fn /\
  fn_defs_reach_uses fn /\ fn_phis_cover_preds fn /\ first_block_no_phi fn /\
  MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label /\
  def_on_all_paths fn bb point v /\ v IN fn_pv P fn /\ v IN fn_obs (reachable_fn fn) ==>
  v IN fn_pv P (reachable_fn fn)
Proof
  strip_tac >> qpat_x_assum `fn_reachable _ _` mp_tac >>
  simp[fn_reachable_def] >> strip_tac >>
  drule rtc_to_fn_path >> strip_tac >>
  `fn_entry_label fn = SOME (HD path)` by simp[] >>
  drule_all mssa_def_on_path >> strip_tac
  >- (irule inline_pruned_output_on_path >> simp[] >>
      qexistsl_tac [`db`, `di`, `pre`] >> simp[]) >>
  irule inline_pruned_output_on_path >> simp[] >>
  qexistsl_tac [`bb`, `i`, `path`] >> simp[]
QED

Theorem inline_pruned_operand_pv[local]:
  wf_function fn /\ fn_inst_wf fn /\ ptr_defs_ok P fn /\ phi_ptr_ok P fn /\
  fn_defs_reach_uses fn /\ fn_phis_cover_preds fn /\ first_block_no_phi fn /\
  MEM inst (fn_insts (reachable_fn fn)) /\
  MEM (Var v) inst.inst_operands /\ v IN fn_pv P fn /\ v IN fn_obs (reachable_fn fn) ==>
  v IN fn_pv P (reachable_fn fn)
Proof
  simp[MEM_reachable_fn_insts, PULL_EXISTS] >> rpt strip_tac >> gvs[] >>
  Cases_on `i.inst_opcode = PHI`
  >- (`phi_well_formed i.inst_operands` by
        (fs[fn_inst_wf_def] >> metis_tac[cfgNormBaseTheory.inst_wf_phi_well_formed]) >>
      fs[reachable_phi_operand, reachable_preds_def, MEM_FILTER, MEM_MAP] >>
      rename1 `_ = pred_bb.bb_label` >>
      irule inline_pruned_pv_available >> simp[] >>
      qexistsl_tac [`pred_bb`, `NONE`] >> simp[] >>
      qpat_x_assum `fn_defs_reach_uses fn`
        (qspecl_then [`bb`, `i`] mp_tac o REWRITE_RULE [fn_defs_reach_uses_def]) >>
      simp[] >> metis_tac[]) >>
  gvs[reachable_inst_fields] >> irule inline_pruned_pv_available >> simp[] >>
  qexistsl_tac [`bb`, `SOME i`] >> simp[] >>
  qpat_x_assum `fn_defs_reach_uses fn` mp_tac >>
  simp[fn_defs_reach_uses_def] >> metis_tac[]
QED

Theorem inline_pruned_phi_keeps_input[local]:
  wf_function fn /\ fn_inst_wf fn /\ fn_phis_cover_preds fn /\
  first_block_no_phi fn /\ MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions /\
  fn_reachable fn bb.bb_label /\ i.inst_opcode = PHI ==>
  ?u. MEM (Var u) (reachable_inst fn bb.bb_label i).inst_operands
Proof
  strip_tac >>
  `phi_well_formed i.inst_operands` by
    (fs[fn_inst_wf_def] >> metis_tac[cfgNormBaseTheory.inst_wf_phi_well_formed]) >>
  simp[reachable_phi_operand] >>
  qpat_x_assum `fn_reachable _ _` mp_tac >> simp[fn_reachable_def] >>
  strip_tac >> drule rtc_to_fn_path >> strip_tac >>
  Cases_on `path` using SNOC_CASES >- gvs[] >>
  rename1 `SNOC last prefix` >> Cases_on `prefix = []`
  >- (gvs[] >> metis_tac[reachable_entry_nonphi]) >>
  gvs[SNOC_APPEND] >> drule_all mssa_path_last_edge >> strip_tac >>
  `HD (prefix ++ [bb.bb_label]) = HD prefix` by (Cases_on `prefix` >> gvs[]) >>
  `fn_reachable fn (LAST prefix)` by metis_tac[inline_pruned_path_endpoint] >>
  `MEM (LAST prefix) (reachable_preds fn bb.bb_label)` by
    simp[reachable_pred_membership] >>
  fs[fn_phis_cover_preds_def] >> metis_tac[]
QED

Theorem inline_pruned_nonalloca_roots[local]:
  ptr_defs_ok P fn ==>
  ((ptr_roots P (reachable_fn fn) DIFF alloca_roots (reachable_fn fn)) INTER
   fn_obs fn) SUBSET ptr_roots P fn DIFF alloca_roots fn
Proof
  strip_tac >> simp[SUBSET_DEF] >> gen_tac >> strip_tac >>
  `x IN ptr_roots P fn` by metis_tac[reachable_ptr_root_subsets, SUBSET_DEF] >>
  simp[] >>
  qpat_x_assum `x IN ptr_roots P (reachable_fn fn)` mp_tac >>
  simp[ptr_roots_def] >> strip_tac >>
  `MEM inst (fn_insts fn)` by (irule reachable_fn_insts_nonphi >> simp[]) >>
  `MEM x inst.inst_outputs` by gvs[inst_output_def, AllCaseEqs()] >>
  `x IN fn_pv P fn` by metis_tac[ptr_roots_subset_fn_pv, SUBSET_DEF] >>
  drule_all inline_ptr_definition >> simp[is_pointer_preserving_op_def]
QED

Theorem inline_pruned_inst_ids_distinct[local]:
  fn_inst_ids_distinct fn ==> fn_inst_ids_distinct (reachable_fn fn)
Proof
  `!l i. (reachable_inst fn l i).inst_id = i.inst_id` by
    rw[reachable_inst_def] >>
  simp[fn_inst_ids_distinct_def, reachable_fn_def, MAP_MAP_o, combinTheory.o_DEF] >>
  qspec_tac (`fn.fn_blocks`, `blocks`) >> Induct >> rw[FILTER] >>
  fs[ALL_DISTINCT_APPEND, MEM_FLAT, MEM_MAP, MEM_FILTER] >> metis_tac[]
QED

Theorem inline_pruned_restore_def_reachable[local]:
  fn_defs_reach_uses fn /\ MEM bb fn.fn_blocks /\
  fn_reachable fn bb.bb_label /\ MEM i bb.bb_instructions /\
  i.inst_opcode <> PHI /\ MEM (Var v) i.inst_operands /\
  FILTER (\d. MEM v d.inst_outputs) (fn_insts fn) = [alloc] /\
  alloc.inst_opcode = DALLOCA ==>
  MEM alloc (fn_insts (reachable_fn fn))
Proof
  strip_tac >>
  `def_on_all_paths fn bb (SOME i) v` by metis_tac[fn_defs_reach_uses_def] >>
  `!di db. MEM db fn.fn_blocks /\ MEM di db.bb_instructions /\
     MEM v di.inst_outputs ==> di = alloc` by
    (rpt strip_tac >>
     `MEM di (fn_insts fn)` by metis_tac[fn_insts_def, MEM_fn_insts_blocks_iff] >>
     qpat_x_assum `FILTER _ (fn_insts fn) = [alloc]`
       (mp_tac o Q.AP_TERM `MEM di`) >> simp[MEM_FILTER]) >>
  qpat_x_assum `fn_reachable fn bb.bb_label` mp_tac >>
  simp[fn_reachable_def] >> strip_tac >> drule rtc_to_fn_path >> strip_tac >>
  `fn_entry_label fn = SOME (HD path)` by simp[] >>
  drule_all mssa_def_on_path >> strip_tac
  >- (`fn_reachable fn db.bb_label` by
        metis_tac[inline_pruned_path_endpoint] >>
      `EL di db.bb_instructions = alloc` by metis_tac[EL_MEM] >>
      irule reachable_fn_mem_inst >> simp[] >> qexists_tac `db` >> simp[] >> metis_tac[EL_MEM]) >>
  rename1 `k < LENGTH bb.bb_instructions` >>
  `EL k bb.bb_instructions = alloc` by metis_tac[EL_MEM] >>
  irule reachable_fn_mem_inst >> simp[] >> qexists_tac `bb` >>
  simp[fn_reachable_def] >> metis_tac[EL_MEM]
QED

Theorem inline_pruned_pre_fmp_syntax_ok:
  wf_function fn /\ fn_defs_reach_uses fn /\ pre_fmp_syntax_ok fn ==>
  pre_fmp_syntax_ok (reachable_fn fn)
Proof
  strip_tac >> irule pre_fmp_syntax_ok_intro >> rpt strip_tac >>
  qpat_assum `MEM i (fn_insts (reachable_fn fn))`
    (strip_assume_tac o REWRITE_RULE [MEM_reachable_fn_insts]) >>
  rename1 `MEM src bb.bb_instructions` >>
  `MEM src (fn_insts fn)` by metis_tac[fn_insts_def, MEM_fn_insts_blocks_iff] >>
  `src.inst_opcode = SETFMP` by
    metis_tac[reachable_inst_fields, pre_fmp_syntax_ok_opcode] >>
  `i = src` by gvs[reachable_inst_def] >>
  drule_all pre_fmp_syntax_ok_restore >> strip_tac >> simp[] >>
  qexists_tac `alloc` >> simp[] >>
  `MEM alloc (fn_insts (reachable_fn fn))` by
    (irule inline_pruned_restore_def_reachable >> simp[] >>
     qexistsl_tac [`bb`, `src`, `v`] >> simp[]) >>
  `set (FILTER (\d. MEM v d.inst_outputs) (fn_insts (reachable_fn fn))) = {alloc}` by
    (simp[EXTENSION, MEM_FILTER] >> qx_gen_tac `d` >> eq_tac >> strip_tac
     >- (drule reachable_fn_insts_mem >> strip_tac >>
         rename1 `MEM sd (fn_insts fn)` >>
         qpat_x_assum `FILTER _ (fn_insts fn) = [alloc]`
           (mp_tac o Q.AP_TERM `MEM sd`) >>
         simp[MEM_FILTER] >> disch_tac >>
         `MEM v sd.inst_outputs` by metis_tac[reachable_inst_fields] >>
         `sd = alloc` by metis_tac[] >>
         gvs[reachable_inst_def]) >>
     gvs[]) >>
  `ALL_DISTINCT (fn_insts (reachable_fn fn))` by
    metis_tac[wf_function_def, inline_pruned_inst_ids_distinct,
              fn_inst_ids_distinct_all_distinct, ALL_DISTINCT_MAP] >>
  qspecl_then [`FILTER (\d. MEM v d.inst_outputs) (fn_insts (reachable_fn fn))`,
               `alloc`] mp_tac LIST_TO_SET_SING >>
  asm_simp_tac (srw_ss()) [FILTER_ALL_DISTINCT]
QED

Theorem inline_pruned_affine[local]:
  affine_pointer_ops fn (ptr_roots P fn) ==> affine_pointer_ops (reachable_fn fn) (ptr_roots P (reachable_fn fn))
Proof
  simp[affine_pointer_ops_def, GSYM fn_pv_def] >> rpt strip_tac >>
  `MEM inst (fn_insts (reachable_fn fn))` by
    metis_tac[fn_insts_def, MEM_fn_insts_blocks_iff] >>
  `MEM inst (fn_insts fn)` by (irule reachable_fn_insts_nonphi >> simp[]) >>
  fs[affine_pointer_ops_def, GSYM fn_pv_def, fn_insts_def,
     MEM_fn_insts_blocks_iff] >>
  metis_tac[reachable_pv_subset, SUBSET_DEF]
QED

Theorem inline_pruned_phi_rows[local]:
  phi_ptr_ok P fn /\
  (!i v. MEM i (fn_insts (reachable_fn fn)) /\ MEM (Var v) i.inst_operands /\
       v IN fn_obs (reachable_fn fn) ==>
       (v IN fn_pv P (reachable_fn fn) <=> v IN fn_pv P fn)) ==>
  phi_ptr_ok P (reachable_fn fn)
Proof
  simp[phi_ptr_ok_def] >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  `MEM inst (fn_insts (reachable_fn fn))` by
    metis_tac[fn_insts_def, MEM_fn_insts_blocks_iff] >>
  drule reachable_fn_insts_mem >> strip_tac >> gvs[] >>
  rename1 `MEM i (fn_insts fn)` >>
  `i.inst_opcode = PHI /\ MEM (Var v) i.inst_operands /\ v IN fn_pv P fn`
    by metis_tac[reachable_inst_fields, reachable_pv_subset, SUBSET_DEF] >>
  qpat_x_assum `!bb inst. MEM bb fn.fn_blocks /\ _ ==> _` mp_tac >>
  `?src. MEM src fn.fn_blocks /\ MEM i src.bb_instructions` by
    metis_tac[fn_insts_def, MEM_fn_insts_blocks_iff] >>
  disch_then (qspecl_then [`src`, `i`] mp_tac) >> simp[] >>
  impl_tac >- metis_tac[] >> strip_tac >>
  conj_tac >- metis_tac[reachable_inst_fields] >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  `w IN fn_obs fn` by metis_tac[reachable_observation, IN_DEF] >>
  `MEM w i.inst_outputs` by metis_tac[reachable_inst_fields] >>
  metis_tac[fn_obs_output_operand, reachable_inst_fields]
QED

Theorem inline_write_offset_operand[local]:
  mem_write_ops i = SOME ops ==>
  MEM ops.iao_ofst i.inst_operands /\ i.inst_opcode <> ASSIGN /\
  i.inst_opcode <> JMP /\ i.inst_opcode <> PHI
Proof
  strip_tac >>
  `OPTREL (\a b. a.iao_ofst = I b.iao_ofst /\ MEM b.iao_ofst i.inst_operands)
          (mem_write_ops i) (mem_write_ops i)` by
    (irule mssa_write_offset_map >> simp[MAP_ID]) >>
  gvs[] >> CCONTR_TAC >> gvs[memLocDefsTheory.mem_write_ops_def]
QED

Theorem inline_pruned_nonalloca_derived[local]:
  ptr_defs_ok P fn ==>
  pointer_derived_vars (reachable_fn fn)
      (ptr_roots P (reachable_fn fn) DIFF alloca_roots (reachable_fn fn)) SUBSET
  {v | v IN fn_obs (reachable_fn fn) ==>
       v IN pointer_derived_vars fn (ptr_roots P fn DIFF alloca_roots fn)}
Proof
  strip_tac >> irule mssa_derived_least >>
  simp[mssa_nonalloca_roots_finite, SUBSET_DEF] >> conj_tac
  >- (rpt strip_tac >>
      `u IN fn_obs (reachable_fn fn)` by metis_tac[fn_obs_output_operand] >>
      drule reachable_fn_insts_mem >> strip_tac >>
      irule pointer_derived_vars_forward >>
      simp[mssa_nonalloca_roots_finite] >> metis_tac[reachable_inst_fields]) >>
  rpt strip_tac >>
  `x IN fn_obs fn` by metis_tac[reachable_observation, IN_DEF] >>
  `x IN ptr_roots P fn DIFF alloca_roots fn` by
    metis_tac[inline_pruned_nonalloca_roots, SUBSET_DEF, IN_INTER, IN_DIFF] >>
  irule mssa_derived_initial >> simp[mssa_nonalloca_roots_finite]
QED

Theorem inline_pruned_writes[local]:
  ptr_defs_ok P fn /\
  (!i ops v. MEM i (fn_insts fn) /\ mem_write_ops i = SOME ops /\ ops.iao_ofst = Var v ==>
    ~(v IN pointer_derived_vars fn (alloca_roots fn) /\
      v IN pointer_derived_vars fn (ptr_roots P fn DIFF alloca_roots fn))) /\
  MEM i (fn_insts (reachable_fn fn)) /\
  mem_write_ops i = SOME ops /\ ops.iao_ofst = Var v ==>
  ~(v IN pointer_derived_vars (reachable_fn fn) (alloca_roots (reachable_fn fn)) /\
    v IN pointer_derived_vars (reachable_fn fn)
          (ptr_roots P (reachable_fn fn) DIFF alloca_roots (reachable_fn fn)))
Proof
  strip_tac >>
  `MEM i (fn_insts fn)` by
    (irule reachable_fn_insts_nonphi >> simp[] >> strip_tac >> gvs[memLocDefsTheory.mem_write_ops_def]) >>
  `pointer_derived_vars (reachable_fn fn) (alloca_roots (reachable_fn fn)) SUBSET
     pointer_derived_vars fn (alloca_roots fn)` by
    (irule reachable_pointer_derived_subset >> simp[FINITE_alloca_roots, reachable_ptr_root_subsets]) >>
  `v IN fn_obs (reachable_fn fn)` by
    (drule inline_write_offset_operand >> simp[] >> strip_tac >>
     simp[IN_DEF] >> irule (CONJUNCT1 fn_obs_rules) >> qexists `i` >> simp[]) >>
  drule inline_pruned_nonalloca_derived >> strip_tac >>
  fs[SUBSET_DEF] >> metis_tac[]
QED

Theorem inline_pruned_pointer_output[local]:
  wf_function fn /\ fn_inst_wf fn /\ ptr_defs_ok P fn /\ phi_ptr_ok P fn /\
  fn_phis_cover_preds fn /\ first_block_no_phi fn /\
  (!i v. MEM i (fn_insts (reachable_fn fn)) /\ MEM (Var v) i.inst_operands /\
       v IN fn_obs (reachable_fn fn) ==>
       (v IN fn_pv P (reachable_fn fn) <=> v IN fn_pv P fn)) /\
  MEM inst (fn_insts (reachable_fn fn)) /\
  MEM v inst.inst_outputs /\ v IN fn_pv P (reachable_fn fn) /\
  v IN fn_obs (reachable_fn fn) ==>
  inst.inst_opcode = ALLOCA \/
  ((inst.inst_opcode = DALLOCA \/
    (inst.inst_opcode = PARAM /\
     ?idx. inst.inst_operands = [Lit idx] /\ w2n idx IN P fn.fn_name)) /\
   v NOTIN alloca_roots (reachable_fn fn)) \/
  (is_pointer_preserving_op inst.inst_opcode /\
   ?u. MEM (Var u) inst.inst_operands /\ u IN fn_pv P (reachable_fn fn))
Proof
  strip_tac >>
  qpat_assum `MEM inst (fn_insts (reachable_fn fn))`
    (strip_assume_tac o REWRITE_RULE [MEM_reachable_fn_insts]) >>
  `MEM i (fn_insts fn)` by metis_tac[fn_insts_def, MEM_fn_insts_blocks_iff] >>
  `MEM v i.inst_outputs /\ v IN fn_pv P fn` by
    metis_tac[reachable_inst_fields, reachable_pv_subset, SUBSET_DEF] >>
  `v IN fn_obs fn` by metis_tac[reachable_observation, IN_DEF] >>
  `!u. MEM (Var u) (reachable_inst fn bb.bb_label i).inst_operands ==>
       u IN fn_obs (reachable_fn fn)` by
    (rpt strip_tac >> irule fn_obs_output_operand >>
     qexistsl [`inst`, `v`] >> metis_tac[]) >>
  Cases_on `i.inst_opcode = PHI`
  >- (drule_all inline_pruned_phi_keeps_input >> strip_tac >>
      `MEM (Var u) i.inst_operands` by metis_tac[reachable_inst_fields] >>
      `u IN fn_pv P fn` by metis_tac[inline_ptr_phi_operand] >>
      simp[reachable_inst_fields, is_pointer_preserving_op_def] >> metis_tac[]) >>
  gvs[reachable_inst_fields] >>
  drule_all inline_ptr_definition >> strip_tac >> simp[] >>
  metis_tac[reachable_ptr_root_subsets, SUBSET_DEF]
QED

Theorem inline_ptr_reachable_from_defs:
  wf_function fn /\ fn_inst_wf fn /\ first_block_no_phi fn /\
  fn_phis_cover_preds fn /\ fn_defs_reach_uses fn /\ fn_ptr_ok P fn ==>
  fn_ptr_ok P (reachable_fn fn)
Proof
  strip_tac >>
  `ptr_defs_ok P fn /\ phi_ptr_ok P fn /\ affine_pointer_ops fn (ptr_roots P fn)` by
    fs[fn_ptr_ok_def, ptr_defs_ok_def] >>
  `!i v. MEM i (fn_insts (reachable_fn fn)) /\ MEM (Var v) i.inst_operands /\
       v IN fn_obs (reachable_fn fn) ==>
       (v IN fn_pv P (reachable_fn fn) <=> v IN fn_pv P fn)` by
    metis_tac[reachable_pv_subset, SUBSET_DEF, inline_pruned_operand_pv] >>
  simp[Once fn_ptr_ok_def] >>
  conj_tac >- fs[fn_ptr_ok_def, reachable_fn_def] >>
  conj_tac
  >- (rpt strip_tac >> Cases_on `inst.inst_opcode = SETFMP`
      >- (`MEM inst (fn_insts fn)` by (irule reachable_fn_insts_nonphi >> simp[]) >>
          qpat_assum `fn_ptr_ok P fn` (strip_assume_tac o REWRITE_RULE [fn_ptr_ok_def]) >>
          `pre_fmp_syntax_ok fn` by metis_tac[] >>
          simp[] >> irule inline_pruned_pre_fmp_syntax_ok >> simp[]) >>
      Cases_on `inst.inst_opcode = PHI \/ inst.inst_opcode = ASSIGN`
      >- gvs[ptr_use_ok_def, is_pointer_preserving_op_def] >>
      `!v. MEM (Var v) inst.inst_operands ==> v IN fn_obs (reachable_fn fn)` by
        (rpt strip_tac >> SIMP_TAC bool_ss [IN_DEF] >>
         irule (CONJUNCT1 fn_obs_rules) >> qexists `inst` >> gvs[]) >>
      `MEM inst (fn_insts fn)` by metis_tac[reachable_fn_insts_nonphi] >>
      drule_all fn_ptr_ok_non_setfmp >> strip_tac >> asm_rewrite_tac[] >>
      conj_tac >- metis_tac[] >> conj_tac >- metis_tac[] >>
      metis_tac[ptr_use_ok_cong]) >>
  simp[inline_pruned_affine] >>
  conj_tac >- (irule inline_pruned_phi_rows >> simp[] >> first_assum ACCEPT_TAC) >>
  conj_tac >- (fs[fn_ptr_ok_def] >> metis_tac[inline_pruned_writes]) >>
  rpt strip_tac >> irule inline_pruned_pointer_output >> simp[] >>
  first_assum ACCEPT_TAC
QED

Theorem inline_o2_ptr_reachable_from_defs:
  wf_function fn /\ fn_inst_wf fn /\ first_block_no_phi fn /\
  fn_phis_cover_preds fn /\ fn_defs_reach_uses fn /\ o2_ptr_ok P fn /\ ptr_defs_ok P fn ==>
  o2_ptr_ok P (reachable_fn fn) /\ ptr_defs_ok P (reachable_fn fn)
Proof
  strip_tac >>
  `phi_ptr_ok P fn /\ affine_pointer_ops fn (ptr_roots P fn)` by fs[o2_ptr_ok_def] >>
  `!i v. MEM i (fn_insts (reachable_fn fn)) /\ MEM (Var v) i.inst_operands /\
       v IN fn_obs (reachable_fn fn) ==>
       (v IN fn_pv P (reachable_fn fn) <=> v IN fn_pv P fn)` by
    metis_tac[reachable_pv_subset, SUBSET_DEF, inline_pruned_operand_pv] >>
  conj_tac
  >- (simp[Once o2_ptr_ok_def] >>
      conj_tac >- fs[o2_ptr_ok_def, reachable_fn_def] >>
      conj_tac
      >- (gen_tac >> disch_tac >> conj_tac
          >- (Cases_on `inst.inst_opcode = BUMP` >> simp[] >>
              `MEM inst (fn_insts fn)` by (irule reachable_fn_insts_nonphi >> simp[]) >>
              fs[o2_ptr_ok_def] >> metis_tac[]) >>
          Cases_on `inst.inst_opcode = SETFMP`
          >- (`MEM inst (fn_insts fn)` by (irule reachable_fn_insts_nonphi >> simp[]) >>
              qpat_x_assum `o2_ptr_ok P fn` (strip_assume_tac o REWRITE_RULE [o2_ptr_ok_def]) >>
              `pre_fmp_syntax_ok fn` by metis_tac[] >>
              simp[] >> irule inline_pruned_pre_fmp_syntax_ok >> simp[]) >>
          Cases_on `inst.inst_opcode = PHI \/ inst.inst_opcode = ASSIGN`
          >- gvs[ptr_use_o2_ok_def, is_pointer_preserving_op_def] >>
          `!v. MEM (Var v) inst.inst_operands ==> v IN fn_obs (reachable_fn fn)` by
            (rpt strip_tac >> SIMP_TAC bool_ss [IN_DEF] >>
             irule (CONJUNCT1 fn_obs_rules) >> qexists `inst` >> gvs[]) >>
          `MEM inst (fn_insts fn)` by metis_tac[reachable_fn_insts_nonphi] >>
          qpat_assum `o2_ptr_ok P fn` (strip_assume_tac o REWRITE_RULE [o2_ptr_ok_def]) >>
          qpat_x_assum `!i. MEM i (fn_insts fn) ==> _` (qspec_then `inst` mp_tac) >>
          simp[] >> strip_tac >>
          conj_tac >- metis_tac[] >> simp[] >>
          irule inline_ptr_map_use_o2 >> qexistsl [`I`, `inst`, `fn_pv P fn`, `I`] >>
          simp[MAP_ID, decode_invoke_def, AllCaseEqs()] >> metis_tac[]) >>
      simp[inline_pruned_affine] >>
      conj_tac >- (irule inline_pruned_phi_rows >> simp[] >> first_assum ACCEPT_TAC) >>
      fs[o2_ptr_ok_def] >> metis_tac[inline_pruned_writes]) >>
  simp[ptr_defs_ok_def, inline_pruned_name] >>
  rpt strip_tac >> irule inline_pruned_pointer_output >> simp[] >>
  first_assum ACCEPT_TAC
QED

Theorem inline_splice_old_sensitive[local]:
  !(ws:string -> num set). out.fn_name = caller.fn_name /\
  (!i. MEM i (fn_insts out) /\ i.inst_opcode = PARAM ==>
       MEM i (fn_insts caller)) /\
  (!r. r IN ptr_roots P out /\ v IN pointer_derived_vars out {r} ==>
       r IN ptr_roots P caller /\ v IN pointer_derived_vars caller {r}) /\
  inline_ptr_single_root P caller (Var v) /\
  inline_param_reach_ok P ws caller (Var v) ==>
  inline_ptr_single_root P out (Var v) /\
  inline_param_reach_ok P ws out (Var v)
Proof
  gen_tac >> strip_tac >> conj_tac
  >- (fs[inline_ptr_single_root_def] >> metis_tac[]) >>
  simp[inline_param_reach_ok_def] >> rpt strip_tac >>
  `x IN ptr_roots P out` by (simp[ptr_roots_def] >> metis_tac[]) >>
  fs[inline_param_reach_ok_def] >> metis_tac[]
QED

Theorem inline_splice_clone_root_unique[local]:
  (!r. r IN ptr_roots P out /\ w IN pointer_derived_vars out {r} ==>
       ?s. s IN ptr_roots P callee /\ v IN pointer_derived_vars callee {s} /\ R s r) /\
  (!s. s IN ptr_roots P callee /\ v IN pointer_derived_vars callee {s} ==>
       !a b. R s a /\ R s b ==> a = b) /\
  inline_ptr_single_root P callee (Var v) ==>
  inline_ptr_single_root P out (Var w)
Proof
  simp[inline_ptr_single_root_def] >> metis_tac[]
QED

Theorem inline_splice_clone_sensitive[local]:
  !(ws:string -> num set). out.fn_name = caller.fn_name /\
  (!i. MEM i (fn_insts out) /\ i.inst_opcode = PARAM ==>
       MEM i (fn_insts caller)) /\
  (!r. r IN ptr_roots P out /\ w IN pointer_derived_vars out {r} ==>
       ?s. s IN ptr_roots P callee /\ v IN pointer_derived_vars callee {s} /\ R s r) /\
  (!s. s IN ptr_roots P callee ==>
       ((!a b. R s a /\ R s b ==> a = b) /\
        (!a i. R s a /\ MEM i (fn_insts out) /\ i.inst_opcode = PARAM ==>
               inst_output i <> SOME a)) \/
       (?i idx u. MEM i (fn_insts callee) /\ i.inst_opcode = PARAM /\
                  i.inst_operands = [Lit idx] /\ w2n idx IN P callee.fn_name /\
                  inst_output i = SOME s /\ w2n idx < LENGTH args /\
                  EL (w2n idx) args = Var u /\
                  !r. R s r ==> r IN ptr_roots P caller /\
                                u IN pointer_derived_vars caller {r})) /\
  (!k. k < LENGTH args /\ k IN ws callee.fn_name ==>
       inline_ptr_single_root P caller (EL k args) /\
       inline_param_reach_ok P ws caller (EL k args)) /\
  inline_ptr_single_root P callee (Var v) /\
  inline_param_reach_ok P ws callee (Var v) ==>
  inline_ptr_single_root P out (Var w) /\
  inline_param_reach_ok P ws out (Var w)
Proof
  gen_tac >> strip_tac >> conj_tac
  >- (irule inline_splice_clone_root_unique >>
      qexistsl_tac [`R`, `callee`, `v`] >> simp[] >>
      rpt strip_tac >>
      qpat_x_assum `!s. s IN ptr_roots P callee ==> _` (drule_then strip_assume_tac)
      >- metis_tac[] >>
      `w2n idx IN ws callee.fn_name` by
        (fs[inline_param_reach_ok_def] >> metis_tac[]) >>
      `inline_ptr_single_root P caller (Var u)` by metis_tac[] >>
      fs[inline_ptr_single_root_def] >> metis_tac[]) >>
  simp[inline_param_reach_ok_def] >> rpt strip_tac >>
  `x IN ptr_roots P out` by (simp[ptr_roots_def] >> metis_tac[]) >>
  `?s. s IN ptr_roots P callee /\ v IN pointer_derived_vars callee {s} /\ R s x` by
    metis_tac[] >>
  qpat_x_assum `!s. s IN ptr_roots P callee ==> _` (drule_then strip_assume_tac)
  >- metis_tac[] >>
  `w2n idx' IN ws callee.fn_name` by
    (fs[inline_param_reach_ok_def] >> metis_tac[]) >>
  `inline_param_reach_ok P ws caller (Var u)` by metis_tac[] >>
  fs[inline_param_reach_ok_def] >> metis_tac[]
QED

(* Pointwise form of the existing checker specification. Keeping decoding
   and write destinations separate avoids expanding unrelated instructions. *)

Theorem inline_ptr_ok_singleton_checks:
  !(ws:string -> num set).
  inline_ptr_ok P ws (C with ctx_functions := [fn]) <=>
  ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs)
                         (FILTER (\i. i.inst_opcode = PARAM) (fn_insts fn)))) /\
  (!i ops v. MEM i (fn_insts fn) /\ mem_write_ops i = SOME ops /\
             ops.iao_ofst = Var v ==>
             inline_ptr_single_root P fn (Var v) /\
             inline_param_reach_ok P ws fn (Var v)) /\
  (!i. MEM i (fn_insts fn) /\ i.inst_opcode = INVOKE ==>
       ?nm args. decode_invoke i = SOME (nm,args) /\
         !k. k < LENGTH args ==>
             (k IN P nm <=> ?v. EL k args = Var v /\ v IN fn_pv P fn) /\
             (k IN ws nm ==>
              inline_ptr_single_root P fn (EL k args) /\
              inline_param_reach_ok P ws fn (EL k args)))
Proof
  simp[inline_ptr_ok_def, EVERY_MEM] >> gen_tac >> eq_tac
  >- (strip_tac >> simp[] >> conj_tac
      >- (rpt strip_tac >> first_x_assum drule >> simp[]) >>
      rpt strip_tac >> first_x_assum drule >> simp[] >>
      Cases_on `decode_invoke i` >> simp[] >> rename1 `decode_invoke i = SOME pair` >>
      PairCases_on `pair` >> simp[]) >>
  strip_tac >> simp[] >> qx_gen_tac `i` >> strip_tac >> conj_tac
  >- (Cases_on `mem_write_ops i` >> gvs[] >>
      rename1 `mem_write_ops i = SOME ops` >> Cases_on `ops.iao_ofst` >>
      fs[inline_ptr_single_root_def, inline_param_reach_ok_def] >> metis_tac[]) >>
  strip_tac >> first_x_assum (drule_all_then strip_assume_tac) >> simp[]
QED

Theorem inline_splice_invoke_selected[local]:
  !(ws:string -> num set).
  inline_ptr_ok P ws (C with ctx_functions := [caller]) /\
  MEM call (fn_insts caller) /\ call.inst_opcode = INVOKE /\
  decode_invoke call = SOME (nm,args) ==>
  (!k. k < LENGTH args ==>
      (k IN P nm <=> ?v. EL k args = Var v /\ v IN fn_pv P caller) /\
      (k IN ws nm ==>
       inline_ptr_single_root P caller (EL k args) /\
       inline_param_reach_ok P ws caller (EL k args)))
Proof
  simp[inline_ptr_ok_singleton_checks] >> metis_tac[pairTheory.PAIR_EQ, optionTheory.SOME_11]
QED

Theorem inline_splice_checks_of_operands_at[local]:
  !(ws:string -> num set).
  inliner_shape_ok_at shape C /\ MEM callee (reachable_ctx C).ctx_functions /\
  inline_one_site caller callee site_id ist = SOME (out,ist') /\
  p = inline_prefix ist.is_inline_count /\
  inline_ptr_ok P ws (C with ctx_functions := [caller]) /\
  inline_ptr_ok P ws (C with ctx_functions := [callee]) /\
  FILTER (\i. i.inst_opcode = PARAM) (fn_insts out) =
  FILTER (\i. i.inst_opcode = PARAM) (fn_insts caller) /\
  (!i v. MEM i (fn_insts caller) /\ MEM (Var v) i.inst_operands ==>
         (v IN fn_pv P caller <=> v IN fn_pv P out) /\
         (inline_ptr_single_root P caller (Var v) /\
          inline_param_reach_ok P ws caller (Var v) ==>
          inline_ptr_single_root P out (Var v) /\
          inline_param_reach_ok P ws out (Var v))) /\
  (!i v. MEM i (fn_insts callee) /\ MEM (Var v) i.inst_operands ==>
         (v IN fn_pv P callee <=> STRCAT p v IN fn_pv P out) /\
         (inline_ptr_single_root P callee (Var v) /\
          inline_param_reach_ok P ws callee (Var v) ==>
          inline_ptr_single_root P out (Var (STRCAT p v)) /\
          inline_param_reach_ok P ws out (Var (STRCAT p v)))) ==>
  inline_ptr_ok P ws (C with ctx_functions := [out])
Proof
  simp[inline_ptr_ok_singleton_checks] >> gen_tac >> strip_tac >> simp[] >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >> drule inline_write_offset_operand >> strip_tac >>
      drule_all inline_one_site_nonsynth_origin >> strip_tac
      >- metis_tac[] >>
      `!op v. clone_operand (inline_prefix ist.is_inline_count) (fn_labels callee) op =
                Var v ==> ?u. op = Var u /\ v = STRCAT (inline_prefix ist.is_inline_count) u` by
        simp[inline_ptr_clone_operand_var] >>
      `i.inst_opcode = j.inst_opcode` by simp[] >>
      drule_all inline_ptr_mapped_write >> strip_tac >>
      qpat_assum `!i ops v. MEM i (fn_insts callee) /\ _ ==> _`
        (drule_all_then strip_assume_tac) >>
      qpat_assum `!i v. MEM i (fn_insts callee) /\ _ ==> _`
        (drule_all_then strip_assume_tac) >>
      qpat_x_assum `v = _` SUBST1_TAC >>
      qpat_x_assum `p = _` SUBST_ALL_TAC >> metis_tac[]) >>
  rpt strip_tac >> drule inline_one_site_nonsynth_origin >>
  disch_then (qspec_then `i` mp_tac) >> simp[] >> strip_tac
  >- (qpat_x_assum `!i. MEM i (fn_insts caller) /\ _ ==> _`
        (drule_all_then strip_assume_tac) >>
      `i.inst_operands = Label nm::args` by
        (qpat_x_assum `decode_invoke i = _` mp_tac >>
         simp[venomExecSemanticsTheory.decode_invoke_def, AllCaseEqs()]) >>
      qexistsl_tac [`nm`, `args`] >> conj_tac >- (first_assum ACCEPT_TAC) >>
      gen_tac >> strip_tac >> `MEM (EL k args) args` by simp[EL_MEM] >>
      qpat_x_assum `!k. k < LENGTH args ==> _` (drule_then strip_assume_tac) >>
      Cases_on `EL k args` >> gvs[]
      >- simp[inline_ptr_single_root_def, inline_param_reach_ok_def]
      >- metis_tac[MEM] >>
      simp[inline_ptr_single_root_def, inline_param_reach_ok_def]) >>
  rename1 `MEM j (fn_insts callee)` >>
  qpat_x_assum `!i. MEM i (fn_insts callee) /\ _ ==> _`
    (drule_all_then strip_assume_tac) >>
  `j.inst_operands = Label nm::args` by
    (qpat_x_assum `decode_invoke j = _` mp_tac >>
     simp[venomExecSemanticsTheory.decode_invoke_def, AllCaseEqs()]) >>
  drule_all inliner_reachable_clone_call_signature_at >> strip_tac >>
  qexistsl_tac [`nm`, `MAP (clone_operand (inline_prefix ist.is_inline_count) (fn_labels callee)) args`] >>
  conj_tac
  >- (fs[clone_instruction_def] >> simp[venomExecSemanticsTheory.decode_invoke_def]) >>
  pure_rewrite_tac [LENGTH_MAP] >> gen_tac >> strip_tac >>
  `MEM (EL k args) args` by simp[EL_MEM] >>
  qpat_x_assum `!k. k < LENGTH args ==> _` (drule_then strip_assume_tac) >>
  Cases_on `EL k args` >> gvs[EL_MAP, clone_operand_def]
  >- simp[inline_ptr_single_root_def, inline_param_reach_ok_def]
  >- metis_tac[MEM] >>
  simp[SF boolSimps.COND_elim_ss, inline_ptr_single_root_def,
       inline_param_reach_ok_def]
QED

(* The closure boundary supplies membership for retained operands and the
   singleton-root relation R. Only sensitive uses need the singleton facts. *)

Theorem inline_splice_ptr_checks_from_closure_at:
  !(ws:string -> num set).
  inliner_shape_ok_at shape C /\ MEM callee (reachable_ctx C).ctx_functions /\
  inline_one_site caller callee site_id ist = SOME (out,ist') /\
  p = inline_prefix ist.is_inline_count /\
  inline_ptr_ok P ws (C with ctx_functions := [caller]) /\
  inline_ptr_ok P ws (C with ctx_functions := [callee]) /\
  MEM call (fn_insts caller) /\ call.inst_opcode = INVOKE /\
  decode_invoke call = SOME (callee.fn_name,args) /\
  FILTER (\i. i.inst_opcode = PARAM) (fn_insts out) =
  FILTER (\i. i.inst_opcode = PARAM) (fn_insts caller) /\
  (!i v. MEM i (fn_insts caller) /\ MEM (Var v) i.inst_operands ==>
         (v IN fn_pv P caller <=> v IN fn_pv P out) /\
         (!r. r IN ptr_roots P out /\ v IN pointer_derived_vars out {r} ==>
              r IN ptr_roots P caller /\ v IN pointer_derived_vars caller {r})) /\
  (!i v. MEM i (fn_insts callee) /\ MEM (Var v) i.inst_operands ==>
         (v IN fn_pv P callee <=> STRCAT p v IN fn_pv P out) /\
         (!r. r IN ptr_roots P out /\ STRCAT p v IN pointer_derived_vars out {r} ==>
              ?s. s IN ptr_roots P callee /\ v IN pointer_derived_vars callee {s} /\ R s r)) /\
  (!s. s IN ptr_roots P callee ==>
       ((!a b. R s a /\ R s b ==> a = b) /\
        (!a i. R s a /\ MEM i (fn_insts out) /\ i.inst_opcode = PARAM ==>
               inst_output i <> SOME a)) \/
       (?i idx u. MEM i (fn_insts callee) /\ i.inst_opcode = PARAM /\
                  i.inst_operands = [Lit idx] /\ w2n idx IN P callee.fn_name /\
                  inst_output i = SOME s /\ w2n idx < LENGTH args /\
                  EL (w2n idx) args = Var u /\
                  !r. R s r ==> r IN ptr_roots P caller /\
                                u IN pointer_derived_vars caller {r})) ==>
  inline_ptr_ok P ws (C with ctx_functions := [out])
Proof
  gen_tac >> strip_tac >>
  `out.fn_name = caller.fn_name` by metis_tac[inline_one_site_name] >>
  `!i. MEM i (fn_insts out) /\ i.inst_opcode = PARAM ==>
       MEM i (fn_insts caller)` by
    (rpt strip_tac >>
     `MEM i (FILTER (\i. i.inst_opcode = PARAM) (fn_insts out))` by simp[MEM_FILTER] >>
     metis_tac[MEM_FILTER]) >>
  `!k. k < LENGTH args /\ k IN ws callee.fn_name ==>
       inline_ptr_single_root P caller (EL k args) /\
       inline_param_reach_ok P ws caller (EL k args)` by
    (qpat_assum `inline_ptr_ok P ws (C with ctx_functions := [caller])` mp_tac >>
     qpat_assum `MEM call (fn_insts caller)` mp_tac >>
     qpat_assum `call.inst_opcode = INVOKE` mp_tac >>
     qpat_assum `decode_invoke call = _` mp_tac >>
     rpt (pop_assum kall_tac) >> metis_tac[inline_splice_invoke_selected]) >>
  irule inline_splice_checks_of_operands_at >> conj_tac >- (qexists_tac `shape` >> simp[]) >>
  qexistsl_tac [`callee`,`caller`,`ist`,`ist'`,`p`,`site_id`] >> simp[] >>
  reverse conj_tac
  >- (rpt gen_tac >> strip_tac >>
      qpat_x_assum `!i v. MEM i (fn_insts caller) /\ _ ==> _`
        (drule_all_then strip_assume_tac) >> simp[] >>
      strip_tac >> irule inline_splice_old_sensitive >>
      qexists_tac `caller` >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!i v. MEM i (fn_insts callee) /\ _ ==> _`
    (drule_all_then strip_assume_tac) >> simp[] >>
  strip_tac >> irule inline_splice_clone_sensitive >>
  qexistsl_tac [`R`,`args`,`callee`,`caller`,`v`] >> simp[] >> metis_tac[]
QED

Theorem inline_splice_ptr_checks_from_closure:
  !(ws:string -> num set).
  inliner_shape_ok C /\ MEM callee (reachable_ctx C).ctx_functions /\
  inline_one_site caller callee site_id ist = SOME (out,ist') /\
  p = inline_prefix ist.is_inline_count /\
  inline_ptr_ok P ws (C with ctx_functions := [caller]) /\
  inline_ptr_ok P ws (C with ctx_functions := [callee]) /\
  MEM call (fn_insts caller) /\ call.inst_opcode = INVOKE /\
  decode_invoke call = SOME (callee.fn_name,args) /\
  FILTER (\i. i.inst_opcode = PARAM) (fn_insts out) =
  FILTER (\i. i.inst_opcode = PARAM) (fn_insts caller) /\
  (!i v. MEM i (fn_insts caller) /\ MEM (Var v) i.inst_operands ==>
         (v IN fn_pv P caller <=> v IN fn_pv P out) /\
         (!r. r IN ptr_roots P out /\ v IN pointer_derived_vars out {r} ==>
              r IN ptr_roots P caller /\ v IN pointer_derived_vars caller {r})) /\
  (!i v. MEM i (fn_insts callee) /\ MEM (Var v) i.inst_operands ==>
         (v IN fn_pv P callee <=> STRCAT p v IN fn_pv P out) /\
         (!r. r IN ptr_roots P out /\ STRCAT p v IN pointer_derived_vars out {r} ==>
              ?s. s IN ptr_roots P callee /\ v IN pointer_derived_vars callee {s} /\ R s r)) /\
  (!s. s IN ptr_roots P callee ==>
       ((!a b. R s a /\ R s b ==> a = b) /\
        (!a i. R s a /\ MEM i (fn_insts out) /\ i.inst_opcode = PARAM ==>
               inst_output i <> SOME a)) \/
       (?i idx u. MEM i (fn_insts callee) /\ i.inst_opcode = PARAM /\
                  i.inst_operands = [Lit idx] /\ w2n idx IN P callee.fn_name /\
                  inst_output i = SOME s /\ w2n idx < LENGTH args /\
                  EL (w2n idx) args = Var u /\
                  !r. R s r ==> r IN ptr_roots P caller /\
                                u IN pointer_derived_vars caller {r})) ==>
  inline_ptr_ok P ws (C with ctx_functions := [out])
Proof
  ACCEPT_TAC (SIMP_RULE (srw_ss()) []
    (Q.INST [`shape` |-> `ShapeO1`] inline_splice_ptr_checks_from_closure_at))
QED

(* An arbitrary finite source set can arise from one output root: several
   actual arguments may themselves derive from that same root. *)

Theorem inline_pointer_derived_vars_singleton:
  FINITE roots ==>
  (v IN pointer_derived_vars fn roots <=>
   ?s. s IN roots /\ v IN pointer_derived_vars fn {s})
Proof
  strip_tac >> eq_tac
  >- (strip_tac >> irule pointerClosureTheory.ptr_derived_root_witness >> simp[]) >>
  strip_tac >>
  `pointer_derived_vars fn {s} SUBSET pointer_derived_vars fn roots` by
    (irule lowerDloadPtrClosureTheory.pointer_derived_vars_mono >> simp[]) >>
  fs[SUBSET_DEF]
QED

(* Project the closure equation onto the two disjoint variable namespaces. *)
Theorem inline_ptr_closure_caller[local]:
  pointer_derived_vars out A = V UNION IMAGE (STRCAT p) Y /\
  (!s. v <> STRCAT p s) ==>
  (v IN pointer_derived_vars out A <=> v IN V)
Proof
  simp[] >> metis_tac[]
QED

Theorem inline_ptr_closure_clone[local]:
  pointer_derived_vars out A = V UNION IMAGE (STRCAT p) Y /\
  STRCAT p v NOTIN V ==>
  (STRCAT p v IN pointer_derived_vars out A <=> v IN Y)
Proof
  simp[stringTheory.STRCAT_11]
QED

Theorem inline_ptr_full_seeds[local]:
  ptr_roots P out = ptr_roots P caller UNION
      IMAGE r (alloca_roots callee UNION inline_dalloca_roots callee) /\
  (!s k. inline_ptr_param_origin P callee s k ==> k < LENGTH args) /\
  (!k. k < LENGTH args ==> (k IN P callee.fn_name <=>
      ?u. EL k args = Var u /\ u IN fn_pv P caller)) ==>
  inline_ptr_splice_seeds P callee r (ptr_roots P out) args (fn_pv P caller) =
    ptr_roots P callee
Proof
  strip_tac >> irule SUBSET_ANTISYM >> simp[inline_ptr_seeds_subset] >>
  simp[inline_ptr_roots_split, inline_ptr_splice_seeds_def, SUBSET_DEF,
       inline_ptr_param_origin_roots] >>
  rpt strip_tac >> simp[] >>
  fs[inline_ptr_param_origin_def] >> metis_tac[]
QED

Theorem inline_ptr_seed_singleton[local]:
  s IN inline_ptr_splice_seeds P callee r {a} args
      (pointer_derived_vars caller ({a} INTER ptr_roots P caller)) <=>
  ((s IN alloca_roots callee \/ s IN inline_dalloca_roots callee) /\ a = r s) \/
  (?k u. inline_ptr_param_origin P callee s k /\ k < LENGTH args /\
         EL k args = Var u /\ a IN ptr_roots P caller /\
         u IN pointer_derived_vars caller {a})
Proof
  Cases_on `a IN ptr_roots P caller`
  >- (`{a} INTER ptr_roots P caller = {a}` by (simp[EXTENSION] >> metis_tac[]) >>
      simp[inline_ptr_splice_seeds_def] >> metis_tac[]) >>
  `{a} INTER ptr_roots P caller = {}` by (simp[EXTENSION] >> metis_tac[]) >>
  simp[inline_ptr_splice_seeds_def] >>
  `pointer_derived_vars caller {} = {}` by
    (simp[EXTENSION] >> simp[Once inline_pointer_derived_vars_singleton]) >>
  simp[] >> metis_tac[]
QED

Theorem inline_ptr_caller_var_fresh[local]:
  inliner_site_fresh C ist /\ MEM caller (reachable_ctx C).ctx_functions /\
  MEM i (fn_insts caller) /\ (MEM v i.inst_outputs \/ MEM (Var v) i.inst_operands) ==>
  !s. v <> STRCAT (inline_prefix ist.is_inline_count) s
Proof
  strip_tac >>
  `MEM v (fn_all_vars caller)` by
    (fs[fn_insts_def, MEM_fn_insts_blocks_iff] >>
     metis_tac[cfgTransformProofsTheory.inst_output_in_fn_all_vars,
               cfgTransformProofsTheory.inst_operand_var_in_fn_all_vars]) >>
  metis_tac[inl_fit_reachable_var_fresh]
QED

Theorem inline_ptr_roots_regions[local]:
  (!a s. a IN ptr_roots P caller ==> a <> STRCAT p s) /\
  alloca_roots out = alloca_roots caller UNION IMAGE (STRCAT p) (alloca_roots callee) /\
  ptr_roots P out = ptr_roots P caller UNION
      IMAGE (STRCAT p) (alloca_roots callee UNION inline_dalloca_roots callee) ==>
  alloca_roots out SUBSET ptr_roots P out /\
  alloca_roots out INTER ptr_roots P caller = alloca_roots caller /\
  (ptr_roots P out DIFF alloca_roots out) INTER ptr_roots P caller =
      ptr_roots P caller DIFF alloca_roots caller
Proof
  `!fn. alloca_roots fn SUBSET ptr_roots P fn` by simp[inline_ptr_roots_split, SUBSET_DEF] >>
  strip_tac >> conj_tac >- (first_assum irule) >>
  fs[EXTENSION, SUBSET_DEF] >> metis_tac[]
QED

Theorem inline_ptr_closure_regions[local]:
  (!i v. MEM i (fn_insts caller) /\ MEM v i.inst_outputs ==> !s. v <> STRCAT p s) /\
  A SUBSET ptr_roots P out /\
  pointer_derived_vars out A = pointer_derived_vars caller (A INTER ptr_roots P caller) UNION
    IMAGE (STRCAT p) (pointer_derived_vars callee
      (inline_ptr_splice_seeds P callee (STRCAT p) A args
        (pointer_derived_vars caller (A INTER ptr_roots P caller)))) ==>
  (!v. (!s. v <> STRCAT p s) ==>
       (v IN pointer_derived_vars out A <=>
        v IN pointer_derived_vars caller (A INTER ptr_roots P caller))) /\
  (!v. STRCAT p v IN pointer_derived_vars out A <=>
       v IN pointer_derived_vars callee
         (inline_ptr_splice_seeds P callee (STRCAT p) A args
           (pointer_derived_vars caller (A INTER ptr_roots P caller))))
Proof
  strip_tac >> conj_tac >- metis_tac[inline_ptr_closure_caller] >>
  `!v. STRCAT p v NOTIN pointer_derived_vars caller (A INTER ptr_roots P caller)` by
    (irule inline_ptr_closure_not_prefixed >>
     `FINITE A` by metis_tac[SUBSET_FINITE, FINITE_ptr_roots] >>
     simp[FINITE_INTER] >> conj_tac >- metis_tac[] >>
     qexists_tac `P` >> simp[INTER_SUBSET]) >>
  metis_tac[inline_ptr_closure_clone]
QED

Theorem inline_ptr_selected_site_at[local]:
  inliner_shape_ok_at shape C /\ MEM caller (reachable_ctx C).ctx_functions /\
  MEM callee (reachable_ctx C).ctx_functions /\
  inline_one_site caller callee site ist = SOME (out,ist') ==>
  ?b i call args. find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,i) /\
    call = EL i (EL b caller.fn_blocks).bb_instructions /\
    MEM call (fn_insts caller) /\ call.inst_opcode = INVOKE /\
    call.inst_operands = Label callee.fn_name::args /\
    decode_invoke call = SOME (callee.fn_name,args) /\
    param_layout_ok callee /\ IS_SOME (fn_retpc_param callee) /\
    LENGTH args + 1 = LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts callee))
Proof
  strip_tac >> Cases_on `find_invoke_site callee.fn_name site caller.fn_blocks 0`
  >- gvs[inline_one_site_def] >>
  PairCases_on `x` >> simp[] >>
  drule functionInlinerWfTheory.find_invoke_site_indices >> simp[] >> strip_tac >>
  qexists_tac `args` >>
  simp[decode_invoke_def] >>
  `MEM (EL x1 (EL x0 caller.fn_blocks).bb_instructions) (fn_insts caller)` by
    metis_tac[inline_ptr_call_insts] >>
  Cases_on `shape` >> fs[o2FunctionInlinerContractTheory.inliner_shape_ok_at_def, inliner_shape_ok_def, EVERY_MEM,
                         rotate_invoke_ops_def] >> metis_tac[]
QED

Theorem inline_ptr_selected_site[local]:
  inliner_shape_ok C /\ MEM caller (reachable_ctx C).ctx_functions /\
  MEM callee (reachable_ctx C).ctx_functions /\
  inline_one_site caller callee site ist = SOME (out,ist') ==>
  ?b i call args. find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,i) /\
    call = EL i (EL b caller.fn_blocks).bb_instructions /\
    MEM call (fn_insts caller) /\ call.inst_opcode = INVOKE /\
    call.inst_operands = Label callee.fn_name::args /\
    decode_invoke call = SOME (callee.fn_name,args) /\
    param_layout_ok callee /\ IS_SOME (fn_retpc_param callee) /\
    LENGTH args + 1 = LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts callee))
Proof
  strip_tac >> Cases_on `find_invoke_site callee.fn_name site caller.fn_blocks 0`
  >- gvs[inline_one_site_def] >>
  PairCases_on `x` >> simp[] >>
  drule functionInlinerWfTheory.find_invoke_site_indices >> simp[] >> strip_tac >>
  qexists_tac `args` >>
  simp[decode_invoke_def] >>
  `MEM (EL x1 (EL x0 caller.fn_blocks).bb_instructions) (fn_insts caller)` by
    metis_tac[inline_ptr_call_insts] >>
  fs[inliner_shape_ok_def, EVERY_MEM, rotate_invoke_ops_def] >> metis_tac[]
QED

Theorem inline_ptr_join_closures_from_clauses[local]:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,i) /\
  call = EL i (EL b caller.fn_blocks).bb_instructions /\
  call.inst_operands = Label callee.fn_name::args /\
  param_layout_ok callee /\ IS_SOME (fn_retpc_param callee) /\
  (!j. MEM j (fn_insts callee) ==> j.inst_opcode <> FMP_PARAM) /\
  (!j x. MEM j (fn_insts callee) /\
    (j.inst_opcode = RET \/ j.inst_opcode = RETFMP) /\ MEM (Var x) j.inst_operands ==>
    x NOTIN fn_pv P callee) /\
  LENGTH (fn_entry_insts callee) < dimword (:256) /\
  LENGTH args + 1 = LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts callee)) /\
  p = inline_prefix ist.is_inline_count /\
  (!j v. MEM j (fn_insts caller) /\ (MEM v j.inst_outputs \/ MEM (Var v) j.inst_operands) ==>
    !s. v <> STRCAT p s) /\
  (!k. k < LENGTH args ==> (k IN P callee.fn_name <=>
      ?u. EL k args = Var u /\ u IN fn_pv P caller)) ==>
  alloca_roots out = alloca_roots caller UNION IMAGE (STRCAT p) (alloca_roots callee) /\
  ptr_roots P out = ptr_roots P caller UNION
      IMAGE (STRCAT p) (alloca_roots callee UNION inline_dalloca_roots callee) /\
  (!v. (!s. v <> STRCAT p s) ==>
     (v IN fn_pv P out <=> v IN fn_pv P caller) /\
     (v IN alloca_roots out <=> v IN alloca_roots caller) /\
     (v IN pointer_derived_vars out (alloca_roots out) <=>
      v IN pointer_derived_vars caller (alloca_roots caller)) /\
     (v IN pointer_derived_vars out (ptr_roots P out DIFF alloca_roots out) <=>
      v IN pointer_derived_vars caller (ptr_roots P caller DIFF alloca_roots caller)) /\
     (!a. a IN ptr_roots P out /\ v IN pointer_derived_vars out {a} ==>
          a IN ptr_roots P caller /\ v IN pointer_derived_vars caller {a})) /\
  (!v. (STRCAT p v IN fn_pv P out <=> v IN fn_pv P callee) /\
     (STRCAT p v IN alloca_roots out <=> v IN alloca_roots callee) /\
     (!a. a IN ptr_roots P out /\ STRCAT p v IN pointer_derived_vars out {a} ==>
          ?s. s IN ptr_roots P callee /\ v IN pointer_derived_vars callee {s} /\
            (((s IN alloca_roots callee \/ s IN inline_dalloca_roots callee) /\ a = STRCAT p s) \/
             (?k u. inline_ptr_param_origin P callee s k /\ k < LENGTH args /\
                EL k args = Var u /\ a IN ptr_roots P caller /\
                u IN pointer_derived_vars caller {a}))))
Proof
  strip_tac >>
  `decode_invoke call = SOME (callee.fn_name,args) /\
   rotate_invoke_ops call.inst_operands = args ++ [Lit 0w]` by
    simp[decode_invoke_def, rotate_invoke_ops_def] >>
  `LENGTH (rotate_invoke_ops call.inst_operands) = LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts callee))` by simp[] >>
  `alloca_roots out = alloca_roots caller UNION IMAGE (STRCAT p) (alloca_roots callee) /\
   inline_dalloca_roots out = inline_dalloca_roots caller UNION IMAGE (STRCAT p) (inline_dalloca_roots callee) /\
   inline_param_roots P out = inline_param_roots P caller` by
    (mp_tac (Q.INST [`args` |-> `rotate_invoke_ops call.inst_operands`] inline_ptr_splice_roots_from_clauses) >>
     (impl_tac >- asm_rewrite_tac[]) >> simp[LET_THM]) >>
  `ptr_roots P out = ptr_roots P caller UNION
      IMAGE (STRCAT p) (alloca_roots callee UNION inline_dalloca_roots callee)` by
    simp[inline_ptr_roots_split, IMAGE_UNION, AC UNION_ASSOC UNION_COMM] >>
  `!a s. a IN ptr_roots P caller ==> a <> STRCAT p s` by
    metis_tac[inline_ptr_roots_are_outputs] >>
  drule_all inline_ptr_roots_regions >> strip_tac >>
  `!A. A SUBSET ptr_roots P out ==>
     (!v. (!s. v <> STRCAT p s) ==>
          (v IN pointer_derived_vars out A <=>
           v IN pointer_derived_vars caller (A INTER ptr_roots P caller))) /\
     (!v. STRCAT p v IN pointer_derived_vars out A <=>
       v IN pointer_derived_vars callee
         (inline_ptr_splice_seeds P callee (STRCAT p) A args
           (pointer_derived_vars caller (A INTER ptr_roots P caller))))` by
    (gen_tac >> disch_tac >> irule inline_ptr_closure_regions >>
     conj_tac >- metis_tac[] >>
     asm_rewrite_tac[] >>
     mp_tac (Q.INST [`users` |-> `args`] inline_one_site_ptr_closure_from_clauses) >>
     (impl_tac >- (asm_rewrite_tac[] >> metis_tac[])) >> simp[LET_THM]) >>
  `ptr_roots P out INTER ptr_roots P caller = ptr_roots P caller` by
    (simp[EXTENSION] >> metis_tac[]) >>
  `inline_ptr_splice_seeds P callee (STRCAT p) (ptr_roots P out) args (fn_pv P caller) =
   ptr_roots P callee` by
    (irule inline_ptr_full_seeds >> asm_rewrite_tac[] >>
     metis_tac[inline_ptr_param_origin_bound_from_clauses]) >>
  rpt conj_tac >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC
  >- (rpt gen_tac >> strip_tac >> rpt conj_tac
      >- (pure_rewrite_tac[fn_pv_def] >> metis_tac[SUBSET_REFL])
      >- metis_tac[IN_UNION, IN_IMAGE]
      >- metis_tac[]
      >- metis_tac[DIFF_SUBSET] >>
      gen_tac >> strip_tac >>
      `v IN pointer_derived_vars caller ({a} INTER ptr_roots P caller)` by
        metis_tac[INSERT_SUBSET, EMPTY_SUBSET] >>
      Cases_on `a IN ptr_roots P caller`
      >- (`{a} INTER ptr_roots P caller = {a}` by (simp[EXTENSION] >> metis_tac[]) >> fs[]) >>
      `{a} INTER ptr_roots P caller = {}` by (simp[EXTENSION] >> metis_tac[]) >>
      fs[] >> qpat_x_assum `v IN pointer_derived_vars caller {}` mp_tac >>
      simp[Once inline_pointer_derived_vars_singleton]) >>
  gen_tac >> rpt conj_tac
  >- (pure_rewrite_tac[fn_pv_def] >> metis_tac[fn_pv_def, SUBSET_REFL])
  >- (`STRCAT p v NOTIN alloca_roots caller` by
       ((strip_tac >> `STRCAT p v IN ptr_roots P caller` by
          (pure_rewrite_tac[inline_ptr_roots_split, IN_UNION] >> metis_tac[]) >>
        qpat_assum `!a s. a IN ptr_roots P caller ==> _`
          (qspecl_then [`STRCAT p v`,`v`] drule) >> gvs[])) >>
      gvs[stringTheory.STRCAT_11]) >>
  rpt strip_tac >>
  qabbrev_tac `B = inline_ptr_splice_seeds P callee (STRCAT p) {a} args
     (pointer_derived_vars caller ({a} INTER ptr_roots P caller))` >>
  `v IN pointer_derived_vars callee B` by metis_tac[INSERT_SUBSET, EMPTY_SUBSET, markerTheory.Abbrev_def] >>
  `B SUBSET ptr_roots P callee` by simp[Abbr `B`, inline_ptr_seeds_subset] >>
  `FINITE B` by metis_tac[SUBSET_FINITE, o1LowerDloadClosureTheory.FINITE_ptr_roots] >>
  qpat_x_assum `v IN pointer_derived_vars callee B` mp_tac >>
  simp[Once inline_pointer_derived_vars_singleton] >> strip_tac >>
  qexists_tac `s` >> simp[] >> conj_tac >- metis_tac[SUBSET_DEF] >>
  qpat_x_assum `s IN B` mp_tac >> simp[Abbr `B`, inline_ptr_seed_singleton]
QED

Theorem inline_ptr_join_closures[local]:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,i) /\
  call = EL i (EL b caller.fn_blocks).bb_instructions /\
  call.inst_operands = Label callee.fn_name::args /\
  param_layout_ok callee /\ IS_SOME (fn_retpc_param callee) /\
  fn_ptr_ok P caller /\ fn_ptr_ok P callee /\
  LENGTH (fn_entry_insts callee) < dimword (:256) /\
  LENGTH args + 1 = LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts callee)) /\
  p = inline_prefix ist.is_inline_count /\
  (!j v. MEM j (fn_insts caller) /\ (MEM v j.inst_outputs \/ MEM (Var v) j.inst_operands) ==>
    !s. v <> STRCAT p s) /\
  (!k. k < LENGTH args ==> (k IN P callee.fn_name <=>
      ?u. EL k args = Var u /\ u IN fn_pv P caller)) ==>
  alloca_roots out = alloca_roots caller UNION IMAGE (STRCAT p) (alloca_roots callee) /\
  ptr_roots P out = ptr_roots P caller UNION
      IMAGE (STRCAT p) (alloca_roots callee UNION inline_dalloca_roots callee) /\
  (!v. (!s. v <> STRCAT p s) ==>
     (v IN fn_pv P out <=> v IN fn_pv P caller) /\
     (v IN alloca_roots out <=> v IN alloca_roots caller) /\
     (v IN pointer_derived_vars out (alloca_roots out) <=>
      v IN pointer_derived_vars caller (alloca_roots caller)) /\
     (v IN pointer_derived_vars out (ptr_roots P out DIFF alloca_roots out) <=>
      v IN pointer_derived_vars caller (ptr_roots P caller DIFF alloca_roots caller)) /\
     (!a. a IN ptr_roots P out /\ v IN pointer_derived_vars out {a} ==>
          a IN ptr_roots P caller /\ v IN pointer_derived_vars caller {a})) /\
  (!v. (STRCAT p v IN fn_pv P out <=> v IN fn_pv P callee) /\
     (STRCAT p v IN alloca_roots out <=> v IN alloca_roots callee) /\
     (!a. a IN ptr_roots P out /\ STRCAT p v IN pointer_derived_vars out {a} ==>
          ?s. s IN ptr_roots P callee /\ v IN pointer_derived_vars callee {s} /\
            (((s IN alloca_roots callee \/ s IN inline_dalloca_roots callee) /\ a = STRCAT p s) \/
             (?k u. inline_ptr_param_origin P callee s k /\ k < LENGTH args /\
                EL k args = Var u /\ a IN ptr_roots P caller /\
                u IN pointer_derived_vars caller {a}))))
Proof
  strip_tac >> drule_then assume_tac inline_ptr_no_fmp_param >>
  `!j x. MEM j (fn_insts callee) /\
    (j.inst_opcode = RET \/ j.inst_opcode = RETFMP) /\ MEM (Var x) j.inst_operands ==>
    x NOTIN fn_pv P callee` by metis_tac[inline_ptr_return_nonpointer] >>
  mp_tac inline_ptr_join_closures_from_clauses >> asm_rewrite_tac[]
QED

(* Unlike the closure fields, these projections keep the PHI operand order. *)
Theorem inline_ptr_raw_origins[local]:
  oEL b caller.fn_blocks = SOME bb /\
  MEM j (fn_insts (SND (inline_call_site p ret n caller callee b i))) ==>
  MEM j (fn_insts caller) \/
  (j.inst_opcode = JMP /\ j.inst_outputs = [] /\ ?l. j.inst_operands = [Label l]) \/
  ?ri. inline_inst_fields j = inline_inst_fields ri /\
       MEM ri (fn_insts_blocks (FST (rewrite_inline_blocks
         (rotate_invoke_ops (EL i bb.bb_instructions).inst_operands)
         (EL i bb.bb_instructions).inst_outputs ret (clone_function p callee).fn_blocks 0)))
Proof
  strip_tac >> drule inline_call_site_blocks >>
  disch_then (qspecl_then [`ret`,`p`,`n`,`i`,`callee`] assume_tac) >>
  `MEM bb caller.fn_blocks` by fs[oEL_EQ_EL, EL_MEM] >>
  qpat_x_assum `MEM j (fn_insts _)` mp_tac >>
  simp[fn_insts_def, MEM_fn_insts_blocks_iff, MEM_APPEND, MEM_LUPDATE,
       LEFT_AND_OVER_OR, RIGHT_AND_OVER_OR, EXISTS_OR_THM, PULL_EXISTS] >>
  strip_tac
  >- metis_tac[rich_listTheory.MEM_TAKE]
  >- simp[]
  >- metis_tac[EL_MEM]
  >- metis_tac[rich_listTheory.MEM_DROP_IMP] >>
  disj2_tac >> disj2_tac >>
  qmatch_asmsub_abbrev_tac `renumber_inline_blocks k rs` >>
  `MEM (inline_inst_fields j)
      (MAP inline_inst_fields (fn_insts_blocks (SND (renumber_inline_blocks k rs))))` by
    (simp[MEM_MAP, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  `MAP inline_inst_fields (fn_insts_blocks (SND (renumber_inline_blocks k rs))) =
   MAP inline_inst_fields (fn_insts_blocks rs)` by
    (irule inline_renumber_inst_projection >> simp[inline_inst_fields_def]) >>
  qpat_x_assum `MEM (inline_inst_fields j) _` mp_tac >>
  asm_rewrite_tac[] >> simp[MEM_MAP, MEM_fn_insts_blocks_iff] >> metis_tac[]
QED

Theorem inline_ptr_phi_map[local]:
  j.inst_opcode = PHI /\
  (out = j \/ out = cfgTransform$subst_label_inst old new j) ==>
  inline_ptr_instruction_map I j out
Proof
  strip_tac >> gvs[inline_ptr_instruction_map_def, cfgTransformTheory.subst_label_inst_def]
  >- (qexists_tac `I` >> simp[]) >>
  qexists_tac `cfgTransform$subst_label_op old new` >>
  simp[cfgTransformTheory.subst_label_op_def] >> metis_tac[]
QED

Theorem inline_ptr_caller_identity[local]:
  inline_ptr_instruction_map I j j
Proof
  simp[inline_ptr_instruction_map_def] >> qexists_tac `I` >> simp[]
QED

Theorem inline_ptr_map_compose_fixup[local]:
  inline_ptr_instruction_map r i j /\ inline_ptr_instruction_map I j out ==>
  inline_ptr_instruction_map r i out
Proof
  simp[inline_ptr_instruction_map_def] >> strip_tac >>
  rename1 `j.inst_operands = MAP f i.inst_operands` >>
  rename1 `out.inst_operands = MAP g j.inst_operands` >>
  qexists_tac `g o f` >> simp[MAP_MAP_o] >>
  rpt conj_tac >- metis_tac[] >>
  rpt strip_tac >>
  `f (Label nm) = Label nm` by metis_tac[] >>
  drule_all inline_ptr_map_decode >> metis_tac[]
QED

Theorem inline_ptr_clone_step_map[local]:
  inliner_shape_ok_at shape C /\ MEM callee (reachable_ctx C).ctx_functions /\
  MEM src (fn_insts callee) /\ inline_inst_fields raw =
    inline_inst_fields (clone_instruction p (fn_labels callee) src) ==>
  inline_ptr_instruction_map (STRCAT p) src raw
Proof
  strip_tac >>
  simp[inline_ptr_instruction_map_def] >>
  qexists_tac `clone_operand p (fn_labels callee)` >>
  fs[inline_inst_fields_def, clone_instruction_def, clone_operand_def, SF ETA_ss] >>
  conj_tac >- (gen_tac >> Cases_on `MEM l (fn_labels callee)` >> simp[]) >>
  rpt strip_tac >> fs[decode_invoke_def, AllCaseEqs()] >>
  `~MEM nm (fn_labels callee)` by metis_tac[inliner_reachable_call_target_external_at] >>
  simp[]
QED

Theorem inline_ptr_return_step_origin[local]:
  (src.inst_opcode = RET \/ src.inst_opcode = RETFMP) /\
  raw_return_user_arity src = SOME (LENGTH outs) /\
  MEM ri (FST (rewrite_inline_inst args outs ret (clone_instruction p labs src) 0)) /\
  inline_inst_fields raw = inline_inst_fields ri ==>
  (raw.inst_opcode = JMP /\ raw.inst_outputs = [] /\ ?l. raw.inst_operands = [Label l]) \/
  (raw.inst_opcode = ASSIGN /\ (?op. raw.inst_operands = [op]) /\
    !v. MEM v raw.inst_outputs ==> MEM v outs)
Proof
  `!xs:operand list. !n k. k < LENGTH (FILTER (\op. ~is_label_op op) (TAKE n xs)) ==> k < n` by
    (rpt strip_tac >>
     mp_tac (Q.ISPECL [`\op. ~is_label_op op`, `TAKE n (xs:operand list)`] rich_listTheory.LENGTH_FILTER_LEQ) >>
     simp[LENGTH_TAKE_EQ] >> decide_tac) >>
  strip_tac >>
  `LENGTH src.inst_operands - 1 = LENGTH outs` by
    gvs[raw_return_user_arity_def, AllCaseEqs()] >>
  qpat_x_assum `MEM ri _` mp_tac >>
  fs[inline_inst_fields_def, rewrite_inline_inst_def, clone_instruction_def,
     is_param_opcode_iff, MEM_APPEND, indexedListsTheory.MEM_MAPi] >>
  strip_tac >> gvs[] >> metis_tac[EL_MEM]
QED

Theorem inline_ptr_return_operand[local]:
  (src.inst_opcode = RET \/ src.inst_opcode = RETFMP) /\
  MEM ri (FST (rewrite_inline_inst args outs ret (clone_instruction p labs src) 0)) /\
  inline_inst_fields raw = inline_inst_fields ri /\
  MEM (Var v) raw.inst_operands ==>
  ?u. v = STRCAT p u /\ MEM (Var u) src.inst_operands
Proof
  strip_tac >>
  qpat_x_assum `MEM ri _` mp_tac >>
  fs[inline_inst_fields_def, rewrite_inline_inst_def, clone_instruction_def,
     is_param_opcode_iff, MEM_APPEND, indexedListsTheory.MEM_MAPi] >>
  rpt strip_tac >> gvs[] >>
  `MEM (Var v) (MAP (clone_operand p labs) src.inst_operands)` by
    metis_tac[EL_MEM, MEM_FILTER, rich_listTheory.MEM_TAKE] >>
  fs[functionInlinerSiteShapeTheory.inline_da_clone_operand_var]
QED

Theorem inline_ptr_binding_step_origin[local]:
  param_layout_ok callee /\ IS_SOME (fn_retpc_param callee) /\ (!j. MEM j (fn_insts callee) ==> j.inst_opcode <> FMP_PARAM) /\
  LENGTH (fn_entry_insts callee) < dimword (:256) /\
  LENGTH args + 1 = LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts callee)) /\
  MEM src (fn_insts callee) /\ param_inst_at k src /\ k < LENGTH (args ++ [Lit 0w]) /\
  inline_inst_fields raw = inline_inst_fields (inline_ptr_bind (args ++ [Lit 0w]) p labs k src) ==>
  raw.inst_opcode = ASSIGN /\ raw.inst_outputs = MAP (STRCAT p) src.inst_outputs /\
  (src.inst_opcode = RETPC_PARAM /\ raw.inst_operands = [Lit 0w] \/
   src.inst_opcode = PARAM /\ ?idx. src.inst_operands = [Lit idx] /\
     w2n idx < LENGTH args /\ raw.inst_operands = [EL (w2n idx) args])
Proof
  strip_tac >>
  `k < LENGTH args + 1` by fs[] >>
  drule_all inline_ptr_retpc_binding_args >> strip_tac >>
  fs[inline_ptr_bind_def, clone_instruction_def, inline_inst_fields_def, SF ETA_ss,
     param_inst_at_def, arithmeticTheory.LESS_MOD, EL_APPEND_EQN]
QED

Definition inline_ptr_site_origin_def:
  inline_ptr_site_origin caller callee p call args j <=>
     (?i. MEM i (fn_insts caller) /\ inline_ptr_instruction_map I i j) \/
     (?i. MEM i (fn_insts callee) /\ i.inst_opcode <> PARAM /\
          inline_ptr_instruction_map (STRCAT p) i j) \/
     (j.inst_opcode = JMP /\ j.inst_outputs = [] /\ ?l. j.inst_operands = [Label l]) \/
     (j.inst_opcode = ASSIGN /\ (?op. j.inst_operands = [op]) /\
      (!v. MEM v j.inst_outputs ==> MEM v call.inst_outputs)) \/
     (?i. MEM i (fn_insts callee) /\ j.inst_opcode = ASSIGN /\
          j.inst_outputs = MAP (STRCAT p) i.inst_outputs /\
          (i.inst_opcode = RETPC_PARAM /\ j.inst_operands = [Lit 0w] \/
           i.inst_opcode = PARAM /\ ?idx. i.inst_operands = [Lit idx] /\
            w2n idx < LENGTH args /\ j.inst_operands = [EL (w2n idx) args]))
End

Theorem inline_ptr_fixup_origin[local]:
  (!j. MEM j (fn_insts raw) ==> inline_ptr_site_origin caller callee p call args j) /\
  MEM j (fn_insts (fix_inline_phis old new rb raw)) ==>
  inline_ptr_site_origin caller callee p call args j
Proof
  strip_tac >> Cases_on `j.inst_opcode = PHI`
  >- (`?i. MEM i (fn_insts raw) /\ i.inst_opcode = PHI /\
           (j = i \/ j = cfgTransform$subst_label_inst old new i)` by
       (fs[fn_insts_def, MEM_fn_insts_blocks_iff] >> drule_all inline_cfg_fix_phi_origin >>
        metis_tac[]) >>
      `inline_ptr_instruction_map I i j` by metis_tac[inline_ptr_phi_map] >>
      qpat_x_assum `!j. MEM j (fn_insts raw) ==> _` (drule_then mp_tac) >>
      simp[inline_ptr_site_origin_def] >> strip_tac >>
      metis_tac[inline_ptr_map_compose_fixup]) >>
  metis_tac[fix_inline_phis_nonphi_origin]
QED

Theorem inline_ptr_site_origins_observed_at[local]:
  inliner_shape_ok_at shape C /\ MEM caller (reachable_ctx C).ctx_functions /\
  MEM callee (reachable_ctx C).ctx_functions /\
  inline_one_site caller callee site ist = SOME (out,ist') /\
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,i) /\
  call = EL i (EL b caller.fn_blocks).bb_instructions /\
  call.inst_operands = Label callee.fn_name::args /\
  param_layout_ok callee /\ IS_SOME (fn_retpc_param callee) /\
  (!j. MEM j (fn_insts callee) ==> j.inst_opcode <> FMP_PARAM) /\ LENGTH (fn_entry_insts callee) < dimword (:256) /\
  LENGTH args + 1 = LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts callee)) /\
  p = inline_prefix ist.is_inline_count ==>
  !j. MEM j (fn_insts out) ==>
      inline_ptr_site_origin caller callee p call args j /\
      ((?i. MEM i (fn_insts caller) /\ inline_ptr_instruction_map I i j) \/
       (?i. MEM i (fn_insts callee) /\ inline_ptr_instruction_map (STRCAT p) i j) \/
       ((j.inst_opcode = JMP \/ j.inst_opcode = ASSIGN) /\
        !v. MEM (Var v) j.inst_operands ==>
          fn_obs caller v \/ ?u. v = STRCAT p u /\ fn_obs callee u))
Proof
  strip_tac >> drule functionInlinerWfTheory.find_invoke_site_indices >> strip_tac >>
  qabbrev_tac `bb = EL b caller.fn_blocks` >>
  qabbrev_tac `ret = return_block_label p ist.is_label_counter` >>
  qabbrev_tac `raw = SND (inline_call_site p ret ist.is_next_inst_id caller callee b i)` >>
  `oEL b caller.fn_blocks = SOME bb` by simp[oEL_THM, Abbr `bb`] >>
  `rotate_invoke_ops call.inst_operands = args ++ [Lit 0w]` by simp[rotate_invoke_ops_def] >>
  `LENGTH (args ++ [Lit 0w]) = LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts callee))` by simp[] >>
  `MEM call (fn_insts caller) /\ call.inst_opcode = INVOKE` by
    (unabbrev_all_tac >> fs[fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[EL_MEM]) >>
  `!j. MEM j (fn_insts raw) ==> inline_ptr_site_origin caller callee p call args j /\
      ((?i. MEM i (fn_insts caller) /\ inline_ptr_instruction_map I i j) \/
       (?i. MEM i (fn_insts callee) /\ inline_ptr_instruction_map (STRCAT p) i j) \/
       ((j.inst_opcode = JMP \/ j.inst_opcode = ASSIGN) /\
        !v. MEM (Var v) j.inst_operands ==>
          fn_obs caller v \/ ?u. v = STRCAT p u /\ fn_obs callee u))` by
    (gen_tac >> simp[Abbr `raw`] >> strip_tac >>
     drule_all inline_ptr_raw_origins >> strip_tac
     >- metis_tac[inline_ptr_site_origin_def, inline_ptr_caller_identity]
     >- (simp[inline_ptr_site_origin_def] >> metis_tac[]) >>
     `MEM ri (fn_insts_blocks (FST (rewrite_inline_blocks (args ++ [Lit 0w])
        call.inst_outputs ret (clone_function p callee).fn_blocks 0)))` by
       (qpat_x_assum `MEM ri (fn_insts_blocks _)` mp_tac >>
        `call = EL i bb.bb_instructions` by (unabbrev_all_tac >> metis_tac[]) >>
        qpat_assum `call = EL i bb.bb_instructions` (pure_once_rewrite_tac o single o SYM) >>
        qpat_assum `rotate_invoke_ops _ = _` (pure_once_rewrite_tac o single) >> simp[]) >>
     mp_tac (Q.INST [`fn` |-> `callee`, `args` |-> `args ++ [Lit 0w]`,
       `outs` |-> `call.inst_outputs`] inline_ptr_clone_parts) >>
     (impl_tac >- asm_rewrite_tac[]) >>
     disch_then (fn th => qpat_x_assum `MEM ri (fn_insts_blocks (FST
       (rewrite_inline_blocks (args ++ [Lit 0w]) _ _ _ _)))`
       (strip_assume_tac o EQ_MP th))
     >- (rename1 `MEM src (fn_insts callee)` >>
         Cases_on `src.inst_opcode = RET \/ src.inst_opcode = RETFMP`
         >- (`raw_return_user_arity src = SOME (LENGTH call.inst_outputs)` by
              metis_tac[site_return_arity_at] >>
             drule_all inline_ptr_return_step_origin >> strip_tac >>
             simp[inline_ptr_site_origin_def] >> conj_tac
             >- metis_tac[] >>
             disj2_tac >> disj2_tac >> simp[] >>
             rpt strip_tac >>
             `MEM (Var v) j.inst_operands` by simp[] >>
             drule_all inline_ptr_return_operand >>
             strip_tac >> disj2_tac >> qexists `u` >> simp[] >>
             irule (CONJUNCT1 fn_obs_rules) >> qexists `src` >> gvs[]) >>
         `inline_inst_fields j = inline_inst_fields (clone_instruction p (fn_labels callee) src)` by
           gvs[rewrite_inline_inst_def, clone_instruction_def, inline_inst_fields_def] >>
         `inline_ptr_instruction_map (STRCAT p) src j` by metis_tac[inline_ptr_clone_step_map] >>
         simp[inline_ptr_site_origin_def] >> metis_tac[is_param_opcode_iff]) >>
     qpat_x_assum `ri = inline_ptr_bind _ _ _ _ _` SUBST_ALL_TAC >>
     drule_all inline_ptr_binding_step_origin >> strip_tac >>
     (conj_tac >- (simp[inline_ptr_site_origin_def] >> metis_tac[]) >>
      simp[] >> disj2_tac >> disj2_tac >> simp[] >> rpt strip_tac >>
      disj1_tac >> irule (CONJUNCT1 fn_obs_rules) >> qexists `call` >>
      gvs[] >> metis_tac[EL_MEM])) >>
  qpat_x_assum `inline_one_site _ _ _ _ = _` mp_tac >>
  asm_rewrite_tac[inline_one_site_def, pairTheory.UNCURRY] >>
  Cases_on `inline_call_site p ret ist.is_next_inst_id caller callee b i` >>
  fs[] >>
  Cases_on `lookup_block ret raw.fn_blocks` >> gvs[] >>
  strip_tac >> gvs[] >> gen_tac >> strip_tac >> conj_tac
  >- metis_tac[inline_ptr_fixup_origin] >>
  Cases_on `j.inst_opcode = PHI`
  >- (`?i. MEM i (fn_insts r) /\ i.inst_opcode = PHI /\
           (j = i \/ j = cfgTransform$subst_label_inst bb.bb_label ret i)` by
       (fs[fn_insts_def, MEM_fn_insts_blocks_iff] >>
        drule_all inline_cfg_fix_phi_origin >> metis_tac[]) >>
      rename1 `MEM src (fn_insts r)` >>
      `inline_ptr_instruction_map I src j` by metis_tac[inline_ptr_phi_map] >>
      qpat_x_assum `!j. MEM j (fn_insts r) ==> _`
        (qspec_then `src` mp_tac) >> simp[] >> strip_tac >>
      gvs[] >> metis_tac[inline_ptr_map_compose_fixup]) >>
  drule_all fix_inline_phis_nonphi_origin >>
  qpat_x_assum `!j. MEM j (fn_insts r) ==> _`
    (qspec_then `j` mp_tac) >> simp[]
QED

Theorem inline_ptr_site_origins_observed[local]:
  inliner_shape_ok C /\ MEM caller (reachable_ctx C).ctx_functions /\
  MEM callee (reachable_ctx C).ctx_functions /\
  inline_one_site caller callee site ist = SOME (out,ist') /\
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,i) /\
  call = EL i (EL b caller.fn_blocks).bb_instructions /\
  call.inst_operands = Label callee.fn_name::args /\
  param_layout_ok callee /\ IS_SOME (fn_retpc_param callee) /\
  fn_ptr_ok P callee /\ LENGTH (fn_entry_insts callee) < dimword (:256) /\
  LENGTH args + 1 = LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts callee)) /\
  p = inline_prefix ist.is_inline_count ==>
  !j. MEM j (fn_insts out) ==>
      inline_ptr_site_origin caller callee p call args j /\
      ((?i. MEM i (fn_insts caller) /\ inline_ptr_instruction_map I i j) \/
       (?i. MEM i (fn_insts callee) /\ inline_ptr_instruction_map (STRCAT p) i j) \/
       ((j.inst_opcode = JMP \/ j.inst_opcode = ASSIGN) /\
        !v. MEM (Var v) j.inst_operands ==>
          fn_obs caller v \/ ?u. v = STRCAT p u /\ fn_obs callee u))
Proof
  strip_tac >>
  mp_tac (REWRITE_RULE [o2FunctionInlinerContractTheory.inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inline_ptr_site_origins_observed_at)) >>
  impl_tac >- (asm_rewrite_tac[] >> metis_tac[inline_ptr_no_fmp_param]) >>
  simp[]
QED

Theorem inline_ptr_site_instruction_origins[local]:
  inliner_shape_ok C /\ MEM caller (reachable_ctx C).ctx_functions /\
  MEM callee (reachable_ctx C).ctx_functions /\
  inline_one_site caller callee site ist = SOME (out,ist') /\
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,i) /\
  call = EL i (EL b caller.fn_blocks).bb_instructions /\
  call.inst_operands = Label callee.fn_name::args /\
  param_layout_ok callee /\ IS_SOME (fn_retpc_param callee) /\
  fn_ptr_ok P callee /\ LENGTH (fn_entry_insts callee) < dimword (:256) /\
  LENGTH args + 1 = LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts callee)) ==>
  !j. MEM j (fn_insts out) ==>
      inline_ptr_site_origin caller callee (inline_prefix ist.is_inline_count) call args j
Proof
  rpt strip_tac >>
  mp_tac (Q.INST [`p` |-> `inline_prefix ist.is_inline_count`] inline_ptr_site_origins_observed) >>
  simp[]
QED

Theorem inline_ptr_observed_map[local]:
  inline_ptr_instruction_map r i j /\ MEM i (fn_insts src) /\
  (!v. MEM v i.inst_outputs \/ MEM (Var v) i.inst_operands ==>
       (Q (r v) <=> fn_obs src v)) ==>
  (!v. j.inst_opcode = DALLOCA /\ MEM v j.inst_outputs ==> Q v) /\
  (!v. MEM (Var v) j.inst_operands /\
       ((j.inst_opcode <> ASSIGN /\ j.inst_opcode <> PHI) \/
        (?w. MEM w j.inst_outputs /\ Q w)) ==> Q v)
Proof
  simp[inline_ptr_instruction_map_def] >> strip_tac >>
  `!v. MEM (Var v) j.inst_operands <=> ?u. v = r u /\ MEM (Var u) i.inst_operands` by
    (gen_tac >> asm_rewrite_tac[] >> irule inline_ptr_mapped_var_mem >> simp[] >>
     mp_tac inline_ptr_operand_image >> simp[]) >>
  simp[MEM_MAP, PULL_EXISTS] >>
  conj_tac >- metis_tac[el 2 (CONJUNCTS fn_obs_rules)] >>
  rpt strip_tac
  >- metis_tac[CONJUNCT1 fn_obs_rules] >>
  rename1 `MEM out i.inst_outputs` >>
  `fn_obs src out` by metis_tac[] >>
  metis_tac[fn_obs_output_operand, IN_DEF]
QED

Theorem inline_ptr_obs_induct[local]:
  !g v. fn_obs g v ==>
  (!j. MEM j (fn_insts g) ==>
    (!w. j.inst_opcode = DALLOCA /\ MEM w j.inst_outputs ==> Q w) /\
    (!w. MEM (Var w) j.inst_operands /\
         ((j.inst_opcode <> ASSIGN /\ j.inst_opcode <> PHI) \/
          (?x. MEM x j.inst_outputs /\ Q x)) ==> Q w)) ==>
  Q v
Proof
  ho_match_mp_tac fn_obs_ind >> rpt strip_tac >> metis_tac[]
QED

Theorem inline_ptr_splice_observation[local]:
  (!j v. MEM j (fn_insts caller) /\ (MEM v j.inst_outputs \/ MEM (Var v) j.inst_operands) ==>
         !s. v <> STRCAT p s) /\
  (!j. MEM j (fn_insts out) ==>
    (?i. MEM i (fn_insts caller) /\ inline_ptr_instruction_map I i j) \/
    (?i. MEM i (fn_insts callee) /\ inline_ptr_instruction_map (STRCAT p) i j) \/
    ((j.inst_opcode = JMP \/ j.inst_opcode = ASSIGN) /\
     !v. MEM (Var v) j.inst_operands ==>
       fn_obs caller v \/ ?u. v = STRCAT p u /\ fn_obs callee u)) ==>
  (!i v. MEM i (fn_insts caller) /\ MEM v i.inst_outputs /\
      v IN fn_obs out ==> v IN fn_obs caller) /\
  (!i v. MEM i (fn_insts callee) /\ MEM v i.inst_outputs /\
      STRCAT p v IN fn_obs out ==> v IN fn_obs callee)
Proof
  strip_tac >>
  `!v s. fn_obs caller v ==> v <> STRCAT p s` by
    (gen_tac >> gen_tac >> simp[Once fn_obs_cases] >> metis_tac[]) >>
  qabbrev_tac `Q = \v. fn_obs caller v \/ ?u. v = STRCAT p u /\ fn_obs callee u` >>
  `!v. fn_obs out v ==> Q v` by
    (gen_tac >> strip_tac >>
     drule (Q.INST [`Q` |-> `Q`] inline_ptr_obs_induct) >>
     disch_then irule >> gen_tac >> strip_tac >>
     qpat_x_assum `!j. MEM j (fn_insts out) ==> _` (drule_then strip_assume_tac)
     >- (irule (Q.INST [`r` |-> `I`, `src` |-> `caller`] inline_ptr_observed_map) >>
         qexistsl [`caller`, `i`] >> simp[Abbr `Q`] >> metis_tac[])
     >- (irule (Q.INST [`r` |-> `STRCAT p`, `src` |-> `callee`] inline_ptr_observed_map) >>
         qexistsl [`callee`, `i`, `p`] >>
         simp[Abbr `Q`, stringTheory.STRCAT_11] >> metis_tac[]) >>
     gvs[Abbr `Q`]) >>
  fs[Abbr `Q`] >> rpt conj_tac >> rpt strip_tac >>
  metis_tac[IN_DEF, stringTheory.STRCAT_11]
QED

Theorem inline_ptr_param_writer_at[local]:
  inliner_shape_ok_at shape C /\ MEM callee (reachable_ctx C).ctx_functions /\
  MEM i (fn_insts callee) /\ i.inst_opcode = PARAM /\ inst_output i = SOME s /\
  MEM j (fn_insts callee) /\ inst_output j = SOME s ==>
  i = j
Proof
  strip_tac >>
  `MEM s i.inst_outputs /\ MEM s j.inst_outputs` by
    gvs[inst_output_def, AllCaseEqs()] >>
  `LENGTH (FILTER (\i. MEM s i.inst_outputs) (fn_insts callee)) = 1` by
    (Cases_on `shape` >> fs[o2FunctionInlinerContractTheory.inliner_shape_ok_at_def, inliner_shape_ok_def, EVERY_MEM,
                         MEM_FLAT, MEM_MAP, MEM_FILTER, PULL_EXISTS] >>
     metis_tac[]) >>
  Cases_on `FILTER (\i. MEM s i.inst_outputs) (fn_insts callee)` >> gvs[] >>
  `MEM i (FILTER (\i. MEM s i.inst_outputs) (fn_insts callee)) /\
   MEM j (FILTER (\i. MEM s i.inst_outputs) (fn_insts callee))` by simp[MEM_FILTER] >>
  gvs[]
QED

Theorem inline_ptr_param_writer[local]:
  inliner_shape_ok C /\ MEM callee (reachable_ctx C).ctx_functions /\
  MEM i (fn_insts callee) /\ i.inst_opcode = PARAM /\ inst_output i = SOME s /\
  MEM j (fn_insts callee) /\ inst_output j = SOME s ==>
  i = j
Proof
  strip_tac >>
  `MEM s i.inst_outputs /\ MEM s j.inst_outputs` by
    gvs[inst_output_def, AllCaseEqs()] >>
  `LENGTH (FILTER (\i. MEM s i.inst_outputs) (fn_insts callee)) = 1` by
    (fs[inliner_shape_ok_def, EVERY_MEM, MEM_FLAT, MEM_MAP, MEM_FILTER, PULL_EXISTS] >>
     metis_tac[]) >>
  Cases_on `FILTER (\i. MEM s i.inst_outputs) (fn_insts callee)` >> gvs[] >>
  `MEM i (FILTER (\i. MEM s i.inst_outputs) (fn_insts callee)) /\
   MEM j (FILTER (\i. MEM s i.inst_outputs) (fn_insts callee))` by simp[MEM_FILTER] >>
  gvs[]
QED

Theorem inline_ptr_param_not_alloc_at[local]:
  inliner_shape_ok_at shape C /\ MEM callee (reachable_ctx C).ctx_functions /\
  inline_ptr_param_origin P callee s k ==>
  s NOTIN alloca_roots callee /\ s NOTIN inline_dalloca_roots callee /\
  !l. inline_ptr_param_origin P callee s l ==> k = l
Proof
  simp[inline_ptr_param_origin_def, alloca_roots_def, inline_dalloca_roots_def] >>
  rpt strip_tac
  >- (`i = inst` by metis_tac[inline_ptr_param_writer_at] >> gvs[])
  >- (`i = i'` by metis_tac[inline_ptr_param_writer_at] >> gvs[]) >>
  `i = i'` by metis_tac[inline_ptr_param_writer_at] >> gvs[]
QED

Theorem inline_ptr_param_not_alloc[local]:
  inliner_shape_ok C /\ MEM callee (reachable_ctx C).ctx_functions /\
  inline_ptr_param_origin P callee s k ==>
  s NOTIN alloca_roots callee /\ s NOTIN inline_dalloca_roots callee /\
  !l. inline_ptr_param_origin P callee s l ==> k = l
Proof
  simp[inline_ptr_param_origin_def, alloca_roots_def, inline_dalloca_roots_def] >>
  rpt strip_tac
  >- (`i = inst` by metis_tac[inline_ptr_param_writer] >> gvs[])
  >- (`i = i'` by metis_tac[inline_ptr_param_writer] >> gvs[]) >>
  `i = i'` by metis_tac[inline_ptr_param_writer] >> gvs[]
QED

Definition inline_ptr_spliced_root_def:
  inline_ptr_spliced_root P caller callee args p s a <=>
    ((s IN alloca_roots callee \/ s IN inline_dalloca_roots callee) /\ a = STRCAT p s) \/
    ?k u. inline_ptr_param_origin P callee s k /\ k < LENGTH args /\
      EL k args = Var u /\ a IN ptr_roots P caller /\
      u IN pointer_derived_vars caller {a}
End

Theorem inline_ptr_effective_param[local]:
  inliner_shape_ok C /\ MEM callee (reachable_ctx C).ctx_functions /\
  MEM call (fn_insts caller) /\ call.inst_operands = Label callee.fn_name::args /\
  (!i v. MEM i (fn_insts caller) /\ (MEM v i.inst_outputs \/ MEM (Var v) i.inst_operands) ==>
    !s. v <> STRCAT p s) /\
  ptr_roots P out = ptr_roots P caller UNION
      IMAGE (STRCAT p) (alloca_roots callee UNION inline_dalloca_roots callee) /\
  (!s k. inline_ptr_param_origin P callee s k ==> k < LENGTH args) /\
  (!k. k < LENGTH args ==> (k IN P callee.fn_name <=>
      ?u. EL k args = Var u /\ u IN fn_pv P caller)) /\
  FILTER (\i. i.inst_opcode = PARAM) (fn_insts out) =
    FILTER (\i. i.inst_opcode = PARAM) (fn_insts caller) ==>
  (!s k l. inline_ptr_param_origin P callee s k /\ inline_ptr_param_origin P callee s l ==> k = l) /\
  (!s k. inline_ptr_param_origin P callee s k ==> STRCAT p s NOTIN ptr_roots P out) /\
  (!s. s IN ptr_roots P callee ==>
       ((!a b. inline_ptr_spliced_root P caller callee args p s a /\
          inline_ptr_spliced_root P caller callee args p s b ==> a = b) /\
        (!a i. inline_ptr_spliced_root P caller callee args p s a /\ MEM i (fn_insts out) /\ i.inst_opcode = PARAM ==>
               inst_output i <> SOME a)) \/
       (?i idx u. MEM i (fn_insts callee) /\ i.inst_opcode = PARAM /\
                  i.inst_operands = [Lit idx] /\ w2n idx IN P callee.fn_name /\
                  inst_output i = SOME s /\ w2n idx < LENGTH args /\
                  EL (w2n idx) args = Var u /\
                  !r. inline_ptr_spliced_root P caller callee args p s r ==> r IN ptr_roots P caller /\
                                u IN pointer_derived_vars caller {r}))
Proof
  strip_tac >> simp[inline_ptr_spliced_root_def] >> rpt conj_tac
  >- metis_tac[inline_ptr_param_not_alloc]
  >- (rpt strip_tac >> drule_all inline_ptr_param_not_alloc >> strip_tac >>
      `!a s. a IN ptr_roots P caller ==> a <> STRCAT p s` by metis_tac[inline_ptr_roots_are_outputs] >>
      gvs[stringTheory.STRCAT_11] >> metis_tac[]) >>
  gen_tac >> disch_tac >> Cases_on `?k. inline_ptr_param_origin P callee s k`
  >- (pop_assum strip_assume_tac >> drule_all inline_ptr_param_not_alloc >> strip_tac >>
      `k < LENGTH args` by metis_tac[] >>
      `?u. EL k args = Var u /\ u IN fn_pv P caller` by
        (fs[inline_ptr_param_origin_def] >> metis_tac[]) >>
      disj2_tac >> qpat_assum `inline_ptr_param_origin P callee s k`
        (strip_assume_tac o REWRITE_RULE [inline_ptr_param_origin_def]) >>
      qexistsl_tac [`i`,`idx`,`u`] >> gvs[] >>
      gen_tac >> strip_tac >>
      rename1 `inline_ptr_param_origin P callee s l` >>
      `l = w2n idx` by metis_tac[] >> gvs[]) >>
  disj1_tac >> fs[] >>
  rpt gen_tac >> strip_tac >> gvs[] >>
  `MEM i (FILTER (\i. i.inst_opcode = PARAM) (fn_insts out))` by simp[MEM_FILTER] >>
  `MEM i (fn_insts caller)` by metis_tac[MEM_FILTER] >>
  strip_tac >> `MEM (STRCAT p s) i.inst_outputs` by gvs[inst_output_def, AllCaseEqs()] >>
  metis_tac[]
QED

Theorem inline_ptr_forced_positions[local]:
  inline_one_site caller callee site ist = SOME (out,ist') ==>
  out.fn_forced_alloc_positions = caller.fn_forced_alloc_positions
Proof
  Cases_on `find_invoke_site callee.fn_name site caller.fn_blocks 0` >>
  simp[inline_one_site_def, pairTheory.UNCURRY] >> PairCases_on `x` >> simp[] >>
  `!p r n b i. (SND (inline_call_site p r n caller callee b i)).fn_forced_alloc_positions =
       caller.fn_forced_alloc_positions` by
    (rpt gen_tac >> Cases_on `oEL b caller.fn_blocks` >>
     simp[inline_call_site_def, LET_THM, pairTheory.UNCURRY]) >>
  simp[AllCaseEqs()] >> rpt strip_tac >> gvs[fix_inline_phis_def]
QED

Triviality inline_ptr_split_count:
  !b bbs bb i jmp Q.
    oEL b bbs = SOME bb /\ i < LENGTH bb.bb_instructions /\
    ~Q (EL i bb.bb_instructions) /\ ~Q jmp ==>
    LENGTH (FILTER Q (fn_insts_blocks (LUPDATE
      (bb with bb_instructions := TAKE i bb.bb_instructions ++ [jmp]) b bbs))) +
    LENGTH (FILTER Q (DROP (SUC i) bb.bb_instructions)) =
    LENGTH (FILTER Q (fn_insts_blocks bbs))
Proof
  Induct >> Cases_on `bbs` >>
  simp[oEL_THM, LUPDATE_def, venomFnInstsProofsTheory.fn_insts_blocks_flat,
       FILTER_APPEND_DISTRIB] >>
  rpt strip_tac
  >- (`h.bb_instructions = TAKE i h.bb_instructions ++
         EL i h.bb_instructions :: DROP (SUC i) h.bb_instructions` by
       metis_tac[TAKE_DROP, rich_listTheory.DROP_CONS_EL] >>
      qpat_assum `h.bb_instructions = _`
        (fn th => CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [th]))) >>
      simp[FILTER_APPEND_DISTRIB] >> decide_tac) >>
  first_x_assum (qspecl_then [`t`,`EL b t`,`i`,`jmp`,`Q`] mp_tac) >>
  simp[oEL_THM, venomFnInstsProofsTheory.fn_insts_blocks_flat] >> decide_tac
QED

Triviality inline_ptr_rewrite_dalloca:
  !xs k.
    FILTER (\i. i.inst_opcode = DALLOCA /\ MEM v i.inst_outputs)
      (FST (rewrite_inline_insts args outs ret xs k)) =
    FILTER (\i. i.inst_opcode = DALLOCA /\ MEM v i.inst_outputs) xs
Proof
  Induct >- simp[rewrite_inline_insts_def] >>
  rpt gen_tac >>
  `FILTER (\i. i.inst_opcode = DALLOCA /\ MEM v i.inst_outputs)
      (FST (rewrite_inline_inst args outs ret h k)) =
    FILTER (\i. i.inst_opcode = DALLOCA /\ MEM v i.inst_outputs) [h]` by
    (Cases_on `is_param_opcode h.inst_opcode` >>
     Cases_on `k < LENGTH args` >>
     Cases_on `h.inst_opcode = RET \/ h.inst_opcode = RETFMP` >>
     gvs[rewrite_inline_inst_def, is_param_opcode_iff, FILTER_APPEND_DISTRIB,
         FILTER_EQ_NIL, EVERY_MEM, indexedListsTheory.MEM_MAPi, PULL_EXISTS]) >>
  Cases_on `rewrite_inline_inst args outs ret h k` >>
  simp[rewrite_inline_insts_def, pairTheory.UNCURRY, FILTER_APPEND_DISTRIB] >>
  fs[COND_RAND]
QED

Triviality inline_ptr_rewrite_blocks_dalloca:
  !bbs k.
    FILTER (\i. i.inst_opcode = DALLOCA /\ MEM v i.inst_outputs)
      (fn_insts_blocks (FST (rewrite_inline_blocks args outs ret bbs k))) =
    FILTER (\i. i.inst_opcode = DALLOCA /\ MEM v i.inst_outputs) (fn_insts_blocks bbs)
Proof
  Induct >>
  simp[rewrite_inline_blocks_def, rewrite_inline_block_def, fn_insts_blocks_def,
       pairTheory.UNCURRY, FILTER_APPEND_DISTRIB, inline_ptr_rewrite_dalloca]
QED

Triviality inline_ptr_dalloca_count_fields:
  LENGTH (FILTER (\(op,args,outs). op = DALLOCA /\ MEM v outs) (MAP inline_ptr_fields xs)) =
  LENGTH (FILTER (\i. i.inst_opcode = DALLOCA /\ MEM v i.inst_outputs) xs)
Proof
  simp[rich_listTheory.FILTER_MAP, combinTheory.o_DEF, inline_ptr_fields_def]
QED

Triviality inline_ptr_dalloca_count_raw:
  oEL b caller.fn_blocks = SOME bb /\ k < LENGTH bb.bb_instructions /\
  (EL k bb.bb_instructions).inst_opcode = INVOKE ==>
  LENGTH (FILTER (\i. i.inst_opcode = DALLOCA /\ MEM v i.inst_outputs)
    (fn_insts (SND (inline_call_site p ret n caller callee b k)))) =
  LENGTH (FILTER (\i. i.inst_opcode = DALLOCA /\ MEM v i.inst_outputs) (fn_insts caller)) +
  LENGTH (FILTER (\i. i.inst_opcode = DALLOCA /\ MEM v i.inst_outputs)
    (fn_insts (clone_function p callee)))
Proof
  strip_tac >> drule inline_call_site_blocks >>
  disch_then (qspecl_then [`ret`,`p`,`n`,`k`,`callee`] assume_tac) >>
  `!bs. MAP inline_ptr_fields (fn_insts_blocks (SND (renumber_inline_blocks (SUC n) bs))) =
      MAP inline_ptr_fields (fn_insts_blocks bs)` by
    (gen_tac >> irule inline_renumber_inst_projection >> simp[inline_ptr_fields_def]) >>
  `!bs. LENGTH (FILTER (\i. i.inst_opcode = DALLOCA /\ MEM v i.inst_outputs)
          (fn_insts_blocks (SND (renumber_inline_blocks (SUC n) bs)))) =
        LENGTH (FILTER (\i. i.inst_opcode = DALLOCA /\ MEM v i.inst_outputs) (fn_insts_blocks bs))` by
    asm_simp_tac bool_ss [GSYM inline_ptr_dalloca_count_fields] >>
  `!xs ys. fn_insts_blocks (xs ++ ys) = fn_insts_blocks xs ++ fn_insts_blocks ys` by
    simp[venomFnInstsProofsTheory.fn_insts_blocks_flat, FLAT_APPEND, MAP_APPEND] >>
  simp[fn_insts_def, FILTER_APPEND_DISTRIB, inline_ptr_rewrite_blocks_dalloca,
       Once fn_insts_blocks_def] >>
  qmatch_goalsub_abbrev_tac `LUPDATE (bb with bb_instructions := TAKE k _ ++ [jmp]) b _` >>
  qspecl_then [`b`, `caller.fn_blocks`, `bb`, `k`, `jmp`,
    `\i. i.inst_opcode = DALLOCA /\ MEM v i.inst_outputs`] mp_tac inline_ptr_split_count >>
  simp[Abbr `jmp`, fn_insts_blocks_def]
QED

Triviality inline_ptr_dalloca_count_splice:
  inline_one_site caller callee site ist = SOME (out,ist') ==>
  LENGTH (FILTER (\i. i.inst_opcode = DALLOCA /\ MEM v i.inst_outputs) (fn_insts out)) =
  LENGTH (FILTER (\i. i.inst_opcode = DALLOCA /\ MEM v i.inst_outputs) (fn_insts caller)) +
  LENGTH (FILTER (\i. i.inst_opcode = DALLOCA /\ MEM v i.inst_outputs)
    (fn_insts (clone_function (inline_prefix ist.is_inline_count) callee)))
Proof
  strip_tac >> drule functionInlinerWfTheory.inline_one_site_cases >> strip_tac >>
  drule functionInlinerWfTheory.find_invoke_site_indices >> simp[] >> strip_tac >>
  gvs[oEL_THM] >>
  simp_tac bool_ss [GSYM inline_ptr_dalloca_count_fields, inline_ptr_fields_fix_phis] >>
  simp_tac bool_ss [inline_ptr_dalloca_count_fields] >>
  rename1 `find_invoke_site _ _ _ _ = SOME (bid,iid)` >>
  mp_tac (Q.INST [`bb` |-> `EL bid caller.fn_blocks`, `b` |-> `bid`, `k` |-> `iid`,
    `p` |-> `inline_prefix ist.is_inline_count`, `n` |-> `ist.is_next_inst_id`,
    `ret` |-> `return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter`]
    inline_ptr_dalloca_count_raw) >>
  simp[oEL_THM]
QED

Triviality inline_ptr_dalloca_count_clone:
  LENGTH (FILTER (\i. i.inst_opcode = DALLOCA /\ MEM v i.inst_outputs)
    (fn_insts (clone_function p fn))) =
  LENGTH (FILTER (\i. i.inst_opcode = DALLOCA /\ MEM v (MAP (STRCAT p) i.inst_outputs))
    (fn_insts fn))
Proof
  simp[fn_insts_def, clone_function_def] >>
  Q.SPEC_TAC (`fn.fn_blocks`,`bbs`) >> Induct >>
  simp[fn_insts_blocks_def, clone_basic_block_def, FILTER_APPEND_DISTRIB,
       rich_listTheory.FILTER_MAP, combinTheory.o_DEF, clone_instruction_def] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[]
QED

Triviality inline_ptr_single_restore_writer:
  FILTER (\i. MEM v i.inst_outputs) xs = [d] /\
  d.inst_opcode = DALLOCA /\ d.inst_outputs = [v] ==>
  LENGTH (FILTER (\i. i.inst_opcode = DALLOCA /\ MEM v i.inst_outputs) xs) = 1 /\
  (!i. MEM i xs /\ MEM v i.inst_outputs ==> i.inst_opcode = DALLOCA /\ i.inst_outputs = [v])
Proof
  strip_tac >>
  `FILTER (\i. i.inst_opcode = DALLOCA /\ MEM v i.inst_outputs) xs =
    FILTER (\i. i.inst_opcode = DALLOCA) (FILTER (\i. MEM v i.inst_outputs) xs)` by
    simp[rich_listTheory.FILTER_FILTER] >>
  simp[] >> gen_tac >> strip_tac >>
  `MEM i (FILTER (\j. MEM v j.inst_outputs) xs)` by simp[MEM_FILTER] >>
  qpat_x_assum `MEM i (FILTER _ _)` mp_tac >>
  asm_simp_tac bool_ss [MEM] >> metis_tac[]
QED

Triviality inline_ptr_restore_writer_join:
  ~MEM v call.inst_outputs /\
  (!j. MEM j (fn_insts out) ==> inline_ptr_site_origin caller callee p call args j) /\
  (!i. MEM i (fn_insts caller) /\ MEM v i.inst_outputs ==>
       i.inst_opcode = DALLOCA /\ i.inst_outputs = [v]) /\
  (!i. MEM i (fn_insts callee) /\ MEM v (MAP (STRCAT p) i.inst_outputs) ==>
       i.inst_opcode = DALLOCA /\ MAP (STRCAT p) i.inst_outputs = [v]) ==>
  !j. MEM j (fn_insts out) /\ MEM v j.inst_outputs ==>
      j.inst_opcode = DALLOCA /\ j.inst_outputs = [v]
Proof
  strip_tac >> gen_tac >> strip_tac >>
  first_x_assum drule >>
  simp[inline_ptr_site_origin_def, inline_ptr_instruction_map_def, PULL_EXISTS] >>
  strip_tac >> gvs[] >> metis_tac[]
QED

Theorem inline_ptr_splice_pre_fmp:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  pre_fmp_syntax_ok caller /\ pre_fmp_syntax_ok callee /\
  MEM call (fn_insts caller) /\ call.inst_opcode = INVOKE /\
  (!i u. MEM i (fn_insts caller) /\ (MEM u i.inst_outputs \/ MEM (Var u) i.inst_operands) ==>
         !s. u <> STRCAT (inline_prefix ist.is_inline_count) s) /\
  (!i. MEM i (fn_insts out) ==>
       inline_ptr_site_origin caller callee (inline_prefix ist.is_inline_count) call args i) ==>
  pre_fmp_syntax_ok out
Proof
  strip_tac >> irule pre_fmp_syntax_ok_intro >> gen_tac >> strip_tac >>
  rename1 `MEM close (fn_insts out)` >>
  qabbrev_tac `p = inline_prefix ist.is_inline_count` >>
  `?v. close.inst_opcode = SETFMP /\ close.inst_outputs = [] /\
       close.inst_operands = [Var v] /\ ~MEM v call.inst_outputs /\
       LENGTH (FILTER (\i. i.inst_opcode = DALLOCA /\ MEM v i.inst_outputs)
         (fn_insts caller)) +
       LENGTH (FILTER (\i. i.inst_opcode = DALLOCA /\ MEM v (MAP (STRCAT p) i.inst_outputs))
         (fn_insts callee)) = 1 /\
       (!i. MEM i (fn_insts caller) /\ MEM v i.inst_outputs ==>
            i.inst_opcode = DALLOCA /\ i.inst_outputs = [v]) /\
       (!i. MEM i (fn_insts callee) /\ MEM v (MAP (STRCAT p) i.inst_outputs) ==>
            i.inst_opcode = DALLOCA /\ MAP (STRCAT p) i.inst_outputs = [v])` suffices_by
    (disch_then (qx_choose_then `v` strip_assume_tac) >> simp[] >>
     mp_tac inline_ptr_restore_writer_join >> (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
     `FILTER (\i. MEM v i.inst_outputs) (fn_insts out) =
       FILTER (\i. i.inst_opcode = DALLOCA /\ MEM v i.inst_outputs) (fn_insts out)` by
       (simp[rich_listTheory.FILTER_EQ] >> metis_tac[]) >>
     `LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts out)) = 1` by
       (mp_tac (Q.INST [`v` |-> `v`] inline_ptr_dalloca_count_splice) >>
        simp[inline_ptr_dalloca_count_clone, GSYM markerTheory.Abbrev_def]) >>
     qpat_x_assum `LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts out)) = 1` mp_tac >>
     simp[LENGTH_EQ_NUM_compute] >> disch_then (qx_choose_then `d` assume_tac) >>
     `MEM d (fn_insts out) /\ MEM v d.inst_outputs` by
       (qpat_assum `FILTER _ (fn_insts out) = [d]`
          (mp_tac o AP_TERM ``MEM (d:instruction)``) >> simp[MEM_FILTER] >> metis_tac[]) >>
     metis_tac[]) >>
  `close.inst_opcode <> JMP /\ close.inst_opcode <> ASSIGN` by
    fs[pre_fmp_opcode_def] >>
  `(?src. MEM src (fn_insts caller) /\ inline_ptr_instruction_map I src close) \/
   (?src. MEM src (fn_insts callee) /\ inline_ptr_instruction_map (STRCAT p) src close)` by
    (qpat_x_assum `!i. MEM i (fn_insts out) ==> _`
       (qspec_then `close` mp_tac) >> simp[inline_ptr_site_origin_def] >> metis_tac[]) >>
  `close.inst_opcode = src.inst_opcode` by fs[inline_ptr_instruction_map_def] >>
  `src.inst_opcode = SETFMP` by metis_tac[pre_fmp_syntax_ok_opcode] >>
  drule_all pre_fmp_syntax_ok_restore >> strip_tac >>
  drule_all inline_ptr_single_restore_writer >> strip_tac
  >- (qexists_tac `v` >> fs[inline_ptr_instruction_map_def, MEM_MAP] >>
      `~MEM v call.inst_outputs` by
        (qpat_assum `!i. MEM i (fn_insts caller) /\ MEM v i.inst_outputs ==> _`
           (qspec_then `call` mp_tac) >> simp[]) >>
      `!s. v <> STRCAT p s` by metis_tac[MEM] >>
      simp[FILTER_EQ_NIL, EVERY_MEM, MEM_MAP]) >>
  qexists_tac `STRCAT p v` >>
  fs[inline_ptr_instruction_map_def, MEM_MAP] >>
  `!i. MEM i (fn_insts caller) ==> ~MEM (STRCAT p v) i.inst_outputs` by metis_tac[] >>
  `!i. MEM (STRCAT p v) (MAP (STRCAT p) i.inst_outputs) <=> MEM v i.inst_outputs` by
    simp[MEM_MAP, stringTheory.STRCAT_11] >>
  asm_simp_tac (srw_ss()) [FILTER_EQ_NIL, EVERY_MEM] >>
  metis_tac[]
QED

Theorem inline_ptr_splice_join[local]:
  !W. inliner_shape_ok C /\ inliner_site_fresh C ist /\
  MEM caller (reachable_ctx C).ctx_functions /\ MEM callee (reachable_ctx C).ctx_functions /\
  inline_one_site caller callee site ist = SOME (out,ist') /\
  fn_ptr_ok P caller /\ fn_ptr_ok P callee /\
  EVERY (\i. i.inst_opcode <> SETFMP) (fn_insts caller) /\
  EVERY (\i. i.inst_opcode <> SETFMP) (fn_insts callee) /\
  LENGTH (fn_entry_insts callee) < dimword (:256) /\
  inline_ptr_ok P W (C with ctx_functions := [caller]) /\
  inline_ptr_ok P W (C with ctx_functions := [callee]) ==>
  fn_ptr_ok P out /\ inline_ptr_ok P W (C with ctx_functions := [out])
Proof
  qx_gen_tac `writes` >> strip_tac >> drule_all inline_ptr_selected_site >> strip_tac >>
  qabbrev_tac `p = inline_prefix ist.is_inline_count` >>
  `!j v. MEM j (fn_insts caller) /\ (MEM v j.inst_outputs \/ MEM (Var v) j.inst_operands) ==>
         !s. v <> STRCAT p s` by metis_tac[inline_ptr_caller_var_fresh, markerTheory.Abbrev_def] >>
  `!k. k < LENGTH args ==>
      (k IN P callee.fn_name <=> ?u. EL k args = Var u /\ u IN fn_pv P caller) /\
      (k IN writes callee.fn_name ==>
       inline_ptr_single_root P caller (EL k args) /\
       inline_param_reach_ok P writes caller (EL k args))` by
    (mp_tac (Q.INST [`nm` |-> `callee.fn_name`] (Q.SPEC `writes` inline_splice_invoke_selected)) >>
     asm_rewrite_tac[]) >>
  drule_all inline_one_site_signatures >> strip_tac >>
  `out.fn_name = caller.fn_name /\ out.fn_forced_alloc_positions = caller.fn_forced_alloc_positions` by
    metis_tac[inline_one_site_name, inline_ptr_forced_positions] >>
  `!s k. inline_ptr_param_origin P callee s k ==> k < LENGTH args` by
    metis_tac[inline_ptr_param_origin_bound] >>
  `p = inline_prefix ist.is_inline_count` by simp[Abbr `p`] >>
  `!k. k < LENGTH args ==> (k IN P callee.fn_name <=>
         ?u. EL k args = Var u /\ u IN fn_pv P caller)` by metis_tac[] >>
  mp_tac inline_ptr_join_closures >> (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
  mp_tac inline_ptr_effective_param >> (impl_tac >- asm_rewrite_tac[]) >>
  simp_tac bool_ss [inline_ptr_spliced_root_def] >> strip_tac >>
  mp_tac inline_ptr_site_origins_observed >> (impl_tac >- asm_rewrite_tac[]) >>
  strip_tac >>
  mp_tac inline_ptr_site_instruction_origins >> (impl_tac >- asm_rewrite_tac[]) >>
  qpat_assum `p = inline_prefix _` (pure_once_rewrite_tac o single o SYM) >>
  strip_tac >>
  mp_tac inline_ptr_splice_observation >> (impl_tac >- metis_tac[]) >>
  strip_tac >>
  conj_tac
  >- (mp_tac (Q.SPEC `writes` (Q.INST [`g` |-> `out`, `siteinst` |-> `call`, `r` |-> `STRCAT p`]
           inline_splice_fn_ptr_from_closure)) >>
      (impl_tac >-
        (pure_rewrite_tac[stringTheory.STRCAT_11, GSYM inline_ptr_site_origin_def] >>
         qpat_x_assum `p = inline_prefix _` (pure_once_rewrite_tac o single o SYM) >>
         qpat_x_assum `call = EL _ _` (pure_once_rewrite_tac o single o SYM) >>
         qpat_x_assum `ptr_roots P out = _` kall_tac >>
         qpat_x_assum `alloca_roots out = _` kall_tac >>
         asm_rewrite_tac[] >>
         rpt conj_tac
         >- metis_tac[]
         >- (qpat_assum `inline_ptr_ok P writes (_ with ctx_functions := [callee])` mp_tac >>
             simp_tac bool_ss [inline_ptr_ok_singleton_checks] >> metis_tac[])
         >- (rpt gen_tac >> strip_tac >>
             `!s. v <> STRCAT p s` by metis_tac[] >> metis_tac[])
         >> (rpt gen_tac >> strip_tac >>
             qpat_assum `!v. (STRCAT p v IN fn_pv P out <=> _) /\ _`
               (qspec_then `v` mp_tac) >> metis_tac[]))) >>
      simp[]) >>
  irule (Q.SPEC `writes` inline_splice_ptr_checks_from_closure) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`\s a. ((s IN alloca_roots callee \/ s IN inline_dalloca_roots callee) /\
                       a = STRCAT p s) \/
        ?k u. inline_ptr_param_origin P callee s k /\ k < LENGTH args /\
              EL k args = Var u /\ a IN ptr_roots P caller /\
              u IN pointer_derived_vars caller {a}`,
        `args`, `call`, `callee`, `caller`, `ist`, `ist'`, `p`, `site`] >>
  qpat_x_assum `Abbrev _` kall_tac >>
  qpat_x_assum `p = inline_prefix _` (assume_tac o SYM) >>
  qpat_x_assum `call = EL _ _` kall_tac >>
  qpat_x_assum `ptr_roots P out = _` kall_tac >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  asm_rewrite_tac[] >>
  rpt gen_tac >> strip_tac >>
  `!s. v <> STRCAT p s` by metis_tac[] >>
  metis_tac[]
QED

Theorem inline_ptr_project_splice[local]:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  inliner_shape_ok C /\ inliner_site_fresh C ist /\
  MEM caller (reachable_ctx C).ctx_functions /\
  MEM callee (reachable_ctx C).ctx_functions /\ fn_ptr_ok P out ==>
  fn_ptr_ok P (reachable_fn out)
Proof
  strip_tac >>
  drule_all inline_one_site_syntax_from_context >> strip_tac >>
  drule_all inline_one_site_cfg_transport >> simp_tac bool_ss [LET_THM] >> strip_tac >>
  drule_all inline_one_site_defs_reach_uses >> strip_tac >>
  irule inline_ptr_reachable_from_defs >> asm_rewrite_tac[]
QED

Theorem inline_ptr_ok_all_singletons[local]:
  !P W C D. inline_ptr_ok P W C <=>
  !fn. MEM fn C.ctx_functions ==> inline_ptr_ok P W (D with ctx_functions := [fn])
Proof
  simp[inline_ptr_ok_def, EVERY_MEM]
QED

Theorem inline_at_site_ptr_ok:
  !P W.
  inline_at_site reach callee site_id C.ctx_functions ist = (fns,ist') /\
  MEM callee (reachable_ctx C).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
  inliner_shape_ok C /\ inliner_site_fresh C ist /\
  EVERY (\fn. EVERY (\inst. inst.inst_opcode <> SETFMP) (fn_insts fn))
    (reachable_ctx C).ctx_functions /\
  EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
    (reachable_ctx C).ctx_functions /\
  (!nm. W nm SUBSET P nm) /\
  EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn))
    C.ctx_functions /\
  inline_ptr_ok P W (reachable_ctx C) ==>
  EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn)) fns /\
  inline_ptr_ok P W (reachable_ctx (C with ctx_functions := fns))
Proof
  map_every qx_gen_tac [`P`, `writes`] >> strip_tac >>
  drule inline_at_site_split >> strip_tac
  >- gvs[] >>
  rename1 `inline_one_site caller callee site_id ist = SOME (out,ist')` >>
  `MEM caller (reachable_ctx C).ctx_functions` by
    (simp[reachable_ctx_def, MEM_FILTER] >> fs[EVERY_MEM]) >>
  `fn_ptr_ok P caller /\ fn_ptr_ok P callee` by
    (fs[reachable_ctx_def, MEM_FILTER, EVERY_MEM] >> metis_tac[]) >>
  `EVERY (\i. i.inst_opcode <> SETFMP) (fn_insts caller) /\
   EVERY (\i. i.inst_opcode <> SETFMP) (fn_insts callee)` by
    (fs[EVERY_MEM] >> metis_tac[]) >>
  `LENGTH (fn_entry_insts callee) < dimword (:256)` by
    (qpat_assum `EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
       (reachable_ctx C).ctx_functions` mp_tac >>
     simp_tac bool_ss [EVERY_MEM] >> disch_then irule >> first_assum ACCEPT_TAC) >>
  `inline_ptr_ok P writes (C with ctx_functions := [caller]) /\
   inline_ptr_ok P writes (C with ctx_functions := [callee])` by
    (qpat_assum `inline_ptr_ok P writes (reachable_ctx C)` mp_tac >>
     pure_rewrite_tac[Q.SPECL [`P`, `writes`, `reachable_ctx C`, `C`]
       inline_ptr_ok_all_singletons] >> strip_tac >>
     conj_tac >> first_x_assum irule >> first_assum ACCEPT_TAC) >>
  `fn_ptr_ok P out /\ inline_ptr_ok P writes (C with ctx_functions := [out])` by
    (mp_tac (Q.INST [`site` |-> `site_id`] (Q.SPEC `writes` inline_ptr_splice_join)) >>
     asm_rewrite_tac[]) >>
  `fn_ptr_ok P (reachable_fn out)` by
    (mp_tac (Q.INST [`site` |-> `site_id`] inline_ptr_project_splice) >> asm_rewrite_tac[]) >>
  conj_tac >- fs[EVERY_APPEND] >>
  pure_rewrite_tac[Q.SPECL [`P`,`writes`, `reachable_ctx (C with ctx_functions := fns)`, `C`]
    inline_ptr_ok_all_singletons] >>
  gen_tac >> strip_tac >>
  Cases_on `fn = out` >- gvs[] >>
  `MEM fn fns /\ fcg_is_reachable (fcg_analyze (C with ctx_functions := fns)) fn.fn_name` by
    (qpat_assum `MEM fn (reachable_ctx _).ctx_functions` mp_tac >>
     simp_tac (srw_ss()) [reachable_ctx_def, MEM_FILTER]) >>
  `MEM fn C.ctx_functions` by
    (qpat_x_assum `MEM fn fns` mp_tac >> simp[MEM_APPEND] >> metis_tac[]) >>
  `fcg_is_reachable (fcg_analyze C) fn.fn_name` by
    (mp_tac (Q.INST [`site` |-> `site_id`, `nm` |-> `fn.fn_name`]
       inline_at_site_reachable_name) >> asm_rewrite_tac[]) >>
  qpat_assum `inline_ptr_ok P writes (reachable_ctx C)` mp_tac >>
  pure_rewrite_tac[Q.SPECL [`P`, `writes`, `reachable_ctx C`, `C`]
    inline_ptr_ok_all_singletons] >>
  disch_then irule >> simp_tac (srw_ss()) [reachable_ctx_def, MEM_FILTER] >>
  conj_tac >> first_assum ACCEPT_TAC
QED

Theorem inline_ptr_effective_param_at[local]:
  inliner_shape_ok_at shape C /\ MEM callee (reachable_ctx C).ctx_functions /\
  MEM call (fn_insts caller) /\ call.inst_operands = Label callee.fn_name::args /\
  (!i v. MEM i (fn_insts caller) /\ (MEM v i.inst_outputs \/ MEM (Var v) i.inst_operands) ==>
    !s. v <> STRCAT p s) /\
  ptr_roots P out = ptr_roots P caller UNION
      IMAGE (STRCAT p) (alloca_roots callee UNION inline_dalloca_roots callee) /\
  (!s k. inline_ptr_param_origin P callee s k ==> k < LENGTH args) /\
  (!k. k < LENGTH args ==> (k IN P callee.fn_name <=>
      ?u. EL k args = Var u /\ u IN fn_pv P caller)) /\
  FILTER (\i. i.inst_opcode = PARAM) (fn_insts out) =
    FILTER (\i. i.inst_opcode = PARAM) (fn_insts caller) ==>
  (!s k l. inline_ptr_param_origin P callee s k /\ inline_ptr_param_origin P callee s l ==> k = l) /\
  (!s k. inline_ptr_param_origin P callee s k ==> STRCAT p s NOTIN ptr_roots P out) /\
  (!s. s IN ptr_roots P callee ==>
       ((!a b. inline_ptr_spliced_root P caller callee args p s a /\
          inline_ptr_spliced_root P caller callee args p s b ==> a = b) /\
        (!a i. inline_ptr_spliced_root P caller callee args p s a /\ MEM i (fn_insts out) /\ i.inst_opcode = PARAM ==>
               inst_output i <> SOME a)) \/
       (?i idx u. MEM i (fn_insts callee) /\ i.inst_opcode = PARAM /\
                  i.inst_operands = [Lit idx] /\ w2n idx IN P callee.fn_name /\
                  inst_output i = SOME s /\ w2n idx < LENGTH args /\
                  EL (w2n idx) args = Var u /\
                  !r. inline_ptr_spliced_root P caller callee args p s r ==> r IN ptr_roots P caller /\
                                u IN pointer_derived_vars caller {r}))
Proof
  strip_tac >> simp[inline_ptr_spliced_root_def] >> rpt conj_tac
  >- metis_tac[inline_ptr_param_not_alloc_at]
  >- (rpt strip_tac >> drule_all inline_ptr_param_not_alloc_at >> strip_tac >>
      `!a s. a IN ptr_roots P caller ==> a <> STRCAT p s` by metis_tac[inline_ptr_roots_are_outputs] >>
      gvs[stringTheory.STRCAT_11] >> metis_tac[]) >>
  gen_tac >> disch_tac >> Cases_on `?k. inline_ptr_param_origin P callee s k`
  >- (pop_assum strip_assume_tac >> drule_all inline_ptr_param_not_alloc_at >> strip_tac >>
      `k < LENGTH args` by metis_tac[] >>
      `?u. EL k args = Var u /\ u IN fn_pv P caller` by
        (fs[inline_ptr_param_origin_def] >> metis_tac[]) >>
      disj2_tac >> qpat_assum `inline_ptr_param_origin P callee s k`
        (strip_assume_tac o REWRITE_RULE [inline_ptr_param_origin_def]) >>
      qexistsl_tac [`i`,`idx`,`u`] >> gvs[] >>
      gen_tac >> strip_tac >>
      rename1 `inline_ptr_param_origin P callee s l` >>
      `l = w2n idx` by metis_tac[] >> gvs[]) >>
  disj1_tac >> fs[] >>
  rpt gen_tac >> strip_tac >> gvs[] >>
  `MEM i (FILTER (\i. i.inst_opcode = PARAM) (fn_insts out))` by simp[MEM_FILTER] >>
  `MEM i (fn_insts caller)` by metis_tac[MEM_FILTER] >>
  strip_tac >> `MEM (STRCAT p s) i.inst_outputs` by gvs[inst_output_def, AllCaseEqs()] >>
  metis_tac[]
QED

Theorem inline_ptr_splice_join_at[local]:
  !W. inliner_shape_ok_at shape C /\ inliner_site_fresh C ist /\
  MEM caller (reachable_ctx C).ctx_functions /\ MEM callee (reachable_ctx C).ctx_functions /\
  inline_one_site caller callee site ist = SOME (out,ist') /\
  ^inline_ptr_row shape P caller /\ ^inline_ptr_row shape P callee /\
  pre_fmp_syntax_ok caller /\ pre_fmp_syntax_ok callee /\
  LENGTH (fn_entry_insts callee) < dimword (:256) /\
  inline_ptr_ok P W (C with ctx_functions := [caller]) /\
  inline_ptr_ok P W (C with ctx_functions := [callee]) ==>
  ^inline_ptr_row shape P out /\ pre_fmp_syntax_ok out /\ inline_ptr_ok P W (C with ctx_functions := [out])
Proof
  qx_gen_tac `writes` >> BETA_TAC >> strip_tac >> drule_all inline_ptr_selected_site_at >> strip_tac >>
  qabbrev_tac `p = inline_prefix ist.is_inline_count` >>
  `!j v. MEM j (fn_insts caller) /\ (MEM v j.inst_outputs \/ MEM (Var v) j.inst_operands) ==>
         !s. v <> STRCAT p s` by metis_tac[inline_ptr_caller_var_fresh, markerTheory.Abbrev_def] >>
  `!k. k < LENGTH args ==>
      (k IN P callee.fn_name <=> ?u. EL k args = Var u /\ u IN fn_pv P caller) /\
      (k IN writes callee.fn_name ==>
       inline_ptr_single_root P caller (EL k args) /\
       inline_param_reach_ok P writes caller (EL k args))` by
    (mp_tac (Q.INST [`nm` |-> `callee.fn_name`] (Q.SPEC `writes` inline_splice_invoke_selected)) >>
     asm_rewrite_tac[]) >>
  drule_all inline_one_site_signatures_at >> strip_tac >>
  `out.fn_name = caller.fn_name /\ out.fn_forced_alloc_positions = caller.fn_forced_alloc_positions` by
    metis_tac[inline_one_site_name, inline_ptr_forced_positions] >>
  `!j. MEM j (fn_insts callee) ==> j.inst_opcode <> FMP_PARAM` by
    (Cases_on `shape` >> fs[]
     >- (qpat_assum `fn_ptr_ok P callee`
           (ACCEPT_TAC o MATCH_MP inline_ptr_no_fmp_param)) >>
     qpat_x_assum `o2_ptr_ok P callee` (strip_assume_tac o REWRITE_RULE [o2_ptr_ok_def]) >>
     gen_tac >> disch_tac >>
     qpat_x_assum `!i. MEM i (fn_insts callee) ==> _` (drule_then mp_tac) >>
     Cases_on `j.inst_opcode = SETFMP` >> simp[]) >>
  `!s k. inline_ptr_param_origin P callee s k ==> k < LENGTH args` by
    (rpt strip_tac >> drule_all inline_ptr_param_origin_bound_from_clauses >> simp[]) >>
  `p = inline_prefix ist.is_inline_count` by simp[Abbr `p`] >>
  `!k. k < LENGTH args ==> (k IN P callee.fn_name <=>
         ?u. EL k args = Var u /\ u IN fn_pv P caller)` by metis_tac[] >>
  `!j x. MEM j (fn_insts callee) /\
    (j.inst_opcode = RET \/ j.inst_opcode = RETFMP) /\ MEM (Var x) j.inst_operands ==>
    x NOTIN fn_pv P callee` by (Cases_on `shape` >> fs[] >- metis_tac[inline_ptr_return_nonpointer] >>
     rpt strip_tac >>
     qpat_x_assum `o2_ptr_ok _ _` (strip_assume_tac o REWRITE_RULE [o2_ptr_ok_def]) >>
     qpat_x_assum `!i. MEM i (fn_insts callee) ==> _` (drule_then mp_tac) >>
     simp[ptr_use_o2_ok_def, ptr_addr_only_def, is_pointer_preserving_op_def,
          memLocDefsTheory.mem_write_ops_def, memLocDefsTheory.mem_read_ops_def] >>
     metis_tac[]) >>
  mp_tac inline_ptr_join_closures_from_clauses >> (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
  mp_tac inline_ptr_effective_param_at >> (impl_tac >- asm_rewrite_tac[]) >>
  simp_tac bool_ss [inline_ptr_spliced_root_def] >> strip_tac >>
  `!j nm args. MEM j (fn_insts callee) /\ j.inst_opcode = INVOKE /\
     j.inst_operands = Label nm::args ==> ~MEM nm (fn_labels callee)` by
    metis_tac[inliner_reachable_call_target_external_at] >>
  `!j. MEM j (fn_insts callee) /\ (j.inst_opcode = RET \/ j.inst_opcode = RETFMP) ==>
     raw_return_user_arity j = SOME (LENGTH call.inst_outputs)` by
    (mp_tac (Q.INST [`C` |-> `C`, `caller` |-> `caller`, `callee` |-> `callee`,
                    `site` |-> `site`, `b` |-> `b`, `i` |-> `i`, `shape` |-> `shape`]
              inline_da_selected_return_layout_at) >>
     asm_rewrite_tac[] >> metis_tac[]) >>
  mp_tac inline_ptr_site_origins_observed_at >> (impl_tac >- asm_rewrite_tac[]) >>
  strip_tac >>
  `!j. MEM j (fn_insts out) ==> inline_ptr_site_origin caller callee p call args j` by
    (qpat_assum `!j. MEM j (fn_insts out) ==> _ /\ _` mp_tac >> metis_tac[]) >>
  `pre_fmp_syntax_ok out` by
    (mp_tac inline_ptr_splice_pre_fmp >>
     qpat_assum `p = inline_prefix _` (pure_once_rewrite_tac o single o SYM) >>
     asm_rewrite_tac[]) >>
  mp_tac inline_ptr_splice_observation >> (impl_tac >- metis_tac[]) >>
  strip_tac >>
  conj_tac
  >- (mp_tac (BETA_RULE (Q.SPEC `writes` (Q.INST [`g` |-> `out`, `siteinst` |-> `call`, `r` |-> `STRCAT p`]
           inline_splice_ptr_from_closure))) >>
      (impl_tac >-
        (pure_rewrite_tac[stringTheory.STRCAT_11, GSYM inline_ptr_site_origin_def] >>
         qpat_x_assum `p = inline_prefix _` (pure_once_rewrite_tac o single o SYM) >>
         qpat_x_assum `call = EL _ _` (pure_once_rewrite_tac o single o SYM) >>
         qpat_x_assum `ptr_roots P out = _` kall_tac >>
         qpat_x_assum `alloca_roots out = _` kall_tac >>
         asm_rewrite_tac[] >>
         rpt conj_tac
         >- metis_tac[]
         >- (qpat_assum `inline_ptr_ok P writes (_ with ctx_functions := [callee])` mp_tac >>
             simp_tac bool_ss [inline_ptr_ok_singleton_checks] >> metis_tac[])
         >- (rpt gen_tac >> strip_tac >>
             `!s. v <> STRCAT p s` by metis_tac[] >> metis_tac[])
         >> (rpt gen_tac >> strip_tac >>
             qpat_assum `!v. (STRCAT p v IN fn_pv P out <=> _) /\ _`
               (qspec_then `v` strip_assume_tac) >>
             qpat_x_assum `!a. a IN ptr_roots P out /\ _ ==> _`
               (drule_all_then strip_assume_tac) >>
             qexists_tac `s` >> asm_rewrite_tac[] >> metis_tac[]))) >>
      simp[]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  irule (Q.SPEC `writes` inline_splice_ptr_checks_from_closure_at) >>
  conj_tac >- (qexists_tac `shape` >> first_assum ACCEPT_TAC) >>
  qexistsl_tac [`\s a. ((s IN alloca_roots callee \/ s IN inline_dalloca_roots callee) /\
                       a = STRCAT p s) \/
        ?k u. inline_ptr_param_origin P callee s k /\ k < LENGTH args /\
              EL k args = Var u /\ a IN ptr_roots P caller /\
              u IN pointer_derived_vars caller {a}`,
        `args`, `call`, `callee`, `caller`, `ist`, `ist'`, `p`, `site`] >>
  qpat_x_assum `Abbrev _` kall_tac >>
  qpat_x_assum `p = inline_prefix _` (assume_tac o SYM) >>
  qpat_x_assum `call = EL _ _` kall_tac >>
  qpat_x_assum `ptr_roots P out = _` kall_tac >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  asm_rewrite_tac[] >>
  rpt gen_tac >> strip_tac >>
  `!s. v <> STRCAT p s` by metis_tac[] >>
  metis_tac[]
QED

Theorem inline_ptr_project_splice_at[local]:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  inliner_shape_ok_at shape C /\ inliner_site_fresh C ist /\
  MEM caller (reachable_ctx C).ctx_functions /\
  MEM callee (reachable_ctx C).ctx_functions /\ ^inline_ptr_row shape P out ==>
  ^inline_ptr_row shape P (reachable_fn out) /\ fn_defs_reach_uses out
Proof
  BETA_TAC >> strip_tac >>
  drule_all inline_one_site_syntax_from_context_at >> strip_tac >>
  drule_all inline_one_site_cfg_transport_at >> simp_tac bool_ss [LET_THM] >> strip_tac >>
  drule_all inline_one_site_defs_reach_uses_at >> strip_tac >>
  Cases_on `shape` >> fs[]
  >- (irule inline_ptr_reachable_from_defs >> asm_rewrite_tac[]) >>
  metis_tac[inline_o2_ptr_reachable_from_defs]
QED

Theorem inline_at_site_o2_ptr_clauses:
  !P W.
  inline_at_site reach callee site_id C.ctx_functions ist = (fns,ist') /\
  MEM callee (reachable_ctx C).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
  inliner_shape_ok_at ShapeO2 C /\ inliner_site_fresh C ist /\
  fmp_free_ctx C /\
  EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
    (reachable_ctx C).ctx_functions /\
  EVERY (\fn. fn_defs_reach_uses fn /\ o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn) /\
               ptr_defs_ok P fn /\ ptr_defs_ok P (reachable_fn fn))
    C.ctx_functions /\
  inline_ptr_ok P W (reachable_ctx C) ==>
  fmp_free_ctx (C with ctx_functions := fns) /\
  EVERY (\fn. fn_defs_reach_uses fn /\ o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn) /\
               ptr_defs_ok P fn /\ ptr_defs_ok P (reachable_fn fn)) fns /\
  inline_ptr_ok P W (reachable_ctx (C with ctx_functions := fns))
Proof
  map_every qx_gen_tac [`P`, `writes`] >> BETA_TAC >> strip_tac >>
  drule inline_at_site_split >> strip_tac
  >- gvs[] >>
  rename1 `inline_one_site caller callee site_id ist = SOME (out,ist')` >>
  `MEM caller (reachable_ctx C).ctx_functions` by
    (simp[reachable_ctx_def, MEM_FILTER] >> fs[EVERY_MEM]) >>
  `o2_ptr_ok P caller /\ ptr_defs_ok P caller /\ o2_ptr_ok P callee /\ ptr_defs_ok P callee` by
    (BETA_TAC >> fs[reachable_ctx_def, MEM_FILTER, EVERY_MEM] >> metis_tac[]) >>
  `pre_fmp_syntax_ok caller /\ pre_fmp_syntax_ok callee /\ caller.fn_fmp_signature = NONE` by
    (fs[fmp_free_ctx_def, reachable_ctx_def, MEM_FILTER, EVERY_MEM] >> metis_tac[]) >>
  `LENGTH (fn_entry_insts callee) < dimword (:256)` by
    (qpat_assum `EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
       (reachable_ctx C).ctx_functions` mp_tac >>
     simp_tac bool_ss [EVERY_MEM] >> disch_then irule >> first_assum ACCEPT_TAC) >>
  `inline_ptr_ok P writes (C with ctx_functions := [caller]) /\
   inline_ptr_ok P writes (C with ctx_functions := [callee])` by
    (qpat_assum `inline_ptr_ok P writes (reachable_ctx C)` mp_tac >>
     pure_rewrite_tac[Q.SPECL [`P`, `writes`, `reachable_ctx C`, `C`]
       inline_ptr_ok_all_singletons] >> strip_tac >>
     conj_tac >> first_x_assum irule >> first_assum ACCEPT_TAC) >>
  `o2_ptr_ok P out /\ ptr_defs_ok P out /\ pre_fmp_syntax_ok out /\
   inline_ptr_ok P writes (C with ctx_functions := [out])` by
    (BETA_TAC >> RULE_ASSUM_TAC BETA_RULE >>
     mp_tac (BETA_RULE (Q.INST [`site` |-> `site_id`, `shape` |-> `ShapeO2`] (Q.SPEC `writes` inline_ptr_splice_join_at))) >>
     simp_tac (srw_ss()) [GSYM CONJ_ASSOC] >> asm_rewrite_tac[]) >>
  `o2_ptr_ok P (reachable_fn out) /\ ptr_defs_ok P (reachable_fn out) /\ fn_defs_reach_uses out` by
    (BETA_TAC >> RULE_ASSUM_TAC BETA_RULE >>
     mp_tac (BETA_RULE (Q.INST [`site` |-> `site_id`, `shape` |-> `ShapeO2`] inline_ptr_project_splice_at)) >>
     simp_tac (srw_ss()) [GSYM CONJ_ASSOC] >> asm_rewrite_tac[]) >>
  RULE_ASSUM_TAC BETA_RULE >> conj_tac
  >- (drule inline_one_site_fmp_metadata >> strip_tac >>
      fs[fmp_free_ctx_def, EVERY_APPEND]) >>
  conj_tac >- fs[EVERY_APPEND] >>
  pure_rewrite_tac[Q.SPECL [`P`,`writes`, `reachable_ctx (C with ctx_functions := fns)`, `C`]
    inline_ptr_ok_all_singletons] >>
  gen_tac >> strip_tac >>
  Cases_on `fn = out` >- gvs[] >>
  `MEM fn fns /\ fcg_is_reachable (fcg_analyze (C with ctx_functions := fns)) fn.fn_name` by
    (qpat_assum `MEM fn (reachable_ctx _).ctx_functions` mp_tac >>
     simp_tac (srw_ss()) [reachable_ctx_def, MEM_FILTER]) >>
  `MEM fn C.ctx_functions` by
    (qpat_x_assum `MEM fn fns` mp_tac >> simp[MEM_APPEND] >> metis_tac[]) >>
  `fcg_is_reachable (fcg_analyze C) fn.fn_name` by
    (mp_tac (Q.INST [`site` |-> `site_id`, `nm` |-> `fn.fn_name`, `shape` |-> `ShapeO2`]
       inline_at_site_reachable_name_at) >> asm_rewrite_tac[]) >>
  qpat_assum `inline_ptr_ok P writes (reachable_ctx C)` mp_tac >>
  pure_rewrite_tac[Q.SPECL [`P`, `writes`, `reachable_ctx C`, `C`]
    inline_ptr_ok_all_singletons] >>
  disch_then irule >> simp_tac (srw_ss()) [reachable_ctx_def, MEM_FILTER] >>
  conj_tac >> first_assum ACCEPT_TAC
QED

Theorem inline_ptr_splice_join_with_restore[local]:
  !W. inliner_shape_ok_at shape C /\ inliner_site_fresh C ist /\
  MEM caller (reachable_ctx C).ctx_functions /\ MEM callee (reachable_ctx C).ctx_functions /\
  inline_one_site caller callee site ist = SOME (out,ist') /\
  fn_ptr_ok P caller /\ fn_ptr_ok P callee /\
  (pre_fmp_syntax_ok caller /\ pre_fmp_syntax_ok callee \/
   (EVERY (\i. i.inst_opcode <> SETFMP) (fn_insts caller) /\
    EVERY (\i. i.inst_opcode <> SETFMP) (fn_insts callee))) /\
  LENGTH (fn_entry_insts callee) < dimword (:256) /\
  inline_ptr_ok P W (C with ctx_functions := [caller]) /\
  inline_ptr_ok P W (C with ctx_functions := [callee]) ==>
  fn_ptr_ok P out /\
  (pre_fmp_syntax_ok caller /\ pre_fmp_syntax_ok callee ==> pre_fmp_syntax_ok out) /\
  inline_ptr_ok P W (C with ctx_functions := [out])
Proof
  qx_gen_tac `writes` >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inline_ptr_selected_site_at >> strip_tac >>
  qabbrev_tac `p = inline_prefix ist.is_inline_count` >>
  `!j v. MEM j (fn_insts caller) /\ (MEM v j.inst_outputs \/ MEM (Var v) j.inst_operands) ==>
         !s. v <> STRCAT p s` by metis_tac[inline_ptr_caller_var_fresh, markerTheory.Abbrev_def] >>
  `!k. k < LENGTH args ==>
      (k IN P callee.fn_name <=> ?u. EL k args = Var u /\ u IN fn_pv P caller) /\
      (k IN writes callee.fn_name ==>
       inline_ptr_single_root P caller (EL k args) /\
       inline_param_reach_ok P writes caller (EL k args))` by
    (mp_tac (Q.INST [`nm` |-> `callee.fn_name`] (Q.SPEC `writes` inline_splice_invoke_selected)) >>
     asm_rewrite_tac[]) >>
  drule_all inline_one_site_signatures_at >> strip_tac >>
  `out.fn_name = caller.fn_name /\ out.fn_forced_alloc_positions = caller.fn_forced_alloc_positions` by
    metis_tac[inline_one_site_name, inline_ptr_forced_positions] >>
  `!s k. inline_ptr_param_origin P callee s k ==> k < LENGTH args` by
    metis_tac[inline_ptr_param_origin_bound] >>
  `p = inline_prefix ist.is_inline_count` by simp[Abbr `p`] >>
  `!k. k < LENGTH args ==> (k IN P callee.fn_name <=>
         ?u. EL k args = Var u /\ u IN fn_pv P caller)` by metis_tac[] >>
  mp_tac inline_ptr_join_closures >> (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
  mp_tac inline_ptr_effective_param_at >> (impl_tac >- asm_rewrite_tac[]) >>
  simp_tac bool_ss [inline_ptr_spliced_root_def] >> strip_tac >>
  `!j. MEM j (fn_insts callee) ==> j.inst_opcode <> FMP_PARAM` by
    metis_tac[inline_ptr_no_fmp_param] >>
  mp_tac inline_ptr_site_origins_observed_at >> (impl_tac >- asm_rewrite_tac[]) >>
  strip_tac >>
  `!j. MEM j (fn_insts out) ==> inline_ptr_site_origin caller callee p call args j` by
    (qpat_assum `!j. MEM j (fn_insts out) ==> _ /\ _` mp_tac >> metis_tac[]) >>
  `pre_fmp_syntax_ok caller /\ pre_fmp_syntax_ok callee ==> pre_fmp_syntax_ok out` by
    (strip_tac >> mp_tac inline_ptr_splice_pre_fmp >>
     qpat_assum `p = inline_prefix _` (pure_once_rewrite_tac o single o SYM) >>
     asm_rewrite_tac[]) >>
  `EXISTS (\i. i.inst_opcode = SETFMP) (fn_insts out) ==> pre_fmp_syntax_ok out` by
    (simp[EXISTS_MEM] >> strip_tac >>
     Cases_on `pre_fmp_syntax_ok caller /\ pre_fmp_syntax_ok callee` >- metis_tac[] >>
     fs[EVERY_MEM] >>
     rename1 `MEM close (fn_insts out)` >>
     `close.inst_opcode <> ASSIGN /\ close.inst_opcode <> JMP /\ close.inst_opcode <> PHI` by simp[] >>
     drule_all_then strip_assume_tac
       (Q.INST [`inst` |-> `close`] inline_one_site_opcode_origin) >>
     metis_tac[]) >>
  mp_tac inline_ptr_splice_observation >> (impl_tac >- metis_tac[]) >>
  strip_tac >>
  conj_tac
  >- (mp_tac (Q.SPEC `writes` (Q.INST [`g` |-> `out`, `siteinst` |-> `call`, `r` |-> `STRCAT p`]
           inline_splice_fn_ptr_from_closure_with_restore)) >>
      (impl_tac >-
        (pure_rewrite_tac[stringTheory.STRCAT_11, GSYM inline_ptr_site_origin_def] >>
         qpat_x_assum `p = inline_prefix _` (pure_once_rewrite_tac o single o SYM) >>
         qpat_x_assum `call = EL _ _` (pure_once_rewrite_tac o single o SYM) >>
         qpat_x_assum `ptr_roots P out = _` kall_tac >>
         qpat_x_assum `alloca_roots out = _` kall_tac >>
         asm_rewrite_tac[] >>
         rpt conj_tac
         >- metis_tac[]
         >- (qpat_assum `inline_ptr_ok P writes (_ with ctx_functions := [callee])` mp_tac >>
             simp_tac bool_ss [inline_ptr_ok_singleton_checks] >> metis_tac[])
         >- (rpt gen_tac >> strip_tac >>
             `!s. v <> STRCAT p s` by metis_tac[] >> metis_tac[])
         >> (rpt gen_tac >> strip_tac >>
             qpat_assum `!v. (STRCAT p v IN fn_pv P out <=> _) /\ _`
               (qspec_then `v` mp_tac) >> metis_tac[]))) >>
      simp[]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  irule (Q.SPEC `writes` inline_splice_ptr_checks_from_closure_at) >>
  conj_tac >- (qexists_tac `shape` >> first_assum ACCEPT_TAC) >>
  qexistsl_tac [`\s a. ((s IN alloca_roots callee \/ s IN inline_dalloca_roots callee) /\
                       a = STRCAT p s) \/
        ?k u. inline_ptr_param_origin P callee s k /\ k < LENGTH args /\
              EL k args = Var u /\ a IN ptr_roots P caller /\
              u IN pointer_derived_vars caller {a}`,
        `args`, `call`, `callee`, `caller`, `ist`, `ist'`, `p`, `site`] >>
  qpat_x_assum `Abbrev _` kall_tac >>
  qpat_x_assum `p = inline_prefix _` (assume_tac o SYM) >>
  qpat_x_assum `call = EL _ _` kall_tac >>
  qpat_x_assum `ptr_roots P out = _` kall_tac >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  asm_rewrite_tac[] >>
  rpt gen_tac >> strip_tac >>
  `!s. v <> STRCAT p s` by metis_tac[] >>
  metis_tac[]
QED

Theorem inline_at_site_ptr_ok_at:
  !P W.
  inline_at_site reach callee site_id C.ctx_functions ist = (fns,ist') /\
  MEM callee (reachable_ctx C).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
  inliner_shape_ok_at shape C /\ inliner_site_fresh C ist /\
  (fmp_free_ctx C \/
   EVERY (\fn. EVERY (\inst. inst.inst_opcode <> SETFMP) (fn_insts fn))
     (reachable_ctx C).ctx_functions) /\
  EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
    (reachable_ctx C).ctx_functions /\
  (!nm. W nm SUBSET P nm) /\
  EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn))
    C.ctx_functions /\
  inline_ptr_ok P W (reachable_ctx C) ==>
  (fmp_free_ctx C ==> fmp_free_ctx (C with ctx_functions := fns)) /\
  EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn)) fns /\
  inline_ptr_ok P W (reachable_ctx (C with ctx_functions := fns))
Proof
  map_every qx_gen_tac [`P`, `writes`] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule inline_at_site_split >> strip_tac
  >- gvs[] >>
  rename1 `inline_one_site caller callee site_id ist = SOME (out,ist')` >>
  `MEM caller (reachable_ctx C).ctx_functions` by
    (simp[reachable_ctx_def, MEM_FILTER] >> fs[EVERY_MEM]) >>
  `fn_ptr_ok P caller /\ fn_ptr_ok P callee` by
    (fs[reachable_ctx_def, MEM_FILTER, EVERY_MEM] >> metis_tac[]) >>
  Q.SUBGOAL_THEN `pre_fmp_syntax_ok caller /\ pre_fmp_syntax_ok callee \/
    (EVERY (\i. i.inst_opcode <> SETFMP) (fn_insts caller) /\
     EVERY (\i. i.inst_opcode <> SETFMP) (fn_insts callee))` assume_tac
  >- (fs[fmp_free_ctx_def, reachable_ctx_def, MEM_FILTER, EVERY_MEM] >> metis_tac[]) >>
  `LENGTH (fn_entry_insts callee) < dimword (:256)` by
    (qpat_assum `EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
       (reachable_ctx C).ctx_functions` mp_tac >>
     simp_tac bool_ss [EVERY_MEM] >> disch_then irule >> first_assum ACCEPT_TAC) >>
  `inline_ptr_ok P writes (C with ctx_functions := [caller]) /\
   inline_ptr_ok P writes (C with ctx_functions := [callee])` by
    (qpat_assum `inline_ptr_ok P writes (reachable_ctx C)` mp_tac >>
     pure_rewrite_tac[Q.SPECL [`P`, `writes`, `reachable_ctx C`, `C`]
       inline_ptr_ok_all_singletons] >> strip_tac >>
     conj_tac >> first_x_assum irule >> first_assum ACCEPT_TAC) >>
  `fn_ptr_ok P out /\
   (pre_fmp_syntax_ok caller /\ pre_fmp_syntax_ok callee ==> pre_fmp_syntax_ok out) /\
   inline_ptr_ok P writes (C with ctx_functions := [out])` by
    (mp_tac (Q.INST [`site` |-> `site_id`] (Q.SPEC `writes` inline_ptr_splice_join_with_restore)) >>
     asm_rewrite_tac[]) >>
  `fn_ptr_ok P (reachable_fn out)` by
    (drule_all inline_one_site_syntax_from_context_at >> strip_tac >>
     drule_all inline_one_site_cfg_transport_at >> simp_tac bool_ss [LET_THM] >> strip_tac >>
     drule_all inline_one_site_defs_reach_uses_at >> strip_tac >>
     irule inline_ptr_reachable_from_defs >> asm_rewrite_tac[]) >>
  conj_tac
  >- (strip_tac >> drule inline_one_site_fmp_metadata >> strip_tac >>
      qpat_x_assum `fmp_free_ctx C` mp_tac >>
      simp[fmp_free_ctx_def, EVERY_APPEND, EVERY_MEM] >>
      strip_tac >>
      `MEM callee C.ctx_functions` by fs[reachable_ctx_def, MEM_FILTER] >>
      rpt strip_tac >> gvs[] >> metis_tac[]) >>
  conj_tac >- fs[EVERY_APPEND] >>
  pure_rewrite_tac[Q.SPECL [`P`,`writes`, `reachable_ctx (C with ctx_functions := fns)`, `C`]
    inline_ptr_ok_all_singletons] >>
  gen_tac >> strip_tac >>
  Cases_on `fn = out` >- gvs[] >>
  `MEM fn fns /\ fcg_is_reachable (fcg_analyze (C with ctx_functions := fns)) fn.fn_name` by
    (qpat_assum `MEM fn (reachable_ctx _).ctx_functions` mp_tac >>
     simp_tac (srw_ss()) [reachable_ctx_def, MEM_FILTER]) >>
  `MEM fn C.ctx_functions` by
    (qpat_x_assum `MEM fn fns` mp_tac >> simp[MEM_APPEND] >> metis_tac[]) >>
  `fcg_is_reachable (fcg_analyze C) fn.fn_name` by
    (mp_tac (Q.INST [`site` |-> `site_id`, `nm` |-> `fn.fn_name`]
       inline_at_site_reachable_name_at) >> asm_rewrite_tac[]) >>
  qpat_assum `inline_ptr_ok P writes (reachable_ctx C)` mp_tac >>
  pure_rewrite_tac[Q.SPECL [`P`, `writes`, `reachable_ctx C`, `C`]
    inline_ptr_ok_all_singletons] >>
  disch_then irule >> simp_tac (srw_ss()) [reachable_ctx_def, MEM_FILTER] >>
  conj_tac >> first_assum ACCEPT_TAC
QED
