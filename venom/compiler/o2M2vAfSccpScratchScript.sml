Theory o2M2vAfSccpScratch
Ancestors
  affineFoldingDefs affineFoldingProofs affineFoldingCorrectness
  sccpDefs sccpProofsBase o2M2vMssaSccpBodyScratch
  o2M2vStoreTrialScratch o2M2vMssaSccpEdgeScratch o2M2vStoreLineScratch
  simplifyCfgStruct passSimulationProps venomExecProps
  venomWf venomInst venomFnInstsProofs allocaRemapSSA
  dfgAnalysisProps dfgDefs passSharedDefs list alist finite_map words
  branchOptCheckProofs[qualified] rich_list

(* An affine fact is valid on a partial constant valuation whenever its
   dependent variable has a known word. *)
Theorem m2v_af_const_info_operand[local]:
  (!v c. const_lookup vals v = CL_Const c ==>
    case vi_lookup info (Var v) of VarInfo vb off =>
      case vb of NONE => c = off
      | SOME op => ?d. const_eval_operand vals op = CL_Const d /\ c = d + off) /\
  const_eval_operand vals op = CL_Const c ==>
  case vi_lookup info op of VarInfo vb off =>
    case vb of NONE => c = off
    | SOME op => ?d. const_eval_operand vals op = CL_Const d /\ c = d + off
Proof
  Cases_on `op` >> simp[const_eval_operand_def,vi_lookup_def] >> metis_tac[]
QED



Theorem m2v_af_const_info_add[local]:
  (case vi1 of VarInfo vb off =>
    case vb of NONE => x = off
    | SOME op => ?d. const_eval_operand vals op = CL_Const d /\ x = d + off) /\
  (case vi2 of VarInfo vb off =>
    case vb of NONE => y = off
    | SOME op => ?d. const_eval_operand vals op = CL_Const d /\ y = d + off) /\
  const_lookup vals v = CL_Const (x + y) ==>
  case transfer_add vi1 vi2 (Var v) of VarInfo vb off =>
    case vb of NONE => x + y = off
    | SOME op => ?d. const_eval_operand vals op = CL_Const d /\ x + y = d + off
Proof
  Cases_on `vi1` >> Cases_on `vi2` >>
  rename1 `transfer_add (VarInfo b1 o1) (VarInfo b2 o2) (Var v)` >>
  Cases_on `b1` >> Cases_on `b2` >>
  simp[transfer_add_def,const_eval_operand_def] >>
  rpt strip_tac >> gvs[] >>
  simp[WORD_ADD_0, AC WORD_ADD_ASSOC WORD_ADD_COMM]
QED

Theorem m2v_af_const_info_sub[local]:
  (case vi1 of VarInfo vb off =>
    case vb of NONE => x = off
    | SOME op => ?d. const_eval_operand vals op = CL_Const d /\ x = d + off) /\
  (case vi2 of VarInfo vb off =>
    case vb of NONE => y = off
    | SOME op => ?d. const_eval_operand vals op = CL_Const d /\ y = d + off) /\
  const_lookup vals v = CL_Const (x - y) ==>
  case transfer_sub vi1 vi2 (Var v) of VarInfo vb off =>
    case vb of NONE => x - y = off
    | SOME op => ?d. const_eval_operand vals op = CL_Const d /\ x - y = d + off
Proof
  Cases_on `vi1` >> Cases_on `vi2` >>
  rename1 `transfer_sub (VarInfo b1 o1) (VarInfo b2 o2) (Var v)` >>
  Cases_on `b1` >> Cases_on `b2` >>
  simp[transfer_sub_def,const_eval_operand_def] >>
  rpt strip_tac >> gvs[] >>
  simp[WORD_ADD_0,WORD_ADD_SUB_ASSOC]
QED

Theorem m2v_af_const_fold_binary[local]:
  (opc = ADD \/ opc = SUB) /\ const_try_fold opc vals ops = CL_Const c ==>
  ?p q x y. ops = [p;q] /\
    const_eval_operand vals p = CL_Const x /\
    const_eval_operand vals q = CL_Const y /\
    c = if opc = ADD then x + y else x - y
Proof
  strip_tac >> gvs[] >>
  qpat_x_assum `const_try_fold _ _ _ = _` mp_tac >>
  simp[const_try_fold_def,AllCaseEqs()] >>
  disch_then (qx_choose_then `ws` strip_assume_tac) >>
  Cases_on `ws` >> gvs[const_eval_arith_def] >>
  rename1 `const_eval_ops vals ops = EvalConsts (x::xs)` >>
  Cases_on `xs` >> gvs[const_eval_arith_def] >>
  rename1 `const_eval_ops vals ops = EvalConsts (x::y::ys)` >>
  Cases_on `ys` >> gvs[const_eval_arith_def] >>
  Cases_on `ops` >> gvs[const_eval_ops_def,AllCaseEqs()] >>
  rename1 `const_eval_ops vals os = EvalConsts [y]` >>
  Cases_on `os` >> gvs[const_eval_ops_def,AllCaseEqs()] >>
  rename1 `const_eval_ops vals os = EvalConsts []` >>
  Cases_on `os` >> gvs[const_eval_ops_def,AllCaseEqs()]
QED

Theorem m2v_af_vi_lookup_cons[local]:
  vi_lookup ((v,vi)::info) (Var w) =
  if w = v then vi else vi_lookup info (Var w)
Proof
  Cases_on `v = w` >> simp[vi_lookup_def]
QED

Theorem m2v_af_const_info_step[local]:
  (!v c. const_lookup vals v = CL_Const c ==>
    case vi_lookup info (Var v) of VarInfo vb off =>
      case vb of NONE => c = off
      | SOME op => ?d. const_eval_operand vals op = CL_Const d /\ c = d + off) /\
  (!v c. i.inst_outputs = [v] /\ const_lookup vals v = CL_Const c ==>
    (!op. i.inst_opcode = ASSIGN /\ i.inst_operands = [op] ==>
          const_eval_operand vals op = CL_Const c) /\
    (i.inst_opcode = ADD \/ i.inst_opcode = SUB ==>
     const_try_fold i.inst_opcode vals i.inst_operands = CL_Const c)) ==>
  !v c. const_lookup vals v = CL_Const c ==>
    case vi_lookup (af_compute_info_step info i) (Var v) of VarInfo vb off =>
      case vb of NONE => c = off
      | SOME op => ?d. const_eval_operand vals op = CL_Const d /\ c = d + off
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `i.inst_outputs` >> simp[af_compute_info_step_def] >>
  rename1 `i.inst_outputs = out::outs` >> Cases_on `outs` >> simp[af_compute_info_step_def] >>
  Cases_on `v = out`
  >- (gvs[] >>
      Cases_on `i.inst_opcode = ADD \/ i.inst_opcode = SUB`
      >- (`const_try_fold i.inst_opcode vals i.inst_operands = CL_Const c` by metis_tac[] >>
          drule_all m2v_af_const_fold_binary >> strip_tac >>
          Cases_on `i.inst_opcode = ADD` >> gvs[m2v_af_vi_lookup_cons] >>
          metis_tac[m2v_af_const_info_operand,m2v_af_const_info_add,m2v_af_const_info_sub]) >>
      Cases_on `i.inst_opcode = ASSIGN` >> gvs[] >>
      Cases_on `i.inst_operands` >> simp[m2v_af_vi_lookup_cons,const_eval_operand_def,WORD_ADD_0] >>
      rename1 `i.inst_operands = src::rest` >> Cases_on `rest` >> simp[m2v_af_vi_lookup_cons,transfer_assign_def,const_eval_operand_def,WORD_ADD_0] >>
      metis_tac[m2v_af_const_info_operand]) >>
  `vi_lookup (af_compute_info_step info i) (Var v) = vi_lookup info (Var v)` by
    (Cases_on `i.inst_opcode = ADD` >> Cases_on `i.inst_opcode = SUB` >>
     Cases_on `i.inst_opcode = ASSIGN` >> gvs[af_compute_info_step_def,m2v_af_vi_lookup_cons] >>
     Cases_on `i.inst_operands` >> simp[m2v_af_vi_lookup_cons] >>
     rename1 `i.inst_operands = src::rest` >> Cases_on `rest` >>
     simp[m2v_af_vi_lookup_cons] >>
     rename1 `i.inst_operands = src::op2::rest` >> Cases_on `rest` >>
     simp[m2v_af_vi_lookup_cons]) >>
  qpat_x_assum `!v c. const_lookup vals v = _ ==> _` drule >>
  gvs[af_compute_info_step_def]
QED

Theorem m2v_af_const_info_fold[local]:
  !is info.
  (!v c. const_lookup vals v = CL_Const c ==>
    case vi_lookup info (Var v) of VarInfo vb off =>
      case vb of NONE => c = off
      | SOME op => ?d. const_eval_operand vals op = CL_Const d /\ c = d + off) /\
  (!i v c. MEM i is /\ i.inst_outputs = [v] /\ const_lookup vals v = CL_Const c ==>
    (!op. i.inst_opcode = ASSIGN /\ i.inst_operands = [op] ==>
          const_eval_operand vals op = CL_Const c) /\
    (i.inst_opcode = ADD \/ i.inst_opcode = SUB ==>
     const_try_fold i.inst_opcode vals i.inst_operands = CL_Const c)) ==>
  !v c. const_lookup vals v = CL_Const c ==>
    case vi_lookup (FOLDL af_compute_info_step info is) (Var v) of VarInfo vb off =>
      case vb of NONE => c = off
      | SOME op => ?d. const_eval_operand vals op = CL_Const d /\ c = d + off
Proof
  Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  first_x_assum (qspec_then `af_compute_info_step info h` mp_tac) >>
  impl_tac
  >- (conj_tac
      >- (match_mp_tac m2v_af_const_info_step >> simp[] >> metis_tac[]) >>
      metis_tac[]) >> simp[]
QED

Theorem m2v_af_const_info_sound:
  (!i v c. MEM i (fn_insts fn) /\ i.inst_outputs = [v] /\ const_lookup vals v = CL_Const c ==>
    (!op. i.inst_opcode = ASSIGN /\ i.inst_operands = [op] ==>
          const_eval_operand vals op = CL_Const c) /\
    (i.inst_opcode = ADD \/ i.inst_opcode = SUB ==>
     const_try_fold i.inst_opcode vals i.inst_operands = CL_Const c)) ==>
  !v c. const_lookup vals v = CL_Const c ==>
    case vi_lookup (af_compute_fn_var_info fn) (Var v) of VarInfo vb off =>
      case vb of NONE => c = off
      | SOME op => ?d. const_eval_operand vals op = CL_Const d /\ c = d + off
Proof
  strip_tac >> simp[af_compute_fn_var_info_def,af_compute_var_info_def] >>
  match_mp_tac m2v_af_const_info_fold >> simp[vi_lookup_def,const_eval_operand_def,WORD_ADD_0] >>
  first_assum ACCEPT_TAC
QED

Theorem m2v_af_const_step_frame:
  (i.inst_opcode = PHI \/
   !v c. MEM v i.inst_outputs ==> const_lookup a.sl_vals v <> CL_Const c) ==>
  !v c. const_lookup a.sl_vals v = CL_Const c ==>
    const_lookup (sccp_transfer_inst fn i a).sl_vals v = CL_Const c
Proof
  strip_tac >> rpt strip_tac >>
  Cases_on `i.inst_opcode = PHI` >- simp[sccp_transfer_inst_def] >>
  `~MEM v i.inst_outputs` by metis_tac[] >>
  metis_tac[sccp_transfer_non_output_flookup,const_lookup_def]
QED

Theorem m2v_af_const_consistency_step:
  ssa_form fn /\ MEM i (fn_insts fn) /\ a.sl_executable /\
  (i.inst_opcode = PHI \/
   !v c. MEM v i.inst_outputs ==> const_lookup a.sl_vals v <> CL_Const c) /\
  (!j v c. MEM j (fn_insts fn) /\ j.inst_outputs = [v] /\ const_lookup a.sl_vals v = CL_Const c ==>
    (!op. j.inst_opcode = ASSIGN /\ j.inst_operands = [op] ==>
          const_eval_operand a.sl_vals op = CL_Const c) /\
    (j.inst_opcode = ADD \/ j.inst_opcode = SUB ==>
     const_try_fold j.inst_opcode a.sl_vals j.inst_operands = CL_Const c)) ==>
  !j v c. MEM j (fn_insts fn) /\ j.inst_outputs = [v] /\
    const_lookup (sccp_transfer_inst fn i a).sl_vals v = CL_Const c ==>
    (!op. j.inst_opcode = ASSIGN /\ j.inst_operands = [op] ==>
          const_eval_operand (sccp_transfer_inst fn i a).sl_vals op = CL_Const c) /\
    (j.inst_opcode = ADD \/ j.inst_opcode = SUB ==>
     const_try_fold j.inst_opcode (sccp_transfer_inst fn i a).sl_vals j.inst_operands = CL_Const c)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!v c. const_lookup a.sl_vals v = CL_Const c ==>
     const_lookup (sccp_transfer_inst fn i a).sl_vals v = CL_Const c` by
      (match_mp_tac m2v_af_const_step_frame >> simp[]) >>
  `!op c. const_eval_operand a.sl_vals op = CL_Const c ==>
      const_eval_operand (sccp_transfer_inst fn i a).sl_vals op = CL_Const c` by
    (Cases_on `op` >> simp[const_eval_operand_def]) >>
  rpt gen_tac >> strip_tac >>
  Cases_on `MEM v i.inst_outputs`
  >- (`j = i` by metis_tac[ssa_unique_output,MEM] >> gvs[] >>
      conj_tac
      >- (rpt strip_tac >> gvs[] >>
          qpat_x_assum `const_lookup (sccp_transfer_inst _ _ _).sl_vals _ = _` mp_tac >>
          simp[m2v_mssa_sccp_written_lookup,is_terminator_def] >> metis_tac[]) >>
      strip_tac >> qpat_x_assum `const_lookup (sccp_transfer_inst _ _ _).sl_vals _ = _` mp_tac >>
      `i.inst_opcode <> PHI /\ ~is_terminator i.inst_opcode /\ i.inst_opcode <> ASSIGN /\
       is_sccp_foldable i.inst_opcode` by gvs[is_terminator_def,is_sccp_foldable_def] >>
      simp[m2v_mssa_sccp_written_lookup] >> strip_tac >>
      irule trial_const_try_fold_outputs >> metis_tac[]) >>
  `const_lookup a.sl_vals v = CL_Const c` by
    fs[const_lookup_def,sccp_transfer_non_output_flookup] >>
  qpat_x_assum `!j v c. MEM j _ /\ _ /\ _ ==> _` drule_all >> strip_tac >>
  conj_tac >- metis_tac[] >> strip_tac >> irule trial_const_try_fold_outputs >> metis_tac[]
QED

Theorem m2v_af_effective_base_known:
  fn_inst_wf fn /\
  (!i v c. MEM i (fn_insts fn) /\ i.inst_outputs = [v] /\ const_lookup vals v = CL_Const c ==>
    (!op. i.inst_opcode = ASSIGN /\ i.inst_operands = [op] ==>
          const_eval_operand vals op = CL_Const c) /\
    (i.inst_opcode = ADD \/ i.inst_opcode = SUB ==>
     const_try_fold i.inst_opcode vals i.inst_operands = CL_Const c)) ==>
  !dfg seen cur target c. dfg = dfg_build_function fn /\
    const_eval_operand vals cur = CL_Const c ==>
    ?d. const_eval_operand vals (af_effective_base dfg seen cur target) = CL_Const d
Proof
  strip_tac >> ho_match_mp_tac af_effective_base_ind >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  ONCE_REWRITE_TAC[af_effective_base_def] >>
  Cases_on `cur = target` >- metis_tac[] >>
  Cases_on `cur` >> gvs[const_eval_operand_def] >>
  rename1 `Var v <> target` >>
  Cases_on `LENGTH (dfg_get_uses (dfg_build_function fn) v) > 1` >> simp[const_eval_operand_def] >>
  Cases_on `dfg_get_def (dfg_build_function fn) v` >> simp[const_eval_operand_def] >>
  rename1 `dfg_get_def (dfg_build_function fn) v = SOME prod` >>
  Cases_on `prod.inst_id IN seen` >> simp[const_eval_operand_def] >>
  `MEM v prod.inst_outputs /\ MEM prod (fn_insts fn)` by
    metis_tac[dfg_build_function_correct] >>
  `inst_wf prod` by metis_tac[fn_inst_wf_def,fn_insts_mem_block] >>
  Cases_on `prod.inst_opcode = ASSIGN`
  >- (`?src. prod.inst_operands = [src] /\ prod.inst_outputs = [v]` by
        (fs[inst_wf_def,LENGTH_EQ_1] >> gvs[] >> metis_tac[]) >>
      `const_eval_operand vals src = CL_Const c` by metis_tac[] >>
      simp[] >> metis_tac[const_eval_operand_def]) >>
  Cases_on `prod.inst_opcode = ADD` >> simp[const_eval_operand_def] >>
  Cases_on `af_extract_val_lit prod` >> simp[const_eval_operand_def] >>
  rename1 `af_extract_val_lit prod = SOME p` >> PairCases_on `p` >> simp[const_eval_operand_def] >>
  `prod.inst_outputs = [v]` by (fs[inst_wf_def,LENGTH_EQ_1] >> gvs[] >> metis_tac[]) >>
  `const_try_fold ADD vals prod.inst_operands = CL_Const c` by metis_tac[] >>
  drule (SIMP_RULE (srw_ss()) [] (Q.INST [`opc` |-> `ADD`] m2v_af_const_fold_binary)) >> simp[const_eval_operand_def] >> strip_tac >>
  `?d. const_eval_operand vals p0 = CL_Const d` by
    (gvs[af_extract_val_lit_def,AllCaseEqs()] >> metis_tac[]) >>
  metis_tac[]
QED

Theorem m2v_af_rewrite_const_from_info[local]:
  af_rewrite_inst dfg info i = SOME r /\ i.inst_outputs = [v] /\
  const_lookup vals v = CL_Const c /\
  (!v c. const_lookup vals v = CL_Const c ==>
    case vi_lookup info (Var v) of VarInfo vb off =>
      case vb of NONE => c = off
      | SOME op => ?d. const_eval_operand vals op = CL_Const d /\ c = d + off) /\
  (!op. MEM op r.inst_operands ==> ?d. const_eval_operand vals op = CL_Const d) ==>
  (r.inst_opcode = ASSIGN /\ ?op. r.inst_operands = [op] /\
      const_eval_operand vals op = CL_Const c) \/
  (r.inst_opcode = ADD /\ const_try_fold ADD vals r.inst_operands = CL_Const c)
Proof
  strip_tac >>
  `!x vi b w. ALOOKUP info x = SOME vi /\ vi_base vi = SOME b /\
      const_lookup vals x = CL_Const w ==>
      ?d. const_eval_operand vals b = CL_Const d /\ w = d + vi_offset vi` by
    (rpt gen_tac >> strip_tac >>
     qpat_x_assum `!v c. const_lookup vals v = CL_Const c ==> _`
       (qspecl_then [`x`,`w`] mp_tac) >>
     Cases_on `vi` >> gvs[vi_lookup_def,vi_base_def,vi_offset_def]) >>
  qpat_x_assum `!v c. const_lookup vals v = CL_Const c ==> _` kall_tac >>
  qpat_x_assum `af_rewrite_inst _ _ _ = _` mp_tac >>
  simp[af_rewrite_inst_def,AllCaseEqs(),LET_THM] >> strip_tac >> gvs[] >>
  `?d. const_eval_operand vals (THE (vi_base vi)) = CL_Const d /\
       c = d + vi_offset vi` by metis_tac[optionTheory.THE_DEF] >>
  gvs[const_eval_operand_def,const_try_fold_def,const_eval_ops_def,const_eval_arith_def,
      WORD_ADD_0] >>
  simp[WORD_SUB_ADD,WORD_ADD_SUB_ASSOC,AC WORD_ADD_ASSOC WORD_ADD_COMM] >>
  `?e. const_lookup vals ev = CL_Const e` by
    (fs[DISJ_IMP_THM,FORALL_AND_THM,const_eval_operand_def] >> metis_tac[]) >>
  `?z. const_eval_operand vals (THE (vi_base vi)) = CL_Const z /\
       e = z + vi_offset evi` by metis_tac[optionTheory.THE_DEF] >>
  gvs[const_eval_operand_def,const_try_fold_def,const_eval_ops_def,const_eval_arith_def] >>
  `vi_offset vi - vi_offset evi + vi_offset evi = vi_offset vi` by simp[WORD_SUB_ADD] >>
  fs[AC WORD_ADD_ASSOC WORD_ADD_COMM] >>
  qpat_x_assum `vi_offset evi + (vi_offset vi - vi_offset evi) = _` mp_tac >> simp[WORD_ADD_0]
QED

Theorem m2v_af_rewrite_operands_known[local]:
  af_rewrite_inst dfg info i = SOME r /\
  (!p. MEM p i.inst_operands ==> ?c. const_eval_operand vals p = CL_Const c) /\
  (!p target c. const_eval_operand vals p = CL_Const c ==>
     ?d. const_eval_operand vals (af_effective_base dfg {} p target) = CL_Const d) ==>
  !p. MEM p r.inst_operands ==> ?c. const_eval_operand vals p = CL_Const c
Proof
  strip_tac >>
  qpat_x_assum `af_rewrite_inst _ _ _ = _` mp_tac >>
  simp[af_rewrite_inst_def,AllCaseEqs(),LET_THM] >> strip_tac >> gvs[] >>
  `MEM imm_base i.inst_operands` by
    (fs[af_extract_val_lit_def,af_extract_sub_val_lit_def,AllCaseEqs()] >> metis_tac[]) >>
  `?c. const_eval_operand vals imm_base = CL_Const c` by metis_tac[] >>
  `?d. const_eval_operand vals (af_effective_base dfg {} imm_base (THE (vi_base vi))) = CL_Const d` by
    metis_tac[] >> rpt strip_tac >> gvs[const_eval_operand_def]
QED

Theorem m2v_af_same_step_refine[local]:
  ~is_terminator i.inst_opcode /\ a.sl_executable /\ b.sl_executable /\
  (!v c. const_lookup a.sl_vals v = CL_Const c ==> const_lookup b.sl_vals v = CL_Const c) ==>
  !v c. const_lookup (sccp_transfer_inst f i a).sl_vals v = CL_Const c ==>
    const_lookup (sccp_transfer_inst g i b).sl_vals v = CL_Const c
Proof
  strip_tac >> rpt gen_tac >>
  Cases_on `i.inst_opcode = PHI` >> simp[]
  >- simp[sccp_transfer_inst_def] >>
  Cases_on `MEM v i.inst_outputs`
  >- (simp[m2v_mssa_sccp_written_lookup] >>
      Cases_on `i.inst_outputs = [v]` >> simp[] >>
      Cases_on `i.inst_opcode = ASSIGN` >> simp[]
      >- (Cases_on `i.inst_operands` >> simp[] >>
          rename1 `i.inst_operands = op::ops` >> Cases_on `ops` >> simp[] >>
          Cases_on `op` >> simp[const_eval_operand_def]) >>
      Cases_on `is_sccp_foldable i.inst_opcode` >> simp[] >>
      metis_tac[trial_const_try_fold_outputs]) >>
  simp[const_lookup_def,sccp_transfer_non_output_flookup] >>
  metis_tac[const_lookup_def]
QED

Theorem m2v_af_rewritten_step[local]:
  r.inst_outputs = [v] /\ b.sl_executable /\
  (!p d. MEM p r.inst_operands /\ const_eval_operand vals p = CL_Const d ==>
    const_eval_operand b.sl_vals p = CL_Const d) /\
  ((r.inst_opcode = ASSIGN /\ ?op. r.inst_operands = [op] /\
    const_eval_operand vals op = CL_Const c) \/
   (r.inst_opcode = ADD /\ const_try_fold ADD vals r.inst_operands = CL_Const c)) ==>
   const_lookup (sccp_transfer_inst f r b).sl_vals v = CL_Const c
Proof
  strip_tac >> gvs[m2v_mssa_sccp_written_lookup,is_terminator_def,is_sccp_foldable_def] >>
  mp_tac (Q.INST [`opc` |-> `ADD`, `vals` |-> `vals`,
    `ops` |-> `r.inst_operands`, `c` |-> `c`] m2v_af_const_fold_binary) >>
  simp[] >> strip_tac >> gvs[const_try_fold_def,const_eval_ops_def,const_eval_arith_def] >>
  `const_eval_operand b.sl_vals p = CL_Const x /\
   const_eval_operand b.sl_vals q = CL_Const y` by metis_tac[] >>
  simp[const_eval_arith_def]
QED

Theorem m2v_af_const_facts_at_visit:
  !fn cur vals.
    fn_inst_wf fn /\
    (!i v c. MEM i (fn_insts fn) /\ i.inst_outputs = [v] /\ const_lookup vals v = CL_Const c ==>
       (!op. i.inst_opcode = ASSIGN /\ i.inst_operands = [op] ==>
             const_eval_operand vals op = CL_Const c) /\
       (i.inst_opcode = ADD \/ i.inst_opcode = SUB ==>
        const_try_fold i.inst_opcode vals i.inst_operands = CL_Const c)) /\
    (!x. MEM x (fn_insts cur) ==>
         MEM x (fn_insts fn) \/ MEM x (fn_insts (af_transform_function fn))) ==>
    fn_inst_wf cur /\
    (!i v c. MEM i (fn_insts cur) /\ i.inst_outputs = [v] /\ const_lookup vals v = CL_Const c ==>
       (!op. i.inst_opcode = ASSIGN /\ i.inst_operands = [op] ==>
             const_eval_operand vals op = CL_Const c) /\
       (i.inst_opcode = ADD \/ i.inst_opcode = SUB ==>
        const_try_fold i.inst_opcode vals i.inst_operands = CL_Const c))
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `slot_ok = \i. inst_wf i /\
    !v c. i.inst_outputs = [v] /\ const_lookup vals v = CL_Const c ==>
      (!op. i.inst_opcode = ASSIGN /\ i.inst_operands = [op] ==>
        const_eval_operand vals op = CL_Const c) /\
      (i.inst_opcode = ADD \/ i.inst_opcode = SUB ==>
       const_try_fold i.inst_opcode vals i.inst_operands = CL_Const c)` >>
  `!g. EVERY slot_ok (fn_insts g) <=>
    fn_inst_wf g /\
    (!i v c. MEM i (fn_insts g) /\ i.inst_outputs = [v] /\ const_lookup vals v = CL_Const c ==>
       (!op. i.inst_opcode = ASSIGN /\ i.inst_operands = [op] ==>
             const_eval_operand vals op = CL_Const c) /\
       (i.inst_opcode = ADD \/ i.inst_opcode = SUB ==>
        const_try_fold i.inst_opcode vals i.inst_operands = CL_Const c))` by
    (simp[Abbr `slot_ok`, EVERY_MEM, fn_inst_wf_def] >>
     metis_tac[MEM_fn_insts, fn_insts_mem_block]) >>
  `EVERY slot_ok (fn_insts fn)` by asm_rewrite_tac[] >>
  `EVERY slot_ok (fn_insts (af_transform_function fn))` by
    (match_mp_tac (BETA_RULE (Q.SPECL [`\g. EVERY slot_ok (fn_insts g)`, `fn`]
       af_transform_function_preserves)) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qx_genl_tac [`mid`, `b`, `k`] >> strip_tac >>
     qabbrev_tac `bb = EL b mid.fn_blocks` >>
     qabbrev_tac `old = EL k (EL b fn.fn_blocks).bb_instructions` >>
     qabbrev_tac `next = af_transform_inst (dfg_build_function mid) (af_compute_fn_var_info fn) old` >>
     qabbrev_tac `bb' = bb with bb_instructions := LUPDATE next k bb.bb_instructions` >>
     qabbrev_tac `gn = mid with fn_blocks := LUPDATE bb' b mid.fn_blocks` >>
     `MEM bb mid.fn_blocks` by
       (qpat_assum `MAP _ mid.fn_blocks = _` (mp_tac o Q.AP_TERM `LENGTH`) >>
        simp[Abbr `bb`] >> metis_tac[EL_MEM]) >>
     `EVERY slot_ok (fn_insts gn)` suffices_by
       simp[Abbr `gn`, Abbr `bb'`, Abbr `next`, Abbr `bb`, Abbr `old`] >>
     simp_tac bool_ss [EVERY_MEM] >> qx_gen_tac `i` >> disch_tac >>
     `MEM i (fn_insts mid) \/ i = next` by
       (qpat_x_assum `MEM i (fn_insts gn)` mp_tac >> simp[Abbr `gn`] >>
        disch_then (qx_choose_then `blk` (strip_assume_tac o
          REWRITE_RULE [ir_function_accfupds, combinTheory.K_THM]) o
          MATCH_MP fn_insts_mem_block) >>
        drule MEM_LUPDATE_E >> strip_tac
        >- (gvs[Abbr `bb'`] >> drule MEM_LUPDATE_E >> strip_tac >>
            metis_tac[MEM_fn_insts]) >>
        metis_tac[MEM_fn_insts])
     >- metis_tac[EVERY_MEM] >>
     `MEM old (fn_insts fn)` by
       (simp[Abbr `old`] >> irule MEM_fn_insts >>
        qexists_tac `EL b fn.fn_blocks` >> simp[EL_MEM]) >>
     Cases_on `next = old` >- metis_tac[EVERY_MEM] >>
     `af_rewrite_inst (dfg_build_function mid) (af_compute_fn_var_info fn) old = SOME next` by
       (irule m2v_af_changed >> simp[Abbr `next`]) >>
     qpat_x_assum `i = next` SUBST_ALL_TAC >>
     qpat_assum `Abbrev (slot_ok = _)`
       (SUBST1_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >> BETA_TAC >> conj_tac
     >- (drule af_rewrite_inst_cases >> rpt strip_tac >> simp[inst_wf_def]) >>
     rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
     `old.inst_outputs = [v] /\ (old.inst_opcode = ADD \/ old.inst_opcode = SUB)` by
       (drule af_rewrite_inst_cases >> strip_tac >> fs[]) >>
     `const_try_fold old.inst_opcode vals old.inst_operands = CL_Const c` by
       (qpat_assum `!i v c. MEM i (fn_insts fn) /\ _ ==> _`
         (qspecl_then [`old`, `v`, `c`] mp_tac) >>
        (impl_tac >- asm_rewrite_tac[]) >> disch_then (mp_tac o CONJUNCT2) >>
        asm_rewrite_tac[]) >>
     `!p. MEM p old.inst_operands ==> ?d. const_eval_operand vals p = CL_Const d` by
       (mp_tac (Q.INST [`opc` |-> `old.inst_opcode`, `ops` |-> `old.inst_operands`,
           `vals` |-> `vals`, `c` |-> `c`] m2v_af_const_fold_binary) >>
        asm_rewrite_tac[] >> strip_tac >> simp[] >> metis_tac[]) >>
     `!p. MEM p next.inst_operands ==> ?d. const_eval_operand vals p = CL_Const d` by
       (match_mp_tac (Q.INST [`dfg` |-> `dfg_build_function mid`,
           `info` |-> `af_compute_fn_var_info fn`, `i` |-> `old`]
           m2v_af_rewrite_operands_known) >> asm_rewrite_tac[] >>
        qx_genl_tac [`src`, `target`, `known`] >> disch_tac >>
        mp_tac (Q.INST [`fn` |-> `mid`, `vals` |-> `vals`] m2v_af_effective_base_known) >>
        (impl_tac >- (qpat_assum `!g. EVERY slot_ok (fn_insts g) <=> _`
           (qspec_then `mid` (rewrite_tac o single o SYM)) >> first_assum ACCEPT_TAC)) >>
        disch_then (qspecl_then [`dfg_build_function mid`, `{}`, `src`, `target`, `known`] mp_tac) >>
        asm_rewrite_tac[]) >>
     mp_tac (Q.INST [`dfg` |-> `dfg_build_function mid`, `i` |-> `old`, `r` |-> `next`,
        `info` |-> `af_compute_fn_var_info fn`, `v` |-> `v`, `c` |-> `c`, `vals` |-> `vals`]
        m2v_af_rewrite_const_from_info) >>
     (impl_tac >- (asm_rewrite_tac[] >> match_mp_tac m2v_af_const_info_sound >>
        first_assum ACCEPT_TAC)) >>
     strip_tac >> fs[]) >>
  `EVERY slot_ok (fn_insts cur)` by metis_tac[EVERY_MEM] >>
  qpat_assum `!g. EVERY slot_ok (fn_insts g) <=> _`
    (qspec_then `cur` (rewrite_tac o single o SYM)) >> first_assum ACCEPT_TAC
QED

Theorem m2v_af_const_step_refine:
  ssa_form fn /\ fn_inst_wf fn /\ MEM i (fn_insts fn) /\ af_inst_image fn i i1 /\
  ~is_terminator i.inst_opcode /\ a.sl_executable /\ b.sl_executable /\
  (i.inst_opcode = PHI \/
   !v c. MEM v i.inst_outputs ==> const_lookup a.sl_vals v <> CL_Const c) /\
  (!j v c. MEM j (fn_insts fn) /\ j.inst_outputs = [v] /\ const_lookup a.sl_vals v = CL_Const c ==>
    (!op. j.inst_opcode = ASSIGN /\ j.inst_operands = [op] ==>
          const_eval_operand a.sl_vals op = CL_Const c) /\
    (j.inst_opcode = ADD \/ j.inst_opcode = SUB ==>
     const_try_fold j.inst_opcode a.sl_vals j.inst_operands = CL_Const c)) /\
  (!v c. const_lookup a.sl_vals v = CL_Const c ==> const_lookup b.sl_vals v = CL_Const c) ==>
  !v c. const_lookup (sccp_transfer_inst fn i a).sl_vals v = CL_Const c ==>
    const_lookup (sccp_transfer_inst (af_transform_function fn) i1 b).sl_vals v = CL_Const c
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `af_inst_image fn i i1`
    (qx_choose_then `cur` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) >>
  qabbrev_tac `aa = sccp_transfer_inst fn i a` >>
  qabbrev_tac `bb = sccp_transfer_inst (af_transform_function fn) i1 b` >>
  `i1.inst_outputs = i.inst_outputs` by simp[af_transform_inst_outputs] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `i1 = i`
  >- (fs[Abbr`aa`,Abbr`bb`] >> irule m2v_af_same_step_refine >> metis_tac[]) >>
  Cases_on `MEM v i.inst_outputs`
  >- (`af_rewrite_inst (dfg_build_function cur) (af_compute_fn_var_info fn) i = SOME i1` by
        (irule m2v_af_changed >> simp[]) >>
      `(i.inst_opcode = ADD \/ i.inst_opcode = SUB) /\
       i.inst_outputs = [v] /\ i1.inst_outputs = [v]` by
        (drule af_rewrite_inst_cases >> strip_tac >> fs[]) >>
      `i.inst_opcode <> PHI /\ ~is_terminator i.inst_opcode /\ i.inst_opcode <> ASSIGN /\
       is_sccp_foldable i.inst_opcode` by simp[is_terminator_def,is_sccp_foldable_def] >>
      `const_try_fold i.inst_opcode a.sl_vals i.inst_operands = CL_Const c` by
        (mp_tac (Q.INST [`a` |-> `a`, `i` |-> `i`, `f` |-> `fn`, `x` |-> `v`]
          m2v_mssa_sccp_written_lookup) >> simp[] >> fs[Abbr`aa`]) >>
      `!p. MEM p i.inst_operands ==> ?d. const_eval_operand a.sl_vals p = CL_Const d` by
        (mp_tac (Q.INST [`opc` |-> `i.inst_opcode`,`vals` |-> `a.sl_vals`,
          `ops` |-> `i.inst_operands`, `c` |-> `c`] m2v_af_const_fold_binary) >>
         simp[] >> strip_tac >> simp[] >> metis_tac[]) >>
      `!p. MEM p i1.inst_operands ==> ?d. const_eval_operand a.sl_vals p = CL_Const d` by
        (match_mp_tac (Q.INST [`dfg` |-> `dfg_build_function cur`,
           `info` |-> `af_compute_fn_var_info fn`, `i` |-> `i`] m2v_af_rewrite_operands_known) >> simp[] >>
         qx_genl_tac [`src`, `target`, `known`] >> disch_tac >>
         mp_tac (Q.SPECL [`fn`, `cur`, `a.sl_vals`] m2v_af_const_facts_at_visit) >>
         (impl_tac >- asm_rewrite_tac[]) >>
         disch_then (mp_tac o MATCH_MP m2v_af_effective_base_known) >>
         disch_then (qspecl_then [`dfg_build_function cur`, `{}`, `src`, `target`, `known`] mp_tac) >>
         asm_rewrite_tac[]) >>
      qpat_x_assum `!x. MEM x (fn_insts cur) ==> _` kall_tac >>
      `!p d. const_eval_operand a.sl_vals p = CL_Const d ==>
        const_eval_operand aa.sl_vals p = CL_Const d /\ const_eval_operand b.sl_vals p = CL_Const d` by
        (Cases_on `p` >> simp[const_eval_operand_def] >> metis_tac[m2v_af_const_step_frame]) >>
      `!p. MEM p i1.inst_operands ==> ?d. const_eval_operand aa.sl_vals p = CL_Const d` by metis_tac[] >>
      `!p d. MEM p i1.inst_operands /\ const_eval_operand aa.sl_vals p = CL_Const d ==>
             const_eval_operand b.sl_vals p = CL_Const d` by metis_tac[const_val_11] >>
      `!j v c. MEM j (fn_insts fn) /\ j.inst_outputs = [v] /\ const_lookup aa.sl_vals v = CL_Const c ==>
        (!op. j.inst_opcode = ASSIGN /\ j.inst_operands = [op] ==>
              const_eval_operand aa.sl_vals op = CL_Const c) /\
        (j.inst_opcode = ADD \/ j.inst_opcode = SUB ==>
         const_try_fold j.inst_opcode aa.sl_vals j.inst_operands = CL_Const c)` by
          (simp[Abbr`aa`] >> match_mp_tac m2v_af_const_consistency_step >> asm_rewrite_tac[]) >>
      `((i1.inst_opcode = ASSIGN /\ ?op. i1.inst_operands = [op] /\
         const_eval_operand aa.sl_vals op = CL_Const c) \/
        (i1.inst_opcode = ADD /\ const_try_fold ADD aa.sl_vals i1.inst_operands = CL_Const c))` by
        (match_mp_tac (Q.INST [`vals` |-> `aa.sl_vals`, `dfg` |-> `dfg_build_function cur`,
          `info` |-> `af_compute_fn_var_info fn`, `i` |-> `i`, `r` |-> `i1`, `v` |-> `v`, `c` |-> `c`]
          m2v_af_rewrite_const_from_info) >>
         simp[] >> match_mp_tac m2v_af_const_info_sound >> simp[] >> first_assum ACCEPT_TAC) >>
      simp[Abbr`bb`] >> match_mp_tac (Q.INST [`vals` |-> `aa.sl_vals`, `r` |-> `i1`,
        `b` |-> `b`, `v` |-> `v`, `c` |-> `c`, `f` |-> `af_transform_function fn`] m2v_af_rewritten_step) >>
      simp[] >> metis_tac[]) >>
  fs[Abbr`aa`,Abbr`bb`,const_lookup_def,sccp_transfer_non_output_flookup]
QED

Theorem m2v_af_sccp_fold_support[local]:
  !is a. (!x c. const_lookup a.sl_vals x = CL_Const c ==> x IN P) /\
    (!i x. MEM i is /\ MEM x i.inst_outputs ==> x IN P) ==>
    !x c. const_lookup (FOLDL (\lat i. sccp_transfer_inst fn i lat) a is).sl_vals x = CL_Const c ==>
      x IN P
Proof
  Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  last_x_assum (qspec_then `sccp_transfer_inst fn h a` match_mp_tac) >> conj_tac
  >- (rpt strip_tac >> Cases_on `MEM x h.inst_outputs` >>
      metis_tac[sccp_transfer_non_output_flookup,const_lookup_def]) >>
  metis_tac[]
QED

Theorem m2v_af_sccp_fold_refine:
  ssa_form fn /\ fn_inst_wf fn ==>
  !is is1 a b.
    LIST_REL (af_inst_image fn) is is1 /\
    EVERY (\i. MEM i (fn_insts fn) /\ ~is_terminator i.inst_opcode) is /\
    ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) is)) /\
    a.sl_executable /\ b.sl_executable /\
    (!i x c. MEM i is /\ i.inst_opcode <> PHI /\ MEM x i.inst_outputs ==>
       const_lookup a.sl_vals x <> CL_Const c) /\
    (!j v c. MEM j (fn_insts fn) /\ j.inst_outputs = [v] /\ const_lookup a.sl_vals v = CL_Const c ==>
      (!op. j.inst_opcode = ASSIGN /\ j.inst_operands = [op] ==>
        const_eval_operand a.sl_vals op = CL_Const c) /\
      (j.inst_opcode = ADD \/ j.inst_opcode = SUB ==>
        const_try_fold j.inst_opcode a.sl_vals j.inst_operands = CL_Const c)) /\
    (!v c. const_lookup a.sl_vals v = CL_Const c ==> const_lookup b.sl_vals v = CL_Const c) ==>
    (!j v c. MEM j (fn_insts fn) /\ j.inst_outputs = [v] /\
      const_lookup (FOLDL (\lat i. sccp_transfer_inst fn i lat) a is).sl_vals v = CL_Const c ==>
      (!op. j.inst_opcode = ASSIGN /\ j.inst_operands = [op] ==>
        const_eval_operand (FOLDL (\lat i. sccp_transfer_inst fn i lat) a is).sl_vals op = CL_Const c) /\
      (j.inst_opcode = ADD \/ j.inst_opcode = SUB ==>
        const_try_fold j.inst_opcode (FOLDL (\lat i. sccp_transfer_inst fn i lat) a is).sl_vals j.inst_operands = CL_Const c)) /\
    (!v c. const_lookup (FOLDL (\lat i. sccp_transfer_inst fn i lat) a is).sl_vals v = CL_Const c ==>
      const_lookup (FOLDL (\lat i. sccp_transfer_inst (af_transform_function fn) i lat) b is1).sl_vals v = CL_Const c)
Proof
  strip_tac >> Induct >> Cases_on `is1`
  >- (simp_tac bool_ss [LIST_REL_def, EVERY_DEF, ALL_DISTINCT, FLAT, MAP, MEM, FOLDL] >>
      rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
      rpt conj_tac >> first_assum ACCEPT_TAC)
  >- simp_tac bool_ss [LIST_REL_def]
  >- simp_tac bool_ss [LIST_REL_def] >>
  qx_gen_tac `h0` >>
  rename1 `LIST_REL _ (h0 :: is) (h1 :: is1)` >>
  simp_tac bool_ss [LIST_REL_def, EVERY_DEF, FLAT, MAP, MEM, FOLDL] >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `aa = sccp_transfer_inst fn h0 a` >>
  qabbrev_tac `bb = sccp_transfer_inst (af_transform_function fn)
      h1 b` >>
  `aa.sl_executable /\ bb.sl_executable` by simp[Abbr`aa`,Abbr`bb`,sccp_transfer_executable] >>
  `h0.inst_opcode = PHI \/ !v c. MEM v h0.inst_outputs ==> const_lookup a.sl_vals v <> CL_Const c` by metis_tac[] >>
  `!j v c. MEM j is /\ j.inst_opcode <> PHI /\ MEM v j.inst_outputs ==> const_lookup aa.sl_vals v <> CL_Const c` by
    (rpt strip_tac >> `~MEM v h0.inst_outputs` by
      (fs[ALL_DISTINCT_APPEND,MEM_FLAT,MEM_MAP] >> metis_tac[]) >>
     fs[Abbr`aa`,const_lookup_def,sccp_transfer_non_output_flookup] >> metis_tac[]) >>
  `!j v c. MEM j (fn_insts fn) /\ j.inst_outputs = [v] /\ const_lookup aa.sl_vals v = CL_Const c ==>
      (!op. j.inst_opcode = ASSIGN /\ j.inst_operands = [op] ==>
        const_eval_operand aa.sl_vals op = CL_Const c) /\
      (j.inst_opcode = ADD \/ j.inst_opcode = SUB ==>
        const_try_fold j.inst_opcode aa.sl_vals j.inst_operands = CL_Const c)` by
    (simp[Abbr`aa`] >> match_mp_tac m2v_af_const_consistency_step >> asm_rewrite_tac[]) >>
  `!v c. const_lookup aa.sl_vals v = CL_Const c ==> const_lookup bb.sl_vals v = CL_Const c` by
    (simp[Abbr`aa`,Abbr`bb`] >> match_mp_tac m2v_af_const_step_refine >> asm_rewrite_tac[]) >>
  last_x_assum (qspecl_then [`is1`,`aa`,`bb`] match_mp_tac) >>
  qpat_assum `ALL_DISTINCT (_ ++ _)` (strip_assume_tac o REWRITE_RULE[ALL_DISTINCT_APPEND]) >>
  asm_rewrite_tac[]
QED

Theorem m2v_af_identity_other[local]:
  i.inst_opcode <> ADD /\ i.inst_opcode <> SUB ==>
  af_transform_inst dfg info i = i
Proof
  strip_tac >> simp[af_transform_inst_def] >> BasicProvers.EVERY_CASE_TAC >>
  gvs[] >> imp_res_tac af_rewrite_inst_cases >> gvs[]
QED

Theorem m2v_af_phi_fold_map[local]:
  !is is1. LIST_REL (\i i1. ?dfg info. i1 = af_transform_inst dfg info i) is is1 ==>
    !src vs lat. sccp_eval_phis_for_edge src vs is1 lat = sccp_eval_phis_for_edge src vs is lat
Proof
  Induct >> Cases_on `is1` >> simp[] >> rpt strip_tac >> gvs[] >>
  rename1 `sccp_eval_phis_for_edge _ _ (af_transform_inst _ _ inst :: _) _` >>
  Cases_on `inst.inst_opcode = PHI`
  >- simp[sccp_eval_phis_cons,af_transform_inst_def] >>
  simp[sccp_eval_phis_cons,af_transform_inst_not_phi]
QED

Theorem m2v_af_phi_consistency[local]:
  ssa_form fn /\ EVERY (\i. MEM i (fn_insts fn)) is /\
  (!i x c. MEM i is /\ i.inst_opcode = PHI /\ MEM x i.inst_outputs ==>
    const_lookup a.sl_vals x <> CL_Const c) /\
  (!j v c. MEM j (fn_insts fn) /\ j.inst_outputs = [v] /\ const_lookup a.sl_vals v = CL_Const c ==>
    (!op. j.inst_opcode = ASSIGN /\ j.inst_operands = [op] ==>
      const_eval_operand a.sl_vals op = CL_Const c) /\
    (j.inst_opcode = ADD \/ j.inst_opcode = SUB ==>
      const_try_fold j.inst_opcode a.sl_vals j.inst_operands = CL_Const c)) ==>
  !j v c. MEM j (fn_insts fn) /\ j.inst_outputs = [v] /\
    const_lookup (sccp_eval_phis_for_edge src a.sl_vals is a).sl_vals v = CL_Const c ==>
    (!op. j.inst_opcode = ASSIGN /\ j.inst_operands = [op] ==>
      const_eval_operand (sccp_eval_phis_for_edge src a.sl_vals is a).sl_vals op = CL_Const c) /\
    (j.inst_opcode = ADD \/ j.inst_opcode = SUB ==>
      const_try_fold j.inst_opcode (sccp_eval_phis_for_edge src a.sl_vals is a).sl_vals j.inst_operands = CL_Const c)
Proof
  strip_tac >>
  qabbrev_tac `b = sccp_eval_phis_for_edge src a.sl_vals is a` >>
  `!v c. const_lookup a.sl_vals v = CL_Const c ==> const_lookup b.sl_vals v = CL_Const c` by
    (rpt strip_tac >>
     `!i. MEM i is /\ i.inst_opcode = PHI ==> ~MEM v i.inst_outputs` by metis_tac[] >>
     fs[Abbr`b`,m2v_sccp_edge_phis_frame]) >>
  rpt gen_tac >> strip_tac >>
  `j.inst_opcode <> PHI ==> const_lookup a.sl_vals v = CL_Const c` by
    (strip_tac >>
     `!i. MEM i is /\ i.inst_opcode = PHI ==> ~MEM v i.inst_outputs` by
       (fs[EVERY_MEM] >> rpt strip_tac >> `i = j` by metis_tac[ssa_unique_output,MEM] >> gvs[]) >>
     fs[Abbr`b`,m2v_sccp_edge_phis_frame]) >>
  conj_tac
  >- (rpt strip_tac >> `const_lookup a.sl_vals v = CL_Const c` by fs[] >>
      qpat_x_assum `!j v c. MEM j _ /\ _ /\ _ ==> _` drule_all >> simp[] >>
      Cases_on `op` >> fs[const_eval_operand_def] >> metis_tac[]) >>
  strip_tac >> `const_lookup a.sl_vals v = CL_Const c` by fs[] >>
  qpat_x_assum `!j v c. MEM j _ /\ _ /\ _ ==> _` drule_all >> simp[] >>
  strip_tac >> irule trial_const_try_fold_outputs >> qexists_tac `a.sl_vals` >> simp[]
QED

Triviality m2v_af_lookup_slots:
  lookup_block l fn.fn_blocks = SOME blk ==>
  ?blk1. lookup_block l (af_transform_function fn).fn_blocks = SOME blk1 /\
        LIST_REL (af_inst_image fn) blk.bb_instructions blk1.bb_instructions
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`fn.fn_blocks`, `(af_transform_function fn).fn_blocks`,
    `\bb bb'. bb'.bb_label = bb.bb_label /\
       LIST_REL (af_inst_image fn) bb.bb_instructions bb'.bb_instructions`, `l`]
    branchOptCheckProofsTheory.lookup_block_LIST_REL) >>
  simp[af_transform_blocks] >> metis_tac[]
QED

Theorem m2v_af_block_last[local]:
  lookup_block l fn.fn_blocks = SOME blk /\
  lookup_block l (af_transform_function fn).fn_blocks = SOME blk1 /\
  blk.bb_instructions <> [] /\
  ((LAST blk.bb_instructions).inst_opcode = JNZ \/ (LAST blk.bb_instructions).inst_opcode = JMP) ==>
  blk1.bb_instructions <> [] /\
  LAST blk1.bb_instructions = LAST blk.bb_instructions
Proof
  strip_tac >> qpat_assum `lookup_block l fn.fn_blocks = SOME blk`
    (strip_assume_tac o MATCH_MP m2v_af_lookup_slots) >> gvs[] >>
  fs[LIST_REL_EL_EQN] >>
  `blk1.bb_instructions <> []` by metis_tac[LENGTH_EQ_0] >> simp[] >>
  qpat_x_assum `!n. _ ==> af_inst_image _ _ _`
    (qspec_then `PRE (LENGTH blk.bb_instructions)` mp_tac) >>
  `PRE (LENGTH blk.bb_instructions) < LENGTH blk.bb_instructions` by
    (Cases_on `blk.bb_instructions` >> fs[]) >>
  simp[GSYM LAST_EL] >>
  disch_then (qx_choose_then `cur` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) >>
  simp[m2v_af_identity_other]
QED

Theorem m2v_af_block_front[local]:
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\
  lookup_block l fn.fn_blocks = SOME blk /\
  lookup_block l (af_transform_function fn).fn_blocks = SOME blk1 /\
  a.sl_executable /\ b.sl_executable /\
  (!i x c. MEM i blk.bb_instructions /\ i.inst_opcode <> PHI /\ MEM x i.inst_outputs ==>
    const_lookup a.sl_vals x <> CL_Const c) /\
  (!j v c. MEM j (fn_insts fn) /\ j.inst_outputs = [v] /\ const_lookup a.sl_vals v = CL_Const c ==>
    (!op. j.inst_opcode = ASSIGN /\ j.inst_operands = [op] ==>
      const_eval_operand a.sl_vals op = CL_Const c) /\
    (j.inst_opcode = ADD \/ j.inst_opcode = SUB ==>
      const_try_fold j.inst_opcode a.sl_vals j.inst_operands = CL_Const c)) /\
  (!v c. const_lookup a.sl_vals v = CL_Const c ==> const_lookup b.sl_vals v = CL_Const c) ==>
  (!j v c. MEM j (fn_insts fn) /\ j.inst_outputs = [v] /\
    const_lookup (FOLDL (\lat i. sccp_transfer_inst fn i lat) a (FRONT blk.bb_instructions)).sl_vals v = CL_Const c ==>
    (!op. j.inst_opcode = ASSIGN /\ j.inst_operands = [op] ==>
      const_eval_operand (FOLDL (\lat i. sccp_transfer_inst fn i lat) a (FRONT blk.bb_instructions)).sl_vals op = CL_Const c) /\
    (j.inst_opcode = ADD \/ j.inst_opcode = SUB ==>
      const_try_fold j.inst_opcode (FOLDL (\lat i. sccp_transfer_inst fn i lat) a (FRONT blk.bb_instructions)).sl_vals j.inst_operands = CL_Const c)) /\
  (!v c. const_lookup (FOLDL (\lat i. sccp_transfer_inst fn i lat) a (FRONT blk.bb_instructions)).sl_vals v = CL_Const c ==>
    const_lookup (FOLDL (\lat i. sccp_transfer_inst (af_transform_function fn) i lat) b
      (FRONT blk1.bb_instructions)).sl_vals v = CL_Const c) /\
  (FOLDL (\lat i. sccp_transfer_inst fn i lat) a (FRONT blk.bb_instructions)).sl_targets = a.sl_targets /\
  (FOLDL (\lat i. sccp_transfer_inst (af_transform_function fn) i lat) b
    (FRONT blk1.bb_instructions)).sl_targets = b.sl_targets
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `MEM blk fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `LIST_REL (af_inst_image fn) blk.bb_instructions blk1.bb_instructions` by
    (qpat_assum `lookup_block l fn.fn_blocks = SOME blk`
      (strip_assume_tac o MATCH_MP m2v_af_lookup_slots) >> gvs[]) >>
  `bb_well_formed blk` by metis_tac[wf_function_def] >>
  `blk.bb_instructions <> []` by fs[bb_well_formed_def] >>
  `EVERY (\i. ~is_terminator i.inst_opcode) (FRONT blk.bb_instructions)` by
    metis_tac[bb_well_formed_front_nonterminators] >>
  `ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) blk.bb_instructions))` by
    (irule ssa_block_outputs_all_distinct >> fs[ssa_form_def,fn_insts_def] >> metis_tac[]) >>
  `FRONT blk.bb_instructions ++ [LAST blk.bb_instructions] = blk.bb_instructions` by simp[APPEND_FRONT_LAST] >>
  `ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) (FRONT blk.bb_instructions)))` by
    (qpat_x_assum `ALL_DISTINCT (FLAT (MAP _ blk.bb_instructions))` mp_tac >>
     pop_assum (fn th => ONCE_REWRITE_TAC[GSYM th]) >> simp[ALL_DISTINCT_APPEND,FLAT_APPEND,rich_listTheory.FRONT_APPEND]) >>
  `EVERY (\i. MEM i (fn_insts fn) /\ ~is_terminator i.inst_opcode) (FRONT blk.bb_instructions)` by
    (fs[EVERY_MEM] >> metis_tac[rich_listTheory.MEM_FRONT_NOT_NIL,MEM_fn_insts]) >>
  `LENGTH blk1.bb_instructions = LENGTH blk.bb_instructions` by
    metis_tac[LIST_REL_LENGTH] >>
  `blk1.bb_instructions <> []` by metis_tac[LENGTH_EQ_0] >>
  `LIST_REL (af_inst_image fn) (FRONT blk.bb_instructions) (FRONT blk1.bb_instructions)` by
    (simp[FRONT_BY_TAKE] >> irule LIST_REL_TAKE >> simp[]) >>
  `EVERY (\i. ~is_terminator i.inst_opcode) (FRONT blk1.bb_instructions)` by
    (qpat_assum `LIST_REL _ (FRONT _) (FRONT _)` mp_tac >>
     simp_tac (srw_ss()) [EVERY_EL, LIST_REL_EL_EQN] >>
     strip_tac >> gen_tac >> disch_tac >>
     `n < LENGTH (FRONT blk.bb_instructions)` by metis_tac[] >>
     qpat_assum `!n. _ ==> af_inst_image fn _ _`
       (fn th => qpat_assum `n < LENGTH (FRONT blk.bb_instructions)`
         (qx_choose_then `cur` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) o
          MATCH_MP (Q.SPEC `n` th))) >>
     simp[af_transform_inst_terminator] >>
     qpat_assum `EVERY (\i. ~is_terminator i.inst_opcode) (FRONT blk.bb_instructions)`
       (mp_tac o REWRITE_RULE [EVERY_EL]) >>
     disch_then (qspec_then `n` mp_tac) >> BETA_TAC >> asm_rewrite_tac[]) >>
  mp_tac (Q.INST [`fn` |-> `fn`] m2v_af_sccp_fold_refine) >>
  (impl_tac >- asm_rewrite_tac[]) >>
  disch_then (qspecl_then [`FRONT blk.bb_instructions`, `FRONT blk1.bb_instructions`, `a`, `b`] mp_tac) >>
  (impl_tac >- (asm_rewrite_tac[] >> metis_tac[rich_listTheory.MEM_FRONT_NOT_NIL])) >>
  disch_then (fn th => REWRITE_TAC [th]) >>
  conj_tac >> match_mp_tac trial_sccp_nonterm_targets >> first_assum ACCEPT_TAC
QED

Theorem m2v_af_sccp_term_values[local]:
  is_terminator i.inst_opcode ==> (sccp_transfer_inst fn i a).sl_vals = a.sl_vals
Proof
  simp[sccp_transfer_inst_def] >> BasicProvers.EVERY_CASE_TAC >> simp[]
QED

Theorem m2v_af_jnz_target[local]:
  i.inst_opcode = JNZ /\ a.sl_executable /\ b.sl_executable /\
  a.sl_targets = FEMPTY /\ b.sl_targets = FEMPTY /\
  (!v c. const_lookup a.sl_vals v = CL_Const c ==> const_lookup b.sl_vals v = CL_Const c) /\
  FDOM (sccp_transfer_inst fn i a).sl_targets = {w} ==>
  FDOM (sccp_transfer_inst g i b).sl_targets = {w}
Proof
  strip_tac >>
  `sccp_transfer_inst g i b = sccp_transfer_inst fn i b` by simp[sccp_transfer_inst_def] >>
  mp_tac (Q.INST [`xs` |-> `[]`, `i` |-> `i`, `a` |-> `a`, `b` |-> `b`, `fn` |-> `fn`, `w` |-> `w`]
    trial_sccp_jnz_run_singleton_refine) >> simp[]
QED

Theorem m2v_af_block_run[local]:
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\
  lookup_block l fn.fn_blocks = SOME blk /\
  lookup_block l (af_transform_function fn).fn_blocks = SOME blk1 /\
  blk.bb_instructions <> [] /\
  a.sl_executable /\ b.sl_executable /\ a.sl_targets = FEMPTY /\ b.sl_targets = FEMPTY /\
  (!i x c. MEM i blk.bb_instructions /\ i.inst_opcode <> PHI /\ MEM x i.inst_outputs ==>
    const_lookup a.sl_vals x <> CL_Const c) /\
  (!j v c. MEM j (fn_insts fn) /\ j.inst_outputs = [v] /\ const_lookup a.sl_vals v = CL_Const c ==>
    (!op. j.inst_opcode = ASSIGN /\ j.inst_operands = [op] ==>
      const_eval_operand a.sl_vals op = CL_Const c) /\
    (j.inst_opcode = ADD \/ j.inst_opcode = SUB ==>
      const_try_fold j.inst_opcode a.sl_vals j.inst_operands = CL_Const c)) /\
  (!v c. const_lookup a.sl_vals v = CL_Const c ==> const_lookup b.sl_vals v = CL_Const c) /\
  a1 = FOLDL (\lat i. sccp_transfer_inst fn i lat) a blk.bb_instructions /\
  b1 = FOLDL (\lat i. sccp_transfer_inst (af_transform_function fn) i lat) b
    blk1.bb_instructions /\
  ((LAST blk.bb_instructions).inst_opcode = JNZ /\ FDOM a1.sl_targets = {w} \/
   (LAST blk.bb_instructions).inst_opcode = JMP /\ (LAST blk.bb_instructions).inst_operands = [Label w]) ==>
  a1.sl_executable /\ b1.sl_executable /\ FDOM a1.sl_targets = {w} /\ FDOM b1.sl_targets = {w} /\
  (!j v c. MEM j (fn_insts fn) /\ j.inst_outputs = [v] /\ const_lookup a1.sl_vals v = CL_Const c ==>
    (!op. j.inst_opcode = ASSIGN /\ j.inst_operands = [op] ==>
      const_eval_operand a1.sl_vals op = CL_Const c) /\
    (j.inst_opcode = ADD \/ j.inst_opcode = SUB ==>
      const_try_fold j.inst_opcode a1.sl_vals j.inst_operands = CL_Const c)) /\
  (!v c. const_lookup a1.sl_vals v = CL_Const c ==> const_lookup b1.sl_vals v = CL_Const c)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `xs = FRONT blk.bb_instructions` >>
  qabbrev_tac `xs1 = FRONT blk1.bb_instructions` >>
  qabbrev_tac `i = LAST blk.bb_instructions` >>
  qabbrev_tac `a0 = FOLDL (\lat j. sccp_transfer_inst fn j lat) a xs` >>
  qabbrev_tac `b0 = FOLDL (\lat j. sccp_transfer_inst (af_transform_function fn) j lat) b
    xs1` >>
  `a0.sl_executable /\ b0.sl_executable` by simp[Abbr`a0`,Abbr`b0`,trial_sccp_fold_exec] >>
  `is_terminator i.inst_opcode` by (fs[Abbr `i`] >> metis_tac[is_terminator_def]) >>
  `blk1.bb_instructions <> [] /\ LAST blk1.bb_instructions = i` by
    (simp[Abbr `i`] >> match_mp_tac (Q.INST [`l` |-> `l`, `fn` |-> `fn`] m2v_af_block_last) >>
     asm_rewrite_tac[] >> metis_tac[]) >>
  `xs ++ [i] = blk.bb_instructions` by simp[Abbr`xs`,Abbr`i`,APPEND_FRONT_LAST] >>
  `xs1 ++ [i] = blk1.bb_instructions` by
    (qpat_assum `LAST blk1.bb_instructions = i` (SUBST1_TAC o SYM) >>
     simp[Abbr `xs1`, APPEND_FRONT_LAST]) >>
  `a1 = sccp_transfer_inst fn i a0 /\ b1 = sccp_transfer_inst (af_transform_function fn) i b0` by
    (qpat_x_assum `a1 = _` mp_tac >> qpat_x_assum `b1 = _` mp_tac >>
     qpat_x_assum `xs ++ [i] = _` (fn th => ONCE_REWRITE_TAC[GSYM th]) >>
     qpat_x_assum `xs1 ++ [i] = _` (fn th => ONCE_REWRITE_TAC[GSYM th]) >>
     simp[Abbr`a0`,Abbr`b0`,rich_listTheory.FOLDL_APPEND]) >>
  qpat_x_assum `a1 = FOLDL _ _ _` kall_tac >> qpat_x_assum `b1 = FOLDL _ _ _` kall_tac >>
  `a1.sl_vals = a0.sl_vals /\ b1.sl_vals = b0.sl_vals` by simp[m2v_af_sccp_term_values] >>
  `a1.sl_executable /\ b1.sl_executable` by simp[sccp_transfer_executable] >>
  mp_tac (Q.INST [`fn` |-> `fn`,`blk` |-> `blk`,`blk1` |-> `blk1`,`l` |-> `l`,`a` |-> `a`,`b` |-> `b`] m2v_af_block_front) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  qpat_x_assum `Abbrev (xs = _)` (fn th => REWRITE_TAC[GSYM (REWRITE_RULE[markerTheory.Abbrev_def] th)]) >>
  qpat_x_assum `Abbrev (xs1 = _)` (fn th => REWRITE_TAC[GSYM (REWRITE_RULE[markerTheory.Abbrev_def] th)]) >>
  qpat_x_assum `Abbrev (a0 = _)` (fn th => REWRITE_TAC[GSYM (REWRITE_RULE[markerTheory.Abbrev_def] th)]) >>
  qpat_x_assum `Abbrev (b0 = _)` (fn th => REWRITE_TAC[GSYM (REWRITE_RULE[markerTheory.Abbrev_def] th)]) >>
  strip_tac >>
  `a0.sl_targets = FEMPTY /\ b0.sl_targets = FEMPTY` by metis_tac[] >>
  `FDOM a1.sl_targets = {w} /\ FDOM b1.sl_targets = {w}` by
    (qpat_x_assum `a1 = sccp_transfer_inst _ _ _` SUBST_ALL_TAC >>
     qpat_x_assum `b1 = sccp_transfer_inst _ _ _` SUBST_ALL_TAC >>
     qpat_x_assum `i.inst_opcode = JNZ /\ _ \/ _` strip_assume_tac
     >- (fs[] >> match_mp_tac (Q.INST [`fn` |-> `fn`,`g` |-> `af_transform_function fn`,
            `a` |-> `a0`,`b` |-> `b0`,`i` |-> `i`,`w` |-> `w`] m2v_af_jnz_target) >> fs[]) >>
     simp[sccp_transfer_inst_def,is_terminator_def,FDOM_FUPDATE_LIST]) >>
  simp[] >> first_assum ACCEPT_TAC
QED

Theorem m2v_af_edge_run[local]:
  ssa_form fn /\ lookup_block v fn.fn_blocks = SOME blk /\
  a.sl_executable /\ b.sl_executable /\ FDOM a.sl_targets = {v} /\ FDOM b.sl_targets = {v} /\
  (!i x c. MEM i blk.bb_instructions /\ MEM x i.inst_outputs ==> const_lookup a.sl_vals x <> CL_Const c) /\
  (!j v c. MEM j (fn_insts fn) /\ j.inst_outputs = [v] /\ const_lookup a.sl_vals v = CL_Const c ==>
    (!op. j.inst_opcode = ASSIGN /\ j.inst_operands = [op] ==>
      const_eval_operand a.sl_vals op = CL_Const c) /\
    (j.inst_opcode = ADD \/ j.inst_opcode = SUB ==>
      const_try_fold j.inst_opcode a.sl_vals j.inst_operands = CL_Const c)) /\
  (!v c. const_lookup a.sl_vals v = CL_Const c ==> const_lookup b.sl_vals v = CL_Const c) /\
  a1 = sccp_edge_transfer fn u v a /\ b1 = sccp_edge_transfer (af_transform_function fn) u v b ==>
  a1.sl_executable /\ b1.sl_executable /\ a1.sl_targets = FEMPTY /\ b1.sl_targets = FEMPTY /\
  (!i x c. MEM i blk.bb_instructions /\ i.inst_opcode <> PHI /\ MEM x i.inst_outputs ==>
    const_lookup a1.sl_vals x <> CL_Const c) /\
  (!j v c. MEM j (fn_insts fn) /\ j.inst_outputs = [v] /\ const_lookup a1.sl_vals v = CL_Const c ==>
    (!op. j.inst_opcode = ASSIGN /\ j.inst_operands = [op] ==>
      const_eval_operand a1.sl_vals op = CL_Const c) /\
    (j.inst_opcode = ADD \/ j.inst_opcode = SUB ==>
      const_try_fold j.inst_opcode a1.sl_vals j.inst_operands = CL_Const c)) /\
  (!v c. const_lookup a1.sl_vals v = CL_Const c ==> const_lookup b1.sl_vals v = CL_Const c)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `FLOOKUP a.sl_targets v <> NONE /\ FLOOKUP b.sl_targets v <> NONE` by fs[FLOOKUP_DEF] >>
  drule m2v_af_lookup_slots >> disch_then (qx_choose_then `blk1` strip_assume_tac) >>
  `LIST_REL (\i i1. ?dfg info. i1 = af_transform_inst dfg info i)
     blk.bb_instructions blk1.bb_instructions` by
    (irule LIST_REL_mono >> qexists_tac `af_inst_image fn` >> simp[] >> metis_tac[]) >>
  `b1 = sccp_edge_transfer fn u v b` by simp[sccp_edge_transfer_def,m2v_af_phi_fold_map] >>
  qpat_x_assum `b1 = sccp_edge_transfer (af_transform_function fn) _ _ _` kall_tac >>
  `MEM blk fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `EVERY (\i. MEM i (fn_insts fn)) blk.bb_instructions` by (simp[EVERY_MEM] >> metis_tac[MEM_fn_insts]) >>
  `a1.sl_executable /\ b1.sl_executable /\ a1.sl_targets = FEMPTY /\ b1.sl_targets = FEMPTY` by
    simp[sccp_edge_transfer_def,m2v_sccp_edge_phis_metadata] >>
  `!x c. const_lookup a1.sl_vals x = CL_Const c ==> const_lookup b1.sl_vals x = CL_Const c` by
    (mp_tac (Q.SPECL [`fn`,`u`,`v`,`a`,`b`] sccp_edge_transfer_const_refine) >> simp[]) >>
  `a1 = sccp_eval_phis_for_edge u a.sl_vals blk.bb_instructions (a with sl_targets := FEMPTY)` by
    simp[sccp_edge_transfer_def] >>
  qpat_x_assum `a1 = sccp_edge_transfer _ _ _ _` kall_tac >>
  `!i x c. MEM i blk.bb_instructions /\ i.inst_opcode <> PHI /\ MEM x i.inst_outputs ==>
     const_lookup a1.sl_vals x <> CL_Const c` by
    (rpt strip_tac >> `!j. MEM j blk.bb_instructions /\ j.inst_opcode = PHI ==> ~MEM x j.inst_outputs` by
       (rpt strip_tac >> `MEM i (fn_insts fn) /\ MEM j (fn_insts fn)` by metis_tac[MEM_fn_insts] >>
        `i = j` by metis_tac[ssa_unique_output] >> gvs[]) >>
     `const_lookup a1.sl_vals x = const_lookup a.sl_vals x` by
       (mp_tac (Q.INST [`lat` |-> `a with sl_targets := FEMPTY`,`vs` |-> `a.sl_vals`,
          `p` |-> `u`,`is` |-> `blk.bb_instructions`,`z` |-> `x`] m2v_sccp_edge_phis_frame) >>
        simp[] >> qpat_x_assum `a1 = sccp_eval_phis_for_edge _ _ _ _` SUBST_ALL_TAC >> fs[]) >>
     metis_tac[]) >>
  mp_tac (Q.INST [`fn` |-> `fn`,`is` |-> `blk.bb_instructions`,
    `src` |-> `u`,`a` |-> `a with sl_targets := FEMPTY`] m2v_af_phi_consistency) >>
  simp[] >> impl_tac >- (conj_tac >- metis_tac[] >> first_assum ACCEPT_TAC) >>
  strip_tac >> qpat_x_assum `a1 = sccp_eval_phis_for_edge _ _ _ _` SUBST_ALL_TAC >>
  simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem m2v_af_block_run_bottom[local]:
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\
  lookup_block l fn.fn_blocks = SOME blk /\
  lookup_block l (af_transform_function fn).fn_blocks = SOME blk1 /\
  blk.bb_instructions <> [] /\
  a1 = FOLDL (\lat i. sccp_transfer_inst fn i lat) (sccp_bottom with sl_executable := T) blk.bb_instructions /\
  b1 = FOLDL (\lat i. sccp_transfer_inst (af_transform_function fn) i lat) (sccp_bottom with sl_executable := T)
    blk1.bb_instructions /\
  ((LAST blk.bb_instructions).inst_opcode = JNZ /\ FDOM a1.sl_targets = {w} \/
   (LAST blk.bb_instructions).inst_opcode = JMP /\ (LAST blk.bb_instructions).inst_operands = [Label w]) ==>
  a1.sl_executable /\ b1.sl_executable /\ FDOM a1.sl_targets = {w} /\ FDOM b1.sl_targets = {w} /\
  (!j v c. MEM j (fn_insts fn) /\ j.inst_outputs = [v] /\ const_lookup a1.sl_vals v = CL_Const c ==>
    (!op. j.inst_opcode = ASSIGN /\ j.inst_operands = [op] ==>
      const_eval_operand a1.sl_vals op = CL_Const c) /\
    (j.inst_opcode = ADD \/ j.inst_opcode = SUB ==>
      const_try_fold j.inst_opcode a1.sl_vals j.inst_operands = CL_Const c)) /\
  (!v c. const_lookup a1.sl_vals v = CL_Const c ==> const_lookup b1.sl_vals v = CL_Const c) /\
  (!v c. const_lookup a1.sl_vals v = CL_Const c ==> ?j. MEM j blk.bb_instructions /\ MEM v j.inst_outputs)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!v c. const_lookup a1.sl_vals v = CL_Const c ==> ?j. MEM j blk.bb_instructions /\ MEM v j.inst_outputs` by
    (mp_tac (Q.SPECL [`blk.bb_instructions`,`sccp_bottom with sl_executable := T`]
       (Q.INST [`P` |-> `{x | ?j. MEM j blk.bb_instructions /\ MEM x j.inst_outputs}`] m2v_af_sccp_fold_support)) >>
     simp[sccp_bottom_def,const_lookup_def] >> metis_tac[]) >>
  mp_tac (Q.INST [`fn` |-> `fn`,`blk` |-> `blk`,`blk1` |-> `blk1`,`l` |-> `l`,`a1` |-> `a1`,`b1` |-> `b1`,`w` |-> `w`,
    `a` |-> `sccp_bottom with sl_executable := T`,`b` |-> `sccp_bottom with sl_executable := T`] m2v_af_block_run) >>
  (impl_tac >- (asm_rewrite_tac[] >> simp_tac (srw_ss()) [sccp_bottom_def,const_lookup_def])) >>
  disch_then (map_every assume_tac o CONJUNCTS) >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem m2v_af_distinct_block_outputs[local]:
  wf_function fn /\ ssa_form fn /\ lookup_block u fn.fn_blocks = SOME ub /\
  lookup_block v fn.fn_blocks = SOME vb /\ u <> v /\
  MEM i ub.bb_instructions /\ MEM j vb.bb_instructions /\ MEM x i.inst_outputs ==>
  ~MEM x j.inst_outputs
Proof
  rpt strip_tac >>
  `MEM ub fn.fn_blocks /\ MEM vb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `MEM i (fn_insts fn) /\ MEM j (fn_insts fn)` by metis_tac[MEM_fn_insts] >>
  `i = j` by metis_tac[ssa_unique_output] >>
  `ub = vb` by metis_tac[inst_in_unique_block,wf_function_def] >>
  metis_tac[lookup_block_label]
QED

Theorem m2v_af_branch_forces:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ branch_forces F fn u v w ==>
  branch_forces F (af_transform_function fn) u v w
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> `ssa_form fn` by fs[wf_ssa_def] >>
  fs[branch_forces_def,LET_THM] >> gvs[] >>
  qabbrev_tac `f = af_transform_function fn` >>
  qabbrev_tac `z = sccp_bottom with sl_executable := T` >>
  qpat_assum `lookup_block v fn.fn_blocks = SOME vb`
    (qx_choose_then `vb1` strip_assume_tac o MATCH_MP m2v_af_lookup_slots) >>
  `lookup_block v f.fn_blocks = SOME vb1` by simp[Abbr `f`] >>
  `vb1.bb_instructions <> [] /\ LAST vb1.bb_instructions = LAST vb.bb_instructions` by
    (match_mp_tac (Q.INST [`l` |-> `v`, `fn` |-> `fn`] m2v_af_block_last) >> simp[]) >>
  qexists_tac `vb1` >> simp[] >>
  Cases_on `u = v` >> fs[]
  >- (mp_tac (Q.INST [`fn` |-> `fn`,`blk` |-> `vb`,`blk1` |-> `vb1`,`l` |-> `v`,`w` |-> `w`,
        `a1` |-> `FOLDL (\lat i. sccp_transfer_inst fn i lat) z vb.bb_instructions`,
        `b1` |-> `FOLDL (\lat i. sccp_transfer_inst f i lat) z vb1.bb_instructions`] m2v_af_block_run_bottom) >>
      (impl_tac >- (asm_rewrite_tac[] >> simp[Abbr `f`, Abbr `z`])) >>
      disch_then (map_every assume_tac o CONJUNCTS) >> first_assum ACCEPT_TAC) >>
  qpat_assum `lookup_block u fn.fn_blocks = SOME ub`
    (qx_choose_then `ub1` strip_assume_tac o MATCH_MP m2v_af_lookup_slots) >>
  `lookup_block u f.fn_blocks = SOME ub1` by simp[Abbr `f`] >>
  `ub1.bb_instructions <> [] /\ LAST ub1.bb_instructions = LAST ub.bb_instructions` by
    (match_mp_tac (Q.INST [`l` |-> `u`, `fn` |-> `fn`] m2v_af_block_last) >> simp[]) >>
  qabbrev_tac `a1 = FOLDL (\lat i. sccp_transfer_inst fn i lat) z ub.bb_instructions` >>
  qabbrev_tac `b1 = FOLDL (\lat i. sccp_transfer_inst f i lat) z ub1.bb_instructions` >>
  mp_tac (Q.INST [`fn` |-> `fn`,`blk` |-> `ub`,`blk1` |-> `ub1`,`l` |-> `u`,`w` |-> `v`,`a1` |-> `a1`,`b1` |-> `b1`] m2v_af_block_run_bottom) >>
  (impl_tac >- (asm_rewrite_tac[] >> simp[Abbr`a1`,Abbr`b1`,Abbr`f`,Abbr`z`])) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!i x c. MEM i vb.bb_instructions /\ MEM x i.inst_outputs ==> const_lookup a1.sl_vals x <> CL_Const c` by
    (rpt strip_tac >> qpat_x_assum `!v c. const_lookup a1.sl_vals v = _ ==> ?j. _` drule >> strip_tac >>
     mp_tac (Q.INST [`i` |-> `j`, `j` |-> `i`] m2v_af_distinct_block_outputs) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> asm_rewrite_tac[]) >>
  qabbrev_tac `a2 = sccp_edge_transfer fn u v a1` >>
  qabbrev_tac `b2 = sccp_edge_transfer f u v b1` >>
  mp_tac (Q.INST [`fn` |-> `fn`,`blk` |-> `vb`,`u` |-> `u`,`v` |-> `v`,
      `a` |-> `a1`,`b` |-> `b1`,`a1` |-> `a2`,`b1` |-> `b2`] m2v_af_edge_run) >>
  (impl_tac >- (asm_rewrite_tac[] >> simp[Abbr`a2`,Abbr`b2`,Abbr`f`])) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`fn` |-> `fn`,`blk` |-> `vb`,`blk1` |-> `vb1`,`l` |-> `v`,`w` |-> `w`,`a` |-> `a2`,`b` |-> `b2`,
    `a1` |-> `FOLDL (\lat i. sccp_transfer_inst fn i lat) a2 vb.bb_instructions`,
    `b1` |-> `FOLDL (\lat i. sccp_transfer_inst f i lat) b2 vb1.bb_instructions`] m2v_af_block_run) >>
  (impl_tac >- (asm_rewrite_tac[] >> simp[Abbr`f`,Abbr`a2`])) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qexists_tac `ub1` >>
  simp[Abbr`b2`,Abbr`b1`,Abbr`f`,Abbr`z`]
QED
