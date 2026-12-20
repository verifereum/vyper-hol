Theory o2M2vAfSccpScratch
Ancestors
  affineFoldingDefs affineFoldingProofs affineFoldingCorrectness
  sccpDefs sccpProofsBase o2M2vMssaSccpBodyScratch
  o2M2vStoreTrialScratch
  venomWf venomInst venomFnInstsProofs allocaRemapSSA
  dfgAnalysisProps dfgDefs passSharedDefs list alist finite_map words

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

Theorem m2v_af_const_step_refine:
  ssa_form fn /\ fn_inst_wf fn /\ MEM i (fn_insts fn) /\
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
    const_lookup (sccp_transfer_inst (af_transform_function fn)
      (af_transform_inst (dfg_build_function fn) (af_compute_fn_var_info fn) i) b).sl_vals v = CL_Const c
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `r = af_transform_inst (dfg_build_function fn) (af_compute_fn_var_info fn) i` >>
  qabbrev_tac `aa = sccp_transfer_inst fn i a` >>
  qabbrev_tac `bb = sccp_transfer_inst (af_transform_function fn) r b` >>
  `r.inst_outputs = i.inst_outputs` by simp[Abbr`r`,af_transform_inst_outputs] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `r = i`
  >- (fs[Abbr`aa`,Abbr`bb`] >> irule m2v_af_same_step_refine >> metis_tac[]) >>
  Cases_on `MEM v i.inst_outputs`
  >- (`af_rewrite_inst (dfg_build_function fn) (af_compute_fn_var_info fn) i = SOME r` by
        (qpat_x_assum `Abbrev (r = _)` mp_tac >>
         simp[markerTheory.Abbrev_def,af_transform_inst_def] >>
         Cases_on `af_rewrite_inst (dfg_build_function fn) (af_compute_fn_var_info fn) i` >>
         simp[] >> BasicProvers.EVERY_CASE_TAC >> simp[]) >>
      `(i.inst_opcode = ADD \/ i.inst_opcode = SUB) /\
       i.inst_outputs = [v] /\ r.inst_outputs = [v]` by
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
      `!p. MEM p r.inst_operands ==> ?d. const_eval_operand a.sl_vals p = CL_Const d` by
        (match_mp_tac (Q.INST [`dfg` |-> `dfg_build_function fn`,
           `info` |-> `af_compute_fn_var_info fn`, `i` |-> `i`] m2v_af_rewrite_operands_known) >> simp[] >>
         rpt strip_tac >> irule m2v_af_effective_base_known >>
         conj_tac >- metis_tac[] >> qexists_tac `fn` >> simp[] >> first_assum ACCEPT_TAC) >>
      `!p d. const_eval_operand a.sl_vals p = CL_Const d ==>
        const_eval_operand aa.sl_vals p = CL_Const d /\ const_eval_operand b.sl_vals p = CL_Const d` by
        (Cases_on `p` >> simp[const_eval_operand_def] >> metis_tac[m2v_af_const_step_frame]) >>
      `!p. MEM p r.inst_operands ==> ?d. const_eval_operand aa.sl_vals p = CL_Const d` by metis_tac[] >>
      `!p d. MEM p r.inst_operands /\ const_eval_operand aa.sl_vals p = CL_Const d ==>
             const_eval_operand b.sl_vals p = CL_Const d` by metis_tac[const_val_11] >>
      `!j v c. MEM j (fn_insts fn) /\ j.inst_outputs = [v] /\ const_lookup aa.sl_vals v = CL_Const c ==>
        (!op. j.inst_opcode = ASSIGN /\ j.inst_operands = [op] ==>
              const_eval_operand aa.sl_vals op = CL_Const c) /\
        (j.inst_opcode = ADD \/ j.inst_opcode = SUB ==>
         const_try_fold j.inst_opcode aa.sl_vals j.inst_operands = CL_Const c)` by
          (simp[Abbr`aa`] >> match_mp_tac m2v_af_const_consistency_step >> simp[] >> first_assum ACCEPT_TAC) >>
      `((r.inst_opcode = ASSIGN /\ ?op. r.inst_operands = [op] /\
         const_eval_operand aa.sl_vals op = CL_Const c) \/
        (r.inst_opcode = ADD /\ const_try_fold ADD aa.sl_vals r.inst_operands = CL_Const c))` by
        (match_mp_tac (Q.INST [`vals` |-> `aa.sl_vals`, `dfg` |-> `dfg_build_function fn`,
          `info` |-> `af_compute_fn_var_info fn`, `i` |-> `i`, `r` |-> `r`, `v` |-> `v`, `c` |-> `c`]
          m2v_af_rewrite_const_from_info) >>
         simp[] >> match_mp_tac m2v_af_const_info_sound >> simp[] >> first_assum ACCEPT_TAC) >>
      simp[Abbr`bb`] >> match_mp_tac (Q.INST [`vals` |-> `aa.sl_vals`, `r` |-> `r`,
        `b` |-> `b`, `v` |-> `v`, `c` |-> `c`, `f` |-> `af_transform_function fn`] m2v_af_rewritten_step) >>
      simp[] >> metis_tac[]) >>
  fs[Abbr`aa`,Abbr`bb`,const_lookup_def,sccp_transfer_non_output_flookup]
QED
