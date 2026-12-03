Theory functionInlinerSiteReachRanges
Ancestors
  functionInlinerSiteReachSync functionInlinerSiteStep functionInlinerSiteRun
  functionInlinerSiteRel o1LowerDloadOccurrence o1LowerDloadRelocationKernel
  o1LowerDloadAddressArithmetic o1LowerDloadJointRelation
  frameRelocationGuardedValues contextCodegenRelProps memLocDefs
  ptrDiscipline codegenRel contextCodegenRel venomInst venomState venomExecProofs
  pointerConfinedDefs o1ContractMakeSsaPtrOk venomWf words arithmetic list rich_list option
  functionInlinerSiteGuard functionInlinerSiteInv functionInlinerSiteShape functionInlinerContract
  frameRawProjection contextRawReachable ctxLookupAgree ctxLookupAgreeHelpers fcgDefs
  o1ContractSimplifyCfgSrcFrame simplifyCfgAvailability unitTransformDefs unitShapeDefs
  o1PassContract o1LowerDloadJointScalar lowerDloadSafetyValues allocaFrontierBound
  pred_set finite_map venomExecSemantics pair

(* Keep the relocation selected by the operand's occurrence/provenance.
   The disjunction of possible byte demands alone does not identify it. *)
Theorem inl_reach_range_offsets[local]:
  inl_value_agree sites dyn h g {} x y /\
  inl_reach_prov sites dyn h g tg /\
  occurrence_param_ok fl B owners h g /\
  ld_joint_erasure sites B /\ ld_joint_geometry sites FEMPTY lo owners /\
  (!b z c. FLOOKUP dyn (b,z) = SOME c ==>
            b+z < dimword (:256) /\ c+z < dimword (:256)) /\
  (g = NONE ==> w2n x + len <= lo) /\
  (!b z. g = SOME (b,z) ==> b <= w2n x /\ w2n x + len <= b+z) /\
  0 < len /\ inl_reach_mem_taint lo sites dyn tn tt ==>
  (!j. j < len /\ w2n y+j IN tt.t_mem ==> w2n x+j IN tn.t_mem) /\
  case g of
    NONE => tg = NONE /\ w2n y = w2n x
  | SOME (b,z) => ?c. tg = SOME (c,z) /\ w2n y+b = w2n x+c
Proof
  strip_tac >> Cases_on `g`
  >- (Cases_on `h` >> gvs[occurrence_param_ok_def, inl_value_agree_def,
                          inl_reach_prov_def, word_agree_except_empty] >>
      `x = y` by metis_tac[word_agree_except_empty] >>
      gvs[inl_reach_mem_taint_def] >> rpt strip_tac >>
      `w2n y + j < lo` by decide_tac >> metis_tac[ADD_COMM]) >>
  PairCases_on `x'` >> rename1 `inl_value_agree _ _ _ (SOME (b,z)) _ _ _` >>
  `b <= w2n x /\ w2n x + len <= b+z` by metis_tac[] >>
  `0 < z` by decide_tac >>
  Cases_on `h`
  >- (gvs[inl_reach_prov_def, inl_value_agree_def] >>
      rename1 `FLOOKUP dyn (b,z) = SOME c` >>
      `b+z < dimword (:256) /\ c+z < dimword (:256)` by metis_tac[] >>
      `w2n (x + n2w c - n2w b) = c + (w2n x-b)` by
        (irule lower_dload_translate_endpoint >> simp[] >> qexists_tac `z` >> simp[] >> decide_tac) >>
      conj_tac >- (rpt strip_tac >> fs[inl_reach_mem_taint_def] >>
        `w2n x-b+j < z /\ b+(w2n x-b+j) = w2n x+j /\
         c+(w2n x-b+j) = w2n (x + n2w c - n2w b)+j` by decide_tac >> metis_tac[ADD_COMM]) >>
      decide_tac) >>
  gvs[inl_reach_prov_def, inl_value_agree_def, ld_value_agree_pointer] >>
  rename1 `FLOOKUP sites id = SOME (b,c,z)` >>
  `b+z < dimword (:256) /\ c+z < dimword (:256)` by
    (fs[ld_joint_geometry_def] >> metis_tac[]) >>
  `w2n (x + n2w c - n2w b) = c + (w2n x-b)` by
    (irule lower_dload_translate_endpoint >> simp[] >> qexists_tac `z` >> simp[] >> decide_tac) >>
  conj_tac >- (rpt strip_tac >> fs[inl_reach_mem_taint_def] >>
    `w2n x-b+j < z /\ b+(w2n x-b+j) = w2n x+j /\
     c+(w2n x-b+j) = w2n (x + n2w c - n2w b)+j` by decide_tac >> metis_tac[ADD_COMM]) >>
  decide_tac
QED

(* On the single-access interface, a descriptor and one actual range
   determine both evaluated operands. DRET has no such descriptor. *)
Theorem inl_reach_range_eval[local]:
  (if writing then mem_write_ops inst else mem_read_ops inst) = SOME ops /\
  MEM (off,len) ((if writing then source_memory_write_ranges
                             else source_memory_read_ranges) inst s) ==>
  (?vs. eval_operands inst.inst_operands s = SOME vs) /\
  ?sz x n. ops.iao_max_size = SOME sz /\ eval_operand sz s = SOME n /\
           eval_operand ops.iao_ofst s = SOME x /\ off = w2n x /\ len = w2n n
Proof
  Cases_on `writing` >> strip_tac >> Cases_on `inst.inst_opcode` >>
  fs[mem_read_ops_def, mem_write_ops_def] >>
  gvs[AllCaseEqs()] >>
  gvs[source_memory_read_ranges_def, source_memory_write_ranges_def,
      memory_range_of_operands_def, fixed_source_write_range_def,
      sized_source_write_range_def, AllCaseEqs()] >>
  TRY (qpat_x_assum `MEM (_,_) _` mp_tac >>
       rpt (BasicProvers.TOP_CASE_TAC >> fs[]) >>
       simp[eval_operand_def, eval_operands_def, dimword_def,
            fcpLib.INDEX_CONV ``dimindex (:256)``] >> NO_TAC) >>
  qpat_x_assum `MEM (_,_) _` mp_tac >>
  qmatch_goalsub_rename_tac `list_CASE args _ _` >>
  namedCases_on `args` ["", "tag rest"] >> simp[] >>
  Cases_on `tag` >> simp[] >>
  rename1 `LENGTH rest <> w2n tc + 2` >>
  Cases_on `LENGTH rest <> w2n tc + 2` >> fs[] >>
  `2 <= LENGTH (REVERSE rest)` by simp[] >>
  namedCases_on `REVERSE rest` ["", "dst tail"] >> fs[] >>
  namedCases_on `tail` ["", "num topics"] >> fs[] >>
  rpt (BasicProvers.TOP_CASE_TAC >> fs[]) >>
  strip_tac >> gvs[] >>
  simp[GSYM IS_SOME_EXISTS, eval_operands_IS_SOME_EVERY,
       eval_operand_def] >>
  `EVERY (\op. IS_SOME (eval_operand op s)) topics` by
    metis_tac[eval_operands_IS_SOME_EVERY, IS_SOME_EXISTS] >>
  `EVERY (\op. IS_SOME (eval_operand op s)) (REVERSE rest)` by
    (qpat_assum `REVERSE rest = _` (fn th => PURE_REWRITE_TAC [th]) >> simp[]) >>
  metis_tac[EVERY_REVERSE]
QED

Theorem inl_reach_range_size[local]:
  ti.inst_opcode = i.inst_opcode /\
  ti.inst_operands = MAP (inl_map_operand ren) i.inst_operands /\
  (if writing then mem_write_ops i else mem_read_ops i) = SOME ops /\
  (if writing then mem_write_ops ti else mem_read_ops ti) = SOME tops ==>
  ?sz. ops.iao_max_size = SOME sz /\
  tops.iao_max_size = SOME (inl_map_operand ren sz) /\
  (!v. sz = Var v ==>
    MEM sz i.inst_operands /\ ~MEM i.inst_opcode [MSTORE; ISTORE] /\
    (FILTER ($= sz) i.inst_operands = [sz] ==>
      !a. mem_read_ops i = SOME a \/ mem_write_ops i = SOME a ==>
          a.iao_ofst <> sz))
Proof
  Cases_on `writing` >> strip_tac >>
  qpat_x_assum `(if _ then mem_write_ops i else mem_read_ops i) = _` mp_tac >>
  Cases_on `i.inst_opcode` >> simp[mem_read_ops_def, mem_write_ops_def] >>
  disch_then (strip_assume_tac o SIMP_RULE (srw_ss()) [AllCaseEqs()]) >>
  gvs[mem_read_ops_def, mem_write_ops_def, MAP_REVERSE, inl_map_operand_def] >>
  TRY (rpt strip_tac >> gvs[AllCaseEqs(), inl_map_operand_def] >> NO_TAC) >>
  `REVERSE (MAP (inl_map_operand ren) i.inst_operands) =
   MAP (inl_map_operand ren) (REVERSE i.inst_operands)` by simp[MAP_REVERSE] >>
  gvs[] >>
  rpt strip_tac
  >- metis_tac[MEM_REVERSE, MEM] >>
  `FILTER ($= (Var v)) (REVERSE i.inst_operands) = [Var v]` by
    simp[FILTER_REVERSE] >>
  gvs[]
QED

Theorem inl_reach_range_eval_back[local]:
  ti.inst_opcode = i.inst_opcode /\ inst_wf i /\ s.vs_labels = t.vs_labels /\
  ti.inst_operands = MAP (inl_map_operand ren) i.inst_operands /\
  (!op. MEM op i.inst_operands /\ IS_SOME (eval_operand (inl_map_operand ren op) t) ==>
        IS_SOME (eval_operand op s)) /\
  (!op. MEM op i.inst_operands /\ ~MEM i.inst_opcode [MSTORE; ISTORE] /\
        (FILTER ($= op) i.inst_operands = [op] ==>
          !a. mem_read_ops i = SOME a \/ mem_write_ops i = SOME a ==> a.iao_ofst <> op) ==>
        eval_operand (inl_map_operand ren op) t = eval_operand op s) /\
  (if writing then mem_write_ops ti else mem_read_ops ti) = SOME tops /\
  MEM (off,len) ((if writing then source_memory_write_ranges
                             else source_memory_read_ranges) ti t) ==>
  ?ops x y. (if writing then mem_write_ops i else mem_read_ops i) = SOME ops /\
    tops.iao_ofst = inl_map_operand ren ops.iao_ofst /\ MEM ops.iao_ofst i.inst_operands /\
    eval_operand ops.iao_ofst s = SOME x /\ eval_operand tops.iao_ofst t = SOME y /\
    off = w2n y /\ MEM (w2n x,len) ((if writing then source_memory_write_ranges
                                                else source_memory_read_ranges) i s)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_reach_range_eval >> strip_tac >>
  `?ops. (if writing then mem_write_ops i else mem_read_ops i) = SOME ops /\
     tops.iao_ofst = inl_map_operand ren ops.iao_ofst /\ MEM ops.iao_ofst i.inst_operands` by
    (Cases_on `writing` >> fs[]
     >- (mp_tac (Q.INST [`f` |-> `inl_map_operand ren`, `inst` |-> `ti`, `inst'` |-> `i`] (SPEC_ALL mssa_write_offset_map)) >>
         simp[optionTheory.OPTREL_def, AllCaseEqs()]) >>
     mp_tac (Q.INST [`f` |-> `inl_map_operand ren`, `inst` |-> `ti`, `inst'` |-> `i`] (SPEC_ALL mssa_read_offset_map)) >>
     simp[optionTheory.OPTREL_def, AllCaseEqs()]) >>
  `?vs. eval_operands i.inst_operands s = SOME vs` by
    (simp[GSYM IS_SOME_EXISTS, eval_operands_IS_SOME_EVERY, EVERY_MEM] >>
     `EVERY (\op. IS_SOME (eval_operand op t)) ti.inst_operands` by
       metis_tac[eval_operands_IS_SOME_EVERY, IS_SOME_EXISTS] >>
     fs[EVERY_MEM] >> metis_tac[MEM_MAP]) >>
  `?sz. ops.iao_max_size = SOME sz /\ eval_operand sz s = SOME n` by
    (drule_all inl_reach_range_size >>
     disch_then (qx_choose_then `z` strip_assume_tac) >>
     `eval_operand (inl_map_operand ren z) t = eval_operand z s` by
       (Cases_on `z`
        >- simp[NoAsms, inl_map_operand_def, eval_operand_def]
        >- (qpat_assum `!op. _ /\ _ /\ (_ ==> _) ==> eval_operand _ _ = _`
              (qspec_then `Var s'` mp_tac) >>
            simp[NoAsms] >> metis_tac[]) >>
        simp[inl_map_operand_def, eval_operand_def]) >>
     metis_tac[optionTheory.SOME_11]) >>
  `?x. eval_operand ops.iao_ofst s = SOME x` by metis_tac[IS_SOME_EXISTS] >>
  drule_all source_memory_access_ranges >>
  Cases_on `writing` >> fs[] >> metis_tac[]
QED

Theorem inl_reach_range_functions[local]:
  !vs C fn i s. raw_reachable vs C fn i s ==>
  ctx_wf C ==> MEM fn (reachable_ctx C).ctx_functions
Proof
  ho_match_mp_tac raw_reachable_strongind >>
  rpt conj_tac >> rpt gen_tac >> strip_tac >> strip_tac
  >- (simp[reachable_ctx_def, MEM_FILTER] >>
      metis_tac[lookup_function_MEM, lookup_function_selected_name,
                fcg_analyze_entry_reachable])
  >- (rename1 `lookup_function nm C.ctx_functions = SOME callee` >>
      `MEM callee C.ctx_functions /\ callee.fn_name = nm` by
        metis_tac[lookup_function_MEM, lookup_function_selected_name] >>
      simp[reachable_ctx_def, MEM_FILTER] >>
      irule reachable_ctx_call_target >>
      simp[ctx_fn_names_def, MEM_MAP] >>
      `MEM i (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
      fs[decode_invoke_def, AllCaseEqs()] >> metis_tac[]) >>
  metis_tac[]
QED

Theorem inl_reach_range_source[local]:
  inliner_shape_ok C /\ o1_run_state_ok vs /\
  frame_reachable vs C stk PG G tn fn i s /\ active_inst fn i s /\ i.inst_opcode <> PHI ==>
  inst_wf i /\ opaque_use_ok fn /\
  !v. MEM (Var v) i.inst_operands ==> IS_SOME (lookup_var v s)
Proof
  strip_tac >>
  `EVERY wf_function C.ctx_functions` by fs[inliner_shape_ok_def, LET_THM] >>
  `raw_reachable vs C fn i s` by metis_tac[frameRawProjectionTheory.frame_reachable_raw] >>
  `ctx_wf C` by
    (`ctx_wf (reachable_ctx C) /\ ALL_DISTINCT (MAP (\f. f.fn_name) C.ctx_functions)` by
       fs[inliner_shape_ok_def, LET_THM, o1_ctx_shape_def] >>
     qpat_x_assum `inliner_shape_ok C` kall_tac >>
     fs[ctx_wf_def, ctx_distinct_fn_names_def, ctx_has_entry_def, ctx_fn_names_def,
        MEM_MAP, reachable_ctx_def, MEM_FILTER] >> metis_tac[]) >>
  `MEM fn (reachable_ctx C).ctx_functions` by metis_tac[inl_reach_range_functions] >>
  `wf_function fn /\ fn_inst_wf fn /\ fn_defs_reach_uses fn /\ opaque_use_ok fn` by
    (fs[inliner_shape_ok_def, LET_THM, o1_ctx_shape_def, EVERY_MEM] >>
     metis_tac[o1_fn_shape_def]) >>
  conj_tac >- (drule active_inst_mem_fn_insts >>
      fs[fn_inst_wf_def, fn_insts_def, EVERY_MEM, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  simp[] >>
  `?r. fn_entry_state fn r /\ frame_reach C fn r i s` by
    (irule scfg_frame_reachable_entry_root >>
     fs[o1_run_state_ok_def, o1_initial_state_ok_def, EVERY_MEM] >>
     metis_tac[lookup_function_MEM]) >>
  metis_tac[scfg_frame_operand_defined]
QED

Theorem inl_reach_range_opcode[local]:
  (if writing then mem_write_ops i else mem_read_ops i) = SOME ops ==>
  ~MEM i.inst_opcode [ASSIGN; JMP; PHI; JNZ; DJMP; INVOKE; RET; RETFMP; DRET; LT; GT; EQ] /\
  ~is_pointer_preserving_op i.inst_opcode /\
  ~MEM i.inst_opcode [ASSIGN; MUL; SHL; SHR; SAR; SSTORE; TSTORE]
Proof
  Cases_on `writing` >> Cases_on `i.inst_opcode` >>
  simp[mem_write_ops_def, mem_read_ops_def, is_pointer_preserving_op_def]
QED

Theorem inl_reach_range_untainted[local]:
  (if writing then mem_write_ops i else mem_read_ops i) = SOME ops /\
  taint_ok fn tn i s ==>
  op_taint tn ops.iao_ofst = {} /\
  !op. MEM op i.inst_operands /\ ~MEM i.inst_opcode [MSTORE; ISTORE] ==>
    op_taint tn op = {}
Proof
  Cases_on `writing` >> strip_tac >>
  qpat_x_assum `(if _ then mem_write_ops i else mem_read_ops i) = _` mp_tac >>
  Cases_on `i.inst_opcode` >> simp[mem_read_ops_def, mem_write_ops_def] >>
  disch_then (strip_assume_tac o SIMP_RULE (srw_ss()) [AllCaseEqs()]) >>
  gvs[] >> rpt strip_tac >>
  TRY (rename1 `REVERSE i.inst_operands = dst::_` >>
       `MEM dst i.inst_operands` by metis_tac[MEM_REVERSE, MEM]) >>
  spose_not_then assume_tac >>
  qpat_assum `taint_ok _ _ _ _` (mp_tac o CONJUNCT1 o REWRITE_RULE [taint_ok_def]) >>
  fs[] >> metis_tac[]
QED

Theorem inl_reach_range_source_bounds[local]:
  (if writing then mem_write_ops i else mem_read_ops i) = SOME ops /\
  MEM (off,len) ((if writing then source_memory_write_ranges
                             else source_memory_read_ranges) i s) /\
  len <> 0 /\ access_ok lo G f i s /\ ~in_revert_forward f s ==>
  (op_prov G ops.iao_ofst = NONE ==> off + len <= lo) /\
  (!b z. op_prov G ops.iao_ofst = SOME (b,z) ==> b <= off /\ off+len <= b+z)
Proof
  strip_tac >>
  `lo < off+len \/ op_prov G ops.iao_ofst <> NONE ==>
   ?v b z. ops.iao_ofst = Var v /\ FLOOKUP G v = SOME (b,z) /\
       b <= off /\ off + len <= b+z` by
    (Cases_on `writing` >> fs[access_ok_def] >> metis_tac[SOME_11]) >>
  Cases_on `ops.iao_ofst` >> fs[op_prov_def] >>
  rename1 `FLOOKUP G v = NONE ==> _` >>
  Cases_on `FLOOKUP G v` >> gvs[NOT_LESS] >> metis_tac[]
QED

Theorem inl_reach_range_guard[local]:
  inliner_guarded_access lo C vs /\ guarded_frame_reachable vs C stk PG G tn fn i s /\
  (~in_revert_forward fn s \/ ~rfp_cut_safe_at fn s) ==>
  ?f. access_ok lo G f i s /\ ~in_revert_forward f s
Proof
  strip_tac >> fs[inliner_guarded_access_def] >>
  `access_ok lo G fn i s /\
    (~rfp_cut_safe_at fn s ==> access_ok lo G (fn with fn_blocks := []) i s)` by metis_tac[]
  >- metis_tac[] >>
  qexists_tac `fn with fn_blocks := []` >>
  simp[in_revert_forward_def, lookup_block_def, FIND_thm]
QED

Theorem inl_reach_range_frame_eval[local]:
  inl_vars_agree sites dyn f t /\ f.if_state.vs_labels = t.vs_labels /\
  f.if_tvar = tn.t_var /\ (!v. op = Var v ==> ~retpc_var f.if_fn v) /\
  eval_operand op f.if_state = SOME x /\
  eval_operand (inl_map_operand f.if_var op) t = SOME y ==>
  inl_value_agree sites dyn (op_prov f.if_occ op) (op_prov f.if_prov op)
    (op_taint tn op) x y
Proof
  strip_tac >>
  `inl_map_operand f.if_var op = (case op of Var v => Var (f.if_var v) | _ => op)` by
    (Cases_on `op` >> simp[inl_map_operand_def]) >>
  drule_all inl_eval_operand >>
  disch_then (qspec_then `tn` strip_assume_tac) >>
  `(tn with t_var := f.if_tvar) = tn` by simp[taint_component_equality] >>
  gvs[]
QED

Theorem inl_reach_range_backward[local]:
  occ_frame_reachable vs C stk PG G tn fn i s n a U B HP H /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (a::MAP (\u. u.of_owner) U) H G /\
  f.if_state = s /\ f.if_fn = fn /\ f.if_tvar = tn.t_var /\ f.if_occ = H /\ f.if_prov = G /\
  inl_vars_agree sites dyn f t /\ s.vs_labels = t.vs_labels /\
  (!op. MEM op i.inst_operands /\ op_prov G op = NONE /\ op_taint tn op = {} /\
        (!v. op = Var v ==> ~retpc_var fn v) ==>
        eval_operand (inl_map_operand f.if_var op) t = eval_operand op s) /\
  inst_wf i /\ active_inst fn i s /\ opaque_use_ok fn /\ taint_ok fn tn i s /\
  (!v. MEM (Var v) i.inst_operands ==> IS_SOME (lookup_var v s)) /\
  ti.inst_opcode = i.inst_opcode /\ ti.inst_operands = MAP (inl_map_operand f.if_var) i.inst_operands /\
  (if writing then mem_write_ops ti else mem_read_ops ti) = SOME tops /\
  MEM (off,len) ((if writing then source_memory_write_ranges else source_memory_read_ranges) ti t) ==>
  ?ops x y. (if writing then mem_write_ops i else mem_read_ops i) = SOME ops /\
    tops.iao_ofst = inl_map_operand f.if_var ops.iao_ofst /\ MEM ops.iao_ofst i.inst_operands /\
    eval_operand ops.iao_ofst s = SOME x /\ eval_operand tops.iao_ofst t = SOME y /\ off = w2n y /\
    MEM (w2n x,len) ((if writing then source_memory_write_ranges else source_memory_read_ranges) i s) /\
    inl_value_agree sites dyn (op_prov H ops.iao_ofst) (op_prov G ops.iao_ofst) {} x y
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `~MEM i.inst_opcode [ASSIGN; JMP; PHI; JNZ; DJMP; INVOKE; RET; RETFMP; DRET; LT; GT; EQ] /\
   ~is_pointer_preserving_op i.inst_opcode` by metis_tac[inl_reach_range_opcode] >>
  `~MEM i.inst_opcode [ASSIGN; MUL; SHL; SHR; SAR; SSTORE; TSTORE]` by
    metis_tac[inl_reach_range_opcode] >>
  `!v. ~retpc_use_ok i v` by fs[retpc_use_ok_def] >>
  `!v. MEM (Var v) i.inst_operands ==> ~retpc_var fn v` by
    metis_tac[ld_active_operand_non_retpc] >>
  `!op. MEM op i.inst_operands /\ IS_SOME (eval_operand (inl_map_operand f.if_var op) t) ==>
        IS_SOME (eval_operand op s)` by
    (Cases >> simp[inl_map_operand_def, eval_operand_def]) >>
  `!op. MEM op i.inst_operands /\ ~MEM i.inst_opcode [MSTORE; ISTORE] /\
        (FILTER ($= op) i.inst_operands = [op] ==>
          !a. mem_read_ops i = SOME a \/ mem_write_ops i = SOME a ==> a.iao_ofst <> op) ==>
        eval_operand (inl_map_operand f.if_var op) t = eval_operand op s` by
    (rpt strip_tac >>
     `~MEM i.inst_opcode [INVOKE;LT;GT;EQ]` by fs[] >>
     `op_prov G op = NONE /\ op_prov H op = NONE` by
       (drule_all inl_scalar_operand_provenance >> simp[]) >>
     `op_taint tn op = {}` by
       (`~MEM i.inst_opcode [ASSIGN; MUL; SHL; SHR; SAR; MSTORE; SSTORE; TSTORE; ISTORE]` by fs[] >>
        drule_all ld_numeric_operand_untainted >> simp[]) >>
     metis_tac[]) >>
  drule_all inl_reach_range_eval_back >> strip_tac >>
  qexistsl_tac [`ops`, `x`, `y`] >> simp[] >>
  `op_taint tn ops.iao_ofst = {}` by metis_tac[inl_reach_range_untainted] >>
  `!v. ops.iao_ofst = Var v ==> ~retpc_var f.if_fn v` by metis_tac[] >>
  `eval_operand (inl_map_operand f.if_var ops.iao_ofst) t = SOME y` by metis_tac[] >>
  `eval_operand ops.iao_ofst f.if_state = SOME x` by simp[] >>
  `f.if_state.vs_labels = t.vs_labels` by simp[] >>
  drule_all inl_reach_range_frame_eval >> simp[]
QED

(* The matched-instruction observation and forwarding implication are supplied
   at the join; this proof does not depend on either endpoint theory. *)
Theorem inl_reach_aligned_ranges:
  inl_reach_aligned vs C C' lo D site s t w /\
  o1_run_state_ok vs /\ inliner_guarded_site_inv D C vs ist /\
  inliner_guarded_access lo C vs /\
  (~MEM t.rc_inst.inst_opcode [ASSIGN; JMP; PHI] ==>
    s.rc_inst.inst_opcode = t.rc_inst.inst_opcode) /\
  (~MEM t.rc_inst.inst_opcode [ASSIGN; JMP; PHI; JNZ; DJMP] ==>
    t.rc_inst.inst_operands =
      MAP (\op. case op of Var v => Var (w.rw_frame.if_var v) | _ => op) s.rc_inst.inst_operands /\
    !op. MEM op s.rc_inst.inst_operands ==>
      inl_reach_prov w.rw_sites w.rw_dyn
        (op_prov w.rw_frame.if_occ op) (op_prov s.rc_prov op)
        (op_prov t.rc_prov (case op of Var v => Var (w.rw_frame.if_var v) | _ => op)) /\
      (op_prov s.rc_prov op = NONE /\ op_taint s.rc_taint op = {} /\
       (!v. op = Var v ==> ~retpc_var s.rc_fn v) ==>
       eval_operand (case op of Var v => Var (w.rw_frame.if_var v) | _ => op) t.rc_state =
       eval_operand op s.rc_state)) /\
  (in_revert_forward s.rc_fn s.rc_state /\ rfp_cut_safe_at s.rc_fn s.rc_state ==>
   in_revert_forward t.rc_fn t.rc_state /\ rfp_cut_safe_at t.rc_fn t.rc_state) ==>
  !writing tops off len.
    (~in_revert_forward t.rc_fn t.rc_state \/ ~rfp_cut_safe_at t.rc_fn t.rc_state) /\
    (if writing then mem_write_ops t.rc_inst else mem_read_ops t.rc_inst) = SOME tops /\
    MEM (off,len) ((if writing then source_memory_write_ranges else source_memory_read_ranges)
                    t.rc_inst t.rc_state) /\ len <> 0 ==>
    ?ops base_off.
      (if writing then mem_write_ops s.rc_inst else mem_read_ops s.rc_inst) = SOME ops /\
      tops.iao_ofst = (case ops.iao_ofst of Var v => Var (w.rw_frame.if_var v) | op => op) /\
      MEM (base_off,len) ((if writing then source_memory_write_ranges else source_memory_read_ranges)
                           s.rc_inst s.rc_state) /\
      (~in_revert_forward s.rc_fn s.rc_state \/ ~rfp_cut_safe_at s.rc_fn s.rc_state) /\
      (!j. j < len /\ off+j IN t.rc_taint.t_mem ==> base_off+j IN s.rc_taint.t_mem) /\
      (case op_prov s.rc_prov ops.iao_ofst of
         NONE => op_prov t.rc_prov tops.iao_ofst = NONE /\ off = base_off
       | SOME (b,z) => ?c. op_prov t.rc_prov tops.iao_ofst = SOME (c,z) /\ off+b = base_off+c)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >> rpt gen_tac >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `~in_revert_forward s.rc_fn s.rc_state \/ ~rfp_cut_safe_at s.rc_fn s.rc_state` by metis_tac[] >>
  drule inl_reach_range_opcode >> strip_tac >>
  `t.rc_inst.inst_opcode = s.rc_inst.inst_opcode /\ s.rc_inst.inst_opcode <> PHI` by fs[] >>
  `(\op. case op of Var v => Var (w.rw_frame.if_var v) | _ => op) =
    inl_map_operand w.rw_frame.if_var` by
    (simp[FUN_EQ_THM] >> Cases >> simp[inl_map_operand_def]) >>
  gvs[inl_reach_aligned_def, inl_reach_guarded_def, inl_reach_active_def, inl_site_boundary_def] >>
  `inl_vars_agree w.rw_sites w.rw_dyn w.rw_frame t.rc_state /\
   s.rc_state.vs_labels = t.rc_state.vs_labels` by
    (qpat_x_assum `inl_R _ _ _ _ _ _ _ _` mp_tac >>
     simp[inl_R_def, LET_THM] >> metis_tac[]) >>
  `inliner_shape_ok C /\ (?P. EVERY (fn_ptr_ok P) C.ctx_functions)` by
    (fs[inliner_guarded_site_inv_def, EVERY_MEM] >> metis_tac[]) >>
  `frame_reachable vs C s.rc_stack s.rc_params s.rc_prov s.rc_taint s.rc_fn s.rc_inst s.rc_state` by
    metis_tac[occ_frame_reachable_projection] >>
  drule_all inl_reach_range_source >> strip_tac >>
  `taint_ok s.rc_fn s.rc_taint s.rc_inst s.rc_state` by metis_tac[inliner_guarded_access_def] >>
  `occurrence_env_ok (dyn_floor C vs) w.rw_births
    (w.rw_owner::MAP (\u. u.of_owner) w.rw_occ_stack) w.rw_occ s.rc_prov` by
    fs[occurrence_annotation_ok_def] >>
  `!op. MEM op s.rc_inst.inst_operands /\ op_prov s.rc_prov op = NONE /\
    op_taint s.rc_taint op = {} /\ (!v. op = Var v ==> ~retpc_var s.rc_fn v) ==>
    eval_operand (inl_map_operand w.rw_frame.if_var op) t.rc_state = eval_operand op s.rc_state` by
    metis_tac[] >>
  `?ops x y. (if writing then mem_write_ops s.rc_inst else mem_read_ops s.rc_inst) = SOME ops /\
    tops.iao_ofst = inl_map_operand w.rw_frame.if_var ops.iao_ofst /\
    MEM ops.iao_ofst s.rc_inst.inst_operands /\
    eval_operand ops.iao_ofst s.rc_state = SOME x /\
    eval_operand tops.iao_ofst t.rc_state = SOME y /\ off = w2n y /\
    MEM (w2n x,len) ((if writing then source_memory_write_ranges else source_memory_read_ranges)
                      s.rc_inst s.rc_state) /\
    inl_value_agree w.rw_sites w.rw_dyn
      (op_prov w.rw_occ ops.iao_ofst) (op_prov s.rc_prov ops.iao_ofst) {} x y` by
    (irule inl_reach_range_backward >> simp[] >> conj_tac
     >- (qexists_tac `t.rc_inst` >> simp[]) >>
     goal_assum (drule_at Any) >> simp[] >> metis_tac[]) >>
  `op_prov t.rc_prov tops.iao_ofst =
   op_prov t.rc_prov (inl_map_operand w.rw_frame.if_var ops.iao_ofst)` by simp[] >>
  `inl_reach_prov w.rw_sites w.rw_dyn (op_prov w.rw_occ ops.iao_ofst)
    (op_prov s.rc_prov ops.iao_ofst) (op_prov t.rc_prov tops.iao_ofst)` by metis_tac[] >>
  `occurrence_param_ok (dyn_floor C vs) w.rw_births
    (w.rw_owner::MAP (\u. u.of_owner) w.rw_occ_stack)
    (op_prov w.rw_occ ops.iao_ofst) (op_prov s.rc_prov ops.iao_ofst)` by
    metis_tac[occurrence_op_erasure] >>
  `!b z c. FLOOKUP w.rw_dyn (b,z) = SOME c ==>
    b+z < dimword (:256) /\ c+z < dimword (:256)` by
    (fs[inl_dynamic_geometry_def] >> metis_tac[w2n_lt, LESS_EQ_LESS_TRANS]) >>
  `?f. access_ok lo s.rc_prov f s.rc_inst s.rc_state /\ ~in_revert_forward f s.rc_state` by
    metis_tac[inl_reach_range_guard] >>
  drule_all inl_reach_range_source_bounds >> strip_tac >>
  `0 < len` by decide_tac >>
  `inl_map_operand w.rw_frame.if_var ops.iao_ofst =
    (case ops.iao_ofst of Var v => Var (w.rw_frame.if_var v) | op => op)` by
    (Cases_on `ops.iao_ofst` >> simp[inl_map_operand_def]) >>
  qexistsl_tac [`ops`, `w2n x`] >> simp[] >>
  drule_all inl_reach_range_offsets >> simp[]
QED
