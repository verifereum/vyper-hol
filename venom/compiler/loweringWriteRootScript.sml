Theory loweringWriteRoot
Ancestors
  icfOutputsSingle
  compileEnv context exprLoweringProps fragExec loweringShapeDefs
  venomInst venomExecSemantics memLocDefs pointerConfinedDefs ptrDiscipline
  list pred_set finite_map words functionInlinerPtrCheck compilerInstructionSuffix pointerClosure
  lowerDloadPtrClosure allocaRemapSSA o1LowerDloadClosure stmtLoweringMono loweringShapeRules
  loweringOutputFreshness compileUnit compileVyper loweringPackageInsts sorting venomWf vyperCompiler
  compileUnitPackageShape loweringUnitInstructionCut groupedInternalLabels ptrOkCheck
  memoryStoreCode bytesCopyCode ctorCallFreeExpr exprCallbackContracts supportedStmtTraverseFalse

val one_origin = ``\P func v.
  inline_ptr_single_root P func (Var v)``;

val unique_nonassign_definitions = ``\func.
  !i v. MEM i (fn_insts func) /\ i.inst_opcode <> ASSIGN /\ MEM v i.inst_outputs ==>
    FILTER (\j. MEM v j.inst_outputs) (fn_insts func) = [i]``;

Triviality packaged_blocks_partition:
  !descs blocks entry funcs.
    package_internal_blocks descs blocks = SOME (entry,funcs) ==>
    blocks = entry ++ FLAT (MAP (\fnc. fnc.fn_blocks) funcs)
Proof
  Induct >- simp[package_internal_blocks_def] >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >>
  simp[package_internal_blocks_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  drule split_blocks_at_partition >> strip_tac >>
  first_x_assum drule >> simp[mk_internal_function_metadata, APPEND_ASSOC]
QED

Triviality ordered_package_blocks_perm:
  !funcs.
    PERM (FLAT (MAP (\fnc. order_abi_encode_blocks fnc.fn_blocks) funcs))
         (FLAT (MAP (\fnc. fnc.fn_blocks) funcs))
Proof
  Induct >> simp[] >> gen_tac >>
  irule PERM_CONG >> simp[order_abi_encode_blocks_perm]
QED

Triviality extracted_state_instructions_distinct:
  extract_context_with_internals entry internal_fns st = SOME (ctx,data) /\
  ctx_inst_ids_distinct ctx ==>
  ALL_DISTINCT (state_insts st)
Proof
  simp[extract_context_with_internals_def, GSYM all_blocks_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  drule packaged_blocks_partition >> disch_tac >>
  rename1 `all_blocks st = entry_blocks ++ FLAT (MAP _ funcs)` >>
  `PERM
     (order_abi_encode_blocks entry_blocks ++
      FLAT (MAP (\fnc. order_abi_encode_blocks fnc.fn_blocks) funcs))
     (all_blocks st)` by
    (PURE_ONCE_ASM_REWRITE_TAC [] >> irule PERM_CONG >>
     simp[order_abi_encode_blocks_perm, ordered_package_blocks_perm]) >>
  `PERM
     (FLAT (MAP (\bb. MAP (\i. i.inst_id) bb.bb_instructions)
       (order_abi_encode_blocks entry_blocks ++
        FLAT (MAP (\fnc. order_abi_encode_blocks fnc.fn_blocks) funcs))))
     (MAP (\i. i.inst_id) (state_insts st))` by
    (PURE_REWRITE_TAC [state_insts_def, MAP_FLAT, MAP_MAP_o, combinTheory.o_DEF] >> BETA_TAC >>
     irule PERM_FLAT >> irule PERM_MAP >> first_assum ACCEPT_TAC) >>
  irule (Q.ISPEC `\i. i.inst_id` ALL_DISTINCT_MAP) >>
  qpat_assum `PERM _ (MAP _ (state_insts st))` (SUBST1_TAC o SYM o MATCH_MP ALL_DISTINCT_PERM) >>
  fs[ctx_inst_ids_distinct_def, mk_venom_context_def, mk_raw_function_def,
     MAP_FLAT, rich_listTheory.FLAT_FLAT, MAP_MAP_o, combinTheory.o_DEF, FLAT_APPEND]
QED

Triviality added_insts_before_not_after:
  ci_mono first st /\ ci_mono st last /\ ALL_DISTINCT (state_insts last) /\
  MEM i (added_insts first st) ==>
  ~MEM i (added_insts st last)
Proof
  fs[ci_mono_def] >> strip_tac >>
  `state_insts last = state_insts first ++ added_insts first st ++ added_insts st last` by
    metis_tac[state_insts_cs_extends, APPEND_ASSOC] >>
  gvs[ALL_DISTINCT_APPEND] >> metis_tac[]
QED

val address_copy_or_offset = ``\P func fixed bases inst.
  (?base. bases base /\ inst.inst_opcode = ASSIGN /\
          inst.inst_operands = [Var base]) \/
  (?base offset. bases base /\
     ((inst.inst_opcode = ADD \/ inst.inst_opcode = SUB) /\
        inst.inst_operands = [Var base; offset] \/
      inst.inst_opcode = ADD /\ inst.inst_operands = [offset; Var base]) /\
     ((?w. offset = Lit w) \/
      (?x. offset = Var x /\ x NOTIN fn_pv P func /\ x NOTIN fixed)))``;

val write_root_invariant = ``\P first last func ce issued reserved st.
  ci_mono first st /\ ci_mono st last /\ fn_has_code first last func /\
  (?fixed.
    fixed SUBSET issued /\
    (!inst. MEM inst (added_insts first st) ==> MEM inst (fn_insts func)) /\
    (!v. v IN issued ==>
      ((v IN fn_pv P func /\ v NOTIN fixed) \/
       (v IN fixed /\ v NOTIN fn_pv P func /\
        !root. root IN ptr_roots P func ==>
               v NOTIN pointer_derived_vars func {root})) /\
      (?inst. MEM inst (added_insts first st) /\ inst_output inst = SOME v) /\
      (!inst. MEM inst (fn_insts func) /\ MEM v inst.inst_outputs ==>
        inst_output inst = SOME v /\
        (MEM inst (added_insts first st) \/ reserved v inst) /\
        (if v IN fixed then
           (?sz alloc_start alloc_end aid buf.
              compile_fixed_region_with_id sz alloc_start = ((aid,buf),alloc_end) /\
              buf.buf_operand = Var v /\ MEM inst (added_insts alloc_start alloc_end) /\
              ci_mono first alloc_start /\ ci_mono alloc_end st) \/
           ^address_copy_or_offset P func fixed (\base. base IN fixed) inst
         else
           (v IN ptr_roots P func /\
            (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/
             ?idx. inst.inst_opcode = PARAM /\ inst.inst_operands = [Lit idx] /\
                   w2n idx IN P func.fn_name) /\
            FILTER (\i. MEM v i.inst_outputs) (fn_insts func) = [inst]) \/
           ^address_copy_or_offset P func fixed
             (\base. base IN issued /\ base NOTIN fixed) inst))) /\
    (!v inst. reserved v inst ==>
      inst.inst_opcode = ASSIGN /\ inst_output inst = SOME v) /\
    (!v inst. v IN issued /\ MEM inst (added_insts st last) /\
              MEM v inst.inst_outputs ==> reserved v inst) /\
    (!name opnd sz. FLOOKUP ce.ce_vars name = SOME (PtrVar opnd sz) ==>
      case opnd of
        Var v => (v IN issued /\ v NOTIN fixed /\ ^one_origin P func v) \/
          (!root. root IN ptr_roots P func ==> v NOTIN pointer_derived_vars func {root})
      | _ => T) /\
    (!loc. ce.ce_return_buf = SOME loc ==>
      ?v sz. loc = PtrVar (Var v) sz /\
        ((v IN issued /\ v NOTIN fixed /\ ^one_origin P func v) \/
         (!root. root IN ptr_roots P func ==> v NOTIN pointer_derived_vars func {root}))) /\
    (!opnd. ce.ce_imm_alloca = SOME opnd ==> ?v. opnd = Var v /\ v IN fixed) /\
    (!inst ops v. MEM inst (added_insts first st) /\
         mem_write_ops inst = SOME ops /\ ops.iao_ofst = Var v ==>
       (v IN fn_pv P func ==> v IN issued) /\ ^one_origin P func v))``;

Triviality issued_alloca_root:
  ^write_root_invariant P first last func ce issued reserved st /\
  r IN alloca_roots func /\ v IN issued /\
  v IN pointer_derived_vars func {r} ==>
  r IN issued
Proof
  simp[] >> strip_tac >>
  `r IN ptr_roots P func` by simp[ptr_roots_def] >>
  `r IN fn_pv P func` by metis_tac[ptr_roots_subset_fn_pv, SUBSET_DEF] >>
  `!w. w IN pointer_derived_vars func {r} ==>
       w IN fn_pv P func /\ (w IN issued ==> r IN issued)` by
    (mp_tac (BETA_RULE (Q.INST [`fn` |-> `func`, `roots` |-> `{r}`,
       `X` |-> `\w. w IN fn_pv P func /\ (w IN issued ==> r IN issued)`]
       pointer_derived_vars_induction)) >>
     impl_tac
     >- (asm_simp_tac (srw_ss()) [] >>
         map_every qx_gen_tac [`i`, `u`, `w`] >> strip_tac >>
         `w IN fn_pv P func` by metis_tac[fn_pv_forward] >>
         asm_rewrite_tac[] >> strip_tac >>
         qpat_x_assum `!x. x IN issued ==> _` (qspec_then `w` mp_tac) >>
         asm_rewrite_tac[] >> strip_tac >>
         qpat_x_assum `!j. MEM j (fn_insts func) /\ MEM w j.inst_outputs ==> _`
           (qspec_then `i` mp_tac) >>
         asm_rewrite_tac[] >> gvs[] >> strip_tac >>
         gvs[is_pointer_preserving_op_def] >> metis_tac[]) >>
     disch_then ACCEPT_TAC) >>
  first_x_assum (qspec_then `v` mp_tac) >> asm_simp_tac (srw_ss()) []
QED

Triviality write_root_invariant_start:
  ci_mono first last /\ fn_has_code first last func /\
  (!name opnd sz. FLOOKUP ce.ce_vars name <> SOME (PtrVar opnd sz)) /\
  ce.ce_return_buf = NONE /\ ce.ce_imm_alloca = NONE ==>
  ^write_root_invariant P first last func ce {} (\v inst. F) first
Proof
  simp[ci_mono_refl, added_insts_def] >> metis_tac[]
QED

Triviality write_root_invariant_write:
  ^write_root_invariant P first last func ce issued reserved st /\
  MEM inst (added_insts first st) /\ mem_write_ops inst = SOME ops ==>
  inline_ptr_single_root P func ops.iao_ofst
Proof
  simp[] >> rpt strip_tac >> Cases_on `ops.iao_ofst` >>
  simp[inline_ptr_single_root_def] >>
  rename1 `ops.iao_ofst = Var v` >>
  qpat_x_assum `!i a v. MEM i (added_insts first st) /\
                  mem_write_ops i = SOME a /\ _ ==> _`
    (qspecl_then [`inst`, `ops`, `v`] mp_tac) >>
  simp[inline_ptr_single_root_def]
QED

Triviality scalar_one_origin:
  v NOTIN fn_pv P func ==> ^one_origin P func v
Proof
  simp[inline_ptr_single_root_def] >> rpt strip_tac >>
  `pointer_derived_vars func {r1} SUBSET fn_pv P func` by
    (simp[fn_pv_def] >> irule pointer_derived_vars_mono >> simp[FINITE_ptr_roots]) >>
  metis_tac[SUBSET_DEF]
QED

Triviality scalar_nonroot_output:
  (!i. MEM i (fn_insts func) /\ MEM v i.inst_outputs ==> i = inst) /\
  v NOTIN ptr_roots P func /\
  (is_pointer_preserving_op inst.inst_opcode ==>
   !u. MEM (Var u) inst.inst_operands ==> u NOTIN fn_pv P func) ==>
  v NOTIN fn_pv P func
Proof
  strip_tac >>
  spose_not_then assume_tac >>
  `MEM v (pointer_use_vars func (SET_TO_LIST (ptr_roots P func)))` by
    fs[fn_pv_def, pointer_derived_vars_def] >>
  drule_then strip_assume_tac pointer_use_vars_mem_char
  >- fs[MEM_SET_TO_LIST, FINITE_ptr_roots] >>
  rename1 `MEM edge blk.bb_instructions` >>
  `MEM edge (fn_insts func)` by metis_tac[mem_fn_insts_intro] >>
  `edge = inst` by metis_tac[] >>
  `u IN fn_pv P func` by simp[fn_pv_def, pointer_derived_vars_def] >>
  metis_tac[]
QED

Triviality scalar_output:
  (!i. MEM i (fn_insts func) /\ MEM v i.inst_outputs ==> i = inst) /\
  inst.inst_opcode <> ALLOCA /\ inst.inst_opcode <> DALLOCA /\
  inst.inst_opcode <> PARAM /\
  (is_pointer_preserving_op inst.inst_opcode ==>
   !u. MEM (Var u) inst.inst_operands ==> u NOTIN fn_pv P func) ==>
  v NOTIN fn_pv P func
Proof
  strip_tac >> match_mp_tac (Q.INST [`inst` |-> `inst`] scalar_nonroot_output) >>
  conj_tac >- first_assum ACCEPT_TAC >> conj_tac >| [ALL_TAC, first_assum ACCEPT_TAC] >>
  spose_not_then (strip_assume_tac o SIMP_RULE (srw_ss())
    [ptr_roots_def, alloca_roots_def]) >>
  `MEM v inst'.inst_outputs` by fs[inst_output_def, AllCaseEqs()] >>
  `inst' = inst` by metis_tac[] >>
  gvs[]
QED

Triviality preserving_output_origin_predecessor:
  (!i. MEM i (fn_insts func) /\ MEM dst_var i.inst_outputs ==> i = inst) /\
  dst_var NOTIN ptr_roots P func /\
  (!u. MEM (Var u) inst.inst_operands /\ u IN fn_pv P func ==> u = base_var) /\
  root IN ptr_roots P func /\ dst_var IN pointer_derived_vars func {root} ==>
  base_var IN pointer_derived_vars func {root}
Proof
  strip_tac >>
  qpat_x_assum `dst_var IN pointer_derived_vars func {root}` mp_tac >>
  simp[pointer_derived_vars_def, SET_TO_LIST_SING] >>
  disch_then (mp_tac o MATCH_MP (SPEC_ALL pointer_use_vars_mem_char)) >>
  simp[] >> strip_tac
  >- gvs[] >>
  rename1 `MEM edge blk.bb_instructions` >>
  `MEM edge (fn_insts func)` by metis_tac[mem_fn_insts_intro] >>
  `edge = inst` by metis_tac[] >>
  `u IN pointer_derived_vars func {root}` by
    simp[pointer_derived_vars_def, SET_TO_LIST_SING] >>
  `pointer_derived_vars func {root} SUBSET fn_pv P func` by
    (simp[fn_pv_def] >> irule pointer_derived_vars_mono >> simp[FINITE_ptr_roots]) >>
  `u IN fn_pv P func` by metis_tac[SUBSET_DEF] >>
  metis_tac[]
QED

Triviality one_origin_preserving_output:
  MEM inst (fn_insts func) /\ is_pointer_preserving_op inst.inst_opcode /\
  MEM (Var base_var) inst.inst_operands /\ MEM dst_var inst.inst_outputs /\
  (!i. MEM i (fn_insts func) /\ MEM dst_var i.inst_outputs ==> i = inst) /\
  dst_var NOTIN ptr_roots P func /\
  (!u. MEM (Var u) inst.inst_operands /\ u IN fn_pv P func ==> u = base_var) /\
  ^one_origin P func base_var ==>
  ^one_origin P func dst_var
Proof
  simp[inline_ptr_single_root_def] >> metis_tac[preserving_output_origin_predecessor]
QED

Triviality nonpreserving_output_origin:
  (!i. MEM i (fn_insts func) /\ MEM v i.inst_outputs ==> i = inst) /\
  ~is_pointer_preserving_op inst.inst_opcode /\
  v IN pointer_derived_vars func {root} ==> root = v
Proof
  strip_tac >> qpat_x_assum `v IN pointer_derived_vars func {root}` mp_tac >>
  simp[pointer_derived_vars_def, SET_TO_LIST_SING] >>
  disch_then (mp_tac o MATCH_MP (SPEC_ALL pointer_use_vars_mem_char)) >>
  simp[] >> strip_tac >> gvs[] >>
  rename1 `MEM edge blk.bb_instructions` >>
  `MEM edge (fn_insts func)` by metis_tac[mem_fn_insts_intro] >>
  `edge = inst` by metis_tac[] >>
  gvs[]
QED

Triviality one_origin_root_output:
  v IN ptr_roots P func /\
  (!i. MEM i (fn_insts func) /\ MEM v i.inst_outputs ==> i = inst) /\
  ~is_pointer_preserving_op inst.inst_opcode ==>
  ^one_origin P func v
Proof
  simp[inline_ptr_single_root_def] >> metis_tac[nonpreserving_output_origin]
QED

Theorem emitted_buffer_one_origin:
  compile_alloc_buffer sz before_emit = (buf,after_emit) /\
  fn_has_code before_emit after_emit func /\
  (!v. buf.buf_operand = Var v ==>
    FILTER (\i. MEM v i.inst_outputs) (fn_insts func) =
      [mk_inst before_emit.cs_next_id ALLOCA [Lit (n2w sz)] [v]]) ==>
  ?v. buf.buf_operand = Var v /\ ^one_origin P func v
Proof
  BETA_TAC >> strip_tac >>
  drule added_insts_allocate >> strip_tac >> gvs[] >>
  qabbrev_tac `alloc = mk_inst before_emit.cs_next_id ALLOCA [Lit (n2w sz)] [q]` >>
  `MEM alloc (fn_insts func)` by
    (irule added_insts_function_member >>
     qexistsl_tac [`before_emit`, `after_emit`] >> fs[Abbr `alloc`, ci_mono_def]) >>
  `q IN ptr_roots P func` by
    (simp[ptr_roots_def, alloca_roots_def] >> disj1_tac >> disj1_tac >>
     qexists_tac `alloc` >> simp[Abbr `alloc`, mk_inst_def, inst_output_def]) >>
  match_mp_tac (BETA_RULE (Q.INST [`inst` |-> `alloc`] one_origin_root_output)) >>
  simp[Abbr `alloc`, mk_inst_def, is_pointer_preserving_op_def] >>
  rpt strip_tac >>
  `MEM i (FILTER (\j. MEM q j.inst_outputs) (fn_insts func))` by simp[MEM_FILTER] >>
  gvs[mk_inst_def]
QED

Triviality write_root_invariant_append:
  ^write_root_invariant P first last func ce issued reserved before_emit /\
  ci_mono before_emit after_emit /\ ci_mono after_emit last /\
  (!inst ops v. MEM inst (added_insts before_emit after_emit) /\
     mem_write_ops inst = SOME ops /\ ops.iao_ofst = Var v ==>
     (v IN fn_pv P func ==> v IN issued) /\ ^one_origin P func v) ==>
  ^write_root_invariant P first last func ce issued reserved after_emit
Proof
  BETA_TAC >> strip_tac >> rule_assum_tac BETA_RULE >>
  `ci_mono first after_emit` by metis_tac[ci_mono_trans] >>
  `cs_extends first after_emit /\ cs_extends after_emit last` by fs[ci_mono_def] >>
  `cs_extends first last` by
    (irule cs_extends_trans >> qexists_tac `after_emit` >> simp[]) >>
  `added_insts first last = added_insts first after_emit ++
                            added_insts after_emit last` by
    simp[added_insts_append] >>
  `added_insts first after_emit =
    added_insts first before_emit ++ added_insts before_emit after_emit /\
   added_insts before_emit last =
    added_insts before_emit after_emit ++ added_insts after_emit last` by
    fs[ci_mono_def, added_insts_append] >>
  simp[] >> qexists_tac `fixed` >> simp[] >>
  rpt conj_tac
  >- (rpt strip_tac >>
      match_mp_tac (Q.INST [`sa` |-> `first`, `sb` |-> `last`]
        added_insts_function_member) >> simp[])
  >- (gen_tac >> strip_tac >>
      Cases_on `v IN fixed` >>
      qpat_x_assum `!a. a IN issued ==> _` (qspec_then `v` mp_tac) >>
      simp[] >> strip_tac >> simp[] >>
      TRY (conj_tac >- (rename1 `inst_output output_inst = SOME v` >>
                       qexists_tac `output_inst` >> simp[])) >>
      gen_tac >> rename1 `MEM current (fn_insts func) /\ MEM v current.inst_outputs ==> _` >>
      strip_tac >>
      qpat_x_assum `!i. MEM i (fn_insts func) /\ MEM v i.inst_outputs ==> _`
        (qspec_then `current` mp_tac) >>
      simp[] >> metis_tac[ci_mono_trans])
  >- (rpt strip_tac >> metis_tac[MEM_APPEND]) >>
  fs[EVERY_MEM] >> rpt gen_tac >> rename1 `mem_write_ops current = SOME write_ops` >>
  disch_then (CONJUNCTS_THEN2 (DISJ_CASES_THEN ASSUME_TAC) STRIP_ASSUME_TAC)
  >- (qpat_x_assum `!i ops v. MEM i (added_insts first before_emit) /\ _ ==> _`
        (qspecl_then [`current`, `write_ops`, `v`] mp_tac) >> simp[]) >>
  qpat_x_assum `!i ops v. MEM i (added_insts before_emit after_emit) /\ _ ==> _`
    (qspecl_then [`current`, `write_ops`, `v`] mp_tac) >> simp[]
QED

Triviality write_root_invariant_append_nonwrites:
  ^write_root_invariant P first last func ce issued reserved before_emit /\
  ci_mono before_emit after_emit /\ ci_mono after_emit last /\
  EVERY (\inst. mem_write_ops inst = NONE)
    (added_insts before_emit after_emit) ==>
  ^write_root_invariant P first last func ce issued reserved after_emit
Proof
  BETA_TAC >> disch_then (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) >>
  match_mp_tac (BETA_RULE (Q.INST [`before_emit` |-> `before_emit`]
    write_root_invariant_append)) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  fs[EVERY_MEM] >> rpt strip_tac >>
  qpat_x_assum `!i. MEM i (added_insts before_emit after_emit) ==> _`
    (qspec_then `inst` mp_tac) >> gvs[]
QED

Triviality write_root_invariant_emit_memory_write:
  ^write_root_invariant P first last func ce issued reserved before_emit /\
  emit_void opc operands before_emit = (result,after_emit) /\
  ci_mono after_emit last /\
  (!ops v. mem_write_ops (mk_inst before_emit.cs_next_id opc operands []) = SOME ops /\
           ops.iao_ofst = Var v ==>
     (v IN fn_pv P func ==> v IN issued) /\ ^one_origin P func v) ==>
  ^write_root_invariant P first last func ce issued reserved after_emit
Proof
  BETA_TAC >> disch_then (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) >>
  drule added_insts_emit_void >> strip_tac >>
  match_mp_tac (BETA_RULE (Q.INST [`before_emit` |-> `before_emit`]
    write_root_invariant_append)) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  simp[mk_inst_def] >> fs[mk_inst_def]
QED

val certifies_address_definition = ``\P func issued v inst.
  (v IN ptr_roots P func /\
   (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/
    ?idx. inst.inst_opcode = PARAM /\ inst.inst_operands = [Lit idx] /\
          w2n idx IN P func.fn_name)) \/
  ^address_copy_or_offset P func issued (\base. base IN issued /\ base IN fn_pv P func) inst``;

Triviality write_root_invariant_issue_unique:
  ^write_root_invariant P first last func ce issued reserved st /\
  MEM inst (added_insts first st) /\ inst_output inst = SOME v /\
  v IN fn_pv P func /\ ^certifies_address_definition P func issued v inst /\
  FILTER (\i. MEM v i.inst_outputs) (fn_insts func) = [inst] /\
  ~MEM inst (added_insts st last) ==>
  ^write_root_invariant P first last func ce (v INSERT issued) reserved st
Proof
  BETA_TAC >> disch_then
    (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) >>
  `v NOTIN fixed` by metis_tac[SUBSET_DEF] >>
  `!base_var. base_var IN issued /\ base_var IN fn_pv P func ==> base_var NOTIN fixed` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `!w. w IN issued ==> _`
       (mp_tac o CONJUNCT1 o (fn th => MP th (ASSUME ``(base_var:string) IN issued``)) o Q.SPEC `base_var`) >>
     disch_then (DISJ_CASES_THEN STRIP_ASSUME_TAC) >> fs[]) >>
  `!i. MEM i (fn_insts func) /\ MEM v i.inst_outputs ==> i = inst` by
    (rpt strip_tac >> match_mp_tac singleton_output_definition >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  ntac 3 (conj_tac >- first_assum ACCEPT_TAC) >>
  qexists_tac `fixed` >> simp_tac (srw_ss()) [] >> rpt conj_tac
  >- (fs[SUBSET_DEF] >> metis_tac[])
  >- first_assum ACCEPT_TAC
  >- (gen_tac >> disch_then (DISJ_CASES_THEN ASSUME_TAC)
      >- (qpat_x_assum `v IN ptr_roots P func /\ _ \/ _` (fn origin =>
             gvs[] >> rpt conj_tac >> TRY (qexists_tac `inst` >> simp[]) >>
             rpt gen_tac >> strip_tac >>
             `inst' = inst` by metis_tac[] >> gvs[] >> mp_tac (BETA_RULE origin)) >>
          rpt (FIRST [CHANGED_TAC (simp_tac bool_ss []),
            match_mp_tac boolTheory.MONO_OR >> conj_tac,
            ho_match_mp_tac boolTheory.MONO_EXISTS >> BETA_TAC >> gen_tac,
            disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)]) >>
          fs[SUBSET_DEF] >> metis_tac[]) >>
      qpat_assum `!w. w IN issued ==> _` (qspec_then `v'` mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      gen_tac >> strip_tac >>
      qpat_assum `!i. MEM i (fn_insts func) /\ MEM v' i.inst_outputs ==> _`
        (fn th => mp_tac (BETA_RULE (cj 3 (MP (Q.SPEC `inst'` th)
          (CONJ (ASSUME ``MEM inst' (fn_insts func)``) (ASSUME ``MEM v' inst'.inst_outputs``)))))) >>
      Cases_on `v' IN fixed` >> simp[] >>
      rpt (FIRST [
        CHANGED_TAC (simp_tac bool_ss []),
        match_mp_tac boolTheory.MONO_OR >> conj_tac,
        ho_match_mp_tac boolTheory.MONO_EXISTS >> BETA_TAC >> gen_tac,
        disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)]) >>
      simp[])
  >- first_assum ACCEPT_TAC
  >- (rpt gen_tac >> strip_tac >>
      `MEM inst' (fn_insts func)` by
        (irule added_insts_function_member >> qexistsl_tac [`st`, `last`] >>
         fs[ci_mono_def] >> metis_tac[fn_has_code_split]) >>
      fs[] >> metis_tac[])
  >- (rpt gen_tac >> disch_tac >>
      qpat_assum `!nm p n. FLOOKUP ce.ce_vars nm = SOME (PtrVar p n) ==> _`
        (qspecl_then [`name`, `opnd`, `sz`] mp_tac) >>
      Cases_on `opnd` >> simp[] >> disch_then (DISJ_CASES_THEN STRIP_ASSUME_TAC) >> simp[])
  >- metis_tac[]
  >- first_assum ACCEPT_TAC
  >- metis_tac[] >>
  metis_tac[]
QED

Triviality write_root_invariant_added_alloca:
  ^write_root_invariant P first last func ce issued reserved before_emit /\
  added_insts before_emit after_emit =
    [mk_inst before_emit.cs_next_id opc operands [v]] /\
  (opc = ALLOCA \/ opc = DALLOCA) /\
  ci_mono before_emit after_emit /\ ci_mono after_emit last /\
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  v IN fn_pv P func /\ ^one_origin P func v /\
  ^write_root_invariant P first last func ce (v INSERT issued) reserved after_emit
Proof
  BETA_TAC >> disch_then
    (CONJUNCTS_THEN2 ASSUME_TAC (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) >>
  qabbrev_tac `alloc = mk_inst before_emit.cs_next_id opc operands [v]` >>
  `^write_root_invariant P first last func ce issued reserved after_emit` by
    (BETA_TAC >> match_mp_tac (BETA_RULE (Q.INST [`before_emit` |-> `before_emit`]
       write_root_invariant_append_nonwrites)) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qpat_assum `opc = ALLOCA \/ opc = DALLOCA` (DISJ_CASES_THEN ASSUME_TAC) >>
     simp[Abbr `alloc`, mk_inst_def, mem_write_ops_def]) >>
  rule_assum_tac BETA_RULE >>
  `ci_mono first before_emit /\ ci_mono first after_emit /\ fn_has_code first last func` by
    (qpat_assum `ci_mono first before_emit /\ _` (strip_assume_tac o BETA_RULE) >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[ci_mono_trans]) >>
  `MEM alloc (added_insts first after_emit)` by
    (mp_tac (Q.INST [`a` |-> `first`, `b` |-> `before_emit`, `c` |-> `after_emit`]
       added_insts_append) >> fs[ci_mono_def] >> simp[]) >>
  `MEM alloc (fn_insts func)` by
    (qpat_assum `ci_mono first after_emit /\ _` (strip_assume_tac o BETA_RULE) >>
     first_assum irule >> first_assum ACCEPT_TAC) >>
  `v IN ptr_roots P func` by
    (simp[ptr_roots_def, alloca_roots_def] >> disj1_tac >>
     qpat_assum `opc = ALLOCA \/ opc = DALLOCA` (DISJ_CASES_THEN ASSUME_TAC) >|
     [disj1_tac, disj2_tac] >>
     qexists_tac `alloc` >> simp[Abbr `alloc`, mk_inst_def, inst_output_def]) >>
  `FILTER (\i. MEM v i.inst_outputs) (fn_insts func) = [alloc]` by
    (qpat_assum `!i v. MEM i (fn_insts func) /\ _ ==> _`
       (qspecl_then [`alloc`, `v`] match_mp_tac) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qpat_assum `opc = ALLOCA \/ opc = DALLOCA` (DISJ_CASES_THEN ASSUME_TAC) >>
     simp[Abbr `alloc`, mk_inst_def]) >>
  `v IN fn_pv P func` by metis_tac[ptr_roots_subset_fn_pv, SUBSET_DEF] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac
  >- (match_mp_tac (BETA_RULE (Q.INST [`inst` |-> `alloc`] one_origin_root_output)) >>
      conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac
      >- (rpt strip_tac >> match_mp_tac (Q.INST [`v` |-> `v`] singleton_output_definition) >>
          rpt conj_tac >> first_assum ACCEPT_TAC) >>
      qpat_assum `opc = ALLOCA \/ opc = DALLOCA` (DISJ_CASES_THEN ASSUME_TAC) >>
      simp[Abbr `alloc`, mk_inst_def, is_pointer_preserving_op_def]) >>
  match_mp_tac (BETA_RULE (Q.INST [`inst` |-> `alloc`] write_root_invariant_issue_unique)) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  `~MEM alloc (added_insts after_emit last)` by
    (match_mp_tac (Q.INST [`first` |-> `first`] added_insts_before_not_after) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `~MEM alloc (added_insts after_emit last)` mp_tac >>
  simp[Abbr `alloc`, mk_inst_def, inst_output_def] >>
  qpat_assum `opc = ALLOCA \/ opc = DALLOCA` (DISJ_CASES_THEN ASSUME_TAC) >> simp[]
QED

Triviality write_root_invariant_alloc_buffer:
  ^write_root_invariant P first last func ce issued reserved before_emit /\
  compile_alloc_buffer sz before_emit = (buf,after_emit) /\
  ci_mono after_emit last /\ ALL_DISTINCT (state_insts last) /\
  ^unique_nonassign_definitions func ==>
  ?v. buf.buf_operand = Var v /\ v IN fn_pv P func /\
      ^one_origin P func v /\
      ^write_root_invariant P first last func ce (v INSERT issued) reserved after_emit
Proof
  BETA_TAC >> disch_then
    (CONJUNCTS_THEN2 ASSUME_TAC (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) >>
  drule added_insts_allocate >> strip_tac >>
  rename1 `buf.buf_operand = Var v` >>
  qexists_tac `v` >> conj_tac >- first_assum ACCEPT_TAC >>
  match_mp_tac (BETA_RULE (Q.INST [
    `before_emit` |-> `before_emit`, `opc` |-> `ALLOCA`, `operands` |-> `[Lit (n2w sz)]`]
    write_root_invariant_added_alloca)) >>
  conj_tac >- first_assum ACCEPT_TAC >> simp[]
QED

Triviality write_root_invariant_emit_nonwrite:
  ^write_root_invariant P first last func ce issued reserved before_emit /\
  emit_op opc operands before_emit = (result,after_emit) /\
  ci_mono after_emit last /\ ALL_DISTINCT (state_insts last) /\
  ^unique_nonassign_definitions func /\ opc <> ASSIGN /\
  (!v. mem_write_ops (mk_inst before_emit.cs_next_id opc operands [v]) = NONE) ==>
  ?v. result = Var v /\ v NOTIN issued /\
      MEM (mk_inst before_emit.cs_next_id opc operands [v])
        (added_insts first after_emit) /\
      MEM (mk_inst before_emit.cs_next_id opc operands [v]) (fn_insts func) /\
      FILTER (\i. MEM v i.inst_outputs) (fn_insts func) =
        [mk_inst before_emit.cs_next_id opc operands [v]] /\
      ~MEM (mk_inst before_emit.cs_next_id opc operands [v]) (added_insts after_emit last) /\
      ^write_root_invariant P first last func ce issued reserved after_emit
Proof
  BETA_TAC >> disch_then
    (CONJUNCTS_THEN2 ASSUME_TAC (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) >>
  drule added_insts_emit_op >> strip_tac >>
  rename1 `result = Var v` >>
  qabbrev_tac `inst = mk_inst before_emit.cs_next_id opc operands [v]` >>
  `^write_root_invariant P first last func ce issued reserved after_emit` by
    (BETA_TAC >> match_mp_tac (BETA_RULE (Q.INST [`before_emit` |-> `before_emit`]
       write_root_invariant_append_nonwrites)) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     simp[Abbr `inst`] >>
     qpat_assum `!v. mem_write_ops _ = NONE`
       (ASSUME_TAC o REWRITE_RULE [mk_inst_def] o Q.SPEC `v`) >>
     fs[mk_inst_def]) >>
  rule_assum_tac BETA_RULE >>
  `ci_mono first before_emit /\ ci_mono first after_emit` by
    (qpat_assum `ci_mono first before_emit /\ _` (strip_assume_tac o BETA_RULE) >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[ci_mono_trans]) >>
  `MEM inst (added_insts first after_emit) /\ MEM inst (added_insts before_emit last)` by
    (mp_tac (Q.INST [`a` |-> `first`, `b` |-> `before_emit`, `c` |-> `after_emit`]
       added_insts_append) >>
     mp_tac (Q.INST [`a` |-> `before_emit`, `b` |-> `after_emit`, `c` |-> `last`]
       added_insts_append) >> fs[ci_mono_def] >> simp[]) >>
  `MEM inst (fn_insts func)` by
    (qpat_assum `ci_mono first after_emit /\ _` (strip_assume_tac o BETA_RULE) >>
     first_assum irule >> first_assum ACCEPT_TAC) >>
  `FILTER (\i. MEM v i.inst_outputs) (fn_insts func) = [inst]` by
    (qpat_assum `!i v. MEM i (fn_insts func) /\ _ ==> _`
       (qspecl_then [`inst`, `v`] mp_tac) >> simp[Abbr `inst`, mk_inst_def]) >>
  `~MEM inst (added_insts after_emit last)` by
    (match_mp_tac (Q.INST [`first` |-> `first`] added_insts_before_not_after) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `v NOTIN issued` by
    (spose_not_then assume_tac >>
     qpat_assum `ci_mono first before_emit /\ _` (strip_assume_tac o BETA_RULE) >>
     qpat_assum `!w. w IN issued ==> _`
       (strip_assume_tac o cj 2 o
        (fn th => MP th (ASSUME ``(v:string) IN issued``)) o Q.SPEC `v`) >>
     rename1 `inst_output prev = SOME v` >>
     `prev = inst` by
       (match_mp_tac (Q.INST [`v` |-> `v`] singleton_output_definition) >>
        conj_tac >- first_assum ACCEPT_TAC >>
        conj_tac >- (first_assum irule >> first_assum ACCEPT_TAC) >>
        fs[inst_output_def, AllCaseEqs()]) >>
     `~MEM prev (added_insts before_emit last)` by
       (match_mp_tac (Q.INST [`first` |-> `first`] added_insts_before_not_after) >>
        rpt conj_tac >> first_assum ACCEPT_TAC) >>
     gvs[]) >>
  qexists_tac `v` >> qunabbrev_tac `inst` >> simp[]
QED

Triviality write_root_invariant_emit_offset:
  ^write_root_invariant P first last func ce issued reserved before_emit /\
  emit_op opc [Var base_var; offset] before_emit = (result,after_emit) /\
  ci_mono after_emit last /\ ALL_DISTINCT (state_insts last) /\
  ^unique_nonassign_definitions func /\
  (opc = ADD \/ opc = SUB) /\
  base_var IN issued /\ base_var IN fn_pv P func /\ ^one_origin P func base_var /\
  ((?w. offset = Lit w) \/ (?x. offset = Var x /\ x NOTIN fn_pv P func /\ x NOTIN issued)) ==>
  ?v. result = Var v /\ v IN fn_pv P func /\ ^one_origin P func v /\
      FILTER (\i. MEM v i.inst_outputs) (fn_insts func) =
        [mk_inst before_emit.cs_next_id opc [Var base_var;offset] [v]] /\
      ^write_root_invariant P first last func ce (v INSERT issued) reserved after_emit
Proof
  BETA_TAC >> disch_then
    (CONJUNCTS_THEN2 ASSUME_TAC (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) >>
  `opc <> ASSIGN /\ is_pointer_preserving_op opc /\
    !v. mem_write_ops (mk_inst before_emit.cs_next_id opc [Var base_var;offset] [v]) = NONE` by
    (qpat_assum `opc = ADD \/ opc = SUB` (DISJ_CASES_THEN SUBST_ALL_TAC) >>
     simp[is_pointer_preserving_op_def, mem_write_ops_def, mk_inst_def]) >>
  mp_tac (BETA_RULE (Q.INST [`before_emit` |-> `before_emit`,
    `operands` |-> `[Var base_var;offset]`]
    write_root_invariant_emit_nonwrite)) >>
  impl_tac
  >- (ntac 6 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
  disch_then (Q.X_CHOOSE_THEN `v`
    (funpow 6 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC)) >>
  qabbrev_tac `addr = mk_inst before_emit.cs_next_id opc [Var base_var;offset] [v]` >>
  `!i. MEM i (fn_insts func) /\ MEM v i.inst_outputs ==> i = addr` by
    (rpt strip_tac >> match_mp_tac (Q.INST [`v` |-> `v`] singleton_output_definition) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `v NOTIN ptr_roots P func` by
    (spose_not_then (strip_assume_tac o SIMP_RULE (srw_ss())
        [ptr_roots_def, alloca_roots_def]) >>
     `MEM v inst.inst_outputs` by fs[inst_output_def, AllCaseEqs()] >>
     `inst = addr` by
       (first_assum irule >> conj_tac >> first_assum ACCEPT_TAC) >>
     qpat_x_assum `inst.inst_opcode = _` mp_tac >>
     qpat_assum `opc = ADD \/ opc = SUB` (DISJ_CASES_THEN SUBST_ALL_TAC) >>
     simp[Abbr `addr`, mk_inst_def]) >>
  `v IN fn_pv P func` by
    (match_mp_tac (Q.INST [`inst` |-> `addr`, `u` |-> `base_var`] fn_pv_forward) >>
     simp[Abbr `addr`, mk_inst_def, is_pointer_preserving_op_def]) >>
  qexists_tac `v` >>
  ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac
  >- (match_mp_tac (BETA_RULE (Q.INST [`inst` |-> `addr`,
        `base_var` |-> `base_var`] one_origin_preserving_output)) >>
      simp[Abbr `addr`, mk_inst_def, is_pointer_preserving_op_def] >>
      qpat_x_assum `(?w. offset = Lit w) \/ _` strip_assume_tac >>
      fs[] >> gen_tac >>
      disch_then (CONJUNCTS_THEN2 DISJ_CASES_TAC ASSUME_TAC) >> simp[] >>
      qpat_x_assum `u = _` SUBST_ALL_TAC >> fs[]) >>
  conj_tac >- (qunabbrev_tac `addr` >> first_assum ACCEPT_TAC) >>
  match_mp_tac (BETA_RULE (Q.INST [`inst` |-> `addr`] write_root_invariant_issue_unique)) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  simp[Abbr `addr`, inst_output_def, mk_inst_def] >>
  qexistsl_tac [`base_var`, `offset`] >> simp[]
QED

Triviality write_root_invariant_emit_add:
  ^write_root_invariant P first last func ce issued reserved before_emit /\
  emit_op ADD [Var base_var; offset] before_emit = (result,after_emit) /\
  ci_mono after_emit last /\ ALL_DISTINCT (state_insts last) /\
  ^unique_nonassign_definitions func /\
  base_var IN issued /\ base_var IN fn_pv P func /\ ^one_origin P func base_var /\
  ((?w. offset = Lit w) \/ (?x. offset = Var x /\ x NOTIN fn_pv P func /\ x NOTIN issued)) ==>
  ?v. result = Var v /\ v IN fn_pv P func /\ ^one_origin P func v /\
      ^write_root_invariant P first last func ce (v INSERT issued) reserved after_emit
Proof
  BETA_TAC >> disch_tac >>
  mp_tac (BETA_RULE (Q.INST [`opc` |-> `ADD`] write_root_invariant_emit_offset)) >>
  impl_tac >- simp[] >>
  disch_then (Q.X_CHOOSE_THEN `v` (funpow 4 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC)) >>
  qexists_tac `v` >> ntac 3 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC
QED

val scalar_emit = ``\P func opc operands.
  opc <> ASSIGN /\ opc <> ALLOCA /\ opc <> DALLOCA /\ opc <> PARAM /\ opc <> INVOKE /\
  (!id v. mem_write_ops (mk_inst id opc operands [v]) = NONE) /\
  (is_pointer_preserving_op opc ==>
   !u. MEM (Var u) operands ==> u NOTIN fn_pv P func)``;

Triviality write_root_invariant_emit_scalar:
  ^write_root_invariant P first last func ce issued reserved before_emit /\
  emit_op opc operands before_emit = (result,after_emit) /\
  ci_mono after_emit last /\ ALL_DISTINCT (state_insts last) /\
  ^unique_nonassign_definitions func /\ ^scalar_emit P func opc operands ==>
  ?v. result = Var v /\ v NOTIN issued /\ v NOTIN fn_pv P func /\
      ^write_root_invariant P first last func ce issued reserved after_emit
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> disch_then
    (CONJUNCTS_THEN2 ASSUME_TAC (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) >>
  mp_tac (CONV_RULE (TOP_DEPTH_CONV BETA_CONV)
    (Q.INST [`before_emit` |-> `before_emit`] write_root_invariant_emit_nonwrite)) >>
  impl_tac
  >- (conj_tac >- first_assum ACCEPT_TAC >> simp[]) >>
  disch_then (Q.X_CHOOSE_THEN `v`
    (funpow 6 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC)) >>
  qexists_tac `v` >>
  ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac
  >- (match_mp_tac (Q.INST [`inst` |->
        `mk_inst before_emit.cs_next_id opc operands [v]`] scalar_output) >>
      simp[mk_inst_def] >>
      rpt strip_tac >> match_mp_tac (Q.INST [`v` |-> `v`] singleton_output_definition) >>
      simp[mk_inst_def]) >>
  first_assum ACCEPT_TAC
QED

val write_step_rel = ``\(rel:'roots -> 'roots -> bool) last pre (m:'a compiler) post.
  (!st. ci_mono st (SND (m st))) /\
  !issued st v next. pre issued st /\ m st = (v,next) /\ ci_mono next last ==>
    ?issued'. rel issued issued' /\ post v issued' next``;

val root_set_type = ``:'roots``;
fun write_step_for rel = rhs (concl (BETA_CONV
  (mk_comb (inst [root_set_type |-> (fst o dom_rng o type_of) rel] write_step_rel, rel))));

val full_beta = CONV_RULE (TOP_DEPTH_CONV BETA_CONV);

fun specialize_write_step rel th = full_beta
  (Q.INST [`rel` |-> `^rel`] (INST_TYPE [root_set_type |-> (fst o dom_rng o type_of) rel] th));

val REL = inst [alpha |-> ``:string``]
  ``\roots roots'. FST roots SUBSET FST roots' /\
    SND roots SUBSET SND roots' /\ SND roots' INTER FST roots SUBSET SND roots``;

val SEP = ``\func value_only v.
  !r. r IN value_only ==> v NOTIN pointer_derived_vars func {r}``;

val excludes_write_origins = ``\func value_only inst.
  !ops d r. mem_write_ops inst = SOME ops /\ ops.iao_ofst = Var d /\
            r IN value_only ==> d NOTIN pointer_derived_vars func {r}``;

val classified_invoke_root = ``\value_only inst.
  !label args. inst.inst_opcode = INVOKE /\
    decode_invoke inst = SOME (label,args) /\ ret_buf_label label ==>
    ?r rest. args = Var r :: rest /\ r IN value_only``;

val value_only_write_invariant = ``\P first last func ce reserved roots st.
  ^write_root_invariant P first last func ce (FST roots) reserved st /\
  SND roots SUBSET FST roots /\ SND roots SUBSET alloca_roots func /\
  (!name v sz. FLOOKUP ce.ce_vars name = SOME (PtrVar (Var v) sz) ==>
     ^SEP func (SND roots) v) /\
  (!v sz. ce.ce_return_buf = SOME (PtrVar (Var v) sz) ==>
     ^SEP func (SND roots) v) /\
  EVERY (^excludes_write_origins func (SND roots)) (added_insts first st) /\
  EVERY (^classified_invoke_root (SND roots)) (added_insts first st)``;

val value_only_write_step = write_step_for REL;
val write_step = value_only_write_step;

Triviality write_root_transition_transitive:
  transitive ^REL
Proof
  simp[relationTheory.transitive_def, SUBSET_DEF] >> metis_tac[]
QED

Triviality write_root_transition_reflexive:
  reflexive ^REL
Proof
  simp[relationTheory.reflexive_def, SUBSET_DEF]
QED

Triviality write_origin_separated_keep:
  ^write_root_invariant P first last func ce (FST roots) reserved st /\
  (v IN fn_pv P func ==> v IN FST roots) /\ ^SEP func (SND roots) v /\
  ^REL roots next /\ SND next SUBSET alloca_roots func ==>
  ^SEP func (SND next) v
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) >>
  qx_gen_tac `r` >> strip_tac >> spose_not_then assume_tac >>
  `r IN alloca_roots func` by metis_tac[SUBSET_DEF] >>
  `v IN fn_pv P func` by
    (`pointer_derived_vars func {r} SUBSET fn_pv P func` by
       (simp[fn_pv_def] >> irule pointer_derived_vars_mono >>
        simp[FINITE_ptr_roots, ptr_roots_def]) >>
     metis_tac[SUBSET_DEF]) >>
  `v IN FST roots` by metis_tac[] >>
  `r IN FST roots` by
    (match_mp_tac (full_beta (Q.INST [`issued` |-> `FST (roots:string set # string set)`, `ce` |-> `ce`,
       `P` |-> `P`, `first` |-> `first`, `last` |-> `last`, `st` |-> `st`,
       `reserved` |-> `reserved`, `func` |-> `func`, `v` |-> `v`]
       issued_alloca_root)) >>
     asm_rewrite_tac[]) >>
  `r IN SND roots` by metis_tac[SUBSET_DEF, IN_INTER] >>
  metis_tac[]
QED

Triviality value_only_write_append:
  ^value_only_write_invariant P first last func ce reserved roots before_emit /\
  ^write_root_invariant P first last func ce issued' reserved after_emit /\
  FST roots SUBSET issued' /\ ci_mono before_emit after_emit /\
  EVERY (^excludes_write_origins func (SND roots)) (added_insts before_emit after_emit) /\
  EVERY (^classified_invoke_root (SND roots)) (added_insts before_emit after_emit) ==>
  ^value_only_write_invariant P first last func ce reserved (issued',SND roots) after_emit
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)
    (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC)) >>
  `added_insts first after_emit =
    added_insts first before_emit ++ added_insts before_emit after_emit` by
    fs[ci_mono_def, added_insts_append] >>
  simp_tac bool_ss [pairTheory.FST, pairTheory.SND] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  `SND roots SUBSET issued'` by
    (irule SUBSET_TRANS >> qexists_tac `FST roots` >> asm_rewrite_tac[]) >>
  qpat_x_assum `added_insts first after_emit = _`
    (fn eq => PURE_REWRITE_TAC [eq, EVERY_APPEND]) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Triviality write_step_bind_rel:
  transitive rel /\ ^write_step_rel rel last pre m post /\
  (!v. ^(inst [alpha |-> beta] write_step_rel) rel last (post v) (k v) final) ==>
  ^(inst [alpha |-> beta] write_step_rel) rel last pre (comp_bind m k) final
Proof
  BETA_TAC >> strip_tac >> conj_tac
  >- (gen_tac >> Cases_on `m st` >> rename1 `m st = (v,mid)` >>
      simp[comp_bind_def] >> irule ci_mono_trans >> qexists_tac `mid` >>
      qpat_assum `!u. (!st. ci_mono st (SND (k u st))) /\ _`
        (qspec_then `v` strip_assume_tac) >>
      conj_tac >> metis_tac[pairTheory.SND]) >>
  rpt gen_tac >> Cases_on `m st` >> rename1 `m st = (u,mid)` >>
  qpat_assum `m st = (u,mid)` (fn th =>
    simp_tac (srw_ss()) [NoAsms, comp_bind_def, pairTheory.UNCURRY, LET_THM, th]) >>
  strip_tac >>
  qpat_assum `!u. (!st. ci_mono st (SND (k u st))) /\ _`
    (qspec_then `u` strip_assume_tac) >>
  `ci_mono mid next` by metis_tac[pairTheory.SND] >>
  qpat_x_assum `!xs st v next. pre xs st /\ _ ==> _`
    (qspecl_then [`issued`, `st`, `u`, `mid`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[ci_mono_trans]) >>
  strip_tac >>
  qpat_x_assum `!xs st v next. post u xs st /\ _ ==> _`
    (qspecl_then [`issued'`, `mid`, `v`, `next`] mp_tac) >>
  simp[] >> strip_tac >> metis_tac[relationTheory.transitive_def]
QED

val write_step_bind_roots = SIMP_RULE bool_ss [write_root_transition_transitive]
  (specialize_write_step REL write_step_bind_rel);

val write_step_bind = write_step_bind_roots;

Triviality write_step_ignore_bind:
  transitive rel /\ ^write_step_rel rel last pre m (\v. midpost) /\
  ^(inst [alpha |-> beta] write_step_rel) rel last midpost tail final ==>
  ^(inst [alpha |-> beta] write_step_rel) rel last pre (comp_ignore_bind m tail) final
Proof
  simp_tac (srw_ss()) [comp_ignore_bind_def] >>
  ACCEPT_TAC (BETA_RULE (Q.INST [`k` |-> `\v. tail`, `post` |-> `\v. midpost`]
    write_step_bind_rel) |> SIMP_RULE (srw_ss()) [])
QED

val write_step_ignore_bind_roots = SIMP_RULE bool_ss [write_root_transition_transitive]
  (specialize_write_step REL write_step_ignore_bind);

val write_step_ignore_bind = write_step_ignore_bind_roots;

Triviality write_step_return:
  reflexive rel ==>
  ^write_step_rel rel last pre (comp_return v) (\w issued st. w = v /\ pre issued st)
Proof
  simp[comp_return_def, ci_mono_refl, relationTheory.reflexive_def] >> rpt strip_tac >>
  qexists_tac `issued` >> simp[]
QED

val write_step_return = SIMP_RULE bool_ss [write_root_transition_reflexive]
  (specialize_write_step REL write_step_return);

Triviality write_step_return_frame:
  reflexive rel ==>
  ^write_step_rel rel last pre (comp_return v) (\w issued st. pre issued st)
Proof
  simp[comp_return_def, ci_mono_refl, relationTheory.reflexive_def] >> rpt strip_tac >>
  qexists_tac `issued` >> simp[]
QED

val write_step_return_frame_roots = SIMP_RULE bool_ss [write_root_transition_reflexive]
  (specialize_write_step REL write_step_return_frame);

val write_step_return_frame = write_step_return_frame_roots;

Triviality write_step_consequence:
  (!issued st. pre issued st ==> pre' issued st) /\
  ^write_step_rel rel last pre' m post' /\
  (!v issued st. post' v issued st ==> post v issued st) ==>
  ^write_step_rel rel last pre m post
Proof
  BETA_TAC >> strip_tac >> conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!xs st v next. pre' xs st /\ _ ==> _`
    (qspecl_then [`issued`, `st`, `v`, `next`] mp_tac) >>
  impl_tac >- (simp[] >> first_assum irule >> simp[]) >>
  strip_tac >> qexists_tac `issued'` >> simp[] >> first_assum irule >> simp[]
QED

val write_step_consequence_roots = specialize_write_step REL write_step_consequence;
val write_step_consequence = write_step_consequence_roots;

Triviality write_step_keep_issued:
  ^write_step_rel rel last pre m post /\
  (!a b. rel a b /\ frame a ==> frame b) ==>
  ^write_step_rel rel last (\issued st. pre issued st /\ frame issued) m
    (\v issued st. post v issued st /\ frame issued)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!xs st v next. pre xs st /\ _ ==> _`
    (qspecl_then [`issued`, `st`, `v`, `next`] mp_tac) >>
  simp[] >> strip_tac >> qexists_tac `issued'` >> simp[] >> metis_tac[]
QED

val write_step_keep_issued_roots = specialize_write_step REL write_step_keep_issued;
val write_step_keep_issued = write_step_keep_issued_roots;

Triviality write_step_keep_precondition:
  ^write_step last pre m (\v issued st. invariant issued st /\ provides v issued) /\
  (!issued st. pre issued st ==> frame issued) /\
  (!a st b next. pre a st /\ invariant b next /\ ^REL a b /\ frame a ==> frame b) ==>
  ^write_step last pre m (\v issued st. invariant issued st /\ (provides v issued /\ frame issued))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!xs st v next. pre xs st /\ _ ==> _`
    (qspecl_then [`issued`, `st`, `v`, `next`] mp_tac) >>
  simp[] >> strip_tac >> qexists_tac `issued'` >> simp[] >> metis_tac[]
QED

Triviality write_step_bind_restore_frame:
  ^write_step last (\issued st. invariant issued st /\ frame issued) m
    (\v issued st. invariant issued st /\ provides v issued) /\
  (!v. ^(inst [alpha |-> beta] write_step) last
         (\issued st. invariant issued st /\ provides v issued) (k v)
         (\u. invariant)) /\
  (!a st b next. invariant a st /\ invariant b next /\ ^REL a b /\ frame a ==> frame b) ==>
  ^(inst [alpha |-> beta] write_step) last
    (\issued st. invariant issued st /\ frame issued) (comp_bind m k)
    (\u issued st. invariant issued st /\ frame issued)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  ho_match_mp_tac (full_beta (Q.INST
    [`post` |-> `\v issued st. invariant issued st /\ (provides v issued /\ frame issued)`]
    write_step_bind)) >>
  conj_tac
  >- (ho_match_mp_tac (full_beta (Q.INST
        [`frame` |-> `frame`, `provides` |-> `provides`]
        write_step_keep_precondition)) >>
      rpt conj_tac >> asm_rewrite_tac[] >> metis_tac[]) >>
  qx_gen_tac `v` >>
  qpat_assum `!v. (!st. ci_mono st (SND (k v st))) /\ _`
    (qspec_then `v` strip_assume_tac) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  map_every qx_gen_tac [`roots`, `mid`, `u`, `next`] >> strip_tac >>
  qpat_assum `!rs st u next. _ ==> ?rs'. _`
    (qspecl_then [`roots`, `mid`, `u`, `next`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (Q.X_CHOOSE_THEN `roots'` strip_assume_tac) >>
  qexists_tac `roots'` >> asm_rewrite_tac[] >> metis_tac[]
QED

val no_write_step = ``\(m:'a compiler). !st.
  ci_mono st (SND (m st)) /\
  EVERY (\inst. mem_write_ops inst = NONE) (added_insts st (SND (m st)))``;

val instruction_suffix_step = ``\ok (m:'a compiler). !st.
  ci_mono st (SND (m st)) /\ EVERY ok (added_insts st (SND (m st)))``;

val no_write_or_invoke = ``\i. mem_write_ops i = NONE /\ i.inst_opcode <> INVOKE``;

val value_only_write_append_current =
  PURE_REWRITE_RULE [pairTheory.PAIR, SUBSET_REFL, AND_CLAUSES]
    (full_beta (Q.INST [`issued'` |-> `FST (roots:string set # string set)`]
      value_only_write_append));

Triviality write_step_nonwriting_classified:
  ^no_write_step m /\
  (!roots st. frame roots ==>
    EVERY (^classified_invoke_root (SND roots)) (added_insts st (SND (m st)))) ==>
  ^write_step last
    (\roots st. ^value_only_write_invariant P first last func ce reserved roots st /\ frame roots)
    m (\v roots st. ^value_only_write_invariant P first last func ce reserved roots st /\ frame roots)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  conj_tac >- (gen_tac >> first_assum (qspec_then `st` (ACCEPT_TAC o CONJUNCT1))) >>
  map_every qx_gen_tac [`roots`, `st`, `v`, `next`] >>
  disch_then (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) STRIP_ASSUME_TAC) >>
  qpat_assum `m st = (v,next)` (fn eq =>
    qpat_assum `!st. ci_mono st (SND (m st)) /\ _`
      (qspec_then `st` (strip_assume_tac o PURE_REWRITE_RULE [eq, pairTheory.SND, EVERY_MEM]))) >>
  `^write_root_invariant P first last func ce (FST roots) reserved next` by
    (CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
     match_mp_tac (full_beta (Q.INST [`before_emit` |-> `st`,
       `issued` |-> `FST (roots:string set # string set)`]
       write_root_invariant_append_nonwrites)) >>
     conj_tac >- qpat_assum `_ /\ SND roots SUBSET FST roots /\ _`
       (ACCEPT_TAC o CONJUNCT1) >>
     asm_rewrite_tac[EVERY_MEM]) >>
  qexists_tac `roots` >> conj_tac >- simp[INTER_SUBSET] >>
  conj_tac
  >- (match_mp_tac (Q.INST [`before_emit` |-> `st`, `after_emit` |-> `next`]
        value_only_write_append_current) >>
      rule_assum_tac full_beta >>
      asm_rewrite_tac[] >> conj_tac >- simp[EVERY_MEM] >>
      qpat_assum `m st = (v,next)` (fn eq =>
        qpat_assum `!rs sa. _ ==> EVERY _ (added_insts sa (SND (m sa)))`
          (qspecl_then [`roots`, `st`] (fn th =>
            qpat_assum `frame roots` (ACCEPT_TAC o PURE_REWRITE_RULE [eq, pairTheory.SND] o MP th))))) >>
  first_assum ACCEPT_TAC
QED

Triviality write_step_nonwriting:
  ^instruction_suffix_step (^no_write_or_invoke) m ==>
  ^write_step last
    (\roots st. ^value_only_write_invariant P first last func ce reserved roots st /\ frame roots)
    m (\v roots st. ^value_only_write_invariant P first last func ce reserved roots st /\ frame roots)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> disch_tac >>
  match_mp_tac (full_beta write_step_nonwriting_classified) >>
  fs[EVERY_MEM] >> metis_tac[]
QED

Triviality no_write_primitives:
  (!opc ops. (!id v. mem_write_ops (mk_inst id opc ops [v]) = NONE) ==>
    ^(inst [alpha |-> ``:operand``] no_write_step) (emit_op opc ops)) /\
  (!opc ops outs. (!id. mem_write_ops (mk_inst id opc ops outs) = NONE) ==>
    ^(inst [alpha |-> ``:unit``] no_write_step) (emit_inst opc ops outs)) /\
  (!tag. ^(inst [alpha |-> ``:string``] no_write_step) (fresh_label tag)) /\
  (^(inst [alpha |-> ``:string``] no_write_step) fresh_var) /\
  (!lbl. ^(inst [alpha |-> ``:string``] no_write_step) (new_block lbl)) /\
  (!u. ^no_write_step (comp_return u))
Proof
  BETA_TAC >> rpt conj_tac
  >- (rpt strip_tac >> Cases_on `emit_op opc ops st` >>
      drule_then strip_assume_tac added_insts_emit_op >> simp[])
  >- (rpt strip_tac >> Cases_on `emit_inst opc ops outs st` >>
      drule_then strip_assume_tac added_insts_emit_inst >> simp[])
  >- simp[added_insts_fresh_label_every]
  >- (gen_tac >>
      `state_insts (SND (fresh_var st)) = state_insts st` by
        simp[fresh_var_def, state_insts_def, all_blocks_def] >>
      simp[ci_mono_fresh_var, added_insts_def])
  >- simp[added_insts_new_block_every] >>
  simp[added_insts_return_every]
QED


Triviality instruction_suffix_emit_op:
  (!id v. ok (mk_inst id opc ops [v])) ==>
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) ok (emit_op opc ops)
Proof
  BETA_TAC >> rpt strip_tac >> Cases_on `emit_op opc ops st` >>
  drule_then strip_assume_tac added_insts_emit_op >> simp[]
QED

fun no_write_or_invoke_emit_rule opc =
  let val emit = full_beta (Q.INST [`ok` |-> `^no_write_or_invoke`, `opc` |-> opc]
                            instruction_suffix_emit_op)
  in MP emit (EQT_ELIM (SIMP_CONV (srw_ss()) [mk_inst_def, mem_write_ops_def] (lhand (concl emit)))) end;

Triviality no_write_or_invoke_loop_primitives:
  (!opc ops outs. opc <> INVOKE /\ (!id. mem_write_ops (mk_inst id opc ops outs) = NONE) ==>
    ^(inst [alpha |-> ``:unit``] instruction_suffix_step) (^no_write_or_invoke) (emit_inst opc ops outs)) /\
  (!tag. ^(inst [alpha |-> ``:string``] instruction_suffix_step) (^no_write_or_invoke) (fresh_label tag)) /\
  (^(inst [alpha |-> ``:string``] instruction_suffix_step) (^no_write_or_invoke) fresh_var) /\
  (!lbl. ^(inst [alpha |-> ``:string``] instruction_suffix_step) (^no_write_or_invoke) (new_block lbl))
Proof
  BETA_TAC >> rpt conj_tac
  >- (rpt strip_tac >> Cases_on `emit_inst opc ops outs st` >>
      drule_then strip_assume_tac added_insts_emit_inst >> fs[mk_inst_def])
  >- simp[added_insts_fresh_label_every]
  >- (gen_tac >>
      `state_insts (SND (fresh_var st)) = state_insts st` by
        simp[fresh_var_def, state_insts_def, all_blocks_def] >>
      simp[ci_mono_fresh_var, added_insts_def]) >>
  simp[added_insts_new_block_every]
QED

Triviality no_write_or_invoke_emit_void:
  opc <> INVOKE /\ (!id. mem_write_ops (mk_inst id opc ops []) = NONE) ==>
  ^(inst [alpha |-> ``:unit``] instruction_suffix_step) (^no_write_or_invoke) (emit_void opc ops)
Proof
  BETA_TAC >> rpt strip_tac >> Cases_on `emit_void opc ops st` >>
  drule_then strip_assume_tac added_insts_emit_void >> fs[mk_inst_def]
QED

Triviality write_step_nonwriting_bind:
  ^instruction_suffix_step (^no_write_or_invoke) m /\
  (!v. ^(inst [alpha |-> beta] write_step) last
      (\roots st. ^value_only_write_invariant P first last func ce reserved roots st /\ frame roots)
      (k v) final) ==>
  ^(inst [alpha |-> beta] write_step) last
    (\roots st. ^value_only_write_invariant P first last func ce reserved roots st /\ frame roots)
    (comp_bind m k) final
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  ho_match_mp_tac (full_beta (Q.INST [`post` |->
    `\v roots st. ^value_only_write_invariant P first last func ce reserved roots st /\ frame roots`]
    write_step_bind)) >>
  conj_tac >- (match_mp_tac (full_beta write_step_nonwriting) >> first_assum ACCEPT_TAC) >>
  first_assum ACCEPT_TAC
QED

Triviality no_write_source_byte_offset:
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke)
    (compile_with_byte_offset src offset)
Proof
  Cases_on `offset` >> PURE_REWRITE_TAC [compile_with_byte_offset_clauses] >>
  simp[no_write_or_invoke_emit_rule `ADD`, added_insts_return_every]
QED

Triviality write_step_emit_op_nonwrite:
  opc <> INVOKE /\ (!id v. mem_write_ops (mk_inst id opc operands [v]) = NONE) ==>
  ^(inst [alpha |-> ``:operand``] write_step) last
    (^value_only_write_invariant P first last func ce reserved) (emit_op opc operands)
    (\v. ^value_only_write_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  match_mp_tac (PURE_REWRITE_RULE [combinTheory.K_THM, AND_CLAUSES]
    (full_beta (Q.INST [`frame` |-> `K T`, `m` |-> `emit_op opc operands`]
      (INST_TYPE [alpha |-> ``:operand``] write_step_nonwriting)))) >>
  match_mp_tac (full_beta (Q.INST [`ok` |-> `^no_write_or_invoke`]
    instruction_suffix_emit_op)) >>
  rpt gen_tac >> simp[mk_inst_def] >>
  qpat_assum `!id v. mem_write_ops (mk_inst _ _ _ _) = NONE`
    (qspecl_then [`id`, `v`] (ACCEPT_TAC o PURE_REWRITE_RULE [mk_inst_def]))
QED

val usable_write_address = ``\P func issued v.
  (v IN fn_pv P func ==> v IN issued) /\ ^one_origin P func v``;

val usable_write_operand = ``\P func issued dst.
  !v. dst = Var v ==> ^usable_write_address P func issued v``;

val separated_write_operand = ``\P func roots dst.
  ^usable_write_operand P func (FST roots) dst /\
  (!v. dst = Var v ==> ^SEP func (SND roots) v)``;

val value_only_write_at = ``\P first last func ce reserved dst roots st.
  ^value_only_write_invariant P first last func ce reserved roots st /\
  ^separated_write_operand P func roots dst``;

Triviality write_step_emit_void:
  opc <> INVOKE /\
  (!id ops v issued. mem_write_ops (mk_inst id opc operands []) = SOME ops /\
                     ops.iao_ofst = Var v /\ frame issued ==>
    ^separated_write_operand P func issued (Var v)) ==>
  ^(inst [alpha |-> ``:unit``] write_step) last
    (\roots st. ^value_only_write_invariant P first last func ce reserved roots st /\ frame roots)
    (emit_void opc operands)
    (\u roots st. ^value_only_write_invariant P first last func ce reserved roots st /\ frame roots)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  conj_tac >- simp[ci_mono_emit_void] >>
  map_every qx_gen_tac [`roots`, `st`, `u`, `next`] >> disch_then
    (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) STRIP_ASSUME_TAC) >>
  drule added_insts_emit_void >> strip_tac >>
  qexists_tac `roots` >> conj_tac >- simp[INTER_SUBSET] >>
  conj_tac >| [ALL_TAC, first_assum ACCEPT_TAC] >>
  match_mp_tac (Q.INST [`before_emit` |-> `st`, `after_emit` |-> `next`]
    value_only_write_append_current) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac
  >- (match_mp_tac (full_beta (Q.INST [`before_emit` |-> `st`, `result` |-> `u`,
        `opc` |-> `opc`, `operands` |-> `operands`,
        `issued` |-> `FST (roots:string set # string set)`]
        write_root_invariant_emit_memory_write)) >>
      conj_tac >- qpat_assum `_ /\ SND roots SUBSET FST roots /\ _` (ACCEPT_TAC o CONJUNCT1) >>
      asm_rewrite_tac[] >> map_every qx_gen_tac [`ops`, `v`] >> strip_tac >>
      qpat_assum `!id ops v roots. mem_write_ops _ = SOME ops /\ _ ==> _`
        (qspecl_then [`st.cs_next_id`, `ops`, `v`, `roots`] mp_tac) >> asm_simp_tac (srw_ss()) []) >>
  asm_simp_tac (srw_ss()) [mk_inst_def] >>
  map_every qx_gen_tac [`ops`, `v`, `r`] >> strip_tac >>
  qpat_assum `!id ops v roots. mem_write_ops _ = SOME ops /\ _ ==> _`
    (qspecl_then [`st.cs_next_id`, `ops`, `v`, `roots`] mp_tac) >>
  asm_simp_tac (srw_ss()) [mk_inst_def]
QED

val write_base = ``\P func issued v. v IN issued /\ v IN fn_pv P func /\ ^one_origin P func v``;

val write_scalar = ``\P func issued opnd.
  (?w. opnd = Lit w) \/ (?x. opnd = Var x /\ x NOTIN fn_pv P func /\ x NOTIN issued)``;

Triviality write_step_scalar:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  ^scalar_emit P func opc operands ==>
  ^(inst [alpha |-> ``:operand``] write_step) last
    (^value_only_write_invariant P first last func ce reserved)
    (emit_op opc operands)
    (\v roots st. ^value_only_write_invariant P first last func ce reserved roots st /\
                 ^write_scalar P func (FST roots) v)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  conj_tac >- simp[ci_mono_emit_op] >>
  map_every qx_gen_tac [`roots`, `st`, `v`, `next`] >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) >>
  mp_tac (full_beta (Q.INST [`issued` |-> `FST (roots:string set # string set)`, `before_emit` |-> `st`,
    `result` |-> `v`, `after_emit` |-> `next`]
    write_root_invariant_emit_scalar)) >>
  impl_tac >- (conj_tac >- qpat_assum `_ /\ SND roots SUBSET FST roots /\ _`
    (ACCEPT_TAC o CONJUNCT1) >> simp[]) >>
  disch_then (Q.X_CHOOSE_THEN `cursor` (funpow 3 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC)) >>
  qexists_tac `roots` >> conj_tac >- simp[INTER_SUBSET] >>
  conj_tac
  >- (match_mp_tac (Q.INST [`before_emit` |-> `st`, `after_emit` |-> `next`]
        value_only_write_append_current) >>
      ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
      drule_then (Q.X_CHOOSE_THEN `out` strip_assume_tac) added_insts_emit_op >>
      qpat_assum `!id v. mem_write_ops (mk_inst _ _ _ _) = NONE`
        (qspecl_then [`st.cs_next_id`, `out`] ASSUME_TAC) >>
      asm_simp_tac (srw_ss()) [] >> asm_simp_tac (srw_ss()) [mk_inst_def]) >>
  simp[]
QED

Triviality write_step_mload:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:operand``] write_step) last
    (^value_only_write_invariant P first last func ce reserved)
    (emit_op MLOAD [addr])
    (\v roots st. ^value_only_write_invariant P first last func ce reserved roots st /\
                 ^write_scalar P func (FST roots) v)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  match_mp_tac (full_beta write_step_scalar) >>
  simp[mem_write_ops_def, mk_inst_def, is_pointer_preserving_op_def]
QED

Triviality offset_origin_separated:
  ^write_root_invariant P first last func ce issued reserved st /\
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  emit_op opc [dst; displacement] st = (addr,next) /\ ci_mono next last /\
  tags SUBSET alloca_roots func /\ ^write_scalar P func issued displacement /\
  (!v. dst = Var v ==> ^SEP func tags v) /\ (opc = ADD \/ opc = SUB) ==>
  !v. addr = Var v ==> ^SEP func tags v
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 8 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  mp_tac (full_beta (Q.INST [`before_emit` |-> `st`, `after_emit` |-> `next`,
     `result` |-> `addr`, `operands` |-> `[dst; displacement]`]
     write_root_invariant_emit_nonwrite)) >>
  impl_tac
  >- (conj_tac >- first_assum ACCEPT_TAC >>
      qpat_x_assum `opc = ADD \/ opc = SUB` (DISJ_CASES_THEN SUBST_ALL_TAC) >>
      simp[mk_inst_def, mem_write_ops_def]) >>
  disch_then (Q.X_CHOOSE_THEN `d` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) >>
  qpat_x_assum `addr = Var d` SUBST1_TAC >> simp[] >>
  qx_gen_tac `r` >> strip_tac >> spose_not_then assume_tac >>
  qabbrev_tac `offset_inst = mk_inst st.cs_next_id opc [dst; displacement] [d]` >>
  `!i. MEM i (fn_insts func) /\ MEM d i.inst_outputs ==> i = offset_inst` by
    (rpt strip_tac >> match_mp_tac (Q.INST [`v` |-> `d`] singleton_output_definition) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `r IN alloca_roots func` by metis_tac[SUBSET_DEF] >>
  `d NOTIN alloca_roots func` by
    (simp[alloca_roots_def] >>
     qx_gen_tac `allocation` >> rpt strip_tac >>
     `MEM d allocation.inst_outputs` by fs[inst_output_def, AllCaseEqs()] >>
     qpat_assum `!i. _ ==> i = offset_inst`
       (qspec_then `allocation` mp_tac) >>
     impl_tac >- asm_rewrite_tac[] >>
     disch_then SUBST_ALL_TAC >>
     qpat_x_assum `opc = ADD \/ opc = SUB` (DISJ_CASES_THEN SUBST_ALL_TAC) >>
     fs[Abbr `offset_inst`, mk_inst_def]) >>
  qpat_x_assum `d IN pointer_derived_vars func {r}` mp_tac >>
  simp[pointer_derived_vars_def, SET_TO_LIST_SING] >>
  disch_then (mp_tac o MATCH_MP (SPEC_ALL pointer_use_vars_mem_char)) >>
  PURE_REWRITE_TAC [MEM, OR_CLAUSES] >>
  disch_then (DISJ_CASES_THEN2 ASSUME_TAC (REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC))
  >- fs[] >>
  rename1 `MEM edge blk.bb_instructions` >>
  `MEM edge (fn_insts func)` by metis_tac[mem_fn_insts_intro] >>
  `edge = offset_inst` by
    (qpat_assum `!i. MEM i (fn_insts func) /\ MEM d i.inst_outputs ==> i = offset_inst`
       (qspec_then `edge` match_mp_tac) >> conj_tac >> first_assum ACCEPT_TAC) >>
  `u IN pointer_derived_vars func {r}` by
    (simp_tac (srw_ss()) [pointer_derived_vars_def, SET_TO_LIST_SING] >> first_assum ACCEPT_TAC) >>
  (`dst = Var u \/ displacement = Var u` by fs[Abbr `offset_inst`, mk_inst_def]) >|
  [ALL_TAC,
   `u NOTIN fn_pv P func` by
     (qpat_assum `displacement = Var u` (fn eq =>
        qpat_assum `(?w. displacement = Lit w) \/ _`
          (ACCEPT_TAC o CONJUNCT1 o SIMP_RULE (srw_ss()) [eq]))) >>
   `pointer_derived_vars func {r} SUBSET fn_pv P func` by
     (simp[fn_pv_def] >> irule pointer_derived_vars_mono >>
      simp[FINITE_ptr_roots, ptr_roots_def]) >>
   metis_tac[SUBSET_DEF]] >>
  qpat_assum `!v. dst = Var v ==> _`
    (qspec_then `u` (fn th => qpat_assum `dst = Var u`
      (fn dst_eq => qpat_assum `r IN tags`
        (fn tag => qpat_assum `u IN pointer_derived_vars func {r}`
          (ACCEPT_TAC o MP (NOT_ELIM (MP (Q.SPEC `r` (MP th dst_eq)) tag)))))))
QED

Triviality write_step_address_add:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:operand``] write_step) last
    (\roots st. ^value_only_write_at P first last func ce reserved dst roots st /\
                ^write_scalar P func (FST roots) displacement)
    (emit_op ADD [dst; displacement])
    (\addr. ^value_only_write_at P first last func ce reserved addr)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  conj_tac >- simp[ci_mono_emit_op] >>
  map_every qx_gen_tac [`roots`, `st`, `addr`, `next`] >>
  disch_then (CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) ASSUME_TAC)
    STRIP_ASSUME_TAC) >>
  qpat_assum `_ /\ SND roots SUBSET FST roots /\ _` (assume_tac o CONJUNCT1) >>
  qpat_assum `_ /\ SND roots SUBSET FST roots /\ _` (assume_tac o cj 3) >>
  `!v. addr = Var v ==> ^SEP func (SND roots) v` by
    (CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
     match_mp_tac (full_beta (Q.INST [`issued` |-> `FST (roots:string set # string set)`,
       `tags` |-> `SND (roots:string set # string set)`, `st` |-> `st`, `next` |-> `next`,
       `dst` |-> `dst`, `displacement` |-> `displacement`, `opc` |-> `ADD`]
       offset_origin_separated)) >> asm_rewrite_tac[]) >>
  `?issued'. FST roots SUBSET issued' /\
     ^write_root_invariant P first last func ce issued' reserved next /\
     ^usable_write_operand P func issued' addr` by
    (CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
     Cases_on `?base_name. dst = Var base_name /\ base_name IN fn_pv P func`
     >- (pop_assum (Q.X_CHOOSE_THEN `base_name` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) >>
         mp_tac (full_beta (Q.INST [`issued` |-> `FST (roots:string set # string set)`,
           `before_emit` |-> `st`, `after_emit` |-> `next`, `base_var` |-> `base_name`,
           `offset` |-> `displacement`, `result` |-> `addr`] write_root_invariant_emit_add)) >>
         impl_tac
         >- (conj_tac >- first_assum ACCEPT_TAC >>
             qpat_assum `!v. Var base_name = Var v ==> (_ ==> _) /\ _`
               (qspec_then `base_name` (strip_assume_tac o REWRITE_RULE [])) >>
             asm_simp_tac (srw_ss()) []) >>
         disch_then (Q.X_CHOOSE_THEN `out` (funpow 3 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC)) >>
         qexists_tac `out INSERT FST roots` >> conj_tac >- simp[SUBSET_DEF] >>
         conj_tac >- first_assum ACCEPT_TAC >> asm_simp_tac (srw_ss()) []) >>
     mp_tac (full_beta (Q.INST [`issued` |-> `FST (roots:string set # string set)`,
       `before_emit` |-> `st`, `after_emit` |-> `next`, `opc` |-> `ADD`,
       `operands` |-> `[dst; displacement]`, `result` |-> `addr`] write_root_invariant_emit_scalar)) >>
     impl_tac
     >- (conj_tac >- first_assum ACCEPT_TAC >>
         asm_simp_tac (srw_ss()) [mk_inst_def, mem_write_ops_def] >>
         strip_tac >> qx_gen_tac `u` >>
         disch_then (DISJ_CASES_THEN (SUBST_ALL_TAC o SYM))
         >- (qpat_assum `~(?b. Var u = Var b /\ _)` mp_tac >> simp[]) >>
         qpat_assum `(?w. Var u = Lit w) \/ _`
           (ACCEPT_TAC o CONJUNCT1 o SIMP_RULE (srw_ss()) [])) >>
     disch_then (Q.X_CHOOSE_THEN `out` (funpow 3 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC)) >>
     qexists_tac `FST roots` >> conj_tac >- simp[] >>
     conj_tac >- first_assum ACCEPT_TAC >> asm_simp_tac (srw_ss()) [] >>
     irule (full_beta scalar_one_origin) >> asm_rewrite_tac[]) >>
  rule_assum_tac full_beta >>
  qexists_tac `(issued',SND roots)` >>
  conj_tac >- asm_rewrite_tac[pairTheory.FST, pairTheory.SND, SUBSET_REFL, INTER_SUBSET] >>
  conj_tac
  >- (match_mp_tac (full_beta (Q.INST [`before_emit` |-> `st`] value_only_write_append)) >>
      ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
      drule added_insts_emit_op >> strip_tac >> asm_simp_tac (srw_ss()) [mk_inst_def, mem_write_ops_def]) >>
  asm_rewrite_tac[pairTheory.FST, pairTheory.SND]
QED

Triviality write_step_add_literal:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:operand``] write_step) last
    (^value_only_write_at P first last func ce reserved dst) (emit_op ADD [dst; Lit amount])
    (\addr. ^value_only_write_at P first last func ce reserved addr)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  `!issued. ^write_scalar P func issued (Lit amount)` by simp[] >>
  mp_tac (full_beta (Q.INST [`displacement` |-> `Lit amount`] write_step_address_add)) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (fn step => qpat_assum `!issued. ^write_scalar P func issued (Lit amount)`
    (fn scalar => MATCH_ACCEPT_TAC (REWRITE_RULE [full_beta scalar, AND_CLAUSES] step)))
QED

Triviality write_step_byte_offset:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:operand``] write_step) last
    (^value_only_write_at P first last func ce reserved dst)
    (compile_with_byte_offset dst off)
    (\v. ^value_only_write_at P first last func ce reserved v)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  Cases_on `off` >> PURE_REWRITE_TAC [compile_with_byte_offset_clauses]
  >- (conj_tac >- simp[comp_return_def, ci_mono_refl] >>
      map_every qx_gen_tac [`roots`, `st`, `v`, `next`] >>
      disch_then (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) >>
      qpat_x_assum `comp_return _ st = (v,next)`
        (EVERY o map (SUBST_ALL_TAC o GSYM) o CONJUNCTS o
         PURE_REWRITE_RULE [comp_return_def, pairTheory.PAIR_EQ]) >>
      qexists_tac `roots` >> conj_tac >- simp[SUBSET_REFL, INTER_SUBSET] >>
      first_assum ACCEPT_TAC) >>
  match_mp_tac (full_beta write_step_add_literal) >> asm_rewrite_tac[]
QED

Triviality write_step_store_or_copy:
  ((opc = MSTORE /\ LENGTH args = 1) \/ (opc = MCOPY /\ LENGTH args = 2)) ==>
  ^(inst [alpha |-> ``:unit``] write_step) last
    (^value_only_write_at P first last func ce reserved dst)
    (emit_void opc (dst::args))
    (\u. ^value_only_write_at P first last func ce reserved dst)
Proof
  strip_tac >>
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  match_mp_tac (full_beta (Q.INST [`frame` |->
    `\roots. ^separated_write_operand P func roots dst`]
    write_step_emit_void)) >>
  gvs[] >> rpt gen_tac >> Cases_on `args` >> gvs[mk_inst_def, mem_write_ops_def]
  >- (strip_tac >> gvs[]) >>
  rename1 `LENGTH suffix = 1` >>
  Cases_on `suffix` >> gvs[mk_inst_def, mem_write_ops_def] >> strip_tac >> gvs[]
QED

Triviality write_step_store_or_copy_frame:
  ((opc = MSTORE /\ LENGTH args = 1) \/ (opc = MCOPY /\ LENGTH args = 2)) /\
  (!roots. frame roots ==> ^separated_write_operand P func roots dst) ==>
  ^(inst [alpha |-> ``:unit``] write_step) last
    (\roots st. ^value_only_write_invariant P first last func ce reserved roots st /\ frame roots)
    (emit_void opc (dst::args))
    (\u roots st. ^value_only_write_invariant P first last func ce reserved roots st /\ frame roots)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  match_mp_tac (full_beta write_step_emit_void) >>
  conj_tac >- gvs[] >>
  rpt gen_tac >> Cases_on `args` >> gvs[mk_inst_def, mem_write_ops_def]
  >- (strip_tac >> gvs[] >> metis_tac[]) >>
  rename1 `LENGTH suffix = 1` >>
  Cases_on `suffix` >> gvs[mem_write_ops_def] >> strip_tac >> gvs[] >> metis_tac[]
QED


Triviality usable_write_operand_mono:
  a SUBSET b /\ ^usable_write_operand P func a dst ==>
  ^usable_write_operand P func b dst
Proof
  simp[SUBSET_DEF] >> metis_tac[]
QED

Triviality separated_write_operand_mono:
  ^write_root_invariant P first last func ce (FST roots) reserved st /\
  ^REL roots next_roots /\ SND next_roots SUBSET alloca_roots func /\
  ^separated_write_operand P func roots dst ==>
  ^separated_write_operand P func next_roots dst
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) >>
  conj_tac
  >- (match_mp_tac (full_beta (Q.INST [`a` |-> `FST (roots:string set # string set)`,
         `b` |-> `FST (next_roots:string set # string set)`]
        usable_write_operand_mono)) >> asm_rewrite_tac[]) >>
  qx_gen_tac `v` >> disch_then SUBST_ALL_TAC >>
  match_mp_tac (full_beta (Q.INST [`next` |-> `next_roots`, `st` |-> `st`,
    `ce` |-> `ce`, `first` |-> `first`, `last` |-> `last`, `reserved` |-> `reserved`,
    `P` |-> `P`] write_origin_separated_keep)) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qpat_assum `!d. Var v = Var d ==> (_ ==> _) /\ _`
    (qspec_then `v` (strip_assume_tac o REWRITE_RULE [])) >>
  qpat_assum `!d. Var v = Var d ==> !r. _`
    (qspec_then `v` (assume_tac o REWRITE_RULE [])) >>
  asm_rewrite_tac[]
QED

val cursor_frame = ``\P func data_ptr off_ptr roots.
  ^separated_write_operand P func roots data_ptr /\
  ^separated_write_operand P func roots off_ptr``;

Triviality cursor_frame_mono:
  ^write_root_invariant P first last func ce (FST a) reserved st /\
  ^REL a b /\ SND b SUBSET alloca_roots func /\
  ^cursor_frame P func data_ptr off_ptr a ==>
  ^cursor_frame P func data_ptr off_ptr b
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC
    (funpow 2 (CONJUNCTS_THEN2 STRIP_ASSUME_TAC) (CONJUNCTS_THEN ASSUME_TAC))) >>
  conj_tac >> match_mp_tac (full_beta (Q.INST [`roots` |-> `a`, `next_roots` |-> `b`, `st` |-> `st`,
     `ce` |-> `ce`, `first` |-> `first`, `last` |-> `last`, `reserved` |-> `reserved`]
     separated_write_operand_mono)) >> asm_rewrite_tac[]
QED

val concat_pre = ``\P first last func ce reserved data_ptr off_ptr roots st.
  ^value_only_write_invariant P first last func ce reserved roots st /\
  ^cursor_frame P func data_ptr off_ptr roots``;

Triviality write_step_concat_chunk:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  ((opc = MSTORE /\ LENGTH args = 1) \/ (opc = MCOPY /\ LENGTH args = 2)) ==>
  ^(inst [alpha |-> ``:unit``] write_step) last
    (^concat_pre P first last func ce reserved data_ptr off_ptr)
    (do offset <- emit_op MLOAD [off_ptr];
        dst <- emit_op ADD [data_ptr; offset];
        emit_void opc (dst::args);
        new_offset <- emit_op ADD [offset; delta];
        emit_void MSTORE [off_ptr; new_offset]
     od)
    (\u. ^concat_pre P first last func ce reserved data_ptr off_ptr)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 2 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  qabbrev_tac
    `frame_ok = \issued st. ^value_only_write_invariant P first last func ce reserved issued st` >>
  `!issued st. frame_ok issued st <=>
      ^value_only_write_invariant P first last func ce reserved issued st` by simp[Abbr `frame_ok`] >>
  pop_assum (fn th => PURE_REWRITE_TAC [GSYM (full_beta th)]) >>
  ho_match_mp_tac (full_beta (Q.INST [`post` |->
    `\opnd issued st. frame_ok issued st /\ ^write_scalar P func (FST issued) opnd /\
                     ^cursor_frame P func data_ptr off_ptr issued`]
    (INST_TYPE [alpha |-> ``:operand``, beta |-> ``:unit``] write_step_bind))) >>
  conj_tac
  >- (ho_match_mp_tac (full_beta (Q.INST
        [`frame` |-> `\roots. ^cursor_frame P func data_ptr off_ptr roots`]
        (INST_TYPE [alpha |-> ``:operand``] write_step_keep_precondition))) >>
      conj_tac
      >- (ho_match_mp_tac (full_beta (Q.INST
            [`pre'` |-> `frame_ok`,
             `post'` |-> `\v roots st. frame_ok roots st /\ ^write_scalar P func (FST roots) v`]
            (INST_TYPE [alpha |-> ``:operand``] write_step_consequence))) >>
          conj_tac >- simp[] >> conj_tac >| [ALL_TAC, simp[]] >>
          qunabbrev_tac `frame_ok` >> CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
          match_mp_tac (full_beta write_step_mload) >> simp[]) >>
      conj_tac >- simp[] >>
      qunabbrev_tac `frame_ok` >> CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
      map_every qx_gen_tac [`a`, `st`, `b`, `next`] >>
      disch_then (CONJUNCTS_THEN2 (CONJUNCTS_THEN ASSUME_TAC)
        (CONJUNCTS_THEN2 (assume_tac o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) STRIP_ASSUME_TAC)) >>
      match_mp_tac (full_beta (Q.INST [`a` |-> `a`, `st` |-> `st`, `ce` |-> `ce`,
        `first` |-> `first`, `last` |-> `last`, `reserved` |-> `reserved`] cursor_frame_mono)) >>
      conj_tac >- qpat_assum `_ /\ SND a SUBSET FST a /\ _` (ACCEPT_TAC o CONJUNCT1) >>
      asm_rewrite_tac[]) >>
  qx_gen_tac `offset` >> ho_match_mp_tac (full_beta (Q.INST [`post` |->
    `\opnd roots st. frame_ok roots st /\ ^separated_write_operand P func roots opnd /\
                     ^cursor_frame P func data_ptr off_ptr roots`]
    (INST_TYPE [alpha |-> ``:operand``, beta |-> ``:unit``] write_step_bind))) >>
  conj_tac
  >- (ho_match_mp_tac (full_beta (Q.INST
        [`frame` |-> `\roots. ^cursor_frame P func data_ptr off_ptr roots`]
        (INST_TYPE [alpha |-> ``:operand``] write_step_keep_precondition))) >>
      conj_tac
      >- (ho_match_mp_tac (full_beta (Q.INST
            [`pre'` |-> `\roots st. (frame_ok roots st /\
                    ^separated_write_operand P func roots data_ptr) /\
                    ^write_scalar P func (FST roots) offset`,
             `post'` |-> `\d roots st. frame_ok roots st /\ ^separated_write_operand P func roots d`]
            (INST_TYPE [alpha |-> ``:operand``] write_step_consequence))) >>
          conj_tac >- simp[] >> conj_tac >| [ALL_TAC, simp[]] >>
          qunabbrev_tac `frame_ok` >> CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
          match_mp_tac (full_beta write_step_address_add) >> simp[]) >>
      conj_tac >- simp[] >>
      qunabbrev_tac `frame_ok` >> CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
      map_every qx_gen_tac [`a`, `st`, `b`, `next`] >>
      disch_then (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC)
        (CONJUNCTS_THEN2 (assume_tac o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) STRIP_ASSUME_TAC)) >>
      match_mp_tac (full_beta (Q.INST [`a` |-> `a`, `st` |-> `st`, `ce` |-> `ce`,
        `first` |-> `first`, `last` |-> `last`, `reserved` |-> `reserved`] cursor_frame_mono)) >>
      conj_tac >- qpat_assum `_ /\ SND a SUBSET FST a /\ _` (ACCEPT_TAC o CONJUNCT1) >>
      asm_rewrite_tac[]) >>
  qx_gen_tac `dst` >>
  qunabbrev_tac `frame_ok` >> CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  ho_match_mp_tac (full_beta (Q.INST [`midpost` |->
    `\issued st. ^value_only_write_invariant P first last func ce reserved issued st /\
                 (^separated_write_operand P func issued dst /\
                  ^cursor_frame P func data_ptr off_ptr issued)`]
    (INST_TYPE [alpha |-> ``:unit``, beta |-> ``:unit``] write_step_ignore_bind))) >>
  conj_tac
  >- (match_mp_tac (full_beta (Q.INST
        [`frame` |-> `\issued. ^separated_write_operand P func issued dst /\
                             ^cursor_frame P func data_ptr off_ptr issued`]
        write_step_store_or_copy_frame)) >> simp[]) >>
  ho_match_mp_tac (full_beta (Q.INST [
    `pre'` |-> `\issued st. ^value_only_write_invariant P first last func ce reserved issued st /\
                              ^cursor_frame P func data_ptr off_ptr issued`,
    `post'` |-> `\u issued st. ^value_only_write_invariant P first last func ce reserved issued st /\
                              ^cursor_frame P func data_ptr off_ptr issued`]
    (INST_TYPE [alpha |-> ``:unit``] write_step_consequence))) >>
  conj_tac
  >- (rpt gen_tac >> disch_then (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT2)) >>
      asm_rewrite_tac[]) >>
  conj_tac >| [ALL_TAC, simp[]] >>
  ho_match_mp_tac (full_beta (Q.INST
    [`frame` |-> `\issued. ^cursor_frame P func data_ptr off_ptr issued`]
    (INST_TYPE [alpha |-> ``:operand``, beta |-> ``:unit``] write_step_nonwriting_bind))) >>
  conj_tac >- simp[no_write_or_invoke_emit_rule `ADD`] >>
  gen_tac >> match_mp_tac (full_beta (Q.INST
    [`frame` |-> `\issued. ^cursor_frame P func data_ptr off_ptr issued`]
    write_step_store_or_copy_frame)) >> simp[]
QED


Triviality write_step_concat_chunk_then:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  ((opc = MSTORE /\ LENGTH args = 1) \/ (opc = MCOPY /\ LENGTH args = 2)) /\
  ^(inst [alpha |-> ``:unit``] write_step) last
    (^concat_pre P first last func ce reserved data_ptr off_ptr) tail
    (\u. ^concat_pre P first last func ce reserved data_ptr off_ptr) ==>
  ^(inst [alpha |-> ``:unit``] write_step) last
    (^concat_pre P first last func ce reserved data_ptr off_ptr)
    (do offset <- emit_op MLOAD [off_ptr];
        dst <- emit_op ADD [data_ptr; offset];
        emit_void opc (dst::args);
        new_offset <- emit_op ADD [offset; delta];
        emit_void MSTORE [off_ptr; new_offset];
        tail
     od)
    (\u. ^concat_pre P first last func ce reserved data_ptr off_ptr)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 3 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  mp_tac (full_beta (Q.INST [
    `pre` |-> `^concat_pre P first last func ce reserved data_ptr off_ptr`,
    `midpost` |-> `^concat_pre P first last func ce reserved data_ptr off_ptr`,
    `m` |-> `do offset <- emit_op MLOAD [off_ptr];
                dst <- emit_op ADD [data_ptr; offset];
                emit_void opc (dst::args);
                new_offset <- emit_op ADD [offset; delta];
                emit_void MSTORE [off_ptr; new_offset]
             od`,
    `final` |-> `\u. ^concat_pre P first last func ce reserved data_ptr off_ptr`]
    (INST_TYPE [alpha |-> ``:unit``, beta |-> ``:unit``] write_step_ignore_bind))) >>
  impl_tac
  >- (conj_tac >- (match_mp_tac (full_beta write_step_concat_chunk) >> simp[]) >>
      first_assum ACCEPT_TAC) >>
  REPEAT (CHANGED_TAC (PURE_REWRITE_TAC [comp_ignore_bind_def, comp_bind_assoc] >>
    CONV_TAC (TOP_DEPTH_CONV BETA_CONV))) >> simp[]
QED


Triviality write_step_concat:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  !es infos.
    (!e. MEM e es ==> ^(inst [alpha |-> ``:operand``] write_step) last
        (^concat_pre P first last func ce reserved data_ptr off_ptr)
        (lower_value cfn ce (expr_type e) e)
        (\v. ^concat_pre P first last func ce reserved data_ptr off_ptr)) ==>
    ^(inst [alpha |-> ``:unit``] write_step) last
      (^concat_pre P first last func ce reserved data_ptr off_ptr)
      (compile_concat cfn ce es data_ptr infos off_ptr)
      (\u. ^concat_pre P first last func ce reserved data_ptr off_ptr)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  Induct >- (PURE_REWRITE_TAC [exprLoweringTheory.compile_concat_def] >> gen_tac >> disch_tac >>
    MATCH_ACCEPT_TAC (full_beta (Q.INST [
      `pre` |-> `^concat_pre P first last func ce reserved data_ptr off_ptr`]
      (INST_TYPE [alpha |-> ``:unit``] write_step_return_frame)))) >>
  qx_gen_tac `e` >> Cases_on `infos`
  >- (PURE_ONCE_REWRITE_TAC [exprLoweringTheory.compile_concat_def] >> strip_tac >>
      MATCH_ACCEPT_TAC (full_beta (Q.INST [
        `pre` |-> `^concat_pre P first last func ce reserved data_ptr off_ptr`]
        (INST_TYPE [alpha |-> ``:unit``] write_step_return_frame)))) >>
  PairCases_on `h` >>
  disch_then (fn th =>
    (let
       val at_head = Q.SPEC `e` th
       val in_list = EQT_ELIM (SIMP_CONV (srw_ss()) [] (lhand (concl at_head)))
     in
       assume_tac (MP at_head in_list)
     end) >>
    assume_tac th) >>
  `^(inst [alpha |-> ``:unit``] write_step) last
      (^concat_pre P first last func ce reserved data_ptr off_ptr)
      (compile_concat cfn ce es data_ptr t off_ptr)
      (\u. ^concat_pre P first last func ce reserved data_ptr off_ptr)` by
    (CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
     qpat_assum `!infos:(bool # num) list. _` (qspec_then `t` mp_tac) >>
     impl_tac
     >- (qx_gen_tac `child` >> strip_tac >>
         qpat_assum `!x. MEM x (e::es) ==> _` (qspec_then `child` mp_tac) >>
         impl_tac >- simp[] >> disch_then ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  rule_assum_tac full_beta >>
  Cases_on `h0` >> PURE_ONCE_REWRITE_TAC [exprLoweringTheory.compile_concat_def] >>
  PURE_REWRITE_TAC [COND_CLAUSES] >>
  (ho_match_mp_tac (full_beta (Q.INST [
    `post` |-> `\v. ^concat_pre P first last func ce reserved data_ptr off_ptr`]
    (INST_TYPE [alpha |-> ``:operand``, beta |-> ``:unit``] write_step_bind))) >>
   conj_tac
   >- first_assum ACCEPT_TAC >>
   gen_tac)
  >- (ntac 2 (ho_match_mp_tac (full_beta (Q.INST
        [`frame` |-> `\issued. ^cursor_frame P func data_ptr off_ptr issued`]
        (INST_TYPE [alpha |-> ``:operand``, beta |-> ``:unit``] write_step_nonwriting_bind))) >>
      conj_tac >- simp[no_write_or_invoke_emit_rule `MLOAD`, no_write_or_invoke_emit_rule `ADD`] >>
      gen_tac) >>
      match_mp_tac (full_beta write_step_concat_chunk_then) >>
      ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
      conj_tac >- simp[] >> first_assum ACCEPT_TAC) >>
  match_mp_tac (full_beta write_step_concat_chunk_then) >>
  ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >- simp[] >> first_assum ACCEPT_TAC
QED


Triviality immutable_write_address_scalar:
  fn_ptr_ok P func /\ MEM inst (fn_insts func) /\ inst.inst_opcode = ISTORE /\
  mem_write_ops inst = SOME ops /\ ops.iao_ofst = Var v ==>
  v NOTIN fn_pv P func
Proof
  strip_tac >>
  `inst.inst_opcode <> SETFMP` by simp[] >>
  drule_all fn_ptr_ok_non_setfmp >> strip_tac >>
  qpat_x_assum `mem_write_ops inst = SOME ops` mp_tac >>
  simp[mem_write_ops_def, AllCaseEqs()] >> strip_tac >> gvs[]
QED

Triviality write_root_invariant_append_immutable:
  ^value_only_write_invariant P first last func ce reserved roots before_emit /\
  ci_mono before_emit after_emit /\ ci_mono after_emit last /\ fn_ptr_ok P func /\
  EVERY (\inst. inst.inst_opcode <> INVOKE /\
      (mem_write_ops inst <> NONE ==> inst.inst_opcode = ISTORE))
    (added_insts before_emit after_emit) ==>
  ^value_only_write_invariant P first last func ce reserved roots after_emit
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> disch_then
    (CONJUNCTS_THEN2 (fn th => assume_tac (CONJUNCT1 th) >> assume_tac th)
      (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) >>
  `fn_has_code before_emit after_emit func` by
    (qpat_assum `ci_mono first before_emit /\ _` strip_assume_tac >>
     match_mp_tac (Q.SPECL [`first`, `before_emit`, `after_emit`, `last`, `func`]
       fn_has_code_mid) >> fs[ci_mono_def]) >>
  qpat_assum `EVERY _ (added_insts before_emit after_emit)`
    (assume_tac o BETA_RULE o REWRITE_RULE [EVERY_MEM]) >>
  `!inst ops v. MEM inst (added_insts before_emit after_emit) /\
      mem_write_ops inst = SOME ops /\ ops.iao_ofst = Var v ==> v NOTIN fn_pv P func` by
    (rpt gen_tac >> disch_then STRIP_ASSUME_TAC >>
     `MEM inst (fn_insts func)` by
       (irule added_insts_function_member >>
        qexistsl_tac [`before_emit`, `after_emit`] >> fs[ci_mono_def]) >>
     `mem_write_ops inst <> NONE` by simp[] >>
     match_mp_tac (Q.INST [`inst` |-> `inst`, `ops` |-> `ops`]
       immutable_write_address_scalar) >> asm_simp_tac (srw_ss()) []) >>
  match_mp_tac (full_beta (Q.INST [`before_emit` |-> `before_emit`] value_only_write_append_current)) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac
  >- (match_mp_tac (full_beta (Q.INST [`before_emit` |-> `before_emit`]
        write_root_invariant_append)) >>
      conj_tac >- qpat_assum `_ /\ SND roots SUBSET FST roots /\ _` (ACCEPT_TAC o CONJUNCT1) >>
      asm_rewrite_tac[] >> rpt strip_tac >>
      `v NOTIN fn_pv P func` by metis_tac[] >>
      asm_simp_tac (srw_ss()) [full_beta scalar_one_origin]) >>
  asm_rewrite_tac[EVERY_MEM] >> CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> conj_tac
  >- (qx_gen_tac `i` >> disch_tac >>
      map_every qx_gen_tac [`ops`, `d`, `r`] >> disch_then STRIP_ASSUME_TAC >>
      qpat_assum `!inst ops v. _ ==> v NOTIN fn_pv P func`
        (qspecl_then [`i`, `ops`, `d`] mp_tac) >> asm_rewrite_tac[] >> disch_tac >>
      `r IN alloca_roots func` by
        (qpat_assum `_ /\ SND roots SUBSET FST roots /\ _`
           (assume_tac o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) >> metis_tac[SUBSET_DEF]) >>
      `pointer_derived_vars func {r} SUBSET fn_pv P func` by
        (simp[fn_pv_def] >> irule pointer_derived_vars_mono >>
         simp[FINITE_ptr_roots, ptr_roots_def]) >>
      metis_tac[SUBSET_DEF]) >>
  metis_tac[]
QED

Triviality write_root_invariant_immutable_word_store:
  ^value_only_write_invariant P first last func ce reserved roots before_emit /\
  compile_imm_store_word imm off value before_emit = ((),after_emit) /\
  ci_mono after_emit last /\ fn_ptr_ok P func ==>
  ^value_only_write_invariant P first last func ce reserved roots after_emit
Proof
  BETA_TAC >> disch_then (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) >>
  match_mp_tac (BETA_RULE (Q.INST [`before_emit` |-> `before_emit`]
    write_root_invariant_append_immutable)) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qpat_x_assum `compile_imm_store_word _ _ _ _ = _` mp_tac >>
  Cases_on `imm` >> simp[compile_imm_store_word_def, comp_bind_def]
  >- (strip_tac >> drule added_insts_emit_void >> simp[mk_inst_def, mem_write_ops_def]) >>
  pairarg_tac >> simp[] >> strip_tac >>
  drule_then strip_assume_tac added_insts_emit_op >>
  drule_then strip_assume_tac added_insts_emit_void >>
  simp[] >> conj_tac >- metis_tac[ci_mono_trans] >>
  imp_res_tac (cj 1 (iffLR ci_mono_def)) >>
  drule_all added_insts_append >> simp[mk_inst_def, mem_write_ops_def]
QED

Triviality write_step_ptr_store:
  fn_ptr_ok P func ==>
  ^(inst [alpha |-> ``:unit``] write_step) last
    (\roots st. ^value_only_write_invariant P first last func ce reserved roots st /\
                 ^separated_write_operand P func roots dst)
    (compile_ptr_store is_ctor imm loc dst value)
    (\u roots st. ^value_only_write_invariant P first last func ce reserved roots st /\
                   ^separated_write_operand P func roots dst)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  Cases_on `loc` >> PURE_REWRITE_TAC [compile_ptr_store_def]
  >- (match_mp_tac (full_beta write_step_store_or_copy) >> simp[])
  >~ [`emit_void SSTORE _ _`]
  >- (match_mp_tac (full_beta (Q.INST [`frame` |-> `\roots. ^separated_write_operand P func roots dst`]
        write_step_emit_void)) >> simp[mk_inst_def, mem_write_ops_def])
  >~ [`emit_void TSTORE _ _`]
  >- (match_mp_tac (full_beta (Q.INST [`frame` |-> `\roots. ^separated_write_operand P func roots dst`]
        write_step_emit_void)) >> simp[mk_inst_def, mem_write_ops_def])
  >~ [`emit_void INVALID _ _`]
  >- (match_mp_tac (full_beta (Q.INST [`frame` |-> `\roots. ^separated_write_operand P func roots dst`]
        write_step_emit_void)) >> simp[mk_inst_def, mem_write_ops_def]) >>
  Cases_on `is_ctor` >> PURE_REWRITE_TAC [COND_CLAUSES]
  >- (conj_tac >- simp[ci_mono_compile_imm_store_word] >>
      rpt gen_tac >> disch_then (CONJUNCTS_THEN2
        (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) STRIP_ASSUME_TAC) >>
      qexists_tac `issued` >> conj_tac >- simp[INTER_SUBSET] >>
      conj_tac >| [ALL_TAC, first_assum ACCEPT_TAC] >>
      match_mp_tac (full_beta (Q.INST
        [`before_emit` |-> `st`, `off` |-> `dst`, `imm` |-> `imm`, `value` |-> `value`]
        write_root_invariant_immutable_word_store)) >>
      conj_tac >- first_assum ACCEPT_TAC >>
      Cases_on `v` >> simp[]) >>
  match_mp_tac (full_beta (Q.INST [`frame` |-> `\roots. ^separated_write_operand P func roots dst`]
    write_step_emit_void)) >> simp[mk_inst_def, mem_write_ops_def]
QED

Triviality write_step_copy_memory:
  ^(inst [alpha |-> ``:unit``] write_step) last
    (\roots st. ^value_only_write_invariant P first last func ce reserved roots st /\
                 ^separated_write_operand P func roots dst)
    (compile_copy_memory dst src nbytes)
    (\u roots st. ^value_only_write_invariant P first last func ce reserved roots st /\
                   ^separated_write_operand P func roots dst)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  Cases_on `nbytes` >> PURE_REWRITE_TAC [compile_copy_memory_def]
  >- MATCH_ACCEPT_TAC (full_beta (Q.INST [`pre` |->
    `^value_only_write_at P first last func ce reserved dst`]
    (INST_TYPE [alpha |-> ``:unit``] write_step_return_frame))) >>
  match_mp_tac (full_beta write_step_store_or_copy) >> simp[]
QED

Triviality instruction_suffix_bind:
  ^instruction_suffix_step ok m /\
  (!x. ^(inst [alpha |-> beta] instruction_suffix_step) ok (k x)) ==>
  ^(inst [alpha |-> beta] instruction_suffix_step) ok (comp_bind m k)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >> gen_tac >>
  Cases_on `m st` >> fs[comp_bind_def] >>
  first_x_assum (qspecl_then [`q`, `r`] strip_assume_tac) >>
  `ci_mono st r` by metis_tac[pairTheory.SND] >>
  conj_tac >- metis_tac[ci_mono_trans] >>
  `added_insts st (SND (k q r)) = added_insts st r ++ added_insts r (SND (k q r))` by
    (irule added_insts_append >> fs[ci_mono_def]) >>
  simp[] >> metis_tac[pairTheory.SND]
QED

Triviality write_step_bytestring_copy_length:
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke)
    (compile_bytestring_copy_len src)
Proof
  PURE_REWRITE_TAC [SIMP_RULE (srw_ss()) [compile_bytestring_rounded_len_def, comp_bind_assoc,
                         fragFuelTheory.comp_bind_return] compile_bytestring_copy_len_def] >> CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  ntac 4 (match_mp_tac (full_beta (Q.INST [`ok` |-> `^no_write_or_invoke`] instruction_suffix_bind)) >>
    conj_tac >- simp[no_write_or_invoke_emit_rule `MLOAD`, no_write_or_invoke_emit_rule `NOT`,
                     no_write_or_invoke_emit_rule `ADD`, no_write_or_invoke_emit_rule `AND`] >>
    gen_tac >> BETA_TAC) >>
  simp[no_write_or_invoke_emit_rule `ADD`]
QED

Triviality write_step_store_bytestring:
  ^(inst [alpha |-> ``:unit``] write_step) last
    (^value_only_write_at P first last func ce reserved dst)
    (compile_store_bytestring src dst)
    (\u. ^value_only_write_at P first last func ce reserved dst)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  PURE_REWRITE_TAC [compile_store_bytestring_def] >>
  ho_match_mp_tac (full_beta (Q.INST [`frame` |-> `\roots. ^separated_write_operand P func roots dst`]
    write_step_nonwriting_bind)) >>
  conj_tac >- MATCH_ACCEPT_TAC (full_beta write_step_bytestring_copy_length) >>
  gen_tac >> match_mp_tac (full_beta write_step_store_or_copy) >> simp[]
QED

val write_at = value_only_write_at;

fun write_destination_mono_tac unary_input =
  map_every qx_gen_tac [`a`, `entry`, `b`, `exit`] >>
  disch_then (CONJUNCTS_THEN2 (assume_tac o unary_input)
    (CONJUNCTS_THEN2 (assume_tac o CONJUNCT1 o CONJUNCT2 o CONJUNCT2)
      (CONJUNCTS_THEN ASSUME_TAC))) >>
  match_mp_tac (full_beta (Q.INST [`roots` |-> `a`, `next_roots` |-> `b`,
    `st` |-> `entry`, `first` |-> `first`, `last` |-> `last`,
    `ce` |-> `ce`, `reserved` |-> `reserved`] separated_write_operand_mono)) >>
  asm_rewrite_tac[];

Triviality write_step_typed_member:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  (!d s. ^(inst [alpha |-> ``:unit``] write_step) last
      (^write_at P first last func ce reserved d) (copy d s)
      (\u. ^write_at P first last func ce reserved d)) /\
  ^(inst [alpha |-> ``:unit``] write_step) last
    (^write_at P first last func ce reserved dst) tail
    (\u. ^write_at P first last func ce reserved dst) ==>
  ^(inst [alpha |-> ``:unit``] write_step) last
    (^write_at P first last func ce reserved dst)
    (do d <- compile_with_byte_offset dst dst_off;
        s <- compile_with_byte_offset src src_off;
        copy d s;
        tail
     od)
    (\u. ^write_at P first last func ce reserved dst)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 3 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  `^(inst [alpha |-> ``:unit``] write_step) last
       (^write_at P first last func ce reserved dst)
       (do d <- compile_with_byte_offset dst dst_off;
           s <- compile_with_byte_offset src src_off;
           copy d s
        od)
       (\u. ^write_at P first last func ce reserved dst)` by
    (CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
     ho_match_mp_tac (full_beta (Q.INST [
       `provides` |-> `\d issued. ^separated_write_operand P func issued d`,
       `frame` |-> `\issued. ^separated_write_operand P func issued dst`,
       `invariant` |-> `\issued st. ^value_only_write_invariant P first last func ce reserved issued st`]
       (INST_TYPE [alpha |-> ``:operand``, beta |-> ``:unit``] write_step_bind_restore_frame))) >>
     conj_tac >- (match_mp_tac (full_beta write_step_byte_offset) >> simp[]) >>
     conj_tac >| [ALL_TAC, write_destination_mono_tac CONJUNCT1] >>
     qx_gen_tac `d` >>
     ho_match_mp_tac (full_beta (Q.INST [`frame` |-> `\issued. ^separated_write_operand P func issued d`]
       (INST_TYPE [alpha |-> ``:operand``, beta |-> ``:unit``] write_step_nonwriting_bind))) >>
     conj_tac >- MATCH_ACCEPT_TAC (full_beta no_write_source_byte_offset) >>
     qx_gen_tac `s` >>
     ho_match_mp_tac (full_beta (Q.INST [
       `pre'` |-> `^write_at P first last func ce reserved d`,
       `post'` |-> `\u. ^write_at P first last func ce reserved d`]
       (INST_TYPE [alpha |-> ``:unit``] write_step_consequence))) >>
     conj_tac >- (rpt gen_tac >> disch_then ACCEPT_TAC) >>
     conj_tac >- first_assum (qspecl_then [`d`, `s`] ACCEPT_TAC) >>
     rpt gen_tac >> disch_then (ACCEPT_TAC o CONJUNCT1)) >>
  mp_tac (full_beta (Q.INST [
    `pre` |-> `^write_at P first last func ce reserved dst`,
    `midpost` |-> `^write_at P first last func ce reserved dst`,
    `m` |-> `do d <- compile_with_byte_offset dst dst_off;
                s <- compile_with_byte_offset src src_off;
                copy d s
             od`,
    `final` |-> `\u. ^write_at P first last func ce reserved dst`]
    (INST_TYPE [alpha |-> ``:unit``, beta |-> ``:unit``] write_step_ignore_bind))) >>
  impl_tac >- (rule_assum_tac full_beta >> conj_tac >> first_assum ACCEPT_TAC) >>
  REPEAT (CHANGED_TAC (PURE_REWRITE_TAC [comp_ignore_bind_def, comp_bind_assoc] >>
    CONV_TAC (TOP_DEPTH_CONV BETA_CONV))) >> simp[]
QED


Triviality write_step_indexed_addresses:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:operand # operand``] write_step) last
    (^write_at P first last func ce reserved dst)
    (do src_off <- emit_op MUL [Var counter; Lit src_width];
        dst_off <- emit_op MUL [Var counter; Lit dst_width];
        src_elem <- emit_op ADD [src; src_off];
        dst_elem <- emit_op ADD [dst; dst_off];
        return (dst_elem,src_elem)
     od)
    (\p. ^write_at P first last func ce reserved (FST p))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  ho_match_mp_tac (full_beta (Q.INST [`frame` |-> `\issued. ^separated_write_operand P func issued dst`]
    (INST_TYPE [alpha |-> ``:operand``, beta |-> ``:operand # operand``] write_step_nonwriting_bind))) >>
  conj_tac >- simp[no_write_or_invoke_emit_rule `MUL`] >>
  qx_gen_tac `src_off` >>
  ho_match_mp_tac (full_beta (Q.INST [`post` |->
    `\dst_off issued st. ^value_only_write_invariant P first last func ce reserved issued st /\
        (^write_scalar P func (FST issued) dst_off /\ ^separated_write_operand P func issued dst)`]
    (INST_TYPE [alpha |-> ``:operand``, beta |-> ``:operand # operand``] write_step_bind))) >>
  conj_tac
  >- (ho_match_mp_tac (full_beta (Q.INST [
        `frame` |-> `\issued. ^separated_write_operand P func issued dst`,
        `invariant` |-> `\issued st. ^value_only_write_invariant P first last func ce reserved issued st`,
        `provides` |-> `\v issued. ^write_scalar P func (FST issued) v`]
        (INST_TYPE [alpha |-> ``:operand``] write_step_keep_precondition))) >>
      conj_tac
      >- (ho_match_mp_tac (full_beta (Q.INST [
            `pre'` |-> `\issued st. ^value_only_write_invariant P first last func ce reserved issued st`,
            `post'` |-> `\v issued st. ^value_only_write_invariant P first last func ce reserved issued st /\
                                  ^write_scalar P func (FST issued) v`]
            (INST_TYPE [alpha |-> ``:operand``] write_step_consequence))) >>
          conj_tac >- (rpt gen_tac >> disch_then (ACCEPT_TAC o CONJUNCT1)) >>
          conj_tac >| [ALL_TAC, rpt gen_tac >> disch_then ACCEPT_TAC] >>
          match_mp_tac (full_beta write_step_scalar) >>
          simp[mk_inst_def, mem_write_ops_def, is_pointer_preserving_op_def]) >>
      conj_tac >- (rpt gen_tac >> disch_then (ACCEPT_TAC o CONJUNCT2)) >>
      write_destination_mono_tac (CONJUNCT1 o CONJUNCT1)) >>
  qx_gen_tac `dst_off` >>
  ho_match_mp_tac (full_beta (Q.INST [`frame` |->
    `\issued. ^write_scalar P func (FST issued) dst_off /\ ^separated_write_operand P func issued dst`]
    (INST_TYPE [alpha |-> ``:operand``, beta |-> ``:operand # operand``] write_step_nonwriting_bind))) >>
  conj_tac >- simp[no_write_or_invoke_emit_rule `ADD`] >>
  qx_gen_tac `src_elem` >>
  ho_match_mp_tac (full_beta (Q.INST [`post` |->
    `\d. ^write_at P first last func ce reserved d`]
    (INST_TYPE [alpha |-> ``:operand``, beta |-> ``:operand # operand``] write_step_bind))) >>
  conj_tac
  >- (ho_match_mp_tac (full_beta (Q.INST [
        `pre'` |-> `\issued st. ^write_at P first last func ce reserved dst issued st /\
                                ^write_scalar P func (FST issued) dst_off`,
        `post'` |-> `\d. ^write_at P first last func ce reserved d`]
        (INST_TYPE [alpha |-> ``:operand``] write_step_consequence))) >>
      conj_tac
      >- (rpt gen_tac >> disch_then (fn th =>
            ACCEPT_TAC (CONJ (CONJ (CONJUNCT1 th) (CONJUNCT2 (CONJUNCT2 th)))
              (CONJUNCT1 (CONJUNCT2 th))))) >>
      conj_tac >| [ALL_TAC, rpt gen_tac >> disch_then ACCEPT_TAC] >>
      match_mp_tac (full_beta write_step_address_add) >> simp[]) >>
  qx_gen_tac `dst_elem` >> conj_tac >- simp[comp_return_def, ci_mono_refl] >>
  map_every qx_gen_tac [`issued`, `st`, `result`, `next`] >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) >>
  qpat_x_assum `comp_return _ st = (result,next)`
    (EVERY o map (SUBST_ALL_TAC o GSYM) o CONJUNCTS o
     PURE_REWRITE_RULE [comp_return_def, pairTheory.PAIR_EQ]) >>
  qexists_tac `issued` >> conj_tac >- simp[INTER_SUBSET] >>
  simp_tac bool_ss [pairTheory.FST] >> first_assum ACCEPT_TAC
QED


Triviality write_step_typed_array_item:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  (!d s. ^(inst [alpha |-> ``:unit``] write_step) last
      (^write_at P first last func ce reserved d) (copy d s)
      (\u. ^write_at P first last func ce reserved d)) /\
  ^(inst [alpha |-> ``:unit``] write_step) last
    (^write_at P first last func ce reserved dst) tail
    (\u. ^write_at P first last func ce reserved dst) ==>
  ^(inst [alpha |-> ``:unit``] write_step) last
    (^write_at P first last func ce reserved dst)
    (do src_off <- emit_op MUL [Var counter; Lit src_width];
        dst_off <- emit_op MUL [Var counter; Lit dst_width];
        src_elem <- emit_op ADD [src; src_off];
        dst_elem <- emit_op ADD [dst; dst_off];
        copy dst_elem src_elem;
        tail
     od)
    (\u. ^write_at P first last func ce reserved dst)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 3 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  qabbrev_tac `addresses =
    do src_off <- emit_op MUL [Var counter; Lit src_width];
       dst_off <- emit_op MUL [Var counter; Lit dst_width];
       src_elem <- emit_op ADD [src; src_off];
       dst_elem <- emit_op ADD [dst; dst_off];
       return (dst_elem,src_elem)
    od` >>
  `^(inst [alpha |-> ``:unit``] write_step) last
     (^write_at P first last func ce reserved dst)
     (comp_bind addresses (\p. copy (FST (p:operand # operand)) (SND (p:operand # operand))))
     (\u. ^write_at P first last func ce reserved dst)` by
    (CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
     ho_match_mp_tac (full_beta (Q.INST [
       `provides` |-> `\p issued. ^separated_write_operand P func issued (FST (p:operand # operand))`,
       `frame` |-> `\issued. ^separated_write_operand P func issued dst`,
       `invariant` |-> `\issued st. ^value_only_write_invariant P first last func ce reserved issued st`]
       (INST_TYPE [alpha |-> ``:operand # operand``, beta |-> ``:unit``] write_step_bind_restore_frame))) >>
     conj_tac >- (qunabbrev_tac `addresses` >> match_mp_tac (full_beta write_step_indexed_addresses) >> simp[]) >>
     conj_tac >| [ALL_TAC, write_destination_mono_tac CONJUNCT1] >>
     qx_gen_tac `p` >>
     ho_match_mp_tac (full_beta (Q.INST [
       `pre'` |-> `^write_at P first last func ce reserved (FST (p:operand # operand))`,
       `post'` |-> `\u. ^write_at P first last func ce reserved (FST (p:operand # operand))`]
       (INST_TYPE [alpha |-> ``:unit``] write_step_consequence))) >>
     conj_tac >- (rpt gen_tac >> disch_then ACCEPT_TAC) >>
     conj_tac >- first_assum (qspecl_then [`FST (p:operand # operand)`, `SND (p:operand # operand)`] ACCEPT_TAC) >>
     rpt gen_tac >> disch_then (ACCEPT_TAC o CONJUNCT1)) >>
  mp_tac (full_beta (Q.INST [
    `pre` |-> `^write_at P first last func ce reserved dst`,
    `midpost` |-> `^write_at P first last func ce reserved dst`,
    `m` |-> `comp_bind addresses (\p. copy (FST (p:operand # operand)) (SND (p:operand # operand)))`,
    `final` |-> `\u. ^write_at P first last func ce reserved dst`]
    (INST_TYPE [alpha |-> ``:unit``, beta |-> ``:unit``] write_step_ignore_bind))) >>
  impl_tac >- (rule_assum_tac full_beta >> conj_tac >> first_assum ACCEPT_TAC) >>
  qunabbrev_tac `addresses` >>
  REPEAT (CHANGED_TAC (PURE_REWRITE_TAC [comp_ignore_bind_def, comp_bind_assoc,
      fragFuelTheory.comp_bind_return, pairTheory.FST, pairTheory.SND] >>
    CONV_TAC (TOP_DEPTH_CONV BETA_CONV))) >> simp[]
QED


val write_no_write_bind_tac =
  ho_match_mp_tac (full_beta write_step_nonwriting_bind) >>
  conj_tac >- simp (full_beta no_write_or_invoke_loop_primitives :: mk_inst_def ::
    mem_write_ops_def :: map no_write_or_invoke_emit_rule [`LT`, `ISZERO`, `ADD`]) >>
  gen_tac;

Triviality write_step_typed_array_loop:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  (!d s. ^(inst [alpha |-> ``:unit``] write_step) last
      (^write_at P first last func ce reserved d) (copy d s)
      (\u. ^write_at P first last func ce reserved d)) ==>
  ^(inst [alpha |-> ``:unit``] write_step) last
    (^write_at P first last func ce reserved dst)
    (do cond_lbl <- fresh_label cond_tag;
        body_lbl <- fresh_label body_tag;
        exit_lbl <- fresh_label exit_tag;
        counter <- fresh_var;
        emit_inst ASSIGN [Lit 0w] [counter];
        emit_inst JMP [Label cond_lbl] [];
        new_block cond_lbl;
        lt_op <- emit_op LT [Var counter; count_op];
        done_op <- emit_op ISZERO [lt_op];
        emit_inst JNZ [done_op; Label exit_lbl; Label body_lbl] [];
        new_block body_lbl;
        src_off <- emit_op MUL [Var counter; Lit src_width];
        dst_off <- emit_op MUL [Var counter; Lit dst_width];
        src_elem <- emit_op ADD [src; src_off];
        dst_elem <- emit_op ADD [dst; dst_off];
        copy dst_elem src_elem;
        new_ctr <- emit_op ADD [Var counter; Lit 1w];
        emit_inst ASSIGN [new_ctr] [counter];
        emit_inst JMP [Label cond_lbl] [];
        _ <- new_block exit_lbl;
        return ()
     od)
    (\u. ^write_at P first last func ce reserved dst)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 2 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  PURE_REWRITE_TAC [comp_ignore_bind_def] >> CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  ntac 11 write_no_write_bind_tac >>
  ho_match_mp_tac (full_beta (PURE_REWRITE_RULE [comp_ignore_bind_def] write_step_typed_array_item)) >>
  ntac 3 (conj_tac >- first_assum ACCEPT_TAC) >>
  ntac 4 write_no_write_bind_tac >>
  MATCH_ACCEPT_TAC (full_beta (Q.INST [
    `pre` |-> `^write_at P first last func ce reserved dst`]
    (INST_TYPE [alpha |-> ``:unit``] write_step_return_frame)))
QED


Triviality write_step_add_literal_bind:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  (!d. ^(inst [alpha |-> ``:unit``] write_step) last
      (^write_at P first last func ce reserved d) (k d)
      (\u. ^write_at P first last func ce reserved d)) ==>
  ^(inst [alpha |-> ``:unit``] write_step) last
    (^write_at P first last func ce reserved dst)
    (comp_bind (emit_op ADD [dst; Lit off]) k)
    (\u. ^write_at P first last func ce reserved dst)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 2 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  ho_match_mp_tac (full_beta (Q.INST [
    `provides` |-> `\d issued. ^separated_write_operand P func issued d`,
    `frame` |-> `\issued. ^separated_write_operand P func issued dst`,
    `invariant` |-> `\issued st. ^value_only_write_invariant P first last func ce reserved issued st`]
    (INST_TYPE [alpha |-> ``:operand``, beta |-> ``:unit``] write_step_bind_restore_frame))) >>
  conj_tac >- (match_mp_tac (full_beta write_step_add_literal) >> simp[]) >>
  conj_tac >| [ALL_TAC, write_destination_mono_tac CONJUNCT1] >>
  qx_gen_tac `d` >>
  ho_match_mp_tac (full_beta (Q.INST [
    `pre'` |-> `^write_at P first last func ce reserved d`,
    `post'` |-> `\u. ^write_at P first last func ce reserved d`]
    (INST_TYPE [alpha |-> ``:unit``] write_step_consequence))) >>
  conj_tac >- (rpt gen_tac >> disch_then ACCEPT_TAC) >>
  conj_tac >- first_assum (qspec_then `d` ACCEPT_TAC) >>
  rpt gen_tac >> disch_then (ACCEPT_TAC o CONJUNCT1)
QED

Triviality write_step_store_word_bind:
  ^(inst [alpha |-> ``:unit``] write_step) last
    (^write_at P first last func ce reserved dst) tail
    (\u. ^write_at P first last func ce reserved dst) ==>
  ^(inst [alpha |-> ``:unit``] write_step) last
    (^write_at P first last func ce reserved dst)
    (comp_ignore_bind (emit_void MSTORE [dst; value]) tail)
    (\u. ^write_at P first last func ce reserved dst)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> disch_tac >>
  ho_match_mp_tac (full_beta (Q.INST [
    `midpost` |-> `^write_at P first last func ce reserved dst`]
    (INST_TYPE [alpha |-> ``:unit``, beta |-> ``:unit``] write_step_ignore_bind))) >>
  conj_tac >- (match_mp_tac (full_beta write_step_store_or_copy) >> simp[]) >>
  first_assum ACCEPT_TAC
QED


fun write_action concl =
  let
    val (_, mono) = dest_forall (lhand concl)
  in rator (rand (rand mono)) end;

fun write_action_cases_tac (goal as (_, concl)) =
  let val action = write_action concl in
    if is_cond action then (IF_CASES_TAC >> PURE_ASM_REWRITE_TAC [COND_CLAUSES]) goal
    else
      let val (_, scrutinee, _) = TypeBase.dest_case action in
        (Cases_on `^scrutinee` >>
         PURE_REWRITE_TAC [TypeBase.case_def_of (type_of scrutinee)]) goal
      end
  end handle HOL_ERR _ => NO_TAC goal;

fun introduce_write_step_tac (goal as (_, concl)) =
  if is_forall concl then gen_tac goal
  else if is_imp concl then
    disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) goal
  else NO_TAC goal;

fun close_write_tac tac goal ctxt =
  case tac goal ctxt of
    solved as ([], _) => solved
  | _ => NO_TAC goal ctxt;

fun guarded_write_step_tac th (goal as (_, target)) =
  let
    val (_, result) = dest_imp (snd (strip_forall (concl th)))
    val head = fst o strip_comb o write_action
  in
    if aconv (head result) (head target) then
      close_write_tac (MATCH_MP_TAC th >>
        RULE_ASSUM_TAC (SIMP_RULE bool_ss [DE_MORGAN_THM, NOT_CLAUSES]) >>
        ASM_SIMP_TAC (srw_ss()) []) goal
    else NO_TAC goal
  end handle HOL_ERR _ => NO_TAC goal;

Triviality no_write_emit_void:
  (!id. mem_write_ops (mk_inst id opc ops []) = NONE) ==>
  ^(inst [alpha |-> ``:unit``] no_write_step) (emit_void opc ops)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >> gen_tac >>
  Cases_on `emit_void opc ops st` >>
  drule_then strip_assume_tac added_insts_emit_void >> simp[]
QED

val no_write_bind = full_beta (Q.INST [`ok` |-> `\i. mem_write_ops i = NONE`]
  instruction_suffix_bind);

fun no_write_emit_rule opc =
    let val emit = full_beta (SPEC_ALL (Q.SPEC opc (cj 1 no_write_primitives))) in
      MP emit (EQT_ELIM (SIMP_CONV (srw_ss()) [mk_inst_def, mem_write_ops_def] (lhand (concl emit))))
    end;

Triviality no_write_or_invoke_ptr_load:
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke)
    (compile_ptr_load ctor imm loc src)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  Cases_on `loc` >> PURE_REWRITE_TAC [compile_ptr_load_def, compile_imm_load_word_def] >>
  all_tac >~ [`if ctor then _ else _`] >-
    (Cases_on `ctor` >> Cases_on `imm` >>
     PURE_REWRITE_TAC [COND_CLAUSES, optionTheory.option_case_def] >> BETA_TAC >>
     simp (map no_write_or_invoke_emit_rule [`ILOAD`, `DLOAD`]) >>
     match_mp_tac (full_beta instruction_suffix_bind) >>
     simp (map no_write_or_invoke_emit_rule [`ADD`, `ILOAD`])) >>
  simp (map no_write_or_invoke_emit_rule [`MLOAD`, `SLOAD`, `TLOAD`, `CALLDATALOAD`])
QED

Triviality instruction_suffix_no_write:
  ^instruction_suffix_step (^no_write_or_invoke) m ==> ^no_write_step m
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  simp_tac bool_ss [EVERY_MEM] >> metis_tac[]
QED

fun no_write_suffix_rule th = MATCH_MP (full_beta instruction_suffix_no_write) (full_beta th);

val no_write_ptr_load = no_write_suffix_rule no_write_or_invoke_ptr_load;

Triviality write_step_readonly_suffix_frame:
  ^instruction_suffix_step (^no_write_or_invoke) m ==>
  ^value_only_write_step last
    (\roots st. ^value_only_write_invariant P first last func ce reserved roots st /\ frame (FST roots))
    m (\v roots st. ^value_only_write_invariant P first last func ce reserved roots st /\ frame (FST roots))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  MATCH_ACCEPT_TAC (full_beta (Q.INST [`frame` |-> `\roots. one_set_frame (FST roots)`]
    write_step_nonwriting))
QED

val write_step_readonly_suffix = REWRITE_RULE [combinTheory.K_THM, AND_CLAUSES]
  (full_beta (Q.INST [`frame` |-> `K T`] write_step_readonly_suffix_frame));

val prove_nonwrite_tac =
  close_write_tac (simp ([full_beta no_write_primitives, full_beta no_write_emit_void,
    full_beta no_write_ptr_load, full_beta no_write_or_invoke_loop_primitives,
    full_beta no_write_or_invoke_emit_void, full_beta no_write_or_invoke_ptr_load,
    mk_inst_def, mem_write_ops_def] @
    map no_write_or_invoke_emit_rule [`ADD`, `EQ`, `MLOAD`, `GT`, `LT`, `ISZERO`, `MUL`]));

val write_at_return_tac = MATCH_ACCEPT_TAC (full_beta (Q.INST [
  `pre` |-> `^write_at P first last func ce reserved dst`]
  (INST_TYPE [alpha |-> ``:unit``] write_step_return_frame)));

val typed_write_step_tac =
  FIRST [
    FIRST_ASSUM MATCH_ACCEPT_TAC,
    FIRST_ASSUM guarded_write_step_tac,
    write_action_cases_tac,
    write_at_return_tac,
    close_write_tac (match_mp_tac (full_beta write_step_store_or_copy) >> simp[]),
    (match_mp_tac (full_beta (Q.INST [
       `frame` |-> `\issued. ^separated_write_operand P func issued dst`]
       write_step_nonwriting)) >>
     prove_nonwrite_tac),
    (ho_match_mp_tac (full_beta write_step_store_word_bind)),
    (ho_match_mp_tac (full_beta write_step_add_literal_bind) >>
       ntac 2 (conj_tac >- first_assum ACCEPT_TAC)),
    FIRST (map (MATCH_ACCEPT_TAC o full_beta)
       [write_step_copy_memory, write_step_store_bytestring]),
    (ho_match_mp_tac (full_beta write_step_typed_member) >>
       ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >> conj_tac),
    (ho_match_mp_tac (full_beta
       (PURE_REWRITE_RULE [comp_ignore_bind_def] write_step_typed_member)) >>
       ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >> conj_tac),
    (ho_match_mp_tac (full_beta write_step_typed_array_loop) >>
       ntac 2 (conj_tac >- first_assum ACCEPT_TAC)),
    (ho_match_mp_tac (full_beta
       (PURE_REWRITE_RULE [comp_ignore_bind_def] write_step_typed_array_loop)) >>
       ntac 2 (conj_tac >- first_assum ACCEPT_TAC)),
    (CHANGED_TAC (PURE_REWRITE_TAC [LET_THM, pairTheory.UNCURRY_DEF,
      compile_copy_memory_dynamic_def] >> CONV_TAC (TOP_DEPTH_CONV BETA_CONV))),
    (ho_match_mp_tac (full_beta (PURE_REWRITE_RULE [comp_ignore_bind_def] write_step_store_word_bind))),
    (ho_match_mp_tac (full_beta write_step_nonwriting_bind) >>
       conj_tac >- prove_nonwrite_tac >> gen_tac),
    (CHANGED_TAC (PURE_REWRITE_TAC [comp_ignore_bind_def] >> CONV_TAC (TOP_DEPTH_CONV BETA_CONV))),
    introduce_write_step_tac];

val typed_write_dispatch_tac =
  rpt (FIRST [MATCH_ACCEPT_TAC (full_beta write_step_copy_memory),
    FIRST_ASSUM guarded_write_step_tac,
    write_action_cases_tac,
    CHANGED_TAC (PURE_REWRITE_TAC [LET_THM] >> BETA_TAC)]);

Triviality write_step_typed_memory:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  (!cenv dst dt src sty.
    ^(inst [alpha |-> ``:unit``] write_step) last
      (^write_at P first last func ce reserved dst)
      (compile_store_memory_typed cenv dst dt src sty)
      (\u. ^write_at P first last func ce reserved dst)) /\
  (!cenv dst src dts sts doff soff.
    ^(inst [alpha |-> ``:unit``] write_step) last
      (^write_at P first last func ce reserved dst)
      (compile_typed_copy_fields cenv dst src dts sts doff soff)
      (\u. ^write_at P first last func ce reserved dst)) /\
  (!cenv dst dt src sty n.
    ^(inst [alpha |-> ``:unit``] write_step) last
      (^write_at P first last func ce reserved dst)
      (compile_copy_sarray_typed cenv dst dt src sty n)
      (\u. ^write_at P first last func ce reserved dst)) /\
  (!cenv dst dt cap src sty.
    ^(inst [alpha |-> ``:unit``] write_step) last
      (^write_at P first last func ce reserved dst)
      (compile_copy_dynarray_typed cenv dst dt cap src sty)
      (\u. ^write_at P first last func ce reserved dst)) /\
  (!cenv dst src dfs sfs doff soff.
    ^(inst [alpha |-> ``:unit``] write_step) last
      (^write_at P first last func ce reserved dst)
      (compile_struct_typed_copy cenv dst src dfs sfs doff soff)
      (\u. ^write_at P first last func ce reserved dst))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  ho_match_mp_tac compile_store_memory_typed_ind >> rpt conj_tac >>
  REPEAT introduce_write_step_tac >>
  PURE_ONCE_REWRITE_TAC [compile_store_memory_typed_def] >~
    [`fresh_label "typed_dyn_cond"`]
  >- (PURE_REWRITE_TAC [LET_THM, comp_ignore_bind_def, compile_copy_memory_dynamic_def] >>
      CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
      ntac 4 (ho_match_mp_tac (full_beta write_step_nonwriting_bind) >>
        conj_tac >- prove_nonwrite_tac >> gen_tac) >>
      ho_match_mp_tac (full_beta (PURE_REWRITE_RULE [comp_ignore_bind_def]
        write_step_store_word_bind)) >>
      ho_match_mp_tac (full_beta write_step_nonwriting_bind) >>
      conj_tac >- prove_nonwrite_tac >> gen_tac >>
      ho_match_mp_tac (full_beta write_step_add_literal_bind) >>
      ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
      gen_tac >> write_action_cases_tac
      >- REPEAT typed_write_step_tac >>
      REPEAT typed_write_step_tac) >~
    [`fresh_label "typed_sa_cond"`]
  >- (PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >> write_action_cases_tac
      >- REPEAT typed_write_step_tac >>
      REPEAT typed_write_step_tac) >~
    [`is_word_type _`]
  >- (write_action_cases_tac
      >- REPEAT typed_write_step_tac >>
      write_action_cases_tac
      >- REPEAT typed_write_step_tac >>
      write_action_cases_tac
      >- REPEAT typed_write_step_tac >>
      Cases_on `sty` >>
      PURE_REWRITE_TAC [pairTheory.pair_case_thm] >> BETA_TAC >>
      PURE_REWRITE_TAC [TypeBase.case_def_of ``:type``] >> BETA_TAC
      >- MATCH_ACCEPT_TAC (full_beta write_step_copy_memory)
      >- typed_write_dispatch_tac
      >- typed_write_dispatch_tac
      >- typed_write_dispatch_tac >>
      MATCH_ACCEPT_TAC (full_beta write_step_copy_memory)) >>
  REPEAT typed_write_step_tac >>
  pairarg_tac >>
  pop_assum (fn th => assume_tac th >> PURE_REWRITE_TAC [th, pairTheory.UNCURRY_DEF]) >>
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  REPEAT typed_write_step_tac
QED


Triviality write_step_store_memory:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:unit``] write_step) last
    (^write_at P first last func ce reserved dst)
    (compile_store_memory cenv src dst dt sty)
    (\u. ^write_at P first last func ce reserved dst)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [compile_store_memory_def] >>
  REPEAT write_action_cases_tac >>
  (FIRST (map (MATCH_ACCEPT_TAC o full_beta)
     [write_step_copy_memory, write_step_store_bytestring]) ORELSE
   close_write_tac (match_mp_tac (full_beta write_step_store_or_copy) >> simp[]) ORELSE
   (mp_tac (full_beta write_step_typed_memory) >>
    impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
    disch_then (MATCH_ACCEPT_TAC o CONJUNCT1)))
QED

Triviality write_alloc_buffer_origin:
  ^write_root_invariant P first last func ce issued reserved st /\
  compile_alloc_buffer n st = (buf,next) /\ ci_mono next last /\
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ?v. buf.buf_operand = Var v /\ v IN alloca_roots func /\ v NOTIN issued /\
      (!r. v IN pointer_derived_vars func {r} ==> r = v)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) >>
  drule added_insts_allocate >> strip_tac >>
  rename1 `buf.buf_operand = Var v` >>
  qabbrev_tac `alloc = mk_inst st.cs_next_id ALLOCA [Lit (n2w n)] [v]` >>
  qpat_assum `ci_mono first st /\ _` strip_assume_tac >>
  `MEM alloc (added_insts st last)` by
    (mp_tac (Q.INST [`a` |-> `st`, `b` |-> `next`, `c` |-> `last`]
       added_insts_append) >> fs[ci_mono_def] >> simp[]) >>
  `MEM alloc (fn_insts func)` by
    (irule added_insts_function_member >> qexistsl_tac [`st`, `last`] >>
     fs[ci_mono_def] >> metis_tac[fn_has_code_split]) >>
  `FILTER (\i. MEM v i.inst_outputs) (fn_insts func) = [alloc]` by
    (qpat_assum `!i v. MEM i (fn_insts func) /\ _ ==> _`
       (qspecl_then [`alloc`, `v`] mp_tac) >> simp[Abbr `alloc`, mk_inst_def]) >>
  `!i. MEM i (fn_insts func) /\ MEM v i.inst_outputs ==> i = alloc` by
    (rpt strip_tac >> match_mp_tac (Q.INST [`v` |-> `v`] singleton_output_definition) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qexists_tac `v` >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac
  >- (simp[alloca_roots_def] >> qexists_tac `alloc` >>
      conj_tac >- first_assum ACCEPT_TAC >>
      simp[Abbr `alloc`, mk_inst_def, inst_output_def]) >>
  conj_tac
  >- (strip_tac >> qpat_assum `!w. w IN issued ==> _` (qspec_then `v` mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (CONJUNCTS_THEN2 kall_tac (CONJUNCTS_THEN2 STRIP_ASSUME_TAC kall_tac)) >>
      rename1 `inst_output prior = SOME v` >>
      `MEM v prior.inst_outputs` by fs[inst_output_def, AllCaseEqs()] >>
      `prior = alloc` by metis_tac[] >>
      metis_tac[added_insts_before_not_after]) >>
  rpt strip_tac >> irule nonpreserving_output_origin >>
  map_every qexists_tac [`func`, `alloc`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- simp[Abbr `alloc`, mk_inst_def, is_pointer_preserving_op_def] >>
  first_assum ACCEPT_TAC
QED

Triviality write_step_alloc_buffer_roots:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:buffer``] value_only_write_step) last
    (^value_only_write_invariant P first last func ce reserved) (compile_alloc_buffer n)
    (\buf. ^value_only_write_at P first last func ce reserved buf.buf_operand)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  conj_tac >- simp[ci_mono_compile_alloc_buffer] >>
  map_every qx_gen_tac [`roots`, `st`, `buf`, `next`] >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) >>
  qpat_assum `_ /\ SND roots SUBSET FST roots /\ _` (assume_tac o CONJUNCT1) >>
  mp_tac (full_beta (Q.INST [`issued` |-> `FST (roots:string set # string set)`] write_alloc_buffer_origin)) >>
  impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >> asm_rewrite_tac[]) >>
  disch_then (Q.X_CHOOSE_THEN `v` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) >>
  mp_tac (full_beta (Q.INST [`issued` |-> `FST (roots:string set # string set)`, `before_emit` |-> `st`,
      `after_emit` |-> `next`, `sz` |-> `n`] write_root_invariant_alloc_buffer)) >>
  impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >> asm_rewrite_tac[]) >>
  disch_then (Q.X_CHOOSE_THEN `w` (funpow 3 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC)) >>
  `w = v` by metis_tac[venomStateTheory.operand_11] >>
  qpat_x_assum `w = v` SUBST_ALL_TAC >>
  qexists_tac `(v INSERT FST roots,SND roots)` >>
  conj_tac >- simp[pairTheory.FST, pairTheory.SND, SUBSET_DEF, IN_INTER] >>
  conj_tac
  >- (match_mp_tac (full_beta (Q.INST [`before_emit` |-> `st`] value_only_write_append)) >>
      conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >- first_assum ACCEPT_TAC >>
      drule added_insts_allocate >> strip_tac >>
      asm_simp_tac (srw_ss()) [mk_inst_def, mem_write_ops_def, SUBSET_INSERT]) >>
  qpat_x_assum `buf.buf_operand = Var v` SUBST1_TAC >>
  qpat_assum `_ /\ SND roots SUBSET FST roots /\ _` (assume_tac o CONJUNCT1 o CONJUNCT2) >>
  simp[pairTheory.FST, pairTheory.SND] >> metis_tac[SUBSET_DEF]
QED

val write_step_alloc_buffer = write_step_alloc_buffer_roots;

Triviality write_step_emit_void_at_roots:
  opc <> INVOKE /\
  (!id ops. mem_write_ops (mk_inst id opc operands []) = SOME ops ==>
            ops.iao_ofst = dst) ==>
  ^(inst [alpha |-> ``:unit``] value_only_write_step) last
    (^value_only_write_at P first last func ce reserved dst) (emit_void opc operands)
    (\u. ^value_only_write_at P first last func ce reserved dst)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  match_mp_tac (full_beta (Q.INST [
    `frame` |-> `\roots. ^separated_write_operand P func roots dst`] write_step_emit_void)) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> strip_tac >>
  first_x_assum (qspecl_then [`id`, `ops`] drule) >> strip_tac >>
  fs[]
QED

Triviality write_step_mul_roots:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:operand``] value_only_write_step) last
    (^value_only_write_invariant P first last func ce reserved) (emit_op MUL ops)
    (\v roots st. ^value_only_write_invariant P first last func ce reserved roots st /\
                  ^write_scalar P func (FST roots) v)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  match_mp_tac (full_beta write_step_scalar) >>
  simp[is_pointer_preserving_op_def, mk_inst_def, mem_write_ops_def]
QED

Triviality writes_before_fresh_root:
  ^write_root_invariant P first last func ce issued reserved st /\
  root IN alloca_roots func /\ root NOTIN issued ==>
  (!v. (v IN fn_pv P func ==> v IN issued) ==>
       v NOTIN pointer_derived_vars func {root})
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) >>
  `pointer_derived_vars func {root} SUBSET fn_pv P func` by
    (simp[fn_pv_def] >> irule pointer_derived_vars_mono >>
     simp[FINITE_ptr_roots, ptr_roots_def]) >>
  gen_tac >> strip_tac >> strip_tac >>
  `(v:string) IN issued` by metis_tac[SUBSET_DEF] >>
  `root IN issued` suffices_by asm_rewrite_tac[] >>
  match_mp_tac (full_beta (Q.INST [`issued` |-> `issued`, `ce` |-> `ce`,
    `P` |-> `P`, `first` |-> `first`, `last` |-> `last`, `st` |-> `st`,
    `reserved` |-> `reserved`, `func` |-> `func`, `v` |-> `v`] issued_alloca_root)) >>
  asm_rewrite_tac[]
QED

val tagged_write_buffer = ``\buf roots st.
  ^value_only_write_invariant P first last func ce reserved roots st /\
  ?v. buf.buf_operand = Var v /\ v IN SND roots``;

Triviality write_step_alloc_tagged_buffer:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:buffer``] value_only_write_step) last
    (^value_only_write_invariant P first last func ce reserved) (compile_alloc_buffer n)
    (^tagged_write_buffer)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  conj_tac >- simp[ci_mono_compile_alloc_buffer] >>
  map_every qx_gen_tac [`roots`, `st`, `buf`, `next`] >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) >>
  qpat_assum `_ /\ SND roots SUBSET FST roots /\ _` (assume_tac o CONJUNCT1) >>
  mp_tac (full_beta (Q.INST [`issued` |-> `FST (roots:string set # string set)`] write_alloc_buffer_origin)) >>
  impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >> asm_rewrite_tac[]) >>
  disch_then (Q.X_CHOOSE_THEN `r` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) >>
  mp_tac (full_beta (Q.INST [`issued` |-> `FST (roots:string set # string set)`, `before_emit` |-> `st`,
      `after_emit` |-> `next`, `sz` |-> `n`] write_root_invariant_alloc_buffer)) >>
  impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >> asm_rewrite_tac[]) >>
  disch_then (Q.X_CHOOSE_THEN `w` (funpow 3 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC)) >>
  `w = r` by metis_tac[venomStateTheory.operand_11] >>
  qpat_x_assum `w = r` SUBST_ALL_TAC >>
  `!v. (v IN fn_pv P func ==> v IN FST roots) ==>
       v NOTIN pointer_derived_vars func {r}` by
    (mp_tac (full_beta (Q.INST [`issued` |-> `FST (roots:string set # string set)`,
       `root` |-> `r`] writes_before_fresh_root)) >>
     impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >> asm_rewrite_tac[]) >>
     disch_then ACCEPT_TAC) >>
  qexists_tac `(r INSERT FST roots,r INSERT SND roots)` >>
  conj_tac >- (simp[SUBSET_DEF, IN_INTER] >> metis_tac[]) >>
  PURE_REWRITE_TAC [pairTheory.FST, pairTheory.SND] >>
  conj_tac >| [ALL_TAC, qexists_tac `r` >> asm_rewrite_tac[IN_INSERT]] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qpat_assum `_ /\ SND roots SUBSET FST roots /\ _`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  drule added_insts_allocate >> strip_tac >>
  `added_insts first next = added_insts first st ++ added_insts st next` by
    fs[ci_mono_def, added_insts_append] >>
  pop_assum (fn th => PURE_REWRITE_TAC [th, EVERY_APPEND]) >>
  qpat_assum `added_insts st next = [_]` (fn th => PURE_REWRITE_TAC [th]) >>
  `!id ops outs. mem_write_ops (mk_inst id ALLOCA ops outs) = NONE` by
    simp[mk_inst_def, mem_write_ops_def] >>
  pop_assum (fn th => asm_simp_tac (srw_ss())
    [th, REWRITE_RULE [mk_inst_def] th, SUBSET_INSERT, mk_inst_def]) >>
  conj_tac >- (irule SUBSET_TRANS >> qexists_tac `FST (roots:string set # string set)` >>
      asm_rewrite_tac[] >> simp[SUBSET_DEF]) >>
  `r IN ptr_roots P func` by asm_simp_tac (srw_ss()) [ptr_roots_def] >>
  qpat_assum `ci_mono first st /\ _` STRIP_ASSUME_TAC >>
  rpt conj_tac
  >- (map_every qx_gen_tac [`key`, `v`, `sz`] >> disch_tac >>
      qpat_assum `!key opnd sz. FLOOKUP ce.ce_vars key = _ ==> _`
        (drule o Q.SPECL [`key`, `Var v`, `sz`]) >>
      PURE_REWRITE_TAC [TypeBase.case_def_of ``:operand``] >>
      qpat_assum `!key v sz. FLOOKUP ce.ce_vars key = SOME (PtrVar (Var v) sz) ==> _`
        (drule o Q.SPECL [`key`, `v`, `sz`]) >>
      qpat_assum `!v. (v IN fn_pv P func ==> v IN FST roots) ==> _` (qspec_then `v` mp_tac) >>
      qpat_assum `r IN ptr_roots P func` mp_tac >> POP_ASSUM_LIST kall_tac >> metis_tac[])
  >- (map_every qx_gen_tac [`v`, `sz`] >> disch_tac >>
      qpat_assum `!loc. ce.ce_return_buf = SOME loc ==> _`
        (drule o Q.SPEC `PtrVar (Var v) sz`) >>
      simp_tac (srw_ss()) [] >>
      qpat_assum `!v sz. ce.ce_return_buf = SOME (PtrVar (Var v) sz) ==> _`
        (drule o Q.SPECL [`v`, `sz`]) >>
      qpat_assum `!v. (v IN fn_pv P func ==> v IN FST roots) ==> _` (qspec_then `v` mp_tac) >>
      qpat_assum `r IN ptr_roots P func` mp_tac >> POP_ASSUM_LIST kall_tac >> metis_tac[])
  >- (simp_tac (srw_ss()) [EVERY_MEM] >> rpt strip_tac >>
      rename1 `d IN pointer_derived_vars func {root}`
      >- (qpat_x_assum `root = r` SUBST_ALL_TAC >>
          `d IN fn_pv P func ==> d IN FST roots` by
            (qpat_assum `!inst ops v. MEM inst (added_insts first st) /\ _ ==> _`
               (drule_all_then (ACCEPT_TAC o CONJUNCT1) o Q.SPECL [`inst`, `ops`, `d`])) >>
          qpat_assum `!v. (v IN fn_pv P func ==> v IN FST roots) ==> _`
            (qspec_then `d` (drule_then mp_tac)) >>
          qpat_assum `d IN pointer_derived_vars func {r}` mp_tac >>
          POP_ASSUM_LIST kall_tac >> simp[]) >>
      qpat_assum `EVERY (\i. !ops d root. mem_write_ops i = SOME ops /\ _ ==> _) _`
        (mp_tac o full_beta o Q.SPEC `inst` o REWRITE_RULE [EVERY_MEM]) >>
      asm_rewrite_tac[] >> disch_then (qspecl_then [`ops`, `d`, `root`] mp_tac) >>
      asm_rewrite_tac[]) >>
  simp_tac (srw_ss()) [EVERY_MEM] >> rpt strip_tac >>
  qpat_assum `EVERY (\i. !label args. i.inst_opcode = INVOKE /\ _ ==> _) _`
    (mp_tac o full_beta o Q.SPEC `inst` o REWRITE_RULE [EVERY_MEM]) >>
  asm_rewrite_tac[] >> disch_then (qspecl_then [`label`, `args`] mp_tac) >>
  asm_rewrite_tac[] >> disch_then (Q.X_CHOOSE_THEN `tag` (Q.X_CHOOSE_THEN `rest` STRIP_ASSUME_TAC)) >>
  map_every qexists_tac [`tag`, `rest`] >> asm_rewrite_tac[]
QED

Triviality write_step_literal_alloca:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:operand``] write_step) last
    (^value_only_write_invariant P first last func ce reserved)
    (emit_op ALLOCA [Lit (n2w nbytes)])
    (\ptr. ^value_only_write_at P first last func ce reserved ptr)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  `emit_op ALLOCA [Lit (n2w nbytes)] =
    comp_bind (compile_alloc_buffer nbytes) (\buf. comp_return buf.buf_operand)` by
    (simp[compile_alloc_buffer_def, comp_bind_def, comp_return_def, FUN_EQ_THM] >>
     gen_tac >> Cases_on `emit_op ALLOCA [Lit (n2w nbytes)] x` >> simp[]) >>
  pop_assum SUBST1_TAC >>
  ho_match_mp_tac (full_beta (Q.INST [
    `post` |-> `\buf. ^value_only_write_at P first last func ce reserved buf.buf_operand`]
    (INST_TYPE [alpha |-> ``:buffer``, beta |-> ``:operand``] write_step_bind))) >>
  conj_tac >- (match_mp_tac (full_beta write_step_alloc_buffer) >> asm_rewrite_tac[]) >>
  gen_tac >> conj_tac >- simp[comp_return_def, ci_mono_refl] >>
  map_every qx_gen_tac [`roots`, `st`, `v`, `next`] >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) >>
  qpat_x_assum `comp_return _ _ = _`
    (EVERY o map (SUBST_ALL_TAC o GSYM) o CONJUNCTS o
      PURE_REWRITE_RULE [comp_return_def, pairTheory.PAIR_EQ]) >>
  qexists_tac `roots` >> conj_tac >- simp[INTER_SUBSET] >>
  first_assum ACCEPT_TAC
QED

Triviality write_step_keep_destination_frame:
  (!roots st. pre roots st ==> ^value_only_write_invariant P first last func ce reserved roots st) /\
  (!v roots st. post v roots st ==> ^value_only_write_invariant P first last func ce reserved roots st) /\
  ^value_only_write_step last pre m post ==>
  ^value_only_write_step last
    (\roots st. pre roots st /\ ^usable_write_operand P func (FST roots) dst /\
      (!d. dst = Var d ==> ^SEP func (SND roots) d)) m
    (\v roots st. post v roots st /\ ^usable_write_operand P func (FST roots) dst /\
      (!d. dst = Var d ==> ^SEP func (SND roots) d))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 3 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  map_every qx_gen_tac [`roots`, `st`, `v`, `next`] >>
  disch_then (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC)
    STRIP_ASSUME_TAC) >>
  qpat_assum `!xs st v next. _ ==> ?xs'. _`
    (qspecl_then [`roots`, `st`, `v`, `next`] mp_tac) >>
  impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >> asm_rewrite_tac[]) >>
  disch_then (Q.X_CHOOSE_THEN `next_roots` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) >>
  qpat_assum `!roots st. pre roots st ==> _`
    (qspecl_then [`roots`, `st`] (drule_then ASSUME_TAC)) >>
  qpat_assum `!v roots st. post v roots st ==> _`
    (qspecl_then [`v`, `next_roots`, `next`] (drule_then ASSUME_TAC)) >>
  qexists_tac `next_roots` >>
  ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
  qpat_assum `FST roots SUBSET FST next_roots /\ _` (assume_tac o CONJUNCT1) >>
  conj_tac >- (match_mp_tac (full_beta (Q.INST [`a` |-> `FST (roots:string set # string set)`]
    usable_write_operand_mono)) >> asm_rewrite_tac[]) >>
  qx_gen_tac `d` >> disch_then SUBST_ALL_TAC >>
  match_mp_tac (full_beta (Q.INST [`roots` |-> `roots`, `next` |-> `next_roots`,
    `st` |-> `st`, `ce` |-> `ce`, `first` |-> `first`, `last` |-> `last`,
    `P` |-> `P`, `reserved` |-> `reserved`] write_origin_separated_keep)) >>
  conj_tac
  >- qpat_assum `_ /\ SND roots SUBSET FST roots /\ _` (ACCEPT_TAC o CONJUNCT1) >>
  qpat_assum `_ /\ SND next_roots SUBSET FST next_roots /\ _`
    (assume_tac o cj 3) >>
  qpat_assum `!d'. Var d = Var d' ==> !r. _`
    (qspec_then `d` (assume_tac o REWRITE_RULE [])) >>
  qpat_assum `!d'. Var d = Var d' ==> (_ ==> _) /\ _`
    (qspec_then `d` (assume_tac o CONJUNCT1 o REWRITE_RULE [])) >>
  asm_rewrite_tac[]
QED

Triviality write_step_keep_destination:
  ^value_only_write_step last
    (^value_only_write_invariant P first last func ce reserved) m
    (\v. ^value_only_write_invariant P first last func ce reserved) ==>
  ^value_only_write_step last
    (^value_only_write_at P first last func ce reserved dst) m
    (\v. ^value_only_write_at P first last func ce reserved dst)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> disch_tac >>
  match_mp_tac (full_beta (Q.INST [
    `pre` |-> `^value_only_write_invariant P first last func ce reserved`,
    `post` |-> `\v. ^value_only_write_invariant P first last func ce reserved`]
    write_step_keep_destination_frame)) >>
  ntac 2 (conj_tac >- (rpt gen_tac >> DISCH_THEN ACCEPT_TAC)) >>
  first_assum ACCEPT_TAC
QED

Triviality no_origin_iff_absent:
  (!root. root IN ptr_roots P func ==> v NOTIN pointer_derived_vars func {root}) <=>
  v NOTIN fn_pv P func
Proof
  eq_tac
  >- (strip_tac >> simp[fn_pv_def] >> spose_not_then assume_tac >>
      drule (SIMP_RULE (srw_ss()) [FINITE_ptr_roots]
        (Q.INST [`R` |-> `ptr_roots P func`] ptr_derived_root_witness)) >>
      metis_tac[]) >>
  rpt strip_tac >>
  `pointer_derived_vars func {root} SUBSET fn_pv P func` by
    (simp[fn_pv_def] >> irule pointer_derived_vars_mono >> simp[FINITE_ptr_roots]) >>
  fs[SUBSET_DEF]
QED

Triviality write_root_invariant_rebind_usable:
  ^write_root_invariant P first last func ce issued reserved st /\
  ^usable_write_operand P func issued opnd ==>
  ^write_root_invariant P first last func
    (ce with ce_vars := ce.ce_vars |+ (name,PtrVar opnd sz)) issued reserved st
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  `!nm p n. FLOOKUP (ce.ce_vars |+ (name,PtrVar opnd sz)) nm = SOME (PtrVar p n) ==>
     case p of
       Var x => (x IN issued /\ x NOTIN fixed /\ ^one_origin P func x) \/
         (!root. root IN ptr_roots P func ==> x NOTIN pointer_derived_vars func {root})
     | _ => T` by
    (BETA_TAC >> rpt gen_tac >> Cases_on `name = nm` >> simp[FLOOKUP_UPDATE]
     >- (disch_then (CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) ASSUME_TAC) >>
         Cases_on `opnd` >> simp[no_origin_iff_absent] >>
         rename1 `Var v` >>
         Cases_on `v IN fn_pv P func` >> fs[] >>
         qpat_x_assum `!a. a IN issued ==> _` (qspec_then `v` mp_tac) >> simp[]) >>
     strip_tac >> qpat_x_assum `!key p size. FLOOKUP ce.ce_vars key = SOME (PtrVar p size) ==> _`
       (qspecl_then [`nm`, `p`, `n`] mp_tac) >> simp[]) >>
  rule_assum_tac BETA_RULE >>
  ntac 3 (conj_tac >- first_assum ACCEPT_TAC) >>
  qexists_tac `fixed` >>
  simp_tac (srw_ss()) [NoAsms] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Triviality write_root_invariant_lookup_memory:
  ^write_root_invariant P first last func ce issued reserved st /\
  FLOOKUP ce.ce_vars name = SOME (PtrVar opnd sz) ==>
  ^usable_write_operand P func issued opnd
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  qpat_assum `!nm p n. FLOOKUP ce.ce_vars nm = SOME (PtrVar p n) ==> _`
    (qspecl_then [`name`, `opnd`, `sz`] mp_tac) >>
  Cases_on `opnd` >> simp[no_origin_iff_absent] >>
  metis_tac[full_beta scalar_one_origin]
QED

Triviality write_step_param:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:operand``] write_step) last
    (^value_only_write_invariant P first last func ce reserved)
    (emit_op PARAM [Lit idx])
    (\opnd roots st. ^value_only_write_invariant P first last func ce reserved roots st /\
     ?v. opnd = Var v /\ ^SEP func (SND roots) v /\
       if w2n idx IN P func.fn_name then v IN FST roots /\ v IN fn_pv P func /\ ^one_origin P func v
       else v NOTIN fn_pv P func)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  conj_tac >- simp[ci_mono_emit_op] >>
  map_every qx_gen_tac [`roots`, `st`, `v`, `next`] >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) >>
  qpat_assum `_ /\ SND roots SUBSET FST roots /\ _`
    (fn th => assume_tac (CONJUNCT1 th) >>
      assume_tac (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 th)))) >>
  mp_tac (full_beta (Q.INST [`issued` |-> `FST (roots:string set # string set)`,
    `before_emit` |-> `st`, `after_emit` |-> `next`,
    `result` |-> `v`, `opc` |-> `PARAM`, `operands` |-> `[Lit idx]`]
    write_root_invariant_emit_nonwrite)) >>
  impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >> simp[mk_inst_def, mem_write_ops_def]) >>
  disch_then (Q.X_CHOOSE_THEN `name` (funpow 6 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC)) >>
  qabbrev_tac `decl = mk_inst st.cs_next_id PARAM [Lit idx] [name]` >>
  `!i. MEM i (fn_insts func) /\ MEM name i.inst_outputs ==> i = decl` by
    (rpt strip_tac >> match_mp_tac (Q.INST [`v` |-> `name`] singleton_output_definition) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `name IN ptr_roots P func <=> w2n idx IN P func.fn_name` by
    (simp[ptr_roots_def, alloca_roots_def] >> eq_tac
     >- (strip_tac >> rename1 `inst_output producer = SOME name` >>
         `MEM name producer.inst_outputs` by fs[inst_output_def, AllCaseEqs()] >>
         `producer = decl` by (first_assum irule >> simp[]) >>
         qpat_x_assum `producer = decl` SUBST_ALL_TAC >>
         qpat_x_assum `decl.inst_opcode = _` mp_tac >>
         simp[Abbr `decl`, mk_inst_def] >>
         qpat_x_assum `decl.inst_operands = _` mp_tac >>
         simp[mk_inst_def])
     >> strip_tac >> disj2_tac >> qexists_tac `decl` >>
     simp[Abbr `decl`, mk_inst_def, inst_output_def]) >>
  `name NOTIN alloca_roots func` by
    (simp[alloca_roots_def] >> rpt strip_tac >>
     rename1 `inst_output producer = SOME name` >>
     `MEM name producer.inst_outputs` by fs[inst_output_def, AllCaseEqs()] >>
     `producer = decl` by (first_assum irule >> simp[]) >>
     fs[Abbr `decl`, mk_inst_def]) >>
  `!r. r IN SND roots ==> name NOTIN pointer_derived_vars func {r}` by
    (rpt strip_tac >>
     `r = name` by
       (irule nonpreserving_output_origin >> map_every qexists_tac [`func`, `decl`] >>
        asm_simp_tac (srw_ss()) [Abbr `decl`, mk_inst_def, is_pointer_preserving_op_def]) >>
     qpat_x_assum `r = name` SUBST_ALL_TAC >>
     qpat_assum `SND roots SUBSET alloca_roots func`
       (drule_then (fn th => fs[th]) o REWRITE_RULE [SUBSET_DEF])) >>
  qpat_x_assum `v = Var name` SUBST_ALL_TAC >>
  `added_insts st next = [decl] /\ ci_mono st next` by
    (drule added_insts_emit_op >> simp[Abbr `decl`]) >>
  pop_assum strip_assume_tac >>
  Cases_on `w2n idx IN P func.fn_name`
  >- (`name IN ptr_roots P func` by asm_rewrite_tac[] >>
      `name IN fn_pv P func` by
        (match_mp_tac (REWRITE_RULE [SUBSET_DEF] ptr_roots_subset_fn_pv) >>
         first_assum ACCEPT_TAC) >>
      qexists_tac `(name INSERT FST roots,SND roots)` >>
      conj_tac >- simp[SUBSET_DEF, IN_INTER] >>
      conj_tac
      >- (match_mp_tac (full_beta (Q.INST [`before_emit` |-> `st`] value_only_write_append)) >>
          conj_tac >- first_assum ACCEPT_TAC >>
          conj_tac
          >- (match_mp_tac (full_beta (Q.INST [`inst` |-> `decl`]
                write_root_invariant_issue_unique)) >>
              conj_tac >- first_assum ACCEPT_TAC >>
              simp[Abbr `decl`, mk_inst_def, inst_output_def]) >>
          asm_simp_tac (srw_ss()) [Abbr `decl`, mk_inst_def, mem_write_ops_def, SUBSET_INSERT]) >>
      qexists_tac `name` >>
      ASM_REWRITE_TAC [pairTheory.FST, pairTheory.SND, IN_INSERT] >>
      match_mp_tac (full_beta (Q.INST [`inst` |-> `decl`] one_origin_root_output)) >>
      simp[Abbr `decl`, mk_inst_def, is_pointer_preserving_op_def]) >>
  qexists_tac `roots` >> conj_tac >- simp[INTER_SUBSET] >>
  conj_tac
  >- (match_mp_tac (full_beta (Q.INST [`before_emit` |-> `st`] value_only_write_append_current)) >>
      ntac 3 (conj_tac >- first_assum ACCEPT_TAC) >>
      asm_simp_tac (srw_ss()) [Abbr `decl`, mk_inst_def, mem_write_ops_def]) >>
  qexists_tac `name` >> ASM_REWRITE_TAC [] >>
  match_mp_tac (Q.INST [`inst` |-> `decl`] scalar_nonroot_output) >>
  simp[Abbr `decl`, mk_inst_def, is_pointer_preserving_op_def]
QED

Triviality write_step_param_usable:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:operand``] write_step) last
    (^value_only_write_invariant P first last func ce reserved)
    (emit_op PARAM [Lit idx])
    (\opnd. ^value_only_write_at P first last func ce reserved opnd)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  ho_match_mp_tac (full_beta (Q.INST [
    `pre'` |-> `^value_only_write_invariant P first last func ce reserved`,
    `post'` |-> `\opnd roots st. ^value_only_write_invariant P first last func ce reserved roots st /\
     ?v. opnd = Var v /\ ^SEP func (SND roots) v /\
       if w2n (idx:bytes32) IN P func.fn_name then
         v IN FST roots /\ v IN fn_pv P func /\ ^one_origin P func v
       else v NOTIN fn_pv P func`]
    (INST_TYPE [alpha |-> ``:operand``] write_step_consequence))) >>
  conj_tac >- simp[] >> conj_tac
  >- (match_mp_tac (full_beta write_step_param) >> simp[]) >>
  rpt gen_tac >> disch_then (CONJUNCTS_THEN2 ASSUME_TAC
    (Q.X_CHOOSE_THEN `name` STRIP_ASSUME_TAC)) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  Cases_on `w2n idx IN P func.fn_name` >> fs[] >>
  match_mp_tac (full_beta scalar_one_origin) >> first_assum ACCEPT_TAC
QED

val materialized_env = ``\imm (ce:compile_env). ce with <|
  ce_vars := DRESTRICT ce.ce_vars
    {key | !offset size. FLOOKUP ce.ce_vars key <> SOME (MemLoc offset size)};
  ce_return_buf := NONE;
  ce_imm_alloca := imm |>``;

Triviality materialized_env_ptr_update:
  ^materialized_env imm (ce with ce_vars := ce.ce_vars |+ (name,PtrVar opnd sz)) =
  ^materialized_env imm ce with ce_vars := (^materialized_env imm ce).ce_vars |+ (name,PtrVar opnd sz)
Proof
  BETA_TAC >> simp_tac bool_ss [compile_env_component_equality, compile_env_accfupds] >>
  PURE_REWRITE_TAC [fmap_eq_flookup] >> qx_gen_tac `key` >>
  Cases_on `key = name` >> simp[FLOOKUP_DRESTRICT, FLOOKUP_UPDATE]
QED

Triviality materialized_env_complete:
  (!name offset size. FLOOKUP ce.ce_vars name <> SOME (MemLoc offset size)) ==>
  (^materialized_env imm ce).ce_vars = ce.ce_vars
Proof
  BETA_TAC >> simp[fmap_eq_flookup, FLOOKUP_DRESTRICT]
QED

val usable_params = ``\P func roots (params:(string # bool # operand) list).
  EVERY (\(_,_,opnd). ^separated_write_operand P func roots opnd) params``;

Triviality usable_params_mono:
  ^write_root_invariant P first last func ce (FST a) reserved st /\
  ^REL a b /\ SND b SUBSET alloca_roots func /\
  ^usable_params P func a params ==>
  ^usable_params P func b params
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 3 (CONJUNCTS_THEN2 ASSUME_TAC) (ASSUME_TAC o REWRITE_RULE [EVERY_MEM])) >>
  PURE_REWRITE_TAC [EVERY_MEM] >> qx_gen_tac `param` >>
  PairCases_on `param` >> SIMP_TAC bool_ss [pairTheory.UNCURRY] >> disch_tac >>
  match_mp_tac (full_beta (Q.INST [`roots` |-> `a`, `st` |-> `st`,
    `ce` |-> `ce`, `first` |-> `first`, `last` |-> `last`, `reserved` |-> `reserved`]
    separated_write_operand_mono)) >>
  ASM_REWRITE_TAC [] >>
  first_x_assum (qspec_then `(param0,param1,param2)` mp_tac) >>
  ASM_SIMP_TAC bool_ss [pairTheory.UNCURRY, pairTheory.SND]
QED

Triviality ce_vars_bind_ptr:
  ce with ce_vars updated_by (\vars. vars |+ (name,PtrVar opnd sz)) =
  ce with ce_vars := ce.ce_vars |+ (name,PtrVar opnd sz)
Proof
  simp[compile_env_component_equality]
QED

Triviality materialize_prologue_head_memloc:
  materialize_internal_params ce [(name,is_stack,opnd)] st = (next,after_head) /\
  FLOOKUP next.ce_vars k = SOME (MemLoc off sz) ==>
  k <> name /\ FLOOKUP ce.ce_vars k = SOME (MemLoc off sz)
Proof
  Cases_on `is_stack` >>
  simp[moduleLoweringTheory.materialize_internal_params_def, ce_vars_bind_ptr,
       comp_return_def, FLOOKUP_UPDATE, AllCaseEqs()]
  >- (Cases_on `FLOOKUP ce.ce_vars name` >> simp[comp_return_def]
      >- metis_tac[optionTheory.NOT_SOME_NONE] >>
      rename1 `FLOOKUP ce.ce_vars name = SOME loc` >> Cases_on `loc` >>
      simp[comp_bind_def, comp_ignore_bind_def, pairTheory.ELIM_UNCURRY,
        ce_vars_bind_ptr, FLOOKUP_UPDATE, comp_return_def, AllCaseEqs()] >>
      strip_tac >> gvs[FLOOKUP_UPDATE] >> metis_tac[var_location_distinct, optionTheory.SOME_11]) >>
  strip_tac >> gvs[FLOOKUP_UPDATE, AllCaseEqs()] >> metis_tac[]
QED

Triviality interleaved_prologue_removes_memlocs:
  !params ce st idx.
    (!name off sz. FLOOKUP ce.ce_vars name = SOME (MemLoc off sz) ==>
      MEM name (MAP FST params)) ==>
    !name off sz.
      FLOOKUP (FST (FST (compile_internal_prologue_args ce params idx st))).ce_vars
        name <> SOME (MemLoc off sz)
Proof
  Induct >- simp[moduleLoweringTheory.compile_internal_prologue_args_def, comp_return_def] >>
  qx_gen_tac `param` >> PairCases_on `param` >> rpt gen_tac >> disch_tac >>
  PURE_ONCE_REWRITE_TAC [moduleLoweringTheory.compile_internal_prologue_args_def] >>
  Cases_on `emit_op PARAM [Lit (n2w idx)] st` >>
  rename1 `emit_op PARAM [Lit (n2w idx)] st = (arg,after_param)` >>
  Cases_on `materialize_internal_params ce [(param0,param1,arg)] after_param` >>
  ASM_SIMP_TAC bool_ss [comp_bind_def, LET_THM, pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND] >>
  first_x_assum match_mp_tac >> rpt gen_tac >> disch_tac >>
  drule_all materialize_prologue_head_memloc >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC (fn th => first_x_assum (mp_tac o C MATCH_MP th))) >>
  simp[]
QED

Triviality write_step_concat_stores:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  (!e. MEM e args ==> ^(inst [alpha |-> ``:operand``] write_step) last
     (^concat_pre P first last func ce reserved data_ptr off_ptr)
     (lower_value cfn ce (expr_type e) e)
     (\v. ^concat_pre P first last func ce reserved data_ptr off_ptr)) ==>
  ^(inst [alpha |-> ``:unit``] write_step) last
    (\issued st. ^concat_pre P first last func ce reserved data_ptr off_ptr issued st /\
                 ^separated_write_operand P func issued buf_ptr)
    (do emit_void MSTORE [off_ptr; Lit 0w];
        compile_concat cfn ce args data_ptr infos off_ptr;
        n <- emit_op MLOAD [off_ptr];
        emit_void MSTORE [buf_ptr; n]
     od)
    (\u. ^write_at P first last func ce reserved buf_ptr)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [comp_ignore_bind_def] >> BETA_TAC >>
  ho_match_mp_tac (full_beta (Q.INST [
    `post` |-> `\u issued st. ^concat_pre P first last func ce reserved data_ptr off_ptr issued st /\
                               ^separated_write_operand P func issued buf_ptr`]
    (INST_TYPE [alpha |-> ``:unit``, beta |-> ``:unit``] write_step_bind))) >>
  conj_tac
  >- (PURE_REWRITE_TAC [CONJ_ASSOC] >>
      match_mp_tac (PURE_REWRITE_RULE [CONJ_ASSOC] (full_beta (Q.INST [
        `frame` |-> `\issued. ^cursor_frame P func data_ptr off_ptr issued /\
                              ^separated_write_operand P func issued buf_ptr`]
        write_step_store_or_copy_frame))) >> simp[]) >>
  gen_tac >>
  ho_match_mp_tac (full_beta (Q.INST [
    `post` |-> `\u issued st. ^concat_pre P first last func ce reserved data_ptr off_ptr issued st /\
                               ^separated_write_operand P func issued buf_ptr`]
    (INST_TYPE [alpha |-> ``:unit``, beta |-> ``:unit``] write_step_bind))) >>
  conj_tac
  >- (match_mp_tac (full_beta (Q.INST [
        `pre` |-> `^concat_pre P first last func ce reserved data_ptr off_ptr`,
        `post` |-> `\u. ^concat_pre P first last func ce reserved data_ptr off_ptr`,
        `dst` |-> `buf_ptr`]
        (INST_TYPE [alpha |-> ``:unit``] write_step_keep_destination_frame))) >>
      conj_tac >- (rpt gen_tac >> DISCH_THEN (ACCEPT_TAC o CONJUNCT1)) >>
      conj_tac >- (rpt gen_tac >> DISCH_THEN (ACCEPT_TAC o CONJUNCT1)) >>
      mp_tac (full_beta write_step_concat) >>
      impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then (qspecl_then [`args`, `infos`] mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >> disch_then ACCEPT_TAC) >>
  gen_tac >>
  ho_match_mp_tac (full_beta (Q.INST [
    `pre'` |-> `^write_at P first last func ce reserved buf_ptr`,
    `post'` |-> `\u. ^write_at P first last func ce reserved buf_ptr`]
    (INST_TYPE [alpha |-> ``:unit``] write_step_consequence))) >>
  conj_tac >- (rpt gen_tac >> DISCH_THEN
    (fn th => ACCEPT_TAC (CONJ (CONJUNCT1 (CONJUNCT1 th)) (CONJUNCT2 th)))) >>
  conj_tac >| [ALL_TAC, simp[]] >>
  ho_match_mp_tac (full_beta (Q.INST [
    `frame` |-> `\issued. ^separated_write_operand P func issued buf_ptr`]
    (INST_TYPE [alpha |-> ``:operand``, beta |-> ``:unit``] write_step_nonwriting_bind))) >>
  conj_tac >- MATCH_ACCEPT_TAC (no_write_or_invoke_emit_rule `MLOAD`) >>
  gen_tac >> match_mp_tac (full_beta write_step_store_or_copy) >> simp[]
QED

Triviality write_step_concat_builtin:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  (!data_ptr off_ptr e. MEM e args ==> ^(inst [alpha |-> ``:operand``] write_step) last
     (^concat_pre P first last func ce reserved data_ptr off_ptr)
     (lower_value cfn ce (expr_type e) e)
     (\v. ^concat_pre P first last func ce reserved data_ptr off_ptr)) ==>
  ^(inst [alpha |-> ``:vyper_value``] write_step) last
    (\issued st. ^value_only_write_invariant P first last func ce reserved issued st)
    (compile_builtin_dispatch_body cfn ce ret_ty ty (Concat max_len) args)
    (\vv issued st. ^value_only_write_invariant P first last func ce reserved issued st /\
       ?buf. vv = LocatedValue ret_ty (base_ptr buf) /\
             ^separated_write_operand P func issued buf.buf_operand)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  qabbrev_tac `infos = MAP (\e. if is_bytestring_type (expr_type e) then (T,0)
    else case expr_type e of BaseT (BytesT (Fixed m)) => (F,m) | _ => (F,32)) args` >>
  `compile_builtin_dispatch_body cfn ce ret_ty ty (Concat max_len) args =
    do buf <- compile_alloc_buffer (concat_alloc_size (MAP expr_type args));
       data_ptr <- emit_op ADD [buf.buf_operand; Lit 32w];
       off <- compile_alloc_buffer 64;
       emit_void MSTORE [off.buf_operand; Lit 0w];
       compile_concat cfn ce args data_ptr infos off.buf_operand;
       n <- emit_op MLOAD [off.buf_operand];
       emit_void MSTORE [buf.buf_operand; n];
       return (LocatedValue ret_ty (base_ptr buf))
    od` by
    (simp[FUN_EQ_THM, exprLoweringTheory.compile_builtin_dispatch_body_def, Abbr `infos`,
          comp_bind_def, comp_ignore_bind_def, comp_return_def, LET_THM] >>
     rpt (pairarg_tac >> gvs[])) >>
  pop_assum SUBST1_TAC >>
  ho_match_mp_tac (full_beta (Q.INST [
    `post` |-> `\buf. ^write_at P first last func ce reserved buf.buf_operand`]
    (INST_TYPE [alpha |-> ``:buffer``, beta |-> ``:vyper_value``] write_step_bind))) >>
  conj_tac >- (match_mp_tac (full_beta write_step_alloc_buffer) >> simp[]) >>
  qx_gen_tac `buf` >>
  ho_match_mp_tac (full_beta (Q.INST [
    `post` |-> `\data_ptr issued st. ^write_at P first last func ce reserved data_ptr issued st /\
                                      ^separated_write_operand P func issued buf.buf_operand`]
    (INST_TYPE [alpha |-> ``:operand``, beta |-> ``:vyper_value``] write_step_bind))) >>
  conj_tac
  >- (ho_match_mp_tac (full_beta (Q.INST [
        `post'` |-> `\ptr roots st.
          ^write_at P first last func ce reserved ptr roots st /\
          ^separated_write_operand P func roots buf.buf_operand`,
        `pre'` |-> `\roots st.
          (^write_at P first last func ce reserved buf.buf_operand roots st /\
           ^write_scalar P func (FST roots) (Lit 32w)) /\
          ^separated_write_operand P func roots buf.buf_operand`]
        (INST_TYPE [alpha |-> ``:operand``] write_step_consequence))) >>
      conj_tac >- (rpt gen_tac >> disch_then (fn th =>
        conj_tac >- (conj_tac >- ACCEPT_TAC th >> simp[]) >>
        ACCEPT_TAC (CONJUNCT2 th))) >>
      conj_tac >| [ALL_TAC, rpt gen_tac >> DISCH_THEN ACCEPT_TAC] >>
      match_mp_tac (full_beta (Q.INST [
        `pre` |-> `\roots st.
          ^write_at P first last func ce reserved buf.buf_operand roots st /\
          ^write_scalar P func (FST roots) (Lit 32w)`,
        `post` |-> `\ptr. ^write_at P first last func ce reserved ptr`,
        `dst` |-> `buf.buf_operand`]
        (INST_TYPE [alpha |-> ``:operand``] write_step_keep_destination_frame))) >>
      conj_tac >- (rpt gen_tac >> DISCH_THEN (ACCEPT_TAC o CONJUNCT1 o CONJUNCT1)) >>
      conj_tac >- (rpt gen_tac >> DISCH_THEN (ACCEPT_TAC o CONJUNCT1)) >>
      match_mp_tac (full_beta write_step_address_add) >> asm_rewrite_tac[]) >>
  qx_gen_tac `data_ptr` >>
  ho_match_mp_tac (full_beta (Q.INST [
    `post` |-> `\off issued st.
      (^write_at P first last func ce reserved off.buf_operand issued st /\
       ^separated_write_operand P func issued data_ptr) /\
       ^separated_write_operand P func issued buf.buf_operand`]
    (INST_TYPE [alpha |-> ``:buffer``, beta |-> ``:vyper_value``] write_step_bind))) >>
  conj_tac
  >- (match_mp_tac (full_beta (Q.INST [
        `pre` |-> `^write_at P first last func ce reserved data_ptr`,
        `post` |-> `\off roots st.
          ^write_at P first last func ce reserved off.buf_operand roots st /\
          ^separated_write_operand P func roots data_ptr`,
        `dst` |-> `buf.buf_operand`]
        (INST_TYPE [alpha |-> ``:buffer``] write_step_keep_destination_frame))) >>
      conj_tac >- (rpt gen_tac >> DISCH_THEN (ACCEPT_TAC o CONJUNCT1)) >>
      conj_tac >- (rpt gen_tac >> DISCH_THEN (ACCEPT_TAC o CONJUNCT1 o CONJUNCT1)) >>
      match_mp_tac (full_beta (Q.INST [
        `pre` |-> `^value_only_write_invariant P first last func ce reserved`,
        `post` |-> `\off. ^write_at P first last func ce reserved off.buf_operand`,
        `dst` |-> `data_ptr`]
        (INST_TYPE [alpha |-> ``:buffer``] write_step_keep_destination_frame))) >>
      conj_tac >- (rpt gen_tac >> DISCH_THEN ACCEPT_TAC) >>
      conj_tac >- (rpt gen_tac >> DISCH_THEN (ACCEPT_TAC o CONJUNCT1)) >>
      match_mp_tac (full_beta write_step_alloc_buffer) >> asm_rewrite_tac[]) >>
  qx_gen_tac `off` >>
  qabbrev_tac `stores = (do emit_void MSTORE [off.buf_operand; Lit 0w];
      compile_concat cfn ce args data_ptr infos off.buf_operand;
      n <- emit_op MLOAD [off.buf_operand];
      emit_void MSTORE [buf.buf_operand; n]
    od)` >>
  `^(inst [alpha |-> ``:unit``] write_step) last
      (\issued st. ^concat_pre P first last func ce reserved data_ptr off.buf_operand issued st /\
                   ^separated_write_operand P func issued buf.buf_operand)
      stores
      (\u. ^write_at P first last func ce reserved buf.buf_operand)` by
    (qpat_assum `Abbrev (stores = _)`
        (SUBST1_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
     match_mp_tac (full_beta write_step_concat_stores) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qpat_assum `!data_ptr off_ptr e. MEM e args ==> _`
       (MATCH_ACCEPT_TAC o Q.SPECL [`data_ptr`, `off.buf_operand`])) >>
  `comp_ignore_bind stores (comp_return (LocatedValue ret_ty (base_ptr buf))) =
    (do emit_void MSTORE [off.buf_operand; Lit 0w];
        compile_concat cfn ce args data_ptr infos off.buf_operand;
        n <- emit_op MLOAD [off.buf_operand];
        emit_void MSTORE [buf.buf_operand; n];
        return (LocatedValue ret_ty (base_ptr buf))
     od)` by
    (simp[FUN_EQ_THM, Abbr `stores`, comp_ignore_bind_def, comp_bind_def,
          comp_return_def] >> gen_tac >> rpt (pairarg_tac >> gvs[])) >>
  pop_assum (SUBST1_TAC o SYM) >>
  ho_match_mp_tac (full_beta (Q.INST [
    `midpost` |-> `^write_at P first last func ce reserved buf.buf_operand`]
    (INST_TYPE [alpha |-> ``:unit``, beta |-> ``:vyper_value``] write_step_ignore_bind))) >>
  conj_tac
  >- (qpat_assum `(\last pre m post. _) _ _ stores _` (mp_tac o full_beta) >>
      disch_then (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) >>
      conj_tac >- first_assum ACCEPT_TAC >>
      qx_genl_tac [`issued`, `st`, `v`, `next`] >>
      disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
      qpat_assum `!xs s u n. _ /\ stores s = (u,n) /\ _ ==> _`
        (qspecl_then [`issued`, `st`, `v`, `next`] mp_tac) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> DISCH_THEN ACCEPT_TAC) >>
  ho_match_mp_tac (full_beta (Q.INST [
    `pre'` |-> `^write_at P first last func ce reserved buf.buf_operand`,
    `post'` |-> `\vv issued st. vv = LocatedValue ret_ty (base_ptr buf) /\
       ^write_at P first last func ce reserved buf.buf_operand issued st`]
    (INST_TYPE [alpha |-> ``:vyper_value``] write_step_consequence))) >>
  conj_tac >- simp[] >>
  conj_tac >- MATCH_ACCEPT_TAC (full_beta (Q.INST [
    `pre` |-> `^write_at P first last func ce reserved buf.buf_operand`]
    (INST_TYPE [alpha |-> ``:vyper_value``] write_step_return))) >>
  rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) >>
  conj_tac >- first_assum ACCEPT_TAC >> qexists_tac `buf` >> simp[]
QED

Triviality write_step_scaled_address_keep_dst:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:operand``] write_step) last
    (^write_at P first last func ce reserved dst)
    (do off <- emit_op MUL [index; Lit width]; emit_op ADD [dst; off] od)
    (\addr roots st. ^write_at P first last func ce reserved addr roots st /\
       ^separated_write_operand P func roots dst)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  ho_match_mp_tac (full_beta (Q.INST [`post` |->
    `\off roots st. (^value_only_write_invariant P first last func ce reserved roots st /\
      ^write_scalar P func (FST roots) off) /\ ^separated_write_operand P func roots dst`]
    (INST_TYPE [alpha |-> ``:operand``, beta |-> ``:operand``] write_step_bind))) >>
  conj_tac
  >- (match_mp_tac (full_beta (Q.INST [
        `pre` |-> `^value_only_write_invariant P first last func ce reserved`,
        `post` |-> `\off roots st. ^value_only_write_invariant P first last func ce reserved roots st /\
                                  ^write_scalar P func (FST roots) off`,
        `dst` |-> `dst`]
        (INST_TYPE [alpha |-> ``:operand``] write_step_keep_destination_frame))) >>
      conj_tac >- (rpt gen_tac >> DISCH_THEN ACCEPT_TAC) >>
      conj_tac >- (rpt gen_tac >> DISCH_THEN (ACCEPT_TAC o CONJUNCT1)) >>
      match_mp_tac (full_beta write_step_mul_roots) >> asm_rewrite_tac[]) >>
  qx_gen_tac `off` >>
  ho_match_mp_tac (full_beta (Q.INST [
    `pre'` |-> `\roots st. (^write_at P first last func ce reserved dst roots st /\
      ^write_scalar P func (FST roots) off) /\ ^separated_write_operand P func roots dst`,
    `post'` |-> `\addr roots st. ^write_at P first last func ce reserved addr roots st /\
      ^separated_write_operand P func roots dst`]
    (INST_TYPE [alpha |-> ``:operand``] write_step_consequence))) >>
  conj_tac >- (rpt gen_tac >> disch_then (fn th =>
    let val (entry,dest) = CONJ_PAIR th
        val (inv,scalar) = CONJ_PAIR entry
    in ACCEPT_TAC (CONJ (CONJ (CONJ inv dest) scalar) dest) end)) >>
  conj_tac >| [ALL_TAC, rpt gen_tac >> DISCH_THEN ACCEPT_TAC] >>
  match_mp_tac (full_beta (Q.INST [
    `pre` |-> `\roots st. ^write_at P first last func ce reserved dst roots st /\
                           ^write_scalar P func (FST roots) off`,
    `post` |-> `\addr. ^write_at P first last func ce reserved addr`,
    `dst` |-> `dst`]
    (INST_TYPE [alpha |-> ``:operand``] write_step_keep_destination_frame))) >>
  conj_tac >- (rpt gen_tac >> DISCH_THEN (ACCEPT_TAC o CONJUNCT1 o CONJUNCT1)) >>
  conj_tac >- (rpt gen_tac >> DISCH_THEN (ACCEPT_TAC o CONJUNCT1)) >>
  match_mp_tac (full_beta write_step_address_add) >> asm_rewrite_tac[]
QED

Triviality write_step_scaled_address_store:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  ^write_step last
    (^write_at P first last func ce reserved dst) tail
    (\u. ^write_at P first last func ce reserved dst) ==>
  ^write_step last
    (^write_at P first last func ce reserved dst)
    (do off <- emit_op MUL [index; Lit width];
        addr <- emit_op ADD [dst; off];
        emit_void MSTORE [addr; value];
        tail
     od)
    (\u. ^write_at P first last func ce reserved dst)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 2 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  mp_tac (full_beta (Q.INST [
    `pre` |-> `^write_at P first last func ce reserved dst`,
    `final` |-> `\u. ^write_at P first last func ce reserved dst`,    `m` |-> `do off <- emit_op MUL [index; Lit width]; emit_op ADD [dst; off] od`,
    `k` |-> `\addr. comp_ignore_bind (emit_void MSTORE [addr; value]) tail`,
    `post` |-> `\addr roots st. ^write_at P first last func ce reserved addr roots st /\
       ^separated_write_operand P func roots dst`]
    (INST_TYPE [alpha |-> ``:operand``, beta |-> alpha] write_step_bind))) >>
  impl_tac >| [ALL_TAC, PURE_REWRITE_TAC [comp_bind_assoc] >> BETA_TAC >> DISCH_THEN ACCEPT_TAC] >>
  conj_tac >- (match_mp_tac (full_beta write_step_scaled_address_keep_dst) >> asm_rewrite_tac[]) >>
  qx_gen_tac `addr` >>
  ho_match_mp_tac (full_beta (Q.INST [
    `midpost` |-> `^write_at P first last func ce reserved dst`]
    (INST_TYPE [alpha |-> ``:unit``, beta |-> alpha] write_step_ignore_bind))) >>
  conj_tac >| [ALL_TAC, first_assum ACCEPT_TAC] >>
  ho_match_mp_tac (full_beta (Q.INST [
    `pre'` |-> `\roots st. ^write_at P first last func ce reserved addr roots st /\
        ^separated_write_operand P func roots dst`,
    `post'` |-> `\u roots st. ^write_at P first last func ce reserved addr roots st /\
        ^separated_write_operand P func roots dst`]
    (INST_TYPE [alpha |-> ``:unit``] write_step_consequence))) >>
  conj_tac >- (rpt gen_tac >> DISCH_THEN ACCEPT_TAC) >>
  conj_tac >| [ALL_TAC, rpt gen_tac >> DISCH_THEN
    (fn th => ACCEPT_TAC (CONJ (CONJUNCT1 (CONJUNCT1 th)) (CONJUNCT2 th)))] >>
  mp_tac (full_beta (Q.INST [
    `dst` |-> `addr`, `opc` |-> `MSTORE`, `args` |-> `[value]`,
    `frame` |-> `\roots. ^separated_write_operand P func roots addr /\
        ^separated_write_operand P func roots dst`]
    write_step_store_or_copy_frame)) >>
  impl_tac >- simp[] >>
  PURE_REWRITE_TAC [GSYM CONJ_ASSOC] >> DISCH_THEN ACCEPT_TAC
QED

Triviality no_write_or_invoke_word_copy_source_address:
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke)
    (if scale = 1 then emit_op ADD [src; index]
     else do off <- emit_op MUL [index; Lit (n2w scale)];
             emit_op ADD [src; off]
          od)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> IF_CASES_TAC
  >- simp[no_write_or_invoke_emit_rule `ADD`] >>
  match_mp_tac (full_beta instruction_suffix_bind) >>
  simp (map no_write_or_invoke_emit_rule [`ADD`, `MUL`])
QED

Triviality write_step_word_copy_to_memory:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:string``] write_step) last
    (^write_at P first last func ce reserved dst)
    (compile_word_copy_loop_base src dst count_op load_loc LocMemory ctor imm)
    (\u. ^write_at P first last func ce reserved dst)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [compile_word_copy_loop_base_def, word_scale_def, LET_THM,
    comp_ignore_bind_def] >> CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  PURE_REWRITE_TAC [DECIDE ``(32:num) <> 1``, COND_CLAUSES] >>
  ntac 7 write_no_write_bind_tac >>
  ho_match_mp_tac (full_beta write_step_nonwriting_bind) >>
  conj_tac >- MATCH_ACCEPT_TAC (no_write_or_invoke_emit_rule `EQ`) >> gen_tac >>
  ntac 2 write_no_write_bind_tac >>
  ho_match_mp_tac (full_beta write_step_nonwriting_bind) >> conj_tac
  >- MATCH_ACCEPT_TAC (full_beta no_write_or_invoke_word_copy_source_address) >>
  qx_gen_tac `src_off` >>
  ho_match_mp_tac (full_beta write_step_nonwriting_bind) >> conj_tac
  >- MATCH_ACCEPT_TAC (full_beta no_write_or_invoke_ptr_load) >>
  qx_gen_tac `value` >>
  PURE_REWRITE_TAC [compile_ptr_store_def, comp_bind_assoc] >> BETA_TAC >>
  mp_tac (full_beta (PURE_REWRITE_RULE [comp_ignore_bind_def] (Q.INST [
    `index` |-> `Var counter_var`, `width` |-> `32w`,
    `tail` |-> `do new_ctr <- emit_op ADD [Var counter_var; Lit 1w];
                   emit_inst ASSIGN [new_ctr] [counter_var];
                   emit_inst JMP [Label cond_lbl] [];
                   new_block exit_lbl
                od`]
    (INST_TYPE [alpha |-> ``:string``] write_step_scaled_address_store)))) >>
  impl_tac >| [ALL_TAC, DISCH_THEN ACCEPT_TAC] >>
  ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
  ntac 3 write_no_write_bind_tac >>
  match_mp_tac (full_beta (Q.INST [`frame` |-> `\roots. ^separated_write_operand P func roots dst`]
    (INST_TYPE [alpha |-> ``:string``] write_step_nonwriting))) >>
  MATCH_ACCEPT_TAC (full_beta (cj 4 no_write_or_invoke_loop_primitives))
QED

Triviality no_write_or_invoke_lit_byte_offset:
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke)
    (compile_lit_byte_offset src off)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  Cases_on `src` >> Cases_on `off = 0` >>
  simp[compile_lit_byte_offset_def, added_insts_return_every, no_write_or_invoke_emit_rule `ADD`]
QED

val no_write_lit_byte_offset = no_write_suffix_rule no_write_or_invoke_lit_byte_offset;

Triviality write_step_lit_byte_offset:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:operand``] write_step) last
    (^write_at P first last func ce reserved dst)
    (compile_lit_byte_offset dst off)
    (\v. ^write_at P first last func ce reserved v)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  Cases_on `off = 0` >> Cases_on `dst` >>
  PURE_ASM_REWRITE_TAC [compile_lit_byte_offset_def, COND_CLAUSES, REFL_CLAUSE,
    TypeBase.case_def_of ``:operand``] >> BETA_TAC >>
  REPEAT (all_tac >~ [`comp_return _`] >-
    (conj_tac >- simp[comp_return_def, ci_mono_refl] >>
     map_every qx_gen_tac [`roots`, `st`, `v`, `next`] >>
     disch_then (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) >>
     qpat_x_assum `comp_return _ st = (v,next)`
       (EVERY o map (SUBST_ALL_TAC o GSYM) o CONJUNCTS o
        PURE_REWRITE_RULE [comp_return_def, pairTheory.PAIR_EQ]) >>
     qexists_tac `roots` >> conj_tac >- simp[SUBSET_REFL, INTER_SUBSET] >>
     conj_tac >- first_assum (ACCEPT_TAC o CONJUNCT1) >> simp[])) >>
  match_mp_tac (full_beta write_step_add_literal) >> asm_rewrite_tac[]
QED

fun write_roots_bind_tac result_ty post =
  ho_match_mp_tac (full_beta (Q.INST [`post` |-> post]
    (INST_TYPE [alpha |-> result_ty] write_step_bind_roots)));

fun write_roots_ignore_tac post =
  ho_match_mp_tac (full_beta (Q.INST [`midpost` |-> post] write_step_ignore_bind_roots));

fun write_roots_keep_at_tac result_ty from_op to_op =
  match_mp_tac (full_beta (Q.INST [
    `pre` |-> `^value_only_write_at P first last func ce reserved ^from_op`,
    `post` |-> `\v. ^value_only_write_at P first last func ce reserved ^to_op`,
    `ce` |-> `ce`, `first` |-> `first`, `last` |-> `last`, `reserved` |-> `reserved`,
    `ret_buf_label` |-> `ret_buf_label`]
    (INST_TYPE [alpha |-> result_ty] write_step_keep_destination_frame))) >>
  ntac 2 (conj_tac >- (rpt gen_tac >> DISCH_THEN (ACCEPT_TAC o CONJUNCT1)));

val prove_readonly_suffix_tac =
  simp (full_beta no_write_or_invoke_loop_primitives ::
    full_beta no_write_or_invoke_emit_void ::
    mk_inst_def :: mem_write_ops_def ::
    map no_write_or_invoke_emit_rule [`ADD`, `EQ`, `MLOAD`, `GT`, `LT`, `ISZERO`, `MUL`]);

fun write_roots_readonly_at_bind_for dst_op =
  ho_match_mp_tac (full_beta (Q.INST [
    `post` |-> `\v. ^value_only_write_at P first last func ce reserved ^dst_op`]
    write_step_bind_roots)) >>
  conj_tac >- (match_mp_tac (full_beta write_step_keep_destination) >>
    match_mp_tac (full_beta write_step_readonly_suffix) >> prove_readonly_suffix_tac) >> gen_tac >> BETA_TAC;

val write_roots_readonly_at_bind_tac = write_roots_readonly_at_bind_for ``dst:operand``;

Triviality write_step_word_copy_to_memory_roots:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:string``] value_only_write_step) last
    (^value_only_write_at P first last func ce reserved dst)
    (compile_word_copy_loop_base src dst count_op load_loc LocMemory ctor imm)
    (\u. ^value_only_write_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [compile_word_copy_loop_base_def, word_scale_def, LET_THM,
    comp_ignore_bind_def] >> BETA_TAC >>
  PURE_REWRITE_TAC [DECIDE ``(32:num) <> 1``, COND_CLAUSES] >>
  ntac 10 write_roots_readonly_at_bind_tac >>
  write_roots_bind_tac ``:operand`` `\v. ^value_only_write_at P first last func ce reserved dst` >>
  conj_tac >- (match_mp_tac (full_beta write_step_keep_destination) >>
    match_mp_tac (full_beta write_step_readonly_suffix) >>
    MATCH_ACCEPT_TAC (full_beta no_write_or_invoke_word_copy_source_address)) >>
  gen_tac >>
  write_roots_bind_tac ``:operand`` `\v. ^value_only_write_at P first last func ce reserved dst` >>
  conj_tac >- (match_mp_tac (full_beta write_step_keep_destination) >>
    match_mp_tac (full_beta write_step_readonly_suffix) >>
    MATCH_ACCEPT_TAC (full_beta no_write_or_invoke_ptr_load)) >>
  gen_tac >>
  write_roots_bind_tac ``:operand`` `\addr. ^value_only_write_at P first last func ce reserved addr` >>
  conj_tac
  >- (write_roots_bind_tac ``:operand`` `\off roots st.
        (^value_only_write_invariant P first last func ce reserved roots st /\
         ^write_scalar P func (FST roots) off) /\ ^separated_write_operand P func roots dst` >>
      conj_tac
      >- (match_mp_tac (full_beta (Q.INST [
            `pre` |-> `^value_only_write_invariant P first last func ce reserved`,
            `post` |-> `\off roots st. ^value_only_write_invariant P first last func ce reserved roots st /\
                                      ^write_scalar P func (FST roots) off`]
            (INST_TYPE [alpha |-> ``:operand``] write_step_keep_destination_frame))) >>
          conj_tac >- (rpt gen_tac >> DISCH_THEN ACCEPT_TAC) >>
          conj_tac >- (rpt gen_tac >> DISCH_THEN (ACCEPT_TAC o CONJUNCT1)) >>
          match_mp_tac (full_beta write_step_mul_roots) >> asm_rewrite_tac[]) >>
      qx_gen_tac `off` >> ho_match_mp_tac (full_beta (Q.INST [
        `pre'` |-> `\roots st. ^value_only_write_at P first last func ce reserved dst roots st /\
                              ^write_scalar P func (FST roots) off`,
        `post'` |-> `\addr. ^value_only_write_at P first last func ce reserved addr`]
        (INST_TYPE [alpha |-> ``:operand``] write_step_consequence_roots))) >>
      conj_tac >- (rpt gen_tac >> CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
        disch_then (fn th => ACCEPT_TAC (CONJ (CONJ (CONJUNCT1 (CONJUNCT1 th)) (CONJUNCT2 th))
          (CONJUNCT2 (CONJUNCT1 th))))) >>
      conj_tac >| [ALL_TAC, rpt gen_tac >> DISCH_THEN ACCEPT_TAC] >>
      match_mp_tac (full_beta write_step_address_add) >> asm_rewrite_tac[]) >>
  qx_gen_tac `addr` >> PURE_REWRITE_TAC [compile_ptr_store_def] >>
  write_roots_bind_tac ``:unit`` `\v. ^value_only_write_at P first last func ce reserved addr` >>
  conj_tac >- (match_mp_tac (full_beta write_step_emit_void_at_roots) >>
    simp[mem_write_ops_def, mk_inst_def]) >>
  gen_tac >> ho_match_mp_tac (full_beta (Q.INST [
    `pre'` |-> `^value_only_write_invariant P first last func ce reserved`,
    `post'` |-> `\v. ^value_only_write_invariant P first last func ce reserved`]
    (INST_TYPE [alpha |-> ``:string``] write_step_consequence_roots))) >>
  conj_tac >- (rpt gen_tac >> DISCH_THEN (ACCEPT_TAC o CONJUNCT1)) >>
  conj_tac >| [ALL_TAC, rpt gen_tac >> DISCH_THEN ACCEPT_TAC] >>
  match_mp_tac (full_beta write_step_readonly_suffix) >>
  ntac 3 (match_mp_tac (full_beta (Q.INST [`ok` |-> `^no_write_or_invoke`]
    instruction_suffix_bind)) >> conj_tac >- prove_readonly_suffix_tac >> gen_tac >> BETA_TAC) >>
  prove_readonly_suffix_tac
QED

Triviality write_step_immutable_copy_to_memory:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  !n off. ^(inst [alpha |-> ``:unit``] write_step) last
    (^write_at P first last func ce reserved dst)
    (compile_imm_copy_to_memory ctor imm src dst n off)
    (\u. ^write_at P first last func ce reserved dst)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >> Induct
  >- (PURE_REWRITE_TAC [compile_imm_copy_to_memory_def] >> gen_tac >>
      MATCH_ACCEPT_TAC (full_beta (Q.INST [
        `pre` |-> `^value_only_write_at P first last func ce reserved dst`]
        write_step_return_frame_roots))) >>
  qx_gen_tac `off` >> PURE_ONCE_REWRITE_TAC [compile_imm_copy_to_memory_def] >>
  write_roots_bind_tac ``:operand`` `\v. ^value_only_write_at P first last func ce reserved dst` >>
  conj_tac
  >- (match_mp_tac (full_beta write_step_keep_destination) >>
      match_mp_tac (full_beta write_step_readonly_suffix) >>
      MATCH_ACCEPT_TAC (full_beta no_write_or_invoke_lit_byte_offset)) >>
  qx_gen_tac `src_op` >>
  qabbrev_tac `both = \dst_op roots st. ^value_only_write_at P first last func ce reserved dst_op roots st /\
                                        ^separated_write_operand P func roots dst` >>
  write_roots_bind_tac ``:operand`` `both` >> conj_tac
  >- (qunabbrev_tac `both` >> CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
      ho_match_mp_tac (full_beta (Q.INST [
        `pre'` |-> `\roots st. ^value_only_write_at P first last func ce reserved dst roots st /\
                              ^separated_write_operand P func roots dst`,
        `post'` |-> `\v roots st. ^value_only_write_at P first last func ce reserved v roots st /\
                                 ^separated_write_operand P func roots dst`]
        (INST_TYPE [alpha |-> ``:operand``] write_step_consequence_roots))) >>
      conj_tac >- (rpt gen_tac >> disch_tac >> conj_tac >- first_assum ACCEPT_TAC >>
        first_assum (ACCEPT_TAC o CONJUNCT2)) >>
      conj_tac >| [ALL_TAC, rpt gen_tac >> DISCH_THEN ACCEPT_TAC] >>
      write_roots_keep_at_tac ``:operand`` ``dst:operand`` ``v:operand`` >>
      match_mp_tac (full_beta write_step_lit_byte_offset) >> asm_rewrite_tac[]) >>
  qx_gen_tac `dst_op` >>
  write_roots_bind_tac ``:operand`` `\v. both (dst_op:operand)` >> conj_tac
  >- (qunabbrev_tac `both` >> CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
      write_roots_keep_at_tac ``:operand`` ``dst_op:operand`` ``dst_op:operand`` >>
      match_mp_tac (full_beta write_step_keep_destination) >>
      match_mp_tac (full_beta write_step_readonly_suffix) >>
      MATCH_ACCEPT_TAC (full_beta (PURE_REWRITE_RULE [compile_ptr_load_def]
        (Q.INST [`loc` |-> `LocCode`] no_write_or_invoke_ptr_load)))) >>
  qx_gen_tac `loaded` >>
  write_roots_ignore_tac `both (dst_op:operand)` >> conj_tac
  >- (qunabbrev_tac `both` >> CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
      write_roots_keep_at_tac ``:unit`` ``dst_op:operand`` ``dst_op:operand`` >>
      match_mp_tac (full_beta write_step_emit_void_at_roots) >>
      simp[mem_write_ops_def, mk_inst_def]) >>
  ho_match_mp_tac (full_beta (Q.INST [
    `pre'` |-> `^value_only_write_at P first last func ce reserved dst`,
    `post'` |-> `\v. ^value_only_write_at P first last func ce reserved dst`]
    (INST_TYPE [alpha |-> ``:unit``] write_step_consequence_roots))) >>
  conj_tac >- (qunabbrev_tac `both` >> CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> rpt gen_tac >>
    DISCH_THEN (fn th => ACCEPT_TAC (CONJ (CONJUNCT1 (CONJUNCT1 th)) (CONJUNCT2 th)))) >>
  conj_tac >- first_assum (MATCH_ACCEPT_TAC o SPEC_ALL) >>
  rpt gen_tac >> DISCH_THEN ACCEPT_TAC
QED

val write_base_invariant = value_only_write_invariant;

Triviality write_step_at_return_after:
  ^write_step last (^write_at P first last func ce reserved dst) m
    (\u. ^write_at P first last func ce reserved dst) ==>
  ^(inst [alpha |-> beta] write_step) last (^write_at P first last func ce reserved dst)
    (comp_ignore_bind m (comp_return result))
    (\v. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> disch_tac >>
  ho_match_mp_tac (full_beta (Q.INST [
    `midpost` |-> `^write_at P first last func ce reserved dst`]
    write_step_ignore_bind)) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  ho_match_mp_tac (full_beta (Q.INST [
    `pre'` |-> `^write_at P first last func ce reserved dst`,
    `post'` |-> `\v. ^write_at P first last func ce reserved dst`]
    write_step_consequence)) >>
  conj_tac >- (rpt gen_tac >> DISCH_THEN ACCEPT_TAC) >>
  conj_tac >| [ALL_TAC, rpt gen_tac >> DISCH_THEN (ACCEPT_TAC o CONJUNCT1)] >>
  MATCH_ACCEPT_TAC (full_beta (Q.INST [`pre` |-> `^write_at P first last func ce reserved dst`]
    write_step_return_frame))
QED

val write_roots_return_tac = MATCH_ACCEPT_TAC (full_beta (Q.INST [
  `pre` |-> `^value_only_write_invariant P first last func ce reserved`]
  write_step_return_frame_roots));

fun write_roots_forget_at_tac dst_op =
  ho_match_mp_tac (full_beta (Q.INST [
    `pre'` |-> `^value_only_write_at P first last func ce reserved ^dst_op`,
    `post'` |-> `\v. ^value_only_write_at P first last func ce reserved ^dst_op`]
    write_step_consequence_roots)) >>
  conj_tac >- (rpt gen_tac >> DISCH_THEN ACCEPT_TAC) >>
  conj_tac >| [ALL_TAC, rpt gen_tac >> DISCH_THEN (ACCEPT_TAC o CONJUNCT1)];

Triviality write_step_ensure_in_memory:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:operand``] write_step) last
    (^write_base_invariant P first last func ce reserved)
    (compile_ensure_in_memory src loc bytes words ctor imm)
    (\v. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >> Cases_on `loc` >>
  PURE_REWRITE_TAC [compile_ensure_in_memory_def, TypeBase.case_def_of ``:data_location``, LET_THM] >>
  BETA_TAC >- write_roots_return_tac >>
  all_tac >~ [`emit_op CALLDATALOAD`] >-
    (write_roots_bind_tac ``:operand`` `\v. ^value_only_write_invariant P first last func ce reserved` >>
     conj_tac >- (match_mp_tac (full_beta write_step_readonly_suffix) >>
       MATCH_ACCEPT_TAC (no_write_or_invoke_emit_rule `CALLDATALOAD`)) >>
     gen_tac >>
     write_roots_bind_tac ``:buffer`` `\buf. ^value_only_write_at P first last func ce reserved buf.buf_operand` >>
     conj_tac >- (match_mp_tac (full_beta write_step_alloc_buffer_roots) >> asm_rewrite_tac[]) >>
     qx_gen_tac `buf` >>
     write_roots_ignore_tac `^value_only_write_at P first last func ce reserved buf.buf_operand` >>
     conj_tac >- (match_mp_tac (full_beta write_step_emit_void_at_roots) >> simp[mem_write_ops_def, mk_inst_def]) >>
     write_roots_bind_tac ``:operand`` `\dst. ^value_only_write_at P first last func ce reserved dst` >>
     conj_tac >- (match_mp_tac (full_beta write_step_add_literal) >> asm_rewrite_tac[]) >>
     qx_gen_tac `data_ptr` >>
     write_roots_bind_tac ``:operand`` `\v. ^value_only_write_at P first last func ce reserved data_ptr` >>
     conj_tac >- (match_mp_tac (full_beta write_step_keep_destination) >>
       match_mp_tac (full_beta write_step_readonly_suffix) >> simp[no_write_or_invoke_emit_rule `ADD`]) >>
     gen_tac >>
     write_roots_ignore_tac `^value_only_write_invariant P first last func ce reserved` >>
     conj_tac >- (write_roots_forget_at_tac ``data_ptr:operand`` >>
       match_mp_tac (full_beta write_step_emit_void_at_roots) >> simp[mem_write_ops_def, mk_inst_def]) >>
     write_roots_return_tac) >>
  (write_roots_bind_tac ``:buffer`` `\buf. ^value_only_write_at P first last func ce reserved buf.buf_operand` >>
   conj_tac >- (match_mp_tac (full_beta write_step_alloc_buffer_roots) >> asm_rewrite_tac[]) >>
   qx_gen_tac `buf` >>
   write_roots_ignore_tac `^value_only_write_invariant P first last func ce reserved` >>
   conj_tac >| [ALL_TAC, write_roots_return_tac]) >>
  all_tac >~ [`compile_imm_copy_to_memory`] >-
    (write_roots_forget_at_tac ``(buf:buffer).buf_operand`` >>
     match_mp_tac (full_beta write_step_immutable_copy_to_memory) >> asm_rewrite_tac[]) >>
  PURE_REWRITE_TAC [compile_storage_to_memory_def, compile_transient_to_memory_def,
    compile_word_copy_loop_def, compile_word_copy_loop_op_def] >>
  IF_CASES_TAC >> PURE_ASM_REWRITE_TAC [COND_CLAUSES] >>
  REPEAT (all_tac >~ [`compile_word_copy_loop_base`] >-
    (write_roots_ignore_tac `^value_only_write_invariant P first last func ce reserved` >>
     conj_tac >- (match_mp_tac (full_beta write_step_word_copy_to_memory_roots) >> asm_rewrite_tac[]) >>
     write_roots_return_tac)) >>
  (write_roots_bind_tac ``:operand`` `\v. ^value_only_write_at P first last func ce reserved buf.buf_operand` >>
   conj_tac >- (match_mp_tac (full_beta write_step_keep_destination) >>
     match_mp_tac (full_beta write_step_readonly_suffix) >>
     simp (map no_write_or_invoke_emit_rule [`SLOAD`, `TLOAD`])) >>
   gen_tac >> write_roots_forget_at_tac ``(buf:buffer).buf_operand`` >>
   match_mp_tac (full_beta write_step_emit_void_at_roots) >> simp[mem_write_ops_def, mk_inst_def])
QED

val write_base_nonwriting = write_step_readonly_suffix;

val write_base_return_tac =
  MATCH_ACCEPT_TAC (full_beta (Q.INST [
    `pre` |-> `^write_base_invariant P first last func ce reserved`]
    write_step_return_frame));

Triviality write_step_unwrap_value:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:operand``] write_step) last
    (^write_base_invariant P first last func ce reserved) (unwrap_value cenv vv)
    (\v. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  Cases_on `vv` >> PURE_REWRITE_TAC [exprLoweringTheory.unwrap_value_def, LET_THM] >> BETA_TAC
  >- write_roots_return_tac >>
  IF_CASES_TAC
  >- (match_mp_tac (full_beta write_step_readonly_suffix) >>
      MATCH_ACCEPT_TAC (full_beta no_write_or_invoke_ptr_load)) >>
  rename1 `p.ptr_location` >> Cases_on `p.ptr_location` >>
  PURE_ASM_REWRITE_TAC [TypeBase.case_def_of ``:data_location``] >>
  REPEAT (all_tac >~ [`comp_return _`] >- write_roots_return_tac) >>
  match_mp_tac (full_beta write_step_ensure_in_memory) >> asm_rewrite_tac[]
QED

fun prove_store_suffix_tac code facts =
  rpt gen_tac >> strip_tac >> drule code >> strip_tac >>
  qpat_assum `same_blocks st next` (fn blocks =>
    `added_insts st next = emitted_insts st next` by
      SIMP_TAC (srw_ss()) [REWRITE_RULE [same_blocks_def] blocks, added_insts_def, emitted_insts_def,
         state_insts_def, all_blocks_def, FLAT_APPEND, rich_listTheory.DROP_APPEND]) >>
  qpat_assum `added_insts st next = _` SUBST1_TAC >>
  qpat_assum `emitted_insts st next = _` SUBST1_TAC >>
  qpat_assum `!d. dst = Var d ==> !r. _` (fn sep =>
    SIMP_TAC (srw_ss())
      (sep :: listTheory.EVERY_DEF :: COND_RAND :: mk_inst_def :: mem_write_ops_def :: facts));

val write_at_with_frame = ``\P first last func ce reserved dst frame roots st.
  (^value_only_write_invariant P first last func ce reserved roots st /\ frame roots) /\
  ^separated_write_operand P func roots dst``;

Triviality write_step_copy_at_offset_frame_roots:
  ^(inst [alpha |-> ``:operand``] value_only_write_step) last
    (^write_at_with_frame P first last func ce reserved dst frame)
    m (\d. ^value_only_write_at P first last func ce reserved d) /\
  (!d. ^(inst [alpha |-> beta] value_only_write_step) last
    (^value_only_write_at P first last func ce reserved d) (k d)
    (\v. ^value_only_write_at P first last func ce reserved d)) ==>
  ^(inst [alpha |-> beta] value_only_write_step) last
    (^write_at_with_frame P first last func ce reserved dst frame) (comp_bind m k)
    (\v. ^value_only_write_at P first last func ce reserved dst)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) >>
  qabbrev_tac `both = \d roots st. ^value_only_write_at P first last func ce reserved d roots st /\
                              ^separated_write_operand P func roots dst` >>
  write_roots_bind_tac ``:operand`` `both` >> conj_tac
  >- (ho_match_mp_tac (full_beta (Q.INST [
        `pre'` |-> `\roots st. ^write_at_with_frame P first last func ce reserved dst frame roots st /\
                              ^separated_write_operand P func roots dst`,
        `post'` |-> `both`]
        (INST_TYPE [alpha |-> ``:operand``] write_step_consequence_roots))) >>
      conj_tac >- (rpt gen_tac >> DISCH_THEN (fn th => ACCEPT_TAC (CONJ th (CONJUNCT2 th)))) >>
      conj_tac >| [ALL_TAC, rpt gen_tac >> DISCH_THEN ACCEPT_TAC] >>
      qunabbrev_tac `both` >> CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
      match_mp_tac (full_beta (Q.INST [
        `pre` |-> `^write_at_with_frame P first last func ce reserved dst frame`,
        `post` |-> `\v. ^value_only_write_at P first last func ce reserved v`]
        (INST_TYPE [alpha |-> ``:operand``] write_step_keep_destination_frame))) >>
      conj_tac >- (rpt gen_tac >> DISCH_THEN (ACCEPT_TAC o CONJUNCT1 o CONJUNCT1)) >>
      conj_tac >- (rpt gen_tac >> DISCH_THEN (ACCEPT_TAC o CONJUNCT1)) >>
      first_assum ACCEPT_TAC) >>
  qx_gen_tac `d` >>
  ho_match_mp_tac (full_beta (Q.INST [`pre'` |-> `both (d:operand)`, `post'` |-> `\v. both (d:operand)`]
    write_step_consequence_roots)) >>
  conj_tac >- (rpt gen_tac >> DISCH_THEN ACCEPT_TAC) >>
  conj_tac
  >- (qunabbrev_tac `both` >> CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
      write_roots_keep_at_tac ``:'b`` ``d:operand`` ``d:operand`` >>
      first_assum (MATCH_ACCEPT_TAC o SPEC_ALL)) >>
  qunabbrev_tac `both` >> CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  rpt gen_tac >> DISCH_THEN (fn th => ACCEPT_TAC (CONJ (CONJUNCT1 (CONJUNCT1 th)) (CONJUNCT2 th)))
QED

val write_step_copy_at_offset_roots = REWRITE_RULE [combinTheory.K_THM, AND_CLAUSES]
  (full_beta (Q.INST [`frame` |-> `K T`] write_step_copy_at_offset_frame_roots));

fun write_roots_indexed_copy_tac dst_op =
  write_roots_readonly_at_bind_for dst_op >>
  write_roots_bind_tac ``:operand`` `\off.
    ^write_at_with_frame P first last func ce reserved ^dst_op (\roots. ^write_scalar P func (FST roots) off)` >>
  conj_tac
  >- (match_mp_tac (full_beta (Q.INST [
        `pre` |-> `^value_only_write_invariant P first last func ce reserved`,
        `post` |-> `\off roots st. ^value_only_write_invariant P first last func ce reserved roots st /\
                                  ^write_scalar P func (FST roots) off`]
        (INST_TYPE [alpha |-> ``:operand``] write_step_keep_destination_frame))) >>
      conj_tac >- (rpt gen_tac >> DISCH_THEN ACCEPT_TAC) >>
      conj_tac >- (rpt gen_tac >> DISCH_THEN (ACCEPT_TAC o CONJUNCT1)) >>
      match_mp_tac (full_beta write_step_mul_roots) >> asm_rewrite_tac[]) >>
  qx_gen_tac `dst_off` >>
  write_roots_bind_tac ``:operand`` `\v.
    ^write_at_with_frame P first last func ce reserved ^dst_op (\roots. ^write_scalar P func (FST roots) dst_off)` >>
  conj_tac
  >- (match_mp_tac (full_beta (Q.INST [
        `pre` |-> `\roots st. ^value_only_write_invariant P first last func ce reserved roots st /\
                             ^write_scalar P func (FST roots) dst_off`,
        `post` |-> `\v roots st. ^value_only_write_invariant P first last func ce reserved roots st /\
                                 ^write_scalar P func (FST roots) dst_off`]
        (INST_TYPE [alpha |-> ``:operand``] write_step_keep_destination_frame))) >>
      ntac 2 (conj_tac >- (rpt gen_tac >> DISCH_THEN (ACCEPT_TAC o CONJUNCT1))) >>
      match_mp_tac (full_beta (Q.INST [`frame` |-> `\issued. ^write_scalar P func issued dst_off`]
        write_step_readonly_suffix_frame)) >> prove_readonly_suffix_tac) >>
  gen_tac >> BETA_TAC >>
  ho_match_mp_tac (full_beta (Q.INST [`frame` |-> `\issued. ^write_scalar P func issued dst_off`]
    write_step_copy_at_offset_frame_roots)) >>
  conj_tac
  >- (ho_match_mp_tac (full_beta (Q.INST [
        `pre'` |-> `\roots st. ^value_only_write_at P first last func ce reserved ^dst_op roots st /\
                              ^write_scalar P func (FST roots) dst_off`,
        `post'` |-> `\d. ^value_only_write_at P first last func ce reserved d`]
        (INST_TYPE [alpha |-> ``:operand``] write_step_consequence_roots))) >>
      conj_tac >- (rpt gen_tac >> CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
        disch_then (fn th => ACCEPT_TAC (CONJ (CONJ (CONJUNCT1 (CONJUNCT1 th)) (CONJUNCT2 th))
          (CONJUNCT2 (CONJUNCT1 th))))) >>
      conj_tac >| [ALL_TAC, rpt gen_tac >> DISCH_THEN ACCEPT_TAC] >>
      match_mp_tac (full_beta write_step_address_add) >> asm_rewrite_tac[]) >>
  qx_gen_tac `dst_elem`;

fun write_roots_typed_loop_tac dst_op =
  ntac 11 (write_roots_readonly_at_bind_for dst_op) >>
  write_roots_indexed_copy_tac dst_op >>
  write_roots_bind_tac ``:unit`` `\v. ^value_only_write_at P first last func ce reserved dst_elem` >>
  conj_tac >- FIRST [FIRST_ASSUM MATCH_ACCEPT_TAC, FIRST_ASSUM guarded_write_step_tac] >>
  gen_tac >> BETA_TAC >>
  ntac 4 (write_roots_readonly_at_bind_for ``dst_elem:operand``) >>
  MATCH_ACCEPT_TAC (full_beta (Q.INST [
    `pre` |-> `^value_only_write_at P first last func ce reserved dst_elem`]
    write_step_return_frame_roots));

val write_roots_at_return_tac = MATCH_ACCEPT_TAC (full_beta (Q.INST [
  `pre` |-> `^value_only_write_at P first last func ce reserved dst`]
  write_step_return_frame_roots));

fun write_roots_store_tac goal =
  close_write_tac (match_mp_tac (full_beta write_step_emit_void_at_roots) >>
    simp[mk_inst_def, mem_write_ops_def]) goal;

Triviality write_step_typed_member_roots:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  (!d s. ^(inst [alpha |-> ``:unit``] value_only_write_step) last
      (^value_only_write_at P first last func ce reserved d) (copy d s)
      (\u. ^value_only_write_at P first last func ce reserved d)) /\
  ^(inst [alpha |-> ``:unit``] value_only_write_step) last
    (^value_only_write_at P first last func ce reserved dst) tail
    (\u. ^value_only_write_at P first last func ce reserved dst) ==>
  ^(inst [alpha |-> ``:unit``] value_only_write_step) last
    (^value_only_write_at P first last func ce reserved dst)
    (do d <- compile_with_byte_offset dst dst_off;
        s <- compile_with_byte_offset src src_off;
        u <- copy d s;
        tail
     od)
    (\u. ^value_only_write_at P first last func ce reserved dst)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 3 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  mp_tac (full_beta (Q.INST [
    `pre` |-> `^value_only_write_at P first last func ce reserved dst`,
    `post` |-> `\u. ^value_only_write_at P first last func ce reserved dst`,
    `final` |-> `\u. ^value_only_write_at P first last func ce reserved dst`,
    `m` |-> `do d <- compile_with_byte_offset dst dst_off;
                s <- compile_with_byte_offset src src_off; copy d s od`,
    `k` |-> `\u. (tail : unit compiler)`]
    (INST_TYPE [alpha |-> ``:unit``, beta |-> ``:unit``] write_step_bind_roots))) >>
  impl_tac
  >- (conj_tac >| [ALL_TAC, gen_tac >> first_assum ACCEPT_TAC] >>
      ho_match_mp_tac (full_beta write_step_copy_at_offset_roots) >>
      conj_tac >- (match_mp_tac (full_beta write_step_byte_offset) >> asm_rewrite_tac[]) >>
      qx_gen_tac `d` >>
      write_roots_bind_tac ``:operand`` `\s. ^value_only_write_at P first last func ce reserved d` >>
      conj_tac
      >- (match_mp_tac (full_beta write_step_keep_destination) >>
          match_mp_tac (full_beta write_step_readonly_suffix) >>
          Cases_on `src_off` >> PURE_REWRITE_TAC [compile_with_byte_offset_clauses] >>
          simp[added_insts_return_every, no_write_or_invoke_emit_rule `ADD`]) >>
      qx_gen_tac `s` >> first_assum (qspecl_then [`d`, `s`] ACCEPT_TAC)) >>
  REPEAT (CHANGED_TAC (PURE_REWRITE_TAC [comp_bind_assoc] >> CONV_TAC (TOP_DEPTH_CONV BETA_CONV))) >>
  DISCH_THEN ACCEPT_TAC
QED

val typed_write_roots_step_tac = FIRST [
  CHANGED_TAC (PURE_REWRITE_TAC [LET_THM] >> CONV_TAC (TOP_DEPTH_CONV BETA_CONV)),
  FIRST_ASSUM MATCH_ACCEPT_TAC,
  FIRST_ASSUM guarded_write_step_tac,
  write_action_cases_tac,
  write_roots_at_return_tac,
  write_roots_store_tac,
  FIRST (map (MATCH_ACCEPT_TAC o full_beta)
    [write_step_copy_memory, write_step_store_bytestring]),
  (ho_match_mp_tac (full_beta write_step_typed_member_roots) >>
   ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >> conj_tac),
  CHANGED_TAC (PURE_REWRITE_TAC [comp_ignore_bind_def] >> CONV_TAC (TOP_DEPTH_CONV BETA_CONV)),
  (ho_match_mp_tac (full_beta write_step_copy_at_offset_roots) >>
    conj_tac >- (FIRST (map (match_mp_tac o full_beta)
      [write_step_add_literal, write_step_byte_offset]) >> asm_rewrite_tac[]) >>
    gen_tac),
  (write_roots_ignore_tac `^value_only_write_at P first last func ce reserved dst` >>
    conj_tac >- write_roots_store_tac),
  (write_roots_bind_tac ``:unit`` `\v. ^value_only_write_at P first last func ce reserved dst` >>
    conj_tac >- write_roots_store_tac >> gen_tac >> BETA_TAC),
  close_write_tac (match_mp_tac (full_beta write_step_keep_destination) >>
    match_mp_tac (full_beta write_step_readonly_suffix) >> prove_readonly_suffix_tac),
  write_roots_readonly_at_bind_tac,
  introduce_write_step_tac];

Triviality write_step_lower_value:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  ^(inst [alpha |-> ``:vyper_value``] write_step) last
    (^write_base_invariant P first last func ce reserved) (cfn cenv ty e)
    (\v. ^write_base_invariant P first last func ce reserved) ==>
  ^(inst [alpha |-> ``:operand``] write_step) last
    (^write_base_invariant P first last func ce reserved) (lower_value cfn cenv ty e)
    (\v. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 2 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  PURE_REWRITE_TAC [exprLoweringTheory.lower_value_def] >>
  ho_match_mp_tac (full_beta (Q.INST [
    `post` |-> `\v. ^write_base_invariant P first last func ce reserved`]
    (INST_TYPE [alpha |-> ``:vyper_value``, beta |-> ``:operand``] write_step_bind))) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  gen_tac >> match_mp_tac (full_beta write_step_unwrap_value) >> simp[]
QED

fun write_bind_tac result_ty post =
  ho_match_mp_tac (full_beta (Q.INST [`post` |-> post]
    (INST_TYPE [alpha |-> result_ty] write_step_bind)));

val write_ignore_tac = fn post =>
  ho_match_mp_tac (full_beta (Q.INST [`midpost` |-> post] write_step_ignore_bind));

Triviality write_step_stage_intcall_args:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  !es flags tys.
    (!e. MEM e es ==> ^(inst [alpha |-> ``:vyper_value``] value_only_write_step) last
      (^value_only_write_invariant P first last func ce reserved) (cfn cenv (expr_type e) e)
      (\v. ^value_only_write_invariant P first last func ce reserved)) ==>
    ^(inst [alpha |-> ``:operand list``] value_only_write_step) last
      (^value_only_write_invariant P first last func ce reserved)
      (compile_stage_intcall_args cfn cenv es flags tys)
      (\v. ^value_only_write_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >> Induct
  >- (PURE_REWRITE_TAC [exprLoweringTheory.compile_stage_intcall_args_def] >>
      rpt gen_tac >> disch_tac >> write_roots_return_tac) >>
  rpt gen_tac >> strip_tac >> rename1 `e :: es` >>
  qpat_x_assum `!ex. MEM ex ((e:expr)::es) ==> _`
    (fn th =>
      let
        val step = REWRITE_RULE [MEM] (Q.SPEC `e` th)
        val elem = #1 (dest_forall (concl th))
        val at_tail = GEN elem (CONJUNCT2 (REWRITE_RULE [MEM, DISJ_IMP_THM] (SPEC elem th)))
      in
        assume_tac step >> assume_tac at_tail
      end) >>
  `!fs ts. ^(inst [alpha |-> ``:operand list``] value_only_write_step) last
     (^value_only_write_invariant P first last func ce reserved)
     (compile_stage_intcall_args cfn cenv es fs ts)
     (\v. ^value_only_write_invariant P first last func ce reserved)` by
    (CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> rpt gen_tac >>
     qpat_assum `!fs ts. _ ==> _` (qspecl_then [`fs`, `ts`] match_mp_tac) >>
     first_assum ACCEPT_TAC) >>
  Cases_on `flags` >> Cases_on `tys` >>
  TRY (rename1 `compile_stage_intcall_args cfn cenv (_::_) (is_stack::_) (_::_)` >>
       Cases_on `is_stack`) >>
  PURE_REWRITE_TAC [exprLoweringTheory.compile_stage_intcall_args_def, LET_THM] >> BETA_TAC >>
  (write_roots_bind_tac ``:vyper_value`` `\v. ^value_only_write_invariant P first last func ce reserved` >> conj_tac
   >- first_assum ACCEPT_TAC >> qx_gen_tac `vv`) >>
  all_tac >~ [`compile_alloc_buffer`] >-
    (write_roots_bind_tac ``:buffer`` `\buf. ^value_only_write_at P first last func ce reserved buf.buf_operand` >> BETA_TAC >>
     conj_tac
     >- (match_mp_tac (full_beta write_step_alloc_buffer_roots) >> simp[]) >>
     qx_gen_tac `buf` >>
     write_roots_bind_tac ``:operand`` `\v. ^value_only_write_at P first last func ce reserved buf.buf_operand` >>
     conj_tac
     >- (match_mp_tac (full_beta write_step_keep_destination) >>
         match_mp_tac (full_beta write_step_unwrap_value) >> asm_rewrite_tac[]) >>
     qx_gen_tac `v` >>
     write_roots_ignore_tac `^value_only_write_at P first last func ce reserved buf.buf_operand` >>
     conj_tac
     >- (REPEAT write_action_cases_tac >>
         FIRST [write_roots_store_tac,
           match_mp_tac (full_beta write_step_store_memory) >> asm_rewrite_tac[],
           (write_roots_ignore_tac `^value_only_write_at P first last func ce reserved buf.buf_operand` >>
            conj_tac
            >- MATCH_ACCEPT_TAC (full_beta write_step_store_bytestring) >>
            MATCH_ACCEPT_TAC (full_beta (Q.INST [`pre` |->
              `^value_only_write_at P first last func ce reserved buf.buf_operand`]
              (INST_TYPE [alpha |-> ``:unit``] write_step_return_frame_roots))))]) >>
     ho_match_mp_tac (full_beta (Q.INST [
       `pre'` |-> `^value_only_write_invariant P first last func ce reserved`,
       `post'` |-> `\v. ^value_only_write_invariant P first last func ce reserved`]
       (INST_TYPE [alpha |-> ``:operand list``] write_step_consequence_roots))) >>
     conj_tac >- (rpt gen_tac >> DISCH_THEN (ACCEPT_TAC o CONJUNCT1)) >>
     conj_tac >| [ALL_TAC, rpt gen_tac >> DISCH_THEN ACCEPT_TAC] >>
     write_roots_bind_tac ``:operand list`` `\v. ^value_only_write_invariant P first last func ce reserved` >>
     conj_tac >- first_assum (MATCH_ACCEPT_TAC o full_beta o SPEC_ALL) >>
     gen_tac >> write_roots_return_tac) >>
  (write_roots_bind_tac ``:operand`` `\v. ^value_only_write_invariant P first last func ce reserved` >>
   conj_tac >- (match_mp_tac (full_beta write_step_unwrap_value) >> simp[]) >>
   gen_tac >>
   write_roots_bind_tac ``:operand list`` `\v. ^value_only_write_invariant P first last func ce reserved` >>
   conj_tac >- first_assum (MATCH_ACCEPT_TAC o full_beta o SPEC_ALL) >>
   gen_tac >> write_roots_return_tac)
QED

Triviality write_step_scaled_address:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:operand``] write_step) last
    (^write_at P first last func ce reserved dst)
    (do off <- emit_op MUL [index; Lit width];
        emit_op ADD [dst; off]
     od)
    (\addr. ^write_at P first last func ce reserved addr)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  ho_match_mp_tac (full_beta (Q.INST [
    `pre'` |-> `^write_at P first last func ce reserved dst`,
    `post'` |-> `\addr roots st. ^write_at P first last func ce reserved addr roots st /\
       ^separated_write_operand P func roots dst`]
    (INST_TYPE [alpha |-> ``:operand``] write_step_consequence))) >>
  conj_tac >- (rpt gen_tac >> DISCH_THEN ACCEPT_TAC) >>
  conj_tac >| [ALL_TAC, rpt gen_tac >> DISCH_THEN (ACCEPT_TAC o CONJUNCT1)] >>
  match_mp_tac (full_beta write_step_scaled_address_keep_dst) >> asm_rewrite_tac[]
QED

Triviality write_step_return_post:
  (!issued st. pre issued st ==> post v issued st) ==>
  ^write_step last pre (comp_return v) post
Proof
  simp[comp_return_def, ci_mono_refl] >> rpt strip_tac >>
  qexists_tac `issued` >> simp[]
QED

Triviality write_step_array_subscript:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke) (loader array_base) ==>
  ^(inst [alpha |-> ``:operand``] write_step) last
    (^write_at P first last func ce reserved array_base)
    (compile_array_subscript array_base idx dynamic static_count scale elem_size signed loader)
    (\addr. ^write_at P first last func ce reserved addr)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  Cases_on `dynamic` >> Cases_on `signed` >>
  PURE_REWRITE_TAC [exprLoweringTheory.compile_array_subscript_def, COND_CLAUSES,
                    LET_THM, comp_ignore_bind_def] >> BETA_TAC >>
  ntac 7 (ho_match_mp_tac (full_beta write_step_nonwriting_bind) >>
    conj_tac >- asm_simp_tac (srw_ss())
      (full_beta no_write_or_invoke_emit_void :: mk_inst_def :: mem_write_ops_def ::
       added_insts_return_every ::
       map no_write_or_invoke_emit_rule [`SLT`, `LT`, `ISZERO`, `OR`]) >>
    gen_tac) >>
  write_bind_tac ``:operand`` `\ptr. ^write_at P first last func ce reserved ptr` >>
  conj_tac >>
  FIRST [gen_tac >> match_mp_tac (full_beta write_step_scaled_address) >> simp[],
         match_mp_tac (full_beta write_step_add_literal) >> simp[],
         ho_match_mp_tac (full_beta write_step_return_post) >>
         rpt gen_tac >> DISCH_THEN ACCEPT_TAC]
QED


Triviality write_step_scalar_operand:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  ^scalar_emit P func opc operands ==>
  ^(inst [alpha |-> ``:operand``] write_step) last
    (^write_base_invariant P first last func ce reserved) (emit_op opc operands)
    (\v. ^write_at P first last func ce reserved v)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  ho_match_mp_tac (full_beta (Q.INST [
    `pre'` |-> `^write_base_invariant P first last func ce reserved`,
    `post'` |-> `\v issued st. ^write_base_invariant P first last func ce reserved issued st /\
      ^write_scalar P func (FST issued) v`]
    (INST_TYPE [alpha |-> ``:operand``] write_step_consequence))) >>
  conj_tac >- (rpt gen_tac >> DISCH_THEN ACCEPT_TAC) >> conj_tac
  >- (match_mp_tac (full_beta write_step_scalar) >> simp[]) >>
  rpt gen_tac >> disch_then (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rpt strip_tac >> gvs[] >- (irule (full_beta scalar_one_origin) >> first_assum ACCEPT_TAC) >>
  `pointer_derived_vars func {r} SUBSET fn_pv P func` by
    (simp[fn_pv_def] >> irule pointer_derived_vars_mono >>
     simp[FINITE_ptr_roots, ptr_roots_def] >> metis_tac[SUBSET_DEF]) >>
  metis_tac[SUBSET_DEF]
QED

Triviality write_step_compile_mapping_subscript:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:operand``] write_step) last
    (^write_base_invariant P first last func ce reserved)
    (compile_mapping_subscript slot key)
    (\v. ^write_at P first last func ce reserved v)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [exprLoweringTheory.compile_mapping_subscript_def, LET_THM] >> BETA_TAC >>
  write_bind_tac ``:buffer`` `\buf. ^write_at P first last func ce reserved buf.buf_operand` >>
  conj_tac >- (match_mp_tac (full_beta write_step_alloc_buffer) >> simp[]) >>
  qx_gen_tac `buf` >>
  write_ignore_tac `^write_at P first last func ce reserved buf.buf_operand` >>
  conj_tac >- (match_mp_tac (full_beta write_step_store_or_copy) >> simp[]) >>
  write_bind_tac ``:operand`` `\dst. ^write_at P first last func ce reserved dst` >>
  conj_tac >- (match_mp_tac (full_beta write_step_add_literal) >> simp[]) >>
  qx_gen_tac `dst` >>
  write_ignore_tac `^write_at P first last func ce reserved dst` >>
  conj_tac >- (match_mp_tac (full_beta write_step_store_or_copy) >> simp[]) >>
  ho_match_mp_tac (full_beta (Q.INST [
    `pre'` |-> `^write_base_invariant P first last func ce reserved`,
    `post'` |-> `\v. ^write_at P first last func ce reserved v`]
    (INST_TYPE [alpha |-> ``:operand``] write_step_consequence))) >>
  conj_tac >- (rpt gen_tac >> DISCH_THEN (ACCEPT_TAC o CONJUNCT1)) >>
  conj_tac >| [ALL_TAC, rpt gen_tac >> DISCH_THEN ACCEPT_TAC] >>
  match_mp_tac (full_beta write_step_scalar_operand) >>
  simp[mk_inst_def, mem_write_ops_def, is_pointer_preserving_op_def]
QED

Triviality no_write_bytestring_hash:
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke)
    (compile_bytestring_hash key_op)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  PURE_REWRITE_TAC [exprLoweringTheory.compile_bytestring_hash_def] >> BETA_TAC >>
  ntac 2 (ho_match_mp_tac (full_beta (Q.INST [`ok` |-> `^no_write_or_invoke`]
    (INST_TYPE [alpha |-> ``:operand``, beta |-> ``:operand``] instruction_suffix_bind))) >> conj_tac
    >- simp (map no_write_or_invoke_emit_rule [`ADD`, `MLOAD`]) >> gen_tac) >>
  MATCH_ACCEPT_TAC (no_write_or_invoke_emit_rule `SHA3`)
QED

Triviality write_step_lower_mapping_key:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  ^(inst [alpha |-> ``:vyper_value``] write_step) last
    (^write_base_invariant P first last func ce reserved) (cfn cenv (expr_type e) e)
    (\v. ^write_base_invariant P first last func ce reserved) ==>
  ^(inst [alpha |-> ``:operand``] write_step) last
    (^write_base_invariant P first last func ce reserved) (lower_mapping_key cfn cenv kt e)
    (\v. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 2 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  `^(inst [alpha |-> ``:operand``] write_step) last
    (^write_base_invariant P first last func ce reserved) (lower_value cfn cenv (expr_type e) e)
    (\v. ^write_base_invariant P first last func ce reserved)` by
    (CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
     match_mp_tac (full_beta write_step_lower_value) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  PURE_REWRITE_TAC [exprLoweringTheory.lower_mapping_key_def] >>
  IF_CASES_TAC
  >| [ALL_TAC, first_assum (ACCEPT_TAC o full_beta)] >>
  Cases_on `bytestring_literal_hash e` >>
  qpat_assum `bytestring_literal_hash _ = _`
    (fn eq => PURE_REWRITE_TAC [eq, optionTheory.option_case_def]) >>
  BETA_TAC
  >- (write_bind_tac ``:operand`` `\v. ^write_base_invariant P first last func ce reserved` >>
      conj_tac >- first_assum (ACCEPT_TAC o full_beta) >>
      gen_tac >> match_mp_tac (full_beta write_base_nonwriting) >>
      MATCH_ACCEPT_TAC (full_beta no_write_bytestring_hash)) >>
  write_base_return_tac
QED


val target_write_result_type =
  ``:(operand # data_location option # place_ty option) #
       (operand # operand # data_location) list``;

val target_write_step = inst [alpha |-> target_write_result_type] write_step;
val target_answer = mk_var ("answer", target_write_result_type);
val target_write_post = ``\P first last func ce reserved ^target_answer.
  ^write_at P first last func ce reserved (FST (FST ^target_answer))``;

Triviality write_step_target_address_return:
  ^target_write_step last (^write_at P first last func ce reserved dst)
    (comp_return ((dst, loc, ty), trace))
    (^target_write_post P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  ho_match_mp_tac (full_beta (Q.INST [
    `pre` |-> `^write_at P first last func ce reserved dst`,
    `post` |-> `^target_write_post P first last func ce reserved`]
    (INST_TYPE [alpha |-> target_write_result_type] write_step_return_post))) >>
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  PURE_REWRITE_TAC [pairTheory.FST] >> rpt gen_tac >> DISCH_THEN ACCEPT_TAC
QED

Triviality write_step_target_literal_return:
  ^target_write_step last (^write_base_invariant P first last func ce reserved)
    (comp_return ((Lit word, loc, ty), trace))
    (^target_write_post P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  ho_match_mp_tac (full_beta (Q.INST [
    `pre` |-> `^write_base_invariant P first last func ce reserved`,
    `post` |-> `^target_write_post P first last func ce reserved`]
    (INST_TYPE [alpha |-> target_write_result_type] write_step_return_post))) >>
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  PURE_REWRITE_TAC [pairTheory.FST] >> rpt gen_tac >> disch_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  SIMP_TAC bool_ss [TypeBase.distinct_of ``:operand``]
QED

Triviality write_step_target_local_return:
  FLOOKUP ce.ce_vars nm = SOME (PtrVar dst n) ==>
  ^target_write_step last (^write_base_invariant P first last func ce reserved)
    (comp_return ((dst, loc, ty), trace))
    (^target_write_post P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  ho_match_mp_tac (full_beta (Q.INST [
    `pre` |-> `^write_base_invariant P first last func ce reserved`,
    `post` |-> `^target_write_post P first last func ce reserved`]
    (INST_TYPE [alpha |-> target_write_result_type] write_step_return_post))) >>
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  PURE_REWRITE_TAC [pairTheory.FST] >>
  map_every qx_gen_tac [`roots`, `st`] >>
  disch_then (fn th => ASSUME_TAC th >> ASSUME_TAC (CONJUNCT1 th) >> ASSUME_TAC (CONJUNCT1 (funpow 3 CONJUNCT2 th))) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac
  >- (match_mp_tac (full_beta (Q.INST [`name` |-> `nm`, `sz` |-> `n`,
        `ce` |-> `ce`, `first` |-> `first`, `last` |-> `last`, `st` |-> `st`,
        `reserved` |-> `reserved`] write_root_invariant_lookup_memory)) >>
      conj_tac >> first_assum ACCEPT_TAC) >>
  qx_gen_tac `v` >> disch_then SUBST_ALL_TAC >>
  qpat_assum `!name v sz. FLOOKUP ce.ce_vars name = SOME (PtrVar (Var v) sz) ==> _`
    (qspecl_then [`nm`, `v`, `n`] match_mp_tac) >> first_assum ACCEPT_TAC
QED

fun target_return_after_tac step_tac =
  write_bind_tac ``:operand`` `\dst. ^write_at P first last func ce reserved dst` >>
  conj_tac >- step_tac >>
  gen_tac >> MATCH_ACCEPT_TAC (full_beta write_step_target_address_return);

fun target_subscript_tac (tuple_tac, array_tac, mapping_tac) (goal as (_, concl)) =
  let
    val first_action = rand (rator (write_action concl))
    val {Name, ...} = dest_thy_const (fst (strip_comb first_action))
  in
    (case Name of
       "compile_tuple_subscript" => tuple_tac
     | "lower_value" => array_tac
     | "lower_mapping_key" => mapping_tac
     | _ => NO_TAC) goal
  end;

Triviality write_step_compile_target_reference:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  !target.
    (!e. MEM e (target_indices target) ==> ^(inst [alpha |-> ``:vyper_value``] write_step) last
      (^write_base_invariant P first last func ce reserved) (cfn ce (expr_type e) e)
      (\v. ^write_base_invariant P first last func ce reserved)) ==>
    ^target_write_step last (^write_base_invariant P first last func ce reserved)
      (compile_target_reference cfn ce target) (^target_write_post P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  `(!e:expr. T) /\
   (!target.
    (!e. MEM e (target_indices target) ==> ^(inst [alpha |-> ``:vyper_value``] write_step) last
      (^write_base_invariant P first last func ce reserved) (cfn ce (expr_type e) e)
      (\v. ^write_base_invariant P first last func ce reserved)) ==>
    ^target_write_step last (^write_base_invariant P first last func ce reserved)
      (compile_target_reference cfn ce target) (^target_write_post P first last func ce reserved))` suffices_by
    (BETA_TAC >> simp_tac bool_ss []) >>
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  ho_match_mp_tac (TypeBase.induction_of ``:base_assignment_target``) >>
  PURE_REWRITE_TAC [supportedExprsTheory.target_indices_def, MEM, MEM_APPEND, OR_CLAUSES, AND_CLAUSES,
                    IMP_CLAUSES, FORALL_SIMP, exprLoweringTheory.compile_target_reference_def] >>
  rpt conj_tac >> rpt gen_tac
  >- (rename1 `FLOOKUP ce.ce_vars nm` >>
      Cases_on `FLOOKUP ce.ce_vars nm` >>
      TRY (rename1 `FLOOKUP _ _ = SOME vl` >> Cases_on `vl`) >>
      qpat_assum `FLOOKUP ce.ce_vars nm = _`
        (fn eq => PURE_REWRITE_TAC [eq, optionTheory.option_case_def,
            TypeBase.case_def_of ``:var_location``]) >>
      BETA_TAC >> PURE_REWRITE_TAC [TypeBase.case_def_of ``:var_location``] >> BETA_TAC >>
      FIRST [MATCH_ACCEPT_TAC (full_beta write_step_target_literal_return),
             (rename1 `FLOOKUP ce.ce_vars nm = SOME (PtrVar addr sz)` >>
              match_mp_tac (full_beta (Q.INST [`nm` |-> `nm`, `n` |-> `sz`]
                write_step_target_local_return)) >> first_assum ACCEPT_TAC)])
  >- (rename1 `FLOOKUP ce.ce_module_vars id` >>
      PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >>
      Cases_on `FLOOKUP ce.ce_module_vars id` >>
      TRY (rename1 `FLOOKUP _ _ = SOME vl` >> Cases_on `vl`) >>
      qpat_assum `FLOOKUP ce.ce_module_vars id = _`
        (fn eq => PURE_REWRITE_TAC [eq, optionTheory.option_case_def,
            TypeBase.case_def_of ``:var_location``]) >>
      BETA_TAC >> PURE_REWRITE_TAC [TypeBase.case_def_of ``:var_location``] >> BETA_TAC >>
      MATCH_ACCEPT_TAC (full_beta write_step_target_literal_return))
  >- (rpt (disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) >>
      qpat_assum `!k. MEM k (target_indices _) \/ k = e ==> _`
        (qspec_then `e` (ASSUME_TAC o REWRITE_RULE [REFL_CLAUSE, OR_CLAUSES, IMP_CLAUSES])) >>
      write_bind_tac target_write_result_type `^target_write_post P first last func ce reserved` >>
      conj_tac
      >- (first_assum match_mp_tac >> gen_tac >> disch_tac >>
          qpat_assum `!k. MEM k (target_indices _) \/ k = e ==> _` match_mp_tac >>
          DISJ1_TAC >> first_assum ACCEPT_TAC) >>
      Cases >> PURE_REWRITE_TAC [pairTheory.UNCURRY, pairTheory.FST, LET_THM] >> BETA_TAC >>
      rename1 `SND (SND desc)` >>
      Cases_on `SND (SND desc)` >>
      TRY (rename1 `SND (SND desc) = SOME place` >> Cases_on `place`) >>
      TRY (rename1 `SND (SND desc) = SOME (ValPT ty)` >> Cases_on `ty`) >>
      qpat_assum `SND (SND desc) = _`
        (fn eq => ntac 4 (PURE_REWRITE_TAC [eq, optionTheory.option_case_def,
            TypeBase.case_def_of ``:place_ty``, TypeBase.case_def_of ``:type``, pairTheory.FST, LET_THM] >> BETA_TAC)) >>
      target_subscript_tac
        (PURE_REWRITE_TAC [exprLoweringTheory.compile_tuple_subscript_def] >>
          target_return_after_tac (match_mp_tac (full_beta write_step_add_literal) >> simp[]),
         write_bind_tac ``:operand`` `\v. ^write_at P first last func ce reserved
            (FST (desc:operand # data_location option # place_ty option))` >>
          conj_tac
          >- (match_mp_tac (full_beta write_step_keep_destination) >>
              match_mp_tac (full_beta write_step_lower_value) >>
              conj_tac >- first_assum ACCEPT_TAC >>
              conj_tac >> first_assum ACCEPT_TAC) >>
          gen_tac >> target_return_after_tac
            (match_mp_tac (full_beta write_step_array_subscript) >>
             ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
             MATCH_ACCEPT_TAC (full_beta no_write_or_invoke_ptr_load)),
         ho_match_mp_tac (full_beta (Q.INST [
            `pre'` |-> `^write_base_invariant P first last func ce reserved`,
            `post'` |-> `^target_write_post P first last func ce reserved`]
            (INST_TYPE [alpha |-> target_write_result_type] write_step_consequence))) >>
          conj_tac >- (rpt gen_tac >> DISCH_THEN (ACCEPT_TAC o CONJUNCT1)) >>
          conj_tac >| [ALL_TAC, rpt gen_tac >> DISCH_THEN ACCEPT_TAC] >>
          write_bind_tac ``:operand`` `\v. ^write_base_invariant P first last func ce reserved` >>
          conj_tac
          >- (match_mp_tac (full_beta write_step_lower_mapping_key) >>
              conj_tac >- first_assum ACCEPT_TAC >>
              conj_tac >> first_assum ACCEPT_TAC) >>
          gen_tac >> target_return_after_tac
            (match_mp_tac (full_beta write_step_compile_mapping_subscript) >> simp[])))
  >- (disch_tac >> gen_tac >> disch_tac >>
      write_bind_tac target_write_result_type `^target_write_post P first last func ce reserved` >>
      conj_tac >- (first_assum match_mp_tac >> first_assum ACCEPT_TAC) >>
      Cases >> PURE_REWRITE_TAC [pairTheory.UNCURRY, pairTheory.FST, LET_THM] >> BETA_TAC >>
      target_return_after_tac (match_mp_tac (full_beta write_step_add_literal) >> simp[]))
QED


Triviality write_step_compile_get_target_ptr:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  (!e. MEM e (target_indices target) ==> ^(inst [alpha |-> ``:vyper_value``] write_step) last
    (^write_base_invariant P first last func ce reserved) (cfn ce (expr_type e) e)
    (\v. ^write_base_invariant P first last func ce reserved)) ==>
  ^(inst [alpha |-> ``:operand # data_location option # place_ty option``] write_step) last
    (^write_base_invariant P first last func ce reserved)
    (compile_get_target_ptr cfn ce target)
    (\value. ^write_at P first last func ce reserved (FST value))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 2 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  PURE_REWRITE_TAC [exprLoweringTheory.compile_get_target_ptr_def] >>
  write_bind_tac target_write_result_type `^target_write_post P first last func ce reserved` >>
  conj_tac
  >- (mp_tac (full_beta write_step_compile_target_reference) >>
      impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then (qspec_then `target` match_mp_tac) >> first_assum ACCEPT_TAC) >>
  gen_tac >>
  ho_match_mp_tac (full_beta (INST_TYPE [alpha |-> ``:operand # data_location option # place_ty option``]
    write_step_return_post)) >>
  SIMP_TAC bool_ss []
QED

Triviality no_write_recheck_target:
  !trace. ^(inst [alpha |-> ``:unit``] instruction_suffix_step) (^no_write_or_invoke) (compile_recheck_target cenv trace)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> Induct
  >- SIMP_TAC bool_ss [exprLoweringTheory.compile_recheck_target_def, added_insts_return_every] >>
  Cases >> rename1 `(base_op,tail_data) :: _` >> Cases_on `tail_data` >>
  PURE_ONCE_REWRITE_TAC [exprLoweringTheory.compile_recheck_target_def] >>
  PURE_REWRITE_TAC [comp_ignore_bind_def] >> BETA_TAC >>
  ntac 3 (ho_match_mp_tac (full_beta instruction_suffix_bind) >> conj_tac
    >- simp[full_beta no_write_or_invoke_ptr_load, no_write_or_invoke_emit_rule `LT`,
            full_beta no_write_or_invoke_emit_void, mk_inst_def, mem_write_ops_def] >>
    gen_tac) >>
  first_assum ACCEPT_TAC
QED

Triviality write_step_dynarray_pop:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\ fn_ptr_ok P func ==>
  ^(inst [alpha |-> ``:operand``] write_step) last
    (^write_at P first last func ce reserved arr)
    (compile_dynarray_pop arr width elem_size ctor imm loc)
    (\element. ^write_at P first last func ce reserved element)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [exprLoweringTheory.compile_dynarray_pop_def, LET_THM, comp_ignore_bind_def] >>
  BETA_TAC >>
  ntac 5 (ho_match_mp_tac (full_beta write_step_nonwriting_bind) >> conj_tac
    >- simp[full_beta no_write_or_invoke_ptr_load, full_beta no_write_or_invoke_emit_void,
            mk_inst_def, mem_write_ops_def,
            no_write_or_invoke_emit_rule `ISZERO`, no_write_or_invoke_emit_rule `SUB`] >>
    gen_tac) >>
  ho_match_mp_tac (full_beta (Q.INST [
    `post` |-> `\v. ^write_at P first last func ce reserved arr`]
    (INST_TYPE [alpha |-> ``:unit``] write_step_bind))) >>
  conj_tac >- (match_mp_tac (full_beta write_step_ptr_store) >> simp[]) >>
  gen_tac >>
  write_bind_tac ``:operand`` `\base_op. ^write_at P first last func ce reserved base_op` >>
  conj_tac >- (match_mp_tac (full_beta write_step_add_literal) >> simp[]) >>
  gen_tac >> match_mp_tac (full_beta write_step_scaled_address) >> simp[]
QED


Triviality write_step_immutable_word_store:
  fn_ptr_ok P func ==>
  ^(inst [alpha |-> ``:unit``] write_step) last
    (\roots st. ^value_only_write_invariant P first last func ce reserved roots st /\ frame roots)
    (compile_imm_store_word imm off value)
    (\u roots st. ^value_only_write_invariant P first last func ce reserved roots st /\ frame roots)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  conj_tac >- simp[ci_mono_compile_imm_store_word] >>
  map_every qx_gen_tac [`roots`, `st`, `v`, `next`] >> disch_then (CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) STRIP_ASSUME_TAC) >>
  qexists_tac `roots` >> conj_tac >- simp[INTER_SUBSET] >>
  conj_tac >| [ALL_TAC, first_assum ACCEPT_TAC] >>
  match_mp_tac (full_beta (Q.INST [`before_emit` |-> `st`, `off` |-> `off`,
    `imm` |-> `imm`, `value` |-> `value`] write_root_invariant_immutable_word_store)) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  Cases_on `v` >> simp[]
QED

Triviality write_step_immutable_store_words:
  fn_ptr_ok P func ==>
  !n off. ^(inst [alpha |-> ``:unit``] write_step) last
    (\roots st. ^value_only_write_invariant P first last func ce reserved roots st /\ frame roots)
    (compile_imm_store_words imm src dst n off)
    (\u roots st. ^value_only_write_invariant P first last func ce reserved roots st /\ frame roots)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >> Induct
  >- (PURE_REWRITE_TAC [compile_imm_store_words_def] >> gen_tac >>
      MATCH_ACCEPT_TAC (full_beta (Q.INST
        [`pre` |-> `\roots st. ^value_only_write_invariant P first last func ce reserved roots st /\ frame roots`]
        (INST_TYPE [alpha |-> ``:unit``] write_step_return_frame)))) >>
  qx_gen_tac `off` >>
  PURE_REWRITE_TAC [compile_imm_store_words_def] >> BETA_TAC >>
  ntac 3 (ho_match_mp_tac (full_beta write_step_nonwriting_bind) >> conj_tac
    >- simp[full_beta no_write_or_invoke_lit_byte_offset, no_write_or_invoke_emit_rule `MLOAD`] >> gen_tac) >>
  ho_match_mp_tac (full_beta (Q.INST [
    `midpost` |-> `\roots st. ^value_only_write_invariant P first last func ce reserved roots st /\ frame roots`]
    (INST_TYPE [alpha |-> ``:unit``, beta |-> ``:unit``] write_step_ignore_bind))) >>
  conj_tac >- (match_mp_tac (full_beta write_step_immutable_word_store) >> simp[]) >>
  first_assum (qspec_then `off + 32` ACCEPT_TAC)
QED

Triviality no_write_scaled_source_offset:
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke)
    (do scaled <- emit_op MUL [index; Lit width]; emit_op ADD [src; scaled] od)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  ho_match_mp_tac (full_beta (INST_TYPE
    [alpha |-> ``:operand``, beta |-> ``:operand``] instruction_suffix_bind)) >>
  simp (map no_write_or_invoke_emit_rule [`MUL`, `ADD`])
QED

val no_writes_step_tac = FIRST
  [close_write_tac (simp (map full_beta [
       no_write_or_invoke_loop_primitives, no_write_or_invoke_emit_void,
       no_write_or_invoke_ptr_load, no_write_or_invoke_lit_byte_offset,
       no_write_scaled_source_offset] @ [added_insts_return_every, mk_inst_def, mem_write_ops_def])),
   close_write_tac (match_mp_tac (full_beta (Q.INST
     [`ok` |-> `^no_write_or_invoke`] instruction_suffix_emit_op)) >>
     simp[mk_inst_def, mem_write_ops_def]),
   first_assum ACCEPT_TAC,
   ho_match_mp_tac (full_beta instruction_suffix_bind) >> conj_tac];

val no_writes_tac = FIRST [no_writes_step_tac, gen_tac];

Triviality no_write_word_copy_to_slots:
  ^(inst [alpha |-> ``:string``] instruction_suffix_step) (^no_write_or_invoke)
    (compile_word_copy_loop_base src dst cnt load_loc LocStorage ctor imm) /\
  ^(inst [alpha |-> ``:string``] instruction_suffix_step) (^no_write_or_invoke)
    (compile_word_copy_loop_base src dst cnt load_loc LocTransient ctor imm)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  PURE_REWRITE_TAC [compile_word_copy_loop_base_def, LET_THM, comp_ignore_bind_def,
                    compile_ptr_store_def, word_scale_def] >> BETA_TAC >>
  PURE_REWRITE_TAC [REFL_CLAUSE, COND_CLAUSES] >>
  conj_tac >> rpt (FIRST [no_writes_step_tac, IF_CASES_TAC, gen_tac])
QED

Triviality no_write_bytestring_word_count:
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke)
    (compile_bytestring_word_count src)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  PURE_REWRITE_TAC [compile_bytestring_word_count_def] >>
  rpt no_writes_tac
QED

Triviality no_write_end_slot_loop:
  ^(inst [alpha |-> ``:unit``] instruction_suffix_step) (^no_write_or_invoke)
    (end_slot_loop loop_state)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> PairCases_on `loop_state` >>
  PURE_REWRITE_TAC [end_slot_loop_def, comp_ignore_bind_def] >> BETA_TAC >>
  rpt no_writes_tac
QED

val no_write_slots_tac =
  rpt (FIRST [CHANGED_TAC (PURE_REWRITE_TAC [compile_memory_to_storage_def,
      compile_memory_to_transient_def, compile_word_copy_loop_def,
      compile_word_copy_loop_op_def, end_slot_loop_def, LET_THM] >> BETA_TAC),
    close_write_tac (simp[full_beta no_write_bytestring_word_count,
                 full_beta no_write_word_copy_to_slots,
                 full_beta no_write_end_slot_loop]),
    first_assum (fn th => close_write_tac (match_mp_tac th >> simp[])),
    no_writes_step_tac, IF_CASES_TAC, CASE_TAC,
    pairarg_tac >> BETA_TAC, gen_tac]) >>
  Cases_on `transient` >> fs[] >>
  rpt (first_assum (fn th => close_write_tac (match_mp_tac th >> simp[])));

Triviality no_write_store_slots:
  (!cenv src slot ty transient.
    ^(inst [alpha |-> ``:unit``] instruction_suffix_step) (^no_write_or_invoke)
      (compile_store_slots cenv src slot ty transient)) /\
  (!cenv src slot members mem_off slot_off transient.
    ^(inst [alpha |-> ``:unit``] instruction_suffix_step) (^no_write_or_invoke)
      (compile_store_slots_members cenv src slot members mem_off slot_off transient)) /\
  (!cenv src slot elem count_op transient.
    ^(inst [alpha |-> ``:unit``] instruction_suffix_step) (^no_write_or_invoke)
      (compile_copy_elements_to_slots cenv src slot elem count_op transient))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  ho_match_mp_tac compile_store_slots_ind >> rpt conj_tac >> rpt gen_tac >>
  TRY (disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) >>
  PURE_ONCE_REWRITE_TAC [compile_store_slots_def] >>
  PURE_REWRITE_TAC [LET_THM, begin_slot_loop_def, end_slot_loop_def, comp_ignore_bind_def,
    compile_memory_to_storage_def, compile_memory_to_transient_def, compile_word_copy_loop_def,
    compile_word_copy_loop_op_def] >> BETA_TAC
  >- (Cases_on `~is_abi_dynamic cenv.ce_struct_fields ty` >>
      asm_simp_tac bool_ss []
      >- no_write_slots_tac >>
      Cases_on `is_bytestring_type ty` >> asm_simp_tac bool_ss []
      >- no_write_slots_tac >>
      no_write_slots_tac)
  >- no_write_slots_tac
  >- no_write_slots_tac
  >> no_write_slots_tac
QED


Triviality write_step_dynarray_element_store:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\ fn_ptr_ok P func ==>
  ^(inst [alpha |-> ``:unit``] write_step) last
    (^write_at P first last func ce reserved elem_addr)
    (if prim then compile_ptr_store cenv.ce_is_ctor cenv.ce_imm_alloca loc elem_addr value
     else if loc = LocMemory then
       do compile_store_memory cenv value elem_addr dst_ty src_ty; return () od
     else if loc = LocCode then
       compile_imm_store_words cenv.ce_imm_alloca value elem_addr (elem_size DIV ws) 0
     else compile_store_slots cenv value elem_addr dst_ty (loc = LocTransient))
    (\u. ^write_at P first last func ce reserved elem_addr)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  IF_CASES_TAC >- (match_mp_tac (full_beta write_step_ptr_store) >> simp[]) >>
  IF_CASES_TAC
  >- (write_ignore_tac `^write_at P first last func ce reserved elem_addr` >>
      conj_tac >- (match_mp_tac (full_beta write_step_store_memory) >> simp[]) >>
      MATCH_ACCEPT_TAC (full_beta (Q.INST [
        `pre` |-> `^write_at P first last func ce reserved elem_addr`]
        (INST_TYPE [alpha |-> ``:unit``] write_step_return_frame)))) >>
  IF_CASES_TAC
  >- (mp_tac (full_beta (Q.INST [
          `imm` |-> `cenv.ce_imm_alloca`, `src` |-> `value`, `dst` |-> `elem_addr`,
          `frame` |-> `\roots. ^separated_write_operand P func roots elem_addr`]
          write_step_immutable_store_words)) >>
       impl_tac >- first_assum ACCEPT_TAC >>
       disch_then (qspecl_then [`elem_size DIV ws`, `0`] ACCEPT_TAC)) >>
  match_mp_tac (full_beta (Q.INST [
    `frame` |-> `\roots. ^separated_write_operand P func roots elem_addr`]
    (INST_TYPE [alpha |-> ``:unit``] write_step_nonwriting))) >>
  MATCH_ACCEPT_TAC (full_beta (CONJUNCT1 no_write_store_slots))
QED

Triviality write_step_dynarray_append:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\ fn_ptr_ok P func ==>
  ^(inst [alpha |-> ``:unit``] write_step) last
    (^write_at P first last func ce reserved arr)
    (compile_dynarray_append cenv arr value ws elem_size dst_ty src_ty cap prim loc)
    (\u. ^write_at P first last func ce reserved arr)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  qabbrev_tac `address = \len.
    do data_ptr <- emit_op ADD [arr; Lit (n2w ws)];
       offset <- emit_op MUL [len; Lit (n2w elem_size)];
       emit_op ADD [data_ptr; offset]
    od` >>
  qabbrev_tac `store_element = \elem_addr.
    if prim then compile_ptr_store cenv.ce_is_ctor cenv.ce_imm_alloca loc elem_addr value
    else if loc = LocMemory then
      do compile_store_memory cenv value elem_addr dst_ty src_ty; return () od
    else if loc = LocCode then
      compile_imm_store_words cenv.ce_imm_alloca value elem_addr (elem_size DIV ws) 0
    else compile_store_slots cenv value elem_addr dst_ty (loc = LocTransient)` >>
  `compile_dynarray_append cenv arr value ws elem_size dst_ty src_ty cap prim loc =
    do len <- compile_ptr_load cenv.ce_is_ctor cenv.ce_imm_alloca loc arr;
       good <- emit_op LT [len; Lit (n2w cap)];
       emit_void ASSERT [good];
       (do elem_addr <- address len; store_element elem_addr od);
       new_len <- emit_op ADD [len; Lit 1w];
       compile_ptr_store cenv.ce_is_ctor cenv.ce_imm_alloca loc arr new_len
    od` by
    (qunabbrev_tac `address` >> qunabbrev_tac `store_element` >>
     PURE_REWRITE_TAC [exprLoweringTheory.compile_dynarray_append_def, LET_THM,
                       comp_ignore_bind_def, comp_bind_assoc] >> BETA_TAC >>
     ntac 2 (PURE_REWRITE_TAC [comp_bind_assoc] >> BETA_TAC) >> REFL_TAC) >>
  pop_assum SUBST1_TAC >>
  ho_match_mp_tac (full_beta write_step_nonwriting_bind) >> conj_tac
  >- MATCH_ACCEPT_TAC (full_beta no_write_or_invoke_ptr_load) >>
  qx_gen_tac `len` >>
  ho_match_mp_tac (full_beta write_step_nonwriting_bind) >> conj_tac
  >- MATCH_ACCEPT_TAC (no_write_or_invoke_emit_rule `LT`) >>
  gen_tac >>
  write_ignore_tac `^write_at P first last func ce reserved arr` >> conj_tac
  >- (match_mp_tac (full_beta (Q.INST [
        `frame` |-> `\roots. ^separated_write_operand P func roots arr`]
        (INST_TYPE [alpha |-> ``:unit``] write_step_nonwriting))) >>
      simp[full_beta no_write_or_invoke_emit_void, mk_inst_def, mem_write_ops_def]) >>
  write_ignore_tac `^write_at P first last func ce reserved arr` >> conj_tac
  >- (ho_match_mp_tac (full_beta (Q.INST [
        `provides` |-> `\elem_addr roots. ^separated_write_operand P func roots elem_addr`,
        `frame` |-> `\roots. ^separated_write_operand P func roots arr`,
        `invariant` |-> `^write_base_invariant P first last func ce reserved`]
        (INST_TYPE [alpha |-> ``:operand``, beta |-> ``:unit``] write_step_bind_restore_frame))) >>
      conj_tac
      >- (qunabbrev_tac `address` >> BETA_TAC >>
          write_bind_tac ``:operand`` `\d. ^write_at P first last func ce reserved d` >>
          conj_tac >- (match_mp_tac (full_beta write_step_add_literal) >> simp[]) >>
          gen_tac >> match_mp_tac (full_beta write_step_scaled_address) >> simp[]) >>
      conj_tac >| [ALL_TAC, write_destination_mono_tac CONJUNCT1] >>
      qx_gen_tac `v` >> qunabbrev_tac `store_element` >> BETA_TAC >>
      ho_match_mp_tac (full_beta (Q.INST [
        `pre'` |-> `^write_at P first last func ce reserved v`,
        `post'` |-> `\u. ^write_at P first last func ce reserved v`]
        (INST_TYPE [alpha |-> ``:unit``] write_step_consequence))) >>
      conj_tac >- (rpt gen_tac >> DISCH_THEN ACCEPT_TAC) >>
      conj_tac >- (match_mp_tac (full_beta write_step_dynarray_element_store) >> asm_rewrite_tac[]) >>
      rpt gen_tac >> DISCH_THEN (ACCEPT_TAC o CONJUNCT1)) >>
  ho_match_mp_tac (full_beta write_step_nonwriting_bind) >> conj_tac
  >- MATCH_ACCEPT_TAC (no_write_or_invoke_emit_rule `ADD`) >>
  gen_tac >> match_mp_tac (full_beta write_step_ptr_store) >> simp[]
QED


Triviality no_write_tuple_load:
  !tys off. ^(inst [alpha |-> ``:operand list``] instruction_suffix_step) (^no_write_or_invoke)
    (compile_load_tuple_elements cenv src tys off)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> Induct >> gen_tac >>
  PURE_ONCE_REWRITE_TAC [stmtLoweringTheory.compile_load_tuple_elements_def] >>
  PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >>
  rpt no_writes_tac
QED

Triviality no_write_return_unlock:
  ^(inst [alpha |-> ``:unit``] instruction_suffix_step) (^no_write_or_invoke)
    (compile_return_unlock cenv)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  PURE_REWRITE_TAC [stmtLoweringTheory.compile_return_unlock_def, LET_THM] >>
  qabbrev_tac `guard = cenv.ce_nonreentrant` >> PairCases_on `guard` >>
  ntac 3 (PURE_REWRITE_TAC [pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND] >> BETA_TAC) >>
  PURE_REWRITE_TAC [compile_nonreentrant_unlock_def] >>
  rpt (FIRST [no_writes_step_tac, IF_CASES_TAC])
QED

val usable_return_buf = ``\P func ret_buf roots.
  case ret_buf of NONE => T | SOME dst => ^separated_write_operand P func roots dst``;

Triviality write_step_internal_return:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:unit``] write_step) last
    (\issued st. ^write_base_invariant P first last func ce reserved issued st /\
                 ^usable_return_buf P func ret_buf issued)
    (compile_internal_return cenv ret_val rpc ret_count ty src_ty types ret_buf)
    (\u. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [stmtLoweringTheory.compile_internal_return_def] >>
  IF_CASES_TAC
  >- (ho_match_mp_tac (full_beta (Q.INST [
        `pre'` |-> `^write_base_invariant P first last func ce reserved`,
        `post'` |-> `\u. ^write_base_invariant P first last func ce reserved`]
        (INST_TYPE [alpha |-> ``:unit``] write_step_consequence))) >>
      conj_tac >- (rpt gen_tac >> DISCH_THEN (ACCEPT_TAC o CONJUNCT1)) >>
      conj_tac >| [ALL_TAC, rpt gen_tac >> DISCH_THEN ACCEPT_TAC] >>
      match_mp_tac (full_beta write_base_nonwriting) >>
      Cases_on `ret_val` >> PURE_REWRITE_TAC [optionTheory.option_case_def] >> BETA_TAC >>
      rpt (FIRST [no_writes_step_tac, IF_CASES_TAC,
                  close_write_tac (simp[full_beta no_write_tuple_load]), gen_tac]))
  >- (Cases_on `ret_buf` >> Cases_on `ret_val` >>
      PURE_REWRITE_TAC [optionTheory.option_case_def] >> BETA_TAC >>
      FIRST
        [close_write_tac (match_mp_tac (full_beta write_base_nonwriting) >>
                          no_writes_tac),
         (rename1 `compile_store_memory cenv value dst ty src_ty` >>
          write_ignore_tac `^write_at P first last func ce reserved dst` >>
          conj_tac >- (match_mp_tac (full_beta write_step_store_memory) >> simp[]) >>
          ho_match_mp_tac (full_beta (Q.INST [
            `pre'` |-> `^write_base_invariant P first last func ce reserved`,
            `post'` |-> `\u. ^write_base_invariant P first last func ce reserved`]
            (INST_TYPE [alpha |-> ``:unit``] write_step_consequence))) >>
          conj_tac >- (rpt gen_tac >> DISCH_THEN (ACCEPT_TAC o CONJUNCT1)) >>
          conj_tac >| [ALL_TAC, rpt gen_tac >> DISCH_THEN ACCEPT_TAC] >>
          match_mp_tac (full_beta write_base_nonwriting) >>
          no_writes_tac),
         (ho_match_mp_tac (full_beta (Q.INST [
            `pre'` |-> `^write_base_invariant P first last func ce reserved`,
            `post'` |-> `\u. ^write_base_invariant P first last func ce reserved`]
            (INST_TYPE [alpha |-> ``:unit``] write_step_consequence))) >>
          conj_tac >- (rpt gen_tac >> DISCH_THEN (ACCEPT_TAC o CONJUNCT1)) >>
          conj_tac >| [ALL_TAC, rpt gen_tac >> DISCH_THEN ACCEPT_TAC] >>
          match_mp_tac (full_beta write_base_nonwriting) >>
          no_writes_tac)])
QED


Triviality write_step_get_return_buffer:
  ^(inst [alpha |-> ``:operand option``] write_step) last
    (^write_base_invariant P first last func ce reserved)
    (case ce.ce_return_buf of
       SOME (MemLoc rbuf_off _) =>
         do buf_ptr <- emit_op MLOAD [Lit (n2w rbuf_off)]; return (SOME buf_ptr) od
     | SOME (PtrVar buf_ptr _) => return (SOME buf_ptr)
     | _ => return NONE)
    (\rbuf issued st. ^write_base_invariant P first last func ce reserved issued st /\
                     ^usable_return_buf P func rbuf issued)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  Cases_on `ce.ce_return_buf` >>
  TRY (rename1 `ce.ce_return_buf = SOME vl` >> Cases_on `vl`) >>
  qpat_assum `ce.ce_return_buf = _`
    (fn eq => ntac 2 (PURE_REWRITE_TAC [eq, optionTheory.option_case_def,
        TypeBase.case_def_of ``:var_location``] >> BETA_TAC)) >>
  all_tac >~ [`comp_bind (emit_op MLOAD _) _`]
  >- (conj_tac
      >- (gen_tac >> ho_match_mp_tac ci_mono_bind >>
          simp[ci_mono_emit_op, ci_mono_comp_return]) >>
      map_every qx_gen_tac [`roots`, `st`, `v`, `next`] >>
      disch_then (STRIP_ASSUME_TAC o CONJUNCT1 o CONJUNCT1) >>
      rename1 `ce.ce_return_buf = SOME (MemLoc off sz)` >>
      qpat_assum `!loc. SOME (MemLoc off sz) = SOME loc ==> _`
        (qspec_then `MemLoc off sz`
          (CONTR_TAC o SIMP_RULE (srw_ss()) [var_location_distinct]))) >>
  all_tac >~ [`comp_return (SOME _)`]
  >- (ho_match_mp_tac (full_beta (INST_TYPE [alpha |-> ``:operand option``] write_step_return_post)) >>
      PURE_REWRITE_TAC [optionTheory.option_case_def] >> BETA_TAC >>
      map_every qx_gen_tac [`roots`, `st`] >>
      disch_then (fn th => ASSUME_TAC th >>
        STRIP_ASSUME_TAC (CONJUNCT1 th) >>
        ASSUME_TAC (CONJUNCT1 (funpow 4 CONJUNCT2 th))) >>
      conj_tac >- first_assum ACCEPT_TAC >>
      rename1 `ce.ce_return_buf = SOME (PtrVar dst sz)` >>
      conj_tac
      >- (qx_gen_tac `name` >> disch_then SUBST_ALL_TAC >>
          qpat_assum `!loc. SOME (PtrVar (Var name) sz) = SOME loc ==> _`
            (qspec_then `PtrVar (Var name) sz` mp_tac) >>
          simp_tac (srw_ss()) [no_origin_iff_absent] >>
          disch_then STRIP_ASSUME_TAC >> asm_rewrite_tac[] >>
          match_mp_tac (full_beta scalar_one_origin) >> first_assum ACCEPT_TAC) >>
      qx_gen_tac `name` >> disch_then SUBST_ALL_TAC >>
      qpat_assum `!v n. SOME (PtrVar (Var name) sz) = SOME (PtrVar (Var v) n) ==> _`
        (qspecl_then [`name`, `sz`] mp_tac) >> simp[]) >>
  ho_match_mp_tac (full_beta (INST_TYPE [alpha |-> ``:operand option``] write_step_return_post)) >>
  PURE_REWRITE_TAC [optionTheory.option_case_def, AND_CLAUSES] >>
  rpt gen_tac >> DISCH_THEN ACCEPT_TAC
QED

Triviality write_step_internal_return_from_env:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:unit``] write_step) last
    (^write_base_invariant P first last func ce reserved)
    (compile_internal_return_from_env ce ty src_ty val_op rpc)
    (\u. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [stmtLoweringTheory.compile_internal_return_from_env_def] >>
  write_ignore_tac `^write_base_invariant P first last func ce reserved` >> conj_tac
  >- (match_mp_tac (full_beta write_base_nonwriting) >>
      MATCH_ACCEPT_TAC (full_beta no_write_return_unlock)) >>
  write_bind_tac ``:operand option`` `\rbuf issued st.
    ^write_base_invariant P first last func ce reserved issued st /\
    ^usable_return_buf P func rbuf issued` >>
  conj_tac >- MATCH_ACCEPT_TAC (full_beta write_step_get_return_buffer) >>
  qx_gen_tac `rbuf` >>
  write_bind_tac ``:type list`` `\tys issued st.
    ^write_base_invariant P first last func ce reserved issued st /\
    ^usable_return_buf P func rbuf issued` >>
  conj_tac
  >- (MATCH_ACCEPT_TAC (full_beta (Q.INST [
        `pre` |-> `\issued st. ^write_base_invariant P first last func ce reserved issued st /\
                              ^usable_return_buf P func rbuf issued`]
        (INST_TYPE [alpha |-> ``:type list``] write_step_return_frame)))) >>
  gen_tac >> match_mp_tac (full_beta write_step_internal_return) >> simp[]
QED


Triviality write_step_store_literal_offset:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:unit``] write_step) last
    (^write_at P first last func ce reserved dst)
    (do addr <- emit_op ADD [dst; Lit off]; emit_void MSTORE [addr; value] od)
    (\u. ^write_at P first last func ce reserved dst)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  ho_match_mp_tac (full_beta write_step_add_literal_bind) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  gen_tac >> match_mp_tac (full_beta write_step_store_or_copy) >> simp[]
QED

Triviality write_step_store_byte_chunks:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  !dst bs off.
    ^(inst [alpha |-> ``:unit``] write_step) last
      (^write_at P first last func ce reserved dst)
      (compile_store_byte_chunks dst bs off)
      (\u. ^write_at P first last func ce reserved dst)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  ho_match_mp_tac exprLoweringTheory.compile_store_byte_chunks_ind >> conj_tac
  >- (rpt gen_tac >> PURE_REWRITE_TAC [exprLoweringTheory.compile_store_byte_chunks_def] >>
      write_at_return_tac) >>
  rpt gen_tac >> disch_tac >>
  PURE_ONCE_REWRITE_TAC [exprLoweringTheory.compile_store_byte_chunks_def] >>
  PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >>
  rename1 `TAKE 32 ((b::bs) ++ REPLICATE 31 (0w:word8))` >>
  qpat_x_assum `!chunk word_val. _`
    (qspecl_then [`TAKE 32 ((b::bs) ++ REPLICATE 31 0w)`,
                 `word_of_bytes T 0w (TAKE 32 ((b::bs) ++ REPLICATE 31 0w)) : bytes32`]
      (ASSUME_TAC o PURE_REWRITE_RULE [REFL_CLAUSE, AND_CLAUSES, IMP_CLAUSES])) >>
  qabbrev_tac `word = word_of_bytes T 0w (TAKE 32 ((b::bs) ++ REPLICATE 31 0w)) : bytes32` >>
  `^(inst [alpha |-> ``:unit``] write_step) last
      (^write_at P first last func ce reserved dst)
      (do addr <- emit_op ADD [dst; Lit (n2w off)]; emit_void MSTORE [addr; Lit word] od)
      (\u. ^write_at P first last func ce reserved dst)` by
    (CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
     match_mp_tac (full_beta write_step_store_literal_offset) >> simp[]) >>
  mp_tac (full_beta (Q.INST [
    `pre` |-> `^write_at P first last func ce reserved dst`,
    `midpost` |-> `^write_at P first last func ce reserved dst`,
    `final` |-> `\u. ^write_at P first last func ce reserved dst`,
    `m` |-> `do addr <- emit_op ADD [dst; Lit (n2w off)]; emit_void MSTORE [addr; Lit word] od`,
    `tail` |-> `compile_store_byte_chunks dst (DROP 32 (b::bs)) (off + 32)`]
    (INST_TYPE [alpha |-> ``:unit``, beta |-> ``:unit``] write_step_ignore_bind))) >>
  impl_tac >- (conj_tac >> first_assum (ACCEPT_TAC o full_beta)) >>
  PURE_REWRITE_TAC [comp_ignore_bind_def, comp_bind_assoc] >> BETA_TAC >>
  PURE_REWRITE_TAC [comp_ignore_bind_def, comp_bind_assoc] >> BETA_TAC >>
  disch_then ACCEPT_TAC
QED

Triviality write_step_bytelike_literal:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:buffer``] write_step) last
    (^write_base_invariant P first last func ce reserved)
    (compile_bytelike_literal bytez max_len)
    (\buf. ^write_at P first last func ce reserved buf.buf_operand)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [exprLoweringTheory.compile_bytelike_literal_def, LET_THM] >> BETA_TAC >>
  write_bind_tac ``:buffer`` `\buf. ^write_at P first last func ce reserved buf.buf_operand` >>
  conj_tac >- (match_mp_tac (full_beta write_step_alloc_buffer) >> simp[]) >>
  qx_gen_tac `buf` >>
  write_ignore_tac `^write_at P first last func ce reserved buf.buf_operand` >>
  conj_tac
  >- (mp_tac (full_beta write_step_store_byte_chunks) >>
      impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then (qspecl_then [`buf.buf_operand`, `bytez`, `32`] ACCEPT_TAC)) >>
  write_ignore_tac `^write_at P first last func ce reserved buf.buf_operand` >>
  conj_tac >- (match_mp_tac (full_beta write_step_store_or_copy) >> simp[]) >>
  ho_match_mp_tac (full_beta (INST_TYPE [alpha |-> ``:buffer``] write_step_return_post)) >>
  SIMP_TAC bool_ss []
QED


val write_literal_post = ``\P first last func ce reserved vv roots st.
  ^write_base_invariant P first last func ce reserved roots st /\
  ^separated_write_operand P func roots
    (case vv of StackValue ty value => value | LocatedValue ty p => p.ptr_operand)``;

Triviality write_step_literal_vv:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:vyper_value``] write_step) last
    (^write_base_invariant P first last func ce reserved)
    (compile_literal_vv ty lit)
    (^write_literal_post P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  Cases_on `lit` >>
  TRY (rename1 `BoolL b` >> Cases_on `b`) >>
  TRY (rename1 `compile_literal_vv ty (BytesL _)` >> Cases_on `ty`) >>
  TRY (rename1 `compile_literal_vv ty (StringL _)` >> Cases_on `ty`) >>
  TRY (rename1 `compile_literal_vv (BaseT bt) (BytesL _)` >> Cases_on `bt`) >>
  TRY (rename1 `compile_literal_vv (BaseT (BytesT bound)) (BytesL _)` >> Cases_on `bound`) >>
  PURE_REWRITE_TAC [exprLoweringTheory.compile_literal_vv_def, TypeBase.case_def_of ``:type``,
                    TypeBase.case_def_of ``:base_type``, TypeBase.case_def_of ``:bound``] >>
  REPEAT (CHANGED_TAC (BETA_TAC >> PURE_REWRITE_TAC [TypeBase.case_def_of ``:type``,
                    TypeBase.case_def_of ``:base_type``, TypeBase.case_def_of ``:bound``])) >>
  FIRST
    [(ho_match_mp_tac (full_beta (INST_TYPE [alpha |-> ``:vyper_value``] write_step_return_post)) >>
      PURE_REWRITE_TAC [TypeBase.case_def_of ``:vyper_value``] >> BETA_TAC >>
      PURE_REWRITE_TAC [TypeBase.distinct_of ``:operand``, IMP_CLAUSES,
                        FORALL_SIMP, AND_CLAUSES] >>
      rpt gen_tac >> DISCH_THEN ACCEPT_TAC),
     (write_bind_tac ``:buffer`` `\buf. ^write_at P first last func ce reserved buf.buf_operand` >>
      conj_tac >- (match_mp_tac (full_beta write_step_bytelike_literal) >> simp[]) >>
      gen_tac >>
      ho_match_mp_tac (full_beta (INST_TYPE [alpha |-> ``:vyper_value``] write_step_return_post)) >>
      PURE_REWRITE_TAC [TypeBase.case_def_of ``:vyper_value``] >> BETA_TAC >>
      PURE_REWRITE_TAC [SIMP_CONV (srw_ss()) [base_ptr_def] ``(base_ptr buf).ptr_operand``] >>
      rpt gen_tac >> DISCH_THEN ACCEPT_TAC)]
QED

Triviality write_step_store_multi_results:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  !operands offset. ^(inst [alpha |-> ``:unit``] write_step) last
    (^write_at P first last func ce reserved dst)
    (store_multi_results dst operands offset)
    (\u. ^write_at P first last func ce reserved dst)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >> Induct
  >- (PURE_REWRITE_TAC [exprLoweringTheory.store_multi_results_def] >>
      gen_tac >> write_at_return_tac) >>
  rpt gen_tac >> PURE_REWRITE_TAC [exprLoweringTheory.store_multi_results_def] >>
  qabbrev_tac `store_current =
    do at <- emit_op ADD [dst; Lit (n2w offset)]; emit_void MSTORE [at; h] od` >>
  `^(inst [alpha |-> ``:unit``] write_step) last (^write_at P first last func ce reserved dst)
    store_current (\u. ^write_at P first last func ce reserved dst)` by
    (qunabbrev_tac `store_current` >> CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
     match_mp_tac (full_beta write_step_store_literal_offset) >> simp[]) >>
  mp_tac (full_beta (Q.INST [
    `pre` |-> `^write_at P first last func ce reserved dst`,
    `midpost` |-> `^write_at P first last func ce reserved dst`,
    `final` |-> `\u. ^write_at P first last func ce reserved dst`,
    `m` |-> `store_current`, `tail` |-> `store_multi_results dst operands (offset + 32)`]
    (INST_TYPE [alpha |-> ``:unit``, beta |-> ``:unit``] write_step_ignore_bind))) >>
  impl_tac
  >- (conj_tac >- first_assum (ACCEPT_TAC o full_beta) >>
      first_assum (qspec_then `offset + 32` ACCEPT_TAC)) >>
  qunabbrev_tac `store_current` >>
  PURE_REWRITE_TAC [comp_ignore_bind_def, comp_bind_assoc] >> BETA_TAC >> DISCH_THEN ACCEPT_TAC
QED

val write_step_store_multi_results_roots = write_step_store_multi_results;

Triviality write_step_zero_words:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  !n. ^(inst [alpha |-> ``:unit``] write_step) last
    (^write_at P first last func ce reserved dst)
    (compile_zero_words dst n)
    (\u. ^write_at P first last func ce reserved dst)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >> Induct
  >- (PURE_REWRITE_TAC [builtinSimpleTheory.compile_zero_words_def] >>
      write_at_return_tac) >>
  PURE_REWRITE_TAC [builtinSimpleTheory.compile_zero_words_def] >>
  write_ignore_tac `^write_at P first last func ce reserved dst` >>
  conj_tac >- first_assum ACCEPT_TAC >>
  match_mp_tac (full_beta write_step_store_literal_offset) >> simp[]
QED

Triviality write_step_empty_buffer:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:buffer``] write_step) last
    (^write_base_invariant P first last func ce reserved)
    (compile_builtin_empty_complex sz length_word)
    (\buf. ^write_at P first last func ce reserved buf.buf_operand)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [builtinSimpleTheory.compile_builtin_empty_complex_def, LET_THM] >>
  write_bind_tac ``:buffer`` `\buf. ^write_at P first last func ce reserved buf.buf_operand` >>
  conj_tac >- (match_mp_tac (full_beta write_step_alloc_buffer) >> simp[]) >>
  qx_gen_tac `buf` >>
  PURE_REWRITE_TAC [fragFuelTheory.comp_bind_return] >> BETA_TAC >>
  Cases_on `length_word` >> PURE_REWRITE_TAC [COND_CLAUSES, LET_THM] >> BETA_TAC >>
  write_ignore_tac `^write_at P first last func ce reserved buf.buf_operand` >>
  (conj_tac >- FIRST [
     match_mp_tac (full_beta write_step_store_or_copy) >> simp[],
     match_mp_tac (full_beta write_step_zero_words) >> simp[]]) >>
  ho_match_mp_tac (full_beta (INST_TYPE [alpha |-> ``:buffer``] write_step_return_post)) >>
  SIMP_TAC bool_ss []
QED

Triviality write_step_store_aggregate_member:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  ^(inst [alpha |-> ``:vyper_value``] write_step) last
    (^write_base_invariant P first last func ce reserved) (cfn cenv (expr_type e) e)
    (\v. ^write_base_invariant P first last func ce reserved) ==>
  ^(inst [alpha |-> ``:unit``] write_step) last
    (^write_at P first last func ce reserved buf)
    (do vv <- cfn cenv (expr_type e) e;
        dst <- emit_op ADD [buf; Lit (n2w off)];
        v <- unwrap_value cenv vv;
        compile_store_memory cenv v dst ty (lowered_value_type cenv e)
     od)
    (\u. ^write_at P first last func ce reserved buf)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 2 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  write_bind_tac ``:vyper_value`` `\vv. ^write_at P first last func ce reserved buf` >>
  conj_tac
  >- (match_mp_tac (full_beta write_step_keep_destination) >> first_assum ACCEPT_TAC) >>
  qx_gen_tac `vv` >>
  ho_match_mp_tac (full_beta write_step_add_literal_bind) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qx_gen_tac `dst` >>
  write_bind_tac ``:operand`` `\v. ^write_at P first last func ce reserved dst` >>
  conj_tac
  >- (match_mp_tac (full_beta write_step_keep_destination) >>
      match_mp_tac (full_beta write_step_unwrap_value) >> simp[]) >>
  gen_tac >> match_mp_tac (full_beta write_step_store_memory) >> simp[]
QED

fun write_aggregate_member_tac member tail mem_tac =
  mp_tac (full_beta (Q.INST [
    `pre` |-> `^write_at P first last func ce reserved buf`,
    `midpost` |-> `^write_at P first last func ce reserved buf`,
    `final` |-> `\v. ^write_at P first last func ce reserved buf`,
    `m` |-> member, `tail` |-> tail]
    (INST_TYPE [alpha |-> ``:unit``, beta |-> ``:operand``] write_step_ignore_bind))) >>
  impl_tac
  >- (conj_tac
      >- (match_mp_tac (full_beta write_step_store_aggregate_member) >>
          conj_tac >- first_assum ACCEPT_TAC >>
          conj_tac >- first_assum ACCEPT_TAC >>
          first_assum match_mp_tac >> mem_tac) >>
      first_assum (irule o SPEC_ALL) >>
      gen_tac >> disch_tac >> first_assum match_mp_tac >> mem_tac) >>
  REPEAT (CHANGED_TAC (PURE_REWRITE_TAC [comp_ignore_bind_def, comp_bind_assoc] >>
                       BETA_TAC)) >> DISCH_THEN ACCEPT_TAC;

Triviality write_step_make_array_elems:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  !es idx.
    (!e. MEM e es ==> ^(inst [alpha |-> ``:vyper_value``] write_step) last
      (^write_base_invariant P first last func ce reserved) (cfn cenv (expr_type e) e)
      (\v. ^write_base_invariant P first last func ce reserved)) ==>
    ^(inst [alpha |-> ``:operand``] write_step) last
      (^write_at P first last func ce reserved buf)
      (compile_make_array_elems cfn cenv es ty elem_sz length_word buf idx)
      (\v. ^write_at P first last func ce reserved buf)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >> Induct
  >- (PURE_REWRITE_TAC [exprLoweringTheory.compile_make_array_elems_def, MEM, IMP_CLAUSES, FORALL_SIMP] >>
      MATCH_ACCEPT_TAC (full_beta (Q.INST [
        `pre` |-> `^write_at P first last func ce reserved buf`]
        (INST_TYPE [alpha |-> ``:operand``] write_step_return_frame)))) >>
  rpt gen_tac >> disch_tac >>
  PURE_REWRITE_TAC [exprLoweringTheory.compile_make_array_elems_def, LET_THM] >>
  BETA_TAC >>
  write_aggregate_member_tac
    `do vv <- cfn cenv (expr_type h) h;
        dst <- emit_op ADD [buf; Lit (n2w (if length_word then 32 + idx * elem_sz else idx * elem_sz))];
        v <- unwrap_value cenv vv;
        compile_store_memory cenv v dst ty (lowered_value_type cenv h)
     od`
    `compile_make_array_elems cfn cenv es ty elem_sz length_word buf (idx + 1)`
    (simp[MEM])
QED

Triviality write_step_make_array:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  (!e. MEM e es ==> ^(inst [alpha |-> ``:vyper_value``] write_step) last
    (^write_base_invariant P first last func ce reserved) (cfn cenv (expr_type e) e)
    (\v. ^write_base_invariant P first last func ce reserved)) ==>
  ^(inst [alpha |-> ``:operand``] write_step) last
    (^write_at P first last func ce reserved buf)
    (compile_make_array cfn cenv es ty elem_sz length_word buf)
    (\v. ^write_at P first last func ce reserved buf)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 2 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  PURE_REWRITE_TAC [exprLoweringTheory.compile_make_array_def] >>
  write_ignore_tac `^write_at P first last func ce reserved buf` >> conj_tac
  >- (Cases_on `length_word` >> PURE_REWRITE_TAC [COND_CLAUSES]
      >- (match_mp_tac (full_beta write_step_store_or_copy) >> simp[]) >>
      write_at_return_tac) >>
  mp_tac (full_beta write_step_make_array_elems) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`es`, `0`] match_mp_tac) >>
  first_assum ACCEPT_TAC
QED

Triviality write_step_make_tuple:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  !es tys off.
    (!e. MEM e es ==> ^(inst [alpha |-> ``:vyper_value``] write_step) last
      (^write_base_invariant P first last func ce reserved) (cfn cenv (expr_type e) e)
      (\v. ^write_base_invariant P first last func ce reserved)) ==>
    ^(inst [alpha |-> ``:operand``] write_step) last
      (^write_at P first last func ce reserved buf)
      (compile_make_tuple cfn cenv es tys buf off)
      (\v. ^write_at P first last func ce reserved buf)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >> Induct
  >- (PURE_REWRITE_TAC [exprLoweringTheory.compile_make_tuple_def, MEM, IMP_CLAUSES, FORALL_SIMP] >>
      MATCH_ACCEPT_TAC (full_beta (Q.INST [
        `pre` |-> `^write_at P first last func ce reserved buf`]
        (INST_TYPE [alpha |-> ``:operand``] write_step_return_frame)))) >>
  qx_gen_tac `e` >> Cases_on `tys`
  >- (gen_tac >> disch_tac >> PURE_REWRITE_TAC [exprLoweringTheory.compile_make_tuple_def] >>
      MATCH_ACCEPT_TAC (full_beta (Q.INST [
        `pre` |-> `^write_at P first last func ce reserved buf`]
        (INST_TYPE [alpha |-> ``:operand``] write_step_return_frame)))) >>
  rename1 `compile_make_tuple cfn cenv (e::es) (ty::tys)` >>
  qx_gen_tac `off` >> disch_tac >>
  PURE_REWRITE_TAC [exprLoweringTheory.compile_make_tuple_def, LET_THM] >>
  BETA_TAC >>
  write_aggregate_member_tac
    `do vv <- cfn cenv (expr_type e) e;
        dst <- emit_op ADD [buf; Lit (n2w off)];
        v <- unwrap_value cenv vv;
        compile_store_memory cenv v dst ty (lowered_value_type cenv e)
     od`
    `compile_make_tuple cfn cenv es tys buf (off + type_memory_bytes cenv ty)`
    (simp[MEM])
QED

Triviality write_step_struct_lit:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  !fields off.
    (!e. MEM e (MAP SND fields) ==>
      ^(inst [alpha |-> ``:vyper_value``] write_step) last
        (^write_base_invariant P first last func ce reserved) (cfn cenv (expr_type e) e)
        (\v. ^write_base_invariant P first last func ce reserved)) ==>
    ^(inst [alpha |-> ``:operand``] write_step) last
      (^write_at P first last func ce reserved buf)
      (compile_struct_lit cfn cenv ty fields buf off)
      (\v. ^write_at P first last func ce reserved buf)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >> Induct
  >- (PURE_REWRITE_TAC [exprLoweringTheory.compile_struct_lit_def, MAP, MEM, IMP_CLAUSES, FORALL_SIMP] >>
      MATCH_ACCEPT_TAC (full_beta (Q.INST [
        `pre` |-> `^write_at P first last func ce reserved buf`]
        (INST_TYPE [alpha |-> ``:operand``] write_step_return_frame)))) >>
  Cases_on `h` >>
  rename1 `compile_struct_lit cfn cenv ty ((nm,e)::fields)` >>
  qx_gen_tac `off` >> disch_tac >>
  PURE_ONCE_REWRITE_TAC [exprLoweringTheory.compile_struct_lit_def] >>
  PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >>
  qabbrev_tac `fi = ALOOKUP
    (get_struct_fields cenv.ce_struct_fields
      (case ty of StructT n => nsid_to_string n | _ => "")) nm` >>
  write_aggregate_member_tac
    `do vv <- cfn cenv (expr_type e) e;
        dst <- emit_op ADD [buf; Lit (n2w off)];
        v <- unwrap_value cenv vv;
        compile_store_memory cenv v dst
          (case (fi : (type # num) option) of SOME (fty, sz) => fty | NONE => expr_type e)
          (lowered_value_type cenv e)
     od`
    `compile_struct_lit cfn cenv ty fields buf
       (off + (case (fi : (type # num) option) of SOME (fty, sz) => sz | NONE => 32))`
    (simp[MEM])
QED

Triviality write_step_emit_op_frame:
  opc <> INVOKE /\
  (!id out ops v roots. mem_write_ops (mk_inst id opc operands [out]) = SOME ops /\
                        ops.iao_ofst = Var v /\ frame roots ==>
    ^separated_write_operand P func roots (Var v)) ==>
  ^(inst [alpha |-> ``:operand``] write_step) last
    (\roots st. ^value_only_write_invariant P first last func ce reserved roots st /\ frame roots)
    (emit_op opc operands)
    (\value roots st. ^value_only_write_invariant P first last func ce reserved roots st /\ frame roots)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  conj_tac >- simp[ci_mono_emit_op] >>
  map_every qx_gen_tac [`roots`, `st`, `value`, `next`] >> disch_then
    (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) STRIP_ASSUME_TAC) >>
  drule added_insts_emit_op >> strip_tac >>
  `!ops addr. mem_write_ops (mk_inst st.cs_next_id opc operands [q]) = SOME ops /\
               ops.iao_ofst = Var addr ==>
      ^separated_write_operand P func roots (Var addr)` by
    (BETA_TAC >> rpt gen_tac >> strip_tac >>
     qpat_assum `!id out ops v rs. mem_write_ops _ = SOME ops /\ _ ==> _`
       (qspecl_then [`st.cs_next_id`, `q`, `ops`, `addr`, `roots`] match_mp_tac) >>
     asm_rewrite_tac[AND_CLAUSES]) >>
  qexists_tac `roots` >> conj_tac >- simp[INTER_SUBSET] >>
  conj_tac >| [ALL_TAC, first_assum ACCEPT_TAC] >>
  match_mp_tac (full_beta (Q.INST [`before_emit` |-> `st`] value_only_write_append_current)) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac
  >- (match_mp_tac (full_beta (Q.INST [`before_emit` |-> `st`]
        write_root_invariant_append)) >>
      conj_tac >- qpat_assum `_ /\ SND roots SUBSET FST roots /\ _`
        (ACCEPT_TAC o CONJUNCT1) >>
      asm_simp_tac (srw_ss()) [] >> map_every qx_gen_tac [`ops`, `addr`] >> strip_tac >>
      qpat_assum `!ops addr. mem_write_ops _ = SOME ops /\ _ ==> _`
        (qspecl_then [`ops`, `addr`] (mp_tac o full_beta)) >> asm_simp_tac (srw_ss()) []) >>
  asm_simp_tac (srw_ss()) [mk_inst_def] >>
  map_every qx_gen_tac [`ops`, `addr`, `r`] >> strip_tac >>
  qpat_assum `!ops addr. mem_write_ops _ = SOME ops /\ _ ==> _`
    (qspecl_then [`ops`, `addr`] (mp_tac o full_beta)) >> asm_simp_tac (srw_ss()) [mk_inst_def]
QED

Triviality write_step_staticcall:
  ^(inst [alpha |-> ``:operand``] write_step) last
    (^write_at P first last func ce reserved dst)
    (emit_op STATICCALL [gas; addr; src; len; dst; cap])
    (\v. ^write_at P first last func ce reserved dst)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  match_mp_tac (full_beta (Q.INST [
    `frame` |-> `\roots. ^separated_write_operand P func roots dst`]
    write_step_emit_op_frame)) >>
  simp[mk_inst_def, mem_write_ops_def]
QED

fun write_staticcall_tac dst =
  write_bind_tac ``:operand`` `\v. ^write_at P first last func ce reserved ^(Parse.Term dst)` >>
  conj_tac >- MATCH_ACCEPT_TAC (full_beta write_step_staticcall) >> gen_tac;

fun allocate_write_buffer_tac name =
  write_bind_tac ``:buffer`` `\buf. ^write_at P first last func ce reserved buf.buf_operand` >>
  conj_tac >- (match_mp_tac (full_beta write_step_alloc_buffer) >> simp[]) >>
  qx_gen_tac name >>
  PURE_REWRITE_TAC [fragFuelTheory.comp_bind_return] >> BETA_TAC;

fun write_allocated_word_tac dst =
  write_ignore_tac `^write_at P first last func ce reserved ^(Parse.Term dst)` >>
  conj_tac >- (match_mp_tac (full_beta write_step_store_or_copy) >> simp[]);

fun forget_write_address_tac result_ty =
  ho_match_mp_tac (full_beta (Q.INST [
    `pre'` |-> `^write_base_invariant P first last func ce reserved`,
    `post'` |-> `\v. ^write_base_invariant P first last func ce reserved`]
    (INST_TYPE [alpha |-> result_ty] write_step_consequence))) >>
  conj_tac >- (rpt gen_tac >> DISCH_THEN (ACCEPT_TAC o CONJUNCT1)) >>
  conj_tac >| [ALL_TAC, rpt gen_tac >> DISCH_THEN ACCEPT_TAC];

Triviality write_step_keccak_buffer:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:operand``] write_step) last
    (^write_base_invariant P first last func ce reserved)
    (do buf <- compile_alloc_buffer 32;
        emit_void MSTORE [buf.buf_operand; src];
        emit_op SHA3 [buf.buf_operand; len]
     od)
    (\v. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  allocate_write_buffer_tac `buf` >> write_allocated_word_tac `buf.buf_operand` >>
  forget_write_address_tac ``:operand`` >>
  match_mp_tac (full_beta write_base_nonwriting) >> MATCH_ACCEPT_TAC (no_write_or_invoke_emit_rule `SHA3`)
QED

Triviality write_step_keccak_words:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:operand``] write_step) last
    (^write_base_invariant P first last func ce reserved)
    (compile_keccak256_word src)
    (\v. ^write_base_invariant P first last func ce reserved) /\
  ^(inst [alpha |-> ``:operand``] write_step) last
    (^write_base_invariant P first last func ce reserved)
    (compile_keccak256_bytesm src m)
    (\v. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >> conj_tac >>
  PURE_REWRITE_TAC [builtinHashingTheory.compile_keccak256_word_def,
    builtinHashingTheory.compile_keccak256_bytesm_def, fragFuelTheory.comp_bind_return] >>
  BETA_TAC >> match_mp_tac (full_beta write_step_keccak_buffer) >> simp[]
QED

val finish_staticcall_load_tac =
  ho_match_mp_tac (full_beta write_step_nonwriting_bind) >>
  conj_tac >- MATCH_ACCEPT_TAC (no_write_or_invoke_emit_rule `GAS`) >>
  gen_tac >>
  write_staticcall_tac `out.buf_operand` >>
  PURE_REWRITE_TAC [comp_ignore_bind_def] >>
  ho_match_mp_tac (full_beta write_step_nonwriting_bind) >>
  conj_tac >- simp[full_beta no_write_or_invoke_emit_void, mk_inst_def, mem_write_ops_def] >>
  gen_tac >>
  forget_write_address_tac ``:operand`` >>
  match_mp_tac (full_beta write_base_nonwriting) >> MATCH_ACCEPT_TAC (no_write_or_invoke_emit_rule `MLOAD`);

Triviality write_step_sha_word_buffer:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:operand``] write_step) last
    (^write_base_invariant P first last func ce reserved)
    (do in_buf <- compile_alloc_buffer 32;
        emit_void MSTORE [in_buf.buf_operand; src];
        out <- compile_alloc_buffer 32;
        gas <- emit_op GAS [];
        ok <- emit_op STATICCALL [gas; Lit 2w; in_buf.buf_operand; len; out.buf_operand; Lit 32w];
        emit_void ASSERT [ok];
        emit_op MLOAD [out.buf_operand]
     od)
    (\v. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  allocate_write_buffer_tac `input` >> write_allocated_word_tac `input.buf_operand` >>
  forget_write_address_tac ``:operand`` >>
  allocate_write_buffer_tac `out` >> finish_staticcall_load_tac
QED

Triviality write_step_sha_words:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:operand``] write_step) last
    (^write_base_invariant P first last func ce reserved)
    (compile_sha256_word src)
    (\v. ^write_base_invariant P first last func ce reserved) /\
  ^(inst [alpha |-> ``:operand``] write_step) last
    (^write_base_invariant P first last func ce reserved)
    (compile_sha256_bytesm src m)
    (\v. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >> conj_tac >>
  PURE_REWRITE_TAC [builtinHashingTheory.compile_sha256_word_def,
    builtinHashingTheory.compile_sha256_bytesm_def] >>
  REPEAT (CHANGED_TAC (PURE_REWRITE_TAC [fragFuelTheory.comp_bind_return] >> BETA_TAC)) >>
  match_mp_tac (full_beta write_step_sha_word_buffer) >> simp[]
QED

Triviality write_step_sha_bytes:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:operand``] write_step) last
    (^write_base_invariant P first last func ce reserved)
    (compile_sha256_bytes src)
    (\v. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [builtinHashingTheory.compile_sha256_bytes_def] >>
  ntac 2 (write_bind_tac ``:operand`` `\v. ^write_base_invariant P first last func ce reserved` >>
    conj_tac >- (match_mp_tac (full_beta write_base_nonwriting) >>
                 simp (map no_write_or_invoke_emit_rule [`ADD`, `MLOAD`])) >> gen_tac) >>
  allocate_write_buffer_tac `out` >> finish_staticcall_load_tac
QED

Triviality write_step_fresh_bytestring_copy:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:operand``] write_step) last
    (^write_base_invariant P first last func ce reserved)
    (compile_bytestring_widen_copy dst_size src src_size)
    (\dst. ^write_at P first last func ce reserved dst)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [exprLoweringTheory.compile_bytestring_widen_copy_def] >>
  write_bind_tac ``:buffer`` `\b. ^write_at P first last func ce reserved b.buf_operand` >>
  conj_tac >- (match_mp_tac (full_beta write_step_alloc_buffer) >> simp[]) >>
  qx_gen_tac `buf` >>
  write_ignore_tac `^write_at P first last func ce reserved buf.buf_operand` >>
  conj_tac >- MATCH_ACCEPT_TAC (full_beta write_step_copy_memory) >>
  ho_match_mp_tac (full_beta (INST_TYPE [alpha |-> ``:operand``] write_step_return_post)) >>
  SIMP_TAC bool_ss []
QED

Triviality write_step_typed_member_fresh:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:operand``] write_step) last
    (^write_base_invariant P first last func ce reserved)
    (do tmp <- compile_alloc_buffer (type_memory_bytes cenv ty);
        src <- unwrap_value cenv vv;
        compile_store_memory cenv src tmp.buf_operand ty src_ty;
        return tmp.buf_operand
     od)
    (\v. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  write_bind_tac ``:buffer`` `\b. ^write_at P first last func ce reserved b.buf_operand` >>
  conj_tac >- (match_mp_tac (full_beta write_step_alloc_buffer) >> simp[]) >>
  qx_gen_tac `buf` >>
  write_bind_tac ``:operand`` `\v. ^write_at P first last func ce reserved buf.buf_operand` >>
  conj_tac
  >- (match_mp_tac (full_beta write_step_keep_destination) >>
      match_mp_tac (full_beta write_step_unwrap_value) >> simp[]) >>
  gen_tac >> match_mp_tac (full_beta write_step_at_return_after) >>
  match_mp_tac (full_beta write_step_store_memory) >> simp[]
QED

Triviality write_step_ifexp_arm:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:operand``] write_step) last
    (^write_base_invariant P first last func ce reserved)
    (compile_ifexp_arm cenv ty src_ty vv)
    (\v. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [exprLoweringTheory.compile_ifexp_arm_def] >>
  IF_CASES_TAC >>
  FIRST [match_mp_tac (full_beta write_step_unwrap_value) >> simp[],
         match_mp_tac (full_beta write_step_typed_member_fresh) >> simp[]]
QED

Triviality write_step_materialize_value:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:operand``] write_step) last
    (^write_base_invariant P first last func ce reserved)
    (compile_materialize_vv cenv ty vv)
    (\v. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [exprLoweringTheory.compile_materialize_vv_def] >>
  match_mp_tac (full_beta write_step_typed_member_fresh) >> simp[]
QED

Triviality write_step_named_alloca:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:unit``] write_step) last
    (^write_base_invariant P first last func ce reserved)
    (emit_inst ALLOCA [Lit (n2w sz)] [v])
    (\u. ^write_at P first last func ce reserved (Var v))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  conj_tac >- simp[ci_mono_emit_inst] >>
  map_every qx_gen_tac [`roots`, `st`, `u`, `next`] >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) >>
  qpat_assum `_ /\ SND roots SUBSET FST roots /\ _`
    (assume_tac o CONJUNCT1) >>
  drule added_insts_emit_inst >> strip_tac >>
  qabbrev_tac `alloc = mk_inst st.cs_next_id ALLOCA [Lit (n2w sz)] [v]` >>
  mp_tac (full_beta (Q.INST [
    `before_emit` |-> `st`, `after_emit` |-> `next`,
    `issued` |-> `FST (roots:string set # string set)`,
    `opc` |-> `ALLOCA`, `operands` |-> `[Lit (n2w sz)]`, `v` |-> `v:string`]
    write_root_invariant_added_alloca)) >>
  impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >> simp[Abbr `alloc`]) >>
  disch_then (funpow 2 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  qexists_tac `(v INSERT FST roots,SND roots)` >>
  conj_tac >- simp[SUBSET_DEF, IN_INTER] >>
  conj_tac
  >- (match_mp_tac (full_beta (Q.INST [`before_emit` |-> `st`] value_only_write_append)) >>
      ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
      asm_simp_tac (srw_ss()) [Abbr `alloc`, mk_inst_def, mem_write_ops_def, SUBSET_DEF]) >>
  PURE_REWRITE_TAC [pairTheory.FST, pairTheory.SND] >>
  conj_tac >- simp[] >>
  `ci_mono first st /\ ci_mono next last /\ fn_has_code first last func` by
    (qpat_assum `ci_mono first st /\ _` (strip_assume_tac o BETA_RULE) >> simp[]) >>
  `MEM alloc (fn_insts func)` by
    (irule added_insts_function_member >> qexistsl_tac [`st`, `next`] >>
     fs[ci_mono_def] >> metis_tac[fn_has_code_split, cs_extends_trans]) >>
  `MEM alloc (added_insts st last)` by
    (mp_tac (Q.INST [`a` |-> `st`, `b` |-> `next`, `c` |-> `last`]
       added_insts_append) >> fs[ci_mono_def]) >>
  `v NOTIN FST roots` by
    (spose_not_then assume_tac >>
     qpat_assum `ci_mono first st /\ _` (strip_assume_tac o BETA_RULE) >>
     `reserved v alloc` by
       (first_assum irule >> simp[Abbr `alloc`, mk_inst_def]) >>
     qpat_assum `!w inst. reserved w inst ==> _`
       (qspecl_then [`v`, `alloc`] mp_tac) >>
     asm_simp_tac (srw_ss()) [Abbr `alloc`, mk_inst_def]) >>
  `v IN ptr_roots P func` by
    (simp[ptr_roots_def, alloca_roots_def] >> disj1_tac >> disj1_tac >>
     qexists_tac `alloc` >> simp[Abbr `alloc`, mk_inst_def, inst_output_def]) >>
  `v IN pointer_derived_vars func {v}` by
    (mp_tac (Q.INST [`roots` |-> `{v}`, `fn` |-> `func`] pointer_derived_vars_roots) >>
     simp[SUBSET_DEF]) >>
  qpat_assum `_ /\ SND roots SUBSET FST roots /\ _` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  qx_gen_tac `w` >> PURE_REWRITE_TAC [venomStateTheory.operand_11] >>
  disch_then (SUBST1_TAC o SYM) >>
  qx_gen_tac `r` >> disch_tac >> spose_not_then assume_tac >>
  `r IN alloca_roots func` by
    (qpat_assum `SND roots SUBSET alloca_roots func`
       (match_mp_tac o REWRITE_RULE [SUBSET_DEF]) >>
     first_assum ACCEPT_TAC) >>
  `r IN ptr_roots P func` by simp[ptr_roots_def] >>
  `r = v` by
    (qpat_assum `inline_ptr_single_root P func (Var v)`
       (qspecl_then [`r`, `v`] mp_tac o SIMP_RULE (srw_ss()) [inline_ptr_single_root_def]) >>
     asm_rewrite_tac[]) >>
  qpat_x_assum `r = v` SUBST_ALL_TAC >>
  qpat_assum `SND roots SUBSET FST roots`
    (qspec_then `v` mp_tac o REWRITE_RULE [SUBSET_DEF]) >>
  asm_rewrite_tac[]
QED

Triviality write_step_declared_local_alloca:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:unit``] write_step) last
    (^write_base_invariant P first last func ce reserved)
    (emit_local_alloca (ce with ce_vars := ce.ce_vars |+ (name,PtrVar (Var v) sz)) name)
    (\u. ^write_base_invariant P first last func
      (ce with ce_vars := ce.ce_vars |+ (name,PtrVar (Var v) sz)) reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  `emit_local_alloca (ce with ce_vars := ce.ce_vars |+ (name,PtrVar (Var v) sz)) name =
    emit_inst ALLOCA [Lit (n2w sz)] [v]` by
    simp[stmtLoweringTheory.emit_local_alloca_def, FLOOKUP_UPDATE] >>
  pop_assum SUBST1_TAC >>
  ho_match_mp_tac (full_beta (Q.INST [
    `pre'` |-> `^write_base_invariant P first last func ce reserved`,
    `post'` |-> `\u. ^write_at P first last func ce reserved (Var v)`]
    (INST_TYPE [alpha |-> ``:unit``] write_step_consequence))) >>
  conj_tac >- SIMP_TAC bool_ss [] >> conj_tac
  >- (match_mp_tac (full_beta write_step_named_alloca) >> simp[]) >>
  rpt gen_tac >> disch_then (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) >>
  qpat_assum `_ /\ SND _ SUBSET FST _ /\ _`
    (CONJUNCTS_THEN2 ASSUME_TAC (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) >>
  qpat_assum `_ /\ (!v'. Var v = Var v' ==> _)`
    (CONJUNCTS_THEN ASSUME_TAC) >>
  conj_tac
  >- (match_mp_tac (full_beta (Q.INST [`ce` |-> `ce`, `opnd` |-> `Var v`]
        write_root_invariant_rebind_usable)) >>
      conj_tac >> first_assum ACCEPT_TAC) >>
  simp_tac bool_ss [compile_env_accfupds] >>
  ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac
  >- (map_every qx_gen_tac [`key`, `w`, `n`] >>
      Cases_on `key = name` >> simp[FLOOKUP_UPDATE] >> metis_tac[]) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Triviality write_step_snapshot_value:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:vyper_value``] write_step) last
    (^write_base_invariant P first last func ce reserved)
    (compile_snapshot_vv cenv copy vv)
    (\v. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [exprLoweringTheory.compile_snapshot_vv_def] >>
  IF_CASES_TAC
  >- (write_bind_tac ``:operand`` `\v. ^write_base_invariant P first last func ce reserved` >>
      conj_tac >- (match_mp_tac (full_beta write_step_unwrap_value) >> simp[]) >>
      gen_tac >> write_base_return_tac) >>
  Cases_on `copy` >> PURE_REWRITE_TAC [COND_CLAUSES]
  >- (write_bind_tac ``:operand`` `\v. ^write_base_invariant P first last func ce reserved` >>
      conj_tac >- (match_mp_tac (full_beta write_step_materialize_value) >> simp[]) >>
      gen_tac >> write_base_return_tac) >>
  write_base_return_tac
QED

Triviality write_step_word_copy_to_code:
  fn_ptr_ok P func ==>
  ^(inst [alpha |-> ``:string``] write_step) last
    (^write_at P first last func ce reserved dst)
    (compile_word_copy_loop_base src dst cnt LocMemory LocCode ctor imm)
    (\v. ^write_at P first last func ce reserved dst)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [compile_word_copy_loop_base_def, LET_THM, comp_ignore_bind_def,
                    word_scale_def, REFL_CLAUSE, COND_CLAUSES] >> BETA_TAC >>
  PURE_REWRITE_TAC [REFL_CLAUSE, COND_CLAUSES] >>
  ntac 7 write_no_write_bind_tac >>
  ho_match_mp_tac (full_beta write_step_nonwriting_bind) >>
  conj_tac >- simp[no_write_or_invoke_emit_rule `EQ`] >>
  gen_tac >> ntac 2 write_no_write_bind_tac >>
  ntac 3 (ho_match_mp_tac (full_beta write_step_nonwriting_bind) >> conj_tac
    >- simp[full_beta no_write_or_invoke_ptr_load, full_beta no_write_scaled_source_offset] >> gen_tac) >>
  ho_match_mp_tac (full_beta (Q.INST [
    `post` |-> `\u. ^write_at P first last func ce reserved dst`]
    (INST_TYPE [alpha |-> ``:unit``, beta |-> ``:string``] write_step_bind))) >>
  conj_tac >-
    (PURE_REWRITE_TAC [compile_ptr_store_def] >> Cases_on `ctor` >>
     PURE_REWRITE_TAC [COND_CLAUSES]
     >- (ho_match_mp_tac (full_beta write_step_immutable_word_store) >> simp[]) >>
     ho_match_mp_tac (full_beta write_step_nonwriting) >>
     simp[full_beta no_write_or_invoke_emit_void, mk_inst_def, mem_write_ops_def]) >>
  gen_tac >> ntac 3 write_no_write_bind_tac >>
  ho_match_mp_tac (full_beta write_step_nonwriting) >>
  simp[full_beta no_write_or_invoke_loop_primitives]
QED

Triviality write_step_store_immutable_bytestring:
  fn_ptr_ok P func ==>
  ^(inst [alpha |-> ``:unit``] write_step) last
    (^write_at P first last func ce reserved dst)
    (compile_store_immutable_bytestring imm src dst)
    (\u. ^write_at P first last func ce reserved dst)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [compile_store_immutable_bytestring_def] >>
  ho_match_mp_tac (full_beta write_step_nonwriting_bind) >>
  conj_tac >- MATCH_ACCEPT_TAC (full_beta no_write_bytestring_word_count) >>
  gen_tac >>
  write_ignore_tac `^write_at P first last func ce reserved dst` >>
  conj_tac >- (match_mp_tac (full_beta write_step_word_copy_to_code) >> simp[]) >>
  write_at_return_tac
QED

Triviality write_step_typed_assignment_source:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:operand``] write_step) last
    (^write_base_invariant P first last func ce reserved)
    (if ~prim /\ ty <> src_ty /\ ~(is_bytestring_type ty /\ is_bytestring_type src_ty) then
       do norm <- compile_alloc_buffer sz;
          compile_store_memory_typed cenv norm.buf_operand ty src src_ty;
          return norm.buf_operand
       od
     else return src)
    (\v. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  IF_CASES_TAC >| [ALL_TAC, write_base_return_tac] >>
  allocate_write_buffer_tac `norm` >>
  match_mp_tac (full_beta write_step_at_return_after) >>
  mp_tac (full_beta write_step_typed_memory) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (MATCH_ACCEPT_TAC o CONJUNCT1)
QED

Triviality write_step_memory_assignment_copy:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:unit``] write_step) last
    (^write_at P first last func ce reserved dst)
    (do buf <- compile_alloc_buffer (type_memory_bytes cenv src_ty);
        compile_copy_memory buf.buf_operand src (type_memory_bytes cenv src_ty);
        compile_store_memory cenv buf.buf_operand dst ty src_ty
     od)
    (\u. ^write_at P first last func ce reserved dst)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  write_bind_tac ``:buffer`` `\buf roots st.
    ^write_at P first last func ce reserved buf.buf_operand roots st /\
    ^separated_write_operand P func roots dst` >>
  conj_tac
  >- (match_mp_tac (full_beta (Q.INST [
        `pre` |-> `^write_base_invariant P first last func ce reserved`,
        `post` |-> `\buf. ^write_at P first last func ce reserved buf.buf_operand`]
        (INST_TYPE [alpha |-> ``:buffer``] write_step_keep_destination_frame))) >>
      conj_tac >- (rpt gen_tac >> DISCH_THEN ACCEPT_TAC) >>
      conj_tac >- (rpt gen_tac >> DISCH_THEN (ACCEPT_TAC o CONJUNCT1)) >>
      match_mp_tac (full_beta write_step_alloc_buffer) >> simp[]) >>
  qx_gen_tac `buf` >>
  write_ignore_tac `\roots st.
    ^write_at P first last func ce reserved buf.buf_operand roots st /\
    ^separated_write_operand P func roots dst` >>
  conj_tac
  >- (write_roots_keep_at_tac ``:unit`` ``buf.buf_operand`` ``buf.buf_operand`` >>
      MATCH_ACCEPT_TAC (full_beta write_step_copy_memory)) >>
  ho_match_mp_tac (full_beta (Q.INST [
    `pre'` |-> `^write_at P first last func ce reserved dst`,
    `post'` |-> `\u. ^write_at P first last func ce reserved dst`]
    (INST_TYPE [alpha |-> ``:unit``] write_step_consequence))) >>
  conj_tac >- (rpt gen_tac >> disch_then (fn th => ACCEPT_TAC (CONJ (CONJUNCT1 (CONJUNCT1 th)) (CONJUNCT2 th)))) >>
  conj_tac >- (match_mp_tac (full_beta write_step_store_memory) >> simp[]) >>
  SIMP_TAC bool_ss []
QED

Triviality write_step_assign_value:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\ fn_ptr_ok P func ==>
  ^(inst [alpha |-> ``:unit``] write_step) last
    (^write_at P first last func ce reserved dst)
    (compile_assign_value cenv dst loc src prim src_loc ty src_ty sz)
    (\u. ^write_at P first last func ce reserved dst)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 2 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  Cases_on `loc` >>
  PURE_REWRITE_TAC [stmtLoweringTheory.compile_assign_value_def,
                    TypeBase.case_def_of ``:data_location``, LET_THM] >> BETA_TAC
  >- (IF_CASES_TAC >- (match_mp_tac (full_beta write_step_store_or_copy) >> simp[]) >>
      IF_CASES_TAC
      >- (PURE_REWRITE_TAC [fragFuelTheory.comp_bind_return] >> BETA_TAC >>
          match_mp_tac (full_beta write_step_memory_assignment_copy) >> simp[]) >>
      match_mp_tac (full_beta write_step_store_memory) >> simp[]) >>
  all_tac >~ [`emit_inst INVALID [] []`] >-
    (PURE_REWRITE_TAC [comp_ignore_bind_def] >>
     write_no_write_bind_tac >> write_at_return_tac) >>
  (write_bind_tac ``:operand`` `\v. ^write_at P first last func ce reserved dst` >>
   conj_tac
   >- (match_mp_tac (full_beta write_step_keep_destination) >>
       match_mp_tac (full_beta write_step_typed_assignment_source) >> simp[]) >>
   qx_gen_tac `value` >> IF_CASES_TAC) >>
  (FIRST [close_write_tac (ho_match_mp_tac (full_beta write_step_nonwriting) >>
      simp[full_beta no_write_or_invoke_emit_void, mk_inst_def, mem_write_ops_def,
           full_beta (cj 1 no_write_store_slots)]),
    close_write_tac (ho_match_mp_tac (full_beta write_step_immutable_word_store) >>
      first_assum ACCEPT_TAC),
    ALL_TAC]) >>
  IF_CASES_TAC >- (match_mp_tac (full_beta write_step_store_immutable_bytestring) >> simp[]) >>
  IF_CASES_TAC
  >- (ho_match_mp_tac (full_beta write_step_nonwriting_bind) >>
      conj_tac >- prove_readonly_suffix_tac >>
      gen_tac >> ho_match_mp_tac (full_beta write_step_immutable_word_store) >>
      first_assum ACCEPT_TAC) >>
  mp_tac (full_beta (Q.INST [
    `imm` |-> `cenv.ce_imm_alloca`, `src` |-> `value:operand`,
    `frame` |-> `\roots. ^separated_write_operand P func roots dst`]
    write_step_immutable_store_words)) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`(sz + 31) DIV 32`, `0`] ACCEPT_TAC)
QED

Triviality write_step_annassign:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\ fn_ptr_ok P func /\
  ^(inst [alpha |-> ``:vyper_value``] write_step) last
    (^write_base_invariant P first last func
      (ce with ce_vars := ce.ce_vars |+ (name,PtrVar (Var v) sz)) reserved)
    (compile_expr (ce with ce_vars := ce.ce_vars |+ (name,PtrVar (Var v) sz)) (expr_type e) e)
    (\r. ^write_base_invariant P first last func
      (ce with ce_vars := ce.ce_vars |+ (name,PtrVar (Var v) sz)) reserved) ==>
  ^(inst [alpha |-> ``:unit``] write_step) last
    (^write_base_invariant P first last func ce reserved)
    (compile_stmt (ce with ce_vars := ce.ce_vars |+ (name,PtrVar (Var v) sz))
      lctx ret_ty (AnnAssign name ty e))
    (\u. ^write_base_invariant P first last func
      (ce with ce_vars := ce.ce_vars |+ (name,PtrVar (Var v) sz)) reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 3 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  qabbrev_tac `local_env = ce with ce_vars := ce.ce_vars |+ (name,PtrVar (Var v) sz)` >>
  `FLOOKUP local_env.ce_vars name = SOME (PtrVar (Var v) sz)` by
    simp[Abbr `local_env`, FLOOKUP_UPDATE] >>
  PURE_REWRITE_TAC [stmtLoweringTheory.compile_stmt_def, LET_THM] >> BETA_TAC >>
  PURE_ASM_REWRITE_TAC [TypeBase.case_def_of ``:var_location``,
                        optionTheory.option_case_def] >> BETA_TAC >>
  write_ignore_tac `^write_base_invariant P first last func local_env reserved` >>
  conj_tac
  >- (qunabbrev_tac `local_env` >>
      match_mp_tac (full_beta write_step_declared_local_alloca) >> simp[]) >>
  write_bind_tac ``:vyper_value`` `\vv. ^write_base_invariant P first last func local_env reserved` >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qx_gen_tac `vv` >>
  write_bind_tac ``:operand`` `\v. ^write_base_invariant P first last func local_env reserved` >>
  conj_tac
  >- (IF_CASES_TAC >- write_base_return_tac >>
      match_mp_tac (full_beta write_step_unwrap_value) >> simp[]) >>
  qx_gen_tac `value` >>
  PURE_REWRITE_TAC [fragFuelTheory.comp_bind_return] >> BETA_TAC >>
  PURE_REWRITE_TAC [TypeBase.case_def_of ``:var_location``] >> BETA_TAC >>
  ho_match_mp_tac (full_beta (Q.INST [
    `pre'` |-> `^write_at P first last func local_env reserved (Var v)`,
    `post'` |-> `\u. ^write_at P first last func local_env reserved (Var v)`]
    (INST_TYPE [alpha |-> ``:unit``] write_step_consequence))) >>
  conj_tac
  >- (map_every qx_gen_tac [`roots`, `st`] >> disch_tac >>
      conj_tac >- first_assum ACCEPT_TAC >>
      qpat_assum `_ /\ SND roots SUBSET FST roots /\ _`
        (CONJUNCTS_THEN2 ASSUME_TAC (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) >>
      conj_tac
      >- (match_mp_tac (full_beta (Q.INST [`name` |-> `name`,
           `opnd` |-> `Var v`, `sz` |-> `sz`, `ce` |-> `local_env`]
           write_root_invariant_lookup_memory)) >>
          conj_tac >> first_assum ACCEPT_TAC) >>
      qx_gen_tac `w` >> PURE_REWRITE_TAC [venomStateTheory.operand_11] >>
      disch_then (SUBST1_TAC o SYM) >>
      qpat_assum `!nm w size. FLOOKUP local_env.ce_vars nm = SOME (PtrVar (Var w) size) ==> _`
        (qspecl_then [`name`, `v`, `sz`] (drule_then ACCEPT_TAC))) >>
  conj_tac >| [ALL_TAC, rpt gen_tac >> disch_then (ACCEPT_TAC o CONJUNCT1)] >>
  IF_CASES_TAC
  >- (match_mp_tac (full_beta write_step_store_or_copy) >> simp[]) >>
  match_mp_tac (full_beta write_step_assign_value) >> simp[]
QED

Triviality no_write_begin_slot_loop:
  ^(inst [alpha |-> ``:string # string # string``] instruction_suffix_step) (^no_write_or_invoke)
    (begin_slot_loop tag cnt)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  PURE_REWRITE_TAC [begin_slot_loop_def, comp_ignore_bind_def] >>
  rpt no_writes_tac
QED

Triviality no_write_clear_slot_words:
  (opc = SSTORE \/ opc = TSTORE) ==>
  !n off. ^(inst [alpha |-> ``:unit``] instruction_suffix_step) (^no_write_or_invoke)
    (clear_slot_words opc dst off n)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >> Induct
  >- simp[clear_slot_words_def, added_insts_return_every] >>
  gen_tac >> PURE_REWRITE_TAC [clear_slot_words_def, comp_ignore_bind_def] >>
  rpt (FIRST [no_writes_step_tac,
     close_write_tac (Cases_on `opc` >>
       gvs[full_beta no_write_or_invoke_emit_void, mk_inst_def, mem_write_ops_def]),
     IF_CASES_TAC, gen_tac])
QED

Triviality no_write_clear_slots:
  (!cenv dst ty opc. (opc = SSTORE \/ opc = TSTORE) ==>
    ^(inst [alpha |-> ``:unit``] instruction_suffix_step) (^no_write_or_invoke)
      (compile_store_empty_slots cenv dst ty opc)) /\
  (!cenv dst tys off opc. (opc = SSTORE \/ opc = TSTORE) ==>
    ^(inst [alpha |-> ``:unit``] instruction_suffix_step) (^no_write_or_invoke)
      (compile_clear_slot_members cenv dst tys off opc))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  ho_match_mp_tac compile_store_empty_slots_ind >>
  rpt conj_tac >> rpt gen_tac >> rpt disch_tac >>
  PURE_ONCE_REWRITE_TAC [compile_store_empty_slots_def] >>
  REPEAT (CHANGED_TAC (PURE_REWRITE_TAC [LET_THM, comp_ignore_bind_def] >> BETA_TAC)) >>
  TRY (Cases_on `opc` >> fs[]) >>
  rpt (FIRST [
    close_write_tac (simp[full_beta no_write_end_slot_loop, full_beta no_write_begin_slot_loop,
                          full_beta no_write_clear_slot_words]),
    first_assum (fn th => close_write_tac (match_mp_tac th >> simp[])),
    no_writes_step_tac, IF_CASES_TAC, CASE_TAC, gen_tac]) >>
  fs[] >> rpt (first_assum (fn th => close_write_tac (match_mp_tac th >> simp[])))
QED

Triviality write_step_store_at_loc:
  fn_ptr_ok P func ==>
  ^(inst [alpha |-> ``:unit``] write_step) last
    (^write_at P first last func ce reserved dst)
    (compile_store_at_loc imm dst value loc)
    (\u. ^write_at P first last func ce reserved dst)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  Cases_on `loc` >> TRY (rename1 `SOME loc` >> Cases_on `loc`) >>
  PURE_REWRITE_TAC [stmtLoweringTheory.compile_store_at_loc_def] >>
  FIRST [
    close_write_tac (match_mp_tac (full_beta write_step_store_or_copy) >> simp[]),
    close_write_tac (ho_match_mp_tac (full_beta write_step_nonwriting) >>
      simp[full_beta no_write_or_invoke_emit_void, mk_inst_def, mem_write_ops_def]),
    ho_match_mp_tac (full_beta write_step_immutable_word_store) >> first_assum ACCEPT_TAC]
QED

val write_expr_callback = ``\P first last func ce reserved es.
  !e. MEM e es ==>
    ^(inst [alpha |-> ``:vyper_value``] write_step) last
      (^write_base_invariant P first last func ce reserved)
      (compile_expr ce (expr_type e) e)
      (\v. ^write_base_invariant P first last func ce reserved)``;

val write_desc_type = ``:operand # data_location option # place_ty option``;
val write_desc = mk_var ("desc", write_desc_type);
val write_desc_post = ``\P first last func ce reserved ^write_desc.
  ^write_at P first last func ce reserved (FST ^write_desc)``;

Triviality write_step_assign_target:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\ fn_ptr_ok P func /\
  ^write_expr_callback P first last func ce reserved (e :: target_indices bt) ==>
  ^(inst [alpha |-> ``:unit``] write_step) last
    (^write_base_invariant P first last func ce reserved)
    (compile_stmt ce lctx ret_ty (Assign (BaseTarget bt) e))
    (\u. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 3 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  PURE_REWRITE_TAC [stmtLoweringTheory.compile_stmt_def, LET_THM] >> BETA_TAC >>
  IF_CASES_TAC
  >- (write_bind_tac write_desc_type `^write_desc_post P first last func ce reserved` >>
      conj_tac
      >- (match_mp_tac (full_beta write_step_compile_get_target_ptr) >>
          conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
          gen_tac >> disch_tac >> first_assum match_mp_tac >> simp[MEM]) >>
      Cases >> rename1 `(dst,info)` >> Cases_on `info` >>
      REPEAT (CHANGED_TAC (PURE_REWRITE_TAC [pairTheory.UNCURRY, LET_THM,
        pairTheory.FST, pairTheory.SND] >> BETA_TAC)) >>
      rename1 `compile_store_at_loc ce.ce_imm_alloca dst (Lit 0w) loc` >>
      write_action_cases_tac
      >- (ho_match_mp_tac (full_beta (Q.INST [
            `pre'` |-> `^write_at P first last func ce reserved dst`,
            `post'` |-> `\u. ^write_at P first last func ce reserved dst`]
            (INST_TYPE [alpha |-> ``:unit``] write_step_consequence))) >>
          conj_tac >- SIMP_TAC bool_ss [] >>
          conj_tac >- (match_mp_tac (full_beta write_step_store_at_loc) >> first_assum ACCEPT_TAC) >>
          rpt gen_tac >> disch_then (ACCEPT_TAC o CONJUNCT1)) >>
      forget_write_address_tac ``:unit`` >>
      match_mp_tac (full_beta write_base_nonwriting) >>
      Cases_on `loc = SOME LocTransient` >> PURE_ASM_REWRITE_TAC [COND_CLAUSES] >>
      (match_mp_tac (full_beta (cj 1 no_write_clear_slots)) >> simp[])) >>
  write_bind_tac ``:vyper_value`` `\v. ^write_base_invariant P first last func ce reserved` >>
  conj_tac >- (first_assum match_mp_tac >> simp[MEM]) >>
  qx_gen_tac `vv0` >>
  write_bind_tac ``:vyper_value`` `\v. ^write_base_invariant P first last func ce reserved` >>
  conj_tac
  >- (IF_CASES_TAC
      >- (match_mp_tac (full_beta write_step_snapshot_value) >> simp[]) >>
      write_base_return_tac) >>
  qx_gen_tac `vv` >>
  write_bind_tac write_desc_type `^write_desc_post P first last func ce reserved` >>
  conj_tac
  >- (match_mp_tac (full_beta write_step_compile_get_target_ptr) >>
      conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
      gen_tac >> disch_tac >> first_assum match_mp_tac >> simp[MEM]) >>
  qx_gen_tac `desc` >>
  REPEAT (CHANGED_TAC (PURE_REWRITE_TAC [fragFuelTheory.comp_bind_return] >> BETA_TAC)) >>
  write_bind_tac ``:operand`` `\v. ^write_at P first last func ce reserved
    (FST (desc:operand # data_location option # place_ty option))` >>
  conj_tac
  >- (match_mp_tac (full_beta write_step_keep_destination) >>
      match_mp_tac (full_beta write_step_unwrap_value) >> simp[]) >>
  qx_gen_tac `value` >>
  REPEAT (CHANGED_TAC (PURE_REWRITE_TAC [fragFuelTheory.comp_bind_return] >> BETA_TAC)) >>
  Cases_on `FST (SND (desc:operand # data_location option # place_ty option))` >>
  PURE_ASM_REWRITE_TAC [optionTheory.option_case_def] >> BETA_TAC
  >- (forget_write_address_tac ``:unit`` >>
      match_mp_tac (full_beta write_base_nonwriting) >>
      simp[full_beta no_write_or_invoke_emit_void, mk_inst_def, mem_write_ops_def]) >>
  ho_match_mp_tac (full_beta (Q.INST [
    `pre'` |-> `^write_at P first last func ce reserved (FST (desc:operand # data_location option # place_ty option))`,
    `post'` |-> `\u. ^write_at P first last func ce reserved (FST (desc:operand # data_location option # place_ty option))`]
    (INST_TYPE [alpha |-> ``:unit``] write_step_consequence))) >>
  conj_tac >- SIMP_TAC bool_ss [] >>
  conj_tac >- (match_mp_tac (full_beta write_step_assign_value) >> simp[]) >>
  rpt gen_tac >> disch_then (ACCEPT_TAC o CONJUNCT1)
QED

val no_write_ordinary_tac =
  rpt (FIRST [no_writes_step_tac, IF_CASES_TAC, CASE_TAC,
    pairarg_tac >> BETA_TAC, gen_tac]);

Triviality no_write_clamp:
  ^(inst [alpha |-> ``:unit``] instruction_suffix_step) (^no_write_or_invoke) (compile_clamp value ty) /\
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke) (clamp_and_return value ty)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> conj_tac >>
  PURE_REWRITE_TAC [exprLoweringTheory.clamp_and_return_def,
    exprLoweringTheory.compile_clamp_def, LET_THM, comp_ignore_bind_def] >> BETA_TAC >>
  Cases_on `type_bounds ty` >>
  PURE_ASM_REWRITE_TAC [pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND] >> BETA_TAC >>
  no_write_ordinary_tac
QED

val no_write_arithmetic_bind_tac =
  ho_match_mp_tac (full_beta instruction_suffix_bind) >> conj_tac;

val no_write_arithmetic_atom_tac =
  close_write_tac (simp (map full_beta
    [no_write_clamp, no_write_or_invoke_loop_primitives, no_write_or_invoke_emit_void] @
    [added_insts_return_every, mk_inst_def, mem_write_ops_def]));

fun no_write_arithmetic_step_tac (goal as (_, tm)) =
  let
    val body = snd (dest_forall tm)
    val action = rator (rand (rand (lhand body)))
    val head = fst (strip_comb action)
  in
    (if same_const head ``comp_bind`` then
       no_write_arithmetic_bind_tac
     else if same_const head ``emit_op`` then
       match_mp_tac (full_beta (Q.INST [`ok` |-> `^no_write_or_invoke`] instruction_suffix_emit_op)) >>
       REPEAT IF_CASES_TAC >> simp[mk_inst_def, mem_write_ops_def]
     else if is_cond action then IF_CASES_TAC
     else if can TypeBase.dest_case action then CASE_TAC
     else (no_write_arithmetic_atom_tac ORELSE IF_CASES_TAC)) goal
  end handle HOL_ERR _ =>
    (FIRST [gen_tac, pairarg_tac >> BETA_TAC] goal);

Triviality no_write_binop:
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke)
    (compile_binop bop x y ty bas exp)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> Cases_on `bop` >>
  PURE_REWRITE_TAC [exprLoweringTheory.compile_binop_def,
    exprLoweringTheory.compile_safe_add_def, exprLoweringTheory.compile_safe_sub_def,
    exprLoweringTheory.compile_safe_mul_def, exprLoweringTheory.compile_mul_overflow_check_def,
    exprLoweringTheory.compile_safe_div_def, exprLoweringTheory.compile_safe_mod_def,
    exprLoweringTheory.compile_safe_decimal_div_def, exprLoweringTheory.compile_safe_pow_def,
    exprLoweringTheory.compile_compare_def, exprLoweringTheory.wrap_truncate_def,
    builtinSimpleTheory.compile_select_def, LET_THM, comp_ignore_bind_def] >> BETA_TAC >>
  PURE_REWRITE_TAC [TypeBase.case_def_of ``:binop``]
  >- rpt no_write_arithmetic_step_tac
  >- rpt no_write_arithmetic_step_tac
  >- rpt no_write_arithmetic_step_tac
  >- rpt no_write_arithmetic_step_tac >>
  all_tac >~ [`emit_op Exp [x; y]`]
  >- rpt no_write_arithmetic_step_tac >>
  rpt no_write_arithmetic_step_tac
QED

Triviality no_write_augassign_load:
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke)
    (if loc = LocCode then compile_ptr_load ctor imm loc dst
     else emit_op (case loc of LocStorage => SLOAD | LocTransient => TLOAD | _ => MLOAD) [dst])
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> Cases_on `loc` >>
  simp (full_beta no_write_or_invoke_ptr_load :: map no_write_or_invoke_emit_rule [`MLOAD`, `SLOAD`, `TLOAD`])
QED

Triviality write_step_augassign_store:
  fn_ptr_ok P func ==>
  ^(inst [alpha |-> ``:unit``] write_step) last
    (^write_at P first last func ce reserved dst)
    (if loc = LocCode then compile_ptr_store ctor imm loc dst value
     else emit_void (case loc of LocStorage => SSTORE | LocTransient => TSTORE | _ => MSTORE)
       [dst; value])
    (\u. ^write_at P first last func ce reserved dst)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  `(if loc = LocCode then compile_ptr_store ctor imm loc dst value
    else emit_void (case loc of LocStorage => SSTORE | LocTransient => TSTORE | _ => MSTORE)
      [dst;value]) =
   (if loc = LocCalldata then emit_void MSTORE [dst;value]
    else compile_ptr_store ctor imm loc dst value)` by
    (Cases_on `loc` >> simp[compile_ptr_store_def]) >>
  pop_assum SUBST1_TAC >> IF_CASES_TAC
  >- (match_mp_tac (full_beta write_step_store_or_copy) >> simp[]) >>
  match_mp_tac (full_beta write_step_ptr_store) >> first_assum ACCEPT_TAC
QED

Triviality write_step_augassign:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\ fn_ptr_ok P func /\
  ^write_expr_callback P first last func ce reserved (e :: target_indices bt) /\
  ^(inst [alpha |-> ``:vyper_value``] write_step) last
    (^write_base_invariant P first last func ce reserved) (compile_expr ce ty e)
    (\v. ^write_base_invariant P first last func ce reserved) ==>
  ^(inst [alpha |-> ``:unit``] write_step) last
    (^write_base_invariant P first last func ce reserved)
    (compile_stmt ce lctx ret_ty (AugAssign ty bt bop e))
    (\u. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 4 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  PURE_REWRITE_TAC [stmtLoweringTheory.compile_stmt_def] >>
  write_bind_tac write_desc_type `^write_desc_post P first last func ce reserved` >>
  conj_tac
  >- (match_mp_tac (full_beta write_step_compile_get_target_ptr) >>
      conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
      gen_tac >> disch_tac >> first_assum match_mp_tac >> simp[MEM]) >>
  qx_gen_tac `desc` >> PairCases_on `desc` >>
  REPEAT (CHANGED_TAC (PURE_REWRITE_TAC [fragFuelTheory.comp_bind_return, pairTheory.FST,
    pairTheory.SND] >> BETA_TAC)) >>
  Cases_on `desc1` >> PURE_REWRITE_TAC [optionTheory.option_case_def] >> BETA_TAC
  >- (forget_write_address_tac ``:unit`` >>
      match_mp_tac (full_beta write_base_nonwriting) >>
      simp[full_beta no_write_or_invoke_emit_void, mk_inst_def, mem_write_ops_def]) >>
  REPEAT (CHANGED_TAC (PURE_REWRITE_TAC [fragFuelTheory.comp_bind_return] >> BETA_TAC)) >>
  ho_match_mp_tac (full_beta write_step_nonwriting_bind) >>
  conj_tac >- MATCH_ACCEPT_TAC (full_beta no_write_augassign_load) >>
  gen_tac >>
  write_bind_tac ``:operand`` `\v. ^write_at P first last func ce reserved desc0` >>
  conj_tac
  >- (match_mp_tac (full_beta write_step_keep_destination) >>
      match_mp_tac (full_beta write_step_lower_value) >>
      conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >> first_assum ACCEPT_TAC) >>
  gen_tac >>
  ho_match_mp_tac (full_beta write_step_nonwriting_bind) >>
  conj_tac >- MATCH_ACCEPT_TAC (full_beta no_write_binop) >>
  gen_tac >>
  ho_match_mp_tac (full_beta (Q.INST [
    `pre'` |-> `^write_at P first last func ce reserved desc0`,
    `post'` |-> `\u. ^write_at P first last func ce reserved desc0`]
    (INST_TYPE [alpha |-> ``:unit``] write_step_consequence))) >>
  conj_tac >- SIMP_TAC bool_ss [] >>
  conj_tac >- (match_mp_tac (full_beta write_step_augassign_store) >> simp[]) >>
  rpt gen_tac >> disch_then (ACCEPT_TAC o CONJUNCT1)
QED

Triviality write_step_copy_to_buffer:
  MEM opc [MCOPY; CALLDATACOPY; DLOADBYTES; CODECOPY; RETURNDATACOPY] ==>
  ^(inst [alpha |-> ``:unit``] write_step) last
    (^write_at P first last func ce reserved dst)
    (emit_void opc [dst; src; len])
    (\u. ^write_at P first last func ce reserved dst)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (STRIP_ASSUME_TAC o SIMP_RULE (srw_ss()) [MEM]) >>
  match_mp_tac (full_beta write_step_emit_void_at_roots) >>
  simp[mk_inst_def, mem_write_ops_def]
QED

Triviality write_step_deploy_epilogue:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:unit``] write_step) last
    (^write_base_invariant P first last func ce reserved)
    (compile_constructor_epilogue runtime_sz imm_sz imm_buf)
    (\u. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [moduleLoweringTheory.compile_constructor_epilogue_def, LET_THM] >>
  BETA_TAC >> IF_CASES_TAC
  >- (write_bind_tac ``:operand`` `\dst. ^write_at P first last func ce reserved dst` >>
      conj_tac >- (match_mp_tac (full_beta write_step_literal_alloca) >> simp[]) >>
      qx_gen_tac `dst` >>
      qabbrev_tac `copy_imm =
        do at <- emit_op ADD [dst; Lit (n2w runtime_sz)];
           emit_void MCOPY [at; imm_buf; Lit (n2w imm_sz)] od` >>
      `^(inst [alpha |-> ``:unit``] write_step) last (^write_at P first last func ce reserved dst)
        copy_imm (\u. ^write_at P first last func ce reserved dst)` by
        (qunabbrev_tac `copy_imm` >> CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
         ho_match_mp_tac (full_beta write_step_add_literal_bind) >>
         ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
         gen_tac >> match_mp_tac (full_beta write_step_copy_to_buffer) >> simp[]) >>
      mp_tac (full_beta (Q.INST [
        `pre` |-> `^write_at P first last func ce reserved dst`,
        `midpost` |-> `^write_at P first last func ce reserved dst`,
        `final` |-> `\u. ^write_base_invariant P first last func ce reserved`,
        `m` |-> `copy_imm`,
        `tail` |-> `do emit_void CODECOPY [dst; Label "runtime_begin"; Lit (n2w runtime_sz)];
                       emit_inst RETURN [dst; Lit (n2w (runtime_sz + imm_sz))] [] od`]
        (INST_TYPE [alpha |-> ``:unit``, beta |-> ``:unit``] write_step_ignore_bind))) >>
      impl_tac
      >- (conj_tac >- first_assum (ACCEPT_TAC o full_beta) >>
          write_ignore_tac `^write_at P first last func ce reserved dst` >>
          conj_tac >- (match_mp_tac (full_beta write_step_copy_to_buffer) >> simp[]) >>
          forget_write_address_tac ``:unit`` >>
          match_mp_tac (full_beta write_base_nonwriting) >>
          prove_readonly_suffix_tac) >>
      qunabbrev_tac `copy_imm` >>
      REPEAT (CHANGED_TAC (PURE_REWRITE_TAC [comp_ignore_bind_def, comp_bind_assoc] >> BETA_TAC)) >>
      DISCH_THEN ACCEPT_TAC) >>
  allocate_write_buffer_tac `buf` >>
  write_ignore_tac `^write_at P first last func ce reserved buf.buf_operand` >>
  conj_tac >- (match_mp_tac (full_beta write_step_copy_to_buffer) >> simp[]) >>
  forget_write_address_tac ``:unit`` >>
  match_mp_tac (full_beta write_base_nonwriting) >>
  prove_readonly_suffix_tac
QED

Triviality write_step_simple_deploy:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:unit``] write_step) last
    (^write_base_invariant P first last func ce reserved)
    (compile_simple_deploy runtime_sz imm_sz)
    (\u. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [moduleLoweringTheory.compile_simple_deploy_def, LET_THM] >> BETA_TAC >>
  allocate_write_buffer_tac `buf` >>
  write_ignore_tac `^write_at P first last func ce reserved buf.buf_operand` >>
  conj_tac >- (match_mp_tac (full_beta write_step_copy_to_buffer) >> simp[]) >>
  forget_write_address_tac ``:unit`` >>
  match_mp_tac (full_beta write_base_nonwriting) >>
  prove_readonly_suffix_tac
QED

Triviality no_write_fresh_vars:
  !n. ^(inst [alpha |-> ``:string list``] no_write_step) (fresh_vars n)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> Induct
  >- simp[emitHelperTheory.fresh_vars_def, added_insts_return_every] >>
  PURE_REWRITE_TAC [emitHelperTheory.fresh_vars_def] >>
  match_mp_tac (full_beta no_write_bind) >> conj_tac
  >- MATCH_ACCEPT_TAC (full_beta (cj 4 no_write_primitives)) >>
  gen_tac >> BETA_TAC >> match_mp_tac (full_beta no_write_bind) >>
  simp[added_insts_return_every]
QED

Triviality no_write_invoke_multi:
  ^(inst [alpha |-> ``:operand list``] no_write_step) (emit_multi_op INVOKE ops n)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  PURE_REWRITE_TAC [emitHelperTheory.emit_multi_op_def, comp_ignore_bind_def] >>
  match_mp_tac (full_beta no_write_bind) >> conj_tac
  >- MATCH_ACCEPT_TAC (full_beta no_write_fresh_vars) >>
  gen_tac >> BETA_TAC >> match_mp_tac (full_beta no_write_bind) >>
  simp[full_beta no_write_primitives, added_insts_return_every, mk_inst_def, mem_write_ops_def]
QED

Triviality write_step_invoke_void_roots:
  ^(inst [alpha |-> ``:unit``] value_only_write_step) last
    (\roots st. ^value_only_write_invariant P first last func ce reserved roots st /\
      (ret_buf_label label ==> ?v rest. ops = Var v :: rest /\ v IN SND roots))
    (emit_void INVOKE (Label label :: ops))
    (\u. ^value_only_write_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  ho_match_mp_tac (full_beta (Q.INST [
    `pre'` |-> `\roots st. ^value_only_write_invariant P first last func ce reserved roots st /\
      (ret_buf_label label ==> ?v rest. ops = Var v :: rest /\ v IN SND roots)`,
    `post'` |-> `\u roots st. ^value_only_write_invariant P first last func ce reserved roots st /\
      (ret_buf_label label ==> ?v rest. ops = Var v :: rest /\ v IN SND roots)`]
    (INST_TYPE [alpha |-> ``:unit``] write_step_consequence))) >>
  conj_tac >- (rpt gen_tac >> disch_then ACCEPT_TAC) >>
  conj_tac >| [ALL_TAC, rpt gen_tac >> disch_then (ACCEPT_TAC o CONJUNCT1)] >>
  match_mp_tac (full_beta (Q.INST [
    `frame` |-> `\roots. ret_buf_label label ==> ?v rest. ops = Var v :: rest /\ v IN SND roots`]
    (INST_TYPE [alpha |-> ``:unit``] write_step_nonwriting_classified))) >>
  conj_tac >- (match_mp_tac (full_beta no_write_emit_void) >> simp[mk_inst_def, mem_write_ops_def]) >>
  rpt gen_tac >> strip_tac >> Cases_on `emit_void INVOKE (Label label :: ops) st` >>
  drule_then strip_assume_tac added_insts_emit_void >>
  asm_simp_tac (srw_ss()) [mk_inst_def, decode_invoke_def]
QED

fun write_staging_tac env es flags tys =
  mp_tac (full_beta (Q.INST [`cenv` |-> env] write_step_stage_intcall_args)) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [es, flags, tys] match_mp_tac) >>
  first_assum ACCEPT_TAC;

Triviality write_step_internal_call:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  (ret_buf_label (internal_fn_label (cenv.ce_func_ids (nsid_to_string id))
      (nsid_to_string id) (cenv.ce_func_param_types (nsid_to_string id)) cenv.ce_is_ctor) ==>
   ?rbs flags. cenv.ce_func_info (nsid_to_string id) = (0,rbs,flags) /\ 0 < rbs) /\
  (!e. MEM e args ==> ^(inst [alpha |-> ``:vyper_value``] value_only_write_step) last
    (^value_only_write_invariant P first last func ce reserved) (cfn cenv (expr_type e) e)
    (\v. ^value_only_write_invariant P first last func ce reserved)) /\
  (!e. MEM e (omitted_defaults cenv (nsid_to_string id) (LENGTH args)) ==>
    ^(inst [alpha |-> ``:vyper_value``] value_only_write_step) last
    (^value_only_write_invariant P first last func ce reserved)
    (cfn (cenv_without_defaults cenv (nsid_to_string id)) (expr_type e) e)
    (\v. ^value_only_write_invariant P first last func ce reserved)) ==>
  ^(inst [alpha |-> ``:vyper_value``] value_only_write_step) last
    (^value_only_write_invariant P first last func ce reserved)
    (compile_call cfn cenv ret_ty ty (IntCall ack id) args default_ret)
    (\v. ^value_only_write_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 4 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  qabbrev_tac `name = nsid_to_string id` >>
  Cases_on `cenv.ce_func_info name` >> rename1 `cenv.ce_func_info name = (returned,info)` >>
  Cases_on `info` >> rename1 `cenv.ce_func_info name = (returned,ret_bytes,flags)` >>
  qabbrev_tac `defaults = omitted_defaults cenv name (LENGTH args)` >>
  qabbrev_tac `arg_types = TAKE (LENGTH args + LENGTH defaults) (cenv.ce_func_param_types name)` >>
  qabbrev_tac `label = internal_fn_label (cenv.ce_func_ids name) name
                   (cenv.ce_func_param_types name) cenv.ce_is_ctor` >>
  qabbrev_tac `result_ty = cenv.ce_func_return_type name` >>
  qabbrev_tac `stage =
    do supplied <- compile_stage_intcall_args cfn cenv args flags arg_types;
       omitted <- compile_stage_intcall_args cfn (cenv_without_defaults cenv name) defaults
         (DROP (LENGTH args) flags) (DROP (LENGTH args) arg_types);
       return (supplied ++ omitted)
    od` >>
  `^(inst [alpha |-> ``:operand list``] value_only_write_step) last
     (^value_only_write_invariant P first last func ce reserved) stage
     (\v. ^value_only_write_invariant P first last func ce reserved)` by
    (qunabbrev_tac `stage` >> CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
     write_roots_bind_tac ``:operand list`` `\v. ^value_only_write_invariant P first last func ce reserved` >>
     conj_tac
     >- write_staging_tac `cenv` `args` `flags` `arg_types` >>
     gen_tac >>
     write_roots_bind_tac ``:operand list`` `\v. ^value_only_write_invariant P first last func ce reserved` >>
     conj_tac
     >- write_staging_tac `cenv_without_defaults cenv name` `defaults`
          `DROP (LENGTH args) flags` `DROP (LENGTH args) arg_types` >>
     gen_tac >> write_roots_return_tac) >>
  Cases_on `returned = 0`
  >- (Cases_on `ret_bytes = 0`
      >- (`compile_call cfn cenv ret_ty ty (IntCall ack id) args default_ret =
           do ops <- stage;
              emit_void INVOKE (Label label :: ops);
              return (StackValue result_ty (Lit 0w))
           od` by
           (simp[FUN_EQ_THM, exprLoweringTheory.compile_call_def, Abbr `stage`,
              comp_bind_def, comp_ignore_bind_def, comp_return_def, GSYM markerTheory.Abbrev_def] >>
            gen_tac >> rpt (pairarg_tac >> gvs[GSYM markerTheory.Abbrev_def])) >>
          pop_assum SUBST1_TAC >>
          write_roots_bind_tac ``:operand list`` `\v. ^value_only_write_invariant P first last func ce reserved` >>
          conj_tac >- first_assum (ACCEPT_TAC o full_beta) >>
          qx_gen_tac `ops` >>
          write_roots_ignore_tac `^value_only_write_invariant P first last func ce reserved` >>
          conj_tac
          >- (`~ret_buf_label label` by
                (simp_tac (srw_ss()) [Abbr `label`, Abbr `name`] >> strip_tac >>
                 qpat_assum `ret_buf_label (internal_fn_label _ _ _ _) ==> _`
                   (drule_then mp_tac) >> asm_simp_tac (srw_ss()) []) >>
              mp_tac (full_beta (Q.INST [`ops` |-> `ops:operand list`, `label` |-> `label:string`]
                write_step_invoke_void_roots)) >>
              PURE_ASM_REWRITE_TAC [IMP_CLAUSES, AND_CLAUSES] >> disch_then ACCEPT_TAC) >>
          write_roots_return_tac) >>
      `compile_call cfn cenv ret_ty ty (IntCall ack id) args default_ret =
         do buf <- compile_alloc_buffer ret_bytes;
            ops <- stage;
            emit_void INVOKE (Label label :: buf.buf_operand :: ops);
            return (LocatedValue result_ty (base_ptr buf))
         od` by
        (simp[FUN_EQ_THM, exprLoweringTheory.compile_call_def, Abbr `stage`,
           comp_bind_def, comp_ignore_bind_def, comp_return_def, GSYM markerTheory.Abbrev_def] >>
         gen_tac >> POP_ASSUM_LIST kall_tac >> rpt (pairarg_tac >> gvs[GSYM markerTheory.Abbrev_def])) >>
      pop_assum SUBST1_TAC >>
      write_roots_bind_tac ``:buffer`` `^tagged_write_buffer` >>
      conj_tac >- (match_mp_tac (full_beta write_step_alloc_tagged_buffer) >> asm_rewrite_tac[]) >>
      qx_gen_tac `buf` >>
      write_roots_bind_tac ``:operand list`` `\ops. ^tagged_write_buffer buf` >>
      conj_tac
      >- (match_mp_tac (full_beta (Q.INST [
            `pre` |-> `^value_only_write_invariant P first last func ce reserved`,
            `post` |-> `\ops. ^value_only_write_invariant P first last func ce reserved`,
            `frame` |-> `\roots. ?v. buf.buf_operand = Var v /\ v IN SND roots`]
            (INST_TYPE [alpha |-> ``:operand list``] write_step_keep_issued_roots))) >>
          conj_tac >- first_assum (ACCEPT_TAC o full_beta) >>
          rpt gen_tac >> disch_then (CONJUNCTS_THEN2 (assume_tac o CONJUNCT1 o CONJUNCT2)
            (Q.X_CHOOSE_THEN `v` STRIP_ASSUME_TAC)) >>
          qexists_tac `v` >> asm_rewrite_tac[] >>
          qpat_assum `SND _ SUBSET SND _` (irule o REWRITE_RULE [SUBSET_DEF]) >>
          first_assum ACCEPT_TAC) >>
      qx_gen_tac `ops` >>
      write_roots_ignore_tac `^value_only_write_invariant P first last func ce reserved` >>
      conj_tac
      >- (ho_match_mp_tac (full_beta (Q.INST [
            `pre'` |-> `\roots st. ^value_only_write_invariant P first last func ce reserved roots st /\
              (ret_buf_label label ==> ?v rest. buf.buf_operand :: ops = Var v :: rest /\ v IN SND roots)`,
            `post'` |-> `\u. ^value_only_write_invariant P first last func ce reserved`]
            (INST_TYPE [alpha |-> ``:unit``] write_step_consequence_roots))) >>
          conj_tac
          >- (rpt gen_tac >> disch_then (CONJUNCTS_THEN2 ASSUME_TAC
                (Q.X_CHOOSE_THEN `v` STRIP_ASSUME_TAC)) >>
              conj_tac >- first_assum ACCEPT_TAC >>
              disch_tac >> qexistsl [`v`, `ops`] >> asm_rewrite_tac[]) >>
          conj_tac >- MATCH_ACCEPT_TAC (full_beta write_step_invoke_void_roots) >>
          rpt gen_tac >> DISCH_THEN ACCEPT_TAC) >>
      write_roots_return_tac) >>
  `compile_call cfn cenv ret_ty ty (IntCall ack id) args default_ret =
     do buf <- compile_alloc_buffer (32 * returned);
        ops <- stage;
        results <- emit_multi_op INVOKE (Label label :: ops) returned;
        store_multi_results buf.buf_operand results 0;
        return (LocatedValue result_ty (base_ptr buf))
     od` by
    (simp[FUN_EQ_THM, exprLoweringTheory.compile_call_def, Abbr `stage`,
       comp_bind_def, comp_ignore_bind_def, comp_return_def, GSYM markerTheory.Abbrev_def] >>
     gen_tac >> POP_ASSUM_LIST kall_tac >>
     rpt (pairarg_tac >> gvs[GSYM markerTheory.Abbrev_def])) >>
  pop_assum SUBST1_TAC >>
  write_roots_bind_tac ``:buffer`` `\buf. ^value_only_write_at P first last func ce reserved buf.buf_operand` >>
  conj_tac >- (match_mp_tac (full_beta write_step_alloc_buffer_roots) >> asm_rewrite_tac[]) >>
  qx_gen_tac `buf` >>
  write_roots_bind_tac ``:operand list`` `\v. ^value_only_write_at P first last func ce reserved buf.buf_operand` >>
  conj_tac
  >- (match_mp_tac (full_beta write_step_keep_destination) >>
      first_assum (ACCEPT_TAC o full_beta)) >>
  qx_gen_tac `ops` >>
  write_roots_bind_tac ``:operand list`` `\v. ^value_only_write_at P first last func ce reserved buf.buf_operand` >>
  conj_tac
  >- (`~ret_buf_label label` by
        (simp_tac (srw_ss()) [Abbr `label`, Abbr `name`] >> strip_tac >>
         qpat_assum `ret_buf_label (internal_fn_label _ _ _ _) ==> _`
           (drule_then mp_tac) >> asm_simp_tac (srw_ss()) []) >>
      match_mp_tac (full_beta write_step_keep_destination) >>
      mp_tac (full_beta (Q.INST [
        `frame` |-> `K T`, `m` |-> `emit_multi_op INVOKE (Label label :: ops) returned`]
        (INST_TYPE [alpha |-> ``:operand list``] write_step_nonwriting_classified))) >>
      PURE_REWRITE_TAC [combinTheory.K_THM, AND_CLAUSES, IMP_CLAUSES] >>
      disch_then match_mp_tac >> conj_tac
      >- MATCH_ACCEPT_TAC (full_beta no_write_invoke_multi) >>
      rpt gen_tac >>
      mp_tac (full_beta (Q.INST [
        `P` |-> `^classified_invoke_root (SND (roots:string set # string set))`,
        `prefix_len` |-> `LENGTH (state_insts st)`, `opc` |-> `INVOKE`,
        `ops` |-> `Label label :: ops`, `n` |-> `returned`]
        ctorCallFreeRulesTheory.every_state_insts_emit_multi_op_suffix)) >>
      impl_tac >- asm_simp_tac (srw_ss()) [mk_inst_def, decode_invoke_def] >>
      disch_then (qspec_then `st` mp_tac) >>
      simp[ctorCallFreeRulesTheory.state_inst_suffix_def, added_insts_def,
           rich_listTheory.DROP_LENGTH_NIL, EVERY_CONJ]) >>
  qx_gen_tac `results` >>
  write_roots_ignore_tac `^value_only_write_at P first last func ce reserved buf.buf_operand` >>
  conj_tac >- (match_mp_tac (full_beta write_step_store_multi_results_roots) >> asm_rewrite_tac[]) >>
  ho_match_mp_tac (full_beta (Q.INST [
    `pre'` |-> `^value_only_write_invariant P first last func ce reserved`,
    `post'` |-> `\v. ^value_only_write_invariant P first last func ce reserved`]
    (INST_TYPE [alpha |-> ``:vyper_value``] write_step_consequence_roots))) >>
  conj_tac >- (rpt gen_tac >> DISCH_THEN (ACCEPT_TAC o CONJUNCT1)) >>
  conj_tac >| [write_roots_return_tac, rpt gen_tac >> DISCH_THEN ACCEPT_TAC]
QED

val materialized_pre = ``\P first last func imm ce reserved params roots st.
  ^write_base_invariant P first last func (^materialized_env imm ce) reserved roots st /\
  ^usable_params P func roots params``;

val drop_current_param_tac = rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 kall_tac ASSUME_TAC)) >>
  conj_tac >> first_assum ACCEPT_TAC;

Triviality write_step_materialized_rebind:
  ^(inst [alpha |-> ``:compile_env``] write_step) last
    (^materialized_pre P first last func imm
      (ce with ce_vars := ce.ce_vars |+ (name,PtrVar dst sz)) reserved params) m post ==>
  ^(inst [alpha |-> ``:compile_env``] write_step) last
    (\issued st. ^write_at P first last func (^materialized_env imm ce) reserved dst issued st /\
                  ^usable_params P func issued params) m post
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  PURE_REWRITE_TAC [full_beta materialized_env_ptr_update] >> strip_tac >>
  ho_match_mp_tac (full_beta (Q.INST [
    `pre'` |-> `^materialized_pre P first last func imm
      (ce with ce_vars := ce.ce_vars |+ (name,PtrVar dst sz)) reserved params`,
    `post'` |-> `post:(compile_env -> string set # string set -> compile_state -> bool)`]
    (INST_TYPE [alpha |-> ``:compile_env``] write_step_consequence))) >>
  PURE_REWRITE_TAC [full_beta materialized_env_ptr_update] >>
  conj_tac
  >- (map_every qx_gen_tac [`roots`, `st`] >>
      disch_then (CONJUNCTS_THEN2 (CONJUNCTS_THEN ASSUME_TAC) ASSUME_TAC) >>
      conj_tac >| [ALL_TAC, first_assum ACCEPT_TAC] >>
      qpat_assum `_ /\ SND roots SUBSET FST roots /\ _`
        (CONJUNCTS_THEN2 ASSUME_TAC (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) >>
      qpat_assum `_ /\ (!w. dst = Var w ==> _)` (CONJUNCTS_THEN ASSUME_TAC) >>
      conj_tac
      >- (match_mp_tac (full_beta (Q.INST [`ce` |-> `^materialized_env imm ce`,
           `opnd` |-> `dst`] write_root_invariant_rebind_usable)) >>
          conj_tac >> first_assum ACCEPT_TAC) >>
      simp_tac bool_ss [compile_env_accfupds] >>
      ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
      conj_tac
      >- (map_every qx_gen_tac [`key`, `v`, `n`] >>
          Cases_on `key = name` >> simp[FLOOKUP_UPDATE] >>
          first_assum (ACCEPT_TAC o SIMP_RULE (srw_ss()) [] o
            Q.SPECL [`key`, `v`, `n`])) >>
      conj_tac >- simp[] >> conj_tac >> first_assum ACCEPT_TAC) >>
  conj_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> simp[]
QED

fun paired_frame_mono_tac mono env get_pre get_post =
  map_every qx_gen_tac [`frame_in`, `frame_entry`, `frame_out`, `frame_exit`] >>
  disch_then (CONJUNCTS_THEN2 (ASSUME_TAC o CONJUNCT1 o get_pre)
    (CONJUNCTS_THEN2 (ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o get_post)
      (CONJUNCTS_THEN ASSUME_TAC))) >>
  match_mp_tac (full_beta (Q.INST [
    `a` |-> `frame_in`, `st` |-> `frame_entry`, `ce` |-> env, `first` |-> `first`,
    `last` |-> `last`, `reserved` |-> `reserved`] mono)) >>
  ntac 3 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC;

val params_frame_mono_tac =
  paired_frame_mono_tac usable_params_mono `^materialized_env imm ce`;

Triviality write_step_materialize_internal_params:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  !params ce. ^(inst [alpha |-> ``:compile_env``] write_step) last
    (^materialized_pre P first last func imm ce reserved params)
    (materialize_internal_params ce params)
    (\out. ^write_base_invariant P first last func (^materialized_env imm out) reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >> Induct
  >- (PURE_ONCE_REWRITE_TAC [moduleLoweringTheory.materialize_internal_params_def] >>
      rpt gen_tac >> conj_tac >- simp[comp_return_def, ci_mono_refl] >>
      map_every qx_gen_tac [`issued`, `st`, `result`, `next`] >>
      disch_then (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) >>
      qpat_x_assum `comp_return _ st = (result,next)`
        (EVERY o map (SUBST_ALL_TAC o GSYM) o CONJUNCTS o
         PURE_REWRITE_RULE [comp_return_def, pairTheory.PAIR_EQ]) >>
      qexists_tac `issued` >> conj_tac >- simp[INTER_SUBSET] >>
      first_assum (ACCEPT_TAC o SIMP_RULE bool_ss [EVERY_DEF, pairTheory.FST])) >>
  qx_gen_tac `param` >> PairCases_on `param` >> qx_gen_tac `ce` >>
  rename1 `materialize_internal_params ce ((name,stack,value)::params)` >>
  PURE_ONCE_REWRITE_TAC [moduleLoweringTheory.materialize_internal_params_def] >>
  PURE_REWRITE_TAC [listTheory.EVERY_DEF, pairTheory.UNCURRY, pairTheory.UNCURRY_DEF,
    pairTheory.FST, pairTheory.SND, LET_THM, ce_vars_bind_ptr] >>
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  Cases_on `stack` >> PURE_REWRITE_TAC [boolTheory.COND_CLAUSES]
  >- (Cases_on `FLOOKUP ce.ce_vars name` >>
      qpat_assum `FLOOKUP ce.ce_vars name = _` (fn th =>
        PURE_REWRITE_TAC [th, optionTheory.option_case_def])
      >- (ho_match_mp_tac (full_beta (Q.INST [
            `pre'` |-> `^materialized_pre P first last func imm ce reserved params`,
            `post'` |-> `\out. ^write_base_invariant P first last func (^materialized_env imm out) reserved`]
            (INST_TYPE [alpha |-> ``:compile_env``] write_step_consequence))) >>
          conj_tac >- drop_current_param_tac >> conj_tac
          >- first_assum (MATCH_ACCEPT_TAC o SPEC_ALL) >> simp[]) >>
      rename1 `FLOOKUP ce.ce_vars name = SOME loc` >> Cases_on `loc` >>
      CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
      PURE_REWRITE_TAC [TypeBase.case_def_of ``:var_location``, ce_vars_bind_ptr] >> BETA_TAC
      >- (write_bind_tac ``:operand`` `\dst issued st.
            ^write_at P first last func (^materialized_env imm ce) reserved dst issued st /\
            ^usable_params P func issued params` >> conj_tac
          >- (ho_match_mp_tac (full_beta (Q.INST [
                 `pre'` |-> `\issued st. ^materialized_pre P first last func imm ce reserved params issued st`,
                 `post'` |-> `\dst issued st.
                    ^write_base_invariant P first last func (^materialized_env imm ce) reserved issued st /\
                    (^separated_write_operand P func issued dst /\ ^usable_params P func issued params)`]
                 (INST_TYPE [alpha |-> ``:operand``] write_step_consequence))) >>
              conj_tac >- drop_current_param_tac >> conj_tac
              >- (ho_match_mp_tac (full_beta (Q.INST [
                    `invariant` |-> `^write_base_invariant P first last func (^materialized_env imm ce) reserved`,
                    `provides` |-> `\dst issued. ^separated_write_operand P func issued dst`,
                    `frame` |-> `\issued. ^usable_params P func issued params`]
                    (INST_TYPE [alpha |-> ``:operand``] write_step_keep_precondition))) >>
                  conj_tac
                  >- (ho_match_mp_tac (full_beta (Q.INST [
                        `pre'` |-> `^write_base_invariant P first last func (^materialized_env imm ce) reserved`,
                        `post'` |-> `\dst. ^write_at P first last func (^materialized_env imm ce) reserved dst`]
                        (INST_TYPE [alpha |-> ``:operand``] write_step_consequence))) >>
                      conj_tac >- (rpt gen_tac >> disch_then (ACCEPT_TAC o CONJUNCT1)) >>
                      conj_tac >| [ALL_TAC, rpt gen_tac >> disch_then ACCEPT_TAC] >>
                      match_mp_tac (full_beta write_step_literal_alloca) >> asm_rewrite_tac[]) >>
                  conj_tac >- (rpt gen_tac >> disch_then (ACCEPT_TAC o CONJUNCT2)) >>
                  params_frame_mono_tac CONJUNCT1 I) >>
              rpt gen_tac >> disch_then (fn th =>
                ACCEPT_TAC (CONJ (CONJ (CONJUNCT1 th) (CONJUNCT1 (CONJUNCT2 th)))
                  (CONJUNCT2 (CONJUNCT2 th))))) >>
          qx_gen_tac `dst` >>
          write_ignore_tac `\issued st.
            ^write_at P first last func (^materialized_env imm ce) reserved dst issued st /\
            ^usable_params P func issued params` >> conj_tac
          >- (PURE_REWRITE_TAC [CONJ_ASSOC] >>
              match_mp_tac (PURE_REWRITE_RULE [CONJ_ASSOC] (full_beta (Q.INST [
                `frame` |-> `\issued. ^separated_write_operand P func issued dst /\
                                     ^usable_params P func issued params`]
                write_step_emit_void))) >>
              simp[mk_inst_def, mem_write_ops_def]) >>
          rename1 `FLOOKUP ce.ce_vars name = SOME (MemLoc _ nbytes)` >>
          ho_match_mp_tac (full_beta (Q.INST [`sz` |-> `nbytes`,
            `post` |-> `\out. ^write_base_invariant P first last func (^materialized_env imm out) reserved`]
            write_step_materialized_rebind)) >>
          first_assum (MATCH_ACCEPT_TAC o SPEC_ALL)) >>
      (ho_match_mp_tac (full_beta (Q.INST [
         `pre'` |-> `^materialized_pre P first last func imm ce reserved params`,
         `post'` |-> `\out. ^write_base_invariant P first last func (^materialized_env imm out) reserved`]
         (INST_TYPE [alpha |-> ``:compile_env``] write_step_consequence))) >>
       conj_tac >- drop_current_param_tac >> conj_tac
       >- first_assum (MATCH_ACCEPT_TAC o SPEC_ALL) >> simp[])) >>
  PURE_REWRITE_TAC [pairTheory.UNCURRY, pairTheory.SND] >>
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  PURE_REWRITE_TAC [CONJ_ASSOC] >>
  qmatch_goalsub_abbrev_tac
    `materialize_internal_params (ce with ce_vars := ce.ce_vars |+ (name,PtrVar value nbytes)) params` >>
  ho_match_mp_tac (PURE_REWRITE_RULE [CONJ_ASSOC] (full_beta (Q.INST [
    `sz` |-> `nbytes`,
    `post` |-> `\out. ^write_base_invariant P first last func (^materialized_env imm out) reserved`]
    write_step_materialized_rebind))) >>
  first_assum (MATCH_ACCEPT_TAC o PURE_REWRITE_RULE [CONJ_ASSOC] o SPEC_ALL)
QED

Triviality write_step_interleaved_prologue_args:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  !params ce idx. ^(inst [alpha |-> ``:compile_env # num``] write_step) last
    (^write_base_invariant P first last func (^materialized_env imm ce) reserved)
    (compile_internal_prologue_args ce params idx)
    (\out. ^write_base_invariant P first last func (^materialized_env imm (FST out)) reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >> Induct
  >- (PURE_ONCE_REWRITE_TAC [moduleLoweringTheory.compile_internal_prologue_args_def] >>
      rpt gen_tac >> conj_tac >- simp[comp_return_def, ci_mono_refl] >>
      map_every qx_gen_tac [`issued`, `st`, `result`, `next`] >>
      disch_then (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) >>
      qpat_x_assum `comp_return _ st = (result,next)`
        (EVERY o map (SUBST_ALL_TAC o GSYM) o CONJUNCTS o
         PURE_REWRITE_RULE [comp_return_def, pairTheory.PAIR_EQ]) >>
      qexists_tac `issued` >> conj_tac >- simp[INTER_SUBSET] >>
      simp_tac bool_ss [pairTheory.FST] >> first_assum ACCEPT_TAC) >>
  qx_gen_tac `param` >> PairCases_on `param` >> rpt gen_tac >>
  PURE_ONCE_REWRITE_TAC [moduleLoweringTheory.compile_internal_prologue_args_def] >>
  write_bind_tac ``:operand``
    `\opnd. ^write_at P first last func (^materialized_env imm ce) reserved opnd` >>
  conj_tac
  >- (match_mp_tac (full_beta write_step_param_usable) >> conj_tac >> first_assum ACCEPT_TAC) >>
  qx_gen_tac `opnd` >> BETA_TAC >>
  write_bind_tac ``:compile_env``
    `\out. ^write_base_invariant P first last func (^materialized_env imm out) reserved` >>
  conj_tac
  >- (ho_match_mp_tac (full_beta (Q.INST [
        `pre'` |-> `^materialized_pre P first last func imm ce reserved [(param0,param1,opnd)]`,
        `post'` |-> `\out. ^write_base_invariant P first last func (^materialized_env imm out) reserved`]
        (INST_TYPE [alpha |-> ``:compile_env``] write_step_consequence))) >>
      conj_tac
      >- (PURE_REWRITE_TAC [EVERY_DEF, AND_CLAUSES] >>
          CONV_TAC (TOP_DEPTH_CONV (BETA_CONV ORELSEC REWR_CONV pairTheory.UNCURRY)) >>
          PURE_REWRITE_TAC [pairTheory.SND] >>
          rpt gen_tac >> disch_then ACCEPT_TAC) >>
      conj_tac
      >- (mp_tac (full_beta (Q.INST [`imm` |-> `imm:operand option`]
            write_step_materialize_internal_params)) >>
          impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
          disch_then (MATCH_ACCEPT_TAC o SPEC_ALL)) >>
      SIMP_TAC bool_ss []) >>
  gen_tac >> BETA_TAC >> first_assum (MATCH_ACCEPT_TAC o SPEC_ALL)
QED

Triviality no_write_get:
  ^(inst [alpha |-> ``:compile_state``] instruction_suffix_step) (^no_write_or_invoke) comp_get
Proof
  simp[comp_get_def, ci_mono_refl, added_insts_def]
QED

Triviality no_write_jump_if_open:
  ^(inst [alpha |-> ``:unit``] instruction_suffix_step) (^no_write_or_invoke)
    (emit_jmp_if_not_terminated label)
Proof
  BETA_TAC >>
  PURE_REWRITE_TAC [emitHelperTheory.emit_jmp_if_not_terminated_def] >>
  match_mp_tac (full_beta (Q.INST [`ok` |-> `^no_write_or_invoke`]
    instruction_suffix_bind)) >> conj_tac
  >- simp[full_beta no_write_get] >>
  gen_tac >> BETA_TAC >> IF_CASES_TAC
  >- simp[comp_return_def, ci_mono_refl, added_insts_def] >>
  simp[full_beta no_write_or_invoke_loop_primitives, mk_inst_def, mem_write_ops_def]
QED

val control_write_post = ``\(env:compile_env) (v:'a). ^write_base_invariant P first last func env reserved``;

fun write_control_tac env rules (goal as (_, target)) =
  let
    val action = write_action target
    val (head, args) = strip_comb action
  in
    if same_const head ``comp_bind`` then
      let
        val ty = fst (pairSyntax.dest_prod (snd (dom_rng (type_of (hd args)))))
        val post = rhs (concl (TOP_DEPTH_CONV BETA_CONV
          (mk_comb (inst [alpha |-> ty] control_write_post, env))))
      in
        (write_bind_tac ty `^post` >> conj_tac) goal
      end
    else
      FIRST (rules @ [
        FIRST_ASSUM MATCH_ACCEPT_TAC,
        write_base_return_tac,
        write_action_cases_tac,
        close_write_tac (match_mp_tac (full_beta write_base_nonwriting) >>
          simp (map full_beta [no_write_or_invoke_loop_primitives, no_write_or_invoke_emit_void,
              no_write_get, no_write_jump_if_open] @
            map no_write_or_invoke_emit_rule [`ADD`, `EQ`, `LT`, `GT`, `ISZERO`, `MUL`, `MLOAD`] @
            [mk_inst_def, mem_write_ops_def, added_insts_return_every]))])
        goal
  end handle HOL_ERR _ => NO_TAC goal;

Triviality write_step_if_stmt:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  ^(inst [alpha |-> ``:vyper_value``] write_step) last
    (^write_base_invariant P first last func ce reserved)
    (compile_expr ce (BaseT BoolT) cond_e)
    (\v. ^write_base_invariant P first last func ce reserved) /\
  ^(inst [alpha |-> ``:unit``] write_step) last
    (^write_base_invariant P first last func ce reserved)
    (compile_stmts ce lc ty yes) (\v. ^write_base_invariant P first last func ce reserved) /\
  ^(inst [alpha |-> ``:unit``] write_step) last
    (^write_base_invariant P first last func ce reserved)
    (compile_stmts ce lc ty no) (\v. ^write_base_invariant P first last func ce reserved) ==>
  ^(inst [alpha |-> ``:unit``] write_step) last
    (^write_base_invariant P first last func ce reserved)
    (compile_stmt ce lc ty (If cond_e yes no)) (\v. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 4 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  PURE_REWRITE_TAC [stmtLoweringTheory.compile_stmt_def, comp_ignore_bind_def,
    fragFuelTheory.comp_bind_return] >> BETA_TAC >>
  write_bind_tac ``:operand`` `\v. ^write_base_invariant P first last func ce reserved` >>
  conj_tac
  >- (match_mp_tac (full_beta write_step_lower_value) >>
      conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >- first_assum ACCEPT_TAC >>
      first_assum (ACCEPT_TAC o full_beta)) >>
  rpt (FIRST [write_control_tac ``ce:compile_env`` [], gen_tac])
QED

Triviality write_root_invariant_env_fields:
  ce'.ce_vars = ce.ce_vars /\ ce'.ce_return_buf = ce.ce_return_buf /\
  ce'.ce_imm_alloca = ce.ce_imm_alloca ==>
  (^write_base_invariant P first last func ce' roots reserved st <=>
   ^write_base_invariant P first last func ce roots reserved st)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >> ASM_REWRITE_TAC []
QED

Triviality write_root_invariant_restore_env:
  ^write_root_invariant P first last func ce issued reserved st /\
  ^write_root_invariant P first last func inner seen reserved next /\
  issued SUBSET seen ==>
  ^write_root_invariant P first last func ce seen reserved next
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN ASSUME_TAC)) >>
  qpat_x_assum `ci_mono first next /\ _`
    (funpow 3 (CONJUNCTS_THEN2 ASSUME_TAC)
      (qx_choose_then `new_fixed` STRIP_ASSUME_TAC)) >>
  ntac 3 (conj_tac >- first_assum ACCEPT_TAC) >>
  qexists_tac `new_fixed` >>
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  qpat_x_assum `ci_mono first st /\ _`
    (funpow 3 (CONJUNCTS_THEN2 ASSUME_TAC)
      (qx_choose_then `old_fixed` STRIP_ASSUME_TAC)) >>
  `!v. v IN issued ==> v IN seen /\ (v IN old_fixed <=> v IN new_fixed)` by
    (gen_tac >> disch_tac >>
     `v IN seen` by metis_tac[SUBSET_DEF] >>
     qpat_assum `!w. w IN issued ==> _` (qspec_then `v` mp_tac) >>
     qpat_assum `!w. w IN seen ==> _` (qspec_then `v` mp_tac) >>
     simp[] >> metis_tac[]) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (map_every qx_gen_tac [`name`, `opnd`, `sz`] >> disch_tac >>
      qpat_assum `!nm p n. FLOOKUP ce.ce_vars nm = SOME (PtrVar p n) ==> _`
        (qspecl_then [`name`, `opnd`, `sz`] mp_tac) >>
      Cases_on `opnd` >> simp[] >> metis_tac[])
  >- (gen_tac >> disch_tac >>
      qpat_assum `!lc. ce.ce_return_buf = SOME lc ==> _`
        (qspec_then `loc` mp_tac) >>
      simp[] >> metis_tac[]) >>
  gen_tac >> disch_tac >>
  qpat_assum `!opnd. ce.ce_imm_alloca = SOME opnd ==> _`
    (qspec_then `opnd` mp_tac) >>
  simp[] >> metis_tac[SUBSET_DEF]
QED

Triviality value_only_write_restore_env:
  ^write_base_invariant P first last func ce reserved roots st /\
  ^write_base_invariant P first last func inner reserved seen next /\
  ^REL roots seen ==>
  ^write_base_invariant P first last func ce reserved seen next
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN ASSUME_TAC)) >>
  qpat_assum `_ /\ SND roots SUBSET FST roots /\ _`
    (CONJUNCTS_THEN2 ASSUME_TAC (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) >>
  qpat_assum `_ /\ SND seen SUBSET FST seen /\ _`
    (CONJUNCTS_THEN2 ASSUME_TAC (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) >>
  conj_tac
  >- (match_mp_tac (full_beta (Q.INST [`ce` |-> `ce`, `inner` |-> `inner`,
        `issued` |-> `FST (roots:string set # string set)`, `st` |-> `st`]
        write_root_invariant_restore_env)) >>
      ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
      qpat_assum `FST roots SUBSET FST seen /\ _` (ACCEPT_TAC o CONJUNCT1)) >>
  `!v. (v IN fn_pv P func ==> v IN FST roots) /\ ^SEP func (SND roots) v ==>
      ^SEP func (SND seen) v` by
    (BETA_TAC >> qx_gen_tac `v` >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
     match_mp_tac (full_beta (Q.INST [`roots` |-> `roots`, `next` |-> `seen`, `st` |-> `st`,
       `ce` |-> `ce`, `first` |-> `first`, `last` |-> `last`, `reserved` |-> `reserved`]
       write_origin_separated_keep)) >>
     ntac 4 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
  ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac
  >- (map_every qx_gen_tac [`key`, `v`, `sz`] >> disch_tac >>
      qpat_assum `!v. (v IN fn_pv P func ==> v IN FST roots) /\ _ ==> _`
        (match_mp_tac o Q.SPEC `v` o full_beta) >>
      conj_tac
      >- (mp_tac (full_beta (Q.INST [`name` |-> `key`, `opnd` |-> `Var v`,
             `sz` |-> `sz`, `ce` |-> `ce`, `issued` |-> `FST (roots:string set # string set)`,
             `st` |-> `st`] write_root_invariant_lookup_memory)) >>
          impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
          disch_then (qspec_then `v` (ACCEPT_TAC o CONJUNCT1 o SIMP_RULE (srw_ss()) []))) >>
      qpat_assum `!key v sz. FLOOKUP ce.ce_vars key = SOME (PtrVar (Var v) sz) ==> _`
        (qspecl_then [`key`, `v`, `sz`] match_mp_tac) >>
      first_assum ACCEPT_TAC) >>
  conj_tac
  >- (map_every qx_gen_tac [`v`, `sz`] >> disch_tac >>
      qpat_assum `!v. (v IN fn_pv P func ==> v IN FST roots) /\ _ ==> _`
        (match_mp_tac o Q.SPEC `v` o full_beta) >>
      conj_tac
      >- (qpat_assum `ci_mono first st /\ _` STRIP_ASSUME_TAC >>
          qpat_assum `!loc. ce.ce_return_buf = SOME loc ==> _`
            (qspec_then `PtrVar (Var v) sz` (drule_then mp_tac)) >>
          POP_ASSUM_LIST (K ALL_TAC) >>
          simp[no_origin_iff_absent] >> metis_tac[]) >>
      qpat_assum `!v sz. ce.ce_return_buf = SOME (PtrVar (Var v) sz) ==> _`
        (qspecl_then [`v`, `sz`] match_mp_tac) >>
      first_assum ACCEPT_TAC) >>
  conj_tac >> first_assum ACCEPT_TAC
QED

Triviality write_step_restore_env:
  ^(inst [alpha |-> beta] write_step) last
    (^write_base_invariant P first last func ce reserved) m
    (\v. ^write_base_invariant P first last func inner reserved) ==>
  ^(inst [alpha |-> beta] write_step) last
    (^write_base_invariant P first last func ce reserved) m
    (\v. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> disch_then (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) >>
  qpat_assum `!xs st v next. _ ==> ?ys. (FST xs SUBSET FST ys /\ _) /\ _`
    (qspecl_then [`issued`,`st`,`v`,`next`] mp_tac) >>
  impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >> conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `seen` (CONJUNCTS_THEN ASSUME_TAC)) >>
  qexists_tac `seen` >> conj_tac >- first_assum ACCEPT_TAC >>
  match_mp_tac (full_beta (Q.INST [`ce` |-> `ce`, `inner` |-> `inner`,
    `roots` |-> `issued`, `seen` |-> `seen`, `st` |-> `st`]
    value_only_write_restore_env)) >>
  ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC
QED

val declared_types = ``\ce name ty.
  ce with
     <| ce_var_type updated_by (name =+ SOME ty);
        ce_dynarray_capacity updated_by
          (case ty of ArrayT _ (Dynamic n) => (name =+ n) | _ => I) |>``;

val declared_binding = ``\ce name ty v.
  (^declared_types ce name ty) with ce_vars :=
    ce.ce_vars |+ (name, PtrVar (Var v) (type_memory_bytes ce ty))``;

Triviality write_root_invariant_declared_types:
  ^write_base_invariant P first last func (^declared_types ce name ty) reserved roots st <=>
  ^write_base_invariant P first last func ce reserved roots st
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  match_mp_tac (full_beta write_root_invariant_env_fields) >>
  Cases_on `ty` >> simp[]
QED

val writer_H4 = ``\E.
  !ce name ty st. E ce ==> E (FST (declare_local ce name ty st))``;

Triviality write_step_declare_bind:
  ^writer_H4 E /\ E ce /\ ce.ce_alloca_locals /\
  (!inner. E inner /\ (?v. inner = ^declared_binding ce name ty v) ==>
    ^write_step last (^write_base_invariant P first last func ce reserved) (k inner) final) ==>
  ^write_step last (^write_base_invariant P first last func ce reserved)
    (comp_bind (declare_local ce name ty) k) final
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 3 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  `declare_local ce name ty =
   comp_bind fresh_var (\v. comp_return (^declared_binding ce name ty v))` by
    (BETA_TAC >> PURE_REWRITE_TAC [stmtLoweringTheory.declare_local_def, LET_THM] >> BETA_TAC >>
     ASM_REWRITE_TAC [COND_CLAUSES] >>
     AP_TERM_TAC >> ABS_TAC >> AP_TERM_TAC >>
     simp[compileEnvTheory.compile_env_component_equality]) >>
  `!st. E (FST (declare_local ce name ty st)) /\
        (?v. FST (declare_local ce name ty st) = ^declared_binding ce name ty v)` by
    (BETA_TAC >> gen_tac >> conj_tac
     >- (qpat_assum `!env key aty st. E env ==> _`
           (qspecl_then [`ce`,`name`,`ty`,`st`] match_mp_tac) >> first_assum ACCEPT_TAC) >>
     qpat_assum `declare_local ce name ty = _` (fn eq => PURE_REWRITE_TAC [eq, comp_bind_def]) >>
     Cases_on `fresh_var st` >> simp[comp_return_def] >>
     qexists_tac `q` >> simp[]) >>
  `^(inst [alpha |-> ``:compile_env``] instruction_suffix_step) (^no_write_or_invoke)
     (declare_local ce name ty)` by
    (BETA_TAC >> asm_rewrite_tac[] >>
     match_mp_tac (full_beta instruction_suffix_bind) >>
     conj_tac >- MATCH_ACCEPT_TAC (full_beta (cj 3 no_write_or_invoke_loop_primitives)) >>
     gen_tac >> simp[comp_return_def, ci_mono_refl, added_insts_def]) >>
  mp_tac (full_beta (Q.INST [`frame` |-> `K T : (string set # string set) -> bool`,
    `m` |-> `declare_local ce name ty`]
    (INST_TYPE [alpha |-> ``:compile_env``] write_step_nonwriting))) >>
  PURE_REWRITE_TAC [combinTheory.K_THM, AND_CLAUSES] >>
  impl_tac >- first_assum (ACCEPT_TAC o full_beta) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) >>
  conj_tac
  >- (gen_tac >> Cases_on `declare_local ce name ty st` >>
      rename1 `declare_local ce name ty st = (inner,mid)` >>
      qpat_assum `declare_local ce name ty st = _` (fn eq =>
        PURE_REWRITE_TAC [comp_bind_def, LET_THM, pairTheory.UNCURRY, eq, pairTheory.FST, pairTheory.SND] >> BETA_TAC >>
        qpat_assum `!st. E (FST (declare_local ce name ty st)) /\ _`
          (qspec_then `st` (CONJUNCTS_THEN ASSUME_TAC o BETA_RULE o PURE_REWRITE_RULE [eq, pairTheory.FST])) >>
        qpat_assum `!st. ci_mono st (SND (declare_local ce name ty st))`
          (qspec_then `st` (assume_tac o PURE_REWRITE_RULE [eq, pairTheory.SND]))) >>
      irule ci_mono_trans >> qexists_tac `mid` >> conj_tac >- first_assum ACCEPT_TAC >>
      qpat_assum `!inner. E inner /\ _ ==> _` (qspec_then `inner` mp_tac) >>
      impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then (qspec_then `mid` ACCEPT_TAC o CONJUNCT1)) >>
  map_every qx_gen_tac [`roots`,`st`,`v`,`next`] >> Cases_on `declare_local ce name ty st` >>
  rename1 `declare_local ce name ty st = (inner,mid)` >>
  qpat_assum `declare_local ce name ty st = _` (fn eq =>
    PURE_REWRITE_TAC [comp_bind_def, LET_THM, pairTheory.UNCURRY, eq, pairTheory.FST, pairTheory.SND] >> BETA_TAC >>
    qpat_assum `!st. E (FST (declare_local ce name ty st)) /\ _`
      (qspec_then `st` (CONJUNCTS_THEN ASSUME_TAC o BETA_RULE o PURE_REWRITE_RULE [eq, pairTheory.FST]))) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) >>
  qpat_assum `!inner. E inner /\ _ ==> _` (qspec_then `inner` mp_tac) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  `ci_mono mid next` by
    (qpat_assum `k inner mid = _` (fn eq => first_assum
      (qspec_then `mid` (ACCEPT_TAC o PURE_REWRITE_RULE [eq, pairTheory.SND])))) >>
  qpat_assum `!roots st inner mid. _ /\ declare_local ce name ty st = _ /\ _ ==> _`
    (qspecl_then [`roots`,`st`,`inner`,`mid`] mp_tac) >>
  impl_tac >- (ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
    irule ci_mono_trans >> qexists_tac `next` >> conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (Q.X_CHOOSE_THEN `seen` (CONJUNCTS_THEN ASSUME_TAC)) >>
  qpat_assum `!roots st v next. _ /\ k inner st = _ /\ _ ==> _`
    (qspecl_then [`seen`,`mid`,`v`,`next`] mp_tac) >>
  impl_tac >- (ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
  disch_then (Q.X_CHOOSE_THEN `out` (CONJUNCTS_THEN ASSUME_TAC)) >>
  qexists_tac `out` >> conj_tac >| [ALL_TAC, first_assum ACCEPT_TAC] >>
  mp_tac (full_beta (PURE_REWRITE_RULE [relationTheory.transitive_def] write_root_transition_transitive)) >>
  disch_then (qspecl_then [`roots`,`seen`,`out`] match_mp_tac) >>
  conj_tac >> first_assum ACCEPT_TAC
QED

Triviality write_step_alloca_for_binding:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:unit``] write_step) last
    (^write_base_invariant P first last func ce reserved)
    (emit_local_alloca (^declared_binding ce name ty v) name)
    (\u. ^write_base_invariant P first last func (^declared_binding ce name ty v) reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  let val env = rhs (concl (TOP_DEPTH_CONV BETA_CONV ``^declared_binding ce name ty v``))
  in qabbrev_tac `inner = ^env` end >>
  qabbrev_tac `typed = ^declared_types ce name ty` >>
  ho_match_mp_tac (full_beta (Q.INST [
    `pre'` |-> `^write_base_invariant P first last func typed reserved`,
    `post'` |-> `\u. ^write_base_invariant P first last func inner reserved`]
    (INST_TYPE [alpha |-> ``:unit``] write_step_consequence))) >>
  conj_tac
  >- (qunabbrev_tac `typed` >> CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
      PURE_REWRITE_TAC [full_beta write_root_invariant_declared_types] >>
      rpt gen_tac >> disch_then ACCEPT_TAC) >>
  conj_tac >| [ALL_TAC, rpt gen_tac >> disch_then ACCEPT_TAC] >>
  `inner = typed with ce_vars := typed.ce_vars |+
      (name, PtrVar (Var v) (type_memory_bytes ce ty))` by
    (simp[Abbr `inner`, Abbr `typed`] >> Cases_on `ty` >> simp[]) >>
  pop_assum SUBST1_TAC >>
  match_mp_tac (full_beta write_step_declared_local_alloca) >>
  conj_tac >> first_assum ACCEPT_TAC
QED

Triviality write_step_allocated_scope:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  ce.ce_alloca_locals /\ ^writer_H4 E /\ E ce /\
  (!inner. E inner /\ inner.ce_alloca_locals ==>
    ^write_step last (^write_base_invariant P first last func inner reserved)
      (k inner) (\v. ^write_base_invariant P first last func inner reserved)) ==>
  ^write_step last (^write_base_invariant P first last func ce reserved)
    (do inner <- declare_local ce name ty;
        emit_local_alloca inner name;
        k inner
     od)
    (\v. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 5 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  PURE_REWRITE_TAC [comp_ignore_bind_def] >>
  ho_match_mp_tac (full_beta write_step_declare_bind) >>
  ntac 3 (conj_tac >- first_assum ACCEPT_TAC) >>
  qx_gen_tac `inner` >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC (Q.X_CHOOSE_THEN `v` ASSUME_TAC)) >>
  `inner.ce_alloca_locals` by (asm_simp_tac (srw_ss()) [] >> Cases_on `ty` >> simp[]) >>
  ho_match_mp_tac (full_beta (Q.INST [`inner` |-> `inner`] write_step_restore_env)) >>
  write_bind_tac ``:unit`` `\u. ^write_base_invariant P first last func inner reserved` >>
  conj_tac
  >- (asm_rewrite_tac[] >>
      match_mp_tac (full_beta write_step_alloca_for_binding) >>
      conj_tac >> first_assum ACCEPT_TAC) >>
  gen_tac >>
  qpat_assum `!inner. E inner /\ inner.ce_alloca_locals ==> _`
     (qspec_then `inner` match_mp_tac) >>
  conj_tac >> first_assum ACCEPT_TAC
QED

Triviality no_write_range_bounds:
  ^(inst [alpha |-> ``:unit``] instruction_suffix_step) (^no_write_or_invoke)
    (compile_range_bound_checks start_op end_op rounds bound signed)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  PURE_REWRITE_TAC [stmtLoweringTheory.compile_range_bound_checks_def, comp_ignore_bind_def] >>
  rpt no_write_arithmetic_step_tac
QED

fun write_lookup_separated_tac key size =
  qpat_assum `_ /\ SND roots SUBSET FST roots /\ _`
    (fn th => ASSUME_TAC (CONJUNCT1 th) >> ASSUME_TAC (CONJUNCT1 (funpow 3 CONJUNCT2 th))) >>
  conj_tac
  >- (match_mp_tac (full_beta (Q.INST [`name` |-> key, `sz` |-> size]
        write_root_invariant_lookup_memory)) >> conj_tac >> first_assum ACCEPT_TAC) >>
  qx_gen_tac `v` >> disch_then SUBST_ALL_TAC >>
  qpat_assum `!key v n. FLOOKUP ce.ce_vars key = SOME (PtrVar (Var v) n) ==> _`
    (qspecl_then [key, `v`, size] (drule_then ACCEPT_TAC));

Triviality write_step_store_loop_binding:
  ^(inst [alpha |-> ``:unit``] write_step) last
    (^write_base_invariant P first last func ce reserved)
    (case FLOOKUP ce.ce_vars name of
       SOME (MemLoc off _) => emit_void MSTORE [Lit (n2w off); value]
     | SOME (PtrVar dst _) => emit_void MSTORE [dst; value]
     | _ => emit_void INVALID [])
    (\u. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  Cases_on `FLOOKUP ce.ce_vars name` >>
  PURE_ASM_REWRITE_TAC [optionTheory.option_case_def] >> BETA_TAC
  >- (match_mp_tac (full_beta write_base_nonwriting) >> prove_nonwrite_tac) >>
  Cases_on `x` >> PURE_REWRITE_TAC [TypeBase.case_def_of ``:var_location``] >> BETA_TAC >>
  TRY (match_mp_tac (full_beta write_base_nonwriting) >> prove_nonwrite_tac)
  >-
    (rename1 `FLOOKUP ce.ce_vars name = SOME (MemLoc off sz)` >>
     ho_match_mp_tac (full_beta (Q.INST [
      `pre'` |-> `^write_at P first last func ce reserved (Lit (n2w off))`,
      `post'` |-> `\u. ^write_at P first last func ce reserved (Lit (n2w off))`]
      (INST_TYPE [alpha |-> ``:unit``] write_step_consequence))) >>
     conj_tac >- (rpt gen_tac >> disch_tac >> conj_tac >- first_assum ACCEPT_TAC >> simp[]) >>
     conj_tac >| [ALL_TAC, rpt gen_tac >> disch_then (ACCEPT_TAC o CONJUNCT1)] >>
     match_mp_tac (full_beta write_step_store_or_copy) >> simp[]) >>
  rename1 `FLOOKUP ce.ce_vars name = SOME (PtrVar dst sz)` >>
  ho_match_mp_tac (full_beta (Q.INST [
    `pre'` |-> `^write_at P first last func ce reserved dst`,
    `post'` |-> `\u. ^write_at P first last func ce reserved dst`]
    (INST_TYPE [alpha |-> ``:unit``] write_step_consequence))) >>
  conj_tac
  >- (map_every qx_gen_tac [`roots`, `st`] >> disch_tac >>
      conj_tac >- first_assum ACCEPT_TAC >>
      write_lookup_separated_tac `name` `sz`) >>
  conj_tac >| [ALL_TAC, rpt gen_tac >> disch_then (ACCEPT_TAC o CONJUNCT1)] >>
  match_mp_tac (full_beta write_step_store_or_copy) >> simp[]
QED

Triviality write_step_range_loop:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  ce.ce_alloca_locals /\ ^writer_H4 E /\ E ce /\
  (^(inst [alpha |-> ``:vyper_value``] write_step) last
    (^write_base_invariant P first last func ce reserved)
    (compile_expr ce fty start_e) (\v. ^write_base_invariant P first last func ce reserved)) /\
  (^(inst [alpha |-> ``:vyper_value``] write_step) last
    (^write_base_invariant P first last func ce reserved)
    (compile_expr ce fty end_e) (\v. ^write_base_invariant P first last func ce reserved)) /\
  (!inner exit_lbl incr_lbl. E inner /\ inner.ce_alloca_locals ==>
    ^(inst [alpha |-> ``:unit``] write_step) last
      (^write_base_invariant P first last func inner reserved)
      (compile_stmts inner (InLoop exit_lbl incr_lbl) ty stmts)
      (\v. ^write_base_invariant P first last func inner reserved)) ==>
  ^(inst [alpha |-> ``:unit``] write_step) last
    (^write_base_invariant P first last func ce reserved)
    (compile_stmt ce lc ty (For name fty (Range start_e end_e) bound stmts))
    (\v. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 7 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  PURE_ONCE_REWRITE_TAC [stmtLoweringTheory.compile_stmt_def] >>
  PURE_REWRITE_TAC [LET_THM, pairTheory.UNCURRY] >> BETA_TAC >>
  (write_bind_tac ``:operand`` `\v. ^write_base_invariant P first last func ce reserved` >> conj_tac
   >- (match_mp_tac (full_beta write_step_lower_value) >>
       conj_tac >- first_assum ACCEPT_TAC >> conj_tac >> first_assum ACCEPT_TAC) >>
   gen_tac) >>
  (write_bind_tac ``:operand`` `\v. ^write_base_invariant P first last func ce reserved` >> conj_tac
   >- (match_mp_tac (full_beta write_step_lower_value) >>
       conj_tac >- first_assum ACCEPT_TAC >> conj_tac >> first_assum ACCEPT_TAC) >>
   gen_tac) >>
  write_bind_tac ``:operand`` `\v. ^write_base_invariant P first last func ce reserved` >>
  conj_tac
  >- (match_mp_tac (full_beta write_base_nonwriting) >>
      Cases_on `start_e` >>
      simp[NoAsms, no_write_or_invoke_emit_rule `SUB`] >>
      Cases_on `end_e` >>
      simp[NoAsms, no_write_or_invoke_emit_rule `SUB`] >>
      rpt CASE_TAC >>
      simp[NoAsms, added_insts_return_every, no_write_or_invoke_emit_rule `SUB`]) >>
  gen_tac >>
  ho_match_mp_tac (full_beta write_step_allocated_scope) >>
  ntac 5 (conj_tac >- first_assum ACCEPT_TAC) >>
  qx_gen_tac `inner` >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  PURE_REWRITE_TAC [comp_ignore_bind_def, pairTheory.UNCURRY] >> BETA_TAC >>
  ntac 5 (write_control_tac ``inner:compile_env`` [] >-
    write_control_tac ``inner:compile_env`` [] >> gen_tac) >>
  ntac 4 (write_control_tac ``inner:compile_env`` [] >-
    write_control_tac ``inner:compile_env`` [] >> gen_tac) >>
  write_control_tac ``inner:compile_env`` []
  >- (match_mp_tac (full_beta write_base_nonwriting) >>
      Cases_on `start_e` >> simp[NoAsms, full_beta no_write_range_bounds] >>
      Cases_on `end_e` >> simp[NoAsms, full_beta no_write_range_bounds] >>
      rpt CASE_TAC >> simp[NoAsms, full_beta no_write_range_bounds, added_insts_return_every]) >>
  gen_tac >>
  rpt (FIRST [
    write_control_tac ``inner:compile_env``
      [MATCH_ACCEPT_TAC (full_beta write_step_store_loop_binding), FIRST_ASSUM guarded_write_step_tac],
    gen_tac, CHANGED_TAC BETA_TAC, CHANGED_TAC (PURE_REWRITE_TAC [pairTheory.UNCURRY])])
QED

Triviality write_step_iter_elem_copy:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:unit``] write_step) last
    (^write_at P first last func ce reserved dst)
    (compile_iter_elem_copy cenv src dst bytes loc slot target_ty elem_ty)
    (\u. ^write_at P first last func ce reserved dst)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [stmtLoweringTheory.compile_iter_elem_copy_def] >>
  IF_CASES_TAC
  >- (PURE_REWRITE_TAC [compile_slot_to_memory_def, compile_word_copy_loop_def,
        compile_word_copy_loop_op_def, comp_ignore_bind_def] >>
      ho_match_mp_tac (full_beta (Q.INST [
        `post` |-> `\v. ^write_at P first last func ce reserved dst`]
        (INST_TYPE [alpha |-> ``:string``, beta |-> ``:unit``] write_step_bind))) >>
      conj_tac
      >- (match_mp_tac (full_beta write_step_word_copy_to_memory) >> simp[]) >>
      gen_tac >> BETA_TAC >> write_at_return_tac) >>
  IF_CASES_TAC
  >- (IF_CASES_TAC
      >- (ho_match_mp_tac (full_beta (Q.INST [`frame` |->
            `\roots. ^separated_write_operand P func roots dst`] write_step_nonwriting_bind)) >>
          conj_tac >- MATCH_ACCEPT_TAC (full_beta no_write_or_invoke_ptr_load) >>
          gen_tac >> match_mp_tac (full_beta write_step_store_or_copy) >> simp[]) >>
      Cases_on `loc` >>
      PURE_ASM_REWRITE_TAC [TypeBase.case_def_of ``:data_location``] >>
      FIRST [
        MATCH_ACCEPT_TAC (full_beta write_step_copy_memory),
        close_write_tac (match_mp_tac (full_beta write_step_copy_to_buffer) >> simp[]),
        close_write_tac (match_mp_tac (full_beta write_step_immutable_copy_to_memory) >> simp[])]) >>
  IF_CASES_TAC
  >- (ho_match_mp_tac (full_beta (Q.INST [`frame` |->
        `\roots. ^separated_write_operand P func roots dst`] write_step_nonwriting_bind)) >>
      conj_tac >- MATCH_ACCEPT_TAC (no_write_or_invoke_emit_rule `MLOAD`) >>
      gen_tac >> match_mp_tac (full_beta write_step_store_or_copy) >> simp[]) >>
  match_mp_tac (full_beta write_step_store_memory) >> simp[]
QED

val usable_stage = ``\P func roots (stage:operand option).
  case stage of NONE => T | SOME p => ^separated_write_operand P func roots p``;

Triviality write_step_iter_store_at:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:unit``] write_step) last
    (\issued st. ^write_at P first last func ce reserved dst issued st /\
      ^usable_stage P func issued staged)
    (case staged of
       NONE => compile_iter_elem_copy cenv src dst bytes loc slot dst_ty elem_ty
     | SOME p =>
         do compile_iter_elem_copy cenv src p bytes loc slot elem_ty elem_ty;
            compile_store_memory cenv p dst dst_ty elem_ty
         od)
    (\u. ^write_at P first last func ce reserved dst)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  Cases_on `staged` >> PURE_REWRITE_TAC [optionTheory.option_case_def] >> BETA_TAC >> PURE_REWRITE_TAC [AND_CLAUSES]
  >- (match_mp_tac (full_beta write_step_iter_elem_copy) >>
      conj_tac >> first_assum ACCEPT_TAC) >>
  rename1 `compile_iter_elem_copy cenv src stage _ _ _ _ _` >>
  PURE_REWRITE_TAC [comp_ignore_bind_def] >>
  write_bind_tac ``:unit`` `\u. ^write_at P first last func ce reserved dst` >>
  conj_tac
  >- (ho_match_mp_tac (full_beta (Q.INST [
       `pre'` |-> `\issued st. ^write_at P first last func ce reserved stage issued st /\
              ^separated_write_operand P func issued dst`,
       `post'` |-> `\u issued st. ^write_at P first last func ce reserved stage issued st /\
              ^separated_write_operand P func issued dst`]
       (INST_TYPE [alpha |-> ``:unit``] write_step_consequence))) >>
      conj_tac
      >- (rpt gen_tac >> disch_then (fn th =>
            let val inv_and_dst = CONJUNCT1 th
            in ACCEPT_TAC (CONJ (CONJ (CONJUNCT1 inv_and_dst) (CONJUNCT2 th))
              (CONJUNCT2 inv_and_dst)) end)) >>
      conj_tac >| [ALL_TAC, rpt gen_tac >> disch_then (fn th =>
        ACCEPT_TAC (CONJ (CONJUNCT1 (CONJUNCT1 th)) (CONJUNCT2 th)))] >>
      match_mp_tac (full_beta (Q.INST [
        `pre` |-> `^write_at P first last func ce reserved stage`,
        `post` |-> `\u. ^write_at P first last func ce reserved stage`]
        (INST_TYPE [alpha |-> ``:unit``] write_step_keep_destination_frame))) >>
      ntac 2 (conj_tac >- (rpt gen_tac >> disch_then (ACCEPT_TAC o CONJUNCT1))) >>
      match_mp_tac (full_beta write_step_iter_elem_copy) >> asm_rewrite_tac[]) >>
  gen_tac >> match_mp_tac (full_beta write_step_store_memory) >> simp[]
QED

val write_invalid_from_frame_tac =
  ho_match_mp_tac (full_beta (Q.INST [
    `pre'` |-> `^write_base_invariant P first last func ce reserved`,
    `post'` |-> `\u. ^write_base_invariant P first last func ce reserved`]
    (INST_TYPE [alpha |-> ``:unit``] write_step_consequence))) >>
  conj_tac >- (rpt gen_tac >> disch_then (ACCEPT_TAC o CONJUNCT1)) >>
  conj_tac >| [ALL_TAC, rpt gen_tac >> disch_then ACCEPT_TAC] >>
  match_mp_tac (full_beta write_base_nonwriting) >>
  simp[NoAsms, full_beta no_write_or_invoke_emit_void, mk_inst_def, mem_write_ops_def];

Triviality write_step_iter_store:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:unit``] write_step) last
    (\issued st. ^write_base_invariant P first last func ce reserved issued st /\
      ^usable_stage P func issued staged)
    (case FLOOKUP ce.ce_vars name of
       SOME (MemLoc off _) =>
         (case staged of
            NONE => compile_iter_elem_copy cenv src (Lit (n2w off)) bytes loc slot dst_ty elem_ty
          | SOME p =>
              do compile_iter_elem_copy cenv src p bytes loc slot elem_ty elem_ty;
                 compile_store_memory cenv p (Lit (n2w off)) dst_ty elem_ty
              od)
     | SOME (PtrVar dst _) =>
         (case staged of
            NONE => compile_iter_elem_copy cenv src dst bytes loc slot dst_ty elem_ty
          | SOME p =>
              do compile_iter_elem_copy cenv src p bytes loc slot elem_ty elem_ty;
                 compile_store_memory cenv p dst dst_ty elem_ty
              od)
     | _ => emit_void INVALID [])
    (\u. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  Cases_on `FLOOKUP ce.ce_vars name` >>
  PURE_ASM_REWRITE_TAC [optionTheory.option_case_def] >> BETA_TAC
  >- write_invalid_from_frame_tac >>
  rename1 `FLOOKUP ce.ce_vars name = SOME binding` >>
  Cases_on `binding` >> PURE_REWRITE_TAC [TypeBase.case_def_of ``:var_location``] >> BETA_TAC
  >- (rename1 `FLOOKUP ce.ce_vars name = SOME (MemLoc off sz)` >>
      ho_match_mp_tac (full_beta (Q.INST [
        `pre'` |-> `\issued st. ^write_at P first last func ce reserved (Lit (n2w off)) issued st /\
              ^usable_stage P func issued staged`,
        `post'` |-> `\u. ^write_at P first last func ce reserved (Lit (n2w off))`]
        (INST_TYPE [alpha |-> ``:unit``] write_step_consequence))) >>
      conj_tac
      >- (rpt gen_tac >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
          conj_tac >| [ALL_TAC, first_assum ACCEPT_TAC] >>
          conj_tac >- first_assum ACCEPT_TAC >> simp[]) >>
      conj_tac >| [ALL_TAC, rpt gen_tac >> disch_then (ACCEPT_TAC o CONJUNCT1)] >>
      match_mp_tac (full_beta write_step_iter_store_at) >> simp[]) >>
  (fn goal as (_, target) =>
    if aconv (write_action target) ``emit_void INVALID []``
    then write_invalid_from_frame_tac goal else ALL_TAC goal) >>
  rename1 `FLOOKUP ce.ce_vars name = SOME (PtrVar dst sz)` >>
  ho_match_mp_tac (full_beta (Q.INST [
    `pre'` |-> `\issued st. ^write_at P first last func ce reserved dst issued st /\
          ^usable_stage P func issued staged`,
    `post'` |-> `\u. ^write_at P first last func ce reserved dst`]
    (INST_TYPE [alpha |-> ``:unit``] write_step_consequence))) >>
  conj_tac
  >- (map_every qx_gen_tac [`roots`, `st`] >> disch_then (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) >>
      conj_tac >| [ALL_TAC, first_assum ACCEPT_TAC] >>
      conj_tac >- first_assum ACCEPT_TAC >>
      write_lookup_separated_tac `name` `sz`) >>
  conj_tac >| [ALL_TAC, rpt gen_tac >> disch_then (ACCEPT_TAC o CONJUNCT1)] >>
  match_mp_tac (full_beta write_step_iter_store_at) >> simp[]
QED

Triviality write_step_optional_iter_buffer:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:operand option``] write_step) last
    (^write_base_invariant P first last func ce reserved)
    (if stage_needed then
       do buf <- compile_alloc_buffer bytes; return (SOME buf.buf_operand) od
     else return NONE)
    (\stage issued st. ^write_base_invariant P first last func ce reserved issued st /\
      ^usable_stage P func issued stage)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >> IF_CASES_TAC
  >- (write_bind_tac ``:buffer`` `\buf. ^write_at P first last func ce reserved buf.buf_operand` >>
      conj_tac >- (match_mp_tac (full_beta write_step_alloc_buffer) >> simp[]) >>
      gen_tac >> ho_match_mp_tac (full_beta write_step_return_post) >>
      PURE_REWRITE_TAC [optionTheory.option_case_def] >> BETA_TAC >>
      rpt gen_tac >> disch_then ACCEPT_TAC) >>
  ho_match_mp_tac (full_beta write_step_return_post) >>
  PURE_REWRITE_TAC [optionTheory.option_case_def, AND_CLAUSES] >>
  rpt gen_tac >> disch_then ACCEPT_TAC
QED

Triviality no_write_iter_length:
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke)
    (if dynamic then compile_ptr_load ctor imm loc src else return (Lit (n2w cnt)))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> IF_CASES_TAC >>
  simp[full_beta no_write_or_invoke_ptr_load, no_write_or_invoke_emit_rule `ADD`,
       added_insts_return_every]
QED

Triviality no_write_iter_bound:
  ^(inst [alpha |-> ``:unit``] instruction_suffix_step) (^no_write_or_invoke)
    (if dynamic then
       do invalid <- emit_op GT [len; Lit (n2w cnt)];
          valid <- emit_op ISZERO [invalid];
          emit_void ASSERT [valid]
       od
     else return ())
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  rpt no_write_arithmetic_step_tac
QED

Triviality no_write_iter_done:
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke)
    (if reread then
       do current_len <- compile_ptr_load ctor imm loc src;
          in_bounds <- emit_op LT [Var idx; current_len];
          past_end <- emit_op ISZERO [in_bounds];
          emit_op OR [at_end; past_end]
       od
     else return at_end)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> IF_CASES_TAC
  >| [ALL_TAC, simp[added_insts_return_every]] >>
  match_mp_tac (full_beta (Q.INST [`ok` |-> `^no_write_or_invoke`]
    instruction_suffix_bind)) >>
  conj_tac >- MATCH_ACCEPT_TAC (full_beta no_write_or_invoke_ptr_load) >>
  gen_tac >> BETA_TAC >> rpt no_write_arithmetic_step_tac
QED

Triviality no_write_iter_offset:
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke)
    (if off > 0 then emit_op ADD [Lit (n2w off); idx_off] else return idx_off)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> IF_CASES_TAC >>
  simp[full_beta no_write_or_invoke_ptr_load, no_write_or_invoke_emit_rule `ADD`,
       added_insts_return_every]
QED

fun write_scalar_suffix_bind_tac opc =
  ho_match_mp_tac (full_beta write_step_nonwriting_bind) >> conj_tac
  >- MATCH_ACCEPT_TAC (no_write_or_invoke_emit_rule opc) >>
  gen_tac;

Triviality write_step_array_loop:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  ce.ce_alloca_locals /\ ^writer_H4 E /\ E ce /\
  (^(inst [alpha |-> ``:vyper_value``] write_step) last
    (^write_base_invariant P first last func ce reserved)
    (compile_expr ce (expr_type arr_e) arr_e) (\v. ^write_base_invariant P first last func ce reserved)) /\
  (!inner exit_lbl incr_lbl. E inner /\ inner.ce_alloca_locals ==>
    ^(inst [alpha |-> ``:unit``] write_step) last
      (^write_base_invariant P first last func inner reserved)
      (compile_stmts inner (InLoop exit_lbl incr_lbl) ty stmts)
      (\v. ^write_base_invariant P first last func inner reserved)) ==>
  ^(inst [alpha |-> ``:unit``] write_step) last
    (^write_base_invariant P first last func ce reserved)
    (compile_stmt ce lc ty (For name fty (Array arr_e) bound stmts))
    (\v. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 6 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  PURE_ONCE_REWRITE_TAC [stmtLoweringTheory.compile_stmt_def] >>
  PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >>
  write_bind_tac ``:vyper_value`` `\v. ^write_base_invariant P first last func ce reserved` >>
  conj_tac >- first_assum ACCEPT_TAC >>
  gen_tac >> REPEAT (CHANGED_TAC (PURE_REWRITE_TAC [fragFuelTheory.comp_bind_return] >> BETA_TAC)) >>
  write_bind_tac ``:operand`` `\v. ^write_base_invariant P first last func ce reserved` >>
  conj_tac
  >- (match_mp_tac (full_beta write_base_nonwriting) >>
      MATCH_ACCEPT_TAC (full_beta no_write_iter_length)) >>
  gen_tac >> ho_match_mp_tac (full_beta write_step_allocated_scope) >>
  ntac 5 (conj_tac >- first_assum ACCEPT_TAC) >>
  qx_gen_tac `inner` >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  PURE_REWRITE_TAC [comp_ignore_bind_def] >> BETA_TAC >>
  write_bind_tac ``:operand option``
    `\stage issued st. ^write_base_invariant P first last func inner reserved issued st /\
        ^usable_stage P func issued stage` >>
  conj_tac >- (match_mp_tac (full_beta write_step_optional_iter_buffer) >> simp[]) >>
  qx_gen_tac `staged` >>
  ntac 9 write_no_write_bind_tac >>
  ho_match_mp_tac (full_beta write_step_nonwriting_bind) >> conj_tac
  >- MATCH_ACCEPT_TAC (full_beta no_write_iter_bound) >>
  gen_tac >> ntac 2 write_no_write_bind_tac >>
  write_scalar_suffix_bind_tac `EQ` >>
  ho_match_mp_tac (full_beta write_step_nonwriting_bind) >> conj_tac
  >- MATCH_ACCEPT_TAC (full_beta no_write_iter_done) >>
  gen_tac >> ntac 2 write_no_write_bind_tac >>
  PURE_REWRITE_TAC [fragFuelTheory.comp_bind_return] >> BETA_TAC >>
  write_scalar_suffix_bind_tac `MUL` >>
  ho_match_mp_tac (full_beta write_step_nonwriting_bind) >> conj_tac
  >- MATCH_ACCEPT_TAC (full_beta no_write_iter_offset) >>
  gen_tac >> write_no_write_bind_tac >>
  write_bind_tac ``:unit`` `\u. ^write_base_invariant P first last func inner reserved` >>
  conj_tac >- (match_mp_tac (full_beta (PURE_REWRITE_RULE [comp_ignore_bind_def] write_step_iter_store)) >> simp[]) >>
  rpt (FIRST [write_control_tac ``inner:compile_env`` [FIRST_ASSUM guarded_write_step_tac], gen_tac])
QED

Triviality write_step_abi_static:
  ^(inst [alpha |-> ``:operand``] write_step) last
    (^write_at P first last func ce reserved dst)
    (compile_abi_encode_static dst src)
    (\v. ^write_at P first last func ce reserved dst)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  PURE_REWRITE_TAC [abiEncoderTheory.compile_abi_encode_static_def, comp_ignore_bind_def] >>
  write_scalar_suffix_bind_tac `MLOAD` >>
  write_bind_tac ``:unit`` `\u. ^write_at P first last func ce reserved dst` >>
  conj_tac >- (match_mp_tac (full_beta write_step_store_or_copy) >> simp[]) >>
  gen_tac >> MATCH_ACCEPT_TAC (full_beta (Q.INST [
    `pre` |-> `^write_at P first last func ce reserved dst`]
    (INST_TYPE [alpha |-> ``:operand``] write_step_return_frame)))
QED

Triviality write_step_abi_static_info:
  ^(inst [alpha |-> ``:operand``] write_step) last
    (^write_at P first last func ce reserved dst)
    (compile_abi_encode_static_info dst src info)
    (\v. ^write_at P first last func ce reserved dst)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  Cases_on `info` >>
  PURE_REWRITE_TAC [abiEncoderTheory.compile_abi_encode_static_info_def, comp_ignore_bind_def]
  >- MATCH_ACCEPT_TAC (full_beta write_step_abi_static) >>
  TRY (MATCH_ACCEPT_TAC (full_beta (Q.INST [
    `pre` |-> `^write_at P first last func ce reserved dst`]
    (INST_TYPE [alpha |-> ``:operand``] write_step_return_frame)))) >>
  write_bind_tac ``:unit`` `\u. ^write_at P first last func ce reserved dst` >>
  conj_tac >- (match_mp_tac (full_beta write_step_store_or_copy) >> simp[]) >>
  gen_tac >> MATCH_ACCEPT_TAC (full_beta (Q.INST [
    `pre` |-> `^write_at P first last func ce reserved dst`]
    (INST_TYPE [alpha |-> ``:operand``] write_step_return_frame)))
QED

Triviality write_step_store_dynamic_offset:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:unit``] write_step) last
    (\issued st. ^write_at P first last func ce reserved dst issued st /\
      ^write_scalar P func (FST issued) offset)
    (do addr <- emit_op ADD [dst; offset]; emit_void MSTORE [addr; value] od)
    (\u. ^write_at P first last func ce reserved dst)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  write_bind_tac ``:operand`` `\addr issued st.
    ^write_base_invariant P first last func ce reserved issued st /\
    (^separated_write_operand P func issued addr /\ ^separated_write_operand P func issued dst)` >>
  conj_tac
  >- (ho_match_mp_tac (full_beta (Q.INST [
        `invariant` |-> `^write_base_invariant P first last func ce reserved`,
        `provides` |-> `\addr issued. ^separated_write_operand P func issued addr`,
        `frame` |-> `\issued. ^separated_write_operand P func issued dst`]
        (INST_TYPE [alpha |-> ``:operand``] write_step_keep_precondition))) >>
      conj_tac
      >- (ho_match_mp_tac (full_beta (Q.INST [
           `pre'` |-> `\issued st. ^write_at P first last func ce reserved dst issued st /\
                                       ^write_scalar P func (FST issued) offset`,
           `post'` |-> `\addr. ^write_at P first last func ce reserved addr`]
           (INST_TYPE [alpha |-> ``:operand``] write_step_consequence))) >>
          conj_tac >- (rpt gen_tac >> disch_then ACCEPT_TAC) >>
          conj_tac >| [ALL_TAC, rpt gen_tac >> disch_then ACCEPT_TAC] >>
          match_mp_tac (full_beta write_step_address_add) >> asm_rewrite_tac[]) >>
      conj_tac >- (rpt gen_tac >> disch_then (ACCEPT_TAC o CONJUNCT2 o CONJUNCT1)) >>
      write_destination_mono_tac (CONJUNCT1 o CONJUNCT1 o CONJUNCT1)) >>
  qx_gen_tac `addr` >>
  ho_match_mp_tac (full_beta (Q.INST [
    `pre'` |-> `\issued st. ^write_base_invariant P first last func ce reserved issued st /\
                           (^separated_write_operand P func issued addr /\
                            ^separated_write_operand P func issued dst)`,
    `post'` |-> `\u issued st. ^write_base_invariant P first last func ce reserved issued st /\
                               (^separated_write_operand P func issued addr /\
                                ^separated_write_operand P func issued dst)`]
    (INST_TYPE [alpha |-> ``:unit``] write_step_consequence))) >>
  conj_tac >- (rpt gen_tac >> disch_then ACCEPT_TAC) >>
  conj_tac >| [ALL_TAC, rpt gen_tac >> disch_then (fn th =>
    ACCEPT_TAC (CONJ (CONJUNCT1 th) (CONJUNCT2 (CONJUNCT2 th))))] >>
  match_mp_tac (full_beta (Q.INST [`dst` |-> `addr`,
    `frame` |-> `\issued. ^separated_write_operand P func issued addr /\
                         ^separated_write_operand P func issued dst`] write_step_store_or_copy_frame)) >>
  conj_tac >- simp[] >>
  rpt gen_tac >> disch_then (ACCEPT_TAC o CONJUNCT1)
QED

Triviality write_step_abi_bytes:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:operand``] write_step) last
    (^write_at P first last func ce reserved dst)
    (compile_abi_encode_to_buf dst src (AbiBytestring max_len))
    (\v. ^write_at P first last func ce reserved dst)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_ONCE_REWRITE_TAC [abiEncoderTheory.compile_abi_encode_child_def] >>
  PURE_REWRITE_TAC [comp_ignore_bind_def] >> BETA_TAC >>
  ho_match_mp_tac (full_beta write_step_nonwriting_bind) >> conj_tac
  >- MATCH_ACCEPT_TAC (no_write_or_invoke_emit_rule `MLOAD`) >>
  qx_gen_tac `len_op` >> write_no_write_bind_tac >>
  write_bind_tac ``:operand`` `\off issued st.
    ^write_base_invariant P first last func ce reserved issued st /\
    (^write_scalar P func (FST issued) off /\ ^separated_write_operand P func issued dst)` >>
  conj_tac
  >- (ho_match_mp_tac (full_beta (Q.INST [
      `invariant` |-> `^write_base_invariant P first last func ce reserved`,
      `provides` |-> `\off issued. ^write_scalar P func (FST issued) off`,
      `frame` |-> `\issued. ^separated_write_operand P func issued dst`]
      (INST_TYPE [alpha |-> ``:operand``] write_step_keep_precondition))) >>
     conj_tac
     >- (ho_match_mp_tac (full_beta (Q.INST [
          `pre'` |-> `^write_base_invariant P first last func ce reserved`,
          `post'` |-> `\off issued st. ^write_base_invariant P first last func ce reserved issued st /\
                                      ^write_scalar P func (FST issued) off`]
          (INST_TYPE [alpha |-> ``:operand``] write_step_consequence))) >>
         conj_tac >- (rpt gen_tac >> disch_then (ACCEPT_TAC o CONJUNCT1)) >>
         conj_tac >| [ALL_TAC, rpt gen_tac >> disch_then ACCEPT_TAC] >>
         match_mp_tac (full_beta write_step_scalar) >>
         simp[mk_inst_def, mem_write_ops_def, is_pointer_preserving_op_def]) >>
     conj_tac >- (rpt gen_tac >> disch_then (ACCEPT_TAC o CONJUNCT2)) >>
     write_destination_mono_tac (CONJUNCT1 o CONJUNCT1)) >>
  qx_gen_tac `off` >>
  qabbrev_tac `pad = (do addr <- emit_op ADD [dst; off]; emit_void MSTORE [addr; Lit 0w] od)` >>
  qabbrev_tac `tail =
    do copy_len <- emit_op ADD [Lit 32w; len_op];
       emit_void MCOPY [dst; src; copy_len];
       mask <- emit_op NOT [Lit 31w];
       ceil_arg2 <- emit_op ADD [len_op; Lit 31w];
       rounded_len <- emit_op AND [ceil_arg2; mask];
       emit_op ADD [rounded_len; Lit 32w]
    od` >>
  mp_tac (full_beta (Q.INST [
    `pre` |-> `\issued st. ^write_base_invariant P first last func ce reserved issued st /\
                           (^write_scalar P func (FST issued) off /\ ^separated_write_operand P func issued dst)`,
    `midpost` |-> `^write_at P first last func ce reserved dst`,
    `m` |-> `pad`, `tail` |-> `tail`,
    `final` |-> `\u. ^write_at P first last func ce reserved dst`]
    (INST_TYPE [alpha |-> ``:unit``, beta |-> ``:operand``] write_step_ignore_bind))) >>
  impl_tac
  >- (conj_tac
      >- (qunabbrev_tac `pad` >>
         ho_match_mp_tac (full_beta (Q.INST [
           `pre'` |-> `\issued st. ^write_at P first last func ce reserved dst issued st /\
                                  ^write_scalar P func (FST issued) off`,
           `post'` |-> `\u. ^write_at P first last func ce reserved dst`]
           (INST_TYPE [alpha |-> ``:unit``] write_step_consequence))) >>
         conj_tac >- (rpt gen_tac >> disch_then (fn th =>
           let val rest = CONJUNCT2 th
           in ACCEPT_TAC (CONJ (CONJ (CONJUNCT1 th) (CONJUNCT2 rest)) (CONJUNCT1 rest)) end)) >>
         conj_tac >| [ALL_TAC, rpt gen_tac >> disch_then ACCEPT_TAC] >>
         match_mp_tac (full_beta write_step_store_dynamic_offset) >> simp[]) >>
      qunabbrev_tac `tail` >> PURE_REWRITE_TAC [comp_ignore_bind_def] >> BETA_TAC >>
      write_no_write_bind_tac >>
      write_bind_tac ``:unit`` `\u. ^write_at P first last func ce reserved dst` >>
      conj_tac >- (match_mp_tac (full_beta write_step_store_or_copy) >> simp[]) >>
      gen_tac >> write_scalar_suffix_bind_tac `NOT` >> write_no_write_bind_tac >>
      write_scalar_suffix_bind_tac `AND` >>
      ho_match_mp_tac (full_beta write_step_nonwriting) >> prove_nonwrite_tac) >>
  qunabbrev_tac `pad` >> qunabbrev_tac `tail` >>
  PURE_REWRITE_TAC [comp_ignore_bind_def, comp_bind_assoc] >> BETA_TAC >>
  disch_then ACCEPT_TAC
QED

Triviality write_step_scalar_with_frame:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  ^scalar_emit P func opc ops /\
  (!a st b next. ^write_base_invariant P first last func ce reserved a st /\
    ^write_base_invariant P first last func ce reserved b next /\ ^REL a b /\ frame a ==> frame b) ==>
  ^(inst [alpha |-> ``:operand``] write_step) last
    (\issued st. ^write_base_invariant P first last func ce reserved issued st /\ frame issued)
    (emit_op opc ops)
    (\v issued st. ^write_base_invariant P first last func ce reserved issued st /\
      (^write_scalar P func (FST issued) v /\ frame issued))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  ho_match_mp_tac (full_beta (Q.INST [
    `frame` |-> `frame`,
    `provides` |-> `\v issued. ^write_scalar P func (FST issued) v`,
    `invariant` |-> `^write_base_invariant P first last func ce reserved`]
    (INST_TYPE [alpha |-> ``:operand``] write_step_keep_precondition))) >>
  conj_tac
  >- (ho_match_mp_tac (full_beta (Q.INST [
        `pre'` |-> `^write_base_invariant P first last func ce reserved`,
        `post'` |-> `\v issued st. ^write_base_invariant P first last func ce reserved issued st /\
                                  ^write_scalar P func (FST issued) v`]
        (INST_TYPE [alpha |-> ``:operand``] write_step_consequence))) >>
      conj_tac >- (rpt gen_tac >> disch_then (ACCEPT_TAC o CONJUNCT1)) >>
      conj_tac >| [ALL_TAC, rpt gen_tac >> disch_then ACCEPT_TAC] >>
      match_mp_tac (full_beta write_step_scalar) >> asm_rewrite_tac[]) >>
  conj_tac >- (rpt gen_tac >> disch_then (ACCEPT_TAC o CONJUNCT2)) >>
  map_every qx_gen_tac [`a`, `st`, `b`, `next`] >>
  disch_then (fn th =>
    qpat_assum `!a st b next. _ ==> frame b`
      (qspecl_then [`a`, `st`, `b`, `next`] (fn keep =>
        ACCEPT_TAC (MP keep (CONJ (CONJUNCT1 (CONJUNCT1 th)) (CONJUNCT2 th))))))
QED

Triviality write_step_add_with_frame:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  (!a st b next. ^write_base_invariant P first last func ce reserved a st /\
    ^write_base_invariant P first last func ce reserved b next /\ ^REL a b /\ frame a ==> frame b) ==>
  ^(inst [alpha |-> ``:operand``] write_step) last
    (\issued st. ^write_base_invariant P first last func ce reserved issued st /\
      (^write_scalar P func (FST issued) off /\ ^separated_write_operand P func issued dst /\ frame issued))
    (emit_op ADD [dst; off])
    (\v issued st. ^write_base_invariant P first last func ce reserved issued st /\
      (^separated_write_operand P func issued v /\ frame issued))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 2 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  ho_match_mp_tac (full_beta (Q.INST [
    `frame` |-> `frame`,
    `provides` |-> `\v issued. ^separated_write_operand P func issued v`,
    `invariant` |-> `^write_base_invariant P first last func ce reserved`]
    (INST_TYPE [alpha |-> ``:operand``] write_step_keep_precondition))) >>
  conj_tac
  >- (ho_match_mp_tac (full_beta (Q.INST [
       `pre'` |-> `\issued st. ^write_at P first last func ce reserved dst issued st /\
                         ^write_scalar P func (FST issued) off`,
       `post'` |-> `\v. ^write_at P first last func ce reserved v`]
       (INST_TYPE [alpha |-> ``:operand``] write_step_consequence))) >>
      conj_tac >- (rpt gen_tac >> disch_then (fn th =>
        let val rest = CONJUNCT2 th
        in ACCEPT_TAC (CONJ (CONJ (CONJUNCT1 th) (CONJUNCT1 (CONJUNCT2 rest))) (CONJUNCT1 rest)) end)) >>
      conj_tac >| [ALL_TAC, rpt gen_tac >> disch_then ACCEPT_TAC] >>
      match_mp_tac (full_beta write_step_address_add) >> simp[]) >>
  conj_tac >- (rpt gen_tac >> disch_then (ACCEPT_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2)) >>
  map_every qx_gen_tac [`a`, `st`, `b`, `next`] >>
  disch_then (fn th =>
    qpat_assum `!a st b next. _ ==> frame b`
      (qspecl_then [`a`, `st`, `b`, `next`] (fn keep =>
        ACCEPT_TAC (MP keep (CONJ (CONJUNCT1 (CONJUNCT1 th)) (CONJUNCT2 th))))))
QED

Triviality write_step_abi_static_array:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:operand``] write_step) last
    (^write_at P first last func ce reserved dst)
    (compile_abi_encode_dyn_static_loop dst src info asz msz len)
    (\v. ^write_at P first last func ce reserved dst)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [abiEncoderTheory.compile_abi_encode_dyn_static_loop_def,
    LET_THM, comp_ignore_bind_def] >> BETA_TAC >>
  write_bind_tac ``:buffer`` `\buf issued st.
    ^write_base_invariant P first last func ce reserved issued st /\
    ^cursor_frame P func buf.buf_operand dst issued` >>
  conj_tac
  >- (ho_match_mp_tac (full_beta (Q.INST [
        `invariant` |-> `^write_base_invariant P first last func ce reserved`,
        `provides` |-> `\buf roots. ^separated_write_operand P func roots buf.buf_operand`,
        `frame` |-> `\roots. ^separated_write_operand P func roots dst`]
        (INST_TYPE [alpha |-> ``:buffer``] write_step_keep_precondition))) >>
      conj_tac
      >- (ho_match_mp_tac (full_beta (Q.INST [
            `pre'` |-> `^write_base_invariant P first last func ce reserved`,
            `post'` |-> `\buf. ^write_at P first last func ce reserved buf.buf_operand`]
            (INST_TYPE [alpha |-> ``:buffer``] write_step_consequence))) >>
          conj_tac >- (rpt gen_tac >> disch_then (ACCEPT_TAC o CONJUNCT1)) >>
          conj_tac >| [ALL_TAC, rpt gen_tac >> disch_then ACCEPT_TAC] >>
          match_mp_tac (full_beta write_step_alloc_buffer) >> asm_rewrite_tac[]) >>
      conj_tac >- (rpt gen_tac >> disch_then (ACCEPT_TAC o CONJUNCT2)) >>
      write_destination_mono_tac (CONJUNCT1 o CONJUNCT1)) >>
  qx_gen_tac `buf` >>
  write_bind_tac ``:unit`` `\u issued st.
    ^write_base_invariant P first last func ce reserved issued st /\
    ^cursor_frame P func buf.buf_operand dst issued` >>
  conj_tac
  >- (ho_match_mp_tac (full_beta (Q.INST [
        `frame` |-> `\issued. ^cursor_frame P func buf.buf_operand dst issued`] write_step_emit_void)) >>
      simp[mk_inst_def, mem_write_ops_def]) >>
  gen_tac >> ntac 5 write_no_write_bind_tac >>
  write_scalar_suffix_bind_tac `MLOAD` >> ntac 4 write_no_write_bind_tac >>
  write_scalar_suffix_bind_tac `MLOAD` >> write_no_write_bind_tac >>
  write_scalar_suffix_bind_tac `MUL` >> write_no_write_bind_tac >>
  write_bind_tac ``:operand`` `\data issued st.
    ^write_base_invariant P first last func ce reserved issued st /\
    (^separated_write_operand P func issued data /\ ^cursor_frame P func buf.buf_operand dst issued)` >>
  conj_tac
  >- (ho_match_mp_tac (full_beta (Q.INST [
        `pre'` |-> `\issued st. ^write_base_invariant P first last func ce reserved issued st /\
                        (^write_scalar P func (FST issued) (Lit 32w) /\
                         ^separated_write_operand P func issued dst /\
                         ^cursor_frame P func buf.buf_operand dst issued)`,
        `post'` |-> `\data issued st. ^write_base_invariant P first last func ce reserved issued st /\
                          (^separated_write_operand P func issued data /\
                           ^cursor_frame P func buf.buf_operand dst issued)`]
        (INST_TYPE [alpha |-> ``:operand``] write_step_consequence))) >>
      conj_tac >- (rpt gen_tac >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
        conj_tac >- first_assum ACCEPT_TAC >>
        conj_tac >- simp[] >> conj_tac >- first_assum (ACCEPT_TAC o CONJUNCT2) >>
        first_assum ACCEPT_TAC) >>
      conj_tac >| [ALL_TAC, rpt gen_tac >> disch_then ACCEPT_TAC] >>
      match_mp_tac (full_beta (Q.INST [
        `frame` |-> `\issued. ^cursor_frame P func buf.buf_operand dst issued`]
        write_step_add_with_frame)) >>
      conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
      paired_frame_mono_tac cursor_frame_mono `ce` I I) >>
  qx_gen_tac `data` >>
  write_bind_tac ``:operand`` `\off issued st.
    ^write_base_invariant P first last func ce reserved issued st /\
    (^write_scalar P func (FST issued) off /\ ^separated_write_operand P func issued data /\
     ^cursor_frame P func buf.buf_operand dst issued)` >>
  conj_tac
  >- (match_mp_tac (full_beta (Q.INST [
        `frame` |-> `\issued. ^separated_write_operand P func issued data /\
           ^cursor_frame P func buf.buf_operand dst issued`] write_step_scalar_with_frame)) >>
      ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
      conj_tac >- simp[mk_inst_def, mem_write_ops_def, is_pointer_preserving_op_def] >>
      map_every qx_gen_tac [`a`, `st`, `b`, `next`] >>
      disch_then (CONJUNCTS_THEN2 (ASSUME_TAC o CONJUNCT1)
        (CONJUNCTS_THEN2 (ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2)
          (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN ASSUME_TAC)))) >>
      conj_tac
      >- (match_mp_tac (full_beta (Q.INST [`roots` |-> `a`, `next_roots` |-> `b`, `dst` |-> `data`,
            `st` |-> `st`,
            `ce` |-> `ce`, `first` |-> `first`, `last` |-> `last`,
            `reserved` |-> `reserved`] separated_write_operand_mono)) >>
          asm_rewrite_tac[]) >>
      match_mp_tac (full_beta (Q.INST [`a` |-> `a`, `st` |-> `st`,
        `ce` |-> `ce`, `first` |-> `first`, `last` |-> `last`,
        `reserved` |-> `reserved`] cursor_frame_mono)) >> asm_rewrite_tac[]) >>
  qx_gen_tac `off` >>
  write_bind_tac ``:operand`` `\child issued st.
    ^write_base_invariant P first last func ce reserved issued st /\
    (^separated_write_operand P func issued child /\ ^cursor_frame P func buf.buf_operand dst issued)` >>
  conj_tac
  >- (ho_match_mp_tac (full_beta (Q.INST [
        `pre'` |-> `\issued st. ^write_base_invariant P first last func ce reserved issued st /\
                        (^write_scalar P func (FST issued) off /\
                         ^separated_write_operand P func issued data /\
                         ^cursor_frame P func buf.buf_operand dst issued)`,
        `post'` |-> `\v issued st. ^write_base_invariant P first last func ce reserved issued st /\
                          (^separated_write_operand P func issued v /\
                           ^cursor_frame P func buf.buf_operand dst issued)`]
        (INST_TYPE [alpha |-> ``:operand``] write_step_consequence))) >>
      conj_tac >- SIMP_TAC bool_ss [] >>
      conj_tac >| [ALL_TAC, SIMP_TAC bool_ss []] >>
      match_mp_tac (full_beta (Q.INST [
        `dst` |-> `data:operand`,
        `frame` |-> `\issued. ^cursor_frame P func buf.buf_operand dst issued`]
        write_step_add_with_frame)) >>
      conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
      paired_frame_mono_tac cursor_frame_mono `ce` I I) >>
  qx_gen_tac `child` >>
  write_bind_tac ``:operand`` `\v issued st.
    ^write_base_invariant P first last func ce reserved issued st /\
    ^cursor_frame P func buf.buf_operand dst issued` >>
  conj_tac
  >- (ho_match_mp_tac (full_beta (Q.INST [
       `pre'` |-> `\issued st. ^write_at P first last func ce reserved child issued st /\
                              ^cursor_frame P func buf.buf_operand dst issued`,
       `post'` |-> `\v issued st. ^write_at P first last func ce reserved child issued st /\
                                  ^cursor_frame P func buf.buf_operand dst issued`]
       (INST_TYPE [alpha |-> ``:operand``] write_step_consequence))) >>
      conj_tac >- (rpt gen_tac >> disch_then (fn th =>
        let val rest = CONJUNCT2 th
        in ACCEPT_TAC (CONJ (CONJ (CONJUNCT1 th) (CONJUNCT1 rest)) (CONJUNCT2 rest)) end)) >>
      conj_tac >| [ALL_TAC, rpt gen_tac >> disch_then (fn th =>
        ACCEPT_TAC (CONJ (CONJUNCT1 (CONJUNCT1 th)) (CONJUNCT2 th)))] >>
      match_mp_tac (PURE_REWRITE_RULE [combinTheory.K_THM, AND_CLAUSES]
        (full_beta (Q.INST [
          `pre` |-> `\roots st. ^write_at P first last func ce reserved child roots st /\
                               ^cursor_frame P func buf.buf_operand dst roots`,
          `invariant` |-> `^write_at P first last func ce reserved child`,
          `provides` |-> `K (K T)`,
          `frame` |-> `\issued. ^cursor_frame P func buf.buf_operand dst issued`]
          (INST_TYPE [alpha |-> ``:operand``] write_step_keep_precondition)))) >>
      conj_tac
      >- (ho_match_mp_tac (full_beta (Q.INST [
            `pre'` |-> `^write_at P first last func ce reserved child`,
            `post'` |-> `\v. ^write_at P first last func ce reserved child`]
            (INST_TYPE [alpha |-> ``:operand``] write_step_consequence))) >>
          conj_tac >- (rpt gen_tac >> disch_then (ACCEPT_TAC o CONJUNCT1)) >>
          conj_tac >| [ALL_TAC, rpt gen_tac >> disch_then ACCEPT_TAC] >>
          MATCH_ACCEPT_TAC (full_beta write_step_abi_static_info)) >>
      conj_tac >- (rpt gen_tac >> disch_then (ACCEPT_TAC o CONJUNCT2)) >>
      paired_frame_mono_tac cursor_frame_mono `ce` (CONJUNCT1 o CONJUNCT1) CONJUNCT1) >>
  gen_tac >> write_no_write_bind_tac >>
  write_bind_tac ``:unit`` `\u. ^write_at P first last func ce reserved dst` >>
  conj_tac
  >- (ho_match_mp_tac (full_beta (Q.INST [
       `pre'` |-> `\issued st. ^write_base_invariant P first last func ce reserved issued st /\
                              ^cursor_frame P func buf.buf_operand dst issued`,
       `post'` |-> `\u issued st. ^write_base_invariant P first last func ce reserved issued st /\
                                  ^cursor_frame P func buf.buf_operand dst issued`]
       (INST_TYPE [alpha |-> ``:unit``] write_step_consequence))) >>
      conj_tac >- (rpt gen_tac >> disch_then ACCEPT_TAC) >>
      conj_tac >| [ALL_TAC, rpt gen_tac >> disch_then (fn th =>
        ACCEPT_TAC (CONJ (CONJUNCT1 th) (CONJUNCT2 (CONJUNCT2 th))))] >>
      ho_match_mp_tac (full_beta (Q.INST [
        `frame` |-> `\issued. ^cursor_frame P func buf.buf_operand dst issued`] write_step_emit_void)) >>
      simp[mk_inst_def, mem_write_ops_def]) >>
  gen_tac >> ntac 2 write_no_write_bind_tac >>
  write_scalar_suffix_bind_tac `MLOAD` >> write_scalar_suffix_bind_tac `MUL` >>
  ho_match_mp_tac (full_beta write_step_nonwriting) >>
  MATCH_ACCEPT_TAC (no_write_or_invoke_emit_rule `ADD`)
QED

val abi_frame = ``\P func ops roots.
  EVERY (\opnd. ^separated_write_operand P func roots opnd) ops``;

Triviality abi_frame_mono:
  ^write_root_invariant P first last func ce (FST a) reserved st /\
  ^REL a b /\ SND b SUBSET alloca_roots func /\ ^abi_frame P func ops a ==>
  ^abi_frame P func ops b
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 3 (CONJUNCTS_THEN2 ASSUME_TAC) (ASSUME_TAC o full_beta o REWRITE_RULE [EVERY_MEM])) >>
  PURE_REWRITE_TAC [EVERY_MEM] >> CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> qx_gen_tac `opnd` >> disch_tac >>
  match_mp_tac (full_beta (Q.INST [`roots` |-> `a`, `next_roots` |-> `b`, `dst` |-> `opnd`,
    `st` |-> `st`,
    `ce` |-> `ce`, `first` |-> `first`, `last` |-> `last`, `reserved` |-> `reserved`]
    separated_write_operand_mono)) >>
  asm_rewrite_tac[] >> first_assum (qspec_then `opnd` match_mp_tac) >>
  first_assum ACCEPT_TAC
QED

val abi_frame_mono_tac = paired_frame_mono_tac abi_frame_mono `ce`;

Triviality write_step_abi_alloc:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:buffer``] write_step) last
    (\issued st. ^write_base_invariant P first last func ce reserved issued st /\
      ^abi_frame P func ops issued)
    (compile_alloc_buffer sz)
    (\buf issued st. ^write_base_invariant P first last func ce reserved issued st /\
      ^abi_frame P func (buf.buf_operand::ops) issued)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [EVERY_DEF] >> BETA_TAC >>
  ho_match_mp_tac (full_beta (Q.INST [
    `invariant` |-> `^write_base_invariant P first last func ce reserved`,
    `provides` |-> `\buf roots. ^separated_write_operand P func roots buf.buf_operand`,
    `frame` |-> `\issued. ^abi_frame P func ops issued`]
    (INST_TYPE [alpha |-> ``:buffer``] write_step_keep_precondition))) >>
  conj_tac
  >- (ho_match_mp_tac (full_beta (Q.INST [
        `pre'` |-> `^write_base_invariant P first last func ce reserved`,
        `post'` |-> `\buf. ^write_at P first last func ce reserved buf.buf_operand`]
        (INST_TYPE [alpha |-> ``:buffer``] write_step_consequence))) >>
      conj_tac >- (rpt gen_tac >> disch_then (ACCEPT_TAC o CONJUNCT1)) >>
      conj_tac >| [ALL_TAC, rpt gen_tac >> disch_then ACCEPT_TAC] >>
      match_mp_tac (full_beta write_step_alloc_buffer) >> asm_rewrite_tac[]) >>
  conj_tac >- (rpt gen_tac >> disch_then (ACCEPT_TAC o CONJUNCT2)) >>
  abi_frame_mono_tac CONJUNCT1 I
QED

Triviality write_step_abi_emit:
  opc <> INVOKE /\
  (!id ws v. mem_write_ops (mk_inst id opc operands []) = SOME ws /\
             ws.iao_ofst = Var v ==> MEM (Var v) kept) ==>
  ^(inst [alpha |-> ``:unit``] write_step) last
    (\issued st. ^write_base_invariant P first last func ce reserved issued st /\
      ^abi_frame P func kept issued)
    (emit_void opc operands)
    (\u issued st. ^write_base_invariant P first last func ce reserved issued st /\
      ^abi_frame P func kept issued)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  ho_match_mp_tac (full_beta (Q.INST [
    `frame` |-> `\issued. ^abi_frame P func kept issued`] write_step_emit_void)) >>
  simp[EVERY_MEM] >> rpt gen_tac >>
  disch_then (funpow 2 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  `MEM (Var v) kept` by metis_tac[] >>
  first_x_assum (qspec_then `Var v` mp_tac) >> simp[]
QED

Triviality write_step_abi_add_lit:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\ MEM dst kept ==>
  ^(inst [alpha |-> ``:operand``] write_step) last
    (\issued st. ^write_base_invariant P first last func ce reserved issued st /\
      ^abi_frame P func kept issued)
    (emit_op ADD [dst; Lit off])
    (\v issued st. ^write_base_invariant P first last func ce reserved issued st /\
      ^abi_frame P func (v::kept) issued)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 2 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  ho_match_mp_tac (full_beta (Q.INST [
    `pre'` |-> `\issued st. ^write_base_invariant P first last func ce reserved issued st /\
                    (^write_scalar P func (FST issued) (Lit off) /\
                     ^separated_write_operand P func issued dst /\ ^abi_frame P func kept issued)`,
    `post'` |-> `\v issued st. ^write_base_invariant P first last func ce reserved issued st /\
                      (^separated_write_operand P func issued v /\ ^abi_frame P func kept issued)`]
    (INST_TYPE [alpha |-> ``:operand``] write_step_consequence))) >>
  conj_tac >- (SIMP_TAC bool_ss [EVERY_MEM, CONJ_ASSOC] >> metis_tac[]) >>
  conj_tac >| [ALL_TAC, PURE_REWRITE_TAC [EVERY_DEF] >>
    CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> rpt gen_tac >> disch_then ACCEPT_TAC] >>
  match_mp_tac (full_beta (Q.INST [
    `frame` |-> `\issued. ^abi_frame P func kept issued`]
    (INST [``off:operand`` |-> ``Lit off``] write_step_add_with_frame))) >>
  conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
  abi_frame_mono_tac I I
QED

Triviality write_step_abi_add:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\ MEM dst kept ==>
  ^(inst [alpha |-> ``:operand``] write_step) last
    (\issued st. ^write_base_invariant P first last func ce reserved issued st /\
      (^write_scalar P func (FST issued) off /\ ^abi_frame P func kept issued))
    (emit_op ADD [dst; off])
    (\v issued st. ^write_base_invariant P first last func ce reserved issued st /\
      ^abi_frame P func (v::kept) issued)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 2 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  ho_match_mp_tac (full_beta (Q.INST [
    `pre'` |-> `\issued st. ^write_base_invariant P first last func ce reserved issued st /\
                    (^write_scalar P func (FST issued) off /\
                     ^separated_write_operand P func issued dst /\ ^abi_frame P func kept issued)`,
    `post'` |-> `\v issued st. ^write_base_invariant P first last func ce reserved issued st /\
                      (^separated_write_operand P func issued v /\ ^abi_frame P func kept issued)`]
    (INST_TYPE [alpha |-> ``:operand``] write_step_consequence))) >>
  conj_tac >- (SIMP_TAC bool_ss [EVERY_MEM, CONJ_ASSOC] >> metis_tac[]) >>
  conj_tac >| [ALL_TAC, PURE_REWRITE_TAC [EVERY_DEF] >>
    CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> rpt gen_tac >> disch_then ACCEPT_TAC] >>
  match_mp_tac (full_beta (Q.INST [
    `frame` |-> `\issued. ^abi_frame P func kept issued`] write_step_add_with_frame)) >>
  conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
  abi_frame_mono_tac I I
QED

Triviality write_step_abi_scalar:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  ^scalar_emit P func opc ops ==>
  ^(inst [alpha |-> ``:operand``] write_step) last
    (\issued st. ^write_base_invariant P first last func ce reserved issued st /\
      ^abi_frame P func kept issued)
    (emit_op opc ops)
    (\v issued st. ^write_base_invariant P first last func ce reserved issued st /\
      (^write_scalar P func (FST issued) v /\ ^abi_frame P func kept issued))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 2 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  match_mp_tac (full_beta (Q.INST [
    `frame` |-> `\issued. ^abi_frame P func kept issued`] write_step_scalar_with_frame)) >>
  ntac 3 (conj_tac >- first_assum ACCEPT_TAC) >>
  abi_frame_mono_tac I I
QED

val abi_pre = ``\kept roots st. ^write_base_invariant P first last func ce reserved roots st /\
  ^abi_frame P func kept roots``;

fun abi_bind_tac ty kept = write_bind_tac ty `\v. ^abi_pre ^kept`;

fun abi_emit_tac kept =
  match_mp_tac (full_beta (Q.INST [`kept` |-> `^kept`] write_step_abi_emit)) >>
  simp[mk_inst_def, mem_write_ops_def];

fun abi_allocate_tac kept name =
  write_bind_tac ``:buffer`` `\allocated. ^abi_pre (allocated.buf_operand::^kept)` >>
  conj_tac >- (match_mp_tac (full_beta write_step_abi_alloc) >> simp[]) >>
  qx_gen_tac name;

fun abi_add_tac th kept name =
  write_bind_tac ``:operand`` `\v. ^abi_pre (v::^kept)` >>
  conj_tac >- (match_mp_tac (full_beta th) >> simp[]) >> qx_gen_tac name;

val abi_add_lit_tac = abi_add_tac write_step_abi_add_lit;
val abi_add_offset_tac = abi_add_tac write_step_abi_add;

fun abi_scalar_tac kept name =
  write_bind_tac ``:operand`` `\v issued st.
    ^write_base_invariant P first last func ce reserved issued st /\
    (^write_scalar P func (FST issued) v /\ ^abi_frame P func ^kept issued)` >>
  conj_tac >- (match_mp_tac (full_beta write_step_abi_scalar) >>
    simp[mk_inst_def, mem_write_ops_def, is_pointer_preserving_op_def]) >>
  qx_gen_tac name;

fun abi_store_tac kept =
  abi_bind_tac ``:unit`` kept >> conj_tac >- abi_emit_tac kept >> gen_tac;

fun abi_return_tac kept =
  MATCH_ACCEPT_TAC (full_beta (Q.INST [`pre` |-> `^abi_pre ^kept`]
    write_step_return_frame));

fun abi_consequence_tac ty pre post =
  ho_match_mp_tac (full_beta (Q.INST [`pre'` |-> pre, `post'` |-> post]
    (INST_TYPE [alpha |-> ty] write_step_consequence))) >>
  let
    val project = PURE_REWRITE_TAC [EVERY_DEF] >>
      CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
      rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
      ASM_REWRITE_TAC [TypeBase.distinct_of ``:operand``, AND_CLAUSES]
  in conj_tac >- project >> conj_tac >| [ALL_TAC, project] end;

fun abi_keep_tac ty needed kept =
  abi_consequence_tac ty
    `\issued st. ^abi_pre ^needed issued st /\ ^abi_frame P func ^kept issued`
    `\v issued st. ^abi_pre ^needed issued st /\ ^abi_frame P func ^kept issued` >>
  match_mp_tac (PURE_REWRITE_RULE [combinTheory.K_THM, AND_CLAUSES]
    (full_beta (Q.INST [
      `pre` |-> `\issued st. ^abi_pre ^needed issued st /\ ^abi_frame P func ^kept issued`,
      `invariant` |-> `^abi_pre ^needed`,
      `provides` |-> `K (K T)`,
      `frame` |-> `\issued. ^abi_frame P func ^kept issued`]
      (INST_TYPE [alpha |-> ty] write_step_keep_precondition)))) >>
  conj_tac >| [ALL_TAC,
    conj_tac >- (rpt gen_tac >> disch_then (ACCEPT_TAC o CONJUNCT2)) >>
    abi_frame_mono_tac (CONJUNCT1 o CONJUNCT1) CONJUNCT1] >>
  ho_match_mp_tac (full_beta (Q.INST [`pre'` |-> `^abi_pre ^needed`,
    `post'` |-> `\v. ^abi_pre ^needed`]
    (INST_TYPE [alpha |-> ty] write_step_consequence))) >>
  conj_tac >- (rpt gen_tac >> disch_then (ACCEPT_TAC o CONJUNCT1)) >>
  conj_tac >| [ALL_TAC, rpt gen_tac >> disch_then ACCEPT_TAC];

val abi_slot_step = inst [alpha |-> ``:operand``] write_step;

Triviality write_step_abi_child:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  (!buf. ^abi_slot_step last (^abi_pre [buf])
          (compile_abi_encode_to_buf buf src info) (\v. ^abi_pre [buf])) ==>
  ^abi_slot_step last (^abi_pre [dst; dp])
    (compile_abi_encode_child dst src info dyn off dp) (\v. ^abi_pre [dst; dp])
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 2 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  PURE_ONCE_REWRITE_TAC [abiEncoderTheory.compile_abi_encode_child_def] >>
  PURE_REWRITE_TAC [comp_ignore_bind_def] >> BETA_TAC >>
  abi_add_lit_tac ``[dst; dp]:operand list``  `head_dst` >>
  IF_CASES_TAC
  >- (abi_keep_tac ``:operand`` ``[head_dst]:operand list`` ``[dst; dp]:operand list`` >>
      first_assum MATCH_ACCEPT_TAC) >>
  abi_scalar_tac ``[head_dst; dst; dp]:operand list``  `dyn_off` >>
  abi_add_offset_tac ``[head_dst; dst; dp]:operand list``  `child_dst` >>
  abi_bind_tac ``:operand`` ``[head_dst; dst; dp]:operand list`` >>
  conj_tac
  >- (abi_keep_tac ``:operand`` ``[child_dst]:operand list``
        ``[head_dst; dst; dp]:operand list`` >> first_assum MATCH_ACCEPT_TAC) >>
  gen_tac >>
  abi_store_tac ``[head_dst; dst; dp]:operand list`` >>
  write_no_write_bind_tac >>
  abi_store_tac ``[head_dst; dst; dp]:operand list`` >>
  abi_consequence_tac ``:operand`` `^abi_pre [dst; dp]` `\v. ^abi_pre [dst; dp]` >>
  abi_return_tac ``[dst; dp]:operand list``
QED

fun abi_singleton_tac dst =
  abi_consequence_tac ``:operand`` `^write_at P first last func ce reserved ^dst`
    `\v. ^write_at P first last func ce reserved ^dst`;

Triviality write_step_abi_dynamic_array:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  (!n. dyn ==> ^abi_slot_step last (^abi_pre [dst])
    (compile_abi_encode_dyn_loop dst src info asz msz n) (\v. ^abi_pre [dst])) ==>
  ^abi_slot_step last (^abi_pre [dst])
    (compile_abi_encode_to_buf dst src (AbiDynArray info asz msz dyn))
    (\v. ^abi_pre [dst])
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 2 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  PURE_ONCE_REWRITE_TAC [abiEncoderTheory.compile_abi_encode_child_def] >>
  PURE_REWRITE_TAC [comp_ignore_bind_def, LET_THM] >> BETA_TAC >>
  abi_allocate_tac ``[dst]:operand list`` `parent` >>
  abi_store_tac ``[parent.buf_operand; dst]:operand list`` >>
  write_scalar_suffix_bind_tac `MLOAD` >>
  abi_store_tac ``[parent.buf_operand; dst]:operand list`` >>
  abi_bind_tac ``:operand`` ``[parent.buf_operand; dst]:operand list`` >>
  conj_tac
  >- (abi_keep_tac ``:operand`` ``[dst]:operand list``
        ``[parent.buf_operand; dst]:operand list`` >>
      IF_CASES_TAC
      >- (abi_singleton_tac ``dst:operand`` >>
          match_mp_tac (full_beta write_step_abi_static_array) >> simp[]) >>
      FIRST_ASSUM guarded_write_step_tac) >>
  gen_tac >> write_scalar_suffix_bind_tac `MLOAD` >> write_no_write_bind_tac >>
  abi_store_tac ``[parent.buf_operand; dst]:operand list`` >>
  abi_consequence_tac ``:operand`` `^abi_pre [dst]` `\v. ^abi_pre [dst]` >>
  ho_match_mp_tac (full_beta write_step_nonwriting) >>
  MATCH_ACCEPT_TAC (no_write_or_invoke_emit_rule `MLOAD`)
QED

Triviality write_step_abi_dynamic_loop:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  (!d s. ^abi_slot_step last (^abi_pre [d])
    (compile_abi_encode_to_buf d s info) (\v. ^abi_pre [d])) ==>
  ^abi_slot_step last (^abi_pre [dst])
    (compile_abi_encode_dyn_loop dst src info asz msz len) (\v. ^abi_pre [dst])
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 2 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  PURE_ONCE_REWRITE_TAC [abiEncoderTheory.compile_abi_encode_child_def] >>
  PURE_REWRITE_TAC [comp_ignore_bind_def, LET_THM] >> BETA_TAC >>
  abi_allocate_tac ``[dst]:operand list`` `i_buf` >>
  abi_store_tac ``[i_buf.buf_operand; dst]:operand list`` >>
  abi_allocate_tac ``[i_buf.buf_operand; dst]:operand list`` `dyn_buf` >>
  write_scalar_suffix_bind_tac `MUL` >>
  abi_store_tac ``[dyn_buf.buf_operand; i_buf.buf_operand; dst]:operand list`` >>
  ntac 5 write_no_write_bind_tac >>
  write_scalar_suffix_bind_tac `MLOAD` >> ntac 4 write_no_write_bind_tac >>
  write_scalar_suffix_bind_tac `MLOAD` >> write_no_write_bind_tac >>
  write_scalar_suffix_bind_tac `MUL` >> write_no_write_bind_tac >>
  abi_add_lit_tac ``[dyn_buf.buf_operand; i_buf.buf_operand; dst]:operand list`` `dst_data` >>
  abi_scalar_tac ``[dst_data; dyn_buf.buf_operand; i_buf.buf_operand; dst]:operand list`` `head_off` >>
  abi_add_offset_tac ``[dst_data; dyn_buf.buf_operand; i_buf.buf_operand; dst]:operand list`` `head_pos` >>
  abi_scalar_tac
    ``[head_pos; dst_data; dyn_buf.buf_operand; i_buf.buf_operand; dst]:operand list`` `dyn_off` >>
  abi_add_offset_tac
    ``[head_pos; dst_data; dyn_buf.buf_operand; i_buf.buf_operand; dst]:operand list`` `child_dst` >>
  abi_bind_tac ``:operand`` ``[head_pos; dyn_buf.buf_operand; i_buf.buf_operand; dst]:operand list`` >>
  conj_tac
  >- (abi_keep_tac ``:operand`` ``[child_dst]:operand list``
       ``[head_pos; dyn_buf.buf_operand; i_buf.buf_operand; dst]:operand list`` >>
      first_assum MATCH_ACCEPT_TAC) >>
  gen_tac >>
  abi_store_tac ``[head_pos; dyn_buf.buf_operand; i_buf.buf_operand; dst]:operand list`` >>
  write_no_write_bind_tac >>
  abi_store_tac ``[head_pos; dyn_buf.buf_operand; i_buf.buf_operand; dst]:operand list`` >>
  write_no_write_bind_tac >>
  abi_store_tac ``[head_pos; dyn_buf.buf_operand; i_buf.buf_operand; dst]:operand list`` >>
  ntac 2 write_no_write_bind_tac >>
  ntac 2 (write_scalar_suffix_bind_tac `MLOAD`) >>
  abi_consequence_tac ``:operand`` `^abi_pre [dst]` `\v. ^abi_pre [dst]` >>
  ho_match_mp_tac (full_beta write_step_nonwriting) >> prove_nonwrite_tac
QED

Triviality write_step_abi_complex:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  (!dp. EXISTS (\(_,_,_,d). d) (ei::rest) ==> ^abi_slot_step last (^abi_pre [dst; dp])
    (compile_abi_encode_complex_elems dst src (ei::rest) 0 0 dp) (\v. ^abi_pre [dst; dp])) /\
  (~EXISTS (\(_,_,_,d). d) (ei::rest) ==> ^abi_slot_step last (^abi_pre [dst; Lit 0w])
    (compile_abi_encode_complex_elems dst src (ei::rest) 0 0 (Lit 0w))
    (\v. ^abi_pre [dst; Lit 0w])) ==>
  ^abi_slot_step last (^abi_pre [dst])
    (compile_abi_encode_to_buf dst src (AbiComplex (ei::rest))) (\v. ^abi_pre [dst])
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 3 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  PURE_ONCE_REWRITE_TAC [abiEncoderTheory.compile_abi_encode_child_def] >>
  PURE_REWRITE_TAC [comp_ignore_bind_def, LET_THM] >> BETA_TAC >>
  IF_CASES_TAC
  >- (abi_allocate_tac ``[dst]:operand list`` `dyn_buf` >>
      abi_store_tac ``[dyn_buf.buf_operand; dst]:operand list`` >>
      abi_bind_tac ``:operand`` ``[dyn_buf.buf_operand; dst]:operand list`` >>
      conj_tac
      >- (abi_consequence_tac ``:operand`` `^abi_pre [dst; dyn_buf.buf_operand]`
            `\v. ^abi_pre [dst; dyn_buf.buf_operand]` >>
          FIRST_ASSUM guarded_write_step_tac) >>
      gen_tac >>
      abi_consequence_tac ``:operand`` `^abi_pre [dst]` `\v. ^abi_pre [dst]` >>
      ho_match_mp_tac (full_beta write_step_nonwriting) >>
      MATCH_ACCEPT_TAC (no_write_or_invoke_emit_rule `MLOAD`)) >>
  abi_bind_tac ``:operand`` ``[dst]:operand list`` >>
  conj_tac
  >- (abi_consequence_tac ``:operand`` `^abi_pre [dst; Lit 0w]` `\v. ^abi_pre [dst; Lit 0w]` >>
      qpat_assum `~EXISTS _ _ ==> _` MATCH_MP_TAC >> first_assum ACCEPT_TAC) >>
  gen_tac >> abi_return_tac ``[dst]:operand list``
QED

Triviality write_step_abi_complex_elems:
  ^abi_slot_step last (^abi_pre [dst; dp])
    (compile_abi_encode_complex_elems dst src rest (so + msz) (ho + asz) dp)
    (\v. ^abi_pre [dst; dp]) /\
  (!s. ^abi_slot_step last (^abi_pre [dst; dp])
    (compile_abi_encode_child dst s info dyn ho dp) (\v. ^abi_pre [dst; dp])) ==>
  ^abi_slot_step last (^abi_pre [dst; dp])
    (compile_abi_encode_complex_elems dst src ((info,asz,msz,dyn)::rest) so ho dp)
    (\v. ^abi_pre [dst; dp])
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) >>
  PURE_ONCE_REWRITE_TAC [abiEncoderTheory.compile_abi_encode_child_def] >>
  PURE_REWRITE_TAC [comp_ignore_bind_def] >> BETA_TAC >>
  write_no_write_bind_tac >>
  abi_bind_tac ``:operand`` ``[dst; dp]:operand list`` >>
  conj_tac >- first_assum MATCH_ACCEPT_TAC >>
  gen_tac >> first_assum ACCEPT_TAC
QED

Triviality write_step_abi_encode:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  (!dst src info dyn off dp. ^abi_slot_step last (^abi_pre [dst; dp])
    (compile_abi_encode_child dst src info dyn off dp) (\v. ^abi_pre [dst; dp])) /\
  (!dst src info. ^abi_slot_step last (^abi_pre [dst])
    (compile_abi_encode_to_buf dst src info) (\v. ^abi_pre [dst])) /\
  (!dst src elems so ho dp. ^abi_slot_step last (^abi_pre [dst; dp])
    (compile_abi_encode_complex_elems dst src elems so ho dp) (\v. ^abi_pre [dst; dp])) /\
  (!dst src info asz msz len. ^abi_slot_step last (^abi_pre [dst])
    (compile_abi_encode_dyn_loop dst src info asz msz len) (\v. ^abi_pre [dst]))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  ho_match_mp_tac abiEncoderTheory.compile_abi_encode_child_ind >>
  rpt conj_tac >>
  REPEAT (gen_tac ORELSE disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) >>
  FIRST [
    match_mp_tac (full_beta write_step_abi_child) >>
      conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
      gen_tac >> Cases_on `dyn` >> FIRST_ASSUM guarded_write_step_tac,
    match_mp_tac (full_beta write_step_abi_dynamic_array) >>
      conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
      gen_tac >> disch_tac >> FIRST_ASSUM guarded_write_step_tac,
    match_mp_tac (full_beta write_step_abi_dynamic_loop) >>
      conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
      rpt gen_tac >> FIRST_ASSUM (fn th => MATCH_MP_TAC th >> simp[]),
    abi_singleton_tac ``dst:operand`` >>
      match_mp_tac (full_beta write_step_abi_bytes) >> simp[],
    PURE_ONCE_REWRITE_TAC [abiEncoderTheory.compile_abi_encode_child_def] >>
      FIRST [
        abi_singleton_tac ``dst:operand`` >>
          MATCH_ACCEPT_TAC (full_beta write_step_abi_static),
        PURE_REWRITE_TAC [comp_ignore_bind_def] >> BETA_TAC >>
          abi_store_tac ``[dst]:operand list`` >> abi_return_tac ``[dst]:operand list``,
        abi_return_tac ``[dst]:operand list``,
        abi_return_tac ``[dst; dp]:operand list``],
    match_mp_tac (full_beta write_step_abi_complex) >>
      conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac
      >- (gen_tac >> disch_tac >>
          FIRST_ASSUM (fn th => MATCH_MP_TAC th >> simp[] >>
            qexists_tac `<|buf_operand := dp; buf_size := 32|>` >> simp[])) >>
      disch_tac >> qpat_assum `!ss hdyn. _ /\ _ /\ ~hdyn ==> _` MATCH_MP_TAC >> first_x_assum mp_tac >> simp[],
    match_mp_tac (full_beta write_step_abi_complex_elems) >>
      conj_tac >- (conj_tac >> first_assum MATCH_ACCEPT_TAC) >>
      gen_tac >> first_assum MATCH_ACCEPT_TAC]
QED

val abi_load = ``\opc. opc = CALLDATALOAD \/ opc = DLOAD \/ opc = MLOAD``;

Triviality no_write_abi_load:
  ^abi_load opc ==>
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke) (emit_op opc [src])
Proof
  BETA_TAC >>
  disch_then (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) >>
  simp (map no_write_or_invoke_emit_rule [`CALLDATALOAD`, `DLOAD`, `MLOAD`])
QED

val no_write_abi_basic_tac = FIRST [
  close_write_tac (simp (full_beta no_write_or_invoke_emit_void ::
    full_beta no_write_or_invoke_loop_primitives :: added_insts_return_every ::
    mk_inst_def :: mem_write_ops_def ::
    map no_write_or_invoke_emit_rule [`ADD`, `SUB`, `MUL`, `AND`, `OR`, `NOT`, `LT`, `GT`, `EQ`,
      `ISZERO`, `SIGNEXTEND`, `SHL`, `SHR`, `MLOAD`, `DLOAD`, `CALLDATALOAD`,
      `RETURNDATASIZE`, `EXTCODESIZE`, `XOR`])),
  prove_nonwrite_tac,
  close_write_tac (match_mp_tac (full_beta no_write_abi_load) >> first_assum ACCEPT_TAC),
  match_mp_tac (full_beta instruction_suffix_bind) >> conj_tac,
  (gen_tac >> BETA_TAC), IF_CASES_TAC];

Triviality no_write_abi_dec_addr:
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke) (compile_abi_dec_addr bop pos)
Proof
  BETA_TAC >> PURE_REWRITE_TAC [abiEncoderTheory.compile_abi_dec_addr_def] >>
  rpt no_write_abi_basic_tac
QED

Triviality no_write_abi_range_check:
  ^(inst [alpha |-> ``:unit``] instruction_suffix_step) (^no_write_or_invoke) (compile_abi_decode_range_check low high bound)
Proof
  BETA_TAC >> PURE_REWRITE_TAC [abiEncoderTheory.compile_abi_decode_range_check_def,
    comp_ignore_bind_def] >> BETA_TAC >> rpt no_write_abi_basic_tac
QED

Triviality no_write_abi_end_check:
  ^(inst [alpha |-> ``:unit``] instruction_suffix_step) (^no_write_or_invoke) (compile_abi_decode_end_check end_op hi)
Proof
  BETA_TAC >> PURE_REWRITE_TAC [abiEncoderTheory.compile_abi_decode_end_check_def, comp_ignore_bind_def] >>
  BETA_TAC >> rpt no_write_abi_basic_tac
QED

val no_write_abi_read_tac = FIRST [
  MATCH_ACCEPT_TAC (full_beta no_write_abi_dec_addr),
  MATCH_ACCEPT_TAC (full_beta no_write_abi_range_check),
  MATCH_ACCEPT_TAC (full_beta no_write_abi_end_check),
  no_write_abi_basic_tac];

Triviality no_write_abi_getelemptr:
  ^abi_load opc ==>
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke)
    (compile_getelemptr_abi src dyn off opc bop hi)
Proof
  BETA_TAC >> disch_tac >>
  PURE_REWRITE_TAC [abiEncoderTheory.compile_getelemptr_abi_def,
    abiEncoderTheory.compile_abi_decode_ptr_bound_def, comp_ignore_bind_def] >>
  BETA_TAC >> rpt no_write_abi_read_tac
QED

Triviality no_write_abi_dyn_elem_ptr:
  ^abi_load opc ==>
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke)
    (compile_abi_decode_dyn_elem_ptr opc bop elem src hi sz)
Proof
  BETA_TAC >> disch_tac >>
  PURE_REWRITE_TAC [abiEncoderTheory.compile_abi_decode_dyn_elem_ptr_def,
    abiEncoderTheory.compile_abi_decode_ptr_bound_def, comp_ignore_bind_def] >> BETA_TAC >>
  rpt no_write_abi_read_tac
QED

Triviality no_write_abi_clamp:
  ^(inst [alpha |-> ``:unit``] instruction_suffix_step) (^no_write_or_invoke) (compile_abi_clamp_basetype value clamp)
Proof
  BETA_TAC >> Cases_on `clamp` >>
  PURE_REWRITE_TAC [abiEncoderTheory.compile_abi_clamp_basetype_def,
    abiEncoderTheory.compile_abi_int_clamp_def, abiEncoderTheory.compile_abi_bytes_clamp_def,
    LET_THM] >> BETA_TAC >>
  rpt no_write_abi_read_tac
QED

fun no_write_abi_decode_tac extra =
  ho_match_mp_tac (full_beta write_step_nonwriting_bind) >> conj_tac
  >- rpt (FIRST (map (fn th => close_write_tac (match_mp_tac (full_beta th) >> first_assum ACCEPT_TAC) ORELSE
      MATCH_ACCEPT_TAC (full_beta th)) extra @ [no_write_abi_read_tac])) >>
  gen_tac >> BETA_TAC;

Triviality write_step_abi_dec_static:
  ^abi_load opc ==>
  ^(inst [alpha |-> ``:unit``] write_step) last (^abi_pre [dst])
    (compile_abi_decode_to_buf dst src opc bop hi (DecPrimWord clamp))
    (\u. ^abi_pre [dst])
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> disch_tac >>
  PURE_ONCE_REWRITE_TAC [abiEncoderTheory.compile_abi_decode_to_buf_def] >>
  PURE_REWRITE_TAC [abiEncoderTheory.compile_abi_decode_static_def, comp_ignore_bind_def] >>
  BETA_TAC >>
  no_write_abi_decode_tac [] >> no_write_abi_decode_tac [] >>
  no_write_abi_decode_tac [no_write_abi_clamp] >>
  abi_emit_tac ``[dst]:operand list``
QED

Triviality write_step_abi_decode_copy:
  MEM dst kept ==>
  ^(inst [alpha |-> ``:unit``] write_step) last (^abi_pre kept)
    (case opc of
       CALLDATALOAD => emit_void CALLDATACOPY [dst; src; len]
     | DLOAD => emit_void DLOADBYTES [dst; src; len]
     | _ => emit_void MCOPY [dst; src; len])
    (\u. ^abi_pre kept)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> disch_tac >>
  Cases_on `opc` >> PURE_REWRITE_TAC [TypeBase.case_def_of ``:opcode``] >>
  abi_emit_tac ``kept:operand list`` >> rpt gen_tac >> disch_then (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC
QED

val abi_decode_step = inst [alpha |-> ``:unit``] write_step;

Triviality write_step_abi_dec_bytes:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\ ^abi_load opc ==>
  ^abi_decode_step last (^abi_pre [dst])
    (compile_abi_decode_to_buf dst src opc bop hi (DecBytestring maxlen)) (\u. ^abi_pre [dst])
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 2 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  PURE_ONCE_REWRITE_TAC [abiEncoderTheory.compile_abi_decode_to_buf_def] >>
  PURE_REWRITE_TAC [comp_ignore_bind_def, LET_THM] >> BETA_TAC >>
  ntac 7 (no_write_abi_decode_tac []) >>
  IF_CASES_TAC
  >- (ntac 4 (no_write_abi_decode_tac []) >>
      abi_scalar_tac ``[dst]:operand list`` `data_sz` >>
      abi_add_offset_tac ``[dst]:operand list`` `last_word` >>
      abi_store_tac ``[last_word; dst]:operand list`` >>
      abi_consequence_tac ``:unit`` `^abi_pre [dst]` `\u. ^abi_pre [dst]` >>
      abi_emit_tac ``[dst]:operand list``) >>
  match_mp_tac (full_beta write_step_abi_decode_copy) >> simp[]
QED

Triviality write_step_abi_dec_array:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\ ^abi_load opc /\
  (!ip cnt. (dyn \/ dec_info_needs_clamp info) ==>
    ^abi_decode_step last (^abi_pre [dst; ip])
      (compile_abi_decode_dyn_loop dst src opc bop hi info asz msz ip cnt)
      (\u. ^abi_pre [dst; ip])) ==>
  ^abi_decode_step last (^abi_pre [dst])
    (compile_abi_decode_to_buf dst src opc bop hi (DecDynArray info asz msz dyn maxcount))
    (\u. ^abi_pre [dst])
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 3 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  PURE_ONCE_REWRITE_TAC [abiEncoderTheory.compile_abi_decode_to_buf_def] >>
  PURE_REWRITE_TAC [comp_ignore_bind_def, LET_THM] >> BETA_TAC >>
  ntac 8 (no_write_abi_decode_tac []) >>
  abi_store_tac ``[dst]:operand list`` >>
  IF_CASES_TAC
  >- (ntac 3 (no_write_abi_decode_tac []) >>
      abi_add_lit_tac ``[dst]:operand list`` `dst_data` >>
      abi_consequence_tac ``:unit`` `^abi_pre [dst_data; dst]`
        `\u. ^abi_pre [dst_data; dst]` >>
      match_mp_tac (full_beta write_step_abi_decode_copy) >> simp[]) >>
  abi_allocate_tac ``[dst]:operand list`` `i_buf` >>
  abi_store_tac ``[i_buf.buf_operand; dst]:operand list`` >>
  abi_consequence_tac ``:unit`` `^abi_pre [dst; i_buf.buf_operand]`
    `\u. ^abi_pre [dst; i_buf.buf_operand]` >>
  FIRST_ASSUM guarded_write_step_tac
QED

Triviality write_step_abi_dec_loop:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\ ^abi_load opc /\
  (!d s. ^abi_decode_step last (^abi_pre [d])
    (compile_abi_decode_to_buf d s opc bop hi info) (\u. ^abi_pre [d])) ==>
  ^abi_decode_step last (^abi_pre [dst; ip])
    (compile_abi_decode_dyn_loop dst src opc bop hi info asz msz ip cnt) (\u. ^abi_pre [dst; ip])
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 3 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  PURE_ONCE_REWRITE_TAC [abiEncoderTheory.compile_abi_decode_to_buf_def] >>
  PURE_REWRITE_TAC [comp_ignore_bind_def, LET_THM] >> BETA_TAC >>
  ntac 17 (no_write_abi_decode_tac [no_write_abi_dyn_elem_ptr]) >>
  abi_add_lit_tac ``[dst; ip]:operand list`` `dst_data` >>
  abi_scalar_tac ``[dst_data; dst; ip]:operand list`` `dst_off` >>
  abi_add_offset_tac ``[dst_data; dst; ip]:operand list`` `elem_dst` >>
  abi_bind_tac ``:unit`` ``[dst; ip]:operand list`` >>
  conj_tac >- (abi_keep_tac ``:unit`` ``[elem_dst]:operand list`` ``[dst; ip]:operand list`` >>
    first_assum MATCH_ACCEPT_TAC) >>
  gen_tac >> write_no_write_bind_tac >>
  abi_store_tac ``[dst; ip]:operand list`` >>
  ntac 2 write_no_write_bind_tac >>
  abi_return_tac ``[dst; ip]:operand list``
QED

Triviality write_step_abi_dec_elems:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\ ^abi_load opc /\
  (!d s. ^abi_decode_step last (^abi_pre [d])
    (compile_abi_decode_to_buf d s opc bop hi info) (\u. ^abi_pre [d])) /\
  ^abi_decode_step last (^abi_pre [dst])
    (compile_abi_decode_complex_elems dst src opc bop hi rest (ao + asz) (vo + msz))
    (\u. ^abi_pre [dst]) ==>
  ^abi_decode_step last (^abi_pre [dst])
    (compile_abi_decode_complex_elems dst src opc bop hi ((info,asz,msz)::rest) ao vo)
    (\u. ^abi_pre [dst])
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 4 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  PURE_ONCE_REWRITE_TAC [abiEncoderTheory.compile_abi_decode_to_buf_def] >>
  PURE_REWRITE_TAC [comp_ignore_bind_def, LET_THM] >> BETA_TAC >>
  no_write_abi_decode_tac [no_write_abi_getelemptr] >>
  abi_add_lit_tac ``[dst]:operand list`` `elem_dst` >>
  abi_bind_tac ``:unit`` ``[dst]:operand list`` >>
  conj_tac
  >- (abi_keep_tac ``:unit`` ``[elem_dst]:operand list`` ``[dst]:operand list`` >>
      first_assum MATCH_ACCEPT_TAC) >>
  gen_tac >> first_assum ACCEPT_TAC
QED

fun abi_decode_ih_tac th =
  FIRST [MATCH_MP_TAC th,
    MATCH_MP_TAC (CONV_RULE (STRIP_QUANT_CONV (REWR_CONV AND_IMP_INTRO)) th)];

Triviality write_step_abi_decode:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  (!dst src opc bop hi info. ^abi_load opc ==> ^abi_decode_step last (^abi_pre [dst])
    (compile_abi_decode_to_buf dst src opc bop hi info) (\u. ^abi_pre [dst])) /\
  (!dst src opc bop hi elems ao vo. ^abi_load opc ==> ^abi_decode_step last (^abi_pre [dst])
    (compile_abi_decode_complex_elems dst src opc bop hi elems ao vo) (\u. ^abi_pre [dst])) /\
  (!dst src opc bop hi info asz msz ip cnt. ^abi_load opc ==> ^abi_decode_step last (^abi_pre [dst; ip])
    (compile_abi_decode_dyn_loop dst src opc bop hi info asz msz ip cnt) (\u. ^abi_pre [dst; ip]))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) >>
  ho_match_mp_tac abiEncoderTheory.compile_abi_decode_to_buf_ind >>
  rpt conj_tac >>
  REPEAT (gen_tac ORELSE disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) >>
  FIRST [
    match_mp_tac (full_beta write_step_abi_dec_static) >> first_assum ACCEPT_TAC,
    match_mp_tac (full_beta write_step_abi_dec_bytes) >>
      conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
      first_assum ACCEPT_TAC,
    match_mp_tac (full_beta write_step_abi_dec_array) >>
      conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >- first_assum ACCEPT_TAC >>
      rpt gen_tac >> disch_tac >>
      FIRST_ASSUM (fn th => abi_decode_ih_tac th >>
        RULE_ASSUM_TAC (REWRITE_RULE [DE_MORGAN_THM, NOT_CLAUSES]) >> simp[] >>
        qexists_tac `<|buf_operand := ip; buf_size := 32|>` >> simp[]),
    match_mp_tac (full_beta write_step_abi_dec_loop) >>
      conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >- first_assum ACCEPT_TAC >> rpt gen_tac >>
      FIRST_ASSUM (fn th => abi_decode_ih_tac th >> simp[]),
    match_mp_tac (full_beta write_step_abi_dec_elems) >>
      conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >- (rpt gen_tac >> FIRST_ASSUM (fn th => abi_decode_ih_tac th >> simp[])) >>
      FIRST_ASSUM (fn th => abi_decode_ih_tac th >> simp[]),
    PURE_ONCE_REWRITE_TAC [abiEncoderTheory.compile_abi_decode_to_buf_def] >>
    PURE_REWRITE_TAC [LET_THM, comp_ignore_bind_def] >> BETA_TAC >>
    (abi_return_tac ``[dst]:operand list`` ORELSE
     (IF_CASES_TAC
      >- FIRST_ASSUM (fn th => close_write_tac (abi_decode_ih_tac th >> simp[])) >>
      ntac 2 (no_write_abi_decode_tac []) >>
      FIRST_ASSUM (fn th => close_write_tac (abi_decode_ih_tac th >> simp[]))))]
QED

fun abi_base_step_tac ty kept =
  match_mp_tac (PURE_REWRITE_RULE [combinTheory.K_THM, AND_CLAUSES]
    (full_beta (Q.INST [
      `pre` |-> `^abi_pre ^kept`,
      `invariant` |-> `^write_base_invariant P first last func ce reserved`,
      `provides` |-> `K (K T)`,
      `frame` |-> `\issued. ^abi_frame P func ^kept issued`]
      (INST_TYPE [alpha |-> ty] write_step_keep_precondition)))) >>
  conj_tac >| [ALL_TAC,
    conj_tac >- (rpt gen_tac >> disch_then (ACCEPT_TAC o CONJUNCT2)) >>
    abi_frame_mono_tac CONJUNCT1 I] >>
  ho_match_mp_tac (full_beta (Q.INST [
    `pre'` |-> `^write_base_invariant P first last func ce reserved`,
    `post'` |-> `\v. ^write_base_invariant P first last func ce reserved`]
    (INST_TYPE [alpha |-> ty] write_step_consequence))) >>
  conj_tac >- (rpt gen_tac >> disch_then (ACCEPT_TAC o CONJUNCT1)) >>
  conj_tac >| [ALL_TAC, rpt gen_tac >> disch_then ACCEPT_TAC];

fun abi_unwrap_tac kept =
  abi_bind_tac ``:operand`` kept >> conj_tac
  >- (abi_base_step_tac ``:operand`` kept >> match_mp_tac (full_beta write_step_unwrap_value) >> simp[]) >>
  gen_tac;

Triviality write_step_abi_encode_rows:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  !rows dst cursor off. ^abi_decode_step last (^abi_pre [dst; cursor])
    (compile_abi_encode_value_rows cenv dst cursor off rows) (\u. ^abi_pre [dst; cursor])
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >> Induct
  >- (rpt gen_tac >> PURE_ONCE_REWRITE_TAC [exprLoweringTheory.compile_abi_encode_value_rows_def] >>
      abi_return_tac ``[dst; cursor]:operand list``) >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >>
  PURE_ONCE_REWRITE_TAC [exprLoweringTheory.compile_abi_encode_value_rows_def] >>
  PURE_REWRITE_TAC [comp_ignore_bind_def, LET_THM] >> BETA_TAC >>
  abi_add_lit_tac ``[dst; cursor]:operand list`` `head_ptr` >>
  abi_bind_tac ``:unit`` ``[dst; cursor]:operand list`` >>
  conj_tac >| [ALL_TAC, gen_tac >> FIRST_ASSUM MATCH_ACCEPT_TAC] >>
  IF_CASES_TAC
  >- (abi_scalar_tac ``[head_ptr; dst; cursor]:operand list`` `tail_off` >>
      abi_add_offset_tac ``[head_ptr; dst; cursor]:operand list`` `tail_ptr` >>
      abi_unwrap_tac ``[tail_ptr; head_ptr; dst; cursor]:operand list`` >>
      abi_bind_tac ``:operand`` ``[head_ptr; dst; cursor]:operand list`` >>
      conj_tac
      >- (abi_keep_tac ``:operand`` ``[tail_ptr]:operand list`` ``[head_ptr; dst; cursor]:operand list`` >>
          match_mp_tac (full_beta (DISCH_ALL (SPEC_ALL (cj 2 (UNDISCH write_step_abi_encode))))) >> simp[]) >>
      gen_tac >>
      abi_store_tac ``[head_ptr; dst; cursor]:operand list`` >>
      write_no_write_bind_tac >>
      abi_consequence_tac ``:unit`` `^abi_pre [head_ptr; dst; cursor]`
        `\u. ^abi_pre [head_ptr; dst; cursor]` >>
      abi_emit_tac ``[head_ptr; dst; cursor]:operand list``) >>
  abi_unwrap_tac ``[head_ptr; dst; cursor]:operand list`` >>
  abi_keep_tac ``:unit`` ``[head_ptr]:operand list`` ``[dst; cursor]:operand list`` >>
  abi_consequence_tac ``:unit`` `^write_at P first last func ce reserved head_ptr`
    `\u. ^write_at P first last func ce reserved head_ptr` >>
  match_mp_tac (full_beta write_step_store_memory) >> simp[]
QED

Triviality write_step_abi_encode_values:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^abi_slot_step last (^abi_pre [dst])
    (compile_abi_encode_values_to_buf cenv dst rows) (\v. ^abi_pre [dst])
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [exprLoweringTheory.compile_abi_encode_values_to_buf_def,
    comp_ignore_bind_def, LET_THM] >> BETA_TAC >>
  abi_allocate_tac ``[dst]:operand list`` `cursor` >>
  abi_store_tac ``[cursor.buf_operand; dst]:operand list`` >>
  abi_bind_tac ``:unit`` ``[cursor.buf_operand; dst]:operand list`` >>
  conj_tac
  >- (abi_consequence_tac ``:unit`` `^abi_pre [dst; cursor.buf_operand]`
        `\u. ^abi_pre [dst; cursor.buf_operand]` >>
      match_mp_tac (full_beta (DISCH_ALL (SPEC_ALL (UNDISCH write_step_abi_encode_rows)))) >> simp[]) >>
  gen_tac >>
  abi_consequence_tac ``:operand`` `^abi_pre [dst]` `\v. ^abi_pre [dst]` >>
  ho_match_mp_tac (full_beta write_step_nonwriting) >> prove_nonwrite_tac
QED

Triviality write_step_abi_encode_payload:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^abi_slot_step last (^abi_pre [dst])
    (compile_abi_encode_payload cenv single vals tys dst) (\v. ^abi_pre [dst])
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [exprLoweringTheory.compile_abi_encode_payload_def, comp_ignore_bind_def] >>
  BETA_TAC >> IF_CASES_TAC
  >- (abi_unwrap_tac ``[dst]:operand list`` >>
      IF_CASES_TAC
      >- (abi_store_tac ``[dst]:operand list`` >> abi_return_tac ``[dst]:operand list``) >>
      match_mp_tac (full_beta (DISCH_ALL (SPEC_ALL (cj 2 (UNDISCH write_step_abi_encode))))) >> simp[]) >>
  match_mp_tac (full_beta write_step_abi_encode_values) >> simp[]
QED

val write_step_abi_to_buf = full_beta (DISCH_ALL (SPEC_ALL (cj 2 (UNDISCH write_step_abi_encode))));
val write_step_abi_from_buf = full_beta (CONV_RULE (REWR_CONV AND_IMP_INTRO)
  (DISCH_ALL (SPEC_ALL (cj 1 (UNDISCH write_step_abi_decode)))));

fun abi_base_tac ty =
  abi_consequence_tac ty `^abi_pre []` `\v. ^abi_pre []`;

Triviality write_step_lower_abi_decode:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^abi_slot_step last (^write_base_invariant P first last func ce reserved)
    (lower_abi_decode data info minsz maxsz outsz)
    (\v. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  abi_base_tac ``:operand`` >>
  PURE_REWRITE_TAC [builtinAbiTheory.lower_abi_decode_def, comp_ignore_bind_def,
    comp_bind_assoc] >> BETA_TAC >>
  PURE_REWRITE_TAC [fragFuelTheory.comp_bind_return] >> BETA_TAC >>
  ntac 4 (no_write_abi_decode_tac []) >>
  abi_allocate_tac ``[]:operand list`` `buf` >>
  abi_bind_tac ``:unit`` ``[buf.buf_operand]:operand list`` >>
  conj_tac
  >- (abi_consequence_tac ``:unit`` `^abi_pre [buf.buf_operand]` `\u. ^abi_pre [buf.buf_operand]` >>
      match_mp_tac write_step_abi_from_buf >> simp[]) >>
  gen_tac >>
  abi_consequence_tac ``:operand`` `^abi_pre []` `\v. ^abi_pre []` >>
  abi_return_tac ``[]:operand list``
QED

Triviality write_step_lower_abi_encode:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  (!dst. ^abi_slot_step last (^abi_pre [dst]) (encode dst) (\v. ^abi_pre [dst])) ==>
  ^abi_slot_step last (^write_base_invariant P first last func ce reserved)
    (lower_abi_encode mid maxlen encode)
    (\v. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 2 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  abi_base_tac ``:operand`` >>
  Cases_on `mid` >>
  PURE_REWRITE_TAC [builtinAbiTheory.lower_abi_encode_def, TypeBase.case_def_of ``:'a option``,
    LET_THM, comp_ignore_bind_def, comp_bind_assoc] >> BETA_TAC >>
  PURE_REWRITE_TAC [fragFuelTheory.comp_bind_return] >> BETA_TAC >>
  abi_allocate_tac ``[]:operand list`` `buf` >>
  TRY (abi_bind_tac ``:unit`` ``[buf.buf_operand]:operand list`` >> conj_tac
    >- (abi_consequence_tac ``:unit`` `^abi_pre [buf.buf_operand]` `\u. ^abi_pre [buf.buf_operand]` >>
        abi_add_lit_tac ``[buf.buf_operand]:operand list`` `mid_ptr` >>
        abi_consequence_tac ``:unit`` `^abi_pre [mid_ptr; buf.buf_operand]`
          `\u. ^abi_pre [mid_ptr; buf.buf_operand]` >>
        abi_emit_tac ``[mid_ptr; buf.buf_operand]:operand list``) >>
    gen_tac) >>
  abi_add_lit_tac ``[buf.buf_operand]:operand list`` `data_ptr` >>
  (abi_bind_tac ``:operand`` ``[buf.buf_operand]:operand list`` >>
  conj_tac
  >- (abi_keep_tac ``:operand`` ``[data_ptr]:operand list`` ``[buf.buf_operand]:operand list`` >>
      first_assum MATCH_ACCEPT_TAC) >>
  gen_tac >>
  abi_bind_tac ``:unit`` ``[buf.buf_operand]:operand list`` >>
  conj_tac
  >- (PURE_REWRITE_TAC [DECIDE ``~(0:num > 0) /\ 4 > 0``, COND_CLAUSES] >>
      TRY write_no_write_bind_tac >> abi_emit_tac ``[buf.buf_operand]:operand list``) >>
  gen_tac >>
  abi_consequence_tac ``:operand`` `^abi_pre []` `\v. ^abi_pre []` >>
  abi_return_tac ``[]:operand list``)
QED

Triviality no_write_external_return_unlock:
  ^(inst [alpha |-> ``:unit``] instruction_suffix_step) (^no_write_or_invoke)
    (if nr then compile_nonreentrant_unlock key transient view else return ())
Proof
  BETA_TAC >>
  PURE_REWRITE_TAC [compile_nonreentrant_unlock_def] >>
  rpt no_write_abi_read_tac
QED

Triviality write_step_external_return:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^abi_decode_step last (^write_base_invariant P first last func ce reserved)
    (compile_external_return ret prim raw info n nr key transient view)
    (\u. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  abi_base_tac ``:unit`` >>
  PURE_REWRITE_TAC [stmtLoweringTheory.compile_external_return_def,
    comp_ignore_bind_def] >> BETA_TAC >>
  no_write_abi_decode_tac [no_write_external_return_unlock] >>
  Cases_on `ret` >> PURE_REWRITE_TAC [optionTheory.option_case_def] >> BETA_TAC
  >- (ho_match_mp_tac (full_beta write_step_nonwriting) >> prove_nonwrite_tac) >>
  IF_CASES_TAC
  >- (write_scalar_suffix_bind_tac `MLOAD` >> write_no_write_bind_tac >>
      ho_match_mp_tac (full_beta write_step_nonwriting) >> prove_nonwrite_tac) >>
  IF_CASES_TAC >>
  (PURE_REWRITE_TAC [comp_bind_assoc] >> BETA_TAC >>
   PURE_REWRITE_TAC [fragFuelTheory.comp_bind_return] >> BETA_TAC >>
   abi_allocate_tac ``[]:operand list`` `buf`)
  >- (abi_store_tac ``[buf.buf_operand]:operand list`` >>
      abi_consequence_tac ``:unit`` `^abi_pre []` `\u. ^abi_pre []` >>
      ho_match_mp_tac (full_beta write_step_nonwriting) >> prove_nonwrite_tac) >>
  abi_bind_tac ``:operand`` ``[buf.buf_operand]:operand list`` >>
  conj_tac >- (match_mp_tac write_step_abi_to_buf >> simp[]) >>
  gen_tac >>
  abi_consequence_tac ``:unit`` `^abi_pre []` `\u. ^abi_pre []` >>
  ho_match_mp_tac (full_beta write_step_nonwriting) >> prove_nonwrite_tac
QED

Triviality no_write_ext_return_bound:
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke) (compile_return_value_decode minsz maxsz)
Proof
  BETA_TAC >>
  PURE_REWRITE_TAC [exprLoweringTheory.compile_return_value_decode_def,
    builtinSimpleTheory.compile_select_def, comp_ignore_bind_def, LET_THM] >>
  BETA_TAC >> rpt no_write_abi_read_tac
QED

Triviality no_write_extcodesize_check:
  ^(inst [alpha |-> ``:unit``] instruction_suffix_step) (^no_write_or_invoke) (compile_extcodesize_check addr)
Proof
  BETA_TAC >>
  PURE_REWRITE_TAC [exprLoweringTheory.compile_extcodesize_check_def] >>
  rpt no_write_abi_read_tac
QED

Triviality write_step_default_return:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^abi_slot_step last (^abi_pre [dst])
    (compile_default_return_path cenv rt sty buf dst defval addr skip minsz maxsz info)
    (\v. ^abi_pre [dst])
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [exprLoweringTheory.compile_default_return_path_def, comp_ignore_bind_def] >>
  BETA_TAC >>
  write_scalar_suffix_bind_tac `RETURNDATASIZE` >> ntac 6 write_no_write_bind_tac >>
  abi_bind_tac ``:unit`` ``[dst]:operand list`` >>
  conj_tac
  >- (abi_consequence_tac ``:unit`` `^write_at P first last func ce reserved dst`
        `\u. ^write_at P first last func ce reserved dst` >>
      match_mp_tac (full_beta write_step_store_memory) >> simp[]) >>
  gen_tac >>
  no_write_abi_decode_tac [no_write_extcodesize_check] >>
  ntac 2 write_no_write_bind_tac >>
  no_write_abi_decode_tac [no_write_ext_return_bound] >>
  write_no_write_bind_tac >>
  abi_bind_tac ``:unit`` ``[dst]:operand list`` >>
  conj_tac >- (match_mp_tac write_step_abi_from_buf >> simp[]) >>
  gen_tac >> ntac 2 write_no_write_bind_tac >>
  abi_return_tac ``[dst]:operand list``
QED

Triviality write_step_abi_emit_op:
  opc <> INVOKE /\
  (!id out ws v. mem_write_ops (mk_inst id opc operands [out]) = SOME ws /\
                 ws.iao_ofst = Var v ==> MEM (Var v) kept) ==>
  ^abi_slot_step last (^abi_pre kept) (emit_op opc operands) (\v. ^abi_pre kept)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  ho_match_mp_tac (full_beta (Q.INST [
    `frame` |-> `\issued. ^abi_frame P func kept issued`] write_step_emit_op_frame)) >>
  simp[EVERY_MEM] >> rpt gen_tac >>
  disch_then (funpow 2 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  `MEM (Var v) kept` by metis_tac[] >>
  first_x_assum (qspec_then `Var v` mp_tac) >> simp[]
QED

Triviality write_step_dynamic_alloc:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^abi_slot_step last (^write_base_invariant P first last func ce reserved)
    (compile_alloc_dynamic nbytes) (\p. ^write_at P first last func ce reserved p)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [compile_alloc_dynamic_def] >>
  conj_tac >- simp[ci_mono_emit_op] >>
  map_every qx_gen_tac [`roots`, `st`, `result`, `next`] >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) >>
  qpat_assum `_ /\ SND roots SUBSET FST roots /\ _`
    (assume_tac o CONJUNCT1) >>
  drule added_insts_emit_op >> strip_tac >>
  rename1 `result = Var v` >> qpat_x_assum `result = Var v` SUBST_ALL_TAC >>
  qabbrev_tac `alloc = mk_inst st.cs_next_id DALLOCA [nbytes:operand] [v]` >>
  mp_tac (full_beta (Q.INST [
    `before_emit` |-> `st`, `after_emit` |-> `next`,
    `issued` |-> `FST (roots:string set # string set)`,
    `opc` |-> `DALLOCA`, `operands` |-> `[nbytes:operand]`, `v` |-> `v:string`]
    write_root_invariant_added_alloca)) >>
  impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >> simp[Abbr `alloc`]) >>
  disch_then (funpow 2 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  qexists_tac `(v INSERT FST roots,SND roots)` >>
  conj_tac >- simp[SUBSET_DEF, IN_INTER] >>
  conj_tac
  >- (match_mp_tac (full_beta (Q.INST [`before_emit` |-> `st`] value_only_write_append)) >>
      ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
      asm_simp_tac (srw_ss()) [Abbr `alloc`, mk_inst_def, mem_write_ops_def, SUBSET_DEF]) >>
  PURE_REWRITE_TAC [pairTheory.FST, pairTheory.SND] >>
  conj_tac >- simp[] >>
  `ci_mono first st /\ ci_mono next last /\ fn_has_code first last func` by
    (qpat_assum `ci_mono first st /\ _` (strip_assume_tac o BETA_RULE) >> simp[]) >>
  `MEM alloc (fn_insts func)` by
    (irule added_insts_function_member >> qexistsl_tac [`st`, `next`] >>
     fs[ci_mono_def] >> metis_tac[fn_has_code_split, cs_extends_trans]) >>
  `MEM alloc (added_insts st last)` by
    (mp_tac (Q.INST [`a` |-> `st`, `b` |-> `next`, `c` |-> `last`]
       added_insts_append) >> fs[ci_mono_def]) >>
  `v NOTIN FST roots` by
    (spose_not_then assume_tac >>
     qpat_assum `ci_mono first st /\ _` (strip_assume_tac o BETA_RULE) >>
     `reserved v alloc` by
       (first_assum irule >> simp[Abbr `alloc`, mk_inst_def]) >>
     qpat_assum `!w inst. reserved w inst ==> _`
       (qspecl_then [`v`, `alloc`] mp_tac) >>
     asm_simp_tac (srw_ss()) [Abbr `alloc`, mk_inst_def]) >>
  `v IN ptr_roots P func` by
    (simp[ptr_roots_def, alloca_roots_def] >> disj1_tac >> disj2_tac >>
     qexists_tac `alloc` >> simp[Abbr `alloc`, mk_inst_def, inst_output_def]) >>
  `v IN pointer_derived_vars func {v}` by
    (mp_tac (Q.INST [`roots` |-> `{v}`, `fn` |-> `func`] pointer_derived_vars_roots) >>
     simp[SUBSET_DEF]) >>
  qpat_assum `_ /\ SND roots SUBSET FST roots /\ _` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  qx_gen_tac `w` >> PURE_REWRITE_TAC [venomStateTheory.operand_11] >>
  disch_then (SUBST1_TAC o SYM) >>
  qx_gen_tac `r` >> disch_tac >> spose_not_then assume_tac >>
  `r IN alloca_roots func` by
    (qpat_assum `SND roots SUBSET alloca_roots func`
       (match_mp_tac o REWRITE_RULE [SUBSET_DEF]) >>
     first_assum ACCEPT_TAC) >>
  `r IN ptr_roots P func` by simp[ptr_roots_def] >>
  `r = v` by
    (qpat_assum `inline_ptr_single_root P func (Var v)`
       (qspecl_then [`r`, `v`] mp_tac o SIMP_RULE (srw_ss()) [inline_ptr_single_root_def]) >>
     asm_rewrite_tac[]) >>
  qpat_x_assum `r = v` SUBST_ALL_TAC >>
  qpat_assum `SND roots SUBSET FST roots`
    (qspec_then `v` mp_tac o REWRITE_RULE [SUBSET_DEF]) >>
  asm_rewrite_tac[]
QED

Triviality write_step_stage_extend_source:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^abi_slot_step last (^write_base_invariant P first last func ce reserved)
    (stage_extend_source cenv src src_ty elem_ty)
    (\p. ^write_at P first last func ce reserved p)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  abi_consequence_tac ``:operand`` `^abi_pre []` `\p. ^abi_pre [p]` >>
  PURE_REWRITE_TAC [stmtLoweringTheory.stage_extend_source_def, LET_THM,
    comp_ignore_bind_def] >> BETA_TAC >>
  write_scalar_suffix_bind_tac `MLOAD` >> write_scalar_suffix_bind_tac `MUL` >>
  write_no_write_bind_tac >>
  write_bind_tac ``:operand`` `\p. ^abi_pre [p]` >> conj_tac
  >- (abi_consequence_tac ``:operand`` `^write_base_invariant P first last func ce reserved`
        `\p. ^write_at P first last func ce reserved p` >>
      match_mp_tac (full_beta write_step_dynamic_alloc) >> simp[]) >>
  qx_gen_tac `scratch` >>
  abi_bind_tac ``:unit`` ``[scratch]:operand list`` >>
  conj_tac
  >- (IF_CASES_TAC
      >- (PURE_REWRITE_TAC [compile_copy_memory_dynamic_def] >>
          abi_emit_tac ``[scratch]:operand list``) >>
      PURE_REWRITE_TAC [comp_ignore_bind_def, LET_THM] >> BETA_TAC >>
      write_scalar_suffix_bind_tac `MLOAD` >>
      abi_store_tac ``[scratch]:operand list`` >>
      write_no_write_bind_tac >>
      abi_add_lit_tac ``[scratch]:operand list`` `dst_data` >>
      no_write_abi_decode_tac [no_write_begin_slot_loop] >>
      write_scalar_suffix_bind_tac `MUL` >>
      abi_scalar_tac ``[dst_data; scratch]:operand list`` `dst_ofs` >>
      write_no_write_bind_tac >>
      abi_add_offset_tac ``[dst_data; scratch]:operand list`` `dst_elem` >>
      abi_bind_tac ``:unit`` ``[scratch]:operand list`` >>
      conj_tac
      >- (abi_keep_tac ``:unit`` ``[dst_elem]:operand list`` ``[scratch]:operand list`` >>
          abi_consequence_tac ``:unit`` `^write_at P first last func ce reserved dst_elem`
            `\u. ^write_at P first last func ce reserved dst_elem` >>
          match_mp_tac (cj 1 (UNDISCH (full_beta write_step_typed_memory)) |> DISCH_ALL) >>
          simp[]) >>
      gen_tac >> ho_match_mp_tac (full_beta write_step_nonwriting) >>
      MATCH_ACCEPT_TAC (full_beta no_write_end_slot_loop)) >>
  gen_tac >>
  ho_match_mp_tac (full_beta write_step_return_post) >> SIMP_TAC bool_ss []
QED

Triviality write_step_extend_elements:
  fn_ptr_ok P func ==>
  ^abi_decode_step last (^abi_pre [dst_start; dst])
    (case loc of
       LocStorage => compile_copy_elements_to_slots cenv src dst_start elem_ty src_len F
     | LocTransient => compile_copy_elements_to_slots cenv src dst_start elem_ty src_len T
     | LocMemory =>
         do bytes <- emit_op MUL [src_len; Lit (n2w elem_size)];
            compile_copy_memory_dynamic dst_start src bytes
         od
     | LocCode =>
         do words <- emit_op MUL [src_len; Lit (n2w (elem_size DIV 32))];
            compile_word_copy_loop_base src dst_start words LocMemory LocCode
              cenv.ce_is_ctor cenv.ce_imm_alloca;
            return ()
         od
     | LocCalldata => emit_void INVALID [])
    (\u. ^abi_pre [dst])
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  abi_consequence_tac ``:unit`` `^abi_pre [dst_start; dst]` `\u. ^abi_pre [dst_start; dst]` >>
  Cases_on `loc` >>
  PURE_REWRITE_TAC [TypeBase.case_def_of ``:data_location``,
    comp_ignore_bind_def, compile_copy_memory_dynamic_def] >> BETA_TAC
  >- (write_scalar_suffix_bind_tac `MUL` >> abi_emit_tac ``[dst_start; dst]:operand list``)
  >~ [`compile_copy_elements_to_slots _ _ _ _ _ _`]
  >- (ho_match_mp_tac (full_beta write_step_nonwriting) >>
      MATCH_ACCEPT_TAC (cj 3 (full_beta no_write_store_slots)))
  >~ [`compile_copy_elements_to_slots _ _ _ _ _ _`]
  >- (ho_match_mp_tac (full_beta write_step_nonwriting) >>
      MATCH_ACCEPT_TAC (cj 3 (full_beta no_write_store_slots)))
  >~ [`emit_void INVALID _`]
  >- abi_emit_tac ``[dst_start; dst]:operand list`` >>
  write_scalar_suffix_bind_tac `MUL` >>
  abi_bind_tac ``:string`` ``[dst_start; dst]:operand list`` >>
  conj_tac
  >- (abi_keep_tac ``:string`` ``[dst_start]:operand list`` ``[dst]:operand list`` >>
      abi_consequence_tac ``:string`` `^write_at P first last func ce reserved dst_start`
        `\v. ^write_at P first last func ce reserved dst_start` >>
      match_mp_tac (full_beta write_step_word_copy_to_code) >> first_assum ACCEPT_TAC) >>
  gen_tac >> abi_return_tac ``[dst_start; dst]:operand list``
QED

Triviality write_step_external_call_kwargs:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^abi_slot_step last (^write_base_invariant P first last func ce reserved)
    (compile_external_call_kwargs cenv addr vals tys argbytes mid retbytes minret
      retmem static value gas skip deflt defop rt dty info)
    (\v. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  abi_base_tac ``:operand`` >>
  PURE_REWRITE_TAC [exprLoweringTheory.compile_external_call_kwargs_def,
    LET_THM, comp_ignore_bind_def, comp_bind_assoc] >> BETA_TAC >>
  abi_allocate_tac ``[]:operand list`` `buf` >>
  abi_store_tac ``[buf.buf_operand]:operand list`` >>
  abi_bind_tac ``:operand`` ``[buf.buf_operand]:operand list`` >>
  conj_tac
  >- (IF_CASES_TAC >- abi_return_tac ``[buf.buf_operand]:operand list`` >>
      abi_add_lit_tac ``[buf.buf_operand]:operand list`` `arg_dst` >>
      abi_bind_tac ``:operand`` ``[buf.buf_operand]:operand list`` >>
      conj_tac
      >- (abi_keep_tac ``:operand`` ``[arg_dst]:operand list``
            ``[buf.buf_operand]:operand list`` >>
          match_mp_tac (full_beta write_step_abi_encode_values) >> simp[]) >>
      gen_tac >> ho_match_mp_tac (full_beta write_step_nonwriting) >> prove_nonwrite_tac) >>
  gen_tac >> write_no_write_bind_tac >>
  no_write_abi_decode_tac [no_write_extcodesize_check] >>
  abi_bind_tac ``:operand`` ``[buf.buf_operand]:operand list`` >>
  conj_tac
  >- (IF_CASES_TAC >>
      match_mp_tac (full_beta write_step_abi_emit_op) >> simp[mk_inst_def, mem_write_ops_def]) >>
  gen_tac >> ntac 4 write_no_write_bind_tac >>
  write_scalar_suffix_bind_tac `RETURNDATASIZE` >>
  abi_allocate_tac ``[buf.buf_operand]:operand list`` `failure` >>
  PURE_REWRITE_TAC [comp_bind_assoc] >> BETA_TAC >>
  abi_store_tac ``[failure.buf_operand; buf.buf_operand]:operand list`` >>
  ntac 2 write_no_write_bind_tac >>
  abi_consequence_tac ``:operand`` `^abi_pre [buf.buf_operand]` `\v. ^abi_pre []` >>
  IF_CASES_TAC
  >- (abi_consequence_tac ``:operand`` `^abi_pre [buf.buf_operand]` `\v. ^abi_pre [buf.buf_operand]` >>
      abi_return_tac ``[buf.buf_operand]:operand list``) >>
  (IF_CASES_TAC >>
   abi_allocate_tac ``[buf.buf_operand]:operand list`` `result`)
  >- (abi_consequence_tac ``:operand`` `^abi_pre [result.buf_operand]`
        `\v. ^abi_pre [result.buf_operand]` >>
      match_mp_tac (full_beta write_step_default_return) >> simp[]) >>
  no_write_abi_decode_tac [no_write_ext_return_bound] >>
  write_no_write_bind_tac >>
  abi_bind_tac ``:unit`` ``[result.buf_operand]:operand list`` >>
  conj_tac
  >- (abi_consequence_tac ``:unit`` `^abi_pre [result.buf_operand]` `\u. ^abi_pre [result.buf_operand]` >>
      match_mp_tac write_step_abi_from_buf >> simp[]) >>
  gen_tac >>
  abi_consequence_tac ``:operand`` `^abi_pre []` `\v. ^abi_pre []` >>
  abi_return_tac ``[]:operand list``
QED

Triviality write_step_extend_array:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  fn_ptr_ok P func ==>
  ^abi_decode_step last (^write_at P first last func ce reserved dst)
    (compile_extend_array cenv dst loc elem_ty cap src_ty src_vv)
    (\u. ^write_at P first last func ce reserved dst)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  abi_consequence_tac ``:unit`` `^abi_pre [dst]` `\u. ^abi_pre [dst]` >>
  PURE_REWRITE_TAC [stmtLoweringTheory.compile_extend_array_def, LET_THM,
    comp_ignore_bind_def] >> BETA_TAC >>
  abi_unwrap_tac ``[dst]:operand list`` >>
  abi_bind_tac ``:operand`` ``[dst]:operand list`` >>
  conj_tac
  >- (abi_base_step_tac ``:operand`` ``[dst]:operand list`` >>
      abi_consequence_tac ``:operand`` `^write_base_invariant P first last func ce reserved`
        `\p. ^write_at P first last func ce reserved p` >>
      match_mp_tac (full_beta write_step_stage_extend_source) >> simp[]) >>
  gen_tac >> no_write_abi_decode_tac [no_write_ptr_load] >>
  ntac 5 (no_write_abi_decode_tac []) >>
  abi_add_lit_tac ``[dst]:operand list`` `dst_data` >>
  abi_scalar_tac ``[dst_data; dst]:operand list`` `dst_ofs` >>
  abi_add_offset_tac ``[dst_data; dst]:operand list`` `dst_start` >>
  abi_bind_tac ``:unit`` ``[dst]:operand list`` >>
  conj_tac
  >- (abi_consequence_tac ``:unit`` `^abi_pre [dst_start; dst]` `\u. ^abi_pre [dst]` >>
      match_mp_tac (full_beta (REWRITE_RULE [comp_ignore_bind_def]
        write_step_extend_elements)) >> first_assum ACCEPT_TAC) >>
  gen_tac >> abi_bind_tac ``:unit`` ``[dst]:operand list`` >>
  conj_tac
  >- (abi_consequence_tac ``:unit`` `^write_at P first last func ce reserved dst`
       `\u. ^write_at P first last func ce reserved dst` >>
      match_mp_tac (full_beta write_step_ptr_store) >> first_assum ACCEPT_TAC) >>
  gen_tac >> abi_emit_tac ``[dst]:operand list``
QED

val write_target_stmt_tac =
  write_bind_tac target_write_result_type `^target_write_post P first last func ce reserved` >>
  conj_tac
  >- (mp_tac (full_beta (Q.INST [`cfn` |-> `compile_expr`]
        write_step_compile_target_reference)) >>
      impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then (qspec_then `target` match_mp_tac) >>
      gen_tac >> disch_tac >> first_assum match_mp_tac >> simp[MEM]) >>
  qx_gen_tac `ref_result` >> PairCases_on `ref_result` >>
  rpt (CHANGED_TAC (PURE_REWRITE_TAC [pairTheory.UNCURRY, pairTheory.FST,
    pairTheory.SND, LET_THM] >> BETA_TAC));

Triviality write_step_extend_stmt:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\ fn_ptr_ok P func /\
  ^write_expr_callback P first last func ce reserved (e :: target_indices target) ==>
  ^abi_decode_step last (^write_base_invariant P first last func ce reserved)
    (compile_stmt ce lctx ret_ty (Extend target e))
    (\u. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 3 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  PURE_REWRITE_TAC [stmtLoweringTheory.compile_stmt_def] >>
  write_target_stmt_tac >>
  rpt (FIRST [
    close_write_tac (forget_write_address_tac ``:unit`` >>
      match_mp_tac (full_beta write_base_nonwriting) >> prove_nonwrite_tac),
    write_action_cases_tac, CHANGED_TAC BETA_TAC]) >>
  rename1 `compile_extend_array ce dst _ _ _ _ _` >>
  write_bind_tac ``:vyper_value`` `\v. ^write_at P first last func ce reserved dst` >>
  conj_tac
  >- (abi_consequence_tac ``:vyper_value`` `^abi_pre [dst]` `\v. ^abi_pre [dst]` >>
      abi_base_step_tac ``:vyper_value`` ``[dst]:operand list`` >>
      first_assum match_mp_tac >> simp[MEM]) >>
  gen_tac >> PURE_REWRITE_TAC [comp_ignore_bind_def] >> BETA_TAC >>
  no_write_abi_decode_tac [no_write_recheck_target] >>
  abi_consequence_tac ``:unit`` `^write_at P first last func ce reserved dst`
    `\u. ^write_at P first last func ce reserved dst` >>
  match_mp_tac (full_beta write_step_extend_array) >> simp[]
QED

val write_expr_step = ``\P first last func ce reserved e expected.
  ^(inst [alpha |-> ``:vyper_value``] write_step) last
    (^write_base_invariant P first last func ce reserved)
    (compile_expr ce expected e)
    (\v. ^write_base_invariant P first last func ce reserved)``;

Triviality write_step_append_stmt:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\ fn_ptr_ok P func /\
  ^write_expr_callback P first last func ce reserved (e :: target_indices target) /\
  (!expected. ^write_expr_step P first last func ce reserved e expected) ==>
  ^abi_decode_step last (^write_base_invariant P first last func ce reserved)
    (compile_stmt ce lctx ret_ty (Append target e))
    (\u. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 4 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  PURE_REWRITE_TAC [stmtLoweringTheory.compile_stmt_def] >>
  write_target_stmt_tac >>
  rename1 `compile_dynarray_append ce dst _ _ _ _ _ _ _ _` >>
  abi_consequence_tac ``:unit`` `^abi_pre [dst]` `\u. ^abi_pre [dst]` >>
  PURE_REWRITE_TAC [comp_ignore_bind_def, comp_bind_assoc] >> BETA_TAC >>
  PURE_REWRITE_TAC [fragFuelTheory.comp_bind_return] >> BETA_TAC >>
  abi_bind_tac ``:vyper_value`` ``[dst]:operand list`` >>
  conj_tac
  >- (abi_base_step_tac ``:vyper_value`` ``[dst]:operand list`` >>
      first_assum MATCH_ACCEPT_TAC) >>
  gen_tac >> abi_unwrap_tac ``[dst]:operand list`` >>
  no_write_abi_decode_tac [no_write_recheck_target] >>
  abi_bind_tac ``:operand`` ``[dst]:operand list`` >>
  conj_tac
  >- (IF_CASES_TAC >- abi_return_tac ``[dst]:operand list`` >>
      abi_allocate_tac ``[dst]:operand list`` `tmp` >>
      abi_unwrap_tac ``[tmp.buf_operand; dst]:operand list`` >>
      abi_bind_tac ``:unit`` ``[tmp.buf_operand; dst]:operand list`` >>
      conj_tac
      >- (abi_keep_tac ``:unit`` ``[tmp.buf_operand]:operand list`` ``[dst]:operand list`` >>
          abi_consequence_tac ``:unit`` `^write_at P first last func ce reserved tmp.buf_operand`
            `\u. ^write_at P first last func ce reserved tmp.buf_operand` >>
          match_mp_tac (full_beta write_step_store_memory) >> simp[]) >>
      gen_tac >>
      abi_consequence_tac ``:operand`` `^abi_pre [dst]` `\v. ^abi_pre [dst]` >>
      abi_return_tac ``[dst]:operand list``) >>
  gen_tac >>
  abi_consequence_tac ``:unit`` `^write_at P first last func ce reserved dst`
    `\u. ^write_at P first last func ce reserved dst` >>
  match_mp_tac (full_beta write_step_dynarray_append) >> simp[]
QED

Triviality write_step_normalized_return:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^abi_slot_step last (^abi_pre [])
    (if normalize then
       do buf <- compile_alloc_buffer (type_memory_bytes ce ty);
          compile_store_memory_typed ce buf.buf_operand ty val_op sty;
          return buf.buf_operand
       od
     else return val_op)
    (\v. ^abi_pre [])
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  IF_CASES_TAC >| [ALL_TAC, abi_return_tac ``[]:operand list``] >>
  PURE_REWRITE_TAC [comp_ignore_bind_def] >> BETA_TAC >>
  abi_allocate_tac ``[]:operand list`` `buf` >>
  abi_bind_tac ``:unit`` ``[buf.buf_operand]:operand list`` >>
  conj_tac
  >- (abi_consequence_tac ``:unit`` `^write_at P first last func ce reserved buf.buf_operand`
        `\u. ^write_at P first last func ce reserved buf.buf_operand` >>
      match_mp_tac (DISCH_ALL (cj 1 (UNDISCH (full_beta write_step_typed_memory)))) >>
      simp[]) >>
  gen_tac >>
  abi_consequence_tac ``:operand`` `^abi_pre []` `\v. ^abi_pre []` >>
  abi_return_tac ``[]:operand list``
QED

val external_return_value_tac =
  abi_base_tac ``:unit`` >>
  abi_bind_tac ``:operand`` ``[]:operand list`` >>
  conj_tac
  >- (match_mp_tac (full_beta (REWRITE_RULE [comp_ignore_bind_def]
        write_step_normalized_return)) >> simp[]) >>
  gen_tac >>
  IF_CASES_TAC
  >- (no_write_abi_decode_tac [no_write_external_return_unlock] >>
      abi_allocate_tac ``[]:operand list`` `buf` >>
      abi_bind_tac ``:unit`` ``[]:operand list`` >>
      conj_tac
      >- (abi_consequence_tac ``:unit`` `^write_at P first last func ce reserved buf.buf_operand`
            `\u. ^write_at P first last func ce reserved buf.buf_operand` >>
          match_mp_tac (DISCH_ALL (cj 1 (UNDISCH (full_beta write_step_typed_memory)))) >>
          simp[]) >>
      gen_tac >>
      abi_consequence_tac ``:unit`` `^write_base_invariant P first last func ce reserved`
        `\u. ^write_base_invariant P first last func ce reserved` >>
      match_mp_tac (full_beta write_step_external_return) >> simp[]) >>
  abi_consequence_tac ``:unit`` `^write_base_invariant P first last func ce reserved`
    `\u. ^write_base_invariant P first last func ce reserved` >>
  match_mp_tac (full_beta write_step_external_return) >> simp[];

Triviality write_step_return_stmt:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  ^write_expr_step P first last func ce reserved e ret_ty ==>
  ^abi_decode_step last (^write_base_invariant P first last func ce reserved)
    (compile_stmt ce lctx ret_ty (Return (SOME e)))
    (\u. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 2 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  PURE_REWRITE_TAC [stmtLoweringTheory.compile_stmt_def, LET_THM, comp_ignore_bind_def,
    comp_bind_assoc] >> BETA_TAC >>
  PURE_REWRITE_TAC [fragFuelTheory.comp_bind_return] >> BETA_TAC >>
  write_bind_tac ``:operand`` `\v. ^write_base_invariant P first last func ce reserved` >>
  conj_tac >- (match_mp_tac (full_beta write_step_lower_value) >>
    ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
  gen_tac >>
  rpt (FIRST [write_action_cases_tac, CHANGED_TAC BETA_TAC]) >>
  TRY (close_write_tac
    (match_mp_tac (full_beta write_step_internal_return_from_env) >> simp[])) >>
  TRY (close_write_tac
    (write_bind_tac ``:operand`` `\v. ^write_base_invariant P first last func ce reserved` >>
     conj_tac >- (match_mp_tac (full_beta write_base_nonwriting) >> prove_nonwrite_tac) >>
     gen_tac >> match_mp_tac (full_beta write_step_internal_return_from_env) >> simp[])) >>
  all_tac
  >>~- ([`compile_external_return (SOME _) F T _ _ _ _ _ _`],
    qabbrev_tac `guard = ce.ce_nonreentrant` >> PairCases_on `guard` >>
    SIMP_TAC pure_ss [LET_THM, pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND] >>
    match_mp_tac (full_beta write_step_external_return) >> simp[])
  >>~- ([`compile_external_inf_return _ _`],
    abi_base_tac ``:unit`` >> no_write_abi_decode_tac [no_write_return_unlock] >>
    PURE_REWRITE_TAC
      [SIMP_RULE (srw_ss()) [compile_bytestring_rounded_len_def,
         fragFuelTheory.comp_bind_return, exprLoweringTheory.compile_safe_add_def, type_bits_def,
         is_signed_type_def, LET_THM, comp_ignore_bind_def, comp_bind_assoc,
         pairTheory.UNCURRY]
        stmtLoweringTheory.compile_external_inf_return_def] >> BETA_TAC >>
    ntac 15 (ho_match_mp_tac (full_beta write_step_nonwriting_bind) >>
      conj_tac >- simp ([full_beta no_write_or_invoke_emit_void, mk_inst_def, mem_write_ops_def] @
        map no_write_or_invoke_emit_rule [`MLOAD`, `NOT`, `ADD`, `AND`, `LT`, `ISZERO`]) >> gen_tac) >>
    write_bind_tac ``:operand`` `\p. ^abi_pre [p]` >> conj_tac
    >- (abi_consequence_tac ``:operand``
          `^write_base_invariant P first last func ce reserved`
          `\p. ^write_at P first last func ce reserved p` >>
        match_mp_tac (full_beta write_step_dynamic_alloc) >> simp[]) >>
    qx_gen_tac `buf` >>
    abi_bind_tac ``:operand`` ``[buf]:operand list`` >> conj_tac
    >- (match_mp_tac write_step_abi_to_buf >> simp[]) >>
    gen_tac >>
    abi_consequence_tac ``:unit`` `^abi_pre []` `\u. ^abi_pre []` >>
    ho_match_mp_tac (full_beta write_step_nonwriting) >> prove_nonwrite_tac) >>
  external_return_value_tac
QED

Triviality write_step_revert_with_reason:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^abi_decode_step last (^write_base_invariant P first last func ce reserved)
    (compile_revert_with_reason ce msg sty n)
    (\u. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  abi_base_tac ``:unit`` >>
  PURE_REWRITE_TAC [stmtLoweringTheory.compile_revert_with_reason_def, LET_THM,
    comp_ignore_bind_def, comp_bind_assoc] >> BETA_TAC >>
  abi_allocate_tac ``[]:operand list`` `buf` >>
  abi_store_tac ``[buf.buf_operand]:operand list`` >>
  abi_add_lit_tac ``[buf.buf_operand]:operand list`` `payload` >>
  abi_allocate_tac ``[payload; buf.buf_operand]:operand list`` `tuple_buf` >>
  abi_unwrap_tac ``[tuple_buf.buf_operand; payload; buf.buf_operand]:operand list`` >>
  ntac 5 (no_write_abi_decode_tac []) >>
  abi_store_tac ``[tuple_buf.buf_operand; payload; buf.buf_operand]:operand list`` >>
  abi_allocate_tac ``[tuple_buf.buf_operand; payload; buf.buf_operand]:operand list`` `size_buf` >>
  abi_store_tac ``[size_buf.buf_operand; tuple_buf.buf_operand; payload; buf.buf_operand]:operand list`` >>
  no_write_abi_decode_tac [] >>
  abi_add_lit_tac ``[size_buf.buf_operand; tuple_buf.buf_operand; payload; buf.buf_operand]:operand list`` `head_ptr` >>
  abi_scalar_tac
    ``[head_ptr; size_buf.buf_operand; tuple_buf.buf_operand; payload; buf.buf_operand]:operand list`` `dynamic_offset` >>
  abi_add_offset_tac
    ``[head_ptr; size_buf.buf_operand; tuple_buf.buf_operand; payload; buf.buf_operand]:operand list`` `tail_ptr` >>
  abi_consequence_tac ``:unit`` `^abi_pre [tail_ptr; head_ptr; size_buf.buf_operand; buf.buf_operand]`
    `\u. ^abi_pre []` >>
  ntac 2 (no_write_abi_decode_tac []) >>
  abi_scalar_tac ``[tail_ptr; head_ptr; size_buf.buf_operand; buf.buf_operand]:operand list`` `rounded` >>
  abi_add_offset_tac ``[tail_ptr; head_ptr; size_buf.buf_operand; buf.buf_operand]:operand list`` `tail_end` >>
  abi_store_tac ``[tail_end; tail_ptr; head_ptr; size_buf.buf_operand; buf.buf_operand]:operand list`` >>
  abi_consequence_tac ``:unit`` `^abi_pre [tail_ptr; head_ptr; size_buf.buf_operand; buf.buf_operand]`
    `\u. ^abi_pre []` >>
  no_write_abi_decode_tac [] >>
  abi_store_tac ``[tail_ptr; head_ptr; size_buf.buf_operand; buf.buf_operand]:operand list`` >>
  abi_consequence_tac ``:unit`` `^abi_pre [head_ptr; size_buf.buf_operand]` `\u. ^abi_pre []` >>
  ntac 4 (no_write_abi_decode_tac []) >>
  abi_store_tac ``[head_ptr; size_buf.buf_operand]:operand list`` >>
  no_write_abi_decode_tac [] >>
  abi_store_tac ``[head_ptr; size_buf.buf_operand]:operand list`` >>
  ntac 3 (no_write_abi_decode_tac []) >>
  abi_consequence_tac ``:unit`` `^abi_pre []` `\u. ^abi_pre []` >>
  ho_match_mp_tac (full_beta write_step_nonwriting) >> prove_nonwrite_tac
QED

Triviality write_step_external_arg_snapshots:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  !es tys.
  (!e. MEM e es ==>
    ^(inst [alpha |-> ``:vyper_value``] write_step) last
      (^write_base_invariant P first last func ce reserved) (cfn cenv (expr_type e) e)
      (\v. ^write_base_invariant P first last func ce reserved)) ==>
  ^(inst [alpha |-> ``:vyper_value list``] write_step) last
    (^write_base_invariant P first last func ce reserved)
    (compile_ext_call_args cfn cenv kw_es tys es)
    (\v. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  Induct >> Cases_on `tys` >> PURE_REWRITE_TAC [exprLoweringTheory.compile_ext_call_args_def] >>
  rpt gen_tac >> disch_tac >> TRY write_base_return_tac >>
  write_bind_tac ``:vyper_value`` `\v. ^write_base_invariant P first last func ce reserved` >>
  conj_tac >- (first_assum match_mp_tac >> simp[MEM]) >>
  gen_tac >>
  write_bind_tac ``:vyper_value`` `\v. ^write_base_invariant P first last func ce reserved` >>
  conj_tac >- (match_mp_tac (full_beta write_step_snapshot_value) >> simp[]) >>
  gen_tac >>
  write_bind_tac ``:vyper_value list`` `\v. ^write_base_invariant P first last func ce reserved` >>
  conj_tac
  >- (first_assum match_mp_tac >> gen_tac >> disch_tac >>
      first_assum match_mp_tac >> simp[MEM]) >>
  gen_tac >> write_base_return_tac
QED

Triviality write_step_reason_message:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  ^write_expr_step P first last func ce reserved e (expr_type e) ==>
  ^(inst [alpha |-> ``:vyper_value``] write_step) last
    (^write_base_invariant P first last func ce reserved)
    (compile_reason_message ce e)
    (\v. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 2 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  Cases_on `e` >> PURE_REWRITE_TAC [stmtLoweringTheory.compile_reason_message_def] >>
  TRY (qmatch_goalsub_rename_tac `compile_reason_message _ (Literal lty lit)` >>
    Cases_on `lty` >> TRY (Cases_on `b:base_type`) >> Cases_on `lit` >>
    PURE_REWRITE_TAC [stmtLoweringTheory.compile_reason_message_def]) >>
  TRY (first_assum ACCEPT_TAC) >>
  write_bind_tac ``:buffer`` `\buf. ^write_at P first last func ce reserved buf.buf_operand` >>
  conj_tac >- (match_mp_tac (full_beta write_step_bytelike_literal) >> simp[]) >>
  gen_tac >> ho_match_mp_tac (full_beta write_step_return_post) >>
  rpt gen_tac >> disch_then (ACCEPT_TAC o CONJUNCT1)
QED

Triviality write_step_revert_custom:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  ^write_expr_callback P first last func ce reserved (custom_error_exprs err) ==>
  ^abi_decode_step last (^write_base_invariant P first last func ce reserved)
    (compile_revert_with_custom_error ce err)
    (\u. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 2 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  Cases_on `err` >> PURE_REWRITE_TAC [stmtLoweringTheory.compile_revert_with_custom_error_def,
    LET_THM, comp_ignore_bind_def, comp_bind_assoc] >> BETA_TAC >>
  PURE_REWRITE_TAC [fragFuelTheory.comp_bind_return] >> BETA_TAC >>
  write_action_cases_tac >> REPEAT (CHANGED_TAC BETA_TAC)
  >- (match_mp_tac (full_beta write_base_nonwriting) >> prove_nonwrite_tac) >>
  write_bind_tac ``:vyper_value list`` `\v. ^write_base_invariant P first last func ce reserved` >>
  conj_tac
  >- (mp_tac (full_beta (Q.INST [`cfn` |-> `compile_expr`, `cenv` |-> `ce:compile_env`,
        `kw_es` |-> `[]:expr list`] write_step_external_arg_snapshots)) >>
      impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then (match_mp_tac o SPEC_ALL) >>
      first_assum ACCEPT_TAC) >>
  gen_tac >> abi_base_tac ``:unit`` >>
  abi_allocate_tac ``[]:operand list`` `buf` >>
  abi_store_tac ``[buf.buf_operand]:operand list`` >>
  IF_CASES_TAC
  >- (no_write_abi_decode_tac [] >>
      abi_consequence_tac ``:unit`` `^abi_pre []` `\u. ^abi_pre []` >>
      ho_match_mp_tac (full_beta write_step_nonwriting) >> prove_nonwrite_tac) >>
  abi_add_lit_tac ``[buf.buf_operand]:operand list`` `payload` >>
  abi_bind_tac ``:operand`` ``[buf.buf_operand]:operand list`` >>
  conj_tac
  >- (abi_keep_tac ``:operand`` ``[payload]:operand list`` ``[buf.buf_operand]:operand list`` >>
      match_mp_tac (full_beta write_step_abi_encode_values) >> simp[]) >>
  gen_tac >> ntac 2 (no_write_abi_decode_tac []) >>
  abi_consequence_tac ``:unit`` `^abi_pre []` `\u. ^abi_pre []` >>
  ho_match_mp_tac (full_beta write_step_nonwriting) >> prove_nonwrite_tac
QED

Triviality write_step_empty_revert:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^abi_decode_step last (^write_base_invariant P first last func ce reserved)
    compile_empty_revert
    (\u. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  abi_base_tac ``:unit`` >> PURE_REWRITE_TAC [stmtLoweringTheory.compile_empty_revert_def] >>
  abi_allocate_tac ``[]:operand list`` `buf` >>
  abi_consequence_tac ``:unit`` `^abi_pre []` `\u. ^abi_pre []` >>
  ho_match_mp_tac (full_beta write_step_nonwriting) >> prove_nonwrite_tac
QED

val write_revert_obligations = ``\P first last func ce reserved r.
  case r of
    RaiseReason e => ^write_expr_step P first last func ce reserved e (expr_type e)
  | RaiseCustomError err => ^write_expr_callback P first last func ce reserved (custom_error_exprs err)
  | _ => T``;

val write_revert_tac =
  FIRST [
    close_write_tac (match_mp_tac (full_beta write_step_empty_revert) >> simp[]),
    close_write_tac (match_mp_tac (full_beta write_step_revert_custom) >>
      ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC),
    close_write_tac (match_mp_tac (full_beta write_step_revert_with_reason) >> simp[]),
    close_write_tac (match_mp_tac (full_beta write_base_nonwriting) >> prove_nonwrite_tac)];

val write_reason_bind_tac =
  write_bind_tac ``:vyper_value`` `\v. ^write_base_invariant P first last func ce reserved` >>
  conj_tac >- (match_mp_tac (full_beta write_step_reason_message) >>
    rpt conj_tac >> first_assum ACCEPT_TAC) >>
  gen_tac;

Triviality write_step_raise_stmt:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  ^write_revert_obligations P first last func ce reserved r ==>
  ^abi_decode_step last (^write_base_invariant P first last func ce reserved)
    (compile_stmt ce lctx ret_ty (Raise r))
    (\u. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> Cases_on `r` >>
  PURE_REWRITE_TAC [TypeBase.case_def_of ``:raise_reason``,
    stmtLoweringTheory.compile_stmt_def, LET_THM] >>
  BETA_TAC >> PURE_REWRITE_TAC [AND_CLAUSES] >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  FIRST [write_revert_tac, write_reason_bind_tac >> write_revert_tac]
QED

Triviality write_step_assert_stmt:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  ^write_expr_step P first last func ce reserved cond (BaseT BoolT) /\
  ^write_revert_obligations P first last func ce reserved
    (case r of AssertBare => RaiseBare
      | AssertUnreachable => RaiseUnreachable
      | AssertReason e => RaiseReason e
      | AssertCustomError err => RaiseCustomError err) ==>
  ^abi_decode_step last (^write_base_invariant P first last func ce reserved)
    (compile_stmt ce lctx ret_ty (Assert cond r))
    (\u. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  Cases_on `r` >>
  PURE_REWRITE_TAC [TypeBase.case_def_of ``:assert_reason``,
    TypeBase.case_def_of ``:raise_reason``, stmtLoweringTheory.compile_stmt_def,
    comp_ignore_bind_def, comp_bind_assoc] >> BETA_TAC >>
  PURE_REWRITE_TAC [TypeBase.case_def_of ``:raise_reason``, AND_CLAUSES,
    fragFuelTheory.comp_bind_return] >> BETA_TAC >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  (write_bind_tac ``:operand`` `\v. ^write_base_invariant P first last func ce reserved` >>
   conj_tac >- (match_mp_tac (full_beta write_step_lower_value) >>
     rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  gen_tac >> abi_base_tac ``:unit`` >>
  ntac 4 (no_write_abi_decode_tac []) >>
  TRY (close_write_tac (ntac 2 (no_write_abi_decode_tac []) >>
    abi_return_tac ``[]:operand list``)) >>
  ALL_TAC >~ [`comp_bind (compile_reason_message _ _) _ _`] >-
  (
    write_bind_tac ``:vyper_value`` `\v. ^abi_pre []` >>
    conj_tac
    >- (abi_consequence_tac ``:vyper_value`` `^write_base_invariant P first last func ce reserved`
          `\v. ^write_base_invariant P first last func ce reserved` >>
        match_mp_tac (full_beta write_step_reason_message) >>
        rpt conj_tac >> first_assum ACCEPT_TAC) >>
    gen_tac >>
    abi_bind_tac ``:unit`` ``[]:operand list`` >>
    conj_tac >- (abi_consequence_tac ``:unit`` `^write_base_invariant P first last func ce reserved`
      `\u. ^write_base_invariant P first last func ce reserved` >> write_revert_tac) >>
    gen_tac >> no_write_abi_decode_tac [] >> abi_return_tac ``[]:operand list``) >>
  (abi_bind_tac ``:unit`` ``[]:operand list`` >>
   conj_tac >- (abi_consequence_tac ``:unit`` `^write_base_invariant P first last func ce reserved`
     `\u. ^write_base_invariant P first last func ce reserved` >> write_revert_tac)) >>
  gen_tac >> no_write_abi_decode_tac [] >> abi_return_tac ``[]:operand list``
QED

Triviality no_write_log_topic:
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke) (compile_encode_log_topic src bs)
Proof
  BETA_TAC >>
  PURE_REWRITE_TAC [compile_encode_log_topic_def] >>
  IF_CASES_TAC >> rpt no_writes_tac
QED

Triviality write_step_log_topics:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  !rows. ^(inst [alpha |-> ``:operand list``] write_step) last
    (^write_base_invariant P first last func ce reserved) (compile_log_saved_topics cenv rows)
    (\v. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >> Induct
  >- (PURE_REWRITE_TAC [stmtLoweringTheory.compile_log_saved_topics_def] >> write_base_return_tac) >>
  Cases >> PURE_REWRITE_TAC [stmtLoweringTheory.compile_log_saved_topics_def] >>
  write_bind_tac ``:operand`` `\v. ^write_base_invariant P first last func ce reserved` >>
  conj_tac >- (match_mp_tac (full_beta write_step_unwrap_value) >> simp[]) >>
  gen_tac >>
  write_bind_tac ``:operand`` `\v. ^write_base_invariant P first last func ce reserved` >>
  conj_tac >- (match_mp_tac (full_beta write_base_nonwriting) >>
    MATCH_ACCEPT_TAC (full_beta no_write_log_topic)) >>
  gen_tac >>
  write_bind_tac ``:operand list`` `\v. ^write_base_invariant P first last func ce reserved` >>
  conj_tac >- first_assum ACCEPT_TAC >>
  gen_tac >> write_base_return_tac
QED

Triviality write_step_log_stmt:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  ^write_expr_callback P first last func ce reserved args ==>
  ^abi_decode_step last (^write_base_invariant P first last func ce reserved)
    (compile_stmt ce lctx ret_ty (Log id args))
    (\u. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 2 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  PURE_REWRITE_TAC [stmtLoweringTheory.compile_stmt_def, LET_THM, comp_ignore_bind_def,
    comp_bind_assoc] >> BETA_TAC >>
  write_action_cases_tac
  >- (match_mp_tac (full_beta write_base_nonwriting) >> prove_nonwrite_tac) >>
  rename1 `ce.ce_event_info _ = SOME ev` >> PairCases_on `ev` >>
  rpt (CHANGED_TAC (PURE_REWRITE_TAC [pairTheory.UNCURRY, LET_THM,
    TypeBase.case_def_of ``:'a # 'b``, comp_ignore_bind_def, comp_bind_assoc,
    fragFuelTheory.comp_bind_return] >> BETA_TAC)) >>
  write_bind_tac ``:vyper_value list`` `\v. ^write_base_invariant P first last func ce reserved` >>
  conj_tac
  >- (match_mp_tac (REWRITE_RULE [AND_IMP_INTRO]
        (DISCH_ALL (SPEC_ALL (UNDISCH (full_beta write_step_external_arg_snapshots))))) >>
      rpt conj_tac >> first_assum ACCEPT_TAC) >>
  gen_tac >>
  write_bind_tac ``:operand list`` `\v. ^write_base_invariant P first last func ce reserved` >>
  conj_tac
  >- (match_mp_tac (DISCH_ALL (SPEC_ALL (UNDISCH (full_beta write_step_log_topics)))) >>
      conj_tac >> first_assum ACCEPT_TAC) >>
  gen_tac >> abi_base_tac ``:unit`` >> IF_CASES_TAC
  >- (abi_allocate_tac ``[]:operand list`` `buf` >>
      abi_consequence_tac ``:unit`` `^abi_pre []` `\u. ^abi_pre []` >>
      ho_match_mp_tac (full_beta write_step_nonwriting) >> prove_nonwrite_tac) >>
  abi_allocate_tac ``[]:operand list`` `buf` >>
  abi_bind_tac ``:operand`` ``[buf.buf_operand]:operand list`` >>
  conj_tac >- (match_mp_tac (full_beta write_step_abi_encode_values) >> simp[]) >>
  gen_tac >>
  abi_consequence_tac ``:unit`` `^abi_pre []` `\u. ^abi_pre []` >>
  ho_match_mp_tac (full_beta write_step_nonwriting) >> prove_nonwrite_tac
QED

Triviality no_write_tuple_load_all:
  !tys ofs. ^(inst [alpha |-> ``:operand list``] instruction_suffix_step) (^no_write_or_invoke)
    (compile_tuple_load_all cenv src tys ofs)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> Induct >>
  PURE_ONCE_REWRITE_TAC [stmtLoweringTheory.compile_tuple_load_all_def] >>
  PURE_REWRITE_TAC [compile_load_memory_def, LET_THM] >> BETA_TAC >>
  rpt (FIRST [
    FIRST_ASSUM MATCH_ACCEPT_TAC, no_writes_step_tac, IF_CASES_TAC, gen_tac])
QED

val tuple_target_callback = ``\P first last func ce reserved targets.
  !target. MEM (BaseTarget target) targets ==>
    ^write_expr_callback P first last func ce reserved (target_indices target)``;

Triviality write_step_tuple_store_all:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\ fn_ptr_ok P func ==>
  !ce tys targets vals.
    ^tuple_target_callback P first last func ce reserved targets ==>
    ^abi_decode_step last (^write_base_invariant P first last func ce reserved)
      (compile_tuple_store_all ce tys targets vals)
      (\u. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  ho_match_mp_tac stmtLoweringTheory.compile_tuple_store_all_ind >>
  rpt conj_tac >> rpt introduce_write_step_tac >>
  PURE_ONCE_REWRITE_TAC [stmtLoweringTheory.compile_tuple_store_all_def] >>
  PURE_REWRITE_TAC [comp_ignore_bind_def, fragFuelTheory.comp_bind_return] >> BETA_TAC >>
  TRY write_base_return_tac
  >~ [`compile_get_target_ptr _ _ _`] >-
    (write_bind_tac write_desc_type `^write_desc_post P first last func ce reserved` >>
     conj_tac
     >- (match_mp_tac (full_beta write_step_compile_get_target_ptr) >>
         ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
         first_assum match_mp_tac >> simp[MEM]) >>
     qx_gen_tac `desc` >> PairCases_on `desc` >>
     rpt (CHANGED_TAC (PURE_REWRITE_TAC [fragFuelTheory.comp_bind_return,
       pairTheory.FST, pairTheory.SND] >> BETA_TAC)) >>
     write_bind_tac ``:unit`` `\u. ^write_base_invariant P first last func ce reserved` >>
     conj_tac
     >- (abi_consequence_tac ``:unit`` `^write_at P first last func ce reserved desc0`
           `\u. ^write_at P first last func ce reserved desc0` >>
         IF_CASES_TAC
         >- (IF_CASES_TAC
             >- (match_mp_tac (full_beta write_step_store_at_loc) >> first_assum ACCEPT_TAC) >>
             ho_match_mp_tac (full_beta write_step_nonwriting) >> prove_nonwrite_tac) >>
         match_mp_tac (full_beta write_step_assign_value) >> simp[]) >>
     gen_tac >> first_assum match_mp_tac >>
     rpt gen_tac >> disch_tac >> first_assum match_mp_tac >> simp[MEM]) >>
  (write_bind_tac ``:unit`` `\v. ^write_base_invariant P first last func ce reserved` >>
   conj_tac >- (match_mp_tac (full_beta write_base_nonwriting) >> prove_nonwrite_tac) >>
   gen_tac >> first_assum match_mp_tac >>
   rpt gen_tac >> disch_tac >> first_assum match_mp_tac >> simp[MEM])
QED

Triviality write_step_tuple_unpack:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\ fn_ptr_ok P func /\
  ^tuple_target_callback P first last func ce reserved targets ==>
  ^abi_decode_step last (^write_base_invariant P first last func ce reserved)
    (compile_tuple_unpack ce ty stage targets src)
    (\u. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 3 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  PURE_REWRITE_TAC [stmtLoweringTheory.compile_tuple_unpack_def, LET_THM,
    comp_ignore_bind_def, comp_bind_assoc] >> BETA_TAC >>
  PURE_REWRITE_TAC [fragFuelTheory.comp_bind_return] >> BETA_TAC >>
  IF_CASES_TAC
  >- (match_mp_tac (full_beta write_base_nonwriting) >> prove_nonwrite_tac) >>
  write_bind_tac ``:operand`` `\v. ^write_base_invariant P first last func ce reserved` >>
  conj_tac
  >- (IF_CASES_TAC >| [ALL_TAC, write_base_return_tac] >>
      abi_base_tac ``:operand`` >>
      abi_allocate_tac ``[]:operand list`` `buf` >>
      abi_store_tac ``[buf.buf_operand]:operand list`` >>
      abi_consequence_tac ``:operand`` `^abi_pre []` `\v. ^abi_pre []` >>
      abi_return_tac ``[]:operand list``) >>
  gen_tac >>
  write_bind_tac ``:operand list`` `\v. ^write_base_invariant P first last func ce reserved` >>
  conj_tac
  >- (match_mp_tac (full_beta write_base_nonwriting) >>
      MATCH_ACCEPT_TAC (full_beta no_write_tuple_load_all)) >>
  gen_tac >>
  mp_tac (full_beta write_step_tuple_store_all) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (match_mp_tac o SPEC_ALL) >> first_assum ACCEPT_TAC
QED

Triviality write_step_tuple_assign:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\ fn_ptr_ok P func /\
  ^tuple_target_callback P first last func ce reserved targets /\
  ^write_expr_step P first last func ce reserved e (expr_type e) ==>
  ^abi_decode_step last (^write_base_invariant P first last func ce reserved)
    (compile_stmt ce lctx ret_ty (Assign (TupleTarget targets) e))
    (\u. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 4 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  PURE_REWRITE_TAC [stmtLoweringTheory.compile_stmt_def, LET_THM] >> BETA_TAC >>
  write_bind_tac ``:vyper_value`` `\v. ^write_base_invariant P first last func ce reserved` >>
  conj_tac >- first_assum ACCEPT_TAC >>
  gen_tac >>
  write_bind_tac ``:operand`` `\v. ^write_base_invariant P first last func ce reserved` >>
  conj_tac >- (match_mp_tac (full_beta write_step_unwrap_value) >> simp[]) >>
  gen_tac >>
  match_mp_tac (full_beta write_step_tuple_unpack) >>
  ntac 3 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC
QED

val stmt_declared_env = ``\ce outer stmt.
  case stmt of
    AnnAssign name ty init => ?v. ce = ^declared_binding outer name ty v
  | _ => ce = outer``;

Triviality write_step_annassign_declared:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\ fn_ptr_ok P func /\
  ^write_expr_step P first last func (^declared_binding outer nm vty v) reserved e (expr_type e) ==>
  ^abi_decode_step last (^write_base_invariant P first last func outer reserved)
    (compile_stmt (^declared_binding outer nm vty v) lc ty (AnnAssign nm vty e))
    (\u. ^write_base_invariant P first last func (^declared_binding outer nm vty v) reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 3 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  let val env = rhs (concl (TOP_DEPTH_CONV BETA_CONV ``^declared_types outer nm vty``))
  in qabbrev_tac `typed = ^env` end >>
  `^declared_binding outer nm vty v = typed with ce_vars :=
    typed.ce_vars |+ (nm,PtrVar (Var v) (type_memory_bytes outer vty))` by
    (CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> simp[Abbr `typed`] >> Cases_on `vty` >> simp[]) >>
  pop_assum (fn th => RULE_ASSUM_TAC (PURE_REWRITE_RULE [th]) >>
    PURE_REWRITE_TAC [th]) >>
  `typed.ce_vars = outer.ce_vars /\ typed.ce_return_buf = outer.ce_return_buf /\
    typed.ce_imm_alloca = outer.ce_imm_alloca` by
    (simp[Abbr `typed`] >> Cases_on `vty` >> simp[]) >>
  qpat_assum `typed.ce_vars = outer.ce_vars` (fn vars =>
    qpat_assum `typed.ce_return_buf = outer.ce_return_buf` (fn ret =>
      qpat_assum `typed.ce_imm_alloca = outer.ce_imm_alloca` (fn imm =>
        match_mp_tac (PURE_REWRITE_RULE [vars,ret,imm]
          (full_beta (Q.INST [`ce` |-> `typed:compile_env`, `name` |-> `nm:string`,
            `sz` |-> `type_memory_bytes outer vty`, `v` |-> `v:string`]
            write_step_annassign)))))) >>
  ntac 3 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC
QED

Triviality write_step_check_create_result:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^abi_slot_step last (^write_base_invariant P first last func ce reserved)
    (compile_check_create_result result rof) (\v. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [builtinCreateTheory.compile_check_create_result_def,
    comp_ignore_bind_def] >> IF_CASES_TAC >| [ALL_TAC, write_base_return_tac] >>
  abi_base_tac ``:operand`` >>
  ntac 4 write_no_write_bind_tac >>
  write_scalar_suffix_bind_tac `RETURNDATASIZE` >>
  abi_allocate_tac ``[]:operand list`` `failure` >>
  abi_store_tac ``[failure.buf_operand]:operand list`` >>
  ntac 2 write_no_write_bind_tac >>
  abi_consequence_tac ``:operand`` `^abi_pre []` `\v. ^abi_pre []` >>
  abi_return_tac ``[]:operand list``
QED

Triviality no_write_create_opcode:
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke)
    (case salt of
       NONE => emit_op CREATE [value; code_addr; len]
     | SOME s => emit_op CREATE2 [value; code_addr; len; s])
Proof
  BETA_TAC >> Cases_on `salt` >>
  PURE_REWRITE_TAC [optionTheory.option_case_def] >>
  simp (map no_write_or_invoke_emit_rule [`CREATE`,`CREATE2`])
QED

Triviality write_step_create_dispatch:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^abi_slot_step last (^write_base_invariant P first last func ce reserved)
    (compile_create_dispatch code_addr len value salt rof) (\v. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [builtinCreateTheory.compile_create_dispatch_def] >>
  write_bind_tac ``:operand`` `\v. ^write_base_invariant P first last func ce reserved` >>
  conj_tac
  >- (match_mp_tac (full_beta write_base_nonwriting) >>
      MATCH_ACCEPT_TAC (full_beta no_write_create_opcode)) >>
  gen_tac >> match_mp_tac (full_beta write_step_check_create_result) >>
  conj_tac >> first_assum ACCEPT_TAC
QED

Triviality write_step_create_proxy_buf:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^abi_slot_step last (^write_base_invariant P first last func ce reserved)
    (compile_create_proxy_buf target) (\v. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >> abi_base_tac ``:operand`` >>
  PURE_REWRITE_TAC [builtinCreateTheory.compile_create_proxy_buf_def, comp_ignore_bind_def] >>
  abi_allocate_tac ``[]:operand list`` `buf` >>
  PURE_REWRITE_TAC [fragFuelTheory.comp_bind_return] >> BETA_TAC >>
  abi_store_tac ``[buf.buf_operand]:operand list`` >>
  write_scalar_suffix_bind_tac `SHL` >>
  abi_add_lit_tac ``[buf.buf_operand]:operand list`` `preamble` >>
  abi_store_tac ``[preamble; buf.buf_operand]:operand list`` >>
  abi_add_lit_tac ``[preamble; buf.buf_operand]:operand list`` `suffix` >>
  abi_store_tac ``[suffix; preamble; buf.buf_operand]:operand list`` >>
  abi_consequence_tac ``:operand`` `^abi_pre []` `\v. ^abi_pre []` >>
  abi_return_tac ``[]:operand list``
QED

Triviality write_step_create_copy:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^abi_slot_step last (^write_base_invariant P first last func ce reserved)
    (compile_create_copy target value salt rof) (\v. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [builtinCreateTheory.compile_create_copy_def, LET_THM,
    comp_ignore_bind_def] >> BETA_TAC >>
  ntac 5 ((write_bind_tac ``:operand`` `\v. ^write_base_invariant P first last func ce reserved` ORELSE
    write_bind_tac ``:unit`` `\v. ^write_base_invariant P first last func ce reserved`) >>
    conj_tac >- (match_mp_tac (full_beta write_base_nonwriting) >> no_writes_step_tac) >>
    gen_tac) >>
  write_bind_tac ``:operand`` `\dst. ^abi_pre [dst]` >>
  conj_tac
  >- (abi_consequence_tac ``:operand`` `^write_base_invariant P first last func ce reserved`
        `\dst. ^write_at P first last func ce reserved dst` >>
      match_mp_tac (full_beta write_step_dynamic_alloc) >> simp[]) >>
  qx_gen_tac `code_base` >>
  abi_store_tac ``[code_base]:operand list`` >>
  abi_add_lit_tac ``[code_base]:operand list`` `code_dst` >>
  abi_store_tac ``[code_dst; code_base]:operand list`` >>
  ntac 2 write_no_write_bind_tac >>
  abi_consequence_tac ``:operand`` `^write_base_invariant P first last func ce reserved`
    `\v. ^write_base_invariant P first last func ce reserved` >>
  write_bind_tac ``:operand`` `\v. ^write_base_invariant P first last func ce reserved` >>
  conj_tac
  >- (match_mp_tac (full_beta write_base_nonwriting) >>
      MATCH_ACCEPT_TAC (full_beta no_write_create_opcode)) >>
  gen_tac >> match_mp_tac (full_beta write_step_check_create_result) >>
  conj_tac >> first_assum ACCEPT_TAC
QED

Triviality no_write_select:
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke) (compile_select test yes no)
Proof
  BETA_TAC >> PURE_REWRITE_TAC [builtinSimpleTheory.compile_select_def] >>
  rpt no_write_abi_read_tac
QED

val raw_output_operands = ``\(out:operand # operand). [FST out; SND out]``;
val write_operand_pair_step = inst [alpha |-> ``:operand # operand``] write_step;

Triviality write_step_return_with_post:
  (!issued st. pre issued st ==> post v issued st) ==>
  ^write_step last pre (return v) post
Proof
  BETA_TAC >> simp[comp_return_def, ci_mono_refl] >> rpt strip_tac >>
  qexists_tac `issued` >> simp[]
QED

val raw_outbuf_return_tac =
  ho_match_mp_tac (full_beta write_step_return_with_post) >>
  PURE_REWRITE_TAC [pairTheory.FST, pairTheory.SND, EVERY_DEF, AND_CLAUSES] >>
  rpt gen_tac >> disch_then (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) >>
  conj_tac >- first_assum ACCEPT_TAC >> simp[];

Triviality write_step_raw_call_outbuf:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^write_operand_pair_step last (^write_base_invariant P first last func ce reserved)
    (compile_raw_call_outbuf maxsize) (\out. ^abi_pre (^raw_output_operands out))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  abi_consequence_tac ``:operand # operand`` `^abi_pre []`
    `\out. ^abi_pre (^raw_output_operands out)` >>
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  PURE_REWRITE_TAC [builtinSystemTheory.compile_raw_call_outbuf_def, LET_THM] >> BETA_TAC >>
  IF_CASES_TAC >> abi_allocate_tac ``[]:operand list`` `buf`
  >- (PURE_REWRITE_TAC [fragFuelTheory.comp_bind_return] >> BETA_TAC >>
      abi_add_lit_tac ``[buf.buf_operand]:operand list`` `out_data` >>
      raw_outbuf_return_tac) >>
  raw_outbuf_return_tac
QED

Triviality write_step_msg_data_to_memory:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^write_operand_pair_step last (^write_base_invariant P first last func ce reserved)
    compile_msg_data_to_memory (\out. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [builtinSystemTheory.compile_msg_data_to_memory_def, comp_ignore_bind_def] >>
  write_bind_tac ``:operand`` `\v. ^write_base_invariant P first last func ce reserved` >>
  conj_tac >- (match_mp_tac (full_beta write_base_nonwriting) >> no_writes_step_tac) >>
  gen_tac >> write_bind_tac ``:operand`` `\dst. ^abi_pre [dst]` >>
  conj_tac
  >- (abi_consequence_tac ``:operand`` `^write_base_invariant P first last func ce reserved`
        `\dst. ^write_at P first last func ce reserved dst` >>
      match_mp_tac (full_beta write_step_dynamic_alloc) >> simp[]) >>
  qx_gen_tac `data_dst` >> abi_store_tac ``[data_dst]:operand list`` >>
  abi_consequence_tac ``:operand # operand``
    `^write_base_invariant P first last func ce reserved`
    `\out. ^write_base_invariant P first last func ce reserved` >>
  write_base_return_tac
QED

Triviality write_step_raw_call_finish:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^abi_slot_step last (^abi_pre [out_val; out_data])
    (compile_raw_call_finish addr data len gas value call_kind maxsize rof out_val out_data)
    (\v. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [builtinSystemTheory.compile_raw_call_finish_def, comp_ignore_bind_def,
    LET_THM] >> BETA_TAC >>
  abi_bind_tac ``:operand`` ``[out_val; out_data]:operand list`` >>
  conj_tac
  >- (Cases_on `call_kind` >> PURE_REWRITE_TAC [TypeBase.case_def_of ``:call_type``] >>
      match_mp_tac (full_beta write_step_abi_emit_op) >> simp[mk_inst_def, mem_write_ops_def]) >>
  qx_gen_tac `success` >>
  IF_CASES_TAC
  >- (ntac 4 write_no_write_bind_tac >>
      write_scalar_suffix_bind_tac `RETURNDATASIZE` >>
      abi_allocate_tac ``[out_val; out_data]:operand list`` `failure` >>
      abi_store_tac ``[failure.buf_operand; out_val; out_data]:operand list`` >>
      ntac 2 write_no_write_bind_tac >>
      abi_consequence_tac ``:operand`` `^abi_pre [out_val; out_data]`
        `\v. ^write_base_invariant P first last func ce reserved` >>
      IF_CASES_TAC
      >- (write_scalar_suffix_bind_tac `RETURNDATASIZE` >> write_no_write_bind_tac >>
          no_write_abi_decode_tac [no_write_select] >>
          abi_store_tac ``[out_val; out_data]:operand list`` >>
          abi_consequence_tac ``:operand`` `^write_base_invariant P first last func ce reserved`
            `\v. ^write_base_invariant P first last func ce reserved` >>
          write_base_return_tac) >>
      abi_consequence_tac ``:operand`` `^write_base_invariant P first last func ce reserved`
        `\v. ^write_base_invariant P first last func ce reserved` >>
      write_base_return_tac) >>
  IF_CASES_TAC
  >- (write_scalar_suffix_bind_tac `RETURNDATASIZE` >> write_no_write_bind_tac >>
      no_write_abi_decode_tac [no_write_select] >>
      abi_store_tac ``[out_val; out_data]:operand list`` >>
      abi_allocate_tac ``[out_val; out_data]:operand list`` `tuple` >>
      abi_store_tac ``[tuple.buf_operand; out_val; out_data]:operand list`` >>
      abi_add_lit_tac ``[tuple.buf_operand; out_val; out_data]:operand list`` `bytes_dst` >>
      abi_store_tac ``[bytes_dst; tuple.buf_operand; out_val; out_data]:operand list`` >>
      abi_consequence_tac ``:operand`` `^write_base_invariant P first last func ce reserved`
        `\v. ^write_base_invariant P first last func ce reserved` >>
      write_base_return_tac) >>
  abi_consequence_tac ``:operand`` `^write_base_invariant P first last func ce reserved`
    `\v. ^write_base_invariant P first last func ce reserved` >>
  write_base_return_tac
QED

Triviality write_step_send:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^abi_decode_step last (^write_base_invariant P first last func ce reserved)
    (compile_send addr value gas) (\u. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  abi_base_tac ``:unit`` >> PURE_REWRITE_TAC [builtinSystemTheory.compile_send_def] >>
  abi_allocate_tac ``[]:operand list`` `args_buf` >>
  abi_allocate_tac ``[args_buf.buf_operand]:operand list`` `ret_buf` >>
  abi_bind_tac ``:operand`` ``[ret_buf.buf_operand; args_buf.buf_operand]:operand list`` >>
  conj_tac
  >- (match_mp_tac (full_beta write_step_abi_emit_op) >> simp[mk_inst_def, mem_write_ops_def]) >>
  gen_tac >> abi_consequence_tac ``:unit`` `^abi_pre []` `\u. ^abi_pre []` >>
  abi_emit_tac ``[]:operand list``
QED

Triviality fixed_region_output_opcode:
  compile_fixed_region_with_id sz start = ((aid,buf),next) /\
  MEM inst (added_insts start next) ==> inst.inst_opcode = ASSIGN
Proof
  disch_then (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) >>
  simp[compile_fixed_region_with_id_def, fresh_id_def, fresh_var_def, emit_def,
    comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  disch_then (CONJUNCTS_THEN2 (K ALL_TAC) (SUBST_ALL_TAC o SYM)) >>
  fs[added_insts_def, state_insts_def, all_blocks_def, FLAT_APPEND, APPEND_ASSOC, mk_inst_def] >>
  pop_assum mp_tac >>
  PURE_REWRITE_TAC [GSYM LENGTH_APPEND, APPEND_ASSOC, rich_listTheory.DROP_LENGTH_APPEND] >>
  simp[]
QED

val stable_write_scalar = ``\P func opnd.
  (?w. opnd = Lit w) \/
  (?v. opnd = Var v /\ v NOTIN fn_pv P func /\
    !first last ce issued reserved st.
      ^write_root_invariant P first last func ce issued reserved st ==> v NOTIN issued)``;

Triviality stable_write_scalar_now:
  ^stable_write_scalar P func opnd /\
  ^write_root_invariant P first last func ce issued reserved st ==>
  ^write_scalar P func issued opnd
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> disch_then (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) >>
  disch_then (DISJ_CASES_THEN STRIP_ASSUME_TAC) >> simp[] >>
  qpat_assum `!first last ce issued reserved st. _ ==> _`
    (qspecl_then [`first`,`last`,`ce`,`issued`,`reserved`,`st`] match_mp_tac) >>
  first_assum ACCEPT_TAC
QED

val scalar_base_inputs = ``\P func opc operands.
  !x off.
    ((opc = ADD \/ opc = SUB) /\ operands = [Var x; off] \/
     opc = ADD /\ operands = [off; Var x]) ==> ^stable_write_scalar P func (Var x)``;

Triviality stable_scalar_producer:
  v NOTIN fn_pv P func /\
  MEM inst (fn_insts func) /\ MEM v inst.inst_outputs /\ inst.inst_opcode <> ASSIGN /\
  ^scalar_base_inputs P func inst.inst_opcode inst.inst_operands ==>
  ^stable_write_scalar P func (Var v)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 4 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  DISJ2_TAC >> qexists_tac `v` >> conj_tac >- REFL_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> disch_tac >> spose_not_then assume_tac >>
  qpat_assum `ci_mono first st /\ _` strip_assume_tac >>
  qpat_assum `!x. x IN issued ==> _` (qspec_then `v` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (funpow 2 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  `v IN fixed` by metis_tac[] >>
  qpat_assum `!i. MEM i (fn_insts func) /\ MEM v i.inst_outputs ==> _`
    (qspec_then `inst` mp_tac) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  PURE_ASM_REWRITE_TAC [COND_CLAUSES] >>
  disch_then (funpow 2 (CONJUNCTS_THEN2 (K ALL_TAC)) (DISJ_CASES_THEN MP_TAC))
  >- (strip_tac >> metis_tac[fixed_region_output_opcode]) >>
  disch_then (DISJ_CASES_THEN MP_TAC)
  >- (strip_tac >> fs[]) >>
  disch_then (CHOOSE_THEN (CHOOSE_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) >>
  qmatch_asmsub_rename_tac `inst.inst_operands = [Var base_name; off_op]` >>
  qpat_assum `!x off. _ ==> _` (qspecl_then [`base_name`,`off_op`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (CONJUNCTS_THEN2 (K ALL_TAC)
    (qspecl_then [`first`,`last`,`ce`,`issued`,`reserved`,`st`] mp_tac) o
    SIMP_RULE bool_ss [TypeBase.distinct_of ``:operand``, TypeBase.one_one_of ``:operand``,
      UNWIND_THM1, UNWIND_THM2]) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  `base_name IN issued` by (qpat_assum `fixed SUBSET issued`
    (match_mp_tac o Q.SPEC `base_name` o PURE_REWRITE_RULE [SUBSET_DEF]) >>
    first_assum ACCEPT_TAC) >>
  ASM_REWRITE_TAC []
QED

Triviality write_step_stable_scalar:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  ^scalar_emit P func opc operands /\ ^scalar_base_inputs P func opc operands ==>
  ^abi_slot_step last (^write_base_invariant P first last func ce reserved) (emit_op opc operands)
    (\v issued st. ^write_base_invariant P first last func ce reserved issued st /\
      ^stable_write_scalar P func v)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> disch_then (funpow 3 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  qpat_assum `opc <> ASSIGN /\ _` strip_assume_tac >>
  conj_tac >- simp[ci_mono_emit_op] >>
  map_every qx_gen_tac [`roots`, `st`, `v`, `next`] >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) >>
  mp_tac (full_beta (Q.INST [`issued` |-> `FST (roots:string set # string set)`,
    `before_emit` |-> `st`, `result` |-> `v`, `after_emit` |-> `next`]
    write_root_invariant_emit_nonwrite)) >>
  impl_tac
  >- (conj_tac >- qpat_assum `_ /\ SND roots SUBSET FST roots /\ _`
        (ACCEPT_TAC o CONJUNCT1) >>
      ntac 5 (conj_tac >- first_assum ACCEPT_TAC) >>
      qpat_assum `!id v. mem_write_ops (mk_inst id opc operands [v]) = NONE`
        (qspec_then `st.cs_next_id` ACCEPT_TAC)) >>
  disch_then (Q.X_CHOOSE_THEN `name` (funpow 6 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC)) >>
  qexists_tac `roots` >> conj_tac >- simp[INTER_SUBSET] >>
  conj_tac
  >- (match_mp_tac (Q.INST [`before_emit` |-> `st`, `after_emit` |-> `next`]
        value_only_write_append_current) >>
      ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
      drule_then (Q.X_CHOOSE_THEN `out` strip_assume_tac) added_insts_emit_op >>
      qpat_assum `!id v. mem_write_ops (mk_inst _ _ _ _) = NONE`
        (qspecl_then [`st.cs_next_id`, `out`] ASSUME_TAC) >>
      asm_simp_tac (srw_ss()) [] >> asm_simp_tac (srw_ss()) [mk_inst_def]) >>
  `name NOTIN fn_pv P func` by
    (match_mp_tac (Q.INST [`inst` |-> `mk_inst st.cs_next_id opc operands [name]`] scalar_output) >>
     conj_tac
     >- (rpt gen_tac >> strip_tac >> match_mp_tac (Q.INST [`v` |-> `name`] singleton_output_definition) >>
         rpt conj_tac >> first_assum ACCEPT_TAC) >>
     SIMP_TAC (srw_ss()) [mk_inst_def] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  PURE_ASM_REWRITE_TAC [] >>
  match_mp_tac (full_beta (Q.INST [`inst` |-> `mk_inst st.cs_next_id opc operands [name]`]
    stable_scalar_producer)) >>
  ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
  PURE_REWRITE_TAC [mk_inst_def, venomInstTheory.instruction_accessors,
    venomInstTheory.instruction_accfupds, combinTheory.K_THM, MEM, OR_CLAUSES] >>
  conj_tac >- REFL_TAC >> conj_tac >> first_assum ACCEPT_TAC
QED

val nonpointer_operand = ``\P func opnd. !v. opnd = Var v ==> v NOTIN fn_pv P func``;

Triviality stable_scalar_nonpointer_operand:
  ^stable_write_scalar P func opnd ==> ^nonpointer_operand P func opnd
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (DISJ_CASES_THEN STRIP_ASSUME_TAC) >> simp[]
QED

Triviality gt_nonpointer_right:
  fn_ptr_ok P func /\ MEM (mk_inst id GT [left; right] [out]) (fn_insts func) /\
  ^nonpointer_operand P func left ==>
  ^nonpointer_operand P func right
Proof
  BETA_TAC >> disch_then (funpow 2 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  mp_tac (Q.INST [`fn` |-> `func`, `inst` |-> `mk_inst id GT [left; right] [out]`]
    fn_ptr_ok_non_setfmp) >>
  impl_tac >- simp[mk_inst_def] >>
  disch_then (ASSUME_TAC o SIMP_RULE (srw_ss()) [ptr_use_ok_def, is_pointer_preserving_op_def,
    mk_inst_def, mem_read_ops_def, mem_write_ops_def] o List.last o CONJUNCTS) >>
  gen_tac >>
  first_x_assum (qspec_then `v` mp_tac) >>
  metis_tac[]
QED

Triviality write_step_gt_right:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\ fn_ptr_ok P func ==>
  ^abi_slot_step last
    (\issued st. ^write_base_invariant P first last func ce reserved issued st /\
                 ^stable_write_scalar P func left)
    (emit_op GT [left; right])
    (\v issued st. ^write_base_invariant P first last func ce reserved issued st /\
                   (^stable_write_scalar P func left /\ ^nonpointer_operand P func right))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 2 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  conj_tac >- simp[ci_mono_emit_op] >>
  map_every qx_gen_tac [`roots`, `st`, `v`, `next`] >>
  disch_then (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) STRIP_ASSUME_TAC) >>
  mp_tac (full_beta (Q.INST [`issued` |-> `FST (roots:string set # string set)`,
    `before_emit` |-> `st`, `result` |-> `v`, `after_emit` |-> `next`,
    `opc` |-> `GT`, `operands` |-> `[left; right]:operand list`]
    write_root_invariant_emit_nonwrite)) >>
  impl_tac
  >- (conj_tac >- qpat_assum `_ /\ SND roots SUBSET FST roots /\ _`
        (ACCEPT_TAC o CONJUNCT1) >>
      ntac 4 (conj_tac >- first_assum ACCEPT_TAC) >> simp[mk_inst_def, mem_write_ops_def]) >>
  disch_then (Q.X_CHOOSE_THEN `name` (funpow 6 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC)) >>
  qexists_tac `roots` >> conj_tac >- simp[INTER_SUBSET] >>
  conj_tac
  >- (match_mp_tac (Q.INST [`before_emit` |-> `st`, `after_emit` |-> `next`]
        value_only_write_append_current) >>
      ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
      drule_then (Q.X_CHOOSE_THEN `out` strip_assume_tac) added_insts_emit_op >>
      asm_simp_tac (srw_ss()) [mk_inst_def, mem_write_ops_def]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  match_mp_tac (full_beta (Q.INST [`id` |-> `st.cs_next_id`, `out` |-> `name:string`,
    `left` |-> `left:operand`] gt_nonpointer_right)) >>
  ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
  match_mp_tac (full_beta stable_scalar_nonpointer_operand) >> first_assum ACCEPT_TAC
QED

Triviality write_step_static_guard:
  (!st. ci_mono st (SND (m st))) /\ (guard ==> ^write_step last pre m post) ==>
  ^write_step last (\issued st. pre issued st /\ guard) m post
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (CONJUNCTS_THEN ASSUME_TAC) >> conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> disch_then (CONJUNCTS_THEN2 (CONJUNCTS_THEN ASSUME_TAC) ASSUME_TAC) >>
  qpat_assum `guard ==> _`
    (qspecl_then [`issued`,`st`,`v`,`next`] match_mp_tac o CONJUNCT2 o
     C MP (ASSUME ``guard:bool``)) >>
  conj_tac >> first_assum ACCEPT_TAC
QED

val write_stable_emit_tac =
  match_mp_tac (full_beta write_step_stable_scalar) >>
  ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
  PURE_REWRITE_TAC [is_pointer_preserving_op_def, mk_inst_def,
    venomInstTheory.instruction_accessors, venomInstTheory.instruction_accfupds, combinTheory.K_THM] >>
  simp[is_pointer_preserving_op_def, mem_write_ops_def];

Triviality write_step_stable_subtract:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^abi_slot_step last
    (\issued st. ^write_base_invariant P first last func ce reserved issued st /\
                 (^stable_write_scalar P func left /\ ^nonpointer_operand P func right))
    (emit_op SUB [left; right])
    (\v issued st. ^write_base_invariant P first last func ce reserved issued st /\
                   ^stable_write_scalar P func v)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  ho_match_mp_tac (full_beta (Q.INST [
    `guard` |-> `^stable_write_scalar P func left /\ ^nonpointer_operand P func right`]
    (INST_TYPE [alpha |-> ``:operand``] write_step_static_guard))) >>
  conj_tac >- simp[ci_mono_emit_op] >>
  disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  `^nonpointer_operand P func left` by
    (BETA_TAC >> match_mp_tac (full_beta stable_scalar_nonpointer_operand) >> first_assum ACCEPT_TAC) >>
  match_mp_tac (full_beta write_step_stable_scalar) >>
  ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac
  >- (simp[mk_inst_def, mem_write_ops_def, is_pointer_preserving_op_def] >>
      gen_tac >> disch_then (DISJ_CASES_THEN ASSUME_TAC) >>
      first_assum (fn th => close_write_tac (match_mp_tac (full_beta th) >>
        (first_assum ACCEPT_TAC ORELSE first_assum (ACCEPT_TAC o SYM))))) >>
  rpt gen_tac >>
  CONV_TAC (LAND_CONV (SIMP_CONV (srw_ss()) [])) >>
  disch_then (fn eq => first_assum (ACCEPT_TAC o PURE_REWRITE_RULE [eq]))
QED


val stable_scalar_post = ``\P first last func ce reserved value roots st.
  ^write_base_invariant P first last func ce reserved roots st /\ ^stable_write_scalar P func value``;

Triviality write_step_blueprint_check:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\ fn_ptr_ok P func /\
  (is_lit ==> ?w. offset = Lit w) ==>
  ^abi_slot_step last (^write_base_invariant P first last func ce reserved)
    (compile_create_blueprint_check is_lit target offset)
    (^stable_scalar_post P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 3 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  PURE_REWRITE_TAC [builtinCreateTheory.compile_create_blueprint_check_def, comp_ignore_bind_def] >>
  write_bind_tac ``:operand`` `^stable_scalar_post P first last func ce reserved` >>
  conj_tac >- write_stable_emit_tac >>
  qx_gen_tac `full_size` >>
  IF_CASES_TAC
  >- (write_bind_tac ``:operand`` `^stable_scalar_post P first last func ce reserved` >>
      conj_tac
      >- (ho_match_mp_tac (full_beta (Q.INST [
            `pre'` |-> `\issued st. ^stable_scalar_post P first last func ce reserved full_size issued st /\
                                    ^nonpointer_operand P func offset`,
            `post'` |-> `^stable_scalar_post P first last func ce reserved`]
            (INST_TYPE [alpha |-> ``:operand``] write_step_consequence))) >>
          conj_tac
          >- (rpt gen_tac >> disch_tac >>
              conj_tac >- first_assum ACCEPT_TAC >>
              qpat_assum `is_lit ==> ?w. offset = Lit w` (fn lemma =>
                qpat_assum `is_lit` (mp_tac o MATCH_MP lemma)) >>
              disch_then (CHOOSE_THEN SUBST_ALL_TAC) >> simp[]) >>
          conj_tac >| [ALL_TAC, SIMP_TAC bool_ss []] >>
          PURE_REWRITE_TAC [CONJ_ASSOC] >>
          match_mp_tac (PURE_REWRITE_RULE [CONJ_ASSOC] (full_beta write_step_stable_subtract)) >>
          conj_tac >> first_assum (ACCEPT_TAC o PURE_REWRITE_RULE [CONJ_ASSOC])) >>
      gen_tac >> write_scalar_suffix_bind_tac `SGT` >> no_write_abi_decode_tac [] >>
      ho_match_mp_tac (full_beta write_step_return_with_post) >>
      rpt gen_tac >> disch_tac >> first_assum ACCEPT_TAC) >>
  write_bind_tac ``:operand``
    `\has_code issued st. ^write_base_invariant P first last func ce reserved issued st /\
       (^stable_write_scalar P func full_size /\ ^nonpointer_operand P func offset)` >>
  conj_tac
  >- (match_mp_tac (full_beta write_step_gt_right) >>
      rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qx_gen_tac `has_code` >>
  write_bind_tac ``:operand`` `^stable_scalar_post P first last func ce reserved` >>
  conj_tac
  >- (match_mp_tac (full_beta write_step_stable_subtract) >> conj_tac >> first_assum ACCEPT_TAC) >>
  gen_tac >>
  no_write_abi_decode_tac [] >>
  ho_match_mp_tac (full_beta write_step_return_with_post) >>
  rpt gen_tac >> disch_tac >> first_assum ACCEPT_TAC
QED

Triviality write_step_stable_abi_add:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  MEM dst kept /\ ^stable_write_scalar P func off ==>
  ^abi_slot_step last (^abi_pre kept) (emit_op ADD [dst; off])
    (\v. ^abi_pre (v::kept))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 3 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  ho_match_mp_tac (full_beta (Q.INST [
    `pre'` |-> `\issued st. ^write_base_invariant P first last func ce reserved issued st /\
      (^write_scalar P func (FST issued) off /\ ^abi_frame P func kept issued)`,
    `post'` |-> `\v. ^abi_pre (v::kept)`]
    (INST_TYPE [alpha |-> ``:operand``] write_step_consequence))) >>
  conj_tac
  >- (map_every qx_gen_tac [`roots`, `st`] >> disch_then (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) >>
      conj_tac >- first_assum ACCEPT_TAC >> conj_tac >| [ALL_TAC, first_assum ACCEPT_TAC] >>
      match_mp_tac (full_beta (Q.INST [
        `first` |-> `first:compile_state`, `last` |-> `last:compile_state`,
        `ce` |-> `ce:compile_env`, `reserved` |-> `reserved:string -> instruction -> bool`,
        `st` |-> `st:compile_state`] stable_write_scalar_now)) >>
      conj_tac >- first_assum ACCEPT_TAC >>
      qpat_assum `_ /\ SND roots SUBSET FST roots /\ _` (ACCEPT_TAC o CONJUNCT1)) >>
  conj_tac >| [ALL_TAC, SIMP_TAC bool_ss []] >>
  match_mp_tac (full_beta write_step_abi_add) >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

fun abi_stable_add_tac kept name =
  write_bind_tac ``:operand`` `\v. ^abi_pre (v::^kept)` >>
  conj_tac >- (match_mp_tac (full_beta write_step_stable_abi_add) >>
    ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
    conj_tac >- simp[] >> first_assum ACCEPT_TAC) >>
  qx_gen_tac name;

Triviality write_step_blueprint_append:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^abi_slot_step last (^stable_scalar_post P first last func ce reserved code_size_op)
    (compile_create_blueprint_append target value salt offset code_size_op args_addr args_len rof)
    (\v. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  ho_match_mp_tac (full_beta (Q.INST [`guard` |-> `^stable_write_scalar P func code_size_op`]
    (INST_TYPE [alpha |-> ``:operand``] write_step_static_guard))) >>
  conj_tac
  >- (`!result revert st. ci_mono st
         (SND (compile_check_create_result result revert st))` by
        (rpt gen_tac >> match_mp_tac (DISCH_ALL (SPEC_ALL (CONJUNCT1 (UNDISCH
           (full_beta (Q.INST [`last` |-> `last:compile_state`,
                              `func` |-> `func:ir_function`] write_step_check_create_result)))))) >>
         conj_tac >> first_assum ACCEPT_TAC) >>
      PURE_REWRITE_TAC [builtinCreateTheory.compile_create_blueprint_append_def,
        compile_alloc_dynamic_def, compile_copy_memory_dynamic_def, comp_ignore_bind_def] >>
      rpt (FIRST [first_assum (MATCH_ACCEPT_TAC o SPEC_ALL),
        CHANGED_TAC (simp[ci_mono_emit_op, ci_mono_emit_void, ci_mono_comp_return]),
        gen_tac, ho_match_mp_tac ci_mono_bind >> conj_tac,
        IF_CASES_TAC, BasicProvers.CASE_TAC])) >>
  disch_tac >>
  PURE_REWRITE_TAC [builtinCreateTheory.compile_create_blueprint_append_def,
    compile_copy_memory_dynamic_def, comp_ignore_bind_def] >>
  write_bind_tac ``:operand`` `\v. ^write_base_invariant P first last func ce reserved` >>
  conj_tac >- (match_mp_tac (full_beta write_base_nonwriting) >> prove_nonwrite_tac) >>
  gen_tac >>
  write_bind_tac ``:operand`` `\dst. ^abi_pre [dst]` >>
  conj_tac
  >- (abi_consequence_tac ``:operand`` `^write_base_invariant P first last func ce reserved`
        `\dst. ^write_at P first last func ce reserved dst` >>
      match_mp_tac (full_beta write_step_dynamic_alloc) >> conj_tac >> first_assum ACCEPT_TAC) >>
  qx_gen_tac `code_base` >> abi_store_tac ``[code_base]:operand list`` >>
  write_bind_tac ``:unit`` `\u. ^write_base_invariant P first last func ce reserved` >>
  conj_tac
  >- (IF_CASES_TAC
      >- (abi_consequence_tac ``:unit`` `^write_base_invariant P first last func ce reserved`
            `\u. ^write_base_invariant P first last func ce reserved` >> write_base_return_tac) >>
      abi_stable_add_tac ``[code_base]:operand list`` `args_dst` >>
      abi_consequence_tac ``:unit`` `^abi_pre [args_dst; code_base]`
        `\u. ^abi_pre [args_dst; code_base]` >>
      abi_emit_tac ``[args_dst; code_base]:operand list``) >>
  gen_tac >> write_bind_tac ``:operand`` `\v. ^write_base_invariant P first last func ce reserved` >>
  conj_tac
  >- (match_mp_tac (full_beta write_base_nonwriting) >>
      MATCH_ACCEPT_TAC (full_beta no_write_create_opcode)) >>
  gen_tac >> match_mp_tac (full_beta write_step_check_create_result) >>
  conj_tac >> first_assum ACCEPT_TAC
QED

val write_base_step = ``\P first last func ce reserved act.
  ^write_step last (^write_base_invariant P first last func ce reserved)
    act (\v. ^write_base_invariant P first last func ce reserved)``;

val write_child_step = inst [alpha |-> ``:vyper_value``] write_base_step;

fun write_base_bind_tac ty =
  write_bind_tac ty `\v. ^write_base_invariant P first last func ce reserved`;

fun write_base_rule_tac th =
  match_mp_tac (full_beta th) >> rpt conj_tac >>
  FIRST [first_assum ACCEPT_TAC,
         first_assum (fn hyp => close_write_tac (MATCH_ACCEPT_TAC (SPEC_ALL hyp)))];

Theorem create_ctor_args_as_external_args:
  !es. compile_create_ctor_args cfn cenv es =
       compile_ext_call_args cfn cenv [] (MAP (lowered_value_type cenv) es) es
Proof
  Induct >> simp[exprLoweringTheory.compile_create_ctor_args_def,
    exprLoweringTheory.compile_ext_call_args_def]
QED

Triviality write_step_create_ctor_args:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  (!e. MEM e es ==> ^write_child_step P first last func ce reserved (cfn cenv (expr_type e) e)) ==>
  ^(inst [alpha |-> ``:vyper_value list``] write_base_step) P first last func ce reserved
    (compile_create_ctor_args cfn cenv es)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 2 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  PURE_REWRITE_TAC [create_ctor_args_as_external_args] >>
  mp_tac (full_beta (Q.INST [
    `cfn` |-> `cfn:compile_env -> type -> expr -> vyper_value compiler`,
    `cenv` |-> `cenv:compile_env`, `kw_es` |-> `[]:expr list`,
    `P` |-> `P:string -> num set`, `func` |-> `func:ir_function`,
    `first` |-> `first:compile_state`, `last` |-> `last:compile_state`,
    `ce` |-> `ce:compile_env`, `reserved` |-> `reserved:string -> instruction -> bool`]
    write_step_external_arg_snapshots)) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`es`,`MAP (lowered_value_type cenv) es`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then ACCEPT_TAC
QED

val write_kwarg_result = ``:operand # type``;
val write_kwargs_result = ``:operand option # operand option # (operand # type) option``;

Triviality write_step_ext_call_kwarg:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  (!ty. ^write_child_step P first last func ce reserved (cfn cenv ty e)) ==>
  ^(inst [alpha |-> write_kwarg_result] write_base_step) P first last func ce reserved
    (compile_ext_call_kwarg cfn cenv ret_ty k e)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 2 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  PURE_REWRITE_TAC [exprLoweringTheory.compile_ext_call_kwarg_def, LET_THM] >> BETA_TAC >>
  IF_CASES_TAC
  >- (write_base_bind_tac ``:vyper_value`` >>
      conj_tac >- first_assum (MATCH_ACCEPT_TAC o SPEC_ALL) >>
      gen_tac >> write_base_bind_tac ``:operand`` >>
      conj_tac >- write_base_rule_tac write_step_materialize_value >>
      gen_tac >> write_base_return_tac) >>
  write_base_bind_tac ``:operand`` >>
  conj_tac
  >- (match_mp_tac (full_beta write_step_lower_value) >>
      ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
      first_assum (MATCH_ACCEPT_TAC o SPEC_ALL)) >>
  gen_tac >> write_base_return_tac
QED

Triviality write_step_ext_call_kwargs:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  !ks es. (!e ty. MEM e es ==>
    ^write_child_step P first last func ce reserved (cfn cenv ty e)) ==>
  ^(inst [alpha |-> write_kwargs_result] write_base_step) P first last func ce reserved
    (compile_ext_call_kwargs cfn cenv ret_ty ks es)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >> Induct
  >- (Cases >> PURE_REWRITE_TAC [exprLoweringTheory.compile_ext_call_kwargs_def] >>
      disch_tac >> write_base_return_tac) >>
  gen_tac >> Cases >>
  PURE_REWRITE_TAC [exprLoweringTheory.compile_ext_call_kwargs_def] >>
  disch_tac >- write_base_return_tac >>
  write_base_bind_tac write_kwarg_result >>
  conj_tac
  >- (match_mp_tac (full_beta write_step_ext_call_kwarg) >>
      ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
      gen_tac >> first_assum match_mp_tac >> simp[MEM]) >>
  qx_gen_tac `kwarg` >> PairCases_on `kwarg` >>
  PURE_REWRITE_TAC [pairTheory.UNCURRY] >> BETA_TAC >>
  write_base_bind_tac write_kwargs_result >>
  conj_tac
  >- (first_assum match_mp_tac >> rpt gen_tac >> disch_tac >>
      first_assum match_mp_tac >> simp[MEM]) >>
  qx_gen_tac `kwargs` >> PairCases_on `kwargs` >>
  rpt (CHANGED_TAC (PURE_REWRITE_TAC [pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND] >>
    BETA_TAC)) >> write_base_return_tac
QED


Triviality write_step_create_snapshot:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^abi_slot_step last (^write_base_invariant P first last func ce reserved)
    (compile_create_snapshot cenv vv bytecode_ty) (\dst. ^abi_pre [dst])
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [exprLoweringTheory.compile_create_snapshot_def, LET_THM,
    comp_ignore_bind_def] >> BETA_TAC >>
  write_bind_tac ``:buffer`` `\buf. ^abi_pre [buf.buf_operand]` >>
  conj_tac >- (abi_consequence_tac ``:buffer`` `^abi_pre []` `\buf. ^abi_pre [buf.buf_operand]` >>
      write_base_rule_tac write_step_abi_alloc) >>
  qx_gen_tac `buf` >>
  abi_bind_tac ``:unit`` ``[buf.buf_operand]:operand list`` >>
  conj_tac >| [ALL_TAC, gen_tac >>
    ho_match_mp_tac (full_beta write_step_return_with_post) >> SIMP_TAC bool_ss []] >>
  Cases_on `vv_location vv` >>
  TRY (Cases_on `x:data_location`) >>
  PURE_REWRITE_TAC [optionTheory.option_case_def] >> BETA_TAC >>
  PURE_REWRITE_TAC [TypeBase.case_def_of ``:data_location``] >> BETA_TAC >>
  all_tac >~ [`compile_imm_copy_to_memory`] >-
    (abi_bind_tac ``:unit`` ``[buf.buf_operand]:operand list`` >> conj_tac
     >- (abi_consequence_tac ``:unit`` `^write_at P first last func ce reserved buf.buf_operand`
           `\u. ^write_at P first last func ce reserved buf.buf_operand` >>
         write_base_rule_tac write_step_immutable_copy_to_memory) >>
     gen_tac >> abi_return_tac ``[buf.buf_operand]:operand list``) >>
  TRY (qmatch_goalsub_rename_tac `compile_slot_to_memory` >>
     PURE_REWRITE_TAC [compile_slot_to_memory_def, compile_word_copy_loop_def,
      compile_word_copy_loop_op_def] >>
     abi_bind_tac ``:string`` ``[buf.buf_operand]:operand list`` >>
     conj_tac
     >- (abi_consequence_tac ``:string`` `^write_at P first last func ce reserved buf.buf_operand`
           `\u. ^write_at P first last func ce reserved buf.buf_operand` >>
         write_base_rule_tac write_step_word_copy_to_memory) >>
     gen_tac >> abi_return_tac ``[buf.buf_operand]:operand list``) >>
  ntac 2 (no_write_abi_decode_tac (map no_write_emit_rule [`MLOAD`, `ADD`])) >>
  PURE_REWRITE_TAC [compile_copy_memory_dynamic_def] >>
  abi_emit_tac ``[buf.buf_operand]:operand list``
QED

val write_create_args_result = ``:operand # operand``;

Triviality write_step_blueprint_args:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  (!e. MEM e args ==>
    ^write_child_step P first last func ce reserved (cfn cenv (expr_type e) e)) ==>
  ^(inst [alpha |-> write_create_args_result] write_base_step) P first last func ce reserved
    (compile_create_blueprint_args cfn cenv raw later_es args)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 2 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  PURE_REWRITE_TAC [exprLoweringTheory.compile_create_blueprint_args_def,
    comp_ignore_bind_def, LET_THM] >> BETA_TAC >>
  IF_CASES_TAC
  >- (Cases_on `args` >> TRY (Cases_on `t`) >>
      rpt (CHANGED_TAC (PURE_REWRITE_TAC [TypeBase.case_def_of ``:expr list``] >> BETA_TAC)) >>
      TRY (write_base_bind_tac ``:unit`` >> conj_tac
       >- (match_mp_tac (full_beta write_base_nonwriting) >> prove_nonwrite_tac) >>
       gen_tac >> write_base_return_tac) >>
      write_base_bind_tac ``:vyper_value`` >>
      conj_tac >- (first_assum match_mp_tac >> simp[MEM]) >>
      gen_tac >> write_base_bind_tac ``:vyper_value`` >>
      conj_tac >- write_base_rule_tac write_step_snapshot_value >>
      gen_tac >> write_base_bind_tac ``:operand`` >>
      conj_tac >- write_base_rule_tac write_step_unwrap_value >>
      gen_tac >>
      ntac 2 (write_base_bind_tac ``:operand`` >> conj_tac
       >- (match_mp_tac (full_beta write_base_nonwriting) >> prove_nonwrite_tac) >> gen_tac) >>
      write_base_return_tac) >>
  IF_CASES_TAC >- write_base_return_tac >>
  write_base_bind_tac ``:vyper_value list`` >>
  conj_tac >- write_base_rule_tac write_step_create_ctor_args >>
  qx_gen_tac `values` >>
  abi_base_tac write_create_args_result >>
  abi_allocate_tac ``[]:operand list`` `buf` >>
  abi_bind_tac ``:operand`` ``[buf.buf_operand]:operand list`` >>
  conj_tac >- write_base_rule_tac write_step_abi_encode_values >>
  gen_tac >>
  abi_consequence_tac write_create_args_result `^write_base_invariant P first last func ce reserved`
    `\v. ^write_base_invariant P first last func ce reserved` >>
  write_base_return_tac
QED


fun write_lower_child_tac extra =
  match_mp_tac (full_beta write_step_lower_value) >>
  ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
  FIRST [first_assum ACCEPT_TAC,
    first_assum (fn th => close_write_tac
      (match_mp_tac (SPEC_ALL th) >> simp[MEM, extra])),
    first_assum (MATCH_ACCEPT_TAC o SPEC_ALL)];

Triviality write_step_create_salt:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  (!e. salt = SOME e ==>
    ^write_child_step P first last func ce reserved (cfn cenv (expr_type e) e)) ==>
  ^(inst [alpha |-> ``:operand option``] write_base_step) P first last func ce reserved
    (compile_create_salt cfn cenv salt)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 2 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  Cases_on `salt` >> PURE_REWRITE_TAC [exprLoweringTheory.compile_create_salt_def] >>
  TRY write_base_return_tac >>
  write_base_bind_tac ``:operand`` >>
  conj_tac >- write_lower_child_tac REFL_CLAUSE >>
  gen_tac >> write_base_return_tac
QED

Triviality write_step_raw_create:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  (!e. MEM e (bytecode_e::value_e::ctor_args) \/ salt_e = SOME e ==>
    ^write_child_step P first last func ce reserved (cfn cenv (expr_type e) e)) ==>
  ^abi_slot_step last (^write_base_invariant P first last func ce reserved)
    (compile_raw_create cfn cenv bytecode_e value_e ctor_args salt_e rof)
    (\v. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 2 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  PURE_REWRITE_TAC [exprLoweringTheory.compile_raw_create_def, LET_THM,
    comp_ignore_bind_def] >> BETA_TAC >>
  write_base_bind_tac ``:vyper_value`` >>
  conj_tac >- (first_assum match_mp_tac >> simp[MEM]) >> gen_tac >>
  write_base_bind_tac ``:operand`` >>
  conj_tac
  >- (abi_consequence_tac ``:operand`` `^write_base_invariant P first last func ce reserved`
        `\dst. ^abi_pre [dst]` >>
      write_base_rule_tac write_step_create_snapshot) >>
  qx_gen_tac `bytecode` >>
  write_bind_tac ``:operand`` `^stable_scalar_post P first last func ce reserved` >>
  conj_tac >- write_stable_emit_tac >>
  qx_gen_tac `len` >>
  no_write_abi_decode_tac (map no_write_emit_rule [`ADD`]) >>
  rename1 `compile_copy_memory_dynamic _ data len` >>
  write_base_bind_tac write_create_args_result >>
  conj_tac
  >- (IF_CASES_TAC
      >- (abi_consequence_tac write_create_args_result `^write_base_invariant P first last func ce reserved`
           `\v. ^write_base_invariant P first last func ce reserved` >> write_base_return_tac) >>
      `^(inst [alpha |-> ``:vyper_value list``] write_base_step) P first last func ce reserved
        (compile_create_ctor_args cfn cenv ctor_args)` by
        (CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
         match_mp_tac (full_beta write_step_create_ctor_args) >>
         ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
         gen_tac >> disch_tac >> first_assum match_mp_tac >> simp[MEM]) >>
      ho_match_mp_tac (full_beta (Q.INST [`guard` |-> `^stable_write_scalar P func len`]
        (INST_TYPE [alpha |-> write_create_args_result] write_step_static_guard))) >>
      conj_tac
      >- (first_assum (fn th => assume_tac (CONJUNCT1 (full_beta th))) >>
          rpt (FIRST [first_assum (MATCH_ACCEPT_TAC o SPEC_ALL),
            CHANGED_TAC (simp[ci_mono_emit_op, ci_mono_comp_return, ci_mono_compile_alloc_buffer,
              ci_mono_compile_copy_memory_dynamic, ci_mono_compile_abi_encode_values_to_buf]),
            gen_tac, ho_match_mp_tac ci_mono_bind >> conj_tac])) >>
      disch_tac >> write_base_bind_tac ``:vyper_value list`` >>
      conj_tac >- first_assum (ACCEPT_TAC o full_beta) >>
      qx_gen_tac `vals` >>
      abi_base_tac write_create_args_result >> abi_allocate_tac ``[]:operand list`` `buf` >>
      PURE_REWRITE_TAC [compile_copy_memory_dynamic_def] >>
      abi_store_tac ``[buf.buf_operand]:operand list`` >>
      abi_stable_add_tac ``[buf.buf_operand]:operand list`` `args_dst` >>
      abi_bind_tac ``:operand`` ``[args_dst]:operand list`` >>
      conj_tac
      >- (abi_consequence_tac ``:operand`` `^abi_pre [args_dst]` `\v. ^abi_pre [args_dst]` >>
          write_base_rule_tac write_step_abi_encode_values) >>
      gen_tac >> no_write_abi_decode_tac (map no_write_emit_rule [`ADD`]) >>
      abi_consequence_tac write_create_args_result `^write_base_invariant P first last func ce reserved`
        `\v. ^write_base_invariant P first last func ce reserved` >> write_base_return_tac) >>
  qx_gen_tac `code_args` >> PairCases_on `code_args` >>
  PURE_REWRITE_TAC [pairTheory.UNCURRY] >> BETA_TAC >>
  write_base_bind_tac ``:operand`` >>
  conj_tac >- write_lower_child_tac REFL_CLAUSE >> gen_tac >>
  write_base_bind_tac ``:operand option`` >>
  conj_tac
  >- (match_mp_tac (full_beta write_step_create_salt) >>
      ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
      gen_tac >> disch_tac >> first_assum match_mp_tac >> simp[MEM]) >>
  gen_tac >> write_base_rule_tac write_step_create_dispatch
QED

val blueprint_offset_post = ``\P first last func ce reserved folded value roots st.
  ^write_base_invariant P first last func ce reserved roots st /\
  (is_int_literal folded ==> ?w. value = Lit w)``;

Triviality write_step_blueprint_offset:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  ^write_child_step P first last func ce reserved (cfn cenv (expr_type e) e) ==>
  ^abi_slot_step last (^write_base_invariant P first last func ce reserved)
    (case folded of Literal _ (IntL i) => return (Lit (i2w i))
     | _ => lower_value cfn cenv (expr_type e) e)
    (^blueprint_offset_post P first last func ce reserved folded)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 2 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  Cases_on `folded` >>
  TRY (rename1 `is_int_literal (Literal _ l)` >> Cases_on `l`) >>
  rpt (CHANGED_TAC (PURE_REWRITE_TAC [TypeBase.case_def_of ``:expr``,
    TypeBase.case_def_of ``:literal``, vyperPinFoldTheory.is_int_literal_def] >> BETA_TAC)) >>
  PURE_REWRITE_TAC [IMP_CLAUSES, AND_CLAUSES] >>
  FIRST [
    write_lower_child_tac REFL_CLAUSE,
    (ho_match_mp_tac (full_beta write_step_return_with_post) >>
     rpt gen_tac >> disch_tac >> conj_tac >- first_assum ACCEPT_TAC >> simp[])]
QED

Triviality write_step_guarded_blueprint_check:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\ fn_ptr_ok P func ==>
  ^abi_slot_step last (^blueprint_offset_post P first last func ce reserved folded offset)
    (compile_create_blueprint_check (is_int_literal folded) target offset)
    (^stable_scalar_post P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 2 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  ho_match_mp_tac (full_beta (Q.INST [
    `guard` |-> `is_int_literal folded ==> ?w. offset = Lit w`]
    (INST_TYPE [alpha |-> ``:operand``] write_step_static_guard))) >>
  conj_tac >- simp[ci_mono_compile_create_blueprint_check] >>
  disch_tac >> write_base_rule_tac write_step_blueprint_check
QED

Triviality write_step_create_call:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\ fn_ptr_ok P func /\
  (!e. MEM e args ==> ^write_child_step P first last func ce reserved
    (cfn cenv (expr_type e) e)) ==>
  ^abi_slot_step last (^write_base_invariant P first last func ce reserved)
    (compile_create_call cfn cenv ck has_salt rof args)
    (\v. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 3 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  namedCases_on `args` ["", "target_e tail"] >> TRY (namedCases_on `tail` ["", "value_e rest"]) >>
  PURE_REWRITE_TAC [exprLoweringTheory.compile_create_call_def, LET_THM, comp_ignore_bind_def] >>
  rpt (CHANGED_TAC (PURE_REWRITE_TAC [TypeBase.case_def_of ``:expr list``] >> BETA_TAC)) >>
  TRY (write_base_bind_tac ``:unit`` >> conj_tac
       >- (match_mp_tac (full_beta write_base_nonwriting) >> prove_nonwrite_tac) >>
       gen_tac >> write_base_return_tac) >>
  IF_CASES_TAC
  >- (write_base_bind_tac ``:unit`` >> conj_tac
      >- (match_mp_tac (full_beta write_base_nonwriting) >> prove_nonwrite_tac) >>
      gen_tac >> write_base_return_tac) >>
  `has_salt ==> rest <> []` by
    (qpat_assum `~(LENGTH rest < _)` mp_tac >>
     Cases_on `has_salt` >> Cases_on `rest` >> simp[] >> Cases_on `ck` >> fs[]) >>
  `!e. (if has_salt then SOME (HD rest) else NONE) = SOME e ==> MEM e rest` by
    (Cases_on `has_salt` >> fs[] >> rw[rich_listTheory.HEAD_MEM]) >>
  Cases_on `ck` >>
  PURE_REWRITE_TAC [TypeBase.case_def_of ``:create_kind``, LET_THM, comp_ignore_bind_def] >> BETA_TAC >>
  all_tac >~ [`compile_raw_create`] >-
    (match_mp_tac (full_beta write_step_raw_create) >>
     ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
     gen_tac >> disch_tac >> first_assum match_mp_tac >> pop_assum mp_tac >>
     qpat_assum `has_salt ==> rest <> []` mp_tac >>
     Cases_on `has_salt` >> simp[MEM] >> rpt strip_tac >>
     imp_res_tac rich_listTheory.MEM_FRONT_NOT_NIL >>
     imp_res_tac rich_listTheory.MEM_LAST_NOT_NIL >> gvs[]) >>
  all_tac >~ [`compile_create_blueprint_args`] >-
    (`(if has_salt then TL rest else rest) <> []` by
       (qpat_x_assum `~(LENGTH rest < _)` mp_tac >>
        Cases_on `has_salt` >> Cases_on `rest` >>
        simp[TypeBase.case_def_of ``:create_kind``] >> Cases_on `t` >> simp[]) >>
     `!e. MEM e (if has_salt then TL rest else rest) ==> MEM e rest` by
       (Cases_on `has_salt` >> simp[listTheory.MEM_TL]) >>
     write_base_bind_tac ``:operand`` >>
     conj_tac >- write_lower_child_tac REFL_CLAUSE >>
     gen_tac >> write_base_bind_tac write_create_args_result >>
     conj_tac
     >- (match_mp_tac (full_beta write_step_blueprint_args) >>
         ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
         gen_tac >> disch_tac >> first_assum match_mp_tac >>
         drule listTheory.MEM_TL >> strip_tac >> simp[MEM]) >>
     qx_gen_tac `bp_args` >> PairCases_on `bp_args` >>
     PURE_REWRITE_TAC [pairTheory.UNCURRY] >> BETA_TAC >>
     write_base_bind_tac ``:operand`` >>
     conj_tac >- write_lower_child_tac REFL_CLAUSE >>
     gen_tac >> write_base_bind_tac ``:operand option`` >>
     conj_tac
     >- (match_mp_tac (full_beta write_step_create_salt) >>
         ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
         gen_tac >> disch_tac >> first_assum match_mp_tac >>
         qpat_assum `!e. _ ==> MEM e rest` drule >> simp[MEM]) >>
     gen_tac >> qmatch_goalsub_abbrev_tac `compile_create_blueprint_check (is_int_literal folded) _ _` >>
     write_bind_tac ``:operand`` `^blueprint_offset_post P first last func ce reserved folded` >>
     conj_tac >- (match_mp_tac (full_beta write_step_blueprint_offset) >>
         ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
         first_assum match_mp_tac >>
         simp[MEM] >> disj2_tac >> disj2_tac >>
         first_assum match_mp_tac >> simp[rich_listTheory.HEAD_MEM]) >>
     gen_tac >> write_bind_tac ``:operand`` `^stable_scalar_post P first last func ce reserved` >>
     conj_tac >- write_base_rule_tac write_step_guarded_blueprint_check >>
     gen_tac >> write_base_rule_tac write_step_blueprint_append) >>
  ntac 2 (write_base_bind_tac ``:operand`` >> conj_tac >- write_lower_child_tac REFL_CLAUSE >>
    gen_tac) >>
  TRY (write_base_bind_tac ``:operand`` >> conj_tac >- write_base_rule_tac write_step_create_proxy_buf >>
    gen_tac) >>
  (write_base_bind_tac ``:operand option`` >>
   conj_tac
   >- (match_mp_tac (full_beta write_step_create_salt) >>
       ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
       gen_tac >> disch_tac >> first_assum match_mp_tac >>
       qpat_assum `!e. _ ==> MEM e rest` drule >> simp[MEM]) >>
   gen_tac >> FIRST [write_base_rule_tac write_step_create_dispatch,
                     write_base_rule_tac write_step_create_copy])
QED


val write_expr_callback = ``\P first last func reserved E R cfn.
  !ce (ty:type) (e:expr). E ce /\ ~supported_expr_exists R e ==>
    ^write_child_step P first last func ce reserved (cfn ce ty e)``;

Triviality write_step_multi_exprs:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  (!e. MEM e es ==> ^write_child_step P first last func ce reserved
    (cfn cenv (expr_type e) e)) ==>
  ^(inst [alpha |-> ``:operand list``] write_base_step) P first last func ce reserved
    (compile_multi_exprs cfn cenv es)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  Induct_on `es` >> PURE_ONCE_REWRITE_TAC [exprLoweringTheory.compile_multi_exprs_def]
  >- (disch_tac >> write_base_return_tac) >>
  gen_tac >> PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >>
  disch_then (funpow 2 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  write_base_bind_tac ``:operand`` >> conj_tac >- write_lower_child_tac REFL_CLAUSE >>
  gen_tac >> write_base_bind_tac ``:operand list`` >>
  conj_tac
  >- (first_assum match_mp_tac >> ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
      gen_tac >> disch_tac >> first_assum match_mp_tac >> simp[MEM]) >>
  gen_tac >> write_base_return_tac
QED

Triviality write_step_raw_revert:
  ^(inst [alpha |-> ``:unit``] write_base_step) P first last func ce reserved
    (compile_raw_revert data)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  match_mp_tac (full_beta write_base_nonwriting) >>
  PURE_REWRITE_TAC [builtinSystemTheory.compile_raw_revert_def] >> rpt no_write_abi_basic_tac
QED

Triviality write_step_wrap_result:
  ^(inst [alpha |-> beta] write_base_step) P first last func ce reserved m ==>
  ^write_base_step P first last func ce reserved (\st. (f (FST (m st)), SND (m st)))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (CONJUNCTS_THEN ASSUME_TAC) >> PURE_REWRITE_TAC [pairTheory.SND] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> Cases_on `m st` >>
  PURE_ASM_REWRITE_TAC [pairTheory.FST, pairTheory.SND, pairTheory.PAIR_EQ] >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 kall_tac SUBST_ALL_TAC) ASSUME_TAC)) >>
  first_assum (qspecl_then [`issued`,`st`,`q`,`next`] match_mp_tac) >>
  ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC
QED

val write_pair_bind = GSYM (CONV_RULE (TOP_DEPTH_CONV ETA_CONV)
  (PURE_REWRITE_RULE [LET_THM] comp_bind_def));
fun write_result_wrap_tac (goal as (_, target)) =
  let
    val (st, mono) = dest_forall (lhand target)
    val (head, args) = strip_comb (rand (rand mono))
    val (rule, wrapper, result) =
      case args of
        [ty, result] =>
          if same_const head ``as_stack_val`` then
            (exprBopLoweringTheory.as_stack_val_pair, ``StackValue ^ty``, result)
          else raise ERR "write_result_wrap_tac" "Expected a stack result"
      | [ty, loc, result] =>
          if same_const head ``as_ptr_val`` then
            (exprBopLoweringTheory.as_ptr_val_pair,
              ``\v. LocatedValue ^ty (mk_ptr v ^loc)``, result)
          else raise ERR "write_result_wrap_tac" "Expected a pointer result"
      | _ => raise ERR "write_result_wrap_tac" "Expected a wrapped result"
    val action = if is_comb result andalso aconv (rand result) st
      then rator result else mk_abs (st, result)
    val wrap = Q.INST [`f` |-> `^wrapper`, `m` |-> `^action`]
      (INST_TYPE [alpha |-> ``:vyper_value``, beta |-> ``:operand``] write_step_wrap_result)
  in (PURE_REWRITE_TAC [rule] >> match_mp_tac (full_beta wrap)) goal end
  handle HOL_ERR _ => NO_TAC goal;

fun write_split_result_tac (goal as (_, target)) =
  let
    val mono = snd (strip_forall (lhand target))
    fun split t =
      if is_cond t then (#1 (dest_cond t), [COND_CLAUSES])
      else (let val (_, scrutinee, _) = TypeBase.dest_case t in
        (scrutinee, [TypeBase.case_def_of (type_of scrutinee)])
      end handle HOL_ERR err =>
        case strip_comb t of
          (operator, _::pair::_) =>
            if same_const operator ``UNCURRY`` then
              if is_var pair then (pair, [pairTheory.UNCURRY_DEF]) else split pair
            else raise HOL_ERR err
        | _ => raise HOL_ERR err)
    val (scrutinee, rules) = split (rand (rand mono))
  in if type_of scrutinee = bool then
      (DISJ_CASES_TAC (SPEC scrutinee BOOL_CASES_AX) >>
       qpat_assum `^scrutinee = _` (fn eq => PURE_REWRITE_TAC [eq, COND_CLAUSES])) goal
     else
     (Cases_on `^scrutinee` >>
      CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> PURE_REWRITE_TAC rules >>
      CONV_TAC (TOP_DEPTH_CONV BETA_CONV)) goal end
  handle HOL_ERR _ => NO_TAC goal;

fun normalize_write_action_tac (goal as (_, target)) =
  let
    val (_, mono) = dest_forall (lhand target)
    val action = rand (rand mono)
    fun normalize tm = (PURE_REWRITE_CONV
      [LET_THM, write_pair_bind, GSYM comp_return_def, pairTheory.UNCURRY_DEF,
       pairTheory.FST, pairTheory.SND] THENC
      TOP_DEPTH_CONV BETA_CONV) tm handle Conv.UNCHANGED => REFL tm
  in
    if aconv action (rhs (concl (normalize action))) then NO_TAC goal else
    CONV_TAC (LAND_CONV (BINDER_CONV (RAND_CONV (RAND_CONV normalize))) THENC
      RAND_CONV (funpow 4 BINDER_CONV
        (LAND_CONV (RAND_CONV (LAND_CONV (LAND_CONV normalize)))))) goal
  end handle HOL_ERR _ => NO_TAC goal;

fun write_base_program_tac extra rules =
  rpt (FIRST (extra @ [gen_tac,
    write_control_tac ``ce:compile_env`` rules,
    write_result_wrap_tac,
    normalize_write_action_tac,
    write_split_result_tac]));


fun write_call_in_context th =
  full_beta (Q.INST [`ce` |-> `ce:compile_env`, `cenv` |-> `ce:compile_env`,
    `last` |-> `last:compile_state`, `func` |-> `func:ir_function`,
    `first` |-> `first:compile_state`, `P` |-> `P:string -> num set`,
    `reserved` |-> `reserved:string -> instruction -> bool`,
    `cfn` |-> `cfn:compile_env -> type -> expr -> vyper_value compiler`] th);

Triviality write_step_call_children:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  (!ty e. ^write_child_step P first last func ce reserved (cfn ce ty e)) ==>
  (!ks es ret_ty. ^(inst [alpha |-> write_kwargs_result] write_base_step)
    P first last func ce reserved (compile_ext_call_kwargs cfn ce ret_ty ks es)) /\
  (!es tys kws. ^(inst [alpha |-> ``:vyper_value list``] write_base_step)
    P first last func ce reserved (compile_ext_call_args cfn ce kws tys es)) /\
  (!es. ^(inst [alpha |-> ``:operand list``] write_base_step)
    P first last func ce reserved (compile_multi_exprs cfn ce es))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 2 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  conj_tac
  >- (rpt gen_tac >> mp_tac (write_call_in_context
        (Q.INST [`ret_ty` |-> `ret_ty:type`] write_step_ext_call_kwargs)) >>
      impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then (qspecl_then [`ks`,`es`] mp_tac) >>
      impl_tac
      >- (rpt gen_tac >> disch_tac >> first_assum (MATCH_ACCEPT_TAC o SPEC_ALL)) >>
      disch_then ACCEPT_TAC) >>
  conj_tac
  >- (rpt gen_tac >> mp_tac (write_call_in_context
        (Q.INST [`kw_es` |-> `kws:expr list`] write_step_external_arg_snapshots)) >>
      impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then (qspecl_then [`es`,`tys`] mp_tac) >>
      impl_tac
      >- (gen_tac >> disch_tac >> first_assum (MATCH_ACCEPT_TAC o SPEC_ALL)) >>
      disch_then ACCEPT_TAC) >>
  gen_tac >> match_mp_tac (write_call_in_context write_step_multi_exprs) >>
  ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
  gen_tac >> disch_tac >> first_assum (MATCH_ACCEPT_TAC o SPEC_ALL)
QED

fun write_call_list_tac constant th =
  let val rule = CONV_RULE (REWR_CONV AND_IMP_INTRO)
        (full_beta (DISCH_ALL (SPEC_ALL (UNDISCH th))))
  in fn (goal as (_, target)) =>
    if same_const constant (fst (strip_comb (write_action target))) then
      (match_mp_tac rule >> conj_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
       rpt gen_tac >> disch_tac >>
       qpat_assum `!child aty. MEM child _ ==> _` (match_mp_tac o SPEC_ALL) >>
       imp_res_tac rich_listTheory.MEM_TAKE >> imp_res_tac rich_listTheory.MEM_DROP_IMP >>
       asm_simp_tac bool_ss [MEM]) goal
    else NO_TAC goal
  end;

val write_call_local_rules =
  map (fn th => close_write_tac (write_base_rule_tac th))
    [write_step_external_call_kwargs, write_step_send, write_step_raw_call_finish] @ [
  close_write_tac (match_mp_tac (full_beta write_base_nonwriting) >>
    MATCH_ACCEPT_TAC (no_write_or_invoke_emit_rule `GAS`)),
  close_write_tac (write_call_list_tac ``compile_ext_call_kwargs`` write_step_ext_call_kwargs),
  close_write_tac (write_call_list_tac ``compile_ext_call_args`` write_step_external_arg_snapshots),
  MATCH_ACCEPT_TAC (full_beta write_step_raw_revert),
  close_write_tac (write_lower_child_tac REFL_CLAUSE)];

fun write_on_bind constant tac (goal as (_, target)) =
  case strip_comb (write_action target) of
    (head, [source, _]) =>
      if same_const head ``comp_bind`` andalso same_const constant (fst (strip_comb source))
      then tac goal
      else NO_TAC goal
  | _ => NO_TAC goal
  handle HOL_ERR _ => NO_TAC goal;

val write_call_outbuf_tac =
  write_on_bind ``compile_raw_call_outbuf``
      (write_bind_tac write_create_args_result `\out. ^abi_pre (^raw_output_operands out)` >>
       conj_tac >- write_base_rule_tac write_step_raw_call_outbuf >>
       qx_gen_tac `output` >> PairCases_on `output` >>
       PURE_REWRITE_TAC [pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND] >> BETA_TAC);

val write_call_calldata_tac =
  write_on_bind ``compile_msg_data_to_memory``
      (abi_bind_tac write_create_args_result ``[output0; output1]:operand list`` >>
       conj_tac
       >- (abi_base_step_tac write_create_args_result ``[output0; output1]:operand list`` >>
           write_base_rule_tac write_step_msg_data_to_memory) >>
       qx_gen_tac `data_args` >> PairCases_on `data_args` >>
       PURE_REWRITE_TAC [pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND] >> BETA_TAC);

val write_call_log_buffer_tac =
  write_on_bind ``compile_alloc_buffer``
      (write_bind_tac ``:buffer`` `\buf. ^abi_pre [buf.buf_operand]` >>
       conj_tac
       >- (abi_consequence_tac ``:buffer`` `^abi_pre []` `\buf. ^abi_pre [buf.buf_operand]` >>
           write_base_rule_tac write_step_abi_alloc) >>
       qx_gen_tac `buf` >>
       abi_bind_tac ``:operand`` ``[buf.buf_operand]:operand list`` >>
       conj_tac
       >- (abi_base_step_tac ``:operand`` ``[buf.buf_operand]:operand list`` >>
           write_lower_child_tac REFL_CLAUSE) >>
       gen_tac >> abi_store_tac ``[buf.buf_operand]:operand list`` >>
       abi_consequence_tac ``:vyper_value`` `^write_base_invariant P first last func ce reserved`
         `\v. ^write_base_invariant P first last func ce reserved`);

val unfold_write_call = PURE_REWRITE_TAC [exprLoweringTheory.compile_call_def,
  listTheory.list_case_def, LET_THM] >> BETA_TAC;
val write_call_arg_cases = namedCases_on `args` ["", "arg rest"];
val write_call_two_arg_cases = write_call_arg_cases >> TRY (namedCases_on `rest` ["", "arg2 more"]);
val write_call_steps = write_base_program_tac
  [write_call_outbuf_tac, write_call_calldata_tac, write_call_log_buffer_tac] write_call_local_rules;

val writer_H1 = ``\E R ret_buf_label.
  !ce ty ann id es dflt.
    E ce /\ ~R (Call ty (IntCall ann id) es dflt) /\
    ret_buf_label
      (internal_fn_label (ce.ce_func_ids (nsid_to_string id))
        (nsid_to_string id) (ce.ce_func_param_types (nsid_to_string id))
        ce.ce_is_ctor) ==>
    ?rbs flags. ce.ce_func_info (nsid_to_string id) = (0,rbs,flags) /\ 0 < rbs``;

val writer_H2 = ``\E R ret_buf_label.
  !ce. E ce ==>
    (((!key. E (cenv_without_defaults ce key)) /\
      EVERY (\row. ~supported_exprs_exists R (SND row)) ce.ce_func_defaults) \/
     (!ty ann id es dflt e P first last func reserved.
       ~R (Call ty (IntCall ann id) es dflt) /\
       MEM e (omitted_defaults ce (nsid_to_string id) (LENGTH es)) /\
       ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
       fn_ptr_ok P func ==>
       ^write_child_step P first last func
         (cenv_without_defaults ce (nsid_to_string id)) reserved
         (compile_expr (cenv_without_defaults ce (nsid_to_string id))
           (expr_type e) e)))``;

val writer_H3 = ``\R.
  (!e. ~supported_expr_exists R e) \/ (!e. expr_short_builtin_root e ==> R e)``;

val writer_guards = ``\E R ret_buf_label.
  ^writer_H1 E R ret_buf_label /\ ^writer_H2 E R ret_buf_label /\
  ^writer_H3 R /\ ^writer_H4 E``;

Triviality write_step_call:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\ fn_ptr_ok P func /\
  ^writer_guards E R ret_buf_label /\ E ce /\ ~supported_expr_exists R (Call ann target args dflt) /\
  (!child env aty.
    expr_size child + cenv_defaults_size env <
      expr_size (Call ann target args dflt) + cenv_defaults_size ce /\
    E env /\ ~supported_expr_exists R child ==>
    ^write_child_step P first last func env reserved (compile_expr env aty child)) ==>
  ^write_child_step P first last func ce reserved
    (compile_call compile_expr ce ann ty target args dflt)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  qpat_assum `~supported_expr_exists R (Call _ _ _ _)`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC o PURE_REWRITE_RULE
      [supportedExprTraverseTheory.supported_expr_exists_def, DE_MORGAN_THM]) >>
  `!child aty. MEM child args ==> ^write_child_step P first last func ce reserved
     (compile_expr ce aty child)` by
    (CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
     map_every qx_gen_tac [`child`, `aty`] >> disch_tac >>
     qpat_assum `!child env aty. expr_size child + cenv_defaults_size env < _ /\ _ ==> _`
       (qspecl_then [`child`, `ce`, `aty`] match_mp_tac) >>
     asm_rewrite_tac[] >> conj_tac
     >- (drule exprCallBoundsTheory.expr_list_member_bound >> simp[vyperASTTheory.expr_size_def]) >>
     qpat_assum `~supported_exprs_exists R args` mp_tac >>
     SIMP_TAC bool_ss [supportedExprTraverseTheory.supported_exprs_exists_every,
       EXISTS_MEM, NOT_EXISTS_THM, DE_MORGAN_THM] >>
     disch_then (qspec_then `child` mp_tac) >> asm_rewrite_tac[]) >>
  pop_assum (assume_tac o full_beta) >>
  Cases_on `target`
  >- (rename1 `compile_call compile_expr ce ann ty (IntCall ack id) args dflt` >>
      match_mp_tac (full_beta write_step_internal_call) >>
      ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
      conj_tac
      >- (disch_tac >>
          qpat_assum `!env ty ann id es dflt. _ ==> ?rbs flags. env.ce_func_info _ = _ /\ _`
            (qspecl_then [`ce`, `ann`, `ack`, `id`, `args`, `dflt`] match_mp_tac) >>
          rpt conj_tac >> first_assum ACCEPT_TAC) >>
      conj_tac
      >- (qx_gen_tac `child` >> disch_tac >>
          qpat_assum `!child aty. MEM child args ==> _`
            (qspecl_then [`child`, `expr_type child`] (match_mp_tac o full_beta)) >>
          first_assum ACCEPT_TAC) >>
      qx_gen_tac `child` >> disch_tac >>
      qabbrev_tac `key = nsid_to_string id` >>
      qabbrev_tac `inner = cenv_without_defaults ce key` >>
      `!roots st. ^write_base_invariant P first last func inner reserved roots st =
                  ^write_base_invariant P first last func ce reserved roots st` by
        (CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> rpt gen_tac >>
         match_mp_tac (full_beta write_root_invariant_env_fields) >>
         simp[Abbr `inner`, exprLoweringTheory.cenv_without_defaults_def]) >>
      qpat_assum `!ce. E ce ==> _ \/ _` (qspec_then `ce` mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (DISJ_CASES_THEN STRIP_ASSUME_TAC)
      >- (`^write_child_step P first last func inner reserved
            (compile_expr inner (expr_type child) child)` by
            (CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> first_assum match_mp_tac >> rpt conj_tac
             >- (drule exprLoweringTheory.omitted_default_bound >> simp[Abbr `inner`])
             >- (simp[Abbr `inner`] >> first_assum ACCEPT_TAC) >>
             qpat_x_assum `MEM child (omitted_defaults _ _ _)` mp_tac >>
             PURE_REWRITE_TAC [exprLoweringTheory.omitted_defaults_def, LET_THM] >> BETA_TAC >>
             Cases_on `ALOOKUP ce.ce_func_defaults key` >> simp[] >>
             disch_then (assume_tac o MATCH_MP rich_listTheory.MEM_DROP_IMP) >>
             rename1 `ALOOKUP ce.ce_func_defaults key = SOME defaults` >>
             qpat_assum `EVERY _ ce.ce_func_defaults`
               (mp_tac o Q.SPEC `(key,defaults)` o REWRITE_RULE [EVERY_MEM]) >>
             disch_then (mp_tac o (fn th => MP th
               (MATCH_MP alistTheory.ALOOKUP_MEM (ASSUME ``ALOOKUP ce.ce_func_defaults key = SOME defaults``)))) >>
             simp[supportedExprTraverseTheory.supported_exprs_exists_every, EXISTS_MEM, NOT_EXISTS_THM] >>
             disch_then (qspec_then `child` mp_tac) >> asm_rewrite_tac[]) >>
          qpat_assum `!roots st. _ = _` (fn eq =>
            first_assum (ACCEPT_TAC o PURE_REWRITE_RULE [full_beta eq] o full_beta))) >>
      qpat_assum `!ty ann id es dflt e P first last func reserved. _`
        (qspecl_then [`ann`, `ack`, `id`, `args`, `dflt`, `child`, `P`,
          `first`, `last`, `func`, `reserved`] mp_tac) >>
      qpat_assum `Abbrev (key = _)` (fn key_eq =>
        qpat_assum `Abbrev (inner = _)` (fn inner_eq =>
          qpat_assum `!roots st. _ = _` (fn eq =>
            PURE_REWRITE_TAC (map (GSYM o REWRITE_RULE [markerTheory.Abbrev_def])
              [key_eq, inner_eq] @ [full_beta eq])))) >>
      asm_rewrite_tac[])
  >- (qmatch_goalsub_rename_tac `ExtCall _ _ signature _` >> PairCases_on `signature` >>
      write_call_arg_cases >> unfold_write_call >|
      [write_call_steps, normalize_write_action_tac >>
       write_control_tac ``ce:compile_env`` write_call_local_rules >|
       [write_call_steps, gen_tac >>
        write_control_tac ``ce:compile_env`` write_call_local_rules >|
        [write_call_steps, gen_tac >>
         write_control_tac ``ce:compile_env`` write_call_local_rules >|
         [write_call_steps, write_call_steps]]]])
  >- (write_call_two_arg_cases >> TRY (Cases_on `more` >> TRY (Cases_on `t`)) >>
      unfold_write_call >| [write_call_steps, write_call_steps, write_call_steps,
        write_call_steps, write_call_steps])
  >- (qpat_x_assum `!env. E env ==> _ \/ _` (K ALL_TAC) >>
      qpat_x_assum `!child env aty. expr_size child + cenv_defaults_size env < _ /\ _ ==> _`
        (K ALL_TAC) >>
      write_call_two_arg_cases >> unfold_write_call >|
      [write_call_steps,
       normalize_write_action_tac >> write_call_steps,
       PURE_REWRITE_TAC [listTheory.list_case_def] >> normalize_write_action_tac >>
       write_control_tac ``ce:compile_env`` write_call_local_rules >|
       [write_call_steps, gen_tac >>
        write_control_tac ``ce:compile_env`` write_call_local_rules >|
        [write_call_steps, gen_tac >>
         write_control_tac ``ce:compile_env`` write_call_local_rules >|
         [write_call_steps, gen_tac >>
          write_control_tac ``ce:compile_env`` write_call_local_rules >|
          [write_call_steps, gen_tac >>
           write_control_tac ``ce:compile_env`` write_call_local_rules >|
           [write_call_steps, write_call_steps]]]]]])
  >- (write_call_arg_cases >> unfold_write_call >|
      [write_call_steps, normalize_write_action_tac >>
       write_control_tac ``ce:compile_env`` write_call_local_rules >|
       [write_call_steps, gen_tac >>
        write_control_tac ``ce:compile_env`` write_call_local_rules >|
        [write_call_steps, write_call_steps]]])
  >- (write_call_two_arg_cases >> TRY (Cases_on `more`) >> unfold_write_call >|
      [write_call_steps, write_call_steps, write_call_steps, write_call_steps] >>
      match_mp_tac (full_beta write_step_multi_exprs) >>
      ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
      qx_gen_tac `child` >>
      Cases_on `arg` >>
      CONV_TAC (LAND_CONV (SIMP_CONV bool_ss [exprLoweringTheory.raw_log_topic_exprs_def, MEM])) >>
      PURE_REWRITE_TAC [IMP_CLAUSES] >>
      rename1 `raw_log_topic_exprs (Builtin topic_ann bi es)` >>
      Cases_on `bi` >>
      CONV_TAC (LAND_CONV (SIMP_CONV bool_ss [exprLoweringTheory.raw_log_topic_exprs_def, MEM])) >>
      PURE_REWRITE_TAC [IMP_CLAUSES] >>
      disch_tac >>
      qpat_assum `!child env aty. expr_size child + cenv_defaults_size env < _ /\ _ ==> _`
        (qspecl_then [`child`, `ce`, `expr_type child`] match_mp_tac) >>
      (conj_tac
       >- (drule exprCallBoundsTheory.expr_list_member_bound >>
           simp[vyperASTTheory.expr_size_def, listTheory.list_size_def]) >>
       conj_tac >- first_assum ACCEPT_TAC >>
       qpat_assum `~supported_exprs_exists R [Builtin _ _ es; _]` mp_tac >>
       SIMP_TAC bool_ss [supportedExprTraverseTheory.supported_expr_exists_def, DE_MORGAN_THM] >>
       strip_tac >> qpat_assum `~supported_exprs_exists R es` mp_tac >>
       SIMP_TAC bool_ss [supportedExprTraverseTheory.supported_exprs_exists_every,
         EXISTS_MEM, NOT_EXISTS_THM, DE_MORGAN_THM] >>
       disch_then (qspec_then `child` mp_tac) >> SIMP_TAC bool_ss [ASSUME ``MEM (child:expr) es``]))
  >- (write_call_two_arg_cases >> unfold_write_call >> write_call_steps)
  >- (write_call_two_arg_cases >> unfold_write_call >>
      PURE_REWRITE_TAC [builtinSystemTheory.compile_selfdestruct_def] >> write_call_steps) >>
  unfold_write_call >> PURE_REWRITE_TAC [exprBopLoweringTheory.as_stack_val_pair] >>
  match_mp_tac (full_beta (Q.INST [`f` |-> `StackValue rt`]
    (INST_TYPE [alpha |-> ``:vyper_value``, beta |-> ``:operand``] write_step_wrap_result))) >>
  match_mp_tac (full_beta write_step_create_call) >>
  ntac 3 (conj_tac >- first_assum ACCEPT_TAC) >>
  qx_gen_tac `child` >> disch_tac >>
  qpat_assum `!e aty. MEM e args ==> _`
    (qspecl_then [`child`, `expr_type child`] match_mp_tac) >>
  first_assum ACCEPT_TAC
QED

val write_builtin_callback = ``\P first last func reserved E R bfn.
  !ce (rt:type) (ty:type) (bi:builtin) (args:expr list).
    E ce /\ ~supported_exprs_exists R args /\
    ((!e. ~supported_expr_exists R e) \/ builtin_arity bi <= LENGTH args) ==>
    ^write_child_step P first last func ce reserved (bfn ce rt ty bi args)``;

val write_type_callback = ``\P first last func reserved E R tfn.
  !ce (rt:type) (ty:type) (tb:type_builtin) (out:type) (args:expr list).
    E ce /\ ~supported_exprs_exists R args /\
    ((!e. ~supported_expr_exists R e) \/ type_builtin_arity tb <= LENGTH args) ==>
    ^write_child_step P first last func ce reserved (tfn ce rt ty tb out args)``;

val write_child_at = ``\P first last func ce reserved (m:vyper_value compiler) st.
  ci_mono st (SND (m st)) /\
  !roots. ^write_base_invariant P first last func ce reserved roots st /\
    ci_mono (SND (m st)) last ==>
    ?roots'. ^REL roots roots' /\
      ^write_base_invariant P first last func ce reserved roots' (SND (m st))``;

Triviality write_child_all_states:
  ^write_child_step P first last func ce reserved m <=>
  !st. ^write_child_at P first last func ce reserved m st
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> eq_tac >> disch_tac
  >- (gen_tac >> conj_tac >- (first_assum (MATCH_ACCEPT_TAC o SPEC_ALL o CONJUNCT1)) >>
      gen_tac >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
      Cases_on `m st` >> PURE_REWRITE_TAC [pairTheory.SND] >>
      first_assum (qspecl_then [`issued`,`st`,`q`,`r`] match_mp_tac o CONJUNCT2) >>
      ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
      first_assum (ACCEPT_TAC o PURE_REWRITE_RULE [pairTheory.SND])) >>
  conj_tac >- (gen_tac >> first_assum (ACCEPT_TAC o CONJUNCT1 o Q.SPEC `st`)) >>
  rpt gen_tac >>
  disch_then (funpow 2 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  first_assum (mp_tac o Q.SPEC `issued` o CONJUNCT2 o Q.SPEC `st`) >>
  qpat_assum `m st = (v,next)` (fn eq => PURE_REWRITE_TAC [eq,pairTheory.SND]) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED

Triviality write_child_invalid:
  ^write_child_step P first last func ce reserved (invalid_expr_call ty)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  PURE_REWRITE_TAC [exprCallBoundsTheory.invalid_expr_call_def, LET_THM] >> BETA_TAC >>
  write_base_program_tac [] []
QED

val write_body_rules = ``\P first last func reserved E R ret_buf_label.
  ^writer_guards E R ret_buf_label /\
  (!cfn bfn tfn ce ty e.
    ^write_expr_callback P first last func reserved E R cfn /\
    ^write_builtin_callback P first last func reserved E R bfn /\
    ^write_type_callback P first last func reserved E R tfn /\
    E ce /\ ~supported_expr_exists R e /\
    (!ann target args dflt. e <> Call ann target args dflt) ==>
    ^write_child_step P first last func ce reserved
      (compile_expr_body cfn bfn tfn ce ty e)) /\
  (!cfn ce rt ty bi args.
    ^write_expr_callback P first last func reserved E R cfn /\
    E ce /\ ~supported_exprs_exists R args /\
    ((!e. ~supported_expr_exists R e) \/ builtin_arity bi <= LENGTH args) ==>
    ^write_child_step P first last func ce reserved
      (compile_builtin_dispatch_body cfn ce rt ty bi args)) /\
  (!cfn ce rt ty tb out args.
    ^write_expr_callback P first last func reserved E R cfn /\
    E ce /\ ~supported_exprs_exists R args /\
    ((!e. ~supported_expr_exists R e) \/ type_builtin_arity tb <= LENGTH args) ==>
    ^write_child_step P first last func ce reserved
      (compile_type_builtin_dispatch_body cfn ce rt ty tb out args))``;

Triviality write_steps_from_expr_bodies:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\ fn_ptr_ok P func /\
  ^write_body_rules P first last func reserved E R ret_buf_label ==>
  ^write_expr_callback P first last func reserved E R compile_expr /\
  ^write_builtin_callback P first last func reserved E R compile_builtin_dispatch /\
  ^write_type_callback P first last func reserved E R compile_type_builtin_dispatch
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  PURE_REWRITE_TAC [full_beta write_child_all_states] >>
  Ho_Rewrite.PURE_ONCE_REWRITE_TAC [GSYM RIGHT_FORALL_IMP_THM] >>
  ho_match_mp_tac exprLoweringTheory.compile_expr_raw_ind >>
  rpt conj_tac >> rpt gen_tac >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  rpt gen_tac >>
  PURE_ONCE_REWRITE_TAC [exprLoweringTheory.compile_expr_raw_def] >> BETA_TAC >>
  PURE_REWRITE_TAC [COND_CLAUSES] >>
  TRY (qmatch_goalsub_rename_tac `compile_expr_body _ _ _ _ _ e` >>
       Cases_on `?ann target args dflt. e = Call ann target args dflt`) >>
  TRY (qpat_x_assum `?ann target args dflt. e = Call ann target args dflt`
        (REPEAT_TCL CHOOSE_THEN SUBST_ALL_TAC)) >>
  all_tac >~ [`compile_expr_body _ _ _ _ _ (Call _ _ _ _)`] >-
    (PURE_ONCE_REWRITE_TAC [exprLoweringTheory.compile_expr_body_def] >>
     PURE_REWRITE_TAC [vyperASTTheory.expr_case_def, vyperASTTheory.expr_type_def, LET_THM] >>
     BETA_TAC >> PURE_REWRITE_TAC [exprCallbackContractsTheory.compile_call_child_calls] >>
     CONV_TAC (DEPTH_CONV ETA_CONV) >>
     match_mp_tac (Ho_Rewrite.PURE_ONCE_REWRITE_RULE [GSYM RIGHT_FORALL_IMP_THM]
       (PURE_REWRITE_RULE [full_beta write_child_all_states] (full_beta write_step_call))) >>
     ntac 3 (conj_tac >- first_assum ACCEPT_TAC) >>
     conj_tac >- (rpt conj_tac >| [first_assum ACCEPT_TAC,
       qpat_assum `!env. E env ==> _ \/ _`
         (ACCEPT_TAC o PURE_REWRITE_RULE [full_beta write_child_all_states]),
       first_assum ACCEPT_TAC, first_assum ACCEPT_TAC]) >>
     ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
     qx_genl_tac [`child`, `env`, `aty`] >>
     disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
     qx_gen_tac `child_st` >>
     qpat_assum `!e env aty st. _ ==> _ ==> ci_mono st (SND (compile_expr env aty e st)) /\ _`
       (qspecl_then [`child`, `env`, `aty`, `child_st`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  FIRST_ASSUM (fn th => match_mp_tac (Ho_Rewrite.PURE_ONCE_REWRITE_RULE
    [GSYM RIGHT_FORALL_IMP_THM] (PURE_REWRITE_RULE [full_beta write_child_all_states] th))) >>
  rpt conj_tac >>
  FIRST [first_assum ACCEPT_TAC,
    rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >> rpt gen_tac >>
    PURE_REWRITE_TAC [exprCallBoundsTheory.expr_child_callback_def,
      exprCallBoundsTheory.builtin_child_callback_def, exprCallBoundsTheory.type_child_callback_def] >>
    BETA_TAC >> PURE_REWRITE_TAC [full_beta write_child_all_states] >>
    rpt (FIRST [write_split_result_tac,
      CHANGED_TAC (PURE_REWRITE_TAC [COND_CLAUSES])]) >>
    FIRST [qpat_assum `e = Call ann target args dflt` (fn eq =>
        qpat_assum `~(?ann target args dflt. e = Call ann target args dflt)`
          (fn th => qmatch_rename_tac `F` >>
            (irule o NOT_ELIM) th >>
            map_every EXISTS_TAC (snd (strip_comb (rhs (concl eq)))) >> ACCEPT_TAC eq)),
      MATCH_ACCEPT_TAC (SPEC_ALL (PURE_REWRITE_RULE [full_beta write_child_all_states]
         (full_beta write_child_invalid))),
      FIRST_ASSUM (fn th => close_write_tac (
        MATCH_MP_TAC (CONV_RULE (STRIP_QUANT_CONV (REWR_CONV AND_IMP_INTRO))
          (PURE_REWRITE_RULE [NOT_CLAUSES, AND_CLAUSES, IMP_CLAUSES] th)) >>
        conj_tac >- first_assum (ACCEPT_TAC o EQT_ELIM) >>
        rpt conj_tac >> first_assum ACCEPT_TAC))]]
QED


Triviality no_write_merge_else_edge:
  !xs ys. ^(inst [alpha |-> ``:string option list``] instruction_suffix_step) (^no_write_or_invoke) (merge_else_edge xs ys)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> Induct
  >- (Cases >> PURE_REWRITE_TAC [exprLoweringTheory.merge_else_edge_def] >> (rpt no_write_abi_basic_tac)) >>
  gen_tac >> Cases >> PURE_ONCE_REWRITE_TAC [exprLoweringTheory.merge_else_edge_def]
  >- (rpt no_write_abi_basic_tac) >>
  PURE_REWRITE_TAC [comp_ignore_bind_def] >>
  match_mp_tac (full_beta instruction_suffix_bind) >> conj_tac
  >- (IF_CASES_TAC >> rpt no_write_abi_basic_tac) >>
  gen_tac >> BETA_TAC >> match_mp_tac (full_beta instruction_suffix_bind) >> conj_tac
  >- first_assum MATCH_ACCEPT_TAC >>
  gen_tac >> BETA_TAC >> (rpt no_write_abi_basic_tac)
QED

Triviality no_write_merge_then_edge:
  !xs ys. ^(inst [alpha |-> ``:unit``] instruction_suffix_step) (^no_write_or_invoke) (merge_then_edge xs ys)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> Induct
  >- (Cases >> PURE_REWRITE_TAC [exprLoweringTheory.merge_then_edge_def] >> (rpt no_write_abi_basic_tac)) >>
  gen_tac >> Cases_on `h` >> Cases >>
  PURE_ONCE_REWRITE_TAC [exprLoweringTheory.merge_then_edge_def] >>
  PURE_REWRITE_TAC [comp_ignore_bind_def] >>
  FIRST [(rpt no_write_abi_basic_tac), first_assum MATCH_ACCEPT_TAC,
    (match_mp_tac (full_beta instruction_suffix_bind) >> conj_tac >- (rpt no_write_abi_basic_tac) >>
     gen_tac >> BETA_TAC >> first_assum MATCH_ACCEPT_TAC)]
QED

Triviality no_write_subscript_read:
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke) (loader arr) ==>
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke)
    (compile_array_subscript arr idx dynamic static_count width elem_size signed loader)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> disch_tac >>
  Cases_on `dynamic` >> Cases_on `signed` >>
  PURE_REWRITE_TAC [exprLoweringTheory.compile_array_subscript_def, COND_CLAUSES, LET_THM,
    comp_ignore_bind_def] >> BETA_TAC >>
  rpt (FIRST [first_assum ACCEPT_TAC,
    MATCH_ACCEPT_TAC (no_write_or_invoke_emit_rule `SLT`), no_write_abi_basic_tac])
QED

val write_support_terms = REWRITE_RULE
  [supportedExprTraverseTheory.supported_expr_exists_def, DE_MORGAN_THM];

val write_guarded_child_tac =
  qpat_assum `!env aty e. E env /\ ~supported_expr_exists R e ==> _`
    (match_mp_tac o SPEC_ALL) >>
  conj_tac >> first_assum ACCEPT_TAC;

Triviality write_step_subscript:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  (!env aty e. E env /\ ~supported_expr_exists R e ==>
    ^write_child_step P first last func env reserved (cfn env aty e)) /\
  E ce /\ ~supported_expr_exists R (Subscript rt src idx) ==>
  ^write_child_step P first last func ce reserved (compile_subscript cfn ce rt ty src idx)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  qpat_assum `~supported_expr_exists R _` (STRIP_ASSUME_TAC o write_support_terms) >>
  PURE_REWRITE_TAC [exprLoweringTheory.compile_subscript_def, LET_THM] >> BETA_TAC >>
  write_base_bind_tac ``:vyper_value`` >> conj_tac >- write_guarded_child_tac >>
  gen_tac >> write_base_bind_tac ``:vyper_value`` >>
  conj_tac >- (IF_CASES_TAC >> FIRST [write_base_return_tac, write_base_rule_tac write_step_snapshot_value]) >>
  qx_gen_tac `base_value` >>
  Cases_on `place_type ce src` >>
  TRY (rename1 `place_type ce src = ValPT base_type` >> Cases_on `base_type`) >>
  rpt (CHANGED_TAC (PURE_REWRITE_TAC [TypeBase.case_def_of ``:place_ty``,
    TypeBase.case_def_of ``:type``, LET_THM] >> BETA_TAC)) >>
  all_tac >~ [`lower_mapping_key`] >-
    (write_base_bind_tac ``:operand`` >>
     conj_tac
     >- (match_mp_tac (full_beta write_step_lower_mapping_key) >>
         ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
         write_guarded_child_tac) >>
     gen_tac >> write_base_bind_tac ``:operand`` >>
     conj_tac
     >- (abi_consequence_tac ``:operand`` `^write_base_invariant P first last func ce reserved`
           `\v. ^write_at P first last func ce reserved v` >>
         write_base_rule_tac write_step_compile_mapping_subscript) >>
     gen_tac >> write_base_return_tac) >>
  PURE_REWRITE_TAC [exprLoweringTheory.compile_tuple_subscript_def] >>
  write_base_program_tac [] [
    close_write_tac (match_mp_tac (full_beta write_step_lower_value) >>
      ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >> write_guarded_child_tac),
    close_write_tac (match_mp_tac (full_beta write_base_nonwriting) >>
      match_mp_tac (full_beta no_write_subscript_read) >>
      MATCH_ACCEPT_TAC (full_beta no_write_or_invoke_ptr_load))]
QED

Triviality write_step_attribute:
  (!env aty e. E env /\ ~supported_expr_exists R e ==>
    ^write_child_step P first last func env reserved (cfn env aty e)) /\
  E ce /\ ~supported_expr_exists R (Attribute rt src field_name) ==>
  ^write_child_step P first last func ce reserved (compile_attribute cfn ce rt ty src field_name)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  qpat_assum `~supported_expr_exists R _` (STRIP_ASSUME_TAC o write_support_terms) >>
  PURE_REWRITE_TAC [exprLoweringTheory.compile_attribute_def, LET_THM] >>
  BETA_TAC >> write_base_program_tac [] [write_guarded_child_tac]
QED

Triviality write_step_name:
  ^write_child_step P first last func ce reserved (compile_name_vv ce ty name)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  PURE_REWRITE_TAC [exprLoweringTheory.compile_name_vv_def, comp_ignore_bind_def] >>
  write_base_program_tac [] []
QED


val write_expr_body_rules = [
  MATCH_ACCEPT_TAC (full_beta write_step_name),
  close_write_tac (write_base_rule_tac write_step_unwrap_value),
  close_write_tac (write_base_rule_tac write_step_ifexp_arm),
  close_write_tac (write_lower_child_tac REFL_CLAUSE),
  close_write_tac (match_mp_tac (full_beta write_base_nonwriting) >>
    FIRST [MATCH_ACCEPT_TAC (full_beta no_write_merge_else_edge),
      MATCH_ACCEPT_TAC (full_beta no_write_merge_then_edge)])];

Triviality write_names_builtin_shapes:
  names_builtin bi args ==>
    (?ta a tb b tm m. bi = AddMod /\ args = [Name ta a; Name tb b; Name tm m]) \/
    (?ta a tb b tm m. bi = MulMod /\ args = [Name ta a; Name tb b; Name tm m]) \/
    (?ta a tb b. bi = PowMod256 /\ args = [Name ta a; Name tb b])
Proof
  map_every qid_spec_tac [`args`,`bi`] >>
  recInduct exprSimHypsDefsTheory.names_builtin_ind >>
  simp[exprSimHypsDefsTheory.names_builtin_def] >>
  metis_tac[]
QED

Triviality write_expr_body_names_paths:
  (compile_expr_body cfn bfn tfn ce ty (Builtin rt AddMod [Name ta a; Name tb b; Name tm m]) st =
    compile_addmod_names ce rt ta a tb b tm m st) /\
  (compile_expr_body cfn bfn tfn ce ty (Builtin rt MulMod [Name ta a; Name tb b; Name tm m]) st =
    compile_mulmod_names ce rt ta a tb b tm m st) /\
  (compile_expr_body cfn bfn tfn ce ty (Builtin rt PowMod256 [Name ta a; Name tb b]) st =
    compile_powmod256_names ce rt ta a tb b st)
Proof
  simp[exprLoweringTheory.compile_expr_body_def, vyperASTTheory.expr_type_def]
QED

fun write_dispatch_guard_tac root =
  qpat_assum `(!e. ~supported_expr_exists R e) \/ (!e. expr_short_builtin_root e ==> R e)`
    DISJ_CASES_TAC
  >- (DISJ1_TAC >> first_assum ACCEPT_TAC) >>
  DISJ2_TAC >> REWRITE_TAC [GSYM arithmeticTheory.NOT_LESS] >>
  disch_tac >>
  qpat_assum `!e. expr_short_builtin_root e ==> R e` (mp_tac o SPEC root) >>
  impl_tac
  >- (simp[ctorCallFreeExprTheory.expr_short_builtin_root_def] >> first_assum ACCEPT_TAC) >>
  disch_then (fn th => qpat_assum `~R ^root` (CONTR_TAC o C MP th o NOT_ELIM));

Triviality write_step_expr_builtin:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  ^writer_guards E R ret_buf_label /\
  ^write_builtin_callback P first last func reserved E R bfn /\
  E ce /\ ~supported_expr_exists R (Builtin rt bi args) ==>
  ^write_child_step P first last func ce reserved (compile_expr_body cfn bfn tfn ce ty (Builtin rt bi args))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  Cases_on `names_builtin bi args`
  >- (drule write_names_builtin_shapes >>
      disch_then strip_assume_tac >> rpt BasicProvers.VAR_EQ_TAC >>
      PURE_REWRITE_TAC [write_expr_body_names_paths, exprLoweringTheory.compile_addmod_names_def,
        exprLoweringTheory.compile_mulmod_names_def, exprLoweringTheory.compile_powmod256_names_def,
        builtinMathTheory.compile_addmod_def, builtinMathTheory.compile_mulmod_def,
        builtinMathTheory.compile_pow_mod256_def, comp_ignore_bind_def] >>
      write_base_program_tac [] write_expr_body_rules >>
      match_mp_tac (full_beta write_base_nonwriting) >>
      FIRST (map (MATCH_ACCEPT_TAC o no_write_or_invoke_emit_rule) [`ADDMOD`, `MULMOD`, `Exp`])) >>
  qpat_assum `~names_builtin _ _` (fn th =>
    PURE_REWRITE_TAC [MATCH_MP exprSimHypsDefsTheory.compile_expr_body_builtin_dispatch th]) >>
  qpat_assum `!ce rt ty bi args. _ ==> _` (match_mp_tac o SPEC_ALL) >>
  qpat_assum `~supported_expr_exists R (Builtin rt bi args)`
    (STRIP_ASSUME_TAC o REWRITE_RULE [supportedExprTraverseTheory.supported_expr_exists_def,
      DE_MORGAN_THM]) >>
  rpt conj_tac >| [first_assum ACCEPT_TAC, first_assum ACCEPT_TAC,
    write_dispatch_guard_tac ``Builtin rt bi args``]
QED

val write_unfold_expr = PURE_REWRITE_TAC [exprLoweringTheory.compile_expr_body_def,
  vyperASTTheory.expr_case_def, vyperASTTheory.expr_type_def, LET_THM, comp_ignore_bind_def] >> BETA_TAC;

Triviality write_step_expr_body:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\ fn_ptr_ok P func /\
  ^writer_guards E R ret_buf_label /\
  ^write_expr_callback P first last func reserved E R cfn /\
  ^write_builtin_callback P first last func reserved E R bfn /\
  ^write_type_callback P first last func reserved E R tfn /\
  E ce /\ ~supported_expr_exists R e /\
  (!ann target args dflt. e <> Call ann target args dflt) ==>
  ^write_child_step P first last func ce reserved (compile_expr_body cfn bfn tfn ce ty e)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  Cases_on `e` >>
  TRY (close_write_tac (write_base_rule_tac write_step_expr_builtin)) >>
  qpat_assum `~supported_expr_exists R _` (STRIP_ASSUME_TAC o write_support_terms) >>
  all_tac >~ [`compile_expr_body _ _ _ _ _ (TypeBuiltin _ _ _ _)`] >-
    (write_unfold_expr >>
     qpat_assum `!env rt aty (tb:type_builtin) out args. _ ==> _` (match_mp_tac o SPEC_ALL) >>
     ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
     qpat_assum `~supported_expr_exists R (TypeBuiltin rt tb out args)` (fn guard =>
       write_dispatch_guard_tac (rand (dest_neg (concl guard))))) >>
  write_unfold_expr >>
  all_tac >~ [`compile_literal_vv`] >-
    (abi_consequence_tac ``:vyper_value`` `^write_base_invariant P first last func ce reserved`
        `^write_literal_post P first last func ce reserved` >>
     write_base_rule_tac write_step_literal_vv) >>
  all_tac >~ [`compile_attribute`] >-
    (write_base_rule_tac write_step_attribute) >>
  all_tac >~ [`compile_subscript`] >-
    (write_base_rule_tac write_step_subscript) >>
  all_tac >~ [`compile_call`] >-
    (qpat_assum `~supported_expr_exists R (Call ann target args dflt)` (fn guard =>
       let val root = rand (dest_neg (concl guard))
       in qpat_assum `!a k xs d. ^root <> Call a k xs d`
         (fn th => CONTR_TAC (MP (NOT_ELIM (SPECL (snd (strip_comb root)) th)) (REFL root)))
       end)) >>
  all_tac >~ [`compile_struct_lit`] >-
    (normalize_write_action_tac >>
     write_bind_tac ``:buffer`` `\allocated. ^write_at P first last func ce reserved allocated.buf_operand` >>
     conj_tac >- write_base_rule_tac write_step_alloc_buffer >>
     qx_gen_tac `allocated` >>
     rename1 `compile_struct_lit cfn ce (StructT name) fields allocated.buf_operand 0` >>
     write_bind_tac ``:operand``
       `\out. ^write_at P first last func ce reserved allocated.buf_operand` >>
     conj_tac
     >- (mp_tac (write_call_in_context (Q.INST [
           `buf` |-> `allocated.buf_operand`, `ty` |-> `StructT name`]
           write_step_struct_lit)) >>
         impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
         disch_then (qspecl_then [`fields`,`0`] mp_tac) >>
         impl_tac >-
           (gen_tac >> disch_tac >>
            qpat_assum `!env aty e. E env /\ ~supported_expr_exists R e ==> _`
              (match_mp_tac o SPEC_ALL) >>
            conj_tac >- first_assum ACCEPT_TAC >>
            qpat_x_assum `MEM e (MAP SND fields)` (STRIP_ASSUME_TAC o REWRITE_RULE [MEM_MAP]) >>
            BasicProvers.VAR_EQ_TAC >>
            qpat_assum `~supported_fields_exists R fields` (mp_tac o REWRITE_RULE
              [supportedExprTraverseTheory.supported_fields_exists_every, listTheory.NOT_EXISTS,
               EVERY_MEM, combinTheory.o_DEF]) >> BETA_TAC >>
            disch_then (match_mp_tac o SPEC_ALL) >> first_assum ACCEPT_TAC) >>
         disch_then ACCEPT_TAC) >>
     gen_tac >> abi_consequence_tac ``:vyper_value``
       `^write_base_invariant P first last func ce reserved`
       `\v. ^write_base_invariant P first last func ce reserved` >>
     write_base_program_tac [] []) >>
  all_tac >~ [`compile_dynarray_pop`] >-
    (normalize_write_action_tac >>
     write_bind_tac ``:operand # data_location option # place_ty option``
       `\out. ^write_at P first last func ce reserved (FST out)` >>
     conj_tac
     >- (match_mp_tac (full_beta write_step_compile_get_target_ptr) >>
         ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
         gen_tac >> disch_tac >>
         qpat_assum `!env aty e. E env /\ ~supported_expr_exists R e ==> _`
           (match_mp_tac o SPEC_ALL) >>
         conj_tac >- first_assum ACCEPT_TAC >>
         qpat_assum `~supported_target_exists R _`
           (mp_tac o REWRITE_RULE [supportedExprTraverseTheory.supported_target_exists_indices,
             listTheory.NOT_EXISTS, EVERY_MEM, combinTheory.o_DEF]) >> BETA_TAC >>
         disch_then (match_mp_tac o SPEC_ALL) >> first_assum ACCEPT_TAC) >>
     qx_gen_tac `place` >> PairCases_on `place` >>
     rpt (CHANGED_TAC (PURE_REWRITE_TAC [pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND] >> BETA_TAC)) >>
     TRY normalize_write_action_tac >>
     write_bind_tac ``:operand`` `\out. ^write_at P first last func ce reserved out` >>
     conj_tac >- write_base_rule_tac write_step_dynarray_pop >>
     gen_tac >> abi_consequence_tac ``:vyper_value``
       `^write_base_invariant P first last func ce reserved`
       `\v. ^write_base_invariant P first last func ce reserved` >>
     write_base_program_tac [] []) >>
  all_tac >~ [`merge_else_edge`] >-
    (normalize_write_action_tac >>
     write_base_bind_tac ``:operand`` >>
     conj_tac >- (match_mp_tac (full_beta write_step_lower_value) >>
       ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >> write_guarded_child_tac) >>
     gen_tac >>
     write_base_program_tac [] (write_guarded_child_tac::write_expr_body_rules)) >>
  write_base_program_tac [] write_expr_body_rules
QED

fun readonly_emit_tac (goal as (_, target)) =
  let
    val (states, step) = strip_forall target
    val action = rator (rand (rand (lhand step)))
  in
    case strip_comb action of
      (op_emit, [opcode, _]) =>
        if same_const op_emit ``emit_op`` andalso is_const opcode then
          let val rule = no_write_or_invoke_emit_rule `^opcode`
          in MATCH_ACCEPT_TAC (if null states then SPEC_ALL rule else rule) goal end
        else NO_TAC goal
    | _ => NO_TAC goal
  end handle HOL_ERR _ => NO_TAC goal;

Triviality no_write_small_builtins:
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke) (compile_env_var item) /\
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke) (compile_invert v ty ce) /\
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke) (compile_neg v ty) /\
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke) (compile_builtin_len ctor imm v loc) /\
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke) compile_builtin_calldatasize /\
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke) (compile_builtin_abs v)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  rpt conj_tac >| [
    Cases_on `item` >> PURE_REWRITE_TAC [exprLoweringTheory.compile_env_var_def] >>
      rpt (FIRST [readonly_emit_tac, no_write_abi_basic_tac]),
    Cases_on `ty` >> PURE_REWRITE_TAC [exprLoweringTheory.compile_invert_def, LET_THM] >>
      BETA_TAC >> rpt (FIRST [readonly_emit_tac, no_write_abi_basic_tac]),
    Cases_on `type_bounds ty` >> PURE_ASM_REWRITE_TAC [exprLoweringTheory.compile_neg_def,
      LET_THM, pairTheory.UNCURRY, comp_ignore_bind_def] >> BETA_TAC >> rpt (FIRST [readonly_emit_tac, no_write_abi_basic_tac]),
    PURE_REWRITE_TAC [builtinSimpleTheory.compile_builtin_len_def] >>
      MATCH_ACCEPT_TAC (full_beta no_write_or_invoke_ptr_load),
    PURE_REWRITE_TAC [builtinSimpleTheory.compile_builtin_calldatasize_def] >> rpt (FIRST [readonly_emit_tac, no_write_abi_basic_tac]),
    PURE_REWRITE_TAC [builtinSimpleTheory.compile_builtin_abs_def, comp_ignore_bind_def] >>
      rpt (FIRST [MATCH_ACCEPT_TAC (full_beta no_write_select),
        readonly_emit_tac, no_write_abi_basic_tac])]
QED

Triviality no_write_builtin_math:
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke) (compile_blockhash v) /\
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke) (compile_blobhash v) /\
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke) (compile_addmod v a b) /\
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke) (compile_mulmod v a b) /\
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke) (compile_pow_mod256 v a) /\
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke) (compile_floor v divisor) /\
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke) (compile_ceil v divisor) /\
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke) (compile_shift v a signed signed_amount) /\
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke) (compile_as_wei_value_int v mult signed) /\
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke) (compile_as_wei_value_decimal v mult divisor)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  PURE_REWRITE_TAC [builtinMathTheory.compile_addmod_def, builtinMathTheory.compile_mulmod_def,
    builtinMathTheory.compile_pow_mod256_def, builtinMathTheory.compile_shift_def,
    builtinMiscTheory.compile_blockhash_def, builtinMiscTheory.compile_blobhash_def,
    builtinMiscTheory.compile_floor_def, builtinMiscTheory.compile_ceil_def,
    builtinMiscTheory.compile_as_wei_value_int_def, builtinMiscTheory.compile_as_wei_value_decimal_def,
    LET_THM, comp_ignore_bind_def] >> BETA_TAC >>
  rpt conj_tac >>
  rpt (FIRST [MATCH_ACCEPT_TAC (full_beta no_write_select),
        readonly_emit_tac, no_write_abi_basic_tac])
QED

Triviality no_write_bytestring_src:
  ^(inst [alpha |-> ``:operand # operand``] instruction_suffix_step) (^no_write_or_invoke) (compile_bytestring_src src)
Proof
  BETA_TAC >> PURE_REWRITE_TAC [builtinBytesTheory.compile_bytestring_src_def] >>
  rpt (FIRST [readonly_emit_tac, no_write_abi_basic_tac])
QED

Triviality no_write_slice_bounds:
  ^(inst [alpha |-> ``:unit``] instruction_suffix_step) (^no_write_or_invoke) (compile_assert_slice_bounds start len bound)
Proof
  BETA_TAC >> PURE_REWRITE_TAC [builtinBytesTheory.compile_assert_slice_bounds_def] >>
  rpt (FIRST [readonly_emit_tac, no_write_abi_basic_tac])
QED

Triviality no_write_extract32_load:
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke) (compile_extract32_load len src off)
Proof
  BETA_TAC >> PURE_REWRITE_TAC [builtinBytesTheory.compile_extract32_load_def, comp_ignore_bind_def] >>
  rpt (FIRST [MATCH_ACCEPT_TAC (full_beta no_write_slice_bounds),
    readonly_emit_tac, no_write_abi_basic_tac])
QED


Triviality write_step_slice_out_buf:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:operand # operand``] write_step) last (^write_base_invariant P first last func ce reserved)
    (compile_slice_out_buf out_size) (\v. ^abi_pre [FST v; SND v])
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [builtinBytesTheory.compile_slice_out_buf_def, fragFuelTheory.comp_bind_return] >>
  BETA_TAC >>
  abi_consequence_tac ``:operand # operand`` `^abi_pre []` `\v. ^abi_pre [FST v; SND v]` >>
  abi_allocate_tac ``[]:operand list`` `buf` >>
  abi_add_lit_tac ``[buf.buf_operand]:operand list`` `data` >>
  PURE_REWRITE_TAC [EVERY_DEF, pairTheory.FST, pairTheory.SND] >>
  ho_match_mp_tac (full_beta write_step_return_post) >>
  PURE_REWRITE_TAC [pairTheory.FST, pairTheory.SND] >>
  rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

val write_slice_result_tac =
  abi_store_tac ``[dst; data]:operand list`` >>
  abi_store_tac ``[dst; data]:operand list`` >>
  abi_base_tac ``:operand`` >>
  abi_return_tac ``[]:operand list``;

Triviality write_step_slice_data:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:operand``] write_base_step) P first last func ce reserved
    (compile_slice_data len src off length_op out_size)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  abi_base_tac ``:operand`` >>
  PURE_REWRITE_TAC [builtinBytesTheory.compile_slice_data_def, comp_ignore_bind_def] >>
  rpt (CHANGED_TAC (PURE_REWRITE_TAC [fragFuelTheory.comp_bind_return] >> BETA_TAC)) >>
  no_write_abi_decode_tac [no_write_slice_bounds] >>
  abi_allocate_tac ``[]:operand list`` `buf` >>
  abi_add_lit_tac ``[buf.buf_operand]:operand list`` `data` >>
  write_no_write_bind_tac >>
  (abi_store_tac ``[data; buf.buf_operand]:operand list`` >>
   abi_store_tac ``[data; buf.buf_operand]:operand list`` >>
   abi_base_tac ``:operand`` >>
   abi_return_tac ``[]:operand list``)
QED

val write_slice_source_tac =
  write_base_bind_tac ``:operand`` >>
  conj_tac
  >- (match_mp_tac (full_beta write_base_nonwriting) >> readonly_emit_tac) >>
  gen_tac >>
  write_base_bind_tac ``:unit`` >>
  conj_tac
  >- (match_mp_tac (full_beta write_base_nonwriting) >>
      MATCH_ACCEPT_TAC (full_beta no_write_slice_bounds)) >>
  gen_tac >>
  write_bind_tac ``:operand # operand`` `\v. ^abi_pre [FST v; SND v]` >>
  conj_tac >- write_base_rule_tac write_step_slice_out_buf >>
  qx_gen_tac `out` >> PairCases_on `out` >>
  PURE_REWRITE_TAC [pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND] >> BETA_TAC >>
  rename1 `emit_void MSTORE [dst; length_op]` >>
  FIRST [rename1 `emit_void CALLDATACOPY [data; _; length_op]`,
    rename1 `emit_void CODECOPY [data; _; length_op]`,
    rename1 `emit_void EXTCODECOPY [_; data; _; length_op]`] >>
  write_slice_result_tac;

Triviality write_step_slice_sources:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:operand``] write_base_step) P first last func ce reserved
    (compile_slice_calldata off length_op out_size) /\
  ^(inst [alpha |-> ``:operand``] write_base_step) P first last func ce reserved
    (compile_slice_code off length_op out_size) /\
  ^(inst [alpha |-> ``:operand``] write_base_step) P first last func ce reserved
    (compile_slice_extcode addr off length_op out_size)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [builtinBytesTheory.compile_slice_calldata_def,
    builtinBytesTheory.compile_slice_code_def, builtinBytesTheory.compile_slice_extcode_def,
    comp_ignore_bind_def] >>
  conj_tac >- write_slice_source_tac >>
  conj_tac >- write_slice_source_tac >>
  write_slice_source_tac
QED

Triviality no_write_keccak_bytes:
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke) (compile_keccak256_bytes src)
Proof
  BETA_TAC >> PURE_REWRITE_TAC [builtinHashingTheory.compile_keccak256_bytes_def] >>
  rpt (FIRST [readonly_emit_tac, no_write_abi_basic_tac])
QED

Triviality write_step_method_id_hash:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:operand``] write_base_step) P first last func ce reserved
    (compile_method_id_hash ty arg)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  Cases_on `ty` >>
  TRY (rename1 `compile_method_id_hash (BaseT bt) _` >> Cases_on `bt`) >>
  TRY (rename1 `compile_method_id_hash (BaseT (BytesT bs)) _` >> Cases_on `bs`) >>
  PURE_REWRITE_TAC [builtinHashingTheory.compile_method_id_hash_def] >>
  FIRST [write_base_rule_tac (cj 2 (UNDISCH write_step_keccak_words) |> DISCH_ALL),
    (match_mp_tac (full_beta write_base_nonwriting) >>
      MATCH_ACCEPT_TAC (full_beta no_write_keccak_bytes))]
QED

Triviality write_step_method_id_runtime:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:operand``] write_base_step) P first last func ce reserved
    (compile_method_id_runtime ty arg bytes4)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  abi_base_tac ``:operand`` >>
  PURE_REWRITE_TAC [builtinHashingTheory.compile_method_id_runtime_def, comp_ignore_bind_def] >>
  rpt (CHANGED_TAC (PURE_REWRITE_TAC [fragFuelTheory.comp_bind_return] >> BETA_TAC)) >>
  abi_bind_tac ``:operand`` ``[]:operand list`` >>
  conj_tac
  >- (abi_consequence_tac ``:operand`` `^write_base_invariant P first last func ce reserved`
        `\v. ^write_base_invariant P first last func ce reserved` >>
      write_base_rule_tac write_step_method_id_hash) >>
  gen_tac >>
  ntac 2 (no_write_abi_decode_tac []) >>
  IF_CASES_TAC >- abi_return_tac ``[]:operand list`` >>
  abi_allocate_tac ``[]:operand list`` `buf` >>
  abi_store_tac ``[buf.buf_operand]:operand list`` >>
  abi_add_lit_tac ``[buf.buf_operand]:operand list`` `dst` >>
  abi_store_tac ``[dst; buf.buf_operand]:operand list`` >>
  abi_base_tac ``:operand`` >>
  abi_return_tac ``[]:operand list``
QED

val write_precompile_slot_tac =
  abi_add_lit_tac ``[input.buf_operand]:operand list`` `slot` >>
  abi_bind_tac ``:unit`` ``[input.buf_operand]:operand list`` >>
  conj_tac
  >- (abi_consequence_tac ``:unit`` `^abi_pre [slot; input.buf_operand]`
        `\u. ^abi_pre [slot; input.buf_operand]` >>
      abi_emit_tac ``[slot; input.buf_operand]:operand list``) >>
  gen_tac;

val write_precompile_buffers_tac =
  abi_base_tac ``:operand`` >>
  PURE_REWRITE_TAC [comp_ignore_bind_def] >>
  rpt (CHANGED_TAC (PURE_REWRITE_TAC [fragFuelTheory.comp_bind_return] >> BETA_TAC)) >>
  abi_allocate_tac ``[]:operand list`` `input`;

val write_precompile_output_tac =
  abi_base_tac ``:operand`` >>
  abi_consequence_tac ``:operand`` `^write_base_invariant P first last func ce reserved`
    `\v. ^write_base_invariant P first last func ce reserved` >>
  allocate_write_buffer_tac `out`;

val write_readonly_emit_bind_tac =
  ho_match_mp_tac (full_beta write_step_nonwriting_bind) >>
  conj_tac >- readonly_emit_tac >>
  gen_tac;

Triviality write_step_ec_precompile_buffers:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:operand``] write_base_step) P first last func ce reserved
    (compile_ecrecover h v r s) /\
  ^(inst [alpha |-> ``:operand``] write_base_step) P first last func ce reserved
    (compile_ecadd_points a b) /\
  ^(inst [alpha |-> ``:operand``] write_base_step) P first last func ce reserved
    (compile_ecmul_point a scalar)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [builtinMiscTheory.compile_ecrecover_def,
    builtinMiscTheory.compile_ecadd_points_def, builtinMiscTheory.compile_ecmul_point_def] >>
  conj_tac
  >- (write_precompile_buffers_tac >>
      abi_store_tac ``[input.buf_operand]:operand list`` >>
      ntac 3 write_precompile_slot_tac >>
      write_precompile_output_tac >>
      write_bind_tac ``:unit`` `\u. ^write_at P first last func ce reserved out.buf_operand` >>
      conj_tac >- (match_mp_tac (full_beta write_step_store_or_copy) >> simp[]) >>
      gen_tac >>
      finish_staticcall_load_tac) >>
  conj_tac
  >- (write_precompile_buffers_tac >>
      ntac 4 (ntac 2 write_readonly_emit_bind_tac >> write_precompile_slot_tac) >>
      write_precompile_output_tac >>
      write_readonly_emit_bind_tac >> write_staticcall_tac `out.buf_operand` >>
      no_write_abi_decode_tac [] >>
      forget_write_address_tac ``:operand`` >> write_base_return_tac) >>
  write_precompile_buffers_tac >>
  ntac 2 (ntac 2 write_readonly_emit_bind_tac >> write_precompile_slot_tac) >>
  write_precompile_slot_tac >>
  write_precompile_output_tac >>
  write_readonly_emit_bind_tac >> write_staticcall_tac `out.buf_operand` >>
  no_write_abi_decode_tac [] >>
  forget_write_address_tac ``:operand`` >> write_base_return_tac
QED

Triviality no_write_membership_eqs:
  !(needle:operand) elems.
    ^(inst [alpha |-> ``:operand list``] instruction_suffix_step) (^no_write_or_invoke) (emit_membership_eqs needle elems)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> Induct_on `elems` >>
  PURE_ONCE_REWRITE_TAC [exprLoweringTheory.emit_membership_eqs_def] >>
  rpt (FIRST [FIRST_ASSUM MATCH_ACCEPT_TAC, readonly_emit_tac, no_write_abi_basic_tac])
QED

Triviality no_write_membership_folds:
  (!acc cs. ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke) (fold_membership_or acc cs)) /\
  (!acc cs. ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke) (fold_membership_and acc cs))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> conj_tac >>
  Induct_on `cs` >>
  PURE_ONCE_REWRITE_TAC [exprLoweringTheory.fold_membership_or_def,
    exprLoweringTheory.fold_membership_and_def] >>
  rpt (FIRST [FIRST_ASSUM MATCH_ACCEPT_TAC, readonly_emit_tac, no_write_abi_basic_tac])
QED

Triviality no_write_list_membership:
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke) (compile_list_membership_in v elems) /\
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke) (compile_list_membership_notin v elems)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  PURE_REWRITE_TAC [exprLoweringTheory.compile_list_membership_in_def,
    exprLoweringTheory.compile_list_membership_notin_def] >>
  conj_tac >>
  (match_mp_tac (full_beta instruction_suffix_bind) >> conj_tac
   >- MATCH_ACCEPT_TAC (full_beta (SPEC_ALL no_write_membership_eqs)) >>
   qx_gen_tac `tests` >> Cases_on `tests` >> BETA_TAC >>
   PURE_REWRITE_TAC [listTheory.list_case_def] >> BETA_TAC) >>
  rpt (FIRST (map (MATCH_ACCEPT_TAC o full_beta o SPEC_ALL)
    (CONJUNCTS no_write_membership_folds) @ [no_write_abi_basic_tac]))
QED


Triviality no_write_int_clamp:
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke) (compile_int_clamp signed bits v)
Proof
  BETA_TAC >> PURE_REWRITE_TAC [exprLoweringTheory.compile_int_clamp_def, LET_THM,
    comp_ignore_bind_def] >> BETA_TAC >> rpt (FIRST [readonly_emit_tac, no_write_abi_basic_tac])
QED

Triviality no_write_bytestring_as_word:
  (shift_op = SAR \/ shift_op = SHR) ==>
  ^(inst [alpha |-> ``:operand # operand``] instruction_suffix_step) (^no_write_or_invoke) (load_bytestring_as_word v shift_op)
Proof
  BETA_TAC >> disch_then (DISJ_CASES_THEN SUBST1_TAC) >>
  PURE_REWRITE_TAC [exprLoweringTheory.load_bytestring_as_word_def, LET_THM] >> BETA_TAC >>
  rpt (FIRST [readonly_emit_tac, no_write_abi_basic_tac])
QED

fun no_write_conversion_pair_tac (goal as (_, tm)) =
  let
    val (p, _) = dest_forall tm
    val _ = pairSyntax.dest_prod (type_of p)
  in
    (qx_gen_tac `pair_result` >> PairCases_on `pair_result` >>
     rpt (CHANGED_TAC (PURE_REWRITE_TAC [pairTheory.UNCURRY] >> BETA_TAC))) goal
  end handle HOL_ERR _ => NO_TAC goal;

val no_write_conversion_tac = rpt (FIRST [
  MATCH_ACCEPT_TAC (full_beta no_write_int_clamp),
  close_write_tac (match_mp_tac (full_beta no_write_bytestring_as_word) >> simp[]),
  no_write_conversion_pair_tac,
  readonly_emit_tac, no_write_abi_basic_tac]);

Triviality no_write_type_convert:
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke) (compile_type_convert v conv)
Proof
  BETA_TAC >> Cases_on `conv` >>
  PURE_REWRITE_TAC [exprLoweringTheory.compile_type_convert_def, LET_THM,
    comp_ignore_bind_def, pairTheory.UNCURRY_DEF] >>
  BETA_TAC
  >- no_write_conversion_tac
  >- no_write_conversion_tac
  >- no_write_conversion_tac
  >- no_write_conversion_tac
  >- no_write_conversion_tac
  >- no_write_conversion_tac
  >- no_write_conversion_tac
  >- no_write_conversion_tac
  >- no_write_conversion_tac
  >- no_write_conversion_tac
  >- no_write_conversion_tac
  >- no_write_conversion_tac
  >- no_write_conversion_tac
  >- no_write_conversion_tac
  >- no_write_conversion_tac
  >- no_write_conversion_tac
  >- no_write_conversion_tac >>
  no_write_conversion_tac
QED

Triviality no_write_clamp_basetype:
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke) (compile_clamp_basetype v ty)
Proof
  BETA_TAC >> Cases_on `ty` >>
  TRY (rename1 `compile_clamp_basetype v (BaseT bt)` >> Cases_on `bt`) >>
  TRY (rename1 `compile_clamp_basetype v (BaseT (BytesT bt))` >> Cases_on `bt`) >>
  PURE_REWRITE_TAC [exprLoweringTheory.compile_clamp_basetype_def, comp_ignore_bind_def] >>
  rpt (FIRST [MATCH_ACCEPT_TAC (full_beta (cj 2 no_write_clamp)),
    readonly_emit_tac, no_write_abi_basic_tac])
QED

fun write_base_nonwrite_rule_tac th =
  match_mp_tac (full_beta write_base_nonwriting) >> MATCH_ACCEPT_TAC (full_beta th);

val write_assume_arg_support =
  ASSUME_TAC o full_beta o REWRITE_RULE
    [supportedExprTraverseTheory.supported_exprs_exists_every, listTheory.NOT_EXISTS,
     EVERY_MEM, combinTheory.o_DEF];

val write_selected_arg_support_tac =
  FIRST [qpat_assum `!e. ~supported_expr_exists R e` (MATCH_ACCEPT_TAC o SPEC_ALL),
    qpat_assum `!e. MEM e args ==> ~supported_expr_exists R e` (match_mp_tac o SPEC_ALL) >>
    FIRST [first_assum ACCEPT_TAC,
      PURE_REWRITE_TAC [GSYM (CONJUNCT1 listTheory.EL), GSYM (CONJUNCT2 listTheory.EL)] >>
      match_mp_tac listTheory.EL_MEM >>
      qpat_assum `_ <= LENGTH args` (fn th => mp_tac th >> DECIDE_TAC)]];

val write_arg_supported_tac =
  FIRST [write_selected_arg_support_tac,
    qpat_assum `(!e. ~supported_expr_exists R e) \/ _ <= LENGTH args` DISJ_CASES_TAC >>
    write_selected_arg_support_tac];

val write_guarded_arg_tac =
  qpat_assum `!env aty e. E env /\ ~supported_expr_exists R e ==> _`
    (match_mp_tac o SPEC_ALL) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  FIRST [first_assum ACCEPT_TAC,
    qpat_assum `MEM _ _` (fn member => first_assum (MATCH_ACCEPT_TAC o C MATCH_MP member)),
    write_arg_supported_tac,
    match_mp_tac loweringShapePropsTheory.expr_shape_extcode_addr >>
    conj_tac >- write_arg_supported_tac >>
    FIRST [first_assum ACCEPT_TAC,
      qpat_assum `is_extcode _ = T` (ACCEPT_TAC o EQT_ELIM)]];

val write_lower_arg_tac =
  match_mp_tac (full_beta write_step_lower_value) >>
  ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
  write_guarded_arg_tac;

Triviality write_step_address_accessor:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  ^write_expr_callback P first last func reserved E R cfn /\
  E ce /\ ~supported_expr_exists R e ==>
  ^(inst [alpha |-> ``:operand``] write_base_step) P first last func ce reserved
    (compile_acc cfn ce e item)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  Cases_on `item` >> PURE_REWRITE_TAC [exprLoweringTheory.compile_acc_def] >>
  write_base_program_tac [] [close_write_tac write_lower_arg_tac,
    close_write_tac (match_mp_tac (full_beta write_base_nonwriting) >> readonly_emit_tac)]
QED

val type_builtin_step_rules =
  map (close_write_tac o write_base_nonwrite_rule_tac)
    [no_write_type_convert, no_write_clamp_basetype, no_write_bytestring_src, no_write_extract32_load] @
  [write_guarded_arg_tac,
   close_write_tac (match_mp_tac (full_beta write_step_lower_value) >>
     ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >> write_guarded_arg_tac),
   close_write_tac (write_base_rule_tac write_step_unwrap_value),
   close_write_tac (write_base_rule_tac write_step_lower_abi_decode),
   close_write_tac (abi_consequence_tac ``:operand``
     `^write_base_invariant P first last func ce reserved` `\v. ^write_at P first last func ce reserved v` >>
     write_base_rule_tac write_step_fresh_bytestring_copy),
   close_write_tac (abi_consequence_tac ``:buffer``
     `^write_base_invariant P first last func ce reserved`
     `\v. ^write_at P first last func ce reserved v.buf_operand` >>
     write_base_rule_tac write_step_empty_buffer),
   close_write_tac (PURE_REWRITE_TAC [exprLoweringTheory.compile_abi_encode_args_def] >>
     mp_tac (write_call_in_context (Q.INST [`kw_es` |-> `[]:expr list`]
       write_step_external_arg_snapshots)) >>
     impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then (qspecl_then [`args`, `MAP (lowered_value_type ce) args`] mp_tac) >>
     impl_tac >- (gen_tac >> disch_tac >> write_guarded_arg_tac) >>
     disch_then ACCEPT_TAC),
   close_write_tac (match_mp_tac (full_beta write_step_lower_abi_encode) >>
     ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
     gen_tac >> write_base_rule_tac write_step_abi_encode_payload)];

Triviality write_step_type_builtin_body:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  ^write_expr_callback P first last func reserved E R cfn /\
  E ce /\ ~supported_exprs_exists R args /\
  ((!e. ~supported_expr_exists R e) \/ type_builtin_arity tb <= LENGTH args) ==>
  ^write_child_step P first last func ce reserved
    (compile_type_builtin_dispatch_body cfn ce rt ty tb out args)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  qpat_assum `~supported_exprs_exists R args` (ASSUME_TAC o full_beta o REWRITE_RULE
    [supportedExprTraverseTheory.supported_exprs_exists_every, listTheory.NOT_EXISTS,
     EVERY_MEM, combinTheory.o_DEF]) >>
  Cases_on `tb` >>
  qpat_x_assum `(!e. ~supported_expr_exists R e) \/ type_builtin_arity _ <= LENGTH args`
    (STRIP_ASSUME_TAC o SIMP_RULE (srw_ss()) [loweringShapePropsTheory.type_builtin_arity_def]) >>
  PURE_REWRITE_TAC [exprLoweringTheory.compile_type_builtin_dispatch_body_def,
    vyperASTTheory.type_builtin_case_def, LET_THM] >> BETA_TAC >>
  all_tac >| [
    write_base_program_tac [] type_builtin_step_rules,
    Cases_on `type_bounds out` >>
      PURE_ASM_REWRITE_TAC [pairTheory.UNCURRY] >> BETA_TAC >>
      write_base_program_tac [] type_builtin_step_rules,
    Cases_on `type_bounds out` >>
      PURE_ASM_REWRITE_TAC [pairTheory.UNCURRY] >> BETA_TAC >>
      write_base_program_tac [] type_builtin_step_rules,
    write_base_program_tac [] type_builtin_step_rules,
    write_base_program_tac [] type_builtin_step_rules,
    write_base_program_tac [] type_builtin_step_rules,
    write_base_program_tac [] type_builtin_step_rules,
    write_base_program_tac [] type_builtin_step_rules,
    write_base_program_tac [] type_builtin_step_rules,
    write_base_program_tac [] type_builtin_step_rules,
    write_base_program_tac [] type_builtin_step_rules]
QED

Triviality no_write_array_membership_loop:
  (!v. ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke) (load_element v)) ==>
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke)
    (compile_array_membership_loop v arr len elem_size off load_element cap inside)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >> Cases_on `cap` >>
  PURE_REWRITE_TAC [exprLoweringTheory.compile_array_membership_loop_def,
    comp_ignore_bind_def, optionTheory.option_case_def] >> BETA_TAC
  >- rpt (FIRST [FIRST_ASSUM MATCH_ACCEPT_TAC, readonly_emit_tac, no_write_abi_basic_tac]) >>
  rpt (FIRST [FIRST_ASSUM MATCH_ACCEPT_TAC, readonly_emit_tac, no_write_abi_basic_tac])
QED

Triviality no_write_var_array_membership:
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke) (compile_var_array_membership ce v vv ty inside)
Proof
  BETA_TAC >>
  PURE_REWRITE_TAC [exprLoweringTheory.compile_var_array_membership_def, LET_THM] >> BETA_TAC >>
  match_mp_tac (full_beta instruction_suffix_bind) >> conj_tac
  >- (IF_CASES_TAC >- MATCH_ACCEPT_TAC (full_beta no_write_or_invoke_ptr_load) >>
      Cases_on `ty` >>
      TRY (rename1 `ArrayT ety bound` >> Cases_on `bound`) >>
      PURE_REWRITE_TAC [TypeBase.case_def_of ``:type``, TypeBase.case_def_of ``:bound``] >> BETA_TAC >>
      simp[comp_return_def, ci_mono_refl, added_insts_def]) >>
  gen_tac >> BETA_TAC >> match_mp_tac (full_beta no_write_array_membership_loop) >>
  gen_tac >> MATCH_ACCEPT_TAC (full_beta no_write_or_invoke_ptr_load)
QED

Triviality write_step_bool_chain:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  ^write_expr_callback P first last func reserved E R cfn /\
  E ce /\ ~supported_exprs_exists R ops ==>
  ^(inst [alpha |-> ``:unit``] write_base_step) P first last func ce reserved
    (compile_bool_chain_ops cfn ce is_and result exit_lbl ops)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 4 (CONJUNCTS_THEN2 ASSUME_TAC) mp_tac) >>
  Induct_on `ops`
  >- (disch_tac >> PURE_REWRITE_TAC [exprLoweringTheory.compile_bool_chain_ops_def] >>
      write_base_return_tac) >>
  gen_tac >> PURE_REWRITE_TAC
    [supportedExprTraverseTheory.supported_expr_exists_def, DE_MORGAN_THM] >>
  disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  Cases_on `ops` >>
  PURE_ONCE_REWRITE_TAC [exprLoweringTheory.compile_bool_chain_ops_def] >>
  PURE_REWRITE_TAC [comp_ignore_bind_def] >> BETA_TAC >>
  write_base_program_tac [] [close_write_tac write_lower_arg_tac,
    close_write_tac (first_assum (match_mp_tac o SPEC_ALL) >> first_assum ACCEPT_TAC)]
QED

Triviality write_step_concat_from_children:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  ^write_expr_callback P first last func reserved E R cfn /\
  E ce /\ ~supported_exprs_exists R args ==>
  ^write_child_step P first last func ce reserved
    (compile_builtin_dispatch_body cfn ce rt ty (Concat max_len) args)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  qpat_assum `~supported_exprs_exists R args` write_assume_arg_support >>
  abi_consequence_tac ``:vyper_value`` `^write_base_invariant P first last func ce reserved`
    `\vv issued st. ^write_base_invariant P first last func ce reserved issued st /\
      ?buf. vv = LocatedValue rt (base_ptr buf) /\ ^separated_write_operand P func issued buf.buf_operand` >>
  match_mp_tac (full_beta write_step_concat_builtin) >>
  ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
  rpt gen_tac >> disch_tac >>
  match_mp_tac (PURE_REWRITE_RULE [combinTheory.K_THM, AND_CLAUSES]
    (full_beta (Q.INST [
      `pre` |-> `^concat_pre P first last func ce reserved data_ptr off_ptr`,
      `invariant` |-> `^write_base_invariant P first last func ce reserved`,
      `provides` |-> `K (K T)`,
      `frame` |-> `\issued. ^cursor_frame P func data_ptr off_ptr issued`]
      (INST_TYPE [alpha |-> ``:operand``] write_step_keep_precondition)))) >>
  conj_tac >| [ALL_TAC,
    conj_tac >- (rpt gen_tac >> disch_then (ACCEPT_TAC o CONJUNCT2)) >>
    paired_frame_mono_tac cursor_frame_mono `ce` CONJUNCT1 I] >>
  ho_match_mp_tac (full_beta (Q.INST [
    `pre'` |-> `^write_base_invariant P first last func ce reserved`,
    `post'` |-> `\v. ^write_base_invariant P first last func ce reserved`]
    (INST_TYPE [alpha |-> ``:operand``] write_step_consequence))) >>
  conj_tac >- (rpt gen_tac >> disch_then (ACCEPT_TAC o CONJUNCT1)) >>
  conj_tac >| [ALL_TAC, rpt gen_tac >> disch_then ACCEPT_TAC] >>
  match_mp_tac (full_beta write_step_lower_value) >>
  ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >> write_guarded_arg_tac
QED


val write_builtin_leaf_rules =
  map (close_write_tac o write_base_nonwrite_rule_tac o SPEC_ALL)
    ([no_write_binop, no_write_bytestring_hash, no_write_var_array_membership, no_write_keccak_bytes,
      no_write_bytestring_src] @
     List.concat (map CONJUNCTS [no_write_list_membership, no_write_small_builtins, no_write_builtin_math])) @
  map (close_write_tac o write_base_rule_tac)
    ([write_step_sha_bytes, write_step_method_id_runtime] @
     List.concat (map (fn th => map DISCH_ALL (CONJUNCTS (UNDISCH th)))
       [write_step_sha_words, write_step_keccak_words, write_step_ec_precompile_buffers, write_step_slice_sources])) @
  [close_write_tac (write_base_rule_tac write_step_slice_data),
   close_write_tac (write_base_rule_tac write_step_unwrap_value),
   close_write_tac (match_mp_tac (full_beta write_step_address_accessor) >>
     ntac 4 (conj_tac >- first_assum ACCEPT_TAC) >> write_arg_supported_tac),
   write_guarded_arg_tac,
   close_write_tac write_lower_arg_tac,
   close_write_tac (match_mp_tac (full_beta write_step_bool_chain) >>
     ntac 4 (conj_tac >- first_assum ACCEPT_TAC) >>
     PURE_REWRITE_TAC [supportedExprTraverseTheory.supported_exprs_exists_every,
       listTheory.NOT_EXISTS] >>
     match_mp_tac (REWRITE_RULE [GSYM combinTheory.o_DEF]
       boolChainOperandsSupportedTheory.bool_chain_operands_supported) >>
     write_arg_supported_tac),
   close_write_tac (abi_consequence_tac ``:vyper_value`` `^write_base_invariant P first last func ce reserved`
     `^write_literal_post P first last func ce reserved` >>
     write_base_rule_tac write_step_literal_vv)];

val write_slice_tmp_tac =
  write_on_bind ``compile_alloc_buffer``
    (allocate_write_buffer_tac `tmp` >>
     write_bind_tac ``:unit`` `\u. ^write_at P first last func ce reserved tmp.buf_operand` >>
     conj_tac >- (match_mp_tac (full_beta write_step_store_or_copy) >> simp[]) >>
     gen_tac >> forget_write_address_tac ``:vyper_value``);

val write_slice_steps =
  write_base_program_tac [write_slice_tmp_tac]
    (map (close_write_tac o write_base_rule_tac)
      (write_step_slice_data ::
       map DISCH_ALL (CONJUNCTS (UNDISCH write_step_slice_sources))) @
     [close_write_tac (write_base_nonwrite_rule_tac no_write_bytestring_src),
      close_write_tac write_lower_arg_tac]);

Triviality write_step_builtin_slice:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  ^write_expr_callback P first last func reserved E R cfn /\
  E ce /\ ~supported_exprs_exists R args /\
  ((!e. ~supported_expr_exists R e) \/ builtin_arity (Slice max_len) <= LENGTH args) ==>
  ^write_child_step P first last func ce reserved
    (compile_builtin_dispatch_body cfn ce rt ty (Slice max_len) args)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  qpat_assum `~supported_exprs_exists R args` write_assume_arg_support >>
  qpat_x_assum `(!e. ~supported_expr_exists R e) \/ _`
    (DISJ_CASES_TAC o SIMP_RULE (srw_ss()) [loweringShapePropsTheory.builtin_arity_def]) >>
  PURE_REWRITE_TAC [exprLoweringTheory.compile_builtin_dispatch_body_def,
    vyperASTTheory.builtin_case_def, LET_THM] >> BETA_TAC >>
  all_tac >| [
    write_split_result_tac >- write_slice_steps >>
    write_split_result_tac >- write_slice_steps >> write_slice_steps,
    write_split_result_tac >- write_slice_steps >>
    write_split_result_tac >- write_slice_steps >> write_slice_steps]
QED


Triviality write_ptr_result_as_bind:
  as_ptr_val rt loc (m st) =
    comp_bind m (\v. comp_return (LocatedValue rt (mk_ptr v loc))) st
Proof
  simp[exprBopLoweringTheory.as_ptr_val_pair, comp_bind_def, comp_return_def] >>
  pairarg_tac >> simp[]
QED

Triviality write_step_builtin_make_array:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  ^write_expr_callback P first last func reserved E R cfn /\
  E ce /\ ~supported_exprs_exists R args ==>
  ^write_child_step P first last func ce reserved
    (compile_builtin_dispatch_body cfn ce rt ty (MakeArray elem_ty_opt bound) args)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  qpat_assum `~supported_exprs_exists R args` write_assume_arg_support >>
  Cases_on `elem_ty_opt` >>
  PURE_REWRITE_TAC [exprLoweringTheory.compile_builtin_dispatch_body_def] >>
  rpt (CHANGED_TAC (PURE_REWRITE_TAC [LET_THM, vyperASTTheory.builtin_case_def,
    optionTheory.option_case_def] >> BETA_TAC)) >>
  normalize_write_action_tac >> allocate_write_buffer_tac `allocated` >>
  PURE_REWRITE_TAC [write_ptr_result_as_bind] >>
  write_bind_tac ``:operand`` `\v. ^write_at P first last func ce reserved allocated.buf_operand` >>
  conj_tac
  >- (mp_tac (write_call_in_context (Q.INST [`buf` |-> `allocated.buf_operand`] write_step_make_tuple)) >>
      impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then (qspecl_then [`args`,`tuple_literal_types rt args`,`0`] match_mp_tac) >>
      gen_tac >> disch_tac >> write_guarded_arg_tac)
  >- (gen_tac >> forget_write_address_tac ``:vyper_value`` >> write_base_return_tac)
  >- (match_mp_tac (full_beta write_step_make_array) >>
      ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
      gen_tac >> disch_tac >> write_guarded_arg_tac) >>
  gen_tac >> forget_write_address_tac ``:vyper_value`` >> write_base_return_tac
QED


val write_digit_callback = ``\P first last func ce reserved.
  !v digits bytes. ^(inst [alpha |-> ``:operand``] write_base_step) P first last func ce reserved
    (compile_uint2str v digits bytes)``;

val write_builtin_program_tac = write_base_program_tac [] write_builtin_leaf_rules;

Triviality write_builtin_membership_case:
  (~supported_expr_exists R e /\
   (!es. ~supported_exprs_exists R es ==>
     ^write_child_step P first last func ce reserved (literal_arm es)) /\
   ^write_child_step P first last func ce reserved array_arm) ==>
  ^write_child_step P first last func ce reserved
    (\st. case e of Builtin _ (MakeArray _ _) es => literal_arm es st | _ => array_arm st)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `(\st. case e of Builtin _ (MakeArray _ _) es => literal_arm es st | _ => array_arm st) =
     array_arm \/
     ?es. (\st. case e of Builtin _ (MakeArray _ _) es => literal_arm es st | _ => array_arm st) =
       literal_arm es /\ ~supported_exprs_exists R es` by
    (Cases_on `e` >>
     TRY (rename1 `Builtin ann bi es` >> Cases_on `bi`) >>
     simp[FUN_EQ_THM] >>
     DISJ2_TAC >> qexists_tac `es` >>
     fs[supportedExprTraverseTheory.supported_expr_exists_def]) >>
  let
    fun rewrite_arm th = PURE_REWRITE_TAC [GEN ``st:compile_state``
      (full_beta (AP_THM th ``st:compile_state``))]
  in qpat_assum
    `(\st. case e of Builtin _ (MakeArray _ _) es => literal_arm es st | _ => array_arm st) = _`
    rewrite_arm end
  >- (conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_assum `!es. ~supported_exprs_exists R es ==> _`
    (fn th => first_assum (STRIP_ASSUME_TAC o MATCH_MP th)) >>
  conj_tac >> first_assum ACCEPT_TAC
QED

Triviality write_step_builtin_body_with_digits:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  ^write_expr_callback P first last func reserved E R cfn /\
  ^write_digit_callback P first last func ce reserved /\
  E ce /\ ~supported_exprs_exists R args /\
  ((!e. ~supported_expr_exists R e) \/ builtin_arity bi <= LENGTH args) ==>
  ^write_child_step P first last func ce reserved
    (compile_builtin_dispatch_body cfn ce rt ty bi args)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  qpat_assum `~supported_exprs_exists R args` write_assume_arg_support >>
  Cases_on `bi` >>
  qpat_assum `(!e. ~supported_expr_exists R e) \/ builtin_arity _ <= LENGTH args`
    (ASSUME_TAC o SIMP_RULE (srw_ss()) [loweringShapePropsTheory.builtin_arity_def]) >>
  TRY (close_write_tac (write_base_rule_tac write_step_concat_from_children)) >>
  TRY (close_write_tac (write_base_rule_tac write_step_builtin_slice)) >>
  TRY (close_write_tac (write_base_rule_tac write_step_builtin_make_array)) >>
  PURE_REWRITE_TAC [exprLoweringTheory.compile_builtin_dispatch_body_def,
    vyperASTTheory.builtin_case_def, LET_THM] >> BETA_TAC
  >- write_builtin_program_tac
  >- write_builtin_program_tac
  >- (normalize_write_action_tac >>
      write_base_bind_tac ``:operand`` >>
      conj_tac >- write_lower_arg_tac >>
      gen_tac >> write_builtin_program_tac)
  >- write_builtin_program_tac
  >- write_builtin_program_tac
  >- write_builtin_program_tac
  >- (write_split_result_tac >- write_builtin_program_tac >>
      write_split_result_tac
      >- (write_split_result_tac
          >- write_builtin_program_tac
          >- write_builtin_program_tac
          >- write_builtin_program_tac
          >- write_builtin_program_tac
          >- write_builtin_program_tac
          >- (write_split_result_tac >- write_builtin_program_tac >>
              write_builtin_program_tac) >>
          write_builtin_program_tac)
      >- write_builtin_program_tac
      >- write_builtin_program_tac
      >- write_builtin_program_tac
      >- write_builtin_program_tac >>
      write_builtin_program_tac)
  >- (write_split_result_tac >- write_builtin_program_tac >>
      write_split_result_tac
      >- (write_split_result_tac
          >- write_builtin_program_tac
          >- write_builtin_program_tac
          >- write_builtin_program_tac
          >- write_builtin_program_tac
          >- write_builtin_program_tac
          >- (write_split_result_tac >- write_builtin_program_tac >>
              write_builtin_program_tac) >>
          write_builtin_program_tac)
      >- write_builtin_program_tac
      >- write_builtin_program_tac
      >- write_builtin_program_tac
      >- write_builtin_program_tac >>
      write_builtin_program_tac)
  >- write_builtin_program_tac
  >- write_builtin_program_tac
  >- write_builtin_program_tac
  >- write_builtin_program_tac
  >- write_builtin_program_tac
  >- write_builtin_program_tac
  >- (write_split_result_tac
      >- (normalize_write_action_tac >>
          write_base_bind_tac ``:operand`` >>
          conj_tac >- write_lower_arg_tac >>
          gen_tac >>
          ho_match_mp_tac (full_beta write_builtin_membership_case) >>
          conj_tac >- write_arg_supported_tac >>
          conj_tac
          >- (gen_tac >> disch_then write_assume_arg_support >>
              write_base_program_tac [] (write_builtin_leaf_rules @
                [close_write_tac (match_mp_tac (full_beta write_step_multi_exprs) >>
                  ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
                  gen_tac >> disch_tac >> write_guarded_arg_tac)])) >>
          write_builtin_program_tac) >>
      write_split_result_tac
      >- (Cases_on `bytestring_literal_hash (HD args)` >>
          Cases_on `bytestring_literal_hash (HD (TL args))` >>
          PURE_ASM_REWRITE_TAC [optionTheory.option_case_def] >>
          all_tac >| [write_builtin_program_tac, write_builtin_program_tac,
            write_builtin_program_tac, write_builtin_program_tac]) >>
      normalize_write_action_tac >> write_base_bind_tac ``:operand`` >>
      conj_tac >- write_lower_arg_tac >> gen_tac >>
      write_base_bind_tac ``:operand`` >>
      conj_tac >- write_lower_arg_tac >> gen_tac >> write_builtin_program_tac)
  >- write_builtin_program_tac
  >- write_builtin_program_tac
  >- write_builtin_program_tac
  >- write_builtin_program_tac
  >- write_builtin_program_tac
  >- write_builtin_program_tac
  >- write_builtin_program_tac
  >- write_builtin_program_tac
  >- write_builtin_program_tac
  >- write_builtin_program_tac
  >- write_builtin_program_tac >>
  write_builtin_program_tac
QED

Triviality fn_ptr_sub_offset_scalar:
  fn_ptr_ok P func /\ MEM inst (fn_insts func) /\ inst.inst_opcode = SUB /\
  inst.inst_operands = [base_op; Var counter] ==>
  counter NOTIN fn_pv P func
Proof
  simp[fn_ptr_ok_def, affine_pointer_ops_def, LET_THM, fn_pv_def, fn_insts_def,
    o1PassContractTheory.fn_insts_blocks_MEM] >>
  rpt strip_tac >> first_x_assum (qspecl_then [`bb`,`inst`,`base_op`,`Var counter`] mp_tac) >>
  simp[]
QED

Triviality write_zero_assign_not_issued:
  ^write_root_invariant P first last func ce issued reserved st /\
  ALL_DISTINCT (state_insts last) /\
  MEM (mk_inst id ASSIGN [Lit 0w] [counter]) (added_insts st last) /\
  MEM (mk_inst id ASSIGN [Lit 0w] [counter]) (fn_insts func) ==>
  counter NOTIN issued
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) >>
  spose_not_then assume_tac >>
  qabbrev_tac `init = mk_inst id ASSIGN [Lit 0w] [counter]` >>
  qpat_assum `ci_mono first st /\ _` (strip_assume_tac o BETA_RULE) >>
  qpat_assum `!v. v IN issued ==> _` (qspec_then `counter` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (funpow 2 (CONJUNCTS_THEN2 kall_tac) ASSUME_TAC) >>
  qpat_assum `!inst. MEM inst (fn_insts func) /\ MEM counter inst.inst_outputs ==> _`
    (qspec_then `init` mp_tac) >>
  impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >> simp[Abbr `init`, mk_inst_def]) >>
  `init.inst_opcode = ASSIGN /\ init.inst_operands = [Lit 0w]` by simp[Abbr `init`, mk_inst_def] >>
  Cases_on `counter IN fixed` >| [
    qpat_assum `counter IN fixed` (fn th => PURE_REWRITE_TAC [th, COND_CLAUSES]) >>
    disch_then (funpow 2 (CONJUNCTS_THEN2 kall_tac)
      (DISJ_CASES_THEN2 strip_assume_tac (fn th => mp_tac th >> simp[]))),
    qpat_assum `counter NOTIN fixed` (fn th => PURE_REWRITE_TAC [th, COND_CLAUSES]) >>
    disch_then (funpow 2 (CONJUNCTS_THEN2 kall_tac) mp_tac) >> simp[]] >>
  rename1 `compile_fixed_region_with_id _ begin_alloc = ((_,_),end_alloc)` >>
  `MEM init (added_insts first st)` by
    (qpat_assum `MEM init (added_insts begin_alloc end_alloc)` mp_tac >>
     `ci_mono begin_alloc end_alloc` by
       (qpat_assum `compile_fixed_region_with_id _ begin_alloc = _` mp_tac >>
        simp[NoAsms, compile_fixed_region_with_id_def, comp_bind_def, comp_ignore_bind_def,
          comp_return_def, fresh_id_def, fresh_var_def, emit_def, ci_mono_def, cs_extends_def] >>
        disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
        qpat_x_assum `_ = end_alloc` (SUBST1_TAC o SYM) >> simp[]) >>
     mp_tac (Q.INST [`a` |-> `first`, `b` |-> `begin_alloc`, `c` |-> `end_alloc`] added_insts_append) >>
     mp_tac (Q.INST [`a` |-> `first`, `b` |-> `end_alloc`, `c` |-> `st`] added_insts_append) >>
     `ci_mono first end_alloc` by metis_tac[ci_mono_trans] >>
     fs[ci_mono_def] >> simp[]) >>
  `~MEM init (added_insts st last)` by
    (match_mp_tac (Q.INST [`first` |-> `first`] added_insts_before_not_after) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  fs[Abbr `init`]
QED

val digit_pointer = ``\P func roots opnd.
  ?v. opnd = Var v /\ ^write_base P func (FST roots) v /\ ^SEP func (SND roots) v``;

val digit_frame = ``\P func kept roots. EVERY (^digit_pointer P func roots) kept``;

val digit_pre = ``\kept roots st.
  ^write_base_invariant P first last func ce reserved roots st /\ ^digit_frame P func kept roots``;

val digit_counter = ``\func counter.
  ?init. MEM init (fn_insts func) /\ init.inst_opcode = ASSIGN /\ MEM counter init.inst_outputs``;

val digit_loop_pre = ``\counter kept roots st.
  ^write_base_invariant P first last func ce reserved roots st /\
  (^digit_frame P func kept roots /\ counter NOTIN FST roots /\ ^digit_counter func counter)``;

Triviality write_step_digit_alloc:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:buffer``] write_step) last (^write_base_invariant P first last func ce reserved)
    (compile_alloc_buffer bytes) (\b. ^digit_pre [b.buf_operand])
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  conj_tac >- simp[ci_mono_compile_alloc_buffer] >>
  map_every qx_gen_tac [`roots`,`st`,`v`,`next`] >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) >>
  mp_tac (full_beta (Q.INST [`n` |-> `bytes`] write_step_alloc_buffer)) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`roots`,`st`,`v`,`next`] mp_tac o CONJUNCT2) >>
  impl_tac >- (ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
  disch_then (Q.X_CHOOSE_THEN `after` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN ASSUME_TAC)))) >>
  qpat_assum `_ /\ SND roots SUBSET FST roots /\ _` (assume_tac o CONJUNCT1) >>
  mp_tac (full_beta (Q.INST [`issued` |-> `FST (roots:string set # string set)`,
    `before_emit` |-> `st`, `after_emit` |-> `next`, `buf` |-> `v`, `sz` |-> `bytes`]
    write_root_invariant_alloc_buffer)) >>
  impl_tac >- (ntac 4 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
  disch_then (Q.X_CHOOSE_THEN `name` (funpow 2 (CONJUNCTS_THEN2 ASSUME_TAC) kall_tac)) >>
  qexists_tac `after` >> conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  PURE_REWRITE_TAC [EVERY_DEF, AND_CLAUSES] >> BETA_TAC >> qexists_tac `name` >>
  asm_rewrite_tac[] >>
  qpat_assum `v.buf_operand = Var name` (fn eq =>
    qpat_assum `!v'. v.buf_operand = Var v' ==> (v' IN _ ==> v' IN _) /\ _`
      (STRIP_ASSUME_TAC o C MATCH_MP eq o Q.SPEC `name`) >>
    qpat_assum `!v'. v.buf_operand = Var v' ==> !r. _`
      (ASSUME_TAC o C MATCH_MP eq o Q.SPEC `name`)) >>
  asm_rewrite_tac[] >>
  qpat_assum `name IN fn_pv P func ==> _` match_mp_tac >> first_assum ACCEPT_TAC
QED

Triviality write_step_digit_counter_init:
  ALL_DISTINCT (state_insts last) ==>
  ^(inst [alpha |-> ``:unit``] write_step) last (^digit_pre kept)
    (emit_inst ASSIGN [Lit 0w] [counter]) (\u. ^digit_loop_pre counter kept)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> disch_tac >>
  conj_tac >- simp[ci_mono_emit_inst] >>
  map_every qx_gen_tac [`roots`,`st`,`u`,`next`] >>
  disch_then (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) STRIP_ASSUME_TAC) >>
  drule_then strip_assume_tac added_insts_emit_inst >>
  qabbrev_tac `init = mk_inst st.cs_next_id ASSIGN [Lit 0w] [counter]` >>
  `ci_mono st next` by (drule ci_mono_result_state >> simp[ci_mono_emit_inst]) >>
  `^write_root_invariant P first last func ce (FST roots) reserved next` by
    (CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
     match_mp_tac (full_beta (Q.INST [`before_emit` |-> `st`,
       `issued` |-> `FST (roots:string set # string set)`] write_root_invariant_append_nonwrites)) >>
     conj_tac >- qpat_assum `_ /\ SND roots SUBSET FST roots /\ _` (ACCEPT_TAC o CONJUNCT1) >>
     asm_simp_tac (srw_ss()) [Abbr `init`, mk_inst_def, mem_write_ops_def]) >>
  `MEM init (added_insts st last)` by
    (mp_tac (Q.INST [`a` |-> `st`, `b` |-> `next`, `c` |-> `last`] added_insts_append) >>
     fs[ci_mono_def] >> simp[]) >>
  `MEM init (fn_insts func)` by
    (qpat_assum `^write_root_invariant P first last func ce (FST roots) reserved next`
       (strip_assume_tac o BETA_RULE) >>
     qpat_assum `!inst. MEM inst (added_insts first next) ==> _` match_mp_tac >>
     mp_tac (Q.INST [`a` |-> `first`, `b` |-> `st`, `c` |-> `next`] added_insts_append) >>
     fs[ci_mono_def] >> simp[]) >>
  qexists_tac `roots` >> conj_tac >- simp[INTER_SUBSET] >>
  conj_tac >- (match_mp_tac (Q.INST [`before_emit` |-> `st`] value_only_write_append_current) >>
    ntac 3 (conj_tac >- first_assum (ACCEPT_TAC o full_beta)) >>
    asm_simp_tac (srw_ss()) [Abbr `init`, mk_inst_def, mem_write_ops_def]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac
  >- (match_mp_tac (full_beta (Q.INST [`st` |-> `st:compile_state`,`id` |-> `st.cs_next_id`]
        write_zero_assign_not_issued)) >>
      conj_tac >- qpat_assum `_ /\ SND roots SUBSET FST roots /\ _` (ACCEPT_TAC o CONJUNCT1) >>
      conj_tac >- first_assum ACCEPT_TAC >>
      qunabbrev_tac `init` >> conj_tac >> first_assum ACCEPT_TAC) >>
  qexists_tac `init` >> simp[Abbr `init`, mk_inst_def]
QED


Triviality digit_frame_insert:
  ^digit_frame P func kept roots ==> ^digit_frame P func kept (v INSERT FST roots,SND roots)
Proof
  simp[EVERY_MEM] >> rpt strip_tac >>
  qpat_assum `!e. MEM e kept ==> _` (qspec_then `e` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (Q.X_CHOOSE_THEN `name` strip_assume_tac) >>
  qexists_tac `name` >> simp[]
QED

Triviality write_step_digit_offset:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  fn_ptr_ok P func /\ MEM base_op kept /\
  (((opc = ADD \/ opc = SUB) /\ (?w. offset = Lit w)) \/
   (opc = SUB /\ offset = Var counter)) ==>
  ^(inst [alpha |-> ``:operand``] write_step) last (^digit_loop_pre counter kept)
    (emit_op opc [base_op;offset]) (\addr. ^digit_loop_pre counter (addr::kept))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 4 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  conj_tac >- simp[ci_mono_emit_op] >>
  map_every qx_gen_tac [`roots`,`st`,`v`,`next`] >>
  disch_then (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
    (funpow 2 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC)) STRIP_ASSUME_TAC) >>
  qpat_assum `_ /\ SND roots SUBSET FST roots /\ _` (assume_tac o CONJUNCT1) >>
  qpat_assum `_ /\ SND roots SUBSET FST roots /\ _` (assume_tac o cj 3) >>
  qpat_assum `EVERY _ kept`
    (mp_tac o full_beta o Q.SPEC `base_op` o REWRITE_RULE [EVERY_MEM]) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (Q.X_CHOOSE_THEN `base_name`
    (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC)) >>
  SUBGOAL_THEN ``opc = ADD \/ opc = SUB`` ASSUME_TAC
  >- (qpat_assum `_ \/ (opc = SUB /\ offset = Var counter)`
        (DISJ_CASES_THEN (CONJUNCTS_THEN ASSUME_TAC)) >> simp[]) >>
  `^write_scalar P func (FST roots) offset` by
    (CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
     qpat_assum `_ \/ (opc = SUB /\ offset = Var counter)`
       (DISJ_CASES_THEN2 (CONJUNCTS_THEN ASSUME_TAC) (CONJUNCTS_THEN ASSUME_TAC))
     >- (DISJ1_TAC >> first_assum ACCEPT_TAC) >>
     qpat_x_assum `opc = SUB` SUBST_ALL_TAC >>
     qpat_x_assum `offset = Var counter` SUBST_ALL_TAC >> simp[] >>
     mp_tac (full_beta (Q.INST [`issued` |-> `FST (roots:string set # string set)`,
       `before_emit` |-> `st`, `after_emit` |-> `next`,
       `result` |-> `v:operand`, `operands` |-> `[Var base_name; Var counter]`,
       `opc` |-> `SUB`] write_root_invariant_emit_nonwrite)) >>
     impl_tac
     >- (ntac 5 (conj_tac >- first_assum ACCEPT_TAC) >>
         simp[mk_inst_def, mem_write_ops_def]) >>
     disch_then (Q.X_CHOOSE_THEN `addr_name` (CONJUNCTS_THEN2 kall_tac
       (CONJUNCTS_THEN2 kall_tac (CONJUNCTS_THEN2 kall_tac (CONJUNCTS_THEN2 ASSUME_TAC kall_tac))))) >>
     match_mp_tac (Q.INST [`inst` |-> `mk_inst st.cs_next_id SUB [Var base_name; Var counter] [addr_name]`,
       `base_op` |-> `Var base_name`] fn_ptr_sub_offset_scalar) >>
     simp[mk_inst_def] >> conj_tac >> first_assum ACCEPT_TAC) >>
  mp_tac (full_beta (Q.INST [`issued` |-> `FST (roots:string set # string set)`,
    `before_emit` |-> `st`, `after_emit` |-> `next`,
    `result` |-> `v:operand`, `base_var` |-> `base_name`] write_root_invariant_emit_offset)) >>
  impl_tac >- (ntac 9 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum (ACCEPT_TAC o full_beta)) >>
  disch_then (Q.X_CHOOSE_THEN `addr_name` (funpow 4 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC)) >>
  `!name. v = Var name ==> ^SEP func (SND roots) name` by
    (BETA_TAC >> match_mp_tac (full_beta (Q.INST [
       `issued` |-> `FST (roots:string set # string set)`,
       `tags` |-> `SND (roots:string set # string set)`, `st` |-> `st`, `next` |-> `next`,
       `dst` |-> `Var base_name`, `displacement` |-> `offset`, `addr` |-> `v`]
       offset_origin_separated)) >> asm_rewrite_tac[] >>
     conj_tac >- first_assum (ACCEPT_TAC o full_beta) >> asm_simp_tac (srw_ss()) []) >>
  `counter <> addr_name` by
    (spose_not_then SUBST_ALL_TAC >>
     qpat_assum `?init. MEM init (fn_insts func) /\ _`
       (Q.X_CHOOSE_THEN `init` STRIP_ASSUME_TAC) >>
     drule_all singleton_output_definition >>
     disch_then (fn th => qpat_assum `init.inst_opcode = ASSIGN` mp_tac >> PURE_REWRITE_TAC [th]) >>
     qpat_assum `opc = ADD \/ opc = SUB` (DISJ_CASES_THEN SUBST_ALL_TAC) >>
     simp[mk_inst_def]) >>
  qexists_tac `(addr_name INSERT FST roots,SND roots)` >>
  conj_tac >- simp[pairTheory.FST, pairTheory.SND, SUBSET_DEF, IN_INTER] >>
  conj_tac
  >- (match_mp_tac (full_beta (Q.INST [`before_emit` |-> `st`] value_only_write_append)) >>
      ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
      drule added_insts_emit_op >> strip_tac >>
      qpat_assum `opc = ADD \/ opc = SUB` (DISJ_CASES_THEN SUBST_ALL_TAC) >>
      asm_simp_tac (srw_ss()) [mk_inst_def, mem_write_ops_def, SUBSET_DEF]) >>
  PURE_REWRITE_TAC [EVERY_DEF, pairTheory.FST, pairTheory.SND] >> BETA_TAC >>
  conj_tac
  >- (conj_tac
      >- (qexists_tac `addr_name` >> asm_simp_tac (srw_ss()) [] >>
          qpat_assum `!name. v = Var name ==> _` (fn th =>
            qpat_assum `v = Var addr_name` (ACCEPT_TAC o MATCH_MP (full_beta th)))) >>
      mp_tac (full_beta (Q.INST [`v` |-> `addr_name`, `roots` |-> `roots`]
        digit_frame_insert)) >>
      asm_rewrite_tac[]) >>
  asm_simp_tac (srw_ss()) []
QED

Triviality write_step_digit_store:
  MEM dst kept ==>
  ^(inst [alpha |-> ``:unit``] write_step) last (^digit_loop_pre counter kept)
    (emit_void MSTORE [dst; value]) (\u. ^digit_loop_pre counter kept)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> disch_tac >>
  match_mp_tac (full_beta (Q.INST [`frame` |->
    `\roots. ^digit_frame P func kept roots /\ counter NOTIN FST roots /\ ^digit_counter func counter`]
    write_step_emit_void)) >>
  simp[mk_inst_def, mem_write_ops_def, EVERY_MEM] >>
  rpt gen_tac >> strip_tac >>
  qpat_assum `!e. MEM e kept ==> _` (qspec_then `dst` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (Q.X_CHOOSE_THEN `name` strip_assume_tac) >> gvs[]
QED


fun digit_offset_tac counter kept name =
  write_bind_tac ``:operand`` `\addr. ^digit_loop_pre ^counter (addr::^kept)` >>
  conj_tac
  >- (match_mp_tac (full_beta write_step_digit_offset) >>
      ntac 3 (conj_tac >- first_assum ACCEPT_TAC) >> simp[]) >>
  Q.X_GEN_TAC name >> BETA_TAC;

fun digit_store_tac counter kept =
  write_bind_tac ``:unit`` `\u. ^digit_loop_pre ^counter ^kept` >>
  conj_tac >- (match_mp_tac (full_beta write_step_digit_store) >> simp[]) >>
  gen_tac >> BETA_TAC;

Triviality write_step_uint2str:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\ fn_ptr_ok P func ==>
  ^(inst [alpha |-> ``:operand``] write_base_step) P first last func ce reserved
    (compile_uint2str value digits bytes)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  PURE_REWRITE_TAC [builtinStringsTheory.compile_uint2str_def,
    fragFuelTheory.comp_bind_return, comp_ignore_bind_def] >> BETA_TAC >>
  write_bind_tac ``:buffer`` `\b. ^digit_pre [b.buf_operand]` >>
  conj_tac >- (match_mp_tac (full_beta write_step_digit_alloc) >> conj_tac >> first_assum ACCEPT_TAC) >>
  Q.X_GEN_TAC `allocated` >> BETA_TAC >>
  ntac 2 (no_write_abi_decode_tac []) >>
  ho_match_mp_tac (full_beta write_step_nonwriting_bind) >>
  conj_tac >- rpt no_write_abi_read_tac >>
  Q.X_GEN_TAC `counter` >> BETA_TAC >>
  write_bind_tac ``:unit`` `\u. ^digit_loop_pre counter [allocated.buf_operand]` >>
  conj_tac
  >- (match_mp_tac (full_beta write_step_digit_counter_init) >> first_assum ACCEPT_TAC) >>
  gen_tac >> BETA_TAC >>
  ntac 16 (no_write_abi_decode_tac []) >>
  no_write_abi_decode_tac [no_write_or_invoke_emit_rule `Mod`] >>
  no_write_abi_decode_tac [] >>
  digit_offset_tac ``counter:string`` ``[allocated.buf_operand]`` `digit_base` >>
  digit_offset_tac ``counter:string`` ``[digit_base;allocated.buf_operand]`` `digit_addr` >>
  digit_store_tac ``counter:string`` ``[digit_addr;digit_base;allocated.buf_operand]`` >>
  no_write_abi_decode_tac [no_write_or_invoke_emit_rule `Div`] >>
  ntac 5 (no_write_abi_decode_tac []) >>
  digit_offset_tac ``counter:string`` ``[digit_addr;digit_base;allocated.buf_operand]`` `zero_addr` >>
  digit_store_tac ``counter:string`` ``[zero_addr;digit_addr;digit_base;allocated.buf_operand]`` >>
  digit_offset_tac ``counter:string`` ``[zero_addr;digit_addr;digit_base;allocated.buf_operand]`` `zero_base` >>
  digit_offset_tac ``counter:string`` ``[zero_base;zero_addr;digit_addr;digit_base;allocated.buf_operand]``
    `zero_len` >>
  digit_store_tac ``counter:string`` ``[zero_len;zero_base;zero_addr;digit_addr;digit_base;allocated.buf_operand]`` >>
  ntac 3 (no_write_abi_decode_tac []) >>
  digit_offset_tac ``counter:string`` ``[zero_len;zero_base;zero_addr;digit_addr;digit_base;allocated.buf_operand]``
    `final_base` >>
  digit_offset_tac ``counter:string``
    ``[final_base;zero_len;zero_base;zero_addr;digit_addr;digit_base;allocated.buf_operand]`` `final_len` >>
  digit_store_tac ``counter:string``
    ``[final_len;final_base;zero_len;zero_base;zero_addr;digit_addr;digit_base;allocated.buf_operand]`` >>
  ntac 3 (no_write_abi_decode_tac []) >>
  ho_match_mp_tac (full_beta write_step_return_with_post) >>
  rpt gen_tac >> disch_then (CONJUNCTS_THEN2 ACCEPT_TAC kall_tac)
QED


val write_expr_step = ``\P first last func ce reserved E R e expected.
  E ce /\ ~supported_expr_exists R e ==>
  ^(inst [alpha |-> ``:vyper_value``] write_step) last
    (^write_base_invariant P first last func ce reserved)
    (compile_expr ce expected e)
    (\v. ^write_base_invariant P first last func ce reserved)``;

Theorem write_step_expressions:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\ fn_ptr_ok P func /\
  ^writer_guards E R ret_buf_label ==>
  !ce e expected. ^write_expr_step P first last func ce reserved E R e expected
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 3 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  mp_tac (full_beta write_steps_from_expr_bodies) >>
  impl_tac
  >- (ntac 4 (conj_tac >- first_assum ACCEPT_TAC) >>
      conj_tac
      >- (rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
          match_mp_tac (full_beta write_step_expr_body) >>
          ntac 9 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
      conj_tac
      >- (rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
          match_mp_tac (full_beta write_step_builtin_body_with_digits) >>
          ntac 3 (conj_tac >- first_assum ACCEPT_TAC) >>
          conj_tac >- (rpt gen_tac >> match_mp_tac (full_beta write_step_uint2str) >>
            ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
          ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
      rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
      match_mp_tac (full_beta write_step_type_builtin_body) >>
      ntac 5 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC kall_tac) >>
  map_every qx_gen_tac [`ce`,`e`,`expected`] >>
  qpat_assum `!ce ty e. E ce /\ ~supported_expr_exists R e ==> _`
    (qspecl_then [`ce`,`expected`,`e`] ACCEPT_TAC)
QED

Triviality write_step_stmt_list_bind:
  ^writer_guards E R ret_buf_label /\ E ce /\ ce.ce_alloca_locals /\
  ~supported_stmt_expr_exists R item /\ ~supported_stmts_expr_exists R stmts /\
  (!inner. E inner /\ inner.ce_alloca_locals /\ ^stmt_declared_env inner ce item ==>
    ^abi_decode_step last (^write_base_invariant P first last func ce reserved)
      (compile_stmt inner lc ty item) (\v. ^write_base_invariant P first last func inner reserved)) /\
  (!inner. E inner /\ inner.ce_alloca_locals ==>
    ^abi_decode_step last (^write_base_invariant P first last func inner reserved)
      (compile_stmts inner lc ty stmts) (\v. ^write_base_invariant P first last func inner reserved)) ==>
  ^abi_decode_step last (^write_base_invariant P first last func ce reserved)
    (do inner <- declare_stmt_local ce item;
        compile_stmt inner lc ty item;
        compile_stmts inner lc ty stmts
     od)
    (\v. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 5 (CONJUNCTS_THEN2 ASSUME_TAC) (CONJUNCTS_THEN ASSUME_TAC)) >>
  qpat_assum `_ /\ _ /\ _ /\ (!ce name ty st. E ce ==> _)` (assume_tac o cj 4) >>
  Cases_on `item` >>
  PURE_REWRITE_TAC [stmtLoweringTheory.declare_stmt_local_def, comp_ignore_bind_def,
    fragFuelTheory.comp_bind_return] >> BETA_TAC >>
  ALL_TAC >~ [`comp_bind (declare_local _ _ _) _`] >-
    (rename1 `declare_local ce name vty` >>
     ho_match_mp_tac (full_beta write_step_declare_bind) >>
     ntac 3 (conj_tac >- first_assum ACCEPT_TAC) >>
     qx_gen_tac `inner` >>
     disch_then (CONJUNCTS_THEN2 ASSUME_TAC (Q.X_CHOOSE_THEN `v` ASSUME_TAC)) >>
     `inner.ce_alloca_locals` by (asm_simp_tac (srw_ss()) [] >> Cases_on `vty` >> simp[]) >>
     ho_match_mp_tac (full_beta (Q.INST [`inner` |-> `inner`] write_step_restore_env)) >>
     write_bind_tac ``:unit`` `\v. ^write_base_invariant P first last func inner reserved` >>
     conj_tac
     >- (qpat_assum `!inner. E inner /\ inner.ce_alloca_locals /\ _ ==> _`
           (qspec_then `inner` match_mp_tac) >>
         ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
         PURE_REWRITE_TAC [TypeBase.case_def_of ``:stmt``] >> BETA_TAC >>
         qexists_tac `v` >> first_assum ACCEPT_TAC) >>
     gen_tac >> first_assum match_mp_tac >> conj_tac >> first_assum ACCEPT_TAC) >>
  (write_bind_tac ``:unit`` `\v. ^write_base_invariant P first last func ce reserved` >>
   conj_tac
   >- (qpat_assum `!inner. E inner /\ inner.ce_alloca_locals /\ _ ==> _`
         (qspec_then `ce` match_mp_tac) >>
       ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
       PURE_REWRITE_TAC [TypeBase.case_def_of ``:stmt``] >> BETA_TAC >> REFL_TAC) >>
   gen_tac >> first_assum match_mp_tac >> conj_tac >> first_assum ACCEPT_TAC)
QED


fun write_typed_expression_tac (goal as (_, target)) =
  case strip_comb (write_action target) of
    (head, [env, expected, expr]) =>
      if same_const head ``compile_expr`` then
        (qpat_assum `!env e aty. E env /\ ~supported_expr_exists R e ==> _`
           (fn th => match_mp_tac (SPECL [env, expr, expected] th)) >>
         conj_tac >- first_assum ACCEPT_TAC >>
         FIRST [first_assum ACCEPT_TAC, first_assum (fn rule =>
           close_write_tac (match_mp_tac rule >> first_assum ACCEPT_TAC)),
           qpat_assum `MEM _ (_ :: _)`
             (DISJ_CASES_TAC o PURE_REWRITE_RULE [MEM])
           >- (pop_assum SUBST_ALL_TAC >> first_assum ACCEPT_TAC) >>
           qpat_assum `MEM _ _` (fn member => first_assum (MATCH_ACCEPT_TAC o C MATCH_MP member))]) goal
      else NO_TAC goal
  | _ => NO_TAC goal;

fun write_statement_premises_tac goal ctxt =
  FIRST [first_assum ACCEPT_TAC, write_typed_expression_tac,
    first_assum (fn th => close_write_tac (match_mp_tac th >> first_assum ACCEPT_TAC)),
    first_assum (fn th => close_write_tac
      (match_mp_tac (PURE_REWRITE_RULE [AND_IMP_INTRO] th) >>
       ASM_SIMP_TAC bool_ss [UNWIND_THM2, UNWIND_THM1])),
    gen_tac >> write_statement_premises_tac,
    disch_tac >> write_statement_premises_tac,
    conj_tac >> write_statement_premises_tac] goal ctxt;

val write_assume_target_support =
  ASSUME_TAC o SIMP_RULE bool_ss [supportedExprTraverseTheory.supported_target_exists_indices,
    listTheory.NOT_EXISTS, EVERY_MEM, combinTheory.o_DEF];

val write_target_statement_tac =
  qpat_assum `~supported_target_exists R _` write_assume_target_support >>
  write_statement_premises_tac;

val write_assert_premises_tac =
  match_mp_tac (full_beta write_step_assert_stmt) >>
  PURE_REWRITE_TAC [TypeBase.case_def_of ``:assert_reason``] >> BETA_TAC >>
  PURE_REWRITE_TAC [TypeBase.case_def_of ``:raise_reason``] >> BETA_TAC >>
  PURE_REWRITE_TAC [AND_CLAUSES];

val write_raise_premises_tac =
  match_mp_tac (full_beta write_step_raise_stmt) >>
  PURE_REWRITE_TAC [TypeBase.case_def_of ``:raise_reason``] >> BETA_TAC >>
  PURE_REWRITE_TAC [AND_CLAUSES];

Triviality write_step_statements:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\ fn_ptr_ok P func /\
  ^writer_guards E R ret_buf_label /\
  (!ce e expected. ^write_expr_step P first last func ce reserved E R e expected) ==>
  (!ce lc ty stmt outer. E ce /\ ~supported_stmt_expr_exists R stmt /\
    ce.ce_alloca_locals /\ ^stmt_declared_env ce outer stmt ==>
    ^abi_decode_step last (^write_base_invariant P first last func outer reserved)
      (compile_stmt ce lc ty stmt) (\u. ^write_base_invariant P first last func ce reserved)) /\
  (!ce lc ty stmts. E ce /\ ~supported_stmts_expr_exists R stmts /\ ce.ce_alloca_locals ==>
    ^abi_decode_step last (^write_base_invariant P first last func ce reserved)
      (compile_stmts ce lc ty stmts) (\u. ^write_base_invariant P first last func ce reserved))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 4 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  qpat_assum `_ /\ _ /\ _ /\ (!ce name ty st. E ce ==> _)` (assume_tac o cj 4) >>
  ho_match_mp_tac stmtLoweringTheory.compile_stmt_ind >> rpt conj_tac >>
  rpt (FIRST [gen_tac, disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)]) >>
  RULE_ASSUM_TAC (BETA_RULE o PURE_REWRITE_RULE [TypeBase.case_def_of ``:stmt``]) >>
  RULE_ASSUM_TAC (PURE_REWRITE_RULE [
    supportedStmtTraverseTheory.supported_stmt_expr_exists_def,
    supportedStmtTraverseTheory.supported_assignment_exists_def,
    supportedStmtTraverseTheory.supported_iterator_exists_def,
    supportedStmtTraverseTheory.supported_assert_exists_def,
    supportedStmtTraverseTheory.supported_raise_exists_def,
    supportedExprTraverseTheory.supported_expr_exists_def, DE_MORGAN_THM, NOT_CLAUSES]) >>
  rpt (qpat_x_assum `~_ /\ ~_` (CONJUNCTS_THEN ASSUME_TAC)) >>
  ALL_TAC >~ [`compile_stmt _ _ _ (AnnAssign _ _ _)`] >-
    (qpat_x_assum `?v. _ = _` (CHOOSE_THEN SUBST_ALL_TAC) >>
     match_mp_tac (full_beta write_step_annassign_declared) >>
     ntac 3 (conj_tac >- first_assum ACCEPT_TAC) >>
     write_typed_expression_tac) >>
  TRY (rename1 `compile_stmt ce _ _ _` >>
    qpat_x_assum `ce = outer` (SUBST_ALL_TAC o SYM)) >>
  RULE_ASSUM_TAC (PURE_REWRITE_RULE [vyperASTTheory.stmt_distinct,
    FORALL_SIMP, IMP_CLAUSES, AND_CLAUSES]) >>
  ALL_TAC >~ [`compile_stmts _ _ _ (_::_)`] >-
    (PURE_ONCE_REWRITE_TAC [stmtLoweringTheory.compile_stmt_def] >>
     write_bind_tac ``:compile_state`` `\v. ^write_base_invariant P first last func ce reserved` >>
     conj_tac
     >- (match_mp_tac (full_beta write_base_nonwriting) >>
         MATCH_ACCEPT_TAC (full_beta no_write_get)) >>
     gen_tac >>
     IF_CASES_TAC >- write_base_return_tac >>
     match_mp_tac (full_beta write_step_stmt_list_bind) >>
     ntac 5 (conj_tac >- first_assum ACCEPT_TAC) >>
     conj_tac
     >- (qx_gen_tac `inner` >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
         qpat_assum `!cs ce. ~block_is_terminated cs ==> !outer:compile_env. _`
           (qspecl_then [`cs`,`inner`] mp_tac) >>
         impl_tac >- first_assum ACCEPT_TAC >>
         disch_then (qspec_then `ce` mp_tac) >>
         impl_tac >- (ntac 3 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
         disch_then ACCEPT_TAC) >>
     qx_gen_tac `inner` >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
     qpat_assum `!cs ce. ~block_is_terminated cs ==> E ce /\ _ ==> _`
       (qspecl_then [`cs`,`inner`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     impl_tac >- (ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  ALL_TAC >~ [`compile_stmt _ _ _ (Assign (TupleTarget _) _)`] >-
    (match_mp_tac (full_beta write_step_tuple_assign) >>
     ntac 3 (conj_tac >- first_assum ACCEPT_TAC) >> conj_tac
     >- (`!ts. supported_assignments_exists R ts <=> EXISTS (supported_assignment_exists R) ts` by
           (Induct >> simp[supportedStmtTraverseTheory.supported_assignment_exists_def]) >>
         qpat_assum `!ts. supported_assignments_exists R ts <=> _` (fn eq =>
           qpat_assum `~supported_assignments_exists R _`
             (ASSUME_TAC o SIMP_RULE bool_ss [eq, listTheory.NOT_EXISTS, EVERY_MEM, combinTheory.o_DEF])) >>
         qx_gen_tac `target` >> disch_tac >> gen_tac >> disch_tac >>
         `~supported_target_exists R target` by
           (qpat_assum `!t. MEM t _ ==> ~supported_assignment_exists R t`
              (qspec_then `BaseTarget target` (match_mp_tac o PURE_REWRITE_RULE
                [supportedStmtTraverseTheory.supported_assignment_exists_def])) >>
            first_assum ACCEPT_TAC) >>
         qpat_assum `~supported_target_exists R _` write_assume_target_support >>
         write_typed_expression_tac) >>
     write_typed_expression_tac) >>
  ALL_TAC >~ [`compile_stmt _ _ _ (Assign (BaseTarget _) _)`] >-
    (match_mp_tac (full_beta write_step_assign_target) >> write_target_statement_tac) >>
  ALL_TAC >~ [`compile_stmt _ _ _ (AugAssign _ _ _ _)`] >-
    (match_mp_tac (full_beta write_step_augassign) >> write_target_statement_tac) >>
  ALL_TAC >~ [`compile_stmt _ _ _ (Extend _ _)`] >-
    (match_mp_tac (full_beta write_step_extend_stmt) >> write_target_statement_tac) >>
  ALL_TAC >~ [`compile_stmt _ _ _ (Append _ _)`] >-
    (match_mp_tac (full_beta write_step_append_stmt) >> write_target_statement_tac) >>
  ALL_TAC >~ [`compile_stmt _ _ _ (Log _ _)`] >-
    (qpat_assum `~supported_exprs_exists R _` write_assume_arg_support >>
     match_mp_tac (full_beta write_step_log_stmt) >> write_statement_premises_tac) >>
  ALL_TAC >~ [`compile_stmt _ _ _ (Return (SOME _))`] >-
    (match_mp_tac (full_beta write_step_return_stmt) >> write_statement_premises_tac) >>
  ALL_TAC >~ [`compile_stmt _ _ _ (If _ _ _)`] >-
    (match_mp_tac (full_beta write_step_if_stmt) >> write_statement_premises_tac) >>
  ALL_TAC >~ [`compile_stmt _ _ _ (For _ _ (Array _) _ _)`] >-
    (match_mp_tac (full_beta write_step_array_loop) >> write_statement_premises_tac) >>
  ALL_TAC >~ [`compile_stmt _ _ _ (For _ _ (Range _ _) _ _)`] >-
    (match_mp_tac (full_beta write_step_range_loop) >> write_statement_premises_tac) >>
  rpt (qpat_x_assum `~EXISTS _ _`
    (ASSUME_TAC o SIMP_RULE bool_ss [listTheory.NOT_EXISTS, EVERY_MEM, combinTheory.o_DEF])) >>
  ALL_TAC >~ [`compile_stmt _ _ _ (Assert _ AssertBare)`] >-
    (write_assert_premises_tac >> ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
     write_typed_expression_tac) >>
  ALL_TAC >~ [`compile_stmt _ _ _ (Assert _ AssertUnreachable)`] >-
    (write_assert_premises_tac >> ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
     write_typed_expression_tac) >>
  ALL_TAC >~ [`compile_stmt _ _ _ (Assert _ (AssertReason _))`] >-
    (write_assert_premises_tac >> write_statement_premises_tac) >>
  ALL_TAC >~ [`compile_stmt _ _ _ (Assert _ (AssertCustomError _))`] >-
    (write_assert_premises_tac >> write_statement_premises_tac) >>
  ALL_TAC >~ [`compile_stmt _ _ _ (Raise RaiseBare)`] >-
    (write_raise_premises_tac >> conj_tac >> first_assum ACCEPT_TAC) >>
  ALL_TAC >~ [`compile_stmt _ _ _ (Raise RaiseUnreachable)`] >-
    (write_raise_premises_tac >> conj_tac >> first_assum ACCEPT_TAC) >>
  ALL_TAC >~ [`compile_stmt _ _ _ (Raise (RaiseReason _))`] >-
    (write_raise_premises_tac >> write_statement_premises_tac) >>
  ALL_TAC >~ [`compile_stmt _ _ _ (Raise (RaiseCustomError _))`] >-
    (write_raise_premises_tac >> write_statement_premises_tac) >>
  ALL_TAC >~ [`compile_stmt _ _ _ (Expr _)`] >-
    (PURE_ONCE_REWRITE_TAC [stmtLoweringTheory.compile_stmt_def] >>
     PURE_REWRITE_TAC [comp_ignore_bind_def] >>
     write_bind_tac ``:vyper_value`` `\v. ^write_base_invariant P first last func ce reserved` >>
     conj_tac >- write_typed_expression_tac >>
     gen_tac >> write_base_return_tac) >>
  ALL_TAC >~ [`compile_stmt _ _ _ (Return NONE)`] >-
    (PURE_ONCE_REWRITE_TAC [stmtLoweringTheory.compile_stmt_def] >>
     PURE_REWRITE_TAC [comp_ignore_bind_def, LET_THM] >>
     qabbrev_tac `guard = ce.ce_nonreentrant` >> PairCases_on `guard` >>
     rpt (FIRST [
       CHANGED_TAC (PURE_REWRITE_TAC [pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND] >> BETA_TAC),
       write_control_tac ``ce:compile_env`` [
         close_write_tac (match_mp_tac (full_beta write_base_nonwriting) >>
           MATCH_ACCEPT_TAC (full_beta no_write_return_unlock)),
         close_write_tac (match_mp_tac (full_beta write_base_nonwriting) >>
           MATCH_ACCEPT_TAC (full_beta no_write_external_return_unlock))],
       gen_tac])) >>
  PURE_ONCE_REWRITE_TAC [stmtLoweringTheory.compile_stmt_def] >>
  PURE_REWRITE_TAC [comp_ignore_bind_def, LET_THM] >> BETA_TAC >>
  rpt (FIRST [write_control_tac ``ce:compile_env`` [], gen_tac])
QED

Triviality write_step_compile_stmts:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  fn_ptr_ok P func /\ ce.ce_alloca_locals /\
  ^writer_guards E R ret_buf_label /\ E ce /\ ~supported_stmts_expr_exists R stmts ==>
  ^abi_decode_step last (^write_base_invariant P first last func ce reserved)
    (compile_stmts ce lc ty stmts) (\u. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 6 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  mp_tac (full_beta write_step_statements) >>
  impl_tac
  >- (ntac 4 (conj_tac >- first_assum ACCEPT_TAC) >>
      match_mp_tac (full_beta write_step_expressions) >>
      ntac 3 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
  disch_then (CONJUNCTS_THEN2 kall_tac
    (qspecl_then [`ce`, `lc`, `ty`, `stmts`] match_mp_tac)) >>
  ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC
QED

Triviality no_write_nonreentrant_entry:
  ^(inst [alpha |-> ``:unit``] instruction_suffix_step) (^no_write_or_invoke)
    (if nr then compile_nonreentrant_lock key trans view else return ())
Proof
  BETA_TAC >> PURE_REWRITE_TAC [compile_nonreentrant_lock_def, comp_ignore_bind_def] >>
  rpt (FIRST [MATCH_ACCEPT_TAC (no_write_or_invoke_emit_rule `TLOAD`),
    MATCH_ACCEPT_TAC (no_write_or_invoke_emit_rule `SLOAD`), no_write_abi_read_tac])
QED

Triviality no_write_check_not_payable:
  ^(inst [alpha |-> ``:unit``] instruction_suffix_step) (^no_write_or_invoke)
    (if ~payable then
       do value <- emit_op CALLVALUE [];
          is_zero <- emit_op ISZERO [value];
          emit_void ASSERT [is_zero]
       od
     else return ())
Proof
  BETA_TAC >>
  rpt (FIRST [MATCH_ACCEPT_TAC (no_write_or_invoke_emit_rule `CALLVALUE`), no_write_abi_read_tac])
QED

Triviality no_write_abi_arg_guard:
  ^(inst [alpha |-> ``:unit``] instruction_suffix_step) (^no_write_or_invoke)
    (compile_abi_arg_ptr_guard opc src parent)
Proof
  BETA_TAC >> PURE_REWRITE_TAC [moduleLoweringTheory.compile_abi_arg_ptr_guard_def, comp_ignore_bind_def] >>
  rpt no_write_abi_read_tac
QED

val writer_body_guard = ``\E R (ce:compile_env) ss.
  E ce /\ ~supported_stmts_expr_exists R ss``;

Triviality write_step_guarded_body:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  fn_ptr_ok P func /\ ce.ce_alloca_locals /\
  ^writer_guards E R ret_buf_label /\
  ^writer_body_guard E R ce stmts ==>
  ^(inst [alpha |-> ``:unit``] write_base_step) P first last func ce reserved
    (compile_guarded_body ce nr key trans view stmts ret)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 5 (CONJUNCTS_THEN2 ASSUME_TAC) (CONJUNCTS_THEN ASSUME_TAC)) >>
  PURE_REWRITE_TAC [moduleLoweringTheory.compile_guarded_body_def, comp_ignore_bind_def] >>
  BETA_TAC >> write_base_bind_tac ``:unit`` >> conj_tac
  >- (match_mp_tac (full_beta write_base_nonwriting) >>
      MATCH_ACCEPT_TAC (full_beta no_write_nonreentrant_entry)) >>
  gen_tac >> write_base_bind_tac ``:unit`` >> conj_tac
  >- (match_mp_tac (full_beta write_step_compile_stmts) >>
      ntac 6 (conj_tac >- first_assum ACCEPT_TAC) >>
      first_assum ACCEPT_TAC) >>
  gen_tac >> match_mp_tac (full_beta write_base_nonwriting) >>
  Cases_on `ret` >> PURE_REWRITE_TAC [optionTheory.option_case_def] >> BETA_TAC >>
  rpt (FIRST [
    MATCH_ACCEPT_TAC (full_beta no_write_get),
    MATCH_ACCEPT_TAC (full_beta no_write_external_return_unlock),
    no_write_abi_read_tac])
QED

Triviality write_step_fallback_body:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  fn_ptr_ok P func /\ ce.ce_alloca_locals /\
  ^writer_guards E R ret_buf_label /\
  ^writer_body_guard E R ce stmts ==>
  ^(inst [alpha |-> ``:unit``] write_base_step) P first last func ce reserved
    (compile_fallback_body ce payable nr key trans view stmts ret)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 5 (CONJUNCTS_THEN2 ASSUME_TAC) (CONJUNCTS_THEN ASSUME_TAC)) >>
  PURE_REWRITE_TAC [moduleLoweringTheory.compile_fallback_body_def, comp_ignore_bind_def] >>
  BETA_TAC >> write_base_bind_tac ``:unit`` >> conj_tac
  >- (match_mp_tac (full_beta write_base_nonwriting) >>
      MATCH_ACCEPT_TAC (full_beta no_write_check_not_payable)) >>
  gen_tac >> match_mp_tac (full_beta write_step_guarded_body) >>
  ntac 6 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC
QED


val function_write_roots = ``\P func. EVERY (\inst.
  !ops. mem_write_ops inst = SOME ops ==> inline_ptr_single_root P func ops.iao_ofst)
  (fn_insts func)``;

val guarded_function_write_roots = ``\P func ret_buf_label.
  ^function_write_roots P func /\
  (!call label args.
    MEM call (fn_insts func) /\ call.inst_opcode = INVOKE /\
    decode_invoke call = SOME (label,args) /\ ret_buf_label label ==>
    ?r rest. args = Var r :: rest /\ r IN alloca_roots func /\
      !i ops d. MEM i (fn_insts func) /\ mem_write_ops i = SOME ops /\
        ops.iao_ofst = Var d ==> d NOTIN pointer_derived_vars func {r})``;

Triviality final_write_root_invariant:
  ^write_base_invariant P first last func ce reserved roots last /\
  (!i. MEM i (fn_insts func) ==> MEM i (added_insts first last)) ==>
  ^guarded_function_write_roots P func ret_buf_label
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (CONJUNCTS_THEN2
    (funpow 6 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) ASSUME_TAC) >>
  conj_tac
  >- (PURE_REWRITE_TAC [EVERY_MEM] >> BETA_TAC >> rpt strip_tac >>
      rename1 `MEM inst (fn_insts func)` >>
      match_mp_tac (full_beta (Q.INST [`st` |-> `last`, `ce` |-> `ce:compile_env`,
        `reserved` |-> `reserved:string -> instruction -> bool`, `issued` |-> `FST (roots:string set # string set)`,
        `inst` |-> `inst:instruction`] write_root_invariant_write)) >>
      conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >- (first_assum irule >> first_assum ACCEPT_TAC) >>
      first_assum ACCEPT_TAC) >>
  map_every qx_gen_tac [`call`, `label`, `args`] >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `MEM call (added_insts first last)` by (first_assum irule >> first_assum ACCEPT_TAC) >>
  qpat_assum `EVERY (\inst. !label args. _ ==> ?r rest. _) _`
    (fn th => mp_tac (SPEC ``call:instruction`` (PURE_REWRITE_RULE [EVERY_MEM] th))) >>
  BETA_TAC >> impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`label`,`args`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (Q.X_CHOOSE_THEN `r` (Q.X_CHOOSE_THEN `rest` (CONJUNCTS_THEN ASSUME_TAC))) >>
  map_every qexists_tac [`r`,`rest`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- (qpat_assum `SND roots SUBSET alloca_roots func`
    (match_mp_tac o SIMP_RULE bool_ss [SUBSET_DEF]) >> first_assum ACCEPT_TAC) >>
  map_every qx_gen_tac [`i`,`ops`,`d`] >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `MEM i (added_insts first last)` by (first_assum irule >> first_assum ACCEPT_TAC) >>
  qpat_assum `EVERY (\inst. !ops d r. _ ==> _) _`
    (fn th => mp_tac (SPEC ``i:instruction`` (PURE_REWRITE_RULE [EVERY_MEM] th))) >>
  BETA_TAC >> impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`ops`,`d`,`r`] match_mp_tac) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Triviality packed_write_step_roots:
  ^write_step last (^write_base_invariant P first last func ce (\v inst. F)) action
    (\out. ^write_base_invariant P first last func (final_env out) (\v inst. F)) /\
  action first = (result,last) /\
  fn_has_code first last func /\
  (!name opnd sz. FLOOKUP ce.ce_vars name <> SOME (PtrVar opnd sz)) /\
  ce.ce_return_buf = NONE /\ ce.ce_imm_alloca = NONE /\
  (!inst. MEM inst (fn_insts func) ==> MEM inst (added_insts first last)) ==>
  ^guarded_function_write_roots P func ret_buf_label
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (CONJUNCTS_THEN2 (CONJUNCTS_THEN ASSUME_TAC)
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) >>
  `ci_mono first last` by
    (drule ci_mono_result_state >> disch_then match_mp_tac >>
     first_assum (MATCH_ACCEPT_TAC o SPEC_ALL)) >>
  `^write_base_invariant P first last func ce (\v inst. F) ({},{}) first` by
    (CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
     PURE_REWRITE_TAC [pairTheory.FST, pairTheory.SND] >>
     conj_tac >- (match_mp_tac (full_beta write_root_invariant_start) >>
       rpt conj_tac >> first_assum ACCEPT_TAC) >>
     simp[added_insts_def, ci_mono_refl]) >>
  qpat_assum `!roots st v next. _ /\ action st = _ /\ _ ==> _`
    (qspecl_then [`({},{}):string set # string set`, `first`, `result`, `last`] mp_tac) >>
  impl_tac
  >- (conj_tac >- first_assum (ACCEPT_TAC o full_beta) >>
      conj_tac >- first_assum ACCEPT_TAC >> simp[ci_mono_refl]) >>
  disch_then (Q.X_CHOOSE_THEN `roots` (CONJUNCTS_THEN2 kall_tac ASSUME_TAC)) >>
  match_mp_tac (full_beta (Q.INST [`ce` |-> `(final_env:'a -> compile_env) result`,
    `roots` |-> `roots:string set # string set`, `last` |-> `last:compile_state`,
    `reserved` |-> `\v inst. F`] final_write_root_invariant)) >>
  conj_tac >> first_assum ACCEPT_TAC
QED


Triviality write_base_invariant_rebind:
  ^write_base_invariant P first last func ce reserved roots st /\
  ^separated_write_operand P func roots opnd ==>
  ^write_base_invariant P first last func
    (ce with ce_vars := ce.ce_vars |+ (name,PtrVar opnd sz)) reserved roots st
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN ASSUME_TAC)) >>
  qpat_assum `_ /\ SND _ SUBSET FST _ /\ _`
    (CONJUNCTS_THEN2 ASSUME_TAC (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) >>
  conj_tac
  >- (match_mp_tac (full_beta (Q.INST [`ce` |-> `ce`, `opnd` |-> `opnd`]
        write_root_invariant_rebind_usable)) >> conj_tac >> first_assum ACCEPT_TAC) >>
  simp_tac bool_ss [compile_env_accfupds] >>
  ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac
  >- (map_every qx_gen_tac [`key`, `w`, `n`] >>
      Cases_on `key = name` >> simp[FLOOKUP_UPDATE] >> metis_tac[]) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Triviality write_step_register_abi_arg:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\ ^abi_load opc ==>
  ^(inst [alpha |-> ``:compile_env``] write_step) last
    (^write_base_invariant P first last func ce reserved)
    (compile_register_abi_arg ce name prim dyn decoder nbytes offset opc hi base_adj)
    (\out. ^write_base_invariant P first last func out reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  PURE_REWRITE_TAC [moduleLoweringTheory.compile_register_abi_arg_def, LET_THM,
    comp_ignore_bind_def] >> BETA_TAC >>
  write_base_bind_tac ``:operand`` >> conj_tac
  >- (match_mp_tac (full_beta write_base_nonwriting) >> prove_nonwrite_tac) >>
  gen_tac >> write_base_bind_tac ``:operand`` >> conj_tac
  >- (match_mp_tac (full_beta write_base_nonwriting) >> IF_CASES_TAC >>
      rpt (FIRST [MATCH_ACCEPT_TAC (full_beta no_write_abi_arg_guard),
        close_write_tac (match_mp_tac (full_beta no_write_abi_load) >> first_assum ACCEPT_TAC),
        no_write_abi_read_tac])) >>
  gen_tac >> allocate_write_buffer_tac `arg_buf` >>
  write_bind_tac ``:unit`` `\u. ^write_at P first last func ce reserved arg_buf.buf_operand` >>
  conj_tac
  >- (mp_tac (full_beta write_step_abi_decode) >>
      impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then (CONJUNCTS_THEN2
        (match_mp_tac o full_beta o PURE_REWRITE_RULE [EVERY_DEF, AND_CLAUSES]) kall_tac) >>
      first_assum ACCEPT_TAC) >>
  gen_tac >> ho_match_mp_tac (full_beta write_step_return_with_post) >>
  PURE_REWRITE_TAC [ce_vars_bind_ptr] >> rpt gen_tac >> disch_tac >>
  match_mp_tac (full_beta write_base_invariant_rebind) >> first_assum ACCEPT_TAC
QED

fun write_register_args_cases_tac def =
  rpt gen_tac >> PURE_REWRITE_TAC [def] >>
  Cases_on `FLOOKUP ce.ce_vars name` >>
  qpat_assum `FLOOKUP ce.ce_vars name = _`
    (fn eq => PURE_REWRITE_TAC [eq, optionTheory.option_case_def]) >>
  BETA_TAC >- first_assum (MATCH_ACCEPT_TAC o SPEC_ALL) >>
  rename1 `FLOOKUP ce.ce_vars name = SOME loc` >>
  Cases_on `var_location_memory_size loc` >>
  qpat_assum `var_location_memory_size loc = _`
    (fn eq => PURE_REWRITE_TAC [eq, optionTheory.option_case_def]) >>
  BETA_TAC >- first_assum (MATCH_ACCEPT_TAC o SPEC_ALL);

val write_registered_arg_bind_tac =
  write_bind_tac ``:compile_env`` `\out. ^write_base_invariant P first last func out reserved` >>
  conj_tac
  >- (match_mp_tac (full_beta write_step_register_abi_arg) >>
      ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >> simp[]) >>
  gen_tac >> BETA_TAC >> first_assum (MATCH_ACCEPT_TAC o SPEC_ALL);

Triviality write_step_register_positional_args:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  !args ce offset.
    ^(inst [alpha |-> ``:compile_env``] write_step) last
      (^write_base_invariant P first last func ce reserved)
      (compile_register_positional_args ce args offset)
      (\out. ^write_base_invariant P first last func out reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  Induct >- (rpt gen_tac >> PURE_REWRITE_TAC [moduleLoweringTheory.compile_register_positional_args_def] >>
    ho_match_mp_tac (full_beta write_step_return_with_post) >> simp[]) >>
  qx_gen_tac `arg` >> PairCases_on `arg` >>
  qmatch_goalsub_rename_tac `compile_register_positional_args _ ((name,_,_,_,_)::_)` >>
  write_register_args_cases_tac moduleLoweringTheory.compile_register_positional_args_def >>
  write_registered_arg_bind_tac
QED

Triviality write_step_register_constructor_args:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  !args ce offset data_sz.
    ^(inst [alpha |-> ``:compile_env``] write_step) last
      (^write_base_invariant P first last func ce reserved)
      (compile_register_constructor_args ce args offset data_sz)
      (\out. ^write_base_invariant P first last func out reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  Induct >- (rpt gen_tac >> PURE_REWRITE_TAC [moduleLoweringTheory.compile_register_constructor_args_def] >>
    ho_match_mp_tac (full_beta write_step_return_with_post) >> simp[]) >>
  qx_gen_tac `arg` >> PairCases_on `arg` >>
  qmatch_goalsub_rename_tac `compile_register_constructor_args _ ((name,_,_,_,_)::_)` >>
  write_register_args_cases_tac moduleLoweringTheory.compile_register_constructor_args_def >>
  write_registered_arg_bind_tac
QED


val kwarg_addresses = ``MAP (\(name,dst,ty,expr). dst):
  (string # operand # type # expr) list -> operand list``;

Triviality write_step_keep_address:
  MEM dst kept /\
  ^write_step last (^abi_pre [dst]) action (\v. ^abi_pre [dst]) ==>
  ^write_step last (^abi_pre kept) action (\v. ^abi_pre kept)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN ASSUME_TAC)) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  map_every qx_gen_tac [`roots`,`st`,`v`,`next`] >>
  disch_then (CONJUNCTS_THEN2 (CONJUNCTS_THEN ASSUME_TAC) (CONJUNCTS_THEN ASSUME_TAC)) >>
  qpat_assum `!roots st v next. _ /\ action st = _ /\ _ ==> _`
    (qspecl_then [`roots`,`st`,`v`,`next`] mp_tac) >>
  impl_tac
  >- (conj_tac >| [ALL_TAC, conj_tac >> first_assum ACCEPT_TAC] >>
      conj_tac >- first_assum ACCEPT_TAC >>
      PURE_REWRITE_TAC [EVERY_DEF, AND_CLAUSES] >> BETA_TAC >>
      qpat_assum `EVERY _ kept`
        (mp_tac o full_beta o Q.SPEC `dst` o REWRITE_RULE [EVERY_MEM]) >>
      asm_rewrite_tac[]) >>
  disch_then (Q.X_CHOOSE_THEN `out`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC kall_tac))) >>
  qexists_tac `out` >>
  ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
  match_mp_tac (full_beta (Q.INST [`a` |-> `roots`, `b` |-> `out`, `ops` |-> `kept`,
    `ce` |-> `ce`, `st` |-> `st`, `first` |-> `first`, `last` |-> `last`,
    `reserved` |-> `reserved`] abi_frame_mono)) >>
  conj_tac >- qpat_assum `_ /\ SND roots SUBSET FST roots /\ _` (ACCEPT_TAC o CONJUNCT1) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum (ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) >>
  first_assum ACCEPT_TAC
QED

Triviality write_step_init_kwargs:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\ fn_ptr_ok P func /\
  ^writer_guards E R ret_buf_label /\
  E ce ==>
  !vars offset supplied.
    EVERY (\dst. MEM dst kept) (^kwarg_addresses vars) /\
    EVERY (\(name,dst,ty,e). ~supported_expr_exists R e) vars ==>
    ^abi_decode_step last (^abi_pre kept)
      (compile_init_kwargs ce vars offset supplied hi) (\u. ^abi_pre kept)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 4 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  Induct >- (PURE_REWRITE_TAC [MAP, EVERY_DEF, IMP_CLAUSES, AND_CLAUSES,
    moduleLoweringTheory.compile_init_kwargs_def] >> rpt gen_tac >>
    abi_return_tac ``kept:operand list``) >>
  qx_gen_tac `arg` >> PairCases_on `arg` >> rpt gen_tac >>
  rpt (CHANGED_TAC (PURE_REWRITE_TAC [MAP, pairTheory.UNCURRY, pairTheory.FST,
    pairTheory.SND, EVERY_DEF] >> BETA_TAC)) >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  PURE_ONCE_REWRITE_TAC [moduleLoweringTheory.compile_init_kwargs_def] >>
  PURE_REWRITE_TAC [LET_THM, comp_ignore_bind_def] >> BETA_TAC >>
  IF_CASES_TAC
  >- (no_write_abi_decode_tac [] >>
      no_write_abi_decode_tac [no_write_abi_arg_guard] >>
      abi_bind_tac ``:unit`` ``kept:operand list`` >> conj_tac
      >- (match_mp_tac (full_beta (Q.INST [`dst` |-> `arg1:operand`] write_step_keep_address)) >>
          conj_tac >- first_assum ACCEPT_TAC >>
          mp_tac (full_beta write_step_abi_decode) >>
          impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
          disch_then (CONJUNCTS_THEN2 match_mp_tac kall_tac) >> simp[]) >>
      gen_tac >> first_assum (fn th => match_mp_tac (SPEC_ALL th) >> conj_tac >> first_assum ACCEPT_TAC)) >>
  abi_bind_tac ``:operand`` ``kept:operand list`` >>
  conj_tac
  >- (abi_base_step_tac ``:operand`` ``kept:operand list`` >>
      match_mp_tac (full_beta write_step_lower_value) >>
      ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
      mp_tac (full_beta write_step_expressions) >>
      impl_tac >- (ntac 3 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
      disch_then (qspecl_then [`ce`,`arg3`,`arg2`] match_mp_tac) >>
      conj_tac >> first_assum ACCEPT_TAC) >>
  gen_tac >> abi_bind_tac ``:unit`` ``kept:operand list`` >> conj_tac
  >- (IF_CASES_TAC >- (abi_emit_tac ``kept:operand list`` >> rpt strip_tac >> gvs[]) >>
      IF_CASES_TAC
      >- (match_mp_tac (full_beta (Q.INST [`dst` |-> `arg1:operand`] write_step_keep_address)) >>
          conj_tac >- first_assum ACCEPT_TAC >>
          PURE_REWRITE_TAC [EVERY_DEF, AND_CLAUSES] >> BETA_TAC >>
          MATCH_ACCEPT_TAC (full_beta write_step_store_bytestring)) >>
      IF_CASES_TAC >- (abi_emit_tac ``kept:operand list`` >> rpt strip_tac >> gvs[]) >>
      match_mp_tac (full_beta (Q.INST [`dst` |-> `arg1:operand`] write_step_keep_address)) >>
      conj_tac >- first_assum ACCEPT_TAC >>
      PURE_REWRITE_TAC [EVERY_DEF, AND_CLAUSES] >> BETA_TAC >>
      mp_tac (full_beta write_step_typed_memory) >>
      impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then (CONJUNCTS_THEN2 (MATCH_ACCEPT_TAC o SPEC_ALL) kall_tac)) >>
  gen_tac >> first_assum (fn th => match_mp_tac (SPEC_ALL th) >> conj_tac >> first_assum ACCEPT_TAC)
QED



val kwarg_vars_ty = ``:(string # operand # type # expr) list``;

Triviality write_step_create_kwarg_allocas:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  !specs kept. ^(inst [alpha |-> kwarg_vars_ty] write_step) last (^abi_pre kept)
    (compile_create_kwarg_allocas cenv specs)
    (\vars. ^abi_pre (^kwarg_addresses vars ++ kept))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  Induct
  >- (PURE_REWRITE_TAC [moduleLoweringTheory.compile_create_kwarg_allocas_def, MAP, APPEND] >>
      gen_tac >> ho_match_mp_tac (full_beta write_step_return_with_post) >>
      PURE_REWRITE_TAC [MAP, APPEND] >> rpt gen_tac >> disch_then ACCEPT_TAC) >>
  qx_gen_tac `arg` >> PairCases_on `arg` >> gen_tac >>
  PURE_ONCE_REWRITE_TAC [moduleLoweringTheory.compile_create_kwarg_allocas_def] >>
  abi_allocate_tac ``kept:operand list`` `allocated` >>
  write_bind_tac kwarg_vars_ty `\vars. ^abi_pre (^kwarg_addresses vars ++ (allocated.buf_operand::kept))` >>
  conj_tac >- first_assum (MATCH_ACCEPT_TAC o SPEC_ALL) >>
  gen_tac >> ho_match_mp_tac (full_beta write_step_return_with_post) >>
  simp[MAP, EVERY_APPEND] >> metis_tac[]
QED

Triviality write_root_invariant_register_kwarg_vars:
  !vars ce. ^write_base_invariant P first last func ce reserved roots st /\
    ^abi_frame P func (^kwarg_addresses vars) roots ==>
    ^write_base_invariant P first last func (compile_register_kwarg_vars ce vars) reserved roots st
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> Induct
  >- (PURE_REWRITE_TAC [moduleLoweringTheory.compile_register_kwarg_vars_def, MAP, EVERY_DEF, AND_CLAUSES] >>
      gen_tac >> disch_then ACCEPT_TAC) >>
  qx_gen_tac `entry` >> PairCases_on `entry` >> gen_tac >>
  PURE_ONCE_REWRITE_TAC [moduleLoweringTheory.compile_register_kwarg_vars_def] >>
  rpt (CHANGED_TAC (PURE_REWRITE_TAC [MAP, pairTheory.UNCURRY, pairTheory.FST,
    pairTheory.SND, EVERY_DEF] >> BETA_TAC)) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN ASSUME_TAC)) >>
  first_assum (fn ih => match_mp_tac (SPEC_ALL ih)) >>
  conj_tac
  >- (match_mp_tac (full_beta write_base_invariant_rebind) >>
      conj_tac >> first_assum ACCEPT_TAC) >>
  first_assum ACCEPT_TAC
QED


val empty_write_env = ``\ce.
  (!name opnd sz. FLOOKUP ce.ce_vars name <> SOME (PtrVar opnd sz)) /\
  ce.ce_return_buf = NONE /\ ce.ce_imm_alloca = NONE``;

Triviality write_root_invariant_empty_env:
  ^write_root_invariant P first last func ce issued reserved st /\ ^empty_write_env next_ce ==>
  ^write_root_invariant P first last func next_ce issued reserved st
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (CONJUNCTS_THEN2 STRIP_ASSUME_TAC STRIP_ASSUME_TAC) >>
  ntac 3 (conj_tac >- first_assum ACCEPT_TAC) >>
  qexists_tac `fixed` >>
  rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[])
QED

Triviality write_base_invariant_empty_env:
  ^write_base_invariant P first last func ce reserved roots st /\ ^empty_write_env next_ce ==>
  ^write_base_invariant P first last func next_ce reserved roots st
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (CONJUNCTS_THEN2 (CONJUNCTS_THEN ASSUME_TAC)
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) >>
  conj_tac
  >- (match_mp_tac (full_beta (Q.INST [`ce` |-> `ce`] write_root_invariant_empty_env)) >>
      ntac 3 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
  ASM_REWRITE_TAC [TypeBase.distinct_of ``:var_location option``, IMP_CLAUSES, FORALL_SIMP]
QED

Triviality write_step_in_empty_env:
  ^empty_write_env cenv /\
  ^write_step last (^write_base_invariant P first last func cenv reserved) act
    (\v. ^write_base_invariant P first last func cenv reserved) ==>
  ^write_step last (^write_base_invariant P first last func ce reserved) act
    (\v. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  match_mp_tac (full_beta (Q.INST [`inner` |-> `cenv:compile_env`] write_step_restore_env)) >>
  ho_match_mp_tac (full_beta (Q.INST [
    `pre'` |-> `^write_base_invariant P first last func cenv reserved`,
    `post'` |-> `\v. ^write_base_invariant P first last func cenv reserved`]
    write_step_consequence)) >>
  conj_tac
  >- (rpt gen_tac >> disch_tac >>
      match_mp_tac (full_beta (Q.INST [`ce` |-> `ce:compile_env`] write_base_invariant_empty_env)) >>
      conj_tac >> first_assum ACCEPT_TAC) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  SIMP_TAC bool_ss []
QED

Triviality write_step_bind_when:
  ^write_step last pre m post /\ (!st. fact (FST (m st))) /\
  (!v. fact v ==> ^(inst [alpha |-> beta] write_step) last (post v) (k v) final) ==>
  ^(inst [alpha |-> beta] write_step) last pre (comp_bind m k) final
Proof
  BETA_TAC >> strip_tac >>
  conj_tac
  >- (gen_tac >> Cases_on `m st` >> rename1 `m st = (u,mid)` >>
      `fact u` by metis_tac[pairTheory.FST] >>
      qpat_assum `fact u` (fn th =>
        qpat_assum `!v. fact v ==> _` (qspec_then `u` (strip_assume_tac o C MP th))) >>
      simp[comp_bind_def] >> metis_tac[ci_mono_trans, pairTheory.SND]) >>
  rpt gen_tac >> Cases_on `m st` >> rename1 `m st = (u,mid)` >>
  qpat_assum `m st = (u,mid)` (fn th =>
    simp_tac (srw_ss()) [NoAsms, comp_bind_def, pairTheory.UNCURRY, LET_THM, th]) >>
  strip_tac >>
  `fact u` by metis_tac[pairTheory.FST] >>
  qpat_assum `fact u` (fn th =>
    qpat_assum `!v. fact v ==> _` (qspec_then `u` (strip_assume_tac o C MP th))) >>
  `ci_mono mid next` by metis_tac[pairTheory.SND] >>
  qpat_x_assum `!xs st v next. pre xs st /\ _ ==> _`
    (qspecl_then [`issued`, `st`, `u`, `mid`] mp_tac) >>
  impl_tac >- (ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >> metis_tac[ci_mono_trans]) >>
  disch_then (Q.X_CHOOSE_THEN `seen` (CONJUNCTS_THEN ASSUME_TAC)) >>
  qpat_x_assum `!xs st v next. post u xs st /\ _ ==> _`
    (qspecl_then [`seen`, `mid`, `v`, `next`] mp_tac) >>
  impl_tac >- (ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
  disch_then (Q.X_CHOOSE_THEN `out` (CONJUNCTS_THEN ASSUME_TAC)) >>
  qexists_tac `out` >> conj_tac >| [ALL_TAC, first_assum ACCEPT_TAC] >>
  mp_tac (full_beta (PURE_REWRITE_RULE [relationTheory.transitive_def] write_root_transition_transitive)) >>
  disch_then (qspecl_then [`issued`, `seen`, `out`] match_mp_tac) >>
  conj_tac >> first_assum ACCEPT_TAC
QED

Triviality write_step_restore_some_env:
  ^write_step last (^write_base_invariant P first last func ce reserved) m
    (\v issued st. ?inner. ^write_base_invariant P first last func inner reserved issued st) ==>
  ^write_step last (^write_base_invariant P first last func ce reserved) m
    (\v. ^write_base_invariant P first last func ce reserved)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> disch_then (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) >>
  qpat_assum `!xs st v next. _ ==> ?ys. (FST xs SUBSET FST ys /\ _) /\ _`
    (qspecl_then [`issued`,`st`,`v`,`next`] mp_tac) >>
  impl_tac >- (ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `seen`
    (CONJUNCTS_THEN2 ASSUME_TAC (qx_choose_then `inner` ASSUME_TAC))) >>
  qexists_tac `seen` >> conj_tac >- first_assum ACCEPT_TAC >>
  match_mp_tac (full_beta (Q.INST [`ce` |-> `ce`, `inner` |-> `inner`,
    `roots` |-> `issued`, `seen` |-> `seen`, `st` |-> `st`]
    value_only_write_restore_env)) >>
  ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC
QED

Triviality write_step_external_function_body:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\ fn_ptr_ok P func /\
  ce.ce_alloca_locals /\
  ^writer_guards E R ret_buf_label /\
  (!vars. E (ce with ce_vars := vars)) /\
  ~supported_stmts_expr_exists R stmts ==>
  ^(inst [alpha |-> ``:unit``] write_base_step) P first last func ce reserved
    (compile_external_function_body ce args nr key trans view stmts ret)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 6 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  match_mp_tac (full_beta (INST_TYPE [alpha |-> ``:unit``] write_step_restore_some_env)) >>
  PURE_REWRITE_TAC [moduleLoweringTheory.compile_external_function_body_def] >>
  ho_match_mp_tac (full_beta (Q.INST [
    `fact` |-> `\out:compile_env. out.ce_alloca_locals /\ E out`,
    `post` |-> `\out. ^write_base_invariant P first last func out reserved`]
    (INST_TYPE [alpha |-> ``:compile_env``, beta |-> ``:unit``] write_step_bind_when))) >>
  conj_tac
  >- (match_mp_tac (full_beta write_step_register_positional_args) >>
      conj_tac >> first_assum ACCEPT_TAC) >>
  conj_tac
  >- (gen_tac >> BETA_TAC >> conj_tac
      >- simp[register_args_keep_alloca_locals] >>
      Cases_on `compile_register_positional_args ce args 4 st` >>
      PURE_REWRITE_TAC [pairTheory.FST] >>
      drule entryStateRelTheory.compile_register_positional_args_cenv >>
      disch_then (fn th => once_rewrite_tac[CONJUNCT1 th]) >>
      first_assum MATCH_ACCEPT_TAC) >>
  qx_gen_tac `registered` >> BETA_TAC >>
  disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  ho_match_mp_tac (full_beta (Q.INST [
    `pre'` |-> `^write_base_invariant P first last func registered reserved`,
    `post'` |-> `\v. ^write_base_invariant P first last func registered reserved`]
    (INST_TYPE [alpha |-> ``:unit``] write_step_consequence))) >>
  conj_tac >- SIMP_TAC bool_ss [] >> conj_tac
  >- (match_mp_tac (full_beta write_step_guarded_body) >>
      ntac 6 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
  rpt gen_tac >> disch_tac >> qexists_tac `registered` >> first_assum ACCEPT_TAC
QED

val runtime_write_env = ``\ce. ^empty_write_env ce /\ ce.ce_alloca_locals``;

Triviality no_write_entry_checks:
  ^(inst [alpha |-> ``:unit``] instruction_suffix_step) (^no_write_or_invoke) (compile_entry_checks min_cds payable)
Proof
  BETA_TAC >>
  PURE_REWRITE_TAC [moduleLoweringTheory.compile_entry_checks_def, comp_ignore_bind_def] >>
  rpt (FIRST [
    MATCH_ACCEPT_TAC (no_write_or_invoke_emit_rule `CALLVALUE`),
    MATCH_ACCEPT_TAC (no_write_or_invoke_emit_rule `CALLDATASIZE`),
    no_write_abi_read_tac])
QED

Triviality no_write_linear_dispatch_prefix:
  ^(inst [alpha |-> ``:operand``] instruction_suffix_step) (^no_write_or_invoke)
    (compile_linear_dispatch_prefix fallback_lbl)
Proof
  BETA_TAC >>
  PURE_REWRITE_TAC [moduleLoweringTheory.compile_linear_dispatch_prefix_def, comp_ignore_bind_def] >>
  rpt (FIRST [
    MATCH_ACCEPT_TAC (no_write_or_invoke_emit_rule `CALLDATASIZE`),
    no_write_abi_read_tac])
QED

Triviality write_step_selector_case:
  ^abi_decode_step last (^abi_pre kept) match_body (\u. ^abi_pre kept) ==>
  ^abi_decode_step last (^abi_pre kept)
    (compile_selector_case method_id sel lbl match_body) (\u. ^abi_pre kept)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> disch_tac >>
  PURE_REWRITE_TAC [moduleLoweringTheory.compile_selector_case_def, comp_ignore_bind_def] >>
  ntac 4 (no_write_abi_decode_tac []) >>
  abi_bind_tac ``:unit`` ``kept:operand list`` >> conj_tac >- first_assum ACCEPT_TAC >>
  gen_tac >> BETA_TAC >> no_write_abi_decode_tac [] >> abi_return_tac ``kept:operand list``
QED

val external_package_guard = ``\(pack:
    string # compile_env # (string # bool # bool # num # abi_dec_info) list #
    num # bool # bool # num # bool # bool # stmt list # type option).
  case pack of (lbl,ce,args,mincd,pay,nr,key,tr,view,ss,rt) =>
    (!vars. E (ce with ce_vars := vars)) /\ ~supported_stmts_expr_exists R ss``;

Triviality write_step_external_fn_body:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\ fn_ptr_ok P func /\
  ^runtime_write_env (FST package) /\
  ^writer_guards E R ret_buf_label /\
  ^external_package_guard (lbl,package) ==>
  ^abi_decode_step last (^abi_pre kept) (compile_external_fn_body package) (\u. ^abi_pre kept)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> PairCases_on `package` >>
  PURE_REWRITE_TAC [moduleLoweringTheory.compile_external_fn_body_def,
    comp_ignore_bind_def, pairTheory.FST] >>
  rpt (CHANGED_TAC (PURE_REWRITE_TAC [pairTheory.pair_case_thm, pairTheory.UNCURRY] >> BETA_TAC)) >>
  disch_then (funpow 3 (CONJUNCTS_THEN2 ASSUME_TAC)
    (CONJUNCTS_THEN2 (CONJUNCTS_THEN ASSUME_TAC)
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN ASSUME_TAC)))) >>
  no_write_abi_decode_tac [no_write_entry_checks] >>
  abi_base_step_tac ``:unit`` ``kept:operand list`` >>
  match_mp_tac (full_beta (Q.INST [`cenv` |-> `package0:compile_env`]
    (INST_TYPE [alpha |-> ``:unit``] write_step_in_empty_env))) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  match_mp_tac (full_beta write_step_external_function_body) >>
  ntac 6 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC
QED

Triviality write_step_linear_fn_checks:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\ fn_ptr_ok P func /\
  EVERY (\package. ^runtime_write_env (FST (SND package))) external_fns /\
  ^writer_guards E R ret_buf_label /\
  EVERY ^external_package_guard external_fns ==>
  !selectors. ^abi_decode_step last (^abi_pre kept)
    (compile_linear_fn_checks method_id selectors external_fns) (\u. ^abi_pre kept)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 5 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  Induct >- (PURE_REWRITE_TAC [moduleLoweringTheory.compile_linear_fn_checks_def] >>
    abi_return_tac ``kept:operand list``) >>
  qx_gen_tac `entry` >> PairCases_on `entry` >>
  PURE_ONCE_REWRITE_TAC [moduleLoweringTheory.compile_linear_fn_checks_def] >>
  PURE_REWRITE_TAC [comp_ignore_bind_def] >>
  abi_bind_tac ``:unit`` ``kept:operand list`` >>
  conj_tac
  >- (Cases_on `ALOOKUP external_fns entry1`
      >- (PURE_REWRITE_TAC [optionTheory.option_case_def] >> abi_return_tac ``kept:operand list``) >>
      PURE_REWRITE_TAC [optionTheory.option_case_def] >> BETA_TAC >>
      match_mp_tac (full_beta write_step_selector_case) >>
      match_mp_tac (full_beta (Q.INST [`lbl` |-> `entry1`] write_step_external_fn_body)) >>
      ntac 3 (conj_tac >- first_assum ACCEPT_TAC) >>
      qpat_assum `ALOOKUP external_fns entry1 = SOME _` (assume_tac o MATCH_MP alistTheory.ALOOKUP_MEM) >>
      qpat_assum `MEM (entry1,x) external_fns` (fn member =>
        let fun at_member every =
          ACCEPT_TAC (PURE_REWRITE_RULE [pairTheory.SND] (full_beta (MATCH_MP
            (Q.SPEC `(entry1,x)` (REWRITE_RULE [EVERY_MEM] every)) member)))
        in conj_tac >- first_assum at_member >>
           conj_tac >- first_assum ACCEPT_TAC >>
           first_assum at_member
        end)) >>
  gen_tac >> BETA_TAC >> first_assum ACCEPT_TAC
QED

val fallback_write_env = ``\(fb:(compile_env # bool # bool # num # bool # bool # stmt list # type option) option).
  OPTION_ALL (\package. ^runtime_write_env (FST package)) fb``;

val writer_fallback_guard = ``\E R (fb:
    (compile_env # bool # bool # num # bool # bool # stmt list # type option) option).
  OPTION_ALL (\(ce,pay,nr,key,tr,view,ss,rt). ^writer_body_guard E R ce ss) fb``;

Triviality write_step_runtime_fallback:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\ fn_ptr_ok P func /\
  ^fallback_write_env fb /\
  ^writer_guards E R ret_buf_label /\
  ^writer_fallback_guard E R fb ==>
  ^abi_decode_step last (^abi_pre kept)
    (case fb of NONE => compile_empty_revert
      | SOME (env,pay,nr,key,tr,view,stmts,ret) =>
          compile_fallback_body env pay nr key tr view stmts ret)
    (\u. ^abi_pre kept)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  Cases_on `fb`
  >- (PURE_REWRITE_TAC [optionTheory.OPTION_ALL_def, optionTheory.option_case_def, IMP_CLAUSES] >>
      disch_then (funpow 3 (CONJUNCTS_THEN2 ASSUME_TAC) kall_tac) >>
      abi_base_step_tac ``:unit`` ``kept:operand list`` >>
      match_mp_tac (full_beta write_step_empty_revert) >> conj_tac >> first_assum ACCEPT_TAC) >>
  PairCases_on `x` >>
  PURE_REWRITE_TAC [optionTheory.OPTION_ALL_def, optionTheory.option_case_def, pairTheory.FST,
    pairTheory.UNCURRY] >> CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  rpt (CHANGED_TAC (PURE_REWRITE_TAC [pairTheory.FST, pairTheory.SND,
    pairTheory.pair_case_thm, pairTheory.UNCURRY] >> BETA_TAC)) >>
  disch_then (funpow 3 (CONJUNCTS_THEN2 ASSUME_TAC)
    (CONJUNCTS_THEN2 (CONJUNCTS_THEN ASSUME_TAC)
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN ASSUME_TAC)))) >>
  abi_base_step_tac ``:unit`` ``kept:operand list`` >>
  match_mp_tac (full_beta (Q.INST [`cenv` |-> `x0:compile_env`]
    (INST_TYPE [alpha |-> ``:unit``] write_step_in_empty_env))) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  match_mp_tac (full_beta write_step_fallback_body) >>
  ntac 6 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC
QED

Triviality write_step_linear_runtime_entry:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\ fn_ptr_ok P func /\
  EVERY (\package. ^runtime_write_env (FST (SND package))) external_fns /\
  ^fallback_write_env fb /\
  ^writer_guards E R ret_buf_label /\
  EVERY ^external_package_guard external_fns /\
  ^writer_fallback_guard E R fb ==>
  ^abi_decode_step last (^abi_pre kept)
    (compile_generate_runtime sels external_fns [] fb Linear buckets bytes dense entry)
    (\u. ^abi_pre kept)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 7 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  PURE_REWRITE_TAC [moduleLoweringTheory.compile_generate_runtime_def, venomPolicyTypesTheory.dispatch_strategy_case_def,
    moduleLoweringTheory.compile_internal_fn_bodies_def, LET_THM, comp_ignore_bind_def] >> BETA_TAC >>
  no_write_abi_decode_tac [] >>
  rpt (CHANGED_TAC (PURE_REWRITE_TAC [comp_ignore_bind_def, comp_bind_assoc] >>
    CONV_TAC (TOP_DEPTH_CONV BETA_CONV))) >>
  ho_match_mp_tac (full_beta write_step_nonwriting_bind) >>
  conj_tac >- MATCH_ACCEPT_TAC (full_beta no_write_linear_dispatch_prefix) >>
  qx_gen_tac `method_id` >> BETA_TAC >>
  abi_bind_tac ``:unit`` ``kept:operand list`` >> conj_tac
  >- (mp_tac (full_beta write_step_linear_fn_checks) >>
      impl_tac >- (ntac 5 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
      disch_then (MATCH_ACCEPT_TAC o SPEC_ALL)) >>
  gen_tac >> ntac 2 (no_write_abi_decode_tac []) >>
  abi_bind_tac ``:unit`` ``kept:operand list`` >> conj_tac
  >- (match_mp_tac (full_beta write_step_runtime_fallback) >>
      ntac 5 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
  gen_tac >> BETA_TAC >> PURE_REWRITE_TAC [fragFuelTheory.comp_bind_return] >> BETA_TAC >>
  abi_return_tac ``kept:operand list``
QED

Triviality built_unit_runtime_write_env:
  vis <> Internal ==>
  ^runtime_write_env (build_compile_env_unit mods src vis mut nm args ret stmts tr)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> disch_tac >> conj_tac
  >- (conj_tac
      >- (rpt gen_tac >> disch_tac >>
          qpat_assum `FLOOKUP _ name = SOME (PtrVar opnd sz)`
            (mp_tac o MATCH_MP (SPEC_ALL
              (CONJUNCT1 compileUnitPackageShapeTheory.build_compile_env_unit_static_locations))) >>
          simp[loweringShapePropsTheory.static_loc_def]) >>
      simp[build_compile_env_unit_def, pairTheory.UNCURRY]) >>
  simp[build_compile_env_unit_def, pairTheory.UNCURRY]
QED

Triviality unit_external_package_write_env:
  ^runtime_write_env (FST (SND
    (set_external_package_target target (package_external_fn_unit mods tr nkeys sf))))
Proof
  PairCases_on `sf` >>
  simp[package_external_fn_unit_def, set_external_package_target_def] >>
  IF_CASES_TAC >>
  simp[update_cenv_ret_abi_def, update_cenv_nonreentrant_def,
       full_beta built_unit_runtime_write_env]
QED

Triviality unit_fallback_package_write_env:
  ^fallback_write_env
    (set_fallback_package_target target (package_fallback_fn_unit mods tr nkeys sf))
Proof
  Cases_on `sf` >- simp[package_fallback_fn_unit_def, set_fallback_package_target_def] >>
  PairCases_on `x` >>
  simp[package_fallback_fn_unit_def, set_fallback_package_target_def] >>
  IF_CASES_TAC >>
  simp[update_cenv_ret_abi_def, update_cenv_nonreentrant_def,
       full_beta built_unit_runtime_write_env]
QED

Triviality write_step_group_entries:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\ fn_ptr_ok P func /\
  ^empty_write_env ce /\ ^empty_write_env common.ec_env /\
  EVERY (\dst. MEM dst kept) (^kwarg_addresses vars) /\
  ^writer_guards E R ret_buf_label /\
  E common.ec_env /\
  EVERY (\(name,dst,ty,e). ~supported_expr_exists R e) vars ==>
  !entries. ^abi_decode_step last (^abi_pre kept)
    (compile_group_entries method_id entries common vars off) (\u. ^abi_pre kept)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 8 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  Induct >- (PURE_REWRITE_TAC [moduleLoweringTheory.compile_group_entries_def] >>
    abi_return_tac ``kept:operand list``) >>
  qx_gen_tac `entry` >> PairCases_on `entry` >>
  PURE_ONCE_REWRITE_TAC [moduleLoweringTheory.compile_group_entries_def] >>
  PURE_REWRITE_TAC [moduleLoweringTheory.compile_entry_point_kwargs_def, comp_ignore_bind_def] >>
  abi_bind_tac ``:unit`` ``kept:operand list`` >> conj_tac
  >- (match_mp_tac (full_beta write_step_selector_case) >>
      no_write_abi_decode_tac [no_write_entry_checks] >>
      abi_bind_tac ``:unit`` ``kept:operand list`` >> conj_tac
      >- (ho_match_mp_tac (full_beta (Q.INST [
            `pre'` |-> `\issued st.
              ^write_base_invariant P first last func common.ec_env reserved issued st /\
              ^abi_frame P func kept issued`,
            `post'` |-> `\u issued st.
              ^write_base_invariant P first last func common.ec_env reserved issued st /\
              ^abi_frame P func kept issued`]
            (INST_TYPE [alpha |-> ``:unit``] write_step_consequence))) >>
          conj_tac
          >- (rpt gen_tac >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
              conj_tac
              >- (match_mp_tac (full_beta (Q.INST [`ce` |-> `ce:compile_env`]
                    write_base_invariant_empty_env)) >> conj_tac >> first_assum ACCEPT_TAC) >>
              first_assum ACCEPT_TAC) >>
          conj_tac
          >- (mp_tac (full_beta (Q.INST [`ce` |-> `common.ec_env`, `hi` |-> `Lit 0w`]
                (INST_TYPE [alpha |-> ``:operand``] write_step_init_kwargs))) >>
              impl_tac >- (ntac 4 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
              disch_then (qspecl_then [`vars`,`off`,`entry3`] match_mp_tac) >>
              conj_tac >> first_assum ACCEPT_TAC) >>
          rpt gen_tac >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
          conj_tac >- (match_mp_tac (full_beta (Q.INST [`ce` |-> `common.ec_env`]
                write_base_invariant_empty_env)) >> conj_tac >> first_assum ACCEPT_TAC) >>
          first_assum ACCEPT_TAC) >>
      gen_tac >> BETA_TAC >>
      ho_match_mp_tac (full_beta write_step_nonwriting) >> prove_nonwrite_tac) >>
  gen_tac >> BETA_TAC >> first_assum ACCEPT_TAC
QED

Triviality abi_frame_from_kept:
  EVERY (\dst. MEM dst kept) ops /\ ^abi_frame P func kept issued ==>
  ^abi_frame P func ops issued
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> simp[EVERY_MEM] >> metis_tac[]
QED

Triviality write_step_common_function_body:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\ fn_ptr_ok P func /\
  ^empty_write_env ce /\ ^runtime_write_env env /\ EVERY (\dst. MEM dst kept) (^kwarg_addresses vars) /\
  ^writer_guards E R ret_buf_label /\
  (!vars. E (env with ce_vars := vars)) /\
  ~supported_stmts_expr_exists R stmts ==>
  ^abi_decode_step last (^abi_pre kept)
    (compile_common_function_body env args vars nr key tr view stmts ret) (\u. ^abi_pre kept)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 4 (CONJUNCTS_THEN2 ASSUME_TAC)
    (CONJUNCTS_THEN2 (CONJUNCTS_THEN ASSUME_TAC)
      (funpow 3 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC))) >>
  PURE_REWRITE_TAC [moduleLoweringTheory.compile_common_function_body_def, LET_THM] >>
  BETA_TAC >> PURE_REWRITE_TAC [GSYM moduleLoweringTheory.compile_external_function_body_def] >>
  qabbrev_tac `inner = compile_register_kwarg_vars env vars` >>
  ho_match_mp_tac (full_beta (Q.INST [
    `pre'` |-> `\issued st. ^write_base_invariant P first last func inner reserved issued st /\
       ^abi_frame P func kept issued`,
    `post'` |-> `\u issued st. ^write_base_invariant P first last func inner reserved issued st /\
       ^abi_frame P func kept issued`]
    (INST_TYPE [alpha |-> ``:unit``] write_step_consequence))) >>
  conj_tac
  >- (rpt gen_tac >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
      conj_tac
      >- (qpat_assum `Abbrev _` (SUBST1_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
          match_mp_tac (full_beta (Q.SPECL [`vars`,`env`] write_root_invariant_register_kwarg_vars)) >>
          conj_tac
          >- (match_mp_tac (full_beta (Q.INST [`ce` |-> `ce:compile_env`] write_base_invariant_empty_env)) >>
              conj_tac >> first_assum ACCEPT_TAC) >>
          match_mp_tac (full_beta (Q.INST [`kept` |-> `kept:operand list`] abi_frame_from_kept)) >>
          conj_tac >> first_assum ACCEPT_TAC) >>
      first_assum ACCEPT_TAC) >>
  conj_tac
  >- (match_mp_tac (PURE_REWRITE_RULE [combinTheory.K_THM, AND_CLAUSES]
        (full_beta (Q.INST [
          `pre` |-> `\issued st. ^write_base_invariant P first last func inner reserved issued st /\
            ^abi_frame P func kept issued`,
          `invariant` |-> `^write_base_invariant P first last func inner reserved`,
          `provides` |-> `K (K T)`,
          `frame` |-> `\issued. ^abi_frame P func kept issued`]
          (INST_TYPE [alpha |-> ``:unit``] write_step_keep_precondition)))) >>
      conj_tac >| [ALL_TAC,
        conj_tac >- (rpt gen_tac >> disch_then (ACCEPT_TAC o CONJUNCT2)) >>
        paired_frame_mono_tac abi_frame_mono `inner` CONJUNCT1 I] >>
      ho_match_mp_tac (full_beta (Q.INST [
        `pre'` |-> `^write_base_invariant P first last func inner reserved`,
        `post'` |-> `\v. ^write_base_invariant P first last func inner reserved`]
        (INST_TYPE [alpha |-> ``:unit``] write_step_consequence))) >>
      conj_tac >- (rpt gen_tac >> disch_then (ACCEPT_TAC o CONJUNCT1)) >>
      conj_tac >| [ALL_TAC, rpt gen_tac >> disch_then ACCEPT_TAC] >>
      match_mp_tac (full_beta write_step_external_function_body) >>
      ntac 3 (conj_tac >- first_assum ACCEPT_TAC) >>
      conj_tac >- (qunabbrev_tac `inner` >> simp[kwarg_vars_keep_alloca_locals]) >>
      conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >| [ALL_TAC, first_assum ACCEPT_TAC] >>
      qx_gen_tac `locs` >> qunabbrev_tac `inner` >>
      `((compile_register_kwarg_vars env vars) with ce_vars := locs) =
        (env with ce_vars := locs)` by
        (map_every qid_spec_tac [`env`, `vars`] >>
         Induct >- simp[moduleLoweringTheory.compile_register_kwarg_vars_def] >>
         gen_tac >> PairCases_on `h` >>
         simp[moduleLoweringTheory.compile_register_kwarg_vars_def]) >>
      pop_assum SUBST1_TAC >> first_assum MATCH_ACCEPT_TAC) >>
  rpt gen_tac >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  conj_tac >- (match_mp_tac (full_beta (Q.INST [`ce` |-> `inner:compile_env`]
        write_base_invariant_empty_env)) >> conj_tac >> first_assum ACCEPT_TAC) >>
  first_assum ACCEPT_TAC
QED

val external_group_write_env = ``\grp. case grp of
  ExternalSingle sel package => ^runtime_write_env (FST (SND package))
| ExternalDefaults common entries specs off => ^runtime_write_env common.ec_env``;

val external_job_write_env = ``\job. case job of
  ExternalLegacyJob package => ^runtime_write_env (FST (SND package))
| ExternalCommonJob common vars => ^runtime_write_env common.ec_env``;

val external_job_addresses = ``FLAT o MAP (\job. case job of
  ExternalLegacyJob package => []
| ExternalCommonJob common vars => ^kwarg_addresses vars)``;

val common_body_guard = ``\common.
  (!vars. E (common.ec_env with ce_vars := vars)) /\
  ~supported_stmts_expr_exists R common.ec_body``;

val group_guard = ``\group.
  case group of
    ExternalSingle sel pack => ^external_package_guard pack
  | ExternalDefaults common entries specs off =>
      ^common_body_guard common /\ E common.ec_env /\
      EVERY (\(name,ty,e). ~supported_expr_exists R e) specs``;

val job_guard = ``\job.
  case job of
    ExternalLegacyJob pack => ^external_package_guard pack
  | ExternalCommonJob common vars => ^common_body_guard common``;

Triviality write_step_external_groups:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  fn_ptr_ok P func /\ ^empty_write_env ce /\
  ^writer_guards E R ret_buf_label ==>
  !groups kept. EVERY ^external_group_write_env groups /\ EVERY ^group_guard groups ==>
    ^(inst [alpha |-> ``:external_job list``] write_step) last (^abi_pre kept)
      (compile_external_groups method_id groups)
      (\jobs. ^abi_pre (^external_job_addresses jobs ++ kept))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 4 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  Induct
  >- (gen_tac >>
      PURE_REWRITE_TAC [EVERY_DEF, AND_CLAUSES, IMP_CLAUSES, moduleLoweringTheory.compile_external_groups_def,
        combinTheory.o_THM, MAP, FLAT, APPEND] >>
      ho_match_mp_tac (full_beta write_step_return_with_post) >>
      PURE_REWRITE_TAC [MAP, FLAT, APPEND] >> BETA_TAC >> SIMP_TAC bool_ss []) >>
  gen_tac >> namedCases_on `h` ["selector package", "common entries specs off"]
  >- (PairCases_on `selector` >> Cases_on `package` >>
      rename1 `compile_external_groups _ (ExternalSingle _ (entry_lbl,pack)::_)` >>
      qx_gen_tac `kept` >>
      PURE_REWRITE_TAC [EVERY_DEF, moduleLoweringTheory.external_group_case_def,
        pairTheory.SND, moduleLoweringTheory.compile_external_groups_def, comp_ignore_bind_def] >>
      BETA_TAC >> PURE_REWRITE_TAC [moduleLoweringTheory.external_group_case_def] >>
      BETA_TAC >> PURE_REWRITE_TAC [pairTheory.SND] >>
      disch_then (CONJUNCTS_THEN (CONJUNCTS_THEN ASSUME_TAC)) >>
      abi_bind_tac ``:unit`` ``kept:operand list`` >> conj_tac
      >- (match_mp_tac (full_beta write_step_selector_case) >>
          match_mp_tac (full_beta (Q.INST [`lbl` |-> `entry_lbl:string`] write_step_external_fn_body)) >>
          ntac 5 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
      gen_tac >> BETA_TAC >>
      first_assum (fn th => match_mp_tac (SPEC_ALL th) >> conj_tac >> first_assum ACCEPT_TAC)) >>
  qx_gen_tac `kept` >>
  PURE_REWRITE_TAC [EVERY_DEF, moduleLoweringTheory.external_group_case_def,
    moduleLoweringTheory.compile_external_groups_def, comp_ignore_bind_def] >> BETA_TAC >>
  PURE_REWRITE_TAC [moduleLoweringTheory.external_group_case_def] >> BETA_TAC >>
  disch_then (CONJUNCTS_THEN2 (CONJUNCTS_THEN ASSUME_TAC)
    (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN ASSUME_TAC)) ASSUME_TAC)) >>
  ho_match_mp_tac (full_beta (Q.INST [
    `fact` |-> `\vars. EVERY (\(name,dst,ty,e). ~supported_expr_exists R e) vars`,
    `post` |-> `\vars. ^abi_pre (^kwarg_addresses vars ++ kept)`]
    (INST_TYPE [alpha |-> kwarg_vars_ty, beta |-> ``:external_job list``] write_step_bind_when))) >>
  conj_tac
  >- (mp_tac (full_beta (Q.INST [`cenv` |-> `common.ec_env`] write_step_create_kwarg_allocas)) >>
      impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then (MATCH_ACCEPT_TAC o SPEC_ALL)) >>
  conj_tac
  >- (qpat_x_assum `EVERY _ specs` mp_tac >> qid_spec_tac `specs` >>
      Induct >- simp[moduleLoweringTheory.compile_create_kwarg_allocas_def, comp_return_def] >>
      gen_tac >> PairCases_on `h` >>
      simp[moduleLoweringTheory.compile_create_kwarg_allocas_def, comp_bind_def, comp_return_def] >>
      rename1 `_ /\ EVERY _ tail ==> _` >>
      disch_then (CONJUNCTS_THEN2 ASSUME_TAC (fn kept_specs =>
        qpat_assum `EVERY _ tail ==> !st. EVERY _ (FST _)`
          (assume_tac o C MP kept_specs))) >>
      qx_gen_tac `entry_state` >>
      Cases_on `compile_alloc_buffer (type_memory_bytes common.ec_env h1) entry_state` >>
      rename1 `compile_alloc_buffer _ entry_state = (buf,middle)` >>
      qpat_assum `!st. EVERY _ (FST (compile_create_kwarg_allocas _ tail st))`
        (qspec_then `middle` mp_tac) >>
      Cases_on `compile_create_kwarg_allocas common.ec_env tail middle` >> simp[]) >>
  qx_gen_tac `vars` >> BETA_TAC >> disch_tac >>
  abi_bind_tac ``:unit`` ``^kwarg_addresses vars ++ kept`` >> conj_tac
  >- (mp_tac (full_beta (Q.INST [`kept` |-> `^kwarg_addresses vars ++ kept`]
        write_step_group_entries)) >>
      impl_tac
      >- (ntac 4 (conj_tac >- first_assum ACCEPT_TAC) >> conj_tac
          >- (qpat_assum `_ /\ common.ec_env.ce_alloca_locals` (ACCEPT_TAC o CONJUNCT1)) >>
          conj_tac >- simp[EVERY_MEM, MEM_APPEND] >>
          ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
      disch_then (MATCH_ACCEPT_TAC o SPEC_ALL)) >>
  gen_tac >> BETA_TAC >>
  write_bind_tac ``:external_job list``
    `\jobs. ^abi_pre (^external_job_addresses jobs ++ (^kwarg_addresses vars ++ kept))` >>
  conj_tac >- first_assum (fn th => match_mp_tac (SPEC_ALL th) >> conj_tac >> first_assum ACCEPT_TAC) >>
  qx_gen_tac `jobs` >> BETA_TAC >>
  ho_match_mp_tac (full_beta write_step_return_with_post) >>
  rpt (CHANGED_TAC (PURE_REWRITE_TAC [combinTheory.o_THM, MAP, FLAT, APPEND,
    moduleLoweringTheory.external_job_case_def, EVERY_APPEND] >>
    CONV_TAC (TOP_DEPTH_CONV BETA_CONV))) >>
  rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Triviality group_jobs_keep_write_env:
  !groups method st. EVERY ^external_group_write_env groups /\
    EVERY ^group_guard groups ==>
    EVERY ^external_job_write_env (FST (compile_external_groups method groups st)) /\
    EVERY ^job_guard (FST (compile_external_groups method groups st))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> Induct
  >- simp[moduleLoweringTheory.compile_external_groups_def, comp_return_def] >>
  gen_tac >> namedCases_on `h` ["selector package", "common entries specs off"] >>
  TRY (PairCases_on `selector` >> Cases_on `package`) >>
  simp[moduleLoweringTheory.compile_external_groups_def, comp_bind_def, comp_ignore_bind_def,
       comp_return_def, pairTheory.UNCURRY]
QED

Triviality write_step_external_jobs:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  fn_ptr_ok P func /\ ^empty_write_env ce /\
  ^writer_guards E R ret_buf_label ==>
  !jobs kept. EVERY ^external_job_write_env jobs /\
    EVERY ^job_guard jobs /\
    EVERY (\dst. MEM dst kept) (^external_job_addresses jobs) ==>
    ^abi_decode_step last (^abi_pre kept) (compile_external_jobs jobs) (\u. ^abi_pre kept)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 4 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  Induct
  >- (gen_tac >>
      PURE_REWRITE_TAC [EVERY_DEF, moduleLoweringTheory.compile_external_jobs_def, combinTheory.o_THM,
        MAP, FLAT, AND_CLAUSES, IMP_CLAUSES] >> abi_return_tac ``kept:operand list``) >>
  gen_tac >> namedCases_on `h` ["package", "common vars"]
  >- (Cases_on `package` >>
      rename1 `compile_external_jobs (ExternalLegacyJob (entry_lbl,pack)::_)` >>
      qx_gen_tac `kept` >>
      rpt (CHANGED_TAC (PURE_REWRITE_TAC [EVERY_DEF, moduleLoweringTheory.external_job_case_def,
        combinTheory.o_THM, MAP, FLAT, APPEND, AND_CLAUSES, pairTheory.SND,
        moduleLoweringTheory.compile_external_jobs_def, moduleLoweringTheory.compile_external_fn_bodies_def,
        comp_ignore_bind_def, comp_bind_assoc, fragFuelTheory.comp_bind_return] >>
        CONV_TAC (TOP_DEPTH_CONV BETA_CONV))) >>
      disch_then (CONJUNCTS_THEN2 (CONJUNCTS_THEN ASSUME_TAC) (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) >>
      no_write_abi_decode_tac [] >>
      abi_bind_tac ``:unit`` ``kept:operand list`` >> conj_tac
      >- (match_mp_tac (full_beta (Q.INST [`lbl` |-> `entry_lbl:string`] write_step_external_fn_body)) >>
          ntac 5 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
      gen_tac >> BETA_TAC >>
      first_assum (fn th => match_mp_tac (REWRITE_RULE [combinTheory.o_THM] (SPEC_ALL th)) >>
        ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC)) >>
  qx_gen_tac `kept` >>
  rpt (CHANGED_TAC (PURE_REWRITE_TAC [EVERY_DEF, moduleLoweringTheory.external_job_case_def,
    combinTheory.o_THM, MAP, FLAT, EVERY_APPEND, moduleLoweringTheory.compile_external_jobs_def,
    comp_ignore_bind_def] >> CONV_TAC (TOP_DEPTH_CONV BETA_CONV))) >>
  disch_then (CONJUNCTS_THEN2 (CONJUNCTS_THEN ASSUME_TAC) (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) >>
  no_write_abi_decode_tac [] >>
  abi_bind_tac ``:unit`` ``kept:operand list`` >> conj_tac
  >- (match_mp_tac (full_beta write_step_common_function_body) >>
      ntac 8 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
  gen_tac >> BETA_TAC >>
  first_assum (fn th => match_mp_tac (REWRITE_RULE [combinTheory.o_THM] (SPEC_ALL th)) >>
    ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC)
QED

Triviality write_step_group_dispatch:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\ fn_ptr_ok P func /\
  ^empty_write_env ce /\ EVERY ^external_group_write_env groups /\
  ^writer_guards E R ret_buf_label /\
  EVERY ^group_guard groups ==>
  ^(inst [alpha |-> ``:external_job list``] write_step) last (^abi_pre kept)
    (compile_group_dispatch_linear groups fallback_lbl)
    (\jobs. ^abi_pre (^external_job_addresses jobs ++ kept))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 6 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  PURE_REWRITE_TAC [moduleLoweringTheory.compile_group_dispatch_linear_def, comp_ignore_bind_def] >>
  ho_match_mp_tac (full_beta write_step_nonwriting_bind) >>
  conj_tac >- MATCH_ACCEPT_TAC (full_beta no_write_linear_dispatch_prefix) >>
  qx_gen_tac `method_id` >> BETA_TAC >>
  write_bind_tac ``:external_job list`` `\jobs. ^abi_pre (^external_job_addresses jobs ++ kept)` >>
  conj_tac
  >- (mp_tac (full_beta write_step_external_groups) >>
      impl_tac >- (ntac 4 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
      disch_then (qspecl_then [`groups`,`kept`] match_mp_tac) >> conj_tac >> first_assum ACCEPT_TAC) >>
  qx_gen_tac `jobs` >> BETA_TAC >>
  no_write_abi_decode_tac [] >>
  ho_match_mp_tac (full_beta write_step_return_with_post) >>
  BETA_TAC >> SIMP_TAC bool_ss []
QED

Triviality dispatch_jobs_keep_write_env:
  EVERY ^external_group_write_env groups /\ EVERY ^group_guard groups ==>
  EVERY ^external_job_write_env (FST (compile_group_dispatch_linear groups fall st)) /\
  EVERY ^job_guard (FST (compile_group_dispatch_linear groups fall st))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (fn guards =>
    mp_tac (MP (Q.SPECL [`groups`, `FST (compile_linear_dispatch_prefix fall st)`,
      `SND (compile_linear_dispatch_prefix fall st)`] (full_beta group_jobs_keep_write_env)) guards)) >>
  simp[moduleLoweringTheory.compile_group_dispatch_linear_def, comp_bind_def, comp_ignore_bind_def,
       comp_return_def, pairTheory.UNCURRY]
QED

Triviality write_step_grouped_runtime_entry:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\ fn_ptr_ok P func /\
  ^empty_write_env ce /\ EVERY ^external_group_write_env groups /\ ^fallback_write_env fb /\
  ^writer_guards E R ret_buf_label /\
  EVERY ^group_guard groups /\
  ^writer_fallback_guard E R fb ==>
  ^abi_decode_step last (^abi_pre kept)
    (compile_generate_grouped_runtime groups [] fb) (\u. ^abi_pre kept)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 8 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  PURE_REWRITE_TAC [moduleLoweringTheory.compile_generate_grouped_runtime_def,
    moduleLoweringTheory.compile_internal_fn_bodies_def, comp_ignore_bind_def] >>
  no_write_abi_decode_tac [] >>
  ho_match_mp_tac (full_beta (Q.INST [
    `fact` |-> `\jobs. EVERY ^external_job_write_env jobs /\ EVERY ^job_guard jobs`,
    `post` |-> `\jobs. ^abi_pre (^external_job_addresses jobs ++ kept)`]
    (INST_TYPE [alpha |-> ``:external_job list``, beta |-> ``:unit``] write_step_bind_when))) >>
  conj_tac
  >- (match_mp_tac (full_beta write_step_group_dispatch) >>
      ntac 6 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
  conj_tac
  >- (gen_tac >> match_mp_tac (full_beta dispatch_jobs_keep_write_env) >> conj_tac >> first_assum ACCEPT_TAC) >>
  qx_gen_tac `jobs` >> BETA_TAC >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  abi_bind_tac ``:unit`` ``^external_job_addresses jobs ++ kept`` >> conj_tac
  >- (mp_tac (full_beta write_step_external_jobs) >>
      impl_tac >- (ntac 4 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
      disch_then (qspecl_then [`jobs`,`^external_job_addresses jobs ++ kept`] match_mp_tac) >>
      ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >> simp[EVERY_MEM, MEM_APPEND]) >>
  gen_tac >> BETA_TAC >> no_write_abi_decode_tac [] >>
  abi_bind_tac ``:unit`` ``^external_job_addresses jobs ++ kept`` >> conj_tac
  >- (match_mp_tac (full_beta write_step_runtime_fallback) >>
      ntac 5 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
  gen_tac >> BETA_TAC >> PURE_REWRITE_TAC [fragFuelTheory.comp_bind_return] >> BETA_TAC >>
  ho_match_mp_tac (full_beta write_step_return_with_post) >>
  PURE_REWRITE_TAC [EVERY_APPEND] >>
  rpt gen_tac >> disch_then (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN ASSUME_TAC)) >>
  conj_tac >> first_assum ACCEPT_TAC
QED

Triviality unit_external_group_write_env:
  ^external_group_write_env (package_external_group_unit mods target tr nkeys sf)
Proof
  PairCases_on `sf` >>
  simp[package_external_group_unit_def] >>
  IF_CASES_TAC >>
  simp[package_external_fn_unit_def, set_external_package_target_def] >>
  IF_CASES_TAC >>
  simp[update_cenv_ret_abi_def, update_cenv_nonreentrant_def, full_beta built_unit_runtime_write_env]
QED

Theorem packaged_entry_write_cut:
  compile_internal_fn_bodies packages entry = ((),final) /\
  extract_context_with_internals label packages final = SOME (ctx,data) /\
  (packages <> [] ==> ~MEM (FST (HD packages)) (MAP (\bb. bb.bb_label) (all_blocks entry))) /\
  state_insts first = [] /\ lowering_context_ok ctx ==>
  ctx.ctx_functions <> [] /\
  ALL_DISTINCT (state_insts entry) /\
  fn_has_code first entry (HD ctx.ctx_functions) /\
  (!inst. MEM inst (fn_insts (HD ctx.ctx_functions)) ==> MEM inst (added_insts first entry)) /\
  fn_ptr_ok (\nm. set (ctx_ptr_param_list ctx nm)) (HD ctx.ctx_functions)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `EVERY (\func. ALL_DISTINCT (fn_labels func)) ctx.ctx_functions` by
    (fs[lowering_context_ok_def, EVERY_MEM] >> metis_tac[]) >>
  mp_tac (Q.INST [`origin` |-> `first:compile_state`, `start` |-> `entry:compile_state`,
    `entry_name` |-> `label:string`] extract_entry_instruction_cut) >>
  impl_tac >- (ntac 4 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac
  >- (`ctx_inst_ids_distinct ctx` by fs[lowering_context_ok_static_integrity] >>
      `ALL_DISTINCT (state_insts final)` by
        (qpat_assum `extract_context_with_internals _ _ _ = _`
           (fn eq => qpat_assum `ctx_inst_ids_distinct ctx`
             (ACCEPT_TAC o MATCH_MP extracted_state_instructions_distinct o CONJ eq))) >>
      mp_tac (Q.SPECL [`packages`, `K T`] externalEntryShapeTheory.compile_internal_fn_bodies_labels) >>
      simp[] >> disch_then (qspec_then `entry` mp_tac) >> simp[] >> strip_tac >>
      drule state_insts_cs_extends >> strip_tac >> fs[ALL_DISTINCT_APPEND]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- simp[] >>
  `ptr_ok_check ctx` by fs[lowering_context_ok_def] >>
  drule ptr_ok_check_sound >> PURE_REWRITE_TAC [EVERY_MEM] >> BETA_TAC >>
  disch_then (qspec_then `HD ctx.ctx_functions` mp_tac) >>
  Cases_on `ctx.ctx_functions` >> fs[]
QED

Triviality internal_packages_avoid_entry_blocks:
  EVERY (\bb. ~internal_label_ok bb.bb_label) (all_blocks entry) /\
  EVERY (\p. internal_label_ok (FST p)) packages /\ packages <> [] ==>
  ~MEM (FST (HD packages)) (MAP (\bb. bb.bb_label) (all_blocks entry))
Proof
  Cases_on `packages` >> simp[EVERY_MEM, MEM_MAP] >> metis_tac[]
QED

Triviality unit_internal_packages_have_labels:
  EVERY (\p. internal_label_ok (FST p))
    (MAP (set_internal_package_target target o
          package_internal_fn_unit mods tr nkeys ctor imm) fns)
Proof
  simp[EVERY_MAP, EVERY_MEM, combinTheory.o_DEF] >>
  qx_gen_tac `sf` >> PairCases_on `sf` >>
  SIMP_TAC bool_ss [package_internal_fn_unit_def, set_internal_package_target_def,
    LET_THM, pairTheory.UNCURRY, pairTheory.FST, internal_label_ok_def, internal_fn_label_prefix]
QED

val empty_runtime_write_env = ``(ARB:compile_env) with
  <| ce_vars := FEMPTY; ce_return_buf := NONE; ce_imm_alloca := NONE |>``;

Triviality empty_runtime_write_env_fields:
  ^empty_write_env ^empty_runtime_write_env
Proof
  simp[]
QED

Triviality packaged_entry_write_roots:
  compile_internal_fn_bodies packages entry = ((),final) /\
  extract_context_with_internals entry_name packages final = SOME (ctx,data) /\
  EVERY (\bb. ~internal_label_ok bb.bb_label) (all_blocks entry) /\
  EVERY (\p. internal_label_ok (FST p)) packages /\
  lowering_context_ok ctx /\
  ^unique_nonassign_definitions (HD ctx.ctx_functions) /\
  action (initial_compile_state entry_name) = ((),entry) /\
  (ALL_DISTINCT (state_insts entry) /\
   fn_ptr_ok (\nm. set (ctx_ptr_param_list ctx nm)) (HD ctx.ctx_functions) ==>
    ^(inst [alpha |-> ``:unit``] write_base_step)
      (\nm. set (ctx_ptr_param_list ctx nm)) (initial_compile_state entry_name) entry
      (HD ctx.ctx_functions) ^empty_runtime_write_env (\v inst. F) action) ==>
  ^guarded_function_write_roots (\nm. set (ctx_ptr_param_list ctx nm))
    (HD ctx.ctx_functions) ret_buf_label
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 5 (CONJUNCTS_THEN2 ASSUME_TAC)
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN ASSUME_TAC))) >>
  mp_tac (Q.INST [`first` |-> `initial_compile_state entry_name`,
    `label` |-> `entry_name`] packaged_entry_write_cut) >>
  impl_tac
  >- (ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
      conj_tac >- (strip_tac >> match_mp_tac internal_packages_avoid_entry_blocks >>
                  rpt conj_tac >> first_assum ACCEPT_TAC) >>
      simp[initial_compile_state_insts]) >>
  strip_tac >>
  match_mp_tac (full_beta (Q.INST [
    `ce` |-> `^empty_runtime_write_env`,
    `final_env` |-> `\u. ^empty_runtime_write_env`,
    `P` |-> `\nm. set (ctx_ptr_param_list ctx nm)`,
    `func` |-> `HD ctx.ctx_functions`,
    `first` |-> `initial_compile_state entry_name`,
    `last` |-> `entry:compile_state`,
    `action` |-> `action:unit compiler`, `result` |-> `()`]
    (INST_TYPE [alpha |-> ``:unit``] packed_write_step_roots))) >>
  conj_tac
  >- (qpat_assum `ALL_DISTINCT (state_insts entry) /\ fn_ptr_ok _ _ ==> _` mp_tac >>
      impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
      DISCH_THEN ACCEPT_TAC) >>
  ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> simp[empty_runtime_write_env_fields]
QED

Triviality runtime_entry_roots_from_grouped_runner:
  run_grouped_lowering groups packages fb rp "__entry" = SOME unit /\
  EVERY group_entry_labels_ok groups /\ EVERY ^external_group_write_env groups /\
  ^fallback_write_env fb /\ EVERY (\p. internal_label_ok (FST p)) packages /\
  ^unique_nonassign_definitions (HD unit.cu_context.ctx_functions) /\
  ^writer_guards E R ret_buf_label /\
  EVERY ^group_guard groups /\
  ^writer_fallback_guard E R fb ==>
  ^guarded_function_write_roots (\nm. set (ctx_ptr_param_list unit.cu_context nm))
    (HD unit.cu_context.ctx_functions) ret_buf_label
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 8 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  drule_at (Pat `run_grouped_lowering _ _ _ _ _ = _`) grouped_internal_run_labels >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choosel_then [`entry`,`final`,`data`] strip_assume_tac) >>
  match_mp_tac (full_beta (Q.INST [
    `packages` |-> `packages`, `entry` |-> `entry:compile_state`,
    `final` |-> `final:compile_state`, `data` |-> `data`,
    `action` |-> `compile_generate_grouped_runtime groups [] fb`]
    (Q.INST [`entry_name` |-> `"__entry"`] packaged_entry_write_roots))) >>
  ntac 7 (conj_tac >- first_assum ACCEPT_TAC) >>
  disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  mp_tac (full_beta (Q.INST [`ce` |-> `^empty_runtime_write_env`,
    `reserved` |-> `\v inst. F`, `kept` |-> `[]:operand list`,
    `first` |-> `initial_compile_state "__entry"`, `last` |-> `entry:compile_state`,
    `P` |-> `\nm. set (ctx_ptr_param_list unit.cu_context nm)`,
    `func` |-> `HD unit.cu_context.ctx_functions`] write_step_grouped_runtime_entry)) >>
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> PURE_REWRITE_TAC [EVERY_DEF, AND_CLAUSES] >>
  impl_tac >- (ntac 3 (conj_tac >- first_assum ACCEPT_TAC) >>
    conj_tac >- simp[] >> ntac 4 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
  DISCH_THEN ACCEPT_TAC
QED

Triviality runtime_entry_roots_from_linear_runner:
  run_lowering sels external_fns packages fb rp bc mb dense info "__entry" = SOME unit /\
  EVERY (\(sel,lbl,tz). isPREFIX "fn_" lbl) sels /\
  EVERY (\p. ^runtime_write_env (FST (SND p))) external_fns /\
  ^fallback_write_env fb /\ EVERY (\p. internal_label_ok (FST p)) packages /\
  lowering_context_ok unit.cu_context /\
  ^unique_nonassign_definitions (HD unit.cu_context.ctx_functions) /\
  ^writer_guards E R ret_buf_label /\
  EVERY ^external_package_guard external_fns /\
  ^writer_fallback_guard E R fb ==>
  ^guarded_function_write_roots (\nm. set (ctx_ptr_param_list unit.cu_context nm))
    (HD unit.cu_context.ctx_functions) ret_buf_label
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 9 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  drule_at (Pat `run_lowering _ _ _ _ _ _ _ _ _ _ = _`) run_linear_lowering_index_cut >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choosel_then [`entry_cut`,`final`,`data`] strip_assume_tac) >>
  match_mp_tac (full_beta (Q.INST [
    `packages` |-> `packages`, `entry` |-> `entry_cut:compile_state`,
    `final` |-> `final:compile_state`, `data` |-> `data`,
    `action` |-> `compile_generate_runtime sels external_fns [] fb Linear bc mb dense info`]
    (Q.INST [`entry_name` |-> `"__entry"`] packaged_entry_write_roots))) >>
  ntac 7 (conj_tac >- first_assum ACCEPT_TAC) >>
  disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  mp_tac (full_beta (Q.INST [`ce` |-> `^empty_runtime_write_env`,
    `reserved` |-> `\v inst. F`, `kept` |-> `[]:operand list`,
    `first` |-> `initial_compile_state "__entry"`, `last` |-> `entry_cut:compile_state`,
    `P` |-> `\nm. set (ctx_ptr_param_list unit.cu_context nm)`,
    `func` |-> `HD unit.cu_context.ctx_functions`, `buckets` |-> `bc`, `bytes` |-> `mb`,
    `entry` |-> `info`] write_step_linear_runtime_entry)) >>
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> PURE_REWRITE_TAC [EVERY_DEF, AND_CLAUSES] >>
  impl_tac >- (ntac 7 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
  DISCH_THEN ACCEPT_TAC
QED

Triviality grouped_runner_head_member:
  run_grouped_lowering groups packages fb rp label = SOME unit ==>
  MEM (HD unit.cu_context.ctx_functions) unit.cu_context.ctx_functions
Proof
  simp[run_grouped_lowering_def] >> pairarg_tac >> simp[AllCaseEqs()] >>
  strip_tac >> gvs[extract_context_with_internals_def, AllCaseEqs(),
    mk_venom_context_def, mk_raw_function_def]
QED

Triviality linear_runner_head_member:
  run_lowering sels external_fns packages fb rp bc mb dense info label = SOME unit ==>
  MEM (HD unit.cu_context.ctx_functions) unit.cu_context.ctx_functions
Proof
  disch_then (strip_assume_tac o MATCH_MP run_lowering_entry) >>
  Cases_on `unit.cu_context.ctx_functions` >> fs[lookup_function_def, FIND_thm]
QED

Triviality lowering_runtime_entry_write_roots:
  lower_vyper_runtime_unit_mods mods exps rp = SOME unit /\
  lowering_context_ok unit.cu_context /\
  (* H1: the guarded point implication for internal calls. *)
  (!ce ty ann id es dflt.
    E ce /\ ~R (Call ty (IntCall ann id) es dflt) /\
    ret_buf_label
      (internal_fn_label (ce.ce_func_ids (nsid_to_string id))
        (nsid_to_string id) (ce.ce_func_param_types (nsid_to_string id))
        ce.ce_is_ctor) ==>
    ?rbs flags. ce.ce_func_info (nsid_to_string id) = (0,rbs,flags) /\ 0 < rbs) /\
  (* H2: recurse on guarded table rows or take the selected default step. *)
  (!ce. E ce ==>
    (((!key. E (cenv_without_defaults ce key)) /\
      EVERY (\row. ~supported_exprs_exists R (SND row)) ce.ce_func_defaults) \/
     (!ty ann id es dflt e P first last func reserved.
       ~R (Call ty (IntCall ann id) es dflt) /\
       MEM e (omitted_defaults ce (nsid_to_string id) (LENGTH es)) /\
       ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
       fn_ptr_ok P func ==>
       ^write_child_step P first last func
         (cenv_without_defaults ce (nsid_to_string id)) reserved
         (compile_expr (cenv_without_defaults ce (nsid_to_string id))
           (expr_type e) e)))) /\
  (* H3 and H4. *)
  ((!e. ~supported_expr_exists R e) \/ (!e. expr_short_builtin_root e ==> R e)) /\
  (!ce name ty st. E ce ==> E (FST (declare_local ce name ty st))) /\
  classify_functions_unit mods exps = (exts,ints,fb,ctor,imp_ctors) /\
  (* Linear external bodies. *)
  (!source pack. ~EXISTS (external_has_defaults o SND) exts /\
    MEM source exts /\
    set_external_package_target rp.rpol_target
      (package_external_fn_unit mods T (K global_nonreentrant_slot) source) = pack ==>
    ^external_package_guard pack) /\
  (* Group inputs and the resulting dispatch jobs. *)
  (!groups. EXISTS (external_has_defaults o SND) exts /\
    groups = MAP (package_external_group_unit mods rp.rpol_target T
                   (K global_nonreentrant_slot)) exts ==>
    EVERY ^group_guard groups /\
    (!method st. EVERY ^job_guard (FST (compile_external_groups method groups st))) /\
    (!fall st. EVERY ^job_guard (FST (compile_group_dispatch_linear groups fall st)))) /\
  (* Runtime fallback. *)
  (!ce pay nr key tr view ss rt.
    set_fallback_package_target rp.rpol_target
      (package_fallback_fn_unit mods T (K global_nonreentrant_slot) fb) =
        SOME (ce,pay,nr,key,tr,view,ss,rt) ==>
    E ce /\ ~supported_stmts_expr_exists R ss) ==>
  ^guarded_function_write_roots (\nm. set (ctx_ptr_param_list unit.cu_context nm))
    (HD unit.cu_context.ctx_functions) ret_buf_label
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 9 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  `^writer_guards E R ret_buf_label` by
    (CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
     ntac 3 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
  `^writer_fallback_guard E R
    (set_fallback_package_target rp.rpol_target
      (package_fallback_fn_unit mods T (K global_nonreentrant_slot) fb))` by
    (BETA_TAC >>
     Cases_on `set_fallback_package_target rp.rpol_target
        (package_fallback_fn_unit mods T (K global_nonreentrant_slot) fb)` >>
     simp[] >> PairCases_on `x` >> simp[] >>
     first_assum (fn th => match_mp_tac (SPEC_ALL th) >> first_assum ACCEPT_TAC)) >>
  drule lowering_runtime_unique_nonassign_outputs >> disch_then (assume_tac o full_beta) >>
  qpat_x_assum `lower_vyper_runtime_unit_mods _ _ _ = _` mp_tac >>
  simp[lower_vyper_runtime_unit_mods_def] >> pairarg_tac >> simp[] >>
  disch_then (CONJUNCTS_THEN2 kall_tac mp_tac) >>
  rename1 `classify_functions_unit _ _ = (exts,_,_,_,_)` >>
  Cases_on `EXISTS (external_has_defaults o SND) exts` >> simp[]
  >- (Cases_on `EVERY (external_defaults_no_sha256 o SND) exts` >> simp[] >>
      strip_tac >>
      drule grouped_runner_head_member >> strip_tac >>
      drule_at (Pat `run_grouped_lowering _ _ _ _ _ = _`)
        (full_beta runtime_entry_roots_from_grouped_runner) >>
      disch_then (qspecl_then [`ret_buf_label`, `R`, `E`] mp_tac) >>
      CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
      impl_tac
      >- (ntac 4 (conj_tac >- simp[EVERY_MAP, EVERY_MEM, package_external_group_unit_labels,
            full_beta unit_external_group_write_env, full_beta unit_fallback_package_write_env,
            unit_internal_packages_have_labels]) >>
          conj_tac
          >- (rpt strip_tac >> first_assum (fn th => match_mp_tac (SPEC_ALL th) >>
                rpt conj_tac >> first_assum ACCEPT_TAC)) >>
          conj_tac >- first_assum (ACCEPT_TAC o full_beta) >>
          conj_tac >| [ALL_TAC, first_assum (ACCEPT_TAC o full_beta)] >>
          qpat_assum `!groups. _ /\ groups = _ ==> _`
            (qspec_then `MAP (package_external_group_unit mods rp.rpol_target T
              (K global_nonreentrant_slot)) exts` mp_tac) >>
          simp[]) >>
      DISCH_THEN ACCEPT_TAC) >>
  strip_tac >> drule linear_runner_head_member >> strip_tac >>
  drule_at (Pat `run_lowering _ _ _ _ _ _ _ _ _ _ = _`)
    (full_beta runtime_entry_roots_from_linear_runner) >>
  disch_then (qspecl_then [`ret_buf_label`, `R`, `E`] mp_tac) >>
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  impl_tac
  >- (ntac 4 (conj_tac >- simp[loweringShapePropsTheory.build_selectors_fn_labels,
        EVERY_MAP, EVERY_MEM, combinTheory.o_DEF, full_beta unit_external_package_write_env,
        full_beta unit_fallback_package_write_env, unit_internal_packages_have_labels]) >>
      conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac
      >- (rpt strip_tac >> first_assum (fn th => match_mp_tac (SPEC_ALL th) >>
            rpt conj_tac >> first_assum ACCEPT_TAC)) >>
      conj_tac >- first_assum (ACCEPT_TAC o full_beta) >>
      conj_tac >| [ALL_TAC, first_assum (ACCEPT_TAC o full_beta)] >>
      PURE_REWRITE_TAC [EVERY_MAP, EVERY_MEM, combinTheory.o_THM] >> BETA_TAC >>
      rpt strip_tac >> rename1 `MEM source exts` >>
      qpat_assum `!source pack. _ ==> _`
        (qspecl_then [`source`, `set_external_package_target rp.rpol_target
          (package_external_fn_unit mods T (K global_nonreentrant_slot) source)`] mp_tac) >>
      impl_tac >- (ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >> REFL_TAC) >>
      DISCH_THEN ACCEPT_TAC) >>
  DISCH_THEN ACCEPT_TAC
QED

val usable_return_pointer = ``\P func roots opnd.
  ?v. opnd = Var v /\ ^separated_write_operand P func roots opnd``;

Triviality optional_return_pointer_mono:
  ^write_root_invariant P first last func ce (FST a) reserved st /\
  ^REL a b /\ SND b SUBSET alloca_roots func /\
  OPTION_ALL (^usable_return_pointer P func a) rb ==>
  OPTION_ALL (^usable_return_pointer P func b) rb
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  Cases_on `rb` >> PURE_REWRITE_TAC [optionTheory.OPTION_ALL_def, AND_CLAUSES] >>
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> simp_tac bool_ss [] >>
  disch_then (funpow 3 (CONJUNCTS_THEN2 ASSUME_TAC) strip_assume_tac) >>
  qexists_tac `v` >> conj_tac >- first_assum ACCEPT_TAC >>
  match_mp_tac (full_beta (Q.INST [`roots` |-> `a`, `next_roots` |-> `b`,
    `first` |-> `first`, `last` |-> `last`, `ce` |-> `ce`,
    `reserved` |-> `reserved`, `st` |-> `st`] separated_write_operand_mono)) >>
  ntac 3 (conj_tac >- first_assum ACCEPT_TAC) >> conj_tac >> first_assum ACCEPT_TAC
QED

Triviality write_step_emit_internal_return_param:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func ==>
  ^(inst [alpha |-> ``:operand option``] write_step) last
    (^write_base_invariant P first last func ce reserved)
    (if has_ret_buf then
       do opnd <- emit_op PARAM [Lit 0w]; return (SOME opnd) od
     else return NONE)
    (\rb issued st. ^write_base_invariant P first last func ce reserved issued st /\
                    OPTION_ALL (^usable_return_pointer P func issued) rb)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  IF_CASES_TAC
  >- (write_bind_tac ``:operand``
        `\opnd issued st. ^write_base_invariant P first last func ce reserved issued st /\
          ^usable_return_pointer P func issued opnd` >>
      conj_tac
      >- (ho_match_mp_tac (full_beta (Q.INST [
            `pre'` |-> `^write_base_invariant P first last func ce reserved`,
            `post'` |-> `\opnd issued st.
              ^write_base_invariant P first last func ce reserved issued st /\
              ?v. opnd = Var v /\
                ^SEP func (SND issued) v /\
                if 0 IN P func.fn_name
                then v IN FST issued /\ v IN fn_pv P func /\ ^one_origin P func v
                else v NOTIN fn_pv P func`]
            (INST_TYPE [alpha |-> ``:operand``] write_step_consequence))) >>
          conj_tac >- SIMP_TAC bool_ss [] >>
          conj_tac
          >- (mp_tac (full_beta (Q.INST [`idx` |-> `0w`] write_step_param)) >>
              impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
              `w2n (0w:bytes32) = 0` by simp[] >>
              qpat_assum `w2n _ = 0`
                (fn zero => DISCH_THEN (MATCH_ACCEPT_TAC o PURE_REWRITE_RULE [zero]))) >>
          rpt gen_tac >> disch_then (CONJUNCTS_THEN2 ASSUME_TAC
            (Q.X_CHOOSE_THEN `vname` (CONJUNCTS_THEN2 SUBST1_TAC
              (CONJUNCTS_THEN ASSUME_TAC)))) >>
          conj_tac >- first_assum ACCEPT_TAC >>
          qexists_tac `vname` >> simp_tac (srw_ss()) [] >>
          conj_tac
          >- (Cases_on `0 IN P func.fn_name` >> fs[] >>
              match_mp_tac (full_beta scalar_one_origin) >> first_assum ACCEPT_TAC) >>
          simp[]) >>
      gen_tac >> BETA_TAC >>
      ho_match_mp_tac (full_beta write_step_return_with_post) >>
      PURE_REWRITE_TAC [optionTheory.OPTION_ALL_def] >> BETA_TAC >>
      SIMP_TAC bool_ss []) >>
  ho_match_mp_tac (full_beta write_step_return_with_post) >>
  SIMP_TAC bool_ss [optionTheory.OPTION_ALL_def] >>
  rpt gen_tac >> strip_tac >> conj_tac >> first_assum ACCEPT_TAC
QED

Triviality write_step_internal_function_tail:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\ fn_ptr_ok P func /\
  ^writer_guards E R ret_buf_label /\
  E (ce with ce_alloca_locals := T) /\
  ~supported_stmts_expr_exists R stmts ==>
  ^(inst [alpha |-> ``:unit``] write_base_step) P first last func ce reserved
    (do (case ret of
           SOME ty => if env.ce_returns_count > 0 then
             do compile_alloc_buffer (type_memory_bytes env ty); return () od
             else return ()
         | NONE => return ());
        (if nr then compile_nonreentrant_lock key tr view else return ());
        compile_stmts (ce with ce_alloca_locals := T) NoLoop
          (case ret of SOME ty => ty | NONE => BaseT BoolT) stmts;
        cs <- comp_get;
        (if block_is_terminated cs then return ()
         else do (if nr then compile_nonreentrant_unlock key tr view else return ());
                 (case ret of NONE => emit_inst RET [rpc] [] | SOME _ => emit_inst INVALID [] [])
              od);
        return ()
     od)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 5 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  PURE_REWRITE_TAC [comp_ignore_bind_def] >>
  write_base_bind_tac ``:unit`` >> conj_tac
  >- (Cases_on `ret` >> PURE_REWRITE_TAC [optionTheory.option_case_def] >> BETA_TAC
      >- write_base_return_tac >>
      IF_CASES_TAC >| [ALL_TAC, write_base_return_tac] >>
      abi_base_tac ``:unit`` >>
      abi_allocate_tac ``[]:operand list`` `buf` >>
      abi_consequence_tac ``:unit``
        `^write_base_invariant P first last func ce reserved`
        `\u. ^write_base_invariant P first last func ce reserved` >>
      write_base_return_tac) >>
  gen_tac >> BETA_TAC >>
  write_base_bind_tac ``:unit`` >> conj_tac
  >- (match_mp_tac (full_beta write_base_nonwriting) >>
      MATCH_ACCEPT_TAC (full_beta no_write_nonreentrant_entry)) >>
  gen_tac >> BETA_TAC >> write_base_bind_tac ``:unit`` >> conj_tac
  >- (ho_match_mp_tac (full_beta (Q.INST [
        `pre` |-> `^write_base_invariant P first last func ce reserved`,
        `post` |-> `\u. ^write_base_invariant P first last func ce reserved`,
        `pre'` |-> `^write_base_invariant P first last func (ce with ce_alloca_locals := T) reserved`,
        `post'` |-> `\v. ^write_base_invariant P first last func (ce with ce_alloca_locals := T) reserved`]
        (INST_TYPE [alpha |-> ``:unit``] write_step_consequence))) >>
      conj_tac >- (PURE_REWRITE_TAC [compile_env_accfupds] >> rpt gen_tac >> disch_tac >> first_assum ACCEPT_TAC) >> conj_tac
      >- (match_mp_tac (full_beta write_step_compile_stmts) >>
          ntac 3 (conj_tac >- first_assum ACCEPT_TAC) >>
          conj_tac >- simp[] >>
          ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
      PURE_REWRITE_TAC [compile_env_accfupds] >> rpt gen_tac >> disch_tac >> first_assum ACCEPT_TAC) >>
  gen_tac >> BETA_TAC >>
  match_mp_tac (full_beta write_base_nonwriting) >>
  rpt (FIRST [MATCH_ACCEPT_TAC (full_beta no_write_external_return_unlock),
    MATCH_ACCEPT_TAC (full_beta no_write_get),
    no_write_abi_read_tac,
    (Cases_on `ret` >> PURE_REWRITE_TAC [optionTheory.option_case_def] >> BETA_TAC)])
QED

Triviality write_root_invariant_erase_immutable_operand:
  ^write_base_invariant P first last func ce reserved issued st ==>
  ^write_base_invariant P first last func (ce with ce_imm_alloca := NONE) reserved issued st
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  PURE_REWRITE_TAC [compile_env_accfupds] >>
  STRIP_TAC >> conj_tac
  >- (ntac 3 (conj_tac >- first_assum ACCEPT_TAC) >>
      qexists_tac `fixed` >>
      ntac 7 (conj_tac >- first_assum ACCEPT_TAC) >>
      conj_tac >- simp[] >> first_assum ACCEPT_TAC) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

val internal_actions = rhs (concl compile_internal_function_actions);
val internal_after_fixed = rand internal_actions;

Triviality write_root_invariant_initial_prologue_env:
  ^write_base_invariant P first last func ghost reserved issued st /\
  (!name opnd sz. FLOOKUP ce.ce_vars name <> SOME (PtrVar opnd sz)) /\
  ghost.ce_imm_alloca = imm ==>
  ^write_base_invariant P first last func (^materialized_env imm ce) reserved issued st
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (CONJUNCTS_THEN2 STRIP_ASSUME_TAC STRIP_ASSUME_TAC) >>
  PURE_REWRITE_TAC [compile_env_accfupds, combinTheory.K_THM] >>
  conj_tac
  >- (ntac 3 (conj_tac >- first_assum ACCEPT_TAC) >>
      qexists_tac `fixed` >>
      ntac 5 (conj_tac >- first_assum ACCEPT_TAC) >>
      conj_tac >- simp[FLOOKUP_DRESTRICT, AllCaseEqs()] >> conj_tac >- simp[] >>
      qpat_assum `ghost.ce_imm_alloca = imm` (SUBST1_TAC o SYM) >>
      conj_tac >> first_assum ACCEPT_TAC) >>
  ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
  ntac 2 (conj_tac >- simp[FLOOKUP_DRESTRICT, AllCaseEqs()]) >>
  conj_tac >> first_assum ACCEPT_TAC
QED

val internal_tail_env = ``\ce (reg:compile_env) rb pc imm.
  reg with <|
    ce_return_buf :=
      (case (rb,ce.ce_return_buf) of
         (SOME param_op, SOME (MemLoc _ sz)) => SOME (PtrVar param_op sz)
       | _ => ce.ce_return_buf);
    ce_return_pc := SOME (PtrVar pc 0);
    ce_imm_alloca := imm |>``;

Triviality write_root_invariant_install_prologue_return:
  ^write_base_invariant P first last func (^materialized_env imm reg) reserved issued st /\
  (!name off sz. FLOOKUP reg.ce_vars name <> SOME (MemLoc off sz)) /\
  OPTION_ALL (^usable_return_pointer P func issued) rb /\
  (IS_SOME rb = has_rb) /\
  (if has_rb then ?off sz. ce.ce_return_buf = SOME (MemLoc off sz)
   else ce.ce_return_buf = NONE) ==>
  ^write_base_invariant P first last func (^internal_tail_env ce reg rb pc imm) reserved issued st
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (funpow 3 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC)) >>
  RULE_ASSUM_TAC (PURE_REWRITE_RULE [compile_env_accfupds, combinTheory.K_THM]) >>
  PURE_REWRITE_TAC [compile_env_accfupds, combinTheory.K_THM] >>
  mp_tac (full_beta (Q.INST [`ce` |-> `reg:compile_env`, `imm` |-> `imm:operand option`]
    materialized_env_complete)) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  PURE_REWRITE_TAC [compile_env_accfupds, combinTheory.K_THM] >>
  disch_then (SUBST1_TAC o SYM) >>
  conj_tac
  >- (ntac 3 (conj_tac >- first_assum ACCEPT_TAC) >>
      qexists_tac `fixed` >>
      ntac 6 (conj_tac >- first_assum ACCEPT_TAC) >>
      conj_tac
      >- (Cases_on `rb` >> Cases_on `has_rb` >>
          fs[optionTheory.IS_SOME_DEF, optionTheory.OPTION_ALL_def,
             no_origin_iff_absent] >> rpt strip_tac >>
          gvs[] >> Cases_on `v IN fn_pv P func` >> fs[] >>
          qpat_assum `!x. x IN FST issued ==> _` (qspec_then `v` mp_tac) >>
          simp[] >> metis_tac[]) >>
      conj_tac >> first_assum ACCEPT_TAC) >>
  ntac 3 (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac
  >- (Cases_on `rb` >> Cases_on `has_rb` >>
      fs[optionTheory.IS_SOME_DEF, optionTheory.OPTION_ALL_def] >>
      rpt strip_tac >> gvs[]) >>
  conj_tac >> first_assum ACCEPT_TAC
QED

val writer_internal_guard = ``\E R ce ss.
  (!vars rb pc imm. E (ce with <| ce_vars := vars; ce_return_buf := rb;
    ce_return_pc := pc; ce_imm_alloca := imm; ce_alloca_locals := T |>)) /\
  ~supported_stmts_expr_exists R ss``;

Triviality write_step_internal_after_fixed:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\ fn_ptr_ok P func /\
  (!name opnd sz. FLOOKUP ce.ce_vars name <> SOME (PtrVar opnd sz)) /\
  (if has_rb then ?off sz. ce.ce_return_buf = SOME (MemLoc off sz)
   else ce.ce_return_buf = NONE) /\
  (!name off sz. FLOOKUP ce.ce_vars name = SOME (MemLoc off sz) ==>
     MEM name (MAP FST params)) /\
  ghost.ce_imm_alloca = imm_opt /\
  ^writer_guards E R ret_buf_label /\
  ^writer_internal_guard E R ce stmts ==>
  ^(inst [alpha |-> ``:unit``] write_step) last
    (^write_base_invariant P first last func ghost reserved)
    (^internal_after_fixed imm_opt)
    (\u issued st. ?out. ^write_base_invariant P first last func out reserved issued st)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 8 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  SIMP_TAC bool_ss [comp_bind_assoc, fragFuelTheory.comp_bind_return,
    pairTheory.FST, pairTheory.SND] >> BETA_TAC >>
  ho_match_mp_tac (full_beta (Q.INST [
    `fact` |-> `\rb. IS_SOME rb = has_rb`,
    `post` |-> `\rb issued st. ^write_base_invariant P first last func ghost reserved issued st /\
       OPTION_ALL (^usable_return_pointer P func issued) rb`]
    (INST_TYPE [alpha |-> ``:operand option``, beta |-> ``:unit``] write_step_bind_when))) >>
  conj_tac
  >- (match_mp_tac (full_beta write_step_emit_internal_return_param) >>
      conj_tac >> first_assum ACCEPT_TAC) >>
  conj_tac >- (Cases_on `has_rb` >> simp[comp_bind_def, comp_return_def, pairTheory.UNCURRY]) >>
  qx_gen_tac `rb` >> BETA_TAC >> disch_tac >>
  ho_match_mp_tac (full_beta (Q.INST [
    `fact` |-> `\reg:compile_env # num.
       (!name off sz. FLOOKUP (FST reg).ce_vars name <> SOME (MemLoc off sz)) /\
       (?vars. FST reg = ce with ce_vars := vars)`,
    `post` |-> `\reg:compile_env # num. \issued st.
       ^write_base_invariant P first last func (^materialized_env imm_opt (FST (reg:compile_env # num)))
         reserved issued st /\ OPTION_ALL (^usable_return_pointer P func issued) rb`]
    (INST_TYPE [alpha |-> ``:compile_env # num``, beta |-> ``:unit``] write_step_bind_when))) >>
  conj_tac
  >- (ho_match_mp_tac (full_beta (Q.INST [
        `pre'` |-> `\issued st.
           ^write_base_invariant P first last func (^materialized_env imm_opt ce)
             reserved issued st /\ OPTION_ALL (^usable_return_pointer P func issued) rb`,
        `post'` |-> `\reg:compile_env # num. \issued st.
           ^write_base_invariant P first last func (^materialized_env imm_opt (FST (reg:compile_env # num)))
             reserved issued st /\ OPTION_ALL (^usable_return_pointer P func issued) rb`]
        (INST_TYPE [alpha |-> ``:compile_env # num``] write_step_consequence))) >>
      conj_tac
      >- (rpt gen_tac >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
          conj_tac
          >- (match_mp_tac (full_beta (Q.INST [`ghost` |-> `ghost:compile_env`]
                write_root_invariant_initial_prologue_env)) >>
              ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
          first_assum ACCEPT_TAC) >>
      conj_tac
      >- (mp_tac (full_beta (Q.INST [`imm` |-> `imm_opt:operand option`]
            write_step_interleaved_prologue_args)) >>
          impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
          disch_then (qspecl_then [`params`, `ce`, `if has_rb then 1 else 0`]
            (CONJUNCTS_THEN ASSUME_TAC)) >>
          conj_tac >- first_assum ACCEPT_TAC >>
          map_every qx_gen_tac [`a`, `st`, `result`, `next`] >>
          disch_then (CONJUNCTS_THEN2 (CONJUNCTS_THEN ASSUME_TAC) STRIP_ASSUME_TAC) >>
          qpat_assum `!roots st v next. _ ==> ?roots'. _`
            (qspecl_then [`a`, `st`, `result`, `next`] mp_tac) >>
          impl_tac >- (ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
          disch_then (Q.X_CHOOSE_THEN `b` (CONJUNCTS_THEN ASSUME_TAC)) >>
          qexists_tac `b` >> ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
          match_mp_tac (full_beta (Q.INST [`st` |-> `st:compile_state`,
            `ce` |-> `^materialized_env imm_opt ce`, `first` |-> `first`,
            `last` |-> `last`, `reserved` |-> `reserved`] optional_return_pointer_mono)) >>
          qpat_assum `(ci_mono first st /\ _) /\ _` (assume_tac o CONJUNCT1) >>
          qpat_assum `_ /\ SND b SUBSET FST b /\ _`
            (assume_tac o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) >>
          ntac 3 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
      SIMP_TAC bool_ss []) >>
  conj_tac
  >- (gen_tac >> conj_tac
      >- (match_mp_tac (SPEC_ALL interleaved_prologue_removes_memlocs) >>
          first_assum ACCEPT_TAC) >>
      Cases_on `compile_internal_prologue_args ce params (if has_rb then 1 else 0) st` >>
      PURE_REWRITE_TAC [pairTheory.FST] >>
      drule intCallPrologueShapeTheory.compile_internal_prologue_args_shape >>
      disch_then (ACCEPT_TAC o CONJUNCT1 o funpow 5 CONJUNCT2)) >>
  qx_gen_tac `reg` >> BETA_TAC >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  ho_match_mp_tac (full_beta write_step_nonwriting_bind) >>
  conj_tac >- MATCH_ACCEPT_TAC (no_write_or_invoke_emit_rule `RETPC_PARAM`) >>
  qx_gen_tac `pc` >> BETA_TAC >> PURE_REWRITE_TAC [comp_ignore_bind_def] >>
  ho_match_mp_tac (full_beta (Q.INST [
    `pre'` |-> `^write_base_invariant P first last func (^internal_tail_env ce (FST (reg:compile_env # num)) rb pc imm_opt) reserved`,
    `post'` |-> `\u. ^write_base_invariant P first last func (^internal_tail_env ce (FST (reg:compile_env # num)) rb pc imm_opt) reserved`]
    (INST_TYPE [alpha |-> ``:unit``] write_step_consequence))) >>
  conj_tac
  >- (rpt gen_tac >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
      match_mp_tac (full_beta (Q.INST [`has_rb` |-> `has_rb:bool`]
        write_root_invariant_install_prologue_return)) >>
      ntac 4 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
  conj_tac
  >- (mp_tac (full_beta (PURE_REWRITE_RULE [comp_ignore_bind_def]
        (Q.INST [`ce` |-> `^internal_tail_env ce (FST (reg:compile_env # num)) rb pc imm_opt`,
          `env` |-> `ce:compile_env`, `ret` |-> `rt`, `rpc` |-> `pc:operand`,
          `key` |-> `nk:num`] write_step_internal_function_tail))) >>
      impl_tac
      >- (ntac 4 (conj_tac >- first_assum ACCEPT_TAC) >>
          conj_tac >| [ALL_TAC, first_assum (ACCEPT_TAC o CONJUNCT2)] >>
          qpat_assum `?vars. FST reg = _` (qx_choose_then `vars` SUBST1_TAC) >>
          PURE_REWRITE_TAC [compileEnvTheory.compile_env_fupdcanon] >>
          first_assum (MATCH_ACCEPT_TAC o CONJUNCT1)) >>
      PURE_REWRITE_TAC [compileEnvTheory.compile_env_fupdcanon] >> DISCH_THEN ACCEPT_TAC) >>
  rpt gen_tac >> disch_then (CONJUNCTS_THEN2
    (funpow 3 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) ASSUME_TAC) >>
  qexists_tac `^internal_tail_env ce (FST (reg:compile_env # num)) rb pc imm_opt` >>
  BETA_TAC >> conj_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  first_assum ACCEPT_TAC
QED

Triviality runtime_internal_function_write_step:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\ fn_ptr_ok P func /\
  (!name opnd sz. FLOOKUP env.ce_vars name <> SOME (PtrVar opnd sz)) /\
  env.ce_imm_alloca = NONE /\
  (if has_ret_buf then ?off sz. env.ce_return_buf = SOME (MemLoc off sz)
   else env.ce_return_buf = NONE) /\
  (!name off sz. FLOOKUP env.ce_vars name = SOME (MemLoc off sz) ==> MEM name (MAP FST params)) /\
  ^writer_guards E R ret_buf_label /\
  ^writer_internal_guard E R env stmts ==>
  ^(inst [alpha |-> ``:unit``] write_base_step) P first last func ce reserved
    (compile_internal_function env params has_ret_buf nr key tr view F imm stmts ret)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 8 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  match_mp_tac (full_beta (INST_TYPE [alpha |-> ``:unit``] write_step_restore_some_env)) >>
  PURE_REWRITE_TAC [compile_internal_function_actions, AND_CLAUSES, COND_CLAUSES,
    fragFuelTheory.comp_bind_return] >> CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  ho_match_mp_tac (full_beta (Q.INST [
    `pre'` |-> `^write_base_invariant P first last func (ce with ce_imm_alloca := NONE) reserved`,
    `post'` |-> `\u issued st. ?out. ^write_base_invariant P first last func out reserved issued st`]
    (INST_TYPE [alpha |-> ``:unit``] write_step_consequence))) >>
  conj_tac >- MATCH_ACCEPT_TAC (GEN_ALL (full_beta write_root_invariant_erase_immutable_operand)) >>
  conj_tac
  >- (match_mp_tac (full_beta (Q.INST [
        `ghost` |-> `ce with ce_imm_alloca := NONE`, `ce` |-> `env:compile_env`,
        `has_rb` |-> `has_ret_buf:bool`, `nk` |-> `key:num`, `rt` |-> `ret:type option`,
        `E` |-> `E:compile_env -> bool`, `R` |-> `R:expr -> bool`]
        write_step_internal_after_fixed)) >>
      ntac 6 (conj_tac >- first_assum ACCEPT_TAC) >>
      conj_tac >- simp[compile_env_accfupds] >> conj_tac >> first_assum ACCEPT_TAC) >>
  SIMP_TAC bool_ss []
QED

Triviality built_unit_formal_domain:
  FLOOKUP (build_compile_env_unit mods src vis mut name args ret stmts tr).ce_vars formal =
    SOME loc ==>
  MEM formal (MAP FST args)
Proof
  simp[build_compile_env_unit_def, pairTheory.ELIM_UNCURRY] >>
  qmatch_goalsub_abbrev_tac `FST (allocate_args sft args 0 FEMPTY)` >>
  disch_tac >> CCONTR_TAC >>
  Cases_on `allocate_args sft args 0 FEMPTY` >> gvs[] >>
  drule_all allocate_args_FLOOKUP_other >> simp[]
QED

Triviality built_unit_without_ptrvars:
  FLOOKUP (build_compile_env_unit mods src vis mut nm args ret stmts tr).ce_vars name <>
    SOME (PtrVar opnd sz)
Proof
  disch_tac >>
  qpat_assum `FLOOKUP _ _ = _`
    (mp_tac o MATCH_MP (SPEC_ALL
      (CONJUNCT1 compileUnitPackageShapeTheory.build_compile_env_unit_static_locations))) >>
  simp[loweringShapePropsTheory.static_loc_def]
QED

Triviality internal_package_write_env:
  set_internal_package_target target (package_internal_fn_unit mods tr nkeys is_ctor cap sf) =
    (nm,env,params,has_ret_buf,nr,key,ut,view,ctor,imm,stmts,ret) ==>
  ctor = is_ctor /\
  (!name opnd sz. FLOOKUP env.ce_vars name <> SOME (PtrVar opnd sz)) /\
  env.ce_imm_alloca = NONE /\
  (if has_ret_buf then ?off sz. env.ce_return_buf = SOME (MemLoc off sz)
   else env.ce_return_buf = NONE) /\
  (!name off sz. FLOOKUP env.ce_vars name = SOME (MemLoc off sz) ==>
    MEM name (MAP FST params))
Proof
  PairCases_on `sf` >>
  simp[package_internal_fn_unit_def, set_internal_package_target_def,
    update_cenv_nonreentrant_def, MAP_ZIP, LENGTH_compute_pass_via_stack] >>
  disch_tac >> gvs[] >>
  ntac 2 (conj_tac >- simp[built_unit_without_ptrvars, build_compile_env_unit_def, pairTheory.UNCURRY]) >>
  conj_tac
  >- (simp[build_compile_env_unit_def, pairTheory.UNCURRY, allocate_internal_special_vars_def] >>
      CASE_TAC >> simp[]) >>
  rpt strip_tac >> drule built_unit_formal_domain >> simp[MAP_ZIP, LENGTH_compute_pass_via_stack]
QED

Triviality runtime_internal_cut_write_roots:
  compile_internal_function env params has_ret_buf nr key tr view F imm stmts ret entry = ((),after) /\
  fn_has_code entry after func /\
  (!inst. MEM inst (fn_insts func) ==> MEM inst (added_insts entry after)) /\
  ALL_DISTINCT (state_insts after) /\ ^unique_nonassign_definitions func /\ fn_ptr_ok P func /\
  (!name opnd sz. FLOOKUP env.ce_vars name <> SOME (PtrVar opnd sz)) /\
  env.ce_imm_alloca = NONE /\
  (if has_ret_buf then ?off sz. env.ce_return_buf = SOME (MemLoc off sz)
   else env.ce_return_buf = NONE) /\
  (!name off sz. FLOOKUP env.ce_vars name = SOME (MemLoc off sz) ==> MEM name (MAP FST params)) /\
  ^writer_guards E R ret_buf_label /\
  ^writer_internal_guard E R env stmts ==>
  ^guarded_function_write_roots P func ret_buf_label
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 11 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  match_mp_tac (full_beta (Q.INST [
    `ce` |-> `^empty_runtime_write_env`,
    `final_env` |-> `\u. ^empty_runtime_write_env`,
    `first` |-> `entry:compile_state`, `last` |-> `after:compile_state`,
    `action` |-> `compile_internal_function env params has_ret_buf nr key tr view F imm stmts ret`,
    `result` |-> `()`] (INST_TYPE [alpha |-> ``:unit``] packed_write_step_roots))) >>
  conj_tac
  >- (match_mp_tac (full_beta (Q.INST [
        `ce` |-> `^empty_runtime_write_env`,
        `reserved` |-> `\v:string inst:instruction. F`,
        `first` |-> `entry:compile_state`, `last` |-> `after:compile_state`,
        `E` |-> `E:compile_env -> bool`, `R` |-> `R:expr -> bool`]
        runtime_internal_function_write_step)) >>
      ntac 8 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
  ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
  simp[]
QED

Triviality packaged_internal_write_cut:
  compile_internal_fn_bodies packages start = ((),final) /\
  extract_context_with_internals entry_name packages final = SOME (ctx,data) /\
  EVERY (\p. internal_label_ok (FST p)) packages /\
  EVERY (\bb. ~internal_label_ok bb.bb_label) (all_blocks start) /\
  lowering_context_ok ctx /\ MEM func ctx.ctx_functions /\
  func.fn_name <> entry_name ==>
  ?ce params has_buf nr key tr view ctor ilen ss ret entry after prefix prior old.
    compile_internal_fn_bodies prefix start = ((),prior) /\
    new_block func.fn_name prior = (old,entry) /\
    MEM (func.fn_name,ce,params,has_buf,nr,key,tr,view,ctor,ilen,ss,ret) packages /\
    compile_internal_function ce params has_buf nr key tr view ctor ilen
      ss ret entry = ((),after) /\
    fn_has_code entry after func /\
    (!inst. MEM inst (fn_insts func) ==> MEM inst (added_insts entry after)) /\
    ALL_DISTINCT (state_insts after) /\
    fn_ptr_ok (\nm. set (ctx_ptr_param_list ctx nm)) func
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `ALL_DISTINCT (MAP FST (internal_fn_descriptors packages))` by
    (drule bodyFullShadowInternalCodeTheory.extract_context_internal_names >>
     `ALL_DISTINCT (MAP (\f. f.fn_name) ctx.ctx_functions)` by
       fs[lowering_context_ok_def, ctx_fn_names_def] >>
     strip_tac >> fs[]) >>
  `EVERY (\d. ~isPREFIX "@" (FST d) /\
      ~MEM (FST d) (MAP (\bb. bb.bb_label) (all_blocks start)))
      (internal_fn_descriptors packages)` by
    (PURE_REWRITE_TAC [bodyFullShadowInternalCodeTheory.internal_fn_descriptors_map,
       EVERY_MAP] >> PURE_REWRITE_TAC [EVERY_MEM] >> BETA_TAC >>
     qx_gen_tac `p` >> disch_tac >>
     qpat_assum `EVERY (\p. internal_label_ok (FST p)) packages`
       (mp_tac o Q.SPEC `p` o REWRITE_RULE [EVERY_MEM]) >>
     PairCases_on `p` >> PURE_REWRITE_TAC [pairTheory.UNCURRY, pairTheory.FST] >>
     impl_tac >- first_assum ACCEPT_TAC >>
     strip_tac >> conj_tac
     >- (Cases_on `p0` >> fs[internal_label_ok_def]) >>
     fs[EVERY_MEM, MEM_MAP] >> metis_tac[]) >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) func.fn_blocks)` by
    (fs[lowering_context_ok_def, EVERY_MEM] >> metis_tac[fn_labels_def]) >>
  drule_all extract_internal_instruction_cut_with_prefix >>
  disch_then (qx_choosel_then [`ce`,`params`,`has_buf`,`nr`,`key`,`tr`,`view`,
    `ctor`,`ilen`,`ss`,`ret`,`entry`,`after`,`bb`,`prefix`,`prior`,`old`] strip_assume_tac) >>
  qexistsl_tac [`ce`,`params`,`has_buf`,`nr`,`key`,`tr`,`view`,
    `ctor`,`ilen`,`ss`,`ret`,`entry`,`after`,`prefix`,`prior`,`old`] >>
  ntac 5 (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >- simp[] >>
  conj_tac
  >- (`ctx_inst_ids_distinct ctx` by fs[lowering_context_ok_static_integrity] >>
      `ALL_DISTINCT (state_insts final)` by
        (qpat_assum `extract_context_with_internals _ _ _ = _`
           (fn eq => qpat_assum `ctx_inst_ids_distinct ctx`
             (ACCEPT_TAC o MATCH_MP extracted_state_instructions_distinct o CONJ eq))) >>
      drule state_insts_cs_extends >> strip_tac >> fs[ALL_DISTINCT_APPEND]) >>
  `ptr_ok_check ctx` by fs[lowering_context_ok_def] >>
  drule ptr_ok_check_sound >> PURE_REWRITE_TAC [EVERY_MEM] >> BETA_TAC >>
  disch_then (qspec_then `func` mp_tac) >> simp[]
QED

Triviality internal_member_write_env:
  MEM (nm,env,params,has_ret_buf,nr,key,ut,view,ctor,imm,stmts,ret)
    (MAP (set_internal_package_target target o
          package_internal_fn_unit mods tr nkeys is_ctor cap) sources) ==>
  ctor = is_ctor /\
  (!name opnd sz. FLOOKUP env.ce_vars name <> SOME (PtrVar opnd sz)) /\
  env.ce_imm_alloca = NONE /\
  (if has_ret_buf then ?off sz. env.ce_return_buf = SOME (MemLoc off sz)
   else env.ce_return_buf = NONE) /\
  (!name off sz. FLOOKUP env.ce_vars name = SOME (MemLoc off sz) ==>
    MEM name (MAP FST params))
Proof
  PURE_REWRITE_TAC [MEM_MAP, combinTheory.o_DEF] >> BETA_TAC >>
  strip_tac >>
  qpat_assum `(_,_,_,_,_,_,_,_,_,_,_,_) =
      set_internal_package_target _ (package_internal_fn_unit _ _ _ _ _ _)`
    (ACCEPT_TAC o PURE_REWRITE_RULE [MEM_MAP] o MATCH_MP internal_package_write_env o SYM)
QED

Triviality runtime_internal_roots_from_package:
  MEM (func.fn_name,env,params,has_ret_buf,nr,key,ut,view,ctor,imm,stmts,ret)
    (MAP (set_internal_package_target target o
          package_internal_fn_unit mods tr nkeys F 0) sources) /\
  compile_internal_function env params has_ret_buf nr key ut view ctor imm stmts ret entry =
    ((),after) /\
  fn_has_code entry after func /\
  (!inst. MEM inst (fn_insts func) ==> MEM inst (added_insts entry after)) /\
  ALL_DISTINCT (state_insts after) /\
  fn_ptr_ok (\nm. set (ctx_ptr_param_list ctx nm)) func /\
  ^unique_nonassign_definitions func /\
  ^writer_guards E R ret_buf_label /\
  ^writer_internal_guard E R env stmts ==>
  ^guarded_function_write_roots (\nm. set (ctx_ptr_param_list ctx nm)) func ret_buf_label
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 8 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  drule internal_member_write_env >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `compile_internal_function env params has_ret_buf nr key ut view F imm stmts ret entry =
    ((),after)` by fs[] >>
  match_mp_tac (full_beta (Q.INST [
    `P` |-> `\nm. set (ctx_ptr_param_list ctx nm)`,
    `entry` |-> `entry:compile_state`, `after` |-> `after:compile_state`,
    `env` |-> `env:compile_env`, `params` |-> `params:(string # bool) list`,
    `has_ret_buf` |-> `has_ret_buf:bool`, `nr` |-> `nr:bool`,
    `key` |-> `key:num`, `tr` |-> `ut:bool`, `view` |-> `view:bool`,
    `imm` |-> `imm:num`, `stmts` |-> `stmts:stmt list`, `ret` |-> `ret:type option`,
    `E` |-> `E:compile_env -> bool`, `R` |-> `R:expr -> bool`]
    runtime_internal_cut_write_roots)) >>
  ntac 11 (conj_tac >- first_assum ACCEPT_TAC) >>
  first_assum ACCEPT_TAC
QED

val writer_internal_package_guard = ``\E R (pack:
    string # compile_env # (string # bool) list # bool # bool # num #
    bool # bool # bool # num # stmt list # type option).
  case pack of (label,ce,params,has_buf,nr,key,tr,view,mode,ilen,ss,rt) =>
    ^writer_internal_guard E R ce ss``;

Triviality runtime_internal_roots_from_cut:
  compile_internal_fn_bodies
    (MAP (set_internal_package_target target o
          package_internal_fn_unit mods tr nkeys F 0)
        (sources:(num option # function_mutability # bool # bool # string #
                  (string # type) list # expr list # type # stmt list) list)) start = ((),final) /\
  extract_context_with_internals "__entry"
    (MAP (set_internal_package_target target o
          package_internal_fn_unit mods tr nkeys F 0) sources) final = SOME (ctx,data) /\
  EVERY (\bb. ~internal_label_ok bb.bb_label) (all_blocks start) /\
  lowering_context_ok ctx /\ MEM func ctx.ctx_functions /\
  func.fn_name <> "__entry" /\ ^unique_nonassign_definitions func /\
  ^writer_guards E R ret_buf_label /\
  EVERY (^writer_internal_package_guard E R)
    (MAP (set_internal_package_target target o package_internal_fn_unit mods tr nkeys F 0) sources) ==>
  ^guarded_function_write_roots (\nm. set (ctx_ptr_param_list ctx nm)) func ret_buf_label
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 8 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  drule_at (Pat `compile_internal_fn_bodies _ _ = _`)
    (Q.INST [`entry_name` |-> `"__entry"`] packaged_internal_write_cut) >>
  disch_then (qspecl_then [`func`, `data`, `ctx`] mp_tac) >>
  impl_tac
  >- (conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >- MATCH_ACCEPT_TAC unit_internal_packages_have_labels >>
      rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  qmatch_asmsub_rename_tac `compile_internal_function ce params has_buf nr key uses_trans view
    ctor ilen ss ret entry = ((),after)` >>
  mp_tac (full_beta (Q.INST [`ctx` |-> `ctx:venom_context`,
    `env` |-> `ce:compile_env`, `params` |-> `params:(string # bool) list`,
    `has_ret_buf` |-> `has_buf:bool`, `nr` |-> `nr:bool`, `key` |-> `key:num`,
    `ut` |-> `uses_trans:bool`, `view` |-> `view:bool`, `ctor` |-> `ctor:bool`,
    `imm` |-> `ilen:num`, `stmts` |-> `ss:stmt list`, `ret` |-> `ret:type option`,
    `entry` |-> `entry:compile_state`, `after` |-> `after:compile_state`,
    `E` |-> `E:compile_env -> bool`, `R` |-> `R:expr -> bool`,
    `ret_buf_label` |-> `ret_buf_label:string -> bool`,
    `sources` |-> `sources:(num option # function_mutability # bool # bool # string #
                 (string # type) list # expr list # type # stmt list) list`]
    (INST_TYPE [alpha |-> ``:expr list``] runtime_internal_roots_from_package))) >>
  impl_tac >| [ALL_TAC, DISCH_THEN ACCEPT_TAC] >>
  ntac 8 (conj_tac >- first_assum ACCEPT_TAC) >>
  qpat_assum `EVERY _ (MAP _ sources)` (fn th =>
    mp_tac (Q.SPEC `(func.fn_name,ce,params,has_buf,nr,key,uses_trans,view,ctor,ilen,ss,ret)`
      (PURE_REWRITE_RULE [EVERY_MEM] th))) >>
  ASM_SIMP_TAC (srw_ss()) []
QED

Triviality extracted_named_entry_is_head:
  extract_context_with_internals entry packages final = SOME (ctx,data) /\
  lowering_context_ok ctx /\ MEM func ctx.ctx_functions /\ func.fn_name = entry ==>
  func = HD ctx.ctx_functions
Proof
  strip_tac >> drule bodyFullShadowInternalCodeTheory.extract_context_internal_names >>
  Cases_on `ctx.ctx_functions` >> fs[lowering_context_ok_def, ctx_fn_names_def] >>
  metis_tac[MEM_MAP]
QED

val lowering_deploy_write_single_root_statement = ``
  lower_vyper_deploy_unit tops rpolicy runtime_bc = SOME unit /\
  lowering_context_ok unit.cu_context ==>
  EVERY (\func. EVERY (\inst. !ops. mem_write_ops inst = SOME ops ==>
           inline_ptr_single_root
             (\nm. set (ctx_ptr_param_list unit.cu_context nm))
             func ops.iao_ofst)
         (fn_insts func))
        unit.cu_context.ctx_functions``;

Triviality fixed_region_instruction:
  compile_fixed_region_with_id sz st = ((aid,buf),next) ==>
  ?v decl. buf.buf_operand = Var v /\ decl = mk_inst aid ASSIGN [Lit 0w] [v] /\
    ci_mono st next /\ added_insts st next = [decl]
Proof
  simp[compile_fixed_region_with_id_def, fresh_id_def, fresh_var_def,
       emit_def, comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  strip_tac >> gvs[] >>
  simp[ci_mono_def, cs_extends_def, added_insts_def, state_insts_def,
    all_blocks_def, FLAT_APPEND, APPEND_ASSOC] >>
  PURE_REWRITE_TAC [GSYM LENGTH_APPEND, APPEND_ASSOC, rich_listTheory.DROP_LENGTH_APPEND] >> REFL_TAC
QED

Triviality issue_initial_fixed_region:
  ^write_root_invariant P first last func ce issued (\v i. F) st /\
  compile_fixed_region_with_id sz st = ((aid,buf),next) /\
  ci_mono next last /\ ALL_DISTINCT (state_insts last) /\
  EVERY (\i. ~is_pointer_preserving_op i.inst_opcode) (added_insts first st) /\
  (!v. buf.buf_operand = Var v ==>
       !i. MEM i (fn_insts func) /\ MEM v i.inst_outputs ==>
           i = mk_inst aid ASSIGN [Lit 0w] [v]) ==>
  ?v. buf.buf_operand = Var v /\
    ^write_root_invariant P first last func (ce with ce_imm_alloca := SOME (Var v))
       (v INSERT issued) (\v i. F) next
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 5 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  drule fixed_region_instruction >>
  disch_then (qx_choosel_then [`v`,`decl`] strip_assume_tac) >>
  qpat_assum `!x. buf.buf_operand = Var x ==> _`
    (qspec_then `v` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (assume_tac o PURE_REWRITE_RULE
    [GSYM (ASSUME ``decl = mk_inst aid ASSIGN [Lit 0w] [v]``)]) >>
  `v NOTIN fn_pv P func` by
    (match_mp_tac (Q.INST [`inst` |-> `decl`] scalar_output) >>
     simp[mk_inst_def]) >>
  mp_tac (full_beta (Q.INST [`before_emit` |-> `st`, `after_emit` |-> `next`,
    `reserved` |-> `\v:string i:instruction. F`] write_root_invariant_append_nonwrites)) >>
  impl_tac >- (ntac 3 (conj_tac >- first_assum ACCEPT_TAC) >>
    simp[mk_inst_def, mem_write_ops_def]) >>
  disch_then (funpow 3 (CONJUNCTS_THEN2 ASSUME_TAC) STRIP_ASSUME_TAC) >>
  `ci_mono first st` by (qpat_assum `ci_mono first st /\ _` (ACCEPT_TAC o CONJUNCT1)) >>
  `added_insts first next = added_insts first st ++ [decl]` by
    (mp_tac (Q.INST [`a` |-> `first`, `b` |-> `st`, `c` |-> `next`] added_insts_append) >>
     impl_tac >- (fs[ci_mono_def]) >>
     simp_tac (srw_ss()) [ASSUME ``added_insts st next = [decl]``]) >>
  `MEM decl (added_insts first next)` by
    simp_tac (srw_ss()) [ASSUME ``added_insts first next = added_insts first st ++ [decl]``] >>
  `~MEM decl (added_insts next last)` by
    (match_mp_tac (Q.INST [`first` |-> `first`] added_insts_before_not_after) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `!i. MEM i (added_insts first next) /\ i <> decl ==>
      ~is_pointer_preserving_op i.inst_opcode` by
    (qpat_assum `EVERY _ (added_insts first st)` mp_tac >>
     simp_tac (srw_ss()) [EVERY_MEM,
       ASSUME ``added_insts first next = added_insts first st ++ [decl]``] >>
     metis_tac[]) >>
  `v NOTIN issued` by
    (qpat_assum `ci_mono first st /\ _` (strip_assume_tac o full_beta) >>
     strip_tac >>
     qpat_assum `!x. x IN issued ==> _` (qspec_then `v` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (CONJUNCTS_THEN2 kall_tac (CONJUNCTS_THEN2 STRIP_ASSUME_TAC kall_tac)) >>
     qmatch_asmsub_rename_tac `inst_output prev = SOME v` >>
     `MEM prev (fn_insts func) /\ MEM v prev.inst_outputs` by
       (conj_tac >- metis_tac[] >> qpat_assum `inst_output prev = SOME v` mp_tac >>
        simp_tac (srw_ss()) [inst_output_def, AllCaseEqs()] >> simp_tac (srw_ss()) []) >>
     `prev = decl` by metis_tac[] >>
     `~MEM decl (added_insts first st)` by
       (spose_not_then assume_tac >>
        mp_tac (Q.INST [`first` |-> `first`, `st` |-> `st`, `last` |-> `last`,
          `i` |-> `decl`] added_insts_before_not_after) >>
        impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
        `MEM decl (added_insts st last)` by
          (mp_tac (Q.INST [`a` |-> `st`, `b` |-> `next`, `c` |-> `last`] added_insts_append) >>
           impl_tac
           >- (conj_tac >>
               FIRST [qpat_assum `ci_mono st next` (ACCEPT_TAC o cj 1 o REWRITE_RULE [ci_mono_def]),
                 qpat_assum `ci_mono next last` (ACCEPT_TAC o cj 1 o REWRITE_RULE [ci_mono_def])]) >>
           disch_then SUBST1_TAC >>
           simp_tac (srw_ss()) [ASSUME ``added_insts st next = [decl]``]) >>
        disch_then match_mp_tac >> first_assum ACCEPT_TAC) >>
     qpat_assum `~MEM decl (added_insts first st)` match_mp_tac >>
     qpat_assum `MEM prev (added_insts first st)`
       (ACCEPT_TAC o SUBS [ASSUME ``(prev:instruction) = decl``])) >>
  qexists_tac `v` >> conj_tac >- first_assum ACCEPT_TAC >>
  ntac 3 (conj_tac >- first_assum ACCEPT_TAC) >>
  qexists_tac `v INSERT fixed` >>
  simp_tac (srw_ss()) [IN_INSERT, no_origin_iff_absent] >>
  conj_tac >- (simp_tac (srw_ss()) [SUBSET_DEF] >>
    qpat_assum `fixed SUBSET issued` (mp_tac o REWRITE_RULE [SUBSET_DEF]) >> metis_tac[]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac
  >- (qx_gen_tac `old` >> disch_then (DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC)
      >- (conj_tac >- (simp_tac (srw_ss()) [] >> first_assum ACCEPT_TAC) >>
          conj_tac >- (qexists_tac `decl` >> conj_tac >- first_assum ACCEPT_TAC >>
            qpat_assum `decl = mk_inst _ _ _ _` SUBST1_TAC >>
            simp_tac (srw_ss()) [mk_inst_def, inst_output_def]) >>
          rpt gen_tac >> strip_tac >>
          `inst = decl` by metis_tac[] >>
          pop_assum SUBST1_TAC >>
          conj_tac >- (qpat_assum `decl = mk_inst _ _ _ _` SUBST1_TAC >>
            simp_tac (srw_ss()) [mk_inst_def, inst_output_def]) >>
          conj_tac >- first_assum ACCEPT_TAC >>
          SIMP_TAC (srw_ss()) [] >> DISJ1_TAC >> qexistsl_tac [`sz`,`st`,`next`,`aid`,`buf`] >>
          simp_tac (srw_ss()) [ASSUME ``added_insts st next = [decl]``] >>
          rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, MATCH_ACCEPT_TAC ci_mono_refl]) >>
      `old <> v` by metis_tac[] >>
      qpat_assum `!x. x IN issued ==> _` (qspec_then `old` mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      PURE_REWRITE_TAC [no_origin_iff_absent] >>
      disch_then (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) >>
      conj_tac >- (qpat_assum `_ IN fn_pv P func /\ _ \/ _` mp_tac >>
        SIMP_TAC (srw_ss()) [ASSUME ``(old:string) <> v``]) >>
      conj_tac >- first_assum ACCEPT_TAC >>
      gen_tac >> strip_tac >>
      qpat_assum `!inst. MEM inst (fn_insts func) /\ MEM old inst.inst_outputs ==> _`
        (qspec_then `inst` mp_tac) >>
      impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
      PURE_REWRITE_TAC [OR_CLAUSES] >>
      disch_then (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) >>
      conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >- first_assum ACCEPT_TAC >>
      `inst <> decl` by
        (disch_then SUBST_ALL_TAC >>
         qpat_assum `MEM old decl.inst_outputs` mp_tac >>
         qpat_assum `decl = mk_inst _ _ _ _` SUBST1_TAC >>
         simp_tac (srw_ss()) [mk_inst_def, ASSUME ``(old:string) <> v``]) >>
      `~is_pointer_preserving_op inst.inst_opcode` by metis_tac[] >>
      `inst.inst_opcode <> ASSIGN /\ inst.inst_opcode <> ADD /\ inst.inst_opcode <> SUB` by
        (qpat_assum `~is_pointer_preserving_op inst.inst_opcode` mp_tac >>
         Cases_on `inst.inst_opcode` >> simp_tac (srw_ss()) [is_pointer_preserving_op_def]) >>
      pop_assum (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
      qpat_x_assum `if old IN fixed then _ else _` mp_tac >>
      Cases_on `old IN fixed` >>
      PURE_ASM_REWRITE_TAC [COND_CLAUSES, OR_CLAUSES, AND_CLAUSES, NOT_CLAUSES] >>
      simp_tac (srw_ss()) []) >>
  conj_tac
  >- (rpt gen_tac >> CCONTR_TAC >>
      qpat_x_assum `~(_ \/ _ \/ _)` (strip_assume_tac o SIMP_RULE bool_ss [DE_MORGAN_THM]) >>
      Cases_on `v' = v`
      >- (pop_assum SUBST_ALL_TAC >>
          `MEM inst (fn_insts func)` by
            (match_mp_tac (Q.INST [`sa` |-> `next`,`sb` |-> `last`] added_insts_function_member) >>
             conj_tac >- metis_tac[fn_has_code_split, ci_mono_def] >>
             conj_tac >- metis_tac[fn_has_code_split, ci_mono_def] >>
             first_assum ACCEPT_TAC) >>
          `inst = decl` by metis_tac[] >> metis_tac[]) >>
      qpat_assum `!x i. x IN issued /\ MEM i (added_insts next last) /\ _ ==> F`
        (qspecl_then [`v'`,`inst`] mp_tac) >>
      metis_tac[]) >>
  conj_tac
  >- (map_every qx_gen_tac [`name`, `opnd`, `loc_sz`] >>
      qpat_assum `!n opnd sz. FLOOKUP ce.ce_vars n = SOME (PtrVar opnd sz) ==> _`
        (qspecl_then [`name`,`opnd`,`loc_sz`] mp_tac) >>
      Cases_on `opnd` >> simp_tac (srw_ss()) [no_origin_iff_absent] >> metis_tac[]) >>
  conj_tac
  >- (gen_tac >>
      qpat_assum `!loc. ce.ce_return_buf = SOME loc ==> _` (qspec_then `loc` mp_tac) >>
      simp_tac (srw_ss()) [no_origin_iff_absent] >> metis_tac[]) >>
  rpt gen_tac >>
  qpat_assum `!i ops x. MEM i (added_insts first next) /\ _ ==> _`
    (qspecl_then [`inst`,`ops`,`v'`] mp_tac) >> metis_tac[]
QED

Triviality fcg_dfs_immutable_reservation:
  !ctx todo seen graph.
    fcg_dfs (install_immutable_reservation cap ctx) todo seen graph =
    fcg_dfs ctx todo seen graph
Proof
  ho_match_mp_tac fcgDefsTheory.fcg_dfs_ind >>
  rpt strip_tac >> PURE_ONCE_REWRITE_TAC [fcgDefsTheory.fcg_dfs_def] >>
  fs[fcgDefsTheory.fcg_visit_def, install_immutable_reservation_def, LET_THM] >>
  BasicProvers.EVERY_CASE_TAC >> fs[]
QED

Theorem reserve_immutables_ptr_params:
  ctx_ptr_param_list (install_immutable_reservation cap ctx) = ctx_ptr_param_list ctx
Proof
  simp[FUN_EQ_THM, install_immutable_reservation_def, ctx_ptr_param_list_def]
QED

Theorem reserve_immutables_write_context:
  lowering_context_ok (install_immutable_reservation cap ctx) = lowering_context_ok ctx
Proof
  PURE_REWRITE_TAC [lowering_context_ok_def, ptr_ok_check_def, reserve_immutables_ptr_params,
    fcgDefsTheory.fcg_analyze_def, fcgDefsTheory.reachable_fcg_acyclic_def] >>
  Cases_on `ctx.ctx_entry` >>
  simp[fcg_dfs_immutable_reservation, install_immutable_reservation_def, ctx_fn_names_def,
    wf_invoke_targets_check_def, forced_alloc_inputs_check_def, ctx_inst_ids_distinct_def,
    unit_alloca_budget_def]
QED

val constructor_body_suffix = ``\registered nr key tr view ctor_stmts runtime_sz imm_sz imm_alloca.
  do (if nr then compile_nonreentrant_lock key tr view else return ());
     exit_lbl <- fresh_label "ctor_exit";
     compile_stmts (registered with ce_ctor_exit_label := SOME exit_lbl) NoLoop NoneT ctor_stmts;
     cs <- comp_get;
     (if block_is_terminated cs then return () else emit_inst JMP [Label exit_lbl] []);
     new_block exit_lbl;
     (if nr then compile_nonreentrant_unlock key tr view else return ());
     compile_constructor_epilogue runtime_sz imm_sz imm_alloca
  od``;

Triviality write_step_constructor_body_suffix:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  fn_ptr_ok P func /\ ce.ce_alloca_locals /\
  ^writer_guards E R ret_buf_label /\
  (!exit. E (ce with ce_ctor_exit_label := SOME exit)) /\
  ~supported_stmts_expr_exists R ctor_stmts ==>
  ^(inst [alpha |-> ``:unit``] write_base_step) P first last func ce reserved
    (^constructor_body_suffix ce nr key tr view ctor_stmts runtime_sz imm_sz imm_alloca)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 6 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  PURE_REWRITE_TAC [comp_ignore_bind_def] >>
  write_base_bind_tac ``:unit`` >> conj_tac
  >- (match_mp_tac (full_beta write_base_nonwriting) >> MATCH_ACCEPT_TAC (full_beta no_write_nonreentrant_entry)) >>
  gen_tac >> BETA_TAC >>
  write_bind_tac ``:string`` `\lbl. ^write_base_invariant P first last func ce reserved` >> conj_tac
  >- (match_mp_tac (full_beta write_base_nonwriting) >> prove_nonwrite_tac) >>
  qx_gen_tac `exit_lbl` >> BETA_TAC >>
  write_base_bind_tac ``:unit`` >> conj_tac
  >- (ho_match_mp_tac (full_beta (Q.INST [
       `pre` |-> `^write_base_invariant P first last func ce reserved`,
       `post` |-> `\u. ^write_base_invariant P first last func ce reserved`,
       `pre'` |-> `^write_base_invariant P first last func (ce with ce_ctor_exit_label := SOME exit_lbl) reserved`,
       `post'` |-> `\u. ^write_base_invariant P first last func (ce with ce_ctor_exit_label := SOME exit_lbl) reserved`]
       (INST_TYPE [alpha |-> ``:unit``] write_step_consequence))) >>
      conj_tac >- (PURE_REWRITE_TAC [compile_env_accfupds] >>
          rpt gen_tac >> disch_tac >> first_assum ACCEPT_TAC) >>
      conj_tac
      >- (match_mp_tac (full_beta write_step_compile_stmts) >>
          ntac 3 (conj_tac >- first_assum ACCEPT_TAC) >>
          conj_tac >- simp[] >>
          conj_tac >- first_assum ACCEPT_TAC >>
          conj_tac >- first_assum MATCH_ACCEPT_TAC >> first_assum ACCEPT_TAC) >>
      PURE_REWRITE_TAC [compile_env_accfupds] >>
      rpt gen_tac >> disch_tac >> first_assum ACCEPT_TAC) >>
  gen_tac >> BETA_TAC >>
  write_bind_tac ``:compile_state`` `\state. ^write_base_invariant P first last func ce reserved` >> conj_tac
  >- (match_mp_tac (full_beta write_base_nonwriting) >> MATCH_ACCEPT_TAC (full_beta no_write_get)) >>
  gen_tac >> BETA_TAC >>
  write_base_bind_tac ``:unit`` >> conj_tac
  >- (match_mp_tac (full_beta write_base_nonwriting) >> IF_CASES_TAC >|
      [simp[comp_return_def, ci_mono_refl, added_insts_def],
       match_mp_tac (full_beta (cj 1 no_write_or_invoke_loop_primitives)) >>
       simp[mk_inst_def, mem_write_ops_def]]) >>
  gen_tac >> BETA_TAC >>
  write_base_bind_tac ``:string`` >> conj_tac
  >- (match_mp_tac (full_beta write_base_nonwriting) >>
      MATCH_ACCEPT_TAC (full_beta (cj 4 no_write_or_invoke_loop_primitives))) >>
  gen_tac >> BETA_TAC >>
  write_base_bind_tac ``:unit`` >> conj_tac
  >- (match_mp_tac (full_beta write_base_nonwriting) >> MATCH_ACCEPT_TAC (full_beta no_write_external_return_unlock)) >>
  gen_tac >> BETA_TAC >>
  match_mp_tac (full_beta write_step_deploy_epilogue) >>
  conj_tac >> first_assum ACCEPT_TAC
QED

val writer_ctor_guard = ``\E R ce args data_sz ss.
  (!imm st exit.
    E ((FST (compile_register_constructor_args
       (ce with ce_imm_alloca := imm) args 0 data_sz st)) with ce_ctor_exit_label := SOME exit)) /\
  ~supported_stmts_expr_exists R ss``;

Triviality write_step_constructor_after_fixed_base:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  fn_ptr_ok P func /\ ce.ce_alloca_locals /\
  ^writer_guards E R ret_buf_label /\
  ^writer_ctor_guard E R ce args data_size ctor_stmts ==>
  ^(inst [alpha |-> ``:unit``] write_base_step) P first last func ce reserved
    (do registered <- compile_register_constructor_args ce args 0 data_size;
        ^constructor_body_suffix registered nr key tr view ctor_stmts runtime_sz imm_sz imm_alloca
     od)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 5 (CONJUNCTS_THEN2 ASSUME_TAC)
    (CONJUNCTS_THEN ASSUME_TAC)) >>
  match_mp_tac (full_beta (INST_TYPE [alpha |-> ``:unit``] write_step_restore_some_env)) >>
  ho_match_mp_tac (full_beta (Q.INST [
    `fact` |-> `\registered:compile_env. registered.ce_alloca_locals /\
      (!exit. E (registered with ce_ctor_exit_label := SOME exit))`,
    `post` |-> `\out. ^write_base_invariant P first last func out reserved`]
    (INST_TYPE [alpha |-> ``:compile_env``, beta |-> ``:unit``] write_step_bind_when))) >>
  conj_tac
  >- (mp_tac (full_beta write_step_register_constructor_args) >>
      impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then (MATCH_ACCEPT_TAC o SPEC_ALL)) >>
  conj_tac
  >- (gen_tac >> BETA_TAC >> conj_tac >- simp[register_args_keep_alloca_locals] >>
      `ce with ce_imm_alloca := ce.ce_imm_alloca = ce` by
        simp[compile_env_component_equality] >>
      qpat_assum `ce with ce_imm_alloca := ce.ce_imm_alloca = ce`
        (fn eq => qpat_assum `!imm st exit. E _`
          (MATCH_ACCEPT_TAC o SPEC_ALL o PURE_REWRITE_RULE [eq] o
           Q.SPEC `ce.ce_imm_alloca`))) >>
  qx_gen_tac `registered` >> BETA_TAC >>
  disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  ho_match_mp_tac (full_beta (Q.INST [
    `post'` |-> `\u. ^write_base_invariant P first last func registered reserved`,
    `pre'` |-> `^write_base_invariant P first last func registered reserved`]
    (INST_TYPE [alpha |-> ``:unit``] write_step_consequence))) >>
  conj_tac >- SIMP_TAC bool_ss [] >>
  conj_tac
  >- (match_mp_tac (full_beta write_step_constructor_body_suffix) >>
      ntac 6 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
  gen_tac >> rpt gen_tac >> disch_tac >> qexists_tac `registered` >> first_assum ACCEPT_TAC
QED

Triviality simple_deploy_run_write_roots:
  run_deploy_lowering F rp bc cap args data_sz [] ce stmts pay nr key tr
    "__deploy" = SOME unit /\
  (!fn. MEM fn unit.cu_context.ctx_functions ==> ^unique_nonassign_definitions fn) ==>
  EVERY (\func. ^guarded_function_write_roots (\nm. set (ctx_ptr_param_list unit.cu_context nm)) func ret_buf_label)
    unit.cu_context.ctx_functions
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) >>
  `(\u:unit. comp_return ()) = comp_return` by simp[FUN_EQ_THM, oneTheory.one] >>
  Cases_on `compile_simple_deploy (LENGTH bc) cap (initial_compile_state "__deploy")` >>
  rename1 `compile_simple_deploy _ _ _ = (u,final)` >> Cases_on `u` >>
  ASM_SIMP_TAC (srw_ss()) [run_deploy_lowering_def, moduleLoweringTheory.compile_generate_deploy_def,
    COND_CLAUSES, comp_ignore_bind_def, exprSimAccountsTheory.comp_bind_comp_return,
    LET_THM, pairTheory.UNCURRY, AllCaseEqs()] >>
  rpt strip_tac >>
  qpat_x_assum `v = (ctx,data)` SUBST_ALL_TAC >>
  qmatch_asmsub_rename_tac `extract_context_with_internals "__deploy" [] final = SOME (raw,data)` >>
  `?entry_fn. raw.ctx_functions = [entry_fn]` by
    (drule bodyFullShadowInternalCodeTheory.extract_context_internal_names >>
     simp[bodyFullShadowInternalCodeTheory.internal_fn_descriptors_map] >>
     Cases_on `raw.ctx_functions` >> simp[] >> Cases_on `t` >> simp[]) >>
  qpat_x_assum `_ = unit` (SUBST_ALL_TAC o SYM) >>
  `lowering_context_ok raw` by fs[reserve_immutables_write_context] >>
  SIMP_TAC (srw_ss()) [reserve_immutables_ptr_params] >>
  `(install_immutable_reservation cap raw).ctx_functions = raw.ctx_functions` by
    simp[install_immutable_reservation_def] >>
  ASM_REWRITE_TAC [EVERY_DEF] >> CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  rename1 `raw.ctx_functions = [func]` >>
  mp_tac (Q.INST [`first` |-> `initial_compile_state "__deploy"`,
    `entry` |-> `final:compile_state`, `label` |-> `"__deploy"`, `packages` |-> `[]`,
    `ctx` |-> `raw:venom_context`] packaged_entry_write_cut) >>
  ASM_REWRITE_TAC [moduleLoweringTheory.compile_internal_fn_bodies_def, comp_return_def,
    initial_compile_state_insts, NOT_CLAUSES, IMP_CLAUSES, HD, CONS_11] >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  match_mp_tac (full_beta (Q.INST [
    `ce` |-> `^empty_runtime_write_env`, `final_env` |-> `\u. ^empty_runtime_write_env`,
    `P` |-> `\nm. set (ctx_ptr_param_list raw nm)`,
    `first` |-> `initial_compile_state "__deploy"`, `last` |-> `final:compile_state`,
    `action` |-> `compile_simple_deploy (LENGTH (bc:byte list)) cap`, `result` |-> `()`]
    (INST_TYPE [alpha |-> ``:unit``] packed_write_step_roots))) >>
  conj_tac
  >- (match_mp_tac (full_beta (Q.INST [
        `P` |-> `\nm. set (ctx_ptr_param_list raw nm)`, `ce` |-> `^empty_runtime_write_env`,
        `first` |-> `initial_compile_state "__deploy"`, `last` |-> `final:compile_state`,
        `reserved` |-> `\v:string inst:instruction. F`] write_step_simple_deploy)) >>
      conj_tac >- first_assum ACCEPT_TAC >>
      qpat_assum `!fn. _ ==> _` (qspec_then `func` mp_tac) >>
      simp[install_immutable_reservation_def]) >>
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  fs[empty_runtime_write_env_fields, oneTheory.one]
QED

Triviality constructor_payable_check_prefix:
  EVERY (\i. ~is_pointer_preserving_op i.inst_opcode)
    (added_insts s (SND ((if ~pay then do
      cv <- emit_op CALLVALUE []; nv <- emit_op ISZERO [cv]; emit_void ASSERT [nv] od
      else return ()) s)))
Proof
  Cases_on `pay` >> simp[added_insts_return_every, comp_bind_def] >>
  Cases_on `emit_op CALLVALUE [] s` >> rename1 `emit_op CALLVALUE [] s = (cv,s1)` >>
  Cases_on `emit_op ISZERO [cv] s1` >> rename1 `emit_op ISZERO [cv] s1 = (nv,s2)` >>
  Cases_on `emit_void ASSERT [nv] s2` >> rename1 `emit_void ASSERT [nv] s2 = (u,s3)` >>
  simp[] >>
  qpat_assum `emit_op CALLVALUE _ _ = _` (strip_assume_tac o MATCH_MP added_insts_emit_op) >>
  qpat_assum `emit_op ISZERO _ _ = _` (strip_assume_tac o MATCH_MP added_insts_emit_op) >>
  qpat_assum `emit_void ASSERT _ _ = _` (strip_assume_tac o MATCH_MP added_insts_emit_void) >>
  `cs_extends s s1 /\ cs_extends s1 s2 /\ cs_extends s s2 /\ cs_extends s2 s3` by
    (fs[ci_mono_def] >> metis_tac[cs_extends_trans]) >>
  `added_insts s s2 = added_insts s s1 ++ added_insts s1 s2` by
    (match_mp_tac added_insts_append >> simp[]) >>
  `added_insts s s3 = added_insts s s2 ++ added_insts s2 s3` by
    (match_mp_tac added_insts_append >> simp[]) >>
  fs[mk_inst_def, is_pointer_preserving_op_def]
QED

val constructor_entry_actions = rhs (concl compile_deploy_entry_actions);
val constructor_payable_check = rand (rator constructor_entry_actions);
val constructor_entry_tail = rand (rand constructor_entry_actions);

Triviality constructor_entry_tail_steps:
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  fn_ptr_ok P func /\ ce.ce_alloca_locals /\
  ^writer_guards E R ret_buf_label /\
  ^writer_ctor_guard E R ce args data_sz stmts ==>
  ^(inst [alpha |-> ``:unit``] write_base_step) P first last func
    (ce with ce_imm_alloca := if cap > 0 then SOME imm else NONE) reserved
    (^constructor_entry_tail imm)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 5 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  Cases_on `ce.ce_nonreentrant` >> PairCases_on `r` >>
  ASM_SIMP_TAC bool_ss [LET_THM, pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND, comp_ignore_bind_def] >>
  mp_tac (PURE_REWRITE_RULE [comp_ignore_bind_def] (full_beta (Q.INST [
    `ce` |-> `ce with ce_imm_alloca := if cap > 0 then SOME imm else NONE`,
    `view` |-> `r2:bool`, `ctor_stmts` |-> `stmts:stmt list`, `imm_sz` |-> `cap:num`,
    `E` |-> `E:compile_env -> bool`, `R` |-> `R:expr -> bool`,
    `runtime_sz` |-> `n:num`, `imm_alloca` |-> `imm:operand`, `data_size` |-> `data_sz:num`, `key` |-> `nk:num`]
    write_step_constructor_after_fixed_base))) >>
  impl_tac
  >- (ntac 3 (conj_tac >- first_assum ACCEPT_TAC) >>
      conj_tac >- simp[compile_env_accfupds] >>
      conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >| [ALL_TAC, first_assum (ACCEPT_TAC o CONJUNCT2)] >>
      qx_gen_tac `replacement` >>
      `(ce with ce_imm_alloca := if cap > 0 then SOME imm else NONE)
        with ce_imm_alloca := replacement = ce with ce_imm_alloca := replacement` by
        simp[compile_env_component_equality] >>
      pop_assum (fn eq => PURE_REWRITE_TAC [eq]) >>
      first_assum (MATCH_ACCEPT_TAC o CONJUNCT1)) >>
  disch_then (MATCH_ACCEPT_TAC o SIMP_RULE bool_ss [])
QED

Triviality constructor_entry_cut_write_roots:
  compile_generate_deploy T n cap args data_sz [] ce stmts pay nr nk tr
    (initial_compile_state "__deploy") = ((),last) /\
  fn_has_code (initial_compile_state "__deploy") last func /\
  (!i. MEM i (fn_insts func) ==> MEM i (added_insts (initial_compile_state "__deploy") last)) /\
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
  fn_ptr_ok P func /\ ce.ce_alloca_locals /\ ^empty_write_env ce /\
  ^writer_guards E R ret_buf_label /\
  ^writer_ctor_guard E R ce args data_sz stmts ==>
  ^guarded_function_write_roots P func ret_buf_label
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 7 (CONJUNCTS_THEN2 ASSUME_TAC)
    (CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) (CONJUNCTS_THEN ASSUME_TAC))) >>
  qabbrev_tac `first = initial_compile_state "__deploy"` >>
  qabbrev_tac `paycheck = ^constructor_payable_check` >>
  Cases_on `paycheck first` >> rename1 `paycheck first = (u,checked)` >> Cases_on `u` >>
  `^(inst [alpha |-> ``:unit``] instruction_suffix_step) (^no_write_or_invoke)
       (paycheck:unit compiler)` by
    (qunabbrev_tac `paycheck` >> CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
     MATCH_ACCEPT_TAC (full_beta no_write_check_not_payable)) >>
  RULE_ASSUM_TAC full_beta >>
  `ci_mono first checked` by
    (qpat_assum `paycheck first = ((),checked)` (fn run =>
       qpat_assum `!st. ci_mono st (SND (paycheck st)) /\ _`
         (qspec_then `first` (ACCEPT_TAC o REWRITE_RULE [run, pairTheory.SND] o CONJUNCT1)))) >>
  `EVERY (\i. ~is_pointer_preserving_op i.inst_opcode) (added_insts first checked)` by
    (mp_tac (Q.INST [`s` |-> `first:compile_state`] constructor_payable_check_prefix) >>
     qpat_assum `Abbrev (paycheck = _)`
       (fn th => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
     ASM_REWRITE_TAC [pairTheory.SND]) >>
  `!imm. ^(inst [alpha |-> ``:unit``] write_base_step) P first last func
      (ce with ce_imm_alloca := if cap > 0 then SOME imm else NONE) (\v i. F)
      (^constructor_entry_tail imm)` by
    (CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> gen_tac >>
     match_mp_tac (full_beta (Q.INST [`reserved` |-> `\v:string i:instruction. F`,
       `E` |-> `E:compile_env -> bool`, `R` |-> `R:expr -> bool`]
       constructor_entry_tail_steps)) >>
     ntac 5 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
  `?imm new.
    (if cap > 0 then
      (?aid buf. compile_fixed_region_with_id cap checked = ((aid,buf),new) /\
                 imm = buf.buf_operand)
     else new = checked /\ imm = Lit 0w) /\
    ^constructor_entry_tail imm new = ((),last)` by
    (qpat_assum `compile_generate_deploy T _ _ _ _ [] _ _ _ _ _ _ _ = _` mp_tac >>
     PURE_REWRITE_TAC [compile_deploy_entry_actions] >> CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
     qpat_assum `Abbrev (paycheck = _)`
       (fn th => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
     PURE_REWRITE_TAC [comp_ignore_bind_def] >>
     ASM_SIMP_TAC bool_ss [Once comp_bind_def, pairTheory.UNCURRY] >>
     Cases_on `cap > 0` >> PURE_ASM_REWRITE_TAC [COND_CLAUSES] >>
     ASM_SIMP_TAC bool_ss [comp_bind_assoc, fragFuelTheory.comp_bind_return]
     >- (Cases_on `compile_fixed_region_with_id cap checked` >> PairCases_on `q` >>
         ASM_SIMP_TAC bool_ss [Once comp_bind_def, pairTheory.UNCURRY] >> simp[])
     >> simp[]) >>
  RULE_ASSUM_TAC (CONV_RULE (TOP_DEPTH_CONV BETA_CONV)) >>
  qpat_assum `!imm. (!st. ci_mono st _) /\ _` (qspec_then `imm` (CONJUNCTS_THEN ASSUME_TAC)) >>
  `ci_mono new last` by
    (qpat_assum `!st. ci_mono st _` (qspec_then `new` mp_tac) >>
     fs[comp_ignore_bind_def]) >>
  `ci_mono checked new` by
    (qpat_x_assum `if cap > 0 then _ else _` mp_tac >>
     Cases_on `cap > 0` >> PURE_ASM_REWRITE_TAC [COND_CLAUSES]
     >- (disch_then (qx_choosel_then [`aid`,`buf`] (CONJUNCTS_THEN2 ASSUME_TAC kall_tac)) >>
         drule fixed_region_instruction >> disch_then strip_assume_tac >> first_assum ACCEPT_TAC)
     >> simp[ci_mono_refl]) >>
  `ci_mono checked last` by
    (match_mp_tac (Q.INST [`b` |-> `new:compile_state`] ci_mono_trans) >> conj_tac >> first_assum ACCEPT_TAC) >>
  `ci_mono first last` by
    (match_mp_tac (Q.INST [`b` |-> `checked:compile_state`] ci_mono_trans) >> conj_tac >> first_assum ACCEPT_TAC) >>
  `^write_root_invariant P first last func ce {} (\v i. F) first` by
    (CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> match_mp_tac (full_beta write_root_invariant_start) >>
     ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  RULE_ASSUM_TAC full_beta >>
  `EVERY (\i. mem_write_ops i = NONE /\ i.inst_opcode <> INVOKE)
      (added_insts first checked)` by
    (qpat_assum `paycheck first = ((),checked)` (fn run =>
       qpat_assum `!st. ci_mono st (SND (paycheck st)) /\ _`
         (qspec_then `first` (ACCEPT_TAC o REWRITE_RULE [run, pairTheory.SND] o CONJUNCT2)))) >>
  `^write_root_invariant P first last func ce {} (\v i. F) checked` by
    (CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
     match_mp_tac (full_beta (Q.INST [`before_emit` |-> `first`,
       `reserved` |-> `\v:string i:instruction. F`]
       write_root_invariant_append_nonwrites)) >>
     ntac 3 (conj_tac >- first_assum ACCEPT_TAC) >>
     qpat_assum `EVERY (\i. mem_write_ops i = NONE /\ i.inst_opcode <> INVOKE)
       (added_insts first checked)` mp_tac >>
     PURE_REWRITE_TAC [EVERY_MEM] >> BETA_TAC >>
     disch_then (fn prefix => gen_tac >>
       disch_then (ACCEPT_TAC o CONJUNCT1 o MATCH_MP (SPEC_ALL prefix)))) >>
  RULE_ASSUM_TAC full_beta >>
  `?issued. ^write_root_invariant P first last func
      (ce with ce_imm_alloca := if cap > 0 then SOME imm else NONE) issued (\v i. F) new` by
    (CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
     Cases_on `cap > 0`
     >- (qpat_x_assum `if cap > 0 then _ else _` mp_tac >> PURE_ASM_REWRITE_TAC [COND_CLAUSES] >>
         disch_then (qx_choosel_then [`aid`,`buf`] (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) >>
         mp_tac (full_beta (Q.INST [`st` |-> `checked:compile_state`,
           `issued` |-> `{}:string set`, `next` |-> `new:compile_state`,
           `sz` |-> `cap:num`, `first` |-> `first:compile_state`, `last` |-> `last:compile_state`]
           issue_initial_fixed_region)) >>
         impl_tac
         >- (ntac 5 (conj_tac >- first_assum ACCEPT_TAC) >>
             qx_gen_tac `v` >> disch_tac >> qx_gen_tac `i` >> strip_tac >>
             mp_tac (full_beta (Q.INST [`entry` |-> `new:compile_state`]
               lowering_deploy_entry_immutable_base_output)) >>
             impl_tac
             >- (qunabbrev_tac `paycheck` >> qunabbrev_tac `first` >>
                 CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
                 ASM_REWRITE_TAC [pairTheory.SND, GSYM arithmeticTheory.GREATER_DEF]) >>
             disch_then (qspecl_then [`v`,`i`] match_mp_tac) >>
             conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- (
               match_mp_tac rich_listTheory.MEM_DROP_IMP >> qexists_tac `LENGTH (state_insts first)` >>
                PURE_REWRITE_TAC [GSYM added_insts_def] >>
                qpat_assum `!i. MEM i (fn_insts func) ==> _` match_mp_tac >> first_assum ACCEPT_TAC) >>
             first_assum ACCEPT_TAC) >>
         PURE_ASM_REWRITE_TAC [COND_CLAUSES] >>
         disch_then (qx_choose_then `vname` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) >>
         qexists_tac `vname INSERT {}` >> first_assum ACCEPT_TAC) >>
     qpat_x_assum `if cap > 0 then _ else _` mp_tac >> PURE_ASM_REWRITE_TAC [COND_CLAUSES] >>
     disch_then (CONJUNCTS_THEN2 SUBST_ALL_TAC kall_tac) >> qexists_tac `{}:string set` >>
     `ce with ce_imm_alloca := NONE = ce` by simp[compile_env_component_equality] >>
     PURE_REWRITE_TAC [ASSUME ``~(cap > (0:num))``, COND_CLAUSES,
       ASSUME ``ce with ce_imm_alloca := NONE = ce``, AND_CLAUSES] >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qpat_assum `ci_mono first checked /\ ci_mono checked last /\ _`
       (ACCEPT_TAC o funpow 3 CONJUNCT2)) >>
  `EVERY (\i. i.inst_opcode <> INVOKE) (added_insts first new)` by
    (`EVERY (\i. i.inst_opcode <> INVOKE) (added_insts first checked)` by
       (qpat_assum `EVERY (\i. mem_write_ops i = NONE /\ i.inst_opcode <> INVOKE)
         (added_insts first checked)` mp_tac >>
        PURE_REWRITE_TAC [EVERY_MEM] >> BETA_TAC >>
        disch_then (fn prefix => gen_tac >>
          disch_then (ACCEPT_TAC o CONJUNCT2 o MATCH_MP (SPEC_ALL prefix)))) >>
     qpat_x_assum `if cap > 0 then _ else _` mp_tac >>
     Cases_on `cap > 0` >> PURE_ASM_REWRITE_TAC [COND_CLAUSES]
     >- (disch_then (qx_choosel_then [`aid`,`buf`] (CONJUNCTS_THEN2 ASSUME_TAC kall_tac)) >>
         drule fixed_region_instruction >>
         disch_then (qx_choosel_then [`v`,`decl`] strip_assume_tac) >>
         `added_insts first new = added_insts first checked ++ [decl]` by
           (mp_tac (Q.INST [`a` |-> `first`, `b` |-> `checked`, `c` |-> `new`]
              added_insts_append) >>
            impl_tac >- fs[ci_mono_def] >>
            ASM_REWRITE_TAC []) >>
         asm_simp_tac (srw_ss()) [EVERY_APPEND, mk_inst_def]) >>
     disch_then (CONJUNCTS_THEN2 SUBST_ALL_TAC kall_tac) >> first_assum ACCEPT_TAC) >>
  `^write_base_invariant P first last func
      (ce with ce_imm_alloca := if cap > 0 then SOME imm else NONE)
      (\v i. F) (issued,{}) new` by
    (CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
     PURE_REWRITE_TAC [pairTheory.FST, pairTheory.SND] >>
     conj_tac >- first_assum (ACCEPT_TAC o full_beta) >> simp[EVERY_MEM] >>
     qpat_assum `EVERY (\i. i.inst_opcode <> INVOKE) (added_insts first new)`
       (mp_tac o BETA_RULE o PURE_REWRITE_RULE [EVERY_MEM]) >>
     disch_then (fn prefix => gen_tac >>
       disch_then (assume_tac o MATCH_MP (SPEC_ALL prefix))) >> asm_rewrite_tac[]) >>
  RULE_ASSUM_TAC full_beta >>
  qpat_assum `!issued st v next. _ ==> _` (qspecl_then [`(issued,{}):string set # string set`,
    `new`,`()`,`last`] mp_tac) >>
  impl_tac >- (conj_tac >- first_assum (ACCEPT_TAC o full_beta) >>
    conj_tac >- fs[comp_ignore_bind_def] >> MATCH_ACCEPT_TAC ci_mono_refl) >>
  disch_then (qx_choose_then `final_issued` (CONJUNCTS_THEN2 kall_tac ASSUME_TAC)) >>
  match_mp_tac (full_beta (Q.INST [`first` |-> `first:compile_state`, `last` |-> `last:compile_state`,
    `ce` |-> `ce with ce_imm_alloca := if cap > 0 then SOME imm else NONE`,
    `roots` |-> `final_issued:string set # string set`, `reserved` |-> `\v:string i:instruction. F`]
    final_write_root_invariant)) >>
  conj_tac >> first_assum ACCEPT_TAC
QED

Triviality deploy_internal_cut_write_roots:
  compile_internal_function ce params has_rb nr nk tr view T cap stmts rt first = ((),last) /\
  fn_has_code first last func /\
  (!inst. MEM inst (fn_insts func) ==> MEM inst (added_insts first last)) /\
  ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\ fn_ptr_ok P func /\
  (!name opnd sz. FLOOKUP ce.ce_vars name <> SOME (PtrVar opnd sz)) /\
  ce.ce_imm_alloca = NONE /\
  (if has_rb then ?off sz. ce.ce_return_buf = SOME (MemLoc off sz)
   else ce.ce_return_buf = NONE) /\
  (!name off sz. FLOOKUP ce.ce_vars name = SOME (MemLoc off sz) ==> MEM name (MAP FST params)) /\
  ^(subst [``entry:compile_state`` |-> ``first:compile_state``]
    (snd (dest_imp (concl lowering_internal_entry_output_state)))) /\
  ^writer_guards E R ret_buf_label /\
  ^writer_internal_guard E R ce stmts ==>
  ^guarded_function_write_roots P func ret_buf_label
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 12 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  `?imm_opt start.
    (if cap > 0 then
      (?aid buf. compile_fixed_region_with_id cap first = ((aid,buf),start) /\
         imm_opt = SOME buf.buf_operand)
     else imm_opt = NONE /\ start = first) /\
    ^internal_after_fixed imm_opt start = ((),last)` by
    (qpat_assum `compile_internal_function ce params has_rb nr nk tr view T cap stmts rt first = _` mp_tac >>
     PURE_REWRITE_TAC [compile_internal_function_actions, AND_CLAUSES] >>
     CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
     Cases_on `cap > 0` >> PURE_ASM_REWRITE_TAC [COND_CLAUSES] >>
     ASM_SIMP_TAC bool_ss [comp_bind_assoc, fragFuelTheory.comp_bind_return]
     >- (Cases_on `compile_fixed_region_with_id cap first` >> PairCases_on `q` >>
         ASM_SIMP_TAC bool_ss [Once comp_bind_def, pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND] >>
         simp[]) >>
     simp[]) >>
  `^(inst [alpha |-> ``:unit``] write_step) last
    (^write_base_invariant P first last func (^empty_runtime_write_env with ce_imm_alloca := imm_opt)
      (\v i. F))
    (^internal_after_fixed imm_opt)
    (\u issued st. ?out. ^write_base_invariant P first last func out (\v i. F) issued st)` by
    (CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
     match_mp_tac (full_beta (Q.INST [
       `ghost` |-> `^empty_runtime_write_env with ce_imm_alloca := imm_opt`,
       `reserved` |-> `\v:string i:instruction. F`, `E` |-> `E:compile_env -> bool`,
       `R` |-> `R:expr -> bool`] write_step_internal_after_fixed)) >>
     ntac 6 (conj_tac >- first_assum ACCEPT_TAC) >> conj_tac >- simp[] >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  RULE_ASSUM_TAC full_beta >>
  `ci_mono start last` by
    (qpat_assum `_ start = ((),last)` (fn run =>
       qpat_assum `(!st. ci_mono st (SND (_ st))) /\ _`
         (ACCEPT_TAC o PURE_REWRITE_RULE [run,pairTheory.SND] o Q.SPEC `start` o CONJUNCT1))) >>
  `ci_mono first start` by
    (qpat_x_assum `if cap > 0 then _ else _` mp_tac >>
     Cases_on `cap > 0` >> PURE_ASM_REWRITE_TAC [COND_CLAUSES]
     >- (disch_then (qx_choosel_then [`aid`,`buf`] (CONJUNCTS_THEN2 ASSUME_TAC kall_tac)) >>
         drule fixed_region_instruction >> strip_tac >> first_assum ACCEPT_TAC) >>
     simp[ci_mono_refl]) >>
  `ci_mono first last` by
    (match_mp_tac (Q.INST [`b` |-> `start:compile_state`] ci_mono_trans) >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  `^write_root_invariant P first last func ^empty_runtime_write_env {} (\v i. F) first` by
    (CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> match_mp_tac (full_beta write_root_invariant_start) >>
     ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >> simp[]) >>
  `?issued. ^write_root_invariant P first last func
      (^empty_runtime_write_env with ce_imm_alloca := imm_opt) issued (\v i. F) start /\
      EVERY (\i. i.inst_opcode <> INVOKE) (added_insts first start)` by
    (CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
     qpat_x_assum `if cap > 0 then _ else _` mp_tac >>
     Cases_on `cap > 0` >>
     FIRST [qpat_assum `cap > 0` (fn th => PURE_REWRITE_TAC [th, COND_CLAUSES]),
       qpat_assum `~(cap > 0)` (fn th => PURE_REWRITE_TAC [th, COND_CLAUSES])]
     >- (disch_then (qx_choosel_then [`aid`,`buf`]
           (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) >>
         mp_tac (full_beta (Q.INST [
           `ce` |-> `^empty_runtime_write_env`, `st` |-> `first:compile_state`,
           `issued` |-> `{}:string set`, `next` |-> `start:compile_state`,
           `sz` |-> `cap:num`] issue_initial_fixed_region)) >>
         impl_tac
         >- (RULE_ASSUM_TAC full_beta >> ntac 4 (conj_tac >- first_assum ACCEPT_TAC) >>
             conj_tac >- simp[added_insts_def] >>
             qx_gen_tac `v` >> disch_tac >> qx_gen_tac `i` >> strip_tac >>
             mp_tac (full_beta (Q.INST [`entry` |-> `start:compile_state`,
               `start` |-> `first:compile_state`] lowering_internal_immutable_base_output)) >>
             impl_tac
             >- (conj_tac >- first_assum ACCEPT_TAC >>
                 conj_tac >- first_assum ACCEPT_TAC >>
                 conj_tac >- first_assum ACCEPT_TAC >>
                 first_assum ACCEPT_TAC) >>
             disch_then (qspecl_then [`v`,`i`] match_mp_tac) >>
             conj_tac >- first_assum ACCEPT_TAC >> conj_tac
             >- (match_mp_tac rich_listTheory.MEM_DROP_IMP >>
                 qexists_tac `LENGTH (state_insts first)` >>
                 PURE_REWRITE_TAC [GSYM added_insts_def] >>
                 qpat_assum `!j. MEM j (fn_insts func) ==> MEM j _` match_mp_tac >> first_assum ACCEPT_TAC) >>
             first_assum ACCEPT_TAC) >>
         disch_then (qx_choose_then `immvar` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) >>
         qexists_tac `immvar INSERT {}:string set` >> conj_tac >- first_assum ACCEPT_TAC >>
         drule fixed_region_instruction >>
         disch_then (qx_choosel_then [`v`,`decl`] strip_assume_tac) >>
         asm_simp_tac (srw_ss()) [mk_inst_def]) >>
     disch_then (CONJUNCTS_THEN SUBST_ALL_TAC) >>
     qexists_tac `{}:string set` >>
     `^empty_runtime_write_env with ce_imm_alloca := NONE = ^empty_runtime_write_env` by
       simp[compile_env_component_equality] >>
     pop_assum (fn th => PURE_REWRITE_TAC [th]) >> RULE_ASSUM_TAC full_beta >>
     conj_tac >- first_assum ACCEPT_TAC >> simp[added_insts_def]) >>
  `^write_base_invariant P first last func
       (^empty_runtime_write_env with ce_imm_alloca := imm_opt) (\v i. F) (issued,{}) start` by
    (CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
     PURE_REWRITE_TAC [pairTheory.FST, pairTheory.SND] >>
     conj_tac >- first_assum (ACCEPT_TAC o full_beta) >> simp[EVERY_MEM] >>
     qpat_assum `EVERY (\i. i.inst_opcode <> INVOKE) (added_insts first start)`
       (mp_tac o BETA_RULE o PURE_REWRITE_RULE [EVERY_MEM]) >>
     disch_then (fn prefix => gen_tac >>
       disch_then (assume_tac o MATCH_MP (SPEC_ALL prefix))) >> asm_rewrite_tac[]) >>
  RULE_ASSUM_TAC full_beta >>
  qpat_assum `(!st. ci_mono st (SND (_ st))) /\ _`
    (qspecl_then [`(issued,{}):string set # string set`,`start`,`()`,`last`] mp_tac o CONJUNCT2) >>
  impl_tac >- ASM_SIMP_TAC bool_ss [pairTheory.FST, pairTheory.SND, ci_mono_refl, NOT_IN_EMPTY] >>
  disch_then (qx_choose_then `seen` (CONJUNCTS_THEN2 kall_tac
    (qx_choose_then `out` ASSUME_TAC))) >>
  match_mp_tac (full_beta (Q.INST [`ce` |-> `out:compile_env`,
    `roots` |-> `seen:string set # string set`, `reserved` |-> `\v:string i:instruction. F`]
    final_write_root_invariant)) >>
  conj_tac >> first_assum ACCEPT_TAC
QED

Triviality constructor_package_write_env:
  set_constructor_package_target target (package_constructor_unit mods tr nkeys constructor) =
    (ce,args,pay,nr,nk,trans,stmts,ret) ==> ce.ce_alloca_locals /\ ^empty_write_env ce
Proof
  PairCases_on `constructor` >>
  simp[package_constructor_unit_def, set_constructor_package_target_def, update_cenv_nonreentrant_def] >>
  disch_tac >> gvs[] >>
  simp[build_compile_env_unit_def, pairTheory.UNCURRY, built_unit_without_ptrvars]
QED

Triviality constructor_run_write_roots:
  run_deploy_lowering T rp bc cap args data_sz packages ce stmts pay nr nk tr
    "__deploy" = SOME unit /\
  packages = MAP (set_internal_package_target rp.rpol_target o
    package_internal_fn_unit mods T (K global_nonreentrant_slot) T cap)
    (sources:(num option # function_mutability # bool # bool # string #
                  (string # type) list # expr list # type # stmt list) list) /\
  ce.ce_alloca_locals /\ ^empty_write_env ce /\
  (!fn. MEM fn unit.cu_context.ctx_functions ==> ^unique_nonassign_definitions fn) /\
  ^writer_guards E R ret_buf_label /\
  ^writer_ctor_guard E R ce args data_sz stmts /\
  EVERY (^writer_internal_package_guard E R) packages ==>
  EVERY (\func. ^guarded_function_write_roots (\nm. set (ctx_ptr_param_list unit.cu_context nm)) func ret_buf_label)
    unit.cu_context.ctx_functions
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 7 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  drule bodyFullShadowInternalRunTheory.deploy_internal_run_labels >>
  disch_then (qx_choosel_then [`start`,`final`,`raw`,`data`]
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) >>
  `lowering_context_ok raw` by
    (qpat_assum `unit.cu_context = _` (fn eq =>
       qpat_assum `lowering_context_ok unit.cu_context`
         (ACCEPT_TAC o REWRITE_RULE [eq, reserve_immutables_write_context]))) >>
  `unit.cu_context.ctx_functions = raw.ctx_functions` by
    fs[install_immutable_reservation_def] >>
  `(λnm. set (ctx_ptr_param_list unit.cu_context nm)) = (λnm. set (ctx_ptr_param_list raw nm))` by
    fs[reserve_immutables_ptr_params] >>
  `!f. MEM f raw.ctx_functions ==> ^unique_nonassign_definitions f` by
    (CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> simp[]) >>
  qpat_assum `unit.cu_context.ctx_functions = raw.ctx_functions`
    (fn fs_eq => qpat_assum `(λnm. set (ctx_ptr_param_list unit.cu_context nm)) = _`
      (fn p_eq => PURE_REWRITE_TAC [fs_eq, p_eq])) >>
  ONCE_REWRITE_TAC [EVERY_MEM] >>
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  qx_gen_tac `func` >> strip_tac >>
  `EVERY (\p. internal_label_ok (FST p)) packages` by
    (qpat_assum `packages = MAP _ _` (fn th => PURE_REWRITE_TAC [th]) >>
     MATCH_ACCEPT_TAC unit_internal_packages_have_labels) >>
  Cases_on `func.fn_name = "__deploy"`
  >- (`func = HD raw.ctx_functions` by
       metis_tac[extracted_named_entry_is_head] >>
      mp_tac (Q.INST [`first` |-> `initial_compile_state "__deploy"`,
        `entry` |-> `start:compile_state`, `label` |-> `"__deploy"`,
        `ctx` |-> `raw:venom_context`] packaged_entry_write_cut) >>
      impl_tac
      >- (ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
          conj_tac
          >- (strip_tac >> match_mp_tac internal_packages_avoid_entry_blocks >>
              ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
          conj_tac >- simp[initial_compile_state_insts] >> first_assum ACCEPT_TAC) >>
      qpat_assum `func = HD raw.ctx_functions` (fn eq => PURE_REWRITE_TAC [GSYM eq]) >>
      disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
      match_mp_tac (full_beta (Q.INST [
        `P` |-> `\nm. set (ctx_ptr_param_list raw nm)`,
        `n` |-> `LENGTH (bc:byte list)`, `last` |-> `start:compile_state`,
        `E` |-> `E:compile_env -> bool`, `R` |-> `R:expr -> bool`]
        constructor_entry_cut_write_roots)) >>
      ntac 4 (conj_tac >- first_assum ACCEPT_TAC) >>
      conj_tac
      >- (qpat_assum `!f. MEM f raw.ctx_functions ==> _` (match_mp_tac o full_beta) >> first_assum ACCEPT_TAC) >>
      ntac 4 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [`entry_name` |-> `"__deploy"`, `ctx` |-> `raw:venom_context`]
    packaged_internal_write_cut) >>
  impl_tac >- (ntac 6 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [
    `env`,`params`,`has_rb`,`int_nr`,`int_nk`,`int_tr`,`view`,`ctor`,`ilen`,`ss`,`rt`,
    `entry`,`after`,`prefix`,`prior`,`old`] (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) >>
  `^writer_internal_guard E R env ss` by
    (CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
     qpat_assum `EVERY (\pack. case pack of (_,_,_,_,_,_,_,_,_,_,ss0,_) =>
       _ /\ ~supported_stmts_expr_exists R ss0) packages` (fn th =>
       mp_tac (Q.SPEC `(func.fn_name,env,params,has_rb,int_nr,int_nk,int_tr,view,ctor,ilen,ss,rt)`
         (PURE_REWRITE_RULE [EVERY_MEM] th))) >>
     ASM_SIMP_TAC (srw_ss()) []) >>
  qpat_assum `packages = MAP _ _`
    (fn eq => qpat_assum `MEM (_,_,_,_,_,_,_,_,_,_,_,_) packages`
      (mp_tac o MATCH_MP internal_member_write_env o PURE_REWRITE_RULE [eq])) >>
  disch_then (CONJUNCTS_THEN2 SUBST_ALL_TAC (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) >>
  mp_tac (full_beta (Q.INST [
    `P` |-> `\nm. set (ctx_ptr_param_list raw nm)`,
    `ce` |-> `env:compile_env`, `nr` |-> `int_nr:bool`, `nk` |-> `int_nk:num`,
    `tr` |-> `int_tr:bool`, `cap` |-> `ilen:num`, `stmts` |-> `ss:stmt list`,
    `first` |-> `entry:compile_state`, `last` |-> `after:compile_state`,
    `E` |-> `E:compile_env -> bool`, `R` |-> `R:expr -> bool`]
    deploy_internal_cut_write_roots)) >>
  impl_tac >| [ALL_TAC, DISCH_THEN ACCEPT_TAC] >>
  ntac 4 (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >- (qpat_assum `!f. MEM f raw.ctx_functions ==> _` (match_mp_tac o full_beta) >>
    first_assum ACCEPT_TAC) >>
  ntac 5 (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >| [ALL_TAC, conj_tac >> first_assum (ACCEPT_TAC o full_beta)] >>
  match_mp_tac (full_beta (Q.INST [`st` |-> `start:compile_state`, `before` |-> `prior:compile_state`,
    `label` |-> `func.fn_name`, `prefix` |-> `prefix`, `old` |-> `old`]
    lowering_internal_entry_output_state)) >>
  conj_tac
  >- (mp_tac (full_beta (Q.INST [`has_ctor` |-> `T`, `imm` |-> `cap:num`, `sz` |-> `data_sz:num`, `n` |-> `LENGTH (bc:byte list)`]
        lowering_deploy_entry_output_state)) >>
      ASM_REWRITE_TAC [pairTheory.SND, IMP_CLAUSES]) >>
  conj_tac >> first_assum ACCEPT_TAC
QED

Theorem lowered_unit_mods_write_roots_with_return_buffers:
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
  lowering_context_ok unit.cu_context /\
  (* H1: the guarded point implication for internal calls. *)
  (!ce ty ann id es dflt.
    E ce /\ ~R (Call ty (IntCall ann id) es dflt) /\
    ret_buf_label
      (internal_fn_label (ce.ce_func_ids (nsid_to_string id))
        (nsid_to_string id) (ce.ce_func_param_types (nsid_to_string id))
        ce.ce_is_ctor) ==>
    ?rbs flags. ce.ce_func_info (nsid_to_string id) = (0,rbs,flags) /\ 0 < rbs) /\
  (* H2: recurse on guarded table rows or take the selected default step. *)
  (!ce. E ce ==>
    (((!key. E (cenv_without_defaults ce key)) /\
      EVERY (\row. ~supported_exprs_exists R (SND row)) ce.ce_func_defaults) \/
     (!ty ann id es dflt e P first last func reserved.
       ~R (Call ty (IntCall ann id) es dflt) /\
       MEM e (omitted_defaults ce (nsid_to_string id) (LENGTH es)) /\
       ALL_DISTINCT (state_insts last) /\ ^unique_nonassign_definitions func /\
       fn_ptr_ok P func ==>
       ^write_child_step P first last func
         (cenv_without_defaults ce (nsid_to_string id)) reserved
         (compile_expr (cenv_without_defaults ce (nsid_to_string id))
           (expr_type e) e)))) /\
  (* H3 and H4. *)
  ((!e. ~supported_expr_exists R e) \/ (!e. expr_short_builtin_root e ==> R e)) /\
  (!ce name ty st. E ce ==> E (FST (declare_local ce name ty st))) /\
  classify_functions_unit mods exps = (exts,ints,fb,ctor,imp_ctors) /\
  (* Internal bodies, at the selected package's prologue-to-body handoff. *)
  (!source label ce params has_buf nr key tr view mode ilen ss rt.
    MEM source
      (if deploy then
         if IS_SOME ctor then
           order_internals_unit (deploy_internal_order_unit ctor (ints ++ imp_ctors))
             (ints ++ imp_ctors)
         else []
       else
         order_internals_unit
           (runtime_internal_order_unit (exported_runtime_fns mods exps)
             (main_module mods) ints) ints) /\
    set_internal_package_target rp.rpol_target
      (package_internal_fn_unit mods T (K global_nonreentrant_slot) deploy
        (if deploy then compute_immutables_len_unit
          (get_struct_fields (make_struct_fields_map_mods mods)) mods else 0)
        source) = (label,ce,params,has_buf,nr,key,tr,view,mode,ilen,ss,rt) ==>
    ^writer_internal_guard E R ce ss) /\
  (* Linear external bodies. *)
  (!source pack. ~deploy /\ ~EXISTS (external_has_defaults o SND) exts /\
    MEM source exts /\
    set_external_package_target rp.rpol_target
      (package_external_fn_unit mods T (K global_nonreentrant_slot) source) = pack ==>
    ^external_package_guard pack) /\
  (* Group inputs and the resulting dispatch jobs. *)
  (!groups. ~deploy /\ EXISTS (external_has_defaults o SND) exts /\
    groups = MAP (package_external_group_unit mods rp.rpol_target T
                   (K global_nonreentrant_slot)) exts ==>
    EVERY ^group_guard groups /\
    (!method st. EVERY ^job_guard (FST (compile_external_groups method groups st))) /\
    (!fall st. EVERY ^job_guard (FST (compile_group_dispatch_linear groups fall st)))) /\
  (* Runtime fallback. *)
  (!ce pay nr key tr view ss rt. ~deploy /\
    set_fallback_package_target rp.rpol_target
      (package_fallback_fn_unit mods T (K global_nonreentrant_slot) fb) =
        SOME (ce,pay,nr,key,tr,view,ss,rt) ==>
    E ce /\ ~supported_stmts_expr_exists R ss) /\
  (* Constructor with the actual registered environment and any exit label. *)
  (!source ce args pay nr key tr ss rt.
    deploy /\ ctor = SOME source /\
    set_constructor_package_target rp.rpol_target
      (package_constructor_unit mods T (K global_nonreentrant_slot) source) =
        (ce,args,pay,nr,key,tr,ss,rt) ==>
    (!imm st exit.
      E ((FST (compile_register_constructor_args
        (ce with ce_imm_alloca := imm) args 0 0 st)) with ce_ctor_exit_label := SOME exit)) /\
    ~supported_stmts_expr_exists R ss) ==>
  EVERY (\func.
    ^function_write_roots (\nm. set (ctx_ptr_param_list unit.cu_context nm)) func /\
    (!call label args.
      MEM call (fn_insts func) /\ call.inst_opcode = INVOKE /\
      decode_invoke call = SOME (label,args) /\ ret_buf_label label ==>
      ?r rest. args = Var r :: rest /\ r IN alloca_roots func /\
        !i ops d. MEM i (fn_insts func) /\ mem_write_ops i = SOME ops /\
          ops.iao_ofst = Var d ==> d NOTIN pointer_derived_vars func {r}))
    unit.cu_context.ctx_functions
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 11 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  `^writer_guards E R ret_buf_label` by
    (CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
     ntac 3 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
  Cases_on `deploy` >> RULE_ASSUM_TAC (PURE_REWRITE_RULE [COND_CLAUSES, AND_CLAUSES, IMP_CLAUSES, NOT_CLAUSES])
  >- (drule (full_beta lowering_deploy_unique_nonassign_outputs) >>
      disch_then ASSUME_TAC >>
      `!func. MEM func unit.cu_context.ctx_functions ==> ^unique_nonassign_definitions func` by
        (CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> rpt strip_tac >>
         qpat_assum `!f i v. _ ==> _` match_mp_tac >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
      RULE_ASSUM_TAC full_beta >>
      Cases_on `ctor`
      >- (qpat_x_assum `lower_vyper_deploy_unit_mods _ _ _ _ = _` mp_tac >>
          simp[lower_vyper_deploy_unit_mods_def, set_constructor_package_target_def, AllCaseEqs()] >>
          strip_tac >>
          match_mp_tac (full_beta (Q.INST [`rp` |-> `rp:resolved_compiler_policy`,
            `bc` |-> `runtime_bc:byte list`, `cap` |-> `imm_len_mods mods`,
            `args` |-> `[]`, `data_sz` |-> `0n`, `stmts` |-> `[]:stmt list`,
            `pay` |-> `F`, `nr` |-> `F`, `key` |-> `0n`, `tr` |-> `F`,
            `ce` |-> `(ARB:compile_env) with ce_target := rp.rpol_target`]
            simple_deploy_run_write_roots)) >>
          conj_tac >- fs[immSectionDeadTheory.imm_len_mods_def] >> first_assum ACCEPT_TAC) >>
      rename1 `classify_functions_unit mods exps = (exts,ints,fb,SOME constructor,imp_ctors)` >>
      Cases_on `set_constructor_package_target rp.rpol_target
        (package_constructor_unit mods T (K global_nonreentrant_slot) constructor)` >>
      rename1 `set_constructor_package_target _ _ = cpkg` >> PairCases_on `cpkg` >>
      drule (full_beta constructor_package_write_env) >>
      disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
      qabbrev_tac `sources = order_internals_unit
        (deploy_internal_order_unit (SOME constructor) (ints ++ imp_ctors)) (ints ++ imp_ctors)` >>
      `run_deploy_lowering T rp runtime_bc (imm_len_mods mods) cpkg1 0
        (MAP (set_internal_package_target rp.rpol_target o
           package_internal_fn_unit mods T (K global_nonreentrant_slot) T (imm_len_mods mods)) sources)
        cpkg0 cpkg6 cpkg2 cpkg3 cpkg4 cpkg5 "__deploy" = SOME unit` by
        (qpat_x_assum `lower_vyper_deploy_unit_mods _ _ _ _ = _` mp_tac >>
         simp[lower_vyper_deploy_unit_mods_def, GSYM immSectionDeadTheory.imm_len_mods_def,
           AllCaseEqs(), Abbr `sources`]) >>
      match_mp_tac (full_beta (Q.INST [
        `rp` |-> `rp:resolved_compiler_policy`, `bc` |-> `runtime_bc:byte list`,
        `cap` |-> `imm_len_mods mods`, `ce` |-> `cpkg0:compile_env`,
        `args` |-> `cpkg1`, `pay` |-> `cpkg2:bool`, `nr` |-> `cpkg3:bool`,
        `nk` |-> `cpkg4:num`, `tr` |-> `cpkg5:bool`,
        `stmts` |-> `cpkg6:stmt list`, `data_sz` |-> `0n`,
        `E` |-> `E:compile_env -> bool`, `R` |-> `R:expr -> bool`,
        `packages` |-> `MAP (set_internal_package_target rp.rpol_target o
          package_internal_fn_unit mods T (K global_nonreentrant_slot) T (imm_len_mods mods))
          (sources:(num option # function_mutability # bool # bool # string #
                      (string # type) list # expr list # type # stmt list) list)`]
        constructor_run_write_roots)) >>
      PURE_REWRITE_TAC [REFL_CLAUSE, AND_CLAUSES] >>
      ntac 5 (conj_tac >- first_assum (ACCEPT_TAC o full_beta)) >>
      conj_tac
      >- (qpat_assum `!source ce args pay nr key tr ss rt. _ ==> _`
            (qspecl_then [`constructor`,`cpkg0`,`cpkg1`,`cpkg2`,`cpkg3`,`cpkg4`,
              `cpkg5`,`cpkg6`,`cpkg7`] mp_tac) >> simp[]) >>
      PURE_REWRITE_TAC [EVERY_MAP, EVERY_MEM, combinTheory.o_DEF] >>
      qx_gen_tac `source` >> disch_tac >>
      Cases_on `set_internal_package_target rp.rpol_target
        (package_internal_fn_unit mods T (K global_nonreentrant_slot) T (imm_len_mods mods) source)` >>
      rename1 `set_internal_package_target _ _ = pkg` >> PairCases_on `pkg` >>
      ASM_SIMP_TAC (srw_ss()) [] >>
      qpat_assum `!source label ce params has_buf nr key tr view mode ilen ss rt. _ ==> _`
        (qspec_then `source` mp_tac) >>
      asm_simp_tac (srw_ss()) [Abbr `sources`, GSYM immSectionDeadTheory.imm_len_mods_def]) >>
  qabbrev_tac `sources = order_internals_unit
    (runtime_internal_order_unit (exported_runtime_fns mods exps) (main_module mods) ints) ints` >>
  qabbrev_tac `packages = MAP (set_internal_package_target rp.rpol_target o
    package_internal_fn_unit mods T (K global_nonreentrant_slot) F 0) sources` >>
  `?start final data.
    compile_internal_fn_bodies packages start = ((),final) /\
    extract_context_with_internals "__entry" packages final = SOME (unit.cu_context,data) /\
    EVERY (\bb. ~internal_label_ok bb.bb_label) (all_blocks start)` by
    (qpat_x_assum `lower_vyper_runtime_unit_mods _ _ _ = _` mp_tac >>
     simp[lower_vyper_runtime_unit_mods_def, Abbr `sources`, Abbr `packages`] >>
     Cases_on `EXISTS (external_has_defaults o SND) exts` >> simp[] >|
     [Cases_on `EVERY (external_defaults_no_sha256 o SND) exts` >> simp[] >>
        strip_tac >>
        drule_at (Pat `run_grouped_lowering _ _ _ _ _ = _`) grouped_internal_run_labels >>
        impl_tac >- simp[EVERY_MAP, EVERY_MEM, package_external_group_unit_labels],
      strip_tac >>
        drule_at (Pat `run_lowering _ _ _ _ _ _ _ _ _ _ = _`) run_linear_lowering_index_cut >>
        impl_tac >- simp[loweringShapePropsTheory.build_selectors_fn_labels]] >>
     disch_then (qx_choosel_then [`start`,`final`,`data`] (fn cut =>
       qexistsl_tac [`start`,`final`,`data`] >> mp_tac (CONJUNCT2 cut) >> simp[]))) >>
  drule lowering_runtime_unique_nonassign_outputs >> disch_then (assume_tac o full_beta) >>
  ONCE_REWRITE_TAC [EVERY_MEM] >> BETA_TAC >>
  qx_gen_tac `func` >> disch_tac >>
  Cases_on `func.fn_name = "__entry"`
  >- (`func = HD unit.cu_context.ctx_functions` by
        (drule extracted_named_entry_is_head >> disch_then (qspec_then `func` mp_tac) >> simp[]) >>
      pop_assum SUBST1_TAC >>
      mp_tac (full_beta lowering_runtime_entry_write_roots) >>
      impl_tac >- (ntac 9 (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
      disch_then ACCEPT_TAC) >>
  match_mp_tac (full_beta (Q.INST [
    `final` |-> `final:compile_state`, `start` |-> `start:compile_state`,
    `data` |-> `data:data_section list`, `nkeys` |-> `K global_nonreentrant_slot`,
    `mods` |-> `mods:(num option # toplevel list) list`,
    `sources` |-> `sources:(num option # function_mutability # bool # bool # string #
                       (string # type) list # expr list # type # stmt list) list`,
    `target` |-> `rp.rpol_target`, `tr` |-> `T`,
    `E` |-> `E:compile_env -> bool`, `R` |-> `R:expr -> bool`]
    runtime_internal_roots_from_cut)) >>
  qpat_assum `Abbrev (packages = _)` (fn th =>
    PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  ntac 6 (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >- (rpt strip_tac >> first_assum match_mp_tac >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  conj_tac >- first_assum (ACCEPT_TAC o full_beta) >>
  qunabbrev_tac `packages` >>
  PURE_REWRITE_TAC [EVERY_MAP, EVERY_MEM, combinTheory.o_DEF] >>
  qx_gen_tac `source` >> disch_tac >>
  Cases_on `set_internal_package_target rp.rpol_target
    (package_internal_fn_unit mods T (K global_nonreentrant_slot) F 0 source)` >>
  rename1 `set_internal_package_target _ _ = pkg` >> PairCases_on `pkg` >>
  ASM_SIMP_TAC (srw_ss()) [] >>
  qpat_assum `!source label ce params has_buf nr key tr view mode ilen ss rt. _ ==> _`
    (qspec_then `source` mp_tac) >>
  asm_simp_tac (srw_ss()) [Abbr `sources`]
QED

Theorem runtime_unit_mods_write_roots:
  lower_vyper_runtime_unit_mods mods exps rpolicy = SOME unit /\
  lowering_context_ok unit.cu_context ==>
  EVERY (^function_write_roots (\nm. set (ctx_ptr_param_list unit.cu_context nm)))
    unit.cu_context.ctx_functions
Proof
  BETA_TAC >> strip_tac >>
  Cases_on `classify_functions_unit mods exps` >>
  rename1 `classify_functions_unit mods exps = (exts,rest)` >> PairCases_on `rest` >>
  rename1 `classify_functions_unit mods exps = (exts,ints,fb,ctor,imp_ctors)` >>
  mp_tac (full_beta (Q.INST [
    `deploy` |-> `F`, `rp` |-> `rpolicy:resolved_compiler_policy`,
    `E` |-> `\(ce:compile_env). T`, `R` |-> `\(e:expr). F`,
    `ret_buf_label` |-> `\(label:string). F`]
    lowered_unit_mods_write_roots_with_return_buffers)) >>
  simp[EVERY_MEM, pairTheory.pair_CASE_UNCURRY, pairTheory.ELIM_UNCURRY,
    supportedTraverseFalseTheory.supported_exists_false,
    supportedStmtTraverseFalseTheory.supported_stmt_exists_false] >>
  impl_tac >-
    (strip_tac >> rpt conj_tac >> rpt gen_tac >> disch_tac >|
      [Cases_on `group` >> simp[], Cases_on `job` >> simp[], Cases_on `job` >> simp[]]) >>
  strip_tac >> rpt strip_tac >> first_x_assum drule >> simp[]
QED

Theorem lowering_write_single_root:
  lower_vyper_runtime_unit tops rpolicy = SOME unit /\
  lowering_context_ok unit.cu_context ==>
  EVERY (\func. EVERY (\inst. !ops. mem_write_ops inst = SOME ops ==>
           inline_ptr_single_root
             (\nm. set (ctx_ptr_param_list unit.cu_context nm))
             func ops.iao_ofst)
         (fn_insts func))
        unit.cu_context.ctx_functions
Proof
  simp[GSYM lower_vyper_runtime_unit_mods_singleton] >>
  MATCH_ACCEPT_TAC (full_beta runtime_unit_mods_write_roots)
QED

Theorem deploy_unit_mods_write_roots:
  lower_vyper_deploy_unit_mods mods exps rpolicy runtime_bc = SOME unit /\
  lowering_context_ok unit.cu_context ==>
  EVERY (^function_write_roots (\nm. set (ctx_ptr_param_list unit.cu_context nm)))
    unit.cu_context.ctx_functions
Proof
  BETA_TAC >> strip_tac >>
  Cases_on `classify_functions_unit mods exps` >>
  rename1 `classify_functions_unit mods exps = (exts,rest)` >> PairCases_on `rest` >>
  rename1 `classify_functions_unit mods exps = (exts,ints,fb,ctor,imp_ctors)` >>
  mp_tac (full_beta (Q.INST [
    `deploy` |-> `T`, `rp` |-> `rpolicy:resolved_compiler_policy`,
    `E` |-> `\(ce:compile_env). T`, `R` |-> `\(e:expr). F`,
    `ret_buf_label` |-> `\(label:string). F`]
    lowered_unit_mods_write_roots_with_return_buffers)) >>
  simp[EVERY_MEM, pairTheory.pair_CASE_UNCURRY, pairTheory.ELIM_UNCURRY,
    supportedTraverseFalseTheory.supported_exists_false,
    supportedStmtTraverseFalseTheory.supported_stmt_exists_false] >>
  strip_tac >> rpt strip_tac >> first_x_assum drule >> simp[]
QED

Theorem lowering_deploy_write_single_root:
  ^lowering_deploy_write_single_root_statement
Proof
  simp[GSYM lower_vyper_deploy_unit_mods_singleton] >>
  MATCH_ACCEPT_TAC (full_beta deploy_unit_mods_write_roots)
QED
