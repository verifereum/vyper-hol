Theory o2Mem2VarPtrRowScratch
Ancestors
  ptrStaticDiscipline
  o2PtrRow mem2varDefs venomWf
  o2Mem2VarPtrKeepScratch mem2varProofs mem2varBlockSimHelpers
  mem2varSupplyIdEquiv venomRunIdEquiv venomExecSemantics ptrDiscipline
  venomInst unitShapeDefs fmpRestoreCheck pointerConfinedDefs memLocDefs
  dfgAnalysisProps o1LowerDloadClosure list pred_set

Definition m2v_input_ok_def:
  m2v_input_ok fn <=>
    m2v_promotable_wf fn /\ m2v_fresh_names_disjoint fn /\
    m2v_promo_sizes_bounded fn /\ m2v_return_size_bounded fn
End

Triviality m2v_supply_inst_cases:
  m2v_transform_function_supply s fn = SOME (out,s') /\
  MEM j (fn_insts out) ==>
  ?i. MEM i (fn_insts fn) /\
      (nonalloc_id_eq j i \/
       (?ao pvar sz len.
          MEM (ao,pvar,sz) (m2v_promo_list fn) /\
          i.inst_opcode = RETURN /\ i.inst_operands = [Var ao; len] /\
          j.inst_opcode = MSTORE /\ j.inst_operands = [Var ao; Var pvar] /\
          j.inst_outputs = []) \/
       (?ao pvar sz a.
          MEM (ao,pvar,sz) (m2v_promo_list fn) /\
          i.inst_opcode = MSTORE /\ i.inst_operands = [Var ao; a] /\
          j.inst_opcode = ASSIGN /\ j.inst_operands = [a] /\
          j.inst_outputs = [pvar]) \/
       (?ao pvar sz.
          MEM (ao,pvar,sz) (m2v_promo_list fn) /\ i.inst_opcode = MLOAD /\
          j.inst_opcode = ASSIGN /\ j.inst_operands = [Var pvar] /\
          j.inst_outputs = i.inst_outputs))
Proof
  strip_tac >> drule m2v_supply_member >> strip_tac >>
  qpat_x_assum `!j. MEM j (fn_insts out) ==> _` drule >> strip_tac >>
  drule m2v_rewrite_ptr_cases >> strip_tac >>
  qexists_tac `i` >> fs[nonalloc_id_eq_def] >> metis_tac[]
QED

Triviality m2v_fresh_output:
  m2v_fresh_names_disjoint fn /\ MEM i (fn_insts fn) /\
  MEM v i.inst_outputs ==> v NOTIN m2v_fresh_vars fn
Proof
  simp[m2v_fresh_names_disjoint_def] >> metis_tac[]
QED

Triviality m2v_supply_obs_back:
  m2v_transform_function_supply s fn = SOME (out,s') /\
  m2v_fresh_names_disjoint fn /\ fn_obs out v ==>
  fn_obs fn v \/ v IN m2v_fresh_vars fn
Proof
  strip_tac >>
  `!f v. fn_obs f v ==> f = out ==>
      v NOTIN m2v_fresh_vars fn ==> fn_obs fn v`
    suffices_by metis_tac[] >>
  qpat_x_assum `fn_obs out v` kall_tac >>
  ho_match_mp_tac fn_obs_ind >> rpt strip_tac >> gvs[] >>
  drule_all m2v_supply_inst_cases >> strip_tac >>
  gvs[nonalloc_id_eq_def]
  >- (irule (cj 1 fn_obs_rules) >> qexists_tac `i` >> simp[])
  >- (irule (cj 1 fn_obs_rules) >> qexists_tac `i` >> simp[])
  >- metis_tac[m2v_promo_list_in_fresh_vars]
  >- (irule (cj 2 fn_obs_rules) >> qexists_tac `i` >> simp[])
  >- metis_tac[cj 3 fn_obs_rules, m2v_fresh_output]
  >- (irule (cj 1 fn_obs_rules) >> qexists_tac `i` >> simp[])
  >- metis_tac[m2v_promo_list_in_fresh_vars] >>
  metis_tac[cj 3 fn_obs_rules, m2v_fresh_output]
QED

Triviality phi_ptr_ok_insts:
  phi_ptr_ok P fn <=>
  !i. MEM i (fn_insts fn) /\ i.inst_opcode = PHI /\
      (?v. MEM (Var v) i.inst_operands /\ v IN fn_pv P fn) ==>
      (!op. MEM op i.inst_operands ==> (?v. op = Var v) \/ (?l. op = Label l)) /\
      ((?w. MEM w i.inst_outputs /\ fn_obs fn w) ==>
       !v. MEM (Var v) i.inst_operands ==> v IN fn_pv P fn)
Proof
  simp[phi_ptr_ok_def, fn_insts_def, MEM_fn_insts_blocks_iff] >> simp[IN_DEF] >>
  metis_tac[]
QED

Triviality m2v_supply_phi_ptr_ok:
  m2v_transform_function_supply s fn = SOME (out,s') /\
  m2v_fresh_names_disjoint fn /\ phi_ptr_ok P fn /\
  fn_pv P out = fn_pv P fn ==> phi_ptr_ok P out
Proof
  simp[phi_ptr_ok_insts] >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  drule_all m2v_supply_inst_cases >> strip_tac >>
  gvs[nonalloc_id_eq_def] >>
  `!w. MEM w i.inst_outputs /\ fn_obs out w ==> fn_obs fn w` by
    (rpt strip_tac >> drule_all m2v_supply_obs_back >>
     metis_tac[m2v_fresh_output]) >>
  metis_tac[IN_DEF]
QED

Triviality m2v_supply_filter_inst:
  v NOTIN m2v_fresh_vars fn /\
  (MEM v i.inst_outputs ==> i.inst_opcode = DALLOCA) ==>
  FILTER (\j. MEM v j.inst_outputs)
    (FST (m2v_rewrite_inst_supply (m2v_promo_list fn) s i)) =
  FILTER (\j. MEM v j.inst_outputs) [i]
Proof
  strip_tac >> simp[m2v_rewrite_inst_supply_def] >> CASE_TAC >> simp[] >>
  PairCases_on `x` >> drule FIND_MEM >> strip_tac >>
  rename1 `MEM (ao,pvar,sz) (m2v_promo_list fn)` >>
  `v <> pvar` by metis_tac[m2v_promo_list_in_fresh_vars] >>
  simp[m2v_promote_inst_supply_def, m2v_promote_inst_def] >>
  rpt (CASE_TAC >> gvs[])
QED

Triviality m2v_supply_filter_insts:
  !is s js s'.
    v NOTIN m2v_fresh_vars fn /\
    EVERY (\i. MEM v i.inst_outputs ==> i.inst_opcode = DALLOCA) is /\
    m2v_rewrite_insts_supply (m2v_promo_list fn) s is = (js,s') ==>
    FILTER (\j. MEM v j.inst_outputs) js =
    FILTER (\j. MEM v j.inst_outputs) is
Proof
  Induct >> simp[m2v_rewrite_insts_supply_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `m2v_rewrite_inst_supply (m2v_promo_list fn) s h` >>
  rename1 `m2v_rewrite_inst_supply _ s h = (head,s1)` >>
  Cases_on `m2v_rewrite_insts_supply (m2v_promo_list fn) s1 is` >>
  gvs[FILTER_APPEND_DISTRIB] >>
  qpat_x_assum `!s js s'. _` drule >> strip_tac >>
  mp_tac (Q.INST [`i` |-> `h`] m2v_supply_filter_inst) >>
  Cases_on `MEM v h.inst_outputs` >> simp[]
QED

Triviality m2v_supply_filter_blocks:
  !bbs s bbs' s'.
    v NOTIN m2v_fresh_vars fn /\
    EVERY (\i. MEM v i.inst_outputs ==> i.inst_opcode = DALLOCA)
      (fn_insts_blocks bbs) /\
    m2v_rewrite_blocks_supply (m2v_promo_list fn) s bbs = (bbs',s') ==>
    FILTER (\j. MEM v j.inst_outputs) (fn_insts_blocks bbs') =
    FILTER (\j. MEM v j.inst_outputs) (fn_insts_blocks bbs)
Proof
  Induct >> simp[m2v_rewrite_blocks_supply_def, fn_insts_blocks_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `m2v_rewrite_insts_supply (m2v_promo_list fn) s h.bb_instructions` >>
  rename1 `m2v_rewrite_insts_supply _ s h.bb_instructions = (is,s1)` >>
  Cases_on `m2v_rewrite_blocks_supply (m2v_promo_list fn) s1 bbs` >>
  gvs[fn_insts_blocks_def, FILTER_APPEND_DISTRIB, EVERY_APPEND] >>
  metis_tac[m2v_supply_filter_insts]
QED

Triviality m2v_supply_filter_dalloca:
  m2v_transform_function_supply s fn = SOME (out,s') /\
  m2v_fresh_names_disjoint fn /\
  FILTER (\i. MEM v i.inst_outputs) (fn_insts fn) = [allocation] /\
  allocation.inst_opcode = DALLOCA ==>
  FILTER (\i. MEM v i.inst_outputs) (fn_insts out) = [allocation]
Proof
  strip_tac >>
  `!i. MEM i (fn_insts fn) /\ MEM v i.inst_outputs <=> i = allocation` by
    (gen_tac >> qpat_assum `FILTER _ _ = [_]` (mp_tac o AP_TERM “MEM (i:instruction)”) >>
     simp[MEM_FILTER, CONJ_COMM]) >>
  `v NOTIN m2v_fresh_vars fn` by metis_tac[m2v_fresh_output] >>
  `EVERY (\i. MEM v i.inst_outputs ==> i.inst_opcode = DALLOCA)
      (fn_insts fn)` by (simp[EVERY_MEM] >> metis_tac[]) >>
  qpat_x_assum `m2v_transform_function_supply _ _ = _` mp_tac >>
  simp[m2v_transform_function_supply_def, m2v_transform_function_supply_checked_def,
       m2v_transform_function_supply_raw_def] >>
  Cases_on `m2v_promo_sizes_bounded fn` >> simp[] >>
  Cases_on `m2v_rewrite_blocks_supply (m2v_promo_list fn) s fn.fn_blocks` >>
  simp[] >> strip_tac >> gvs[fn_insts_def] >>
  metis_tac[m2v_supply_filter_blocks]
QED

Triviality m2v_supply_pre_fmp_syntax:
  m2v_transform_function_supply s fn = SOME (out,s') /\
  m2v_fresh_names_disjoint fn /\ pre_fmp_syntax_ok fn ==>
  pre_fmp_syntax_ok out
Proof
  simp[pre_fmp_syntax_ok_def, EVERY_MEM] >> strip_tac >> gen_tac >> strip_tac >>
  drule_all m2v_supply_inst_cases >> strip_tac >> gvs[nonalloc_id_eq_def] >>
  simp[pre_fmp_opcode_def] >>
  qpat_x_assum `!i. MEM i (fn_insts fn) ==> _` drule >> strip_tac
  >- fs[pre_fmp_opcode_def] >>
  Cases_on `i.inst_operands` >> fs[] >>
  rename1 `i.inst_operands = op::ops` >>
  Cases_on `ops` >> fs[] >>
  Cases_on `op` >> fs[] >>
  rename1 `i.inst_operands = [Var v]` >>
  Cases_on `FILTER (\j. MEM v j.inst_outputs) (fn_insts fn)` >> fs[] >>
  rename1 `FILTER _ (fn_insts fn) = allocation::rest` >>
  Cases_on `rest` >> fs[] >>
  drule_all m2v_supply_filter_dalloca >> simp[]
QED

Triviality m2v_supply_affine:
  m2v_transform_function_supply s fn = SOME (out,s') /\
  fn_pv P out = fn_pv P fn /\ affine_pointer_ops fn (ptr_roots P fn) ==>
  affine_pointer_ops out (ptr_roots P out)
Proof
  simp[affine_pointer_ops_def, GSYM fn_pv_def] >> strip_tac >>
  rpt strip_tac >>
  `MEM inst (fn_insts out)` by
    (simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  drule_all m2v_supply_inst_cases >> strip_tac >> gvs[nonalloc_id_eq_def] >>
  fs[fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]
QED

Triviality m2v_inserted_store_ptr_use:
  j.inst_opcode = MSTORE /\ j.inst_operands = [Var ao; Var pvar] /\
  pvar NOTIN pv ==> ptr_use_o2_ok P pv j
Proof
  simp[ptr_use_o2_ok_def, ptr_addr_only_def, is_pointer_preserving_op_def,
       mem_write_ops_def, mem_read_ops_def] >>
  rpt strip_tac >> gvs[] >> Cases_on `ao = pvar` >> fs[]
QED

Triviality m2v_supply_opcode:
  m2v_transform_function_supply s fn = SOME (out,s') /\
  m2v_fresh_names_disjoint fn /\ fn_pv P out = fn_pv P fn /\ o2_ptr_ok P fn /\
  MEM j (fn_insts out) ==>
  j.inst_opcode <> BUMP /\
  ((j.inst_opcode = SETFMP /\ pre_fmp_syntax_ok out) \/
   j.inst_opcode <> MEMTOP /\ j.inst_opcode <> DRET /\
   j.inst_opcode <> GETFMP /\ j.inst_opcode <> SETFMP /\
   j.inst_opcode <> RETFMP /\ j.inst_opcode <> FMP_PARAM /\
   ((j.inst_opcode = ISTORE \/ j.inst_opcode = ILOAD) ==>
    !v. MEM (Var v) j.inst_operands ==> v NOTIN fn_pv P out) /\
   ptr_use_o2_ok P (fn_pv P out) j)
Proof
  strip_tac >> drule_all m2v_supply_inst_cases >> strip_tac >>
  gvs[nonalloc_id_eq_def]
  >- (`ptr_use_o2_ok P (fn_pv P fn) j <=> ptr_use_o2_ok P (fn_pv P fn) i` by
        simp[ptr_use_o2_ok_def, ptr_addr_only_def, decode_invoke_def,
             mem_read_ops_def, mem_write_ops_def] >>
      qpat_x_assum `o2_ptr_ok P fn`
        (mp_tac o cj 2 o REWRITE_RULE [o2_ptr_ok_def]) >>
      disch_then (qspec_then `i` mp_tac) >> simp[] >>
      Cases_on `i.inst_opcode = SETFMP` >> simp[] >>
      strip_tac >> drule_all m2v_supply_pre_fmp_syntax >> simp[])
  >- (simp[] >> irule m2v_inserted_store_ptr_use >>
      metis_tac[m2v_fresh_names_untracked]) >>
  simp[ptr_use_o2_ok_def, is_pointer_preserving_op_def]
QED

Triviality m2v_promo_write_offset:
  MEM (ao,pvar,sz) (m2v_promo_list fn) ==>
  ?i ops. MEM i (fn_insts fn) /\ mem_write_ops i = SOME ops /\
          ops.iao_ofst = Var ao
Proof
  disch_then (mp_tac o MATCH_MP (SPEC_ALL m2v_promo_list_can_promote)) >>
  simp[m2v_can_promote_alloca_def, EXISTS_MEM, EVERY_MEM] >> strip_tac >>
  rename1 `i.inst_opcode = MSTORE` >>
  drule dfg_build_function_uses_sound >> strip_tac >>
  qpat_x_assum `!i. _ ==> m2v_is_pointer_use _ i` drule >> strip_tac >>
  qexists_tac `i` >>
  fs[m2v_is_pointer_use_def, MEM_operand_vars_eq_Var] >>
  Cases_on `i.inst_operands` >> fs[] >>
  rename1 `i.inst_operands = dst::rest` >>
  Cases_on `rest` >> fs[] >>
  rename1 `i.inst_operands = dst::value::rest` >>
  Cases_on `rest` >> gvs[mem_write_ops_def]
QED

Triviality m2v_supply_write_offset:
  m2v_transform_function_supply s fn = SOME (out,s') /\
  MEM j (fn_insts out) /\ mem_write_ops j = SOME ops /\ ops.iao_ofst = Var v ==>
  ?i ops'. MEM i (fn_insts fn) /\ mem_write_ops i = SOME ops' /\
           ops'.iao_ofst = Var v
Proof
  strip_tac >> drule_all m2v_supply_inst_cases >> strip_tac >>
  gvs[nonalloc_id_eq_def]
  >- (`mem_write_ops j = mem_write_ops i` by
        simp[NoAsms, mem_write_ops_def, ASSUME (Term `j.inst_opcode = i.inst_opcode`),
             ASSUME (Term `j.inst_operands = i.inst_operands`)] >>
      metis_tac[])
  >- (rename1 `j.inst_operands = [Var ao; Var pvar]` >>
      `(THE (mem_write_ops j)).iao_ofst = Var ao` by
        simp[NoAsms, mem_write_ops_def, ASSUME (Term `j.inst_opcode = MSTORE`),
             ASSUME (Term `j.inst_operands = [Var ao; Var pvar]`)] >>
      gvs[] >> drule m2v_promo_write_offset >> metis_tac[]) >>
  fs[mem_write_ops_def]
QED

Theorem m2v_supply_o2_ptr_ok:
  m2v_transform_function_supply s fn = SOME (fn',s') /\
  m2v_input_ok fn /\ wf_ssa fn /\ o2_ptr_ok P fn ==>
  o2_ptr_ok P fn'
Proof
  strip_tac >>
  `m2v_fresh_names_disjoint fn` by fs[m2v_input_ok_def] >>
  `(!inst a u. MEM inst (fn_insts fn) /\ inst.inst_opcode = MSTORE /\
      inst.inst_operands = [a; Var u] ==> u NOTIN fn_pv P fn) /\
    (!ao pvar sz. MEM (ao,pvar,sz) (m2v_promo_list fn) ==>
      pvar NOTIN fn_pv P fn)` by
    metis_tac[o2_ptr_ok_mstore_value_untracked, m2v_fresh_names_untracked] >>
  `alloca_roots fn' = alloca_roots fn /\ ptr_roots P fn' = ptr_roots P fn` by
    metis_tac[m2v_supply_roots] >>
  `!roots. roots SUBSET ptr_roots P fn ==>
      pointer_derived_vars fn' roots = pointer_derived_vars fn roots` by
    (gen_tac >> strip_tac >> mp_tac m2v_supply_derived >>
     simp[] >> impl_tac >- metis_tac[] >> simp[]) >>
  `fn_pv P fn' = fn_pv P fn` by simp[fn_pv_def] >>
  `fn'.fn_forced_alloc_positions = fn.fn_forced_alloc_positions` by
    (drule m2v_supply_id_eq_raw >>
     simp[ir_function_component_equality, m2v_transform_function_raw_def]) >>
  `phi_ptr_ok P fn'` by metis_tac[o2_ptr_ok_def, m2v_supply_phi_ptr_ok] >>
  `affine_pointer_ops fn' (ptr_roots P fn')` by
    metis_tac[o2_ptr_ok_def, m2v_supply_affine] >>
  `alloca_roots fn SUBSET ptr_roots P fn` by simp[ptr_roots_def, SUBSET_DEF] >>
  `pointer_derived_vars fn' (alloca_roots fn') =
    pointer_derived_vars fn (alloca_roots fn) /\
    pointer_derived_vars fn' (ptr_roots P fn' DIFF alloca_roots fn') =
    pointer_derived_vars fn (ptr_roots P fn DIFF alloca_roots fn)` by
    (conj_tac
     >- (qpat_assum `!r. r SUBSET _ ==> _`
           (qspec_then `alloca_roots fn` mp_tac) >> simp[]) >>
     qpat_assum `!r. r SUBSET _ ==> _`
       (qspec_then `ptr_roots P fn DIFF alloca_roots fn` mp_tac) >> simp[]) >>
  simp[o2_ptr_ok_def] >> rpt conj_tac
  >- fs[o2_ptr_ok_def]
  >- (gen_tac >> strip_tac >> drule_all m2v_supply_opcode >> simp[]) >>
  rpt strip_tac >> drule_all m2v_supply_write_offset >> strip_tac >>
  qpat_x_assum `o2_ptr_ok P fn` (mp_tac o cj 5 o REWRITE_RULE [o2_ptr_ok_def]) >>
  metis_tac[]
QED
