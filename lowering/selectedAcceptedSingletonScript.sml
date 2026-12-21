(* Assemble one positional slot using its actual calldata decoder. *)
Theory selectedAcceptedSingleton
Ancestors
  decoderOriginAllocationFrame
  selectedAcceptedInterfaces entryPtrSeamRegister dispatchedDecoderTrace
  abiDecoderAppend abiDecoderCounters abiDecoderCode calldataRegistrationExec
  actualAllocExec venomInstIdsProps emitHelperProps exprSimProps
  calldataClampPtr calldataDynOwned venomMemDefs fragExec compileEnv arithmetic
  venomState words list venomInst finite_map fragGasPathFrameMem fragGasPathMem

Theorem selected_register_one:
  !ce env sf ty tv.
    selected_decoder_accepts ce env sf ty tv ==>
    selected_slot_accepts ce env sf ty tv
Proof
  rewrite_tac[selected_slot_accepts_def] >> rpt gen_tac >> disch_tac >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `compile_register_positional_args ce [(name,F,dyn,sz,di)] (4+ofs) st = (ce',last)` by
    (Cases_on `prim` >> gvs[registration_primitive_as_aggregate]) >>
  drule_all registration_aggregate_phases >>
  disch_then (qx_choosel_then [`buf`,`before_alloc`,`first`,`src`,`mid`]
    (MAP_EVERY ASSUME_TAC o CONJUNCTS)) >>
  drule_all registration_member_cuts >> strip_tac >>
  `dyn ==> abi_decode_load CALLDATALOAD (n2w (4+ofs) : bytes32) s = n2w delta /\
    4+delta < dimword (:256)` by simp[] >>
  drule_all registration_actual_argument_prepare_joint >>
  disch_then (qspecl_then [`tn`,`PG`,`G`]
    (qx_choosel_then [`ready`,`H`,`u`,`q`,`p`] strip_assume_tac)) >>
  `st.cs_next_id <= before_alloc.cs_next_id` by
    (Cases_on `dyn` >> asm_rewrite_tac [] >> decide_tac) >>
  `first.cs_next_id <= last.cs_next_id` by
    (drule abi_decoder_to_buf_code >>
     simp_tac (srw_ss()) [abiDecoderContractTheory.abi_decode_source_opcode_def,
       abi_decoder_code_def]) >>
  `first.cs_next_var <= last.cs_next_var` by
    (drule_then ACCEPT_TAC abi_decoder_variable_counter) >>
  `fresh_vars_wrt last ready` by
    (irule fresh_vars_wrt_mono >> qexists_tac `first` >> simp[]) >>
  `!id entry. FLOOKUP s.vs_allocas id = SOME entry ==>
    FLOOKUP ready.vs_allocas id = SOME entry` by
    (rpt strip_tac >>
     `id < st.cs_next_id` by
       (qpat_assum `!id entry. FLOOKUP s.vs_allocas id = SOME entry ==> _`
          (drule_then ACCEPT_TAC)) >>
     `id <> before_alloc.cs_next_id` by decide_tac >>
     qpat_assum `!id. id <> before_alloc.cs_next_id ==> _`
       (drule_then (fn th => pure_rewrite_tac [th])) >> first_assum ACCEPT_TAC) >>
  `srcpos < dimword (:256)` by (Cases_on `dyn` >> fs[]) >>
  `eval_operand src ready = SOME (n2w srcpos)` by metis_tac[] >>
  `w2n (n2w srcpos : bytes32) = srcpos` by
    (rewrite_tac[w2n_n2w] >> irule LESS_MOD >> first_assum ACCEPT_TAC) >>
  `cd_decode F ready.vs_call_ctx.cc_calldata tv (w2n (n2w srcpos : bytes32)) = SOME x` by
    metis_tac[] >>
  `compile_abi_decode_to_buf (Var q) src CALLDATALOAD (Lit 0w) (Lit 0w)
     (type_to_abi_dec_info sf ce ty) first = ((),last)` by metis_tac[] >>
  qpat_x_assum `selected_decoder_accepts ce env sf ty tv`
    (mp_tac o REWRITE_RULE [selected_decoder_accepts_def]) >>
  disch_then (qspecl_then [`first`, `last`, `last`, `ctx`, `fn`, `site`, `src`, `q`,
    `ready`, `n2w srcpos`, `p`, `before_alloc.cs_next_id`, `p`, `n`, `H`, `u`, `lo`, `PG`, `x`] mp_tac) >>
  (impl_tac >-
    (asm_rewrite_tac[eval_operand_def, LESS_EQ_REFL] >>
     rpt strip_tac >> TRY decide_tac >>
     TRY (qpat_assum `!id. first.cs_next_id <= id ==> FLOOKUP ready.vs_allocas id = NONE`
       (qspec_then `id` mp_tac)) >> gvs[eval_operand_def])) >>
  disch_then (qx_choose_then `t` (qx_choose_then `scratch`
    (qx_choose_then `Ht` (qx_choose_then `ut` strip_assume_tac)))) >>
  `!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,fn,PG)
    (s,G,tn) [] (OK t,Ht,ut)` by
    (rpt gen_tac >> irule dispatched_decoder_joint_then >>
     qexistsl_tac [`H`, `ready`, `u`] >> simp[]) >>
  `t.vs_initial_fmp = s.vs_initial_fmp /\
   t.vs_alloca_next + pending_alloca_size fn t <=
     s.vs_alloca_next + pending_alloca_size fn s` by
    (qpat_assum `!D explicit. gas_origin_ptr_path F _ (s,G,tn) [] (OK t,Ht,ut)`
       (qspecl_then [`ARB`,`{}`] assume_tac) >>
     drule_all decoder_origin_path_allocation_frame >> simp[NoAsms]) >>
  `ce' = ce with ce_vars updated_by (\m. m |+ (name,PtrVar (Var q) n))` by
    asm_rewrite_tac [] >>
  `MEM (mk_inst (st.cs_next_id + (if dyn then 6 else 1)) ALLOCA [Lit (n2w n)] [q])
    (fn_insts fn)` by
    (drule_all registration_singleton_owner_instruction >> disch_then ACCEPT_TAC) >>
  `!op. abi_decoder_operand_live st.cs_next_var op ==> eval_operand op t = eval_operand op s` by
    (rpt strip_tac >>
     `abi_decoder_operand_live first.cs_next_var op` by
       (irule abiDecoderReentryTheory.abi_decoder_operand_live_mono >>
        qexists_tac `st.cs_next_var` >> simp[]) >>
     metis_tac[]) >>
  `!id entry. FLOOKUP ready.vs_allocas id = SOME entry ==>
    FLOOKUP t.vs_allocas id = SOME entry` by
    (rpt strip_tac >> PairCases_on `entry` >> metis_tac[]) >>
  `!id entry. FLOOKUP t.vs_allocas id = SOME entry ==> id < last.cs_next_id` by
    (rpt strip_tac >> spose_not_then assume_tac >>
     `last.cs_next_id <= id /\ first.cs_next_id <= id` by decide_tac >>
     metis_tac[optionTheory.NOT_SOME_NONE]) >>
  `lookup_var q t = SOME (n2w p)` by
    (qpat_assum `!op. abi_decoder_operand_live first.cs_next_var op ==>
                     eval_operand op t = eval_operand op ready`
       (qspec_then `Var q` mp_tac) >>
     rewrite_tac[eval_operand_def] >> metis_tac[]) >>
  `fresh_vars_wrt limit t` by
    (irule fresh_vars_wrt_mono >> qexists_tac `last` >>
     conj_tac >- decide_tac >> first_assum ACCEPT_TAC) >>
  `val_footprint tv x <= n` by metis_tac[val_footprint_le] >>
  `s.vs_alloca_next <= t.vs_alloca_next` by decide_tac >>
  `!id entry. FLOOKUP s.vs_allocas id = SOME entry ==>
    FLOOKUP t.vs_allocas id = SOME entry` by metis_tac[] >>
  `FLOOKUP t.vs_allocas before_alloc.cs_next_id = SOME (p,n)` by
    (qpat_assum `!id entry. FLOOKUP ready.vs_allocas id = SOME entry ==> _` irule >>
     first_assum ACCEPT_TAC) >>
  `FLOOKUP t.vs_allocas (st.cs_next_id + (if dyn then 6 else 1)) = SOME (p,n)` by
    (qpat_assum `before_alloc.cs_next_id = _` (fn th => pure_rewrite_tac [GSYM th]) >>
     first_assum ACCEPT_TAC) >>
  qpat_x_assum `n = type_memory_size tv` SUBST_ALL_TAC >>
  qexistsl_tac [`t`, `Ht`, `ut`, `q`, `p`] >>
  `st.cs_next_id + (if dyn then 6 else 1) < last.cs_next_id` by
    (qpat_assum `before_alloc.cs_next_id = _` (fn th => pure_rewrite_tac [GSYM th]) >>
     decide_tac) >>
  asm_rewrite_tac [] >>
  (conj_tac >- suspend "old_local") >>
  suspend "allocation_size"
QED

Resume selected_register_one[old_local]:
  rpt gen_tac >> strip_tac >>
  `old < first.cs_next_id /\ old < last.cs_next_id /\ old <> before_alloc.cs_next_id` by
    decide_tac >>
  `FLOOKUP t.vs_allocas old = SOME (p0,n0)` by
    (qpat_assum `!id entry. FLOOKUP s.vs_allocas id = SOME entry ==>
                            FLOOKUP t.vs_allocas id = SOME entry` irule >>
     first_assum ACCEPT_TAC) >>
  `ptr_covers H u q0 ready n0` by metis_tac[] >>
  `p0 + n0 <= s.vs_alloca_next` by
    (qpat_assum `alloca_inv s` mp_tac >>
     rewrite_tac[alloca_inv_def, alloca_next_valid_def] >> metis_tac[]) >>
  `!mem. mem_agree_outside u.t_mem ready.vs_memory mem ==>
         val_in_memory tv0 v0 p0 mem` by
    (qpat_assum `!tv0 v0 p0. val_wf tv0 v0 /\ _ ==> _`
       (qspecl_then [`tv0`, `v0`, `p0`] mp_tac) >>
     (impl_tac >- (asm_rewrite_tac[] >> rpt strip_tac >> decide_tac)) >>
     disch_then ACCEPT_TAC) >>
  `not_fresh_at st q0` by
    (`eval_operand (Var q0) s = SOME (n2w p0)` by asm_rewrite_tac[eval_operand_def] >>
     qspecl_then [`st`,`s`,`Var q0`,`n2w p0`]
       mp_tac exprSimWordBuiltinsTheory.fresh_vars_wrt_not_fresh_at >>
     (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
     disch_then (qspec_then `q0` (ACCEPT_TAC o REWRITE_RULE []))) >>
  `abi_decoder_operand_live st.cs_next_var (Var q0)` by
    asm_rewrite_tac[calldata_operand_live_not_fresh] >>
  `abi_decoder_operand_live first.cs_next_var (Var q0)` by
    (irule abiDecoderReentryTheory.abi_decoder_operand_live_mono >>
     qexists_tac `st.cs_next_var` >> asm_rewrite_tac[]) >>
  `not_fresh_at first q0` by
    metis_tac[calldata_operand_live_not_fresh] >>
  `lookup_var q0 t = SOME (n2w p0) /\ lookup_var q0 ready = SOME (n2w p0)` by
    (qpat_assum `!op. abi_decoder_operand_live st.cs_next_var op ==>
                     eval_operand op t = eval_operand op s`
       (qspec_then `Var q0` mp_tac) >>
     qpat_assum `!op. abi_decoder_operand_live first.cs_next_var op ==>
                     eval_operand op t = eval_operand op ready`
       (qspec_then `Var q0` mp_tac) >>
     rewrite_tac[eval_operand_def] >> metis_tac[]) >>
  `FLOOKUP Ht q0 = FLOOKUP H q0 /\
   op_taint ut (Var q0) = op_taint u (Var q0)` by
    (qpat_assum `!name. not_fresh_at first name ==> _`
       (qspec_then `q0` mp_tac) >> asm_rewrite_tac[] >> strip_tac >>
     simp[ptrDisciplineTheory.op_taint_def]) >>
  drule_at (Pat `abi_decode_footprint_frame`) registration_owned_local_frame >>
  disch_then (drule_at (Pat `val_wf`)) >>
  disch_then (drule_at (Pat `ptr_covers`)) >>
  disch_then (drule_at (Pat `FLOOKUP _ _ = SOME (_,_)`)) >>
  disch_then (drule_at (Pat `op_taint _ _ = op_taint _ _`)) >>
  disch_then (drule_at (Pat `FLOOKUP _ _ = FLOOKUP _ _`)) >>
  disch_then (drule_at (Pat `!mem. mem_agree_outside tm memory mem ==> val_in_memory tv v p mem`)) >>
  disch_then (qspec_then `before_alloc.cs_next_id` mp_tac) >>
  disch_then (qspecl_then
    [`last.cs_next_id`, `type_memory_size tv`, `first.cs_next_id`, `p`] mp_tac) >>
  (impl_tac >- (asm_rewrite_tac[] >> decide_tac)) >>
  strip_tac >> asm_rewrite_tac[]
QED

Resume selected_register_one[allocation_size]:
  rpt strip_tac >>
  Cases_on `first.cs_next_id <= inst.inst_id /\ inst.inst_id < last.cs_next_id`
  >- (qpat_x_assum `!id q k. first.cs_next_id <= id /\ _ ==> _`
        (qspecl_then [`inst.inst_id`, `b`, `k`] mp_tac) >>
      (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
      `inst = ins` by metis_tac[fn_inst_ids_distinct_inj] >>
      `[Lit w] = [Lit 32w]` by metis_tac[] >>
      pop_assum mp_tac >> simp[dimword_def]) >>
  `FLOOKUP ready.vs_allocas inst.inst_id = SOME (b,k)` by
    (qpat_assum `!id. id < first.cs_next_id \/ last.cs_next_id <= id ==> _`
       (qspec_then `inst.inst_id` mp_tac) >>
     (impl_tac >- decide_tac) >> disch_tac >> metis_tac[]) >>
  Cases_on `inst.inst_id = before_alloc.cs_next_id`
  >- (`inst = mk_inst (st.cs_next_id + (if dyn then 6 else 1)) ALLOCA [Lit (n2w (type_memory_size tv))] [q]` by
        (irule fn_inst_ids_distinct_inj >>
         (conj_tac >-
           (qpat_assum `before_alloc.cs_next_id = _`
              (fn th => pure_rewrite_tac [GSYM th]) >>
            simp_tac (srw_ss()) [venomInstTheory.mk_inst_def,
              ASSUME ``inst.inst_id = before_alloc.cs_next_id``])) >>
         qexists_tac `fn` >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
      `inst.inst_operands = [Lit (n2w (type_memory_size tv))]` by
        (pop_assum SUBST1_TAC >> simp_tac (srw_ss()) [venomInstTheory.mk_inst_def]) >>
      `k = type_memory_size tv` by metis_tac[optionTheory.SOME_11, pairTheory.PAIR_EQ] >>
      `[Lit w] = [Lit (n2w (type_memory_size tv))]` by metis_tac[] >>
      pop_assum mp_tac >> rewrite_tac[CONS_11, operand_11] >>
      disch_then SUBST1_TAC >> asm_rewrite_tac[w2n_n2w] >>
      sym_tac >> irule LESS_MOD >> first_assum ACCEPT_TAC) >>
  `FLOOKUP s.vs_allocas inst.inst_id = SOME (b,k)` by metis_tac[] >>
  qpat_x_assum `!inst w b k. MEM inst _ /\ _ ==> k = w2n w`
    (qspecl_then [`inst`, `w`, `b`, `k`] mp_tac) >> asm_rewrite_tac[]
QED

Finalise selected_register_one
