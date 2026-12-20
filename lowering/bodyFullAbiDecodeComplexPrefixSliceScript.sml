Theory bodyFullAbiDecodeComplexPrefixSlice
Ancestors
  bodyFullHashKeccakFixed[qualified,ignore_grammar]
  exprSimWordBuiltins[qualified,ignore_grammar]
  bodyPtrBopScalarOutcome
  bodyFullAbiDecodeInterface bodyFullAbiDecodeFiniteGuard
  bodyFullAbiDecodeBytesArithmetic abiDecodePtrPrims abiDecoderAppend abiDecoderRange
  abiDecoderCoherence abiDecoderMemberInfos vyperABI valueEncoding
  abiDecoderReentry bodyPtrTypeBuiltinsBounds loweringStateRelDefs
  emitHelper compileEnv emitHelperProps exprLowering exprLoweringProps abiEncoder venomExecSemantics
  venomInst venomState words list rich_list finite_map
  bodyFullAbiDecodeScalarObserved bodyPtrBopScalarSeq
  bodyPtrBopScalarDynamic genBlockSim fragExec fragGasOriginPtr fragGasPathPtr
  fragGasPath gasPathPtrExec stateFrame bodyFullAbiDecodeLeafCases
  bodyFullAbiDecodeComplexPrefix bodyFullAbiDecodeFiniteObserved externalEntryShape
Libs
  bodyFullAbiDecodeComplexPrefixSyntaxLib

Theorem abi_decode_complex_prefix_observed_slice:
  !finish.
  (!off. eval_operand src s = SOME (n2w off) /\ off < dimword (:256) ==>
     off + FOLDR (\(_,asz,_) acc. asz+acc) 0 infos < dimword (:256)) /\
  (^guarded_to_buf_entry) dst src opc base_op hi (DecComplex dyn infos)
    env sf ty tv live protected start finish s G tn d ==>
  (?t Gf tnf. (!H. V H ==> gas_origin_ptr_path F
    (DF H,lo,explicit,ctx,fn,PG) (s,G,tn) [] (Abort Revert_abort t,Gf,tnf)) /\
    (!obs. fn_has_code start finish obs ==> gas_path ctx obs s 0 (Abort Revert_abort t)) /\
    (?e sm sb.
      emit_op ADD [src;Lit (n2w (FOLDR (\(_,asz,_) acc. asz+acc) 0 infos))]
        start = (e,sm) /\
      compile_abi_decode_end_check e hi sm = ((),sb) /\
      cs_extends start sb /\ cs_extends sb finish /\
      (!obs. fn_has_code start sb obs ==> gas_path ctx obs s 0 (Abort Revert_abort t)))) \/
  (?env' sf' tys tvs e sm sb t Gf tnf.
    infos = abi_decoder_member_infos sf' ce tys /\
    type_memory_size tv = SUM (MAP (type_memory_bytes ce) tys) /\
    emit_op ADD [src;Lit (n2w (SUM (MAP (abi_embedded_static_size ce.ce_struct_fields) tys)))]
      start = (e,sm) /\
    compile_abi_decode_end_check e hi sm = ((),sb) /\
    (!H. V H ==> gas_origin_ptr_path F
      (DF H,lo,explicit,ctx,fn,PG) (s,G,tn) [] (OK t,Gf,tnf)) /\
    (!x. not_fresh_at start x ==>
      lookup_var x t = lookup_var x s /\ FLOOKUP Gf x = FLOOKUP G x /\
      op_taint tnf (Var x) = op_taint tn (Var x)) /\
    (^empty_member_entry) dst src opc base_op hi infos env' sf' tys tvs live protected
      sb finish t Gf tnf d /\
    (!obs. fn_has_code start sb obs ==> gas_path ctx obs s 0 (OK t)) /\
    (!i. i < lo ==> mem_bytes_at i 1 t.vs_memory =
       mem_bytes_at i 1 s.vs_memory /\
       (i IN tnf.t_mem ==> i IN tn.t_mem)) /\
    tnf.t_mem = tn.t_mem /\ t.vs_allocas = s.vs_allocas)
Proof
  BETA_TAC >> gen_tac >>
  disch_then (fn th =>
    mp_tac (MATCH_MP (SPEC_ALL (BETA_RULE
      bodyFullAbiDecodeComplexPrefixTheory.abi_decode_complex_prefix_raw_endpoint_effect)) th) >>
    map_every assume_tac (CONJUNCTS th)) >>
  disch_then (DISJ_CASES_THEN2 strip_assume_tac
    (REPEAT_TCL CHOOSE_THEN (map_every assume_tac o CONJUNCTS)))
  >- suspend "reject" >>
  qpat_x_assum `?raw. run_inst_seq _ _ = OK raw /\ _` strip_assume_tac >>
  suspend "success"
QED

Resume abi_decode_complex_prefix_observed_slice[reject]:
  `cs_extends start sb` by
    (irule cs_extends_trans >> qexists_tac `sm` >>
     conj_tac
     >- (drule exprSimAccountsTheory.emit_op_extends_next_var >> simp[]) >>
     drule compile_abi_decode_end_check_fragment_shape >> strip_tac >>
     irule cs_extends_same_block >> fs[inst_extends_def, IS_PREFIX_APPEND]) >>
  `cs_extends sb finish'` by
    (`compile_abi_decode_to_buf dst src MLOAD base_op hi (DecComplex dyn infos)
        start = ((),finish')` by metis_tac[] >>
     `hi <> Lit 0w` by
       (qpat_assum `?sp hp off h ib isz. src = Var sp /\ hi = Var hp /\ _`
          (qx_choosel_then [`sp`,`hp`,`off`,`h`,`ib`,`isz`] strip_assume_tac) >>
        simp[]) >>
     drule_all abi_decode_complex_memory_bounded_split >> strip_tac >>
     `sb = sb'` by gvs[] >>
     metis_tac[cj 2 cs_appends_abi_decode_mutual, cs_appends_def]) >>
  `fn_has_code start sb fn` by metis_tac[fn_has_code_split] >>
  drule_all abi_decode_complex_memory_header_shape >> strip_tac >>
  `?B. bop_scalar_seq {x | not_fresh_at start x}
    {src;hi;Lit (n2w (FOLDR (\(_,asz,_) acc. asz+acc) 0 infos))}
    (emitted_insts start sb) B` by
    (irule abi_decode_complex_memory_header_scalar >>
     conj_tac >- simp[] >>
     goal_assum (drule_at Any) >> goal_assum (drule_at Any) >> simp[]) >>
  pop_assum strip_assume_tac >>
  `sb.cs_current_insts = start.cs_current_insts ++ emitted_insts start sb` by
    fs[inst_extends_def] >>
  drule bop_scalar_seq_opcodes >> strip_tac >>
  `EVERY (\i. i.inst_opcode <> GAS /\ i.inst_opcode <> INVOKE /\
             ~is_terminator i.inst_opcode) (emitted_insts start sb)` by
    fs[EVERY_MEM] >>
  `!obs. fn_has_code start sb obs ==> gas_path ctx obs s 0 (Abort Revert_abort t)` by
    (qpat_assum `?H. V H` strip_assume_tac >>
     qpat_assum `!H. V H ==> gas_origin_ptr_path F _ _ _ (Abort Revert_abort t,_,_)`
       (drule_then assume_tac) >>
     qpat_assum `gas_origin_ptr_path _ _ (s,G,tn) [] (Abort Revert_abort t,Gf,tnf)`
       (fn th =>
         let val dead = fst (pairSyntax.dest_pair (List.nth (snd (strip_comb (concl th)), 1)))
         in mp_tac (INST [mk_var ("D",type_of dead) |-> dead]
           (Q.INST [`sa` |-> `start`, `code` |-> `emitted_insts start sb`,
             `t` |-> `raw`, `r` |-> `t`, `sb` |-> `sb`, `fn` |-> `fn`]
             abi_decode_revert_observed))
         end) >>
     (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
     disch_then ACCEPT_TAC) >>
  disj1_tac >> qexistsl_tac [`t`, `Gf`, `tnf`] >>
  conj_tac >- asm_rewrite_tac[] >>
  conj_tac
  >- (rpt strip_tac >> metis_tac[fn_has_code_split]) >>
  qexistsl_tac [`e`, `sm`, `sb`] >> asm_rewrite_tac[]
QED

Resume abi_decode_complex_prefix_observed_slice[success]:
  drule_all abi_decode_complex_memory_header_shape >> strip_tac >>
  `?B. bop_scalar_seq {x | not_fresh_at start x}
    {src;hi;Lit (n2w (SUM (MAP (abi_embedded_static_size ce.ce_struct_fields) tys)))}
    (emitted_insts start sb) B` by
    (irule abi_decode_complex_memory_header_scalar >>
     conj_tac >- simp[] >>
     goal_assum (drule_at Any) >> goal_assum (drule_at Any) >> simp[]) >>
  pop_assum strip_assume_tac >>
  `t.vs_allocas = s.vs_allocas /\ t.vs_memory = s.vs_memory` by
    (drule_all bop_scalar_seq_runtime_frame >> strip_tac >>
     simp[] >> qpat_x_assum `raw = s with vs_vars := _` (fn th => once_rewrite_tac[th]) >> simp[]) >>
  `!obs. fn_has_code start sb obs ==> gas_path ctx obs s 0 (OK t)` by
    (qpat_assum `t = _` (fn th => once_rewrite_tac[th]) >>
     `sb.cs_current_insts = start.cs_current_insts ++ emitted_insts start sb` by
       gvs[inst_extends_def] >>
     drule bop_scalar_seq_opcodes >> strip_tac >>
     `EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode)
        (emitted_insts start sb)` by
       (qpat_assum `EVERY _ (emitted_insts start sb)` mp_tac >>
        POP_ASSUM_LIST (K ALL_TAC) >> simp[EVERY_MEM] >> metis_tac[]) >>
     `LENGTH (FILTER (\i. i.inst_opcode = GAS) (emitted_insts start sb)) = 0` by
       (qpat_assum `EVERY (\i. _ /\ _ /\ i.inst_opcode <> GAS) _` mp_tac >>
        POP_ASSUM_LIST (K ALL_TAC) >> simp[EVERY_MEM, FILTER_EQ_NIL] >> metis_tac[]) >>
     rpt strip_tac >>
     drule_all bodyFullAbiDecodeFiniteObservedTheory.abi_decode_finite_success_observed >>
     disch_then (qspec_then `ctx` mp_tac) >> simp[]) >>
  disj2_tac >>
  qexistsl_tac [`env'`, `sf'`, `tys`, `tvs`, `e`, `sm`, `sb`, `t`, `Gf`, `tnf`] >>
  asm_rewrite_tac[]
QED

Finalise abi_decode_complex_prefix_observed_slice
