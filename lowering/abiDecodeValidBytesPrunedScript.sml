(* Join the successful bounded MLOAD bytes phases before variable replay. *)
Theory abiDecodeValidBytesPruned
Ancestors
  abiDecodeValidArrayHeader abiDecodeValidBytesTail abiDecoderValidBytes
  abiDecoderBytesLoadFirstPrefix abiDecoderBytesMemoryTailShape
  abiDecoderBytesPrefix abiDecoderBytesPhases assignTuplePtrCopyLen abiDecoderContract
  abiDecodePtrMemberFrame assignTuplePtrLocalBytesCopy fragExecMem fragGasSeqPtr
  bodyPtrDefs ptrDiscipline loweringStateRelDefs valueCopy
  emitHelperProps exprLoweringProps compileEnv freshWrites
  venomState venomExecSemantics venomInst vyperTypeABI contractABI
  words list pred_set finite_map arithmetic

Theorem abi_decode_valid_bytes_pruned_certificate:
  compile_abi_decode_to_buf (Var dst) pos MLOAD (Var src) hi
    (DecBytestring n) sa = ((),en) /\
  abi_decoder_valid_bytes_pre n at bs payload sa pos (Var dst)
    MLOAD (Var src) hi B p d s /\
  run_inst_seq (emitted_insts sa en) s = OK raw /\
  hi <> Lit 0w /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ not_fresh_at sa src /\ not_fresh_at sa dst /\
  (!x. MEM (Var x) [pos;hi] ==> not_fresh_at sa x) /\
  abi_decode_ptr_window G tn s src (n2w B) L /\
  ptr_covers G tn dst s cap /\ eval_operand hi s = SOME (n2w L) /\
  op_prov G pos = NONE /\ op_taint tn pos = {} /\
  op_prov G hi = NONE /\ op_taint tn hi = {} /\
  32+contractABI$ceil32 n <= cap /\
  B+L < dimword(:256) /\ d+cap < dimword(:256) /\
  B+L <= s.vs_alloca_next /\ d+cap <= s.vs_alloca_next /\
  regions_disjoint B L d cap ==>
  ?Gf tf.
    run_inst_seq_mem_ok (emitted_insts sa en) s /\
    inst_seq_ptr
      <| d_stor := K (K {}); d_trans := K (K {}); d_imm := K {}; d_ret := K {} |>
      0 ctx fn PG G tn (emitted_insts sa en) s Gf tf /\
    abi_decode_ptr_window Gf tf raw src (n2w B) L /\
    ptr_covers Gf tf dst raw cap /\
    abi_decode_ptr_window Gf tf raw dst (n2w d) (32+contractABI$ceil32 (LENGTH payload)) /\
    (!x. not_fresh_at sa x ==> lookup_var x raw = lookup_var x s /\
       FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x)) /\
    tf.t_stor = tn.t_stor /\ tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
    mem_agree_outside {i | d <= i /\ i < d+(32+contractABI$ceil32 (LENGTH payload))}
      raw.vs_memory s.vs_memory /\
    (!i. ~(d <= i /\ i < d+(32+contractABI$ceil32 (LENGTH payload))) ==>
          (i IN tf.t_mem <=> i IN tn.t_mem))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule abi_decoder_valid_bytes_facts >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `L < dimword(:256)` by decide_tac >>
  `p+32+LENGTH payload <= L` by
    (qpat_x_assum `hi = Lit 0w \/ ?h. _` mp_tac >> simp[n2w_11] >>
     rpt strip_tac >> gvs[] >> decide_tac) >>
  qhdtm_assum `abi_decoder_valid_bytes_pre`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [abi_decoder_valid_bytes_pre_def]) >>
  `lookup_var dst s = SOME (n2w d)` by fs[eval_operand_def] >>
  `32+contractABI$ceil32 (LENGTH payload) <= cap` by
    (drule ceil32_mono >> decide_tac) >>
  `?addr c1 cnt c2 cm.
    compile_abi_dec_addr (Var src) pos sa = (addr,c1) /\
    abi_decode_count_guard MLOAD addr n c1 = (cnt,c2) /\
    abi_decode_bytes_end_guard pos cnt hi c2 = ((),cm) /\
    abi_decode_bytes_memory_tail (Var dst) addr cm = ((),en)` by
    (qpat_assum `compile_abi_decode_to_buf _ _ _ _ _ _ sa = _` mp_tac >>
     simp_tac bool_ss [abi_decode_bytes_memory_phases, comp_bind_def,
       comp_ignore_bind_def, LET_THM] >>
     ntac 3 (pairarg_tac >> simp[]) >> strip_tac >> gvs[]) >>
  rename1 `compile_abi_dec_addr (Var src) pos sa = (addr,c1)` >>
  rename1 `abi_decode_count_guard MLOAD addr n c1 = (cnt,c2)` >>
  rename1 `abi_decode_bytes_end_guard pos cnt hi c2 = ((),cm)` >>
  `mload (w2n (n2w (B+p):bytes32)) s = n2w (LENGTH payload)` by
    fs[abi_decode_load_def] >>
  drule_all abi_decode_bytes_load_first_prefix_sequence >>
  disch_then (qx_choose_then `first` (map_every assume_tac o CONJUNCTS)) >>
  qabbrev_tac `D0 = <|d_stor := K (K {}); d_trans := K (K {}); d_imm := K {}; d_ret := K {}|>` >>
  mp_tac (Q.INST [`source` |-> `src`, `sb` |-> `c1`, `sc` |-> `c2`,
    `sf` |-> `cm`, `maxn` |-> `n`, `width` |-> `32+LENGTH (payload:word8 list)`,
    `u` |-> `first`, `func` |-> `fn`, `D` |-> `D0`]
    abi_decode_memory_count_prefix_certificate) >>
  (impl_tac >- simp[DISJ_IMP_THM]) >>
  disch_then (qx_choosel_then [`ar`, `H`, `th`] (map_every assume_tac o CONJUNCTS)) >>
  qpat_x_assum `addr = Var ar` SUBST_ALL_TAC >>
  qabbrev_tac `m = first with vs_inst_idx := LENGTH cm.cs_current_insts` >>
  `!x. lookup_var x m = lookup_var x first` by simp[Abbr `m`, lookup_var_def] >>
  `!H th x b n. abi_decode_ptr_window H th m x b n <=>
                 abi_decode_ptr_window H th first x b n` by
    simp[abi_decode_ptr_window_def, ptr_covers_def] >>
  `fresh_vars_wrt cm m` by
    (qpat_assum `fresh_vars_wrt cm first` mp_tac >>
     simp[NoAsms, Abbr `m`, fresh_vars_wrt_def]) >>
  `lookup_var dst m = SOME (n2w d)` by
    (qpat_assum `!x. not_fresh_at sa x ==> _` (qspec_then `dst` mp_tac) >> simp[]) >>
  `m.vs_memory = s.vs_memory /\ m.vs_alloca_next = s.vs_alloca_next /\
   m.vs_inst_idx = LENGTH cm.cs_current_insts /\
   m.vs_allocas = s.vs_allocas /\ m.vs_fmp = s.vs_fmp /\
   m.vs_initial_fmp = s.vs_initial_fmp` by
    (simp[Abbr `m`] >> rpt conj_tac >>
     qpat_assum `first = s with vs_vars := _` (fn th => simp[Once th])) >>
  `abi_decode_ptr_window H th m ar (n2w (B+p)) (32+LENGTH payload) /\
   abi_decode_ptr_window H th m src (n2w B) L /\
   (!x. not_fresh_at sa x ==> lookup_var x m = lookup_var x s /\
      FLOOKUP H x = FLOOKUP G x /\ op_taint th (Var x) = op_taint tn (Var x))` by
    simp[] >>
  `ptr_covers H th dst m cap` by
    (irule ptr_covers_lookup_frame >> qexistsl [`G`, `s`, `tn`] >> simp[]) >>
  `run_inst_seq (emitted_insts sa cm) s = OK (m with vs_inst_idx := s.vs_inst_idx)` by
    (simp[Abbr `m`] >>
     qpat_assum `first = s with vs_vars := _` SUBST1_TAC >>
     simp[venom_state_component_equality]) >>
  drule abi_decode_bytes_memory_tail_inst_extends >> strip_tac >>
  `B+L <= m.vs_alloca_next /\ d+cap <= m.vs_alloca_next` by simp[] >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp m` by
    (qpat_assum `ctx_has_dalloca ctx ==> allocas_below_fmp s` mp_tac >>
     simp[NoAsms, ptrDisciplineTheory.allocas_below_fmp_def] >>
     simp[] >> metis_tac[]) >>
  `mload (B+p) m = n2w (LENGTH payload)` by fs[mload_def, w2n_n2w] >>
  drule_all abi_decode_valid_bytes_memory_tail_certificate >>
  disch_then (qspecl_then [`fn`, `PG`, `D0`] strip_assume_tac) >>
  `EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts sa cm)` by fs[EVERY_CONJ] >>
  `emitted_insts sa en = emitted_insts sa cm ++ emitted_insts cm en` by
    (irule emitted_insts_append >> fs[inst_extends_def]) >>
  `m.vs_inst_idx = s.vs_inst_idx + LENGTH (emitted_insts sa cm) /\
   t.vs_inst_idx = m.vs_inst_idx + LENGTH (emitted_insts cm en)` by
    (fs[inst_extends_def] >> simp[]) >>
  drule_all inst_seq_ptr_append_normalized >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `run_inst_seq_mem_ok (emitted_insts sa en) s` by
    (simp[] >> irule run_inst_seq_mem_ok_append >> simp[]) >>
  `raw = t with vs_inst_idx := s.vs_inst_idx` by
    (qpat_x_assum `run_inst_seq (emitted_insts sa en) s = OK raw` mp_tac >> simp[]) >>
  `!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
       FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x)` by
    (rpt gen_tac >> strip_tac >>
     `not_fresh_at cm x` by metis_tac[freshWritesTheory.not_fresh_at_mono] >>
     qpat_assum `!x. not_fresh_at sa x ==> _` (qspec_then `x` mp_tac) >>
     qpat_assum `!x. not_fresh_at cm x ==> _` (qspec_then `x` mp_tac) >>
     simp[] >> metis_tac[]) >>
  `!x. lookup_var x raw = lookup_var x t` by simp[lookup_var_def] >>
  `!x n. ptr_covers Gf tf x raw n <=> ptr_covers Gf tf x t n` by
    simp[ptr_covers_def, lookup_var_def] >>
  `!x b n. abi_decode_ptr_window Gf tf raw x b n <=>
            abi_decode_ptr_window Gf tf t x b n` by
    simp[abi_decode_ptr_window_def, ptr_covers_def, lookup_var_def] >>
  qexistsl [`Gf`,`tf`] >> simp[IgnAsm `raw = _`] >>
  qpat_x_assum `mem_agree_outside _ t.vs_memory m.vs_memory` mp_tac >> simp[]
QED
