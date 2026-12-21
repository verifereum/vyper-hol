Theory abiDecodeFirstRepeat
Ancestors
  abiRecursiveLoopFirstRepeat abiDecoderLoopSetup abiDecoderIndexedAddress abiDecoderContract
  abiDecoderArraySetupCode abiDecoderLoopEmit
  abiEncoder context loweringCopyLoopRegions loweringFirstRepeatFragments runtimePeakMemoryCode
  compileEnv emitHelper venomState venomInst list

Triviality abi_decode_source_not_terminator:
  abi_decode_source_opcode opc ==> ~is_terminator opc
Proof
  rw[abi_decode_source_opcode_def] >> gvs[is_terminator_def]
QED

Triviality abi_decode_region_op[simp]:
  (abi_decode_source_opcode opc \/
    MEM opc [SIGNEXTEND;EQ;SHL;ALLOCA;CALLDATACOPY;DLOADBYTES;LT;GT;OR;ISZERO;ASSERT]) ==>
  lowering_copy_region_action (emit_op opc ops) /\
  lowering_copy_region_action (emit_void opc ops)
Proof
  strip_tac >> irule lowering_copy_region_action_emit >>
  fs[get_successors_def, mk_inst_def, abi_decode_source_opcode_def] >>
  gvs[is_terminator_def]
QED

val compose_regions = rpt (FIRST [
  irule lowering_copy_region_action_bind >> simp[] >> rpt gen_tac,
  irule lowering_copy_region_action_ignore_bind >> simp[],
  conj_tac, gen_tac,
  CHANGED_TAC (IF_CASES_TAC >> fs[])]) >> simp[];

Triviality abi_decode_region_primitives[simp]:
  lowering_copy_region_action (compile_abi_dec_addr base_op src) /\
  lowering_copy_region_action (compile_abi_decode_range_check src en hi) /\
  lowering_copy_region_action (abi_decode_indexed_address src idx stride) /\
  lowering_copy_region_action (compile_alloc_buffer nbytes)
Proof
  simp[compile_abi_dec_addr_def, compile_abi_decode_range_check_def,
       abi_decode_indexed_address_def, compile_alloc_buffer_def] >>
  rpt conj_tac >> compose_regions
QED

Triviality abi_decode_region_clamp[simp]:
  lowering_copy_region_action (compile_abi_clamp_basetype value info)
Proof
  Cases_on `info` >> simp[compile_abi_clamp_basetype_def,
    compile_abi_int_clamp_def, compile_abi_bytes_clamp_def] >> compose_regions
QED

Triviality abi_decode_region_ptr_bound[simp]:
  lowering_copy_region_action (compile_abi_decode_ptr_bound ptr_op parent hi) /\
  lowering_copy_region_action (compile_abi_decode_end_check end_op hi)
Proof
  simp[compile_abi_decode_ptr_bound_def, compile_abi_decode_end_check_def] >> compose_regions
QED

Triviality abi_decode_region_offset_primitives[simp]:
  abi_decode_source_opcode opc ==>
  lowering_copy_region_action (compile_getelemptr_abi src dyn offset opc base_op hi) /\
  lowering_copy_region_action (compile_abi_decode_dyn_elem_ptr opc base_op src data hi asz) /\
  lowering_copy_region_action (abi_decode_array_element_setup ip src dst opc base_op hi di asz msz)
Proof
  strip_tac >> rpt conj_tac
  >- (simp[compile_getelemptr_abi_def] >> compose_regions)
  >- (simp[compile_abi_decode_dyn_elem_ptr_def] >> compose_regions) >>
  simp[abi_decode_array_element_setup_def, compile_abi_decode_dyn_elem_ptr_def] >>
  compose_regions
QED

Triviality abi_decode_dynamic_region_action:
  abi_decode_source_opcode opc /\
  (!x y. lowering_copy_region_action (compile_abi_decode_to_buf x y opc base_op hi di)) ==>
  lowering_copy_region_action (compile_abi_decode_dyn_loop dst src opc base_op hi di asz msz ip cnt)
Proof
  strip_tac >> simp[lowering_copy_region_action_def] >> gen_tac >> strip_tac >>
  Cases_on `compile_abi_decode_dyn_loop dst src opc base_op hi di asz msz ip cnt a` >>
  rename1 `compile_abi_decode_dyn_loop dst src opc base_op hi di asz msz ip cnt a = (ignored,d)` >>
  Cases_on `ignored` >> drule abi_decode_dyn_loop_trace >> strip_tac >>
  PairCases_on `labels` >> gvs[] >>
  drule abi_decoder_array_setup_head >> strip_tac >> fs[] >>
  rename1 `abi_decode_loop_prefix ip src opc base_op a = ((hdr,body_lbl,exit_lbl),b)` >>
  rename1 `abi_decode_loop_suffix ip (Var iv) hdr exit_lbl c = ((),d)` >>
  `compile_state_ok b /\ b.cs_current_insts = []` by
    (fs[abi_decode_loop_prefix_shape] >>
     mp_tac (Q.INST [`hn` |-> `"dec_dyn_hdr"`, `bn` |-> `"dec_dyn_body"`,
       `a` |-> `a`, `b` |-> `b`, `en` |-> `"dec_dyn_exit"`,
       `header` |-> `<|bb_label := hdr; bb_instructions :=
         abi_decode_position_header_insts (a.cs_next_id + 1) ip src opc base_op
           a.cs_next_var body_lbl exit_lbl|>`,
       `preheader` |-> `<|bb_label := a.cs_current_bb;
         bb_instructions := a.cs_current_insts ++ [mk_inst a.cs_next_id JMP [Label hdr] []]|>`]
       lowering_reserved_loop_start_ok) >> gvs[abi_decode_loop_prefix_state_def]) >>
  `lowering_copy_region_action
    (do ops <- abi_decode_array_element_setup ip src dst opc base_op hi di asz msz;
        compile_abi_decode_to_buf (SND (SND ops)) (FST (SND ops)) opc base_op hi di
     od)` by (compose_regions >> simp[]) >>
  pop_assum (qspec_then `b` mp_tac o PURE_REWRITE_RULE [lowering_copy_region_action_def]) >>
  simp[comp_bind_def, bb_succs_def] >> strip_tac >>
  `~is_terminator opc` by metis_tac[abi_decode_source_not_terminator] >>
  `peak_emit_step {} a d` by (irule abi_decode_recursive_loop_emits >> metis_tac[]) >>
  `d.cs_current_insts = []` by gvs[abi_decode_loop_suffix_shape, abi_decode_loop_suffix_state_def] >>
  simp[bb_succs_def] >> gen_tac >>
  irule abi_decode_recursive_loop_regions >> metis_tac[]
QED

Theorem abi_decode_loop_region_actions:
  (!dst src opc base_op hi info. abi_decode_source_opcode opc ==>
    lowering_copy_region_action (compile_abi_decode_to_buf dst src opc base_op hi info)) /\
  (!dst src opc base_op hi elems ao vo. abi_decode_source_opcode opc ==>
    lowering_copy_region_action (compile_abi_decode_complex_elems dst src opc base_op hi elems ao vo)) /\
  (!dst src opc base_op hi di asz msz ip cnt. abi_decode_source_opcode opc ==>
    lowering_copy_region_action (compile_abi_decode_dyn_loop dst src opc base_op hi di asz msz ip cnt))
Proof
  ho_match_mp_tac compile_abi_decode_to_buf_ind >> rpt conj_tac >> rpt gen_tac >>
  rpt (disch_then strip_assume_tac)
  >- (simp[Once compile_abi_decode_to_buf_def, compile_abi_decode_static_def] >> compose_regions)
  >- suspend "bytes"
  >- suspend "array"
  >- (simp[Once compile_abi_decode_to_buf_def, LET_THM] >> compose_regions >> gvs[])
  >- simp[Once compile_abi_decode_to_buf_def]
  >- (simp[Once compile_abi_decode_to_buf_def, LET_THM] >> compose_regions >> gvs[]) >>
  irule abi_decode_dynamic_region_action >> simp[]
QED

Resume abi_decode_loop_region_actions[bytes]:
  simp[Once compile_abi_decode_to_buf_def, LET_THM] >> compose_regions >>
  qpat_x_assum `abi_decode_source_opcode opc` mp_tac >>
  simp[abi_decode_source_opcode_def] >> strip_tac >> gvs[]
QED

Resume abi_decode_loop_region_actions[array]:
  simp[Once compile_abi_decode_to_buf_def, LET_THM] >> compose_regions >> gvs[] >>
  qpat_x_assum `abi_decode_source_opcode opc` mp_tac >>
  simp[abi_decode_source_opcode_def] >> strip_tac >> gvs[]
QED

Finalise abi_decode_loop_region_actions
