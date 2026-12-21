Theory abiEncoderLoopFirstRepeat
Ancestors
  abiRecursiveLoopFirstRepeat abiEncoderArrayPhases abiEncoderArrayCode abiEncoderChildCode abiEncoderArrayRound
  abiDecoderIndexInit abiDecoderDynamicLoopSetup abiEncoder context loweringCopyLoopRegions
  abiEncoderArrayHeader abiDecoderLoopEmit
  loweringFirstRepeatFragments loweringReservedLoopScope runtimePeakMemoryCode
  compileEnv emitHelper venomState venomInst

val compose_regions = rpt (FIRST [
  irule lowering_copy_region_action_bind >> simp[] >> rpt gen_tac,
  irule lowering_copy_region_action_ignore_bind >> simp[],
  conj_tac, gen_tac,
  CHANGED_TAC (IF_CASES_TAC >> fs[])]) >> simp[];

Triviality abi_encode_region_address[simp]:
  lowering_copy_region_action (abi_encode_array_addresses ip src dst asz msz)
Proof
  simp[abi_encode_array_addresses_def, abi_decode_array_head_setup_def,
       abi_decode_indexed_coordinates_def] >> compose_regions
QED

Triviality abi_encode_region_primitives[simp]:
  lowering_copy_region_action abi_decode_index_init /\
  lowering_copy_region_action (abi_encode_child_suffix head dyn_ptr offset child_len) /\
  lowering_copy_region_action (abi_encode_array_static_exit src asz) /\
  lowering_copy_region_action (abi_encode_array_dynamic_exit src dyn_ptr) /\
  lowering_copy_region_action (compile_abi_encode_static dst src)
Proof
  simp[abi_decode_index_init_def, abi_encode_child_suffix_def, abi_encode_array_static_exit_def,
       abi_encode_array_dynamic_exit_def, compile_abi_encode_static_def] >>
  rpt conj_tac >> compose_regions
QED

Triviality abi_encode_array_body_indices:
  (!a v b. abi_encode_array_static_body ip src dst ei asz msz a = (v,b) ==>
    ?iv. v = Var iv) /\
  (!a v b. abi_encode_array_dynamic_body ip dyn_ptr src dst ei asz msz a = (v,b) ==>
    ?iv. v = Var iv)
Proof
  metis_tac[abi_encode_array_static_body_index, abi_encode_array_dynamic_body_index]
QED

Triviality abi_encode_loop_action:
  lowering_copy_region_action m /\ (!a v b. m a = (v,b) ==> ?iv. v = Var iv) ==>
  lowering_copy_region_action
    (do labels <- abi_encode_array_header ip cnt;
        idx <- m;
        abi_decode_loop_suffix ip idx (FST labels) (SND (SND labels)) od)
Proof
  strip_tac >> simp[lowering_copy_region_action_def] >> gen_tac >> strip_tac >>
  simp[comp_bind_def] >> rpt (pairarg_tac >> fs[]) >>
  rename1 `abi_encode_array_header ip cnt a = (labels,b)` >>
  PairCases_on `labels` >> gvs[] >>
  rename1 `abi_encode_array_header ip cnt a = ((hdr,body_lbl,exit_lbl),b)` >>
  rename1 `m b = (idx,c)` >>
  `?iv. idx = Var iv` by metis_tac[] >> gvs[] >>
  Cases_on `abi_decode_loop_suffix ip (Var iv) hdr exit_lbl c` >>
  rename1 `abi_decode_loop_suffix ip (Var iv) hdr exit_lbl c = (ignored,d)` >>
  Cases_on `ignored` >>
  `compile_state_ok b /\ b.cs_current_insts = []` by
    (fs[abi_encode_array_header_shape] >>
     mp_tac (Q.INST [`hn` |-> `"enc_dyn_hdr"`, `bn` |-> `"enc_dyn_body"`,
       `a` |-> `a`, `b` |-> `b`, `en` |-> `"enc_dyn_exit"`,
       `header` |-> `<|bb_label := hdr; bb_instructions :=
         abi_encode_array_header_insts (a.cs_next_id + 1) ip cnt
           (STRING #"%" (toString a.cs_next_var))
           (STRING #"%" (toString (a.cs_next_var + 1)))
           (STRING #"%" (toString (a.cs_next_var + 2))) body_lbl exit_lbl|>`,
       `preheader` |-> `<|bb_label := a.cs_current_bb;
        bb_instructions := a.cs_current_insts ++ [mk_inst a.cs_next_id JMP [Label hdr] []]|>`]
       lowering_reserved_loop_start_ok) >> gvs[]) >>
  qpat_x_assum `lowering_copy_region_action m`
    (qspec_then `b` mp_tac o PURE_REWRITE_RULE [lowering_copy_region_action_def]) >>
  simp[bb_succs_def] >> strip_tac >>
  `peak_emit_step {} a d` by (irule abi_encode_recursive_loop_emits >> metis_tac[]) >>
  `d.cs_current_insts = []` by gvs[abi_decode_loop_suffix_shape, abi_decode_loop_suffix_state_def] >>
  simp[bb_succs_def] >> gen_tac >>
  irule abi_encode_recursive_loop_regions >> metis_tac[]
QED

Triviality abi_encode_array_static_body_region[simp]:
  lowering_copy_region_action (abi_encode_array_static_body ip src dst ei asz msz)
Proof
  simp[abi_encode_array_static_body_def] >> compose_regions >>
  Cases_on `ei` >> simp[compile_abi_encode_static_info_def] >> compose_regions
QED

Triviality abi_encode_array_dynamic_body_region:
  (!x y. lowering_copy_region_action (compile_abi_encode_to_buf x y ei)) ==>
  lowering_copy_region_action (abi_encode_array_dynamic_body ip dyn_ptr src dst ei asz msz)
Proof
  strip_tac >> simp[abi_encode_array_dynamic_body_def] >> compose_regions
QED

Triviality abi_encode_region_static_loop[simp]:
  lowering_copy_region_action (compile_abi_encode_dyn_static_loop dst src ei asz msz cnt)
Proof
  simp[abi_encode_array_static_loop_phases] >>
  irule lowering_copy_region_action_bind >> simp[] >> qx_gen_tac `ip` >>
  `(do labels <- abi_encode_array_header ip cnt;
       idx <- abi_encode_array_static_body ip src dst ei asz msz;
       abi_decode_loop_suffix ip idx (FST labels) (SND (SND labels));
       abi_encode_array_static_exit src asz od) =
   comp_ignore_bind
    (do labels <- abi_encode_array_header ip cnt;
        idx <- abi_encode_array_static_body ip src dst ei asz msz;
        abi_decode_loop_suffix ip idx (FST labels) (SND (SND labels)) od)
    (abi_encode_array_static_exit src asz)` by simp[comp_bind_assoc, comp_ignore_bind_def] >>
  asm_rewrite_tac [] >> irule lowering_copy_region_action_ignore_bind >>
  simp[] >> ho_match_mp_tac abi_encode_loop_action >> simp[] >>
  metis_tac[abi_encode_array_body_indices]
QED

Triviality abi_encode_region_dynamic_loop:
  (!x y. lowering_copy_region_action (compile_abi_encode_to_buf x y ei)) ==>
  lowering_copy_region_action (compile_abi_encode_dyn_loop dst src ei asz msz cnt)
Proof
  strip_tac >> simp[abi_encode_array_dynamic_loop_phases] >>
  `lowering_copy_region_action (abi_encode_array_dynamic_init cnt asz)` by
    (simp[abi_encode_array_dynamic_init_def] >> compose_regions) >>
  irule lowering_copy_region_action_bind >> simp[] >> qx_gen_tac `ptrs` >>
  `(do labels <- abi_encode_array_header (FST ptrs) cnt;
       idx <- abi_encode_array_dynamic_body (FST ptrs) (SND ptrs) src dst ei asz msz;
       abi_decode_loop_suffix (FST ptrs) idx (FST labels) (SND (SND labels));
       abi_encode_array_dynamic_exit src (SND ptrs) od) =
   comp_ignore_bind
    (do labels <- abi_encode_array_header (FST ptrs) cnt;
        idx <- abi_encode_array_dynamic_body (FST ptrs) (SND ptrs) src dst ei asz msz;
        abi_decode_loop_suffix (FST ptrs) idx (FST labels) (SND (SND labels)) od)
    (abi_encode_array_dynamic_exit src (SND ptrs))` by simp[comp_bind_assoc, comp_ignore_bind_def] >>
  asm_rewrite_tac [] >> irule lowering_copy_region_action_ignore_bind >>
  simp[] >> ho_match_mp_tac abi_encode_loop_action >>
  simp[abi_encode_array_dynamic_body_region] >> metis_tac[abi_encode_array_body_indices]
QED

Theorem abi_encode_loop_region_actions:
  (!dst src ei dyn hn ptr. lowering_copy_region_action
    (compile_abi_encode_child dst src ei dyn hn ptr)) /\
  (!dst src ei. lowering_copy_region_action (compile_abi_encode_to_buf dst src ei)) /\
  (!dst src elems so ho ptr. lowering_copy_region_action
    (compile_abi_encode_complex_elems dst src elems so ho ptr)) /\
  (!dst src ei asz msz cnt. lowering_copy_region_action
    (compile_abi_encode_dyn_loop dst src ei asz msz cnt))
Proof
  ho_match_mp_tac compile_abi_encode_child_ind >> rpt conj_tac >> rpt gen_tac >>
  rpt (disch_then strip_assume_tac) >>
  FIRST [irule abi_encode_region_dynamic_loop >> simp[] >> NO_TAC,
         simp[Once compile_abi_encode_child_def, LET_THM] >> compose_regions >> gvs[]]
QED
