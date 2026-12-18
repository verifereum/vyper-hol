Theory entryReachBodyFirstEmissionExprSupport
Ancestors
  entryReachBodyFirstEmissionSupport compilerFirstEmission externalEntryShape
  exprLowering compileEnv fragExec emitHelper venomInst finite_map list builtinSystem
  boolChainOperandsCons abiDecoderAppend

Theorem first_emission_bytelike_literal[local]:
  !bs n a x b. compile_bytelike_literal bs n a = (x,b) ==>
  cs_extends a b /\
  (!fn. fn_has_code a b fn ==> ?bb i.
    lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
    isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI)
Proof
  rpt gen_tac >> simp_tac (srw_ss()) [compile_bytelike_literal_def, LET_THM] >>
  map_every qid_spec_tac [`b`, `x`, `a`] >>
  ho_match_mp_tac first_emission_strong_bind >> conj_tac
  >- metis_tac[first_emission_alloc_buffer] >>
  gen_tac >> simp[LET_THM, GSYM cs_appends_def] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  irule cs_appends_ignore_bind >> conj_tac
  >- (rw[cs_appends_def] >>
      qspecl_then [`buf_alloc.buf_operand`, `bs`, `32`, `st`] mp_tac
        (cj 1 compile_store_byte_chunks_labels) >> simp[]) >>
  irule cs_appends_ignore_bind >> simp[cs_appends_emit_helpers, cs_appends_return]
QED

Theorem first_emission_name_vv:
  !ce ty id a x b. compile_name_vv ce ty id a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  rpt gen_tac >> simp[compile_name_vv_def] >>
  Cases_on `FLOOKUP ce.ce_vars id` >> simp[]
  >- (map_every qid_spec_tac [`b`, `x`, `a`] >>
      ho_match_mp_tac first_emission_strong >>
      ho_match_mp_tac first_emission_strong_ignore_bind >> conj_tac
      >- (rpt strip_tac >> drule_at Any
           (CONJUNCT1 first_emission_emit_helpers) >> simp[]) >>
      simp[comp_return_def, cs_extends_refl]) >>
  rename1 `SOME loc` >> Cases_on `loc` >>
  simp[comp_return_def, cs_extends_refl] >>
  map_every qid_spec_tac [`b`, `x`, `a`] >>
  ho_match_mp_tac first_emission_strong >>
  ho_match_mp_tac first_emission_strong_ignore_bind >>
  (conj_tac
   >- (rpt strip_tac >> drule_at Any
        (CONJUNCT1 first_emission_emit_helpers) >> simp[]) >>
   simp[comp_return_def, cs_extends_refl])
QED

Theorem first_emission_literal_vv:
  !ty lit a x b. compile_literal_vv ty lit a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  rpt gen_tac >> Cases_on `lit`
  >~ [`HexBytesL bs`] >-
    (simp[compile_literal_vv_def] >>
     map_every qid_spec_tac [`b`, `x`, `a`] >>
     ho_match_mp_tac first_emission_strong >>
     ho_match_mp_tac first_emission_strong_bind >> conj_tac
     >- metis_tac[first_emission_bytelike_literal] >>
     simp[comp_return_def, cs_extends_refl]) >>
  simp[compile_literal_vv_def, comp_return_def, cs_extends_refl]
  >- (Cases_on `b'` >> simp[compile_literal_vv_def, comp_return_def, cs_extends_refl])
  >- (Cases_on `ty` >> simp[] >>
      map_every qid_spec_tac [`b`, `x`, `a`] >>
      ho_match_mp_tac first_emission_strong >>
      ho_match_mp_tac first_emission_strong_bind >>
      (conj_tac
       >- metis_tac[first_emission_bytelike_literal] >>
       simp[comp_return_def, cs_extends_refl])) >>
  Cases_on `ty` >> simp[comp_return_def, cs_extends_refl] >>
  rename1 `BaseT bt` >> Cases_on `bt` >>
  simp[comp_return_def, cs_extends_refl] >> rename1 `BytesT bound` >>
  Cases_on `bound` >> simp[comp_return_def, cs_extends_refl] >>
  map_every qid_spec_tac [`b`, `x`, `a`] >>
  ho_match_mp_tac first_emission_strong >>
  ho_match_mp_tac first_emission_strong_bind >> conj_tac
  >- metis_tac[first_emission_bytelike_literal] >>
  simp[comp_return_def, cs_extends_refl]
QED

Theorem first_emission_as_stack_val:
  (!a v b. m a = (v,b) ==>
    cs_extends a b /\
    ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
      a.cs_current_insts = b.cs_current_insts) \/
     (!fn. fn_has_code a b fn ==> ?bb i.
       lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
       isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))) ==>
  !a x b. as_stack_val ty (m a) = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  strip_tac >> rpt gen_tac >> Cases_on `m a` >>
  simp[as_stack_val_def] >> strip_tac >> gvs[] >> metis_tac[]
QED

Theorem first_emission_mod_names:
  (!ce ty aty an bty bn mty mn a x b.
  compile_addmod_names ce ty aty an bty bn mty mn a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
  ) /\
  (!ce ty aty an bty bn mty mn a x b.
  compile_mulmod_names ce ty aty an bty bn mty mn a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI)))
Proof
  conj_tac >> rpt gen_tac >>
  rewrite_tac[compile_addmod_names_def, compile_mulmod_names_def, LET_THM] >>
  map_every qid_spec_tac [`b`, `x`, `a`] >>
  ntac 6 (ho_match_mp_tac first_emission_pair_let >> conj_tac
    >- metis_tac[first_emission_name_vv, first_emission_unwrap_value] >>
    gen_tac) >>
  ho_match_mp_tac first_emission_as_stack_val >>
  rewrite_tac[builtinMathTheory.compile_addmod_def, builtinMathTheory.compile_mulmod_def] >>
  ho_match_mp_tac first_emission_strong >>
  ho_match_mp_tac first_emission_strong_ignore_bind >>
  (conj_tac
   >- (rpt strip_tac >> drule_at Any
        (CONJUNCT1 (CONJUNCT2 first_emission_emit_helpers)) >> simp[]) >>
   rpt strip_tac >> drule_at Any
     (CONJUNCT2 (CONJUNCT2 first_emission_emit_helpers)) >> simp[])
QED

Theorem first_emission_powmod256_names:
  !ce ty aty an bty bn a x b.
  compile_powmod256_names ce ty aty an bty bn a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  rpt gen_tac >> rewrite_tac[compile_powmod256_names_def, LET_THM] >>
  map_every qid_spec_tac [`b`, `x`, `a`] >>
  ntac 4 (ho_match_mp_tac first_emission_pair_let >> conj_tac
    >- metis_tac[first_emission_name_vv, first_emission_unwrap_value] >>
    gen_tac) >>
  ho_match_mp_tac first_emission_as_stack_val >>
  rewrite_tac[builtinMathTheory.compile_pow_mod256_def] >>
  rpt strip_tac >> drule_at Any
    (CONJUNCT2 (CONJUNCT2 first_emission_emit_helpers)) >> simp[]
QED

Theorem first_emission_attribute:
  (!a x b. cfn ce ty base_e a = (x,b) ==>
    cs_extends a b /\
    ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
      a.cs_current_insts = b.cs_current_insts) \/
     (!fn. fn_has_code a b fn ==> ?bb i.
       lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
       isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))) ==>
  !a x b. compile_attribute cfn ce rt ty base_e fld a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  strip_tac >> rewrite_tac[compile_attribute_def] >>
  ho_match_mp_tac first_emission_bind >> conj_tac
  >- first_assum ACCEPT_TAC >>
  gen_tac >> simp_tac (srw_ss()) [LET_THM] >>
  ho_match_mp_tac first_emission_strong >>
  ho_match_mp_tac first_emission_strong_bind >> conj_tac
  >- (rpt strip_tac >> drule_at Any
       (CONJUNCT2 (CONJUNCT2 first_emission_emit_helpers)) >> simp[]) >>
  simp[comp_return_def, cs_extends_refl]
QED

Theorem first_emission_multi_vvs:
  !es ce.
  (!e a x b. MEM e es /\ cfn ce (expr_type e) e a = (x,b) ==>
    cs_extends a b /\
    ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
      a.cs_current_insts = b.cs_current_insts) \/
     (!fn. fn_has_code a b fn ==> ?bb i.
       lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
       isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))) ==>
  !a x b. compile_multi_vvs cfn ce es a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  Induct_on `es`
  >- simp[compile_multi_vvs_def, comp_return_def, cs_extends_refl] >>
  rpt gen_tac >> strip_tac >> rewrite_tac[compile_multi_vvs_def] >>
  ho_match_mp_tac first_emission_bind >> conj_tac
  >- metis_tac[MEM] >>
  gen_tac >> ho_match_mp_tac first_emission_bind >> conj_tac
  >- (first_x_assum ho_match_mp_tac >> metis_tac[MEM]) >>
  metis_tac[first_emission_return]
QED

Theorem first_emission_stage_intcall_args:
  !cfn ce es flags tys.
  (!ce ty e a x b. cfn ce ty e a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))) ==>
  !a x b. compile_stage_intcall_args cfn ce es flags tys a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  ho_match_mp_tac compile_stage_intcall_args_ind >> rpt conj_tac
  >- simp[compile_stage_intcall_args_def, comp_return_def, cs_extends_refl] >>
  rpt gen_tac >> rpt disch_tac >>
  once_rewrite_tac[compile_stage_intcall_args_def] >> simp_tac (srw_ss()) [LET_THM] >>
  ho_match_mp_tac first_emission_bind >>
  (conj_tac >- metis_tac[] >> gen_tac)
  >~ [`compile_alloc_buffer`]
  >- (ho_match_mp_tac first_emission_strong >>
      ho_match_mp_tac first_emission_strong_bind >> conj_tac
      >- metis_tac[first_emission_alloc_buffer] >>
      gen_tac >> simp[LET_THM, GSYM cs_appends_def] >>
      CONV_TAC (DEPTH_CONV ETA_CONV) >>
      irule cs_appends_bind >> reverse conj_tac
      >- (rw[cs_appends_def] >>
          qspecl_then [`ce`, `vv`, `st`] mp_tac (cj 1 unwrap_value_labels) >>
          simp[]) >>
      gen_tac >> BETA_TAC >>
      irule cs_appends_ignore_bind >> conj_tac
      >- (IF_CASES_TAC >> simp[cs_appends_emit_helpers] >>
          IF_CASES_TAC
          >- (irule cs_appends_ignore_bind >> simp[cs_appends_return] >>
              rw[cs_appends_def] >>
              qpat_x_assum `compile_store_bytestring _ _ _ = _`
                (assume_tac o GSYM o Q.AP_TERM `SND`) >>
              fs[compile_store_bytestring_labels]) >>
          rw[cs_appends_def] >>
          qpat_x_assum `compile_store_memory _ _ _ _ _ _ = _`
            (assume_tac o GSYM o Q.AP_TERM `SND`) >>
          fs[compile_store_memory_labels]) >>
      irule cs_appends_bind >> simp[cs_appends_return] >>
      rw[cs_appends_def] >>
      qpat_x_assum `!mem_size is_bs buf buf_alloc.
        mem_size = type_memory_bytes _ _ /\ _ ==> _` mp_tac >> simp[] >>
      disch_then drule >> simp[]) >>
  ho_match_mp_tac first_emission_bind >>
  (conj_tac >- metis_tac[first_emission_unwrap_value] >> gen_tac) >>
  ho_match_mp_tac first_emission_bind >>
  (conj_tac
   >- (qpat_x_assum `_ ==> !a x b. _` mp_tac >>
       impl_tac >- first_assum ACCEPT_TAC >> disch_then ACCEPT_TAC) >>
   metis_tac[first_emission_return])
QED

Theorem first_emission_materialize_vv:
  !ce ty vv a x b. compile_materialize_vv ce ty vv a = (x,b) ==>
  cs_extends a b /\
  (!fn. fn_has_code a b fn ==> ?bb i.
    lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
    isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI)
Proof
  rpt gen_tac >> rewrite_tac[compile_materialize_vv_def] >>
  map_every qid_spec_tac [`b`, `x`, `a`] >>
  ho_match_mp_tac first_emission_strong_bind >> conj_tac
  >- metis_tac[first_emission_alloc_buffer] >>
  gen_tac >> rewrite_tac[GSYM cs_appends_def] >>
  irule cs_appends_bind >> reverse conj_tac
  >- (rw[cs_appends_def] >>
      qspecl_then [`ce`, `vv`, `st`] mp_tac (cj 1 unwrap_value_labels) >> simp[]) >>
  gen_tac >> BETA_TAC >> irule cs_appends_ignore_bind >> simp[cs_appends_return] >>
  rw[cs_appends_def] >>
  qspecl_then [`ce`, `a`, `tmp.buf_operand`, `ty`, `ty`, `st`]
    mp_tac (cj 1 compile_store_memory_labels) >> simp[]
QED

Theorem first_emission_snapshot_vv:
  !ce copy vv a x b. compile_snapshot_vv ce copy vv a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  rpt gen_tac >> rewrite_tac[compile_snapshot_vv_def] >>
  map_every qid_spec_tac [`b`, `x`, `a`] >>
  rpt IF_CASES_TAC
  >- (ho_match_mp_tac first_emission_bind >> conj_tac
      >- metis_tac[first_emission_unwrap_value] >>
      metis_tac[first_emission_return])
  >- (ho_match_mp_tac first_emission_bind >> conj_tac
      >- metis_tac[first_emission_materialize_vv] >>
      metis_tac[first_emission_return]) >>
  metis_tac[first_emission_return]
QED

Theorem first_emission_subscript:
  (!ce ty e a x b. cfn ce ty e a = (x,b) ==>
    cs_extends a b /\
    ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
      a.cs_current_insts = b.cs_current_insts) \/
     (!fn. fn_has_code a b fn ==> ?bb i.
       lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
       isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))) ==>
  !a x b. compile_subscript cfn ce rt ty base_e idx_e a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  strip_tac >> rewrite_tac[compile_subscript_def] >>
  ho_match_mp_tac first_emission_bind >> conj_tac
  >- metis_tac[] >>
  gen_tac >> ho_match_mp_tac first_emission_bind >> conj_tac
  >- (IF_CASES_TAC >> metis_tac[first_emission_return, first_emission_snapshot_vv]) >>
  gen_tac >> Cases_on `place_type ce base_e` >>
  FIRST [rename1 `ValPT bt` >> Cases_on `bt`, all_tac] >>
  simp_tac (srw_ss()) [LET_THM, compile_tuple_subscript_def]
  >>~- ([`emit_op ADD`],
    ho_match_mp_tac first_emission_strong >>
    ho_match_mp_tac first_emission_strong_bind >> conj_tac
    >- (rpt strip_tac >> drule_at Any
         (CONJUNCT2 (CONJUNCT2 first_emission_emit_helpers)) >> simp[]) >>
    simp[comp_return_def, cs_extends_refl])
  >~ [`compile_mapping_subscript _ _`]
  >- (ho_match_mp_tac first_emission_bind >> conj_tac
      >- (simp[lower_mapping_key_def] >> IF_CASES_TAC
          >- (Cases_on `bytestring_literal_hash idx_e` >> simp[]
              >- (ho_match_mp_tac first_emission_bind >> conj_tac
                  >- (ho_match_mp_tac first_emission_lower_value >> metis_tac[]) >>
                  qx_gen_tac `key_op` >> ho_match_mp_tac first_emission_strong >>
                  `compile_bytestring_hash key_op = compile_keccak256_key key_op F` by
                    simp[compile_bytestring_hash_def, compile_keccak256_key_def] >>
                  metis_tac[first_emission_keccak256_key]) >>
              metis_tac[first_emission_return]) >>
          ho_match_mp_tac first_emission_lower_value >> metis_tac[]) >>
      gen_tac >> ho_match_mp_tac first_emission_strong >>
      ho_match_mp_tac first_emission_strong_bind >> conj_tac
      >- metis_tac[first_emission_mapping_subscript] >>
      simp[comp_return_def, cs_extends_refl]) >>
  (ho_match_mp_tac first_emission_bind >>
   (conj_tac
    >- (ho_match_mp_tac first_emission_lower_value >> metis_tac[]) >>
    gen_tac)) >>
  ho_match_mp_tac first_emission_strong >>
  ho_match_mp_tac first_emission_strong_bind >>
  (conj_tac
   >- (ho_match_mp_tac first_emission_array_subscript >>
       metis_tac[first_emission_ptr_load]) >>
   simp[comp_return_def, cs_extends_refl])
QED

Theorem first_emission_ext_call_kwarg:
  (!ce ty e a x b. cfn ce ty e a = (x,b) ==>
    cs_extends a b /\
    ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
      a.cs_current_insts = b.cs_current_insts) \/
     (!fn. fn_has_code a b fn ==> ?bb i.
       lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
       isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))) ==>
  !a x b. compile_ext_call_kwarg cfn ce rt k e a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  strip_tac >> rewrite_tac[compile_ext_call_kwarg_def] >>
  IF_CASES_TAC >> simp_tac (srw_ss()) [LET_THM] >>
  ho_match_mp_tac first_emission_bind
  >- (conj_tac >- metis_tac[] >> gen_tac >>
      ho_match_mp_tac first_emission_strong >>
      ho_match_mp_tac first_emission_strong_bind >> conj_tac
      >- metis_tac[first_emission_materialize_vv] >>
      simp[comp_return_def, cs_extends_refl]) >>
  conj_tac
  >- (ho_match_mp_tac first_emission_lower_value >> metis_tac[]) >>
  metis_tac[first_emission_return]
QED

Theorem first_emission_ext_call_kwargs:
  (!ce ty e a x b. cfn ce ty e a = (x,b) ==>
    cs_extends a b /\
    ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
      a.cs_current_insts = b.cs_current_insts) \/
     (!fn. fn_has_code a b fn ==> ?bb i.
       lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
       isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))) ==>
  !ks es ce rt a x b. compile_ext_call_kwargs cfn ce rt ks es a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  strip_tac >> Induct_on `ks` >> Cases_on `es` >> rpt gen_tac >>
  once_rewrite_tac[compile_ext_call_kwargs_def] >>
  simp_tac (srw_ss()) [comp_return_def, cs_extends_refl] >>
  map_every qid_spec_tac [`b`, `x`, `a`] >>
  ho_match_mp_tac first_emission_bind >> conj_tac
  >- (ho_match_mp_tac first_emission_ext_call_kwarg >> metis_tac[]) >>
  gen_tac >> PairCases_on `x` >> simp_tac (srw_ss()) [] >>
  ho_match_mp_tac first_emission_bind >> conj_tac
  >- metis_tac[] >>
  gen_tac >> PairCases_on `x` >> simp_tac (srw_ss()) [] >>
  metis_tac[first_emission_return]
QED

Theorem first_emission_fresh_vars[local]:
  !n a x b. fresh_vars n a = (x,b) ==>
  cs_extends a b /\ a.cs_blocks = b.cs_blocks /\
  a.cs_current_bb = b.cs_current_bb /\ a.cs_current_insts = b.cs_current_insts
Proof
  Induct_on `n` >> simp[fresh_vars_def, comp_return_def, cs_extends_refl] >>
  rpt gen_tac >> simp[comp_bind_def, LET_THM] >>
  Cases_on `fresh_var a` >> simp[] >>
  rename1 `fresh_var a = (v,mid)` >>
  Cases_on `fresh_vars n mid` >> simp[] >> strip_tac >> gvs[] >>
  drule first_emission_fresh >> strip_tac >>
  first_x_assum drule >> strip_tac >> gvs[comp_return_def] >>
  metis_tac[cs_extends_trans]
QED

Theorem first_emission_emit_multi_op[local]:
  !opc ops n a x b. emit_multi_op opc ops n a = (x,b) /\ opc <> PHI ==>
  cs_extends a b /\
  (!fn. fn_has_code a b fn ==> ?bb i.
    lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
    isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI)
Proof
  rpt gen_tac >> rewrite_tac[emit_multi_op_def, comp_bind_def, comp_ignore_bind_def] >>
  Cases_on `fresh_vars n a` >> simp[LET_THM] >>
  rename1 `fresh_vars n a = (outs,mid)` >>
  Cases_on `emit_inst opc ops outs mid` >> simp[LET_THM, comp_return_def] >>
  strip_tac >> gvs[comp_ignore_bind_def, comp_bind_def, comp_return_def] >>
  drule first_emission_fresh_vars >> strip_tac >>
  drule_at Any (CONJUNCT1 first_emission_emit_helpers) >> simp[] >>
  disch_then drule >> strip_tac >> conj_tac >- metis_tac[cs_extends_trans] >>
  gvs[] >> rpt strip_tac >> drule_all fn_has_code_split >>
  strip_tac >> metis_tac[]
QED

Theorem first_emission_intcall:
  (!ce ty e a x b. cfn ce ty e a = (x,b) ==>
    cs_extends a b /\
    ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
      a.cs_current_insts = b.cs_current_insts) \/
     (!fn. fn_has_code a b fn ==> ?bb i.
       lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
       isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))) ==>
  !ce rt ty fid args dr a x b abstract.
  compile_call cfn ce rt ty (IntCall abstract fid) args dr a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  strip_tac >> rpt gen_tac >>
  Cases_on `ce.ce_func_info (nsid_to_string fid)` >>
  rename1 `ce.ce_func_info _ = (n,p)` >> PairCases_on `p` >>
  simp[Once compile_call_def, LET_THM] >>
  map_every qid_spec_tac [`b`, `x`, `a`] >>
  ho_match_mp_tac first_emission_pair_let >> conj_tac
  >- (Cases_on `n > 0` >> simp[]
      >- (ho_match_mp_tac first_emission_pair_let >> conj_tac
          >- metis_tac[first_emission_alloc_buffer] >>
          simp[cs_extends_refl]) >>
      Cases_on `p0 > 0` >> simp[cs_extends_refl] >>
      ho_match_mp_tac first_emission_pair_let >> conj_tac
      >- metis_tac[first_emission_alloc_buffer] >> simp[cs_extends_refl]) >>
  gen_tac >> ho_match_mp_tac first_emission_pair_let >> conj_tac
  >- (ho_match_mp_tac first_emission_stage_intcall_args >>
      first_assum ACCEPT_TAC) >>
  gen_tac >> ho_match_mp_tac first_emission_pair_let >> conj_tac
  >- (ho_match_mp_tac first_emission_stage_intcall_args >>
      first_assum ACCEPT_TAC) >>
  gen_tac >> Cases_on `n > 0` >> simp[]
  >- (Cases_on `return_buf` >> simp_tac (srw_ss()) [LET_THM]
      >- (ho_match_mp_tac first_emission_pair_let >> conj_tac
          >- (rpt strip_tac >> drule_at Any
               (CONJUNCT2 (CONJUNCT2 first_emission_emit_helpers)) >> simp[]) >>
          simp[cs_extends_refl]) >>
      rewrite_tac[state_pair_let_bind] >>
      ho_match_mp_tac first_emission_strong >>
      ho_match_mp_tac first_emission_strong_bind >> conj_tac
      >- (rpt strip_tac >> drule_at Any first_emission_emit_multi_op >> simp[]) >>
      gen_tac >> rpt gen_tac >>
      simp_tac (srw_ss()) [comp_bind_def, LET_THM] >>
      Cases_on `store_multi_results x.buf_operand results 0 st4` >>
      simp[] >> strip_tac >> gvs[] >>
      qspecl_then [`x.buf_operand`, `results`, `0`, `st4`] mp_tac
        (cj 1 store_multi_results_labels) >> simp[]) >>
  ho_match_mp_tac first_emission_pair_let >> conj_tac
  >- (rpt strip_tac >> drule_at Any
       (CONJUNCT1 (CONJUNCT2 first_emission_emit_helpers)) >> simp[]) >>
  gen_tac >> Cases_on `return_buf` >> simp[cs_extends_refl]
QED

Theorem first_emission_compile_send:
  !a v b. compile_send addr value gas a = (v,b) ==>
  cs_extends a b /\
  (!fn. fn_has_code a b fn ==> ?bb i.
    lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
    isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI)
Proof
  rewrite_tac[compile_send_def] >>
  ho_match_mp_tac first_emission_strong_bind >> conj_tac
  >- metis_tac[first_emission_alloc_buffer] >>
  gen_tac >> rewrite_tac[GSYM cs_appends_def] >>
  irule cs_appends_bind >> simp[cs_appends_abi_alloc_buffer] >>
  gen_tac >> irule cs_appends_bind >> simp[cs_appends_emit_helpers]
QED

Theorem first_emission_send:
  (!ce ty e a x b. cfn ce ty e a = (x,b) ==>
    cs_extends a b /\
    ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
      a.cs_current_insts = b.cs_current_insts) \/
     (!fn. fn_has_code a b fn ==> ?bb i.
       lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
       isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))) ==>
  !ce rt ty hg args dr a x b.
  compile_call cfn ce rt ty (Send hg) args dr a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  strip_tac >> rpt gen_tac >> Cases_on `args` >>
  simp[Once compile_call_def, LET_THM]
  >- (map_every qid_spec_tac [`b`, `x`, `a`] >>
      ho_match_mp_tac first_emission_pair_let >> conj_tac
      >- (rpt strip_tac >> drule_at Any
           (CONJUNCT1 first_emission_emit_helpers) >> simp[]) >> simp[cs_extends_refl]) >>
  Cases_on `t` >> simp[Once compile_call_def, LET_THM]
  >- (map_every qid_spec_tac [`b`, `x`, `a`] >>
      ho_match_mp_tac first_emission_pair_let >> conj_tac
      >- (rpt strip_tac >> drule_at Any
           (CONJUNCT1 first_emission_emit_helpers) >> simp[]) >> simp[cs_extends_refl]) >>
  IF_CASES_TAC
  >- (map_every qid_spec_tac [`b`, `x`, `a`] >>
      ntac 2 (ho_match_mp_tac first_emission_pair_let >> conj_tac
        >- (ho_match_mp_tac first_emission_lower_value >> metis_tac[]) >> gen_tac) >>
      ho_match_mp_tac first_emission_pair_let >> conj_tac
      >- (Cases_on `t'` >> simp[cs_extends_refl] >>
          Cases_on `t` >> simp[cs_extends_refl] >>
          ho_match_mp_tac first_emission_lower_value >> metis_tac[]) >>
      gen_tac >> ho_match_mp_tac first_emission_pair_let >> conj_tac
      >- (ho_match_mp_tac first_emission_strong >> rpt gen_tac >>
          disch_then (mp_then Any mp_tac first_emission_compile_send) >> simp[]) >>
      simp[cs_extends_refl]) >>
  map_every qid_spec_tac [`b`, `x`, `a`] >>
  ho_match_mp_tac first_emission_pair_let >> conj_tac
  >- (rpt strip_tac >> drule_at Any
       (CONJUNCT1 first_emission_emit_helpers) >> simp[]) >> simp[cs_extends_refl]
QED

Theorem first_emission_multi_exprs[local]:
  !es ce.
  (!ce ty e a x b. MEM e es /\ cfn ce ty e a = (x,b) ==>
    cs_extends a b /\
    ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
      a.cs_current_insts = b.cs_current_insts) \/
     (!fn. fn_has_code a b fn ==> ?bb i.
       lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
       isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))) ==>
  !a x b. compile_multi_exprs cfn ce es a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  Induct_on `es`
  >- simp[compile_multi_exprs_def, comp_return_def, cs_extends_refl] >>
  rpt gen_tac >> strip_tac >> rewrite_tac[compile_multi_exprs_def] >>
  simp_tac (srw_ss()) [LET_THM] >>
  ho_match_mp_tac first_emission_bind >> conj_tac
  >- (ho_match_mp_tac first_emission_lower_value >> metis_tac[MEM]) >>
  gen_tac >> ho_match_mp_tac first_emission_bind >> conj_tac
  >- (first_x_assum ho_match_mp_tac >> metis_tac[MEM]) >>
  metis_tac[first_emission_return]
QED

Theorem first_emission_raw_effect_call[local]:
  (!ce ty e a x b. cfn ce ty e a = (x,b) ==>
    cs_extends a b /\
    ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
      a.cs_current_insts = b.cs_current_insts) \/
     (!fn. fn_has_code a b fn ==> ?bb i.
       lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
       isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))) ==>
  !ce rt ty ct es dr a x b.
  (ct = RawLog \/ ct = RawRevert) /\
  compile_call cfn ce rt ty ct es dr a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  strip_tac >> rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2 strip_assume_tac mp_tac) >> gvs[]
  >- (simp_tac (srw_ss()) [compile_call_def, LET_THM] >>
      Cases_on `es` >> simp[] >- suspend "invalid" >>
      Cases_on `t` >> simp[] >- suspend "invalid" >>
      Cases_on `t'` >> simp[] >- suspend "log" >>
      suspend "invalid") >>
  simp_tac (srw_ss()) [compile_call_def, LET_THM] >>
  Cases_on `es` >> simp[] >- suspend "invalid" >>
  Cases_on `t` >> simp[] >- suspend "revert" >>
  suspend "invalid"
QED

Resume first_emission_raw_effect_call[invalid]:
  markerLib.RESUME_TAC >> (
  map_every qid_spec_tac [`b`, `x`, `a`] >>
  ho_match_mp_tac first_emission_pair_let >> conj_tac
  >- (rpt strip_tac >> drule_at Any (cj 1 first_emission_emit_helpers) >> simp[]) >>
  simp[cs_extends_refl])
QED

Resume first_emission_raw_effect_call[revert]:
  map_every qid_spec_tac [`b`, `x`, `a`] >>
  ho_match_mp_tac first_emission_pair_let >> conj_tac
  >- (ho_match_mp_tac first_emission_lower_value >> metis_tac[]) >>
  gen_tac >> ho_match_mp_tac first_emission_pair_let >> conj_tac
  >- (rewrite_tac[compile_raw_revert_def] >>
      rpt (ho_match_mp_tac first_emission_bind >> conj_tac
        >- (rpt strip_tac >> imp_res_tac first_emission_emit_helpers >> simp[]) >>
        gen_tac >> BETA_TAC) >>
      rpt strip_tac >> imp_res_tac first_emission_emit_helpers >> simp[]) >>
  simp[cs_extends_refl]
QED

Resume first_emission_raw_effect_call[log]:
  map_every qid_spec_tac [`b`, `x`, `a`] >>
  ho_match_mp_tac first_emission_pair_let >> conj_tac
  >- (ho_match_mp_tac first_emission_multi_exprs >> metis_tac[]) >>
  gen_tac >> Cases_on `expr_type h' = BaseT (BytesT (Fixed 32))` >> simp[]
  >- (ho_match_mp_tac first_emission_pair_let >> conj_tac
      >- metis_tac[first_emission_alloc_buffer] >>
      gen_tac >> ho_match_mp_tac first_emission_pair_let >> conj_tac
      >- (ho_match_mp_tac first_emission_lower_value >> metis_tac[]) >>
      gen_tac >> ho_match_mp_tac first_emission_pair_let >> conj_tac
      >- (rpt strip_tac >> imp_res_tac first_emission_emit_helpers >> simp[]) >>
      gen_tac >> ho_match_mp_tac first_emission_pair_let >> conj_tac
      >- (rpt strip_tac >> imp_res_tac first_emission_emit_helpers >> simp[]) >>
      simp[cs_extends_refl]) >>
  ho_match_mp_tac first_emission_pair_let >> conj_tac
  >- (ho_match_mp_tac first_emission_lower_value >> metis_tac[]) >>
  gen_tac >> ntac 3 (ho_match_mp_tac first_emission_pair_let >> conj_tac
    >- (rpt strip_tac >> imp_res_tac first_emission_emit_helpers >> simp[]) >>
    gen_tac) >> simp[cs_extends_refl]
QED

Finalise first_emission_raw_effect_call[local]

(* selfdestruct(to) lowers its argument, then emits SELFDESTRUCT; any other
   arity emits INVALID. *)
Theorem first_emission_invalid_call:
  (!ce ty e a x b. cfn ce ty e a = (x,b) ==>
    cs_extends a b /\
    ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
      a.cs_current_insts = b.cs_current_insts) \/
     (!fn. fn_has_code a b fn ==> ?bb i.
       lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
       isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))) ==>
  !ce rt ty args dr a x b.
  compile_call cfn ce rt ty SelfDestructTarget args dr a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  strip_tac >> rpt gen_tac >> Cases_on `args` >>
  simp[Once compile_call_def, LET_THM]
  >- (map_every qid_spec_tac [`b`, `x`, `a`] >>
      ho_match_mp_tac first_emission_pair_let >> conj_tac
      >- (rpt strip_tac >> drule_at Any
           (CONJUNCT1 first_emission_emit_helpers) >> simp[]) >> simp[cs_extends_refl]) >>
  Cases_on `t` >> simp[]
  >- (map_every qid_spec_tac [`b`, `x`, `a`] >>
      ho_match_mp_tac first_emission_pair_let >> conj_tac
      >- (ho_match_mp_tac first_emission_lower_value >> metis_tac[]) >>
      gen_tac >> ho_match_mp_tac first_emission_pair_let >> conj_tac
      >- (rpt strip_tac >> gvs[compile_selfdestruct_def] >> drule_at Any
           (CONJUNCT1 (CONJUNCT2 first_emission_emit_helpers)) >> simp[]) >>
      simp[cs_extends_refl]) >>
  map_every qid_spec_tac [`b`, `x`, `a`] >>
  ho_match_mp_tac first_emission_pair_let >> conj_tac
  >- (rpt strip_tac >> drule_at Any
       (CONJUNCT1 first_emission_emit_helpers) >> simp[]) >> simp[cs_extends_refl]
QED

Theorem first_emission_external_call_kwargs[local]:
  !ce addr av ats az mid rz rmin rm stat cv gas skip hd dv rt dt di a x b.
  compile_external_call_kwargs ce addr av ats az mid rz rmin rm stat cv gas
    skip hd dv rt dt di a = (x,b) ==>
  cs_extends a b /\
  (!fn. fn_has_code a b fn ==> ?bb i.
    lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
    isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI)
Proof
  rpt gen_tac >> simp_tac (srw_ss()) [compile_external_call_kwargs_def, LET_THM] >>
  map_every qid_spec_tac [`b`, `x`, `a`] >>
  ho_match_mp_tac first_emission_strong_bind >> conj_tac
  >- metis_tac[first_emission_alloc_buffer] >>
  gen_tac >> simp_tac (srw_ss()) [LET_THM] >>
  map_every qx_gen_tac [`a`, `x`, `b`] >>
  qmatch_goalsub_abbrev_tac `tail a = (x,b)` >>
  `!s. cs_extends s (SND (tail s)) /\
       EVERY (isPREFIX "@") (added_labels s (SND (tail s)))` suffices_by
    (strip_tac >> strip_tac >> first_x_assum (qspec_then `a` mp_tac) >> simp[]) >>
  gen_tac >> simp_tac (srw_ss()) [Abbr `tail`] >>
  rpt (FIRST [irule fresh_label_bind_labels >> rpt gen_tac >> disch_tac,
              irule comp_bind_labels >> conj_tac >> rpt gen_tac,
              irule comp_ignore_bind_labels >> conj_tac >> rpt gen_tac] >>
       BETA_TAC >> simp[LET_THM, emit_op_labels, emit_inst_labels, emit_void_labels,
         compile_alloc_buffer_labels, compile_abi_encode_values_to_buf_labels,
         compile_abi_decode_labels,
         compile_return_value_decode_labels, comp_return_labels])
  >~ [`new_block`] >- (irule new_block_action_labels >> simp[])
  >~ [`new_block`] >- (irule new_block_action_labels >> simp[]) >>
  IF_CASES_TAC >> simp[comp_return_labels, emit_op_labels,
                       compile_extcodesize_check_labels] >>
  rpt (FIRST [irule comp_bind_labels >> conj_tac,
              irule comp_ignore_bind_labels >> conj_tac] >>
       rpt gen_tac >> BETA_TAC >> simp[LET_THM, compile_alloc_buffer_labels,
         compile_abi_encode_values_to_buf_labels, emit_op_labels, comp_return_labels]) >>
  IF_CASES_TAC >>
  rpt (FIRST [irule comp_bind_labels >> conj_tac,
              irule comp_ignore_bind_labels >> conj_tac] >>
       rpt gen_tac >> BETA_TAC >> simp[compile_alloc_buffer_labels, emit_op_labels,
         compile_default_return_path_labels, compile_return_value_decode_labels,
         compile_abi_decode_labels, comp_return_labels])
QED

Theorem first_emission_ext_call_args:
  !cfn ce kw_es tys es.
  (!ce ty e a x b. cfn ce ty e a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))) ==>
  !a x b. compile_ext_call_args cfn ce kw_es tys es a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  ntac 3 gen_tac >> Induct_on `es` >> rpt gen_tac >> Cases_on `tys` >>
  simp[compile_ext_call_args_def, comp_return_def, cs_extends_refl] >>
  strip_tac >>
  ho_match_mp_tac first_emission_bind >> conj_tac >- metis_tac[] >>
  gen_tac >> ho_match_mp_tac first_emission_bind >> conj_tac
  >- metis_tac[first_emission_snapshot_vv] >>
  gen_tac >> ho_match_mp_tac first_emission_bind >> conj_tac
  >- (qpat_x_assum `!tys. _ ==> _` (qspec_then `t` mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >> disch_then ACCEPT_TAC) >>
  metis_tac[first_emission_return]
QED

Theorem first_emission_extcall:
  (!ce ty e a x b. cfn ce ty e a = (x,b) ==>
    cs_extends a b /\
    ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
      a.cs_current_insts = b.cs_current_insts) \/
     (!fn. fn_has_code a b fn ==> ?bb i.
       lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
       isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))) ==>
  !ce rt ty stat skip sig opts args dr a x b.
  compile_call cfn ce rt ty (ExtCall stat skip sig opts) args dr a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  strip_tac >> rpt gen_tac >> PairCases_on `sig` >> Cases_on `args` >>
  simp[Once compile_call_def, LET_THM] >>
  map_every qid_spec_tac [`b`, `x`, `a`]
  >- (ho_match_mp_tac first_emission_pair_let >> conj_tac
      >- (rpt strip_tac >> drule_at Any
           (CONJUNCT1 first_emission_emit_helpers) >> simp[]) >> simp[cs_extends_refl]) >>
  ho_match_mp_tac first_emission_pair_let >> conj_tac
  >- (ho_match_mp_tac first_emission_lower_value >> metis_tac[]) >>
  gen_tac >> ho_match_mp_tac first_emission_pair_let >> conj_tac
  >- (qspecl_then [`cfn`, `ce`, `DROP (LENGTH sig1) t`,
        `MAP (lowered_value_type ce) (TAKE (LENGTH sig1) t)`,
        `TAKE (LENGTH sig1) t`] mp_tac first_emission_ext_call_args >>
      impl_tac >- first_assum ACCEPT_TAC >> disch_then ACCEPT_TAC) >>
  gen_tac >> ho_match_mp_tac first_emission_pair_let >> conj_tac
  >- (drule first_emission_ext_call_kwargs >> disch_then MATCH_ACCEPT_TAC) >>
  gen_tac >> PairCases_on `v` >> simp_tac (srw_ss()) [LET_THM] >>
  Cases_on `v2` >> simp_tac (srw_ss()) [LET_THM]
  >- suspend "extcall_tail" >>
  PairCases_on `x` >> simp_tac (srw_ss()) [LET_THM] >>
  suspend "extcall_tail"
QED

Resume first_emission_extcall[extcall_tail]:
  markerLib.RESUME_TAC >>
  (Cases_on `v1` >> simp_tac (srw_ss()) [LET_THM]
  >- (ho_match_mp_tac first_emission_pair_let >> conj_tac
      >- (rpt strip_tac >> drule_at Any
            (CONJUNCT2 (CONJUNCT2 first_emission_emit_helpers)) >> simp[]) >>
      gen_tac >> ho_match_mp_tac first_emission_pair_let >> conj_tac
      >- (rpt strip_tac >> drule first_emission_external_call_kwargs >> simp[]) >>
      rpt gen_tac >> IF_CASES_TAC >> simp[cs_extends_refl]) >>
  ho_match_mp_tac first_emission_pair_let >> conj_tac
  >- (rpt strip_tac >> drule first_emission_external_call_kwargs >> simp[]) >>
  rpt gen_tac >> IF_CASES_TAC >> simp[cs_extends_refl])
QED

Finalise first_emission_extcall

Theorem first_emission_raw_call_outbuf[local]:
  !n a x b. compile_raw_call_outbuf n a = (x,b) ==>
  cs_extends a b /\
  (!fn. fn_has_code a b fn ==> ?bb i.
    lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
    isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI)
Proof
  gen_tac >> simp_tac (srw_ss()) [builtinSystemTheory.compile_raw_call_outbuf_def, LET_THM] >>
  Cases_on `n > 0` >> simp[] >>
  (ho_match_mp_tac first_emission_strong_bind >> conj_tac
   >- metis_tac[first_emission_alloc_buffer] >>
   rpt gen_tac >> simp_tac (srw_ss()) [LET_THM, comp_bind_def, comp_return_def] >>
   rpt strip_tac >> gvs[cs_extends_refl] >>
   Cases_on `emit_op ADD [buf_alloc.buf_operand; Lit 32w] b` >> gvs[] >>
   drule_at Any (CONJUNCT2 (CONJUNCT2 first_emission_emit_helpers)) >> simp[])
QED

Theorem first_emission_raw_calldata:
  (!ce ty e a x b. cfn ce ty e a = (x,b) ==>
    cs_extends a b /\
    ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
      a.cs_current_insts = b.cs_current_insts) \/
     (!fn. fn_has_code a b fn ==> ?bb i.
       lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
       isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))) ==>
  !ce rt ty rcf args dr a x b.
  compile_call cfn ce rt ty (RawCallCalldataTarget rcf) args dr a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  strip_tac >> rpt gen_tac >> Cases_on `args` >>
  simp[Once compile_call_def, LET_THM] >>
  map_every qid_spec_tac [`b`, `x`, `a`]
  >- (ho_match_mp_tac first_emission_pair_let >> conj_tac
      >- (rpt strip_tac >> drule_at Any
           (CONJUNCT1 first_emission_emit_helpers) >> simp[]) >> simp[cs_extends_refl]) >>
  ho_match_mp_tac first_emission_pair_let >> conj_tac
  >- (ho_match_mp_tac first_emission_lower_value >> metis_tac[]) >>
  gen_tac >> ho_match_mp_tac first_emission_pair_let >> conj_tac
  >- (drule first_emission_ext_call_kwargs >> disch_then MATCH_ACCEPT_TAC) >>
  gen_tac >> PairCases_on `v` >> simp_tac (srw_ss()) [LET_THM] >>
  Cases_on `v1` >> simp_tac (srw_ss()) [LET_THM]
  >- (ho_match_mp_tac first_emission_pair_let >> conj_tac
      >- (rpt strip_tac >> drule_at Any
           (CONJUNCT2 (CONJUNCT2 first_emission_emit_helpers)) >> simp[]) >>
      gen_tac >> suspend "raw_calldata_outbuf") >>
  suspend "raw_calldata_outbuf"
QED

Resume first_emission_raw_calldata[raw_calldata_outbuf]:
  markerLib.RESUME_TAC >>
  rewrite_tac[state_pair_let_bind] >>
  ho_match_mp_tac first_emission_strong >>
  ho_match_mp_tac first_emission_strong_bind >> conj_tac
  >- metis_tac[first_emission_raw_call_outbuf] >>
  qx_gen_tac `out` >> PairCases_on `out` >> simp_tac (srw_ss()) [LET_THM] >>
  map_every qx_gen_tac [`a`, `res`, `b`] >>
  qmatch_goalsub_abbrev_tac `tail a = (res,b)` >>
  `!s. cs_extends s (SND (tail s)) /\
       EVERY (isPREFIX "@") (added_labels s (SND (tail s)))` suffices_by
    (strip_tac >> strip_tac >> first_x_assum (qspec_then `a` mp_tac) >> simp[]) >>
  gen_tac >> simp_tac (srw_ss()) [Abbr `tail`] >>
  irule comp_bind_labels >> reverse conj_tac
  >- simp[compile_msg_data_to_memory_labels] >>
  map_every qx_gen_tac [`p`, `s`] >> PairCases_on `p` >> simp_tac (srw_ss()) [] >>
  irule comp_bind_labels >> reverse conj_tac
  >- simp[compile_raw_call_finish_labels] >>
  rpt gen_tac >> BETA_TAC >> IF_CASES_TAC >>
  simp[cs_extends_refl, loweringShapeDefsTheory.added_labels_def, DROP_LENGTH_TOO_LONG]
QED

Finalise first_emission_raw_calldata

Theorem first_emission_raw_call:
  (!ce ty e a x b. cfn ce ty e a = (x,b) ==>
    cs_extends a b /\
    ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
      a.cs_current_insts = b.cs_current_insts) \/
     (!fn. fn_has_code a b fn ==> ?bb i.
       lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
       isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))) ==>
  !ce rt ty rcf args dr a x b.
  compile_call cfn ce rt ty (RawCallTarget rcf) args dr a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  strip_tac >> rpt gen_tac >> Cases_on `args` >>
  simp[Once compile_call_def, LET_THM] >>
  map_every qid_spec_tac [`b`, `x`, `a`]
  >- (ho_match_mp_tac first_emission_pair_let >> conj_tac
      >- (rpt strip_tac >> drule_at Any
           (CONJUNCT1 first_emission_emit_helpers) >> simp[]) >> simp[cs_extends_refl]) >>
  Cases_on `t` >> simp[LET_THM]
  >- (ho_match_mp_tac first_emission_pair_let >> conj_tac
      >- (rpt strip_tac >> drule_at Any
           (CONJUNCT1 first_emission_emit_helpers) >> simp[]) >> simp[cs_extends_refl]) >>
  ntac 2 (ho_match_mp_tac first_emission_pair_let >> conj_tac
    >- (ho_match_mp_tac first_emission_lower_value >> metis_tac[]) >> gen_tac) >>
  ntac 2 (ho_match_mp_tac first_emission_pair_let >> conj_tac
    >- (rpt strip_tac >> drule_at Any
         (CONJUNCT2 (CONJUNCT2 first_emission_emit_helpers)) >> simp[]) >> gen_tac) >>
  ho_match_mp_tac first_emission_pair_let >> conj_tac
  >- (drule first_emission_ext_call_kwargs >> disch_then MATCH_ACCEPT_TAC) >>
  gen_tac >> PairCases_on `v` >> simp_tac (srw_ss()) [LET_THM] >>
  Cases_on `v1` >> simp_tac (srw_ss()) [LET_THM]
  >- (ho_match_mp_tac first_emission_pair_let >> conj_tac
      >- (rpt strip_tac >> drule_at Any
           (CONJUNCT2 (CONJUNCT2 first_emission_emit_helpers)) >> simp[]) >>
      gen_tac >> suspend "raw_call_outbuf") >>
  suspend "raw_call_outbuf"
QED

Resume first_emission_raw_call[raw_call_outbuf]:
  markerLib.RESUME_TAC >> rewrite_tac[state_pair_let_bind] >>
  ho_match_mp_tac first_emission_strong >>
  ho_match_mp_tac first_emission_strong_bind >> conj_tac
  >- metis_tac[first_emission_raw_call_outbuf] >>
  qx_gen_tac `out` >> PairCases_on `out` >> simp_tac (srw_ss()) [LET_THM] >>
  map_every qx_gen_tac [`a`, `res`, `b`] >>
  qmatch_goalsub_abbrev_tac `tail a = (res,b)` >>
  `!s. cs_extends s (SND (tail s)) /\
       EVERY (isPREFIX "@") (added_labels s (SND (tail s)))` suffices_by
    (strip_tac >> strip_tac >> first_x_assum (qspec_then `a` mp_tac) >> simp[]) >>
  gen_tac >> simp_tac (srw_ss()) [Abbr `tail`] >>
  irule comp_bind_labels >> reverse conj_tac
  >- simp[compile_raw_call_finish_labels] >>
  rpt gen_tac >> BETA_TAC >> IF_CASES_TAC >>
  simp[cs_extends_refl, loweringShapeDefsTheory.added_labels_def, DROP_LENGTH_TOO_LONG]
QED

Finalise first_emission_raw_call

Theorem lower_value_extension_only[local]:
  (!ce ty e s. cs_extends s (SND (cfn ce ty e s))) ==>
  !ce ty e. cs_appends (lower_value cfn ce ty e)
Proof
  strip_tac >> rpt gen_tac >> rewrite_tac[lower_value_def] >>
  irule cs_appends_bind >> reverse conj_tac
  >- (rw[cs_appends_def] >> first_x_assum (qspecl_then [`ce`, `ty`, `e`, `st`] mp_tac) >> simp[]) >>
  qx_gen_tac `vv` >> rw[cs_appends_def] >>
  qspecl_then [`ce`, `vv`, `st`] mp_tac (cj 1 unwrap_value_labels) >> simp[]
QED

Theorem create_ctor_args_extension_only[local]:
  (!ce ty e s. cs_extends s (SND (cfn ce ty e s))) ==>
  !es ce. cs_appends (compile_create_ctor_args cfn ce es)
Proof
  strip_tac >> Induct >> rpt gen_tac >> rewrite_tac[compile_create_ctor_args_def]
  >- simp[cs_appends_return] >>
  irule cs_appends_bind >> reverse conj_tac
  >- (rw[cs_appends_def] >> first_x_assum (qspecl_then [`ce`, `expr_type h`, `h`, `st`] mp_tac) >> simp[]) >>
  gen_tac >> BETA_TAC >> irule cs_appends_bind >> reverse conj_tac
  >- (rw[cs_appends_def] >>
      metis_tac[cj 1 compile_snapshot_vv_labels, pairTheory.SND]) >>
  gen_tac >> BETA_TAC >> irule cs_appends_bind >> reverse conj_tac
  >- first_x_assum MATCH_ACCEPT_TAC >>
  simp[cs_appends_return]
QED

Theorem create_salt_extension_only[local]:
  (!ce ty e s. cs_extends s (SND (cfn ce ty e s))) ==>
  !ce se. cs_appends (compile_create_salt cfn ce se)
Proof
  strip_tac >> rpt gen_tac >> Cases_on `se` >>
  rewrite_tac[compile_create_salt_def]
  >- simp[cs_appends_return] >>
  irule cs_appends_bind >> reverse conj_tac
  >- (irule lower_value_extension_only >> first_assum ACCEPT_TAC) >>
  simp[cs_appends_return]
QED

Theorem create_blueprint_args_extension_only[local]:
  (!ce ty e s. cs_extends s (SND (cfn ce ty e s))) ==>
  !ce raw later_es es. cs_appends (compile_create_blueprint_args cfn ce raw later_es es)
Proof
  strip_tac >> rpt gen_tac >> Cases_on `raw` >>
  simp_tac (srw_ss()) [compile_create_blueprint_args_def, LET_THM]
  >- (Cases_on `es` >> simp_tac (srw_ss()) []
      >- (irule cs_appends_ignore_bind >> simp[cs_appends_emit_helpers, cs_appends_return]) >>
      Cases_on `t` >> simp_tac (srw_ss()) []
      >- (irule cs_appends_bind >> reverse conj_tac
          >- (rw[cs_appends_def] >> metis_tac[pairTheory.SND]) >>
          gen_tac >> BETA_TAC >> irule cs_appends_bind >> reverse conj_tac
          >- (rw[cs_appends_def] >>
              metis_tac[cj 1 compile_snapshot_vv_labels, pairTheory.SND]) >>
          gen_tac >> BETA_TAC >> irule cs_appends_bind >> reverse conj_tac
          >- (rw[cs_appends_def] >>
              metis_tac[cj 1 unwrap_value_labels, pairTheory.SND]) >>
          gen_tac >> BETA_TAC >> irule cs_appends_bind >> reverse conj_tac
          >- simp[cs_appends_emit_helpers] >>
          gen_tac >> BETA_TAC >> irule cs_appends_bind >> reverse conj_tac
          >- simp[cs_appends_emit_helpers] >> simp[cs_appends_return]) >>
      irule cs_appends_ignore_bind >> simp[cs_appends_emit_helpers, cs_appends_return]) >>
  Cases_on `es = []` >> simp[]
  >- simp[cs_appends_return] >>
  irule cs_appends_bind >> reverse conj_tac
  >- (irule create_ctor_args_extension_only >> first_assum ACCEPT_TAC) >>
  gen_tac >> BETA_TAC >> irule cs_appends_bind >> reverse conj_tac
  >- (rw[cs_appends_def] >> metis_tac[cj 1 compile_alloc_buffer_labels, pairTheory.SND]) >>
  gen_tac >> BETA_TAC >> irule cs_appends_bind >> reverse conj_tac
  >- (rw[cs_appends_def] >> metis_tac[cj 1 compile_abi_encode_values_to_buf_labels, pairTheory.SND]) >>
  simp[cs_appends_return]
QED

Theorem raw_create_suffix_extension_only[local]:
  (!ce ty e s. cs_extends s (SND (cfn ce ty e s))) ==>
  !ce bytecode value es salt rof maxlen abi_size tys.
  cs_appends
    (do len <- emit_op MLOAD [bytecode];
        data <- emit_op ADD [bytecode; Lit 32w];
        (ptr,total) <-
          (if es = [] then return (data,len)
           else do vals <- compile_create_ctor_args cfn ce es;
                   buf <- compile_alloc_buffer (maxlen + abi_size);
                   compile_copy_memory_dynamic buf.buf_operand data len;
                   dst <- emit_op ADD [buf.buf_operand; len];
                   args_len <- compile_abi_encode_values_to_buf ce dst (ZIP (vals,tys));
                   total <- emit_op ADD [len; args_len];
                   return (buf.buf_operand,total)
                od);
        value <- lower_value cfn ce (expr_type value) value;
        salt <- compile_create_salt cfn ce salt;
        compile_create_dispatch ptr total value salt rof
     od)
Proof
  strip_tac >> rpt gen_tac >>
  ntac 2 (irule cs_appends_bind >> reverse conj_tac
    >- simp[cs_appends_emit_helpers] >> gen_tac >> BETA_TAC) >>
  irule cs_appends_bind >> reverse conj_tac
  >- (IF_CASES_TAC >> simp[cs_appends_return] >>
      irule cs_appends_bind >> reverse conj_tac
      >- (irule create_ctor_args_extension_only >> first_assum ACCEPT_TAC) >>
      gen_tac >> BETA_TAC >> irule cs_appends_bind >> reverse conj_tac
      >- (rw[cs_appends_def] >> metis_tac[cj 1 compile_alloc_buffer_labels, pairTheory.SND]) >>
      gen_tac >> BETA_TAC >> irule cs_appends_ignore_bind >> conj_tac
      >- (rw[cs_appends_def] >> metis_tac[cj 1 compile_copy_memory_dynamic_labels, pairTheory.SND]) >>
      irule cs_appends_bind >> reverse conj_tac
      >- simp[cs_appends_emit_helpers] >>
      gen_tac >> BETA_TAC >> irule cs_appends_bind >> reverse conj_tac
      >- (rw[cs_appends_def] >> metis_tac[cj 1 compile_abi_encode_values_to_buf_labels, pairTheory.SND]) >>
      gen_tac >> BETA_TAC >> irule cs_appends_bind >>
      simp[cs_appends_emit_helpers, cs_appends_return]) >>
  qx_gen_tac `pl` >> PairCases_on `pl` >> simp_tac (srw_ss()) [] >>
  irule cs_appends_bind >> reverse conj_tac
  >- (irule lower_value_extension_only >> first_assum ACCEPT_TAC) >>
  gen_tac >> BETA_TAC >> irule cs_appends_bind >> reverse conj_tac
  >- (irule create_salt_extension_only >> first_assum ACCEPT_TAC) >>
  gen_tac >> BETA_TAC >> rw[cs_appends_def] >>
  metis_tac[cj 1 compile_create_dispatch_labels, pairTheory.SND]
QED

Theorem raw_create_extension_only[local]:
  (!ce ty e s. cs_extends s (SND (cfn ce ty e s))) ==>
  !ce bytecode value es salt rof.
    cs_appends (compile_raw_create cfn ce bytecode value es salt rof)
Proof
  strip_tac >> rpt gen_tac >>
  simp_tac (srw_ss()) [compile_raw_create_def, LET_THM] >>
  irule cs_appends_bind >> reverse conj_tac
  >- (rw[cs_appends_def] >> metis_tac[pairTheory.SND]) >>
  gen_tac >> BETA_TAC >> irule cs_appends_bind >> reverse conj_tac
  >- (rw[cs_appends_def] >> metis_tac[cj 1 compile_create_snapshot_labels, pairTheory.SND]) >>
  gen_tac >> BETA_TAC >> irule raw_create_suffix_extension_only >> first_assum ACCEPT_TAC
QED

Theorem create_call_extension_only:
  (!ce ty e s. cs_extends s (SND (cfn ce ty e s))) ==>
  !ce ck salt rof es. cs_appends (compile_create_call cfn ce ck salt rof es)
Proof
  strip_tac >> rpt gen_tac >> Cases_on `es`
  >- (simp[compile_create_call_def] >> irule cs_appends_ignore_bind >>
      simp[cs_appends_emit_helpers, cs_appends_return]) >>
  Cases_on `t`
  >- (simp[compile_create_call_def] >> irule cs_appends_ignore_bind >>
      simp[cs_appends_emit_helpers, cs_appends_return]) >>
  simp_tac (srw_ss()) [compile_create_call_def] >> IF_CASES_TAC
  >- (irule cs_appends_ignore_bind >> simp[cs_appends_emit_helpers, cs_appends_return]) >>
  Cases_on `ck` >> simp_tac (srw_ss()) [LET_THM]
  >~ [`cs_appends (compile_raw_create _ _ _ _ _ _ _)`]
  >- (irule raw_create_extension_only >> first_assum ACCEPT_TAC)
  >~ [`compile_create_blueprint_args`]
  >- (irule cs_appends_bind >> reverse conj_tac
      >- (irule lower_value_extension_only >> first_assum ACCEPT_TAC) >>
      gen_tac >> BETA_TAC >> irule cs_appends_bind >> reverse conj_tac
      >- (irule create_blueprint_args_extension_only >> first_assum ACCEPT_TAC) >>
      qx_gen_tac `pl` >> PairCases_on `pl` >> simp_tac (srw_ss()) [] >>
      ntac 2 (irule cs_appends_bind >> reverse conj_tac
        >- (FIRST [irule lower_value_extension_only,
                   irule create_salt_extension_only] >> first_assum ACCEPT_TAC) >>
        gen_tac >> BETA_TAC) >>
      irule cs_appends_bind >> reverse conj_tac
      >- (rpt CASE_TAC >> simp[cs_appends_return] >>
          irule lower_value_extension_only >> first_assum ACCEPT_TAC) >>
      gen_tac >> BETA_TAC >> irule cs_appends_bind >> reverse conj_tac
      >- (rw[cs_appends_def] >> metis_tac[cj 1 compile_create_blueprint_check_labels, pairTheory.SND]) >>
      gen_tac >> BETA_TAC >> rw[cs_appends_def] >>
      metis_tac[cj 1 compile_create_blueprint_append_labels, pairTheory.SND]) >>
  ntac 2 (irule cs_appends_bind >> reverse conj_tac
    >- (irule lower_value_extension_only >> first_assum ACCEPT_TAC) >>
    gen_tac >> BETA_TAC)
  >~ [`cs_appends (comp_bind (compile_create_proxy_buf _) _)`]
  >- (irule cs_appends_bind >> reverse conj_tac
      >- (rw[cs_appends_def] >> metis_tac[cj 1 compile_create_proxy_buf_labels, pairTheory.SND]) >>
      gen_tac >> BETA_TAC >> irule cs_appends_bind >> reverse conj_tac
      >- (irule create_salt_extension_only >> first_assum ACCEPT_TAC) >>
      gen_tac >> BETA_TAC >> rw[cs_appends_def] >>
      metis_tac[cj 1 compile_create_dispatch_labels, pairTheory.SND])
  >~ [`cs_appends (comp_bind _ (\salt. compile_create_copy _ _ salt _))`]
  >- (irule cs_appends_bind >> reverse conj_tac
      >- (irule create_salt_extension_only >> first_assum ACCEPT_TAC) >>
      gen_tac >> BETA_TAC >> rw[cs_appends_def] >>
      metis_tac[cj 1 compile_create_copy_labels, pairTheory.SND])
QED


Theorem first_emission_create_snapshot[local]:
  !ce vv ty a x b. compile_create_snapshot ce vv ty a = (x,b) ==>
  cs_extends a b /\
  (!fn. fn_has_code a b fn ==> ?bb i.
    lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
    isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI)
Proof
  rpt gen_tac >> simp_tac (srw_ss()) [compile_create_snapshot_def, LET_THM] >>
  map_every qid_spec_tac [`b`, `x`, `a`] >>
  ho_match_mp_tac first_emission_strong_bind >> conj_tac
  >- metis_tac[first_emission_alloc_buffer] >>
  gen_tac >> map_every qx_gen_tac [`a`, `x`, `b`] >>
  qmatch_goalsub_abbrev_tac `tail a = (x,b)` >>
  `!s. cs_extends s (SND (tail s)) /\
       EVERY (isPREFIX "@") (added_labels s (SND (tail s)))` suffices_by
    (strip_tac >> strip_tac >> first_x_assum (qspec_then `a` mp_tac) >> simp[]) >>
  gen_tac >> simp_tac (srw_ss()) [Abbr `tail`] >>
  irule comp_ignore_bind_labels >> reverse conj_tac
  >- simp[comp_return_labels] >>
  Cases_on `vv_location vv` >> simp_tac (srw_ss()) []
  >- (rpt (irule comp_bind_labels >> conj_tac >> rpt gen_tac >> BETA_TAC >>
           simp[emit_op_labels, compile_copy_memory_dynamic_labels])) >>
  rename1 `vv_location vv = SOME loc` >> Cases_on `loc` >> simp_tac (srw_ss()) [] >>
  rpt (FIRST [irule comp_bind_labels >> conj_tac,
              irule comp_ignore_bind_labels >> conj_tac] >>
       rpt gen_tac >> BETA_TAC >>
       simp[contextTheory.compile_slot_to_memory_def, compile_word_copy_loop_labels,
            compile_imm_copy_to_memory_labels, emit_op_labels,
            compile_copy_memory_dynamic_labels, comp_return_labels])
QED

Theorem first_emission_raw_create:
  (!ce ty e a x b. cfn ce ty e a = (x,b) ==>
    cs_extends a b /\
    ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
      a.cs_current_insts = b.cs_current_insts) \/
     (!fn. fn_has_code a b fn ==> ?bb i.
       lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
       isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))) ==>
  !ce bytecode value es salt rof a x b.
  compile_raw_create cfn ce bytecode value es salt rof a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  strip_tac >>
  `!ce ty e s. cs_extends s (SND (cfn ce ty e s))` by
    (rpt gen_tac >> Cases_on `cfn ce ty e s` >>
     first_x_assum drule >> simp[]) >>
  rpt gen_tac >> simp_tac (srw_ss()) [compile_raw_create_def, LET_THM] >>
  map_every qid_spec_tac [`b`, `x`, `a`] >>
  ho_match_mp_tac first_emission_bind >> conj_tac
  >- metis_tac[] >>
  gen_tac >> BETA_TAC >> ho_match_mp_tac first_emission_strong >>
  ho_match_mp_tac first_emission_strong_bind >> conj_tac
  >- metis_tac[first_emission_create_snapshot] >>
  gen_tac >> BETA_TAC >> map_every qx_gen_tac [`a`, `res`, `b`] >>
  qmatch_goalsub_abbrev_tac `tail a = (res,b)` >>
  `cs_appends tail` by
    (simp_tac (srw_ss()) [Abbr `tail`] >>
     irule raw_create_suffix_extension_only >> first_assum ACCEPT_TAC) >>
  gvs[cs_appends_def]
QED

Theorem first_emission_create_proxy_buf[local]:
  !target a x b. compile_create_proxy_buf target a = (x,b) ==>
  cs_extends a b /\
  (!fn. fn_has_code a b fn ==> ?bb i.
    lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
    isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI)
Proof
  rpt gen_tac >> rewrite_tac[builtinCreateTheory.compile_create_proxy_buf_def] >>
  map_every qid_spec_tac [`b`, `x`, `a`] >>
  ho_match_mp_tac first_emission_strong_bind >> conj_tac
  >- metis_tac[first_emission_alloc_buffer] >>
  gen_tac >> map_every qx_gen_tac [`a`, `x`, `b`] >>
  qmatch_goalsub_abbrev_tac `tail a = (x,b)` >>
  `!s. cs_extends s (SND (tail s)) /\
       EVERY (isPREFIX "@") (added_labels s (SND (tail s)))` suffices_by
    (strip_tac >> strip_tac >> first_x_assum (qspec_then `a` mp_tac) >> simp[]) >>
  gen_tac >> simp_tac (srw_ss()) [Abbr `tail`] >>
  rpt (FIRST [irule comp_bind_labels >> conj_tac,
              irule comp_ignore_bind_labels >> conj_tac] >>
       rpt gen_tac >> BETA_TAC >>
       simp[comp_return_labels, emit_op_labels, emit_void_labels])
QED

Theorem first_emission_create_copy[local]:
  !target value salt rof a x b. compile_create_copy target value salt rof a = (x,b) ==>
  cs_extends a b /\
  (!fn. fn_has_code a b fn ==> ?bb i.
    lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
    isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI)
Proof
  rpt gen_tac >> simp_tac (srw_ss()) [builtinCreateTheory.compile_create_copy_def, LET_THM] >>
  map_every qid_spec_tac [`b`, `x`, `a`] >>
  ho_match_mp_tac first_emission_strong_bind >> conj_tac
  >- (rpt strip_tac >> drule_at Any
       (CONJUNCT2 (CONJUNCT2 first_emission_emit_helpers)) >> simp[]) >>
  gen_tac >> map_every qx_gen_tac [`a`, `x`, `b`] >>
  qmatch_goalsub_abbrev_tac `tail a = (x,b)` >>
  `!s. cs_extends s (SND (tail s)) /\
       EVERY (isPREFIX "@") (added_labels s (SND (tail s)))` suffices_by
    (strip_tac >> strip_tac >> first_x_assum (qspec_then `a` mp_tac) >> simp[]) >>
  gen_tac >> Cases_on `salt` >> Cases_on `rof` >>
  simp_tac (srw_ss()) [Abbr `tail`] >>
  rpt (FIRST [irule comp_bind_labels >> conj_tac,
              irule comp_ignore_bind_labels >> conj_tac] >>
       rpt gen_tac >> BETA_TAC >>
       simp[comp_return_labels, emit_op_labels, emit_void_labels,
            compile_alloc_dynamic_labels, compile_check_create_result_labels])
QED

Theorem first_emission_create_salt[local]:
  (!ce ty e a x b. cfn ce ty e a = (x,b) ==>
    cs_extends a b /\
    ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
      a.cs_current_insts = b.cs_current_insts) \/
     (!fn. fn_has_code a b fn ==> ?bb i.
       lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
       isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))) ==>
  !ce se a x b. compile_create_salt cfn ce se a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  strip_tac >> map_every qx_gen_tac [`ce`, `se`] >> Cases_on `se`
  >- simp[compile_create_salt_def, comp_return_def, cs_extends_refl] >>
  rewrite_tac[compile_create_salt_def] >> ho_match_mp_tac first_emission_bind >> conj_tac
  >- (ho_match_mp_tac first_emission_lower_value >> metis_tac[]) >>
  simp[comp_return_def, cs_extends_refl]
QED

Theorem first_emission_create_ctor_args[local]:
  (!ce ty e a x b. cfn ce ty e a = (x,b) ==>
    cs_extends a b /\
    ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
      a.cs_current_insts = b.cs_current_insts) \/
     (!fn. fn_has_code a b fn ==> ?bb i.
       lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
       isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))) ==>
  !es ce a x b. compile_create_ctor_args cfn ce es a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  strip_tac >> Induct >> rpt gen_tac >> rewrite_tac[compile_create_ctor_args_def]
  >- simp[comp_return_def, cs_extends_refl] >>
  map_every qid_spec_tac [`b`, `x`, `a`] >>
  ho_match_mp_tac first_emission_bind >> conj_tac >- metis_tac[] >>
  gen_tac >> ho_match_mp_tac first_emission_bind >> conj_tac
  >- metis_tac[first_emission_snapshot_vv] >>
  gen_tac >> ho_match_mp_tac first_emission_bind >> conj_tac
  >- first_x_assum MATCH_ACCEPT_TAC >>
  metis_tac[first_emission_return]
QED

Theorem first_emission_create_blueprint_args:
  (!ce ty e a x b. cfn ce ty e a = (x,b) ==>
    cs_extends a b /\
    ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
      a.cs_current_insts = b.cs_current_insts) \/
     (!fn. fn_has_code a b fn ==> ?bb i.
       lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
       isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))) ==>
  !ce raw later_es es a x b.
  compile_create_blueprint_args cfn ce raw later_es es a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  strip_tac >> map_every qx_gen_tac [`ce`, `raw`, `later_es`, `es`] >>
  Cases_on `raw` >> simp_tac (srw_ss()) [compile_create_blueprint_args_def, LET_THM]
  >- (Cases_on `es` >> simp_tac (srw_ss()) []
      >- suspend "invalid_blueprint_args" >>
      Cases_on `t` >> simp_tac (srw_ss()) []
      >- (ho_match_mp_tac first_emission_bind >> conj_tac >- metis_tac[] >>
          gen_tac >> ho_match_mp_tac first_emission_bind >> conj_tac
          >- metis_tac[first_emission_snapshot_vv] >>
          gen_tac >> ho_match_mp_tac first_emission_bind >> conj_tac
          >- metis_tac[first_emission_unwrap_value] >>
          gen_tac >> ho_match_mp_tac first_emission_strong >>
          ho_match_mp_tac first_emission_strong_bind >> conj_tac
          >- (rpt strip_tac >> drule_at Any
               (CONJUNCT2 (CONJUNCT2 first_emission_emit_helpers)) >> simp[]) >>
          gen_tac >> simp[GSYM cs_appends_def] >>
          CONV_TAC (DEPTH_CONV ETA_CONV) >>
          irule cs_appends_bind >> simp[cs_appends_emit_helpers, cs_appends_return]) >>
      suspend "invalid_blueprint_args") >>
  Cases_on `es = []` >> simp[]
  >- simp[comp_return_def, cs_extends_refl] >>
  ho_match_mp_tac first_emission_bind >> conj_tac
  >- (drule first_emission_create_ctor_args >>
      disch_then (qspecl_then [`es`, `ce`] ACCEPT_TAC)) >>
  gen_tac >> ho_match_mp_tac first_emission_strong >>
  ho_match_mp_tac first_emission_strong_bind >> conj_tac
  >- metis_tac[first_emission_alloc_buffer] >>
  gen_tac >> simp[GSYM cs_appends_def] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  irule cs_appends_bind >> simp[cs_appends_return] >> rw[cs_appends_def] >>
  metis_tac[cj 1 compile_abi_encode_values_to_buf_labels, pairTheory.SND]
QED

Resume first_emission_create_blueprint_args[invalid_blueprint_args]:
  markerLib.RESUME_TAC >> (
  rewrite_tac[comp_ignore_bind_def] >> ho_match_mp_tac first_emission_bind >> conj_tac
  >- (rpt strip_tac >> drule_at Any
       (CONJUNCT1 first_emission_emit_helpers) >> simp[]) >>
  simp[comp_return_def, cs_extends_refl])
QED

Finalise first_emission_create_blueprint_args

Theorem first_emission_create_call:
  (!ce ty e a x b. cfn ce ty e a = (x,b) ==>
    cs_extends a b /\
    ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
      a.cs_current_insts = b.cs_current_insts) \/
     (!fn. fn_has_code a b fn ==> ?bb i.
       lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
       isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))) ==>
  !ce ck salt rof es a x b. compile_create_call cfn ce ck salt rof es a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  strip_tac >>
  `!ce ty e s. cs_extends s (SND (cfn ce ty e s))` by
    (rpt gen_tac >> Cases_on `cfn ce ty e s` >> first_x_assum drule >> simp[]) >>
  map_every qx_gen_tac [`ce`, `ck`, `salt`, `rof`, `es`] >> Cases_on `es`
  >- (simp_tac (srw_ss()) [compile_create_call_def] >> suspend "invalid_create") >>
  Cases_on `t`
  >- (simp_tac (srw_ss()) [compile_create_call_def] >> suspend "invalid_create") >>
  simp_tac (srw_ss()) [compile_create_call_def] >> IF_CASES_TAC
  >- suspend "invalid_create" >>
  Cases_on `ck` >> simp_tac (srw_ss()) [LET_THM]
  >~ [`compile_raw_create`]
  >- (drule first_emission_raw_create >> disch_then MATCH_ACCEPT_TAC)
  >~ [`compile_create_blueprint_args`]
  >- (ho_match_mp_tac first_emission_bind >> conj_tac
      >- (ho_match_mp_tac first_emission_lower_value >> metis_tac[]) >>
      gen_tac >> ho_match_mp_tac first_emission_bind >> conj_tac
      >- (qmatch_goalsub_abbrev_tac
            `compile_create_blueprint_args cfn ce raw later_es ctor_es` >>
          drule first_emission_create_blueprint_args >>
          disch_then (qspecl_then [`ce`, `raw`, `later_es`, `ctor_es`] ACCEPT_TAC)) >>
      qx_gen_tac `pl` >> PairCases_on `pl` >> simp_tac (srw_ss()) [] >>
      ho_match_mp_tac first_emission_bind >> conj_tac
      >- (ho_match_mp_tac first_emission_lower_value >> metis_tac[]) >>
      gen_tac >> BETA_TAC >> suspend "blueprint") >>
  ntac 2 (ho_match_mp_tac first_emission_bind >> conj_tac
    >- (ho_match_mp_tac first_emission_lower_value >> metis_tac[]) >>
    gen_tac >> BETA_TAC)
  >~ [`compile_create_proxy_buf`] >- suspend "proxy"
  >~ [`compile_create_copy`] >- suspend "copy"
QED

Resume first_emission_create_call[invalid_create]:
  markerLib.RESUME_TAC >> (
  rewrite_tac[comp_ignore_bind_def] >> ho_match_mp_tac first_emission_bind >> conj_tac
  >- (rpt strip_tac >> drule_at Any
       (CONJUNCT1 first_emission_emit_helpers) >> simp[]) >>
  simp[comp_return_def, cs_extends_refl])
QED

Resume first_emission_create_call[proxy]:
  ho_match_mp_tac first_emission_strong >>
  ho_match_mp_tac first_emission_strong_bind >> conj_tac
  >- metis_tac[first_emission_create_proxy_buf] >>
  gen_tac >> BETA_TAC >> map_every qx_gen_tac [`a`, `res`, `b`] >>
  qmatch_goalsub_abbrev_tac `tail a = (res,b)` >>
  `cs_appends tail` by
    (simp_tac (srw_ss()) [Abbr `tail`] >> irule cs_appends_bind >> reverse conj_tac
     >- (irule create_salt_extension_only >> first_assum ACCEPT_TAC) >>
     gen_tac >> BETA_TAC >> rw[cs_appends_def] >>
     metis_tac[cj 1 compile_create_dispatch_labels, pairTheory.SND]) >>
  gvs[cs_appends_def]
QED

Resume first_emission_create_call[copy]:
  ho_match_mp_tac first_emission_bind >> conj_tac
  >- (drule first_emission_create_salt >> disch_then MATCH_ACCEPT_TAC) >>
  gen_tac >> BETA_TAC >> ho_match_mp_tac first_emission_strong >>
  metis_tac[first_emission_create_copy]
QED

Resume first_emission_create_call[blueprint]:
  ho_match_mp_tac first_emission_bind >> conj_tac
  >- (drule first_emission_create_salt >> disch_then MATCH_ACCEPT_TAC) >>
  gen_tac >> BETA_TAC >> ho_match_mp_tac first_emission_bind >> conj_tac
  >- (rpt CASE_TAC >> simp[comp_return_def, cs_extends_refl] >>
      ho_match_mp_tac first_emission_lower_value >> metis_tac[]) >>
  gen_tac >> BETA_TAC >> ho_match_mp_tac first_emission_strong >>
  ho_match_mp_tac first_emission_strong_bind >> conj_tac
  >- metis_tac[compilerFirstEmissionTheory.ctor_create_blueprint_check_first_emission_strong] >>
  gen_tac >> BETA_TAC >> map_every qx_gen_tac [`a`, `res`, `last`] >>
  qmatch_goalsub_abbrev_tac `tail a = (res,last)` >>
  `cs_appends tail` by
    (simp_tac (srw_ss()) [Abbr `tail`] >>
     rw[cs_appends_def] >> metis_tac[cj 1 compile_create_blueprint_append_labels, pairTheory.SND]) >>
  gvs[cs_appends_def]
QED

Finalise first_emission_create_call

Theorem first_emission_call:
  (!ce ty e a x b. cfn ce ty e a = (x,b) ==>
    cs_extends a b /\
    ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
      a.cs_current_insts = b.cs_current_insts) \/
     (!fn. fn_has_code a b fn ==> ?bb i.
       lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
       isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))) ==>
  !ce rt ty target es dr a x b. compile_call cfn ce rt ty target es dr a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  strip_tac >> map_every qx_gen_tac [`ce`, `rt`, `ty`, `target`, `es`, `dr`] >>
  Cases_on `target`
  >- (drule first_emission_intcall >> disch_then MATCH_ACCEPT_TAC)
  >- (drule first_emission_extcall >> disch_then MATCH_ACCEPT_TAC)
  >- (drule first_emission_send >> disch_then MATCH_ACCEPT_TAC)
  >- (drule first_emission_raw_call >> disch_then MATCH_ACCEPT_TAC)
  >- (drule first_emission_raw_calldata >> disch_then MATCH_ACCEPT_TAC)
  >- (drule first_emission_raw_effect_call >> metis_tac[])
  >- (drule first_emission_raw_effect_call >> metis_tac[])
  >- (drule first_emission_invalid_call >> disch_then MATCH_ACCEPT_TAC) >>
  simp_tac (srw_ss()) [compile_call_def] >>
  ho_match_mp_tac first_emission_as_stack_val >>
  drule first_emission_create_call >> disch_then MATCH_ACCEPT_TAC
QED

Theorem first_emission_env_var[local]:
  !item a x b. compile_env_var item a = (x,b) ==>
  cs_extends a b /\
  (!fn. fn_has_code a b fn ==> ?bb i.
    lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
    isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI)
Proof
  gen_tac >> Cases_on `item`
  >~ [`compile_env_var PrevHash`]
  >- (rewrite_tac[compile_env_var_def] >>
      ho_match_mp_tac first_emission_strong_bind >> conj_tac
      >- (rpt strip_tac >> drule_at Any
           (CONJUNCT2 (CONJUNCT2 first_emission_emit_helpers)) >> simp[]) >>
      gen_tac >> simp[GSYM cs_appends_def] >>
      CONV_TAC (DEPTH_CONV ETA_CONV) >>
      irule cs_appends_bind >> simp[cs_appends_emit_helpers]) >>
  rewrite_tac[compile_env_var_def] >>
  rpt strip_tac >> drule_at Any
    (CONJUNCT2 (CONJUNCT2 first_emission_emit_helpers)) >> simp[]
QED

Theorem first_emission_builtin_environment:
  !cfn ce ret_ty ty bi args a x b.
  ((?item. bi = Env item) \/ bi = CalldataLen) /\
  compile_builtin_dispatch_body cfn ce ret_ty ty bi args a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  rpt gen_tac >> disch_then (CONJUNCTS_THEN2 strip_assume_tac mp_tac) >>
  gvs[compile_builtin_dispatch_body_def] >>
  map_every qid_spec_tac [`b`, `x`, `a`] >>
  ho_match_mp_tac first_emission_as_stack_val
  >- metis_tac[first_emission_env_var] >>
  rewrite_tac[builtinSimpleTheory.compile_builtin_calldatasize_def] >>
  rpt strip_tac >> drule_at Any
    (CONJUNCT2 (CONJUNCT2 first_emission_emit_helpers)) >> simp[]
QED

Theorem first_emission_invert[local]:
  !v ty ce a x b. compile_invert v ty ce a = (x,b) ==>
  cs_extends a b /\
  (!fn. fn_has_code a b fn ==> ?bb i.
    lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
    isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI)
Proof
  rpt gen_tac >> Cases_on `ty` >> rewrite_tac[compile_invert_def, LET_THM] >>
  metis_tac[
    SRULE [] (Q.SPEC `NOT` (CONJUNCT2 (CONJUNCT2 first_emission_emit_helpers))),
    SRULE [] (Q.SPEC `XOR` (CONJUNCT2 (CONJUNCT2 first_emission_emit_helpers)))]
QED

Theorem first_emission_neg[local]:
  !v ty a x b. compile_neg v ty a = (x,b) ==>
  cs_extends a b /\
  (!fn. fn_has_code a b fn ==> ?bb i.
    lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
    isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI)
Proof
  rpt gen_tac >> simp_tac (srw_ss()) [compile_neg_def, LET_THM, pairTheory.UNCURRY] >>
  map_every qid_spec_tac [`b`, `x`, `a`] >>
  ho_match_mp_tac first_emission_strong_bind >> conj_tac
  >- (rpt strip_tac >> drule_at Any
       (CONJUNCT2 (CONJUNCT2 first_emission_emit_helpers)) >> simp[]) >>
  gen_tac >> simp[GSYM cs_appends_def] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  irule cs_appends_ignore_bind >> simp[cs_appends_emit_helpers]
QED

Theorem first_emission_abs[local]:
  !v a x b. compile_builtin_abs v a = (x,b) ==>
  cs_extends a b /\
  (!fn. fn_has_code a b fn ==> ?bb i.
    lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
    isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI)
Proof
  gen_tac >> rewrite_tac[builtinSimpleTheory.compile_builtin_abs_def] >>
  ho_match_mp_tac first_emission_strong_bind >> conj_tac
  >- (rpt strip_tac >> drule_at Any
       (CONJUNCT2 (CONJUNCT2 first_emission_emit_helpers)) >> simp[]) >>
  gen_tac >> simp[GSYM cs_appends_def] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  ntac 4 (irule cs_appends_bind >> simp[cs_appends_emit_helpers] >> gen_tac) >>
  irule cs_appends_ignore_bind >> simp[cs_appends_emit_helpers] >>
  simp[cs_appends_def] >> rpt strip_tac >>
  mp_tac (Q.SPECL [`a`, `neg_val`, `v`, `st`] (cj 1 compile_select_labels)) >>
  simp[]
QED

Theorem first_emission_builtin_unary:
  (!ce ty e a x b. cfn ce ty e a = (x,b) ==>
    cs_extends a b /\
    ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
      a.cs_current_insts = b.cs_current_insts) \/
     (!fn. fn_has_code a b fn ==> ?bb i.
       lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
       isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))) ==>
  !ce ret_ty ty bi args a x b.
  (bi = Not \/ bi = Neg \/ bi = Abs) /\
  compile_builtin_dispatch_body cfn ce ret_ty ty bi args a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  strip_tac >> rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2 strip_assume_tac mp_tac) >>
  gvs[compile_builtin_dispatch_body_def, LET_THM] >>
  map_every qid_spec_tac [`b`, `x`, `a`] >>
  ho_match_mp_tac first_emission_pair_let >>
  (conj_tac
   >- (ho_match_mp_tac first_emission_lower_value >> metis_tac[]) >> gen_tac)
  >- (Cases_on `expr_type (HD args) = BaseT BoolT` >> simp[] >>
      ho_match_mp_tac first_emission_as_stack_val
      >- (rpt strip_tac >> drule_at Any
           (CONJUNCT2 (CONJUNCT2 first_emission_emit_helpers)) >> simp[]) >>
      metis_tac[first_emission_invert])
  >- (ho_match_mp_tac first_emission_as_stack_val >> metis_tac[first_emission_neg]) >>
  ho_match_mp_tac first_emission_as_stack_val >> metis_tac[first_emission_abs]
QED

Theorem first_emission_acc[local]:
  (!a x b. cfn ce (BaseT AddressT) e a = (x,b) ==>
    cs_extends a b /\
    ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
      a.cs_current_insts = b.cs_current_insts) \/
     (!fn. fn_has_code a b fn ==> ?bb i.
       lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
       isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))) ==>
  !item a x b. compile_acc cfn ce e item a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  strip_tac >> gen_tac >> Cases_on `item`
  >~ [`compile_acc cfn ce e Codesize`]
  >- (rewrite_tac[compile_acc_def] >> Cases_on `is_self_addr e`
      >- (simp[] >> rpt strip_tac >> drule_at Any
           (CONJUNCT2 (CONJUNCT2 first_emission_emit_helpers)) >> simp[])
      >- (simp[] >> ho_match_mp_tac first_emission_pair_let >>
          (conj_tac >- (ho_match_mp_tac first_emission_lower_value >> simp[]) >> gen_tac) >>
          rpt strip_tac >> drule_at Any
            (CONJUNCT2 (CONJUNCT2 first_emission_emit_helpers)) >> simp[]))
  >~ [`compile_acc cfn ce e Address`]
  >- (rewrite_tac[compile_acc_def] >> ho_match_mp_tac first_emission_lower_value >> simp[])
  >~ [`compile_acc cfn ce e Code`]
  >- (rewrite_tac[compile_acc_def, LET_THM] >>
      ho_match_mp_tac first_emission_pair_let >> conj_tac
      >- (rpt strip_tac >> drule_at Any
           (CONJUNCT1 first_emission_emit_helpers) >> simp[]) >>
      simp[cs_extends_refl]) >>
  rewrite_tac[compile_acc_def, LET_THM] >>
  ho_match_mp_tac first_emission_pair_let >>
  (conj_tac >- (ho_match_mp_tac first_emission_lower_value >> simp[]) >> gen_tac)
  >~ [`(\(cs_op,st2). emit_op GT [cs_op; Lit 0w] st2) _`]
  >- (ho_match_mp_tac first_emission_pair_let >> conj_tac
      >- (rpt strip_tac >> drule_at Any
           (CONJUNCT2 (CONJUNCT2 first_emission_emit_helpers)) >> simp[]) >>
      gen_tac >> rpt strip_tac >> drule_at Any
        (CONJUNCT2 (CONJUNCT2 first_emission_emit_helpers)) >> simp[]) >>
  rpt strip_tac >> drule_at Any
    (CONJUNCT2 (CONJUNCT2 first_emission_emit_helpers)) >> simp[]
QED

Theorem first_emission_builtin_accessor:
  (!ce ty e a x b. cfn ce ty e a = (x,b) ==>
    cs_extends a b /\
    ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
      a.cs_current_insts = b.cs_current_insts) \/
     (!fn. fn_has_code a b fn ==> ?bb i.
       lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
       isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))) ==>
  !ce ret_ty ty bi args a x b.
  ((?item. bi = Acc item) \/ bi = Len) /\
  compile_builtin_dispatch_body cfn ce ret_ty ty bi args a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  strip_tac >> rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2 strip_assume_tac mp_tac) >>
  gvs[compile_builtin_dispatch_body_def, LET_THM] >>
  map_every qid_spec_tac [`b`, `x`, `a`]
  >- (ho_match_mp_tac first_emission_as_stack_val >>
      qid_spec_tac `item` >>
      ho_match_mp_tac first_emission_acc >> metis_tac[]) >>
  ho_match_mp_tac first_emission_pair_let >> conj_tac
  >- metis_tac[] >> gen_tac >>
  ho_match_mp_tac first_emission_as_stack_val >>
  rewrite_tac[builtinSimpleTheory.compile_builtin_len_def] >>
  metis_tac[first_emission_ptr_load]
QED

Theorem first_emission_empty_complex[local]:
  !sz lw a x b. compile_builtin_empty_complex sz lw a = (x,b) ==>
  cs_extends a b /\
  (!fn. fn_has_code a b fn ==> ?bb i.
    lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
    isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI)
Proof
  rpt gen_tac >> rewrite_tac[builtinSimpleTheory.compile_builtin_empty_complex_def] >>
  map_every qid_spec_tac [`b`, `x`, `a`] >>
  ho_match_mp_tac first_emission_strong_bind >> conj_tac
  >- metis_tac[first_emission_alloc_buffer] >>
  gen_tac >> simp[GSYM cs_appends_def] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  irule cs_appends_bind >> simp[cs_appends_return] >> gen_tac >>
  Cases_on `lw` >> simp[] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  irule cs_appends_ignore_bind >> simp[cs_appends_return, cs_appends_emit_helpers] >>
  rw[cs_appends_def] >>
  mp_tac (Q.SPECL [`a`, `(sz + 31) DIV 32`, `st`]
    (cj 1 compile_zero_words_labels)) >> simp[]
QED

Theorem first_emission_type_builtin_constant:
  !cfn ce vv_ty ty tb ret_ty args a x b.
  (tb = Empty \/ tb = MaxValue \/ tb = MinValue \/ tb = Epsilon) /\
  compile_type_builtin_dispatch_body cfn ce vv_ty ty tb ret_ty args a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  rpt gen_tac >> disch_then (CONJUNCTS_THEN2 strip_assume_tac mp_tac) >>
  gvs[compile_type_builtin_dispatch_body_def, LET_THM, pairTheory.UNCURRY] >>
  Cases_on `is_word_type ret_ty` >> simp[cs_extends_refl] >>
  qmatch_goalsub_abbrev_tac `compile_builtin_empty_complex sz lw a` >>
  Cases_on `compile_builtin_empty_complex sz lw a` >> simp[] >>
  strip_tac >> gvs[] >> drule first_emission_empty_complex >> simp[]
QED

Theorem first_emission_builtin_modular:
  (!ce ty e a x b. cfn ce ty e a = (x,b) ==>
    cs_extends a b /\
    ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
      a.cs_current_insts = b.cs_current_insts) \/
     (!fn. fn_has_code a b fn ==> ?bb i.
       lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
       isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))) ==>
  !ce ret_ty ty bi args a x b.
  (bi = AddMod \/ bi = MulMod \/ bi = PowMod256) /\
  compile_builtin_dispatch_body cfn ce ret_ty ty bi args a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  strip_tac >> rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2 strip_assume_tac mp_tac) >>
  gvs[compile_builtin_dispatch_body_def, LET_THM] >>
  map_every qid_spec_tac [`b`, `x`, `a`] >>
  ntac 2 (ho_match_mp_tac first_emission_pair_let >> conj_tac
    >- (ho_match_mp_tac first_emission_lower_value >> metis_tac[]) >> gen_tac)
  >~ [`as_stack_val ret_ty (compile_pow_mod256 _ _ _)`]
  >- (ho_match_mp_tac first_emission_as_stack_val >>
      rewrite_tac[builtinMathTheory.compile_pow_mod256_def] >>
      rpt strip_tac >> drule_at Any
        (CONJUNCT2 (CONJUNCT2 first_emission_emit_helpers)) >> simp[]) >>
  ho_match_mp_tac first_emission_pair_let >>
  (conj_tac >- (ho_match_mp_tac first_emission_lower_value >> metis_tac[]) >> gen_tac) >>
  ho_match_mp_tac first_emission_as_stack_val >>
  rewrite_tac[builtinMathTheory.compile_addmod_def, builtinMathTheory.compile_mulmod_def] >>
  ho_match_mp_tac first_emission_strong >>
  ho_match_mp_tac first_emission_strong_ignore_bind >>
  (conj_tac
   >- (rpt strip_tac >> drule_at Any
        (CONJUNCT1 (CONJUNCT2 first_emission_emit_helpers)) >> simp[]) >>
   rpt strip_tac >> drule_at Any
     (CONJUNCT2 (CONJUNCT2 first_emission_emit_helpers)) >> simp[])
QED

Theorem first_emission_rounding[local]:
  !m v n.
  (m = compile_floor v n \/ m = compile_ceil v n) ==>
  !a x b. m a = (x,b) ==>
  cs_extends a b /\
  (!fn. fn_has_code a b fn ==> ?bb i.
    lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
    isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI)
Proof
  rpt gen_tac >> strip_tac >>
  gvs[builtinMiscTheory.compile_floor_def, builtinMiscTheory.compile_ceil_def] >>
  ho_match_mp_tac first_emission_strong_bind >>
  (conj_tac
   >- (rpt strip_tac >> drule_at Any
        (CONJUNCT2 (CONJUNCT2 first_emission_emit_helpers)) >> simp[]) >>
   gen_tac >> simp[GSYM cs_appends_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
   irule cs_appends_bind >> simp[cs_appends_emit_helpers] >> gen_tac >>
   irule cs_appends_bind >> simp[cs_appends_emit_helpers] >>
   rw[cs_appends_def] >>
   qmatch_asmsub_rename_tac `compile_select cond yes no st = _` >>
   mp_tac (Q.SPECL [`cond`, `yes`, `no`, `st`] (cj 1 compile_select_labels)) >> simp[])
QED

Theorem first_emission_blockhash[local]:
  !v a x b. compile_blockhash v a = (x,b) ==>
  cs_extends a b /\
  (!fn. fn_has_code a b fn ==> ?bb i.
    lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
    isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI)
Proof
  gen_tac >> rewrite_tac[builtinMiscTheory.compile_blockhash_def] >>
  ho_match_mp_tac first_emission_strong_bind >> conj_tac
  >- (rpt strip_tac >> drule_at Any
       (CONJUNCT2 (CONJUNCT2 first_emission_emit_helpers)) >> simp[]) >>
  gen_tac >> simp[GSYM cs_appends_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  ntac 3 (irule cs_appends_bind >> simp[cs_appends_emit_helpers] >> gen_tac) >>
  irule cs_appends_ignore_bind >> simp[cs_appends_emit_helpers] >>
  irule cs_appends_bind >> simp[cs_appends_emit_helpers] >> gen_tac >>
  irule cs_appends_ignore_bind >> simp[cs_appends_emit_helpers]
QED

Theorem first_emission_builtin_scalar:
  (!ce ty e a x b. cfn ce ty e a = (x,b) ==>
    cs_extends a b /\
    ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
      a.cs_current_insts = b.cs_current_insts) \/
     (!fn. fn_has_code a b fn ==> ?bb i.
       lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
       isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))) ==>
  !ce ret_ty ty bi args a x b.
  (bi = BlockHash \/ bi = BlobHash \/ bi = Ceil \/ bi = Floor) /\
  compile_builtin_dispatch_body cfn ce ret_ty ty bi args a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  strip_tac >> rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2 strip_assume_tac mp_tac) >>
  gvs[compile_builtin_dispatch_body_def, LET_THM] >>
  map_every qid_spec_tac [`b`, `x`, `a`] >>
  ho_match_mp_tac first_emission_pair_let >>
  (conj_tac >- (ho_match_mp_tac first_emission_lower_value >> metis_tac[]) >> gen_tac) >>
  ho_match_mp_tac first_emission_as_stack_val
  >- metis_tac[first_emission_blockhash]
  >- (rewrite_tac[builtinMiscTheory.compile_blobhash_def] >>
      rpt strip_tac >> drule_at Any
        (CONJUNCT2 (CONJUNCT2 first_emission_emit_helpers)) >> simp[])
  >- (ho_match_mp_tac first_emission_strong >>
      ho_match_mp_tac first_emission_rounding >>
      qexistsl [`v`, `10000000000`] >> simp[SF ETA_ss]) >>
  ho_match_mp_tac first_emission_strong >>
  ho_match_mp_tac first_emission_rounding >>
      qexistsl [`v`, `10000000000`] >> simp[SF ETA_ss]
QED

Theorem first_emission_hash[local]:
  !m v n.
  (m = compile_keccak256_word v \/ m = compile_keccak256_bytes v \/
   m = compile_keccak256_bytesm v n \/ m = compile_sha256_word v \/
   m = compile_sha256_bytes v \/ m = compile_sha256_bytesm v n) ==>
  !a x b. m a = (x,b) ==>
  cs_extends a b /\
  (!fn. fn_has_code a b fn ==> ?bb i.
    lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
    isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI)
Proof
  rpt gen_tac >> strip_tac >>
  gvs[builtinHashingTheory.compile_keccak256_word_def,
      builtinHashingTheory.compile_keccak256_bytes_def,
      builtinHashingTheory.compile_keccak256_bytesm_def,
      builtinHashingTheory.compile_sha256_word_def,
      builtinHashingTheory.compile_sha256_bytes_def,
      builtinHashingTheory.compile_sha256_bytesm_def] >>
  ho_match_mp_tac first_emission_strong_bind >>
  (conj_tac >- (rpt strip_tac >>
    imp_res_tac first_emission_alloc_buffer >>
    imp_res_tac (CONJUNCT2 (CONJUNCT2 first_emission_emit_helpers)) >> gvs[] >>
    metis_tac[])) >>
  gen_tac >> simp[GSYM cs_appends_def] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  rpt (FIRST [irule cs_appends_bind >> conj_tac,
              irule cs_appends_ignore_bind >> conj_tac] >>
       rpt gen_tac >> BETA_TAC >>
       simp[cs_appends_return, cs_appends_emit_helpers,
            GSYM cs_appends_def]) >>
  rw[cs_appends_def] >>
  mp_tac (Q.SPECL [`32`, `st`] (cj 1 compile_alloc_buffer_labels)) >> simp[]
QED

Theorem first_emission_builtin_hash:
  (!ce ty e a x b. cfn ce ty e a = (x,b) ==>
    cs_extends a b /\
    ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
      a.cs_current_insts = b.cs_current_insts) \/
     (!fn. fn_has_code a b fn ==> ?bb i.
       lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
       isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))) ==>
  !ce ret_ty ty bi args a x b.
  (bi = Keccak256 \/ bi = Sha256) /\
  compile_builtin_dispatch_body cfn ce ret_ty ty bi args a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  strip_tac >> rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2 strip_assume_tac mp_tac) >>
  gvs[compile_builtin_dispatch_body_def, LET_THM] >>
  Cases_on `expr_type (HD args)` >> simp[] >>
  (all_tac >>~- ([`expr_type (HD args) = BaseT bt`],
    Cases_on `bt` >> simp[] >>
    (all_tac >>~- ([`expr_type (HD args) = BaseT (BytesT bd)`],
      Cases_on `bd` >> simp[] >>
      (rpt IF_CASES_TAC >>
          map_every qid_spec_tac [`b`, `x`, `a`] >>
          ho_match_mp_tac first_emission_pair_let >>
          (conj_tac >- (ho_match_mp_tac first_emission_lower_value >> metis_tac[]) >> gen_tac) >>
          ho_match_mp_tac first_emission_as_stack_val >>
          ho_match_mp_tac first_emission_strong >>
          ho_match_mp_tac first_emission_hash >> simp[SF ETA_ss] >> metis_tac[]))) >>
    (rpt IF_CASES_TAC >>
          map_every qid_spec_tac [`b`, `x`, `a`] >>
          ho_match_mp_tac first_emission_pair_let >>
          (conj_tac >- (ho_match_mp_tac first_emission_lower_value >> metis_tac[]) >> gen_tac) >>
          ho_match_mp_tac first_emission_as_stack_val >>
          ho_match_mp_tac first_emission_strong >>
          ho_match_mp_tac first_emission_hash >> simp[SF ETA_ss] >> metis_tac[]))) >>
  (rpt IF_CASES_TAC >>
          map_every qid_spec_tac [`b`, `x`, `a`] >>
          ho_match_mp_tac first_emission_pair_let >>
          (conj_tac >- (ho_match_mp_tac first_emission_lower_value >> metis_tac[]) >> gen_tac) >>
          ho_match_mp_tac first_emission_as_stack_val >>
          ho_match_mp_tac first_emission_strong >>
          ho_match_mp_tac first_emission_hash >> simp[SF ETA_ss] >> metis_tac[])
QED

Theorem first_emission_ec[local]:
  !m h v r sig.
  (m = compile_ecrecover h v r sig \/
   m = compile_ecadd_points h v \/ m = compile_ecmul_point h v) ==>
  !a x b. m a = (x,b) ==>
  cs_extends a b /\
  (!fn. fn_has_code a b fn ==> ?bb i.
    lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
    isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI)
Proof
  rpt gen_tac >> strip_tac >>
  gvs[builtinMiscTheory.compile_ecrecover_def,
      builtinMiscTheory.compile_ecadd_points_def,
      builtinMiscTheory.compile_ecmul_point_def] >>
  ho_match_mp_tac first_emission_strong_bind >>
  (conj_tac >- metis_tac[first_emission_alloc_buffer]) >>
  gen_tac >> simp[GSYM cs_appends_def] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  rpt (FIRST [irule cs_appends_bind >> conj_tac,
              irule cs_appends_ignore_bind >> conj_tac] >>
       rpt gen_tac >> BETA_TAC >>
       simp[cs_appends_return, cs_appends_emit_helpers, GSYM cs_appends_def]) >>
  rw[cs_appends_def] >>
  qmatch_asmsub_rename_tac `compile_alloc_buffer sz st = _` >>
  mp_tac (Q.SPECL [`sz`, `st`] (cj 1 compile_alloc_buffer_labels)) >> simp[]
QED

Theorem first_emission_builtin_ec:
  (!ce ty e a x b. cfn ce ty e a = (x,b) ==>
    cs_extends a b /\
    ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
      a.cs_current_insts = b.cs_current_insts) \/
     (!fn. fn_has_code a b fn ==> ?bb i.
       lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
       isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))) ==>
  !ce ret_ty ty bi args a x b.
  (bi = ECRecover \/ bi = ECAdd \/ bi = ECMul) /\
  compile_builtin_dispatch_body cfn ce ret_ty ty bi args a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  strip_tac >> rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2 strip_assume_tac mp_tac) >>
  gvs[compile_builtin_dispatch_body_def, LET_THM] >>
  map_every qid_spec_tac [`b`, `x`, `a`]
  >- suspend "recover"
  >- suspend "add" >> suspend "mul"
QED

Resume first_emission_builtin_ec[recover]:
  ntac 4 (ho_match_mp_tac first_emission_pair_let >> conj_tac
    >- (ho_match_mp_tac first_emission_lower_value >> metis_tac[]) >> gen_tac) >>
  ho_match_mp_tac first_emission_as_stack_val >>
  ho_match_mp_tac first_emission_strong >>
  ho_match_mp_tac first_emission_ec >> simp[SF ETA_ss] >> metis_tac[]
QED

Resume first_emission_builtin_ec[add]:
  ntac 2 (ho_match_mp_tac first_emission_pair_let >> conj_tac
    >- metis_tac[] >> gen_tac >>
    ho_match_mp_tac first_emission_pair_let >> conj_tac
    >- metis_tac[first_emission_unwrap_value] >> gen_tac) >>
  ho_match_mp_tac first_emission_as_stack_val >>
  ho_match_mp_tac first_emission_strong >>
  ho_match_mp_tac first_emission_ec >> simp[SF ETA_ss] >> metis_tac[]
QED

Resume first_emission_builtin_ec[mul]:
  ho_match_mp_tac first_emission_pair_let >>
  (conj_tac >- metis_tac[] >> gen_tac) >>
  ho_match_mp_tac first_emission_pair_let >>
  (conj_tac >- metis_tac[first_emission_unwrap_value] >> gen_tac) >>
  ho_match_mp_tac first_emission_pair_let >>
  (conj_tac >- (ho_match_mp_tac first_emission_lower_value >> metis_tac[]) >> gen_tac) >>
  ho_match_mp_tac first_emission_as_stack_val >>
  ho_match_mp_tac first_emission_strong >>
  ho_match_mp_tac first_emission_ec >> simp[SF ETA_ss] >> metis_tac[]
QED

Finalise first_emission_builtin_ec

Theorem first_emission_method_id_hash[local]:
  !ty v a x b. compile_method_id_hash ty v a = (x,b) ==>
  cs_extends a b /\
  (!fn. fn_has_code a b fn ==> ?bb i.
    lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
    isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI)
Proof
  ho_match_mp_tac builtinHashingTheory.compile_method_id_hash_ind >>
  simp[builtinHashingTheory.compile_method_id_hash_def] >> conj_tac >>
  rpt gen_tac >> map_every qid_spec_tac [`b`, `x`, `a`] >>
  ho_match_mp_tac first_emission_hash >> simp[SF ETA_ss] >> metis_tac[]
QED

Theorem first_emission_method_id_runtime[local]:
  !ty v is4 a x b. compile_method_id_runtime ty v is4 a = (x,b) ==>
  cs_extends a b /\
  (!fn. fn_has_code a b fn ==> ?bb i.
    lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
    isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI)
Proof
  rpt gen_tac >> rewrite_tac[builtinHashingTheory.compile_method_id_runtime_def] >>
  map_every qid_spec_tac [`b`, `x`, `a`] >>
  ho_match_mp_tac first_emission_strong_bind >>
  (conj_tac >- metis_tac[first_emission_method_id_hash]) >>
  gen_tac >> simp[GSYM cs_appends_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  ntac 2 (irule cs_appends_bind >> simp[cs_appends_emit_helpers] >> gen_tac) >>
  Cases_on `is4` >> simp[cs_appends_return] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  rpt (FIRST [irule cs_appends_bind >> conj_tac,
              irule cs_appends_ignore_bind >> conj_tac] >>
       rpt gen_tac >> BETA_TAC >>
       simp[cs_appends_return, cs_appends_emit_helpers, GSYM cs_appends_def]) >>
  rw[cs_appends_def] >>
  mp_tac (Q.SPECL [`64`, `st`] (cj 1 compile_alloc_buffer_labels)) >> simp[]
QED

Theorem first_emission_builtin_method_id:
  (!ce ty e a x b. cfn ce ty e a = (x,b) ==>
    cs_extends a b /\
    ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
      a.cs_current_insts = b.cs_current_insts) \/
     (!fn. fn_has_code a b fn ==> ?bb i.
       lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
       isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))) ==>
  !ce ret_ty ty args a x b.
  compile_builtin_dispatch_body cfn ce ret_ty ty MethodId args a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  strip_tac >> rpt gen_tac >>
  rewrite_tac[compile_builtin_dispatch_body_def, LET_THM] >>
  Cases_on `method_id_literal (HD args)` >> simp[]
  >- (map_every qid_spec_tac [`b`, `x`, `a`] >>
      ho_match_mp_tac first_emission_pair_let >>
      (conj_tac >- (ho_match_mp_tac first_emission_lower_value >> metis_tac[]) >> gen_tac) >>
      Cases_on `ret_ty = BaseT (BytesT (Fixed 4))` >> simp[]
      >- (ho_match_mp_tac first_emission_as_stack_val >>
          ho_match_mp_tac first_emission_strong >>
          metis_tac[first_emission_method_id_runtime]) >>
      qx_gen_tac `st` >> rpt gen_tac >>
      Cases_on `compile_method_id_runtime (expr_type (HD args)) v F st` >>
      simp[as_ptr_val_def] >> strip_tac >> gvs[] >>
      imp_res_tac first_emission_method_id_runtime >> metis_tac[]) >>
  metis_tac[first_emission_literal_vv]
QED

Theorem first_emission_wei_value[local]:
  !m v scale signed divisor.
  (m = compile_as_wei_value_int v scale signed \/
   m = compile_as_wei_value_decimal v scale divisor) ==>
  !a x b. m a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  rpt gen_tac >> Cases_on `signed` >> strip_tac >> Cases_on `scale = 1` >>
  gvs[builtinMiscTheory.compile_as_wei_value_int_def,
      builtinMiscTheory.compile_as_wei_value_decimal_def,
      comp_return_def, cs_extends_refl] >>
  ho_match_mp_tac first_emission_strong >>
  ho_match_mp_tac first_emission_strong_bind >>
  (conj_tac >- (rpt strip_tac >> drule_at Any
    (CONJUNCT2 (CONJUNCT2 first_emission_emit_helpers)) >> simp[])) >>
  gen_tac >> simp[GSYM cs_appends_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  rpt (FIRST [irule cs_appends_bind >> conj_tac,
              irule cs_appends_ignore_bind >> conj_tac] >>
       rpt gen_tac >> BETA_TAC >>
       simp[cs_appends_return, cs_appends_emit_helpers, GSYM cs_appends_def])
QED

Theorem first_emission_builtin_wei_value:
  (!ce ty e a x b. cfn ce ty e a = (x,b) ==>
    cs_extends a b /\
    ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
      a.cs_current_insts = b.cs_current_insts) \/
     (!fn. fn_has_code a b fn ==> ?bb i.
       lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
       isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))) ==>
  !ce ret_ty ty denom args a x b.
  compile_builtin_dispatch_body cfn ce ret_ty ty (AsWeiValue denom) args a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  strip_tac >> rpt gen_tac >>
  simp[compile_builtin_dispatch_body_def, LET_THM] >>
  map_every qid_spec_tac [`b`, `x`, `a`] >>
  ho_match_mp_tac first_emission_pair_let >>
  (conj_tac >- (ho_match_mp_tac first_emission_lower_value >> metis_tac[]) >> gen_tac) >>
  Cases_on `is_decimal_type (expr_type (HD args))` >> simp[] >>
  ho_match_mp_tac first_emission_as_stack_val >>
  ho_match_mp_tac first_emission_wei_value >> simp[SF ETA_ss] >> metis_tac[]
QED

Theorem first_emission_uint2str[local]:
  !v digits sz a x b. compile_uint2str v digits sz a = (x,b) ==>
  cs_extends a b /\
  (!fn. fn_has_code a b fn ==> ?bb i.
    lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
    isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI)
Proof
  rpt gen_tac >> rewrite_tac[builtinStringsTheory.compile_uint2str_def] >>
  map_every qid_spec_tac [`b`, `x`, `a`] >>
  ho_match_mp_tac first_emission_strong_bind >>
  (conj_tac >- metis_tac[first_emission_alloc_buffer]) >>
  gen_tac >> simp[GSYM cs_appends_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  rpt (FIRST [irule cs_appends_bind >> conj_tac,
              irule cs_appends_ignore_bind >> conj_tac] >>
       rpt gen_tac >> BETA_TAC >>
       simp[cs_appends_return, cs_appends_emit_helpers, cs_appends_prims,
            GSYM cs_appends_def])
QED

Theorem first_emission_builtin_uint2str:
  (!ce ty e a x b. cfn ce ty e a = (x,b) ==>
    cs_extends a b /\
    ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
      a.cs_current_insts = b.cs_current_insts) \/
     (!fn. fn_has_code a b fn ==> ?bb i.
       lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
       isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))) ==>
  !ce ret_ty ty digits args a x b.
  compile_builtin_dispatch_body cfn ce ret_ty ty (Uint2Str digits) args a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  strip_tac >> rpt gen_tac >>
  simp[compile_builtin_dispatch_body_def, LET_THM] >>
  map_every qid_spec_tac [`b`, `x`, `a`] >>
  ho_match_mp_tac first_emission_pair_let >>
  (conj_tac >- (ho_match_mp_tac first_emission_lower_value >> metis_tac[]) >> gen_tac) >>
  qx_gen_tac `st` >> rpt gen_tac >>
  Cases_on `compile_uint2str v digits (type_memory_bytes ce ret_ty) st` >>
  simp[as_ptr_val_def] >> strip_tac >> gvs[] >>
  imp_res_tac first_emission_uint2str >> metis_tac[]
QED

Theorem make_tuple_extension_only[local]:
  (!ce ty e s. cs_extends s (SND (cfn ce ty e s))) ==>
  !ce es tys buf off. cs_appends (compile_make_tuple cfn ce es tys buf off)
Proof
  strip_tac >> gen_tac >> Induct >> rpt gen_tac >>
  simp_tac (srw_ss()) [compile_make_tuple_def, LET_THM]
  >- simp[cs_appends_return] >>
  Cases_on `tys` >>
  simp_tac (srw_ss()) [compile_make_tuple_def, LET_THM]
  >- simp[cs_appends_return] >>
  irule cs_appends_bind >> reverse conj_tac
  >- (rw[cs_appends_def] >>
      first_x_assum (qspecl_then [`ce`, `expr_type h`, `h`, `st`] mp_tac) >> simp[]) >>
  gen_tac >> BETA_TAC >> irule cs_appends_bind >> reverse conj_tac
  >- simp[cs_appends_emit_helpers] >>
  gen_tac >> BETA_TAC >> irule cs_appends_bind >> reverse conj_tac
  >- (rw[cs_appends_def] >> metis_tac[cj 1 unwrap_value_labels, pairTheory.SND]) >>
  gen_tac >> BETA_TAC >> irule cs_appends_ignore_bind >> conj_tac
  >- (rw[cs_appends_def] >> metis_tac[cj 1 compile_store_memory_labels, pairTheory.SND]) >>
  first_x_assum MATCH_ACCEPT_TAC
QED

Theorem make_array_elems_extension_only[local]:
  (!ce ty e s. cs_extends s (SND (cfn ce ty e s))) ==>
  !ce es et sz lw buf idx.
    cs_appends (compile_make_array_elems cfn ce es et sz lw buf idx)
Proof
  strip_tac >> gen_tac >> Induct >> rpt gen_tac >>
  simp_tac (srw_ss()) [compile_make_array_elems_def, LET_THM]
  >- simp[cs_appends_return] >>
  irule cs_appends_bind >> reverse conj_tac
  >- (rw[cs_appends_def] >>
      first_x_assum (qspecl_then [`ce`, `expr_type h`, `h`, `st`] mp_tac) >> simp[]) >>
  gen_tac >> BETA_TAC >> irule cs_appends_bind >> reverse conj_tac
  >- simp[cs_appends_emit_helpers] >>
  gen_tac >> BETA_TAC >> irule cs_appends_bind >> reverse conj_tac
  >- (rw[cs_appends_def] >> metis_tac[cj 1 unwrap_value_labels, pairTheory.SND]) >>
  gen_tac >> BETA_TAC >> irule cs_appends_ignore_bind >> conj_tac
  >- (rw[cs_appends_def] >> metis_tac[cj 1 compile_store_memory_labels, pairTheory.SND]) >>
  first_x_assum MATCH_ACCEPT_TAC
QED

Theorem make_array_extension_only[local]:
  (!ce ty e s. cs_extends s (SND (cfn ce ty e s))) ==>
  !ce es et sz lw buf. cs_appends (compile_make_array cfn ce es et sz lw buf)
Proof
  strip_tac >> rpt gen_tac >> rewrite_tac[compile_make_array_def] >>
  irule cs_appends_ignore_bind >> conj_tac
  >- (Cases_on `lw` >> simp[cs_appends_emit_helpers, cs_appends_return]) >>
  irule make_array_elems_extension_only >> first_assum ACCEPT_TAC
QED

Theorem concat_extension_only[local]:
  (!ce ty e s. cs_extends s (SND (cfn ce ty e s))) ==>
  !ce es data infos off. cs_appends (compile_concat cfn ce es data infos off)
Proof
  strip_tac >> Induct_on `es` >> rpt gen_tac
  >- simp[compile_concat_def, cs_appends_return] >>
  Cases_on `infos` >- simp[compile_concat_def, cs_appends_return] >>
  PairCases_on `h'` >> once_rewrite_tac[compile_concat_def] >>
  Cases_on `h'0` >> simp_tac (srw_ss()) [] >>
  (irule cs_appends_bind >> reverse conj_tac
   >- (irule lower_value_extension_only >> first_assum ACCEPT_TAC)) >>
  rpt (rpt gen_tac >> BETA_TAC >>
       FIRST [irule cs_appends_bind >> reverse conj_tac,
              irule cs_appends_ignore_bind >> conj_tac] >-
       simp[cs_appends_emit_helpers]) >>
  first_x_assum MATCH_ACCEPT_TAC
QED

Theorem first_emission_builtin_make_array:
  (!ce ty e a x b. cfn ce ty e a = (x,b) ==>
    cs_extends a b /\
    ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
      a.cs_current_insts = b.cs_current_insts) \/
     (!fn. fn_has_code a b fn ==> ?bb i.
       lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
       isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))) ==>
  !ce ret_ty ty et bnd args a x b.
  compile_builtin_dispatch_body cfn ce ret_ty ty (MakeArray et bnd) args a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  strip_tac >>
  `!ce ty e s. cs_extends s (SND (cfn ce ty e s))` by
    (rpt gen_tac >> Cases_on `cfn ce ty e s` >> first_x_assum drule >> simp[]) >>
  rpt gen_tac >> Cases_on `et` >>
  simp[compile_builtin_dispatch_body_def, LET_THM] >>
  qmatch_goalsub_abbrev_tac `compile_alloc_buffer sz a` >>
  Cases_on `compile_alloc_buffer sz a` >>
  simp[] >>
  qmatch_goalsub_abbrev_tac `as_ptr_val ret_ty LocMemory (tail r)` >>
  `cs_appends tail` by
    (simp[Abbr `tail`] >>
     FIRST [irule make_tuple_extension_only, irule make_array_extension_only] >>
     first_assum ACCEPT_TAC) >>
  Cases_on `tail r` >> simp[as_ptr_val_def] >> strip_tac >> gvs[] >>
  `cs_extends r b` by (fs[cs_appends_def] >> metis_tac[]) >>
  drule first_emission_alloc_buffer >> strip_tac >>
  (conj_tac >- metis_tac[cs_extends_trans]) >>
  disj2_tac >> rpt strip_tac >> irule first_emission_preserved >> metis_tac[]
QED

Theorem first_emission_builtin_concat:
  (!ce ty e a x b. cfn ce ty e a = (x,b) ==>
    cs_extends a b /\
    ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
      a.cs_current_insts = b.cs_current_insts) \/
     (!fn. fn_has_code a b fn ==> ?bb i.
       lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
       isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))) ==>
  !ce ret_ty ty n args a x b.
  compile_builtin_dispatch_body cfn ce ret_ty ty (Concat n) args a = (x,b) ==>
  cs_extends a b /\
  (!fn. fn_has_code a b fn ==> ?bb i.
    lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
    isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI)
Proof
  strip_tac >>
  `!ce ty e s. cs_extends s (SND (cfn ce ty e s))` by
    (rpt gen_tac >> Cases_on `cfn ce ty e s` >> first_x_assum drule >> simp[]) >>
  rpt gen_tac >> simp[compile_builtin_dispatch_body_def, LET_THM] >>
  rewrite_tac[state_pair_let_bind] >>
  map_every qid_spec_tac [`b`, `x`, `a`] >>
  ho_match_mp_tac first_emission_strong_bind >>
  (conj_tac >- metis_tac[first_emission_alloc_buffer]) >>
  gen_tac >> simp[GSYM cs_appends_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  rpt (FIRST [irule cs_appends_bind >> conj_tac,
              irule cs_appends_ignore_bind >> conj_tac] >>
       rpt gen_tac >> BETA_TAC >>
       simp[cs_appends_emit_helpers, cs_appends_prims, GSYM cs_appends_def])
  >~ [`cs_appends ($, _)`] >- simp[cs_appends_def, cs_extends_refl]
  >~ [`cs_appends (compile_alloc_buffer _)`]
  >- MATCH_ACCEPT_TAC abiDecoderAppendTheory.cs_appends_abi_alloc_buffer >>
  irule concat_extension_only >> first_assum ACCEPT_TAC
QED

Theorem first_emission_slice_pairs[local]:
  !m src sz.
  (m = compile_bytestring_src src \/ m = compile_slice_out_buf sz) ==>
  !a x b. m a = (x,b) ==>
  cs_extends a b /\
  (!fn. fn_has_code a b fn ==> ?bb i.
    lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
    isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI)
Proof
  rpt gen_tac >> strip_tac >>
  gvs[builtinBytesTheory.compile_bytestring_src_def,
      builtinBytesTheory.compile_slice_out_buf_def] >>
  ho_match_mp_tac first_emission_strong_bind >>
  (conj_tac >- (rpt strip_tac >>
    imp_res_tac first_emission_alloc_buffer >>
    imp_res_tac (CONJUNCT2 (CONJUNCT2 first_emission_emit_helpers)) >> gvs[] >>
    metis_tac[])) >>
  gen_tac >> simp[GSYM cs_appends_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  rpt (irule cs_appends_bind >> conj_tac >> rpt gen_tac >> BETA_TAC >>
       simp[cs_appends_emit_helpers, cs_appends_return, GSYM cs_appends_def])
QED

Theorem first_emission_slice_bounds[local]:
  !start len src a x b. compile_assert_slice_bounds start len src a = (x,b) ==>
  cs_extends a b /\
  (!fn. fn_has_code a b fn ==> ?bb i.
    lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
    isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI)
Proof
  rpt gen_tac >> rewrite_tac[builtinBytesTheory.compile_assert_slice_bounds_def] >>
  map_every qid_spec_tac [`b`, `x`, `a`] >>
  ho_match_mp_tac first_emission_strong_bind >>
  (conj_tac >- (rpt strip_tac >> drule_at Any
    (CONJUNCT2 (CONJUNCT2 first_emission_emit_helpers)) >> simp[])) >>
  gen_tac >> simp[GSYM cs_appends_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  rpt (irule cs_appends_bind >> conj_tac >> rpt gen_tac >> BETA_TAC >>
       simp[cs_appends_emit_helpers, GSYM cs_appends_def])
QED

Theorem first_emission_slice_result[local]:
  !m src data start len sz addr.
  (m = compile_slice_data src data start len sz \/
   m = compile_slice_calldata start len sz \/
   m = compile_slice_code start len sz \/
   m = compile_slice_extcode addr start len sz) ==>
  !a x b. m a = (x,b) ==>
  cs_extends a b /\
  (!fn. fn_has_code a b fn ==> ?bb i.
    lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
    isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI)
Proof
  rpt gen_tac >> strip_tac >>
  gvs[builtinBytesTheory.compile_slice_data_def,
      builtinBytesTheory.compile_slice_calldata_def,
      builtinBytesTheory.compile_slice_code_def,
      builtinBytesTheory.compile_slice_extcode_def, comp_ignore_bind_def] >>
  ho_match_mp_tac first_emission_strong_bind >>
  (conj_tac >- (rpt strip_tac >>
    imp_res_tac first_emission_slice_bounds >>
    imp_res_tac (CONJUNCT2 (CONJUNCT2 first_emission_emit_helpers)) >> gvs[] >>
    metis_tac[first_emission_slice_pairs])) >>
  gen_tac >> simp[GSYM cs_appends_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  rpt (FIRST [irule cs_appends_bind >> conj_tac,
              irule cs_appends_ignore_bind >> conj_tac] >>
       rpt gen_tac >> BETA_TAC >>
       simp[cs_appends_emit_helpers, cs_appends_return, GSYM cs_appends_def,
            abiDecoderAppendTheory.cs_appends_abi_alloc_buffer]) >>
  rpt (pairarg_tac >> gvs[]) >>
  rpt (FIRST [irule cs_appends_bind >> conj_tac,
              irule cs_appends_ignore_bind >> conj_tac] >>
       rpt gen_tac >> BETA_TAC >>
       simp[cs_appends_emit_helpers, cs_appends_return, GSYM cs_appends_def]) >>
  rw[cs_appends_def] >>
  first_x_assum (assume_tac o GSYM o Q.AP_TERM `SND`) >>
  fs[compile_assert_slice_bounds_labels, compile_slice_out_buf_labels]
QED

Theorem first_emission_builtin_slice:
  (!ce ty e a x b. cfn ce ty e a = (x,b) ==>
    cs_extends a b /\
    ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
      a.cs_current_insts = b.cs_current_insts) \/
     (!fn. fn_has_code a b fn ==> ?bb i.
       lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
       isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))) ==>
  !ce ret_ty ty n args a x b.
  compile_builtin_dispatch_body cfn ce ret_ty ty (Slice n) args a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  strip_tac >> rpt gen_tac >> simp[compile_builtin_dispatch_body_def, LET_THM] >>
  rpt IF_CASES_TAC >> map_every qid_spec_tac [`b`, `x`, `a`] >>
  ho_match_mp_tac first_emission_pair_let >>
  (conj_tac >- (ho_match_mp_tac first_emission_lower_value >> metis_tac[])) >>
  gen_tac
  >~ [`compile_slice_code`] >- suspend "slice_simple"
  >~ [`compile_slice_extcode`] >- suspend "slice_extcode" >>
  suspend "slice_memory"
QED

Resume first_emission_builtin_slice[slice_simple]:
  markerLib.RESUME_TAC >> ho_match_mp_tac first_emission_pair_let >>
  (conj_tac >- (ho_match_mp_tac first_emission_lower_value >> metis_tac[])) >>
  gen_tac >> rpt gen_tac >>
  qmatch_goalsub_abbrev_tac `as_ptr_val ret_ty LocMemory (m st2)` >>
  Cases_on `m st2` >> simp[as_ptr_val_def] >> strip_tac >> gvs[] >>
  qspec_then `m` mp_tac first_emission_slice_result >>
  simp[Abbr `m`] >> metis_tac[]
QED

Resume first_emission_builtin_slice[slice_extcode]:
  ho_match_mp_tac first_emission_pair_let >>
  (conj_tac >- (ho_match_mp_tac first_emission_lower_value >> metis_tac[])) >>
  gen_tac >> ho_match_mp_tac first_emission_pair_let >>
  (conj_tac >- (ho_match_mp_tac first_emission_lower_value >> metis_tac[])) >>
  gen_tac >> rpt gen_tac >>
  qmatch_goalsub_abbrev_tac `as_ptr_val ret_ty LocMemory (m st3)` >>
  Cases_on `m st3` >> simp[as_ptr_val_def] >> strip_tac >> gvs[] >>
  qspec_then `m` mp_tac first_emission_slice_result >>
  simp[Abbr `m`] >> metis_tac[]
QED

Resume first_emission_builtin_slice[slice_memory]:
  Cases_on `is_bytestring_type (expr_type (HD args))` >> simp[]
  >- (ho_match_mp_tac first_emission_pair_let >>
      (conj_tac >- (ho_match_mp_tac first_emission_strong >>
        ho_match_mp_tac first_emission_slice_pairs >> metis_tac[])) >>
      PairCases >> simp[] >> suspend "slice_data_tail") >>
  ho_match_mp_tac first_emission_pair_let >>
  (conj_tac >- (ho_match_mp_tac first_emission_strong >>
    metis_tac[first_emission_alloc_buffer])) >>
  gen_tac >> ho_match_mp_tac first_emission_pair_let >>
  (conj_tac >- (ho_match_mp_tac first_emission_strong >>
    rpt strip_tac >> drule_at Any (CONJUNCT1 (CONJUNCT2 first_emission_emit_helpers)) >> simp[])) >>
  gen_tac >> suspend "slice_data_tail"
QED

Resume first_emission_builtin_slice[slice_data_tail]:
  markerLib.RESUME_TAC >>
  ntac 2 (ho_match_mp_tac first_emission_pair_let >>
    (conj_tac >- (ho_match_mp_tac first_emission_lower_value >> metis_tac[])) >>
    gen_tac) >>
  rpt gen_tac >>
  qmatch_goalsub_abbrev_tac `as_ptr_val ret_ty LocMemory (m s)` >>
  Cases_on `m s` >> simp[as_ptr_val_def] >> strip_tac >> gvs[] >>
  qspec_then `m` mp_tac first_emission_slice_result >>
  simp[Abbr `m`] >> metis_tac[]
QED

Finalise first_emission_builtin_slice

Theorem first_emission_builtin_calldata_slice:
  (!ce ty e a x b. cfn ce ty e a = (x,b) ==>
    cs_extends a b /\
    ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
      a.cs_current_insts = b.cs_current_insts) \/
     (!fn. fn_has_code a b fn ==> ?bb i.
       lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
       isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))) ==>
  !ce ret_ty ty n args a x b.
  compile_builtin_dispatch_body cfn ce ret_ty ty (CalldataSlice n) args a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  strip_tac >> rpt gen_tac >> simp[compile_builtin_dispatch_body_def, LET_THM] >>
  map_every qid_spec_tac [`b`, `x`, `a`] >>
  ho_match_mp_tac first_emission_pair_let >>
  (conj_tac >- (ho_match_mp_tac first_emission_lower_value >> metis_tac[])) >>
  gen_tac >> rpt gen_tac >>
  qmatch_goalsub_abbrev_tac `as_ptr_val ret_ty LocMemory (m st1)` >>
  Cases_on `m st1` >> simp[as_ptr_val_def] >> strip_tac >> gvs[] >>
  qspec_then `m` mp_tac first_emission_slice_result >>
  simp[Abbr `m`] >> metis_tac[]
QED

Theorem first_emission_type_builtin_extract32:
  (!ce ty e a x b. cfn ce ty e a = (x,b) ==>
    cs_extends a b /\
    ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
      a.cs_current_insts = b.cs_current_insts) \/
     (!fn. fn_has_code a b fn ==> ?bb i.
       lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
       isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))) ==>
  !ce vv_ty ty ret_ty args a x b.
  compile_type_builtin_dispatch_body cfn ce vv_ty ty Extract32 ret_ty args a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  strip_tac >> rpt gen_tac >> simp[compile_type_builtin_dispatch_body_def, LET_THM] >>
  map_every qid_spec_tac [`b`, `x`, `a`] >>
  ho_match_mp_tac first_emission_pair_let >>
  (conj_tac >- (ho_match_mp_tac first_emission_lower_value >> metis_tac[])) >>
  gen_tac >> rewrite_tac[state_pair_let_bind] >>
  ho_match_mp_tac first_emission_strong >>
  ho_match_mp_tac first_emission_strong_bind >>
  (conj_tac >- (ho_match_mp_tac first_emission_slice_pairs >> metis_tac[])) >>
  PairCases >> simp[] >> simp[GSYM cs_appends_def] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  irule cs_appends_bind >> conj_tac
  >- (gen_tac >> BETA_TAC >> irule cs_appends_bind >> conj_tac
      >- (rpt gen_tac >> rw[cs_appends_def] >>
          Cases_on `compile_clamp_basetype a ret_ty st` >>
          gvs[as_stack_val_def] >>
          metis_tac[cj 1 compile_clamp_basetype_labels, pairTheory.SND]) >>
      rw[cs_appends_def] >>
      metis_tac[cj 1 compile_extract32_load_labels, pairTheory.SND]) >>
  irule lower_value_extension_only >> rpt gen_tac >>
  Cases_on `cfn ce ty e s` >> first_x_assum drule >> simp[]
QED

Theorem first_emission_convert_primitives[local]:
  (!sg bits v a x b. compile_int_clamp sg bits v a = (x,b) ==>
    cs_extends a b /\
    (!fn. fn_has_code a b fn ==> ?bb i.
      lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
      isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI)) /\
  (!v opc a x b. load_bytestring_as_word v opc a = (x,b) ==>
    cs_extends a b /\
    (!fn. fn_has_code a b fn ==> ?bb i.
      lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
      isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  conj_tac >> rpt gen_tac >>
  simp[compile_int_clamp_def, load_bytestring_as_word_def, LET_THM] >>
  rpt IF_CASES_TAC >> map_every qid_spec_tac [`b`, `x`, `a`] >>
  ho_match_mp_tac first_emission_strong_bind >>
  (conj_tac >- (rpt strip_tac >> drule_at Any
    (CONJUNCT2 (CONJUNCT2 first_emission_emit_helpers)) >> simp[])) >>
  gen_tac >> simp[GSYM cs_appends_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  rpt IF_CASES_TAC >>
  rpt (FIRST [irule cs_appends_bind >> conj_tac,
              irule cs_appends_ignore_bind >> conj_tac] >>
       rpt gen_tac >> BETA_TAC >>
       simp[cs_appends_emit_helpers, cs_appends_return, GSYM cs_appends_def]) >>
  IF_CASES_TAC >> simp[cs_appends_return] >>
  rpt (irule cs_appends_bind >> conj_tac >> rpt gen_tac >> BETA_TAC >>
       simp[cs_appends_emit_helpers])
QED


Theorem first_emission_type_convert[local]:
  !v cv a x b. compile_type_convert v cv a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  gen_tac >> Cases >> simp[compile_type_convert_def, LET_THM] >>
  rpt (FIRST [IF_CASES_TAC,
              ho_match_mp_tac first_emission_bind >> conj_tac,
              ho_match_mp_tac first_emission_ignore_bind >> conj_tac,
              pairarg_tac >> gvs[],
              gen_tac] >> BETA_TAC) >>
  simp[comp_return_def, cs_extends_refl] >> rpt strip_tac >>
  imp_res_tac first_emission_emit_helpers >>
  imp_res_tac first_emission_convert_primitives >> gvs[] >> metis_tac[]
QED

Theorem first_emission_widen_copy[local]:
  !dst v src a x b. compile_bytestring_widen_copy dst v src a = (x,b) ==>
  cs_extends a b /\
  (!fn. fn_has_code a b fn ==> ?bb i.
    lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
    isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI)
Proof
  rpt gen_tac >> rewrite_tac[compile_bytestring_widen_copy_def] >>
  map_every qid_spec_tac [`b`, `x`, `a`] >>
  ho_match_mp_tac first_emission_strong_bind >>
  (conj_tac >- metis_tac[first_emission_alloc_buffer]) >>
  gen_tac >> simp[GSYM cs_appends_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  irule cs_appends_ignore_bind >> simp[cs_appends_return] >>
  rw[cs_appends_def] >> metis_tac[cj 1 compile_copy_memory_labels, pairTheory.SND]
QED

Theorem first_emission_as_ptr_val:
  (!a v b. m a = (v,b) ==>
    cs_extends a b /\
    ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
      a.cs_current_insts = b.cs_current_insts) \/
     (!fn. fn_has_code a b fn ==> ?bb i.
       lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
       isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))) ==>
  !a x b. as_ptr_val ty loc (m a) = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  strip_tac >> rpt gen_tac >> Cases_on `m a` >>
  simp[as_ptr_val_def] >> strip_tac >> gvs[] >> metis_tac[]
QED

Theorem first_emission_type_builtin_convert:
  (!ce ty e a x b. cfn ce ty e a = (x,b) ==>
    cs_extends a b /\
    ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
      a.cs_current_insts = b.cs_current_insts) \/
     (!fn. fn_has_code a b fn ==> ?bb i.
       lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
       isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))) ==>
  !ce vv_ty ty ret_ty args a x b.
  compile_type_builtin_dispatch_body cfn ce vv_ty ty Convert ret_ty args a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  strip_tac >> rpt gen_tac >> simp[compile_type_builtin_dispatch_body_def, LET_THM] >>
  map_every qid_spec_tac [`b`, `x`, `a`] >>
  ho_match_mp_tac first_emission_pair_let >>
  conj_tac
  >- first_x_assum (qspecl_then [`ce`, `expr_type (HD args)`, `HD args`] ACCEPT_TAC) >>
  gen_tac >>
  ho_match_mp_tac first_emission_pair_let >>
  conj_tac
  >- MATCH_ACCEPT_TAC (Q.SPECL [`ce`, `src_vv`] first_emission_unwrap_value) >>
  map_every qx_gen_tac [`v`, `st1`, `x`, `b`] >>
  IF_CASES_TAC >- simp[cs_extends_refl] >>
  IF_CASES_TAC
  >- (map_every qid_spec_tac [`b`, `x`, `st1`] >>
      ho_match_mp_tac first_emission_as_ptr_val >>
      ho_match_mp_tac first_emission_strong >> metis_tac[first_emission_widen_copy]) >>
  IF_CASES_TAC
  >- (map_every qid_spec_tac [`b`, `x`, `st1`] >>
      ho_match_mp_tac first_emission_pair_let >>
      conj_tac >- MATCH_ACCEPT_TAC first_emission_type_convert >>
      simp[cs_extends_refl]) >>
  Cases_on `ret_ty` >> simp[] >>
  map_every qid_spec_tac [`b`, `x`, `st1`] >>
  ho_match_mp_tac first_emission_as_stack_val >>
  MATCH_ACCEPT_TAC first_emission_type_convert
QED

Theorem first_emission_abi_primitives[local]:
  !m mid encode src di maxlen minsz maxsz outsz.
  (m = lower_abi_encode mid maxlen encode /\ (!dst. cs_appends (encode dst)) \/
   m = lower_abi_decode src di minsz maxsz outsz) ==>
  !a x b. m a = (x,b) ==>
  cs_extends a b /\
  (!fn. fn_has_code a b fn ==> ?bb i.
    lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
    isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI)
Proof
  rpt gen_tac >> Cases_on `mid` >>
  Cases_on `minsz = maxsz` >> strip_tac >>
  gvs[builtinAbiTheory.lower_abi_encode_def, builtinAbiTheory.lower_abi_decode_def,
      LET_THM] >>
  ho_match_mp_tac first_emission_strong_bind >>
  (conj_tac >- (rpt strip_tac >>
    imp_res_tac first_emission_alloc_buffer >>
    imp_res_tac (CONJUNCT2 (CONJUNCT2 first_emission_emit_helpers)) >> gvs[] >> metis_tac[])) >>
  gen_tac >> simp[GSYM cs_appends_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  rpt (FIRST [irule cs_appends_bind >> conj_tac,
              irule cs_appends_ignore_bind >> conj_tac] >>
       rpt gen_tac >> BETA_TAC >>
       simp[cs_appends_emit_helpers, cs_appends_return, GSYM cs_appends_def,
            abiDecoderAppendTheory.cs_appends_abi_alloc_buffer]) >>
  rw[cs_appends_def] >>
  metis_tac[cj 1 (cj 1 compile_abi_decode_labels), pairTheory.SND]
QED

Theorem first_emission_type_builtin_abi_decode:
  (!ce ty e a x b. cfn ce ty e a = (x,b) ==>
    cs_extends a b /\
    ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
      a.cs_current_insts = b.cs_current_insts) \/
     (!fn. fn_has_code a b fn ==> ?bb i.
       lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
       isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))) ==>
  !ce vv_ty ty ret_ty args uw a x b.
  compile_type_builtin_dispatch_body cfn ce vv_ty ty (AbiDecode uw) ret_ty args a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  strip_tac >> rpt gen_tac >> simp[compile_type_builtin_dispatch_body_def, LET_THM] >>
  map_every qid_spec_tac [`b`, `x`, `a`] >>
  ho_match_mp_tac first_emission_pair_let >>
  (conj_tac >- metis_tac[]) >>
  gen_tac >> ho_match_mp_tac first_emission_pair_let >>
  (conj_tac >- metis_tac[first_emission_unwrap_value]) >>
  gen_tac >> rpt gen_tac >>
  qmatch_goalsub_abbrev_tac `as_ptr_val vv_ty LocMemory (m st2)` >>
  Cases_on `m st2` >> simp[as_ptr_val_def] >> strip_tac >> gvs[] >>
  qspec_then `m` mp_tac first_emission_abi_primitives >>
  simp[Abbr `m`] >> metis_tac[]
QED

Theorem first_emission_type_builtin_abi_encode:
  (!ce ty e a x b. cfn ce ty e a = (x,b) ==>
    cs_extends a b /\
    ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
      a.cs_current_insts = b.cs_current_insts) \/
     (!fn. fn_has_code a b fn ==> ?bb i.
       lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
       isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))) ==>
  !ce vv_ty ty ret_ty args ensure mid a x b.
  compile_type_builtin_dispatch_body cfn ce vv_ty ty (AbiEncode ensure mid) ret_ty args a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  strip_tac >> rpt gen_tac >> simp[compile_type_builtin_dispatch_body_def, LET_THM] >>
  map_every qid_spec_tac [`b`, `x`, `a`] >>
  ho_match_mp_tac first_emission_pair_let >> conj_tac
  >- (simp[compile_abi_encode_args_def] >>
      ho_match_mp_tac first_emission_ext_call_args >> first_assum ACCEPT_TAC) >>
  gen_tac >> rpt gen_tac >>
  qmatch_goalsub_abbrev_tac `as_ptr_val vv_ty LocMemory (m st1)` >>
  Cases_on `m st1` >> simp[as_ptr_val_def] >> strip_tac >> gvs[] >>
  qspec_then `m` mp_tac first_emission_abi_primitives >>
  simp[Abbr `m`] >>
  `!dst. cs_appends (compile_abi_encode_payload ce
      (LENGTH args = 1 /\ ~ensure) vs (MAP (lowered_value_type ce) args) dst)` by
    (simp[cs_appends_def] >> metis_tac[compile_abi_encode_payload_labels, pairTheory.SND]) >>
  metis_tac[]
QED

Theorem first_emission_list_membership[local]:
  (!needle ops a x b. compile_list_membership_in needle ops a = (x,b) ==>
    cs_extends a b /\
    ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
      a.cs_current_insts = b.cs_current_insts) \/
     (!fn. fn_has_code a b fn ==> ?bb i.
       lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
       isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))) /\
  (!needle ops a x b. compile_list_membership_notin needle ops a = (x,b) ==>
    cs_extends a b /\
    ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
      a.cs_current_insts = b.cs_current_insts) \/
     (!fn. fn_has_code a b fn ==> ?bb i.
       lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
       isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI)))
Proof
  `!needle h t a x b. emit_membership_eqs needle (h::t) a = (x,b) ==>
     cs_extends a b /\
     (!fn. fn_has_code a b fn ==> ?bb i.
       lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
       isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\
       i.inst_opcode <> PHI)` by
    (rpt gen_tac >> rewrite_tac[emit_membership_eqs_def] >>
     map_every qid_spec_tac [`b`, `x`, `a`] >>
     ho_match_mp_tac first_emission_strong_bind >> conj_tac
     >- (rpt strip_tac >> drule_at Any (cj 3 first_emission_emit_helpers) >> simp[]) >>
     gen_tac >> BETA_TAC >> simp[GSYM cs_appends_def] >>
     CONV_TAC (DEPTH_CONV ETA_CONV) >> irule cs_appends_bind >>
     simp[cs_appends_return] >> rw[cs_appends_def] >>
     metis_tac[emit_membership_eqs_labels, pairTheory.SND]) >>
  conj_tac
  >- (gen_tac >> Cases >> rewrite_tac[compile_list_membership_in_def]
      >- simp[emit_membership_eqs_def, comp_bind_def, comp_return_def,
              cs_extends_refl] >>
      ho_match_mp_tac first_emission_strong >>
      ho_match_mp_tac first_emission_strong_bind >> conj_tac
      >- metis_tac[] >>
      Cases >> simp[comp_return_def, cs_extends_refl] >>
      metis_tac[fold_membership_or_labels, pairTheory.SND]) >>
  gen_tac >> Cases >> rewrite_tac[compile_list_membership_notin_def]
  >- simp[emit_membership_eqs_def, comp_bind_def, comp_return_def,
          cs_extends_refl] >>
  ho_match_mp_tac first_emission_strong >>
  ho_match_mp_tac first_emission_strong_bind >> conj_tac
  >- metis_tac[] >>
  Cases >> simp[comp_return_def, cs_extends_refl] >>
  simp[GSYM cs_appends_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  irule cs_appends_bind >> simp[cs_appends_emit_helpers] >>
  rw[cs_appends_def] >> metis_tac[fold_membership_and_labels, pairTheory.SND]
QED

Theorem first_emission_fresh_label[local]:
  !sfx a x b. fresh_label sfx a = (x,b) ==>
    cs_extends a b /\ a.cs_blocks = b.cs_blocks /\
    a.cs_current_bb = b.cs_current_bb /\ a.cs_current_insts = b.cs_current_insts
Proof
  rpt gen_tac >> strip_tac >> conj_tac >- metis_tac[cs_extends_fresh_label] >>
  gvs[fresh_label_def]
QED

Theorem first_emission_bytestring_hash[local]:
  !p a x b. compile_bytestring_hash p a = (x,b) ==>
    cs_extends a b /\
    (!fn. fn_has_code a b fn ==> ?bb i.
      lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
      isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI)
Proof
  gen_tac >> rewrite_tac[compile_bytestring_hash_def] >>
  ho_match_mp_tac first_emission_strong_bind >> conj_tac
  >- (rpt strip_tac >> drule_at Any (cj 3 first_emission_emit_helpers) >> simp[]) >>
  gen_tac >> BETA_TAC >> simp[GSYM cs_appends_def] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >> irule cs_appends_bind >>
  simp[cs_appends_emit_helpers]
QED

Theorem first_emission_array_membership_loop[local]:
  (!op. cs_appends (loader op)) ==>
  !needle arr len size offset bnd is_in a x b.
  compile_array_membership_loop needle arr len size offset loader bnd is_in a = (x,b) ==>
    cs_extends a b /\
    ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
      a.cs_current_insts = b.cs_current_insts) \/
     (!fn. fn_has_code a b fn ==> ?bb i.
       lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
       isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  strip_tac >> ntac 5 gen_tac >> Cases >> gen_tac >>
  rewrite_tac[compile_array_membership_loop_def, optionTheory.option_case_def] >>
  BETA_TAC >>
  (ntac 7 (ho_match_mp_tac first_emission_bind >> conj_tac
     >- metis_tac[first_emission_fresh, first_emission_fresh_label] >>
     gen_tac >> BETA_TAC) >>
   ho_match_mp_tac first_emission_strong >>
   ho_match_mp_tac first_emission_strong_ignore_bind >> conj_tac
   >- (rpt strip_tac >> drule_at Any (cj 1 first_emission_emit_helpers) >> simp[]) >>
   simp[GSYM cs_appends_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
   rpt (FIRST [irule cs_appends_bind >> conj_tac,
               irule cs_appends_ignore_bind >> conj_tac,
               IF_CASES_TAC, gen_tac] >> BETA_TAC >>
        simp[cs_appends_emit_helpers, cs_appends_prims, cs_appends_return]))
QED

Theorem first_emission_var_array_membership[local]:
  !ce needle arr ty is_in a x b.
  compile_var_array_membership ce needle arr ty is_in a = (x,b) ==>
    cs_extends a b /\
    ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
      a.cs_current_insts = b.cs_current_insts) \/
     (!fn. fn_has_code a b fn ==> ?bb i.
       lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
       isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  let
    val finish = ho_match_mp_tac first_emission_bind >> conj_tac
      >- metis_tac[first_emission_return, first_emission_ptr_load] >>
      gen_tac >> BETA_TAC >>
      rpt gen_tac >> strip_tac >> irule first_emission_array_membership_loop >>
      goal_assum (drule_at Any) >> rw[cs_appends_def] >>
      metis_tac[first_emission_ptr_load]
  in
    ntac 5 gen_tac >> Cases_on `ty` >>
    simp[compile_var_array_membership_def, LET_THM] >>
    (all_tac >>~- ([`case sz of Fixed _ => _ | Dynamic _ => _`],
       Cases_on `sz` >> simp[] >> finish)) >> finish
  end
QED

Theorem first_emission_binop_aux[local]:
  !m.
  ((?v ty. m = clamp_and_return v ty) \/
   (?v ty. m = wrap_truncate v ty)) ==>
  !a x b. m a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  gen_tac >> strip_tac >> gvs[] >>
  Cases_on `type_bounds ty` >>
  rewrite_tac[clamp_and_return_def, wrap_truncate_def,
              compile_mul_overflow_check_def, compile_clamp_def] >>
  gvs[] >>
  rpt (FIRST [IF_CASES_TAC,
              ho_match_mp_tac first_emission_bind >> conj_tac,
              ho_match_mp_tac first_emission_ignore_bind >> conj_tac,
              pairarg_tac >> gvs[], gen_tac] >> BETA_TAC) >>
  simp[comp_return_def, cs_extends_refl] >> rpt strip_tac >>
  imp_res_tac first_emission_emit_helpers >> gvs[] >> metis_tac[]
QED

Theorem first_emission_arithmetic_checks[local]:
  !m.
  ((?v ty. m = compile_clamp v ty) \/
   (?x y v sg bits. m = compile_mul_overflow_check x y v sg bits)) ==>
  !a x b. m a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  gen_tac >> strip_tac >> pure_asm_rewrite_tac [] >>
  Cases_on `type_bounds ty` >>
  pure_asm_rewrite_tac[compile_clamp_def, compile_mul_overflow_check_def, LET_THM] >>
  CONV_TAC (DEPTH_CONV pairLib.PAIRED_BETA_CONV) >> BETA_TAC >>
  rpt (FIRST [IF_CASES_TAC,
              ho_match_mp_tac first_emission_bind >> conj_tac,
              ho_match_mp_tac first_emission_ignore_bind >> conj_tac,
              gen_tac] >> BETA_TAC) >>
  simp[comp_return_def, cs_extends_refl] >> rpt strip_tac >>
  imp_res_tac first_emission_emit_helpers >> gvs[] >> metis_tac[]
QED

Theorem first_emission_safe_arithmetic[local]:
  !m.
  ((?x y ty. m = compile_safe_add x y ty) \/
   (?x y ty. m = compile_safe_sub x y ty) \/
   (?x y ty. m = compile_safe_mul x y ty) \/
   (?x y ty. m = compile_safe_div x y ty) \/
   (?x y d ty. m = compile_safe_decimal_div x y d ty) \/
   (?x y ty. m = compile_safe_mod x y ty)) ==>
  !a x b. m a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  gen_tac >> strip_tac >> gvs[] >>
  rewrite_tac[compile_safe_add_def, compile_safe_sub_def,
    compile_safe_mul_def, compile_safe_div_def, compile_safe_decimal_div_def,
    compile_safe_mod_def] >> simp_tac (srw_ss()) [LET_THM] >>
  rpt (FIRST [IF_CASES_TAC,
              ho_match_mp_tac first_emission_bind >> conj_tac,
              ho_match_mp_tac first_emission_ignore_bind >> conj_tac,
              gen_tac] >> BETA_TAC) >>
  simp[comp_return_def, cs_extends_refl] >> rpt strip_tac >>
  imp_res_tac first_emission_emit_helpers >> gvs[] >>
  metis_tac[first_emission_binop_aux, first_emission_arithmetic_checks]
QED

Theorem first_emission_safe_pow[local]:
  !x y ty bl el a v b. compile_safe_pow x y ty bl el a = (v,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  ntac 5 gen_tac >> Cases_on `bl` >> Cases_on `el` >>
  rewrite_tac[compile_safe_pow_def] >> simp_tac (srw_ss()) [LET_THM] >>
  rpt (FIRST [IF_CASES_TAC,
              ho_match_mp_tac first_emission_bind >> conj_tac,
              ho_match_mp_tac first_emission_ignore_bind >> conj_tac,
              gen_tac] >> BETA_TAC) >>
  simp[comp_return_def, cs_extends_refl] >> rpt strip_tac >>
  imp_res_tac first_emission_emit_helpers >> gvs[] >>
  metis_tac[first_emission_arithmetic_checks]
QED

Theorem first_emission_compare[local]:
  !op x y ty a v b. compile_compare op x y ty a = (v,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  ntac 4 gen_tac >> Cases_on `op` >>
  rewrite_tac[compile_compare_def] >> simp_tac (srw_ss()) [LET_THM] >>
  rpt (FIRST [IF_CASES_TAC,
              ho_match_mp_tac first_emission_bind >> conj_tac,
              ho_match_mp_tac first_emission_ignore_bind >> conj_tac,
              gen_tac] >> BETA_TAC) >>
  simp[comp_return_def, cs_extends_refl] >> rpt strip_tac >>
  imp_res_tac first_emission_emit_helpers >> gvs[] >> metis_tac[]
QED

Theorem first_emission_binop:
  !op x y ty bl el a v b. compile_binop op x y ty bl el a = (v,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  ntac 6 gen_tac >> Cases_on `op` >>
  rewrite_tac[compile_binop_def, builtinSimpleTheory.compile_select_def] >>
  simp_tac (srw_ss()) [LET_THM] >>
  rpt (FIRST [IF_CASES_TAC,
              ho_match_mp_tac first_emission_bind >> conj_tac,
              ho_match_mp_tac first_emission_ignore_bind >> conj_tac,
              gen_tac] >> BETA_TAC) >>
  simp[comp_return_def, cs_extends_refl] >> rpt strip_tac >>
  imp_res_tac first_emission_emit_helpers >> gvs[] >>
  imp_res_tac first_emission_safe_pow >>
  imp_res_tac first_emission_compare >>
  simp[] >>
  metis_tac[first_emission_safe_arithmetic, first_emission_binop_aux]
QED

Theorem first_emission_builtin_bop:
  (!ce ty e a x b. cfn ce ty e a = (x,b) ==>
    cs_extends a b /\
    ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
      a.cs_current_insts = b.cs_current_insts) \/
     (!fn. fn_has_code a b fn ==> ?bb i.
       lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
       isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))) ==>
  !ce ret_ty ty op args a x b.
  compile_builtin_dispatch_body cfn ce ret_ty ty (Bop op) args a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  strip_tac >> rpt gen_tac >>
  pure_rewrite_tac [compile_builtin_dispatch_body_def, vyperASTTheory.builtin_case_def, LET_THM] >> BETA_TAC >>
  map_every qid_spec_tac [`b`, `x`, `a`] >>
  Cases_on `(op = In \/ op = NotIn) /\ is_ArrayT (expr_type (HD (TL args)))` >>
  asm_rewrite_tac []
  >- suspend "membership" >>
  Cases_on `is_bytestring_type (expr_type (HD args)) /\ (op = Eq \/ op = NotEq)` >>
  asm_rewrite_tac []
  >- suspend "bytes_compare" >>
  ho_match_mp_tac first_emission_pair_let >>
  (conj_tac >- (ho_match_mp_tac first_emission_lower_value >> metis_tac[]) >> gen_tac) >>
  ho_match_mp_tac first_emission_pair_let >>
  (conj_tac >- (ho_match_mp_tac first_emission_lower_value >> metis_tac[]) >> gen_tac) >>
  ho_match_mp_tac first_emission_as_stack_val >> metis_tac[first_emission_binop]
QED

Resume first_emission_builtin_bop[bytes_compare]:
  (* A literal operand hashes at compile time and emits nothing; any other
     operand is lowered and hashed before the next one is touched. *)
  ntac 2
    (ho_match_mp_tac first_emission_pair_let >>
     (conj_tac
      >- (CASE_TAC
          >- (ho_match_mp_tac first_emission_pair_let >>
              (conj_tac >- (ho_match_mp_tac first_emission_lower_value >> metis_tac[])) >>
              metis_tac[first_emission_bytestring_hash]) >>
          rw[cs_extends_refl]) >> gen_tac)) >>
  Cases_on `op = Eq` >> asm_rewrite_tac []
  >- (ho_match_mp_tac first_emission_as_stack_val >> rpt strip_tac >>
      imp_res_tac first_emission_emit_helpers >> gvs[]) >>
  ho_match_mp_tac first_emission_pair_let >>
  (conj_tac >- (rpt strip_tac >> imp_res_tac first_emission_emit_helpers >> gvs[]) >> gen_tac) >>
  ho_match_mp_tac first_emission_as_stack_val >> rpt strip_tac >>
  imp_res_tac first_emission_emit_helpers >> gvs[]
QED

Resume first_emission_builtin_bop[membership]:
  ho_match_mp_tac first_emission_pair_let >>
  (conj_tac >- (ho_match_mp_tac first_emission_lower_value >> metis_tac[]) >> gen_tac) >>
  Cases_on `HD (TL args)` >> simp[]
  >~ [`Builtin t bi elems`]
  >- (Cases_on `bi` >> simp[]
      >~ [`compile_multi_exprs`]
      >- suspend "literal_member" >>
      ho_match_mp_tac first_emission_pair_let >>
      (conj_tac >- metis_tac[] >> gen_tac) >>
      ho_match_mp_tac first_emission_as_stack_val >>
      MATCH_ACCEPT_TAC first_emission_var_array_membership) >>
  ho_match_mp_tac first_emission_pair_let >>
  (conj_tac >- metis_tac[] >> gen_tac) >>
  ho_match_mp_tac first_emission_as_stack_val >>
  MATCH_ACCEPT_TAC first_emission_var_array_membership
QED

Resume first_emission_builtin_bop[literal_member]:
  ho_match_mp_tac first_emission_pair_let >>
  (conj_tac >- (ho_match_mp_tac first_emission_multi_exprs >> metis_tac[]) >> gen_tac) >>
  Cases_on `op = In` >> asm_rewrite_tac [] >>
  ho_match_mp_tac first_emission_as_stack_val >>
  metis_tac[first_emission_list_membership]
QED
Finalise first_emission_builtin_bop

(* A nonempty chain emits before it opens another block. After the first
   instruction, the remaining code and continuation need only extend it. *)
Theorem first_emission_bool_chain_ops[local]:
  (!e a x b. lower_value cfn ce (BaseT BoolT) e a = (x,b) ==>
    cs_extends a b /\
    ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
      a.cs_current_insts = b.cs_current_insts) \/
     (!fn. fn_has_code a b fn ==> ?bb i.
       lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
       isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))) /\
  cs_appends (k ()) /\ es <> [] ==>
  !a x b. comp_bind (compile_bool_chain_ops cfn ce is_and result exit_lbl es) k a = (x,b) ==>
    cs_extends a b /\
    ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
      a.cs_current_insts = b.cs_current_insts) \/
     (!fn. fn_has_code a b fn ==> ?bb i.
       lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
       isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  Induct_on `es` >- simp[] >>
  qx_gen_tac `e` >> strip_tac >> Cases_on `es` >>
  simp_tac bool_ss [Once compile_bool_chain_ops_def, comp_ignore_bind_def, comp_bind_assoc] >>
  ho_match_mp_tac first_emission_bind >>
  (conj_tac >- metis_tac[]) >>
  gen_tac >> BETA_TAC
  >- (ho_match_mp_tac first_emission_strong >>
      ho_match_mp_tac first_emission_strong_bind >> conj_tac
      >- (rpt strip_tac >> drule_at Any (cj 1 first_emission_emit_helpers) >> simp[]) >>
      Cases >> simp[GSYM cs_appends_def] >>
      CONV_TAC (DEPTH_CONV ETA_CONV) >> irule cs_appends_bind >>
      simp[cs_appends_emit_helpers]) >>
  Cases_on `is_and` >> simp[comp_bind_assoc, fragFuelTheory.comp_bind_return] >>
  ntac 2 (ho_match_mp_tac first_emission_bind >> conj_tac
    >- metis_tac[first_emission_fresh_label] >> gen_tac >> BETA_TAC) >>
  ho_match_mp_tac first_emission_strong >>
  ho_match_mp_tac first_emission_strong_bind >>
  (conj_tac
   >- (rpt strip_tac >> drule_at Any (cj 1 first_emission_emit_helpers) >> simp[])) >>
  Cases >> simp[GSYM cs_appends_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  ntac 4 (irule cs_appends_bind >>
    simp[cs_appends_prims, cs_appends_emit_helpers]) >>
  qpat_x_assum `(_ /\ _ /\ _::_ <> []) ==> _` mp_tac >>
  simp[cs_appends_def] >> (impl_tac >- first_assum ACCEPT_TAC) >>
  rpt strip_tac >> first_x_assum drule >> simp[]
QED

Theorem first_emission_shift[local]:
  !v n signed signed_amount a x b.
    compile_shift v n signed signed_amount a = (x,b) ==>
    cs_extends a b /\
    (!fn. fn_has_code a b fn ==> ?bb i.
      lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
      isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI)
Proof
  rpt gen_tac >> Cases_on `signed_amount` >> simp[builtinMathTheory.compile_shift_def]
  >- (map_every qid_spec_tac [`b`, `x`, `a`] >>
      ho_match_mp_tac first_emission_strong_bind >> conj_tac
      >- (rpt strip_tac >> drule_at Any (cj 3 first_emission_emit_helpers) >> simp[]) >>
      gen_tac >> simp[GSYM cs_appends_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
      irule cs_appends_bind >> simp[cs_appends_emit_helpers] >> gen_tac >>
      irule cs_appends_bind >> reverse conj_tac
      >- (Cases_on `signed` >> simp[cs_appends_emit_helpers]) >>
      gen_tac >> BETA_TAC >> irule cs_appends_bind >> simp[cs_appends_emit_helpers] >>
      gen_tac >>
      rw[cs_appends_def] >>
      qmatch_asmsub_rename_tac `compile_select cond yes no st = _` >>
      mp_tac (Q.SPECL [`cond`, `yes`, `no`, `st`] (cj 1 compile_select_labels)) >>
      simp[]) >>
  rpt strip_tac >> drule_at Any (cj 3 first_emission_emit_helpers) >> simp[]
QED

Theorem first_emission_builtin_dispatch:
  (!ce ty e a x b. cfn ce ty e a = (x,b) ==>
    cs_extends a b /\
    ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
      a.cs_current_insts = b.cs_current_insts) \/
     (!fn. fn_has_code a b fn ==> ?bb i.
       lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
       isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))) ==>
  !ce ret_ty ty bi args a x b.
  compile_builtin_dispatch_body cfn ce ret_ty ty bi args a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  strip_tac >> rpt gen_tac >> Cases_on `bi` >> strip_tac
  >~ [`Len`] >- (drule first_emission_builtin_accessor >> disch_then irule >> goal_assum (drule_at Any) >> simp[])
  >~ [`CalldataLen`] >- (irule first_emission_builtin_environment >> goal_assum (drule_at Any) >> simp[])
  >~ [`CalldataSlice n`] >- (drule first_emission_builtin_calldata_slice >> disch_then irule >> goal_assum (drule_at Any) >> simp[])
  >~ [`Not`] >- (drule first_emission_builtin_unary >> disch_then irule >> goal_assum (drule_at Any) >> simp[])
  >~ [`Neg`] >- (drule first_emission_builtin_unary >> disch_then irule >> goal_assum (drule_at Any) >> simp[])
  >~ [`Abs`] >- (drule first_emission_builtin_unary >> disch_then irule >> goal_assum (drule_at Any) >> simp[])
  >~ [`Keccak256`] >- (drule first_emission_builtin_hash >> disch_then irule >> goal_assum (drule_at Any) >> simp[])
  >~ [`Sha256`] >- (drule first_emission_builtin_hash >> disch_then irule >> goal_assum (drule_at Any) >> simp[])
  >~ [`AsWeiValue d`] >- (drule first_emission_builtin_wei_value >> disch_then irule >> goal_assum (drule_at Any) >> simp[])
  >~ [`Concat n`] >- (drule first_emission_builtin_concat >> disch_then drule >> simp[])
  >~ [`Slice n`] >- (drule first_emission_builtin_slice >> disch_then irule >> goal_assum (drule_at Any) >> simp[])
  >~ [`Uint2Str n`] >- (drule first_emission_builtin_uint2str >> disch_then irule >> goal_assum (drule_at Any) >> simp[])
  >~ [`MakeArray t n`] >- (drule first_emission_builtin_make_array >> disch_then irule >> goal_assum (drule_at Any) >> simp[])
  >~ [`Ceil`] >- (drule first_emission_builtin_scalar >> disch_then irule >> goal_assum (drule_at Any) >> simp[])
  >~ [`Floor`] >- (drule first_emission_builtin_scalar >> disch_then irule >> goal_assum (drule_at Any) >> simp[])
  >~ [`AddMod`] >- (drule first_emission_builtin_modular >> disch_then irule >> goal_assum (drule_at Any) >> simp[])
  >~ [`MulMod`] >- (drule first_emission_builtin_modular >> disch_then irule >> goal_assum (drule_at Any) >> simp[])
  >~ [`compile_builtin_dispatch_body _ _ _ _ Shift _ _ = _`] >-
    (pop_assum mp_tac >> map_every qid_spec_tac [`b`, `x`, `a`] >>
     simp[compile_builtin_dispatch_body_def, LET_THM] >>
     ntac 2 (ho_match_mp_tac first_emission_pair_let >> conj_tac
       >- (ho_match_mp_tac first_emission_lower_value >> metis_tac[]) >> gen_tac) >>
     ho_match_mp_tac first_emission_as_stack_val >>
     metis_tac[first_emission_shift])
  >~ [`Bop op`] >- (drule first_emission_builtin_bop >> disch_then irule >> goal_assum (drule_at Any) >> simp[])
  >~ [`BlockHash`] >- (drule first_emission_builtin_scalar >> disch_then irule >> goal_assum (drule_at Any) >> simp[])
  >~ [`BlobHash`] >- (drule first_emission_builtin_scalar >> disch_then irule >> goal_assum (drule_at Any) >> simp[])
  >~ [`Env item`] >- (irule first_emission_builtin_environment >> goal_assum (drule_at Any) >> simp[])
  >~ [`Acc item`] >- (drule first_emission_builtin_accessor >> disch_then irule >> goal_assum (drule_at Any) >> simp[])
  >~ [`MethodId`] >- (drule first_emission_builtin_method_id >> disch_then irule >> goal_assum (drule_at Any) >> simp[])
  >~ [`ECRecover`] >- (drule first_emission_builtin_ec >> disch_then irule >> goal_assum (drule_at Any) >> simp[])
  >~ [`ECAdd`] >- (drule first_emission_builtin_ec >> disch_then irule >> goal_assum (drule_at Any) >> simp[])
  >~ [`ECMul`] >- (drule first_emission_builtin_ec >> disch_then irule >> goal_assum (drule_at Any) >> simp[])
  >~ [`NamedConst`]
  >- (pop_assum mp_tac >> map_every qid_spec_tac [`b`, `x`, `a`] >>
      simp[compile_builtin_dispatch_body_def, LET_THM] >>
      ho_match_mp_tac first_emission_pair_let >> conj_tac
      >- (ho_match_mp_tac first_emission_lower_value >> metis_tac[]) >>
      rw[as_stack_val_def, as_ptr_val_def, cs_extends_refl])
  >~ [`BoolChain d n`]
  >- (pop_assum mp_tac >> map_every qid_spec_tac [`b`, `x`, `a`] >>
      simp[compile_builtin_dispatch_body_def, LET_THM] >>
      ho_match_mp_tac first_emission_pair_let >>
      (conj_tac >- metis_tac[first_emission_fresh]) >>
      gen_tac >> ho_match_mp_tac first_emission_pair_let >>
      (conj_tac >- metis_tac[first_emission_fresh_label]) >>
      gen_tac >> rewrite_tac[state_pair_let_bind] >>
      ho_match_mp_tac first_emission_bool_chain_ops >>
      (conj_tac >- (gen_tac >> ho_match_mp_tac first_emission_lower_value >> metis_tac[])) >>
      conj_tac
      >- (CONV_TAC (DEPTH_CONV ETA_CONV) >> irule cs_appends_bind >>
          simp[cs_appends_prims] >> rw[cs_appends_def, cs_extends_refl]) >>
      metis_tac[bool_chain_operands_cons, NOT_CONS_NIL]) >>
  drule first_emission_builtin_modular >> disch_then irule >> goal_assum (drule_at Any) >> simp[]
QED

Theorem first_emission_type_builtin_dispatch:
  (!ce ty e a x b. cfn ce ty e a = (x,b) ==>
    cs_extends a b /\
    ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
      a.cs_current_insts = b.cs_current_insts) \/
     (!fn. fn_has_code a b fn ==> ?bb i.
       lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
       isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))) ==>
  !ce ret_ty ty bi t args a x b.
  compile_type_builtin_dispatch_body cfn ce ret_ty ty bi t args a = (x,b) ==>
  cs_extends a b /\
  ((a.cs_blocks = b.cs_blocks /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts) \/
   (!fn. fn_has_code a b fn ==> ?bb i.
     lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
     isPREFIX (a.cs_current_insts ++ [i]) bb.bb_instructions /\ i.inst_opcode <> PHI))
Proof
  strip_tac >> rpt gen_tac >> Cases_on `bi`
  >~ [`Empty`] >- metis_tac[first_emission_type_builtin_constant]
  >~ [`MaxValue`] >- metis_tac[first_emission_type_builtin_constant]
  >~ [`MinValue`] >- metis_tac[first_emission_type_builtin_constant]
  >~ [`Epsilon`] >- metis_tac[first_emission_type_builtin_constant]
  >~ [`Convert`] >- (drule first_emission_type_builtin_convert >> disch_then MATCH_ACCEPT_TAC)
  >~ [`Extract32`] >- (drule first_emission_type_builtin_extract32 >> disch_then MATCH_ACCEPT_TAC)
  >~ [`AbiDecode u`] >- (drule first_emission_type_builtin_abi_decode >> disch_then MATCH_ACCEPT_TAC) >>
  drule first_emission_type_builtin_abi_encode >> disch_then MATCH_ACCEPT_TAC
QED
