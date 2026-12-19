Theory ctorDeployMemoryRunPtrPrefixRegisterList
Ancestors
  loweringStateRelDefs
  compileEnv
  ctorDeployMemoryRunPtrPrefixRegisterOne ctorRegisterArgs
  abiEncoderRegisteredEffect abiEncoderProps venomMemDefs ptrDiscipline pred_set entryLocals
  compileVyper moduleLowering abiDecoderLoop abiDecoderMembers abiDecoderCounters emitHelperProps loweringHalt list rich_list arithmetic finite_map

(* A traversal only writes its new allocation sites.  A retained older slot
   therefore supplies a persistent semantic support for an earlier argument. *)
Theorem prefix_register_retained_slot_bytes:
  abi_encoder_registered_effect ids [] s t /\ alloca_inv t /\
  FLOOKUP s.vs_allocas aid = SOME (d,n) /\ aid NOTIN ids /\
  B SUBSET range_bytes [(d,n)] ==>
  !a. a IN B ==> mem_bytes_at a 1 t.vs_memory = mem_bytes_at a 1 s.vs_memory
Proof
  strip_tac >>
  `FLOOKUP t.vs_allocas aid = SOME (d,n)` by
    metis_tac[abi_encoder_registered_effect_allocated] >>
  qpat_assum `B SUBSET _` mp_tac >>
  simp_tac (srw_ss()) [SUBSET_DEF, range_bytes_def] >>
  disch_tac >> gen_tac >> disch_tac >>
  `d <= a /\ a < d+n` by metis_tac[] >>
  qpat_x_assum `abi_encoder_registered_effect _ _ _ _` mp_tac >>
  simp_tac bool_ss [abi_encoder_registered_effect_def] >> strip_tac >>
  first_x_assum irule >> simp[] >> rpt strip_tac >>
  `aid <> i` by metis_tac[] >>
  qpat_x_assum `alloca_inv t` mp_tac >>
  simp_tac bool_ss [alloca_inv_def, allocas_non_overlapping_def] >>
  strip_tac >>
  `d+n <= b \/ b+sz <= d` by metis_tac[] >> decide_tac
QED

Theorem prefix_register_unmentioned_var:
  !rest ce0 vars ce st st' off data_size name.
    ~MEM name (MAP FST rest) /\ ALL_DISTINCT (MAP FST rest) /\
    EVERY (\a. ?old. FLOOKUP vars (FST a) =
      SOME (MemLoc old (type_memory_bytes ce0 (SND a)))) rest /\
    compile_register_constructor_args (ce0 with ce_vars := vars)
      (build_positional_args ce0 rest) off data_size st = (ce,st') ==>
    FLOOKUP ce.ce_vars name = FLOOKUP vars name
Proof
  Induct >- simp[build_positional_args_def, compile_register_constructor_args_def,
                 comp_return_def] >>
  PairCases >> rpt gen_tac >> simp[EVERY_DEF] >> strip_tac >>
  `FLOOKUP (ce0 with ce_vars := vars).ce_vars h0 =
     SOME (MemLoc old (type_memory_bytes (ce0 with ce_vars := vars) h1))` by simp[] >>
  drule ctor_register_cons >>
  disch_then (qspecl_then [`st`,`rest`,`off`,`data_size`] mp_tac) >>
  simp[NoAsms] >> disch_then (fn th =>
    qpat_x_assum `compile_register_constructor_args _ _ _ _ _ = _`
      (mp_tac o REWRITE_RULE [th])) >>
  simp[comp_bind_def, comp_return_def, comp_ignore_bind_def] >>
  pairarg_tac >> fs[] >> strip_tac >>
  drule register_abi_arg_allocation >> strip_tac >> gvs[] >>
  rename1 `compile_register_constructor_args _ _ _ _ registered = _` >>
  `FLOOKUP ce.ce_vars name =
    FLOOKUP (vars |+ (h0,PtrVar buf.buf_operand (type_memory_bytes ce0 h1))) name` suffices_by
      simp[FLOOKUP_UPDATE] >>
  first_x_assum irule >> conj_tac >- asm_rewrite_tac[] >>
  qexists `ce0` >>
  qexistsl [`data_size`,`off + abi_embedded_static_size ce0.ce_struct_fields h1`,`registered`,`st'`] >>
  asm_rewrite_tac[] >>
  fs[EVERY_MEM] >> rpt strip_tac >> first_x_assum drule >> strip_tac >>
  `FST a <> h0` by metis_tac[MEM_MAP] >> simp[FLOOKUP_UPDATE]
QED
