(* The optional generated GAS at the keyword exit reads no source gas. *)
Theory bodyExtRequestOptionalGasMods
Ancestors
  generatedGasOrigin bodyPtrEnvBuiltinsGas bodyPtrEnvBuiltinsEdges
  bodyFullHashKeccakFixed[qualified,ignore_grammar]
  bodyForRangeScalarFrameMods bodyFullShadowBodyInv bodyMemBiEnvMsgGas bodyMemoryDefs
  fragGasSeqPtr fragGasOriginPtr bodyPtrDefs ptrDiscipline ptrSafeRun
  gasShadowState gasShadowUnit gasExplicitSites allocaHistory exprLoweringProps
  exprSimWordArgs exprSimProps wordArgsPtr loweringStateRelDefs exprLowering compileEnv
  emitHelper msgGasSim venomInst venomState venomExecSemantics memSafeRun
  finite_map pred_set list codegenRel decoderGhostFramePtr vyperTypeSystem
  unitTransformDefs contextCodegenRel gasOutcomeFullMods gasExemptCertMods
  gasSummary fragGasMode fragGasOrigin fragGasPathMem gasStorage
  vyperStorageTrace vyperStorageFootprint vyperState gasOutcomeFull

Theorem generated_prefix_exempt_mods[local]:
  gas_path_mem ctx func s0 n (OK s1) /\
  gas_exempt_cert_mods T mods (ctx,func) source (es,s1) marks (err,ee) (leaf,terminal) ==>
  gas_exempt_cert_mods T mods (ctx,func) source (es,s0)
    (REPLICATE n F ++ marks) (err,ee) (leaf,terminal)
Proof
  strip_tac >>
  `gas_marked_exec T (ctx,func) (return ()) (es,s0)
     (REPLICATE n F) (INL ()) es (OK s1)` by
    simp[gas_marked_exec_def,gas_marked_path_def,return_def] >>
  drule gas_exempt_cert_start_gas_obs_mods >>
  disch_then (qspec_then `[]` assume_tac) >> fs[] >>
  drule gas_exempt_cert_mods_bind_unit >>
  disch_then (qspecl_then [`mods`,`\u. source`] mp_tac) >>
  simp[bind_return] >> disch_then irule >> simp[]
QED

Theorem ext_request_generated_prefix_mods:
  storage_trace_frame source /\ storage_trace_domain cx st0 es.storage_trace /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
    gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG)
      (s0,G0,tn0) (REPLICATE n F) (OK s1,G1,tn1)) /\
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0 source
    (es,s1,G1,tn1) Q R ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0 source
    (es,s0,G0,tn0) Q R
Proof
  strip_tac >>
  `valid_horizon cx st0 (storage_trace_horizon es.storage_trace) es.storage_trace` by
    fs[storage_trace_domain_def] >>
  `gas_path_mem ctx func s0 n (OK s1)` by
    (qpat_assum `!H. valid_horizon _ _ H _ ==> gas_origin_ptr_path F _ _ _ _`
       (drule_then assume_tac) >>
     drule gas_origin_ptr_path_projections >> strip_tac >>
     drule gas_origin_path_erase >> simp[gas_marked_path_def]) >>
  `!marks. gas_explicit (REPLICATE n F ++ marks) s0.vs_gas_readings =
     gas_explicit marks s1.vs_gas_readings` by
    (drule gas_path_mem_ok_suffix >> simp[gas_explicit_append]) >>
  qpat_x_assum `gas_outcome_full_mods F _ _ _ _ _ _ _ _`
    (strip_assume_tac o ONCE_REWRITE_RULE [gas_outcome_full_mods_def]) >>
  rewrite_tac[gas_outcome_full_mods_def] >> qexists_tac `REPLICATE n F ++ marks`
  >- (disj1_tac >> conj_tac >- gvs[gas_bad_storage_at_def] >>
      qexistsl [`H`,`leaf`,`leaf_pg`,`leaf_g`,`leaf_tn`,`finish'`] >> simp[] >>
      qpat_assum `!H. valid_horizon _ _ H _ ==> gas_origin_ptr_path F _ _ _ _`
        (qspec_then `H` mp_tac) >>
      impl_tac >- simp[] >>
      disch_tac >> irule (cj 2 gas_origin_ptr_focus_rules) >>
      qexistsl [`G1`,`s1`,`tn1`] >> simp[])
  >- (disj2_tac >> disj1_tac >> qexistsl [`res`,`ee`,`r`,`G'`,`tn'`] >> simp[] >>
      gen_tac >> disch_tac >>
      `valid_horizon cx st0 H es.storage_trace` by
        (qpat_assum `!tail. source _ = _` (qspec_then `[]` assume_tac) >>
         drule_all storage_trace_frame_prefix >> strip_tac >>
         gvs[] >> drule valid_horizon_append >> simp[]) >>
      qpat_assum `!H. valid_horizon _ _ H _ ==> gas_origin_ptr_path F _ _ _ _`
        (drule_then assume_tac) >>
      qpat_assum `!H. valid_horizon _ _ H ee.storage_trace ==> _`
        (drule_then (CONJUNCTS_THEN2 assume_tac assume_tac)) >>
      qpat_assum `gas_origin_ptr_path F _ _ (REPLICATE n F) _`
        (mp_tac o MATCH_MP gas_origin_ptr_path_append) >>
      disch_then irule >> simp[])
  >> disj2_tac >> disj2_tac >>
  qexistsl [`err`,`ee`,`leaf`,`leaf_pg`,`leaf_g`,`leaf_tn`,`finish'`] >>
  conj_tac >- (irule generated_prefix_exempt_mods >> qexists_tac `s1` >> simp[]) >>
  qexists_tac `H` >> simp[] >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> gas_origin_ptr_path F _ _ _ _`
    (qspec_then `H` mp_tac) >>
  impl_tac >- simp[] >>
  disch_tac >> irule (cj 2 gas_origin_ptr_focus_rules) >>
  qexistsl [`G1`,`s1`,`tn1`] >> simp[]
QED
