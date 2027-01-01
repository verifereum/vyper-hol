Theory concretizePtrHistoricalWriteClassification
Ancestors
  o2ConcretizeSharedPilotScratch
  concretizeAnalysisMetadataSchedule[qualified] concretizePtrHistoricalPlacement concretizePtrPlacementBounds
  concretizePtrWriteClassification concretizePtrSourceOwnership
  concretizePtrStructuralTranscript concretizePtrStructuralTrace
  concretizePtrPrefixLedger ptrDiscipline venomInst memLocDefs finite_map words list

Theorem ptr_write_offset_untainted[local]:
  taint_ok fn tn inst s /\ mem_write_ops inst = SOME ops ==>
  op_taint tn ops.iao_ofst = {}
Proof
  Cases_on `inst.inst_opcode` >> simp[mem_write_ops_def] >>
  strip_tac >> gvs[AllCaseEqs()] >>
  gvs[taint_ok_def] >> metis_tac[]
QED

Theorem ptr_historical_write_classification_static:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\
  EVERY (\f. f.fn_eom = NONE) C.ctx_functions /\ o1_ctx_shape C /\
  ctx_inst_ids_distinct C /\ callee_first names C.ctx_functions /\
  (o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\ code_layout_valid vs) /\ ptr_discipline F lo C vs /\
  ptr_stage_placements C' positions /\
  ptr_structural_transcript R vs C Ct h a ht at done tokens registry births PT TG saved entries H /\
  j < LENGTH h /\ EL j H = (tsj,rj,bj,PTj,TGj,sj,ej) /\
  mem_write_ops (EL j h).po_inst = SOME ops /\
  eval_operand ops.iao_ofst (EL j h).po_state = SOME d /\
  MEM (w2n d,len) (source_memory_write_ranges (EL j h).po_inst (EL j h).po_state) /\
  access_ok lo (EL j h).po_prov fn (EL j h).po_inst (EL j h).po_state /\
  taint_ok fn (EL j h).po_taint (EL j h).po_inst (EL j h).po_state /\
  ~in_revert_forward fn (EL j h).po_state /\ len <> 0 ==>
  (op_prov TGj ops.iao_ofst = NONE /\ op_taint (EL j h).po_taint ops.iao_ofst = {} /\
    (w2n d + len <= lo \/ dyn_floor C vs <= w2n d)) \/
  (?dv token bid db sb pb. ops.iao_ofst = Var dv /\ FLOOKUP TGj dv = SOME (token,bid) /\
    FLOOKUP (EL j h).po_prov dv = SOME (db,sb) /\
    FLOOKUP positions (Allocation bid) = SOME (pb,sb) /\
    db <= w2n d /\ w2n d + len <= db+sb /\ pb+sb < dimword(:256))
Proof
  assume_tac concretizeAnalysisMetadataScheduleTheory.concretize_o1_walk_view_mems_kept >>
  strip_tac >>
  `op_taint (EL j h).po_taint ops.iao_ofst = {}` by
    (drule_all ptr_write_offset_untainted >> simp[]) >>
  `EVERY (\f. EVERY inst_wf (fn_insts f)) C.ctx_functions` by
    (fs[o1PassContractTheory.o1_ctx_shape_def, o1PassContractTheory.o1_fn_shape_def,
        venomWfTheory.fn_inst_wf_def, fn_insts_def,
        o1PassContractTheory.fn_insts_blocks_MEM, EVERY_MEM] >> metis_tac[]) >>
  drule ptr_structural_transcript_ownership >> disch_then (qspec_then `j` mp_tac) >>
  simp[ptr_snapshot_ownership_def] >> strip_tac >>
  drule_all ptr_source_ownership_prov_erases >> strip_tac >>
  Cases_on `op_prov (EL j h).po_prov ops.iao_ofst = NONE /\ w2n d + len <= lo`
  >- (disj1_tac >> simp[] >>
      Cases_on `ops.iao_ofst` >> gvs[op_prov_def] >>
      Cases_on `FLOOKUP TGj s` >> simp[] >>
      fs[ptr_ledger_erases_def] >>
      qpat_x_assum `!v. ptr_owner_erases _ _ _ _` (qspec_then `s` mp_tac) >>
      simp[ptr_owner_erases_def] >> metis_tac[flookup_thm]) >>
  `?dv db sb. ops.iao_ofst = Var dv /\ FLOOKUP (EL j h).po_prov dv = SOME (db,sb) /\
              db <= w2n d /\ w2n d + len <= db + sb` by
    (qpat_x_assum `access_ok _ _ _ _ _` mp_tac >>
     simp[access_ok_def] >> strip_tac >>
     qpat_x_assum `!off len. MEM _ (source_memory_write_ranges _ _) /\ _ ==> _`
       (qspecl_then [`w2n d`,`len`] mp_tac) >>
     impl_tac
     >- (conj_tac >- first_assum ACCEPT_TAC >>
         conj_tac >- first_assum ACCEPT_TAC >>
         strip_tac >> fs[] >> decide_tac) >>
     strip_tac >> gvs[]) >>
  `ptr_owner_erases (dyn_floor C vs) bj (FLOOKUP TGj dv) (SOME (db,sb))` by
    (fs[ptr_ledger_erases_def] >> metis_tac[]) >>
  Cases_on `FLOOKUP TGj dv`
  >- (disj1_tac >> fs[ptr_owner_erases_def, op_prov_def] >> decide_tac) >>
  disj2_tac >> rename1 `FLOOKUP TGj dv = SOME owner` >> PairCases_on `owner` >>
  `?pb. FLOOKUP positions (Allocation owner1) = SOME (pb,sb)` by
    (`j <= j` by simp[] >>
     drule_all ptr_transcript_historical_placement_static >> metis_tac[]) >>
  imp_res_tac o1_ctx_shape_implies_o2 >>
  drule_all ptr_stage_placements_strict_bound >> strip_tac >>
  qexistsl [`dv`,`owner0`,`owner1`,`db`,`sb`,`pb`] >> simp[]
QED

Theorem ptr_historical_write_classification:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\
  EVERY (\f. f.fn_eom = NONE) C.ctx_functions /\ o1_ctx_shape C /\
  ctx_inst_ids_distinct C /\ callee_first names C.ctx_functions /\
  o1_run_state_ok vs /\ ptr_discipline F lo C vs /\
  ptr_stage_placements C' positions /\
  ptr_structural_transcript R vs C Ct h a ht at done tokens registry births PT TG saved entries H /\
  j < LENGTH h /\ EL j H = (tsj,rj,bj,PTj,TGj,sj,ej) /\
  mem_write_ops (EL j h).po_inst = SOME ops /\
  eval_operand ops.iao_ofst (EL j h).po_state = SOME d /\
  MEM (w2n d,len) (source_memory_write_ranges (EL j h).po_inst (EL j h).po_state) /\
  access_ok lo (EL j h).po_prov fn (EL j h).po_inst (EL j h).po_state /\
  taint_ok fn (EL j h).po_taint (EL j h).po_inst (EL j h).po_state /\
  ~in_revert_forward fn (EL j h).po_state /\ len <> 0 ==>
  (op_prov TGj ops.iao_ofst = NONE /\ op_taint (EL j h).po_taint ops.iao_ofst = {} /\
    (w2n d + len <= lo \/ dyn_floor C vs <= w2n d)) \/
  (?dv token bid db sb pb. ops.iao_ofst = Var dv /\ FLOOKUP TGj dv = SOME (token,bid) /\
    FLOOKUP (EL j h).po_prov dv = SOME (db,sb) /\
    FLOOKUP positions (Allocation bid) = SOME (pb,sb) /\
    db <= w2n d /\ w2n d + len <= db+sb /\ pb+sb < dimword(:256))
Proof
  rpt gen_tac >> mp_tac (SPEC_ALL ptr_historical_write_classification_static) >>
  pure_rewrite_tac[o1PassContractTheory.o1_run_state_ok_def] >>
  tautLib.TAUT_TAC
QED
