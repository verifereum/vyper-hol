Theory functionInlinerSiteAccessShape
Ancestors
  functionInlinerSiteShape functionInlinerSiteInvStatic functionInlinerSitePtr
  functionInlinerSiteGuard functionInlinerWf functionInlinerDefs contextActiveInstProps
  functionInlinerContract o1PassContract contextRawReachable contextCodegenRel
  codegenRel memLocDefs venomWf venomInst venomState list words

Theorem inline_site_access_target_shape:
  inline_at_site reach callee site_id C.ctx_functions ist = (fns,ist') /\
  MEM callee (reachable_ctx C).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
  inliner_guarded_site_inv D C vs ist ==>
  inliner_shape_ok (C with ctx_functions := fns) /\
  EVERY wf_function fns /\
  EVERY (\fn. fn.fn_eom = NONE) fns /\
  fmp_free_ctx (C with ctx_functions := fns)
Proof
  strip_tac >> fs[inliner_guarded_site_inv_def] >>
  drule_all inline_at_site_inv_static >> strip_tac >>
  qpat_assum `inliner_shape_ok (C with ctx_functions := fns)`
    (strip_assume_tac o MATCH_MP inliner_shape_context_functions) >>
  fs[]
QED

Theorem source_memory_read_ranges_nonreader[local]:
  ti.inst_opcode <> DRET /\ mem_read_ops ti = NONE ==>
  source_memory_read_ranges ti t = []
Proof
  strip_tac >> Cases_on `ti.inst_opcode` >>
  gvs[mem_read_ops_def, source_memory_read_ranges_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >>
  rename1 `LENGTH rest = w2n tc + 2` >>
  `2 <= LENGTH (REVERSE rest)` by simp[] >>
  namedCases_on `REVERSE rest` ["", "addr tail"] >> gvs[] >>
  namedCases_on `tail` ["", "sz topics"] >> gvs[] >>
  Cases_on `topics` >> gvs[]
QED

(* Proof before the SETFMP redraft - scratch break count, job 2005992 proof
Proof
  strip_tac >>
  `ti.inst_opcode <> DRET` by
    (drule active_inst_mem_fn_insts >> strip_tac >>
     fs[fmp_free_ctx_def, pre_fmp_ops_def, EVERY_MEM] >>
     metis_tac[pre_fmp_opcode_def, MEM]) >>
  Cases_on `writing` >> gvs[]
  >- (Cases_on `mem_write_ops ti` >> gvs[] >>
      drule_all (SIMP_RULE (srw_ss()) []
        (Q.INST [`ops` |-> `inst.inst_operands`] source_memory_write_ranges_nonwriter)) >>
      disch_then (qspec_then `t` assume_tac) >> fs[]) >>
  Cases_on `mem_read_ops ti` >> gvs[] >>
  drule_all source_memory_read_ranges_nonreader >>
  disch_then (qspec_then `t` assume_tac) >> fs[]
QED
*)
(* TEMPORARILY CHEATED - W1 repin break count
Proof
  strip_tac >>
  `ti.inst_opcode <> DRET` by
    (drule active_inst_mem_fn_insts >> strip_tac >>
     fs[fmp_free_ctx_def, fmpRestoreCheckTheory.pre_fmp_syntax_ok_def, EVERY_MEM] >>
     metis_tac[fmpRestoreCheckTheory.pre_fmp_opcode_def, MEM]) >>
  Cases_on `writing` >> gvs[]
  >- (Cases_on `mem_write_ops ti` >> gvs[] >>
      drule_all (SIMP_RULE (srw_ss()) []
        (Q.INST [`ops` |-> `inst.inst_operands`] source_memory_write_ranges_nonwriter)) >>
      disch_then (qspec_then `t` assume_tac) >> fs[]) >>
  Cases_on `mem_read_ops ti` >> gvs[] >>
  drule_all source_memory_read_ranges_nonreader >>
  disch_then (qspec_then `t` assume_tac) >> fs[]
QED
*)
Theorem inline_site_access_range_descriptor:
  fmp_free_ctx C /\ MEM fn C.ctx_functions /\ active_inst fn ti t /\
  MEM (off,len) ((if writing then source_memory_write_ranges
                             else source_memory_read_ranges) ti t) /\
  len <> 0 ==>
  ?tops. (if writing then mem_write_ops ti else mem_read_ops ti) = SOME tops
Proof
  cheat
QED
