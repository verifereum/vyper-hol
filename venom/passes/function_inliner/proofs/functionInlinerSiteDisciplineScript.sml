Theory functionInlinerSiteDiscipline
Ancestors
  functionInlinerSiteReach functionInlinerSiteInv functionInlinerSitePtr
  functionInlinerSiteGuard functionInlinerSiteInvStatic
  functionInlinerSiteGuardedMemory functionInlinerSiteGuardedOffsets
  functionInlinerSiteGuardedTaint
  functionInlinerSiteAccessShape functionInlinerSiteAccessAllocation
  functionInlinerSiteAccessTransport functionInlinerSiteAccessComparison
  functionInlinerSiteAccessWindow frameRelocationCleanOperands
  unitTransformDefs contextCodegenRel
  codegenRel venomInst
  functionInlinerDefs functionInlinerContract o1PassContract ptrDiscipline
  unitMemInv lowerDloadDefs fcgDefs list

Theorem inline_site_guarded_access:
  !D C vs reach callee site_id ist fns ist' lo.
    inline_at_site reach callee site_id C.ctx_functions ist = (fns, ist') /\
    MEM callee (reachable_ctx C).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_guarded_site_inv D C vs ist /\
    fixed_region_reserved lo C /\ inliner_guarded_access lo C vs ==>
    inliner_guarded_access lo (C with ctx_functions := fns) vs
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all inline_site_access_target_shape >> strip_tac >>
  `lo <= vs.vs_alloca_next` by fs[inliner_guarded_access_def] >>
  `vs.vs_allocas = FEMPTY` by fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  (* Establish taint outside the window first: the copy head feeds window taint. *)
  `!stk PG G tn fn inst s.
     inliner_checked_reachable vs (C with ctx_functions := fns) stk PG G tn fn inst s /\
     inliner_headroom_at (C with ctx_functions := fns) s /\
     ~cut_safe_decode_stop G tn fn s /\ ~inliner_cut_safe_window fn s ==>
     taint_ok fn tn inst s` by
    (rpt gen_tac >> strip_tac >> drule_then assume_tac inliner_checked_reachable_guarded >>
     drule_all guarded_frame_reachable_members >> strip_tac >>
     `wf_function fn` by fs[EVERY_MEM] >>
     `!off len. MEM (off,len) (source_memory_read_ranges inst s) /\ len <> 0 ==>
        (~in_revert_forward fn s \/ ~rfp_cut_safe_at fn s) /\
        ?ops. mem_read_ops inst = SOME ops` by
       (rpt gen_tac >> strip_tac >> conj_tac
        >- (drule_all inl_cut_safe_window_checked_read >> simp[]) >>
        drule_all (SRULE [] (Q.INST [`writing` |-> `F`]
                              (SPEC_ALL inline_site_access_range_descriptor))) >> simp[]) >>
     drule_all inline_site_taint_outside_window >> simp[]) >>
  simp[inliner_guarded_access_def] >> rpt gen_tac >> disch_tac >>
  drule_all inl_guarded_prefix_allocas >> strip_tac >> simp[] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all guarded_frame_reachable_members >> strip_tac >>
  `wf_function fn` by fs[EVERY_MEM] >>
  Cases_on `inliner_cut_safe_window fn s`
  >- (`taint_ok fn tn inst s` by
       (irule inl_guarded_window_taint >> simp[] >>
        qexistsl_tac [`C with ctx_functions := fns`, `G`, `PG`, `stk`, `vs`] >>
        simp[] >> rpt strip_tac >>
        rename1 `copy.inst_opcode = RETURNDATACOPY` >>
        `~cut_safe_decode_stop G' tn' fn' s'` by
          (drule_then assume_tac inliner_checked_reachable_guarded >>
           drule_then assume_tac guarded_frame_reachable_plain >>
           drule inliner_nonwindow_checked_reach >>
           simp[decodeAbortDefsTheory.pure_decode_opcode_def,
                decodeAbortDefsTheory.operand_only_opcode_def]) >>
        qpat_assum `!a b c d e i t. inliner_checked_reachable vs _ a b c d e i t /\
             _ /\ _ /\ _ ==> taint_ok _ _ _ _`
          (fn th => drule_all th >> strip_tac) >>
        `~MEM copy.inst_opcode [ASSIGN; MUL; SHL; SHR; SAR; MSTORE; SSTORE; TSTORE; ISTORE]`
          by simp[] >>
        drule_all taint_ok_operand_exclusion >> simp[]) >>
      drule_all inl_cut_safe_window_cases >> strip_tac >>
      simp[access_ok_def, source_memory_read_ranges_def, source_memory_write_ranges_def]) >>
  `taint_ok fn tn inst s` by (first_x_assum irule >> metis_tac[]) >>
  simp[] >>
  `!ctx a b c d e i t op b0 z.
     guarded_frame_reachable vs ctx a b c d e i t /\
     op_prov c op = SOME (b0,z) ==> b0 + z < dimword (:256)` by
    (rpt gen_tac >> strip_tac >> drule_all inl_guarded_prov_endpoint >> simp[]) >>
  (* Use one interval argument for both read and write descriptors. *)
  `!writing off len.
      (~in_revert_forward fn s \/ ~rfp_cut_safe_at fn s) /\
      MEM (off,len) ((if writing then source_memory_write_ranges
                                 else source_memory_read_ranges) inst s) /\
      len <> 0 /\ (lo < off + len \/
        ?ops. (if writing then mem_write_ops inst else mem_read_ops inst) = SOME ops /\
              op_prov G ops.iao_ofst <> NONE) ==>
      ?ops v b sz. (if writing then mem_write_ops inst else mem_read_ops inst) = SOME ops /\
        ops.iao_ofst = Var v /\ FLOOKUP G v = SOME (b,sz) /\ b <= off /\ off + len <= b + sz` by
    (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
     drule_all inline_site_access_range_descriptor >>
     disch_then (qx_choose_then `ops` assume_tac) >> qexists_tac `ops` >> simp[] >>
     `lo < off + len \/ op_prov G ops.iao_ofst <> NONE` suffices_by
       (disch_tac >> drule_all inline_site_checked_range_back >> simp[]) >> fs[]) >>
  (* The comparison clause is the same with or without the block list. *)
  `!g. (~in_revert_forward g s ==> ~in_revert_forward fn s \/ ~rfp_cut_safe_at fn s) ==>
       access_ok lo G g inst s` by
    (qx_gen_tac `g` >> disch_tac >> pure_rewrite_tac[access_ok_def] >>
     reverse conj_tac
     >- (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
         drule_all inline_site_comparison_back >> simp[]) >>
     strip_tac >>
     qpat_x_assum `~in_revert_forward g s ==> _` drule >> disch_tac >>
     qpat_assum `!writing off len. _ ==> ?ops v b sz. _`
       (fn th => mp_tac (Q.SPEC `T` th) >> mp_tac (Q.SPEC `F` th)) >>
     simp[] >> rpt disch_tac >> conj_tac >> first_assum ACCEPT_TAC) >>
  conj_tac >- (first_assum irule >> simp[]) >>
  strip_tac >> first_assum irule >> simp[]
QED

Theorem inline_site_fixed_region_reserved:
  !lo C fns.
    fixed_region_reserved lo C ==>
    fixed_region_reserved lo (C with ctx_functions := fns)
Proof
  simp[fixed_region_reserved_def]
QED

Theorem inline_site_guarded_inv:
  !D C vs reach callee site_id ist fns ist'.
    inline_at_site reach callee site_id C.ctx_functions ist = (fns, ist') /\
    MEM callee (reachable_ctx C).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_guarded_site_inv D C vs ist ==>
    inliner_guarded_site_inv D (C with ctx_functions := fns) vs ist'
Proof
  rpt gen_tac >> strip_tac >>
  qpat_assum `inliner_guarded_site_inv _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inliner_guarded_site_inv_def]) >>
  drule_all_then strip_assume_tac inline_at_site_inv_static >>
  drule_all_then assume_tac inline_site_guarded_access >>
  drule_all_then assume_tac inline_site_guarded_taint_transport >>
  Q.SUBGOAL_THEN `?P. EVERY (fn_ptr_ok P) (C with ctx_functions := fns).ctx_functions` assume_tac
  >- (qexists `P` >> simp[EVERY_MEM] >> rpt strip_tac >>
     qpat_assum `EVERY (\fn. fn_ptr_ok P fn /\ _) fns`
       (drule_then (ACCEPT_TAC o CONJUNCT1) o SIMP_RULE bool_ss [EVERY_MEM])) >>
  `!stk PG G tn fn inst s.
     guarded_frame_reachable vs (C with ctx_functions := fns) stk PG G tn fn inst s ==>
     s.vs_alloca_next < dimword (:256) /\
     w2n s.vs_initial_fmp <= w2n s.vs_fmp` by
    (rpt gen_tac >> strip_tac >>
     drule_all guarded_site_frame_memory_ok >> simp[]) >>
  `!stk PG G tn fn inst s.
     inliner_checked_reachable vs (C with ctx_functions := fns) stk PG G tn fn inst s /\
     inliner_headroom_at (C with ctx_functions := fns) s ==>
     inst_mem_ok_in_fn fn inst s /\
     (inst_mem_below_frontiers inst s \/ in_revert_forward fn s \/
      cut_safe_decode_read_at fn inst s) /\
     dload_offset_ok (C with ctx_functions := fns) fn inst s` by
    (rpt gen_tac >> strip_tac >>
     rename1 `inliner_checked_reachable vs _ stk PG G tn live_fn inst s` >>
     drule_all_then assume_tac inline_site_guarded_dload_offset_ok >>
     drule_then assume_tac inliner_checked_reachable_guarded >>
     `inst_mem_below_frontiers inst s \/ in_revert_forward live_fn s \/
      cut_safe_decode_read_at live_fn inst s` by
       (Cases_on `cut_safe_decode_stop G tn live_fn s`
        >- (drule_all guarded_frame_reachable_members >> strip_tac >>
            drule_all guarded_decode_stop_memory >> metis_tac[]) >>
        drule_all guarded_site_frame_memory_ok >> metis_tac[]) >>
     fs[inst_mem_ok_in_fn_def, in_revert_forward_def, cut_safe_decode_read_at_def] >>
     metis_tac[]) >>
  rewrite_tac[inliner_guarded_site_inv_def] >> asm_rewrite_tac[] >>
  simp[] >> conj_tac
  >- (qexists `lo` >> simp[inline_site_fixed_region_reserved]) >>
  qexistsl_tac [`P`, `W'`] >> fs[]
QED
