Theory concretizeDecodeRelocation
Ancestors
  concretizeDecodeCutGhosts concretizePtrDecodeCut concretizeDecodeTargetStop
  concretizePtrPairedPrefix concretizePtrPairedFields concretizePtrStructuralTrace
  concretizePtrStructuralTranscript concretizePtrChronologicalHistory
  concretizePtrOperationalOpcodes concretizePtrOwnershipErasure concretizePtrOpaqueRetpc
  concretizePtrRequestHistory concretizePtrValueTransport concretizePtrStagePlacements
  concretizePtrStageBounds concretizePtrPlacementBounds concretizePtrLedgerAlignment
  concretizeDecodeAnchor concretizeDecodeRun decodeAbortDefs ptrDiscipline
  o1PassContract venomPassSchedule unitMemInv venomWf venomInst venomState venomExecSemantics
  unitLabelMapIdentity concretizePtrSourceOwnership finite_map list rich_list option pred_set words arithmetic

Theorem ptr_decode_compose_lookup:
  (!site. FLOOKUP at.po_prov v = SOME site ==>
    FLOOKUP a.po_prov v = SOME site /\ FLOOKUP TG v = NONE) /\
  (!site. FLOOKUP TG v = NONE /\ FLOOKUP a.po_prov v = SOME site ==>
    FLOOKUP at.po_prov v = SOME site) /\
  lookup_var v t = OPTION_MAP (reloc_var_val at.po_prov target_move v)
    (lookup_var v at.po_state) /\
  lookup_var v at.po_state = OPTION_MAP (reloc_var_val a.po_prov layout_move v)
    (lookup_var v a.po_state) /\
  (FLOOKUP TG v = NONE ==> layout_move v = FST (THE (FLOOKUP a.po_prov v))) ==>
  lookup_var v t = OPTION_MAP (reloc_var_val a.po_prov
    (\v. if FLOOKUP TG v = NONE then target_move v else layout_move v) v)
    (lookup_var v a.po_state)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `FLOOKUP TG v` >> Cases_on `FLOOKUP a.po_prov v` >>
  Cases_on `FLOOKUP at.po_prov v` >> gvs[] >>
  Cases_on `lookup_var v a.po_state` >> gvs[reloc_var_val_def, WORD_ADD_SUB] >>
  rename1 `FLOOKUP a.po_prov v = SOME site` >> PairCases_on `site` >>
  simp[WORD_ADD_SUB]
QED

Theorem ptr_decode_reloc_ok_from_layout:
  decode_stop a.po_prov a.po_taint a.po_fn a.po_state /\
  ptr_paired_cursor lp a at /\
  active_inst a.po_fn a.po_inst a.po_state /\
  lookup_block at.po_state.vs_current_bb at.po_fn.fn_blocks = SOME bbt /\
  (!v. FLOOKUP (TG : (string, num # num) fmap) v = NONE ==>
    layout_move v = FST (THE (FLOOKUP a.po_prov v))) /\
  (!u v b sz. FLOOKUP a.po_prov u = SOME (b,sz) /\ FLOOKUP a.po_prov v = SOME (b,sz) /\
    0 < sz ==> FLOOKUP TG u = FLOOKUP TG v) /\
  (!v site. FLOOKUP at.po_prov v = SOME site ==>
    FLOOKUP a.po_prov v = SOME site /\ FLOOKUP TG v = NONE) /\
  (!v site. FLOOKUP TG v = NONE /\ FLOOKUP a.po_prov v = SOME site ==>
    FLOOKUP at.po_prov v = SOME site) /\
  (!v. ~retpc_var a.po_fn v ==> ~retpc_var at.po_fn v) /\
  (!op. op_taint at.po_taint op SUBSET op_taint a.po_taint op) /\
  (!v b sz. FLOOKUP a.po_prov v = SOME (b,sz) ==>
    (layout_move v = b \/ layout_move v + sz < dimword (:256)) /\
    (b + sz < 2 ** 254 ==> layout_move v + sz < 2 ** 254)) /\
  (!u v b sz. FLOOKUP a.po_prov u = SOME (b,sz) /\ FLOOKUP a.po_prov v = SOME (b,sz) /\
    0 < sz ==> layout_move u = layout_move v) /\
  (!v. ~retpc_var a.po_fn v /\ op_taint a.po_taint (Var v) = {} ==>
    lookup_var v at.po_state =
      OPTION_MAP (reloc_var_val a.po_prov layout_move v) (lookup_var v a.po_state)) /\
  (!v. ~retpc_var a.po_fn v /\ IS_SOME (lookup_var v a.po_state) ==>
    IS_SOME (lookup_var v at.po_state)) /\
  at.po_state.vs_labels = a.po_state.vs_labels /\
  at.po_state.vs_call_ctx = a.po_state.vs_call_ctx /\
  at.po_state.vs_returndata = a.po_state.vs_returndata /\
  at.po_state.vs_code = a.po_state.vs_code /\
  at.po_state.vs_data_section = a.po_state.vs_data_section ==>
  decode_prefix_reloc_ok at.po_prov at.po_taint at.po_fn at.po_state
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  PURE_ONCE_REWRITE_TAC [decode_prefix_reloc_ok_def] >> qexists_tac `bbt` >>
  (conj_tac >- first_assum ACCEPT_TAC) >>
  map_every qx_gen_tac [`target_move`,`t`] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `move = \v. if FLOOKUP TG v = NONE then target_move v else layout_move v` >>
  `!v b sz. FLOOKUP a.po_prov v = SOME (b,sz) ==>
    (move v = b \/ move v + sz < dimword (:256)) /\
    (b + sz < 2 ** 254 ==> move v + sz < 2 ** 254)` by
    (rpt gen_tac >> strip_tac >> Cases_on `FLOOKUP TG v`
     >- (`FLOOKUP at.po_prov v = SOME (b,sz)` by metis_tac[] >>
         qpat_assum `!v b sz. FLOOKUP at.po_prov v = SOME (b,sz) ==> _`
           (drule_then assume_tac o SPEC_ALL) >> asm_simp_tac bool_ss [Abbr `move`]) >>
     qpat_assum `!v b sz. FLOOKUP a.po_prov v = SOME (b,sz) ==>
       (layout_move v = b \/ _) /\ _` (drule_then assume_tac o SPEC_ALL) >>
     asm_simp_tac bool_ss [Abbr `move`, option_CLAUSES]) >>
  `!u v b sz. FLOOKUP a.po_prov u = SOME (b,sz) /\ FLOOKUP a.po_prov v = SOME (b,sz) /\
    0 < sz ==> move u = move v` by
    (rpt strip_tac >>
     `FLOOKUP TG u = FLOOKUP TG v` by metis_tac[] >>
     Cases_on `FLOOKUP TG v`
     >- (`FLOOKUP at.po_prov u = SOME (b,sz) /\ FLOOKUP at.po_prov v = SOME (b,sz)` by metis_tac[] >>
         simp[Abbr `move`] >> metis_tac[]) >>
     simp[Abbr `move`] >> metis_tac[]) >>
  `!v. ~retpc_var a.po_fn v ==>
    (op_taint a.po_taint (Var v) = {} ==>
     lookup_var v t = OPTION_MAP (reloc_var_val a.po_prov move v) (lookup_var v a.po_state)) /\
    (IS_SOME (lookup_var v a.po_state) ==> IS_SOME (lookup_var v t))` by
    (rpt gen_tac >> disch_tac >> conj_tac
     >- (strip_tac >>
         `op_taint at.po_taint (Var v) = {}` by metis_tac[SUBSET_EMPTY] >>
         mp_tac (Q.INST [`a` |-> `a`, `at` |-> `at`, `TG` |-> `TG`, `v` |-> `v`,
           `t` |-> `t`, `target_move` |-> `target_move`, `layout_move` |-> `layout_move`]
           (INST_TYPE [alpha |-> ``:num # num``] ptr_decode_compose_lookup)) >>
         (impl_tac >- (rpt conj_tac >> metis_tac[])) >>
         asm_simp_tac bool_ss [Abbr `move`]) >>
     metis_tac[]) >>
  mp_tac (Q.INST [`a` |-> `a`, `at` |-> `at`, `lp` |-> `lp`, `bbt` |-> `bbt`,
     `t` |-> `t`, `move` |-> `move`] ptr_decode_relocated_aligned_run) >>
  impl_tac >- (asm_simp_tac bool_ss [] >> metis_tac[]) >>
  disch_then ACCEPT_TAC
QED

Triviality ptr_decode_stop_from_anchored_prefix:
  in_decode_abort_prefix fn s /\ decode_prefix_reloc_ok G tn fn s /\
  ALL_DISTINCT (fn_labels fn) ==> decode_stop G tn fn s
Proof
  simp[decode_stop_def] >> rw[] >> irule venomExecPropsTheory.MEM_lookup_block >> fs[fn_labels_def]
QED

Theorem ptr_decode_stop_from_layout:
  decode_stop a.po_prov a.po_taint a.po_fn a.po_state /\
  ptr_paired_cursor lp a at /\
  active_inst a.po_fn a.po_inst a.po_state /\
  lookup_block at.po_state.vs_current_bb at.po_fn.fn_blocks = SOME bbt /\
  (!v. FLOOKUP (TG : (string, num # num) fmap) v = NONE ==>
    layout_move v = FST (THE (FLOOKUP a.po_prov v))) /\
  (!u v b sz. FLOOKUP a.po_prov u = SOME (b,sz) /\ FLOOKUP a.po_prov v = SOME (b,sz) /\
    0 < sz ==> FLOOKUP TG u = FLOOKUP TG v) /\
  (!v site. FLOOKUP at.po_prov v = SOME site ==>
    FLOOKUP a.po_prov v = SOME site /\ FLOOKUP TG v = NONE) /\
  (!v site. FLOOKUP TG v = NONE /\ FLOOKUP a.po_prov v = SOME site ==>
    FLOOKUP at.po_prov v = SOME site) /\
  (!v. ~retpc_var a.po_fn v ==> ~retpc_var at.po_fn v) /\
  (!op. op_taint at.po_taint op SUBSET op_taint a.po_taint op) /\
  (!v b sz. FLOOKUP a.po_prov v = SOME (b,sz) ==>
    (layout_move v = b \/ layout_move v + sz < dimword (:256)) /\
    (b + sz < 2 ** 254 ==> layout_move v + sz < 2 ** 254)) /\
  (!u v b sz. FLOOKUP a.po_prov u = SOME (b,sz) /\ FLOOKUP a.po_prov v = SOME (b,sz) /\
    0 < sz ==> layout_move u = layout_move v) /\
  (!v. ~retpc_var a.po_fn v /\ op_taint a.po_taint (Var v) = {} ==>
    lookup_var v at.po_state =
      OPTION_MAP (reloc_var_val a.po_prov layout_move v) (lookup_var v a.po_state)) /\
  (!v. ~retpc_var a.po_fn v /\ IS_SOME (lookup_var v a.po_state) ==>
    IS_SOME (lookup_var v at.po_state)) /\
  at.po_state.vs_labels = a.po_state.vs_labels /\
  at.po_state.vs_call_ctx = a.po_state.vs_call_ctx /\
  at.po_state.vs_returndata = a.po_state.vs_returndata /\
  at.po_state.vs_code = a.po_state.vs_code /\
  at.po_state.vs_data_section = a.po_state.vs_data_section /\
  in_decode_abort_prefix at.po_fn at.po_state /\
  ALL_DISTINCT (fn_labels at.po_fn) ==>
  decode_stop at.po_prov at.po_taint at.po_fn at.po_state
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  irule ptr_decode_stop_from_anchored_prefix >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [`a` |-> `a`, `at` |-> `at`, `lp` |-> `lp`, `bbt` |-> `bbt`,
    `TG` |-> `TG`, `layout_move` |-> `layout_move`] ptr_decode_reloc_ok_from_layout) >>
  asm_rewrite_tac[]
QED
