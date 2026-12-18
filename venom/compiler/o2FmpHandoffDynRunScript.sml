Theory o2FmpHandoffDynRun
Ancestors
  o2FmpHandoffDynWalk o2FmpHandoffDynTrace o2FmpHandoffDynBlock
  o2FmpHandoffDynTransfer o2FmpHandoffDynSep o2FmpHandoffFrame
  o2FmpLoweringHandoffDefs[qualified] dftGasFromListTraceDefs
  contextCodegenRel venomExecProofs venomExecSemantics venomWf venomState venomInst
  finite_map list arithmetic

Definition fmp_dyn_entered_point_def:
  fmp_dyn_entered_point fr D w tphi bb pt <=>
    enters_block fr.hfr_fn' w tphi /\
    lookup_block tphi.vs_current_bb fr.hfr_fn'.fn_blocks = SOME bb /\
    fmp_dyn_block_point fr D bb pt /\
    (tphi = pt.fdp_target \/
      ?id bound. get_instruction bb tphi.vs_inst_idx =
        SOME (mk_inst id INITIAL_FMP [Lit bound] [fr.hfr_runner]) /\
        !k. fmp_target_run k fr.hfr_target fr.hfr_fn'.fn_name tphi 1 pt.fdp_target)
End

Definition fmp_dyn_next_block_def:
  fmp_dyn_next_block fr bb fuel rest pt w <=>
    rest <> [] /\ exec_block fuel fr.hfr_target bb pt.fdp_target = OK w /\ ~w.vs_halted
End

Theorem fmp_dyn_mapped_blocks_ind:
  wf_function fr.hfr_fn' /\
  lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  (!bb d n vs rest k pt rmap.
    fmp_dyn_block_map_input fr D bb d n vs rest k pt rmap /\
    (!w. fmp_dyn_next_block fr bb n rest pt w ==>
      ?tphi ev i. enters_block fr.hfr_fn' w tphi /\ HD rest = (ev,fr.hfr_fn',i,tphi)) /\
    (!w tphi bb1 next j mapp.
      fmp_dyn_next_block fr bb n rest pt w /\
      fmp_dyn_entered_point fr D w tphi bb1 next /\ DROP j vs = rest /\
      fmp_dyn_generation_map fr next (o2FmpLoweringHandoffDefs$roots_at vs j) mapp /\
      FDOM mapp = FDOM (o2FmpLoweringHandoffDefs$roots_at vs j).re_sites ==>
      fmp_dyn_mapped_suffix fr D vs j next mapp) ==>
    fmp_dyn_mapped_suffix fr D vs k pt rmap) ==>
  !fuel d w tphi bb pt vs k rmap.
    fmp_dyn_entered_point fr D w tphi bb pt /\
    DROP k vs = o2FmpLoweringHandoffDefs$frame_visits []
      (trace_blocks [] d fuel fr.hfr_target fr.hfr_fn' w) /\
    fmp_dyn_generation_map fr pt (o2FmpLoweringHandoffDefs$roots_at vs k) rmap /\
    FDOM rmap = FDOM (o2FmpLoweringHandoffDefs$roots_at vs k).re_sites ==>
    fmp_dyn_mapped_suffix fr D vs k pt rmap
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  Induct
  >- (simp[Once trace_defs, o2FmpLoweringHandoffDefsTheory.frame_visits_def] >>
      metis_tac[fmp_dyn_mapped_suffix_end, DROP_EQ_NIL]) >>
  rpt gen_tac >> DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  Cases_on `LENGTH vs <= k` >- simp[fmp_dyn_mapped_suffix_end] >>
  qpat_assum `fmp_dyn_entered_point _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_dyn_entered_point_def]) >>
  qpat_assum `enters_block fr.hfr_fn' w tphi`
    (qx_choosel_then [`bb0`,`u`] (map_every assume_tac o CONJUNCTS) o
      REWRITE_RULE [enters_block_def]) >>
  `bb0 = bb` by
    (drule venomExecProofsTheory.eval_phis_preserves_current_bb >>
     strip_tac >> fs[]) >>
  qpat_x_assum `bb0 = bb` SUBST_ALL_TAC >>
  qabbrev_tac `r = exec_block fuel fr.hfr_target bb tphi` >>
  qabbrev_tac `rest = case r of
       OK w' => if w'.vs_halted then [] else
         o2FmpLoweringHandoffDefs$frame_visits [] (trace_blocks [] (SUC d) fuel fr.hfr_target fr.hfr_fn' w')
     | _ => []` >>
  `DROP k vs =
    o2FmpLoweringHandoffDefs$frame_visits [] (trace_block [] (SUC d) fuel fr.hfr_target fr.hfr_fn' bb tphi) ++ rest` by
    (mp_tac (Q.INST [`s` |-> `w`, `t` |-> `tphi`, `n` |-> `fuel`, `p` |-> `[]`,
        `ctx` |-> `fr.hfr_target`, `fn` |-> `fr.hfr_fn'`] fmp_dyn_trace_blocks_entered) >>
     simp[Abbr `rest`, Abbr `r`]) >>
  `rest <> [] ==> ?w'. r = OK w' /\ ~w'.vs_halted` by
    (Cases_on `r` >> simp[Abbr `rest`] >> metis_tac[]) >>
  mp_tac (Q.INST [`t` |-> `tphi`, `d` |-> `SUC d`] fmp_dyn_block_map_initial) >>
  impl_tac
  >- (simp[] >> qx_gen_tac `j` >>
      DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
      `!w'. fmp_dyn_next_block fr bb fuel rest pt w' ==>
        rest = o2FmpLoweringHandoffDefs$frame_visits [] (trace_blocks [] (SUC d) fuel fr.hfr_target fr.hfr_fn' w')` by
        (simp[fmp_dyn_next_block_def] >>
         qx_gen_tac `w'` >> DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
         `r = OK w'` by metis_tac[] >>
         qpat_x_assum `Abbrev (rest = _)` (mp_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
         qpat_assum `r = OK w'` SUBST1_TAC >>
         simp[]) >>
      qpat_assum `!bb d n vs rest k pt rmap. _`
        (qspecl_then [`bb`,`SUC d`,`fuel`,`vs`,`rest`,`j`,`pt`,`rmap`] mp_tac) >>
      impl_tac
      >- (simp[] >> conj_tac
          >- (qx_gen_tac `w'` >> strip_tac >>
              `rest = o2FmpLoweringHandoffDefs$frame_visits []
                 (trace_blocks [] (SUC d) fuel fr.hfr_target fr.hfr_fn' w')` by metis_tac[] >>
              `rest <> []` by
                qpat_assum `fmp_dyn_next_block fr bb fuel rest pt w'`
                  (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE [fmp_dyn_next_block_def]) >>
              qpat_assum `rest = _` SUBST1_TAC >>
              irule (Q.INST [`p` |-> `[]`, `d` |-> `SUC d`, `fuel` |-> `fuel`,
                `ctx` |-> `fr.hfr_target`] fmp_dyn_trace_blocks_first) >>
              metis_tac[]) >>
          rpt strip_tac >> metis_tac[]) >>
      simp[]) >>
  simp[]
QED
