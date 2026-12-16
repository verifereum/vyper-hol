Theory gasFocusConcretizeHistoryFmp
Ancestors
  decodeStopReach[qualified]
  concretizePtrCoverageStaticMem concretizePtrChronologicalHistory
  concretizePtrOperationalOpcodes gasFocusChronologicalCut
  concretizeLayoutCutSafe o1SafeUpto venomExecSemantics venomExecProofs
  venomWf venomState venomInst memLocDefs list finite_map

(* Earlier observations stay in the current gas cut: monotonic remaining
   readings are used backwards, never restored from a saved caller. *)
Theorem ptr_focus_coverage_history_fmp:
  !vs0 ctx h a. ptr_chrono_history vs0 ctx h a ==>
    gas_cut n vs0 a.po_state /\
    EVERY (\g. ALL_DISTINCT (fn_labels g)) ctx.ctx_functions /\
    (!ht at. ptr_chrono_history vs0 ctx ht at /\ gas_cut n vs0 at.po_state ==>
       w2n at.po_state.vs_initial_fmp <= w2n at.po_state.vs_fmp \/
       (?bb i j. lookup_block at.po_state.vs_current_bb at.po_fn.fn_blocks = SOME bb /\
         revert_forward_pair bb i j /\
         i < at.po_state.vs_inst_idx /\ at.po_state.vs_inst_idx <= j) \/
       EXISTS (\x. decode_stop x.po_prov x.po_taint x.po_fn x.po_state) (FRONT ht)) ==>
    w2n a.po_state.vs_initial_fmp <= w2n a.po_state.vs_fmp
Proof
  rpt gen_tac >> strip_tac >> strip_tac >>
  drule (Q.INST [`guard` |-> `\x. gas_cut n vs0 x.po_state`]
    ptr_coverage_history_fmp_while) >>
  simp[] >> disch_then (qspecl_then [`vs0`, `n`] irule) >>
  simp[] >> qexists_tac `n` >> simp[] >>
  rpt strip_tac >> drule ptr_chrono_step_readings_le >>
  metis_tac[gas_cut_readings_mono]
QED
