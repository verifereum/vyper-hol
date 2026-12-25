Theory o2LoadElimValueOriginScratch
Ancestors
  loadElimDefs loadElimTransferProvenance loadElimRoundNames
  loadElimConvergence loadElimLatticeSoundHelpers
  dfAnalyzeDefs venomInst venomWf finite_map list

Overload "le_origin_supported"[local] = ``
  \ctx fn ll. !k ops v.
    FLOOKUP (unwrap_load_lattice ll) k = SOME ops /\ MEM v ops ==>
    ?i. MEM i (fn_insts fn) /\ le_transfer_generates ctx i k v``

Theorem le_origin_supported_transfer[local]:
  MEM i (fn_insts fn) /\ le_origin_supported ctx fn ll ==>
  le_origin_supported ctx fn (load_transfer ctx i ll)
Proof
  simp[] >> rpt strip_tac >> drule le_transfer_lookup_origin >>
  strip_tac >> gvs[] >> metis_tac[MEM]
QED

Theorem le_origin_supported_join[local]:
  le_origin_supported ctx fn a /\ le_origin_supported ctx fn b ==>
  le_origin_supported ctx fn (load_join a b)
Proof
  Cases_on `a` >> Cases_on `b` >>
  simp[load_join_def, unwrap_load_lattice_def] >>
  rpt strip_tac >> drule load_join_raw_lookup >> strip_tac >>
  gvs[] >> metis_tac[mem_operand_list_union]
QED

Theorem le_origin_invariant_premises[local]:
  le_origin_supported ctx fn NONE /\ le_origin_supported ctx fn (SOME FEMPTY) /\
  (!a b. le_origin_supported ctx fn a /\ le_origin_supported ctx fn b ==>
    le_origin_supported ctx fn (load_join a b)) /\
  (!i ll. MEM i (fn_insts fn) /\ le_origin_supported ctx fn ll ==>
    le_origin_supported ctx fn (load_transfer ctx i ll))
Proof
  conj_tac >- simp[unwrap_load_lattice_def] >>
  conj_tac >- simp[unwrap_load_lattice_def] >>
  conj_tac
  >- (rpt gen_tac >> MATCH_ACCEPT_TAC le_origin_supported_join) >>
  rpt gen_tac >> MATCH_ACCEPT_TAC le_origin_supported_transfer
QED

Theorem le_analysis_value_origin:
  wf_function fn ==>
  (!lbl bb n k ops v. lookup_block lbl fn.fn_blocks = SOME bb /\
     n <= LENGTH bb.bb_instructions /\
     FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx fn) lbl n)) k = SOME ops /\
     MEM (Var v) ops ==> ?i. MEM i (fn_insts fn) /\ le_transfer_generates ctx i k (Var v)) /\
  (!lbl k ops v.
     FLOOKUP (unwrap_load_lattice (df_boundary NONE (load_analyze ctx fn) lbl)) k = SOME ops /\
     MEM (Var v) ops ==> ?i. MEM i (fn_insts fn) /\ le_transfer_generates ctx i k (Var v))
Proof
  strip_tac >> conj_tac
  >- (qx_genl_tac [`lbl`, `bb`, `n`, `k`, `ops`, `v`] >> strip_tac >>
      mp_tac (Q.INST [`P` |-> `le_origin_supported ctx fn`, `fn` |-> `fn`,
        `ctx` |-> `ctx`, `lbl` |-> `lbl`, `bb` |-> `bb`, `n` |-> `n`]
        le_analyze_all_point_invariant) >>
      impl_tac >- (simp[] >> ACCEPT_TAC le_origin_invariant_premises) >>
      BETA_TAC >> disch_then (qspecl_then [`k`, `ops`, `Var v`] mp_tac) >> simp[]) >>
  mp_tac (Q.INST [`accepts` |-> `le_origin_supported ctx fn`, `fn` |-> `fn`,
    `ctx` |-> `ctx`] le_analyze_invariant) >>
  impl_tac >- (simp[] >> ACCEPT_TAC le_origin_invariant_premises) >>
  BETA_TAC >> disch_then (assume_tac o CONJUNCT1) >> metis_tac[]
QED
