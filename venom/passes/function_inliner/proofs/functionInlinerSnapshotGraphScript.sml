Theory functionInlinerSnapshotGraph
Ancestors
  functionInlinerCandidateReach
  functionInlinerSiteShape functionInlinerOrigin functionInlinerContract
  concretizeAnalysisOwnership
  fcgDefs fcgAnalysisProps venomInst venomWf venomFnInstsProofs
  unitShapeDefs o1PassContract o1FnScheduleDecompHelpers o1ScheduleDecompHelpers irSupply
  fmpAnalysisProps fmpLowerProps list relation

Definition pending_invoke_def:
  pending_invoke G k i <=>
    ?fn args. MEM fn (reachable_ctx G).ctx_functions /\
      MEM i (fn_insts fn) /\ i.inst_opcode = INVOKE /\
      i.inst_operands = Label k::args
End

(* An edge that was removed can still be followed past the bypassed vertex. *)
Theorem snapshot_pending_transport_at[local]:
  G.ctx_functions = pre ++ caller::post /\
  H.ctx_functions = pre ++ out::post /\ out.fn_name = caller.fn_name /\
  inliner_shape_ok_at shape G /\
  (!nm. fcg_is_reachable (fcg_analyze H) nm ==>
        fcg_is_reachable (fcg_analyze G) nm) /\
  (!nm. nm <> k /\ fcg_is_reachable (fcg_analyze G) nm ==>
        fcg_is_reachable (fcg_analyze H) nm) /\
  (!fn i. MEM fn (pre ++ post) /\ MEM i (fn_insts fn) ==> i.inst_id <> sid) /\
  (!i. MEM i (fn_insts caller) /\ i.inst_opcode = INVOKE /\ i.inst_id <> sid ==>
       MEM i (fn_insts out)) /\
  (!i args. MEM i (fn_insts out) /\ i.inst_opcode = INVOKE /\
            i.inst_operands = Label k::args ==>
       MEM i (fn_insts caller) /\ i.inst_id <> sid) ==>
  !i. pending_invoke H k i <=> pending_invoke G k i /\ i.inst_id <> sid
Proof
  simp[pending_invoke_def] >> strip_tac >> gen_tac >> eq_tac
  >- (strip_tac >> fs[reachable_ctx_def, MEM_FILTER, MEM_APPEND] >>
      rename1 `MEM i (fn_insts fn)` >>
      Cases_on `fn = out` >> gvs[]
      >- (qpat_assum `!i args. _ ==> _` (drule_all_then strip_assume_tac) >>
          qexists_tac `caller` >> simp[] >> metis_tac[]) >>
      (conj_tac >- (qexists_tac `fn` >> simp[] >> metis_tac[])) >>
      metis_tac[]) >>
  strip_tac >>
  `fn.fn_name <> k` by
    metis_tac[inliner_reachable_call_target_not_self_at] >>
  fs[reachable_ctx_def, MEM_FILTER, MEM_APPEND] >>
  `fcg_is_reachable (fcg_analyze H) fn.fn_name` by metis_tac[] >>
  Cases_on `fn = caller` >> gvs[]
  >- (qexists_tac `out` >> simp[] >> metis_tac[]) >>
  qexists_tac `fn` >> simp[]
QED

(* One productive replacement removes exactly its pending occurrence. Other
   reachable functions remain reachable, possibly via a copied call edge. *)
Theorem inline_at_site_snapshot_transport_at:
  inline_at_site reach callee sid G.ctx_functions ist = (fns,ist') /\
  G.ctx_functions = pre ++ caller::post /\ fns = pre ++ out::post /\
  inline_one_site caller callee sid ist = SOME (out,ist') /\
  MEM caller.fn_name reach /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze G) nm) reach /\
  inliner_shape_ok_at shape G /\ MEM callee (reachable_ctx G).ctx_functions /\
  (!i. MEM i (fn_insts caller) /\ i.inst_opcode = INVOKE /\ i.inst_id <> sid ==>
       MEM i (fn_insts out)) /\
  (!i args. MEM i (fn_insts out) /\ i.inst_opcode = INVOKE /\
            i.inst_operands = Label callee.fn_name::args ==>
       MEM i (fn_insts caller) /\ i.inst_id <> sid) /\
  (!i target args. MEM i (fn_insts callee) /\ i.inst_opcode = INVOKE /\
                   i.inst_operands = Label target::args ==>
       ?j args'. MEM j (fn_insts out) /\ j.inst_opcode = INVOKE /\
                 j.inst_operands = Label target::args') ==>
  MEM callee (G with ctx_functions := fns).ctx_functions /\
  (!nm. nm <> callee.fn_name ==>
        (fcg_is_reachable (fcg_analyze (G with ctx_functions := fns)) nm <=>
         fcg_is_reachable (fcg_analyze G) nm)) /\
  (!i. pending_invoke (G with ctx_functions := fns) callee.fn_name i <=>
       pending_invoke G callee.fn_name i /\ i.inst_id <> sid)
Proof
  strip_tac >> qabbrev_tac `H = G with ctx_functions := fns` >> simp[] >>
  `H.ctx_functions = pre ++ out::post` by simp[Abbr `H`] >>
  `out.fn_name = caller.fn_name` by metis_tac[inline_one_site_name] >>
  drule inline_one_site_selected_call >> strip_tac >>
  `MEM caller (reachable_ctx G).ctx_functions` by
    (simp[reachable_ctx_def, MEM_FILTER, MEM_APPEND] >> metis_tac[EVERY_MEM]) >>
  `caller.fn_name <> callee.fn_name` by
    metis_tac[inliner_reachable_call_target_not_self_at] >>
  conj_tac
  >- (`callee <> caller` by metis_tac[] >>
      qpat_x_assum `MEM callee (reachable_ctx G).ctx_functions` mp_tac >>
      simp[reachable_ctx_def, MEM_FILTER, MEM_APPEND] >> metis_tac[]) >>
  `ctx_wf G` by metis_tac[inliner_shape_ctx_wf_at] >>
  `ctx_inst_ids_distinct G /\ fn_inst_ids_distinct caller` by
    (qpat_x_assum `inliner_shape_ok_at shape G` mp_tac >>
     Cases_on `shape` >>
     simp[o2FunctionInlinerContractTheory.inliner_shape_ok_at_def,
          inliner_shape_ok_def, EVERY_MEM, wf_function_def, MEM_APPEND] >>
     metis_tac[]) >>
  `!nm. nm <> callee.fn_name ==>
       (fcg_is_reachable (fcg_analyze H) nm <=> fcg_is_reachable (fcg_analyze G) nm)` by
    (rpt strip_tac >> simp[Abbr `H`] >> irule inline_at_site_reachable_other_at >>
     metis_tac[]) >>
  `!nm. fcg_is_reachable (fcg_analyze H) nm ==>
        fcg_is_reachable (fcg_analyze G) nm` by
    (simp[Abbr `H`] >> metis_tac[inline_at_site_reachable_name_at]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  `!fn i. MEM fn (pre ++ post) /\ MEM i (fn_insts fn) ==> i.inst_id <> sid` by
    (rpt strip_tac >>
     `fn <> caller` by
       (`ALL_DISTINCT (MAP (\g. g.fn_name) (pre ++ caller::post))` by
          (qpat_assum `G.ctx_functions = _` (fn eq =>
            qpat_assum `ctx_wf G`
              (ACCEPT_TAC o PURE_REWRITE_RULE [eq, GSYM APPEND_ASSOC, APPEND] o CONJUNCT1 o
               PURE_REWRITE_RULE [ctx_wf_def, ctx_distinct_fn_names_def, ctx_fn_names_def]))) >>
        strip_tac >> fs[MAP_APPEND, ALL_DISTINCT_APPEND, MEM_MAP] >> metis_tac[]) >>
     `MEM fn G.ctx_functions /\ MEM caller G.ctx_functions` by fs[MEM_APPEND] >>
     metis_tac[source_instruction_owner_unique]) >>
  mp_tac (Q.INST [`k` |-> `callee.fn_name`] (SPEC_ALL snapshot_pending_transport_at)) >>
  simp[] >> disch_then match_mp_tac >>
  qpat_assum `!fn i. MEM fn (pre ++ post) /\ _ ==> _`
    (ACCEPT_TAC o REWRITE_RULE [MEM_APPEND])
QED

Theorem inline_at_site_snapshot_transport:
  inline_at_site reach callee sid G.ctx_functions ist = (fns,ist') /\
  G.ctx_functions = pre ++ caller::post /\ fns = pre ++ out::post /\
  inline_one_site caller callee sid ist = SOME (out,ist') /\
  MEM caller.fn_name reach /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze G) nm) reach /\
  inliner_shape_ok G /\ MEM callee (reachable_ctx G).ctx_functions /\
  (!i. MEM i (fn_insts caller) /\ i.inst_opcode = INVOKE /\ i.inst_id <> sid ==>
       MEM i (fn_insts out)) /\
  (!i args. MEM i (fn_insts out) /\ i.inst_opcode = INVOKE /\
            i.inst_operands = Label callee.fn_name::args ==>
       MEM i (fn_insts caller) /\ i.inst_id <> sid) /\
  (!i target args. MEM i (fn_insts callee) /\ i.inst_opcode = INVOKE /\
                   i.inst_operands = Label target::args ==>
       ?j args'. MEM j (fn_insts out) /\ j.inst_opcode = INVOKE /\
                 j.inst_operands = Label target::args') ==>
  MEM callee (G with ctx_functions := fns).ctx_functions /\
  (!nm. nm <> callee.fn_name ==>
        (fcg_is_reachable (fcg_analyze (G with ctx_functions := fns)) nm <=>
         fcg_is_reachable (fcg_analyze G) nm)) /\
  (!i. pending_invoke (G with ctx_functions := fns) callee.fn_name i <=>
       pending_invoke G callee.fn_name i /\ i.inst_id <> sid)
Proof
  ACCEPT_TAC (REWRITE_RULE [o2FunctionInlinerContractTheory.inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inline_at_site_snapshot_transport_at))
QED
