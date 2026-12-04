Theory functionInlinerSnapshotGraph
Ancestors
  functionInlinerSiteShape functionInlinerOrigin functionInlinerContract
  functionInlinerCtxEntryLift concretizeAnalysisOwnership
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
Theorem snapshot_rtc_bypass[local]:
  (!a b. old a b /\ ~(new a b) ==> b = k /\ !c. old k c ==> new a c) /\
  RTC old entry nm /\ nm <> k ==> RTC new entry nm
Proof
  strip_tac >>
  `!e x. RTC old e x ==> RTC new e x \/ (x = k /\ !c. old k c ==> RTC new e c)`
    by (ho_match_mp_tac RTC_INDUCT_RIGHT1 >> simp[] >>
        rpt gen_tac >> strip_tac
        >- (rename1 `RTC new e a` >> rename1 `old a b` >> Cases_on `new a b`
            >- metis_tac[RTC_CASES2] >>
            disj2_tac >> metis_tac[RTC_CASES2]) >>
        metis_tac[]) >>
  metis_tac[]
QED

Theorem snapshot_reachable_bypass[local]:
  ctx_wf G /\ ctx_wf H /\ G.ctx_entry = H.ctx_entry /\
  ctx_fn_names G = ctx_fn_names H /\
  (!a b. fn_directly_calls G a b /\ ~(fn_directly_calls H a b) ==>
         b = k /\ !c. fn_directly_calls G k c ==> fn_directly_calls H a c) /\
  fcg_is_reachable (fcg_analyze G) nm /\ nm <> k ==>
  fcg_is_reachable (fcg_analyze H) nm
Proof
  strip_tac >> drule_all fcg_analyze_reachable_sound >> strip_tac >>
  imp_res_tac fcg_analyze_reachable_in_context >>
  irule fcg_analyze_reachable_complete >>
  fs[fcg_path_def] >> metis_tac[snapshot_rtc_bypass]
QED

Theorem snapshot_replaced_lookup[local]:
  ALL_DISTINCT (MAP (\f. f.fn_name) (pre ++ caller::post)) /\
  out.fn_name = caller.fn_name ==>
  !nm. lookup_function nm (pre ++ out::post) =
       if nm = caller.fn_name then SOME out
       else lookup_function nm (pre ++ caller::post)
Proof
  strip_tac >> gen_tac >> Cases_on `nm = caller.fn_name` >> simp[]
  >- (qpat_assum `out.fn_name = caller.fn_name` (SUBST1_TAC o SYM) >>
      irule venomInstPropsTheory.lookup_function_self >> fs[MAP_APPEND]) >>
  simp[lookup_function_def, callLayoutDefsTheory.FIND_APPEND_CASE, FIND_thm]
QED

Theorem snapshot_lost_edge[local]:
  (!nm. lookup_function nm H.ctx_functions =
        if nm = caller.fn_name then SOME out
        else lookup_function nm G.ctx_functions) /\
  lookup_function caller.fn_name G.ctx_functions = SOME caller /\
  MEM selected (fn_insts caller) /\ selected.inst_id = sid /\
  selected.inst_operands = Label k::args /\ fn_inst_ids_distinct caller /\
  (!i. MEM i (fn_insts caller) /\ i.inst_opcode = INVOKE /\ i.inst_id <> sid ==>
       MEM i (fn_insts out)) /\
  fn_directly_calls G a b /\ ~(fn_directly_calls H a b) ==>
  a = caller.fn_name /\ b = k
Proof
  simp[fn_directly_calls_def] >> rpt strip_tac >>
  Cases_on `a = caller.fn_name` >> gvs[]
  >- (rename1 `MEM i (fn_insts caller)` >> Cases_on `i.inst_id = selected.inst_id`
      >- (`i = selected` by metis_tac[fn_insts_id_unique] >> gvs[]) >>
      metis_tac[]) >>
  metis_tac[]
QED

Theorem snapshot_copied_edge[local]:
  lookup_function a H.ctx_functions = SOME out /\
  lookup_function callee.fn_name G.ctx_functions = SOME callee /\
  (!i target args. MEM i (fn_insts callee) /\ i.inst_opcode = INVOKE /\
                   i.inst_operands = Label target::args ==>
       ?j args'. MEM j (fn_insts out) /\ j.inst_opcode = INVOKE /\
                 j.inst_operands = Label target::args') /\
  fn_directly_calls G callee.fn_name b ==> fn_directly_calls H a b
Proof
  rw[fn_directly_calls_def] >> gvs[] >> first_x_assum drule >> simp[]
QED

Theorem snapshot_pending_transport[local]:
  G.ctx_functions = pre ++ caller::post /\
  H.ctx_functions = pre ++ out::post /\ out.fn_name = caller.fn_name /\
  inliner_shape_ok G /\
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
    (`EVERY (o1_fn_shape (reachable_ctx G)) (reachable_ctx G).ctx_functions` by
       fs[inliner_shape_ok_def, o1_ctx_shape_def] >>
     `MEM fn.fn_name (fn_labels fn)` by metis_tac[EVERY_MEM, o1_fn_shape_name_label] >>
     drule_all_then assume_tac inliner_reachable_call_target_external >>
     metis_tac[]) >>
  fs[reachable_ctx_def, MEM_FILTER, MEM_APPEND] >>
  `fcg_is_reachable (fcg_analyze H) fn.fn_name` by metis_tac[] >>
  Cases_on `fn = caller` >> gvs[]
  >- (qexists_tac `out` >> simp[] >> metis_tac[]) >>
  qexists_tac `fn` >> simp[]
QED

(* One productive replacement removes exactly its pending occurrence. Other
   reachable functions remain reachable, possibly via a copied call edge. *)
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
  strip_tac >> qabbrev_tac `H = G with ctx_functions := fns` >> simp[] >>
  `H.ctx_functions = pre ++ out::post` by simp[Abbr `H`] >>
  `out.fn_name = caller.fn_name` by metis_tac[inline_one_site_name] >>
  drule inline_one_site_selected_call >> strip_tac >>
  `MEM caller (reachable_ctx G).ctx_functions` by
    (simp[reachable_ctx_def, MEM_FILTER, MEM_APPEND] >> metis_tac[EVERY_MEM]) >>
  `caller.fn_name <> callee.fn_name` by
    (`EVERY (o1_fn_shape (reachable_ctx G)) (reachable_ctx G).ctx_functions` by
       fs[inliner_shape_ok_def, o1_ctx_shape_def] >>
     `MEM caller.fn_name (fn_labels caller)` by metis_tac[EVERY_MEM, o1_fn_shape_name_label] >>
     drule_all_then assume_tac inliner_reachable_call_target_external >>
     metis_tac[]) >>
  conj_tac
  >- (`callee <> caller` by metis_tac[] >>
      qpat_x_assum `MEM callee (reachable_ctx G).ctx_functions` mp_tac >>
      simp[reachable_ctx_def, MEM_FILTER, MEM_APPEND] >> metis_tac[]) >>
  `ctx_wf G` by
    (pure_rewrite_tac[ctx_wf_def] >> conj_tac
     >- (pure_rewrite_tac[ctx_distinct_fn_names_def, ctx_fn_names_def] >>
         qpat_assum `inliner_shape_ok G`
           (strip_assume_tac o SIMP_RULE bool_ss [inliner_shape_ok_def, LET_THM]) >>
         first_assum ACCEPT_TAC) >>
     `ctx_has_entry (reachable_ctx G)` by
       fs[inliner_shape_ok_def, o1_ctx_shape_def, ctx_wf_def] >>
     irule ctx_has_entry_lift >> qexists_tac `reachable_ctx G` >> simp[] >>
     simp[reachable_ctx_def, MEM_FILTER]) >>
  `ctx_inst_ids_distinct G /\ fn_inst_ids_distinct caller` by
    (qpat_x_assum `inliner_shape_ok G` mp_tac >>
     simp[inliner_shape_ok_def, EVERY_MEM, wf_function_def, MEM_APPEND] >>
     metis_tac[]) >>
  `G.ctx_entry = H.ctx_entry /\ ctx_fn_names G = ctx_fn_names H` by
    simp[Abbr `H`, ctx_fn_names_def, MAP_APPEND] >>
  `ctx_wf H` by metis_tac[ctx_wf_names_entry] >>
  `(!nm. lookup_function nm H.ctx_functions =
         if nm = caller.fn_name then SOME out
         else lookup_function nm G.ctx_functions) /\
   lookup_function caller.fn_name G.ctx_functions = SOME caller /\
   lookup_function callee.fn_name G.ctx_functions = SOME callee` by
    (qpat_x_assum `ctx_wf G` mp_tac >>
     simp[ctx_wf_def, ctx_distinct_fn_names_def, ctx_fn_names_def] >> strip_tac >>
     conj_tac >- (irule snapshot_replaced_lookup >> simp[]) >>
     simp[venomInstPropsTheory.lookup_function_self, MEM_APPEND] >>
     irule venomInstPropsTheory.lookup_function_self >>
     qpat_x_assum `MEM callee (reachable_ctx G).ctx_functions` mp_tac >>
     simp[reachable_ctx_def, MEM_FILTER, MEM_APPEND]) >>
  `!nm. fcg_is_reachable (fcg_analyze H) nm ==>
        fcg_is_reachable (fcg_analyze G) nm` by
    (simp[Abbr `H`] >> metis_tac[inline_at_site_reachable_name]) >>
  `!nm. nm <> callee.fn_name /\ fcg_is_reachable (fcg_analyze G) nm ==>
        fcg_is_reachable (fcg_analyze H) nm` by
    (rpt strip_tac >> irule snapshot_reachable_bypass >> simp[] >>
     qexistsl_tac [`G`, `callee.fn_name`] >> simp[] >>
     rpt strip_tac >>
     `a = caller.fn_name /\ b = callee.fn_name` by
       (irule snapshot_lost_edge >> simp[] >>
        qexistsl_tac [`G`, `H`, `args`, `out`, `call`] >> simp[]) >>
     gvs[] >> irule snapshot_copied_edge >> simp[] >>
     qexistsl_tac [`G`, `callee`] >> simp[] >> first_assum ACCEPT_TAC) >>
  conj_tac >- metis_tac[] >>
  irule snapshot_pending_transport >>
  simp[] >> qexistsl_tac [`caller`, `out`, `post`, `pre`] >>
  simp[] >> rpt strip_tac >>
  `fn <> caller` by
    (qpat_x_assum `ctx_wf G` mp_tac >>
     simp[ctx_wf_def, ctx_distinct_fn_names_def, ctx_fn_names_def, MAP_APPEND,
          ALL_DISTINCT_APPEND, MEM_MAP, MEM_APPEND] >> metis_tac[]) >>
  `MEM fn G.ctx_functions /\ MEM caller G.ctx_functions` by simp[MEM_APPEND] >>
  metis_tac[source_instruction_owner_unique]
QED
