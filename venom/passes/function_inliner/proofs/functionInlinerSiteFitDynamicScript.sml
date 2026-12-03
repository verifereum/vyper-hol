Theory functionInlinerSiteFitDynamic
Ancestors
  functionInlinerSiteFitStatic functionInlinerSiteGuard functionInlinerSiteRun
  functionInlinerSiteShape functionInlinerSiteStep functionInlinerSiteRel
  functionInlinerContract frameRawProjection contextRawReachable ctxLookupAgree
  ctxLookupAgreeHelpers allocaFrontierBound
  o1PassContract o1LowerDloadOccurrence o1LowerDloadJointScalar
  frameRelocationGuardedValues ptrDiscipline pointerConfinedDefs memLocDefs
  unitShapeDefs unitTransformDefs venomWf venomInst venomExecSemantics words list

(* Reachable-context shape applies at any finite source prefix, without a
   memory invariant for source prefixes that have not yet been replayed. *)

Theorem inl_fit_raw_reachable_member:
  !vs C fn i s. raw_reachable vs C fn i s ==>
    ctx_wf C ==> MEM fn (reachable_ctx C).ctx_functions
Proof
  ho_match_mp_tac raw_reachable_ind >> rpt conj_tac >> rpt gen_tac
  >- (rpt strip_tac >> simp[reachable_ctx_def, MEM_FILTER] >>
      metis_tac[lookup_function_MEM, lookup_function_selected_name,
                fcg_analyze_entry_reachable])
  >- simp[]
  >- simp[] >>
  rpt strip_tac >>
  rename1 `decode_invoke call_inst = SOME (nm,ops)` >>
  rename1 `lookup_function nm C.ctx_functions = SOME callee` >>
  rename1 `active_inst caller call_inst _` >>
  `call_inst.inst_operands = Label nm::ops` by fs[decode_invoke_def, AllCaseEqs()] >>
  `callee.fn_name = nm /\ MEM callee C.ctx_functions` by
    metis_tac[lookup_function_MEM, lookup_function_selected_name] >>
  `MEM nm (ctx_fn_names C)` by (simp[ctx_fn_names_def, MEM_MAP] >> metis_tac[]) >>
  `MEM call_inst (fn_insts caller)` by metis_tac[active_inst_mem_fn_insts] >>
  `MEM caller (reachable_ctx C).ctx_functions` by simp[] >>
  drule_all reachable_ctx_call_target >> simp[reachable_ctx_def, MEM_FILTER]
QED
