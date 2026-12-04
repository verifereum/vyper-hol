Theory functionInlinerDallocaFold
Ancestors
  functionInlinerSiteShape functionInlinerOrigin functionInlinerDefs
  ptrDiscipline venomInst list pair

Theorem inline_at_site_retains_outside_dalloca[local]:
  inline_at_site reach callee site C.ctx_functions ist = (fns',ist') /\
  ctx_has_dalloca (remove_function callee.fn_name C) ==>
  ctx_has_dalloca (remove_function callee.fn_name (C with ctx_functions := fns'))
Proof
  strip_tac >> drule inline_at_site_split >> strip_tac >> gvs[] >>
  rename1 `inline_one_site caller callee site ist = SOME (out,ist')` >>
  `out.fn_name = caller.fn_name` by metis_tac[inline_one_site_name] >>
  qpat_x_assum `ctx_has_dalloca _` mp_tac >>
  Cases_on `caller.fn_name = callee.fn_name` >>
  simp[ctx_has_dalloca_def, remove_function_def, FILTER_APPEND_DISTRIB, EXISTS_APPEND] >>
  strip_tac >> simp[] >>
  `ctx_has_dalloca (C with ctx_functions := [caller])` by simp[ctx_has_dalloca_def] >>
  `inline_at_site reach callee site (C with ctx_functions := [caller]).ctx_functions ist =
     ([out],ist')` by simp[inline_at_site_def] >>
  drule_all inline_at_site_has_dalloca >> simp[ctx_has_dalloca_def]
QED

Theorem inline_at_site_retains_callee[local]:
  inline_at_site reach callee site fns ist = (fns',ist') /\
  (!id st. inline_one_site callee callee id st = NONE) /\
  (!fn. MEM fn fns /\ fn.fn_name = callee.fn_name ==> fn = callee) /\
  MEM out fns' /\ out.fn_name = callee.fn_name ==>
  out = callee
Proof
  strip_tac >> drule_all inline_at_site_function_origin >>
  strip_tac >> metis_tac[optionTheory.NOT_SOME_NONE]
QED

(* The accumulator need not maintain a sound call graph: a failed site is
   harmless, and a successful site changes just one named function. *)
Theorem inline_site_fold_dalloca_witness:
  !sites reach callee C ist fns' ist'.
    FOLDL (\(fns,st) site. inline_at_site reach callee site.inst_id fns st)
      (C.ctx_functions,ist) sites = (fns',ist') ==>
    (ctx_has_dalloca (remove_function callee.fn_name C) ==>
     ctx_has_dalloca (remove_function callee.fn_name (C with ctx_functions := fns'))) /\
    (((!id st. inline_one_site callee callee id st = NONE) /\
      (!fn. MEM fn C.ctx_functions /\ fn.fn_name = callee.fn_name ==> fn = callee)) ==>
     !fn. MEM fn fns' /\ fn.fn_name = callee.fn_name ==> fn = callee)
Proof
  Induct >> simp[UNCURRY] >> rpt gen_tac >>
  Cases_on `inline_at_site reach callee h.inst_id C.ctx_functions ist` >>
  rename1 `inline_at_site _ _ _ _ _ = (mid,st)` >> strip_tac >>
  first_x_assum (qspecl_then [`reach`, `callee`, `C with ctx_functions := mid`,
                             `st`, `fns'`, `ist'`] mp_tac) >>
  simp[] >> strip_tac >> conj_tac
  >- metis_tac[inline_at_site_retains_outside_dalloca] >>
  strip_tac >>
  `!fn. MEM fn mid /\ fn.fn_name = callee.fn_name ==> fn = callee` by
    (rpt strip_tac >> drule inline_at_site_retains_callee >> simp[]) >>
  qpat_x_assum `_ /\ (!fn. MEM fn mid /\ _ ==> _) ==> _` mp_tac >> simp[]
QED
