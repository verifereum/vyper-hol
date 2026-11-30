(* The companion prefix judgment observes storage outcomes, not return values. *)
Theory s1PrefixTracePreservingBind
Ancestors
  s1PrefixDefs vyperState

Theorem gas_prefix_full_bind_trace_preserving:
  gas_prefix_full (DF,lo,explicit,ctx,func,PG) cx st0 source (es,s,G,tn) /\
  (!v st res ee. next v st = (res,ee) ==> ee.storage_trace = st.storage_trace) ==>
  gas_prefix_full (DF,lo,explicit,ctx,func,PG) cx st0 (bind source next) (es,s,G,tn)
Proof
  rewrite_tac[gas_prefix_full_def] >> strip_tac >>
  qexists_tac `marks` >> conj_tac
  >- metis_tac[] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `bind source next _ = _` mp_tac >>
  simp[Once bind_def, pairTheory.ELIM_UNCURRY] >>
  Cases_on `source (es with gas_obs := gas_explicit marks s.vs_gas_readings ++ tail)` >>
  rename1 `source _ = (ans,cut)` >>
  Cases_on `ans` >> simp[] >> strip_tac
  >- (qpat_x_assum `!v st res ee. _` (drule_then assume_tac) >>
      fs[] >> metis_tac[]) >>
  gvs[] >> metis_tac[]
QED
