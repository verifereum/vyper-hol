Theory gasOutcomeFullReferenceMods
Ancestors
  gasOutcomeFullBindMods gasExemptCertMods gasSummary
  targetPlaceSimCasesBase vyperStorageTrace vyperInterpreter vyperState
  vyperValue vyperAST list pair sum

(* The exemption rules can sequence lists of eval_results.  Encode a
 * reference as such a list solely to apply that rule; no source or
 * compiler behavior depends on the encoding. *)
Theorem append_reference_exempt_encoding[local]:
  !source : evaluation_state -> (eval_result # (eval_result # subscript) list) evaluation_result.
  ?encoded : evaluation_state -> eval_result list evaluation_result.
  ?encode decode.
    (!k : (eval_result # (eval_result # subscript) list) ->
          evaluation_state -> unit evaluation_result.
      bind encoded (k o decode) = bind source k) /\
    ignore_bind encoded (return ()) = ignore_bind source (return ()) /\
    (!ctx func es s left ref mid t.
      gas_marked_exec T (ctx,func) source (es,s) left (INL ref) mid (OK t) ==>
      gas_marked_exec T (ctx,func) encoded (es,s) left (INL (encode ref)) mid (OK t)) /\
    (!r. decode (encode r) = r)
Proof
  gen_tac >>
  qabbrev_tac `sel = \s. case s of ValueSubscript v => Value (ArrayV (TupleV [v]))
                                   | AttrSubscript id => Value (StringV id)` >>
  qabbrev_tac `encs = \xs. FLAT (MAP (\p. [FST p;sel (SND p)]) xs)` >>
  `!x y. sel x = sel y ==> x = y` by
    (Cases >> Cases >> simp[Abbr `sel`]) >>
  `!xs ys. encs xs = encs ys ==> xs = ys` by
    (simp[Abbr `encs`] >> Induct >> Cases_on `ys` >> simp[] >>
     metis_tac[pairTheory.PAIR_FST_SND_EQ]) >>
  qabbrev_tac `ref_encode = \(p,xs). p::encs xs` >>
  `!x y. ref_encode x = ref_encode y ==> x = y` by
    (Cases >> Cases >> simp[Abbr `ref_encode`] >> metis_tac[]) >>
  qabbrev_tac `ref_decode = \xs. @r. ref_encode r = xs` >>
  `!r. ref_decode (ref_encode r) = r` by
    (simp[Abbr `ref_decode`] >> metis_tac[SELECT_AX]) >>
  qabbrev_tac `encoded = bind source (return o ref_encode)` >>
  qexistsl_tac [`encoded`,`ref_encode`,`ref_decode`] >> simp[] >>
  conj_tac >- (simp[Abbr `encoded`, FUN_EQ_THM] >> gen_tac >> qx_gen_tac `st` >>
    Cases_on `source st` >> rename1 `source st = (res,st')` >>
    Cases_on `res` >> simp[bind_def,return_def]) >>
  conj_tac >- (simp[Abbr `encoded`, FUN_EQ_THM] >> qx_gen_tac `st` >>
    Cases_on `source st` >> rename1 `source st = (res,st')` >>
    Cases_on `res` >> simp[bind_def,ignore_bind_def,return_def]) >>
  rpt gen_tac >>
  simp[gasSummaryTheory.gas_marked_exec_def, Abbr `encoded`] >>
  strip_tac >> simp[Once bind_def,return_def]
QED

Theorem append_reference_bind_exempt[local]:
  gas_marked_exec T (ctx,func) (eval_target_reference cx bt)
    (es,s) left (INL ref) mid (OK t) /\
  gas_exempt_cert_mods T mods (ctx,func) (k ref)
    (mid with gas_obs := [],t) right (err,ee) (leaf,stop) ==>
  gas_exempt_cert_mods T mods (ctx,func) (bind (eval_target_reference cx bt) k)
    (es,s) (left ++ right) (err,ee) (leaf,stop)
Proof
  strip_tac >>
  qspec_then `eval_target_reference cx bt` strip_assume_tac append_reference_exempt_encoding >>
  qpat_assum `!cont. bind _ (cont o _) = _`
    (qspec_then `k` (fn th => pure_once_rewrite_tac[GSYM th])) >>
  irule gasExemptCertModsTheory.gas_exempt_cert_mods_bind_results >>
  qexistsl_tac [`mid`,`t`,`encode ref`] >> simp[]
QED

Theorem append_reference_error_exempt[local]:
  gas_exempt_cert_mods T mods (ctx,func)
    (ignore_bind (eval_target_reference cx bt) (return ())) (es,s) marks (err,ee) (leaf,stop) ==>
  gas_exempt_cert_mods T mods (ctx,func)
    (bind (eval_target_reference cx bt) (\r. ignore_bind (next r) (return ())))
    (es,s) marks (err,ee) (leaf,stop)
Proof
  strip_tac >>
  qspec_then `eval_target_reference cx bt` strip_assume_tac append_reference_exempt_encoding >>
  qpat_assum `!k. bind _ _ = bind _ _` (fn th => pure_once_rewrite_tac[GSYM th]) >>
  irule gasExemptCertModsTheory.gas_exempt_cert_mods_error_results >> simp[]
QED

Theorem append_target_roots_map:
  ((?id. bt = NameTarget id) \/ (?nsid. bt = TopLevelNameTarget nsid)) ==>
  eval_target_reference cx bt = bind (eval_base_place cx bt) (\pv. return (pv,[]))
Proof
  strip_tac >> gvs[] >-
    simp[Once evaluate_def, Once eval_base_place_eqs, ignore_bind_def, bind_assoc, bind_return] >>
  PairCases_on `nsid` >>
  simp[Once evaluate_def, Once eval_base_place_eqs]
QED

Theorem append_reference_trace_frame:
  !bt cx. storage_trace_frame (eval_target_reference cx bt)
Proof
  recInduct targetPlaceSimCasesBaseTheory.base_assignment_target_induct >> rpt conj_tac
  >- (rpt gen_tac >>
      `eval_target_reference cx (NameTarget id) = bind (eval_base_place cx (NameTarget id)) (\pv. return (pv,[]))`
        by (irule append_target_roots_map >> simp[]) >>
      simp[] >> irule storage_trace_frame_bind_all >>
      simp[evaluate_storage_trace_frame, storage_trace_frame_return])
  >- (rpt gen_tac >>
      `eval_target_reference cx (TopLevelNameTarget nsid) = bind (eval_base_place cx (TopLevelNameTarget nsid)) (\pv. return (pv,[]))`
        by (irule append_target_roots_map >> simp[]) >>
      simp[] >> irule storage_trace_frame_bind_all >>
      simp[evaluate_storage_trace_frame, storage_trace_frame_return]) >>
  rpt strip_tac >> pure_once_rewrite_tac[evaluate_def] >>
  irule storage_trace_frame_bind_all >> simp[] >>
  qx_gen_tac `ref` >> PairCases_on `ref` >> simp[] >>
  rpt (irule storage_trace_frame_bind_all >>
       simp[evaluate_storage_trace_frame,storage_trace_frame_read_result,
            storage_trace_frame_extend_place,storage_trace_frame_return] >>
       rpt gen_tac)
QED

Theorem append_reference_bind_full:
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (eval_target_reference cx bt) (es,s,G,tn) P
    (\H res ee gt r. ?exc. res = INR exc /\ R H (INR exc) ee gt r) /\
  (!H res ee J tj u. P H res ee J tj u ==> ISL res) /\
  (!v. storage_trace_frame (next v)) /\
  (!marks v mid J tj u.
     (!tail. eval_target_reference cx bt
         (es with gas_obs := gas_explicit marks s.vs_gas_readings ++ tail) =
       (INL v, mid with gas_obs := tail)) /\
     storage_trace_domain cx st0 mid.storage_trace /\
     (!H. valid_horizon cx st0 H mid.storage_trace ==> P H (INL v) mid J tj u) /\
     (!H. valid_horizon cx st0 H mid.storage_trace ==>
       gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG) (s,G,tn) marks (OK u,J,tj)) ==>
     gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
      (next v) (mid,u,J,tj) Q R) ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (bind (eval_target_reference cx bt) next) (es,s,G,tn) Q R
Proof
  strip_tac >> irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_bind_all_path >>
  simp[append_reference_trace_frame] >> rpt conj_tac
  >~ [`gas_marked_exec _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule append_reference_bind_exempt >>
      qexistsl_tac [`mid`,`v`,`t`] >> simp[])
  >~ [`gas_exempt_cert_mods _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule append_reference_error_exempt >> simp[]) >>
  qexists_tac `P` >> simp[] >>
  rpt gen_tac >> strip_tac >> Cases_on `res`
  >- (disj1_tac >> qexists_tac `x` >> simp[] >>
      first_x_assum irule >> simp[] >> qexists_tac `marks` >> simp[]) >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) mid.storage_trace` by
    fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  `P (storage_trace_horizon mid.storage_trace) (INR y) mid G1 tn1 t` by simp[] >>
  qpat_assum `!H res ee J tj u. P H res ee J tj u ==> ISL res`
    (drule_then mp_tac) >> simp[]
QED
