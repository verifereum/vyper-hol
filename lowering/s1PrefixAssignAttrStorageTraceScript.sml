(* The assignment suffix reads a field address and writes it, but adds no
   request outcome. Such a suffix keeps the RHS prefix witness unchanged. *)
Theory s1PrefixAssignAttrStorageTrace
Ancestors
  s1PrefixDefs s1PrefixCompose gasContext tuplePlaceStep stmtSimAssignAttrStorage
  vyperStorageTrace vyperInterpreter vyperState list sum
Libs monadsyntax

Theorem gas_prefix_full_bind_no_new_outcome:
  gas_prefix_full (DF,lo,explicit,ctx,func,PG) cx st0 source (es,s,G,tn) /\
  (!v st r ee. next v st = (r,ee) ==>
    ?suffix. ee.storage_trace = st.storage_trace ++ suffix /\
      EVERY (\ob. !rq oc. ob <> StorageOutcome rq oc) suffix) ==>
  gas_prefix_full (DF,lo,explicit,ctx,func,PG) cx st0 (bind source next) (es,s,G,tn)
Proof
  rewrite_tac[gas_prefix_full_def] >> strip_tac >> qexists `marks` >> conj_tac
  >- (qexistsl [`H`,`leaf`,`leaf_pg`,`leaf_g`,`leaf_tn`,`finish'`] >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `bind source next _ = _` mp_tac >>
  Cases_on `source (es with gas_obs := gas_explicit marks s.vs_gas_readings ++ tail)` >>
  rename1 `source _ = (ans,mid)` >> Cases_on `ans` >> simp[bind_def] >> strip_tac
  >- (rename1 `source _ = (INL value,mid)` >>
      qpat_x_assum `!v st r ee. next v st = (r,ee) ==> _`
        (drule_then strip_assume_tac) >>
      `mid.storage_trace ++ suffix = obs_pre ++ StorageOutcome rq outcome :: sfx` by
        (qpat_assum `ee.storage_trace = mid.storage_trace ++ suffix`
           (PURE_ONCE_REWRITE_TAC o single o SYM) >> first_assum ACCEPT_TAC) >>
      pop_assum (mp_tac o MATCH_MP bind_trace_outcome_split) >> strip_tac
      >- (rename1 `mid.storage_trace = obs_pre ++ StorageOutcome rq outcome :: rest` >>
          rename1 `valid_horizon cx st0 site_h obs_pre` >>
          qpat_x_assum `!tail res ee obs_pre rq outcome sfx H. _`
            (qspecl_then [`tail`,`INL value`,`mid`,`obs_pre`,`rq`,`outcome`,`rest`,`site_h`] mp_tac) >>
          simp[]) >>
      gvs[EVERY_APPEND]) >>
  gvs[] >> metis_tac[]
QED

Theorem storage_attr_target_trace[local]:
  get_module_code cx src = SOME ts /\
  find_var_decl_by_name id ts = SOME (StorageVarDecl tr (StructT sid),id_str) /\
  lookup_var_slot_from_layout cx tr src id_str = SOME slot /\
  eval_target_place cx (AttributeTarget (TopLevelNameTarget (src,id)) fld) st = (ans,mid) ==>
  mid.storage_trace = st.storage_trace \/
  ?tv. mid.storage_trace = st.storage_trace ++ [StorageRoot tr slot tv]
Proof
  strip_tac >> qpat_x_assum `eval_target_place _ _ _ = _` mp_tac >>
  simp[Once eval_target_place_eq, Once evaluate_def, bind_def] >>
  simp[Once eval_base_place_eqs, Once evaluate_def, bind_def] >>
  simp[Once eval_base_place_eqs, Once evaluate_def, lookup_global_def, lift_option_type_def,
       bind_def, return_def, ignore_bind_def, record_storage_event_def] >>
  Cases_on `evaluate_type (get_tenv cx) (StructT sid)` >>
  simp[raise_def, return_def, extend_place_def, bind_def] >>
  rename1 `evaluate_type _ _ = SOME tv` >> Cases_on `tv` >>
  simp[extend_storage_place_def, lift_option_type_def, bind_def, raise_def,
       return_def, get_place_def]
  >~ [`struct_field_slot _ _`]
  >- (rename1 `struct_field_slot fields fld` >>
      Cases_on `struct_field_slot fields fld` >> simp[raise_def,return_def]
      >- (strip_tac >> gvs[]) >>
      pairarg_tac >> simp[return_def, get_place_def] >> strip_tac >> gvs[]) >>
  strip_tac >> gvs[] >> metis_tac[]
QED

Theorem storage_attr_assign_suffix_no_outcome:
  get_module_code cx src = SOME ts /\
  find_var_decl_by_name id ts = SOME (StorageVarDecl tr (StructT sid),id_str) /\
  lookup_var_slot_from_layout cx tr src id_str = SOME slot /\
  (do v <- read_result cx raw;
      p <- eval_target_place cx (AttributeTarget (TopLevelNameTarget (src,id)) fld);
      write_place cx p v od) st = (res,ee) ==>
  ?suffix. ee.storage_trace = st.storage_trace ++ suffix /\
    EVERY (\ob. !rq oc. ob <> StorageOutcome rq oc) suffix
Proof
  strip_tac >> Cases_on `read_result cx raw st` >>
  drule read_result_state >> strip_tac >> gvs[] >>
  rename1 `read_result _ _ _ = (read_res,src_st)` >>
  Cases_on `read_res` >> gvs[bind_def]
  >- (Cases_on `eval_target_place cx (AttributeTarget (TopLevelNameTarget (src,id)) fld) src_st` >>
      drule_all storage_attr_target_trace >>
      rename1 `eval_target_place _ _ _ = (ans,mid)` >>
      `ee.storage_trace = mid.storage_trace` by
        (Cases_on `ans` >> gvs[] >> metis_tac[write_place_storage_trace]) >>
      strip_tac >> gvs[]) >>
  simp[]
QED
