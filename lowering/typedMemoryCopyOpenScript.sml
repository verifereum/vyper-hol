Theory typedMemoryCopyOpen
Ancestors
  exprOpenCopies exprOpenPrimitives exprLowering context compileEnv
  typedCopyMetadata vyperTypeSystem vyperTypeValues vyperValue vyperTypeInvariants
  loweringStateRelDefs list rich_list pair alist finite_map venomInst

(* A positive compatible store opens its endpoint even if its input block
   is terminated. Zero-width fields may leave the block unchanged. *)

Theorem copy_field_metadata[local]:
  sfields_tenv_consistent ce.ce_struct_fields tenv /\
  (!ty tv. evaluate_type tenv ty = SOME tv ==> type_memory_bytes ce ty = type_memory_size tv) /\
  (!name fields. FLOOKUP ce.ce_struct_fields name = SOME fields ==>
    ALL_DISTINCT (MAP FST fields) /\ EVERY (\(nm,ty,sz).
      !tv. evaluate_type tenv ty = SOME tv ==> sz = type_memory_size tv) fields) /\
  evaluate_type tenv (StructT nsid) = SOME tv ==>
  EVERY (\(name,ty,sz). ALOOKUP (get_struct_fields ce.ce_struct_fields (nsid_to_string nsid)) name = SOME (ty,sz) /\
    IS_SOME (evaluate_type tenv ty) /\ sz = type_memory_bytes ce ty)
    (get_struct_fields ce.ce_struct_fields (nsid_to_string nsid))
Proof
  strip_tac >>
  gvs[Once evaluate_type_def,AllCaseEqs()] >>
  qpat_assum `sfields_tenv_consistent _ _`
    (mp_tac o REWRITE_RULE [sfields_tenv_consistent_def]) >>
  strip_tac >> first_x_assum drule >> strip_tac >>
  drule (cj 2 vyperTypeExprSoundnessTheory.evaluate_type_mono) >> strip_tac >>
  fs[evaluate_types_OPT_MMAP,vyperMiscTheory.OPT_MMAP_SOME_IFF] >>
  simp[get_struct_fields_def,EVERY_MEM] >> rpt strip_tac >>
  PairCases_on `e` >> gvs[] >>
  `MEM e1 (MAP (FST o SND) fields)` by (simp[MEM_MAP] >> qexists `(e0,e1,e2)` >> simp[]) >>
  `MEM e1 (MAP SND args)` by metis_tac[] >>
  `IS_SOME (evaluate_type tenv e1)` by
    (qpat_assum `EVERY IS_SOME (MAP (evaluate_type tenv) _)`
       (mp_tac o SIMP_RULE bool_ss [EVERY_MEM,combinTheory.o_THM]) >>
     disch_then irule >> pure_once_rewrite_tac[MEM_MAP] >> qexists `e1` >> simp[]) >>
  `?rt. evaluate_type tenv e1 = SOME rt` by fs[optionTheory.IS_SOME_EXISTS] >>
  qpat_assum `!name fields. FLOOKUP ce.ce_struct_fields name = SOME fields ==> ALL_DISTINCT _ /\ _`
    (drule_then strip_assume_tac) >>
  conj_tac >- (irule ALOOKUP_ALL_DISTINCT_MEM >> simp[]) >>
  simp[] >>
  `e2 = type_memory_size rt` by
    (qpat_assum `EVERY _ fields` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
     disch_then (qspec_then `(e0,e1,e2)` mp_tac) >> simp[]) >>
  qpat_assum `!ty tv. evaluate_type tenv ty = SOME tv ==> _`
    (qspecl_then [`e1`,`rt`] mp_tac) >> simp[]
QED

Theorem copy_memory_positive_or_open[local]:
  compile_copy_memory dst src n sa = (r,sb) /\ (0 < n \/ ~block_is_terminated sa) ==>
  ~block_is_terminated sb
Proof
  Cases_on `n` >> simp[compile_copy_memory_def,comp_return_def] >>
  strip_tac >> gvs[] >> drule emit_void_terminated >> simp[is_terminator_def]
QED

Theorem copy_offsets_open[local]:
  ~block_is_terminated sa /\
  compile_with_byte_offset dst doff sa = (dp,s1) /\
  compile_with_byte_offset src soff s1 = (sp,s2) ==>
  ~block_is_terminated s2
Proof
  Cases_on `doff` >> Cases_on `soff` >>
  simp[compile_with_byte_offset_def,comp_return_def] >> strip_tac >> gvs[] >>
  irule emit_op_nonterminator_open >> goal_assum (drule_at Any) >> simp[is_terminator_def]
QED

Theorem copy_positive_open_family[local]:
  (!cenv dst dst_ty src src_ty sa r sb tenv.
     acyclic_struct_metadata cenv.ce_struct_fields /\
     sfields_tenv_consistent cenv.ce_struct_fields tenv /\
     (!ty tv. evaluate_type tenv ty = SOME tv ==> type_memory_bytes cenv ty = type_memory_size tv) /\
     (!name fields. FLOOKUP cenv.ce_struct_fields name = SOME fields ==>
      ALL_DISTINCT (MAP FST fields) /\ EVERY (\(nm,ty,sz).
        !tv. evaluate_type tenv ty = SOME tv ==> sz = type_memory_size tv) fields) /\
     arg_type_fits src_ty dst_ty /\ IS_SOME (evaluate_type tenv dst_ty) /\
     (0 < type_memory_bytes cenv dst_ty \/ ~block_is_terminated sa) /\
     compile_store_memory_typed cenv dst dst_ty src src_ty sa = (r,sb) ==>
     ~block_is_terminated sb) /\
  (!cenv dst src dst_tys src_tys dst_off src_off sa r sb tenv.
     acyclic_struct_metadata cenv.ce_struct_fields /\
     sfields_tenv_consistent cenv.ce_struct_fields tenv /\
     (!ty tv. evaluate_type tenv ty = SOME tv ==> type_memory_bytes cenv ty = type_memory_size tv) /\
     (!name fields. FLOOKUP cenv.ce_struct_fields name = SOME fields ==>
      ALL_DISTINCT (MAP FST fields) /\ EVERY (\(nm,ty,sz).
        !tv. evaluate_type tenv ty = SOME tv ==> sz = type_memory_size tv) fields) /\
     arg_types_fit src_tys dst_tys /\ EVERY (\ty. IS_SOME (evaluate_type tenv ty)) dst_tys /\
     (0 < SUM (MAP (type_memory_bytes cenv) dst_tys) \/ ~block_is_terminated sa) /\
     compile_typed_copy_fields cenv dst src dst_tys src_tys dst_off src_off sa = (r,sb) ==>
     ~block_is_terminated sb) /\
  (!cenv dst dst_ty src src_ty count sa r sb.
     (0 < count * type_memory_bytes cenv dst_ty \/ ~block_is_terminated sa) /\
     compile_copy_sarray_typed cenv dst dst_ty src src_ty count sa = (r,sb) ==>
     ~block_is_terminated sb) /\
  (!cenv dst dst_ty cap src src_ty sa r sb.
     compile_copy_dynarray_typed cenv dst dst_ty cap src src_ty sa = (r,sb) ==>
     ~block_is_terminated sb) /\
  (!cenv dst src dst_fields src_fields dst_off src_off sa r sb tenv.
     acyclic_struct_metadata cenv.ce_struct_fields /\
     sfields_tenv_consistent cenv.ce_struct_fields tenv /\
     (!ty tv. evaluate_type tenv ty = SOME tv ==> type_memory_bytes cenv ty = type_memory_size tv) /\
     (!name fields. FLOOKUP cenv.ce_struct_fields name = SOME fields ==>
      ALL_DISTINCT (MAP FST fields) /\ EVERY (\(nm,ty,sz).
        !tv. evaluate_type tenv ty = SOME tv ==> sz = type_memory_size tv) fields) /\
     EVERY (\(name,ty,sz). ALOOKUP src_fields name = SOME (ty,sz) /\
       IS_SOME (evaluate_type tenv ty) /\ sz = type_memory_bytes cenv ty) dst_fields /\
     (0 < SUM (MAP (SND o SND) dst_fields) \/ ~block_is_terminated sa) /\
     compile_struct_typed_copy cenv dst src dst_fields src_fields dst_off src_off sa = (r,sb) ==>
     ~block_is_terminated sb)
Proof
  ho_match_mp_tac compile_store_memory_typed_ind >> rpt conj_tac
  >- suspend "dispatch"
  >- simp[Once compile_store_memory_typed_def, comp_return_def]
  >- simp[arg_type_fits_def]
  >- suspend "fields"
  >- suspend "fixed"
  >- suspend "dynamic"
  >- simp[Once compile_store_memory_typed_def, comp_return_def]
  >> suspend "struct"
QED

Resume copy_positive_open_family[dispatch]:
  rpt gen_tac >> disch_tac >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `is_word_type dst_ty`
  >- (qpat_x_assum `compile_store_memory_typed _ _ _ _ _ _ = _` mp_tac >>
      qpat_x_assum `is_word_type dst_ty` mp_tac >> POP_ASSUM_LIST kall_tac >>
      strip_tac >> pure_once_rewrite_tac[compile_store_memory_typed_def] >>
      simp[comp_bind_def] >>
      Cases_on `emit_op MLOAD [src] sa` >> simp[] >> strip_tac >>
      drule emit_void_terminated >> simp[is_terminator_def]) >>
  Cases_on `is_bytestring_type dst_ty /\ is_bytestring_type src_ty`
  >- (qpat_x_assum `compile_store_memory_typed _ _ _ _ _ _ = _` mp_tac >>
      qpat_x_assum `is_bytestring_type dst_ty /\ is_bytestring_type src_ty` mp_tac >>
      qpat_x_assum `~is_word_type dst_ty` mp_tac >> POP_ASSUM_LIST kall_tac >>
      ntac 2 strip_tac >> pure_once_rewrite_tac[compile_store_memory_typed_def] >>
      simp[compile_store_bytestring_def,comp_bind_def] >>
      Cases_on `compile_bytestring_copy_len src sa` >> simp[] >> strip_tac >>
      drule emit_void_terminated >> simp[is_terminator_def]) >>
  drule_all compile_store_memory_typed_complex_cases >> strip_tac
  >- suspend "dispatch_dynamic"
  >- suspend "dispatch_fixed"
  >- suspend "dispatch_tuple"
  >- suspend "dispatch_struct"
  >> metis_tac[copy_memory_positive_or_open]
QED

Resume copy_positive_open_family[dispatch_dynamic]:
  Cases_on `r` >> last_x_assum (mp_tac o cj 3) >> simp[is_bytestring_type_def] >>
  disch_then (qspecl_then [`sa`,`sb`] mp_tac) >> simp[]
QED

Resume copy_positive_open_family[dispatch_fixed]:
  `0 < n * type_memory_bytes cenv de \/ ~block_is_terminated sa` by fs[type_memory_bytes_def] >>
  Cases_on `r` >> last_x_assum (mp_tac o cj 4) >> simp[is_bytestring_type_def] >>
  disch_then (qspecl_then [`sa`,`sb`] mp_tac) >> fs[]
QED

Resume copy_positive_open_family[dispatch_tuple]:
  `?rt. evaluate_type tenv (TupleT ds) = SOME rt` by fs[optionTheory.IS_SOME_EXISTS] >>
  drule evaluate_type_TupleT_cases >> strip_tac >>
  `EVERY (\t. IS_SOME (evaluate_type tenv t)) ds` by
    (qpat_x_assum `LIST_REL _ ds tvs` mp_tac >> POP_ASSUM_LIST kall_tac >>
     qid_spec_tac `tvs` >> Induct_on `ds` >> Cases_on `tvs` >> simp[] >> metis_tac[]) >>
  `0 < SUM (MAP (type_memory_bytes cenv) ds) \/ ~block_is_terminated sa` by fs[type_memory_bytes_def] >>
  Cases_on `r` >> last_x_assum (mp_tac o cj 1) >> simp[is_bytestring_type_def] >>
  disch_then (qspecl_then [`sa`,`sb`,`tenv`] mp_tac) >>
  fs[arg_type_fits_def] >> disch_then irule >> first_assum ACCEPT_TAC
QED

Resume copy_positive_open_family[dispatch_struct]:
  `sn = dn` by fs[arg_type_fits_def] >>
  `?rt. evaluate_type tenv (StructT dn) = SOME rt` by fs[optionTheory.IS_SOME_EXISTS] >>
  drule_all copy_field_metadata >> strip_tac >>
  `0 < SUM (MAP (SND o SND) (get_struct_fields cenv.ce_struct_fields (nsid_to_string dn))) \/ ~block_is_terminated sa`
    by fs[type_memory_bytes_def] >>
  Cases_on `r` >> last_x_assum (mp_tac o cj 2) >> simp[is_bytestring_type_def] >>
  disch_then (qspecl_then [`sa`,`sb`,`tenv`] mp_tac) >>
  fs[] >> disch_then irule >> first_assum ACCEPT_TAC
QED

Resume copy_positive_open_family[fields]:
  rpt gen_tac >> disch_tac >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `compile_typed_copy_fields _ _ _ _ _ _ _ _ = _` mp_tac >>
  pure_once_rewrite_tac[compile_store_memory_typed_def] >>
  simp_tac (srw_ss()) [LET_THM, comp_bind_def, comp_ignore_bind_def] >>
  Cases_on `compile_with_byte_offset dst dst_off sa` >>
  simp_tac (srw_ss()) [] >>
  rename1 `compile_with_byte_offset dst dst_off sa = (dp,s1)` >>
  Cases_on `compile_with_byte_offset src src_off s1` >>
  simp_tac (srw_ss()) [] >>
  rename1 `compile_with_byte_offset src src_off s1 = (sp,s2)` >>
  Cases_on `compile_store_memory_typed cenv dp dst_ty sp src_ty s2` >>
  simp_tac (srw_ss()) [] >>
  strip_tac >>
  rename1 `compile_store_memory_typed cenv dp dst_ty sp src_ty s2 = (u,mid)` >>
  last_x_assum (fn ih =>
    qspecl_then [`type_memory_bytes cenv dst_ty`,`type_memory_bytes cenv src_ty`] mp_tac (cj 2 ih) >>
    qspecl_then [`type_memory_bytes cenv dst_ty`,`type_memory_bytes cenv src_ty`,`dp`,`sp`] mp_tac (cj 1 ih)) >>
  simp_tac (srw_ss()) [] >>
  Cases_on `u` >> disch_then (qspecl_then [`s2`,`mid`,`tenv`] (mk_asm "head")) >>
  disch_then (qspecl_then [`mid`,`sb`,`tenv`] (mk_asm "tail")) >>
  qpat_x_assum `arg_types_fit (_::_) (_::_)` (strip_assume_tac o REWRITE_RULE [arg_type_fits_def]) >>
  qpat_x_assum `EVERY _ (_::_)` (strip_assume_tac o SIMP_RULE (srw_ss()) []) >>
  asm "tail" irule >>
  simp[] >> conj_tac >- first_assum ACCEPT_TAC >>
  Cases_on `0 < SUM (MAP (type_memory_bytes cenv) dst_tys)` >> simp[] >>
  asm "head" irule >>
  simp[] >> conj_tac >- first_assum ACCEPT_TAC >>
  qpat_x_assum `0 < SUM (MAP _ (_::_)) \/ _` mp_tac >> simp[] >>
  strip_tac >- decide_tac >>
  disj2_tac >> drule_all_then ACCEPT_TAC copy_offsets_open
QED

Resume copy_positive_open_family[fixed]:
  rpt gen_tac >> disch_tac >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `compile_copy_sarray_typed _ _ _ _ _ _ _ = _` mp_tac >>
  simp[Once compile_store_memory_typed_def, LET_THM] >>
  IF_CASES_TAC >- metis_tac[copy_memory_positive_or_open] >>
  simp[comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> simp[]) >> strip_tac >> gvs[] >>
  metis_tac[new_block_open]
QED

Resume copy_positive_open_family[dynamic]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `compile_copy_dynarray_typed _ _ _ _ _ _ _ = _` mp_tac >>
  simp[Once compile_store_memory_typed_def, LET_THM] >>
  simp[comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> simp[]) >>
  IF_CASES_TAC
  >- (simp[comp_bind_def, compile_copy_memory_dynamic_def] >>
      rpt (pairarg_tac >> simp[]) >> strip_tac >> gvs[] >>
      drule emit_void_terminated >> simp[is_terminator_def]) >>
  simp[comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> simp[]) >> strip_tac >> gvs[] >>
  metis_tac[new_block_open]
QED

Resume copy_positive_open_family[struct]:
  rpt gen_tac >> disch_tac >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `EVERY _ (_::_)` (strip_assume_tac o SIMP_RULE (srw_ss()) []) >>
  qpat_x_assum `compile_struct_typed_copy _ _ _ _ _ _ _ _ = _` mp_tac >>
  pure_once_rewrite_tac[compile_store_memory_typed_def] >>
  qpat_assum `ALOOKUP src_fields name = SOME _`
    (fn th => simp_tac (srw_ss()) [th, LET_THM, comp_bind_def, comp_ignore_bind_def]) >>
  Cases_on `compile_with_byte_offset dst dst_off sa` >>
  simp_tac (srw_ss()) [] >>
  rename1 `compile_with_byte_offset dst dst_off sa = (dp,s1)` >>
  Cases_on `compile_with_byte_offset src src_off s1` >>
  simp_tac (srw_ss()) [] >>
  rename1 `compile_with_byte_offset src src_off s1 = (sp,s2)` >>
  Cases_on `compile_store_memory_typed cenv dp dst_ty sp dst_ty s2` >>
  simp_tac (srw_ss()) [] >>
  strip_tac >>
  rename1 `compile_store_memory_typed cenv dp dst_ty sp dst_ty s2 = (u,mid)` >>
  last_x_assum (fn ih =>
    qspecl_then [`dst_ty`,`dst_sz`] mp_tac (cj 2 ih) >>
    qspecl_then [`dst_ty`,`dst_sz`,`dp`,`sp`] mp_tac (cj 1 ih)) >>
  qpat_assum `ALOOKUP src_fields name = SOME _` (fn th => simp_tac (srw_ss()) [th]) >>
  Cases_on `u` >> disch_then (qspecl_then [`s2`,`mid`,`tenv`] (mk_asm "head")) >>
  disch_then (qspecl_then [`mid`,`sb`,`tenv`] (mk_asm "tail")) >>
  asm "tail" irule >>
  simp[] >> conj_tac >- first_assum ACCEPT_TAC >>
  Cases_on `0 < SUM (MAP (SND o SND) dst_fields)` >> simp[] >>
  asm "head" irule >>
  simp[] >> conj_tac >- first_assum ACCEPT_TAC >>
  qpat_x_assum `0 < SUM (MAP _ (_::_)) \/ _` mp_tac >> simp[] >>
  strip_tac >- decide_tac >>
  disj2_tac >> drule_all_then ACCEPT_TAC copy_offsets_open
QED

Finalise copy_positive_open_family[local]

Theorem compile_store_memory_typed_positive_open:
  acyclic_struct_metadata ce.ce_struct_fields /\
  sfields_tenv_consistent ce.ce_struct_fields tenv /\
  (!ty tv. evaluate_type tenv ty = SOME tv ==> type_memory_bytes ce ty = type_memory_size tv) /\
  (!name fields. FLOOKUP ce.ce_struct_fields name = SOME fields ==>
    ALL_DISTINCT (MAP FST fields) /\ EVERY (\(nm,ty,sz).
      !tv. evaluate_type tenv ty = SOME tv ==> sz = type_memory_size tv) fields) /\
  type_widens_to tenv sty dty /\ evaluate_type tenv dty = SOME dtv /\
  0 < type_memory_bytes ce dty /\
  compile_store_memory_typed ce dst dty src sty sa = (r,sb) ==>
  ~block_is_terminated sb
Proof
  strip_tac >> irule (cj 1 copy_positive_open_family) >>
  qexistsl [`ce`,`dst`,`dty`,`r`,`sa`,`src`,`sty`,`tenv`] >>
  fs[type_widens_to_def] >> first_assum ACCEPT_TAC
QED
