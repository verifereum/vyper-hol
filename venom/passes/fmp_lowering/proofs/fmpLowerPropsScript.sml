(* Structural properties of checked FMP lowering. *)

Theory fmpLowerProps
Ancestors
  venomFnInstsProofs fmpLowerDefs fmpAnalysisProps fmpWfProps venomExecProps

Theorem MEM_fmp_plan_to_alist:
  MEM (p,target) (fmp_plan_to_alist fn plan) <=>
    FLOOKUP plan p = SOME target /\
    EXISTS (\bb. bb.bb_label = FST p /\ SND p < LENGTH bb.bb_instructions)
      fn.fn_blocks
Proof
  PairCases_on `p` >>
  simp[fmp_plan_to_alist_def, listTheory.MEM_FLAT, listTheory.MEM_MAP,
       listTheory.MEM_GENLIST, listTheory.EXISTS_MEM, PULL_EXISTS] >>
  eq_tac >> rw[]
  >- (Cases_on `FLOOKUP plan (bb.bb_label,k)` >> gvs[] >> metis_tac[])
  >> qexistsl [`bb`, `p1`] >> simp[]
QED

(* Under the lowering's input check the walk lists exactly the plan. *)
Theorem MEM_fmp_plan_to_alist_FLOOKUP:
  fmp_reclaim_input fn plan ==>
  (MEM (p,target) (fmp_plan_to_alist fn plan) <=> FLOOKUP plan p = SOME target)
Proof
  rw[MEM_fmp_plan_to_alist, fmp_reclaim_input_def] >> eq_tac >> rw[] >>
  first_x_assum drule >>
  simp[fmpReclaimDefsTheory.fmp_point_well_located_def,
       listTheory.EXISTS_MEM] >>
  Cases_on `lookup_block (FST p) fn.fn_blocks` >> simp[] >>
  strip_tac >> rename1 `lookup_block _ _ = SOME bb` >>
  qexists `bb` >>
  metis_tac[venomExecPropsTheory.lookup_block_MEM,
            venomExecPropsTheory.lookup_block_label]
QED

Theorem fmp_lower_inst_no_raw:
  fmp_lower_inst infos ctx runner s inst = SOME (out,s') ==>
  EVERY (\i. ~is_raw_fmp_opcode i.inst_opcode) out
Proof
  Cases_on `inst.inst_opcode` >>
  gvs[fmp_lower_inst_def, fmp_lower_inst_shape_def,
      venomInstTheory.mk_inst_def, AllCaseEqs()] >>
  rpt strip_tac >>
  gvs[venomInstTheory.is_raw_fmp_opcode_def]
QED

Theorem fmp_lower_insts_no_raw:
  fmp_lower_insts infos ctx runner s insts = SOME (out,s') ==>
  EVERY (\i. ~is_raw_fmp_opcode i.inst_opcode) out
Proof
  map_every qid_spec_tac [`s'`,`out`,`s`] >> Induct_on `insts`
  >- simp[fmp_lower_insts_def]
  >> simp[fmp_lower_insts_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[listTheory.EVERY_APPEND] >>
  metis_tac[fmp_lower_inst_no_raw]
QED

Theorem fmp_emit_restores_no_raw:
  fmp_emit_restores runner s bases = (out,s') ==>
  EVERY (\i. ~is_raw_fmp_opcode i.inst_opcode) out
Proof
  map_every qid_spec_tac [`s'`,`out`,`s`] >> Induct_on `bases`
  >- simp[fmp_emit_restores_def]
  >> simp[fmp_emit_restores_def, AllCaseEqs(),
          venomInstTheory.mk_inst_def,
          venomInstTheory.is_raw_fmp_opcode_def] >>
  rpt strip_tac >>
  gvs[venomInstTheory.is_raw_fmp_opcode_def] >>
  metis_tac[]
QED

Theorem fmp_lower_indexed_no_raw:
  fmp_lower_indexed infos ctx runner label k s restores insts =
    SOME (out,leftover,s') ==>
  EVERY (\i. ~is_raw_fmp_opcode i.inst_opcode) out
Proof
  map_every qid_spec_tac [`s'`,`leftover`,`out`,`restores`,`s`,`k`] >>
  Induct_on `insts`
  >- simp[fmp_lower_indexed_def] >>
  rpt gen_tac >>
  Cases_on `fmp_select_point_restores (label,k) restores` >>
  simp[fmp_lower_indexed_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[listTheory.EVERY_APPEND] >>
  metis_tac[fmp_lower_inst_no_raw, fmp_emit_restores_no_raw]
QED

Theorem fmp_lower_blocks_no_raw:
  fmp_lower_blocks infos ctx runner s restores bbs =
    SOME (FmpBlocksResult out leftover s') ==>
  EVERY (\bb. EVERY (\i. ~is_raw_fmp_opcode i.inst_opcode)
                     bb.bb_instructions) out
Proof
  map_every qid_spec_tac [`s'`,`leftover`,`out`,`restores`,`s`] >>
  Induct_on `bbs` >>
  simp[fmp_lower_blocks_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >>
  metis_tac[fmp_lower_indexed_no_raw]
QED

Theorem fmp_install_root_no_raw:
  EVERY (\bb. EVERY (\i. ~is_raw_fmp_opcode i.inst_opcode)
                     bb.bb_instructions) blocks /\
  EVERY (\i. ~is_raw_fmp_opcode i.inst_opcode) (OPTION_TO_LIST root) /\
  EVERY (\i. ~is_raw_fmp_opcode i.inst_opcode) (OPTION_TO_LIST retpc) /\
  fmp_install_root ctx fn (FmpRootLayout n root retpc s) blocks =
    SOME (out,s') ==>
  EVERY (\bb. EVERY (\i. ~is_raw_fmp_opcode i.inst_opcode)
                     bb.bb_instructions) out
Proof
  Cases_on `blocks` >>
  simp[fmp_install_root_def, listTheory.EVERY_APPEND] >>
  rpt strip_tac >>
  gvs[listTheory.EVERY_APPEND] >>
  Cases_on `fn_is_context_entry ctx fn` >>
  simp[listTheory.EVERY_APPEND] >>
  metis_tac[rich_listTheory.EVERY_TAKE, rich_listTheory.EVERY_DROP]
QED

Theorem fmp_seal_signature:
  (fmp_seal ctx fn info blocks).fn_fmp_signature =
    SOME <| fms_has_fmp_param := (info.fi_needs_fmp /\
                                   ~fn_is_context_entry ctx fn);
            fms_publishes := info.fi_publishes_fmp |>
Proof
  simp[fmp_seal_def]
QED

Theorem fmp_seal_preserves_nonfmp_metadata:
  fn_identity_metadata_eq (fmp_seal ctx fn info blocks) fn /\
  fn_static_input_eq (fmp_seal ctx fn info blocks) fn /\
  fn_static_layout_eq (fmp_seal ctx fn info blocks) fn
Proof
  simp[fmp_seal_def,
       venomInstTheory.fn_identity_metadata_eq_def,
       venomInstTheory.fn_static_input_eq_def,
       venomInstTheory.fn_static_layout_eq_def]
QED


Theorem fmp_lower_function_preserves_nonfmp_metadata:
  fmp_lower_function ctx supply fn = SOME (fn',supply') ==>
  fn_identity_metadata_eq fn' fn /\
  fn_static_input_eq fn' fn /\
  fn_static_layout_eq fn' fn
Proof
  simp[fmp_lower_function_def, fmp_lower_function_with_info_def,
       AllCaseEqs()] >>
  strip_tac >>
  gvs[fmp_checked_seal_def, fmp_seal_def,
      fmp_seal_preserves_nonfmp_metadata,
      venomInstTheory.fn_identity_metadata_eq_def,
      venomInstTheory.fn_static_input_eq_def,
      venomInstTheory.fn_static_layout_eq_def]
QED

Theorem fmp_lower_function_seals_signature_exact:
  analyze_fmp_context ctx = SOME infos /\
  fmp_lower_input infos ctx fn /\
  FLOOKUP infos fn.fn_name = SOME info /\
  fn.fn_fmp_signature = NONE /\
  fmp_lower_function ctx supply fn = SOME (fn',supply') ==>
  fn'.fn_fmp_signature =
    SOME <| fms_has_fmp_param := (info.fi_needs_fmp /\
                                   ~fn_is_context_entry ctx fn);
            fms_publishes := info.fi_publishes_fmp |>
Proof
  simp[fmp_lower_function_def, fmp_lower_function_with_info_def,
       AllCaseEqs()] >>
  rpt strip_tac >>
  gvs[fmp_checked_seal_def, fmp_seal_def, fmp_seal_signature]
QED

Theorem fmp_lower_function_seals_signature:
  analyze_fmp_context ctx = SOME infos /\
  fmp_lower_input infos ctx fn /\
  fn.fn_fmp_signature = NONE /\
  fmp_lower_function ctx supply fn = SOME (fn',supply') ==>
  ?sig. fn'.fn_fmp_signature = SOME sig
Proof
  simp[fmp_lower_function_def, fmp_lower_function_with_info_def,
       AllCaseEqs()] >>
  rpt strip_tac >>
  gvs[fmp_checked_seal_def, fmp_seal_def, fmp_seal_signature]
QED

Theorem fmp_lower_function_idempotent:
  analyze_fmp_context ctx = SOME infos /\
  MEM fn ctx.ctx_functions /\
  fn.fn_fmp_signature = SOME sig /\
  fmp_signature_matches_fn ctx fn /\
  no_raw_fmp_ops fn ==>
  fmp_lower_function ctx supply fn = SOME (fn,supply)
Proof
  rpt strip_tac >>
  `fmp_info_valid ctx infos` by
    metis_tac[analyze_fmp_context_valid] >>
  `lookup_function fn.fn_name ctx.ctx_functions = SOME fn` by
    (irule venomInstPropsTheory.lookup_function_self >>
     gvs[fmpAnalysisDefsTheory.fmp_info_valid_def,
         venomWfTheory.ctx_distinct_fn_names_def,
         venomInstTheory.ctx_fn_names_def]) >>
  simp[fmp_lower_function_def, fmp_lower_function_with_info_def]
QED

Theorem fmp_scan_insts_no_bits_no_raw:
  fmp_scan_insts insts = info /\
  ~info.fi_needs_fmp /\ ~info.fi_publishes_fmp ==>
  EVERY (\i. ~is_raw_fmp_opcode i.inst_opcode) insts
Proof
  map_every qid_spec_tac [`info`] >> Induct_on `insts` >>
  simp[fmpAnalysisDefsTheory.fmp_scan_insts_def,
       fmpAnalysisDefsTheory.fmp_info_bottom_def,
       fmpAnalysisDefsTheory.fmp_info_join_def,
       fmpAnalysisDefsTheory.fmp_opcode_needs_fmp_def,
       fmpAnalysisDefsTheory.fmp_opcode_publishes_fmp_def,
       venomInstTheory.is_raw_fmp_opcode_def] >>
  rpt strip_tac >> Cases_on `h.inst_opcode` >>
  gvs[venomInstTheory.is_raw_fmp_opcode_def]
QED

Theorem fmp_direct_info_no_bits_no_raw:
  ~(fmp_direct_info fn).fi_needs_fmp /\
  ~(fmp_direct_info fn).fi_publishes_fmp ==>
  no_raw_fmp_ops fn
Proof
  simp[fmpAnalysisDefsTheory.fmp_direct_info_def,
       venomInstTheory.no_raw_fmp_ops_def,
       venomInstTheory.fn_insts_def] >> strip_tac >>
  `EVERY (\i. ~is_raw_fmp_opcode i.inst_opcode)
         (fn_insts_blocks fn.fn_blocks)` by
    (irule fmp_scan_insts_no_bits_no_raw >> simp[]) >>
  gvs[listTheory.EVERY_MEM]
QED

Theorem fmp_blocks_every_no_raw:
  EVERY (\bb. EVERY (\i. ~is_raw_fmp_opcode i.inst_opcode)
                     bb.bb_instructions) blocks ==>
  no_raw_fmp_ops (fn with fn_blocks := blocks)
Proof
  simp[venomInstTheory.no_raw_fmp_ops_def,
       venomInstTheory.fn_insts_def, listTheory.EVERY_MEM] >>
  metis_tac[mem_fn_insts_blocks_rev]
QED

Theorem fmp_option_every_no_raw:
  EVERY (\i. ~is_raw_fmp_opcode i.inst_opcode) (OPTION_TO_LIST opt) <=>
  !i. opt = SOME i ==> ~is_raw_fmp_opcode i.inst_opcode
Proof
  Cases_on `opt` >> EVAL_TAC >> simp[]
QED

Theorem split_fmp_entry_from_retpc_opcode:
  split_fmp_entry_from k users insts =
    SOME (FmpEntryLayout users' (SOME retpc) tailinsts) ==>
  retpc.inst_opcode = RETPC_PARAM
Proof
  map_every qid_spec_tac [`tailinsts`,`retpc`,`users'`,`users`,`k`] >>
  Induct_on `insts`
  >- simp[split_fmp_entry_from_def]
  >> simp[split_fmp_entry_from_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED


Theorem split_fmp_entry_retpc_opcode:
  split_fmp_entry fn =
    SOME (FmpEntryLayout users (SOME retpc) tailinsts) ==>
  retpc.inst_opcode = RETPC_PARAM
Proof
  simp[split_fmp_entry_def, AllCaseEqs()] >> rpt strip_tac >>
  metis_tac[split_fmp_entry_from_retpc_opcode]
QED
Theorem split_fmp_entry_retpc_no_raw:
  split_fmp_entry fn = SOME (FmpEntryLayout users retpc tailinsts) ==>
  EVERY (\i. ~is_raw_fmp_opcode i.inst_opcode) (OPTION_TO_LIST retpc)
Proof
  simp[split_fmp_entry_def, AllCaseEqs(), fmp_option_every_no_raw] >>
  rpt strip_tac >>
  metis_tac[split_fmp_entry_from_retpc_opcode,
            venomInstTheory.is_raw_fmp_opcode_def]
QED

Theorem fmp_make_root_layout_no_raw_insertions:
  fmp_make_root_layout ctx fn info runner s =
    SOME (FmpRootLayout n root retpc s') ==>
  EVERY (\i. ~is_raw_fmp_opcode i.inst_opcode) (OPTION_TO_LIST root) /\
  EVERY (\i. ~is_raw_fmp_opcode i.inst_opcode) (OPTION_TO_LIST retpc)
Proof
  simp[fmp_make_root_layout_def, AllCaseEqs(), fmp_option_every_no_raw] >>
  rpt strip_tac >>
  gvs[venomInstTheory.mk_inst_def, set_param_index_def,
      venomInstTheory.is_raw_fmp_opcode_def] >>
  metis_tac[split_fmp_entry_retpc_opcode,
            venomInstTheory.is_raw_fmp_opcode_def]
QED

Theorem fmp_seal_no_raw:
  EVERY (\bb. EVERY (\i. ~is_raw_fmp_opcode i.inst_opcode)
                     bb.bb_instructions) blocks ==>
  no_raw_fmp_ops (fmp_seal ctx fn info blocks)
Proof
  strip_tac >> drule fmp_blocks_every_no_raw >>
  simp[fmp_seal_def]
QED

Theorem fmp_no_need_input_no_raw:
  analyze_fmp_context ctx = SOME infos /\
  fmp_lower_input infos ctx fn /\
  FLOOKUP infos fn.fn_name = SOME info /\
  ~info.fi_needs_fmp /\ ~info.fi_publishes_fmp ==>
  no_raw_fmp_ops fn
Proof
  simp[fmp_lower_input_def] >> rpt strip_tac >>
  `MEM fn ctx.ctx_functions` by
    metis_tac[venomInstTheory.lookup_function_MEM] >>
  drule_all analyze_fmp_context_unsealed_direct_fields >> strip_tac >>
  irule fmp_direct_info_no_bits_no_raw >> metis_tac[]
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  simp[fmp_lower_function_def, fmp_lower_function_with_info_def,
       AllCaseEqs()] >>
  rpt strip_tac >> gvs[]
  >- (drule_all fmp_no_need_input_no_raw >>
      gvs[fmp_checked_seal_def, fmp_seal_def,
          venomInstTheory.no_raw_fmp_ops_def,
          venomInstTheory.fn_insts_def])
  >> Cases_on `root_layout` >> gvs[] >>
  drule fmp_lower_blocks_no_raw >> strip_tac >>
  drule fmp_make_root_layout_no_raw_insertions >> strip_tac >>
  drule_all fmp_install_root_no_raw >> strip_tac >>
  gvs[fmp_checked_seal_def, fmp_seal_def] >>
  irule fmp_blocks_every_no_raw >> simp[]
QED
*)
Theorem fmp_lower_function_removes_raw_ops:
  analyze_fmp_context ctx = SOME infos /\
  fmp_lower_input infos ctx fn /\
  fmp_lower_function ctx supply fn = SOME (fn',supply') ==>
  no_raw_fmp_ops fn'
Proof
  `!cfg ends runner labels s roots s' lbl i.
     fmp_make_entry_roots cfg ends runner s labels = SOME (roots,s') /\
     FLOOKUP roots lbl = SOME i ==> ~is_raw_fmp_opcode i.inst_opcode` by
    (ntac 3 gen_tac >> Induct
     >- simp[fmp_make_entry_roots_def, finite_mapTheory.FLOOKUP_EMPTY]
     >> rpt gen_tac >>
     rename1 `fmp_make_entry_roots cfg ends runner s (head::tail) = _` >>
     simp[Once fmp_make_entry_roots_def] >>
     Cases_on `fresh_inst_id s` >> simp[] >>
     rename1 `fresh_inst_id s = (id,s1)` >>
     Cases_on `fmp_make_entry_roots cfg ends runner s1 tail` >> simp[] >>
     rename1 `fmp_make_entry_roots _ _ _ _ _ = SOME res` >>
     PairCases_on `res` >> simp[] >> strip_tac >>
     gvs[finite_mapTheory.FLOOKUP_UPDATE] >>
     Cases_on `head = lbl` >>
     gvs[venomInstTheory.mk_inst_def, venomInstTheory.is_raw_fmp_opcode_def] >>
     metis_tac[]) >>
  `!entry roots blocks.
     EVERY (\bb. EVERY (\i. ~is_raw_fmp_opcode i.inst_opcode)
                       bb.bb_instructions) blocks /\
     (!lbl i. FLOOKUP roots lbl = SOME i ==> ~is_raw_fmp_opcode i.inst_opcode) ==>
     EVERY (\bb. EVERY (\i. ~is_raw_fmp_opcode i.inst_opcode)
                       bb.bb_instructions)
       (fmp_install_entry_roots entry roots blocks)` by
    (rpt gen_tac >> strip_tac >>
     simp[fmp_install_entry_roots_def, listTheory.EVERY_MAP] >>
     simp[Once listTheory.EVERY_MEM] >> rpt strip_tac >>
     `EVERY (\i. ~is_raw_fmp_opcode i.inst_opcode) bb.bb_instructions` by
       (qpat_x_assum `EVERY _ blocks` mp_tac >>
        simp[Once listTheory.EVERY_MEM] >> disch_then drule >> simp[]) >>
     Cases_on `FLOOKUP roots bb.bb_label` >>
     simp[listTheory.EVERY_APPEND, rich_listTheory.EVERY_TAKE,
          rich_listTheory.EVERY_DROP] >>
     first_x_assum drule >> simp[]) >>
  strip_tac >>
  `fn.fn_fmp_signature = NONE` by fs[fmp_lower_input_def] >>
  qpat_x_assum `fmp_lower_function _ _ _ = _` mp_tac >>
  simp[fmp_lower_function_def, fmp_lower_function_with_info_def] >>
  Cases_on `fmp_info_valid ctx infos` >> simp[] >>
  Cases_on `FLOOKUP infos fn.fn_name` >> simp[] >>
  rename1 `FLOOKUP infos fn.fn_name = SOME info` >>
  Cases_on `analyze_fmp_reclaims infos ctx fn` >> simp[] >>
  rename1 `analyze_fmp_reclaims infos ctx fn = SOME plan` >>
  Cases_on `fmp_reclaim_input fn plan` >> simp[] >>
  Cases_on `~info.fi_needs_fmp /\ ~info.fi_publishes_fmp`
  >- (gvs[] >> Cases_on `plan = FEMPTY` >> simp[] >>
      Cases_on `fmp_checked_seal ctx fn info fn.fn_blocks` >> simp[] >>
      strip_tac >> drule_all fmp_no_need_input_no_raw >> strip_tac >>
      drule fmp_checked_seal_some >>
      gvs[fmp_seal_def, venomInstTheory.no_raw_fmp_ops_def,
          venomInstTheory.fn_insts_def]) >>
  simp[] >> Cases_on `fresh_ir_var supply` >> simp[] >>
  rename1 `fresh_ir_var supply = (runner,s1)` >>
  Cases_on `fmp_make_root_layout ctx fn info runner s1` >> simp[] >>
  rename1 `fmp_make_root_layout _ _ _ _ _ = SOME layout` >>
  Cases_on `layout` >> simp[] >>
  rename1 `fmp_make_root_layout _ _ _ _ _ = SOME (FmpRootLayout n root retpc s2)` >>
  qabbrev_tac `entry_roots =
    if fn_is_context_entry ctx fn /\ info.fi_needs_fmp then
      case fmp_entry_root_blocks infos fn of
        NONE => NONE
      | SOME labels => fmp_make_entry_roots (cfg_analyze fn) fn.fn_bb_eom
                           runner s2 labels
    else SOME (FEMPTY,s2)` >>
  Cases_on `entry_roots` >> simp[] >>
  rename1 `Abbrev (SOME res = _)` >> PairCases_on `res` >> simp[] >>
  rename1 `Abbrev (SOME (roots,s3) = _)` >>
  `!lbl i. FLOOKUP roots lbl = SOME i ==> ~is_raw_fmp_opcode i.inst_opcode` by
    (qpat_x_assum `Abbrev _` mp_tac >> simp[markerTheory.Abbrev_def] >>
     Cases_on `fn_is_context_entry ctx fn /\ info.fi_needs_fmp` >>
     simp[finite_mapTheory.FLOOKUP_EMPTY] >>
     Cases_on `fmp_entry_root_blocks infos fn` >> simp[] >>
     rpt strip_tac >> metis_tac[]) >>
  Cases_on `fmp_lower_blocks infos ctx runner s3
              (fmp_plan_to_alist fn plan) fn.fn_blocks` >> simp[] >>
  rename1 `fmp_lower_blocks _ _ _ _ _ _ = SOME result` >>
  Cases_on `result` >> simp[] >>
  rename1 `fmp_lower_blocks _ _ _ _ _ _ = SOME (FmpBlocksResult blocks leftover s4)` >>
  Cases_on `leftover = []` >> simp[] >>
  Cases_on `fmp_install_root ctx fn (FmpRootLayout n root retpc s4) blocks` >> simp[] >>
  rename1 `fmp_install_root _ _ _ _ = SOME result` >>
  PairCases_on `result` >> simp[] >>
  rename1 `fmp_install_root _ _ _ _ = SOME (blocks',s5)` >>
  Cases_on `fmp_checked_seal ctx fn info
    (fmp_install_entry_roots (THE (fn_entry_label fn)) roots blocks')` >> simp[] >>
  strip_tac >>
  drule fmp_lower_blocks_no_raw >> strip_tac >>
  drule fmp_make_root_layout_no_raw_insertions >> strip_tac >>
  drule_all fmp_install_root_no_raw >> strip_tac >>
  drule fmp_checked_seal_some >> strip_tac >>
  gvs[] >> irule fmp_seal_no_raw >> first_x_assum irule >>
  conj_tac >> first_assum ACCEPT_TAC
QED

Theorem fmp_lowered_context_wf_sealed_raw_free:
  fmp_lowered_context_wf ctx /\ MEM fn ctx.ctx_functions ==>
  (?sig. fn.fn_fmp_signature = SOME sig) /\ no_raw_fmp_ops fn
Proof
  strip_tac >>
  drule_all fmp_lowered_context_wf_function >> strip_tac >>
  conj_tac
  >- (Cases_on `fn.fn_fmp_signature` >>
      gvs[fmpWfDefsTheory.fmp_signature_matches_fn_def])
  >> simp[]
QED

Theorem fmp_lowered_context_wf_signature_matches:
  fmp_lowered_context_wf ctx /\ MEM fn ctx.ctx_functions ==>
  fmp_signature_matches_fn ctx fn
Proof
  metis_tac[fmp_lowered_context_wf_function]
QED

Theorem fmp_invalid_seal_rejected:
  analyze_fmp_context ctx = SOME infos /\
  fn.fn_fmp_signature = SOME sig /\
  (~fmp_signature_matches_fn ctx fn \/ ~no_raw_fmp_ops fn) ==>
  fmp_lower_function ctx supply fn = NONE
Proof
  simp[fmp_lower_function_def, fmp_lower_function_with_info_def]
QED
