Theory fmpCoverInvokeOrigin
Ancestors
  fmpStageRel fmpLowerInvokeProps fmpLowerDefs fmpLowerProps
  venomFnInstsProofs venomInst finite_map list rich_list
  fmpRestoreErase fmpRestoreEraseProps fmpStepRestrictionClosure
  fmpStepPredicateTransport o1PassContract

Theorem fmp_cover_lower_inst_origin[local]:
  (!callee info args. fmp_resolve_invoke infos ctx i = SOME (callee,info,args)
     ==> ~info.fi_publishes_fmp) /\
  fmp_lower_inst infos ctx runner sp i = SOME (out,sp') /\
  MEM j out /\ j.inst_opcode = INVOKE ==>
  i.inst_opcode = INVOKE /\ j.inst_id = i.inst_id /\
  j.inst_outputs = i.inst_outputs
Proof
  simp[fmp_lower_inst_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[mk_inst_def, AllCaseEqs()] >>
  gvs[fmp_resolve_invoke_def, AllCaseEqs()] >> metis_tac[]
QED

Theorem fmp_cover_indexed_origin[local]:
  (!i callee info args. MEM i insts /\
     fmp_resolve_invoke infos ctx i = SOME (callee,info,args)
     ==> ~info.fi_publishes_fmp) /\
  fmp_lower_indexed infos ctx runner label k sp restores insts =
    SOME (out,leftover,sp') /\ MEM j out /\ j.inst_opcode = INVOKE ==>
  ?i. MEM i insts /\ i.inst_opcode = INVOKE /\
      j.inst_id = i.inst_id /\ j.inst_outputs = i.inst_outputs
Proof
  map_every qid_spec_tac [`sp'`,`leftover`,`out`,`restores`,`sp`,`k`] >>
  Induct_on `insts`
  >- simp[fmp_lower_indexed_def] >>
  rpt gen_tac >>
  Cases_on `fmp_select_point_restores (label,k) restores` >>
  simp[fmp_lower_indexed_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[MEM_APPEND] >>
  imp_res_tac fmp_emit_restores_restrictions >>
  gvs[EVERY_MEM] >> metis_tac[fmp_cover_lower_inst_origin]
QED

Theorem fmp_cover_blocks_origin[local]:
  (!b i callee info args. MEM b bbs /\ MEM i b.bb_instructions /\
     fmp_resolve_invoke infos ctx i = SOME (callee,info,args)
     ==> ~info.fi_publishes_fmp) /\
  fmp_lower_blocks infos ctx runner sp restores bbs =
    SOME (FmpBlocksResult out leftover sp') /\
  MEM bb out /\ MEM j bb.bb_instructions /\ j.inst_opcode = INVOKE ==>
  ?b i. MEM b bbs /\ MEM i b.bb_instructions /\ i.inst_opcode = INVOKE /\
        j.inst_id = i.inst_id /\ j.inst_outputs = i.inst_outputs
Proof
  map_every qid_spec_tac [`sp'`,`leftover`,`out`,`restores`,`sp`] >>
  Induct_on `bbs` >> simp[fmp_lower_blocks_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[]
  >- (drule_at (Pat `fmp_lower_indexed _ _ _ _ _ _ _ _ = _`)
        fmp_cover_indexed_origin >> disch_then (qspec_then `j` mp_tac) >> simp[] >>
      (impl_tac >- metis_tac[]) >> strip_tac >>
      qexistsl [`h`,`i`] >> simp[]) >>
  qpat_x_assum `!sp restores out leftover sp'. _`
    (drule_at (Pat `fmp_lower_blocks _ _ _ _ _ _ = _`)) >>
  (impl_tac >- metis_tac[]) >> metis_tac[]
QED

Triviality fmp_cover_installed_origin:
  (!lbl r. FLOOKUP roots lbl = SOME r ==> r.inst_opcode <> INVOKE) /\
  MEM k (fn_insts_blocks (fmp_install_entry_roots entry roots installed)) /\
  k.inst_opcode = INVOKE ==> ?bb. MEM bb installed /\ MEM k bb.bb_instructions
Proof
  simp[fn_insts_blocks_MEM, fmp_install_entry_roots_def, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >> rename1 `MEM src installed` >>
  Cases_on `FLOOKUP roots src.bb_label` >> gvs[MEM_APPEND] >>
  metis_tac[MEM_TAKE, MEM_DROP_IMP]
QED

(* Nonpublishing analysis leaves every call's output list unchanged.
   Identity is retained as well, so callers can identify its source occurrence. *)
Theorem fmp_cover_invoke_origin:
  fmp_stage_lowered infos ctx runner fn fn' /\
  (!i callee info args. MEM i (fn_insts fn) /\
     fmp_resolve_invoke infos (strip_ctx_dalloca_restores ctx) i = SOME (callee,info,args)
     ==> ~info.fi_publishes_fmp) /\
  MEM j (fn_insts fn') /\ j.inst_opcode = INVOKE ==>
  ?i. MEM i (fn_insts fn) /\ i.inst_opcode = INVOKE /\
      j.inst_id = i.inst_id /\ j.inst_outputs = i.inst_outputs
Proof
  `!i. MEM i (fn_insts (strip_dalloca_restores fn)) ==> MEM i (fn_insts fn)` by
    simp[strip_dalloca_restores_insts, MEM_FILTER] >>
  `!i. MEM i (fn_insts_blocks (strip_dalloca_restores fn).fn_blocks) ==>
       MEM i (fn_insts_blocks fn.fn_blocks)` by
    metis_tac[fn_insts_def] >>
  `!cfg ends runner labels t roots t' lbl inst.
      fmp_make_entry_roots cfg ends runner t labels = SOME (roots,t') /\
      FLOOKUP roots lbl = SOME inst ==> inst.inst_opcode <> INVOKE` by
    (rpt gen_tac >> map_every qid_spec_tac [`t'`,`roots`,`t`] >>
     Induct_on `labels`
     >- simp[fmp_make_entry_roots_def, FLOOKUP_EMPTY] >>
     simp[fmp_make_entry_roots_def, AllCaseEqs()] >> rpt strip_tac >>
     Cases_on `lbl = h` >> gvs[FLOOKUP_UPDATE, mk_inst_def] >> metis_tac[]) >>
  simp[fmp_stage_lowered_def, fmp_lower_function_with_info_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[LET_THM] >>
  TRY (dxrule_then (SUBST_ALL_TAC o CONJUNCT1) fmp_checked_seal_some) >>
  gvs[fmp_seal_def, fn_insts_def]
  >~ [`MEM j (fn_insts_blocks (strip_dalloca_restores fn).fn_blocks)`]
  >- (qexists_tac `j` >> simp[] >> metis_tac[])
  >~ [`MEM j (fn_insts_blocks (erase_dalloca_restores infos fn).fn_blocks)`]
  >- (qexists_tac `j` >> simp[] >> metis_tac[]) >>
  qmatch_asmsub_rename_tac `fmp_install_root _ _ _ _ = SOME (installed,_)` >>
  `?bb. MEM bb installed /\ MEM j bb.bb_instructions` by
    (drule_at (Pat `MEM j (fn_insts_blocks _)`) fmp_cover_installed_origin >>
     simp[FLOOKUP_EMPTY] >> metis_tac[]) >>
  `!b src_inst callee info args. MEM b (strip_dalloca_restores fn).fn_blocks /\
     MEM src_inst b.bb_instructions /\
     fmp_resolve_invoke infos (strip_ctx_dalloca_restores ctx) src_inst = SOME (callee,info,args) ==>
     ~info.fi_publishes_fmp` by
    (rpt strip_tac >>
     `MEM src_inst (fn_insts_blocks (strip_dalloca_restores fn).fn_blocks)` by
       (simp[fn_insts_blocks_MEM] >> metis_tac[]) >>
     metis_tac[]) >>
  qabbrev_tac `P = (\k. k.inst_opcode = INVOKE ==>
    ?i. MEM i (fn_insts_blocks fn.fn_blocks) /\ i.inst_opcode = INVOKE /\
        k.inst_id = i.inst_id /\ k.inst_outputs = i.inst_outputs)` >>
  `EVERY (\b. EVERY P b.bb_instructions) blocks` by
    (simp[Abbr `P`, EVERY_MEM] >> rpt strip_tac >>
     drule_all fmp_cover_blocks_origin >> strip_tac >> metis_tac[fn_insts_blocks_MEM]) >>
  drule fmp_make_root_layout_restrictions >> strip_tac >>
  `EVERY (\b. EVERY P b.bb_instructions) installed` by
    (drule_at (Pat `fmp_install_root _ _ _ _ = _`) fmp_install_root_every >>
     disch_then (qspec_then `P` mp_tac) >>
     fs[Abbr `P`, EVERY_APPEND, EVERY_MEM] >> metis_tac[]) >>
  fs[Abbr `P`, EVERY_MEM] >> metis_tac[]
QED
