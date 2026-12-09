Theory fmpLowerInvokeProps
Ancestors
  venomFnInstsProofs fmpLowerDefs
  fmpLowerProps
  fcgBridge venomInst

Theorem fmp_lower_insts_invokes:
  fmp_lower_insts infos ctx runner s insts = SOME (out,s') /\
  MEM out_inst out /\
  fmp_inst_invokes target out_inst ==>
  ?inst. MEM inst insts /\ fmp_inst_invokes target inst
Proof
  map_every qid_spec_tac [`s'`,`out`,`s`] >> Induct_on `insts`
  >- simp[fmp_lower_insts_def]
  >> simp[fmp_lower_insts_def, AllCaseEqs()]
  >> rpt strip_tac >> gvs[listTheory.MEM_APPEND]
  >> metis_tac[fmp_lower_inst_invokes]
QED


Theorem fmp_emit_restores_not_invokes:
  fmp_emit_restores runner s bases = (out,s') /\
  MEM out_inst out ==>
  ~fmp_inst_invokes target out_inst
Proof
  map_every qid_spec_tac [`s'`,`out`,`s`] >> Induct_on `bases`
  >- simp[fmp_emit_restores_def]
  >> simp[fmp_emit_restores_def, fmp_inst_invokes_def,
          venomInstTheory.mk_inst_def, AllCaseEqs()]
  >> rpt strip_tac >> gvs[]
  >> first_x_assum (qspecl_then [`s1`,`tail`,`s'`] mp_tac)
  >> simp[fmp_inst_invokes_def]
QED

Theorem fmp_lower_indexed_invokes:
  fmp_lower_indexed infos ctx runner label k s restores insts =
    SOME (out,leftover,s') /\
  MEM out_inst out /\ fmp_inst_invokes target out_inst ==>
  ?inst. MEM inst insts /\ fmp_inst_invokes target inst
Proof
  map_every qid_spec_tac [`s'`,`leftover`,`out`,`restores`,`s`,`k`] >>
  Induct_on `insts`
  >- simp[fmp_lower_indexed_def] >>
  rpt gen_tac >>
  Cases_on `fmp_select_point_restores (label,k) restores` >>
  simp[fmp_lower_indexed_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[listTheory.MEM_APPEND] >>
  metis_tac[fmp_lower_inst_invokes, fmp_emit_restores_not_invokes]
QED

Theorem fmp_lower_blocks_invokes:
  fmp_lower_blocks infos ctx runner s restores bbs =
    SOME (FmpBlocksResult out leftover s') /\
  MEM out_bb out /\
  MEM out_inst out_bb.bb_instructions /\
  fmp_inst_invokes target out_inst ==>
  ?bb inst. MEM bb bbs /\
            MEM inst bb.bb_instructions /\
            fmp_inst_invokes target inst
Proof
  map_every qid_spec_tac [`s'`,`leftover`,`out`,`restores`,`s`] >>
  Induct_on `bbs` >>
  simp[fmp_lower_blocks_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >>
  metis_tac[fmp_lower_indexed_invokes]
QED


Theorem fmp_make_root_layout_not_invokes:
  fmp_make_root_layout ctx fn info runner s =
    SOME (FmpRootLayout n root retpc s') ==>
  (!i. root = SOME i ==> !target. ~fmp_inst_invokes target i) /\
  (!i. retpc = SOME i ==> !target. ~fmp_inst_invokes target i)
Proof
  Cases_on `root` >> Cases_on `retpc`
  >> simp[fmp_make_root_layout_def, fmp_inst_invokes_def, AllCaseEqs()]
  >> rpt strip_tac
  >> gvs[venomInstTheory.mk_inst_def, set_param_index_def]
  >> drule fmpLowerPropsTheory.split_fmp_entry_retpc_opcode
  >> simp[]
QED



Theorem option_to_list_eqns[local]:
  OPTION_TO_LIST NONE = [] /\
  !x. OPTION_TO_LIST (SOME x) = [x]
Proof
  EVAL_TAC >> simp[]
QED

Theorem take_insert_drop_invokes:
  MEM out_inst (TAKE n insts ++ inserted ++ DROP m insts) /\
  (!i. MEM i inserted ==> !target. ~fmp_inst_invokes target i) /\
  fmp_inst_invokes target out_inst ==>
  MEM out_inst insts
Proof
  simp[listTheory.MEM_APPEND]
  >> rpt strip_tac >> gvs[]
  >> metis_tac[rich_listTheory.MEM_TAKE, rich_listTheory.MEM_DROP_IMP]
QED
Theorem fmp_install_root_invokes:
  (!i. root = SOME i ==> !target. ~fmp_inst_invokes target i) /\
  (!i. retpc = SOME i ==> !target. ~fmp_inst_invokes target i) /\
  fmp_install_root ctx fn (FmpRootLayout n root retpc s) blocks =
    SOME (out,s') /\
  MEM out_bb out /\
  MEM out_inst out_bb.bb_instructions /\
  fmp_inst_invokes target out_inst ==>
  ?bb inst. MEM bb blocks /\
            MEM inst bb.bb_instructions /\
            fmp_inst_invokes target inst
Proof
  Cases_on `blocks` >> gvs[fmp_install_root_def]
  >> Cases_on `root` >> Cases_on `retpc`
  >> Cases_on `fn_is_context_entry ctx fn`
  >> simp[fmp_install_root_def]
  >> rpt strip_tac >> gvs[option_to_list_eqns, listTheory.MEM_APPEND]
  >> TRY (`MEM out_inst h.bb_instructions` by
            metis_tac[rich_listTheory.MEM_TAKE,
                      rich_listTheory.MEM_DROP_IMP] >>
          qexistsl [`h`,`out_inst`] >> simp[] >> NO_TAC)
  >> TRY (qexistsl [`out_bb`,`out_inst`] >> simp[] >> NO_TAC)
  >> metis_tac[]
QED


(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  simp[fmp_lower_function_def, fmp_lower_function_with_info_def,
       AllCaseEqs()]
  >> rpt strip_tac
  >> gvs[fmp_checked_seal_def, fmp_seal_def,
         venomInstTheory.fn_insts_def]
  >> TRY (qexists `out_inst` >> simp[] >> NO_TAC)
  >> Cases_on `root_layout` >> gvs[]
  >> drule mem_fn_insts_blocks_rev >> strip_tac
  >> drule fmp_make_root_layout_not_invokes >> strip_tac
  >> drule_all fmp_install_root_invokes >> strip_tac
  >> drule_all fmp_lower_blocks_invokes >> strip_tac
  >> qexists `inst'` >> simp[]
  >> irule mem_fn_insts_blocks >> metis_tac[]
QED
*)
Theorem fmp_lower_function_invokes:
  fmp_lower_function ctx s fn = SOME (fn',s') /\
  MEM out_inst (fn_insts fn') /\
  fmp_inst_invokes target out_inst ==>
  ?inst. MEM inst (fn_insts fn) /\
         fmp_inst_invokes target inst
Proof
  `!labels cfg ends runner t roots t' lbl r.
     fmp_make_entry_roots cfg ends runner t labels = SOME (roots,t') /\
     FLOOKUP roots lbl = SOME r ==> r.inst_opcode = INITIAL_FMP` by
    (Induct >- simp[fmp_make_entry_roots_def, finite_mapTheory.FLOOKUP_EMPTY] >>
     rpt gen_tac >>
     rename1 `fmp_make_entry_roots _ _ _ _ (head::tail) = _` >>
     simp[fmp_make_entry_roots_def, AllCaseEqs()] >>
     rpt strip_tac >> gvs[finite_mapTheory.FLOOKUP_UPDATE] >>
     Cases_on `head = lbl`
     >- gvs[venomInstTheory.mk_inst_def] >>
     gvs[] >> metis_tac[]) >>
  `!entry roots blocks out_bb out_inst target.
     (!lbl r. FLOOKUP roots lbl = SOME r ==> r.inst_opcode = INITIAL_FMP) /\
     MEM out_bb (fmp_install_entry_roots entry roots blocks) /\
     MEM out_inst out_bb.bb_instructions /\ fmp_inst_invokes target out_inst ==>
     ?bb. MEM bb blocks /\ MEM out_inst bb.bb_instructions` by
    (simp[fmp_install_entry_roots_def, listTheory.MEM_MAP, PULL_EXISTS] >>
     rpt strip_tac >> gvs[] >>
     rename1 `MEM bb blocks` >>
     Cases_on `FLOOKUP roots bb.bb_label`
     >- (qexists `bb` >> fs[]) >>
     rename1 `FLOOKUP roots bb.bb_label = SOME root` >>
     `root.inst_opcode = INITIAL_FMP` by metis_tac[] >>
     `~fmp_inst_invokes target root` by simp[fmp_inst_invokes_def] >>
     qexists `bb` >> gvs[listTheory.MEM_APPEND] >>
     metis_tac[rich_listTheory.MEM_TAKE, rich_listTheory.MEM_DROP_IMP]) >>
  simp[fmp_lower_function_def, fmp_lower_function_with_info_def,
       AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  TRY (qexists `out_inst` >> simp[] >> NO_TAC) >>
  drule fmp_checked_seal_some >> strip_tac >>
  gvs[fmp_seal_def, venomInstTheory.fn_insts_def] >>
  TRY (qexists `out_inst` >> simp[] >> NO_TAC) >>
  (* The lowering branches either generate entry roots or use FEMPTY. *)
  qmatch_asmsub_abbrev_tac
    `fn_insts_blocks (fmp_install_entry_roots _ actual_roots _)` >>
  `!lbl r. FLOOKUP actual_roots lbl = SOME r ==> r.inst_opcode = INITIAL_FMP` by
    (rpt strip_tac >> fs[Abbr `actual_roots`, finite_mapTheory.FLOOKUP_EMPTY] >>
     metis_tac[]) >>
  drule mem_fn_insts_blocks_rev >> strip_tac >>
  qpat_x_assum `!entry roots blocks ob oi tg. _`
    (fn th => drule_all th >> strip_tac) >>
  drule fmp_make_root_layout_not_invokes >> strip_tac >>
  drule_all fmp_install_root_invokes >> strip_tac >>
  drule_all fmp_lower_blocks_invokes >>
  disch_then (qx_choose_then `src_bb` (qx_choose_then `src_inst` strip_assume_tac)) >>
  qexists `src_inst` >> simp[] >>
  irule mem_fn_insts_blocks >> qexists `src_bb` >> simp[]
QED


Theorem fmp_lower_function_invoke_targets_subset:
  fmp_lower_function ctx s fn = SOME (fn',s') ==>
  EVERY (\target. MEM target (MAP FST (fcg_scan_function fn)))
        (MAP FST (fcg_scan_function fn'))
Proof
  simp[listTheory.EVERY_MEM, fcgDefsTheory.fcg_scan_function_def,
       fcgBridgeTheory.mem_get_invoke_targets]
  >> rpt strip_tac
  >> `fmp_inst_invokes target inst` by
       simp[fmp_inst_invokes_def]
  >> drule_all fmp_lower_function_invokes >> strip_tac
  >> gvs[fmp_inst_invokes_def]
  >> metis_tac[]
QED
