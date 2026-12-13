Theory o2ReadWindowChain
Ancestors
  o2ReadWindowMerge o2DecodeAnchor decodeAbortDefs
  simplifyCfgMergePaths simplifyCfgChainDataflow simplifyCfgMergeClosure simplifyCfgDataflow
  simplifyCfgStaticInterface simplifyCfgDefs cfgTransform cfgTransformProps
  venomWf venomWfProps venomExecProofs venomExecSemantics venomInst
  list rich_list arithmetic relation

(* SimplifyCFG's block merge keeps the cross-block anchor: along every entry
   path, the merged function's code equals the original's along the path that
   passes through b after each a. *)

Theorem decode_path_prefix_append:
  !xs pred ys.
    decode_path_prefix func pred (xs ++ ys) =
    decode_path_prefix func pred xs ++
    decode_path_prefix func (if xs = [] then pred else SOME (LAST xs)) ys
Proof
  Induct >> simp[decode_path_prefix_def, LAST_CONS_cond] >>
  rpt gen_tac >> Cases_on `xs` >> simp[]
QED

Triviality decode_path_inst_nonphi:
  i.inst_opcode <> PHI ==>
  decode_path_inst p i = i /\ decode_path_inst p (scfg_phi_image a b x i) = i
Proof
  simp[decode_path_inst_def, scfg_phi_image_nonphi]
QED

Triviality edge_from_lookup:
  wf_function func /\ lookup_block lbl func.fn_blocks = SOME c ==>
  (fn_cfg_edge func lbl x <=> MEM x (bb_succs c))
Proof
  strip_tac >> drule lookup_block_member_label >> strip_tac >>
  simp[fn_cfg_edge_def] >> eq_tac >> rpt strip_tac >- (
    `lookup_block lbl func.fn_blocks = SOME bb` by
      (irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
    gvs[]) >>
  metis_tac[]
QED

Triviality resolve_phi_wf_subst:
  phi_well_formed ops ==>
  OPTION_MAP (subst_label_op old new) (resolve_phi lbl ops) = resolve_phi lbl ops
Proof
  strip_tac >> Cases_on `resolve_phi lbl ops` >> simp[] >>
  drule_all resolve_phi_well_formed >> strip_tac >> simp[subst_label_op_def]
QED

Triviality chain_hyp_facts:
  scfg_chain_hyp func a b ==>
  wf_function func /\ fn_inst_wf func /\ no_phis b /\
  a.bb_label <> b.bb_label /\ bb_succs a = [b.bb_label] /\
  lookup_block a.bb_label func.fn_blocks = SOME a /\
  lookup_block b.bb_label func.fn_blocks = SOME b /\
  (!bb i l. MEM bb func.fn_blocks /\ MEM i bb.bb_instructions /\
     i.inst_opcode = PHI /\ MEM (Label l) i.inst_operands ==>
     MEM l (pred_labels func bb.bb_label))
Proof
  strip_tac >> drule scfg_chain_old_wf >>
  fs[scfg_chain_hyp_def, can_merge_blocks_def, scfg_normalized_def,
     scfg_static_def] >>
  metis_tac[]
QED

Triviality chain_decode_inst:
  scfg_chain_hyp func a b /\ lookup_block x func.fn_blocks = SOME xb /\
  x <> b.bb_label /\ MEM i xb.bb_instructions /\
  (!y. pred = SOME y ==> fn_cfg_edge (scfg_chain func a b) y x) ==>
  decode_path_inst pred (scfg_phi_image a b x i) =
  decode_path_inst
    (OPTION_MAP (\y. if y = a.bb_label then b.bb_label else y) pred) i
Proof
  strip_tac >> drule chain_hyp_facts >> strip_tac >>
  Cases_on `i.inst_opcode = PHI` >- (
    Cases_on `pred` >- rw[scfg_phi_image_def, decode_path_inst_def,
                          subst_label_inst_def] >>
    rename1 `SOME y` >>
    `MEM xb func.fn_blocks /\ xb.bb_label = x` by
      metis_tac[lookup_block_member_label] >>
    `inst_wf i` by metis_tac[fn_inst_wf_def] >>
    `phi_well_formed i.inst_operands` by
      (qpat_x_assum `inst_wf i` mp_tac >>
       asm_simp_tac (srw_ss()) [inst_wf_def]) >>
    `y <> b.bb_label /\
     (if y = a.bb_label then fn_cfg_edge func b.bb_label x
      else fn_cfg_edge func y x)` by metis_tac[scfg_chain_edge_eq] >>
    `~MEM (Label a.bb_label) i.inst_operands` by (
      strip_tac >> res_tac >> gvs[pred_labels_def, block_preds_def,
        MEM_MAP, MEM_FILTER] >>
      `lookup_block a.bb_label func.fn_blocks = SOME bb` by
        (irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
      gvs[]) >>
    Cases_on `y = a.bb_label` >> gvs[] >- (
      `MEM xb.bb_label (bb_succs b)` by
        (mp_tac (Q.INST [`lbl:string` |-> `b.bb_label`, `c:basic_block` |-> `b`,
                         `x:string` |-> `xb.bb_label`] edge_from_lookup) >>
         simp[]) >>
      simp[scfg_phi_image_def, decode_path_inst_def, subst_label_inst_def,
           resolve_phi_subst_label, resolve_phi_wf_subst]) >>
    simp[scfg_phi_image_def, decode_path_inst_def, subst_label_inst_def] >>
    rw[resolve_phi_subst_other, resolve_phi_wf_subst]) >>
  simp[decode_path_inst_nonphi]
QED

Triviality chain_block_code:
  scfg_chain_hyp func a b /\ lookup_block x func.fn_blocks = SOME xb /\
  x <> b.bb_label /\ (!i. MEM i xs ==> MEM i xb.bb_instructions) /\
  (!y. pred = SOME y ==> fn_cfg_edge (scfg_chain func a b) y x) ==>
  MAP (decode_path_inst pred) (MAP (scfg_phi_image a b x) xs) =
  MAP (decode_path_inst
    (OPTION_MAP (\y. if y = a.bb_label then b.bb_label else y) pred)) xs
Proof
  strip_tac >> simp[MAP_MAP_o] >> irule MAP_CONG >> simp[] >>
  rpt strip_tac >> irule chain_decode_inst >> metis_tac[]
QED

Triviality no_phis_code:
  no_phis b /\ (!i. MEM i xs ==> MEM i b.bb_instructions) ==>
  MAP (decode_path_inst p) (MAP (scfg_phi_image a b x) xs) = xs /\
  MAP (decode_path_inst p) xs = xs
Proof
  strip_tac >> fs[no_phis_def, EVERY_MEM] >>
  simp[MAP_MAP_o] >> conj_tac >>
  irule EQ_TRANS >> qexists_tac `MAP I xs` >>
  (conj_tac >- (irule MAP_CONG >> simp[decode_path_inst_nonphi])) >> simp[]
QED

Triviality chain_flat_nil:
  FLAT (MAP (chain_chunk a b) q) = [] <=> q = []
Proof
  Cases_on `q` >> simp[chain_chunk_def] >> rw[]
QED

Triviality chain_flat_last:
  q <> [] ==>
  LAST (FLAT (MAP (chain_chunk a b) q)) = if LAST q = a then b else LAST q
Proof
  Cases_on `q` using SNOC_CASES >>
  simp[SNOC_APPEND, MAP_APPEND, FLAT_APPEND, chain_chunk_def] >> rw[]
QED

Triviality chain_block_front:
  scfg_chain_hyp func a b /\ lookup_block x func.fn_blocks = SOME xb /\
  x <> b.bb_label /\
  (!y. pred = SOME y ==> fn_cfg_edge (scfg_chain func a b) y x) ==>
  MAP (decode_path_inst pred)
    (FRONT (scfg_chain_block a b xb).bb_instructions) =
  decode_path_prefix func
    (OPTION_MAP (\y. if y = a.bb_label then b.bb_label else y) pred)
    (chain_chunk a.bb_label b.bb_label x)
Proof
  strip_tac >> drule chain_hyp_facts >> strip_tac >>
  `MEM xb func.fn_blocks /\ xb.bb_label = x` by
    metis_tac[lookup_block_member_label] >>
  `!c. MEM c func.fn_blocks ==> c.bb_instructions <> []` by
    fs[wf_function_def, bb_well_formed_def] >>
  `MEM b func.fn_blocks` by metis_tac[lookup_block_member_label] >>
  Cases_on `x = a.bb_label` >- (
    `xb = a` by metis_tac[optionTheory.SOME_11] >>
    rpt BasicProvers.VAR_EQ_TAC >>
    simp[scfg_chain_block_def, chain_chunk_def, decode_path_prefix_def,
         GSYM MAP_FRONT, FRONT_APPEND_NOT_NIL] >>
    `!i. MEM i (FRONT b.bb_instructions) ==> MEM i b.bb_instructions` by
      metis_tac[MEM_FRONT_NOT_NIL] >>
    `MAP (decode_path_inst pred) (MAP (scfg_phi_image a b a.bb_label)
       (FRONT b.bb_instructions)) = FRONT b.bb_instructions /\
     MAP (decode_path_inst (SOME a.bb_label)) (FRONT b.bb_instructions) =
       FRONT b.bb_instructions` by metis_tac[no_phis_code] >>
    simp[] >>
    irule chain_block_code >> simp[] >> qexistsl_tac [`func`, `a`] >>
    metis_tac[MEM_FRONT_NOT_NIL]) >>
  simp[scfg_chain_block_def, chain_chunk_def, decode_path_prefix_def,
       GSYM MAP_FRONT] >>
  irule chain_block_code >> simp[] >> qexistsl_tac [`func`, `xb`] >>
  metis_tac[MEM_FRONT_NOT_NIL]
QED

Triviality chain_path_code:
  scfg_chain_hyp func a b ==>
  !q pred. is_fn_path (scfg_chain func a b) q /\ ~MEM b.bb_label q /\
    (!y. pred = SOME y /\ q <> [] ==>
         fn_cfg_edge (scfg_chain func a b) y (HD q)) ==>
    decode_path_prefix (scfg_chain func a b) pred q =
    decode_path_prefix func
      (OPTION_MAP (\y. if y = a.bb_label then b.bb_label else y) pred)
      (FLAT (MAP (chain_chunk a.bb_label b.bb_label) q))
Proof
  strip_tac >> Induct >> simp[decode_path_prefix_def] >>
  rpt strip_tac >>
  `chain_chunk a.bb_label b.bb_label h <> [] /\
   LAST (chain_chunk a.bb_label b.bb_label h) =
     if h = a.bb_label then b.bb_label else h` by rw[chain_chunk_def] >>
  simp[decode_path_prefix_append] >>
  `is_fn_path (scfg_chain func a b) q /\
   (q <> [] ==> fn_cfg_edge (scfg_chain func a b) h (HD q))` by
    (Cases_on `q` >> fs[is_fn_path_def]) >>
  first_x_assum (qspec_then `SOME h` mp_tac) >> simp[] >>
  disch_then kall_tac >>
  drule scfg_chain_lookup_eq >> simp[] >> disch_then kall_tac >>
  Cases_on `lookup_block h func.fn_blocks` >> simp[] >- (
    `h <> a.bb_label` by (strip_tac >> fs[chain_hyp_facts] >>
                          metis_tac[chain_hyp_facts, optionTheory.NOT_NONE_SOME]) >>
    simp[chain_chunk_def, decode_path_prefix_def]) >>
  irule chain_block_front >> simp[]
QED

Triviality is_fn_path_snoc_iff:
  !pre. is_fn_path func (pre ++ [l]) <=>
    is_fn_path func pre /\ (pre <> [] ==> fn_cfg_edge func (LAST pre) l)
Proof
  Induct >> simp[is_fn_path_def] >>
  Cases_on `pre` >> fs[is_fn_path_def, CONJ_ASSOC]
QED

Triviality is_fn_path_snoc2:
  is_fn_path func (pre ++ [l1; l2]) <=>
    is_fn_path func pre /\ (pre <> [] ==> fn_cfg_edge func (LAST pre) l1) /\
    fn_cfg_edge func l1 l2
Proof
  `pre ++ [l1; l2] = (pre ++ [l1]) ++ [l2]` by simp[] >>
  pop_assum SUBST1_TAC >> simp[is_fn_path_snoc_iff, CONJ_ASSOC]
QED

(* An entry path to the merged function's block, read back in the original. *)
Triviality chain_entry_path_back:
  scfg_chain_hyp func a b /\ lookup_block lbl func.fn_blocks = SOME bb /\
  x = (if lbl = b.bb_label then a.bb_label else lbl) /\
  decode_entry_path_to (scfg_chain func a b) pre x ==>
  decode_entry_path_to func
    (FLAT (MAP (chain_chunk a.bb_label b.bb_label) pre) ++
     (if lbl = b.bb_label then [a.bb_label] else [])) lbl /\
  is_fn_path (scfg_chain func a b) pre /\ ~MEM b.bb_label pre /\
  (pre <> [] ==> fn_cfg_edge (scfg_chain func a b) (LAST pre) x)
Proof
  strip_tac >> drule chain_hyp_facts >> strip_tac >>
  `MEM a func.fn_blocks /\ MEM b func.fn_blocks` by
    metis_tac[lookup_block_member_label] >>
  `can_merge_blocks func a b` by fs[scfg_chain_hyp_def] >>
  `?c. lookup_block x (scfg_chain func a b).fn_blocks = SOME c` by
    (drule scfg_chain_lookup_eq >> rw[] >> gvs[]) >>
  `MEM x (fn_labels (scfg_chain func a b))` by
    (drule lookup_block_member_label >> simp[fn_labels_def, MEM_MAP] >>
     metis_tac[]) >>
  fs[decode_entry_path_to_def, is_fn_path_snoc_iff] >>
  mp_tac (INST [``fn:ir_function`` |-> ``func:ir_function``,
                ``fn':ir_function`` |-> ``scfg_chain func a b``,
                ``p:string list`` |-> ``pre ++ [x:string]``,
                ``z:string`` |-> ``lbl:string``]
          chain_merge_endpoint_path_input) >>
  impl_tac >- (simp[GSYM scfg_chain_def, is_fn_path_snoc_iff] >> rw[]) >>
  simp[chain_prefix_def, FRONT_APPEND] >> strip_tac >>
  `fn_entry_label (scfg_chain func a b) = fn_entry_label func` by
    metis_tac[scfg_chain_entry_eq] >>
  Cases_on `lbl = b.bb_label` >> gvs[] >>
  fs[GSYM APPEND_ASSOC, is_fn_path_snoc_iff, is_fn_path_snoc2]
QED

Triviality decode_path_window_common:
  decode_path_window (c ++ t) k m /\ m < LENGTH c ==>
  decode_path_window (c ++ t') k m
Proof
  strip_tac >> irule decode_path_window_prefix >>
  qexistsl_tac [`LENGTH c`, `c ++ t`] >> simp[EL_APPEND1]
QED

Triviality decode_path_inst_opcode:
  (decode_path_inst p i).inst_opcode = i.inst_opcode
Proof
  rw[decode_path_inst_def]
QED

(* A window never reaches a block's terminator. *)
Triviality window_before_last:
  bb_well_formed bb /\
  decode_path_window (c ++ MAP (decode_path_inst p) bb.bb_instructions)
    (LENGTH c + k) (LENGTH c + m) ==>
  m < LENGTH (FRONT bb.bb_instructions)
Proof
  rw[decode_path_window_def, bb_well_formed_def, LENGTH_FRONT] >>
  `m < LENGTH bb.bb_instructions` by fs[] >>
  `(EL m bb.bb_instructions).inst_opcode = ASSERT` by
    gvs[EL_APPEND2, EL_MAP, decode_path_inst_opcode] >>
  CCONTR_TAC >>
  `m = PRE (LENGTH bb.bb_instructions)` by decide_tac >>
  gvs[LAST_EL, is_terminator_def]
QED

Triviality chain_merged_code:
  scfg_chain_hyp func a b /\
  (!y. pred = SOME y ==> fn_cfg_edge (scfg_chain func a b) y a.bb_label) ==>
  MAP (decode_path_inst pred) (scfg_chain_block a b a).bb_instructions =
  MAP (decode_path_inst
    (OPTION_MAP (\y. if y = a.bb_label then b.bb_label else y) pred))
    (FRONT a.bb_instructions) ++ b.bb_instructions
Proof
  strip_tac >> drule chain_hyp_facts >> strip_tac >>
  `MEM a func.fn_blocks` by metis_tac[lookup_block_member_label] >>
  `a.bb_instructions <> []` by fs[wf_function_def, bb_well_formed_def] >>
  `MAP (decode_path_inst pred) (MAP (scfg_phi_image a b a.bb_label)
     b.bb_instructions) = b.bb_instructions` by metis_tac[no_phis_code] >>
  simp[scfg_chain_block_def] >>
  irule chain_block_code >> simp[] >> qexistsl_tac [`func`, `a`] >>
  metis_tac[MEM_FRONT_NOT_NIL]
QED

Triviality chain_entry_exists:
  scfg_chain_hyp func a b /\
  lookup_block x (scfg_chain func a b).fn_blocks = SOME c ==>
  ?pre. decode_entry_path_to (scfg_chain func a b) pre x
Proof
  strip_tac >> drule scfg_chain_normalized >> strip_tac >>
  drule lookup_block_member_label >> strip_tac >>
  `fn_reachable (scfg_chain func a b) x` by
    (fs[scfg_normalized_def] >> metis_tac[]) >>
  fs[fn_reachable_def] >> drule rtc_to_fn_path >> strip_tac >>
  qexists_tac `FRONT path` >>
  simp[decode_entry_path_to_def] >>
  `FRONT path ++ [x] = path` by metis_tac[APPEND_FRONT_LAST] >>
  simp[]
QED

Triviality o2_window_alt:
  o2_read_window_anchored func c k m <=>
    (?pre. decode_entry_path_to func pre c.bb_label) /\
    !pre. decode_entry_path_to func pre c.bb_label ==>
      decode_path_window
        (decode_path_prefix func NONE pre ++
         MAP (decode_path_inst (if pre = [] then NONE else SOME (LAST pre)))
           c.bb_instructions)
        (LENGTH (decode_path_prefix func NONE pre) + k)
        (LENGTH (decode_path_prefix func NONE pre) + m)
Proof
  simp_tac std_ss [o2_read_window_anchored_def, LET_THM]
QED

Triviality window_eq:
  c = c' /\ k = k' /\ m = m' ==>
  decode_path_window c k m ==> decode_path_window c' k' m'
Proof
  strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rewrite_tac[]
QED

Triviality window_drop_last:
  bb_well_formed a /\
  decode_path_window (c ++ MAP (decode_path_inst p) a.bb_instructions)
    (LENGTH c + k) (LENGTH c + m) ==>
  decode_path_window
    (c ++ (MAP (decode_path_inst p) (FRONT a.bb_instructions) ++ t))
    (LENGTH c + k) (LENGTH c + m)
Proof
  strip_tac >> drule_all window_before_last >> strip_tac >>
  `a.bb_instructions <> []` by fs[bb_well_formed_def] >>
  `a.bb_instructions = FRONT a.bb_instructions ++ [LAST a.bb_instructions]`
    by simp[APPEND_FRONT_LAST] >>
  pop_assum (fn th => qpat_x_assum `decode_path_window _ _ _`
    (mp_tac o ONCE_REWRITE_RULE [th])) >>
  strip_tac >> rewrite_tac[APPEND_ASSOC] >>
  irule decode_path_window_common >> conj_tac >- simp[] >>
  qexists_tac `[decode_path_inst p (LAST a.bb_instructions)]` >>
  fs[MAP_APPEND, APPEND_ASSOC]
QED

Triviality chain_lookups:
  scfg_chain_hyp func a b /\ MEM bb func.fn_blocks /\
  bb.bb_label <> b.bb_label ==>
  lookup_block bb.bb_label func.fn_blocks = SOME bb /\
  lookup_block bb.bb_label (scfg_chain func a b).fn_blocks =
    SOME (scfg_chain_block a b bb) /\
  (scfg_chain_block a b bb).bb_label = bb.bb_label
Proof
  strip_tac >> drule chain_hyp_facts >> strip_tac >>
  `lookup_block bb.bb_label func.fn_blocks = SOME bb` by
    (irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
  drule scfg_chain_lookup_eq >> simp[scfg_chain_block_def]
QED

(* An entry path to block x of the merged function, read back in func. *)
Triviality chain_pre_facts:
  decode_entry_path_to (scfg_chain func a b) pre x /\
  x = (if lbl = b.bb_label then a.bb_label else lbl) /\
  scfg_chain_hyp func a b /\ lookup_block lbl func.fn_blocks = SOME bb ==>
  decode_entry_path_to func
    (FLAT (MAP (chain_chunk a.bb_label b.bb_label) pre) ++
     (if lbl = b.bb_label then [a.bb_label] else [])) lbl /\
  decode_path_prefix (scfg_chain func a b) NONE pre =
    decode_path_prefix func NONE
      (FLAT (MAP (chain_chunk a.bb_label b.bb_label) pre)) /\
  OPTION_MAP (\y. if y = a.bb_label then b.bb_label else y)
    (if pre = [] then NONE else SOME (LAST pre)) =
  (if FLAT (MAP (chain_chunk a.bb_label b.bb_label) pre) = [] then NONE
   else SOME (LAST (FLAT (MAP (chain_chunk a.bb_label b.bb_label) pre)))) /\
  (!y. (if pre = [] then NONE else SOME (LAST pre)) = SOME y ==>
       fn_cfg_edge (scfg_chain func a b) y x)
Proof
  strip_tac >> drule_all chain_entry_path_back >> strip_tac >>
  rpt conj_tac >- first_assum ACCEPT_TAC
  >- (drule chain_path_code >>
      disch_then (qspecl_then [`pre`, `NONE`] mp_tac) >> simp[])
  >- rw[chain_flat_nil, chain_flat_last] >>
  rw[] >> fs[]
QED

Triviality chain_window_other:
  scfg_chain_hyp func a b /\ MEM bb func.fn_blocks /\
  bb.bb_label <> a.bb_label /\ bb.bb_label <> b.bb_label /\
  o2_read_window_anchored func bb k m ==>
  o2_read_window_anchored (scfg_chain func a b) (scfg_chain_block a b bb) k m
Proof
  rewrite_tac[o2_window_alt] >> strip_tac >>
  qpat_x_assum `decode_entry_path_to func _ _` kall_tac >>
  drule_all chain_lookups >> strip_tac >> pop_assum SUBST1_TAC >>
  conj_tac >- metis_tac[chain_entry_exists] >>
  rpt strip_tac >>
  `bb.bb_label = if bb.bb_label = b.bb_label then a.bb_label else bb.bb_label`
    by simp[] >>
  drule_all chain_pre_facts >> strip_tac >>
  qpat_x_assum `bb.bb_label = _` kall_tac >>
  qpat_x_assum `decode_entry_path_to func _ _` mp_tac >>
  asm_rewrite_tac[APPEND_NIL] >> strip_tac >>
  qpat_x_assum `!pre. decode_entry_path_to func _ _ ==> _` drule >>
  strip_tac >>
  `MAP (decode_path_inst (if pre = [] then NONE else SOME (LAST pre)))
     (scfg_chain_block a b bb).bb_instructions =
   MAP (decode_path_inst
     (if FLAT (MAP (chain_chunk a.bb_label b.bb_label) pre) = [] then NONE
      else SOME (LAST (FLAT (MAP (chain_chunk a.bb_label b.bb_label) pre)))))
     bb.bb_instructions` by
    (qpat_x_assum `OPTION_MAP _ _ = _` (SUBST1_TAC o SYM) >>
     simp[scfg_chain_block_def] >>
     irule chain_block_code >> simp[] >> qexistsl_tac [`func`, `bb`] >>
     simp[]) >>
  pop_assum SUBST1_TAC >> first_assum ACCEPT_TAC
QED

Triviality chain_merged_window_code:
  scfg_chain_hyp func a b /\
  OPTION_MAP (\y. if y = a.bb_label then b.bb_label else y) pred = pred' /\
  (!y. pred = SOME y ==> fn_cfg_edge (scfg_chain func a b) y a.bb_label) ==>
  MAP (decode_path_inst pred) (scfg_chain_block a b a).bb_instructions =
  MAP (decode_path_inst pred') (FRONT a.bb_instructions) ++ b.bb_instructions
Proof
  strip_tac >> qpat_x_assum `OPTION_MAP _ _ = _` (SUBST1_TAC o SYM) >>
  irule chain_merged_code >> qexists_tac `func` >> asm_rewrite_tac[]
QED

Triviality chain_window_a:
  scfg_chain_hyp func a b /\ o2_read_window_anchored func a k m ==>
  o2_read_window_anchored (scfg_chain func a b) (scfg_chain_block a b a) k m
Proof
  rewrite_tac[o2_window_alt] >> strip_tac >>
  qpat_x_assum `decode_entry_path_to func _ _` kall_tac >>
  drule chain_hyp_facts >> strip_tac >>
  `MEM a func.fn_blocks` by metis_tac[lookup_block_member_label] >>
  `bb_well_formed a` by (fs[wf_function_def] >> metis_tac[]) >>
  drule_all chain_lookups >> strip_tac >> pop_assum SUBST1_TAC >>
  conj_tac >- metis_tac[chain_entry_exists] >>
  rpt strip_tac >>
  `a.bb_label = if a.bb_label = b.bb_label then a.bb_label else a.bb_label`
    by simp[] >>
  drule_all chain_pre_facts >> strip_tac >>
  qpat_x_assum `a.bb_label = _` kall_tac >>
  qpat_x_assum `decode_entry_path_to func _ _` mp_tac >>
  asm_rewrite_tac[APPEND_NIL] >> strip_tac >>
  qpat_x_assum `!pre. decode_entry_path_to func _ _ ==> _` drule >>
  strip_tac >>
  drule_all chain_merged_window_code >> disch_then SUBST1_TAC >>
  irule window_drop_last >> asm_rewrite_tac[]
QED

Triviality chain_window_b:
  scfg_chain_hyp func a b /\ o2_read_window_anchored func b k m ==>
  o2_read_window_anchored (scfg_chain func a b) (scfg_chain_block a b a)
    (LENGTH (FRONT a.bb_instructions) + k)
    (LENGTH (FRONT a.bb_instructions) + m)
Proof
  rewrite_tac[o2_window_alt] >> strip_tac >>
  qpat_x_assum `decode_entry_path_to func _ _` kall_tac >>
  drule chain_hyp_facts >> strip_tac >>
  `MEM a func.fn_blocks` by metis_tac[lookup_block_member_label] >>
  drule_all chain_lookups >> strip_tac >> pop_assum SUBST1_TAC >>
  conj_tac >- metis_tac[chain_entry_exists] >>
  rpt strip_tac >>
  `a.bb_label = if b.bb_label = b.bb_label then a.bb_label else b.bb_label`
    by simp[] >>
  drule_all chain_pre_facts >> strip_tac >>
  qpat_x_assum `a.bb_label = _` kall_tac >>
  qpat_x_assum `decode_entry_path_to func _ _` mp_tac >>
  asm_rewrite_tac[] >> strip_tac >>
  qpat_x_assum `!pre. decode_entry_path_to func _ _ ==> _` drule >>
  strip_tac >>
  `MAP (decode_path_inst (SOME a.bb_label)) b.bb_instructions =
   b.bb_instructions` by metis_tac[no_phis_code] >>
  drule_all chain_merged_window_code >> disch_then SUBST1_TAC >>
  qpat_x_assum `decode_path_window _ _ _` mp_tac >>
  match_mp_tac window_eq >>
  simp[decode_path_prefix_append, decode_path_prefix_def, LAST_APPEND_CONS,
       APPEND_ASSOC]
QED

(* KEY LEMMA: the cross-block twin of prepend_read_window_anchored in the form
   SimplifyCFG's block merge uses: a window anchored across blocks stays
   anchored in the merged function, shifted by a's body if it was in b. *)
Theorem scfg_chain_o2_window:
  scfg_chain_hyp func a b /\ lookup_block lbl func.fn_blocks = SOME bb /\
  o2_read_window_anchored func bb k m ==>
  o2_read_window_anchored (scfg_chain func a b)
    (scfg_chain_block a b (if lbl = b.bb_label then a else bb))
    ((if lbl = b.bb_label then LENGTH (FRONT a.bb_instructions) else 0) + k)
    ((if lbl = b.bb_label then LENGTH (FRONT a.bb_instructions) else 0) + m)
Proof
  strip_tac >> drule chain_hyp_facts >> strip_tac >>
  Cases_on `lbl = b.bb_label` >- (
    `bb = b` by metis_tac[optionTheory.SOME_11] >>
    qpat_x_assum `bb = _` SUBST_ALL_TAC >>
    qpat_x_assum `lbl = _` SUBST_ALL_TAC >>
    REWRITE_TAC[] >> irule chain_window_b >> asm_rewrite_tac[]) >>
  Cases_on `lbl = a.bb_label` >- (
    `bb = a` by metis_tac[optionTheory.SOME_11] >>
    qpat_x_assum `bb = _` SUBST_ALL_TAC >>
    qpat_x_assum `lbl = _` SUBST_ALL_TAC >>
    asm_rewrite_tac[ADD_CLAUSES] >> irule chain_window_a >> asm_rewrite_tac[]) >>
  qpat_assum `lookup_block lbl _ = _`
    (strip_assume_tac o MATCH_MP lookup_block_member_label) >>
  asm_rewrite_tac[ADD_CLAUSES] >> irule chain_window_other >> simp[]
QED
