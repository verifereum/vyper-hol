Theory o2ScfgDjumpSccpRetpcPath
Ancestors
  unitShapeDefs venomWf venomWfProps venomWeakSsaDefs venomExecProofs
  o1PassContract simplifyCfgPhiRepair simplifyCfgRetpc simplifyCfgStruct
  venomInst venomInstructionPositionProps
  list rich_list relation arithmetic

Triviality scfg_retpc_path_site:
  def_on_all_paths f bb use v /\ is_fn_path f path /\ path <> [] /\
  fn_entry_label f = SOME (HD path) /\ LAST path = bb.bb_label ==>
  (?prefix db j. is_fn_path f prefix /\ prefix <> [] /\
      HD prefix = HD path /\ LAST prefix = db.bb_label /\ LENGTH prefix < LENGTH path /\
      MEM db f.fn_blocks /\ j < LENGTH db.bb_instructions /\
      MEM v (EL j db.bb_instructions).inst_outputs) \/
  (?j. j < LENGTH bb.bb_instructions /\ MEM v (EL j bb.bb_instructions).inst_outputs /\
       case use of NONE => T | SOME i =>
         ?k. j < k /\ k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = i)
Proof
  strip_tac >> qpat_x_assum `def_on_all_paths f bb use v` mp_tac >>
  simp[def_on_all_paths_def] >> disch_then (qspec_then `path` mp_tac) >>
  simp[] >> strip_tac
  >- (disj1_tac >>
      qpat_x_assum `MEM def_inst def_bb.bb_instructions`
        (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
      rename1 `j < LENGTH def_bb.bb_instructions` >>
      qexistsl_tac [`TAKE (SUC k) path`, `def_bb`, `j`] >>
      `k < LENGTH path /\ SUC k < LENGTH path` by decide_tac >>
      mp_tac (Q.INST [`fn` |-> `f`] is_fn_path_prefix_at) >> simp[] >> metis_tac[]) >>
  disj2_tac >> qexists_tac `i` >> simp[]
QED

Triviality scfg_retpc_path_phi:
  wf_function f /\ fn_inst_wf f /\ ssa_weak f /\ first_block_no_phi f /\
  fn_entry_label f = SOME (HD path) /\ is_fn_path f path /\ path <> [] /\
  LAST path = bb.bb_label /\ MEM bb f.fn_blocks /\ MEM i bb.bb_instructions /\
  i.inst_opcode = PHI ==>
  ?pre pb y. is_fn_path f pre /\ pre <> [] /\ HD pre = HD path /\
    LAST pre = pb.bb_label /\ LENGTH pre < LENGTH path /\ MEM pb f.fn_blocks /\
    def_on_all_paths f pb NONE y /\ MEM (Var y) i.inst_operands /\
    MEM (Var y) (reachable_inst f bb.bb_label i).inst_operands
Proof
  strip_tac >>
  `FRONT path <> []` by
    (strip_tac >> Cases_on `path` >> gvs[] >>
     `f.fn_blocks <> []` by fs[wf_function_def, fn_has_entry_def] >>
     `(HD f.fn_blocks).bb_label = bb.bb_label` by
       (qpat_x_assum `fn_entry_label f = _` mp_tac >>
        Cases_on `f.fn_blocks` >> simp[fn_entry_label_def, entry_block_def]) >>
     `MEM (HD f.fn_blocks) f.fn_blocks` by (Cases_on `f.fn_blocks` >> fs[]) >>
     `bb = HD f.fn_blocks` by
       metis_tac[wf_function_def, fn_labels_def, MEM_lookup_block, optionTheory.SOME_11] >>
     qpat_x_assum `first_block_no_phi f` mp_tac >>
     simp[first_block_no_phi_def, EVERY_MEM] >> metis_tac[]) >>
  qabbrev_tac `pre = FRONT path` >>
  `path = SNOC bb.bb_label pre` by metis_tac[APPEND_FRONT_LAST, SNOC_APPEND] >>
  `is_fn_path f pre /\ fn_cfg_edge f (LAST pre) bb.bb_label` by
    metis_tac[is_fn_path_init, is_fn_path_last_edge] >>
  `HD pre = HD path /\ LENGTH pre < LENGTH path` by
    (qpat_x_assum `path = SNOC _ _` SUBST_ALL_TAC >>
     Cases_on `pre` >> fs[SNOC]) >>
  `fn_reachable f (LAST pre)` by
    metis_tac[fn_reachable_def, is_fn_path_rtc] >>
  `?pb. lookup_block (LAST pre) f.fn_blocks = SOME pb` by
    metis_tac[fn_reachable_has_block] >>
  `MEM pb f.fn_blocks /\ pb.bb_label = LAST pre` by
    metis_tac[venomExecPropsTheory.lookup_block_MEM, venomExecPropsTheory.lookup_block_label] >>
  `?y. MEM (pb.bb_label,y) (phi_pairs i.inst_operands)` by
    metis_tac[ssa_weak_def, fn_phis_cover_preds_def] >>
  `def_on_all_paths f pb NONE y` by
    metis_tac[ssa_weak_def, fn_defs_reach_uses_def] >>
  qexistsl_tac [`pre`, `pb`, `y`] >> simp[] >>
  `phi_well_formed i.inst_operands` by
    (`inst_wf i` by metis_tac[fn_inst_wf_def] >> gvs[inst_wf_def]) >>
  conj_tac >- metis_tac[retpc_phi_var_pair] >>
  `MEM pb.bb_label (fn_labels f)` by (simp[fn_labels_def, MEM_MAP] >> qexists_tac `pb` >> simp[]) >>
  `MEM pb.bb_label (reachable_preds f bb.bb_label)` by
    (REWRITE_TAC [reachable_preds_def, GSYM fn_labels_def] >> simp[MEM_FILTER]) >>
  simp[reachable_inst_def, retpc_phi_var_pair, filter_phi_ops_well_formed,
       filter_phi_ops_pairs, MEM_FILTER] >>
  qexists_tac `pb.bb_label` >> simp[]
QED

Theorem scfg_retpc_on_path:
  wf_function f /\ fn_inst_wf f /\ ssa_weak f /\ first_block_no_phi f /\
  (!bb i v. MEM bb f.fn_blocks /\ MEM i bb.bb_instructions /\
    MEM v i.inst_outputs /\ P v ==>
    i.inst_opcode = RETPC_PARAM \/
    (i.inst_opcode = ASSIGN /\ ?y. i.inst_operands = [Var y] /\ P y) \/
    (i.inst_opcode = PHI /\ !y. MEM (Var y) i.inst_operands ==> P y)) ==>
  !plen. !path. LENGTH path = plen /\ path <> [] /\ is_fn_path f path /\
    fn_entry_label f = SOME (HD path) ==>
    !n bb v. MEM bb f.fn_blocks /\ LAST path = bb.bb_label /\
      n < LENGTH bb.bb_instructions /\ P v /\ MEM v (EL n bb.bb_instructions).inst_outputs ==>
          retpc_var (reachable_fn f) v
Proof
  strip_tac >> completeInduct_on `plen` >> rpt gen_tac >> strip_tac >>
  completeInduct_on `n` >> rpt gen_tac >> strip_tac >>
  qabbrev_tac `i = EL n bb.bb_instructions` >>
  `MEM i bb.bb_instructions` by simp[Abbr `i`, EL_MEM] >>
  `fn_reachable f bb.bb_label` by metis_tac[fn_reachable_def, is_fn_path_rtc] >>
  `MEM (reachable_inst f bb.bb_label i) (fn_insts (reachable_fn f))` by
    metis_tac[MEM_reachable_fn_insts] >>
  `i.inst_opcode = RETPC_PARAM \/
    (i.inst_opcode = ASSIGN /\ ?y. i.inst_operands = [Var y] /\ P y) \/
    (i.inst_opcode = PHI /\ !y. MEM (Var y) i.inst_operands ==> P y)` by metis_tac[] >>
  simp[retpc_var_def]
  >- (irule copy_phi_var_seed >> qexists_tac `i` >> fs[reachable_inst_def])
  >- (`def_on_all_paths f bb (SOME i) y` by
        (`fn_defs_reach_uses f` by metis_tac[ssa_weak_def] >>
         qpat_x_assum `fn_defs_reach_uses f`
           (mp_tac o SPECL [``bb:basic_block``, ``i:instruction``] o
            REWRITE_RULE [fn_defs_reach_uses_def]) >>
         simp[]) >>
      `retpc_var (reachable_fn f) y` by
        (mp_tac (Q.INST [`use` |-> `SOME i`, `v` |-> `y`] scfg_retpc_path_site) >>
         simp[] >> strip_tac
         >- (qpat_x_assum `!m. m < plen ==> _` (qspec_then `LENGTH prefix` mp_tac) >>
             simp[] >> metis_tac[]) >>
         `k = n` by
           (qpat_x_assum `Abbrev _` (assume_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
            metis_tac[fn_inst_ids_distinct_position_unique, wf_function_def]) >>
         qpat_x_assum `!m. m < n ==> _` (qspec_then `j` mp_tac) >>
         simp[] >> metis_tac[]) >>
      irule copy_phi_var_assign >> qexistsl_tac [`i`, `y`] >>
      fs[reachable_inst_def, GSYM retpc_var_def]) >>
  drule_all scfg_retpc_path_phi >> strip_tac >>
  `P y` by metis_tac[] >>
  `retpc_var (reachable_fn f) y` by
    (mp_tac (Q.INST [`use` |-> `NONE:instruction option`, `v` |-> `y`,
                    `path` |-> `pre`, `bb` |-> `pb`] scfg_retpc_path_site) >>
     simp[] >> strip_tac
     >- (`LENGTH prefix < plen` by decide_tac >>
         qpat_x_assum `!m. m < plen ==> _` (qspec_then `LENGTH prefix` mp_tac) >>
         simp[] >> metis_tac[]) >>
     qpat_x_assum `!m. m < plen ==> _` (qspec_then `LENGTH pre` mp_tac) >>
     simp[] >> metis_tac[]) >>
  irule copy_phi_var_phi >>
  qexistsl_tac [`reachable_inst f bb.bb_label i`, `y`] >>
  simp[reachable_inst_fields, GSYM retpc_var_def]
QED

Theorem scfg_retpc_def_on_paths:
  wf_function f /\ fn_inst_wf f /\ ssa_weak f /\ first_block_no_phi f /\
  (!bb i v. MEM bb f.fn_blocks /\ MEM i bb.bb_instructions /\
    MEM v i.inst_outputs /\ P v ==>
    i.inst_opcode = RETPC_PARAM \/
    (i.inst_opcode = ASSIGN /\ ?y. i.inst_operands = [Var y] /\ P y) \/
    (i.inst_opcode = PHI /\ !y. MEM (Var y) i.inst_operands ==> P y)) /\
  MEM bb f.fn_blocks /\ fn_reachable f bb.bb_label /\ def_on_all_paths f bb use v /\ P v ==>
  retpc_var (reachable_fn f) v
Proof
  strip_tac >>
  `?path. is_fn_path f path /\ path <> [] /\
    fn_entry_label f = SOME (HD path) /\ LAST path = bb.bb_label` by
    metis_tac[fn_reachable_def, rtc_to_fn_path] >>
  mp_tac (Q.INST [`P` |-> `P`] scfg_retpc_on_path) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  mp_tac (Q.INST [`path` |-> `path`] scfg_retpc_path_site) >>
  simp[] >> strip_tac >>
  qpat_x_assum `!plen. _` mp_tac >> metis_tac[]
QED
