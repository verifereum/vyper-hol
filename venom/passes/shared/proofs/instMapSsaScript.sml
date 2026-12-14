Theory instMapSsa
Ancestors
  list passTransform passSimulationProps venomInst venomWf venomExecProps

Theorem fn_dominates_cong:
  fn_entry_label func' = fn_entry_label func /\
  fn_cfg_edge func' = fn_cfg_edge func ==>
  fn_dominates func' = fn_dominates func
Proof
  strip_tac >>
  `(!path. is_fn_path func' path = is_fn_path func path)` by
    (Induct >> simp[is_fn_path_def] >>
     Cases_on `path` >> gvs[is_fn_path_def]) >>
  simp[FUN_EQ_THM, fn_dominates_def, fn_reachable_def]
QED

Theorem inst_map_cfg_edge:
  (!inst. get_successors (rewrite inst) = get_successors inst) ==>
  fn_cfg_edge (function_map_transform (block_map_transform rewrite) func) =
  fn_cfg_edge func
Proof
  strip_tac >>
  `(!bb. bb_succs (block_map_transform rewrite bb) = bb_succs bb)` by
    (gen_tac >> Cases_on `bb.bb_instructions` >>
     simp[bb_succs_def, block_map_transform_def, LAST_CONS_cond, COND_RAND]) >>
  simp[FUN_EQ_THM, fn_cfg_edge_def, function_map_transform_def, MEM_MAP] >>
  fs[block_map_transform_def, PULL_EXISTS]
QED

Theorem inst_map_def_available_at:
  ALL_DISTINCT (fn_labels func) /\
  MEM bb func.fn_blocks /\
  (!inst. (rewrite inst).inst_outputs = inst.inst_outputs) /\
  fn_cfg_edge (function_map_transform (block_map_transform rewrite) func) =
    fn_cfg_edge func /\
  def_available_at func bb use v ==>
  def_available_at (function_map_transform (block_map_transform rewrite) func)
    (block_map_transform rewrite bb) (OPTION_MAP rewrite use) v
Proof
  strip_tac >>
  `fn_dominates (function_map_transform (block_map_transform rewrite) func) =
   fn_dominates func` by
    (irule fn_dominates_cong >> simp[fmt_preserves_entry_label, block_map_transform_def]) >>
  qpat_x_assum `def_available_at _ _ _ _` mp_tac >>
  simp[def_available_at_def, function_map_transform_def, MEM_MAP,
       block_map_transform_def, PULL_EXISTS] >>
  rpt strip_tac >>
  rename1 `MEM di db.bb_instructions` >>
  qexistsl_tac [`db`,`di`] >> simp[] >>
  strip_tac >>
  `db = bb` by
    (`db.bb_label = bb.bb_label` by
       (qpat_x_assum `(db with bb_instructions := _) = _`
          (mp_tac o AP_TERM ``\bb:basic_block. bb.bb_label``) >> simp[]) >>
     `lookup_block bb.bb_label func.fn_blocks = SOME db` by
       (irule MEM_lookup_block >> fs[fn_labels_def]) >>
     `lookup_block bb.bb_label func.fn_blocks = SOME bb` by
       (irule MEM_lookup_block >> fs[fn_labels_def]) >>
     gvs[]) >>
  gvs[] >>
  Cases_on `use` >> gvs[] >>
  rename1 `i < j` >>
  `i < LENGTH bb.bb_instructions` by decide_tac >>
  qexistsl_tac [`i`,`j`] >> simp[EL_MAP]
QED

Theorem inst_map_phi_edge_uses_wf:
  ALL_DISTINCT (fn_labels func) /\
  (!inst. (rewrite inst).inst_outputs = inst.inst_outputs) /\
  fn_cfg_edge (function_map_transform (block_map_transform rewrite) func) =
    fn_cfg_edge func /\
  phi_edge_uses_wf func bb inst ==>
  phi_edge_uses_wf (function_map_transform (block_map_transform rewrite) func)
    (block_map_transform rewrite bb) inst
Proof
  strip_tac >>
  `(block_map_transform rewrite bb).bb_label = bb.bb_label` by
    simp[block_map_transform_def] >>
  qpat_x_assum `phi_edge_uses_wf _ _ _` mp_tac >>
  simp[phi_edge_uses_wf_def] >>
  strip_tac >> rpt strip_tac >>
  qpat_x_assum `!pred v. _ ==> _` drule >> strip_tac >>
  rename1 `MEM pred_bb func.fn_blocks` >>
  qexists_tac `block_map_transform rewrite pred_bb` >>
  `MEM (block_map_transform rewrite pred_bb)
       (function_map_transform (block_map_transform rewrite) func).fn_blocks` by
    (simp[function_map_transform_def, MEM_MAP] >> metis_tac[]) >>
  `(block_map_transform rewrite pred_bb).bb_label = pred` by
    simp[block_map_transform_def] >>
  `fn_cfg_edge func pred bb.bb_label` by metis_tac[] >>
  simp[] >>
  conj_tac >- (qexists_tac `(pred,v)` >> simp[]) >>
  mp_tac (Q.INST [`bb` |-> `pred_bb`, `use` |-> `NONE`]
    inst_map_def_available_at) >>
  simp[]
QED

Theorem inst_map_member[local]:
  MEM bb' (function_map_transform (block_map_transform rewrite) func).fn_blocks /\
  MEM inst' bb'.bb_instructions ==>
  ?bb inst. MEM bb func.fn_blocks /\ MEM inst bb.bb_instructions /\
            bb' = block_map_transform rewrite bb /\ inst' = rewrite inst
Proof
  simp[function_map_transform_def, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >> gvs[block_map_transform_def, MEM_MAP] >>
  metis_tac[]
QED

Theorem inst_map_def_dominates_uses:
  ALL_DISTINCT (fn_labels func) /\
  def_dominates_uses func /\
  (!inst. (rewrite inst).inst_outputs = inst.inst_outputs) /\
  fn_cfg_edge (function_map_transform (block_map_transform rewrite) func) =
    fn_cfg_edge func /\
  (!inst. (rewrite inst).inst_opcode = PHI ==>
          inst.inst_opcode = PHI /\ (rewrite inst).inst_operands = inst.inst_operands) /\
  (!bb inst v. MEM bb func.fn_blocks /\ MEM inst bb.bb_instructions /\
               rewrite inst <> inst /\ (rewrite inst).inst_opcode <> PHI /\
               MEM (Var v) (rewrite inst).inst_operands ==>
               def_available_at func bb (SOME inst) v) ==>
  def_dominates_uses (function_map_transform (block_map_transform rewrite) func)
Proof
  strip_tac >>
  simp[def_dominates_uses_def] >> rpt gen_tac >> strip_tac >>
  drule_all inst_map_member >> strip_tac >> gvs[] >>
  rename1 `MEM inst bb.bb_instructions` >>
  qpat_x_assum `def_dominates_uses func` (mp_tac o REWRITE_RULE[def_dominates_uses_def]) >>
  disch_then (qspecl_then [`bb`,`inst`] mp_tac) >>
  Cases_on `(rewrite inst).inst_opcode = PHI` >> simp[] >> strip_tac
  >- (irule inst_map_phi_edge_uses_wf >> simp[] >>
      drule_then strip_assume_tac (ASSUME
        ``!inst. (rewrite inst).inst_opcode = PHI ==>
                 inst.inst_opcode = PHI /\
                 (rewrite inst).inst_operands = inst.inst_operands``) >>
      gvs[phi_edge_uses_wf_def]) >>
  rpt strip_tac >>
  sg `def_available_at func bb (SOME inst) v`
  >- (Cases_on `rewrite inst = inst` >> gvs[] >> metis_tac[]) >>
  mp_tac (Q.INST [`use` |-> `SOME inst`] inst_map_def_available_at) >>
  simp[]
QED
