Theory deadStoreElimRefProps
Ancestors
  deadStoreElimRefDefs passTransform passSharedDefs venomInst venomWfProps
  memLocDefs While list

Theorem dse_ref_function_space_blocks_only:
  !space fn. dse_ref_function_space space fn with fn_blocks := fn.fn_blocks = fn
Proof
  rpt gen_tac >>
  simp[dse_ref_function_space_def, LET_THM] >>
  qmatch_goalsub_abbrev_tac `OWHILE continue_round advance_round start_state` >>
  Cases_on `OWHILE continue_round advance_round start_state`
  >- simp[] >>
  rename1 `OWHILE continue_round advance_round start_state = SOME finished` >>
  qspecl_then [`continue_round`, `advance_round`, `start_state`] mp_tac
    (OWHILE_INV_IND |> INST_TYPE [alpha |-> ``:ir_function # mem_loc list # bool``]
      |> Q.INST [`P` |-> `\state. FST state with fn_blocks := fn.fn_blocks = fn`]) >>
  impl_tac >-
    (simp[Abbr `start_state`] >> rpt strip_tac >>
     rename1 `continue_round current` >> PairCases_on `current` >>
     simp[Abbr `advance_round`, dse_ref_round_def, LET_THM] >>
     rpt (pairarg_tac >> simp[function_map_transform_def]) >> fs[]) >>
  disch_then (drule_then assume_tac) >>
  PairCases_on `finished` >> gvs[]
QED

val dse_block_origin = ``
  \out src. out.bb_label = src.bb_label /\
    LIST_REL (\inst original. inst = original \/ inst = mk_nop_inst original)
      out.bb_instructions src.bb_instructions``;

Triviality mk_nop_idempotent:
  mk_nop_inst (mk_nop_inst inst) = mk_nop_inst inst
Proof
  simp[mk_nop_inst_def]
QED

Triviality dse_ref_round_block_origin:
  !state src.
    LIST_REL ^dse_block_origin (FST state).fn_blocks src ==>
    LIST_REL ^dse_block_origin (FST (dse_ref_round cfg dom bp space state)).fn_blocks src
Proof
  gen_tac >> PairCases_on `state` >>
  simp[dse_ref_round_def, LET_THM] >> rpt (pairarg_tac >> simp[]) >>
  simp[function_map_transform_def, LIST_REL_MAP1, LIST_REL_EL_EQN,
       block_map_transform_def, EL_MAP] >>
  rw[] >> res_tac >> gvs[] >>
  IF_CASES_TAC >> gvs[] >> metis_tac[mk_nop_idempotent]
QED

Triviality dse_ref_function_space_block_origin:
  !space fn. LIST_REL ^dse_block_origin
    (dse_ref_function_space space fn).fn_blocks fn.fn_blocks
Proof
  rpt gen_tac >> simp[dse_ref_function_space_def, LET_THM] >>
  qmatch_goalsub_abbrev_tac `OWHILE continue_round advance_round start_state` >>
  Cases_on `OWHILE continue_round advance_round start_state` >-
    simp[LIST_REL_EL_EQN] >>
  rename1 `OWHILE continue_round advance_round start_state = SOME finished` >>
  qspecl_then [`continue_round`, `advance_round`, `start_state`] mp_tac
    (OWHILE_INV_IND |> INST_TYPE [alpha |-> ``:ir_function # mem_loc list # bool``]
      |> Q.INST [`P` |-> `\state. LIST_REL ^dse_block_origin (FST state).fn_blocks fn.fn_blocks`]) >>
  impl_tac >-
    (conj_tac >- simp[Abbr `start_state`, LIST_REL_EL_EQN] >>
     simp[Abbr `advance_round`] >> metis_tac[dse_ref_round_block_origin]) >>
  disch_then (drule_then assume_tac) >>
  PairCases_on `finished` >> gvs[]
QED

Theorem dse_ref_function_space_inst_origin:
  !space fn inst.
    MEM inst (fn_insts (dse_ref_function_space space fn)) /\ inst.inst_opcode <> NOP ==>
    MEM inst (fn_insts fn)
Proof
  rpt gen_tac >>
  qspecl_then [`space`, `fn`] assume_tac dse_ref_function_space_block_origin >>
  simp[fn_insts_def, fn_insts_blocks_flat, MEM_FLAT, MEM_MAP] >>
  strip_tac >> gvs[] >>
  drule_all LIST_REL_MEM_IMP >> strip_tac >> gvs[] >>
  qpat_x_assum `LIST_REL _ _ fn.fn_blocks` kall_tac >>
  drule_all LIST_REL_MEM_IMP >> strip_tac >>
  gvs[mk_nop_inst_def] >> metis_tac[]
QED
