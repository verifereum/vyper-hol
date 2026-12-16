Theory ctorAbiActualLabelMember
Ancestors
  ctorAbiActualObservations ctorAbiActualMemberSetup ctorAbiActualNarrowWord
  ctorAbiActualWorld
  abiDecoderMemberBody abiDecoderMemberCode abiDecoderDynamic abiDecoderOffset
  abiDecoderMemberSetup abiDecoderDynamicLoopSetup abiDecoderVarSequence
  abiDecoderReentry abiDecoderContract abiDecoderLoop abiEncoderRegisteredEffect
  abiEncoderProps abiEncoder fragExec instIdxIndep compileEnv loweringStateRelDefs
  exprLoweringProps venomExecSemantics venomState venomInst words list arithmetic abiDecodeRanges

Theorem ctor_actual_member_setup_labels_fragment:
  abi_decode_member_setup dst src DLOAD (Lit 0w) hi dyn ao vo st = (ops,st') /\
  eval_operand src initial = SOME (n2w sb) /\ eval_operand dst initial = SOME (n2w d) /\
  (dyn ==> abi_decode_load DLOAD (n2w (sb + ao) : bytes32) initial = n2w payload_off /\
    sb + payload_off < dimword (:256) /\
    (hi = Lit 0w \/ ?bound. eval_operand hi initial = SOME (n2w bound) /\
      sb + payload_off <= bound /\ bound < dimword (:256))) /\
  (dyn /\ hi <> Lit 0w ==> abi_decoder_operand_live st.cs_next_var hi) /\
  abi_decoder_operand_live st.cs_next_var src /\ abi_decoder_operand_live st.cs_next_var dst /\
  st'.cs_next_var <= limit_st.cs_next_var /\ fresh_vars_wrt limit_st initial ==>
  frag_exec ctx st st' (\s. s = initial)
    (\t. eval_operand (FST ops) t = SOME (n2w (sb + if dyn then payload_off else ao)) /\
      eval_operand (SND ops) t = SOME (n2w (d + vo)) /\
      fresh_vars_wrt limit_st t /\ abi_decoder_address_frame st.cs_next_var initial t /\
      abi_encoder_registered_effect (frag_ids st st') [] initial t /\
      t.vs_labels = initial.vs_labels) (K F)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `abi_decode_source_opcode DLOAD` by simp[abi_decode_source_opcode_def] >>
  drule_all abi_decode_member_setup_shape >> strip_tac >>
  drule ctor_actual_member_setup_opcodes >> strip_tac >>
  `EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode)
    (emitted_insts st st')` by fs[EVERY_CONJ] >>
  irule frag_exec_run_inst_seq >> simp[] >>
  `abi_decoder_operand_live st.cs_next_var (Lit 0w)` by
    simp[abi_decoder_operand_live_def] >>
  `dyn ==> eval_operand (Lit 0w) initial = SOME (n2w 0) /\
    abi_decode_load DLOAD (n2w (0 + (sb + ao)) : bytes32) initial = n2w payload_off /\
    sb + payload_off < dimword (:256) /\
    (hi = Lit 0w \/ ?bound. eval_operand hi initial = SOME (n2w bound) /\
      sb + payload_off <= bound /\ bound < dimword (:256))` by
    (Cases_on `dyn` >> gvs[eval_operand_def, ADD_COMM] >>
     disj2_tac >> qexists_tac `bound` >> simp[LESS_MOD]) >>
  drule_all (Q.INST [`B` |-> `0:num`] abi_decode_member_setup_reentry) >> strip_tac >>
  drule_all ctor_actual_sequence_labels >> strip_tac >>
  drule_all ctor_actual_sequence_world >> strip_tac >>
  qexists `t` >>
  gvs[abi_decoder_address_frame_def, abi_encoder_registered_effect_def,
    eval_op_inst_idx, fresh_vars_wrt_def]
QED

Theorem ctor_actual_member_setup_labels:
  abi_decoder_members ce env sf pretys pretvs preavs prevs /\
  abi_decoder_members ce env sf (ty::tys) (tv::tvs) (av::avs) (v::vs) /\
  mem_bytes_at sb (LENGTH (enc (Tuple (MAP (vyper_to_abi_type env) (pretys ++ ty::tys)))
    (ListV (preavs ++ av::avs)))) initial.vs_data_section =
    enc (Tuple (MAP (vyper_to_abi_type env) (pretys ++ ty::tys))) (ListV (preavs ++ av::avs)) /\
  sb + LENGTH (enc (Tuple (MAP (vyper_to_abi_type env) (pretys ++ ty::tys)))
    (ListV (preavs ++ av::avs))) < dimword (:256) /\
  abi_decode_member_setup dst src DLOAD (Lit 0w) hi (dec_info_needs_offset (type_to_abi_dec_info sf ce ty))
    (SUM (MAP abi_member_head_size (MAP (vyper_to_abi_type env) pretys)))
    (SUM (MAP (type_memory_bytes ce) pretys)) st = (ops,middle) /\
  eval_operand src initial = SOME (n2w sb) /\ eval_operand dst initial = SOME (n2w d) /\
  (hi = Lit 0w \/ ?bound. eval_operand hi initial = SOME (n2w bound) /\
    sb + LENGTH (enc (Tuple (MAP (vyper_to_abi_type env) (pretys ++ ty::tys)))
      (ListV (preavs ++ av::avs))) <= bound /\ bound < dimword (:256)) /\
  abi_decoder_operand_live st.cs_next_var hi /\
  abi_decoder_operand_live st.cs_next_var src /\ abi_decoder_operand_live st.cs_next_var dst /\
  middle.cs_next_var <= limit_st.cs_next_var /\ fresh_vars_wrt limit_st initial ==>
  frag_exec ctx st middle (\s. s = initial)
    (\t. eval_operand (FST ops) t = SOME (n2w (sb +
        if type_to_abi_dec_info sf ce ty = DecComplex T [] then
          SUM (MAP abi_member_head_size (MAP (vyper_to_abi_type env) pretys))
        else abi_tuple_child_offset (MAP (vyper_to_abi_type env) (pretys ++ ty::tys))
          (preavs ++ av::avs) (LENGTH pretys))) /\
      eval_operand (SND ops) t = SOME (n2w (d + SUM (MAP (type_memory_bytes ce) pretys))) /\
      fresh_vars_wrt limit_st t /\ abi_decoder_address_frame st.cs_next_var initial t /\
      abi_encoder_registered_effect (frag_ids st middle) [] initial t /\
      t.vs_labels = initial.vs_labels) (K F)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  Cases_on `type_to_abi_dec_info sf ce ty = DecComplex T []`
  >- (gvs[dec_info_needs_offset_def, Excl "enc_def"] >>
      drule_all (SIMP_RULE bool_ss [] (Q.INST [`dyn` |-> `F`, `payload_off` |-> `0:num`]
        ctor_actual_member_setup_labels_fragment)) >> simp[]) >>
  mp_tac abi_decoder_members_child_facts >>
  impl_tac >- asm_simp_tac bool_ss [] >> strip_tac >>
  drule abi_decoder_coherent_dynamic >> strip_tac >>
  `LENGTH (MAP (vyper_to_abi_type env) pretys) = LENGTH preavs` by simp[] >>
  mp_tac (Q.INST [`pre` |-> `MAP (vyper_to_abi_type env) pretys`,
    `aty` |-> `vyper_to_abi_type env ty`, `post` |-> `MAP (vyper_to_abi_type env) tys`,
    `pvs` |-> `preavs`, `opc` |-> `DLOAD`, `s` |-> `initial:venom_state`] abi_decoder_canonical_member_inputs) >>
  impl_tac >- gvs[MAP_APPEND, abi_decode_source_def, Excl "enc_def"] >> strip_tac >>
  `dec_info_needs_offset (type_to_abi_dec_info sf ce ty) =
    is_dynamic (vyper_to_abi_type env ty)` by simp[abi_decoder_needs_offset_iff] >>
  `has_types (MAP (vyper_to_abi_type env) pretys ++
      vyper_to_abi_type env ty::MAP (vyper_to_abi_type env) tys) (preavs ++ av::avs)` by
    (qpat_assum `has_types _ _` mp_tac >> rewrite_tac[MAP_APPEND, MAP] >> simp[]) >>
  drule_all canonical_member_ranges >>
  simp_tac bool_ss [LET_THM] >> strip_tac >>
  gnvs[MAP_APPEND, head_lengths_acc, Excl "enc_def"] >>
  irule ctor_actual_member_setup_labels_fragment >> asm_simp_tac bool_ss [] >>
  qexistsl [`dst`, `hi`, `src`] >>
  asm_simp_tac bool_ss [] >>
  strip_tac >> asm_simp_tac bool_ss [] >>
  Cases_on `hi = Lit 0w` >> asm_simp_tac bool_ss [] >>
  qpat_x_assum `hi = Lit 0w \/ _` mp_tac >> asm_rewrite_tac [] >>
  disch_then (qx_choose_then `bound` strip_assume_tac) >>
  qexists_tac `bound` >> fs[LESS_MOD, Excl "enc_def"] >> decide_tac
QED

Theorem ctor_actual_member_setup_labels_narrow:
  abi_decoder_members ce env sf pretys pretvs preavs prevs /\
  abi_decoder_members ce env sf (ty::tys) (tv::tvs) (av::avs) (v::vs) /\
  mem_bytes_at sb (LENGTH (enc (Tuple (MAP (vyper_to_abi_type env) (pretys ++ ty::tys)))
    (ListV (preavs ++ av::avs)))) initial.vs_data_section =
    enc (Tuple (MAP (vyper_to_abi_type env) (pretys ++ ty::tys))) (ListV (preavs ++ av::avs)) /\
  sb + LENGTH (enc (Tuple (MAP (vyper_to_abi_type env) (pretys ++ ty::tys)))
    (ListV (preavs ++ av::avs))) < dimword (:256) /\
  abi_decode_member_setup dst src DLOAD (Lit 0w) hi (dec_info_needs_offset (type_to_abi_dec_info sf ce ty))
    (SUM (MAP abi_member_head_size (MAP (vyper_to_abi_type env) pretys)))
    (SUM (MAP (type_memory_bytes ce) pretys)) st = (ops,middle) /\
  eval_operand src initial = SOME (n2w sb) /\ eval_operand dst initial = SOME (n2w d) /\
  (hi = Lit 0w \/ ?bound. eval_operand hi initial = SOME (n2w bound) /\
    sb + LENGTH (enc (Tuple (MAP (vyper_to_abi_type env) (pretys ++ ty::tys)))
      (ListV (preavs ++ av::avs))) <= bound /\ bound < dimword (:256)) /\
  abi_decoder_operand_live st.cs_next_var hi /\
  abi_decoder_operand_live st.cs_next_var src /\ abi_decoder_operand_live st.cs_next_var dst /\
  middle.cs_next_var <= limit_st.cs_next_var /\ fresh_vars_wrt limit_st initial ==>
  frag_exec ctx st middle (\s. s = initial)
    (\t. eval_operand (FST ops) t = SOME (n2w (sb +
        if type_to_abi_dec_info sf ce ty = DecComplex T [] then
          SUM (MAP abi_member_head_size (MAP (vyper_to_abi_type env) pretys))
        else abi_tuple_child_offset (MAP (vyper_to_abi_type env) (pretys ++ ty::tys))
          (preavs ++ av::avs) (LENGTH pretys))) /\
      eval_operand (SND ops) t = SOME (n2w (d + SUM (MAP (type_memory_bytes ce) pretys))) /\
      fresh_vars_wrt limit_st t /\ abi_decoder_address_frame st.cs_next_var initial t /\
      abi_encoder_registered_effect {} [] initial t /\
      t.vs_memory = initial.vs_memory /\ t.vs_allocas = initial.vs_allocas /\
      t.vs_alloca_next = initial.vs_alloca_next /\ t.vs_labels = initial.vs_labels) (K F)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all ctor_actual_member_setup_labels >>
  disch_then (qspec_then `ctx` assume_tac) >>
  irule frag_exec_conseq >> goal_assum (drule_at Any) >> simp[Excl "enc_def"] >>
  rpt strip_tac >>
  `abi_encoder_registered_effect {} [] initial s` by
    (irule ctor_actual_address_empty_effect >> conj_tac >>
     goal_assum (drule_at Any)) >>
  gvs[abi_decoder_address_frame_def, Excl "enc_def"]
QED
