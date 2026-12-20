(* Relocated mode correspondence assembled from subject interfaces. *)
Theory asmSymModeOwn
Ancestors asmSymModeInterfaceOwn asmSymRelocLabelsOwn asmSymExceptionalOwn
  asmSymBridge fnPlanPlaceRevertPostamble codegenSymRel codegenSymO2Mode
  asmSymTable asmTableDest asmTableBytes codeJumpMap codegenSymStaticAt
  o2UnitShapeDefs words list finite_map

val result_rel = mk_var ("R", type_of ``asm_sym_rel p env``);
val result_body = subst [``asm_sym_rel p env`` |-> result_rel]
  (lhs (concl asm_sym_step_rel_core_canonical));
val result_vars = result_rel :: List.map (fn name =>
  List.find (fn v => fst (dest_var v) = name) (free_vars result_body)
  |> valOf) ["sr", "cr"];
val _ = Parse.temp_overload_on
  ("bridge_result", list_mk_abs (result_vars, result_body));

Triviality table_dest_offset_reloc:
  sym_table_lo_ok lo p env /\ code_jump_map_ok p lo o2pc /\
  sym_table_dest p env w = SOME pc ==>
  FLOOKUP o2pc (w2n w) = SOME pc
Proof
  strip_tac >> drule table_dest_member >> strip_tac >>
  qpat_x_assum `sym_table_lo_ok _ _ _` (mp_tac o REWRITE_RULE [sym_table_lo_ok_def]) >>
  disch_then drule_all >> strip_tac >>
  rename1 `FLOOKUP lo l = SOME off` >>
  `off = w2n w` by
    (irule table_bytes_offset_inj >> simp[] >>
     qpat_assum `w2n w < _` (mp_tac o MATCH_MP table_word_bytes) >>
     fs[wordsTheory.n2w_w2n]) >>
  fs[INDEX_OF_eq_SOME, code_jump_map_ok_def] >>
  first_x_assum drule_all >> gvs[]
QED

Triviality asm_sym_mode_suppliers:
  asm_static_wf_tbl p /\ code_jump_map_ok p lo o2pc /\
  asm_sym_rel_own_at sh lo p env own cs ss ==>
  (!l. MEM (AsmPushLabel l) p \/ (?d. MEM (AsmPushOfst l d) p) ==>
    ?off. FLOOKUP lo l = SOME off) /\
  (!dest i w. sym_jump_dest p dest = SOME i /\
    sval_conc lo dest = SOME w ==>
    FLOOKUP o2pc (w2n w) = SOME i) /\
  (!cs ss name. asm_sym_rel_own lo p env own cs ss /\
    (name = "CODESIZE" \/ name = "CODECOPY") ==>
    bridge_result (asm_sym_rel_own lo p env own)
      (sym_step_op_own p env own name ss) (asm_step_op o2pc name cs)) /\
  (sh = ShapeO2 /\ allow_own ==>
     !w i. sym_table_dest p env w = SOME i ==> FLOOKUP o2pc (w2n w) = SOME i)
Proof
  strip_tac >>
  `asm_data_env_lo_ok lo p env own` by
    (Cases_on `sh` >> fs[asm_sym_rel_own_at_def, asm_sym_rel_own_def]) >>
  rpt conj_tac
  >- metis_tac[asm_push_label_lookup_reloc_at]
  >- metis_tac[sym_jump_dest_conc_reloc_at]
  >- metis_tac[asm_sym_exceptional_op_own_at] >>
  rpt strip_tac >> gvs[asm_sym_rel_own_at_def] >>
  metis_tac[table_dest_offset_reloc]
QED

Theorem asm_sym_inst_step_mode_at:
  asm_static_wf_tbl p /\ code_jump_map_ok p lo o2pc /\
  asm_sym_rel_own_at sh lo p env own cs ss /\ MEM ai p ==>
  bridge_result (asm_sym_rel_own_at sh lo p env own)
    (if sh = ShapeO2 /\ allow_own then sym_step_own_tbl p env own ai ss
     else if allow_own then sym_step_own p env own ai ss
     else sym_step p env ai ss)
    (asm_step lo o2pc ai cs)
Proof
  strip_tac >>
  drule_all asm_sym_mode_suppliers >>
  disch_then (qspec_then `allow_own` strip_assume_tac) >>
  irule asm_sym_inst_step_mode_from_interfaces >> asm_rewrite_tac[]
QED

Theorem asm_sym_step_mode_replay:
  asm_static_wf_tbl p /\ code_jump_map_ok p lo o2pc /\
  asm_sym_rel_own_at sh lo p env own cs ss /\
  asm_block_at p cs.as_pc [ai] /\
  asm_step lo o2pc ai cs = AsmOK cs' /\
  (!msg. (if sh = ShapeO2 /\ allow_own then sym_step_own_tbl p env own ai ss
          else if allow_own then sym_step_own p env own ai ss
          else sym_step p env ai ss) <> SymBad msg) ==>
  ?ss'. sym_steps_mode_at sh allow_own p env own 1 ss = SymOK ss' /\
    asm_sym_rel_own_at sh lo p env own cs' ss'
Proof
  strip_tac >>
  drule_all asm_sym_mode_suppliers >>
  disch_then (qspec_then `allow_own` strip_assume_tac) >>
  irule asm_sym_step_mode_replay_from_interfaces >> asm_rewrite_tac[] >>
  qexistsl_tac [`ai`, `cs`, `o2pc`] >> asm_rewrite_tac[]
QED

Theorem asm_sym_steps_mode_sim_at:
  asm_static_wf_tbl p /\ code_jump_map_ok p lo o2pc /\
  asm_sym_rel_own_at sh lo p env own cs ss /\
  sym_steps_mode_at sh allow_own p env own n ss = SymOK ss' ==>
  ?cs'. asm_steps lo o2pc p n cs = AsmOK cs' /\
    asm_sym_rel_own_at sh lo p env own cs' ss'
Proof
  strip_tac >>
  drule_all asm_sym_mode_suppliers >>
  disch_then (qspec_then `allow_own` strip_assume_tac) >>
  irule asm_sym_steps_mode_from_interfaces >> asm_rewrite_tac[] >>
  qexistsl_tac [`allow_own`, `ss`] >> asm_rewrite_tac[]
QED

Theorem asm_sym_steps_mode_sim:
  asm_static_wf p /\ code_labels_agree p lo /\
  asm_sym_rel_own lo p env own cs ss /\
  sym_steps_mode allow_own p env own n ss = SymOK ss' ==>
  ?cs'. asm_steps lo (build_offset_to_pc p) p n cs = AsmOK cs' /\
    asm_sym_rel_own lo p env own cs' ss'
Proof
  strip_tac >>
  `code_jump_map_ok p lo (build_offset_to_pc p)` by
    (irule code_jump_map_ok_at_static_wf >> fs[code_labels_agree_def]) >>
  irule (SIMP_RULE (srw_ss()) []
    (Q.INST [`sh` |-> `ShapeO1`] asm_sym_steps_mode_sim_at)) >>
  fs[asm_static_wf_iff_tbl] >>
  qexistsl_tac [`allow_own`, `ss`] >> simp[]
QED
