Theory o2WalkRtaRetpc
Ancestors
  o2WalkRtaCfg o2WalkRtaOrigin o2WalkRetpcFrame o2UnitShapeDefs unitShapeDefs
  rtaDefs venomExecProps venomWf venomWfProps venomInst unitLabelMapIdentity
  copyPhiVarOrigin list pred_set

Overload rta_retained_opcode[local] =
  ``\op. ~MEM op [JNZ; ISZERO; ASSERT; JMP; REVERT]``

Theorem rta_nonrevert_member[local]:
  wf_function fn /\ MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions /\
  i.inst_opcode <> REVERT ==> ~is_revert_label fn bb.bb_label
Proof
  strip_tac >>
  `lookup_block bb.bb_label fn.fn_blocks = SOME bb` by
    (irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
  simp[is_revert_label_def, is_simple_revert_block_def] >>
  Cases_on `bb.bb_instructions` >> gvs[] >>
  Cases_on `t` >> gvs[]
QED

Theorem rta_walk_members[local]:
  wf_function fn /\ EVERY (inst_shape_ok_at ShapeO2) (fn_insts fn) /\
  dst = FST (rta_transform_function_supply s fn) ==>
  !i. rta_retained_opcode i.inst_opcode ==>
    (MEM i (fn_insts dst) <=> MEM i (fn_insts fn)) /\
    (MEM i (fn_insts (reachable_fn dst)) <=> MEM i (fn_insts (reachable_fn fn)))
Proof
  strip_tac >>
  drule_all_then strip_assume_tac rta_walk_graph >>
  drule_all_then strip_assume_tac rta_walk_reachable_edges >>
  `(!c. MEM c dst.fn_blocks ==> ?b. MEM b fn.fn_blocks /\ b.bb_label = c.bb_label) /\
   (!b. MEM b fn.fn_blocks ==> ?c. MEM c dst.fn_blocks /\ b.bb_label = c.bb_label)` by
    (conj_tac
     >- (qx_gen_tac `c` >> disch_tac >>
         qpat_assum `fn_labels dst = fn_labels fn`
           (mp_tac o AP_TERM ``MEM ((c:basic_block).bb_label)``) >>
         BETA_TAC >> PURE_REWRITE_TAC [fn_labels_def, MEM_MAP] >> metis_tac[]) >>
     qx_gen_tac `b` >> disch_tac >>
     qpat_assum `fn_labels dst = fn_labels fn`
       (mp_tac o AP_TERM ``MEM ((b:basic_block).bb_label)``) >>
     BETA_TAC >> PURE_REWRITE_TAC [fn_labels_def, MEM_MAP] >> metis_tac[]) >>
  `!b c i. MEM b fn.fn_blocks /\ MEM c dst.fn_blocks /\ b.bb_label = c.bb_label /\
           rta_retained_opcode i.inst_opcode ==>
     (MEM i c.bb_instructions <=> MEM i b.bb_instructions)` by
    (BETA_TAC >> rpt gen_tac >> strip_tac >>
     `?source. MEM source fn.fn_blocks /\ source.bb_label = c.bb_label /\
        (MEM i c.bb_instructions <=> MEM i source.bb_instructions)` by
       (mp_tac (Q.INST [`b` |-> `c`] rta_walk_block_frame) >>
        impl_tac >- metis_tac[] >> strip_tac >> qexists `source` >> fs[]) >>
     `lookup_block c.bb_label fn.fn_blocks = SOME b /\
      lookup_block c.bb_label fn.fn_blocks = SOME source` by
       (conj_tac >> irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
     metis_tac[optionTheory.SOME_11]) >>
  qpat_x_assum `dst = FST _` (K ALL_TAC) >>
  rpt gen_tac >> disch_tac >> conj_tac
  >- (simp[fn_insts_MEM] >> metis_tac[]) >>
  `!b c j. MEM b fn.fn_blocks /\ MEM c dst.fn_blocks /\ b.bb_label = c.bb_label /\
           rta_retained_opcode j.inst_opcode /\ MEM j b.bb_instructions ==>
    (fn_reachable dst c.bb_label <=> fn_reachable fn b.bb_label) /\
    reachable_inst dst c.bb_label j = reachable_inst fn b.bb_label j` by
    (rpt gen_tac >> strip_tac >>
     `~is_revert_label fn b.bb_label` by
       (match_mp_tac (Q.INST [`i` |-> `j`] rta_nonrevert_member) >> fs[]) >>
     `reachable_preds dst c.bb_label = reachable_preds fn b.bb_label` by metis_tac[] >>
     simp[reachable_inst_def] >> metis_tac[]) >>
  simp[MEM_reachable_fn_insts] >>
  EQ_TAC >> strip_tac >> gvs[reachable_inst_fields] >>
  metis_tac[reachable_inst_fields]
QED

Theorem rta_walk_no_retpc_cond[local]:
  opaque_use_ok fn /\ MEM i (fn_insts fn) /\ i.inst_opcode = JNZ /\
  i.inst_operands = [c; Label a; Label b] /\ retpc_var fn v ==>
  c <> Var v
Proof
  strip_tac >> strip_tac >>
  `MEM (Var v) i.inst_operands` by fs[] >>
  drule_all_then mp_tac opaque_use_ok_retpc_use >>
  simp[retpc_use_ok_def]
QED

Theorem rta_walk_retpc:
  wf_function fn /\ EVERY (inst_shape_ok_at ShapeO2) (fn_insts fn) /\
  retpc_shape_ok fn /\ opaque_use_ok fn /\ ssa_form dst /\
  dst = FST (rta_transform_function_supply s fn) ==>
  retpc_shape_ok dst /\ opaque_use_ok dst
Proof
  strip_tac >>
  mp_tac (BETA_RULE rta_walk_members) >> impl_tac >- simp[] >>
  disch_then assume_tac >>
  `!v. retpc_var dst v <=> retpc_var fn v` by
    (match_mp_tac (BETA_RULE retpc_chain_writers_unchanged) >>
     rpt gen_tac >> strip_tac >> fs[]) >>
  `!v. retpc_var (reachable_fn dst) v <=> retpc_var (reachable_fn fn) v` by
    (match_mp_tac (BETA_RULE retpc_chain_writers_unchanged) >>
     rpt gen_tac >> strip_tac >> fs[]) >>
  `!i v. MEM i (fn_insts dst) /\ MEM v i.inst_outputs /\ retpc_var dst v ==>
    MEM i (fn_insts fn) /\ MEM i.inst_opcode [RETPC_PARAM; ASSIGN; PHI]` by
    (rpt gen_tac >> strip_tac >>
     fs[retpc_var_def] >> drule copy_phi_var_has_writer >> strip_tac >>
     `inst = i` by
       (fs[fn_insts_MEM] >> metis_tac[ssa_form_output_unique]) >>
     gvs[] >> metis_tac[]) >>
  conj_tac
  >- (qpat_x_assum `dst = FST _` (K ALL_TAC) >>
      fs[retpc_shape_ok_def] >> rpt conj_tac
      >- (rpt gen_tac >> strip_tac >>
          `MEM inst (fn_insts (reachable_fn fn))` by (qpat_assum `!i. _ ==> _ /\ (_ <=> _)`
                (qspec_then `inst` mp_tac) >> simp[]) >>
          metis_tac[])
      >- (rpt gen_tac >> strip_tac >>
          `MEM inst (fn_insts (reachable_fn fn))` by (qpat_assum `!i. _ ==> _ /\ (_ <=> _)`
                (qspec_then `inst` mp_tac) >> simp[]) >>
          metis_tac[]) >>
      metis_tac[]) >>
  PURE_REWRITE_TAC [opaque_use_ok_def] >> rpt gen_tac >> strip_tac >> disch_tac >>
  Cases_on `MEM inst (fn_insts fn)` >- metis_tac[opaque_use_ok_retpc_use] >>
  qpat_assum `MEM inst (fn_insts dst)` (strip_assume_tac o REWRITE_RULE [fn_insts_MEM]) >>
  mp_tac (BETA_RULE (Q.INST [`b` |-> `bb`] rta_walk_function_block_origin)) >>
  impl_tac >- metis_tac[] >> strip_tac
  >- (CCONTR_TAC >> qpat_x_assum `~MEM inst (fn_insts fn)` mp_tac >>
      simp[fn_insts_MEM] >> qexists `source` >> fs[]) >>
  `~MEM inst prefix` by
    (strip_tac >> qpat_x_assum `~MEM inst (fn_insts fn)` mp_tac >>
     simp[fn_insts_MEM] >> qexists `source` >> simp[MEM_APPEND]) >>
  `MEM inst tail` by fs[MEM_APPEND] >>
  `MEM i (fn_insts fn)` by
    (simp[fn_insts_MEM] >> qexists `source` >> simp[MEM_APPEND]) >>
  qpat_x_assum `dst = FST _` (K ALL_TAC) >>
  drule_all_then strip_assume_tac rta_walk_rewrite >>
  (`cond <> Var x` by
    (`retpc_var fn x` by
       (qpat_assum `!v. retpc_var dst v <=> _` (qspec_then `x` mp_tac) >> simp[]) >>
     drule_all_then ACCEPT_TAC rta_walk_no_retpc_cond)) >>
  gvs[mk_iszero_inst_def, mk_assert_inst_def, mk_jmp_inst_def] >>
  `MEM <|inst_id := iz; inst_opcode := ISZERO; inst_operands := [cond]; inst_outputs := [tmp]; inst_error_msg := NONE; inst_alloc_pin := NONE|>
       (fn_insts dst)` by
    (simp[fn_insts_MEM] >> qexists `bb` >> simp[]) >>
  qpat_x_assum `!i v. MEM i (fn_insts dst) /\ _ ==> _`
    (qspecl_then [`<|inst_id := iz; inst_opcode := ISZERO; inst_operands := [cond];
                     inst_outputs := [tmp];
                     inst_error_msg := NONE; inst_alloc_pin := NONE|>`, `tmp`] mp_tac) >>
  simp[]
QED
