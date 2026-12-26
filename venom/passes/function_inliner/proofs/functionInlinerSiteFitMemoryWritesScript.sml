Theory functionInlinerSiteFitMemoryWrites
Ancestors
  ptrStaticDiscipline
  functionInlinerSiteFitOrdinarySupport functionInlinerSiteStep
  functionInlinerSiteRun functionInlinerSiteRel o1LowerDloadOccurrence allocaFrontierBound
  o1LowerDloadJointRelation pointerConfinedDefs ptrDiscipline memLocDefs
  contextCodegenRel codegenRel venomExecSemantics venomInst venomWf venomState
  frameRelocationGuardedValues taintAgree words finite_map pred_set list o2PtrRow

(* In a well-formed memory write, the destination is untainted even
   when MSTORE is allowed to write a tainted data word. *)
Triviality inl_fit_write_taint:
  MEM i.inst_opcode [MSTORE;MCOPY;MSTORE8;CALLDATACOPY;CODECOPY;
                     RETURNDATACOPY;DLOADBYTES;EXTCODECOPY] /\
  taint_ok (fn:ir_function) tn i s /\ MEM op i.inst_operands /\
  (i.inst_opcode = MSTORE ==> ?value. i.inst_operands = [op;value]) ==>
  op_taint tn op = {}
Proof
  strip_tac >>
  qpat_x_assum `taint_ok _ _ _ _`
    (qspec_then `op` mp_tac o CONJUNCT1 o REWRITE_RULE [taint_ok_def]) >>
  fs[MEM] >> strip_tac >>
  `?value. i.inst_operands = [op;value]` by metis_tac[] >> fs[]
QED

(* A successful write fixes the source operands, including the account
   operand before the destination in EXTCODECOPY. *)
Triviality inl_fit_write_source_args:
  MEM i.inst_opcode [MSTORE;MCOPY;MSTORE8;CALLDATACOPY;CODECOPY;
                     RETURNDATACOPY;DLOADBYTES;EXTCODECOPY] /\
  inst_wf i /\ step_inst_base i s = OK post ==>
  i.inst_outputs = [] /\
  (?values. eval_operands i.inst_operands s = SOME values) /\
  ((MEM i.inst_opcode [MSTORE;MSTORE8] /\ ?d v. i.inst_operands = [d;v]) \/
   (MEM i.inst_opcode [MCOPY;CALLDATACOPY;CODECOPY;RETURNDATACOPY;DLOADBYTES] /\
    ?d r l. i.inst_operands = [d;r;l]) \/
   (i.inst_opcode = EXTCODECOPY /\ ?a d r l. i.inst_operands = [a;d;r;l]))
Proof
  simp[MEM] >> strip_tac >>
  gvs[inst_wf_def, LENGTH_EQ_NUM_compute] >>
  qpat_x_assum `step_inst_base _ _ = OK _` mp_tac >>
  simp[step_inst_base_opcode_eqs, exec_write2_def, eval_operands_def, AllCaseEqs()] >>
  metis_tac[]
QED

Triviality inl_fit_write_finish:
  i.inst_outputs = [] /\ f.if_tvar = tn.t_var /\ step_inst_base i f.if_state = OK post /\
  (?s' t'. step_inst_base i f.if_state = OK s' /\ step_inst_base j t = OK t' /\
    inl_R lo D (step_taint i f.if_state s' tn) sites dyn clone_ids
      ((f with if_state := s')::rest) t') ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i (OK post) (step_inst_base j t)
Proof
  strip_tac >> gvs[] >> irule inl_nooutput_effect >> simp[]
QED

fun write_map_arg opq xq =
  qpat_assum `!op x. MEM op _ /\ eval_operand op _ = SOME x ==> _`
    (qspecl_then [opq,xq] mp_tac) >> (impl_tac >- simp[]);

Triviality inl_fit_copy_ranges:
  MEM i.inst_opcode [MCOPY;CALLDATACOPY;CODECOPY;RETURNDATACOPY;DLOADBYTES] /\
  i.inst_operands = [d;r;l] /\ eval_operand d s = SOME p /\
  eval_operand r s = SOME src /\ eval_operand l s = SOME len ==>
  source_memory_write_ranges i s = [(w2n p,w2n len)] /\
  mem_write_ops i = SOME <|iao_ofst := d; iao_size := SOME l; iao_max_size := SOME l|> /\
  (i.inst_opcode <> MCOPY ==> mem_read_ops i = NONE)
Proof
  simp[MEM] >> strip_tac >>
  simp[source_memory_write_ranges_def, sized_source_write_range_def,
       mem_write_ops_def, mem_read_ops_def]
QED

Triviality inl_fit_copy_scalar_offsets:
  MEM i.inst_opcode [MCOPY;CALLDATACOPY;CODECOPY;RETURNDATACOPY;DLOADBYTES] /\
  i.inst_operands = [d;r;l] /\ (op = l \/ i.inst_opcode <> MCOPY /\ op = r) /\
  FILTER ($= op) i.inst_operands = [op] /\
  (mem_read_ops i = SOME io \/ mem_write_ops i = SOME io) ==>
  io.iao_ofst <> op
Proof
  strip_tac >>
  `d <> op` by (CCONTR_TAC >> gvs[AllCaseEqs()]) >>
  `i.inst_opcode = MCOPY ==> r <> op` by
    (strip_tac >> CCONTR_TAC >> gvs[AllCaseEqs()]) >>
  qpat_x_assum `MEM i.inst_opcode _` mp_tac >>
  pure_rewrite_tac[MEM] >> strip_tac >>
  gvs[mem_read_ops_def, mem_write_ops_def]
QED

Triviality inl_fit_extcopy_scalar_offsets:
  i.inst_opcode = EXTCODECOPY /\ i.inst_operands = [a;d;r;l] /\
  (op = a \/ op = r \/ op = l) /\ FILTER ($= op) i.inst_operands = [op] /\
  (mem_read_ops i = SOME io \/ mem_write_ops i = SOME io) ==>
  io.iao_ofst <> op
Proof
  strip_tac >> `d <> op` by (CCONTR_TAC >> gvs[AllCaseEqs()]) >>
  gvs[mem_read_ops_def, mem_write_ops_def]
QED

fun write_clean_arg opq xq offsets =
  write_map_arg opq xq >> strip_tac >>
  qpat_assum `!op. MEM op _ /\ _ ==> _` (qspec_then opq mp_tac) >>
  (impl_tac >- (conj_tac >- simp[] >> offsets)) >> strip_tac >>
  qpat_assum `!op. MEM op _ ==> op_taint _ op = {}` (qspec_then opq mp_tac) >>
  (impl_tac >- simp[]) >> strip_tac >>
  qpat_x_assum `inl_value_agree _ _ _ _ _ _ _` mp_tac >>
  simp[inl_value_agree_def, word_agree_except_empty];

fun write_range opq pq qq lenq maskq defs =
  qpat_assum `!op x y len mask. inl_value_agree _ _ _ _ _ _ _ /\ _ ==> _`
    (qspecl_then [opq,pq,qq,lenq,maskq] mp_tac) >>
  (impl_tac >- (conj_tac >- (simp[] >> TRY (first_assum ACCEPT_TAC) >> metis_tac[]) >>
                 simp (MEM :: defs))) >> simp[];

Triviality inl_fit_copy_scalar_offsets_addr_only:
  MEM i.inst_opcode [MCOPY;CALLDATACOPY;CODECOPY;RETURNDATACOPY;DLOADBYTES] /\
  i.inst_operands = [d;r;l] /\ (op = l \/ i.inst_opcode <> MCOPY /\ op = r) ==>
  !v. op = Var v ==> ~ptr_addr_only v i
Proof
  simp[MEM] >> rpt strip_tac >>
  gvs[ptr_addr_only_def, mem_read_ops_def, mem_write_ops_def, AllCaseEqs()]
QED

Triviality inl_fit_extcopy_scalar_offsets_addr_only:
  i.inst_opcode = EXTCODECOPY /\ i.inst_operands = [a;d;r;l] /\
  (op = a \/ op = r \/ op = l) ==>
  !v. op = Var v ==> ~ptr_addr_only v i
Proof
  rpt strip_tac >>
  gvs[ptr_addr_only_def, mem_read_ops_def, mem_write_ops_def, AllCaseEqs()]
QED

Theorem inl_fit_memory_write_effect_operands_addr_only:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_operands_mapped f.if_var i j /\ j.inst_opcode = i.inst_opcode /\ inst_wf i /\
  MEM i.inst_opcode [MSTORE;MCOPY;MSTORE8;CALLDATACOPY;CODECOPY;
                     RETURNDATACOPY;DLOADBYTES;EXTCODECOPY] /\
  active_inst f.if_fn i f.if_state /\ opaque_use_ok f.if_fn /\
  access_ok lo f.if_prov (f.if_fn with fn_blocks := []) i f.if_state /\
  taint_ok f.if_fn tn i f.if_state /\
  (!op. MEM op i.inst_operands /\
    (!v. op = Var v ==> ~ptr_addr_only v i) ==>
    op_prov f.if_prov op = NONE /\ op_prov f.if_occ op = NONE) /\
  occurrence_env_ok (dyn_floor C vs) B (f.if_owner::MAP (\u. u.of_owner) U)
    f.if_occ f.if_prov /\ ld_joint_erasure sites B /\
  ld_joint_geometry sites FEMPTY lo (f.if_owner::MAP (\u. u.of_owner) U) /\
  (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites FEMPTY) /\
  inl_dynamic_geometry (dyn_floor C vs) dyn f.if_state t /\
  step_inst_base i f.if_state = OK post ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i
    (OK post) (step_inst_base j t)
Proof
  strip_tac >>
  `~MEM i.inst_opcode [ASSIGN;PHI;RET;RETFMP;DRET] /\
   ~MEM i.inst_opcode [INVOKE;LT;GT;EQ;SETFMP] /\
   ~is_pointer_preserving_op i.inst_opcode` by
    (qpat_x_assum `MEM i.inst_opcode _` mp_tac >>
     pure_rewrite_tac[MEM] >> strip_tac >> simp[is_pointer_preserving_op_def]) >>
  `!op x. MEM op i.inst_operands /\ eval_operand op f.if_state = SOME x ==>
    ?y. eval_operand (inl_map_operand f.if_var op) t = SOME y /\
        inl_value_agree sites dyn (op_prov f.if_occ op) (op_prov f.if_prov op)
          (op_taint tn op) x y` by
    (rpt strip_tac >> irule inl_mapped_regular_operand >> simp[] >>
     conj_tac >- (qexists_tac `i` >> fs[MEM]) >> metis_tac[]) >>
  `!op x y len mask. inl_value_agree sites dyn (op_prov f.if_occ op)
       (op_prov f.if_prov op) {} x y /\
       ((?io. MEM (w2n x,len) (source_memory_write_ranges i f.if_state) /\
              mem_write_ops i = SOME io /\ io.iao_ofst = op) \/
        (?io. MEM (w2n x,len) (source_memory_read_ranges i f.if_state) /\
              mem_read_ops i = SOME io /\ io.iao_ofst = op)) ==>
      !k. k < len /\ w2n x+k NOTIN mask ==>
         inl_memory_demand sites dyn lo mask (w2n x+k) (w2n y+k)` by
    (rpt strip_tac >> irule inl_fit_ordinary_range_demands >> simp[] >>
     qexistsl_tac [`B`,`f.if_prov`,`f.if_occ`,`dyn_floor C vs`,`f.if_fn`,`i`,`io`,
       `len`,`f.if_owner::MAP (\u. u.of_owner) U`,`f.if_state`,`t`] >> simp[]) >>
  `!a b a' b'. inl_memory_demand sites dyn lo {} a b /\
                 inl_memory_demand sites dyn lo {} a' b' ==> (a = a' <=> b = b')` by
    metis_tac[inl_empty_mask_injective] >>
  drule_all inl_fit_write_source_args >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (CONJUNCTS_THEN2 strip_assume_tac strip_assume_tac))
  >- (rename1 `i.inst_operands = [d;v]` >>
      qpat_x_assum `eval_operands _ _ = SOME _` mp_tac >>
      simp[eval_operands_def, AllCaseEqs()] >> strip_tac >>
      rename1 `eval_operand d f.if_state = SOME p` >>
      rename1 `eval_operand v f.if_state = SOME value` >>
      `op_taint tn d = {}` by
        (irule inl_fit_write_taint >> qexistsl_tac [`f.if_fn`,`i`,`f.if_state`] >>
         fs[MEM]) >>
      write_map_arg `d` `p` >> disch_then (qx_choose_then `q` strip_assume_tac) >>
      write_map_arg `v` `value` >> disch_then (qx_choose_then `value'` strip_assume_tac) >>
      `op_prov f.if_prov v = NONE /\ op_prov f.if_occ v = NONE` by
        (qpat_assum `!op. MEM op _ /\ (!v. _ ==> _) ==> _` (qspec_then `v` mp_tac) >>
         impl_tac >-
           (simp[MEM] >> rpt strip_tac >>
            gvs[MEM, ptr_addr_only_def, mem_read_ops_def, mem_write_ops_def, AllCaseEqs()]) >>
         simp[]) >>
      `word_agree_except (op_taint tn v) value value'` by metis_tac[inl_fit_value_no_prov] >>
      `j.inst_operands = [inl_map_operand f.if_var d;inl_map_operand f.if_var v]` by
        fs[inl_operands_mapped_def] >>
      Cases_on `i.inst_opcode = MSTORE`
      >- (`!k. k < 32 ==> inl_memory_demand sites dyn lo {} (w2n p+k) (w2n q+k)` by
            write_range `d` `p` `q` `32` `{}`
              [mem_write_ops_def, source_memory_write_ranges_def, fixed_source_write_range_def] >>
          irule inl_fit_write_finish >> reverse conj_tac >- simp[] >>
          irule inl_mstore_step >> gvs[]) >>
      `i.inst_opcode = MSTORE8` by fs[MEM] >>
      `op_taint tn v = {}` by
        (irule inl_fit_write_taint >> qexistsl_tac [`f.if_fn`,`i`,`f.if_state`] >> simp[]) >>
      `value' = value` by metis_tac[word_agree_except_empty] >>
      `!k. k < 1 ==> inl_memory_demand sites dyn lo {} (w2n p+k) (w2n q+k)` by
        write_range `d` `p` `q` `1` `{}`
          [mem_write_ops_def, source_memory_write_ranges_def, fixed_source_write_range_def] >>
      irule inl_clean_write_step >> gvs[MEM, eval_operands_def])
  >- (rename1 `i.inst_operands = [d;r;l]` >>
      qpat_x_assum `eval_operands _ _ = SOME _` mp_tac >>
      simp[eval_operands_def, AllCaseEqs()] >> strip_tac >>
      rename1 `eval_operand d f.if_state = SOME p` >>
      rename1 `eval_operand r f.if_state = SOME src` >>
      rename1 `eval_operand l f.if_state = SOME len` >>
      `!op. MEM op i.inst_operands ==> op_taint tn op = {}` by
        (rpt strip_tac >> irule inl_fit_write_taint >>
         qexistsl_tac [`f.if_fn`,`i`,`f.if_state`] >> fs[MEM] >> metis_tac[]) >>
      `op_taint tn d = {}` by
        (qpat_assum `!op. MEM op _ ==> op_taint _ op = {}` (qspec_then `d` mp_tac) >> simp[]) >>
      write_map_arg `d` `p` >> disch_then (qx_choose_then `q` strip_assume_tac) >>
      `eval_operand (inl_map_operand f.if_var l) t = SOME len` by
        write_clean_arg `l` `len`
          (mp_tac (Q.INST [`op` |-> `l`] inl_fit_copy_scalar_offsets_addr_only) >> simp[]) >>
      `j.inst_operands = MAP (inl_map_operand f.if_var) [d;r;l]` by fs[inl_operands_mapped_def] >>
      drule_all inl_fit_copy_ranges >> strip_tac >>
      `!k. k < w2n len ==> inl_memory_demand sites dyn lo {} (w2n p+k) (w2n q+k)` by
        write_range `d` `p` `q` `w2n len` `{}` [] >>
      Cases_on `i.inst_opcode = MCOPY`
      >- (`op_taint tn r = {}` by
            (qpat_assum `!op. MEM op _ ==> op_taint _ op = {}` (qspec_then `r` mp_tac) >> simp[]) >>
          write_map_arg `r` `src` >> disch_then (qx_choose_then `src'` strip_assume_tac) >>
          `!k. k < w2n len /\ w2n src+k NOTIN tn.t_mem ==>
             inl_memory_demand sites dyn lo tn.t_mem (w2n src+k) (w2n src'+k)` by
            write_range `r` `src` `src'` `w2n len` `tn.t_mem`
              [mem_read_ops_def,source_memory_read_ranges_def] >>
          irule inl_fit_write_finish >> reverse conj_tac >- simp[] >>
          irule inl_mcopy_step >> gvs[]) >>
      `eval_operand (inl_map_operand f.if_var r) t = SOME src` by
        write_clean_arg `r` `src`
          (mp_tac (Q.INST [`op` |-> `r`] inl_fit_copy_scalar_offsets_addr_only) >> simp[]) >>
      irule inl_clean_write_step >> gvs[MEM, eval_operands_def]) >>
  rename1 `i.inst_operands = [a;d;r;l]` >>
  qpat_x_assum `eval_operands _ _ = SOME _` mp_tac >>
  simp[eval_operands_def, AllCaseEqs()] >> strip_tac >>
  rename1 `eval_operand a f.if_state = SOME addr` >>
  rename1 `eval_operand d f.if_state = SOME p` >>
  rename1 `eval_operand r f.if_state = SOME src` >>
  rename1 `eval_operand l f.if_state = SOME len` >>
  `!op. MEM op i.inst_operands ==> op_taint tn op = {}` by
    (rpt strip_tac >> irule inl_fit_write_taint >>
     qexistsl_tac [`f.if_fn`,`i`,`f.if_state`] >> simp[]) >>
  `op_taint tn d = {}` by
    (qpat_assum `!op. MEM op _ ==> op_taint _ op = {}` (qspec_then `d` mp_tac) >> simp[]) >>
  write_map_arg `d` `p` >> disch_then (qx_choose_then `q` strip_assume_tac) >>
  `eval_operand (inl_map_operand f.if_var a) t = SOME addr` by
    write_clean_arg `a` `addr`
      (mp_tac (Q.INST [`op` |-> `a`] inl_fit_extcopy_scalar_offsets_addr_only) >> simp[]) >>
  `eval_operand (inl_map_operand f.if_var r) t = SOME src` by
    write_clean_arg `r` `src`
      (mp_tac (Q.INST [`op` |-> `r`] inl_fit_extcopy_scalar_offsets_addr_only) >> simp[]) >>
  `eval_operand (inl_map_operand f.if_var l) t = SOME len` by
    write_clean_arg `l` `len`
      (mp_tac (Q.INST [`op` |-> `l`] inl_fit_extcopy_scalar_offsets_addr_only) >> simp[]) >>
  `j.inst_operands = MAP (inl_map_operand f.if_var) [a;d;r;l]` by fs[inl_operands_mapped_def] >>
  `!k. k < w2n len ==> inl_memory_demand sites dyn lo {} (w2n p+k) (w2n q+k)` by
    write_range `d` `p` `q` `w2n len` `{}`
      [mem_write_ops_def, source_memory_write_ranges_def, sized_source_write_range_def] >>
  irule inl_clean_write_step >> gvs[MEM, eval_operands_def]
QED

Theorem inl_fit_memory_write_effect_operands:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_operands_mapped f.if_var i j /\ j.inst_opcode = i.inst_opcode /\ inst_wf i /\
  MEM i.inst_opcode [MSTORE;MCOPY;MSTORE8;CALLDATACOPY;CODECOPY;
                     RETURNDATACOPY;DLOADBYTES;EXTCODECOPY] /\
  active_inst f.if_fn i f.if_state /\ opaque_use_ok f.if_fn /\
  access_ok lo f.if_prov (f.if_fn with fn_blocks := []) i f.if_state /\
  taint_ok f.if_fn tn i f.if_state /\
  (!op. MEM op i.inst_operands /\
    (FILTER ($= op) i.inst_operands = [op] ==>
     !io. mem_read_ops i = SOME io \/ mem_write_ops i = SOME io ==> io.iao_ofst <> op) ==>
    op_prov f.if_prov op = NONE /\ op_prov f.if_occ op = NONE) /\
  occurrence_env_ok (dyn_floor C vs) B (f.if_owner::MAP (\u. u.of_owner) U)
    f.if_occ f.if_prov /\ ld_joint_erasure sites B /\
  ld_joint_geometry sites FEMPTY lo (f.if_owner::MAP (\u. u.of_owner) U) /\
  (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites FEMPTY) /\
  inl_dynamic_geometry (dyn_floor C vs) dyn f.if_state t /\
  step_inst_base i f.if_state = OK post ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i
    (OK post) (step_inst_base j t)
Proof
  strip_tac >>
  `~MEM i.inst_opcode [ASSIGN;PHI;RET;RETFMP;DRET] /\
   ~MEM i.inst_opcode [INVOKE;LT;GT;EQ;SETFMP] /\
   ~is_pointer_preserving_op i.inst_opcode` by
    (qpat_x_assum `MEM i.inst_opcode _` mp_tac >>
     pure_rewrite_tac[MEM] >> strip_tac >> simp[is_pointer_preserving_op_def]) >>
  `!op x. MEM op i.inst_operands /\ eval_operand op f.if_state = SOME x ==>
    ?y. eval_operand (inl_map_operand f.if_var op) t = SOME y /\
        inl_value_agree sites dyn (op_prov f.if_occ op) (op_prov f.if_prov op)
          (op_taint tn op) x y` by
    (rpt strip_tac >> irule inl_mapped_regular_operand >> simp[] >>
     conj_tac >- (qexists_tac `i` >> fs[MEM]) >> metis_tac[]) >>
  `!op x y len mask. inl_value_agree sites dyn (op_prov f.if_occ op)
       (op_prov f.if_prov op) {} x y /\
       ((?io. MEM (w2n x,len) (source_memory_write_ranges i f.if_state) /\
              mem_write_ops i = SOME io /\ io.iao_ofst = op) \/
        (?io. MEM (w2n x,len) (source_memory_read_ranges i f.if_state) /\
              mem_read_ops i = SOME io /\ io.iao_ofst = op)) ==>
      !k. k < len /\ w2n x+k NOTIN mask ==>
         inl_memory_demand sites dyn lo mask (w2n x+k) (w2n y+k)` by
    (rpt strip_tac >> irule inl_fit_ordinary_range_demands >> simp[] >>
     qexistsl_tac [`B`,`f.if_prov`,`f.if_occ`,`dyn_floor C vs`,`f.if_fn`,`i`,`io`,
       `len`,`f.if_owner::MAP (\u. u.of_owner) U`,`f.if_state`,`t`] >> simp[]) >>
  `!a b a' b'. inl_memory_demand sites dyn lo {} a b /\
                 inl_memory_demand sites dyn lo {} a' b' ==> (a = a' <=> b = b')` by
    metis_tac[inl_empty_mask_injective] >>
  drule_all inl_fit_write_source_args >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (CONJUNCTS_THEN2 strip_assume_tac strip_assume_tac))
  >- (rename1 `i.inst_operands = [d;v]` >>
      qpat_x_assum `eval_operands _ _ = SOME _` mp_tac >>
      simp[eval_operands_def, AllCaseEqs()] >> strip_tac >>
      rename1 `eval_operand d f.if_state = SOME p` >>
      rename1 `eval_operand v f.if_state = SOME value` >>
      `op_taint tn d = {}` by
        (irule inl_fit_write_taint >> qexistsl_tac [`f.if_fn`,`i`,`f.if_state`] >>
         fs[MEM]) >>
      write_map_arg `d` `p` >> disch_then (qx_choose_then `q` strip_assume_tac) >>
      write_map_arg `v` `value` >> disch_then (qx_choose_then `value'` strip_assume_tac) >>
      `op_prov f.if_prov v = NONE /\ op_prov f.if_occ v = NONE` by
        (qpat_assum `!op. MEM op _ /\ (_ ==> _) ==> _` (qspec_then `v` mp_tac) >>
         simp[MEM] >> impl_tac >- (Cases_on `d = v` >> fs[MEM,mem_read_ops_def,mem_write_ops_def]) >>
         simp[]) >>
      `word_agree_except (op_taint tn v) value value'` by metis_tac[inl_fit_value_no_prov] >>
      `j.inst_operands = [inl_map_operand f.if_var d;inl_map_operand f.if_var v]` by
        fs[inl_operands_mapped_def] >>
      Cases_on `i.inst_opcode = MSTORE`
      >- (`!k. k < 32 ==> inl_memory_demand sites dyn lo {} (w2n p+k) (w2n q+k)` by
            write_range `d` `p` `q` `32` `{}`
              [mem_write_ops_def, source_memory_write_ranges_def, fixed_source_write_range_def] >>
          irule inl_fit_write_finish >> reverse conj_tac >- simp[] >>
          irule inl_mstore_step >> gvs[]) >>
      `i.inst_opcode = MSTORE8` by fs[MEM] >>
      `op_taint tn v = {}` by
        (irule inl_fit_write_taint >> qexistsl_tac [`f.if_fn`,`i`,`f.if_state`] >> simp[]) >>
      `value' = value` by metis_tac[word_agree_except_empty] >>
      `!k. k < 1 ==> inl_memory_demand sites dyn lo {} (w2n p+k) (w2n q+k)` by
        write_range `d` `p` `q` `1` `{}`
          [mem_write_ops_def, source_memory_write_ranges_def, fixed_source_write_range_def] >>
      irule inl_clean_write_step >> gvs[MEM, eval_operands_def])
  >- (rename1 `i.inst_operands = [d;r;l]` >>
      qpat_x_assum `eval_operands _ _ = SOME _` mp_tac >>
      simp[eval_operands_def, AllCaseEqs()] >> strip_tac >>
      rename1 `eval_operand d f.if_state = SOME p` >>
      rename1 `eval_operand r f.if_state = SOME src` >>
      rename1 `eval_operand l f.if_state = SOME len` >>
      `!op. MEM op i.inst_operands ==> op_taint tn op = {}` by
        (rpt strip_tac >> irule inl_fit_write_taint >>
         qexistsl_tac [`f.if_fn`,`i`,`f.if_state`] >> fs[MEM] >> metis_tac[]) >>
      `op_taint tn d = {}` by
        (qpat_assum `!op. MEM op _ ==> op_taint _ op = {}` (qspec_then `d` mp_tac) >> simp[]) >>
      write_map_arg `d` `p` >> disch_then (qx_choose_then `q` strip_assume_tac) >>
      `eval_operand (inl_map_operand f.if_var l) t = SOME len` by
        write_clean_arg `l` `len`
          (disch_tac >> gen_tac >> disch_tac >> irule inl_fit_copy_scalar_offsets >>
           qexistsl_tac [`d`,`i`,`l`,`r`] >> simp[]) >>
      `j.inst_operands = MAP (inl_map_operand f.if_var) [d;r;l]` by fs[inl_operands_mapped_def] >>
      drule_all inl_fit_copy_ranges >> strip_tac >>
      `!k. k < w2n len ==> inl_memory_demand sites dyn lo {} (w2n p+k) (w2n q+k)` by
        write_range `d` `p` `q` `w2n len` `{}` [] >>
      Cases_on `i.inst_opcode = MCOPY`
      >- (`op_taint tn r = {}` by
            (qpat_assum `!op. MEM op _ ==> op_taint _ op = {}` (qspec_then `r` mp_tac) >> simp[]) >>
          write_map_arg `r` `src` >> disch_then (qx_choose_then `src'` strip_assume_tac) >>
          `!k. k < w2n len /\ w2n src+k NOTIN tn.t_mem ==>
             inl_memory_demand sites dyn lo tn.t_mem (w2n src+k) (w2n src'+k)` by
            write_range `r` `src` `src'` `w2n len` `tn.t_mem`
              [mem_read_ops_def,source_memory_read_ranges_def] >>
          irule inl_fit_write_finish >> reverse conj_tac >- simp[] >>
          irule inl_mcopy_step >> gvs[]) >>
      `eval_operand (inl_map_operand f.if_var r) t = SOME src` by
        write_clean_arg `r` `src`
          (disch_tac >> gen_tac >> disch_tac >> irule inl_fit_copy_scalar_offsets >>
           qexistsl_tac [`d`,`i`,`l`,`r`] >> simp[]) >>
      irule inl_clean_write_step >> gvs[MEM, eval_operands_def]) >>
  rename1 `i.inst_operands = [a;d;r;l]` >>
  qpat_x_assum `eval_operands _ _ = SOME _` mp_tac >>
  simp[eval_operands_def, AllCaseEqs()] >> strip_tac >>
  rename1 `eval_operand a f.if_state = SOME addr` >>
  rename1 `eval_operand d f.if_state = SOME p` >>
  rename1 `eval_operand r f.if_state = SOME src` >>
  rename1 `eval_operand l f.if_state = SOME len` >>
  `!op. MEM op i.inst_operands ==> op_taint tn op = {}` by
    (rpt strip_tac >> irule inl_fit_write_taint >>
     qexistsl_tac [`f.if_fn`,`i`,`f.if_state`] >> simp[]) >>
  `op_taint tn d = {}` by
    (qpat_assum `!op. MEM op _ ==> op_taint _ op = {}` (qspec_then `d` mp_tac) >> simp[]) >>
  write_map_arg `d` `p` >> disch_then (qx_choose_then `q` strip_assume_tac) >>
  `eval_operand (inl_map_operand f.if_var a) t = SOME addr` by
    write_clean_arg `a` `addr`
      (disch_tac >> gen_tac >> disch_tac >> irule inl_fit_extcopy_scalar_offsets >>
       qexistsl_tac [`a`,`d`,`i`,`l`,`r`] >> simp[]) >>
  `eval_operand (inl_map_operand f.if_var r) t = SOME src` by
    write_clean_arg `r` `src`
      (disch_tac >> gen_tac >> disch_tac >> irule inl_fit_extcopy_scalar_offsets >>
       qexistsl_tac [`a`,`d`,`i`,`l`,`r`] >> simp[]) >>
  `eval_operand (inl_map_operand f.if_var l) t = SOME len` by
    write_clean_arg `l` `len`
      (disch_tac >> gen_tac >> disch_tac >> irule inl_fit_extcopy_scalar_offsets >>
       qexistsl_tac [`a`,`d`,`i`,`l`,`r`] >> simp[]) >>
  `j.inst_operands = MAP (inl_map_operand f.if_var) [a;d;r;l]` by fs[inl_operands_mapped_def] >>
  `!k. k < w2n len ==> inl_memory_demand sites dyn lo {} (w2n p+k) (w2n q+k)` by
    write_range `d` `p` `q` `w2n len` `{}`
      [mem_write_ops_def, source_memory_write_ranges_def, sized_source_write_range_def] >>
  irule inl_clean_write_step >> gvs[MEM, eval_operands_def]
QED

Theorem inl_fit_memory_write_effect:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_operands_mapped f.if_var i j /\ j.inst_opcode = i.inst_opcode /\ inst_wf i /\
  MEM i.inst_opcode [MSTORE;MCOPY;MSTORE8;CALLDATACOPY;CODECOPY;
                     RETURNDATACOPY;DLOADBYTES;EXTCODECOPY] /\
  active_inst f.if_fn i f.if_state /\ opaque_use_ok f.if_fn /\
  access_ok lo f.if_prov (f.if_fn with fn_blocks := []) i f.if_state /\
  taint_ok f.if_fn tn i f.if_state /\
  occ_frame_reachable vs C stk PG f.if_prov tn f.if_fn i f.if_state
    n f.if_owner U B HP f.if_occ /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (f.if_owner::MAP (\u. u.of_owner) U)
    f.if_occ f.if_prov /\ ld_joint_erasure sites B /\
  ld_joint_geometry sites FEMPTY lo (f.if_owner::MAP (\u. u.of_owner) U) /\
  (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites FEMPTY) /\
  inl_dynamic_geometry (dyn_floor C vs) dyn f.if_state t /\
  step_inst_base i f.if_state = OK post ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i
    (OK post) (step_inst_base j t)
Proof
  strip_tac >>
  `~MEM i.inst_opcode [ASSIGN;PHI;RET;RETFMP;DRET] /\
   ~MEM i.inst_opcode [INVOKE;LT;GT;EQ;SETFMP] /\
   ~is_pointer_preserving_op i.inst_opcode` by
    (qpat_x_assum `MEM i.inst_opcode _` mp_tac >>
     pure_rewrite_tac[MEM] >> strip_tac >> simp[is_pointer_preserving_op_def]) >>
  `!op. MEM op i.inst_operands /\
    (FILTER ($= op) i.inst_operands = [op] ==>
     !io. mem_read_ops i = SOME io \/ mem_write_ops i = SOME io ==> io.iao_ofst <> op) ==>
    op_prov f.if_prov op = NONE /\ op_prov f.if_occ op = NONE` by
    (rpt gen_tac >> strip_tac >> drule inl_scalar_operand_provenance >>
     disch_then (qspec_then `op` mp_tac) >> simp[] >>
     impl_tac >- (conj_tac >- metis_tac[] >> first_assum ACCEPT_TAC) >> simp[]) >>
  irule inl_fit_memory_write_effect_operands >> simp[] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`B`,`C`,`U`,`vs`] >> simp[]
QED
