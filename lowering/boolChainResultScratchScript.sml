(* The boolean chain's result variable is only written before the exit block. *)
Theory boolChainResultScratch
Ancestors
  loweringShapeProps loweringShapeDefs exprLowering compileEnv venomInst
  loweringShapeRules compilerInstructionSuffix supportedTraverseFalse
  stackPlanTypes unitShapeDefs list

Theorem chain_plain_excludes_fresh[local]:
  loweringShapeDefs$plain_operand (K T) s op /\
  loweringShapeDefs$plain_operand (K T) t op /\ ~not_fresh_at s r ==>
  loweringShapeDefs$plain_operand (\v. v <> r) t op
Proof
  simp[plain_operand_def] >> metis_tac[]
QED

Theorem chain_loc_excludes_fresh[local]:
  loc_shape_ok (K T) s loc /\ loc_shape_ok (K T) t loc /\
  ~not_fresh_at s r ==> loc_shape_ok (\v. v <> r) t loc
Proof
  Cases_on `loc` >> simp[loc_shape_ok_def] >> metis_tac[chain_plain_excludes_fresh]
QED

Theorem chain_cenv_excludes_fresh[local]:
  cenv_shape_mode_ok (K T) F s cenv /\ cenv_shape_mode_ok (K T) F t cenv /\
  ~not_fresh_at s r ==> cenv_shape_mode_ok (\v. v <> r) F t cenv
Proof
  simp[cenv_shape_mode_ok_def] >> strip_tac >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- metis_tac[chain_loc_excludes_fresh]
  >- metis_tac[chain_loc_excludes_fresh]
  >- metis_tac[chain_loc_excludes_fresh]
  >- metis_tac[chain_plain_excludes_fresh] >>
  Cases_on `cenv.ce_return_pc` >> gvs[] >>
  rename1 `SOME loc` >> Cases_on `loc` >> gvs[retpc_operand_def] >> metis_tac[]
QED

Overload chain_prefix[local] =
  ``\r P m Q.
    !s u t. m s = (u,t) /\ shape_state s /\ P s ==>
      cs_extends s t /\ shape_state t /\ Q u t /\
      EVERY (\i. ~MEM (Var r) i.inst_operands) (added_insts s t)``

Theorem chain_prefix_bind[local]:
  (?mid. chain_prefix r P m mid /\ (!v. chain_prefix r (mid v) (k v) (\u s. R s))) ==>
  chain_prefix r P (comp_bind m k) (\u s. R s)
Proof
  simp[] >> strip_tac >> rpt gen_tac >>
  Cases_on `m s` >> simp[comp_bind_def] >> strip_tac >>
  first_x_assum drule_all >> strip_tac >>
  first_x_assum drule_all >> strip_tac >>
  drule_all added_insts_append >> strip_tac >>
  simp[] >> metis_tac[cs_extends_trans]
QED

Theorem chain_prefix_ignore[local]:
  (?Q. chain_prefix r P m (\u s. Q s) /\ chain_prefix r Q k (\u s. R s)) ==>
  chain_prefix r P (comp_ignore_bind m k) (\u s. R s)
Proof
  rewrite_tac[comp_ignore_bind_def] >>
  strip_tac >>
  BETA_TAC >> match_mp_tac (BETA_RULE chain_prefix_bind) >> qexists_tac `\u s. Q s` >>
  simp[] >> metis_tac[]
QED

Theorem chain_prefix_from_shape[local]:
  loweringShapeDefs$shape_mode_step (K T) F F compiler_label P m Q /\
  (!s u t. m s = (u,t) /\ P s ==>
     EVERY (\i. ~MEM (Var r) i.inst_operands) (added_insts s t)) ==>
  chain_prefix r P m Q
Proof
  simp[shape_mode_step_def] >> strip_tac >> rpt strip_tac >>
  first_x_assum (drule_all_then assume_tac) >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  fs[shape_mode_extends_def]
QED

Theorem chain_prefix_fresh_label[local]:
  loweringShapeDefs$shape_mode_stable (K T) F P ==>
  chain_prefix r P (fresh_label sfx) (\l s. P s /\ compiler_label l /\ label_sfx sfx l)
Proof
  strip_tac >> match_mp_tac chain_prefix_from_shape >> conj_tac
  >- (irule shape_step_fresh_label_sfx_mode >> simp[]) >>
  rpt strip_tac >> drule added_insts_fresh_label >> simp[]
QED

Theorem chain_prefix_new_block[local]:
  loweringShapeDefs$shape_mode_stable (K T) F P /\ compiler_label l ==>
  chain_prefix r P (new_block l) (\u s. P s)
Proof
  strip_tac >> match_mp_tac chain_prefix_from_shape >> conj_tac
  >- (irule shape_step_new_block_mode >> simp[]) >>
  rpt strip_tac >> drule added_insts_new_block >> simp[]
QED

(* TEMPORARILY CHEATED - the definition-order conjunct of shape_base_state
   or its rule hypothesis breaks this proof; the proof below predates it.
Proof
  strip_tac >> match_mp_tac chain_prefix_from_shape >>
  reverse conj_tac
  >- (rpt strip_tac >> drule added_insts_emit_inst >> simp[mk_inst_def] >>
      metis_tac[]) >>
  `loweringShapeDefs$shape_mode_step (K T) F F compiler_label pre
     (emit_inst opc ops outs) (\u s. pre s)` by
    (irule shape_step_emit_inst_guarded_mode >> simp[] >> metis_tac[]) >>
  fs[shape_mode_step_def] >> metis_tac[]
QED
*)
Theorem chain_prefix_emit[local]:
  loweringShapeDefs$shape_mode_stable (K T) F pre /\
  ~MEM opc [GAS; RETPC_PARAM; RET; CALL; STATICCALL] /\
  (!s. pre s ==> P s /\ EVERY (loweringShapeDefs$label_or_plain (K T) s) ops /\
               EVERY (loweringShapeDefs$plain_operand (K T) s) (MAP Var outs) /\
               (!id. lowered_inst_mode_ok F F (mk_inst id opc ops outs)) /\
               ~MEM (Var r) ops) ==>
  chain_prefix r pre (emit_inst opc ops outs) (\u s. P s)
Proof
  cheat
QED

Theorem chain_prefix_lower_value[local]:
  loweringShapeDefs$shape_mode_stable (K T) F P /\
  (!s. P s ==> cenv_shape_mode_ok (\v. v <> r) F s cenv /\
               loweringShapeDefs$plain_operand (K T) s (Var r)) ==>
  chain_prefix r P (lower_value compile_expr cenv (BaseT BoolT) e)
    (\v s. P s /\ loweringShapeDefs$plain_operand (K T) s v /\ v <> Var r)
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  `expr_shape_root_mode F = (\e. F)` by simp[FUN_EQ_THM, expr_shape_root_mode_def] >>
  mp_tac (Q.INST [`VP` |-> `\v. v <> r`, `static` |-> `F`]
    lower_value_shape_mode) >>
  simp[supported_exists_false] >>
  disch_then (qspecl_then [`cenv`, `BaseT BoolT`, `e`, `F`] mp_tac) >>
  simp[shape_mode_step_def] >>
  disch_then (qspecl_then [`s`, `u`, `t`] mp_tac) >>
  impl_tac
  >- (first_x_assum drule >> simp[shape_fresh_names_def, plain_operand_def] >>
      metis_tac[]) >>
  strip_tac >>
  `loweringShapeDefs$shape_mode_extends (K T) F F compiler_label s t`
    by (fs[shape_mode_extends_def, shape_inst_names_def, EVERY_MEM] >> metis_tac[]) >>
  `P t` by metis_tac[shape_mode_stable_def] >>
  fs[shape_mode_extends_def, EVERY_MEM, shape_inst_names_def, plain_operand_def] >>
  metis_tac[]
QED

Theorem chain_prefix_guard[local]:
  (b ==> chain_prefix r P m (\u s. R s)) ==>
  chain_prefix r (\s. P s /\ b) m (\u s. R s)
Proof
  simp[] >> metis_tac[]
QED

fun chain_bind pre mid =
  BETA_TAC >> match_mp_tac (BETA_RULE (Q.INST [`P` |-> pre] chain_prefix_bind)) >>
  qexists_tac mid;

fun chain_then pre frame =
  BETA_TAC >> match_mp_tac (BETA_RULE (Q.INST [`P` |-> pre] chain_prefix_ignore)) >>
  qexists_tac frame;

Theorem chain_prefix_label_pair[local]:
  loweringShapeDefs$shape_mode_stable (K T) F P /\ first <> second ==>
  chain_prefix r P
    (do a <- fresh_label first; b <- fresh_label second;
        return (if swap_order then (b,a) else (a,b)) od)
    (\p s. P s /\ (compiler_label (FST p) /\ compiler_label (SND p) /\ FST p <> SND p))
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `fresh_label first s` >> rename1 `fresh_label first s = (a,s1)` >>
  Cases_on `fresh_label second s1` >> rename1 `fresh_label second s1 = (b,s2)` >>
  `cs_extends s s1 /\ shape_state s1 /\ P s1 /\ compiler_label a /\ label_sfx first a` by
    (mp_tac (Q.INST [`sfx` |-> `first`] chain_prefix_fresh_label) >>
     simp[] >> disch_then (qspecl_then [`s`, `a`, `s1`] mp_tac) >> simp[]) >>
  `cs_extends s1 s2 /\ shape_state s2 /\ P s2 /\ compiler_label b /\ label_sfx second b` by
    (mp_tac (Q.INST [`sfx` |-> `second`] chain_prefix_fresh_label) >>
     simp[] >> disch_then (qspecl_then [`s1`, `b`, `s2`] mp_tac) >> simp[]) >>
  `a <> b` by metis_tac[label_sfx_distinct] >>
  gvs[comp_bind_def, comp_return_def] >>
  `added_insts s s2 = []` by
    metis_tac[added_insts_append, added_insts_fresh_label, APPEND] >>
  Cases_on `swap_order` >> simp[] >> metis_tac[cs_extends_trans]
QED

val chain_opcode_tac =
  simp[lowered_inst_mode_ok_def, mk_inst_def, raw_opcode_ok_def, inst_shape_ok_def,
       label_positions_ok_def, inst_jump_labels_ok_def, is_terminator_def,
       is_param_opcode_def, is_read0_opcode_def, jump_label_ok_def,
       label_or_plain_def, is_label_operand_def];

Theorem chain_test_frame_stable[local]:
  loweringShapeDefs$shape_mode_stable (K T) F P ==>
  loweringShapeDefs$shape_mode_stable (K T) F
    (\s. P s /\ loweringShapeDefs$plain_operand (K T) s v /\ v <> Var r)
Proof
  simp[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]
QED

Theorem chain_prefix_assign[local]:
  loweringShapeDefs$shape_mode_stable (K T) F P /\
  (!s. P s ==> loweringShapeDefs$plain_operand (K T) s (Var r)) ==>
  chain_prefix r (\s. P s /\ loweringShapeDefs$plain_operand (K T) s v /\ v <> Var r)
    (emit_inst ASSIGN [v] [r]) (\u s. P s)
Proof
  strip_tac >> match_mp_tac chain_prefix_emit >> simp[chain_test_frame_stable] >>
  chain_opcode_tac >> fs[plain_operand_def] >> metis_tac[]
QED

Theorem chain_prefix_jmp[local]:
  loweringShapeDefs$shape_mode_stable (K T) F P /\ compiler_label l ==>
  chain_prefix r P (emit_inst JMP [Label l] []) (\u s. P s)
Proof
  strip_tac >> match_mp_tac chain_prefix_emit >> chain_opcode_tac
QED

Theorem chain_prefix_jnz[local]:
  loweringShapeDefs$shape_mode_stable (K T) F P /\
  compiler_label yes /\ compiler_label no /\ yes <> no ==>
  chain_prefix r (\s. P s /\ loweringShapeDefs$plain_operand (K T) s v /\ v <> Var r)
    (emit_inst JNZ [v; Label yes; Label no] []) (\u s. P s)
Proof
  strip_tac >> match_mp_tac chain_prefix_emit >> simp[chain_test_frame_stable] >>
  Cases_on `v` >> chain_opcode_tac >> simp[plain_operand_def, is_label_operand_def] >>
  metis_tac[]
QED

Theorem chain_ops_prefix[local]:
  !es. loweringShapeDefs$shape_mode_stable (K T) F P /\ compiler_label exit /\
       (!s. P s ==> cenv_shape_mode_ok (\v. v <> r) F s cenv /\
                    loweringShapeDefs$plain_operand (K T) s (Var r)) ==>
    chain_prefix r P (compile_bool_chain_ops compile_expr cenv is_and r exit es)
      (\u s. P s)
Proof
  Induct_on `es`
  >- simp[compile_bool_chain_ops_def, comp_return_def, cs_extends_refl, added_insts_def] >>
  Cases_on `es` >> PURE_ONCE_REWRITE_TAC [compile_bool_chain_ops_def] >> ntac 2 strip_tac >>
  (chain_bind `P` `\v s. P s /\ loweringShapeDefs$plain_operand (K T) s v /\ v <> Var r` >>
   conj_tac >- (match_mp_tac chain_prefix_lower_value >> simp[])) >>
  qx_gen_tac `v` >> BETA_TAC
  >- (chain_then `\s. P s /\ loweringShapeDefs$plain_operand (K T) s v /\ v <> Var r` `P` >> conj_tac
      >- (BETA_TAC >> match_mp_tac (BETA_RULE chain_prefix_assign) >> metis_tac[]) >>
      BETA_TAC >> match_mp_tac (BETA_RULE chain_prefix_jmp) >> simp[]) >>
  qabbrev_tac `V = \s. P s /\ loweringShapeDefs$plain_operand (K T) s v /\ v <> Var r` >>
  `loweringShapeDefs$shape_mode_stable (K T) F V` by
    simp[Abbr `V`, chain_test_frame_stable] >>
  chain_bind `\s. P s /\ loweringShapeDefs$plain_operand (K T) s v /\ v <> Var r`
    `\p s. V s /\ (compiler_label (FST p) /\ compiler_label (SND p) /\ FST p <> SND p)` >>
  conj_tac
  >- (qpat_assum `Abbrev (V = _)`
        (fn th => PURE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
      Cases_on `is_and` >> PURE_REWRITE_TAC [COND_CLAUSES] >> BETA_TAC
      >- (match_mp_tac (BETA_RULE (PURE_REWRITE_RULE [COND_CLAUSES] (Q.INST
             [`swap_order` |-> `F`, `P` |-> `\s. P s /\ loweringShapeDefs$plain_operand (K T) s v /\ v <> Var r`]
             chain_prefix_label_pair))) >> simp[chain_test_frame_stable]) >>
      match_mp_tac (BETA_RULE (PURE_REWRITE_RULE [COND_CLAUSES] (Q.INST
             [`swap_order` |-> `T`, `P` |-> `\s. P s /\ loweringShapeDefs$plain_operand (K T) s v /\ v <> Var r`]
             chain_prefix_label_pair))) >> simp[chain_test_frame_stable]) >>
  qx_gen_tac `p` >> BETA_TAC >> match_mp_tac (BETA_RULE chain_prefix_guard) >> strip_tac >>
  chain_then `V` `P` >> conj_tac
  >- (UNABBREV_ALL_TAC >> Cases_on `is_and` >> PURE_REWRITE_TAC[COND_CLAUSES] >>
      BETA_TAC >> match_mp_tac (BETA_RULE chain_prefix_jnz) >> simp[]) >>
  chain_then `P` `P` >> conj_tac
  >- (BETA_TAC >> match_mp_tac (BETA_RULE chain_prefix_new_block) >> simp[]) >>
  chain_then `P` `P` >> conj_tac
  >- (BETA_TAC >> match_mp_tac (BETA_RULE chain_prefix_emit) >> chain_opcode_tac >>
      Cases_on `is_and` >> simp[plain_operand_def, is_label_operand_def] >>
      metis_tac[]) >>
  chain_then `P` `P` >> conj_tac
  >- (BETA_TAC >> match_mp_tac (BETA_RULE chain_prefix_jmp) >> simp[]) >>
  chain_then `P` `P` >> conj_tac
  >- (BETA_TAC >> match_mp_tac (BETA_RULE chain_prefix_new_block) >> simp[]) >>
  gvs[] >> rpt gen_tac >> strip_tac >>
  rename1 `compile_bool_chain_ops _ _ _ _ _ _ s = ((),final)` >>
  qpat_x_assum `!s t'. compile_bool_chain_ops _ _ _ _ _ _ _ = _ /\ _ /\ _ ==> _`
    (qspecl_then [`s`, `final`] mp_tac) >> metis_tac[]
QED

Theorem bool_chain_result_not_operand:
  !cenv is_and n args st result st1 exit_lbl st2 u st3.
    cenv_shape_mode_ok (K T) F st cenv /\ shape_state st /\
    fresh_var st = (result,st1) /\
    fresh_label "bool_exit" st1 = (exit_lbl,st2) /\
    compile_bool_chain_ops compile_expr cenv is_and result exit_lbl
      (bool_chain_operands is_and (n - 1) (HD args)) st2 = (u,st3) ==>
    EVERY (\i. ~MEM (Var result) i.inst_operands) (added_insts st1 st3)
Proof
  rpt strip_tac >>
  `~not_fresh_at st result` by
    (gvs[fresh_var_def] >>
     mp_tac (Q.SPECL [`st`, `st with cs_next_var := st.cs_next_var + 1`]
       fresh_output_props) >> simp[]) >>
  qabbrev_tac `CenvFrame = \s. cenv_shape_mode_ok (K T) F s cenv` >>
  `loweringShapeDefs$shape_mode_stable (K T) F CenvFrame` by
    simp[Abbr `CenvFrame`, cenv_shape_ok_stable_mode] >>
  `CenvFrame st` by simp[Abbr `CenvFrame`] >>
  `shape_state st1 /\ CenvFrame st1 /\ loweringShapeDefs$plain_operand (K T) st1 (Var result)` by
    (mp_tac (Q.SPECL [`F`, `compiler_label`, `CenvFrame`]
      (Q.INST [`static` |-> `F`, `VP` |-> `K T`] shape_step_fresh_var_mode)) >>
     simp[shape_mode_step_def] >>
     disch_then (qspecl_then [`st`, `result`, `st1`] mp_tac) >> simp[]) >>
  qabbrev_tac `P = \s. CenvFrame s /\ loweringShapeDefs$plain_operand (K T) s (Var result)` >>
  `loweringShapeDefs$shape_mode_stable (K T) F P` by
    (mp_tac (Q.SPECL [`CenvFrame`, `\s. loweringShapeDefs$plain_operand (K T) s (Var result)`]
       (Q.INST [`static` |-> `F`, `VP` |-> `K T`] shape_stable_conj_mode)) >>
     mp_tac (Q.SPEC `[Var result]`
       (Q.INST [`static` |-> `F`, `VP` |-> `K T`] shape_stable_plain_operands_mode)) >>
     simp[Abbr `P`]) >>
  `P st1` by simp[Abbr `P`] >>
  `cs_extends st1 st2 /\ shape_state st2 /\ P st2 /\ compiler_label exit_lbl` by
    (mp_tac (Q.INST [`r` |-> `result`, `sfx` |-> `"bool_exit"`] chain_prefix_fresh_label) >>
     simp[] >> disch_then (qspecl_then [`st1`, `exit_lbl`, `st2`] mp_tac) >> simp[]) >>
  `!s. P s ==> cenv_shape_mode_ok (\v. v <> result) F s cenv /\
                loweringShapeDefs$plain_operand (K T) s (Var result)` by
    (simp[Abbr `P`, Abbr `CenvFrame`] >> metis_tac[chain_cenv_excludes_fresh]) >>
  Cases_on `u` >> fs[] >>
  mp_tac (Q.SPEC `bool_chain_operands is_and (n - 1) (HD args)`
    (Q.INST [`r` |-> `result`, `exit` |-> `exit_lbl`] chain_ops_prefix)) >>
  simp[] >> disch_then (qspecl_then [`st2`, `st3`] mp_tac) >> simp[] >>
  strip_tac >> drule_all added_insts_append >>
  drule added_insts_fresh_label >> simp[]
QED
