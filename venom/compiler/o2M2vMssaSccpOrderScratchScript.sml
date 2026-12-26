Theory o2M2vMssaSccpOrderScratch
Ancestors
  o2M2vStoreLineScratch o2M2vMssaSccpBodyScratch
  makeSsaDefs makeSsaOrder makeSsaCurrentLockstepShape simplifyCfgStruct
  sccpDefs sccpProofsBase sccpSound venomInst venomWf venomWfProps
  venomExecProps finite_map list rich_list

(* Top and Bottom can differ after moving a pseudo. Neither contributes an
   exact value to an assignment, arithmetic fold, or branch test. *)
Theorem m2v_order_sccp_operand:
  (!x c. c <> CL_Top /\ c <> CL_Bottom ==>
     (const_lookup a x = c <=> const_lookup b x = c)) /\
  c <> CL_Top /\ c <> CL_Bottom ==>
  (const_eval_operand a op = c <=> const_eval_operand b op = c)
Proof
  Cases_on `op` >> simp[const_eval_operand_def]
QED

Theorem m2v_order_sccp_eval_ops:
  (!x c. c <> CL_Top /\ c <> CL_Bottom ==>
     (const_lookup a x = c <=> const_lookup b x = c)) ==>
  !ops ws. const_eval_ops a ops = EvalConsts ws ==>
           const_eval_ops b ops = EvalConsts ws
Proof
  strip_tac >> Induct >> simp[const_eval_ops_def] >> rpt gen_tac >>
  Cases_on `const_eval_operand a h` >> simp[] >>
  Cases_on `const_eval_ops a ops` >> simp[] >> strip_tac >>
  `const_eval_operand b h = CL_Const c` by
    (irule (iffLR m2v_order_sccp_operand) >> simp[] >> qexists `a` >> simp[]) >>
  fs[]
QED

Theorem m2v_order_sccp_try_fold:
  (!x c. c <> CL_Top /\ c <> CL_Bottom ==>
     (const_lookup a x = c <=> const_lookup b x = c)) /\
  c <> CL_Top /\ c <> CL_Bottom /\ const_try_fold opc a ops = c ==>
  const_try_fold opc b ops = c
Proof
  Cases_on `const_eval_ops a ops` >> simp[const_try_fold_def] >> strip_tac >>
  drule_all m2v_order_sccp_eval_ops >> simp[]
QED

Theorem m2v_order_sccp_nonterm_targets:
  ~is_terminator i.inst_opcode ==>
  (sccp_transfer_inst f i a).sl_targets = a.sl_targets
Proof
  rw[sccp_transfer_inst_def] >> rpt CASE_TAC >> fs[]
QED

Theorem m2v_order_sccp_pseudo_shape:
  is_pseudo opc ==>
  ~is_terminator opc /\ opc <> ASSIGN /\ ~is_sccp_foldable opc
Proof
  Cases_on `opc` >> simp[is_pseudo_def,is_terminator_def,is_sccp_foldable_def]
QED

Theorem m2v_order_sccp_pseudo_exact:
  is_pseudo i.inst_opcode /\
  (!x c. MEM x i.inst_outputs /\ c <> CL_Top /\ c <> CL_Bottom ==>
         const_lookup a.sl_vals x <> c) /\ c <> CL_Top /\ c <> CL_Bottom ==>
  (const_lookup (sccp_transfer_inst f i a).sl_vals x = c <=>
   const_lookup a.sl_vals x = c)
Proof
  strip_tac >> Cases_on `MEM x i.inst_outputs`
  >- (Cases_on `a.sl_executable /\ i.inst_opcode <> PHI`
      >- (drule m2v_order_sccp_pseudo_shape >> strip_tac >>
          simp[m2v_mssa_sccp_written_lookup]) >>
      fs[sccp_transfer_inst_def]) >>
  simp[const_lookup_def,sccp_transfer_non_output_flookup]
QED

(* Parameter outputs are disjoint from the outputs of every non-parameter
   instruction (including PHIs), anywhere in the original SSA function. *)
Theorem m2v_order_sccp_pseudo_disjoint:
  ssa_form f /\ MEM bb f.fn_blocks /\ MEM i bb.bb_instructions /\
  (~is_pseudo i.inst_opcode \/ i.inst_opcode = PHI) /\
  MEM p f.fn_blocks /\ MEM j p.bb_instructions /\
  is_pseudo j.inst_opcode /\ j.inst_opcode <> PHI /\ MEM x j.inst_outputs ==>
  ~MEM x i.inst_outputs
Proof
  strip_tac >> strip_tac >>
  `i = j` by metis_tac[ssa_form_output_unique] >> gvs[]
QED

Theorem m2v_order_sccp_nonterm_exact:
  ~is_terminator i.inst_opcode /\ a.sl_executable = b.sl_executable /\
  (!x c. c <> CL_Top /\ c <> CL_Bottom ==>
     (const_lookup a.sl_vals x = c <=> const_lookup b.sl_vals x = c)) /\
  c <> CL_Top /\ c <> CL_Bottom ==>
  (const_lookup (sccp_transfer_inst f i a).sl_vals x = c ==>
   const_lookup (sccp_transfer_inst g i b).sl_vals x = c)
Proof
  strip_tac >> Cases_on `MEM x i.inst_outputs`
  >- (Cases_on `a.sl_executable /\ i.inst_opcode <> PHI`
      >- (`b.sl_executable` by metis_tac[] >>
          simp[m2v_mssa_sccp_written_lookup] >>
          Cases_on `i.inst_outputs = [x]` >> simp[] >>
          Cases_on `i.inst_opcode = ASSIGN`
          >- (Cases_on `i.inst_operands` >> simp[] >>
              rename1 `i.inst_operands = op::ops` >> Cases_on `ops` >> simp[] >>
              metis_tac[m2v_order_sccp_operand]) >>
          Cases_on `is_sccp_foldable i.inst_opcode` >> simp[] >>
          metis_tac[m2v_order_sccp_try_fold]) >>
      fs[sccp_transfer_inst_def] >> metis_tac[]) >>
  fs[const_lookup_def,sccp_transfer_non_output_flookup]
QED

(* Relate a nonterminating list to its nonpseudo subsequence. P marks all
   parameter outputs; no exact value may be initially stored at those names,
   and the ordinary instructions cannot write them. No restriction is needed
   on when they read those names. *)
Theorem m2v_order_sccp_filter:
  !xs a b.
  EVERY (\i. ~is_terminator i.inst_opcode /\
       (!x. MEM x i.inst_outputs ==>
          (if i.inst_opcode = PHI then T else is_pseudo i.inst_opcode = P x))) xs /\
  a.sl_executable = b.sl_executable /\ a.sl_targets = b.sl_targets /\
  (!x c. c <> CL_Top /\ c <> CL_Bottom ==>
     (const_lookup a.sl_vals x = c <=> const_lookup b.sl_vals x = c)) /\
  (!x c. P x /\ c <> CL_Top /\ c <> CL_Bottom ==> const_lookup a.sl_vals x <> c) ==>
  let t = FOLDL (\lat i. sccp_transfer_inst f i lat) a xs in
  let u = FOLDL (\lat i. sccp_transfer_inst g i lat) b
              (FILTER (\i. ~is_pseudo i.inst_opcode) xs) in
    t.sl_executable = u.sl_executable /\ t.sl_targets = u.sl_targets /\
    (!x c. c <> CL_Top /\ c <> CL_Bottom ==>
       (const_lookup t.sl_vals x = c <=> const_lookup u.sl_vals x = c)) /\
    (!x c. P x /\ c <> CL_Top /\ c <> CL_Bottom ==> const_lookup t.sl_vals x <> c)
Proof
  Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `!a b. EVERY _ xs /\ _ ==> _`
    (assume_tac o SIMP_RULE (srw_ss()) [LET_THM]) >>
  Cases_on `is_pseudo h.inst_opcode` >> simp[]
  >- (first_x_assum irule >>
      simp[sccp_transfer_executable,m2v_order_sccp_nonterm_targets] >>
      Cases_on `h.inst_opcode = PHI`
      >- simp[sccp_transfer_phi_identity] >>
      `!x c. MEM x h.inst_outputs /\ c <> CL_Top /\ c <> CL_Bottom ==>
             const_lookup a.sl_vals x <> c` by metis_tac[] >>
      metis_tac[m2v_order_sccp_pseudo_exact]) >>
  first_x_assum irule >>
  simp[sccp_transfer_executable,m2v_order_sccp_nonterm_targets] >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >> eq_tac >> strip_tac >>
      irule m2v_order_sccp_nonterm_exact >> metis_tac[]) >>
  `h.inst_opcode <> PHI` by (CCONTR_TAC >> fs[is_pseudo_def]) >>
  gen_tac >> Cases_on `P x` >> simp[] >>
  `~MEM x h.inst_outputs` by metis_tac[] >>
  fs[const_lookup_def,sccp_transfer_non_output_flookup] >> metis_tac[]
QED

Theorem m2v_order_sccp_ssa_body_shape:
  ssa_form f /\ MEM bb f.fn_blocks /\ MEM i bb.bb_instructions /\
  MEM x i.inst_outputs /\ i.inst_opcode <> PHI ==>
  (is_pseudo i.inst_opcode <=>
    ?p j. MEM p f.fn_blocks /\ MEM j p.bb_instructions /\
          is_pseudo j.inst_opcode /\ j.inst_opcode <> PHI /\ MEM x j.inst_outputs)
Proof
  strip_tac >> eq_tac >> strip_tac
  >- (qexistsl [`bb`,`i`] >> simp[]) >>
  metis_tac[m2v_order_sccp_pseudo_disjoint]
QED

Theorem m2v_order_sccp_front_partition:
  EVERY (\i. ~is_terminator i.inst_opcode) xs /\ is_terminator j.inst_opcode ==>
  (make_ssa_order_block (bb with bb_instructions := xs ++ [j])).bb_instructions =
  (FILTER (\i. is_pseudo i.inst_opcode) xs ++
   FILTER (\i. ~is_pseudo i.inst_opcode) xs) ++ [j]
Proof
  strip_tac >>
  `~is_pseudo j.inst_opcode` by metis_tac[m2v_order_sccp_pseudo_shape] >>
  `FILTER (\i. is_terminator i.inst_opcode) xs = []` by simp[FILTER_EQ_NIL] >>
  `FILTER (\i. ~is_pseudo i.inst_opcode /\ ~is_terminator i.inst_opcode) xs =
   FILTER (\i. ~is_pseudo i.inst_opcode) xs` by
    (simp[rich_listTheory.FILTER_EQ] >> fs[EVERY_MEM]) >>
  simp[make_ssa_order_block_def,FILTER_APPEND_DISTRIB]
QED

Theorem m2v_order_sccp_bb_partition:
  bb_well_formed bb ==>
  let xs = FRONT bb.bb_instructions in
  let j = LAST bb.bb_instructions in
  let ys = FILTER (\i. is_pseudo i.inst_opcode) xs ++
           FILTER (\i. ~is_pseudo i.inst_opcode) xs in
    bb.bb_instructions = xs ++ [j] /\
    (make_ssa_order_block bb).bb_instructions = ys ++ [j] /\
    EVERY (\i. ~is_terminator i.inst_opcode) xs
Proof
  strip_tac >>
  `bb.bb_instructions <> [] /\ is_terminator (LAST bb.bb_instructions).inst_opcode` by
    fs[bb_well_formed_def] >>
  simp[APPEND_FRONT_LAST,bb_well_formed_front_nonterminators] >>
  `bb with bb_instructions := FRONT bb.bb_instructions ++ [LAST bb.bb_instructions] = bb` by
    simp[APPEND_FRONT_LAST] >>
  metis_tac[m2v_order_sccp_front_partition,bb_well_formed_front_nonterminators]
QED

Theorem m2v_order_sccp_partition_filters:
  let ys = FILTER (\i. is_pseudo i.inst_opcode) xs ++
           FILTER (\i. ~is_pseudo i.inst_opcode) xs in
  FILTER (\i. ~is_pseudo i.inst_opcode) ys = FILTER (\i. ~is_pseudo i.inst_opcode) xs /\
  FILTER (\i. i.inst_opcode = PHI) ys = FILTER (\i. i.inst_opcode = PHI) xs
Proof
  `(\i. i.inst_opcode = PHI /\ is_pseudo i.inst_opcode) =
   (\i. i.inst_opcode = PHI)` by (simp[FUN_EQ_THM] >> metis_tac[is_pseudo_def]) >>
  `(\i. i.inst_opcode = PHI /\ ~is_pseudo i.inst_opcode) =
   (\i. F)` by (simp[FUN_EQ_THM] >> metis_tac[is_pseudo_def]) >>
  simp[FILTER_APPEND_DISTRIB,FILTER_FILTER,combinTheory.o_DEF]
QED

Theorem m2v_order_sccp_jnz_word:
  (!x c. c <> CL_Top /\ c <> CL_Bottom ==>
     (const_lookup a x = c <=> const_lookup b x = c)) ==>
  (case const_eval_operand a op of
     CL_Const c => [if c <> 0w then t else e]
   | _ => [t;e]) =
  (case const_eval_operand b op of
     CL_Const c => [if c <> 0w then t else e]
   | _ => [t;e])
Proof
  strip_tac >> Cases_on `const_eval_operand a op` >>
  Cases_on `const_eval_operand b op` >> simp[] >>
  metis_tac[m2v_order_sccp_operand,const_val_distinct,const_val_11]
QED

Theorem m2v_order_sccp_last_transfer:
  (i.inst_opcode = JMP \/ i.inst_opcode = JNZ) /\
  a.sl_executable = b.sl_executable /\ a.sl_targets = b.sl_targets /\
  (!x c. c <> CL_Top /\ c <> CL_Bottom ==>
     (const_lookup a.sl_vals x = c <=> const_lookup b.sl_vals x = c)) ==>
  (sccp_transfer_inst f i a).sl_targets = (sccp_transfer_inst g i b).sl_targets /\
  (sccp_transfer_inst f i a).sl_vals = a.sl_vals /\
  (sccp_transfer_inst g i b).sl_vals = b.sl_vals
Proof
  strip_tac >>
  simp[is_terminator_def,sccp_transfer_terminator_vals] >>
  Cases_on `b.sl_executable` >> simp[sccp_transfer_inst_def,is_terminator_def] >>
  Cases_on `i.inst_operands` >> simp[] >>
  rename1 `i.inst_operands = op::ops` >> Cases_on `ops` >> simp[] >>
  rename1 `i.inst_operands = op::yes::ops` >> Cases_on `ops` >> simp[] >>
  rename1 `i.inst_operands = op::yes::no::rest` >> Cases_on `rest` >> simp[] >>
  Cases_on `yes` >> simp[] >> Cases_on `no` >> simp[] >>
  ntac 2 AP_TERM_TAC >> irule m2v_order_sccp_jnz_word >> simp[]
QED

Theorem m2v_order_sccp_reorder_body:
  EVERY (\i. ~is_terminator i.inst_opcode /\
       (!x. MEM x i.inst_outputs ==>
          (if i.inst_opcode = PHI then T else is_pseudo i.inst_opcode = P x))) xs /\
  a.sl_executable = b.sl_executable /\ a.sl_targets = b.sl_targets /\
  (!x c. c <> CL_Top /\ c <> CL_Bottom ==>
     (const_lookup a.sl_vals x = c <=> const_lookup b.sl_vals x = c)) /\
  (!x c. P x /\ c <> CL_Top /\ c <> CL_Bottom ==> const_lookup a.sl_vals x <> c) ==>
  let ys = FILTER (\i. is_pseudo i.inst_opcode) xs ++
           FILTER (\i. ~is_pseudo i.inst_opcode) xs in
  let t = FOLDL (\lat i. sccp_transfer_inst f i lat) a xs in
  let u = FOLDL (\lat i. sccp_transfer_inst g i lat) b ys in
    t.sl_executable = u.sl_executable /\ t.sl_targets = u.sl_targets /\
    (!x c. c <> CL_Top /\ c <> CL_Bottom ==>
       (const_lookup t.sl_vals x = c <=> const_lookup u.sl_vals x = c)) /\
    (!x c. P x /\ c <> CL_Top /\ c <> CL_Bottom ==> const_lookup t.sl_vals x <> c)
Proof
  simp[LET_THM] >> strip_tac >>
  qmatch_goalsub_abbrev_tac `FOLDL _ b ys` >>
  `!i. MEM i ys ==> MEM i xs` by (simp[Abbr `ys`,MEM_FILTER] >> metis_tac[]) >>
  `EVERY (\i. ~is_terminator i.inst_opcode /\
       (!x. MEM x i.inst_outputs ==>
          (if i.inst_opcode = PHI then T else is_pseudo i.inst_opcode = P x))) ys` by
    (fs[EVERY_MEM] >> metis_tac[]) >>
  `!x c. P x /\ c <> CL_Top /\ c <> CL_Bottom ==> const_lookup b.sl_vals x <> c` by
    metis_tac[] >>
  `FILTER (\i. ~is_pseudo i.inst_opcode) ys = FILTER (\i. ~is_pseudo i.inst_opcode) xs` by
    (simp[Abbr `ys`] >> mp_tac m2v_order_sccp_partition_filters >> simp[]) >>
  qspecl_then [`xs`,`a`,`b`] mp_tac m2v_order_sccp_filter >> simp[] >> strip_tac >>
  qspecl_then [`ys`,`b`,`b`] mp_tac (Q.INST [`f` |-> `g`] m2v_order_sccp_filter) >>
  simp[] >> strip_tac >> metis_tac[]
QED

Theorem m2v_order_sccp_block_shape:
  bb_well_formed bb ==>
  (make_ssa_order_block bb).bb_instructions <> [] /\
  LAST (make_ssa_order_block bb).bb_instructions = LAST bb.bb_instructions /\
  FILTER (\i. i.inst_opcode = PHI) (make_ssa_order_block bb).bb_instructions =
    FILTER (\i. i.inst_opcode = PHI) bb.bb_instructions
Proof
  strip_tac >> drule m2v_order_sccp_bb_partition >> simp[LET_THM] >> strip_tac >>
  `(LAST bb.bb_instructions).inst_opcode <> PHI` by
    (fs[bb_well_formed_def] >> metis_tac[is_terminator_def]) >>
  simp[LAST_APPEND_NOT_NIL] >>
  qpat_x_assum `bb.bb_instructions = _` (fn th => CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [th]))) >>
  mp_tac (Q.INST [`xs` |-> `FRONT bb.bb_instructions`] m2v_order_sccp_partition_filters) >>
  simp[FILTER_APPEND_DISTRIB]
QED

Theorem m2v_order_sccp_run_snoc:
  FOLDL (\lat i. sccp_transfer_inst f i lat) a (xs ++ [j]) =
    sccp_transfer_inst f j (FOLDL (\lat i. sccp_transfer_inst f i lat) a xs)
Proof
  simp[FOLDL_APPEND]
QED

Theorem m2v_order_sccp_block_run:
  ssa_form f /\ MEM bb f.fn_blocks /\ bb_well_formed bb /\
  ((LAST bb.bb_instructions).inst_opcode = JMP \/
   (LAST bb.bb_instructions).inst_opcode = JNZ) /\
  P = (\x. ?p j. MEM p f.fn_blocks /\ MEM j p.bb_instructions /\
                 is_pseudo j.inst_opcode /\ j.inst_opcode <> PHI /\ MEM x j.inst_outputs) /\
  a.sl_executable = b.sl_executable /\ a.sl_targets = b.sl_targets /\
  (!x c. c <> CL_Top /\ c <> CL_Bottom ==>
     (const_lookup a.sl_vals x = c <=> const_lookup b.sl_vals x = c)) /\
  (!x c. P x /\ c <> CL_Top /\ c <> CL_Bottom ==> const_lookup a.sl_vals x <> c) ==>
  let t = FOLDL (\lat i. sccp_transfer_inst f i lat) a bb.bb_instructions in
  let u = FOLDL (\lat i. sccp_transfer_inst g i lat) b (make_ssa_order_block bb).bb_instructions in
    t.sl_executable = u.sl_executable /\ t.sl_targets = u.sl_targets /\
    (!x c. c <> CL_Top /\ c <> CL_Bottom ==>
       (const_lookup t.sl_vals x = c <=> const_lookup u.sl_vals x = c)) /\
    (!x c. P x /\ c <> CL_Top /\ c <> CL_Bottom ==> const_lookup t.sl_vals x <> c)
Proof
  PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >>
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  drule m2v_order_sccp_bb_partition >> PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >>
  strip_tac >>
  qabbrev_tac `xs = FRONT bb.bb_instructions` >>
  qabbrev_tac `j = LAST bb.bb_instructions` >>
  `EVERY (\i. ~is_terminator i.inst_opcode /\
       (!x. MEM x i.inst_outputs ==>
          (if i.inst_opcode = PHI then T else is_pseudo i.inst_opcode = P x))) xs` by
    (fs[EVERY_MEM] >> rpt strip_tac >>
     `MEM i bb.bb_instructions` by metis_tac[MEM_APPEND] >>
     Cases_on `i.inst_opcode = PHI` >> simp[] >>
     irule m2v_order_sccp_ssa_body_shape >> metis_tac[]) >>
  qpat_x_assum `P = _` kall_tac >>
  mp_tac (Q.INST [`xs` |-> `xs`] m2v_order_sccp_reorder_body) >> simp[] >>
  (impl_tac >- metis_tac[]) >> strip_tac >>
  simp[m2v_order_sccp_run_snoc,sccp_transfer_executable] >>
  qabbrev_tac `t = FOLDL (\lat i. sccp_transfer_inst f i lat) a xs` >>
  qabbrev_tac `u = FOLDL (\lat i. sccp_transfer_inst g i lat) b
                   (FILTER (\i. is_pseudo i.inst_opcode) xs ++
                    FILTER (\i. ~is_pseudo i.inst_opcode) xs)` >>
  mp_tac (Q.INST [`i` |-> `j`, `a` |-> `t`, `b` |-> `u`] m2v_order_sccp_last_transfer) >>
  simp[] >> metis_tac[]
QED

Theorem m2v_order_sccp_phi_filter:
  !xs a.
  sccp_eval_phis_for_edge src vs (FILTER (\i. i.inst_opcode = PHI) xs) a =
  sccp_eval_phis_for_edge src vs xs a
Proof
  Induct >- simp[] >>
  rpt gen_tac >> Cases_on `h.inst_opcode = PHI` >> simp[sccp_eval_phis_cons]
QED

(* Both evaluations select the same operand, independently of the lattices. *)
Theorem m2v_order_sccp_phi_select:
  (sccp_eval_phi_for_edge src vs i = NONE /\ sccp_eval_phi_for_edge src ws i = NONE) \/
  ?x op. MEM x i.inst_outputs /\
    sccp_eval_phi_for_edge src vs i = SOME (x,const_eval_operand vs op) /\
    sccp_eval_phi_for_edge src ws i = SOME (x,const_eval_operand ws op)
Proof
  simp[sccp_eval_phi_for_edge_def] >> rpt CASE_TAC >> fs[] >> metis_tac[]
QED

Theorem m2v_order_sccp_phis_exact:
  (!x c. c <> CL_Top /\ c <> CL_Bottom ==>
     (const_lookup vs x = c <=> const_lookup ws x = c)) ==>
  !xs a b.
  a.sl_executable = b.sl_executable /\ a.sl_targets = b.sl_targets /\
  (!x c. c <> CL_Top /\ c <> CL_Bottom ==>
     (const_lookup a.sl_vals x = c <=> const_lookup b.sl_vals x = c)) ==>
  let t = sccp_eval_phis_for_edge src vs xs a in
  let u = sccp_eval_phis_for_edge src ws xs b in
    t.sl_executable = u.sl_executable /\ t.sl_targets = u.sl_targets /\
    (!x c. c <> CL_Top /\ c <> CL_Bottom ==>
       (const_lookup t.sl_vals x = c <=> const_lookup u.sl_vals x = c))
Proof
  strip_tac >> Induct >- simp[sccp_eval_phis_for_edge_def] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!a b. a.sl_executable = b.sl_executable /\ _ ==> _`
    (assume_tac o SIMP_RULE (srw_ss()) [LET_THM]) >>
  Cases_on `h.inst_opcode = PHI` >> simp[sccp_eval_phis_cons] >>
  mp_tac (Q.INST [`i` |-> `h`] m2v_order_sccp_phi_select) >>
  strip_tac >> simp[] >>
  qpat_x_assum `!a b. a.sl_executable = b.sl_executable /\ _ ==> _`
    (irule o SIMP_RULE (srw_ss()) [LET_THM]) >>
  simp[const_lookup_def,FLOOKUP_UPDATE] >>
  rpt gen_tac >> strip_tac >> IF_CASES_TAC >> simp[] >>
  metis_tac[m2v_order_sccp_operand,const_lookup_def]
QED

Theorem m2v_order_sccp_lookup:
  g.fn_blocks = MAP make_ssa_order_block f.fn_blocks /\
  lookup_block v f.fn_blocks = SOME bb ==>
  lookup_block v g.fn_blocks = SOME (make_ssa_order_block bb)
Proof
  metis_tac[lookup_block_map_relation,make_ssa_order_block_label]
QED

Theorem m2v_order_sccp_phi_frame:
  ssa_form f /\ MEM bb f.fn_blocks /\
  (?p j. MEM p f.fn_blocks /\ MEM j p.bb_instructions /\
         is_pseudo j.inst_opcode /\ j.inst_opcode <> PHI /\ MEM x j.inst_outputs) ==>
  const_lookup (sccp_eval_phis_for_edge src vs bb.bb_instructions a).sl_vals x =
  const_lookup a.sl_vals x
Proof
  strip_tac >> simp[const_lookup_def] >>
  `FLOOKUP (sccp_eval_phis_for_edge src vs bb.bb_instructions a).sl_vals x =
   FLOOKUP a.sl_vals x` suffices_by simp[] >>
  irule sccp_eval_phis_preserves_non_phi >> metis_tac[m2v_order_sccp_pseudo_disjoint]
QED

Theorem m2v_order_sccp_edge_run:
  ssa_form f /\ g.fn_blocks = MAP make_ssa_order_block f.fn_blocks /\
  lookup_block v f.fn_blocks = SOME bb /\ bb_well_formed bb /\
  P = (\x. ?p j. MEM p f.fn_blocks /\ MEM j p.bb_instructions /\
                 is_pseudo j.inst_opcode /\ j.inst_opcode <> PHI /\ MEM x j.inst_outputs) /\
  a.sl_executable = b.sl_executable /\ a.sl_targets = b.sl_targets /\
  (!x c. c <> CL_Top /\ c <> CL_Bottom ==>
     (const_lookup a.sl_vals x = c <=> const_lookup b.sl_vals x = c)) /\
  (!x c. P x /\ c <> CL_Top /\ c <> CL_Bottom ==> const_lookup a.sl_vals x <> c) ==>
  let t = sccp_edge_transfer f u v a in
  let r = sccp_edge_transfer g u v b in
    t.sl_executable = r.sl_executable /\ t.sl_targets = r.sl_targets /\
    (!x c. c <> CL_Top /\ c <> CL_Bottom ==>
       (const_lookup t.sl_vals x = c <=> const_lookup r.sl_vals x = c)) /\
    (!x c. P x /\ c <> CL_Top /\ c <> CL_Bottom ==> const_lookup t.sl_vals x <> c)
Proof
  PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >>
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  drule_all m2v_order_sccp_lookup >> strip_tac >>
  Cases_on `FLOOKUP b.sl_targets v = NONE` >-
    simp[sccp_edge_transfer_def,sccp_bottom_def,const_lookup_def] >>
  `MEM bb f.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `!x. P x ==> const_lookup (sccp_eval_phis_for_edge u a.sl_vals bb.bb_instructions
      (a with sl_targets := FEMPTY)).sl_vals x = const_lookup a.sl_vals x` by
    (simp[] >> rpt strip_tac >>
     irule (SIMP_RULE (srw_ss()) [] (Q.INST [`a` |-> `a with sl_targets := FEMPTY`]
                                            m2v_order_sccp_phi_frame)) >>
     qexists `f` >> simp[] >> metis_tac[]) >>
  qpat_x_assum `P = _` kall_tac >>
  simp[sccp_edge_transfer_def] >>
  `FILTER (\i. i.inst_opcode = PHI) (make_ssa_order_block bb).bb_instructions =
   FILTER (\i. i.inst_opcode = PHI) bb.bb_instructions` by
    fs[m2v_order_sccp_block_shape] >>
  `sccp_eval_phis_for_edge u b.sl_vals (make_ssa_order_block bb).bb_instructions
      (b with sl_targets := FEMPTY) =
   sccp_eval_phis_for_edge u b.sl_vals bb.bb_instructions (b with sl_targets := FEMPTY)` by
    metis_tac[m2v_order_sccp_phi_filter] >>
  simp[] >>
  mp_tac (Q.INST [`src` |-> `u`, `vs` |-> `a.sl_vals`, `ws` |-> `b.sl_vals`]
                m2v_order_sccp_phis_exact) >>
  simp[] >> disch_then (qspecl_then
    [`bb.bb_instructions`,`a with sl_targets := FEMPTY`, `b with sl_targets := FEMPTY`] mp_tac) >>
  simp[] >> strip_tac >> simp[] >> metis_tac[]
QED

Theorem m2v_order_sccp_walk_shape:
  branch_forces F fn u v w <=>
  ?vb. lookup_block v fn.fn_blocks = SOME vb /\ vb.bb_instructions <> [] /\
    (LAST vb.bb_instructions).inst_opcode = JNZ /\
    let z = sccp_bottom with sl_executable := T in
    let run = FOLDL (\lat i. sccp_transfer_inst fn i lat) in
    if u = v then FDOM (run z vb.bb_instructions).sl_targets = {w}
    else ?ub. lookup_block u fn.fn_blocks = SOME ub /\ ub.bb_instructions <> [] /\
      (LAST ub.bb_instructions).inst_opcode = JMP /\
      (LAST ub.bb_instructions).inst_operands = [Label v] /\
      FDOM (run (sccp_edge_transfer fn u v (run z ub.bb_instructions))
                vb.bb_instructions).sl_targets = {w}
Proof
  simp[branch_forces_def,LET_THM] >> Cases_on `u = v` >> simp[] >> metis_tac[]
QED

Theorem m2v_order_sccp_block_start:
  ssa_form f /\ MEM bb f.fn_blocks /\ bb_well_formed bb /\
  ((LAST bb.bb_instructions).inst_opcode = JMP \/
   (LAST bb.bb_instructions).inst_opcode = JNZ) /\
  P = (\x. ?p j. MEM p f.fn_blocks /\ MEM j p.bb_instructions /\
                 is_pseudo j.inst_opcode /\ j.inst_opcode <> PHI /\ MEM x j.inst_outputs) /\
  z = sccp_bottom with sl_executable := T ==>
  let t = FOLDL (\lat i. sccp_transfer_inst f i lat) z bb.bb_instructions in
  let r = FOLDL (\lat i. sccp_transfer_inst g i lat) z (make_ssa_order_block bb).bb_instructions in
    t.sl_executable = r.sl_executable /\ t.sl_targets = r.sl_targets /\
    (!x c. c <> CL_Top /\ c <> CL_Bottom ==>
       (const_lookup t.sl_vals x = c <=> const_lookup r.sl_vals x = c)) /\
    (!x c. P x /\ c <> CL_Top /\ c <> CL_Bottom ==> const_lookup t.sl_vals x <> c)
Proof
  strip_tac >>
  mp_tac (Q.INST [`a` |-> `z`, `b` |-> `z`] m2v_order_sccp_block_run) >>
  simp[sccp_bottom_def,const_lookup_def]
QED

Theorem m2v_mssa_sort_branch_forces:
  ssa_form f /\ (!bb. MEM bb f.fn_blocks ==> bb_well_formed bb) /\
  g.fn_blocks = MAP make_ssa_order_block f.fn_blocks /\
  branch_forces F f u v w ==> branch_forces F g u v w
Proof
  simp[m2v_order_sccp_walk_shape,LET_THM] >> strip_tac >>
  `MEM vb f.fn_blocks /\ bb_well_formed vb` by metis_tac[lookup_block_MEM] >>
  `lookup_block v (MAP make_ssa_order_block f.fn_blocks) = SOME (make_ssa_order_block vb)` by
    metis_tac[lookup_block_map_relation,make_ssa_order_block_label] >>
  qexists `make_ssa_order_block vb` >> simp[m2v_order_sccp_block_shape] >>
  qabbrev_tac `P = (\x. ?p j. MEM p f.fn_blocks /\ MEM j p.bb_instructions /\
                   is_pseudo j.inst_opcode /\ j.inst_opcode <> PHI /\ MEM x j.inst_outputs)` >>
  qabbrev_tac `z = sccp_bottom with sl_executable := T` >>
  Cases_on `u = v` >> fs[]
  >- (mp_tac (Q.INST [`bb` |-> `vb`] m2v_order_sccp_block_start) >>
      simp[Abbr `P`,Abbr `z`] >> strip_tac >> fs[]) >>
  rename1 `lookup_block u f.fn_blocks = SOME ub` >>
  `MEM ub f.fn_blocks /\ bb_well_formed ub` by metis_tac[lookup_block_MEM] >>
  `lookup_block u (MAP make_ssa_order_block f.fn_blocks) = SOME (make_ssa_order_block ub)` by
    metis_tac[lookup_block_map_relation,make_ssa_order_block_label] >>
  qexists `make_ssa_order_block ub` >> simp[m2v_order_sccp_block_shape] >>
  mp_tac (Q.INST [`bb` |-> `ub`] m2v_order_sccp_block_start) >>
  simp[GSYM markerTheory.Abbrev_def] >> strip_tac >>
  qabbrev_tac `a = FOLDL (\lat i. sccp_transfer_inst f i lat) z ub.bb_instructions` >>
  qabbrev_tac `b = FOLDL (\lat i. sccp_transfer_inst g i lat) z
                        (make_ssa_order_block ub).bb_instructions` >>
  mp_tac (Q.INST [`bb` |-> `vb`] m2v_order_sccp_edge_run) >> simp[] >> strip_tac >>
  qabbrev_tac `a0 = sccp_edge_transfer f u v a` >>
  qabbrev_tac `b0 = sccp_edge_transfer g u v b` >>
  mp_tac (Q.INST [`bb` |-> `vb`, `a` |-> `a0`, `b` |-> `b0`] m2v_order_sccp_block_run) >>
  simp[] >> strip_tac >> fs[]
QED
