Theory o2AssignElimStop
Ancestors
  o2RunKeepBoundary contextCodegenRel o2AssignElimGhost o2AssignElimCopyRun o2AssignElimWindow o2AssignElimPtr
  assignElimMap assignElimDefs assignElimReach assignElimStep assignElimPreserve assignElimStructure frameViewFacts
  unitShapeDefs irSupply lowerDloadPtrStatic passSharedDefs venomWf venomWfProps
  venomInst venomInstructionPositionProps venomFnInstsProofs venomState venomExecProofs
  ptrDiscipline stateFrame decodeStopReach decodeAbortDefs venomExecSemantics finite_map list rich_list[qualified] pred_set words

Theorem ae_resolve_in_source[local]:
  !n op v.
    assign_elim_resolve (assign_elim_copy fn) n op = Var v ==>
    op = Var v \/ MEM v (fn_ir_vars fn)
Proof
  Induct >> simp[assign_elim_resolve_def] >> rpt gen_tac >>
  Cases_on `op` >> simp[] >> rename1 `FLOOKUP _ u` >>
  Cases_on `FLOOKUP (assign_elim_copy fn) u` >> simp[] >>
  rename1 `FLOOKUP (assign_elim_copy fn) u = SOME src` >>
  strip_tac >> first_x_assum drule >> strip_tac >> simp[] >>
  drule assign_elim_copy_lookup >> strip_tac >> simp[fn_ir_vars_member] >>
  metis_tac[operand_var_in_inst_uses, MEM]
QED

Theorem ae_target_vars_source:
  MEM v (fn_ir_vars (assign_elim_function fn)) ==> MEM v (fn_ir_vars fn)
Proof
  simp[fn_ir_vars_member, inst_uses_def, MEM_operand_vars_eq_Var] >> strip_tac >>
  rename1 `MEM j target_bb.bb_instructions` >>
  `MEM j (fn_insts (assign_elim_function fn))` by metis_tac[MEM_fn_insts] >>
  fs[pin_inst_members] >>
  rename1 `MEM i (fn_insts fn)` >> drule fn_insts_mem_block >> strip_tac >>
  Cases_on `i.inst_opcode = PHI` >> gvs[subst_operands_map_def, MEM_MAP]
  >- metis_tac[]
  >- metis_tac[]
  >- metis_tac[] >>
  qpat_assum `Var v = subst_op_map (assign_elim_copies fn) _` (assume_tac o SYM) >>
  drule (REWRITE_RULE [GSYM pin_subst_resolve] (Q.SPEC `SUC (LENGTH (fn_insts fn))` ae_resolve_in_source)) >> strip_tac >>
  fs[fn_ir_vars_member, inst_uses_def, MEM_operand_vars_eq_Var] >> metis_tac[]
QED

Theorem ae_resolve_retpc[local]:
  !n op.
    ssa_form fn ==>
    ((?w. assign_elim_resolve (assign_elim_copy fn) n op = Var w /\ retpc_var fn w) <=>
     ?v. op = Var v /\ retpc_var fn v)
Proof
  Induct >> simp[assign_elim_resolve_def] >> rpt gen_tac >> strip_tac >>
  Cases_on `op` >> simp[] >> rename1 `FLOOKUP _ v` >>
  Cases_on `FLOOKUP (assign_elim_copy fn) v` >> simp[] >>
  rename1 `FLOOKUP (assign_elim_copy fn) v = SOME src` >>
  drule assign_elim_copy_lookup >> strip_tac >>
  rename1 `is_forwardable_assign (phi_used_vars fn) i` >>
  `MEM i (fn_insts fn)` by metis_tac[MEM_fn_insts] >>
  `i.inst_opcode = ASSIGN` by metis_tac[assign_elim_forwardable_shape] >>
  Cases_on `src` >> simp[] >> gvs[] >>
  metis_tac[assign_nonvar_output_not_retpc, assign_output_retpc, MEM, operand_distinct]
QED

Theorem ae_subst_retpc:
  ssa_form fn ==>
  ((?w. subst_op_map (assign_elim_copies fn) op = Var w /\ retpc_var fn w) <=>
   ?v. op = Var v /\ retpc_var fn v)
Proof
  simp[pin_subst_resolve, ae_resolve_retpc]
QED

Theorem ae_target_retpc_source:
  ssa_form fn /\ retpc_var (assign_elim_function fn) v ==> retpc_var fn v
Proof
  strip_tac >>
  `!origin g v. copy_phi_var origin g v ==>
     origin = RETPC_PARAM /\ g = assign_elim_function fn ==> retpc_var fn v` suffices_by
    metis_tac[retpc_var_def] >>
  ho_match_mp_tac copy_phi_var_ind >> rpt conj_tac >> rpt gen_tac >> strip_tac >> strip_tac >>
  gvs[pin_inst_members] >>
  rename1 `MEM srcinst (fn_insts fn)` >>
  Cases_on `srcinst.inst_opcode = PHI` >> gvs[subst_operands_map_def]
  >- (simp[retpc_var_def] >> irule copy_phi_var_seed >> qexists_tac `srcinst` >> simp[])
  >- (`?w. x0 = Var w /\ retpc_var fn w` by
        (mp_tac (Q.INST [`op` |-> `x0`, `fn` |-> `fn`] ae_subst_retpc) >> simp[] >> metis_tac[]) >>
      simp[retpc_var_def] >> irule copy_phi_var_assign >> metis_tac[retpc_var_def]) >>
  simp[retpc_var_def] >> irule copy_phi_var_phi >> metis_tac[retpc_var_def]
QED

Theorem ae_stop_relocate_source:
  FINITE {v | IS_SOME (matched v)} /\
  (!v op. matched v = SOME op ==>
    lookup_var v s = eval_operand op t /\
    op_prov G (Var v) = op_prov G' op /\ op_taint tn (Var v) = op_taint tn' op /\
    (!w. op = Var w /\ retpc_var fn' w ==> retpc_var fn v)) /\
  (!w b z. FLOOKUP G' w = SOME (b,z) ==>
    (move_site w = b \/ move_site w + z < dimword (:256)) /\
    (b + z < 2 ** 254 ==> move_site w + z < 2 ** 254)) /\
  (!w x b z. FLOOKUP G' w = SOME (b,z) /\ FLOOKUP G' x = SOME (b,z) /\ 0 < z ==>
    move_site w = move_site x) /\
  (!v. ~retpc_var fn' v /\ op_taint tn' (Var v) = {} ==>
    lookup_var v u = OPTION_MAP (reloc_var_val G' move_site v) (lookup_var v t)) /\
  (!v. ~retpc_var fn' v /\ IS_SOME (lookup_var v t) ==> IS_SOME (lookup_var v u)) /\
  u.vs_labels = t.vs_labels ==>
  ?reloc vars.
    (!v b z. FLOOKUP G v = SOME (b,z) ==>
      (reloc v = b \/ reloc v + z < dimword (:256)) /\
      (b + z < 2 ** 254 ==> reloc v + z < 2 ** 254)) /\
    (!v w b z. FLOOKUP G v = SOME (b,z) /\ FLOOKUP G w = SOME (b,z) /\ 0 < z ==>
      reloc v = reloc w) /\
    (!v. ~retpc_var fn v /\ op_taint tn (Var v) = {} ==>
      FLOOKUP vars v = OPTION_MAP (reloc_var_val G reloc v) (lookup_var v s)) /\
    (!v. ~retpc_var fn v /\ IS_SOME (lookup_var v s) ==> IS_SOME (FLOOKUP vars v)) /\
    (!v op. matched v = SOME op ==> FLOOKUP vars v = eval_operand op u)
Proof
  strip_tac >>
  `!v w. matched v = SOME (Var w) ==> FLOOKUP G v = FLOOKUP G' w` by
    (rpt gen_tac >> strip_tac >> qpat_assum `!v op. matched v = SOME op ==> _`
      (qspecl_then [`v`,`Var w`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (ACCEPT_TAC o SIMP_RULE (srw_ss()) [op_prov_def] o el 2 o CONJUNCTS)) >>
  qabbrev_tac `live = \v. ?w. matched v = SOME (Var w)` >>
  qabbrev_tac `f = \v. move_site (@w. matched v = SOME (Var w))` >>
  `!v w. matched v = SOME (Var w) ==> live v /\ f v = move_site w` by
    (simp[Abbr`live`,Abbr`f`] >> rpt strip_tac >>
     `(@x. matched v = SOME (Var x)) = w` by (SELECT_ELIM_TAC >> simp[] >> metis_tac[]) >> simp[]) >>
  `!v b z. live v /\ FLOOKUP G v = SOME (b,z) ==>
      (f v = b \/ f v + z < dimword (:256)) /\
      (b + z < 2 ** 254 ==> f v + z < 2 ** 254)` by
    (rpt gen_tac >> strip_tac >> fs[Abbr`live`] >>
     `FLOOKUP G' w = SOME (b,z)` by
       (qpat_assum `!v w. matched v = SOME (Var w) ==> FLOOKUP G v = FLOOKUP G' w`
          (qspecl_then [`v`,`w`] (fn th =>
             qpat_assum `matched v = SOME (Var w)` (SUBST1_TAC o SYM o MATCH_MP th))) >>
        first_assum ACCEPT_TAC) >>
     `f v = move_site w` by
       (qpat_assum `!v w. matched v = SOME (Var w) ==> f v = move_site w`
          (qspecl_then [`v`,`w`] (fn th => qpat_assum `matched v = SOME (Var w)` (ACCEPT_TAC o MATCH_MP th)))) >>
     qpat_assum `!w b z. FLOOKUP G' w = SOME (b,z) ==> _`
       (qspecl_then [`w`,`b`,`z`] (fn th => qpat_assum `FLOOKUP G' w = SOME (b,z)` (mp_tac o MATCH_MP th))) >>
     simp[]) >>
  `!v w b z. live v /\ live w /\ FLOOKUP G v = SOME (b,z) /\
     FLOOKUP G w = SOME (b,z) /\ 0 < z ==> f v = f w` by
    (rpt strip_tac >> fs[Abbr`live`] >>
     `FLOOKUP G' w' = FLOOKUP G v /\ FLOOKUP G' w'' = FLOOKUP G w` by
       (fs[op_prov_def] >> metis_tac[op_prov_def]) >> metis_tac[]) >>
  drule_all decode_reloc_extend_live >> strip_tac >>
  `!v resolved. matched v = SOME resolved ==> ~retpc_var fn v ==>
    (op_taint tn (Var v) = {} ==> eval_operand resolved u =
       OPTION_MAP (reloc_var_val G reloc v) (lookup_var v s)) /\
    (IS_SOME (lookup_var v s) ==> IS_SOME (eval_operand resolved u))` by
    (rpt gen_tac >> strip_tac >> strip_tac >>
     qpat_x_assum `!v op. matched v = SOME op ==> lookup_var v s = _ /\ _`
       (qspecl_then [`v`,`resolved`] (fn th =>
           qpat_assum `matched v = SOME resolved` (strip_assume_tac o MATCH_MP th))) >>
     namedCases_on `resolved` ["c","w","lbl"] >> gvs[eval_operand_def, op_prov_def, op_taint_def, reloc_var_val_def]
     >- (`FLOOKUP G v = FLOOKUP G' w` by
       (qpat_assum `!v w. matched v = SOME (Var w) ==> FLOOKUP G v = FLOOKUP G' w`
          (qspecl_then [`v`,`w`] (fn th => qpat_assum `matched v = SOME (Var w)` (ACCEPT_TAC o MATCH_MP th)))) >>
     `live v /\ f v = move_site w` by
       (qpat_assum `!v w. matched v = SOME (Var w) ==> live v /\ f v = move_site w`
          (qspecl_then [`v`,`w`] (fn th => qpat_assum `matched v = SOME (Var w)` (ACCEPT_TAC o MATCH_MP th)))) >>
     `reloc_var_val G' move_site w = reloc_var_val G reloc v` by
       (simp[FUN_EQ_THM, reloc_var_val_def] >>
        namedCases_on `FLOOKUP G' w` ["","site"] >> fs[] >>
        PairCases_on `site` >> fs[] >>
        `reloc v = f v` by
          (qpat_assum `!v b z. live v /\ FLOOKUP G v = SOME (b,z) ==> _`
             (qspecl_then [`v`,`site0`,`site1`] mp_tac) >> simp[] >> metis_tac[]) >>
        metis_tac[]) >>
     simp[]) >>
     Cases_on `FLOOKUP t.vs_labels lbl` >> gvs[reloc_var_val_def]) >>
  qabbrev_tac `pick = \v. case matched v of
    NONE => OPTION_MAP (reloc_var_val G reloc v) (lookup_var v s)
    | SOME op => eval_operand op u` >>
  `FINITE {v | IS_SOME (pick v)}` by
    (irule SUBSET_FINITE >> qexists_tac `{v | IS_SOME (matched v)} UNION FDOM s.vs_vars` >>
     simp[SUBSET_DEF, Abbr`pick`, lookup_var_def] >> rpt gen_tac >>
     Cases_on `matched x` >> Cases_on `FLOOKUP s.vs_vars x` >> fs[FLOOKUP_DEF]) >>
  qabbrev_tac `vars = FUN_FMAP (\v. THE (pick v)) {v | IS_SOME (pick v)}` >>
  `!v. FLOOKUP vars v = pick v` by
    (simp[Abbr`vars`, FLOOKUP_FUN_FMAP] >> gen_tac >> Cases_on `pick v` >> simp[]) >>
  qexistsl_tac [`reloc`,`vars`] >> simp[] >>
  rpt conj_tac >> rpt gen_tac >> strip_tac >> simp[Abbr`pick`] >>
  namedCases_on `matched v` ["","resolved"] >> simp[] >>
  Cases_on `lookup_var v s` >> fs[] >>
  qpat_x_assum `!v resolved. matched v = SOME resolved ==> ~retpc_var fn v ==> _`
    (qspecl_then [`v`,`resolved`] mp_tac) >> simp[]
QED

Theorem ae_available_root_kept[local]:
  wf_function fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\
  def_available_at fn bb point v /\ subst_op_map (assign_elim_copies fn) (Var v) = Var w ==>
  MEM w (fn_ir_vars (assign_elim_function fn))
Proof
  strip_tac >> drule_all assign_elim_subst_available >> strip_tac >>
  fs[def_available_at_def] >>
  rename1 `MEM w root_inst.inst_outputs` >>
  `~is_forwardable_assign (phi_used_vars fn) root_inst` by metis_tac[pin_writer_kept] >>
  `MEM root_inst (fn_insts fn)` by metis_tac[MEM_fn_insts] >>
  `MEM (if root_inst.inst_opcode = PHI then root_inst
        else subst_operands_map (assign_elim_copies fn) root_inst)
        (fn_insts (assign_elim_function fn))` by
    (simp[pin_inst_members] >> qexists_tac `root_inst` >> simp[]) >>
  drule fn_insts_mem_block >> strip_tac >>
  irule (iffRL fn_ir_vars_member) >>
  metis_tac[pin_kept_fields]
QED

Theorem ae_stop_match:
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\
  fn_entry_state fn s0 /\ frame_reach C fn s0 inst s /\
  ae_copy_ghost_at fn inst s G tn.t_var /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  keep2_state_agrees fn (assign_elim_function fn) s t /\
  keep2_ghosts fn (assign_elim_function fn) G tn G' tn' ==>
  ?matched.
    FINITE {v | IS_SOME (matched v)} /\
    (!v. MEM v (fn_ir_vars (assign_elim_function fn)) ==> matched v = SOME (Var v)) /\
    (!v r. FLOOKUP (assign_elim_copies fn) v = SOME r /\ def_available_at fn bb (SOME inst) v ==>
      matched v = SOME r) /\
    (!v op. matched v = SOME op ==>
      lookup_var v s = eval_operand op t /\
      op_prov G (Var v) = op_prov G' op /\ op_taint tn (Var v) = op_taint tn' op /\
      (!w. op = Var w /\ retpc_var (assign_elim_function fn) w ==> retpc_var fn v))
Proof
  strip_tac >>
  `!v. MEM v (fn_ir_vars (assign_elim_function fn)) ==>
     lookup_var v s = lookup_var v t /\ FLOOKUP G v = FLOOKUP G' v /\
     op_taint tn (Var v) = op_taint tn' (Var v)` by
    (rpt gen_tac >> strip_tac >> drule ae_target_vars_source >> strip_tac >>
     fs[keep2_state_agrees_def, keep2_ghosts_def] >>
     conj_tac
     >- (qpat_assum `DRESTRICT t.vs_vars _ = DRESTRICT s.vs_vars _`
          (mp_tac o Q.AP_TERM `\m. FLOOKUP m v`) >>
         simp[FLOOKUP_DRESTRICT, lookup_var_def]) >>
     simp[op_taint_def]) >>
  `t.vs_labels = s.vs_labels` by
    (fs[keep2_state_agrees_def] >>
     qpat_assum `execution_frame _ = execution_frame _`
        (mp_tac o Q.AP_TERM `\s. s.vs_labels`) >> simp[execution_frame_def]) >>
  qabbrev_tac `matched = \v.
    if MEM v (fn_ir_vars (assign_elim_function fn)) then SOME (Var v)
    else if def_available_at fn bb (SOME inst) v
         then FLOOKUP (assign_elim_copies fn) v else NONE` >>
  qexists_tac `matched` >>
  conj_tac
  >- (irule SUBSET_FINITE >> qexists_tac `set (fn_ir_vars (assign_elim_function fn)) UNION FDOM (assign_elim_copies fn)` >>
      simp[SUBSET_DEF, Abbr`matched`] >> rpt gen_tac >> Cases_on `MEM x (fn_ir_vars (assign_elim_function fn))` >>
      simp[] >> Cases_on `def_available_at fn bb (SOME inst) x` >> simp[FLOOKUP_DEF]) >>
  conj_tac >- simp[Abbr`matched`] >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      `v NOTIN set (fn_ir_vars (assign_elim_function fn))` by
        (fs[FLOOKUP_DEF, ae_deleted_def] >>
         fs[assign_elim_copy_domain] >>
         rename1 `MEM di (fn_insts fn)` >> drule fn_insts_mem_block >> strip_tac >>
         rename1 `MEM di db.bb_instructions` >>
         `MEM v di.inst_outputs` by simp[] >>
         `fn_dominates fn db.bb_label bb.bb_label` by
           (qpat_assum `def_available_at fn bb (SOME inst) v` mp_tac >>
            PURE_REWRITE_TAC [def_available_at_def] >> strip_tac >>
            `def_inst = di` by metis_tac[ssa_form_output_unique] >>
            `def_bb = db` by metis_tac[wf_function_instruction_block] >> gvs[]) >>
         `fn_reachable fn db.bb_label` by metis_tac[fn_dominates_dom_reachable] >>
         irule ae_deleted_var_absent >> simp[ae_deleted_def] >> qexistsl_tac [`db`,`di`] >> simp[]) >>
      simp[Abbr`matched`]) >>
  rpt gen_tac >> simp[Abbr`matched`] >> strip_tac >>
  Cases_on `MEM v (fn_ir_vars (assign_elim_function fn))` >> gvs[]
  >- (simp[eval_operand_def, op_prov_def] >> metis_tac[ae_target_retpc_source]) >>
  `def_available_at fn bb (SOME inst) v /\ FLOOKUP (assign_elim_copies fn) v = SOME op` by
    (Cases_on `def_available_at fn bb (SOME inst) v` >> fs[]) >>
  `subst_op_map (assign_elim_copies fn) (Var v) = op` by simp[subst_op_map_def] >>
  `eval_operand op s = lookup_var v s` by metis_tac[ae_available_copy_value] >>
  `op_prov G op = op_prov G (Var v) /\ op_taint tn op = op_taint tn (Var v)` by
    (mp_tac (Q.INST [`i` |-> `inst`,`s` |-> `s`,`G` |-> `G`,
      `tv` |-> `tn.t_var`,`fn` |-> `fn`,`bb` |-> `bb`] ae_copy_ghost_resolve) >>
     disch_then (qspecl_then [`SUC (LENGTH (fn_insts fn))`,`Var v`] mp_tac) >>
     simp[GSYM pin_subst_resolve] >>
     Cases_on `op` >> simp[op_taint_def]) >>
  Cases_on `op` >> gvs[eval_operand_def, op_prov_def, op_taint_def] >>
  rename1 `FLOOKUP (assign_elim_copies fn) v = SOME (Var w)` >>
  `MEM w (fn_ir_vars (assign_elim_function fn))` by metis_tac[ae_available_root_kept] >>
  `retpc_var (assign_elim_function fn) w ==> retpc_var fn v` by
    (strip_tac >> drule_all ae_target_retpc_source >> strip_tac >>
     mp_tac (Q.INST [`op` |-> `Var v`,`fn` |-> `fn`] ae_subst_retpc) >>
     simp[] >> metis_tac[]) >>
  metis_tac[]
QED

Theorem ae_block_filter:
  fn_inst_wf fn /\ MEM bb fn.fn_blocks ==>
  !xs. (!i. MEM i xs ==> MEM i bb.bb_instructions) ==>
    FLAT (MAP (assign_elim_inst (phi_used_vars fn) (assign_elim_copies fn)) xs) =
    MAP (subst_operands_map (assign_elim_copies fn)) (FILTER (\i. ~ae_deleted fn i) xs)
Proof
  strip_tac >> Induct >- simp[] >> gen_tac >> disch_tac >>
  `MEM h bb.bb_instructions` by metis_tac[MEM] >>
  `FLAT (MAP (assign_elim_inst (phi_used_vars fn) (assign_elim_copies fn)) xs) =
     MAP (subst_operands_map (assign_elim_copies fn)) (FILTER (\i. ~ae_deleted fn i) xs)` by
    metis_tac[MEM] >>
  Cases_on `ae_deleted fn h` >> fs[ae_deleted_def, assign_elim_inst_def] >>
  Cases_on `h.inst_opcode = PHI` >> simp[] >>
  simp[subst_operands_map_def] >>
  `MAP (subst_op_map (assign_elim_copies fn)) h.inst_operands = h.inst_operands` suffices_by simp[] >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM (CONJUNCT2 MAP_ID)))) >>
  irule MAP_CONG >> simp[] >> rpt strip_tac >> Cases_on `x` >> simp[subst_op_map_def] >>
  rename1 `MEM (Var v) h.inst_operands` >>
  `v NOTIN FDOM (assign_elim_copy fn)` by metis_tac[assign_elim_phi_operand_kept, MEM] >>
  simp[FLOOKUP_DEF]
QED

Theorem ae_stop_position:
  wf_function fn /\ fn_inst_wf fn /\ MEM bb fn.fn_blocks /\
  lookup_block bb.bb_label (assign_elim_function fn).fn_blocks = SOME bb' /\
  k < LENGTH bb.bb_instructions /\
  n < LENGTH bb'.bb_instructions /\
  (EL n bb'.bb_instructions).inst_id = (EL k bb.bb_instructions).inst_id ==>
  ~ae_deleted fn (EL k bb.bb_instructions) /\
  n = LENGTH (FILTER (\i. ~ae_deleted fn i) (TAKE k bb.bb_instructions)) /\
  EL n bb'.bb_instructions = subst_operands_map (assign_elim_copies fn) (EL k bb.bb_instructions) /\
  DROP n bb'.bb_instructions =
    MAP (subst_operands_map (assign_elim_copies fn)) (FILTER (\i. ~ae_deleted fn i) (DROP k bb.bb_instructions))
Proof
  strip_tac >>
  `MEM bb' (assign_elim_function fn).fn_blocks /\ bb'.bb_label = bb.bb_label` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `bb'.bb_instructions = FLAT (MAP (assign_elim_inst (phi_used_vars fn) (assign_elim_copies fn)) bb.bb_instructions)` by
    (fs[pin_block_mem] >> gvs[] >> metis_tac[same_label_same_block]) >>
  `bb'.bb_instructions = MAP (subst_operands_map (assign_elim_copies fn)) (FILTER (\i. ~ae_deleted fn i) bb.bb_instructions)` by
    metis_tac[ae_block_filter] >>
  qpat_x_assum `bb'.bb_instructions = FLAT _` kall_tac >>
  `?i. MEM i bb.bb_instructions /\ ~ae_deleted fn i /\
        EL n bb'.bb_instructions = subst_operands_map (assign_elim_copies fn) i` by
    (`n < LENGTH (FILTER (\i. ~ae_deleted fn i) bb.bb_instructions)` by fs[] >>
     `MEM (EL n (FILTER (\i. ~ae_deleted fn i) bb.bb_instructions))
       (FILTER (\i. ~ae_deleted fn i) bb.bb_instructions)` by simp[EL_MEM] >>
     qexists_tac `EL n (FILTER (\i. ~ae_deleted fn i) bb.bb_instructions)` >>
     fs[EL_MAP,MEM_FILTER]) >>
  `i = EL k bb.bb_instructions` by
    (qpat_x_assum `MEM i bb.bb_instructions` mp_tac >> simp[MEM_EL] >> strip_tac >> rename1 `m < LENGTH bb.bb_instructions` >>
     `(EL m bb.bb_instructions).inst_id = (EL k bb.bb_instructions).inst_id` by
       fs[subst_operands_map_def] >>
     `m = k` by metis_tac[fn_inst_ids_distinct_position_unique, wf_function_def] >> simp[]) >>
  `~ae_deleted fn (EL k bb.bb_instructions)` by metis_tac[] >>
  qabbrev_tac `kept = \i. ~ae_deleted fn i` >>
  qabbrev_tac `p = LENGTH (FILTER kept (TAKE k bb.bb_instructions))` >>
  `bb'.bb_instructions = MAP (subst_operands_map (assign_elim_copies fn)) (FILTER kept (TAKE k bb.bb_instructions)) ++
      subst_operands_map (assign_elim_copies fn) (EL k bb.bb_instructions) ::
        MAP (subst_operands_map (assign_elim_copies fn)) (FILTER kept (DROP (SUC k) bb.bb_instructions))` by
    (qpat_x_assum `bb'.bb_instructions = MAP _ _` mp_tac >>
     `bb.bb_instructions = TAKE k bb.bb_instructions ++ EL k bb.bb_instructions::DROP (SUC k) bb.bb_instructions` by
       metis_tac[TAKE_DROP, rich_listTheory.DROP_CONS_EL] >>
     pop_assum (fn th => CONV_TAC (LAND_CONV (RAND_CONV (ONCE_REWRITE_CONV [th])))) >>
     simp[FILTER_APPEND_DISTRIB,MAP_APPEND,Abbr`kept`]) >>
  `p < LENGTH bb'.bb_instructions /\ EL p bb'.bb_instructions = subst_operands_map (assign_elim_copies fn) (EL k bb.bb_instructions)` by
    (qpat_x_assum `bb'.bb_instructions = _ ++ _` SUBST1_TAC >>
     simp[Abbr`p`,rich_listTheory.EL_APPEND2]) >>
  `fn_inst_ids_distinct (assign_elim_function fn)` by metis_tac[pin_inst_ids,wf_function_def] >>
  `p = n` by metis_tac[inst_ids_el_eq] >>
  qpat_x_assum `p = n` (SUBST_ALL_TAC o SYM) >>
  simp[] >>
  qpat_x_assum `bb'.bb_instructions = _ ++ _` SUBST1_TAC >>
  simp[rich_listTheory.EL_APPEND2,rich_listTheory.DROP_APPEND,rich_listTheory.DROP_CONS_EL,Abbr`kept`] >>
  `p - (p + 1) = 0` by simp[arithmeticTheory.SUB_EQ_0] >>
  `DROP p (MAP (subst_operands_map (assign_elim_copies fn)) (FILTER (\i. ~ae_deleted fn i) (TAKE k bb.bb_instructions))) = []` by
    (irule rich_listTheory.DROP_LENGTH_NIL_rwt >> simp[Abbr`p`]) >>
  simp[]
QED

Theorem ae_stop_window_inputs:
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\
  MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label /\
  p < LENGTH bb.bb_instructions /\
  (!x r. FLOOKUP (assign_elim_copies fn) x = SOME r /\
    def_available_at fn bb (SOME (EL p bb.bb_instructions)) x ==>
    lookup_var x u = eval_operand r v) /\
  xs = TAKE len (DROP p bb.bb_instructions) ==>
  (!x r k n. FLOOKUP (assign_elim_copies fn) x = SOME r /\
    k < n /\ n < LENGTH xs /\
    (?w. r = Var w /\ MEM w (EL k xs).inst_outputs) /\
    MEM (Var x) (EL n xs).inst_operands ==>
    ?m. k < m /\ m < n /\ MEM x (EL m xs).inst_outputs) /\
  (!x r n w. FLOOKUP (assign_elim_copies fn) x = SOME r /\
    n < LENGTH xs /\ MEM (Var x) (EL n xs).inst_operands /\
    (!m. m < n ==> ~MEM x (EL m xs).inst_outputs) /\
    lookup_var x u = SOME w ==> eval_operand r v = SOME w)
Proof
  strip_tac >>
  `!n. n < LENGTH xs ==> n + p < LENGTH bb.bb_instructions /\
       EL n xs = EL (n+p) bb.bb_instructions` by
    (rpt strip_tac >>
     `n < len /\ n < LENGTH (DROP p bb.bb_instructions)` by
       (qpat_x_assum `xs = TAKE _ _` SUBST_ALL_TAC >>
        fs[LENGTH_TAKE_EQ] >> BasicProvers.every_case_tac >> fs[] >> decide_tac) >>
     `n + p < LENGTH bb.bb_instructions` by (fs[] >> decide_tac) >>
     fs[EL_TAKE,EL_DROP]) >>
  conj_tac >> rpt strip_tac >>
  `n+p < LENGTH bb.bb_instructions /\ EL n xs = EL (n+p) bb.bb_instructions` by metis_tac[] >>
  `def_available_at fn bb (SOME (EL (n+p) bb.bb_instructions)) x` by
    (irule ae_copy_use_available >> metis_tac[]) 
  >- (`k+p < n+p /\ EL k xs = EL (k+p) bb.bb_instructions` by
        (conj_tac >- decide_tac >>
         `k < LENGTH xs` by decide_tac >> metis_tac[]) >>
      `?m. k+p < m /\ m < n+p /\ MEM x (EL m bb.bb_instructions).inst_outputs` by
        (irule ae_copy_root_order >> metis_tac[]) >>
      qexists_tac `m-p` >>
      `k < m-p /\ m-p < n /\ m-p+p = m` by decide_tac >>
      `m-p < LENGTH xs` by decide_tac >>
      `EL (m-p) xs = EL m bb.bb_instructions` by metis_tac[] >>
      asm_rewrite_tac[]) >>
  `!m. p <= m /\ m < n+p ==> ~MEM x (EL m bb.bb_instructions).inst_outputs` by
    (rpt strip_tac >>
     `m-p < n /\ m-p+p = m` by decide_tac >>
     `m-p < LENGTH xs` by decide_tac >>
     `EL (m-p) xs = EL m bb.bb_instructions` by metis_tac[] >>
     metis_tac[]) >>
  `def_available_at fn bb (SOME (EL p bb.bb_instructions)) x` by
    (irule ae_available_earlier >> simp[] >> qexists_tac `n+p` >> simp[] >> decide_tac) >>
  metis_tac[]
QED

Theorem ae_filter_drop_deleted:
  p <= k /\ k <= LENGTH xs /\
  (!n. p <= n /\ n < k ==> ae_deleted fn (EL n xs)) ==>
  FILTER (\i. ~ae_deleted fn i) (DROP p xs) =
  FILTER (\i. ~ae_deleted fn i) (DROP k xs)
Proof
  strip_tac >>
  `k-p+p = k /\ k-p <= LENGTH (DROP p xs)` by simp[] >>
  `FILTER (\i. ~ae_deleted fn i) (TAKE (k-p) (DROP p xs)) = []` by
    (simp[FILTER_EQ_NIL,EVERY_MEM,MEM_EL,EL_TAKE,EL_DROP] >> rpt strip_tac >>
     `n + p < k /\ p <= n+p` by decide_tac >>
     `n + p < LENGTH xs` by decide_tac >>
     simp[EL_TAKE,EL_DROP] >> metis_tac[]) >>
  `DROP p xs = TAKE (k-p) (DROP p xs) ++ DROP k xs` by
    metis_tac[TAKE_DROP,rich_listTheory.DROP_DROP_T] >>
  pop_assum (fn th => CONV_TAC (LAND_CONV (RAND_CONV (ONCE_REWRITE_CONV [th])))) >>
  simp[FILTER_APPEND_DISTRIB]
QED
