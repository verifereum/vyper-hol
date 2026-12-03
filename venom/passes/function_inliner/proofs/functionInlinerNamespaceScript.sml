(* Static variable namespaces, including both reads and writes. *)
Theory functionInlinerNamespace
Ancestors
  functionInlinerReturnBoundary functionInlinerOrigin functionInlinerContract
  functionInlinerWf functionInlinerDefs functionInlinerSiteLayout
  cfgTransform cfgTransformProps venomInst unitShapeDefs
  venomExecProofs indexedLists rich_list list string arithmetic

Theorem clone_inst_vars_in:
  (!v. P (STRCAT p v)) ==>
  inst_vars_in P (clone_instruction p labels inst)
Proof
  simp[inst_vars_in_operands, clone_instruction_def, EVERY_MAP,
    EVERY_MEM, MEM_MAP] >> rpt strip_tac >- metis_tac[] >>
  Cases_on `op` >>
  simp[clone_operand_def] >> Cases_on `y` >>
  gvs[clone_operand_def, SF boolSimps.COND_elim_ss]
QED

Theorem rewrite_inst_vars_in:
  !inst args outs ret pi ri P.
    inst_vars_in P inst /\
    EVERY (\op. case op of Var v => P v | _ => T) args /\ EVERY P outs /\
    ((inst.inst_opcode = RET \/ inst.inst_opcode = RETFMP) ==>
      raw_return_user_arity inst = SOME (LENGTH outs)) /\
    MEM ri (FST (rewrite_inline_inst args outs ret inst pi)) ==>
    inst_vars_in P ri
Proof
  rpt gen_tac >> strip_tac >>
  Cases_on `is_param_opcode inst.inst_opcode`
  >- (gvs[rewrite_inline_inst_def, inst_vars_in_operands,
          SF boolSimps.COND_elim_ss] >>
      gvs[EVERY_EL]) >>
  Cases_on `inst.inst_opcode = RET \/ inst.inst_opcode = RETFMP`
  >- (`!x. MEM x ri.inst_outputs ==> P x` by
        metis_tac[inline_return_static_write_boundary, EVERY_MEM] >>
      gvs[rewrite_inline_inst_def, MEM_MAPi] >>
      simp[inst_vars_in_operands] >>
      gvs[inst_vars_in_operands, EVERY_MEM] >>
      qpat_x_assum `!op. MEM op inst.inst_operands ==> _` irule >>
      metis_tac[EL_MEM, MEM_FILTER, MEM_TAKE]) >>
  gvs[rewrite_inline_inst_def]
QED

Theorem rewrite_inline_blocks_vars_in:
  !bbs args outs ret pi bbs' pi' P.
    EVERY (\bb. EVERY (inst_vars_in P) bb.bb_instructions) bbs /\
    EVERY (\op. case op of Var v => P v | _ => T) args /\ EVERY P outs /\
    (!bb inst. MEM bb bbs /\ MEM inst bb.bb_instructions /\
      (inst.inst_opcode = RET \/ inst.inst_opcode = RETFMP) ==>
      raw_return_user_arity inst = SOME (LENGTH outs)) /\
    rewrite_inline_blocks args outs ret bbs pi = (bbs',pi') ==>
    EVERY (\bb. EVERY (inst_vars_in P) bb.bb_instructions) bbs'
Proof
  simp[EVERY_MEM] >> rpt strip_tac >>
  qspecl_then [`bbs`, `args`, `outs`, `ret`, `pi'`, `bb`, `e`]
    mp_tac rewrite_inline_blocks_mem >>
  simp[] >> strip_tac >>
  irule rewrite_inst_vars_in >>
  qexistsl [`args`, `inst`, `outs`, `k`, `ret`] >>
  simp[EVERY_MEM] >> metis_tac[]
QED

Theorem rotate_invoke_vars_in:
  EVERY (\op. case op of Var v => P v | _ => T) ops ==>
  EVERY (\op. case op of Var v => P v | _ => T) (rotate_invoke_ops ops)
Proof
  Cases_on `ops` >> simp[rotate_invoke_ops_def]
QED

Theorem clone_blocks_vars_in:
  (!v. P (STRCAT p v)) ==>
  EVERY (\bb. EVERY (inst_vars_in P) bb.bb_instructions)
    (clone_function p fn).fn_blocks
Proof
  simp[clone_function_def, clone_basic_block_def, EVERY_MAP] >>
  strip_tac >> simp[EVERY_MEM] >> rpt strip_tac >>
  irule clone_inst_vars_in >> simp[]
QED

Theorem clone_blocks_return_arity:
  (!r. MEM r (fn_insts fn) /\
    (r.inst_opcode = RET \/ r.inst_opcode = RETFMP) ==>
    raw_return_user_arity r = arity) ==>
  !bb r. MEM bb (clone_function p fn).fn_blocks /\
    MEM r bb.bb_instructions /\
    (r.inst_opcode = RET \/ r.inst_opcode = RETFMP) ==>
    raw_return_user_arity r = arity
Proof
  simp[clone_function_def, clone_basic_block_def, MEM_MAP,
    fn_insts_def, MEM_fn_insts_blocks_iff] >> rpt strip_tac >>
  gvs[MEM_MAP] >>
  `raw_return_user_arity (clone_instruction p (fn_labels fn) y') =
   raw_return_user_arity y'` by
    (irule clone_instruction_return_arity >> gvs[clone_instruction_def]) >>
  gvs[clone_instruction_def] >> metis_tac[]
QED

Theorem inline_call_site_vars_in:
  !caller callee p ret fresh b idx P bb.
    EVERY (inst_vars_in P) (fn_insts caller) /\
    (!v. P (STRCAT p v)) /\
    oEL b caller.fn_blocks = SOME bb /\
    idx < LENGTH bb.bb_instructions /\
    (!r. MEM r (fn_insts callee) /\
      (r.inst_opcode = RET \/ r.inst_opcode = RETFMP) ==>
      raw_return_user_arity r =
        SOME (LENGTH (EL idx bb.bb_instructions).inst_outputs)) ==>
    EVERY (inst_vars_in P)
      (fn_insts (SND (inline_call_site p ret fresh caller callee b idx)))
Proof
  rpt gen_tac >> strip_tac >>
  `MEM bb caller.fn_blocks` by (fs[oEL_THM] >> metis_tac[EL_MEM]) >>
  `inst_vars_in P (EL idx bb.bb_instructions)` by
    metis_tac[EVERY_MEM, fn_insts_def, MEM_fn_insts_blocks_iff, EL_MEM] >>
  `!b. MEM b caller.fn_blocks ==>
    EVERY (inst_vars_in P) b.bb_instructions` by
    metis_tac[EVERY_MEM, fn_insts_def, MEM_fn_insts_blocks_iff] >>
  drule inline_call_site_blocks >>
  disch_then (qspecl_then [`ret`, `p`, `fresh`, `idx`, `callee`] assume_tac) >>
  simp[fn_insts_def] >>
  qmatch_goalsub_abbrev_tac `FST (rewrite_inline_blocks args outs ret clone 0)` >>
  `EVERY (inst_vars_in P) (fn_insts_blocks
      (FST (rewrite_inline_blocks args outs ret clone 0)))` by
    (simp[EVERY_MEM, MEM_fn_insts_blocks_iff] >>
     Cases_on `rewrite_inline_blocks args outs ret clone 0` >>
     `EVERY (\bb. EVERY (inst_vars_in P) bb.bb_instructions) q` by
       (irule rewrite_inline_blocks_vars_in >>
        qexistsl [`args`, `clone`, `outs`, `0`, `r`, `ret`] >>
        simp[Abbr `clone`, clone_blocks_vars_in] >>
        conj_tac >- metis_tac[clone_blocks_return_arity, markerTheory.Abbrev_def] >>
        gvs[Abbr `args`, Abbr `outs`, inst_vars_in_operands] >>
        irule rotate_invoke_vars_in >> simp[]) >>
     fs[EVERY_MEM] >> metis_tac[]) >>
  `MAP (inst_vars_in P) (fn_insts_blocks
      (SND (renumber_inline_blocks (SUC fresh)
        (FST (rewrite_inline_blocks args outs ret clone 0))))) =
    MAP (inst_vars_in P) (fn_insts_blocks
      (FST (rewrite_inline_blocks args outs ret clone 0)))` by
    (irule inline_renumber_inst_projection >> simp[inst_vars_in_operands]) >>
  `EVERY (inst_vars_in P) (fn_insts_blocks
      (SND (renumber_inline_blocks (SUC fresh)
        (FST (rewrite_inline_blocks args outs ret clone 0)))))` by
    (pop_assum (mp_tac o AP_TERM ``EVERY I``) >>
     simp[EVERY_MAP, combinTheory.o_DEF, SF ETA_ss]) >>
  simp[EVERY_MEM, MEM_fn_insts_blocks_iff] >>
  rpt strip_tac >> gvs[]
  >- (drule MEM_LUPDATE_E >> strip_tac >> gvs[] >>
      gvs[inst_vars_in_operands] >>
      pure_rewrite_tac[GSYM inst_vars_in_operands] >>
      metis_tac[MEM_TAKE, EVERY_MEM])
  >- metis_tac[MEM_DROP_IMP, EVERY_MEM]
  >> metis_tac[EVERY_MEM, MEM_fn_insts_blocks_iff]
QED

Theorem fix_inline_phis_vars_in:
  EVERY (inst_vars_in P) (fn_insts fn) ==>
  EVERY (inst_vars_in P) (fn_insts (fix_inline_phis old new bb fn))
Proof
  simp[fix_inline_phis_def, fn_insts_def, MEM_fn_insts_blocks_iff,
       EVERY_MEM, MEM_MAP] >> rpt strip_tac >>
  gvs[SF boolSimps.COND_elim_ss, inst_vars_in_operands,
      subst_label_inst_def, EVERY_MAP, EVERY_MEM, MEM_MAP]
  >- metis_tac[]
  >- (first_x_assum (qspec_then `inst` mp_tac) >>
      impl_tac >- metis_tac[] >> strip_tac >>
      conj_tac >- simp[] >> rpt strip_tac >> gvs[] >>
      qpat_x_assum `!op. MEM op inst.inst_operands ==> _` drule >>
      Cases_on `y` >> simp[subst_label_op_def, SF boolSimps.COND_elim_ss]) >>
  metis_tac[]
QED

Theorem qualified_inline_one_site_vars_in:
  !ctx n caller callee site_id ist caller' ist' P.
    qualified_origin ctx n caller /\ qualified_origin ctx n callee /\
    EVERY (inst_vars_in P) (fn_insts caller) /\
    (!v. P (STRCAT (inline_prefix n) v)) /\
    ist.is_inline_count = n /\
    inline_one_site caller callee site_id ist = SOME (caller',ist') ==>
    EVERY (inst_vars_in P) (fn_insts caller')
Proof
  rpt gen_tac >> strip_tac >>
  drule inline_one_site_SOME >> simp[] >> strip_tac >>
  drule find_invoke_site_indices >> simp[] >> strip_tac >>
  `MEM (EL i (EL b caller.fn_blocks).bb_instructions) (fn_insts caller)` by
    (simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[EL_MEM]) >>
  `EVERY (inst_vars_in P)
    (fn_insts (SND (inline_call_site (inline_prefix ist.is_inline_count)
      (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
      ist.is_next_inst_id caller callee b i)))` by
    (irule inline_call_site_vars_in >> simp[oEL_THM] >> rpt strip_tac >>
     irule qualified_origin_call_return_arity >> metis_tac[]) >>
  qpat_x_assum `caller' = _` mp_tac >> CASE_TAC >>
  strip_tac >> gvs[] >> metis_tac[fix_inline_phis_vars_in]
QED

Theorem qualified_origin_vars_bound:
  !ctx n fn. qualified_origin ctx n fn ==>
    !v. MEM v (cfgTransform$fn_all_vars fn) ==>
      ~isPREFIX "inl" v \/
      ?k. k < n /\ isPREFIX (inline_prefix k) v
Proof
  ho_match_mp_tac qualified_origin_strongind >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >>
      qpat_x_assum `inliner_input_guard ctx` mp_tac >>
      simp[inliner_input_guard_def, EVERY_MEM,
        Excl "isPREFIX", Excl "isPREFIX_def"] >> strip_tac >>
      qpat_x_assum `!fn'. MEM fn' (reachable_ctx ctx).ctx_functions ==> _`
        (qspec_then `fn` mp_tac) >>
      simp[Excl "isPREFIX", Excl "isPREFIX_def"] >> strip_tac >>
      `EVERY (\v. ~isPREFIX "inl" v) (fn_all_vars fn)` by
        (simp[fn_all_vars_in, inst_vars_in_operands, EVERY_MEM,
          Excl "isPREFIX", Excl "isPREFIX_def"] >> metis_tac[]) >>
      fs[EVERY_MEM, Excl "isPREFIX", Excl "isPREFIX_def"] >> metis_tac[])
  >- (rpt strip_tac >> metis_tac[inline_label_bound_mono]) >>
  rpt gen_tac >> strip_tac >>
  rename1 `inline_one_site caller callee site_id ist = SOME (caller',ist')` >>
  drule inline_one_site_counter >> strip_tac >>
  qsuff_tac `EVERY (\v. ~isPREFIX "inl" v \/
      ?k. k < SUC ist.is_inline_count /\ isPREFIX (inline_prefix k) v)
      (fn_all_vars caller')`
  >- (fs[EVERY_MEM, Excl "isPREFIX", Excl "isPREFIX_def"] >> metis_tac[]) >>
  rewrite_tac[fn_all_vars_in] >>
  irule qualified_inline_one_site_vars_in >>
  goal_assum (drule_at (Pat `inline_one_site _ _ _ _ = _`)) >>
  simp[inline_label_bound_clone, Excl "isPREFIX", Excl "isPREFIX_def"] >>
  qexists `ctx` >> simp[Excl "isPREFIX", Excl "isPREFIX_def"] >>
  rewrite_tac[GSYM fn_all_vars_in, EVERY_MEM] >> BETA_TAC >>
  rpt strip_tac >>
  irule inline_label_bound_mono >> qexists `n` >>
  simp[Excl "isPREFIX", Excl "isPREFIX_def"] >>
  first_x_assum irule >> simp[]
QED

Theorem qualified_origin_vars_fresh:
  !ctx n fn v. qualified_origin ctx n fn /\
    MEM v (cfgTransform$fn_all_vars fn) ==>
    ~isPREFIX (inline_prefix n) v
Proof
  metis_tac[qualified_origin_vars_bound, inline_label_bound_fresh]
QED

Theorem qualified_origin_clone_disjoint:
  !ctx n fn v. qualified_origin ctx n fn ==>
    ~MEM (STRCAT (inline_prefix n) v) (cfgTransform$fn_all_vars fn)
Proof
  rpt strip_tac >> drule_all qualified_origin_vars_fresh >>
  simp[stringTheory.isPREFIX_STRCAT]
QED
