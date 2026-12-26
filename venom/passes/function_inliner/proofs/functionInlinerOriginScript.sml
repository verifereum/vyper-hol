(* Proof-only provenance for intermediate functions.  The input contract is
   used only at the roots: generated functions need not satisfy it again.
   Counter weakening lets functions untouched by another site's rewrite share
   the current global name supply. *)
Theory functionInlinerOrigin
Ancestors
  o2FunctionInlinerContract o2PassContract
  functionInlinerContract functionInlinerWf functionInlinerDefs
  functionInlinerSiteLayout functionInlinerShapeCheck o1PassContract unitShapeDefs callLayoutDefs
  o2FunctionInlinerContract o2PassContract o2UnitShapeDefs
  fcgDefs fcgAnalysisProps irSupply cfgTransform
  indexedLists venomInst venomWfProps venomWf venomExecProofs list rich_list arithmetic string

Inductive qualified_origin:
  (!ctx fn.
    inliner_shape_ok ctx /\ inliner_input_guard ctx /\
    MEM fn (reachable_ctx ctx).ctx_functions ==>
    qualified_origin ctx 0 fn) /\
  (!ctx n m fn.
    qualified_origin ctx n fn /\ n <= m ==>
    qualified_origin ctx m fn) /\
  (!ctx n caller callee site_id ist caller' ist'.
    qualified_origin ctx n caller /\ qualified_origin ctx n callee /\
    ist.is_inline_count = n /\
    EVERY (\id. id < ist.is_next_inst_id) (fn_ir_inst_ids caller) /\
    inline_one_site caller callee site_id ist = SOME (caller',ist') ==>
    qualified_origin ctx ist'.is_inline_count caller')
End

Theorem qualified_origin_structure:
  !ctx n fn. qualified_origin ctx n fn ==>
    wf_function fn /\
    EVERY (\bb. ~isPREFIX "inl" bb.bb_label \/
      ?k. k < n /\ isPREFIX (inline_prefix k) bb.bb_label) fn.fn_blocks
Proof
  ho_match_mp_tac qualified_origin_ind >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> conj_tac
      >- (fs[inliner_shape_ok_def, o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM] >>
          metis_tac[]) >>
      drule_all inliner_input_guard_names >>
      simp[fn_labels_def, EVERY_MAP, Excl "isPREFIX", Excl "isPREFIX_def"])
  >- (rpt strip_tac >> metis_tac[inline_blocks_bound_mono])
  >> rpt gen_tac >> strip_tac >>
  gvs[Excl "isPREFIX", Excl "isPREFIX_def"] >>
  drule_all inline_one_site_structure >> strip_tac >>
  gvs[Excl "isPREFIX", Excl "isPREFIX_def"]
QED

Theorem inline_call_site_name[simp]:
  (SND (inline_call_site p r n caller callee b idx)).fn_name = caller.fn_name
Proof
  Cases_on `oEL b caller.fn_blocks` >>
  simp[inline_call_site_def, pairTheory.UNCURRY]
QED

Theorem fix_inline_phis_name[simp]:
  (fix_inline_phis l r bb fn).fn_name = fn.fn_name
Proof
  simp[fix_inline_phis_def]
QED

Theorem inline_one_site_name:
  inline_one_site caller callee site_id ist = SOME (caller',ist') ==>
  caller'.fn_name = caller.fn_name
Proof
  strip_tac >> drule inline_one_site_cases >> simp[] >> strip_tac >>
  gvs[] >> metis_tac[inline_call_site_name, pairTheory.SND]
QED

Theorem inline_call_site_original_label:
  MEM l (fn_labels
    (SND (inline_call_site (inline_prefix n)
      (return_block_label (inline_prefix n) k) fresh caller callee b idx))) /\
  ~isPREFIX "inl" l ==>
  MEM l (fn_labels caller)
Proof
  Cases_on `b < LENGTH caller.fn_blocks`
  >- (simp[inline_call_site_labels, MEM_MAP] >>
      rpt strip_tac >> gvs[return_block_label_def, inline_prefix_def]) >>
  simp[inline_call_site_def, oEL_THM]
QED

Theorem inline_one_site_original_label:
  inline_one_site caller callee site_id ist = SOME (caller',ist') /\
  MEM l (fn_labels caller') /\ ~isPREFIX "inl" l ==>
  MEM l (fn_labels caller)
Proof
  strip_tac >> drule inline_one_site_cases >>
  simp[Excl "isPREFIX", Excl "isPREFIX_def"] >> strip_tac >>
  gvs[fix_inline_phis_structure, Excl "isPREFIX", Excl "isPREFIX_def"] >>
  metis_tac[inline_call_site_original_label, pairTheory.SND]
QED

Theorem qualified_origin_input_ok:
  !ctx n fn. qualified_origin ctx n fn ==>
    inliner_shape_ok ctx /\ inliner_input_guard ctx
Proof
  ho_match_mp_tac qualified_origin_ind >> metis_tac[]
QED

Theorem qualified_origin_separation:
  !ctx n fn. qualified_origin ctx n fn ==>
    !other. MEM other (reachable_ctx ctx).ctx_functions /\ other.fn_name <> fn.fn_name ==>
      ~MEM other.fn_name (fn_labels fn)
Proof
  ho_match_mp_tac qualified_origin_strongind >> rpt conj_tac
  >- (rpt strip_tac >> fs[inliner_shape_ok_def] >> metis_tac[])
  >- metis_tac[]
  >> rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  drule inline_one_site_name >> strip_tac >>
  `inliner_input_guard ctx` by metis_tac[qualified_origin_input_ok] >>
  `~isPREFIX "inl" other.fn_name` by
    (fs[inliner_input_guard_def, EVERY_MEM] >> metis_tac[]) >>
  metis_tac[inline_one_site_original_label]
QED

(* Rewriting introduces only assignments and continuation jumps. Other
   surviving instructions are unchanged, in particular nested calls. *)
Theorem rewrite_inline_inst_survivor:
  !args outs ret inst pi ri.
    MEM ri (FST (rewrite_inline_inst args outs ret inst pi)) /\
    ri.inst_opcode <> ASSIGN /\ ri.inst_opcode <> JMP ==>
    ri = inst
Proof
  rpt gen_tac >>
  simp[rewrite_inline_inst_def, AllCaseEqs(), SF boolSimps.COND_elim_ss, MEM_MAPi] >>
  rpt strip_tac >> gvs[]
QED

Theorem rewrite_inline_inst_no_return:
  !args outs ret inst pi ri.
    MEM ri (FST (rewrite_inline_inst args outs ret inst pi)) ==>
    ri.inst_opcode <> RET /\ ri.inst_opcode <> RETFMP
Proof
  rpt gen_tac >>
  rpt strip_tac >>
  `ri = inst` by
    (irule rewrite_inline_inst_survivor >> simp[] >> metis_tac[]) >>
  gvs[rewrite_inline_inst_def, is_param_opcode_def, MEM_MAPi] >>
  gvs[instruction_component_equality]
QED

Theorem rewrite_inline_blocks_survivor:
  !bbs args outs ret pi bb' ri.
    MEM bb' (FST (rewrite_inline_blocks args outs ret bbs pi)) /\
    MEM ri bb'.bb_instructions /\
    ri.inst_opcode <> ASSIGN /\ ri.inst_opcode <> JMP ==>
    ?bb. MEM bb bbs /\ MEM ri bb.bb_instructions
Proof
  metis_tac[rewrite_inline_blocks_mem, rewrite_inline_inst_survivor]
QED

Theorem rewrite_inline_blocks_no_return:
  !bbs args outs ret pi bb' ri.
    MEM bb' (FST (rewrite_inline_blocks args outs ret bbs pi)) /\
    MEM ri bb'.bb_instructions ==>
    ri.inst_opcode <> RET /\ ri.inst_opcode <> RETFMP
Proof
  metis_tac[rewrite_inline_blocks_mem, rewrite_inline_inst_no_return]
QED

Theorem clone_instruction_call_signature:
  !inst p labels target args.
    inst.inst_operands = Label target::args /\ ~MEM target labels ==>
    (clone_instruction p labels inst).inst_operands =
      Label target::MAP (clone_operand p labels) args /\
    LENGTH (clone_instruction p labels inst).inst_outputs =
      LENGTH inst.inst_outputs /\
    (clone_instruction p labels inst).inst_opcode = inst.inst_opcode
Proof
  simp[clone_instruction_def, clone_operand_def]
QED

Theorem clone_instruction_return_arity:
  !inst p labels.
    (inst.inst_opcode = RET \/ inst.inst_opcode = RETFMP) ==>
    raw_return_user_arity (clone_instruction p labels inst) =
      raw_return_user_arity inst
Proof
  rpt strip_tac >>
  simp[clone_instruction_def, callLayoutDefsTheory.raw_return_user_arity_def,
       listTheory.NULL_EQ]
QED

Theorem inline_call_site_fields_origin:
  !caller callee p ret n b idx inst.
    MEM inst (fn_insts (SND (inline_call_site p ret n caller callee b idx))) ==>
    MEM inst (fn_insts caller) \/
    (inst.inst_opcode = JMP /\ inst.inst_outputs = [] /\
     ?l. inst.inst_operands = [Label l]) \/
    ?bb src ri.
      oEL b caller.fn_blocks = SOME bb /\
      rewrite_inline_blocks (rotate_invoke_ops (EL idx bb.bb_instructions).inst_operands)
        (EL idx bb.bb_instructions).inst_outputs ret
        (clone_function p callee).fn_blocks 0 = src /\
      MEM ri (fn_insts_blocks (FST src)) /\
      inline_inst_fields ri = inline_inst_fields inst
Proof
  rpt gen_tac >> Cases_on `oEL b caller.fn_blocks`
  >- simp[inline_call_site_def] >>
  drule inline_call_site_blocks >>
  disch_then (qspecl_then [`ret`, `p`, `n`, `idx`, `callee`] assume_tac) >>
  simp[fn_insts_def, fn_insts_blocks_flat, MEM_FLAT, MEM_MAP, PULL_EXISTS,
       MEM_APPEND] >>
  rpt strip_tac >> gvs[instruction_component_equality]
  >- (drule MEM_LUPDATE_E >> strip_tac >> gvs[] >>
      fs[oEL_THM] >> metis_tac[MEM_TAKE, EL_MEM])
  >- (fs[oEL_THM] >> metis_tac[MEM_DROP_IMP, EL_MEM]) >>
  disj2_tac >> disj2_tac >>
  rename1 `MEM out (SND (renumber_inline_blocks (SUC n) (FST raw)))` >>
  `MEM (inline_inst_fields inst)
       (MAP inline_inst_fields
         (fn_insts_blocks (SND (renumber_inline_blocks (SUC n) (FST raw)))))` by
    (simp[MEM_MAP, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  `MAP inline_inst_fields
       (fn_insts_blocks (SND (renumber_inline_blocks (SUC n) (FST raw)))) =
     MAP inline_inst_fields (fn_insts_blocks (FST raw))` by
    (irule inline_renumber_inst_projection >> simp[inline_inst_fields_def]) >>
  qpat_x_assum `MEM (inline_inst_fields _) (MAP _ _)` mp_tac >>
  asm_rewrite_tac [] >>
  simp[MEM_MAP, MEM_fn_insts_blocks_iff] >> metis_tac[]
QED

Theorem inline_call_site_return_origin:
  !caller callee p ret n b idx inst.
    MEM inst (fn_insts (SND (inline_call_site p ret n caller callee b idx))) /\
    (inst.inst_opcode = RET \/ inst.inst_opcode = RETFMP) ==>
    MEM inst (fn_insts caller)
Proof
  rpt strip_tac >> drule inline_call_site_fields_origin >> simp[] >>
  strip_tac >>
  fs[inline_inst_fields_def, MEM_fn_insts_blocks_iff] >>
  metis_tac[rewrite_inline_blocks_no_return]
QED

Theorem fix_inline_phis_nonphi_origin:
  !old new bb fn inst.
    MEM inst (fn_insts (fix_inline_phis old new bb fn)) /\
    inst.inst_opcode <> PHI ==>
    MEM inst (fn_insts fn)
Proof
  rpt gen_tac >>
  simp[fix_inline_phis_def, fn_insts_def,
       unitShapeDefsTheory.MEM_fn_insts_blocks_iff, MEM_MAP] >>
  rpt strip_tac >>
  gvs[SF boolSimps.COND_elim_ss, MEM_MAP, subst_label_inst_def,
      instruction_component_equality] >>
  metis_tac[instruction_component_equality]
QED

Theorem inline_one_site_nonphi_origin:
  inline_one_site caller callee site_id ist = SOME (caller',ist') /\
  MEM inst (fn_insts caller') /\ inst.inst_opcode <> PHI ==>
  ?b i. find_invoke_site callee.fn_name site_id caller.fn_blocks 0 = SOME (b,i) /\
    MEM inst (fn_insts (SND (inline_call_site
      (inline_prefix ist.is_inline_count)
      (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
      ist.is_next_inst_id caller callee b i)))
Proof
  strip_tac >> drule inline_one_site_cases >> simp[] >> strip_tac >>
  qexistsl [`b`, `i`] >> gvs[] >>
  metis_tac[fix_inline_phis_nonphi_origin]
QED

Theorem inline_one_site_return_origin:
  inline_one_site caller callee site_id ist = SOME (caller',ist') /\
  MEM inst (fn_insts caller') /\
  (inst.inst_opcode = RET \/ inst.inst_opcode = RETFMP) ==>
  MEM inst (fn_insts caller)
Proof
  rpt strip_tac >>
  `inst.inst_opcode <> PHI` by simp[] >>
  drule_all inline_one_site_nonphi_origin >> strip_tac >>
  metis_tac[inline_call_site_return_origin]
QED

Theorem qualified_origin_returns:
  !ctx n fn. qualified_origin ctx n fn ==>
    ?root. MEM root (reachable_ctx ctx).ctx_functions /\ root.fn_name = fn.fn_name /\
      !inst. MEM inst (fn_insts fn) /\
        (inst.inst_opcode = RET \/ inst.inst_opcode = RETFMP) ==>
        ?orig. MEM orig (fn_insts root) /\
          orig.inst_opcode = inst.inst_opcode /\
          raw_return_user_arity orig = raw_return_user_arity inst
Proof
  ho_match_mp_tac qualified_origin_ind >> rpt conj_tac
  >- (rpt strip_tac >> qexists_tac `fn` >> simp[] >> metis_tac[])
  >- metis_tac[]
  >> rpt gen_tac >> strip_tac >>
  drule inline_one_site_name >> strip_tac >>
  qexists_tac `root` >> simp[] >> rpt strip_tac >>
  metis_tac[inline_one_site_return_origin]
QED

Theorem qualified_origin_name_not_inline:
  !ctx n fn. qualified_origin ctx n fn ==>
    ~isPREFIX "inl" fn.fn_name
Proof
  rpt strip_tac >>
  drule qualified_origin_returns >> strip_tac >>
  drule qualified_origin_input_ok >> strip_tac >>
  fs[inliner_input_guard_def, EVERY_MEM, Excl "isPREFIX", Excl "isPREFIX_def"] >>
  metis_tac[]
QED

Theorem inline_call_site_invoke_origin:
  !caller callee p ret n b idx inst.
    MEM inst (fn_insts (SND (inline_call_site p ret n caller callee b idx))) /\
    inst.inst_opcode = INVOKE ==>
    ?orig. (MEM orig (fn_insts caller) \/
            MEM orig (fn_insts (clone_function p callee))) /\
           inline_inst_fields orig = inline_inst_fields inst
Proof
  rpt strip_tac >> drule inline_call_site_fields_origin >> simp[] >>
  strip_tac >- metis_tac[] >>
  fs[inline_inst_fields_def, MEM_fn_insts_blocks_iff, fn_insts_def] >>
  `ri.inst_opcode <> ASSIGN /\ ri.inst_opcode <> JMP` by simp[] >>
  metis_tac[rewrite_inline_blocks_survivor, MEM_fn_insts_blocks_iff]
QED

Theorem clone_function_inst_origin:
  !p fn inst.
    MEM inst (fn_insts (clone_function p fn)) ==>
    ?orig. MEM orig (fn_insts fn) /\
      inst = clone_instruction p (fn_labels fn) orig
Proof
  simp[clone_function_def, fn_insts_def,
       unitShapeDefsTheory.MEM_fn_insts_blocks_iff, MEM_MAP,
       clone_basic_block_def] >> rpt strip_tac >> gvs[MEM_MAP] >> metis_tac[]
QED

Theorem inline_one_site_invoke_origin:
  !caller callee site_id ist caller' ist' inst.
    inline_one_site caller callee site_id ist = SOME (caller',ist') /\
    MEM inst (fn_insts caller') /\ inst.inst_opcode = INVOKE ==>
    ?orig. (MEM orig (fn_insts caller) \/
      MEM orig (fn_insts (clone_function (inline_prefix ist.is_inline_count) callee))) /\
      orig.inst_opcode = INVOKE /\
      orig.inst_operands = inst.inst_operands /\
      orig.inst_outputs = inst.inst_outputs
Proof
  rpt strip_tac >>
  `inst.inst_opcode <> PHI` by simp[] >>
  drule_all inline_one_site_nonphi_origin >> strip_tac >>
  metis_tac[SRULE [inline_inst_fields_def] inline_call_site_invoke_origin]
QED

Theorem inliner_root_invoke_at:
  inliner_shape_ok_at shape ctx /\ MEM fn (reachable_ctx ctx).ctx_functions /\
  MEM inst (fn_insts fn) /\ inst.inst_opcode = INVOKE ==>
  ?callee args. MEM callee (reachable_ctx ctx).ctx_functions /\
    inst.inst_operands = Label callee.fn_name :: args
Proof
  Cases_on `shape` >>
  rw[inliner_shape_ok_at_def, inliner_shape_ok_def, o1_ctx_shape_def,
     o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  fs[o1_fn_shape_def, fn_invoke_ok_def, EVERY_MEM, ctx_fn_names_def, MEM_MAP] >>
  metis_tac[]
QED

Theorem inliner_root_invoke:
  inliner_shape_ok ctx /\ MEM fn (reachable_ctx ctx).ctx_functions /\
  MEM inst (fn_insts fn) /\ inst.inst_opcode = INVOKE ==>
  ?callee args. MEM callee (reachable_ctx ctx).ctx_functions /\
    inst.inst_operands = Label callee.fn_name :: args
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1] (Q.INST [`shape` |-> `ShapeO1`] inliner_root_invoke_at))
QED

(* Nonempty paths in the fixed original call graph. *)
Definition inliner_call_path_def:
  inliner_call_path ctx =
    TC (fn_directly_calls (reachable_ctx ctx))
End

Theorem inliner_call_path_rank:
  !ctx (rank : string -> num).
    (!caller callee.
      fn_directly_calls (reachable_ctx ctx) caller callee ==>
      rank callee < rank caller) ==>
    !caller callee. inliner_call_path ctx caller callee ==>
      rank callee < rank caller
Proof
  rpt gen_tac >> strip_tac >> rewrite_tac[inliner_call_path_def] >>
  ho_match_mp_tac relationTheory.TC_INDUCT >>
  metis_tac[arithmeticTheory.LESS_TRANS]
QED

Theorem inliner_reachable_call_path_at:
  inliner_shape_ok_at shape ctx /\ MEM fn (reachable_ctx ctx).ctx_functions /\
  MEM inst (fn_insts fn) /\ inst.inst_opcode = INVOKE /\
  inst.inst_operands = Label target::args ==>
  inliner_call_path ctx fn.fn_name target
Proof
  strip_tac >>
  `ctx_wf (reachable_ctx ctx)` by
    (Cases_on `shape` >> fs[inliner_shape_ok_at_def, inliner_shape_ok_def,
                                o1_ctx_shape_at_def, o1_ctx_shape_def]) >>
  metis_tac[inliner_call_path_def, relationTheory.TC_SUBSET, invoke_direct_call]
QED

Theorem inliner_reachable_call_path:
  inliner_shape_ok ctx /\ MEM fn (reachable_ctx ctx).ctx_functions /\
  MEM inst (fn_insts fn) /\ inst.inst_opcode = INVOKE /\
  inst.inst_operands = Label target::args ==>
  inliner_call_path ctx fn.fn_name target
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1] (Q.INST [`shape` |-> `ShapeO1`] inliner_reachable_call_path_at))
QED

Theorem inline_one_site_selected_call:
  inline_one_site caller callee site_id ist = SOME (caller',ist') ==>
  ?call args. MEM call (fn_insts caller) /\ call.inst_id = site_id /\
    call.inst_opcode = INVOKE /\ call.inst_operands = Label callee.fn_name::args
Proof
  strip_tac >> drule inline_one_site_cases >> strip_tac >>
  drule find_invoke_site_indices >>
  simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[EL_MEM]
QED

Theorem qualified_call_path_external[local]:
  qualified_origin ctx n fn /\ MEM root (reachable_ctx ctx).ctx_functions /\
  MEM orig (fn_insts root) /\ orig.inst_opcode = INVOKE /\
  orig.inst_operands = Label target::args /\ inliner_call_path ctx fn.fn_name target ==>
  ~MEM target (fn_labels fn)
Proof
  rpt strip_tac >>
  drule qualified_origin_input_ok >> strip_tac >>
  drule_all inliner_root_invoke >> strip_tac >> gvs[] >>
  `?rank : string -> num. !caller callee.
    fn_directly_calls (reachable_ctx ctx) caller callee ==>
    rank callee < rank caller` by (fs[inliner_shape_ok_def] >> metis_tac[]) >>
  `rank callee.fn_name < rank fn.fn_name` by metis_tac[inliner_call_path_rank] >>
  `callee.fn_name <> fn.fn_name` by (strip_tac >> gvs[]) >>
  metis_tac[qualified_origin_separation]
QED

Theorem qualified_origin_calls:
  !ctx n fn. qualified_origin ctx n fn ==>
    !inst. MEM inst (fn_insts fn) /\ inst.inst_opcode = INVOKE ==>
    ?target args root orig orig_args.
      inst.inst_operands = Label target::args /\
      MEM root (reachable_ctx ctx).ctx_functions /\ MEM orig (fn_insts root) /\
      orig.inst_opcode = INVOKE /\ orig.inst_operands = Label target::orig_args /\
      LENGTH orig.inst_outputs = LENGTH inst.inst_outputs /\
      inliner_call_path ctx fn.fn_name target
Proof
  ho_match_mp_tac qualified_origin_strongind >> rpt conj_tac
  >- (rpt strip_tac >> drule_all inliner_root_invoke >> strip_tac >>
      qexistsl [`callee.fn_name`, `args`, `fn`, `inst`, `args`] >> simp[] >>
      metis_tac[inliner_reachable_call_path])
  >- metis_tac[]
  >> rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  drule inline_one_site_name >> strip_tac >>
  drule_all inline_one_site_invoke_origin >> strip_tac
  >- (qpat_x_assum `!inst. MEM inst (fn_insts fn) /\ _ ==> _`
        (qspec_then `orig` mp_tac) >> simp[] >> strip_tac >>
      qexistsl [`target`, `args`, `root`, `orig'`, `orig_args`] >> gvs[])
  >> drule clone_function_inst_origin >> strip_tac >>
  `orig'.inst_opcode = INVOKE` by gvs[clone_instruction_def] >>
  qpat_x_assum `!inst. MEM inst (fn_insts fn') /\ _ ==> _`
    (qspec_then `orig'` mp_tac) >> simp[] >> strip_tac >>
  `~MEM target (fn_labels fn')` by
    (irule qualified_call_path_external >> metis_tac[]) >>
  qspecl_then [`orig'`, `inline_prefix ist.is_inline_count`, `fn_labels fn'`]
    mp_tac clone_instruction_call_signature >> simp[] >>
  strip_tac >>
  qexistsl [`target`, `MAP (clone_operand (inline_prefix ist.is_inline_count) (fn_labels fn')) args`,
            `root`, `orig''`, `orig_args`] >> simp[] >>
  reverse conj_tac
  >- (strip_tac >> drule inline_one_site_selected_call >> strip_tac >>
      qpat_x_assum `!inst. MEM inst (fn_insts fn) /\ _ ==> _`
        (qspec_then `call` mp_tac) >> simp[] >> strip_tac >>
      gvs[inliner_call_path_def] >>
      metis_tac[relationTheory.TC_TRANSITIVE, relationTheory.transitive_def]) >>
  gvs[]
QED

Theorem qualified_origin_call_target_external:
  !ctx n fn call target args.
    qualified_origin ctx n fn /\
    MEM call (fn_insts fn) /\ call.inst_opcode = INVOKE /\
    call.inst_operands = Label target::args ==>
    ~MEM target (fn_labels fn)
Proof
  rpt strip_tac >> drule_all qualified_origin_calls >> strip_tac >>
  gvs[] >> metis_tac[qualified_call_path_external]
QED

Theorem qualified_origin_call_return_arity:
  !ctx n caller m callee call args r.
    qualified_origin ctx n caller /\ qualified_origin ctx m callee /\
    MEM call (fn_insts caller) /\ call.inst_opcode = INVOKE /\
    call.inst_operands = Label callee.fn_name::args /\
    MEM r (fn_insts callee) /\ (r.inst_opcode = RET \/ r.inst_opcode = RETFMP) ==>
    raw_return_user_arity r = SOME (LENGTH call.inst_outputs)
Proof
  rpt strip_tac >>
  qspecl_then [`ctx`, `n`, `caller`] mp_tac qualified_origin_calls >>
  simp[] >> disch_then (qspec_then `call` mp_tac) >> simp[] >>
  strip_tac >> gvs[] >>
  qspecl_then [`ctx`, `m`, `callee`] mp_tac qualified_origin_returns >>
  simp[] >> strip_tac >>
  qpat_x_assum `!inst. MEM inst (fn_insts callee) /\ _ ==> _`
    (qspec_then `r` mp_tac) >> simp[] >> strip_tac >>
  `inliner_shape_ok ctx /\ inliner_input_guard ctx` by
    metis_tac[qualified_origin_input_ok] >>
  fs[inliner_shape_ok_def] >>
  `EVERY (\r. raw_return_user_arity r = SOME (LENGTH orig.inst_outputs))
     (fn_return_insts root')` by metis_tac[] >>
  gvs[EVERY_MEM, callLayoutDefsTheory.fn_return_insts_def,
      callLayoutDefsTheory.is_raw_return_opcode_def, fn_insts_def,
      venomWfPropsTheory.fn_insts_blocks_flat, MEM_FILTER] >>
  metis_tac[]
QED

Theorem inliner_input_phi_labels_closed:
  inliner_shape_ok ctx /\ MEM fn (reachable_ctx ctx).ctx_functions ==>
  inliner_phi_labels_closed fn
Proof
  simp[inliner_phi_labels_closed_def] >>
  strip_tac >> gvs[inliner_shape_ok_def, EVERY_MEM] >> metis_tac[]
QED

Theorem clone_function_phi_labels_closed:
  inliner_phi_labels_closed fn ==>
  inliner_phi_labels_closed (clone_function p fn)
Proof
  simp[inliner_phi_labels_closed_def, clone_function_labels] >>
  rpt strip_tac >> drule clone_function_inst_origin >> strip_tac >>
  gvs[clone_instruction_def, MEM_MAP] >>
  rename1 `MEM op orig.inst_operands` >>
  Cases_on `op` >> gvs[clone_operand_def] >>
  `MEM s (fn_labels fn)` by metis_tac[] >> gvs[] >>
  metis_tac[]
QED

Theorem fix_inline_phis_labels_closed:
  inliner_phi_labels_closed fn /\ MEM fresh (fn_labels fn) ==>
  inliner_phi_labels_closed (fix_inline_phis old fresh ret fn)
Proof
  simp[inliner_phi_labels_closed_def, fix_inline_phis_structure,
    fn_insts_def, unitShapeDefsTheory.MEM_fn_insts_blocks_iff] >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `MEM bb _` mp_tac >>
  simp[fix_inline_phis_def, MEM_MAP] >> strip_tac >>
  Cases_on `MEM bb'.bb_label (bb_succs ret)` >> gvs[]
  >- (gvs[MEM_MAP] >>
      rename1 `MEM orig bb'.bb_instructions` >>
      Cases_on `orig.inst_opcode = PHI` >> gvs[subst_label_inst_def] >>
      qpat_x_assum `MEM (Label l) _` mp_tac >> simp[MEM_MAP] >>
      strip_tac >> rename1 `MEM op orig.inst_operands` >>
      Cases_on `op` >> gvs[subst_label_op_def] >>
      Cases_on `s = old` >> gvs[] >> metis_tac[]) >>
  metis_tac[]
QED

Theorem inline_call_site_phi_labels_closed:
  inliner_phi_labels_closed caller /\ inliner_phi_labels_closed callee ==>
  inliner_phi_labels_closed (SND (inline_call_site p ret n caller callee b idx))
Proof
  strip_tac >>
  Cases_on `b < LENGTH caller.fn_blocks`
  >- (simp[inliner_phi_labels_closed_def, inline_call_site_labels] >>
      rpt strip_tac >> drule inline_call_site_fields_origin >> simp[] >>
      strip_tac >- metis_tac[inliner_phi_labels_closed_def] >>
      fs[inline_inst_fields_def, MEM_fn_insts_blocks_iff] >>
      `ri.inst_opcode <> ASSIGN /\ ri.inst_opcode <> JMP` by simp[] >>
      `MEM ri (fn_insts (clone_function p callee))` by
        (simp[fn_insts_def, MEM_fn_insts_blocks_iff] >>
         metis_tac[rewrite_inline_blocks_survivor]) >>
      `MEM l (fn_labels (clone_function p callee))` by
        metis_tac[clone_function_phi_labels_closed, inliner_phi_labels_closed_def] >>
      fs[clone_function_labels]) >>
  simp[inline_call_site_def, oEL_THM]
QED

Theorem inline_one_site_phi_labels_closed:
  !caller callee site_id ist caller' ist'.
  inliner_phi_labels_closed caller /\ inliner_phi_labels_closed callee /\
  inline_one_site caller callee site_id ist = SOME (caller',ist') ==>
  inliner_phi_labels_closed caller'
Proof
  rpt strip_tac >> drule inline_one_site_cases >> simp[] >> strip_tac >>
  gvs[]
  >- metis_tac[inline_call_site_phi_labels_closed, pairTheory.SND] >>
  irule fix_inline_phis_labels_closed >> conj_tac
  >- metis_tac[inline_call_site_phi_labels_closed, pairTheory.SND] >>
  drule lookup_block_MEM >> drule lookup_block_label >>
  simp[fn_labels_def, MEM_MAP] >> metis_tac[]
QED

Theorem qualified_origin_phi_labels_closed:
  !ctx n fn. qualified_origin ctx n fn ==> inliner_phi_labels_closed fn
Proof
  ho_match_mp_tac qualified_origin_ind >> rpt conj_tac >>
  metis_tac[inliner_input_phi_labels_closed, inline_one_site_phi_labels_closed]
QED

Theorem inliner_root_invoke_at:
  inliner_shape_ok_at shape ctx /\ MEM fn (reachable_ctx ctx).ctx_functions /\
  MEM inst (fn_insts fn) /\ inst.inst_opcode = INVOKE ==>
  ?callee args. MEM callee (reachable_ctx ctx).ctx_functions /\
    inst.inst_operands = Label callee.fn_name :: args
Proof
  Cases_on `shape` >>
  rw[inliner_shape_ok_at_def, inliner_shape_ok_def, o1_ctx_shape_def,
     o1_ctx_shape_at_def, EVERY_MEM] >>
  first_x_assum (drule_then strip_assume_tac) >>
  fs[o1_fn_shape_at_def, o1_fn_shape_def, fn_invoke_ok_def, EVERY_MEM, ctx_fn_names_def, MEM_MAP] >>
  metis_tac[]
QED

Theorem inliner_shape_ctx_wf_at:
  inliner_shape_ok_at shape C ==> ctx_wf C
Proof
  Cases_on `shape`
  >- simp[inliner_shape_ctx_wf] >>
  simp[inliner_shape_ok_at_def, o1_ctx_shape_at_def, ctx_wf_def,
       ctx_distinct_fn_names_def, ctx_has_entry_def, ctx_fn_names_def,
       reachable_ctx_def, MEM_MAP, MEM_FILTER, PULL_EXISTS] >>
  metis_tac[]
QED
