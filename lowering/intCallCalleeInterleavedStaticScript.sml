Theory intCallCalleeInterleavedStatic
Ancestors
  intCallPrologueStages intCallPrologueBindings entryInternalPrologueAppend
  loweringShapeRules abiBufferAllocationCode fragExec venomExecSemantics
  context compileEnv loweringStateRelDefs venomInst moduleLowering emitHelper
  intCallPrologueShape emitHelperProps list rich_list finite_map venomState
  exprLoweringProps
Libs
  monadsyntax

Triviality fixed_stage_shape:
  (if reserve then
     do ar <- compile_fixed_region_with_id ilen;
        return (SOME (SND ar).buf_operand) od
   else return NONE) st = (imm,st') ==>
  st'.cs_blocks = st.cs_blocks /\ st'.cs_current_bb = st.cs_current_bb /\
  st.cs_next_var <= st'.cs_next_var /\
  (!p. imm = SOME (Var p) ==> not_fresh_at st' p) /\
  ?code. st'.cs_current_insts = st.cs_current_insts ++ code /\
         EVERY (\i. i.inst_opcode = ASSIGN) code
Proof
  Cases_on `reserve` >>
  simp[compile_fixed_region_with_id_def, comp_return_def, comp_bind_def,
       comp_ignore_bind_def, fresh_id_def, fresh_var_def, emit_def] >>
  strip_tac >> gvs[not_fresh_at_def, ASCIInumbersTheory.toString_inj] >>
  metis_tac[mk_inst_def]
QED

Triviality retbuf_stage_shape:
  (if has_rb then
      do p <- emit_op PARAM [Lit 0w]; return (SOME p) od
   else return NONE) st = (rb,st') ==>
  st'.cs_blocks = st.cs_blocks /\ st'.cs_current_bb = st.cs_current_bb /\
  st.cs_next_var <= st'.cs_next_var /\
  (!p. rb = SOME (Var p) ==> not_fresh_at st' p) /\
  (~has_rb ==> rb = NONE) /\
  ?code. st'.cs_current_insts = st.cs_current_insts ++ code /\
         EVERY (\i. i.inst_opcode = PARAM) code
Proof
  Cases_on `has_rb` >> simp[emit_op_eq, comp_bind_def, comp_return_def] >>
  strip_tac >> gvs[not_fresh_at_def, ASCIInumbersTheory.toString_inj] >>
  metis_tac[mk_inst_def]
QED

Theorem internal_function_entry_opcodes:
  compile_internal_function_entry ce params has_rb ctor ilen rt entry =
    ((ce2,pc,imm),after) ==>
  after.cs_blocks = entry.cs_blocks /\ after.cs_current_bb = entry.cs_current_bb /\
  ?code. after.cs_current_insts = entry.cs_current_insts ++ code /\ code <> [] /\
    EVERY (\i. MEM i.inst_opcode [ASSIGN; PARAM; ALLOCA; MSTORE; RETPC_PARAM]) code
Proof
  strip_tac >> drule_then strip_assume_tac compile_internal_function_entry_stages >>
  `after.cs_blocks = pc_end.cs_blocks /\ after.cs_current_bb = pc_end.cs_current_bb /\
   ?suffix. after.cs_current_insts = pc_end.cs_current_insts ++ suffix /\
            EVERY (\i. i.inst_opcode = ALLOCA) suffix` by
    (qpat_x_assum `_ pc_end = ((),after)` mp_tac >>
     Cases_on `rt`
     >- (simp[comp_return_def] >> strip_tac >> qexists_tac `[]` >> simp[]) >>
     reverse (Cases_on `ce.ce_returns_count > 0`)
     >- (simp[comp_return_def] >> strip_tac >> qexists_tac `[]` >> simp[]) >>
     simp[comp_return_def, comp_ignore_bind_def, comp_bind_def] >>
     pairarg_tac >> simp[] >> strip_tac >> gvs[] >>
     drule_then strip_assume_tac compile_alloc_buffer_code >>
     fs[same_blocks_def, mk_inst_def]) >>
  drule_then strip_assume_tac fixed_stage_shape >>
  drule_then strip_assume_tac retbuf_stage_shape >>
  drule_then strip_assume_tac compile_internal_prologue_args_shape >>
  drule_then strip_assume_tac emit_op_facts >>
  gvs[] >> simp[GSYM APPEND_ASSOC, EVERY_APPEND, mk_inst_def] >>
  fs[EVERY_MEM] >> metis_tac[]
QED

Triviality open_from_append:
  after.cs_current_insts = entry.cs_current_insts ++ code /\ code <> [] /\
  EVERY (\i. MEM i.inst_opcode [ASSIGN; PARAM; ALLOCA; MSTORE; RETPC_PARAM]) code ==>
  ~block_is_terminated after
Proof
  strip_tac >> `after.cs_current_insts <> []` by simp[] >>
  `LAST after.cs_current_insts = LAST code` by simp[LAST_APPEND_NOT_NIL] >>
  `MEM (LAST code) code` by simp[MEM_LAST_NOT_NIL] >>
  `MEM (LAST code).inst_opcode [ASSIGN; PARAM; ALLOCA; MSTORE; RETPC_PARAM]` by
    fs[EVERY_MEM] >>
  qpat_x_assum `after.cs_current_insts = _` kall_tac >>
  Cases_on `after.cs_current_insts` >> gvs[block_is_terminated_def, is_terminator_def]
QED

Theorem intcall_callee_interleaved_entry_shape:
  compile_internal_function_entry ce params has_rb ctor ilen rt entry =
    ((ce2,pc,imm),after) ==>
  same_blocks entry after /\ cs_extends entry after /\
  after.cs_current_bb = entry.cs_current_bb /\
  after.cs_current_insts = entry.cs_current_insts ++ emitted_insts entry after /\
  emitted_insts entry after <> [] /\ (HD (emitted_insts entry after)).inst_opcode <> PHI /\
  ~block_is_terminated after
Proof
  strip_tac >> drule_then strip_assume_tac internal_function_entry_opcodes >>
  `~block_is_terminated after` by (irule open_from_append >> metis_tac[]) >>
  `cs_extends entry after` by
    (irule cs_extends_same_block >> simp[rich_listTheory.IS_PREFIX_APPEND] >> metis_tac[]) >>
  simp[same_blocks_def, emitted_insts_def, rich_listTheory.DROP_LENGTH_APPEND] >>
  Cases_on `code` >> gvs[]
QED

Theorem intcall_callee_interleaved_entered:
  compile_internal_function_entry ce params has_rb ctor ilen rt entry =
    ((ce2,pc,imm),after) /\ fn_has_code entry after callee /\
  entry.cs_current_insts = [] /\ setup.vs_current_bb = entry.cs_current_bb /\
  setup.vs_inst_idx = 0 /\
  lookup_block setup.vs_current_bb callee.fn_blocks = SOME first /\
  eval_phis setup first.bb_instructions = OK phi_state /\
  entered = phi_state with vs_inst_idx := phi_prefix_length first.bb_instructions ==>
  entered = setup /\ entered.vs_inst_idx = LENGTH entry.cs_current_insts /\
  lookup_block entered.vs_current_bb callee.fn_blocks = SOME first /\
  isPREFIX (emitted_insts entry after) (DROP entered.vs_inst_idx first.bb_instructions)
Proof
  strip_tac >> drule_then strip_assume_tac intcall_callee_interleaved_entry_shape >>
  `isPREFIX (emitted_insts entry after) first.bb_instructions` by
    (qpat_x_assum `fn_has_code _ _ _` (strip_assume_tac o REWRITE_RULE [fn_has_code_def]) >>
     rename1 `lookup_block after.cs_current_bb callee.fn_blocks = SOME b` >>
     `b = first` by metis_tac[optionTheory.SOME_11] >> gvs[]) >>
  qpat_x_assum `isPREFIX _ first.bb_instructions`
    (strip_assume_tac o REWRITE_RULE [IS_PREFIX_APPEND]) >>
  Cases_on `emitted_insts entry after` >>
  gvs[eval_phis_def, phi_prefix_length_def, venom_state_component_equality]
QED

(* Pending MemLocs need not be reserved yet. Every existing Var pointer,
   however, is already below the cursor and distinct from other local pointers.
   Keep the predicate folded until a proof uses its fields. *)
Overload entry_pointer_bindings[local] =
  ``\ce st. marker$unint (
    !n p sz. FLOOKUP ce.ce_vars n = SOME (PtrVar (Var p) sz) ==>
      not_fresh_at st p /\
      (!m sz'. FLOOKUP ce.ce_vars m = SOME (PtrVar (Var p) sz') ==> m = n))``

Triviality entry_pointer_bindings_mono:
  entry_pointer_bindings ce st /\ st.cs_next_var <= st'.cs_next_var ==>
  entry_pointer_bindings ce st'
Proof
  simp[markerTheory.unint_def] >> metis_tac[loweringShapeDefsTheory.not_fresh_at_mono]
QED

Triviality entry_pointer_bindings_update:
  entry_pointer_bindings ce st /\ st.cs_next_var <= st'.cs_next_var /\
  ~not_fresh_at st new /\ not_fresh_at st' new ==>
  entry_pointer_bindings (ce with ce_vars := ce.ce_vars |+ (name,PtrVar (Var new) len)) st'
Proof
  rw[markerTheory.unint_def, FLOOKUP_UPDATE, AllCaseEqs()] >>
  metis_tac[loweringShapeDefsTheory.not_fresh_at_mono]
QED

Triviality entry_pointer_bindings_generated:
  entry_pointer_bindings ce st /\ st.cs_next_var <= i /\ i < st'.cs_next_var ==>
  entry_pointer_bindings
    (ce with ce_vars updated_by (\vars. vars |+ (name,PtrVar (Var (STRING #"%" (toString i))) len))) st'
Proof
  strip_tac >>
  `((ce with ce_vars updated_by (\vars. vars |+ (name,PtrVar (Var (STRING #"%" (toString i))) len))) =
     (ce with ce_vars := ce.ce_vars |+ (name,PtrVar (Var (STRING #"%" (toString i))) len)))` by
    simp[compile_env_component_equality] >>
  asm_rewrite_tac[] >>
  mp_tac (Q.INST [`new` |-> `STRING #"%" (toString (i:num))`] entry_pointer_bindings_update) >>
  impl_tac >-
    (conj_tac >- first_assum ACCEPT_TAC >>
     simp[not_fresh_at_def, ASCIInumbersTheory.toString_inj] >> decide_tac) >>
  disch_then ACCEPT_TAC
QED

Triviality entry_prologue_args_reserved:
  !params ce idx st pr st'.
    compile_internal_prologue_args ce params idx st = (pr,st') ==>
    entry_pointer_bindings ce st /\
    (!n off sz. FLOOKUP ce.ce_vars n = SOME (MemLoc off sz) ==> MEM n (MAP FST params)) ==>
    entry_pointer_bindings (FST pr) st' /\
    (!n off sz. FLOOKUP (FST pr).ce_vars n <> SOME (MemLoc off sz))
Proof
  Induct >- simp[compile_internal_prologue_args_def, comp_return_def] >>
  PairCases >> rpt gen_tac >>
  simp[compile_internal_prologue_args_def, emit_op_eq, comp_bind_def] >>
  Cases_on `h1` >> Cases_on `FLOOKUP ce.ce_vars h0` >>
  TRY (Cases_on `x:var_location`) >>
  simp[materialize_internal_params_def, emit_op_eq, emit_void_def, comp_bind_def,
       comp_ignore_bind_def, comp_return_def, fresh_id_def, emit_def] >>
  strip_tac >> strip_tac >> first_x_assum (drule_then irule) >>
  (conj_tac
   >- (map_every qx_gen_tac [`nm`,`off`,`sz`] >> Cases_on `nm = h0` >>
       gvs[FLOOKUP_UPDATE] >> metis_tac[]) >>
   FIRST [irule entry_pointer_bindings_generated >> conj_tac >>
          TRY (qexists_tac `st`) >> simp[],
          irule entry_pointer_bindings_mono >> qexists_tac `st` >> simp[]])
QED

(* Only counter dominance is needed to move reservations to the runtime cut.
   A RETPC endpoint cannot also be the output of a scratch ALLOCA. *)
Triviality entry_cut_var_bound:
  emit_op RETPC_PARAM ops args_end = (pc,pc_end) /\
  (case rt of
     SOME ty => if ce.ce_returns_count > 0 then
                  do compile_alloc_buffer (type_memory_bytes ce ty); return () od
                else return ()
   | NONE => return ()) pc_end = ((),after) /\
  (after = pre \/ ?n b. compile_alloc_buffer n pre = (b,after)) ==>
  pc_end.cs_next_var <= pre.cs_next_var /\ pre.cs_next_var <= after.cs_next_var
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `after = pc_end`
  >- (qpat_x_assum `_ \/ ?n b. compile_alloc_buffer n pre = _` strip_assume_tac
      >- gvs[] >>
      gvs[] >> drule_then strip_assume_tac compile_alloc_buffer_code >>
      drule_then strip_assume_tac emit_op_facts >>
      fs[mk_inst_def, LAST_APPEND_NOT_NIL] >> gvs[]) >>
  `after.cs_next_var = pc_end.cs_next_var + 1` by
    (qpat_x_assum `_ pc_end = ((),after)` mp_tac >>
     Cases_on `rt` >- simp[comp_return_def] >>
     Cases_on `ce.ce_returns_count > 0` >>
     simp[comp_return_def, comp_ignore_bind_def, comp_bind_def] >>
     pairarg_tac >> simp[] >> strip_tac >> gvs[] >>
     drule_then (assume_tac o cj 7) compile_alloc_buffer_code >> simp[]) >>
  qpat_x_assum `_ \/ ?n b. compile_alloc_buffer n pre = _` strip_assume_tac
  >- (gvs[] >> decide_tac) >>
  drule_then (assume_tac o cj 7) compile_alloc_buffer_code >> decide_tac
QED

Theorem intcall_callee_interleaved_env_frame:
  compile_internal_function_entry ce params has_rb ctor ilen rt entry =
    ((ce2,pc,imm),after) ==>
  ce2 = ce with <|ce_vars := ce2.ce_vars;
                  ce_return_buf := ce2.ce_return_buf; ce_return_pc := ce2.ce_return_pc|> /\
  ce2.ce_modules = ce.ce_modules /\ ce2.ce_module_vars = ce.ce_module_vars /\
  ce2.ce_module = ce.ce_module /\ ce2.ce_is_ctor = ce.ce_is_ctor /\
  ce2.ce_module_var_type = ce.ce_module_var_type /\
  ce2.ce_returns_count = ce.ce_returns_count /\ ce2.ce_func_return_type = ce.ce_func_return_type /\
  ce2.ce_var_type = ce.ce_var_type /\ ce2.ce_struct_fields = ce.ce_struct_fields /\
  ce2.ce_is_external = ce.ce_is_external /\ ce2.ce_nonreentrant = ce.ce_nonreentrant /\
  ce2.ce_imm_alloca = ce.ce_imm_alloca /\ ce2.ce_return_pc = SOME (PtrVar pc 0) /\
  (~has_rb ==> ce2.ce_return_buf = ce.ce_return_buf) /\
  (!n. ~MEM n (MAP FST params) ==> FLOOKUP ce2.ce_vars n = FLOOKUP ce.ce_vars n) /\
  (!n loc. FLOOKUP ce.ce_vars n = SOME loc ==>
     FLOOKUP ce2.ce_vars n = SOME loc \/ ?p sz. FLOOKUP ce2.ce_vars n = SOME (PtrVar (Var p) sz))
Proof
  strip_tac >> drule_then strip_assume_tac compile_internal_function_entry_stages >>
  drule_then strip_assume_tac internal_prologue_args_bindings >>
  drule_then assume_tac internal_prologue_args_bound >>
  drule_then strip_assume_tac (cj 6 compile_internal_prologue_args_shape) >>
  drule_then (assume_tac o cj 5) retbuf_stage_shape >>
  gvs[compile_env_component_equality] >> metis_tac[]
QED

Triviality retbuf_stage_pointer:
  (!loc. ce.ce_return_buf = SOME loc ==> ?off len. loc = MemLoc off len) /\
  (case (rb,ce.ce_return_buf) of
      (SOME p,SOME (MemLoc off sz)) => SOME (PtrVar p sz)
    | _ => ce.ce_return_buf) = SOME (PtrVar (Var x) sz) ==>
  rb = SOME (Var x)
Proof
  Cases_on `rb` >> Cases_on `ce.ce_return_buf` >> simp[] >> rpt strip_tac >> gvs[]
QED

(* Coverage is separate from the linked initial layout: every pending
   memory local must have a PARAM.  The selected package has only formals. *)
Theorem intcall_callee_interleaved_body_layout:
  compile_internal_function_entry ce params has_rb ctor ilen rt entry =
    ((ce2,pc,imm),after) /\
  (!n p sz. FLOOKUP ce.ce_vars n <> SOME (PtrVar p sz)) /\
  ce.ce_imm_alloca = NONE /\
  (!loc. ce.ce_return_buf = SOME loc ==> ?off sz. loc = MemLoc off sz) /\
  (!loc. ce.ce_return_pc = SOME loc ==> ?off sz. loc = MemLoc off sz) /\
  (!n off sz. FLOOKUP ce.ce_vars n = SOME (MemLoc off sz) ==> MEM n (MAP FST params)) /\
  cs_extends entry pre /\ cs_extends pre after /\
  (after = pre \/ ?n b. compile_alloc_buffer n pre = (b,after)) ==>
  local_ptrs_reserved (ce2 with <|ce_imm_alloca := imm; ce_alloca_locals := T|>) pre /\
  (!n q sz. FLOOKUP ce2.ce_vars n = SOME (PtrVar (Var q) sz) ==> not_fresh_at pre q) /\
  (!q. imm = SOME (Var q) ==> not_fresh_at pre q) /\
  (!q sz. ce2.ce_return_buf = SOME (PtrVar (Var q) sz) ==> not_fresh_at pre q) /\
  (!q sz. ce2.ce_return_pc = SOME (PtrVar (Var q) sz) ==> not_fresh_at pre q) /\
  pre.cs_next_var <= after.cs_next_var /\
  (~has_rb ==> ce2.ce_return_buf = ce.ce_return_buf /\
    (!loc. ce2.ce_return_buf = SOME loc ==> ?off sz. loc = MemLoc off sz))
Proof
  disch_then (MAP_EVERY ASSUME_TAC o CONJUNCTS) >>
  drule_then strip_assume_tac compile_internal_function_entry_stages >>
  `pc_end.cs_next_var <= pre.cs_next_var /\ pre.cs_next_var <= after.cs_next_var` by
    (drule_all entry_cut_var_bound >> simp[]) >>
  drule_then strip_assume_tac fixed_stage_shape >>
  drule_then strip_assume_tac retbuf_stage_shape >>
  drule_then assume_tac (cj 3 compile_internal_prologue_args_shape) >>
  drule_then strip_assume_tac emit_op_facts >>
  `entry_pointer_bindings ce rb_end` by simp[markerTheory.unint_def] >>
  drule_then (drule_all_then strip_assume_tac) entry_prologue_args_reserved >>
  `args_end.cs_next_var <= pre.cs_next_var /\ rb_end.cs_next_var <= pre.cs_next_var` by decide_tac >>
  `!q. imm = SOME (Var q) ==> not_fresh_at rb_end q` by
    metis_tac[loweringShapeDefsTheory.not_fresh_at_mono] >>
  `!n q sz. imm = SOME (Var q) ==> FLOOKUP (FST pr).ce_vars n <> SOME (PtrVar (Var q) sz)` by
    (drule_then assume_tac internal_prologue_args_old_ptr >> metis_tac[]) >>
  `entry_pointer_bindings (FST pr) pre` by metis_tac[entry_pointer_bindings_mono] >>
  `!q sz. ce2.ce_return_buf = SOME (PtrVar (Var q) sz) ==> not_fresh_at pre q` by
    (rpt strip_tac >> `rb = SOME (Var q)` by
       (irule retbuf_stage_pointer >> map_every qexists_tac [`ce`,`sz`] >>
        conj_tac >- first_assum ACCEPT_TAC >>
        qpat_x_assum `ce2.ce_return_buf = _` mp_tac >>
        qpat_assum `ce2 = _` (fn th => simp[th])) >>
     metis_tac[loweringShapeDefsTheory.not_fresh_at_mono]) >>
  `!q. imm = SOME (Var q) ==> not_fresh_at pre q` by
    metis_tac[loweringShapeDefsTheory.not_fresh_at_mono] >>
  `!q sz. ce2.ce_return_pc = SOME (PtrVar (Var q) sz) ==> not_fresh_at pre q` by
    (qpat_assum `ce2 = _` (fn th => simp[th]) >>
     metis_tac[loweringShapeDefsTheory.not_fresh_at_mono]) >>
  `~has_rb ==> ce2.ce_return_buf = ce.ce_return_buf` by
    (disch_tac >> `rb = NONE` by simp[] >> qpat_assum `ce2 = _` (fn th => simp[th])) >>
  `ce2.ce_vars = (FST pr).ce_vars` by (qpat_assum `ce2 = _` (fn th => simp[th])) >>
  qpat_x_assum `ce2 = _` kall_tac >>
  qpat_assum `entry_pointer_bindings (FST pr) pre`
    (assume_tac o REWRITE_RULE [markerTheory.unint_def]) >>
  simp[local_ptrs_reserved_def] >>
  metis_tac[]
QED
