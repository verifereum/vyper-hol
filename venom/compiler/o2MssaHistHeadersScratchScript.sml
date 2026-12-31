(* Scratch, statements only: the MakeSSA history bundle restated from the
   input context C to the pre-sort context C0, its next rule, and the
   parameter layout from C to C0.  The history conclusions are the landed
   bundle's own terms with C0 for C'.  Every Theorem is admitted. *)
Theory o2MssaHistHeadersScratch
Ancestors
  o2RunStagesScratch o1ContractMakeSsaPresortDefs paramLayout
  makeSsaCurrentLockstep o1FrameLockstep o2FnRowCheck o2PassContract
  contextCodegenRel venomWf venomInst venomState list
  o2StretchParamLayout makeSsaPresortLockstep makeSsaPresortBlockShape
  makeSsaOrder callLayoutDefs o1PassContract
  venomExecSemantics rich_list

val (_, landed_steps) = dest_imp (concl make_ssa_hist_thread_steps);
val presort_steps =
  subst [``C':venom_context`` |-> ``C0:venom_context``] landed_steps;
val (cert, presort_body) = dest_exists presort_steps;
(* The body's conjuncts: certified lockstep, certificate, lockstep form,
   entry, next, block, call, return. *)
val presort_conjs = strip_conj presort_body;
val cert_conjs = list_mk_conj (List.take (presort_conjs, 2));
val presort_next = List.nth (presort_conjs, 4);

Theorem make_ssa_presort_param_layout:
  o1_ctx_shape_at ShapeO2 C /\ EVERY param_layout_ok C.ctx_functions /\
  LIST_REL make_ssa_presort_run C.ctx_functions C0.ctx_functions ==>
  EVERY param_layout_ok C0.ctx_functions
Proof
  strip_tac >> simp[EVERY_MEM] >> rpt strip_tac >>
  drule_all LIST_REL_MEM_IMP_R >> strip_tac >>
  rename1 `make_ssa_presort_run f g` >>
  `wf_function f /\ first_block_no_preds f /\ first_block_no_phi f` by
    fs[o1_ctx_shape_at_def, EVERY_MEM, o1_fn_shape_at_def] >>
  `param_layout_ok f` by fs[EVERY_MEM] >>
  fs[make_ssa_presort_run_def] >>
  `param_layout_ok (ordered_fn g)` by metis_tac[make_ssa_current_fn_param_layout] >>
  `fn_entry_label g = fn_entry_label f /\ first_block_no_phi g` by
    (irule make_ssa_presort_entry_shape >> simp[] >> metis_tac[]) >>
  Cases_on `f.fn_blocks` >> Cases_on `g.fn_blocks` >>
  gvs[param_layout_ok_def, first_block_no_phi_def, fn_entry_label_def, entry_block_def,
      EVERY_MAP, no_param_insts_def, make_ssa_order_block_every_inst] >>
  rename1 `f.fn_blocks = b::bs` >> rename1 `g.fn_blocks = c::cs` >>
  `bb_well_formed c` by fs[wf_function_def, EVERY_MEM] >>
  drule_all make_ssa_order_block_phi_free >> strip_tac >>
  `FILTER (\i. is_param_opcode i.inst_opcode) (make_ssa_order_block c).bb_instructions =
   FILTER (\i. is_param_opcode i.inst_opcode) c.bb_instructions` by
    simp[FILTER_APPEND_DISTRIB, FILTER_FILTER] >>
  asm_rewrite_tac [] >>
  `lookup_block b.bb_label f.fn_blocks = SOME b` by simp[lookup_block_def, FIND_thm] >>
  drule_all make_ssa_presort_block_shape >> strip_tac >>
  `bb' = c` by
    (qpat_x_assum `lookup_block b.bb_label g.fn_blocks = SOME bb'` mp_tac >>
     simp[lookup_block_def, FIND_thm]) >>
  qpat_x_assum `bb' = c` SUBST_ALL_TAC >>
  simp[] >>
  `phi_prefix_length b.bb_instructions = 0 /\ phi_prefix_length c.bb_instructions = 0` by
    (Cases_on `b.bb_instructions` >> Cases_on `c.bb_instructions` >>
     gvs[phi_prefix_length_def]) >>
  fs[] >>
  qabbrev_tac `d = LENGTH c.bb_instructions - LENGTH b.bb_instructions` >>
  `EVERY (\i. i.inst_opcode <> INVOKE /\ i.inst_opcode <> DALLOCA)
     (TAKE d c.bb_instructions)` by
    (simp[EVERY_EL] >> gen_tac >> strip_tac >>
     `n < d` by (fs[LENGTH_TAKE_EQ] >> decide_tac) >>
     qpat_assum `!j. j < d ==> _`
       (qspec_then `n` (fn th => strip_assume_tac (MP th (ASSUME ``n < d``)))) >>
     simp[EL_TAKE]) >>
  `LENGTH c.bb_instructions - d = LENGTH b.bb_instructions` by
    simp[Abbr `d`] >>
  `MAP (\i. i.inst_opcode) (DROP d c.bb_instructions) =
   MAP (\i. i.inst_opcode) b.bb_instructions` by
    (simp[LIST_EQ_REWRITE, EL_MAP, LENGTH_DROP, EL_DROP] >>
     rpt strip_tac >>
     qpat_assum `!k. k < LENGTH b.bb_instructions ==> _`
       (qspec_then `x` (fn th => strip_assume_tac
         (MP th (ASSUME ``x < LENGTH b.bb_instructions``)))) >>
     ONCE_REWRITE_TAC[arithmeticTheory.ADD_COMM] >> first_assum ACCEPT_TAC) >>
  `!xs:instruction list. MAP (\i. i.inst_opcode)
     (dropWhile (\i. i.inst_opcode <> INVOKE /\ i.inst_opcode <> DALLOCA) xs) =
    dropWhile (\op. op <> INVOKE /\ op <> DALLOCA) (MAP (\i. i.inst_opcode) xs)` by
    (Induct >> simp[dropWhile_def] >> rw[]) >>
  `MAP (\i. i.inst_opcode)
     (dropWhile (\i. i.inst_opcode <> INVOKE /\ i.inst_opcode <> DALLOCA)
       (DROP d c.bb_instructions)) =
   MAP (\i. i.inst_opcode)
     (dropWhile (\i. i.inst_opcode <> INVOKE /\ i.inst_opcode <> DALLOCA)
       b.bb_instructions)` by simp[] >>
  `EVERY (\i. ~is_param_opcode i.inst_opcode)
    (dropWhile (\i. i.inst_opcode <> INVOKE /\ i.inst_opcode <> DALLOCA)
      (DROP d c.bb_instructions))` by
    (qpat_x_assum `MAP _ (dropWhile _ (DROP _ _)) = MAP _ _`
       (mp_tac o Q.AP_TERM `EVERY (\op. ~is_param_opcode op)`) >>
     simp[EVERY_MAP]) >>
  qspecl_then [`(\i:instruction. i.inst_opcode <> INVOKE /\ i.inst_opcode <> DALLOCA)`,
    `TAKE d c.bb_instructions`, `DROP d c.bb_instructions`]
    mp_tac dropWhile_APPEND_EVERY >> simp[]
QED

Theorem make_ssa_presort_hist_thread_steps:
  MEM j [1; 9] /\ o1_ctx_shape_at ShapeO2 C /\
  EVERY (o2_fn_row_djmp_inv j) C.ctx_functions /\
  EVERY param_layout_ok C.ctx_functions /\
  C0.ctx_entry = C.ctx_entry /\
  LIST_REL make_ssa_presort_run C.ctx_functions C0.ctx_functions /\
  dead_wf D /\ o1_run_state_ok vs /\ src_inv_of F o2_ptr_ok D C vs /\
  ctx_invoke_param_arity_ok C ==>
  ^presort_steps
Proof
  cheat
QED

val (presort_premises, _) = dest_imp (concl make_ssa_presort_hist_thread_steps);

(* The next rule for any certificate of the bundle's form; its paired and
   unpaired arms are the two cases of the threaded pair. *)
Theorem make_ssa_presort_hist_thread_next:
  ^presort_premises /\ ^cert_conjs ==> ^presort_next
Proof
  cheat
QED

fun instance name th tm =
  if aconv (concl th) tm then
    print ("INSTANCE " ^ name ^ "\n" ^ term_to_string (concl th) ^ "\n")
  else raise mk_HOL_ERR "o2MssaHistHeadersScratch" name "not the bundle's term";

val () = instance "make_ssa_presort_hist_thread_steps"
  make_ssa_presort_hist_thread_steps (mk_imp (presort_premises, presort_steps));
val () = instance "make_ssa_presort_hist_thread_next"
  make_ssa_presort_hist_thread_next
  (mk_imp (mk_conj (presort_premises, cert_conjs), presort_next));
