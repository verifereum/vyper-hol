(* Trial (Q4): the certificate's cut row produced from the generated code.
   From the boundary invariant at the cut, walk the block's post-DFT run
   with the existing per-instruction simulation; at every create up to the
   faulting one read off: the program holds the executed plan, the create's
   initcode window misses every spill region, and the stack row is exact
   against the pre-DFT state once late variables are relaxed to the dead
   marker. *)
Theory createAbortCertTrialProducer
Ancestors
  fnStaticAbortBodyFacts fnStaticAbortBoundary fnBlockBodyClasses
  stackOpSim stackPlanGen codegenRel contextCodegenRel frameRel
  venomExecSemantics venomInst venomState list finite_map

(* ===== The walk ===== *)

(* One ordinary step of the post-DFT run at index k: the side conditions of
   the per-instruction simulation, and an OK step. *)
Definition cert_ord_step_def:
  cert_ord_step fuel ctx fn bb k vs vs1 <=>
    ?inst.
      k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst /\
      ~in_static_abort_prefix fn vs /\ ~in_revert_forward fn vs /\
      inst.inst_opcode <> INVOKE /\ inst.inst_opcode <> GAS /\
      ~is_terminator inst.inst_opcode /\ (!j. ~revert_forward_pair bb k j) /\
      LENGTH (compute_operands inst) <= 16 /\
      (inst.inst_opcode = LOG ==>
       ?tc args. inst.inst_operands = Lit tc :: args /\ w2n tc <= 4) /\
      step_inst fuel ctx inst vs = OK vs1
End

Definition cert_ord_run_def:
  (cert_ord_run fuel ctx fn bb k 0 vs vs' <=> vs' = vs) /\
  (cert_ord_run fuel ctx fn bb k (SUC d) vs vs' <=>
     ?vs1. cert_ord_step fuel ctx fn bb k vs vs1 /\
           cert_ord_run fuel ctx fn bb (SUC k) d
             (vs1 with vs_inst_idx := SUC k) vs')
End

Theorem cert_producer_step:
  body_inv_abort_reloc rpolicy unit cpl prog ctx lo o2pc i fn r liveness dfg cfg ch
      growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
      block_ops ps_dfs_after ps_after (prefix_ops) (rest_ops) (k) (ps) pc0 (vs) (ast) Inv
      ra pc_ret rest mem0 /\
  cert_ord_step fuel ctx fn bb k vs vs1 ==>
  ?ops rest' ps' n ast1.
    asm_steps lo o2pc prog n ast = AsmOK ast1 /\
    body_inv_abort_reloc rpolicy unit cpl prog ctx lo o2pc i fn r liveness dfg cfg ch
      growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
      block_ops ps_dfs_after ps_after (prefix_ops ++ ops) (rest') (SUC k) (ps') pc0 (vs1 with vs_inst_idx := SUC k) (ast1) Inv
      ra pc_ret rest mem0
Proof
  PURE_REWRITE_TAC [cert_ord_step_def] >> strip_tac >>
  drule_all body_inv_abort_memory_reloc >> strip_tac >>
  drule body_inv_abort_plan_reloc >> strip_tac >>
  drule_all body_plan_ordinary_ok_reloc >> strip_tac >>
  drule_all body_inv_abort_advance_reloc >> strip_tac >>
  qexistsl_tac [`ops`, `rest'`, `ps'`, `n`, `as1`] >> simp[]
QED

(* KEY LEMMA: the walk from the cut.  The planner state at every index is
   the one block_plan_state gives (the prefix plan of the generated block),
   never a chosen one. *)
Theorem cert_producer_run:
  !d k prefix_ops rest_ops ps vs ast.
    body_inv_abort_reloc rpolicy unit cpl prog ctx lo o2pc i fn r liveness dfg cfg ch
      growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
      block_ops ps_dfs_after ps_after (prefix_ops) (rest_ops) (k) (ps) pc0 (vs) (ast) Inv
      ra pc_ret rest mem0 /\
    cert_ord_run fuel ctx fn bb k d vs vs' ==>
    ?n prefix' rest' ps' ast'.
      asm_steps lo o2pc prog n ast = AsmOK ast' /\
      body_inv_abort_reloc rpolicy unit cpl prog ctx lo o2pc i fn r liveness dfg cfg ch
      growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
      block_ops ps_dfs_after ps_after (prefix') (rest') (k + d) (ps') pc0 (vs') (ast') Inv
      ra pc_ret rest mem0
Proof
  Induct
  >- (rw[cert_ord_run_def] >>
      qexistsl_tac [`0`, `prefix_ops`, `rest_ops`, `ps`, `ast`] >> simp[]) >>
  rw[cert_ord_run_def] >>
  drule_all cert_producer_step >>
  disch_then (qx_choosel_then [`ops1`, `rest1`, `ps1`, `n1`, `ast1`]
                strip_assume_tac) >>
  first_x_assum drule_all >>
  disch_then (qx_choosel_then [`n2`, `pre2`, `rest2`, `ps2`, `ast2`]
                strip_assume_tac) >>
  qexistsl_tac [`n1 + n2`, `pre2`, `rest2`, `ps2`, `ast2`] >>
  conj_tac >- simp[asm_steps_add] >>
  `k + SUC d = SUC k + d` by simp[] >>
  pop_assum SUBST1_TAC >> first_assum ACCEPT_TAC
QED

(* ===== The restricted row ===== *)

(* Variables that depend on an instruction originally after the faulting
   create are late: their slots go to the dead marker. *)
Definition cert_relax_def:
  cert_relax late (Var v) = (if late v then dead_stack_marker else Var v) /\
  cert_relax late (Lit w) = Lit w /\
  cert_relax late (Label l) = Label l
End

(* Every non-late variable the post-DFT state defines has its pre-DFT word. *)
Definition cert_agree_def:
  cert_agree late vs pre <=>
    !v w. ~late v /\ FLOOKUP vs.vs_vars v = SOME w ==>
          FLOOKUP pre.vs_vars v = SOME w
End

Theorem cert_agree_frame_view:
  cert_agree late vs pre ==>
  cert_agree late (frame_view fn ra vs) (frame_view fn ra pre)
Proof
  rw[cert_agree_def, frame_view_vars_lookup] >> res_tac >> simp[]
QED

Theorem cert_relax_operand_val:
  cert_agree late vs pre /\ operand_val vs lo op = SOME w ==>
  cert_relax late op = dead_stack_marker \/
  operand_val pre lo (cert_relax late op) = SOME w
Proof
  Cases_on `op` >> rw[cert_relax_def, operand_val_def, cert_agree_def] >>
  metis_tac[]
QED

Theorem cert_stack_restrict:
  plan_stack_rel lo vs stk top /\ cert_agree late vs pre ==>
  plan_stack_rel lo pre (MAP (cert_relax late) stk) top
Proof
  rw[plan_stack_rel_def] >>
  `i < LENGTH stk` by simp[] >>
  first_x_assum drule >>
  simp[GSYM MAP_REVERSE, EL_MAP] >> strip_tac
  >- fs[cert_relax_def, dead_stack_marker_def] >>
  metis_tac[cert_relax_operand_val]
QED

(* Spill slots of late operands are dropped. *)
Theorem cert_spill_restrict:
  plan_spill_rel lo vs spilled mem /\ cert_agree late vs pre ==>
  plan_spill_rel lo pre
    (DRESTRICT spilled {op | cert_relax late op = op}) mem
Proof
  rw[plan_spill_rel_def, FLOOKUP_DRESTRICT] >> first_x_assum drule >>
  rw[] >> simp[] >> metis_tac[cert_relax_operand_val]
QED

(* ===== The row at a create ===== *)

(* TOP-LEVEL (trial): the cut row at a create reached by the walk.  The
   program holds the block's executed plan; the initcode window misses
   every spill region (from the real layout); the stack and spill rows are
   exact against the pre-DFT state with late variables relaxed. *)
Theorem cert_create_row:
  body_inv_abort_reloc rpolicy unit cpl prog ctx lo o2pc i fn r liveness dfg cfg ch
      growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
      block_ops ps_dfs_after ps_after (prefix_ops) (rest_ops) (m) (ps) pc0 (vs) (ast) Inv
      ra pc_ret rest mem0 /\
  m < LENGTH bb.bb_instructions /\ EL m bb.bb_instructions = inst /\
  inst.inst_opcode = CREATE /\
  inst.inst_operands = [value_op; off_op; len_op] /\
  eval_operand value_op vs = SOME value /\
  ~in_static_abort_prefix fn vs /\ ~in_revert_forward fn vs /\
  cert_agree late vs pre ==>
  asm_block_at prog pc0
    (execute_plan cpl.cp_initial_fmp
       (SOLabel bb.bb_label :: prefix_ops ++ rest_ops)) /\
  ast.as_pc = pc0 + LENGTH (execute_plan cpl.cp_initial_fmp
                              (SOLabel bb.bb_label :: prefix_ops)) /\
  (!off len r'.
     eval_operand off_op vs = SOME off /\
     eval_operand len_op vs = SOME len /\ len <> 0w /\
     MEM r' cpl.cp_regions ==>
     w2n off + w2n len <= r'.sr_spill_base \/
     r'.sr_spill_end <= w2n off) /\
  ?top. ast.as_stack = top ++ rest /\
    plan_stack_rel lo (frame_view fn ra pre)
      (MAP (cert_relax late) ps.ps_stack) top /\
    plan_spill_rel lo (frame_view fn ra pre)
      (DRESTRICT ps.ps_spilled {op | cert_relax late op = op}) ast.as_memory
Proof
  strip_tac >>
  drule_all body_inv_abort_memory_reloc >> strip_tac >>
  drule cert_agree_frame_view >>
  disch_then (qspecl_then [`ra`, `fn`] assume_tac) >>
  fs[body_inv_abort_reloc_def] >>
  rpt conj_tac >> TRY (gvs[] >> NO_TAC)
  >- (rpt strip_tac >>
      qpat_x_assum `source_memory_reads_disjoint _ _ _` mp_tac >>
      simp[source_memory_reads_disjoint_def, source_memory_read_ranges_def,
           memory_range_of_operands_def, wordsTheory.w2n_eq_0] >>
      metis_tac[]) >>
  gvs[fn_frame_inv_def, context_venom_asm_rel_def] >>
  conj_tac
  >- (irule cert_stack_restrict >> metis_tac[]) >>
  irule cert_spill_restrict >> metis_tac[]
QED
