(* Remove-unused proof infrastructure.
 *
 * Retains instruction transport, syntactic removal/output facts, liveness and
 * SSA facts, generic relation composition and structural OWHILE interfaces.
 * The obsolete same-oracle block/function simulations have been removed:
 * deleted GAS consumes a reading, so correctness needs backward oracle
 * reconstruction. The simulation preserves ALLOCA, DALLOCA and SETFMP.
 * The signed pass can remove an unused ALLOCA.
 *)

Theory removeUnusedProofs
Ancestors
  removeUnusedDefs passSimulationProps analysisSimProps venomInstProps venomWf
  opcodeClass execEquivProps livenessProofs passSharedDefs passSharedProps venomInst
  stateEquiv stateEquivProofs venomExecProofs venomExecProps
  venomState venomExecSemantics indexedLists cfgTransform cfgAnalysisProps pointerConfinedDefs
  venomWfProps cfgDefs
Libs
  pairLib

Definition remove_unused_inst_with_def:
  remove_unused_inst_with (preserve : opcode -> bool) (live : string list) inst =
    if preserve inst.inst_opcode then inst
    else if ~is_removable inst then inst
    else if EVERY (\v. ~MEM v live) inst.inst_outputs
    then mk_nop_inst inst
    else inst
End

Definition remove_unused_block_with_def:
  remove_unused_block_with preserve lr bb =
    let n = LENGTH bb.bb_instructions in
    bb with bb_instructions :=
      MAPi (\idx inst.
        remove_unused_inst_with preserve (live_after_at lr bb.bb_label idx n) inst)
        bb.bb_instructions
End

Definition remove_unused_single_pass_with_def:
  remove_unused_single_pass_with preserve fn =
    let lr = protect_liveness fn (remove_unused_phi_vars fn)
              (liveness_analyze fn) in
    clear_nops_function
      (function_map_transform
        (\bb. remove_unused_block_with preserve lr bb)
        fn)
End

Triviality remove_unused_inst_with_changed:
  remove_unused_inst_with preserve live inst <> inst ==>
  remove_unused_inst_with preserve live inst = mk_nop_inst inst /\
  inst.inst_outputs <> []
Proof
  rw[remove_unused_inst_with_def, is_removable_def] >> gvs[]
QED

Definition remove_unused_iterate_with_def:
  remove_unused_iterate_with preserve fn [] = fn /\
  remove_unused_iterate_with preserve fn (inst::work) =
    let inst' = remove_unused_inst_with preserve (fn_used_vars fn) inst in
      if inst' = inst then remove_unused_iterate_with preserve fn work
      else
        let fn' = function_map_transform
                    (block_map_transform (\i. if i = inst then inst' else i)) fn in
          remove_unused_iterate_with preserve fn'
            (FOLDL
               (\work v.
                  REVERSE (FILTER (\i. MEM v (inst_uses i) /\ ~MEM i work)
                                  (fn_insts fn')) ++ work)
               work (ordered_inst_uses inst))
Termination
  WF_REL_TAC `inv_image ($< LEX $< LEX $<)
    (\(_,fn,work). (LENGTH (FILTER (\i. i.inst_outputs <> []) (fn_insts fn)),
                    LENGTH (FILTER (\i. ~MEM i (fn_insts fn)) work),
                    LENGTH work))` >>
  reverse (rpt strip_tac) >- rw[] >>
  drule remove_unused_inst_with_changed >> strip_tac >>
  simp[fn_insts_map_transform] >>
  Cases_on `MEM inst (fn_insts fn)`
  >- (disj1_tac >> irule length_filter_map_lt >> conj_tac
      >- rw[mk_nop_inst_def] >>
      qexists_tac `inst` >> simp[mk_nop_inst_def]) >>
  disj2_tac >>
  `MAP (\i. if i = inst then mk_nop_inst inst else i) (fn_insts fn) =
   fn_insts fn` by (irule map_id_on >> metis_tac[]) >>
  simp[filter_foldl_pushed]
End

Definition remove_unused_function_with_def:
  remove_unused_function_with preserve fn =
    clear_nops_function
      (remove_unused_iterate_with preserve fn
         (REVERSE (FILTER (\inst. inst.inst_outputs <> []) (fn_insts fn))))
End

Definition remove_unused_eliminated_vars_with_def:
  remove_unused_eliminated_vars_with preserve fn =
    fn_all_outputs fn DIFF fn_all_outputs (remove_unused_function_with preserve fn)
End

Definition remove_unused_context_with_def:
  remove_unused_context_with preserve ctx =
    ctx with ctx_functions := MAP (remove_unused_function_with preserve) ctx.ctx_functions
End

Definition remove_unused_all_eliminated_with_def:
  remove_unused_all_eliminated_with preserve ctx =
    BIGUNION (IMAGE (remove_unused_eliminated_vars_with preserve) (set ctx.ctx_functions))
End

Definition remove_unused_keep_alloca_op_def:
  remove_unused_keep_alloca_op op <=>
    op = ALLOCA \/ remove_unused_must_preserve_op op
End

Theorem remove_unused_inst_instance:
  remove_unused_inst =
    remove_unused_inst_with remove_unused_must_preserve_op
Proof
  simp[FUN_EQ_THM, remove_unused_inst_def, remove_unused_inst_with_def]
QED

Theorem remove_unused_block_instance:
  remove_unused_block =
    remove_unused_block_with remove_unused_must_preserve_op
Proof
  simp[FUN_EQ_THM, remove_unused_block_def, remove_unused_block_with_def,
       GSYM remove_unused_inst_instance]
QED

Theorem remove_unused_single_pass_instance:
  remove_unused_single_pass =
    remove_unused_single_pass_with remove_unused_must_preserve_op
Proof
  simp[FUN_EQ_THM, remove_unused_single_pass_def, remove_unused_single_pass_with_def,
       GSYM remove_unused_block_instance]
QED

Theorem remove_unused_iterate_instance:
  remove_unused_iterate =
    remove_unused_iterate_with remove_unused_must_preserve_op
Proof
  simp[FUN_EQ_THM] >>
  ho_match_mp_tac remove_unused_iterate_ind >>
  rpt strip_tac >>
  simp[Once remove_unused_iterate_def, Once remove_unused_iterate_with_def,
       GSYM remove_unused_inst_instance] >>
  IF_CASES_TAC >> gvs[]
QED

Theorem remove_unused_function_instance:
  remove_unused_function =
    remove_unused_function_with remove_unused_must_preserve_op
Proof
  simp[FUN_EQ_THM, remove_unused_function_def, remove_unused_function_with_def,
       GSYM remove_unused_iterate_instance]
QED

Theorem remove_unused_eliminated_vars_instance:
  remove_unused_eliminated_vars =
    remove_unused_eliminated_vars_with remove_unused_must_preserve_op
Proof
  simp[FUN_EQ_THM, remove_unused_eliminated_vars_def, remove_unused_eliminated_vars_with_def,
       GSYM remove_unused_function_instance]
QED

Theorem remove_unused_context_instance:
  remove_unused_context =
    remove_unused_context_with remove_unused_must_preserve_op
Proof
  simp[FUN_EQ_THM, remove_unused_context_def, remove_unused_context_with_def,
       GSYM remove_unused_function_instance]
QED

Theorem remove_unused_all_eliminated_instance:
  remove_unused_all_eliminated =
    remove_unused_all_eliminated_with remove_unused_must_preserve_op
Proof
  simp[FUN_EQ_THM, remove_unused_all_eliminated_def, remove_unused_all_eliminated_with_def,
       GSYM remove_unused_eliminated_vars_instance]
QED

Theorem remove_unused_iterate_with_invariant:
  (!fn. R fn fn) /\
  (!fn inst result.
     remove_unused_inst_with preserve (fn_used_vars fn) inst <> inst /\
     R (function_map_transform
          (block_map_transform (\i. if i = inst then mk_nop_inst inst else i)) fn)
       result ==>
     R fn result) ==>
  !fn work. R fn (remove_unused_iterate_with preserve fn work)
Proof
  strip_tac >>
  `!p fn work. p = preserve ==> R fn (remove_unused_iterate_with p fn work)`
    suffices_by simp[] >>
  ho_match_mp_tac remove_unused_iterate_with_ind >>
  simp[remove_unused_iterate_with_def] >>
  rpt gen_tac >> strip_tac >>
  IF_CASES_TAC >> gvs[] >>
  drule remove_unused_inst_with_changed >> strip_tac >> gvs[] >>
  metis_tac[]
QED

(* ===== Per-instruction: effect-free removable → state_equiv ===== *)

(* Outside the pass-owned must-preserve boundary, GAS is the sole
   removable opcode that is not effect-free. *)
Theorem removable_not_preserved_effect_free[local]:
  !inst. preserve ALLOCA /\ preserve DALLOCA /\ preserve SETFMP /\
         is_removable inst /\ ~preserve inst.inst_opcode ==>
         is_effect_free_op inst.inst_opcode \/ inst.inst_opcode = GAS
Proof
  rpt strip_tac >>
  Cases_on `inst.inst_opcode` >>
  gvs[is_removable_def, is_volatile_def, is_terminator_def,
      is_effect_free_op_def]
QED

(* Per-instruction NOP correctness: if an effect-free instruction
   steps to OK s', then s and s' agree on everything except outputs. *)
Theorem nop_removable_state_equiv:
  !fuel ctx inst s s'.
    is_effect_free_op inst.inst_opcode /\
    step_inst fuel ctx inst s = OK s' ==>
    state_equiv (set inst.inst_outputs) s s'
Proof
  metis_tac[step_effect_free_state_equiv]
QED

(* ===== state_equiv helpers for INVOKE handling ===== *)

(* Kept under this name for existing users; proved in execEquivProofs. *)
Theorem step_inst_result_equiv_full =
  execEquivProofsTheory.step_inst_result_equiv_full

(* ===== state_equiv composition for NOP'd instruction case ===== *)

(* When s1≈s2 on vars, and s1≈s1' on outs where outs⊆vars,
   then s1'≈s2 on vars. Used when NOP'ing: s1' is original post-state
   (only outputs changed), s2 is NOP'd post-state (unchanged). *)
Theorem state_equiv_effect_free_compose:
  !vars outs s1 s1' s2.
    state_equiv vars s1 s2 /\
    state_equiv outs s1 s1' /\
    outs SUBSET vars ==>
    state_equiv vars s1' s2
Proof
  rpt strip_tac >>
  `state_equiv vars s1 s1'` by metis_tac[state_equiv_subset] >>
  `state_equiv vars s1' s1` by metis_tac[state_equiv_sym] >>
  metis_tac[state_equiv_trans]
QED

(* When s1≈s2 on V, and s1≈s1' on W (e.g. effect-free step outputs),
   then s1'≈s2 on V∪W. For any x ∉ V∪W: x ∉ V so s1(x)=s2(x), and
   x ∉ W so s1(x)=s1'(x), hence s1'(x)=s2(x). *)
Theorem state_equiv_union_compose:
  !V W s1 s1' s2.
    state_equiv V s1 s2 /\
    state_equiv W s1 s1' ==>
    state_equiv (V UNION W) s1' s2
Proof
  rw[state_equiv_def, execution_equiv_def] >>
  metis_tac[lookup_var_def]
QED

(* ===== Block-level ===== *)

(* Outputs NOP'd by remove_unused_block_with preserve *)
Definition block_nop_outputs_def:
  block_nop_outputs preserve lr bb =
    set (FLAT (MAPi (\idx inst.
      let live = live_after_at lr bb.bb_label idx
                   (LENGTH bb.bb_instructions) in
      if ~preserve inst.inst_opcode /\
         is_removable inst /\
         EVERY (\v. ~MEM v live) inst.inst_outputs
      then inst.inst_outputs
      else [])
      bb.bb_instructions))
End

(* Helper: get_instruction on transformed block *)
Theorem get_instruction_remove_unused:
  !lr bb idx.
    get_instruction (remove_unused_block_with preserve lr bb) idx =
    if idx < LENGTH bb.bb_instructions then
      SOME (remove_unused_inst_with preserve
              (live_after_at lr bb.bb_label idx
                (LENGTH bb.bb_instructions))
              (EL idx bb.bb_instructions))
    else NONE
Proof
  rw[get_instruction_def, remove_unused_block_with_def, LENGTH_MAPi] >>
  simp[EL_MAPi]
QED

(* Helper: NOP'd instruction outputs are in block_nop_outputs preserve *)
Theorem nop_outputs_in_block_nop_outputs:
  !lr bb idx inst.
    idx < LENGTH bb.bb_instructions /\
    EL idx bb.bb_instructions = inst /\
    remove_unused_inst_with preserve
      (live_after_at lr bb.bb_label idx (LENGTH bb.bb_instructions))
      inst = mk_nop_inst inst ==>
    set inst.inst_outputs SUBSET block_nop_outputs preserve lr bb
Proof
  rpt strip_tac >>
  simp[block_nop_outputs_def, pred_setTheory.SUBSET_DEF,
       listTheory.MEM_FLAT, MEM_MAPi] >>
  rpt strip_tac >>
  qexists_tac `inst.inst_outputs` >> simp[] >>
  qexists_tac `idx` >> simp[] >>
  gvs[remove_unused_inst_with_def, mk_nop_inst_def] >>
  rpt (pop_assum mp_tac) >>
  rpt IF_CASES_TAC >> simp[instruction_component_equality] >> gvs[]
QED

(* Helper: remove_unused_inst_with preserve either returns inst or mk_nop_inst inst *)
Theorem remove_unused_inst_cases:
  !live inst.
    remove_unused_inst_with preserve live inst = inst \/
    remove_unused_inst_with preserve live inst = mk_nop_inst inst
Proof
  rw[remove_unused_inst_with_def] >>
  rpt IF_CASES_TAC >> gvs[]
QED

Triviality eval_one_phi_state_equiv:
  !vars s1 s2 inst out v.
    state_equiv vars s1 s2 /\
    (!x. MEM (Var x) inst.inst_operands ==> x NOTIN vars) /\
    eval_one_phi s1 inst = SOME (out,v) ==>
    eval_one_phi s2 inst = SOME (out,v)
Proof
  rpt strip_tac >>
  fs[eval_one_phi_def, AllCaseEqs()] >>
  rename1 `resolve_phi prev inst.inst_operands = SOME op` >>
  `MEM op inst.inst_operands` by metis_tac[resolve_phi_MEM_el] >>
  sg `eval_operand op s1 = eval_operand op s2`
  >- (irule stateEquivProofsTheory.eval_operand_equiv >>
      qexists_tac `vars` >> simp[] >> Cases_on `op` >> gvs[]) >>
  gvs[state_equiv_def] >> metis_tac[]
QED

Theorem remove_unused_inst_nop_effect_free:
  !live inst.
    preserve ALLOCA /\ preserve DALLOCA /\ preserve SETFMP /\
    remove_unused_inst_with preserve live inst = mk_nop_inst inst ==>
    is_effect_free_op inst.inst_opcode \/ inst.inst_opcode = GAS
Proof
  rpt strip_tac >>
  qpat_x_assum `remove_unused_inst_with _ _ _ = _` mp_tac >>
  simp[remove_unused_inst_with_def] >>
  `is_effect_free_op NOP` by simp[is_effect_free_op_def] >>
  rpt IF_CASES_TAC >> gvs[mk_nop_inst_def, instruction_component_equality] >>
  metis_tac[removable_not_preserved_effect_free]
QED

(* NOP'd instruction is not a terminator *)
Theorem remove_unused_inst_nop_not_terminator:
  !live inst.
    remove_unused_inst_with preserve live inst = mk_nop_inst inst ==>
    ~is_terminator inst.inst_opcode
Proof
  rw[remove_unused_inst_with_def] >>
  rpt (pop_assum mp_tac) >>
  rpt IF_CASES_TAC >> gvs[mk_nop_inst_def,
    instruction_component_equality, is_removable_def] >>
  simp[is_terminator_def]
QED

val _ = augment_srw_ss [rewrites [exec_result_helpers_no_halt_abort, exec_result_helpers_not_intret, exec_call_helpers_not_intret, exec_call_helpers_no_halt]];

val step_base_result_tac =
  rw[step_inst_base_def] >>
  gvs[AllCaseEqs(), is_terminator_def];

(* Effect-free non-INVOKE step_inst can only return OK or Error. *)
Theorem effect_free_step_ok_or_error:
  !fuel ctx inst s.
    is_effect_free_op inst.inst_opcode /\
    inst.inst_opcode <> INVOKE ==>
    (?s'. step_inst fuel ctx inst s = OK s') \/
    (?e. step_inst fuel ctx inst s = Error e)
Proof
  rpt strip_tac >>
  gvs[step_inst_non_invoke] >>
  `~is_terminator inst.inst_opcode`
    by metis_tac[is_effect_free_not_terminator] >>
  Cases_on `step_inst_base inst s` >> gvs[]
  >- (imp_res_tac step_inst_base_no_halt >> gvs[])
  >- (imp_res_tac step_inst_base_abort_opcode >>
      gvs[is_effect_free_op_def])
  >- (imp_res_tac step_inst_base_no_intret >> gvs[])
QED

(* Shared tactic: apply block_sim IH with given V and s2 term *)
fun apply_block_ih_tac s2_term =
  first_x_assum (qspec_then
    `LENGTH bb.bb_instructions - SUC s1.vs_inst_idx` mp_tac) >>
  (impl_tac >- simp[]) >>
  disch_then (qspecl_then [`fuel`, `ctx`, `lr`, `V`, `bb`,
    `s1' with vs_inst_idx := SUC s1.vs_inst_idx`,
    s2_term] mp_tac) >>
  simp[] >>
  (impl_tac >- (
    conj_tac >- gvs[] >>
    gvs[state_equiv_def, execution_equiv_def] >>
    rw[] >> gvs[lookup_var_def])) >>
  simp[];

(* Block-level simulation parameterized over divergent set V.
   V must contain the NOP'd outputs (block_nop_outputs preserve ⊆ V) and
   operand vars must not be in V. V is preserved through the block.
   
   WHY TRUE: At each instruction position:
   - Kept instruction: same code, operands ∉ V (by hypothesis) →
     step_inst_result_equiv gives result_equiv V.
   - NOP'd instruction: original runs effect-free inst, outputs ⊆ V.
     NOP identity on transformed. Compose via state_equiv_effect_free_compose. *)
(* Fixed-V same-state block simulation and its wrapper removed for consuming GAS. *)

(* ===== Function-level building blocks ===== *)

(* Compose lift_result with result_equiv: if r1 ~ r2 via lift_result
   and r2 ~ r3 via result_equiv (subset), then r1 ~ r3 via lift_result.
   Key pattern: NOP-insertion phase (lift_result) + NOP-cleanup (result_equiv). *)
Theorem lift_result_compose_result_equiv:
  !vars r1 r2 r3.
    lift_result (state_equiv vars) (execution_equiv vars) (execution_equiv vars) r1 r2 /\
    result_equiv {} r2 r3 ==>
    lift_result (state_equiv vars) (execution_equiv vars) (execution_equiv vars) r1 r3
Proof
  rpt strip_tac >>
  irule (REWRITE_RULE [AND_IMP_INTRO]
    passSimulationPropsTheory.lift_result_trans) >>
  rpt conj_tac
  >- metis_tac[stateEquivPropsTheory.state_equiv_trans]
  >- metis_tac[stateEquivPropsTheory.execution_equiv_trans] >>
  qexists_tac `r2` >> conj_tac >- first_assum ACCEPT_TAC >>
  irule lift_result_weaken >>
  qexistsl_tac [`state_equiv {}`, `execution_equiv {}`] >>
  rpt conj_tac
  >- (rpt strip_tac >>
      irule stateEquivPropsTheory.state_equiv_subset >>
      qexists_tac `{}` >> simp[])
  >- (rpt strip_tac >>
      irule stateEquivPropsTheory.execution_equiv_subset >>
      qexists_tac `{}` >> simp[])
  >- gvs[stateEquivPropsTheory.result_equiv_is_lift_result]
QED

(* ===== Function-level ===== *)

(* All NOP'd outputs across all blocks in one pass *)
Definition single_pass_nop_outputs_def:
  single_pass_nop_outputs preserve fn =
    let lr = protect_liveness fn (remove_unused_phi_vars fn)
               (liveness_analyze fn) in
    BIGUNION (set (MAP (\bb.
      block_nop_outputs preserve lr bb)
      fn.fn_blocks))
End

(* Label preservation for remove_unused_block_with preserve *)
Theorem remove_unused_block_label:
  !lr bb. (remove_unused_block_with preserve lr bb).bb_label = bb.bb_label
Proof
  rw[remove_unused_block_with_def]
QED

(* Block NOP outputs are subset of single_pass_nop_outputs preserve *)
Theorem block_nop_outputs_subset_single_pass:
  !fn bb.
    MEM bb fn.fn_blocks ==>
    block_nop_outputs preserve
      (protect_liveness fn (remove_unused_phi_vars fn) (liveness_analyze fn))
      bb SUBSET single_pass_nop_outputs preserve fn
Proof
  rpt strip_tac >>
  simp[single_pass_nop_outputs_def, LET_THM] >>
  irule pred_setTheory.SUBSET_BIGUNION_I >>
  simp[listTheory.MEM_MAP] >> qexists_tac `bb` >> simp[]
QED

(* live_after_at at position idx equals live_vars_at at SUC idx *)
Theorem live_after_at_suc:
  !lr lbl idx n. idx < n ==>
    live_after_at lr lbl idx n = live_vars_at lr lbl (SUC idx)
Proof
  rw[live_after_at_def, arithmeticTheory.ADD1] >>
  `idx + 1 = n` by simp[] >> gvs[]
QED

(* ===== Growing V block simulation with SSA + liveness ===== *)

(* Block simulation with growing divergent set.
   Generalized with V (current excluded set) and two invariants:
   (1) V vars not live at current position
   (2) V vars not defined from current position onward
   The output is V_in ∪ block_nop_outputs preserve (the full set for the block).
   V_in tracks vars from prior blocks (not defined in this block). *)
(* Per-position same-state SSA simulation removed for consuming GAS. *)

(* ===== SSA dead variable propagation ===== *)

(* ===== Path / dominance infrastructure ===== *)

(* ===== cfg_exec_path infrastructure for operand condition ===== *)


(* Under ssa_form, var_defined_at for v determines the block and index *)
Theorem ssa_unique_var_defined_at:
  !fn def_bb def_idx v lbl idx.
    wf_function fn /\ ssa_form fn /\
    MEM def_bb fn.fn_blocks /\
    def_idx < LENGTH def_bb.bb_instructions /\
    MEM v (EL def_idx def_bb.bb_instructions).inst_outputs /\
    var_defined_at fn.fn_blocks lbl idx v ==>
    lbl = def_bb.bb_label /\ idx = def_idx
Proof
  rpt gen_tac >> strip_tac >>
  fs[livenessDefsTheory.var_defined_at_def, inst_defs_def] >>
  (* bb = def_bb via all_distinct_flat_map_unique on per-block outputs *)
  mp_tac (Q.ISPECL [
    `fn.fn_blocks`,
    `\(bb:basic_block). FLAT (MAP (\(i:instruction). i.inst_outputs) bb.bb_instructions)`, `bb:basic_block`, `def_bb:basic_block`, `v:string`
  ] venomFnInstsProofsTheory.all_distinct_flat_map_unique) >>
  (impl_tac >- (
    drule ssa_form_per_block >> simp[] >> strip_tac >>
    simp[listTheory.MEM_FLAT, listTheory.MEM_MAP] >>
    metis_tac[venomExecPropsTheory.lookup_block_MEM, listTheory.MEM_EL])) >>
  disch_then (fn th => FULL_SIMP_TAC (srw_ss()) [th]) >>
  (* idx = def_idx via all_distinct_outputs_unique_pos *)
  mp_tac (Q.SPECL [`fn.fn_blocks`, `def_bb`] all_distinct_outputs_block) >>
  (impl_tac >- fs[ssa_form_def, fn_insts_def]) >>
  strip_tac >>
  conj_tac >- metis_tac[lookup_block_label] >>
  fs[ssa_form_def, fn_insts_def] >>
  metis_tac[all_distinct_outputs_unique_pos]
QED

(* ===== Operand condition from wf_ssa ===== *)

Theorem protected_liveness_points_value[local]:
  !fn protected lr point live.
    MEM (point,live) (protected_liveness_points fn protected lr) ==>
    live = protected ++ live_vars_at lr (FST point) (SND point)
Proof
  rw[protected_liveness_points_def, listTheory.MEM_FLAT,
     listTheory.MEM_MAP] >>
  gvs[PULL_EXISTS, listTheory.MEM_GENLIST] >> PairCases_on `point` >> gvs[]
QED

Theorem protected_liveness_points_key[local]:
  !fn protected lr bb idx.
    MEM bb fn.fn_blocks /\ idx <= LENGTH bb.bb_instructions ==>
    MEM (bb.bb_label,idx)
      (MAP FST (protected_liveness_points fn protected lr))
Proof
  rw[protected_liveness_points_def, listTheory.MEM_MAP,
     listTheory.MEM_FLAT] >>
  qexists_tac `((bb.bb_label,idx),
    protected ++ live_vars_at lr bb.bb_label idx)` >> simp[] >>
  qexists_tac `GENLIST
    (\i. ((bb.bb_label,i),protected ++ live_vars_at lr bb.bb_label i))
    (SUC (LENGTH bb.bb_instructions))` >> conj_tac
  >- (qexists_tac `bb` >> simp[])
  >- (simp[listTheory.MEM_GENLIST] >> qexists_tac `idx` >> simp[])
QED

Theorem live_vars_at_protect_liveness[local]:
  !fn protected lr bb idx.
    MEM bb fn.fn_blocks /\ idx <= LENGTH bb.bb_instructions ==>
    live_vars_at (protect_liveness fn protected lr) bb.bb_label idx =
    protected ++ live_vars_at lr bb.bb_label idx
Proof
  rpt strip_tac >>
  qspecl_then [`fn`, `protected`, `lr`, `bb`, `idx`]
    mp_tac protected_liveness_points_key >>
  impl_tac >- simp[] >> strip_tac >>
  rw[livenessDefsTheory.live_vars_at_def, protect_liveness_def,
     dfAnalyzeDefsTheory.df_at_def, alistTheory.FLOOKUP_FUPDATE_LIST] >>
  Cases_on `ALOOKUP
    (REVERSE (protected_liveness_points fn protected lr))
    (bb.bb_label,idx)`
  >- (gvs[alistTheory.ALOOKUP_NONE, listTheory.MEM_MAP] >> metis_tac[]) >>
  drule alistTheory.ALOOKUP_MEM >> strip_tac >>
  `MEM ((bb.bb_label,idx),x)
     (protected_liveness_points fn protected lr)` by gvs[] >>
  drule protected_liveness_points_value >> strip_tac >>
  gvs[livenessDefsTheory.live_vars_at_def, dfAnalyzeDefsTheory.df_at_def]
QED

Theorem live_after_protect_liveness:
  !fn protected lr bb idx.
    MEM bb fn.fn_blocks /\ idx < LENGTH bb.bb_instructions ==>
    live_after_at (protect_liveness fn protected lr) bb.bb_label idx
      (LENGTH bb.bb_instructions) =
    protected ++ live_after_at lr bb.bb_label idx
      (LENGTH bb.bb_instructions)
Proof
  rw[live_after_at_def] >>
  BasicProvers.EVERY_CASE_TAC >> gvs[] >>
  irule live_vars_at_protect_liveness >> simp[]
QED

(* Split a list at the LAST occurrence of an element *)
Theorem last_occurrence_split[local]:
  !(l:'a list) d.
    MEM d l ==>
    ?prefix suffix. l = prefix ++ [d] ++ suffix /\ ~MEM d suffix
Proof
  Induct >> rw[] >-
   (Cases_on `MEM d l` >-
     (res_tac >> qexistsl_tac [`d::prefix`, `suffix`] >> gvs[]) >>
    qexistsl_tac [`[]`, `l`] >> gvs[]) >>
  res_tac >> qexistsl_tac [`h::prefix`, `suffix`] >> gvs[]
QED

(* Suffix of an is_fn_path is still an is_fn_path *)
Theorem is_fn_path_suffix[local]:
  !fn prefix suffix.
    is_fn_path fn (prefix ++ suffix) ==>
    is_fn_path fn suffix
Proof
  gen_tac >> Induct >- simp[] >>
  rpt strip_tac >>
  Cases_on `prefix` >- (
    gvs[] >> Cases_on `suffix` >> gvs[is_fn_path_def]) >>
  gvs[] >>
  Cases_on `t ++ suffix` >- (
    gvs[is_fn_path_def] >> Cases_on `suffix` >> gvs[is_fn_path_def]) >>
  gvs[is_fn_path_def]
QED

(* From dominance + reachability: path from d to n not revisiting d (except at start) *)
Theorem dominates_path_no_revisit:
  !fn d n.
    wf_function fn /\ fn_dominates fn d n ==>
    ?path. is_fn_path fn (d :: path) /\ LAST (d :: path) = n /\ ~MEM d path
Proof
  rpt strip_tac >>
  fs[fn_dominates_def, fn_reachable_def] >>
  drule_then strip_assume_tac rtc_to_fn_path >>
  `MEM d path` by (
    first_x_assum (qspec_then `path` mp_tac) >> simp[]) >>
  drule_then strip_assume_tac last_occurrence_split >>
  `is_fn_path fn ([d] ++ suffix)` by (
    irule is_fn_path_suffix >> qexists_tac `prefix` >> fs[]) >>
  qexists_tac `suffix` >> gvs[] >>
  Cases_on `suffix` >>
  gvs[listTheory.LAST_DEF, listTheory.LAST_APPEND_CONS] >>
  `prefix ++ [d;h] ++ t = prefix ++ d :: h :: t` by simp[] >>
  simp[listTheory.LAST_APPEND_CONS, listTheory.LAST_DEF]
QED

(* Main bridge: NOP'd outputs are never used as operands in reachable blocks.
   Proof outline:
     - nop_output_has_def: v is output of removable inst at (def_bb, def_idx), not live after
     - nop_output_not_live_suc: v ∉ live_vars_at at (def_lbl, SUC def_idx)
     - live_vars_at_uses: v ∈ live_vars_at at (use_lbl, use_idx) from MEM (Var v) inst.inst_operands
     - Contrapositive of liveness_sound_proof: v ∉ live at p → ∀ cfg_exec_path from p: ¬ubd
     - Construct cfg_exec_path from (def_lbl, SUC def_idx) to (use_lbl, use_idx)
     - Show used_before_defined on this path (SSA unique def ≠ PHI excluded by var_defined_at)
     - Contradiction *)

(* ===== Function-level correctness ===== *)

(* ----- CFG reachability helpers ----- *)

Triviality eval_phis_no_phi:
  !s l.
    (!i. i < LENGTH l ==> (EL i l).inst_opcode <> PHI) ==>
    eval_phis s l = OK s
Proof
  Induct_on `l` >- simp[eval_phis_def] >>
  rpt strip_tac >>
  `h.inst_opcode <> PHI` by (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  simp[eval_phis_def]
QED

Theorem eval_phis_remove_unused:

  !lr insts V s1 s2 s1'.
    state_equiv V s1 s2 /\
    (!inst v. MEM inst insts /\ MEM (Var v) inst.inst_operands ==> v NOTIN V) /\
    (!idx. idx < LENGTH insts /\
       remove_unused_inst_with preserve (lr idx) (EL idx insts) =
       mk_nop_inst (EL idx insts) ==>
       set (EL idx insts).inst_outputs SUBSET V) /\
    (!i j. i < j /\ j < LENGTH insts /\
       (EL j insts).inst_opcode = PHI ==>
       (EL i insts).inst_opcode = PHI) /\
    eval_phis s1 insts = OK s1' ==>
    ?s2'. eval_phis s2
       (FILTER (\inst. inst.inst_opcode <> NOP)
          (MAPi (\idx inst. remove_unused_inst_with preserve (lr idx) inst) insts)) = OK s2' /\
      state_equiv V s1' s2'
Proof
  rpt gen_tac >>
  MAP_EVERY qid_spec_tac [`s1'`, `s2`, `s1`, `V`, `lr`] >>
  Induct_on `insts`
  >- (rpt strip_tac >> qexists_tac `s2` >> gvs[eval_phis_def]) >>
  rpt strip_tac >>
  rename1 `h::t` >>
  simp[MAPi_def] >>
  Cases_on `h.inst_opcode = PHI`
  >- (
    fs[eval_phis_def] >>
    Cases_on `eval_one_phi s1 h` >> gvs[] >>
    PairCases_on `x` >> gvs[] >>
    Cases_on `eval_phis s1 t` >> gvs[] >>
    rename1 `eval_phis s1 t = OK s1_tail` >>
    `eval_one_phi s2 h = SOME (x0,x1)` by (
      irule eval_one_phi_state_equiv >> gvs[] >>
      rpt strip_tac >> metis_tac[]) >>
    qpat_x_assum `!lr0 V0 ss1 ss2 ss1'. _`
      (fn th => ASSUME_TAC th >> ASSUME_TAC th) >>
    Cases_on `remove_unused_inst_with preserve (lr 0) h = h`
    >- (
      (* kept PHI *)
      `(!inst v. MEM inst t /\ MEM (Var v) inst.inst_operands ==> v NOTIN V)` by
        metis_tac[] >>
      `(!idx. idx < LENGTH t /\
          remove_unused_inst_with preserve (lr (SUC idx)) (EL idx t) =
          mk_nop_inst (EL idx t) ==>
          set (EL idx t).inst_outputs SUBSET V)` by (
        rpt strip_tac >>
        qpat_x_assum `!idx. _ ==> set _ SUBSET V`
          (qspec_then `SUC idx` mp_tac) >> simp[]) >>
      `(!i j. i < j /\ j < LENGTH t /\ (EL j t).inst_opcode = PHI ==>
          (EL i t).inst_opcode = PHI)` by (
        rpt strip_tac >>
        qpat_x_assum `!i j. _ ==> _`
          (qspecl_then [`SUC i`, `SUC j`] mp_tac) >> simp[]) >>
      qpat_x_assum `!lr0 V0 ss1 ss2 ss1'. _`
        (fn th => mp_tac (Q.SPECL
          [`\idx. lr (SUC idx)`, `V`, `s1`, `s2`, `s1_tail`] th)) >>
      impl_tac >- (
        rpt conj_tac
        >- (qpat_x_assum `state_equiv V s1 s2` ACCEPT_TAC)
        >- (qpat_x_assum `!inst v. MEM inst t /\ _ ==> _` ACCEPT_TAC)
        >- (simp[] >> qpat_x_assum `!idx. idx < LENGTH t /\ _ ==> _` ACCEPT_TAC)
        >- (qpat_x_assum `!i j. i < j /\ j < LENGTH t /\ _ ==> _` ACCEPT_TAC)
        >- (qpat_x_assum `eval_phis s1 t = OK s1_tail` ACCEPT_TAC)) >>
      strip_tac >>
      `MAPi ((\idx inst. remove_unused_inst_with preserve (lr idx) inst) o SUC) t =
       MAPi (\idx inst. remove_unused_inst_with preserve (lr (SUC idx)) inst) t` by
        simp[combinTheory.o_DEF] >>
      gvs[mk_nop_inst_def] >>
      rename1 `eval_phis s2 _ = OK s2_tail` >>
      qexists_tac `update_var x0 x1 s2_tail` >>
      simp[eval_phis_def] >>
      rpt (conj_tac >- gvs[]) >>
      gvs[state_equiv_def, execution_equiv_def, update_var_def,
          lookup_var_def, finite_mapTheory.FLOOKUP_UPDATE] >>
      rw[] >> gvs[]) >>
    (* removed PHI: its output is in V, so only original updates it *)
    `remove_unused_inst_with preserve (lr 0) h = mk_nop_inst h` by
      metis_tac[remove_unused_inst_cases] >>
    `set h.inst_outputs SUBSET V` by (
      qpat_x_assum `!idx. idx < SUC (LENGTH t) /\ _ ==> _`
        (qspec_then `0` mp_tac) >> simp[]) >>
    `(!inst v. MEM inst t /\ MEM (Var v) inst.inst_operands ==> v NOTIN V)` by
      metis_tac[] >>
    `(!idx. idx < LENGTH t /\
        remove_unused_inst_with preserve (lr (SUC idx)) (EL idx t) =
        mk_nop_inst (EL idx t) ==>
        set (EL idx t).inst_outputs SUBSET V)` by (
      rpt strip_tac >>
      qpat_x_assum `!idx. _ ==> set _ SUBSET V`
        (qspec_then `SUC idx` mp_tac) >> simp[]) >>
    `(!i j. i < j /\ j < LENGTH t /\ (EL j t).inst_opcode = PHI ==>
        (EL i t).inst_opcode = PHI)` by (
      rpt strip_tac >>
      qpat_x_assum `!i j. _ ==> _`
        (qspecl_then [`SUC i`, `SUC j`] mp_tac) >> simp[]) >>
    qpat_x_assum `!lr0 V0 ss1 ss2 ss1'. _`
      (fn th => mp_tac (Q.SPECL
        [`\idx. lr (SUC idx)`, `V`, `s1`, `s2`, `s1_tail`] th)) >>
    impl_tac >- (BETA_TAC >> gvs[] >> metis_tac[]) >>
    strip_tac >>
    `MAPi ((\idx inst. remove_unused_inst_with preserve (lr idx) inst) o SUC) t =
     MAPi (\idx inst. remove_unused_inst_with preserve (lr (SUC idx)) inst) t` by
      simp[combinTheory.o_DEF] >>
    gvs[mk_nop_inst_def] >>
    rename1 `eval_phis s2 _ = OK s2_tail` >>
    fs[eval_one_phi_def, AllCaseEqs(), state_equiv_def,
       execution_equiv_def, update_var_def, lookup_var_def,
       finite_mapTheory.FLOOKUP_UPDATE, pred_setTheory.SUBSET_DEF] >>
    rw[] >> gvs[] >> metis_tac[]) >>
  (* h is not PHI: eval_phis stops on both sides; if h is removed, the tail
     has no PHIs by the prefix invariant, so transformed-tail eval_phis is OK. *)
  fs[eval_phis_def] >>
  qspecl_then [`lr 0`, `h`] strip_assume_tac
    remove_unused_inst_cases >> gvs[mk_nop_inst_def]
  >- (
    qexists_tac `s2` >>
    Cases_on `h.inst_opcode = NOP` >> gvs[eval_phis_def] >>
    irule eval_phis_filter_no_phi >> rpt strip_tac >>
    gvs[LENGTH_MAPi, EL_MAPi, combinTheory.o_DEF] >>
    qspecl_then [`lr (SUC i)`, `EL i t`]
      strip_assume_tac remove_unused_inst_cases >> gvs[mk_nop_inst_def] >>
    qpat_x_assum `!i j. i < j /\ j < SUC (LENGTH t) /\ _ ==> _`
      (qspecl_then [`0`, `SUC i`] mp_tac) >> simp[]) >>
  last_x_assum (qspecl_then
    [`\idx. lr (SUC idx)`, `V`, `s1`, `s2`, `s1`] mp_tac) >>
  impl_tac >- (
    BETA_TAC >>
    rpt conj_tac
    >- (qpat_x_assum `state_equiv V s1 s2` ACCEPT_TAC)
    >- (rpt strip_tac >> metis_tac[])
    >- (rpt strip_tac >>
        qpat_x_assum `!idx. idx < SUC (LENGTH t) /\ _ ==> _`
          (qspec_then `SUC idx` mp_tac) >> simp[])
    >- (rpt strip_tac >>
        qpat_x_assum `!i j. i < j /\ j < SUC (LENGTH t) /\ _ ==> _`
          (qspecl_then [`SUC i`, `SUC j`] mp_tac) >> simp[])
    >- (
      irule eval_phis_no_phi >> rpt strip_tac >>
      CCONTR_TAC >>
      qpat_x_assum `!i j. i < j /\ j < SUC (LENGTH t) /\ _ ==> _`
        (qspecl_then [`0`, `SUC i`] mp_tac) >> simp[])) >>
  strip_tac >>
  qexists_tac `s2'` >> BETA_TAC >>
  gvs[combinTheory.o_DEF]
QED

Triviality phi_prefix_length_no_phi:
  !l. (!i. i < LENGTH l ==> (EL i l).inst_opcode <> PHI) ==>
      phi_prefix_length l = 0
Proof
  Induct_on `l` >> simp[phi_prefix_length_def] >> rpt strip_tac >>
  `h.inst_opcode <> PHI` by (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  simp[phi_prefix_length_def]
QED

Theorem phi_prefix_length_remove_unused_clear:
  !lr insts.
    (!i j. i < j /\ j < LENGTH insts /\ (EL j insts).inst_opcode = PHI ==>
       (EL i insts).inst_opcode = PHI) ==>
    phi_prefix_length (FILTER (\inst. inst.inst_opcode <> NOP)
      (MAPi (\idx inst. remove_unused_inst_with preserve (lr idx) inst) insts)) =
    LENGTH (FILTER (\inst. inst.inst_opcode <> NOP)
      (TAKE (phi_prefix_length insts)
        (MAPi (\idx inst. remove_unused_inst_with preserve (lr idx) inst) insts)))
Proof
  rpt gen_tac >> qid_spec_tac `lr` >>
  Induct_on `insts` >- simp[phi_prefix_length_def] >>
  rpt strip_tac >> rename1 `h::t` >> simp[MAPi_def] >>
  Cases_on `h.inst_opcode = PHI`
  >- (
    simp[phi_prefix_length_def] >>
    `(!i j. i < j /\ j < LENGTH t /\ (EL j t).inst_opcode = PHI ==>
        (EL i t).inst_opcode = PHI)` by (
      rpt strip_tac >> first_x_assum (qspecl_then [`SUC i`, `SUC j`] mp_tac) >> simp[]) >>
    first_x_assum (qspecl_then [`\idx. lr (SUC idx)`] mp_tac) >>
    impl_tac >- (qpat_x_assum `!i j. i < j /\ j < LENGTH t /\ _ ==> _` ACCEPT_TAC) >>
    strip_tac >>
    qspecl_then [`lr 0`, `h`] strip_assume_tac remove_unused_inst_cases >>
    gvs[combinTheory.o_DEF, mk_nop_inst_def, phi_prefix_length_def]) >>
  simp[phi_prefix_length_def] >>
  `(!i. i < LENGTH t ==> (EL i t).inst_opcode <> PHI)` by (
    rpt strip_tac >> CCONTR_TAC >>
    first_x_assum (qspecl_then [`0`, `SUC i`] mp_tac) >> simp[]) >>
  `(!i. i < LENGTH (FILTER (\inst. inst.inst_opcode <> NOP)
           (MAPi ((\idx inst. remove_unused_inst_with preserve (lr idx) inst) o SUC) t)) ==>
        (EL i (FILTER (\inst. inst.inst_opcode <> NOP)
           (MAPi ((\idx inst. remove_unused_inst_with preserve (lr idx) inst) o SUC) t))).inst_opcode <> PHI)` by (
    rpt strip_tac >>
    `MEM (EL i (FILTER (\inst. inst.inst_opcode <> NOP)
           (MAPi ((\idx inst. remove_unused_inst_with preserve (lr idx) inst) o SUC) t)))
       (FILTER (\inst. inst.inst_opcode <> NOP)
           (MAPi ((\idx inst. remove_unused_inst_with preserve (lr idx) inst) o SUC) t))` by
      metis_tac[listTheory.MEM_EL] >>
    gvs[listTheory.MEM_FILTER, MEM_MAPi] >>
    qspecl_then [`lr (SUC n)`, `EL n t`]
      strip_assume_tac remove_unused_inst_cases >> gvs[mk_nop_inst_def] >>
    first_x_assum (qspec_then `n` mp_tac) >> simp[]) >>
  qspecl_then [`lr 0`, `h`] strip_assume_tac remove_unused_inst_cases >>
  gvs[mk_nop_inst_def, phi_prefix_length_def] >>
  irule phi_prefix_length_no_phi >> rpt strip_tac >>
  Cases_on `h.inst_opcode = NOP` >> gvs[] >>
  Cases_on `i` >> gvs[] >> metis_tac[]
QED

(* Same-state block/phase/single-pass simulations removed for consuming GAS. *)

(* lift_result reflexivity *)
Theorem lift_result_refl_state_equiv:
  !vars r.
    lift_result (state_equiv vars) (execution_equiv vars) (execution_equiv vars) r r
Proof
  gen_tac >> Cases >> simp[lift_result_def] >>
  metis_tac[stateEquivPropsTheory.state_equiv_refl,
            stateEquivPropsTheory.execution_equiv_refl]
QED

(* lift_result weakening for state_equiv/execution_equiv *)
Theorem lift_result_weaken_vars:
  !V1 V2 r1 r2.
    V1 SUBSET V2 /\
    lift_result (state_equiv V1) (execution_equiv V1) (execution_equiv V1) r1 r2 ==>
    lift_result (state_equiv V2) (execution_equiv V2) (execution_equiv V2) r1 r2
Proof
  rpt strip_tac >> irule lift_result_weaken >>
  qexistsl_tac [`state_equiv V1`, `execution_equiv V1`] >>
  rpt conj_tac
  >- (rpt strip_tac >> irule stateEquivPropsTheory.state_equiv_subset >>
      qexists_tac `V1` >> simp[])
  >- (rpt strip_tac >> irule stateEquivPropsTheory.execution_equiv_subset >>
      qexists_tac `V1` >> simp[])
  >- first_assum ACCEPT_TAC
QED

(* General OWHILE + lift_result composition.
   Proves that if each step of an OWHILE loop either produces an error
   or refines the result via lift_result, then the full iteration does too.
   Isolates the OWHILE_IND induction to avoid variable shadowing issues.
   The caller should bake any OWHILE-reachability conditions into P. *)
Theorem owhile_lift_result_compose:
  !G f R_ok R_term Q P.
    (!x. R_ok x x) /\
    (!x. R_term x x) /\
    (!s1 s2 s3. R_ok s1 s2 /\ R_ok s2 s3 ==> R_ok s1 s3) /\
    (!s1 s2 s3. R_term s1 s2 /\ R_term s2 s3 ==> R_term s1 s3) /\
    (!x. G x /\ P x ==>
      (?e. Q x = Error e) \/
      lift_result R_ok R_term R_term (Q x) (Q (f x))) /\
    (!x. G x /\ P x ==> P (f x)) ==>
    !x y. OWHILE G f x = SOME y ==> P x ==>
      (?e. Q x = Error e) \/
      lift_result R_ok R_term R_term (Q x) (Q y)
Proof
  rpt gen_tac >> strip_tac >>
  ho_match_mp_tac WhileTheory.OWHILE_IND >> rpt conj_tac
  >- ((* Base case: ~G x, so y = x *)
    rpt gen_tac >> ntac 2 strip_tac >> DISJ2_TAC >>
    Cases_on `Q x` >> simp[lift_result_def])
  >> (* Step case: G x, IH for f x, need to compose *)
    rpt gen_tac >>
    disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
    strip_tac >>
    `(∃e. Q x = Error e) ∨ lift_result R_ok R_term R_term (Q x) (Q (f x))` by metis_tac[] >>
    `P (f x)` by metis_tac[] >>
    fs[]
    >- (Cases_on `Q x` >> gvs[lift_result_def])
    >- (DISJ2_TAC >>
        Cases_on `Q (x:'a)` >> Cases_on `Q (f x)` >> Cases_on `Q (y:'a)` >>
        fs[lift_result_def] >> metis_tac[])
QED

(* Same-state iteration correctness removed: consuming GAS needs oracle reconstruction. *)

(* block_nop_outputs preserve are a subset of the block's instruction outputs *)
Theorem block_nop_outputs_subset_block_outputs[local]:
  !lr bb.
    block_nop_outputs preserve lr bb SUBSET
    set (FLAT (MAP (\inst. inst.inst_outputs) bb.bb_instructions))
Proof
  rpt gen_tac >>
  simp[pred_setTheory.SUBSET_DEF] >> rpt strip_tac >>
  gvs[block_nop_outputs_def, LET_THM,
      listTheory.MEM_FLAT, indexedListsTheory.MEM_MAPi] >>
  pop_assum mp_tac >> IF_CASES_TAC >> gvs[] >>
  strip_tac >>
  simp[listTheory.MEM_MAP] >>
  metis_tac[listTheory.EL_MEM]
QED

(* single_pass_nop_outputs preserve are a subset of fn_all_outputs *)
Theorem nop_outputs_subset_all_outputs:
  !fn. single_pass_nop_outputs preserve fn SUBSET fn_all_outputs fn
Proof
  rw[single_pass_nop_outputs_def, fn_all_outputs_def, LET_THM,
     pred_setTheory.SUBSET_DEF] >>
  gvs[pred_setTheory.IN_BIGUNION, listTheory.MEM_MAP] >>
  rename1 `MEM bb fn.fn_blocks` >>
  mp_tac (Q.SPECL
    [`protect_liveness fn (remove_unused_phi_vars fn) (liveness_analyze fn)`,
     `bb`] block_nop_outputs_subset_block_outputs) >>
  rw[pred_setTheory.SUBSET_DEF] >>
  first_x_assum drule >> strip_tac >>
  gvs[listTheory.MEM_FLAT, listTheory.MEM_MAP] >>
  metis_tac[listTheory.MEM_FLAT, listTheory.MEM_MAP]
QED

(* remove_unused_inst_with preserve outputs: either same or empty *)
Theorem remove_unused_inst_outputs[local]:
  !live inst.
    (remove_unused_inst_with preserve live inst).inst_outputs = inst.inst_outputs \/
    (remove_unused_inst_with preserve live inst).inst_outputs = []
Proof
  rpt gen_tac >>
  qspecl_then [`live`, `inst`] strip_assume_tac remove_unused_inst_cases >>
  gvs[mk_nop_inst_def]
QED

(* remove_unused_block_with preserve outputs are subset of original block outputs *)
Theorem remove_unused_block_outputs_subset[local]:
  !lr bb.
    set (FLAT (MAP (\inst. inst.inst_outputs)
      (remove_unused_block_with preserve lr bb).bb_instructions)) SUBSET
    set (FLAT (MAP (\inst. inst.inst_outputs) bb.bb_instructions))
Proof
  rpt gen_tac >>
  simp[pred_setTheory.SUBSET_DEF] >> rpt strip_tac >>
  gvs[remove_unused_block_with_def, LET_THM,
      listTheory.MEM_FLAT, listTheory.MEM_MAP,
      indexedListsTheory.MEM_MAPi] >>
  rename1 `n < LENGTH bb.bb_instructions` >>
  qpat_x_assum `MEM x _` mp_tac >>
  simp[remove_unused_inst_with_def] >>
  rpt (IF_CASES_TAC >> simp[mk_nop_inst_def]) >>
  metis_tac[listTheory.EL_MEM]
QED

(* clear_nops_block outputs are subset of original block outputs *)
Theorem clear_nops_block_outputs_subset[local]:
  !bb.
    set (FLAT (MAP (\inst. inst.inst_outputs)
      (clear_nops_block bb).bb_instructions)) SUBSET
    set (FLAT (MAP (\inst. inst.inst_outputs) bb.bb_instructions))
Proof
  rw[clear_nops_block_def, pred_setTheory.SUBSET_DEF,
     listTheory.MEM_FLAT, listTheory.MEM_MAP, listTheory.MEM_FILTER] >>
  metis_tac[]
QED

(* rusp outputs are subset of original outputs *)
Theorem rusp_all_outputs_subset:
  !fn. fn_all_outputs (remove_unused_single_pass_with preserve fn) SUBSET fn_all_outputs fn
Proof
  gen_tac >>
  simp[fn_all_outputs_def, pred_setTheory.SUBSET_DEF] >>
  rpt strip_tac >>
  fs[remove_unused_single_pass_with_def, LET_THM,
     clear_nops_function_def,
     passTransformTheory.function_map_transform_def,
     listTheory.MEM_FLAT, listTheory.MEM_MAP, listTheory.MAP_MAP_o,
     combinTheory.o_DEF] >>
  rename1 `MEM bbo _.fn_blocks` >>
  `MEM x (FLAT (MAP (\inst. inst.inst_outputs) bbo.bb_instructions))` by (
    gvs[] >>
    imp_res_tac (SRULE [pred_setTheory.SUBSET_DEF] clear_nops_block_outputs_subset) >>
    imp_res_tac (SRULE [pred_setTheory.SUBSET_DEF] remove_unused_block_outputs_subset)) >>
  simp[listTheory.MEM_FLAT, listTheory.MEM_MAP] >>
  metis_tac[]
QED

(* SSA outputs uniqueness: same output variable → same (block, position).
   Combines all_distinct_flat_map_unique (cross-block) with
   all_distinct_outputs_unique_pos (within-block). *)
Theorem ssa_form_position:
  !fn bb1 n bb2 m v.
    ssa_form fn /\
    MEM bb1 fn.fn_blocks /\ n < LENGTH bb1.bb_instructions /\
    MEM v (EL n bb1.bb_instructions).inst_outputs /\
    MEM bb2 fn.fn_blocks /\ m < LENGTH bb2.bb_instructions /\
    MEM v (EL m bb2.bb_instructions).inst_outputs ==>
    bb1 = bb2 /\ n = m
Proof
  rpt gen_tac >> strip_tac >>
  (* Cross-block: bb1 = bb2 *)
  `bb1 = bb2` by (
    mp_tac (Q.ISPECL [
      `fn.fn_blocks`,
      `\(bb:basic_block). FLAT (MAP (\(i:instruction). i.inst_outputs) bb.bb_instructions)`, `bb1:basic_block`, `bb2:basic_block`, `v:string`
    ] venomFnInstsProofsTheory.all_distinct_flat_map_unique) >>
    (impl_tac >- (
      drule ssa_form_per_block >> simp[] >> strip_tac >>
      simp[listTheory.MEM_FLAT, listTheory.MEM_MAP] >>
      metis_tac[listTheory.EL_MEM])) >>
    simp[]) >>
  fs[] >>
  (* Within-block: n = m *)
  irule all_distinct_outputs_unique_pos >>
  qexistsl_tac [`bb1.bb_instructions`, `v`] >> simp[] >>
  irule all_distinct_outputs_block >>
  qexists_tac `fn.fn_blocks` >> simp[] >>
  fs[ssa_form_def, fn_insts_def]
QED

(* NOP'd instruction outputs are removed by rusp.
   Key insight: SSA uniqueness means each variable is defined at exactly one
   (block, position). If that position is NOP'd, no other instruction defines
   the variable, so it disappears from all outputs. *)
Theorem nop_outputs_not_in_rusp:
  !fn v. wf_function fn /\ ssa_form fn /\
         v IN single_pass_nop_outputs preserve fn ==>
         v NOTIN fn_all_outputs (remove_unused_single_pass_with preserve fn)
Proof
  rpt gen_tac >> strip_tac >>
  (* Step 1: Extract NOP'd position (bb, n) from single_pass_nop_outputs preserve *)
  fs[single_pass_nop_outputs_def, LET_THM] >>
  gvs[pred_setTheory.IN_BIGUNION, listTheory.MEM_MAP] >>
  rename1 `MEM bb _.fn_blocks` >>
  fs[block_nop_outputs_def, LET_THM] >>
  gvs[listTheory.MEM_FLAT, indexedListsTheory.MEM_MAPi] >>
  qpat_x_assum `MEM v _` mp_tac >> IF_CASES_TAC >> gvs[] >> strip_tac >>
  rename1 `n < LENGTH bb.bb_instructions` >>
  (* Step 2: Proof by contradiction — assume v ∈ fn_all_outputs(rusp fn) *)
  SPOSE_NOT_THEN ASSUME_TAC >>
  fs[fn_all_outputs_def, remove_unused_single_pass_with_def, LET_THM,
     clear_nops_function_def,
     passTransformTheory.function_map_transform_def,
     listTheory.MAP_MAP_o, combinTheory.o_DEF,
     listTheory.MEM_FLAT, listTheory.MEM_MAP] >>
  rename1 `MEM bb' _.fn_blocks` >>
  (* Step 3: v appears in some transformed block outputs — extract position m *)
  gvs[clear_nops_block_def, listTheory.MEM_FILTER,
      remove_unused_block_with_def, LET_THM,
      indexedListsTheory.MEM_MAPi, listTheory.MEM_FLAT, listTheory.MEM_MAP] >>
  rename1 `m < LENGTH bb'.bb_instructions` >>
  (* Step 4: Outputs of transformed inst are either original or [].
     Since v ∈ outputs, must be original. *)
  `(remove_unused_inst_with preserve
      (live_after_at
         (protect_liveness fn (remove_unused_phi_vars fn) (liveness_analyze fn))
         bb'.bb_label m (LENGTH bb'.bb_instructions))
      (EL m bb'.bb_instructions)).inst_outputs =
    (EL m bb'.bb_instructions).inst_outputs` by (
    mp_tac (Q.SPECL [
      `live_after_at
         (protect_liveness fn (remove_unused_phi_vars fn) (liveness_analyze fn))
         bb'.bb_label m (LENGTH bb'.bb_instructions)`,
      `EL m bb'.bb_instructions`] remove_unused_inst_outputs) >>
    strip_tac >> gvs[]) >>
  (* So v ∈ (EL m bb'.bb_instructions).inst_outputs *)
  fs[] >>
  (* Step 5: Position uniqueness — bb = bb' ∧ n = m *)
  (`bb = bb' /\ n = m` by
    metis_tac[ssa_form_position]) >>
  gvs[] >>
  (* Step 6: Contradiction — same remove_unused_inst_with preserve call, but NOP'd (step 1)
     says is_removable ∧ dead, while kept (step 4) says it returns original. *)
  qpat_x_assum `_ = (EL n bb.bb_instructions).inst_outputs` mp_tac >>
  simp[remove_unused_inst_with_def] >>
  rpt (IF_CASES_TAC >> gvs[mk_nop_inst_def]) >>
  simp[mk_nop_inst_def] >>
  metis_tac[listTheory.MEM]
QED

(* Two functions that differ only by NOP replacement of a dead ASSIGN.
   This demonstrates that pass_correct {} (which requires ALL variables
   to agree at termination) is too strong for remove_unused, because
   NOP'd variables retain their old values in the transformed program. *)

(* Original: ASSIGN v1 := 42, then STOP *)
Definition cx_ru_fn1_def:
  cx_ru_fn1 = mk_raw_function "test_fn"
    [basic_block "entry"
      [instruction 0 ASSIGN [Lit 42w] ["v1"] NONE NONE;
       instruction 1 STOP [] [] NONE NONE]]
End

(* Transformed: NOP (v1 assignment removed), then STOP *)
Definition cx_ru_fn2_def:
  cx_ru_fn2 = mk_raw_function "test_fn"
    [basic_block "entry"
      [instruction 0 NOP [] [] NONE NONE;
       instruction 1 STOP [] [] NONE NONE]]
End

(* fn_cfg_edge implies cfg_succs_of membership under wf_function *)
Theorem fn_cfg_edge_cfg_succs:
  !fn a b.
    wf_function fn /\ fn_cfg_edge fn a b ==>
    MEM b (cfg_succs_of (cfg_analyze fn) a)
Proof
  rw[fn_cfg_edge_def] >>
  irule (SIMP_RULE (srw_ss()) [LET_THM]
    cfgHelpersTheory.bb_succs_in_cfg_succs) >>
  fs[wf_function_def]
QED
