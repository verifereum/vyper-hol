(*
 * Remove Unused Variables — Definitions
 *
 * Upstream: vyperlang/vyper@b7db6bb9f (sunset MSIZE, add MEMTOP, #4909)
 *
 * Ports vyper/venom/passes/remove_unused_variables.py to HOL4.
 *
 * Removes instructions that produce outputs never used, provided
 * the instruction is not volatile and not a terminator.
 *
 * Approach: Python's worklist.
 *   1. Start from every instruction with an output, the last one first
 *   2. NOP a removable instruction none of whose outputs is read, and put
 *      the remaining readers of its operands on the list
 *   3. Clear NOPs once the list is empty
 *
 * After MSIZE sunset (#4909): msize_fence machinery removed.
 * MEMTOP reads Eff_MEMORY, which conflicts with volatile memory-writers
 * via effects_independent. is_removable (which excludes is_volatile)
 * already prevents removing instructions that MEMTOP could observe.
 *
 * TOP-LEVEL:
 *   remove_unused_inst     — per-instruction transform (given live set)
 *   remove_unused_function — function-level transform
 *)

Theory removeUnusedDefs
Libs
  pred_setLib
Ancestors
  passTransform livenessDefs passSharedDefs venomEffects cfgDefs

(* ===== Per-instruction transform ===== *)

(* Stateful removable opcodes whose effects must be preserved even when all
   of their outputs are dead. *)
Definition remove_unused_must_preserve_op_def:
  remove_unused_must_preserve_op op <=>
    op = DALLOCA \/ op = SETFMP
End

(* Transform given the set of live variables after this instruction.
   If the instruction is removable and none of its outputs are live,
   replace with NOP. *)
Definition remove_unused_inst_def:
  remove_unused_inst (live : string list) inst =
    if remove_unused_must_preserve_op inst.inst_opcode then inst
    else if ~is_removable inst then inst
    else if EVERY (\v. ~MEM v live) inst.inst_outputs
    then mk_nop_inst inst
    else inst
End

(* ===== Liveness query ===== *)

(* Query live-after for instruction at index idx.
   live_vars_at returns live_before, so:
   - for non-last instructions: live_after[idx] = live_before[idx+1]
   - for last instruction: live_after = block out_vars *)
Definition live_after_at_def:
  live_after_at lr lbl idx n_insts =
    if idx + 1 < n_insts then live_vars_at lr lbl (idx + 1)
    else live_vars_at lr lbl n_insts
End



(* ===== Function-level transform ===== *)

(* Python's DFG worklist keeps every input of a surviving PHI live.  Canonical
   operand-keyed edge liveness alone does not express that global use relation:
   different incoming variables may share one positional PHI slot.  Protect
   the current pass's PHI inputs; once a dead PHI is removed, the next pass no
   longer protects its inputs, matching the worklist fixpoint. *)
Definition remove_unused_phi_vars_def:
  remove_unused_phi_vars fn =
    FLAT (MAP (\bb.
      FLAT (MAP (\inst.
        if inst.inst_opcode = PHI then phi_value_vars inst.inst_operands
        else [])
        bb.bb_instructions))
      fn.fn_blocks)
End

Definition protected_liveness_points_def:
  protected_liveness_points fn protected (lr : string list df_state) =
    FLAT (MAP (\bb.
      GENLIST (\idx. ((bb.bb_label,idx),
                      protected ++ live_vars_at lr bb.bb_label idx))
              (SUC (LENGTH bb.bb_instructions)))
      fn.fn_blocks)
End

Definition protect_liveness_def:
  protect_liveness fn protected (lr : string list df_state) =
    lr with ds_inst :=
      lr.ds_inst |++ protected_liveness_points fn protected lr
End

Definition remove_unused_block_def:
  remove_unused_block lr bb =
    let n = LENGTH bb.bb_instructions in
    bb with bb_instructions :=
      MAPi (\idx inst.
        remove_unused_inst (live_after_at lr bb.bb_label idx n) inst)
        bb.bb_instructions
End

(* Single pass: transform + clear NOPs *)
Definition remove_unused_single_pass_def:
  remove_unused_single_pass fn =
    let lr = protect_liveness fn (remove_unused_phi_vars fn)
              (liveness_analyze fn) in
    clear_nops_function
      (function_map_transform
        (\bb. remove_unused_block lr bb)
        fn)
End

Triviality remove_unused_inst_changed:
  remove_unused_inst live inst <> inst ==>
  remove_unused_inst live inst = mk_nop_inst inst /\ inst.inst_outputs <> []
Proof
  rw[remove_unused_inst_def, is_removable_def] >> gvs[]
QED

Triviality fn_insts_map_transform:
  fn_insts (function_map_transform (block_map_transform f) fn) =
  MAP f (fn_insts fn)
Proof
  simp[venomInstTheory.fn_insts_def, function_map_transform_def] >>
  qspec_tac (`fn.fn_blocks`, `bbs`) >>
  Induct >> simp[venomInstTheory.fn_insts_blocks_def, block_map_transform_def]
QED

Triviality length_filter_map_lt:
  !l. (!x. P (f x) ==> P x) /\ MEM y l /\ P y /\ ~P (f y) ==>
      LENGTH (FILTER P (MAP f l)) < LENGTH (FILTER P l)
Proof
  Induct >> rw[] >> gvs[] >>
  `LENGTH (FILTER P (MAP f l)) <= LENGTH (FILTER P l)` suffices_by simp[] >>
  qpat_x_assum `!x. _` mp_tac >> rpt (pop_assum kall_tac) >>
  strip_tac >> Induct_on `l` >> rw[] >> res_tac >> simp[]
QED

Triviality map_id_on:
  !l. (!x. MEM x l ==> f x = x) ==> MAP f l = l
Proof
  Induct >> simp[]
QED

Triviality filter_foldl_pushed:
  !vs work.
    FILTER (\i. ~MEM i l)
      (FOLDL (\work v. REVERSE (FILTER (\i. MEM v (inst_uses i) /\ ~MEM i work) l) ++ work)
             work vs) =
    FILTER (\i. ~MEM i l) work
Proof
  Induct >> simp[listTheory.FILTER_APPEND_DISTRIB, rich_listTheory.FILTER_REVERSE,
                     rich_listTheory.FILTER_FILTER] >>
  simp[listTheory.FILTER_EQ_NIL, listTheory.EVERY_MEM]
QED

(* Python's worklist. The head of the list is the instruction Python pops next,
   the member added last. An instruction none of whose outputs is read anywhere
   in the function becomes a NOP; the instructions that still read one of its
   operands are then added, in program order, unless already on the list. *)
Definition remove_unused_iterate_def:
  remove_unused_iterate fn [] = fn /\
  remove_unused_iterate fn (inst::work) =
    let inst' = remove_unused_inst (fn_used_vars fn) inst in
      if inst' = inst then remove_unused_iterate fn work
      else
        let fn' = function_map_transform
                    (block_map_transform (\i. if i = inst then inst' else i)) fn in
          remove_unused_iterate fn'
            (FOLDL
               (\work v.
                  REVERSE (FILTER (\i. MEM v (inst_uses i) /\ ~MEM i work)
                                  (fn_insts fn')) ++ work)
               work (ordered_inst_uses inst))
Termination
  WF_REL_TAC `inv_image ($< LEX $< LEX $<)
    (\(fn,work). (LENGTH (FILTER (\i. i.inst_outputs <> []) (fn_insts fn)),
                  LENGTH (FILTER (\i. ~MEM i (fn_insts fn)) work),
                  LENGTH work))` >>
  reverse (rpt strip_tac) >- rw[] >>
  drule remove_unused_inst_changed >> strip_tac >>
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

(* Start from the instructions with an output, in block and instruction order;
   the last one is popped first. *)
Definition remove_unused_function_def:
  remove_unused_function fn =
    clear_nops_function
      (remove_unused_iterate fn
         (REVERSE (FILTER (\inst. inst.inst_outputs <> []) (fn_insts fn))))
End

(* All instruction outputs across all blocks of a function. *)
Definition fn_all_outputs_def:
  fn_all_outputs fn =
    set (FLAT (MAP (\bb.
      FLAT (MAP (\inst. inst.inst_outputs) bb.bb_instructions))
      fn.fn_blocks))
End

(* Variables eliminated by remove_unused: outputs of NOP'd instructions.
   These are dead (no live use) — their values don't affect any
   observable behavior. The correctness theorem excludes them from
   state equivalence. *)
Definition remove_unused_eliminated_vars_def:
  remove_unused_eliminated_vars fn =
    fn_all_outputs fn DIFF fn_all_outputs (remove_unused_function fn)
End

Definition remove_unused_context_def:
  remove_unused_context ctx =
    ctx with ctx_functions := MAP remove_unused_function ctx.ctx_functions
End

(* All eliminated vars across all functions in a context.
   Covers callee Halt/Abort propagation: a callee's eliminated vars
   may appear in the Halt state, so the top-level relation must
   forgive differences in ANY function's eliminated vars. *)
Definition remove_unused_all_eliminated_def:
  remove_unused_all_eliminated ctx =
    BIGUNION (IMAGE remove_unused_eliminated_vars (set ctx.ctx_functions))
End
