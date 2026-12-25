(*
 * Memmerging — Block/Function Transform
 *
 * Applies scan results to transform a basic block.
 * For each copy group:
 *   - Last instruction (by block position) becomes the bulk copy
 *   - Earlier instructions become NOPs (if safe per DFG use analysis)
 * For memzero groups:
 *   - 32-byte → mstore(0, dst)
 *   - Larger → calldatacopy(len, calldatasize, dst)
 * For dload pairs:
 *   - dload+mstore → dloadbytes(32, src, dst), dload → NOP
 *
 * TOP-LEVEL:
 *   transform_dload_inst     — rewrite either end of a selected DLOAD pair
 *   transform_block          — apply the four local merging phases
 *   transform_function_with  — update DLOAD pairs globally, then each block
 *   transform_function       — instantiate the ordered function traversal
 *
 * Models concrete memory.
 *)

Theory mmTransform
Ancestors
  mmScan passTransform

(* ===== Instruction builders ===== *)

Definition mk_nop_from_def:
  mk_nop_from inst =
    inst with <| inst_opcode := NOP;
                 inst_operands := [];
                 inst_outputs := [] |>
End

(* Build bulk copy: operand order [dst, src, size] matches our semantics. *)
Definition mk_bulk_copy_inst_def:
  mk_bulk_copy_inst mode inst cg =
    inst with <| inst_opcode := mode_copy_opcode mode;
                 inst_operands :=
                   [Lit (n2w cg.cg_dst);
                    Lit (n2w cg.cg_src);
                    Lit (n2w cg.cg_length)];
                 inst_outputs := [] |>
End

(* Semantic order: MSTORE [addr; val] *)
Definition mk_zero_store_inst_def:
  mk_zero_store_inst inst dst =
    inst with <| inst_opcode := MSTORE;
                 inst_operands := [Lit (n2w dst); Lit 0w];
                 inst_outputs := [] |>
End

Definition mk_dloadbytes_inst_def:
  mk_dloadbytes_inst inst src dst =
    inst with <| inst_opcode := DLOADBYTES;
                 inst_operands := [dst; src; Lit 32w];
                 inst_outputs := [] |>
End

(* ===== Copy group ID extraction ===== *)

(* Sort instruction IDs by their position in the block.
   Python: copy.insts.sort(key=bb.instructions.index) *)
Definition sort_ids_by_block_def:
  sort_ids_by_block block_insts ids =
    let id_order = MAP (\inst. inst.inst_id) block_insts in
    FILTER (\id. MEM id ids) id_order
End

(* Pin ID: load feeding the representative mstore when the rep is kept
   (32-byte, not DloadMerge). Python: pin_inst logic in _flush_copies.
   When the representative is a kept mstore, its value-producing load
   must NOT be nop'd even if all uses are "within group". *)
Definition rep_pin_id_def:
  rep_pin_id dfg mode rep_id cg =
    if cg.cg_length = 32 /\ mode <> DloadMerge then
      case dfg_get_inst_by_id dfg rep_id of
        SOME rep_inst =>
          (* Semantic order: MSTORE [addr; val] — val is operand [1] *)
          (case rep_inst.inst_operands of
            [_; Var v] =>
              (case dfg_get_def dfg v of
                 SOME load_inst => SOME load_inst.inst_id
               | NONE => NONE)
          | _ => NONE)
      | NONE => NONE
    else NONE
End

(* IDs to NOP: all but last (by block position) in each group.
   Loads are only nop'd if safe (all uses within group) AND not pinned.
   Python: copy.insts[:-1] filtering in _flush_copies.
   MUST use sort_ids_by_block to match rep_of_group's ordering. *)
Definition nop_ids_of_group_def:
  nop_ids_of_group dfg mode block_insts cg =
    let sorted = sort_ids_by_block block_insts cg.cg_inst_ids in
    case REVERSE sorted of
      [] => []
    | rep_id :: earlier =>
        let pin = rep_pin_id dfg mode rep_id cg in
        FILTER (\id.
          (* Pinned loads must not be nop'd *)
          pin <> SOME id /\
          (case dfg_get_inst_by_id dfg id of
            SOME inst =>
              if inst.inst_opcode = mode_load_opcode mode then
                (* Load: only nop if all uses are within group *)
                case inst.inst_outputs of
                  [out_var] => load_safe_to_nop dfg out_var cg.cg_inst_ids
                | _ => T
              else T  (* Non-load (store): always nop *)
          | NONE => T))
        (REVERSE earlier)
End

Definition nop_ids_of_groups_def:
  nop_ids_of_groups dfg mode block_insts groups =
    FLAT (MAP (nop_ids_of_group dfg mode block_insts) groups)
End

(* Representative ID for each group: the LAST by block position.
   Python: inst = copy.insts[-1] after sorting by bb.instructions.index *)
Definition rep_of_group_def:
  rep_of_group block_insts cg =
    let sorted = sort_ids_by_block block_insts cg.cg_inst_ids in
    case REVERSE sorted of
      [] => NONE
    | last_id :: _ => SOME (last_id, cg)
End

Definition rep_map_of_groups_def:
  rep_map_of_groups block_insts groups =
    MAP THE (FILTER IS_SOME (MAP (rep_of_group block_insts) groups))
End

(* ===== Apply transform to instruction list ===== *)

(* Build an mload instruction reading from an address.
   Used when downsizing a 32-byte copy to mload+mstore (smaller bytecode).
   Python: val = self.updater.add_before(inst, load_opcode, [IRLiteral(copy.src)])
   We reuse the inst_id for the load since the original instruction is replaced. *)
Definition mk_load_inst_def:
  mk_load_inst mode inst src_addr out_var =
    inst with <| inst_opcode := mode_load_opcode mode;
                 inst_operands := [Lit (n2w src_addr)];
                 inst_outputs := [out_var] |>
End

(* Build mstore using the loaded value.
   Semantic order: MSTORE [addr; val]. *)
Definition mk_mstore_from_load_def:
  mk_mstore_from_load inst dst_addr load_var =
    inst with <| inst_opcode := MSTORE;
                 inst_operands := [Lit (n2w dst_addr); Var load_var];
                 inst_outputs := [] |>
End

(* Transform one instruction for a merge mode.
   Returns a LIST to allow inserting mload before mstore when
   downsizing a 32-byte copy (Python: updater.add_before).
   Python: _flush_copies logic applied per-instruction *)
Definition apply_groups_inst_def:
  apply_groups_inst mode nop_set rep_map inst =
    if MEM inst.inst_id nop_set then
      [mk_nop_from inst]
    else
      case ALOOKUP rep_map inst.inst_id of
        SOME cg =>
          if cg.cg_length <> 32 then
            [mk_bulk_copy_inst mode inst cg]
          else if mode = DloadMerge then
            [mk_bulk_copy_inst mode inst cg]
          else if inst.inst_opcode = MSTORE then
            [inst]  (* 32-byte mstore: keep original mload+mstore *)
          else
            (* 32-byte non-mstore (e.g. mcopy): downsize to mload+mstore.
               Python: val = add_before(inst, load_opcode, [src]);
                       update(inst, "mstore", [val, dst])
               Uses a fresh variable name derived from inst_id. *)
            let load_var = STRCAT "__mm_load_" (num_to_dec_string inst.inst_id) in
            [mk_load_inst mode inst cg.cg_src load_var;
             mk_mstore_from_load inst cg.cg_dst load_var]
      | NONE => [inst]
End

(* ===== Block-level transforms ===== *)

Definition mm_replace_dfg_insts_def:
  mm_replace_dfg_insts dfg old_insts new_insts =
    let dfg' = FOLDL (\g inst.
      let g' = FOLDL (\a v. dfg_remove_use a v inst.inst_id)
                  g (operand_vars inst.inst_operands) in
      FOLDL dfg_remove_def g' inst.inst_outputs) dfg old_insts in
    FOLDL dfg_add_inst dfg' new_insts
End

(* Rewrite the representative before deciding which loads still have users.
   Each later group sees the DFG left by the preceding groups. *)
Definition mm_apply_copy_group_def:
  mm_apply_copy_group apply mode (insts, dfg, st) cg =
    case FIND (\i. MEM i.inst_id cg.cg_inst_ids) (REVERSE insts) of
      NONE => (insts, dfg, st)
    | SOME rep =>
        let (replacement, st') = apply mode [(rep.inst_id, cg)] st rep in
        let dfg' = mm_replace_dfg_insts dfg [rep] replacement in
        let nop_ids = nop_ids_of_group dfg' mode insts cg in
        let removed = FILTER (\i. MEM i.inst_id nop_ids) insts in
        let insts' = FLAT (MAP (\i.
          if i.inst_id = rep.inst_id then replacement
          else if MEM i.inst_id nop_ids then [mk_nop_from i]
          else [i]) insts) in
        (insts', mm_replace_dfg_insts dfg' removed (MAP mk_nop_from removed),
         st')
End

Definition mm_transform_mode_def:
  mm_transform_mode apply mode (bb, dfg, st) =
    let groups = (scan_block dfg mode bb).ss_flushed in
    let (insts, dfg', st') =
      FOLDL (mm_apply_copy_group apply mode) (bb.bb_instructions, dfg, st)
        groups in
    (bb with bb_instructions := insts, dfg', st')
End

Definition transform_block_mode_def:
  transform_block_mode dfg mode bb =
    FST (mm_transform_mode
      (\m reps st inst. (apply_groups_inst m [] reps inst, st))
      mode (bb, dfg, ()))
End

(* Memzero transform.
   Python: _optimize_memzero *)
(* Fresh variable name for calldatasize output in memzero.
   Uses the inst_id to generate a unique name. *)
Definition fresh_calldatasize_var_def:
  fresh_calldatasize_var (id:num) = STRCAT "__mz_cds_" (num_to_dec_string id)
End

(* Build a calldatasize instruction producing a fresh variable. *)
Definition mk_calldatasize_inst_def:
  mk_calldatasize_inst inst_id =
    <| inst_id := inst_id;
       inst_opcode := CALLDATASIZE;
       inst_operands := [];
       inst_outputs := [fresh_calldatasize_var inst_id];
       inst_error_msg := NONE; inst_alloc_pin := NONE |>
End

(* Build a calldatacopy that uses the calldatasize variable as src offset.
   Operand order: CALLDATACOPY [dst_offset; src_offset; size] *)
Definition mk_memzero_calldatacopy_def:
  mk_memzero_calldatacopy inst cg cds_var =
    inst with <| inst_opcode := CALLDATACOPY;
                 inst_operands :=
                   [Lit (n2w cg.cg_dst);
                    Var cds_var;
                    Lit (n2w cg.cg_length)];
                 inst_outputs := [] |>
End

(* Per-instruction transform for memzero. Returns a LIST to allow
   inserting calldatasize instruction before calldatacopy. *)
Definition apply_memzero_inst_def:
  apply_memzero_inst nop_set rep_map inst =
    if MEM inst.inst_id nop_set then
      [mk_nop_from inst]
    else
      case ALOOKUP rep_map inst.inst_id of
        SOME cg =>
          if cg.cg_length = 32 then
            [mk_zero_store_inst inst cg.cg_dst]
          else
            (* Larger: insert calldatasize instruction, then calldatacopy.
               Python: calldatasize = self.updater.add_before(inst, ...) *)
            let cds_id = inst.inst_id in
            let cds_var = fresh_calldatasize_var cds_id in
            [mk_calldatasize_inst cds_id;
             mk_memzero_calldatacopy inst cg cds_var]
      | NONE => [inst]
End

(* Memzero keeps the last instruction in copy merge order. *)
Definition memzero_group_edits_def:
  memzero_group_edits groups =
    FOLDL (\(nops, reps) cg.
      case REVERSE cg.cg_inst_ids of
        [] => (nops, reps)
      | id :: earlier => (REVERSE earlier ++ nops, (id, cg) :: reps))
      ([], []) groups
End

Definition transform_block_memzero_def:
  transform_block_memzero dfg bb =
    let (nop_set, rep_map) =
      memzero_group_edits (scan_block_memzero dfg bb).mz_flushed in
    bb with bb_instructions :=
      FLAT (MAP (apply_memzero_inst nop_set rep_map) bb.bb_instructions)
End

(* Apply the pairs discovered in the block currently being visited.
   The caller applies this update to every block, including visited ones. *)
Definition transform_dload_inst_def:
  transform_dload_inst pairs inst =
    if EXISTS (\dp. dp.dp_dload_id = inst.inst_id) pairs then
      mk_nop_from inst
    else case FIND (\dp. dp.dp_mstore_id = inst.inst_id) pairs of
      SOME dp => mk_dloadbytes_inst inst dp.dp_src dp.dp_dst
    | NONE => inst
End

Definition transform_block_dload_def:
  transform_block_dload pairs bb =
    bb with bb_instructions := MAP (transform_dload_inst pairs) bb.bb_instructions
End

(* ===== Full transform: all sub-passes composed ===== *)

Definition mm_transform_block_def:
  mm_transform_block memzero apply dfg st bb =
    let (zeroed, st') = memzero dfg st bb in
    let dfg' = mm_replace_dfg_insts dfg bb.bb_instructions
                 zeroed.bb_instructions in
    let (out, _, st'') =
      FOLDL (\acc mode. mm_transform_mode apply mode acc)
        (zeroed, dfg', st') [CalldataMerge; DloadMerge; Mem2Mem] in
    (out, st'')
End

Definition transform_block_def:
  transform_block dfg bb =
    FST (mm_transform_block
      (\g st b. (transform_block_memzero g b, st))
      (\mode reps st inst. (apply_groups_inst mode [] reps inst, st))
      dfg () bb)
End

(* ===== Function-level transform ===== *)

Definition mm_dload_multi_inst_def:
  mm_dload_multi_inst dload_id store_id old_var src dst id out_var inst =
    if inst.inst_id = dload_id then [mk_nop_from inst]
    else if inst.inst_id = store_id then
      [mk_dloadbytes_inst (inst with inst_id := id) src dst;
       inst with <| inst_opcode := MLOAD;
                    inst_operands := [dst]; inst_outputs := [out_var] |>]
    else
      [inst with inst_operands :=
         MAP (\op. if op = Var old_var then Var out_var else op)
             inst.inst_operands]
End

Definition mm_merge_dload_def:
  mm_merge_dload fresh index (fn, st) inst_id =
    let dfg = dfg_build_function fn in
    case dfg_get_inst_by_id dfg inst_id of
      NONE => (fn, st)
    | SOME inst =>
        case find_dload_mstore_pair dfg inst of
          SOME dp =>
            (fn with fn_blocks := MAP (transform_block_dload [dp]) fn.fn_blocks,
             st)
        | NONE =>
            case (inst.inst_operands, inst.inst_outputs) of
              ([src], [out_var]) =>
                (case dfg_get_uses dfg out_var of
                   _ :: _ :: _ =>
                     (case FIND (\i. MEM out_var (operand_vars i.inst_operands))
                             (EL index fn.fn_blocks).bb_instructions of
                        NONE => (fn, st)
                      | SOME store =>
                          (case dload_store_destination out_var store of
                             NONE => (fn, st)
                           | SOME dst =>
                               let (id, new_var, st') = fresh store st in
                               let rewrite = mm_dload_multi_inst inst_id
                                 store.inst_id out_var src dst id new_var in
                               (fn with fn_blocks := MAP (\bb.
                                  bb with bb_instructions :=
                                    FLAT (MAP rewrite bb.bb_instructions))
                                  fn.fn_blocks, st')))
                 | _ => (fn, st))
            | _ => (fn, st)
End

(* Python visits blocks in stored order. A DLOAD can update a store in
   an earlier block; that block is not rescanned. Share this traversal
   between the plain transform and the supply-threaded transform. *)
Definition transform_function_with_def:
  transform_function_with fresh block_transform state fn =
    FOLDL (\(current, st) index.
      if index < LENGTH current.fn_blocks then
          let bb = EL index current.fn_blocks in
          let dloads = FILTER (\i. i.inst_opcode = DLOAD) bb.bb_instructions in
          let (updated, st') = FOLDL (mm_merge_dload fresh index) (current, st)
            (MAP (\i. i.inst_id) dloads) in
          case block_transform (dfg_build_function updated) st'
                 (EL index updated.fn_blocks) of
            (bb', st') =>
              (updated with fn_blocks :=
                 LUPDATE bb' index updated.fn_blocks, st')
      else (current, st))
      (fn, state) (COUNT_LIST (LENGTH fn.fn_blocks))
End

Definition transform_function_def:
  transform_function fn =
    let next_id = SUC (FOLDL (\highest inst. MAX highest inst.inst_id)
                         0 (fn_insts fn)) in
    FST (transform_function_with
      (\_ id. (id, STRCAT "__mm_dload_" (num_to_dec_string id), SUC id))
      (\dfg id bb. (transform_block dfg bb, id)) next_id fn)
End
