(*
 * Base Pointer Analysis — Definitions
 *
 * Upstream: vyperlang/vyper@e1dead045 (sunset GEP, #4895)
 * Forward flow analysis: traces memory/storage pointers back to
 * their base allocation (alloca).
 *
 * TOP-LEVEL:
 *   ptr, offset_by, bp_normalize,
 *   bp_get_ptrs, bp_handle_inst, bp_process_block,
 *   bp_one_pass, bp_analyze,
 *   bp_ptr_from_op, bp_segment_from_ops,
 *   bp_get_write_location, bp_get_read_location
 *
 * Soundness specifications:
 *   ptr_matches_var, bp_ptr_sound, bp_phis_closed, bp_ptrs_bounded
 *
 * Completeness specification:
 *   bp_derives
 *
 * Helper:
 *   phi_operand_vars
 *
 * Divergences from Python:
 *   - allocation uses inst_id (num) instead of instruction object
 *   - var_to_mem is (string, ptr set) fmap (string keys, not IRVariable)
 *   - only the PHI result is unioned with its recorded set and normalised
 *     (_add_possible_ptrs). ALLOCA/ADD/SUB/ASSIGN results already hold at
 *     most one pointer per allocation, and their pointer sets only grow
 *     because they are computed from operands whose sets only grow.
 *   - get_write_location / get_read_location take bp_result as explicit arg
 *)

Theory basePtrDefs
Ancestors
  memLocDefs cfgDefs dfIterateDefs venomEffects venomState callLayoutDefs dfgDefs

(* ===== Pointer Type ===== *)

(* A pointer: base allocation + optional offset from base.
 * offset = NONE means offset is unknown/ambiguous. *)
Datatype:
  ptr = Ptr allocation (num option)
End

(* ===== Pointer Operations ===== *)

(* Offset a pointer by a given amount.
 * Exact when the sum fits in a word, unknown otherwise. *)
Definition offset_by_def:
  offset_by (Ptr alloc (SOME base)) (SOME n) =
    (if base + n < 2 ** 256 then Ptr alloc (SOME (base + n))
     else Ptr alloc NONE) ∧
  offset_by (Ptr alloc _) _ = Ptr alloc NONE
End

Theorem offset_by_dimword:
  (offset_by (Ptr alloc (SOME k)) (SOME n) =
     if k + n < dimword (:256) then Ptr alloc (SOME (k + n))
     else Ptr alloc NONE) /\
  offset_by (Ptr alloc (SOME k)) NONE = Ptr alloc NONE /\
  offset_by (Ptr alloc NONE) delta = Ptr alloc NONE
Proof
  `dimword (:256) = 2 ** 256` by
    REWRITE_TAC [wordsTheory.dimword_def, fcpLib.INDEX_CONV ``dimindex (:256)``] >>
  asm_rewrite_tac[offset_by_def]
QED

(* Subtract from a pointer's offset.
 * Matches Python offset_by(-delta) for SUB instructions.
 * Guarded: exact when offset ≥ delta, unknown otherwise
 * (negative offsets are meaningless for memory locations). *)
Definition sub_offset_by_def:
  sub_offset_by (Ptr alloc (SOME base)) (SOME n) =
    (if n ≤ base then Ptr alloc (SOME (base - n))
     else Ptr alloc NONE) /\
  sub_offset_by (Ptr alloc _) _ = Ptr alloc NONE
End

(* Base allocation and offset of a pointer *)
Definition ptr_base_def:
  ptr_base (Ptr a _) = a
End

Definition ptr_off_def:
  ptr_off (Ptr _ off) = off
End

(* Merge all pointers into one allocation: keep the offset if it is the
 * same for all of them, otherwise make it unknown.  Allocations stay in
 * first-seen order, so normalising a normalised set extended by pointers
 * it already covers gives the same list back.
 * Matches Python _normalize_ptrs. *)
Definition bp_normalize_def:
  bp_normalize (ptrs : ptr list) =
    MAP (λa. case nub (MAP ptr_off (FILTER (λp. ptr_base p = a) ptrs)) of
               [off] => Ptr a off
             | _ => Ptr a NONE)
        (REVERSE (nub (REVERSE (MAP ptr_base ptrs))))
End

(* Create a pointer from an alloca instruction *)
Definition ptr_from_alloca_def:
  ptr_from_alloca inst = Ptr (Allocation (inst.inst_id)) (SOME 0)
End

(* Pinned memory_location.py:28–30 classifies DALLOCA and BUMP as dynamic. *)
Definition allocation_is_dynamic_def:
  allocation_is_dynamic dfg (Allocation aid) <=>
    case dfg_get_inst_by_id dfg aid of
      SOME inst => MEM inst.inst_opcode [DALLOCA; BUMP]
    | NONE => F
End

(* ===== Analysis State ===== *)

(* Map from variable name to set of possible base pointers *)
Type bp_result = ``:(string, ptr list) fmap``

(* Lookup possible pointers for a variable. Empty set if not tracked. *)
Definition bp_get_ptrs_def:
  bp_get_ptrs (result : bp_result) v =
    case FLOOKUP result v of
      SOME ptrs => ptrs
    | NONE => []
End

(* ===== Transfer Function ===== *)

(* Pinned base_ptr_analysis.py:153–155 roots the first BUMP output. *)
Definition bp_inst_output_def:
  bp_inst_output inst =
    if inst.inst_opcode = BUMP then oHD inst.inst_outputs else inst_output inst
End

Theorem bp_inst_output_empty[simp]:
  inst.inst_outputs = [] ==> bp_inst_output inst = NONE
Proof
  simp[bp_inst_output_def, venomInstTheory.inst_output_def, listTheory.oHD_def]
QED

Theorem bp_inst_output_non_bump[simp]:
  inst.inst_opcode <> BUMP ==> bp_inst_output inst = inst_output inst
Proof
  simp[bp_inst_output_def]
QED

(* Process a single instruction, updating the pointer map.
 * Returns (changed, new_result).
 * Matches Python _handle_inst. *)
Definition bp_handle_inst_def:
  bp_handle_inst (result : bp_result) inst =
    case bp_inst_output inst of
      NONE => (F, result)
    | SOME out =>
        let original = bp_get_ptrs result out in
        let new_result =
          case inst.inst_opcode of
            (* alloca: fresh allocation at offset 0 *)
            ALLOCA => result |+ (out, [ptr_from_alloca inst])
            (* Pinned base_ptr_analysis.py:166–167 also roots DALLOCA. *)
          | DALLOCA => result |+ (out, [ptr_from_alloca inst])
          | BUMP => result |+ (out, [ptr_from_alloca inst])
            (* add/sub: pointer arithmetic. Matches Python (c58034a22).
             * HOL semantic order: [lhs; rhs].
             * Python stack order: rhs, lhs = inst.operands.
             * Exact offset when one side is pointer + other is literal.
             * Unknown offset when the other operand is a label or untracked variable.
             * SUB: only lhs can be pointer (ptr - offset). *)
          | ADD =>
              (case inst.inst_operands of
                 [Var lhs; Lit rhs] =>
                   let ptrs = bp_get_ptrs result lhs in
                   if ptrs ≠ [] then
                     result |+ (out, MAP (λp. offset_by p (SOME (w2n rhs))) ptrs)
                   else result
               | [Lit lhs; Var rhs] =>
                   let ptrs = bp_get_ptrs result rhs in
                   if ptrs ≠ [] then
                     result |+ (out, MAP (λp. offset_by p (SOME (w2n lhs))) ptrs)
                   else result
               | [Var lhs; Var rhs] =>
                   let p_lhs = bp_get_ptrs result lhs in
                   let p_rhs = bp_get_ptrs result rhs in
                   if p_lhs ≠ [] ∧ p_rhs = [] then
                     result |+ (out, MAP (λp. offset_by p NONE) p_lhs)
                   else if p_lhs = [] ∧ p_rhs ≠ [] then
                     result |+ (out, MAP (λp. offset_by p NONE) p_rhs)
                   else result
               | [Var lhs; Label _] =>
                   let ptrs = bp_get_ptrs result lhs in
                   if ptrs ≠ [] then
                     result |+ (out, MAP (λp. offset_by p NONE) ptrs)
                   else result
               | [Label _; Var rhs] =>
                   let ptrs = bp_get_ptrs result rhs in
                   if ptrs ≠ [] then
                     result |+ (out, MAP (λp. offset_by p NONE) ptrs)
                   else result
               | _ => result)
          | SUB =>
              (case inst.inst_operands of
                 [Var lhs; Lit rhs] =>
                   let ptrs = bp_get_ptrs result lhs in
                   if ptrs ≠ [] then
                     result |+ (out, MAP (λp. sub_offset_by p (SOME (w2n rhs))) ptrs)
                   else result
               | [Var lhs; Var rhs] =>
                   let p_lhs = bp_get_ptrs result lhs in
                   let p_rhs = bp_get_ptrs result rhs in
                   if p_lhs ≠ [] ∧ p_rhs = [] then
                     result |+ (out, MAP (λp. offset_by p NONE) p_lhs)
                   else result
               | [Var lhs; Label _] =>
                   let ptrs = bp_get_ptrs result lhs in
                   if ptrs ≠ [] then
                     result |+ (out, MAP (λp. offset_by p NONE) ptrs)
                   else result
               | _ => result)
            (* phi: union of the pointers of all operands and of the
             * recorded set, normalised.  The analysis is a dataflow over
             * the instruction list, so the PHI needs its own transfer even
             * though eval_phis executes PHIs at block entry. *)
          | PHI =>
              let vars = MAP SND (phi_pairs inst.inst_operands) in
              let all_ptrs = bp_normalize
                    (original ++ FLAT (MAP (bp_get_ptrs result) vars)) in
              if all_ptrs = [] then result
              else result |+ (out, all_ptrs)
            (* assign: propagate pointers from source variable *)
          | ASSIGN =>
              (case inst.inst_operands of
                 [Var src] => result |+ (out, bp_get_ptrs result src)
               | _ => result)
            (* all other opcodes: don't update pointer info *)
          | _ => result
        in
        let new_ptrs = bp_get_ptrs new_result out in
        (new_ptrs ≠ original, new_result)
End

(* ===== Block-Level Processing ===== *)

(* Process all instructions in a block, accumulating the result.
 * Returns (changed, result). *)
Definition bp_process_block_def:
  bp_process_block result [] = (F, result) ∧
  bp_process_block result (inst::insts) =
    let (c1, r1) = bp_handle_inst result inst in
    let (c2, r2) = bp_process_block r1 insts in
    (c1 ∨ c2, r2)
End

(* ===== Fixpoint Iteration ===== *)

(* One pass over all blocks in DFS pre-order.
 * Returns (changed, result).
 * A PHI operand that is not yet known on this pass contributes no
 * pointers; the next pass adds it.  The iteration terminates: each
 * variable maps to at most one pointer per allocation, a PHI's set only
 * grows, and an offset can only change from SOME n to NONE. *)
Definition bp_one_pass_aux_def:
  bp_one_pass_aux fn result [] = (F, result) ∧
  bp_one_pass_aux fn result (lbl::lbls) =
    case FIND (λbb. bb.bb_label = lbl) fn.fn_blocks of
      NONE => bp_one_pass_aux fn result lbls
    | SOME bb =>
        let (c1, r1) = bp_process_block result bb.bb_instructions in
        let (c2, r2) = bp_one_pass_aux fn r1 lbls in
        (c1 ∨ c2, r2)
End

Definition bp_one_pass_def:
  bp_one_pass fn order result =
    bp_one_pass_aux fn result order
End

(* Top-level analysis: iterate one-pass until fixpoint.
 * Uses df_iterate (WHILE-based). *)
Definition bp_analyze_def:
  bp_analyze cfg fn =
    let order = cfg.cfg_dfs_pre in
    let init : bp_result = FEMPTY in
    df_iterate (λr. SND (bp_one_pass fn order r)) init
End

(* ===== Completeness Specification ===== *)

(* v is derived from allocation a through the instructions satisfying P: an
 * allocation output, pointer arithmetic with a literal, label or untracked
 * variable, a copy, or a PHI operand. These are the edges
 * _handle_inst follows; an ADD or SUB of two tracked variables gets no
 * pointers in Python either, so it derives nothing.  The side condition on
 * the other operand refers to the analysis result bp. *)
Inductive bp_derives:
[~alloca:]
  (∀bp P inst out.
     P inst ∧ inst.inst_opcode = ALLOCA ∧ inst_output inst = SOME out ⇒
     bp_derives bp P out (Allocation inst.inst_id))
[~dalloca:]
  (∀bp P inst out.
     P inst ∧ inst.inst_opcode = DALLOCA ∧ inst_output inst = SOME out ⇒
     bp_derives bp P out (Allocation inst.inst_id))
[~bump:]
  (∀bp P inst out rest.
     P inst ∧ inst.inst_opcode = BUMP ∧ inst.inst_outputs = out :: rest ⇒
     bp_derives bp P out (Allocation inst.inst_id))
[~add_lit:]
  (∀bp P inst out x n a.
     P inst ∧ inst.inst_opcode = ADD ∧ inst_output inst = SOME out ∧
     (inst.inst_operands = [Var x; Lit n] ∨
      inst.inst_operands = [Lit n; Var x]) ∧
     bp_derives bp P x a ⇒ bp_derives bp P out a)
[~sub_lit:]
  (∀bp P inst out x n a.
     P inst ∧ inst.inst_opcode = SUB ∧ inst_output inst = SOME out ∧
     inst.inst_operands = [Var x; Lit n] ∧
     bp_derives bp P x a ⇒ bp_derives bp P out a)
[~add_label:]
  (∀bp P inst out x l a.
     P inst ∧ inst.inst_opcode = ADD ∧ inst_output inst = SOME out ∧
     (inst.inst_operands = [Var x; Label l] ∨
      inst.inst_operands = [Label l; Var x]) ∧
     bp_derives bp P x a ⇒ bp_derives bp P out a)
[~sub_label:]
  (∀bp P inst out x l a.
     P inst ∧ inst.inst_opcode = SUB ∧ inst_output inst = SOME out ∧
     inst.inst_operands = [Var x; Label l] ∧
     bp_derives bp P x a ⇒ bp_derives bp P out a)
[~add_var:]
  (∀bp P inst out x y a.
     P inst ∧ inst.inst_opcode = ADD ∧ inst_output inst = SOME out ∧
     (inst.inst_operands = [Var x; Var y] ∨
      inst.inst_operands = [Var y; Var x]) ∧
     bp_get_ptrs bp y = [] ∧
     bp_derives bp P x a ⇒ bp_derives bp P out a)
[~sub_var:]
  (∀bp P inst out x y a.
     P inst ∧ inst.inst_opcode = SUB ∧ inst_output inst = SOME out ∧
     inst.inst_operands = [Var x; Var y] ∧
     bp_get_ptrs bp y = [] ∧
     bp_derives bp P x a ⇒ bp_derives bp P out a)
[~assign:]
  (∀bp P inst out x a.
     P inst ∧ inst.inst_opcode = ASSIGN ∧ inst_output inst = SOME out ∧
     inst.inst_operands = [Var x] ∧
     bp_derives bp P x a ⇒ bp_derives bp P out a)
[~phi:]
  (∀bp P inst out x a.
     P inst ∧ inst.inst_opcode = PHI ∧ inst_output inst = SOME out ∧
     MEM x (MAP SND (phi_pairs inst.inst_operands)) ∧
     bp_derives bp P x a ⇒ bp_derives bp P out a)
End

(* ===== Memory Location Queries ===== *)

(* Return the unique pointer for a variable operand, if exactly one exists.
 * Matches Python ptr_from_op. *)
Definition bp_ptr_from_op_def:
  bp_ptr_from_op (result : bp_result) op =
    case op of
      Var v =>
        (case bp_get_ptrs result v of
           [p] => SOME p
         | _ => NONE)
    | _ => NONE
End

(* A repeated variable on this producer path is a cycle. *)
Definition bp_may_include_untracked_root_def:
  bp_may_include_untracked_root (dfg : dfg_analysis) bp
                                (visited : string list) v =
    if MEM v visited ∨ bp_get_ptrs bp v = [] then T
    else
      case dfg_get_def dfg v of
        NONE => T
      | SOME inst =>
          let visited' = v :: visited in
          case inst.inst_opcode of
            PHI =>
              let pairs = phi_pairs inst.inst_operands in
              2 * LENGTH pairs ≠ LENGTH inst.inst_operands ∨
              EXISTS (bp_may_include_untracked_root dfg bp visited')
                     (MAP SND pairs)
          | ASSIGN =>
              (case inst.inst_operands of
                 [Var src] => bp_may_include_untracked_root dfg bp visited' src
               | _ => T)
          | ALLOCA => F
          | DALLOCA => F
          | BUMP => F
          | _ =>
              if inst.inst_opcode = ADD ∨ inst.inst_opcode = SUB then
                EXISTS (λsrc. bp_get_ptrs bp src ≠ [] ∧
                              bp_may_include_untracked_root dfg bp visited' src)
                       (inst_uses inst)
              else T
Termination
  WF_REL_TAC `measure (λ(dfg,bp,visited,v).
    CARD (FDOM dfg.dfg_defs DIFF set visited))` >>
  rw[dfg_get_def_def, Excl "CARD_DIFF"] >>
  irule pred_setTheory.CARD_PSUBSET >> conj_tac
  >- simp[pred_setTheory.FINITE_DIFF, finite_mapTheory.FDOM_FINITE] >>
  simp[pred_setTheory.PSUBSET_DEF, pred_setTheory.SUBSET_DEF,
       pred_setTheory.EXTENSION] >>
  qexists_tac `v` >> fs[finite_mapTheory.FLOOKUP_DEF]
End

(* Build a mem_loc from InstAccessOps using pointer info.
 * Matches Python segment_from_ops: the size is the exact access size
 * (iao_size), not the upper bound (iao_max_size).  CALL-family writes
 * have no exact size, so their location is not fixed. *)
Definition bp_segment_from_ops_def:
  bp_segment_from_ops dfg result (ops : inst_access_ops) =
    let size = case ops.iao_size of
                 SOME (Lit n) => SOME (w2n n)
               | _ => NONE
    in
    let offset_op = ops.iao_ofst in
    case offset_op of
      Lit n => <| ml_offset := SOME (w2n n); ml_size := size;
                  ml_alloca := NONE; ml_volatile := F |>
    | Var v =>
        (case OPTION_BIND (bp_ptr_from_op result offset_op)
                (λptr. if bp_may_include_untracked_root dfg result [] v
                      then NONE else SOME ptr) of
           NONE => <| ml_offset := NONE; ml_size := size;
                      ml_alloca := NONE; ml_volatile := F |>
         | SOME (Ptr alloc off) =>
             <| ml_offset := off; ml_size := size;
                ml_alloca := SOME alloc; ml_volatile := F |>)
    | Label _ => ml_undefined
End

(* ===== Soundness Specifications ===== *)

(* A pointer correctly describes a variable's runtime value.
   Known offset: v holds n2w(alloca_base + off).
   Unknown offset: v holds n2w(alloca_base + delta) for some delta. *)
Definition ptr_matches_var_def:
  ptr_matches_var (Ptr (Allocation aid) (SOME off)) v s =
    (∃base sz.
       FLOOKUP s.vs_allocas aid = SOME (base, sz) ∧
       lookup_var v s = SOME (n2w (base + off))) ∧
  ptr_matches_var (Ptr (Allocation aid) NONE) v s =
    (∃base sz delta.
       FLOOKUP s.vs_allocas aid = SOME (base, sz) ∧
       lookup_var v s = SOME (n2w (base + delta)))
End

(* Every tracked variable with a defined runtime value matches some
   pointer in its tracked set (over-approximation soundness).
   Variables that are undefined (not yet assigned) are unconstrained
   since the analysis runs over all blocks including unexecuted ones. *)
Definition bp_ptr_sound_def:
  bp_ptr_sound (bp : bp_result) (s : venom_state) ⇔
    ∀v. bp_get_ptrs bp v ≠ [] ∧ IS_SOME (lookup_var v s) ⇒
      ∃p. MEM p (bp_get_ptrs bp v) ∧ ptr_matches_var p v s
End

(* Every PHI whose result is tracked has tracked operands.  This is a
   property of the IR (Vyper never merges a memory pointer with a
   non-pointer).  The other half of what eval_phis needs, that the result
   covers the operands' pointers, holds once the PHI is stable
   (bp_handle_inst_phi_stable); with both, eval_phis preserves bp_ptr_sound
   (bp_phis_closed_eval_phis). *)
Definition bp_phis_closed_def:
  bp_phis_closed (bp : bp_result) (fn : ir_function) ⇔
    ∀bb inst out v.
      MEM bb fn.fn_blocks ∧ MEM inst bb.bb_instructions ∧
      inst.inst_opcode = PHI ∧ inst.inst_outputs = [out] ∧
      bp_get_ptrs bp out ≠ [] ∧
      MEM v (MAP SND (phi_pairs inst.inst_operands)) ⇒
      bp_get_ptrs bp v ≠ []
End

(* Every memory access through an alloca-backed pointer is fully within
 * the alloca's allocated region (accounting for access size).
 *
 * Strengthened from the earlier "off ≤ sz" formulation which only
 * checked the pointer offset, not the access extent. The full check
 * "off + access_size ≤ alloca_size" is needed by ma_may_alias_sound:
 * without it, an access from one alloca could extend into an adjacent
 * alloca's region, breaking the "different allocas → disjoint" guarantee.
 *
 * Discharge path: Vyper→Venom lowering generates ALLOCAs sized to cover
 * all accesses (struct layouts, ABI buffers). Passes that preserve
 * memory access semantics preserve this automatically. *)
Definition bp_ptrs_bounded_def:
  bp_ptrs_bounded (bp : bp_result) (fn : ir_function) (s : venom_state) ⇔
    let dfg = dfg_build_function fn in
    ∀bb inst ops ml.
      MEM bb fn.fn_blocks ∧ MEM inst bb.bb_instructions ∧
      (mem_write_ops inst = SOME ops ∨ mem_read_ops inst = SOME ops) ∧
      bp_segment_from_ops dfg bp ops = ml ∧
      IS_SOME ml.ml_alloca ⇒
      memloc_within_alloca ml s
End

(* ===== Write Location ===== *)

(* Get the memory location written by an instruction in a given address space.
 * Matches Python get_write_location. *)
Definition bp_get_write_location_def:
  bp_get_write_location dfg result inst addr_sp =
    case addr_sp of
      AddrSp_Memory =>
        (* Raw frame operations have no representable frame-relative segment.
           Only DRET has a memory effect; the other raw operations are proven
           non-memory operations by the shared effect table. *)
        if is_raw_fmp_opcode inst.inst_opcode then
          if Eff_MEMORY ∈ write_effects inst.inst_opcode then ml_undefined
          else ml_empty
        else if inst.inst_opcode = DLOAD then
          <| ml_offset := SOME 0; ml_size := SOME 32;
             ml_alloca := NONE; ml_volatile := F |>
        else if inst.inst_opcode = INVOKE then ml_undefined
        else if Eff_MEMORY ∉ write_effects inst.inst_opcode then ml_empty
        else
          (case mem_write_ops inst of
             NONE => ml_undefined
           | SOME ops => bp_segment_from_ops dfg result ops)
    | AddrSp_Storage =>
        (* EVM: SSTORE key val — key is 1st operand *)
        if inst.inst_opcode = SSTORE then
          let ws = Lit (n2w (addr_space_word_scale AddrSp_Storage)) in
          (case inst.inst_operands of
             [dst; _] =>
               bp_segment_from_ops dfg result
                 <| iao_ofst := dst; iao_size := SOME ws;
                    iao_max_size := SOME ws |>
           | _ => ml_undefined)
        else if inst.inst_opcode ∈ {CALL; DELEGATECALL; STATICCALL;
                                     INVOKE; CREATE; CREATE2} then ml_undefined
        else ml_empty
    | AddrSp_Transient =>
        (* EVM: TSTORE key val — key is 1st operand *)
        if inst.inst_opcode = TSTORE then
          let ws = Lit (n2w (addr_space_word_scale AddrSp_Transient)) in
          (case inst.inst_operands of
             [dst; _] =>
               bp_segment_from_ops dfg result
                 <| iao_ofst := dst; iao_size := SOME ws;
                    iao_max_size := SOME ws |>
           | _ => ml_undefined)
        else if inst.inst_opcode ∈ {CALL; DELEGATECALL; STATICCALL;
                                     INVOKE; CREATE; CREATE2} then ml_undefined
        else ml_empty
    | AddrSp_Calldata => ml_empty     (* read-only: no writes *)
    | AddrSp_Immutables => ml_empty  (* read-only: set during construction *)
    | AddrSp_Data => ml_empty         (* read-only: no writes *)
    | AddrSp_Code => ml_empty         (* read-only: no writes *)
    | AddrSp_Returndata => ml_empty   (* read-only: populated by CALL *)
End

(* ===== Read Location ===== *)

(* Get the memory location read by an instruction in a given address space.
 * Matches Python get_read_location. *)
Definition bp_get_read_location_def:
  bp_get_read_location dfg result inst addr_sp =
    case addr_sp of
      AddrSp_Memory =>
        (* Returns to the caller (RET, DRET, RETFMP) read an unknown segment:
           the caller may read what the callee wrote (vyper#5297).  Other raw
           frame operations use an unknown memory segment exactly when their
           conservative effect table says they may read memory. *)
        if inst.inst_opcode ∈ {DRET; RETFMP} then ml_undefined
        else if is_raw_fmp_opcode inst.inst_opcode then
          if Eff_MEMORY ∈ read_effects inst.inst_opcode then ml_undefined
          else ml_empty
        else if inst.inst_opcode = DLOAD then
          <| ml_offset := SOME 0; ml_size := SOME 32;
             ml_alloca := NONE; ml_volatile := F |>
        else if inst.inst_opcode ∈ {ILOAD; INVOKE; RET} then ml_undefined
        else if Eff_MEMORY ∉ read_effects inst.inst_opcode then ml_empty
        else
          (case mem_read_ops inst of
             NONE => ml_undefined
           | SOME ops => bp_segment_from_ops dfg result ops)
    | AddrSp_Storage =>
        (* Storage is word-addressed: word_scale = 1 *)
        if inst.inst_opcode = SLOAD then
          (case inst.inst_operands of
             [ofst] =>
               bp_segment_from_ops dfg result
                 <| iao_ofst := ofst; iao_size := SOME (Lit 1w);
                    iao_max_size := SOME (Lit 1w) |>
           | _ => ml_undefined)
        else if inst.inst_opcode ∈ {CALL; DELEGATECALL; STATICCALL;
                                     INVOKE; CREATE; CREATE2} then ml_undefined
        (* Halting and returning to the caller commit or hand back storage:
           future reads (vyper#5297 for DRET and RETFMP). *)
        else if inst.inst_opcode ∈ {RETURN; STOP; SINK; SELFDESTRUCT;
                                     RET; DRET; RETFMP} then ml_undefined
        else ml_empty
    | AddrSp_Transient =>
        (* Transient is word-addressed: word_scale = 1 *)
        if inst.inst_opcode = TLOAD then
          (case inst.inst_operands of
             [ofst] =>
               bp_segment_from_ops dfg result
                 <| iao_ofst := ofst; iao_size := SOME (Lit 1w);
                    iao_max_size := SOME (Lit 1w) |>
           | _ => ml_undefined)
        else if inst.inst_opcode ∈ {CALL; DELEGATECALL; STATICCALL;
                                     INVOKE; CREATE; CREATE2} then ml_undefined
        (* Halting and returning to the caller commit or hand back storage:
           future reads (vyper#5297 for DRET and RETFMP). *)
        else if inst.inst_opcode ∈ {RETURN; STOP; SINK; SELFDESTRUCT;
                                     RET; DRET; RETFMP} then ml_undefined
        else ml_empty
    (* Read-only/copyable address spaces.
     * Matches Python _get_copyable_read_location.
     * EVM order bulk copy ops: [dst, src_ofst, size].
     * Single-word load ops: [ofst] → word_scale=32 bytes. *)
    | AddrSp_Calldata =>
        if inst.inst_opcode = CALLDATACOPY then
          (* EVM: CALLDATACOPY dst src sz — reads from src in calldata *)
          (case inst.inst_operands of
             [_; src_ofst; sz] =>
               bp_segment_from_ops dfg result
                 <| iao_ofst := src_ofst; iao_size := SOME sz;
                    iao_max_size := SOME sz |>
           | _ => ml_empty)
        else if inst.inst_opcode = CALLDATALOAD then
          (case inst.inst_operands of
             [ofst] =>
               bp_segment_from_ops dfg result
                 <| iao_ofst := ofst; iao_size := SOME (Lit 32w);
                    iao_max_size := SOME (Lit 32w) |>
           | _ => ml_empty)
        else ml_empty
    | AddrSp_Data =>
        if inst.inst_opcode = DLOADBYTES then
          (* EVM: DLOADBYTES dst src sz — reads from src in data *)
          (case inst.inst_operands of
             [_; src_ofst; sz] =>
               bp_segment_from_ops dfg result
                 <| iao_ofst := src_ofst; iao_size := SOME sz;
                    iao_max_size := SOME sz |>
           | _ => ml_empty)
        else if inst.inst_opcode = DLOAD then
          (case inst.inst_operands of
             [ofst] =>
               bp_segment_from_ops dfg result
                 <| iao_ofst := ofst; iao_size := SOME (Lit 32w);
                    iao_max_size := SOME (Lit 32w) |>
           | _ => ml_empty)
        else ml_empty
    | AddrSp_Code =>
        if inst.inst_opcode = CODECOPY then
          (* EVM: CODECOPY dst src sz — reads from src in code *)
          (case inst.inst_operands of
             [_; src_ofst; sz] =>
               bp_segment_from_ops dfg result
                 <| iao_ofst := src_ofst; iao_size := SOME sz;
                    iao_max_size := SOME sz |>
           | _ => ml_empty)
        else ml_empty
    | AddrSp_Returndata =>
        if inst.inst_opcode = RETURNDATACOPY then
          (* EVM: RETURNDATACOPY dst src sz — reads from src in returndata *)
          (case inst.inst_operands of
             [_; src_ofst; sz] =>
               bp_segment_from_ops dfg result
                 <| iao_ofst := src_ofst; iao_size := SOME sz;
                    iao_max_size := SOME sz |>
           | _ => ml_empty)
        else ml_empty
    | AddrSp_Immutables => ml_empty  (* ILOAD reads via Memory case *)
End

(* ===== Escaping operands =====
   Python base_ptr_analysis.escaping_operands: the variable operands whose
   pointer value leaves SSA tracking, so it can re-enter through memory where
   this analysis cannot see it.  Shared by FMP reclaim (dynamic allocations)
   and memory liveness (static allocations). *)

Definition fmp_transparent_opcode_def:
  fmp_transparent_opcode op <=>
    op = ASSIGN \/ op = ADD \/ op = SUB \/ op = PHI
End

Definition fmp_access_operands_def:
  fmp_access_operands NONE = [] /\
  fmp_access_operands (SOME a) =
    [a.iao_ofst] ++ OPTION_TO_LIST a.iao_size ++
    (if a.iao_max_size = a.iao_size then []
     else OPTION_TO_LIST a.iao_max_size)
End

Definition fmp_safe_operands_def:
  fmp_safe_operands inst =
    fmp_access_operands (mem_read_ops inst) ++
    fmp_access_operands (mem_write_ops inst)
End

Definition fmp_pointer_propagation_def:
  fmp_pointer_propagation op <=>
    fmp_transparent_opcode op \/ MEM op [BUMP; DALLOCA; ALLOCA]
End

(* A comparison yields a boolean, not a value derived from its operands, so a
 * pointer compared (e.g. in an ABI-decode bounds check) does not escape. *)
Definition fmp_comparison_opcode_def:
  fmp_comparison_opcode op <=> MEM op [LT; GT; SLT; SGT; EQ; ISZERO]
End

(* Return occurrences, not a set: a safe address occurrence does not excuse
 * another occurrence used as a stored value. *)
Definition fmp_escaping_operands_def:
  fmp_escaping_operands inst =
    if fmp_pointer_propagation inst.inst_opcode \/
       fmp_comparison_opcode inst.inst_opcode then [] else
    FILTER (\v.
      LENGTH (FILTER ($= (Var v)) (fmp_safe_operands inst)) <
      LENGTH (FILTER ($= v) (inst_uses inst))) (inst_uses inst)
End
