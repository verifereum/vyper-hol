(*
 * Memory Location Types for Alias Analysis
 *
 * Upstream: vyperlang/vyper@8780b3134 (remove alloca_id)
 *
 * TOP-LEVEL:
 *   allocation, mem_loc,
 *   ml_empty, ml_undefined,
 *   completely_contains, may_overlap, mk_volatile, ml_is_fixed,
 *   memloc_runtime_region, memloc_within_alloca,
 *   inst_access_ops, mem_write_ops, mem_read_ops
 *
 * Divergences from Python:
 *   - allocation uses inst_id (num) instead of instruction object (no object identity in HOL)
 *)

Theory memLocDefs
Ancestors
  venomInst venomState finite_map

(* ===== Allocation and Pointer Types ===== *)

(* Allocation identities are defined with the IR in venomInst, so static
   layout metadata and alias analysis share the same instruction identity. *)

(* ===== Memory Location ===== *)

(* A memory location for alias analysis.
 * Tracks offset, size, base allocation, and volatility.
 * Note: ml_volatile is not checked in may_overlap (matching Python);
 * callers must check volatility separately at a higher level. *)
Datatype:
  mem_loc = <|
    ml_offset   : num option;         (* byte offset, NONE = unknown *)
    ml_size     : num option;         (* size in bytes, NONE = unknown *)
    ml_alloca   : allocation option;  (* base allocation, NONE = global memory *)
    ml_volatile : bool                (* volatile = conservatively may-alias everything *)
  |>
End

(* ===== Constants ===== *)

Definition ml_empty_def:
  ml_empty = <| ml_offset := SOME 0; ml_size := SOME 0;
                ml_alloca := NONE; ml_volatile := F |>
End

Definition ml_undefined_def:
  ml_undefined = <| ml_offset := NONE; ml_size := NONE;
                    ml_alloca := NONE; ml_volatile := F |>
End

(* ===== Containment ===== *)

(* outer completely contains inner *)
Definition completely_contains_def:
  completely_contains outer inner <=>
    (* empty is always contained *)
    (inner.ml_size = SOME 0) \/
    (* both must have fixed offset, size, and same alloca *)
    (IS_SOME outer.ml_offset /\ IS_SOME outer.ml_size /\
     IS_SOME inner.ml_offset /\ IS_SOME inner.ml_size /\
     outer.ml_alloca = inner.ml_alloca /\
     THE outer.ml_offset <= THE inner.ml_offset /\
     THE inner.ml_offset + THE inner.ml_size <=
       THE outer.ml_offset + THE outer.ml_size)
End

(* ===== May-Overlap (conservative alias check) ===== *)

Definition may_overlap_def:
  may_overlap loc1 loc2 <=>
    (* empty never overlaps *)
    loc1.ml_size <> SOME 0 /\ loc2.ml_size <> SOME 0 /\
    (* concrete vs abstract mismatch -> may overlap (conservative) *)
    (if IS_SOME loc1.ml_alloca <> IS_SOME loc2.ml_alloca then T
     (* different allocas -> no overlap *)
     else if IS_SOME loc1.ml_alloca /\ IS_SOME loc2.ml_alloca /\
             loc1.ml_alloca <> loc2.ml_alloca then F
     (* unknown offsets -> may overlap *)
     else if loc1.ml_offset = NONE \/ loc2.ml_offset = NONE then T
     (* both offsets known: check interval overlap *)
     else
       case (loc1.ml_size, loc2.ml_size) of
         (SOME s1, SOME s2) =>
           let o1 = THE loc1.ml_offset in
           let o2 = THE loc2.ml_offset in
           ~(o1 + s1 <= o2 \/ o2 + s2 <= o1)
       | (SOME s1, NONE) => ~(THE loc1.ml_offset + s1 <= THE loc2.ml_offset)
       | (NONE, SOME s2) => ~(THE loc2.ml_offset + s2 <= THE loc1.ml_offset)
       | (NONE, NONE) => T)
End

(* ===== Helpers ===== *)

Definition mk_volatile_def:
  mk_volatile loc = loc with ml_volatile := T
End

(* Memory location has known offset and size *)
Definition ml_is_fixed_def:
  ml_is_fixed loc ⇔ IS_SOME loc.ml_offset ∧ IS_SOME loc.ml_size
End

(* ===== Runtime Region ===== *)

(* Interpret a mem_loc as a runtime byte range (start, size).
   - ml_alloca = NONE: start = ml_offset (absolute address)
   - ml_alloca = SOME (Allocation aid): start = alloca_base + ml_offset
   Returns NONE when offset/size unknown or alloca not yet executed. *)
Definition alloca_region_def:
  alloca_region (pins : (num, num # num) fmap) s aid =
    case FLOOKUP pins aid of
      SOME r => SOME r
    | NONE => FLOOKUP s.vs_allocas aid
End

Definition memloc_runtime_region_def:
  memloc_runtime_region pins (ml : mem_loc) (s : venom_state) =
    case (ml.ml_offset, ml.ml_size, ml.ml_alloca) of
      (SOME off, SOME sz, NONE) => SOME (off : num, sz : num)
    | (SOME off, SOME sz, SOME (Allocation aid)) =>
        (case alloca_region pins s aid of
           SOME p => SOME (FST p + off : num, sz)
         | NONE => NONE)
    | _ => NONE
End

(* Access region fits within its alloca's allocated bounds.
 * Trivially true for ml_alloca = NONE (absolute addresses).
 * For alloca-backed locations: offset + access_size ≤ alloca_size.
 *
 * PROOF OBLIGATION: This is NOT a general Venom property. It holds
 * because Vyper's lowering generates ALLOCAs sized to cover all
 * accesses (struct layouts, ABI buffers, etc.). Arbitrary Venom
 * programs can have OOB alloca accesses.
 *
 * Without this, may_overlap's "different allocas → no overlap"
 * (which Python assumes unconditionally) is unsound: OOB accesses
 * from one alloca can reach into another's contiguous region.
 * Counterexample: a1=[0,10), a2=[10,20), access from a1 at
 * offset=15 size=10 → runtime [15,25) overlaps a2's [10,20).
 *
 * Discharge path:
 *   1. Vyper→Venom lowering establishes this for well-typed programs
 *      (lowering controls both ALLOCA sizes and access offsets).
 *   2. Optimization passes receive it as a precondition.
 *   3. A correct pass (one that preserves memory access semantics)
 *      preserves this — but "correct" here means the pass's state
 *      relation must preserve vs_allocas AND the transformed
 *      function's bp analysis must produce in-bounds mem_locs.
 *      This couples pass correctness with analysis soundness.
 *   4. Only passes using alias analysis (load_elim, DSE, MCE,
 *      mem2var, concretize) actually need to discharge this.
 *
 * The coupling in (3) is inherent: may_overlap returns F for
 * different allocas without checking bounds (matching Python),
 * so soundness requires the caller to establish bounds.
 * Python gets this "for free" because it controls code generation.
 *)
Definition memloc_within_alloca_def:
  memloc_within_alloca pins (ml : mem_loc) (s : venom_state) ⇔
    case (ml.ml_offset, ml.ml_size, ml.ml_alloca) of
      (SOME off, SOME sz, SOME (Allocation aid)) =>
        (case alloca_region pins s aid of
           SOME p => off + sz ≤ SND p
         | NONE => T)
    | _ => T
End

(* ===== Memory Access Dispatch Tables ===== *)

(* Matches Python InstAccessOps from memory_location.py.
 * size is NONE when actual bytes accessed is indeterminate (e.g. CALL writes).
 * max_size defaults to size (matching Python __post_init__).
 *
 * Divergence: Python always returns InstAccessOps (crashes on malformed operands).
 * HOL returns NONE for non-memory opcodes and malformed operand counts. *)
Datatype:
  inst_access_ops = <|
    iao_ofst : operand;
    iao_size : operand option;
    iao_max_size : operand option
  |>
End

(* Matches Python memory_write_ops in memory_location.py.
 * SOME record: valid memory-writing instruction with well-formed operands.
 *   Within the record, iao_size = NONE means indeterminate byte count.
 * NONE (outer): opcode doesn't write memory, or operand count is wrong
 *   (the latter would be a compiler bug in Python). *)
(* Operand order: EVM semantic order (matching step_inst_base).
 * MSTORE [addr; val], MCOPY [dst; src; sz], CALL [gas; addr; val; ao; as; ro; rs]
 * Note: Python uses reversed (stack push) order — this was ported and corrected. *)
Definition mem_write_ops_def:
  mem_write_ops inst =
    case inst.inst_opcode of
      MSTORE =>
        (case inst.inst_operands of
           [dst; _] =>
             SOME <| iao_ofst := dst; iao_size := SOME (Lit 32w);
                     iao_max_size := SOME (Lit 32w) |>
         | _ => NONE)
    | MSTORE8 =>
        (case inst.inst_operands of
           [dst; _] =>
             SOME <| iao_ofst := dst; iao_size := SOME (Lit 1w);
                     iao_max_size := SOME (Lit 1w) |>
         | _ => NONE)
    | ISTORE =>
        (case inst.inst_operands of
           [dst; _] =>
             SOME <| iao_ofst := dst; iao_size := SOME (Lit 32w);
                     iao_max_size := SOME (Lit 32w) |>
         | _ => NONE)
    | MCOPY =>
        (case inst.inst_operands of
           [dst; _; sz] =>
             SOME <| iao_ofst := dst; iao_size := SOME sz; iao_max_size := SOME sz |>
         | _ => NONE)
    | CALLDATACOPY =>
        (case inst.inst_operands of
           [dst; _; sz] =>
             SOME <| iao_ofst := dst; iao_size := SOME sz; iao_max_size := SOME sz |>
         | _ => NONE)
    | DLOADBYTES =>
        (case inst.inst_operands of
           [dst; _; sz] =>
             SOME <| iao_ofst := dst; iao_size := SOME sz; iao_max_size := SOME sz |>
         | _ => NONE)
    | CODECOPY =>
        (case inst.inst_operands of
           [dst; _; sz] =>
             SOME <| iao_ofst := dst; iao_size := SOME sz; iao_max_size := SOME sz |>
         | _ => NONE)
    | RETURNDATACOPY =>
        (case inst.inst_operands of
           [dst; _; sz] =>
             SOME <| iao_ofst := dst; iao_size := SOME sz; iao_max_size := SOME sz |>
         | _ => NONE)
    | EXTCODECOPY =>
        (* EVM: EXTCODECOPY addr dst src size *)
        (case inst.inst_operands of
           [_; dst; _; sz] =>
             SOME <| iao_ofst := dst; iao_size := SOME sz; iao_max_size := SOME sz |>
         | _ => NONE)
    | CALL =>
        (* EVM: CALL gas addr val argsOff argsLen retOff retLen *)
        (case inst.inst_operands of
           [_; _; _; _; _; dst; maxsz] =>
             SOME <| iao_ofst := dst; iao_size := NONE; iao_max_size := SOME maxsz |>
         | _ => NONE)
    | DELEGATECALL =>
        (* EVM: DELEGATECALL gas addr argsOff argsLen retOff retLen *)
        (case inst.inst_operands of
           [_; _; _; _; dst; maxsz] =>
             SOME <| iao_ofst := dst; iao_size := NONE; iao_max_size := SOME maxsz |>
         | _ => NONE)
    | STATICCALL =>
        (* EVM: STATICCALL gas addr argsOff argsLen retOff retLen *)
        (case inst.inst_operands of
           [_; _; _; _; dst; maxsz] =>
             SOME <| iao_ofst := dst; iao_size := NONE; iao_max_size := SOME maxsz |>
         | _ => NONE)
    | _ => NONE
End

(* Matches Python memory_read_ops in memory_location.py.
 * SOME record: valid memory-reading instruction with well-formed operands.
 * NONE (outer): opcode doesn't read memory, or operand count is wrong. *)
(* Operand order: EVM semantic order (matching step_inst_base).
 * MLOAD [addr], MCOPY [dst; src; sz], RETURN [off; sz], etc. *)
Definition mem_read_ops_def:
  mem_read_ops inst =
    case inst.inst_opcode of
      MLOAD =>
        (case inst.inst_operands of
           [src] =>
             SOME <| iao_ofst := src; iao_size := SOME (Lit 32w);
                     iao_max_size := SOME (Lit 32w) |>
         | _ => NONE)
    | ILOAD =>
        (case inst.inst_operands of
           [src] =>
             SOME <| iao_ofst := src; iao_size := SOME (Lit 32w);
                     iao_max_size := SOME (Lit 32w) |>
         | _ => NONE)
    | MCOPY =>
        (* EVM: MCOPY dst src sz — reads from src *)
        (case inst.inst_operands of
           [_; src; sz] =>
             SOME <| iao_ofst := src; iao_size := SOME sz; iao_max_size := SOME sz |>
         | _ => NONE)
    | CALL =>
        (* EVM: CALL gas addr val argsOff argsLen retOff retLen — reads from argsOff *)
        (case inst.inst_operands of
           [_; _; _; src; sz; _; _] =>
             SOME <| iao_ofst := src; iao_size := SOME sz; iao_max_size := SOME sz |>
         | _ => NONE)
    | DELEGATECALL =>
        (* EVM: DELEGATECALL gas addr argsOff argsLen retOff retLen *)
        (case inst.inst_operands of
           [_; _; src; sz; _; _] =>
             SOME <| iao_ofst := src; iao_size := SOME sz; iao_max_size := SOME sz |>
         | _ => NONE)
    | STATICCALL =>
        (* EVM: STATICCALL gas addr argsOff argsLen retOff retLen *)
        (case inst.inst_operands of
           [_; _; src; sz; _; _] =>
             SOME <| iao_ofst := src; iao_size := SOME sz; iao_max_size := SOME sz |>
         | _ => NONE)
    | RETURN =>
        (* EVM: RETURN offset size *)
        (case inst.inst_operands of
           [src; sz] =>
             SOME <| iao_ofst := src; iao_size := SOME sz; iao_max_size := SOME sz |>
         | _ => NONE)
    | CREATE =>
        (* EVM: CREATE value offset size — reads from offset *)
        (case inst.inst_operands of
           [_; src; sz] =>
             SOME <| iao_ofst := src; iao_size := SOME sz; iao_max_size := SOME sz |>
         | _ => NONE)
    | CREATE2 =>
        (* EVM: CREATE2 value offset size salt *)
        (case inst.inst_operands of
           [_; src; sz; _] =>
             SOME <| iao_ofst := src; iao_size := SOME sz; iao_max_size := SOME sz |>
         | _ => NONE)
    | SHA3 =>
        (* EVM: SHA3 offset size *)
        (case inst.inst_operands of
           [ofst; sz] =>
             SOME <| iao_ofst := ofst; iao_size := SOME sz; iao_max_size := SOME sz |>
         | _ => NONE)
    | LOG =>
        (* LOG operands are stored in Python's stack order: topic count,
           topics, size, offset.  The read starts at the last operand. *)
        (case REVERSE inst.inst_operands of
           ofst :: sz :: _ :: _ =>
             SOME <| iao_ofst := ofst; iao_size := SOME sz;
                     iao_max_size := SOME sz |>
         | _ => NONE)
    | REVERT =>
        (* EVM: REVERT offset size *)
        (case inst.inst_operands of
           [src; sz] =>
             SOME <| iao_ofst := src; iao_size := SOME sz; iao_max_size := SOME sz |>
         | _ => NONE)
    | _ => NONE
End

