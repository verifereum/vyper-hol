(*
 * Copy-forwarding block rule — Definitions
 *
 * Upstream: vyper/venom/passes/copy_forwarding.py, should_block_forwarding
 * (lines 80-146) and its helpers.
 *
 * The readonly-invoke copy forwarding pass takes its block decision as a
 * parameter.  This theory holds the pinned rule as that parameter:
 *
 * TOP-LEVEL:
 *   icf_no_block       — never block
 *   icf_pin_block      — the block rule over computed callee frames
 *   icf_block_rule     — should_block_forwarding over given callee frames
 *
 * The rule answers SOME of whether it blocks, or NONE.
 *)
Theory copyForwardingBlockDefs
Ancestors
  invokeCopyFwdCommonDefs concretizeMemLocDefs sorting

Definition icf_no_block_def:
  icf_no_block (ictx : icf_ctx) (fn : ir_function) (bb : basic_block)
               (copy_inst : instruction) (sites : (instruction # num) list)
               (dst_inst : instruction) = SOME F
End

(* copy_forwarding.py:376-394; GAS_COPY_WORD = 3 (utils.py:373) *)
Definition icf_memory_cost_def:
  icf_memory_cost (size : num) =
    let w = (size + 31) DIV 32 in 3 * w + (w * w) DIV 512
End

Definition icf_min_forwarding_savings_def:
  icf_min_forwarding_savings (size : num) =
    3 + 3 * ((size + 31) DIV 32) + 200
End

(* The size of an ALLOCA: its first operand when that is a literal. *)
Definition icf_static_alloca_size_def:
  icf_static_alloca_size (inst : instruction) =
    if inst.inst_opcode = ALLOCA then
      case inst.inst_operands of
        Lit sz :: _ => SOME (w2n sz)
      | _ => NONE
    else NONE
End

Definition icf_alloca_size_def:
  icf_alloca_size dfg (Allocation aid) =
    case dfg_get_inst_by_id dfg aid of
      SOME inst => icf_static_alloca_size inst
    | NONE => NONE
End

Definition icf_invoke_callee_def:
  icf_invoke_callee (inst : instruction) =
    case inst.inst_operands of
      Label l :: _ => l
    | _ => ""
End

(* _collect_transitive_alloca_sizes (copy_forwarding.py:337-364) *)
Definition icf_fn_alloca_sizes_def:
  icf_fn_alloca_sizes (fn : ir_function) =
    FLAT (MAP (\bb. MAP icf_static_alloca_size
                      (FILTER (\i. i.inst_opcode = ALLOCA) bb.bb_instructions))
              fn.fn_blocks)
End

Definition icf_fn_invoke_targets_def:
  icf_fn_invoke_targets (fns : ir_function list) (fn : ir_function) =
    FLAT (MAP (\bb. MAP (\i. case i.inst_operands of
                               Label l :: _ => FIND (\g. g.fn_name = l) fns
                             | _ => NONE)
                      (FILTER (\i. i.inst_opcode = INVOKE) bb.bb_instructions))
              fn.fn_blocks)
End

(* SOME NONE where a call target does not resolve. *)
Definition icf_transitive_alloca_sizes_def:
  icf_transitive_alloca_sizes (fns : ir_function list) (callee : ir_function) =
    case OWHILE (\(stack, visited, sizes, ok). stack <> [])
      (\(stack, visited, sizes, ok).
         let f = LAST stack in
         let rest = FRONT stack in
         if MEM f.fn_name visited then (rest, visited, sizes, ok) else
         let tgts = icf_fn_invoke_targets fns f in
         (rest ++ MAP THE (FILTER IS_SOME tgts), f.fn_name :: visited,
          sizes ++ icf_fn_alloca_sizes f, ok /\ EVERY IS_SOME tgts))
      ([callee], [], [], T) of
      SOME (_, _, sizes, ok) =>
        if EVERY IS_SOME sizes
        then SOME (if ok then SOME (MAP THE sizes) else NONE) else NONE
    | NONE => NONE
End

(* Callee reserved intervals, packed from 0 *)
Definition icf_pack_intervals_def:
  icf_pack_intervals (sizes : num list) =
    SND (FOLDL (\(p, acc) z. (p + z, acc ++ [(p, z)])) (0, []) sizes)
End

(* SOME NONE where icf_transitive_alloca_sizes answers it, else SOME of the
   callee's reserved intervals, or NONE. *)
Definition icf_reserved_def:
  icf_reserved (fns : ir_function list) (callee : string) =
    case FIND (\g. g.fn_name = callee) fns of
      NONE => NONE
    | SOME f =>
        case f.fn_eom of
          NONE =>
            OPTION_MAP (OPTION_MAP icf_pack_intervals)
              (icf_transitive_alloca_sizes fns f)
        | SOME _ => SOME (SOME (MAP SND f.fn_mems_used))
End

(* _lowest_position_across_callee_frame (copy_forwarding.py:262-279) *)
Definition icf_lowest_position_def:
  icf_lowest_position (reserved : (num # num) list) (size : num) =
    FST (FOLDL (\(p, stop) (rp, rs).
           if stop then (p, T)
           else if rp + rs <= p then (p, F)
           else if p + size <= rp then (p, T)
           else (rp + rs, F))
         (0, F)
         (QSORT (\(a:num,b:num) (c,d). a < c \/ (a = c /\ b <= d)) reserved))
End

Definition icf_penalty_def:
  icf_penalty (reserved : string -> (num # num) list option option) callee
              (size : num) =
    OPTION_MAP
      (OPTION_MAP (\iv. icf_memory_cost (icf_lowest_position iv size + size) -
                        icf_memory_cost size))
      (reserved callee)
End

Definition icf_retained_cost_def:
  icf_retained_cost reserved (inv : instruction) dst_size copy_size incl =
    icf_min_forwarding_savings copy_size +
    (if incl then
       (case icf_penalty reserved (icf_invoke_callee inv) dst_size of
          SOME (SOME p) => p
        | _ => 0)
     else 0)
End

(* Worklist search over block successors from start, never expanding
   past stop: (labels visited, stop reached, an exit reached). *)
Definition icf_search_def:
  icf_search (fn : ir_function) (start : string list) (stop : string option) =
    case OWHILE (\(work, visited, r, x). work <> [])
      (\(work, visited, r, x).
         let l = LAST work in
         let rest = FRONT work in
         if MEM l visited then (rest, visited, r, x)
         else if stop = SOME l then (rest, l :: visited, T, x)
         else case lookup_block l fn.fn_blocks of
                NONE => (rest, l :: visited, r, x)
              | SOME bb =>
                  if bb_succs bb = [] then (rest, l :: visited, r, T)
                  else (rest ++ bb_succs bb, l :: visited, r, x))
      (start, [], F, F) of
      SOME (_, visited, r, x) => (visited, r, x)
    | NONE => ([], F, F)
End

(* _access_can_skip_copy (copy_forwarding.py:226-256) *)
Definition icf_can_skip_def:
  icf_can_skip (fn : ir_function) (access_bb : basic_block) copy_label <=>
    access_bb.bb_label <> copy_label /\ bb_succs access_bb <> [] /\
    (let (_, r, x) = icf_search fn (bb_succs access_bb) (SOME copy_label) in
     r /\ x)
End

(* _invoke_accesses_alloca (copy_forwarding.py:178-189) *)
Definition icf_invoke_accesses_def:
  icf_invoke_accesses bp a (inst : instruction) <=>
    inst.inst_opcode = INVOKE /\
    EXISTS (\op. case op of
                   Var v => EXISTS (\p. ptr_base p = a) (bp_get_ptrs bp v)
                 | _ => F) (DROP 1 inst.inst_operands)
End

(* _inst_reads_alloca (copy_forwarding.py:219-224) *)
Definition icf_inst_reads_alloca_def:
  icf_inst_reads_alloca dfg bp a (inst : instruction) <=>
    (bp_get_read_location dfg bp inst AddrSp_Memory).ml_alloca = SOME a \/
    icf_invoke_accesses bp a inst
End

(* _alloca_has_accesses_that_can_skip_copy (copy_forwarding.py:155-176) *)
Definition icf_src_accesses_def:
  icf_src_accesses dfg bp (fn : ir_function) a (copy_inst : instruction)
                   copy_label =
    let accs = FLAT (MAP (\bb. MAP (\i. (bb, i))
                 (FILTER (\i. i.inst_id <> copy_inst.inst_id) bb.bb_instructions))
               fn.fn_blocks) in
    (EXISTS (\(bb, i). icf_inst_reads_alloca dfg bp a i /\
                       icf_can_skip fn bb copy_label) accs,
     EXISTS (\(bb, i). (bp_get_write_location dfg bp i AddrSp_Memory).ml_alloca =
                         SOME a /\ icf_can_skip fn bb copy_label) accs)
End

(* _alloca_has_read_after (copy_forwarding.py:191-217) *)
Definition icf_read_after_def:
  icf_read_after dfg bp (fn : ir_function) a (anchor : instruction) <=>
    case FIND (\bb. EXISTS (\i. i.inst_id = anchor.inst_id) bb.bb_instructions)
              fn.fn_blocks of
      NONE => F
    | SOME abb =>
        (case findi (\i. i.inst_id = anchor.inst_id) abb.bb_instructions of
           SOME k => EXISTS (icf_inst_reads_alloca dfg bp a)
                       (DROP (k + 1) abb.bb_instructions)
         | NONE => F) \/
        (let (visited, _, _) = icf_search fn (bb_succs abb) NONE in
         EXISTS (\l. case lookup_block l fn.fn_blocks of
                       SOME bb => EXISTS (icf_inst_reads_alloca dfg bp a)
                                    bb.bb_instructions
                     | NONE => F) visited)
End

(* SOME T where some element answers it, else NONE where some element does. *)
Definition icf_some_block_def:
  icf_some_block f xs =
    if EXISTS (\x. f x = SOME T) xs then SOME T
    else if EXISTS (\x. f x = NONE) xs then NONE
    else SOME F
End

(* should_block_forwarding (copy_forwarding.py:80-146); HOL MCOPY
   operands are [dst; src; size], the destination root an ALLOCA. *)
Definition icf_block_rule_def:
  icf_block_rule reserved dfg bp (fn : ir_function) (copy_bb : basic_block)
                 (copy_inst : instruction) (sites : (instruction # num) list)
                 (dst_inst : instruction) =
    let src_a = OPTION_MAP ptr_base
                  (bp_ptr_from_op bp (EL 1 copy_inst.inst_operands)) in
    if MEM dst_inst.inst_opcode [DALLOCA; BUMP] \/
       (case src_a of SOME a => allocation_is_dynamic dfg a | NONE => F)
    then SOME T else
    case (case EL 2 copy_inst.inst_operands of
            Lit w => SOME (w2n w)
          | _ => icf_static_alloca_size dst_inst) of
      NONE => NONE
    | SOME copy_size =>
    case src_a of
      NONE =>
        icf_some_block (\(inv, pos).
          case icf_penalty reserved (icf_invoke_callee inv) copy_size of
            NONE => NONE
          | SOME penalty =>
              SOME (case penalty of
                      NONE => T
                    | SOME p => 1000000 < p)) sites
    | SOME a =>
        let (has_r, has_w) =
          icf_src_accesses dfg bp fn a copy_inst copy_bb.bb_label in
        if ~has_r /\ ~has_w then SOME F else
        icf_some_block (\(inv, pos).
          if icf_read_after dfg bp fn a inv then SOME F else
          case icf_alloca_size dfg a of
            NONE => NONE
          | SOME src_size =>
              (case icf_penalty reserved (icf_invoke_callee inv) src_size of
                 NONE => NONE
               | SOME NONE => SOME T
               | SOME (SOME p) =>
                   if has_w then
                     SOME (icf_retained_cost reserved inv 0 copy_size F < p)
                   else
                     OPTION_MAP (\dst_size.
                         icf_retained_cost reserved inv dst_size copy_size T < p)
                       (icf_static_alloca_size dst_inst))) sites
End

Definition icf_pin_block_def:
  icf_pin_block (fns : ir_function list) (ictx : icf_ctx)
                (fn : ir_function) (bb : basic_block)
                (copy_inst : instruction)
                (sites : (instruction # num) list) (dst_inst : instruction) =
    icf_block_rule (icf_reserved fns) ictx.icf_dfg ictx.icf_bp fn bb
      copy_inst sites dst_inst
End

