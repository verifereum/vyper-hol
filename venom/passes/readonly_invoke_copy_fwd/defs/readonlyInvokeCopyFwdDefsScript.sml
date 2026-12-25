(*
 * Readonly Invoke Arg Copy Forwarding — Definitions
 *
 * Upstream: vyperlang/vyper@cff4f6822
 *
 * Forwards staged memory args into readonly invoke parameters:
 *
 *   %tmp = alloca ...
 *   mcopy %tmp, %src, ...
 *   invoke @callee, ..., %tmp, ...
 *
 * Only readonly callee memory params are rewritten: %tmp → %src.
 * The mcopy is NOP'd.
 *
 * Prerequisites for forwarding:
 *   1. dst root is an alloca instruction
 *   2. dst aliases are used only as: ASSIGN output, mcopy dst (this copy),
 *      or readonly invoke operand
 *   3. All uses are in the same block, after the copy
 *   4. No source memory clobber between copy and uses
 *   5. src doesn't alias dst (self-copy check)
 *   6. No mutable sibling arg in the same invoke has the same source root
 *   7. The block rule, a parameter, does not block the copy
 *      (the pinned rule: copyForwardingBlockDefs)
 *
 * SOUNDNESS NOTE (pointer arithmetic in callees):
 *   RICF rewrites INVOKE operands: Var dst_alias → Var src_root.
 *   The callee receives a different pointer value.  Even for "readonly"
 *   parameters (no memory WRITE through the pointer), the callee may
 *   compute on the pointer value itself (e.g. ADD %param, 32) and
 *   return a different result.  A correct proof requires an additional
 *   precondition: the callee uses the parameter ONLY at memory-address
 *   operand positions (is_mem_addr_position).  This is an inter-
 *   procedural property that cannot be checked from the call-site
 *   alone; it requires whole-program analysis or a per-function
 *   annotation.
 *
 * Runs to local fixpoint (chained staging copies).
 *
 * TOP-LEVEL:
 *   ricf_has_mutable_sibling — check for aliasing with mutable sibling arg
 *   ricf_try_forward         — try to forward a single mcopy
 *   ricf_pass_block          — single pass over a block's mcopy instructions
 *   ricf_function_step       — one iteration over all blocks
 *   ricf_transform_function  — function-level fixpoint transform
 *)

Theory readonlyInvokeCopyFwdDefs
Ancestors
  invokeCopyFwdCommonDefs

(* ===== Mutable Sibling Check ===== *)

(* Check if forwarding would create aliasing between a rewritten
   readonly arg and a sibling mutable arg in the same invoke.
   Matches Python _has_mutable_same_source_sibling_arg. *)
Definition ricf_has_mutable_sibling_def:
  ricf_has_mutable_sibling (ctx : icf_ctx)
                           (rewrite_sites : (instruction # num) list)
                           (src_root : string) =
    EXISTS (\(invoke_inst, rewritten_pos).
      EXISTS (\(pos, op).
        if pos = (0 : num) \/ pos = rewritten_pos then F
        else if icf_is_readonly_user_op ctx.icf_functions ctx.icf_rma
                  invoke_inst pos then F
        else
          case icf_assign_root_op ctx.icf_multi_defined ctx.icf_dfg op of
            NONE => T
          | SOME (Var v) => v = src_root
          | SOME _ => F)
      (MAPi (\i op. (i, op)) invoke_inst.inst_operands))
    rewrite_sites
End

(* ===== Per-mcopy Transform ===== *)

(* Pinned copy_forwarding.py:86–92 blocks dynamic allocations.
   ricf_try_forward requires an ALLOCA destination. *)
Definition ricf_dynamic_source_def:
  ricf_dynamic_source (ctx : icf_ctx) src_op <=>
    case bp_ptr_from_op ctx.icf_bp src_op of
      SOME p => allocation_is_dynamic ctx.icf_dfg (ptr_base p)
    | NONE => F
End

(* Try to forward a single mcopy instruction.
   Matches Python _try_forward_readonly_copy.

   The block decision is a parameter: `rule ctx fn bb copy sites dst_inst`
   is SOME of whether Python's should_block_forwarding blocks the copy, or
   NONE; fn is the live function, bb the copy's block as rewritten so far.

   Returns SOME (SOME (source, rewrite_sites)) if forwarding succeeds,
   SOME NONE if the mcopy cannot be forwarded, NONE if the rule is NONE. *)
Definition ricf_try_forward_def:
  ricf_try_forward rule (ctx : icf_ctx) (fn : ir_function) (bb : basic_block)
                   (copy_idx : num) =
    let insts = bb.bb_instructions in
    if copy_idx >= LENGTH insts then SOME NONE else
    let copy_inst = EL copy_idx insts in
    if copy_inst.inst_opcode <> MCOPY then SOME NONE else
    (* HOL4 EVM order: [dst; src; size].  Python order: [size; src; dst]. *)
    case copy_inst.inst_operands of
      [Var dst; src_op; size_op] =>
        (case OPTION_BIND
                (icf_assign_root ctx.icf_multi_defined ctx.icf_dfg {} dst)
                (\root. OPTION_MAP (\inst. (root, inst))
                                    (dfg_get_def ctx.icf_dfg root)) of
           NONE => SOME NONE
         | SOME (root, root_inst) =>
             if root_inst.inst_opcode <> ALLOCA then SOME NONE
             else
             case icf_collect_aliases ctx.icf_multi_defined ctx.icf_dfg root of
               NONE => SOME NONE
             | SOME aliases =>
             let use_positions = icf_alias_use_positions ctx.icf_dfg aliases in
             (* Validate use pattern *)
             let rewrite_sites_opt =
               FOLDL (\acc (v, inst, (pos : num)).
                 case acc of
                   NONE => NONE
                 | SOME sites =>
                     if icf_is_assign_output_use inst pos then SOME sites
                     (* pos = 0 is mcopy dst in HOL4 EVM order [dst;src;size] *)
                     else if inst.inst_opcode = MCOPY /\ pos = 0 then
                       if inst.inst_id = copy_inst.inst_id then SOME sites
                       else NONE  (* other mcopy dst use *)
                     else if inst.inst_opcode = INVOKE /\
                             icf_is_readonly_user_op ctx.icf_functions ctx.icf_rma inst pos
                     then SOME ((inst, pos) :: sites)
                     else NONE)  (* invalid use *)
                 (SOME []) use_positions in
             case rewrite_sites_opt of
               NONE => SOME NONE
             | SOME [] => SOME NONE  (* no rewrite sites *)
             | SOME rewrite_sites =>
                 case rule ctx fn bb copy_inst rewrite_sites root_inst of
                   NONE => NONE
                 | SOME T => SOME NONE
                 | SOME F =>
                 (* Check all invoke sites are in same block and after copy *)
                 let invoke_idxs = MAP (\(inst, pos).
                   findi (\el. el.inst_id = inst.inst_id) insts)
                   rewrite_sites in
                 if EXISTS (\idx. idx = NONE) invoke_idxs then SOME NONE
                 else
                 let actual_idxs = MAP THE invoke_idxs in
                 if EXISTS (\idx. idx < copy_idx) actual_idxs then SOME NONE
                 else
                 if ricf_dynamic_source ctx src_op then SOME NONE
                 else
                 (* Check no source clobber *)
                 if icf_has_src_clobber ctx.icf_dfg ctx.icf_aliases ctx.icf_bp
                      insts copy_idx actual_idxs
                      (bp_get_read_location ctx.icf_dfg ctx.icf_bp copy_inst AddrSp_Memory)
                 then SOME NONE
                 else
                 (* Resolve source *)
                 (* Self-copy check + mutable sibling check *)
                 (case icf_assign_root_op ctx.icf_multi_defined ctx.icf_dfg
                         src_op of
                    NONE => SOME NONE
                  | SOME (Var sv) => if sv IN aliases then SOME NONE
                              else if ricf_has_mutable_sibling ctx
                                       rewrite_sites sv
                              then SOME NONE
                              else SOME (SOME (SOME sv, rewrite_sites))
                  | SOME _ => SOME (SOME (NONE, rewrite_sites)))
        )
    | _ => SOME NONE
End

(* Apply forwarding: NOP the mcopy, rewrite invoke operands.
   Collects ALL matching positions per instruction (an invoke may have
   the same alias at multiple arg positions). Matches Python's loop
   over all rewrite_sites. *)
Definition ricf_apply_forward_def:
  ricf_apply_forward (insts : instruction list) (copy_idx : num)
                     (src : operand)
                     (rewrite_sites : (instruction # num) list) =
    MAPi (\i inst.
      if i = copy_idx then mk_nop_inst inst
      else
        let positions = MAP SND
          (FILTER (\(ri, pos). ri.inst_id = inst.inst_id)
                  rewrite_sites) in
        if NULL positions then inst
        else inst with inst_operands :=
          MAPi (\j op.
            if MEM j positions /\ op <> src then src else op)
          inst.inst_operands)
    insts
End

(* ===== Block and Function Transform ===== *)

(* Single pass over a block: try forwarding each mcopy once.  After a
   rewrite the DFG is rebuilt from the live function, as Python's
   InstUpdater keeps it current; the other analyses stay as prepared.
   Returns SOME (changed, ctx, new_bb), or NONE if some try is NONE. *)
Definition ricf_pass_block_def:
  ricf_pass_block rule (ctx : icf_ctx) (fn : ir_function)
                  (pre : basic_block list) (post : basic_block list)
                  (bb : basic_block) =
    FOLDL (\acc i. OPTION_BIND acc (\(changed, ctx, cur_bb).
      if i >= LENGTH cur_bb.bb_instructions then SOME (changed, ctx, cur_bb)
      else
        let inst = EL i cur_bb.bb_instructions in
        if inst.inst_opcode <> MCOPY then SOME (changed, ctx, cur_bb)
        else
          case ricf_try_forward rule ctx
                 (fn with fn_blocks := pre ++ [cur_bb] ++ post) cur_bb i of
            NONE => NONE
          | SOME NONE => SOME (changed, ctx, cur_bb)
          | SOME (SOME (src_var_opt, rewrite_sites)) =>
              let src_op =
                case src_var_opt of
                  SOME sv => Var sv
                | NONE =>
                    EL 1 (EL i cur_bb.bb_instructions).inst_operands in
              let new_bb = cur_bb with bb_instructions :=
                ricf_apply_forward cur_bb.bb_instructions i src_op
                  rewrite_sites in
              SOME (T, ctx with icf_dfg := dfg_build_function
                         (fn with fn_blocks := pre ++ [new_bb] ++ post),
                    new_bb)))
      (SOME (F, ctx, bb)) (COUNT_LIST (LENGTH bb.bb_instructions))
End

(* One iteration over all blocks in a function.
   Matches one iteration of Python's while-True loop in run_pass. *)
Definition ricf_function_step_def:
  ricf_function_step rule (ctx : icf_ctx) (fn : ir_function) =
    OPTION_MAP (\(changed, ctx', new_blocks).
        (changed, ctx', fn with fn_blocks := new_blocks))
      (FOLDL (\acc k. OPTION_BIND acc (\(changed, ctx, bbs).
         OPTION_MAP (\(bb_changed, ctx', new_bb).
             (changed \/ bb_changed, ctx', bbs ++ [new_bb]))
           (ricf_pass_block rule ctx fn bbs
              (DROP (k + 1) fn.fn_blocks) (EL k fn.fn_blocks))))
         (SOME (F, ctx, [])) (COUNT_LIST (LENGTH fn.fn_blocks)))
End

(* Function-level fixpoint transform.
   Matches Python run_pass: iterates over all blocks until no change.
   NOPs stay in place, as Python leaves them. *)
Definition ricf_transform_function_def:
  ricf_transform_function rule (fn_meta : (string, invoke_fn_meta) fmap)
                          (ctx_fns : ir_function list)
                          (rma : (string, bool list) fmap)
                          (fn : ir_function) =
    let ctx0 = icf_build_ctx fn_meta ctx_fns rma fn in
    let result = OWHILE
      (\st. case st of SOME (changed, _, _) => changed | NONE => F)
      (\st. OPTION_BIND st (\(_, ctx, cur_fn).
               ricf_function_step rule ctx cur_fn))
      (SOME (T, ctx0, fn)) in
    case result of
      NONE => SOME fn  (* non-termination fallback: return unchanged *)
    | SOME st => OPTION_MAP (\(_, _, fn'). fn') st
End

(* Context-level transform: every function, against the original list. *)
Definition ricf_transform_ctx_def:
  ricf_transform_ctx rule (fn_meta : (string, invoke_fn_meta) fmap)
                     (rma : (string, bool list) fmap)
                     (ctx : venom_context) =
    OPTION_MAP (\fns. ctx with ctx_functions := fns)
      (OPT_MMAP (ricf_transform_function rule fn_meta ctx.ctx_functions rma)
                ctx.ctx_functions)
End
