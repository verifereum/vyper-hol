(*
 * FmpPrune: the deletion-only second FMP pass - definitions.
 *
 * Originally ported from vyperlang/vyper@577d2534, vyper/venom/passes/fmp_lowering.py
 * (FmpPrunePass).
 *
 * FmpLowering gives every FMP-needing non-entry function a hidden FMP_PARAM.
 * If the later optimization passes removed every real use of it (no BUMP, no
 * FMP-carrying INVOKE, no publishing return), what is left is a chain of
 * ASSIGN/PHI instructions rooted at the parameter.  For a non-publishing
 * function this pass deletes the parameter with that chain and seals the
 * function's FMP signature as taking no FMP parameter.  Callers are lowered
 * after their callees in the callee-first walk, so they read the sealed
 * signature and pass no hidden FMP operand.
 *
 * Python keeps parameter positions implicit in the entry block's order.  Here
 * each parameter carries its position as a literal operand
 * (callLayoutDefs.param_inst_at), so deleting the FMP parameter also moves
 * the RETPC parameter that followed it down by one position.
 *
 * TOP-LEVEL:
 *   fmp_prune_function   - function-level transform
 *
 * Helper:
 *   fmp_prune_chain_vars - variables reached from the parameter through uses
 *   fmp_prune_dead_chain - the use chain, if it is pure ASSIGN/PHI
 *   fmp_prune_delete     - delete the parameter and the chain
 *)

Theory fmpPruneDefs
Ancestors
  fmpLowerDefs fmpWfDefs dfgDefs

(* ===== The dead use chain ===== *)

(* Every instruction reading a variable of vs, in DFG use order. *)
Definition fmp_prune_chain_insts_def:
  fmp_prune_chain_insts dfg vs = FLAT (MAP (dfg_get_uses dfg) vs)
End

(* One round of the use walk: add the outputs of every instruction that reads
   a variable already reached. *)
Definition fmp_prune_chain_step_def:
  fmp_prune_chain_step dfg vs =
    nub (vs ++ FLAT (MAP (\inst. inst.inst_outputs)
                         (fmp_prune_chain_insts dfg vs)))
End

(* Python walks a worklist with a seen set.  Each round that changes the list
   adds a variable defined in the function, so the defined-value count bounds
   the rounds needed to reach the closure. *)
Definition fmp_prune_chain_vars_def:
  fmp_prune_chain_vars fn root =
    FUNPOW (fmp_prune_chain_step (dfg_build_function fn))
      (LENGTH (fn_defined_values fn)) [root]
End

(* Python's walk follows only ASSIGN/PHI outputs and gives up at the first
   other use.  The closure here follows every use and is accepted only if all
   of its instructions are ASSIGN/PHI; both accept exactly the same chains. *)
Definition fmp_prune_dead_chain_def:
  fmp_prune_dead_chain fn root =
    let dead = fmp_prune_chain_insts (dfg_build_function fn)
                  (fmp_prune_chain_vars fn root) in
      if EVERY (\inst. inst.inst_opcode = ASSIGN \/ inst.inst_opcode = PHI)
           dead
      then SOME dead
      else NONE
End

(* ===== Deletion ===== *)

(* Remove the chain from every block and the parameter from the entry block,
   and renumber the RETPC parameter to follow the user parameters directly. *)
Definition fmp_prune_delete_def:
  fmp_prune_delete fn param dead =
    let n = LENGTH (fn_user_param_insts fn) in
    let keep = FILTER (\inst. ~MEM inst dead) in
      case fn.fn_blocks of
        [] => fn
      | entry::rest =>
          fn with fn_blocks :=
            (entry with bb_instructions :=
               MAP (\inst. if inst.inst_opcode = RETPC_PARAM
                           then set_param_index n inst else inst)
                   (FILTER (\inst. inst <> param)
                      (keep entry.bb_instructions))) ::
            MAP (\bb. bb with bb_instructions := keep bb.bb_instructions)
                rest
End

(* ===== Function-level transform ===== *)

(* NONE where Python raises: no FmpLowering seal yet, or a seal claiming an FMP
   parameter that is absent or does not define exactly one value. *)
Definition fmp_prune_function_def:
  fmp_prune_function fn =
    case fn.fn_fmp_signature of
      NONE => NONE
    | SOME sig =>
        if ~sig.fms_has_fmp_param \/ sig.fms_publishes then SOME fn
        else
          case fn_hidden_fmp_param fn of
            NONE => NONE
          | SOME param =>
              case param.inst_outputs of
                [root] =>
                  (case fmp_prune_dead_chain fn root of
                     NONE => SOME fn
                   | SOME dead =>
                       SOME ((fmp_prune_delete fn param dead) with
                               fn_fmp_signature :=
                                 SOME <| fms_has_fmp_param := F;
                                         fms_publishes := F |>))
              | _ => NONE
End
