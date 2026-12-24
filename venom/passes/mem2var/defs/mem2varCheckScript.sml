(*
 * Executable checks for Mem2Var's two text premises, m2v_promotable_wf and
 * m2v_return_size_bounded.  STATED, NOT PROVED: every Theorem here ends in
 * `cheat`.
 *
 * The store check is the every-path form of writes_on_all_paths.  A load of a
 * slot passes when a store to the slot is earlier in its block, or its block
 * cannot be reached from the entry along blocks with no store to the slot.
 * The search is the one of defsReachCheck, for any predicate on instructions
 * in place of "writes v".
 *)
Theory mem2varCheck
Ancestors
  mem2varDefs defsReachCheck dfgDefs venomWf venomInst list

(* ===== Blocks reached along blocks with no instruction in P ===== *)

(* One sweep: add the successors of each block in R with no instruction in P. *)
Definition avoid_sweep_by_def:
  avoid_sweep_by P [] R = R /\
  avoid_sweep_by P (bb::bbs) R =
    avoid_sweep_by P bbs
      (if MEM bb.bb_label R /\ ~EXISTS P bb.bb_instructions then
         FILTER (\s. ~MEM s R) (bb_succs bb) ++ R
       else R)
End

(* Sweep until nothing is added; NONE when the fuel runs out first. *)
Definition avoid_reach_by_def:
  avoid_reach_by P bbs (0:num) R = NONE /\
  avoid_reach_by P bbs (SUC n) R =
    let R' = avoid_sweep_by P bbs R in
    if LENGTH R' = LENGTH R then SOME R else avoid_reach_by P bbs n R'
End

(* The landed search is the instance "writes v". *)
Theorem avoid_reach_by_writes:
  !v bbs n R.
    avoid_reach_by (\inst. MEM v inst.inst_outputs) bbs n R =
    avoid_reach v bbs n R
Proof
  cheat
QED

(* ===== Store before load ===== *)

Definition m2v_slot_store_def:
  m2v_slot_store alloca_out inst <=>
    inst.inst_opcode = MSTORE /\ MEM (Var alloca_out) inst.inst_operands
End

Definition m2v_slot_load_def:
  m2v_slot_load alloca_out inst <=>
    (inst.inst_opcode = MLOAD \/ inst.inst_opcode = RETURN) /\
    MEM (Var alloca_out) inst.inst_operands
End

(* Every load of the slot follows a store to it in the list. *)
Definition m2v_loads_after_store_def:
  m2v_loads_after_store alloca_out [] = T /\
  m2v_loads_after_store alloca_out (inst::rest) =
    (m2v_slot_store alloca_out inst \/
     ~m2v_slot_load alloca_out inst /\ m2v_loads_after_store alloca_out rest)
End

(* R holds every block that some path from the entry reaches with no store to
   the slot before it. *)
Definition m2v_stores_before_loads_check_def:
  m2v_stores_before_loads_check fn alloca_out <=>
    case fn.fn_blocks of
      [] => T
    | entry_bb :: _ =>
        case avoid_reach_by (m2v_slot_store alloca_out) fn.fn_blocks
               (avoid_fuel fn.fn_blocks) [entry_bb.bb_label] of
          NONE => F
        | SOME R =>
            EVERY (\bb. ~MEM bb.bb_label R \/
                        m2v_loads_after_store alloca_out bb.bb_instructions)
              fn.fn_blocks
End

Definition m2v_promotable_wf_check_def:
  m2v_promotable_wf_check fn <=>
    let dfg = dfg_build_function fn in
    EVERY
      (\inst.
         case (inst.inst_outputs, inst.inst_operands) of
           ([alloca_out], [Lit size_word]) =>
             inst.inst_opcode = ALLOCA /\ size_word = 32w /\
             m2v_can_promote_alloca alloca_out
               (dfg_get_uses dfg alloca_out) ==>
             m2v_stores_before_loads_check fn alloca_out
         | _ => T)
      (fn_insts fn)
End

Theorem m2v_promotable_wf_check_sound:
  !fn. m2v_promotable_wf_check fn ==> m2v_promotable_wf fn
Proof
  cheat
QED

(* ===== Return size ===== *)

Definition m2v_return_size_check_def:
  m2v_return_size_check fn <=>
    let promos = m2v_promo_list fn in
    EVERY
      (\bb. EVERY
         (\inst.
            inst.inst_opcode = RETURN ==>
            EVERY
              (\(ao, pvar, sz).
                 sz = 32 /\ MEM (Var ao) inst.inst_operands ==>
                 case inst.inst_operands of
                   [Var v; Lit n] => v = ao /\ w2n n <= sz
                 | _ => F)
              promos)
         bb.bb_instructions)
      fn.fn_blocks
End

Theorem m2v_return_size_check_sound:
  !fn. m2v_return_size_check fn ==> m2v_return_size_bounded fn
Proof
  cheat
QED
