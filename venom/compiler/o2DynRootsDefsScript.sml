Theory o2DynRootsDefs
Ancestors
  ptrDiscipline dftGasFromListTraceDefs venomExecSemantics contractABI
  venomInst venomState finite_map words list

Datatype:
  root_env = <|
    re_vars : (string, num # num) fmap;
    re_counts : (num, num) fmap;
    re_sites : (num # num, num # num) fmap
  |>
End

Definition empty_roots_def:
  empty_roots = <| re_vars := FEMPTY; re_counts := FEMPTY; re_sites := FEMPTY |>
End

Definition op_root_def:
  op_root roots op = case op of Var u => FLOOKUP roots u | _ => NONE
End

Definition phi_root_def:
  phi_root prev roots inst =
    OPTION_BIND prev (\lbl. OPTION_BIND (resolve_phi lbl inst.inst_operands)
                                       (op_root roots))
End

Definition phis_roots_def:
  phis_roots prev roots [] = roots /\
  phis_roots prev roots (inst::rest) =
    if inst.inst_opcode <> PHI then roots
    else set_prov (phis_roots prev roots rest) inst.inst_outputs (phi_root prev roots inst)
End

Definition entry_roots_def:
  entry_roots fn post R =
    case lookup_block post.vs_current_bb fn.fn_blocks of
      NONE => R
    | SOME bb =>
        R with re_vars := phis_roots post.vs_prev_bb R.re_vars bb.bb_instructions
End


Definition dyn_alloc_site_def:
  dyn_alloc_site inst s =
    if inst.inst_opcode = BUMP then
      (case inst.inst_operands of
         [base_op; size_op] =>
           OPTION_MAP2 (\b z. (w2n b, w2n z))
             (eval_operand base_op s) (eval_operand size_op s)
       | _ => NONE)
    else if inst.inst_opcode = DALLOCA then
      (case inst.inst_operands of
         [size_op] =>
           OPTION_MAP (\z. (w2n s.vs_fmp, ceil32 (w2n z))) (eval_operand size_op s)
       | _ => NONE)
    else NONE
End

Definition gen_derived_root_def:
  gen_derived_root roots inst =
    if inst.inst_opcode = ASSIGN then
      (case inst.inst_operands of [x] => op_root roots x | _ => NONE)
    else if inst.inst_opcode = ADD then
      (case inst.inst_operands of
         [x; y] =>
           (case (op_root roots x, op_root roots y) of
              (SOME r, NONE) => SOME r
            | (NONE, SOME r) => SOME r
            | _ => NONE)
       | _ => NONE)
    else if inst.inst_opcode = SUB then
      (case inst.inst_operands of
         [x; y] => if op_root roots y = NONE then op_root roots x else NONE
       | _ => NONE)
    else NONE
End

Definition gen_step_def:
  gen_step inst s R =
    case dyn_alloc_site inst s of
      SOME site =>
        let aid = inst.inst_id;
            g = (aid, SUC (option_CASE (FLOOKUP R.re_counts aid) 0 I));
            vars = DRESTRICT R.re_vars (COMPL (set inst.inst_outputs))
        in R with <|
             re_vars := (case inst.inst_outputs of
                           ptr :: rest => if MEM ptr rest then vars else vars |+ (ptr, g)
                         | [] => vars);
             re_counts := R.re_counts |+ (aid, SND g);
             re_sites := R.re_sites |+ (g, site) |>
    | NONE =>
        R with re_vars :=
          set_prov R.re_vars inst.inst_outputs (gen_derived_root R.re_vars inst)
End

Definition block_entry_visit_def:
  block_entry_visit fn s <=>
    case lookup_block s.vs_current_bb fn.fn_blocks of
      SOME bb => s.vs_inst_idx = phi_prefix_length bb.bb_instructions
    | NONE => F
End

Definition visit_roots_def:
  visit_roots R ((e,fn,inst,s) : list_visit) =
    if block_entry_visit fn s then entry_roots fn s R else R
End

Definition visit_step_def:
  visit_step R ((e,fn,inst,s) : list_visit) =
    gen_step inst s (visit_roots R (e,fn,inst,s))
End

Definition roots_at_def:
  roots_at (vs : list_visit list) k =
    visit_roots (FOLDL visit_step empty_roots (TAKE k vs)) (EL k vs)
End

Definition frame_visits_def:
  frame_visits p (vs : list_visit list) =
    FILTER (\((q,d,id),f,i,s). q = p) vs
End

Definition le_nonmemory_opcodes_def:
  le_nonmemory_opcodes = [SLOAD; SSTORE; TLOAD; TSTORE; CALLDATALOAD; DLOAD]
End

Definition non_mem_addr_ok_def:
  non_mem_addr_ok fn (roots : string set) <=>
    let pv = pointer_derived_vars fn roots in
    !inst v rest.
      MEM inst (fn_insts fn) /\
      MEM inst.inst_opcode le_nonmemory_opcodes /\
      inst.inst_operands = Var v :: rest ==>
      v NOTIN pv
End

Definition non_ptr_store_ok_def:
  non_ptr_store_ok fn (roots : string set) <=>
    !inst a v.
      MEM inst (fn_insts fn) /\ inst.inst_opcode = MSTORE /\
      inst.inst_operands = [a; Var v] ==>
      v NOTIN pointer_derived_vars fn roots
End
