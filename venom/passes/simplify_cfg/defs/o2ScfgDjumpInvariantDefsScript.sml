Theory o2ScfgDjumpInvariantDefs
Ancestors
  cfgTransform venomInst sccpDefs relation pred_set list rich_list arithmetic

Definition fn_def_of_def:
  fn_def_of fn v inst <=>
    inst.inst_outputs = [v] /\
    (?l bb. lookup_block l fn.fn_blocks = SOME bb /\ reachable fn l /\
            MEM inst bb.bb_instructions) /\
    !i. MEM i (fn_insts fn) /\ MEM v i.inst_outputs ==> i = inst
End

Inductive lit_of:
[~lit:]  lit_of fn (Lit k) k
[~copy:] fn_def_of fn z inst /\ inst.inst_opcode = ASSIGN /\
         inst.inst_operands = [op] /\ lit_of fn op k ==> lit_of fn (Var z) k
End

Inductive cds_word:
[~root:] fn_def_of fn c inst /\ inst.inst_opcode = CALLDATASIZE ==> cds_word fn (Var c)
[~copy:] fn_def_of fn c inst /\ inst.inst_opcode = ASSIGN /\
         inst.inst_operands = [op] /\ cds_word fn op ==> cds_word fn (Var c)
End

(* c is a CALLDATASIZE output defined earlier in the block holding inst *)
Definition cds_local_def:
  cds_local fn inst c <=>
    ?l bb pre post ci v. lookup_block l fn.fn_blocks = SOME bb /\
      bb.bb_instructions = pre ++ [inst] ++ post /\
      c = Var v /\ MEM ci pre /\ ci.inst_opcode = CALLDATASIZE /\ fn_def_of fn v ci
End

Definition cds_operand_def:
  cds_operand local fn inst c <=> if local then cds_local fn inst c else cds_word fn c
End

Inductive cds_short:
[~lt:]   fn_def_of fn y inst /\ inst.inst_opcode = LT /\ inst.inst_operands = [c; k] /\
         lit_of fn k 4w /\ cds_operand local fn inst c ==> cds_short local fn (Var y)
[~gt4:]  fn_def_of fn y inst /\ inst.inst_opcode = GT /\ inst.inst_operands = [k; c] /\
         lit_of fn k 4w /\ cds_operand local fn inst c ==> cds_short local fn (Var y)
[~copy:] fn_def_of fn y inst /\ inst.inst_opcode = ASSIGN /\
         inst.inst_operands = [op] /\ cds_short local fn op ==> cds_short local fn (Var y)
End

Inductive cds_check:
[~iz:]   fn_def_of fn y inst /\ inst.inst_opcode = ISZERO /\
         inst.inst_operands = [op] /\ cds_short local fn op ==> cds_check local fn (Var y)
[~gt:]   fn_def_of fn y inst /\ inst.inst_opcode = GT /\ inst.inst_operands = [c; k] /\
         lit_of fn k 3w /\ cds_operand local fn inst c ==> cds_check local fn (Var y)
[~lt3:]  fn_def_of fn y inst /\ inst.inst_opcode = LT /\ inst.inst_operands = [k; c] /\
         lit_of fn k 3w /\ cds_operand local fn inst c ==> cds_check local fn (Var y)
[~copy:] fn_def_of fn y inst /\ inst.inst_opcode = ASSIGN /\
         inst.inst_operands = [op] /\ cds_check local fn op ==> cds_check local fn (Var y)
End

Inductive sel_dep:
[~root:] fn_def_of fn v inst /\ inst.inst_opcode = CALLDATALOAD ==> sel_dep local fn (Var v)
[~shr:]  fn_def_of fn v inst /\ inst.inst_opcode = SHR /\ inst.inst_operands = [n; u] /\
         lit_of fn n k /\ sel_dep local fn u ==> sel_dep local fn (Var v)
[~lit:]  fn_def_of fn v inst /\ (inst.inst_opcode = EQ \/ inst.inst_opcode = XOR) /\
         (inst.inst_operands = [u; m] \/ inst.inst_operands = [m; u]) /\
         lit_of fn m k /\ sel_dep local fn u ==> sel_dep local fn (Var v)
[~un:]   fn_def_of fn v inst /\
         (inst.inst_opcode = ISZERO \/ inst.inst_opcode = NOT \/ inst.inst_opcode = ASSIGN) /\
         inst.inst_operands = [u] /\ sel_dep local fn u ==> sel_dep local fn (Var v)
[~and:]  fn_def_of fn v inst /\ inst.inst_opcode = AND /\
         (inst.inst_operands = [x; u] \/ inst.inst_operands = [u; x]) /\
         sel_dep local fn u /\ cds_check local fn x ==> sel_dep local fn (Var v)
[~phi:]  fn_def_of fn v inst /\ inst.inst_opcode = PHI /\
         (* bl: the PHI's block; only operands from reachable CFG predecessors count *)
         (?l op. MEM (l, op) (sccp_phi_pairs inst.inst_operands) /\ reachable fn l /\ fn_succ fn l bl) /\
         (!l op. MEM (l, op) (sccp_phi_pairs inst.inst_operands) /\ reachable fn l /\ fn_succ fn l bl ==>
                 sel_dep local fn op) /\
         lookup_block bl fn.fn_blocks = SOME bb /\ MEM inst bb.bb_instructions
         ==> sel_dep local fn (Var v)
End

Definition reach_avoiding_def:
  reach_avoiding fn P a b <=> RTC (\x y. fn_succ fn x y /\ x NOTIN P) a b
End

Definition djmp_lists_def:
  djmp_lists fn d l <=>
    ?bb sel ops. lookup_block d fn.fn_blocks = SOME bb /\ bb.bb_instructions <> [] /\
      (LAST bb.bb_instructions).inst_opcode = DJMP /\
      (LAST bb.bb_instructions).inst_operands = sel :: ops /\ MEM (Label l) ops
End

(* An edge from an unconditional terminator or a protected branch test. *)
Definition stable_edge_def:
  stable_edge local fn x y <=>
    ?xb t. lookup_block x fn.fn_blocks = SOME xb /\ xb.bb_instructions <> [] /\
      t = LAST xb.bb_instructions /\ MEM y (bb_succs xb) /\
      ( t.inst_opcode = JMP \/ t.inst_opcode = DJMP \/
        (?c a b. t.inst_opcode = JNZ /\ t.inst_operands = [c; a; b] /\
                 (sel_dep local fn c \/
                  (fn_entry_label fn = SOME x /\ cds_check local fn c))) )
End

(* x -> y by a JMP from a block outside P *)
Definition jmp_out_def:
  jmp_out fn P x y <=>
    x NOTIN P /\ ?xb. lookup_block x fn.fn_blocks = SOME xb /\ xb.bb_instructions <> [] /\
      (LAST xb.bb_instructions).inst_opcode = JMP /\
      (LAST xb.bb_instructions).inst_operands = [Label y]
End

(* every ASSERT in insts checks calldata size (positive, so monotone in local) *)
Definition asserts_cds_def:
  asserts_cds local fn insts <=>
    !i. MEM i insts /\ i.inst_opcode = ASSERT ==>
        ?c. i.inst_operands = [c] /\ cds_check local fn c
End

(* some stable entry-to-b path has no selector ASSERT before inst *)
Definition clean_path_def:
  clean_path local fn b inst <=>
    ?entry path bb pre post. fn_entry_label fn = SOME entry /\ path <> [] /\
      HD path = entry /\ LAST path = b /\
      (!i. SUC i < LENGTH path ==> stable_edge local fn (EL i path) (EL (SUC i) path)) /\
      (!x xb. MEM x (FRONT path) /\ lookup_block x fn.fn_blocks = SOME xb ==>
              asserts_cds local fn xb.bb_instructions) /\
      lookup_block b fn.fn_blocks = SOME bb /\
      bb.bb_instructions = pre ++ [inst] ++ post /\ asserts_cds local fn pre
End

Definition djmp_sticky_def:
  djmp_sticky local fn P b <=>
    ?bb. lookup_block b fn.fn_blocks = SOME bb /\ bb.bb_instructions <> [] /\
    ( (* S1 *) bb_succs bb = []
    \/ (* S2 *)
      (?c t e. (LAST bb.bb_instructions).inst_opcode = JNZ /\
         (LAST bb.bb_instructions).inst_operands = [c; Label t; Label e] /\
         sel_dep local fn c /\ clean_path local fn b (LAST bb.bb_instructions) /\
         (!x. RTC (fn_succ fn) t x ==> ~reach_avoiding fn P e x) /\
         (* each P block closing the miss region is reached from e by JMPs only,
            so it inherits this block's clean path *)
         !p. p IN P /\ reach_avoiding fn P e p ==> RTC (jmp_out fn P) e p)
    \/ (* S3 *)
      (?inst c. MEM inst (FRONT bb.bb_instructions) /\ inst.inst_opcode = ASSERT /\
         inst.inst_operands = [c] /\ sel_dep local fn c /\ clean_path local fn b inst)
    \/ (* S4 *)
      (?d e ebb op. d <> b /\ djmp_lists fn d b /\ fn_entry_label fn = SOME e /\
         lookup_block e fn.fn_blocks = SOME ebb /\ ebb.bb_instructions <> [] /\
         (LAST ebb.bb_instructions).inst_opcode = JNZ /\
         (LAST ebb.bb_instructions).inst_operands = [op; Label d; Label b] /\
         cds_check local fn op) )
End

Definition djmp_anchored_def:
  djmp_anchored local fn d <=>
    ?e ebb. fn_entry_label fn = SOME e /\ lookup_block e fn.fn_blocks = SOME ebb /\
      asserts_cds local fn ebb.bb_instructions /\
      ( e = d
      \/ (ebb.bb_instructions <> [] /\ (LAST ebb.bb_instructions).inst_opcode = JMP /\
          (LAST ebb.bb_instructions).inst_operands = [Label d])
      \/ (?op f. ebb.bb_instructions <> [] /\ (LAST ebb.bb_instructions).inst_opcode = JNZ /\
          (LAST ebb.bb_instructions).inst_operands = [op; Label d; Label f] /\
          cds_check local fn op) )
End

Definition is_djmp_block_def:
  is_djmp_block fn d bb <=>
    lookup_block d fn.fn_blocks = SOME bb /\ bb.bb_instructions <> [] /\
    (LAST bb.bb_instructions).inst_opcode = DJMP
End

(* The dispatchers are anchored and both targets of a binary DJMP are sticky. *)
Definition scfg_djmp_inv_def:
  scfg_djmp_inv local fn <=>
    (!d bb. is_djmp_block fn d bb ==>
            djmp_anchored local fn d /\ asserts_cds local fn bb.bb_instructions /\
            2 <= LENGTH (bb_succs bb)) /\
    ?P. (!d bb l. is_djmp_block fn d bb /\ LENGTH (bb_succs bb) = 2 /\
                  djmp_lists fn d l ==> l IN P) /\
        (!p. p IN P ==> djmp_sticky local fn P p)
End
