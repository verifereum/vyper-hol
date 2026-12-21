Theory o2FnRowCheck
Ancestors
  o2PassContract o1PassContract fnScheduleRowContract
  o2UnitShapeDefs unitShapeDefs venomPassSchedule venomPassDispatcher
  venomFnScheduleRunner irSupply venomWeakSsaDefs callLayoutDefs
  fmpRestoreCheck cfgWf venomWf venomInst list o2ScfgDjumpInvariantDefs
  firstRepeatCfg firstRepeatPhi

Definition o2_fn_row_def:
  o2_fn_row (k : num) fn <=>
    (* R1 opcode absence, every row *)
    EVERY (\inst. inst.inst_opcode <> MEMTOP) (fn_insts fn) /\
    (* R2 pre-SSA input of the first SimplifyCFG and MakeSSA *)
    (k <= 1 ==> EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn)) /\
    (* R3 parameter instructions only in the entry block, up to the
       SimplifyCFG at position 13 *)
    (k <= 12 ==>
       EVERY (\bb. no_param_insts bb.bb_instructions) (TL fn.fn_blocks)) /\
    (* R4 pre-FMP syntax up to FmpLowering's input *)
    (k <= 37 ==> pre_fmp_syntax_ok fn) /\
    (* R5 definite assignment: row zero, and MakeSSA's three inputs *)
    (MEM k [0; 1; 9; 38] ==> fn_defs_reach_uses fn) /\
    (* R6 PHI input facts at the second and third MakeSSA inputs *)
    (MEM k [9; 38] ==>
       fn_phi_operands_single_def fn /\ fn_phis_cover_preds fn /\
       fn_phi_outputs_single_def fn /\
       (!bb inst. MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
          inst.inst_opcode = PHI ==>
          ALL_DISTINCT (MAP FST (phi_pairs inst.inst_operands)) /\
          !l v. MEM (l,v) (phi_pairs inst.inst_operands) ==>
            fn_cfg_edge fn l bb.bb_label)) /\
    (* R7 every block reachable, where a reader asks it *)
    ((1 <= k /\ k <= 4) \/ (7 <= k /\ k <= 9) \/ (13 <= k /\ k <= 18) \/
     (23 <= k /\ k <= 38) \/ (42 <= k /\ k <= 57) ==> all_reachable fn) /\
    (* R8 full SSA *)
    (2 <= k /\ k <= 59 /\ ~MEM k [6; 9; 12; 20; 21; 22; 38; 41] ==>
       wf_ssa fn) /\
    (* R9 weak SSA after each SCCP until the next SimplifyCFG *)
    (MEM k [6; 12; 20; 21; 22; 41] ==> ssa_weak fn) /\
    (* R10 pseudo-instructions first in every block *)
    (k = 2 \/ (10 <= k /\ k <= 17) \/ (39 <= k /\ k <= 58) ==>
       fn_pseudos_prefix fn) /\
    (* R11 no ALLOCA after ConcretizeMemLoc, up to SingleUseExpansion *)
    (37 <= k ==>
       EVERY (\inst. inst.inst_opcode <> ALLOCA) (fn_insts fn)) /\
    (* R12 canonical parameter prefix from FmpLowering to FmpPrune *)
    (38 <= k /\ k <= 55 ==> canonical_param_prefix fn) /\
    (* R13 no ADD with a label second, up to AlgebraicOptimization's last input *)
    (k <= 47 ==>
       EVERY (\inst. inst.inst_opcode = ADD ==>
                ~?op l. inst.inst_operands = [op; Label l]) (fn_insts fn)) /\
    (k <= 8 ==> EVERY (\v. ~isPREFIX "alloca_" v) (fn_ir_vars fn)) /\
    (* No DLOAD or DLOADBYTES from LowerDload through the three DSE inputs. *)
    (27 <= k /\ k <= 30 ==>
       EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) (fn_insts fn)) /\
    (k <= 37 ==> fn_first_repeat_preds_bounded fn) /\
    (k <= 38 ==> fn_first_repeat_phis_non_degenerate fn) /\
    (2 <= k /\ k <= 15 ==> fn_phi_operand_defs_assign_or_phi fn) /\
    (MEM k [0; 1; 9] ==> fn_nonassign_outputs_single_def fn)
End

Definition o2_fn_row_no_djmp_def:
  o2_fn_row_no_djmp k fn <=>
    o2_fn_row k fn /\ EVERY (\inst. inst.inst_opcode <> DJMP) (fn_insts fn)
End

Definition o2_fn_row_djmp_inv_def:
  o2_fn_row_djmp_inv k fn <=>
    o2_fn_row k fn /\ (k <= 41 ==> scfg_djmp_inv (k <= 16) fn)
End
