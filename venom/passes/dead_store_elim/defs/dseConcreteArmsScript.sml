(*
 * NOT FOR LANDING. Scratch: tags each store the draft memory analysis
 * deletes with the rule that decides it, for a harness run. The tags run
 * on the walk without the rerun rule; "rerun" marks a store that rule keeps.
 *)
Theory dseConcreteArms
Ancestors
  dseConcreteDraft deadStoreElimCheckerDefs deadStoreElimDefs basePtrDefs
  cfgDefs dfgDefs memLocDefs venomInst list rich_list

Definition dse_arm_tag_def:
  dse_arm_tag dfg cfg bp fn bb j =
    let inst = EL j bb.bb_instructions in
    let loc = bp_get_write_location dfg bp inst AddrSp_Memory in
    if ~dse_pin_dead T dfg cfg bp fn bb j then "rerun"
    else if inst.inst_outputs <> [] then "outputs"
    else if loc.ml_size = SOME 0 then "empty"
    else if ~ml_is_fixed loc then "unfixed"
    else if dse_not_live_check dfg cfg FEMPTY bp loc AddrSp_Memory fn bb j
    then "landed"
    else if dse_alias_others dfg bp fn bb j loc = [] then "alone"
    else "reads-only"
End

Definition dse_arm_tags_def:
  dse_arm_tags fn =
    let cfg = cfg_analyze fn in
    let dfg = dfg_build_function fn in
    let bp = bp_analyze cfg fn in
    FLAT (MAP (\lbl.
      case lookup_block lbl fn.fn_blocks of
        NONE => []
      | SOME bb =>
          MAP (dse_arm_tag dfg cfg bp fn bb)
              (FILTER (dse_pin_dead F dfg cfg bp fn bb)
                      (COUNT_LIST (LENGTH bb.bb_instructions))))
      cfg.cfg_dfs_pre)
End

Definition dse_arm_rounds_def:
  (dse_arm_rounds 0 fn = []) /\
  (dse_arm_rounds (SUC n) fn =
     case dse_mem_dead_ids F fn of
       [] => []
     | ids => dse_arm_tags fn ++
              dse_arm_rounds n (dse_round_list ids AddrSp_Memory fn))
End

Definition dse_arm_all_def:
  dse_arm_all fn = dse_arm_rounds (SUC (LENGTH (fn_insts fn))) fn
End
