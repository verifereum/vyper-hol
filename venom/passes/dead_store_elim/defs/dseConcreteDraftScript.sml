(*
 * NOT FOR LANDING. Scratch trial draft: a concrete executable memory
 * dead-store analysis for the DSE pass at AddrSp_Memory, and a copy of
 * the pass without its NOP-clearing calls.
 *)
Theory dseConcreteDraft
Ancestors
  deadStoreElimCheckerDefs deadStoreElimDefs basePtrDefs cfgDefs dfgDefs
  memLocDefs passSharedDefs passTransform venomInst list rich_list

(* Every instruction with its block label and index. *)
Definition dse_positions_def:
  dse_positions fn =
    FLAT (MAP (\bb. MAP (\(j,inst). (bb.bb_label, j, inst))
                        (ZIP (COUNT_LIST (LENGTH bb.bb_instructions),
                              bb.bb_instructions)))
              fn.fn_blocks)
End

(* The locations an instruction touches that join an alias set:
   the empty location never does. *)
Definition dse_access_locs_def:
  dse_access_locs dfg bp inst =
    FILTER (\l. l <> ml_empty)
      [bp_get_read_location dfg bp inst AddrSp_Memory;
       bp_get_write_location dfg bp inst AddrSp_Memory]
End

Definition dse_reach_labels_def:
  dse_reach_labels cfg fn lbl =
    FUNPOW (\ls. nub (ls ++ FLAT (MAP (cfg_succs_of cfg) ls)))
           (LENGTH fn.fn_blocks) (cfg_succs_of cfg lbl)
End

Definition dse_reachable_after_def:
  dse_reachable_after cfg fn bb idx lbl j <=>
    MEM lbl (dse_reach_labels cfg fn bb.bb_label) \/
    (lbl = bb.bb_label /\ (idx:num) < j)
End

Definition dse_alias_others_def:
  dse_alias_others dfg bp fn bb idx loc =
    FILTER (\(lbl,j,inst).
              ~(lbl = bb.bb_label /\ j = idx) /\
              EXISTS (\l. may_overlap l loc) (dse_access_locs dfg bp inst))
           (dse_positions fn)
End

(* The store location's dynamic allocation (DALLOCA or BUMP), if any. *)
Definition dse_dynamic_root_def:
  dse_dynamic_root fn (store_loc : mem_loc) =
    case store_loc.ml_alloca of
      SOME a => if allocation_is_dynamic (dfg_build_function fn) a
                then (case a of Allocation aid => SOME aid) else NONE
    | NONE => NONE
End

Definition dse_reach_all_step_def:
  dse_reach_all_step cfg lbls =
    nub (lbls ++ FLAT (MAP (cfg_succs_of cfg) lbls))
End

(* No aliasing read at or after index k of rbb, nor in any block reachable
   from rbb. *)
Definition dse_no_read_from_def:
  dse_no_read_from dfg cfg aliases bp store_loc space fn rbb k <=>
    let reached = FUNPOW (dse_reach_all_step cfg) (SUC (LENGTH fn.fn_blocks))
                    (cfg_succs_of cfg rbb.bb_label) in
    ~EXISTS (dse_inst_reads_alias dfg aliases bp space store_loc)
       (DROP k rbb.bb_instructions) /\
    EVERY (\lbl.
      EVERY (\l. MEM l reached) (cfg_succs_of cfg lbl) /\
      ~EXISTS (\bb'. bb'.bb_label = lbl /\
                     EXISTS (dse_inst_reads_alias dfg aliases bp space
                               store_loc) bb'.bb_instructions)
              fn.fn_blocks)
      reached
End

(* Once the walk passes the store's dynamic allocation with no clobber on
   the way, later writes no longer kill the store: every such point must
   have no aliasing read from it on. *)
Definition dse_rerun_dead_check_def:
  dse_rerun_dead_check dfg cfg aliases bp store_loc space fn bb inst_idx <=>
    case dse_dynamic_root fn store_loc of
      NONE => T
    | SOME aid =>
        let rest = DROP (SUC inst_idx) bb.bb_instructions in
        let reached = FUNPOW (dse_reach_step dfg cfg bp space store_loc fn)
                        (SUC (LENGTH fn.fn_blocks))
                        (cfg_succs_of cfg bb.bb_label) in
        EVERY (\rbb. EVERY (\k.
          (EL k rbb.bb_instructions).inst_id = aid ==>
          ((rbb <> bb \/ k <= inst_idx \/
            EXISTS (dse_inst_clobbers dfg bp space store_loc)
              (TAKE (k - SUC inst_idx) rest)) /\
           (EXISTS (dse_inst_clobbers dfg bp space store_loc) rest \/
            ~MEM rbb.bb_label reached \/
            EXISTS (dse_inst_clobbers dfg bp space store_loc)
              (TAKE k rbb.bb_instructions))) \/
          dse_no_read_from dfg cfg aliases bp store_loc space fn rbb k)
          (COUNT_LIST (LENGTH rbb.bb_instructions))) fn.fn_blocks
End

(* rerun = F gives the pinned walk, rerun = T adds the rerun rule. *)
Definition dse_pin_live_def:
  dse_pin_live rerun dfg cfg bp fn bb idx loc <=>
    loc.ml_size <> SOME 0 /\
    let others = dse_alias_others dfg bp fn bb idx loc in
    others <> [] /\
    if EVERY (\(lbl,j,inst).
                ~may_overlap (bp_get_write_location dfg bp inst AddrSp_Memory)
                             loc) others
    then EXISTS (\(lbl,j,inst). dse_reachable_after cfg fn bb idx lbl j) others
    else ~(dse_not_live_check dfg cfg FEMPTY bp loc AddrSp_Memory fn bb idx /\
           (rerun ==>
            dse_rerun_dead_check dfg cfg FEMPTY bp loc AddrSp_Memory fn bb idx))
End

Definition dse_pin_dead_def:
  dse_pin_dead rerun dfg cfg bp fn bb idx <=>
    let inst = EL idx bb.bb_instructions in
    let loc = bp_get_write_location dfg bp inst AddrSp_Memory in
    loc <> ml_empty /\
    ~loc.ml_volatile /\
    (ml_is_fixed loc \/ IS_SOME loc.ml_alloca) /\
    EVERY (\out. dfg_get_uses dfg out = []) inst.inst_outputs /\
    effects_in_space AddrSp_Memory inst /\
    ~dse_pin_live rerun dfg cfg bp fn bb idx loc
End

Definition dse_mem_dead_ids_def:
  dse_mem_dead_ids rerun fn =
    let cfg = cfg_analyze fn in
    let dfg = dfg_build_function fn in
    let bp = bp_analyze cfg fn in
    FLAT (MAP (\lbl.
      case lookup_block lbl fn.fn_blocks of
        NONE => []
      | SOME bb =>
          MAP (\j. (EL j bb.bb_instructions).inst_id)
              (FILTER (dse_pin_dead rerun dfg cfg bp fn bb)
                      (COUNT_LIST (LENGTH bb.bb_instructions))))
      cfg.cfg_dfs_pre)
End

Definition dse_inst_list_def:
  dse_inst_list ids space inst =
    if MEM inst.inst_id ids /\ is_memory_def_opcode space inst.inst_opcode
    then mk_nop_inst inst
    else inst
End

Definition dse_round_list_def:
  dse_round_list ids space fn =
    function_map_transform (block_map_transform (dse_inst_list ids space)) fn
End

Definition dse_mem_iterate_def:
  (dse_mem_iterate 0 fn = fn) /\
  (dse_mem_iterate (SUC n) fn =
     case dse_mem_dead_ids T fn of
       [] => fn
     | ids => dse_mem_iterate n (dse_round_list ids AddrSp_Memory fn))
End

(* Each productive round turns at least one store into a NOP. *)
Definition dse_mem_function_def:
  dse_mem_function fn = dse_mem_iterate (SUC (LENGTH (fn_insts fn))) fn
End

Definition dse_function_space_keep_nops_def:
  dse_function_space_keep_nops analysis_fn space fn =
    case dse_iterate (analysis_fn space) space fn of
      SOME fn' => fn'
    | NONE => fn
End

Definition dse_function_keep_nops_def:
  dse_function_keep_nops analysis_fn fn =
    let fn1 = dse_function_space_keep_nops analysis_fn AddrSp_Memory fn in
    let fn2 = dse_function_space_keep_nops analysis_fn AddrSp_Storage fn1 in
    dse_function_space_keep_nops analysis_fn AddrSp_Transient fn2
End

(* Liveness that ignores the store's own reads. *)
Definition block_has_unclobbered_read_except_def:
  block_has_unclobbered_read_except id (aliases : alias_sets) bp space
                                    store_loc fn lbl <=>
    let dfg = dfg_build_function fn in
    ?bb j.
      MEM bb fn.fn_blocks /\ bb.bb_label = lbl /\
      j < LENGTH bb.bb_instructions /\
      (EL j bb.bb_instructions).inst_id <> id /\
      (!k. k < j ==>
           ~dse_inst_clobbers dfg bp space store_loc
             (EL k bb.bb_instructions)) /\
      dse_inst_reads_alias dfg aliases bp space store_loc
        (EL j bb.bb_instructions)
End

Definition dse_mem_def_live_except_def:
  dse_mem_def_live_except (cfg : cfg_analysis) (aliases : alias_sets)
                          (bp : bp_result) store_loc (space : addr_space)
                          fn bb inst_idx <=>
    let dfg = dfg_build_function fn in
    let id = (EL inst_idx bb.bb_instructions).inst_id in
    (?j. j > inst_idx /\
         j < LENGTH bb.bb_instructions /\
         (EL j bb.bb_instructions).inst_id <> id /\
         (!k. inst_idx < k /\ k < j ==>
              ~dse_inst_clobbers dfg bp space store_loc
                (EL k bb.bb_instructions)) /\
         dse_inst_reads_alias dfg aliases bp space store_loc
           (EL j bb.bb_instructions)) \/
    (?succ_lbl target_lbl.
       (!k. inst_idx < k /\ k < LENGTH bb.bb_instructions ==>
            ~dse_inst_clobbers dfg bp space store_loc
              (EL k bb.bb_instructions)) /\
       MEM succ_lbl (cfg_succs_of cfg bb.bb_label) /\
       RTC (\a b. MEM b (cfg_succs_of cfg a) /\
                  block_no_full_clobber bp space store_loc fn a)
         succ_lbl target_lbl /\
       block_has_unclobbered_read_except id aliases bp space store_loc fn
         target_lbl)
End

(* Widened dead-store contract: abstract stores with unknown offset or
   size, empty writes, and stores read only by themselves. *)
Definition all_dead_stores_pin_def:
  all_dead_stores_pin dead_ids cfg aliases bp (space : addr_space) fn <=>
    let dfg = dfg_build_function fn in
    !id. id IN dead_ids ==>
      ?bb inst inst_idx.
        MEM bb fn.fn_blocks /\
        inst_idx < LENGTH bb.bb_instructions /\
        EL inst_idx bb.bb_instructions = inst /\
        inst.inst_id = id /\
        is_memory_def_opcode space inst.inst_opcode /\
        inst.inst_outputs = [] /\
        ~(bp_get_write_location dfg bp inst space).ml_volatile /\
        (ml_is_fixed (bp_get_write_location dfg bp inst space) \/
         IS_SOME (bp_get_write_location dfg bp inst space).ml_alloca) /\
        outputs_unused inst fn /\
        effects_in_space space inst /\
        ~dse_mem_def_live_except cfg aliases bp
          (bp_get_write_location dfg bp inst space)
          space fn bb inst_idx
End
