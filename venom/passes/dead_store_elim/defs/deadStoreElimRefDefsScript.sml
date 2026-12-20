Theory deadStoreElimRefDefs
Ancestors
  deadStoreElimDefs memSSADefs memAliasDefs memLocDefs dominatorDefs
  basePtrDefs dfgDefs cfgDefs venomInst passTransform passSharedDefs
  list rich_list finite_map While option

Definition dse_dynamic_root_def:
  dse_dynamic_root fn (store_loc : mem_loc) =
    case store_loc.ml_alloca of
      SOME a => if allocation_is_dynamic (dfg_build_function fn) a
                then (case a of Allocation aid => SOME aid) else NONE
    | NONE => NONE
End

Definition dse_ref_index_location_def:
  dse_ref_index_location occurrence loc (aliases, index) =
    if loc.ml_size = SOME 0 then (aliases, index)
    else
      (ma_add_location aliases loc,
       index |+ (loc, occurrence :: fmap_lookup_list index loc))
End

Definition dse_ref_access_index_def:
  dse_ref_access_index dfg bp space fn =
    FOLDL (\state bb.
      FOLDL (\state idx.
        let inst = EL idx bb.bb_instructions in
        let occurrence = (bb.bb_label, idx, inst) in
        let read_loc = bp_get_read_location dfg bp inst space in
        let write_loc = bp_get_write_location dfg bp inst space in
        dse_ref_index_location occurrence write_loc
          (dse_ref_index_location occurrence read_loc state))
        state (COUNT_LIST (LENGTH bb.bb_instructions)))
      (FEMPTY, FEMPTY) fn.fn_blocks
End

Definition dse_ref_reachable_after_def:
  dse_ref_reachable_after cfg start_label (start_index : num) label index <=>
    (start_label = label /\ start_index < index) \/
    EXISTS (\succ. MEM label (SND (dfs_pre_walk cfg.cfg_succs [] succ)))
      (cfg_succs_of cfg start_label)
End

Definition dse_ref_reads_only_def:
  (dse_ref_reads_only dfg bp cfg space removed alias_set start_label start_index
     query_id some_reachable [] = SOME some_reachable) /\
  (dse_ref_reads_only dfg bp cfg space removed alias_set start_label start_index
     query_id some_reachable ((label, index, inst)::rest) =
    if inst.inst_id = query_id then
      dse_ref_reads_only dfg bp cfg space removed alias_set start_label start_index
        query_id some_reachable rest
    else
      let current = if MEM inst.inst_id removed then mk_nop_inst inst else inst in
      if MEM (bp_get_write_location dfg bp current space) alias_set then NONE
      else
        dse_ref_reads_only dfg bp cfg space removed alias_set start_label start_index
          query_id
          (some_reachable \/ dse_ref_reachable_after cfg start_label start_index
            label index) rest)
End

Definition dse_ref_access_location_def:
  dse_ref_access_location get_access ms id =
    OPTION_MAP mn_loc
      (OPTION_BIND (get_access ms id) (FLOOKUP ms.ms_nodes))
End

Datatype:
  dse_ref_scan_result =
    DseRefRead | DseRefClobbered | DseRefEnd bool
End

Definition dse_ref_scan_def:
  (dse_ref_scan aliases ms query_loc dynamic_id reran [] = DseRefEnd reran) /\
  (dse_ref_scan aliases ms query_loc dynamic_id reran (inst::rest) =
    let reran = (reran \/ dynamic_id = SOME inst.inst_id) in
    let read_loc = dse_ref_access_location mem_ssa_get_memory_use ms
                     inst.inst_id in
    if (case read_loc of SOME loc => ma_may_alias aliases loc query_loc
                       | NONE => F) then
      DseRefRead
    else
      let write_loc = dse_ref_access_location mem_ssa_get_memory_def ms
                        inst.inst_id in
      if ~reran /\ (case write_loc of SOME loc => completely_contains loc query_loc
                                    | NONE => F) then DseRefClobbered
      else dse_ref_scan aliases ms query_loc dynamic_id reran rest)
End

Definition dse_ref_walk_step_def:
  dse_ref_walk_step aliases ms query_loc dynamic_id cfg fn =
    \(work, visited, live).
      case work of
        [] => ([], visited, live)
      | (label, start_index, reran)::rest =>
          case lookup_block label fn.fn_blocks of
            NONE => (rest, visited, live)
          | SOME bb =>
              case dse_ref_scan aliases ms query_loc dynamic_id reran
                     (DROP start_index bb.bb_instructions) of
                DseRefRead => (rest, visited, T)
              | DseRefClobbered => (rest, visited, F)
              | DseRefEnd reran' =>
                  let (work', visited') = FOLDL (\(pending, seen) succ.
                    let point = (succ, 0, reran') in
                    if MEM point seen then (pending, seen)
                    else (point::pending, point::seen)) (rest, visited)
                    (cfg_succs_of cfg label) in
                  (work', visited', F)
End

Definition dse_ref_mem_def_live_def:
  dse_ref_mem_def_live dfg cfg bp space fn ms aliases index removed bb idx query_loc =
    if query_loc.ml_size = SOME 0 then F
    else
      let aliases = if query_loc IN FDOM aliases then aliases
                    else ma_add_location aliases query_loc in
      let alias_set = nub (query_loc :: fmap_lookup_list aliases query_loc) in
      let insts = nub (FLAT (MAP (fmap_lookup_list index) alias_set)) in
      if LENGTH alias_set = 1 /\ LENGTH insts = 1 then F
      else
        let query_id = (EL idx bb.bb_instructions).inst_id in
        case dse_ref_reads_only dfg bp cfg space removed alias_set bb.bb_label idx
               query_id F insts of
          SOME some_reachable => some_reachable
        | NONE =>
            let dynamic_id = dse_dynamic_root fn query_loc in
            let work = [(bb.bb_label, SUC idx, F)] in
            case OWHILE (\(pending, _, live). pending <> [] /\ ~live)
                   (dse_ref_walk_step aliases ms query_loc dynamic_id cfg fn)
                   (work, [], F) of
              SOME (_, _, live) => live
            | NONE => T
End

Definition dse_ref_candidate_def:
  dse_ref_candidate dfg space inst loc <=>
    if loc.ml_volatile then F
    else if ~ml_is_fixed loc /\ loc.ml_alloca = NONE then F
    else if EXISTS (\out. dfg_get_uses dfg out <> []) inst.inst_outputs then F
    else effects_in_space space inst
End

Definition dse_ref_definition_occurrences_def:
  dse_ref_definition_occurrences cfg ms fn =
    FLAT (MAP (\label.
      case lookup_block label fn.fn_blocks of
        NONE => []
      | SOME bb =>
          FLAT (MAP (\idx.
            case OPTION_BIND
                   (mem_ssa_get_memory_def ms (EL idx bb.bb_instructions).inst_id)
                   (FLOOKUP ms.ms_nodes) of
              SOME (MnDef _ _ loc) => [(bb, idx, loc)]
            | _ => []) (COUNT_LIST (LENGTH bb.bb_instructions)))) cfg.cfg_dfs_pre)
End

Definition dse_ref_mark_volatile_def:
  dse_ref_mark_volatile (ms, aliases, index) loc =
    let (marked, ms', aliases') = mem_ssa_mark_volatile ms aliases loc in
    let index' = index |+ (marked, fmap_lookup_list index loc) in
    (ms', aliases', index')
End

Definition dse_ref_remove_uses_def:
  dse_ref_remove_uses dfg inst =
    let dfg' = FOLDL (\dfg var. dfg_remove_use dfg var inst.inst_id)
                 dfg (operand_vars inst.inst_operands) in
    let dfg' = FOLDL dfg_remove_def dfg' inst.inst_outputs in
    dfg_set_inst_by_id dfg' (mk_nop_inst inst)
End

Definition dse_ref_consider_def:
  dse_ref_consider cfg bp space fn ms aliases index (dfg, removed) (bb, idx, loc) =
    let inst = EL idx bb.bb_instructions in
    if dse_ref_candidate dfg space inst loc /\
       ~dse_ref_mem_def_live dfg cfg bp space fn ms aliases index removed bb idx loc
    then (dse_ref_remove_uses dfg inst, inst.inst_id :: removed)
    else (dfg, removed)
End

Definition dse_ref_round_def:
  dse_ref_round cfg dom bp space (fn, volatiles, changed : bool) =
    let dfg = dfg_build_function fn in
    let ms = mem_ssa_build cfg dom bp fn space in
    let (aliases, index) = dse_ref_access_index dfg bp space fn in
    let (ms, aliases, index) = FOLDL dse_ref_mark_volatile
                               (ms, aliases, index) volatiles in
    let (_, removed) = FOLDL (dse_ref_consider cfg bp space fn ms aliases index)
                        (dfg, []) (dse_ref_definition_occurrences cfg ms fn) in
    let fn' = function_map_transform (block_map_transform
      (\inst. if MEM inst.inst_id removed then mk_nop_inst inst else inst)) fn in
    (fn', volatiles, removed <> [])
End

Definition dse_ref_function_space_def:
  dse_ref_function_space space fn =
    let cfg = cfg_analyze fn in
    let dom = dom_analyze cfg fn in
    let bp = bp_analyze cfg fn in
    case OWHILE (\(_, _, changed). changed) (dse_ref_round cfg dom bp space)
           (fn, [], T) of
      SOME (fn', _, _) => clear_nops_function fn'
    | NONE => clear_nops_function fn
End
