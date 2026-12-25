(*
 * Load Elimination — Definitions
 *
 * Upstream: vyperlang/vyper@8780b3134 (remove alloca_id)
 *
 * Eliminates redundant loads by tracking available values at each
 * memory location via a set-valued lattice. At join points, value
 * sets are unioned (not intersected). When a load finds:
 *   - Single value → replace with ASSIGN
 *   - Multiple values → insert PHI at join block (0:N prepend),
 *     replace load with ASSIGN from PHI output (1:1 transform)
 *
 * Inserts PHIs before the first instruction of each join block and
 * transforms loads and stores at their original analysis indices.
 *
 * TOP-LEVEL:
 *   load_config, load_lattice, load_transfer, load_analyze
 *   load_elim_inst — per-instruction 1:1 transform
 *   load_phi_prepend — 0:N PHI insertion at join blocks
 *   load_elim_function_supplied — runs all 5 effect types with the caller's supply
 *)

Theory loadElimDefs
Ancestors
  passTransform dfAnalyzeDefs dfgDefs passSharedDefs venomEffects
  memAliasDefs memLocDefs cfgDefs irSupply

(* ===== Analysis configuration ===== *)

(* Store opcode is NONE for read-only address spaces (dload, calldataload).
   Python uses store_opcode=None for these; read-only spaces never have
   their lattice cleared by writes. *)
Datatype:
  load_config = <| lc_load : opcode; lc_store : opcode option |>
End

Definition memory_config_def:
  memory_config = <| lc_load := MLOAD; lc_store := SOME MSTORE |>
End

Definition storage_config_def:
  storage_config = <| lc_load := SLOAD; lc_store := SOME SSTORE |>
End

Definition transient_config_def:
  transient_config = <| lc_load := TLOAD; lc_store := SOME TSTORE |>
End

Definition dload_config_def:
  dload_config = <| lc_load := DLOAD; lc_store := NONE |>
End

Definition calldataload_config_def:
  calldataload_config = <| lc_load := CALLDATALOAD; lc_store := NONE |>
End

Definition config_addr_space_def:
  config_addr_space cfg =
    if cfg.lc_load = MLOAD then AddrSp_Memory
    else if cfg.lc_load = SLOAD then AddrSp_Storage
    else if cfg.lc_load = TLOAD then AddrSp_Transient
    else if cfg.lc_load = CALLDATALOAD then AddrSp_Calldata
    else if cfg.lc_load = DLOAD then AddrSp_Data
    else AddrSp_Memory
End

(* ===== Lattice key: operand or MemoryLocation ===== *)

(* Python uses IROperand | MemoryLocation as lattice keys.
   When base pointer analysis resolves to a fixed location (known
   offset + size), MemoryLocation is used — enabling cross-variable
   elimination. Otherwise, normalized operand is used as fallback. *)
Datatype:
  load_key = LK_Op operand | LK_Loc mem_loc
End

(* ml_is_fixed is now in passSharedDefs *)

(* Which address spaces try MemoryLocation keys for reads?
   Python: MEMORY, TRANSIENT, STORAGE, CALLDATA *)
Definition use_memloc_for_read_def:
  use_memloc_for_read AddrSp_Memory = T /\
  use_memloc_for_read AddrSp_Storage = T /\
  use_memloc_for_read AddrSp_Transient = T /\
  use_memloc_for_read AddrSp_Calldata = T /\
  use_memloc_for_read _ = F
End

(* Which address spaces try MemoryLocation keys for writes?
   Python: MEMORY, TRANSIENT, STORAGE *)
Definition use_memloc_for_write_def:
  use_memloc_for_write AddrSp_Memory = T /\
  use_memloc_for_write AddrSp_Storage = T /\
  use_memloc_for_write AddrSp_Transient = T /\
  use_memloc_for_write _ = F
End

(* ===== Set-valued lattice ===== *)

(* Maps load_key → list of possible value operands.
   Python: Lattice = dict[IROperand | MemoryLocation, OrderedSet[IROperand]].

   OPTION wrapping: load elimination is a must-analysis (join =
   intersection of domains). The identity for intersection is ⊤
   (universal set), which can't be represented as a finite map.
   NONE serves as ⊤. SOME FEMPTY = ⊥ (no facts).

   This is needed because df_analyze uses FOLDL join bottom edge_vals:
   with bottom = NONE, FOLDL meet NONE [v1,v2] = meet(v1,v2).
   Without OPTION wrapping, FOLDL meet FEMPTY [v1,v2] = FEMPTY always
   (intersection with empty = empty), killing all cross-BB propagation. *)
Type load_lattice_raw = ``:(load_key, operand list) fmap``
Type load_lattice = ``:(load_key, operand list) fmap option``

Definition operand_list_union_def:
  operand_list_union l1 l2 =
    l1 ++ FILTER (\x. ~MEM x l1) l2
End

(* Raw join: union values for keys in BOTH lattices.
   Python: common_keys; res[k] = tmp[k] | other[k] *)
Definition load_join_raw_def:
  load_join_raw (l1 : load_lattice_raw) (l2 : load_lattice_raw) =
    FUN_FMAP
      (\k. case (FLOOKUP l1 k, FLOOKUP l2 k) of
             (SOME vs1, SOME vs2) => operand_list_union vs1 vs2
           | _ => [])
      (FDOM l1 INTER FDOM l2)
End

(* OPTION-wrapped join: NONE = ⊤ (identity for meet).
   SOME FEMPTY = ⊥ (no facts, annihilator). *)
Definition load_join_def:
  load_join (l1 : load_lattice) (l2 : load_lattice) =
    case (l1, l2) of
      (NONE, _) => l2
    | (_, NONE) => l1
    | (SOME m1, SOME m2) => SOME (load_join_raw m1 m2)
End

(* Unwrap OPTION lattice for transform/transfer.
   NONE (⊤ / unreached) → no facts (FEMPTY). *)
Definition unwrap_load_lattice_def:
  unwrap_load_lattice (ll_opt : load_lattice) =
    case ll_opt of NONE => FEMPTY | SOME l => l
End

(* normalize_operand and operand_equiv are in dfgDefs *)

(* addr_space_word_scale is in passSharedDefs *)

(* Convert an operand to a MemoryLocation using base pointer analysis.
   Python: get_memloc uses InstAccessOps(ofst=op, size=IRLiteral(word_scale))
   to produce a MemoryLocation with proper size. *)
Definition operand_to_memloc_def:
  operand_to_memloc dfg (bp : bp_result) (addr_sp : addr_space) (Var v) =
    bp_segment_from_ops dfg bp
      <| iao_ofst := Var v;
         iao_size := SOME (Lit (n2w (addr_space_word_scale addr_sp)));
         iao_max_size := SOME (Lit (n2w (addr_space_word_scale addr_sp))) |> /\
  operand_to_memloc dfg bp addr_sp (Lit w) =
    <| ml_offset := SOME (w2n w);
       ml_size := SOME (addr_space_word_scale addr_sp);
       ml_alloca := NONE;
       ml_volatile := F |> /\
  operand_to_memloc dfg bp addr_sp _ = ml_undefined
End

(* Convert load_key to mem_loc for alias checking.
   Matches Python get_memloc: MemoryLocation keys are already memlocs;
   operand keys are converted via base pointer analysis. *)
Definition load_key_to_memloc_def:
  load_key_to_memloc dfg bp addr_sp (LK_Loc loc) = loc /\
  load_key_to_memloc dfg bp addr_sp (LK_Op op) = operand_to_memloc dfg bp addr_sp op
End

Definition load_invalidate_def:
  load_invalidate dfg (aliases : alias_sets) (bp : bp_result)
                  (addr_sp : addr_space)
                  (ll : load_lattice_raw) write_key =
    let write_loc = load_key_to_memloc dfg bp addr_sp write_key in
    if write_loc = ml_undefined then FEMPTY
    else DRESTRICT ll
      { k | let kl = load_key_to_memloc dfg bp addr_sp k in
            kl <> ml_undefined /\ ~ma_may_alias aliases kl write_loc }
End

(* ===== Context ===== *)

Datatype:
  load_context = <|
    lctx_config : load_config;
    lctx_aliases : alias_sets;
    lctx_bp : bp_result;
    lctx_addr_space : addr_space;
    lctx_dfg : dfg_analysis
  |>
End

(* ===== Key computation ===== *)

(* Compute lattice key for a load instruction.
   Matches Python get_read: try MemoryLocation if address space supports
   it and result is fixed; otherwise use normalized operand. *)
Definition load_get_read_key_def:
  load_get_read_key dfg (bp : bp_result) addr_sp norm inst =
    if use_memloc_for_read addr_sp then
      let loc = bp_get_read_location dfg bp inst addr_sp in
      if ml_is_fixed loc then LK_Loc loc
      else LK_Op (norm (HD inst.inst_operands))
    else LK_Op (norm (HD inst.inst_operands))
End

(* Compute lattice key for a store instruction.
   Matches Python get_write: try MemoryLocation for MEMORY/STORAGE/TRANSIENT;
   otherwise use normalized operand (address = first operand in EVM order,
   Python operands[1] after reversal). *)
Definition load_get_write_key_def:
  load_get_write_key dfg (bp : bp_result) addr_sp norm inst =
    if use_memloc_for_write addr_sp then
      let loc = bp_get_write_location dfg bp inst addr_sp in
      if ml_is_fixed loc then LK_Loc loc
      else LK_Op (norm (HD inst.inst_operands))
    else LK_Op (norm (HD inst.inst_operands))
End

(* ===== Transfer ===== *)

(* Transfer function.
   Read-only spaces (lc_store = NONE) skip store handling and
   barrier checks entirely — matching Python's `isinstance(eff, Effects)`
   guard which is False for string effects "dload"/"calldataload". *)
(* Transfer: unwraps OPTION, applies raw transfer, wraps back.
   NONE (⊤) → treat as FEMPTY (entry has no known facts). *)
Definition load_transfer_def:
  load_transfer (ctx : load_context) inst (ll_opt : load_lattice) =
    let ll = unwrap_load_lattice ll_opt in
    let cfg = ctx.lctx_config in
    let op = inst.inst_opcode in
    let norm = normalize_operand ctx.lctx_dfg [] in
    let bp = ctx.lctx_bp in
    let addr_sp = ctx.lctx_addr_space in
    SOME (
    if op = cfg.lc_load then
      (case (inst.inst_operands, inst.inst_outputs) of
         ([addr], [out]) =>
           let key = load_get_read_key ctx.lctx_dfg bp addr_sp norm inst in
           ll |+ (key, [Var out])
       | _ => ll)
    else
      (case cfg.lc_store of
         SOME st =>
           if op = st then
             (case inst.inst_operands of
                [addr; val_op] =>
                  let key = load_get_write_key ctx.lctx_dfg bp addr_sp norm inst in
                  let ll' = load_invalidate ctx.lctx_dfg ctx.lctx_aliases bp addr_sp ll key in
                  (* Store RAW value, not normalized — matching Python.
                     Normalization happens at comparison time in transform. *)
                  ll' |+ (key, [val_op])
              | _ => FEMPTY)
           else
             let space_eff = case ctx.lctx_addr_space of
                               AddrSp_Memory => Eff_MEMORY
                             | AddrSp_Storage => Eff_STORAGE
                             | AddrSp_Transient => Eff_TRANSIENT
                             | _ => Eff_MEMORY in  (* unreachable: dload/calldata have lc_store=NONE *)
             if space_eff IN write_effects op then
               if addr_sp = AddrSp_Memory /\
                  (is_copy_opcode op \/ op = EXTCODECOPY) then
                 let loc = bp_get_write_location ctx.lctx_dfg bp inst addr_sp in
                 load_invalidate ctx.lctx_dfg ctx.lctx_aliases bp addr_sp ll (LK_Loc loc)
               else FEMPTY
             else ll
       | NONE => ll))  (* read-only: no stores, no barrier *)
End

Definition load_edge_transfer_def:
  load_edge_transfer (ctx : load_context) src dst
                     (ll : load_lattice) = ll
End

(* NONE marks an unvisited block. A predecessor in that state contributes
   SOME FEMPTY to the input meet. The entry input is always empty. *)
Definition load_analyze_def:
  load_analyze ctx fn =
    let iteration = <| di_missing_neighbor := SOME (SOME FEMPTY);
                       di_overwrite := T;
                       di_entry_only := F |> in
    df_analyze_with iteration Forward NONE load_join load_transfer
      load_edge_transfer ctx
      (OPTION_MAP (λlbl. (lbl, SOME FEMPTY)) (fn_entry_label fn)) fn
End

(* ===== PHI action computation ===== *)

(* Walk up single-predecessor chain to find nearest join point.
   Python: while len(preds) == 1: bb = preds.first()
   Uses visited set for termination: each step adds current label,
   CARD(all_labels DIFF visited) strictly decreases. *)
Definition find_join_block_def:
  find_join_block ir_cfg visited lbl =
    if lbl IN visited then lbl
    else case cfg_preds_of ir_cfg lbl of
           [single_pred] =>
             find_join_block ir_cfg (lbl INSERT visited) single_pred
         | _ => lbl
Termination
  WF_REL_TAC `measure (\(cfg, visited, lbl).
    CARD (FDOM cfg.cfg_preds DIFF visited))`
  >> rw[]
  >> irule pred_setTheory.CARD_PSUBSET >> conj_tac
  >- simp[pred_setTheory.FINITE_DIFF, finite_mapTheory.FDOM_FINITE]
  >> simp[pred_setTheory.PSUBSET_DEF, pred_setTheory.SUBSET_DEF,
          pred_setTheory.EXTENSION]
  >> qexists_tac `lbl`
  >> fs[cfg_preds_of_def, fmap_lookup_list_def, AllCaseEqs(),
        finite_mapTheory.FLOOKUP_DEF]
End

(* Extract single variable from lattice value at a key.
   Returns SOME var_name if exactly [Var v], else NONE. *)
Definition lattice_single_var_def:
  lattice_single_var (ll_opt : load_lattice) (key : load_key) =
    let ll = unwrap_load_lattice ll_opt in
    case FLOOKUP ll key of
      SOME [Var v] => SOME v
    | _ => NONE
End

(* A PHI to be inserted: maps (load_inst_id, phi_output_var) at join_block *)
Datatype:
  phi_action = <|
    pa_join_lbl  : string;       (* block to prepend PHI to *)
    pa_phi_id    : num;          (* PHI instruction ID *)
    pa_phi_out   : string;       (* PHI output variable name *)
    pa_phi_ops   : operand list; (* PHI operands [Label, Var, ...] *)
    pa_load_id   : num;          (* load instruction to replace *)
    pa_load_lbl  : string        (* block containing the load *)
  |>
End

(* Build PHI operand list: [Label pred1, Var val1, Label pred2, Var val2, ...]
   from list of (pred_label, var_name) pairs. *)
Definition mk_phi_ops_from_pairs_def:
  mk_phi_ops_from_pairs [] = [] /\
  mk_phi_ops_from_pairs ((lbl, var) :: rest) =
    Label lbl :: Var var :: mk_phi_ops_from_pairs rest
End

(* The pass reader represents Python's %n as the decimal string n. *)
Definition fresh_phi_var_def:
  fresh_phi_var su =
    case seek_fresh_name "" su.irs_used_vars su.irs_next_var
                         (LENGTH su.irs_used_vars) of
      (name,k) =>
        (name, su with <| irs_next_var := SUC k;
                         irs_used_vars := name :: su.irs_used_vars |>)
End

(* Fresh HOL PHI instruction ID. Python instruction objects have no ID field.
   We use max_inst_id + load_id + 1 to guarantee uniqueness:
   max_inst_id is the largest ID in the function, so adding any positive
   offset ensures no collision. *)
Definition fresh_phi_id_def:
  fresh_phi_id (max_id : num) (load_id : num) = max_id + load_id + 1
End

(* Compute PHI action for one multi-value load instruction.
   Returns NONE if any predecessor lacks a single variable value
   (matching Python's early returns in _handle_load). *)
Definition compute_phi_action_def:
  compute_phi_action su max_id ir_cfg (result : load_lattice df_state)
                     (key : load_key) bb_lbl inst =
    let join_lbl = find_join_block ir_cfg {} bb_lbl in
    let preds = cfg_preds_of ir_cfg join_lbl in
    (* For each predecessor, get its exit lattice single-var value *)
    let pred_results = MAP (\p.
      (p, lattice_single_var (df_boundary NONE result p) key))
      preds in
    (* All predecessors must provide a single variable *)
    if EVERY (\pv. IS_SOME (SND pv)) pred_results
    then
      let (phi_out,su') = fresh_phi_var su in
      let phi_id = fresh_phi_id max_id inst.inst_id in
      let phi_ops = mk_phi_ops_from_pairs
        (MAP (\pv. (FST pv, THE (SND pv))) pred_results) in
      SOME (<| pa_join_lbl := join_lbl;
              pa_phi_id := phi_id;
              pa_phi_out := phi_out;
              pa_phi_ops := phi_ops;
              pa_load_id := inst.inst_id;
              pa_load_lbl := bb_lbl |>,
            su' with <| irs_next_inst := MAX su'.irs_next_inst (SUC phi_id);
                       irs_used_inst_ids := phi_id :: su'.irs_used_inst_ids |>)
    else NONE
End

(* ===== 0:N Prepend: PHI insertion ===== *)

(* Build PHI instructions for a block from a list of phi_actions.
   Only actions targeting this block produce instructions. *)
Definition phis_for_block_def:
  phis_for_block (actions : phi_action list) lbl =
    MAP (\pa.
      <| inst_id := pa.pa_phi_id;
         inst_opcode := PHI;
         inst_operands := pa.pa_phi_ops;
         inst_outputs := [pa.pa_phi_out];
         inst_error_msg := NONE; inst_alloc_pin := NONE |>)
    (FILTER (\pa. pa.pa_join_lbl = lbl) actions)
End

(* Prepend function for the framework *)
Definition load_phi_prepend_def:
  load_phi_prepend (actions : phi_action list) lbl =
    phis_for_block actions lbl
End

(* ===== 1:1 Per-instruction transform ===== *)

(* Build a lookup from load_id → phi_output_var for fast access *)
Definition phi_action_lookup_def:
  phi_action_lookup (actions : phi_action list) (inst_id : num) =
    case FILTER (\pa. pa.pa_load_id = inst_id) actions of
      pa :: _ => SOME pa.pa_phi_out
    | [] => NONE
End

(* Per-instruction transform:
   - Load with single value → ASSIGN from value
   - Load with multi value + PHI action → ASSIGN from PHI output
   - Redundant store (all known values match) → NOP
   - Everything else → unchanged *)
Definition load_elim_inst_def:
  load_elim_inst (ctx : load_context) (actions : phi_action list)
                 (ll_opt : load_lattice) inst =
    let ll = unwrap_load_lattice ll_opt in
    let cfg = ctx.lctx_config in
    let norm = normalize_operand ctx.lctx_dfg [] in
    let bp = ctx.lctx_bp in
    let addr_sp = ctx.lctx_addr_space in
    if inst.inst_opcode = INVOKE then inst
    else if inst.inst_opcode = cfg.lc_load then
      (case (inst.inst_operands, inst.inst_outputs) of
         ([addr], [out]) =>
           let key = load_get_read_key ctx.lctx_dfg bp addr_sp norm inst in
           (case FLOOKUP ll key of
              SOME [v] => mk_assign_inst inst v
            | SOME vs =>
                if LENGTH vs > 1 then
                  (case phi_action_lookup actions inst.inst_id of
                     SOME phi_out => mk_assign_inst inst (Var phi_out)
                   | NONE => inst)
                else inst
            | NONE => inst)
       | _ => inst)
    else
      (case cfg.lc_store of
         SOME st =>
           if inst.inst_opcode = st then
             (case inst.inst_operands of
                [addr; val_op] =>
                  let key = load_get_write_key ctx.lctx_dfg bp addr_sp norm inst in
                  (* Python's dfg.are_equivalent only normalizes when BOTH
                     operands are IRVariable. Match that behavior. *)
                  let are_equiv = \v1 v2.
                    case (v1, v2) of
                      (Var _, Var _) => norm v1 = norm v2
                    | _ => v1 = v2 in
                  (case FLOOKUP ll key of
                     SOME vs =>
                       if vs <> [] /\
                          EVERY (\v. are_equiv v val_op) vs
                       then mk_nop_inst inst
                       else inst
                   | NONE => inst)
              | _ => inst)
           else inst
       | NONE => inst)
End

(* ===== Function-level transform ===== *)

(* Maximum instruction ID in a function, for generating fresh IDs *)
Definition fn_max_inst_id_def:
  fn_max_inst_id fn =
    FOLDL MAX 0
      (MAP (\inst. inst.inst_id)
        (FLAT (MAP (\bb. bb.bb_instructions) fn.fn_blocks)))
End

Definition mk_load_context_def:
  mk_load_context bp_result aliases dfg cfg =
    <| lctx_config := cfg;
       lctx_aliases := aliases;
       lctx_bp := bp_result;
       lctx_addr_space := config_addr_space cfg;
       lctx_dfg := dfg |>
End

(* The lattice uses the original instruction indices. Only the producer
   definitions used to normalize later operands change during this walk. *)
Definition load_elim_visit_inst_def:
  load_elim_visit_inst ctx ir_cfg result max_id lbl
                      (actions,su,dfg,insts) (idx,inst) =
    let live_ctx = ctx with lctx_dfg := dfg in
    let ll = df_at NONE result lbl idx in
    let phi =
      if inst.inst_opcode = ctx.lctx_config.lc_load then
        (case (inst.inst_operands, inst.inst_outputs) of
           ([_], [_]) =>
             let key = load_get_read_key dfg ctx.lctx_bp ctx.lctx_addr_space
                         (normalize_operand dfg []) inst in
             (case FLOOKUP (unwrap_load_lattice ll) key of
                SOME vs =>
                  if LENGTH vs > 1
                  then compute_phi_action su max_id ir_cfg result key lbl inst
                  else NONE
              | NONE => NONE)
         | _ => NONE)
      else NONE in
    let (actions',su',dfg',selected) =
      case phi of
        NONE => (actions,su,dfg,[])
      | SOME (action,supply) =>
          let phis = phis_for_block [action] action.pa_join_lbl in
          let dfg' = FOLDL (\d p. dfg_add_defs d p.inst_outputs p) dfg phis in
          (action::actions,supply,dfg',[action]) in
    let inst' = load_elim_inst live_ctx selected ll inst in
    let dfg' =
      if inst'.inst_opcode = ASSIGN /\ inst.inst_opcode = ctx.lctx_config.lc_load
      then dfg_add_defs dfg' inst'.inst_outputs inst'
      else dfg' in
    (actions',su',dfg',inst'::insts)
End

(* Earlier rounds add only a PHI prefix. Preserve it and index the
   remaining instructions by their positions in the original analysis.
   New PHIs accumulate in reverse visit order, as each is inserted
   before the current first instruction of its join block. *)
Definition collect_phi_actions_def:
  collect_phi_actions su max_id ctx ir_cfg result original fn =
    let (actions,su',_,blocks) =
      FOLDL (\(actions,s,dfg,blocks) bb.
        let inserted =
          case lookup_block bb.bb_label original.fn_blocks of
            NONE => 0
          | SOME orig => LENGTH bb.bb_instructions - LENGTH orig.bb_instructions in
        let (actions',s',dfg',insts) =
          FOLDL (load_elim_visit_inst ctx ir_cfg result max_id bb.bb_label)
            (actions,s,dfg,REVERSE (TAKE inserted bb.bb_instructions))
            (MAPi (\i inst. (i,inst)) (DROP inserted bb.bb_instructions)) in
        (actions',s',dfg',(bb with bb_instructions := REVERSE insts)::blocks))
        ([],su,ctx.lctx_dfg,[]) fn.fn_blocks in
    (actions,su',REVERSE blocks)
End

Definition load_elim_block_def:
  load_elim_block actions bb =
    bb with bb_instructions :=
      load_phi_prepend actions bb.bb_label ++ bb.bb_instructions
End

Definition load_elim_one_def:
  load_elim_one su ctx ir_cfg result original fn =
    let max_id = MAX (fn_max_inst_id fn) (PRE su.irs_next_inst) in
    let (actions,su',blocks) = collect_phi_actions su max_id ctx ir_cfg result original fn in
    (function_map_transform (load_elim_block actions) (fn with fn_blocks := blocks),
     su')
End

(* Fresh variables introduced by PHI insertion for a given set of actions *)
Definition load_elim_fresh_vars_def:
  load_elim_fresh_vars (actions : phi_action list) =
    set (MAP (\pa. pa.pa_phi_out) actions)
End

(* Fresh variables from a single load_elim_one round *)
Definition load_elim_one_fresh_def:
  load_elim_one_fresh su ctx ir_cfg result original fn =
    let max_id = MAX (fn_max_inst_id fn) (PRE su.irs_next_inst) in
    let (actions,_,_) = collect_phi_actions su max_id ctx ir_cfg result original fn in
    load_elim_fresh_vars actions
End

(* All five lattices are computed before any rewrite. Each round queries
   its lattice with the producer definitions from the current function. *)
Definition load_elim_function_supplied_def:
  load_elim_function_supplied su fn =
    let ir_cfg = cfg_analyze fn in
    let bp = bp_analyze ir_cfg fn in
    let mem_aliases = memory_alias_analyze bp fn in
    let sto_aliases = storage_alias_analyze bp fn in
    let trs_aliases = transient_alias_analyze bp fn in
    let dfg = dfg_build_function fn in
    let mem_ctx = mk_load_context bp mem_aliases dfg memory_config in
    let trs_ctx = mk_load_context bp trs_aliases dfg transient_config in
    let sto_ctx = mk_load_context bp sto_aliases dfg storage_config in
    let data_ctx = mk_load_context bp mem_aliases dfg dload_config in
    let calldata_ctx = mk_load_context bp mem_aliases dfg calldataload_config in
    let mem_result = load_analyze mem_ctx fn in
    let trs_result = load_analyze trs_ctx fn in
    let sto_result = load_analyze sto_ctx fn in
    let data_result = load_analyze data_ctx fn in
    let calldata_result = load_analyze calldata_ctx fn in
    let (fn1,s1) = load_elim_one su mem_ctx ir_cfg mem_result fn fn in
    let (fn2,s2) = load_elim_one s1
      (trs_ctx with lctx_dfg := dfg_build_function fn1) ir_cfg trs_result fn fn1 in
    let (fn3,s3) = load_elim_one s2
      (sto_ctx with lctx_dfg := dfg_build_function fn2) ir_cfg sto_result fn fn2 in
    let (fn4,s4) = load_elim_one s3
      (data_ctx with lctx_dfg := dfg_build_function fn3) ir_cfg data_result fn fn3 in
    load_elim_one s4
      (calldata_ctx with lctx_dfg := dfg_build_function fn4) ir_cfg calldata_result fn fn4
End

Definition load_elim_census_supply_def:
  load_elim_census_supply fn = <|
    irs_next_inst := SUC (fn_max_inst_id fn);
    irs_next_var := 1;
    irs_next_label := 0;
    irs_used_inst_ids := fn_ir_inst_ids fn;
    irs_used_vars := fn_ir_vars fn;
    irs_used_labels := fn_ir_labels fn
  |>
End

Definition load_elim_function_def:
  load_elim_function fn =
    FST (load_elim_function_supplied (load_elim_census_supply fn) fn)
End
