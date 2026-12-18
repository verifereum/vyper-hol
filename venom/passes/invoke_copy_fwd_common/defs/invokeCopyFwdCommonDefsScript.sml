(*
 * Invoke Copy Forwarding Common — Definitions
 *
 * Upstream: vyperlang/vyper@cff4f6822
 *
 * Shared helpers for both invoke copy forwarding passes:
 *   - InternalReturnCopyForwardingPass
 *   - ReadonlyInvokeArgCopyForwardingPass
 *
 * Models the InvokeCopyForwardingBase Python class, which provides:
 *   - DFG, dominator tree, base ptr, mem alias analysis setup
 *   - Assign chain traversal (assign_root, collect_assign_aliases)
 *   - Alloca matching
 *   - Readonly operand checking via ReadonlyMemoryArgsGlobalAnalysis
 *   - Source clobber detection
 *
 * TOP-LEVEL:
 *   icf_ctx                  — analysis context for copy forwarding
 *   icf_build_ctx            — build context from function + readonly analysis
 *   icf_multi_defined_vars   — variables with more than one definition
 *   icf_assign_root          — follow assign chain to root variable
 *   icf_assign_root_op       — same for operand
 *   icf_collect_aliases      — collect all assign chain aliases
 *   icf_is_alloca            — check if instruction is alloca
 *   icf_matches_alloca_size  — check alloca size matches
 *   icf_invoke_has_ret_buf   — check if invoke has return buffer
 *   icf_is_readonly_invoke_op — check if invoke operand position is readonly
 *   icf_get_invoke_callee    — resolve invoke callee name
 *   icf_has_src_clobber      — check for source clobber between copy and uses
 *
 * Helper:
 *   icf_iter_use_positions   — iterate use positions for a variable
 *)

Theory invokeCopyFwdCommonDefs
Ancestors
  readonlyMemoryArgsDefs pointerConfinedDefs dfgDefs basePtrDefs memAliasDefs
  dominatorDefs passSharedDefs venomEffects cfgDefs pred_set While pair indexedLists list

(* ===== Analysis Context ===== *)

(* Bundles all analyses needed by copy forwarding passes.
   Matches Python InvokeCopyForwardingBase fields. *)
Datatype:
  icf_ctx = <|
    icf_dfg : dfg_analysis;
    icf_dom : dom_analysis;
    icf_bp : bp_result;
    icf_aliases : alias_sets;
    icf_rma : (string, bool list) fmap;
    icf_fn_meta : (string, invoke_fn_meta) fmap;
    icf_functions : ir_function list;
    icf_multi_defined : string set
  |>
End

(* Variables with more than one definition, as before SSA.
   Matches Python _collect_multi_defined_vars. *)
Definition icf_multi_defined_vars_def:
  icf_multi_defined_vars fn =
    {v | ?insts. FLOOKUP (fn_var_defs fn) v = SOME insts /\ 1 < LENGTH insts}
End

(* Build context for a function.
   Matches Python InvokeCopyForwardingBase._prepare. *)
Definition icf_build_ctx_def:
  icf_build_ctx (fn_meta : (string, invoke_fn_meta) fmap)
                (functions : ir_function list)
                (rma_result : (string, bool list) fmap)
                (fn : ir_function) =
    let cfg = cfg_analyze fn in
    let dfg = dfg_build_function fn in
    let dom = dom_analyze cfg fn in
    let bp = bp_analyze cfg fn in
    let aliases = memory_alias_analyze bp fn in
    <| icf_dfg := dfg;
       icf_dom := dom;
       icf_bp := bp;
       icf_aliases := aliases;
       icf_rma := rma_result;
       icf_fn_meta := fn_meta;
       icf_functions := functions;
       icf_multi_defined := icf_multi_defined_vars fn |>
End

(* ===== Assign Chain Traversal ===== *)

(* Follow ASSIGN chain to root variable.
   Matches Python _assign_root_var: iterates through ASSIGN instructions
   until a non-ASSIGN producer or non-variable source is found, and has no
   root (NONE) when the chain meets a variable in md, the multiply defined
   variables, whose root differs per path.
   Uses visited set for termination. *)
Definition icf_assign_root_def:
  icf_assign_root (md : string set) (dfg : dfg_analysis)
                  (visited : string set) (v : string) =
    if v IN md then NONE
    else if v IN visited then SOME v
    else
      case dfg_get_def dfg v of
        NONE => SOME v
      | SOME inst =>
          if inst.inst_opcode = ASSIGN then
            case inst.inst_operands of
              [Var src] => icf_assign_root md dfg (v INSERT visited) src
            | _ => SOME v
          else SOME v
Termination
  WF_REL_TAC `measure (\(md, dfg, visited, v).
    CARD (FDOM dfg.dfg_defs DIFF visited))`
  >> rw[]
  >> irule pred_setTheory.CARD_PSUBSET >> conj_tac
  >- simp[pred_setTheory.FINITE_DIFF, finite_mapTheory.FDOM_FINITE]
  >> simp[pred_setTheory.PSUBSET_DEF, pred_setTheory.SUBSET_DEF,
          pred_setTheory.EXTENSION]
  >> qexists_tac `v`
  >> fs[finite_mapTheory.FLOOKUP_DEF, dfgDefsTheory.dfg_get_def_def]
End

(* Follow assign chain for an operand.
   Matches Python _assign_root. *)
Definition icf_assign_root_op_def:
  icf_assign_root_op md dfg (Var v) = OPTION_MAP Var (icf_assign_root md dfg {} v) /\
  icf_assign_root_op md dfg op = SOME op
End

(* ===== Alias Collection ===== *)

(* Collect all variables reachable through ASSIGN chains from a root.
   Matches Python _collect_assign_aliases: BFS through ASSIGN uses, failing
   (NONE) when it would add a variable in md, the multiply defined
   variables.  We model this as a fixpoint: start with {root}, repeatedly
   add outputs of ASSIGN instructions that use any alias.  For a root
   outside md, which every caller's root from icf_assign_root is, the BFS
   meets a variable in md exactly when the fixpoint holds one besides the
   root; a chain back to a root in md fails in Python and not here.

   Uses OWHILE for termination. *)
Definition icf_aliases_step_def:
  icf_aliases_step (dfg : dfg_analysis)
                   (aliases : string set) =
    let new_vars =
      BIGUNION (IMAGE (\v.
        BIGUNION (IMAGE (\inst.
          if inst.inst_opcode = ASSIGN then
            case inst.inst_outputs of
              [out] => {out}
            | _ => {}
          else {})
          (set (dfg_get_uses dfg v))))
        aliases) in
    let added = new_vars DIFF aliases in
    (added <> {}, aliases UNION added)
End

Definition icf_collect_aliases_def:
  icf_collect_aliases md dfg root =
    let result = OWHILE (\(changed, _). changed)
      (\(_, als). icf_aliases_step dfg als)
      (T, {root}) in
    let aliases = case result of
                    NONE => {root}
                  | SOME (_, aliases) => aliases in
    if DISJOINT (aliases DELETE root) md then SOME aliases else NONE
End

(* ===== Alloca Checks ===== *)

(* Check if an instruction is an alloca.
   Matches Python _is_alloca_like. *)
Definition icf_is_alloca_def:
  icf_is_alloca (inst : instruction) = (inst.inst_opcode = ALLOCA)
End

(* Check if alloca size matches expected value.
   Matches Python _matches_alloca_size. *)
Definition icf_matches_alloca_size_def:
  icf_matches_alloca_size (inst : instruction) (expected : bytes32) =
    case inst.inst_operands of
      [Lit n] => (n = expected)
    | _ => F
End

(* ===== Invoke Helpers ===== *)

(* Get the callee function name from an INVOKE instruction.
   Matches Python _get_invoke_callee. *)
Definition icf_get_callee_name_def:
  icf_get_callee_name (inst : instruction) =
    case inst.inst_operands of
      (Label lbl :: _) => SOME lbl
    | _ => NONE
End

(* Resolve the callee and identify the hidden FMP operand, if present. *)
Definition icf_invoke_layout_def:
  icf_invoke_layout (functions : ir_function list) (inst : instruction) =
    case icf_get_callee_name inst of
      NONE => NONE
    | SOME name =>
        case FIND (\fn. fn.fn_name = name) functions of
          NONE => NONE
        | SOME callee =>
            SOME (name,
              if IS_SOME (fn_hidden_fmp_param callee) /\
                 1 < LENGTH inst.inst_operands
              then SOME (LENGTH inst.inst_operands - 1)
              else NONE)
End

(* Check if invoke has a return buffer using the user operand count. *)
Definition icf_invoke_has_ret_buf_def:
  icf_invoke_has_ret_buf (fn_meta : (string, invoke_fn_meta) fmap)
                         (functions : ir_function list)
                         (inst : instruction) =
    case icf_invoke_layout functions inst of
      NONE => F
    | SOME (name, hidden_pos) =>
        case FLOOKUP fn_meta name of
          NONE => F
        | SOME meta =>
            let user_arg_count =
              (case hidden_pos of
                 NONE => LENGTH inst.inst_operands
               | SOME k => k) - 1 in
            if user_arg_count <> meta.ifm_invoke_param_count then F
            else meta.ifm_has_memory_return_buffer
End

Definition icf_is_readonly_user_op_def:
  icf_is_readonly_user_op functions (rma : (string, bool list) fmap)
                          (inst : instruction) (pos : num) =
    case icf_invoke_layout functions inst of
      NONE => F
    | SOME (name, hidden_pos) =>
        pos <> 0 /\
        (case hidden_pos of NONE => T | SOME k => pos < k) /\
        rma_is_readonly rma name (pos - 1)
End

(* Check if an invoke operand at position pos is readonly.
   Matches Python _is_readonly_invoke_operand.
   pos is 0-based over all operands (pos 0 = target label). *)
Definition icf_is_readonly_op_def:
  icf_is_readonly_op (rma : (string, bool list) fmap)
                     (inst : instruction)
                     (pos : num) =
    if pos = 0 then F
    else
      case icf_get_callee_name inst of
        NONE => F
      | SOME name =>
          rma_is_readonly rma name (pos - 1)
End

(* ===== Source Clobber Detection ===== *)

(* Check if any instruction between copy and use sites may alias
   the copy's source location.
   Matches Python _has_src_clobber_between.

   copy_inst_idx: index of mcopy in its block's instruction list.
   rewrite_sites: set of (instruction_index) in the same block.
   src_loc: memory location being read by the copy. *)
Definition icf_has_src_clobber_def:
  icf_has_src_clobber dfg (aliases : alias_sets) (bp : bp_result)
                      (bb_insts : instruction list)
                      (copy_idx : num)
                      (invoke_idxs : num list)
                      (src_loc : mem_loc) =
    (* Matches Python _has_src_clobber_between: empty locations (size=0)
       cannot be clobbered *)
    if src_loc.ml_size = SOME 0 then F
    else
    EXISTS (\invoke_idx.
      EXISTS (\i.
        let inst = EL (copy_idx + 1 + i) bb_insts in
        if Eff_MEMORY NOTIN write_effects inst.inst_opcode then F
        else
          let write_loc = bp_get_write_location dfg bp inst AddrSp_Memory in
          ma_may_alias aliases src_loc write_loc)
      (COUNT_LIST (invoke_idx - copy_idx - 1)))
    invoke_idxs
End

(* ===== Use Position Iteration ===== *)

(* Find all positions where a variable is used as an operand.
   Returns list of (instruction, operand_position) pairs.
   Matches Python _iter_use_positions. *)
Definition icf_use_positions_def:
  icf_use_positions (dfg : dfg_analysis) (v : string) =
    let uses = dfg_get_uses dfg v in
    FLAT (MAP (\inst.
      FLAT (MAPi (\pos op.
        case op of
          Var u => if u = v then [(inst, pos)] else []
        | _ => [])
        inst.inst_operands))
      uses)
End

(* Find index of element in list by predicate.
   Wrapper around stdlib INDEX_FIND for readability. *)
Definition findi_def:
  findi P l = OPTION_MAP FST (INDEX_FIND 0 P l)
End

(* Check if a use is an ASSIGN output use (operand 0 of ASSIGN).
   Matches Python _is_assign_output_use. *)
Definition icf_is_assign_output_use_def:
  icf_is_assign_output_use inst (pos : num) =
    (inst.inst_opcode = ASSIGN /\ pos = 0)
End

(* Iterate alias use positions: for each alias variable, find all
   use positions. Callers filter as needed. *)
Definition icf_alias_use_positions_def:
  icf_alias_use_positions (dfg : dfg_analysis) (aliases : string set) =
    FLAT (MAP (\v. MAP (\(inst, pos). (v, inst, pos))
                       (icf_use_positions dfg v))
      (SET_TO_LIST aliases))
End

(* ===== Memory Address Position Check ===== *)

(* Check whether operand position `pos` of `opc` is a memory address position,
   i.e., the value is used solely as a memory address (w2n addr) and never
   computed upon.  Forwarding a pointer at such a position is safe: the
   instruction will read/write at the substituted address rather than
   performing arithmetic on the pointer value.

   Derived from step_inst_base semantics (venomExecSemanticsScript.sml)
   and mem_write_ops/mem_read_ops (memLocDefsScript.sml).

   INVOKE is excluded: callee parameter usage is interprocedural and
   requires separate analysis (see ricf). *)
Definition is_mem_addr_position_def:
  is_mem_addr_position opc (pos : num) <=>
    (* Memory read/write — single-address operands *)
    (opc = MLOAD  /\ pos = 0) \/   (* mload [addr] *)
    (opc = MSTORE /\ pos = 0) \/   (* mstore [addr; val] *)
    (opc = ISTORE /\ pos = 0) \/   (* istore [addr; val] — immutable space *)
    (* Bulk copy — dst and src addresses *)
    (opc = MCOPY         /\ pos = 0) \/  (* mcopy [dst; src; sz] *)
    (opc = MCOPY         /\ pos = 1) \/
    (opc = CALLDATACOPY  /\ pos = 0) \/  (* calldatacopy [dst; cdsrc; sz] *)
    (opc = DLOADBYTES    /\ pos = 0) \/  (* dloadbytes [dst; dsrc; sz] *)
    (opc = CODECOPY      /\ pos = 0) \/  (* codecopy [dst; csrc; sz] *)
    (opc = RETURNDATACOPY /\ pos = 0) \/ (* returndatacopy [dst; rdsrc; sz] *)
    (opc = EXTCODECOPY   /\ pos = 1) \/  (* extcodecopy [addr; dst; src; sz] *)
    (* External calls — memory offset operands only *)
    (opc = CALL         /\ pos = 3) \/  (* call [gas;addr;val;argsOff;as;retOff;rs] *)
    (opc = CALL         /\ pos = 5) \/
    (opc = STATICCALL   /\ pos = 2) \/  (* staticcall [gas;addr;argsOff;as;retOff;rs] *)
    (opc = STATICCALL   /\ pos = 4) \/
    (opc = DELEGATECALL /\ pos = 2) \/  (* delegatecall [gas;addr;argsOff;as;retOff;rs] *)
    (opc = DELEGATECALL /\ pos = 4) \/
    (* Create — init code memory region *)
    (opc = CREATE  /\ pos = 1) \/       (* create [val; off; sz] *)
    (opc = CREATE2 /\ pos = 1) \/       (* create2 [val; off; sz; salt] *)
    (* Hash / terminator reads *)
    (opc = SHA3    /\ pos = 0) \/       (* sha3 [off; sz] *)
    (opc = RETURN  /\ pos = 0) \/       (* return [off; sz] *)
    (opc = REVERT  /\ pos = 0) \/       (* revert [off; sz] *)
    (* Log — operand 0 is Lit topic_count, operand 1 is memory offset *)
    (opc = LOG     /\ pos = 1)          (* log [tc; off; sz; topics...] *)
End

(* ===== Pass Soundness Preconditions ===== *)

(* For ircf: no instruction other than the MCOPY itself writes to memory
   or invokes a function using an alias of dst. *)
Definition ircf_no_dst_write_alias_def:
  ircf_no_dst_write_alias (fn : ir_function) : bool <=>
    let dfg = dfg_build_function fn in
    let md = icf_multi_defined_vars fn in
    !bb copy_inst dst src sz dst_root dst_aliases.
      MEM bb fn.fn_blocks /\
      MEM copy_inst bb.bb_instructions /\
      copy_inst.inst_opcode = MCOPY /\
      copy_inst.inst_operands = [Var dst; Var src; Lit sz] /\
      icf_assign_root md dfg {} dst = SOME dst_root /\
      icf_collect_aliases md dfg dst_root = SOME dst_aliases ==>
      !bb2 use_inst v.
        MEM bb2 fn.fn_blocks /\
        MEM use_inst bb2.bb_instructions /\
        use_inst.inst_id <> copy_inst.inst_id /\
        v IN dst_aliases /\
        MEM (Var v) use_inst.inst_operands ==>
        mem_write_ops use_inst = NONE /\
        use_inst.inst_opcode <> INVOKE
End

(* For ricf: every MCOPY into or from an alloca-backed buffer copies the full
   alloca size as a literal operand. *)
Definition ricf_full_alloca_copies_def:
  ricf_full_alloca_copies (fn : ir_function) : bool <=>
    let dfg = dfg_build_function fn in
    let md = icf_multi_defined_vars fn in
    !bb copy_inst dst src_op size_op.
      MEM bb fn.fn_blocks /\
      MEM copy_inst bb.bb_instructions /\
      copy_inst.inst_opcode = MCOPY /\
      copy_inst.inst_operands = [Var dst; src_op; size_op] ==>
      (!root dst_inst.
         icf_assign_root md dfg {} dst = SOME root /\
         dfg_get_def dfg root = SOME dst_inst /\
         icf_is_alloca dst_inst ==>
         ?s. size_op = Lit s /\ icf_matches_alloca_size dst_inst s) /\
      (!sv src_inst.
         icf_assign_root_op md dfg src_op = SOME (Var sv) /\
         dfg_get_def dfg sv = SOME src_inst /\
         icf_is_alloca src_inst ==>
         ?s. size_op = Lit s /\ icf_matches_alloca_size src_inst s)
End

(* For ricf: no instruction other than the MCOPY itself uses a strict derived
   alias (v <> dst) of dst as an operand. *)
Definition ricf_no_derived_mutable_sibling_def:
  ricf_no_derived_mutable_sibling (fn : ir_function) : bool <=>
    let dfg = dfg_build_function fn in
    let md = icf_multi_defined_vars fn in
    !bb copy_inst dst src_op size_op root aliases.
      MEM bb fn.fn_blocks /\
      MEM copy_inst bb.bb_instructions /\
      copy_inst.inst_opcode = MCOPY /\
      copy_inst.inst_operands = [Var dst; src_op; size_op] /\
      icf_assign_root md dfg {} dst = SOME root /\
      icf_collect_aliases md dfg root = SOME aliases ==>
      !bb2 use_inst v.
        MEM bb2 fn.fn_blocks /\
        MEM use_inst bb2.bb_instructions /\
        use_inst.inst_id <> copy_inst.inst_id /\
        v IN aliases /\
        v <> dst ==>
        ~MEM (Var v) use_inst.inst_operands
End

(* For ricf: an MCOPY into an alloca-backed buffer copies from an
   alloca-backed buffer named directly, so a forward relocates one alloca
   site onto another.  The source variable feeds no pointer arithmetic or
   alias (so no other variable points into it), is never an MCOPY
   destination, and nothing after the copy in its block writes through it,
   so the forwarded buffer keeps the copied bytes. *)
Definition ricf_src_alloca_def:
  ricf_src_alloca (fn : ir_function) : bool <=>
    let dfg = dfg_build_function fn in
    let md = icf_multi_defined_vars fn in
    !bb k copy_inst dst src_op size_op root dst_inst.
      MEM bb fn.fn_blocks /\
      k < LENGTH bb.bb_instructions /\
      EL k bb.bb_instructions = copy_inst /\
      copy_inst.inst_opcode = MCOPY /\
      copy_inst.inst_operands = [Var dst; src_op; size_op] /\
      icf_assign_root md dfg {} dst = SOME root /\
      dfg_get_def dfg root = SOME dst_inst /\
      icf_is_alloca dst_inst ==>
      ?sv src_inst.
        src_op = Var sv /\
        dfg_get_def dfg sv = SOME src_inst /\
        icf_is_alloca src_inst /\
        (!use_inst.
           MEM use_inst (fn_insts fn) /\
           MEM (Var sv) use_inst.inst_operands ==>
           ~is_pointer_preserving_op use_inst.inst_opcode /\
           (use_inst.inst_opcode = MCOPY ==>
            EL 0 use_inst.inst_operands <> Var sv)) /\
        (!j ops.
           k <= j /\ j < LENGTH bb.bb_instructions /\
           mem_write_ops (EL j bb.bb_instructions) = SOME ops ==>
           ops.iao_ofst <> Var sv)
End

(* For ricf: every PARAM reads the parameter whose position the readonly
   analysis gives its output, the i-th output of the entry block's PARAMs
   reads parameter i. *)
Definition ricf_param_order_ok_def:
  ricf_param_order_ok (fn : ir_function) : bool <=>
    !inst. MEM inst (fn_insts fn) /\ inst.inst_opcode = PARAM ==>
      ?i idx params.
        params = FLAT (MAP (\p. p.inst_outputs) (fn_user_param_insts fn)) /\
        i < LENGTH params /\ w2n idx = i /\
        inst.inst_operands = [Lit idx] /\
        inst.inst_outputs = [EL i params]
End

Theorem icf_aliases_step_mem:
  !dfg als out.
    out IN SND (icf_aliases_step dfg als) <=>
    out IN als \/ ?v inst. v IN als /\
      MEM inst (dfg_get_uses dfg v) /\ inst.inst_opcode = ASSIGN /\
      inst.inst_outputs = [out]
Proof
  simp[icf_aliases_step_def, IN_BIGUNION, IN_IMAGE, PULL_EXISTS] >>
  rpt gen_tac >> eq_tac
  >- (rpt strip_tac >> gvs[] >>
      Cases_on `inst.inst_opcode = ASSIGN` >> gvs[] >>
      Cases_on `inst.inst_outputs` >> gvs[] >>
      rename1 `inst.inst_outputs = h::tail` >>
      Cases_on `tail` >> gvs[] >> metis_tac[]) >>
  rpt strip_tac >> gvs[] >> disj2_tac >>
  qexists_tac `v` >> simp[] >> qexists_tac `inst` >> simp[]
QED

Theorem icf_aliases_step_changed:
  !dfg als. FST (icf_aliases_step dfg als) <=>
    SND (icf_aliases_step dfg als) <> als
Proof
  simp[icf_aliases_step_def] >> SET_TAC[]
QED

Theorem icf_aliases_step_inflationary:
  !dfg als. als SUBSET SND (icf_aliases_step dfg als)
Proof
  simp[SUBSET_DEF, icf_aliases_step_mem]
QED

Theorem icf_aliases_owhile_fixpoint:
  !n carrier dfg als.
    CARD (carrier DIFF als) = n /\ FINITE carrier /\ als SUBSET carrier /\
    (!a. a SUBSET carrier ==> SND (icf_aliases_step dfg a) SUBSET carrier) ==>
    ?res. OWHILE (\(changed, _). changed)
             (\(_, a). icf_aliases_step dfg a) (T, als) = SOME (F,res) /\
          als SUBSET res /\ res SUBSET carrier /\
          icf_aliases_step dfg res = (F,res)
Proof
  completeInduct_on `n` >> rpt strip_tac >>
  Cases_on `icf_aliases_step dfg als` >> rename1 `icf_aliases_step dfg als = (changed,next)` >>
  `als SUBSET next` by metis_tac[icf_aliases_step_inflationary, SND] >>
  `next SUBSET carrier` by metis_tac[SND] >>
  reverse (Cases_on `changed`)
  >- (`next = als` by metis_tac[icf_aliases_step_changed, FST, SND] >> gvs[] >>
      qexists_tac `als` >> simp[Once OWHILE_THM] >>
      simp[Once OWHILE_THM]) >>
  `next <> als` by metis_tac[icf_aliases_step_changed, FST, SND] >>
  `CARD (carrier DIFF next) < CARD (carrier DIFF als)` by
    (irule CARD_PSUBSET >> simp[] >>
     simp[PSUBSET_DEF, SUBSET_DEF, EXTENSION] >>
     gvs[SUBSET_DEF, EXTENSION] >> metis_tac[]) >>
  first_x_assum (qspec_then `CARD (carrier DIFF next)` mp_tac) >>
  simp[] >> disch_then (qspecl_then [`carrier`, `dfg`, `next`] mp_tac) >>
  simp[] >> strip_tac >> qexists_tac `res` >>
  simp[Once OWHILE_THM] >> metis_tac[SUBSET_TRANS]
QED

Theorem icf_use_positions_mem:
  !dfg v inst pos.
    MEM (inst,pos) (icf_use_positions dfg v) <=>
    MEM inst (dfg_get_uses dfg v) /\
    pos < LENGTH inst.inst_operands /\ EL pos inst.inst_operands = Var v
Proof
  simp[icf_use_positions_def, MEM_FLAT, MEM_MAP, MEM_MAPi, PULL_EXISTS] >>
  rpt gen_tac >> eq_tac
  >- (rpt strip_tac >> gvs[] >>
      qpat_x_assum `MEM (inst,pos) _` mp_tac >>
      CASE_TAC >> simp[] >> IF_CASES_TAC >> simp[] >> strip_tac >> gvs[]) >>
  rpt strip_tac >> qexistsl_tac [`inst`, `pos`] >> simp[]
QED

Theorem icf_alias_use_positions_mem:
  !dfg als v inst pos. FINITE als ==>
    (MEM (v,inst,pos) (icf_alias_use_positions dfg als) <=>
     v IN als /\ MEM (inst,pos) (icf_use_positions dfg v))
Proof
  simp[icf_alias_use_positions_def, MEM_FLAT, MEM_MAP, PULL_EXISTS,
       MEM_SET_TO_LIST] >> rpt strip_tac >>
  simp[EXISTS_PROD] >> metis_tac[]
QED

(* Result blocks of the per-block FOLDL that ircf and ricf use. *)
Theorem FOLDL_block_pass_SND:
  !f bbs c0 acc0.
    SND (FOLDL (\(changed, acc) bb.
      (changed \/ FST (f bb), acc ++ [SND (f bb)])) (c0, acc0) bbs) =
    acc0 ++ MAP (\bb. SND (f bb)) bbs
Proof
  gen_tac >> Induct_on `bbs` >> fs[] >> rpt gen_tac >>
  Cases_on `f h` >> fs[]
QED

Theorem INDEX_FIND_EL_le:
  !l n P k.
    k < LENGTH l /\ P (EL k l) ==>
    ?j x. INDEX_FIND n P l = SOME (j, x) /\ j <= n + k
Proof
  Induct >> simp[INDEX_FIND_def] >> rpt gen_tac >> strip_tac >>
  Cases_on `P h` >> simp[] >>
  Cases_on `k` >> gvs[] >>
  first_x_assum (qspecl_then [`SUC n`, `P`, `n'`] mp_tac) >>
  simp[] >> strip_tac >> simp[]
QED

Theorem findi_EL_le:
  !l P k.
    k < LENGTH l /\ P (EL k l) ==>
    ?j. findi P l = SOME j /\ j <= k
Proof
  rpt strip_tac >>
  drule_all (Q.SPECL [`l`, `0`, `P`, `k`] INDEX_FIND_EL_le) >>
  strip_tac >> simp[findi_def]
QED

Theorem INDEX_FIND_MAP_FST:
  !l n P f.
    OPTION_MAP FST (INDEX_FIND n P (MAP f l)) =
    OPTION_MAP FST (INDEX_FIND n (P o f) l)
Proof
  Induct >> simp[INDEX_FIND_def] >> rpt gen_tac >>
  Cases_on `P (f h)` >> simp[]
QED

Theorem findi_MAP:
  !l P f. findi P (MAP f l) = findi (P o f) l
Proof
  simp[findi_def, INDEX_FIND_MAP_FST]
QED

Theorem findi_inst_ids:
  !xs ys id.
    MAP (\inst. inst.inst_id) xs = MAP (\inst. inst.inst_id) ys ==>
    findi (\inst. inst.inst_id = id) xs =
    findi (\inst. inst.inst_id = id) ys
Proof
  rpt strip_tac >>
  `findi (\x. x = id) (MAP (\inst. inst.inst_id) xs) =
   findi (\x. x = id) (MAP (\inst. inst.inst_id) ys)` by simp[] >>
  gvs[findi_MAP, combinTheory.o_DEF]
QED

Theorem INDEX_FIND_some_index:
  !l n P j x. INDEX_FIND n P l = SOME (j,x) ==>
    n <= j /\ j < n + LENGTH l /\ EL (j - n) l = x /\ P x
Proof
  Induct >> simp[INDEX_FIND_def] >> rpt gen_tac >>
  Cases_on `P h` >> simp[] >> strip_tac >> gvs[] >>
  first_x_assum drule >> strip_tac >> simp[] >>
  `j - n = SUC (j - SUC n)` by decide_tac >> simp[]
QED

Theorem findi_some_index:
  !l P j. findi P l = SOME j ==> j < LENGTH l /\ P (EL j l)
Proof
  simp[findi_def, optionTheory.OPTION_MAP_EQ_SOME, pairTheory.EXISTS_PROD] >>
  rpt strip_tac >> drule INDEX_FIND_some_index >> simp[] >> metis_tac[]
QED

Theorem findi_inst_id_recover:
  !xs inst j.
    ALL_DISTINCT (MAP (\i. i.inst_id) xs) /\ MEM inst xs /\
    findi (\i. i.inst_id = inst.inst_id) xs = SOME j ==>
    j < LENGTH xs /\ EL j xs = inst
Proof
  rpt strip_tac >> drule findi_some_index >> strip_tac >> simp[] >>
  qpat_x_assum `MEM inst xs` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  `j = n` by
    (qpat_x_assum `ALL_DISTINCT _` mp_tac >>
     simp[EL_ALL_DISTINCT_EL_EQ] >>
     disch_then (qspecl_then [`j`, `n`] mp_tac) >> simp[EL_MAP] >> gvs[]) >> gvs[]
QED
