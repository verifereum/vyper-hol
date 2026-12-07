(*
 * DRAFT, never merged: the O2 pass contract, the callee-first walk step,
 * the trial-R1 instances, the O2 instruction shape and the data-label
 * layout relation.  Every statement is a Definition of a proposition, so
 * the theory proves nothing and holds no cheat; building it typechecks
 * the texts.
 *
 * TOP-LEVEL:
 *   o2_pass_contract      — the one shape every O2 pass occurrence proves
 *   o2_change_reflect     — the clause R1 found missing (input to output),
 *                           owed at 37-60 through oc_reflect
 *   sccp_reflect, simplify_cfg_reflect, load_elim_reflect,
 *   concretize_reflect, fmp_lowering_reflect — the clause where it is
 *                           least obvious, with 37's and 38's address maps
 *   rma_lowered_sound     — syntactic readonly at form 60 gives no change
 *   ricf_need_composes    — R1's composition for RICF/IRCF, by statement
 *   gas_suffix_free, gas_splice_invoke — the gas splice across INVOKE
 *   o2_cut_stmt           — a cut over a call-closed sub-context
 *   o2_walk_step          — the induction step over callee_first
 *   phi_elim_instance, remove_unused_instance, mm_instance,
 *   ricf_instance, fmp_prune_instance — trial R1
 *   inst_shape_ok_at      — the instruction shape as a level parameter
 *   unit_data_layout      — data sections and jump-table labels in code
 *)
Theory o2PassContractDraft
Ancestors
  o1PassContract o1PassLift contextCodegenRel o1FnScheduleDecomp
  readonlyMemoryArgsProps readonlyInvokeCopyFwdDefs readonlyMemoryArgsDefs
  unitShapeDefs unitMemInv phiTransform mmTransformSupply mmTraceProofs
  removeUnusedDefs fmpPruneSim instIdxIndep stateFrame stateEquiv
  sccpDefs simplifyCfgDefs loadElimDefs fmpStageRel
  o1LowerDloadRelocationKernel
  passSimulationDefs venomExecSemantics venomState venomInst list

(* ===== The contract ===== *)

(* One pass occurrence: the function rows it needs and owes (wf_ssa is in
   oc_pre only where the walk has it: not after Mem2Var or FmpLowering
   until the next MakeSSA), how its input entry state is chosen from the
   output's (equality for exact passes, gas_variant for passes that drop
   GAS reads, the parameter-prefix relation for FmpPrune), what the
   results are compared after (I, or fmp_prune_normalize), and the
   correspondence of reachable states (mem_corr for passes that move no
   memory), and, for occurrences at positions 37-60 only, the entry
   relation under which the occurrence reflects memory changes
   (oc_reflect, indexed by a caller-supplied address map; NONE owes
   nothing). *)
Datatype:
  o2_occ = <|
    oc_pre : ir_function -> bool;
    oc_post : ir_function -> bool;
    oc_entry : ir_function -> ir_function -> venom_state -> venom_state -> bool;
    oc_norm : venom_state -> venom_state;
    oc_corr : instruction -> venom_state -> instruction -> venom_state -> bool;
    oc_reflect :
      ((num -> num option) -> ir_function -> ir_function ->
       venom_state -> venom_state -> bool) option
  |>
End

(* The result relation, with the revert-payload clause: an abort keeps its
   kind and its return data, and nothing else of an aborted state is
   observable, since an abort ends every frame above it. *)
Definition o2_result_rel_def:
  o2_result_rel N r r' <=>
    case (r, r') of
      (IntRet v s, IntRet v' s') =>
        v' = v /\ execution_frame (N s') = execution_frame (N s)
    | (Halt s, Halt s') => execution_frame (N s') = execution_frame (N s)
    | (Abort a s, Abort a' s') => a' = a /\ s'.vs_returndata = s.vs_returndata
    | _ => F
End

(* Terminating runs of fn in X from s0 are matched by fn' in X' from t0.
   The results' frames include the remaining GAS readings, which is what
   lets a gas-variant callee compose across INVOKE. *)
Definition o2_run_sim_def:
  o2_run_sim N X X' fn fn' s0 t0 <=>
    !fuel. terminates (run_blocks fuel X fn s0) ==>
      ?fuel'. o2_result_rel N (run_blocks fuel X fn s0)
                              (run_blocks fuel' X' fn' t0)
End

(* Every reachable state of the output frame has a reachable input state
   it corresponds to, with the INVOKE match (call_corr) after N, the revert
   forwarding and the decode-abort arm (Arm: the decoder work's
   in_decode_abort_prefix, a parameter so that its change reopens nothing
   here) carried over. *)
Definition o2_frame_corr_def:
  o2_frame_corr N Corr Arm X X' fn fn' s0 t0 <=>
    !inst' t. frame_reach X' fn' t0 inst' t ==>
      ?inst s. frame_reach X fn s0 inst s /\ Corr inst s inst' t /\
               call_corr inst (N s) inst' (N t) /\
               (in_revert_forward fn s <=> in_revert_forward fn' t) /\
               (Arm fn s ==> Arm fn' t)
End

(* X' is X with fn replaced by fn' (every pass but FmpPrune). *)
Definition ctx_with_fn_def:
  ctx_with_fn (X : venom_context) (fn' : ir_function) =
    X with ctx_functions := replace_fn fn'.fn_name fn' X.ctx_functions
End

Definition same_callees_def:
  same_callees (Obs : venom_context) X X' (fn : ir_function) fn' <=>
    X' = ctx_with_fn X fn'
End

(* ===== The clause R1 found missing ===== *)

Definition mem_byte_def:
  mem_byte (m : byte list) i = if i < LENGTH m then EL i m else 0w
End

(* Some reachable step of fn's frame changes the value of byte i (an INVOKE
   is one step, so its callees' writes count).  A store of the value
   already there changes nothing. *)
Definition frame_changes_def:
  frame_changes X fn s0 (i : num) <=>
    ?inst s s1 fuel.
      frame_reach X fn s0 inst s /\ step_inst fuel X inst s = OK s1 /\
      mem_byte s1.vs_memory i <> mem_byte s.vs_memory i
End

(* Input to output, from every reachable input entry.  k is a ghost
   address map the caller supplies (its own bytes to where the output
   holds them); E k relates entry states consistently with k.  If the
   input frame changes byte a and some output entry is related under k,
   then one is whose frame changes k's image of a.  Input first, unlike
   the rest of the contract, because the caller's input run is given and
   the callee's later form must be found for it; k is quantified outside
   the choice of t0, so the choice cannot drop the caller's bytes. *)
Definition o2_change_reflect_def:
  o2_change_reflect E Inv X X' (fn : ir_function) fn' <=>
    !s0 a (k : num -> num option).
      fn_entry_state fn s0 /\ fn_entry_inv Inv X fn s0 /\
      frame_changes X fn s0 a /\
      (?t. fn_entry_state fn' t /\ E k fn fn' s0 t) ==>
      ?t0. fn_entry_state fn' t0 /\ E k fn fn' s0 t0 /\
           !z. k a = SOME z ==> frame_changes X' fn' t0 z
End

Definition reflect_owed_def:
  (reflect_owed NONE Inv X X' fn fn' <=> T) /\
  (reflect_owed (SOME E) Inv X X' fn fn' <=>
     o2_change_reflect E Inv X X' fn fn')
End

Definition map_within_def:
  map_within (k : num -> num option) P <=> !a z. k a = SOME z ==> P a z
End

(* Non-relocating occurrences: equal entries (or gas-variant ones), every
   byte its own image. *)
Definition reflect_id_def:
  reflect_id k (f : ir_function) (f' : ir_function) (s : venom_state) t <=>
    s = t /\ map_within k (\a z. z = a)
End

Definition reflect_gas_def:
  reflect_gas k (f : ir_function) (f' : ir_function) (s : venom_state) t <=>
    gas_variant t s /\ map_within k (\a z. z = a)
End

(* The contract.  step is the pass on the supply definition, on the unit
   the walk observed (Obs: callees finished, callers raw); X and X' are
   the contexts the input and output run in.  CtxOk is the premise about
   finished callees, relating what the pass read (Obs) to what runs (X);
   Inv is any step-closed invariant of X and Need what the pass uses of
   it.  The input entry state is chosen from the output's, so one shape
   covers exact passes (oc_entry: equality) and gas-variant ones. *)
Definition o2_pass_contract_def:
  o2_pass_contract (oc : o2_occ) Inv Need CtxOk Arm step <=>
    !(Obs : venom_context) X X' supply fn fn' supply'.
      step Obs supply fn = SOME (fn', supply') /\
      MEM fn X.ctx_functions /\ MEM fn' X'.ctx_functions /\
      oc.oc_pre fn /\ CtxOk Obs X X' fn fn' /\
      reachability_closed Inv X /\
      (!f inst s. Inv X f inst s ==> Need X f inst s) ==>
      oc.oc_post fn' /\ fn'.fn_name = fn.fn_name /\
      fn_entry_label fn' = fn_entry_label fn /\
      reflect_owed oc.oc_reflect Inv X X' fn fn' /\
      !t0. fn_entry_state fn' t0 ==>
        ?s0. fn_entry_state fn s0 /\ oc.oc_entry fn fn' s0 t0 /\
             (fn_entry_inv Inv X fn s0 ==>
                o2_run_sim oc.oc_norm X X' fn fn' s0 t0 /\
                o2_frame_corr oc.oc_norm oc.oc_corr Arm X X' fn fn' s0 t0)
End

(* ===== Cuts and the walk step ===== *)

(* The cut context of function name at form k, with every other function
   at form j: form m n is function n after the walk's first m passes. *)
Definition cut_ctx_def:
  cut_ctx (C : venom_context) (form : num -> string -> ir_function) name k j =
    C with ctx_functions :=
      MAP (\g. if g.fn_name = name then form k name else form j g.fn_name)
        C.ctx_functions
End

(* Callees of X correspond to their namesakes in X' (the hand-off the
   induction hypothesis gives; FmpPrune's whole-context step reads it
   instead of fmp_stage_root's joint stack relation). *)
Definition o2_callee_rel_def:
  o2_callee_rel E N X X' <=>
    ctx_fn_names X' = ctx_fn_names X /\
    !name g g'.
      lookup_function name X.ctx_functions = SOME g /\
      lookup_function name X'.ctx_functions = SOME g' ==>
      !t0. fn_entry_state g' t0 ==>
        ?s0. fn_entry_state g s0 /\ E g g' s0 t0 /\
             o2_run_sim N X X' g g' s0 t0
End

(* Cut (a,b) for function name: form a against callees at form a, to form
   b against callees at form b.  The cuts are (0,23), (23,36), (36,37),
   (37,56) and (56,60); every cut's start is the previous cut's end, so a
   caller never runs un-lowered against a lowered callee. *)
Definition o2_cut_stmt_def:
  o2_cut_stmt E N Corr Inv Rf Arm C form name (a : num) (b : num) <=>
    reflect_owed Rf Inv (cut_ctx C form name a a) (cut_ctx C form name b b)
      (form a name) (form b name) /\
    !t0. fn_entry_state (form b name) t0 ==>
      ?s0. fn_entry_state (form a name) s0 /\
           E (form a name) (form b name) s0 t0 /\
           (fn_entry_inv Inv (cut_ctx C form name a a) (form a name) s0 ==>
              o2_run_sim N (cut_ctx C form name a a) (cut_ctx C form name b b)
                (form a name) (form b name) s0 t0 /\
              o2_frame_corr N Corr Arm (cut_ctx C form name a a)
                (cut_ctx C form name b b) (form a name) (form b name) s0 t0)
End

Definition o2_cuts_def:
  o2_cuts = [(0n,23n); (23,36); (36,37); (37,56); (56,60)]
End

(* The induction step over callee_first: every cut of every callee gives
   every cut of the caller.  E, N, Corr, Inv and Rf are per cut; Rf is
   NONE for the cuts ending at or before 36. *)
Definition o2_walk_step_def:
  o2_walk_step E N Corr Inv Rf Arm C form name <=>
    (!g. MEM g (fn_invoke_targets (form 0 name)) ==>
         EVERY (\(a,b). o2_cut_stmt (E a) (N a) (Corr a) (Inv a) (Rf a) Arm C form g a b)
           o2_cuts) ==>
    EVERY (\(a,b). o2_cut_stmt (E a) (N a) (Corr a) (Inv a) (Rf a) Arm C form name a b)
      o2_cuts
End

(* ===== Trial R1: instances by statement ===== *)

Definition no_inv_def:
  no_inv (X : venom_context) (f : ir_function) (i : instruction)
         (s : venom_state) <=> T
End

Definition exact_occ_def:
  exact_occ pre post =
    <| oc_pre := pre; oc_post := post;
       oc_entry := (\f f' (s : venom_state) t. s = t);
       oc_norm := I; oc_corr := mem_corr; oc_reflect := NONE |>
End

(* An exact occurrence that may sit after 36: Rf is SOME reflect_id there (RemoveUnused: reflect_gas),
   NONE before. *)
Definition late_occ_def:
  late_occ Rf pre post = exact_occ pre post with oc_reflect := Rf
End

(* PhiElimination: exact, any context. *)
Definition phi_elim_instance_def:
  phi_elim_instance Rf Arm <=>
    o2_pass_contract
      (late_occ Rf
         (\fn. wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
               fn_pseudos_prefix fn /\ first_block_no_preds fn /\
               first_block_no_phi fn)
         wf_function)
      no_inv no_inv same_callees Arm
      (\Obs (supply : ir_supply) fn. SOME (phiTransform$transform_function fn, supply))
End

(* RemoveUnused: gas-variant; the input's GAS oracle is chosen from the
   output's (remove_unused_function_correct_gas). *)
Definition remove_unused_instance_def:
  remove_unused_instance Rf Arm <=>
    o2_pass_contract
      <| oc_pre := (\fn. wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
                         alloca_pointer_confined fn);
         oc_post := wf_function;
         oc_entry := (\f f' s t. gas_variant t s);
         oc_norm := I; oc_corr := mem_corr; oc_reflect := Rf |>
      no_inv no_inv
      (\Obs X X' fn fn'. same_callees Obs X X' fn fn' /\ venom_wf X)
      Arm (\Obs (supply : ir_supply) fn. SOME (remove_unused_function fn, supply))
End

(* MemMerge inside the 37-56 cut: its memory premise restated on the
   lowered shape (lowered_mem_ok at the run's initial fmp), with the
   decode-abort arm and an explicit no-wrap bound, neither of which
   lowered_mem_ok gives; mm_static_mem_ok cannot be bridged from it. *)
Definition mm_lowered_need_def:
  mm_lowered_need eom Arm (X : venom_context) fn inst s <=>
    in_revert_forward fn s \/ Arm fn s \/
    EVERY (\(off,len). len = 0 \/
                       (off + len < dimword (:256) /\
                        (off + len <= eom \/ w2n s.vs_initial_fmp <= off)))
      (inst_mem_ranges inst s)
End

Definition mm_instance_def:
  mm_instance eom Arm Inv <=>
    o2_pass_contract
      (late_occ (SOME reflect_id)
         (\fn. fn_inst_wf fn /\ wf_function fn /\ wf_ssa fn /\ all_reachable fn)
         (\fn. wf_function fn /\ wf_ssa fn))
      Inv (mm_lowered_need eom Arm) same_callees Arm
      (\Obs (supply : ir_supply) fn. SOME (transform_function_supply supply fn))
End

(* RICF: the forwarding decision reads the readonly analysis of the
   observed unit, whose callees are finished (form 60); the run is in the
   23-36 cut, whose callees are at form 36.  So the premise about finished
   callees must say of X's callees what the analysis says of Obs's: no
   step of the callee frame an INVOKE enters changes a byte of the caller
   allocation passed at a readonly position.  Stepwise, not net over the
   INVOKE: the forwarded callee reads the caller's bytes while it runs. *)
Definition ricf_callee_ok_def:
  ricf_callee_ok Obs X (fn : ir_function) <=>
    !s0 inst s nm ops i p id base sz g args sg j.
      fn_entry_state fn s0 /\ frame_reach X fn s0 inst s /\
      decode_invoke inst = SOME (nm, ops) /\ i < LENGTH ops /\
      rma_is_readonly (readonly_mem_analyze Obs) nm i /\
      eval_operand (EL i ops) s = SOME p /\
      FLOOKUP s.vs_allocas id = SOME (base, sz) /\ base = w2n p /\
      lookup_function nm X.ctx_functions = SOME g /\
      eval_operands ops s = SOME args /\ setup_callee g args s = SOME sg /\
      base <= j /\ j < base + sz ==>
      ~frame_changes X g sg j
End

Definition ricf_instance_def:
  ricf_instance Arm Inv <=>
    o2_pass_contract
      (exact_occ
         (\fn. wf_ssa fn /\ ricf_full_alloca_copies fn /\
               ricf_no_derived_mutable_sibling fn /\ ricf_src_alloca fn /\
               ricf_param_order_ok fn)
         wf_ssa)
      Inv no_inv
      (\Obs X X' fn fn'. same_callees Obs X X' fn fn' /\
                         ricf_callee_ok Obs X fn)
      Arm
      (\Obs (supply : ir_supply) fn.
         SOME (ricf_transform_function (icf_fn_meta_of Obs)
                 Obs.ctx_functions (readonly_mem_analyze Obs) fn, supply))
End

(* FmpPrune, the last step of the 37-56 cut: the whole context at once,
   entry states related by parameter prefix and return-PC token (not
   frame_sim), results compared after fmp_prune_normalize, callees matched
   by the hypothesis o2_callee_rel rather than fmp_stage_root. *)
Definition fmp_prune_instance_def:
  fmp_prune_instance Arm <=>
    o2_pass_contract
      <| oc_pre := (\fn. canonical_param_prefix fn /\ wf_ssa fn /\
                         fn_pseudos_prefix fn);
         oc_post := (\fn. T);
         oc_entry := (\f f' s t. fmp_prune_params_rel f f' s t /\
                                 fmp_prune_step_rel f {} s t);
         oc_norm := fmp_prune_normalize; oc_corr := mem_corr;
         oc_reflect := SOME (\k f f' s t. fmp_prune_params_rel f f' s t /\
                                fmp_prune_step_rel f {} s t /\
                                map_within k (\a z. z = a)) |>
      no_inv no_inv
      (\Obs X X' fn fn'.
         o1_fn_shape X fn /\
         o2_callee_rel (\g g' s t. fmp_prune_params_rel g g' s t /\
                                  fmp_prune_step_rel g {} s t)
           fmp_prune_normalize X X')
      Arm
      (\Obs (supply : ir_supply) fn. OPTION_MAP (\fn'. (fn', supply)) (fmp_prune_function fn))
End

(* ===== Reflection at the occurrences where it is least obvious ===== *)

(* SCCP at 41: operands get constants equal to their values, JNZ becomes
   JMP and ASSERT becomes NOP only where the lattice proves the outcome;
   no memory write is removed.  Lockstep basis: sccp_exec_block_eq. *)
Definition sccp_reflect_def:
  sccp_reflect <=>
    !X fn fn'.
      venom_wf X /\ MEM fn X.ctx_functions /\ wf_ssa fn /\
      sccp_function fn = SOME fn' ==>
      o2_change_reflect reflect_id no_inv
        X (ctx_with_fn X fn') fn fn'
End

(* SimplifyCFG at 42: drops blocks unreachable in its input's CFG (the
   ones SCCP's JNZ-to-JMP at 41 cut off), JMPs and jump-only blocks; every
   non-terminator of a reachable block stays.  Basis: fn_bisim_fuel's
   lockstep, made step-level. *)
Definition simplify_cfg_reflect_def:
  simplify_cfg_reflect <=>
    !X fn.
      MEM fn X.ctx_functions /\ wf_function fn /\ fn_inst_wf fn /\
      fn_shape_ok fn /\ first_block_no_preds fn /\ simplify_cfg_fn_ok fn ==>
      o2_change_reflect reflect_id no_inv
        X (ctx_with_fn X (simplify_cfg_fn fn)) fn (simplify_cfg_fn fn)
End

(* LoadElim at 26 and 44: a store becomes NOP only when every value the
   lattice holds for its key equals the stored operand, so it changes no
   byte's value; INVOKE clears the lattice.  At 26 the clause is not owed
   (the 23-36 cut's callees are already at 36); at 44 it is.  Basis: the
   input-to-output lockstep le_coupled_nonterm_step (index offset by the
   inserted PHIs).  Inv carries load_elim_function_correct's premises. *)
Definition load_elim_reflect_def:
  load_elim_reflect Inv <=>
    !X fn.
      MEM fn X.ctx_functions /\ wf_function fn /\ wf_ssa fn /\
      reachability_closed Inv X ==>
      o2_change_reflect reflect_id Inv
        X (ctx_with_fn X (load_elim_function fn)) fn (load_elim_function fn)
End

(* ConcretizeMemLoc at 37, frame level.  cs maps each caller-owned site
   live at entry, (input base, size), to its output base: the caller arm
   of relocation_pair (activation_cache below the current frame), with
   positions = concretize_positions of the output context.  Entry states
   agree on those bytes at the relocated addresses, on the reserved
   region below lo, and on parameters up to the same shift. *)
Definition concretize_entry_rel_def:
  concretize_entry_rel lo (cs : (num # num) |-> num) (s0 : venom_state) t0 <=>
    (!b sz c d sz' c'.
       FLOOKUP cs (b,sz) = SOME c /\ FLOOKUP cs (d,sz') = SOME c' /\
       (b,sz) <> (d,sz') ==>
       (b + sz <= d \/ d + sz' <= b) /\ (c + sz <= c' \/ c' + sz' <= c)) /\
    (!b sz c j. FLOOKUP cs (b,sz) = SOME c /\ j < sz ==>
       lo <= b /\ mem_byte t0.vs_memory (c + j) = mem_byte s0.vs_memory (b + j)) /\
    (!i. i < lo ==> mem_byte t0.vs_memory i = mem_byte s0.vs_memory i) /\
    LIST_REL (\x y. x = y \/
                    ?b sz c. FLOOKUP cs (b,sz) = SOME c /\
                             b <= w2n x /\ w2n x < b + sz /\
                             w2n y = c + (w2n x - b))
      s0.vs_params t0.vs_params
End

Definition concretize_image_def:
  concretize_image lo (cs : (num # num) |-> num) a z <=>
    (a < lo /\ z = a) \/
    ?b sz c. FLOOKUP cs (b,sz) = SOME c /\ b <= a /\ a < b + sz /\
             z = c + (a - b)
End

Definition concretize_reflect_rel_def:
  concretize_reflect_rel lo k (f : ir_function) (f' : ir_function) s t <=>
    ?cs. concretize_entry_rel lo cs s t /\ map_within k (concretize_image lo cs)
End

(* The 36-37 cut's clause. *)
Definition concretize_reflect_def:
  concretize_reflect lo Inv C form name <=>
    reflect_owed (SOME (concretize_reflect_rel lo)) Inv
      (cut_ctx C form name 36 36) (cut_ctx C form name 37 37)
      (form 36 name) (form 37 name)
End

(* FmpLowering at 38, frame level: the caller's live DALLOCA sites sm,
   source (base, size) to target (base, root id), placed as fmp_sites_ok
   says, memory agreeing as ld_memory_agree says below eom outside the
   taint mask and on the sites at the shifted address.  The shift is per
   site, not constant (runner reclaim). *)
Definition fmp_entry_rel_def:
  fmp_entry_rel eom mask sm (s0 : venom_state) (t0 : venom_state) <=>
    fmp_sites_ok sm (w2n t0.vs_initial_fmp) (w2n s0.vs_initial_fmp)
      (w2n t0.vs_fmp) s0.vs_fmp /\
    ld_memory_agree (fmp_ld_sites sm) eom mask s0.vs_memory t0.vs_memory
End

Definition fmp_image_def:
  fmp_image eom (mask : num set) (sm : (num # num) |-> (num # num)) a z <=>
    (a < eom /\ a NOTIN mask /\ z = a) \/
    ?b w c id j. FLOOKUP sm (b,w) = SOME (c,id) /\ j < w /\
                 a = b + j /\ z = c + j
End

Definition fmp_reflect_rel_def:
  fmp_reflect_rel k (f : ir_function) (f' : ir_function) s t <=>
    ?eom mask sm. fmp_entry_rel eom mask sm s t /\
                  map_within k (fmp_image eom mask sm)
End

(* FmpLowering's part of the 37-56 cut: f_37 against {g_37} to f_38
   against {g_55}. *)
Definition fmp_lowering_reflect_def:
  fmp_lowering_reflect Inv C form name <=>
    reflect_owed (SOME fmp_reflect_rel) Inv
      (cut_ctx C form name 37 37) (cut_ctx C form name 38 55)
      (form 37 name) (form 38 name)
End

(* ===== The readonly lemma at the finished form ===== *)

(* Syntactic readonly at form 60 gives no change at form 60.  PDisc is
   the lowered-form pointer discipline the lemma needs, a property of the
   code (not on main: O1 has provenance with concrete addresses only at
   row 3, o1_static_inv's fn_static_ptr_ok plus access_ok eom G; after
   FmpLowering only lowered_mem_ok's ranges).  Prov s0 i j: at entry,
   byte j is in the buffer parameter i points to, outside the callee's
   own memory and reachable through no other parameter. *)
Definition rma_lowered_sound_def:
  rma_lowered_sound PDisc Prov (C : venom_context) <=>
    PDisc C ==>
    !nm g i s0 j.
      lookup_function nm C.ctx_functions = SOME g /\
      rma_is_readonly (readonly_mem_analyze C) nm i /\
      fn_entry_state g s0 /\ Prov s0 i j ==>
      ~frame_changes C g s0 j
End

Definition all_at_def:
  all_at (C : venom_context) (form : num -> string -> ir_function) j =
    C with ctx_functions := MAP (\g. form j g.fn_name) C.ctx_functions
End

(* R1's composition for RICF and IRCF, by statement: each callee's three
   late cuts reflect (E37: concretize_reflect_rel, E56: the 37-56 cut's
   relation, FmpLowering's composed with the 17 middle passes' and
   FmpPrune's, E60: 57-60's), the readonly lemma holds at form 60, and
   Transport carries Prov from a form-36 entry along related entries to
   form 60; then RICF's premise holds for every caller at 24.  Contexts:
   the caller runs at 24 against callees at 36; a callee's frame never
   enters its caller (callee_first), so its cut context's caller form
   does not matter. *)
Definition ricf_need_composes_def:
  ricf_need_composes E37 E56 E60 Inv PDisc Prov Transport C form <=>
    (!g. MEM g (ctx_fn_names C) ==>
       reflect_owed (SOME E37) Inv (cut_ctx C form g 36 36)
         (cut_ctx C form g 37 37) (form 36 g) (form 37 g) /\
       reflect_owed (SOME E56) Inv (cut_ctx C form g 37 37)
         (cut_ctx C form g 56 56) (form 37 g) (form 56 g) /\
       reflect_owed (SOME E60) Inv (cut_ctx C form g 56 56)
         (cut_ctx C form g 60 60) (form 56 g) (form 60 g)) /\
    rma_lowered_sound PDisc Prov (all_at C form 60) /\
    PDisc (all_at C form 60) /\ Transport E37 E56 E60 Prov ==>
    !f. MEM f (ctx_fn_names C) ==>
        ricf_callee_ok (all_at C form 60) (cut_ctx C form f 24 36) (form 24 f)
End

(* ===== The gas splice across INVOKE (the fifth 3 December condition) ===== *)

(* A frame's run up to a point depends only on the readings it has used:
   any unread suffix may be swapped.  While readings remain, no exhausted
   (0w) read has happened. *)
Definition gas_suffix_free_def:
  gas_suffix_free X fn <=>
    !s0 inst s. frame_reach X fn s0 inst s /\ s.vs_gas_readings <> [] ==>
      ?p. s0.vs_gas_readings = p ++ s.vs_gas_readings /\
          !gs. frame_reach X fn (s0 with vs_gas_readings := p ++ gs) inst
                 (s with vs_gas_readings := gs)
End

(* An output INVOKE step whose callee pair is gas-variant (the callee's
   input readings chosen from its output's) is matched by an input INVOKE
   step from the same state with the callee's chosen readings in place of
   the caller's unread suffix; with gas_suffix_free that is the caller's
   chosen stream, prefix ++ callee choice. *)
Definition gas_splice_invoke_def:
  gas_splice_invoke N X X' <=>
    (!s. (N s).vs_gas_readings = s.vs_gas_readings) /\
    o2_callee_rel (\g g' s t. gas_variant s t) N X X' ==>
    !fuel' inst s t t1.
      inst.inst_opcode = INVOKE /\ gas_variant s t /\
      step_inst fuel' X' inst t = OK t1 ==>
      ?rs fuel s1.
        step_inst fuel X inst (s with vs_gas_readings := rs) = OK s1 /\
        state_equiv {} (N s1) (N t1)
End

(* ===== C2/X4: the instruction shape as a parameter ===== *)

Datatype:
  shape_level = ShapeO1 | ShapeO2
End

(* What O2 adds to label_positions_ok: a DJMP's listed targets, the
   sparse selector's OFFSET of a data section, and the literal pool's
   CODECOPY from a data section label. *)
Definition o2_label_positions_ok_def:
  o2_label_positions_ok inst <=>
    label_positions_ok inst \/
    case (inst.inst_opcode, inst.inst_operands) of
      (DJMP, sel :: ls) =>
        ~is_label_operand sel /\ ls <> [] /\ EVERY is_label_operand ls
    | (OFFSET, [c; Label l]) => ~is_label_operand c /\ ~reserved_label l
    | (CODECOPY, [dst; Label l; sz]) =>
        ~reserved_label l /\ ~is_label_operand dst /\ ~is_label_operand sz
    | _ => F
End

Definition inst_shape_o2_def:
  inst_shape_o2 inst <=>
    (is_read0_opcode inst.inst_opcode ==> inst.inst_operands = []) /\
    (inst.inst_opcode = PHI ==>
       2 <= LENGTH (phi_pairs inst.inst_operands) /\
       ALL_DISTINCT (MAP FST (phi_pairs inst.inst_operands))) /\
    o2_label_positions_ok inst
End

(* The O1 instance is inst_shape_ok by its defining equation. *)
Definition inst_shape_ok_at_def:
  inst_shape_ok_at ShapeO1 inst = inst_shape_ok inst /\
  inst_shape_ok_at ShapeO2 inst = inst_shape_o2 inst
End

(* ===== X7/SEQ-15994: the data-label layout ===== *)

(* An item's bytes in code: a label item is its target's address,
   encoded by enc (the assembler's symbol-size big-endian bytes). *)
Definition data_item_bytes_def:
  data_item_bytes enc (labels : (string, bytes32) fmap) (DataBytes bs) =
    SOME bs /\
  data_item_bytes enc labels (DataLabel l) = OPTION_MAP enc (FLOOKUP labels l)
End

(* A data section sits in code at its label's address. *)
Definition data_section_laid_out_def:
  data_section_laid_out enc labels (code : byte list) ds <=>
    ?a bss. FLOOKUP labels ds.ds_label = SOME a /\
            OPT_MMAP (data_item_bytes enc labels) ds.ds_items = SOME bss /\
            w2n a + LENGTH (FLAT bss) <= LENGTH code /\
            TAKE (LENGTH (FLAT bss)) (DROP (w2n a) code) = FLAT bss
End

(* Every label a DJMP lists has an address no other label shares, so
   resolve_label_addr finds it from the address a table entry holds. *)
Definition djmp_targets_resolve_def:
  djmp_targets_resolve labels (ctx : venom_context) <=>
    !fn inst l.
      MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
      inst.inst_opcode = DJMP /\ MEM (Label l) (TL inst.inst_operands) ==>
      ?a. FLOOKUP labels l = SOME a /\ resolve_label_addr labels a = SOME l
End

(* The unit-level relation between a unit and the state it runs in: the
   jump tables and the literal pool are in the code where their labels
   say, and jump targets resolve.  The semantics never writes vs_labels
   or vs_code, so an entry state's layout holds along the run. *)
Definition unit_data_layout_def:
  unit_data_layout enc (unit : compilation_unit) (s : venom_state) <=>
    EVERY (data_section_laid_out enc s.vs_labels s.vs_code)
      unit.cu_data_segment /\
    djmp_targets_resolve s.vs_labels unit.cu_context
End
