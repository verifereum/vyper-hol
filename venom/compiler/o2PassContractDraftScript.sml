(*
 * DRAFT, never merged: the O2 pass contract (round 2), the callee-first
 * walk step, the readonly pullback lemmas, the trial-R1 instances, the O2
 * instruction shape and the data-label layout relation.  Every statement
 * is a Definition of a proposition, so the theory proves nothing and holds
 * no cheat; building it typechecks the texts.
 *
 * TOP-LEVEL:
 *   o2_pass_contract      — the shape every O2 pass occurrence proves
 *   o2_kind_at, occ_of_kind — the occurrences whose result or call
 *                           relation departs from equality, by kind
 *   o2_run_sim, o2_frame_corr — two-way runs, per-state choice of input
 *   o2_call_handoff       — a callee pair's relation gives the INVOKE step
 *   o2_walk_step          — the induction step over callee_first
 *   rma_root_complete     — the analysis marks every true-root write site
 *   pullback_45_60, prov_step, pullback_36_44, load_elim_nop_keeps
 *                         — the readonly fact pulled back to form 36
 *   form36_rooted_writes  — at form 36 only rooted sites change a buffer
 *   ricf_callee_ok, ricf_need_composes — RICF's premise and its proof
 *   gas_suffix_free, gas_splice_invoke — the gas splice across INVOKE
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
  fmpLowerSequenceExec o1LowerDloadShared callLayoutDefs
  removeUnusedDefs fmpPruneSim instIdxIndep stateFrame stateEquiv
  sccpDefs simplifyCfgDefs loadElimDefs fmpStageRel ptrDiscipline memLocDefs
  o1LowerDloadRelocationKernel dftRunRel
  passSimulationDefs venomExecSemantics venomState venomInst list

(* ===== The contract ===== *)

(* One pass occurrence.  k is a ghost address map, input address to output
   address, that only relocating occurrences read.  oc_entry picks the
   input entry state for an output one (equality; gas_variant where GAS
   reads are dropped; the parameter-prefix relation for FmpPrune; the
   relocation for 27, 37, 38 and RemoveUnused before 37).  oc_res compares
   IntRet and Halt results (aborts are fixed by o2_result_rel); oc_corr and
   oc_call compare reachable states and INVOKE sites.  Defaults:
   frame_result_rel, mem_corr, call_corr. *)
Datatype:
  o2_occ = <|
    oc_pre : ir_function -> bool;
    oc_post : ir_function -> bool;
    oc_entry : (num -> num option) -> ir_function -> ir_function ->
               venom_state -> venom_state -> bool;
    oc_res : (num -> num option) -> exec_result -> exec_result -> bool;
    oc_corr : (num -> num option) -> instruction -> venom_state ->
              instruction -> venom_state -> bool;
    oc_call : (num -> num option) -> instruction -> venom_state ->
              instruction -> venom_state -> bool
  |>
End

(* An abort keeps its kind and its return data; nothing else of an aborted
   state is observable, since an abort ends every frame above it. *)
Definition o2_result_rel_def:
  o2_result_rel Res r r' <=>
    case (r, r') of
      (Abort a s, Abort a' s') => a' = a /\ s'.vs_returndata = s.vs_returndata
    | (Abort a s, _) => F
    | (_, Abort a' s') => F
    | _ => Res r r'
End

Definition o2_entry_ok_def:
  o2_entry_ok oc Inv X fn fn' k s0 t0 <=>
    fn_entry_state fn s0 /\ oc.oc_entry k fn fn' s0 t0 /\
    fn_entry_inv Inv X fn s0
End

(* Two-way, as O1's fn_bisim, under the entry guard: an output entry with
   some related input entry satisfying Inv.  Each direction chooses the
   other side's entry per run, so a gas-variant pass picks the readings
   the run needs. *)
Definition o2_run_sim_def:
  o2_run_sim oc Inv X X' fn fn' <=>
    !k. (!t0 fuel'.
           fn_entry_state fn' t0 /\ (?s. o2_entry_ok oc Inv X fn fn' k s t0) /\
           terminates (run_blocks fuel' X' fn' t0) ==>
           ?s0 fuel. o2_entry_ok oc Inv X fn fn' k s0 t0 /\
                     o2_result_rel (oc.oc_res k) (run_blocks fuel X fn s0)
                                                 (run_blocks fuel' X' fn' t0)) /\
        (!s0 fuel.
           (?t. fn_entry_state fn' t /\ o2_entry_ok oc Inv X fn fn' k s0 t) /\
           terminates (run_blocks fuel X fn s0) ==>
           ?t0 fuel'. fn_entry_state fn' t0 /\ o2_entry_ok oc Inv X fn fn' k s0 t0 /\
                      o2_result_rel (oc.oc_res k) (run_blocks fuel X fn s0)
                                                  (run_blocks fuel' X' fn' t0))
End

(* Every reachable output state has a reachable input state, from an input
   entry chosen for that state (the per-state gas choice: the dead-GAS
   loop "L: %dead = gas(); log0 0w,0w; invoke @noop(); jmp L" with RemoveUnused
   output readings [1w] needs n dead readings before 1w at the n-th trip,
   so no one entry serves every state).  Revert forwarding and the
   decode-abort arm (Arm, a parameter so its change reopens nothing) carry
   over. *)
Definition o2_frame_corr_def:
  o2_frame_corr oc Arm Inv X X' fn fn' <=>
    !k t0 inst' t.
      fn_entry_state fn' t0 /\ (?s. o2_entry_ok oc Inv X fn fn' k s t0) /\
      frame_reach X' fn' t0 inst' t ==>
      ?s0 inst s. o2_entry_ok oc Inv X fn fn' k s0 t0 /\
                  frame_reach X fn s0 inst s /\
                  oc.oc_corr k inst s inst' t /\ oc.oc_call k inst s inst' t /\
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

(* step is the pass on the supply definition, on the unit the walk
   observed (Obs: callees finished, callers raw); X and X' are the contexts
   the input and output run in.  CtxOk relates what the pass read (Obs) to
   what runs (X); Inv is any step-closed invariant of X and Need what the
   pass uses of it. *)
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
      o2_run_sim oc Inv X X' fn fn' /\ o2_frame_corr oc Arm Inv X X' fn fn'
End

(* ===== Departing occurrences ===== *)

Definition mem_byte_def:
  mem_byte (m : byte list) i = if i < LENGTH m then EL i m else 0w
End

(* K1, dead bytes: frames equal but for memory bytes in D s, which no later
   read sees (Mem2Var 9, LoadElim 17 and 26, IRCF 24, RICF 25, DSE 29). *)
Definition dead_frame_eq_def:
  dead_frame_eq (D : venom_state -> num set) s s' <=>
    execution_frame (s' with vs_memory := []) =
      execution_frame (s with vs_memory := []) /\
    !i. i NOTIN D s ==> mem_byte s'.vs_memory i = mem_byte s.vs_memory i
End

Definition dead_res_def:
  dead_res D (k : num -> num option) r r' <=>
    case (r, r') of
      (IntRet v s, IntRet v' s') => v' = v /\ dead_frame_eq D s s'
    | (Halt s, Halt s') => dead_frame_eq D s s'
    | _ => F
End

(* sz bytes at x in s equal sz bytes at y in s'. *)
Definition ptr_bytes_eq_def:
  ptr_bytes_eq sz (s : venom_state) (s' : venom_state) x y <=>
    !j. j < sz ==>
        mem_byte s'.vs_memory (w2n y + j) = mem_byte s.vs_memory (w2n x + j)
End

(* RICF's and IRCF's INVOKE: same callee, frames equal outside D, an
   argument either equal or swapped from an input alloca (the copy) to an
   output address holding the same bytes over the alloca's size. *)
Definition dead_call_def:
  dead_call D (k : num -> num option) inst s inst' t <=>
    (inst'.inst_opcode = INVOKE ==>
       inst.inst_opcode = INVOKE /\ dead_frame_eq D s t /\
       ?nm ops ops' args args'.
         decode_invoke inst = SOME (nm,ops) /\
         decode_invoke inst' = SOME (nm,ops') /\
         eval_operands ops s = SOME args /\ eval_operands ops' t = SOME args' /\
         LIST_REL (\x y. y = x \/
                         ?id sz. FLOOKUP s.vs_allocas id = SOME (w2n x, sz) /\
                                 ptr_bytes_eq sz s t x y) args args')
End

(* K2, relocation by k (LowerDload 27, ConcretizeMemLoc 37, FmpLowering 38,
   RemoveUnused 28/33/36 deleting dead allocas): a byte at a moves to k a,
   a word is equal or a relocated address, the layout fields are free. *)
Definition reloc_word_def:
  reloc_word (k : num -> num option) (x : bytes32) (y : bytes32) <=>
    y = x \/ k (w2n x) = SOME (w2n y)
End

Definition layout_free_def:
  layout_free (s : venom_state) =
    execution_frame (s with <| vs_memory := []; vs_params := [];
                               vs_allocas := FEMPTY; vs_alloca_next := 0;
                               vs_fmp := 0w; vs_call_entry_fmp := 0w;
                               vs_initial_fmp := 0w |>)
End

Definition reloc_frame_def:
  reloc_frame k s s' <=>
    layout_free s' = layout_free s /\
    LIST_REL (reloc_word k) s.vs_params s'.vs_params /\
    !a z. k a = SOME z ==> mem_byte s'.vs_memory z = mem_byte s.vs_memory a
End

Definition reloc_res_def:
  reloc_res k r r' <=>
    case (r, r') of
      (IntRet v s, IntRet v' s') =>
        LIST_REL (reloc_word k) v.iret_values v'.iret_values /\
        reloc_frame k s s'
    | (Halt s, Halt s') => reloc_frame k s s'
    | _ => F
End

Definition reloc_call_def:
  reloc_call k inst s inst' t <=>
    (inst'.inst_opcode = INVOKE ==>
       inst.inst_opcode = INVOKE /\ reloc_frame k s t /\
       ?nm ops ops' args args'.
         decode_invoke inst = SOME (nm,ops) /\
         decode_invoke inst' = SOME (nm,ops') /\
         eval_operands ops s = SOME args /\ eval_operands ops' t = SOME args' /\
         LIST_REL (reloc_word k) args args')
End

(* The occurrences that depart from equality in oc_res or oc_call (K3 is
   FmpPrune's normalisation at 56).  Gas-variant occurrences (RemoveUnused
   28 33 36 45 50 55 57, DFT 59) depart in oc_entry only: with the entry
   chosen per run and per state, the readings left over are equal. *)
Datatype:
  o2_kind = KEq | KDead | KReloc | KNorm
End

Definition o2_kind_at_def:
  o2_kind_at (p : num) =
    if MEM p [9n; 17; 24; 25; 26; 29] then KDead
    else if MEM p [27n; 28; 33; 36; 37; 38] then KReloc
    else if p = 56 then KNorm
    else KEq
End

Definition occ_of_kind_def:
  (occ_of_kind KEq D N oc <=>
     oc.oc_res = (\k. frame_result_rel) /\ oc.oc_corr = (\k. mem_corr) /\
     oc.oc_call = (\k. call_corr)) /\
  (occ_of_kind KDead D N oc <=>
     oc.oc_res = dead_res D /\ oc.oc_call = dead_call D) /\
  (occ_of_kind KReloc D N oc <=>
     oc.oc_res = reloc_res /\ oc.oc_call = reloc_call) /\
  (occ_of_kind KNorm D N oc <=>
     oc.oc_res = (\k r r'. frame_result_rel (exec_result_map N r) (exec_result_map N r')) /\
     oc.oc_corr = (\k. mem_corr) /\
     oc.oc_call = (\k i s i' t. call_corr i (N s) i' (N t)))
End

(* ===== Cuts, the INVOKE hand-off and the walk step ===== *)

(* The cut context of function name at form k, with every other function
   at form j: form m n is function n after the walk's first m passes. *)
Definition cut_ctx_def:
  cut_ctx (C : venom_context) (form : num -> string -> ir_function) name k j =
    C with ctx_functions :=
      MAP (\g. if g.fn_name = name then form k name else form j g.fn_name)
        C.ctx_functions
End

Definition all_at_def:
  all_at (C : venom_context) (form : num -> string -> ir_function) j =
    C with ctx_functions := MAP (\g. form j g.fn_name) C.ctx_functions
End

(* Callees of X correspond to their namesakes in X', under the callee
   occurrence's relations and the entry guard. *)
Definition o2_callee_rel_def:
  o2_callee_rel oc Inv X X' <=>
    ctx_fn_names X' = ctx_fn_names X /\
    !name g g'.
      lookup_function name X.ctx_functions = SOME g /\
      lookup_function name X'.ctx_functions = SOME g' ==>
      o2_run_sim oc Inv X X' g g'
End

(* The hand-off: an output INVOKE step from a state oc_call relates to an
   input one is matched by the input INVOKE step, the callee pair being
   related by occ.  The caller's call relation must put the callee entries
   in occ's entry relation for some k' and map occ's result relation back
   to the caller's state relation; this is the premise each kind pair
   (caller kind, callee kind) discharges once. *)
Definition o2_call_handoff_def:
  o2_call_handoff oc occ Inv X X' <=>
    o2_callee_rel occ Inv X X' ==>
    !k fuel' inst s inst' t t1.
      inst'.inst_opcode = INVOKE /\ oc.oc_call k inst s inst' t /\
      step_inst fuel' X' inst' t = OK t1 ==>
      ?fuel s1. step_inst fuel X inst s = OK s1 /\
                oc.oc_corr k inst s1 inst' t1
End

(* Cut (a,b) for function name: form a against callees at form a, to form
   b against callees at form b.  oc is the cut's composed occurrence. *)
Definition o2_cut_stmt_def:
  o2_cut_stmt oc Inv Arm C form name (a : num) (b : num) <=>
    o2_run_sim oc Inv (cut_ctx C form name a a) (cut_ctx C form name b b)
      (form a name) (form b name) /\
    o2_frame_corr oc Arm Inv (cut_ctx C form name a a)
      (cut_ctx C form name b b) (form a name) (form b name)
End

Definition o2_cuts_def:
  o2_cuts = [(0n,23n); (23,36); (36,37); (37,56); (56,60)]
End

(* The induction step over callee_first, for the family: occ a is cut a's
   composed occurrence and Inv a its invariant.  The hand-off premise is
   per cut, between the caller's occurrence and the callee's, and Inv
   chains across cuts (inv_entry_closed: an entry of form b related to an
   Inv a entry of form a satisfies Inv b). *)
Definition inv_entry_closed_def:
  inv_entry_closed oc InvA InvB XA XB (f : ir_function) f' <=>
    !k s0 t0. fn_entry_state f' t0 /\ o2_entry_ok oc InvA XA f f' k s0 t0 ==>
              fn_entry_inv InvB XB f' t0
End

Definition o2_walk_step_def:
  o2_walk_step occ Inv Arm C form name <=>
    callee_first (ctx_fn_names C) (all_at C form 0).ctx_functions /\
    (!a b. MEM (a,b) o2_cuts ==>
       o2_call_handoff (occ a) (occ a) (Inv a)
         (cut_ctx C form name a a) (cut_ctx C form name b b) /\
       !b'. MEM (b,b') o2_cuts ==>
            inv_entry_closed (occ a) (Inv a) (Inv b)
              (cut_ctx C form name a a) (cut_ctx C form name b b)
              (form a name) (form b name)) /\
    (!g. MEM g (fn_invoke_targets (form 0 name)) ==>
         EVERY (\(a,b). o2_cut_stmt (occ a) (Inv a) Arm C form g a b) o2_cuts) ==>
    EVERY (\(a,b). o2_cut_stmt (occ a) (Inv a) Arm C form name a b) o2_cuts
End

(* ===== The readonly fact, pulled back to form 36 ===== *)

(* fn's invoke parameters as the analysis collects them. *)
Definition rma_params_def:
  rma_params M fn = (collect_param_info M fn).fpi_invoke_params
End

(* The true root: least fixpoint through ASSIGN, ADD, SUB and PHI from the
   i-th invoke parameter.  The analysis's walk gives every parameter on a
   def cycle; this one does not, so passes that break cycles (PhiElim 51)
   keep it syntactically. *)
Inductive param_root:
[~param:]
  (!M fn i. i < LENGTH (rma_params M fn) ==>
            param_root M fn i (EL i (rma_params M fn)))
[~step:]
  (!M fn i inst u v.
     MEM inst (fn_insts fn) /\
     MEM inst.inst_opcode [ASSIGN; ADD; SUB; PHI] /\
     MEM (Var u) inst.inst_operands /\ param_root M fn i u /\
     MEM v inst.inst_outputs ==>
     param_root M fn i v)
End

(* A write site rooted at parameter i: a memory write whose offset is
   rooted there, or an INVOKE passing a rooted value where R does not mark
   the callee position readonly (an unknown callee counts as writing). *)
Definition rooted_site_def:
  rooted_site M (R : (string, bool list) fmap) (C : venom_context) fn i inst <=>
    MEM inst (fn_insts fn) /\
    ((inst.inst_opcode <> INVOKE /\
      ?ops v. mem_write_ops inst = SOME ops /\ ops.iao_ofst = Var v /\
              param_root M fn i v) \/
     (inst.inst_opcode = INVOKE /\
      ?tgt args j v. inst.inst_operands = tgt :: args /\ j < LENGTH args /\
                     EL j args = Var v /\ param_root M fn i v /\
                     ~(?nm. tgt = Label nm /\
                            EXISTS (\g. g.fn_name = nm) C.ctx_functions /\
                            callee_arg_readonly R nm j)))
End

(* The analysis marks every true-root site: a parameter it calls readonly
   has none.  (OWHILE's NONE gives FEMPTY, readonly nowhere.) *)
Definition rma_root_complete_def:
  rma_root_complete (C : venom_context) <=>
    !fn i inst.
      MEM fn C.ctx_functions /\
      rooted_site (icf_fn_meta_of C) (readonly_mem_analyze C) C fn i inst ==>
      ~rma_is_readonly (readonly_mem_analyze C) fn.fn_name i
End

(* A pass keeps rooted sites: a site rooted at i in the input has one
   rooted at i in the output.  M, R and C stay those of the finished
   context. *)
Definition sites_kept_def:
  sites_kept M R C (f : ir_function) f' <=>
    !i inst. rooted_site M R C f i inst ==> ?inst'. rooted_site M R C f' i inst'
End

(* AlgebraicOpt 48 drops a root at "sub x, x" (to 0) and "sub -1, x" (to
   not x).  Both have a rooted subtrahend, which this excludes (the same
   condition affine_pointer_ops states for pointer-derived variables). *)
Definition rooted_sub_ok_def:
  rooted_sub_ok M fn <=>
    !inst a v i.
      MEM inst (fn_insts fn) /\ inst.inst_opcode = SUB /\
      inst.inst_operands = [a; Var v] ==> ~param_root M fn i v
End

(* 45-60, syntactic: each of the sixteen passes keeps rooted sites
   (AlgebraicOpt given rooted_sub_ok of its input), so a parameter readonly
   at form 60 has no rooted site at form 44. *)
Definition pullback_45_60_def:
  pullback_45_60 (C : venom_context) form <=>
    (!g p. MEM g (ctx_fn_names C) /\ 44 <= p /\ p < 60 ==>
       (p = 47 ==> rooted_sub_ok (icf_fn_meta_of (all_at C form 60)) (form p g)) ==>
       sites_kept (icf_fn_meta_of (all_at C form 60))
         (readonly_mem_analyze (all_at C form 60)) (all_at C form 60)
         (form p g) (form (p + 1) g))
End


(* A provenance site at form p: from an Inv entry s0 of form p g in its cut
   context, a reached step at inst changes a byte j that Prov p s0 i j puts
   in parameter i's buffer, and inst is a site rooted at that same i.  The
   byte change is run-level, so a PHI arm on a dead edge (rooted at another
   parameter whose buffer the write cannot reach) gives no site. *)
Definition prov_site_def:
  prov_site Prov Inv (C : venom_context) form (p : num) g i inst <=>
    rooted_site (icf_fn_meta_of (all_at C form 60))
      (readonly_mem_analyze (all_at C form 60)) (all_at C form 60)
      (form p g) i inst /\
    ?s0 s fuel s1 j.
      fn_entry_state (form p g) s0 /\
      fn_entry_inv Inv (cut_ctx C form g p p) (form p g) s0 /\
      Prov p s0 i j /\
      frame_reach (cut_ctx C form g p p) (form p g) s0 inst s /\
      step_inst fuel (cut_ctx C form g p p) inst s = OK s1 /\
      mem_byte s1.vs_memory j <> mem_byte s.vs_memory j
End

(* 44 is the tag's LoadElim; HOL main's store-NOP branch is the same
   condition (every value recorded for the key equals the stored operand,
   INVOKE clears the lattice), and the catch-up (PHI order, join identity,
   untracked roots) leaves that branch alone.  A store it NOPs writes the
   bytes already there, at every reachable state. *)
Definition le_nopped_def:
  le_nopped fn fn' inst <=>
    MEM inst (fn_insts fn) /\ inst.inst_opcode <> NOP /\
    ?inst'. MEM inst' (fn_insts fn') /\ inst'.inst_id = inst.inst_id /\
            inst'.inst_opcode = NOP
End

Definition load_elim_nop_keeps_def:
  load_elim_nop_keeps Inv X fn <=>
    !s0 inst s fuel s1.
      fn_entry_state fn s0 /\ fn_entry_inv Inv X fn s0 /\
      frame_reach X fn s0 inst s /\
      le_nopped fn (load_elim_function fn) inst /\
      step_inst fuel X inst s = OK s1 ==>
      !j. mem_byte s1.vs_memory j = mem_byte s.vs_memory j
End

(* 37-44, one step per position, chaining: a provenance site at form p has
   one at form p+1 (the same parameter i; the entry, Prov p+1 and the byte
   are chosen again, since 37 and 38 relocate).  37 rewrites only ALLOCA to
   a literal ASSIGN; 38 appends the hidden FMP operand behind the user
   ones; SCCP folds only constant JNZ and ASSERT; SimplifyCFG drops only
   unreachable blocks and their PHI arms; MemMerge never merges across a
   variable offset; LoadElim NOPs only stores that change no byte
   (load_elim_nop_keeps).  PDisc p is the pointer discipline at form p
   (at 36: taint_ok forbids tainted offsets, INVOKE arguments and branch
   conditions), a property of the context over every run entry it
   admits. *)
Definition prov_step_def:
  prov_step PDisc Prov Inv (C : venom_context) form (p : num) <=>
    PDisc p (all_at C form p) ==>
    !g i inst. MEM g (ctx_fn_names C) /\ prov_site Prov Inv C form p g i inst ==>
               ?inst'. prov_site Prov Inv C form (p + 1) g i inst'
End

Definition pullback_36_44_def:
  pullback_36_44 PDisc Prov Inv (C : venom_context) form <=>
    !p. 36 <= p /\ p < 44 ==> prov_step PDisc Prov Inv C form p
End

(* At form 36, on O1's pointer invariant: a step that changes a byte of
   the buffer parameter i points to (Prov 36 s0 i j: in that buffer,
   outside the frame's own memory, reachable through no other parameter)
   is a site rooted at i.  For INVOKE steps the callee's own instance of
   ricf_callee_ok is the induction hypothesis. *)
Definition form36_rooted_writes_def:
  form36_rooted_writes PDisc Prov (C : venom_context) form g <=>
    PDisc 36 (all_at C form 36) ==>
    !s0 inst s fuel s1 i j.
      fn_entry_state (form 36 g) s0 /\ Prov 36 s0 i j /\
      frame_reach (cut_ctx C form g 36 36) (form 36 g) s0 inst s /\
      step_inst fuel (cut_ctx C form g 36 36) inst s = OK s1 /\
      mem_byte s1.vs_memory j <> mem_byte s.vs_memory j ==>
      rooted_site (icf_fn_meta_of (all_at C form 60))
        (readonly_mem_analyze (all_at C form 60)) (all_at C form 60)
        (form 36 g) i inst
End

(* Some reachable step of fn's frame changes the value of byte i (an INVOKE
   is one step, so its callees' writes count). *)
Definition frame_changes_def:
  frame_changes X fn s0 (i : num) <=>
    ?inst s s1 fuel.
      frame_reach X fn s0 inst s /\ step_inst fuel X inst s = OK s1 /\
      mem_byte s1.vs_memory i <> mem_byte s.vs_memory i
End

(* The caller-side hypotheses of an INVOKE at a readonly position i into
   the caller allocation (base, sz), with no mutable sibling carrying that
   allocation's provenance (Pv s op (base, sz): op's value at s carries it,
   one-past-the-end and other out-of-range offsets included; instance:
   op_prov of frame_reachable's ghost map).  The counterexamples: "invoke
   @g(%a, %a)" with parameter 0 readonly and 1 mutable, and a mutable
   "%q = add %p, sz" whose callee writes at q - 32. *)
Definition ricf_call_site_def:
  ricf_call_site Obs Pv X (fn : ir_function) s0 inst s nm ops i base sz g sg <=>
    fn_entry_state fn s0 /\ frame_reach X fn s0 inst s /\
    decode_invoke inst = SOME (nm, ops) /\ i < LENGTH ops /\
    rma_is_readonly (readonly_mem_analyze Obs) nm i /\
    (?p id. eval_operand (EL i ops) s = SOME p /\
            FLOOKUP s.vs_allocas id = SOME (base, sz) /\ base = w2n p) /\
    (!m. m < LENGTH ops /\ m <> i /\
         ~rma_is_readonly (readonly_mem_analyze Obs) nm m ==>
         ~Pv s (EL m ops) (base, sz)) /\
    lookup_function nm X.ctx_functions = SOME g /\
    (?args. eval_operands ops s = SOME args /\ setup_callee g args s = SOME sg)
End

(* RICF's premise, stepwise (the forwarded callee reads the caller's bytes
   while it runs): no step of the callee frame changes a byte of the
   allocation passed at a readonly position, from an Inv caller entry. *)
Definition ricf_callee_ok_def:
  ricf_callee_ok Obs Pv Inv X (fn : ir_function) <=>
    !s0 inst s nm ops i base sz g sg j.
      fn_entry_inv Inv X fn s0 /\
      ricf_call_site Obs Pv X fn s0 inst s nm ops i base sz g sg /\
      base <= j /\ j < base + sz ==>
      ~frame_changes X g sg j
End

(* R1's composition, by statement: the caller at 24 against callees at 36.
   Names are kept by every pass and distinct; no pass adds a callee, so
   callee_first at form 0 orders forms 24 and 36 too; a call site at 24
   gives its callee entry Inv at 36 (InvCall) and Prov 36 over the passed
   allocation (EntryProv); AlgebraicOpt's input satisfies rooted_sub_ok. *)
Definition ricf_need_composes_def:
  ricf_need_composes PDisc Prov Pv Inv (C : venom_context) form <=>
    ALL_DISTINCT (ctx_fn_names C) /\
    (!p h. MEM h (ctx_fn_names C) ==> (form p h).fn_name = h) /\
    (!p h. MEM h (ctx_fn_names C) ==>
           set (fn_invoke_targets (form p h)) SUBSET
           set (fn_invoke_targets (form 0 h))) /\
    callee_first (ctx_fn_names C) (all_at C form 0).ctx_functions /\
    (!f s0 inst s nm ops i base sz g sg.
       MEM f (ctx_fn_names C) /\
       fn_entry_inv Inv (cut_ctx C form f 24 36) (form 24 f) s0 /\
       ricf_call_site (all_at C form 60) Pv (cut_ctx C form f 24 36) (form 24 f)
         s0 inst s nm ops i base sz g sg ==>
       fn_entry_inv Inv (cut_ctx C form nm 36 36) (form 36 nm) sg /\
       !j. base <= j /\ j < base + sz ==> Prov 36 sg i j) /\
    (!h. MEM h (ctx_fn_names C) ==>
         rooted_sub_ok (icf_fn_meta_of (all_at C form 60)) (form 47 h)) /\
    rma_root_complete (all_at C form 60) /\
    pullback_45_60 C form /\ pullback_36_44 PDisc Prov Inv C form /\
    (!h. MEM h (ctx_fn_names C) ==> form36_rooted_writes PDisc Prov C form h) /\
    (!p. 36 <= p /\ p <= 44 ==> PDisc p (all_at C form p)) ==>
    !f. MEM f (ctx_fn_names C) ==>
        ricf_callee_ok (all_at C form 60) Pv Inv (cut_ctx C form f 24 36) (form 24 f)
End

(* ===== The gas splice across INVOKE ===== *)

(* A frame's run up to a point depends only on the readings it has used:
   the unread suffix may be swapped.  An exhausted read pops nothing and
   gives 0w, so once the stream is empty the used prefix p may run past
   the entry stream with zeros. *)
Definition gas_suffix_free_def:
  gas_suffix_free X fn <=>
    !s0 inst s. frame_reach X fn s0 inst s ==>
      ?p. (s0.vs_gas_readings = p ++ s.vs_gas_readings \/
           s.vs_gas_readings = [] /\ isPREFIX s0.vs_gas_readings p /\
           EVERY ($= 0w) (DROP (LENGTH s0.vs_gas_readings) p)) /\
          !gs. frame_reach X fn (s0 with vs_gas_readings := p ++ gs) inst
                 (s with vs_gas_readings := gs)
End

(* An output INVOKE step whose callee pair is gas-variant and otherwise
   exact is matched by an input INVOKE step from the same state with the
   callee's chosen readings in place of the caller's unread suffix, when
   the callee entry satisfies Inv for every readings stream. *)
Definition gas_splice_invoke_def:
  gas_splice_invoke oc Inv X X' <=>
    o2_callee_rel oc Inv X X' /\
    (!k f f' s t. oc.oc_entry k f f' s t <=> gas_variant t s) /\
    oc.oc_res = (\k. frame_result_rel) ==>
    !fuel' inst s t t1.
      inst.inst_opcode = INVOKE /\ gas_variant s t /\
      (!nm ops g args sg rs.
         decode_invoke inst = SOME (nm, ops) /\
         lookup_function nm X.ctx_functions = SOME g /\
         eval_operands ops s = SOME args /\
         setup_callee g args (s with vs_gas_readings := rs) = SOME sg ==>
         fn_entry_inv Inv X g sg) /\
      step_inst fuel' X' inst t = OK t1 ==>
      ?rs fuel s1.
        step_inst fuel X inst (s with vs_gas_readings := rs) = OK s1 /\
        s1 = (t1 with vs_gas_readings := s1.vs_gas_readings)
End


(* ===== Trial R1: instances by statement ===== *)

Definition no_inv_def:
  no_inv (X : venom_context) (f : ir_function) (i : instruction)
         (s : venom_state) <=> T
End

Definition exact_occ_def:
  exact_occ pre post =
    <| oc_pre := pre; oc_post := post;
       oc_entry := (\k f f' (s : venom_state) t. s = t);
       oc_res := (\k. frame_result_rel); oc_corr := (\k. mem_corr);
       oc_call := (\k. call_corr) |>
End

Definition gas_occ_def:
  gas_occ pre post =
    exact_occ pre post with oc_entry := (\k f f' s t. gas_variant t s)
End

(* PhiElimination: exact, any context. *)
Definition phi_elim_instance_def:
  phi_elim_instance Arm <=>
    o2_pass_contract
      (exact_occ
         (\fn. wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
               fn_pseudos_prefix fn /\ first_block_no_preds fn /\
               first_block_no_phi fn)
         wf_function)
      no_inv no_inv same_callees Arm
      (\Obs (supply : ir_supply) fn. SOME (phiTransform$transform_function fn, supply))
End

(* RemoveUnused at 45-57: gas-variant entry only (before 37 it also
   deletes dead allocas, a KReloc occurrence). *)
Definition remove_unused_instance_def:
  remove_unused_instance Arm <=>
    o2_pass_contract
      (gas_occ (\fn. wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
                     alloca_pointer_confined fn)
               wf_function)
      no_inv no_inv
      (\Obs X X' fn fn'. same_callees Obs X X' fn fn' /\ venom_wf X)
      Arm (\Obs (supply : ir_supply) fn. SOME (remove_unused_function fn, supply))
End

(* MemMerge inside the 37-56 cut: its memory premise restated on the
   lowered shape, with the decode-abort arm and an explicit no-wrap
   bound. *)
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
      (exact_occ
         (\fn. fn_inst_wf fn /\ wf_function fn /\ wf_ssa fn /\ all_reachable fn)
         (\fn. wf_function fn /\ wf_ssa fn))
      Inv (mm_lowered_need eom Arm) same_callees Arm
      (\Obs (supply : ir_supply) fn. SOME (transform_function_supply supply fn))
End

(* The frame's own bytes: allocated after entry. *)
Definition frame_own_def:
  frame_own (s0 : venom_state) (s : venom_state) i <=>
    s0.vs_alloca_next <= i /\ i < s.vs_alloca_next
End

(* RICF: KDead.  The copy's bytes are dead once the callee returns; the
   INVOKE passes the source in place of the copy.  The callee lemma
   behind dead_call (a callee that reads a readonly position's bytes only
   and writes none sees the same run) is ricf_callee_ok's consumer. *)
Definition ricf_instance_def:
  ricf_instance Arm Pv Inv D <=>
    o2_pass_contract
      (exact_occ
         (\fn. wf_ssa fn /\ ricf_full_alloca_copies fn /\
               ricf_no_derived_mutable_sibling fn /\ ricf_src_alloca fn /\
               ricf_param_order_ok fn)
         wf_ssa
       with <| oc_res := dead_res D; oc_call := dead_call D |>)
      Inv no_inv
      (\Obs X X' fn fn'. same_callees Obs X X' fn fn' /\
                         ricf_callee_ok Obs Pv Inv X fn)
      Arm
      (\Obs (supply : ir_supply) fn.
         SOME (ricf_transform_function (icf_fn_meta_of Obs)
                 Obs.ctx_functions (readonly_mem_analyze Obs) fn, supply))
End

(* FmpPrune, the last step of the 37-56 cut: KNorm, the whole context at
   once, callees matched by the hypothesis o2_callee_rel. *)
Definition fmp_prune_occ_def:
  fmp_prune_occ =
    <| oc_pre := (\fn. canonical_param_prefix fn /\ wf_ssa fn /\
                       fn_pseudos_prefix fn);
       oc_post := (\fn. T);
       oc_entry := (\k f f' s t. fmp_prune_params_rel f f' s t /\
                                 fmp_prune_step_rel f {} s t);
       oc_res := (\k r r'. frame_result_rel (exec_result_map fmp_prune_normalize r)
                                            (exec_result_map fmp_prune_normalize r'));
       oc_corr := (\k. mem_corr);
       oc_call := (\k i s i' t. call_corr i (fmp_prune_normalize s) i'
                                          (fmp_prune_normalize t)) |>
End

Definition fmp_prune_instance_def:
  fmp_prune_instance Arm <=>
    o2_pass_contract fmp_prune_occ no_inv no_inv
      (\Obs X X' fn fn'. o1_fn_shape X fn /\ o2_callee_rel fmp_prune_occ no_inv X X')
      Arm
      (\Obs (supply : ir_supply) fn. OPTION_MAP (\fn'. (fn', supply)) (fmp_prune_function fn))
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

(* ===== Trial 1: the 37->38 hand-off into the FmpLowering stretch ===== *)

(* Positions 38-56 are one callee-first stage.  The caller goes from form
   37 to 38 while each callee has already gone from 37 to 56.  The
   stretch's function relation compares g at form 37 (run in X, every
   function at 37) with g' at a form of the stretch (run in X', the
   caller's callees at 56), in the vocabulary of FmpLowering's stage
   relation: a site map sm from source DALLOCA sites to target addresses,
   entry runner lo, the source run from root vs (frame_reachable, which
   fixes the stack, the provenance and the taint), and the target run from
   vs'.  Callees are non-publishing: O1's stage-37 row (o1_inv D 3, with
   fmp_free_ctx) leaves no RETFMP before FmpLowering. *)

Definition fmp_sig_flag_def:
  fmp_sig_flag (P : fmp_signature -> bool) (fn : ir_function) =
    case fn.fn_fmp_signature of SOME sig => P sig | NONE => F
End

(* The source root for target root vs' and readings gs. *)
Definition fmp_src_root_def:
  fmp_src_root (vs' : venom_state) fmp gs =
    vs' with <| vs_fmp := fmp; vs_initial_fmp := fmp; vs_gas_readings := gs |>
End

(* The roots: O1's stage-37 rows and FmpLowering's stage premises, as
   fmp_stage_ctx states them, with X' the mixed context.  o1_inv holds for
   every readings stream (O1's gas composition gives it so), since the
   source's readings are chosen per run. *)
Definition fmp_stretch_root_def:
  fmp_stretch_root D X X' vs' fmp eom <=>
    dead_wf D /\ o1_ctx_shape X /\ X'.ctx_entry = X.ctx_entry /\
    EVERY (o1_fn_row 3) X.ctx_functions /\
    o1_initial_state_ok vs' /\ vs'.vs_fmp = vs'.vs_initial_fmp /\
    code_layout_valid vs' /\
    (!gs. o1_inv D 3 X (fmp_src_root vs' fmp gs)) /\
    fmp_variant_room (SOME fmp) X' vs' /\
    max_live_eom X = SOME eom /\ max_live_eom X' = SOME eom
End

(* Two call stacks equal but for the readings saved in their frames. *)
Definition stack_gas_variant_def:
  stack_gas_variant stk stk' <=>
    LIST_REL (\f f'. f' = f with cf_state :=
                (f.cf_state with vs_gas_readings := f'.cf_state.vs_gas_readings))
      stk stk'
End

(* The entry of a frame of g: the source state s is reachable from vs at
   g's first instruction ei with stack stk, parameter provenance PG and
   taint tn, having used the readings p, and stays reachable when its
   unread readings are swapped for any gs (the saved frames' readings
   move with them); user arguments are related through sm, the hidden FMP
   argument after them when g' takes one holds the entry runner lo, memory
   and the shared fields agree, the readings are free. *)
Definition fmp_stretch_entry_def:
  fmp_stretch_entry D X vs vs' fmp eom sm lo stk PG G tn p g g' ei s t <=>
    let fmp0 = w2n vs'.vs_initial_fmp in
    let raw0 = w2n fmp in
    let n = LENGTH (fn_user_param_insts g) in
      (vs.vs_gas_readings = p ++ s.vs_gas_readings \/
       s.vs_gas_readings = [] /\ isPREFIX vs.vs_gas_readings p /\
       EVERY ($= 0w) (DROP (LENGTH vs.vs_gas_readings) p)) /\
      (!gs. ?stk_gs. stack_gas_variant stk stk_gs /\
             frame_reachable (vs with vs_gas_readings := p ++ gs) X stk_gs
               PG G tn g ei (s with vs_gas_readings := gs)) /\
      active_inst g ei s /\
      fn_entry_state g s /\ fn_entry_state g' t /\
      w2n t.vs_initial_fmp = fmp0 /\
      (fn_is_context_entry X g ==> lo = fmp0) /\
      n <= LENGTH s.vs_params /\ n <= LENGTH t.vs_params /\
      (!k. k < n ==>
           fmp_value_rel sm (if k < LENGTH PG then EL k PG else NONE) {}
             (EL k s.vs_params) (EL k t.vs_params)) /\
      (fmp_sig_flag (\sig. sig.fms_has_fmp_param) g' ==>
         n < LENGTH t.vs_params /\ EL n t.vs_params = n2w lo) /\
      fmp_sites_ok sm fmp0 raw0 lo s.vs_fmp /\
      fmp_frontier_rel fmp0 raw0 lo s.vs_fmp /\
      ld_memory_agree (fmp_ld_sites sm) eom tn.t_mem s.vs_memory t.vs_memory /\
      ld_shared_agree D s.vs_call_ctx.cc_address tn
        (s with vs_gas_readings := t.vs_gas_readings) t /\
      s.vs_returndata = t.vs_returndata /\
      s.vs_call_ctx = t.vs_call_ctx /\ s.vs_tx_ctx = t.vs_tx_ctx /\
      s.vs_block_ctx = t.vs_block_ctx /\ s.vs_labels = t.vs_labels /\
      s.vs_data_section = t.vs_data_section /\ s.vs_code = t.vs_code /\
      s.vs_prev_hashes = t.vs_prev_hashes
End

(* The result, what the caller's INVOKE consumes: the stretch's one result
   relation (a publishing callee's arm, with returned-pointer provenance,
   goes here when unbounded internal returns arrive).  IntRet: the source
   is at a reachable RET from root vr (the saved frames' readings
   as that root left them), whose taint tn1 the memory and
   shared agreement use; the values are equal, neither side adopts an FMP
   (non-publishing), and the readings left over are equal, so the caller
   continues on one stream.  Halt: FmpLowering's stage observation.
   Abort: the same kind, return data and requests. *)
Definition fmp_stretch_res_def:
  fmp_stretch_res D X vr eom sm stk g r r' <=>
    case (r, r') of
      (IntRet ir se, IntRet jr te) =>
        ?ri stk1 PG1 G1 tn1.
          ri.inst_opcode = RET /\ active_inst g ri se /\
          stack_gas_variant stk stk1 /\
          frame_reachable vr X stk1 PG1 G1 tn1 g ri se /\
          jr.iret_values = ir.iret_values /\
          ir.iret_adopt_fmp = NONE /\ jr.iret_adopt_fmp = NONE /\
          ld_memory_agree (fmp_ld_sites sm) eom tn1.t_mem
            se.vs_memory te.vs_memory /\
          ld_shared_agree D se.vs_call_ctx.cc_address tn1 se te /\
          se.vs_returndata = te.vs_returndata
    | (Halt se, Halt te) => dead_result_rel D r r'
    | (Abort ab se, Abort ab' te) =>
        ab' = ab /\ se.vs_returndata = te.vs_returndata /\
        LIST_REL (request_agree_except D) se.vs_requests te.vs_requests
    | _ => F
End

(* Two frame runs related both ways, the target at the source's fuel and
   the source's fuel chosen backwards: a diverging
   source callee against a returning target one is excluded (neon's
   INVOKE @g; MSTORE [bad; 1w]). *)
Definition runs_rel_def:
  runs_rel R (run : num -> exec_result) (run' : num -> exec_result) <=>
    (!fuel. terminates (run fuel) ==>
       terminates (run' fuel) /\ R (run fuel) (run' fuel)) /\
    (!fuel'. terminates (run' fuel') ==>
       ?fuel. terminates (run fuel) /\ R (run fuel) (run' fuel'))
End

(* The stretch's function relation, for every source root (readings gs).
   The root used the readings p up to the entry; the source's unread
   suffix is re-chosen per run as rs (dead GAS reads the target dropped
   read from it), empty once the target's is, and the result is reachable
   from the root with p ++ rs. *)
Definition fmp_stretch_fn_rel_def:
  fmp_stretch_fn_rel D X X' vs' fmp eom g g' <=>
    !gs sm lo stk PG G tn p ei s t.
      fmp_stretch_root D X X' vs' fmp eom /\
      fmp_stretch_entry D X (fmp_src_root vs' fmp gs) vs' fmp eom
        sm lo stk PG G tn p g g' ei s t ==>
      ?rs. (t.vs_gas_readings = [] ==> rs = []) /\
           runs_rel
             (fmp_stretch_res D X (fmp_src_root vs' fmp (p ++ rs)) eom sm stk g)
             (\fuel. run_blocks fuel X g (s with vs_gas_readings := rs))
             (\fuel. run_blocks fuel X' g' t)
End

(* The stage's induction hypothesis at fn: each callee, at 37 in X, is
   related to its form in X', which does not publish. *)
Definition fmp_stretch_callees_def:
  fmp_stretch_callees D X X' vs' fmp eom fn <=>
    !nm g. MEM nm (fn_invoke_targets fn) /\
           lookup_function nm X.ctx_functions = SOME g ==>
      ?g'. lookup_function nm X'.ctx_functions = SOME g' /\
           ~fmp_sig_flag (\sig. sig.fms_publishes) g' /\
           fmp_stretch_fn_rel D X X' vs' fmp eom g g'
End

(* TRIAL 1, the hand-off: FmpLowering lowers fn at 37 against its callees'
   sealed form-56 signatures (fmp_resolve_invoke reads them), giving fn'
   at 38.  With the callees related, fn and fn' are related by the same
   relation.  FmpLowering read ctx_with_fn X' fn: fn still at 37, callees
   at 56.  Nothing is assumed of fn beyond O1's stage-37 row, which
   fmp_stretch_fn_rel's roots carry. *)
Definition fmp_handoff_def:
  fmp_handoff D X X' vs' fmp eom <=>
    !fn fn' infos runner.
      lookup_function fn.fn_name X.ctx_functions = SOME fn /\
      lookup_function fn.fn_name X'.ctx_functions = SOME fn' /\
      fmp_stage_lowered infos (ctx_with_fn X' fn) runner fn fn' /\
      fmp_stretch_callees D X X' vs' fmp eom fn ==>
      fmp_stretch_fn_rel D X X' vs' fmp eom fn fn'
End

(* ===== Trial 3: RICF restated on the finished callees, split pullback ===== *)

(* PHIs read the map before the block, in parallel, taking only the arm of
   the edge the run came in on, as phis_prov does for provenance. *)
Definition phis_map_def:
  phis_map prev (M0 : (string, 'a) fmap) [] = M0 /\
  phis_map prev M0 (inst::rest) =
    if inst.inst_opcode <> PHI then M0
    else
      let M = phis_map prev M0 rest in
      case (inst.inst_outputs, prev) of
        ([out], SOME lbl) =>
          (case resolve_phi lbl inst.inst_operands of
             SOME (Var u) =>
               (case FLOOKUP M0 u of
                  SOME a => M |+ (out, a)
                | NONE => M \\ out)
           | _ => M \\ out)
      | _ => DRESTRICT M (COMPL (set inst.inst_outputs))
End

Definition entry_map_def:
  entry_map fn s (M : (string, 'a) fmap) =
    case lookup_block s.vs_current_bb fn.fn_blocks of
      SOME bb => phis_map s.vs_prev_bb M bb.bb_instructions
    | NONE => M
End

(* Index provenance: the parameter indices a variable's value is derived
   from on this run.  PARAM [Lit k] seeds {k}; ASSIGN, ADD and SUB take the
   union over their operands. *)
Definition idx_step_def:
  idx_step (Ix : (string, num set) fmap) inst =
    case inst.inst_outputs of
      [out] =>
        if inst.inst_opcode = PARAM then
          (case inst.inst_operands of
             [Lit k] => Ix |+ (out, {w2n k})
           | _ => Ix \\ out)
        else if MEM inst.inst_opcode [ASSIGN; ADD; SUB] then
          let ks = BIGUNION {ks | ?u. MEM (Var u) inst.inst_operands /\
                                      FLOOKUP Ix u = SOME ks} in
            if ks = {} then Ix \\ out else Ix |+ (out, ks)
        else Ix \\ out
    | outs => DRESTRICT Ix (COMPL (set outs))
End

(* Copy origin: the variable an ASSIGN chain (and a PHI's live arm) starts
   from; every other output is its own origin. *)
Definition cp_step_def:
  cp_step (Cp : (string, string) fmap) inst =
    case (inst.inst_opcode, inst.inst_operands, inst.inst_outputs) of
      (ASSIGN, [Var u], [out]) =>
        Cp |+ (out, case FLOOKUP Cp u of SOME r => r | NONE => u)
    | _ => FOLDL (\m v. m |+ (v, v)) Cp inst.inst_outputs
End

(* Load provenance: y |-> (r, w) while y holds the word memory has at w,
   loaded through an address whose copy origin is r.  A step that changes a
   byte of [w, w + 32) drops it; MLOAD sets it; ASSIGN copies it. *)
Definition ld_inval_def:
  ld_inval (L : (string, string # bytes32) fmap) s s' =
    DRESTRICT L
      {y | ?r w. FLOOKUP L y = SOME (r, w) /\
                 !j. w2n w <= j /\ j < w2n w + 32 ==>
                     mem_byte s'.vs_memory j = mem_byte s.vs_memory j}
End

Definition ld_step_def:
  ld_step (Cp : (string, string) fmap) L inst s s' =
    let L1 = ld_inval L s s' in
    case inst.inst_outputs of
      [out] =>
        (case (inst.inst_opcode, inst.inst_operands) of
           (MLOAD, [Var a]) =>
             (case (eval_operand (Var a) s, FLOOKUP Cp a) of
                (SOME w, SOME r) => L1 |+ (out, (r, w))
              | _ => L1 \\ out)
         | (ASSIGN, [Var u]) =>
             (case FLOOKUP L1 u of
                SOME w => L1 |+ (out, w)
              | NONE => L1 \\ out)
         | _ => L1 \\ out)
    | outs => DRESTRICT L1 (COMPL (set outs))
End

(* frame_reach carrying the three maps, from the frame's entry state s0. *)
Inductive frame_track:
[~start:]
  (!ctx fn s0 inst s1.
     enters_block fn s0 s1 /\ active_inst fn inst s1 ==>
     frame_track ctx fn s0 FEMPTY FEMPTY FEMPTY inst s1)
[~next:]
  (!ctx fn s0 Ix Cp L inst inst' s s' fuel.
     frame_track ctx fn s0 Ix Cp L inst s /\
     ~is_terminator inst.inst_opcode /\ step_inst fuel ctx inst s = OK s' /\
     active_inst fn inst' (s' with vs_inst_idx := SUC s.vs_inst_idx) ==>
     frame_track ctx fn s0 (idx_step Ix inst) (cp_step Cp inst)
       (ld_step Cp L inst s s') inst'
       (s' with vs_inst_idx := SUC s.vs_inst_idx))
[~block:]
  (!ctx fn s0 Ix Cp L inst inst' s s' s1 fuel.
     frame_track ctx fn s0 Ix Cp L inst s /\
     is_terminator inst.inst_opcode /\ step_inst fuel ctx inst s = OK s' /\
     ~s'.vs_halted /\ enters_block fn s' s1 /\ active_inst fn inst' s1 ==>
     frame_track ctx fn s0 (entry_map fn s' Ix) (entry_map fn s' Cp)
       (entry_map fn s' (ld_inval L s s')) inst' s1)
End

(* A site of parameter i in a frame of g entered at s0: a reached memory
   write through v, or a reached INVOKE passing v at a position RO does not
   mark readonly, where i is among v's run-level parameter indices.  A
   load-back, MSTORE [Var v; Var y] with y holding the word at v's address
   loaded through an address of v's copy origin, is no site. *)
Definition frame_site_def:
  frame_site (RO : string -> num -> bool) X g s0 i <=>
    ?Ix Cp L inst s v ks.
      frame_track X g s0 Ix Cp L inst s /\
      FLOOKUP Ix v = SOME ks /\ i IN ks /\
      ((?ops. mem_write_ops inst = SOME ops /\ ops.iao_ofst = Var v /\
              ~(?y r w. inst.inst_opcode = MSTORE /\
                        inst.inst_operands = [Var v; Var y] /\
                        FLOOKUP Cp v = SOME r /\
                        eval_operand (Var v) s = SOME w /\
                        FLOOKUP L y = SOME (r, w))) \/
       (?nm args k. inst.inst_opcode = INVOKE /\
                    decode_invoke inst = SOME (nm,args) /\
                    k < LENGTH args /\ EL k args = Var v /\ ~RO nm k))
End

(* Some readonly-marked parameter has a site in a frame reached from vs. *)
Definition ro_violated_def:
  ro_violated RO X vs <=>
    ?g i s0 stk PG G tn inst1 s1.
      MEM g X.ctx_functions /\ RO g.fn_name i /\
      s0.vs_prev_bb = NONE /\ fn_entry_label g = SOME s0.vs_current_bb /\
      enters_block g s0 s1 /\
      frame_reachable vs X stk PG G tn g inst1 s1 /\
      frame_site RO X g s0 i
End

(* readonly_origin_contract's clauses 3 and 4 at run level; clauses 1 and
   2 become index provenance. *)
Definition readonly_origin_run_def:
  readonly_origin_run RO X vs <=> ~ro_violated RO X vs
End

(* TRIAL 3a, RICF's stage theorem restated: the analysis rma is any whose
   readonly marks hold at run level (Python's reads the finished callees,
   form 60); ricf_pass_correct's other premises are kept as they are. *)
Definition ricf_stage_restated_def:
  ricf_stage_restated <=>
    !D lo vs C fn_meta rma.
      o1_ctx_shape C /\ EVERY wf_ssa C.ctx_functions /\
      EVERY ricf_full_alloca_copies C.ctx_functions /\
      EVERY ricf_no_derived_mutable_sibling C.ctx_functions /\
      EVERY ricf_src_alloca C.ctx_functions /\
      EVERY ricf_param_order_ok C.ctx_functions /\
      ptr_discipline lo C vs /\ mem_inv raw_mem_ok C vs /\
      vs.vs_allocas = FEMPTY /\ ~vs.vs_halted /\
      ~ctx_has_dalloca C /\ taint_within D C vs /\ dead_wf D /\
      fn_meta = icf_fn_meta_of C /\
      readonly_origin_run (rma_is_readonly rma) C vs ==>
      ctx_sim D C (ricf_transform_ctx fn_meta rma C) vs vs
End

(* TRIAL 3b, whole-program half, 24 to 37: a violation at form p from a
   root of row p gives one at form p+1 from some root of row p+1, not
   necessarily of the same parameter (RICF 25 and RMCF 28 read RO and may
   change which frames run after the earliest violation). *)
Definition exec_pullback_def:
  exec_pullback (Row : num -> venom_context -> venom_state -> bool) RO C
                form <=>
    !p vs.
      24 <= p /\ p < 37 /\ Row p (all_at C form p) vs /\
      ro_violated RO (all_at C form p) vs ==>
      ?vs1. Row (p + 1) (all_at C form (p + 1)) vs1 /\
            ro_violated RO (all_at C form (p + 1)) vs1
End

(* The stretch's frame context: g at form p, callees at 56. *)
Definition stretch_ctx_def:
  stretch_ctx C form p g = ctx_with_fn (all_at C form 56) (form p g)
End

(* TRIAL 3c, the hand-off at 38: a violation at form 37 gives a frame site
   of g at 38 from an entry FRow 38 admits.  FRow p g is the frame entries
   the stretch relation admits at p (trial 1's fmp_stretch_entry at 38,
   trial 2's middle relation after). *)
Definition exec_seam_38_def:
  exec_seam_38 Row (FRow : num -> string -> venom_state -> bool) RO C
               form <=>
    !vs.
      Row 37 (all_at C form 37) vs /\ ro_violated RO (all_at C form 37) vs ==>
      ?g i s0. MEM g (ctx_fn_names C) /\ RO g i /\ FRow 38 g s0 /\
               frame_site RO (stretch_ctx C form 38 g) (form 38 g) s0 i
End

(* TRIAL 3d, frame half, 38 to 44: no pass here reads RO. *)
Definition frame_pullback_def:
  frame_pullback FRow RO C form <=>
    !p g i s0.
      38 <= p /\ p < 44 /\ MEM g (ctx_fn_names C) /\ RO g i /\
      FRow p g s0 /\
      frame_site RO (stretch_ctx C form p g) (form p g) s0 i ==>
      ?t0. FRow (p + 1) g t0 /\
           frame_site RO (stretch_ctx C form (p + 1) g) (form (p + 1) g) t0 i
End

(* TRIAL 3e, the seam at 44: a frame site is a syntactic rooted site for
   the finished context's analysis (index provenance gives param_root
   under ricf_param_order_ok). *)
Definition frame_to_rooted_44_def:
  frame_to_rooted_44 FRow RO C form <=>
    !g i s0.
      MEM g (ctx_fn_names C) /\ FRow 44 g s0 /\
      frame_site RO (stretch_ctx C form 44 g) (form 44 g) s0 i ==>
      ?inst. rooted_site (icf_fn_meta_of (all_at C form 60))
               (readonly_mem_analyze (all_at C form 60)) (all_at C form 60)
               (form 44 g) i inst
End

(* TRIAL 3f, the composition: the restated theorem's premise holds at form
   24 from every root of row 24. *)
Definition ricf_premise_composes_def:
  ricf_premise_composes Row FRow C form <=>
    let C60 = all_at C form 60 in
    let RO = rma_is_readonly (readonly_mem_analyze C60) in
      (!p g. MEM g (ctx_fn_names C) ==> (form p g).fn_name = g) /\
      (!g. MEM g (ctx_fn_names C) ==>
           rooted_sub_ok (icf_fn_meta_of C60) (form 47 g)) /\
      rma_root_complete C60 /\ pullback_45_60 C form /\
      exec_pullback Row RO C form /\ exec_seam_38 Row FRow RO C form /\
      frame_pullback FRow RO C form /\ frame_to_rooted_44 FRow RO C form ==>
      !vs. Row 24 (all_at C form 24) vs ==>
           readonly_origin_run RO (all_at C form 24) vs
End

(* ===== Trial 2: the composition 0 -> 37 -> 56 -> 60 ===== *)

(* O1's run state, with the calldata length in a word (S1 gives it). *)
Definition o2_run_state_ok_def:
  o2_run_state_ok vo <=>
    o1_run_state_ok vo /\ LENGTH vo.vs_call_ctx.cc_calldata < dimword (:256)
End

(* One stage in O1's gas form (o1_stage_contract_gas: D outside, the input
   chosen before its invariant) with its revert payload. *)
Definition o2_stage_step_def:
  o2_stage_step D Inv fo f (a : num) (b : num) C C' <=>
    !vo. o2_run_state_ok vo ==>
      ?vi. fmp_variant fo vi vo /\
        (Inv a C vi /\ fmp_variant_room fo C' vo ==>
         ctx_sim_fuel f D C C' vi vo /\ Inv b C' vo /\
         (!fuel s. run_context fuel C vi = Abort Revert_abort s ==>
            ?t. run_context (f fuel) C' vo = Abort Revert_abort t /\
                t.vs_returndata = s.vs_returndata))
End

(* The walk's stage steps: 0-36 one position each, the stretch 37 -> 56 as
   one step, then 56-59. *)
Definition o2_walk_steps_def:
  o2_walk_steps = GENLIST I 37 ++ [37; 56; 57; 58; 59]
End

Definition o2_step_end_def:
  o2_step_end (k : num) = if k = 37 then 56 else SUC k
End

Definition o2_fuel_def:
  o2_fuel (Fu : num -> num -> num) = FOLDL (\f k. Fu k o f) I o2_walk_steps
End

(* TRIAL 2a, the composition, by statement shape over the stage steps: the
   stretch is the one step with FmpLowering's variant.  Before
   ConcretizeMemLoc 37 there is no layout end; from 37 on the ends agree,
   so room at 60 is room at every stage. *)
Definition o2_walk_compose_def:
  o2_walk_compose D Inv Fu (stage : num -> venom_context) fmp <=>
    dead_wf D /\
    (!k. MEM k o2_walk_steps /\ k <> 37 ==>
         o2_stage_step D Inv NONE (Fu k) k (SUC k) (stage k) (stage (SUC k))) /\
    o2_stage_step D Inv (SOME fmp) (Fu 37) 37 56 (stage 37) (stage 56) /\
    (!k. k < 36 ==> max_live_eom (stage (SUC k)) = NONE) /\
    (!k. MEM k o2_walk_steps /\ 36 <= k ==>
         max_live_eom (stage (o2_step_end k)) = max_live_eom (stage 60)) ==>
    !vo. o2_run_state_ok vo ==>
      ?vi. raw_variant fmp vi vo /\
        (Inv 0 (stage 0) vi /\ fmp_variant_room (SOME fmp) (stage 60) vo ==>
         ctx_sim_fuel (o2_fuel Fu) D (stage 0) (stage 60) vi vo /\
         Inv 60 (stage 60) vo /\
         (!fuel s. run_context fuel (stage 0) vi = Abort Revert_abort s ==>
            ?t. run_context (o2_fuel Fu fuel) (stage 60) vo =
                  Abort Revert_abort t /\
                t.vs_returndata = s.vs_returndata))
End

(* The middle relation's frame equality: memory byte for byte, and the
   rest of the frame state exactly but for the parameters and return
   token (FmpPrune's normal form; entries compare those separately). *)
Definition mid_frame_eq_def:
  mid_frame_eq s t <=>
    (!j. mem_byte t.vs_memory j = mem_byte s.vs_memory j) /\
    execution_frame (fmp_prune_normalize (t with vs_memory := s.vs_memory)) =
      execution_frame (fmp_prune_normalize s)
End

(* Results of the middle passes and FmpPrune: exact IntRet, equal frames;
   aborts by kind, returndata and requests (AssertCombiner 49 moves an abort
   only past effect-free instructions). *)
Definition mid_res_def:
  mid_res r r' <=>
    case (r, r') of
      (IntRet ir s, IntRet ir' s') => ir' = ir /\ mid_frame_eq s s'
    | (Halt s, Halt s') => mid_frame_eq s s'
    | (Abort a s, Abort a' s') =>
        a' = a /\ s'.vs_returndata = s.vs_returndata /\
        s'.vs_requests = s.vs_requests
    | _ => F
End

(* The stretch's memory row at one instruction: the lowered row, and no
   literal range of nonzero length reaching eom outside a revert
   forwarding (MemMerge 43 merges touching literal ranges with no bound). *)
Definition lowered_lit_ok_def:
  lowered_lit_ok eom (ctx : venom_context) fn inst s <=>
    lowered_mem_fact eom ctx fn inst s /\
    (~in_revert_forward fn s ==>
     !ops off len.
       (mem_write_ops inst = SOME ops \/ mem_read_ops inst = SOME ops) /\
       ops.iao_ofst = Lit off /\ ops.iao_size = SOME (Lit len) /\ len <> 0w ==>
       w2n off + w2n len <= eom)
End

(* What a frame entry of the stretch gives the middle passes: a non-static
   call (o1_run_state_ok's), bound value labels (AssertCombiner 49),
   calldata and eom in a word (MemMerge 43), and the memory row along the
   frame's own steps. *)
Definition frame_entry_ok_def:
  frame_entry_ok eom X g s <=>
    ~s.vs_call_ctx.cc_static /\ ctx_labels_bound X s.vs_labels /\
    LENGTH s.vs_call_ctx.cc_calldata < dimword (:256) /\ eom < dimword (:256) /\
    !fuel. EVERY (\((p,d,id),f,i,t). p = [] ==> lowered_lit_ok eom X f i t)
             (dftGasFromListTraceDefs$trace_function fuel X g s)
End

(* The middle relation: two-way at the frame's exit, for every guarded
   entry pair with equal parameters and return token; the source's
   readings gs are chosen per run (RemoveUnused 45, 50, 55 drop dead GAS
   reads), empty once the target's are. *)
Definition mid_fn_rel_def:
  mid_fn_rel eom X X' g g' <=>
    !s t. fn_entry_state g s /\ fn_entry_state g' t /\
          (!gs. frame_entry_ok eom X g (s with vs_gas_readings := gs)) /\
          s.vs_params = t.vs_params /\
          s.vs_return_pc_token = t.vs_return_pc_token /\
          mid_frame_eq (s with vs_gas_readings := t.vs_gas_readings) t ==>
      ?gs. (t.vs_gas_readings = [] ==> gs = []) /\
           runs_rel mid_res
             (\fuel. run_blocks fuel X g (s with vs_gas_readings := gs))
             (\fuel. run_blocks fuel X' g' t)
End

(* FmpPrune 56: the entries' parameters and return token are related by
   fmp_prune_params_rel instead. *)
Definition prune_fn_rel_def:
  prune_fn_rel eom X X' g g' <=>
    !s t. fn_entry_state g s /\ fn_entry_state g' t /\
          (!gs. frame_entry_ok eom X g (s with vs_gas_readings := gs)) /\
          fmp_prune_params_rel g g' s t /\
          mid_frame_eq (s with vs_gas_readings := t.vs_gas_readings) t ==>
      ?gs. (t.vs_gas_readings = [] ==> gs = []) /\
           runs_rel mid_res
             (\fuel. run_blocks fuel X g (s with vs_gas_readings := gs))
             (\fuel. run_blocks fuel X' g' t)
End

(* TRIAL 2b, each middle position p (39-55, form p-1 -> p) proves the
   middle relation for every g, in its stretch context; instances at 40
   (PhiElim), 43 (MemMerge), 44 (LoadElim) and 45 (RemoveUnused) are this
   at p = 40, 43, 44, 45. *)
Definition mid_position_def:
  mid_position C form eom (p : num) <=>
    !g. MEM g (ctx_fn_names C) ==>
        mid_fn_rel eom (stretch_ctx C form (p - 1) g) (stretch_ctx C form p g)
          (form (p - 1) g) (form p g)
End

(* TRIAL 2c, the stretch's stage from its parts, by callee-first
   induction: every g's form 37 is related to its form 56 by
   fmp_stretch_fn_rel, from the hand-off at 38 (trial 1), the middle
   positions and FmpPrune.  The frame guard and the memory row LowRow are
   established at 38 inside the induction (callees done), then kept per
   position; the relations say nothing inside a diverging callee, so the
   row is carried by its own preservation.  Every pass in the stretch
   keeps the fuel. *)
Definition stretch_stage_from_parts_def:
  stretch_stage_from_parts D Inv
      (LowRow : num -> venom_state -> venom_context -> ir_function -> bool)
      C form fmp eom <=>
    let X = all_at C form 37 in
    let X56 = all_at C form 56 in
    let ns = ctx_fn_names C in
    let hasf = fmp_sig_flag (\sig. sig.fms_has_fmp_param) in
      ALL_DISTINCT ns /\
      (!p g. MEM g ns ==> (form p g).fn_name = g) /\
      (!p. 37 <= p /\ p <= 56 ==> callee_first ns (MAP (form p) ns)) /\
      (!g. MEM g ns ==> ~fmp_sig_flag (\sig. sig.fms_publishes) (form 56 g)) /\
      (!vi vo. o2_run_state_ok vo /\ Inv 37 X vi /\ raw_variant fmp vi vo /\
               fmp_variant_room (SOME fmp) X56 vo ==>
               fmp_stretch_root D X X56 vo fmp eom) /\
      (!g. MEM g ns ==>
           ?infos runner. fmp_stage_lowered infos (stretch_ctx C form 37 g)
                            runner (form 37 g) (form 38 g)) /\
      (!g vs'. MEM g ns ==>
         fmp_handoff D X (stretch_ctx C form 38 g) vs' fmp eom) /\
      (!p. 39 <= p /\ p <= 55 ==> mid_position C form eom p) /\
      (!g. MEM g ns ==>
           prune_fn_rel eom (stretch_ctx C form 55 g) X56
             (form 55 g) (form 56 g)) /\
      (!p g. 38 <= p /\ p <= 56 /\ MEM g ns ==>
         fn_entry_label (form p g) = fn_entry_label (form 38 g) /\
         LENGTH (fn_user_param_insts (form p g)) =
           LENGTH (fn_user_param_insts (form 37 g)) /\
         (IS_SOME (fn_hidden_fmp_param (form p g)) <=> hasf (form p g)) /\
         max_live_eom (stretch_ctx C form p g) = SOME eom) /\
      (!p g. 38 <= p /\ p <= 55 /\ MEM g ns ==>
         (hasf (form p g) <=> hasf (form 38 g))) /\
      (!g. MEM g ns /\ hasf (form 56 g) ==> hasf (form 55 g)) /\
      (!g vo gs0 sm lo stk PG G tn q ei s t.
         MEM g ns /\ o2_run_state_ok vo /\
         fmp_stretch_root D X (stretch_ctx C form 38 g) vo fmp eom /\
         fmp_stretch_callees D X (stretch_ctx C form 38 g) vo fmp eom
           (form 37 g) /\
         fmp_stretch_entry D X (fmp_src_root vo fmp gs0) vo fmp eom
           sm lo stk PG G tn q (form 37 g) (form 38 g) ei s t ==>
         !gs. frame_entry_ok eom (stretch_ctx C form 38 g) (form 38 g)
                (t with vs_gas_readings := gs)) /\
      (!p g s. 39 <= p /\ p <= 55 /\ MEM g ns /\
         fn_entry_state (form (p - 1) g) s /\
         (!gs. frame_entry_ok eom (stretch_ctx C form (p - 1) g)
                 (form (p - 1) g) (s with vs_gas_readings := gs)) ==>
         !gs. frame_entry_ok eom (stretch_ctx C form p g) (form p g)
                (s with vs_gas_readings := gs)) /\
      (!g vo. MEM g ns /\ o2_run_state_ok vo /\
         fmp_stretch_root D X (stretch_ctx C form 38 g) vo fmp eom /\
         fmp_stretch_callees D X (stretch_ctx C form 38 g) vo fmp eom
           (form 37 g) /\
         (!c. MEM c ns /\ list_precedes c g ns ==>
              LowRow 56 vo (stretch_ctx C form 56 c) (form 56 c)) ==>
         LowRow 38 vo (stretch_ctx C form 38 g) (form 38 g)) /\
      (!p g vo. 38 <= p /\ p < 56 /\ MEM g ns /\
         LowRow p vo (stretch_ctx C form p g) (form p g) ==>
         LowRow (SUC p) vo (stretch_ctx C form (SUC p) g) (form (SUC p) g)) /\
      (!vi vo. o2_run_state_ok vo /\ Inv 37 X vi /\ raw_variant fmp vi vo /\
         fmp_variant_room (SOME fmp) X56 vo /\
         (!g. MEM g ns ==> LowRow 56 vo (stretch_ctx C form 56 g) (form 56 g)) ==>
         Inv 56 X56 vo) ==>
      o2_stage_step D Inv (SOME fmp) I 37 56 X X56
End

(* ===== Trial 4: controls ===== *)

(* TRIAL 4a, PhiElim at 40 and 51, both inside the stretch at the tag: the
   middle relation follows from phi_elim_pass_correct (exact, same fuel,
   any context, from a frame entry) and g's middle relation with itself
   across the two stretch contexts, which differ only at g. *)
Definition phi_control_def:
  phi_control C form eom (p : num) <=>
    (!g. MEM g (ctx_fn_names C) ==>
       let f0 = form (p - 1) g in
         form p g = phiTransform$transform_function f0 /\
         wf_function f0 /\ fn_inst_wf f0 /\ wf_ssa f0 /\
         fn_pseudos_prefix f0 /\ first_block_no_preds f0 /\
         first_block_no_phi f0 /\
         fn_entry_label (form p g) = fn_entry_label f0 /\
         mid_fn_rel eom (stretch_ctx C form (p - 1) g)
           (stretch_ctx C form p g) f0 f0) ==>
    mid_position C form eom p
End

(* The stage step as O1's walk composes it (gas_stages_compose_revert_
   payload_all_dead's premise): the input is chosen before D. *)
Definition o2_stage_step_all_dead_def:
  o2_stage_step_all_dead Inv fo f (a : num) (b : num) C C' <=>
    !vo. o2_run_state_ok vo ==>
      ?vi. fmp_variant fo vi vo /\
        !D. dead_wf D ==> Inv D a C vi /\ fmp_variant_room fo C' vo ==>
          ctx_sim_fuel f D C C' vi vo /\ Inv D b C' vo /\
          (!fuel s. run_context fuel C vi = Abort Revert_abort s ==>
             ?t. run_context (f fuel) C' vo = Abort Revert_abort t /\
                 t.vs_returndata = s.vs_returndata)
End

(* TRIAL 4b, DFT at 59 (walk step 58), outside the stretch: O1's DFT stage
   at schedule index 7 applies to O2's stages 58 and 59 as it stands.  The
   walk tail after DFT is [CFGNormalization] at both levels, so O1's view
   o1_walk_view rpolicy 7 is O2's; O2's form 58 owes O1's rows 7 and 8 and
   o1_ctx_shape.  O1's walk proves its step from exactly these premises. *)
Definition dft_control_def:
  dft_control rpolicy C form <=>
    let S58 = all_at C form 58 in
    let S59 = all_at C form 59 in
      ctx_pass_stage rpolicy (EL 7 o1_fn_passes) (o1_walk_view rpolicy 7)
        S58 S59 /\
      o1_pre 7 S58 S59 /\ o1_ctx_shape S58 ==>
      o2_stage_step_all_dead (\D k. o1_inv D (k - 51)) NONE I 58 59 S58 S59
End
