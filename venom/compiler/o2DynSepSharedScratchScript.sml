Theory o2DynSepSharedScratch
Ancestors
  o2DynSepTransport o2DynRootsDefs o2LateRow o2PtrRow decodeAbortDefs
  loadElimDefs pointerConfinedDefs o1PassLift codegenRel contextCodegenRel venomExecSemantics
  venomInst venomState finite_map list assignElimExec

(* Scratch, statements only: the shared pieces S1-S4 of rows 39-52 and the
   supplier of row 43. *)

(* ===== S1: SimplifyCFG's local visit map, exported for every row ===== *)

Overload dyn_visit_map = ``\us ws St m.
  dyn_visit_sim $= St m us ws /\
  (!j. j < LENGTH ws /\ ~St j /\ visit_stutter_ok (EL (m j) us) ==>
    visit_stutter_ok (EL j ws)) /\
  (!k j. j < LENGTH ws /\ ~St j /\ k < m j /\ k < LENGTH us /\
    ~(case EL k us of (e,f,i,s) => dyn_alloc_site i s = NONE) ==>
    ?h. h < LENGTH ws /\ ~St h /\ m h = k)``

Theorem dyn_visit_map_append:
  dyn_visit_map us xs St1 m /\ dyn_visit_map vs ys St2 n /\
  xs <> [] /\ ~St1 (LENGTH xs - 1) /\
  EVERY (\w. (!R. (visit_step R w).re_vars = R.re_vars) /\
    (case w of (e,fn,i,z) => dyn_alloc_site i z = NONE))
    (DROP (SUC (m (LENGTH xs - 1))) us) ==>
  dyn_visit_map (us ++ vs) (xs ++ ys)
    (\j. if j < LENGTH xs then St1 j else St2 (j - LENGTH xs))
    (\j. if j < LENGTH xs then m j else LENGTH us + n (j - LENGTH xs))
Proof
  cheat
QED

Theorem dyn_visit_map_source_append:
  dyn_visit_map us xs St m ==> dyn_visit_map (us ++ vs) xs St m
Proof
  cheat
QED

Theorem dyn_visit_map_single_skip:
  (!j. j < LENGTH xs ==>
    (if j < cut then j else SUC j) < LENGTH us /\
    visit_pair_ok $= (EL j xs) (EL (if j < cut then j else SUC j) us) /\
    (visit_stutter_ok (EL (if j < cut then j else SUC j) us) ==>
     visit_stutter_ok (EL j xs)) /\
    visit_gap_ok $= [] (EL j xs) (if j = cut then [EL cut us] else [])
      (EL (if j < cut then j else SUC j) us)) /\
  (cut < LENGTH xs ==> case EL cut us of (e,f,i,s) => dyn_alloc_site i s = NONE) ==>
  dyn_visit_map us xs (K F) (\j. if j < cut then j else SUC j)
Proof
  cheat
QED

Theorem dyn_visit_run_fold:
  (!n k d d' s t. 2 * SUC n <= k /\ A s t ==>
    ?us xs vs St m.
      frame_visits p (trace_blocks p d k C f s) = us ++ vs /\
      dyn_visit_map us xs St m /\
      (frame_visits p (trace_blocks p d' (SUC n) C g t) = xs \/
       ?k' ds u v.
         2 * n <= k' /\ A u v /\
         vs = frame_visits p (trace_blocks p ds k' C f u) /\
         frame_visits p (trace_blocks p d' (SUC n) C g t) =
           xs ++ frame_visits p (trace_blocks p (SUC d') n C g v) /\
         xs <> [] /\ ~St (LENGTH xs - 1) /\
         EVERY (\w. (!R. (visit_step R w).re_vars = R.re_vars) /\
           (case w of (e,fn,i,z) => dyn_alloc_site i z = NONE))
           (DROP (SUC (m (LENGTH xs - 1))) us))) ==>
  !n k d d' s t. 2 * n <= k /\ A s t ==>
    ?St m. dyn_visit_map (frame_visits p (trace_blocks p d k C f s))
      (frame_visits p (trace_blocks p d' n C g t)) St m
Proof
  cheat
QED

(* ===== S2: a one-for-one rewrite of related instructions ===== *)

(* What a rewritten instruction keeps of its source instruction, at the
   two states of one visit pair. *)
Overload dyn_rewrite_visit_ok = ``\((e',f',i',t):list_visit) ((e,f,i,s):list_visit).
  dyn_alloc_site i' t = dyn_alloc_site i s /\
  (IS_SOME (dyn_alloc_site i s) ==>
     i'.inst_id = i.inst_id /\ i'.inst_outputs = i.inst_outputs) /\
  (dyn_alloc_site i s = NONE ==>
     i'.inst_outputs = i.inst_outputs /\
     !E : string |-> num # num. gen_derived_root E i' = gen_derived_root E i) /\
  mem_write_ops i' = mem_write_ops i /\ mem_read_ops i' = mem_read_ops i /\
  source_memory_write_ranges i' t = source_memory_write_ranges i s /\
  source_memory_read_ranges i' t = source_memory_read_ranges i s /\
  (decode_read_at f i s ==> decode_read_at f' i' t) /\
  (in_revert_forward f s ==> in_revert_forward f' t) /\
  t.vs_current_bb = s.vs_current_bb /\ t.vs_prev_bb = s.vs_prev_bb /\
  t.vs_inst_idx = s.vs_inst_idx /\
  ?bb tb. lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
    lookup_block s.vs_current_bb f'.fn_blocks = SOME tb /\
    phi_prefix_length tb.bb_instructions = phi_prefix_length bb.bb_instructions /\
    TAKE (phi_prefix_length bb.bb_instructions) tb.bb_instructions =
      TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions``

Theorem dyn_rewrite_visit_pair:
  dyn_rewrite_visit_ok w v ==> visit_pair_ok $= w v
Proof
  cheat
QED

Theorem dyn_rewrite_visit_gap:
  dyn_rewrite_visit_ok w v ==> visit_gap_ok $= [] w [] v
Proof
  cheat
QED

Theorem dyn_rewrite_visit_sim:
  LIST_REL dyn_rewrite_visit_ok ws vs ==> dyn_visit_sim $= (K F) I vs ws
Proof
  cheat
QED

(* ===== S3: relations other than $= ===== *)

Overload dyn_op_rel = ``\V op' op.
  (op' = op /\ !x. op <> Var x) \/ ?v u. op' = Var v /\ op = Var u /\ V v u``

Theorem dyn_derived_root_corr:
  env_corr V G E' E /\ i'.inst_opcode = i.inst_opcode /\
  LIST_REL (dyn_op_rel V) i'.inst_operands i.inst_operands ==>
  gen_derived_root E i = OPTION_MAP G (gen_derived_root E' i')
Proof
  cheat
QED

Theorem dyn_set_prov_corr:
  env_corr V G E' E /\ LENGTH outs' = LENGTH outs /\
  (!v u. V v u ==> (MEM v outs' <=> MEM u outs)) /\ r = OPTION_MAP G r' ==>
  env_corr V G (set_prov E' outs' r') (set_prov E outs r)
Proof
  cheat
QED

(* A source-only visit whose outputs have no partner keeps the relation. *)
Theorem dyn_source_only_corr:
  env_corr V G E' E /\ (!v u. V v u ==> ~MEM u outs) ==>
  env_corr V G E' (set_prov E outs r)
Proof
  cheat
QED

(* The kept-variable relation (RemoveUnused): removed outputs are free. *)
Overload dyn_kept = ``\kept v u. v = u /\ u IN kept``

Theorem dyn_kept_visit_pair:
  dyn_alloc_site i t = dyn_alloc_site i s /\
  set i.inst_outputs SUBSET kept /\
  (!x. MEM (Var x) i.inst_operands ==> x IN kept) /\
  source_memory_write_ranges i t = source_memory_write_ranges i s /\
  source_memory_read_ranges i t = source_memory_read_ranges i s /\
  (decode_read_at f i s ==> decode_read_at f' i t) /\
  (in_revert_forward f s ==> in_revert_forward f' t) ==>
  visit_pair_ok (dyn_kept kept) (e',f',i,t) (e,f,i,s)
Proof
  cheat
QED

(* Copy elimination (AssignElim) under dyn_kept: a fixed substitution
   relation fails env_corr where the target variable is defined before the
   eliminated source copy, so the eliminated variable is free and the
   source run supplies that it carries the root of what it copied.  The
   frame's run starts at the function's entry (fn_entry_state, as
   trace_function and setup_callee start it), where ssa_weak's paths start.
   wf_function makes the run's block the one whose definitions ssa_weak
   counts (distinct labels), its exit the last instruction's successors
   that ssa_weak's paths follow (well-formed blocks), and each use a
   single position in its block (distinct instruction ids). *)
Theorem dyn_copy_root_agree:
  wf_function f /\ ssa_weak f /\ fn_entry_state f s0 /\
  MEM c (fn_insts f) /\ c.inst_opcode = ASSIGN /\
  c.inst_operands = [Var y] /\ c.inst_outputs = [x] /\
  k < LENGTH vs /\ EL k vs = (e,f,i,s) /\ MEM (Var x) i.inst_operands /\
  vs = frame_visits p (trace_blocks p d n C f s0) ==>
  FLOOKUP (roots_at vs k).re_vars x = FLOOKUP (roots_at vs k).re_vars y
Proof
  cheat
QED

(* ===== Row 51: AssignElimination's consumer ===== *)

(* What the walk takes from position 51: AssignElimination keeps the
   dynamic separation guard of the frame run, in the form
   dyn_sep_guard_transport concludes.  The input row at 51 has wf_ssa;
   ssa_weak follows from it by wf_ssa_ssa_weak. *)
Theorem ae_dyn_sep_guard:
  fn_pass_step rpolicy (CFP_Simple VP_AssignElimination) observed sp f out /\
  out.fpo_function = f' /\
  o1_fn_shape_at ShapeO2 X f /\ wf_ssa f /\ fn_entry_state f s /\
  ctx_agree R X X' /\ fn_calls_within R f /\ fn_calls_within R f' /\
  dyn_sep_guard X f s ==>
  dyn_sep_guard X' f' s
Proof
  cheat
QED

(* Row 51's visit pairs.  The landed AssignElimination proof already has
   the state relation (state_equiv off the copied variables) and the
   position map (the target cursor counts retained instructions), in
   assign_elim_exec_suffix; value agreement is
   assign_elim_frame_subst_operand with eval_operand_equiv.  What it does
   not have, stated here: decode windows and revert forwardings at the
   shifted positions, and the pair at those positions. *)

Theorem ae_decode_read_shift:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ fn_entry_state f s0 /\
  f' = assign_elim_function f /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  lookup_block s.vs_current_bb f'.fn_blocks = SOME tb /\
  t.vs_current_bb = s.vs_current_bb /\
  DROP t.vs_inst_idx tb.bb_instructions =
    FLAT (MAP (assign_elim_inst (phi_used_vars f) (assign_elim_copies f))
      (DROP s.vs_inst_idx bb.bb_instructions)) /\
  get_instruction bb s.vs_inst_idx = SOME i /\ frame_reach C f s0 i s /\
  get_instruction tb t.vs_inst_idx = SOME i' /\
  state_equiv (FDOM (assign_elim_copy f)) s (t with vs_inst_idx := s.vs_inst_idx) /\
  decode_read_at f i s ==>
  decode_read_at f' i' t
Proof
  cheat
QED

(* Statement only: nothing reads toward a run at a revert-forward visit. *)
Theorem ae_revert_forward_shift:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\
  f' = assign_elim_function f /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  lookup_block s.vs_current_bb f'.fn_blocks = SOME tb /\
  t.vs_current_bb = s.vs_current_bb /\
  DROP t.vs_inst_idx tb.bb_instructions =
    FLAT (MAP (assign_elim_inst (phi_used_vars f) (assign_elim_copies f))
      (DROP s.vs_inst_idx bb.bb_instructions)) /\
  get_instruction bb s.vs_inst_idx = SOME i /\
  ~is_forwardable_assign (phi_used_vars f) i /\
  in_revert_forward f s ==>
  in_revert_forward f' t
Proof
  cheat
QED

(* The pair at shifted positions, S2's analogue, at V = dyn_kept of the
   target's variables; the copy-root facts at the source visit's roots R
   are hypotheses (variable chain ends, and literal or label ends). *)
Theorem ae_visit_pair_shift:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ fn_entry_state f s0 /\
  f' = assign_elim_function f /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  lookup_block s.vs_current_bb f'.fn_blocks = SOME tb /\
  t.vs_current_bb = s.vs_current_bb /\ t.vs_prev_bb = s.vs_prev_bb /\
  DROP t.vs_inst_idx tb.bb_instructions =
    FLAT (MAP (assign_elim_inst (phi_used_vars f) (assign_elim_copies f))
      (DROP s.vs_inst_idx bb.bb_instructions)) /\
  get_instruction bb s.vs_inst_idx = SOME i /\
  get_instruction tb t.vs_inst_idx = SOME i' /\
  ~is_forwardable_assign (phi_used_vars f) i /\ frame_reach C f s0 i s /\
  state_equiv (FDOM (assign_elim_copy f)) s (t with vs_inst_idx := s.vs_inst_idx) /\
  (!x y. MEM (Var x) i.inst_operands /\
         FLOOKUP (assign_elim_copies f) x = SOME (Var y) ==>
         FLOOKUP R.re_vars x = FLOOKUP R.re_vars y) /\
  (!x c. MEM (Var x) i.inst_operands /\
         FLOOKUP (assign_elim_copies f) x = SOME c /\ (!y. c <> Var y) ==>
         FLOOKUP R.re_vars x = NONE) ==>
  visit_pair_roots_ok (dyn_kept (set (fn_ir_vars f'))) R' R
    (e',f',i',t) (e,f,i,s)
Proof
  cheat
QED

(* ===== S1 generic in the variable relation, over the weak simulation ===== *)

Overload dyn_visit_map_V = ``\V R0' R0 us ws St m.
  dyn_visit_sim_roots V R0' R0 St m us ws /\
  (!j. j < LENGTH ws /\ ~St j /\ visit_stutter_ok (EL (m j) us) ==>
    visit_stutter_ok (EL j ws)) /\
  (!k j. j < LENGTH ws /\ ~St j /\ k < m j /\ k < LENGTH us /\
    ~(case EL k us of (e,f,i,s) => dyn_alloc_site i s = NONE) ==>
    ?h. h < LENGTH ws /\ ~St h /\ m h = k)``

Theorem dyn_visit_map_V_append:
  dyn_visit_map_V V R0' R0 us xs St1 m /\
  dyn_visit_map_V V (FOLDL visit_step R0' xs) (FOLDL visit_step R0 us) vs ys St2 n /\
  xs <> [] /\ ~St1 (LENGTH xs - 1) /\
  EVERY (\w. (!R. (visit_step R w).re_vars = R.re_vars) /\
    (case w of (e,fn,i,z) => dyn_alloc_site i z = NONE))
    (DROP (SUC (m (LENGTH xs - 1))) us) ==>
  dyn_visit_map_V V R0' R0 (us ++ vs) (xs ++ ys)
    (\j. if j < LENGTH xs then St1 j else St2 (j - LENGTH xs))
    (\j. if j < LENGTH xs then m j else LENGTH us + n (j - LENGTH xs))
Proof
  cheat
QED

Theorem dyn_visit_map_V_source_append:
  dyn_visit_map_V V R0' R0 us xs St m ==> dyn_visit_map_V V R0' R0 (us ++ vs) xs St m
Proof
  cheat
QED

Theorem dyn_visit_map_V_single_skip:
  (!j. j < LENGTH xs ==>
    (if j < cut then j else SUC j) < LENGTH us /\
    visit_pair_roots_ok V
      (visit_roots (FOLDL visit_step R0' (TAKE j xs)) (EL j xs))
      (visit_roots (FOLDL visit_step R0 (TAKE (if j < cut then j else SUC j) us))
         (EL (if j < cut then j else SUC j) us))
      (EL j xs) (EL (if j < cut then j else SUC j) us) /\
    (visit_stutter_ok (EL (if j < cut then j else SUC j) us) ==>
     visit_stutter_ok (EL j xs)) /\
    visit_gap_ok V [] (EL j xs) (if j = cut then [EL cut us] else [])
      (EL (if j < cut then j else SUC j) us)) /\
  (cut < LENGTH xs ==> case EL cut us of (e,f,i,s) => dyn_alloc_site i s = NONE) ==>
  dyn_visit_map_V V R0' R0 us xs (K F) (\j. if j < cut then j else SUC j)
Proof
  cheat
QED

Theorem dyn_visit_run_fold_V:
  (!n k d d' s t R0' R0. 2 * SUC n <= k /\ A R0' R0 s t ==>
    ?us xs vs St m.
      frame_visits p (trace_blocks p d k C f s) = us ++ vs /\
      dyn_visit_map_V V R0' R0 us xs St m /\
      (frame_visits p (trace_blocks p d' (SUC n) C g t) = xs \/
       ?k' ds u v.
         2 * n <= k' /\
         A (FOLDL visit_step R0' xs) (FOLDL visit_step R0 us) u v /\
         vs = frame_visits p (trace_blocks p ds k' C f u) /\
         frame_visits p (trace_blocks p d' (SUC n) C g t) =
           xs ++ frame_visits p (trace_blocks p (SUC d') n C g v) /\
         xs <> [] /\ ~St (LENGTH xs - 1) /\
         EVERY (\w. (!R. (visit_step R w).re_vars = R.re_vars) /\
           (case w of (e,fn,i,z) => dyn_alloc_site i z = NONE))
           (DROP (SUC (m (LENGTH xs - 1))) us))) ==>
  !n k d d' s t R0' R0. 2 * n <= k /\ A R0' R0 s t ==>
    ?St m. dyn_visit_map_V V R0' R0 (frame_visits p (trace_blocks p d k C f s))
      (frame_visits p (trace_blocks p d' n C g t)) St m
Proof
  cheat
QED

(* ===== S4: decode windows under an instruction-wise relation ===== *)

Theorem dyn_decode_read_rewrite:
  (!i' i. Ri i' i ==>
     (MEM i'.inst_opcode [MLOAD; ILOAD; SHA3] <=> MEM i.inst_opcode [MLOAD; ILOAD; SHA3]) /\
     i'.inst_outputs = i.inst_outputs) /\
  (!xs' xs k m. LIST_REL Ri xs' xs /\ read_window_anchored xs k m ==>
     read_window_anchored xs' k m) /\
  (!i' i u t u'. Ri i' i /\ Rs t u /\ step_inst_base i u = OK u' ==>
     ?t'. step_inst_base i' t = OK t' /\
       !out w n. Rs (update_var out w t' with vs_inst_idx := n)
                    (update_var out w u' with vs_inst_idx := n)) /\
  (!xs' xs t u. LIST_REL Ri xs' xs /\ Rs t u /\ pure_decode_run xs u ==>
     pure_decode_run xs' t) /\
  Rs t s /\ t.vs_current_bb = s.vs_current_bb /\ t.vs_inst_idx = s.vs_inst_idx /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  lookup_block s.vs_current_bb f'.fn_blocks = SOME tb /\
  LIST_REL Ri tb.bb_instructions bb.bb_instructions /\
  get_instruction tb t.vs_inst_idx = SOME i' /\
  decode_read_at f i s ==>
  decode_read_at f' i' t
Proof
  cheat
QED

(* ===== Row 43's supplier: LoadElim forwards no pointer-derived value ===== *)

(* The late row's entry at 37: the pointer row's tracked set is the late
   row's derived set.  o2_ptr_ok admits no BUMP, so bump_roots is empty
   and o2_roots is ptr_roots. *)
Theorem o2_ptr_ok_tracked_eq_late:
  o2_ptr_ok P fn ==> pointer_derived_vars fn (o2_roots P fn) = fn_pv P fn
Proof
  cheat
QED

(* Memory round: the stored value of an MSTORE (non_ptr_store_ok) or an
   earlier load's output.  Storage and transient rounds: an SSTORE or
   TSTORE value, which o2_ptr_ok keeps off pointer-derived variables. *)
Theorem le_forwarded_not_derived:
  load_elim_function_supplied su fn = (fn',su') /\
  non_ptr_store_ok fn (o2_roots P fn) /\ o2_ptr_ok P fn /\
  MEM i (fn_insts fn) /\ MEM i' (fn_insts fn') /\ i'.inst_id = i.inst_id /\
  MEM i.inst_opcode [MLOAD; TLOAD; SLOAD; DLOAD; CALLDATALOAD] /\
  i'.inst_opcode = ASSIGN /\ i'.inst_operands = [Var v] ==>
  v NOTIN pointer_derived_vars fn' (o2_roots P fn')
Proof
  cheat
QED
