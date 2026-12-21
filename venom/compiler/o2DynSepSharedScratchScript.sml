Theory o2DynSepSharedScratch
Ancestors
  o2DynSepTransport o2DynRootsDefs o2LateRow o2PtrRow decodeAbortDefs
  loadElimDefs pointerConfinedDefs codegenRel contextCodegenRel venomExecSemantics
  venomInst venomState finite_map list o1FrameLockstep memLocDefs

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
     !E. gen_derived_root E i' = gen_derived_root E i) /\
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

Triviality dyn_root_operands_corr:
  i'.inst_opcode = i.inst_opcode /\
  LIST_REL (\op' op. op_root E op = OPTION_MAP G (op_root E' op'))
    i'.inst_operands i.inst_operands ==>
  gen_derived_root E i = OPTION_MAP G (gen_derived_root E' i')
Proof
  strip_tac >> Cases_on `i.inst_opcode` >> gvs[gen_derived_root_def] >>
  rpt (CASE_TAC >> fs[]) >> gvs[]
QED

Theorem dyn_derived_root_corr:
  env_corr V G E' E /\ i'.inst_opcode = i.inst_opcode /\
  LIST_REL (dyn_op_rel V) i'.inst_operands i.inst_operands ==>
  gen_derived_root E i = OPTION_MAP G (gen_derived_root E' i')
Proof
  strip_tac >> irule dyn_root_operands_corr >> simp[] >>
  irule LIST_REL_mono >> first_assum (irule_at (Pos last)) >> simp[] >>
  fs[env_corr_def] >> rpt strip_tac >> gvs[op_root_def, AllCaseEqs()] >>
  rename1 `!v. operand <> Var v` >> Cases_on `operand` >> gvs[]
QED

Theorem dyn_set_prov_corr:
  env_corr V G E' E /\ LENGTH outs' = LENGTH outs /\
  (!v u. V v u ==> (MEM v outs' <=> MEM u outs)) /\ r = OPTION_MAP G r' ==>
  env_corr V G (set_prov E' outs' r') (set_prov E outs r)
Proof
  simp[env_corr_def, FLOOKUP_set_prov] >>
  rpt strip_tac >>
  `MEM v outs' <=> MEM u outs` by metis_tac[] >>
  Cases_on `MEM u outs` >> gvs[] >>
  Cases_on `outs` >> Cases_on `outs'` >> gvs[] >>
  Cases_on `t` >> Cases_on `t'` >> gvs[] >>
  rpt (IF_CASES_TAC >> fs[]) >> metis_tac[]
QED

(* A source-only visit whose outputs have no partner keeps the relation. *)
Theorem dyn_source_only_corr:
  env_corr V G E' E /\ (!v u. V v u ==> ~MEM u outs) ==>
  env_corr V G E' (set_prov E outs r)
Proof
  simp[env_corr_def, FLOOKUP_set_prov] >> metis_tac[]
QED

(* The kept-variable relation (RemoveUnused): removed outputs are free. *)
Overload dyn_kept = ``\kept v u. v = u /\ u IN kept``

Triviality dyn_mem_offset_operand:
  mem_read_ops i = SOME ops \/ mem_write_ops i = SOME ops ==>
  MEM ops.iao_ofst i.inst_operands
Proof
  Cases_on `i.inst_opcode` >> simp[mem_read_ops_def, mem_write_ops_def] >>
  rpt (CASE_TAC >> fs[MEM_REVERSE]) >> strip_tac >> gvs[MEM_REVERSE] >>
  metis_tac[MEM, MEM_REVERSE]
QED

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
  simp[visit_pair_ok_def] >> strip_tac >> rpt conj_tac
  >- (rpt strip_tac >> Cases_on `dyn_alloc_site i s` >>
      fs[gen_step_def, env_corr_def] >> rpt strip_tac >> gvs[] >>
      Cases_on `i.inst_outputs` >> gvs[FLOOKUP_DRESTRICT, FLOOKUP_UPDATE] >>
      rw[FLOOKUP_DRESTRICT, FLOOKUP_UPDATE] >> gvs[] >> rpt (IF_CASES_TAC >> simp[]))
  >- (rpt strip_tac >>
      `gen_derived_root E i = OPTION_MAP G (gen_derived_root E' i)` by
        (irule dyn_root_operands_corr >> simp[] >> irule LIST_REL_refl >>
         Cases >> fs[op_root_def, env_corr_def]) >>
      fs[env_corr_def, FLOOKUP_set_prov] >> rpt strip_tac >>
      gvs[] >> rw[] >> fs[]) >>
  rpt strip_tac >> rename1 `ops.iao_ofst = Var v` >>
  `MEM (Var v) i.inst_operands` by metis_tac[dyn_mem_offset_operand] >>
  qexists_tac `ops` >> metis_tac[]
QED

(* Copy elimination (AssignElim) under dyn_kept: a fixed substitution
   relation fails env_corr where the target variable is defined before the
   eliminated source copy, so the eliminated variable is free and the
   source run supplies that it carries the root of what it copied. *)
Theorem dyn_copy_root_agree:
  ssa_weak f /\
  MEM c (fn_insts f) /\ c.inst_opcode = ASSIGN /\
  c.inst_operands = [Var y] /\ c.inst_outputs = [x] /\
  k < LENGTH vs /\ EL k vs = (e,f,i,s) /\ MEM (Var x) i.inst_operands /\
  vs = frame_visits p (trace_blocks p d n C f s0) ==>
  FLOOKUP (roots_at vs k).re_vars x = FLOOKUP (roots_at vs k).re_vars y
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
