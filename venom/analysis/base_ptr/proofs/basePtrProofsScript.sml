(*
 * Base Pointer Analysis — Proofs
 *
 * TOP-LEVEL:
 *   bp_handle_inst_other_var_proof       — transfer function frame property
 *   bp_handle_inst_no_output_unchanged_proof — no-output identity
 *   bp_ptr_sound_init_proof               — FEMPTY is trivially sound
 *   bp_ptr_from_op_sound_proof            — singleton pointer ⇒ exact address
 *   bp_segment_from_ops_sound_proof       — alloca-backed mem_loc soundness
 *   bp_normalize_covers, bp_normalize_matches — normalisation keeps matches
 *   bp_eval_phis_sound              — PHI prefix preserves bp_ptr_sound
 *   bp_handle_inst_phi_stable       — stable PHI covers its operands
 *   bp_phis_closed_eval_phis_proof        — closed, stable PHIs preserve
 *                                           soundness
 *   bp_one_pass_unchanged_stable    — unchanged pass ⇒ stable insts
 *   bp_derives_complete             — derived variables list the alloca
 *)

Theory basePtrProofs
Ancestors
  basePtrDefs venomExecSemantics venomWf memLocDefs venomInstProofs
  venomInstProofs1 venomExecProofs venomMemProps finite_map list pred_set venomInst

Theorem bp_inst_output_member:
  bp_inst_output inst = SOME v ==> MEM v inst.inst_outputs
Proof
  rw[bp_inst_output_def, venomInstTheory.inst_output_def] >>
  Cases_on `inst.inst_outputs` >> gvs[listTheory.oHD_def] >>
  Cases_on `t` >> gvs[]
QED

(* Transfer function only modifies the output variable's pointer set. *)
Theorem bp_handle_inst_other_var_proof:
  ∀result inst c r v.
    bp_handle_inst result inst = (c, r) ∧
    bp_inst_output inst ≠ SOME v ⇒
    bp_get_ptrs r v = bp_get_ptrs result v
Proof
  rpt strip_tac >>
  `!out ps. out <> v ==>
       bp_get_ptrs (SND (bp_add_possible_ptrs result out ps)) v = bp_get_ptrs result v` by
    (rpt gen_tac >> simp[bp_add_possible_ptrs_def] >>
     rpt IF_CASES_TAC >> simp[bp_get_ptrs_def, FLOOKUP_UPDATE]) >>
  Cases_on `bp_inst_output inst` >> fs[bp_handle_inst_def] >>
  metis_tac[pairTheory.SND]
QED

(* No-output instructions don't modify the pointer map at all. *)
Theorem bp_handle_inst_no_output_unchanged_proof:
  ∀result inst c r.
    bp_handle_inst result inst = (c, r) ∧
    bp_inst_output inst = NONE ⇒
    r = result
Proof
  rw[bp_handle_inst_def] >>
  Cases_on `bp_inst_output inst` >> gvs[]
QED

(* Initialization: analysis starts from FEMPTY, which is trivially sound. *)
Theorem bp_ptr_sound_init_proof:
  ∀s. bp_ptr_sound FEMPTY s
Proof
  rw[bp_ptr_sound_def, bp_get_ptrs_def, FLOOKUP_DEF]
QED

(* ===================================================================
   Local helpers for soundness proofs
   =================================================================== *)

(* FOLDL update_var preserves lookup for vars not in output list *)
Theorem foldl_update_var_preserves_lookup[local]:
  ∀kvs s v. ¬MEM v (MAP FST kvs) ⇒
    lookup_var v (FOLDL (λs' (k,v). update_var k v s') s kvs) = lookup_var v s
Proof
  Induct >> simp[pairTheory.FORALL_PROD] >> rpt gen_tac >> strip_tac >>
  first_x_assum (qspecl_then [`update_var p_1 p_2 s`, `v`] mp_tac) >>
  simp[venomStateTheory.update_var_def, venomStateTheory.lookup_var_def,
       FLOOKUP_UPDATE]
QED

(* bind_outputs preserves lookup for non-output vars *)
Theorem bind_outputs_preserves_lookup[local]:
  ∀outs vals s s' v.
    bind_outputs outs vals s = SOME s' ∧ ¬MEM v outs ⇒
    lookup_var v s' = lookup_var v s
Proof
  rw[venomExecSemanticsTheory.bind_outputs_def, AllCaseEqs()] >> gvs[] >>
  `MAP FST (ZIP (outs, vals)) = outs` by
    (irule (cj 1 MAP_ZIP) >> gvs[]) >>
  metis_tac[foldl_update_var_preserves_lookup]
QED

(* FOLDL update_var preserves vs_allocas *)
Theorem foldl_update_var_allocas[local]:
  ∀kvs base. (FOLDL (λs' (k,v). update_var k v s') base kvs).vs_allocas =
             base.vs_allocas
Proof
  Induct >> rw[pairTheory.FORALL_PROD] >>
  Cases_on `h` >> rw[venomStateTheory.update_var_def]
QED

(* Non-ALLOCA, non-INVOKE step_inst preserves vs_allocas. *)
Theorem step_inst_allocas[local]:
  ∀fuel ctx inst (s : venom_state) s'.
    step_inst fuel ctx inst s = OK s' ∧
    inst.inst_opcode ≠ ALLOCA ∧
    inst.inst_opcode ≠ INVOKE ⇒
    s'.vs_allocas = s.vs_allocas
Proof
  rpt strip_tac >>
  `step_inst_base inst s = OK s'` by
    metis_tac[venomExecSemanticsTheory.step_inst_non_invoke] >>
  qspecl_then [`inst`, `s`, `s'`] mp_tac step_inst_base_preserves_allocas >>
  impl_tac >- gvs[] >>
  simp[]
QED

(* step_inst preserves FLOOKUP of alloca ids that aren't the current inst_id.
   Non-ALLOCA: full vs_allocas preservation. ALLOCA: only inst_id changes. *)
Theorem step_inst_alloca_flookup:
  ∀fuel ctx inst (s : venom_state) s' aid.
    step_inst fuel ctx inst s = OK s' ∧
    (inst.inst_opcode = ALLOCA ⇒ aid ≠ inst.inst_id) ⇒
    FLOOKUP s'.vs_allocas aid = FLOOKUP s.vs_allocas aid
Proof
  rpt strip_tac >>
  Cases_on `inst.inst_opcode = INVOKE`
  >- (
    gvs[Once venomExecSemanticsTheory.step_inst_def, AllCaseEqs()] >>
    qpat_x_assum `bind_outputs _ _ _ = _` mp_tac >>
    simp[venomExecSemanticsTheory.bind_outputs_def, AllCaseEqs()] >>
    strip_tac >> Cases_on `ret.iret_adopt_fmp` >>
    gvs[foldl_update_var_allocas,
      venomExecSemanticsTheory.adopt_return_fmp_def,
      venomExecSemanticsTheory.merge_callee_state_def]) >>
  Cases_on `inst.inst_opcode = ALLOCA`
  >- (
    `step_inst_base inst s = OK s'` by
      metis_tac[venomExecSemanticsTheory.step_inst_non_invoke] >>
    gvs[venomExecSemanticsTheory.step_inst_base_def] >>
    gvs[AllCaseEqs(), venomExecSemanticsTheory.exec_alloca_def,
        venomStateTheory.update_var_def, FLOOKUP_UPDATE])
  >>
    `inst.inst_opcode <> INVOKE` by simp[] >>
    drule_all step_inst_allocas >> strip_tac >> ASM_REWRITE_TAC[]
QED

(* For non-output vars, lookup_var is preserved across step_inst = OK.
   Covers all opcodes: terminators (JMP/JNZ/DJMP), INVOKE, and rest. *)
Theorem step_inst_preserves_lookup:
  ∀fuel ctx inst (s : venom_state) s' v.
    step_inst fuel ctx inst s = OK s' ∧
    ¬MEM v inst.inst_outputs ⇒
    lookup_var v s' = lookup_var v s
Proof
  rpt strip_tac >>
  Cases_on `inst.inst_opcode = INVOKE`
  >- (
    (* INVOKE: merge_callee_state takes caller vs_vars,
       bind_outputs only writes inst_outputs *)
    gvs[Once venomExecSemanticsTheory.step_inst_def, AllCaseEqs()] >>
    drule bind_outputs_preserves_lookup >>
    disch_then (qspec_then `v` mp_tac) >> simp[] >> strip_tac >>
    Cases_on `ret.iret_adopt_fmp` >>
    simp[venomStateTheory.lookup_var_def,
         venomExecSemanticsTheory.adopt_return_fmp_def,
         venomExecSemanticsTheory.merge_callee_state_def]
  ) >>
  Cases_on `is_terminator inst.inst_opcode`
  >- (
    `step_inst_base inst s = OK s'` by
      fs[venomExecSemanticsTheory.step_inst_non_invoke] >>
    fs[venomExecSemanticsTheory.step_inst_base_def] >>
    gvs[venomInstTheory.is_terminator_def, AllCaseEqs()] >>
    TRY (pairarg_tac >> gvs[] >>
         drule pack_dret_dynamic_preserves_non_memory >>
         simp[venomStateTheory.lookup_var_def]) >>
    gvs[venomStateTheory.jump_to_def, venomStateTheory.lookup_var_def]
  )
  >- (
    drule_all step_preserves_non_output_vars >> metis_tac[]
  )
QED

(* ptr_matches_var is preserved when allocas and lookup_var are unchanged *)
Theorem ptr_matches_var_preserved:
  ∀p v v' s s'.
    ptr_matches_var p v s ∧
    lookup_var v' s' = lookup_var v s ∧
    (∀aid off. p = Ptr (Allocation aid) off ⇒
       FLOOKUP s'.vs_allocas aid = FLOOKUP s.vs_allocas aid) ⇒
    ptr_matches_var p v' s'
Proof
  Cases_on `p` >> rename1 `Ptr alloc off_opt` >>
  Cases_on `alloc` >> Cases_on `off_opt` >>
  rw[ptr_matches_var_def] >> metis_tac[]
QED

(* ptr_matches_var on Allocation gives FLOOKUP ≠ NONE *)
Theorem ptr_matches_var_alloca_exists:
  ∀aid off v s.
    ptr_matches_var (Ptr (Allocation aid) off) v s ⇒
    FLOOKUP s.vs_allocas aid ≠ NONE
Proof
  Cases_on `off` >> rw[ptr_matches_var_def] >> strip_tac >> gvs[]
QED

Definition bp_dynamic_root_event_def:
  bp_dynamic_root_event h n aid base <=>
    n < LENGTH h /\
    ?inst s t out.
      EL n h = (inst,s) /\ inst.inst_id = aid /\
      MEM inst.inst_opcode [DALLOCA; BUMP] /\
      bp_inst_output inst = SOME out /\
      step_inst_base inst s = OK t /\ lookup_var out t = SOME (n2w base)
End

(* A dynamic root carries its history index. Static roots use the allocation map. *)
Definition bp_root_base_def:
  bp_root_base h s root_event aid base <=>
    case root_event of
      NONE => ?size. FLOOKUP s.vs_allocas aid = SOME (base,size)
    | SOME n => bp_dynamic_root_event h n aid base
End

Definition ptr_matches_var_at_def:
  ptr_matches_var_at h root_event (Ptr (Allocation aid) off) v s <=>
    ?base delta. bp_root_base h s root_event aid base /\
      (IS_SOME off ==> off = SOME delta) /\
      lookup_var v s = SOME (n2w (base + delta))
End

Definition bp_ptr_sound_at_def:
  bp_ptr_sound_at h origins bp s <=>
    !v. bp_get_ptrs bp v <> [] /\ IS_SOME (lookup_var v s) ==>
      ?p. MEM p (bp_get_ptrs bp v) /\ ptr_matches_var_at h (origins v) p v s
End

Definition bp_inst_origins_def:
  bp_inst_origins n bp inst origins v =
    if bp_inst_output inst <> SOME v then origins v
    else if MEM inst.inst_opcode [DALLOCA; BUMP] then SOME n
    else if MEM inst.inst_opcode [ASSIGN; ADD; SUB] then
      case FIND (\operand. case operand of Var src => bp_get_ptrs bp src <> [] | _ => F)
                inst.inst_operands of
        SOME (Var src) => origins src
      | _ => NONE
    else NONE
End

Definition bp_block_origins_def:
  (bp_block_origins [] n bp origins = origins) /\
  (bp_block_origins (inst::insts) n bp origins =
     bp_block_origins insts (SUC n) (SND (bp_handle_inst bp inst))
       (bp_inst_origins n bp inst origins))
End

(* resolve_phi produces a Var operand that is among phi_pairs *)
Theorem resolve_phi_in_phi_pairs[local]:
  ∀prev ops val_op.
    phi_well_formed ops ∧
    resolve_phi prev ops = SOME val_op ⇒
    ∃v. val_op = Var v ∧ MEM v (MAP SND (phi_pairs ops))
Proof
  gen_tac >>
  ho_match_mp_tac venomWfTheory.phi_well_formed_ind >>
  rw[venomWfTheory.phi_well_formed_def,
     venomExecSemanticsTheory.resolve_phi_def,
     venomInstTheory.phi_pairs_def] >>
  gvs[] >>
  TRY (Cases_on `v3` >>
       gvs[venomInstTheory.phi_pairs_def] >> metis_tac[] >> NO_TAC) >>
  metis_tac[]
QED

(* offset_by preserves the allocation ID *)
Theorem offset_by_same_alloc[local]:
  ∀alloc off delta. ∃off'. offset_by (Ptr alloc off) delta = Ptr alloc off'
Proof
  Cases_on `off` >> Cases_on `delta` >> rw[offset_by_def]
QED

Theorem offset_by_access_within_site:
  ptr_off (offset_by p delta) = SOME k /\
  addr = w2n (n2w (b + k) : 256 word) /\
  b <= addr /\ addr + len <= b + site_len /\ b + site_len <= dimword (:256) ==>
  k < dimword (:256) /\ k = addr - b /\ k + len <= site_len
Proof
  strip_tac >>
  `k < dimword (:256)` by
    (Cases_on `p` >> rename1 `offset_by (Ptr a off) delta` >>
     Cases_on `off` >> Cases_on `delta` >>
     gvs[offset_by_dimword, ptr_off_def] >>
     qpat_x_assum `ptr_off (if _ then _ else _) = _` mp_tac >>
     IF_CASES_TAC >> simp[ptr_off_def]) >>
  `addr = (b + k) MOD dimword (:256)` by simp[] >>
  qabbrev_tac `limit = dimword (:256)` >>
  `b + k < limit` by
    (CCONTR_TAC >>
     `(b + k) MOD limit = b + k - limit` by
       (irule arithmeticTheory.MOD_UNIQUE >> qexists `1` >> simp[] >> decide_tac) >>
     decide_tac) >>
  `addr = b + k` by simp[arithmeticTheory.LESS_MOD] >>
  decide_tac
QED

Theorem sub_offset_by_same_alloc[local]:
  ∀alloc off delta. ∃off'. sub_offset_by (Ptr alloc off) delta = Ptr alloc off'
Proof
  Cases_on `off` >> Cases_on `delta` >> rw[sub_offset_by_def] >>
  BasicProvers.EVERY_CASE_TAC >> rw[]
QED

(* Any word can be expressed as n2w (base + delta) for some delta.
   Core fact for NONE-offset ptr_matches_var. *)
(* ===================================================================
   Normalisation of pointer sets
   =================================================================== *)

Theorem MEM_bp_normalize:
  ∀ps q. MEM q (bp_normalize ps) ⇒ ∃p. MEM p ps ∧ ptr_base p = ptr_base q
Proof
  rw[bp_normalize_def, MEM_MAP] >>
  BasicProvers.every_case_tac >> gvs[ptr_base_def, MEM_MAP] >>
  metis_tac[]
QED

Theorem bp_normalize_eq_nil:
  ∀ps. bp_normalize ps = [] ⇔ ps = []
Proof
  Cases >> simp[bp_normalize_def] >>
  CCONTR_TAC >> gvs[] >>
  `MEM (ptr_base h) (REVERSE (nub (REVERSE (MAP ptr_base (h::t)))))`
    by simp[] >>
  gvs[]
QED

Theorem ptr_matches_var_offset_none:
  ∀a off v s. ptr_matches_var (Ptr a off) v s ⇒ ptr_matches_var (Ptr a NONE) v s
Proof
  Cases >> Cases >> rw[ptr_matches_var_def] >> metis_tac[]
QED

(* Normalisation keeps every pointer, or forgets its offset. *)
Theorem bp_normalize_covers:
  ∀ps p. MEM p ps ⇒
    ∃q. MEM q (bp_normalize ps) ∧ (q = p ∨ q = Ptr (ptr_base p) NONE)
Proof
  rpt strip_tac >>
  Cases_on `p` >> rename1 `Ptr a off` >>
  qabbrev_tac `offs = nub (MAP ptr_off (FILTER (λp. ptr_base p = a) ps))` >>
  `MEM off offs` by
    (simp[Abbr `offs`, MEM_MAP, MEM_FILTER] >>
     qexists_tac `Ptr a off` >> simp[ptr_base_def, ptr_off_def]) >>
  qexists_tac `case offs of [off'] => Ptr a off' | _ => Ptr a NONE` >>
  conj_tac
  >- (simp[bp_normalize_def, MEM_MAP] >>
      qexists_tac `a` >> simp[Abbr `offs`, MEM_MAP] >>
      qexists_tac `Ptr a off` >> simp[ptr_base_def]) >>
  Cases_on `offs` >> gvs[ptr_base_def] >>
  Cases_on `t` >> gvs[]
QED

(* A pointer that covers a matching pointer matches too. *)
Theorem ptr_matches_var_cover:
  ∀p q v s.
    ptr_matches_var p v s ∧ (q = p ∨ q = Ptr (ptr_base p) NONE) ⇒
    ptr_matches_var q v s
Proof
  rpt strip_tac >> gvs[] >>
  Cases_on `p` >> gvs[ptr_base_def] >>
  metis_tac[ptr_matches_var_offset_none]
QED

(* Normalisation only forgets offsets, so a matching pointer survives it. *)
Theorem bp_normalize_matches:
  ∀ps p v s.
    MEM p ps ∧ ptr_matches_var p v s ⇒
    ∃q. MEM q (bp_normalize ps) ∧ ptr_matches_var q v s
Proof
  metis_tac[bp_normalize_covers, ptr_matches_var_cover]
QED

(* DOMSUB helpers for fixpoint proof *)

(* General frame lemma: bp_ptr_sound preserved by step_inst.
   For the output variable, caller provides either:
   (a) bp_get_ptrs bp out = [] — vacuously true, or
   (b) a direct proof that ptr_matches_var holds for the new value.
   This separates frame reasoning from per-opcode reasoning. *)
Theorem bp_ptr_sound_preserved_by_step:
  !bp inst fuel ctx s s'.
    bp_ptr_sound bp s /\
    step_inst fuel ctx inst s = OK s' /\
    inst_wf inst /\
    (inst_output inst = NONE ==> inst.inst_outputs = []) /\
    (!out. inst_output inst = SOME out ==>
       bp_get_ptrs bp out = [] \/
       (IS_SOME (lookup_var out s') ==>
        ?p. MEM p (bp_get_ptrs bp out) /\ ptr_matches_var p out s')) /\
    (!v aid off. MEM (Ptr (Allocation aid) off) (bp_get_ptrs bp v) ==>
       FLOOKUP s'.vs_allocas aid = FLOOKUP s.vs_allocas aid) ==>
    bp_ptr_sound bp s'
Proof
  rpt strip_tac >>
  simp[bp_ptr_sound_def] >>
  rpt strip_tac >>
  Cases_on `inst_output inst = SOME v`
  >- suspend "output"
  >> suspend "frame"
QED

Resume bp_ptr_sound_preserved_by_step[output]:
  gvs[] >>
  first_x_assum (qspec_then `v` mp_tac) >> simp[] >>
  strip_tac >> metis_tac[]
QED

Resume bp_ptr_sound_preserved_by_step[frame]:
  (* v is not the output → lookup_var v preserved *)
  `lookup_var v s' = lookup_var v s` by (
    irule step_inst_preserves_lookup >>
    qexistsl_tac [`ctx`, `fuel`, `inst`] >> simp[] >>
    Cases_on `inst_output inst` >> gvs[venomInstTheory.inst_output_def] >>
    Cases_on `inst.inst_outputs` >> gvs[] >>
    Cases_on `t` >> gvs[]) >>
  (* bp_ptr_sound bp s gives a matching pointer for v *)
  `?p. MEM p (bp_get_ptrs bp v) /\ ptr_matches_var p v s` by
    gvs[bp_ptr_sound_def] >>
  qexists `p` >> simp[] >>
  MATCH_MP_TAC ptr_matches_var_preserved >>
  qexists `v` >> simp[] >> metis_tac[]
QED

Finalise bp_ptr_sound_preserved_by_step

(* ===================================================================
   PHIs: soundness across eval_phis.

   At block entry, each PHI output
   takes the value of the operand from the actual predecessor.  This is
   sound when the result covers every operand's pointers, which holds
   once the analysis has converged (bp_handle_inst_phi_stable).
   =================================================================== *)

(* After eval_phis, a variable keeps its value or holds the value of the
   operand that one of its PHIs resolves to. *)
Theorem eval_phis_lookup_cases:
  ∀insts s s' x.
    eval_phis s insts = OK s' ⇒
    lookup_var x s' = lookup_var x s ∨
    ∃inst prev op.
      MEM inst insts ∧ inst.inst_opcode = PHI ∧ inst.inst_outputs = [x] ∧
      s.vs_prev_bb = SOME prev ∧
      resolve_phi prev inst.inst_operands = SOME op ∧
      lookup_var x s' = eval_operand op s
Proof
  Induct >> rw[venomExecSemanticsTheory.eval_phis_def] >>
  gvs[AllCaseEqs(), venomExecSemanticsTheory.eval_one_phi_def] >>
  first_x_assum drule >> disch_then (qspec_then `x` strip_assume_tac) >>
  gvs[venomStateTheory.update_var_def, venomStateTheory.lookup_var_def, FLOOKUP_UPDATE] >>
  rw[] >> metis_tac[]
QED

Theorem bp_eval_phis_sound:
  ∀insts bp s s'.
    bp_ptr_sound bp s ∧
    eval_phis s insts = OK s' ∧
    (∀inst. MEM inst insts ∧ inst.inst_opcode = PHI ⇒
       phi_well_formed inst.inst_operands) ∧
    (∀inst out v.
       MEM inst insts ∧ inst.inst_opcode = PHI ∧
       inst.inst_outputs = [out] ∧ bp_get_ptrs bp out ≠ [] ∧
       MEM v (MAP SND (phi_pairs inst.inst_operands)) ∧
       IS_SOME (lookup_var v s) ⇒
       bp_get_ptrs bp v ≠ [] ∧
       ∀p. MEM p (bp_get_ptrs bp v) ⇒
         ∃q. MEM q (bp_get_ptrs bp out) ∧
             (q = p ∨ q = Ptr (ptr_base p) NONE)) ⇒
    bp_ptr_sound bp s'
Proof
  rw[bp_ptr_sound_def] >>
  `s'.vs_allocas = s.vs_allocas` by metis_tac[eval_phis_preserves_alloca_fields] >>
  drule eval_phis_lookup_cases >>
  disch_then (qspec_then `v` strip_assume_tac)
  >- (`∃p. MEM p (bp_get_ptrs bp v) ∧ ptr_matches_var p v s` by gvs[] >>
      qexists_tac `p` >> simp[] >>
      irule ptr_matches_var_preserved >> qexistsl_tac [`s`, `v`] >> simp[]) >>
  `phi_well_formed inst.inst_operands` by metis_tac[] >>
  drule_all resolve_phi_in_phi_pairs >> strip_tac >> gvs[venomStateTheory.eval_operand_def] >>
  rename1 `MEM w (MAP SND _)` >>
  first_x_assum (qspecl_then [`inst`, `v`, `w`] mp_tac) >> simp[] >>
  strip_tac >>
  `∃p. MEM p (bp_get_ptrs bp w) ∧ ptr_matches_var p w s` by gvs[] >>
  first_x_assum drule >> strip_tac >>
  qexists_tac `q` >> simp[] >>
  irule ptr_matches_var_cover >> qexists_tac `p` >> simp[] >>
  irule ptr_matches_var_preserved >> qexistsl_tac [`s`, `w`] >> simp[]
QED

(* Once a PHI is stable, its result covers the pointers of every operand. *)
Theorem bp_handle_inst_phi_stable:
  ∀bp inst out v p.
    FST (bp_handle_inst bp inst) = F ∧
    inst.inst_opcode = PHI ∧ inst_output inst = SOME out ∧
    MEM v (MAP SND (phi_pairs inst.inst_operands)) ∧
    MEM p (bp_get_ptrs bp v) ⇒
    ∃q. MEM q (bp_get_ptrs bp out) ∧ (q = p ∨ q = Ptr (ptr_base p) NONE)
Proof
  rpt strip_tac >>
  qabbrev_tac `ps = FLAT (MAP (bp_get_ptrs bp) (MAP SND (phi_pairs inst.inst_operands)))` >>
  `MEM p ps` by
    (simp[Abbr `ps`, MEM_FLAT, MEM_MAP, PULL_EXISTS] >> fs[MEM_MAP] >> metis_tac[]) >>
  `ps <> []` by (strip_tac >> gvs[]) >>
  `FST (bp_add_possible_ptrs bp out ps) = F` by
    fs[Abbr `ps`, bp_handle_inst_def, bp_inst_output_def] >>
  `bp_normalize (bp_get_ptrs bp out ++ ps) = bp_get_ptrs bp out` by
    (qpat_x_assum `FST (bp_add_possible_ptrs _ _ _) = F` mp_tac >>
     simp[bp_add_possible_ptrs_def] >> IF_CASES_TAC >> simp[]) >>
  metis_tac[bp_normalize_covers, MEM_APPEND]
QED

(* eval_phis on a block of fn preserves soundness when fn's PHIs are closed
   and every PHI with a tracked result is stable. *)
Theorem bp_phis_closed_eval_phis_proof:
  ∀bp fn insts s s'.
    bp_phis_closed bp fn ∧
    (∀inst. MEM inst insts ∧ inst.inst_opcode = PHI ⇒
       inst_wf inst ∧
       (∃bb. MEM bb fn.fn_blocks ∧ MEM inst bb.bb_instructions) ∧
       ∀out. MEM out inst.inst_outputs ∧ bp_get_ptrs bp out ≠ [] ⇒
         FST (bp_handle_inst bp inst) = F) ∧
    bp_ptr_sound bp s ∧
    eval_phis s insts = OK s' ⇒
    bp_ptr_sound bp s'
Proof
  rpt strip_tac >>
  irule bp_eval_phis_sound >>
  qexistsl_tac [`insts`, `s`] >> simp[] >>
  rpt strip_tac >>
  `inst_wf inst ∧ (∃bb. MEM bb fn.fn_blocks ∧ MEM inst bb.bb_instructions) ∧
   ∀out. MEM out inst.inst_outputs ∧ bp_get_ptrs bp out ≠ [] ⇒
     FST (bp_handle_inst bp inst) = F` by metis_tac[] >>
  gvs[venomWfTheory.inst_wf_def]
  >~ [`bp_get_ptrs bp v ≠ []`]
  >- (gvs[bp_phis_closed_def] >> metis_tac[]) >>
  irule bp_handle_inst_phi_stable >>
  qexistsl_tac [`inst`, `v`] >> simp[venomInstTheory.inst_output_def] >>
  metis_tac[MEM]
QED

(* Singleton pointer ⇒ exact runtime address. *)
Theorem bp_ptr_from_op_sound_proof:
  ∀bp v aid off s.
    bp_ptr_sound bp s ∧
    bp_ptr_from_op bp (Var v) = SOME (Ptr (Allocation aid) (SOME off)) ∧
    IS_SOME (eval_operand (Var v) s) ⇒
    ∃base sz.
      FLOOKUP s.vs_allocas aid = SOME (base, sz) ∧
      eval_operand (Var v) s = SOME (n2w (base + off))
Proof
  rpt strip_tac >>
  gvs[venomStateTheory.eval_operand_def, bp_ptr_from_op_def] >>
  Cases_on `bp_get_ptrs bp v` >> gvs[] >>
  Cases_on `t` >> gvs[] >>
  fs[bp_ptr_sound_def] >>
  first_x_assum (qspec_then `v` mp_tac) >> rw[] >>
  gvs[ptr_matches_var_def]
QED

(* Alloca-backed mem_loc correctly describes runtime address. *)
Theorem bp_segment_from_ops_sound_proof:
  ∀dfg bp ops ml aid off s.
    bp_ptr_sound bp s ∧
    bp_segment_from_ops dfg bp ops = ml ∧
    ml_is_fixed ml ∧
    ml.ml_alloca = SOME (Allocation aid) ∧
    ml.ml_offset = SOME off ∧
    IS_SOME (eval_operand ops.iao_ofst s) ⇒
    ∃base sz.
      FLOOKUP s.vs_allocas aid = SOME (base, sz) ∧
      eval_operand ops.iao_ofst s = SOME (n2w (base + off))
Proof
  rpt strip_tac >>
  Cases_on `ops.iao_ofst` >>
  gvs[bp_segment_from_ops_def, LET_THM, ml_is_fixed_def, ml_undefined_def] >>
  BasicProvers.EVERY_CASE_TAC >> gvs[] >>
  irule bp_ptr_from_op_sound_proof >>
  metis_tac[]
QED


(* FDOM of bp_handle_inst: only adds the output variable *)
Theorem bp_handle_inst_fdom:
  !bp inst c bp'.
    bp_handle_inst bp inst = (c, bp') ==>
    FDOM bp' SUBSET FDOM bp UNION set (inst_defs inst)
Proof
  rpt strip_tac >>
  `!out ps. MEM out (inst_defs inst) ==>
      FDOM (SND (bp_add_possible_ptrs bp out ps)) SUBSET FDOM bp UNION set (inst_defs inst)` by
    (rpt strip_tac >> simp[bp_add_possible_ptrs_def] >>
     rpt IF_CASES_TAC >> simp[SUBSET_DEF] >> metis_tac[]) >>
  Cases_on `bp_inst_output inst` >> gvs[bp_handle_inst_def] >>
  `MEM x (inst_defs inst)` by metis_tac[bp_inst_output_member, inst_defs_def] >>
  metis_tac[pairTheory.SND]
QED

(* FDOM of bp_process_block *)
Theorem bp_process_block_fdom:
  !bp insts c bp'.
    bp_process_block bp insts = (c, bp') ==>
    FDOM bp' SUBSET
      FDOM bp UNION BIGUNION (set (MAP (set o inst_defs) insts))
Proof
  Induct_on `insts`
  >- (simp[bp_process_block_def] >> simp[SUBSET_DEF]) >>
  rpt strip_tac >>
  fs[bp_process_block_def, LET_THM] >>
  pairarg_tac >> gvs[] >>
  pairarg_tac >> gvs[] >>
  drule bp_handle_inst_fdom >>
  first_x_assum drule >>
  simp[SUBSET_DEF] >> metis_tac[]
QED

Theorem phi_pairs_mem_operand_vars:
  !ops x. MEM x (MAP SND (phi_pairs ops)) ==> MEM x (operand_vars ops)
Proof
  ho_match_mp_tac phi_pairs_ind >> rpt strip_tac >>
  gvs[phi_pairs_def, operand_vars_def, operand_var_def] >>
  Cases_on `v1` >> gvs[operand_vars_def, operand_var_def]
QED

Theorem bp_get_ptrs_update:
  ∀bp k x v.
    bp_get_ptrs (bp |+ (k, x)) v = if v = k then x else bp_get_ptrs bp v
Proof
  rw[bp_get_ptrs_def, FLOOKUP_UPDATE]
QED

(* A stable instruction leaves every pointer set unchanged. *)
Theorem bp_handle_inst_stable_ptrs:
  ∀bp inst v.
    FST (bp_handle_inst bp inst) = F ⇒
    bp_get_ptrs (SND (bp_handle_inst bp inst)) v = bp_get_ptrs bp v
Proof
  rpt gen_tac >> Cases_on `bp_inst_output inst` >>
  simp[bp_handle_inst_def, bp_add_possible_ptrs_def] >>
  rpt IF_CASES_TAC >> simp[]
QED

(* The transfer function only reads the map through bp_get_ptrs. *)
Theorem bp_handle_inst_ptrs_ext:
  ∀bp1 bp2 inst.
    (∀v. bp_get_ptrs bp1 v = bp_get_ptrs bp2 v) ⇒
    FST (bp_handle_inst bp1 inst) = FST (bp_handle_inst bp2 inst) ∧
    ∀v. bp_get_ptrs (SND (bp_handle_inst bp1 inst)) v =
        bp_get_ptrs (SND (bp_handle_inst bp2 inst)) v
Proof
  rpt gen_tac >> strip_tac >>
  `bp_get_ptrs bp1 = bp_get_ptrs bp2` by simp[FUN_EQ_THM] >>
  Cases_on `bp_inst_output inst` >>
  simp[bp_handle_inst_def, bp_add_possible_ptrs_def] >>
  rpt IF_CASES_TAC >> simp[bp_get_ptrs_update]
QED

(* For tracking opcodes, when output var is NOT in FDOM bp (fresh), the
   output ptrs depend only on non-output input ptrs. *)
Theorem bp_handle_inst_tracking_output_ptrs:
  !bp1 bp2 inst c1 bp1' c2 bp2' out.
    bp_handle_inst bp1 inst = (c1, bp1') /\
    bp_handle_inst bp2 inst = (c2, bp2') /\
    bp_inst_output inst = SOME out /\
    inst_wf inst /\
    out NOTIN FDOM bp1 /\ out NOTIN FDOM bp2 /\
    (MEM inst.inst_opcode [ALLOCA; DALLOCA; BUMP] \/ inst.inst_opcode = ADD \/
     inst.inst_opcode = SUB \/ inst.inst_opcode = ASSIGN \/
     inst.inst_opcode = PHI) /\
    (!v. v <> out ==> bp_get_ptrs bp1 v = bp_get_ptrs bp2 v) /\
    EVERY (\v. v <> out) (inst_uses inst) ==>
    bp_get_ptrs bp1' out = bp_get_ptrs bp2' out
Proof
  rpt strip_tac >>
  `bp_get_ptrs bp1 out = [] /\ bp_get_ptrs bp2 out = []` by
    simp[bp_get_ptrs_def, FLOOKUP_DEF] >>
  `!v. bp_get_ptrs bp1 v = bp_get_ptrs bp2 v` by metis_tac[] >>
  metis_tac[bp_handle_inst_ptrs_ext, pairTheory.SND]
QED

(* For non-tracking opcodes with output, bp_handle_inst doesn't modify bp. *)
Theorem bp_handle_inst_passthrough_output:
  !bp inst c bp' out.
    bp_handle_inst bp inst = (c, bp') /\
    bp_inst_output inst = SOME out /\
    inst_wf inst /\
    ~MEM inst.inst_opcode [ALLOCA; DALLOCA; BUMP] /\ inst.inst_opcode <> ADD /\
    inst.inst_opcode <> SUB /\ inst.inst_opcode <> ASSIGN /\
    inst.inst_opcode <> PHI ==>
    bp' = bp
Proof
  rpt strip_tac >>
  qpat_x_assum `bp_handle_inst _ _ = _` mp_tac >>
  once_rewrite_tac[bp_handle_inst_def] >>
  asm_rewrite_tac[] >>
  simp_tac std_ss [LET_THM] >> BETA_TAC >>
  Cases_on `inst.inst_opcode` >> gvs[bp_add_possible_ptrs_def]
QED

(* ===================================================================
   Completeness.

   Once an instruction is stable (its transfer function changes nothing),
   its output holds the pointers its transfer function computes.  So every
   variable derived from an allocation through stable instructions lists
   that allocation.  A pass that reports no change leaves every instruction
   of the blocks it visits stable.
   =================================================================== *)

Theorem bp_process_block_unchanged:
  ∀insts bp.
    FST (bp_process_block bp insts) = F ⇒
    (∀inst. MEM inst insts ⇒ FST (bp_handle_inst bp inst) = F) ∧
    ∀v. bp_get_ptrs (SND (bp_process_block bp insts)) v = bp_get_ptrs bp v
Proof
  Induct >> simp[bp_process_block_def] >>
  rpt gen_tac >>
  Cases_on `bp_handle_inst bp h` >> rename1 `_ = (c1, r1)` >>
  Cases_on `bp_process_block r1 insts` >> rename1 `_ = (c2, r2)` >>
  simp[] >> strip_tac >>
  `∀v. bp_get_ptrs r1 v = bp_get_ptrs bp v` by
    metis_tac[bp_handle_inst_stable_ptrs, pairTheory.FST, pairTheory.SND] >>
  first_x_assum (qspec_then `r1` mp_tac) >> simp[] >> strip_tac >>
  rw[] >> gvs[] >>
  metis_tac[bp_handle_inst_ptrs_ext]
QED

(* A pass that reports no change leaves the instructions of every block it
   visits stable. *)
Theorem bp_one_pass_unchanged_stable:
  ∀fn order bp.
    FST (bp_one_pass fn order bp) = F ⇒
    ∀lbl bb inst.
      MEM lbl order ∧ FIND (λbb. bb.bb_label = lbl) fn.fn_blocks = SOME bb ∧
      MEM inst bb.bb_instructions ⇒
      FST (bp_handle_inst bp inst) = F
Proof
  simp[bp_one_pass_def] >>
  `∀order fn bp.
     FST (bp_one_pass_aux fn bp order) = F ⇒
     (∀lbl bb inst.
        MEM lbl order ∧ FIND (λbb. bb.bb_label = lbl) fn.fn_blocks = SOME bb ∧
        MEM inst bb.bb_instructions ⇒
        FST (bp_handle_inst bp inst) = F) ∧
     ∀v. bp_get_ptrs (SND (bp_one_pass_aux fn bp order)) v = bp_get_ptrs bp v`
    suffices_by metis_tac[] >>
  Induct >> simp[bp_one_pass_aux_def] >>
  rpt gen_tac >>
  Cases_on `FIND (λbb. bb.bb_label = h) fn.fn_blocks` >> simp[]
  >- (strip_tac >> first_x_assum (qspecl_then [`fn`, `bp`] mp_tac) >>
      simp[] >> strip_tac >> rpt strip_tac >> gvs[] >> metis_tac[]) >>
  rename1 `_ = SOME bb0` >>
  Cases_on `bp_process_block bp bb0.bb_instructions` >> rename1 `_ = (c1, r1)` >>
  Cases_on `bp_one_pass_aux fn r1 order` >> rename1 `_ = (c2, r2)` >>
  simp[] >> strip_tac >>
  `(∀inst. MEM inst bb0.bb_instructions ⇒ FST (bp_handle_inst bp inst) = F) ∧
   ∀v. bp_get_ptrs r1 v = bp_get_ptrs bp v` by
    metis_tac[bp_process_block_unchanged, pairTheory.FST, pairTheory.SND] >>
  first_x_assum (qspecl_then [`fn`, `r1`] mp_tac) >> simp[] >> strip_tac >>
  rw[] >> gvs[] >>
  metis_tac[bp_handle_inst_ptrs_ext]
QED

Theorem bp_add_possible_ptrs_covers_base[local]:
  (∃off. MEM (Ptr a off) ps) ⇒
  ∃off. MEM (Ptr a off) (bp_get_ptrs (SND (bp_add_possible_ptrs bp out ps)) out)
Proof
  strip_tac >>
  `ps ≠ []` by (strip_tac >> gvs[]) >>
  `MEM (Ptr a off) (bp_get_ptrs bp out ++ ps)` by simp[] >>
  drule bp_normalize_covers >> strip_tac >>
  simp[bp_add_possible_ptrs_def] >> IF_CASES_TAC >>
  gvs[bp_get_ptrs_update, ptr_base_def] >> metis_tac[]
QED

(* Every variable derived through stable instructions lists the allocation. *)
Theorem bp_derives_complete:
  ∀bp P v a.
    bp_derives bp P v a ⇒
    (∀inst. P inst ⇒ FST (bp_handle_inst bp inst) = F) ⇒
    ∃off. MEM (Ptr a off) (bp_get_ptrs bp v)
Proof
  ho_match_mp_tac bp_derives_ind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  FIRST [rename1 `inst_output inst = SOME out`,
         rename1 `inst.inst_outputs = out :: rest`] >>
  `FST (bp_handle_inst bp inst) = F` by res_tac >>
  `bp_get_ptrs bp out = bp_get_ptrs (SND (bp_handle_inst bp inst)) out` by
    metis_tac[bp_handle_inst_stable_ptrs] >>
  TRY (qpat_x_assum `_ ==> ?off. _` mp_tac >>
       impl_tac >- first_assum ACCEPT_TAC >> strip_tac) >>
  rpt (qpat_x_assum `!inst. _` kall_tac) >>
  TRY (rename1 `MEM (Ptr a off) (bp_get_ptrs bp x)` >>
       `bp_get_ptrs bp x ≠ []` by (strip_tac >> gvs[])) >>
  qpat_x_assum `bp_get_ptrs bp out = _` SUBST1_TAC >>
  simp[bp_handle_inst_def, bp_inst_output_def, listTheory.oHD_def,
       ptr_from_alloca_def] >>
  irule bp_add_possible_ptrs_covers_base >>
  simp[] >>
  TRY (qmatch_goalsub_rename_tac `offset_by _ delta` >>
       qspecl_then [`a`, `off`, `delta`] strip_assume_tac offset_by_same_alloc >>
       rename1 `offset_by (Ptr a off) delta = Ptr a moved` >>
       qexists_tac `moved` >> simp[MEM_MAP] >>
       qexists_tac `Ptr a off` >> simp[] >> NO_TAC)
  >~ [`sub_offset_by _ (SOME (w2n n))`]
  >- (qspecl_then [`a`, `off`, `SOME (w2n n)`] strip_assume_tac
        sub_offset_by_same_alloc >>
      rename1 `sub_offset_by (Ptr a off) (SOME (w2n n)) = Ptr a moved` >>
      qexists_tac `moved` >> simp[MEM_MAP] >>
      qexists_tac `Ptr a off` >> simp[]) >>
  qexists_tac `off` >>
  simp[MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  qpat_x_assum `MEM x (MAP SND _)` mp_tac >> simp[MEM_MAP] >>
  disch_then (qx_choose_then `pair` strip_assume_tac) >>
  qexists_tac `pair` >> gvs[]
QED
