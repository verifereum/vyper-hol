(*
 * Base Pointer Analysis — Proofs
 *
 * TOP-LEVEL:
 *   bp_handle_inst_other_var_proof       — transfer function frame property
 *   bp_handle_inst_no_output_unchanged_proof — no-output identity
 *   bp_ptr_sound_init_proof               — FEMPTY is trivially sound
 *   bp_handle_inst_sound_proof            — transfer preserves bp_ptr_sound
 *   bp_process_block_sound          — block-level soundness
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
  rw[bp_handle_inst_def] >>
  Cases_on `bp_inst_output inst` >> gvs[LET_THM] >>
  rename1 `SOME out` >>
  Cases_on `inst.inst_opcode` >> gvs[LET_THM, bp_get_ptrs_def, FLOOKUP_UPDATE] >>
  BasicProvers.EVERY_CASE_TAC >> gvs[bp_get_ptrs_def, FLOOKUP_UPDATE]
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

Theorem bp_root_base_append[local]:
  !h s root_event aid base s' suffix.
    bp_root_base h s root_event aid base /\
    FLOOKUP s'.vs_allocas aid = FLOOKUP s.vs_allocas aid ==>
    bp_root_base (h ++ suffix) s' root_event aid base
Proof
  Cases_on `root_event` >>
  simp[bp_root_base_def, bp_dynamic_root_event_def, rich_listTheory.EL_APPEND1]
QED

Theorem ptr_matches_var_at_frame[local]:
  ptr_matches_var_at h root_event p v s /\ lookup_var v' s' = lookup_var v s /\
  (!aid off. p = Ptr (Allocation aid) off ==>
     FLOOKUP s'.vs_allocas aid = FLOOKUP s.vs_allocas aid) ==>
  ptr_matches_var_at (h ++ suffix) root_event p v' s'
Proof
  Cases_on `p` >> Cases_on `a` >>
  simp[ptr_matches_var_at_def] >> metis_tac[bp_root_base_append]
QED

(* Frame lemma: bp_ptr_sound witness + preservation for unchanged variables. *)
Theorem bp_ptr_sound_frame[local]:
  ∀h suffix origins bp bp' v s s'.
    bp_ptr_sound_at h origins bp s ∧
    IS_SOME (lookup_var v s') ∧
    bp_get_ptrs bp' v ≠ [] ∧
    bp_get_ptrs bp' v = bp_get_ptrs bp v ∧
    lookup_var v s' = lookup_var v s ∧
    (∀aid off. MEM (Ptr (Allocation aid) off) (bp_get_ptrs bp v) ⇒
       FLOOKUP s'.vs_allocas aid = FLOOKUP s.vs_allocas aid) ⇒
    ∃p. MEM p (bp_get_ptrs bp' v) ∧ ptr_matches_var_at (h ++ suffix) (origins v) p v s'
Proof
  rpt strip_tac >>
  `bp_get_ptrs bp v ≠ [] ∧ IS_SOME (lookup_var v s)` by gvs[] >>
  `∃p. MEM p (bp_get_ptrs bp v) ∧ ptr_matches_var_at h (origins v) p v s` by
    (fs[bp_ptr_sound_at_def]) >>
  qexists_tac `p` >> gvs[] >>
  irule ptr_matches_var_at_frame >> qexistsl_tac [`s`, `v`] >> simp[] >>
  rpt strip_tac >> gvs[] >>
  first_x_assum irule >> metis_tac[]
QED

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
Theorem word_as_base_offset[local]:
  ∀(w : 256 word) b. ∃delta. w = n2w (b + delta)
Proof
  rpt gen_tac >>
  qexists_tac `w2n (w - n2w b)` >>
  simp[GSYM wordsTheory.word_add_n2w, wordsTheory.n2w_w2n,
       wordsTheory.WORD_SUB_ADD2]
QED

Theorem offset_by_ptr_matches[local]:
  ∀h suffix root_event alloc off v s delta out s'.
    ptr_matches_var_at h root_event (Ptr (Allocation alloc) off) v s /\
    FLOOKUP s'.vs_allocas alloc = FLOOKUP s.vs_allocas alloc /\
    lookup_var out s' = SOME (THE (lookup_var v s) + n2w delta) ==>
    ptr_matches_var_at (h ++ suffix) root_event
      (offset_by (Ptr (Allocation alloc) off) (SOME delta)) out s'
Proof
  Cases_on `off` >> rw[offset_by_def, ptr_matches_var_at_def] >>
  gvs[wordsTheory.word_add_n2w] >> metis_tac[bp_root_base_append]
QED

Theorem offset_by_none_ptr_matches[local]:
  ∀h suffix root_event alloc off v s out s'.
    ptr_matches_var_at h root_event (Ptr (Allocation alloc) off) v s /\
    FLOOKUP s'.vs_allocas alloc = FLOOKUP s.vs_allocas alloc /\
    IS_SOME (lookup_var out s') ==>
    ptr_matches_var_at (h ++ suffix) root_event
      (offset_by (Ptr (Allocation alloc) off) NONE) out s'
Proof
  Cases_on `off` >> rw[offset_by_def, ptr_matches_var_at_def] >>
  Cases_on `lookup_var out s'` >> gvs[] >>
  metis_tac[word_as_base_offset, bp_root_base_append]
QED

Theorem sub_offset_by_ptr_matches[local]:
  ∀h suffix root_event alloc off v s delta out s'.
    ptr_matches_var_at h root_event (Ptr (Allocation alloc) off) v s /\
    FLOOKUP s'.vs_allocas alloc = FLOOKUP s.vs_allocas alloc /\
    lookup_var out s' = SOME (THE (lookup_var v s) - n2w delta) ==>
    ptr_matches_var_at (h ++ suffix) root_event
      (sub_offset_by (Ptr (Allocation alloc) off) (SOME delta)) out s'
Proof
  Cases_on `off` >> rw[sub_offset_by_def, ptr_matches_var_at_def] >>
  gvs[] >> BasicProvers.EVERY_CASE_TAC >> rw[ptr_matches_var_at_def] >>
  gvs[] >> rename1 `bp_root_base h s root_event alloc start` >>
  `bp_root_base (h ++ suffix) s' root_event alloc start` by metis_tac[bp_root_base_append] >>
  qexists_tac `start` >> simp[]
  >- MATCH_ACCEPT_TAC (PURE_ONCE_REWRITE_RULE [arithmeticTheory.ADD_COMM]
                        word_as_base_offset)
  >- (
    `delta <= start + x` by decide_tac >>
    drule (Q.SPEC `start + x` (INST_TYPE [alpha |-> ``:256``] wordsTheory.n2w_sub)) >>
    disch_then (ACCEPT_TAC o SYM))
  >> MATCH_ACCEPT_TAC (PURE_ONCE_REWRITE_RULE [arithmeticTheory.ADD_COMM]
                        word_as_base_offset)
QED

Theorem bp_ptr_sound_map_witness[local]:
  ∀h suffix origins bp s src f ptrs out s'.
    bp_ptr_sound_at h origins bp s ∧
    FLOOKUP bp src = SOME ptrs ∧ ptrs ≠ [] ∧
    IS_SOME (lookup_var src s) ∧
    (∀p. MEM p ptrs ∧ ptr_matches_var_at h (origins src) p src s ⇒
         ptr_matches_var_at (h ++ suffix) (origins src) (f p) out s') ⇒
    ∃q. MEM q (MAP f ptrs) ∧ ptr_matches_var_at (h ++ suffix) (origins src) q out s'
Proof
  rpt strip_tac >>
  `bp_get_ptrs bp src ≠ []` by simp[bp_get_ptrs_def] >>
  `∃p. MEM p (bp_get_ptrs bp src) ∧ ptr_matches_var_at h (origins src) p src s` by
    (fs[bp_ptr_sound_at_def]) >>
  `MEM p ptrs` by gvs[bp_get_ptrs_def] >>
  qexists_tac `f p` >> conj_tac
  >- (simp[MEM_MAP] >> metis_tac[])
  >- (first_x_assum irule >> simp[])
QED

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

(* ===================================================================
   Soundness of transfer function.

   Alloca condition weakened: only requires preservation for aids already
   in vs_allocas. This supports INVOKE (callee can ADD alloca entries).
   =================================================================== *)

Theorem bp_dynamic_root_matches[local]:
  MEM inst.inst_opcode [DALLOCA; BUMP] /\
  bp_inst_output inst = SOME out /\ step_inst fuel ctx inst s = OK t /\
  IS_SOME (lookup_var out t) ==>
  ptr_matches_var_at (h ++ [(inst,s)]) (SOME (LENGTH h)) (ptr_from_alloca inst) out t
Proof
  strip_tac >>
  Cases_on `lookup_var out t` >> gvs[] >>
  rename1 `lookup_var out t = SOME v` >>
  simp[ptr_from_alloca_def, ptr_matches_var_at_def, bp_root_base_def] >>
  qexists_tac `w2n v` >> simp[wordsTheory.n2w_w2n] >>
  simp[bp_dynamic_root_event_def, rich_listTheory.EL_APPEND2] >>
  qexists_tac `t` >>
  gvs[wordsTheory.n2w_w2n, step_inst_non_invoke]
QED

Theorem bp_handle_inst_sound_proof:
  ∀h origins bp inst c bp' fuel ctx s s'.
    bp_ptr_sound_at h origins bp s ∧
    bp_handle_inst bp inst = (c, bp') ∧
    step_inst fuel ctx inst s = OK s' ∧
    inst_wf inst ∧
    (∀out. MEM out inst.inst_outputs ⇒ bp_get_ptrs bp out = []) ∧
    (∀v aid off. MEM (Ptr (Allocation aid) off) (bp_get_ptrs bp v) ⇒
       FLOOKUP s'.vs_allocas aid = FLOOKUP s.vs_allocas aid) ⇒
    bp_ptr_sound_at (h ++ [(inst,s)])
      (bp_inst_origins (LENGTH h) bp inst origins) bp' s'
Proof
  rpt strip_tac >>
  imp_res_tac step_inst_ok_imp_not_phi >>
  rw[bp_ptr_sound_at_def] >>
  Cases_on `bp_inst_output inst = SOME v`
  >- (
    Cases_on `MEM inst.inst_opcode [DALLOCA; BUMP]`
    >- (
      `bp_get_ptrs bp' v = [ptr_from_alloca inst]` by
        gvs[bp_handle_inst_def, bp_get_ptrs_def, FLOOKUP_UPDATE] >>
      gvs[bp_inst_origins_def] >> irule bp_dynamic_root_matches >> simp[] >> metis_tac[]) >>
    `bp_get_ptrs bp v = []` by metis_tac[bp_inst_output_member] >>
    `inst_output inst = SOME v` by gvs[bp_inst_output_def] >>
    imp_res_tac inst_wf_outputs_some >>
    qpat_x_assum `bp_handle_inst _ _ = _`
      (strip_assume_tac o REWRITE_RULE [bp_handle_inst_def, LET_THM]) >>
    gvs[] >>
    Cases_on `inst.inst_opcode` >> gvs[LET_THM, bp_get_ptrs_def, FLOOKUP_UPDATE]
    >~ [`ALLOCA`] >- suspend "alloca"
    >~ [`ADD`] >- suspend "add"
    >~ [`SUB`] >- suspend "sub"
    >~ [`ASSIGN`] >- suspend "assign") >>
  `bp_get_ptrs bp' v = bp_get_ptrs bp v` by
    metis_tac[bp_handle_inst_other_var_proof] >>
  `¬MEM v inst.inst_outputs` by metis_tac[] >>
  simp[bp_inst_origins_def] >>
  `lookup_var v s' = lookup_var v s` by
    (irule step_inst_preserves_lookup >>
     qexistsl_tac [`ctx`, `fuel`, `inst`] >> simp[]) >>
  mp_tac (Q.SPECL [`h`, `[(inst,s)]`, `origins`, `bp`, `bp'`, `v`, `s`, `s'`]
    bp_ptr_sound_frame) >>
  impl_tac >- metis_tac[] >> simp[]
QED

Resume bp_handle_inst_sound_proof[alloca]:
  simp[bp_inst_origins_def] >>
  gvs[venomExecSemanticsTheory.step_inst_non_invoke,
      venomExecSemanticsTheory.step_inst_base_def,
      venomExecSemanticsTheory.exec_alloca_def,
      venomWfTheory.inst_wf_def] >>
  gvs[venomStateTheory.update_var_def,
      venomStateTheory.lookup_var_def, FLOOKUP_UPDATE] >>
  Cases_on `FLOOKUP s.vs_allocas inst.inst_id` >> gvs[] >>
  TRY (Cases_on `x` >> gvs[]) >>
  simp[ptr_from_alloca_def, ptr_matches_var_at_def, bp_root_base_def, FLOOKUP_UPDATE,
       venomStateTheory.lookup_var_def] >> metis_tac[]
QED

Resume bp_handle_inst_sound_proof[add]:
  simp[bp_inst_origins_def] >>
  gvs[venomExecSemanticsTheory.step_inst_non_invoke,
      venomExecSemanticsTheory.step_inst_base_def,
      venomExecSemanticsTheory.exec_pure2_def, AllCaseEqs(),
      venomWfTheory.inst_wf_def,
      venomStateTheory.update_var_def,
      venomStateTheory.lookup_var_def, venomStateTheory.eval_operand_def,
      FLOOKUP_UPDATE] >>
  BasicProvers.EVERY_CASE_TAC >>
  gvs[FLOOKUP_UPDATE, FIND_thm, bp_get_ptrs_def] >>
  irule bp_ptr_sound_map_witness >> simp[] >>
  qexistsl_tac [`bp`, `s`] >>
  first_assum (irule_at Any) >>
  simp[venomStateTheory.lookup_var_def, venomStateTheory.eval_operand_def] >>
  rpt strip_tac >>
  TRY (gvs[venomStateTheory.eval_operand_def, venomStateTheory.lookup_var_def]
       >> NO_TAC) >>
  (`∃aid off'. p = Ptr (Allocation aid) off'` by
    (Cases_on `p` >> Cases_on `a` >> metis_tac[])) >> gvs[] >>
  TRY (irule offset_by_ptr_matches) >>
  TRY (irule offset_by_none_ptr_matches) >>
  simp[venomStateTheory.lookup_var_def, FLOOKUP_UPDATE,
       wordsTheory.n2w_w2n] >>
  (* Remaining: ∃s_old v. arith ∧ allocas_eq ∧ ptr_matches_var ... v s_old
     Witness s_old := s; find v from ptr_matches_var assumption *)
  qexists_tac `s` >> first_assum (irule_at (Pos last)) >>
  gvs[venomStateTheory.lookup_var_def, venomStateTheory.eval_operand_def,
      wordsTheory.WORD_ADD_COMM]
QED

Resume bp_handle_inst_sound_proof[sub]:
  simp[bp_inst_origins_def] >>
  gvs[venomExecSemanticsTheory.step_inst_non_invoke,
      venomExecSemanticsTheory.step_inst_base_def,
      venomExecSemanticsTheory.exec_pure2_def, AllCaseEqs(),
      venomWfTheory.inst_wf_def,
      venomStateTheory.update_var_def,
      venomStateTheory.lookup_var_def, venomStateTheory.eval_operand_def,
      FLOOKUP_UPDATE] >>
  BasicProvers.EVERY_CASE_TAC >>
  gvs[FLOOKUP_UPDATE, FIND_thm, bp_get_ptrs_def] >>
  irule bp_ptr_sound_map_witness >> simp[] >>
  qexistsl_tac [`bp`, `s`] >>
  first_assum (irule_at Any) >>
  simp[venomStateTheory.lookup_var_def, venomStateTheory.eval_operand_def] >>
  rpt strip_tac >>
  TRY (gvs[venomStateTheory.eval_operand_def, venomStateTheory.lookup_var_def]
       >> NO_TAC) >>
  (`∃aid off'. p = Ptr (Allocation aid) off'` by
    (Cases_on `p` >> Cases_on `a` >> metis_tac[])) >> gvs[] >>
  TRY (irule sub_offset_by_ptr_matches) >>
  TRY (irule offset_by_none_ptr_matches) >>
  simp[venomStateTheory.lookup_var_def, FLOOKUP_UPDATE,
       wordsTheory.n2w_w2n] >>
  qexists_tac `s` >> first_assum (irule_at (Pos last)) >>
  gvs[venomStateTheory.lookup_var_def, venomStateTheory.eval_operand_def]
QED

Resume bp_handle_inst_sound_proof[assign]:
  simp[bp_inst_origins_def] >>
  fs[GSYM bp_get_ptrs_def] >>
  gvs[venomExecSemanticsTheory.step_inst_non_invoke,
      venomExecSemanticsTheory.step_inst_base_def, AllCaseEqs(),
      venomWfTheory.inst_wf_def,
      venomStateTheory.update_var_def,
      venomStateTheory.lookup_var_def, FLOOKUP_UPDATE,
      venomStateTheory.eval_operand_def] >>
  (* Case split op1: only Var src case has non-empty ptrs *)
  Cases_on `op1` >> gvs[bp_get_ptrs_def, FLOOKUP_UPDATE, FIND_thm] >>
  rename1 `Var src` >>
  gvs[venomStateTheory.eval_operand_def, GSYM bp_get_ptrs_def] >>
  (* bp_ptr_sound gives a matching pointer for src *)
  `∃p. MEM p (bp_get_ptrs bp src) ∧ ptr_matches_var_at h (origins src) p src s` by
    (fs[bp_ptr_sound_at_def] >> first_x_assum irule >>
     simp[venomStateTheory.lookup_var_def]) >>
  qexists_tac `p` >> simp[] >>
  irule ptr_matches_var_at_frame >>
  qexistsl_tac [`s`, `src`] >>
  simp[venomStateTheory.lookup_var_def, FLOOKUP_UPDATE]
QED

Finalise bp_handle_inst_sound_proof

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
   Block-level soundness.

   Hypotheses ensure per-step allocas preservation:
   - bb_well_formed bb (terminator is last; no post-terminator gap)
   - ALLOCA inst_ids are pairwise distinct
   - ALLOCA inst_ids don't collide with initial bp pointers
   - INVOKE preserves pre-existing alloca entries
   =================================================================== *)

(* offset_by / sub_offset_by preserve the allocation of a ptr *)
Theorem offset_by_alloc_id[local]:
  (∀p d a off. offset_by p d = Ptr a off ⇒
    ∃off'. p = Ptr a off') ∧
  (∀p d a off. sub_offset_by p d = Ptr a off ⇒
    ∃off'. p = Ptr a off')
Proof
  conj_tac >> (
    Cases_on `p` >> Cases_on `o'` >> Cases_on `d` >>
    simp[offset_by_def, sub_offset_by_def] >> rw[])
QED

(* All alloc_ids in bp_handle_inst output trace to input bp or an allocation root *)
Theorem bp_handle_inst_alloc_ids[local]:
  ∀bp inst c r v aid off.
    bp_handle_inst bp inst = (c, r) ∧
    MEM (Ptr (Allocation aid) off) (bp_get_ptrs r v) ⇒
    (∃w off'. MEM (Ptr (Allocation aid) off') (bp_get_ptrs bp w)) ∨
    (MEM inst.inst_opcode [ALLOCA; DALLOCA; BUMP] ∧ aid = inst.inst_id)
Proof
  rpt strip_tac >>
  reverse (Cases_on `bp_inst_output inst = SOME v`)
  >- (
    `bp_get_ptrs r v = bp_get_ptrs bp v` by
      (irule bp_handle_inst_other_var_proof >> metis_tac[]) >>
    disj1_tac >> metis_tac[]) >>
  (* v = out, the output variable. Case split on opcode. *)
  Cases_on `MEM inst.inst_opcode [ALLOCA; DALLOCA; BUMP]`
  >- (
    gvs[bp_handle_inst_def, bp_get_ptrs_def, FLOOKUP_UPDATE,
        ptr_from_alloca_def]) >>
  disj1_tac >>
  Cases_on `inst.inst_opcode = PHI`
  >- (
    fs[bp_handle_inst_def, bp_inst_output_def, venomInstTheory.inst_output_def] >>
    Cases_on `inst.inst_outputs` >> gvs[] >>
    Cases_on `t` >> gvs[LET_THM] >>
    Cases_on `v = h` >> gvs[] >>
    qpat_x_assum `MEM _ (bp_get_ptrs _ _)` mp_tac >>
    rw[bp_get_ptrs_def, FLOOKUP_UPDATE] >> fs[GSYM bp_get_ptrs_def] >>
    TRY (metis_tac[] >> NO_TAC) >>
    drule MEM_bp_normalize >> strip_tac >>
    Cases_on `p` >> gvs[ptr_base_def, MEM_FLAT, MEM_MAP] >>
    metis_tac[]) >>
  (* Non-ALLOCA: all ptrs in r trace back to bp.
     Strategy: unfold bp_handle_inst pair to extract r,
     then case-split on opcode *)
  fs[bp_handle_inst_def, bp_inst_output_def, venomInstTheory.inst_output_def] >>
  Cases_on `inst.inst_outputs` >> gvs[] >>
  Cases_on `t` >> gvs[] >>
  rename1 `inst.inst_outputs = [out]` >>
  (* Case split on opcode. Most give r = bp or bp|+(out,[]). *)
  Cases_on `inst.inst_opcode` >>
  gvs[bp_get_ptrs_def, FLOOKUP_UPDATE, ptr_from_alloca_def,
      MEM_MAP, MEM_nub, MEM_FLAT] >>
  fs[GSYM bp_get_ptrs_def] >>
  (* Close simple cases: r = bp, ptrs unchanged *)
  TRY (qexists_tac `out` >> qexists_tac `off` >>
       first_assum ACCEPT_TAC) >>
  (* ADD, SUB, ASSIGN, PHI: operand case splits *)
  BasicProvers.every_case_tac >>
  gvs[bp_get_ptrs_def, FLOOKUP_UPDATE, MEM_MAP,
      MEM_nub, MEM_FLAT] >>
  fs[GSYM bp_get_ptrs_def] >>
  TRY (imp_res_tac (CONJUNCT1 offset_by_alloc_id) >> metis_tac[]) >>
  TRY (imp_res_tac (CONJUNCT2 offset_by_alloc_id) >> metis_tac[]) >>
  TRY (imp_res_tac (GSYM (CONJUNCT1 offset_by_alloc_id)) >> metis_tac[]) >>
  imp_res_tac (GSYM (CONJUNCT2 offset_by_alloc_id)) >> metis_tac[]
QED

Definition bp_block_history_def:
  (bp_block_history fuel ctx [] s trace t <=> trace = [] /\ t = s) /\
  (bp_block_history fuel ctx (inst::insts) s trace t <=>
    ?s' suffix. step_inst fuel ctx inst s = OK s' /\
      trace = (inst,s)::suffix /\
      if insts = [] then t = s' /\ suffix = [] else
        bp_block_history fuel ctx insts
          (s' with vs_inst_idx := SUC s.vs_inst_idx) suffix t)
End

Theorem bp_process_block_sound_gen:
  ∀n fuel ctx bb s' bp0 s0 c0 bp' h origins.
    n + s0.vs_inst_idx = LENGTH bb.bb_instructions ∧
    bb_well_formed bb ∧
    bp_ptr_sound_at h origins bp0 s0 ∧
    bp_process_block bp0 (DROP s0.vs_inst_idx bb.bb_instructions) = (c0, bp') ∧
    exec_block fuel ctx bb s0 = OK s' ∧
    s0.vs_inst_idx ≤ LENGTH bb.bb_instructions ∧
    ALL_DISTINCT (FLAT (MAP (λi. i.inst_outputs)
      (DROP s0.vs_inst_idx bb.bb_instructions))) ∧
    (∀inst out. MEM inst (DROP s0.vs_inst_idx bb.bb_instructions) ∧
       MEM out inst.inst_outputs ⇒ bp_get_ptrs bp0 out = []) ∧
    (∀inst. MEM inst (DROP s0.vs_inst_idx bb.bb_instructions) ⇒ inst_wf inst) ∧
    (∀inst v aid off. MEM inst (DROP s0.vs_inst_idx bb.bb_instructions) ∧
       inst.inst_opcode = ALLOCA ∧
       MEM (Ptr (Allocation aid) off) (bp_get_ptrs bp0 v) ⇒
       aid ≠ inst.inst_id) ∧
    ALL_DISTINCT (MAP (λi. i.inst_id)
      (FILTER (λi. MEM i.inst_opcode [ALLOCA; DALLOCA; BUMP])
        (DROP s0.vs_inst_idx bb.bb_instructions))) ⇒
    ∃suffix. bp_block_history fuel ctx (DROP s0.vs_inst_idx bb.bb_instructions)
       s0 suffix s' ∧
       bp_ptr_sound_at (h ++ suffix)
         (bp_block_origins (DROP s0.vs_inst_idx bb.bb_instructions)
            (LENGTH h) bp0 origins) bp' s'
Proof
  Induct_on `n`
  >- (
    (* Base: n = 0, idx = LENGTH ⇒ DROP = [] ⇒ exec_block errors *)
    rpt strip_tac >>
    `s0.vs_inst_idx = LENGTH bb.bb_instructions` by decide_tac >>
    fs[DROP_LENGTH_TOO_LONG, bp_process_block_def,
       Once exec_block_def, venomInstTheory.get_instruction_def])
  >- (
  rpt strip_tac >>
  `s0.vs_inst_idx < LENGTH bb.bb_instructions` by decide_tac >>
  (* Decompose DROP = hd :: tl *)
  qabbrev_tac `inst = EL s0.vs_inst_idx bb.bb_instructions` >>
  `DROP s0.vs_inst_idx bb.bb_instructions =
     inst :: DROP (s0.vs_inst_idx + 1) bb.bb_instructions` by (
    simp[Abbr `inst`] >> irule rich_listTheory.DROP_EL_CONS >> simp[]) >>
  (* Decompose bp_process_block *)
  `∃c1 r1. bp_handle_inst bp0 inst = (c1, r1)` by metis_tac[pairTheory.PAIR] >>
  `∃c2. bp_process_block r1 (DROP (s0.vs_inst_idx + 1) bb.bb_instructions) = (c2, bp')` by (
    qpat_x_assum `bp_process_block bp0 _ = _` mp_tac >>
    ASM_REWRITE_TAC[] >> simp[bp_process_block_def] >>
    pairarg_tac >> fs[] >> pairarg_tac >> fs[] >> strip_tac >> gvs[] >>
    metis_tac[]) >>
  `c0 = (c1 ∨ c2)` by (
    qpat_x_assum `bp_process_block bp0 _ = _` mp_tac >>
    ASM_REWRITE_TAC[] >> simp[bp_process_block_def] >>
    pairarg_tac >> fs[] >> pairarg_tac >> fs[]) >>
  (* Establish MEM inst and inst_wf cheaply *)
  `inst = EL s0.vs_inst_idx bb.bb_instructions` by
    fs[Abbr `inst`] >>
  `MEM inst (DROP s0.vs_inst_idx bb.bb_instructions)` by (
    ASM_REWRITE_TAC[MEM]) >>
  `inst_wf inst` by metis_tac[] >>
  qpat_x_assum `DROP _ _ = _ :: _` kall_tac >>
  (* Pop IH and inst_eq to protect from simp, unfold exec_block *)
  qpat_x_assum `inst = _` (fn inst_eq =>
    qpat_x_assum `∀fuel ctx bb s' bp0 s0 c0 bp' h. _` (fn ih =>
      qpat_x_assum `exec_block _ _ _ _ = OK _` mp_tac >>
      PURE_ONCE_REWRITE_TAC [exec_block_def] >>
      PURE_REWRITE_TAC [venomInstTheory.get_instruction_def] >>
      PURE_ONCE_REWRITE_TAC [GSYM inst_eq] >>
      simp[] >> strip_tac >>
      assume_tac ih >> assume_tac inst_eq)) >>
  (* Case split on step_inst result *)
  qpat_x_assum `(case step_inst _ _ _ _ of _ => _) = OK _` mp_tac >>
  Cases_on `step_inst fuel ctx inst s0`
  >- (
    (* OK case *)
    rename1 `step_inst _ _ inst s0 = OK s1` >>
    REWRITE_TAC[venomExecSemanticsTheory.exec_result_case_def] >>
    strip_tac >>
    Cases_on `is_terminator inst.inst_opcode`
    >- suspend "terminator"
    >- suspend "non_terminator")
  (* Non-OK cases: case_def gives Halt/Abort/IntRet/Error = OK → F *)
  >> SIMP_TAC bool_ss [venomExecSemanticsTheory.exec_result_case_def,
                        GSYM venomExecSemanticsTheory.exec_result_distinct])
QED

(* INVOKE preserves caller's vs_allocas: merge_callee_state keeps caller's,
   bind_outputs only does update_var which doesn't touch vs_allocas. *)
Theorem step_inst_invoke_preserves_allocas[local]:
  ∀fuel ctx inst s s'.
    step_inst fuel ctx inst s = OK s' ∧
    inst.inst_opcode = INVOKE ⇒
    s'.vs_allocas = s.vs_allocas
Proof
  rpt strip_tac >>
  gvs[Once venomExecSemanticsTheory.step_inst_def, AllCaseEqs()] >>
  gvs[venomExecSemanticsTheory.bind_outputs_def, AllCaseEqs()] >>
  Cases_on `ret.iret_adopt_fmp` >>
  gvs[foldl_update_var_allocas,
      venomExecSemanticsTheory.adopt_return_fmp_def,
      venomExecSemanticsTheory.merge_callee_state_def]
QED

Theorem is_terminator_not_alloca_invoke[local]:
  ∀opc. is_terminator opc ⇒ opc ≠ ALLOCA ∧ opc ≠ INVOKE
Proof
  Cases >> simp[venomInstTheory.is_terminator_def]
QED

Resume bp_process_block_sound_gen[terminator]:
  RULE_ASSUM_TAC BETA_RULE >>
  qpat_x_assum `(if is_terminator _ then _ else _) = OK _` mp_tac >>
  ASM_REWRITE_TAC[] >>
  Cases_on `s1.vs_halted` >> simp[] >> strip_tac >>
  `s0.vs_inst_idx + 1 = LENGTH bb.bb_instructions` by (
    `s0.vs_inst_idx = PRE (LENGTH bb.bb_instructions)` by (
      qpat_assum `bb_well_formed _`
        (strip_assume_tac o REWRITE_RULE[bb_well_formed_def]) >>
      first_x_assum irule >>
      gvs[markerTheory.Abbrev_def]) >>
    pop_assum mp_tac >>
    qpat_assum `_ < LENGTH _` mp_tac >> DECIDE_TAC) >>
  imp_res_tac (REWRITE_RULE [] rich_listTheory.DROP_LENGTH_NIL_rwt) >>
  qpat_x_assum `bp_process_block r1 _ = _` mp_tac >>
  ASM_REWRITE_TAC[] >> simp[bp_process_block_def] >>
  strip_tac >>
  (* Establish allocas preservation BEFORE VAR_EQ_TAC eliminates s1 *)
  `s1.vs_allocas = s0.vs_allocas` by
    metis_tac[step_inst_allocas, is_terminator_not_alloca_invoke] >>
  `DROP s0.vs_inst_idx bb.bb_instructions = [inst]` by
    metis_tac[rich_listTheory.DROP_EL_CONS] >>
  qexists_tac `[(inst,s0)]` >>
  qpat_assum `DROP _ _ = [inst]` SUBST1_TAC >> conj_tac
  >- (simp[Once bp_block_history_def] >> metis_tac[]) >>
  REWRITE_TAC[bp_block_origins_def] >>
  qspecl_then [`h`, `origins`, `bp0`, `inst`, `c1`, `bp'`, `fuel`, `ctx`, `s0`, `s'`]
    mp_tac bp_handle_inst_sound_proof >>
  impl_tac >- metis_tac[] >> simp[]
QED

(* After bp_handle_inst, output ptrs for other instructions stay empty. *)
Theorem bp_handle_inst_output_ptrs_tail[local]:
  ∀bp0 inst c r insts i out.
    bp_handle_inst bp0 inst = (c, r) ∧
    ALL_DISTINCT (FLAT (MAP (λi. i.inst_outputs) (inst :: insts))) ∧
    MEM i insts ∧ MEM out i.inst_outputs ∧
    (∀j out. MEM j (inst :: insts) ∧ MEM out j.inst_outputs ⇒
       bp_get_ptrs bp0 out = []) ⇒
    bp_get_ptrs r out = []
Proof
  rpt strip_tac >>
  (* out ∉ inst.inst_outputs from ALL_DISTINCT FLAT *)
  `¬MEM out inst.inst_outputs` by (
    CCONTR_TAC >> gvs[] >>
    qpat_x_assum `ALL_DISTINCT _` mp_tac >>
    simp[ALL_DISTINCT_APPEND, MEM_FLAT, MEM_MAP] >>
    metis_tac[]) >>
  `bp_inst_output inst ≠ SOME out` by metis_tac[bp_inst_output_member] >>
  `bp_get_ptrs r out = bp_get_ptrs bp0 out` by
    metis_tac[bp_handle_inst_other_var_proof] >>
  ASM_REWRITE_TAC[] >>
  first_x_assum irule >> simp[MEM] >> metis_tac[]
QED

Theorem bp_ptr_sound_inst_idx[local]:
  ∀h origins bp s n.
    bp_ptr_sound_at h origins bp (s with vs_inst_idx := n) ⇔
    bp_ptr_sound_at h origins bp s
Proof
  simp[bp_ptr_sound_at_def, venomStateTheory.lookup_var_def] >>
  `∀h root_event p v s n. ptr_matches_var_at h root_event p v (s with vs_inst_idx := n) ⇔
         ptr_matches_var_at h root_event p v s` by (
    rpt gen_tac >> Cases_on `p` >> Cases_on `a` >>
    simp[ptr_matches_var_at_def, bp_root_base_def, venomStateTheory.lookup_var_def]) >>
  simp[GSYM venomStateTheory.lookup_var_def]
QED

(* ALLOCA freshness: after bp_handle_inst, remaining ALLOCAs still don't
   collide with tracked pointer aids in r. *)
Theorem bp_handle_inst_alloca_freshness_tail[local]:
  ∀bp0 inst c r insts inst' v aid off.
    bp_handle_inst bp0 inst = (c, r) ∧
    (∀i v aid off. MEM i (inst :: insts) ∧ i.inst_opcode = ALLOCA ∧
       MEM (Ptr (Allocation aid) off) (bp_get_ptrs bp0 v) ⇒
       aid ≠ i.inst_id) ∧
    ALL_DISTINCT (MAP (λi. i.inst_id)
      (FILTER (λi. MEM i.inst_opcode [ALLOCA; DALLOCA; BUMP]) (inst :: insts))) ∧
    MEM inst' insts ∧ inst'.inst_opcode = ALLOCA ∧
    MEM (Ptr (Allocation aid) off) (bp_get_ptrs r v) ⇒
    aid ≠ inst'.inst_id
Proof
  rpt strip_tac >>
  (* Use bp_handle_inst_alloc_ids to trace aid back *)
  drule_all bp_handle_inst_alloc_ids >>
  strip_tac >>
  pop_assum strip_assume_tac
  >- (
    (* Case (a): aid comes from bp_get_ptrs bp0 w for some w *)
    qpat_assum `!i v' aid' off'. MEM i (inst :: insts) /\ _ ==> aid' <> _`
      (qspecl_then [`inst'`, `w`, `aid`, `off'`] mp_tac) >>
    (impl_tac >- ASM_REWRITE_TAC[MEM]) >>
    strip_tac >> first_assum ACCEPT_TAC)
  >- (
    (* Case (b): this instruction is an allocation root. *)
    gvs[] >>
    qpat_x_assum `ALL_DISTINCT _` mp_tac >>
    SIMP_TAC bool_ss [FILTER, MAP, ALL_DISTINCT] >>
    strip_tac >>
    CCONTR_TAC >> gvs[] >>
    qpat_x_assum `¬MEM _ _` mp_tac >>
    REWRITE_TAC[] >>
    SIMP_TAC bool_ss [MEM_MAP, MEM_FILTER] >>
    qexists_tac `inst'` >> ASM_REWRITE_TAC[MEM])
QED

Resume bp_process_block_sound_gen[non_terminator]:
  RULE_ASSUM_TAC BETA_RULE >>
  qpat_x_assum `(if _ then _ else _) = OK _` mp_tac >>
  ASM_REWRITE_TAC[] >> strip_tac >>
  (* Alloca preservation for this step *)
  `∀v aid off. MEM (Ptr (Allocation aid) off) (bp_get_ptrs bp0 v) ⇒
     FLOOKUP s1.vs_allocas aid = FLOOKUP s0.vs_allocas aid` by (
    rpt strip_tac >>
    Cases_on `inst.inst_opcode = INVOKE`
    >- (drule_all step_inst_invoke_preserves_allocas >> simp[])
    >- (
      `inst.inst_opcode = ALLOCA ⇒ aid ≠ inst.inst_id` by metis_tac[] >>
      metis_tac[step_inst_alloca_flookup])) >>
  `bp_ptr_sound_at (h ++ [(inst,s0)])
     (bp_inst_origins (LENGTH h) bp0 inst origins) r1 s1` by (
    qspecl_then [`h`, `origins`, `bp0`, `inst`, `c1`, `r1`, `fuel`, `ctx`, `s0`, `s1`]
      mp_tac bp_handle_inst_sound_proof >>
    impl_tac >- metis_tac[] >> simp[]) >>
  (* Unwrap Abbrev without VAR_EQ_TAC (which hangs with this assumption set) *)
  qpat_x_assum `Abbrev (inst = _)`
    (assume_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  (* DROP decomposition *)
  `DROP s0.vs_inst_idx bb.bb_instructions =
   inst :: DROP (s0.vs_inst_idx + 1) bb.bb_instructions` by (
    `DROP s0.vs_inst_idx bb.bb_instructions =
     EL s0.vs_inst_idx bb.bb_instructions ::
     DROP (s0.vs_inst_idx + 1) bb.bb_instructions` suffices_by
      ASM_REWRITE_TAC[] >>
    irule rich_listTheory.DROP_EL_CONS >> DECIDE_TAC) >>
  (* Apply IH *)
  qpat_x_assum `!fuel ctx bb s' bp0 s0 c0 bp' h origins. _` (
    qspecl_then [`fuel`, `ctx`, `bb`, `s'`, `r1`,
      `s1 with vs_inst_idx := SUC s0.vs_inst_idx`,
      `c2`, `bp'`, `h ++ [(inst,s0)]`,
      `bp_inst_origins (LENGTH h) bp0 inst origins`] mp_tac) >>
  RULE_ASSUM_TAC (PURE_REWRITE_RULE [arithmeticTheory.ADD1]) >>
  SIMP_TAC pure_ss [venomStateTheory.venom_state_accfupds, combinTheory.K_THM, arithmeticTheory.ADD1] >>
  impl_tac
  >- (
    conj_tac >- DECIDE_TAC >>           (* 1 *)
    conj_tac >- (first_assum ACCEPT_TAC) >> (* 2 *)
    conj_tac >- ASM_REWRITE_TAC[bp_ptr_sound_inst_idx] >> (* 3 *)
    conj_tac >- (first_assum ACCEPT_TAC) >> (* 4 *)
    conj_tac >- (first_assum ACCEPT_TAC) >> (* 5 *)
    conj_tac >- DECIDE_TAC >>           (* 6 *)
    conj_tac >- (                        (* 7 *)
      qpat_x_assum `ALL_DISTINCT (FLAT (MAP _ (DROP s0.vs_inst_idx _)))` mp_tac >>
      qpat_x_assum `DROP _ _ = _ :: _`
        (fn eq => PURE_REWRITE_TAC [eq]) >>
      REWRITE_TAC[MAP, FLAT, ALL_DISTINCT_APPEND] >> metis_tac[]) >>
    conj_tac >- (                        (* 8 *)
      rpt strip_tac >>
      mp_tac bp_handle_inst_output_ptrs_tail >>
      DISCH_THEN (qspecl_then [`bp0`, `inst`, `c1`, `r1`,
        `DROP (s0.vs_inst_idx + 1) bb.bb_instructions`,
        `inst'`, `out`] mp_tac) >>
      (impl_tac >- (
        rpt conj_tac >| [
          first_assum ACCEPT_TAC,
          qpat_assum `ALL_DISTINCT (FLAT (MAP _ (DROP s0.vs_inst_idx _)))` mp_tac >>
          qpat_assum `DROP _ _ = _ :: _`
            (fn eq => PURE_ONCE_REWRITE_TAC [eq]) >>
          DISCH_TAC >> first_assum ACCEPT_TAC,
          first_assum ACCEPT_TAC, first_assum ACCEPT_TAC,
          metis_tac[MEM]
        ])) >>
      DISCH_TAC >> first_assum ACCEPT_TAC) >>
    conj_tac >- (                        (* 10: inst_wf *)
      rpt strip_tac >>
      qpat_assum `!i. MEM i (DROP s0.vs_inst_idx _) ==> _`
        (qspec_then `inst'` mp_tac) >>
      (impl_tac >- (
        qpat_x_assum `DROP _ _ = _ :: _`
          (fn eq => PURE_REWRITE_TAC [eq]) >>
        REWRITE_TAC[MEM] >> ASM_REWRITE_TAC[])) >>
      strip_tac >> ASM_REWRITE_TAC[]) >>
    conj_tac >- (                        (* 11: alloca freshness *)
      rpt gen_tac >> strip_tac >>
      qpat_assum `DROP _ _ = _ :: _`
        (fn eq => RULE_ASSUM_TAC (PURE_ONCE_REWRITE_RULE [eq])) >>
      mp_tac (Q.SPECL [`bp0`, `inst`, `c1`, `r1`,
        `DROP (s0.vs_inst_idx + 1) bb.bb_instructions`,
        `inst'`, `v`, `aid`, `off`]
        bp_handle_inst_alloca_freshness_tail) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      DISCH_TAC >> first_assum ACCEPT_TAC) >>
    qpat_x_assum `ALL_DISTINCT (MAP _ (FILTER _ (DROP s0.vs_inst_idx _)))` mp_tac >>
    qpat_x_assum `DROP _ _ = _ :: _`
      (fn eq => PURE_REWRITE_TAC [eq]) >>
    simp[COND_RAND] >> IF_CASES_TAC >> simp[]) >>
  strip_tac >>
  qexists_tac `(inst,s0)::suffix` >> conj_tac
  >- (
    `DROP (s0.vs_inst_idx + 1) bb.bb_instructions <> []` by (
      strip_tac >>
      `s0.vs_inst_idx = PRE (LENGTH bb.bb_instructions)` by
        (fs[DROP_EQ_NIL] >> decide_tac) >>
      qpat_x_assum `bb_well_formed _` mp_tac >>
      simp[bb_well_formed_def] >>
      metis_tac[LAST_EL]) >>
    qpat_assum `DROP _ _ = inst :: _` SUBST1_TAC >>
    simp[Once bp_block_history_def, arithmeticTheory.ADD1] >>
    metis_tac[]) >>
  qpat_x_assum `bp_ptr_sound_at ((h ++ _) ++ _) _ _ _` mp_tac >>
  qpat_assum `DROP _ _ = inst :: _` (fn eq => REWRITE_TAC [eq]) >>
  qpat_assum `bp_handle_inst bp0 inst = (c1,r1)` (fn eq =>
    simp_tac bool_ss [eq, pairTheory.SND, GSYM APPEND_ASSOC, APPEND,
      LENGTH_APPEND, LENGTH, arithmeticTheory.ADD_CLAUSES,
      arithmeticTheory.ADD1, bp_block_origins_def])
QED

Finalise bp_process_block_sound_gen[local];

Theorem bp_process_block_sound:
  ∀h origins bp bb c bp' fuel ctx s s'.
    bp_ptr_sound_at h origins bp s ∧
    bp_process_block bp bb.bb_instructions = (c, bp') ∧
    exec_block fuel ctx bb s = OK s' ∧
    s.vs_inst_idx = 0 ∧
    bb_well_formed bb ∧
    (∀inst. MEM inst bb.bb_instructions ⇒ inst_wf inst) ∧
    ALL_DISTINCT (FLAT (MAP (λi. i.inst_outputs) bb.bb_instructions)) ∧
    (∀inst out. MEM inst bb.bb_instructions ∧ MEM out inst.inst_outputs ⇒
                bp_get_ptrs bp out = []) ∧
    (∀inst v aid off. MEM inst bb.bb_instructions ∧
       inst.inst_opcode = ALLOCA ∧
       MEM (Ptr (Allocation aid) off) (bp_get_ptrs bp v) ⇒
       aid ≠ inst.inst_id) ∧
    ALL_DISTINCT (MAP (λi. i.inst_id)
      (FILTER (λi. MEM i.inst_opcode [ALLOCA; DALLOCA; BUMP]) bb.bb_instructions)) ⇒
    ∃suffix. bp_block_history fuel ctx bb.bb_instructions s suffix s' ∧
      bp_ptr_sound_at (h ++ suffix)
        (bp_block_origins bb.bb_instructions (LENGTH h) bp origins) bp' s'
Proof
  rpt strip_tac >>
  qspecl_then [`LENGTH bb.bb_instructions`, `fuel`, `ctx`, `bb`,
    `s'`, `bp`, `s`, `c`, `bp'`, `h`, `origins`] mp_tac bp_process_block_sound_gen >>
  fs[] >> metis_tac[]
QED

(* ===================================================================
   PHIs: soundness across eval_phis.

   step_inst fails on a PHI, so the block-level theorem only covers
   blocks entered past their PHI prefix.  At block entry, each PHI output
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
  qabbrev_tac `ps = bp_get_ptrs bp out ++
     FLAT (MAP (bp_get_ptrs bp) (MAP SND (phi_pairs inst.inst_operands)))` >>
  `MEM p ps` by
    (simp[Abbr `ps`, MEM_FLAT, MEM_MAP, PULL_EXISTS] >> disj2_tac >>
     gvs[MEM_MAP] >> metis_tac[]) >>
  `bp_normalize ps ≠ []` by (strip_tac >> gvs[bp_normalize_eq_nil]) >>
  `bp_get_ptrs bp out = bp_normalize ps` by
    (qpat_x_assum `FST _ = F` mp_tac >>
     simp[bp_handle_inst_def, bp_inst_output_def, LET_THM] >>
     fs[markerTheory.Abbrev_def] >>
     simp[bp_get_ptrs_def, FLOOKUP_UPDATE]) >>
  metis_tac[bp_normalize_covers]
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
  Cases_on `bp_inst_output inst` >> gvs[bp_handle_inst_def] >>
  `MEM x (inst_defs inst)` by metis_tac[bp_inst_output_member, inst_defs_def] >>
  Cases_on `inst.inst_opcode` >> gvs[SUBSET_DEF] >>
  BasicProvers.EVERY_CASE_TAC >> rw[SUBSET_DEF] >> simp[]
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
  (* Key: bp_get_ptrs bp_i out = [] since out ∉ FDOM bp_i *)
  `bp_get_ptrs bp1 out = []` by simp[bp_get_ptrs_def, FLOOKUP_DEF] >>
  `bp_get_ptrs bp2 out = []` by simp[bp_get_ptrs_def, FLOOKUP_DEF] >>
  (* Rewrite operand bp_get_ptrs to use bp2 everywhere.
     inst_uses gives all operand vars; EVERY says they're ≠ out. *)
  `!v. MEM v (inst_uses inst) ==> bp_get_ptrs bp1 v = bp_get_ptrs bp2 v` by
    metis_tac[EVERY_MEM] >>
  (* Now expand bp_handle_inst and case-split on opcode *)
  qpat_x_assum `bp_handle_inst bp1 _ = _` mp_tac >>
  qpat_x_assum `bp_handle_inst bp2 _ = _` mp_tac >>
  rewrite_tac[bp_handle_inst_def] >>
  asm_rewrite_tac[] >>
  simp_tac std_ss [LET_THM] >> BETA_TAC >>
  Cases_on `inst.inst_opcode` >> gvs[] >>
  rpt strip_tac >> gvs[] >>
  (* ALLOCA: result independent of bp *)
  TRY (gvs[bp_get_ptrs_def, FLOOKUP_UPDATE] >> NO_TAC) >>
  (* ADD/SUB/ASSIGN: use operand bp_get_ptrs agreement *)
  TRY (
    BasicProvers.EVERY_CASE_TAC >> gvs[bp_get_ptrs_def, FLOOKUP_UPDATE] >>
    gvs[inst_uses_def, operand_vars_def, operand_var_def] >> NO_TAC) >>
  (* PHI: the operand vars are uses *)
  `MAP (bp_get_ptrs bp1) (MAP SND (phi_pairs inst.inst_operands)) =
   MAP (bp_get_ptrs bp2) (MAP SND (phi_pairs inst.inst_operands))` by
    (irule MAP_CONG >> simp[] >> rpt strip_tac >>
     first_x_assum irule >>
     simp[inst_uses_def] >> metis_tac[phi_pairs_mem_operand_vars]) >>
  gvs[] >> rw[bp_get_ptrs_def, FLOOKUP_UPDATE] >>
  gvs[GSYM bp_get_ptrs_def]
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
  Cases_on `inst.inst_opcode` >> gvs[]
QED

(* ===================================================================
   Completeness.

   Once an instruction is stable (its transfer function changes nothing),
   its output holds the pointers its transfer function computes.  So every
   variable derived from an allocation through stable instructions lists
   that allocation.  A pass that reports no change leaves every instruction
   of the blocks it visits stable.
   =================================================================== *)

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
  rpt strip_tac >>
  Cases_on `bp_handle_inst bp inst` >> gvs[] >>
  Cases_on `bp_inst_output inst = SOME v`
  >- (qpat_x_assum `bp_handle_inst _ _ = _` mp_tac >>
      simp[bp_handle_inst_def, LET_THM] >> rw[] >> gvs[]) >>
  irule bp_handle_inst_other_var_proof >> metis_tac[]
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
  simp[bp_handle_inst_def, LET_THM] >>
  Cases_on `bp_inst_output inst` >> simp[] >>
  Cases_on `inst.inst_opcode` >> simp[bp_get_ptrs_update] >>
  BasicProvers.EVERY_CASE_TAC >> gvs[bp_get_ptrs_update] >>
  rw[] >> gvs[bp_get_ptrs_update]
QED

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
       LET_THM, bp_get_ptrs_update, ptr_from_alloca_def] >>
  TRY (qmatch_goalsub_abbrev_tac `bp_normalize ps` >>
      `MEM (Ptr a off) ps` by
        (simp[Abbr `ps`, MEM_FLAT, MEM_MAP, PULL_EXISTS] >> disj2_tac >>
         gvs[MEM_MAP] >> metis_tac[]) >>
      `bp_normalize ps ≠ []` by (strip_tac >> gvs[bp_normalize_eq_nil]) >>
      simp[bp_get_ptrs_update] >>
      drule bp_normalize_covers >> strip_tac >> gvs[ptr_base_def] >>
      metis_tac[] >> NO_TAC) >>
  simp[MEM_MAP, PULL_EXISTS] >>
  metis_tac[offset_by_same_alloc, sub_offset_by_same_alloc]
QED
