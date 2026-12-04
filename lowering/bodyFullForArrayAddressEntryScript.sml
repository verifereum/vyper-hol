(* A no-write address calculation preserves the iterator entry frame. *)
Theory bodyFullForArrayAddressEntry
Ancestors
  typedMemoryCopy bodyPtrDefs assignTuplePtrCopyLen loweringStateRelDefs
  loweringPosts ptrDiscipline venomState compileEnv venomInst option

Theorem for_nonslot_array_address_entry_frame:
  typed_copy_state_frame sa 0 0 s sCopy /\
  sCopy.vs_memory = s.vs_memory /\
  tnCopy.t_mem = tn.t_mem /\ tnCopy.t_imm = tn.t_imm /\
  tnCopy.t_stor = tn.t_stor /\ tnCopy.t_trans = tn.t_trans /\
  (!p. not_fresh_at sa p ==>
       FLOOKUP GCopy p = FLOOKUP G p /\
       op_taint tnCopy (Var p) = op_taint tn (Var p)) /\
  (!p. op_taint tn (Var p) = {} ==> op_taint tnCopy (Var p) = {}) /\
  local_ptrs_reserved c sa /\ return_buf_frame d c sa s ==>
  sCopy.vs_allocas = s.vs_allocas /\
  (!p. not_fresh_at sa p ==> lookup_var p sCopy = lookup_var p s) /\
  (!p sz. not_fresh_at sa p /\ ptr_covers G tn p s sz ==>
          ptr_covers GCopy tnCopy p sCopy sz) /\
  (!D. ghost_inv_at D lo d c cx es G tn s ==>
       ghost_inv_at D lo d c cx es GCopy tnCopy sCopy)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `typed_copy_state_frame _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [typed_copy_state_frame_def]) >>
  qpat_x_assum `(sCopy with <|vs_vars := _; vs_memory := _; vs_prev_bb := _;
      vs_current_bb := _; vs_inst_idx := _|>) = s`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [venom_state_component_equality]) >>
  `!p sz. not_fresh_at sa p /\ ptr_covers G tn p s sz ==>
          ptr_covers GCopy tnCopy p sCopy sz` by
    (rpt strip_tac >> irule ptr_covers_lookup_frame >>
     qexistsl_tac [`G`,`s`,`tn`] >> simp[]) >>
  simp[] >> gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS o REWRITE_RULE [ghost_inv_at_def]) >>
  `return_buf_ptr d c GCopy tnCopy sCopy` by
    (Cases_on `d` >- simp[return_buf_ptr_def] >>
     rename1 `return_buf_ptr (SOME rb) _ _ _ _` >> PairCases_on `rb` >>
     qpat_x_assum `return_buf_frame (SOME _) c sa s`
       (strip_assume_tac o REWRITE_RULE [return_buf_frame_def]) >>
     qpat_x_assum `return_buf_ptr (SOME _) c G tn s`
       (strip_assume_tac o REWRITE_RULE [return_buf_ptr_def]) >>
     fs[] >> simp[return_buf_ptr_def] >> metis_tac[]) >>
  `stor_taint_ok_at D tnCopy sCopy` by
    (qpat_assum `stor_taint_ok_at D tn s`
       (mp_tac o REWRITE_RULE [stor_taint_ok_at_def]) >> simp[stor_taint_ok_at_def]) >>
  `allocas_from lo sCopy` by
    (qpat_assum `allocas_from lo s`
       (mp_tac o REWRITE_RULE [allocas_from_def]) >> simp[allocas_from_def]) >>
  qpat_x_assum `local_ptrs_reserved c sa`
    (strip_assume_tac o REWRITE_RULE [local_ptrs_reserved_def]) >>
  (* Empty taint is preserved even if the return PC is not reserved. *)
  simp[ghost_inv_at_def] >> rpt gen_tac >> strip_tac >>
  qpat_assum `!n1 n2 p sz1 sz2. FLOOKUP c.ce_vars n1 = _ ==> _`
    (drule_then strip_assume_tac) >>
  qpat_assum `!name entry p sz. lookup_scopes name es.scopes = _ /\ _ ==> _`
    (drule_all_then strip_assume_tac) >> simp[]
QED
