(* Reassemble a dynamic array's statement-state relation after the two stores. *)
Theory bodyAppendLocalStore
Ancestors
  valueInfMemory[qualified]
  appendMemoryRel placeStore loweringPosts exprLoweringProps
  vyperState[qualified,ignore_grammar] vyperValue vyperTyping
  vyperAST valueEncoding valueEncodingDefs valueEncodingTyping valueEncodingProps
  venomState venomMemProps words list arithmetic finite_map

Theorem append_local_word_store_bytes_outside:
  off < b \/ b+32*(1+cap) <= off ==>
  n < cap ==>
  mem_bytes_at off 1
    (mstore b (n2w (n+1)) (mstore (b+32*(1+n)) w s)).vs_memory =
  mem_bytes_at off 1 s.vs_memory
Proof
  strip_tac >> strip_tac >>
  `mem_bytes_at off 1
      (mstore b (n2w (n+1)) (mstore (b+32*(1+n)) w s)).vs_memory =
   mem_bytes_at off 1 (mstore (b+32*(1+n)) w s).vs_memory` by
    (irule mstore_mem_bytes_at_disjoint >> decide_tac) >>
  pure_asm_rewrite_tac[] >> irule mstore_mem_bytes_at_disjoint >> decide_tac
QED

Theorem append_local_word_store_state:
  stmt_state_rel H ctx func cenv cx es s /\
  write_place cx (MemoryPlace id []) (ArrayV (DynArrayV (vs ++ [v]))) es = (INL (),ff) /\
  lookup_scopes id es.scopes = SOME entry /\
  entry.type = ArrayTV tv (Dynamic cap) /\
  entry.value = ArrayV (DynArrayV vs) /\
  FLOOKUP cenv.ce_vars id = SOME (PtrVar (Var p) sz) /\
  lookup_var p s = SOME bp /\
  well_formed_type_value (ArrayTV tv (Dynamic cap)) /\
  value_has_type (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV vs)) /\
  value_has_type tv v /\
  val_in_memory (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV vs))
    (w2n bp) s.vs_memory /\ type_memory_size tv = 32 /\ LENGTH vs < cap /\
  val_in_memory tv v (w2n bp+32*(1+LENGTH vs))
    (mstore (w2n bp+32*(1+LENGTH vs)) w s).vs_memory ==>
  stmt_state_rel H ctx func cenv cx ff
    (mstore (w2n bp) (n2w (LENGTH vs+1))
      (mstore (w2n bp+32*(1+LENGTH vs)) w s))
Proof
  strip_tac >>
  `all_have_type tv vs` by fs[value_has_type_def] >>
  `val_wf (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV vs))` by
    drule_all_then ACCEPT_TAC (cj 1 valueInfMemoryTheory.typed_value_in_memory_wf) >>
  `elems_val_wf vs tv /\ val_wf tv v` by
    (conj_tac >- fs[val_wf_def] >>
     drule_all_then ACCEPT_TAC (cj 1 valueInfMemoryTheory.typed_value_in_memory_wf)) >>
  drule_all_then assume_tac append_memory_word_representation >>
  qmatch_goalsub_abbrev_tac `stmt_state_rel H ctx func cenv cx ff out` >>
  `out = s with vs_memory := out.vs_memory` by
    simp_tac (srw_ss()) [Abbr `out`, mstore_def, LET_THM] >>
  pop_assum SUBST1_TAC >>
  irule place_store_memory_state >>
  conj_tac >- simp_tac (srw_ss()) [Abbr `out`, LENGTH_mstore_eq] >>
  qexistsl_tac [`bp`, `es`, `entry`, `id`, `0`, `p`, `[]`, `sz`,
                `ArrayTV tv (Dynamic cap)`, `ArrayV (DynArrayV (vs ++ [v]))`] >>
  qpat_assum `entry.type = ArrayTV _ _` (PURE_REWRITE_TAC o single) >>
  qpat_assum `entry.value = ArrayV _` (PURE_REWRITE_TAC o single) >>
  simp[mem_path_offset_def, value_has_type_def, all_have_type_EVERY,
       EVERY_APPEND] >>
  reverse conj_tac >- fs[all_have_type_EVERY] >>
  gen_tac >> disch_tac >>
  qunabbrev_tac `out` >>
  sym_tac >> irule append_local_word_store_bytes_outside >>
  qexists_tac `cap` >> simp[] >> gvs[type_memory_size_def] >> decide_tac
QED
