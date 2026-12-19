Theory bodyFullAbiDecodeInputOrigin
Ancestors
  loweringStateRelDefs loweringPosts exprLoweringProps bodyPtrDefs
  abiArgsLabelBoundary stateRelProj compileEnv ptrDiscipline venomState finite_map words

(* The input interval can belong either to an older allocation or to a live
   local region.  Transport needs only inclusion of the old allocation
   entries and equality of the reserved local pointer variables. *)
Theorem abi_decode_input_origin_transport:
  !ce start t s output_id scopes (input_word:256 word) (input_bytes:8 word list).
    local_ptrs_reserved ce start /\
    (!x. not_fresh_at start x ==> lookup_var x t = lookup_var x s) /\
    (!aid ib isz. aid < output_id /\
      FLOOKUP s.vs_allocas aid = SOME (ib,isz) ==>
      FLOOKUP t.vs_allocas aid = SOME (ib,isz)) /\
    ((?aid ib isz.
        aid < output_id /\ FLOOKUP s.vs_allocas aid = SOME (ib,isz) /\
        ib <= w2n input_word /\
        w2n input_word + LENGTH input_bytes <= ib + isz) \/
     (?name ib isz.
        local_region ce scopes s name ib isz /\
        ib <= w2n input_word /\
        w2n input_word + LENGTH input_bytes <= ib + isz)) ==>
    ((?aid ib isz.
        aid < output_id /\ FLOOKUP t.vs_allocas aid = SOME (ib,isz) /\
        ib <= w2n input_word /\
        w2n input_word + LENGTH input_bytes <= ib + isz) \/
     (?name ib isz.
        local_region ce scopes t name ib isz /\
        ib <= w2n input_word /\
        w2n input_word + LENGTH input_bytes <= ib + isz))
Proof
  rpt gen_tac >> strip_tac
  >- (disj1_tac >> metis_tac[]) >>
  disj2_tac >> qexistsl_tac [`name`, `ib`, `isz`] >> simp[] >>
  `!name entry p sz.
     lookup_scopes name scopes = SOME entry /\
     FLOOKUP ce.ce_vars name = SOME (PtrVar (Var p) sz) ==>
     lookup_var p t = lookup_var p s`
    by metis_tac[local_ptrs_reserved_def] >>
  drule local_region_lookup_cong >> metis_tac[]
QED

Theorem abi_decode_input_site_bound:
  expr_post H ctx fn ce cx e es0 sa sb s0 es (BytesV bs) (Var data) s /\
  expr_type e = BaseT (BytesT (Dynamic n)) /\
  evaluate_type (get_tenv cx) (expr_type e) = SOME (BaseTV (BytesT (Dynamic n))) /\
  ptr_covers G tn data s (32 + LENGTH bs) /\
  ghost_sites_placed ctx G s /\
  FLOOKUP Gs input = FLOOKUP G data ==>
  ?ib isz. FLOOKUP Gs input = SOME (ib,isz) /\ 0 < isz /\ ib + isz < 2 ** 254
Proof
  strip_tac >>
  `post_value_type ce e = expr_type e` by
    (irule post_value_type_bytestring >> simp[is_bytestring_type_def]) >>
  fs[expr_post_def, ptr_covers_def] >>
  rename1 `FLOOKUP G data = SOME (ib,isz)` >>
  `eval_operand (Var data) s = SOME w` by simp[eval_operand_def] >>
  `evaluate_type (get_tenv cx) (BaseT (BytesT (Dynamic n))) =
     SOME (BaseTV (BytesT (Dynamic n)))` by
    (qpat_assum `expr_type e = _` (fn ty =>
       qpat_assum `evaluate_type (get_tenv cx) (expr_type e) = _`
         (ACCEPT_TAC o REWRITE_RULE [ty]))) >>
  `w2n w + (32 + LENGTH bs) <= s.vs_alloca_next` by
    (mp_tac (Q.INST [`tv` |-> `BaseTV (BytesT (Dynamic n))`,
                    `ty` |-> `BaseT (BytesT (Dynamic n))`,
                    `v` |-> `BytesV bs`, `op` |-> `Var data`,
                    `func` |-> `fn`]
       (SPEC_ALL abi_args_value_at_frontier)) >>
     simp[val_footprint_def, is_word_type_def]) >>
  `ib + isz <= s.vs_alloca_next` by
    (qpat_x_assum `ghost_sites_placed _ _ _`
       (mp_tac o REWRITE_RULE [ghost_sites_placed_def]) >>
     disch_then (qspecl_then [`data`, `ib`, `isz`] mp_tac) >>
     simp[] >> strip_tac >>
     fs[stmt_state_rel_def, fmp_room_def] >> decide_tac) >>
  `s.vs_alloca_next < 2 ** 254` by
    (drule stmt_state_rel_alloca_room >> simp[alloca_room_def] >>
     strip_tac >> decide_tac) >>
  fs[] >> decide_tac
QED
