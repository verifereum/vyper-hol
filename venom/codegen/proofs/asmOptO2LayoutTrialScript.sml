Theory asmOptO2LayoutTrial
Ancestors
  asmOptimizer asmOptNonemptyCompose asmOptMergeJumpdests
  symbolResolve asmWf codegenEncodingWf asmToBytecodeProofs
  list rich_list finite_map arithmetic option pair spillWordBounds

Overload byte_size[local] = ``SUM o MAP symbolResolve$asm_inst_size``

Overload basic_encodable[local] = ``\i. case i of
    AsmOp name => IS_SOME (evm_opcode_byte name)
  | AsmPush bytes => LENGTH bytes <= 32
  | _ => T``

Definition asm_layout_shrinks_def:
  asm_layout_shrinks p q <=>
    byte_size q <= byte_size p /\
    (!l off. FLOOKUP (SND (compute_label_offsets q)) l = SOME off ==>
       ?old. FLOOKUP (SND (compute_label_offsets p)) l = SOME old /\ off <= old) /\
    (!l. MEM (AsmLabel l) q ==> MEM (AsmLabel l) p) /\
    (!l d. MEM (AsmPushOfst l d) q ==> MEM (AsmPushOfst l d) p) /\
    (EVERY basic_encodable p ==> EVERY basic_encodable q) /\
    (p = [] ==> q = []) /\
    !l. p <> [] /\ LAST p = AsmDataHeader l ==>
        q <> [] /\ LAST q = AsmDataHeader l
End

Triviality offsets_snoc_lookup:
  FLOOKUP (SND (compute_label_offsets (SNOC i p))) l =
    if i = AsmLabel l \/ i = AsmDataHeader l then SOME (byte_size p)
    else FLOOKUP (SND (compute_label_offsets p)) l
Proof
  Cases_on `i` >>
  simp[compute_label_offsets_snoc, compute_label_offsets_bound, FLOOKUP_UPDATE]
QED

Triviality offsets_append_lookup:
  !q p l. FLOOKUP (SND (compute_label_offsets (p ++ q))) l =
    case FLOOKUP (SND (compute_label_offsets q)) l of
      NONE => FLOOKUP (SND (compute_label_offsets p)) l
    | SOME off => SOME (byte_size p + off)
Proof
  ho_match_mp_tac SNOC_INDUCT >> conj_tac
  >- simp[compute_label_offsets_def] >>
  rpt strip_tac >> simp[APPEND_SNOC, offsets_snoc_lookup, MAP_APPEND, SUM_APPEND] >>
  IF_CASES_TAC >> simp[] >>
  Cases_on `FLOOKUP (SND (compute_label_offsets q)) l` >> fs[]
QED

Triviality asm_layout_shrinks_refl[simp]:
  asm_layout_shrinks p p
Proof
  simp[asm_layout_shrinks_def]
QED

Triviality asm_layout_shrinks_trans:
  asm_layout_shrinks p q /\ asm_layout_shrinks q r ==> asm_layout_shrinks p r
Proof
  simp[asm_layout_shrinks_def] >>
  rpt strip_tac >> metis_tac[LESS_EQ_TRANS]
QED

Triviality layout_offsets_append:
  asm_layout_shrinks p q /\ asm_layout_shrinks r s /\
  FLOOKUP (SND (compute_label_offsets (q ++ s))) l = SOME off ==>
  ?old. FLOOKUP (SND (compute_label_offsets (p ++ r))) l = SOME old /\ off <= old
Proof
  simp[asm_layout_shrinks_def, offsets_append_lookup] >>
  Cases_on `FLOOKUP (SND (compute_label_offsets s)) l` >>
  Cases_on `FLOOKUP (SND (compute_label_offsets r)) l` >> simp[] >> strip_tac >>
  gvs[]
  >- (qpat_x_assum `FLOOKUP (SND (compute_label_offsets q)) l = SOME off`
        (mp_tac o MATCH_MP (CONJUNCT2 (Q.SPEC `q` compute_label_offsets_bound))) >>
      simp[] >> decide_tac) >>
  qpat_x_assum `!name pos. FLOOKUP (SND (compute_label_offsets s)) name = _ ==> _`
    drule >> gvs[] >> decide_tac
QED

Triviality asm_layout_shrinks_append:
  asm_layout_shrinks p q /\ asm_layout_shrinks r s ==>
  asm_layout_shrinks (p ++ r) (q ++ s)
Proof
  strip_tac >>
  (simp[asm_layout_shrinks_def, MAP_APPEND, SUM_APPEND] >>
   rpt conj_tac)
  >- (fs[asm_layout_shrinks_def] >> decide_tac)
  >- metis_tac[layout_offsets_append]
  >- (fs[asm_layout_shrinks_def] >> metis_tac[])
  >- (fs[asm_layout_shrinks_def] >> metis_tac[])
  >- (fs[asm_layout_shrinks_def] >> metis_tac[])
  >- (fs[asm_layout_shrinks_def] >> metis_tac[])
  >- (Cases_on `r` >> Cases_on `s` >>
      fs[asm_layout_shrinks_def, LAST_APPEND] >> rw[] >> res_tac >> simp[])
QED

Triviality asm_layout_shrinks_cons:
  asm_layout_shrinks p q ==> asm_layout_shrinks (i::p) (i::q)
Proof
  strip_tac >>
  mp_tac (Q.INST [`p` |-> `[i]`, `q` |-> `[i]`, `r` |-> `p`, `s` |-> `q`]
    asm_layout_shrinks_append) >> simp[]
QED

Triviality asm_layout_shrinks_drop:
  (!l. i <> AsmDataHeader l) /\ asm_layout_shrinks p q ==>
  asm_layout_shrinks (i::p) q
Proof
  strip_tac >>
  `asm_layout_shrinks [i] []` by simp[asm_layout_shrinks_def, compute_label_offsets_def] >>
  dxrule_all asm_layout_shrinks_append >> simp[]
QED

Triviality prune_unreachable_walk_shrinks:
  !p dropping. asm_layout_shrinks p (FST (prune_unreachable_walk dropping p))
Proof
  Induct >- simp[prune_unreachable_walk_def] >>
  rpt gen_tac >> simp[Once prune_unreachable_walk_def, ELIM_UNCURRY] >>
  IF_CASES_TAC >> simp[asm_layout_shrinks_cons] >>
  irule asm_layout_shrinks_drop >> Cases_on `h` >> fs[asm_reachable_marker_def]
QED

Triviality merge_iszero_pairs_shrinks:
  !p. asm_layout_shrinks p (FST (merge_iszero_pairs p))
Proof
  ho_match_mp_tac merge_iszero_pairs_ind >> rpt strip_tac >>
  ONCE_REWRITE_TAC [merge_iszero_pairs_def] >>
  simp[ELIM_UNCURRY] >> rw[]
  >- (irule asm_layout_shrinks_trans >> qexists_tac `x::rest` >> simp[] >>
      irule asm_layout_shrinks_cons >>
      ntac 2 (irule asm_layout_shrinks_drop >> simp[])) >>
  irule asm_layout_shrinks_cons >> simp[] >> metis_tac[]
QED

Triviality merge_iszero_jumpi_shrinks:
  !p. asm_layout_shrinks p (FST (merge_iszero_jumpi p))
Proof
  ho_match_mp_tac merge_iszero_jumpi_ind >> rpt strip_tac >>
  ONCE_REWRITE_TAC [merge_iszero_jumpi_def] >>
  simp[ELIM_UNCURRY] >> rw[]
  >- ntac 2 (irule asm_layout_shrinks_drop >> simp[]) >>
  irule asm_layout_shrinks_cons >> simp[] >> metis_tac[]
QED

Triviality prune_inefficient_jumps_shrinks:
  !p. asm_layout_shrinks p (FST (prune_inefficient_jumps p))
Proof
  ho_match_mp_tac prune_inefficient_jumps_ind >> rpt strip_tac >>
  ONCE_REWRITE_TAC [prune_inefficient_jumps_def] >>
  simp[ELIM_UNCURRY] >> rw[]
  >- (Cases_on `a` >> Cases_on `c` >> gvs[asm_jump_to_next_def] >>
      ntac 2 (irule asm_layout_shrinks_drop >> simp[])) >>
  irule asm_layout_shrinks_cons >> simp[] >> metis_tac[]
QED

Triviality swapped_jump_shrinks:
  asm_layout_shrinks
    [AsmPushLabel x; AsmOp "JUMPI"; AsmPushLabel y; AsmOp "JUMP"]
    [AsmOp "ISZERO"; AsmPushLabel y; AsmOp "JUMPI"]
Proof
  simp[asm_layout_shrinks_def, compute_label_offsets_def,
       asm_inst_size_def, symbol_size_def, EVAL ``evm_opcode_byte "ISZERO"``]
QED

Triviality optimize_inefficient_jumps_shrinks:
  !p. asm_layout_shrinks p (FST (optimize_inefficient_jumps p))
Proof
  ho_match_mp_tac optimize_inefficient_jumps_ind >> rpt strip_tac >>
  ONCE_REWRITE_TAC [optimize_inefficient_jumps_def] >>
  simp[ELIM_UNCURRY] >> rw[]
  >- (qpat_x_assum `asm_jumpi_over_jump a b c d e` mp_tac >>
      simp[asm_jumpi_over_jump_def] >>
      Cases_on `a` >> simp[] >> Cases_on `e` >> simp[] >>
      Cases_on `c` >> simp[asm_is_push_label_def] >> strip_tac >> gvs[] >>
      rename1 `AsmPushLabel cond :: AsmOp "JUMPI" :: AsmPushLabel dst :: _` >>
      irule asm_layout_shrinks_trans >>
      qexists_tac `AsmOp "ISZERO" :: AsmPushLabel dst :: AsmOp "JUMPI" ::
                   AsmLabel cond :: rest` >>
      simp[] >>
      mp_tac (Q.INST [
        `p` |-> `[AsmPushLabel cond; AsmOp "JUMPI"; AsmPushLabel dst; AsmOp "JUMP"]`,
        `q` |-> `[AsmOp "ISZERO"; AsmPushLabel dst; AsmOp "JUMPI"]`,
        `r` |-> `AsmLabel cond :: rest`, `s` |-> `AsmLabel cond :: rest`]
        asm_layout_shrinks_append) >> simp[swapped_jump_shrinks, asm_jumpi_over_jump_def, asm_is_push_label_def]) >>
  irule asm_layout_shrinks_cons >> simp[] >> metis_tac[]
QED

Triviality filter_unused_shrinks:
  !p. asm_layout_shrinks p (FILTER ($~ o asm_unused_label used) p)
Proof
  Induct >- simp[] >>
  simp[FILTER] >> gen_tac >> IF_CASES_TAC >> simp[asm_layout_shrinks_cons] >>
  irule asm_layout_shrinks_drop >> Cases_on `h` >> fs[asm_unused_label_def]
QED

Triviality rename_push_label_shrinks:
  asm_layout_shrinks p (MAP (rename_push_label x y) p)
Proof
  `compute_label_offsets (MAP (rename_push_label x y) p) =
   compute_label_offsets p` by
    (simp[compute_label_offsets_def] >>
     qspec_tac (`(0:num,FEMPTY:string |-> num)`,`acc`) >>
     Induct_on `p` >> simp[] >> rpt gen_tac >> PairCases_on `acc` >>
     Cases_on `h` >> rw[rename_push_label_def, asm_inst_size_def]) >>
  simp[asm_layout_shrinks_def, GSYM (CONJUNCT1 (SPEC_ALL compute_label_offsets_bound)),
       MEM_MAP, rename_push_label_facts, EVERY_MAP, LAST_MAP] >>
  rpt conj_tac
  >- (rpt strip_tac >> Cases_on `y'` >> gvs[rename_push_label_def, AllCaseEqs()])
  >- (simp[EVERY_MEM] >> rpt strip_tac >>
      first_x_assum drule >> Cases_on `x'` >> rw[rename_push_label_def])
QED

Triviality merge_jumpdests_walk_shrinks:
  !done rest changed.
  asm_layout_shrinks (REVERSE done ++ rest)
                     (FST (merge_jumpdests_walk done rest changed))
Proof
  recInduct merge_jumpdests_walk_ind >> rpt gen_tac >> strip_tac >>
  Cases_on `rest` >- simp[merge_jumpdests_walk_def] >>
  rename1 `_::r1` >> Cases_on `r1` >- simp[merge_jumpdests_walk_def] >>
  rename1 `_::_::r2` >> Cases_on `r2` >- simp[merge_jumpdests_walk_def] >>
  rename1 `first::next::third::tail` >>
  Cases_on `first` >> gvs[] >>
  ONCE_REWRITE_TAC[merge_jumpdests_walk_def] >> gvs[] >>
  RULE_ASSUM_TAC (SIMP_RULE pure_ss [GSYM APPEND_ASSOC, APPEND]) >>
  gvs[] >>
  qmatch_asmsub_abbrev_tac `target = NONE` >>
  Cases_on `target` >> gvs[] >>
  RULE_ASSUM_TAC (SIMP_RULE pure_ss [GSYM APPEND_ASSOC, APPEND]) >> gvs[] >>
  irule asm_layout_shrinks_trans >>
  irule_at Any rename_push_label_shrinks >>
  qexistsl_tac [`x`, `s`] >> simp[MAP_REVERSE, MAP_APPEND]
QED

Triviality peep_swap_pair_shrinks:
  peep_swap_pair a b c rest = (out,ch) ==>
  asm_layout_shrinks (a::b::c::rest) out
Proof
  rw[peep_swap_pair_def] >> gvs[] >>
  Cases_on `a` >> gvs[asm_swap_op_def] >>
  ntac 2 (irule asm_layout_shrinks_drop >> simp[])
QED

Triviality peep_swap_comm_shrinks:
  peep_swap_comm p = SOME (q,ch) ==> asm_layout_shrinks p q
Proof
  rw[peep_swap_comm_def, AllCaseEqs()] >> gvs[] >>
  irule asm_layout_shrinks_drop >> simp[]
QED

Triviality peep_dup_swap_shrinks:
  peep_dup_swap p = SOME (q,ch) ==> asm_layout_shrinks p q
Proof
  rw[peep_dup_swap_def, AllCaseEqs()] >> gvs[] >>
  irule asm_layout_shrinks_cons >>
  irule asm_layout_shrinks_drop >> simp[]
QED

Triviality dup_swap_rewrite_shrinks:
  asm_layout_shrinks
    (AsmOp "DUP1"::AsmOp "SWAP2"::AsmOp "SWAP1"::rest)
    (AsmOp "SWAP1"::AsmOp "DUP2"::rest)
Proof
  mp_tac (Q.INST [
    `p` |-> `[AsmOp "DUP1"; AsmOp "SWAP2"; AsmOp "SWAP1"]`,
    `q` |-> `[AsmOp "SWAP1"; AsmOp "DUP2"]`,
    `r` |-> `rest`, `s` |-> `rest`] asm_layout_shrinks_append) >>
  simp[] >>
  `asm_layout_shrinks [AsmOp "DUP1"; AsmOp "SWAP2"; AsmOp "SWAP1"]
                      [AsmOp "SWAP1"; AsmOp "DUP2"]` by (EVAL_TAC >> simp[]) >>
  simp[]
QED

Triviality peep_local_shrinks:
  peep_swap_pair a b c rest = (l1,ch1) /\
  peep_swap_comm l1 = SOME (l2,ch2) /\ peep_dup_swap l2 = SOME (l3,ch3) ==>
  l3 <> [] /\ LENGTH l3 <= LENGTH rest + 3 /\
  asm_layout_shrinks (a::b::c::rest) l3
Proof
  strip_tac >>
  drule peep_swap_pair_length >> drule peep_swap_comm_length >>
  drule peep_dup_swap_length >> rpt strip_tac
  >- decide_tac >>
  imp_res_tac peep_swap_pair_shrinks >>
  imp_res_tac peep_swap_comm_shrinks >>
  imp_res_tac peep_dup_swap_shrinks >>
  metis_tac[asm_layout_shrinks_trans]
QED

Triviality stack_peephole_opts_shrinks:
  !p q ch. stack_peephole_opts p = SOME (q,ch) ==> asm_layout_shrinks p q
Proof
  measureInduct_on `LENGTH p` >> rpt gen_tac >>
  Cases_on `p` >- simp[Once stack_peephole_opts_def] >>
  rename1 `a::tail` >> Cases_on `tail` >- simp[Once stack_peephole_opts_def] >>
  rename1 `a::b::tail` >> Cases_on `tail` >- simp[Once stack_peephole_opts_def] >>
  rename1 `a::b::c::rest` >>
  ONCE_REWRITE_TAC [stack_peephole_opts_def] >>
  simp_tac bool_ss [list_case_def, MAP] >>
  simp[AllCaseEqs(), CONS_11] >>
  strip_tac >> gvs[]
  >- (PairCases_on `z` >> gvs[] >>
      irule asm_layout_shrinks_trans >>
      irule_at Any dup_swap_rewrite_shrinks >>
      first_x_assum irule >> simp[] >> metis_tac[])
  >- (PairCases_on `z` >> gvs[] >>
      ntac 3 (irule asm_layout_shrinks_drop >> simp[]) >>
      first_x_assum irule >> simp[] >> metis_tac[])
  >- (PairCases_on `z` >> gvs[] >>
      irule asm_layout_shrinks_drop >> simp[] >>
      first_x_assum irule >> simp[] >> metis_tac[]) >>
  pairarg_tac >> gvs[AllCaseEqs()] >>
  drule_all peep_local_shrinks >> strip_tac >>
  irule asm_layout_shrinks_trans >> goal_assum (drule_at Any) >>
  Cases_on `l3` >> gvs[] >>
  PairCases_on `z` >> gvs[] >>
  irule asm_layout_shrinks_cons >> first_x_assum irule >>
  conj_tac >- decide_tac >> goal_assum (drule_at Any)
QED

Theorem asm_opt_finalizer_shrinks:
  asm_opt_finalizer rp p = SOME q ==> asm_layout_shrinks p q
Proof
  simp[asm_opt_finalizer_def, optimize_assembly_def] >>
  IF_CASES_TAC >> simp[] >> strip_tac >>
  irule optimize_rounds_relation >>
  simp[asm_layout_shrinks_trans] >>
  conj_tac
  >- (match_mp_tac (Q.SPEC `asm_layout_shrinks` optimize_round_relation) >>
      simp[prune_unreachable_code_def, prune_unreachable_walk_shrinks,
           prune_inefficient_jumps_shrinks, optimize_inefficient_jumps_shrinks,
           prune_unused_jumpdests_def, filter_unused_shrinks, stack_peephole_opts_shrinks] >>
      rpt conj_tac
      >- metis_tac[asm_layout_shrinks_trans]
      >- (simp[merge_iszero_def, ELIM_UNCURRY] >>
          metis_tac[merge_iszero_pairs_shrinks, merge_iszero_jumpi_shrinks, asm_layout_shrinks_trans])
      >- (gen_tac >> qspecl_then [`[]`, `p'`, `F`] mp_tac merge_jumpdests_walk_shrinks >>
          simp[merge_jumpdests_def])) >>
  metis_tac[asm_layout_shrinks_trans]
QED

Theorem asm_opt_finalizer_offset_le:
  asm_opt_finalizer rp p = SOME q /\
  FLOOKUP (SND (compute_label_offsets q)) l = SOME off ==>
  ?old. FLOOKUP (SND (compute_label_offsets p)) l = SOME old /\ off <= old
Proof
  strip_tac >> drule asm_opt_finalizer_shrinks >>
  simp[asm_layout_shrinks_def] >> metis_tac[]
QED

Theorem accepted_finalizer_size_le:
  fin IN accepted_finalizers /\ fin rp p = SOME q ==>
  SUM (MAP asm_inst_size q) <= SUM (MAP asm_inst_size p)
Proof
  rw[accepted_finalizers_def] >> gvs[] >>
  drule asm_opt_finalizer_shrinks >> simp[asm_layout_shrinks_def]
QED

Theorem accepted_finalizer_labels_sub:
  fin IN accepted_finalizers /\ fin rp p = SOME q /\
  MEM (AsmLabel l) q ==> MEM (AsmLabel l) p
Proof
  rw[accepted_finalizers_def] >> gvs[] >>
  drule asm_opt_finalizer_shrinks >> simp[asm_layout_shrinks_def]
QED

Triviality encode_symbol_width:
  LENGTH (encode_num_bytes n) <= symbol_size <=> n < 65536
Proof
  eq_tac >> strip_tac
  >- (drule spillWordBoundsTheory.encode_num_bytes_length_bound >>
      simp[symbol_size_def]) >>
  simp[encode_num_bytes_length_le_symbol_size]
QED

Triviality asm_encoding_wf_bounds:
  asm_encoding_wf p <=>
    EVERY basic_encodable p /\
    (!l off. FLOOKUP (SND (compute_label_offsets p)) l = SOME off ==> off < 65536) /\
    (!l d off. MEM (AsmPushOfst l d) p /\
      FLOOKUP (SND (compute_label_offsets p)) l = SOME off ==> off + d < 65536)
Proof
  simp[asm_encoding_wf_def, pair_case_eq] >>
  Cases_on `compute_label_offsets p` >> simp[encode_symbol_width] >>
  `EVERY basic_encodable p <=>
     ((!name. MEM (AsmOp name) p ==> IS_SOME (evm_opcode_byte name)) /\
      (!bytes. MEM (AsmPush bytes) p ==> LENGTH bytes <= 32))` suffices_by
    (strip_tac >> asm_rewrite_tac[] >> metis_tac[MEM_EL]) >>
  simp[EVERY_MEM] >> eq_tac >> strip_tac
  >- (rpt strip_tac >> first_x_assum drule >> simp[]) >>
  Cases >> simp[]
QED

Theorem asm_layout_shrinks_encoding_wf:
  asm_layout_shrinks p q /\ asm_encoding_wf p ==> asm_encoding_wf q
Proof
  simp[asm_layout_shrinks_def, asm_encoding_wf_bounds] >>
  rpt strip_tac >> ntac 2 res_tac >> decide_tac
QED

Theorem asm_opt_finalizer_end_offset_o2:
  p = prefix ++ [AsmDataHeader label] /\ asm_encoding_wf p /\
  asm_opt_finalizer rpolicy p = SOME q /\ LENGTH (assemble q) < 65536 ==>
  (?head. q = head ++ [AsmDataHeader label]) /\ asm_encoding_wf q
Proof
  strip_tac >> drule asm_opt_finalizer_shrinks >> strip_tac >>
  conj_tac
  >- (`q <> [] /\ LAST q = AsmDataHeader label` by fs[asm_layout_shrinks_def] >>
      metis_tac[APPEND_FRONT_LAST]) >>
  metis_tac[asm_layout_shrinks_encoding_wf]
QED
