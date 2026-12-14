Theory asmOptO2Output
Ancestors
  asmOptimizer asmOptNonemptyCompose asmOptMergeJumpdests asmOptOutputMergeJumpdests
  asmIR codegen asmSymTable asmOptOutputStructure asmOptOutputUnreachable
  asmOptOutputLocalJumps asmOptOutputUnusedJumpdests asmOptOutputStack
  symbolResolve asmWf codegenEncodingWf asmToBytecodeProofs
  list rich_list finite_map arithmetic option pair spillWordBounds
  relation combin

val _ = temp_delsimps ["inv_image_thm"];

Overload byte_size[local] = ``SUM o MAP symbolResolve$asm_inst_size``

Overload basic_encodable[local] = ``\i. case i of
    AsmOp name => IS_SOME (evm_opcode_byte name)
  | AsmPush bytes => LENGTH bytes <= 32
  | _ => T``

val layout_relation = rhs (concl (SIMP_CONV (srw_ss()) [] ``relation$inv_image (\p q.
    byte_size q <= byte_size p /\
    (!l off. FLOOKUP (SND (compute_label_offsets q)) l = SOME off ==>
       ?old. FLOOKUP (SND (compute_label_offsets p)) l = SOME old /\ off <= old) /\
    (!l d. MEM (AsmPushOfst l d) q ==> MEM (AsmPushOfst l d) p) /\
    (EVERY basic_encodable p ==> EVERY basic_encodable q) /\
    (p = [] ==> q = []) /\
    !l. p <> [] /\ LAST p = AsmDataHeader l ==>
        q <> [] /\ LAST q = AsmDataHeader l) combin$I``));
val _ = temp_overload_on ("asm_layout_shrinks", layout_relation);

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
  simp[inv_image_def]
QED

Triviality asm_layout_shrinks_trans:
  asm_layout_shrinks p q /\ asm_layout_shrinks q r ==> asm_layout_shrinks p r
Proof
  simp[inv_image_def] >>
  rpt strip_tac >> metis_tac[LESS_EQ_TRANS]
QED

Triviality layout_offsets_append:
  asm_layout_shrinks p q /\ asm_layout_shrinks r s /\
  FLOOKUP (SND (compute_label_offsets (q ++ s))) l = SOME off ==>
  ?old. FLOOKUP (SND (compute_label_offsets (p ++ r))) l = SOME old /\ off <= old
Proof
  simp[inv_image_def, offsets_append_lookup] >>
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
  (simp[inv_image_def, MAP_APPEND, SUM_APPEND] >>
   rpt conj_tac)
  >- (fs[inv_image_def] >> decide_tac)
  >- metis_tac[layout_offsets_append]
  >- (fs[inv_image_def] >> metis_tac[])
  >- (fs[inv_image_def] >> metis_tac[])
  >- (fs[inv_image_def] >> metis_tac[])
  >- (Cases_on `r` >> Cases_on `s` >>
      fs[inv_image_def, LAST_APPEND] >> rw[] >> res_tac >> simp[])
QED

Triviality asm_layout_shrinks_cons:
  asm_layout_shrinks p q ==> asm_layout_shrinks (i::p) (i::q)
Proof
  strip_tac >>
  mp_tac (Q.INST [`p` |-> `[i]`, `q` |-> `[i]`, `r` |-> `p`, `s` |-> `q`]
    asm_layout_shrinks_append) >>
  simp[]
QED

Triviality asm_layout_shrinks_drop:
  (!l. i <> AsmDataHeader l) /\ asm_layout_shrinks p q ==>
  asm_layout_shrinks (i::p) q
Proof
  strip_tac >>
  `asm_layout_shrinks [i] []` by simp[inv_image_def, compute_label_offsets_def] >>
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
  simp[inv_image_def, compute_label_offsets_def,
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
  `!prog l. FLOOKUP (SND (compute_label_offsets (MAP (rename_push_label x y) prog))) l =
            FLOOKUP (SND (compute_label_offsets prog)) l` by
    (ho_match_mp_tac SNOC_INDUCT >>
     simp[MAP_SNOC, offsets_snoc_lookup, rename_push_label_facts, MAP_MAP_o, o_DEF, ETA_AX]) >>
  simp[inv_image_def, MEM_MAP, rename_push_label_facts, MAP_MAP_o, o_DEF,
       EVERY_MAP, LAST_MAP, ETA_AX] >>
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
  qspec_then `asm_layout_shrinks` match_mp_tac merge_jumpdests_walk_relation >>
  simp[] >> metis_tac[asm_layout_shrinks_trans, rename_push_label_shrinks]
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
                      [AsmOp "SWAP1"; AsmOp "DUP2"]` by (simp[inv_image_def] >> EVAL_TAC >> simp[]) >>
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

Triviality asm_layout_shrinks_encoding_wf:
  asm_layout_shrinks p q /\ asm_encoding_wf p ==> asm_encoding_wf q
Proof
  simp[inv_image_def, asm_encoding_wf_bounds] >>
  rpt strip_tac >> ntac 2 res_tac >> decide_tac
QED

Theorem prune_unused_jumpdests_keeps_data_target:
  MEM (AsmDataLabel l) p /\ MEM (AsmLabel l) p ==>
  MEM (AsmLabel l) (FST (prune_unused_jumpdests p))
Proof
  strip_tac >>
  simp[prune_unused_jumpdests_def, MEM_FILTER, asm_unused_label_def] >>
  simp[asm_label_refs_def, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  qexists_tac `AsmDataLabel l` >> simp[]
QED

(* The local notation matches the projections in asmOptOutputStructure. *)
Overload out_mask[local] = ``\b i. case i of
    AsmOp _ => AsmOp ""
  | AsmPushLabel _ => if b then AsmOp "" else i
  | _ => i``
Overload out_shell_t[local] = rhs (concl (SIMP_CONV (srw_ss()) [] ``MAP (out_mask T)``))
Overload out_shell_f[local] = rhs (concl (SIMP_CONV (srw_ss()) [] ``MAP (out_mask F)``))
Overload out_split[local] = ``\p d.
  ?c. p = c ++ d /\ EVERY (\i. ~is_data_inst i) c /\ EVERY is_data_inst d``
Overload out_valid[local] = ``\d. d = [] \/ ?h t. d = AsmDataHeader h :: t``
Overload out_resolved[local] = ``\p.
  !l. MEM l (asm_label_refs p) ==> MEM (AsmLabel l) p \/ MEM (AsmDataHeader l) p``
Overload out_targets[local] = ``\p q.
  !l. MEM (AsmDataLabel l) q /\ MEM (AsmLabel l) p ==> MEM (AsmLabel l) q``
Overload out_structure[local] = ``\p q.
  sublist (out_shell_t q) (out_shell_t p) /\
  (!d. out_valid d /\ out_split p d ==> out_split q d) /\
  (out_resolved p ==> out_resolved q) /\ out_targets p q``


Triviality optimizer_rule_layout:
  (!p. asm_layout_shrinks p (FST (prune_unreachable_code p))) /\
  (!p. asm_layout_shrinks p (FST (merge_iszero p))) /\
  (!p. asm_layout_shrinks p (FST (merge_jumpdests p))) /\
  (!p. asm_layout_shrinks p (FST (prune_inefficient_jumps p))) /\
  (!p. asm_layout_shrinks p (FST (optimize_inefficient_jumps p))) /\
  (!p. asm_layout_shrinks p (FST (prune_unused_jumpdests p))) /\
  (!p q ch. stack_peephole_opts p = SOME (q,ch) ==> asm_layout_shrinks p q)
Proof
  simp[prune_unreachable_code_def, prune_unreachable_walk_shrinks,
       prune_inefficient_jumps_shrinks, optimize_inefficient_jumps_shrinks,
       prune_unused_jumpdests_def, filter_unused_shrinks, stack_peephole_opts_shrinks] >>
  conj_tac
  >- (simp[merge_iszero_def, ELIM_UNCURRY] >>
      metis_tac[merge_iszero_pairs_shrinks, merge_iszero_jumpi_shrinks,
                asm_layout_shrinks_trans]) >>
  gen_tac >> qspecl_then [`[]`, `p`, `F`] mp_tac merge_jumpdests_walk_shrinks >>
  simp[merge_jumpdests_def]
QED

Triviality optimizer_rule_structure:
  (!p. out_structure p (FST (prune_unreachable_code p))) /\
  (!p. out_structure p (FST (merge_iszero p))) /\
  (!p. out_structure p (FST (merge_jumpdests p))) /\
  (!p. out_structure p (FST (prune_inefficient_jumps p))) /\
  (!p. out_structure p (FST (optimize_inefficient_jumps p))) /\
  (!p. out_structure p (FST (prune_unused_jumpdests p))) /\
  (!p q ch. stack_peephole_opts p = SOME (q,ch) ==> out_structure p q)
Proof
  rpt conj_tac
  >- (gen_tac >> irule asm_output_structure_kept_defs >>
      qspec_then `p` mp_tac prune_unreachable_code_output_views >>
      simp[] >> strip_tac >> simp[] >>
      reverse conj_tac >- (irule MAP_SUBLIST >> simp[]) >>
      first_assum ACCEPT_TAC)
  >- (gen_tac >> match_mp_tac (BETA_RULE asm_output_structure_kept_marks) >>
      qspec_then `p` mp_tac merge_iszero_output_views >> simp[])
  >- (gen_tac >> match_mp_tac (BETA_RULE asm_output_structure_rename) >>
      qspec_then `p` mp_tac merge_jumpdests_output_views >> simp[])
  >- (gen_tac >> match_mp_tac (BETA_RULE asm_output_structure_kept_marks) >>
      qspec_then `p` mp_tac prune_inefficient_jumps_output_views >> simp[])
  >- (gen_tac >> match_mp_tac (BETA_RULE asm_output_structure_kept_marks) >>
      qspec_then `p` mp_tac optimize_inefficient_jumps_output_views >> simp[])
  >- (gen_tac >> match_mp_tac (BETA_RULE asm_output_structure_intro) >>
      qspec_then `p` mp_tac prune_unused_jumpdests_output_views >>
      simp[] >> strip_tac >> simp[] >> rpt conj_tac
      >- (irule MAP_SUBLIST >> simp[])
      >- (gen_tac >> disch_then (CONJUNCTS_THEN2 (K ALL_TAC) strip_assume_tac) >>
          `FILTER is_data_inst c = []` by simp[FILTER_EQ_NIL] >>
          `FILTER is_data_inst d = d` by simp[FILTER_EQ_ID] >>
          simp[FILTER_APPEND]) >>
      rpt strip_tac >> irule prune_unused_jumpdests_keeps_data_target >>
      metis_tac[sublist_mem]) >>
  rpt gen_tac >> disch_tac >> match_mp_tac (BETA_RULE asm_output_structure_kept_marks) >>
  drule_then ACCEPT_TAC stack_peephole_opts_output_views
QED

Triviality optimizer_structure_static_wf:
  out_structure p q /\ asm_layout_shrinks p q /\ asm_static_wf_tbl p ==>
  asm_static_wf_tbl q
Proof
  strip_tac >> irule asm_output_structure_static_wf >> qexists_tac `p` >>
  simp[] >> conj_tac >- first_assum ACCEPT_TAC >>
  strip_tac >> drule_all_then ACCEPT_TAC asm_layout_shrinks_encoding_wf
QED

Triviality optimizer_total_static_wf:
  (!p. out_structure p (FST (rule p))) /\
  (!p. asm_layout_shrinks p (FST (rule p))) ==>
  !p. asm_static_wf_tbl p ==> asm_static_wf_tbl (FST (rule p))
Proof
  strip_tac >> gen_tac >> disch_tac >>
  qpat_assum `!p. out_structure p (FST (rule p))` (qspec_then `p` strip_assume_tac) >>
  qpat_assum `!p. asm_layout_shrinks p (FST (rule p))` (qspec_then `p` assume_tac) >>
  irule optimizer_structure_static_wf >> qexists_tac `p` >> simp[] >>
  first_assum ACCEPT_TAC
QED

val total_rule_static_wf_tac =
  match_mp_tac (GEN_ALL optimizer_total_static_wf) >> conj_tac
  >- FIRST (map ACCEPT_TAC (CONJUNCTS optimizer_rule_structure)) >>
  FIRST (map ACCEPT_TAC (CONJUNCTS optimizer_rule_layout));

Theorem prune_unreachable_code_static_wf_tbl:
  !p. asm_static_wf_tbl p ==> asm_static_wf_tbl (FST (prune_unreachable_code p))
Proof
  total_rule_static_wf_tac
QED

Theorem merge_iszero_static_wf_tbl:
  !p. asm_static_wf_tbl p ==> asm_static_wf_tbl (FST (merge_iszero p))
Proof
  total_rule_static_wf_tac
QED

Theorem merge_jumpdests_static_wf_tbl:
  !p. asm_static_wf_tbl p ==> asm_static_wf_tbl (FST (merge_jumpdests p))
Proof
  total_rule_static_wf_tac
QED

Theorem prune_inefficient_jumps_static_wf_tbl:
  !p. asm_static_wf_tbl p ==> asm_static_wf_tbl (FST (prune_inefficient_jumps p))
Proof
  total_rule_static_wf_tac
QED

Theorem optimize_inefficient_jumps_static_wf_tbl:
  !p. asm_static_wf_tbl p ==> asm_static_wf_tbl (FST (optimize_inefficient_jumps p))
Proof
  total_rule_static_wf_tac
QED

Theorem prune_unused_jumpdests_static_wf_tbl:
  !p. asm_static_wf_tbl p ==> asm_static_wf_tbl (FST (prune_unused_jumpdests p))
Proof
  total_rule_static_wf_tac
QED

Theorem stack_peephole_opts_static_wf_tbl:
  !p q ch. stack_peephole_opts p = SOME (q,ch) /\ asm_static_wf_tbl p ==>
  asm_static_wf_tbl q
Proof
  rpt strip_tac >>
  drule_then strip_assume_tac (List.last (CONJUNCTS optimizer_rule_structure)) >>
  drule_then assume_tac (List.last (CONJUNCTS optimizer_rule_layout)) >>
  irule optimizer_structure_static_wf >> qexists_tac `p` >> simp[] >>
  first_assum ACCEPT_TAC
QED

Overload asm_output_relation[local] = ``\p q. asm_layout_shrinks p q /\ out_structure p q``

Triviality asm_output_relation_refl:
  asm_output_relation p p
Proof
  simp[sublist_refl] >> metis_tac[]
QED

Triviality asm_output_relation_trans:
  !p q r. asm_output_relation p q /\ asm_output_relation q r ==> asm_output_relation p r
Proof
  rpt gen_tac >> strip_tac >>
  drule_all_then assume_tac asm_layout_shrinks_trans >>
  `out_structure p r` suffices_by asm_rewrite_tac[] >>
  irule asm_output_structure_trans >> qexists_tac `q` >> asm_rewrite_tac[]
QED

Triviality optimizer_round_output:
  !p q ch. optimize_round p = SOME (q,ch) ==> asm_output_relation p q
Proof
  match_mp_tac (BETA_RULE (Q.SPEC `asm_output_relation` optimize_round_relation)) >>
  conj_tac >- MATCH_ACCEPT_TAC asm_output_relation_trans >>
  let
    val layouts = CONJUNCTS optimizer_rule_layout
    val structures = CONJUNCTS optimizer_rule_structure
    fun rule_tac (layout, structure_thm) =
      gen_tac >> conj_tac >- MATCH_ACCEPT_TAC layout >>
      MATCH_ACCEPT_TAC structure_thm
  in
    MAP_EVERY (fn pair => conj_tac >- rule_tac pair)
      (ListPair.zip (List.take (layouts, 6), List.take (structures, 6))) >>
    rpt gen_tac >> disch_tac >> conj_tac
    >- drule_then ACCEPT_TAC (List.last layouts) >>
    drule_then ACCEPT_TAC (List.last structures)
  end
QED

Triviality optimizer_rounds_output:
  !n p q. optimize_assembly_rounds n p = SOME q ==> asm_output_relation p q
Proof
  match_mp_tac (BETA_RULE (Q.SPEC `asm_output_relation` optimize_rounds_relation)) >>
  conj_tac >- MATCH_ACCEPT_TAC asm_output_relation_trans >>
  ACCEPT_TAC optimizer_round_output
QED

Triviality asm_opt_finalizer_output:
  asm_opt_finalizer rp p = SOME q ==> asm_output_relation p q
Proof
  simp[asm_opt_finalizer_def, optimize_assembly_def] >>
  IF_CASES_TAC
  >- (disch_tac >> drule_then ACCEPT_TAC optimizer_rounds_output) >>
  simp[asm_output_relation_refl]
QED

Triviality accepted_finalizer_output:
  fin IN accepted_finalizers /\ fin rp p = SOME q ==> asm_output_relation p q
Proof
  pure_rewrite_tac[accepted_finalizers_def, pred_setTheory.IN_INSERT,
                   pred_setTheory.NOT_IN_EMPTY, OR_CLAUSES] >>
  disch_then (CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) >>
  qpat_x_assum `fin = _` SUBST_ALL_TAC
  >- (gvs[] >> simp[asm_output_relation_refl]) >>
  drule_then ACCEPT_TAC asm_opt_finalizer_output
QED

Theorem asm_opt_finalizer_offset_le:
  asm_opt_finalizer rp p = SOME q /\
  FLOOKUP (SND (compute_label_offsets q)) l = SOME off ==>
  ?old. FLOOKUP (SND (compute_label_offsets p)) l = SOME old /\ off <= old
Proof
  strip_tac >> drule_then strip_assume_tac asm_opt_finalizer_output >>
  fs[inv_image_def] >> metis_tac[]
QED

Theorem accepted_finalizer_size_le:
  fin IN accepted_finalizers /\ fin rp p = SOME q ==>
  SUM (MAP symbolResolve$asm_inst_size q) <= SUM (MAP symbolResolve$asm_inst_size p)
Proof
  strip_tac >> drule_all_then strip_assume_tac accepted_finalizer_output >> fs[inv_image_def]
QED

Theorem accepted_finalizer_labels_sub:
  fin IN accepted_finalizers /\ fin rp p = SOME q /\
  MEM (AsmLabel l) q ==> MEM (AsmLabel l) p
Proof
  strip_tac >> drule_all_then strip_assume_tac accepted_finalizer_output >>
  drule_then strip_assume_tac asm_output_mem_subset >>
  first_x_assum match_mp_tac >> asm_rewrite_tac[]
QED

Theorem asm_opt_finalizer_end_offset_o2:
  p = prefix ++ [AsmDataHeader label] /\ asm_encoding_wf p /\
  asm_opt_finalizer rpolicy p = SOME q /\ LENGTH (assemble q) < 65536 ==>
  (?head. q = head ++ [AsmDataHeader label]) /\ asm_encoding_wf q
Proof
  strip_tac >> drule_then strip_assume_tac asm_opt_finalizer_output >>
  conj_tac
  >- (`q <> [] /\ LAST q = AsmDataHeader label` by fs[inv_image_def] >>
      metis_tac[APPEND_FRONT_LAST]) >>
  metis_tac[asm_layout_shrinks_encoding_wf]
QED

Theorem accepted_finalizer_assembly_facts:
  !fin rp p q. fin IN accepted_finalizers /\ fin rp p = SOME q ==>
    (asm_static_wf_tbl p ==> asm_static_wf_tbl q) /\
    (ALL_DISTINCT (FLAT (MAP asm_defined_symbols p)) ==>
     ALL_DISTINCT (FLAT (MAP asm_defined_symbols q))) /\
    (!pre hdr data.
       p = pre ++ AsmDataHeader hdr :: data /\
       EVERY (\i. ~is_data_inst i) pre /\ EVERY is_data_inst data ==>
       ?code. q = code ++ AsmDataHeader hdr :: data /\
              EVERY (\i. ~is_data_inst i) code) /\
    !l. MEM (AsmDataLabel l) q ==>
        MEM (AsmDataLabel l) p /\ (MEM (AsmLabel l) p ==> MEM (AsmLabel l) q)
Proof
  rpt gen_tac >> strip_tac >> drule_all_then strip_assume_tac accepted_finalizer_output >>
  match_mp_tac (BETA_RULE asm_output_structure_facts) >> conj_tac
  >- asm_rewrite_tac[] >>
  strip_tac >> drule_all_then ACCEPT_TAC asm_layout_shrinks_encoding_wf
QED
