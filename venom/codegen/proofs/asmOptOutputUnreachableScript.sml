Theory asmOptOutputUnreachable
Ancestors
  asmOptPruneUnreachable asmOptimizer asmWf asmIR list rich_list pair

Overload out_defs[local] = ``\i. case i of
    AsmLabel _ => T | AsmDataHeader _ => T | _ => F``
Overload out_split[local] = ``\p d.
  ?c. p = c ++ d /\ EVERY (\i. ~is_data_inst i) c /\ EVERY is_data_inst d``
Overload out_valid[local] = ``\d. d = [] \/ ?h t. d = AsmDataHeader h :: t``

Triviality prune_unreachable_walk_views:
  !p dropping.
    sublist (FST (prune_unreachable_walk dropping p)) p /\
    FILTER out_defs (FST (prune_unreachable_walk dropping p)) = FILTER out_defs p
Proof
  Induct >- simp[prune_unreachable_walk_def, sublist_nil] >>
  rpt gen_tac >> simp[prune_unreachable_walk_fst] >>
  IF_CASES_TAC
  >- (Cases_on `h` >> fs[asm_reachable_marker_def, sublist_cons_include]) >>
  simp[GSYM sublist_cons]
QED

Triviality prune_unreachable_walk_all_data:
  !d. EVERY is_data_inst d ==> FST (prune_unreachable_walk F d) = d
Proof
  Induct >- simp[prune_unreachable_walk_def] >>
  simp[prune_unreachable_walk_fst] >>
  Cases_on `h` >> simp[is_data_inst_def, asm_terminal_op_def]
QED

(* The header is a reachable marker even when the code prefix ends in a
   dropping region. The data tail therefore starts with dropping = F. *)
Triviality prune_unreachable_walk_data_suffix:
  !pre hdr data dropping.
    EVERY (\i. ~is_data_inst i) pre /\ EVERY is_data_inst data ==>
    FILTER is_data_inst
      (FST (prune_unreachable_walk dropping (pre ++ AsmDataHeader hdr :: data))) =
    AsmDataHeader hdr :: data
Proof
  Induct
  >- (rpt gen_tac >> simp[prune_unreachable_walk_fst,
       asm_reachable_marker_def, asm_terminal_op_def, is_data_inst_def] >>
      simp[prune_unreachable_walk_all_data, FILTER_EQ_ID]) >>
  rpt gen_tac >> simp[prune_unreachable_walk_fst] >>
  strip_tac >> IF_CASES_TAC
  >- (first_x_assum (qspecl_then [`hdr`, `data`, `T`] mp_tac) >> simp[]) >>
  first_x_assum (qspecl_then [`hdr`, `data`, `asm_terminal_op h`] mp_tac) >> simp[]
QED

Theorem prune_unreachable_code_output_views:
  !p.
    sublist (FST (prune_unreachable_code p)) p /\ FILTER out_defs (FST (prune_unreachable_code p)) = FILTER out_defs p /\
    (!d. out_valid d /\ out_split p d ==> FILTER is_data_inst (FST (prune_unreachable_code p)) = d)
Proof
  gen_tac >> simp[prune_unreachable_code_def, prune_unreachable_walk_views] >>
  qx_gen_tac `d` >> strip_tac >> gvs[]
  >- (simp[FILTER_EQ_NIL] >> irule sublist_every >> qexists_tac `c` >>
      simp[prune_unreachable_walk_views]) >>
  rename1 `_ = AsmDataHeader hdr :: data` >>
  qspecl_then [`c`, `hdr`, `data`, `F`] mp_tac prune_unreachable_walk_data_suffix >>
  simp[]
QED
