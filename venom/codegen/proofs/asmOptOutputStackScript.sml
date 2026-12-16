Theory asmOptOutputStack
Ancestors
  asmOptimizer asmOptNonemptyWitness asmIR asmWf list rich_list pair

Overload out_mask[local] = ``\b i. case i of
    AsmOp _ => AsmOp ""
  | AsmPushLabel _ => if b then AsmOp "" else i
  | _ => i``
Overload out_shell_f[local] = rhs (concl (SIMP_CONV (srw_ss()) [] ``MAP (out_mask F)``))
Overload out_keep[local] = ``\i. case i of
    AsmLabel _ => T | _ => is_data_inst i``

Triviality peep_swap_pair_sublist:
  peep_swap_pair a b c rest = (out,ch) ==> sublist out (a::b::c::rest)
Proof
  rw[peep_swap_pair_def] >> gvs[sublist_refl] >>
  ntac 2 (irule sublist_cons_include) >> simp[sublist_refl]
QED

Triviality peep_swap_comm_sublist:
  peep_swap_comm p = SOME (out,ch) ==> sublist out p
Proof
  rw[peep_swap_comm_def, AllCaseEqs()] >> gvs[sublist_refl] >>
  irule sublist_cons_include >> simp[sublist_refl]
QED

Triviality peep_dup_swap_sublist:
  peep_dup_swap p = SOME (out,ch) ==> sublist out p
Proof
  rw[peep_dup_swap_def, AllCaseEqs()] >> gvs[sublist_refl, GSYM sublist_cons] >>
  irule sublist_cons_include >> simp[sublist_refl]
QED

Triviality peep_local_sublist:
  peep_swap_pair a b c rest = (l1,ch1) /\
  peep_swap_comm l1 = SOME (l2,ch2) /\
  peep_dup_swap l2 = SOME (l3,ch3) ==>
  sublist l3 (a::b::c::rest)
Proof
  strip_tac >>
  drule_then assume_tac peep_swap_pair_sublist >>
  drule_then assume_tac peep_swap_comm_sublist >>
  drule_then assume_tac peep_dup_swap_sublist >>
  metis_tac[sublist_trans]
QED

Triviality stack_peephole_opts_shell:
  !p q ch. stack_peephole_opts p = SOME (q,ch) ==>
    sublist (out_shell_f q) (out_shell_f p)
Proof
  recInduct stack_peephole_opts_ind >> rpt strip_tac >>
  qpat_x_assum `stack_peephole_opts _ = _` mp_tac >>
  simp[Once stack_peephole_opts_def] >> simp[AllCaseEqs()] >>
  strip_tac >> rpt BasicProvers.var_eq_tac >> simp[sublist_refl]
  >- (PairCases_on `z` >> gvs[] >> irule sublist_cons_include >> simp[])
  >- (PairCases_on `z` >> gvs[] >> ntac 3 (irule sublist_cons_include) >> simp[])
  >- (PairCases_on `z` >> gvs[] >> irule sublist_cons_include >> simp[]) >>
  pairarg_tac >> gvs[AllCaseEqs()] >>
  drule_all peep_local_sublist >> strip_tac >>
  `l3 <> []` by metis_tac[peep_dup_swap_length] >>
  `sublist (out_shell_f l3) (out_shell_f (a::b::c::rest))` by
    (irule MAP_SUBLIST >> simp[]) >>
  irule sublist_trans >> qexists_tac `out_shell_f l3` >> simp[] >>
  Cases_on `l3` >> gvs[] >> PairCases_on `z` >> gvs[GSYM sublist_cons]
QED

Theorem stack_peephole_opts_output_views:
  !p q ch. stack_peephole_opts p = SOME (q,ch) ==>
    sublist (out_shell_f q) (out_shell_f p) /\ FILTER out_keep q = FILTER out_keep p
Proof
  rpt strip_tac
  >- (drule stack_peephole_opts_shell >> simp[]) >>
  irule stack_peephole_opts_filter >>
  simp[is_data_inst_def] >> Cases >> simp[asm_swap_op_def, is_data_inst_def]
QED
