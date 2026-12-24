Theory o2PrefixLatePtrScratch
Ancestors
  o2PrefixStageFold o2LateRowJoinScratch o1PipelineCompose
  o2PtrRow o2MiddleStretchDefs o2FnRowCheck o1PassContract venomInst list

val prefix_hyps = fst (dest_imp (concl o2_prefix_stage));

Theorem o2_prefix_missing_late_ptr:
  ^prefix_hyps /\
  (!g. MEM g (ctx_fn_names C) ==>
     ?observed sp out.
       fn_pass_step rpolicy (EL 37 o2_fn_passes) observed sp (form 37 g) out /\
       out.fpo_function = form 38 g) /\
  ~o2_late_ptr_row (all_at C form 38) ==>
  !w. o1_run_state_ok w /\
      (!k. k <= 37 ==> ctx_labels_bound (all_at C form k) w.vs_labels) /\
      "code_end" IN FDOM w.vs_labels /\
      (!ds. MEM ds sections ==> ds.ds_label IN FDOM w.vs_labels) /\
      (!fn i l. MEM fn (all_at C form 28).ctx_functions /\ MEM i (fn_insts fn) /\
         MEM (Label l) (inst_value_operands i) ==> IS_SOME (FLOOKUP w.vs_labels l)) /\
      LENGTH w.vs_call_ctx.cc_calldata < dimword (:256) ==>
      ?vs. fmp_variant (SOME fmp) vs w /\
        ~(?D. dead_wf D /\ src_inv_of F o2_ptr_ok D (all_at C form 0) vs /\
          (!k. MEM k [16; 25] ==>
             (!stk PG G tn fn inst u.
                frame_reachable_while F (\G tn fn inst u. T) vs (all_at C form k)
                  stk PG G tn fn inst u /\
                fn_entry_state fn u ==> le_sites_ok (all_at C form k) fn u) /\
             o2_stale_run_ok (all_at C form k) vs))
Proof
  strip_tac >> gen_tac >> strip_tac >>
  qabbrev_tac `wr = w with <|vs_fmp := fmp; vs_initial_fmp := fmp|>` >>
  `raw_variant fmp wr w` by simp[raw_variant_def, Abbr `wr`, gas_variant_refl] >>
  drule_all raw_variant_run_state_ok >> strip_tac >>
  `wr.vs_labels = w.vs_labels` by simp[Abbr `wr`] >>
  mp_tac o2_prefix_row_36 >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qspec_then `wr` mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choose_then `vs` strip_assume_tac) >>
  qexists_tac `vs` >> conj_tac
  >- fs[fmp_variant_def, raw_variant_def, Abbr `wr`] >>
  strip_tac >>
  `src_inv_of F o2_ptr_ok D (all_at C form 36) wr` by
    (qpat_assum `!D. dead_wf D /\ _ ==> _` irule >> asm_rewrite_tac[]) >>
  `?P. EVERY (o2_ptr_ok P) (all_at C form 36).ctx_functions` by
    (qpat_x_assum `src_inv_of F o2_ptr_ok D (all_at C form 36) wr` mp_tac >>
     simp_tac std_ss [src_inv_of_def, ptr_discipline_of_run_ok] >>
     strip_tac >> qexists_tac `P` >>
     qpat_x_assum `EVERY (\fn. o2_ptr_ok P fn /\ _) _` mp_tac >>
     REWRITE_TAC[EVERY_MEM] >> metis_tac[]) >>
  `o2_late_ptr_row (all_at C form 38)` suffices_by metis_tac[] >>
  qpat_assum `!k. k < 37 ==> ?view. _` (qspec_then `36` mp_tac) >>
  simp_tac std_ss [DECIDE ``36 < 37 /\ SUC 36 = 37``] >>
  disch_then (qx_choose_then `view` strip_assume_tac) >>
  mp_tac (Q.INST [`stage` |-> `all_at C form`, `view` |-> `view`,
                   `rp` |-> `rpolicy`] o2_late_ptr_row_entry) >>
  impl_tac >- (asm_rewrite_tac[] >> rpt conj_tac
    >- (simp[all_at_def, LIST_REL_EL_EQN, EL_MAP] >> rpt strip_tac >>
        qpat_assum `!g. MEM g (ctx_fn_names C) ==> _` irule >>
        simp[ctx_fn_names_def, MEM_MAP] >> metis_tac[EL_MEM])
    >- (rpt strip_tac >>
        `k <= 37` by gvs[] >>
        metis_tac[EVERY_MONOTONIC, o2_fn_row_djmp_inv_def]) >>
    qexists_tac `P` >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED
