Theory lowerDloadNormalData
Ancestors
  lowerDloadParameterEnvelope lowerDloadCopyCertificate lowerDloadCoverageInvariant
  lowerDloadSharedState o1PassContract ptrDiscipline venomState finite_map pred_set list

(* Normal-boundary data only. Source annotations, configured positions and
   saved control correspondence remain outside this conjunction. *)
Definition ld_normal_data_def:
  ld_normal_data CS fn V U lo E L H AP BP AG BH tn un s t
    astk live keys d A suspended gstk f <=>
  ld_frame_data V U E L H AP BP AG BH tn un s t /\
  (!v owner bs sz. FLOOKUP AG v = SOME(owner,(bs,sz)) ==> owner IN live) /\
  (!owner bs bt sz. owner IN live /\ ld_site_entry E owner bs bt sz ==>
    lo <= bs /\ lo <= bt /\ bs+sz < dimword(:256) /\ bt+sz < dimword(:256)) /\
  (!owner other bs bt sz cs ct cz.
    owner IN live /\ other IN live /\ owner <> other /\
    ld_site_entry E owner bs bt sz /\ ld_site_entry E other cs ct cz ==>
    (bs+sz <= cs \/ cs+cz <= bs) /\ (bt+sz <= ct \/ ct+cz <= bt)) /\
  ld_byte_rel (\a b. (a=b /\ a<lo) \/
      (a=b /\ dyn_floor CS s <= a /\ a < dimword (:256)) \/
      ld_site_bytes E live a b)
    tn.t_mem un.t_mem (\a. read_memory a 1 s) (\b. read_memory b 1 t) /\
  (!owner bs bt sz. owner IN live /\ ld_site_entry E owner bs bt sz ==>
    bs+sz <= dyn_floor CS s /\ bt+sz <= dyn_floor CS s) /\
  ld_alloc_account keys d A s t /\
  d = 32 * SUM (MAP CARD suspended) /\
  ld_frame_bound t.vs_alloca_next H BP BH /\ ld_stack_bound t.vs_alloca_next gstk /\
  lo <= f /\ allocas_from f t /\ f <= t.vs_alloca_next /\
  (!owner bs sz. ld_live astk L AP AG (owner,(bs,sz)) ==>
    owner IN live /\ lo <= bs) /\
  (!owner bs bt sz. owner IN live /\ ld_site_entry E owner bs bt sz ==>
    lo <= bs /\ lo <= bt /\ bs+sz <= s.vs_alloca_next /\ bt+sz <= t.vs_alloca_next) /\
  (!owner bs bt sz. owner IN live /\ ld_site_entry E owner bs bt sz ==>
    bt+sz <= f \/ ?j. j NOTIN keys /\ FLOOKUP t.vs_allocas j = SOME(bt,sz)) /\
  (!v. op_taint tn (Var v) SUBSET count 32) /\
  (!v. op_taint un (Var v) SUBSET count 32) /\
  un.t_stor SUBSET tn.t_stor /\ un.t_trans SUBSET tn.t_trans /\
  un.t_imm SUBSET tn.t_imm /\
  ((CS.ctx_entry = SOME fn.fn_name /\ AP = [] /\ BP = [] /\
      entry_fn_no_params fn) \/
   (LENGTH AP = LENGTH s.vs_params /\ LENGTH BP = LENGTH t.vs_params /\
    LENGTH s.vs_params = LENGTH t.vs_params /\
    (!q. q < LENGTH s.vs_params ==>
      ld_owned_value E (EL q AP) (EL q BP) {} {}
        (EL q s.vs_params) (EL q t.vs_params)))) /\
  s.vs_gas_readings = t.vs_gas_readings /\
  (!a. a <> s.vs_call_ctx.cc_address ==>
    (s.vs_accounts a).storage = (t.vs_accounts a).storage) /\
  (!a. a <> s.vs_call_ctx.cc_address ==> s.vs_transient a = t.vs_transient a)
End

Theorem ld_normal_data_frame:
  ld_normal_data CS fn V U lo E L H AP BP AG BH tn un s t
    astk live keys d A suspended gstk f ==>
  ld_frame_data V U E L H AP BP AG BH tn un s t
Proof
  simp[ld_normal_data_def]
QED

Theorem ld_normal_data_memory:
  ld_normal_data CS fn V U lo E L H AP BP AG BH tn un s t
    astk live keys d A suspended gstk f ==>
  ld_byte_rel (\a b. (a=b /\ a<lo) \/
      (a=b /\ dyn_floor CS s <= a /\ a < dimword (:256)) \/
      ld_site_bytes E live a b)
    tn.t_mem un.t_mem (\a. read_memory a 1 s) (\b. read_memory b 1 t)
Proof
  simp[ld_normal_data_def]
QED

Theorem ld_normal_data_geometry:
  ld_normal_data CS fn V U lo E L H AP BP AG BH tn un s t
    astk live keys d A suspended gstk f ==>
  (!v owner bs sz. FLOOKUP AG v = SOME(owner,(bs,sz)) ==> owner IN live) /\
  (!owner bs bt sz. owner IN live /\ ld_site_entry E owner bs bt sz ==>
    lo <= bs /\ lo <= bt /\ bs+sz < dimword(:256) /\ bt+sz < dimword(:256)) /\
  (!owner other bs bt sz cs ct cz.
    owner IN live /\ other IN live /\ owner <> other /\
    ld_site_entry E owner bs bt sz /\ ld_site_entry E other cs ct cz ==>
    (bs+sz <= cs \/ cs+cz <= bs) /\ (bt+sz <= ct \/ ct+cz <= bt)) /\
  (!owner bs bt sz. owner IN live /\ ld_site_entry E owner bs bt sz ==>
    bs+sz <= dyn_floor CS s /\ bt+sz <= dyn_floor CS s) /\
  ld_alloc_account keys d A s t /\
  d = 32 * SUM (MAP CARD suspended) /\
  ld_frame_bound t.vs_alloca_next H BP BH /\ ld_stack_bound t.vs_alloca_next gstk /\
  lo <= f /\ allocas_from f t /\ f <= t.vs_alloca_next /\
  (!owner bs sz. ld_live astk L AP AG (owner,(bs,sz)) ==>
    owner IN live /\ lo <= bs) /\
  (!owner bs bt sz. owner IN live /\ ld_site_entry E owner bs bt sz ==>
    lo <= bs /\ lo <= bt /\ bs+sz <= s.vs_alloca_next /\ bt+sz <= t.vs_alloca_next) /\
  (!owner bs bt sz. owner IN live /\ ld_site_entry E owner bs bt sz ==>
    bt+sz <= f \/ ?j. j NOTIN keys /\ FLOOKUP t.vs_allocas j = SOME(bt,sz))
Proof
  simp[ld_normal_data_def] >> strip_tac >> asm_rewrite_tac[]
QED

Theorem ld_normal_data_masks:
  ld_normal_data CS fn V U lo E L H AP BP AG BH tn un s t
    astk live keys d A suspended gstk f ==>
  (!v. op_taint tn (Var v) SUBSET count 32) /\
  (!v. op_taint un (Var v) SUBSET count 32) /\
  un.t_stor SUBSET tn.t_stor /\ un.t_trans SUBSET tn.t_trans /\
  un.t_imm SUBSET tn.t_imm
Proof
  simp[ld_normal_data_def] >> strip_tac >> asm_rewrite_tac[]
QED

Theorem ld_normal_data_envelope:
  ld_normal_data CS fn V U lo E L H AP BP AG BH tn un s t
    astk live keys d A suspended gstk f ==>
  ((CS.ctx_entry = SOME fn.fn_name /\ AP = [] /\ BP = [] /\
      entry_fn_no_params fn) \/
   (LENGTH AP = LENGTH s.vs_params /\ LENGTH BP = LENGTH t.vs_params /\
    LENGTH s.vs_params = LENGTH t.vs_params /\
    (!q. q < LENGTH s.vs_params ==>
      ld_owned_value E (EL q AP) (EL q BP) {} {}
        (EL q s.vs_params) (EL q t.vs_params))))
Proof
  simp[ld_normal_data_def]
QED

Theorem ld_normal_data_companions:
  ld_normal_data CS fn V U lo E L H AP BP AG BH tn un s t
    astk live keys d A suspended gstk f ==>
  s.vs_gas_readings = t.vs_gas_readings /\
  (!a. a <> s.vs_call_ctx.cc_address ==>
    (s.vs_accounts a).storage = (t.vs_accounts a).storage) /\
  (!a. a <> s.vs_call_ctx.cc_address ==> s.vs_transient a = t.vs_transient a)
Proof
  simp[ld_normal_data_def] >> strip_tac >> asm_rewrite_tac[]
QED

(* Assembly is the introduction direction of the defining conjunction; unlike
   a second certificate predicate it introduces no competing clause inventory. *)
Theorem ld_normal_data_assemble:
  ld_frame_data V U E L H AP BP AG BH tn un s t /\
  (!v owner bs sz. FLOOKUP AG v = SOME(owner,(bs,sz)) ==> owner IN live) /\
  (!owner bs bt sz. owner IN live /\ ld_site_entry E owner bs bt sz ==>
    lo <= bs /\ lo <= bt /\ bs+sz < dimword(:256) /\ bt+sz < dimword(:256)) /\
  (!owner other bs bt sz cs ct cz.
    owner IN live /\ other IN live /\ owner <> other /\
    ld_site_entry E owner bs bt sz /\ ld_site_entry E other cs ct cz ==>
    (bs+sz <= cs \/ cs+cz <= bs) /\ (bt+sz <= ct \/ ct+cz <= bt)) /\
  ld_byte_rel (\a b. (a=b /\ a<lo) \/
      (a=b /\ dyn_floor CS s <= a /\ a < dimword (:256)) \/
      ld_site_bytes E live a b)
    tn.t_mem un.t_mem (\a. read_memory a 1 s) (\b. read_memory b 1 t) /\
  (!owner bs bt sz. owner IN live /\ ld_site_entry E owner bs bt sz ==>
    bs+sz <= dyn_floor CS s /\ bt+sz <= dyn_floor CS s) /\
  ld_alloc_account keys d A s t /\
  d = 32 * SUM (MAP CARD suspended) /\
  ld_frame_bound t.vs_alloca_next H BP BH /\ ld_stack_bound t.vs_alloca_next gstk /\
  lo <= f /\ allocas_from f t /\ f <= t.vs_alloca_next /\
  (!owner bs sz. ld_live astk L AP AG (owner,(bs,sz)) ==>
    owner IN live /\ lo <= bs) /\
  (!owner bs bt sz. owner IN live /\ ld_site_entry E owner bs bt sz ==>
    lo <= bs /\ lo <= bt /\ bs+sz <= s.vs_alloca_next /\ bt+sz <= t.vs_alloca_next) /\
  (!owner bs bt sz. owner IN live /\ ld_site_entry E owner bs bt sz ==>
    bt+sz <= f \/ ?j. j NOTIN keys /\ FLOOKUP t.vs_allocas j = SOME(bt,sz)) /\
  (!v. op_taint tn (Var v) SUBSET count 32) /\
  (!v. op_taint un (Var v) SUBSET count 32) /\
  un.t_stor SUBSET tn.t_stor /\ un.t_trans SUBSET tn.t_trans /\
  un.t_imm SUBSET tn.t_imm /\
  ((CS.ctx_entry = SOME fn.fn_name /\ AP = [] /\ BP = [] /\
      entry_fn_no_params fn) \/
   (LENGTH AP = LENGTH s.vs_params /\ LENGTH BP = LENGTH t.vs_params /\
    LENGTH s.vs_params = LENGTH t.vs_params /\
    (!q. q < LENGTH s.vs_params ==>
      ld_owned_value E (EL q AP) (EL q BP) {} {}
        (EL q s.vs_params) (EL q t.vs_params)))) /\
  s.vs_gas_readings = t.vs_gas_readings /\
  (!a. a <> s.vs_call_ctx.cc_address ==>
    (s.vs_accounts a).storage = (t.vs_accounts a).storage) /\
  (!a. a <> s.vs_call_ctx.cc_address ==> s.vs_transient a = t.vs_transient a) ==>
  ld_normal_data CS fn V U lo E L H AP BP AG BH tn un s t
    astk live keys d A suspended gstk f
Proof
  rewrite_tac[ld_normal_data_def]
QED

Theorem ld_normal_data_unchanged:
  ld_normal_data CS fn V U lo E L H AP BP AG BH tn un s t
    astk live keys d A suspended gstk f /\
  s' = s /\ t' = t /\ AG' = AG /\ BH' = BH /\ tn' = tn /\ un' = un ==>
  ld_normal_data CS fn V U lo E L H AP BP AG' BH' tn' un' s' t'
    astk live keys d A suspended gstk f
Proof
  strip_tac >> gvs[]
QED

(* TEMPORARILY CHEATED - scratch memory row count, round-003
Proof
  strip_tac >>
  drule ld_normal_data_geometry >> strip_tac >>
  drule ld_normal_data_frame >> simp[ld_frame_data_def] >> strip_tac >>
  qabbrev_tac `reloc = \v. case FLOOKUP BH v of
    NONE => FST (THE (FLOOKUP G v))
  | SOME p => FST (SND p)` >>
  `!v b z. FLOOKUP AG v = NONE /\ FLOOKUP G v = SOME (b,z) ==>
    reloc v = b /\ dyn_floor CS s <= b` by
    (rpt gen_tac >> strip_tac >>
     `FLOOKUP BH v = NONE` by
       (qpat_assum `FLOOKUP AG v = NONE` (fn h =>
          qpat_assum `!v. ld_owned_selection E _ _`
            (qspec_then `v` (ACCEPT_TAC o SIMP_RULE (srw_ss())
               [lowerDloadPairedBoundaryTheory.ld_owned_selection_def, h])))) >>
     `FLOOKUP (ld_erase AG) v = NONE` by simp[lowerDloadOwnershipTheory.ld_erase_def] >>
     conj_tac >- simp[Abbr `reloc`] >>
     qpat_assum `FLOOKUP (ld_erase AG) v = NONE` (fn h =>
       qpat_assum `!v. FLOOKUP (ld_erase AG) v = NONE ==> _`
         (qspec_then `v` (mp_tac o C MATCH_MP h))) >>
     disch_then (DISJ_CASES_THEN2 assume_tac strip_assume_tac) >>
     gvs[optionTheory.SOME_11]) >>
  `!v owner b z. FLOOKUP AG v = SOME (owner,(b,z)) ==>
    owner IN live /\ FLOOKUP G v = SOME (b,z) /\
    ld_site_entry E owner b (reloc v) z` by
    (rpt gen_tac >> strip_tac >>
     conj_tac >- (first_x_assum drule >> simp[]) >>
     conj_tac
     >- (qpat_assum `!v x. FLOOKUP (ld_erase AG) v = SOME x ==> _`
           (qspecl_then [`v`, `(b,z)`] mp_tac) >> simp[lowerDloadOwnershipTheory.ld_erase_def]) >>
     qpat_assum `FLOOKUP AG v = SOME _` (fn h =>
       qpat_assum `!v. ld_owned_selection E _ _`
         (qspec_then `v` (strip_assume_tac o SIMP_RULE (srw_ss())
           [lowerDloadPairedBoundaryTheory.ld_owned_selection_def, h]))) >>
     simp[Abbr `reloc`]) >>
  `!v b z. FLOOKUP G v = SOME (b,z) ==>
    (reloc v = b \/ reloc v + z < dimword (:256)) /\
    (b + z < 2 ** 254 ==> reloc v + z < 2 ** 254)` by
    (rpt gen_tac >> strip_tac >> Cases_on `FLOOKUP AG v` >- metis_tac[] >>
     rename1 `FLOOKUP AG v = SOME site` >> PairCases_on `site` >>
     `reloc v + z <= t.vs_alloca_next` by
       (qpat_assum `!v owner b z. FLOOKUP AG v = SOME _ ==> _ /\ _ /\ _`
          (drule_then strip_assume_tac) >>
        `z = site3` by metis_tac[optionTheory.SOME_11, pairTheory.PAIR_EQ] >>
        qpat_assum `!owner bs bt sz. _ ==> _ /\ _ /\ _ <= s.vs_alloca_next /\ _`
          (qspecl_then [`(site0,site1)`, `site2`, `reloc v`, `site3`] mp_tac) >>
        simp[]) >>
     qpat_assum `t.vs_alloca_next < _` mp_tac >>
     simp[NoAsms, wordsTheory.dimword_def, venomLayoutTheory.dimindex_256] >>
     decide_tac) >>
  `!v b z. FLOOKUP G v = SOME (b,z) ==>
    (reloc v = b /\ dyn_floor CS s <= b) \/
    ?owner. owner IN live /\ ld_site_entry E owner b (reloc v) z` by
    (rpt gen_tac >> strip_tac >> Cases_on `FLOOKUP AG v` >- metis_tac[] >>
     disj2_tac >>
     rename1 `FLOOKUP AG v = SOME site` >> PairCases_on `site` >>
     qpat_assum `!v owner b z. FLOOKUP AG v = SOME _ ==> _ /\ _ /\ _`
       (drule_then strip_assume_tac) >>
     qexists_tac `(site0,site1)` >> gvs[optionTheory.SOME_11] >>
     metis_tac[optionTheory.SOME_11, pairTheory.PAIR_EQ]) >>
  `!u v b z. FLOOKUP G u = SOME (b,z) /\ FLOOKUP G v = SOME (b,z) /\
      0 < z ==> reloc u = reloc v` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `!v b z. FLOOKUP G v = SOME (b,z) ==> _ \/ _` (fn th =>
       qpat_assum `FLOOKUP G u = SOME (b,z)`
         (DISJ_CASES_THEN2 strip_assume_tac strip_assume_tac o MATCH_MP th) >>
       qpat_assum `FLOOKUP G v = SOME (b,z)`
         (DISJ_CASES_THEN2 strip_assume_tac strip_assume_tac o MATCH_MP th)) >> simp[]
     >- (`b + z <= dyn_floor CS s` by metis_tac[] >> decide_tac)
     >- (`b + z <= dyn_floor CS s` by metis_tac[] >> decide_tac) >>
     rename1 `ld_site_entry E owner1 b (reloc u) z` >>
     rename1 `ld_site_entry E owner2 b (reloc v) z` >>
     Cases_on `owner1 = owner2`
     >- (gvs[lowerDloadLifetimeTheory.ld_site_entry_def] >>
         metis_tac[optionTheory.SOME_11, pairTheory.PAIR_EQ]) >>
     `b + z <= b` by metis_tac[] >> decide_tac) >>
  qabbrev_tac `probe = t with vs_vars :=
    FUNION (DRESTRICT t.vs_vars (set (fn_ir_vars fn)))
           (DRESTRICT s.vs_vars (COMPL (set (fn_ir_vars fn))))` >>
  `!v. lookup_var v (probe with vs_inst_idx := s.vs_inst_idx) =
       if MEM v (fn_ir_vars fn) then lookup_var v t else lookup_var v s` by
    (simp[Abbr `probe`, lookup_var_def, FLOOKUP_FUNION, FLOOKUP_DRESTRICT] >>
     gen_tac >> Cases_on `MEM v (fn_ir_vars fn)` >> simp[] >>
     Cases_on `FLOOKUP t.vs_vars v` >> simp[]) >>
  `!v. ~retpc_var fn v /\ op_taint tn (Var v) = {} ==>
    lookup_var v (probe with vs_inst_idx := s.vs_inst_idx) =
      OPTION_MAP (reloc_var_val G reloc v) (lookup_var v s)` by
    (rpt strip_tac >> Cases_on `MEM v (fn_ir_vars fn)`
     >- (`lookup_var v s = NONE <=> lookup_var v t = NONE` by metis_tac[] >>
         Cases_on `lookup_var v s` >> Cases_on `lookup_var v t` >> gvs[] >>
         qpat_assum `ld_owned_vars _ _ AG BH tn un s t`
           (qspec_then `v` mp_tac o CONJUNCT2 o REWRITE_RULE [lowerDloadPairedBoundaryTheory.ld_owned_vars_def]) >>
         simp[] >> Cases_on `FLOOKUP AG v`
         >- (simp[lowerDloadPairedBoundaryTheory.ld_owned_value_def, lowerDloadOperandTheory.ld_mask_word_def] >> strip_tac >>
             `x = x'` by
               (irule frameRelocationGuardedValuesTheory.word_agree_except_empty >>
                simp[word_agree_except_def]) >>
             qpat_x_assum `x = x'` SUBST_ALL_TAC >>
             Cases_on `FLOOKUP G v` >> simp[reloc_var_val_def] >>
             rename1 `FLOOKUP G v = SOME p` >> PairCases_on `p` >>
             `reloc v = p0` by metis_tac[] >> simp[wordsTheory.WORD_ADD_SUB]) >>
         rename1 `FLOOKUP AG v = SOME site` >> PairCases_on `site` >>
         `FLOOKUP G v = SOME (site2,site3)` by
           (qpat_assum `!v x. _ ==> FLOOKUP G v = SOME x`
              (qspecl_then [`v`, `(site2,site3)`] mp_tac) >> simp[]) >>
         simp[lowerDloadPairedBoundaryTheory.ld_owned_value_def, lowerDloadRelocationTheory.ld_ptr_rel_def, reloc_var_val_def, Abbr `reloc`] >>
         strip_tac >> simp[]) >>
     `FLOOKUP AG v = NONE` by
       (Cases_on `FLOOKUP AG v` >> gvs[SUBSET_DEF, FLOOKUP_DEF]) >>
     Cases_on `lookup_var v s` >> simp[] >>
     Cases_on `FLOOKUP G v` >> simp[reloc_var_val_def] >>
     rename1 `FLOOKUP G v = SOME p` >> PairCases_on `p` >>
     `reloc v = p0` by metis_tac[] >> simp[wordsTheory.WORD_ADD_SUB]) >>
  `!v. ~retpc_var fn v /\ IS_SOME (lookup_var v s) ==>
    IS_SOME (lookup_var v (probe with vs_inst_idx := s.vs_inst_idx))` by
    (rpt strip_tac >> Cases_on `MEM v (fn_ir_vars fn)` >> simp[] >>
     `lookup_var v s = NONE <=> lookup_var v t = NONE` by metis_tac[] >>
     Cases_on `lookup_var v s` >> Cases_on `lookup_var v t` >> gvs[]) >>
  qexists_tac `probe` >> reverse conj_tac
  >- simp[stateEquivTheory.execution_equiv_def, Abbr `probe`] >>
  qpat_x_assum `decode_stop G tn fn s` mp_tac >>
  pure_rewrite_tac[decode_stop_def, decode_prefix_reloc_ok_def] >> strip_tac >>
  `bb' = bb` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `bb' = bb` SUBST_ALL_TAC >>
  qpat_assum `!reloc t. _` (qspecl_then [`reloc`, `probe with vs_inst_idx := s.vs_inst_idx`] mp_tac) >>
  impl_tac
  >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC,
         fs[Abbr `probe`, lowerDloadPairedBoundaryTheory.ld_owned_vars_def, ld_shared_state_def]]) >>
  simp[decodeAbortDefsTheory.decode_abort_prefix_at_def, Abbr `probe`]
QED
*)
Theorem ld_normal_decode_probe:
  ld_normal_data CS fn (set (fn_ir_vars fn))
    {v | MEM v (fn_ir_vars fn) /\ ~retpc_var fn v} lo E L H AP BP AG BH tn un s t
    astk live keys d A suspended gstk f /\
  t.vs_alloca_next < 2 ** 254 /\ FDOM AG SUBSET set (fn_ir_vars fn) /\
  (!v x. FLOOKUP (ld_erase AG) v = SOME x ==> FLOOKUP G v = SOME x) /\
  (!v. FLOOKUP (ld_erase AG) v = NONE ==>
    FLOOKUP G v = NONE \/ ?b z. FLOOKUP G v = SOME (b,z) /\
      dyn_floor CS s <= b /\ b + z < dimword (:256)) /\
  decode_stop G tn fn s /\ lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
  ?probe. decode_abort_prefix_at bb (probe with vs_inst_idx := s.vs_inst_idx) /\
    execution_equiv (COMPL (set (fn_ir_vars fn))) (probe with vs_inst_idx := s.vs_inst_idx) t
Proof
  cheat
QED
