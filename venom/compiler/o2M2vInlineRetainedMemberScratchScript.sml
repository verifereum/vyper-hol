(* The original write-member derivation can use the same instruction
   records after the splice. Its singleton counts exclude the removed call. *)
Theory o2M2vInlineRetainedMemberScratch
Ancestors
  o2M2vStoreLineScratch functionInlinerSiteShape functionInlinerWf
  functionInlinerDefs venomInst list rich_list string

Theorem inline_one_site_retains_caller_nonphi_noninvoke:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,idx) /\
  MEM i (fn_insts caller) /\ i.inst_opcode <> PHI /\ i.inst_opcode <> INVOKE ==>
  MEM i (fn_insts out)
Proof
  strip_tac >>
  drule inline_one_site_retains_spliced_nonphi >> disch_then drule >>
  disch_then (qspec_then `i` irule) >> simp[] >>
  drule find_invoke_site_indices >> simp[] >> strip_tac >>
  irule splice_retains_unselected >> simp[oEL_THM] >> metis_tac[]
QED

Theorem singleton_writer_unique[local]:
  LENGTH (FILTER (\d. MEM x d.inst_outputs) (fn_insts fn)) = 1 /\
  MEM a (fn_insts fn) /\ MEM x a.inst_outputs /\
  MEM b (fn_insts fn) /\ MEM x b.inst_outputs ==> a = b
Proof
  simp[LENGTH_EQ_1] >> strip_tac >>
  rename1 `FILTER _ _ = [d]` >>
  `MEM a [d] /\ MEM b [d]` by
    (qpat_assum `FILTER _ _ = [d]` (pure_rewrite_tac o single o SYM) >>
     simp[MEM_FILTER]) >>
  fs[]
QED

Theorem m2v_inline_retained_write_member:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,idx) /\
  (!i x. MEM i (fn_insts caller) /\ MEM x i.inst_outputs ==>
         !s. x <> STRCAT (inline_prefix ist.is_inline_count) s) /\
  MEM a (fn_insts caller) /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
  (!x. ~MEM x (EL idx (EL b caller.fn_blocks).bb_instructions).inst_outputs /\
       (!s. x <> STRCAT (inline_prefix ist.is_inline_count) s) ==>
       LENGTH (FILTER (\i. MEM x i.inst_outputs) (fn_insts out)) =
       LENGTH (FILTER (\i. MEM x i.inst_outputs) (fn_insts caller))) ==>
  !w. m2v_write_member 0 caller ao w ==> m2v_write_member 0 out ao w
Proof
  strip_tac >>
  qabbrev_tac `call = EL idx (EL b caller.fn_blocks).bb_instructions` >>
  `MEM call (fn_insts caller) /\ call.inst_opcode = INVOKE` by
    (drule find_invoke_site_indices >> simp[Abbr `call`, fn_insts_def] >>
     metis_tac[EL_MEM, fmp_fn_insts_blocks_intro]) >>
  `!i x. MEM i (fn_insts caller) /\ MEM x i.inst_outputs /\
         i.inst_opcode <> PHI /\ i.inst_opcode <> INVOKE /\
         LENGTH (FILTER (\d. MEM x d.inst_outputs) (fn_insts caller)) = 1 ==>
         MEM i (fn_insts out) /\
         LENGTH (FILTER (\d. MEM x d.inst_outputs) (fn_insts out)) = 1` by
    (rpt strip_tac
     >- metis_tac[inline_one_site_retains_caller_nonphi_noninvoke] >>
     `~MEM x call.inst_outputs` by
       (strip_tac >>
        `i = call` by metis_tac[singleton_writer_unique] >> gvs[]) >>
     metis_tac[]) >>
  ho_match_mp_tac m2v_write_member_ind >> rpt conj_tac >> rpt strip_tac
  >- (irule m2v_write_member_root >>
      qpat_x_assum `!i x. _ ==> MEM i (fn_insts out) /\ _`
        (qspecl_then [`a`, `ao`] mp_tac) >> simp[])
  >- (rename1 `i.inst_outputs = [dst]` >>
      qpat_x_assum `!i x. _ ==> MEM i (fn_insts out) /\ _`
        (qspecl_then [`i`, `dst`] mp_tac) >>
      simp[] >> strip_tac >> irule m2v_write_member_assign >> simp[] >>
      qexists_tac `i` >> simp[]) >>
  rename1 `i.inst_outputs = [dst]` >>
  qpat_x_assum `!i x. _ ==> MEM i (fn_insts out) /\ _`
    (qspecl_then [`i`, `dst`] mp_tac) >>
  simp[] >> strip_tac >> irule m2v_write_member_offset >> simp[] >>
  qexists_tac `i` >> simp[]
QED
