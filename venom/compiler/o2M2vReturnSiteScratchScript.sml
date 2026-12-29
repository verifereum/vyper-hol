Theory o2M2vReturnSiteScratch
Ancestors
  o2M2vStoreLineCarryScratch o2M2vStoreTrialScratch o2PreWalkSingleWriters
  o2ForwardingStageMap

Definition m2v_return_site_fact_def:
  m2v_return_site_fact fn <=>
    !inst v rest.
      MEM inst (fn_insts fn) /\ inst.inst_opcode = RETURN /\
      inst.inst_operands = Var v :: rest ==>
      ?d. MEM d (fn_insts fn) /\ MEM v d.inst_outputs /\
          (!i. MEM i (fn_insts fn) /\ MEM v i.inst_outputs ==> i = d) /\
          ((d.inst_opcode = ALLOCA /\
            (d.inst_operands = [Lit 32w] ==> ?n. rest = [Lit n] /\ w2n n <= 32)) \/
           (d.inst_opcode = ADD /\
            ?b c e. d.inst_operands = [Var b; Lit c] /\ c <> 0w /\
              MEM e (fn_insts fn) /\ e.inst_opcode = ALLOCA /\ MEM b e.inst_outputs /\
              (!i. MEM i (fn_insts fn) /\ MEM b i.inst_outputs ==> i = e)))
End

Theorem m2v_return_site_size_line:
  !k fn. m2v_return_site_fact fn ==> m2v_return_size_line k fn
Proof
  simp[m2v_return_site_fact_def, o2M2vStoreLineScratchTheory.m2v_return_size_line_def] >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  `~is_sccp_foldable ALLOCA` by simp[sccpDefsTheory.is_sccp_foldable_def] >>
  `!e u off.
      e.inst_opcode = ALLOCA /\
      (!i. MEM i (fn_insts fn) /\ MEM u i.inst_outputs ==> i = e) /\
      m2v_addr_at k fn ao u off ==>
      u = ao /\ off = 0w` by
    (rpt gen_tac >> strip_tac >>
     qpat_x_assum `m2v_addr_at _ _ _ _ _` mp_tac >>
     simp[Once o2M2vStoreLineScratchTheory.m2v_addr_at_cases] >> strip_tac >> gvs[] >>
     rename1 `writer.inst_outputs = [u]` >>
     qpat_x_assum `!i. MEM i (fn_insts fn) /\ MEM u i.inst_outputs ==> i = e`
       (qspec_then `writer` mp_tac) >>
     simp[] >> disch_then SUBST_ALL_TAC >> gvs[]) >>
  qpat_x_assum `!inst v rest. _`
    (qspecl_then [`inst`, `v`, `rest`] mp_tac) >>
  simp[] >> disch_then (qx_choose_then `d` strip_assume_tac)
  >- (`v = ao` by metis_tac[] >>
      `a = d` by
        (qpat_x_assum `!i. MEM i (fn_insts fn) /\ MEM v i.inst_outputs ==> i = d`
           (qspec_then `a` mp_tac) >> simp[]) >>
      gvs[]) >>
  `v <> ao` by
    (strip_tac >>
     qpat_x_assum `!i. MEM i (fn_insts fn) /\ MEM v i.inst_outputs ==> i = d`
       (qspec_then `a` mp_tac) >>
     simp[] >> disch_then SUBST_ALL_TAC >> gvs[]) >>
  rename1 `d.inst_operands = [Var b; Lit c]` >>
  `?p. m2v_addr_at k fn ao b p /\ p + c = 0w` by
    (qpat_x_assum `!e u off. _ ==> u = ao /\ off = 0w` kall_tac >>
     qpat_x_assum `!i. MEM i (fn_insts fn) /\ MEM b i.inst_outputs ==> i = e` kall_tac >>
     qpat_x_assum `m2v_addr_at _ _ _ v 0w` mp_tac >>
     CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [o2M2vStoreLineScratchTheory.m2v_addr_at_cases])) >>
     strip_tac >>
     rename1 `writer.inst_outputs = [v]` >>
     `writer = d` by
       (qpat_x_assum `!i. MEM i (fn_insts fn) /\ MEM v i.inst_outputs ==> i = d`
          (qspec_then `writer` mp_tac) >> simp[]) >>
     gvs[] >> metis_tac[]) >>
  `p = 0w` by
    (qpat_x_assum `!e u off. _ ==> u = ao /\ off = 0w`
       (qspecl_then [`e`, `b`, `p`] mp_tac) >> simp[]) >>
  fs[]
QED
