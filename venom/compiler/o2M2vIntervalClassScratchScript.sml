(* Scratch: no old instruction reads a member of the address class of a slot
   minted after the cut.  Statement only. *)
Theory o2M2vIntervalClassScratch
Ancestors
  o2M2vStoreLineScratch loweringShapeDefs

(* An output v computed from a variable is new to the list so far, or is
   written back: v := u, where u was computed earlier from no variable but v
   that m2v_addr_member's phi and fold rules follow at row 0. *)
Definition prefix_def_order_ok_def:
  prefix_def_order_ok insts <=>
    !pre d post v u.
      insts = pre ++ [d] ++ post /\ d.inst_outputs = [v] /\
      MEM (Var u) d.inst_operands ==>
      EVERY (\i. ~MEM (Var v) i.inst_operands) pre \/
      d.inst_opcode = ASSIGN /\ d.inst_operands = [Var u] /\
      ?inc. MEM inc pre /\ inc.inst_opcode <> ASSIGN /\
            inc.inst_opcode <> ALLOCA /\ inc.inst_outputs = [u] /\
            !w. MEM (Var w) inc.inst_operands /\
                (inc.inst_opcode = PHI \/
                 is_sccp_foldable inc.inst_opcode /\
                 (inc.inst_opcode = ADD \/ inc.inst_opcode = SUB ==>
                  ?c. MEM (Lit c) inc.inst_operands)) ==>
                w = v
End

(* The shape state's definition-order conjunct gives the fact. *)
Theorem shape_base_state_prefix_def_order_ok:
  shape_base_state st ==> prefix_def_order_ok (state_insts st)
Proof
  cheat
QED

Triviality prefix_class_step:
  whole = old ++ tail /\ prefix_def_order_ok whole /\
  (!i j v. MEM i whole /\ MEM j whole /\ i.inst_opcode <> ASSIGN /\
           MEM v i.inst_outputs /\ MEM v j.inst_outputs ==> j = i) /\
  MEM d whole /\ d.inst_outputs = [v] /\ MEM (Var u) d.inst_operands /\
  (d.inst_opcode = ASSIGN \/ d.inst_opcode = PHI \/
   is_sccp_foldable d.inst_opcode /\
   (d.inst_opcode = ADD \/ d.inst_opcode = SUB ==>
    ?c. MEM (Lit c) d.inst_operands)) /\
  EVERY (\i. ~MEM (Var u) i.inst_operands) old /\
  (!e. MEM e whole /\ e.inst_outputs = [u] /\
       e.inst_opcode <> ASSIGN /\ e.inst_opcode <> ALLOCA ==>
       ?w. MEM (Var w) e.inst_operands /\
           (e.inst_opcode = PHI \/ is_sccp_foldable e.inst_opcode /\
            (e.inst_opcode = ADD \/ e.inst_opcode = SUB ==>
             ?c. MEM (Lit c) e.inst_operands)) /\
           EVERY (\i. ~MEM (Var w) i.inst_operands) old) ==>
  EVERY (\i. ~MEM (Var v) i.inst_operands) old /\
  (!e. MEM e whole /\ e.inst_outputs = [v] /\
       e.inst_opcode <> ASSIGN /\ e.inst_opcode <> ALLOCA ==>
       ?w. MEM (Var w) e.inst_operands /\
           (e.inst_opcode = PHI \/ is_sccp_foldable e.inst_opcode /\
            (e.inst_opcode = ADD \/ e.inst_opcode = SUB ==>
             ?c. MEM (Lit c) e.inst_operands)) /\
           EVERY (\i. ~MEM (Var w) i.inst_operands) old)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> conj_tac
  >- (
    `~MEM d old` by (fs[listTheory.EVERY_MEM] >> metis_tac[]) >>
    `MEM d tail` by (
      qpat_x_assum `whole = old ++ tail` SUBST_ALL_TAC >>
      fs[listTheory.MEM_APPEND]) >>
    pop_assum (strip_assume_tac o REWRITE_RULE [listTheory.MEM_SPLIT]) >>
    rename1 `tail = pre ++ d::post` >>
    `whole = (old ++ pre) ++ [d] ++ post` by (
      qpat_x_assum `whole = old ++ tail` SUBST1_TAC >>
      qpat_x_assum `tail = pre ++ d::post` SUBST1_TAC >>
      REWRITE_TAC [GSYM listTheory.APPEND_ASSOC, listTheory.APPEND]) >>
    qpat_x_assum `prefix_def_order_ok whole` (mp_tac o REWRITE_RULE [prefix_def_order_ok_def]) >>
    disch_then (qspecl_then [`old ++ pre`,`d`,`post`,`v`,`u`] mp_tac) >>
    impl_tac >- simp[] >> strip_tac
    >- fs[listTheory.EVERY_APPEND] >>
    `MEM inc whole` by (
      qpat_x_assum `whole = (old ++ pre) ++ [d] ++ post` SUBST1_TAC >>
      fs[listTheory.MEM_APPEND]) >>
    qpat_x_assum `!e. MEM e whole /\ e.inst_outputs = [u] /\ _ ==> _`
      (qspec_then `inc` mp_tac) >>
    impl_tac >- simp[] >>
    disch_then (qx_choose_then `w` strip_assume_tac) >>
    `w = v` by metis_tac[] >>
    fs[]) >>
  rpt gen_tac >> strip_tac >>
  `d = e` by (
    qpat_x_assum `!i j v. MEM i whole /\ _ ==> j = i`
      (qspecl_then [`e`,`d`,`v`] mp_tac) >>
    simp[]) >>
  qexists_tac `u` >>
  qpat_x_assum `d = e` (SUBST_ALL_TAC o SYM) >>
  simp[] >> metis_tac[]
QED

Triviality prefix_class_ind:
  whole = old ++ tail /\
  (!i. MEM i (fn_insts func) ==> MEM i whole) /\
  EVERY (\i. ~MEM (Var ao) i.inst_operands) old /\
  prefix_def_order_ok whole /\
  (!i j v. MEM i whole /\ MEM j whole /\ i.inst_opcode <> ASSIGN /\
           MEM v i.inst_outputs /\ MEM v j.inst_outputs ==> j = i) /\
  (?a. MEM a whole /\ a.inst_opcode = ALLOCA /\ MEM ao a.inst_outputs) ==>
  !v. m2v_addr_member k func ao v ==>
      EVERY (\i. ~MEM (Var v) i.inst_operands) old /\
      (!e. MEM e whole /\ e.inst_outputs = [v] /\
           e.inst_opcode <> ASSIGN /\ e.inst_opcode <> ALLOCA ==>
           ?w. MEM (Var w) e.inst_operands /\
               (e.inst_opcode = PHI \/ is_sccp_foldable e.inst_opcode /\
                (e.inst_opcode = ADD \/ e.inst_opcode = SUB ==>
                 ?c. MEM (Lit c) e.inst_operands)) /\
               EVERY (\i. ~MEM (Var w) i.inst_operands) old)
Proof
  strip_tac >> ho_match_mp_tac m2v_addr_member_ind >> rpt conj_tac
  >- first_assum ACCEPT_TAC
  >- (
    rpt gen_tac >> strip_tac >>
    `e = a` by (
      qpat_x_assum `!i j v. MEM i whole /\ _ ==> j = i`
        (qspecl_then [`a`,`e`,`ao`] mp_tac) >>
      simp[]) >>
    fs[]) >>
  rpt gen_tac >> strip_tac >>
  `MEM i whole` by metis_tac[] >>
  rename1 `i.inst_outputs = [dst]` >>
  mp_tac (Q.INST [`d` |-> `i`, `u` |-> `v`, `v` |-> `dst`]
           prefix_class_step) >>
  (impl_tac
   >- (rpt conj_tac >> ASM_REWRITE_TAC [listTheory.MEM] >>
       metis_tac[]) >>
   disch_then ACCEPT_TAC)
QED

Theorem prefix_addr_class_not_operand:
  !sb sf func ao.
    cs_extends sb sf /\
    (!i. MEM i (fn_insts func) ==> MEM i (state_insts sf)) /\
    EVERY (\i. ~MEM (Var ao) i.inst_operands) (state_insts sb) /\
    prefix_def_order_ok (state_insts sf) /\
    (!i j v. MEM i (state_insts sf) /\ MEM j (state_insts sf) /\
             i.inst_opcode <> ASSIGN /\
             MEM v i.inst_outputs /\ MEM v j.inst_outputs ==> j = i) /\
    (?a. MEM a (state_insts sf) /\ a.inst_opcode = ALLOCA /\
         MEM ao a.inst_outputs) ==>
    !v i. m2v_addr_member 0 func ao v /\ MEM i (state_insts sb) ==>
          ~MEM (Var v) i.inst_operands
Proof
  rpt gen_tac >> strip_tac >>
  drule state_insts_cs_extends >> strip_tac >>
  rpt strip_tac >>
  mp_tac (Q.INST [`whole` |-> `state_insts sf`,
                  `old` |-> `state_insts sb`,
                  `tail` |-> `added_insts sb sf`,
                  `func` |-> `func`, `ao` |-> `ao`, `k` |-> `0`]
                 prefix_class_ind) >>
  impl_tac >- metis_tac[] >>
  disch_then (qspec_then `v` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (mp_tac o REWRITE_RULE [listTheory.EVERY_MEM] o CONJUNCT1) >>
  disch_then (qspec_then `i` mp_tac) >>
  simp[]
QED
