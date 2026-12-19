Theory o2ScfgDjumpSelectorTransport
Ancestors
  o2ScfgDjumpWitnessClass o2ScfgDjumpInvariantDefs venomWf venomInst cfgTransform sccpDefs list

val sel_dep_cases = CONJUNCTS (SPEC_ALL sel_dep_rules)

fun sel_nonphi_transport_tac n =
  qpat_x_assum `!v i bl bb. _` kall_tac >> rpt strip_tac >>
  rename1 `fn_def_of f v i` >>
  `fn_def_of g v i` by (first_x_assum irule >> simp[]) >>
  metis_tac[List.nth (sel_dep_cases, n)]

Triviality sel_dep_transport:
  (!v i. fn_def_of f v i /\ i.inst_opcode <> PHI ==> fn_def_of g v i) /\
  (!op k. lit_of f op k ==> lit_of g op k) /\
  (!op. cds_check local f op ==> cds_check local g op) /\
  (!v i bl bb.
    fn_def_of f v i /\ i.inst_opcode = PHI /\
    lookup_block bl f.fn_blocks = SOME bb /\ MEM i bb.bb_instructions /\
    (?l op. MEM (l,op) (sccp_phi_pairs i.inst_operands) /\ reachable f l /\ fn_succ f l bl)
    ==>
    ?j bl' out. fn_def_of g v j /\ j.inst_opcode = PHI /\
      lookup_block bl' g.fn_blocks = SOME out /\ MEM j out.bb_instructions /\
      (?l op. MEM (l,op) (sccp_phi_pairs j.inst_operands) /\ reachable g l /\ fn_succ g l bl') /\
      (!l op. MEM (l,op) (sccp_phi_pairs j.inst_operands) /\ reachable g l /\ fn_succ g l bl' ==>
        ?src. MEM (src,op) (sccp_phi_pairs i.inst_operands) /\ reachable f src /\ fn_succ f src bl)) ==>
  !op. sel_dep local f op ==> sel_dep local g op
Proof
  strip_tac >> ho_match_mp_tac sel_dep_ind >> rpt conj_tac
  >- sel_nonphi_transport_tac 0
  >- sel_nonphi_transport_tac 1
  >- sel_nonphi_transport_tac 2
  >- sel_nonphi_transport_tac 3
  >- sel_nonphi_transport_tac 4 >>
  rpt strip_tac >> rename1 `fn_def_of f v i` >>
  qpat_x_assum `!v i bl bb. _`
        (qspecl_then [`v`,`i`,`bl`,`bb`] mp_tac) >>
      simp[] >>
      impl_tac >- metis_tac[] >>
      disch_then (qx_choose_then `j` (qx_choose_then `bl'` (qx_choose_then `out` strip_assume_tac))) >>
      irule (List.last sel_dep_cases) >> metis_tac[]
QED


Theorem sel_dep_transport_with_cds_local:
  (!v i. fn_def_of f v i /\ i.inst_opcode <> PHI ==> fn_def_of g v i) /\
  (!i c. (i.inst_opcode = LT \/ i.inst_opcode = GT) /\
         cds_local f i c ==> cds_local g i c) /\
  (!v i bl bb.
    fn_def_of f v i /\ i.inst_opcode = PHI /\
    lookup_block bl f.fn_blocks = SOME bb /\ MEM i bb.bb_instructions /\
    (?l op. MEM (l,op) (sccp_phi_pairs i.inst_operands) /\ reachable f l /\ fn_succ f l bl)
    ==>
    ?j bl' out. fn_def_of g v j /\ j.inst_opcode = PHI /\
      lookup_block bl' g.fn_blocks = SOME out /\ MEM j out.bb_instructions /\
      (?l op. MEM (l,op) (sccp_phi_pairs j.inst_operands) /\ reachable g l /\ fn_succ g l bl') /\
      (!l op. MEM (l,op) (sccp_phi_pairs j.inst_operands) /\ reachable g l /\ fn_succ g l bl' ==>
        ?src. MEM (src,op) (sccp_phi_pairs i.inst_operands) /\ reachable f src /\ fn_succ f src bl)) ==>
  !op. sel_dep local f op ==> sel_dep local g op
Proof
  strip_tac >>
  mp_tac (Q.INST [`f` |-> `f`, `g` |-> `g`, `local` |-> `local`] sel_dep_transport) >>
  simp[] >> disch_then match_mp_tac >> conj_tac
  >- (qpat_x_assum `!v i bl bb. _` kall_tac >>
      ho_match_mp_tac lit_of_ind >> conj_tac
      >- simp[CONJUNCT1 (SPEC_ALL lit_of_rules)] >>
      rpt strip_tac >> `fn_def_of g z inst` by (first_x_assum irule >> simp[]) >>
      metis_tac[CONJUNCT2 (SPEC_ALL lit_of_rules)]) >>
  mp_tac (Q.INST [`f` |-> `f`, `g` |-> `g`, `local` |-> `local`] cds_check_transport) >> asm_rewrite_tac[]
QED


Theorem sccp_phi_pairs_well_formed:
  !ops. phi_well_formed ops ==>
    sccp_phi_pairs ops = MAP (\(lbl,v). (lbl,Var v)) (phi_pairs ops)
Proof
  recInduct phi_well_formed_ind >>
  simp[phi_well_formed_def, sccp_phi_pairs_def, phi_pairs_def] >>
  rpt strip_tac >> rename1 `~phi_well_formed (x::y::rest)` >>
  Cases_on `x` >> Cases_on `y` >>
  gvs[phi_well_formed_def, sccp_phi_pairs_def, phi_pairs_def]
QED
