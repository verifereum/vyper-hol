Theory makeSsaCurrentPrefixEndpoints
Ancestors
  makeSsaCurrentPrefixMaps list

Theorem current_prefix_back_endpoint_cases:
  !xs M z x. current_prefix_back owner xs M z x ==>
    (FLOOKUP M z = SOME x /\
      EVERY (\inst. ~MEM z inst.inst_outputs) xs) \/
    ?before inst after dst v.
      xs = before ++ inst::after /\
      EVERY (\i. ~MEM z i.inst_outputs) before /\
      inst.inst_opcode = ASSIGN /\ inst.inst_outputs = [dst] /\
      inst.inst_operands = [Var z] /\ owner z x /\
      current_prefix_back owner after M dst v
Proof
  Induct >> simp[current_prefix_back_def] >>
  rpt gen_tac >> simp[current_prefix_pull_def] >> strip_tac
  >- (disj2_tac >> qexistsl_tac [`[]`, `h`, `xs`, `d`, `v`] >> simp[]) >>
  first_x_assum drule >> strip_tac
  >- (disj1_tac >> simp[]) >>
  disj2_tac >> qexistsl_tac [`h::before`, `inst`, `after`, `dst`, `v`] >> simp[]
QED
