Theory o1LabelFlowCfgIteration
Ancestors
  o1LabelFlowCfgSplitPreservation o1ContractCfgNormStep o1ContractCfgNorm
  cfgNormSupplySim cfgNormSupplyProofs cfgNormDefs codegenSymRel
  irSupply list

Theorem cfg_norm_round_supply_label_flow_invariants:
  wf_function fn /\ ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  label_flow_ok (ctx with ctx_functions := [fn]) /\
  cfg_norm_round_supply s fn = SOME (fn',changed,rels,s') ==>
  wf_function fn' /\ ir_supply_covers_fn s' fn' /\ ir_supply_inst_ok s' /\
  label_flow_ok (ctx with ctx_functions := [fn'])
Proof
  strip_tac >>
  `RTC cfg_norm_split_step (s,fn) (s',fn')` by metis_tac[cfg_norm_round_supply_cases] >>
  mp_tac (Q.INST [`P` |-> `\s f. wf_function f /\ ir_supply_covers_fn s f /\
    ir_supply_inst_ok s /\ label_flow_ok (ctx with ctx_functions := [f])`]
    cfg_norm_split_steps_invariant) >>
  BETA_TAC >> impl_tac
  >- (rpt gen_tac >> strip_tac >>
      rename1 `insert_split_supply initial f pred target = (g,t)` >>
      `wf_function g` by metis_tac[insert_split_supply_wf_function] >>
      drule_all insert_split_supply_ir_covered >> strip_tac >> simp[] >>
      drule insert_split_supply_labels >> strip_tac >>
      `label_flow_ok ((ctx with ctx_functions := [f]) with ctx_functions := [g])` by
        (irule cfg_split_label_flow_ok >> simp[] >> metis_tac[]) >>
      fs[]) >>
  disch_then (qspecl_then [`s`,`fn`,`s'`,`fn'`] mp_tac) >> simp[]
QED

Theorem cfg_norm_iter_supply_label_flow_invariants:
  !n s fn fn' s' rels.
  wf_function fn /\ ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  label_flow_ok (ctx with ctx_functions := [fn]) /\
  cfg_norm_iter_supply n s fn = SOME (fn',rels,s') ==>
  wf_function fn' /\ ir_supply_covers_fn s' fn' /\ ir_supply_inst_ok s' /\
  label_flow_ok (ctx with ctx_functions := [fn'])
Proof
  Induct >- simp[cfg_norm_iter_supply_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `cfg_norm_round_supply s fn`
  >- gvs[cfg_norm_iter_supply_def] >>
  PairCases_on `x` >>
  rename1 `cfg_norm_round_supply s fn = SOME (mid,changed,round_rels,s1)` >>
  drule_all cfg_norm_round_supply_label_flow_invariants >> strip_tac >>
  Cases_on `changed`
  >- (gvs[cfg_norm_iter_supply_def, AllCaseEqs()] >> metis_tac[]) >>
  gvs[cfg_norm_iter_supply_def]
QED

Theorem cfg_norm_function_supply_label_flow_ok:
  wf_function fn /\ ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  label_flow_ok (ctx with ctx_functions := [fn]) /\
  cfg_norm_function_supply s fn = SOME (fn',rels,s') ==>
  label_flow_ok (ctx with ctx_functions := [fn'])
Proof
  simp[cfg_norm_function_supply_def] >>
  metis_tac[cfg_norm_iter_supply_label_flow_invariants]
QED

Theorem cfg_norm_row_label_flow_ok:
  fn_pass_step rpolicy (CFP_Simple VP_CFGNormalization) observed s fn out /\
  wf_function fn /\ label_flow_ok (ctx with ctx_functions := [fn]) ==>
  label_flow_ok (ctx with ctx_functions := [out.fpo_function])
Proof
  strip_tac >> drule cfg_norm_pass_step_replay >> strip_tac >>
  metis_tac[cfg_norm_function_supply_label_flow_ok]
QED
