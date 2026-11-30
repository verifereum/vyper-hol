(* A successful creation frame supplies the source world for later calls. *)
Theory e2eDeployHandoff
Ancestors
  e2eDeployed e2eDefs e2eDeployDefs e2eDeployEntry e2eCorrectness
  asmOptimizer compileVyper callTrace frameOutcome vfmRunCall vyperInterpreter

Theorem e2e_deploy_handoff:
  !fin policy tops deploy_bc runtime_bc am tx es H es'.
    fin IN accepted_finalizers /\
    compile_vyper fin policy tops = SOME (deploy_bc, runtime_bc) /\
    deploy_typing_ok tops am tx /\
    deploy_entry_rel tops deploy_bc am tx es /\
    LENGTH (call_trace es) < 2 ** 64 /\
    horizon_ok H /\
    deploy_within H tops am tx es /\
    run_call es = SOME (INR NONE, es') /\
    ~MEM tx.target es'.rollback.toDelete
    ==>
    ?gs am' rqs.
      load_contract (SOME (MAP SND (call_trace es))) gs am tx
        [(NONE, tops)] [] = INL (am', rqs) /\
      deploy_result_rel_at gs tops runtime_bc am tx es (INR NONE) es' /\
      deployed H tops runtime_bc (next_source_machine am' es') tx.target
Proof
  rpt gen_tac >> strip_tac >>
  `!exc out lgs. ~frame_outcome es (INR NONE) es' (SOME exc) out lgs` by
    (rpt strip_tac >> fs[frame_outcome_def] >> Cases_on `rest` >> fs[]) >>
  drule_all e2e_deploy_correctness_deployed >>
  simp[pairTheory.PAIR_EQ] >> strip_tac
  >- (fs[frame_starved_def] >> metis_tac[]) >>
  qpat_x_assum `gas_readings_rel _ _`
    (strip_assume_tac o REWRITE_RULE [gas_readings_rel_def]) >>
  qabbrev_tac `gs = MAP THE slots` >>
  `LIST_REL (\slot w. slot = NONE \/ slot = SOME w) slots gs` by
    (simp[Abbr `gs`, listTheory.LIST_REL_MAP2] >>
     irule listTheory.EVERY2_refl >> Cases >> simp[]) >>
  qpat_x_assum `!gobs tail. _` (qspecl_then [`gs`, `[]`] mp_tac) >>
  simp[] >> strip_tac >>
  qexists_tac `gs` >>
  Cases_on `load_contract (SOME (MAP SND (call_trace es))) gs am tx
              [(NONE, tops)] []`
  >- (rename1 `load_contract _ _ _ _ _ _ = INL result` >>
      PairCases_on `result` >> gvs[] >> metis_tac[]) >>
  rename1 `load_contract _ _ _ _ _ _ = INR exc` >>
  fs[deploy_result_rel_at_def, deploy_result_rel_def] >>
  Cases_on `exc` >> fs[exception_outcome_rel_def] >> metis_tac[]
QED
