Theory guardCompilerReadingsDirect
Ancestors
  callTrace extCallOracle e2eComposition vyperLoweringCorrect ptrDiscipline venomState list

Theorem guard_compiler_readings_direct_case:
  k < LENGTH (call_requests es) /\
  request_agree_except D (EL k s'.vs_requests) (EL k (call_requests es)) /\
  s.vs_outcomes <> [] /\
  MEM (EL k (call_requests es), HD s.vs_outcomes) (call_trace es) /\
  request_agree H tx.target rq (EL k s'.vs_requests) /\
  co = (if s.vs_outcomes = [] then failed_outcome rq else HD s.vs_outcomes) /\
  D = external_call_dead H tx (res,am',rqs) ==>
  ?rq'. MEM (rq',co) (call_trace es) /\ request_agree H tx.target rq rq'
Proof
  strip_tac >>
  qexists_tac `EL k (call_requests es)` >> simp[] >>
  irule request_agree_dead_trans >> metis_tac[]
QED
