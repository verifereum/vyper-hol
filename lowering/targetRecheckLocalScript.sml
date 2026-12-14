Theory targetRecheckLocal
Ancestors
  list vyperAST vyperInterpreter vyperLocalAccessFrame vyperState
  vyperStatePreservation vyperSubscriptOverlap

Triviality target_local_read_to_expr:
  !t. MEM (ReadAcc (LocalRef id)) (accesses_target t) ==>
      MEM (ReadAcc (LocalRef id)) (accesses_expr (target_to_expr t))
Proof
  completeInduct_on `base_assignment_target_size t` >> Cases_on `t` >>
  rw[target_to_expr_def, accesses_expr_def, MEM_APPEND, expr_size_def] >>
  first_x_assum (qspec_then `base_assignment_target_size b` mp_tac) >>
  simp[] >> disch_then (qspec_then `b` mp_tac) >> simp[]
QED

Triviality local_read_survives_filter:
  !mods accs. MEM (ReadAcc (LocalRef id)) accs ==>
    MEM (LocalRef id) (nonconstant_reads mods accs)
Proof
  recInduct nonconstant_reads_ind >> rw[nonconstant_reads_def] >>
  rpt (CASE_TAC >> gvs[]) >> metis_tac[]
QED

Triviality local_write_overlaps_read:
  !reads. MEM (LocalRef id) reads /\ MEM (WriteAcc (LocalRef id)) accs ==>
    any_written reads accs
Proof
  Induct >> simp[any_written_def] >> metis_tac[]
QED

Triviality skipped_target_recheck_local_unwritten:
  MEM (ReadAcc (LocalRef id)) (accesses_expr (target_to_expr t)) /\
  ~target_argument_overlap mods t e ==>
  ~MEM (WriteAcc (LocalRef id)) (accesses_expr e)
Proof
  strip_tac >> strip_tac >>
  `MEM (LocalRef id) (nonconstant_reads mods (expr_accesses mods (target_to_expr t)))` by
    (irule local_read_survives_filter >> simp[expr_accesses_def]) >>
  `any_written (nonconstant_reads mods (expr_accesses mods (target_to_expr t)))
       (expr_accesses mods e)` by
    (irule local_write_overlaps_read >> qexists_tac `id` >> fs[expr_accesses_def]) >>
  gvs[target_argument_overlap_def] >>
  Cases_on `nonconstant_reads mods (expr_accesses mods (target_to_expr t))` >> gvs[]
QED

Theorem skipped_target_recheck_local_frame:
  eval_target_reference cx t st = (INL (PlaceR (MemoryPlace id path),sites),mid) /\
  ~target_argument_rechecks cx t e /\
  bind (eval_expr cx e) (read_result cx) (mid with gas_obs := gs) = (res,fin) ==>
  lookup_scopes id fin.scopes = lookup_scopes id mid.scopes
Proof
  strip_tac >>
  `eval_base_place cx t st = (INL (PlaceR (MemoryPlace id path)),mid)` by
    metis_tac[eval_base_place_reference_bridge] >>
  drule eval_base_place_memory_read >> strip_tac >>
  drule target_local_read_to_expr >> strip_tac >>
  qpat_x_assum `~target_argument_rechecks _ _ _`
    (assume_tac o REWRITE_RULE [target_argument_rechecks_def]) >>
  drule_all skipped_target_recheck_local_unwritten >> strip_tac >>
  drule bind_split >> strip_tac >>
  drule_all eval_expr_unwritten_local >> simp[] >>
  metis_tac[read_result_state]
QED
