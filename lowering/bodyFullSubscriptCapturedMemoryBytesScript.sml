(* A captured memory window survives an index that leaves scopes unchanged. *)
Theory bodyFullSubscriptCapturedMemoryBytes
Ancestors
  loweringPosts valueEncodingProofs

Theorem vv_at_memory_bytes_same_scopes:
  vv_at cenv cx ty sa sb es r (LocatedValue ty p) s /\
  p.ptr_location = LocMemory /\
  read_result cx r es = (INL v,es) /\
  evaluate_type (get_tenv cx) ty = SOME tv /\
  eval_operand p.ptr_operand s = SOME w /\
  es'.scopes = es.scopes /\ wb_frame cenv es es' sb s s' ==>
  mem_bytes_at (w2n w) (val_footprint tv v) s'.vs_memory =
    mem_bytes_at (w2n w) (val_footprint tv v) s.vs_memory
Proof
  strip_tac >>
  qpat_x_assum `vv_at _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[vv_at_def] >> strip_tac >> gvs[]
  >- (fs[wb_frame_def] >>
      `mem_bytes_at b sz s'.vs_memory = mem_bytes_at b sz s.vs_memory` by
        (first_x_assum irule >> simp[] >> metis_tac[]) >>
      drule mem_bytes_at_agree_window >> simp[])
  >- (fs[wb_frame_def, locals_kept_def] >>
      `mem_bytes_at b sz s'.vs_memory = mem_bytes_at b sz s.vs_memory` by
        metis_tac[] >>
      drule mem_bytes_at_agree_window >> simp[]) >>
  simp[valueEncodingDefsTheory.mem_bytes_at_def]
QED
