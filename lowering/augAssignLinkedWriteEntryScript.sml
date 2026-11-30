(* Frame projections and read-only steps for linked immutable writeback. *)
Theory augAssignLinkedWriteEntry
Ancestors
  bodyFullPostsMods bodyFullShadowBodyInv bodyInvSplit bodyPtrDefs stateRelProj
  exprLoweringProps loweringStateRelDefs loweringPosts exprSimProps
  exprSimWordArgs wordArgsPtr

Theorem augassign_store_immutable_frame:
  stmt_state_rel H ctx func cenv cx es s ==>
  immutable_frame_mods func cenv cx es s
Proof
  simp[stmt_state_rel_def, state_rel_def, immutable_frame_mods_def,
       immutables_rel_mods_def, immutable_alloca_sep_mods_def]
QED

Theorem augassign_store_linked_ghost:
  (dead_lo_ok_mods H D lo cenv cx <=> dead_lo_ok H D lo cenv cx) /\
  (ghost_inv_at_mods D lo d cenv cx es G tn s <=> ghost_inv_at D lo d cenv cx es G tn s)
Proof
  simp[dead_lo_ok_mods_def, dead_lo_ok_def, ghost_inv_at_mods_def, ghost_inv_at_def]
QED

Theorem augassign_readonly_wb_frame:
  t.vs_memory = s.vs_memory /\ t.vs_allocas = s.vs_allocas /\
  (!x w. not_fresh_at sa x /\ lookup_var x s = SOME w ==> lookup_var x t = SOME w) ==>
  wb_frame cenv es es sa s t
Proof
  strip_tac >> simp[wb_frame_def, locals_kept_mem]
QED

(* Sequence two expression frames and the corresponding protected-byte facts. *)
Theorem augassign_join_wb_ghost:
  stmt_state_rel (H : (bool # 256 word # type_value) list # num list)
    ctx func cenv cx es s /\ local_ptrs_reserved cenv sa /\
  MAP FDOM es'.scopes = MAP FDOM es.scopes /\
  sa.cs_next_var <= sm.cs_next_var /\ sa.cs_next_id <= sm.cs_next_id /\
  wb_frame cenv es es' sa s t /\ wb_frame cenv es' ef sm t u /\
  ghost_kept_at lo cenv es sa G tn s Gmid tnt /\
  ghost_kept_at lo cenv es' sm Gmid tnt t Gu tnu ==>
  wb_frame cenv es ef sa s u /\ ghost_kept_at lo cenv es sa G tn s Gu tnu
Proof
  strip_tac >> conj_tac
  >- (irule (INST_TYPE [alpha |-> ``:256``] wb_frame_trans) >> simp[] >>
      conj_tac >- (qexistsl_tac [`es'`,`sm`,`t`] >> simp[]) >>
      qexistsl_tac [`H`,`ctx`,`cx`,`func`] >> simp[]) >>
  qpat_assum `stmt_state_rel _ _ _ _ _ _ _`
    (mp_then Any mp_tac ghost_kept_at_wb_trans) >>
  disch_then irule >>
  qpat_assum `ghost_kept_at _ _ _ _ _ _ _ Gmid _` (irule_at Any) >>
  qpat_assum `ghost_kept_at _ _ _ _ Gmid _ _ _ _` (irule_at Any) >>
  qpat_assum `wb_frame _ _ _ _ s t` (irule_at Any) >> simp[]
QED
