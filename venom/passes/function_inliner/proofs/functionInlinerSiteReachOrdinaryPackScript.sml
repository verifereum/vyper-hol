Theory functionInlinerSiteReachOrdinaryPack
Ancestors
  functionInlinerSiteFitAllocNext
  functionInlinerSiteReachOrdinaryPost functionInlinerSiteReplayAdvance
  functionInlinerSiteReachSync functionInlinerSiteRun finite_map list

(* Moving the live cursor preserves the physical saved activations and the
   parameter view of the current target activation, also inside a clone. *)
Theorem inl_reach_ordinary_pack:
  inl_reach_aligned vs C C' lo D site s t w /\
  inl_reach_ordinary_post vs C C' lo D site s t w q u H ==>
  inl_reach_aligned vs C C' lo D site q u (inl_reach_ordinary_witness w q u H)
Proof
  PURE_REWRITE_TAC [inl_reach_aligned_def, inl_reach_ordinary_post_def,
                    inl_site_boundary_def, LET_THM] >>
  BETA_TAC >>
  PURE_REWRITE_TAC [SIMP_RULE bool_ss [LET_THM] inl_reach_ordinary_witness_fields] >>
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `inl_dynamic_geometry (dyn_floor C vs) w.rw_dyn q.rc_state u.rc_state` by
    (qpat_assum `inl_dynamic_geometry _ _ _ _` mp_tac >>
     PURE_REWRITE_TAC [inl_dynamic_geometry_def] >> asm_rewrite_tac[]) >>
  simp[] >>
  Cases_on `w.rw_coframes` >> fs[]
  >- (irule inl_fit_saved_advance >>
      qexistsl_tac [`w.rw_activation`, `w.rw_dyn`, `w.rw_sites`] >>
      simp[inl_reach_ordinary_witness_def, SUBMAP_REFL]) >>
  rename1 `case rest of [] => _ | _ => _` >> Cases_on `rest` >> fs[] >>
  gvs[] >>
  irule inl_fit_saved_advance >>
  qexistsl_tac [`w.rw_activation`, `w.rw_dyn`, `w.rw_sites`] >>
  simp[inl_reach_ordinary_witness_def, SUBMAP_REFL]
QED
