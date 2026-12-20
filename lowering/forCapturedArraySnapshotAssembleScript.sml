(* Compose a fixed array snapshot with its reached iteration outcome. *)
Theory forCapturedArraySnapshotAssemble
Ancestors
  bodyFullForArrayComposeMods bodyAugGuardedPrefixMods bodyFullForExprCut
  gasOutcomeFullBindMods gasOutcomeFullCompose gasExemptCertMods
  gasOutcomeFullMods gasOutcomeFull gasExplicitSites
  vyperInterpreter vyperState vyperTyping vyperValueOperation
  vyperStorageTrace vyperStorageFootprint fragGasOriginPtr stmtSimDefs
  compileEnv venomState
Libs monadsyntax

Triviality snapshot_bind:
  ~u.vs_halted /\ em with gas_obs := [] = em /\
  (!tail. array_iterator_results cx (expr_type e) rv (em with gas_obs := tail) =
          (INL vs,em with gas_obs := tail)) /\
  check (compatible_bound (Dynamic n) (LENGTH vs)) "For too long" = return () /\
  (!H. valid_horizon cx st0 H em.storage_trace ==>
       gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG)
         (u,Gu,tu) [] (OK tL,GL,tnL)) /\
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (eval_for cx tyv id loop_body NONE vs) (em,tL,GL,tnL) Q R ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (bind (array_iterator_results cx (expr_type e) rv)
      (\items. ignore_bind (check (compatible_bound (Dynamic n) (LENGTH items)) "For too long")
                         (eval_for cx tyv id loop_body NONE items)))
    (em,u,Gu,tu) Q R
Proof
  strip_tac >> irule gas_outcome_full_mods_bind_all >> BETA_TAC >>
  conj_tac >-
    simp[NoAsms,storage_trace_frame_ignore_bind,storage_trace_frame_checks,
         evaluate_storage_trace_frame] >>
  conj_tac >-
    (rpt strip_tac >> irule gas_exempt_cert_mods_bind_results >>
     goal_assum (drule_at (Pat `gas_marked_exec _ _ _ _ _ _ _ _`)) >> simp[]) >>
  conj_tac >- (rpt strip_tac >> irule gas_exempt_cert_mods_error_results >> simp[]) >>
  conj_tac >- simp[storage_trace_frame_array_iterator_results] >>
  qexists `\H res ee G tn t. res = INL vs /\ ee = em /\ G = GL /\ tn = tnL /\ t = tL` >>
  BETA_TAC >> reverse conj_tac >-
    (irule gas_outcome_full_mods_pure >>
     reverse conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl [`GL`,`em`,`INL vs`,`tL`,`tnL`] >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  rename1 `storage_trace_domain cx st0 mid.storage_trace` >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) mid.storage_trace` by
    fs[storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon cx st0 H mid.storage_trace ==> _`
    (qspec_then `storage_trace_horizon mid.storage_trace`
      (drule_then (map_every SUBST_ALL_TAC o CONJUNCTS))) >>
  disj1_tac >> qexists `vs` >> conj_tac >- REFL_TAC >>
  qpat_assum `check _ _ = return ()`
    (fn th => rewrite_tac[th,ignore_bind_def,bind_return]) >>
  first_assum ACCEPT_TAC
QED

Theorem array_snapshot_round_outcome[local]:
  ~u.vs_halted /\ em with gas_obs := [] = em /\
  storage_trace_domain cx st0 em.storage_trace /\
  (!tail. array_iterator_results cx (expr_type e) rv (em with gas_obs := tail) =
          (INL vs,em with gas_obs := tail)) /\
  check (compatible_bound (Dynamic n) (LENGTH vs)) "For too long" = return () /\
  gas_admissible (eval_for cx tyv id loop_body NONE vs) (stmt_res_ok lctx) em /\
  (!H. valid_horizon cx st0 H em.storage_trace ==>
       gas_origin_ptr_path F (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
         (u,Gu,tu) [] (OK tL,GL,tnL)) /\
  ~s.vs_halted /\
  (!H. valid_horizon cx st0 H em.storage_trace ==>
       gas_origin_ptr_path F (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
         (tL,GL,tnL) [] (OK s,G,tn) /\ Inv H vs em G tn s) /\
  (!a rs es' z J tz.
     ~z.vs_halted /\
     (!H. valid_horizon cx st0 H es'.storage_trace ==> Inv H (a::rs) es' J tz z) /\
     gas_admissible (eval_for cx tyv id loop_body NONE (a::rs)) (stmt_res_ok lctx) es' ==>
     gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
       c.ce_modules cx st0
       (do v <- read_result cx a;
           push_scope_with_var id tyv v;
           finally (try (do eval_stmts cx loop_body; return F od)
                        handle_loop_exception) pop_scope od)
       (es',z,J,tz)
       (\H res ee G1 tn1 t. ee.gas_obs = [] /\ ~t.vs_halted /\
         ?b. res = INL b /\ (b ==> Done H ee G1 tn1 t) /\ (~b ==> Inv H rs ee G1 tn1 t))
       (\H res ee gt r. ?ex. res = INR ex /\ Exit H ex ee gt r)) /\
  (!es' z J tz.
     ~z.vs_halted /\ storage_trace_domain cx st0 es'.storage_trace /\
     (!H. valid_horizon cx st0 H es'.storage_trace ==> Inv H [] es' J tz z) /\
     gas_admissible (eval_for cx tyv id loop_body NONE []) (stmt_res_ok lctx) es' ==>
     ?t G1 tn1. !H. valid_horizon cx st0 H es'.storage_trace ==>
       gas_origin_ptr_path F (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
         (z,J,tz) [] (OK t,G1,tn1) /\ Done H (es' with gas_obs := []) G1 tn1 t) /\
  (!H ee G1 tn1 t. Done H ee G1 tn1 t ==>
     Post H (INL ()) ee G1 tn1 t) /\
  (!H ex ee gt r. Exit H ex ee gt r ==> Out H (INR ex) ee gt r) ==>
  gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    c.ce_modules cx st0
    (bind (array_iterator_results cx (expr_type e) rv)
      (\items. ignore_bind (check (compatible_bound (Dynamic n) (LENGTH items)) "For too long")
                         (eval_for cx tyv id loop_body NONE items)))
    (em,u,Gu,tu) Post Out
Proof
  strip_tac >> irule snapshot_bind >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl [`GL`,`tL`,`tnL`,`vs`] >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  irule augassign_zero_prefix_guarded_mods >>
  conj_tac >- simp[evaluate_storage_trace_frame] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl [`G`,`s`,`tn`] >>
  conj_tac >-
    (gen_tac >> strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H _ ==> gas_origin_ptr_path F _ (tL,GL,tnL) _ _ /\ _`
       (drule_then (ACCEPT_TAC o CONJUNCT1))) >>
  sg `gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
        c.ce_modules cx st0 (eval_for cx tyv id loop_body NONE vs) (em,s,G,tn)
        (\H res ee G1 tn1 t. res = INL () /\ Done H ee G1 tn1 t)
        (\H res ee gt r. ?ex. res = INR ex /\ Exit H ex ee gt r)` >-
    (irule eval_for_rounds_full_mods >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl [`Inv`,`stmt_res_ok lctx`,
       `\a. do v <- read_result cx a;
          push_scope_with_var id tyv v;
          finally (try (do eval_stmts cx loop_body; return F od) handle_loop_exception) pop_scope od`] >>
     BETA_TAC >>
     conj_tac >- (first_assum ACCEPT_TAC) >>
     conj_tac >- simp[] >>
     conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac >-
       (gen_tac >> strip_tac >>
        qpat_assum `!H. valid_horizon _ _ H _ ==> gas_origin_ptr_path F _ (tL,GL,tnL) _ _ /\ _`
          (drule_then (ACCEPT_TAC o CONJUNCT2))) >>
     first_assum ACCEPT_TAC) >>
  irule gas_outcome_full_mods_post_mono >> pop_assum (irule_at Any) >>
  BETA_TAC >> simp[PULL_EXISTS]
QED

Theorem for_array_snapshot_outcome_from_rounds:
  ~u.vs_halted /\ em with gas_obs := [] = em /\
  storage_trace_domain cx st0 em.storage_trace /\
  (!tail. array_iterator_results cx (expr_type e) rv (em with gas_obs := tail) =
          (INL vs,em with gas_obs := tail)) /\
  check (compatible_bound (Dynamic n) (LENGTH vs)) "For too long" = return () /\
  gas_admissible (eval_for cx tyv id loop_body NONE vs) (stmt_res_ok lctx) em /\
  (!H. valid_horizon cx st0 H em.storage_trace ==>
       gas_origin_ptr_path F (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
         (u,Gu,tu) [] (OK tL,GL,tnL)) /\
  ~s.vs_halted /\
  (!H. valid_horizon cx st0 H em.storage_trace ==>
       gas_origin_ptr_path F (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
         (tL,GL,tnL) [] (OK s,G,tn) /\ Inv H vs em G tn s) /\
  (!a rs es' z J tz.
     ~z.vs_halted /\
     (!H. valid_horizon cx st0 H es'.storage_trace ==> Inv H (a::rs) es' J tz z) /\
     gas_admissible (eval_for cx tyv id loop_body NONE (a::rs)) (stmt_res_ok lctx) es' ==>
     gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
       c.ce_modules cx st0
       (do v <- read_result cx a;
           push_scope_with_var id tyv v;
           finally (try (do eval_stmts cx loop_body; return F od)
                        handle_loop_exception) pop_scope od)
       (es',z,J,tz)
       (\H res ee G1 tn1 t. ee.gas_obs = [] /\ ~t.vs_halted /\
         ?b. res = INL b /\ (b ==> Done H ee G1 tn1 t) /\ (~b ==> Inv H rs ee G1 tn1 t))
       (\H res ee gt r. ?ex. res = INR ex /\ for_array_loop_exit ctx cx RetQ H (INR ex) ee gt r)) /\
  (!es' z J tz.
     ~z.vs_halted /\ storage_trace_domain cx st0 es'.storage_trace /\
     (!H. valid_horizon cx st0 H es'.storage_trace ==> Inv H [] es' J tz z) /\
     gas_admissible (eval_for cx tyv id loop_body NONE []) (stmt_res_ok lctx) es' ==>
     ?t G1 tn1. !H. valid_horizon cx st0 H es'.storage_trace ==>
       gas_origin_ptr_path F (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
         (z,J,tz) [] (OK t,G1,tn1) /\ Done H (es' with gas_obs := []) G1 tn1 t) /\
  (!H ee G1 tn1 t. Done H ee G1 tn1 t ==>
     for_array_loop_post (DF,lo,d,ctx,func) c cx lctx (es,sa,s0,G0,tn0) sb
       H (INL ()) ee G1 tn1 t) ==>
  gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    c.ce_modules cx st0
    (bind (array_iterator_results cx (expr_type e) rv)
      (\items. ignore_bind (check (compatible_bound (Dynamic n) (LENGTH items)) "For too long")
                         (eval_for cx tyv id loop_body NONE items)))
    (em,u,Gu,tu) (for_array_loop_post (DF,lo,d,ctx,func) c cx lctx (es,sa,s0,G0,tn0) sb)
    (for_array_loop_exit ctx cx RetQ)
Proof
  strip_tac >>
  qabbrev_tac `Exit = \H ex ee gt r. for_array_loop_exit ctx cx RetQ H (INR ex) ee gt r` >>
  ho_match_mp_tac (Q.INST [`Exit` |-> `Exit`] array_snapshot_round_outcome) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  asm_simp_tac bool_ss [Abbr `Exit`]
QED

Theorem for_array_snapshot_outcome_from_rounds_kept:
  ~u.vs_halted /\ em with gas_obs := [] = em /\
  storage_trace_domain cx st0 em.storage_trace /\
  (!tail. array_iterator_results cx (expr_type e) rv (em with gas_obs := tail) =
          (INL vs,em with gas_obs := tail)) /\
  check (compatible_bound (Dynamic n) (LENGTH vs)) "For too long" = return () /\
  gas_admissible (eval_for cx tyv id loop_body NONE vs) (stmt_res_ok lctx) em /\
  (!H. valid_horizon cx st0 H em.storage_trace ==>
       gas_origin_ptr_path F (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
         (u,Gu,tu) [] (OK tL,GL,tnL)) /\
  ~s.vs_halted /\
  (!H. valid_horizon cx st0 H em.storage_trace ==>
       gas_origin_ptr_path F (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
         (tL,GL,tnL) [] (OK s,G,tn) /\ Inv H vs em G tn s) /\
  (!a rs es' z J tz.
     ~z.vs_halted /\
     (!H. valid_horizon cx st0 H es'.storage_trace ==> Inv H (a::rs) es' J tz z) /\
     gas_admissible (eval_for cx tyv id loop_body NONE (a::rs)) (stmt_res_ok lctx) es' ==>
     gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
       c.ce_modules cx st0
       (do v <- read_result cx a;
           push_scope_with_var id tyv v;
           finally (try (do eval_stmts cx loop_body; return F od)
                        handle_loop_exception) pop_scope od)
       (es',z,J,tz)
       (\H res ee G1 tn1 t. ee.gas_obs = [] /\ ~t.vs_halted /\
         ?b. res = INL b /\ (b ==> Done H ee G1 tn1 t) /\ (~b ==> Inv H rs ee G1 tn1 t))
       (\H res ee gt r. ?ex. res = INR ex /\ for_array_loop_exit ctx cx RetQ H (INR ex) ee gt r /\
         (!ir t. r = IntRet ir t ==> ctor_immutable_kept lo (stmts_accesses c.ce_modules [For id typ (Array e) n loop_body])
             c cx s0 tn0 t (SND gt)))) /\
  (!es' z J tz.
     ~z.vs_halted /\ storage_trace_domain cx st0 es'.storage_trace /\
     (!H. valid_horizon cx st0 H es'.storage_trace ==> Inv H [] es' J tz z) /\
     gas_admissible (eval_for cx tyv id loop_body NONE []) (stmt_res_ok lctx) es' ==>
     ?t G1 tn1. !H. valid_horizon cx st0 H es'.storage_trace ==>
       gas_origin_ptr_path F (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
         (z,J,tz) [] (OK t,G1,tn1) /\ Done H (es' with gas_obs := []) G1 tn1 t) /\
  (!H ee G1 tn1 t. Done H ee G1 tn1 t ==>
     for_array_loop_post (DF,lo,d,ctx,func) c cx lctx (es,sa,s0,G0,tn0) sb
       H (INL ()) ee G1 tn1 t /\ ghost_sites_placed ctx G1 t /\
     ctor_immutable_kept lo (stmts_accesses c.ce_modules [For id typ (Array e) n loop_body])
             c cx s0 tn0 t tn1) ==>
  gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    c.ce_modules cx st0
    (bind (array_iterator_results cx (expr_type e) rv)
      (\items. ignore_bind (check (compatible_bound (Dynamic n) (LENGTH items)) "For too long")
                         (eval_for cx tyv id loop_body NONE items)))
    (em,u,Gu,tu)
    (\H res ee G1 tn1 t.
       for_array_loop_post (DF,lo,d,ctx,func) c cx lctx (es,sa,s0,G0,tn0) sb H res ee G1 tn1 t /\ ghost_sites_placed ctx G1 t /\
       ctor_immutable_kept lo (stmts_accesses c.ce_modules [For id typ (Array e) n loop_body])
             c cx s0 tn0 t tn1)
    (\H res ee gt r. for_array_loop_exit ctx cx RetQ H res ee gt r /\
       (!ir t. r = IntRet ir t ==> ctor_immutable_kept lo (stmts_accesses c.ce_modules [For id typ (Array e) n loop_body])
             c cx s0 tn0 t (SND gt)))
Proof
  strip_tac >>
  qabbrev_tac `Exit = \H ex ee gt r. for_array_loop_exit ctx cx RetQ H (INR ex) ee gt r /\
       (!ir t. r = IntRet ir t ==> ctor_immutable_kept lo
          (stmts_accesses c.ce_modules [For id typ (Array e) n loop_body])
          c cx s0 tn0 t (SND gt))` >>
  ho_match_mp_tac (Q.INST [`Exit` |-> `Exit`] array_snapshot_round_outcome) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  asm_simp_tac bool_ss [Abbr `Exit`] >>
  conj_tac >- (rpt strip_tac >> first_x_assum drule >> simp[]) >>
  simp[]
QED
