(* A full counted run may stop at an exempt error in any linked module. *)
Theory gasOutcomeFullMods
Ancestors
  createSizeExit staticWriteExit fragGasOriginPtr fragGasOriginPtrInvoke
  gasExemptCertMods gasStorage gasSummary
  fragGasPathPtr vyperStorageFootprint vyperInterpreter vyperState venomState

Definition gas_outcome_full_mods_def:
  gas_outcome_full_mods retaint (DF, lo, explicit, ctx, func, PG) mods cx st0 source
      (es, s, G, tn) Q R <=>
    ?marks.
      (gas_bad_storage_at cx st0 source es s marks /\
       ?H leaf leaf_pg leaf_g leaf_tn finish.
         (storage_trace_domain cx st0 es.storage_trace ==>
          valid_horizon cx st0 H es.storage_trace) /\
         gas_origin_ptr_focus retaint (DF H, lo, explicit, ctx, func, PG)
           (s, G, tn) marks (leaf, leaf_pg, leaf_g, leaf_tn, finish)) \/
      (?res ee r G' tn'.
        (!tail.
          source (es with gas_obs :=
                    gas_explicit marks s.vs_gas_readings ++ tail) =
            (res, ee with gas_obs := tail)) /\
        storage_trace_domain cx st0 ee.storage_trace /\
        !H. valid_horizon cx st0 H ee.storage_trace ==>
          gas_origin_ptr_path retaint (DF H, lo, explicit, ctx, func, PG)
            (s, G, tn) marks (r, G', tn') /\
          ((?t. r = OK t /\ Q H res (ee with gas_obs := []) G' tn' t) \/
           (exit_result r /\ create_size_exit_ok ctx res r /\
            (MEM func ctx.ctx_functions ==>
              static_write_result_ok ctx res r /\
              static_write_request_agreement H cx.txn.target ctx ee.requests r) /\
            R H res (ee with gas_obs := []) (G', tn') r))) \/
      (?err ee leaf leaf_pg leaf_g leaf_tn finish.
        gas_exempt_cert_mods T mods (ctx, func)
          (ignore_bind source (return ()))
          (es, s) marks (err, ee) (leaf, finish) /\
        ?H. (storage_trace_domain cx st0 es.storage_trace ==>
             valid_horizon cx st0 H es.storage_trace) /\
            gas_origin_ptr_focus retaint (DF H, lo, explicit, ctx, func, PG)
              (s, G, tn) marks (leaf, leaf_pg, leaf_g, leaf_tn, finish))
End

Theorem gas_outcome_full_mods_invoke:
  lookup_block s.vs_current_bb caller.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\
  inst.inst_opcode = INVOKE /\ decode_invoke inst = SOME (name,ops) /\
  gas_invoke_entry (ctx,caller) s callee entered /\
  (!H. ptr_inst_ok (DF H) lo 0 ctx caller G tn inst s) /\
  gas_outcome_full_mods retaint (DF,lo,explicit,ctx,callee,MAP (op_prov G) ops)
    mods cx st0 source (es,entered,FEMPTY,callee_entry_taint retaint G tn callee inst)
    (\H res ee G' tn' t. F) R ==>
  ?marks.
    (?H leaf leaf_pg leaf_g leaf_tn finish.
       (gas_bad_storage_at cx st0 source es entered marks \/
        ?err ee. gas_exempt_cert_mods T mods (ctx,callee)
          (ignore_bind source (return ()))
          (es,entered) marks (err,ee) (leaf,finish)) /\
       (storage_trace_domain cx st0 es.storage_trace ==>
        valid_horizon cx st0 H es.storage_trace) /\
       gas_origin_ptr_focus retaint (DF H,lo,explicit,ctx,caller,PG)
         (s,G,tn) marks (leaf,leaf_pg,leaf_g,leaf_tn,finish)) \/
    (?res ee r Gc tc.
       (!tail. source (es with gas_obs :=
                  gas_explicit marks entered.vs_gas_readings ++ tail) =
               (res,ee with gas_obs := tail)) /\
       storage_trace_domain cx st0 ee.storage_trace /\
       !H. valid_horizon cx st0 H ee.storage_trace ==>
         gas_origin_ptr_path retaint (DF H,lo,explicit,ctx,callee,MAP (op_prov G) ops)
           (entered,FEMPTY,callee_entry_taint retaint G tn callee inst) marks (r,Gc,tc) /\
         exit_result r /\ create_size_exit_ok ctx res r /\
         R H res (ee with gas_obs := []) (Gc,tc) r /\
         ((!ret se. r <> IntRet ret se) ==>
          gas_origin_ptr_edge retaint (DF H,lo,explicit,ctx,caller,PG)
            (s,G,tn) marks (r,G,tn)) /\
         (!ret se. r = IntRet ret se /\ LENGTH inst.inst_outputs = LENGTH ret.iret_values ==>
          ?out. bind_outputs inst.inst_outputs ret.iret_values
                  (adopt_return_fmp ret (merge_callee_state s se)) = SOME out /\
                gas_origin_ptr_edge retaint (DF H,lo,explicit,ctx,caller,PG)
                  (s,G,tn) marks (OK (out with vs_inst_idx := SUC s.vs_inst_idx),
                    DRESTRICT G (COMPL (set inst.inst_outputs)),
                    tc with t_var := DRESTRICT tn.t_var (COMPL (set inst.inst_outputs)))))
Proof
  strip_tac >>
  qpat_x_assum `gas_outcome_full_mods retaint _ _ _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [gas_outcome_full_mods_def]) >>
  qexists_tac `marks`
  >- (disj1_tac >>
      rename1 `gas_origin_ptr_focus retaint _ _ marks (leaf,leaf_pg,leaf_g,leaf_tn,stop)` >>
      qexistsl_tac [`H`,`leaf`,`leaf_pg`,`leaf_g`,`leaf_tn`,`stop`] >>
      simp[] >> irule (cj 3 gas_origin_ptr_focus_rules) >>
      qexistsl_tac [`bb`,`callee`,`entered`,`inst`,`name`,`ops`] >> simp[])
  >- (disj2_tac >> qexistsl_tac [`res`,`ee`,`r`,`G'`,`tn'`] >>
      simp[] >> gen_tac >> strip_tac >>
      `ptr_inst_ok (DF H) lo 0 ctx caller G tn inst s` by simp[] >>
      qpat_assum `!H. valid_horizon cx st0 H ee.storage_trace ==> _`
        (drule_then strip_assume_tac) >> simp[] >>
      conj_tac
      >- (strip_tac >> drule_all gas_origin_ptr_invoke_exit >> simp[]) >>
      rpt strip_tac >> qpat_x_assum `r = IntRet _ _` SUBST_ALL_TAC >>
      drule_all gas_origin_ptr_invoke_intret >> simp[])
  >- (disj1_tac >>
      rename1 `gas_origin_ptr_focus retaint _ _ marks (leaf,leaf_pg,leaf_g,leaf_tn,stop)` >>
      qexistsl_tac [`H`,`leaf`,`leaf_pg`,`leaf_g`,`leaf_tn`,`stop`] >>
      conj_tac >- (disj2_tac >> qexistsl_tac [`err`,`ee`] >> first_assum ACCEPT_TAC) >>
      simp[] >> irule (cj 3 gas_origin_ptr_focus_rules) >>
      qexistsl_tac [`bb`,`callee`,`entered`,`inst`,`name`,`ops`] >> simp[])
QED
