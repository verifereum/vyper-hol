(*
 * The internal call full case's return stage over the finite-horizon joint
 * judgment.
 *
 * TOP-LEVEL:
 *   intcall_return_full
 *)
Theory bodyFullIntCallReturn
Ancestors
  bodyFullIntCallDefs bodyIntCallSeams bodyFullPreds bodySimFull
  gasOutcomeFull fragGasFocus bodyPtrDefs gasShadow gasContext
  exprSimHypsDefs exprLowering vyperInterpreter vyperAST list
  bodyFullIntCallReturnNormal bodyFullIntCallReturnSource bodyFullIntCallReturnUnwrap
  bodyInvSplit[qualified]
  gasOutcomeFullMods[qualified] bodyFullPostsMods[qualified]
  bodyInvCodeProps[qualified] gasOutcomeFullBindMods[qualified]

val _ = Parse.hide "body";

(* The two focused callee outcomes share the same return rule. *)
val intcall_return_noncompleted_tac =
  match_mp_tac intcall_return_noncompleted >>
  qpat_assum `compile_expr cenv ty _ sa = _` (irule_at Any) >>
  qhdtm_assum `module_body_inv` (irule_at Any) >>
  qpat_assum `MEM (FunctionDecl _ _ _ _ _ _ _ _ _) _` (irule_at Any) >>
  qpat_assum `cenv.ce_func_info _ = _` (irule_at Any) >>
  qhdtm_assum `gas_invoke_entry` (irule_at Any) >>
  simp[] >>
  qexistsl_tac [`tn0`,`tenv`,`s0`,`penv`,`marks`,`exps`,`es0`,`d`,`H`,`G0`] >>
  simp[] >> first_assum ACCEPT_TAC;

(* (c) Return and unlock restore, at (DF H, lo).  From an
   intcall_entry_full state t at the INVOKE, with every callee run the
   INVOKE can enter ending as stage (b) gives it: the INVOKE, the results'
   store into the return buffer, the frame's cleanup with the lock's
   release, and the cast reach the call's joint vv post at the end of its
   code; with the value unwrapped after it, they reach its joint value
   post. *)
Theorem intcall_return_full_owned_kept:
  !DF lo d ctx shadow_ctx PG func shadow_func mods exps caller_src caller_tops
   src callee_tops vis cenv cx tenv ty ann name
   es dflt es0 st0 sa sm shadow_sa shadow_sm vv s0 G0 tn0 mut nr args ret ss
   rr prev penv rtv es1 t G tn rc rbs pvs dflts abstract.
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods caller_src caller_tops cenv cx) /\
    expr_body_pre_mods mods cenv cx tenv (Call ann (IntCall abstract (src,name)) es dflt) es0 /\
    ALOOKUP mods src = SOME callee_tops /\
    (src = NONE \/ context_function_live cx (src,name)) /\
    ((src = NONE /\ mods = [(NONE,callee_tops)]) \/
     MEM (src,name) (linked_live_functions mods exps)) /\
    lookup_callable_function cx.in_deploy name callee_tops =
      SOME (mut,nr,args,dflts,ret,ss) /\
    (vis = Internal \/ (cx.in_deploy /\ src <> NONE /\ vis = Deploy)) /\
    MEM (FunctionDecl vis mut nr rr name args dflts ret ss) callee_tops /\
    (nr ==> cx.nonreentrant_slot = SOME global_nonreentrant_slot) /\
    LENGTH args - LENGTH dflts <= LENGTH es /\
    LENGTH es <= LENGTH args /\
    compile_expr cenv ty (Call ann (IntCall abstract (src,name)) es dflt) sa =
      (vv, sm) /\
    compile_expr (gasShadowCompileBase$gas_shadow_env T cenv) ty
      (gas_shadow_expr (Call ann (IntCall abstract (src,name)) es dflt)) shadow_sa =
      (vv, shadow_sm) /\
    gas_shadow_state sa shadow_sa /\ gas_shadow_state sm shadow_sm /\
    gas_shadow_context ctx shadow_ctx /\ ctx_inst_ids_distinct ctx /\
    gas_shadow_function func shadow_func /\
    MEM func ctx.ctx_functions /\
    MEM shadow_func shadow_ctx.ctx_functions /\
    fn_inst_ids_distinct func /\ local_ptrs_reserved cenv sa /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp s0) /\
    (!fn inst s. frag_reachable ctx func s0 fn inst s ==> dalloca_fmp_headroom inst s) /\
    (!H. dead_lo_ok H (DF H) lo cenv cx) /\
    (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==>
            not_fresh_at sa x) /\
    (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==>
            not_fresh_at sa x) /\
    (!H. valid_horizon cx st0 H es1.storage_trace ==>
       intcall_entry_full_mods (DF, lo, d) H mods src callee_tops ctx func cenv cx tenv name es
         sa sm vv s0 es0 G0 tn0 (mut,nr,args,ret,ss,rr) prev penv rtv es1 t
         G tn) /\
    (?H. valid_horizon cx st0 H es1.storage_trace) /\
    cenv.ce_func_info (nsid_to_string (src,name)) = (rc,rbs,pvs) /\
    (!callee entered bb inst lbl arg_ops argv.
       gas_invoke_entry (ctx,func) t callee entered /\
       lookup_block t.vs_current_bb func.fn_blocks = SOME bb /\
       get_instruction bb t.vs_inst_idx = SOME inst /\
       decode_invoke inst = SOME (lbl,arg_ops) /\
       eval_operands arg_ops t = SOME argv ==>
       gas_outcome_full_mods F
         (DF, lo, gas_explicit_sites ctx shadow_ctx, ctx, callee,
          MAP (op_prov G) arg_ops)
         mods cx st0 (intcall_callee_src_at cx src name mut nr ss)
         (es1, entered, FEMPTY, tn with t_var := FEMPTY)
         (\H res ee G' tn' t'. F)
         (\H res ee gt r.
            intcall_callee_exit_full_mods mods (DF, lo) H func cenv cx mut nr rtv rc
              (bodyPtrDefs$stmts_accesses mods ss) (if rc = 0 /\ 0 < rbs then SOME (HD argv) else NONE)
              sa.cs_next_id sm.cs_next_id t tn res ee gt r)) ==>
    (fn_has_code sa sm func /\
     fn_has_code shadow_sa shadow_sm shadow_func ==>
     gas_outcome_full_mods F
       (DF, lo, gas_explicit_sites ctx shadow_ctx, ctx, func, PG)
       cenv.ce_modules cx st0 (intcall_rest_at cx src name mut nr ss prev rtv)
       (es1, t, G, tn)
       (\H res ee G tn t'.
         ctor_immutable_kept lo (expr_accesses cenv.ce_modules
           (Call ann (IntCall abstract (src,name)) es dflt)) cenv cx s0 tn0 t' tn /\
         ?tv. res = INL tv /\
         vv_post_mods H ctx func cenv cx (Call ann (IntCall abstract (src,name)) es dflt)
           es0 sa sm s0 ee tv vv t' /\
         vv_store_bound cx (post_value_type cenv (Call ann (IntCall abstract (src,name)) es dflt))
           (lowered_value_type cenv (Call ann (IntCall abstract (src,name)) es dflt))
           ee tv vv t' /\
         t'.vs_current_bb = sm.cs_current_bb /\
         t'.vs_inst_idx = LENGTH sm.cs_current_insts /\
         ghost_sites_placed ctx G t' /\
         alloca_history func t' /\
         (ctx_has_dalloca ctx ==> allocas_below_fmp t') /\
         s0.vs_alloca_next <= t'.vs_alloca_next /\
         ghost_inv_at (DF H) lo d cenv cx ee G tn t' /\
         ptr_vv_ok cx
           (post_value_type cenv (Call ann (IntCall abstract (src,name)) es dflt))
           tv vv ee G tn t' /\
         (!v. tv = Value v /\
              ~is_word_type
                (post_value_type cenv (Call ann (IntCall abstract (src,name)) es dflt)) /\
              ~is_bytestring_type
                (post_value_type cenv (Call ann (IntCall abstract (src,name)) es dflt)) ==>
              vv_own cenv cx
                (post_value_type cenv (Call ann (IntCall abstract (src,name)) es dflt))
                sa sm ee tv vv t' /\
              (!ty' p. vv = LocatedValue ty' p ==> p.ptr_location = LocMemory)) /\
         (cenv.ce_is_ctor /\ vv_location vv = SOME LocCode ==>
          ?val. read_result cx tv ee = (INL val, ee) /\
                !rt w. evaluate_type (get_tenv cx)
                         (post_value_type cenv
                            (Call ann (IntCall abstract (src,name)) es dflt)) =
                         SOME rt /\
                       eval_operand (vv_operand vv) t' = SOME w ==>
                       w2n w + type_memory_size rt <= lo /\
                       (!mem. mem_agree_outside tn.t_mem t'.vs_memory mem ==>
                              val_in_memory rt val (w2n w) mem)) /\
         (!ty' op. vv = StackValue ty' op /\
                   ~is_word_type
                      (post_value_type cenv
                         (Call ann (IntCall abstract (src,name)) es dflt)) ==>
                   ptr_buf_ok cenv (Call ann (IntCall abstract (src,name)) es dflt)
                     op G t') /\
         (!ty' p. vv = LocatedValue ty' p /\ p.ptr_location = LocMemory ==>
                  ptr_buf_ok cenv (Call ann (IntCall abstract (src,name)) es dflt)
                    p.ptr_operand G t') /\
         ghost_kept_at lo cenv es0 sa G0 tn0 s0 G tn)
       (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\
         (ctx_has_dalloca ctx ==> !s. r = Halt s ==> allocas_below_fmp s))) /\
    (!op sb shadow_sb.
       unwrap_value cenv vv sm = (op, sb) /\
       unwrap_value cenv vv shadow_sm = (op, shadow_sb) /\
       gas_shadow_state sb shadow_sb /\
       fn_has_code sa sb func /\
       fn_has_code shadow_sa shadow_sb shadow_func /\
       gas_admissible
         (bind (intcall_rest_at cx src name mut nr ss prev rtv) (read_result cx))
         expr_res_ok es1 ==>
       gas_outcome_full_mods F
         (DF, lo, gas_explicit_sites ctx shadow_ctx, ctx, func, PG)
         cenv.ce_modules cx st0
         (bind (intcall_rest_at cx src name mut nr ss prev rtv) (read_result cx))
         (es1, t, G, tn)
         (\H res ee G tn t'.
           ctor_immutable_kept lo (expr_accesses cenv.ce_modules
             (Call ann (IntCall abstract (src,name)) es dflt)) cenv cx s0 tn0 t' tn /\
           ?v. res = INL v /\
           expr_post_mods H ctx func cenv cx (Call ann (IntCall abstract (src,name)) es dflt)
             es0 sa sb s0 ee v op t' /\
           expr_store_bound cx
             (post_value_type cenv (Call ann (IntCall abstract (src,name)) es dflt)) v op t' /\
           t'.vs_current_bb = sb.cs_current_bb /\
           t'.vs_inst_idx = LENGTH sb.cs_current_insts /\
           ghost_sites_placed ctx G t' /\
           alloca_history func t' /\
           (ctx_has_dalloca ctx ==> allocas_below_fmp t') /\
           s0.vs_alloca_next <= t'.vs_alloca_next /\
           ghost_inv_at (DF H) lo d cenv cx ee G tn t' /\
           ptr_val_ok cx
             (post_value_type cenv (Call ann (IntCall abstract (src,name)) es dflt))
             v op G tn t' /\
           (~is_word_type
               (post_value_type cenv (Call ann (IntCall abstract (src,name)) es dflt)) ==>
            ptr_buf_ok cenv (Call ann (IntCall abstract (src,name)) es dflt) op G t') /\
           ghost_kept_at lo cenv es0 sa G0 tn0 s0 G tn)
         (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\
           (ctx_has_dalloca ctx ==> !s. r = Halt s ==> allocas_below_fmp s)))
Proof
  rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  drule bodyInvCodePropsTheory.contract_inv_cenv_modules >>
  disch_then (fn eq => assume_tac eq >> once_rewrite_tac [eq]) >>
  qpat_assum `?H. valid_horizon _ _ H es1.storage_trace`
    (qx_choose_then `H` assume_tac) >>
  `intcall_entry_full_mods (DF,lo,d) H mods src callee_tops ctx func cenv cx tenv name es
    sa sm vv s0 es0 G0 tn0 (mut,nr,args,ret,ss,rr) prev penv rtv es1 t G tn` by
    (first_assum irule >> first_assum ACCEPT_TAC) >>
  `?callee entered. gas_invoke_entry (ctx,func) t callee entered` by
    (pop_assum mp_tac >> pure_rewrite_tac[intcall_entry_full_mods_def] >>
     strip_tac >> first_assum (irule_at Any)) >>
  `?bb inst lbl arg_ops argv.
     lookup_block t.vs_current_bb func.fn_blocks = SOME bb /\
     get_instruction bb t.vs_inst_idx = SOME inst /\
     decode_invoke inst = SOME (lbl,arg_ops) /\
     eval_operands arg_ops t = SOME argv` by
    (qhdtm_assum `gas_invoke_entry` mp_tac >>
     pure_rewrite_tac[gas_invoke_entry_def] >> strip_tac >>
     first_assum (irule_at Any) >> first_assum (irule_at Any) >>
     first_assum (irule_at Any) >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `!callee entered bb inst lbl arg_ops argv. _`
    (drule_all_then assume_tac) >>
  conj_asm1_tac
  >- (pop_assum
        (qx_choose_then `marks`
           (DISJ_CASES_THEN2 assume_tac (DISJ_CASES_THEN assume_tac)) o
         REWRITE_RULE [gasOutcomeFullModsTheory.gas_outcome_full_mods_def])
      >- intcall_return_noncompleted_tac
      >- (qpat_assum `cenv.ce_modules = mods`
            (fn eq => match_mp_tac
              (GEN_ALL (PURE_REWRITE_RULE [eq] (SPEC_ALL intcall_return_normal_owned_kept)))) >>
          qhdtm_assum `contract_inv` (irule_at Any) >>
          qhdtm_assum `module_body_inv` (irule_at Any) >>
          qhdtm_assum `expr_body_pre_mods` (irule_at Any) >>
          qpat_assum `compile_expr cenv ty _ sa = _` (irule_at Any) >>
          qpat_assum `MEM (FunctionDecl _ _ _ _ _ _ _ _ _) _` (irule_at Any) >>
          qpat_assum `cenv.ce_func_info _ = _` (irule_at Any) >>
          `MEM callee ctx.ctx_functions` by
            (qpat_assum `gas_invoke_entry (ctx,func) t callee entered`
                (strip_assume_tac o REWRITE_RULE [gas_invoke_entry_def]) >>
             drule venomInstTheory.lookup_function_MEM >> simp[]) >>
          qhdtm_assum `gas_invoke_entry` (irule_at Any) >>
          simp[] >>
          qpat_x_assum `?res ee r Gc tc. _`
            (qx_choosel_then [`res`,`ee`,`r`,`Gc`,`tc`] strip_assume_tac o BETA_RULE) >>
          qexistsl_tac [`tc`,`res`,`r`,`penv`,`marks`,`ee`,`H`,`Gc`] >>
          simp[] >> conj_tac >- first_assum ACCEPT_TAC >>
          rpt strip_tac >>
          qpat_assum `!h. valid_horizon cx st0 h ee.storage_trace ==> _`
            (drule_then strip_assume_tac) >> simp[]) >>
      intcall_return_noncompleted_tac) >>
  match_mp_tac (GEN_ALL (BETA_RULE
    (Q.INST [`kept` |-> `\s tn. ctor_immutable_kept lo
         (expr_accesses mods (Call ann (IntCall abstract (src,name)) es dflt))
         cenv cx s0 tn0 s tn`] (SPEC_ALL intcall_return_unwrap_kept)))) >>
  qhdtm_assum `contract_inv` (irule_at Any) >>
  qhdtm_assum `module_body_inv` (irule_at Any) >>
  qhdtm_assum `expr_body_pre_mods` (irule_at Any) >>
  qpat_assum `compile_expr cenv ty _ sa = _` (irule_at Any) >>
  qpat_assum `MEM (FunctionDecl _ _ _ _ _ _ _ _ _) _` (irule_at Any) >>
  qpat_assum `cenv.ce_func_info _ = _` (irule_at Any) >>
  simp[Excl "post_value_type_def"] >> qexistsl_tac [`penv`,`H`] >>
  simp[Excl "post_value_type_def"] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac
  >- (rpt strip_tac >>
      qhdtm_assum `ctor_immutable_kept`
        (mp_tac o MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] bodyPtrDefsTheory.ctor_immutable_kept_extend_frame)) >>
      simp[]) >>
  strip_tac >>
  qpat_assum `fn_has_code sa sm func /\ _ ==> gas_outcome_full_mods F _ _ _ _ _ _ _ _`
    (drule_all_then assume_tac) >>
  irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_mono >>
  qpat_assum `gas_outcome_full_mods F _ _ _ _ (intcall_rest_at _ _ _ _ _ _ _ _) _ _ _`
    (irule_at Any) >>
  simp[] >> rpt strip_tac >> asm_rewrite_tac [] >>
  qexists_tac `tv` >> simp[]
QED

Theorem intcall_return_full_owned:
  !DF lo d ctx shadow_ctx PG func shadow_func mods exps caller_src caller_tops
   src callee_tops vis cenv cx tenv ty ann name
   es dflt es0 st0 sa sm shadow_sa shadow_sm vv s0 G0 tn0 mut nr args ret ss
   rr prev penv rtv es1 t G tn rc rbs pvs dflts abstract.
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods caller_src caller_tops cenv cx) /\
    expr_body_pre_mods mods cenv cx tenv (Call ann (IntCall abstract (src,name)) es dflt) es0 /\
    ALOOKUP mods src = SOME callee_tops /\
    (src = NONE \/ context_function_live cx (src,name)) /\
    ((src = NONE /\ mods = [(NONE,callee_tops)]) \/
     MEM (src,name) (linked_live_functions mods exps)) /\
    lookup_callable_function cx.in_deploy name callee_tops =
      SOME (mut,nr,args,dflts,ret,ss) /\
    (vis = Internal \/ (cx.in_deploy /\ src <> NONE /\ vis = Deploy)) /\
    MEM (FunctionDecl vis mut nr rr name args dflts ret ss) callee_tops /\
    (nr ==> cx.nonreentrant_slot = SOME global_nonreentrant_slot) /\
    LENGTH args - LENGTH dflts <= LENGTH es /\
    LENGTH es <= LENGTH args /\
    compile_expr cenv ty (Call ann (IntCall abstract (src,name)) es dflt) sa =
      (vv, sm) /\
    compile_expr (gasShadowCompileBase$gas_shadow_env T cenv) ty
      (gas_shadow_expr (Call ann (IntCall abstract (src,name)) es dflt)) shadow_sa =
      (vv, shadow_sm) /\
    gas_shadow_state sa shadow_sa /\ gas_shadow_state sm shadow_sm /\
    gas_shadow_context ctx shadow_ctx /\ ctx_inst_ids_distinct ctx /\
    gas_shadow_function func shadow_func /\
    MEM func ctx.ctx_functions /\
    MEM shadow_func shadow_ctx.ctx_functions /\
    fn_inst_ids_distinct func /\ local_ptrs_reserved cenv sa /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp s0) /\
    (!fn inst s. frag_reachable ctx func s0 fn inst s ==> dalloca_fmp_headroom inst s) /\
    (!H. dead_lo_ok H (DF H) lo cenv cx) /\
    (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==>
            not_fresh_at sa x) /\
    (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==>
            not_fresh_at sa x) /\
    (!H. valid_horizon cx st0 H es1.storage_trace ==>
       intcall_entry_full_mods (DF, lo, d) H mods src callee_tops ctx func cenv cx tenv name es
         sa sm vv s0 es0 G0 tn0 (mut,nr,args,ret,ss,rr) prev penv rtv es1 t
         G tn) /\
    (?H. valid_horizon cx st0 H es1.storage_trace) /\
    cenv.ce_func_info (nsid_to_string (src,name)) = (rc,rbs,pvs) /\
    (!callee entered bb inst lbl arg_ops argv.
       gas_invoke_entry (ctx,func) t callee entered /\
       lookup_block t.vs_current_bb func.fn_blocks = SOME bb /\
       get_instruction bb t.vs_inst_idx = SOME inst /\
       decode_invoke inst = SOME (lbl,arg_ops) /\
       eval_operands arg_ops t = SOME argv ==>
       gas_outcome_full_mods F
         (DF, lo, gas_explicit_sites ctx shadow_ctx, ctx, callee,
          MAP (op_prov G) arg_ops)
         mods cx st0 (intcall_callee_src_at cx src name mut nr ss)
         (es1, entered, FEMPTY, tn with t_var := FEMPTY)
         (\H res ee G' tn' t'. F)
         (\H res ee gt r.
            intcall_callee_exit_full_mods mods (DF, lo) H func cenv cx mut nr rtv rc
              (bodyPtrDefs$stmts_accesses mods ss) (if rc = 0 /\ 0 < rbs then SOME (HD argv) else NONE)
              sa.cs_next_id sm.cs_next_id t tn res ee gt r)) ==>
    (fn_has_code sa sm func /\
     fn_has_code shadow_sa shadow_sm shadow_func ==>
     gas_outcome_full_mods F
       (DF, lo, gas_explicit_sites ctx shadow_ctx, ctx, func, PG)
       cenv.ce_modules cx st0 (intcall_rest_at cx src name mut nr ss prev rtv)
       (es1, t, G, tn)
       (\H res ee G tn t'. ?tv. res = INL tv /\
         vv_post_mods H ctx func cenv cx (Call ann (IntCall abstract (src,name)) es dflt)
           es0 sa sm s0 ee tv vv t' /\
         vv_store_bound cx (post_value_type cenv (Call ann (IntCall abstract (src,name)) es dflt))
           (lowered_value_type cenv (Call ann (IntCall abstract (src,name)) es dflt))
           ee tv vv t' /\
         t'.vs_current_bb = sm.cs_current_bb /\
         t'.vs_inst_idx = LENGTH sm.cs_current_insts /\
         ghost_sites_placed ctx G t' /\
         alloca_history func t' /\
         (ctx_has_dalloca ctx ==> allocas_below_fmp t') /\
         s0.vs_alloca_next <= t'.vs_alloca_next /\
         ghost_inv_at (DF H) lo d cenv cx ee G tn t' /\
         ptr_vv_ok cx
           (post_value_type cenv (Call ann (IntCall abstract (src,name)) es dflt))
           tv vv ee G tn t' /\
         (!v. tv = Value v /\
              ~is_word_type
                (post_value_type cenv (Call ann (IntCall abstract (src,name)) es dflt)) /\
              ~is_bytestring_type
                (post_value_type cenv (Call ann (IntCall abstract (src,name)) es dflt)) ==>
              vv_own cenv cx
                (post_value_type cenv (Call ann (IntCall abstract (src,name)) es dflt))
                sa sm ee tv vv t' /\
              (!ty' p. vv = LocatedValue ty' p ==> p.ptr_location = LocMemory)) /\
         (cenv.ce_is_ctor /\ vv_location vv = SOME LocCode ==>
          ?val. read_result cx tv ee = (INL val, ee) /\
                !rt w. evaluate_type (get_tenv cx)
                         (post_value_type cenv
                            (Call ann (IntCall abstract (src,name)) es dflt)) =
                         SOME rt /\
                       eval_operand (vv_operand vv) t' = SOME w ==>
                       w2n w + type_memory_size rt <= lo /\
                       (!mem. mem_agree_outside tn.t_mem t'.vs_memory mem ==>
                              val_in_memory rt val (w2n w) mem)) /\
         (!ty' op. vv = StackValue ty' op /\
                   ~is_word_type
                      (post_value_type cenv
                         (Call ann (IntCall abstract (src,name)) es dflt)) ==>
                   ptr_buf_ok cenv (Call ann (IntCall abstract (src,name)) es dflt)
                     op G t') /\
         (!ty' p. vv = LocatedValue ty' p /\ p.ptr_location = LocMemory ==>
                  ptr_buf_ok cenv (Call ann (IntCall abstract (src,name)) es dflt)
                    p.ptr_operand G t') /\
         ghost_kept_at lo cenv es0 sa G0 tn0 s0 G tn)
       (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\
         (ctx_has_dalloca ctx ==> !s. r = Halt s ==> allocas_below_fmp s))) /\
    (!op sb shadow_sb.
       unwrap_value cenv vv sm = (op, sb) /\
       unwrap_value cenv vv shadow_sm = (op, shadow_sb) /\
       gas_shadow_state sb shadow_sb /\
       fn_has_code sa sb func /\
       fn_has_code shadow_sa shadow_sb shadow_func /\
       gas_admissible
         (bind (intcall_rest_at cx src name mut nr ss prev rtv) (read_result cx))
         expr_res_ok es1 ==>
       gas_outcome_full_mods F
         (DF, lo, gas_explicit_sites ctx shadow_ctx, ctx, func, PG)
         cenv.ce_modules cx st0
         (bind (intcall_rest_at cx src name mut nr ss prev rtv) (read_result cx))
         (es1, t, G, tn)
         (\H res ee G tn t'. ?v. res = INL v /\
           expr_post_mods H ctx func cenv cx (Call ann (IntCall abstract (src,name)) es dflt)
             es0 sa sb s0 ee v op t' /\
           expr_store_bound cx
             (post_value_type cenv (Call ann (IntCall abstract (src,name)) es dflt)) v op t' /\
           t'.vs_current_bb = sb.cs_current_bb /\
           t'.vs_inst_idx = LENGTH sb.cs_current_insts /\
           ghost_sites_placed ctx G t' /\
           alloca_history func t' /\
           (ctx_has_dalloca ctx ==> allocas_below_fmp t') /\
           s0.vs_alloca_next <= t'.vs_alloca_next /\
           ghost_inv_at (DF H) lo d cenv cx ee G tn t' /\
           ptr_val_ok cx
             (post_value_type cenv (Call ann (IntCall abstract (src,name)) es dflt))
             v op G tn t' /\
           (~is_word_type
               (post_value_type cenv (Call ann (IntCall abstract (src,name)) es dflt)) ==>
            ptr_buf_ok cenv (Call ann (IntCall abstract (src,name)) es dflt) op G t') /\
           ghost_kept_at lo cenv es0 sa G0 tn0 s0 G tn)
         (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\
           (ctx_has_dalloca ctx ==> !s. r = Halt s ==> allocas_below_fmp s)))
Proof
  rpt gen_tac >>
  disch_then (strip_assume_tac o Q.SPEC `PG` o
              MATCH_MP intcall_return_full_owned_kept) >>
  conj_tac
  >- (strip_tac >>
      irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_mono >>
      qpat_assum `_ ==> gas_outcome_full_mods F _ _ _ _ _ _ _ _`
        (drule_all_then (irule_at Any)) >>
      simp[]) >>
  rpt gen_tac >> strip_tac >>
  irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_mono >>
  qpat_assum `!op sb shadow_sb. _` (drule_all_then (irule_at Any)) >>
  simp[]
QED

Theorem intcall_return_full:
  !DF lo d ctx shadow_ctx PG func shadow_func mods exps caller_src caller_tops
   src callee_tops vis cenv cx tenv ty ann name
   es dflt es0 st0 sa sm shadow_sa shadow_sm vv s0 G0 tn0 mut nr args ret ss
   rr prev penv rtv es1 t G tn rc rbs pvs dflts abstract.
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods caller_src caller_tops cenv cx) /\
    expr_body_pre_mods mods cenv cx tenv (Call ann (IntCall abstract (src,name)) es dflt) es0 /\
    ALOOKUP mods src = SOME callee_tops /\
    (src = NONE \/ context_function_live cx (src,name)) /\
    ((src = NONE /\ mods = [(NONE,callee_tops)]) \/
     MEM (src,name) (linked_live_functions mods exps)) /\
    lookup_callable_function cx.in_deploy name callee_tops =
      SOME (mut,nr,args,dflts,ret,ss) /\
    (vis = Internal \/ (cx.in_deploy /\ src <> NONE /\ vis = Deploy)) /\
    MEM (FunctionDecl vis mut nr rr name args dflts ret ss) callee_tops /\
    (nr ==> cx.nonreentrant_slot = SOME global_nonreentrant_slot) /\
    LENGTH args - LENGTH dflts <= LENGTH es /\
    LENGTH es <= LENGTH args /\
    compile_expr cenv ty (Call ann (IntCall abstract (src,name)) es dflt) sa =
      (vv, sm) /\
    compile_expr (gasShadowCompileBase$gas_shadow_env T cenv) ty
      (gas_shadow_expr (Call ann (IntCall abstract (src,name)) es dflt)) shadow_sa =
      (vv, shadow_sm) /\
    gas_shadow_state sa shadow_sa /\ gas_shadow_state sm shadow_sm /\
    gas_shadow_context ctx shadow_ctx /\ ctx_inst_ids_distinct ctx /\
    gas_shadow_function func shadow_func /\
    MEM func ctx.ctx_functions /\
    MEM shadow_func shadow_ctx.ctx_functions /\
    fn_inst_ids_distinct func /\ local_ptrs_reserved cenv sa /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp s0) /\
    (!fn inst s. frag_reachable ctx func s0 fn inst s ==> dalloca_fmp_headroom inst s) /\
    (!H. dead_lo_ok H (DF H) lo cenv cx) /\
    (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==>
            not_fresh_at sa x) /\
    (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==>
            not_fresh_at sa x) /\
    (!H. valid_horizon cx st0 H es1.storage_trace ==>
       intcall_entry_full_mods (DF, lo, d) H mods src callee_tops ctx func cenv cx tenv name es
         sa sm vv s0 es0 G0 tn0 (mut,nr,args,ret,ss,rr) prev penv rtv es1 t
         G tn) /\
    (?H. valid_horizon cx st0 H es1.storage_trace) /\
    cenv.ce_func_info (nsid_to_string (src,name)) = (rc,rbs,pvs) /\
    (!callee entered bb inst lbl arg_ops argv.
       gas_invoke_entry (ctx,func) t callee entered /\
       lookup_block t.vs_current_bb func.fn_blocks = SOME bb /\
       get_instruction bb t.vs_inst_idx = SOME inst /\
       decode_invoke inst = SOME (lbl,arg_ops) /\
       eval_operands arg_ops t = SOME argv ==>
       gas_outcome_full_mods F
         (DF, lo, gas_explicit_sites ctx shadow_ctx, ctx, callee,
          MAP (op_prov G) arg_ops)
         mods cx st0 (intcall_callee_src_at cx src name mut nr ss)
         (es1, entered, FEMPTY, tn with t_var := FEMPTY)
         (\H res ee G' tn' t'. F)
         (\H res ee gt r.
            intcall_callee_exit_full_mods mods (DF, lo) H func cenv cx mut nr rtv rc
              (bodyPtrDefs$stmts_accesses mods ss) (if rc = 0 /\ 0 < rbs then SOME (HD argv) else NONE)
              sa.cs_next_id sm.cs_next_id t tn res ee gt r)) ==>
    (fn_has_code sa sm func /\
     fn_has_code shadow_sa shadow_sm shadow_func ==>
     gas_outcome_full_mods F
       (DF, lo, gas_explicit_sites ctx shadow_ctx, ctx, func, PG)
       cenv.ce_modules cx st0 (intcall_rest_at cx src name mut nr ss prev rtv)
       (es1, t, G, tn)
       (\H res ee G tn t'. ?tv. res = INL tv /\
         vv_post_mods H ctx func cenv cx (Call ann (IntCall abstract (src,name)) es dflt)
           es0 sa sm s0 ee tv vv t' /\
         vv_store_bound cx (post_value_type cenv (Call ann (IntCall abstract (src,name)) es dflt))
           (lowered_value_type cenv (Call ann (IntCall abstract (src,name)) es dflt))
           ee tv vv t' /\
         t'.vs_current_bb = sm.cs_current_bb /\
         t'.vs_inst_idx = LENGTH sm.cs_current_insts /\
         ghost_sites_placed ctx G t' /\
         alloca_history func t' /\
         (ctx_has_dalloca ctx ==> allocas_below_fmp t') /\
         s0.vs_alloca_next <= t'.vs_alloca_next /\
         ghost_inv_at (DF H) lo d cenv cx ee G tn t' /\
         ptr_vv_ok cx
           (post_value_type cenv (Call ann (IntCall abstract (src,name)) es dflt))
           tv vv ee G tn t' /\
         (cenv.ce_is_ctor /\ vv_location vv = SOME LocCode ==>
          ?val. read_result cx tv ee = (INL val, ee) /\
                !rt w. evaluate_type (get_tenv cx)
                         (post_value_type cenv
                            (Call ann (IntCall abstract (src,name)) es dflt)) =
                         SOME rt /\
                       eval_operand (vv_operand vv) t' = SOME w ==>
                       w2n w + type_memory_size rt <= lo /\
                       (!mem. mem_agree_outside tn.t_mem t'.vs_memory mem ==>
                              val_in_memory rt val (w2n w) mem)) /\
         (!ty' op. vv = StackValue ty' op /\
                   ~is_word_type
                      (post_value_type cenv
                         (Call ann (IntCall abstract (src,name)) es dflt)) ==>
                   ptr_buf_ok cenv (Call ann (IntCall abstract (src,name)) es dflt)
                     op G t') /\
         (!ty' p. vv = LocatedValue ty' p /\ p.ptr_location = LocMemory ==>
                  ptr_buf_ok cenv (Call ann (IntCall abstract (src,name)) es dflt)
                    p.ptr_operand G t') /\
         ghost_kept_at lo cenv es0 sa G0 tn0 s0 G tn)
       (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\
         (ctx_has_dalloca ctx ==> !s. r = Halt s ==> allocas_below_fmp s))) /\
    (!op sb shadow_sb.
       unwrap_value cenv vv sm = (op, sb) /\
       unwrap_value cenv vv shadow_sm = (op, shadow_sb) /\
       gas_shadow_state sb shadow_sb /\
       fn_has_code sa sb func /\
       fn_has_code shadow_sa shadow_sb shadow_func /\
       gas_admissible
         (bind (intcall_rest_at cx src name mut nr ss prev rtv) (read_result cx))
         expr_res_ok es1 ==>
       gas_outcome_full_mods F
         (DF, lo, gas_explicit_sites ctx shadow_ctx, ctx, func, PG)
         cenv.ce_modules cx st0
         (bind (intcall_rest_at cx src name mut nr ss prev rtv) (read_result cx))
         (es1, t, G, tn)
         (\H res ee G tn t'. ?v. res = INL v /\
           expr_post_mods H ctx func cenv cx (Call ann (IntCall abstract (src,name)) es dflt)
             es0 sa sb s0 ee v op t' /\
           expr_store_bound cx
             (post_value_type cenv (Call ann (IntCall abstract (src,name)) es dflt)) v op t' /\
           t'.vs_current_bb = sb.cs_current_bb /\
           t'.vs_inst_idx = LENGTH sb.cs_current_insts /\
           ghost_sites_placed ctx G t' /\
           alloca_history func t' /\
           (ctx_has_dalloca ctx ==> allocas_below_fmp t') /\
           s0.vs_alloca_next <= t'.vs_alloca_next /\
           ghost_inv_at (DF H) lo d cenv cx ee G tn t' /\
           ptr_val_ok cx
             (post_value_type cenv (Call ann (IntCall abstract (src,name)) es dflt))
             v op G tn t' /\
           (~is_word_type
               (post_value_type cenv (Call ann (IntCall abstract (src,name)) es dflt)) ==>
            ptr_buf_ok cenv (Call ann (IntCall abstract (src,name)) es dflt) op G t') /\
           ghost_kept_at lo cenv es0 sa G0 tn0 s0 G tn)
         (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\
           (ctx_has_dalloca ctx ==> !s. r = Halt s ==> allocas_below_fmp s)))
Proof
  rpt gen_tac >>
  disch_then (strip_assume_tac o Q.SPEC `PG` o MATCH_MP intcall_return_full_owned) >>
  conj_tac >-
    (strip_tac >>
     qpat_assum `_ ==> gasOutcomeFullMods$gas_outcome_full_mods F _ _ _ _ _ _ _ _`
       drule_all >>
     disch_then (fn outcome =>
       irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_mono >>
       irule_at Any outcome) >>
     simp[] >> rpt strip_tac >> qexists_tac `tv` >> simp[]) >>
  first_assum ACCEPT_TAC
QED
