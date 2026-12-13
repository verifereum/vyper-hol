structure bodyArrayRecheckLib : sig
  val prepare_head : Thm.thm -> Abbrev.tactic
  val recheck_source : Thm.thm -> Thm.thm -> Abbrev.tactic
end =
struct

open HolKernel boolLib bossLib
open compileEnvTheory vyperInterpreterTheory vyperStateTheory
open venomInstTheory vyperASTTheory

fun prepare_head head_thm =
  qx_genl_tac [`pre`,`pv`,`sel`,`rest`,`tag`] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `sites = src` by
    (qpat_assum `pre ++ [_] ++ rest = sites` mp_tac >>
     Cases_on `overlap` >> simp[NoAsms,Abbr `sites`,listTheory.APPEND_eq_NIL]) >>
  `pre ++ (pv,sel)::rest = src` by
    (qpat_assum `pre ++ [_] ++ rest = sites` mp_tac >>
     simp[listTheory.APPEND_ASSOC]) >>
  `C sm rhs_state Gr trhs u (pv,sel) tag /\ site_decl (pv,sel) tag` by
    fs[Abbr `guard_rel`] >>
  pop_assum (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`C` |-> `C`, `site_decl` |-> `site_decl`, `bt` |-> `t`,
    `st` |-> `gas_target`, `target_place` |-> `PlaceR p`, `src` |-> `src`,
    `mid` |-> `mid`, `mods` |-> `cenv.ce_modules`, `env` |-> `env`,
    `ctx` |-> `ctx`, `func` |-> `func`, `st0` |-> `st0`, `H` |-> `H`,
    `DF` |-> `DF`, `lo` |-> `lo`, `d` |-> `d`, `pre` |-> `pre`,
    `rest` |-> `rest`, `pv` |-> `pv`, `sel` |-> `sel`, `tag` |-> `tag`]
    head_thm) >>
  qpat_assum `sites = src` (fn th => PURE_REWRITE_TAC[th])

fun recheck_source list_gas index_gas =
  `!tail. recheck_target_indices cx sites (rhs_state with gas_obs := tail) =
     (FST (recheck_target_indices cx sites rhs_state),rhs_state with gas_obs := tail)` by
    (irule list_gas >> qx_genl_tac [`pv`,`sel`] >> strip_tac >>
     drule_all_then (qx_choose_then `tag` (mp_tac o cj 2)) listTheory.LIST_REL_MEM_IMP >>
     simp[NoAsms,Abbr `guard_rel`] >>
     disch_then (CONJUNCTS_THEN2 mp_tac kall_tac) >>
     qpat_assum `(\sb ee G tn t site tag. _) = C`
       (fn th => PURE_REWRITE_TAC[GSYM th]) >> BETA_TAC >>
     POP_ASSUM_LIST kall_tac >>
     Cases_on `tag`
     >- (simp[NoAsms] >> strip_tac >> simp[index_gas] >>
         simp[recheck_target_index_def,extend_place_def,extend_storage_place_def,
              check_def,vyperStateTheory.assert_def,ignore_bind_def,bind_def,
              lift_option_type_def,return_def,listTheory.oEL_THM]) >>
     qmatch_goalsub_rename_tac `SOME (triple:operand # operand # data_location)` >>
     PairCases_on `triple` >> simp[NoAsms] >> strip_tac >> simp[index_gas])

end
