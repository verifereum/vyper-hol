Theory o2M2vReadonlyReachScratch
Ancestors
  readonlyMemoryArgsDefs readonlyMemoryArgsSound functionInlinerContract fcgDefs fcgDfs
  ctxLookupAgreeHelpers venomInst venomInstProps finite_map list rich_list pred_set pair While

Theorem rma_reachable_distinct[local]:
  ALL_DISTINCT (MAP (\f. f.fn_name) C.ctx_functions) ==>
  ALL_DISTINCT (MAP (\f. f.fn_name) (reachable_ctx C).ctx_functions)
Proof
  simp[reachable_ctx_def] >>
  metis_tac[sublist_ALL_DISTINCT, MAP_SUBLIST, FILTER_sublist]
QED

Theorem rma_reachable_lookup[local]:
  ALL_DISTINCT (MAP (\g. g.fn_name) C.ctx_functions) /\
  MEM f (reachable_ctx C).ctx_functions /\ MEM i (fn_insts f) /\
  i.inst_opcode = INVOKE /\ i.inst_operands = Label nm :: args ==>
  lookup_function nm (reachable_ctx C).ctx_functions =
    lookup_function nm C.ctx_functions
Proof
  strip_tac >>
  Cases_on `lookup_function nm C.ctx_functions`
  >- (Cases_on `lookup_function nm (reachable_ctx C).ctx_functions` >> simp[] >>
      imp_res_tac venomInstTheory.lookup_function_not_mem >>
      imp_res_tac venomInstTheory.lookup_function_mem >>
      fs[reachable_ctx_def, MEM_MAP, MEM_FILTER] >> metis_tac[]) >>
  rename1 `lookup_function nm C.ctx_functions = SOME callee` >>
  imp_res_tac lookup_function_selected_name >>
  imp_res_tac venomInstTheory.lookup_function_MEM >>
  `lookup_function f.fn_name C.ctx_functions = SOME f` by
    (irule venomInstPropsTheory.lookup_function_self >>
     fs[reachable_ctx_def, MEM_FILTER]) >>
  `fn_directly_calls C f.fn_name nm` by
    (simp[fn_directly_calls_def] >> metis_tac[]) >>
  `MEM nm (ctx_fn_names C)` by
    metis_tac[ctx_fn_names_def, venomInstTheory.lookup_function_mem] >>
  `fcg_is_reachable (fcg_analyze C) nm` by
    (Cases_on `C.ctx_entry` >>
     fs[reachable_ctx_def, MEM_FILTER, fcg_analyze_def, fcg_is_reachable_def,
        fcg_empty_def] >>
     rename1 `C.ctx_entry = SOME entry` >>
     drule_all (Q.SPECL [`C`, `[entry]`, `[]`, `fcg_empty`]
       fcg_dfs_reachable_closed |> SIMP_RULE (srw_ss()) [fcg_empty_def]) >>
     simp[]) >>
  `MEM callee (reachable_ctx C).ctx_functions` by simp[reachable_ctx_def, MEM_FILTER] >>
  metis_tac[venomInstPropsTheory.lookup_function_self, rma_reachable_distinct]
QED

Theorem icf_invoke_layout_reachable:
  !C fn i.
    ALL_DISTINCT (MAP (\f. f.fn_name) C.ctx_functions) /\
    MEM fn (reachable_ctx C).ctx_functions /\
    MEM i (fn_insts fn) /\ i.inst_opcode = INVOKE ==>
    icf_invoke_layout (reachable_ctx C).ctx_functions i = icf_invoke_layout C.ctx_functions i
Proof
  rpt strip_tac >>
  Cases_on `i.inst_operands` >> simp[icf_invoke_layout_def, icf_get_callee_name_def] >>
  rename1 `i.inst_operands = operand :: args` >> Cases_on `operand` >>
  simp[icf_invoke_layout_def, icf_get_callee_name_def] >>
  rename1 `i.inst_operands = Label nm :: args` >>
  `lookup_function nm (reachable_ctx C).ctx_functions =
    lookup_function nm C.ctx_functions` by metis_tac[rma_reachable_lookup] >>
  fs[lookup_function_def]
QED

Theorem icf_invoke_layout_name_mem:
  !functions i nm hp.
    icf_invoke_layout functions i = SOME (nm, hp) ==>
    MEM nm (MAP (\f. f.fn_name) functions)
Proof
  rpt gen_tac >>
  Cases_on `icf_get_callee_name i` >> simp[icf_invoke_layout_def] >>
  rename1 `icf_get_callee_name i = SOME name` >>
  Cases_on `FIND (\f. f.fn_name = name) functions` >> simp[MEM_MAP] >>
  strip_tac >>
  drule venomInstTheory.FIND_MEM >> drule venomInstTheory.FIND_P >>
  simp[] >> metis_tac[]
QED

Theorem icf_fn_meta_of_reachable_lookup:
  !C g.
    ALL_DISTINCT (MAP (\f. f.fn_name) C.ctx_functions) /\
    MEM g (reachable_ctx C).ctx_functions ==>
    FLOOKUP (icf_fn_meta_of (reachable_ctx C)) g.fn_name = FLOOKUP (icf_fn_meta_of C) g.fn_name
Proof
  `!K f. ALL_DISTINCT (MAP (\g. g.fn_name) K.ctx_functions) /\
         MEM f K.ctx_functions ==>
         FLOOKUP (icf_fn_meta_of K) f.fn_name = SOME (icf_fn_meta_of_fn f)` by
    (rpt strip_tac >> rewrite_tac[icf_fn_meta_of_def, FOLDL_FUPDATE_LIST] >>
     irule alistTheory.mem_to_flookup >>
     simp[MAP_MAP_o, combinTheory.o_DEF, MEM_MAP] >> metis_tac[]) >>
  rpt strip_tac >>
  `MEM g C.ctx_functions` by fs[reachable_ctx_def, MEM_FILTER] >>
  metis_tac[rma_reachable_distinct]
QED

Theorem rma_handle_reachable[local]:
  ALL_DISTINCT (MAP (\g. g.fn_name) C.ctx_functions) /\
  MEM f (reachable_ctx C).ctx_functions /\ MEM i (fn_insts f) /\
  i.inst_opcode = INVOKE ==>
  rma_handle_invoke (reachable_ctx C).ctx_functions
    (DRESTRICT st (set (MAP (\g. g.fn_name) (reachable_ctx C).ctx_functions)))
    root i =
  rma_handle_invoke C.ctx_functions st root i
Proof
  strip_tac >>
  drule_all icf_invoke_layout_reachable >> disch_then (assume_tac o SYM) >>
  Cases_on `i.inst_operands` >> simp[rma_handle_invoke_def] >>
  Cases_on `icf_invoke_layout (reachable_ctx C).ctx_functions i` >> simp[] >>
  rename1 `icf_invoke_layout (reachable_ctx C).ctx_functions i = SOME layout` >>
  PairCases_on `layout` >>
  drule_then assume_tac icf_invoke_layout_name_mem >>
  simp[callee_arg_readonly_def, FLOOKUP_DRESTRICT]
QED

Theorem rma_analyze_reachable[local]:
  ALL_DISTINCT (MAP (\g. g.fn_name) C.ctx_functions) /\
  MEM f (reachable_ctx C).ctx_functions ==>
  rma_analyze_fn (reachable_ctx C).ctx_functions
    (DRESTRICT st (set (MAP (\g. g.fn_name) (reachable_ctx C).ctx_functions)))
    defs info f =
  rma_analyze_fn C.ctx_functions st defs info f
Proof
  strip_tac >>
  `!bb i root. MEM bb f.fn_blocks /\ MEM i bb.bb_instructions ==>
    (if i.inst_opcode = INVOKE then
       rma_handle_invoke (reachable_ctx C).ctx_functions
         (DRESTRICT st (set (MAP (\g. g.fn_name) (reachable_ctx C).ctx_functions)))
         root i
     else case mem_write_ops i of NONE => {} | SOME ops => root ops.iao_ofst) =
    (if i.inst_opcode = INVOKE then rma_handle_invoke C.ctx_functions st root i
     else case mem_write_ops i of NONE => {} | SOME ops => root ops.iao_ofst)` by
    (rpt strip_tac >> Cases_on `i.inst_opcode = INVOKE` >> simp[] >>
     metis_tac[rma_handle_reachable, unitShapeDefsTheory.MEM_fn_insts_blocks_iff, fn_insts_def]) >>
  simp_tac std_ss [rma_analyze_fn_def, LET_THM] >>
  COND_CASES_TAC >> asm_simp_tac std_ss [] >>
  AP_THM_TAC >> AP_TERM_TAC >> ABS_TAC >> NTAC 4 AP_TERM_TAC >>
  simp_tac std_ss [MAP_EQ_f] >> rpt strip_tac >>
  NTAC 2 AP_TERM_TAC >>
  simp_tac std_ss [MAP_EQ_f] >> rpt strip_tac >>
  first_x_assum irule >> metis_tac[]
QED

Theorem rma_reachable_table_supported:
  !C. ALL_DISTINCT (MAP (\f. f.fn_name) C.ctx_functions) ==>
    !nm s k.
      FLOOKUP (DRESTRICT (readonly_mem_analyze C)
        (set (MAP (\f. f.fn_name) (reachable_ctx C).ctx_functions))) nm = SOME s /\
      k < LENGTH s /\ EL k s ==>
      ?f. MEM f (reachable_ctx C).ctx_functions /\ f.fn_name = nm /\
          k < LENGTH
            (rma_analyze_fn (reachable_ctx C).ctx_functions
              (DRESTRICT (readonly_mem_analyze C)
                (set (MAP (\g. g.fn_name) (reachable_ctx C).ctx_functions)))
              (fn_var_defs f) (collect_param_info (icf_fn_meta_of (reachable_ctx C)) f) f) /\
          EL k
            (rma_analyze_fn (reachable_ctx C).ctx_functions
              (DRESTRICT (readonly_mem_analyze C)
                (set (MAP (\g. g.fn_name) (reachable_ctx C).ctx_functions)))
              (fn_var_defs f) (collect_param_info (icf_fn_meta_of (reachable_ctx C)) f) f)
Proof
  rpt strip_tac >>
  qpat_x_assum `FLOOKUP (DRESTRICT _ _) nm = SOME s` mp_tac >>
  simp[FLOOKUP_DRESTRICT, COND_RAND, COND_RATOR, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >>
  rename1 `MEM f (reachable_ctx C).ctx_functions` >>
  qexists_tac `f` >> simp[] >>
  `MEM f C.ctx_functions` by fs[reachable_ctx_def, MEM_FILTER] >>
  `rma_is_readonly (readonly_mem_analyze C) f.fn_name k`
    by metis_tac[rma_is_readonly_iff] >>
  mp_tac (Q.SPECL [`icf_fn_meta_of C`, `C`, `f`, `k`]
    rma_analyze_fn_equation |> REWRITE_RULE [GSYM readonly_mem_analyze_def]) >>
  simp[] >> strip_tac >> gvs[] >>
  `collect_param_info (icf_fn_meta_of (reachable_ctx C)) f =
    collect_param_info (icf_fn_meta_of C) f` by
    (drule_all icf_fn_meta_of_reachable_lookup >> simp[collect_param_info_def]) >>
  simp[rma_analyze_reachable]
QED

Theorem rma_readonly_name_in_context:
  rma_is_readonly (readonly_mem_analyze C) nm k ==>
  ?f. MEM f C.ctx_functions /\ f.fn_name = nm
Proof
  CCONTR_TAC >> fs[] >>
  `!xs infos tab. EVERY (\f. f.fn_name <> nm) xs /\ FLOOKUP tab nm = NONE ==>
    FLOOKUP (FOLDL (\fm fn.
      case FLOOKUP infos fn.fn_name of
        SOME info => fm |+ (fn.fn_name, GENLIST (\i. T) (LENGTH info.fpi_invoke_params))
      | NONE => fm) tab xs) nm = NONE` by
    (Induct >> simp[] >> rpt strip_tac >>
     first_x_assum irule >> Cases_on `FLOOKUP infos h.fn_name` >> simp[FLOOKUP_UPDATE]) >>
  `!infos defs tab. FLOOKUP tab nm = NONE ==>
    FLOOKUP (SND (rma_fixpoint_step C.ctx_functions infos defs tab)) nm = NONE` by
    (simp[rma_fixpoint_step_def, LET_THM] >>
     qabbrev_tac `functions = C.ctx_functions` >>
     rpt gen_tac >> strip_tac >>
     qmatch_goalsub_abbrev_tac `FOLDL visit (F,tab) functions` >>
     `!xs a. EVERY (\f. f.fn_name <> nm) xs /\ FLOOKUP (SND a) nm = NONE ==>
       FLOOKUP (SND (FOLDL visit a xs)) nm = NONE` suffices_by
       (disch_then irule >> fs[Abbr `functions`, EVERY_MEM] >> metis_tac[]) >>
     Induct >> simp[] >> rpt strip_tac >> first_x_assum irule >>
     PairCases_on `a` >> fs[Abbr `visit`, LET_THM] >>
     Cases_on `FLOOKUP infos h.fn_name` >> Cases_on `FLOOKUP defs h.fn_name` >>
     simp[FLOOKUP_UPDATE, COND_RAND, COND_RATOR]) >>
  qpat_x_assum `rma_is_readonly _ _ _` mp_tac >>
  simp[readonly_mem_analyze_def, rma_analyze_def, LET_THM, rma_is_readonly_iff] >>
  qmatch_goalsub_abbrev_tac `OWHILE guard advance start` >>
  Cases_on `OWHILE guard advance start` >> simp[FLOOKUP_EMPTY] >>
  rename1 `OWHILE guard advance start = SOME result` >>
  mp_tac (OWHILE_INV_IND
    |> INST_TYPE [alpha |-> ``:(bool # (string, bool list) fmap)``]
    |> Q.INST [`P` |-> `\a. FLOOKUP (SND a) nm = NONE`]
    |> Q.SPECL [`guard`, `advance`, `start`]) >>
  impl_tac
  >- (simp[Abbr `start`, Abbr `advance`, FORALL_PROD, rma_init_state_def] >>
      fs[EVERY_MEM] >> metis_tac[FLOOKUP_EMPTY]) >>
  disch_then (qspec_then `result` mp_tac) >>
  PairCases_on `result` >> simp[]
QED

Theorem rma_readonly_mark_in_context:
  !C nm k.
    ALL_DISTINCT (MAP (\f. f.fn_name) C.ctx_functions) /\
    rma_is_readonly (readonly_mem_analyze C) nm k ==>
    ?f. MEM f C.ctx_functions /\ f.fn_name = nm
Proof
  metis_tac[rma_readonly_name_in_context]
QED
