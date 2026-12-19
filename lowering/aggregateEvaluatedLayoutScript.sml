Theory aggregateEvaluatedLayout
Ancestors
  exprSimHyps exprSimHypsDefs vyperTypeSystem vyperValue valueEncoding
  vyperTypeArgFits compileEnv allocLimits list
  exprSimLayoutTransport memoryValueEncoding memoryValueDefs
  valueEncodingProofs vyperTyping vyperTypeDefaults vyperTypeValues

Theorem arg_fits_evaluated_memory_size:
  (!t u. arg_type_fits t u ==>
    !tenv tv tu. evaluate_type tenv t = SOME tv /\
      evaluate_type tenv u = SOME tu ==>
      type_memory_size tv <= type_memory_size tu) /\
  (!ts us. arg_types_fit ts us ==>
    !tenv tvs tus. OPT_MMAP (evaluate_type tenv) ts = SOME tvs /\
      OPT_MMAP (evaluate_type tenv) us = SOME tus ==>
      type_memory_size_list tvs <= type_memory_size_list tus)
Proof
  ho_match_mp_tac arg_type_fits_ind >> rpt conj_tac >> rpt gen_tac >>
  simp[arg_type_fits_def, evaluate_type_def, AllCaseEqs(),
       type_memory_size_def] >> rpt strip_tac >> gvs[] >>
  simp[type_memory_size_def]
  >- (irule exprSimPropsTheory.word_size_monotone >> simp[])
  >- (irule exprSimPropsTheory.word_size_monotone >> simp[])
  >- (irule arithmeticTheory.LESS_MONO_MULT2 >> simp[] >>
      first_x_assum irule >> metis_tac[])
  >- (first_x_assum irule >> metis_tac[])
  >- (gvs[evaluate_types_OPT_MMAP] >> first_x_assum irule >> metis_tac[]) >>
  metis_tac[arithmeticTheory.LESS_EQ_LESS_EQ_MONO]
QED

Theorem equal_array_size_stride[local]:
  0 < n /\ n <= m /\ a <= b /\ n * a = m * b ==> a = b
Proof
  strip_tac >>
  `n * b <= m * b` by simp[arithmeticTheory.LE_MULT_RCANCEL] >>
  `n * b <= n * a` by
    (qpat_assum `n * a = _` SUBST1_TAC >> first_assum ACCEPT_TAC) >>
  fs[arithmeticTheory.LE_MULT_LCANCEL]
QED

(* A widening with unchanged size preserves the bytes of a typed value.
   A zero-capacity dynamic array has only its length word to preserve. *)
Theorem arg_fits_equal_size_memory_rel[local]:
  (!src dst. arg_type_fits src dst ==>
    !tenv sv dv. evaluate_type tenv src = SOME sv /\
      evaluate_type tenv dst = SOME dv /\
      type_memory_size sv = type_memory_size dv ==>
      !v off mem. value_has_type sv v /\ memory_value_rel sv v off mem ==>
        memory_value_rel dv v off mem) /\
  (!ss ds. arg_types_fit ss ds ==>
    !tenv svs dvs.
      OPT_MMAP (evaluate_type tenv) ss = SOME svs /\
      OPT_MMAP (evaluate_type tenv) ds = SOME dvs /\
      type_memory_size_list svs = type_memory_size_list dvs ==>
      !vs off mem. values_have_types svs vs /\ memory_tuple_rel svs vs off mem ==>
        memory_tuple_rel dvs vs off mem)
Proof
  ho_match_mp_tac arg_type_fits_ind >> rw[arg_type_fits_def] >> gvs[]
  >>~- ([`evaluate_type tenv (BaseT _) = SOME _`],
    irule val_in_memory_memory_value_rel >>
    conj_tac >- metis_tac[cj 1 arg_type_fits_value_has_type, arg_type_fits_def] >>
    metis_tac[compatible_base_memory, memory_value_rel_val_in_memory, arg_type_fits_def])
  >>~- ([`evaluate_type tenv (ArrayT _ (Dynamic _)) = SOME _`],
    imp_res_tac evaluate_type_ArrayT_cases >> gvs[] >>
    rename1 `evaluate_type tenv src = SOME sv` >>
    rename1 `evaluate_type tenv dst = SOME dv` >>
    Cases_on `v` >> gvs[value_has_type_def] >>
    rename1 `ArrayV av` >> Cases_on `av` >>
    gvs[value_has_type_def, memory_value_rel_def, type_memory_size_def] >>
    Cases_on `n = 0` >- gvs[] >>
    `type_memory_size sv = type_memory_size dv` by
      (irule equal_array_size_stride >> conj_tac
       >- metis_tac[cj 1 arg_fits_evaluated_memory_size] >>
       qexistsl_tac [`m`, `n`] >> simp[]) >>
    fs[all_have_type_EVERY, listTheory.EVERY_EL] >>
    rpt strip_tac >> first_x_assum irule >>
    qexistsl_tac [`sv`, `tenv`] >> fs[] >>
    qpat_x_assum `!j. j < LENGTH l ==> memory_value_rel _ _ _ _`
      (qspec_then `i` mp_tac) >> simp[])
  >>~- ([`evaluate_type tenv (ArrayT _ (Fixed _)) = SOME _`],
    imp_res_tac evaluate_type_ArrayT_cases >> gvs[] >>
    rename1 `evaluate_type tenv src = SOME sv` >>
    rename1 `evaluate_type tenv dst = SOME dv` >>
    Cases_on `v` >> gvs[value_has_type_def] >>
    rename1 `ArrayV av` >> Cases_on `av` >>
    gvs[value_has_type_def, memory_value_rel_def, type_memory_size_def] >>
    rpt strip_tac >>
    `value_has_type sv
       (case ALOOKUP l i of NONE => default_value sv | SOME v => v)` by
      (Cases_on `ALOOKUP l i` >> simp[]
       >- (qpat_x_assum `evaluate_type tenv src = SOME sv`
             (mp_tac o MATCH_MP default_value_has_type_thm) >> simp[]) >>
       drule_all sparse_has_type_lookup >> simp[]) >>
    `default_value sv = default_value dv` by
      metis_tac[cj 1 arg_type_fits_default_value] >>
    first_x_assum irule >> qexistsl_tac [`sv`, `tenv`] >> fs[] >> metis_tac[])
  >~ [`evaluate_type tenv (TupleT _) = SOME _`]
  >- (gvs[evaluate_type_def, AllCaseEqs(), evaluate_types_OPT_MMAP] >>
      Cases_on `v` >> gvs[value_has_type_def] >>
      rename1 `ArrayV av` >> Cases_on `av` >>
      gvs[value_has_type_def, memory_value_rel_def, type_memory_size_def] >>
      first_x_assum irule >> metis_tac[]) >>
  gvs[OPT_MMAP_def, AllCaseEqs(), type_memory_size_def] >>
  Cases_on `vs` >> gvs[value_has_type_def, memory_value_rel_def] >>
  rename1 `evaluate_type tenv src = SOME tv` >>
  rename1 `evaluate_type tenv dst = SOME tu` >>
  rename1 `OPT_MMAP (evaluate_type tenv) ss = SOME tvs` >>
  rename1 `OPT_MMAP (evaluate_type tenv) ds = SOME tus` >>
  `type_memory_size tv <= type_memory_size tu` by
    metis_tac[cj 1 arg_fits_evaluated_memory_size] >>
  `type_memory_size_list tvs <= type_memory_size_list tus` by
    metis_tac[cj 2 arg_fits_evaluated_memory_size] >>
  `type_memory_size tv = type_memory_size tu /\
   type_memory_size_list tvs = type_memory_size_list tus` by decide_tac >>
  conj_tac
  >- (qpat_x_assum `!te sv dv. evaluate_type te src = SOME sv /\ _ ==> _`
        (qspecl_then [`tenv`, `tv`, `tu`] mp_tac) >> simp[]) >>
  qpat_x_assum `!te svs dvs. OPT_MMAP (evaluate_type te) ss = SOME svs /\ _ ==> _`
    (qspecl_then [`tenv`, `tvs`, `tus`] mp_tac) >> fs[]
QED

Theorem widening_equal_size_val_in_memory:
  type_widens_to tenv sty dty /\
  evaluate_type tenv sty = SOME stv /\ evaluate_type tenv dty = SOME dtv /\
  type_memory_size stv = type_memory_size dtv /\ value_has_type stv v /\
  val_in_memory stv v off mem ==>
  val_in_memory dtv v off mem
Proof
  strip_tac >> gvs[type_widens_to_def] >>
  irule memory_value_rel_val_in_memory >> conj_tac
  >- metis_tac[cj 1 arg_type_fits_value_has_type] >>
  qpat_assum `arg_type_fits sty dty`
    (mp_tac o MATCH_MP (cj 1 arg_fits_equal_size_memory_rel)) >>
  disch_then (qspecl_then [`tenv`, `stv`, `dtv`] mp_tac) >>
  simp[val_in_memory_memory_value_rel]
QED

Theorem arg_type_fits_word_type:
  !t u. arg_type_fits t u ==> (is_word_type t <=> is_word_type u)
Proof
  ho_match_mp_tac (cj 1 arg_type_fits_ind) >>
  simp[arg_type_fits_def, is_word_type_def] >>
  qexists_tac `\ts us. T` >> simp[]
QED

Theorem body_post_type_allocation_bound:
  expr_body_pre ce cx env e es ==>
  !tvt. evaluate_type (get_tenv cx) (post_value_type ce e) = SOME tvt /\
    ~is_word_type (post_value_type ce e) ==>
    type_memory_bytes ce (post_value_type ce e) = type_memory_size tvt /\
    type_memory_size tvt < 2 ** 64
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
  `expr_sim_inv ce cx env es /\ well_typed_expr env e` by
    fs[expr_body_pre_def] >>
  conj_tac
  >- (irule expr_sim_inv_memory_size >> metis_tac[]) >>
  drule_all post_value_type_widens >>
  simp[type_widens_to_def] >> strip_tac >>
  drule expr_body_pre_type_evaluates >> simp[optionTheory.IS_SOME_EXISTS] >>
  disch_then (qx_choose_then `dtv` assume_tac) >>
  `~is_word_type (expr_type e)` by metis_tac[arg_type_fits_word_type] >>
  `type_alloc_ok ce (expr_type e)` by
    metis_tac[expr_body_pre_def, alloc_limits_expr_type_alloc_ok] >>
  `type_memory_bytes ce (expr_type e) < 2 ** 64` by
    fs[type_alloc_ok_def] >>
  `type_memory_bytes ce (expr_type e) = type_memory_size dtv` by
    metis_tac[expr_sim_inv_memory_size] >>
  `type_memory_size tvt <= type_memory_size dtv` by
    (gvs[] >> metis_tac[cj 1 arg_fits_evaluated_memory_size]) >> gvs[]
QED
