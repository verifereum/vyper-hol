Theory runtimeSymSrcModuleDispatch
Ancestors
  runtimeSymSrcInterfaces runtimeSymSrcEmission moduleLowering compileEnv
  emitHelper list pair loweringShapeDefs runtimeSymSrcBlockEmission stackPlanTypes
  runtimeSymSrcContext stmtLowering alist

Theorem runtime_sym_selector_case[local]:
  (!st u st'. EVERY runtime_sym_inst (state_insts st) /\
     match_body st = (u,st') ==> EVERY runtime_sym_inst (state_insts st')) /\
  ~is_label_operand mid /\ runtime_sym_label label /\
  EVERY runtime_sym_inst (state_insts s) /\
  compile_selector_case mid sel label match_body s = (u,s') ==>
  EVERY runtime_sym_inst (state_insts s')
Proof
  simp[compile_selector_case_def, comp_ignore_bind_def, comp_bind_assoc, comp_bind_def] >>
  rpt (pairarg_tac >> simp[]) >> strip_tac >> gvs[comp_return_def] >>
  qpat_assum `emit_op EQ _ _ = _` (mp_then Any mp_tac runtime_sym_emit_op) >>
  simp[is_label_operand_def] >> strip_tac >>
  imp_res_tac runtime_sym_fresh_label >> gvs[] >>
  drule_at (Pat `emit_inst JNZ _ _ _ = _`) runtime_sym_jnz >>
  simp[] >> strip_tac >>
  imp_res_tac runtime_sym_new_block_result >> gvs[] >>
  first_x_assum (drule_at (Pat `match_body _ = _`)) >> simp[]
QED

Theorem runtime_sym_selector_checks:
  !sels mid s u s'. ~is_label_operand mid /\
    EVERY (\(sel,lbl). runtime_sym_label lbl) sels /\
    EVERY runtime_sym_inst (state_insts s) /\
    compile_selector_checks mid sels s = (u,s') ==>
    EVERY runtime_sym_inst (state_insts s')
Proof
  Induct >- simp[compile_selector_checks_def, comp_return_def] >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >>
  simp[compile_selector_checks_def, comp_bind_def, comp_ignore_bind_def] >>
  rpt (pairarg_tac >> simp[]) >> strip_tac >>
  imp_res_tac runtime_sym_fresh_label >> gvs[] >>
  drule_at (Pat `compile_selector_case _ _ _ _ _ = _`) runtime_sym_selector_case >>
  simp[] >> impl_tac >- metis_tac[runtime_sym_jump] >> strip_tac >>
  first_x_assum (drule_at (Pat `compile_selector_checks _ _ _ = _`)) >> simp[]
QED

Theorem runtime_sym_linear_dispatch_prefix[local]:
  runtime_sym_label fallback /\ EVERY runtime_sym_inst (state_insts s) /\
  compile_linear_dispatch_prefix fallback s = (mid,s') ==>
  EVERY runtime_sym_inst (state_insts s') /\ ~is_label_operand mid
Proof
  simp[compile_linear_dispatch_prefix_def, comp_bind_def, comp_ignore_bind_def] >>
  rpt (pairarg_tac >> simp[]) >> strip_tac >>
  ntac 3 (rev_dxrule_at (Pat `emit_op _ _ _ = _`) runtime_sym_emit_op >>
    simp[is_label_operand_def] >> strip_tac) >>
  imp_res_tac runtime_sym_fresh_label >> gvs[] >>
  rev_dxrule_at (Pat `emit_inst JNZ _ _ _ = _`) runtime_sym_jnz >> simp[] >> strip_tac >>
  imp_res_tac runtime_sym_new_block_result >> gvs[] >>
  ntac 2 (rev_dxrule_at (Pat `emit_op _ _ _ = _`) runtime_sym_emit_op >>
    simp[is_label_operand_def] >> strip_tac)
QED

Theorem runtime_sym_selector_dispatch_linear:
  EVERY (\(sel,lbl). runtime_sym_label lbl) sels /\
  runtime_sym_label fallback /\ EVERY runtime_sym_inst (state_insts s) /\
  compile_selector_dispatch_linear sels fallback s = (u,s') ==>
  EVERY runtime_sym_inst (state_insts s')
Proof
  simp[compile_selector_dispatch_linear_def, comp_bind_def, comp_ignore_bind_def] >>
  rpt (pairarg_tac >> simp[]) >> strip_tac >>
  drule_at (Pat `compile_linear_dispatch_prefix _ _ = _`)
    runtime_sym_linear_dispatch_prefix >> simp[] >> strip_tac >>
  rev_dxrule_at (Pat `compile_selector_checks _ _ _ = _`) runtime_sym_selector_checks >>
  simp[] >> strip_tac >>
  drule_at (Pat `emit_inst JMP _ _ _ = _`) runtime_sym_jump >> simp[]
QED

Theorem runtime_sym_entry_checks:
  EVERY runtime_sym_inst (state_insts s) /\
  compile_entry_checks n payable s = (u,s') ==>
  EVERY runtime_sym_inst (state_insts s')
Proof
  simp[compile_entry_checks_def, comp_bind_def, comp_ignore_bind_def] >>
  rpt (pairarg_tac >> simp[]) >> strip_tac >>
  `EVERY runtime_sym_inst (state_insts cs')` by
    (qpat_x_assum `(if ~payable then _ else _) _ = _` mp_tac >>
     Cases_on `payable` >> simp[comp_return_def, comp_bind_def, comp_ignore_bind_def]
     >- (strip_tac >> gvs[]) >>
     rpt (pairarg_tac >> simp[]) >> strip_tac >>
     ntac 2 (rev_dxrule_at (Pat `emit_op _ _ _ = _`) runtime_sym_emit_op >>
       simp[] >> strip_tac) >>
     drule_at (Pat `emit_void _ _ _ = _`) runtime_sym_emit_void >> simp[]) >>
  qpat_x_assum `(if _ then _ else _) _ = _` mp_tac >>
  reverse IF_CASES_TAC >> simp[comp_return_def, comp_bind_def, comp_ignore_bind_def]
  >- (strip_tac >> gvs[]) >>
  rpt (pairarg_tac >> simp[]) >> strip_tac >>
  ntac 3 (rev_dxrule_at (Pat `emit_op _ _ _ = _`) runtime_sym_emit_op >>
    simp[is_label_operand_def] >> strip_tac) >>
  drule_at (Pat `emit_void _ _ _ = _`) runtime_sym_emit_void >> simp[]
QED

Theorem runtime_sym_group_entries:
  (!k s u s'. EVERY runtime_sym_inst (state_insts s) /\
    compile_entry_point_kwargs common.ec_env vars off k common.ec_common_label s = (u,s') ==>
    EVERY runtime_sym_inst (state_insts s')) ==>
  !entries mid s u s'. ~is_label_operand mid /\
    EVERY (\(sel,lbl,mincd,k). runtime_sym_label lbl) entries /\
    EVERY runtime_sym_inst (state_insts s) /\
    compile_group_entries mid entries common vars off s = (u,s') ==>
    EVERY runtime_sym_inst (state_insts s')
Proof
  strip_tac >> Induct >- simp[compile_group_entries_def, comp_return_def] >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >>
  simp[compile_group_entries_def, comp_bind_def, comp_ignore_bind_def] >>
  pairarg_tac >> simp[] >> strip_tac >>
  drule_at (Pat `compile_selector_case _ _ _ _ _ = _`) runtime_sym_selector_case >>
  simp[] >> impl_tac
  >- (simp[comp_bind_def] >> rpt gen_tac >> pairarg_tac >> simp[] >> strip_tac >>
      drule_at (Pat `compile_entry_checks _ _ _ = _`) runtime_sym_entry_checks >>
      simp[] >> strip_tac >>
      first_assum (drule_at (Pat `compile_entry_point_kwargs _ _ _ _ _ _ = _`)) >> simp[]) >>
  strip_tac >>
  first_x_assum (drule_at (Pat `compile_group_entries _ _ _ _ _ _ = _`)) >> simp[]
QED

(* These provenance projections carry arbitrary package/stmts/default facts
   through dispatch allocation. They avoid repeating eleven-field tuples and
   do not impose any new compiler semantics or assume source safety. *)
Definition runtime_sym_group_def:
  runtime_sym_group P Q D (ExternalSingle (sel,lbl,tz) p) =
    (runtime_sym_label lbl /\ P p) /\
  runtime_sym_group P Q D (ExternalDefaults c entries specs off) =
    (Q c /\ EVERY (\(sel,lbl,n,k). runtime_sym_label lbl) entries /\ EVERY D specs)
End

Definition runtime_sym_job_def:
  runtime_sym_job P Q D (ExternalLegacyJob p) = P p /\
  runtime_sym_job P Q D (ExternalCommonJob c vars) =
    (Q c /\ EVERY (\(n,op,ty,e). ~is_label_operand op /\ D (n,ty,e)) vars)
End

Theorem runtime_sym_kwarg_projection:
  EVERY (\(n,op,ty,e). ~is_label_operand op) vars /\
  MAP (\(n,op,ty,e). (n,ty,e)) vars = specs /\ EVERY D specs ==>
  EVERY (\(n,op,ty,e). ~is_label_operand op /\ D (n,ty,e)) vars
Proof
  qid_spec_tac `specs` >> Induct_on `vars` >> simp[] >>
  gen_tac >> PairCases_on `h` >> simp[]
QED

Theorem runtime_sym_external_groups:
  (!p s u s'. P p /\ EVERY runtime_sym_inst (state_insts s) /\
    compile_external_fn_body (SND p) s = (u,s') ==>
    EVERY runtime_sym_inst (state_insts s')) /\
  (!c specs s vars s'. Q c /\ EVERY D specs /\
    EVERY runtime_sym_inst (state_insts s) /\
    compile_create_kwarg_allocas c.ec_env specs s = (vars,s') ==>
    EVERY runtime_sym_inst (state_insts s') /\
    EVERY (\(n,op,ty,e). ~is_label_operand op) vars /\
    MAP (\(n,op,ty,e). (n,ty,e)) vars = specs) /\
  (!c vars off k s u s'. Q c /\
    EVERY (\(n,op,ty,e). ~is_label_operand op /\ D (n,ty,e)) vars /\
    EVERY runtime_sym_inst (state_insts s) /\
    compile_entry_point_kwargs c.ec_env vars off k c.ec_common_label s = (u,s') ==>
    EVERY runtime_sym_inst (state_insts s')) ==>
  !groups mid s jobs s'. ~is_label_operand mid /\
    EVERY (runtime_sym_group P Q D) groups /\
    EVERY runtime_sym_inst (state_insts s) /\
    compile_external_groups mid groups s = (jobs,s') ==>
    EVERY runtime_sym_inst (state_insts s') /\ EVERY (runtime_sym_job P Q D) jobs
Proof
  strip_tac >> Induct >- simp[compile_external_groups_def, comp_return_def] >>
  gen_tac >> Cases_on `h`
  >- (rename1 `ExternalSingle selector package` >>
      PairCases_on `selector` >> Cases_on `package` >> rpt gen_tac >>
      simp[compile_external_groups_def, comp_bind_def, comp_ignore_bind_def,
           runtime_sym_group_def] >>
      pairarg_tac >> simp[] >> strip_tac >>
      drule_at (Pat `compile_selector_case _ _ _ _ _ = _`) runtime_sym_selector_case >>
      asm_simp_tac bool_ss [] >> impl_tac
      >- (rpt strip_tac >>
          qmatch_asmsub_rename_tac `P (entry_lbl,body_pkg)` >>
          qpat_assum `!p s u s'. P p /\ _ ==> _`
            (qspec_then `(entry_lbl,body_pkg)`
              (match_mp_tac o REWRITE_RULE [pairTheory.SND])) >>
          qexistsl_tac [`st`, `u`] >> asm_rewrite_tac[]) >>
      strip_tac >>
      first_x_assum (drule_at (Pat `compile_external_groups _ _ _ = _`)) >>
      asm_rewrite_tac[]) >>
  qpat_x_assum `!p s u s'. P p /\ _ ==> _` kall_tac >>
  rpt gen_tac >>
  simp[compile_external_groups_def, comp_bind_def, comp_ignore_bind_def,
       runtime_sym_group_def] >>
  rpt (pairarg_tac >> simp[]) >> strip_tac >> gvs[comp_return_def] >>
  first_assum (drule_at (Pat `compile_create_kwarg_allocas _ _ _ = _`)) >>
  simp[] >> strip_tac >>
  `EVERY (\(n,op,ty,e). ~is_label_operand op /\ D (n,ty,e)) kwvars` by
    (irule runtime_sym_kwarg_projection >> goal_assum (drule_at Any) >> simp[]) >>
  `EVERY runtime_sym_inst (state_insts cs'')` by
    (drule_at (Pat `compile_group_entries _ _ _ _ _ _ = _`) runtime_sym_group_entries >>
     disch_then irule >> simp[] >> rpt strip_tac >>
     first_assum (drule_at (Pat `compile_entry_point_kwargs _ _ _ _ _ _ = _`)) >> simp[]) >>
  first_x_assum (drule_at (Pat `compile_external_groups _ _ _ = _`)) >>
  simp[runtime_sym_job_def]
QED

Theorem runtime_sym_group_dispatch_linear:
  (!mid s jobs s'. ~is_label_operand mid /\
    EVERY runtime_sym_inst (state_insts s) /\
    compile_external_groups mid groups s = (jobs,s') ==>
    EVERY runtime_sym_inst (state_insts s') /\ EVERY (runtime_sym_job P Q D) jobs) ==>
  !fallback s jobs s'. runtime_sym_label fallback /\
    EVERY runtime_sym_inst (state_insts s) /\
    compile_group_dispatch_linear groups fallback s = (jobs,s') ==>
    EVERY runtime_sym_inst (state_insts s') /\ EVERY (runtime_sym_job P Q D) jobs
Proof
  strip_tac >> rpt gen_tac >>
  simp[compile_group_dispatch_linear_def, comp_bind_def, comp_ignore_bind_def] >>
  rpt (pairarg_tac >> simp[]) >> strip_tac >> gvs[comp_return_def] >>
  drule_at (Pat `compile_linear_dispatch_prefix _ _ = _`)
    runtime_sym_linear_dispatch_prefix >> simp[] >> strip_tac >>
  first_assum (drule_at (Pat `compile_external_groups _ _ _ = _`)) >>
  simp[] >> strip_tac >>
  drule_at (Pat `emit_inst JMP _ _ _ = _`) runtime_sym_jump >> simp[]
QED

Theorem runtime_sym_external_jobs:
  (!p s u s'. P p /\ EVERY runtime_sym_inst (state_insts s) /\
    compile_external_fn_bodies [p] s = (u,s') ==>
    EVERY runtime_sym_inst (state_insts s')) /\
  (!c vars s u s'. Q c /\
    EVERY (\(n,op,ty,e). ~is_label_operand op /\ D (n,ty,e)) vars /\
    EVERY runtime_sym_inst (state_insts s) /\
    compile_common_function_body c.ec_env c.ec_pos_args vars c.ec_nonreentrant
      c.ec_nkey c.ec_transient c.ec_view c.ec_body c.ec_return s = (u,s') ==>
    EVERY runtime_sym_inst (state_insts s')) ==>
  !jobs s u s'. EVERY (runtime_sym_job P Q D) jobs /\
    EVERY runtime_sym_inst (state_insts s) /\
    compile_external_jobs jobs s = (u,s') ==>
    EVERY runtime_sym_inst (state_insts s')
Proof
  strip_tac >> Induct >- simp[compile_external_jobs_def, comp_return_def] >>
  gen_tac >> Cases_on `h` >> rpt gen_tac >>
  simp[compile_external_jobs_def, comp_bind_def, comp_ignore_bind_def, runtime_sym_job_def] >>
  rpt (pairarg_tac >> pure_asm_rewrite_tac[] >>
       CONV_TAC (DEPTH_CONV pairLib.PAIRED_BETA_CONV)) >> strip_tac
  >- (first_assum (drule_at (Pat `compile_external_fn_bodies _ _ = _`)) >>
      simp[] >> strip_tac >>
      first_x_assum (drule_at (Pat `compile_external_jobs _ _ = _`)) >> simp[]) >>
  imp_res_tac runtime_sym_new_block_result >> gvs[] >>
  first_assum (drule_at (Pat `compile_common_function_body _ _ _ _ _ _ _ _ _ _ = _`)) >>
  simp[] >> strip_tac >>
  first_x_assum (drule_at (Pat `compile_external_jobs _ _ = _`)) >> simp[]
QED

Theorem runtime_sym_runtime_fallback:
  (!ce pay nr key tr view stmts ret s u s'.
    fallback = SOME (ce,pay,nr,key,tr,view,stmts,ret) /\
    EVERY runtime_sym_inst (state_insts s) /\
    compile_fallback_body ce pay nr key tr view stmts ret s = (u,s') ==>
    EVERY runtime_sym_inst (state_insts s')) ==>
  !s u s'. EVERY runtime_sym_inst (state_insts s) /\
    (case fallback of NONE => emit_inst REVERT [Lit 0w; Lit 0w] []
     | SOME (ce,pay,nr,key,tr,view,stmts,ret) =>
       compile_fallback_body ce pay nr key tr view stmts ret) s = (u,s') ==>
    EVERY runtime_sym_inst (state_insts s')
Proof
  strip_tac >> Cases_on `fallback`
  >- (simp[] >> rpt strip_tac >>
      drule_at (Pat `emit_inst _ _ _ _ = _`) runtime_sym_emit_inst >>
      disch_then irule >> simp[] >> qexists `s.cs_next_id` >>
      irule runtime_sym_ordinary_inst >> simp[is_label_operand_def]) >>
  PairCases_on `x` >> simp[] >> metis_tac[]
QED

Theorem runtime_sym_empty_revert[local]:
  EVERY runtime_sym_inst (state_insts s) /\ compile_empty_revert s = (u,s') ==>
  EVERY runtime_sym_inst (state_insts s')
Proof
  simp[compile_empty_revert_def, comp_bind_def] >> pairarg_tac >> simp[] >> strip_tac >>
  drule_at (Pat `compile_alloc_buffer _ _ = _`) runtime_sym_alloc_buffer >>
  simp[] >> strip_tac >>
  drule_at (Pat `emit_inst _ _ _ _ = _`) runtime_sym_emit_inst >>
  disch_then irule >> simp[] >> qexists_tac `s.cs_next_id` >>
  irule runtime_sym_ordinary_inst >> simp[is_label_operand_def]
QED

Theorem runtime_sym_runtime_fallback_allocated[local]:
  (!ce pay nr key tr view stmts ret s u s'.
    fallback = SOME (ce,pay,nr,key,tr,view,stmts,ret) /\
    EVERY runtime_sym_inst (state_insts s) /\
    compile_fallback_body ce pay nr key tr view stmts ret s = (u,s') ==>
    EVERY runtime_sym_inst (state_insts s')) ==>
  !s u s'. EVERY runtime_sym_inst (state_insts s) /\
    (case fallback of NONE => compile_empty_revert
     | SOME (ce,pay,nr,key,tr,view,stmts,ret) =>
       compile_fallback_body ce pay nr key tr view stmts ret) s = (u,s') ==>
    EVERY runtime_sym_inst (state_insts s')
Proof
  Cases_on `fallback`
  >- (simp[] >> rpt strip_tac >> drule_all runtime_sym_empty_revert >> simp[]) >>
  PairCases_on `x` >> simp[]
QED

Theorem runtime_sym_linear_fn_checks[local]:
  (!lbl pkg st u st'. MEM (lbl,pkg) packages /\ EVERY runtime_sym_inst (state_insts st) /\
     compile_external_fn_body pkg st = (u,st') ==> EVERY runtime_sym_inst (state_insts st')) ==>
  !sels mid s u s'. ~is_label_operand mid /\
    EVERY (\(sel,lbl). runtime_sym_label lbl) sels /\
    EVERY runtime_sym_inst (state_insts s) /\
    compile_linear_fn_checks mid sels packages s = (u,s') ==>
    EVERY runtime_sym_inst (state_insts s')
Proof
  strip_tac >> Induct >- simp[compile_linear_fn_checks_def, comp_return_def] >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >>
  Cases_on `ALOOKUP packages h1` >>
  simp[compile_linear_fn_checks_def, comp_ignore_bind_def, comp_bind_def, comp_return_def]
  >- (strip_tac >> first_x_assum (drule_at (Pat `compile_linear_fn_checks _ _ _ _ = _`)) >>
      asm_rewrite_tac[]) >>
  pairarg_tac >> simp[] >> strip_tac >>
  drule_at (Pat `compile_selector_case _ _ _ _ _ = _`) runtime_sym_selector_case >>
  asm_simp_tac bool_ss [] >> impl_tac
  >- (rpt strip_tac >> drule ALOOKUP_MEM >> strip_tac >>
      first_x_assum (drule_at (Pat `MEM _ packages`)) >>
      disch_then (drule_at (Pat `compile_external_fn_body _ _ = _`)) >> asm_rewrite_tac[]) >>
  strip_tac >> first_x_assum (drule_at (Pat `compile_linear_fn_checks _ _ _ _ = _`)) >>
  asm_rewrite_tac[]
QED

Theorem runtime_sym_generate_runtime:
  (!lbl pkg s u s'. MEM (lbl,pkg) external_fns /\ EVERY runtime_sym_inst (state_insts s) /\
    compile_external_fn_body pkg s = (u,s') ==>
    EVERY runtime_sym_inst (state_insts s')) /\
  (!s u s'. EVERY runtime_sym_inst (state_insts s) /\
    compile_internal_fn_bodies internal_fns s = (u,s') ==>
    EVERY runtime_sym_inst (state_insts s')) /\
  (!ce pay nr key tr view stmts ret s u s'.
    fallback = SOME (ce,pay,nr,key,tr,view,stmts,ret) /\
    EVERY runtime_sym_inst (state_insts s) /\
    compile_fallback_body ce pay nr key tr view stmts ret s = (u,s') ==>
    EVERY runtime_sym_inst (state_insts s')) ==>
  !s u s'. EVERY (\(sel,lbl,tz). runtime_sym_label lbl) selectors /\
    EVERY runtime_sym_inst (state_insts s) /\
    compile_generate_runtime selectors external_fns internal_fns fallback Linear
      buckets metadata dense entry_info s = (u,s') ==>
    EVERY runtime_sym_inst (state_insts s')
Proof
  strip_tac >> rpt gen_tac >>
  Cases_on `fresh_label "fallback" s` >>
  rename1 `fresh_label "fallback" s = (fb_lbl,after_label)` >>
  Cases_on `compile_linear_dispatch_prefix fb_lbl after_label` >>
  rename1 `compile_linear_dispatch_prefix fb_lbl after_label = (mid,after_prefix)` >>
  Cases_on `compile_linear_fn_checks mid (MAP (\(sel,lbl,tz). (sel,lbl)) selectors)
    external_fns after_prefix` >>
  rename1 `compile_linear_fn_checks _ _ _ after_prefix = (_,after_checks)` >>
  Cases_on `emit_inst JMP [Label fb_lbl] [] after_checks` >>
  rename1 `emit_inst JMP _ _ after_checks = (_,after_jump)` >>
  Cases_on `new_block fb_lbl after_jump` >>
  rename1 `new_block fb_lbl after_jump = (_,after_block)` >>
  Cases_on `(case fallback of NONE => compile_empty_revert
    | SOME (ce,pay,nr,key,tr,view,stmts,ret) =>
        compile_fallback_body ce pay nr key tr view stmts ret) after_block` >>
  rename1 `_ after_block = (_,after_fallback)` >>
  Cases_on `compile_internal_fn_bodies internal_fns after_fallback` >>
  simp[compile_generate_runtime_def, comp_ignore_bind_def, comp_bind_assoc, comp_bind_def,
       comp_return_def, oneTheory.one] >> strip_tac >> gvs[] >>
  imp_res_tac runtime_sym_fresh_label >> gvs[] >>
  drule_at (Pat `compile_linear_dispatch_prefix _ _ = _`)
    runtime_sym_linear_dispatch_prefix >> asm_rewrite_tac[] >> strip_tac >>
  qpat_assum `!lbl pkg s s'. MEM _ external_fns /\ _ ==> _`
    (mp_tac o MATCH_MP (SIMP_RULE bool_ss [oneTheory.one] runtime_sym_linear_fn_checks)) >>
  disch_then (drule_at (Pat `compile_linear_fn_checks _ _ _ _ = _`)) >>
  simp[EVERY_MAP, LAMBDA_PROD] >> strip_tac >>
  drule_at (Pat `emit_inst JMP _ _ _ = _`) runtime_sym_jump >>
  asm_rewrite_tac[] >> strip_tac >>
  imp_res_tac runtime_sym_new_block_result >> gvs[] >>
  qpat_assum `!ce pay nr key tr view stmts ret s s'. _ ==> _`
    (mp_tac o MATCH_MP (SIMP_RULE bool_ss [oneTheory.one] runtime_sym_runtime_fallback_allocated)) >>
  disch_then (fn rule =>
    qpat_assum `_ after_block = (_,after_fallback)` (mp_then Any mp_tac rule)) >>
  asm_rewrite_tac[] >> strip_tac >>
  first_assum (drule_at (Pat `compile_internal_fn_bodies _ _ = _`)) >> asm_rewrite_tac[]
QED

Theorem runtime_sym_generate_grouped_runtime:
  (!mid s jobs s'. ~is_label_operand mid /\
    EVERY (runtime_sym_group P Q D) groups /\
    EVERY runtime_sym_inst (state_insts s) /\
    compile_external_groups mid groups s = (jobs,s') ==>
    EVERY runtime_sym_inst (state_insts s') /\ EVERY (runtime_sym_job P Q D) jobs) /\
  (!jobs s u s'. EVERY (runtime_sym_job P Q D) jobs /\
    EVERY runtime_sym_inst (state_insts s) /\
    compile_external_jobs jobs s = (u,s') ==>
    EVERY runtime_sym_inst (state_insts s')) /\
  (!s u s'. EVERY runtime_sym_inst (state_insts s) /\
    compile_internal_fn_bodies internal_fns s = (u,s') ==>
    EVERY runtime_sym_inst (state_insts s')) /\
  (!ce pay nr key tr view stmts ret s u s'.
    fallback = SOME (ce,pay,nr,key,tr,view,stmts,ret) /\
    EVERY runtime_sym_inst (state_insts s) /\
    compile_fallback_body ce pay nr key tr view stmts ret s = (u,s') ==>
    EVERY runtime_sym_inst (state_insts s')) ==>
  !s u s'. EVERY (runtime_sym_group P Q D) groups /\
    EVERY runtime_sym_inst (state_insts s) /\
    compile_generate_grouped_runtime groups internal_fns fallback s = (u,s') ==>
    EVERY runtime_sym_inst (state_insts s')
Proof
  strip_tac >> rpt gen_tac >>
  simp[compile_generate_grouped_runtime_def, comp_bind_def, comp_ignore_bind_def] >>
  rpt (pairarg_tac >> pure_asm_rewrite_tac[] >>
       CONV_TAC (DEPTH_CONV pairLib.PAIRED_BETA_CONV)) >>
  strip_tac >> gvs[comp_return_def] >>
  imp_res_tac runtime_sym_fresh_label >>
  imp_res_tac runtime_sym_new_block_result >> gvs[] >>
  drule_at (Pat `compile_group_dispatch_linear _ _ _ = _`)
    runtime_sym_group_dispatch_linear >>
  disch_then (qspecl_then [`Q`,`P`,`D`] mp_tac) >>
  simp[] >> (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  first_assum (drule_at (Pat `compile_external_jobs _ _ = _`)) >>
  simp[] >> strip_tac >>
  qpat_x_assum `!mid s jobs s'. _ /\ _ /\ compile_external_groups _ _ _ = _ ==> _` kall_tac >>
  qpat_x_assum `!jobs s s'. _ /\ _ /\ compile_external_jobs _ _ = _ ==> _` kall_tac >>
  Cases_on `fallback`
  >- (gvs[] >>
      drule_at (Pat `compile_empty_revert _ = _`) runtime_sym_empty_revert >>
      asm_rewrite_tac[] >> strip_tac >>
      first_assum (drule_at (Pat `compile_internal_fn_bodies _ _ = _`)) >>
      asm_rewrite_tac[]) >>
  PairCases_on `x` >> gvs[] >>
  first_assum (drule_at (Pat `compile_fallback_body _ _ _ _ _ _ _ _ _ = _`)) >>
  simp[] >> strip_tac >>
  first_assum (drule_at (Pat `compile_internal_fn_bodies _ _ = _`)) >> simp[]
QED
