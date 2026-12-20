Theory fnScheduleReplaceProps
Ancestors venomInst venomWf irSupply list

Theorem MAP_replace_fn_names:
  g.fn_name = name ==>
  MAP (\f. f.fn_name) (MAP (\f. if f.fn_name = name then g else f) fns) =
  MAP (\f. f.fn_name) fns
Proof
  strip_tac >> simp[MAP_MAP_o, combinTheory.o_DEF] >>
  irule MAP_CONG >> simp[] >> rw[]
QED

Theorem MEM_MAP_replace_fn:
  MEM f (MAP (\f. if f.fn_name = name then g else f) fns) ==>
  f = g \/ (MEM f fns /\ f.fn_name <> name)
Proof
  simp[MEM_MAP, PULL_EXISTS] >> qx_gen_tac `f0` >> rpt strip_tac >>
  Cases_on `f0.fn_name = name` >> gvs[]
QED

Theorem ctx_fn_names_MAP_replace:
  g.fn_name = name ==>
  ctx_fn_names (ctx with ctx_functions :=
    MAP (\f. if f.fn_name = name then g else f) ctx.ctx_functions) =
  ctx_fn_names ctx
Proof
  simp[ctx_fn_names_def, MAP_replace_fn_names]
QED

Theorem ctx_wf_MAP_replace:
  ctx_wf ctx /\ g.fn_name = name ==>
  ctx_wf (ctx with ctx_functions :=
    MAP (\f. if f.fn_name = name then g else f) ctx.ctx_functions)
Proof
  simp[ctx_wf_def, ctx_distinct_fn_names_def, ctx_has_entry_def,
       ctx_fn_names_MAP_replace]
QED

Theorem fn_inst_ids_distinct_ir_ids:
  fn_inst_ids_distinct f <=> ALL_DISTINCT (fn_ir_inst_ids f)
Proof
  simp[fn_inst_ids_distinct_def, fn_ir_inst_ids_def,
       GSYM block_ir_inst_ids_def, ETA_THM]
QED

Theorem distinct_ids_MAP_replace:
  !fns. ALL_DISTINCT (MAP (\f. f.fn_name) fns) /\
    ALL_DISTINCT (FLAT (MAP fn_ir_inst_ids fns)) /\
    ALL_DISTINCT (fn_ir_inst_ids g) /\
    (!h id. MEM h fns /\ h.fn_name <> name /\
       MEM id (fn_ir_inst_ids g) ==> ~MEM id (fn_ir_inst_ids h)) ==>
    ALL_DISTINCT (FLAT (MAP fn_ir_inst_ids
      (MAP (\f. if f.fn_name = name then g else f) fns)))
Proof
  Induct >> simp[] >> rpt strip_tac >>
  gvs[ALL_DISTINCT_APPEND] >>
  Cases_on `h.fn_name = name` >> gvs[] >>
  simp[ALL_DISTINCT_APPEND, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >> gvs[] >>
  IF_CASES_TAC >> gvs[] >>
  metis_tac[MEM_MAP, MEM_FLAT]
QED

Theorem ctx_inst_ids_distinct_MAP_replace:
  ctx_wf ctx /\ ctx_inst_ids_distinct ctx /\ ALL_DISTINCT (fn_ir_inst_ids g) /\
  (!h id. MEM h ctx.ctx_functions /\ h.fn_name <> name /\
     MEM id (fn_ir_inst_ids g) ==> ~MEM id (fn_ir_inst_ids h)) ==>
  ctx_inst_ids_distinct (ctx with ctx_functions :=
    MAP (\f. if f.fn_name = name then g else f) ctx.ctx_functions)
Proof
  simp[ctx_inst_ids_distinct_def, GSYM block_ir_inst_ids_def, GSYM fn_ir_inst_ids_def, ETA_THM] >>
  strip_tac >> irule distinct_ids_MAP_replace >>
  fs[ctx_wf_def, ctx_distinct_fn_names_def, ctx_fn_names_def]
QED
