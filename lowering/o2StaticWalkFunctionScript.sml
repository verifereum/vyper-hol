Theory o2StaticWalkFunction
Ancestors
  o2StaticWalkBudget o2StaticWalkConcretize
  venomFnScheduleRunnerProps venomFnScheduleRunner venomPassDispatcher
  venomInst finite_map list arithmetic

Overload unplaced[local] =
  ``\fn. fn.fn_eom = NONE /\ fn.fn_forced_alloc_positions = FEMPTY /\
    fn.fn_mems_used = [] /\ EVERY
      (\i. i.inst_opcode = ALLOCA ==> ?sz. i.inst_operands = [Lit sz]) (fn_insts fn)``

Overload replace_fn[local] =
  ``\ctx fn. ctx with ctx_functions :=
    MAP (\g. if g.fn_name = fn.fn_name then fn else g) ctx.ctx_functions``

Overload layout_eq[local] =
  ``\before after. after.fn_eom = before.fn_eom /\ after.fn_mems_used = before.fn_mems_used``

Triviality replace_static_charge_le:
  !fns. o2_fn_static_charge fn' <= o2_fn_static_charge fn /\ fn'.fn_name = fn.fn_name /\
    FILTER (\g. g.fn_name = fn.fn_name) fns = [fn] ==>
  SUM (MAP o2_fn_static_charge (FILTER (\g. MEM g.fn_name pending)
    (MAP (\g. if g.fn_name = fn'.fn_name then fn' else g) fns))) <=
  SUM (MAP o2_fn_static_charge (FILTER (\g. MEM g.fn_name pending) fns))
Proof
  Induct >> simp[] >> rpt strip_tac >>
  Cases_on `h.fn_name = fn.fn_name` >> gvs[]
  >- (`MAP (\g. if g.fn_name = fn.fn_name then fn' else g) fns = fns` by
        (CONV_TAC (RAND_CONV (REWR_CONV (GSYM (CONJUNCT1 MAP_ID)))) >>
         simp[MAP_EQ_f] >> fs[FILTER_EQ_NIL, EVERY_MEM] >> metis_tac[]) >>
      Cases_on `MEM fn.fn_name pending` >> simp[]) >>
  Cases_on `MEM h.fn_name pending` >> fs[] >> res_tac >> fs[]
QED

Triviality replace_unpending_functions:
  !fns. ~MEM fn.fn_name pending ==>
  FILTER (\g. MEM g.fn_name pending)
    (MAP (\g. if g.fn_name = fn.fn_name then fn else g) fns) =
  FILTER (\g. MEM g.fn_name pending) fns
Proof
  Induct >> simp[] >> rpt strip_tac >>
  Cases_on `h.fn_name = fn.fn_name` >> gvs[]
QED

Triviality static_walk_budget_replace_pending:
  o2_static_walk_budget C pending reserved spent charge /\
  lookup_unique_function fn.fn_name C.ctx_functions = SOME fn /\
  fn'.fn_name = fn.fn_name /\ MEM fn.fn_name pending /\
  unplaced fn' /\ o2_fn_static_charge fn' <= o2_fn_static_charge fn ==>
  o2_static_walk_budget (replace_fn C fn') pending reserved spent charge
Proof
  strip_tac >> drule lookup_unique_function_FILTER >> strip_tac >>
  drule_all replace_static_charge_le >> disch_then (qspec_then `pending` assume_tac) >>
  gvs[o2_static_walk_budget_def] >>
  fs[EVERY_MAP, EVERY_MEM] >> qx_gen_tac `g` >> strip_tac >>
  Cases_on `g.fn_name = fn.fn_name` >> gvs[] >> res_tac
QED

Triviality static_walk_budget_replace_done:
  o2_static_walk_budget C pending reserved spent charge /\
  lookup_unique_function fn.fn_name C.ctx_functions = SOME fn /\
  fn'.fn_name = fn.fn_name /\ ~MEM fn.fn_name pending /\ layout_eq fn fn' ==>
  o2_static_walk_budget (replace_fn C fn') pending reserved spent charge
Proof
  strip_tac >>
  `MEM fn C.ctx_functions` by metis_tac[lookup_unique_function_member] >>
  `~MEM fn'.fn_name pending` by simp[] >>
  `FILTER (\g. MEM g.fn_name pending)
     (MAP (\g. if g.fn_name = fn'.fn_name then fn' else g) C.ctx_functions) =
   FILTER (\g. MEM g.fn_name pending) C.ctx_functions` by
    metis_tac[replace_unpending_functions] >>
  gvs[o2_static_walk_budget_def] >>
  qpat_x_assum `FILTER _ (MAP _ _) = _` (fn th => ONCE_REWRITE_TAC[th]) >> simp[] >>
  fs[EVERY_MAP, EVERY_MEM] >> qx_gen_tac `g` >> strip_tac >>
  Cases_on `g.fn_name = fn.fn_name` >> gvs[] >> metis_tac[]
QED

Triviality replace_fn_same_name:
  fn'.fn_name = fn.fn_name ==>
  replace_fn (replace_fn C fn) fn' = replace_fn C fn'
Proof
  simp[MAP_MAP_o, combinTheory.o_DEF] >> strip_tac >>
  `!g. (if (if g.fn_name = fn.fn_name then fn else g).fn_name = fn.fn_name
        then fn' else if g.fn_name = fn.fn_name then fn else g) =
       (if g.fn_name = fn.fn_name then fn' else g)` suffices_by
    simp[MAP_EQ_f] >> gen_tac >> Cases_on `g.fn_name = fn.fn_name` >> simp[]
QED

Triviality lookup_same_replacement:
  lookup_unique_function fn'.fn_name C.ctx_functions = SOME fn /\
  fn'.fn_name = fn.fn_name ==>
  lookup_unique_function fn'.fn_name (replace_fn C fn').ctx_functions = SOME fn'
Proof
  strip_tac >>
  `replace_unique_function fn'.fn_name fn' C.ctx_functions =
   SOME (replace_fn C fn').ctx_functions` by
    fs[lookup_unique_function_def, replace_unique_function_def, AllCaseEqs()] >>
  drule replace_unique_function_exactly_one >> simp[lookup_unique_function_def]
QED

Theorem o2_static_walk_budget_finish_function:
  o2_static_walk_budget C (fn.fn_name::pending) reserved spent charge /\
  lookup_unique_function fn.fn_name C.ctx_functions = SOME fn /\
  ~MEM fn.fn_name pending /\
  mid.fn_name = fn.fn_name /\ unplaced mid /\
  o2_fn_static_charge mid <= o2_fn_static_charge fn /\
  concretize_function_fuel_in_context fuel (replace_fn C mid)
    C.ctx_global_reserved mid = SOME laid_out /\ laid_out.fn_name = fn.fn_name /\
  final.fn_name = fn.fn_name /\ layout_eq laid_out final ==>
  o2_static_walk_budget (replace_fn C final) pending reserved
    (spent + o2_fn_static_charge mid) charge
Proof
  strip_tac >>
  `o2_static_walk_budget (replace_fn C mid) (mid.fn_name::pending)
     reserved spent charge` by
    (irule static_walk_budget_replace_pending >> fs[] >> qexists_tac `fn` >> simp[]) >>
  `lookup_unique_function mid.fn_name (replace_fn C mid).ctx_functions = SOME mid` by
    metis_tac[lookup_same_replacement] >>
  `o2_static_walk_budget (replace_fn (replace_fn C mid) laid_out) pending reserved
     (spent + o2_fn_static_charge mid) charge` by
    (mp_tac (Q.INST [`C` |-> `replace_fn C mid`, `fn` |-> `mid`,
                    `out` |-> `laid_out`] o2_static_walk_budget_concretize) >>
     simp[] >> gvs[]) >>
  `replace_fn (replace_fn C mid) laid_out = replace_fn C laid_out` by
    (irule replace_fn_same_name >> simp[]) >>
  `o2_static_walk_budget (replace_fn C laid_out) pending reserved
     (spent + o2_fn_static_charge mid) charge` by metis_tac[] >>
  `lookup_unique_function laid_out.fn_name (replace_fn C laid_out).ctx_functions =
     SOME laid_out` by metis_tac[lookup_same_replacement] >>
  `o2_static_walk_budget (replace_fn (replace_fn C laid_out) final)
     pending reserved (spent + o2_fn_static_charge mid) charge` by
    (irule static_walk_budget_replace_done >> fs[] >> qexists_tac `laid_out` >> gvs[]) >>
  `replace_fn (replace_fn C laid_out) final = replace_fn C final` by
    (irule replace_fn_same_name >> simp[]) >>
  metis_tac[]
QED
