Theory o2StaticWalkDload
Ancestors
  o2StaticWalkBudget lowerDloadDefs venomInst venomLayout vyperCompiler
  list arithmetic words

Overload static_bytes[local] =
  ``\insts. SUM (MAP alloca_size (FILTER (\i. i.inst_opcode = ALLOCA) insts)) +
           32 * LENGTH (FILTER (\i. i.inst_opcode = DLOAD) insts)``

Overload literal_allocas[local] =
  ``EVERY (\i. i.inst_opcode = ALLOCA ==> ?sz. i.inst_operands = [Lit sz])``

Triviality lower_dload_inst_static_bytes:
  lower_dload_inst_supply s i = (is,s') ==>
  static_bytes is = static_bytes [i] /\
  (literal_allocas [i] ==> literal_allocas is)
Proof
  `32 < dimword (:256)` by simp[dimword_def, dimindex_256] >>
  simp[lower_dload_inst_supply_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[alloca_size_def]
QED

Triviality lower_dload_insts_static_bytes:
  !insts s output s'. lower_dload_insts_supply s insts = (output,s') ==>
  static_bytes output = static_bytes insts /\
  (literal_allocas insts ==> literal_allocas output)
Proof
  Induct >> simp[lower_dload_insts_supply_def] >> rpt gen_tac >>
  Cases_on `lower_dload_inst_supply s h` >>
  rename1 `lower_dload_inst_supply s h = (head,s1)` >>
  Cases_on `lower_dload_insts_supply s1 insts` >>
  strip_tac >> gvs[] >> drule lower_dload_inst_static_bytes >>
  first_x_assum drule >>
  simp[rich_listTheory.FILTER_APPEND, MAP_APPEND, SUM_APPEND, EVERY_APPEND,
       LEFT_ADD_DISTRIB] >>
  rpt strip_tac >> gvs[] >>
  Cases_on `h.inst_opcode = DLOAD` >> Cases_on `h.inst_opcode = ALLOCA` >>
  gvs[MULT_CLAUSES] >> decide_tac
QED

Triviality lower_dload_blocks_static_bytes:
  !bbs s out s'. lower_dload_blocks_supply s bbs = (out,s') ==>
  static_bytes (fn_insts_blocks out) = static_bytes (fn_insts_blocks bbs) /\
  (literal_allocas (fn_insts_blocks bbs) ==> literal_allocas (fn_insts_blocks out))
Proof
  Induct >> simp[lower_dload_blocks_supply_def, fn_insts_blocks_def] >>
  rpt gen_tac >>
  Cases_on `lower_dload_insts_supply s h.bb_instructions` >>
  rename1 `lower_dload_insts_supply s h.bb_instructions = (is,s1)` >>
  Cases_on `lower_dload_blocks_supply s1 bbs` >>
  strip_tac >> gvs[lower_dload_block_supply_def] >>
  drule lower_dload_insts_static_bytes >> first_x_assum drule >>
  simp[fn_insts_blocks_def, EVERY_APPEND, rich_listTheory.FILTER_APPEND,
       MAP_APPEND, SUM_APPEND, LEFT_ADD_DISTRIB] >> decide_tac
QED

Theorem o2_static_charge_lower_dload:
  lower_dload_function_supply s fn = (out,s') ==>
  o2_fn_static_charge out = o2_fn_static_charge fn /\
  out.fn_mems_used = fn.fn_mems_used /\
  out.fn_forced_alloc_positions = fn.fn_forced_alloc_positions /\
  (fn.fn_eom = NONE ==> out.fn_eom = NONE) /\
  (literal_allocas (fn_insts fn) ==> literal_allocas (fn_insts out))
Proof
  Cases_on `lower_dload_blocks_supply s fn.fn_blocks` >>
  simp[lower_dload_function_supply_def] >> strip_tac >> gvs[] >>
  drule lower_dload_blocks_static_bytes >>
  simp[o2_fn_static_charge_def, fn_insts_def] >> rw[]
QED
