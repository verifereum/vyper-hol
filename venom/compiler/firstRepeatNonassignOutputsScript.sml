Theory firstRepeatNonassignOutputs
Ancestors
  firstRepeatPhi venomFnInstsProofs venomInst list

Theorem fn_nonassign_outputs_single_def_filter:
  fn_nonassign_outputs_single_def func <=>
  !inst v. MEM inst (fn_insts func) /\ inst.inst_opcode <> ASSIGN /\
    MEM v inst.inst_outputs ==>
    FILTER (\i. MEM v i.inst_outputs) (fn_insts func) = [inst]
Proof
  simp[fn_nonassign_outputs_single_def_def] >> eq_tac >> rpt strip_tac
  >- (`?bb. MEM bb func.fn_blocks /\ MEM inst bb.bb_instructions` by
        metis_tac[fn_insts_def, mem_fn_insts_blocks_rev] >>
      `LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts func)) <= 1` by
        metis_tac[] >>
      qabbrev_tac `writers = FILTER (\i. MEM v i.inst_outputs) (fn_insts func)` >>
      `MEM inst writers` by simp[Abbr `writers`, MEM_FILTER] >>
      `LENGTH writers <> 0` by (Cases_on `writers` >> fs[]) >>
      `LENGTH writers = 1` by decide_tac >>
      gvs[LENGTH_EQ_1]) >>
  `MEM inst (fn_insts func)` by
    metis_tac[MEM_fn_insts] >>
  `FILTER (\i. MEM v i.inst_outputs) (fn_insts func) = [inst]` by metis_tac[] >>
  simp[]
QED
