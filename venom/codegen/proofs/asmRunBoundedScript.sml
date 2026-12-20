(*
 * A resource-bounded assembly run, for the sufficient-gas theorem S7g
 * (codegen_gas_sufficient): the run ends within a number of steps, and
 * every step passes the memory-range and creation-size checks.
 *
 * TOP-LEVEL:
 *   asm_mem_ranges   - the memory ranges an instruction touches
 *   asm_inst_gas_ok  - an instruction's gas is bounded by its memory bound
 *   asm_run_bounded  - the run's step and memory bound
 *)

Theory asmRunBounded
Ancestors
  asmSem asmWf vfmConstants words list stackOpSim

(* The memory ranges (offset, size) an assembly instruction reads or
   writes, from its operands on the stack (top first, as the EVM pops
   them).  Instructions that touch no memory have none. *)
Definition asm_mem_ranges_def:
  (asm_mem_ranges (AsmOp name) (stk:bytes32 list) =
     if MEM name ["MLOAD"; "MSTORE"] then
       (case stk of off :: _ => [(w2n off, 32)] | _ => [])
     else if name = "MSTORE8" then
       (case stk of off :: _ => [(w2n off, 1)] | _ => [])
     else if MEM name ["SHA3"; "RETURN"; "REVERT";
                       "LOG0"; "LOG1"; "LOG2"; "LOG3"; "LOG4"] then
       (case stk of off :: sz :: _ => [(w2n off, w2n sz)] | _ => [])
     else if MEM name ["CALLDATACOPY"; "CODECOPY"; "RETURNDATACOPY"] then
       (case stk of dst :: _ :: sz :: _ => [(w2n dst, w2n sz)] | _ => [])
     else if name = "EXTCODECOPY" then
       (case stk of _ :: dst :: _ :: sz :: _ => [(w2n dst, w2n sz)]
                  | _ => [])
     else if name = "MCOPY" then
       (case stk of dst :: src :: sz :: _ =>
                      [(w2n dst, w2n sz); (w2n src, w2n sz)]
                  | _ => [])
     else if name = "CALL" then
       (case stk of _ :: _ :: _ :: ao :: az :: ro :: rs :: _ =>
                      [(w2n ao, w2n az); (w2n ro, w2n rs)]
                  | _ => [])
     else if MEM name ["STATICCALL"; "DELEGATECALL"] then
       (case stk of _ :: _ :: ao :: az :: ro :: rs :: _ =>
                      [(w2n ao, w2n az); (w2n ro, w2n rs)]
                  | _ => [])
     else if MEM name ["CREATE"; "CREATE2"] then
       (case stk of _ :: off :: sz :: _ => [(w2n off, w2n sz)] | _ => [])
     else []) /\
  (asm_mem_ranges _ stk = [])
End

(* The instruction's gas is bounded given its memory bound H: it touches
   memory only below H, and a CREATE or CREATE2 has an initcode within the
   EIP-3860 limit (the EVM fails a longer one with OutOfGas at any gas). *)
Definition asm_inst_gas_ok_def:
  asm_inst_gas_ok H inst stk <=>
    ((inst = AsmOp "CREATE" \/ inst = AsmOp "CREATE2") ==>
     case stk of _ :: _ :: sz :: _ => w2n sz <= 2 * max_code_size | _ => F) /\
    EVERY (\(off,len). len = 0 \/ off + len <= H) (asm_mem_ranges inst stk)
End

(* The run from s ends within k steps, without an assembly error, and
   every step is asm_inst_gas_ok H. *)
Definition asm_run_bounded_def:
  (asm_run_bounded lo o2pc prog H 0 s = F) /\
  (asm_run_bounded lo o2pc prog H (SUC k) s <=>
     s.as_pc < LENGTH prog /\
     asm_inst_gas_ok H (EL s.as_pc prog) s.as_stack /\
     case asm_step lo o2pc (EL s.as_pc prog) s of
       AsmOK s1 => asm_run_bounded lo o2pc prog H k s1
     | AsmError _ => F
     | _ => T)
End

Theorem word_memory_range_bounds[local]:
  !(x:bytes32) (y:bytes32).
    w2n x + w2n y <= 2 * dimword (:256) /\
    w2n x + 32 <= 2 * dimword (:256) /\
    w2n x + 1 <= 2 * dimword (:256)
Proof
  rpt gen_tac >>
  mp_tac (Q.ISPEC `x:bytes32` w2n_lt) >>
  mp_tac (Q.ISPEC `y:bytes32` w2n_lt) >>
  CONV_TAC (DEPTH_CONV wordsLib.SIZES_CONV) >>
  simp[dimword_def] >> decide_tac
QED

Theorem asm_mem_ranges_bounded:
  EVERY (\(off,len). len = 0 \/ off + len <= 2 * dimword (:256))
    (asm_mem_ranges inst stk)
Proof
  Cases_on `inst` >> simp[asm_mem_ranges_def] >>
  rpt IF_CASES_TAC >> simp[] >>
  (* Split the first stack cell separately to keep each case tactic small.
     Normalize the bound in the rewrite to match simp's numeric form. *)
  CASE_TAC >> simp[SRULE [] (CONV_RULE (DEPTH_CONV wordsLib.SIZES_CONV)
    word_memory_range_bounds), arithmeticTheory.ADD_SYM] >>
  rpt (CASE_TAC >> simp[SRULE [] (CONV_RULE (DEPTH_CONV wordsLib.SIZES_CONV)
    word_memory_range_bounds), arithmeticTheory.ADD_SYM])
QED

Theorem asm_run_bounded_mono:
  !k l s.
    asm_run_bounded lo o2pc prog H k s /\ k <= l ==>
    asm_run_bounded lo o2pc prog H l s
Proof
  Induct_on `k` >- simp[asm_run_bounded_def] >>
  Cases_on `l` >- simp[] >>
  rpt gen_tac >> simp[Once asm_run_bounded_def] >>
  strip_tac >> simp[Once asm_run_bounded_def] >>
  Cases_on `asm_step lo o2pc (EL s.as_pc prog) s` >> gvs[] >>
  first_x_assum irule >> simp[]
QED

Triviality asm_run_bounded_weaken:
  (!i stk. asm_inst_gas_ok H i stk ==> asm_inst_gas_ok H' i stk) ==>
  !k s. asm_run_bounded lo o2pc prog H k s ==>
        asm_run_bounded lo o2pc prog H' k s
Proof
  strip_tac >> Induct >- simp[asm_run_bounded_def] >>
  simp[Once asm_run_bounded_def] >> rpt strip_tac >>
  simp[Once asm_run_bounded_def] >>
  Cases_on `asm_step lo o2pc (EL s.as_pc prog) s` >> gvs[] >>
  metis_tac[]
QED

Theorem asm_run_bounded_word_bound:
  asm_run_bounded lo o2pc prog H k s ==>
  asm_run_bounded lo o2pc prog (2 * dimword (:256)) k s
Proof
  strip_tac >> irule asm_run_bounded_weaken >>
  qexists_tac `H` >> simp[asm_inst_gas_ok_def, asm_mem_ranges_bounded] >>
  metis_tac[]
QED

Theorem asm_run_bounded_after_ok:
  !n k s t.
    asm_run_bounded lo o2pc prog H k s /\
    asm_steps lo o2pc prog n s = AsmOK t ==>
    n < k /\ asm_run_bounded lo o2pc prog H (k - n) t
Proof
  Induct >- (Cases >> simp[asm_steps_def, asm_run_bounded_def]) >>
  Cases >> simp[asm_run_bounded_def, Once asm_steps_def] >>
  rpt strip_tac >>
  Cases_on `asm_step lo o2pc (EL s.as_pc prog) s` >> gvs[] >>
  first_x_assum drule_all >> simp[]
QED

Theorem asm_run_bounded_prepend:
  !n s.
    asm_steps lo o2pc prog n s = AsmOK t /\
    (!j b. j < n /\ asm_steps lo o2pc prog j s = AsmOK b ==>
       asm_inst_gas_ok H (EL b.as_pc prog) b.as_stack) /\
    asm_run_bounded lo o2pc prog H k t ==>
    asm_run_bounded lo o2pc prog H (n + k) s
Proof
  Induct >- simp[asm_steps_def] >>
  rpt gen_tac >> strip_tac >>
  qpat_assum `!j b. _ ==> _` (qspecl_then [`0`,`s`] mp_tac) >>
  simp[asm_steps_def] >> strip_tac >>
  qpat_x_assum `asm_steps _ _ _ (SUC n) s = _` mp_tac >>
  simp[Once asm_steps_def] >>
  Cases_on `s.as_pc < LENGTH prog` >> simp[] >>
  Cases_on `asm_step lo o2pc (EL s.as_pc prog) s` >> simp[] >> strip_tac >>
  simp[arithmeticTheory.ADD_CLAUSES, Once asm_run_bounded_def] >>
  once_rewrite_tac[arithmeticTheory.ADD_COMM] >>
  first_x_assum irule >> simp[] >>
  rpt strip_tac >> qpat_assum `!j b. _ ==> _` (qspec_then `SUC j` irule) >>
  qexists_tac `j` >> simp[Once asm_steps_def]
QED

(* The CALL families expose the same two ranges, after their value slot. *)
Theorem asm_inst_gas_ok_call_ranges:
  asm_inst_gas_ok H (AsmOp name) stk /\
  (name = "CALL" \/ name = "STATICCALL" \/ name = "DELEGATECALL") /\
  6 + (if name = "CALL" then 1 else 0) <= LENGTH stk ==>
  (w2n (EL (3 + (if name = "CALL" then 1 else 0)) stk) = 0 \/
   w2n (EL (2 + (if name = "CALL" then 1 else 0)) stk) +
   w2n (EL (3 + (if name = "CALL" then 1 else 0)) stk) <= H) /\
  (w2n (EL (5 + (if name = "CALL" then 1 else 0)) stk) = 0 \/
   w2n (EL (4 + (if name = "CALL" then 1 else 0)) stk) +
   w2n (EL (5 + (if name = "CALL" then 1 else 0)) stk) <= H)
Proof
  strip_tac >>
  namedCases_on `stk` ["", "x0 xs0"] >> gvs[] >>
  namedCases_on `xs0` ["", "x1 xs1"] >> gvs[] >>
  namedCases_on `xs1` ["", "x2 xs2"] >> gvs[] >>
  namedCases_on `xs2` ["", "x3 xs3"] >> gvs[] >>
  namedCases_on `xs3` ["", "x4 xs4"] >> gvs[] >>
  namedCases_on `xs4` ["", "x5 xs5"] >> gvs[] >>
  Cases_on `name = "CALL"` >>
  gvs[asm_inst_gas_ok_def, asm_mem_ranges_def] >>
  namedCases_on `xs5` ["", "x6 xs6"] >>
  gvs[asm_inst_gas_ok_def, asm_mem_ranges_def]
QED

Theorem asm_run_bounded_step:
  asm_run_bounded lo o2pc prog H (SUC k) s ==>
  s.as_pc < LENGTH prog /\ ~is_data_inst (EL s.as_pc prog) /\
  asm_inst_gas_ok H (EL s.as_pc prog) s.as_stack /\
  (!e. asm_step lo o2pc (EL s.as_pc prog) s <> AsmError e) /\
  (!s1. asm_step lo o2pc (EL s.as_pc prog) s = AsmOK s1 ==>
        asm_run_bounded lo o2pc prog H k s1)
Proof
  simp[asm_run_bounded_def] >> strip_tac >> simp[is_data_inst_def] >>
  conj_tac
  >- (Cases_on `EL s.as_pc prog` >>
      gvs[is_data_inst_def, asm_step_def]) >>
  Cases_on `asm_step lo o2pc (EL s.as_pc prog) s` >> gvs[]
QED

(* Creation operands are the only dynamic part of the universal word-memory
   bound.  A prefix records them only at states actually visited. *)
Definition create_safe_def:
  create_safe inst (stk:bytes32 list) <=>
    ((inst = AsmOp "CREATE" \/ inst = AsmOp "CREATE2") ==>
     case stk of _ :: _ :: sz :: _ => w2n sz <= 2 * max_code_size | _ => F)
End

Definition create_safe_prefix_def:
  create_safe_prefix lo o2pc prog n s <=>
    !j t. j < n /\ asm_steps lo o2pc prog j s = AsmOK t ==>
      create_safe (EL t.as_pc prog) t.as_stack
End

Theorem create_safe_prefix_zero[simp]:
  create_safe_prefix lo o2pc prog 0 s
Proof
  simp[create_safe_prefix_def]
QED

Theorem create_safe_prefix_mono:
  create_safe_prefix lo o2pc prog n s /\ m <= n ==>
  create_safe_prefix lo o2pc prog m s
Proof
  rw[create_safe_prefix_def] >> first_x_assum irule >>
  goal_assum (drule_at Any) >> simp[]
QED

Theorem create_safe_prefix_suc:
  create_safe_prefix lo o2pc prog (SUC n) s <=>
  create_safe (EL s.as_pc prog) s.as_stack /\
  (s.as_pc < LENGTH prog ==>
   !t. asm_step lo o2pc (EL s.as_pc prog) s = AsmOK t ==>
       create_safe_prefix lo o2pc prog n t)
Proof
  simp[create_safe_prefix_def] >> eq_tac
  >- (strip_tac >> conj_tac
      >- (first_x_assum (qspec_then `0` mp_tac) >> simp[asm_steps_def]) >>
      rpt strip_tac >> first_x_assum (qspec_then `SUC j` mp_tac) >>
      simp[asm_steps_def]) >>
  strip_tac >> Cases_on `j` >> simp[asm_steps_def] >>
  rpt strip_tac >> gvs[AllCaseEqs()] >> metis_tac[]
QED

Theorem create_safe_prefix_compose:
  !m n s t.
    asm_steps lo o2pc prog m s = AsmOK t /\
    create_safe_prefix lo o2pc prog m s /\
    create_safe_prefix lo o2pc prog n t ==>
    create_safe_prefix lo o2pc prog (m + n) s
Proof
  Induct_on `m` >- simp[asm_steps_def] >>
  rpt gen_tac >> simp[Once asm_steps_def] >>
  strip_tac >> gvs[AllCaseEqs()] >>
  gvs[create_safe_prefix_suc, arithmeticTheory.ADD_CLAUSES] >>
  first_x_assum irule >> goal_assum (drule_at Any) >> simp[]
QED

Theorem create_safe_imp_gas_ok:
  create_safe inst stk ==>
  asm_inst_gas_ok (2 * dimword (:256)) inst stk
Proof
  simp[create_safe_def, asm_inst_gas_ok_def, asm_mem_ranges_bounded]
QED

Theorem asm_steps_ok_create_safe_prefix:
  !n s t. asm_steps lo o2pc prog n s = AsmOK t ==>
    create_safe_prefix lo o2pc prog n s
Proof
  Induct
  >- simp[] >>
  rpt gen_tac >> simp[Once asm_steps_def, AllCaseEqs()] >> strip_tac >>
  simp[create_safe_prefix_suc, create_safe_def] >> strip_tac >>
  qpat_x_assum `asm_step _ _ _ _ = AsmOK _` mp_tac >>
  gvs[asm_step_def, asm_step_op_def, asm_step_arith_def,
      asm_step_compare_def, asm_step_bitwise_def, asm_step_memory_def,
      asm_step_control_def, asm_step_extcall_def, asm_exec_create_def,
      asm_exec_create2_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[]
QED

Theorem create_safe_prefix_run_bounded:
  !n s R.
    create_safe_prefix lo o2pc prog n s /\
    asm_steps lo o2pc prog n s = R /\
    (?t. R = AsmHalt t \/ R = AsmRevert t \/ R = AsmFault t) ==>
    asm_run_bounded lo o2pc prog (2 * dimword (:256)) (SUC n) s
Proof
  Induct_on `n` >- simp[asm_steps_def] >>
  rpt gen_tac >> simp[Once asm_steps_def] >>
  strip_tac >> gvs[AllCaseEqs()] >>
  gvs[create_safe_prefix_suc] >>
  drule create_safe_imp_gas_ok >> strip_tac >> gvs[] >>
  simp[Once asm_run_bounded_def] >>
  first_x_assum irule >> goal_assum (drule_at Any) >> simp[]
QED

Theorem asm_inst_gas_ok_create_ranges:
  asm_inst_gas_ok H (AsmOp (if two then "CREATE2" else "CREATE")) stk ==>
  3 <= LENGTH stk /\ w2n (EL 2 stk) <= 2 * max_code_size /\
  (w2n (EL 2 stk) = 0 \/ w2n (EL 1 stk) + w2n (EL 2 stk) <= H)
Proof
  Cases_on `two` >>
  namedCases_on `stk` ["", "value tail"] >> simp[asm_inst_gas_ok_def] >>
  namedCases_on `tail` ["", "off tail2"] >> simp[asm_inst_gas_ok_def] >>
  namedCases_on `tail2` ["", "sz tail3"] >>
  simp[asm_inst_gas_ok_def, asm_mem_ranges_def]
QED

(* A straight-line footprint certifies every inspected instruction, including
   a faulting or reverting last step. *)
Theorem asm_block_create_safe_prefix:
  EVERY (\i. i <> AsmOp "JUMP" /\ i <> AsmOp "JUMPI" /\
             !stk. create_safe i stk) code /\
  asm_block_at prog s.as_pc code /\ n <= LENGTH code ==>
  create_safe_prefix lo o2pc prog n s
Proof
  strip_tac >> rw[create_safe_prefix_def] >>
  `t.as_pc = s.as_pc + j` by
    (irule asm_steps_pc_advance >> goal_assum (drule_at Any) >>
     qexists `code` >> simp[EVERY_MEM] >>
     gvs[EVERY_MEM] >> metis_tac[]) >>
  `EL t.as_pc prog = EL j code` by gvs[asm_block_at_def] >>
  gvs[EVERY_EL] >> metis_tac[]
QED
