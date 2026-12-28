(* Scratch: fmp_signature_syntax_wf reads only the call ABI, the parameter
   prefix and the shape of the return instructions. *)
Theory o2FmpSyntaxCongScratch
Ancestors
  callLayoutDefs fmpWfDefs list

Theorem lowered_return_layout_by_arity[local]:
  lowered_return_inst_layout_wf publishes n inst <=>
  inst.inst_opcode = RET /\
  LENGTH inst.inst_operands = n + (if publishes then 2 else 1)
Proof
  eq_tac
  >- (strip_tac >> drule lowered_return_inst_layout_wf_length >>
      fs[lowered_return_inst_layout_wf_def]) >>
  strip_tac >>
  `n <= LENGTH inst.inst_operands` by (Cases_on `publishes` >> fs[]) >>
  `inst.inst_operands <> []` by (Cases_on `publishes` >> fs[NOT_NIL_EQ_LENGTH_NOT_0]) >>
  `LAST inst.inst_operands = EL (PRE (LENGTH inst.inst_operands)) inst.inst_operands` by
    (irule LAST_EL >> simp[]) >>
  simp[lowered_return_inst_layout_wf_def, LENGTH_TAKE_EQ] >>
  Cases_on `publishes` >> gvs[LIST_EQ_REWRITE] >>
  rpt strip_tac
  >- (rename1 `EL j (DROP n inst.inst_operands) = _` >>
      `j = 0 \/ j = 1` by decide_tac >>
      gvs[EL_DROP, arithmeticTheory.PRE_SUB1]) >>
  gvs[HD_DROP, arithmeticTheory.PRE_SUB1]
QED

Theorem return_readings_agree[local]:
  MAP (\i. (i.inst_opcode, LENGTH i.inst_operands)) xs =
  MAP (\i. (i.inst_opcode, LENGTH i.inst_operands)) ys ==>
  MAP (fmp_current_return_user_arity sig) xs = MAP (fmp_current_return_user_arity sig) ys /\
  (EVERY (lowered_return_inst_layout_wf publishes n) xs <=>
   EVERY (lowered_return_inst_layout_wf publishes n) ys)
Proof
  qid_spec_tac `ys` >> Induct_on `xs` >> Cases_on `ys` >>
  simp[fmp_current_return_user_arity_def, lowered_return_layout_by_arity] >>
  metis_tac[]
QED

Theorem unique_return_arity_readings[local]:
  fmp_unique_return_arity sig fn =
    case MAP (fmp_current_return_user_arity sig) (fn_return_insts fn) of
      SOME n :: rest => if EVERY (\a. a = SOME n) rest then SOME n else NONE
    | _ => NONE
Proof
  Cases_on `fn_return_insts fn` >>
  simp[fmp_unique_return_arity_def, EVERY_MAP] >>
  Cases_on `fmp_current_return_user_arity sig h` >> simp[EVERY_MAP]
QED

Theorem fmp_signature_syntax_wf_cong:
  !sig f g.
    f.fn_call_abi = g.fn_call_abi /\
    (canonical_param_prefix f <=> canonical_param_prefix g) /\
    (IS_SOME (fn_hidden_fmp_param f) <=> IS_SOME (fn_hidden_fmp_param g)) /\
    (fn_user_param_insts f = [] <=> fn_user_param_insts g = []) /\
    MAP (\i. (i.inst_opcode, LENGTH i.inst_operands)) (fn_return_insts f) =
    MAP (\i. (i.inst_opcode, LENGTH i.inst_operands)) (fn_return_insts g) ==>
    (fmp_signature_syntax_wf sig f <=> fmp_signature_syntax_wf sig g)
Proof
  rpt gen_tac >> strip_tac >>
  `fmp_unique_return_arity sig f = fmp_unique_return_arity sig g` by
    (rewrite_tac[unique_return_arity_readings] >> metis_tac[return_readings_agree]) >>
  `!n. EVERY (lowered_return_inst_layout_wf sig.fms_publishes n) (fn_return_insts f) <=>
       EVERY (lowered_return_inst_layout_wf sig.fms_publishes n) (fn_return_insts g)` by
    (gen_tac >> drule return_readings_agree >> simp[]) >>
  `fn_memory_return_buffer_param f <> NONE <=> fn_memory_return_buffer_param g <> NONE` by
    (Cases_on `fn_user_param_insts f` >> Cases_on `fn_user_param_insts g` >>
     gvs[fn_memory_return_buffer_param_def]) >>
  Cases_on `fn_return_insts f` >> Cases_on `fn_return_insts g` >>
  gvs[fmp_signature_syntax_wf_def, fmp_return_abi_matches_def,
      fmp_lowered_return_layout_wf_def, fmp_expected_user_return_arity_def] >>
  Cases_on `g.fn_call_abi.ica_user_return_count` >>
  Cases_on `fmp_unique_return_arity sig g` >> gvs[]
QED
