Theory o2PtrRowBase
Ancestors
  o2PtrRow o1PassContract ptrDiscipline fmpRestoreCheck memLocDefs
  pointerConfinedDefs venomInst venomWf list pred_set words

Definition ptr_defs_ok_def:
  ptr_defs_ok P fn <=>
    !inst v.
      MEM inst (fn_insts fn) /\ MEM v inst.inst_outputs /\
      v IN fn_pv P fn /\ v IN fn_obs fn ==>
      inst.inst_opcode = ALLOCA \/
      ((inst.inst_opcode = DALLOCA \/
        (inst.inst_opcode = PARAM /\
         ?idx. inst.inst_operands = [Lit idx] /\ w2n idx IN P fn.fn_name)) /\
       v NOTIN alloca_roots fn) \/
      (is_pointer_preserving_op inst.inst_opcode /\
       ?u. MEM (Var u) inst.inst_operands /\ u IN fn_pv P fn)
End

Definition no_ptr_eq_def:
  no_ptr_eq P fn <=>
    !inst u w. MEM inst (fn_insts fn) /\ inst.inst_opcode = EQ /\
               inst.inst_operands = [Var u; Var w] ==>
               ~(u IN fn_pv P fn /\ w IN fn_pv P fn)
End

Definition pv_obs_agree_def:
  pv_obs_agree P fn fn' <=>
    !v. v IN fn_obs fn' ==> (v IN fn_pv P fn' <=> v IN fn_pv P fn)
End

Theorem fn_ptr_ok_ptr_defs_ok:
  fn_ptr_ok P fn ==> ptr_defs_ok P fn
Proof
  simp[fn_ptr_ok_def, ptr_defs_ok_def]
QED

Theorem ptr_addr_only_single:
  FILTER ($= (Var v)) inst.inst_operands = [Var v] /\
  (mem_write_ops inst = SOME ops \/ mem_read_ops inst = SOME ops) /\
  ops.iao_ofst = Var v ==>
  ptr_addr_only v inst
Proof
  rw[ptr_addr_only_def] >> metis_tac[]
QED

Theorem ptr_use_ok_o2[local]:
  ptr_use_ok P pv inst /\
  ~(inst.inst_opcode = EQ /\
    ?u w. inst.inst_operands = [Var u; Var w] /\ u IN pv /\ w IN pv) ==>
  ptr_use_o2_ok P pv inst
Proof
  rewrite_tac[ptr_use_ok_def, ptr_use_o2_ok_def] >> rpt strip_tac
  >- metis_tac[] >>
  `FILTER ($= (Var v)) inst.inst_operands = [Var v] /\
   ?ops. (mem_write_ops inst = SOME ops \/ mem_read_ops inst = SOME ops) /\
         ops.iao_ofst = Var v`
    by (first_x_assum irule >> metis_tac[]) >>
  metis_tac[ptr_addr_only_single]
QED

Theorem fn_ptr_ok_o2:
  fn_ptr_ok P fn /\ no_ptr_eq P fn /\ pre_fmp_syntax_ok fn ==> o2_ptr_ok P fn
Proof
  simp[fn_ptr_ok_def, o2_ptr_ok_def] >> strip_tac >>
  reverse conj_tac >- metis_tac[] >>
  rpt gen_tac >> strip_tac >> conj_tac
  >- (qpat_x_assum `pre_fmp_syntax_ok fn` mp_tac >>
      simp[pre_fmp_syntax_ok_def, EVERY_MEM] >>
      disch_then drule >> simp[pre_fmp_opcode_def] >>
      rpt strip_tac >> gvs[]) >>
  qpat_x_assum `!inst. MEM inst (fn_insts fn) ==> _ \/ _` drule >>
  strip_tac >> simp[] >>
  conj_tac >- metis_tac[] >>
  irule ptr_use_ok_o2 >> gvs[no_ptr_eq_def] >> metis_tac[]
QED

Theorem src_inv_o2_entry:
  o1_src_inv D C vs /\
  EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn) /\
              no_ptr_eq P fn /\ no_ptr_eq P (reachable_fn fn) /\
              pre_fmp_syntax_ok (reachable_fn fn)) C.ctx_functions ==>
  src_inv_of F o2_ptr_ok D C vs /\
  EVERY (\fn. o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn) /\
              ptr_defs_ok P fn /\ ptr_defs_ok P (reachable_fn fn))
    C.ctx_functions
Proof
  strip_tac >> reverse conj_tac
  >- (`fmp_free_ctx C` by fs[o1_src_inv_of_fn_ptr_ok, src_inv_of_def] >>
      gvs[EVERY_MEM, fmp_free_ctx_def] >>
      metis_tac[fn_ptr_ok_o2, fn_ptr_ok_ptr_defs_ok]) >>
  rpt (qpat_x_assum `_` mp_tac) >>
  rw[o1_src_inv_of_fn_ptr_ok, src_inv_of_def, ptr_discipline_of_run_ok] >>
  qexists_tac `lo` >> simp[] >> qexists_tac `P` >>
  gvs[EVERY_MEM, fmp_free_ctx_def] >> metis_tac[fn_ptr_ok_o2]
QED

Theorem src_inv_of_o2_defs:
  src_inv_of retaint o2_ptr_ok D C vs /\
  (!P. EVERY (\fn. o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn))
         C.ctx_functions ==>
       EVERY (\fn. ptr_defs_ok P fn /\ ptr_defs_ok P (reachable_fn fn))
         C.ctx_functions) ==>
  src_inv_of retaint (\P fn. o2_ptr_ok P fn /\ ptr_defs_ok P fn) D C vs
Proof
  rw[src_inv_of_def, ptr_discipline_of_run_ok] >>
  first_x_assum drule >> gvs[EVERY_MEM] >> metis_tac[]
QED

Theorem mem_write_address_map:
  inst_wf inst ==>
  OPTION_MAP (\ops. ops.iao_ofst)
    (mem_write_ops (inst with inst_operands := MAP f inst.inst_operands)) =
  OPTION_MAP (\ops. f ops.iao_ofst) (mem_write_ops inst)
Proof
  Cases_on `inst.inst_opcode` >> simp[mem_write_ops_def] >>
  rw[inst_wf_def, LENGTH_EQ_NUM_compute] >> gvs[]
QED

Theorem mem_read_address_map:
  inst_wf inst ==>
  OPTION_MAP (\ops. ops.iao_ofst)
    (mem_read_ops (inst with inst_operands := MAP f inst.inst_operands)) =
  OPTION_MAP (\ops. f ops.iao_ofst) (mem_read_ops inst)
Proof
  Cases_on `inst.inst_opcode` >> simp[mem_read_ops_def] >>
  rw[inst_wf_def, LENGTH_EQ_NUM_compute] >> gvs[GSYM MAP_REVERSE] >>
  simp[REVERSE_APPEND] >> Cases_on `REVERSE l1` >> simp[]
QED
