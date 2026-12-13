(* Captured memory Values through an index fragment. *)
Theory exprSimSubscriptArrayLiveMemoryValue
Ancestors
  exprSimSubscriptArrayFrame exprSimSubscriptArraySuffix exprSimSubscriptArrayFramed
  exprSimSubscriptArrayLiveMemory exprSimSubscriptArrayEndpoint
  exprSimProps exprSimWordArgs exprSimHypsDefs exprLoweringProps vyperValue loweringPosts vyperState valueEncodingProofs
  valueEncoding valueEncodingDefs exprBopSimProps freshWrites

Theorem value_memory_bytes_frame:
  vv_at cenv cx ty sa sb es (Value v) (LocatedValue ty p) s /\
  p.ptr_location = LocMemory /\
  evaluate_type (get_tenv cx) ty = SOME tv /\
  eval_operand p.ptr_operand s = SOME w /\
  expr_sim_inv cenv cx env es /\
  (ee.scopes = es.scopes \/ dynarray_free tv) /\
  wb_frame cenv es ee sb s s' ==>
  mem_bytes_at (w2n w) (val_footprint tv v) s'.vs_memory =
    mem_bytes_at (w2n w) (val_footprint tv v) s.vs_memory
Proof
  strip_tac >>
  qpat_x_assum `vv_at _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[vv_at_def, read_result_def, return_def] >> strip_tac >> gvs[]
  >- (gvs[wb_frame_def] >>
      `mem_bytes_at b sz s'.vs_memory = mem_bytes_at b sz s.vs_memory` by
        (first_x_assum irule >> simp[] >> metis_tac[]) >>
      drule mem_bytes_at_agree_window >> simp[])
  >- (gvs[wb_frame_def] >>
      `mem_bytes_at b sz s'.vs_memory = mem_bytes_at b sz s.vs_memory` by
        (fs[locals_kept_def] >> metis_tac[]) >>
      drule mem_bytes_at_agree_window >> simp[])
  >- simp[mem_bytes_at_def]
  >- (gvs[wb_frame_def] >>
      `mem_bytes_at b sz s'.vs_memory = mem_bytes_at b sz s.vs_memory` by
        (first_x_assum irule >> simp[] >> metis_tac[]) >>
      drule mem_bytes_at_agree_window >> simp[])
  >- (gvs[wb_frame_def] >> drule_all locals_kept_dynarray_free_value >> simp[]) >>
  simp[mem_bytes_at_def]
QED

Theorem value_memory_holds_frame:
  vv_holds cenv cx ty (Value v) (LocatedValue ty p) es s /\
  vv_at cenv cx ty sa sb es (Value v) (LocatedValue ty p) s /\
  p.ptr_location = LocMemory /\ ~is_word_type ty /\
  (!tv. evaluate_type (get_tenv cx) ty = SOME tv ==>
        ee.scopes = es.scopes \/ dynarray_free tv) /\
  (!w. eval_operand p.ptr_operand s = SOME w ==> eval_operand p.ptr_operand s' = SOME w) /\
  expr_sim_inv cenv cx env es /\ wb_frame cenv es ee sb s s' ==>
  vv_holds cenv cx ty (Value v) (LocatedValue ty p) ee s'
Proof
  strip_tac >>
  qpat_x_assum `vv_holds _ _ _ _ _ _ _` mp_tac >>
  simp[vv_holds_def, read_result_def, return_def] >> strip_tac >>
  qexists_tac `w` >> simp[] >> rpt strip_tac >>
  `mem_bytes_at (w2n w) (val_footprint tvt v) s'.vs_memory =
   mem_bytes_at (w2n w) (val_footprint tvt v) s.vs_memory` by
    (irule value_memory_bytes_frame >> simp[] >>
     goal_assum (drule_at Any) >> metis_tac[]) >>
  irule val_in_memory_footprint_agree >> simp[] >>
  conj_tac >- fs[vv_at_def, read_result_def, return_def] >>
  qexists_tac `s.vs_memory` >> simp[]
QED

Theorem memory_array_value_element_at:
  vv_at cenv cx (ArrayT et bd) sa sb ee (Value (ArrayV av)) (LocatedValue ann p) q /\
  p.ptr_location = LocMemory /\ eval_operand p.ptr_operand q = SOME w /\
  evaluate_type (get_tenv cx) (ArrayT et bd) = SOME (ArrayTV etv bd) /\
  evaluate_type (get_tenv cx) et = SOME etv /\
  val_wf (ArrayTV etv bd) (ArrayV av) /\ val_wf etv v /\
  array_index (ArrayTV etv bd) av i = SOME v /\
  j = (case bd of Fixed _ => 0 | Dynamic _ => 32) + Num i * type_memory_size etv /\
  eval_operand dst q = SOME dw /\ w2n dw = w2n w + j ==>
  vv_at cenv cx et sa sb ee (Value v) (LocatedValue et (mk_ptr dst LocMemory)) q
Proof
  strip_tac >>
  `sub_layout (ArrayTV etv bd) (ArrayV av) 0 (ArrayTV etv bd) (ArrayV av)` by
    simp[sub_layout_def] >>
  drule_all sub_layout_array_element >> strip_tac >>
  `j + val_footprint etv v <= val_footprint (ArrayTV etv bd) (ArrayV av)` by
    (drule val_footprint_le >> fs[sub_layout_def, val_footprint_def] >> decide_tac) >>
  drule_all array_element_step_offset >> strip_tac >>
  qpat_x_assum `vv_at _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[vv_at_def, read_result_def, return_def, contextTheory.mk_ptr_def] >>
  strip_tac >> gvs[]
  >- (disj1_tac >> qexistsl_tac [`aid`,`b`,`sz`] >> simp[] >> metis_tac[]) >>
  disj2_tac >> disj1_tac >> qexistsl_tac [`n`,`b`,`sz`] >> simp[local_place_at_def] >>
  `j + w2n w - b = (w2n w - b) + j` by decide_tac >>
  simp[] >> drule_all local_val_at_array_element >> simp[]
QED

Theorem memory_value_array_element_post:
  vv_post H ctx func cenv cx (Subscript (ArrayT et bd) obj idx) es sa sb s0 ee
    (Value (ArrayV av)) (LocatedValue (ArrayT et bd) p) q /\
  p.ptr_location = LocMemory /\ eval_operand p.ptr_operand q = SOME w /\
  evaluate_type (get_tenv cx) (ArrayT et bd) = SOME (ArrayTV etv bd) /\
  evaluate_type (get_tenv cx) et = SOME etv /\
  val_wf (ArrayTV etv bd) (ArrayV av) /\ val_wf etv v /\ value_has_type etv v /\
  array_index (ArrayTV etv bd) av i = SOME v /\
  j = (case bd of Fixed _ => 0 | Dynamic _ => 32) + Num i * type_memory_size etv /\
  eval_operand dst q = SOME (w + n2w j) /\ w2n (w + n2w j) = w2n w + j ==>
  vv_post H ctx func cenv cx (Subscript et obj idx) es sa sb s0 ee (Value v)
    (LocatedValue et (mk_ptr dst LocMemory)) q
Proof
  strip_tac >>
  `vv_holds cenv cx (ArrayT et bd) (Value (ArrayV av)) (LocatedValue (ArrayT et bd) p) ee q /\
   vv_at cenv cx (ArrayT et bd) sa sb ee (Value (ArrayV av)) (LocatedValue (ArrayT et bd) p) q` by
    fs[vv_post_def, vyperASTTheory.expr_type_def] >>
  `read_result cx (Value (ArrayV av)) ee = (INL (ArrayV av),ee) /\
   read_result cx (Value v) ee = (INL v,ee)` by simp[read_result_def, return_def] >>
  `vv_holds cenv cx et (Value v) (LocatedValue et (mk_ptr dst LocMemory)) ee q` by
    (mp_tac (Q.INST [`ann` |-> `ArrayT et bd`, `es` |-> `ee`,
                     `s` |-> `q`, `r` |-> `Value (ArrayV av)`,
                     `child` |-> `Value v`] vv_holds_array_element) >> gvs[]) >>
  `vv_at cenv cx et sa sb ee (Value v) (LocatedValue et (mk_ptr dst LocMemory)) q` by
    (irule memory_array_value_element_at >> simp[] >> goal_assum (drule_at Any) >>
     qexistsl_tac [`i`,`w`] >> gvs[]) >>
  fs[vv_post_def, vyperASTTheory.expr_type_def, vv_place_ptr_def, vv_storage_live_def,
     contextTheory.mk_ptr_def] >> first_assum ACCEPT_TAC
QED
