(* Preserve the actual data window at the ordinary Slice capture cut. *)
Theory bodySliceDynamicCaptureMods
Ancestors
  bodyFullBuiltinSliceDynamicCapture
  bodyFullUnwrapRun stateRelProj list
  bodyForRangeScalarFrameMods bodyFullPostsMods bodyFullShadowBodyInv
  bodyPtrBytestringBuiltinsCalldataReserved exprSimHashBoundary
  exprSimWordArgs exprSimSliceCaptureControl abiEncodeOwnership
  logTopicFramePtr valueEncodingProofs valueEncodingDefs bodyFullHashKeccakFixed
  bodyMemoryDefs allocaHistory fragGasOriginPtr freshWrites
  loweringPosts exprLoweringProps loweringStateRelDefs bodyPtrDefs
  compileEnv ptrDiscipline supportedTypes vyperValue vyperTyping words venomState

Theorem slice_dynamic_input_mods:
  expr_post (H:(bool # bytes32 # type_value) list # num list)
    ctx func ce cx e es0 sa sm s0 es v op s /\
  expr_type e = BaseT bt /\
  is_bytestring_type (BaseT bt) /\
  evaluate_type (get_tenv cx) (BaseT bt) = SOME tv /\ value_has_type tv v /\
  ptr_val_ok cx (BaseT bt) v op G tn s ==>
  ?x p bs. op = Var x /\ lookup_var x s = SOME p /\
    (v = BytesV bs \/ (?str. v = StringV str /\ bs = MAP (n2w o ORD) str)) /\
    val_footprint tv v = 32+LENGTH bs /\
    mload (w2n p) s = n2w (LENGTH bs) /\
    mem_bytes_at (w2n p+32) (LENGTH bs) s.vs_memory = bs /\
    ptr_covers G tn x s (32+LENGTH bs) /\
    (!i. w2n p <= i /\ i < w2n p+32+LENGTH bs ==> i NOTIN tn.t_mem) /\
    w2n p+32+LENGTH bs <= s.vs_alloca_next /\
    w2n p+32+LENGTH bs < dimword (:256)
Proof
  strip_tac >>
  `?k. bt = BytesT (Dynamic k) \/ bt = StringT k` by
    (qpat_x_assum `is_bytestring_type _` mp_tac >>
     Cases_on `bt` >> simp[is_bytestring_type_def] >>
     rename1 `BytesT bd` >> Cases_on `bd` >> simp[is_bytestring_type_def]) >>
  `~is_word_type (BaseT bt) /\ supported_scalar_type (BaseT bt)` by
    gvs[is_word_type_def,supported_scalar_type_def,
        supported_word_type_def,supported_string_type_def] >>
  `post_value_type ce e = expr_type e` by
    (irule post_value_type_bytestring >> simp[is_bytestring_type_def]) >>
  `expr_val_rel cx (BaseT bt) v op s /\
   expr_val_at ce cx (BaseT bt) sa sm es v op s` by fs[expr_post_def] >>
  `?p. eval_operand op s = SOME p` by fs[expr_val_rel_def] >>
  drule_all_then assume_tac expr_val_rel_memory >>
  `?bs. (v = BytesV bs \/ (?str. v = StringV str /\ bs = MAP (n2w o ORD) str)) /\
    val_footprint tv v = 32+LENGTH bs /\
    mem_word_at (w2n p) s.vs_memory = n2w (LENGTH bs) /\
    mem_bytes_at (w2n p+32) (LENGTH bs) s.vs_memory = bs` by
    (Cases_on `v` >> gvs[evaluate_type_def,value_has_type_def,
         val_footprint_def,val_in_memory_def]) >>
  drule expr_post_state >> strip_tac >>
  drule stateRelProjTheory.stmt_state_rel_alloca_room >>
  disch_then (strip_assume_tac o MATCH_MP (SPEC_ALL alloca_room_next_lt)) >>
  `w2n p + 32 + LENGTH bs <= s.vs_alloca_next` by
    (drule_all abi_encode_owned_footprint_frontier >> decide_tac) >>
  `LENGTH bs < dimword (:256)` by decide_tac >>
  drule_all_then strip_assume_tac ptr_val_ok_log_bytestring_window >>
  qexistsl_tac [`src`,`p`,`bs`] >>
  gvs[eval_operand_def,mem_word_at_eq_mload_proof] >> decide_tac
QED
