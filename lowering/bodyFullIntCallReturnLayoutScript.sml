(* Return-layout agreement of the two compiler metadata tables. *)
Theory bodyFullIntCallReturnLayout
Ancestors compileUnit compileEnv bodyInvSplit structFieldsProps
  exprBodyPreProps exprSimHypsDefs typedMemoryCopy

Triviality return_layout_src:
  !tops f g.
    FST (SND (f key)) =
      (if g key = NoneT \/ 0 < FST (f key) then 0 else type_mem_bytes sft (g key)) ==>
    FST (SND (build_func_info_src sft src tops f key)) =
      (if build_func_return_type_src src tops g key = NoneT \/
          0 < FST (build_func_info_src sft src tops f key) then 0
       else type_mem_bytes sft (build_func_return_type_src src tops g key))
Proof
  Induct_on `tops` >- simp[build_func_info_src_def,build_func_return_type_src_def] >>
  rpt gen_tac >> strip_tac >> first_x_assum drule >>
  Cases_on `h` >> simp[build_func_info_src_def,build_func_return_type_src_def] >>
  rename1 `if vis = External then _ else _` >>
  Cases_on `vis = External` >> simp[] >>
  rename1 `if key = nsid_to_string (src,nm) then _ else _` >>
  Cases_on `key = nsid_to_string (src,nm)` >> simp[] >>
  rename1 `compute_func_info _ ty _ _` >> Cases_on `ty` >>
  simp[compute_func_info_def,arithmeticTheory.GREATER_DEF]
QED

Theorem return_layout_mods:
  !mods.
    FST (SND (build_func_info_mods sft mods key)) =
      (if build_func_return_type_mods mods key = NoneT \/
          0 < FST (build_func_info_mods sft mods key) then 0
       else type_mem_bytes sft (build_func_return_type_mods mods key))
Proof
  Induct >- simp[build_func_info_mods_def,build_func_return_type_mods_def] >>
  Cases >>
  simp[build_func_info_mods_def,build_func_return_type_mods_def] >>
  irule return_layout_src >> simp[]
QED

Theorem intcall_return_buf_size_mods:
  contract_inv mods exps ctx ce cx /\ ce.ce_func_info key = (nret,rbs,pvs) ==>
  rbs = (if ce.ce_func_return_type key = NoneT \/ 0 < nret then 0
         else type_memory_bytes ce (ce.ce_func_return_type key))
Proof
  strip_tac >>
  mp_tac (Q.SPEC `mods` (Q.INST [`sft` |-> `get_struct_fields ce.ce_struct_fields`] return_layout_mods)) >>
  `ce.ce_func_info = build_func_info_mods (get_struct_fields ce.ce_struct_fields) mods /\
   ce.ce_func_return_type = build_func_return_type_mods mods` by fs[contract_inv_def] >>
  fs[type_mem_bytes_type_memory_bytes]
QED

Theorem expr_body_pre_mods_memory_bytes:
  expr_body_pre_mods mods ce cx env e es /\ evaluate_type (get_tenv cx) ty = SOME tv ==>
  type_memory_bytes ce ty = type_memory_size tv
Proof
  strip_tac >> drule expr_body_pre_mods_inv >>
  simp[expr_sim_inv_mods_def] >> strip_tac >>
  irule typed_copy_memory_size >> qexists `get_tenv cx` >> simp[] >>
  rpt strip_tac >> first_x_assum drule >> simp[]
QED
