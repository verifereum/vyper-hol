(* The compiler's return-type and register-count tables select the same row. *)
Theory bodyIntCallRegisterCount
Ancestors compileUnit compileEnv bodyInvSplit

Triviality register_count_src:
  !tops f g.
    FST (f key) = returns_stack_count (\n. MAP (FST o SND) (sft n)) (g key) ==>
    FST (build_func_info_src sft src tops f key) =
      returns_stack_count (\n. MAP (FST o SND) (sft n))
        (build_func_return_type_src src tops g key)
Proof
  Induct_on `tops` >- simp[build_func_info_src_def, build_func_return_type_src_def] >>
  rpt gen_tac >> strip_tac >> first_x_assum drule >>
  Cases_on `h` >> simp[build_func_info_src_def, build_func_return_type_src_def] >>
  IF_CASES_TAC >> simp[] >>
  IF_CASES_TAC >> simp[compute_func_info_def]
QED

Triviality register_count_mods:
  !mods. FST (build_func_info_mods sft mods key) =
    returns_stack_count (\n. MAP (FST o SND) (sft n))
      (build_func_return_type_mods mods key)
Proof
  Induct >- simp[build_func_info_mods_def, build_func_return_type_mods_def,
                 returns_stack_count_def] >>
  Cases >> simp[build_func_info_mods_def, build_func_return_type_mods_def] >>
  irule register_count_src >> simp[]
QED

Theorem intcall_register_count_mods:
  contract_inv mods exps ctx ce cx /\ ce.ce_func_info key = (nret,rbs,pvs) ==>
  returns_stack_count (\n. MAP (FST o SND) (get_struct_fields ce.ce_struct_fields n))
    (ce.ce_func_return_type key) = nret
Proof
  strip_tac >>
  `ce.ce_func_info = build_func_info_mods (get_struct_fields ce.ce_struct_fields) mods /\
   ce.ce_func_return_type = build_func_return_type_mods mods` by fs[contract_inv_def] >>
  qpat_x_assum `ce.ce_func_info key = _`
    (mp_tac o AP_TERM ``FST : num # num # bool list -> num``) >>
  simp[register_count_mods]
QED
