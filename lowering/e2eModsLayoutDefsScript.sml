(* Layout and installed-code relations for linked units. *)
Theory e2eModsLayoutDefs
Ancestors
  bodyInvSplit compileUnit immSectionDead immutableSectionRel
  immutableEncoding immutableValue valueEncoding valueEncodingDefs
  loweringStateRelDefs vyperInterpreter vyperContext vyperState
  vyperTypeContract vyperTypeCallGraphSoundness vyperTypeContractContext
  alist finite_map list pair

Definition linked_state_ownership_ok_def:
  linked_state_ownership_ok layouts addr mods exps <=>
    check_linked_state_ownership layouts addr mods (linked_live_functions mods exps)
End

Theorem linked_state_ownership_ok_singleton[simp]:
  linked_state_ownership_ok layouts addr [(NONE, tops)] []
Proof
  simp[linked_state_ownership_ok_def, check_linked_state_ownership_def]
QED

Theorem check_contract_linked_state_ownership_ok:
  check_contract in_deploy layouts addr mods = SOME art /\
  exports_ok layouts addr mods exps ==>
  linked_state_ownership_ok layouts addr mods exps
Proof
  strip_tac >>
  `check_linked_state_ownership layouts addr mods
     (linked_live_functions_from mods (linked_main_roots mods))` by
    fs[check_contract_def] >>
  `check_linked_state_ownership layouts addr mods
     (linked_live_functions_from mods (linked_export_roots exps))` by
    fs[exports_ok_def] >>
  Cases_on `(case mods of [(NONE,_)] => T | _ => F)` >>
  gvs[linked_state_ownership_ok_def, check_linked_state_ownership_def,
      EVERY_MEM, FORALL_PROD] >>
  qx_genl_tac [`src`, `tops`] >> strip_tac >>
  qx_gen_tac `tl` >> strip_tac >>
  ntac 2 (qpat_x_assum `!s ts. MEM (s,ts) mods ==> _`
    (qspecl_then [`src`, `tops`]
      (fn th => mp_tac (th |> UNDISCH |> Q.SPEC `tl` |> UNDISCH)))) >>
  Cases_on `tl` >> simp[linked_live_functions_member, DISJ_IMP_THM] >>
  rpt CASE_TAC >> simp[DISJ_IMP_THM]
QED

Theorem check_contract_linked_lock_slot:
  check_contract in_deploy layouts addr mods = SOME art /\
  exports_ok layouts addr mods exps /\
  MEM (src,tops) mods /\
  MEM (FunctionDecl vis mut T rr name args dflts ret stmts) tops /\
  (src = NONE \/ MEM (src,name) (linked_live_functions mods exps)) ==>
  ALOOKUP (case ALOOKUP layouts addr of NONE => [] | SOME (_,tl) => tl)
    (NONE,"$.nonreentrant_key") = SOME global_nonreentrant_slot
Proof
  strip_tac >>
  `ALL_DISTINCT (MAP FST mods)` by fs[check_contract_def, contract_namespaces_ok_def] >>
  `ALOOKUP mods src = SOME tops` by metis_tac[ALOOKUP_ALL_DISTINCT_MEM] >>
  `vis <> Deploy` by metis_tac[check_contract_deploy_nonreentrant] >>
  `function_live layouts addr mods (live_functions layouts addr mods) (src,name)` by
    metis_tac[check_contract_main_module_allocated, module_allocated_function_live,
              linked_live_functions_function_live] >>
  `check_function_body layouts addr mods art src vis mut T args dflts ret stmts` by
    metis_tac[check_contract_function_body_MEM, check_function_body_in_mode_def] >>
  fs[check_function_body_def, contextTheory.global_nonreentrant_slot_def] >>
  Cases_on `ALOOKUP layouts addr` >> gvs[lookup_nonreentrant_slot_def] >>
  PairCases_on `x` >> gvs[]
QED

(* Storage and transient declarations use their module-qualified keys.
   The lock has one reserved slot for the entire contract. *)
Definition layouts_agree_mods_def:
  layouts_agree_mods mods exps am tx <=>
    (!src name off size.
       immutable_region_mods mods src name off size ==>
       off + size <= imm_len_mods mods) /\
    (!src name off size src' name' off' size'.
       (src,name) <> (src',name') /\
       immutable_region_mods mods src name off size /\
       immutable_region_mods mods src' name' off' size' ==>
       loweringStateRelDefs$regions_disjoint off size off' size') /\
    (!i. i < imm_len_mods mods ==>
       ?src name off size.
         immutable_region_mods mods src name off size /\
         off <= i /\ i < off + size) /\
    let (sl, tl) = (case ALOOKUP am.layouts tx.target of
                      SOME p => p | NONE => ([], [])) in
    !src tops. MEM (src, tops) mods ==>
      (!vis id ty slot_opt. MEM (VariableDecl vis Storage id ty slot_opt) tops ==>
                            ALOOKUP sl (src, id) = slot_opt) /\
      (!vis id ty slot_opt. MEM (VariableDecl vis Transient id ty slot_opt) tops ==>
                            ALOOKUP tl (src, id) = slot_opt) /\
      (!vis tr id kt vt slot_opt. MEM (HashMapDecl vis tr id kt vt slot_opt) tops ==>
                                  ALOOKUP (if tr then tl else sl) (src, id) = slot_opt) /\
      (!vis mut rr name args dflts ret body.
         MEM (FunctionDecl vis mut T rr name args dflts ret body) tops /\
         (src = NONE \/ MEM (src, name) (linked_live_functions mods exps)) ==>
         ALOOKUP tl (NONE, "$.nonreentrant_key") =
           SOME global_nonreentrant_slot)
End

(* The linked allocator supplies the offset and width of each allocated
   immutable, including those in initialized imports. *)
Definition immutables_section_rel_mods_def:
  immutables_section_rel_mods mods imms (section:word8 list) <=>
    LENGTH section = imm_len_mods mods /\
    !src name off size. immutable_region_mods mods src name off size ==>
      ?tv v. FLOOKUP (get_source_immutables src imms) name = SOME (tv,v) /\
        immutable_value_admissible tv v /\
        type_memory_size tv = size /\
        val_in_memory tv v off section /\
        immutable_value_bytes_rel tv v (mem_bytes_at off (type_memory_size tv) section)
End

Theorem immutables_section_rel_mods_singleton:
  immutables_section_rel_mods [(NONE, tops)] imms section <=>
    immutables_section_rel tops imms section
Proof
  simp[immutables_section_rel_mods_def, immutables_section_rel_def,
       imm_len_mods_singleton, immSectionDeadTheory.imm_len_def,
       immutable_region_mods_def, make_struct_fields_map_mods_singleton] >>
  metis_tac[]
QED

Definition installed_code_rel_mods_def:
  installed_code_rel_mods mods runtime imms code <=>
    ?section. code = runtime ++ section /\
      immutables_section_rel_mods mods imms section
End

Theorem installed_code_rel_mods_singleton:
  installed_code_rel_mods [(NONE, tops)] runtime imms code <=>
    installed_code_rel tops runtime imms code
Proof
  simp[installed_code_rel_mods_def, installed_code_rel_def,
       immutables_section_rel_mods_singleton]
QED
