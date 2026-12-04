Theory bodyIntCallSupportedSlots
Ancestors
  supportedProgram supportedDecls

Theorem supported_program_decl_slots:
  supported_program tops /\ MEM tl tops ==>
  case tl of
    VariableDecl _ Storage _ _ slot => IS_SOME slot
  | VariableDecl _ Transient _ _ slot => IS_SOME slot
  | HashMapDecl _ _ _ _ _ slot => IS_SOME slot
  | _ => T
Proof
  strip_tac >> drule_all supported_program_declaration >> strip_tac >>
  Cases_on `tl` >> fs[supported_declaration_header_def]
  >- (rename1 `MEM (VariableDecl _ m _ _ opt) _` >>
      Cases_on `m` >> Cases_on `opt` >> gvs[]) >>
  rename1 `MEM (HashMapDecl _ _ _ _ _ slot) _` >> Cases_on `slot` >> gvs[]
QED
