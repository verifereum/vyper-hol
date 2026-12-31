Theory concretizePtrTagSupport
Ancestors
  concretizePtrSourceOwnership concretizePtrChronologicalHistory
  ptrDiscipline o1FrameLockstep[qualified] finite_map list option

Theorem ptr_source_ownership_tag_support:
  !vs0 C h a tokens registry births PT TG saved.
    ptr_source_ownership vs0 C h a tokens registry births PT TG saved ==>
    (!v. IS_SOME (FLOOKUP TG v) ==> IS_SOME (FLOOKUP a.po_prov v)) /\
    (!k. k < LENGTH PT /\ IS_SOME (EL k PT) ==>
         k < LENGTH a.po_params /\ IS_SOME (EL k a.po_params)) /\
    LIST_REL (\(RPT,RTG) f.
      (!v. IS_SOME (FLOOKUP RTG v) ==> IS_SOME (FLOOKUP f.cf_prov v)) /\
      (!k. k < LENGTH RPT /\ IS_SOME (EL k RPT) ==>
           k < LENGTH f.cf_params /\ IS_SOME (EL k f.cf_params))) saved a.po_stack
Proof
  cheat
QED
