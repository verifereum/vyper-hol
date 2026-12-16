(* Where the actual runtime compilation reaches a selected external
   package's argument registration.  The runtime entry proof and the
   shadow placement of the same body both start from this one compile
   state, so the two can be paired. *)
Theory runtimeBodyStartDefs
Ancestors
  compileVyper moduleLowering list pair alist

Definition linear_runtime_dispatch_prefix_def:
  linear_runtime_dispatch_prefix fallback label_st mid dispatch_st <=>
    fresh_label "fallback" (initial_compile_state "__entry") =
      (fallback,label_st) /\
    compile_linear_dispatch_prefix fallback label_st = (mid,dispatch_st)
End

Definition linear_runtime_selected_open_def:
  linear_runtime_selected_open sels packages mid dispatch_st pkg checks <=>
    ?pre sel post cut matched cmp next named branch.
      sels = pre ++ (sel,FST pkg)::post /\
      ~MEM (FST pkg) (MAP SND pre) /\
      ALOOKUP packages (FST pkg) = SOME (SND pkg) /\
      compile_linear_fn_checks mid pre packages dispatch_st = ((),cut) /\
      emit_op EQ [mid; Lit (n2w sel)] cut = (matched,cmp) /\
      fresh_label "next" cmp = (next,named) /\
      emit_inst JNZ [matched; Label (FST pkg); Label next] [] named =
        ((),branch) /\
      new_block (FST pkg) branch = (branch.cs_current_bb,checks)
End

Definition linear_runtime_fallback_open_def:
  linear_runtime_fallback_open sels packages fallback mid dispatch_st checks <=>
    ?last jump.
      compile_linear_fn_checks mid sels packages dispatch_st = ((),last) /\
      emit_inst JMP [Label fallback] [] last = ((),jump) /\
      new_block fallback jump = (jump.cs_current_bb,checks)
End

(* The selected body starts just after the first entry check for its
   label. ALOOKUP selects the first package for that label. *)
Definition runtime_selected_body_start_def:
  runtime_selected_body_start tops rpolicy
      (lbl,ce,args,mincd,pay,nr,key,ut,iv,body,rt) st <=>
    ?exts ints fb ctor fallback label_st mid dispatch_st checks.
      classify_functions tops = (exts,ints,fb,ctor) /\
      linear_runtime_dispatch_prefix fallback label_st mid dispatch_st /\
      linear_runtime_selected_open
        (MAP (\(sel,l,z). (sel,l)) (build_selectors (type_env tops) exts))
        (MAP (set_external_package_target rpolicy.rpol_target o
              package_external_fn tops T (K global_nonreentrant_slot)) exts)
        mid dispatch_st (lbl,ce,args,mincd,pay,nr,key,ut,iv,body,rt) checks /\
      compile_entry_checks mincd pay checks = ((),st)
End

Definition runtime_fallback_body_start_def:
  runtime_fallback_body_start tops rpolicy
      (lbl,ce,args,mincd,pay,nr,key,ut,iv,body,rt) st <=>
    ?exts ints fb ctor fallback label_st mid dispatch_st checks.
      classify_functions tops = (exts,ints,SOME fb,ctor) /\
      set_fallback_package_target rpolicy.rpol_target
        (package_fallback_fn tops T (K global_nonreentrant_slot) (SOME fb)) =
        SOME (ce,pay,nr,key,ut,iv,body,rt) /\
      args = [] /\ mincd = 4 /\
      linear_runtime_dispatch_prefix fallback label_st mid dispatch_st /\
      linear_runtime_fallback_open
        (MAP (\(sel,l,z). (sel,l)) (build_selectors (type_env tops) exts))
        (MAP (set_external_package_target rpolicy.rpol_target o
              package_external_fn tops T (K global_nonreentrant_slot)) exts)
        fallback mid dispatch_st checks /\
      compile_entry_checks mincd pay checks = ((),st)
End

Definition runtime_entry_body_start_def:
  runtime_entry_body_start tops rpolicy pkg st <=>
    runtime_selected_body_start tops rpolicy pkg st \/
    runtime_fallback_body_start tops rpolicy pkg st
End

Theorem first_selector_prefix_unique[local]:
  !pre post pre' post' sel sel' lbl.
    pre ++ (sel,lbl)::post = pre' ++ (sel',lbl)::post' /\
    ~MEM lbl (MAP SND pre) /\ ~MEM lbl (MAP SND pre') ==>
    pre = pre' /\ sel = sel'
Proof
  Induct >> rpt gen_tac >> Cases_on `pre'` >> simp[] >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED

Theorem linear_runtime_selected_open_unique[local]:
  linear_runtime_selected_open sels packages mid dispatch_st pkg a /\
  linear_runtime_selected_open sels packages mid dispatch_st pkg b ==> a = b
Proof
  simp[linear_runtime_selected_open_def] >> rpt strip_tac >>
  `pre = pre' /\ sel = sel'` by
    (irule first_selector_prefix_unique >>
     qexistsl_tac [`FST pkg`,`post`,`post'`] >> gvs[]) >>
  gvs[]
QED

Theorem runtime_selected_body_start_unique:
  runtime_selected_body_start tops rpolicy pkg sa /\
  runtime_selected_body_start tops rpolicy pkg sb ==> sa = sb
Proof
  PairCases_on `pkg` >>
  simp[runtime_selected_body_start_def, linear_runtime_dispatch_prefix_def] >>
  rpt strip_tac >>
  qpat_x_assum `(_,_) = fresh_label _ _` (assume_tac o GSYM) >>
  gvs[] >>
  `checks = checks'` by metis_tac[linear_runtime_selected_open_unique] >>
  gvs[]
QED

Theorem runtime_fallback_body_start_unique:
  runtime_fallback_body_start tops rpolicy pkg sa /\
  runtime_fallback_body_start tops rpolicy pkg sb ==> sa = sb
Proof
  PairCases_on `pkg` >>
  simp[runtime_fallback_body_start_def, linear_runtime_dispatch_prefix_def,
       linear_runtime_fallback_open_def] >>
  rpt strip_tac >>
  qpat_x_assum `(_,_) = fresh_label _ _` (assume_tac o GSYM) >> gvs[]
QED
