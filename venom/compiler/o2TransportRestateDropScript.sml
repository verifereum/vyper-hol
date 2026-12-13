Theory o2TransportRestateDrop
Ancestors
  o2TransportRestateDriver o2RemoveUnusedDropRelation o1LowerDloadOccurrence irSupply ptrDiscipline venomState venomInst finite_map list
  o2InstanceDropReturnFixture o2TransportDropStutterTrial o1PassContract
  o2FramePullbackTrial contextCodegenRel venomWf venomExecSemantics

Definition drop_site_reloc_def:
  drop_site_reloc (sites : (num # num) |-> (num # num # num)) h p =
    case h of
      SOME id => (case FLOOKUP sites id of SOME (b,c,z) => SOME (c,z) | NONE => p)
    | NONE => p
End

Definition drop_ghosts_def:
  drop_ghosts lo fl sites target HP H PG G tn PG' G' tn' <=>
    PG' = GENLIST (\k. drop_site_reloc sites
                         (if k < LENGTH HP then EL k HP else NONE) (EL k PG))
                  (LENGTH PG) /\
    (!v. FLOOKUP G' v =
           if MEM v (fn_ir_vars target)
           then drop_site_reloc sites (FLOOKUP H v) (FLOOKUP G v) else NONE) /\
    tn'.t_var = DRESTRICT tn.t_var (set (fn_ir_vars target)) /\
    (!i. i < lo \/ fl <= i ==> (i IN tn'.t_mem <=> i IN tn.t_mem)) /\
    (!id b c z k. FLOOKUP sites id = SOME (b,c,z) /\ k < z ==>
       (c + k IN tn'.t_mem <=> b + k IN tn.t_mem)) /\
    tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm
End

Definition drop_saved_frames_def:
  drop_saved_frames C' lo fl sites U stk stk' <=>
    LENGTH stk' = LENGTH stk /\ LENGTH U = LENGTH stk /\
    !k. k < LENGTH stk ==>
      lookup_function (EL k stk).cf_fn.fn_name C'.ctx_functions =
        SOME (EL k stk').cf_fn /\
      (EL k stk').cf_inst = (EL k stk).cf_inst /\
      drop_ghosts lo fl sites (EL k stk').cf_fn (EL k U).of_params (EL k U).of_prov
        (EL k stk).cf_params (EL k stk).cf_prov
        (entry_taint with t_var := (EL k stk).cf_tvar)
        (EL k stk').cf_params (EL k stk').cf_prov
        (entry_taint with t_var := (EL k stk').cf_tvar)
End

Definition drop_pair_def:
  drop_pair vs C C' lo D stk PG G tn func inst s stk' PG' G' tn' target j t <=>
    lookup_function func.fn_name C'.ctx_functions = SOME target /\
    inst = j /\ active_inst target j t /\
    ?n a U B HP H sites.
      drop_boundary vs C C' lo D stk PG G tn func inst s t
        n a U B HP H sites (MAP (\f. f.cf_state) stk') /\
      drop_ghosts lo (dyn_floor C vs) sites target HP H PG G tn PG' G' tn' /\
      drop_saved_frames C' lo (dyn_floor C vs) sites U stk stk'
End

val restate_drop_goal = ``
!C C' vs lo D.
  o1_run_state_ok vs /\ dead_wf D /\
  venom_wf C /\ venom_wf C' /\
  EVERY wf_ssa C.ctx_functions /\ EVERY wf_ssa C'.ctx_functions /\
  o1_inv D 2 C vs /\ fixed_region_reserved lo C /\ ptr_discipline lo C vs /\
  C'.ctx_entry = C.ctx_entry /\
  LIST_REL unused_alloca_drop C.ctx_functions C'.ctx_functions ==>
  pullback_return_case (\G tn fn i s. ~decode_stop G tn fn s) C'
    (pullback_at (\G tn fn i s. ~decode_stop G tn fn s) vs C (drop_pair vs C C' lo D))
``;

val () = if type_of restate_drop_goal = type_of boolSyntax.T then ()
         else raise Fail "Expected a proposition";

Theorem restate_R1a:
(trial_context F).ctx_entry = (trial_context T).ctx_entry /\
LIST_REL unused_alloca_drop (trial_context T).ctx_functions (trial_context F).ctx_functions
Proof
simp[trial_context_def, mk_venom_context_def, unused_alloca_drop_def] >>
  conj_tac
  >- (qexists_tac `\i. F` >> simp[trial_callee_def, mk_raw_function_def]) >>
  qexists_tac `\i. i = trial_alloca` >>
  simp[trial_caller_def, mk_raw_function_def, trial_alloca_def, trial_invoke_def,
       trial_stop_def, mk_inst_def, instruction_component_equality] >>
  rpt strip_tac >> gvs[]
QED

Theorem restate_R1b:
!D. ~pullback_at trial_return_guard trial_initial (trial_context T)
      (drop_pair trial_initial (trial_context T) (trial_context F) 0 D)
      [drop_ret_bogus_saved] [NONE] FEMPTY entry_taint
      trial_callee trial_return trial_in_callee
Proof
  `!name. lookup_function name (trial_context F).ctx_functions <>
           SOME drop_ret_bogus_saved.cf_fn` by
    (simp[trial_context_def, mk_venom_context_def, lookup_function_def,
          trial_caller_def, trial_callee_def, mk_raw_function_def, FIND_thm,
          ir_function_component_equality,
          drop_ret_bogus_saved_def, drop_ret_bogus_caller_def] >>
     gen_tac >> rpt CASE_TAC >> gvs[]) >>
  gen_tac >> CCONTR_TAC >>
  fs[pullback_at_def, drop_pair_def, drop_saved_frames_def] >>
  Cases_on `stk` >> gvs[]
QED
