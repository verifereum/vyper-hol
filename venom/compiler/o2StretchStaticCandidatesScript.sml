(*
 * Scratch statements: the stretch at 38 to 56 from a root that may be
 * static, provided a static source run does not halt exceptionally.
 * Candidates under new names for texts of the stretch; every Theorem here is
 * a statement only, its proof is `cheat`.
 *)
Theory o2StretchStaticCandidates
Ancestors
  o2FmpLoweringHandoffDefs o2MiddleStretchDefs o2PassContract o1PassContract
  o2UnitShapeDefs loadElimSites dftRunRel ctxLookupAgree fcgDefs
  gasEventPadding gasEvents gasCount venomPassSchedule venomWf
  venomExecSemantics venomInst venomState list option

(* ===== LoadElimination at 44 ===== *)

(* mid_le44_fixed_filling with a static entry state allowed. *)
Theorem mid_le44_static_filling:
  MEM g (ctx_fn_names C) /\
  lookup_function g (stretch_ctx C form 43 g).ctx_functions = SOME (form 43 g) /\
  lookup_function g (stretch_ctx C form 44 g).ctx_functions = SOME (form 44 g) /\
  fn_pass_step rpolicy (EL 43 o2_fn_passes) observed sp (form 43 g) out /\
  out.fpo_function = form 44 g /\
  o1_fn_shape_at ShapeO2 (stretch_ctx C form 43 g) (form 43 g) /\
  wf_ssa (form 43 g) /\
  fn_calls_within (\h. list_precedes h g names) (form 43 g) /\
  callee_first names (MAP (form 56) (ctx_fn_names C)) /\
  EVERY (\fn. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn))
    (stretch_ctx C form 43 g).ctx_functions /\
  (!s. Guard (stretch_ctx C form 43 g) (form 43 g) s ==>
       ctx_labels_bound (stretch_ctx C form 43 g) s.vs_labels /\
       (s.vs_call_ctx.cc_static ==>
        !fuel u. run_blocks fuel (stretch_ctx C form 43 g) (form 43 g) s <>
                 Abort ExHalt_abort u) /\
       le_sites_ok (stretch_ctx C form 43 g) (form 43 g) s) ==>
  mid_fn_rel Guard (\e. F) (stretch_ctx C form 43 g) (stretch_ctx C form 44 g)
    (form 43 g) (form 44 g)
Proof
  cheat
QED

(* ===== The root and the relation over it ===== *)

Definition fmp_stretch_root_static_def:
  fmp_stretch_root_static D X X' vs' fmp eom gs <=>
    fmp_stretch_root D X X' vs' fmp eom gs /\
    (vs'.vs_call_ctx.cc_static ==>
     !fuel u. run_context fuel X (fmp_src_root vs' fmp gs) <> Abort ExHalt_abort u)
End

(* fmp_stretch_fn_rel over fmp_stretch_root_static. *)
Definition fmp_stretch_fn_rel_static_def:
  fmp_stretch_fn_rel_static del X X' vs' fmp eom g g' <=>
    let N = (\r. (?ir u. r = IntRet ir u) \/ (?u. r = Halt u)) in
    !gs sm lo stk PG G tn p fl ei s t D.
      fmp_stretch_root_static D X X' vs' fmp eom gs /\
      fmp_stretch_entry D X (fmp_src_root vs' fmp gs) vs' fmp eom
        sm lo stk PG G tn p fl g g' ei s t /\
      (!fuel. gas_event_pad del (gas_events_blocks fuel X g s)
                s.vs_gas_readings t.vs_gas_readings) /\
      (!fuel. N (run_blocks fuel X g s) ==>
         DROP (gas_count_blocks fuel X g s) s.vs_gas_readings =
         DROP (LENGTH (FILTER (\e. ~del e) (gas_events_blocks fuel X g s)))
           t.vs_gas_readings) ==>
      runs_rel
        (fmp_stretch_res D X (fmp_src_root vs' fmp (p ++ s.vs_gas_readings))
           eom sm fl stk g)
        (\fuel. run_blocks fuel X g s)
        (\fuel. run_blocks fuel X' g' t) /\
      (!fuel fuel'. N (run_blocks fuel X g s) /\ N (run_blocks fuel' X' g' t) ==>
         gas_events_blocks fuel' X' g' t =
           FILTER (\e. ~del e) (gas_events_blocks fuel X g s)) /\
      (!fuel. ?fuel' extra.
         gas_events_blocks fuel' X' g' t =
           FILTER (\e. ~del e) (gas_events_blocks fuel X g s) ++ extra)
End

(* ===== The guard at 44, from the relation up to 43 ===== *)

(* X1 and g1 are the stretch context and the function at 43.  The last two
   premises are the relation's own conditions on the readings;
   fmp_stretch_mid_compose hands its Guard premise the first only. *)
Theorem fmp_stretch_static_guard:
  fmp_stretch_fn_rel_static del X X1 vs' fmp eom g g1 /\
  fmp_stretch_root_static D X X1 vs' fmp eom gs /\
  fmp_stretch_entry D X (fmp_src_root vs' fmp gs) vs' fmp eom
    sm lo stk PG G tn p fl g g1 ei s u /\
  (!fuel. gas_event_pad del (gas_events_blocks fuel X g s)
            s.vs_gas_readings u.vs_gas_readings) /\
  (!fuel. (?ir v. run_blocks fuel X g s = IntRet ir v) \/
          (?v. run_blocks fuel X g s = Halt v) ==>
     DROP (gas_count_blocks fuel X g s) s.vs_gas_readings =
     DROP (LENGTH (FILTER (\e. ~del e) (gas_events_blocks fuel X g s)))
       u.vs_gas_readings) ==>
  u.vs_call_ctx.cc_static ==>
  !fuel v. run_blocks fuel X1 g1 u <> Abort ExHalt_abort v
Proof
  cheat
QED
