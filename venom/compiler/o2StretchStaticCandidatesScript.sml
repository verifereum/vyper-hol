(*
 * Scratch statements: LoadElimination at 44 inside the stretch at 38 to 56,
 * from a root that may be static.  fmp_stretch_root asks that a static source
 * run does not halt exceptionally.  Every Theorem here is a statement only,
 * its proof is `cheat`.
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

(* ===== The guard at 44, from the relation up to 43 ===== *)

(* X1 and g1 are the stretch context and the function at 43.  The last two
   premises are the relation's own conditions on the readings;
   fmp_stretch_mid_compose hands its Guard premise the first only. *)
Theorem fmp_stretch_static_guard:
  fmp_stretch_fn_rel del X X1 vs' fmp eom g g1 /\
  fmp_stretch_root D X X1 vs' fmp eom gs /\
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
