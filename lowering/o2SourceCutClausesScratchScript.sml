(*
 * Scratch statements: the clauses o2_pre_walk_upto asks of the lowered unit
 * beyond o1_safe_upto, for one readings list.  Every Theorem here is a
 * statement only, its proof is `cheat`.
 *
 * A callee's body runs with its caller's taint once it is inlined, so the
 * clauses are asked with the callee's starting taint at T.  The landed
 * certificate has it at F, and F does not give T.  The certificate at T is
 * asked of the lowering under the landed certificate's own premises, and
 * carries its own dead set and marks.
 *)
Theory o2SourceCutClausesScratch
Ancestors
  linkedRuntimeCertificateFocus linkedRuntimeDispatchedCertificate
  sourceUnitExecutionMods functionInlinerContract[qualified,ignore_grammar]
  o2CutSafeTaintDownScratch calleeEntryTaintDrop
  o1SafeUpto ptrDiscipline decodeAbortDefs unitTransformDefs contextCodegenRel
  venomExecSemantics venomInst venomState list

(* source_unit_execution_correct_with_mods with the callee's starting taint
   as a parameter in place of its literal F. *)
val certificate_body =
  let
    val body = rhs (concl (SPEC_ALL source_unit_execution_correct_with_mods_def))
    fun at_F tm = is_comb tm andalso aconv (rand tm) F andalso
      is_const (rator tm) andalso
      Lib.mem (fst (dest_const (rator tm))) ["gas_origin_ptr_focus", "ptr_safe_blocks"]
    val sites = op_mk_set aconv (find_terms at_F body)
    val _ = length sites = 2 orelse raise Fail "certificate: two sites expected"
  in
    Term.subst (map (fn tm => tm |-> mk_comb (rator tm, ``retaint:bool``)) sites) body
  end;

Definition source_unit_execution_correct_retaint_def:
  source_unit_execution_correct_retaint retaint shadow_ctx marks mods exps ret am tx
    unit vs <=> ^certificate_body
End

val at_T =
  let
    val old = ``source_unit_execution_correct_with_mods``
    fun swap tm =
      let val _ = free_in old tm orelse raise Fail "no certificate"
      in Term.subst [old |-> ``source_unit_execution_correct_retaint T``] tm end
  in swap end;

(* linked_runtime_dispatched_readings_certificate at T, its premises
   unchanged. *)
Theorem linked_runtime_certificate_at_T:
  ^(gen_all (at_T (concl linked_runtime_dispatched_readings_certificate)))
Proof
  cheat
QED

(* So one certificate, with one dead set and one list of marks, serves the
   clauses at T and everything the landed one serves. *)
Theorem source_unit_execution_correct_retaint_T_F:
  !shadow_ctx marks mods exps ret am tx unit vs.
    source_unit_execution_correct_retaint T shadow_ctx marks mods exps ret am tx
      unit vs ==>
    source_unit_execution_correct_with_mods shadow_ctx marks mods exps ret am tx
      unit vs
Proof
  cheat
QED

(* linked_runtime_certificate_raw_entry_boundary's premises at T.  Its lookup
   of the entry function follows from the certificate. *)
val premises =
  let
    val hyps = strip_conj (at_T (fst (dest_imp
                 (concl linked_runtime_certificate_raw_entry_boundary))))
    fun names_func tm =
      List.exists (fn v => fst (dest_var v) = "func") (free_vars tm)
    val rest = filter (not o names_func) hyps
    val _ = length rest + 1 = length hyps orelse raise Fail "one lookup expected"
  in list_mk_conj rest end;

val C = ``unit.cu_context``;
val n = ``MIN (LENGTH (marks:bool list)) (LENGTH vs.vs_gas_readings)``;

fun closed concl_tm = gen_all (mk_imp (premises, concl_tm));

(* Pointer discipline at T. *)
Theorem lowered_ptr_discipline_upto_T:
  ^(closed ``ptr_discipline_upto T 0 ^n ^C vs``)
Proof
  cheat
QED

(* Taint discipline at T, under the dead set o1_safe_upto holds at. *)
Theorem lowered_taint_within_upto_T:
  ^(closed ``?D. dead_wf D /\ o1_safe_upto D 0 ^n ^C vs /\
                 taint_within_upto T D ^n ^C vs``)
Proof
  cheat
QED

(* The two memory clauses go past a decode stop until it is also one of the
   block after its last INVOKE.  The certificate gives the pointer state only
   up to the first decode stop, so they need this fact of the lowering's
   code.  Not checked against the emitters. *)
Theorem lowered_decode_stop_after_invoke:
  !mods exps rp unit G tn fn inst s.
    compileUnit$lower_vyper_runtime_unit_mods mods exps rp = SOME unit /\
    MEM fn ^C.ctx_functions ==>
    (decode_stop G tn fn s ==>
       functionInlinerContract$cut_safe_decode_stop G tn fn s) /\
    (decode_read_at fn inst s ==>
       functionInlinerContract$cut_safe_decode_read_at fn inst s)
Proof
  cheat
QED

(* The pointer state up to a decode stop that survives the cut at an
   INVOKE. *)
Theorem lowered_inliner_ptr_state_upto:
  ^(closed ``
      !stk PG G tn fn inst s.
        frame_reachable_while T
          (\G tn fn inst s.
             ~functionInlinerContract$cut_safe_decode_stop G tn fn s)
          vs ^C stk PG G tn fn inst s /\ gas_cut ^n vs s ==>
        (ptr_state_ok 0 G tn fn inst s \/
         functionInlinerContract$cut_safe_decode_stop G tn fn s) /\
        allocas_from 0 s /\
        (ctx_has_dalloca ^C ==> allocas_below_fmp s)``)
Proof
  cheat
QED

(* The same with the callee's starting taint at F: the pointer clause
   o2_pre_walk_upto_F asks of the source.  Givers: lowered_inliner_ptr_state_upto;
   frame_reachable_while_taint_lift and taint_ok_down (calleeEntryTaintDrop,
   local there today); and that a stop at a larger taint is one at a smaller,
   cut_safe_decode_stop_down, being proved in o2CutSafeTaintDownScratch. *)
Theorem lowered_inliner_ptr_state_upto_F:
  ^(closed ``
      !stk PG G tn fn inst s.
        frame_reachable_while F
          (\G tn fn inst s.
             ~functionInlinerContract$cut_safe_decode_stop G tn fn s)
          vs ^C stk PG G tn fn inst s /\ gas_cut ^n vs s ==>
        (ptr_state_ok 0 G tn fn inst s \/
         functionInlinerContract$cut_safe_decode_stop G tn fn s) /\
        allocas_from 0 s /\
        (ctx_has_dalloca ^C ==> allocas_below_fmp s)``)
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  drule frame_reachable_while_taint_lift >>
  disch_then (qspec_then
    `\H hi func j u. ~functionInlinerContract$cut_safe_decode_stop H hi func u`
    mp_tac) >>
  impl_tac >- (simp[] >> metis_tac[cut_safe_decode_stop_down]) >>
  disch_then (qx_choosel_then [`stk'`,`large`] strip_assume_tac) >>
  mp_tac (Q.SPECL [`ret`,`marks`,`shadow_ctx`,`tx`,`am`,`vs`,
                   `unit`,`rp`,`exps`,`mods`] lowered_inliner_ptr_state_upto) >>
  impl_tac >- simp[] >>
  disch_then (qspecl_then [`stk'`,`PG`,`G`,`large`,`fn`,`inst`,`s`] mp_tac) >>
  simp[ptr_state_ok_def] >> metis_tac[taint_ok_down, cut_safe_decode_stop_down]
QED

(* The ranges of every access. *)
Theorem lowered_inliner_access_upto:
  ^(closed ``
      !fn inst s.
        raw_reachable vs ^C fn inst s /\ gas_cut ^n vs s ==>
        inst_mem_below_frontiers inst s \/ in_revert_forward fn s \/
        functionInlinerContract$cut_safe_decode_read_at fn inst s``)
Proof
  cheat
QED
