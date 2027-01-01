Theory o2RunGasPrefixScratch
Ancestors
  venomState venomInst venomExecSemantics venomExecProofs gasEvents
  o1PassLift midAc49Context stateFrame contextCodegenRel
  finite_map list rich_list option
Libs o2RunGasPrefixLib

open o2RunGasPrefixLib

fun nb tm = rhs (concl (QCONV (REDEPTH_CONV BETA_CONV) tm));

(* ===== The gas-event prefix clause ===== *)

(* The run of g in ctx from t has the events of f's run from s and then
   extra; a run of f that halts or returns ends g's run the same way with
   nothing extra, its end states related by Rf at a halt and by Rr, which
   sees the returned values, at an internal return.  Abort, error and
   out-of-fuel runs of f constrain only the prefix. *)
fun ev_ends rr rf src tgt = ``
  case ^src of
    Halt u => (extra:(string # num) list) = [] /\ ?v. ^tgt = Halt v /\ ^rf u v
  | IntRet a u => extra = [] /\ ?v. ^tgt = IntRet a v /\ ^rr a u v
  | _ => T``;

val frames_eq = ``\u v. execution_frame v = execution_frame u``;

(* The stage wrapper: function pairs whose events extend in every context
   at every fuel from every entry state, with equal frames on ending runs,
   give prefix_in.  Supplier: completeInduct on fuel over the callee
   events of gas_events_step, as gas_events_blocks_context_normal (49);
   the antecedents on vs make the entry state an fn_entry_state.  Each
   stage proves prefix_in through this in its own lane, after its
   simulation. *)
Theorem prefix_in_of_fn_events:
  LIST_REL (\fn fn'.
      fn'.fn_name = fn.fn_name /\ fn_entry_label fn' = fn_entry_label fn /\
      !ctx n s. fn_entry_state fn s ==>
        ?extra.
          gas_events_blocks n ctx fn' s = gas_events_blocks n ctx fn s ++ extra /\
          ^(nb (ev_ends ``\(a:internal_return). ^frames_eq`` frames_eq ``run_blocks n ctx fn s`` ``run_blocks n ctx fn' s``)))
    C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ vs.vs_vars = FEMPTY /\ ~vs.vs_halted ==>
  ^(prefix_in ``C:venom_context`` ``C':venom_context``)
Proof
  strip_tac >>
  qpat_assum `LIST_REL R _ _` (fn th =>
    qabbrev_tac `R = ^(rand (rator (rator (concl th))))`) >>
  `!nm. OPTREL R (lookup_function nm C.ctx_functions)
                   (lookup_function nm C'.ctx_functions)` by
    (irule list_rel_lookup_function >> fs[Abbr`R`] >> metis_tac[]) >>
  `!nm. OPTREL (\f g. fn_entry_label g = fn_entry_label f)
       (lookup_function nm C.ctx_functions) (lookup_function nm C'.ctx_functions)` by
    (gen_tac >> qpat_x_assum `!nm. OPTREL R _ _` (qspec_then `nm` mp_tac) >>
     Cases_on `lookup_function nm C.ctx_functions` >>
     Cases_on `lookup_function nm C'.ctx_functions` >> simp[Abbr`R`,OPTREL_def]) >>
  `!n f g st. R f g /\ fn_entry_state f st ==>
      ?extra. gas_events_blocks n C' g st = gas_events_blocks n C f st ++ extra /\
        (case run_blocks n C f st of
           Halt u => extra = [] /\ ?v. run_blocks n C' g st = Halt v /\ execution_frame u = execution_frame v
         | IntRet a u => extra = [] /\ ?v. run_blocks n C' g st = IntRet a v /\ execution_frame u = execution_frame v
         | _ => T)` by
    (completeInduct_on `n` >> rpt gen_tac >> strip_tac >>
     `?extra. gas_events_blocks n C' f st = gas_events_blocks n C f st ++ extra /\
       (case run_blocks n C f st of
          Halt u => extra = [] /\ ?v. run_blocks n C' f st = Halt v /\ execution_frame u = execution_frame v
        | IntRet a u => extra = [] /\ ?v. run_blocks n C' f st = IntRet a v /\ execution_frame u = execution_frame v
        | _ => T)` by
       (irule gas_events_blocks_context_normal >> simp[] >>
        rpt strip_tac >> qpat_x_assum `!m. m < n ==> _` drule >>
        disch_then (qspecl_then [`f'`,`g'`,`cs`] mp_tac) >>
        qpat_x_assum `!nm. OPTREL R _ _` (qspec_then `nm` mp_tac) >> simp[OPTREL_def]) >>
     qpat_x_assum `R f g` mp_tac >> simp[Abbr`R`] >> strip_tac >>
     qpat_x_assum `!ctx n s. _` (qspecl_then [`C'`,`n`,`st`] mp_tac) >> simp[] >> strip_tac >>
     qexists_tac `extra ++ extra'` >> simp[APPEND_ASSOC] >>
     Cases_on `run_blocks n C f st` >> gvs[] >> metis_tac[]) >>
  rpt strip_tac >>
  `R fn fn'` by (qpat_x_assum `!nm. OPTREL R _ _` (qspec_then `name` mp_tac) >> simp[OPTREL_def]) >>
  `lbl' = lbl` by fs[Abbr`R`] >>
  qpat_x_assum `!n f g st. _` (qspecl_then [`fuel`,`fn`,`fn'`,
    `vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>`] mp_tac) >>
  simp[context_fn_entry_state] >> strip_tac >> qexistsl_tac [`fuel`,`extra`] >> simp[]
QED

Theorem prefix_in_of_entry_events:
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  (!name f f' lbl cs.
     C.ctx_entry = SOME name /\
     lookup_function name C.ctx_functions = SOME f /\
     lookup_function name C'.ctx_functions = SOME f' /\
     fn_entry_label f = SOME lbl /\
     cs = vs with <| vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0 |> ==>
     fn_entry_label f' = SOME lbl /\
     !n. fn_entry_state f cs ==>
       ?extra. gas_events_blocks n C' f' cs = gas_events_blocks n C f cs ++ extra) ==>
  ^(prefix_in ``C:venom_context`` ``C':venom_context``)
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  qabbrev_tac `cs = vs with <| vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0 |>` >>
  qpat_x_assum `!name f f' lbl cs. _`
    (qspecl_then [`name`, `fn`, `fn'`, `lbl`, `cs`] mp_tac) >>
  impl_tac >- simp[Abbr `cs`] >> strip_tac >>
  `lbl' = lbl` by fs[] >>
  `fn_entry_state fn cs` by simp[Abbr `cs`, context_fn_entry_state] >>
  first_x_assum (qspec_then `fuel` mp_tac) >> simp[] >> strip_tac >>
  qexistsl_tac [`fuel`, `extra`] >> fs[Abbr `cs`]
QED

(* Block events from s in bb under c and t in bb' under c': prefix and
   ending as ev_ends, with an OK end related by re. *)
fun blk_events_in c c' re bb bb' s t = ``
  ?extra.
    gas_events_block fuel ^c' owner ^bb' ^t =
      gas_events_block fuel ^c owner ^bb ^s ++ extra /\
    case exec_block fuel ^c ^bb ^s of
      OK se => extra = [] /\ ?te. exec_block fuel ^c' ^bb' ^t = OK te /\ ^re se te
    | Halt se => extra = [] /\ ?te. exec_block fuel ^c' ^bb' ^t = Halt te /\ Rf se te
    | IntRet a se =>
        extra = [] /\ ?te. exec_block fuel ^c' ^bb' ^t = IntRet a te /\ Rr a se te
    | _ => T``;

fun blk_events bb bb' s t =
  blk_events_in ``ctx:venom_context`` ``ctx:venom_context``
    ``Rs:venom_state -> venom_state -> bool`` bb bb' s t;

(* Aligned blocks: a pass that rewrites bb in place, instruction for
   instruction (A pairs them), keeps the block's events when each aligned
   step keeps them, from states Rs relates at the same position.  For the
   in-place passes only: SCCP, AffineFolding, CSE (named, not read here).
   Not AlgebraicOptimization: its comparison flip inserts an ISZERO.
   Supplier: induction on the instructions left, as ac_block_event_prefix
   (49) without its merge. *)
Theorem gas_events_block_aligned:
  LIST_REL A bb.bb_instructions bb'.bb_instructions /\
  (!i i' u v. A i i' /\ Rs u v ==>
     (is_terminator i'.inst_opcode <=> is_terminator i.inst_opcode) /\
     ?extra.
       gas_events_step fuel ctx owner i' v =
         gas_events_step fuel ctx owner i u ++ extra /\
       case step_inst fuel ctx i u of
         OK u' => extra = [] /\ ?v'. step_inst fuel ctx i' v = OK v' /\ Rs u' v'
       | Halt u' => extra = [] /\ ?v'. step_inst fuel ctx i' v = Halt v' /\ Rf u' v'
       | IntRet a u' =>
           extra = [] /\ ?v'. step_inst fuel ctx i' v = IntRet a v' /\ Rr a u' v'
       | _ => T) /\
  (!u v. Rs u v ==> v.vs_inst_idx = u.vs_inst_idx) /\
  (!u v k. Rs u v ==> Rs (u with vs_inst_idx := k) (v with vs_inst_idx := k)) /\
  (!u v. Rs u v ==> (v.vs_halted <=> u.vs_halted) /\ (u.vs_halted ==> Rf u v)) ==>
  !s t. Rs s t ==> ^(blk_events ``bb:basic_block`` ``bb':basic_block`` ``s:venom_state`` ``t:venom_state``)
Proof
  strip_tac >> gen_tac >>
  measureInduct_on `LENGTH bb.bb_instructions - s.vs_inst_idx` >>
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
  `LENGTH bb.bb_instructions = LENGTH bb'.bb_instructions /\
   t.vs_inst_idx = s.vs_inst_idx` by metis_tac[LIST_REL_LENGTH] >>
  Cases_on `get_instruction bb s.vs_inst_idx`
  >- (`get_instruction bb' t.vs_inst_idx = NONE` by fs[get_instruction_def] >>
      qexists_tac `[]` >>
      pure_once_rewrite_tac[gas_events_block_def,exec_block_def] >> simp[]) >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME i` >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions` by fs[get_instruction_def,AllCaseEqs()] >>
  `?j. get_instruction bb' t.vs_inst_idx = SOME j /\ A i j` by
    (fs[get_instruction_def,LIST_REL_EL_EQN] >> metis_tac[]) >>
  qpat_x_assum `!i i' u v. _` (qspecl_then [`i`,`j`,`s`,`t`] mp_tac) >>
  simp[] >> disch_then (CONJUNCTS_THEN2 assume_tac strip_assume_tac) >>
  Cases_on `step_inst fuel ctx i s`
  >- suspend "ok"
  >- suspend "halt"
  >- suspend "abort"
  >- suspend "intret"
  >> suspend "error"
QED

Resume gas_events_block_aligned[ok]:
  gvs[] >> rename1 `step_inst fuel ctx i s = OK u` >>
  rename1 `step_inst fuel ctx j t = OK v` >>
  Cases_on `is_terminator i.inst_opcode`
  >- (qexists_tac `[]` >>
      pure_once_rewrite_tac[gas_events_block_def,exec_block_def] >> simp[] >>
      `v.vs_halted = u.vs_halted /\ (u.vs_halted ==> Rf u v)` by metis_tac[] >>
      Cases_on `u.vs_halted` >> simp[]) >>
  `Rs (u with vs_inst_idx := SUC s.vs_inst_idx)
      (v with vs_inst_idx := SUC t.vs_inst_idx)` by metis_tac[] >>
  qpat_x_assum `!y. _ ==> !s''. _` (qspec_then `SUC s.vs_inst_idx` mp_tac) >>
  impl_tac >- decide_tac >>
  disch_then (qspec_then `u with vs_inst_idx := SUC s.vs_inst_idx` mp_tac) >> simp[] >>
  disch_then (qspec_then `v with vs_inst_idx := SUC t.vs_inst_idx` mp_tac) >> simp[] >> strip_tac >>
  qexists_tac `extra` >>
  pure_once_rewrite_tac[gas_events_block_def,exec_block_def] >> simp[]
QED

Resume gas_events_block_aligned[halt]:
  gvs[] >> qexists_tac `[]` >>
  pure_once_rewrite_tac[gas_events_block_def,exec_block_def] >> simp[]
QED

Resume gas_events_block_aligned[intret]:
  gvs[] >> qexists_tac `[]` >>
  pure_once_rewrite_tac[gas_events_block_def,exec_block_def] >> simp[]
QED

Resume gas_events_block_aligned[abort]:
  pure_once_rewrite_tac[gas_events_block_def,exec_block_def] >> simp[] >>
  qexists_tac `extra ++ (case step_inst fuel ctx j t of
    OK u => if is_terminator j.inst_opcode then [] else
      gas_events_block fuel ctx owner bb' (u with vs_inst_idx := SUC t.vs_inst_idx)
    | _ => [])` >> simp[APPEND_ASSOC]
QED

Resume gas_events_block_aligned[error]:
  pure_once_rewrite_tac[gas_events_block_def,exec_block_def] >> simp[] >>
  qexists_tac `extra ++ (case step_inst fuel ctx j t of
    OK u => if is_terminator j.inst_opcode then [] else
      gas_events_block fuel ctx owner bb' (u with vs_inst_idx := SUC t.vs_inst_idx)
    | _ => [])` >> simp[APPEND_ASSOC]
QED
Finalise gas_events_block_aligned

(* Blocks to the function, the source fn run under ctx and the target fn'
   under ctx': blocks paired by BR under the same labels, whose PHIs take
   the block-start relation Rb to the in-block relation Rs and whose events
   replay from Rs with an OK end in Rb, keep the function's events.  Block
   rows are asked only at the block the source state runs, and only below
   the fuel n: an INVOKE in a block run at fuel runs its callee at that same
   fuel, so a stage's strong induction on n supplies them.  Supplier:
   induction on n through run_blocks_def and gas_events_blocks_def;
   exec_block_OK_not_halted for OK ends.  At ctx = C, ctx' = C' and the
   entry functions, its conclusion is prefix_in's at the same fuel. *)
Theorem gas_events_blocks_aligned:
  fn'.fn_name = fn.fn_name /\
  (!lbl bb. lookup_block lbl fn.fn_blocks = SOME bb ==>
     ?bb'. lookup_block lbl fn'.fn_blocks = SOME bb' /\ BR bb bb') /\
  (!u v. Rb u v ==> v.vs_current_bb = u.vs_current_bb) /\
  (!bb bb' u v p.
     BR bb bb' /\ lookup_block u.vs_current_bb fn.fn_blocks = SOME bb /\
     Rb u v /\ eval_phis u bb.bb_instructions = OK p ==>
     ?q. eval_phis v bb'.bb_instructions = OK q /\
         Rs (p with vs_inst_idx := phi_prefix_length bb.bb_instructions)
            (q with vs_inst_idx := phi_prefix_length bb'.bb_instructions)) /\
  (!bb bb' s1 t1 fuel.
     fuel < n /\ BR bb bb' /\
     lookup_block s1.vs_current_bb fn.fn_blocks = SOME bb /\ Rs s1 t1 ==>
     ^(subst [``owner:string`` |-> ``fn.fn_name``]
         (blk_events_in ``ctx:venom_context`` ``ctx':venom_context``
            ``Rb:venom_state -> venom_state -> bool``
            ``bb:basic_block`` ``bb':basic_block`` ``s1:venom_state`` ``t1:venom_state``))) ==>
  !s t. Rb s t ==>
    ?extra.
      gas_events_blocks n ctx' fn' t = gas_events_blocks n ctx fn s ++ extra /\
      ^(ev_ends ``Rr:internal_return -> venom_state -> venom_state -> bool``
          ``Rf:venom_state -> venom_state -> bool``
          ``run_blocks n ctx fn s`` ``run_blocks n ctx' fn' t``)
Proof
  Induct_on `n`
  >- (rpt strip_tac >> qexists_tac `[]` >>
      pure_once_rewrite_tac[gas_events_blocks_def,run_blocks_def] >> simp[]) >>
  rpt strip_tac >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks`
  >- (pure_once_rewrite_tac[gas_events_blocks_def,run_blocks_def] >> simp[]) >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` >>
  `t.vs_current_bb = s.vs_current_bb` by metis_tac[] >>
  `?bb'. lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\ BR bb bb'` by metis_tac[] >>
  mp_tac (Q.SPECL [`s`,`bb.bb_instructions`] eval_phis_ok_or_error_defs) >>
  strip_tac
  >- suspend "phi" >>
  pure_once_rewrite_tac[gas_events_blocks_def,run_blocks_def] >> simp[]
QED

Resume gas_events_blocks_aligned[phi]:
  rename1 `eval_phis s bb.bb_instructions = OK p` >>
  `?q. eval_phis t bb'.bb_instructions = OK q /\
       Rs (p with vs_inst_idx := phi_prefix_length bb.bb_instructions)
          (q with vs_inst_idx := phi_prefix_length bb'.bb_instructions)` by metis_tac[] >>
  qabbrev_tac `u = p with vs_inst_idx := phi_prefix_length bb.bb_instructions` >>
  qabbrev_tac `v = q with vs_inst_idx := phi_prefix_length bb'.bb_instructions` >>
  `lookup_block u.vs_current_bb fn.fn_blocks = SOME bb` by
    (simp[Abbr`u`] >> metis_tac[venomExecProofsTheory.eval_phis_preserves_current_bb]) >>
  qpat_assum `!bb bb' s1 t1 fuel. _` (qspecl_then [`bb`,`bb'`,`u`,`v`,`n`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  Cases_on `exec_block n ctx bb u`
  >- suspend "ok"
  >- suspend "halt"
  >- suspend "abort"
  >- suspend "intret"
  >> suspend "error"
QED

Resume gas_events_blocks_aligned[ok]:
  gvs[] >> rename1 `exec_block n ctx bb u = OK se` >>
  rename1 `exec_block n ctx' bb' v = OK te` >>
  `~se.vs_halted /\ ~te.vs_halted` by metis_tac[venomExecProofsTheory.exec_block_OK_not_halted] >>
  qpat_x_assum `_ ==> !s t. _` mp_tac >>
  impl_tac >- (simp[] >- first_assum ACCEPT_TAC >>
    rpt strip_tac >> qpat_x_assum `!bb bb' s1 t1 fuel. _` irule >>
    simp[] >> decide_tac) >>
  disch_then (qspecl_then [`se`,`te`] mp_tac) >> simp[] >> strip_tac >>
  qexists_tac `extra` >> pure_once_rewrite_tac[gas_events_blocks_def,run_blocks_def] >>
  fs[Abbr`u`,Abbr`v`,APPEND_ASSOC]
QED

Resume gas_events_blocks_aligned[halt]:
  gvs[] >> qexists_tac `[]` >> pure_once_rewrite_tac[gas_events_blocks_def,run_blocks_def] >>
  fs[Abbr`u`,Abbr`v`]
QED

Resume gas_events_blocks_aligned[intret]:
  gvs[] >> qexists_tac `[]` >> pure_once_rewrite_tac[gas_events_blocks_def,run_blocks_def] >>
  fs[Abbr`u`,Abbr`v`]
QED

Resume gas_events_blocks_aligned[abort]:
  pure_once_rewrite_tac[gas_events_blocks_def,run_blocks_def] >> simp[] >>
  qexists_tac `extra ++ (case exec_block n ctx' bb' v of
       OK z => if z.vs_halted then [] else gas_events_blocks n ctx' fn' z | _ => [])` >>
  fs[Abbr`u`,Abbr`v`,APPEND_ASSOC]
QED

Resume gas_events_blocks_aligned[error]:
  pure_once_rewrite_tac[gas_events_blocks_def,run_blocks_def] >> simp[] >>
  qexists_tac `extra ++ (case exec_block n ctx' bb' v of
       OK z => if z.vs_halted then [] else gas_events_blocks n ctx' fn' z | _ => [])` >>
  fs[Abbr`u`,Abbr`v`,APPEND_ASSOC]
QED
Finalise gas_events_blocks_aligned

(* A held visit ends its frame: from a state in a decode-abort prefix or at
   a revert forwarding, the rest of the block emits no gas event and its run
   ends in Abort or Error: not OK, Halt or IntRet.  Source-side and by
   opcode: the windows hold no GAS, INVOKE or terminator but the REVERT
   (decode_window_opcode_facts for the reads and ASSERT,
   decode_opcode_silent for the rest) and end at a failing ASSERT
   (pure_decode_run_def) or at the REVERT. *)
Theorem held_visit_silent_block:
  decode_abort_prefix_at bb s \/ revert_forward_at bb s.vs_inst_idx ==>
  gas_events_block fuel ctx owner bb s = [] /\
  (!u. exec_block fuel ctx bb s <> OK u /\ exec_block fuel ctx bb s <> Halt u) /\
  !a u. exec_block fuel ctx bb s <> IntRet a u
Proof
  cheat
QED

(* The same at the function's current block: held_visit_silent_block with
   in_decode_abort_prefix_def and in_revert_forward_def. *)
Theorem held_visit_silent:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  (in_decode_abort_prefix fn s \/ in_revert_forward fn s) ==>
  gas_events_block fuel ctx fn.fn_name bb s = [] /\
  (!u. exec_block fuel ctx bb s <> OK u /\ exec_block fuel ctx bb s <> Halt u) /\
  !a u. exec_block fuel ctx bb s <> IntRet a u
Proof
  cheat
QED

(* The block's events replayed up to the source's first held visit, the
   source bb run under ctx and the target bb' under ctx'.  Each step row is
   asked only at the cursor's instruction pair, at a source state that is
   not held, and gives the relation at the next cursor; an OK end of the
   block is related by the block-start relation Rb.  The terminator x is
   paired with x' behind the silent insert ins (Mem2Var's MSTORE before a
   promoted RETURN, else []).  At a held visit held_visit_silent_block
   leaves nothing to replay.  Supplier: induction on the instructions
   left. *)
Theorem gas_events_block_held_prefix:
  bb.bb_instructions = xs ++ [x] /\ bb'.bb_instructions = xs' ++ ins ++ [x'] /\
  LIST_REL A xs xs' /\
  (!i i' u v. A i i' /\ Rs u v /\ u.vs_inst_idx < LENGTH xs /\
     get_instruction bb u.vs_inst_idx = SOME i /\
     get_instruction bb' v.vs_inst_idx = SOME i' /\
     ~decode_abort_prefix_at bb u /\ ~revert_forward_at bb u.vs_inst_idx ==>
     ~is_terminator i'.inst_opcode /\ ~is_terminator i.inst_opcode /\
     ?extra.
       gas_events_step fuel ctx' owner i' v =
         gas_events_step fuel ctx owner i u ++ extra /\
       case step_inst fuel ctx i u of
         OK u' => extra = [] /\ ?v'. step_inst fuel ctx' i' v = OK v' /\
           Rs (u' with vs_inst_idx := SUC u.vs_inst_idx)
              (v' with vs_inst_idx := SUC v.vs_inst_idx)
       | Halt u' => extra = [] /\ ?v'. step_inst fuel ctx' i' v = Halt v' /\ Rf u' v'
       | IntRet a u' =>
           extra = [] /\ ?v'. step_inst fuel ctx' i' v = IntRet a v' /\ Rr a u' v'
       | _ => T) /\
  (!u v. Rs u v /\ u.vs_inst_idx = LENGTH xs /\
     ~decode_abort_prefix_at bb u /\ ~revert_forward_at bb u.vs_inst_idx ==>
     ^(blk_events_in ``ctx:venom_context`` ``ctx':venom_context``
         ``Rb:venom_state -> venom_state -> bool``
         ``bb:basic_block`` ``bb':basic_block`` ``u:venom_state`` ``v:venom_state``)) /\
  (!u v. Rs u v ==> v.vs_inst_idx = u.vs_inst_idx) ==>
  !s t. Rs s t /\ s.vs_inst_idx <= LENGTH xs ==>
    ^(blk_events_in ``ctx:venom_context`` ``ctx':venom_context``
         ``Rb:venom_state -> venom_state -> bool``
        ``bb:basic_block`` ``bb':basic_block`` ``s:venom_state`` ``t:venom_state``)
Proof
  strip_tac >> gen_tac >>
  measureInduct_on `LENGTH xs - s.vs_inst_idx` >> rpt strip_tac >>
  Cases_on `decode_abort_prefix_at bb s \/ revert_forward_at bb s.vs_inst_idx`
  >- (mp_tac (Q.INST [`ctx` |-> `ctx`, `owner` |-> `owner`,
                     `fuel` |-> `fuel`] held_visit_silent_block) >>
      simp[] >> strip_tac >>
      Cases_on `exec_block fuel ctx bb s` >> gvs[]) >>
  Cases_on `s.vs_inst_idx = LENGTH xs`
  >- (first_x_assum (qspecl_then [`s`,`t`] mp_tac) >> gvs[]) >>
  `s.vs_inst_idx < LENGTH xs /\ t.vs_inst_idx = s.vs_inst_idx` by metis_tac[arithmeticTheory.LESS_OR_EQ] >>
  `?i i'. A i i' /\ get_instruction bb s.vs_inst_idx = SOME i /\
                    get_instruction bb' t.vs_inst_idx = SOME i'` by
    (qexistsl_tac [`EL s.vs_inst_idx xs`, `EL s.vs_inst_idx xs'`] >>
     fs[LIST_REL_EL_EQN,get_instruction_def,EL_APPEND_EQN]) >>
  first_x_assum (qspecl_then [`i`,`i'`,`s`,`t`] mp_tac) >> simp[] >> strip_tac >>
  Cases_on `step_inst fuel ctx i s`
  >- suspend "ok"
  >- suspend "halt"
  >- suspend "abort"
  >- suspend "intret"
  >> suspend "error"
QED

Resume gas_events_block_held_prefix[ok]:
  gvs[] >> rename1 `step_inst fuel ctx i s = OK u` >>
  rename1 `step_inst fuel ctx' i' t = OK v` >>
  `t.vs_inst_idx = s.vs_inst_idx` by metis_tac[] >>
  qpat_x_assum `!y. _ ==> !s''. _`
    (qspec_then `SUC s.vs_inst_idx` mp_tac) >>
  impl_tac >- decide_tac >>
  disch_then (qspec_then `u with vs_inst_idx := SUC s.vs_inst_idx` mp_tac) >>
  simp[] >>
  disch_then (qspec_then `v with vs_inst_idx := SUC s.vs_inst_idx` mp_tac) >>
  simp[] >> strip_tac >>
  qexists_tac `extra` >> pure_once_rewrite_tac[gas_events_block_def,exec_block_def] >>
  simp[APPEND_ASSOC]
QED

Resume gas_events_block_held_prefix[halt]:
  gvs[] >> qexists_tac `[]` >>
  pure_once_rewrite_tac[gas_events_block_def,exec_block_def] >> simp[]
QED

Resume gas_events_block_held_prefix[intret]:
  gvs[] >> qexists_tac `[]` >>
  pure_once_rewrite_tac[gas_events_block_def,exec_block_def] >> simp[]
QED

Resume gas_events_block_held_prefix[abort]:
  gvs[] >> pure_once_rewrite_tac[gas_events_block_def,exec_block_def] >> simp[] >>
  qexists_tac `extra ++ (case step_inst fuel ctx' i' t of
    OK u => gas_events_block fuel ctx' owner bb' (u with vs_inst_idx := SUC t.vs_inst_idx)
    | _ => [])` >> simp[APPEND_ASSOC]
QED

Resume gas_events_block_held_prefix[error]:
  gvs[] >> pure_once_rewrite_tac[gas_events_block_def,exec_block_def] >> simp[] >>
  qexists_tac `extra ++ (case step_inst fuel ctx' i' t of
    OK u => gas_events_block fuel ctx' owner bb' (u with vs_inst_idx := SUC t.vs_inst_idx)
    | _ => [])` >> simp[APPEND_ASSOC]
QED
Finalise gas_events_block_held_prefix
