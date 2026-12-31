(* Scratch, statements only: the invariant of the one-induction fold through
   walk positions 23 to 37, the hand-off texts it lands on, the fold's return
   case, the level caller's call entry and the call case's entry part.
   Row q is the caller at position q: 23 to 37 are bridged callers, 38 is the
   hand-off's real target.  The fold_ hand-off texts are trial siblings of
   o2FmpLoweringHandoffDefs.  Every Theorem is admitted. *)
Theory o2FoldTrialScratch
Ancestors
  o2FmpLoweringHandoffDefs fmpStageRel o1LowerDloadRelocationKernel
  o1LowerDloadShared ptrDiscipline contextCodegenRel dftGasFromListTraceDefs
  o1PassContract o1PassLift unitShapeDefs venomWf
  o2MiddleStretchDefs gasEventPadding gasCount gasEvents
  taintAgreeReadWindow o2PtrRow concretizeAnalysisImportedDemand
  venomExecSemantics venomInst venomState finite_map pred_set list

(* A word tied through the hand-off's own map, or through the second map ps
   from a level site to its placed base. *)
Definition fold_value_rel_def:
  fold_value_rel (ps : (num # num) |-> (num # num # num)) sm
    (h : (num # num) option) m (x:bytes32) y <=>
    fmp_value_rel sm h m x y \/ ld_value_agree ps h m x y
End

Definition fold_memory_agree_def:
  fold_memory_agree lo0 (ps : (num # num) |-> (num # num # num)) sm ceil
    mask m m' <=>
    ld_memory_agree (fmp_ld_sites sm) (MIN lo0 ceil) mask m m' /\
    ld_memory_agree ps 0 mask m m'
End

(* The sites of ps, the lines s1 to s7 in order; W holds the bytes the callee
   may use. *)
Definition fold_sites_ok_def:
  fold_sites_ok lo0 nxt (W : num -> bool)
    (ps : (num # num) |-> (num # num # num)) <=>
    (!id b c n. FLOOKUP ps id = SOME (b,c,n) ==>
       0 < n /\ id = (b,n) /\ lo0 <= b /\ b + n <= nxt /\ lo0 <= c /\
       (!j. j < n ==> c + j NOTIN W)) /\
    (!id b c n jd d e w.
       FLOOKUP ps id = SOME (b,c,n) /\ FLOOKUP ps jd = SOME (d,e,w) /\
       id <> jd ==>
       (b + n <= d \/ d + w <= b) /\ (c + n <= e \/ e + w <= c))
End

(* fmp_stretch_entry_def with fold_value_rel, fold_sites_ok and
   fold_memory_agree. *)
Definition fold_stretch_entry_def:
  fold_stretch_entry D X vs vs' fmp eom lo0 W sm ps lo stk PG G tn p fl
    g g' ei s t <=>
    let fmp0 = w2n vs'.vs_initial_fmp in
    let raw0 = w2n fmp in
    let n = LENGTH (fn_user_param_insts g) in
      (vs.vs_gas_readings = p ++ s.vs_gas_readings \/
       s.vs_gas_readings = [] /\ isPREFIX vs.vs_gas_readings p /\
       EVERY ($= 0w) (DROP (LENGTH vs.vs_gas_readings) p)) /\
      (!gs. ?stk_gs. stack_gas_variant stk stk_gs /\
             frame_reachable F (vs with vs_gas_readings := p ++ gs) X stk_gs
               PG G tn g ei (s with vs_gas_readings := gs)) /\
      active_inst g ei s /\
      fn_entry_state g s /\ fn_entry_state g' t /\
      w2n t.vs_initial_fmp = fmp0 /\
      (fn_is_context_entry X g ==> lo = fmp0) /\
      n <= LENGTH s.vs_params /\ n <= LENGTH t.vs_params /\
      (~fn_is_context_entry X g ==> LENGTH s.vs_params = n) /\
      (fn_is_context_entry X g ==> s.vs_params = t.vs_params) /\
      (!k. k < n ==>
           fold_value_rel ps sm (if k < LENGTH PG then EL k PG else NONE) {}
             (EL k s.vs_params) (EL k t.vs_params)) /\
      (fmp_sig_flag (\sig. sig.fms_has_fmp_param) g' ==>
         n < LENGTH t.vs_params /\ EL n t.vs_params = n2w lo) /\
      (fmp_sig_flag (\sig. sig.fms_has_fmp_param) g' ==> fl <> NONE) /\
      fmp_frontier_rel (case fl of NONE => fmp0 | SOME seed => seed)
        raw0 lo s.vs_fmp /\
      fmp_stretch_floor sm raw0 lo eom stk s.vs_fmp fl /\
      (!seed. fl = SOME seed ==> fmp0 <= seed) /\
      fold_sites_ok lo0 s.vs_alloca_next W ps /\
      fold_memory_agree lo0 ps sm (fmp_memory_ceiling eom fl)
        tn.t_mem s.vs_memory t.vs_memory /\
      ld_shared_agree D s.vs_call_ctx.cc_address tn
        (s with vs_gas_readings := t.vs_gas_readings) t /\
      s.vs_returndata = t.vs_returndata /\
      s.vs_call_ctx = t.vs_call_ctx /\ s.vs_tx_ctx = t.vs_tx_ctx /\
      s.vs_block_ctx = t.vs_block_ctx /\ s.vs_labels = t.vs_labels /\
      s.vs_data_section = t.vs_data_section /\ s.vs_code = t.vs_code /\
      s.vs_prev_hashes = t.vs_prev_hashes
End

Definition fold_stretch_res_def:
  fold_stretch_res D X vr eom lo0 sm ps fl stk g r r' <=>
    case (r, r') of
      (IntRet ir se, IntRet jr te) =>
        ?ri stk1 PG1 G1 tn1.
          ri.inst_opcode = RET /\ active_inst g ri se /\
          stack_gas_variant stk stk1 /\
          frame_reachable F vr X stk1 PG1 G1 tn1 g ri se /\
          jr.iret_values = ir.iret_values /\
          ir.iret_adopt_fmp = NONE /\ jr.iret_adopt_fmp = NONE /\
          fold_memory_agree lo0 ps sm (fmp_memory_ceiling eom fl)
            tn1.t_mem se.vs_memory te.vs_memory /\
          ld_shared_agree D se.vs_call_ctx.cc_address tn1 se te /\
          se.vs_returndata = te.vs_returndata
    | (Halt se, Halt te) => dead_result_rel D r r'
    | (Abort ab se, Abort ab' te) =>
        ab' = ab /\ se.vs_returndata = te.vs_returndata /\
        LIST_REL (request_agree_except D) se.vs_requests te.vs_requests
    | _ => F
End

Definition fold_stretch_fn_rel_def:
  fold_stretch_fn_rel del X X' vs' fmp eom lo0 W g g' <=>
    let N = (\r. (?ir u. r = IntRet ir u) \/ (?u. r = Halt u)) in
    !gs sm ps lo stk PG G tn p fl ei s t D.
      fmp_stretch_root D X X' vs' fmp eom gs /\
      fold_stretch_entry D X (fmp_src_root vs' fmp gs) vs' fmp eom lo0 W
        sm ps lo stk PG G tn p fl g g' ei s t /\
      (!fuel. gas_event_pad del (gas_events_blocks fuel X g s)
                s.vs_gas_readings t.vs_gas_readings) /\
      (!fuel. N (run_blocks fuel X g s) ==>
         DROP (gas_count_blocks fuel X g s) s.vs_gas_readings =
         DROP (LENGTH (FILTER (\e. ~del e) (gas_events_blocks fuel X g s)))
           t.vs_gas_readings) ==>
      runs_rel
        (fold_stretch_res D X (fmp_src_root vs' fmp (p ++ s.vs_gas_readings))
           eom lo0 sm ps fl stk g)
        (\fuel. run_blocks fuel X g s)
        (\fuel. run_blocks fuel X' g' t) /\
      (!fuel fuel'. N (run_blocks fuel X g s) /\ N (run_blocks fuel' X' g' t) ==>
         gas_events_blocks fuel' X' g' t =
           FILTER (\e. ~del e) (gas_events_blocks fuel X g s)) /\
      (!fuel. ?fuel' extra.
         gas_events_blocks fuel' X' g' t =
           FILTER (\e. ~del e) (gas_events_blocks fuel X g s) ++ extra)
End

Definition fold_callee_summary_def:
  fold_callee_summary del X X' vs' fmp eom lo0 W g g' <=>
    LENGTH (fn_user_param_insts g') = LENGTH (fn_user_param_insts g) /\
    (?sig. g'.fn_fmp_signature = SOME sig /\ ~sig.fms_publishes) /\
    fold_stretch_fn_rel del X X' vs' fmp eom lo0 W g g'
End

(* One row's caller at a matched point.
   fr_prov: the bridged run's own record map.
   fr_taint: the level record under which this row's tie is read.  It is kept
     per row because each summary binds its own end record.
   fr_sites: the hand-off's own map, level site to address and site id.
   fr_placed: level site to this row's base of it, sites of saved frames
     included. *)
Datatype:
  fold_row = <| fr_inst : instruction; fr_state : venom_state;
                fr_prov : string |-> (num # num); fr_taint : taint;
                fr_sites : (num # num) |-> (num # num);
                fr_placed : (num # num) |-> (num # num # num) |>
End

(* The tie of one row to the level caller s at instruction ei. *)
Definition fold_row_tie_def:
  fold_row_tie D lo0 ceil ei s r <=>
    (r.fr_inst.inst_opcode = INVOKE <=> ei.inst_opcode = INVOKE) /\
    (r.fr_inst.inst_opcode = RET <=> ei.inst_opcode = RET) /\
    (ei.inst_opcode = RET ==>
       eval_operands r.fr_inst.inst_operands r.fr_state =
       eval_operands ei.inst_operands s) /\
    fold_memory_agree lo0 r.fr_placed r.fr_sites ceil r.fr_taint.t_mem
      s.vs_memory r.fr_state.vs_memory /\
    ld_shared_agree D s.vs_call_ctx.cc_address r.fr_taint
      (s with vs_gas_readings := r.fr_state.vs_gas_readings) r.fr_state /\
    s.vs_returndata = r.fr_state.vs_returndata /\
    s.vs_call_ctx = r.fr_state.vs_call_ctx /\
    s.vs_tx_ctx = r.fr_state.vs_tx_ctx /\
    s.vs_block_ctx = r.fr_state.vs_block_ctx /\
    s.vs_labels = r.fr_state.vs_labels /\
    s.vs_data_section = r.fr_state.vs_data_section /\
    s.vs_code = r.fr_state.vs_code /\
    s.vs_prev_hashes = r.fr_state.vs_prev_hashes
End

(* The words of a matched call at a bridged row: clean at the level, tied
   through the row's two maps, with the two record maps tied operand by
   operand.  A placed site has the row's own record, or none once no site is
   recorded there. *)
Definition fold_call_words_def:
  fold_call_words G ei s r <=>
    !nm ops. decode_invoke ei = SOME (nm,ops) ==>
      ?rops args rargs.
        decode_invoke r.fr_inst = SOME (nm,rops) /\ LENGTH rops = LENGTH ops /\
        eval_operands ops s = SOME args /\
        eval_operands rops r.fr_state = SOME rargs /\
        !k. k < LENGTH ops ==>
          op_taint r.fr_taint (EL k ops) = {} /\
          fold_value_rel r.fr_placed r.fr_sites (op_prov G (EL k ops)) {}
            (EL k args) (EL k rargs) /\
          (op_prov G (EL k ops) = NONE ==>
             op_prov r.fr_prov (EL k rops) = NONE) /\
          (!b z c id.
             op_prov G (EL k ops) = SOME (b,z) /\
             FLOOKUP r.fr_sites (b,z) = SOME (c,id) ==>
             op_prov r.fr_prov (EL k rops) = SOME (c,z)) /\
          (!id b c n.
             op_prov G (EL k ops) = SOME id /\
             FLOOKUP r.fr_placed id = SOME (b,c,n) ==>
             op_prov r.fr_prov (EL k rops) IN {NONE; SOME (c,n)})
End

(* The chain at a matched point of function g.  s is the level caller, reached
   in X for every gas filling under each row's record; vr is the level root and
   pfx the readings used before this point.  es and n are the level events and
   their count since the entry of g, rs0 and rt0 the entry readings of the
   level and of the target.  R p relates row p to row p + 1: the 14 band
   passes at 23 to 36, the hand-off at 37.  lo0, W, sm, ps, fl and fmp0 are
   those of g's own entry clause: its sites line is carried to s, and each
   placed site of the target is one of ps or a current allocation of s. *)
Definition fold_chain_inv_def:
  fold_chain_inv del form R D X vr eom lo0 W sm ps fl fmp0 PG stk pfx G g ei s
                 rs0 rt0 es n rows <=>
    active_inst g ei s /\
    vr.vs_gas_readings = pfx ++ s.vs_gas_readings /\
    s.vs_gas_readings = DROP n rs0 /\
    (rows 38).fr_state.vs_gas_readings =
      DROP (LENGTH (FILTER (\e. ~del e) es)) rt0 /\
    (!q. 23 <= q /\ q <= 38 ==>
       active_inst (form q g) (rows q).fr_inst (rows q).fr_state /\
       (!gs. ?stk_gs.
          stack_gas_variant stk stk_gs /\
          frame_reachable F (vr with vs_gas_readings := pfx ++ gs) X stk_gs
            PG G (rows q).fr_taint g ei (s with vs_gas_readings := gs)) /\
       fold_row_tie D lo0 (fmp_memory_ceiling eom fl) ei s (rows q)) /\
    (!q. 23 <= q /\ q <= 37 ==> fold_call_words G ei s (rows q)) /\
    (!p. 23 <= p /\ p <= 37 ==> R p (rows p) (rows (p + 1))) /\
    w2n (rows 38).fr_state.vs_initial_fmp = fmp0 /\
    fmp_ld_sites sm SUBMAP fmp_ld_sites (rows 38).fr_sites /\
    ps SUBMAP (rows 38).fr_placed /\
    fold_sites_ok lo0 s.vs_alloca_next W ps /\
    (!id b c n. FLOOKUP (rows 38).fr_placed id = SOME (b,c,n) ==>
       id = (b,n) /\
       (id IN FDOM ps \/ ?aid. FLOOKUP s.vs_allocas aid = SOME (b,n)))
End

(* The return case.  The readings line is the entry clause's own count line at
   the returning level run. *)
Theorem fold_chain_ret:
  fold_chain_inv del form R D X vr eom lo0 Wg sm ps fl fmp0 PG stk pfx G g ri s
                 rs0 rt0 es n rows /\
  ri.inst_opcode = RET /\ step_inst k X ri s = IntRet ir se /\
  DROP n rs0 = DROP (LENGTH (FILTER (\e. ~del e) es)) rt0 ==>
  ?jr te.
    step_inst k X' (rows 38).fr_inst (rows 38).fr_state = IntRet jr te /\
    fold_stretch_res D X vr eom lo0 sm ps fl stk g (IntRet ir se) (IntRet jr te)
Proof
  cheat
QED

(* The level call: any argument words and any caller state give the callee
   entry.  The function's shape alone supplies both conditions, a first block
   and no PHI in it. *)
Theorem fold_level_call_entry:
  wf_function callee /\ first_block_no_phi callee ==>
  ?cs i.
    setup_callee callee args s = SOME cs /\
    enters_block callee cs cs /\ active_inst callee i cs
Proof
  cheat
QED

(* The call case's entry part.  Wc is the callee's recorded bytes at position
   36.  psc keeps ps and adds the current sites whose allocation is live there
   at the call; al, the allocation of a level site, is left open.  STOPPED on
   the last three hypotheses: no field of the invariant gives them, and no
   printed text ties a level site to its placed position. *)
Theorem fold_chain_call_entry:
  fold_chain_inv del form R D X vr eom lo0 Wg sm ps fl
                 (w2n vs'.vs_initial_fmp) PG stk pfx G g ei s
                 rs0 rt0 es n rows /\
  ei.inst_opcode = INVOKE /\ decode_invoke ei = SOME (nm,ops) /\
  eval_operands ops s = SOME args /\
  lookup_function nm X.ctx_functions = SOME callee /\
  lookup_function nm Xf.ctx_functions = SOME callee' /\
  (* the level context and its root *)
  ctx_invoke_param_arity_ok X /\ ~fn_is_context_entry X callee /\
  wf_function callee /\ first_block_no_phi callee /\
  ~NULL callee'.fn_blocks /\ ptr_discipline_of F o2_ptr_ok lo0 X vr /\
  (* the call clause of the hand-off's row relation, position 37 *)
  decode_invoke (rows 38).fr_inst = SOME (nm,tops) /\
  eval_operands tops (rows 38).fr_state = SOME targs /\
  LENGTH ops <= LENGTH targs /\
  (!k. k < LENGTH ops ==>
       fold_value_rel (rows 38).fr_placed smc (op_prov G (EL k ops)) {}
         (EL k args) (EL k targs)) /\
  (fmp_sig_flag (\sig. sig.fms_has_fmp_param) callee' ==>
     LENGTH ops < LENGTH targs /\ EL (LENGTH ops) targs = n2w lo /\
     flc <> NONE) /\
  fmp_ld_sites smc SUBMAP fmp_ld_sites (rows 38).fr_sites /\
  (fl = NONE \/ flc = fl) /\
  fmp_frontier_rel
    (case flc of NONE => w2n vs'.vs_initial_fmp | SOME seed => seed)
    (w2n fmp) lo s.vs_fmp /\
  fmp_stretch_floor smc (w2n fmp) lo eom (fr::stk) s.vs_fmp flc /\
  (!seed. flc = SOME seed ==> w2n vs'.vs_initial_fmp <= seed) /\
  (* the terms *)
  fr = <|cf_fn := g; cf_inst := ei; cf_state := s; cf_params := PG;
         cf_prov := G; cf_tvar := (rows 38).fr_taint.t_var|> /\
  Wc = {i | ?a p z. MEM (a,p,z) (callee_mems_used cctx nm) /\
                    p <= i /\ i < p + z} /\
  psc = FUNION ps (DRESTRICT (rows 38).fr_placed
    {id | 0 < SND id /\
          ?l. FLOOKUP (context_mem_livesets
                         (concretize_memloc_fuel (form 36 g)) cctx (form 36 g)
                         bpr (cfg_analyze (form 36 g))) (al id) = SOME l /\
              MEM ((rows 36).fr_state.vs_current_bb,
                   (rows 36).fr_state.vs_inst_idx) l}) /\
  (* the stop: a placed site passed at the call is kept in psc; s4 and s5; the
     placed half of s7 *)
  (!k id. k < LENGTH ops /\ op_prov G (EL k ops) = SOME id /\
          id IN FDOM (rows 38).fr_placed ==> id IN FDOM psc) /\
  (!id b c n. FLOOKUP psc id = SOME (b,c,n) ==>
     lo0 <= c /\ !j. j < n ==> c + j NOTIN Wc) /\
  (!id b c n jd d e w.
     FLOOKUP psc id = SOME (b,c,n) /\ FLOOKUP psc jd = SOME (d,e,w) /\
     id <> jd ==>
     c + n <= e \/ e + w <= c) ==>
  ?cs ct i.
    setup_callee callee args s = SOME cs /\
    setup_callee callee' targs (rows 38).fr_state = SOME ct /\
    fold_stretch_entry D X vr vs' fmp eom lo0 Wc smc psc lo (fr::stk)
      (MAP (op_prov G) ops) FEMPTY
      ((rows 38).fr_taint with t_var := FEMPTY) pfx flc callee callee' i cs ct
Proof
  cheat
QED

val () = app (fn (name, th) =>
    print ("HEADER " ^ name ^ "\n" ^ term_to_string (concl th) ^ "\n"))
  [("fold_value_rel_def", fold_value_rel_def),
   ("fold_memory_agree_def", fold_memory_agree_def),
   ("fold_sites_ok_def", fold_sites_ok_def),
   ("fold_stretch_entry_def", fold_stretch_entry_def),
   ("fold_stretch_res_def", fold_stretch_res_def),
   ("fold_stretch_fn_rel_def", fold_stretch_fn_rel_def),
   ("fold_callee_summary_def", fold_callee_summary_def),
   ("fold_row_tie_def", fold_row_tie_def),
   ("fold_call_words_def", fold_call_words_def),
   ("fold_chain_inv_def", fold_chain_inv_def),
   ("fold_chain_ret", fold_chain_ret),
   ("fold_level_call_entry", fold_level_call_entry),
   ("fold_chain_call_entry", fold_chain_call_entry)];
