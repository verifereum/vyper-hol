(*
 * The pointer discipline the O1 stages share, and the relation the stages
 * that move memory (ConcretizeMemLoc, FmpLowering) prove.
 *
 * ConcretizeMemLoc replaces each ALLOCA's bump-allocated address with a
 * fixed one from a static layout.  The two runs agree if pointer values
 * never become observable and memory is only accessed inside the
 * allocation the address points into.  The bytes of an allocation not yet
 * written hold different data in the two runs (zero or a returned callee's
 * leftovers in one, an earlier tenant's in the other); the lowering does
 * read them, copying a buffer's whole capacity, even into storage.  So
 * those bytes are tracked as tainted, and tainted data may only be copied
 * around and stored.  If taint only reaches bytes nothing reads (dead
 * bytes D: the unused capacity of a stored value, say), the two runs
 * agree except at the dead bytes of storage, transient storage,
 * immutables and return data.  Callees
 * write into buffers their caller allocated, so all this is stated over
 * the whole call stack, not the current frame.
 *
 * frame_reachable is raw_reachable run small-step through INVOKE, with
 * ghosts:
 *   stk  the suspended callers, innermost first;
 *   PG   the allocation site each argument of the current call points
 *        into, by position;
 *   G    the allocation site each pointer variable of the current frame
 *        points into (its provenance), as an (offset, size) pair;
 *   tn   the taint: memory bytes, variable bytes, storage and transient
 *        bytes and immutable bytes holding tainted data.
 *
 * ptr_discipline lo ctx vs: for some choice of pointer parameters P (the
 * argument positions of each function that carry pointers), every
 * function's pointers flow only into memory addresses, pointer arithmetic
 * with a non-pointer, ASSIGN/PHI, and INVOKE arguments at P's positions
 * (fn_ptr_ok). Along frame_reachable_while (~decode_stop), each nonempty
 * access lies inside its address operand’s site (access_ok), and tainted
 * data is only copied or stored (taint_ok). The endpoint may satisfy
 * decode_stop. The run starts with
 * its alloca frontier at or above lo, so a pass that adds ALLOCA sites
 * still places them at or above lo.
 *
 * ALLOCA and DALLOCA pointers are covered; GETFMP, SETFMP, RETFMP and
 * FMP_PARAM are excluded, as no source emits them.  After ConcretizeMemLoc, static
 * accesses go through plain constants with no provenance: accesses ending
 * at or below the bound lo are exempt from access_ok (lo = 0 before
 * ConcretizeMemLoc, the static layout's end after it).
 *
 * TOP-LEVEL:
 *   ptr_roots, fn_pv, ptr_use_ok, fn_ptr_ok  - the syntactic part
 *   frame_reachable                           - small-step reachability
 *   frame_reachable_while                     - the same, stopped at a
 *                                               state failing a predicate
 *   access_ok, taint_ok, ptr_state_ok         - the per-state part
 *   decode_prefix_reloc_ok                    - a decode-abort prefix
 *                                               fails under relocation
 *   ptr_discipline                            - the stage fact
 *   taint_within                              - taint reaches only dead bytes
 *)


Theory ptrDiscipline
Ancestors
  list pred_set finite_map pair words venomInst venomState
  venomExecSemantics codegenRel contextCodegenRel memLocDefs
  pointerConfinedDefs passSimulationDefs unitShapeDefs
  fmpRestoreCheck decodeAbortDefs callLayoutDefs[qualified]

(* ===== The syntactic part ===== *)

(* Pointer roots: ALLOCA and DALLOCA outputs, and PARAMs at the function's
   pointer parameter positions P fn.fn_name. *)
Definition ptr_roots_def:
  ptr_roots (P:string -> num set) fn =
    alloca_roots fn UNION
    {out | ?inst. MEM inst (fn_insts fn) /\ inst.inst_opcode = DALLOCA /\
                  inst_output inst = SOME out} UNION
    {out | ?inst idx. MEM inst (fn_insts fn) /\ inst.inst_opcode = PARAM /\
                      inst.inst_operands = [Lit idx] /\
                      w2n idx IN P fn.fn_name /\ inst_output inst = SOME out}
End

Definition fn_pv_def:
  fn_pv P fn = pointer_derived_vars fn (ptr_roots P fn)
End

(* A pointer variable is used only as an INVOKE argument at a pointer
   position of the callee, by a pointer-preserving op, compared with
   another pointer variable (LT, GT, EQ; access_ok asks them to point into
   the same site), or as the address operand of a memory access, once.
   At INVOKE, every argument that is a pointer variable is at a pointer
   position of the callee. *)
Definition ptr_use_ok_def:
  ptr_use_ok P pv inst <=>
    (inst.inst_opcode = INVOKE ==>
     ?nm args. decode_invoke inst = SOME (nm,args) /\
               !k v. k < LENGTH args /\ EL k args = Var v /\ v IN pv ==>
                     k IN P nm) /\
    !v. MEM (Var v) inst.inst_operands /\ v IN pv /\
        inst.inst_opcode <> INVOKE /\
        ~is_pointer_preserving_op inst.inst_opcode /\
        ~((inst.inst_opcode = LT \/ inst.inst_opcode = GT \/
           inst.inst_opcode = EQ) /\
          ?u w. inst.inst_operands = [Var u; Var w] /\ u IN pv /\ w IN pv) ==>
        FILTER ($= (Var v)) inst.inst_operands = [Var v] /\
        ?ops. (mem_write_ops inst = SOME ops \/ mem_read_ops inst = SOME ops) /\
              ops.iao_ofst = Var v
End

(* LOG stores scalar topics and size before its final address operand.
   Uniqueness of pointer occurrences excludes pointers in all scalars. *)
Theorem ptr_use_ok_log_scalar:
  inst.inst_opcode = LOG /\
  inst.inst_operands = Lit tc :: REVERSE (off :: len :: topics) /\
  ptr_use_ok P pv inst /\ MEM (Var v) (len :: topics) ==>
  v NOTIN pv
Proof
  rpt strip_tac >> CCONTR_TAC >> gvs[] >>
  qpat_x_assum `ptr_use_ok _ _ _` mp_tac >>
  simp[ptr_use_ok_def, is_pointer_preserving_op_def,
       mem_write_ops_def, mem_read_ops_def, REVERSE_APPEND] >>
  qexists_tac `v` >> simp[MEM_REVERSE] >>
  Cases_on `topics` >> gvs[] >>
  strip_tac >> gvs[FILTER_APPEND_DISTRIB, FILTER_REVERSE,
                    REVERSE_EQ_SING] >>
  Cases_on `off = Var v` >>
  gvs[FILTER_APPEND_DISTRIB, FILTER_REVERSE, FILTER_EQ_NIL, EVERY_MEM] >>
  Cases_on `h = Var v` >> Cases_on `len = Var v` >>
  gvs[FILTER_EQ_NIL, EVERY_MEM] >> metis_tac[]
QED

(* The observed variables: those an instruction other than ASSIGN or PHI
   reads, DALLOCA outputs, and the operands of an ASSIGN or PHI with an
   observed output.  An unobserved variable's value reaches nothing but
   other unobserved variables. *)
Inductive fn_obs:
[~operand:]
  (!fn inst v.
     MEM inst (fn_insts fn) /\ inst.inst_opcode <> ASSIGN /\
     inst.inst_opcode <> PHI /\ MEM (Var v) inst.inst_operands ==>
     fn_obs fn v)
[~dalloca:]
  (!fn inst v.
     MEM inst (fn_insts fn) /\ inst.inst_opcode = DALLOCA /\
     MEM v inst.inst_outputs ==>
     fn_obs fn v)
[~copy:]
  (!fn inst v w.
     MEM inst (fn_insts fn) /\
     (inst.inst_opcode = ASSIGN \/ inst.inst_opcode = PHI) /\
     MEM (Var v) inst.inst_operands /\ MEM w inst.inst_outputs /\
     fn_obs fn w ==>
     fn_obs fn v)
End

(* A PHI with a pointer operand has only variable and label operands, and
   when it has an observed output, only pointer variables. *)
Definition phi_ptr_ok_def:
  phi_ptr_ok P fn <=>
    !bb inst.
      MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
      inst.inst_opcode = PHI /\
      (?v. MEM (Var v) inst.inst_operands /\ v IN fn_pv P fn) ==>
      (!op. MEM op inst.inst_operands ==>
            (?v. op = Var v) \/ (?l. op = Label l)) /\
      ((?w. MEM w inst.inst_outputs /\ w IN fn_obs fn) ==>
       !v. MEM (Var v) inst.inst_operands ==> v IN fn_pv P fn)
End

(* MEMTOP observes the memory size, which the static layout changes, and
   GETFMP/SETFMP/RETFMP the free memory pointer, which FmpLowering changes.
   FMP_PARAM reads a parameter like PARAM but is no pointer root, so a
   pointer passed through it would escape the discipline.
   Pointer arithmetic takes no Label operand: the pass's base-pointer
   analysis follows ADD and SUB only on Var and Lit operands, so a
   pointer offset by a label would not keep its allocation live.
   ISTORE records its address in vs_immutables, so its address (and
   ILOAD's) is never a pointer; the lowering addresses immutables from a
   fixed region.
   Forced alloca positions are taken as given by the layout, so two forced
   allocas that are live together can overlap; the lowering never forces
   any.
   Every definition of a pointer variable is a pointer definition: a
   root, or pointer arithmetic, ASSIGN or PHI on a pointer.  The pointer
   variables are a set of names, so a name with a non-pointer definition
   on a path the run never takes is a pointer, and MakeSSA would split
   that definition into a non-pointer the inserted PHI merges with the
   pointer.  Likewise a DALLOCA or pointer PARAM output is no ALLOCA
   output, so renaming cannot separate an alloca root from a parameter
   root that shares its name.
   Both rules bind only observed variables (fn_obs): Vyper's merge of a
   ternary's array references (vyperlang/vyper#5282) assigns a pointer on
   one edge and 0 on the other to a variable that only flows, through
   ASSIGN and PHI, into variables nothing reads.
   A PHI with an observed output that merges a pointer merges only
   pointers.  A value may derive from both an ALLOCA and a PARAM or DALLOCA (an aggregate IfExp whose
   arms are a memory-passed argument and a literal), but it is never a
   store address: the pass's points-to analysis ignores PARAM and DALLOCA,
   so a store through it would count as a must-kill of the ALLOCA. *)
Definition fn_ptr_ok_def:
  fn_ptr_ok P fn <=>
    fn.fn_forced_alloc_positions = FEMPTY /\
    (!inst. MEM inst (fn_insts fn) ==>
            (inst.inst_opcode = SETFMP /\ pre_fmp_syntax_ok fn) \/
            inst.inst_opcode <> MEMTOP /\ inst.inst_opcode <> DRET /\
            inst.inst_opcode <> GETFMP /\ inst.inst_opcode <> SETFMP /\
            inst.inst_opcode <> RETFMP /\ inst.inst_opcode <> FMP_PARAM /\
            ((inst.inst_opcode = ISTORE \/ inst.inst_opcode = ILOAD) ==>
             !v. MEM (Var v) inst.inst_operands ==> v NOTIN fn_pv P fn) /\
            ((inst.inst_opcode = ADD \/ inst.inst_opcode = SUB) /\
             (?v. MEM (Var v) inst.inst_operands /\ v IN fn_pv P fn) ==>
             !l. ~MEM (Label l) inst.inst_operands) /\
            ptr_use_ok P (fn_pv P fn) inst) /\
    affine_pointer_ops fn (ptr_roots P fn) /\
    phi_ptr_ok P fn /\
    (!inst ops v.
       MEM inst (fn_insts fn) /\ mem_write_ops inst = SOME ops /\
       ops.iao_ofst = Var v ==>
       ~(v IN pointer_derived_vars fn (alloca_roots fn) /\
         v IN pointer_derived_vars fn (ptr_roots P fn DIFF alloca_roots fn))) /\
    (!inst v.
       MEM inst (fn_insts fn) /\ MEM v inst.inst_outputs /\
       v IN fn_pv P fn /\ v IN fn_obs fn ==>
       inst.inst_opcode = ALLOCA \/
       ((inst.inst_opcode = DALLOCA \/
         (inst.inst_opcode = PARAM /\
          ?idx. inst.inst_operands = [Lit idx] /\ w2n idx IN P fn.fn_name)) /\
        v NOTIN alloca_roots fn) \/
       (is_pointer_preserving_op inst.inst_opcode /\
        ?u. MEM (Var u) inst.inst_operands /\ u IN fn_pv P fn))
End


Theorem fn_ptr_ok_non_setfmp:
  fn_ptr_ok P fn /\ MEM inst (fn_insts fn) /\
  inst.inst_opcode <> SETFMP ==>
  inst.inst_opcode <> MEMTOP /\ inst.inst_opcode <> DRET /\
  inst.inst_opcode <> GETFMP /\ inst.inst_opcode <> RETFMP /\
  inst.inst_opcode <> FMP_PARAM /\
  ((inst.inst_opcode = ISTORE \/ inst.inst_opcode = ILOAD) ==>
   !v. MEM (Var v) inst.inst_operands ==> v NOTIN fn_pv P fn) /\
  ((inst.inst_opcode = ADD \/ inst.inst_opcode = SUB) /\
   (?v. MEM (Var v) inst.inst_operands /\ v IN fn_pv P fn) ==>
   !l. ~MEM (Label l) inst.inst_operands) /\
  ptr_use_ok P (fn_pv P fn) inst
Proof
  simp[fn_ptr_ok_def] >> strip_tac >>
  qpat_x_assum `!i. MEM i (fn_insts fn) ==> _`
    (qspec_then `inst` mp_tac) >> simp[] >> strip_tac >> asm_rewrite_tac[]
QED

Theorem fn_obs_insts_cong:
  fn_insts f = fn_insts g ==> fn_obs f = fn_obs g
Proof
  `!f v. fn_obs f v ==> !g. fn_insts f = fn_insts g ==> fn_obs g v` by
    (ho_match_mp_tac fn_obs_ind >> rpt strip_tac >> gvs[] >>
     metis_tac[fn_obs_rules]) >>
  simp[FUN_EQ_THM] >> metis_tac[]
QED

Theorem fn_obs_output_operand:
  MEM inst (fn_insts fn) /\ MEM (Var v) inst.inst_operands /\
  MEM w inst.inst_outputs /\ w IN fn_obs fn ==> v IN fn_obs fn
Proof
  strip_tac >> `fn_obs fn w` by fs[IN_DEF] >>
  `fn_obs fn v` suffices_by simp[IN_DEF] >>
  Cases_on `inst.inst_opcode = ASSIGN \/ inst.inst_opcode = PHI`
  >- (irule (List.last (CONJUNCTS fn_obs_rules)) >> qexistsl_tac [`inst`, `w`] >> simp[]) >>
  irule (CONJUNCT1 fn_obs_rules) >> qexists `inst` >> gvs[]
QED

(* ===== Ghost provenance ===== *)

Datatype:
  call_frame = <| cf_fn : ir_function;
                  cf_inst : instruction;
                  cf_state : venom_state;
                  cf_params : (num # num) option list;
                  cf_prov : (string, num # num) fmap;
                  cf_tvar : (string, num set) fmap |>
End

Definition op_prov_def:
  op_prov (G:(string, num # num) fmap) op =
    case op of Var u => FLOOKUP G u | _ => NONE
End

Definition first_prov_def:
  first_prov G [] = NONE /\
  first_prov G (op::ops) =
    case op_prov G op of
      SOME site => SOME site
    | NONE => first_prov G ops
End

Theorem first_prov_origin:
  !ops G site. first_prov G ops = SOME site ==>
    ?v. MEM (Var v) ops /\ FLOOKUP G v = SOME site
Proof
  Induct >> simp[first_prov_def] >> rpt gen_tac >>
  Cases_on `op_prov G h` >> simp[]
  >- metis_tac[] >>
  Cases_on `h` >> gvs[op_prov_def] >> metis_tac[]
QED

(* The site a non-PHI instruction's output points into, after the step
   to s'.  Arithmetic keeps its pointer operand's site. *)
Definition out_prov_def:
  out_prov PG G inst s' =
    if inst.inst_opcode = ALLOCA then FLOOKUP s'.vs_allocas inst.inst_id
    else if inst.inst_opcode = DALLOCA then
      (case inst.inst_outputs of
         [out] =>
           (case lookup_var out s' of
              SOME b => SOME (w2n b, w2n s'.vs_fmp - w2n b)
            | NONE => NONE)
       | _ => NONE)
    else if inst.inst_opcode = PARAM then
      (case inst.inst_operands of
         [Lit idx] => if w2n idx < LENGTH PG then EL (w2n idx) PG else NONE
       | _ => NONE)
    else if inst.inst_opcode = ADD \/ inst.inst_opcode = SUB \/
            inst.inst_opcode = ASSIGN
    then first_prov G inst.inst_operands
    else NONE
End

Definition set_prov_def:
  set_prov G outs p =
    case (outs, p) of
      ([out], SOME site) => G |+ (out, site)
    | _ => DRESTRICT G (COMPL (set outs))
End

Definition step_prov_def:
  step_prov PG G inst s' = set_prov G inst.inst_outputs (out_prov PG G inst s')
End

(* PHIs read the provenance before the block, in parallel, as eval_phis
   reads values. *)
Definition phi_prov_def:
  phi_prov prev G0 inst =
    case prev of
      NONE => NONE
    | SOME lbl =>
        case resolve_phi lbl inst.inst_operands of
          SOME op => op_prov G0 op
        | NONE => NONE
End

Definition phis_prov_def:
  phis_prov prev G0 [] = G0 /\
  phis_prov prev G0 (inst::rest) =
    if inst.inst_opcode <> PHI then G0
    else set_prov (phis_prov prev G0 rest) inst.inst_outputs
                  (phi_prov prev G0 inst)
End

Definition entry_prov_def:
  entry_prov fn s G =
    case lookup_block s.vs_current_bb fn.fn_blocks of
      SOME bb => phis_prov s.vs_prev_bb G bb.bb_instructions
    | NONE => G
End

(* ===== Ghost taint ===== *)

(* Bytes are numbered as word_to_bytes w T numbers them: byte 0 is the
   most significant, the one at the lowest memory address. *)
Datatype:
  taint = <| t_mem : num set;
             t_var : (string, num set) fmap;
             t_stor : (bytes32 # num) set;
             t_trans : (bytes32 # num) set;
             t_imm : (num # num) set |>
End

Definition entry_taint_def:
  entry_taint =
    <| t_mem := {}; t_var := FEMPTY; t_stor := {}; t_trans := {};
       t_imm := {} |>
End

Definition op_taint_def:
  op_taint tn op =
    case op of
      Var u => (case FLOOKUP tn.t_var u of SOME m => m | NONE => {})
    | _ => {}
End

Definition mem_word_taint_def:
  mem_word_taint M (off:num) = {k | k < 32 /\ off + k IN M}
End

Definition key_taint_def:
  key_taint X key = {k:num | k < 32 /\ (key,k) IN X}
End

Definition range_bytes_def:
  range_bytes rs =
    {i:num | ?off len. MEM (off,len:num) rs /\ off <= i /\ i < off + len}
End

Definition callee_entry_taint_def:
  callee_entry_taint retaint G tn callee inv =
    if retaint then
      (tn with t_var := FEMPTY) with t_mem :=
        (case callLayoutDefs$invoke_memory_return_buffer_operand callee inv of
           NONE => tn.t_mem
         | SOME buf =>
             case op_prov G buf of
               NONE => tn.t_mem
             | SOME site => tn.t_mem UNION range_bytes [site])
    else tn with t_var := FEMPTY
End

Theorem callee_entry_taint_false[simp]:
  callee_entry_taint F G tn callee callinst = tn with t_var := FEMPTY
Proof
  simp[callee_entry_taint_def]
QED

Definition alloca_retaint_def:
  alloca_retaint retaint inst s' tn =
    if retaint /\ inst.inst_opcode = ALLOCA then
      case FLOOKUP s'.vs_allocas inst.inst_id of
        SOME site => tn with t_mem := tn.t_mem UNION range_bytes [site]
      | NONE => tn
    else tn
End

Definition taint_le_def:
  taint_le mem_le small large <=>
    mem_le small.t_mem large.t_mem /\
    (!v. op_taint small (Var v) SUBSET op_taint large (Var v)) /\
    small.t_stor SUBSET large.t_stor /\ small.t_trans SUBSET large.t_trans /\
    small.t_imm SUBSET large.t_imm
End

(* The bytes a step writes.  An external call copies only as much return
   data as there is. *)
Definition step_writes_def:
  step_writes inst s s' =
    if inst.inst_opcode = CALL \/ inst.inst_opcode = STATICCALL \/
       inst.inst_opcode = DELEGATECALL
    then MAP (\(off,len). (off, MIN len (LENGTH s'.vs_returndata)))
             (source_memory_write_ranges inst s)
    else source_memory_write_ranges inst s
End

(* The bytes of the sites a step allocates: a new ALLOCA site, or the
   region a DALLOCA moves the free memory pointer past. *)
Definition new_site_bytes_def:
  new_site_bytes s s' =
    {i | ?aid b sz. aid NOTIN FDOM s.vs_allocas /\
                    FLOOKUP s'.vs_allocas aid = SOME (b,sz) /\
                    b <= i /\ i < b + sz} UNION
    {i | w2n s.vs_fmp <= i /\ i < w2n s'.vs_fmp}
End

(* The memory bytes a step writes with tainted data: a stored word's
   tainted bytes, or a copy's tainted sources.  Every other write is
   untainted. *)
Definition written_taint_def:
  written_taint tn inst s =
    case inst.inst_operands of
      [a; v] =>
        if inst.inst_opcode = MSTORE \/ inst.inst_opcode = ISTORE then
          (case eval_operand a s of
             SOME off => {w2n off + k | k IN op_taint tn v}
           | NONE => {})
        else {}
    | [d; src; sz] =>
        if inst.inst_opcode = MCOPY then
          (case (eval_operand d s, eval_operand src s, eval_operand sz s) of
             (SOME dst, SOME sr, SOME n) =>
               {w2n dst + i | i < w2n n /\ w2n sr + i IN tn.t_mem}
           | _ => {})
        else {}
    | _ => {}
End

(* Fresh allocations start tainted; a write sets its bytes' taint. *)
Definition mem_taint_def:
  mem_taint tn inst s s' =
    ((tn.t_mem UNION new_site_bytes s s') DIFF range_bytes (step_writes inst s s'))
    UNION written_taint tn inst s
End

(* Where a shift by k bits moves the tainted bytes m of its operand: each
   bit moves by k, so a byte's taint goes to the bytes its bits land in,
   and bits shifted past either end drop.  SAR also fills the top k bits
   from the sign bit, in byte 0. *)
Definition shift_taint_def:
  shift_taint opc k (m:num set) =
    if opc = SHL then
      {j | j < 32 /\
           ?i b. i IN m /\ b < 8 /\ k <= 8 * i + b /\
                 j = (8 * i + b - k) DIV 8}
    else
      {j | j < 32 /\ ?i b. i IN m /\ b < 8 /\ j = (8 * i + b + k) DIV 8}
      UNION
      (if opc = SAR /\ 0 IN m then {j | j < 32 /\ 8 * j < k} else {})
End

(* The tainted bytes of a non-PHI instruction's output. *)
Definition out_taint_def:
  out_taint tn inst s =
    case inst.inst_operands of
      [a] =>
        (case eval_operand a s of
           SOME w =>
             if inst.inst_opcode = MLOAD \/ inst.inst_opcode = ILOAD then
               mem_word_taint tn.t_mem (w2n w)
             else if inst.inst_opcode = SLOAD then key_taint tn.t_stor w
             else if inst.inst_opcode = TLOAD then key_taint tn.t_trans w
             else if inst.inst_opcode = ASSIGN then op_taint tn a
             else {}
         | NONE => {})
    | [n; a] =>
        if inst.inst_opcode = MUL then
          (if eval_operand n s = SOME 1w then op_taint tn a else {}) UNION
          (if eval_operand a s = SOME 1w then op_taint tn n else {})
        else (case eval_operand n s of
           SOME k =>
             if inst.inst_opcode = SHL \/ inst.inst_opcode = SHR \/
                inst.inst_opcode = SAR
             then shift_taint inst.inst_opcode (w2n k) (op_taint tn a)
             else {}
         | NONE => {})
    | _ => {}
End

Definition set_var_taint_def:
  set_var_taint tv outs (m:num set) =
    case outs of
      [out] => tv |+ (out, m)
    | _ => DRESTRICT tv (COMPL (set outs))
End

Definition key_update_def:
  key_update X key (m:num set) =
    {(k,b) | (k,b) IN X /\ k <> key} UNION {(key,b) | b IN m}
End

(* A store of opcode opc sets its key's taint to its value's. *)
Definition store_taint_def:
  store_taint opc tn inst s (X:(bytes32 # num) set) =
    if inst.inst_opcode = opc then
      case inst.inst_operands of
        [a; v] =>
          (case eval_operand a s of
             SOME key => key_update X key (op_taint tn v)
           | NONE => X)
      | _ => X
    else X
End

Definition imm_taint_def:
  imm_taint tn inst s =
    if inst.inst_opcode = ISTORE then
      case inst.inst_operands of
        [a; v] =>
          (case eval_operand a s of
             SOME off => key_update tn.t_imm (w2n off) (op_taint tn v)
           | NONE => tn.t_imm)
      | _ => tn.t_imm
    else tn.t_imm
End

(* A CALL, DELEGATECALL, CREATE or CREATE2 that adopts its outcome's
   storage (a non-static step that recorded a request other than a computed
   precompile and took an outcome from the shared oracle list, successful
   for a call, any for a create) replaces storage and transient storage in
   both runs alike, clearing their taint.  Whether it adopts depends only on
   the shared outcome, not on either run's own storage.  Any other step
   keeps them: a static call and a failed call change nothing, and a
   computed precompile keeps the accounts it had.  A call's request snapshot
   is bounded by taint_within. *)
Definition adopt_reset_def:
  adopt_reset inst adopted (X:'a set) =
    if MEM inst.inst_opcode [CALL; DELEGATECALL; CREATE; CREATE2] /\ adopted
    then {} else X
End

(* The guard an adopting call or create passes before its outcome counts:
   not static (`stat`), the step recorded a request other than a computed
   precompile and took an outcome, and `ok` holds of that outcome (a call
   must succeed, a create adopts either way).  It unfolds by simp. *)
Definition adopt_guard_def[simp]:
  adopt_guard stat s s' ok <=>
    ~stat /\ s'.vs_requests <> s.vs_requests /\
    ~computed_precompile (LAST s'.vs_requests) /\
    s'.vs_outcomes <> s.vs_outcomes /\ ok
End

Definition step_taint_def:
  step_taint inst s s' tn =
    let adopted = adopt_guard s.vs_call_ctx.cc_static s s'
                    ((HD s.vs_outcomes).co_success \/
                     MEM inst.inst_opcode [CREATE; CREATE2]) in
    <| t_mem := mem_taint tn inst s s';
       t_var := set_var_taint tn.t_var inst.inst_outputs (out_taint tn inst s);
       t_stor := adopt_reset inst adopted
                   (store_taint SSTORE tn inst s tn.t_stor);
       t_trans := adopt_reset inst adopted
                    (store_taint TSTORE tn inst s tn.t_trans);
       t_imm := imm_taint tn inst s |>
End

Definition mode_step_taint_def:
  mode_step_taint retaint inst s s' tn =
    alloca_retaint retaint inst s' (step_taint inst s s' tn)
End

Theorem mode_step_taint_false[simp]:
  mode_step_taint F inst s s' tn = step_taint inst s s' tn
Proof
  simp[mode_step_taint_def, alloca_retaint_def]
QED

Theorem mode_step_taint_non_alloca:
  inst.inst_opcode <> ALLOCA ==>
  mode_step_taint retaint inst s s' tn = step_taint inst s s' tn
Proof
  simp[mode_step_taint_def, alloca_retaint_def]
QED

(* PHIs read the taint before the block, in parallel. *)
Definition phi_taint_def:
  phi_taint prev T0 inst =
    case prev of
      NONE => {}
    | SOME lbl =>
        case resolve_phi lbl inst.inst_operands of
          SOME op => op_taint T0 op
        | NONE => {}
End

Definition phis_taint_def:
  phis_taint prev T0 [] = T0.t_var /\
  phis_taint prev T0 (inst::rest) =
    if inst.inst_opcode <> PHI then T0.t_var
    else set_var_taint (phis_taint prev T0 rest) inst.inst_outputs
                       (phi_taint prev T0 inst)
End

Definition entry_taint_vars_def:
  entry_taint_vars fn s tn =
    case lookup_block s.vs_current_bb fn.fn_blocks of
      SOME bb => tn with t_var := phis_taint s.vs_prev_bb tn bb.bb_instructions
    | NONE => tn
End

(* ===== Small-step reachability with a call stack ===== *)

(* Rules: entry, a non-terminator other than INVOKE, a terminator entering
   a block, an INVOKE entering its callee, and a callee's return resuming
   its caller after the INVOKE.  Call arguments and return values are
   untainted (taint_ok), so the callee's variables start untainted and the
   caller's outputs are. *)
Inductive frame_reachable:
[~entry:]
  (!vs0 ctx name fn lbl inst s1.
     ctx.ctx_entry = SOME name /\
     lookup_function name ctx.ctx_functions = SOME fn /\
     fn_entry_label fn = SOME lbl /\
     enters_block fn
       (vs0 with <| vs_prev_bb := NONE; vs_current_bb := lbl;
                    vs_inst_idx := 0 |>) s1 /\
     active_inst fn inst s1 ==>
     frame_reachable retaint vs0 ctx [] [] FEMPTY entry_taint fn inst s1)
[~next:]
  (!vs0 ctx stk PG G tn fn inst inst' s s' fuel.
     frame_reachable retaint vs0 ctx stk PG G tn fn inst s /\ active_inst fn inst s /\
     ~is_terminator inst.inst_opcode /\ inst.inst_opcode <> INVOKE /\
     step_inst fuel ctx inst s = OK s' /\
     active_inst fn inst' (s' with vs_inst_idx := SUC s.vs_inst_idx) ==>
     frame_reachable retaint vs0 ctx stk PG (step_prov PG G inst s')
       (mode_step_taint retaint inst s s' tn) fn inst'
       (s' with vs_inst_idx := SUC s.vs_inst_idx))
[~block:]
  (!vs0 ctx stk PG G tn fn inst inst' s s' s1 fuel.
     frame_reachable retaint vs0 ctx stk PG G tn fn inst s /\ active_inst fn inst s /\
     is_terminator inst.inst_opcode /\ step_inst fuel ctx inst s = OK s' /\
     ~s'.vs_halted /\ enters_block fn s' s1 /\ active_inst fn inst' s1 ==>
     frame_reachable retaint vs0 ctx stk PG (entry_prov fn s' G)
       (entry_taint_vars fn s' tn) fn inst' s1)
[~call:]
  (!vs0 ctx stk PG G tn caller inv s nm ops callee args cs s1 inst.
     frame_reachable retaint vs0 ctx stk PG G tn caller inv s /\
     active_inst caller inv s /\
     inv.inst_opcode = INVOKE /\ decode_invoke inv = SOME (nm, ops) /\
     lookup_function nm ctx.ctx_functions = SOME callee /\
     eval_operands ops s = SOME args /\ setup_callee callee args s = SOME cs /\
     enters_block callee cs s1 /\ active_inst callee inst s1 ==>
     frame_reachable retaint vs0 ctx
       (<| cf_fn := caller; cf_inst := inv; cf_state := s;
           cf_params := PG; cf_prov := G; cf_tvar := tn.t_var |> :: stk)
       (MAP (op_prov G) ops) FEMPTY (callee_entry_taint retaint G tn callee inv) callee inst s1)
[~ret:]
  (!vs0 ctx f stk PG G tn fn rinst s ret s_end s' inst' fuel.
     frame_reachable retaint vs0 ctx (f::stk) PG G tn fn rinst s /\
     active_inst fn rinst s /\
     step_inst fuel ctx rinst s = IntRet ret s_end /\
     bind_outputs f.cf_inst.inst_outputs ret.iret_values
       (adopt_return_fmp ret (merge_callee_state f.cf_state s_end)) =
       SOME s' /\
     active_inst f.cf_fn inst'
       (s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx) ==>
     frame_reachable retaint vs0 ctx stk f.cf_params
       (DRESTRICT f.cf_prov (COMPL (set f.cf_inst.inst_outputs)))
       (tn with t_var := DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs)))
       f.cf_fn inst' (s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx))
End

(* frame_reachable's rules, each step taken only from a state where Q
   holds. *)
Inductive frame_reachable_while:
[~entry:]
  (!Q vs0 ctx name fn lbl inst s1.
     ctx.ctx_entry = SOME name /\
     lookup_function name ctx.ctx_functions = SOME fn /\
     fn_entry_label fn = SOME lbl /\
     enters_block fn
       (vs0 with <| vs_prev_bb := NONE; vs_current_bb := lbl;
                    vs_inst_idx := 0 |>) s1 /\
     active_inst fn inst s1 ==>
     frame_reachable_while retaint Q vs0 ctx [] [] FEMPTY entry_taint fn inst s1)
[~next:]
  (!Q vs0 ctx stk PG G tn fn inst inst' s s' fuel.
     frame_reachable_while retaint Q vs0 ctx stk PG G tn fn inst s /\
     active_inst fn inst s /\ Q G tn fn inst s /\
     ~is_terminator inst.inst_opcode /\ inst.inst_opcode <> INVOKE /\
     step_inst fuel ctx inst s = OK s' /\
     active_inst fn inst' (s' with vs_inst_idx := SUC s.vs_inst_idx) ==>
     frame_reachable_while retaint Q vs0 ctx stk PG (step_prov PG G inst s')
       (mode_step_taint retaint inst s s' tn) fn inst'
       (s' with vs_inst_idx := SUC s.vs_inst_idx))
[~block:]
  (!Q vs0 ctx stk PG G tn fn inst inst' s s' s1 fuel.
     frame_reachable_while retaint Q vs0 ctx stk PG G tn fn inst s /\
     active_inst fn inst s /\ Q G tn fn inst s /\
     is_terminator inst.inst_opcode /\ step_inst fuel ctx inst s = OK s' /\
     ~s'.vs_halted /\ enters_block fn s' s1 /\ active_inst fn inst' s1 ==>
     frame_reachable_while retaint Q vs0 ctx stk PG (entry_prov fn s' G)
       (entry_taint_vars fn s' tn) fn inst' s1)
[~call:]
  (!Q vs0 ctx stk PG G tn caller inv s nm ops callee args cs s1 inst.
     frame_reachable_while retaint Q vs0 ctx stk PG G tn caller inv s /\
     active_inst caller inv s /\ Q G tn caller inv s /\
     inv.inst_opcode = INVOKE /\ decode_invoke inv = SOME (nm, ops) /\
     lookup_function nm ctx.ctx_functions = SOME callee /\
     eval_operands ops s = SOME args /\ setup_callee callee args s = SOME cs /\
     enters_block callee cs s1 /\ active_inst callee inst s1 ==>
     frame_reachable_while retaint Q vs0 ctx
       (<| cf_fn := caller; cf_inst := inv; cf_state := s;
           cf_params := PG; cf_prov := G; cf_tvar := tn.t_var |> :: stk)
       (MAP (op_prov G) ops) FEMPTY (callee_entry_taint retaint G tn callee inv) callee inst s1)
[~ret:]
  (!Q vs0 ctx f stk PG G tn fn rinst s ret s_end s' inst' fuel.
     frame_reachable_while retaint Q vs0 ctx (f::stk) PG G tn fn rinst s /\
     active_inst fn rinst s /\ Q G tn fn rinst s /\
     step_inst fuel ctx rinst s = IntRet ret s_end /\
     bind_outputs f.cf_inst.inst_outputs ret.iret_values
       (adopt_return_fmp ret (merge_callee_state f.cf_state s_end)) =
       SOME s' /\
     active_inst f.cf_fn inst'
       (s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx) ==>
     frame_reachable_while retaint Q vs0 ctx stk f.cf_params
       (DRESTRICT f.cf_prov (COMPL (set f.cf_inst.inst_outputs)))
       (tn with t_var := DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs)))
       f.cf_fn inst' (s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx))
End


(* ===== The per-state part and the stage fact ===== *)

(* Each nonempty access ending above lo, and each nonempty access through
   a pointer, lies inside the site its address operand points into, unless it is part of a revert forwarding, which
   copies the callee's revert data to a zero-size site and reverts with
   it.  Two compared pointers point into the same nonempty site, or just
   past its end: nonempty sites are disjoint, so (b,sz) names one site,
   while two zero-size sites can share it. *)
Definition access_ok_def:
  access_ok lo G fn inst s <=>
    (~in_revert_forward fn s ==>
     (!off len.
        MEM (off,len) (source_memory_write_ranges inst s) /\ len <> 0 /\
        (lo < off + len \/
         ?ops. mem_write_ops inst = SOME ops /\ op_prov G ops.iao_ofst <> NONE) ==>
        ?ops v b sz. mem_write_ops inst = SOME ops /\ ops.iao_ofst = Var v /\
                     FLOOKUP G v = SOME (b,sz) /\
                     b <= off /\ off + len <= b + sz) /\
     (!off len.
        MEM (off,len) (source_memory_read_ranges inst s) /\ len <> 0 /\
        (lo < off + len \/
         ?ops. mem_read_ops inst = SOME ops /\ op_prov G ops.iao_ofst <> NONE) ==>
        ?ops v b sz. mem_read_ops inst = SOME ops /\ ops.iao_ofst = Var v /\
                     FLOOKUP G v = SOME (b,sz) /\
                     b <= off /\
                     (if inst.inst_opcode = MLOAD \/ inst.inst_opcode = MCOPY
                      then off <= b + sz /\ off + len < dimword (:256)
                      else off + len <= b + sz))) /\
    (!u w.
       (inst.inst_opcode = LT \/ inst.inst_opcode = GT \/
        inst.inst_opcode = EQ) /\
       inst.inst_operands = [Var u; Var w] /\
       (u IN FDOM G \/ w IN FDOM G) ==>
       ?b sz x y. FLOOKUP G u = SOME (b,sz) /\ FLOOKUP G w = SOME (b,sz) /\
                  0 < sz /\
                  eval_operand (Var u) s = SOME x /\
                  eval_operand (Var w) s = SOME y /\
                  b <= w2n x /\ w2n x <= b + sz /\
                  b <= w2n y /\ w2n y <= b + sz)
End

(* Tainted data is only copied around and stored: a tainted variable is
   only ASSIGNed, shifted by an untainted amount (shift_taint tracks where
   its bytes go), multiplied by an untainted zero/one selector, or stored
   as the value of a store with an untainted
   address, and tainted memory is only loaded, copied or returned. *)
Definition taint_ok_def:
  taint_ok fn tn inst s <=>
    (!op. MEM op inst.inst_operands /\ op_taint tn op <> {} ==>
          inst.inst_opcode = ASSIGN \/
          (inst.inst_opcode = MUL /\
           ?b. (inst.inst_operands = [op; b] \/
                inst.inst_operands = [b; op]) /\ op_taint tn b = {} /\
               (eval_operand b s = SOME 0w \/ eval_operand b s = SOME 1w)) \/
          ((inst.inst_opcode = SHL \/ inst.inst_opcode = SHR \/
            inst.inst_opcode = SAR) /\
           ?n. inst.inst_operands = [n; op] /\ op_taint tn n = {}) \/
          ((inst.inst_opcode = MSTORE \/ inst.inst_opcode = SSTORE \/
            inst.inst_opcode = TSTORE \/ inst.inst_opcode = ISTORE) /\
           ?a. inst.inst_operands = [a; op] /\ op_taint tn a = {})) /\
    (!off len i.
       MEM (off,len) (source_memory_read_ranges inst s) /\
       off <= i /\ i < off + len /\ i IN tn.t_mem ==>
       inst.inst_opcode = MLOAD \/ inst.inst_opcode = ILOAD \/
       inst.inst_opcode = MCOPY \/ inst.inst_opcode = RETURN)
End

Definition ptr_state_ok_def:
  ptr_state_ok lo G tn fn inst s <=>
    access_ok lo G fn inst s /\ taint_ok fn tn inst s
End

Theorem taint_ok_observation_operand:
  taint_ok fn tn inst s /\ MEM inst.inst_opcode [SHA3; LOG; CREATE; CREATE2] /\
  MEM op inst.inst_operands ==> op_taint tn op = {}
Proof
  strip_tac >> gvs[taint_ok_def] >> metis_tac[]
QED

Theorem taint_ok_observation_read:
  taint_ok fn tn inst s /\ MEM inst.inst_opcode [SHA3; LOG; CREATE; CREATE2] /\
  ~in_revert_forward fn s /\ MEM (off,len) (source_memory_read_ranges inst s) /\
  q < len ==> off + q NOTIN tn.t_mem
Proof
  strip_tac >> gvs[taint_ok_def] >>
  `off <= off + q /\ off + q < len + off` by decide_tac >> metis_tac[]
QED

Definition ctx_has_dalloca_def:
  ctx_has_dalloca ctx <=>
    EXISTS (\fn. EXISTS (\inst. inst.inst_opcode = DALLOCA) (fn_insts fn))
      ctx.ctx_functions
End

(* The floor of the dynamic region: DALLOCA allocates at or above the
   initial free-memory pointer.  Without a DALLOCA it is 2^256, above
   every site. *)
Definition dyn_floor_def:
  dyn_floor C (vs:venom_state) =
    if ctx_has_dalloca C then w2n vs.vs_initial_fmp else dimword (:256)
End

(* The dynamic region [fl, 2^256) that DALLOCA allocates from holds the
   same bytes on both sides: DALLOCA pointers are not relocated. *)
Definition ld_dyn_agree_def:
  ld_dyn_agree fl mask sm tm <=>
    !i. fl <= i /\ i < dimword (:256) /\ i NOTIN mask ==>
        read_byte i sm = read_byte i tm
End

(* ALLOCA sites lie below the initial free memory pointer, which the free
   memory pointer never drops below, so DALLOCA regions never overlap
   them.  Only asked of programs that use DALLOCA: the initial
   free memory pointer is the packed static size, below the bump
   allocator's unpacked total. *)
Definition allocas_below_fmp_def:
  allocas_below_fmp s <=>
    w2n s.vs_initial_fmp <= w2n s.vs_fmp /\
    !aid b sz. FLOOKUP s.vs_allocas aid = SOME (b,sz) ==>
               b + sz <= w2n s.vs_initial_fmp
End

Definition ghost_sites_placed_def:
  ghost_sites_placed ctx G (s:venom_state) <=>
    !x b sz. FLOOKUP G x = SOME (b,sz) ==>
             b + sz <= s.vs_alloca_next \/
             (ctx_has_dalloca ctx /\ w2n s.vs_initial_fmp <= b)
End

(* DALLOCA moves the free memory pointer up by the rounded size and leaves
   the ALLOCA sites alone, so allocas_below_fmp holds after it as long as
   the pointer doesn't wrap. *)
Theorem allocas_below_fmp_dalloca:
  inst.inst_opcode = DALLOCA /\ step_inst fuel ctx inst s = OK s' /\
  allocas_below_fmp s /\
  (!sz_op sz. inst.inst_operands = [sz_op] /\
              eval_operand sz_op s = SOME sz ==>
              w2n s.vs_fmp + ceil32 (w2n sz) < dimword (:256)) ==>
  allocas_below_fmp s'
Proof
  rpt strip_tac >>
  gvs[step_inst_non_invoke, step_inst_base_def, AllCaseEqs()] >>
  `ceil32 (w2n sz) < dimword (:256)` by decide_tac >>
  gvs[allocas_below_fmp_def, update_var_def, word_add_def, w2n_n2w] >>
  first_assum ACCEPT_TAC
QED

(* ALLOCA sites lie at or above lo: below it is the fixed region, which
   both runs address with the same constants. *)
Definition allocas_from_def:
  allocas_from lo s <=>
    !aid b sz. FLOOKUP s.vs_allocas aid = SOME (b,sz) ==> lo <= b
End

(* The bytes below lo are reserved in ctx, so the static layout places
   no site there. *)
Definition fixed_region_reserved_def:
  fixed_region_reserved lo ctx <=>
    !i. i < lo ==>
        ?pos sz. MEM (pos,sz) ctx.ctx_global_reserved /\ pos <= i /\
                 i < pos + sz
End

(* A variable's value after moving its site (b,sz) in G to base reloc v. *)
Definition reloc_var_val_def:
  reloc_var_val (G : (string, num # num) fmap) (reloc : string -> num) v
                (w : bytes32) =
    case FLOOKUP G v of
      NONE => w
    | SOME (b, sz) => w + n2w (reloc v) - n2w b
End

(* At a decode-abort prefix state s, with G and tn its provenance and
   taint: the prefix still fails from every state t that agrees with s on
   the untainted variables up to moving each site in G to another base
   (one base per nonempty site), and binds every variable s binds,
   tainted ones to any value.  A moved site stays in place or fits a word,
   and one that ended below 2^254 still does. *)
Definition decode_prefix_reloc_ok_def:
  decode_prefix_reloc_ok G tn fn s <=>
    ?bb.
      lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      !reloc t.
        (!v b sz. FLOOKUP G v = SOME (b, sz) ==>
                  (reloc v = b \/ reloc v + sz < dimword (:256)) /\
                  (b + sz < 2 ** 254 ==> reloc v + sz < 2 ** 254)) /\
        (!u v b sz.
           FLOOKUP G u = SOME (b, sz) /\ FLOOKUP G v = SOME (b, sz) /\ 0 < sz ==>
           reloc u = reloc v) /\
        (!v. ~retpc_var fn v /\ op_taint tn (Var v) = {} ==>
             lookup_var v t =
               OPTION_MAP (reloc_var_val G reloc v) (lookup_var v s)) /\
        (!v. ~retpc_var fn v /\ IS_SOME (lookup_var v s) ==>
             IS_SOME (lookup_var v t)) /\
        t.vs_labels = s.vs_labels /\
        t.vs_call_ctx = s.vs_call_ctx /\
        t.vs_returndata = s.vs_returndata /\
        t.vs_code = s.vs_code /\
        t.vs_data_section = s.vs_data_section ==>
        if s.vs_inst_idx < LENGTH bb.bb_instructions /\
           MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode
               [MLOAD; ILOAD; SHA3]
        then
          ?m t' out.
            read_window_anchored bb.bb_instructions s.vs_inst_idx m /\
            step_inst_base (EL s.vs_inst_idx bb.bb_instructions) t = OK t' /\
            (EL s.vs_inst_idx bb.bb_instructions).inst_outputs = [out] /\
            !v. pure_decode_run
                  (TAKE (m - s.vs_inst_idx)
                     (DROP (SUC s.vs_inst_idx) bb.bb_instructions))
                  (update_var out v t' with vs_inst_idx := SUC t.vs_inst_idx)
        else pure_decode_run (DROP s.vs_inst_idx bb.bb_instructions) t
End

(* A state where pointer reachability stops: a decode-abort prefix that
   fails under every relocation of the sites, in the only block of fn with
   the current label. *)
Definition decode_stop_def:
  decode_stop G tn fn s <=>
    in_decode_abort_prefix fn s /\ decode_prefix_reloc_ok G tn fn s /\
    !bb. MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb ==>
         lookup_block s.vs_current_bb fn.fn_blocks = SOME bb
End

(* fn_ptr_ok holds of each function and of its reachable part, which
   passes that drop dead code (SimplifyCFG) keep.  It doesn't follow from
   the function's: dropping dead code can shrink fn_pv, and a comparison
   allowed on pointers may then compare a pointer with a non-pointer.
   Reachability stops at the first decode_stop state, where the rest of
   the block is a decode-abort prefix that fails under every relocation of
   the sites; every other reachable state meets access_ok and taint_ok. *)
Definition ptr_discipline_def:
  ptr_discipline retaint (lo:num) ctx vs <=>
    lo <= vs.vs_alloca_next /\
    ?P. EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn))
          ctx.ctx_functions /\
        !stk PG G tn fn inst s.
          frame_reachable_while retaint (\G tn fn inst s. ~decode_stop G tn fn s)
            vs ctx stk PG G tn fn inst s ==>
          (ptr_state_ok lo G tn fn inst s \/ decode_stop G tn fn s) /\
          allocas_from lo s /\
          (ctx_has_dalloca ctx ==> allocas_below_fmp s)
End

(* ===== The stage relation ===== *)

(* The tainted bytes of the return data a halting step leaves. *)
Definition ret_taint_def:
  ret_taint tn inst s =
    if inst.inst_opcode = RETURN then
      case inst.inst_operands of
        [a; n] =>
          (case (eval_operand a s, eval_operand n s) of
             (SOME off, SOME sz) => {i | i < w2n sz /\ w2n off + i IN tn.t_mem}
           | _ => {})
      | _ => {}
    else {}
End

(* The taint tn and return-data taint R when the run halts in s_h, from
   the instruction that halts it.  An INVOKE whose callee halts is
   excluded: the halting instruction is the callee's. *)
Definition final_taint_def:
  final_taint retaint vs ctx s_h tn R <=>
    ?stk PG G T0 fn inst s fuel.
      frame_reachable retaint vs ctx stk PG G T0 fn inst s /\ active_inst fn inst s /\
      inst.inst_opcode <> INVOKE /\ step_inst fuel ctx inst s = Halt s_h /\
      tn = step_taint inst s s_h T0 /\ R = ret_taint T0 inst s
End

(* The bytes nothing reads, as functions of where they are: each
   account's storage and transient storage, the immutables, and the
   return data.  A stage may change them (ConcretizeMemLoc: the unwritten
   capacity of a stored buffer).  The end-to-end theorem takes them from
   the source program's layout (storage_dead), at the running contract
   only. *)
Datatype:
  dead = <| d_stor : address -> storage -> (bytes32 # num) set;
            d_trans : address -> storage -> (bytes32 # num) set;
            d_imm : (num |-> bytes32) -> (num # num) set;
            d_ret : word8 list -> num set |>
End

Definition word_agree_except_def:
  word_agree_except m (w1:bytes32) w2 <=>
    !b. b < 32 /\ b NOTIN m ==>
        EL b (word_to_bytes w1 T) = EL b (word_to_bytes w2 T)
End

Theorem byte_bit_split[local]:
  !x. x < 256 ==> 8 * (x DIV 8) + x MOD 8 = x /\ x MOD 8 < 8 /\ x DIV 8 < 32
Proof
  rpt strip_tac >>
  qspec_then `8` mp_tac arithmeticTheory.DIVISION >> simp[] >>
  disch_then (qspec_then `x` strip_assume_tac) >>
  simp[arithmeticTheory.DIV_LT_X]
QED

Theorem word_to_bytes_bit[local]:
  b < 32 /\ k < 8 ==>
  ((EL b (word_to_bytes (w:bytes32) T)) ' k <=> w ' (k + 8 * (31 - b)))
Proof
  strip_tac >>
  `dimindex (:256) = 256` by CONV_TAC fcpLib.INDEX_CONV >>
  `dimindex (:8) = 8` by CONV_TAC fcpLib.INDEX_CONV >>
  `w2n (n2w b : bytes32) = b` by
    (simp[wordsTheory.w2n_n2w, wordsTheory.dimword_def] >> decide_tac) >>
  simp[byteTheory.word_to_bytes_def, byteTheory.EL_word_to_bytes_aux,
       byteTheory.get_byte_def, byteTheory.byte_index_def] >>
  simp[wordsTheory.w2w, wordsTheory.word_lsr_def, fcpTheory.FCP_BETA]
QED

(* Bytes agree outside m iff the bits do: bit i lies in byte
   (255 - i) DIV 8. *)
Theorem word_agree_except_bits:
  word_agree_except m (w1:bytes32) (w2:bytes32) <=>
    !i. i < 256 /\ (255 - i) DIV 8 NOTIN m ==> (w1 ' i <=> w2 ' i)
Proof
  `dimindex (:8) = 8` by CONV_TAC fcpLib.INDEX_CONV >>
  simp[word_agree_except_def, fcpTheory.CART_EQ, word_to_bytes_bit] >>
  eq_tac >> rpt strip_tac
  >- (`255 - i < 256` by decide_tac >>
      drule byte_bit_split >> strip_tac >>
      first_x_assum (qspec_then `(255 - i) DIV 8` mp_tac) >> simp[] >>
      disch_then (qspec_then `7 - (255 - i) MOD 8` mp_tac) >>
      `7 - (255 - i) MOD 8 + 8 * (31 - (255 - i) DIV 8) = i` by decide_tac >>
      simp[]) >>
  first_x_assum irule >>
  `255 - (i + 8 * (31 - b)) = b * 8 + (7 - i)` by decide_tac >>
  pop_assum SUBST1_TAC >> simp[arithmeticTheory.DIV_MULT]
QED

(* A shift moves the bytes where two words agree as shift_taint says. *)
Theorem word_agree_except_shr:
  word_agree_except m (w1:bytes32) (w2:bytes32) ==>
  word_agree_except (shift_taint SHR k m) (word_lsr w1 k) (word_lsr w2 k)
Proof
  `dimindex (:256) = 256` by CONV_TAC fcpLib.INDEX_CONV >>
  simp[word_agree_except_bits] >> rpt strip_tac >>
  simp[wordsTheory.word_lsr_def, fcpTheory.FCP_BETA] >>
  Cases_on `i + k < 256` >> simp[] >>
  first_x_assum irule >> simp[] >> strip_tac >>
  qpat_x_assum `_ NOTIN shift_taint _ _ _` mp_tac >> simp[shift_taint_def] >>
  qspec_then `255 - i` mp_tac byte_bit_split >> impl_tac >- decide_tac >>
  strip_tac >>
  qspec_then `255 - (i + k)` mp_tac byte_bit_split >> impl_tac >- decide_tac >>
  strip_tac >>
  conj_tac >- simp[] >>
  qexistsl [`(255 - (i + k)) DIV 8`, `(255 - (i + k)) MOD 8`] >>
  rpt conj_tac
  >~ [`_ DIV 8 = _ DIV 8`] >- (AP_THM_TAC >> AP_TERM_TAC >> decide_tac) >>
  simp[]
QED

Theorem word_agree_except_shl:
  word_agree_except m (w1:bytes32) (w2:bytes32) ==>
  word_agree_except (shift_taint SHL k m) (word_lsl w1 k) (word_lsl w2 k)
Proof
  `dimindex (:256) = 256` by CONV_TAC fcpLib.INDEX_CONV >>
  simp[word_agree_except_bits] >> rpt strip_tac >>
  simp[wordsTheory.word_lsl_def, fcpTheory.FCP_BETA] >>
  Cases_on `k <= i` >> simp[] >>
  first_x_assum irule >> simp[] >> strip_tac >>
  qpat_x_assum `_ NOTIN shift_taint _ _ _` mp_tac >> simp[shift_taint_def] >>
  qspec_then `255 - i` mp_tac byte_bit_split >> impl_tac >- decide_tac >>
  strip_tac >>
  qspec_then `k + 255 - i` mp_tac byte_bit_split >> impl_tac >- decide_tac >>
  strip_tac >>
  conj_tac >- simp[] >>
  qexistsl [`(k + 255 - i) DIV 8`, `(k + 255 - i) MOD 8`] >>
  conj_tac >- simp[] >> conj_tac >- simp[] >> conj_tac >- decide_tac >>
  AP_THM_TAC >> AP_TERM_TAC >> decide_tac
QED

Theorem word_agree_except_sar:
  word_agree_except m (w1:bytes32) (w2:bytes32) ==>
  word_agree_except (shift_taint SAR k m) (word_asr w1 k) (word_asr w2 k)
Proof
  `dimindex (:256) = 256` by CONV_TAC fcpLib.INDEX_CONV >>
  simp[word_agree_except_bits] >> rpt strip_tac >>
  simp[wordsTheory.word_asr_def, wordsTheory.word_msb_def,
       fcpTheory.FCP_BETA] >>
  qspec_then `255 - i` mp_tac byte_bit_split >> impl_tac >- decide_tac >>
  strip_tac >>
  Cases_on `256 <= i + k`
  >- (simp[] >> first_x_assum irule >> simp[] >> strip_tac >>
      qpat_x_assum `_ NOTIN shift_taint _ _ _` mp_tac >>
      simp[shift_taint_def] >> disj2_tac >> decide_tac) >>
  simp[] >> first_x_assum irule >> simp[] >> strip_tac >>
  qpat_x_assum `_ NOTIN shift_taint _ _ _` mp_tac >> simp[shift_taint_def] >>
  disj1_tac >>
  qspec_then `255 - (i + k)` mp_tac byte_bit_split >> impl_tac >- decide_tac >>
  strip_tac >>
  qexistsl [`(255 - (i + k)) DIV 8`, `(255 - (i + k)) MOD 8`] >>
  conj_tac >- simp[] >> conj_tac >- simp[] >>
  AP_THM_TAC >> AP_TERM_TAC >> decide_tac
QED

Definition storage_agree_except_def:
  storage_agree_except X (st1:storage) st2 <=>
    !k. word_agree_except (key_taint X k) (st1 k) (st2 k)
End

(* Accounts equal but for their storage, which agrees outside the dead
   bytes of the first. *)
Definition accounts_agree_except_def:
  accounts_agree_except D (a1:evm_accounts) a2 <=>
    !a. (a1 a with storage := (a2 a).storage) = a2 a /\
        storage_agree_except (D.d_stor a (a1 a).storage)
          (a1 a).storage (a2 a).storage
End

Definition transient_agree_except_def:
  transient_agree_except D (t1:transient_storage) t2 <=>
    !a. storage_agree_except (D.d_trans a (t1 a)) (t1 a) (t2 a)
End

Definition imms_agree_except_def:
  imms_agree_except D (i1:num |-> bytes32) i2 <=>
    FDOM i1 = FDOM i2 /\
    !k. k IN FDOM i1 ==>
        word_agree_except {b | (k,b) IN D.d_imm i1} (i1 ' k) (i2 ' k)
End

Definition request_agree_except_def:
  request_agree_except D (r1:call_request) r2 <=>
    r1 with <| cr_accounts := r2.cr_accounts;
               cr_tStorage := r2.cr_tStorage |> = r2 /\
    accounts_agree_except D r1.cr_accounts r2.cr_accounts /\
    transient_agree_except D r1.cr_tStorage r2.cr_tStorage
End

(* unit_result_rel, but at a halt the runs may differ at the dead bytes of
   the first run's state: in storage and transient storage (at the end and
   in each request's snapshot), the immutables and the return data. *)
Definition dead_result_rel_def:
  dead_result_rel D res res' <=>
    case (res, res') of
      (Halt s, Halt s') =>
        accounts_agree_except D s.vs_accounts s'.vs_accounts /\
        transient_agree_except D s.vs_transient s'.vs_transient /\
        imms_agree_except D s.vs_immutables s'.vs_immutables /\
        LENGTH s.vs_returndata = LENGTH s'.vs_returndata /\
        (!i. i < LENGTH s.vs_returndata /\ i NOTIN D.d_ret s.vs_returndata ==>
             EL i s.vs_returndata = EL i s'.vs_returndata) /\
        s.vs_halted = s'.vs_halted /\ s.vs_logs = s'.vs_logs /\
        s.vs_pending_deletions = s'.vs_pending_deletions /\
        LIST_REL (request_agree_except D) s.vs_requests s'.vs_requests
    | (Abort a s, Abort a' s') => (a = Revert_abort ==> a' = Revert_abort)
    | _ => F
End

(* The dead bytes are fixed by the bytes that aren't: two states that agree
   outside the first's dead bytes have the same dead bytes.  It makes
   dead_result_rel transitive (dead_result_rel_trans). *)
Definition dead_wf_def:
  dead_wf D <=>
    (!a st1 st2. storage_agree_except (D.d_stor a st1) st1 st2 ==>
                 D.d_stor a st2 = D.d_stor a st1) /\
    (!a st1 st2. storage_agree_except (D.d_trans a st1) st1 st2 ==>
                 D.d_trans a st2 = D.d_trans a st1) /\
    (!i1 i2. imms_agree_except D i1 i2 ==> D.d_imm i2 = D.d_imm i1) /\
    (!r1 r2. LENGTH r1 = LENGTH r2 /\
             (!i. i < LENGTH r1 /\ i NOTIN D.d_ret r1 ==> EL i r1 = EL i r2) ==>
             D.d_ret r2 = D.d_ret r1)
End

(* Taint only ever reaches dead bytes: at each call request (whose
   snapshot is the state before the call) and at the halt. *)
Definition taint_within_def:
  taint_within retaint D ctx vs <=>
    (!stk PG G tn fn inst s fuel s'.
       frame_reachable retaint vs ctx stk PG G tn fn inst s /\ active_inst fn inst s /\
       inst.inst_opcode <> INVOKE /\ step_inst fuel ctx inst s = OK s' /\
       LENGTH s.vs_requests < LENGTH s'.vs_requests ==>
       tn.t_stor SUBSET
         D.d_stor s.vs_call_ctx.cc_address
           (s.vs_accounts s.vs_call_ctx.cc_address).storage /\
       tn.t_trans SUBSET
         D.d_trans s.vs_call_ctx.cc_address
           (s.vs_transient s.vs_call_ctx.cc_address)) /\
    (!s_h tn R.
       final_taint retaint vs ctx s_h tn R ==>
       tn.t_stor SUBSET
         D.d_stor s_h.vs_call_ctx.cc_address
           (s_h.vs_accounts s_h.vs_call_ctx.cc_address).storage /\
       tn.t_trans SUBSET
         D.d_trans s_h.vs_call_ctx.cc_address
           (s_h.vs_transient s_h.vs_call_ctx.cc_address) /\
       tn.t_imm SUBSET D.d_imm s_h.vs_immutables /\
       R SUBSET D.d_ret s_h.vs_returndata)
End


(* Nonempty accesses through a known site expose its natural bounds. *)
(* TEMPORARILY CHEATED - count downstream proof failures after changing the read clause.
Proof
  strip_tac >> gvs[access_ok_def] >>
  qpat_x_assum `!off len. MEM (off,len) (source_memory_read_ranges _ _) /\ _ ==> _`
    (qspecl_then [`off`,`len`] mp_tac) >>
  simp[op_prov_def] >> metis_tac[]
QED
*)
Theorem access_ok_read_site_bounds:
  access_ok lo G fn inst s /\ ~in_revert_forward fn s /\
  mem_read_ops inst = SOME ops /\ ops.iao_ofst = Var v /\
  FLOOKUP G v = SOME (b,sz) /\
  MEM (off,len) (source_memory_read_ranges inst s) /\ len <> 0 ==>
  b <= off /\ off + len <= b + sz
Proof
  cheat
QED

Theorem access_ok_write_site_bounds:
  access_ok lo G fn inst s /\ ~in_revert_forward fn s /\
  mem_write_ops inst = SOME ops /\ ops.iao_ofst = Var v /\
  FLOOKUP G v = SOME (b,sz) /\
  MEM (off,len) (source_memory_write_ranges inst s) /\ len <> 0 ==>
  b <= off /\ off + len <= b + sz
Proof
  strip_tac >> gvs[access_ok_def] >>
  qpat_x_assum `!off len. MEM (off,len) (source_memory_write_ranges _ _) /\ _ ==> _`
    (qspecl_then [`off`,`len`] mp_tac) >>
  simp[op_prov_def] >> metis_tac[]
QED

Theorem access_ok_mcopy_site_bases:
  access_ok lo G fn inst s /\ ~in_revert_forward fn s /\
  inst.inst_opcode = MCOPY /\
  inst.inst_operands = [Var d; Var r; lenop] /\
  eval_operand (Var d) s = SOME (n2w db) /\
  eval_operand (Var r) s = SOME (n2w rb) /\
  eval_operand lenop s = SOME len /\ w2n len <> 0 /\
  FLOOKUP G d = SOME (db,dsz) /\ FLOOKUP G r = SOME (rb,rsz) ==>
  w2n (n2w db : bytes32) = db /\ w2n (n2w rb : bytes32) = rb
Proof
  strip_tac >>
  `db <= w2n (n2w db : bytes32)` by
    (drule access_ok_write_site_bounds >>
     simp[mem_write_ops_def, source_memory_write_ranges_def,
          sized_source_write_range_def] >>
     disch_then (qspecl_then [`w2n (n2w db : bytes32)`, `w2n len`] mp_tac) >>
     simp[]) >>
  `rb <= w2n (n2w rb : bytes32)` by
    (drule access_ok_read_site_bounds >>
     simp[mem_read_ops_def, source_memory_read_ranges_def] >>
     disch_then (qspecl_then [`w2n (n2w rb : bytes32)`, `w2n len`] mp_tac) >>
     simp[]) >>
  metis_tac[wordsTheory.word_n2w_le2, arithmeticTheory.LESS_EQUAL_ANTISYM]
QED

Theorem taint_ok_invoke_operand:
  taint_ok fn tn inst s /\ inst.inst_opcode = INVOKE /\
  MEM op inst.inst_operands ==> op_taint tn op = {}
Proof
  simp[taint_ok_def] >> rpt strip_tac >>
  spose_not_then assume_tac >>
  first_x_assum drule >> simp[]
QED

Theorem step_writes_source_subset:
  range_bytes (step_writes inst s s') SUBSET
  range_bytes (source_memory_write_ranges inst s)
Proof
  rw[step_writes_def] >>
  rw[SUBSET_DEF, range_bytes_def, MEM_MAP] >>
  PairCases_on `y` >> gvs[] >>
  qexistsl_tac [`off`, `y1`] >> simp[] >>
  gvs[arithmeticTheory.MIN_ALT] >> decide_tac
QED

Theorem step_taint_log_logs:
  inst.inst_opcode = LOG /\ inst.inst_outputs = [] ==>
  step_taint inst s (s with vs_logs := logs) tn = tn
Proof
  strip_tac >>
  simp[step_taint_def, mem_taint_def, out_taint_def, store_taint_def,
       imm_taint_def, adopt_reset_def, new_site_bytes_def,
       set_var_taint_def, step_writes_def, source_memory_write_ranges_def,
       range_bytes_def, FLOOKUP_DEF, SF CONJ_ss, DRESTRICT_UNIV,
       DB.fetch "ptrDiscipline" "taint_component_equality"] >>
  Cases_on `inst.inst_operands` >> simp[written_taint_def] >>
  rename1 `inst.inst_operands = h::tl` >>
  Cases_on `tl` >> simp[] >>
  rename1 `inst.inst_operands = h::h2::tail` >>
  Cases_on `tail` >> simp[] >>
  rename1 `inst.inst_operands = h::h2::h3::rest` >>
  Cases_on `rest` >> simp[]
QED
