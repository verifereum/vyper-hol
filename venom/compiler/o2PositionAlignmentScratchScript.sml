(*
 * Scratch: one function and its rewrite, paired position by position inside
 * each block.  STATED, NOT PROVED.
 *
 * It covers a pass that edits instructions in place and inserts others inside
 * a block.  It does not cover a pass that merges or cuts blocks.
 *)
Theory o2PositionAlignmentScratch
Ancestors
  pointerConfinedDefs venomWf venomInst venomState venomExecProofs venomExecProps venomFnInstsProofs unitShapeDefs lowerDloadPtrClosure pointerConfinedProps o1LowerDloadClosure[qualified] list pred_set

val _ = hide "pairing";

(* Blocks are paired by label.  pairing l i is the result position of the source
   position i in the block l, in the source's order.  rewrite relates the two
   instructions of a pair, and a result position without a source position
   satisfies inserted.  D is the set of names both of them speak of. *)
Definition position_alignment_def:
  position_alignment rewrite inserted pairing (D:string set) fn g <=>
    !l b t.
      lookup_block l fn.fn_blocks = SOME b /\
      lookup_block l g.fn_blocks = SOME t ==>
      (!i j. i < j /\ j < LENGTH b.bb_instructions ==>
             pairing l i < pairing l j) /\
      (!i. i < LENGTH b.bb_instructions ==>
           pairing l i < LENGTH t.bb_instructions /\
           rewrite D (EL i b.bb_instructions)
             (EL (pairing l i) t.bb_instructions)) /\
      (!k. k < LENGTH t.bb_instructions /\
           (!i. i < LENGTH b.bb_instructions ==> pairing l i <> k) ==>
           inserted D (EL k t.bb_instructions))
End

(* Two pseudo instructions of the block b, labelled l, that a stable partition
   of its pseudo prefix swaps: the first is moved behind the second. *)
Definition prefix_crossed_def:
  prefix_crossed moved l b i j <=>
    i < j /\ j < LENGTH b.bb_instructions /\ moved l i /\ ~moved l j /\
    is_pseudo (EL i b.bb_instructions).inst_opcode /\
    is_pseudo (EL j b.bb_instructions).inst_opcode
End

(* position_alignment for a pass that also partitions each block's pseudo
   prefix or drops instructions.  A source position is dropped or has its
   result position.  Among the kept ones the moved instructions stand behind
   the others of the prefix, each kind in the source's order, and every other
   pair keeps its order.  pairing is free at a dropped position. *)
Definition partition_alignment_def:
  partition_alignment rewrite inserted pairing moved dropped (D:string set) fn g <=>
    !l b t.
      lookup_block l fn.fn_blocks = SOME b /\
      lookup_block l g.fn_blocks = SOME t ==>
      (!i j. i < j /\ j < LENGTH b.bb_instructions /\
             ~dropped l i /\ ~dropped l j ==>
             if prefix_crossed moved l b i j then pairing l j < pairing l i
             else pairing l i < pairing l j) /\
      (!i. i < LENGTH b.bb_instructions /\ ~dropped l i ==>
           pairing l i < LENGTH t.bb_instructions /\
           rewrite D (EL i b.bb_instructions)
             (EL (pairing l i) t.bb_instructions)) /\
      (!k. k < LENGTH t.bb_instructions /\
           (!i. i < LENGTH b.bb_instructions /\ ~dropped l i ==>
                pairing l i <> k) ==>
           inserted D (EL k t.bb_instructions))
End

Theorem position_alignment_partition:
  position_alignment rewrite inserted pairing D fn g <=>
  partition_alignment rewrite inserted pairing (\l i. F) (\l i. F) D fn g
Proof
  simp[position_alignment_def, partition_alignment_def, prefix_crossed_def]
QED

(* The instruction j does not read v where a writer of v was moved behind
   it. *)
Definition prefix_reader_clear_def:
  prefix_reader_clear moved v l b j <=>
    !i. prefix_crossed moved l b i j /\
        MEM v (EL i b.bb_instructions).inst_outputs ==>
        ~MEM (Var v) (EL j b.bb_instructions).inst_operands
End

Theorem partition_alignment_source:
  partition_alignment rewrite inserted pairing moved dropped D fn g /\
  lookup_block l fn.fn_blocks = SOME b /\
  lookup_block l g.fn_blocks = SOME t /\
  k < LENGTH t.bb_instructions ==>
  inserted D (EL k t.bb_instructions) \/
  ?i. i < LENGTH b.bb_instructions /\ ~dropped l i /\ k = pairing l i /\
      rewrite D (EL i b.bb_instructions) (EL k t.bb_instructions)
Proof
  simp[partition_alignment_def] >> metis_tac[]
QED

Theorem position_alignment_source:
  position_alignment rewrite inserted pairing D fn g /\
  lookup_block l fn.fn_blocks = SOME b /\
  lookup_block l g.fn_blocks = SOME t /\
  k < LENGTH t.bb_instructions ==>
  inserted D (EL k t.bb_instructions) \/
  ?i. i < LENGTH b.bb_instructions /\ k = pairing l i /\
      rewrite D (EL i b.bb_instructions) (EL k t.bb_instructions)
Proof
  rewrite_tac[position_alignment_partition] >>
  strip_tac >> mp_tac (Q.INST [`moved` |-> `\l i. F`, `dropped` |-> `\l i. F`]
    partition_alignment_source) >> simp[] >> metis_tac[]
QED

(* A reader of D in the result is inserted, or is the image, at the paired
   position, of a source instruction that reads a name of D.  The condition on
   the rewrite is asked at the source function's own instructions, so an
   instance has whatever is known of that function, such as its pointer row. *)
Triviality partition_instruction:
  wf_function g /\ fn_labels g = fn_labels fn /\
  partition_alignment rewrite inserted pairing moved dropped D fn g /\
  MEM inst (fn_insts g) ==>
  inserted D inst \/
  ?b k t.
    MEM b fn.fn_blocks /\ k < LENGTH b.bb_instructions /\
    ~dropped b.bb_label k /\
    lookup_block b.bb_label g.fn_blocks = SOME t /\
    pairing b.bb_label k < LENGTH t.bb_instructions /\
    inst = EL (pairing b.bb_label k) t.bb_instructions /\
    rewrite D (EL k b.bb_instructions) inst
Proof
  strip_tac >>
  qpat_x_assum `MEM inst (fn_insts g)` mp_tac >> simp[fn_insts_def,MEM_fn_insts_blocks_iff] >> strip_tac >>
  `?k. k < LENGTH bb.bb_instructions /\ inst = EL k bb.bb_instructions` by metis_tac[MEM_EL] >>
  `?b. lookup_block bb.bb_label fn.fn_blocks = SOME b` by
    metis_tac[wf_lookup_block,fn_labels_def,lookup_block_labels_agree,optionTheory.IS_SOME_EXISTS] >>
  Cases_on `inserted D inst` >> simp[] >>
  `lookup_block bb.bb_label g.fn_blocks = SOME bb` by metis_tac[wf_lookup_block] >>
  `MEM b fn.fn_blocks /\ b.bb_label = bb.bb_label` by metis_tac[lookup_block_MEM,lookup_block_label] >>
  gvs[] >> drule_all partition_alignment_source >> simp[] >> strip_tac >>
  qexistsl_tac [`b`,`i`,`bb`] >> fs[] >>
  metis_tac[]
QED

Theorem partition_alignment_readers:
  (!i j w. MEM i (fn_insts fn) /\ rewrite D i j /\
           w IN D /\ MEM (Var w) j.inst_operands ==>
           ?u. u IN D /\ MEM (Var u) i.inst_operands) /\
  wf_function g /\ fn_labels g = fn_labels fn /\
  partition_alignment rewrite inserted pairing moved dropped D fn g /\
  MEM inst (fn_insts g) /\ w IN D /\ MEM (Var w) inst.inst_operands ==>
  inserted D inst \/
  ?b k t u.
    MEM b fn.fn_blocks /\ k < LENGTH b.bb_instructions /\
    ~dropped b.bb_label k /\
    lookup_block b.bb_label g.fn_blocks = SOME t /\
    pairing b.bb_label k < LENGTH t.bb_instructions /\
    inst = EL (pairing b.bb_label k) t.bb_instructions /\
    rewrite D (EL k b.bb_instructions) inst /\
    u IN D /\ MEM (Var u) (EL k b.bb_instructions).inst_operands
Proof
  strip_tac >> drule_all partition_instruction >> strip_tac >> metis_tac[MEM_fn_insts,EL_MEM]
QED

Theorem position_alignment_readers:
  (!i j w. MEM i (fn_insts fn) /\ rewrite D i j /\
           w IN D /\ MEM (Var w) j.inst_operands ==>
           ?u. u IN D /\ MEM (Var u) i.inst_operands) /\
  wf_function g /\ fn_labels g = fn_labels fn /\
  position_alignment rewrite inserted pairing D fn g /\
  MEM inst (fn_insts g) /\ w IN D /\ MEM (Var w) inst.inst_operands ==>
  inserted D inst \/
  ?b k t u.
    MEM b fn.fn_blocks /\ k < LENGTH b.bb_instructions /\
    lookup_block b.bb_label g.fn_blocks = SOME t /\
    pairing b.bb_label k < LENGTH t.bb_instructions /\
    inst = EL (pairing b.bb_label k) t.bb_instructions /\
    rewrite D (EL k b.bb_instructions) inst /\
    u IN D /\ MEM (Var u) (EL k b.bb_instructions).inst_operands
Proof
  rewrite_tac[position_alignment_partition] >>
  strip_tac >> mp_tac (Q.INST [`moved` |-> `\l i. F`, `dropped` |-> `\l i. F`]
    partition_alignment_readers) >> simp[] >> metis_tac[]
QED

(* The two conditions concern pointer-preserving results only: such a result
   that reads a name of D comes from a pointer-preserving source that reads the
   same name and defines the same outputs, and none is inserted.  The first is
   asked at the source function's own instructions, as above. *)
Theorem partition_alignment_pointer_subset:
  FINITE roots /\ D = pointer_derived_vars fn roots /\
  (!i j w.
     MEM i (fn_insts fn) /\ rewrite D i j /\
     is_pointer_preserving_op j.inst_opcode /\
     w IN D /\ MEM (Var w) j.inst_operands ==>
     is_pointer_preserving_op i.inst_opcode /\
     (?u. u IN D /\ MEM (Var u) i.inst_operands) /\
     set j.inst_outputs SUBSET set i.inst_outputs) /\
  (!j w.
     inserted D j /\ is_pointer_preserving_op j.inst_opcode /\ w IN D ==>
     ~MEM (Var w) j.inst_operands) /\
  wf_function g /\ fn_labels g = fn_labels fn /\
  partition_alignment rewrite inserted pairing moved dropped D fn g ==>
  pointer_derived_vars g roots SUBSET pointer_derived_vars fn roots
Proof
  strip_tac >> irule o1LowerDloadClosureTheory.pointer_derived_vars_least >> simp[] >> conj_tac
  >- (rpt strip_tac >>
      drule_all partition_instruction >> strip_tac
      >- metis_tac[] >>
      `MEM (EL k b.bb_instructions) (fn_insts fn)` by metis_tac[MEM_fn_insts,EL_MEM] >>
      first_x_assum (qspecl_then [`EL k b.bb_instructions`,`inst`,`u`] mp_tac) >>
      fs[SUBSET_DEF] >> metis_tac[pointer_derived_vars_edge])
  >> simp[SUBSET_DEF] >> metis_tac[roots_in_pointer_derived_vars]
QED

Theorem position_alignment_pointer_subset:
  FINITE roots /\ D = pointer_derived_vars fn roots /\
  (!i j w.
     MEM i (fn_insts fn) /\ rewrite D i j /\
     is_pointer_preserving_op j.inst_opcode /\
     w IN D /\ MEM (Var w) j.inst_operands ==>
     is_pointer_preserving_op i.inst_opcode /\
     MEM (Var w) i.inst_operands /\
     set j.inst_outputs SUBSET set i.inst_outputs) /\
  (!j w.
     inserted D j /\ is_pointer_preserving_op j.inst_opcode /\ w IN D ==>
     ~MEM (Var w) j.inst_operands) /\
  wf_function g /\ fn_labels g = fn_labels fn /\
  position_alignment rewrite inserted pairing D fn g ==>
  pointer_derived_vars g roots SUBSET pointer_derived_vars fn roots
Proof
  rewrite_tac[position_alignment_partition] >>
  strip_tac >> mp_tac (Q.INST [`moved` |-> `\l i. F`, `dropped` |-> `\l i. F`]
    partition_alignment_pointer_subset) >> simp[] >> metis_tac[]
QED

(* The same along partition_alignment, its first condition weaker: the source
   may read another name of D. *)
