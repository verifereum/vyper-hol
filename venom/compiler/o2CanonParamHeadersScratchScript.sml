(* Scratch, statements only: the canonical parameter prefix from the weak
   parameter layout across MakeSSA, and its carry across Mem2Var.  Every
   Theorem is admitted. *)
Theory o2CanonParamHeadersScratch
Ancestors
  paramLayout callLayoutDefs venomWf venomInst o1PassContract o2PassContract
  o2UnitShapeDefs venomPassDispatcher venomFnScheduleRunner mem2varDefs list

(* The local overloads prefix_rewrite and block_prefix_rewrite of
   o2RowPseudos, written out. *)
val prefix_rewrite = ``
  \(i:instruction) (js:instruction list).
    EVERY (\j. is_pseudo j.inst_opcode <=> is_pseudo i.inst_opcode) js /\
    (if is_param_opcode i.inst_opcode then
       ?j. js = [j] /\ j.inst_opcode = i.inst_opcode /\
           (!k. param_inst_at k i ==> param_inst_at k j)
     else no_param_insts js)``;
val block_prefix_rewrite = ``
  \(a:basic_block) (b:basic_block).
    ?chunks. b.bb_instructions = FLAT chunks /\
             LIST_REL ^prefix_rewrite a.bb_instructions chunks``;

Theorem param_layout_pseudos_canonical_param_prefix:
  param_layout_ok g /\ fn_pseudos_prefix g /\ first_block_no_phi g ==>
  canonical_param_prefix g
Proof
  cheat
QED

Theorem o2_make_ssa_param_layout_canonical_param_prefix:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_MakeSSA) unit s f out /\
    o1_fn_shape_at ShapeO2 unit.cu_context f /\ param_layout_ok f ==>
    canonical_param_prefix out.fpo_function
Proof
  cheat
QED

Theorem m2v_prefix_rewrite:
  m2v_transform_function_supply s f = SOME (g,s') ==>
  LIST_REL ^block_prefix_rewrite f.fn_blocks g.fn_blocks
Proof
  cheat
QED

Theorem o2_mem2var_canonical_params:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_Mem2Var) unit s f out /\
    canonical_param_prefix f ==>
    canonical_param_prefix out.fpo_function
Proof
  cheat
QED

val () = app (fn (name, th) =>
    print ("HEADER " ^ name ^ "\n" ^ term_to_string (concl th) ^ "\n"))
  [("param_layout_pseudos_canonical_param_prefix",
    param_layout_pseudos_canonical_param_prefix),
   ("o2_make_ssa_param_layout_canonical_param_prefix",
    o2_make_ssa_param_layout_canonical_param_prefix),
   ("m2v_prefix_rewrite", m2v_prefix_rewrite),
   ("o2_mem2var_canonical_params", o2_mem2var_canonical_params)];
