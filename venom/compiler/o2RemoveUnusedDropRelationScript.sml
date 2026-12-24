Theory o2RemoveUnusedDropRelation
Ancestors
  o1LowerDloadJointRelation o1LowerDloadEnvironment o1LowerDloadOccurrence
  o1LowerDloadRelocationKernel o1LowerDloadShared ptrDiscipline unitShapeDefs o1LowerDloadOpaque
  irSupply venomState venomInst venomExecSemantics finite_map list sorting

Definition unused_alloca_drop_def:
  unused_alloca_drop fn fn' <=>
    ?Q. fn' = fn with fn_blocks := MAP (\bb. bb with bb_instructions :=
                                             FILTER (\i. ~Q i) bb.bb_instructions) fn.fn_blocks /\
        !bb i. MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions /\ Q i ==>
          i.inst_opcode = ALLOCA /\
          !v bb' j. MEM v i.inst_outputs /\ MEM bb' fn.fn_blocks /\
                    MEM j bb'.bb_instructions ==> ~MEM (Var v) j.inst_operands
End

Definition drop_control_def:
  drop_control func target s t <=>
    s.vs_current_bb = t.vs_current_bb /\ s.vs_prev_bb = t.vs_prev_bb /\
    ?bb. lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
      lookup_block t.vs_current_bb target.fn_blocks =
        SOME (bb with bb_instructions := FILTER (\i. MEM i (fn_insts target)) bb.bb_instructions) /\
      s.vs_inst_idx < LENGTH bb.bb_instructions /\
      t.vs_inst_idx = LENGTH (FILTER (\i. MEM i (fn_insts target)) (TAKE s.vs_inst_idx bb.bb_instructions))
End

Definition drop_frame_def:
  drop_frame sites lo owner func target HP s t <=>
    drop_control func target s t /\
    ld_params_agree sites HP s t /\
    ld_joint_allocas sites (FEMPTY : (num # num) |-> (num # num)) owner target t /\
    (!aid b z. MEM aid (fn_ir_inst_ids target) /\ FLOOKUP s.vs_allocas aid = SOME (b,z) ==>
       ?c. FLOOKUP sites (owner,aid) = SOME (b,c,z)) /\
    (!aid b c z. FLOOKUP sites (owner,aid) = SOME (b,c,z) ==>
       b+z <= s.vs_alloca_next /\ c+z <= t.vs_alloca_next) /\
    lo <= t.vs_alloca_next /\ t.vs_alloca_next <= s.vs_alloca_next /\
    s.vs_alloca_next < dimword (:256)
End

Definition drop_saved_def:
  (drop_saved C' sites lo [] stk ts <=> stk = [] /\ ts = []) /\
  (drop_saved C' sites lo (u::U) stk ts <=>
    ?f fs t rest target. stk = f::fs /\ ts = t::rest /\
      lookup_function f.cf_fn.fn_name C'.ctx_functions = SOME target /\
      unused_alloca_drop f.cf_fn target /\
      drop_frame sites lo u.of_owner f.cf_fn target u.of_params f.cf_state t /\
      ld_env_agree sites target u.of_prov (entry_taint with t_var := f.cf_tvar) f.cf_state t /\
      ld_joint_local_fields f.cf_state t /\
      drop_saved C' sites lo U fs rest)
End

Definition drop_boundary_def:
  drop_boundary vs C C' lo D stk PG G tn func inst s t n a U B HP H sites ts <=>
    occ_frame_reachable vs C stk PG G tn func inst s n a U B HP H /\
    occurrence_annotation_ok (dyn_floor C vs) n a U B HP H stk PG G s /\
    (?target. lookup_function func.fn_name C'.ctx_functions = SOME target /\
      unused_alloca_drop func target /\
      drop_frame sites lo a func target HP s t /\
      ld_joint_core (dyn_floor C vs) lo D (a::MAP (\u. u.of_owner) U) B H G sites target tn s t) /\
    drop_saved C' sites lo U stk ts /\
    SORTED (\x y. y.vs_alloca_next <= x.vs_alloca_next) (t::ts)
End

Theorem drop_boundary_core:
  drop_boundary vs C C' lo D stk PG G tn func inst s t n a U B HP H sites ts /\
  lookup_function func.fn_name C'.ctx_functions = SOME target ==>
  ld_joint_core (dyn_floor C vs) lo D (a::MAP (\u. u.of_owner) U) B H G sites target tn s t
Proof
  simp[drop_boundary_def] >> rpt strip_tac >> gvs[]
QED
