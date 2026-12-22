Theory functionInlinerScopedCountBoundarySupport
Ancestors
  memLocDefs
  functionInlinerDecodeHeadroom
  functionInlinerRestoreLive
  functionInlinerScopedCountDefs
  functionInlinerScopedFitCuts
  functionInlinerScopedRoom
  functionInlinerSiteAccessWindow
  functionInlinerSiteFitAllocGeometry
  functionInlinerSiteFitBlock
  functionInlinerSiteFitOrdinarySupport
  functionInlinerSiteGuard
  functionInlinerSiteReachAllocate
  functionInlinerSiteReachBranch
  functionInlinerSiteReachBranchPhiInputs
  functionInlinerSiteReachCalls
  functionInlinerSiteReachEffects
  functionInlinerSiteReachFit
  functionInlinerSiteReachForward
  functionInlinerSiteReachMemoryBytes
  functionInlinerSiteReachMemorySharedInputs
  functionInlinerSiteReachMemoryStep
  functionInlinerSiteReachOperands
  functionInlinerSiteReachOrdinaryPost
  functionInlinerSiteReachRanges
  functionInlinerSiteReachRewrite
  functionInlinerSiteReachScalar
  functionInlinerSiteReachScalarInputs
  functionInlinerSiteReachSync
  functionInlinerSiteReplayAdvanceMemoryArgs
  functionInlinerSiteReplayExit
  functionInlinerSiteRun
  functionInlinerSiteScalarStep
  functionInlinerSiteShape
  functionInlinerSpliceHistory
  lowerDloadPtrRetpcClean lowerDloadPtrRawReachable
  loweringBudgetPathDeterminism loweringBudgetStoreRecorder
  loweringCallBudgetHistory ptrDiscipline venomInst contextCodegenRel
  list rich_list
  o2FunctionInlinerContract

(* Diagnostic only. Original exported statements from the scoped line. *)

Theorem aligned_clean_operand:
  inl_R lo D tn sites dyn clone_ids (f::fs) t /\
  occurrence_env_ok fl B owners f.if_occ f.if_prov /\ f.if_tvar = tn.t_var /\
  (!v. op = Var v ==> v IN FDOM f.if_state.vs_vars /\ ~retpc_var f.if_fn v) /\
  op_prov f.if_prov op = NONE /\ op_taint tn op = {} ==>
  eval_operand (inl_map_operand f.if_var op) t = eval_operand op f.if_state
Proof
  cheat
QED

Theorem aligned_position_fields_at:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inl_site_frame_position site f fs a /\ wf_function f.if_fn /\
  active_inst f.if_fn i f.if_state /\ i.inst_opcode <> PHI /\
  active_inst a.ia_fn j a.ia_state ==>
  aligned_inst_fields f.if_var i j
Proof
  cheat
QED

Theorem branch_operand_untainted:
  taint_ok fn tn inst s ==> inst.inst_opcode = ti.inst_opcode ==>
  MEM ti.inst_opcode [JNZ; DJMP] /\
  (!u. MEM (Var u) ti.inst_operands ==>
       ?v. MEM (Var v) inst.inst_operands /\ op_taint ttn (Var u) SUBSET op_taint tn (Var v)) /\
  MEM top ti.inst_operands ==> op_taint ttn top = {}
Proof
  cheat
QED

Theorem dload_frame_retpc_prov_clean:
  !vs C stk PG G tn fn inst s.
    frame_reachable F vs C stk PG G tn fn inst s ==>
    EVERY wf_function C.ctx_functions /\
    (!f i t. raw_reachable vs C f i t ==> retpc_shape_ok f) ==>
    MEM fn C.ctx_functions /\
    (!v. retpc_var fn v ==> FLOOKUP G v = NONE) /\
    (!cf. MEM cf stk ==> MEM cf.cf_fn C.ctx_functions /\
      !v. retpc_var cf.cf_fn v ==> FLOOKUP cf.cf_prov v = NONE)
Proof
  cheat
QED

Theorem inl_advance_mload_ranges:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_operands_mapped f.if_var i j /\ inst_wf i /\ i.inst_opcode = MLOAD /\
  active_inst f.if_fn i f.if_state /\ opaque_use_ok f.if_fn /\
  access_ok lo f.if_prov (f.if_fn with fn_blocks := []) i f.if_state /\
  taint_ok f.if_fn tn i f.if_state /\ occurrence_env_ok fl B owners f.if_occ f.if_prov /\
  ld_joint_erasure sites B /\ ld_joint_geometry sites FEMPTY lo owners /\
  inl_dynamic_geometry fl dyn f.if_state t /\ step_inst_base i f.if_state = OK post ==>
  ?op v x y.
    i.inst_operands = [op] /\ i.inst_outputs = [v] /\
    j.inst_operands = [inl_map_operand f.if_var op] /\
    eval_operand op f.if_state = SOME x /\
    eval_operand (inl_map_operand f.if_var op) t = SOME y /\
    !k mask. k < 32 /\ w2n x + k NOTIN mask ==>
      inl_memory_demand sites dyn lo mask (w2n x + k) (w2n y + k)
Proof
  cheat
QED

Theorem inl_decode_forward_room_from_opening:
  inl_scratch_live_values {} saved dyn f t opening_fmp /\
  (!id b c z. FLOOKUP sites id = SOME (b,c,z) ==> c+z < 2 ** 254) /\
  (!b z c. FLOOKUP saved (b,z) = SOME c ==> c+z <= w2n opening_fmp) /\
  (!b c. FLOOKUP dyn (b,0) <> SOME c) /\
  w2n opening_fmp < 2 ** 254 ==>
  inl_decode_forward_room sites dyn f t
Proof
  cheat
QED

Theorem inl_decode_no_stale_reads_union:
  inl_decode_no_stale_reads left code /\ inl_decode_no_stale_reads right code ==>
  inl_decode_no_stale_reads (left UNION right) code
Proof
  cheat
QED

Theorem inl_fit_affine_inputs:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  MEM i.inst_opcode [ADD;SUB] /\
  (!a b. i.inst_operands = [a;b] ==>
    op_prov f.if_prov b = NONE \/ i.inst_opcode = ADD /\ op_prov f.if_prov a = NONE) /\
  active_inst f.if_fn i f.if_state /\ opaque_use_ok f.if_fn /\
  taint_ok f.if_fn tn i f.if_state /\
  occurrence_env_ok fl B owners f.if_occ f.if_prov /\
  step_inst_base i f.if_state = OK post ==>
  ?a b v x z y w. i.inst_operands = [a;b] /\ i.inst_outputs = [v] /\
    eval_operand a f.if_state = SOME x /\ eval_operand b f.if_state = SOME z /\
    eval_operand (inl_map_operand f.if_var a) t = SOME y /\
    eval_operand (inl_map_operand f.if_var b) t = SOME w /\
    inl_value_agree_bounded sites dyn (w2n t.vs_fmp) (op_prov f.if_occ a) (op_prov f.if_prov a) {} x y /\
    inl_value_agree_bounded sites dyn (w2n t.vs_fmp) (op_prov f.if_occ b) (op_prov f.if_prov b) {} z w /\
    (op_prov f.if_occ b = NONE /\ op_prov f.if_prov b = NONE \/
     i.inst_opcode = ADD /\ op_prov f.if_occ a = NONE /\ op_prov f.if_prov a = NONE)
Proof
  cheat
QED

Theorem inl_fit_block_shape_at:
  inliner_shape_ok_at shape C /\ raw_reachable vs C fn i s ==>
  wf_function fn /\ opaque_use_ok fn /\ fn_inst_wf fn /\ fn_defs_reach_uses fn /\
  MEM fn (reachable_ctx C).ctx_functions /\
  EVERY (\j. inst_shape_ok_at shape j /\ inst_wf j /\
     (j.inst_opcode = PHI ==>
      EVERY (\op. !l. op = Label l ==> MEM l (fn_labels fn)) j.inst_operands))
    (fn_insts fn)
Proof
  cheat
QED

Theorem inl_fit_live_site_frontier_projected:
  inl_site_boundary_projected discarded vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  occurrence_annotation_ok fl n owner U B HP H stk PG G s /\
  vs.vs_allocas = FEMPTY /\
  FLOOKUP sites (owner',aid) = SOME (b,c,z) ==>
  c+z <= a.ia_state.vs_alloca_next
Proof
  cheat
QED

Theorem inl_fit_masked_binary_inputs:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  MEM i.inst_opcode [SHL;SHR;SAR;MUL] /\
  active_inst f.if_fn i f.if_state /\ opaque_use_ok f.if_fn /\ MEM i (fn_insts f.if_fn) /\
  taint_ok f.if_fn tn i f.if_state /\
  (!op. MEM op i.inst_operands ==> op_prov f.if_prov op = NONE /\ op_prov f.if_occ op = NONE) /\
  step_inst_base i f.if_state = OK post ==>
  ?a b v x z y w. i.inst_operands = [a;b] /\ i.inst_outputs = [v] /\
    eval_operand a f.if_state = SOME x /\ eval_operand b f.if_state = SOME z /\
    eval_operand (inl_map_operand f.if_var a) t = SOME y /\
    eval_operand (inl_map_operand f.if_var b) t = SOME w /\
    word_agree_except (op_taint tn a) x y /\ word_agree_except (op_taint tn b) z w /\
    (i.inst_opcode <> MUL ==> x = y) /\
    (i.inst_opcode = MUL ==>
      (op_taint tn a = {} \/ (op_taint tn b = {} /\ (z = 0w \/ z = 1w))) /\
      (op_taint tn b = {} \/ (op_taint tn a = {} /\ (x = 0w \/ x = 1w))))
Proof
  cheat
QED

Theorem inl_fit_match_branch_at:
  inl_site_layout C C' id ist ist' site /\
  inl_at_activation vs C' a /\ inl_site_frame_position site f fs a /\
  inliner_shape_ok_at shape C /\ MEM f.if_fn (reachable_ctx C).ctx_functions /\
  wf_function f.if_fn /\ active_inst f.if_fn i f.if_state /\
  inst_shape_ok_at shape i /\ is_terminator i.inst_opcode /\ ~f.if_state.vs_halted /\
  step_inst fuel C i f.if_state = OK sp /\ enters_block f.if_fn sp sn /\
  (!op x. MEM op i.inst_operands /\ eval_operand op f.if_state = SOME x ==>
     eval_operand (inl_map_operand f.if_var op) a.ia_state = SOME x) /\
  inl_R lo D tn sites dyn ids (f::fs) a.ia_state ==>
  ?l t. sp = jump_to l f.if_state /\ MEM l (get_successors i) /\
     t = jump_to (if fs = [] then l else STRCAT site.site_prefix l) a.ia_state /\
     is_terminator a.ia_inst.inst_opcode /\ t.vs_halted = sp.vs_halted /\
     step_inst 0 C' a.ia_inst a.ia_state = OK t /\
     inl_R lo D tn sites dyn ids ((f with if_state := sp)::fs) t
Proof
  cheat
QED

Theorem inl_fit_match_retained_djmp_selector:
  inl_site_layout C C' id ist ist' site /\
  inl_at_activation vs C' a /\ inl_site_frame_position site f [] a /\
  wf_function f.if_fn /\ active_inst f.if_fn i f.if_state /\
  i.inst_opcode = DJMP /\ ~f.if_state.vs_halted /\
  (!sc labels. i.inst_operands = sc::labels ==>
    eval_operand sc f.if_state = eval_operand sc a.ia_state) /\
  ((?sp. step_inst fuel C i f.if_state = OK sp) \/
   (?tp. step_inst 0 C' a.ia_inst a.ia_state = OK tp)) /\
  inl_R lo D tn sites dyn ids [f] a.ia_state ==>
  ?l. MEM l (get_successors i) /\
    step_inst 0 C i f.if_state = OK (jump_to l f.if_state) /\
    a.ia_inst = i /\ ~(jump_to l a.ia_state).vs_halted /\
    step_inst 0 C' a.ia_inst a.ia_state = OK (jump_to l a.ia_state) /\
    inl_R lo D tn sites dyn ids [f with if_state := jump_to l f.if_state]
      (jump_to l a.ia_state)
Proof
  cheat
QED

Theorem inl_projected_alloca_taints:
  i.inst_opcode = ALLOCA /\ j.inst_opcode = ALLOCA /\
  i.inst_operands = [Lit sz] /\ j.inst_operands = [Lit sz] /\
  i.inst_outputs = [v] /\ j.inst_outputs = [w] /\
  step_inst_base i s = OK sp /\ step_inst_base j t = OK tp /\
  FLOOKUP sp.vs_allocas i.inst_id = SOME (b,z) /\
  FLOOKUP tp.vs_allocas j.inst_id = SOME (c,z) /\
  (!b0 z0. FLOOKUP s.vs_allocas i.inst_id = SOME (b0,z0) ==>
    FLOOKUP sites key = SOME (b,c,z) /\ FLOOKUP t.vs_allocas j.inst_id = SOME (c,z)) /\
  (FLOOKUP s.vs_allocas i.inst_id = NONE ==> FLOOKUP sites key = NONE) /\
  ld_joint_geometry (sites |+ (key,(b,c,z))) (FEMPTY : (num # num) |-> (num # num)) lo owners /\
  (!d l e. FLOOKUP dyn (d,l) = SOME e ==> c+z <= e) /\
  inl_reach_shared_taint tn tt /\ inl_reach_mem_taint lo sites dyn tn tt ==>
  inl_reach_shared_taint (step_taint i s sp tn) (step_taint j t tp tt) /\
  inl_reach_mem_taint lo (sites |+ (key,(b,c,z))) dyn
    (step_taint i s sp tn) (step_taint j t tp tt)
Proof
  cheat
QED

Theorem inl_projected_dalloca_live_ghosts:
  inl_frame_projection discarded f s G H tn.t_var /\
  inl_frame_projection (discarded DIFF set i.inst_outputs) g post
    (step_prov PG G i sp) (occurrence_step f.if_owner HP H i sp)
    (step_taint i s sp tn).t_var /\
  inl_reach_live_ghost discarded sites dyn f tG tt.t_var /\
  i.inst_opcode = DALLOCA /\ j.inst_opcode = DALLOCA /\
  i.inst_operands = [op] /\ j.inst_operands = [rop] /\ i.inst_outputs = [v] /\
  eval_operand op s = SOME sz /\ eval_operand rop t = SOME sz /\
  dalloca_no_wrap i s /\ dalloca_no_wrap j t /\
  step_inst_base i s = OK sp /\ step_inst_base j t = OK tp /\
  dyn SUBMAP dyn' /\
  dyn' = (if venomLayout$ceil32 (w2n sz) = 0 then dyn else
    dyn |+ ((w2n s.vs_fmp,venomLayout$ceil32 (w2n sz)),w2n t.vs_fmp)) /\
  g.if_var = f.if_var /\ inl_effect_outputs f fs i j /\
  FDOM post.vs_vars SUBSET FDOM s.vs_vars UNION set i.inst_outputs ==>
  inl_reach_live_ghost (discarded DIFF set i.inst_outputs) sites dyn' g
    (step_prov tPG tG j tp) (step_taint j t tp tt).t_var
Proof
  cheat
QED

Theorem inl_projected_dalloca_taints:
  i.inst_opcode = DALLOCA /\ j.inst_opcode = DALLOCA /\
  i.inst_operands = [op] /\ j.inst_operands = [rop] /\
  i.inst_outputs = [v] /\ j.inst_outputs = [w] /\
  eval_operand op s = SOME sz /\ eval_operand rop t = SOME sz /\
  step_inst_base i s = OK sp /\ step_inst_base j t = OK tp /\
  w2n sp.vs_fmp = w2n s.vs_fmp + venomLayout$ceil32 (w2n sz) /\
  w2n tp.vs_fmp = w2n t.vs_fmp + venomLayout$ceil32 (w2n sz) /\
  fl <= w2n t.vs_fmp /\ ld_dyn_floor_ok fl lo sites FEMPTY /\
  inl_dynamic_geometry fl dyn s t /\
  inl_reach_shared_taint tn tt /\ inl_reach_mem_taint lo sites dyn tn tt ==>
  inl_reach_shared_taint (step_taint i s sp tn) (step_taint j t tp tt) /\
  inl_reach_mem_taint lo sites
    (if venomLayout$ceil32 (w2n sz) = 0 then dyn else
       dyn |+ ((w2n s.vs_fmp,venomLayout$ceil32 (w2n sz)),w2n t.vs_fmp))
    (step_taint i s sp tn) (step_taint j t tp tt)
Proof
  cheat
QED

Theorem inl_projected_decode_room_from_headroom:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  vs.vs_allocas = FEMPTY /\ a.ia_state.vs_alloca_next < 2 ** 254 /\
  (ctx_has_dalloca C ==> w2n a.ia_state.vs_fmp < 2 ** 254) ==>
  inl_decode_forward_room sites dyn f a.ia_state
Proof
  cheat
QED

Theorem inl_projected_memory_live_ghosts:
  inl_frame_projection discarded f s G H tn.t_var /\
  inl_frame_projection (discarded DIFF set i.inst_outputs) g post
    (step_prov PG G i sp) (occurrence_step f.if_owner HP H i sp)
    (step_taint i s sp tn).t_var /\
  inl_reach_live_ghost discarded sites dyn f tG tt.t_var /\
  inl_reach_memory_inputs R tn i s j t /\
  inl_reach_shared_taint tn tt /\ demand_taint R tn.t_mem tt.t_mem /\
  g.if_var = f.if_var /\ inl_effect_outputs f fs i j /\
  FDOM post.vs_vars SUBSET FDOM s.vs_vars UNION set i.inst_outputs ==>
  inl_reach_live_ghost (discarded DIFF set i.inst_outputs) sites dyn g
    (step_prov tPG tG j tp) (step_taint j t tp tt).t_var
Proof
  cheat
QED

Theorem inl_projected_memory_taint_step:
  inl_reach_memory_inputs (inl_memory_demand sites dyn lo {}) tn i s j t /\
  (!a b a' b'. inl_memory_demand sites dyn lo {} a b /\
    inl_memory_demand sites dyn lo {} a' b' ==> (a = a' <=> b = b')) /\
  LIST_REL (\a b. op_taint tt b SUBSET op_taint tn a) i.inst_operands j.inst_operands /\
  taint_var_bounded tt.t_var /\
  inl_reach_shared_taint tn tt /\ inl_reach_mem_taint lo sites dyn tn tt /\
  step_inst_base i s = OK sp /\ step_inst_base j t = OK tp ==>
  inl_reach_shared_taint (step_taint i s sp tn) (step_taint j t tp tt) /\
  inl_reach_mem_taint lo sites dyn (step_taint i s sp tn) (step_taint j t tp tt)
Proof
  cheat
QED

Theorem inl_reach_alloc_nodynamic:
  ~ctx_has_dalloca C /\ inl_dynamic_geometry (dyn_floor C vs) dyn s t ==>
  dyn = FEMPTY
Proof
  cheat
QED

Theorem inl_reach_branch_progress_at:
  inliner_shape_ok_at shape C /\ o1_run_state_ok vs /\
  frame_reachable F vs C stk PG G tn fn i s /\
  MEM i.inst_opcode [JMP;JNZ] ==>
  ?ev dst. joint_transition C (JointConfig stk PG G tn fn i s oms om hs h) ev dst
Proof
  cheat
QED

Theorem inl_reach_branch_progress_from_step:
  inliner_shape_ok_at shape C /\ o1_run_state_ok vs /\
  frame_reachable F vs C stk PG G tn fn i s /\
  is_terminator i.inst_opcode /\ step_inst_base i s = OK (jump_to l s) ==>
  ?ev dst. joint_transition C (JointConfig stk PG G tn fn i s oms om hs h) ev dst
Proof
  cheat
QED

Theorem inl_reach_byte_inputs_from_values_addr_only:
  MEM i.inst_opcode [MLOAD;MSTORE;MSTORE8;MCOPY;CALLDATACOPY;CODECOPY;
                     RETURNDATACOPY;DLOADBYTES;EXTCODECOPY] /\
  inst_wf i /\ j.inst_opcode = i.inst_opcode /\ j.inst_operands = MAP M i.inst_operands /\
  taint_ok (fn : ir_function) tn i ss /\
  (!a. MEM a i.inst_operands ==> ?x y.
     eval_operand a ss = SOME x /\ eval_operand (M a) ts = SOME y) /\
  (!a. MEM a i.inst_operands /\
       (!v. a = Var v ==> ~ptr_addr_only v i) ==>
       !x y. eval_operand a ss = SOME x /\ eval_operand (M a) ts = SOME y ==>
         word_agree_except (op_taint tn a) x y) /\
  (!writing n io x y k.
    (if writing then mem_write_ops i else mem_read_ops i) = SOME io /\
    eval_operand io.iao_ofst ss = SOME x /\ eval_operand (M io.iao_ofst) ts = SOME y /\
    op_taint tn io.iao_ofst = {} /\
    MEM (w2n x,n) ((if writing then source_memory_write_ranges else source_memory_read_ranges) i ss) /\
    k < n ==> R (w2n x+k) (w2n y+k)) ==>
  inl_reach_memory_inputs R tn i ss j ts
Proof
  cheat
QED

Theorem inl_reach_byte_step_operands_defined:
  MEM i.inst_opcode [MLOAD;MSTORE;MSTORE8;MCOPY;CALLDATACOPY;CODECOPY;
                     RETURNDATACOPY;DLOADBYTES;EXTCODECOPY] /\
  LENGTH j.inst_operands = LENGTH i.inst_operands /\ inst_wf i /\
  j.inst_opcode = i.inst_opcode /\ step_inst fuel C j t = OK tp ==>
  !a. MEM a j.inst_operands ==> IS_SOME (eval_operand a t)
Proof
  cheat
QED

Theorem inl_reach_effect_taint_step:
  inl_reach_shared_taint tn tt /\ inl_reach_mem_taint lo sites dyn tn tt /\
  inl_reach_effect_inputs lo sites dyn i s j t (OK sp) /\
  j.inst_opcode = i.inst_opcode /\
  MEM i.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2] /\
  step_inst_base i s = OK sp /\ step_inst_base j t = OK tp /\
  s.vs_call_ctx = t.vs_call_ctx /\ s.vs_outcomes = t.vs_outcomes /\
  sp.vs_outcomes = tp.vs_outcomes /\ sp.vs_returndata = tp.vs_returndata /\
  LIST_REL (request_agree_except D) sp.vs_requests tp.vs_requests ==>
  inl_reach_shared_taint (step_taint i s sp tn) (step_taint j t tp tt) /\
  inl_reach_mem_taint lo sites dyn (step_taint i s sp tn) (step_taint j t tp tt)
Proof
  cheat
QED

Theorem inl_reach_entered_live_ghost:
  lookup_block f.if_state.vs_current_bb f.if_fn.fn_blocks = SOME sb /\
  lookup_block t.vs_current_bb tf.fn_blocks = SOME tb /\
  enters_block f.if_fn f.if_state sn /\ enters_block tf t tn /\
  LIST_REL (inl_reach_phi_selection f t)
    (TAKE (phi_prefix_length sb.bb_instructions) sb.bb_instructions)
    (TAKE (phi_prefix_length tb.bb_instructions) tb.bb_instructions) /\
  (!v j. v IN discarded /\ MEM j sb.bb_instructions /\ j.inst_opcode = PHI ==>
    ~MEM (Var v) j.inst_operands) /\
  INJ f.if_var UNIV UNIV /\
  (!g u v. MEM g fs /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> f.if_var v) /\
  inl_vars_agree sites dyn f t /\ inl_available f.if_var f.if_state t /\
  inl_reach_live_ghost discarded sites dyn f tG tt.t_var /\ inl_reach_zero_offsets f tG t /\
  EVERY (\g. inl_available g.if_var g.if_state t /\
    inl_reach_live_ghost (saved_discarded g) sites dyn g tG tt.t_var /\
    inl_reach_zero_offsets g tG t) fs ==>
  inl_reach_live_ghost (discarded DIFF origin_entry_writes f.if_fn f.if_state) sites dyn
    (inl_reach_phi_frame f sb.bb_instructions sn) (entry_prov tf t tG)
    (entry_taint_vars tf t tt).t_var /\
  inl_reach_zero_offsets (inl_reach_phi_frame f sb.bb_instructions sn) (entry_prov tf t tG) tn /\
  EVERY (\g. inl_reach_live_ghost (saved_discarded g) sites dyn g (entry_prov tf t tG)
    (entry_taint_vars tf t tt).t_var /\ inl_reach_zero_offsets g (entry_prov tf t tG) tn) fs
Proof
  cheat
QED

Theorem inl_reach_forward_access_guard_at:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inl_site_frame_position site f fs a /\ wf_function f.if_fn /\
  in_revert_forward f.if_fn f.if_state /\ rfp_cut_safe_at f.if_fn f.if_state ==>
  in_revert_forward a.ia_fn a.ia_state /\ rfp_cut_safe_at a.ia_fn a.ia_state
Proof
  cheat
QED

Theorem inl_reach_forward_enter_at:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inl_site_frame_position site f fs a /\ wf_function f.if_fn /\
  lookup_block f.if_state.vs_current_bb f.if_fn.fn_blocks = SOME bb /\
  revert_forward_pair bb f.if_state.vs_inst_idx j /\
  rfp_cut_safe_at f.if_fn f.if_state /\
  t.rc_fn = a.ia_fn /\ t.rc_state = a.ia_state /\ inl_reach_active t /\
  step_inst fuel C' t.rc_inst t.rc_state = OK post /\
  u.rc_fn = t.rc_fn /\ u.rc_state = post with vs_inst_idx := SUC t.rc_state.vs_inst_idx ==>
  inliner_cut_safe_window u.rc_fn u.rc_state
Proof
  cheat
QED

Theorem inl_reach_invoke_progress_at:
  inliner_shape_ok_at shape C /\ o1_run_state_ok vs /\
  frame_reachable F vs C stk PG G tn fn i s /\ i.inst_opcode = INVOKE ==>
  ?dst. joint_transition C (JointConfig stk PG G tn fn i s oms om hs h) NONE dst
Proof
  cheat
QED

Theorem inl_reach_jump_phi_inputs:
  inl_site_layout C C' id ist ist' site /\
  inl_site_frame_position site f fs a /\
  active_inst f.if_fn i f.if_state /\
  EVERY wf_function C.ctx_functions /\ vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  frame_reachable F vs C stk PG G staint f.if_fn i f.if_state /\
  wf_function f.if_fn /\ fn_inst_wf f.if_fn /\ fn_defs_reach_uses f.if_fn /\
  (!bb j. MEM bb f.if_fn.fn_blocks /\ MEM j bb.bb_instructions /\ j.inst_opcode = PHI ==>
    EVERY (\op. !name. op = Label name ==> MEM name (fn_labels f.if_fn)) j.inst_operands) /\
  is_terminator i.inst_opcode /\ ~tp.vs_halted /\
  enters_block a.ia_fn tp target /\
  tp = jump_to ((if fs = [] then I else STRCAT site.site_prefix) l) a.ia_state /\
  lookup_block ((if fs = [] then I else STRCAT site.site_prefix) l) a.ia_fn.fn_blocks = SOME tb /\
  step_inst 0 C i f.if_state = OK (jump_to l f.if_state) ==>
  ?sb. lookup_block l f.if_fn.fn_blocks = SOME sb /\
    (fs = [] /\ f.if_fn = site.site_caller /\ l = site.site_block.bb_label ==>
      phi_prefix_length sb.bb_instructions <= site.site_index) /\
    LIST_REL (inl_reach_phi_selection (f with if_state := jump_to l f.if_state) tp)
      (TAKE (phi_prefix_length sb.bb_instructions) sb.bb_instructions)
      (TAKE (phi_prefix_length tb.bb_instructions) tb.bb_instructions)
Proof
  cheat
QED

Theorem inl_reach_live_ghost_coframes:
  EVERY (\g. inl_reach_live_ghost (discarded g.if_owner) sites dyn g tG tt.t_var) fs /\
  inl_effect_outputs f fs i j ==>
  EVERY (\g. inl_reach_live_ghost (discarded g.if_owner) sites dyn g
      (step_prov tPG tG j tp) (step_taint j t tp tt).t_var) fs
Proof
  cheat
QED

Theorem inl_reach_live_ghost_restore:
  inl_frame_projection discarded f s G H tv /\
  inl_frame_projection (discarded UNION removed) g u G H tv /\
  g.if_fn = f.if_fn /\ g.if_var = f.if_var /\ u.vs_vars = s.vs_vars /\
  inl_scratch_live_values removed saved dyn f t (restored_fmp:bytes32) /\
  (!v. retpc_var f.if_fn v ==> FLOOKUP G v = NONE) /\
  inl_reach_live_ghost discarded sites dyn f tG ttv ==>
  inl_reach_live_ghost (discarded UNION removed) sites saved g tG ttv
Proof
  cheat
QED

Theorem inl_reach_live_ghost_saved:
  inl_scratch_live_values {} saved dyn f t (restored_fmp:bytes32) /\
  (!v. retpc_var f.if_fn v ==> FLOOKUP f.if_prov v = NONE) /\
  inl_reach_live_ghost discarded sites dyn f tG ttv ==>
  inl_reach_live_ghost discarded sites saved f tG ttv
Proof
  cheat
QED

Theorem inl_reach_live_ghost_step:
  inl_reach_live_ghost discarded sites dyn f tG tt.t_var /\
  inl_frame_projection discarded f s G H tn.t_var /\
  inl_frame_projection (discarded DIFF set i.inst_outputs) g post
    (step_prov PG G i sp) (occurrence_step f.if_owner HP H i sp)
    (step_taint i s sp tn).t_var /\
  g.if_var = f.if_var /\ inl_effect_outputs f fs i j /\
  (i.inst_outputs = [] \/ ?v. i.inst_outputs = [v]) /\
  FDOM post.vs_vars SUBSET FDOM s.vs_vars UNION set i.inst_outputs /\
  inl_reach_prov sites dyn (occurrence_out f.if_owner HP H i sp)
    (out_prov PG G i sp) (out_prov tPG tG j tp) /\
  out_taint tt j t SUBSET out_taint tn i s ==>
  inl_reach_live_ghost (discarded DIFF set i.inst_outputs) sites dyn g
    (step_prov tPG tG j tp) (step_taint j t tp tt).t_var
Proof
  cheat
QED

Theorem inl_reach_live_ghost_submaps:
  sites SUBMAP sites' /\ dyn SUBMAP dyn' /\
  inl_reach_live_ghost discarded sites dyn f tG ttv ==>
  inl_reach_live_ghost discarded sites' dyn' f tG ttv
Proof
  cheat
QED

Theorem inl_reach_memory_inputs_shared_addr_only:
  MEM i.inst_opcode [SLOAD;TLOAD;ILOAD;SSTORE;TSTORE;ISTORE] /\
  inst_wf i /\ j.inst_opcode = i.inst_opcode /\
  j.inst_operands = MAP M i.inst_operands /\ taint_ok fn tn i ss /\
  (!a y. MEM a i.inst_operands /\ eval_operand (M a) ts = SOME y /\
    (MEM i.inst_opcode [ILOAD;ISTORE] \/
     (!v. a = Var v ==> ~ptr_addr_only v i)) ==>
    op_prov G a = NONE /\ ?x. eval_operand a ss = SOME x /\
                              word_agree_except (op_taint tn a) x y) /\
  (!writing io x y len.
    (if writing then mem_write_ops i else mem_read_ops i) = SOME io /\
    eval_operand io.iao_ofst ss = SOME x /\
    eval_operand (M io.iao_ofst) ts = SOME y /\ op_taint tn io.iao_ofst = {} /\
    MEM (w2n x,len)
      ((if writing then source_memory_write_ranges else source_memory_read_ranges) i ss)
    ==> (len <> 0 /\ op_prov G io.iao_ofst = NONE ==> w2n x + len <= lo)) /\
  step_inst fuel C' j ts = OK tp ==>
  inl_reach_memory_inputs (inl_memory_demand sites dyn lo {}) tn i ss j ts
Proof
  cheat
QED

Theorem inl_reach_memory_source_operands_defined:
  inl_reach_memory_inputs R tn i s j t ==>
  IS_SOME (eval_operands i.inst_operands s)
Proof
  cheat
QED

Theorem inl_reach_no_phi_block:
  lookup_block p.vs_current_bb fn.fn_blocks = SOME bb /\
  phi_prefix_length bb.bb_instructions = 0 /\ p.vs_inst_idx = 0 ==>
  (enters_block fn p u <=> u = p) /\
  entry_prov fn p G = G /\ entry_taint_vars fn p tn = tn
Proof
  cheat
QED

Theorem inl_reach_param_ghost_saved:
  inl_reach_param_ghost sites dyn HP PG tPG /\
  saved SUBMAP dyn /\ LENGTH PG <= LENGTH src /\
  inl_param_values sites saved bound HP PG src dst ==>
  inl_reach_param_ghost sites saved HP PG tPG
Proof
  cheat
QED

Theorem inl_reach_param_ghost_submaps:
  inl_reach_param_ghost sites dyn HP PG tPG /\
  sites SUBMAP sites' /\ dyn SUBMAP dyn' ==>
  inl_reach_param_ghost sites' dyn' HP PG tPG
Proof
  cheat
QED

Theorem inl_reach_param_source_step_at:
  inliner_shape_ok_at shape C /\ frame_reachable F vs C stk PG G tn fn i s /\
  i.inst_opcode = PARAM ==>
  ?post. step_inst_base i s = OK post
Proof
  cheat
QED

Theorem inl_reach_phis_taint_var:
  !instrs. phis_taint prev (tn with t_var := tv) instrs =
      phis_taint prev (entry_taint with t_var := tv) instrs
Proof
  cheat
QED

Theorem inl_reach_projected_live_decode_cut_annotated_at:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inliner_site_fresh C ist /\
  EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
    (reachable_ctx C).ctx_functions /\
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  a.ia_fn = t.rc_fn /\ a.ia_state = t.rc_state /\ inl_reach_active t /\
  (!v. v IN FDOM s.vs_vars /\ v NOTIN discarded owner ==>
    inl_reach_prov sites dyn (FLOOKUP f.if_occ v) (FLOOKUP f.if_prov v)
      (FLOOKUP t.rc_prov (f.if_var v)) /\
    op_taint t.rc_taint (Var (f.if_var v)) SUBSET
    op_taint (entry_taint with t_var := f.if_tvar) (Var v)) /\
  inl_reach_zero_offsets f t.rc_prov t.rc_state /\
  inl_decode_paired_room f t.rc_prov /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  vs.vs_allocas = FEMPTY /\
  wf_function fn /\ fn_inst_wf fn /\ cut_safe_decode_stop G tn fn s /\
  (!v. v IN discarded owner ==> ~retpc_var fn v) /\
  (!bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
    inl_decode_no_stale_reads (discarded owner) (DROP s.vs_inst_idx bb.bb_instructions)) ==>
  cut_safe_decode_stop t.rc_prov t.rc_taint t.rc_fn t.rc_state
Proof
  cheat
QED

Theorem inl_reach_range_backward_at:
  occ_frame_reachable vs C stk PG G tn fn i s n a U B HP H /\
  (?P. EVERY (inliner_code_pred row_shape P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (a::MAP (\u. u.of_owner) U) H G /\
  s.vs_labels = t.vs_labels /\
  (!op. MEM op i.inst_operands /\ op_prov G op = NONE /\ op_taint tn op = {} /\
        (!v. op = Var v ==> ~retpc_var fn v) ==>
        eval_operand (inl_map_operand ren op) t = eval_operand op s) /\
  (!op x. MEM op i.inst_operands /\ (!v. op = Var v ==> ~retpc_var fn v) /\
    eval_operand op s = SOME x ==>
    ?y. eval_operand (inl_map_operand ren op) t = SOME y /\
      inl_value_agree sites dyn (op_prov H op) (op_prov G op) (op_taint tn op) x y) /\
  inst_wf i /\ active_inst fn i s /\ opaque_use_ok fn /\ taint_ok fn tn i s /\
  (!v. MEM (Var v) i.inst_operands ==> IS_SOME (lookup_var v s)) /\
  ti.inst_opcode = i.inst_opcode /\ ti.inst_operands = MAP (inl_map_operand ren) i.inst_operands /\
  (if writing then mem_write_ops ti else mem_read_ops ti) = SOME (target_ops:inst_access_ops) /\
  MEM (off,len) ((if writing then source_memory_write_ranges else source_memory_read_ranges) ti t) ==>
  ?ops x y. (if writing then mem_write_ops i else mem_read_ops i) = SOME ops /\
    target_ops.iao_ofst = inl_map_operand ren ops.iao_ofst /\ MEM ops.iao_ofst i.inst_operands /\
    eval_operand ops.iao_ofst s = SOME x /\ eval_operand target_ops.iao_ofst t = SOME y /\ off = w2n y /\
    MEM (w2n x,len) ((if writing then source_memory_write_ranges else source_memory_read_ranges) i s) /\
    inl_value_agree sites dyn (op_prov H ops.iao_ofst) (op_prov G ops.iao_ofst) {} x y
Proof
  cheat
QED

Theorem inl_reach_range_offsets:
  inl_value_agree sites dyn h g {} x y /\
  inl_reach_prov sites dyn h g tg /\
  occurrence_param_ok fl B owners h g /\
  ld_joint_erasure sites B /\ ld_joint_geometry sites FEMPTY lo owners /\
  (!b c z. FLOOKUP dyn (b,z) = SOME c ==>
            b+z < dimword (:256) /\ c+z < dimword (:256)) /\
  (g = NONE ==> w2n x + len <= lo) /\
  (!b z. g = SOME (b,z) ==> b <= w2n x /\ w2n x + len <= b+z) /\
  0 < len /\ inl_reach_mem_taint lo sites dyn tn tt ==>
  (!j. j < len /\ w2n y+j IN tt.t_mem ==> w2n x+j IN tn.t_mem) /\
  case g of
    NONE => tg = NONE /\ w2n y = w2n x
  | SOME (b,z) => ?c. tg = SOME (c,z) /\ w2n y+b = w2n x+c
Proof
  cheat
QED

Theorem inl_reach_range_opcode:
  (if writing then mem_write_ops i else mem_read_ops i) = SOME ops ==>
  ~MEM i.inst_opcode [ASSIGN; JMP; PHI; JNZ; DJMP; INVOKE; RET; RETFMP; DRET; LT; GT; EQ] /\
  ~is_pointer_preserving_op i.inst_opcode /\
  ~MEM i.inst_opcode [ASSIGN; MUL; SHL; SHR; SAR; SSTORE; TSTORE]
Proof
  cheat
QED

Theorem inl_reach_return_copy_count:
  inl_reach_copy_steps C k first t /\
  lookup_block first.rc_state.vs_current_bb first.rc_fn.fn_blocks = SOME bb /\
  ALL_DISTINCT (fn_labels first.rc_fn) /\ ~first.rc_state.vs_halted /\
  MEM i.inst_opcode [RET; RETFMP] /\ i.inst_operands = ops ++ [pc] /\
  EVERY (\a. ~is_label_op a) ops /\
  MAP inline_inst_fields (DROP first.rc_state.vs_inst_idx bb.bb_instructions) =
    MAP inline_inst_fields (FST (rewrite_inline_inst args outs r i n)) /\
  inl_reach_active t /\ t.rc_inst.inst_opcode = JMP ==>
  k = LENGTH ops
Proof
  cheat
QED

Theorem inl_reach_return_progress_at:
  inliner_shape_ok_at shape C /\ o1_run_state_ok vs /\
  joint_config_reachable vs C (JointConfig stk PG G tn fn i s oms om hs h) /\
  MEM i.inst_opcode [RET; RETFMP] ==>
  ?ev dst. joint_transition C (JointConfig stk PG G tn fn i s oms om hs h) ev dst
Proof
  cheat
QED

Theorem inl_reach_root_source_at:
  inliner_shape_ok_at shape C /\ C.ctx_entry = SOME name /\
  lookup_function name C.ctx_functions = SOME fn /\ fn_entry_label fn = SOME lbl ==>
  wf_function fn /\ enters_block fn (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) /\ ?i. active_inst fn i (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)
Proof
  cheat
QED

Theorem inl_reach_shared_step_operands_defined:
  MEM j.inst_opcode [SLOAD;TLOAD;ILOAD;SSTORE;TSTORE;ISTORE] /\
  step_inst fuel C' j ts = OK tp ==>
  IS_SOME (eval_operands j.inst_operands ts)
Proof
  cheat
QED

Theorem inl_reach_zero_param_output:
  i.inst_opcode = PARAM /\ j.inst_opcode = PARAM /\
  inst_wf i /\
  i.inst_outputs = [out] /\ j.inst_outputs = [f.if_var out] /\
  j.inst_operands = MAP (inl_map_operand f.if_var) i.inst_operands /\
  LENGTH HP = LENGTH PG /\
  inl_reach_zero_param_offsets HP PG tPG f.if_state.vs_params target.vs_params /\
  occurrence_out f.if_owner HP f.if_occ i sp = NONE /\
  out_prov PG f.if_prov i sp = SOME (b,0) /\ out_prov tPG tG j tp = SOME (c,0) /\
  step_inst_base i f.if_state = OK sp /\ step_inst_base j target = OK tp /\
  lookup_var out sp = SOME x ==>
  ?y. lookup_var (f.if_var out) tp = SOME y /\ x - n2w b = y - n2w c
Proof
  cheat
QED

Theorem inl_restore_window_prefix_live_values_at:
  inliner_shape_ok_at shape C /\ canonical_param_prefix f0.if_fn /\
  extend_restore_ok f0.if_fn.fn_blocks opening a mids closing r /\
  inl_R lo D tn sites saved ids (f0::fs) t0 /\
  i.inst_opcode = DALLOCA /\ i.inst_outputs = [v] /\ j.inst_opcode = DALLOCA /\
  inl_effect_outputs f0 fs i j /\
  step_inst_base i f0.if_state = OK sp /\ step_inst_base j t0 = OK tp /\
  saved SUBMAP dyn /\
  RTC (inl_restore_live_step C C' site PG HP opening a mids closing r fs)
    (f0 with <|if_state := next_inst sp;
       if_prov := step_prov PG f0.if_prov i sp;
       if_occ := occurrence_step f0.if_owner HP f0.if_occ i sp;
       if_tvar := q|>, next_inst tp) (f,t) ==>
  inl_scratch_live_values (pointer_derived_vars f0.if_fn {v}) saved dyn f t t0.vs_fmp /\
  EVERY (\g. inl_scratch_live_values {} saved dyn g t t0.vs_fmp) fs
Proof
  cheat
QED

Theorem inl_room_decoder_position_splice_at:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inl_site_frame_position site f fs a /\ wf_function f.if_fn /\
  inl_room_decoder_position f.if_fn f.if_state ==>
  inl_room_decoder_position a.ia_fn a.ia_state
Proof
  cheat
QED

Theorem inl_room_record_value_ghosts:
  lower_budget_path F (D,lo,explicit,C) root h marks p /\
  active_inst p.bp_fn i p.bp_state /\
  ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
  step_inst fuel C i p.bp_state = OK post /\
  active_inst p.bp_fn next (post with vs_inst_idx := SUC p.bp_state.vs_inst_idx) ==>
  ?marks' q.
    lower_budget_path F (D,lo,explicit,C) root
      (h ++ [BudgetStep (LENGTH h) p i fuel (OK post) q]) marks' q /\
    q.bp_fn = p.bp_fn /\ q.bp_stack = p.bp_stack /\
    q.bp_state = post with vs_inst_idx := SUC p.bp_state.vs_inst_idx /\
    q.bp_params = p.bp_params /\
    q.bp_prov = step_prov p.bp_params p.bp_prov i post /\
    q.bp_taint = step_taint i p.bp_state post p.bp_taint
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qabbrev_tac `q = p with <|
    bp_state := post with vs_inst_idx := SUC p.bp_state.vs_inst_idx;
    bp_prov := step_prov p.bp_params p.bp_prov i post;
    bp_taint := step_taint i p.bp_state post p.bp_taint |>` >>
  `q.bp_fn = p.bp_fn /\ q.bp_stack = p.bp_stack /\
   q.bp_state = post with vs_inst_idx := SUC p.bp_state.vs_inst_idx` by
    simp[Abbr `q`] >>
  mp_tac (Q.INST [`j` |-> `next`, `t` |-> `post`, `ctx` |-> `C`,
                  `checked` |-> `F`] (SPEC_ALL lower_budget_path_next)) >>
  impl_tac >- simp[Abbr `q`] >>
  disch_tac >> goal_assum drule >> simp[Abbr `q`]
QED

Theorem inl_scalar_label_defined_at:
  inl_scalar_opcode i.inst_opcode /\ j.inst_opcode = i.inst_opcode /\
  j.inst_operands = MAP (inl_map_operand ren) i.inst_operands /\
  inst_shape_ok_at shape i /\ s.vs_labels = t.vs_labels /\
  step_inst_base j t = OK tp /\ MEM (Label l) i.inst_operands ==>
  IS_SOME (eval_operand (Label l) s)
Proof
  cheat
QED

Theorem inl_scalar_zero_output:
  inl_scalar_opcode i.inst_opcode /\ inst_wf i /\ MEM i (fn_insts f.if_fn) /\
  j.inst_opcode = i.inst_opcode /\
  j.inst_operands = MAP (inl_map_operand f.if_var) i.inst_operands /\
  inl_effect_outputs f fs i j /\
  active_inst f.if_fn i f.if_state /\ opaque_use_ok f.if_fn /\
  (inl_scalar_affine i.inst_opcode ==> inl_scalar_decoded sites dyn f HP PG tn i j target) /\
  (!op. inl_scalar_affine i.inst_opcode /\ MEM op i.inst_operands /\ op_prov f.if_prov op = NONE ==>
    op_prov tG (inl_map_operand f.if_var op) = NONE) /\
  inl_reach_zero_offsets f tG target /\
  (i.inst_opcode = PARAM ==>
    LENGTH HP = LENGTH PG /\
    inl_reach_zero_param_offsets HP PG tPG f.if_state.vs_params target.vs_params) /\
  step_inst_base i f.if_state = OK sp /\ step_inst_base j target = OK tp ==>
  !out b c x. i.inst_outputs = [out] /\ ~retpc_var f.if_fn out /\
    occurrence_out f.if_owner HP f.if_occ i sp = NONE /\
    out_prov PG f.if_prov i sp = SOME (b,0) /\
    out_prov tPG tG j tp = SOME (c,0) /\ lookup_var out sp = SOME x ==>
    ?y. lookup_var (f.if_var out) tp = SOME y /\ x - n2w b = y - n2w c
Proof
  cheat
QED

Theorem inl_site_replay_projected_exit_pair_at_shape_row:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  o1_run_state_ok vs /\ (?P. EVERY (inliner_code_pred row_shape P) C.ctx_functions) /\
  inl_site_boundary_projected discarded vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  (!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands) /\
  step_inst_base i s = r /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  taint_ok fn tn i s /\ inl_halt_taint_at D tn i s /\
  (?access_fn. (i.inst_opcode = RETURN \/ i.inst_opcode = REVERT) ==>
    access_ok lo G access_fn i s /\ ~in_revert_forward access_fn s) /\
  ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) ==>
  ALL_DISTINCT (fn_labels a.ia_fn) /\
  ?j. active_inst a.ia_fn j a.ia_state /\ j.inst_opcode = i.inst_opcode /\
      inl_exit_pair D r (step_inst_base j a.ia_state)
Proof
  cheat
QED

Theorem inl_splice_target_interior_has_certified_source_at:
  inl_site_layout C C' id ist ist' site /\ site.site_callee <> site.site_caller /\
  inliner_shape_ok_at shape C /\
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
  MEM q.bp_fn (reachable_ctx C).ctx_functions /\ pre_fmp_syntax_ok tq.bp_fn /\
  lower_budget_path F (D,lo,explicit,C) root h marks q /\ root.bp_stack = [] /\
  lower_budget_path F (D,lo,explicit,C') troot th tmarks tq /\
  inl_splice_recorded_path C C' site root troot h th q tq links /\
  active_inst q.bp_fn i q.bp_state /\ i.inst_opcode <> SETFMP /\
  inl_restore_interior_at tq.bp_fn tq.bp_state ==>
  ?ob a mids cb r bb.
    extend_restore_ok q.bp_fn.fn_blocks ob a mids cb r /\
    extend_decode_window_ok q.bp_fn ob a mids cb r /\
    lookup_block q.bp_state.vs_current_bb q.bp_fn.fn_blocks = SOME bb /\
    q.bp_state.vs_inst_idx < LENGTH bb.bb_instructions /\
    inl_restore_inside ob a mids cb r bb q.bp_state.vs_inst_idx
Proof
  cheat
QED

Theorem inliner_code_pred_inst:
  inliner_code_pred shape P fn /\ MEM inst (fn_insts fn) /\ inst.inst_opcode <> SETFMP ==>
  inst.inst_opcode <> MEMTOP /\ inst.inst_opcode <> DRET /\ inst.inst_opcode <> GETFMP /\
  inst.inst_opcode <> RETFMP /\ inst.inst_opcode <> FMP_PARAM /\
  ((inst.inst_opcode = ISTORE \/ inst.inst_opcode = ILOAD) ==>
   !v. MEM (Var v) inst.inst_operands ==> v NOTIN fn_pv P fn) /\
  (inst.inst_opcode = INVOKE ==>
   ?nm args. decode_invoke inst = SOME (nm,args) /\
     !k v. k < LENGTH args /\ EL k args = Var v /\ v IN fn_pv P fn ==> k IN P nm) /\
  (!v. MEM (Var v) inst.inst_operands /\ v IN fn_pv P fn /\
       inst.inst_opcode <> INVOKE /\ ~is_pointer_preserving_op inst.inst_opcode /\
       ~((inst.inst_opcode = LT \/ inst.inst_opcode = GT \/ inst.inst_opcode = EQ) /\
         ?u w. inst.inst_operands = [Var u; Var w] /\ u IN fn_pv P fn /\ w IN fn_pv P fn) ==>
       ptr_addr_only v inst)
Proof
  cheat
QED

Theorem inliner_ptr_row_at_code_pred:
  inliner_ptr_row_at shape C ==>
  ?P W. (!nm. W nm SUBSET P nm) /\
        EVERY (\f. inliner_code_pred shape P f /\ inliner_code_pred shape P (reachable_fn f))
          C.ctx_functions /\
        inline_ptr_ok P W (reachable_ctx C)
Proof
  cheat
QED

Theorem inliner_reachable_call_target_external_at:
  inliner_shape_ok_at shape ctx /\ MEM fn (reachable_ctx ctx).ctx_functions /\
  MEM inst (fn_insts fn) /\ inst.inst_opcode = INVOKE /\
  inst.inst_operands = Label target::args ==>
  ~MEM target (fn_labels fn)
Proof
  cheat
QED

Theorem lower_budget_entry_point_members:
  lower_budget_entry_point vs C p ==>
  p.bp_stack = [] /\ MEM p.bp_fn C.ctx_functions
Proof
  simp[lower_budget_entry_point_def] >> metis_tac[lookup_function_MEM]
QED

Theorem lower_budget_entry_point_reachable_while:
  lower_budget_entry_point vs C p /\ active_inst p.bp_fn i p.bp_state ==>
  frame_reachable_while F Q vs C p.bp_stack p.bp_params p.bp_prov p.bp_taint p.bp_fn i p.bp_state
Proof
  simp[lower_budget_entry_point_def] >>
  metis_tac[frame_reachable_while_entry]
QED

Theorem lower_budget_entry_point_unique:
  lower_budget_entry_point vs C p /\ lower_budget_entry_point vs C q ==> p = q
Proof
  simp [lower_budget_entry_point_def] >> rpt strip_tac >>
  rename1 `fn_entry_label p.bp_fn = SOME a` >>
  rename1 `fn_entry_label q.bp_fn = SOME b` >>
  `p.bp_fn = q.bp_fn` by metis_tac[optionTheory.SOME_11] >>
  `a = b` by metis_tac[optionTheory.SOME_11] >>
  `p.bp_state = q.bp_state` by (fs[enters_block_def] >> gvs[]) >>
  simp[lower_budget_point_component_equality]
QED

Theorem lower_budget_path_reachable_while:
  !checked cfg root history marks q.
    lower_budget_path checked cfg root history marks q ==>
    !D lo explicit C Q vs.
      cfg = (D,lo,explicit,C) /\
      (!i. active_inst root.bp_fn i root.bp_state ==>
        frame_reachable_while F Q vs C root.bp_stack root.bp_params
          root.bp_prov root.bp_taint root.bp_fn i root.bp_state) /\
      EVERY (lower_event_obeys Q) history ==>
      !i. active_inst q.bp_fn i q.bp_state ==>
        frame_reachable_while F Q vs C q.bp_stack q.bp_params
          q.bp_prov q.bp_taint q.bp_fn i q.bp_state
Proof
  ho_match_mp_tac lower_budget_path_ind >> rpt conj_tac >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  gvs[EVERY_APPEND, lower_event_obeys_def] >>
  rpt strip_tac >> first_x_assum (qspecl_then [`Q`, `vs`] mp_tac) >> simp[] >>
  disch_then (drule_then assume_tac)
  >- metis_tac[SRULE [mode_step_taint_false]
      (Q.SPEC `F` frame_reachable_while_next)]
  >- metis_tac[frame_reachable_while_block]
  >- metis_tac[SRULE [callee_entry_taint_false]
      (Q.SPEC `F` frame_reachable_while_call)]
  >- metis_tac[frame_reachable_while_ret]
QED

Theorem lower_budget_frame_history_while[local]:
  !Q vs ctx stk PG G tn fn inst s.
    frame_reachable_while F Q vs ctx stk PG G tn fn inst s ==>
    !D lo explicit. ~vs.vs_halted ==>
    ?name entry lbl entered h marks.
      ctx.ctx_entry = SOME name /\
      lookup_function name ctx.ctx_functions = SOME entry /\
      fn_entry_label entry = SOME lbl /\
      enters_block entry
        (vs with <| vs_prev_bb := NONE; vs_current_bb := lbl;
                    vs_inst_idx := 0 |>) entered /\
      lower_budget_path F (D,lo,explicit,ctx)
        <| bp_stack := []; bp_params := []; bp_prov := FEMPTY;
           bp_taint := entry_taint; bp_fn := entry; bp_state := entered |>
        h marks
        <| bp_stack := stk; bp_params := PG; bp_prov := G;
           bp_taint := tn; bp_fn := fn; bp_state := s |> /\
      EVERY (lower_event_obeys Q) h
Proof
  ho_match_mp_tac (SRULE [mode_step_taint_false, callee_entry_taint_false]
    (Q.SPEC `F` frame_reachable_while_ind)) >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac
  >- suspend "entry"
  >- suspend "next"
  >- suspend "block"
  >- suspend "call"
  >- suspend "ret"
QED

Resume lower_budget_frame_history_while[entry]:
  (rename1 `ctx.ctx_entry = SOME entry_name` >>
      rename1 `fn_entry_label entry_fn = SOME entry_label` >>
      rename1 `enters_block entry_fn _ entry_state` >>
      qexistsl_tac [`entry_name`, `entry_fn`, `entry_label`,
                    `entry_state`, `[]`, `[]`] >>
      simp[] >> irule lower_budget_path_entry >>
      simp[] >> conj_tac
      >- (fs[contextCodegenRelTheory.enters_block_def] >>
          drule venomExecProofsTheory.eval_phis_preserves_halted >> simp[]) >>
      metis_tac[])
QED

Resume lower_budget_frame_history_while[next]:
  (first_x_assum (qspecl_then [`D`, `lo`, `explicit`] mp_tac) >>
      simp[] >> strip_tac >>
      rename1 `lower_budget_path F (_,_,_,ctx0) _ history0 marks0
        <| bp_stack := stk0; bp_params := PG0; bp_prov := G0;
           bp_taint := tn0; bp_fn := fn0; bp_state := pre0 |>` >>
      rename1 `step_inst fuel0 ctx0 i0 pre0 = OK post0` >>
      qexistsl_tac [`name`, `entry`, `lbl`, `entered`] >>
      asm_rewrite_tac[] >>
      mp_tac (SIMP_RULE (srw_ss()) []
        (Q.INST [`checked` |-> `F`, `D` |-> `D`, `lo` |-> `lo`,
          `ctx` |-> `ctx0`, `explicit` |-> `explicit`, `root` |-> `<|bp_stack := []; bp_params := []; bp_prov := FEMPTY;
                        bp_taint := entry_taint; bp_fn := entry; bp_state := entered|>`,
          `h` |-> `history0`, `marks` |-> `marks0`,
          `i` |-> `i0`, `j` |-> `inst'`, `fuel` |-> `fuel0`, `t` |-> `post0`,
          `p` |-> `<| bp_stack := stk0; bp_params := PG0; bp_prov := G0;
                      bp_taint := tn0; bp_fn := fn0; bp_state := pre0 |>`,
          `q` |-> `<| bp_stack := stk0; bp_params := PG0;
                      bp_prov := step_prov PG0 G0 i0 post0;
                      bp_taint := step_taint i0 pre0 post0 tn0;
                      bp_fn := fn0;
                      bp_state := post0 with vs_inst_idx := SUC pre0.vs_inst_idx |>`]
          (SPEC_ALL lower_budget_path_next))) >>
      impl_tac >- asm_rewrite_tac[] >>
      disch_then assume_tac >> goal_assum (drule_at Any) >>
      simp[EVERY_APPEND, lower_event_obeys_def])
QED

Resume lower_budget_frame_history_while[block]:
  (first_x_assum (qspecl_then [`D`, `lo`, `explicit`] mp_tac) >>
      simp[] >> strip_tac >>
      rename1 `lower_budget_path F (_,_,_,ctx0) _ history0 marks0
        <| bp_stack := stk0; bp_params := PG0; bp_prov := G0;
           bp_taint := tn0; bp_fn := fn0; bp_state := pre0 |>` >>
      rename1 `step_inst fuel0 ctx0 i0 pre0 = OK post0` >>
      rename1 `enters_block fn0 post0 entered0` >>
      qexistsl_tac [`name`, `entry`, `lbl`, `entered`] >>
      asm_rewrite_tac[] >>
      mp_tac (SIMP_RULE (srw_ss()) []
        (Q.INST [`checked` |-> `F`, `D` |-> `D`, `lo` |-> `lo`,
          `ctx` |-> `ctx0`, `explicit` |-> `explicit`, `root` |-> `<|bp_stack := []; bp_params := []; bp_prov := FEMPTY;
                        bp_taint := entry_taint; bp_fn := entry; bp_state := entered|>`,
          `h` |-> `history0`, `marks` |-> `marks0`,
          `i` |-> `i0`, `j` |-> `inst'`, `fuel` |-> `fuel0`, `t` |-> `post0`,
          `entered` |-> `entered0`,
          `p` |-> `<| bp_stack := stk0; bp_params := PG0; bp_prov := G0;
                      bp_taint := tn0; bp_fn := fn0; bp_state := pre0 |>`,
          `q` |-> `<| bp_stack := stk0; bp_params := PG0;
                      bp_prov := entry_prov fn0 post0 G0;
                      bp_taint := entry_taint_vars fn0 post0 tn0;
                      bp_fn := fn0; bp_state := entered0 |>`]
          (SPEC_ALL lower_budget_path_block))) >>
      impl_tac >- asm_rewrite_tac[] >>
      disch_then assume_tac >> goal_assum (drule_at Any) >>
      simp[EVERY_APPEND, lower_event_obeys_def])
QED

Resume lower_budget_frame_history_while[call]:
  (first_x_assum (qspecl_then [`D`, `lo`, `explicit`] mp_tac) >>
      simp[] >> strip_tac >>
      rename1 `lower_budget_path F (_,_,_,ctx0) _ history0 marks0
        <| bp_stack := stk0; bp_params := PG0; bp_prov := G0;
           bp_taint := tn0; bp_fn := fn0; bp_state := pre0 |>` >>
      rename1 `setup_callee callee0 args0 pre0 = SOME cs0` >>
      rename1 `eval_operands ops0 pre0 = SOME args0` >>
      rename1 `active_inst fn0 inv0 pre0` >>
      rename1 `enters_block callee0 cs0 entered0` >>
      rename1 `decode_invoke inv0 = SOME (nm0,ops0)` >>
      qexistsl_tac [`name`, `entry`, `lbl`, `entered`] >>
      asm_rewrite_tac[] >>
      mp_tac (SIMP_RULE (srw_ss()) []
        (Q.INST [`checked` |-> `F`, `D` |-> `D`, `lo` |-> `lo`,
          `ctx` |-> `ctx0`, `explicit` |-> `explicit`, `root` |-> `<|bp_stack := []; bp_params := []; bp_prov := FEMPTY;
                        bp_taint := entry_taint; bp_fn := entry; bp_state := entered|>`,
          `h` |-> `history0`, `marks` |-> `marks0`,
          `nm` |-> `nm0`, `j` |-> `inst'`, `callee` |-> `callee0`,
          `cs` |-> `cs0`, `args` |-> `args0`, `ops` |-> `ops0`,
          `entered` |-> `entered0`,
          `p` |-> `<| bp_stack := stk0; bp_params := PG0; bp_prov := G0;
                      bp_taint := tn0; bp_fn := fn0; bp_state := pre0 |>`,
          `q` |-> `<| bp_stack := <| cf_fn := fn0; cf_inst := inv0;
                        cf_state := pre0; cf_params := PG0; cf_prov := G0;
                        cf_tvar := tn0.t_var |> :: stk0;
                      bp_params := MAP (op_prov G0) ops0;
                      bp_prov := FEMPTY; bp_taint := tn0 with t_var := FEMPTY;
                      bp_fn := callee0; bp_state := entered0 |>`]
          (INST [mk_var ("inv", ``:instruction``) |-> ``inv0:instruction``]
            (SPEC_ALL lower_budget_path_call)))) >>
      impl_tac >- asm_rewrite_tac[] >>
      disch_then assume_tac >> goal_assum (drule_at Any) >>
      simp[EVERY_APPEND, lower_event_obeys_def])
QED

Resume lower_budget_frame_history_while[ret]:
  (first_x_assum (qspecl_then [`D`, `lo`, `explicit`] mp_tac) >>
      simp[] >> strip_tac >>
      rename1 `lower_budget_path F (_,_,_,ctx0) _ history0 marks0
        <| bp_stack := frame0::stk0; bp_params := PG0; bp_prov := G0;
           bp_taint := tn0; bp_fn := fn0; bp_state := pre0 |>` >>
      rename1 `bind_outputs _ _ _ = SOME post0` >>
      rename1 `step_inst fuel ctx0 inst pre0 = IntRet ret s_end` >>
      qexistsl_tac [`name`, `entry`, `lbl`, `entered`] >>
      asm_rewrite_tac[] >>
      mp_tac (SIMP_RULE (srw_ss()) []
        (Q.INST [`checked` |-> `F`, `D` |-> `D`, `lo` |-> `lo`,
          `ctx` |-> `ctx0`, `explicit` |-> `explicit`, `root` |-> `<|bp_stack := []; bp_params := []; bp_prov := FEMPTY;
                        bp_taint := entry_taint; bp_fn := entry; bp_state := entered|>`,
          `h` |-> `history0`, `marks` |-> `marks0`,
          `i` |-> `inst`, `j` |-> `inst'`, `fuel` |-> `fuel`, `f` |-> `frame0`,
          `stk` |-> `stk0`, `s'` |-> `post0`, `s_end` |-> `s_end`, `ret` |-> `ret`,
          `p` |-> `<| bp_stack := frame0::stk0; bp_params := PG0; bp_prov := G0;
                      bp_taint := tn0; bp_fn := fn0; bp_state := pre0 |>`,
          `q` |-> `<| bp_stack := stk0; bp_params := frame0.cf_params;
                      bp_prov := DRESTRICT frame0.cf_prov
                        (COMPL (set frame0.cf_inst.inst_outputs));
                      bp_taint := tn0 with t_var := DRESTRICT frame0.cf_tvar
                        (COMPL (set frame0.cf_inst.inst_outputs));
                      bp_fn := frame0.cf_fn;
                      bp_state := post0 with vs_inst_idx :=
                        SUC frame0.cf_state.vs_inst_idx |>`]
          (SPEC_ALL lower_budget_path_ret))) >>
      impl_tac >- asm_rewrite_tac[] >>
      disch_then assume_tac >> goal_assum (drule_at Any) >>
      simp[EVERY_APPEND, lower_event_obeys_def])
QED
Finalise lower_budget_frame_history_while

Theorem lower_budget_reachable_while_recorded:
  frame_reachable_while F Q vs C stk PG G tn fn i s /\ ~vs.vs_halted ==>
  ?p history marks.
    lower_budget_entry_point vs C p /\
    lower_budget_path F (D,lo,explicit,C) p history marks
      <|bp_stack := stk; bp_params := PG; bp_prov := G;
        bp_taint := tn; bp_fn := fn; bp_state := s|> /\
    EVERY (lower_event_obeys Q) history
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule lower_budget_frame_history_while >>
  disch_then (qspecl_then [`D`, `lo`, `explicit`] mp_tac) >> simp[] >>
  disch_then (qx_choosel_then [`name`,`entry`,`lbl`,`entered`,`history`,`marks`]
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`<|bp_stack := []; bp_params := []; bp_prov := FEMPTY;
     bp_taint := entry_taint; bp_fn := entry; bp_state := entered|>`, `history`, `marks`] >>
  simp[lower_budget_entry_point_def] >> metis_tac[]
QED

Theorem lower_budget_replay_next:
  lower_budget_entry_point vs C root /\
  (!f. MEM f C.ctx_functions ==> ALL_DISTINCT (fn_labels f)) /\
  lower_budget_path F (D,lo,explicit,C) root replay rmarks q /\
  lower_budget_path F (D,lo,explicit,C) root actual amarks last_point /\
  EVERY (lower_event_obeys Q) actual /\
  LENGTH replay < LENGTH actual ==>
  ?ev marks next i.
    lower_budget_path F (D,lo,explicit,C) root (replay ++ [ev]) marks next /\
    active_inst q.bp_fn i q.bp_state /\ Q q.bp_prov q.bp_taint q.bp_fn i q.bp_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_then strip_assume_tac lower_budget_entry_point_members >>
  qabbrev_tac `n = LENGTH (replay:lower_budget_event list)` >>
  qpat_assum `lower_budget_path F _ root actual _ _`
    (mp_tac o MATCH_MP (SPEC_ALL lower_budget_path_take)) >>
  disch_then (qspec_then `SUC n` mp_tac) >>
  impl_tac >- decide_tac >>
  disch_then (qx_choosel_then [`at_cut`, `marks`]
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  `TAKE (SUC n) actual = TAKE n actual ++ [EL n actual]` by
    simp[TAKE_SUC_BY_TAKE, SNOC_APPEND] >>
  `lower_event_obeys Q (EL n actual)` by fs[EVERY_EL] >>
  qpat_x_assum `lower_budget_path F _ root (TAKE (SUC n) actual) marks at_cut`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [pairTheory.PAIR_EQ,
      GSYM SNOC_APPEND, SNOC_11, NOT_SNOC_NIL] o
     ONCE_REWRITE_RULE [lower_budget_path_cases] o
     PURE_ONCE_REWRITE_RULE [ASSUME ``TAKE (SUC n) actual = TAKE n actual ++ [EL n actual]``]) >>
  gvs[SNOC_APPEND, lower_event_obeys_def] >>
  `LENGTH (TAKE n actual) = LENGTH (replay:lower_budget_event list)` by
    simp[LENGTH_TAKE, Abbr `n`] >>
  drule_all_then (assume_tac o CONJUNCT1) lower_budget_path_cursor_sync >>
  gvs[] >>
  qpat_assum `_ = EL n actual` (fn eq =>
    qpat_assum `lower_budget_event_CASE (EL n actual) _ _ _`
      (assume_tac o SIMP_RULE (srw_ss()) [] o PURE_ONCE_REWRITE_RULE [GSYM eq])) >>
  qexists_tac `EL n actual` >>
  qpat_assum `_ = EL n actual` (fn th => PURE_ONCE_REWRITE_TAC [GSYM th]) >>
  qpat_assum `Abbrev (n = _)`
    (fn th => PURE_ONCE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th])
  >- (irule_at (Pos hd) lower_budget_path_next >> simp[] >> metis_tac[])
  >- (irule_at (Pos hd) lower_budget_path_block >> simp[] >> metis_tac[])
  >- (irule_at (Pos hd) lower_budget_path_call >> simp[] >> metis_tac[])
  >- (irule_at (Pos hd) lower_budget_path_ret >> simp[] >> metis_tac[])
QED

Theorem inl_budget_replay_guard:
  lower_budget_entry_point vs C root /\
  (!f. MEM f C.ctx_functions ==> ALL_DISTINCT (fn_labels f)) /\
  lower_budget_path F (D,lo,explicit,C) root actual amarks last_point /\
  lower_budget_path F (D,lo,explicit,C) root replay rmarks point /\
  LENGTH replay < LENGTH actual /\ EVERY (lower_event_obeys Q) actual /\
  active_inst point.bp_fn i point.bp_state ==>
  Q point.bp_prov point.bp_taint point.bp_fn i point.bp_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_then strip_assume_tac lower_budget_entry_point_members >>
  `MEM point.bp_fn C.ctx_functions` by metis_tac[lower_budget_path_current_fn_mem] >>
  drule_all lower_budget_replay_next >> strip_tac >>
  metis_tac[active_inst_block_lookup,optionTheory.SOME_11]
QED

Theorem inl_budget_replay_alloca_reach:
  lower_budget_entry_point vs C root /\
  (!f. MEM f C.ctx_functions ==> ALL_DISTINCT (fn_labels f)) /\
  lower_budget_path F (D,lo,explicit,C) root actual amarks last_point /\
  lower_budget_path F (D,lo,explicit,C) root replay rmarks point /\
  LENGTH replay <= LENGTH actual /\
  vs.vs_alloca_next < dimword (:256) /\
  (ctx_has_dalloca C ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp) /\
  EVERY (lower_event_obeys (\G tn fn i s. inliner_allocation_fits vs C i s)) actual /\
  active_inst point.bp_fn i point.bp_state ==>
  guarded_frame_reachable vs C point.bp_stack point.bp_params
    point.bp_prov point.bp_taint point.bp_fn i point.bp_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_then strip_assume_tac lower_budget_entry_point_members >>
  qpat_assum `lower_budget_path F _ root actual _ _`
    (mp_tac o MATCH_MP (SPEC_ALL lower_budget_path_take)) >>
  disch_then (qspec_then `LENGTH (replay:lower_budget_event list)` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choosel_then [`prefix_point`, `marks`] strip_assume_tac) >>
  `prefix_point = point` by
    (irule (cj 1 lower_budget_path_cursor_sync) >>
     qexistsl_tac [`D`,`D`,`F`,`F`,`C`,`explicit`,`explicit`,
       `TAKE (LENGTH (replay:lower_budget_event list)) actual`,`replay`,
       `lo`,`lo`,`marks`,`rmarks`,`root`] >>
     simp[LENGTH_TAKE]) >>
  qpat_x_assum `prefix_point = point` SUBST_ALL_TAC >>
  irule inl_frame_reachable_while_guarded >> simp[] >>
  qexists_tac `\G tn fn i s. inliner_allocation_fits vs C i s` >> simp[] >>
  qpat_assum `lower_budget_path F _ root (TAKE _ actual) marks point`
    (mp_tac o MATCH_MP (SPEC_ALL lower_budget_path_reachable_while)) >>
  disch_then (qspecl_then [`D`,`lo`,`explicit`,`C`,
    `\G tn fn i s. inliner_allocation_fits vs C i s`,`vs`] mp_tac) >>
  simp[EVERY_TAKE] >> metis_tac[lower_budget_entry_point_reachable_while]
QED

Theorem inl_budget_replay_allocation_fit:
  lower_budget_entry_point vs C root /\
  (!f. MEM f C.ctx_functions ==> ALL_DISTINCT (fn_labels f)) /\
  lower_budget_path F (D,lo,explicit,C) root actual amarks last_point /\
  lower_budget_path F (D,lo,explicit,C) root replay rmarks point /\
  LENGTH replay < LENGTH actual /\
  EVERY (lower_event_obeys (\G tn fn i s. inliner_allocation_fits vs C i s)) actual /\
  vs.vs_alloca_next < dimword (:256) /\
  (ctx_has_dalloca C ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp) /\
  active_inst point.bp_fn i point.bp_state ==>
  inliner_allocation_fits vs C i point.bp_state /\
  point.bp_state.vs_alloca_next < dimword (:256) /\
  (ctx_has_dalloca C ==> point.bp_state.vs_alloca_next <= w2n vs.vs_initial_fmp)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `LENGTH (replay:lower_budget_event list) <= LENGTH actual` by decide_tac >>
  drule_all_then assume_tac inl_budget_replay_alloca_reach >>
  drule_then strip_assume_tac inl_reach_guarded_frontier >> simp[] >>
  mp_tac (BETA_RULE (Q.INST
    [`Q` |-> `\G tn fn i s. inliner_allocation_fits vs C i s`]
    (SPEC_ALL inl_budget_replay_guard))) >>
  asm_rewrite_tac[]
QED

Theorem mapped_operand_taint_ok:
  taint_ok fn tn inst s ==>
  ti.inst_operands = MAP (ren : operand -> operand) inst.inst_operands ==>
  inst.inst_opcode = ti.inst_opcode /\
  (!op. MEM op inst.inst_operands ==> op_taint ttn (ren op) SUBSET op_taint tn op) /\
  (!b. inst.inst_opcode = MUL /\ MEM b inst.inst_operands /\ op_taint tn b = {} ==>
       eval_operand (ren b) t = eval_operand b s) /\
  MEM top ti.inst_operands /\ op_taint ttn top <> {} ==>
  ti.inst_opcode = ASSIGN \/
  (ti.inst_opcode = MUL /\
   ?b. (ti.inst_operands = [top; b] \/ ti.inst_operands = [b; top]) /\
       op_taint ttn b = {} /\
       (eval_operand b t = SOME 0w \/ eval_operand b t = SOME 1w)) \/
  ((ti.inst_opcode = SHL \/ ti.inst_opcode = SHR \/ ti.inst_opcode = SAR) /\
   ?n. ti.inst_operands = [n; top] /\ op_taint ttn n = {}) \/
  ((ti.inst_opcode = MSTORE \/ ti.inst_opcode = SSTORE \/
    ti.inst_opcode = TSTORE \/ ti.inst_opcode = ISTORE) /\
   ?a. ti.inst_operands = [a; top] /\ op_taint ttn a = {})
Proof
  cheat
QED

Theorem raw_prefix_non_phi:
  wf_function fn /\ raw_reachable vs C fn inst s ==> inst.inst_opcode <> PHI
Proof
  cheat
QED

Theorem scalar_first_prov_two:
  inl_reach_prov sites dyn (op_prov H a) (op_prov G a) (op_prov tG a') /\
  inl_reach_prov sites dyn (op_prov H b) (op_prov G b) (op_prov tG b') /\
  (op_prov G a = NONE ==> op_prov H a = NONE) /\
  (op_prov H b = NONE /\ op_prov G b = NONE \/
   op_prov H a = NONE /\ op_prov G a = NONE) ==>
  inl_reach_prov sites dyn (first_prov H [a;b]) (first_prov G [a;b]) (first_prov tG [a';b'])
Proof
  cheat
QED

Theorem scalar_masked_taint:
  inl_scalar_masked i.inst_opcode /\ j.inst_opcode = i.inst_opcode /\
  i.inst_operands = [a;b] /\ j.inst_operands = [a';b'] /\
  eval_operand a s = SOME x /\ eval_operand b s = SOME z /\
  eval_operand a' t = SOME y /\ eval_operand b' t = SOME w /\
  inl_scalar_binary_inputs sites dyn (w2n t.vs_fmp) f tn i.inst_opcode a b x z y w /\
  op_taint tt a' SUBSET op_taint tn a /\ op_taint tt b' SUBSET op_taint tn b ==>
  out_taint tt j t SUBSET out_taint tn i s
Proof
  cheat
QED

Theorem inliner_ptr_row_at_o1[simp]:
  inliner_ptr_row_at ShapeO1 C =
    (?P W. (!nm. W nm SUBSET P nm) /\
           EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn))
             C.ctx_functions /\ inline_ptr_ok P W (reachable_ctx C))
Proof
  cheat
QED

Theorem inl_boundary_live_affine_at:
  frame_reachable F vs C stk PG G tn fn i s /\
  EVERY (inliner_code_pred row_shape P) C.ctx_functions /\
  active_inst fn i s /\ opaque_use_ok fn /\ inst_wf i /\
  step_inst_base i s = OK post /\ taint_ok fn tn i s /\
  f.if_fn = fn /\ inl_frame_projection discarded f s G H tn.t_var /\
  (!v. v IN discarded ==> ~MEM (Var v) i.inst_operands) /\
  inl_R lo D tn sites dyn (inl_site_clone_ids site) (f::fs) t /\
  occurrence_env_ok (dyn_floor C vs) B owners f.if_occ f.if_prov ==>
  inl_restore_live_affine f t i
Proof
  cheat
QED
