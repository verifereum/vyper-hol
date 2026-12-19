Theory dispatchFrameDefs
Ancestors
  allocaRemapDefs moduleLoweringProps ptrDiscipline venomMemProps venomState vyperLoweringCorrect

Definition dispatch_entry_frame_def:
  dispatch_entry_frame lo initial s <=>
    s with <| vs_vars := initial.vs_vars; vs_prev_bb := initial.vs_prev_bb;
              vs_current_bb := initial.vs_current_bb; vs_inst_idx := initial.vs_inst_idx;
              vs_memory := initial.vs_memory; vs_allocas := initial.vs_allocas;
              vs_alloca_next := initial.vs_alloca_next |> = initial /\
    allocas_from 0 s /\ alloca_inv s /\ s.vs_alloca_next = lo /\
    (!a. lo <= a ==> mem_byte_at s.vs_memory a = 0w)
End

Theorem dispatch_entry_frame_zero:
  vars_pc_only initial s /\ initial.vs_allocas = FEMPTY /\
  initial.vs_alloca_next = 0 /\ initial.vs_memory = [] ==>
  dispatch_entry_frame 0 initial s
Proof
  simp[vars_pc_only_def, dispatch_entry_frame_def, venom_state_component_equality] >>
  rw[allocas_from_def, alloca_inv_empty, mem_byte_at_def]
QED

Theorem registration_dispatch_frame_zero:
  initial_venom_state_rel tops am tx vs /\
  vars_pc_only (vs with <|vs_prev_bb := NONE; vs_current_bb := elbl; vs_inst_idx := 0|>) s ==>
  dispatch_entry_frame 0 (vs with <|vs_prev_bb := NONE; vs_current_bb := elbl; vs_inst_idx := 0|>) s
Proof
  strip_tac >> irule dispatch_entry_frame_zero >> fs[initial_venom_state_rel_def]
QED
