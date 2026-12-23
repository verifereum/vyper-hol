(*
 * Scratch statements: the O2 pass list without the two copy forwarding
 * passes, and the renumbering between the two lists.  STATED, NOT PROVED:
 * every Theorem here ends in `cheat`.
 *
 * Positions count from 0, as in EL k o2_fn_passes.  The two passes sit at 23
 * and 24.  This is the only file where the two numberings meet: everything
 * else keeps the positions of the full list.
 *)
Theory o2NoFwdList
Ancestors
  o2FnRowCheck fnScheduleRowContract o2PassContract o1PassContract
  o2PolicySpec venomPassSchedule venomPolicyTypes list combin

(* ===== The list ===== *)

(* The filter is the one of run_named_fn_schedules_idle_fwd_dropped. *)
Definition o2_fn_passes_no_fwd_def:
  o2_fn_passes_no_fwd =
    FILTER
      (\pass. ~MEM (fn_pass_tag pass)
                 [VP_InternalReturnCopyForwarding;
                  VP_ReadonlyInvokeArgCopyForwarding]) o2_fn_passes
End

(* From a position of the shorter list to the full list's. *)
Definition o2_full_position_def:
  o2_full_position (k : num) = if k < 23 then k else k + 2
End

(* And back.  Positions 23, 24 and 25 are one stage of the shorter list. *)
Definition o2_no_fwd_position_def:
  o2_no_fwd_position (k : num) =
    if k <= 23 then k else if k <= 25 then 23 else k - 2
End

Theorem o2_fn_passes_no_fwd_positions:
  LENGTH o2_fn_passes_no_fwd = 58 /\
  (!k. k < LENGTH o2_fn_passes_no_fwd ==>
       EL k o2_fn_passes_no_fwd = EL (o2_full_position k) o2_fn_passes) /\
  (!k. 25 <= k ==> DROP (k - 2) o2_fn_passes_no_fwd = DROP k o2_fn_passes)
Proof
  cheat
QED

(* ===== Rows ===== *)

(* No clause of the rows tells 23, 24 and 25 apart. *)
Theorem o2_fn_rows_at_fwd:
  o2_fn_row 24 = o2_fn_row 23 /\ o2_fn_row 25 = o2_fn_row 23 /\
  o2_fn_row_no_djmp 24 = o2_fn_row_no_djmp 23 /\
  o2_fn_row_no_djmp 25 = o2_fn_row_no_djmp 23 /\
  o2_fn_row_djmp_inv 24 = o2_fn_row_djmp_inv 23 /\
  o2_fn_row_djmp_inv 25 = o2_fn_row_djmp_inv 23
Proof
  cheat
QED

(* For any pass list: the contracts of a list are one contract a position. *)
Theorem rows_step_contracts_from_with_shape_EL:
  !shape R rpolicy passes n.
    rows_step_contracts_from_with_shape shape R rpolicy n passes <=>
    !k. k < LENGTH passes ==>
        rows_step_contract_with_shape shape R (n + k) rpolicy (EL k passes)
Proof
  cheat
QED

(* The contracts at the full list's positions, without those at 23 and 24,
   give the shorter list's.  R is o2_fn_row or one of its two variants; the
   step at 22 ends in row 23, which is row 25. *)
Theorem rows_step_contracts_no_fwd:
  !shape R rpolicy.
    R 25 = R 23 /\
    (!k. k < LENGTH o2_fn_passes /\ k <> 23 /\ k <> 24 ==>
         rows_step_contract_with_shape shape R k rpolicy (EL k o2_fn_passes)) ==>
    rows_step_contracts_from_with_shape shape (R o o2_full_position) rpolicy 0
      o2_fn_passes_no_fwd
Proof
  cheat
QED

(* o2_walk_rows_linear for the shorter list. *)
Theorem o2_walk_rows_linear_no_fwd:
  !policy rpolicy.
    resolve_o1_policy policy = SOME rpolicy ==>
    rows_step_contracts_from_with_shape ShapeO2
      (o2_fn_row_no_djmp o o2_full_position) rpolicy 0 o2_fn_passes_no_fwd
Proof
  cheat
QED

(* ===== Stages ===== *)

(* The stages of a run of the shorter list, read at the full list's positions:
   rows and shapes at every position, the steps below 23 with the views of
   the shorter list, and the steps from 25 on with the views of the full
   one.  No step is claimed at 23 or 24, where the stage stays the same. *)
Theorem o2_no_fwd_stages_full_positions:
  !shape R rpolicy stage.
    R 24 = R 23 /\ R 25 = R 23 /\
    (!k. k < LENGTH o2_fn_passes_no_fwd ==>
         ctx_pass_stage rpolicy (EL k o2_fn_passes_no_fwd)
           (walk_view_at shape (R o o2_full_position) rpolicy (SUC k)
              (DROP (SUC k) o2_fn_passes_no_fwd)) (stage k) (stage (SUC k))) /\
    (!k. k <= LENGTH o2_fn_passes_no_fwd ==>
         o1_ctx_shape_at shape (stage k) /\
         EVERY (R (o2_full_position k)) (stage k).ctx_functions) ==>
    (!k. k <= LENGTH o2_fn_passes ==>
         o1_ctx_shape_at shape (stage (o2_no_fwd_position k)) /\
         EVERY (R k) (stage (o2_no_fwd_position k)).ctx_functions) /\
    (!k. k < 23 ==>
         ctx_pass_stage rpolicy (EL k o2_fn_passes)
           (walk_view_at shape (R o o2_full_position) rpolicy (SUC k)
              (DROP (SUC k) o2_fn_passes_no_fwd))
           (stage (o2_no_fwd_position k))
           (stage (o2_no_fwd_position (SUC k)))) /\
    (!k. 25 <= k /\ k < LENGTH o2_fn_passes ==>
         ctx_pass_stage rpolicy (EL k o2_fn_passes)
           (walk_view_at shape R rpolicy (SUC k) (DROP (SUC k) o2_fn_passes))
           (stage (o2_no_fwd_position k))
           (stage (o2_no_fwd_position (SUC k))))
Proof
  cheat
QED
