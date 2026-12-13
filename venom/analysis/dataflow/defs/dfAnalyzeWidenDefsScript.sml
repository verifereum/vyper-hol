(*
 * Dataflow state and queries for analyses with widening.
 *)

Theory dfAnalyzeWidenDefs
Ancestors
  dfAnalyzeDefs

(* ===== Widening state ===== *)

(* Extends df_state with per-block visit counts and cached entry values.
   dws_entry: stored so widening can compare old entry vs new join result.
   dws_visits: how many times each block has been processed. *)
Datatype:
  df_widen_state = <|
    dws_inst : (string # num, 'a) fmap;
    dws_boundary : (string, 'a) fmap;
    dws_entry : (string, 'a) fmap;
    dws_visits : (string, num) fmap
  |>
End

(* ===== Query API ===== *)

Definition df_widen_at_def:
  df_widen_at (bottom : 'a) (st : 'a df_widen_state) lbl idx =
    case FLOOKUP st.dws_inst (lbl, idx) of
      NONE => bottom
    | SOME v => v
End

Definition df_widen_boundary_def:
  df_widen_boundary (bottom : 'a) (st : 'a df_widen_state) lbl =
    case FLOOKUP st.dws_boundary lbl of
      NONE => bottom
    | SOME v => v
End

Definition df_widen_entry_def:
  df_widen_entry (bottom : 'a) (st : 'a df_widen_state) lbl =
    case FLOOKUP st.dws_entry lbl of
      NONE => bottom
    | SOME v => v
End

Definition df_widen_visits_def:
  df_widen_visits (st : 'a df_widen_state) lbl =
    case FLOOKUP st.dws_visits lbl of
      NONE => 0
    | SOME n => n
End
