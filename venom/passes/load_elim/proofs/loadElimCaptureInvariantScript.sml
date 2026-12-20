Theory loadElimCaptureInvariant
Ancestors
  loadElimDefs loadElimKeyRead loadElimOccurrence list rich_list

(* Post-PHI/body-phase invariant only.  Actions carry no key field, so each
   validated computation witness indexes its own read obligation.  This is
   separate from padded equivalence and from target instruction indices. *)
Definition le_latest_captures_def:
  le_latest_captures m ctx cfg result actions sites demanded h t <=>
    !pa key lbl inst su su' pre bb u p suffix.
      MEM pa actions /\
      compute_phi_action su m cfg result key lbl inst = SOME (pa,su') /\
      h = pre ++ PhiOcc bb u p :: suffix /\
      bb.bb_label = pa.pa_join_lbl /\
      (!b x y. MEM (PhiOcc b x y) suffix ==> b.bb_label <> pa.pa_join_lbl) ==>
      ?w. lookup_var pa.pa_phi_out t = SOME w /\
          (demanded pre u key ==>
           le_key_read_at (sites pre u) ctx.lctx_addr_space key u = SOME w)
End

Theorem le_latest_captures_empty[simp]:
  le_latest_captures m ctx cfg result actions sites demanded [] t
Proof
  simp[le_latest_captures_def]
QED

Theorem le_latest_captures_lookup_transport:
  le_latest_captures m ctx cfg result actions sites demanded h t /\
  (!pa. MEM pa actions ==>
    lookup_var pa.pa_phi_out t' = lookup_var pa.pa_phi_out t) ==>
  le_latest_captures m ctx cfg result actions sites demanded h t'
Proof
  simp[le_latest_captures_def] >> metis_tac[]
QED
