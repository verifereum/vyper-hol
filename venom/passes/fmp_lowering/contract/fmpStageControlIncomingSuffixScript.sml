(* A cut of the ordinary installer's output at the selected block. *)
Theory fmpStageControlIncomingSuffix
Ancestors
  fmpStageControlLayout fmpLowerDefs callLayoutDefs venomInst list

Theorem fmp_control_incoming_drop:
  blocks = entry'::rest' /\
  entry'.bb_instructions = users ++ OPTION_TO_LIST oldpc ++ tail /\
  fmp_install_root ctx fn (FmpRootLayout (LENGTH users) root newpc s) blocks =
    SOME (out,s') /\
  (newpc = NONE <=> oldpc = NONE) /\
  (root = NONE ==> newpc = oldpc) /\
  lookup_block lbl blocks = SOME pre /\
  (lbl = entry'.bb_label /\ IS_SOME root ==>
   LENGTH users + LENGTH (OPTION_TO_LIST oldpc) <= cut) ==>
  ?post. lookup_block lbl out = SOME post /\
    DROP (cut + (if lbl = entry'.bb_label /\ IS_SOME root then 1 else 0))
      post.bb_instructions = DROP cut pre.bb_instructions
Proof
  strip_tac >> Cases_on `root` >> gvs[]
  >- (drule_all fmp_control_install_no_root >> simp[]) >>
  Cases_on `lbl = entry'.bb_label` >> gvs[]
  >- (drule_all fmp_control_install_suffix >>
      simp[callLayoutDefsTheory.OPTION_TO_LIST_def] >> strip_tac >>
      gvs[lookup_block_def, FIND_thm]) >>
  drule_all fmp_control_install_other >> simp[]
QED
