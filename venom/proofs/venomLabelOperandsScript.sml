Theory venomLabelOperands
Ancestors
  venomExecSemantics venomInst list

Theorem extract_labels_MAP_Label[simp]:
  !ls. extract_labels (MAP Label ls) = SOME ls
Proof
  Induct >> simp[extract_labels_def]
QED
