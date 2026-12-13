Theory createHaltRun
Ancestors
  createHaltDefs venomExecSemantics venomEffects venomInst venomState

Theorem create_halt_exempt_static:
  s.vs_call_ctx.cc_static ==> ~create_halt_exempt M fn s
Proof
  simp[create_halt_exempt_def]
QED
