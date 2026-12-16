# Unfinished proof of `dft_create_halt_core`

Scratch material, not part of the build.

- `dftCreateHaltCoreDraft.sml.txt`: draft of `venom/compiler/dftCreateHaltCoreScript.sml`
  with the proof of `dft_create_halt_core` started. It does not build: the proof stops at the goals below.
  To work on it, copy it over `venom/compiler/dftCreateHaltCoreScript.sml`.
- `dft_create_halt_core_open_goals.txt`: the goals left, with their assumptions.

State: in the branch where the first function's run reaches the read, the window lemma
`create_halt_run_window` is applied and two of its premises remain (the memory fact at each kept
reader of the window, and operand availability in the emitted instruction order). The branch where
the first function's run stops at a create is open from its start.
