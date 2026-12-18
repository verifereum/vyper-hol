# Chained O2 Venom comparison

Run from the repository root with the patched Vyper at `VYPER_PIN` installed
by `bytecode/python-o1-bytecode-fixtures --install`. Use the test export
whose provenance passes `tools/vyper_test_exports.py check`.

```sh
harness=bytecode/native/o2-pass-check
python3 "$harness/emit_source.py" bytecode/native
holbuild -j4 build o2PassEmitTheory
mlton -output "$results/runner" "$harness/runner.mlb"
PYTHONHASHSEED=0 "$patched/venv/bin/python" -B "$harness/trace.py" \
  "$results/capture" --exports "$exports" --jobs 2
python3 -B "$harness/replay.py" "$results/capture" "$results/runner" \
  "$results/baseline" --jobs 2
```

Omit `--exports` to capture the repo's native fixtures. Compile the runner
from each revision under comparison and replay the same capture. The
generated theory and emitted SML are scratch build inputs.

The first cut seeds the runtime or deploy unit from the pin's lowering.
The runner threads the emitted HOL function, the enclosing context, and its
fresh-name supply. At a stop it replaces the affected function with the
pin's post-pass snapshot, or replaces the whole unit for a whole-unit stop.
The prefix covers SimplifyCFG, the unsupported pair of copy-forwarding
passes, DretDesugar, inlining at threshold 15, and reachability pruning.
It visits the pin's function order. Each walk position selects the
configured HOL dispatcher arm. LoadElimination uses the existing
per-function definition where the dispatcher has no arm. Position 38
has a two-second per-function wall-clock limit.

The trace records successful compiler runs and excluded creation contracts
in `fixtures.tsv`. A compiler error or timeout retains the position and
drops that contract's cuts. The replay compares ordered blocks and
instructions using the equal-input harness's name normalization. The
comparison includes call and FMP signatures and keeps NOPs. The report
covers function bodies. Data sections and allocation bounds are inputs
to native execution. The replay does not compare final bytes.

- `functions.tsv` gives the first difference overall and the first in
  the walk. A stopped walk is interrupted even when every observed cut
  was exact.
- `stops.tsv` records the stop reason and the preceding seed.
- `segments.tsv` records each observed segment's seed, range, and first
  difference. `segment-summary.tsv` counts the outcomes by segment.
- `summary.tsv` counts comparisons, stop reasons and first differences.

For controls, replay a fixture capture with `--segment-controls`.
This compares the chained and independent native outputs on uninterrupted
segments where the independent outputs are all exact. `--controls N`
looks for fixture contracts exact on every executable cut.
