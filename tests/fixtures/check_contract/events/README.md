Each `<name>.json` here is the sanitized annotated AST and storage layout of
`<name>.vy`, generated with Vyper at `VYPER_PIN`
(v0.5.0b3) under Python 3.11.11. `libp.vy` is
the module `event_import_user_module.vy` imports. Each JSON's
`source_sha256sum` is the SHA-256 of its `.vy` file.

Use the [event fixture generator](../../../../bytecode/README.md#event-regressions-issue-570)
from the repository root. Its default mode checks the tracked files and
`--update` regenerates them. For imported interfaces, it replaces the stock
Vyper install root with `pinned-vyper/` and preserves the path below it.

`vyperEventFixtureTestTheory` runs the frontend and the contract checker in
both modes on all ten inputs. It also checks that the three `event_import_*`
inputs are rejected when projected to a single module.
