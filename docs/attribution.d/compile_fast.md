# Early diagnostics during local Lean checks

The streaming option in [compile_fast.py](../../scripts/compile_fast.py) and
its [regression tests](../../tests/test_compile_fast_stream.py) are original
contributions by @Airmongsity with GPT-6 in Codex Desktop, under Apache-2.0.
The existing command, project setup and library path handling are unchanged
when this option is omitted.

## See the first error while checking the rest of the file

From the toolkit root, point `--repo` at a checkout with a prepared `lean/`
project. Pass extra Lean arguments after `--`.

```sh
python scripts/compile_fast.py Draft.lean --repo "$PROJECT" --stream-diagnostics
```

The option adds Lean's `--json` flag. Stdout retains the opening and closing
status lines and relays each compiler line as it arrives. The wrapper launches
one compilation and waits for it to finish. Later errors, the requested
`--olean-out` path and the compiler's exit code are preserved. This remains a
local typecheck. Run all required verification before submission.

Two timing lines go to stderr alongside Lean's own stderr output.

- `[compile_fast] first_error_seconds=...` appears once after the first JSON
  error with a nonempty message, a positive line and a nonnegative column.
  Warnings, information and unlocated failures do not trigger it.
- `[compile_fast] elapsed_seconds=...` appears after Lean exits. Both clocks
  start on entry to the Python command and include project setup. Always
  inspect the exit code, including when the first marker is absent.

These times measure visibility to the wrapper. On Linux the command uses
`stdbuf -oL` when available to request line buffering. On Windows and other
systems where Lean buffers its own output, short diagnostics may arrive
together at exit. Feedback can also be delayed by an outer log collector.

For a comparison, run the same file and options with `-- --json` in place of
`--stream-diagnostics`. Compare complete stdout, exit code and the time between
the first visible error and process completion. The option leaves the amount
of proof checking unchanged.
