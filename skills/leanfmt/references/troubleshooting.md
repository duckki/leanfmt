# Troubleshoot leanfmt

## Import or parser failure

Reproduce one affected file with the project's wrapper or `lake exe fmt`.
Record the version, command, target file, and first error. Compare the target
project's Lean toolchain with the Lean version reported by the formatter.

```sh
lake env lean --version
lake exe fmt --version
```

To isolate a launcher problem, run the cached binary with `lake env` and the
same arguments from the target root. If the launcher cannot find the executable,
check the configured cache directory, any `LEANFMT_CACHE_ROOT` override,
and the build output.

If the command reports an unknown leanfmt version from the target directory,
report the repo's release pin and check the resolved commit in the cache manifest.
If the Lean versions differ, select or build the matching cache entry using the
[setup guide](setup-and-ci.md).

For missing modules, incompatible compiled imports, or an
`environment already contains` error, compare with Lean in the same project
environment.

```sh
lake env lean MyProject/File.lean
```

When the wrapper loads Lake setup files or parser plugins, carry that setup
over to the comparison. If Lean reproduces the import error, investigate the
project's build artifacts and dependency versions using its normal build or
cache workflow. If Lean succeeds with the same setup, keep the import header
and the relevant module or plugin setup in the leanfmt reproduction.

## Formatting drift or exceptions

```sh
lake exe fmt --check --check-exception --check-idempotent MyProject/File.lean
```

Use the project's line width. This dry run checks preservation, actionable
overflow, and idempotency. `needs formatting` on its own is ordinary drift.
A `format fallback` means leanfmt kept the original source for that file.
For a fallback, a preservation failure, an overflow diagnostic, or a
non-idempotent result, keep the original text and reduce the input while
preserving the failure. When investigating long lines, account for protected
layouts and indivisible tokens, which can exceed the target width.

Use `--check-missing-rules` when specifically auditing rule coverage. For an
applied formatting change, also build the affected target to check that it
still elaborates.

## Slow or stuck checks

Keep the toolchain, imports, width, and diagnostics fixed when comparing
runs. Profile an affected file in the target Lake environment. Check
`--help` for profile support in the pinned version.

```sh
lake exe fmt --check --profile --jobs 1 MyProject/File.lean
```

Compare import setup (`import-env` or `environment`) with the `format` phase,
which includes parsing, any required Lean frontend replay, rendering, and
enabled diagnostics. A slow `format` phase alone leaves the cause open.
If the slowdown mainly affects batches, record the file, import-group, and
worker counts. Compare the same batch at lower `--jobs` to test for memory
or scheduling pressure. If progress stalls, retain the last progress line
and try the suspected file on its own.

Report a reproducible issue with the formatter and Lean versions, the exact
command, the observed output or timings, and the smallest source and Lake
setup that still reproduce it.
