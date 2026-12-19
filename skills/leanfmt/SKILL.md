---
name: leanfmt
description: Use leanfmt to format or check Lean files, set up formatting in a Lean project, or diagnose leanfmt import failures, formatting exceptions, and slow runs.
---

# leanfmt

Find the project's formatter command in `AGENTS.md`, the README, CI, or a
wrapper script. Use an existing wrapper when it supports the requested mode
and file scope. Run `lake exe fmt` from the target project root and keep its
pinned toolchain and formatting options. For a cached installation, the
launcher prepares the formatter on demand using the project's pinned version
and cache location. The sample launcher also uses a checked-in file selection
policy when given only formatter options.

Pass the requested Lean files explicitly unless the task calls for a directory
or project-wide run. Use `--check` for a dry run that fails on formatting drift.
Omit it when asked to apply formatting.

```sh
lake exe fmt --check MyProject/File.lean
lake exe fmt MyProject/File.lean
```

Use plain `--check` when CI needs to reject drift. With `--check-exception`,
`--check-idempotent`, or `--check-missing-rules`, `--check` reports drift and
bases its exit status on diagnostics and processing errors.

- For installation, CI, or formatting only changed files, read
  [setup and CI](references/setup-and-ci.md).
- For import failures, fallbacks, line overflow, or slow checks, read
  [troubleshooting](references/troubleshooting.md).
