---
name: leanfmt
description: Use leanfmt to format or check Lean files, set up formatting in a Lean project, or diagnose leanfmt import failures, formatting exceptions, and slow runs.
---

# leanfmt

Find the project's formatter command in `AGENTS.md`, the README, CI, or a
wrapper script. Use the wrapper when it supports the requested mode and file
scope. For a direct call, keep the project's working directory, pinned
toolchain, and formatting options. When leanfmt is a Lake dependency, run
`lake exe fmt` from the project root.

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
