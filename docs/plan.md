# Release status and development follow-ups

Rules describe general syntax ownership. External paths and declaration names
are evidence for tests, never formatter conditions. Missing-rule coverage is
release-blocking only for Lean's standard library and Mathlib.

## Open Issues

No currently reproduced formatting blocker remains. The v0.4.8 external release
gate completed on November 19, 2026, covering Mathlib, CSLib, Flare, and GraphQL
with preservation, actionable-overflow, and independent idempotency checks plus
post-format builds. The [1.0 release notes](releases/v1.0.0.md) record the exact
revisions, scope, and exclusions.

The v1.0.0 preparation changes documentation and the package version only. It
carries forward that validation because the formatter, parser, dependencies,
and toolchain are unchanged. The [stability policy](stability.md) defines the
release commitments under review.
## Progress

### Release validation

Run `scripts/validate-release-projects.sh` for the complete external gate on
Mathlib, CSLib, Flare, and GraphQL. Mathlib and CSLib use fresh shallow checkouts
of the tags matching leanfmt's `lean-toolchain`. Flare and GraphQL use GitHub's
`main` branches. Formatter-only checkpoints do not replace changed-module and
post-format builds. Compare performance with identical inputs, exact imports,
diagnostics, and worker limits.
A formatting or parser change requires a fresh release gate; earlier results do
not validate later changes. Documentation and version-only releases may reuse
a completed gate when its implementation, dependencies, and toolchains are
unchanged; record the validated revision and any scope limits in the release notes.

## Deferred Optimization Opportunities

These opportunities remain deferred. They are performance costs, not known
formatting-correctness failures.

### Aggregate worker memory

Memory-aware scheduling remains deferred. Measure peak physical footprint across
the formatter process group, including compressed memory. Use the same inputs,
diagnostics, and worker count for baseline and candidate runs.

### Required prefix elaboration and evaluation cost

```lean
theorem evidence : True := by trivial
attribute [local simp] evidence
```

Unaudited standalone attributes, deriving, and unaudited declaration metadata
retain complete-prefix replay. Audit active implementations before
extending the neutral-effect classifier; attribute spelling alone is insufficient.
Unknown handlers must still observe complete declarations, proofs, and attributes.
Native snapshots require unchanged syntax and positions, so do not share final
state with independent idempotency parses or guess source dependencies.
Explicit parser-neutral contracts can avoid unnecessary replay but cannot bound
arbitrary proof elaboration that a later unaudited observer requires.
A later observer such as `#guard` can make frontend replay expensive. Profile
elaboration and evaluation separately from layout, and retain independent
parsing and complete state when investigating reuse.

### Cascading join retry cost

```lean
  else /- A near-width-limit comment. -/ if secondCondition then
    secondResult
  else /- Another near-width-limit comment. -/ if thirdCondition then
    thirdResult
```

Overlapping continuation tails can require repeated rendering when restoring one
nested base makes the next join overflow. Existing owner-local retries and cached
source facts reduce cost but do not establish linear scaling. Retain the
32/64/128-clause controls. Accepted-piece reuse needs a contract covering placement,
suffix fit, comments, feedback, and trace equivalence. This is a worst-case
performance issue, not a known formatting failure.

### Future design review: accepted-piece reuse

Resolve the reuse contract before adding a render cache. Require equivalent
output, diagnostics, feedback, and traces across placement and suffix changes,
plus improved scaling in the stress controls. Prefix replay remains separately
subject to complete-state equivalence for commands without a neutral contract.

## Historical validation evidence

The records below describe earlier development checkpoints. Their pending work
and partial runs are historical; the completed v0.4.8 gate above is the current
release baseline.

### Tight custom infix checkpoint

Parser-derived per-side spacing preserves source adjacency without symbol
exceptions, new line-break APIs, or renderer changes. Operator-owned facts survive
equal-precedence chain flattening; complex descriptors and formatter overrides
retain the previous spacing policy.

- Full local build, unit suite, development lint, fixture regeneration, and
  self-formatting pass. Final dry checks report no drift, preservation failures,
  actionable overflow, fallback, or non-idempotence. Fixtures are unchanged.
- Lean 4.33.1 compatibility passes, including private and exported import tests
  for tight, spaced, asymmetric, mixed-chain, comment, and fallback cases.
- All 42 Mathlib files containing `⁄` at revision `0df444a360eaa60ab8c11dca51a86af692955474`
  pass width-100 formatting diagnostics (including missing rules), compilation,
  and the actual whitespace linter. The old formatter reproduces the Point
  binder warning. Fourteen files differ from the old output: preserved `⁄` and
  local `𝖣` notation, plus resulting line fitting. Three missing dependency
  artifacts were rebuilt in scratch; the existing Mathlib checkout is untouched.
- Ephemeris (28 files, default width 90) and Flare (61 files, width 100) pass
  checkpoint validation with automatic worker counts, no exceptions, and no
  formatting changes. These are formatter-only checks, not new project builds.

The identical-input Mathlib comparison took 81s for both binaries. Ephemeris took
17s and Flare 58s in checkpoint mode; a separate identical-input Flare control
took 73s with the old binary and 45s with the candidate, with identical output.
The historical 32s Flare timing was not reproduced by the old binary either;
these single runs do not establish a speedup. Peak monitored physical footprint
was 4.724 GiB for the Mathlib comparison/build/lint run and 4.589 GiB for the
Ephemeris/Flare checkpoint run.

A warmed local control using the same four profiling inputs and three timed
samples per binary has median format-total 14,392ms before versus 14,303ms after,
with render time 5,717ms versus 5,597ms. These controls show no observed performance
regression; they do not establish release-wide performance.

Logs: `.scratch/infix-local-{initial,final}.log`, `.scratch/infix-self-format.log`,
`.scratch/infix-compatibility.log`, `.scratch/infix-mathlib-validation.log`,
`.scratch/infix-external-checkpoints.log`, `.scratch/infix-flare-comparison.log`,
and `.scratch/infix-profile.log`.
The 42-file Mathlib check does not replace a complete fresh release gate.

### Historical Ephemeris and Flare checkpoint

The allocator and audited print-command changes pass complete validation with
Lake cache, automatic worker counts, and default parser behavior. Ephemeris uses
the default width (90); Flare uses width 100:

- `~/work/formal-software-engineering/chebyshev-ephemeris`, commit
  `643689336add9cf5883012fe1c64fa2cdfd64531`, Lean 4.33.1.
- `~/work/formal-software-engineering/flare-lean`, commit
  `4b13508e1451a26fac7e7c07efa856b444a2ecfc`, Lean 4.33.1.

| Project | Width | Checked files | Format and diagnostics | Initial / changed / final build |
| --- | --- | ---: | ---: | --- |
| Ephemeris | default (90) | 28 | 12s | 68s / unchanged / 2s |
| Flare | 100 | 61 | 32s | 97s / unchanged / 2s |

Both projects pass preservation, actionable overflow, fallback, and independent
idempotency checks with no exceptions or formatting changes. Missing-rule checks
remain disabled for both projects. The fresh default-width Ephemeris run
supersedes its earlier width-100 result.
Flare's `Tests/ProofAudit.lean` was reported and skipped because it has no Lake
module target; all 61 owned sources, including `Lint.lean`, were checked.

The complete default-width Ephemeris run took 178s with 2.982 GiB peak
process-group physical footprint; log: `.scratch/ephemeris-default-checkpoint.log`.
Flare's result is in `.scratch/ephemeris-flare-checkpoint.log`; that earlier
466s combined run includes the superseded Ephemeris width-100 control and peaked
at 4.471 GiB. Memory pressure remained normal.
Both original checkouts remain clean.
Checkpoint manifests are recorded under
`.scratch/external-validation/logs/{chebyshev-ephemeris,flare-lean}/`.

### Local and release gates

The allocator correction passes the complete current-toolchain local gate
(211.4s / 4.053 GiB), with no fixture drift or diagnostic exceptions, and the
Lean 4.33.0-rc1 compatibility suite (24.5s / 2.608 GiB). The new symbol check
rejects the previous binary with an embedded `_mi_malloc_small` definition.
Only the new runtime test needed self-formatting.

Five measured samples after a warmup, using the same representative input and
three formatter/test source files, gave median total formatting time
13,904 -> 13,987ms (+0.6%). Rendering alone was 5,232 -> 5,488ms (+4.9%);
parsing was 7,990 -> 7,846ms. Output is byte-identical. The zeroing allocator
entry point has a small measured rendering cost, not a demonstrated total-time
improvement. Logs are `.scratch/allocator-profile-{before,after}.log`.

The native plugin startup fix links `fmt` against `libleanshared` through Lake's
`moreLinkArgs`. The new direct/worker regression reproduces exit 139 without that
setting and passes with it. The lazy-loading change passes the full local gate
without fixture drift (237.3s / 4.049 GiB), and all compatibility suites pass on
Lean 4.30.0, 4.31.0, 4.32.0, and 4.33.1 (serially, 204.5s / 2.722 GiB).
These are local macOS results;
the added macOS CI job and existing Linux CI still need remote execution.

Run focused checks, then the complete local gate:

```sh
lake build
lake test
make lint
lake exe fmt-test --update-fixture Tests/Fixtures/*/*.leanfmt
lake exe fmt --check-exception --check-idempotent -r LeanFmt
lake build
lake test
lake exe fmt-test --update-fixture --check Tests/Fixtures/*/*.leanfmt
lake exe fmt --check --check-exception --check-idempotent -r LeanFmt
git diff --check
```

Review all generated fixture and self-format changes. Normal validation uses
automatic worker counts. For memory-constrained validation or isolated profiling,
explicitly set `--jobs 1` or `LEANFMT_VALIDATION_FORMATTER_JOBS=1`; this does not
change the default. Serialize heavy runs and monitor compressed-inclusive memory.
Lightweight checkpoints reuse recorded build baselines for individual projects.
Report scope and omitted builds. Compare performance on identical inputs without
concurrent validation. Enable missing-rule checks for Mathlib only.

The release gate includes clean, changed-module, and complete post-format builds.
It formats only `Mathlib/` in Mathlib, uses width 100 for Mathlib, CSLib, and
Flare, and uses the default width for GraphQL. The gate checks actionable
overflow and permits protected physical lines that exceed the width.
