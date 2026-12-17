# Set up leanfmt and CI

When adding leanfmt to a project, pick a released Git tag that supports the
project's `lean-toolchain`. Check the
[compatibility documentation](https://github.com/duckki/leanfmt/blob/main/docs/stability.md)
at that tag. In `lakefile.toml`, replace `vX.Y.Z` with the chosen release.

```toml
[[require]]
name = "leanfmt"
scope = "duckki"
rev = "vX.Y.Z"
```

From the downstream project root, resolve dependencies while keeping its toolchain.

```sh
lake update --keep-toolchain
lake exe fmt --version
```

For a separately built binary, use one compiled with the project's Lean
toolchain. Run it under that project's Lake environment so its imports and
syntax extensions are available.

```sh
lake env /path/to/leanfmt/.lake/build/bin/fmt --check MyProject/File.lean
```

Use the project's normal build or cache setup to make its imports available
before checking formatting. For CI that rejects formatting drift, run the
project wrapper in check mode or use plain `--check`.

```sh
lake exe fmt --check -r MyProject
```

For incremental adoption, collect null-delimited Lean paths with
`git diff --name-only -z --diff-filter=ACMR BASE...HEAD -- '*.lean'` (branch) or
`git diff --cached --name-only -z --diff-filter=ACMR -- '*.lean'` (staged). Pass
each path as its own argument and skip the formatter for an empty selection.
Review the diff and build affected Lean targets after applying formatting,
especially where the project uses custom syntax.
