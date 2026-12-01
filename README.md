# riemann-hypothesis-original

[![preservation and challenge checks](https://github.com/homeowmorphism/riemann-hypothesis-original/actions/workflows/checks.yml/badge.svg)](https://github.com/homeowmorphism/riemann-hypothesis-original/actions/workflows/checks.yml)

This repository preserves Levent Alpöge's Lean submission claiming proofs of the Riemann
hypothesis and the generalized Riemann hypothesis for Dirichlet L-functions, announced on 2026-11-20 at [alpo.ge/remark.pdf](https://web.archive.org/web/20261120141958/https://alpo.ge/remark.pdf).

The repository adds two things around the submission:

- a download of the compiled files, so that you can open the proof in Lean without compiling it;
- a setup for [Comparator](https://github.com/leanprover/comparator), a tool that checks that a
  Lean proof proves the theorems it claims.

Work on the proof continues in
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis).
Its [`alpoge` branch](https://github.com/leanprover-community/riemann-hypothesis/tree/alpoge)
cleans up and upgrades this submission. Its
[`main` branch](https://github.com/leanprover-community/riemann-hypothesis/tree/main) improves a
copy of [lsernau/grh-lean](https://github.com/lsernau/grh-lean), a shorter rewriting of the
proof.

## Theorem statements

[`src/Main.lean`](src/Main.lean) claims five theorems:

| Theorem | Statement |
|---|---|
| `riemannHypothesis` | Mathlib's `RiemannHypothesis` |
| `riemannZeta_eq_zero_re` | the same statement as riemannHypothesis, spelled out: every zero of ζ other than −2, −4, −6, … has Re s = 1/2 |
| `LFunction_ne_zero_of_half_lt_re` | L(χ, s) ≠ 0 for Re s > 1/2, for every modulus and every Dirichlet character, except the trivial character at s = 1 |
| `LFunction_eq_zero_re` | every zero of L(χ, s) with 0 < Re s < 1 has Re s = 1/2 |
| `LFunction_eq_zero_re_of_isPrimitive` | the special case of LFunction_eq_zero_re for primitive characters |

[`src/Statements.lean`](src/Statements.lean) is part of the submission. It imports only Mathlib
and defines the statements of the last four theorems. `Main.lean` imports it.

[`src/Challenge.lean`](src/Challenge.lean) was added for the Comparator check. It imports only
Mathlib, repeats those four definitions word for word, and declares the same five theorems with
`sorry` in place of the proofs.

Comparator checks that `Main.lean` proves exactly those statements and that it uses no axioms
other than `propext`, `Quot.sound` and `Classical.choice`.

## Building from cache

To explore the submission in Lean without compiling it, download the compiled files:

```bash
lake exe cache get
lake build --no-build
```

The second command should end with `All targets up-to-date`. The download needs about 105 GB of
free disk.

[CACHE.md](verification/CACHE.md) says where the compiled files come from, what the download
checks, and what it does not show.

## Building from source

If you want to build the submission yourself, run these commands in a fresh clone. Compiling the
submission runs its code, so you may want to do it in a VM or your own sandbox.

```bash
export LEAN_ABORT_ON_PANIC=1        # as Comparator does
export LAKE_ARTIFACT_CACHE=false    # in case cache-env.sh was sourced
MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4 lake exe mathlib/cache get
lake build Main
```

The `mathlib/cache` command fetches Mathlib's compiled files and nothing of the submission's.
Don't use `lake exe cache get` here, because that also downloads the prebuilt copy of the
submission. The build takes hours on a large machine and can write around 1 TB of temporary
files.

A successful build is not a Comparator verdict. For the full Comparator check, follow
[CHECKING.md](verification/CHECKING.md) from the start. It covers the sandbox, building,
exporting and checking the submission.

[RESULTS.md](verification/RESULTS.md) records who has built and checked the frozen submission,
and what they found.

## What is frozen

The source, the Lean version (v4.33.1) and the dependency versions are the ones in the archive
that Alpöge published on alpo.ge. The first commit, tagged `as-published`, is that archive's
`lean/` directory with nothing changed.

A few additions for the Comparator check and the build cache are frozen as well:
`src/Challenge.lean`, `comparator.json`, `export-targets.txt` and two marked blocks in
`lakefile.toml`.

Every frozen file is identical to its copy in
[leanprover-community/riemann-hypothesis at commit `ab0b7522`](https://github.com/leanprover-community/riemann-hypothesis/tree/ab0b7522a5ccc9b8530edf475af5088f8f6464aa).
That is the last commit on that repository's `alpoge` branch before anyone edited the published
source.

Two scripts check the frozen files:

```bash
scripts/check-frozen.sh    # compare with the pinned Git objects; requires full Git history
scripts/check-archive.sh   # download the 239 MB source archive and compare every file
```

The archive check downloads the archive's 14 parts from the
[Wayback Machine's captures of alpo.ge](https://web.archive.org/web/*/alpo.ge/lean.tar.gz.part*),
so its result does not depend on what alpo.ge serves later. If the Wayback Machine does not
supply the archive, the check falls back to alpo.ge.

CI checks source preservation and builds and exports `Challenge`.

## License

The submission belongs to its author, who published it without a license. This repository
mirrors it unmodified, for verification only.

Most of the files added around the submission come from the `alpoge` branch of
leanprover-community/riemann-hypothesis. The rest were written for this repository. Nothing here
is copied from the rewriting on that repository's `main` branch, which is under Apache 2.0.
