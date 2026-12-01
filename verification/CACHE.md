# The cache of compiled files

Compiling this source takes hours on a large machine. The cache is a copy of the compiled files
from builds that other people have already run. `lake exe cache get` downloads it, so that you
can open the proof in Lean without compiling it.

The cache is a shortcut, not a check of the proof. See
[What it does not show](#what-it-does-not-show).

## Using it

You need Lean's installer `elan`, `git`, `curl` 7.71 or newer, Python 3.11 or newer as
`python3`, and about 105 GB of free disk.

```bash
lake exe cache get
lake build --no-build
```

1. The first command downloads Mathlib's compiled files from Mathlib's own server. It then
   downloads this project's, as 175,187 archives of 4.94 GB in total. An archive is one packed
   file that holds the compiled output of one source file. Last, the command unpacks the
   archives into `.lake/build`.
2. The second command asks Lake, Lean's build tool, whether anything still needs compiling. It
   should end with `All targets up-to-date`.

If the download is interrupted, run `lake exe cache get` again. It keeps the archives that
arrived intact and downloads the rest.

## Where the files come from

Kim Morrison put the cache together on 2026-11-21, in
[leanprover-community/riemann-hypothesis#7](https://github.com/leanprover-community/riemann-hypothesis/pull/7).
It combines two published builds of the unmodified source:

- Lean's compiled files (`.olean` and `.ilean`) are from
  [Jack McCarthy's build](https://huggingface.co/datasets/JackMcCarthy/riemann-hypothesis-build/tree/9036e64326acf4acfae159b96664e9708445c1d1).
- The generated C files are from a second build, published as
  [Lake build extras](https://huggingface.co/datasets/JackMcCarthy/riemann-hypothesis-build/tree/d4a057ad21e2f699743f0ed061fa2be73edfd68b/lake-extras).
  Each was checked against the first build before use.

[That repository's cache notes](https://github.com/leanprover-community/riemann-hypothesis/blob/f28a764e76a18f68680446bf09682c24d1a8b5c4/verification/CACHE.md)
describe how the two builds were combined and repacked. The tools that did it are in its
[`scripts/`](https://github.com/leanprover-community/riemann-hypothesis/tree/f28a764e76a18f68680446bf09682c24d1a8b5c4/scripts)
folder at the same commit.

The files are served from TauCeti's shared storage, at `https://rh-cache.taucetiproject.org`.
This repository keeps no other copy. If that address stops answering, the only sources left
are the two published builds above and a fresh build of the source.

## What the download checks

`lake exe cache get` keeps a downloaded file only if it is exactly the file this repository
expects. It tells by the file's sha256 checksum, a fingerprint computed from the file's
contents. The repository stores the checksum of one downloaded file, the list of archives, at
the top of [`scripts/restore-cache.py`](../scripts/restore-cache.py). The list in turn gives
the checksum of every archive.

The command makes three checks. The first two run again just before unpacking.

1. **The list of archives.** The command first downloads `modules.jsonl.gz`. This list names
   the archive for each of the 175,187 source files and gives the checksum each archive should
   have. The command refuses a list whose own checksum differs from the one stored in the
   script.
2. **Each archive.** An archive lands in a temporary folder first. If its checksum equals the
   one in the list, it moves into the folder `.lake/cache`. If not, the command deletes it and
   tries again in the next round. Archives that an earlier run left in `.lake/cache` get the
   same check. There are at most three rounds. If an archive is still missing after the third,
   the command stops with `Download stopped` and unpacks nothing.
3. **Your checkout.** The command compares `src/`, `lean-toolchain`, `lakefile.toml` and
   `lake-manifest.json` with the recorded versions. A difference, a local edit or an extra file
   under `src/` makes it stop with `Bulk restore stopped`, again before it unpacks anything.

What you download is always the same set of files. The list is fixed by its checksum. Lake
looks the archives up under one fixed commit of leanprover-community/riemann-hypothesis, named
in [`scripts/lake-cache-get.sh`](../scripts/lake-cache-get.sh). Later builds in that repository
cannot change what you download.

## What it does not show

The checks show that you received the files this repository recorded. They do not show that
those files were compiled faithfully from the source, or that the proof is correct. Trusting
the cache means trusting the two builds above and the way they were combined. To check the
proof independently, compile the source yourself and follow [CHECKING.md](CHECKING.md).

## Where the scripts came from

Kim Morrison wrote the download scripts in `scripts/` for
leanprover-community/riemann-hypothesis. That repository has since removed the part of the
scripts that handles Lean 4.33.1
([#637](https://github.com/leanprover-community/riemann-hypothesis/pull/637)), so the scripts
are maintained here. One script, `scripts/fetch-pinned-artifacts.py`, was written for this
repository.
[An earlier version of this page](https://github.com/homeowmorphism/riemann-hypothesis-original/blob/3091d9fb6eab9943787c5d19d0b7848bf364eac2/verification/CACHE.md#where-the-client-came-from)
records the commit each script came from and what was changed.
