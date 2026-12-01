# Verification notes

These notes hold the facts and reasons that [CHECKING.md](CHECKING.md) and
[RESULTS.md](RESULTS.md) rely on.

## Source

| Item | Value |
|---|---|
| Announcement | <https://alpo.ge/remark.pdf> |
| Announcement sha256 | `3fc97784b71ddd44ff8aa0a177e99622a1c61b13cfa843a0989ee4a7a0cfeb8d` |
| Archive parts | `https://alpo.ge/lean.tar.gz.part01` to `part14`, downloaded 2026-11-20 |
| Size once joined | 239,275,554 bytes |
| sha256 once joined | `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc` |
| Contents | 175,187 `.lean` files, 17,374,215 lines, 1,030,531,854 bytes |

Join the parts with `cat lean.tar.gz.part{01..14} > lean.tar.gz`, then check the sha256 of the
joined file. A successful download is not enough. alpo.ge answers every address with a success
code, and a `part15`, which does not exist, returns the site's home page.

## Building

If you plan to rerun the check, these are the times and machine sizes that two people have
reported. Compiling leaves the proof in files that only Lean can read. A second step,
`lean4export`, writes it out as one file that the independent checkers can read, the solution
export.

| Step | Reported by | Time | Machine |
|---|---|---|---|
| Compiling the source (`lake build Main`) | Jack McCarthy | 8 h 17 min | 48 cores, 503 GB of RAM |
| Writing the solution export (`lean4export`) | Andrew Sutherland | about 1 h 20 min | one thread, 163 GB of memory at peak |

Lake, Lean's build tool, writes one `.setup.json` file per source file. They average about
6 MB, which adds up to about 1 TB. Lake needs each file only while it compiles that source
file, and deleting it afterwards does not make Lake rebuild anything. This loop deletes the
finished ones every two minutes. Run it in the project folder while the build runs:

```bash
while sleep 120; do
  find .lake/build/ir -name '*.setup.json' | while IFS= read -r f; do
    t=".lake/build/lib/lean/${f#.lake/build/ir/}"
    if [ "${t%.setup.json}.trace" -nt "$f" ]; then
      rm -f "$f"
    fi
  done
done
```

## Sandbox

A Lean project can contain programs that run while it compiles, so compiling the submission
runs the submission's own code. That code could try to interfere with the check. The build
therefore runs in a sandbox: a container with no network, cut off from the rest of the machine.
Afterwards, every file in the build folder counts as untrusted, because that code could have
written it.

Three choices follow:

- **The export runs in the sandbox too.** It reads files from the build folder. The exporter
  loads the compiled files straight into memory, and `lake env` reads the project's
  configuration.
- **The challenge export is made elsewhere.** It comes from a second, clean copy of the
  repository, which the build never touches. So even a build that altered Mathlib's compiled
  files in its own folder could not change what the theorem statements mean.
- **Comparator compiles nothing from the project.** It works from the two export files and
  treats the solution export as untrusted. It runs the checkers in a sandbox of its own, with
  no network. The Lean 4.36.0 that it runs on is out of the build's reach.

## Checkers

The checkers that [CHECKING.md](CHECKING.md) requires amount to two independent designs. One is
Lean's kernel, run both normally and as a hardened build (Lean paranoid). The other is nanoda.

`lake comparator --paranoid` adds con-leche, con-ron and lean4lean. The copies that come with
Lean 4.36.0 fail on this project for reasons unrelated to the proof, and Comparator counts any
failed checker as a rejection.

- **con-leche and con-ron** do not support one kind of inductive type that the proof uses. They
  stop with `in-process model of …PrincipalizationCertificate: reflexive member`. Built from
  `master`, both accept the full export.
- **lean4lean** cannot read an export made by Lean 4.33.1. It stops with
  `unknown constant 'Decidable.intro'`. Built from commit `67f63b0c` with Lean 4.33.1, it checks the
  compiled files instead: `lake env lean4lean --fresh Main`.

## Comparing builds

To check that your build matches someone else's, compare the sha256 of the solution exports.
Andrew Sutherland's, made with the targets in `export-targets.txt`, is 61,570,595,788 bytes
with sha256 `5ea74b912147c5c93cc2b6d70cc727cf908df2f62ac6a20480a3fa02f6be244e`.

Do not compare the compiled files (`.olean`). Lean and Lake 4.33.1 write the build folder's
path into the compiled file of every source file that produces a linter message. The submission
does not cause this, and the export does not contain the path. patunz reported it in
[issue #6](https://github.com/leanprover-community/riemann-hypothesis/issues/6).
[ishaan2006's build](https://github.com/ishaan2006/rh-lean-reproduction/tree/ea1d0a9901f07063f83c13bddb1fd7e1893089a7/results),
made in another folder, differs from Andrew Sutherland's in 98,219 compiled files and has the
same export sha256.

## Limits

- **A build alone is limited evidence.** It is a pass by Lean 4.33.1 only, and that version has
  two known runtime bugs, fixed in Lean 4.34.1 (#15241 and #15289). The release notes say that
  deliberately constructed input could potentially turn them into a proof of `False` in the
  official kernel, and that checkers not built on Lean's runtime are unaffected. That is why
  Lean 4.36.0 and nanoda do the judging.
- **Lean 4.36.0 predates one kernel fix:**
  [#16489](https://github.com/leanprover/lean4/issues/16489), a bug in how the kernel checks
  inductive types.
- **Comparator cannot detect a modified Mathlib,** because it checks the challenge and the
  solution against the same one. Here Mathlib is pinned to its official `v4.33.1` tag, and
  GitHub's CI reproduces the challenge export.
- **Lean 4.33.1 writes the exports and Lean 4.36.0 reads them.** Lean's help text lists this as
  an intended use, and both versions use export format 3.1.0, but it is not the common path.
- **The rest is trusted as given:** the checkers, the exporter, the sandboxes, Mathlib's
  definitions and Mathlib's official build cache.
