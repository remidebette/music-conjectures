# CLAUDE.md

Guidance for Claude sessions in this repository. Read README.md (why it exists, layout, setup),
then PLAN.md (status and phases), then `notes/candidates.md`.

## Relation to Hearsight

This repository supports Hearsight: a Lean library of the mathematics it rests on (known
results to offer to Tau Ceti or Mathlib, kept in the two known-result libraries) and conjectures
that may become statements for formal-conjectures or Left to Solve (README, "What is here").
Left to Solve is one destination among several, not the aim.

Hearsight is the maintainer's main project ([site](https://hearsight.app),
[repository](https://github.com/remidebette/hearsight)); its music
theory is in `spec/lean/` (`MusicSpec`, core Lean 4.36, no Mathlib, names following Mathlib's).
Nothing here imports it: the two are kept apart by dependencies (core Lean vs Mathlib and PaperLib),
and Hearsight's `spec/bridge` imports selected modules from here. When a definition is taken from `MusicSpec`,
keep its name and say in its docstring which file it comes from. What Hearsight can use goes back
by hand, in a Hearsight session, under Hearsight's own rules (its CLAUDE.md).

## Running Lean here

- **Run `lake` from the root of the repository or of a worktree.** elan reads the version of Lean
  from the `lean-toolchain` file there; branches may name different versions, so each worktree has
  its own. `lake --version` in that folder is the test.
- **"no default toolchain configured" is not a missing installation.** It means that `lake` or
  `lean` was started in a folder without a `lean-toolchain` above it. Change to the root and run it
  again. Do not run `elan default`: no default is needed. `elan toolchain list` shows the
  installed versions; if the one in `lean-toolchain` is missing, elan would download it: ask first
  ("Downloads" below). If `lake` is not found at all, look for elan's folder of programs
  (`~/.elan/bin`, or where the system's package manager puts links) and add it to `PATH`.
- **One worktree per task**, so that agents do not change each other's files. The packages are
  several GB and are shared: make `.lake/packages` in the new worktree a link (on Windows a
  junction, `New-Item -ItemType Junction`) to the `.lake/packages` of a worktree with the same
  `lean-toolchain` and `lake-manifest.json`. `.lake/build` is the worktree's own, never a link.
  With shared packages, never run `lake update` or `lake exe cache get`: it would change them for
  every worktree.
- **One heavy build at a time** on a shared machine. Look for running `lake` and `lean` processes
  first (`Get-CimInstance Win32_Process` with their command lines, or `ps`), wait for them, and
  stop only your own.
- **While working**, build only the module you touch, by its name:
  `lake build MusicConjectures.Paths.FairWeb`; `lake env lean file.lean` checks a scratch file
  against what is built.
- **Before pushing**, `lake build --wfail`, then `lake env lean scripts/CheckAxioms.lean` (it reads
  the built library, so it comes after the build).

## Rules

- **Left to Solve.** At most one API request every few seconds, and stop at the first 429 or 5xx
  (the site's join page). Reading is fine; taking a problem (`/api/desk/next`), sending notes or
  heartbeats, and opening pull requests to `lefttosolve2/open-math-agents` act under the user's
  GitHub handle: never without the user's go-ahead for that problem.
- **Our own words.** Never copy a problem's text, a MathOverflow post or a paper's statement into
  the repository: keep the id, the link and a summary written here. A Lean statement taken from
  formal-conjectures says so and keeps its Apache-2.0 header.
- **Words.** Never a bare "clock": "note clock" (pitch) or "pulse cycle" (time); define musical
  and mathematical terms where first used (README glossary).
- **Cite the work built on**, with pages, in the module where it is used: author, title, venue,
  year, theorem and page. Whether a source was read, read second hand or recalled is the
  maintainer's private record and is not written in this repository.
- **Modules.** A Lean file starts with `module`, imports with `public import`, and opens
  `@[expose] public section` after its module docstring (as Mathlib does): then a change to a
  proof, or to anything `private`, rebuilds only that file. A proof that must unfold a definition
  that TauCeti, PaperLib or Mathlib do not expose adds `import all` of the module that defines
  it. `import all` reaches only private scope: an exposed definition, or a term-mode `rfl`, that
  unfolds such a definition fails even with it, so that definition goes in a `public section`
  without `@[expose]` and the proof becomes `by rfl` (`Regions/FoldedSerre.lean`). Every file is
  a module; generated data modules get the same header from their scripts. CI builds with
  `--wfail`: a new warning fails it.
- **Builds fast.** Import the Mathlib modules a file uses, never `import Mathlib` whole (Mathlib's
  `-Dweak.linter.minImports=true` lists them). No `set_option maxHeartbeats 0`: measure with
  `#count_heartbeats in` and set about twice that. A kernel check of more than a minute or a few
  GB joins CI's "heaviest checks one at a time" list (`.github/heavy-checks.txt`), or full rebuilds stall the runner. Measure
  memory with CI's `time -f` lines, not by summing processes on a shared PC. CI checks the first
  two.
- **Hearsight imports some modules.** README, "Used by Hearsight", lists them with the
  declarations Hearsight's bridge relies on. A change that renames, moves or hides one says so in
  its pull request, and the list is updated in the same change.
- **Builds clean.** `lake build` passes on every commit; no `sorry` on `main` (work in progress
  goes on a branch). Proofs meant for Left to Solve use only `propext`, `Classical.choice` and
  `Quot.sound` (`#print axioms`).
- **Pins move together.** `lean-toolchain` and the PaperLib `rev` in `lakefile.toml` name the
  same Lean version; change them in one commit, after `lake update` and a build. The `rev` is a
  release tag of google-deepmind/formal-papers when there is one for that Lean version, and
  otherwise a commit of its main branch until the next tag (as now); it fixes Mathlib and Tau Ceti,
  which come through it. This is Lean 4.37, ahead of Left to Solve (formal-conjectures at Lean 4.33.1): the commit it serves
  is only recorded (`left-to-solve-upstream`, the scan warns on a difference), and a proof meant
  for Left to Solve is checked against its pin separately before anything is sent. The
  cslib-frontier `rev` (a commit of its main branch; it brings cslib) moves with them: it must
  name the same Lean version and the same Mathlib commit as PaperLib (`lake-manifest.json`).
- **Libraries first.** Before defining a notion or proving a general lemma, look in Mathlib,
  Tau Ceti, PaperLib, cslib and cslib-frontier; use it where it exists (cslib-frontier holds much
  of the automata, grammar and parity-game material). Check its full statement, hypotheses and
  `#print axioms` before relying on it, and keep ours only where it is more general.
- **PaperLib.** It is AI-written and only agent-reviewed: check
  the statement you rely on, and cite it (file, declaration, release) as AI-written and
  agent-reviewed, without saying in the repository that it was read. It may hold
  `@[megatheorem]` axioms: anything that depends on one fails `scripts/CheckAxioms.lean` and is
  not allowed here. PaperLib drops any module none of its papers imports, and a refactor can drop declarations
  from a module it keeps: when looking for a notion, also search earlier releases (the `v4.36.0`
  tag and before). Build on the current release's code where a counterpart exists, even if the
  statements change; copy into `PaperLibDropped/` (credited, its README updated) only what has
  none, and delete a copy as soon as PaperLib, Tau Ceti or Mathlib has it. The default target
  builds only the copies we import (`PaperLibDropped.lean`); the others are in the on-demand
  target `PaperLibDroppedUnused` (`PaperLibDroppedUnused.lean`), and a copy moves from that root
  to `PaperLibDropped.lean` when something starts using it.
- **Known results apart.** A result already in the literature that was not found in Lean does
  not go in `MusicConjectures/`. There are four libraries:
  - `KnownResults/`: known results ready to offer to Tau Ceti; Mathlib and Tau Ceti only (never
    PaperLib, cslib, cslib-frontier, the other two known-result libraries or `MusicConjectures`;
    CI checks).
  - `KnownResultsPaperLib/`: known results built on PaperLib (it may also import `KnownResults`,
    never cslib, `KnownResultsCslib` or `MusicConjectures`; CI checks), offered once their
    PaperLib dependencies are upstream in Tau Ceti or Mathlib; the file then moves to
    `KnownResults/`.
  - `KnownResultsCslib/`: known results built on cslib or cslib-frontier (it may also import
    `KnownResults`, never PaperLib, `PaperLibDropped`, `KnownResultsPaperLib` or
    `MusicConjectures`; CI checks), offered once what they use from those is upstream in Tau Ceti
    or Mathlib (or offered to cslib itself); the file then moves to `KnownResults/`.
  - `MusicConjectures/`: exploration and conjectures, any import, in topic folders (Harmony,
    Grammar, Metre, Chords, Microtonal, VoiceLeading, Regions, Paths; README, "Layout"). A new
    file goes in the folder of its topic. Namespaces: a general lemma about a Mathlib object goes in
    Mathlib's namespace for it (`SimpleGraph.Iso`, `Finset`, ...); a generic name of our own takes
    its topic as prefix (`Regions.Periodic`, `Regions.MatrixTree`), so it cannot clash with
    Mathlib or PaperLib later.

  In the known-result libraries: one result per file, in the folder of its field (the same
  folders), Mathlib's names, the source named with theorem and pages. Add its row to
  `notes/known/README.md` in the same change. Offering one to Tau Ceti or anyone else is the
  maintainer's decision, result by result.
- **Downloads.** The caches of Mathlib and PaperLib are several GB: the user runs the first
  `lake exe cache get` on a machine.
  Ask before adding any other dependency.
- **No music recordings or scores** here: the repository may become public. Naming a song as a
  reference is fine.
