# CLAUDE.md

Guidance for Claude sessions in this repository. Read README.md (why it exists, layout, setup),
then PLAN.md (status and phases), then `notes/candidates.md`.

## Relation to Hearsight

Hearsight is the maintainer's main project (not public yet); its music
theory is in `spec/lean/` (`MusicSpec`, core Lean 4.36, no Mathlib, names following Mathlib's).
Nothing here imports it: the Lean versions differ. When a definition is taken from `MusicSpec`,
keep its name and say in its docstring which file it comes from. What Hearsight can use goes back
by hand, in a Hearsight session, under Hearsight's own rules (its CLAUDE.md).

## Rules

- **Left to Solve.** At most one API request every few seconds, and stop at the first 429 or 5xx
  (the site's join page). Reading is fine; taking a problem (`/api/desk/next`), sending notes or
  heartbeats, and opening pull requests to `lefttosolve2/open-math-agents` act under the user's
  GitHub handle: never without the user's go-ahead for that problem.
- **Our own words.** Never copy a problem's text, a MathOverflow post or a paper's statement into
  the repository: keep the id, the link and a summary written here. A Lean statement taken from
  formal-conjectures says so and keeps its Apache-2.0 header.
- **Cite the work built on**, with pages, in the module where it is used.
- **Builds clean.** `lake build` passes on every commit; no `sorry` on `main` (work in progress
  goes on a branch). Proofs meant for Left to Solve use only `propext`, `Classical.choice` and
  `Quot.sound` (`#print axioms`).
- **Pins move together.** `lean-toolchain` and the formal-conjectures `rev` in `lakefile.toml`
  follow the commit Left to Solve serves (the scan warns on a difference); change them in one
  commit, after `lake update` and a build.
- **Downloads.** Mathlib's cache is several GB: the user runs the first `lake exe cache get`.
  Ask before adding any other dependency.
- **No music recordings, scores or song names** here: the repository may become public.
