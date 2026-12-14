module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Finset.SDiff

/-!
# Which two-symbol expansions of a functional region are allowed

D. Flieder, *Mathematical principles of a generalized tonal practice*, arXiv:2609.22975, §6.4
(p. 85), generalises the region rules of M. Rohrmeier, *Towards a generative syntax of tonal
harmony*, Journal of Mathematics and Music 5 (2011), 35–53, doi:10.1080/17459737.2011.573676,
rules (4)–(7), p. 40. A region of function `α` (`TR`, `DR`, `SR` for tonic, dominant,
subdominant) may be rewritten as two symbols, each a region or a core function (`T`, `D`, `S`).

The source describes the allowed pairs in words: two regions, one of them the parent; or a region
and a core function, where the region is the parent or the function is the parent's. Its formula
(42) then lists `{αR} × R`, `R × {αR}`, `{αR} × F`, `F × {α}`, `{αR} × {αR}`, and the fourth
term pairs a core function with `α` where the words ask for a region with `α`.

* `rule4_notMem_printed`, `rule5_notMem_printed` : as printed, the formula leaves out Rohrmeier's
  rules (4) `TR → DR T` and (5) `DR → SR D`, which the source quotes and uses in its Figure 18.
* `rohrmeier_mem_repaired` : with `R × {α}` in place of `F × {α}` the four rules (4)–(7) are
  allowed.
* `printed_sdiff_repaired` : the only printed pairs lost by the repair are a core function
  followed by `α`, such as `TR → D T`.
-/

@[expose] public section

namespace FunctionalExpansion

/-- The three core functions: tonic, subdominant, dominant. -/
inductive Core | t | s | d
  deriving DecidableEq

/-- A right-side symbol: the region of a function, or the function itself. -/
inductive Sym
  | region (α : Core)
  | core (α : Core)
  deriving DecidableEq

open Finset

/-- All regions. -/
def regions : Finset Sym := {.region .t, .region .s, .region .d}

/-- All core functions. -/
def cores : Finset Sym := {.core .t, .core .s, .core .d}

/-- The allowed pairs for the region of `α`, as formula (42) prints them. -/
def printed (α : Core) : Finset (Sym × Sym) :=
  ({Sym.region α} ×ˢ regions) ∪ (regions ×ˢ {Sym.region α}) ∪ ({Sym.region α} ×ˢ cores) ∪
    (cores ×ˢ {Sym.core α}) ∪ ({Sym.region α} ×ˢ {Sym.region α})

/-- The allowed pairs with the fourth term read as the words say: any region, then `α`. -/
def repaired (α : Core) : Finset (Sym × Sym) :=
  ({Sym.region α} ×ˢ regions) ∪ (regions ×ˢ {Sym.region α}) ∪ ({Sym.region α} ×ˢ cores) ∪
    (regions ×ˢ {Sym.core α}) ∪ ({Sym.region α} ×ˢ {Sym.region α})

/-- Rohrmeier's rule (4), `TR → DR T`, is not among the printed pairs. -/
theorem rule4_notMem_printed : (Sym.region .d, Sym.core .t) ∉ printed .t := by decide

/-- Rohrmeier's rule (5), `DR → SR D`, is not among the printed pairs. -/
theorem rule5_notMem_printed : (Sym.region .s, Sym.core .d) ∉ printed .d := by decide

/-- Rules (4) `TR → DR T`, (5) `DR → SR D`, (6) `TR → TR DR` and (7) `XR → XR XR` are allowed
after the repair. -/
theorem rohrmeier_mem_repaired :
    (Sym.region .d, Sym.core .t) ∈ repaired .t ∧ (Sym.region .s, Sym.core .d) ∈ repaired .d ∧
      (Sym.region .t, Sym.region .d) ∈ repaired .t ∧
        ∀ α, (Sym.region α, Sym.region α) ∈ repaired α :=
  ⟨by decide, by decide, by decide, fun α => by cases α <;> decide⟩

/-- What the repair removes: exactly the pairs "a core function, then `α`". -/
theorem printed_sdiff_repaired (α : Core) : printed α \ repaired α = cores ×ˢ {Sym.core α} := by
  cases α <;> decide

end FunctionalExpansion
