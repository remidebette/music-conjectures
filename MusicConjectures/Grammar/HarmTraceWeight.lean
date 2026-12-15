module

public import MusicConjectures.Grammar.HarmTrace
public import MusicConjectures.Grammar.RohrmeierWeight

/-!
# Costs for HarmTrace's grammar

`HarmTrace.lean` states HarmTrace's 25 specifications as a context-free grammar and leaves out
what chooses among its trees. This module gives each rule of that grammar the specification it
comes from (`Spec`, `specOf`), costs by specification (`specCost`), and the certificate that the
tree `bestCertified` returns is the cheapest tree of the grammar for a chord sequence
(`cheapestHarmTrace`).

**In music.** HarmTrace keeps its analyses few by preferring some specifications to others: a
chord is read as a secondary dominant (Spec. 16) or as the minor chord before a dominant
(Spec. 17) only where it cannot be read as a degree of the key by Specs. 4–11 (tech report, pp. 6
and 9). As costs, that preference is `preferCost`: one for each use of Spec. 16 or 17, nothing
for the rest, so the cheapest tree uses them as seldom as the chords allow. The other costs here
are those of `RohrmeierWeight.lean`, applied unchanged: the uniform grammar (`uniformCost`) and
costs fitted from trees (`fitCosts`).

* `specOf` gives each rule of `HarmTrace.rhs` its specification, and never the catch-all `other`
  (`specOf_ne_other`, on every note clock).

## Left out

* The order of the specifications as a tie-break among trees of equal cost (p. 9): a cost is a
  sum over the rules of a tree, an order of alternatives is not.
* The bound on Specs. 16–20 in a row and the parser's error correction, as in `HarmTrace.lean`.

## Sources

* W. B. de Haas, J. P. Magalhães, F. Wiering, R. C. Veltkamp, "HarmTrace: automatic functional
  harmonic analysis", technical report UU-CS-2011-023, Utrecht University (2011): §3.1, Specs.
  1–25, pp. 7–10; the preferences pp. 6 and 9.
* M. Harasim, M. Rohrmeier, T. J. O'Donnell, "A generalized parsing framework for generative
  models of harmonic syntax", ISMIR 2018, §3.1 and §6.2, pp. 153–154 and 157: the uniform grammar
  and the fit, made for another grammar and applied here.
* The costs for HarmTrace's grammar and the proofs are ours.
-/

@[expose] public section

namespace HarmTraceWeight

open HarmTrace GrammarTree RohrmeierWeight
open ProgressionClock (iv Chord)

variable {n : ℕ} (g : ZMod n)

/-- A symbol or chord of HarmTrace's grammar, as it stands in a right side. -/
abbrev GSym (n : ℕ) := Symbol (Chord n) (Sym n)

/-- HarmTrace's specifications (tech report §3.1, pp. 7–10), by their numbers. The names are
ours. -/
inductive Spec
  | piece            -- (1) `Piece → Func⁺`
  | func             -- (2) `Func → Ton | Dom`
  | subPrep          -- (3) `Dom → Sub Dom`
  | tonic            -- (4), (5) `Ton → I`
  | plagal           -- (4), (5) `Ton → I IV I`
  | tonicThird       -- (4), (5) `Ton → IIIm`, `♭III`
  | dominant         -- (6) `Dom → V⁷ | V`
  | dominantSeventh  -- (7), (8) `Dom → VIIm | VII⁰`, `♭VII`
  | subTwo           -- (9) `Sub → IIm`
  | subFour          -- (10), (11) `Sub → IV`
  | subThirdFour     -- (10), (11) `Sub → IIIm IV`, `♭III IV`
  | surface          -- (12)–(15) a degree written as a chord
  | repetition       -- (12)–(15) chords of the same degree in a row
  | secondaryDominant -- (16) `X → V/X⁷ X`
  | twoFive          -- (17) `X⁷ → V/Xm X⁷`
  | fifths           -- (18), (19) chains of fifths
  | tritone          -- (20) `X⁷ → ♭V/X⁷`
  | dimThird         -- (21) `X⁰ → ♭III/X⁰`
  | dimSub           -- (22) `X⁷ → ♭II/X⁰`
  | borrow           -- (23), (24) `Func` from the parallel key
  | neapolitan       -- (25) `Sub → ♭II`
  | other
  deriving DecidableEq, Repr

/-- All the specifications. -/
def allSpecs : List Spec :=
  [.piece, .func, .subPrep, .tonic, .plagal, .tonicThird, .dominant, .dominantSeventh, .subTwo,
    .subFour, .subThirdFour, .surface, .repetition, .secondaryDominant, .twoFive, .fifths,
    .tritone, .dimThird, .dimSub, .borrow, .neapolitan, .other]

/-- **The specification of a rule**, read off its left and right sides. -/
def specOf (X : Sym n) (o : List (GSym n)) : Spec :=
  match X, o with
  | .cat .piece _ _, [_] => .piece
  | .cat .piece _ _, [_, _] => .piece
  | .cat .func _ _, [.nonterminal (.cat .func _ _)] => .borrow
  | .cat .func _ _, [_] => .func
  | .cat .ton _ _, [_, _, _] => .plagal
  | .cat .ton k _, [.nonterminal (.deg _ r _)] => if r = k then .tonic else .tonicThird
  | .cat .dom _ _, [_, _] => .subPrep
  | .cat .dom k _, [.nonterminal (.deg _ r _)] =>
    if r = k + iv g 1 then .dominant else .dominantSeventh
  | .cat .sub _ _, [_, _] => .subThirdFour
  | .cat .sub k _, [.nonterminal (.deg _ r _)] =>
    if r = k + iv g 2 then .subTwo else if r = k + iv g (-1) then .subFour else .neapolitan
  | .deg _ _ c, [.nonterminal (.deg _ _ c'), .nonterminal _] =>
    if c' = .dom then .secondaryDominant else if c = .dom then .twoFive else .fifths
  | .deg _ _ c, [.nonterminal (.deg _ _ c')] =>
    if c = .dim then .dimThird else if c' = .dom then .tritone else .dimSub
  | .deg _ _ _, [.terminal _] => .surface
  | .deg _ _ _, [.terminal _, .nonterminal (.rep _ _)] => .repetition
  | .rep _ _, [.terminal _] => .repetition
  | .rep _ _, [.terminal _, .nonterminal (.rep _ _)] => .repetition
  | _, _ => .other

/-- **Every rule of HarmTrace's grammar has one of its specifications**, on every note clock: none
is classified `other`. -/
theorem specOf_ne_other (X : Sym n) (o : List (GSym n)) (h : o ∈ rhs g X) :
    specOf g X o ≠ .other := by
  cases X with
  | cat X k m =>
    cases X <;> cases m <;> simp [rhs, HarmTrace.C, HarmTrace.D] at h <;>
      (casesm* _ ∨ _) <;> subst_vars <;> simp only [specOf] <;> (try split_ifs) <;>
      simp
  | deg m r c =>
    simp only [rhs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_filter] at h
    rcases h with (((h | h) | h) | h) | ⟨q, -, h | h⟩
    · subst h; simp [specOf]
    · split_ifs at h with hc
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h <;> subst h <;> simp [specOf, hc]
      · simp at h
    · split_ifs at h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        subst h; simp only [specOf]; split_ifs <;> simp
      · simp at h
    · split_ifs at h with hc
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        subst h; simp [specOf, hc]
      · simp at h
    · subst h; simp [specOf]
    · subst h; simp [specOf]
  | rep r c =>
    simp only [rhs, List.mem_flatMap, List.mem_filter, List.mem_cons, List.not_mem_nil,
      or_false] at h
    obtain ⟨q, -, h | h⟩ := h <;> subst h <;> simp [specOf]

/-- **The uniform grammar**: a rule of `X` costs `log₂` of the number of right sides of `X`. -/
def uniformCost (X : Sym n) (o : List (GSym n)) : ℕ := uniformOf (rhs g) X o

/-- **Costs by specification**, the same in every key. -/
def specCost (w : Spec → ℕ) (X : Sym n) (o : List (GSym n)) : ℕ := w (specOf g X o)

/-- **HarmTrace's preference as a cost** (pp. 6, 9): one for each secondary dominant (16) or
minor chord before a dominant (17), nothing for the rest. -/
def prefer : Spec → ℕ
  | .secondaryDominant | .twoFive => 1
  | _ => 0

/-- The cost of a rule under HarmTrace's preference. -/
def preferCost (X : Sym n) (o : List (GSym n)) : ℕ := specCost g prefer X o

/-- The specifications of the steps of a tree, with repeats. -/
def specs (t : HarmTrace.PTree n) : List Spec := stepLabels (specOf g) t

/-- How often a tree uses each specification. -/
def specCounts (t : HarmTrace.PTree n) : List (Spec × ℕ) := labelCounts allSpecs (specOf g) t

/-- Costs by specification estimated from trees (Laplace's rule, all symbols together), in
thousandths of a bit. -/
def fitCosts (ts : List (HarmTrace.PTree n)) (s : Spec) : ℕ :=
  fitLabelCosts allSpecs (specOf g) ts s

/-- **The cheapest reading in HarmTrace's grammar, certified**: for any costs, a tree that
`bestCertified` returns for a chord sequence as a piece in the key of tonic `k` (minor if `m`) is
a tree of the grammar for it, and no tree of the grammar for that sequence costs less. -/
theorem cheapestHarmTrace [NeZero n] (cost : Sym n → List (GSym n) → ℕ) (k : ZMod n) (m : Bool)
    (w : List (Chord n)) {c : ℕ} {t : HarmTrace.PTree n}
    (h : bestCertified (rhs g) (index g) (syms n) cost (.cat .piece k m) w = some (c, t)) :
    (t.sym = .nonterminal (.cat .piece k m) ∧ t.yield = w ∧ t.valid (rhs g) = true ∧
        t.cost cost = c) ∧
      ∀ t' : HarmTrace.PTree n, t'.valid (rhs g) = true →
        t'.sym = .nonterminal (.cat .piece k m) → t'.yield = w → t.cost cost ≤ t'.cost cost :=
  bestCertified_optimal mem_syms h

end HarmTraceWeight
