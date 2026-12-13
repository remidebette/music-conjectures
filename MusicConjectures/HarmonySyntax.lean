module

public import Mathlib.Computability.MyhillNerode
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring

/-!
# Applied dominants make harmonic syntax more than finite-state

**In music.** A generative grammar of harmony (Rohrmeier) derives a chord sequence from its final
tonic by two kinds of steps, each putting a dependent chord *before* its head: *prolongation*
`X → X X` (a chord repeated or extended) and *preparation* `X → V/X X` (a chord preceded by its
own dominant, a fifth above; applied to itself, `V/V/X`, and so on). Take only these two rules,
with chords named by their roots on a note clock. A chain of rising fifths `C G D A …` leaves each
chord unresolved: each one waits for a later chord a fifth below it to resolve to. The grammar
accepts the rising chain followed by the falling chain back down (`C G D A D G C`), but refuses
it when the falling chain is shorter than the rising one, however many times the rising chain has
gone round the circle of fifths. A finite automaton cannot count those turns, so **the chord
sequences this grammar generates form a language that is not regular**: no Markov table of any
finite order, and no finite automaton, accepts exactly them.

This makes precise, for this fragment, Rohrmeier's argument that harmony needs the memory of a
context-free grammar ("closure in the original key", 2011, p. 49), which he gives in words.

## Statement

On `ZMod n`, a step `g` (the fifth: `7` on 12 notes) with `g ≠ 0` and `2 • g ≠ 0`.
`Gen g r w`: the chord string `w` derives from the chord `r` by the rules `X → X X`,
`X → (X + g) X` and `X → X` (a chord is its own surface). `language g r` the strings derived from
`r`. `not_isRegular_language`: it is not regular (Mathlib's `Language.IsRegular`), by
Myhill–Nerode (`Language.IsRegular.finite_range_leftQuotient`): after the rising chain
`asc 0 (m + 1)`, the falling chain `down 0 m` completes the string, and after a longer rising
chain it does not.

The proof gives every chord of a derivation a *height*, its number of fifths above the final
chord (`Lift`): heights may rise freely from one chord to the next but fall by at most one, and the
last is `0`. A rising chain climbs one height per chord, so the falling chain after it needs as
many chords to come back down (`Lift.add_le_of_asc`, `Lift.le_add_length`).

## Sources

* M. Rohrmeier, "The syntax of jazz harmony: diatonic tonality, phrase structure, and form",
  *Music Theory and Analysis* 7(1) (2020) 1–63, §3.1: prolongation rule (1) p. 16, preparation
  rule (4) p. 17, applied dominant rule (9) p. 18; abstract context-free grammars p. 16.
* M. Rohrmeier, "Towards a generative syntax of tonal harmony", *J. Math. Music* 5(1) (2011)
  35–53: the argument that Markov models lack the memory harmony needs, pp. 49–50.
* The statement for this fragment, on every note clock, and its proof are ours; we did not find
  a proof of non-regularity in these sources.
-/

@[expose] public section

namespace HarmonySyntax

variable {n : ℕ} (g : ZMod n)

/-- Derivations of the grammar with prolongation `X → X X` and preparation `X → (X + g) X`:
`Gen g r w` says the chord string `w` derives from the chord `r` (a derivation tree with head
`r`; every dependent precedes its head). -/
inductive Gen : ZMod n → List (ZMod n) → Prop
  | single (r : ZMod n) : Gen r [r]
  | prolong {r : ZMod n} {u v : List (ZMod n)} : Gen r u → Gen r v → Gen r (u ++ v)
  | prepare {r : ZMod n} {u v : List (ZMod n)} : Gen (r + g) u → Gen r v → Gen r (u ++ v)

/-- The chord strings derived from `r`. -/
def language (r : ZMod n) : Language (ZMod n) := {w | Gen g r w}

/-- Heights above `r`: each chord `x` of `w` gets `a : ℕ` with `x - r = a • g`; from one chord
to the next the height falls by at most one; `a` is the first height and `e` the last. -/
inductive Lift (r : ZMod n) : List (ZMod n) → ℕ → ℕ → Prop
  | single {x : ZMod n} {a : ℕ} : x - r = a • g → Lift r [x] a a
  | cons {x : ZMod n} {w : List (ZMod n)} {a b e : ℕ} :
      x - r = a • g → Lift r w b e → a ≤ b + 1 → Lift r (x :: w) a e

variable {g}

theorem Lift.ne_nil {r : ZMod n} {w : List (ZMod n)} {a e : ℕ} (h : Lift g r w a e) : w ≠ [] := by
  cases h <;> simp

theorem Lift.head {r x : ZMod n} {w : List (ZMod n)} {a e : ℕ} (h : Lift g r (x :: w) a e) :
    x - r = a • g := by
  cases h <;> assumption

theorem Lift.append {r : ZMod n} {u v : List (ZMod n)} {a e b f : ℕ} (hu : Lift g r u a e)
    (hv : Lift g r v b f) (h : e ≤ b + 1) : Lift g r (u ++ v) a f := by
  induction hu with
  | single hx => exact .cons hx hv h
  | cons hx _ hab ih => exact .cons hx (ih h) hab

theorem Lift.shift {r : ZMod n} {u : List (ZMod n)} {a e : ℕ} (h : Lift g (r + g) u a e) :
    Lift g r u (a + 1) (e + 1) := by
  induction h with
  | single hx => exact .single (by rw [succ_nsmul, ← hx]; ring)
  | cons hx _ hab ih => exact .cons (by rw [succ_nsmul, ← hx]; ring) ih (by omega)

/-- Every derivation has heights, ending at `0`. -/
theorem Gen.exists_lift {r : ZMod n} {w : List (ZMod n)} (h : Gen g r w) : ∃ a, Lift g r w a 0 := by
  induction h with
  | single r => exact ⟨0, .single (by simp)⟩
  | prolong _ _ ihu ihv =>
    obtain ⟨a, ha⟩ := ihu; obtain ⟨b, hb⟩ := ihv
    exact ⟨a, ha.append hb (by omega)⟩
  | prepare _ _ ihu ihv =>
    obtain ⟨a, ha⟩ := ihu; obtain ⟨b, hb⟩ := ihv
    exact ⟨a + 1, ha.shift.append hb (by omega)⟩

theorem Lift.split {r : ZMod n} {u v : List (ZMod n)} {a f : ℕ} (hu : u ≠ []) (hv : v ≠ [])
    (h : Lift g r (u ++ v) a f) : ∃ e b, Lift g r u a e ∧ Lift g r v b f ∧ e ≤ b + 1 := by
  induction u generalizing a with
  | nil => exact absurd rfl hu
  | cons x u ih =>
    rw [List.cons_append] at h
    generalize hw0 : u ++ v = w at h
    cases h with
    | single hx => simp at hw0; exact absurd hw0.2 hv
    | @cons _ _ _ b _ hx hw hab =>
      subst hw0
      by_cases hu' : u = []
      · subst hu'
        exact ⟨a, b, .single hx, hw, hab⟩
      · obtain ⟨e, c, h1, h2, h3⟩ := ih hu' hw
        exact ⟨e, c, .cons hx h1 hab, h2, h3⟩

/-- Heights fall by at most one per chord. -/
theorem Lift.le_add_length {r : ZMod n} {w : List (ZMod n)} {a e : ℕ} (h : Lift g r w a e) :
    a + 1 ≤ e + w.length := by
  induction h with
  | single _ => simp
  | cons _ _ hab ih => simp only [List.length_cons]; omega

/-- The rising chain `s, s + g, …, s + m • g`. -/
def asc (g : ZMod n) (s : ZMod n) : ℕ → List (ZMod n)
  | 0 => []
  | m + 1 => s :: asc g (s + g) m

/-- The falling chain back to `s` after `asc g s (m + 1)`: `s + (m - 1) • g, …, s + g, s`. -/
def down (g : ZMod n) (s : ZMod n) : ℕ → List (ZMod n)
  | 0 => []
  | m + 1 => down g (s + g) m ++ [s]

theorem length_down (s : ZMod n) (m : ℕ) : (down g s m).length = m := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih => simp [down, ih]

/-- Along a rising chain the heights rise by at least one per chord, when `g ≠ 0` and
`2 • g ≠ 0`. -/
theorem Lift.add_le_of_asc (hg : g ≠ 0) (hg2 : 2 • g ≠ 0) {r s : ZMod n} {m a e : ℕ}
    (h : Lift g r (asc g s (m + 1)) a e) : a + m ≤ e := by
  induction m generalizing s a with
  | zero =>
    cases h with
    | single _ => simp
    | cons _ hw _ => exact absurd rfl hw.ne_nil
  | succ m ih =>
    cases h with
    | @cons _ _ _ b _ hx hw hab =>
      have hb := ih hw
      have hx' : (s + g) - r = b • g := by
        have : asc g (s + g) (m + 1) = (s + g) :: asc g (s + g + g) m := rfl
        rw [this] at hw; exact hw.head
      have key : b • g = (a + 1) • g := by rw [← hx', succ_nsmul, ← hx]; ring
      have : a + 1 ≤ b := by
        by_contra hlt
        rcases (show b = a ∨ b + 1 = a by omega) with rfl | rfl
        · exact hg (by rw [succ_nsmul] at key; simpa using key.symm)
        · apply hg2
          have : (b + 2) • g = b • g + 2 • g := add_nsmul g b 2
          rw [show b + 1 + 1 = b + 2 by ring, this] at key
          simpa using key.symm
      omega

/-- The rising chain followed by the falling chain back is derived: `C G D A D G C`. -/
theorem gen_asc_append_down (s : ZMod n) (m : ℕ) : Gen g s (asc g s (m + 1) ++ down g s m) := by
  induction m generalizing s with
  | zero => exact .single s
  | succ m ih =>
    have e : asc g s (m + 1 + 1) ++ down g s (m + 1) =
        [s] ++ ((asc g (s + g) (m + 1) ++ down g (s + g) m) ++ [s]) := by
      simp [asc, down]
    rw [e]
    exact .prolong (.single s) (.prepare (ih (s + g)) (.single s))

/-- A rising chain longer than the falling chain after it is not derived. -/
theorem not_gen_asc_append_down (hg : g ≠ 0) (hg2 : 2 • g ≠ 0) {m m' : ℕ} (hm : m < m') :
    ¬ Gen g 0 (asc g 0 (m' + 1) ++ down g 0 m) := by
  intro h
  obtain ⟨a, ha⟩ := h.exists_lift
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · simp only [down, List.append_nil] at ha
    have := ha.add_le_of_asc hg hg2
    omega
  · have hdn : down g 0 m ≠ [] := by
      intro e; have := length_down (g := g) 0 m; rw [e] at this; simp at this; omega
    obtain ⟨e, b, h1, h2, h3⟩ := ha.split (by simp [asc]) hdn
    have := h1.add_le_of_asc hg hg2
    have := h2.le_add_length
    rw [length_down] at this
    omega

/-- **Prolongation and applied dominants give a language that is not regular**, on every note
clock, for every step `g` with `g ≠ 0` and `2 • g ≠ 0`. -/
theorem not_isRegular_language (hg : g ≠ 0) (hg2 : 2 • g ≠ 0) : ¬ (language g 0).IsRegular := by
  intro hreg
  have hfin := hreg.finite_range_leftQuotient
  have hinj : Function.Injective fun k : ℕ => (language g 0).leftQuotient (asc g 0 (k + 1)) := by
    intro k k' hk
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have hmem : down g 0 k ∈ (language g 0).leftQuotient (asc g 0 (k + 1)) :=
        gen_asc_append_down 0 k
      simp only at hk
      rw [hk] at hmem
      exact not_gen_asc_append_down hg hg2 hlt hmem
    · have hmem : down g 0 k' ∈ (language g 0).leftQuotient (asc g 0 (k' + 1)) :=
        gen_asc_append_down 0 k'
      simp only at hk
      rw [← hk] at hmem
      exact not_gen_asc_append_down hg hg2 hlt hmem
  exact Set.infinite_range_of_injective hinj
    (hfin.subset (by rintro _ ⟨k, rfl⟩; exact ⟨_, rfl⟩))

/-- **On 12 notes, with the fifth `7`**: chords named by their roots, the grammar with
prolongation and applied dominants (`V/X` a fifth above `X`) generates a language that no finite
automaton accepts. -/
theorem not_isRegular_twelve : ¬ (language (7 : ZMod 12) 0).IsRegular :=
  not_isRegular_language (by decide) (by decide)

end HarmonySyntax
