module

public import MusicConjectures.Grammar.FunctionalExpansion
public import Mathlib.Computability.ContextFreeGrammar

/-!
# Which counts of tonic, subdominant and dominant a phrase can have

Rohrmeier's 2011 grammar of tonal harmony first builds a phrase out of *functional regions*: a
tonic region `TR`, a dominant region `DR`, a subdominant region `SR`, each ending in its function
`t`, `d` or `s` (tonic, dominant, subdominant). Rules (4)–(10):

`TR → DR t | TR DR | TR TR | t`, `DR → SR d | DR DR | d`, `SR → SR SR | s`.

`regionGrammar` is this level alone, with the three functions as its surface symbols. Its phrases
can be long and nested, but how many of each function they contain is simple
(`counts_mem_language_iff`): **a phrase has at least one tonic, and it has a dominant as soon as it
has a subdominant; every such count occurs.** So the counts alone see only that a subdominant leans
on a dominant and that the phrase rests on a tonic: any numbers of tonics (at least one),
subdominants and dominants are possible under those two conditions. The orders and nestings the
grammar allows are not visible in the counts.

The Parikh image of a context-free language (the set of its count vectors) is always semilinear
(Parikh's theorem); here it is given explicitly. At this level the grammar is also finite-state
(each region is a repetition of simpler blocks); it is the later levels, the degrees with their
chains of dominants and the modulations, that are not.

The proof follows a count kept along every derivation: the functions of each kind, written or still
to be written as a region (`Inv`). `scripts/chord_counts.py` lists the phrases of up to 9
functions and checks the set.

**Sources.** M. Rohrmeier, "Towards a generative syntax of tonal harmony", *Journal of Mathematics
and Music* 5 (2011), 35–53, doi:10.1080/17459737.2011.573676, rules (4)–(10), p. 40. Parikh's
theorem: R. J. Parikh, "On context-free languages", *J. ACM* 13 (1966); J. Esparza, P. Ganty,
S. Kiefer, M. Luttenberger, "Parikh's theorem: a simple and direct automaton construction",
arXiv:1006.3825 (v3), p. 1 and Theorem 1.1, p. 3; E. Shamir, "A representation theorem for
algebraic and context-free power series in noncommuting variables", *Information and Control* 11
(1967), https://doi.org/10.1016/S0019-9958(67)90529-3, Corollary 3.4, p. 249.
-/

@[expose] public section

namespace FunctionCounts

open FunctionalExpansion (Core)

/-- The region level of Rohrmeier's 2011 grammar, rules (4)–(10): the regions are the
nonterminals (the region of `t` is `TR`), the functions the surface symbols, and a phrase is a
tonic region. -/
abbrev regionGrammar : ContextFreeGrammar Core where
  NT := Core
  initial := .t
  rules := {⟨.t, [.nonterminal .d, .terminal .t]⟩, ⟨.t, [.nonterminal .t, .nonterminal .d]⟩,
    ⟨.t, [.nonterminal .t, .nonterminal .t]⟩, ⟨.t, [.terminal .t]⟩,
    ⟨.d, [.nonterminal .s, .terminal .d]⟩, ⟨.d, [.nonterminal .d, .nonterminal .d]⟩,
    ⟨.d, [.terminal .d]⟩,
    ⟨.s, [.nonterminal .s, .nonterminal .s]⟩, ⟨.s, [.terminal .s]⟩}

/-- The function `a` in a sentential form: written, or still to be written as its region. -/
def cnt (a : Core) (u : List (Symbol Core Core)) : ℕ :=
  u.count (.terminal a) + u.count (.nonterminal a)

theorem cnt_append (a : Core) (u v : List (Symbol Core Core)) :
    cnt a (u ++ v) = cnt a u + cnt a v := by
  simp only [cnt, List.count_append]
  omega

/-- What every sentential form of a phrase keeps: a tonic, and a dominant if a subdominant. -/
def Inv (u : List (Symbol Core Core)) : Prop :=
  1 ≤ cnt .t u ∧ (0 < cnt .s u → 0 < cnt .d u)

theorem inv_produces {u v : List (Symbol Core Core)} (h : regionGrammar.Produces u v)
    (hu : Inv u) : Inv v := by
  obtain ⟨r, hr, hrw⟩ := h
  obtain ⟨p, q, rfl, rfl⟩ := ContextFreeRule.rewrites_iff.1 hrw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  unfold Inv at hu ⊢
  simp only [cnt_append] at hu ⊢
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [cnt] at hu ⊢ <;> omega

theorem cnt_map_terminal (a : Core) (w : List Core) :
    cnt a (w.map .terminal) = w.count a := by
  induction w with
  | nil => simp [cnt]
  | cons b w ih =>
    simp only [cnt, List.map_cons, List.count_cons] at ih ⊢
    by_cases h : b = a <;> simp [h] <;> omega

/-- Every phrase has a tonic, and a dominant if it has a subdominant. -/
theorem counts_of_mem {w : List Core} (hw : w ∈ regionGrammar.language) :
    1 ≤ w.count .t ∧ (0 < w.count .s → 0 < w.count .d) := by
  rw [ContextFreeGrammar.mem_language_iff] at hw
  have key : ∀ v, regionGrammar.Derives [.nonterminal regionGrammar.initial] v → Inv v := by
    intro v hv
    induction hv with
    | refl => simp [Inv, cnt, regionGrammar]
    | tail _ h ih => exact inv_produces h ih
  have := key _ hw
  simp only [Inv, cnt_map_terminal] at this
  exact this

private theorem step {X : Core} {o : List (Symbol Core Core)} (hr : ⟨X, o⟩ ∈ regionGrammar.rules) :
    regionGrammar.Derives [.nonterminal X] o :=
  ContextFreeGrammar.Produces.single ⟨⟨X, o⟩, hr, ContextFreeRule.Rewrites.input_output⟩

private theorem derives_pair {X Y : Core} {u v : List (Symbol Core Core)}
    (hX : regionGrammar.Derives [.nonterminal X] u) (hY : regionGrammar.Derives [.nonterminal Y] v) :
    regionGrammar.Derives [.nonterminal X, .nonterminal Y] (u ++ v) :=
  ((hX.append_right [.nonterminal Y]).trans (hY.append_left u))

private theorem derives_rep (X : Core)
    (hXX : ⟨X, [.nonterminal X, .nonterminal X]⟩ ∈ regionGrammar.rules)
    (hX : ⟨X, [.terminal X]⟩ ∈ regionGrammar.rules) (k : ℕ) :
    regionGrammar.Derives [.nonterminal X] (List.replicate (k + 1) (.terminal X)) := by
  induction k with
  | zero => exact step hX
  | succ k ih =>
    rw [List.replicate_succ' (n := k + 1)]
    exact (step hXX).trans (derives_pair ih (step hX))

private theorem derives_sd (b c : ℕ) :
    regionGrammar.Derives [.nonterminal .d]
      (List.replicate (b + 1) (.terminal .s) ++ List.replicate (c + 1) (.terminal .d)) := by
  induction c with
  | zero =>
    exact (step (o := [.nonterminal .s, .terminal .d]) (by decide)).trans
      ((derives_rep .s (by decide) (by decide) b).append_right
        [.terminal .d])
  | succ c ih =>
    rw [List.replicate_succ' (n := c + 1), ← List.append_assoc]
    exact (step (o := [.nonterminal .d, .nonterminal .d]) (by decide)).trans
      (derives_pair ih (step (o := [.terminal .d]) (by decide)))

private theorem derives_dt {x : List (Symbol Core Core)}
    (hx : regionGrammar.Derives [.nonterminal .d] x) (a : ℕ) :
    regionGrammar.Derives [.nonterminal .t] (x ++ List.replicate (a + 1) (.terminal .t)) := by
  induction a with
  | zero =>
    exact (step (o := [.nonterminal .d, .terminal .t]) (by decide)).trans
      (hx.append_right [.terminal .t])
  | succ a ih =>
    rw [List.replicate_succ' (n := a + 1), ← List.append_assoc]
    exact (step (o := [.nonterminal .t, .nonterminal .t]) (by decide)).trans
      (derives_pair ih (step (o := [.terminal .t]) (by decide)))

/-- **The counts of a phrase.** Some phrase has `a` tonics, `b` subdominants and `c` dominants
exactly when `a ≥ 1` and there is a dominant as soon as there is a subdominant. -/
theorem counts_mem_language_iff (a b c : ℕ) :
    (∃ w ∈ regionGrammar.language, w.count .t = a ∧ w.count .s = b ∧ w.count .d = c) ↔
      1 ≤ a ∧ (0 < b → 0 < c) := by
  constructor
  · rintro ⟨w, hw, rfl, rfl, rfl⟩
    exact counts_of_mem hw
  · rintro ⟨ha, hbc⟩
    obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    refine ⟨List.replicate b .s ++ List.replicate c .d ++ List.replicate (a + 1) .t, ?_,
      by simp [List.count_replicate], by simp [List.count_replicate],
      by simp [List.count_replicate]⟩
    rw [ContextFreeGrammar.mem_language_iff]
    simp only [List.map_append, List.map_replicate]
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · obtain rfl : b = 0 := by by_contra h; exact absurd (hbc (Nat.pos_of_ne_zero h)) (by omega)
      simpa using derives_rep .t (by decide) (by decide) a
    · obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · simpa using derives_dt (derives_rep .d (by decide) (by decide) c) a
      · obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
        exact derives_dt (derives_sd b c) a

end FunctionCounts
