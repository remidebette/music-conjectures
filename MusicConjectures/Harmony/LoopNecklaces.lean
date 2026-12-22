module

public import MusicConjectures.Harmony.LoopCounts
public import Mathlib.Data.Nat.Totient
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Loops up to their starting chord

`LoopCounts` counts the loops of `p` allowed changes with a marked first chord: `trace (M ^ p)`.
Played over and over, a loop has no first chord; here the loops are counted up to that choice.

A loop of length `p` is written as a progression that goes on for ever and repeats every `p`
chords (`PeriodicLoop R p`): a sequence `w : ℕ → A` of period `p` in which every change is
allowed. Moving the start by `j` places (`j +ᵥ w`) is an action of `Fin p`, and the loops up to
their starting chord are its orbits. Burnside's lemma counts them through the loops kept by each
shift: a loop kept by a shift of `j` places has period `gcd j p` (`periodic_gcd`), so it is a loop
of that length played `p / gcd j p` times, and these number `trace (M ^ gcd j p)`. Gathering the
shifts with the same `gcd` gives

`p * #(loops up to their start) = ∑ d ∣ p, φ d * trace (M ^ (p / d))`

(`card_loops_upToRotation`, with `φ` Euler's totient). For P, L and R on 12 notes this gives 108,
404 and 2154 loops for `p` = 4, 6, 8, as `scripts/loop_counts.py` checks by listing the loops.

**Sources.** Burnside's lemma is Mathlib's
`AddAction.sum_card_fixedBy_eq_card_orbits_mul_card_addGroup`, and the trace count is
`LoopCounts.card_loops_eq_trace`, on PaperLib's `natCard_closedWalks`
(`Dynamics/SymbolicDynamics/MarkovTrace.lean`, AI-written and agent-reviewed).
-/

@[expose] public section

namespace LoopCounts

open Matrix Function Finset Dynamics

variable {A : Type*} (R : A → A → Prop)

/-- The loops of length `p`: progressions that go on for ever, repeat every `p` chords, and make
only allowed changes. -/
abbrev PeriodicLoop (p : ℕ) : Type _ :=
  {w : ℕ → A // Periodic w p ∧ ∀ k, R (w k) (w (k + 1))}

variable {R}

theorem periodic_apply_mod {f : ℕ → A} {n : ℕ} (h : Periodic f n) (a : ℕ) :
    f (a % n) = f a := by
  have := h.nat_mul (a / n) (a % n)
  simp only [Nat.cast_id] at this
  rw [Nat.mod_add_div'] at this
  exact this.symm

theorem periodic_of_dvd {f : ℕ → A} {d n : ℕ} (h : Periodic f d) (hd : d ∣ n) :
    Periodic f n := by
  obtain ⟨m, rfl⟩ := hd
  simpa [mul_comm] using h.nat_mul m

theorem periodic_mod {f : ℕ → A} {a b : ℕ} (ha : Periodic f a) (hb : Periodic f b) :
    Periodic f (b % a) := fun x => by
  have := ha.nat_mul (b / a) (x + b % a)
  simp only [Nat.cast_id] at this
  rw [add_assoc, Nat.mod_add_div'] at this
  rw [← this, hb]

/-- A sequence with periods `a` and `b` has period `gcd a b`. -/
theorem periodic_gcd {f : ℕ → A} {a b : ℕ} (ha : Periodic f a) (hb : Periodic f b) :
    Periodic f (Nat.gcd a b) := by
  have key : ∀ a b, Periodic f a → Periodic f b → Periodic f (Nat.gcd a b) := by
    intro a b
    induction a, b using Nat.gcd.induction with
    | H0 n => intro _ hb; simpa using hb
    | H1 m n _ ih =>
      intro ha hb
      rw [Nat.gcd_rec]
      exact ih (periodic_mod ha hb) ha
  exact key a b ha hb

private theorem val_finRotate {e : ℕ} [NeZero e] (k : Fin e) :
    (finRotate e k : ℕ) = (k + 1) % e := by
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

variable (R) in
/-- A loop of length `e > 0` is a closed walk of length `e` with a marked start, read again and
again. -/
def periodicLoopEquiv (e : ℕ) [NeZero e] :
    PeriodicLoop R e ≃ {v : Fin e → A // ∀ k, R (v k) (v (finRotate e k))} where
  toFun w := ⟨fun i => w.1 i, fun k => by
    show R (w.1 k) (w.1 (finRotate e k))
    rw [val_finRotate, periodic_apply_mod w.2.1]
    exact w.2.2 k⟩
  invFun v := ⟨fun k => v.1 ⟨k % e, Nat.mod_lt _ (NeZero.pos e)⟩,
    fun k => by simp only [Nat.add_mod_right],
    fun k => by
      have := v.2 ⟨k % e, Nat.mod_lt _ (NeZero.pos e)⟩
      have heq : finRotate e ⟨k % e, Nat.mod_lt _ (NeZero.pos e)⟩ =
          ⟨(k + 1) % e, Nat.mod_lt _ (NeZero.pos e)⟩ :=
        Fin.ext (by rw [val_finRotate, Nat.mod_add_mod])
      rw [heq] at this
      exact this⟩
  left_inv w := Subtype.ext (funext fun k => periodic_apply_mod w.2.1 k)
  right_inv v := Subtype.ext (funext fun i => by
    show v.1 ⟨(i : ℕ) % e, _⟩ = v.1 i
    exact congrArg v.1 (Fin.ext (Nat.mod_eq_of_lt i.2)))

theorem card_periodicLoop [Fintype A] [DecidableEq A] {e : ℕ} (he : 0 < e) :
    (Nat.card (PeriodicLoop R e) : ℝ) = trace (markovAdjMatrix R ^ e) := by
  have := NeZero.of_pos he
  rw [Nat.card_congr (periodicLoopEquiv R e), card_loops_eq_trace R he]

variable {p : ℕ} [NeZero p]

/-- Moving the start of a loop by `j` places. -/
instance : AddAction (Fin p) (PeriodicLoop R p) where
  vadd j w := ⟨fun k => w.1 (k + j), fun k => by
      show w.1 (k + p + j) = w.1 (k + j)
      rw [add_right_comm]
      exact w.2.1 _,
    fun k => by simpa [add_right_comm] using w.2.2 (k + j)⟩
  zero_vadd w := Subtype.ext (funext fun k => by
    show w.1 (k + ((0 : Fin p) : ℕ)) = w.1 k
    simp)
  add_vadd i j w := Subtype.ext (funext fun k => by
    show w.1 (k + ((i + j : Fin p) : ℕ)) = w.1 (k + i + j)
    rw [← periodic_apply_mod w.2.1 (k + _), ← periodic_apply_mod w.2.1 (k + i + j), Fin.val_add,
      Nat.add_mod_mod, add_assoc])

theorem vadd_apply (j : Fin p) (w : PeriodicLoop R p) (k : ℕ) :
    (j +ᵥ w).1 k = w.1 (k + j) := rfl

variable (R) in
/-- The loops kept by a shift of `j` places are the loops of length `gcd j p`. -/
def fixedByEquiv (j : Fin p) :
    AddAction.fixedBy (PeriodicLoop R p) j ≃ PeriodicLoop R (Nat.gcd j p) where
  toFun w := ⟨w.1.1, periodic_gcd (fun k => by
      have := congrArg (fun v : PeriodicLoop R p => v.1 k) w.2
      simpa [vadd_apply] using this) w.1.2.1, w.1.2.2⟩
  invFun v := ⟨⟨v.1, periodic_of_dvd v.2.1 (Nat.gcd_dvd_right _ _), v.2.2⟩,
    Subtype.ext (funext fun k => by
      rw [vadd_apply]
      exact periodic_of_dvd v.2.1 (Nat.gcd_dvd_left _ _) k)⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [NeZero p] in
/-- Gathering `j < p` by `gcd j p`. -/
theorem sum_range_gcd {M : Type*} [AddCommMonoid M] (hp : 0 < p) (F : ℕ → M) :
    ∑ j ∈ range p, F (Nat.gcd j p) = ∑ d ∈ p.divisors, Nat.totient d • F (p / d) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun j => Nat.gcd j p) (t := p.divisors)
    fun j _ => Nat.mem_divisors.2 ⟨Nat.gcd_dvd_right _ _, hp.ne'⟩,
    ← Nat.sum_div_divisors p fun d => Nat.totient d • F (p / d)]
  refine Finset.sum_congr rfl fun e he => ?_
  have hdvd := Nat.dvd_of_mem_divisors he
  rw [Nat.div_div_self hdvd hp.ne', Nat.totient_div_of_dvd hdvd,
    Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2], Finset.sum_const]
  congr 2
  ext j
  simp [Nat.gcd_comm]

/-- **Loops up to their starting chord**: `p` times their number is
`∑ d ∣ p, φ d * trace (M ^ (p / d))`. -/
theorem card_loops_upToRotation [Fintype A] [DecidableEq A] :
    (p : ℝ) * Nat.card (AddAction.orbitRel.Quotient (Fin p) (PeriodicLoop R p)) =
      ∑ d ∈ p.divisors, (Nat.totient d : ℝ) * trace (markovAdjMatrix R ^ (p / d)) := by
  classical
  have hp := NeZero.pos p
  have : Finite (PeriodicLoop R p) := Finite.of_equiv _ (periodicLoopEquiv R p).symm
  let : Fintype (PeriodicLoop R p) := Fintype.ofFinite _
  let : ∀ j : Fin p, Fintype (AddAction.fixedBy (PeriodicLoop R p) j) :=
    fun _ => Fintype.ofFinite _
  let : Fintype (AddAction.orbitRel.Quotient (Fin p) (PeriodicLoop R p)) := Fintype.ofFinite _
  have hB := AddAction.sum_card_fixedBy_eq_card_orbits_mul_card_addGroup (Fin p)
    (PeriodicLoop R p)
  have hfix (j : Fin p) : (Fintype.card (AddAction.fixedBy (PeriodicLoop R p) j) : ℝ) =
      trace (markovAdjMatrix R ^ Nat.gcd j p) := by
    rw [Fintype.card_eq_nat_card, Nat.card_congr (fixedByEquiv R j),
      card_periodicLoop (Nat.gcd_pos_of_pos_right _ hp)]
  have hsum := congrArg (Nat.cast : ℕ → ℝ) hB
  push_cast at hsum
  simp_rw [hfix, Fintype.card_fin] at hsum
  rw [Nat.card_eq_fintype_card, mul_comm, ← hsum,
    Fin.sum_univ_eq_sum_range (fun j => trace (markovAdjMatrix R ^ Nat.gcd j p)) p,
    sum_range_gcd hp fun e => trace (markovAdjMatrix R ^ e)]
  simp only [nsmul_eq_mul]

end LoopCounts
