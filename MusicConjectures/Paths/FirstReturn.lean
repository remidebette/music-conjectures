module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Int.GCD

/-!
# First returns to a strip of a note clock

A note clock of `q` notes, a step `t`, and the *strip* of the notes 0 to `w - 1`, where `w` is at
least the greatest common divisor `h` of `t` and `q`. Going on by `t` from a note of the strip, one
comes back to the strip. **`FirstReturn.exists_return`** gives the map `σ` that takes a note of the
strip to the first note of the strip that is met, and what `JoinedSheetFew.lean` needs of it
(`FirstReturn.Returns`): it is one to one, stays in the same class modulo `h`, and reaches the whole
class.
-/

@[expose] public section

namespace FirstReturn

variable {q t w : ℕ} [NeZero q]

/-- A note goes on by `t` to each note of its class modulo the greatest common divisor. -/
theorem exists_steps {k k' : ℕ} (h : k ≡ k' [MOD Nat.gcd t q]) :
    ∃ n : ℕ, (k' : ZMod q) = k + n * t := by
  obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd.1 h :)
  have b : ((Nat.gcd t q : ℕ) : ZMod q) = t * Nat.gcdA t q := by
    have := congrArg (Int.cast : ℤ → ZMod q) (Nat.gcd_eq_gcd_ab t q)
    simpa using this
  have hm' := congrArg (Int.cast : ℤ → ZMod q) hm
  push_cast at hm'
  refine ⟨((Nat.gcdA t q * m : ℤ) : ZMod q).val, ?_⟩
  rw [ZMod.natCast_zmod_val]
  push_cast
  linear_combination hm' + (m : ZMod q) * b

/-- What the first return `σ` to a strip of `w` notes, going on by `t`, satisfies: it stays in the
strip and in the class modulo the greatest common divisor of `t` and `q`, is one to one, and
reaches all of the class; a step inside the strip is a return at once; and if all numbers are even,
it takes a pair of an even note and the next one to such a pair. -/
structure Returns (t q w : ℕ) (σ : ℕ → ℕ) : Prop where
  lt : ∀ k < w, σ k < w
  mod : ∀ k < w, σ k ≡ k [MOD Nat.gcd t q]
  inj : ∀ k < w, ∀ k' < w, σ k = σ k' → k = k'
  step : ∀ k, k + t < w → σ k = k + t
  all : ∀ E : ℕ → ℕ → Prop, Equivalence E → (∀ k < w, E k (σ k)) →
    ∀ k < w, ∀ k' < w, k ≡ k' [MOD Nat.gcd t q] → E k k'
  pair : 2 ∣ q → 2 ∣ t → 2 ∣ w → ∀ k, k % 2 = 0 → k < w → σ (k + 1) = σ k + 1

/-- **The first return to a strip.** -/
theorem exists_return (hw : w ≤ q) (h0 : Nat.gcd t q ≤ w) :
    ∃ σ : ℕ → ℕ, Returns t q w σ ∧
      ∀ R : ZMod q → ZMod q → Prop, Equivalence R → (∀ K, w ≤ K.val → R K (K + t)) →
        (∀ k < w, R (k + t) (σ k)) ∧ ∀ K, ∃ k < w, R K k := by
  have q0 := NeZero.pos q
  have g0 : 0 < Nat.gcd t q := Nat.gcd_pos_of_pos_right _ q0
  have cv : ∀ {k : ℕ}, k < w → ((k : ZMod q)).val = k := fun h =>
    ZMod.val_natCast_of_lt (by omega)
  have ex : ∀ K : ZMod q, ∃ n : ℕ, (K + n * t).val < w := fun K => by
    obtain ⟨n, hn⟩ := exists_steps (q := q) (t := t) (Nat.mod_modEq K.val (Nat.gcd t q)).symm
    refine ⟨n, ?_⟩
    rw [ZMod.natCast_zmod_val] at hn
    have := Nat.mod_lt K.val g0
    rw [← hn, cv (by omega)]
    omega
  let N : ZMod q → ℕ := fun K => Nat.find (ex K)
  let F : ZMod q → ZMod q := fun K => K + N K * t
  have hF : ∀ K, (F K).val < w := fun K => Nat.find_spec (ex K)
  have mn : ∀ K, ∀ m < N K, ¬ (K + m * t).val < w := fun K m => Nat.find_min (ex K)
  have F0 : ∀ K : ZMod q, K.val < w → F K = K := fun K h => by
    have : N K = 0 := (Nat.find_eq_zero _).2 (by simpa using h)
    simp [F, this]
  have F1 : ∀ K : ZMod q, ¬ K.val < w → F K = F (K + t) := fun K h => by
    have h1 : N K = N (K + t) + 1 := by
      refine (Nat.find_eq_iff _).2 ⟨?_, fun m hm => ?_⟩
      · have := hF (K + t)
        convert this using 2
        simp only [F]; push_cast; ring
      · rcases m with - | m
        · simpa using h
        · have := mn (K + t) m (by omega)
          convert this using 3
          push_cast; ring
    simp only [F, h1]; push_cast; ring
  have cl : ∀ K : ZMod q, (F K).val ≡ K.val [MOD Nat.gcd t q] := fun K => by
    have h1 : (((F K).val : ℕ) : ZMod q) = ((K.val + N K * t : ℕ) : ZMod q) := by
      rw [ZMod.natCast_zmod_val]; push_cast; rw [ZMod.natCast_zmod_val]
    have h2 := ((ZMod.natCast_eq_natCast_iff _ _ _).1 h1).of_dvd (Nat.gcd_dvd_right t q)
    exact h2.trans (Nat.modEq_iff_dvd.2 (by
      push_cast
      rw [sub_add_cancel_left, dvd_neg]
      exact (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left t q)).mul_left _))
  refine ⟨fun k => (F (k + t)).val, ⟨fun k _ => hF _, fun k hk => ?_, ?_, fun k hk => ?_,
    fun E eq hE k hk k' hk' h => ?_, fun q2 t2 w2 k k2 hk => ?_⟩, fun R eq hR => ?_⟩
  · refine (cl _).trans ?_
    have h1 : (((k + t : ZMod q)).val : ZMod q) = ((k + t : ℕ) : ZMod q) := by
      rw [ZMod.natCast_zmod_val]; push_cast; rfl
    have h2 := ((ZMod.natCast_eq_natCast_iff _ _ _).1 h1).of_dvd (Nat.gcd_dvd_right t q)
    refine h2.trans (Nat.modEq_iff_dvd.2 ?_)
    push_cast
    rw [sub_add_cancel_left, dvd_neg]
    exact Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left t q)
  · have key : ∀ k < w, ∀ k' < w, F (k + t) = F (k' + t) →
        N (k + t : ZMod q) ≤ N (k' + t : ZMod q) →
        k = k' := by
      intro k hk k' hk' h le
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le le
      have h1 : (k : ZMod q) = k' + m * t := by
        simp only [F] at h
        rw [hm] at h
        push_cast at h
        linear_combination h
      rcases m with - | m
      · rw [Nat.cast_zero, zero_mul, add_zero] at h1
        rw [← cv hk, ← cv hk', h1]
      · refine absurd ?_ (mn (k' + t) m (by omega))
        rw [show (k' : ZMod q) + t + m * t = k by rw [h1]; push_cast; ring, cv hk]
        exact hk
    intro k hk k' hk' h
    have h := ZMod.val_injective q h
    rcases le_total (N (k + t : ZMod q)) (N (k' + t : ZMod q)) with le | le
    · exact key k hk k' hk' h le
    · exact (key k' hk' k hk h.symm le).symm
  · have h1 : ((k + t : ZMod q)).val = k + t := by rw [← Nat.cast_add, cv hk]
    rw [F0 _ (by rwa [h1]), h1]
  · have one : ∀ K : ZMod q, E (F K).val (F (K + t)).val := fun K => by
      by_cases h : K.val < w
      · have := hE _ h
        simp only [ZMod.natCast_zmod_val] at this
        rwa [F0 K h]
      · rw [F1 K h]; exact eq.refl _
    have all : ∀ (n : ℕ) (K : ZMod q), E (F K).val (F (K + n * t)).val := fun n K => by
      induction n with
      | zero => simpa using eq.refl _
      | succ n ih =>
        refine eq.trans ih ?_
        have := one (K + n * t)
        rwa [show K + n * t + t = K + ((n + 1 : ℕ) : ZMod q) * t by push_cast; ring] at this
    obtain ⟨n, hn⟩ := exists_steps h
    have := all n k
    rwa [← hn, F0 _ (by rwa [cv hk]), F0 _ (by rwa [cv hk']), cv hk, cv hk'] at this
  · have vs : ∀ K : ZMod q, K.val % 2 = 0 → (K + 1).val = K.val + 1 := fun K hK => by
      have := ZMod.val_lt K
      have h1 : K + 1 = ((K.val + 1 : ℕ) : ZMod q) := by push_cast; rw [ZMod.natCast_zmod_val]
      rw [h1, ZMod.val_natCast_of_lt (by omega)]
    have ev : ∀ (n : ℕ), ((k + t : ZMod q) + n * t).val % 2 = 0 := fun n => by
      have h1 : (k + t : ZMod q) + n * t = ((k + t + n * t : ℕ) : ZMod q) := by push_cast; rfl
      have : 2 ∣ n * t := t2.mul_left n
      rw [h1, ZMod.val_natCast, Nat.mod_mod_of_dvd _ q2]
      omega
    have sh : ∀ n : ℕ, (((k + 1 : ℕ) + t : ZMod q) + n * t).val =
        ((k + t : ZMod q) + n * t).val + 1 := fun n => by
      rw [← vs _ (ev n)]; congr 1; push_cast; ring
    have h1 : N ((k + 1 : ℕ) + t : ZMod q) = N (k + t : ZMod q) := by
      refine (Nat.find_eq_iff _).2 ⟨?_, fun m hm => ?_⟩
      · have := hF (k + t)
        have e := ev (N (k + t : ZMod q))
        simp only [F] at this
        rw [sh]; omega
      · have := mn _ m hm
        rw [sh]; omega
    simp only [F]
    rw [h1, sh]
  · have go : ∀ (n : ℕ) (K : ZMod q), (∀ m < n, ¬ (K + m * t).val < w) → R K (K + n * t) := by
      intro n K
      induction n with
      | zero => intro _; simpa using eq.refl _
      | succ n ih =>
        intro h
        refine eq.trans (ih fun m hm => h m (by omega)) ?_
        have := hR (K + n * t) (Nat.le_of_not_lt (h n (by omega)))
        rwa [show K + n * t + t = K + ((n + 1 : ℕ) : ZMod q) * t by push_cast; ring] at this
    have all : ∀ K, R K (((F K).val : ℕ) : ZMod q) := fun K => by
      rw [ZMod.natCast_zmod_val]; exact go _ K (mn K)
    exact ⟨fun k _ => all _, fun K => ⟨_, hF K, all K⟩⟩

omit [NeZero q] in
/-- No note comes back to itself, if there is another one of its class in the strip. -/
theorem Returns.ne_self {σ : ℕ → ℕ} (h : Returns t q w σ) {k : ℕ} (k' : ℕ) (hk : k < w)
    (hk' : k' < w) (e : k ≡ k' [MOD Nat.gcd t q]) (ne : k ≠ k') : σ k ≠ k := fun h1 => by
  have := h.all (fun a b => a = k ↔ b = k) ⟨fun _ => Iff.rfl, Iff.symm, Iff.trans⟩
    (fun a ha => ⟨fun h2 => by rw [h2, h1], fun h2 => h.inj a ha k hk (h2.trans h1.symm)⟩)
    k hk k' hk' e
  exact ne (this.1 rfl).symm

omit [NeZero q] in
/-- The first returns to six notes, for classes modulo 2 or 4. -/
theorem Returns.evens {σ : ℕ → ℕ} (h : Returns t q 6 σ)
    (hh : Nat.gcd t q = 2 ∨ Nat.gcd t q = 4) :
    (σ 0 = 4 ∧ σ 1 = 5 ∧ σ 2 = 2 ∧ σ 3 = 3 ∧ σ 4 = 0 ∧ σ 5 = 1) ∨
      (σ 0 = 2 ∧ σ 1 = 3 ∧ σ 2 = 4 ∧ σ 3 = 5 ∧ σ 4 = 0 ∧ σ 5 = 1) ∨
      (σ 0 = 4 ∧ σ 1 = 5 ∧ σ 2 = 0 ∧ σ 3 = 1 ∧ σ 4 = 2 ∧ σ 5 = 3) := by
  have d1 : 2 ∣ t := (by omega : 2 ∣ Nat.gcd t q).trans (Nat.gcd_dvd_left _ _)
  have d2 : 2 ∣ q := (by omega : 2 ∣ Nat.gcd t q).trans (Nat.gcd_dvd_right _ _)
  have p0 := h.pair d2 d1 (by omega) 0 rfl (by omega)
  have p2 := h.pair d2 d1 (by omega) 2 rfl (by omega)
  have p4 := h.pair d2 d1 (by omega) 4 rfl (by omega)
  have l0 := h.lt 0 (by omega)
  have l2 := h.lt 2 (by omega)
  have l4 := h.lt 4 (by omega)
  have m0 := h.mod 0 (by omega)
  have m2 := h.mod 2 (by omega)
  have m4 := h.mod 4 (by omega)
  have i1 := h.inj 0 (by omega) 2 (by omega)
  have i2 := h.inj 0 (by omega) 4 (by omega)
  have i3 := h.inj 2 (by omega) 4 (by omega)
  have n0 := h.ne_self 4 (k := 0) (by omega) (by omega)
  have n2 := h.ne_self 0 (k := 2) (by omega) (by omega)
  have n4 := h.ne_self 0 (k := 4) (by omega) (by omega)
  simp only [zero_add, Nat.reduceAdd] at p0 p2 p4
  rcases hh with hh | hh <;> rw [hh] at m0 m2 m4 n0 n2 n4 <;> unfold Nat.ModEq at * <;> omega

omit [NeZero q] in
/-- The first returns to six notes, for classes modulo 3 or a step by 1. -/
theorem Returns.six {σ : ℕ → ℕ} (h : Returns t q 6 σ) (hh : Nat.gcd t q = 3 ∨ t = 1) :
    (σ 0 = 3 ∧ σ 1 = 4 ∧ σ 2 = 5 ∧ σ 3 = 0 ∧ σ 4 = 1 ∧ σ 5 = 2) ∨
      (σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 3 ∧ σ 3 = 4 ∧ σ 4 = 5 ∧ σ 5 = 0) := by
  rcases hh with hh | rfl
  · have go : ∀ k k' : ℕ, k < 6 → k' < 6 → k % 3 = k' % 3 → k ≠ k' → σ k = k' :=
      fun k k' h1 h2 h3 h4 => by
        have a := h.lt k h1
        have b := h.mod k h1
        have c := h.ne_self k' h1 h2 (by rw [hh]; exact h3) h4
        rw [hh] at b
        unfold Nat.ModEq at b
        omega
    exact .inl ⟨go 0 3 (by omega) (by omega) rfl (by omega), go 1 4 (by omega) (by omega) rfl
      (by omega), go 2 5 (by omega) (by omega) rfl (by omega), go 3 0 (by omega) (by omega) rfl
      (by omega), go 4 1 (by omega) (by omega) rfl (by omega), go 5 2 (by omega) (by omega) rfl
      (by omega)⟩
  · have s : ∀ k < 5, σ k = k + 1 := fun k hk => h.step k (by omega)
    refine .inr ⟨s 0 (by omega), s 1 (by omega), s 2 (by omega), s 3 (by omega), s 4 (by omega), ?_⟩
    by_contra h5
    have l := h.lt 5 (by omega)
    have i : ∀ k < 5, σ 5 ≠ k + 1 := fun k hk e => by
      have := h.inj 5 (by omega) k (by omega) (e.trans (s k hk).symm)
      omega
    exact i (σ 5 - 1) (by omega) (by omega)

omit [NeZero q] in
/-- The first returns to five notes, for classes modulo 3 or a step by 1. -/
theorem Returns.five {σ : ℕ → ℕ} (h : Returns t q 5 σ) (hh : Nat.gcd t q = 3 ∨ t = 1) :
    (σ 0 = 3 ∧ σ 1 = 4 ∧ σ 2 = 2 ∧ σ 3 = 0 ∧ σ 4 = 1) ∨
      (σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 3 ∧ σ 3 = 4 ∧ σ 4 = 0) := by
  rcases hh with hh | rfl
  · have go : ∀ k k' : ℕ, k < 5 → k' < 5 → k % 3 = k' % 3 → k ≠ k' → σ k = k' :=
      fun k k' h1 h2 h3 h4 => by
        have a := h.lt k h1
        have b := h.mod k h1
        have c := h.ne_self k' h1 h2 (by rw [hh]; exact h3) h4
        rw [hh] at b
        unfold Nat.ModEq at b
        omega
    refine .inl ⟨go 0 3 (by omega) (by omega) rfl (by omega), go 1 4 (by omega) (by omega) rfl
      (by omega), ?_, go 3 0 (by omega) (by omega) rfl (by omega), go 4 1 (by omega) (by omega) rfl
      (by omega)⟩
    have a := h.lt 2 (by omega)
    have b := h.mod 2 (by omega)
    rw [hh] at b
    unfold Nat.ModEq at b
    omega
  · have s : ∀ k < 4, σ k = k + 1 := fun k hk => h.step k (by omega)
    refine .inr ⟨s 0 (by omega), s 1 (by omega), s 2 (by omega), s 3 (by omega), ?_⟩
    by_contra h5
    have l := h.lt 4 (by omega)
    have i : ∀ k < 4, σ 4 ≠ k + 1 := fun k hk e => by
      have := h.inj 4 (by omega) k (by omega) (e.trans (s k hk).symm)
      omega
    exact i (σ 4 - 1) (by omega) (by omega)

omit [NeZero q] in
/-- The first returns to five notes for a step by 2, on an odd number of notes. -/
theorem Returns.two {σ : ℕ → ℕ} (h : Returns 2 q 5 σ) (hh : Nat.gcd 2 q = 1) :
    σ 0 = 2 ∧ σ 1 = 3 ∧ σ 2 = 4 ∧ σ 3 = 0 ∧ σ 4 = 1 := by
  have s : ∀ k < 3, σ k = k + 2 := fun k hk => h.step k (by omega)
  have l3 := h.lt 3 (by omega)
  have l4 := h.lt 4 (by omega)
  have ne : ∀ k < 3, σ 3 ≠ k + 2 ∧ σ 4 ≠ k + 2 := fun k hk =>
    ⟨fun e => by have := h.inj 3 (by omega) k (by omega) (e.trans (s k hk).symm); omega,
      fun e => by have := h.inj 4 (by omega) k (by omega) (e.trans (s k hk).symm); omega⟩
  have n0 := ne 0 (by omega)
  have n1 := ne 1 (by omega)
  have n2 := ne 2 (by omega)
  have n3 := h.inj 3 (by omega) 4 (by omega)
  have s0 := s 0 (by omega)
  have s1 := s 1 (by omega)
  have s2 := s 2 (by omega)
  have n4 : σ 3 ≠ 1 := fun e => by
    have := h.all (fun a b => a % 2 = b % 2) ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
      (fun k hk => by interval_cases k <;> omega) 0 (by omega) 1 (by omega)
      (by rw [hh]; exact Nat.modEq_one)
    omega
  omega

end FirstReturn
