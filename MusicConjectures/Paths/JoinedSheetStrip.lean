module

public import MusicConjectures.Paths.JoinedSheet
public import MusicConjectures.Paths.FirstReturn

/-!
# Squares in a strip of a sheet

`JoinedSheet.lean` puts squares on a sheet of `g` rows of `q` places. There the squares stay in the
first `h` columns, where `h` is the number of circles of `a`. If `h` is small, there is no room for
them. Here they stay in a *strip* of the first `w` columns, for any `w` from `h` to `q`. A circle of
`a` may then pass the strip several times: above the last row it comes back at the first return of
`FirstReturn.lean`.

* `RowSheet.apart_strip`, `RowSheet.joinsRows_strip`, `RowSheet.joinsColumns_strip`: the three
  conditions of `RowSheet.isHamiltonDecomposableInto`, for squares in a strip.

The last two take a function `f` that is equal at joined places, in place of a relation.
-/

@[expose] public section

namespace LiftedTours.RowSheet

variable {g q : ℕ}

/-- `apart_of` for squares in a strip of `w` columns, with any shift `t`. -/
theorem apart_strip {p r : ℕ → ℕ → Prop} {w t : ℕ} (sp : ∀ j k, p j k → k + 1 < w)
    (sr : ∀ j k, r j k → k + 1 < w) (hw : w ≤ q) (ht : t < q)
    (H : ∀ j < g, ∀ k, p j k → ¬ p j (k + 1) ∧ ¬ r j k ∧ ¬ r j (k + 1) ∧
      (j + 1 < g → ¬ p (j + 1) k ∧ ¬ r (j + 1) k) ∧
      (j + 1 = g → ∀ k', p 0 k' ∨ r 0 k' → t + k ≠ k' ∧ t + k ≠ k' + q)) :
    Apart g (q := q) t (On p) (On r) := by
  have rt : ∀ {f : ℕ → ℕ → Prop}, (∀ j k, f j k → k + 1 < w) → ∀ u : ℕ × ZMod q, u.1 < g →
      (∀ k, p u.1 k → ¬ f u.1 (k + 1)) → On p u → ¬ On f (right u) := by
    rintro f sf ⟨j, K⟩ hj H ⟨k, h1, rfl⟩ ⟨k', h2, h3⟩
    have := sp _ _ h1
    have := sf _ _ h2
    have e : k + 1 = k' := eq_of_cast (q := q) (by omega) (by omega) (by
      simp only [right] at h3; push_cast; exact h3)
    exact H k h1 (e ▸ h2)
  have nx : ∀ {f : ℕ → ℕ → Prop}, (∀ j k, f j k → k + 1 < w) → ∀ u : ℕ × ZMod q, u.1 < g →
      (∀ k, p u.1 k → (u.1 + 1 < g → ¬ f (u.1 + 1) k) ∧
        (u.1 + 1 = g → ∀ k', f 0 k' → t + k ≠ k' ∧ t + k ≠ k' + q)) →
      On p u → ¬ On f (next g t u) := by
    rintro f sf ⟨j, K⟩ hj H ⟨k, h1, rfl⟩ ⟨k', h2, h3⟩
    have := sp _ _ h1
    have := sf _ _ h2
    obtain ⟨H1, H2⟩ := H k h1
    unfold next at h2 h3
    simp only at h2 h3 H1 H2 hj
    split_ifs at h2 h3 with e
    · exact H1 e (eq_of_cast (q := q) (by omega) (by omega) h3 ▸ h2)
    · have h4 : ((t + k : ℕ) : ZMod q) = (k' : ℕ) := by
        simp only at h3; push_cast at h3 ⊢; rw [add_comm]; exact h3
      obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd.1 ((ZMod.natCast_eq_natCast_iff _ _ _).1 h4) :)
      obtain ⟨n1, n2⟩ := H2 (by omega) k' h2
      have m1 : m < 1 := by
        by_contra h
        have := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ m) (by omega : (0 : ℤ) ≤ q)
        omega
      have m2 : -2 < m := by
        by_contra h
        have := Int.mul_le_mul_of_nonneg_left (by omega : m ≤ -2) (by omega : (0 : ℤ) ≤ q)
        omega
      rcases (by omega : m = 0 ∨ m = -1) with rfl | rfl
      · exact n1 (by omega)
      · exact n2 (by omega)
  refine ⟨fun u hu => rt sp u hu fun k hk => (H _ hu k hk).1,
    fun u hu => nx sp u hu fun k hk => ⟨fun h => ((H _ hu k hk).2.2.2.1 h).1,
      fun h k' h' => (H _ hu k hk).2.2.2.2 h k' (.inl h')⟩, ?_,
    fun u hu => rt sr u hu fun k hk => (H _ hu k hk).2.2.1,
    fun u hu => nx sr u hu fun k hk => ⟨fun h => ((H _ hu k hk).2.2.2.1 h).2,
      fun h k' h' => (H _ hu k hk).2.2.2.2 h k' (.inr h')⟩⟩
  rintro ⟨j, K⟩ hj ⟨k, h1, rfl⟩ ⟨k', h2, h3⟩
  have := sp _ _ h1
  have := sr _ _ h2
  exact (H j hj k h1).2.1 (eq_of_cast (q := q) (by omega) (by omega) h3 ▸ h2)

/-- `joinsRows_of_last` with a function in place of a relation. -/
theorem joinsRows_strip [NeZero q] {p : ℕ → ℕ → Prop} {w t : ℕ} (small : ∀ j k, p j k → k + 1 < w)
    (hw : w ≤ q) (hq : ∀ j k, j + 1 = g → p j k → t + k + 1 ≤ q)
    (H : ∀ (X : Type) (f : ℕ → ℕ → X), (∀ j, f j q = f j 0) →
      (∀ j < g, ∀ k < q, ¬ p j k → (∀ i, j = i + 1 → ¬ p i k) →
        (j = 0 → ∀ i, i + 1 = g → ∀ k', p i k' → k ≠ t + k') → f j k = f j (k + 1)) →
      (∀ j k, j + 1 < g → p j k → f j k = f (j + 1) k ∧ f j (k + 1) = f (j + 1) (k + 1)) →
      (∀ j k, j + 1 = g → p j k → f j k = f 0 (t + k) ∧ f j (k + 1) = f 0 (t + k + 1)) →
      ∀ j < g, ∀ k < q, f 0 0 = f j k) : JoinsRows g (q := q) t (On p) := by
  refine joinsRows_of_last small hw hq fun R eq turn along up last j hj k hk => ?_
  let S : Setoid (ℕ × ℕ) := ⟨R, eq⟩
  have e : ∀ {u v}, Quotient.mk S u = Quotient.mk S v ↔ R u v := Quotient.eq
  refine e.1 (H _ (fun j k => Quotient.mk S (j, k)) (fun j => e.2 (turn j))
    (fun j hj k hk h1 h2 h3 => e.2 (along j hj k hk h1 h2 h3))
    (fun j k hj hp => ⟨e.2 (up j k hj hp).1, e.2 (up j k hj hp).2⟩)
    (fun j k hj hp => ⟨e.2 (last j k hj hp).1, e.2 (last j k hj hp).2⟩) j hj k hk)

/-- **`JoinsColumns` for squares in a strip** of `w` columns, with any shift `t`. Above the last
row, a circle of `a` comes back to the strip by the first return `σ`. -/
theorem joinsColumns_strip [NeZero q] {p r : ℕ → ℕ → Prop} {w t : ℕ}
    (sp : ∀ j k, p j k → k + 1 < w) (sr : ∀ j k, r j k → k + 1 < w) (hw : w ≤ q)
    (hh : Nat.gcd t q ≤ w) (H : ∀ (X : Type) (f : ℕ → ℕ → X) (σ : ℕ → ℕ),
      FirstReturn.Returns t q w σ →
      (∀ j k, j + 1 < g → k < w → ¬ p j k → ¬ r j k → (∀ i, k = i + 1 → ¬ p j i ∧ ¬ r j i) →
        f j k = f (j + 1) k) →
      (∀ j k, j + 1 = g → k < w → ¬ p j k → ¬ r j k → (∀ i, k = i + 1 → ¬ p j i ∧ ¬ r j i) →
        f j k = f 0 (σ k)) →
      (∀ j k, j + 1 < g → p j k ∨ r j k →
        f j k = f j (k + 1) ∧ f (j + 1) k = f (j + 1) (k + 1)) →
      (∀ j k, j + 1 = g → p j k ∨ r j k → f j k = f j (k + 1) ∧ f 0 (σ k) = f 0 (σ (k + 1))) →
      ∀ j < g, ∀ k < w, f 0 0 = f j k) : JoinsColumns g (q := q) t (On p) (On r) := by
  intro R eq up link u₀ hu₀
  -- nothing changes in the other columns
  have no : ∀ {f : ℕ → ℕ → Prop}, (∀ j k, f j k → k + 1 < w) → ∀ (j : ℕ) (K : ZMod q),
      w ≤ K.val → ¬ On f (j, K) ∧ ∀ v, right v = (j, K) → ¬ On f v := by
    rintro f sf j K hK
    constructor
    · rintro ⟨k, h1, h2⟩
      have := sf _ _ h1
      simp only at h2
      rw [h2, ZMod.val_natCast_of_lt (by omega)] at hK
      omega
    · rintro ⟨i, _⟩ e ⟨k, h1, rfl⟩
      have := sf _ _ h1
      simp only [right, Prod.mk.injEq] at e
      rw [← e.2, ← Nat.cast_succ, ZMod.val_natCast_of_lt (by omega)] at hK
      omega
  have far : ∀ (j : ℕ) (K : ZMod q), j < g → w ≤ K.val → R (j, K) (next g t (j, K)) :=
    fun j K hj hK => up _ hj (no sp j K hK).1 (no sr j K hK).1 fun v hv =>
      ⟨(no sp j K hK).2 v hv, (no sr j K hK).2 v hv⟩
  have col : ∀ (K : ZMod q), w ≤ K.val → ∀ j < g, R (0, K) (j, K) := by
    intro K hK j
    induction j with
    | zero => exact fun _ => eq.refl _
    | succ j ih =>
      intro hj
      have := far j K (by omega) hK
      simp only [next, hj, ite_true] at this
      exact eq.trans (ih (by omega)) this
  have g0 : 0 < g := by omega
  obtain ⟨σ, hσ, ret⟩ := FirstReturn.exists_return hw hh
  obtain ⟨back, reach⟩ := ret (fun K K' => R (0, K) (0, K'))
    ⟨fun _ => eq.refl _, eq.symm, eq.trans⟩ fun K hK => by
      have := far (g - 1) K (by omega) hK
      simp only [next, show ¬ g - 1 + 1 < g by omega, ite_false] at this
      exact eq.trans (col K hK (g - 1) (by omega)) (by exact_mod_cast this)
  let S : Setoid (ℕ × ZMod q) := ⟨R, eq⟩
  have e : ∀ {u v}, Quotient.mk S u = Quotient.mk S v ↔ R u v := Quotient.eq
  let f : ℕ → ℕ → Quotient S := fun j k => Quotient.mk S (j, (k : ZMod q))
  have side : ∀ j k, j < g → k < w → ¬ p j k → ¬ r j k → (∀ i, k = i + 1 → ¬ p j i ∧ ¬ r j i) →
      R (j, (k : ZMod q)) (next g t (j, (k : ZMod q))) := by
    intro j k hj hk h1 h2 h3
    refine up _ hj (by rwa [on_cast sp hw (by omega)]) (by rwa [on_cast sr hw (by omega)]) ?_
    rintro ⟨i, _⟩ e
    constructor <;> rintro ⟨k', h4, rfl⟩ <;> simp only [right, Prod.mk.injEq] at e
    · have := sp _ _ h4
      have e2 : k' + 1 = k :=
        eq_of_cast (q := q) (by omega) (by omega) (by push_cast; exact e.2)
      exact (h3 k' e2.symm).1 (e.1 ▸ h4)
    · have := sr _ _ h4
      have e2 : k' + 1 = k :=
        eq_of_cast (q := q) (by omega) (by omega) (by push_cast; exact e.2)
      exact (h3 k' e2.symm).2 (e.1 ▸ h4)
  have top : ∀ j k, j + 1 = g → k < w → Quotient.mk S (next g t (j, (k : ZMod q))) = f 0 (σ k) :=
    fun j k hj hk => e.2 (by
      simp only [next, show ¬ j + 1 < g by omega, ite_false]
      exact_mod_cast back k hk)
  have mid : ∀ j k : ℕ, j + 1 < g → next g t (j, (k : ZMod q)) = (j + 1, (k : ZMod q)) :=
    fun j k hj => by simp [next, hj]
  have sq : ∀ j k, j < g → p j k ∨ r j k → f j k = f j (k + 1) ∧
      Quotient.mk S (next g t (j, (k : ZMod q))) =
        Quotient.mk S (next g t (j, ((k + 1 : ℕ) : ZMod q))) := by
    intro j k hj hp
    have l := link (j, k) hj (hp.imp (fun h => ⟨k, h, rfl⟩) fun h => ⟨k, h, rfl⟩)
    rw [← next_right] at l
    exact ⟨e.2 (by simpa [right] using l.1), e.2 (by simpa [right] using l.2)⟩
  have all := H _ f σ hσ
    (fun j k hj hk h1 h2 h3 => by
      have := e.2 (side j k (by omega) hk h1 h2 h3)
      rwa [mid j k hj] at this)
    (fun j k hj hk h1 h2 h3 => (e.2 (side j k (by omega) hk h1 h2 h3)).trans (top j k hj hk))
    (fun j k hj hp => by
      have := sq j k (by omega) hp
      rwa [mid j k hj, mid j (k + 1) hj] at this)
    fun j k hj hp => by
      have hk : k + 1 < w := hp.elim (sp _ _) (sr _ _)
      have := sq j k (by omega) hp
      rwa [top j k hj (by omega), top j (k + 1) hj hk] at this
  -- every place
  obtain ⟨j, K⟩ := u₀
  rcases Nat.lt_or_ge K.val w with hK | hK
  · have := e.1 (all j hu₀ _ hK)
    simpa using this
  · obtain ⟨k, hk, h⟩ := reach K
    have := e.1 (all 0 g0 k hk)
    exact eq.trans (by simpa using this) (eq.trans (eq.symm h) (col K hK j hu₀))

end LiftedTours.RowSheet
