module

public import MusicConjectures.Paths.DoubledRows

/-!
# A tour from its edges

A graph on a finite commutative group that does not change when `s` is added. Each element has two
neighbours, in two classes modulo `s`, and the edges join all classes. Then the graph is a tour as
in `LiftedTours.lean`: it goes once through the classes modulo `s`, and its copies by `s` are the
whole graph (`LiftedTours.exists_tour_of_two_neighbours`).

This serves for a set of edges with no direction chosen: going along the edges and never back gives
one. It is never opposite to itself, or else it would turn round somewhere.
-/

@[expose] public section

namespace LiftedTours
open SimpleGraph

variable {A : Type*} [AddCommGroup A] {s : A}

/-- The two neighbours of each element, named in the same way in a class modulo `s`. -/
theorem exists_two_neighbours [Finite A] {X : SimpleGraph A}
    (inv : ∀ x y, X.Adj x y → X.Adj (x + s) (y + s))
    (two : ∀ x, ∃ y z, cls s y ≠ cls s z ∧ ∀ w, X.Adj x w ↔ w = y ∨ w = z) :
    ∃ N : A → Bool → A, (∀ x w, X.Adj x w ↔ ∃ r, w = N x r) ∧ (∀ x r, N x r ≠ N x !r) ∧
      ∀ x r, N (x + s) r = N x r + s := by
  have invn : ∀ (n : ℕ) x y, X.Adj x y → X.Adj (x + n • s) (y + n • s) := fun n x y h => by
    induction n with
    | zero => simpa
    | succ n ih => rw [succ_nsmul, ← add_assoc, ← add_assoc]; exact inv _ _ ih
  have invc : ∀ {x y} (t : A), t ∈ AddSubgroup.zmultiples s → X.Adj x y → X.Adj (x + t) (y + t) :=
    fun {x y} t ht h => by
      obtain ⟨n, rfl⟩ := AddSubmonoid.mem_multiples_iff _ _ |>.1
        ((isOfFinAddOrder_of_finite s).mem_multiples_iff_mem_zmultiples.2 ht)
      exact invn n _ _ h
  -- the two neighbours, chosen in the same way in a class
  choose y z ne adj using two
  let ρ : A → A := fun x => (cls s x).out
  have hρ : ∀ x, x - ρ x ∈ AddSubgroup.zmultiples s := fun x => by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub]
    exact sub_eq_zero.2 (Quotient.out_eq' (cls s x)).symm
  let N : A → Bool → A := fun x r => (bif r then y (ρ x) else z (ρ x)) + (x - ρ x)
  have clt : ∀ x {t : A}, t ∈ AddSubgroup.zmultiples s → cls s (x + t) = cls s x := fun x t ht => by
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 ht
    exact (cls_eq.2 ⟨k, rfl⟩).symm
  have hN : ∀ x w, X.Adj x w ↔ ∃ r, w = N x r := fun x w => by
    have e : X.Adj x w ↔ X.Adj (ρ x) (w - (x - ρ x)) := by
      constructor <;> intro h
      · have := invc _ (neg_mem (hρ x)) h
        rwa [show x + -(x - ρ x) = ρ x by abel, ← sub_eq_add_neg] at this
      · have := invc _ (hρ x) h
        rwa [add_sub_cancel, sub_add_cancel] at this
    rw [e, adj, Bool.exists_bool, or_comm]
    simp only [N, Bool.cond_true, Bool.cond_false, sub_eq_iff_eq_add]
  have hne : ∀ x r, N x r ≠ N x !r := fun x r h => by
    have h : N x true = N x false := by cases r <;> simp_all
    simp only [N, Bool.cond_true, Bool.cond_false] at h
    exact ne (ρ x) (congrArg (cls s) (add_right_cancel h))
  have hs : ∀ x r, N (x + s) r = N x r + s := fun x r => by
    have : ρ (x + s) = ρ x := by
      simp only [ρ]; rw [clt x (AddSubgroup.mem_zmultiples s)]
    simp only [N]; rw [this]; abel
  exact ⟨N, hN, hne, hs⟩

/-- **A tour from its edges.** `X` keeps the step `s`, each element has two neighbours, of two
classes modulo `s`, and the edges join all classes. -/
theorem exists_tour_of_two_neighbours [Finite A] {X : SimpleGraph A}
    (inv : ∀ x y, X.Adj x y → X.Adj (x + s) (y + s))
    (two : ∀ x, ∃ y z, cls s y ≠ cls s z ∧ ∀ w, X.Adj x w ↔ w = y ∨ w = z)
    (off : ∀ x y, X.Adj x y → cls s x ≠ cls s y) (hd : 3 ≤ (AddSubgroup.zmultiples s).index)
    (one : ∀ R : A → A → Prop, Equivalence R → (∀ x y, cls s x = cls s y → R x y) →
      (∀ x y, X.Adj x y → R x y) → ∀ x y, R x y) :
    ∃ p c, Tour s (addOrderOf s) (AddSubgroup.zmultiples s).index p c ∧
      ∀ v w, (graph s p).Adj v w ↔ X.Adj v w := by
  classical
  have clt : ∀ x {t : A}, t ∈ AddSubgroup.zmultiples s → cls s (x + t) = cls s x := fun x t ht => by
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 ht
    exact (cls_eq.2 ⟨k, rfl⟩).symm
  obtain ⟨N, hN, hne, hs⟩ := exists_two_neighbours inv two
  have inN : ∀ x r r', N x r = N x r' → r = r' := fun x r r' h => by
    by_contra k
    rw [Bool.eq_not.2 (Ne.symm k)] at h
    exact hne x r h
  have back : ∀ x r, ∃ r', x = N (N x r) r' := fun x r =>
    (hN _ _).1 ((hN x _).2 ⟨r, rfl⟩).symm
  choose β hβ using back
  -- one step further, and never back
  let φ : Equiv.Perm (A × Bool) :=
    { toFun := fun e => (N e.1 e.2, !β e.1 e.2)
      invFun := fun e => (N e.1 !e.2, β e.1 !e.2)
      left_inv := fun ⟨x, r⟩ => by
        have h := (hβ x r).symm
        simp only [Bool.not_not]
        refine Prod.ext h (inN x _ _ ?_)
        have := hβ (N x r) (β x r)
        rw [h] at this
        exact this.symm
      right_inv := fun ⟨x, r⟩ => by
        have h := (hβ x !r).symm
        refine Prod.ext h ?_
        rw [Bool.not_eq_eq_eq_not]
        refine inN x _ _ ?_
        have := hβ (N x !r) (β x !r)
        simp only [h] at this
        exact this.symm }
  have hφ : ∀ x r, φ (x, r) = (N x r, !β x r) := fun _ _ => rfl
  -- the way back, and the copies by `s`
  let σ : Equiv.Perm (A × Bool) := ⟨fun e => (e.1, !e.2), fun e => (e.1, !e.2),
    fun e => by simp, fun e => by simp⟩
  let τ : Equiv.Perm (A × Bool) := ⟨fun e => (e.1 + s, e.2), fun e => (e.1 - s, e.2),
    fun e => by simp, fun e => by simp⟩
  have τz : ∀ (k : ℤ) x r, (τ ^ k) (x, r) = (x + k • s, r) := by
    intro k
    induction k with
    | zero => simp
    | succ n ih => intro x r; rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih]
                   exact Prod.ext (by simp only [τ, Equiv.coe_fn_mk]; module) rfl
    | pred n ih =>
      intro x r
      apply τ.injective
      rw [← Equiv.Perm.mul_apply, ← zpow_one_add, add_sub_cancel, ih]
      exact Prod.ext (by simp only [τ, Equiv.coe_fn_mk]; module) rfl
  have βs : ∀ x r, β (x + s) r = β x r := fun x r => by
    refine inN (N x r + s) _ _ ?_
    rw [← hs, ← hβ, hs, hs, ← hβ]
  have comm : Commute φ τ := Equiv.ext fun ⟨x, r⟩ => by
    change (N (x + s) r, !β (x + s) r) = (N x r + s, !β x r)
    rw [hs, βs]
  have flip : σ * φ * σ⁻¹ = φ⁻¹ := by
    rw [eq_inv_iff_mul_eq_one]
    refine Equiv.ext fun e => ?_
    have h := φ.left_inv e
    change (_, !!_) = _
    rw [Bool.not_not]
    exact h
  have flipz : ∀ (i : ℤ) e, (φ ^ i) (σ e) = σ ((φ ^ (-i)) e) := fun i e => by
    have h : σ * φ ^ (-i) = φ ^ i * σ := by
      have h' : σ * φ⁻¹ * σ⁻¹ = φ := by rw [← conj_inv, flip, inv_inv]
      rw [zpow_neg, ← inv_zpow]
      nth_rw 2 [← h']
      rw [conj_zpow]; group
    exact (Equiv.congr_fun h e).symm
  have commz : ∀ (i k : ℤ) e, (φ ^ i) ((τ ^ k) e) = (τ ^ k) ((φ ^ i) e) := fun i k e =>
    Equiv.congr_fun (comm.zpow_zpow i k).eq e
  let o : A × Bool := (0, true)
  let Vis : A × Bool → Prop := fun e => ∃ i k : ℤ, (φ ^ i) o = (τ ^ k) e
  have vis1 : ∀ {e} (j : ℤ), Vis e → Vis ((φ ^ j) e) := by
    rintro e j ⟨i, k, h⟩
    exact ⟨j + i, k, by rw [zpow_add, Equiv.Perm.mul_apply, h, commz]⟩
  have vis2 : ∀ {x r}, Vis (x, r) → ∀ x', cls s x = cls s x' → Vis (x', r) := by
    rintro x r ⟨i, k, h⟩ x' hx
    obtain ⟨l, rfl⟩ := cls_eq.1 hx
    refine ⟨i, k - l, ?_⟩
    rw [h, τz, τz]
    exact Prod.ext (by module) rfl
  -- no class is met in both directions
  have uniq : ∀ {x r r'}, Vis (x, r) → Vis (x, r') → r = r' := by
    rintro x r r' ⟨i, k, h⟩ ⟨j, l, h'⟩
    by_contra ne'
    have e : ((x, r') : A × Bool) = σ (x, r) := by
      exact Prod.ext rfl (Bool.eq_not.2 (Ne.symm ne'))
    have στ : ∀ (k : ℤ) e, σ ((τ ^ k) e) = (τ ^ k) (σ e) := fun k ⟨x, r⟩ => by
      change σ _ = (τ ^ k) (x, !r)
      rw [τz, τz]; rfl
    -- then the walk turns round
    have turn : ∃ n m : ℤ, (φ ^ n) o = (τ ^ m) (σ o) := by
      refine ⟨i + j, l - k, ?_⟩
      have h2 : σ (x, r) = (τ ^ (-k)) (σ ((φ ^ i) o)) := by
        rw [h, στ, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]; rfl
      rw [zpow_add, Equiv.Perm.mul_apply, h', e, h2, ← Equiv.Perm.mul_apply (τ ^ l), ← zpow_add,
        commz, flipz, ← Equiv.Perm.mul_apply (φ ^ (-i)), ← zpow_add, neg_add_cancel, zpow_zero,
        sub_eq_add_neg]
      rfl
    obtain ⟨n, m, h⟩ := turn
    have half : ∀ n₁ n₂ : ℤ, n = n₁ + n₂ → (φ ^ n₂) o = (τ ^ m) (σ ((φ ^ n₁) o)) := by
      rintro n₁ n₂ rfl
      apply (φ ^ n₁).injective
      rw [← Equiv.Perm.mul_apply, ← zpow_add, h, commz, flipz, ← Equiv.Perm.mul_apply (φ ^ (-n₁)),
        ← zpow_add, neg_add_cancel, zpow_zero]
      rfl
    rcases Int.even_or_odd' n with ⟨n₁, hn | hn⟩
    · have := half n₁ n₁ (by omega)
      generalize (φ ^ n₁) o = e at this
      obtain ⟨x, r⟩ := e
      change _ = (τ ^ m) (x, !r) at this
      rw [τz] at this
      have := congrArg Prod.snd this
      simp at this
    · have := half n₁ (n₁ + 1) (by omega)
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply] at this
      generalize (φ ^ n₁) o = e at this
      obtain ⟨x, r⟩ := e
      change _ = (τ ^ m) (x, !r) at this
      rw [τz, hφ] at this
      have := congrArg Prod.fst this
      refine off x (N x r) ((hN _ _).2 ⟨r, rfl⟩) ?_
      simp only at this
      rw [this]
      exact (clt x (AddSubgroup.zsmul_mem_zmultiples s m)).symm
  -- every class is met
  have fwd : ∀ {x r}, Vis (x, r) → Vis (N x r, !β x r) := fun {x r} h => by
    have := vis1 1 h
    rwa [zpow_one] at this
  have bwd : ∀ {x r}, Vis (x, r) → Vis (N x !r, β x !r) := fun {x r} h => by
    have := vis1 (-1) h
    rwa [zpow_neg_one] at this
  have reach : ∀ x, ∃ r, Vis (x, r) := by
    have go : ∀ x y, X.Adj x y → (∃ r, Vis (x, r)) → ∃ r, Vis (y, r) := by
      rintro x y h ⟨r, hr⟩
      obtain ⟨r', rfl⟩ := (hN _ _).1 h
      by_cases k : r' = r
      · rw [k]; exact ⟨_, fwd hr⟩
      · rw [Bool.eq_not.2 k]; exact ⟨_, bwd hr⟩
    intro x
    exact (one (fun x y => (∃ r, Vis (x, r)) ↔ ∃ r, Vis (y, r))
      ⟨fun _ => Iff.rfl, Iff.symm, Iff.trans⟩
      (fun x y h => ⟨fun ⟨r, hr⟩ => ⟨r, vis2 hr y h⟩, fun ⟨r, hr⟩ => ⟨r, vis2 hr x h.symm⟩⟩)
      (fun x y h => ⟨go x y h, go y x h.symm⟩) 0 x).1 ⟨true, 0, 0, rfl⟩
  choose ρ' hr using reach
  let f : A → A := fun x => N x (ρ' x)
  have f1 : ∀ x y, X.Adj x y → y = f x ∨ x = f y := by
    intro x y h
    obtain ⟨r, rfl⟩ := (hN _ _).1 h
    by_cases k : r = ρ' x
    · exact Or.inl (by rw [k])
    · right
      have k : r = !ρ' x := Bool.eq_not.2 k
      have v := bwd (hr x)
      rw [← k] at v
      change x = N _ _
      rw [uniq (hr _) v]
      exact hβ x r
  have f2 : ∀ x, X.Adj x (f x) := fun x => (hN _ _).2 ⟨_, rfl⟩
  have inj : Function.Injective f := fun x y h => by
    have h1 := fwd (hr x)
    have h2 := fwd (hr y)
    have h3 : N x (ρ' x) = N y (ρ' y) := h
    rw [h3] at h1
    have : φ (x, ρ' x) = φ (y, ρ' y) := Prod.ext h3 (uniq h1 h2)
    exact congrArg Prod.fst (φ.injective this)
  have add : ∀ x, f (x + s) = f x + s := fun x => by
    change N _ _ = _
    rw [hs, uniq (hr (x + s)) (vis2 (hr x) _ (clt x (AddSubgroup.mem_zmultiples s)).symm)]
  obtain ⟨p, c, T, G⟩ := exists_tour_of_injective inj add hd fun R eq h h' =>
    one R eq h fun x y hxy => by
      rcases f1 x y hxy with rfl | rfl
      exacts [h' x, eq.symm (h' y)]
  refine ⟨p, c, T, fun v w => (G v w).trans ⟨?_, f1 v w⟩⟩
  rintro (rfl | rfl)
  exacts [f2 v, (f2 w).symm]

end LiftedTours
