module

public import Cui.A11.States

/-!
# Persistence and splitting of actual edge witnesses

The row difference and the q-coordinate are held fixed during
restriction. Splitting may change the column endpoint. Recentring a pure
phase changes the sum by a single nonzero constant on the entire set.
-/

@[expose] public section

namespace A11.Sync
open Prefix Classical Finset

variable {K I J : Type*} [Field K] [Fintype J] {X : I → ℕ} {Y : J → ℕ}
    {x w : I} {y : J} {p r q s h h' u t t' v : ℕ} {a : K}

/-- Remove the centring factor only. The full character ratio remains. -/
theorem pure_eq_zero_iff (ha : a ≠ 0) (S : Set J) :
    total S (pure X Y x y a w) = 0 ↔
      total S (fun j => ratio a (X w) (X x) ^ Y j) = 0 := by
  let c := a ^ (-(delta X w x * (Y y : ℤ)))
  have h : total S (pure X Y x y a w) =
      total S (fun j => ratio a (X w) (X x) ^ Y j) * c := by
    rw [← times]
    apply agree
    intro j _
    have he := ratio_one (X := X) (Y := Y) (x := x) (y := y) ha w x j
    have h1 : pure X Y x y a x j = 1 := by simp [pure, delta]
    rw [h1, inv_one, mul_one, Nat.mul_comm (Y j) (X x)] at he
    rw [he, ratio, mul_pow, ← pow_mul, ← pow_mul]
  rw [h, mul_eq_zero, or_iff_left (show c ≠ 0 from zpow_ne_zero _ ha)]

/-- Restrict inside any already imposed set. No orthogonality is assumed
beyond the stated vanishing at every primitive substitution. -/
theorem pure_restrict (hp : p.Prime) (hn : (p : K) ≠ 0)
    (hx : X w % p^h ≠ X x % p^h) (ht : h+t ≤ r)
    (S : Set J) (hz : ∀ b : K, IsPrimitiveRoot b (p^r) → total S (pure X Y x y b w) = 0)
    (ha : IsPrimitiveRoot a (p^r)) :
    total (piece Y p t y ∩ S) (pure X Y x y a w) = 0 := by
  have an := ha.ne_zero (pow_pos hp.pos r).ne'
  apply (pure_eq_zero_iff an _).mpr
  let f := fun j => if j ∈ S then (1 : K) else 0
  have hall (b : K) (hb : IsPrimitiveRoot b (p^r)) :
      (∑ j, ratio b (X w) (X x) ^ Y j * f j) = 0 := by
    have h := (pure_eq_zero_iff (hb.ne_zero (pow_pos hp.pos r).ne') S).mp (hz b hb)
    simpa only [total, f, mul_ite, mul_one, mul_zero] using h
  refine Eq.trans ?_ (restrict_axis hp hn ha hx ht Y f (Y y) hall)
  unfold total
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ S <;> simp [f, mem_piece, hj]

variable [Fintype I]

/-- The same outside row works at a deeper row prefix. The witnessing
primitive root is allowed to change when the summation set enlarges. -/
theorem Edge.right (d : Data K X Y p r q s) (ht : h+t=r) (ht' : h'+t'=r)
    (e : Edge K X Y x y p r q h u t v) (le : h ≤ h') :
    Edge K X Y x y p r q h' u t' v := by
  obtain ⟨w, hw, nw, a, ha, ne⟩ := e
  have hw' : w ∉ piece X p h' x := by
    intro he
    have hd := pow_dvd_pow p le
    apply nw
    rw [mem_piece, ← Nat.mod_mod_of_dvd (X w) hd, (mem_piece X p h' x w).mp he,
      Nat.mod_mod_of_dvd _ hd]
  refine ⟨w, hw, hw', ?_⟩
  by_contra bad
  have hall (b : K) (hb : IsPrimitiveRoot b (p^r)) :
      total (piece Y p t' y ∩ piece Y q v y) (pure X Y x y b w) = 0 :=
    Classical.byContradiction fun z => bad ⟨b, hb, z⟩
  have hset : piece Y p t y ∩ (piece Y p t' y ∩ piece Y q v y) =
      piece Y p t y ∩ piece Y q v y := by
    ext j
    refine ⟨fun e => ⟨e.1, e.2.2⟩, fun e => ⟨e.1, ?_, e.2⟩⟩
    have hd := pow_dvd_pow p (by omega : t' ≤ t)
    rw [mem_piece, ← Nat.mod_mod_of_dvd (Y j) hd, (mem_piece Y p t y j).mp e.1,
      Nat.mod_mod_of_dvd _ hd]
  have he := pure_restrict d.hp d.np (show X w % p^h ≠ X x % p^h from nw) ht.le _ hall ha
  rw [hset] at he
  exact ne he

omit [Fintype I] in
/-- At least one actual child retains a nonzero total. -/
theorem split_total (hp : p.Prime) {f : J → K}
    (ne : total (piece Y p t y ∩ piece Y q v y) f ≠ 0) :
    ∃ z ∈ piece Y p t y ∩ piece Y q v y,
      total (piece Y p (t+1) z ∩ piece Y q v z) f ≠ 0 := by
  let S := piece Y p t y ∩ piece Y q v y
  let asFinset := fun V : Set J => univ.filter fun j => j ∈ V
  let U := asFinset S
  let digit := fun j => Y j % p^(t+1)
  have hm : ∀ j ∈ U, digit j ∈ range (p^(t+1)) :=
    fun j _ => mem_range.mpr (Nat.mod_lt _ (pow_pos hp.pos _))
  by_contra bad
  apply ne
  change total S f = 0
  have total_filter (V : Set J) : total V f = ∑ j ∈ asFinset V, f j := by
    unfold asFinset
    rw [sum_filter]
    rfl
  rw [total_filter]
  change (∑ j ∈ U, f j) = 0
  rw [← sum_fiberwise_of_maps_to (g := digit) hm]
  refine sum_eq_zero fun i _ => ?_
  by_cases h : (U.filter fun j => digit j = i).Nonempty
  · obtain ⟨z, hz⟩ := h
    obtain ⟨hzu, hzi⟩ := mem_filter.mp hz
    have hzs : z ∈ S := by simpa only [U, asFinset, mem_filter, mem_univ, true_and] using hzu
    have hset : (U.filter fun j => digit j = i) =
        asFinset (piece Y p (t+1) z ∩ piece Y q v z) := by
      ext j
      simp only [U, S, asFinset, mem_filter, mem_univ, true_and, Set.mem_inter_iff, mem_piece, ← hzi, digit]
      have hq : Y z % q^v = Y y % q^v := hzs.2
      have he : Y j % p^(t+1) = Y z % p^(t+1) → Y j % p^t = Y y % p^t := by
        intro hj
        have hd := pow_dvd_pow p (Nat.le_succ t)
        rw [← Nat.mod_mod_of_dvd (Y j) hd, hj, Nat.mod_mod_of_dvd _ hd]
        exact hzs.1
      rw [hq]
      exact ⟨fun e => ⟨e.2, e.1.2⟩, fun e => ⟨⟨he e.1,e.2⟩,e.1⟩⟩
    rw [hset, ← total_filter]
    exact Classical.byContradiction fun hn => bad ⟨z, hzs, hn⟩
  · rw [not_nonempty_iff_eq_empty.mp h, sum_empty]

omit [Fintype I] in
/-- Change only the column endpoint when splitting. The row witness and
primitive root remain the same, even if the row lies outside the mother. -/
theorem split_nonzero (hp : p.Prime) (ha : a ≠ 0)
    (ne : total (piece Y p t y ∩ piece Y q v y) (pure X Y x y a w) ≠ 0) :
    ∃ z ∈ piece Y p t y ∩ piece Y q v y,
      total (piece Y p (t+1) z ∩ piece Y q v z) (pure X Y x z a w) ≠ 0 := by
  have hn := (pure_eq_zero_iff ha _).not.mp ne
  obtain ⟨z, hz, he⟩ := split_total hp hn
  exact ⟨z, hz, (pure_eq_zero_iff ha _).not.mpr he⟩

omit [Fintype I] in
theorem Edge.split (hp : p.Prime) (e : Edge K X Y x y p r q h u t v) :
    ∃ z ∈ piece Y p t y ∩ piece Y q v y, Edge K X Y x z p r q h u (t+1) v := by
  obtain ⟨w, hw, nw, a, ha, ne⟩ := e
  obtain ⟨z, hz, hn⟩ := split_nonzero hp (ha.ne_zero (pow_pos hp.pos r).ne') ne
  exact ⟨z, hz, w, hw, nw, a, ha, hn⟩

end A11.Sync
