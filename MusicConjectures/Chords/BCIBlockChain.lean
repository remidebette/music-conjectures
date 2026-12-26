module

public import MusicConjectures.Chords.BCILayeredUniform

/-!
# The chain of block systems from one step on dihedral groups

`DihedralStep N` is a statement about permutation groups only: two regular dihedral groups of order
`2 N` with the same two sides can be conjugated, inside the group they generate, so that the orbits
of their subgroups of order `ℓ`, the largest prime of `N`, coincide. It is a **hypothesis** here. It
is used for `N` squarefree and not prime (for `N` prime it holds trivially,
`dihedralStep_of_prime`). On paper:

* for `N` odd and squarefree it follows from Theorem 5.4 (pp. 12–15) of E. Dobson, J. Morris,
  M. Muzychuk and P. Spiga, arXiv:2602.08802, whose family of groups contains the dihedral groups
  of order `2 N` (Definition 2.6, p. 4). It gives a common block system with blocks of size `ℓ`; a
  block is an orbit of its stabiliser, the only subgroup of order `ℓ`. The exceptions, on 12 and 24
  points, do not occur, since there are `2 N` points;
* for `N = 2 m`, `m > 1` odd and squarefree, it is Lemma 4.1 of `notes/problems/bci-210-proof.md`:
  the proof of the same theorem, run for the dihedral group of order `4 m`.

No source is claimed for `N` not squarefree. `BCICyclicStep.lean` derives the step, for every `N`,
from a similar step on one cycle, and `BCICyclicStepSylow.lean` proves it when `N < ℓ ^ 2` and when
`N` is a power of a prime. Both cases above use Theorem 4.9 (p. 603) of M. Muzychuk,
Discrete Math. 197/198 (1999), 589–606, whose proof uses his Theorem 1.8 (p. 593), and Proposition
3.5 (pp. 6–8) of the first paper; each of the two rests on the classification of finite simple
groups.

`exists_chain` proves the chain from it: one prime at a time, from the largest, in the quotient by
the blocks found so far, all the block systems of the two cyclic groups are made equal.
`exists_chain_of_top` is the same with the first step given, in any group that keeps the sides.
-/

@[expose] public section

namespace OrbitCover.Squarefree

open Equiv.Perm

/-- The permutations `r` and `s` generate a **regular dihedral group** of order `2 N`, with `r` of
order `N`: `s` has order 2 and inverts `r`, each point goes to each point, no power of `r` fixes a
point unless it is `1`, and `s` exchanges the two orbits of `r` (the *sides*). -/
structure IsRegularDihedral {X : Type*} (N : ℕ) (r s : Equiv.Perm X) : Prop where
  sq : s * s = 1
  conj : s * r * s⁻¹ = r⁻¹
  trans : ∀ x y, ∃ k : ℕ, (r ^ k) x = y ∨ (r ^ k) (s x) = y
  free : ∀ x (k : ℕ), (r ^ k) x = x ↔ N ∣ k
  side : ∀ x (k : ℕ), (r ^ k) x ≠ s x

/-- **One step of the chain, for dihedral groups** (a hypothesis; see the head of this file for the
sources). Let `⟨r, s⟩` and `⟨r', s'⟩` be regular dihedral groups of order `2 N` on a finite set,
with the same sides, and let `ℓ` be the largest prime of `N`. Then some `g` in the group generated
by the two makes the orbits of the subgroup of order `ℓ` of `⟨r⟩` equal to those of the subgroup of
order `ℓ` of `⟨g r' g⁻¹⟩`. -/
def DihedralStep (N : ℕ) : Prop :=
  ∀ (X : Type) [Finite X] (r s r' s' : Equiv.Perm X),
    IsRegularDihedral N r s → IsRegularDihedral N r' s' →
    (∀ x y, r.SameCycle x y ↔ r'.SameCycle x y) →
    ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ N → (∀ q : ℕ, q.Prime → q ∣ N → q ≤ ℓ) →
      ∃ g ∈ Subgroup.closure {r, s, r', s'}, ∀ x y,
        (r ^ (N / ℓ)).SameCycle x y ↔ ((g * r' * g⁻¹) ^ (N / ℓ)).SameCycle x y

/-- For `N` prime the step holds: the orbits in question are the sides. -/
theorem dihedralStep_of_prime {N : ℕ} (hN : N.Prime) : DihedralStep N := by
  intro X _ r s r' s' _ _ hside ℓ hℓ hd _
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hℓ hN).1 hd
  exact ⟨1, one_mem _, fun x y => by simpa [Nat.div_self hℓ.pos] using hside x y⟩

/-! ### Regular dihedral groups -/

section Dihedral

variable {X : Type*} {N : ℕ} {r s : Equiv.Perm X}

theorem IsRegularDihedral.conj_by (h : IsRegularDihedral N r s) (g : Equiv.Perm X) :
    IsRegularDihedral N (g * r * g⁻¹) (g * s * g⁻¹) where
  sq := by
    have : g * s * g⁻¹ * (g * s * g⁻¹) = g * (s * s) * g⁻¹ := by simp [mul_assoc]
    rw [this, h.sq]; simp
  conj := by
    have : g * s * g⁻¹ * (g * r * g⁻¹) * (g * s * g⁻¹)⁻¹ = g * (s * r * s⁻¹) * g⁻¹ := by
      simp [mul_assoc]
    rw [this, h.conj]; simp [mul_assoc]
  trans := fun x y => by
    obtain ⟨k, hk⟩ := h.trans (g⁻¹ x) (g⁻¹ y)
    refine ⟨k, hk.imp (fun h => ?_) fun h => ?_⟩
    · rw [conj_pow, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h]; simp
    · have e : ((g * r * g⁻¹) ^ k) ((g * s * g⁻¹) x) = g ((r ^ k) (s (g⁻¹ x))) := by
        rw [conj_pow]; simp
      rw [e, h]; simp
  free := fun x k => by
    rw [← h.free (g⁻¹ x) k, conj_pow, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      Equiv.Perm.eq_inv_iff_eq]
  side := fun x k hk => h.side (g⁻¹ x) k (by
    rw [conj_pow] at hk
    simpa using hk)

theorem IsRegularDihedral.pow_eq_one (h : IsRegularDihedral N r s) : r ^ N = 1 :=
  Equiv.ext fun x => (h.free x N).2 dvd_rfl

theorem exists_pow_eq_zpow [Finite X] (r : Equiv.Perm X) (z : ℤ) : ∃ k : ℕ, r ^ k = r ^ z :=
  (isOfFinOrder_of_finite r).mem_powers_iff_mem_zpowers.2 ⟨z, rfl⟩

theorem sameCycle_pow_iff [Finite X] {M : ℕ} {x y : X} :
    (r ^ M).SameCycle x y ↔ ∃ k : ℕ, (r ^ (M * k)) x = y := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨k, hk⟩ := exists_pow_eq_zpow (r ^ M) z
    exact ⟨k, by rw [pow_mul, hk, hz]⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [zpow_natCast, ← pow_mul, hk]⟩

/-- Along an orbit of `r`, the orbits of `r ^ M` are the classes modulo `M`. -/
theorem IsRegularDihedral.sameCycle_pow_apply [Finite X] (h : IsRegularDihedral N r s) {M : ℕ}
    (hM : M ∣ N) (x : X) (k : ℕ) : (r ^ M).SameCycle ((r ^ k) x) x ↔ M ∣ k := by
  rw [sameCycle_pow_iff]
  constructor
  · rintro ⟨l, hl⟩
    rw [← Equiv.Perm.mul_apply, ← pow_add, h.free] at hl
    exact (Nat.dvd_add_right (dvd_mul_right M l)).1 (hM.trans hl)
  · rintro ⟨q, rfl⟩
    obtain ⟨l, hl⟩ := exists_pow_eq_zpow (r ^ M) (-(q : ℤ))
    refine ⟨l, ?_⟩
    rw [pow_mul, hl, pow_mul, zpow_neg, zpow_natCast]
    simp

/-! ### The permutations that keep the orbits of a permutation -/

/-- The permutations that carry orbits of `a` onto orbits of `a`. -/
def orbKeep (a : Equiv.Perm X) : Subgroup (Equiv.Perm X) where
  carrier := {g | ∀ x y, a.SameCycle x y ↔ a.SameCycle (g x) (g y)}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' := fun ha hb x y => (hb x y).trans (ha _ _)
  inv_mem' := fun {g} hg x y => by simpa using (hg (g⁻¹ x) (g⁻¹ y)).symm

theorem mem_orbKeep_of_conj {a g : Equiv.Perm X} (h : g * a * g⁻¹ = a ∨ g * a * g⁻¹ = a⁻¹) :
    g ∈ orbKeep a := by
  intro x y
  have h1 : a.SameCycle x y ↔ (g * a * g⁻¹).SameCycle (g x) (g y) := by
    rw [sameCycle_conj]; simp
  rw [h1]
  rcases h with h | h <;> rw [h]
  rw [sameCycle_inv]

theorem IsRegularDihedral.mem_orbKeep (h : IsRegularDihedral N r s) (M : ℕ) :
    r ∈ orbKeep (r ^ M) ∧ s ∈ orbKeep (r ^ M) := by
  refine ⟨mem_orbKeep_of_conj (.inl ?_), mem_orbKeep_of_conj (.inr ?_)⟩
  · rw [(Commute.pow_right (Commute.refl r) M).eq, mul_inv_cancel_right]
  · rw [← conj_pow, h.conj, inv_pow]

theorem orbKeep_congr {a b : Equiv.Perm X} (h : ∀ x y, a.SameCycle x y ↔ b.SameCycle x y) :
    orbKeep a = orbKeep b := by
  ext g
  exact ⟨fun hg x y => by rw [← h, ← h]; exact hg x y, fun hg x y => by rw [h, h]; exact hg x y⟩

/-- The action on the orbits of `a`. -/
def orbMap (a : Equiv.Perm X) :
    orbKeep a →* Equiv.Perm (Quotient (SameCycle.setoid a)) where
  toFun g := Quotient.congr g.1 g.2
  map_one' := Equiv.ext fun q => by induction q using Quotient.ind; rfl
  map_mul' g h := Equiv.ext fun q => by induction q using Quotient.ind; rfl

theorem orbMap_mk (a : Equiv.Perm X) (g : orbKeep a) (x : X) :
    orbMap a g (Quotient.mk (SameCycle.setoid a) x) =
      Quotient.mk (SameCycle.setoid a) (g.1 x) := rfl

theorem mk_eq_mk {a : Equiv.Perm X} {x y : X} :
    Quotient.mk (SameCycle.setoid a) x = Quotient.mk (SameCycle.setoid a) y ↔ a.SameCycle x y :=
  Quotient.eq (r := SameCycle.setoid a)

variable [Finite X]

/-- A regular dihedral group of order `2 N` acts on the orbits of `r ^ M`, `M ∣ N`, as a regular
dihedral group of order `2 M`. -/
theorem IsRegularDihedral.quotient (h : IsRegularDihedral N r s) {M : ℕ} (hM : M ∣ N)
    {a : Equiv.Perm X} (ha : ∀ x y, a.SameCycle x y ↔ (r ^ M).SameCycle x y)
    (hr : r ∈ orbKeep a) (hs : s ∈ orbKeep a) :
    IsRegularDihedral M (orbMap a ⟨r, hr⟩) (orbMap a ⟨s, hs⟩) where
  sq := by
    rw [← map_mul, ← map_one (orbMap a)]
    exact congrArg _ (Subtype.ext h.sq)
  conj := by
    rw [← map_mul, ← map_inv, ← map_mul, ← map_inv]
    exact congrArg _ (Subtype.ext h.conj)
  trans := fun x y => by
    induction x using Quotient.ind with | _ x
    induction y using Quotient.ind with | _ y
    obtain ⟨k, hk⟩ := h.trans x y
    refine ⟨k, ?_⟩
    rw [← map_pow, orbMap_mk, orbMap_mk, orbMap_mk]
    exact hk.imp (fun h => congrArg _ h) fun h => congrArg _ h
  free := fun x k => by
    induction x using Quotient.ind with | _ x
    rw [← map_pow, orbMap_mk, mk_eq_mk, ha]
    exact h.sameCycle_pow_apply hM x k
  side := fun x k hk => by
    induction x using Quotient.ind with | _ x
    rw [← map_pow, orbMap_mk, orbMap_mk, mk_eq_mk, ha, sameCycle_pow_iff] at hk
    obtain ⟨l, hl⟩ := hk
    refine h.side x (M * l + k) ?_
    rw [pow_add]
    exact hl

/-- The orbits of `r ^ M'` seen on the orbits of `r ^ M`, `M' ∣ M`. -/
theorem sameCycle_orbMap {M M' : ℕ} (hM : M' ∣ M) {a : Equiv.Perm X}
    (ha : ∀ x y, a.SameCycle x y ↔ (r ^ M).SameCycle x y) (hr : r ∈ orbKeep a) (x y : X) :
    (orbMap a ⟨r, hr⟩ ^ M').SameCycle (Quotient.mk (SameCycle.setoid a) x)
      (Quotient.mk (SameCycle.setoid a) y) ↔ (r ^ M').SameCycle x y := by
  rw [sameCycle_pow_iff, sameCycle_pow_iff]
  constructor
  · rintro ⟨k, hk⟩
    rw [← map_pow, orbMap_mk, mk_eq_mk, ha, sameCycle_pow_iff] at hk
    obtain ⟨l, hl⟩ := hk
    obtain ⟨q, rfl⟩ := hM
    refine ⟨q * l + k, ?_⟩
    rw [mul_add, pow_add, ← mul_assoc]
    exact hl
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [← map_pow, orbMap_mk]; exact congrArg _ hk⟩

end Dihedral

/-! ### The chain -/

section Chain

variable {n : ℕ} {p : Fin n → ℕ}

theorem cnt_succ (l : Fin n) : cnt p (l + 1) = cnt p l * p l := by
  have : (Finset.univ.filter fun j : Fin n => j.val < l.val + 1) =
      insert l (Finset.univ.filter fun j : Fin n => j.val < l.val) := by
    ext j
    simp [Fin.ext_iff]
    omega
  rw [cnt, this, Finset.prod_insert (by simp), mul_comm, cnt]

theorem cnt_of_le {j : ℕ} (hj : n ≤ j) : cnt p j = cnt p n := by
  unfold cnt
  congr 1
  ext i
  simp [i.2.trans_le hj]

theorem cnt_dvd {i j : ℕ} (hij : i ≤ j) : cnt p i ∣ cnt p j :=
  Finset.prod_dvd_prod_of_subset _ _ _ fun l hl => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    omega

/-- **The chain of block systems, from its first step.** Let `p 0, p 1, ⋯` have product `N`, where
each `p l` with `l > 0` is the largest prime of `p 0 ⋯ p l`, and let `⟨r, s⟩`, `⟨r', s'⟩` be regular
dihedral groups of order `2 N` in a group `G` that keeps the two sides. Suppose that a conjugation
in `G` makes the orbits of `r ^ cnt (n - 1)` and of `r' ^ cnt (n - 1)` equal. Given `DihedralStep`
for the smaller partial products, a conjugation in `G` makes the orbits of `r ^ cnt i` and of
`r' ^ cnt i` equal for every `i`. -/
theorem exists_chain_of_top (hpr : ∀ i : Fin n, 0 < i.val → (p i).Prime)
    (hmax : ∀ l : Fin n, 0 < l.val → ∀ q : ℕ, q.Prime → q ∣ cnt p (l + 1) → q ≤ p l)
    (h0 : 0 < n) (hstep : ∀ i < n, 1 < i → DihedralStep (cnt p i))
    {X : Type} [Finite X] {r s r' s' : Equiv.Perm X} (h : IsRegularDihedral (cnt p n) r s)
    (h' : IsRegularDihedral (cnt p n) r' s') (hside : ∀ x y, r.SameCycle x y ↔ r'.SameCycle x y)
    {G : Subgroup (Equiv.Perm X)} (hG : Subgroup.closure {r, s, r', s'} ≤ G) (hGr : G ≤ orbKeep r)
    (htop : 1 < n → ∃ g ∈ G, ∀ x y, (r ^ cnt p (n - 1)).SameCycle x y ↔
      ((g * r' * g⁻¹) ^ cnt p (n - 1)).SameCycle x y) :
    ∃ g ∈ G, ∀ i x y,
      (r ^ cnt p i).SameCycle x y ↔ ((g * r' * g⁻¹) ^ cnt p i).SameCycle x y := by
  have hdvd : ∀ i, cnt p i ∣ cnt p n := fun i => by
    rcases le_total i n with hi | hi
    · exact cnt_dvd hi
    · rw [cnt_of_le hi]
  have gen : ∀ {H : Subgroup (Equiv.Perm X)} {a b a' b' : Equiv.Perm X}, a ∈ H → b ∈ H → a' ∈ H →
      b' ∈ H → Subgroup.closure {a, b, a', b'} ≤ H := by
    intro H a b a' b' h1 h2 h3 h4
    rw [Subgroup.closure_le]
    rintro x (rfl | rfl | rfl | rfl) <;> assumption
  have main : ∀ k, k < n → ∃ g ∈ G, ∀ i, n - k ≤ i → ∀ x y,
      (r ^ cnt p i).SameCycle x y ↔ ((g * r' * g⁻¹) ^ cnt p i).SameCycle x y := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨1, one_mem _, fun i hi x y => ?_⟩
      rw [cnt_of_le (by omega : n ≤ i), h.pow_eq_one, (h'.conj_by 1).pow_eq_one]
    | succ k ih =>
      intro hk
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · -- the first step
        obtain ⟨g, hg, hgt⟩ := htop (by omega)
        refine ⟨g, hg, fun i hi x y => ?_⟩
        rcases eq_or_lt_of_le hi with h3 | h3
        · rw [← h3]; exact hgt x y
        · rw [cnt_of_le (by omega : n ≤ i), h.pow_eq_one, (h'.conj_by g).pow_eq_one]
      obtain ⟨g, hg, hi⟩ := ih (by omega)
      let l : Fin n := ⟨n - (k + 1), by omega⟩
      have hl : (l : ℕ) + 1 = n - k := by simp only [l]; omega
      have h'' := h'.conj_by g
      set ρ := g * r' * g⁻¹ with hρ
      set θ := g * s' * g⁻¹ with hθ
      set a := r ^ cnt p (l + 1) with ha
      have hsame : ∀ x y, a.SameCycle x y ↔ (ρ ^ cnt p (l + 1)).SameCycle x y :=
        hi _ hl.ge
      have k1 := h.mem_orbKeep (cnt p (l + 1))
      have k2 : ρ ∈ orbKeep a ∧ θ ∈ orbKeep a := by
        rw [orbKeep_congr hsame]; exact h''.mem_orbKeep _
      -- the four generators on the orbits of `a`
      have q1 := h.quotient (hdvd (l + 1)) (fun _ _ => Iff.rfl) k1.1 k1.2
      have q2 := h''.quotient (hdvd (l + 1)) hsame k2.1 k2.2
      -- the arithmetic of the level
      have hl0 : 0 < (l : ℕ) := by simp only [l]; omega
      have hdiv : cnt p (l + 1) / p l = cnt p l := by
        rw [cnt_succ, Nat.mul_div_cancel _ (hpr l hl0).pos]
      have hsideq : ∀ x y, (orbMap a ⟨r, k1.1⟩).SameCycle x y ↔
          (orbMap a ⟨ρ, k2.1⟩).SameCycle x y := by
        intro x y
        induction x using Quotient.ind with | _ x
        induction y using Quotient.ind with | _ y
        have e1 := sameCycle_orbMap (r := r) (one_dvd (cnt p (l + 1))) (a := a)
          (fun _ _ => Iff.rfl) k1.1 x y
        have e2 := sameCycle_orbMap (r := ρ) (one_dvd (cnt p (l + 1))) hsame k2.1 x y
        rw [pow_one, pow_one] at e1 e2
        rw [e1, e2, hρ, sameCycle_conj, ← hside]
        exact inv_mem (hGr hg) x y
      have hDS := hstep (l + 1) (by omega) (by omega)
      obtain ⟨γ, hγ, hγs⟩ := hDS _ _ _ _ _ q1 q2 hsideq (p l) (hpr l hl0)
        (by rw [cnt_succ]; exact dvd_mul_left _ _) (hmax l hl0)
      rw [hdiv] at hγs
      -- lift the conjugation
      obtain ⟨⟨δ, hδk⟩, hδ, rfl⟩ : ∃ δ ∈ Subgroup.closure
          ({⟨r, k1.1⟩, ⟨s, k1.2⟩, ⟨ρ, k2.1⟩, ⟨θ, k2.2⟩} : Set (orbKeep a)), orbMap a δ = γ := by
        rw [← Subgroup.mem_map, MonoidHom.map_closure]
        simpa [Set.image_insert_eq] using hγ
      have hδc : δ ∈ Subgroup.closure {r, s, ρ, θ} := by
        have h3 := Subgroup.mem_map_of_mem (orbKeep a).subtype hδ
        rw [MonoidHom.map_closure] at h3
        simpa [Set.image_insert_eq] using h3
      have hmem : ∀ z ∈ ({r, s, r', s'} : Set (Equiv.Perm X)),
          z ∈ G := fun z hz => hG (Subgroup.subset_closure hz)
      have hδc' : δ ∈ G :=
        gen (hmem r (by simp)) (hmem s (by simp))
          (mul_mem (mul_mem hg (hmem r' (by simp))) (inv_mem hg))
          (mul_mem (mul_mem hg (hmem s' (by simp))) (inv_mem hg)) hδc
      have e : δ * g * r' * (δ * g)⁻¹ = δ * ρ * δ⁻¹ := by simp [hρ, mul_assoc]
      refine ⟨δ * g, mul_mem hδc' hg, fun i hil x y => ?_⟩
      rw [e]
      rcases eq_or_lt_of_le hil with h3 | h3
      · -- the new block system
        have hil' : i = l := h3.symm
        subst hil'
        have h4 := hγs (Quotient.mk _ x) (Quotient.mk _ y)
        rw [sameCycle_orbMap (cnt_dvd (Nat.le_succ _)) (fun _ _ => Iff.rfl)] at h4
        rw [h4, ← map_mul, ← map_inv, ← map_mul]
        have hk3 : δ * ρ * δ⁻¹ ∈ orbKeep a := mul_mem (mul_mem hδk k2.1) (inv_mem hδk)
        refine sameCycle_orbMap (r := δ * ρ * δ⁻¹) (cnt_dvd (Nat.le_succ _)) (fun x y => ?_) hk3 x y
        rw [conj_pow, sameCycle_conj, ← hsame]
        exact inv_mem hδk x y
      · -- the systems found before are kept
        have h5 := hi i (by omega)
        have hδi : δ ∈ orbKeep (r ^ cnt p i) := by
          refine gen (h.mem_orbKeep _).1 (h.mem_orbKeep _).2 ?_ ?_ hδc
          · rw [orbKeep_congr h5]; exact (h''.mem_orbKeep _).1
          · rw [orbKeep_congr h5]; exact (h''.mem_orbKeep _).2
        rw [conj_pow, sameCycle_conj, ← h5]
        exact inv_mem hδi x y
  obtain ⟨g, hg, hi⟩ := main (n - 1) (by omega)
  refine ⟨g, hg, fun i x y => ?_⟩
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · have hc : cnt p 0 = 1 := by simp [cnt]
    rw [hc, pow_one, pow_one, sameCycle_conj, ← hside]
    exact inv_mem (hGr hg) x y
  · exact hi i (by omega) x y

/-- **The chain of block systems.** Let `p 0, p 1, ⋯` have product `N`, where each `p l` with `l >
0` is the largest prime of `p 0 ⋯ p l`, and let `⟨r, s⟩`, `⟨r', s'⟩` be regular dihedral groups of
order `2 N` with the same sides. Given `DihedralStep` for the partial products, a conjugation inside
the group they generate makes the orbits of `r ^ cnt i` and of `r' ^ cnt i` equal for every `i`. -/
theorem exists_chain (hpr : ∀ i : Fin n, 0 < i.val → (p i).Prime)
    (hmax : ∀ l : Fin n, 0 < l.val → ∀ q : ℕ, q.Prime → q ∣ cnt p (l + 1) → q ≤ p l)
    (h0 : 0 < n) (hstep : ∀ i ≤ n, 1 < i → DihedralStep (cnt p i))
    {X : Type} [Finite X] {r s r' s' : Equiv.Perm X} (h : IsRegularDihedral (cnt p n) r s)
    (h' : IsRegularDihedral (cnt p n) r' s') (hside : ∀ x y, r.SameCycle x y ↔ r'.SameCycle x y) :
    ∃ g ∈ Subgroup.closure {r, s, r', s'}, ∀ i x y,
      (r ^ cnt p i).SameCycle x y ↔ ((g * r' * g⁻¹) ^ cnt p i).SameCycle x y := by
  refine exists_chain_of_top hpr hmax h0 (fun i hi => hstep i hi.le) h h' hside le_rfl ?_
    fun h1 => ?_
  · rw [Subgroup.closure_le]
    rintro x (rfl | rfl | rfl | rfl)
    · simpa using (h.mem_orbKeep 1).1
    · simpa using (h.mem_orbKeep 1).2
    · rw [SetLike.mem_coe, orbKeep_congr hside]; simpa using (h'.mem_orbKeep 1).1
    · rw [SetLike.mem_coe, orbKeep_congr hside]; simpa using (h'.mem_orbKeep 1).2
  · have hl0 : 0 < (⟨n - 1, by omega⟩ : Fin n).val := by simp only; omega
    have e : cnt p n = cnt p (n - 1) * p ⟨n - 1, by omega⟩ := by
      have h2 := cnt_succ (p := p) ⟨n - 1, by omega⟩
      rwa [show (⟨n - 1, by omega⟩ : Fin n).val + 1 = n from Nat.sub_add_cancel h0] at h2
    have h2 := hstep n le_rfl h1 _ _ _ _ _ h h' hside (p ⟨n - 1, by omega⟩) (hpr _ hl0)
      (e ▸ dvd_mul_left _ _) (fun q hq hd => hmax _ hl0 q hq (by
        rw [cnt_succ]; exact e ▸ hd))
    rwa [show cnt p n / p ⟨n - 1, by omega⟩ = cnt p (n - 1) by
      rw [e, Nat.mul_div_cancel _ (hpr _ hl0).pos]] at h2

end Chain

end OrbitCover.Squarefree
