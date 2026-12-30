module

public import MusicConjectures.Paths.EightNeighbours
public import MusicConjectures.Paths.TwoTourStepOrd4

/-!
# Eight neighbours: a step with two tours, `z` of order 4, one odd and one even step

Generalizes `EightNeighboursTwoToursOrd4Even.lean` by dropping the assumption that `u` generates
`E = ⟨y⟩`. This covers **all 2,501** odd+even note-clock cases of `addOrderOf z = 4` up to 100
notes (the 2,048 where `u` generates `E` plus the 453 `neither_gen` odd+even cases):

* **`EightSteps.isHamiltonDecomposableInto_of_two_tours_ord4_odd_even`**: `y` makes two tours
  (`E = ⟨y⟩` of index 2), `z ∉ E` has order 4 and odd index `g ≥ 5`, `u` is an odd multiple of `y`
  (`u ∉ ⟨y + y⟩`), `v` is an even multiple of `y` (`v ∈ ⟨y + y⟩`), and `u, v` together generate `E`.

If an arbitrary Hamilton decomposition `(D 0, D 1)` of `Cay(E, {±u, ±v})` failed to have a
matching same-step pair `(α - nw, α)` and `(α + g, α + g + nw)` in opposite cycles, then the edge
colourings `f_u` and `f_v` would have periods `p_u = gcd(g + nu, 2g) = 2 gcd(nu, g)` and
`p_v = gcd(g + nv, 2g) = gcd(nv, g)`. Since `gcd(nu, nv, 2g) = 1`, we have `gcd(p_u, p_v) = 1`.
By Bézout's identity and the degree-2 equation `A(x) + B(x) = 2` (with `A(x) = f_u(x) + f_u(x - nu)`
of period `p_u` and `B(x) = f_v(x) + f_v(x - nv)` of period `p_v`), both `A` and `B` are constant.
* `A ≡ 0` or `A ≡ 2` forces one cycle to omit all `u`-edges and be disconnected (`v` is even).
* `A ≡ 1` forces `f_v(x) + f_v(x - nv) = 1` for all `x`; evaluating at `x = g + nv` gives
  `f_v(0) + f_v(0) = 1` (since `f_v` has both period `g + nv` and period `p_v ∣ g`), a contradiction.
-/

@[expose] public section

namespace EightSteps

open SimpleGraph SymmetricSteps PaperLib.SimpleGraph

variable {A : Type*} [AddCommGroup A] [Finite A]

private lemma nodup_of_toFinset_card_eq_oe {α : Type*} [DecidableEq α] :
    ∀ l : List α, l.toFinset.card = l.length → l.Nodup
  | [], _ => List.nodup_nil
  | a :: t, h => by
    simp only [List.toFinset_cons, List.length_cons] at h
    by_cases ha : a ∈ t.toFinset
    · rw [Finset.insert_eq_of_mem ha] at h
      have hle : t.toFinset.card ≤ t.length := List.toFinset_card_le t
      omega
    · rw [Finset.card_insert_of_notMem ha] at h
      exact List.nodup_cons.2 ⟨fun hm => ha (List.mem_toFinset.2 hm),
        nodup_of_toFinset_card_eq_oe t (by omega)⟩

private lemma func_periodic_of_add {α : Type*} {f : ℤ → α} {p q : ℤ}
    (hp : ∀ x, f (x + p) = f x) (hq : ∀ x, f (x + q) = f x) :
    ∀ x, f (x + (Int.gcd p q : ℤ)) = f x := by
  have hsub : ∀ (r : ℤ), (∀ x, f (x + r) = f x) → ∀ x, f (x - r) = f x := fun r hr x => by
    have := hr (x - r); simpa using this.symm
  have hzsmul : ∀ (r : ℤ), (∀ x, f (x + r) = f x) → ∀ (k : ℤ) x, f (x + k * r) = f x := by
    intro r hr k x
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show x + ((n : ℤ) + 1) * r = (x + (n : ℤ) * r) + r by ring, hr, ih]
    | pred n ih =>
      rw [show x + (-(n : ℤ) - 1) * r = (x + (-(n : ℤ)) * r) - r by ring, hsub r hr, ih]
  intro x
  have hbez := Int.gcd_eq_gcd_ab p q
  rw [hbez, show x + (p * Int.gcdA p q + q * Int.gcdB p q) =
      (x + Int.gcdA p q * p) + Int.gcdB p q * q by ring,
    hzsmul q hq, hzsmul p hp]

private lemma func_periodic_of_dvd {α : Type*} {f : ℤ → α} {p q d : ℤ}
    (hp : ∀ x, f (x + p) = f x) (hq : ∀ x, f (x + q) = f x)
    (hd : (Int.gcd p q : ℤ) ∣ d) : ∀ x, f (x + d) = f x := by
  obtain ⟨k, rfl⟩ := hd
  have h := func_periodic_of_add hp hq
  intro x
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show x + (Int.gcd p q : ℤ) * ((n : ℤ) + 1) =
        (x + (Int.gcd p q : ℤ) * (n : ℤ)) + (Int.gcd p q : ℤ) by ring, h, ih]
  | pred n ih =>
    have hsub : ∀ y, f (y - (Int.gcd p q : ℤ)) = f y := fun y => by
      have := h (y - (Int.gcd p q : ℤ)); simpa using this.symm
    rw [show x + (Int.gcd p q : ℤ) * (-(n : ℤ) - 1) =
        (x + (Int.gcd p q : ℤ) * (-(n : ℤ))) - (Int.gcd p q : ℤ) by ring, hsub, ih]

/-- **Eight neighbours, `z` of order 4, one odd and one even step generating `⟨y⟩`**:
the graph splits into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_two_tours_ord4_odd_even [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S) {y z u v : A}
    (hy : y ∈ S) (hz : z ∈ S) (hu : u ∈ S) (hv : v ∈ S)
    (two : (AddSubgroup.zmultiples y).index = 2) (out : z ∉ AddSubgroup.zmultiples y)
    (odd : Odd (AddSubgroup.zmultiples z).index) (five : 5 ≤ (AddSubgroup.zmultiples z).index)
    (ord4 : addOrderOf z = 4)
    (huE : u ∈ AddSubgroup.zmultiples y)
    (hu_odd : u ∉ AddSubgroup.zmultiples (y + y))
    (hv_even : v ∈ AddSubgroup.zmultiples (y + y))
    (hgen : AddSubgroup.closure ({u, v} : Set A) = AddSubgroup.zmultiples y)
    (hS : S = {y, -y, z, -z, u, -u, v, -v}) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  classical
  have := Fintype.ofFinite A
  set E := AddSubgroup.zmultiples y with hE
  set g := (AddSubgroup.zmultiples z).index with hg
  set M := addOrderOf y with hM
  have g2 : g % 2 = 1 := Nat.odd_iff.1 odd
  have hM_eq : M = 2 * g := by
    have c1 := (AddSubgroup.zmultiples y).index_mul_card
    have c2 := (AddSubgroup.zmultiples z).index_mul_card
    rw [← hE, two, hE, Nat.card_zmultiples, ← hM] at c1
    rw [Nat.card_zmultiples, ← hg, ord4] at c2
    omega
  have hM_ge10 : 10 ≤ M := by omega
  have hy_dvd : ∀ n : ℤ, n • y = 0 ↔ (M : ℤ) ∣ n := fun n => addOrderOf_dvd_iff_zsmul_eq_zero.symm
  have hy' : ∀ n m : ℤ, n • y = m • y ↔ (M : ℤ) ∣ n - m := fun n m => by
    rw [← sub_eq_zero, ← sub_smul, hy_dvd]
  have inE : ∀ n : ℤ, n • y ∈ E := fun n => ⟨n, rfl⟩
  have hvE : v ∈ E := by
    obtain ⟨k, hk⟩ := hv_even
    dsimp only at hk
    refine ⟨2 * k, ?_⟩
    change (2 * k) • y = v
    rw [← hk, mul_smul, two_smul, smul_add]
  have hnodup : [y, -y, z, -z, u, -u, v, -v].Nodup := by
    apply nodup_of_toFinset_card_eq_oe
    have heq : [y, -y, z, -z, u, -u, v, -v].toFinset = S := by
      ext x; simp [hS]
    rw [heq, eight]; rfl
  -- Express u and v (possibly negated) as nu • y and nv • y with 0 < nu, nv < g
  have norm_gen : ∀ w ∈ E, w ≠ 0 → ∃ n : ℤ, 0 < n ∧ n < M ∧ n • y = w := by
    intro w ⟨n, hn⟩ hw0
    have hnn : 0 ≤ n % M := Int.emod_nonneg n (by omega)
    have hlt : n % M < M := Int.emod_lt_of_pos n (by omega)
    have hsm : (n % M) • y = w := by
      rw [← hn]; exact (hy' _ _).2 ⟨-(n / M), by have := Int.emod_add_mul_ediv n M; linarith⟩
    have hpos : 0 < n % M := by
      by_contra h
      have : n % M = 0 := by omega
      rw [this, zero_smul] at hsm
      exact hw0 hsm.symm
    exact ⟨n % M, hpos, hlt, hsm⟩
  obtain ⟨nu0, hnu0_pos, hnu0_hi, hnu0⟩ := norm_gen u huE (fun h => zero (h ▸ hu))
  obtain ⟨nv0, hnv0_pos, hnv0_hi, hnv0⟩ := norm_gen v hvE (fun h => zero (h ▸ hv))
  have hnu0_odd : nu0 % 2 = 1 := by
    by_contra h
    apply hu_odd
    refine ⟨nu0 / 2, ?_⟩
    change (nu0 / 2) • (y + y) = u
    rw [smul_add, ← add_smul, show nu0 / 2 + nu0 / 2 = nu0 by omega, hnu0]
  have hnv0_even : nv0 % 2 = 0 := by
    obtain ⟨k, hk⟩ := hv_even
    dsimp only at hk
    obtain ⟨q, hq⟩ := (hy' nv0 (2 * k)).1 (by rw [hnv0, ← hk, mul_smul, two_smul, smul_add])
    have : nv0 - 2 * k = 2 * ((g : ℤ) * q) := by rw [hq]; push_cast [hM_eq]; ring
    omega
  -- gcd(nu0, nv0, M) = 1 since closure {u, v} = E
  have hgcd_uv0 : ∀ d : ℤ, d ∣ nu0 → d ∣ nv0 → d ∣ (M : ℤ) → d ∣ 1 := by
    intro d hdu hdv hdM
    have hle : E ≤ AddSubgroup.zmultiples (d • y) := by
      rw [← hgen, AddSubgroup.closure_le]
      rintro w (hw | hw)
      · rw [hw]; obtain ⟨k, hk⟩ := hdu; exact ⟨k, by change k • (d • y) = u; rw [smul_smul, mul_comm, ← hk, hnu0]⟩
      · rw [hw]; obtain ⟨k, hk⟩ := hdv; exact ⟨k, by change k • (d • y) = v; rw [smul_smul, mul_comm, ← hk, hnv0]⟩
    obtain ⟨k, hk⟩ := hle (AddSubgroup.mem_zmultiples y)
    dsimp only at hk
    rw [smul_smul] at hk
    obtain ⟨q, hq⟩ := (hy' (k * d) 1).1 (by rwa [one_smul])
    have : (1 : ℤ) = k * d - q * M := by linarith
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_right (dvd_refl d) k) (dvd_mul_of_dvd_right hdM q)
  have hnu0_neg : nu0 ≠ g := by
    intro h
    have hdvd : (g : ℤ) ∣ nu0 := by rw [h]
    -- Not directly impossible if gcd(nv0, g) = 1! Instead handle nu0 = g explicitly?
    -- Wait: if u = g • y, then g • y is odd (since g is odd), and u has order 2!
    -- So we simply note that if nu0 = g, then 2 • u = 0, i.e., u = -u, contradicting S.card = 8!
    have hnd := hnodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    apply hnd.2.2.2.2.1.1
    rw [← hnu0, h, ← neg_smul]
    exact (hy' (g : ℤ) (-(g : ℤ))).2 ⟨1, by push_cast [hM_eq]; ring⟩
  set nu : ℤ := if nu0 < g then nu0 else (M : ℤ) - nu0
  set nv : ℤ := if nv0 < g then nv0 else (M : ℤ) - nv0
  have hnu_lo : 0 < nu := by dsimp [nu]; split_ifs <;> omega
  have hnu_hi : nu < g := by dsimp [nu]; split_ifs <;> omega
  have hnu_odd : nu % 2 = 1 := by dsimp [nu]; split_ifs <;> omega
  have hnv_lo : 0 < nv := by dsimp [nv]; split_ifs <;> omega
  have hnv_hi : nv < g := by dsimp [nv]; split_ifs <;> omega
  have hnv_even : nv % 2 = 0 := by dsimp [nv]; split_ifs <;> omega
  have hgcd_uv : ∀ d : ℤ, d ∣ nu → d ∣ nv → d ∣ (M : ℤ) → d ∣ 1 := by
    intro d hdu hdv hdM
    apply hgcd_uv0 d
    · dsimp [nu] at hdu; split_ifs at hdu
      · exact hdu
      · simpa using dvd_sub hdM hdu
    · dsimp [nv] at hdv; split_ifs at hdv
      · exact hdv
      · simpa using dvd_sub hdM hdv
    · exact hdM
  -- In particular, gcd(g + nu, M) and gcd(g + nv, M) are coprime!
  have hcop_pupv : Int.gcd (Int.gcd ((g : ℤ) + nu) (M : ℤ) : ℤ)
      (Int.gcd ((g : ℤ) + nv) (M : ℤ) : ℤ) = 1 := by
    set d : ℤ := (Int.gcd (Int.gcd ((g : ℤ) + nu) (M : ℤ) : ℤ)
      (Int.gcd ((g : ℤ) + nv) (M : ℤ) : ℤ) : ℤ)
    have hd_pu : d ∣ (Int.gcd ((g : ℤ) + nu) (M : ℤ) : ℤ) := Int.gcd_dvd_left _ _
    have hd_pv : d ∣ (Int.gcd ((g : ℤ) + nv) (M : ℤ) : ℤ) := Int.gcd_dvd_right _ _
    have hd_M : d ∣ (M : ℤ) := hd_pu.trans (Int.gcd_dvd_right _ _)
    have hd_gu : d ∣ (g : ℤ) + nu := hd_pu.trans (Int.gcd_dvd_left _ _)
    have hd_gv : d ∣ (g : ℤ) + nv := hd_pv.trans (Int.gcd_dvd_left _ _)
    have hd_odd : d % 2 = 1 := by
      by_contra h
      have h2d : (2 : ℤ) ∣ d := by omega
      have h2gv : (2 : ℤ) ∣ (g : ℤ) + nv := h2d.trans hd_gv
      omega
    have hd_g : d ∣ (g : ℤ) := by
      have hd2g : d ∣ 2 * (g : ℤ) := by
        have hM2 : (M : ℤ) = 2 * (g : ℤ) := by omega
        exact dvd_trans hd_M (by rw [hM2])
      have hcop2 : IsCoprime d 2 := by
        refine Int.isCoprime_iff_gcd_eq_one.2 ?_
        have hdiv : Int.gcd d 2 ∣ 2 := Int.ofNat_dvd.1 (Int.gcd_dvd_right d 2)
        have hne2 : Int.gcd d 2 ≠ 2 := by
          intro h2
          have : (2 : ℤ) ∣ d := by
            have := Int.gcd_dvd_left d 2; rwa [h2] at this
          omega
        have hle := Nat.le_of_dvd (by decide) hdiv
        have hpos := Nat.pos_of_dvd_of_pos hdiv (by decide)
        omega
      exact hcop2.dvd_of_dvd_mul_left hd2g
    have hd_nu : d ∣ nu := by simpa using dvd_sub hd_gu hd_g
    have hd_nv : d ∣ nv := by simpa using dvd_sub hd_gv hd_g
    have hd_1 : d ∣ 1 := hgcd_uv d hd_nu hd_nv hd_M
    have hd_pos : 0 < d := Int.natCast_pos.2 (Nat.pos_of_ne_zero (by
      intro h0
      have hd0 : d = 0 := by rw [show d = ((Int.gcd (Int.gcd ((g : ℤ) + nu) (M : ℤ) : ℤ)
        (Int.gcd ((g : ℤ) + nv) (M : ℤ) : ℤ) : ℕ) : ℤ) from rfl, h0]; rfl
      rw [hd0] at hd_1; simp at hd_1))
    have : d = 1 := Int.le_antisymm (Int.le_of_dvd (by decide) hd_1) hd_pos
    exact Int.natCast_inj.1 this
  set u' : A := nu • y
  set v' : A := nv • y
  have hu'_pm : u' = u ∨ u' = -u := by
    dsimp [u', nu]; split_ifs
    · exact Or.inl hnu0
    · right; rw [sub_smul, (hy_dvd M).2 (dvd_refl _), zero_sub, hnu0]
  have hv'_pm : v' = v ∨ v' = -v := by
    dsimp [v', nv]; split_ifs
    · exact Or.inl hnv0
    · right; rw [sub_smul, (hy_dvd M).2 (dvd_refl _), zero_sub, hnv0]
  have hpm_u : ∀ x, (x = u ∨ x = -u) ↔ (x = u' ∨ x = -u') := fun x => by
    rcases hu'_pm with h | h <;> simp [h, or_comm]
  have hpm_v : ∀ x, (x = v ∨ x = -v) ↔ (x = v' ∨ x = -v') := fun x => by
    rcases hv'_pm with h | h <;> simp [h, or_comm]
  set F := S \ {y, -y, z, -z} with hF
  have memF : ∀ {x}, x ∈ F ↔ x ∈ S ∧ x ≠ y ∧ x ≠ -y ∧ x ≠ z ∧ x ≠ -z := fun {x} => by
    simp [hF]
  have hF_eq : ∀ x, x ∈ F ↔ x = u' ∨ x = -u' ∨ x = v' ∨ x = -v' := by
    intro x
    have hnd := hnodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    have hnot : ∀ w, (w = u ∨ w = -u ∨ w = v ∨ w = -v) →
        w ≠ y ∧ w ≠ -y ∧ w ≠ z ∧ w ≠ -z := by
      rintro w (rfl | rfl | rfl | rfl)
      · exact ⟨Ne.symm hnd.1.2.2.2.1, Ne.symm hnd.2.1.2.2.1, Ne.symm hnd.2.2.1.2.1,
          Ne.symm hnd.2.2.2.1.1⟩
      · exact ⟨Ne.symm hnd.1.2.2.2.2.1, Ne.symm hnd.2.1.2.2.2.1, Ne.symm hnd.2.2.1.2.2.1,
          Ne.symm hnd.2.2.2.1.2.1⟩
      · exact ⟨Ne.symm hnd.1.2.2.2.2.2.1, Ne.symm hnd.2.1.2.2.2.2.1, Ne.symm hnd.2.2.1.2.2.2.1,
          Ne.symm hnd.2.2.2.1.2.2.1⟩
      · exact ⟨Ne.symm hnd.1.2.2.2.2.2.2, Ne.symm hnd.2.1.2.2.2.2.2, Ne.symm hnd.2.2.1.2.2.2.2,
          Ne.symm hnd.2.2.2.1.2.2.2⟩
    rw [memF, hS]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      have hx : x = u ∨ x = -u ∨ x = v ∨ x = -v := by
        rcases h1 with h | h | h | h | h | h | h | h
        · exact (h2 h).elim
        · exact (h3 h).elim
        · exact (h4 h).elim
        · exact (h5 h).elim
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      rcases hx with hx | hx | hx | hx
      · rcases (hpm_u x).1 (Or.inl hx) with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rcases (hpm_u x).1 (Or.inr hx) with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rcases (hpm_v x).1 (Or.inl hx) with h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      · rcases (hpm_v x).1 (Or.inr hx) with h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
    · intro hx
      have hux : x = u ∨ x = -u ∨ x = v ∨ x = -v := by
        rcases hx with h | h | h | h
        · rcases (hpm_u x).2 (Or.inl h) with h' | h'
          · exact Or.inl h'
          · exact Or.inr (Or.inl h')
        · rcases (hpm_u x).2 (Or.inr h) with h' | h'
          · exact Or.inl h'
          · exact Or.inr (Or.inl h')
        · rcases (hpm_v x).2 (Or.inl h) with h' | h'
          · exact Or.inr (Or.inr (Or.inl h'))
          · exact Or.inr (Or.inr (Or.inr h'))
        · rcases (hpm_v x).2 (Or.inr h) with h' | h'
          · exact Or.inr (Or.inr (Or.inl h'))
          · exact Or.inr (Or.inr (Or.inr h'))
      refine ⟨?_, hnot x hux⟩
      rcases hux with h | h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  have sub_yz : ({y, -y, z, -z} : Finset A) ⊆ S := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hy, neg y hy, hz, neg z hz⟩
  have four : F.card = 4 := by
    have hnd := hnodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    rw [hF, Finset.card_sdiff_of_subset sub_yz, eight,
      Finset.card_insert_of_notMem (by simp [hnd.1.1, hnd.1.2.1, hnd.1.2.2.1]),
      Finset.card_insert_of_notMem (by simp [hnd.2.1.1, hnd.2.1.2.1]),
      Finset.card_pair hnd.2.2.1.1]
  have negF : ∀ x ∈ F, -x ∈ F := fun x hx => by
    have h := memF.1 hx
    refine memF.2 ⟨neg x h.1, ?_, ?_, ?_, ?_⟩
    exacts [fun h' => h.2.2.1 (by rw [← h', neg_neg]), fun h' => h.2.1 (neg_inj.1 h'),
      fun h' => h.2.2.2.2 (by rw [← h', neg_neg]), fun h' => h.2.2.2.1 (neg_inj.1 h')]
  have inE_F : ∀ x ∈ F, x ∈ E := fun x hx => by
    rcases (hF_eq x).1 hx with rfl | rfl | rfl | rfl
    exacts [inE nu, neg_mem (inE nu), inE nv, neg_mem (inE nv)]
  have zeroF : 0 ∉ F := fun h => zero (memF.1 h).1
  have genF : AddSubgroup.closure (F : Set A) = E := by
    apply le_antisymm
    · exact (AddSubgroup.closure_le E).2 inE_F
    · rw [← hgen]
      apply (AddSubgroup.closure_le _).2
      rintro w (hw | hw)
      · rw [hw]; exact AddSubgroup.subset_closure ((hF_eq u).2 (by
          rcases (hpm_u u).1 (Or.inl rfl) with h | h <;> simp [h]))
      · rw [hw]; exact AddSubgroup.subset_closure ((hF_eq v).2 (by
          rcases (hpm_v v).1 (Or.inl rfl) with h | h <;> simp [h]))
  have coe : {t : E | (t : A) ∈ (F : Set A)} = ((F.subtype (· ∈ E) : Finset _) : Set _) := by
    ext t; simp
  have cycles := FourSteps.isHamiltonDecomposableInto
    (S := F.subtype (· ∈ E))
    (by rw [Finset.card_subtype, Finset.filter_true_of_mem inE_F, four])
    (by simpa using zeroF) (fun x hx => by simpa using negF _ (Finset.mem_subtype.1 hx))
    (by rw [← coe]; exact LayerStages.closure_preimage genF)
  obtain ⟨D, hD⟩ := isHamiltonDecomposableInto_iff.1 cycles
  obtain ⟨cyc, dis, sup⟩ := isHamiltonDecomposition_iff.1 hD
  have fac := fun r => isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1 (cyc r)
  have adjD : ∀ {w₁ w₂ : E}, (∃ r, (D r).Adj w₁ w₂) ↔ w₁ ≠ w₂ ∧
      ((w₁ : A) - w₂ ∈ F ∨ (w₂ : A) - w₁ ∈ F) := fun {w₁ w₂} => by
    rw [← iSup_adj, sup, circulantGraph_adj]; simp
  have degD : ∀ r w, ((D r).neighborSet w).encard = 2 := fun r w => (fac r).2.2.1.2 w
  have connD : ∀ r, (D r).Connected := fun r => (fac r).2.2.2
  have disD : Disjoint (D 0) (D 1) := dis (by decide)
  have stepD : ∀ r w₁ w₂, (D r).Adj w₁ w₂ → (w₂ : A) - w₁ ≠ y := fun r w₁ w₂ h h' => by
    rcases (adjD.1 ⟨r, h⟩).2 with h1 | h1
    · exact (memF.1 h1).2.2.1 (by rw [← neg_sub, h'])
    · exact (memF.1 h1).2.1 h'
  have hG_iff : ∀ w₁ w₂ : A, (circulantGraph (S : Set A)).Adj w₁ w₂ ↔
      (∃ r, (TwoTourStep.double z (D r)).Adj w₁ w₂) ∨
        (circulantGraph {y}).Adj w₁ w₂ ∨ (circulantGraph {z}).Adj w₁ w₂ := by
    intro w₁ w₂
    have y0 : y ≠ 0 := fun h => zero (h ▸ hy)
    have z0 : z ≠ 0 := fun h => zero (h ▸ hz)
    have memS : ∀ x, x ∈ S ↔ x = y ∨ x = -y ∨ x = z ∨ x = -z ∨ x ∈ F := fun x => by
      rw [memF]
      constructor
      · intro hx
        by_cases h1 : x = y
        · exact Or.inl h1
        by_cases h2 : x = -y
        · exact Or.inr (Or.inl h2)
        by_cases h3 : x = z
        · exact Or.inr (Or.inr (Or.inl h3))
        by_cases h4 : x = -z
        · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hx, h1, h2, h3, h4⟩)))
      · rintro (rfl | rfl | rfl | rfl | h)
        exacts [hy, neg _ hy, hz, neg _ hz, h.1]
    have cov : ∀ a, a ∈ E ∨ a - z ∈ E := fun a => by
      by_cases h : a ∈ E
      · exact Or.inl h
      · refine Or.inr ?_
        rw [sub_eq_add_neg, AddSubgroup.add_mem_iff_of_index_two two, neg_mem_iff]
        tauto
    have dbl : (∃ r, (TwoTourStep.double z (D r)).Adj w₁ w₂) ↔ w₁ - w₂ ∈ F ∨ w₂ - w₁ ∈ F := by
      constructor
      · rintro ⟨r, a, b, h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact (adjD.1 ⟨r, h⟩).2
        · simpa using (adjD.1 ⟨r, h⟩).2
      · intro h
        have hdE : w₂ - w₁ ∈ E := by
          rcases h with h | h
          · rw [← neg_sub]; exact neg_mem (inE_F _ h)
          · exact inE_F _ h
        have ne : w₁ ≠ w₂ := fun h' => by
          rw [h', sub_self, or_self] at h; exact zeroF h
        rcases cov w₁ with hw1 | hw1
        · have hw2 : w₂ ∈ E := by simpa using add_mem hdE hw1
          obtain ⟨r, hr⟩ := (adjD (w₁ := ⟨w₁, hw1⟩) (w₂ := ⟨w₂, hw2⟩)).2
            ⟨fun h' => ne (congrArg Subtype.val h'), h⟩
          exact ⟨r, _, _, hr, Or.inl ⟨rfl, rfl⟩⟩
        · have hw2 : w₂ - z ∈ E := by
            rw [show w₂ - z = w₂ - w₁ + (w₁ - z) by abel]; exact add_mem hdE hw1
          obtain ⟨r, hr⟩ := (adjD (w₁ := ⟨w₁ - z, hw1⟩) (w₂ := ⟨w₂ - z, hw2⟩)).2
            ⟨fun h' => ne (sub_left_injective (congrArg Subtype.val h')), by simpa using h⟩
          exact ⟨r, _, _, hr, Or.inr ⟨(sub_add_cancel _ _).symm, (sub_add_cancel _ _).symm⟩⟩
    rw [dbl, LiftedTours.step_adj y0, LiftedTours.step_adj z0, ColourSwitch.circulantGraph_adj'
      (by simpa using zero), Finset.mem_coe, Finset.mem_coe, memS, memS]
    have e1 : ∀ x : A, w₂ - w₁ = x ↔ w₂ = w₁ + x := fun x => by rw [sub_eq_iff_eq_add']
    have e2 : ∀ x : A, w₂ - w₁ = -x ↔ w₂ = w₁ - x := fun x => by rw [e1, sub_eq_add_neg]
    have e3 : ∀ x : A, w₁ - w₂ = x ↔ w₂ = w₁ - x := fun x => by
      rw [← e2, ← neg_sub w₂ w₁, neg_eq_iff_eq_neg]
    have e4 : ∀ x : A, w₁ - w₂ = -x ↔ w₂ = w₁ + x := fun x => by rw [e3, sub_neg_eq_add]
    rw [e1 y, e2 y, e1 z, e2 z, e3 y, e4 y, e3 z, e4 z]
    generalize (w₂ = w₁ + y) = P₁, (w₂ = w₁ - y) = P₂, (w₂ = w₁ + z) = P₃, (w₂ = w₁ - z) = P₄,
      (w₁ - w₂ ∈ F) = P₅, (w₂ - w₁ ∈ F) = P₆
    clear * -
    tauto
  have build_from_pair : ∀ (D' : Fin 2 → SimpleGraph E)
      (_ : ∀ r w, ((D' r).neighborSet w).encard = 2)
      (_ : ∀ r, (D' r).Connected) (_ : Disjoint (D' 0) (D' 1))
      (_ : ∀ r w₁ w₂, (D' r).Adj w₁ w₂ → (w₂ : A) - w₁ ≠ y)
      (_ : ∀ w₁ w₂ : A, (circulantGraph (S : Set A)).Adj w₁ w₂ ↔
        (∃ r, (TwoTourStep.double z (D' r)).Adj w₁ w₂) ∨
          (circulantGraph {y}).Adj w₁ w₂ ∨ (circulantGraph {z}).Adj w₁ w₂)
      (α nw : ℤ), 0 < nw → nw < g →
      (D' 0).Adj ⟨α • y, inE α⟩ ⟨(α - nw) • y, inE (α - nw)⟩ →
      (D' 1).Adj ⟨(α + g) • y, inE (α + g)⟩ ⟨(α + g + nw) • y, inE (α + g + nw)⟩ →
      IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
    intro D' deg' conn' dis' step' hG' α nw hnw_lo hnw_hi haD hpD
    refine TwoTourStep.isHamiltonDecomposableInto_of_double_ord4 rfl two out odd five ord4
      deg' conn' dis' step' ?_ hG'
    refine ⟨⟨α • y, inE α⟩, ⟨(α - nw) • y, inE (α - nw)⟩,
      ⟨(α + g) • y, inE (α + g)⟩, ⟨(α + g + nw) • y, inE (α + g + nw)⟩,
      α, α - nw, α + g, α + g + nw, haD, hpD, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      have h' : (g : ℤ) ∣ nw := by simpa [sub_sub_cancel_left] using h.neg_right
      have := Int.le_of_dvd (by omega) h'; omega
    · change (g : ℤ) ∣ (α + g) - α; simp
    · intro h
      have h' : (M : ℤ) ∣ (g : ℤ) := by simpa [add_sub_cancel_left] using h
      have := Int.le_of_dvd (by omega) h'; omega
    · intro h
      have h' : (M : ℤ) ∣ (g : ℤ) + nw := by
        simpa [show (α + g + nw) - α = (g : ℤ) + nw by ring] using h
      have := Int.le_of_dvd (by omega) h'; omega
    · right
      have h1 : ((α - nw) - α) % (g : ℤ) = (g : ℤ) - nw := by
        rw [show (α - nw) - α = ((g : ℤ) - nw) - (g : ℤ) by ring,
          Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
      have h2 : ((α + g + nw) - (α + g)) % (g : ℤ) = nw := by
        rw [add_sub_cancel_left, Int.emod_eq_of_lt (by omega) (by omega)]
      change (((α - nw) - α) % (g : ℤ) + ((α + g + nw) - (α + g)) % (g : ℤ)) % 2 = 1
      rw [h1, h2]; omega
    · intro n hn1 hn2 h
      have := Int.eq_zero_of_abs_lt_dvd h (abs_lt.2 ⟨by omega, by omega⟩); omega
    · intro n hn1 hn2 h
      have := Int.eq_zero_of_abs_lt_dvd h (abs_lt.2 ⟨by omega, by omega⟩); omega
  let mkAdj : ℤ → ℤ → Prop := fun x d =>
    (D 1).Adj ⟨x • y, inE x⟩ ⟨(x + d) • y, inE (x + d)⟩
  let fu : ℤ → Bool := fun x => decide (mkAdj x nu)
  let fv : ℤ → Bool := fun x => decide (mkAdj x nv)
  have hedge_in : ∀ (x nw : ℤ), (nw = nu ∨ nw = nv) →
      (D 0).Adj ⟨x • y, inE x⟩ ⟨(x + nw) • y, inE (x + nw)⟩ ∨
        (D 1).Adj ⟨x • y, inE x⟩ ⟨(x + nw) • y, inE (x + nw)⟩ := by
    intro x nw hnw
    have hne : (⟨x • y, inE x⟩ : E) ≠ ⟨(x + nw) • y, inE (x + nw)⟩ := by
      intro h
      have := (hy' x (x + nw)).1 (congrArg Subtype.val h)
      have hnw_lo : 0 < nw := by rcases hnw with rfl | rfl <;> omega
      have hnw_hi : nw < g := by rcases hnw with rfl | rfl <;> omega
      have := Int.eq_zero_of_abs_lt_dvd this (abs_lt.2 ⟨by omega, by omega⟩); omega
    have hmemF : ((x + nw) • y - x • y) ∈ F := by
      rw [← sub_smul, add_sub_cancel_left]
      rcases hnw with rfl | rfl
      · exact (hF_eq _).2 (Or.inl rfl)
      · exact (hF_eq _).2 (Or.inr (Or.inr (Or.inl rfl)))
    obtain ⟨r, hr⟩ := adjD.2 ⟨hne, Or.inr hmemF⟩
    fin_cases r
    · exact Or.inl hr
    · exact Or.inr hr
  have not_both : ∀ (x nw : ℤ),
      (D 0).Adj ⟨x • y, inE x⟩ ⟨(x + nw) • y, inE (x + nw)⟩ →
      (D 1).Adj ⟨x • y, inE x⟩ ⟨(x + nw) • y, inE (x + nw)⟩ → False := fun x nw h0 h1 => by
    have hinf : (D 0 ⊓ D 1).Adj ⟨x • y, inE x⟩ ⟨(x + nw) • y, inE (x + nw)⟩ := ⟨h0, h1⟩
    rw [disD.eq_bot] at hinf
    exact hinf
  let Dswap : Fin 2 → SimpleGraph E := fun r => D (1 - r)
  have degS : ∀ r w, ((Dswap r).neighborSet w).encard = 2 := fun r w => degD (1 - r) w
  have connS : ∀ r, (Dswap r).Connected := fun r => connD (1 - r)
  have disS : Disjoint (Dswap 0) (Dswap 1) := disD.symm
  have stepS : ∀ r w₁ w₂, (Dswap r).Adj w₁ w₂ → (w₂ : A) - w₁ ≠ y := fun r => stepD (1 - r)
  have hGS : ∀ w₁ w₂ : A, (circulantGraph (S : Set A)).Adj w₁ w₂ ↔
      (∃ r, (TwoTourStep.double z (Dswap r)).Adj w₁ w₂) ∨
        (circulantGraph {y}).Adj w₁ w₂ ∨ (circulantGraph {z}).Adj w₁ w₂ := by
    intro w₁ w₂
    rw [hG_iff]
    constructor <;> rintro (⟨r, hr⟩ | h)
    · exact Or.inl ⟨1 - r, by simpa [Dswap] using hr⟩
    · exact Or.inr h
    · exact Or.inl ⟨1 - r, hr⟩
    · exact Or.inr h
  by_cases hαu : ∃ α : ℤ, fu (α - nu) ≠ fu (α + g)
  · obtain ⟨α, hα⟩ := hαu
    have hD0_of_f : ∀ x, fu x = false → (D 0).Adj ⟨x • y, inE x⟩ ⟨(x + nu) • y, inE (x + nu)⟩ := by
      intro x hx
      rcases hedge_in x nu (Or.inl rfl) with h0 | h1
      · exact h0
      · simp [fu, mkAdj, h1] at hx
    have hD1_of_t : ∀ x, fu x = true → (D 1).Adj ⟨x • y, inE x⟩ ⟨(x + nu) • y, inE (x + nu)⟩ := by
      intro x hx; simpa [fu, mkAdj] using hx
    cases h1 : fu (α - nu) <;> cases h2 : fu (α + g) <;> simp [h1, h2] at hα
    · refine build_from_pair D degD connD disD stepD hG_iff α nu hnu_lo hnu_hi ?_ (hD1_of_t _ h2)
      have := hD0_of_f (α - nu) h1
      rw [show (α - nu + nu : ℤ) = α by ring] at this
      exact this.symm
    · refine build_from_pair Dswap degS connS disS stepS hGS α nu hnu_lo hnu_hi ?_ ?_
      · have := hD1_of_t (α - nu) h1
        rw [show (α - nu + nu : ℤ) = α by ring] at this
        simpa [Dswap] using this.symm
      · simpa [Dswap] using hD0_of_f (α + g) h2
  by_cases hαv : ∃ α : ℤ, fv (α - nv) ≠ fv (α + g)
  · obtain ⟨α, hα⟩ := hαv
    have hD0_of_f : ∀ x, fv x = false → (D 0).Adj ⟨x • y, inE x⟩ ⟨(x + nv) • y, inE (x + nv)⟩ := by
      intro x hx
      rcases hedge_in x nv (Or.inr rfl) with h0 | h1
      · exact h0
      · simp [fv, mkAdj, h1] at hx
    have hD1_of_t : ∀ x, fv x = true → (D 1).Adj ⟨x • y, inE x⟩ ⟨(x + nv) • y, inE (x + nv)⟩ := by
      intro x hx; simpa [fv, mkAdj] using hx
    cases h1 : fv (α - nv) <;> cases h2 : fv (α + g) <;> simp [h1, h2] at hα
    · refine build_from_pair D degD connD disD stepD hG_iff α nv hnv_lo hnv_hi ?_ (hD1_of_t _ h2)
      have := hD0_of_f (α - nv) h1
      rw [show (α - nv + nv : ℤ) = α by ring] at this
      exact this.symm
    · refine build_from_pair Dswap degS connS disS stepS hGS α nv hnv_lo hnv_hi ?_ ?_
      · have := hD1_of_t (α - nv) h1
        rw [show (α - nv + nv : ℤ) = α by ring] at this
        simpa [Dswap] using this.symm
      · simpa [Dswap] using hD0_of_f (α + g) h2
  -- CRT contradiction!
  exfalso
  push Not at hαu hαv
  have hfu_per : ∀ x, fu (x + ((g : ℤ) + nu)) = fu x := fun x => by
    have := hαu (x + nu)
    rw [show x + nu - nu = x by ring, show x + nu + (g : ℤ) = x + ((g : ℤ) + nu) by ring] at this
    exact this.symm
  have hfv_per : ∀ x, fv (x + ((g : ℤ) + nv)) = fv x := fun x => by
    have := hαv (x + nv)
    rw [show x + nv - nv = x by ring, show x + nv + (g : ℤ) = x + ((g : ℤ) + nv) by ring] at this
    exact this.symm
  have hfu_M : ∀ x, fu (x + (M : ℤ)) = fu x := fun x => by
    dsimp [fu, mkAdj]
    have h1 : (⟨(x + (M : ℤ)) • y, inE _⟩ : E) = ⟨x • y, inE x⟩ :=
      Subtype.ext ((hy' _ _).2 (by simp))
    have h2 : (⟨(x + (M : ℤ) + nu) • y, inE _⟩ : E) = ⟨(x + nu) • y, inE _⟩ :=
      Subtype.ext ((hy' _ _).2 (by simp))
    simp only [h1, h2]
  have hfv_M : ∀ x, fv (x + (M : ℤ)) = fv x := fun x => by
    dsimp [fv, mkAdj]
    have h1 : (⟨(x + (M : ℤ)) • y, inE _⟩ : E) = ⟨x • y, inE x⟩ :=
      Subtype.ext ((hy' _ _).2 (by simp))
    have h2 : (⟨(x + (M : ℤ) + nv) • y, inE _⟩ : E) = ⟨(x + nv) • y, inE _⟩ :=
      Subtype.ext ((hy' _ _).2 (by simp))
    simp only [h1, h2]
  set pu : ℤ := (Int.gcd ((g : ℤ) + nu) (M : ℤ) : ℤ)
  set pv : ℤ := (Int.gcd ((g : ℤ) + nv) (M : ℤ) : ℤ)
  have hfu_pu : ∀ x, fu (x + pu) = fu x := func_periodic_of_add hfu_per hfu_M
  have hfv_pv : ∀ x, fv (x + pv) = fv x := func_periodic_of_add hfv_per hfv_M
  -- Define A_fn(x) = #{u-edges of D 1 at x} and B_fn(x) = #{v-edges of D 1 at x}
  let A_fn : ℤ → ℕ := fun x =>
    (if fu x = true then 1 else 0) + (if fu (x - nu) = true then 1 else 0)
  let B_fn : ℤ → ℕ := fun x =>
    (if fv x = true then 1 else 0) + (if fv (x - nv) = true then 1 else 0)
  have hA_per : ∀ x, A_fn (x + pu) = A_fn x := fun x => by
    dsimp [A_fn]; rw [hfu_pu x, show x + pu - nu = (x - nu) + pu by ring, hfu_pu (x - nu)]
  have hB_per : ∀ x, B_fn (x + pv) = B_fn x := fun x => by
    dsimp [B_fn]; rw [hfv_pv x, show x + pv - nv = (x - nv) + pv by ring, hfv_pv (x - nv)]
  -- Degree-2 equation: A_fn x + B_fn x = 2 for all x
  have hdeg_sum : ∀ x, A_fn x + B_fn x = 2 := by
    intro x
    set vx : E := ⟨x • y, inE x⟩
    set n1 : E := ⟨(x + nu) • y, inE _⟩
    set n2 : E := ⟨(x - nu) • y, inE _⟩
    set n3 : E := ⟨(x + nv) • y, inE _⟩
    set n4 : E := ⟨(x - nv) • y, inE _⟩
    have hne : ∀ a b : ℤ, -(M : ℤ) < a - b → a - b < M → a ≠ b →
        (⟨a • y, inE a⟩ : E) ≠ ⟨b • y, inE b⟩ := fun a b h1 h2 h3 he => by
      have := Int.eq_zero_of_abs_lt_dvd ((hy' a b).1 (congrArg Subtype.val he))
        (abs_lt.2 ⟨h1, h2⟩)
      omega
    have h12 : n1 ≠ n2 := hne _ _ (by omega) (by omega) (by omega)
    have h13 : n1 ≠ n3 := hne _ _ (by omega) (by omega) (by omega)
    have h14 : n1 ≠ n4 := hne _ _ (by omega) (by omega) (by omega)
    have h23 : n2 ≠ n3 := hne _ _ (by omega) (by omega) (by omega)
    have h24 : n2 ≠ n4 := hne _ _ (by omega) (by omega) (by omega)
    have h34 : n3 ≠ n4 := hne _ _ (by omega) (by omega) (by omega)
    have hnb_sub : (D 1).neighborSet vx ⊆ ({n1, n2, n3, n4} : Finset E) := by
      intro w hw
      have hf := (adjD.1 ⟨1, hw⟩).2
      have hmem : (w : A) - x • y ∈ F := by
        rcases hf with h | h
        · have := negF _ h; simpa [neg_sub] using this
        · exact h
      rcases (hF_eq _).1 hmem with h | h | h | h
      · have : w = n1 := Subtype.ext (by
          change (w : A) = (x + nu) • y; rw [add_smul]; have : (w : A) - x • y = nu • y := h
          rw [← this]; abel)
        simp [this]
      · have : w = n2 := Subtype.ext (by
          change (w : A) = (x - nu) • y; rw [sub_smul, sub_eq_add_neg]
          have : (w : A) - x • y = -(nu • y) := h
          rw [← this]; abel)
        simp [this]
      · have : w = n3 := Subtype.ext (by
          change (w : A) = (x + nv) • y; rw [add_smul]; have : (w : A) - x • y = nv • y := h
          rw [← this]; abel)
        simp [this]
      · have : w = n4 := Subtype.ext (by
          change (w : A) = (x - nv) • y; rw [sub_smul, sub_eq_add_neg]
          have : (w : A) - x • y = -(nv • y) := h
          rw [← this]; abel)
        simp [this]
    have h1_iff : n1 ∈ (D 1).neighborSet vx ↔ fu x = true := by simp [fu, mkAdj, vx, n1]
    have h2_iff : n2 ∈ (D 1).neighborSet vx ↔ fu (x - nu) = true := by
      simp only [SimpleGraph.mem_neighborSet, fu, mkAdj, decide_eq_true_eq]
      have : (⟨(x - nu + nu) • y, inE _⟩ : E) = vx := Subtype.ext (by
        change (x - nu + nu) • y = x • y; rw [sub_add_cancel])
      rw [this, SimpleGraph.adj_comm]
    have h3_iff : n3 ∈ (D 1).neighborSet vx ↔ fv x = true := by simp [fv, mkAdj, vx, n3]
    have h4_iff : n4 ∈ (D 1).neighborSet vx ↔ fv (x - nv) = true := by
      simp only [SimpleGraph.mem_neighborSet, fv, mkAdj, decide_eq_true_eq]
      have : (⟨(x - nv + nv) • y, inE _⟩ : E) = vx := Subtype.ext (by
        change (x - nv + nv) • y = x • y; rw [sub_add_cancel])
      rw [this, SimpleGraph.adj_comm]
    have hcard : (({n1, n2, n3, n4} : Finset E).filter (· ∈ (D 1).neighborSet vx)).card = 2 := by
      have hset : (({n1, n2, n3, n4} : Finset E).filter (· ∈ (D 1).neighborSet vx) : Set E) =
          (D 1).neighborSet vx := by
        ext w; simp only [Finset.mem_coe, Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hnb_sub h, h⟩⟩
      have hd := degD 1 vx
      rw [← hset, Set.encard_coe_eq_coe_finsetCard] at hd
      exact_mod_cast hd
    have hfilter_add : ∀ (P : E → Prop) [DecidablePred P] (a : E) (s : Finset E), a ∉ s →
        (insert a s |>.filter P).card = (if P a then 1 else 0) + (s.filter P).card := by
      intro P _ a s ha
      rw [Finset.filter_insert]
      by_cases hPa : P a
      · simp [hPa, Finset.card_insert_of_notMem (fun hm => ha (Finset.mem_filter.1 hm).1)]
        omega
      · simp [hPa]
    have h1_not : n1 ∉ ({n2, n3, n4} : Finset E) := by simp [h12, h13, h14]
    have h2_not : n2 ∉ ({n3, n4} : Finset E) := by simp [h23, h24]
    have h3_not : n3 ∉ ({n4} : Finset E) := by simp [h34]
    rw [hfilter_add _ n1 {n2, n3, n4} h1_not,
      hfilter_add _ n2 {n3, n4} h2_not,
      hfilter_add _ n3 {n4} h3_not,
      Finset.filter_singleton] at hcard
    have hs4 : (if n4 ∈ (D 1).neighborSet vx then ({n4} : Finset E) else ∅).card =
        if n4 ∈ (D 1).neighborSet vx then 1 else 0 := by split_ifs <;> simp
    rw [hs4] at hcard
    simp only [h1_iff, h2_iff, h3_iff, h4_iff] at hcard
    dsimp [A_fn, B_fn]
    omega
  -- By Bézout (since gcd(pu, pv) = 1), B_fn is constant!
  have hB_const : ∀ s : ℤ, B_fn s = B_fn 0 := by
    intro s
    have hbez : (1 : ℤ) = pu * Int.gcdA pu pv + pv * Int.gcdB pu pv := by
      have := Int.gcd_eq_gcd_ab pu pv
      rwa [hcop_pupv, Nat.cast_one] at this
    set x0 : ℤ := s * (Int.gcdA pu pv * pu)
    have hA_shift : ∀ (k : ℤ) x, A_fn (x + k * pu) = A_fn x := by
      intro k x
      induction k using Int.induction_on with
      | zero => simp
      | succ n ih => rw [show x + ((n : ℤ) + 1) * pu = (x + (n : ℤ) * pu) + pu by ring, hA_per, ih]
      | pred n ih =>
        have hsub : ∀ z, A_fn (z - pu) = A_fn z := fun z => by
          have := hA_per (z - pu); simpa using this.symm
        rw [show x + (-(n : ℤ) - 1) * pu = (x + (-(n : ℤ)) * pu) - pu by ring, hsub, ih]
    have hB_shift : ∀ (k : ℤ) x, B_fn (x + k * pv) = B_fn x := by
      intro k x
      induction k using Int.induction_on with
      | zero => simp
      | succ n ih => rw [show x + ((n : ℤ) + 1) * pv = (x + (n : ℤ) * pv) + pv by ring, hB_per, ih]
      | pred n ih =>
        have hsub : ∀ z, B_fn (z - pv) = B_fn z := fun z => by
          have := hB_per (z - pv); simpa using this.symm
        rw [show x + (-(n : ℤ) - 1) * pv = (x + (-(n : ℤ)) * pv) - pv by ring, hsub, ih]
    have hAx0 : A_fn x0 = A_fn 0 := by
      have := hA_shift (s * Int.gcdA pu pv) 0
      simpa [x0, mul_assoc] using this
    have hBx0 : B_fn x0 = B_fn s := by
      have heq : x0 = s + (-s * Int.gcdB pu pv) * pv := by
        dsimp [x0]; linarith [mul_eq_mul_left_iff.2 (Or.inl hbez : _ ∨ s = 0)]
      rw [heq, hB_shift]
    have hd1 := hdeg_sum x0
    have hd2 := hdeg_sum 0
    omega
  -- Also A_fn is constant (= 2 - B_fn 0)
  have hA_const : ∀ x : ℤ, A_fn x = A_fn 0 := fun x => by
    have h1 := hdeg_sum x; have h2 := hdeg_sum 0; have h3 := hB_const x; omega
  -- Case split on A_fn 0 ∈ {0, 1, 2}
  have reach_even : ∀ (r : Fin 2), (∀ x, ¬ (D r).Adj ⟨x • y, inE x⟩ ⟨(x + nu) • y, inE _⟩) →
      ∀ w₁ w₂ : E, (D r).Reachable w₁ w₂ → ((w₁ : A) - w₂) ∈ AddSubgroup.zmultiples (y + y) := by
    intro r hno w₁ w₂ hr
    obtain ⟨p⟩ := hr
    induction p with
    | nil => simp
    | @cons a b c hab _ ih =>
      have hstep : (a : A) - b ∈ AddSubgroup.zmultiples (y + y) := by
        rcases (adjD.1 ⟨r, hab⟩).2 with hf | hf
        · rcases (hF_eq _).1 hf with h | h | h | h
          · obtain ⟨x, hx⟩ := b.2; dsimp only at hx; exfalso; apply hno x
            have hb : (⟨x • y, inE x⟩ : E) = b := Subtype.ext hx
            have ha : (⟨(x + nu) • y, inE _⟩ : E) = a := Subtype.ext (by
              change (x + nu) • y = a; rw [add_smul, hx]; change (b : A) + u' = a
              have : (a : A) - b = u' := h; rw [← this]; abel)
            rw [hb, ha]; exact hab.symm
          · obtain ⟨x, hx⟩ := a.2; dsimp only at hx; exfalso; apply hno x
            have ha : (⟨x • y, inE x⟩ : E) = a := Subtype.ext hx
            have hb : (⟨(x + nu) • y, inE _⟩ : E) = b := Subtype.ext (by
              change (x + nu) • y = b; rw [add_smul, hx]; change (a : A) + u' = b
              have : (a : A) - b = -u' := h
              have : (b : A) - a = u' := by rw [← neg_sub, this, neg_neg]
              rw [← this]; abel)
            rw [ha, hb]; exact hab
          · rw [h]; exact hv'_pm.elim (fun he => he ▸ hv_even) (fun he => he ▸ neg_mem hv_even)
          · rw [h]; exact neg_mem (hv'_pm.elim (fun he => he ▸ hv_even) (fun he => he ▸ neg_mem hv_even))
        · rcases (hF_eq _).1 hf with h | h | h | h
          · obtain ⟨x, hx⟩ := a.2; dsimp only at hx; exfalso; apply hno x
            have ha : (⟨x • y, inE x⟩ : E) = a := Subtype.ext hx
            have hb : (⟨(x + nu) • y, inE _⟩ : E) = b := Subtype.ext (by
              change (x + nu) • y = b; rw [add_smul, hx]; change (a : A) + u' = b
              have : (b : A) - a = u' := h; rw [← this]; abel)
            rw [ha, hb]; exact hab
          · obtain ⟨x, hx⟩ := b.2; dsimp only at hx; exfalso; apply hno x
            have hb : (⟨x • y, inE x⟩ : E) = b := Subtype.ext hx
            have ha : (⟨(x + nu) • y, inE _⟩ : E) = a := Subtype.ext (by
              change (x + nu) • y = a; rw [add_smul, hx]; change (b : A) + u' = a
              have : (b : A) - a = -u' := h
              have : (a : A) - b = u' := by rw [← neg_sub, this, neg_neg]
              rw [← this]; abel)
            rw [hb, ha]; exact hab.symm
          · have : (a : A) - b = -v' := by rw [← neg_sub, h]
            rw [this]; exact neg_mem (hv'_pm.elim (fun he => he ▸ hv_even) (fun he => he ▸ neg_mem hv_even))
          · have : (a : A) - b = v' := by rw [← neg_sub, h, neg_neg]
            rw [this]; exact hv'_pm.elim (fun he => he ▸ hv_even) (fun he => he ▸ neg_mem hv_even)
      have := (AddSubgroup.zmultiples (y + y)).add_mem hstep ih
      simpa [sub_add_sub_cancel] using this
  have hle2 : A_fn 0 ≤ 2 := by have := hdeg_sum 0; omega
  have hcases : A_fn 0 = 0 ∨ A_fn 0 = 1 ∨ A_fn 0 = 2 := by omega
  rcases hcases with hA0 | hA1 | hA2
  · have hno : ∀ x, ¬ (D 1).Adj ⟨x • y, inE x⟩ ⟨(x + nu) • y, inE _⟩ := fun x hx => by
      have ha : A_fn x = 0 := by rw [hA_const x, hA0]
      dsimp [A_fn] at ha
      have hfu1 : fu x = true := by simpa [fu, mkAdj] using hx
      simp [hfu1] at ha
    have hy_ev := reach_even 1 hno ⟨y, AddSubgroup.mem_zmultiples y⟩ ⟨0, E.zero_mem⟩
      ((connD 1).preconnected _ _)
    obtain ⟨k, hk⟩ := hy_ev; dsimp only at hk
    obtain ⟨q, hq⟩ := (hy' (2 * k) 1).1 (by
      have h1 : (2 * k) • y = k • (y + y) := by rw [mul_smul, two_smul, smul_add]
      rw [h1, hk]; simp)
    have : 2 * k - 1 = 2 * ((g : ℤ) * q) := by rw [hq]; push_cast [hM_eq]; ring
    omega
  · -- A_fn 0 = 1 → B_fn x = 1 for all x → fv(g + nv) + fv(g) = 1 → fv 0 + fv 0 = 1!
    have hB1 : B_fn ((g : ℤ) + nv) = 1 := by
      have := hB_const ((g : ℤ) + nv); have hd := hdeg_sum 0; omega
    have hfv_gv : fv ((g : ℤ) + nv) = fv 0 := by simpa using hfv_per 0
    have hgcd_gv : pv ∣ (g : ℤ) := by
      have hd1 : pv ∣ (g : ℤ) + nv := Int.gcd_dvd_left _ _
      have hd2 : pv ∣ 2 * (g : ℤ) := by
        have hdiv := Int.gcd_dvd_right ((g : ℤ) + nv) (M : ℤ)
        have hM2 : (M : ℤ) = 2 * (g : ℤ) := by omega
        exact dvd_trans hdiv (by rw [hM2])
      have hodd_d : pv % 2 = 1 := by
        by_contra h
        have h2d : (2 : ℤ) ∣ pv := by omega
        have h2gnv : (2 : ℤ) ∣ (g : ℤ) + nv := h2d.trans hd1
        omega
      have hcop2 : IsCoprime pv 2 := by
        refine Int.isCoprime_iff_gcd_eq_one.2 ?_
        have hdiv : Int.gcd pv 2 ∣ 2 := Int.ofNat_dvd.1 (Int.gcd_dvd_right _ _)
        have hne2 : Int.gcd pv 2 ≠ 2 := by
          intro h2
          have : (2 : ℤ) ∣ pv := by have := Int.gcd_dvd_left pv 2; rwa [h2] at this
          omega
        have hle := Nat.le_of_dvd (by decide) hdiv
        have hpos := Nat.pos_of_dvd_of_pos hdiv (by decide)
        omega
      exact hcop2.dvd_of_dvd_mul_left hd2
    have hfv_g : fv (g : ℤ) = fv 0 := by
      have := func_periodic_of_dvd hfv_per hfv_M hgcd_gv 0
      simpa using this
    dsimp [B_fn] at hB1
    rw [add_sub_cancel_right, hfv_gv, hfv_g] at hB1
    cases hf0 : fv 0 <;> simp [hf0] at hB1
  · have hno : ∀ x, ¬ (D 0).Adj ⟨x • y, inE x⟩ ⟨(x + nu) • y, inE _⟩ := fun x hx => by
      have ha : A_fn x = 2 := by rw [hA_const x, hA2]
      dsimp [A_fn] at ha
      have hfu1 : fu x = true := by
        cases h' : fu x
        · exfalso; rw [h'] at ha; simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at ha
          by_cases h2 : fu (x - nu) = true <;> simp [h2] at ha
        · rfl
      exact not_both x nu hx (by simpa [fu, mkAdj] using hfu1)
    have hy_ev := reach_even 0 hno ⟨y, AddSubgroup.mem_zmultiples y⟩ ⟨0, E.zero_mem⟩
      ((connD 0).preconnected _ _)
    obtain ⟨k, hk⟩ := hy_ev; dsimp only at hk
    obtain ⟨q, hq⟩ := (hy' (2 * k) 1).1 (by
      have h1 : (2 * k) • y = k • (y + y) := by rw [mul_smul, two_smul, smul_add]
      rw [h1, hk]; simp)
    have : 2 * k - 1 = 2 * ((g : ℤ) * q) := by rw [hq]; push_cast [hM_eq]; ring
    omega

end EightSteps
