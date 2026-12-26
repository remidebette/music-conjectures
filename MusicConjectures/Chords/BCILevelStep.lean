module

public import MusicConjectures.Chords.BCIResidueGlue

/-!
# The class step, at a level after primes and after the level 4

Notation of `BCIResidueGlue.lean`. `Good.exists_const_of_coordinate_four` is Lemma Q when the
earlier coordinate `j` lies in `ZMod 4`: two uses of `Good.exists_glue`, the first with the classes
modulo 4, the second with the parity. `Good.exists_rho_const` is the class step: a conjugation makes
the translations `rho` one constant.

Paper proof: `notes/problems/bci-4m.md`, sections 4.2 and 4.3, and, for prime levels,
`notes/problems/bci-2m-squarefree-proof.md`, Lemmas Tr and Q.
-/

@[expose] public section

namespace OrbitCover.Squarefree

open TwoQP

variable {n : ℕ} {p : Fin n → ℕ} [LevelSizes p] {A : Set (Pt p)}
  {c : Equiv.Perm (Pt p) × Equiv.Perm (Pt p)}

/-! ### Arithmetic modulo 4 -/

section Four

variable {q : ℕ} (hq : q = 4)

include hq

/-- The even classes modulo 4. -/
theorem mem_zmultiples_two (a : ZMod q) :
    a ∈ AddSubgroup.zmultiples (2 : ZMod q) ↔ a = 0 ∨ a = 2 := by
  subst hq
  constructor
  · rintro ⟨z, rfl⟩
    change z • (2 : ZMod 4) = 0 ∨ z • (2 : ZMod 4) = 2
    rw [zsmul_eq_mul]
    generalize (z : ZMod 4) = w
    revert w; decide
  · rintro (rfl | rfl)
    · exact zero_mem _
    · exact AddSubgroup.mem_zmultiples _

theorem two_mem_zmultiples {v : ZMod q} (hv : v ≠ 0) : 2 ∈ AddSubgroup.zmultiples v := by
  subst hq
  have : ∀ v : ZMod 4, v ≠ 0 → 1 • v = 2 ∨ 2 • v = 2 := by decide
  rcases this v hv with h | h
  · exact h ▸ nsmul_mem (AddSubgroup.mem_zmultiples v) 1
  · exact h ▸ nsmul_mem (AddSubgroup.mem_zmultiples v) 2

theorem isUnit_of_odd {v : ZMod q} (hv : ¬(v = 0 ∨ v = 2)) : IsUnit v := by
  subst hq
  revert v; decide

theorem one_mem_zmultiples {v : ZMod q} (hv : ¬(v = 0 ∨ v = 2)) :
    1 ∈ AddSubgroup.zmultiples v := by
  subst hq
  have : ∀ v : ZMod 4, ¬(v = 0 ∨ v = 2) → 1 • v = 1 ∨ 3 • v = 1 := by decide
  rcases this v hv with h | h
  · exact h ▸ nsmul_mem (AddSubgroup.mem_zmultiples v) 1
  · exact h ▸ nsmul_mem (AddSubgroup.mem_zmultiples v) 3

theorem sub_half (a b : ZMod q) (h : a - b = 0 ∨ a - b = 2) :
    a - (if a = 0 ∨ a = 1 then 0 else 2) = b - if b = 0 ∨ b = 1 then 0 else 2 := by
  subst hq
  revert a b; decide

theorem sub_parity (a : ZMod q) :
    a - (if a = 0 ∨ a = 2 then 0 else 1) = 0 ∨ a - (if a = 0 ∨ a = 2 then 0 else 1) = 2 := by
  subst hq
  revert a; decide

theorem parity_congr (a b : ZMod q) (h : a - b = 0 ∨ a - b = 2) :
    (if a = 0 ∨ a = 2 then (0 : ZMod q) else 1) = if b = 0 ∨ b = 2 then 0 else 1 := by
  subst hq
  revert a b; decide

end Four

/-! ### Lemma Q at the level 4 -/

/-- The second stage: `X` depends on the parity of the coordinate `j` only. -/
theorem Good.exists_const_of_parity (hp : Coprimes p) {i j : Fin n} [Fact (p i).Prime]
    (hj4 : p j = 4) (hji : j < i) (h : Good A i c) {e : Pt p} (he : e ∈ Nstar A i) {m : ℕ}
    {X : Pt p → ZMod (p i)} (hX : ∀ x, rho c.1 i x ^ m = X x)
    (hX' : ∀ y, rho c.2 i y ^ m = X (y - e))
    (hXj : ∀ x x' : Pt p, x j - x' j = 0 ∨ x j - x' j = 2 → X x = X x')
    {C : ZMod (p i)} (hC : ∀ x, X x ^ 2 = C) :
    ∃ ψ ∈ fibWeb A i, ∃ C',
      (∀ x, (mu ψ.1 i x * rho c.1 i x) ^ m = C') ∧ ∀ y, (mu ψ.2 i y * rho c.2 i y) ^ m = C' := by
  have hXj' : ∀ x x' : Pt p, x j = x' j → X x = X x' := fun x x' hx =>
    hXj _ _ (.inl (sub_eq_zero.2 hx))
  by_cases hs : ∀ v ∈ Hsub A i, v j = 0 ∨ v j = 2
  · obtain ⟨ψ, hψ, h1, h2⟩ := h.exists_glue hp hji he Nat.prime_two (hj4 ▸ by norm_num) hX hX' hC
      (K := AddSubgroup.zmultiples 2) (κ := fun a => if a = 0 ∨ a = 2 then 0 else 1)
      (fun v hv => (mem_zmultiples_two hj4 _).2 (hs v hv))
      (fun a b hab => parity_congr hj4 a b ((mem_zmultiples_two hj4 _).1 hab)) fun v hv r => by
        rw [mem_zmultiples_two hj4] at hv
        split_ifs
        · exact zero_mem _
        · exact one_mem_zmultiples hj4 hv
    have key : ∀ x : Pt p, X (x - Pi.single j (if x j = 0 ∨ x j = 2 then 0 else 1)) = X 0 :=
      fun x => hXj _ _ (by simpa using sub_parity hj4 (x j))
    exact ⟨ψ, hψ, X 0, fun x => (h1 x).trans (key x), fun y => (h2 y).trans (key _)⟩
  · -- the coordinate `j` joins the components: `X` is constant already
    push Not at hs
    obtain ⟨v, hv, hv0⟩ := hs
    have hconst : ∀ x, X x = X 0 := fun x => by
      have h1 := h.const_of_mem_Hsub hp hX hXj' (single_mem_of_mem hp _ hv
        (isUnit_of_odd hj4 (not_or.2 hv0)) (x j)) 0
      rw [h1]; exact hXj' _ _ (by simp)
    refine ⟨1, one_mem _, X 0, fun x => ?_, fun y => ?_⟩
    · rw [show mu ((1 : Equiv.Perm (Pt p) × Equiv.Perm (Pt p)).1) i x = 1 from uniform_id.2 i x,
        one_mul, hX, hconst]
    · rw [show mu ((1 : Equiv.Perm (Pt p) × Equiv.Perm (Pt p)).2) i y = 1 from uniform_id.2 i y,
        one_mul, hX', hconst]

/-- **Lemma Q at the level 4.** If the power `m` of `rho` is a function `X` of the coordinate `j <
i` alone, with `X ^ 2` constant, and `p j = 4`, a conjugation makes it constant. -/
theorem Good.exists_const_of_coordinate_four (hp : Coprimes p) {i j : Fin n} [Fact (p i).Prime]
    (hj4 : p j = 4) (hji : j < i) (h : Good A i c) {e : Pt p} (he : e ∈ Nstar A i) {m : ℕ}
    {X : Pt p → ZMod (p i)} (hX : ∀ x, rho c.1 i x ^ m = X x)
    (hX' : ∀ y, rho c.2 i y ^ m = X (y - e)) (hXj : ∀ x x' : Pt p, x j = x' j → X x = X x')
    {C : ZMod (p i)} (hC : ∀ x, X x ^ 2 = C) :
    ∃ ψ ∈ fibWeb A i, ∃ C',
      (∀ x, (mu ψ.1 i x * rho c.1 i x) ^ m = C') ∧ ∀ y, (mu ψ.2 i y * rho c.2 i y) ^ m = C' := by
  by_cases hs : ∀ v ∈ Hsub A i, v j ∈ (⊥ : AddSubgroup (ZMod (p j)))
  · -- the first stage
    obtain ⟨ψ, hψ, h1, h2⟩ := h.exists_glue hp hji he Nat.prime_two (hj4 ▸ by norm_num) hX hX' hC
      hs (κ := fun a => if a = 0 ∨ a = 1 then 0 else 2)
      (fun a b hab => by rw [sub_eq_zero.1 (AddSubgroup.mem_bot.1 hab)]) fun v hv r => by
        split_ifs
        · exact zero_mem _
        · exact two_mem_zmultiples hj4 hv
    have k1 := fun x => (rho_conj hp h.note.uniform h.note.regular hψ.2.1 x)
    have k2 := fun x => (rho_conj hp h.block.uniform h.block.regular hψ.2.2 x)
    obtain ⟨φ, hφ, C', h3, h4⟩ := (h.conj hψ).exists_const_of_parity hp hj4 hji he
      (X := fun x => X (x - Pi.single j (if x j = 0 ∨ x j = 1 then 0 else 2)))
      (fun x => (congrArg (· ^ m) (k1 x)).trans (h1 x))
      (fun y => (congrArg (· ^ m) (k2 y)).trans (h2 y))
      (fun x x' hx => hXj _ _ (by simpa using sub_half hj4 _ _ hx)) fun x => hC _
    refine ⟨φ * ψ, mul_mem hφ hψ, C', fun x => ?_, fun y => ?_⟩
    · rw [Prod.fst_mul, mu_mul_fib hφ.2.1 hψ.2.1, mul_assoc, ← k1]; exact h3 x
    · rw [Prod.snd_mul, mu_mul_fib hφ.2.2 hψ.2.2, mul_assoc, ← k2]; exact h4 y
  · -- `X` depends on the parity already
    push Not at hs
    obtain ⟨v, hv, hv0⟩ := hs
    refine h.exists_const_of_parity hp hj4 hji he hX hX' (fun x x' hx => ?_) hC
    rcases hx with hx | hx
    · exact hXj _ _ (sub_eq_zero.1 hx)
    · obtain ⟨z, hz⟩ := two_mem_zmultiples hj4 hv0
      have h1 := h.const_of_mem_Hsub hp hX hXj (zsmul_mem hv z) x'
      rw [h1]
      refine hXj _ _ ?_
      rw [Pi.add_apply, Pi.single_eq_same, Pi.smul_apply]
      exact (sub_eq_iff_eq_add'.1 hx).trans (congrArg _ hz.symm)

/-! ### The class step -/

/-- **The class step.** A conjugation by a symmetry of the web that keeps the `i`-fibres makes
`rho` one constant, the same on the notes and on the blocks. -/
theorem Good.exists_rho_const (hp : Coprimes p) {i : Fin n} [Fact (p i).Prime] (h : Good A i c)
    (hA : (Nstar A i).Nonempty) :
    ∃ ψ ∈ fibWeb A i, ∃ C,
      (∀ x, rho (ψ * c * ψ⁻¹).1 i x = C) ∧ ∀ y, rho (ψ * c * ψ⁻¹).2 i y = C := by
  obtain ⟨e, he⟩ := hA
  suffices H : ∀ d : ℕ, 0 < d → ∀ c, Good A i c → ∀ C, (∀ x, rho c.1 i x ^ d = C) →
      (∀ y, rho c.2 i y ^ d = C) → ∃ ψ ∈ fibWeb A i, ∃ C,
        (∀ x, rho (ψ * c * ψ⁻¹).1 i x = C) ∧ ∀ y, rho (ψ * c * ψ⁻¹).2 i y = C by
    have h1 := (Fact.out : (p i).Prime).one_lt
    exact H (p i - 1) (by omega) c h 1
      (fun x => ZMod.pow_card_sub_one_eq_one (rho_ne_zero hp h.note.uniform h.note.regular i x))
      fun y => ZMod.pow_card_sub_one_eq_one (rho_ne_zero hp h.block.uniform h.block.regular i y)
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro hd c h C h1 h2
  rcases eq_or_ne d 1 with rfl | hd1
  · exact ⟨1, one_mem _, C, fun x => by simpa using h1 x, fun y => by simpa using h2 y⟩
  obtain ⟨ℓ, hℓ, m, rfl⟩ := Nat.exists_prime_and_dvd hd1
  have hm : 0 < m := Nat.pos_of_mul_pos_left hd
  have hlt : m < ℓ * m := lt_mul_of_one_lt_left hm hℓ.one_lt
  have conj1 : ∀ {c ψ}, Good A i c → ψ ∈ fibWeb A i → ∀ x,
      rho (ψ * c * ψ⁻¹).1 i x = mu ψ.1 i x * rho c.1 i x := fun hc hψ x =>
    rho_conj hp hc.note.uniform hc.note.regular hψ.2.1 x
  have conj2 : ∀ {c ψ}, Good A i c → ψ ∈ fibWeb A i → ∀ x,
      rho (ψ * c * ψ⁻¹).2 i x = mu ψ.2 i x * rho c.2 i x := fun hc hψ x =>
    rho_conj hp hc.block.uniform hc.block.regular hψ.2.2 x
  -- it is enough to make the power `m` constant
  suffices ∃ ψ ∈ fibWeb A i, ∃ C, (∀ x, rho (ψ * c * ψ⁻¹).1 i x ^ m = C) ∧
      ∀ y, rho (ψ * c * ψ⁻¹).2 i y ^ m = C by
    obtain ⟨ψ, hψ, C', h3, h4⟩ := this
    obtain ⟨φ, hφ, C'', h5, h6⟩ := ih m hlt hm _ (h.conj hψ) C' h3 h4
    refine ⟨φ * ψ, mul_mem hφ hψ, C'', ?_, ?_⟩
    · simpa [mul_assoc] using h5
    · simpa [mul_assoc] using h6
  by_cases hdvd : ∃ j : Fin n, j < i ∧ ℓ ∣ p j
  · obtain ⟨j, hji, hj⟩ := hdvd
    have hjm : j ∈ Finset.univ.filter fun l : Fin n => l.val < i.val := by simpa using hji
    have hcop : (∏ l ∈ (Finset.univ.filter fun l : Fin n => l.val < i.val).erase j, p l).Coprime
        ℓ := Nat.Coprime.prod_left fun l hl =>
      Nat.Coprime.coprime_dvd_right hj (hp (Finset.mem_erase.1 hl).1)
    obtain ⟨ψ, hψ, X, h3, h4, h5, h6⟩ := h.exists_average hp he hℓ.one_lt
      (Finset.mul_prod_erase _ _ hjm) hcop h1 h2
    have hg := h.conj hψ
    -- `X` depends on the coordinate `j` only
    have hXj : ∀ x x' : Pt p, x j = x' j → X x = X x' := by
      intro x x' hx
      obtain ⟨N, hN⟩ := exists_nat hp (x' - x)
      have h0 : (N : ZMod (p j)) = 0 := by rw [hN]; simp [hx]
      obtain ⟨N', rfl⟩ := (ZMod.natCast_eq_zero_iff _ _).1 h0
      have hall : ∀ k : ℕ, X (x + (p j * k) • 1) = X x := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [mul_add, mul_one, add_nsmul, ← add_assoc, h5, ih]
      rw [← hall N']
      congr 1
      ext l
      rw [Pi.add_apply, nsmul_one_apply, hN]
      simp
    have h7 : ∀ x, rho (ψ * c * ψ⁻¹).1 i x ^ m = X x := fun x => by rw [conj1 h hψ, h3]
    have h8 : ∀ y, rho (ψ * c * ψ⁻¹).2 i y ^ m = X (y - e) := fun y => by rw [conj2 h hψ, h4]
    obtain ⟨φ, hφ, C', h9, h10⟩ : ∃ φ ∈ fibWeb A i, ∃ C',
        (∀ x, (mu φ.1 i x * rho (ψ * c * ψ⁻¹).1 i x) ^ m = C') ∧
          ∀ y, (mu φ.2 i y * rho (ψ * c * ψ⁻¹).2 i y) ^ m = C' := by
      rcases LevelSizes.prime_or (p := p) j with hpj | ⟨hpj, -⟩
      · have : Fact (p j).Prime := ⟨hpj⟩
        obtain rfl := (Nat.prime_dvd_prime_iff_eq hℓ hpj).1 hj
        exact hg.exists_const_of_coordinate hp hji he h7 h8 hXj h6
      · obtain rfl : ℓ = 2 := (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).1
          (hℓ.dvd_of_dvd_pow (n := 2) (by rw [hpj] at hj; exact hj))
        exact hg.exists_const_of_coordinate_four hp hpj hji he h7 h8 hXj h6
    refine ⟨φ * ψ, mul_mem hφ hψ, C', fun x => ?_, fun y => ?_⟩
    · rw [← h9 x, ← conj1 hg hφ]; simp [mul_assoc]
    · rw [← h10 y, ← conj2 hg hφ]; simp [mul_assoc]
  · have hcop : (cnt p i).Coprime ℓ := Nat.Coprime.prod_left fun l hl =>
      ((Nat.Prime.coprime_iff_not_dvd hℓ).2 fun h => hdvd ⟨l, by simpa using hl, h⟩).symm
    obtain ⟨ψ, hψ, X, h3, h4, h5, -⟩ := h.exists_average hp he hℓ.one_lt (one_mul _) hcop h1 h2
    have hconst : ∀ x, X x = X 0 := by
      intro x
      obtain ⟨N, hN⟩ := exists_nat hp x
      have hx : x = N • 1 := by ext l; rw [nsmul_one_apply, hN]
      rw [hx]
      clear hx hN
      induction N with
      | zero => simp
      | succ N ih => rw [succ_nsmul, ← ih]; simpa using h5 (N • 1)
    exact ⟨ψ, hψ, X 0, fun x => by rw [conj1 h hψ, h3, hconst],
      fun y => by rw [conj2 h hψ, h4, hconst]⟩

end OrbitCover.Squarefree
