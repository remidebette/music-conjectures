module

public import MusicConjectures.Chords.SandpileTriadCount

/-!
# Theorem H on every note clock: the reduction to `3^a` notes

On a note clock of `n = 3^a n'` notes, `3 ∤ n'`, the counts of `SandpileNoteCount` and
`SandpileTriadCount` split by the Chinese remainder theorem into the part of `3^a` notes and a
part where `y − 1` is invertible; on the second part the triads' cokernel is that of its
determinant, which is the notes' (`notes/problems/sandpile-tonnetz.md`, §3, (R1)–(R3)). So the
two sandpile groups differ at 3 exactly as on `3^a` notes.

Everything happens modulo `3^j`, where 3 is nilpotent.
-/

@[expose] public section

open Polynomial AddCommGroup
open scoped Matrix

namespace Sandpile

/-! ### A `2 × 2` matrix with a unimodular row sum (R3) -/

section RowSum

variable {S : Type*} [CommRing S]

/-- **(R3)**: modulo `Ψ`, a `2 × 2` matrix whose row sum `(r₁, r₂)` is unimodular has the
cokernel of its determinant: add the second row to the first, then clear the first row by a
column operation of determinant one. Stated with the columns `(l₁₁, l₂₁)` and `(l₁₂, l₂₂)`. -/
theorem index_span_quad_eq_index_det (Ψ l₁₁ l₂₁ l₁₂ l₂₂ x y k : S)
    (hxy : x * (l₁₁ + l₂₁) + y * (l₁₂ + l₂₂) = 1 + Ψ * k) :
    (Submodule.span S {(Ψ, 0), (0, Ψ), (l₁₁, l₂₁), (l₁₂, l₂₂)}).toAddSubgroup.index =
      (Ideal.span {Ψ, l₁₁ * l₂₂ - l₁₂ * l₂₁}).toAddSubgroup.index := by
  set J := (Ideal.span {Ψ, l₁₁ * l₂₂ - l₁₂ * l₂₁}).toAddSubgroup
  set c := l₂₁ * x + l₂₂ * y
  let w : S × S →+ S :=
    { toFun := fun f => f.2 - c * (f.1 + f.2)
      map_zero' := by simp
      map_add' := fun f g => by simp only [Prod.fst_add, Prod.snd_add]; ring }
  let φ : S × S →+ S ⧸ J := (QuotientAddGroup.mk' J).comp w
  have hφ (f : S × S) : φ f = 0 ↔ f.2 - c * (f.1 + f.2) ∈ Ideal.span {Ψ, l₁₁ * l₂₂ - l₁₂ * l₂₁} :=
    QuotientAddGroup.eq_zero_iff _
  have hsurj : Function.Surjective φ := by
    intro z
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact ⟨(-g, g), by simp [φ, w]⟩
  have hker : φ.ker = (Submodule.span S {(Ψ, 0), (0, Ψ), (l₁₁, l₂₁), (l₁₂, l₂₂)}).toAddSubgroup := by
    ext f
    rw [AddMonoidHom.mem_ker, hφ, Submodule.mem_toAddSubgroup]
    constructor
    · intro hf
      obtain ⟨p, q, hpq⟩ := Ideal.mem_span_pair.mp hf
      refine mem_span_four.mpr ⟨-(k * (f.1 + f.2) + p), p,
        x * (f.1 + f.2) - (l₁₂ + l₂₂) * q, y * (f.1 + f.2) + (l₁₁ + l₂₁) * q, ?_⟩
      refine Prod.ext ?_ ?_ <;>
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul, mul_zero, add_zero,
          zero_add]
      · linear_combination -(f.1 + f.2) * hxy + hpq
      · linear_combination -hpq
    · intro hf
      induction hf using Submodule.span_induction with
      | mem g hg =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
        rcases hg with rfl | rfl | rfl | rfl <;> refine Ideal.mem_span_pair.mpr ?_
        · exact ⟨-c, 0, by ring⟩
        · exact ⟨1 - c, 0, by ring⟩
        · exact ⟨-(l₂₁ * k), -y, by linear_combination (exp := 1) l₂₁ * hxy⟩
        · exact ⟨-(l₂₂ * k), x, by linear_combination (exp := 1) l₂₂ * hxy⟩
      | zero => simp
      | add f g _ _ hf hg =>
        have := add_mem hf hg
        simp only [Prod.fst_add, Prod.snd_add]
        convert this using 1; ring
      | smul s f _ hf =>
        have := Ideal.mul_mem_left _ s hf
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        convert this using 1; ring
  rw [← hker, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hsurj, AddSubgroup.card_top]
  rfl

end RowSum

/-! ### The Chinese remainder theorem for quotients of a module -/

section CRT

variable {S M : Type*} [CommRing S] [AddCommGroup M] [Module S M]

/-- The multiples `a • M`. -/
def smulRange (a : S) : Submodule S M where
  carrier := {x | ∃ y, a • y = x}
  add_mem' := by
    rintro _ _ ⟨y, rfl⟩ ⟨z, rfl⟩
    exact ⟨y + z, smul_add a y z⟩
  zero_mem' := ⟨0, smul_zero a⟩
  smul_mem' := by
    rintro c _ ⟨y, rfl⟩
    exact ⟨c • y, smul_comm a c y⟩

theorem mem_smulRange {a : S} {x : M} : x ∈ smulRange (M := M) a ↔ ∃ y, a • y = x := Iff.rfl

/-- **Chinese remainder theorem**: for `u a + v b = 1`, `M / (N + a b M)` has as many elements as
`M / (N + a M) × M / (N + b M)`. -/
theorem index_sup_smulRange_mul (N : Submodule S M) {a b u v : S} (h : u * a + v * b = 1) :
    (N ⊔ smulRange (a * b)).toAddSubgroup.index =
      (N ⊔ smulRange a).toAddSubgroup.index * (N ⊔ smulRange b).toAddSubgroup.index := by
  let A := (N ⊔ smulRange a).toAddSubgroup
  let B := (N ⊔ smulRange b).toAddSubgroup
  let φ : M →+ (M ⧸ A) × (M ⧸ B) := (QuotientAddGroup.mk' A).prod (QuotientAddGroup.mk' B)
  have hsub {c d : S} : N ⊔ smulRange (c * d) ≤ N ⊔ smulRange (M := M) c := by
    refine sup_le le_sup_left ?_
    rintro _ ⟨y, rfl⟩
    exact Submodule.mem_sup_right (mem_smulRange.mpr ⟨d • y, by simp [mul_smul]⟩)
  have hmul {c d : S} {x : M} (hx : x ∈ N ⊔ smulRange (M := M) d) :
      c • x ∈ N ⊔ smulRange (M := M) (c * d) := by
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨w, rfl⟩ := mem_smulRange.mp hz
    rw [smul_add, ← mul_smul]
    exact add_mem (Submodule.mem_sup_left (N.smul_mem _ hy))
      (Submodule.mem_sup_right (mem_smulRange.mpr ⟨w, rfl⟩))
  have hker : φ.ker = (N ⊔ smulRange (a * b)).toAddSubgroup := by
    ext x
    simp only [AddMonoidHom.mem_ker, φ, AddMonoidHom.prod_apply, Prod.mk_eq_zero,
      QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, A, B, Submodule.mem_toAddSubgroup]
    constructor
    · rintro ⟨ha, hb⟩
      have h1 := (N ⊔ smulRange (a * b)).smul_mem u (hmul (c := a) hb)
      have h2 := (N ⊔ smulRange (a * b)).smul_mem v (by rw [mul_comm]; exact hmul (c := b) ha)
      have := add_mem h1 h2
      rwa [smul_smul, smul_smul, ← add_smul, h, one_smul] at this
    · intro hx
      exact ⟨hsub hx, hsub (by rwa [mul_comm])⟩
  have hsurj : Function.Surjective φ := by
    rintro ⟨y, z⟩
    obtain ⟨m₁, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨m₂, rfl⟩ := QuotientAddGroup.mk_surjective z
    refine ⟨(v * b) • m₁ + (u * a) • m₂, ?_⟩
    simp only [φ, AddMonoidHom.prod_apply, QuotientAddGroup.mk'_apply, Prod.mk.injEq]
    constructor <;> rw [QuotientAddGroup.eq, Submodule.mem_toAddSubgroup] <;>
      refine Submodule.mem_sup_right ?_
    · refine mem_smulRange.mpr ⟨u • (m₁ - m₂), ?_⟩
      have : v * b = 1 - u * a := by rw [← h]; ring
      rw [this, smul_smul, sub_smul, one_smul, smul_sub]
      simp only [mul_comm a u]
      abel
    · refine mem_smulRange.mpr ⟨v • (m₂ - m₁), ?_⟩
      have : u * a = 1 - v * b := by rw [← h]; ring
      rw [this, smul_smul, sub_smul, one_smul, smul_sub]
      simp only [mul_comm b v]
      abel
  rw [← hker, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hsurj, AddSubgroup.card_top,
    Nat.card_prod]
  rfl

end CRT

/-! ### Where `b` and `b*` meet, modulo 3 (R1) -/

section Meet

variable {S : Type*} [CommRing S]

theorem isNilpotent_pow_sub_one {x : S} (hx : IsNilpotent (x - 1)) (p : ℕ) :
    IsNilpotent (x ^ p - 1) := by
  rw [← mul_geom_sum, mul_comm]
  exact (Commute.all _ _).isNilpotent_mul_left hx

/-- **(R1)**, in the form used: when 3 is nilpotent, `y = X + 1` has order dividing `n` modulo
`Ψ`, `X` is invertible modulo `Ψ`, and the offsets `t, t'` generate the note clock
(`t p + t' q ≡ 1 (mod n)`), the row sum `(3 − b, 3 y^s − b*)` of the triads' Laplacian is
unimodular modulo `Ψ`. The key identity is `(U − 1)² = U b − 3U − b* + b` for `U = y^t`,
`b = 1 + U + V`, `b* = V + U + U V`: three moves in characteristic three. -/
theorem one_mem_span_rowSum (h3 : IsNilpotent (3 : S)) {Ψ X' g h : S}
    (hX : X' * g = 1 + Ψ * h) {t t' n p q m₁ m : ℕ} (hn : Ψ ∣ (X' + 1) ^ n - 1)
    (hc : t * p + t' * q + n * m₁ = 1 + n * m) :
    (1 : S) ∈ Ideal.span {3 - (1 + (X' + 1) ^ t + (X' + 1) ^ t'),
      3 * (X' + 1) ^ (t + t') - ((X' + 1) ^ t' + (X' + 1) ^ t + (X' + 1) ^ (t + t')), Ψ} := by
  set I := Ideal.span {3 - (1 + (X' + 1) ^ t + (X' + 1) ^ t'),
      3 * (X' + 1) ^ (t + t') - ((X' + 1) ^ t' + (X' + 1) ^ t + (X' + 1) ^ (t + t')), Ψ}
  let π := Ideal.Quotient.mk I
  have hb : π (3 - (1 + (X' + 1) ^ t + (X' + 1) ^ t')) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hbh : π (3 * (X' + 1) ^ (t + t') - ((X' + 1) ^ t' + (X' + 1) ^ t + (X' + 1) ^ (t + t'))) =
      0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hΨ : π Ψ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have h3' : IsNilpotent (3 : S ⧸ I) := by simpa [map_ofNat] using h3.map π
  set U := π ((X' + 1) ^ t)
  set V := π ((X' + 1) ^ t')
  have hb' : 3 - (1 + U + V) = 0 := by simpa [U, V, map_ofNat] using hb
  have hbh' : 3 * (U * V) - (V + U + U * V) = 0 := by simpa [U, V, pow_add, map_ofNat] using hbh
  have hU : IsNilpotent (U - 1) := by
    have : (U - 1) ^ 2 = 3 * (1 - U * V) := by linear_combination (-U - 1) * hb' + hbh'
    obtain ⟨k, hk⟩ := (show IsNilpotent ((U - 1) ^ 2) from
      this ▸ (Commute.all _ _).isNilpotent_mul_right h3')
    exact ⟨2 * k, by rw [pow_mul, hk]⟩
  have hV : IsNilpotent (V - 1) := by
    have : (V - 1) ^ 2 = 3 * (1 - U * V) := by linear_combination (-V - 1) * hb' + hbh'
    obtain ⟨k, hk⟩ := (show IsNilpotent ((V - 1) ^ 2) from
      this ▸ (Commute.all _ _).isNilpotent_mul_right h3')
    exact ⟨2 * k, by rw [pow_mul, hk]⟩
  have hyn : π (X' + 1) ^ n = 1 := by
    obtain ⟨d, hd⟩ := hn
    rw [← map_pow, ← sub_eq_zero, ← map_one π, ← map_sub, hd, map_mul, hΨ, zero_mul]
  have hy : π (X' + 1) = U ^ p * V ^ q := by
    have : π (X' + 1) ^ (1 + n * m) = π (X' + 1) := by
      rw [pow_add, pow_one, pow_mul, hyn, one_pow, mul_one]
    rw [← this, ← hc, pow_add, pow_add, pow_mul, pow_mul, pow_mul, hyn, one_pow, mul_one]
    simp only [U, V, map_pow]
  have hXn : IsNilpotent (π X') := by
    have : π X' = (U ^ p - 1) * V ^ q + (V ^ q - 1) := by
      rw [show π X' = π (X' + 1) - 1 by simp, hy]; ring
    rw [this]
    exact (Commute.all _ _).isNilpotent_add
      ((Commute.all _ _).isNilpotent_mul_right (isNilpotent_pow_sub_one hU p))
      (isNilpotent_pow_sub_one hV q)
  have hXu : π X' * π g = 1 := by rw [← map_mul, hX, map_add, map_one, map_mul, hΨ, zero_mul,
    add_zero]
  have h1 : IsNilpotent (1 : S ⧸ I) := hXu ▸ (Commute.all _ _).isNilpotent_mul_right hXn
  obtain ⟨k, hk⟩ := h1
  rw [one_pow] at hk
  have := Ideal.Quotient.eq_zero_iff_mem.mp (show π 1 = 0 by rw [map_one]; exact hk)
  exact this

end Meet

/-! ### One box moved, with a common part -/

section Ulm

/-- `x ↦ 3x` from `Z/3^b` into `Z/3^(b+1)`. -/
noncomputable def mulThree (b : ℕ) : ZMod (3 ^ b) →+ ZMod (3 ^ (b + 1)) :=
  ZMod.lift (3 ^ b) ⟨zmultiplesHom (ZMod (3 ^ (b + 1))) 3, by
    have : ((3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 1))) = 0 := ZMod.natCast_self _
    rw [zmultiplesHom_apply, zsmul_eq_mul]
    push_cast at this ⊢
    rw [← pow_succ]
    exact this⟩

theorem mulThree_one (b : ℕ) : mulThree b 1 = 3 := by
  rw [← Int.cast_one (R := ZMod (3 ^ b)), mulThree, ZMod.lift_coe]
  simp

theorem mulThree_injective (b : ℕ) : Function.Injective (mulThree b) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  obtain ⟨m, rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [← nsmul_one, map_nsmul, mulThree_one, nsmul_eq_mul] at hx
  have h : ((m * 3 : ℕ) : ZMod (3 ^ (b + 1))) = 0 := by push_cast; exact hx
  rw [ZMod.natCast_eq_zero_iff, pow_succ] at h
  rw [ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_of_mul_dvd_mul_right (by norm_num) h

universe u in
/-- **One box moved at 3**: if, for every `j`, `G` and `H` have elements killed by `3^j` in
the numbers of `H × Z/3^(b+1)` and `G × Z/3^b` (so the Young diagram of `G` at 3 is that of
`H` with a box moved onto a row of length `b`), and the same invariants at the other primes,
then `H` embeds in `G` with a quotient of order 3. -/
theorem exists_injective_index_three {G H : Type u} [AddCommGroup G] [AddCommGroup H] [Finite G]
    [Finite H] (b : ℕ)
    (h : ∀ j : ℕ, Nat.card (AddSubgroup.torsionBy G ((3 ^ j : ℕ) : ℤ)) * 3 ^ min b j =
      Nat.card (AddSubgroup.torsionBy H ((3 ^ j : ℕ) : ℤ)) * 3 ^ min (b + 1) j)
    (hGH : ∀ q k, q.Prime → q ≠ 3 → ulmInvariant G q k = ulmInvariant H q k) :
    ∃ f : H →+ G, Function.Injective f ∧ Nat.card (G ⧸ f.range) = 3 := by
  classical
  have hp3 := Nat.prime_three
  have hulm3 (k : ℕ) : ulmInvariant G 3 k + (if b = k + 1 then 1 else 0) =
      ulmInvariant H 3 k + (if b + 1 = k + 1 then 1 else 0) := by
    have := ulmInvariant_eq_of_card_torsionBy_eq (G := G × ZMod (3 ^ b))
      (H := H × ZMod (3 ^ (b + 1))) 3 (fun j => by
        rw [card_torsionBy_prod, card_torsionBy_prod, card_torsionBy_zmod_prime_pow,
          card_torsionBy_zmod_prime_pow]
        exact h j) k
    rw [ulmInvariant_prod hp3, ulmInvariant_prod hp3, ulmInvariant_zmod_prime_pow hp3 hp3,
      ulmInvariant_zmod_prime_pow hp3 hp3] at this
    simpa only [true_and] using this
  have hY : ∃ (Y : Type u) (_ : AddCommGroup Y) (_ : Finite Y),
      Nonempty (H ≃+ Y × ZMod (3 ^ b)) := by
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · refine ⟨H, inferInstance, inferInstance, ?_⟩
      rw [nonempty_addEquiv_iff_forall_prime_ulmInvariant_eq]
      intro q k hq
      rw [ulmInvariant_prod hq, ulmInvariant_zmod_prime_pow hq hp3]
      simp
    · obtain ⟨ι, P, e, hι, hP, he, ⟨iso⟩⟩ := exists_pi_zmod_prime_pow_pos_addEquiv H
      have : Fintype ι := Fintype.ofFinite ι
      have : ∀ i, NeZero (P i ^ e i) := fun i => ⟨pow_ne_zero _ (hP i).ne_zero⟩
      have hsum := ulmInvariant_congr iso 3 (b - 1)
      rw [ulmInvariant_pi _ hp3] at hsum
      simp only [ulmInvariant_zmod_prime_pow hp3 (hP _)] at hsum
      have hpos : 1 ≤ ulmInvariant H 3 (b - 1) := by
        have := hulm3 (b - 1)
        split_ifs at this <;> omega
      obtain ⟨i₀, hi₀⟩ : ∃ i₀, 3 = P i₀ ∧ e i₀ = b - 1 + 1 := by
        by_contra hne
        simp only [not_exists, not_and] at hne
        rw [Finset.sum_eq_zero (fun i _ => ite_eq_right_iff.mpr (fun hi => absurd hi.2 (hne i hi.1)))]
          at hsum
        omega
      refine ⟨ULift.{u} (∀ i : {i // i ≠ i₀}, ZMod (P i ^ e i)), inferInstance, inferInstance, ?_⟩
      rw [nonempty_addEquiv_iff_forall_prime_ulmInvariant_eq]
      intro q k hq
      rw [ulmInvariant_congr iso, ulmInvariant_pi _ hq, ulmInvariant_prod hq,
        ← ulmInvariant_congr AddEquiv.ulift.symm, ulmInvariant_pi _ hq,
        Fintype.sum_eq_add_sum_subtype_ne _ i₀, add_comm,
        ulmInvariant_zmod_prime_pow hq (hP i₀), ulmInvariant_zmod_prime_pow hq hp3, ← hi₀.1,
        hi₀.2, show b - 1 + 1 = b by omega]
  obtain ⟨Y, _, _, ⟨eH⟩⟩ := hY
  have eG : Nonempty (G ≃+ Y × ZMod (3 ^ (b + 1))) := by
    rw [nonempty_addEquiv_iff_forall_prime_ulmInvariant_eq]
    intro q k hq
    have hH := ulmInvariant_congr eH q k
    rw [ulmInvariant_prod hq, ulmInvariant_zmod_prime_pow hq hp3] at hH ⊢
    by_cases hq3 : q = 3
    · subst hq3
      have := hulm3 k
      simp only [true_and] at hH ⊢
      split_ifs at this hH ⊢ <;> omega
    · rw [hGH q k hq hq3, hH]
      simp [hq3]
  obtain ⟨eG⟩ := eG
  let g : Y × ZMod (3 ^ b) →+ Y × ZMod (3 ^ (b + 1)) := (AddMonoidHom.id Y).prodMap (mulThree b)
  have hg : Function.Injective g := Function.injective_id.prodMap (mulThree_injective b)
  let f : H →+ G := eG.symm.toAddMonoidHom.comp (g.comp eH.toAddMonoidHom)
  have hf : Function.Injective f := eG.symm.injective.comp (hg.comp eH.injective)
  refine ⟨f, hf, ?_⟩
  have hidx := f.range.index_mul_card
  rw [← Nat.card_congr (AddMonoidHom.ofInjective hf).toEquiv, Nat.card_congr eG.toEquiv,
    Nat.card_congr eH.toEquiv, Nat.card_prod, Nat.card_prod, Nat.card_zmod, Nat.card_zmod] at hidx
  change f.range.index = 3
  have hpos : 0 < Nat.card Y * 3 ^ b := Nat.mul_pos Nat.card_pos (by positivity)
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [hidx]
  ring

end Ulm

/-! ### Splitting off the part away from `y = 1` -/

section Split

variable {S : Type*} [CommRing S]

theorem span_quad_eq_sup_smulRange (c : S) (p q : S × S) :
    Submodule.span S {(c, 0), (0, c), p, q} = Submodule.span S {p, q} ⊔ smulRange c := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (sup_le (Submodule.span_mono ?_) ?_)
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Submodule.mem_sup_right (mem_smulRange.mpr ⟨(1, 0), by simp⟩)
    · exact Submodule.mem_sup_right (mem_smulRange.mpr ⟨(0, 1), by simp⟩)
    · exact Submodule.mem_sup_left (Submodule.subset_span (by simp))
    · exact Submodule.mem_sup_left (Submodule.subset_span (by simp))
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    tauto
  · rintro _ ⟨y, rfl⟩
    have : c • y = y.1 • ((c, 0) : S × S) + y.2 • (0, c) := by
      refine Prod.ext ?_ ?_ <;> simp [mul_comm]
    rw [this]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

theorem span_pair_eq_sup_smulRange (c d : S) :
    Ideal.span {c, d} = Ideal.span {d} ⊔ smulRange (M := S) c := by
  rw [Ideal.span_insert, sup_comm]
  congr 1
  ext x
  rw [Ideal.mem_span_singleton', mem_smulRange]
  simp only [smul_eq_mul, mul_comm]

/-- The notes' ideal splits: `(a b, D)` has the index of `(a, D)` times that of `(b, D)`. -/
theorem index_span_pair_mul {a b u v : S} (D : S) (h : u * a + v * b = 1) :
    (Ideal.span {a * b, D}).toAddSubgroup.index =
      (Ideal.span {a, D}).toAddSubgroup.index * (Ideal.span {b, D}).toAddSubgroup.index := by
  rw [span_pair_eq_sup_smulRange, span_pair_eq_sup_smulRange, span_pair_eq_sup_smulRange]
  exact index_sup_smulRange_mul _ h

/-- The triads' module splits: modulo `a b` it has the index of the module modulo `a` times
that of the ideal `(b, b b* − 9 y^s)` (R3), once the row sum is unimodular modulo `b` (R1). -/
theorem index_triad_split {a b u v : S} (h : u * a + v * b = 1) (B Bh Y : S)
    (h1 : (1 : S) ∈ Ideal.span {3 - B, 3 * Y - Bh, b}) :
    (Submodule.span S {(a * b, 0), (0, a * b), (3, -B), (-Bh, 3 * Y)}).toAddSubgroup.index =
      (Submodule.span S {(a, 0), (0, a), (3, -B), (-Bh, 3 * Y)}).toAddSubgroup.index *
        (Ideal.span {b, B * Bh - 9 * Y}).toAddSubgroup.index := by
  rw [span_quad_eq_sup_smulRange, span_quad_eq_sup_smulRange, index_sup_smulRange_mul _ h,
    ← span_quad_eq_sup_smulRange]
  congr 1
  rw [← span_quad_eq_sup_smulRange]
  obtain ⟨x, z, hz, hxz⟩ := Submodule.mem_span_insert.mp h1
  obtain ⟨y, k, hyk⟩ := Ideal.mem_span_pair.mp hz
  rw [index_span_quad_eq_index_det b 3 (-B) (-Bh) (3 * Y) x y (-k) (by
    rw [hxz, ← hyk, smul_eq_mul]; ring)]
  rw [show 3 * (3 * Y) - -Bh * -B = -(B * Bh - 9 * Y) by ring, Ideal.span_insert,
    Ideal.span_singleton_neg, ← Ideal.span_insert]

/-- `Σ_{i<n'} Z^i − n'` is a multiple of `Z − 1`. -/
theorem sub_one_dvd_geom_sum_sub (Z : S) (n' : ℕ) :
    Z - 1 ∣ ∑ i ∈ Finset.range n', Z ^ i - n' := by
  have : (n' : S) = ∑ i ∈ Finset.range n', (1 : S) := by simp
  rw [this, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun i _ => by simpa using sub_dvd_pow_sub_pow Z 1 i

end Split

/-! ### Every note clock divisible by 3 -/

section Count

/-- The factor of `y^n − 1` prime to `y − 1` modulo 3: `Σ_{i<n'} y^(N i)`, `y = 1 + z`. -/
noncomputable def awayPoly (N n' : ℕ) : ℤ[X] := ∑ i ∈ Finset.range n', ((1 + X) ^ N) ^ i

theorem X_mul_geomZ_mul (N n' : ℕ) : X * geomZ (N * n') = X * geomZ N * awayPoly N n' := by
  have h (M : ℕ) : X * geomZ M = (1 + X) ^ M - 1 := by
    have := geom_sum_mul (1 + X : ℤ[X]) M
    rw [add_sub_cancel_left] at this
    rw [mul_comm, geomZ, this]
  rw [h, h, awayPoly, pow_mul, mul_comm, geom_sum_mul]

theorem isNilpotent_three_zmod (j : ℕ) : IsNilpotent (3 : (ZMod (3 ^ j))[X]) := by
  refine ⟨j, ?_⟩
  have h : ((3 ^ j : ℕ) : (ZMod (3 ^ j))[X]) = 0 := by
    rw [← map_natCast C, ZMod.natCast_self, map_zero]
  have h' : (3 : (ZMod (3 ^ j))[X]) ^ j = ((3 ^ j : ℕ) : (ZMod (3 ^ j))[X]) := by push_cast; rfl
  rw [h', h]

/-- The generators of the triads after reduction along `φ`. -/
theorem pairMap_image_gens {B : Type*} [CommRing B] (φ : ℤ →+* B) (G Bz Bhz Yz : ℤ[X]) :
    pairMap φ '' {(G, 0), (0, G), (3, -Bz), (-Bhz, 3 * Yz)} =
      {(G.map φ, 0), (0, G.map φ), (3, -Bz.map φ), (-Bhz.map φ, 3 * Yz.map φ)} := by
  simp [Set.image_insert_eq, pairMap_apply, Polynomial.map_ofNat]

theorem count_arith {cG cH cG' cH' I j u v : ℕ} (hT : cG * 3 ^ j = cG' * 3 ^ j * I)
    (hH : cH * 3 ^ j = cH' * 3 ^ j * I) (h : cG' * 3 ^ u = cH' * 3 ^ v) :
    cG * 3 ^ u = cH * 3 ^ v := by
  apply Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num : 0 < 3) j)
  calc 3 ^ j * (cG * 3 ^ u) = (cG * 3 ^ j) * 3 ^ u := by ring
    _ = (cG' * 3 ^ u) * 3 ^ j * I := by rw [hT]; ring
    _ = (cH' * 3 ^ v) * 3 ^ j * I := by rw [h]
    _ = (cH * 3 ^ j) * 3 ^ v := by rw [hH]; ring
    _ = 3 ^ j * (cH * 3 ^ v) := by ring

/-- The offsets `0, t, t'` reach every note of the note clock of `n` notes. -/
def Reaches (n t t' : ℕ) : Prop :=
  AddSubgroup.closure {(![0, (t : ZMod n), (t' : ZMod n)] : Fin 3 → ZMod n) 1 -
    (![0, (t : ZMod n), (t' : ZMod n)] : Fin 3 → ZMod n) 0,
    (![0, (t : ZMod n), (t' : ZMod n)] : Fin 3 → ZMod n) 2 -
    (![0, (t : ZMod n), (t' : ZMod n)] : Fin 3 → ZMod n) 0} = ⊤

/-- The number of elements of the triads' sandpile group killed by `3^j`. -/
noncomputable def triadCount (n : ℕ) [NeZero n] (t t' j : ℕ) : ℕ :=
  Nat.card (AddSubgroup.torsionBy (Matrix.intCriticalGroup (lapTriad (3 : ℤ)
    (biadj ![0, (t : ZMod n), (t' : ZMod n)]))) ((3 ^ j : ℕ) : ℤ))

/-- The number of elements of the notes' sandpile group killed by `3^j`. -/
noncomputable def noteCount (n : ℕ) [NeZero n] (t t' j : ℕ) : ℕ :=
  Nat.card (AddSubgroup.torsionBy (Matrix.intCriticalGroup
    (lapNote ![0, (t : ZMod n), (t' : ZMod n)])) ((3 ^ j : ℕ) : ℤ))

/-- **Reduction to the factor at `y = 1` (R1–R3)**: on `N n'` notes, `3 ∤ n'`, the 3-parts of
the two sandpile groups differ as they do on `N` notes, with the offsets read modulo `N`. Stated
as "one box moved from a row of length `b`", which is what `exists_injective_index_three`
needs. -/
theorem counts_mul_of_counts (N n' t t' b : ℕ) [NeZero N] [NeZero (N * n')]
    (hn' : Nat.Coprime n' 3) (R : ℤ[X])
    (hR : (1 + (X + 1) ^ t + (X + 1) ^ t') * ((X + 1) ^ t' + (X + 1) ^ t + (X + 1) ^ (t + t')) -
      9 * (X + 1) ^ (t + t') = X ^ 2 * R)
    (hconn : Reaches (N * n') t t') (hconnN : Reaches N t t')
    (hrel : ∀ j, triadCount N t t' j * 3 ^ min b j = noteCount N t t' j * 3 ^ min (b + 1) j)
    (j : ℕ) :
    triadCount (N * n') t t' j * 3 ^ min b j = noteCount (N * n') t t' j * 3 ^ min (b + 1) j := by
  -- the offsets generate the note clock: `t p + t' q ≡ 1 (mod n)`
  obtain ⟨p, q, m₁, m, hc⟩ : ∃ p q m₁ m : ℕ, t * p + t' * q + N * n' * m₁ = 1 + N * n' * m := by
    have h1mem : (1 : ZMod (N * n')) ∈ (⊤ : AddSubgroup _) := trivial
    rw [← hconn] at h1mem
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, sub_zero] at h1mem
    obtain ⟨k, l, hkl⟩ := AddSubgroup.mem_closure_pair.mp h1mem
    set x := t * (k : ZMod (N * n')).val + t' * (l : ZMod (N * n')).val
    refine ⟨(k : ZMod (N * n')).val, (l : ZMod (N * n')).val, 1 / (N * n'), x / (N * n'), ?_⟩
    have hcast : ((x : ℕ) : ZMod (N * n')) = ((1 : ℕ) : ZMod (N * n')) := by
      simp only [x]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← hkl, zsmul_eq_mul, zsmul_eq_mul]
      ring
    rw [ZMod.natCast_eq_natCast_iff'] at hcast
    have h1 := Nat.div_add_mod x (N * n')
    have h2 := Nat.div_add_mod 1 (N * n')
    omega
  let φ := Int.castRingHom (ZMod (3 ^ j))
  set A := (X * geomZ N).map φ with hAdef
  set Ψ := (awayPoly N n').map φ with hΨdef
  -- the two factors are comaximal, and `z` is invertible modulo the second
  have hu : IsUnit ((n' : ℕ) : (ZMod (3 ^ j))[X]) := by
    rw [← map_natCast C]
    exact (ZMod.unitOfCoprime n' (Nat.Coprime.pow_right j hn')).isUnit.map C
  set ν : (ZMod (3 ^ j))[X] := ↑hu.unit⁻¹
  have hν : ν * n' = 1 := hu.val_inv_mul
  have hΨ : Ψ = ∑ i ∈ Finset.range n', ((1 + X : (ZMod (3 ^ j))[X]) ^ N) ^ i := by
    simp [hΨdef, φ, awayPoly, Polynomial.map_sum]
  have hA : A = (1 + X : (ZMod (3 ^ j))[X]) ^ N - 1 := by
    have := geom_sum_mul (1 + X : ℤ[X]) N
    rw [add_sub_cancel_left] at this
    rw [hAdef, mul_comm, geomZ, this]
    simp [φ]
  obtain ⟨w, hw⟩ := sub_one_dvd_geom_sum_sub ((1 + X : (ZMod (3 ^ j))[X]) ^ N) n'
  have hXd : (X : (ZMod (3 ^ j))[X]) ∣ (1 + X) ^ N - 1 := by
    have := sub_dvd_pow_sub_pow (1 + X : (ZMod (3 ^ j))[X]) 1 N
    rwa [add_sub_cancel_left, one_pow] at this
  obtain ⟨w', hw'⟩ := dvd_trans hXd
    (sub_one_dvd_geom_sum_sub ((1 + X : (ZMod (3 ^ j))[X]) ^ N) n')
  have hcop : (-ν * w) * A + ν * Ψ = 1 := by
    rw [hA, hΨ]
    linear_combination ν * hw + hν
  have hX : X * (-ν * w') = 1 + Ψ * (-ν) := by
    rw [hΨ]
    linear_combination ν * hw' + hν
  have hn : Ψ ∣ (X + 1) ^ (N * n') - 1 :=
    ⟨(1 + X) ^ N - 1, by rw [hΨ, add_comm X 1, pow_mul, ← geom_sum_mul, mul_comm]⟩
  have hrow := one_mem_span_rowSum (isNilpotent_three_zmod j) hX hn hc
  -- the triads
  set Bz : ℤ[X] := 1 + (X + 1) ^ t + (X + 1) ^ t'
  set Bhz : ℤ[X] := (X + 1) ^ t' + (X + 1) ^ t + (X + 1) ^ (t + t')
  set Yz : ℤ[X] := (X + 1) ^ (t + t')
  have hB : Bz.map φ = 1 + (X + 1) ^ t + (X + 1) ^ t' := by simp [Bz]
  have hBh : Bhz.map φ = (X + 1) ^ t' + (X + 1) ^ t + (X + 1) ^ (t + t') := by simp [Bhz]
  have hY : Yz.map φ = (X + 1) ^ (t + t') := by simp [Yz]
  have hD : Bz.map φ * Bhz.map φ - 9 * Yz.map φ = (X * (X * R)).map φ := by
    rw [← Polynomial.map_mul, ← Polynomial.map_ofNat φ 9, ← Polynomial.map_mul,
      ← Polynomial.map_sub, hR, ← mul_assoc, ← pow_two]
  have hgens (n : ℕ) : triadGens n t t' = {(X * geomZ n, 0), (0, X * geomZ n), (3, -Bz),
      (-Bhz, 3 * Yz)} := rfl
  have hT := card_torsionBy_lapTriad_mul_eq t t' hconn j
  have hTN := card_torsionBy_lapTriad_mul_eq t t' hconnN j
  rw [hgens, pairMap_image_gens, X_mul_geomZ_mul, Polynomial.map_mul, ← hAdef, ← hΨdef,
    index_triad_split hcop (Bz.map φ) (Bhz.map φ) (Yz.map φ) (by rw [hB, hBh, hY]; exact hrow),
    hD] at hT
  rw [hgens, pairMap_image_gens, ← hAdef] at hTN
  rw [← hTN] at hT
  -- the notes
  have hH := card_torsionBy_lapNote_mul_eq t t' R hR hconn j
  have hHN := card_torsionBy_lapNote_mul_eq t t' R hR hconnN j
  have hcard (I : Ideal (ZMod (3 ^ j))[X]) : Nat.card ((ZMod (3 ^ j))[X] ⧸ I) =
      I.toAddSubgroup.index := rfl
  have hmap (n : ℕ) : (Ideal.span {X * geomZ n, X * (X * R)}).map
      (mapRingHom (Int.castRingHom (ZMod (3 ^ j)))) =
      Ideal.span {(X * geomZ n).map φ, (X * (X * R)).map φ} := by
    rw [Ideal.map_span, Set.image_pair]
    rfl
  rw [hcard, hmap, X_mul_geomZ_mul, Polynomial.map_mul, ← hAdef, ← hΨdef,
    index_span_pair_mul _ hcop] at hH
  rw [hcard, hmap, ← hAdef] at hHN
  rw [← hHN] at hH
  exact count_arith hT hH (hrel j)

/-- The offsets `0, t, t'`, `t` prime to 3, reach every note of the note clock of `3^a` notes. -/
theorem reaches_three_pow (a t t' : ℕ) (ht : ¬ 3 ∣ t) : Reaches (3 ^ a) t t' := by
  have hcop : Nat.Coprime t (3 ^ a) :=
    Nat.Coprime.pow_right _ (Nat.coprime_comm.mp
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr ht))
  unfold Reaches
  set c : Fin 3 → ZMod (3 ^ a) := ![0, (t : ZMod (3 ^ a)), (t' : ZMod (3 ^ a))]
  have h1 : (1 : ZMod (3 ^ a)) ∈ AddSubgroup.closure {c 1 - c 0, c 2 - c 0} := by
    let u := ZMod.unitOfCoprime t hcop
    have hu : ((u⁻¹ : (ZMod (3 ^ a))ˣ) : ZMod (3 ^ a)).val • (c 1 - c 0) = 1 := by
      have : (u : ZMod (3 ^ a)) = t := ZMod.coe_unitOfCoprime t hcop
      simp only [c, Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero,
        nsmul_eq_mul, ZMod.natCast_zmod_val, ← this, Units.inv_mul]
    rw [← hu]
    exact AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure (Set.mem_insert _ _)) _
  rw [eq_top_iff]
  intro x _
  rw [← ZMod.natCast_zmod_val x, ← nsmul_one]
  exact AddSubgroup.nsmul_mem _ h1 _

/-- **Pattern 3 from the counts**: one box moved at 3 gives the embedding of index 3. -/
theorem oneFactorTripled_of_counts {n : ℕ} [NeZero n] (t t' b : ℕ)
    (h : ∀ j, triadCount n t t' j * 3 ^ min b j = noteCount n t t' j * 3 ^ min (b + 1) j) :
    let c : Fin 3 → ZMod n := ![0, (t : ZMod n), (t' : ZMod n)]
    ∃ f : Matrix.intCriticalGroup (lapNote c) →+
        Matrix.intCriticalGroup (lapTriad (3 : ℤ) (biadj c)),
      Function.Injective f ∧ Nat.card (Matrix.intCriticalGroup (lapTriad (3 : ℤ) (biadj c)) ⧸
        f.range) = 3 := by
  intro c
  have := Matrix.finite_intCriticalGroup (lapTriad (3 : ℤ) (biadj c))
  have := Matrix.finite_intCriticalGroup (lapNote c)
  exact exists_injective_index_three b h
    (fun q k hq hq3 => ulmInvariant_eq_of_card_torsionBy_eq q
      (fun j => sameAwayFromThree _ c q j hq hq3) k)

/-- **Pattern 3 on every note clock of `3^(e+1) n'` notes**, `3 ∤ n'`, for the offsets
`0, t, t'` with `t ≡ 1`, `t' ≡ 2 (mod 3)` that reach every note: the notes' sandpile group
embeds in the triads' group with index 3. -/
theorem oneFactorTripled_three_pow_mul (e n' t t' : ℕ) [NeZero (3 ^ (e + 1) * n')]
    (hn' : Nat.Coprime n' 3) (ht : t % 3 = 1) (ht' : t' % 3 = 2)
    (hconn : Reaches (3 ^ (e + 1) * n') t t') :
    let c : Fin 3 → ZMod (3 ^ (e + 1) * n') :=
      ![0, (t : ZMod (3 ^ (e + 1) * n')), (t' : ZMod (3 ^ (e + 1) * n'))]
    ∃ f : Matrix.intCriticalGroup (lapNote c) →+
        Matrix.intCriticalGroup (lapTriad (3 : ℤ) (biadj c)),
      Function.Injective f ∧ Nat.card (Matrix.intCriticalGroup (lapTriad (3 : ℤ) (biadj c)) ⧸
        f.range) = 3 := by
  obtain ⟨R, hR, -, -, -⟩ := symbol_eq_X_sq_mul t t' ht ht'
  refine oneFactorTripled_of_counts t t' e
    (counts_mul_of_counts _ n' t t' e hn' R hR hconn (reaches_three_pow _ t t' (by omega))
      fun j => ?_)
  rw [triadCount, noteCount, card_torsionBy_lapTriad_three_pow e t t' ht ht',
    card_torsionBy_lapNote_three_pow e t t' ht ht', ← pow_add, ← pow_add]
  congr 1
  omega

end Count

end Sandpile
