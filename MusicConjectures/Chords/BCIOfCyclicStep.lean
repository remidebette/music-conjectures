module

public import MusicConjectures.Chords.BCIBlockChain
public import MusicConjectures.Chords.BCICyclicStepSylow
public import MusicConjectures.Chords.BCILayeredUniform
public import MusicConjectures.Chords.BCISmall
public import MusicConjectures.Chords.BCISlides
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# BCI note clocks, and the whole conjecture, from the cyclic step

Let `n` be `k`, `2 k` or `4 k` with `k` odd and squarefree (`AlmostSquarefree n`).

* `isBCI_of_cyclicStep`: `ZMod n` is a BCI note clock, given `CyclicStep d` (`BCICyclicStep.lean`)
  for the divisors `d` of `n`.
* `isBCI_of_webStep`: the same, where the step for the last level is asked only for the groups of
  symmetries of webs (`WebStep d`), and only for chords not already known to be affine images of
  each other.
* `isBCI_of_lowerWebStep`: the same at every level (`WebStepOn n M`, on the `M` parts).
* `bciNoteClockConjecture_of_cyclicStep`: the **whole conjecture** `BCINoteClockConjecture`, given
  `CyclicStep`, with the case of 9 notes and the "only if" half (`bciNoteClockConjecture_iff`).

These results are **conditional**: the cyclic step is a hypothesis, a statement on two full cycles
in a group of permutations with no chord in it. `BCINumbers.lean` lists the numbers `n` for which it
is proved.

The proof. Let `(a, b)` be an isomorphism of the webs of two chords `A` and `B` without period, and
`r` the translation by `1`. The pair `(a⁻¹ r a, b⁻¹ r b)` is a symmetry of the web of `A`.

1. A symmetry of the web makes the block systems of `a⁻¹ r a` equal to those of `r`
   (`exists_chain`). A second one, among those that keep these block systems, does the same for
   `b⁻¹ r b` (`exists_webIso_orbKeep`).
2. Then a symmetry makes the pair *uniform* (`exists_uniform_of_layered`), and another one makes a
   power of it equal to the translation by `1` (`exists_conj_pow_eq_shift`). So `a` and `b` are
   affine (`exists_mem_iff_of_layered`). This uses the idea of L. Babai, "Isomorphism problem for a
   class of point-symmetric structures", Acta Math. Acad. Sci. Hungar. 29 (1977), 329–336,
   Lemma 3.1.
-/

@[expose] public section

namespace OrbitCover.Squarefree

open Equiv.Perm
open scoped Pointwise

/-! ### Affine images -/

theorem affineEquiv_iff {n : ℕ} {A B : Finset (ZMod n)} :
    AffineEquiv A B ↔ ∃ u t, IsUnit u ∧ ∀ x, x ∈ A ↔ u * x + t ∈ B := by
  constructor
  · rintro ⟨u, v, t, huv, rfl⟩
    refine ⟨u, t, IsUnit.of_mul_eq_one v huv, fun x => ?_⟩
    rw [Finset.mem_image]
    exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, h⟩ =>
      (IsUnit.of_mul_eq_one v huv).mul_left_cancel (add_right_cancel h) ▸ hy⟩
  · rintro ⟨u, t, ⟨u, rfl⟩, h⟩
    refine ⟨u, ↑u⁻¹, t, u.mul_inv, Finset.ext fun y => ?_⟩
    rw [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (h x).1 hx
    · intro hy
      have hx : (u : ZMod n) * (↑u⁻¹ * (y - t)) + t = y := by
        rw [Units.mul_inv_cancel_left, sub_add_cancel]
      exact ⟨_, (h _).2 (by rwa [hx]), hx⟩

theorem affineEquiv_neg {n : ℕ} {A B : Finset (ZMod n)} (h : AffineEquiv (-A) (-B)) :
    AffineEquiv A B := by
  obtain ⟨u, t, hu, h⟩ := affineEquiv_iff.1 h
  refine affineEquiv_iff.2 ⟨u, -t, hu, fun x => ?_⟩
  have := h (-x)
  rwa [Finset.mem_neg', Finset.mem_neg', neg_neg, neg_add, mul_neg, neg_neg] at this

/-! ### From block systems to affine maps -/

section Points

variable {k : ℕ} {p : Fin k → ℕ} [LevelSizes p]

theorem addRight_one_pow {G : Type*} [AddCommGroup G] [One G] (m : ℕ) (x : G) :
    ((Equiv.addRight (1 : G)) ^ m) x = x + m • 1 := by
  rw [Equiv.nsmul_addRight]; rfl

/-- The translation by `1` is regular. -/
theorem regular_addRight_one (hp : Coprimes p) :
    Regular (Equiv.addRight (1 : Pt p)) := fun x y => by
  obtain ⟨m, hm⟩ := exists_nat hp (y - x)
  exact ⟨m, by rw [addRight_one_pow]; ext j; simp [hm]⟩

omit [LevelSizes p] in
/-- `m` steps of `1` keep the coordinates before the level `i` when `m` is a multiple of
`cnt p i`. -/
theorem agree_add_nsmul_iff (hp : Coprimes p) {i m : ℕ} {x : Pt p} :
    Agree i x (x + m • 1) ↔ cnt p i ∣ m := by
  have h1 : Agree i x (x + m • 1) ↔ ∀ j : Fin k, j.val < i → p j ∣ m := by
    refine forall₂_congr fun j _ => ?_
    rw [Pi.add_apply, nsmul_one_apply, left_eq_add, ZMod.natCast_eq_zero_iff]
  rw [h1]
  refine ⟨fun h => ?_, fun h j hj => (Finset.dvd_prod_of_mem p (by simpa using hj)).trans h⟩
  exact Finset.prod_dvd_of_isRelPrime (fun i _ j _ hij => Nat.coprime_iff_isRelPrime.1 (hp hij))
    fun j hj => h j (by simpa using hj)

/-- If the pair of the copies of the translation by `1` by an isomorphism of webs is layered, the
two sets are affine images of each other. -/
theorem exists_mem_iff_of_layered (hp : Coprimes p) {A B : Set (Pt p)} {a b : Equiv.Perm (Pt p)}
    (hab : WebIso A B a b) (hA : ∀ i, (Nstar A i).Nonempty)
    (h1 : Layered (a⁻¹ * Equiv.addRight 1 * a)) (h2 : Layered (b⁻¹ * Equiv.addRight 1 * b)) :
    ∃ (u : ℕ) (t : Pt p), (∀ j, IsUnit (u : ZMod (p j))) ∧ ∀ x, x ∈ A ↔ u * x + t ∈ B := by
  have hreg : ∀ a : Equiv.Perm (Pt p), Regular (a⁻¹ * Equiv.addRight 1 * a) := fun a => by
    simpa using (regular_addRight_one hp).conj a⁻¹
  have e : ∀ (a w c : Equiv.Perm (Pt p)),
      w * (a⁻¹ * c * a) * w⁻¹ = (a * w⁻¹)⁻¹ * c * (a * w⁻¹) := fun a w c => by simp [mul_assoc]
  -- a symmetry makes the pair uniform
  obtain ⟨a, b, hab, h1, h2⟩ : ∃ a b : Equiv.Perm (Pt p), WebIso A B a b ∧
      Uniform ⇑(a⁻¹ * Equiv.addRight 1 * a : Equiv.Perm (Pt p)) ∧
        Uniform ⇑(b⁻¹ * Equiv.addRight 1 * b : Equiv.Perm (Pt p)) := by
    obtain ⟨g, hg, u1, u2⟩ := exists_uniform_of_layered hp (G := webGroup A)
      (addRight_mem_webGroup A 1) (hab.conj_mem 1) h1 h2 (hreg a) (hreg b)
    exact ⟨a * g.1⁻¹, b * g.2⁻¹, hab.mul_inv hg, by rw [← e]; exact u1, by rw [← e]; exact u2⟩
  -- another one makes a power of it the translation by `1`
  obtain ⟨u, hu, a, b, hab, h1, h2⟩ : ∃ u : ℕ, (∀ j, IsUnit (u : ZMod (p j))) ∧
      ∃ a b : Equiv.Perm (Pt p), WebIso A B a b ∧
        a⁻¹ * Equiv.addRight 1 ^ u * a = Equiv.addRight 1 ∧
        b⁻¹ * Equiv.addRight 1 ^ u * b = Equiv.addRight 1 := by
    obtain ⟨ψ, hψ, u, hu, h⟩ := exists_conj_pow_eq_shift hp hA ⟨h1, h2, hab.conj_mem 1⟩
      (hreg a) (hreg b)
    have e' : ∀ a : Equiv.Perm (Pt p),
        (a⁻¹ * Equiv.addRight 1 * a) ^ u = a⁻¹ * Equiv.addRight 1 ^ u * a := fun a => by
      simpa using conj_pow (a := a⁻¹) (b := Equiv.addRight (1 : Pt p)) (i := u)
    refine ⟨u, hu, a * ψ.1⁻¹, b * ψ.2⁻¹, hab.mul_inv hψ.2.2, ?_, ?_⟩
    · rw [← e, ← e']; exact congrArg Prod.fst h
    · rw [← e, ← e']; exact congrArg Prod.snd h
  -- so the isomorphism is affine
  have key : ∀ a : Equiv.Perm (Pt p), a⁻¹ * Equiv.addRight 1 ^ u * a = Equiv.addRight 1 →
      ∀ x, a x = u * x + a 0 := fun a h x => by
    have h3 : ∀ m : ℕ, a (m • 1) = m • (u • 1) + a 0 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have h4 := congrArg (fun g : Equiv.Perm (Pt p) => g (m • 1)) h
        simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq, addRight_one_pow] at h4
        rw [succ_nsmul]
        refine h4.symm.trans ?_
        rw [ih, succ_nsmul]
        abel
    obtain ⟨m, hm⟩ := exists_nat hp x
    obtain rfl : m • (1 : Pt p) = x := by ext i; simp [hm]
    rw [h3]
    ext j
    simp [mul_comm]
  refine ⟨u, b 0 - a 0, hu, fun x => ?_⟩
  have := hab 0 x
  rwa [sub_zero, key b h2, add_sub_assoc] at this

end Points

/-! ### Coordinates -/

/-- The numbers `k`, `2 k` and `4 k` with `k` odd and squarefree. -/
def AlmostSquarefree (n : ℕ) : Prop := ¬ 8 ∣ n ∧ ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ q * q ∣ n

theorem AlmostSquarefree.of_dvd {n d : ℕ} (h : AlmostSquarefree n) (hd : d ∣ n) :
    AlmostSquarefree d :=
  ⟨fun h8 => h.1 (h8.trans hd), fun q hq h2 hqd => h.2 q hq h2 (hqd.trans hd)⟩

theorem almostSquarefree_of_dvd {n k : ℕ} (hk : Odd k) (hsq : Squarefree k) (h : n ∣ 4 * k) :
    AlmostSquarefree n := by
  constructor
  · intro h8
    obtain ⟨m, hm⟩ := h8.trans h
    exact Nat.not_even_iff_odd.2 hk ⟨m, by omega⟩
  · intro q hq h2 hqn
    have h1 : Nat.Coprime (q * q) (2 ^ 2) := Nat.Coprime.pow_right 2
      (Nat.Coprime.mul_left ((Nat.coprime_primes hq Nat.prime_two).2 h2)
        ((Nat.coprime_primes hq Nat.prime_two).2 h2))
    exact hq.not_isUnit (hsq q ((Nat.Coprime.dvd_mul_left h1).1 (hqn.trans h)))

theorem AlmostSquarefree.ne_zero {n : ℕ} (h : AlmostSquarefree n) : n ≠ 0 := by
  rintro rfl; exact h.1 (dvd_zero 8)

/-- **Coordinates**: the primes in increasing order, with 4 in place of 2 when 4 divides `n`. -/
theorem exists_coordinates {n : ℕ} (hn : AlmostSquarefree n) :
    ∃ (k : ℕ) (p : Fin k → ℕ), LevelSizes p ∧ Coprimes p ∧
      (∀ l : Fin k, 0 < l.val → IsMaxPrime (p l) (cnt p (l + 1))) ∧ cnt p k = n ∧
      Nonempty (ZMod n ≃+* Pt p) := by
  let P := n.primeFactors
  let q : Fin P.card → ℕ := P.orderEmbOfFin rfl
  have hmem : ∀ i, q i ∈ P := fun i => P.orderEmbOfFin_mem rfl i
  have hpr : ∀ i, (q i).Prime := fun i => Nat.prime_of_mem_primeFactors (hmem i)
  have hmono : StrictMono q := (P.orderEmbOfFin rfl).strictMono
  let p : Fin P.card → ℕ := fun i => q i ^ n.factorization (q i)
  have hdvd : ∀ i, p i ∣ n := fun i => Nat.ordProj_dvd n (q i)
  have hpos : ∀ i, 1 ≤ n.factorization (q i) := fun i =>
    (hpr i).factorization_pos_of_dvd hn.ne_zero (Nat.dvd_of_mem_primeFactors (hmem i))
  have h1 : ∀ i, q i ≠ 2 → p i = q i := fun i h2 => by
    have : n.factorization (q i) < 2 := by
      by_contra h
      exact hn.2 _ (hpr i) h2 ((sq (q i) ▸ pow_dvd_pow _ (not_lt.1 h)).trans (hdvd i))
    simp only [p, show n.factorization (q i) = 1 by have := hpos i; omega, pow_one]
  have h2 : ∀ i, q i = 2 → p i = 2 ∨ p i = 4 := fun i h2 => by
    have h3 : n.factorization (q i) < 3 := by
      by_contra h
      have h4 := (pow_dvd_pow (q i) (not_lt.1 h)).trans (hdvd i)
      rw [h2] at h4
      exact hn.1 h4
    have h4 := hpos i
    simp only [p]
    rcases (by omega : n.factorization (q i) = 1 ∨ n.factorization (q i) = 2) with h | h <;>
      rw [h, h2] <;> norm_num
  have h0 : ∀ i, 0 < i.val → q i ≠ 2 := fun i hi h => by
    have h3 := hmono (show (⟨0, by omega⟩ : Fin P.card) < i from hi)
    exact absurd (hpr ⟨0, by omega⟩).two_le (by omega)
  have hprod : ∏ i, p i = n := by
    have h3 : ∏ i, p i = ∏ x ∈ Finset.univ.map (P.orderEmbOfFin rfl).toEmbedding,
        x ^ n.factorization x := by
      rw [Finset.prod_map]; rfl
    rw [h3, Finset.map_orderEmbOfFin_univ]
    exact Nat.prod_factorization_pow_eq_self hn.ne_zero
  have hc : Coprimes p := fun i j hij => Nat.Coprime.pow _ _
    ((Nat.coprime_primes (hpr i) (hpr j)).2 fun h => hij (hmono.injective h))
  refine ⟨P.card, p, ⟨fun i => ?_⟩, hc, fun l hl => ?_, (cnt_eq_prod le_rfl).trans hprod,
    ⟨(ZMod.ringEquivCongr hprod.symm).trans (ZMod.prodEquivPi p fun _ _ => @hc _ _)⟩⟩
  · by_cases h : q i = 2
    · rcases h2 i h with h3 | h3
      · exact .inl (h3 ▸ Nat.prime_two)
      · exact .inr ⟨h3, by by_contra h4; exact h0 i (Nat.pos_of_ne_zero h4) h⟩
    · exact .inl (h1 i h ▸ hpr i)
  · rw [h1 l (h0 l hl)]
    refine ⟨hpr l, ?_, fun s hs hsd => ?_⟩
    · rw [cnt_succ, h1 l (h0 l hl)]; exact dvd_mul_left _ _
    · obtain ⟨j, hj, hsj⟩ := (Prime.dvd_finsetProd_iff hs.prime p).1 hsd
      rw [(Nat.prime_dvd_prime_iff_eq hs (hpr j)).1 (hs.dvd_of_dvd_pow hsj)]
      refine hmono.monotone (Fin.le_def.2 ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      omega

/-! ### The main theorem -/

theorem isFullCycle_addRight_one (n : ℕ) [NeZero n] :
    IsFullCycle n (Equiv.addRight (1 : ZMod n)) where
  trans x y := ⟨((y - x).val : ℕ), by
    rw [zpow_natCast, addRight_one_pow, nsmul_one, ZMod.natCast_zmod_val, add_sub_cancel]⟩
  free x k := by rw [addRight_one_pow, add_eq_left, nsmul_one, ZMod.natCast_eq_zero_iff]

/-- The cyclic step for the group of a web: for two chords without period with isomorphic webs,
either they are affine images of each other, or the step holds for the translation by `1` and for
its copy by the isomorphism, in each group of symmetries (seen on the notes) that holds both. -/
def WebStep (n : ℕ) : Prop :=
  ∀ (A B : Finset (ZMod n)) (a b : Equiv.Perm (ZMod n)), chordPer (A : Set (ZMod n)) = ⊥ →
    chordPer (B : Set (ZMod n)) = ⊥ → WebIso (A : Set (ZMod n)) B a b → AffineEquiv A B ∨
      ∀ K ≤ (webGroup (A : Set (ZMod n))).map (MonoidHom.fst _ _), Equiv.addRight 1 ∈ K →
        a⁻¹ * Equiv.addRight 1 * a ∈ K → ∀ ℓ, IsMaxPrime ℓ n →
          Aligned K (Equiv.addRight 1) (a⁻¹ * Equiv.addRight 1 * a) (n / ℓ)

theorem CyclicStep.webStep {n : ℕ} [NeZero n] (h : CyclicStep n) : WebStep n :=
  fun _ _ a _ _ _ _ => .inr fun K _ h1 h2 => h _ K _ h1 _ h2 (isFullCycle_addRight_one n) (by
    simpa using (isFullCycle_addRight_one n).conj_by a⁻¹)

/-- The step on `M` parts for the group of a web: for two chords without period with isomorphic
webs, either they are affine images of each other, or the step holds for each group of symmetries
(seen on the notes) that keeps the classes modulo `M` and holds the translation by `1` and its copy
by the isomorphism, seen on these classes. -/
def WebStepOn (n M : ℕ) : Prop :=
  ∀ (A B : Finset (ZMod n)) (a b : Equiv.Perm (ZMod n)), chordPer (A : Set (ZMod n)) = ⊥ →
    chordPer (B : Set (ZMod n)) = ⊥ → WebIso (A : Set (ZMod n)) B a b → AffineEquiv A B ∨
      ∀ K ≤ (webGroup (A : Set (ZMod n))).map (MonoidHom.fst _ _), Equiv.addRight 1 ∈ K →
        a⁻¹ * Equiv.addRight 1 * a ∈ K → K ≤ orbKeep (Equiv.addRight (1 : ZMod n) ^ M) →
          StepIn M ((K.subgroupOf (orbKeep (Equiv.addRight (1 : ZMod n) ^ M))).map
            (orbMap (Equiv.addRight (1 : ZMod n) ^ M)))

theorem CyclicStep.webStepOn {n M : ℕ} [NeZero n] (h : CyclicStep M) : WebStepOn n M :=
  fun _ _ _ _ _ _ _ => .inr fun _ _ _ _ _ => h _ _

/-- The cyclic step for the divisors `d` of `n` such that `d ℓ` is still a divisor of `n`, for some
prime `ℓ` that is not smaller than the primes of `d`. -/
def LowerStep (n : ℕ) : Prop :=
  ∀ ℓ d : ℕ, IsMaxPrime ℓ (d * ℓ) → d * ℓ ∣ n → CyclicStep d

/-- The same for the groups of webs only. -/
def LowerWebStep (n : ℕ) : Prop :=
  ∀ ℓ d : ℕ, IsMaxPrime ℓ (d * ℓ) → d * ℓ ∣ n → WebStepOn n d

theorem LowerStep.lowerWebStep {n : ℕ} [NeZero n] (h : LowerStep n) : LowerWebStep n :=
  fun ℓ d h1 h2 => (h ℓ d h1 h2).webStepOn

/-- **The chain on the notes, then on the blocks.** After a symmetry of the web, the copies of the
translation by `1` have the same block systems as the translation. -/
theorem exists_webIso_orbKeep {n k : ℕ} [NeZero n] {p : Fin k → ℕ} [LevelSizes p]
    (hmax : ∀ l : Fin k, 0 < l.val → IsMaxPrime (p l) (cnt p (l + 1))) (hcnt : cnt p k = n)
    (hstep : LowerWebStep n) (htop : WebStep n) {A B : Finset (ZMod n)}
    (hA : chordPer (A : Set (ZMod n)) = ⊥) (hB : chordPer (B : Set (ZMod n)) = ⊥)
    {a b : Equiv.Perm (ZMod n)} (hab : WebIso (A : Set (ZMod n)) B a b) :
    AffineEquiv A B ∨ ∃ a b : Equiv.Perm (ZMod n), WebIso (A : Set (ZMod n)) B a b ∧
      ∀ i, a⁻¹ * Equiv.addRight 1 * a ∈ orbKeep (Equiv.addRight (1 : ZMod n) ^ cnt p i) ∧
        b⁻¹ * Equiv.addRight 1 * b ∈ orbKeep (Equiv.addRight (1 : ZMod n) ^ cnt p i) := by
  set r := Equiv.addRight (1 : ZMod n) with hr
  have hfull : IsFullCycle (cnt p k) r := by rw [hcnt]; exact isFullCycle_addRight_one n
  have hcopy : ∀ a : Equiv.Perm (ZMod n), IsFullCycle (cnt p k) (a⁻¹ * r * a) := fun a => by
    simpa using hfull.conj_by a⁻¹
  have e : ∀ (a w : Equiv.Perm (ZMod n)),
      w * (a⁻¹ * r * a) * w⁻¹ = (a * w⁻¹)⁻¹ * r * (a * w⁻¹) := fun a w => by simp [mul_assoc]
  have hlow : ∀ i < k, 1 < i → WebStepOn n (cnt p i) := fun i hi hi1 => by
    have h1 := cnt_succ (p := p) ⟨i, hi⟩
    exact hstep (p ⟨i, hi⟩) _ (h1 ▸ hmax ⟨i, hi⟩ (Nat.zero_lt_of_lt hi1))
      (h1 ▸ hcnt ▸ cnt_dvd hi)
  -- the largest prime of `n`
  have hlast : 1 < k → ∃ ℓ, IsMaxPrime ℓ n ∧ n / ℓ = cnt p (k - 1) := fun hk => by
    have h1 := hmax ⟨k - 1, by omega⟩ (by simp only; omega)
    have h2 := cnt_succ (p := p) ⟨k - 1, by omega⟩
    simp only [Nat.sub_add_cancel hk.le, hcnt] at h1 h2
    exact ⟨_, h1, by rw [h2, Nat.mul_div_cancel _ h1.prime.pos]⟩
  by_cases hAB : AffineEquiv A B
  · exact .inl hAB
  have h1 := (htop A B a b hA hB hab).resolve_left hAB
  -- the notes
  obtain ⟨a, b, hab, h1⟩ : ∃ a b : Equiv.Perm (ZMod n), WebIso (A : Set (ZMod n)) B a b ∧
      ∀ i x y, (r ^ cnt p i).SameCycle x y ↔ ((a⁻¹ * r * a) ^ cnt p i).SameCycle x y := by
    have hrK := Subgroup.mem_map_of_mem (MonoidHom.fst _ _)
      (addRight_mem_webGroup (A : Set (ZMod n)) 1)
    have hcK := Subgroup.mem_map_of_mem (MonoidHom.fst _ _) (hab.conj_mem 1)
    obtain ⟨_, ⟨w, hw, rfl⟩, h2⟩ := exists_chain hmax hfull (hcopy a) hrK hcK
      (fun i hi hi1 K hK hrK' ⟨g, hg, hgK⟩ hKk => by
        obtain ⟨w, hw, rfl⟩ := hg
        rw [e] at hgK
        exact (hlow i hi hi1 A B _ _ hA hB (hab.mul_inv hw)).resolve_left hAB K hK hrK' hgK hKk)
      fun hk => by
        obtain ⟨ℓ, hℓ, h3⟩ := hlast hk
        exact h3 ▸ h1 _ le_rfl hrK hcK ℓ hℓ
    exact ⟨a * w.1⁻¹, b * w.2⁻¹, hab.mul_inv hw, fun i => by rw [← e]; exact h2 i⟩
  -- the blocks
  have hneg : WebIso ((-A : Finset (ZMod n)) : Set (ZMod n)) (-B : Finset (ZMod n)) b a := by
    rw [Finset.coe_neg, Finset.coe_neg]; exact hab.neg
  have hA' : chordPer ((-A : Finset (ZMod n)) : Set (ZMod n)) = ⊥ := by
    rw [Finset.coe_neg, chordPer_neg, hA]
  have hB' : chordPer ((-B : Finset (ZMod n)) : Set (ZMod n)) = ⊥ := by
    rw [Finset.coe_neg, chordPer_neg, hB]
  have hAB' : ¬ AffineEquiv (-A) (-B) := fun h => hAB (affineEquiv_neg h)
  have h2 := (htop (-A) (-B) b a hA' hB' hneg).resolve_left hAB'
  right
  let W : Subgroup (Equiv.Perm (ZMod n) × Equiv.Perm (ZMod n)) :=
    webGroup (A : Set (ZMod n)) ⊓ (⨅ i, orbKeep (r ^ cnt p i)).comap (MonoidHom.fst _ _)
  have hW : ∀ {w}, w ∈ W ↔ w ∈ webGroup (A : Set (ZMod n)) ∧
      ∀ i, w.1 ∈ orbKeep (r ^ cnt p i) := by
    simp [W, Subgroup.mem_inf, Subgroup.mem_iInf]
  have hkeep : ∀ i, a⁻¹ * r * a ∈ orbKeep (r ^ cnt p i) := fun i => by
    rw [orbKeep_congr (h1 i)]; exact mem_orbKeep_pow _ _
  have hrK := Subgroup.mem_map_of_mem (MonoidHom.snd _ _)
    (hW.2 ⟨addRight_mem_webGroup (A : Set (ZMod n)) 1, fun i => mem_orbKeep_pow r _⟩)
  have hcK := Subgroup.mem_map_of_mem (MonoidHom.snd _ _) (hW.2 ⟨hab.conj_mem 1, hkeep⟩)
  have hswap : ∀ {w}, w ∈ W → w.swap ∈ webGroup ((-A : Finset (ZMod n)) : Set (ZMod n)) := by
    intro w hw
    rw [Finset.coe_neg]
    exact WebIso.neg (hW.1 hw).1
  have hle : W.map (MonoidHom.snd _ _) ≤
      (webGroup ((-A : Finset (ZMod n)) : Set (ZMod n))).map (MonoidHom.fst _ _) := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w.swap, hswap hw, rfl⟩
  obtain ⟨_, ⟨w, hw, rfl⟩, h3⟩ := exists_chain hmax hfull (hcopy b) hrK hcK
    (fun i hi hi1 K hK hrK' ⟨g, hg, hgK⟩ hKk => by
      obtain ⟨w, hw, rfl⟩ := hg
      rw [e] at hgK
      exact (hlow i hi hi1 (-A) (-B) _ _ hA' hB' (hneg.mul_inv (hswap hw))).resolve_left hAB' K
        (hK.trans hle) hrK' hgK hKk)
    fun hk => by
      obtain ⟨ℓ, hℓ, h3⟩ := hlast hk
      exact h3 ▸ h2 _ hle hrK hcK ℓ hℓ
  refine ⟨a * w.1⁻¹, b * w.2⁻¹, hab.mul_inv (hW.1 hw).1, fun i => ⟨?_, ?_⟩⟩
  · rw [← e]
    exact conj_mem_of_mem ((hW.1 hw).2 i) (hkeep i)
  · rw [← e, orbKeep_congr (h3 i)]
    exact mem_orbKeep_pow _ _

/-- Two chords without period with isomorphic webs, given the steps. -/
theorem affineEquiv_of_webStep {n : ℕ} [NeZero n] (hn : AlmostSquarefree n)
    (hstep : LowerWebStep n) (htop : WebStep n) {A B : Finset (ZMod n)}
    (hA : chordPer (A : Set (ZMod n)) = ⊥) (hB : chordPer (B : Set (ZMod n)) = ⊥)
    {a b : Equiv.Perm (ZMod n)} (hab : WebIso (A : Set (ZMod n)) B a b) : AffineEquiv A B := by
  obtain ⟨k, p, _, hp, hmax, hcnt, ⟨φ⟩⟩ := exists_coordinates hn
  rcases exists_webIso_orbKeep hmax hcnt hstep htop hA hB hab with h | ⟨a, b, hab, h1⟩
  · exact h
  -- in coordinates, the block systems are the fibres
  let T := φ.toEquiv.permCongrHom
  have hT : ∀ σ x, T σ x = φ (σ (φ.symm x)) := fun _ _ => rfl
  have hT1 : T (Equiv.addRight 1) = Equiv.addRight 1 := by ext1 x; rw [hT]; simp
  have horb : ∀ i x y, (Equiv.addRight (1 : ZMod n) ^ cnt p i).SameCycle x y ↔
      Agree i (φ x) (φ y) := fun i x y => by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, (Equiv.addRight (1 : ZMod n) ^ m) x = y :=
      ⟨(y - x).val, by
        rw [addRight_one_pow, nsmul_one, ZMod.natCast_zmod_val, add_sub_cancel]⟩
    have h2 := sameCycle_pow_zpow_apply (isFullCycle_addRight_one n).free
      (hcnt ▸ cnt_dvd_last i) x m
    rw [zpow_natCast, Int.natCast_dvd_natCast] at h2
    rw [h2, addRight_one_pow, map_add, map_nsmul, map_one, agree_add_nsmul_iff hp]
  have hlay : ∀ σ : Equiv.Perm (ZMod n),
      (∀ i, σ ∈ orbKeep (Equiv.addRight (1 : ZMod n) ^ cnt p i)) → Layered (T σ) :=
    fun σ h i x y => by
      have := h i (φ.symm x) (φ.symm y)
      rwa [horb, horb, φ.apply_symm_apply, φ.apply_symm_apply] at this
  have hcopy : ∀ a : Equiv.Perm (ZMod n),
      T (a⁻¹ * Equiv.addRight 1 * a) = (T a)⁻¹ * Equiv.addRight 1 * T a := fun a => by
    rw [map_mul, map_mul, map_inv, hT1]
  have hN : ∀ i, (Nstar (φ.symm ⁻¹' (A : Set (ZMod n))) i).Nonempty := by
    intro i
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty] at hn
    have h2 : φ.symm (Pi.single i 1) ∈ chordPer (A : Set (ZMod n)) := fun x => by
      by_contra hx
      have : φ x ∈ Nstar (φ.symm ⁻¹' (A : Set (ZMod n))) i :=
        ⟨φ x, 1, .refl _ _, by simpa using hx⟩
      rw [hn] at this
      exact this
    rw [hA, AddSubgroup.mem_bot, map_eq_zero_iff _ φ.symm.injective] at h2
    exact one_ne_zero (Pi.single_eq_zero_iff.1 h2)
  obtain ⟨u, t, hu, h2⟩ := exists_mem_iff_of_layered hp
    (A := φ.symm ⁻¹' (A : Set (ZMod n))) (B := φ.symm ⁻¹' (B : Set (ZMod n))) (a := T a) (b := T b)
    (fun y z => by simpa [hT] using hab (φ.symm y) (φ.symm z)) hN
    (hcopy a ▸ hlay _ fun i => (h1 i).1) (hcopy b ▸ hlay _ fun i => (h1 i).2)
  refine affineEquiv_iff.2 ⟨u, φ.symm t, ?_, fun x => by simpa using h2 (φ x)⟩
  rw [← MulEquiv.isUnit_map φ, map_natCast, Pi.isUnit_iff]
  simpa using hu

/-- **BCI from the steps for webs**, at every level: the step for the groups of webs on each divisor
of `n`, on all the notes and on the parts. -/
theorem isBCI_of_lowerWebStep {n : ℕ} [NeZero n] (hn : AlmostSquarefree n)
    (hstep : ∀ d, d ∣ n → LowerWebStep d)
    (htop : ∀ (d : ℕ) [NeZero d], d ∣ n → WebStep d) : IsBCI n :=
  isBCI_of_aperiodic fun d _ hd _ _ _ hA hB he =>
    (he.exists_blocks hB).elim fun _ => affineEquiv_of_webStep (hn.of_dvd hd) (hstep d hd)
      (htop d hd) hA hB

/-- **BCI from the step for webs**: the step for the groups of webs on each divisor of `n`, and the
cyclic step, for every group, on the smaller ones (`LowerStep`). -/
theorem isBCI_of_webStep {n : ℕ} [NeZero n] (hn : AlmostSquarefree n) (hstep : LowerStep n)
    (htop : ∀ (d : ℕ) [NeZero d], d ∣ n → WebStep d) : IsBCI n :=
  isBCI_of_lowerWebStep hn (fun d hd => by
    have : NeZero d := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) hd⟩
    exact LowerStep.lowerWebStep fun ℓ m h1 h2 => hstep ℓ m h1 (h2.trans hd)) htop

/-- **BCI from the cyclic step** for the divisors of `n` (conditional). -/
theorem isBCI_of_cyclicStep {n : ℕ} [NeZero n] (hn : AlmostSquarefree n)
    (hstep : ∀ d, d ∣ n → CyclicStep d) : IsBCI n :=
  isBCI_of_webStep hn (fun _ _ _ h => hstep _ ((dvd_mul_right _ _).trans h)) fun d _ hd =>
    (hstep d hd).webStep

/-- **The whole conjecture from the cyclic step** (conditional): `ZMod n` is a BCI note clock
exactly for `n = 9` and `n = k, 2 k, 4 k` with `k` odd and squarefree, given `CyclicStep d` for the
numbers `d` that are squarefree, or 4 times an odd squarefree number, and neither 1 nor a power of a
prime. -/
theorem bciNoteClockConjecture_of_cyclicStep
    (hstep : ∀ d, AlmostSquarefree d → d ≠ 1 → ¬ IsPrimePow d → CyclicStep d) :
    BCINoteClockConjecture := by
  refine bciNoteClockConjecture_iff.2 fun n _ hn => ?_
  rcases hn with rfl | ⟨k, hk, hsq, h⟩
  · convert isBCI_nine
  have hn : AlmostSquarefree n := almostSquarefree_of_dvd hk hsq (by
    rcases h with rfl | rfl | rfl
    exacts [dvd_mul_left _ _, Nat.mul_dvd_mul_right (by norm_num) k, dvd_rfl])
  refine isBCI_of_cyclicStep hn fun d hd => ?_
  by_cases h1 : d = 1
  · exact h1 ▸ cyclicStep_prime_pow Nat.prime_two 0
  by_cases h2 : IsPrimePow d
  · obtain ⟨q, m, hq, -, rfl⟩ := (isPrimePow_nat_iff d).1 h2
    exact cyclicStep_prime_pow hq m
  · exact hstep d (hn.of_dvd hd) h1 h2

end OrbitCover.Squarefree
