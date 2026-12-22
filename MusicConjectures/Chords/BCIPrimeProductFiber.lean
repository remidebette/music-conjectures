module

public import MusicConjectures.Chords.BCIPrimeProduct
public import Mathlib.Data.Fintype.Pigeonhole

/-!
# Two primes: when `p²` divides the block-keeping group

Let `q < p` be primes and `n = q p`. The classes modulo `q` hold `p` notes each. A *fiber
translation* moves each class by a multiple of `q` of its own: `x ↦ x + k x`, with `k x` a multiple
of `q` that depends only on the class of `x`. A transposition by a multiple of `q` is one; the
others we call *skew*.

1. **If `p²` divides the number of bijections keeping a family of sets kept by the transpositions,
   a skew fiber translation keeps it** (`exists_skew_of_sq_dvd`). A Sylow `p`-subgroup through
   adding `q` is larger than it; its centre gives an element outside the multiples of `q`
   commuting with adding `q`; that element permutes the `q` classes with order a power of `p`,
   and `p` does not divide `q!` (here `q < p`), so it fixes every class.
2. **If a skew fiber translation keeps the blocks of a chord, at most one class is split by the
   chord** (`isSplit_eq`): every class but one lies inside the chord or outside it. Each block is
   sent to a block; comparing the classes of a block and of its image, a split class makes the
   amount moved periodic along the classes, and on a prime number `q` of classes, constant.

Our own argument; `BCIPrimeProductSpecial.lean` settles the chords of 2.
-/

@[expose] public section

open Finset

namespace OrbitCover.PrimeProduct

open TwicePrime

variable {q p : ℕ} [NeZero q] [hp : Fact p.Prime]

/-! ### Multiples of `q` -/

/-- A note with residue `0` modulo `q` is a multiple of `q`. -/
theorem exists_nsmul_of_red_eq_zero {d : ZMod (q * p)} (hd : red d = 0) :
    ∃ m : ℕ, d = m • (q : ZMod (q * p)) := by
  obtain ⟨m, hm⟩ := exists_nsmul_of_red_eq (x := 0) (y := d) (by rw [hd, map_zero])
  exact ⟨m, by rw [hm, zero_add]⟩

omit [NeZero q] hp in
theorem p_nsmul_nsmul_q (m : ℕ) : p • (m • (q : ZMod (q * p))) = 0 := by
  rw [smul_smul, nsmul_eq_mul]
  push_cast
  rw [show (p : ZMod (q * p)) * m * q = ((q * p : ℕ) : ZMod (q * p)) * m by push_cast; ring,
    ZMod.natCast_self, zero_mul]

/-- A multiple of `q` that `q` kills is `0`. -/
theorem eq_zero_of_q_nsmul (hcop : Nat.Coprime q p) {c : ZMod (q * p)} (hc : red c = 0) (hqc : q • c = 0) :
    c = 0 := by
  obtain ⟨m, rfl⟩ := exists_nsmul_of_red_eq_zero hc
  have h1 := addOrderOf_dvd_of_nsmul_eq_zero hqc
  have h2 := addOrderOf_dvd_of_nsmul_eq_zero (p_nsmul_nsmul_q (q := q) (p := p) m)
  have := Nat.dvd_gcd h1 h2
  rw [hcop.gcd_eq_one, Nat.dvd_one, AddMonoid.addOrderOf_eq_one_iff] at this
  exact this

/-- A nonzero multiple `d` of `q` generates the multiples of `q`. -/
theorem exists_nsmul_eq_of_ne {d h : ZMod (q * p)} (hd : red d = 0) (hd0 : d ≠ 0)
    (hh : red h = 0) : ∃ j : ℕ, h = j • d := by
  have hdo : addOrderOf d = p := by
    obtain ⟨m, rfl⟩ := exists_nsmul_of_red_eq_zero hd
    exact addOrderOf_eq_prime (p_nsmul_nsmul_q m) hd0
  have hqo : addOrderOf (q : ZMod (q * p)) = p := by
    refine addOrderOf_eq_prime ?_ ?_
    · simpa using p_nsmul_nsmul_q (q := q) (p := p) 1
    · intro h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) h0
      nlinarith [hp.out.two_le, Nat.pos_of_ne_zero (NeZero.ne q)]
  have hle : AddSubgroup.zmultiples d ≤ AddSubgroup.zmultiples (q : ZMod (q * p)) := by
    obtain ⟨m, rfl⟩ := exists_nsmul_of_red_eq_zero hd
    rw [AddSubgroup.zmultiples_le]
    exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) m
  have heq : AddSubgroup.zmultiples d = AddSubgroup.zmultiples (q : ZMod (q * p)) :=
    AddSubgroup.eq_of_le_of_card_ge hle (by
      rw [Nat.card_zmultiples, Nat.card_zmultiples, hdo, hqo])
  obtain ⟨m, rfl⟩ := exists_nsmul_of_red_eq_zero hh
  have hq' : (q : ZMod (q * p)) ∈ AddSubgroup.zmultiples d := by
    rw [heq]; exact AddSubgroup.mem_zmultiples _
  obtain ⟨j, hj⟩ := mem_multiples_iff_mem_zmultiples.mpr hq'
  refine ⟨m * j, ?_⟩
  have hj' : (q : ZMod (q * p)) = j • d := (hj : j • d = _).symm
  rw [hj', smul_smul]

/-! ### A skew fiber translation -/

/-- **If `p²` divides the number of bijections keeping a family kept by the transpositions, and
`q < p`, a bijection of the family moves each class modulo `q` along itself, commutes with adding
`q`, and is no transposition.** -/
theorem exists_skew_of_sq_dvd (hlt : q < p) (S : Finset (Finset (ZMod (q * p))))
    (hS : ∀ c, permImg (Equiv.addRight c) S = S) (h : p ^ 2 ∣ Nat.card (keepGroup S)) :
    ∃ s ∈ keepGroup S, (∀ x, s (x + q) = s x + q) ∧ (∀ x, red (s x) = red x) ∧
      ∀ c, ∃ x, s x ≠ x + c := by
  set G := keepGroup S
  set τq := Equiv.addRight (q : ZMod (q * p))
  have hτqG : τq ∈ G := hS _
  set t : G := ⟨τq, hτqG⟩
  have hto : orderOf t = p := by rw [Subgroup.orderOf_mk]; exact orderOf_addRight_q
  set P := Subgroup.zpowers t
  have hPcard : Nat.card P = p := by rw [Nat.card_zpowers, hto]
  have hPp : IsPGroup p P := IsPGroup.of_card (n := 1) (by rw [hPcard, pow_one])
  obtain ⟨S₀, hPS⟩ := hPp.exists_le_sylow
  have hfac : 2 ≤ (Nat.card G).factorization p :=
    (hp.out.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp h
  have hS₀card : p ^ 2 ≤ Nat.card S₀ := by
    rw [Sylow.card_eq_multiplicity]; exact Nat.pow_le_pow_right hp.out.pos hfac
  have htS : t ∈ S₀ := hPS (Subgroup.mem_zpowers t)
  -- an element of `S₀` outside `P` that commutes with adding `q`
  have key : ∃ z : G, z ∈ S₀ ∧ z ∉ P ∧ z * t = t * z := by
    by_cases hc : ∀ z ∈ (S₀ : Subgroup G), z * t = t * z
    · obtain ⟨z, hz, hzP⟩ : ∃ z ∈ (S₀ : Subgroup G), z ∉ P := by
        by_contra hne
        push Not at hne
        have := Subgroup.card_le_of_le (show (S₀ : Subgroup G) ≤ P from hne)
        rw [hPcard] at this
        nlinarith [hp.out.two_le]
      exact ⟨z, hz, hzP, hc z hz⟩
    · push Not at hc
      obtain ⟨w, hw, hwt⟩ := hc
      have : Nontrivial S₀ := by
        rw [← Finite.one_lt_card_iff_nontrivial]
        nlinarith [hp.out.two_le]
      have := S₀.isPGroup.center_nontrivial
      obtain ⟨z, hz1⟩ := exists_ne (1 : Subgroup.center S₀)
      have hzc : ∀ y : S₀, y * (z : S₀) = (z : S₀) * y := fun y =>
        (Subgroup.mem_center_iff.mp z.2 y)
      refine ⟨((z : S₀) : G), (z : S₀).2, ?_, ?_⟩
      · intro hzP
        have hz1' : ((z : S₀) : G) ≠ 1 := fun h => hz1 (Subtype.ext (Subtype.ext h))
        have hle : Subgroup.zpowers ((z : S₀) : G) ≤ P := Subgroup.zpowers_le.mpr hzP
        have hzo : orderOf ((z : S₀) : G) = p := by
          have hd := Subgroup.orderOf_dvd_natCard P hzP
          rw [hPcard] at hd
          rcases (Nat.dvd_prime hp.out).mp hd with h1 | h1
          · exact absurd (orderOf_eq_one_iff.mp h1) hz1'
          · exact h1
        have heq : Subgroup.zpowers ((z : S₀) : G) = P :=
          Subgroup.eq_of_le_of_card_ge hle (by rw [Nat.card_zpowers, Nat.card_zpowers, hzo, hto])
        have htz : t ∈ Subgroup.zpowers ((z : S₀) : G) := by
          rw [heq]; exact Subgroup.mem_zpowers t
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp htz
        apply hwt
        rw [← hk]
        have hcw : Commute ((z : S₀) : G) w := by
          have := hzc ⟨w, hw⟩
          exact (congrArg Subtype.val this).symm
        exact (hcw.zpow_left k).eq.symm
      · have := hzc ⟨t, htS⟩
        exact (congrArg Subtype.val this).symm
  obtain ⟨z, hzS, hzP, hzt⟩ := key
  set s : Equiv.Perm (ZMod (q * p)) := z.1 with hs
  have hsτ : τq * s = s * τq := (congrArg Subtype.val hzt).symm
  have hsC : s ∈ Subgroup.centralizer {τq} := Subgroup.mem_centralizer_iff.mpr fun h hh => by
    rw [Set.mem_singleton_iff.mp hh]; exact hsτ
  -- the classes are fixed: an element of `p`-power order on `q < p` classes
  set C : Subgroup (Equiv.Perm (ZMod (q * p))) := Subgroup.centralizer {τq}
  let _inst : MulAction C (ZMod q) := classAction C le_rfl
  set π := MulAction.toPermHom C (ZMod q)
  set sC : C := ⟨s, hsC⟩
  have hord : orderOf (π sC) = 1 := by
    obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp S₀.isPGroup
    have h1 : orderOf (π sC) ∣ p ^ m := by
      refine (orderOf_map_dvd π sC).trans ?_
      rw [Subgroup.orderOf_mk, hs, Subgroup.orderOf_coe, ← hm]
      exact Subgroup.orderOf_dvd_natCard (S₀ : Subgroup G) hzS
    have h2 : orderOf (π sC) ∣ q.factorial := by
      have := orderOf_dvd_natCard (π sC)
      rwa [Nat.card_perm, Nat.card_zmod] at this
    have hcop : Nat.Coprime (p ^ m) q.factorial := Nat.Coprime.pow_left m
      ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr fun h =>
        absurd ((Nat.Prime.dvd_factorial hp.out).mp h) (by omega))
    exact Nat.eq_one_of_dvd_coprimes hcop h1 h2
  have hfix : ∀ x, red (s x) = red x := by
    intro x
    have hπ : π sC = 1 := orderOf_eq_one_iff.mp hord
    have hi := congrArg (fun φ : Equiv.Perm (ZMod q) => φ (red x)) hπ
    change red (s (lift (red x))) = red x at hi
    rw [← hi]
    exact red_apply_eq hsC (by rw [red_lift])
  refine ⟨s, z.2, step_q hsC, hfix, fun c => ?_⟩
  by_contra hall
  push Not at hall
  have hc0 : red c = 0 := by
    have := hfix 0
    rwa [hall, zero_add, map_zero] at this
  obtain ⟨m, rfl⟩ := exists_nsmul_of_red_eq_zero hc0
  apply hzP
  have : z = t ^ m := by
    apply Subtype.ext
    rw [Subgroup.coe_pow]
    change s = τq ^ m
    rw [Equiv.nsmul_addRight]; ext x; rw [hall]; rfl
  rw [this]
  exact Subgroup.pow_mem _ (Subgroup.mem_zpowers t) m

/-! ### Split classes -/

/-- The chord `A` splits the class `i` modulo `q`: it holds some of its notes, not all. -/
def IsSplit (A : Finset (ZMod (q * p))) (i : ZMod q) : Prop :=
  (∃ a ∈ A, red a = i) ∧ ∃ b, b ∉ A ∧ red b = i

/-- A split class is moved by no nonzero multiple of `q`. -/
theorem eq_zero_of_isSplit {A : Finset (ZMod (q * p))} {i : ZMod q} (hi : IsSplit A i)
    {d : ZMod (q * p)} (hd : red d = 0) (h : ∀ b, red b = i → (b ∈ A ↔ b + d ∈ A)) : d = 0 := by
  by_contra hd0
  obtain ⟨⟨a, ha, hai⟩, b, hb, hbi⟩ := hi
  have hall : ∀ j : ℕ, a + j • d ∈ A := by
    intro j
    induction j with
    | zero => simpa using ha
    | succ j ih =>
      have hr : red (a + j • d) = i := by rw [map_add, map_nsmul, hd, smul_zero, add_zero, hai]
      rw [succ_nsmul, ← add_assoc]
      exact (h _ hr).mp ih
  obtain ⟨j, hj⟩ := exists_nsmul_eq_of_ne (h := b - a) hd hd0 (by rw [map_sub, hbi, hai, sub_self])
  apply hb
  rw [show b = a + (b - a) by ring, hj]
  exact hall j

section QPrime

variable [hq : Fact q.Prime]

/-- A function constant on the classes, with values multiples of `q`, whose differences along a
step `δ` outside the multiples of `q` are constant, is constant. -/
theorem const_of_periodic (hqp : q ≠ p) {k : ZMod (q * p) → ZMod (q * p)}
    (hk : ∀ x y, red y = red x → k y = k x) (hkred : ∀ x, red (k x) = 0) {δ c : ZMod (q * p)}
    (hδ : red δ ≠ 0) (h : ∀ z, k z - k (z + δ) = c) : ∀ y, k y = k 0 := by
  have hm : ∀ m : ℕ, ∀ z, k z - k (z + m • δ) = m • c := by
    intro m
    induction m with
    | zero => intro z; simp
    | succ m ih =>
      intro z
      rw [succ_nsmul, succ_nsmul, ← add_assoc, ← ih z, ← h (z + m • δ)]
      ring
  have hc : c = 0 := by
    have hred : red (c) = 0 := by rw [← h 0, map_sub, hkred, hkred, sub_self]
    refine eq_zero_of_q_nsmul ((Nat.coprime_primes hq.out hp.out).mpr hqp) hred ?_
    rw [← hm q 0, hk 0 (0 + q • δ) (by
      rw [zero_add, map_nsmul, map_zero, nsmul_eq_mul, ZMod.natCast_self, zero_mul]), sub_self]
  intro y
  set m : ℕ := ((red y) * (red δ)⁻¹).val
  have hy : red (0 + m • δ) = red y := by
    rw [zero_add, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hδ,
      mul_one]
  rw [← hk _ _ hy]
  have := hm m 0
  rw [hc, smul_zero, sub_eq_zero] at this
  exact this.symm

/-- **A skew fiber translation keeping the blocks of a chord leaves at most one class split.** -/
theorem isSplit_eq (hqp : q ≠ p) {A : Finset (ZMod (q * p))} {s : Equiv.Perm (ZMod (q * p))}
    (hs : s ∈ keepGroup (blocks A)) (hstep : ∀ x, s (x + q) = s x + q)
    (hred : ∀ x, red (s x) = red x) (hskew : ∀ c, ∃ x, s x ≠ x + c) {i i' : ZMod q}
    (hi : IsSplit A i) (hi' : IsSplit A i') : i = i' := by
  obtain ⟨k, hkdef⟩ : ∃ k : ZMod (q * p) → ZMod (q * p), ∀ x, k x = s x - x :=
    ⟨_, fun _ => rfl⟩
  have hkcls : ∀ x y, red y = red x → k y = k x := by
    intro x y hxy
    obtain ⟨m, rfl⟩ := exists_nsmul_of_red_eq hxy
    rw [hkdef, hkdef, step_nsmul s _ hstep m x]
    ring
  have hkred : ∀ x, red (k x) = 0 := fun x => by rw [hkdef, map_sub, hred, sub_self]
  -- a skew fiber translation: `k` is not constant
  have hnc : ¬ ∀ y, k y = k 0 := by
    intro hc
    obtain ⟨x, hx⟩ := hskew (k 0)
    apply hx
    have := hc x
    rw [hkdef, hkdef] at this
    rw [hkdef]
    linear_combination this
  -- each block goes to a block
  have hT : ∀ x, ∃ T, ∀ a, a ∈ A ↔ a + T - k (x - a) ∈ A := by
    intro x
    obtain ⟨x', hx'⟩ := keep_blk hs x
    refine ⟨x' - x, fun a => ?_⟩
    have h1 : a ∈ A ↔ x - a ∈ blk A x := by rw [mem_blk, sub_sub_cancel]
    have h2 : x - a ∈ blk A x ↔ s (x - a) ∈ TwicePrime.act s (blk A x) := by
      rw [TwicePrime.mem_act, Equiv.symm_apply_apply]
    rw [h1, h2, hx', mem_blk, hkdef,
      show a + (x' - x) - (s (x - a) - (x - a)) = x' - s (x - a) by ring]
  choose T hT using hT
  -- at a block whose image stays in its classes, a split class fixes `k`
  have hQ : ∀ x, red (T x) = 0 → ∀ j, IsSplit A j → ∀ a, red a = j → k (x - a) = T x := by
    intro x hx j hj a ha
    have := eq_zero_of_isSplit hj (d := T x - k (x - a))
      (by rw [map_sub, hx, hkred, sub_self]) (fun b hb => by
        rw [hT x b, hkcls (x - a) (x - b) (by rw [map_sub, map_sub, hb, ha])]
        constructor <;> intro h <;> convert h using 2 <;> ring)
    rw [sub_eq_zero] at this
    exact this.symm
  by_contra hne
  obtain ⟨a, -, hai⟩ := hi.1
  obtain ⟨a', -, hai'⟩ := hi'.1
  by_cases hall : ∀ x, red (T x) = 0
  · -- every block stays in its classes: `k` has period `a - a'`
    apply hnc
    refine const_of_periodic hqp hkcls hkred (δ := a - a') (c := 0)
      (by rw [map_sub, hai, hai', sub_ne_zero]; exact hne) fun z => ?_
    have e1 := hQ (z + a) (hall _) i hi a hai
    have e2 := hQ (z + a) (hall _) i' hi' a' hai'
    rw [add_sub_cancel_right] at e1
    rw [show z + (a - a') = z + a - a' by ring, e1, e2, sub_self]
  · push Not at hall
    obtain ⟨x0, hx0⟩ := hall
    -- every class is split
    have hstepSplit : ∀ j, IsSplit A j → IsSplit A (j + red (T x0)) := by
      rintro j ⟨⟨a, ha, haj⟩, b, hb, hbj⟩
      refine ⟨⟨a + T x0 - k (x0 - a), (hT x0 a).mp ha, ?_⟩,
        b + T x0 - k (x0 - b), fun h => hb ((hT x0 b).mpr h), ?_⟩
      · rw [map_sub, map_add, hkred, sub_zero, haj]
      · rw [map_sub, map_add, hkred, sub_zero, hbj]
    have hsplitAll : ∀ j, IsSplit A j := by
      have hiter : ∀ m : ℕ, IsSplit A (i + m • red (T x0)) := by
        intro m
        induction m with
        | zero => simpa using hi
        | succ m ih => rw [succ_nsmul, ← add_assoc]; exact hstepSplit _ ih
      intro j
      have := hiter ((j - i) * (red (T x0))⁻¹).val
      rwa [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hx0, mul_one,
        add_sub_cancel] at this
    by_cases hsome : ∃ x1, red (T x1) = 0
    · -- one block stays in its classes: `k` is constant
      obtain ⟨x1, hx1⟩ := hsome
      apply hnc
      intro y
      have h1 := hQ x1 hx1 _ (hsplitAll _) (x1 - y) rfl
      have h2 := hQ x1 hx1 _ (hsplitAll _) (x1 - 0) rfl
      rw [sub_sub_cancel] at h1
      rw [sub_sub_cancel] at h2
      rw [h1, h2]
    · -- no block stays in its classes: two of the `q` blocks `lift r` move alike
      push Not at hsome
      obtain ⟨r, -, r', -, hrr, hrr'⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
        (s := (univ : Finset (ZMod q))) (t := univ.erase 0)
        (f := fun r => red (T (lift (p := p) r)))
        (by
          rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
          exact Nat.sub_one_lt hq.out.ne_zero)
        (fun r _ => Finset.mem_coe.mpr (mem_erase.mpr ⟨hsome _, mem_univ _⟩))
      set x := lift (p := p) r
      set x' := lift (p := p) r'
      apply hnc
      refine const_of_periodic hqp hkcls hkred (δ := x' - x) (c := T x - T x')
        (by rw [map_sub, red_lift, red_lift, sub_ne_zero]; exact fun h => hrr h.symm)
        fun z => ?_
      -- compare the images of the block at `x` and at `x'` on the class of `x - z`
      set a := x - z
      have hd := eq_zero_of_isSplit (hsplitAll (red a))
        (d := (T x - k (x - a)) - (T x' - k (x' - a)))
        (by rw [map_sub, map_sub, map_sub, hkred, hkred, sub_zero, sub_zero]
            exact (sub_eq_zero.mpr hrr'))
        (fun b hb => by
          have kb : k (x - b) = k (x - a) := hkcls _ _ (by rw [map_sub, map_sub, hb])
          have kb' : k (x' - (b + ((T x - k (x - a)) - (T x' - k (x' - a))))) = k (x' - a) :=
            hkcls _ _ (by
              rw [map_sub, map_sub, map_add, map_sub, map_sub, map_sub, hkred, hkred, hb]
              rw [show red (T x) = red (T x') from hrr']; ring)
          rw [hT x b, kb, hT x' (b + _), kb',
            show b + ((T x - k (x - a)) - (T x' - k (x' - a))) + T x' - k (x' - a) =
              b + T x - k (x - a) by ring])
      simp only [a, sub_sub_cancel] at hd
      rw [show z + (x' - x) = x' - (x - z) by ring]
      linear_combination -hd

end QPrime

end OrbitCover.PrimeProduct
