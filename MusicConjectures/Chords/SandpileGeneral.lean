module

public import MusicConjectures.Chords.SandpileReduction

/-!
# Pattern 3 on every note clock

`Sandpile.counts_mul_of_counts` reduces the 3-parts on `n = 3^a n'` notes (`3 ∤ n'`) to the
note clock of `N = 3^a` notes. There, by the order of `b = 1 + y^t + y^t'` at `y = 1`
(`notes/problems/sandpile-tonnetz.md`, §4):

* order two (`t + t' ≡ 0 (mod 3)`, the offsets `0, 1, 2` modulo 3): Theorem H
  (`Sandpile.oneFactorTripled_three_pow_mul`);
* order one (`t + t' ≢ 0`), or `a = 0`: `B` has corank one modulo 3 on `N` notes, so the notes'
  group is a subgroup of index 3 of the triads' group (`Sandpile.oneFactorTripled_of_mem_span`),
  and a subgroup of index `p` of a finite abelian group moves one box of its Young diagram
  (`exists_box_of_injective`, below), which is the count the reduction needs.

`oneFactorTripled_twelve` is the case of the 12-note Tonnetz, `c = ![0, 4, 9]`.

A shape `c` is first brought to the offsets `0, t, t'` by a translation, which permutes the
major triads and leaves the minor triads and the note graph alone.
-/

@[expose] public section

open Polynomial AddCommGroup
open scoped Matrix

namespace Sandpile

/-! ### A subgroup of index `p` moves one box -/

section Box

/-- **A subgroup of index `p` moves one box**: if `H` embeds in the finite abelian group `G`
with a quotient of prime order `p`, there is a `b` such that for every `j`, `G` has as many
elements killed by `p^j`, times `p^min(b, j)`, as `H` times `p^min(b + 1, j)`: the Young
diagram of the `p`-part of `G` is that of `H` with one box added to a row of length `b`. (The
case of a cyclic quotient of order `p` in the theory of Hall polynomials; I. G. Macdonald,
*Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford, 1995, Ch. II, (3.1) p. 186: the
type of a subgroup and the type of its quotient (its cotype, §1 p. 181) both fit inside the type
of the group; with a quotient of order `p` the two types differ by one box. The lemma is proved
here in full, by comparing `G[p^j]` with `G[p^j] ∩ H`.) -/
theorem exists_box_of_injective {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Finite G]
    {p : ℕ} (hp : p.Prime) (f : H →+ G) (hf : Function.Injective f)
    (hidx : Nat.card (G ⧸ f.range) = p) :
    ∃ b, ∀ j, Nat.card (AddSubgroup.torsionBy G ((p ^ j : ℕ) : ℤ)) * p ^ min b j =
      Nat.card (AddSubgroup.torsionBy H ((p ^ j : ℕ) : ℤ)) * p ^ min (b + 1) j := by
  classical
  set L := f.range
  let K : ℕ → AddSubgroup G := fun j => AddSubgroup.torsionBy G ((p ^ j : ℕ) : ℤ)
  have hL : L.index = p := hidx
  -- `H[p^j]` is `G[p^j] ∩ H`
  have hcardH (j : ℕ) : Nat.card (AddSubgroup.torsionBy H ((p ^ j : ℕ) : ℤ)) =
      Nat.card (L ⊓ K j : AddSubgroup G) := by
    have : (AddSubgroup.torsionBy H ((p ^ j : ℕ) : ℤ)).map f = L ⊓ K j := by
      ext y
      simp only [AddSubgroup.mem_map, AddSubgroup.mem_inf, AddMonoidHom.mem_range, K, L,
        AddSubgroup.torsionBy.nsmul_iff]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, rfl⟩, by rw [← map_nsmul, hx, map_zero]⟩
      · rintro ⟨⟨x, rfl⟩, hx⟩
        exact ⟨x, hf (by rw [map_nsmul, hx, map_zero]), rfl⟩
    rw [← this, AddSubgroup.card_map_of_injective hf]
  -- the relative index is `1` or `p`
  have hrel (j : ℕ) : L.relIndex (K j) = if K j ≤ L then 1 else p := by
    split_ifs with h
    · exact AddSubgroup.relIndex_eq_one.mpr h
    · have hd : L.relIndex (K j) ∣ p := hL ▸ AddSubgroup.relIndex_dvd_index_of_normal L (K j)
      rcases (Nat.dvd_prime hp).mp hd with h1 | h1
      · exact absurd (AddSubgroup.relIndex_eq_one.mp h1) h
      · exact h1
  have hcard (j : ℕ) : Nat.card (K j) = (if K j ≤ L then 1 else p) *
      Nat.card (AddSubgroup.torsionBy H ((p ^ j : ℕ) : ℤ)) := by
    rw [hcardH, ← hrel, AddSubgroup.relIndex_mul_card]
  -- some element of `p`-power order lies outside `H`
  have hex : ∃ j, ¬ K j ≤ L := by
    obtain ⟨x, hx⟩ : ∃ x, x ∉ L := by
      by_contra h
      push Not at h
      have : L = ⊤ := eq_top_iff.mpr fun x _ => h x
      rw [this, AddSubgroup.index_top] at hL
      exact hp.one_lt.ne hL
    obtain ⟨k, m', hm', hm⟩ := Nat.exists_eq_pow_mul_and_not_dvd
      (Nat.card_pos (α := G)).ne' p hp.ne_one
    refine ⟨k, fun hK => ?_⟩
    have hmem : m' • x ∈ K k := by
      simp only [K, AddSubgroup.torsionBy.nsmul_iff, smul_smul]
      rw [← hm, card_nsmul_eq_zero']
    have hq : m' • (QuotientAddGroup.mk x : G ⧸ L) = 0 := by
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
      exact hK hmem
    have hx0 : (QuotientAddGroup.mk x : G ⧸ L) ≠ 0 := by
      rwa [Ne, QuotientAddGroup.eq_zero_iff]
    have hord := addOrderOf_dvd_of_nsmul_eq_zero hq
    have : Fact p.Prime := ⟨hp⟩
    have := (Nat.dvd_prime hp).mp (hidx ▸ addOrderOf_dvd_natCard (QuotientAddGroup.mk x : G ⧸ L))
    rcases this with h1 | h1
    · exact hx0 (AddMonoid.addOrderOf_eq_one_iff.mp h1)
    · exact hm' (h1 ▸ hord)
  -- the first `j` where an element of `G[p^j]` leaves `H`
  let j₀ := Nat.find hex
  have hmono {i j : ℕ} (hij : i ≤ j) : K i ≤ K j := by
    intro x hx
    simp only [K, AddSubgroup.torsionBy.nsmul_iff] at hx ⊢
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [pow_add, mul_nsmul, hx, nsmul_zero]
  have hK0 : K 0 ≤ L := by
    intro x hx
    simp only [K, pow_zero, AddSubgroup.torsionBy.nsmul_iff, one_nsmul] at hx
    rw [hx]
    exact L.zero_mem
  have hj₀ : 1 ≤ j₀ := Nat.one_le_iff_ne_zero.mpr fun h0 => (Nat.find_eq_zero hex).mp h0 hK0
  refine ⟨j₀ - 1, fun j => ?_⟩
  rw [hcard]
  by_cases hj : j < j₀
  · have hk : K j ≤ L := by simpa using Nat.find_min hex hj
    simp only [hk, ↓reduceIte, one_mul]
    rw [show min (j₀ - 1) j = j by omega, show min (j₀ - 1 + 1) j = j by omega]
  · have hk : ¬ K j ≤ L := fun h => Nat.find_spec hex (le_trans (hmono (by omega)) h)
    simp only [hk, ↓reduceIte]
    rw [show min (j₀ - 1) j = j₀ - 1 by omega, show min (j₀ - 1 + 1) j = j₀ - 1 + 1 by omega,
      pow_succ]
    ring

end Box

/-! ### The symbol vanishes to order two at `y = 1`, for any offsets -/

/-- For any offsets, `b b* − 9 y^s = z² R` (with `z = y − 1`, `b* = y^s · (1 + y^-t + y^-t')`):
the two triad moves are three apart at `y = 1`. -/
theorem exists_symbol_eq_X_sq_mul (t t' : ℕ) :
    ∃ R : ℤ[X],
      (1 + (X + 1) ^ t + (X + 1) ^ t') * ((X + 1) ^ t' + (X + 1) ^ t + (X + 1) ^ (t + t')) -
          9 * (X + 1) ^ (t + t') = X ^ 2 * R := by
  let J : Ideal ℤ[X] := Ideal.span {X ^ 2}
  have hx : Ideal.Quotient.mk J X ^ 2 = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hpow (k : ℕ) : (Ideal.Quotient.mk J X + 1) ^ k = 1 + k * Ideal.Quotient.mk J X := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih]
      push_cast
      linear_combination (k : ℤ[X] ⧸ J) * hx
  have hmem : (1 + (X + 1) ^ t + (X + 1) ^ t') * ((X + 1) ^ t' + (X + 1) ^ t +
      (X + 1) ^ (t + t')) - 9 * (X + 1) ^ (t + t') ∈ J := by
    refine Ideal.Quotient.eq_zero_iff_mem.mp ?_
    simp only [map_sub, map_mul, map_add, map_pow, map_one, map_ofNat, hpow]
    push_cast
    linear_combination 2 * ((t : ℤ[X] ⧸ J) + t') ^ 2 * hx
  obtain ⟨R, hR⟩ := Ideal.mem_span_singleton'.mp hmem
  exact ⟨R, by rw [← hR, mul_comm]⟩

/-! ### Corank one on `3^a` notes, at order one -/

section CorankOne

/-- If `Q = c + Y W` with `c` a unit, `Q` is invertible modulo `Y^m`. -/
theorem exists_mul_eq_one_add_pow {S : Type*} [CommRing S] {Q c Y W : S} (hc : IsUnit c)
    (hQ : Q = c + Y * W) (m : ℕ) : ∃ Q' r, Q * Q' = 1 + Y ^ m * r := by
  set ci : S := ↑hc.unit⁻¹
  have hci : ci * c = 1 := hc.val_inv_mul
  set d := -(ci * W) * Y
  refine ⟨ci * ∑ i ∈ Finset.range m, d ^ i, -(-(ci * W)) ^ m, ?_⟩
  have hgeom := mul_neg_geom_sum d m
  have hQd : Q * ci = 1 - d := by rw [hQ]; linear_combination hci
  calc Q * (ci * ∑ i ∈ Finset.range m, d ^ i) = (1 - d) * ∑ i ∈ Finset.range m, d ^ i := by
        rw [← hQd]; ring
    _ = 1 - d ^ m := hgeom
    _ = 1 + Y ^ m * -(-(ci * W)) ^ m := by rw [mul_pow]; ring

/-- **Order one**: on `3^a` notes, if `t + t' ≢ 0 (mod 3)`, then `X − 1` lies in the ideal of
`F_3[X]` spanned by `1 + X^t + X^t'` and `X^(3^a) − 1`: the matrix `B` has corank one modulo 3
(`notes/problems/sandpile-tonnetz.md`, §4). With `a = 0` it needs nothing. -/
theorem X_sub_one_mem_span_three_pow (a t t' : ℕ) (h : a = 0 ∨ ¬ 3 ∣ t + t') :
    (X - 1 : (ZMod 3)[X]) ∈ Ideal.span {∑ i, (X : (ZMod 3)[X]) ^
      ((![0, (t : ZMod (3 ^ a)), (t' : ZMod (3 ^ a))] : Fin 3 → ZMod (3 ^ a)) i).val,
      X ^ (3 ^ a) - 1} := by
  by_cases ha : a = 0
  · subst ha
    simp only [pow_zero, pow_one]
    exact Ideal.subset_span (by simp)
  replace h := h.resolve_left ha
  set t₁ := (t : ZMod (3 ^ a)).val
  set t₂ := (t' : ZMod (3 ^ a)).val
  have hsum : ∑ i, (X : (ZMod 3)[X]) ^
      ((![0, (t : ZMod (3 ^ a)), (t' : ZMod (3 ^ a))] : Fin 3 → ZMod (3 ^ a)) i).val =
      1 + X ^ t₁ + X ^ t₂ := by
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, ZMod.val_zero, pow_zero, t₁, t₂]
  have h3 : (3 : (ZMod 3)[X]) = 0 := by
    have : ((3 : ℕ) : (ZMod 3)[X]) = 0 := by rw [← map_natCast C, ZMod.natCast_self, map_zero]
    exact_mod_cast this
  -- `1 + X^t₁ + X^t₂ = (X − 1) Q` with `Q(1) = t₁ + t₂`
  obtain ⟨W₁, hW₁⟩ := sub_one_dvd_geom_sum_sub (X : (ZMod 3)[X]) t₁
  obtain ⟨W₂, hW₂⟩ := sub_one_dvd_geom_sum_sub (X : (ZMod 3)[X]) t₂
  have hfac : 1 + X ^ t₁ + X ^ t₂ = (X - 1) * (((t₁ + t₂ : ℕ) : (ZMod 3)[X]) +
      (X - 1) * (W₁ + W₂)) := by
    have g₁ := geom_sum_mul (X : (ZMod 3)[X]) t₁
    have g₂ := geom_sum_mul (X : (ZMod 3)[X]) t₂
    push_cast
    linear_combination (X - 1) * hW₁ + (X - 1) * hW₂ - g₁ - g₂ + h3
  have hcast (u : ℕ) : (((u : ZMod (3 ^ a)).val : ℕ) : ZMod 3) = (u : ZMod 3) := by
    rw [ZMod.natCast_val, ZMod.cast_natCast (dvd_pow_self 3 ha)]
  have hunit : IsUnit (((t₁ + t₂ : ℕ) : (ZMod 3)[X])) := by
    rw [← map_natCast C]
    refine IsUnit.map C (Ne.isUnit ?_)
    push_cast
    rw [hcast, hcast, ← Nat.cast_add, Ne, ZMod.natCast_eq_zero_iff]
    exact h
  obtain ⟨Q', r, hQ'⟩ := exists_mul_eq_one_add_pow (Y := X - 1) (W := W₁ + W₂) hunit rfl (3 ^ a - 1)
  have hchar : (X - 1 : (ZMod 3)[X]) ^ (3 ^ a) = X ^ (3 ^ a) - 1 := by
    rw [sub_pow_char_pow, one_pow]
  rw [hsum, Ideal.mem_span_pair]
  refine ⟨Q', -r, ?_⟩
  rw [hfac, ← hchar]
  have hpow : (X - 1 : (ZMod 3)[X]) ^ (3 ^ a) = (X - 1) * (X - 1) ^ (3 ^ a - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num))]
  rw [hpow]
  linear_combination (X - 1) * hQ'

end CorankOne

/-! ### Reaching every note -/

section Reach

theorem reaches_comm {n : ℕ} (t t' : ℕ) : Reaches n t t' ↔ Reaches n t' t := by
  simp only [Reaches, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, sub_zero, Set.pair_comm]

theorem reaches_one (t t' : ℕ) : Reaches 1 t t' :=
  eq_top_iff.mpr fun x _ => by rw [Subsingleton.elim x 0]; exact zero_mem _

/-- On a note clock divisible by 3, offsets that are all multiples of 3 reach only a third. -/
theorem not_reaches_of_three_dvd {n : ℕ} (hn : 3 ∣ n) {t t' : ℕ} (ht : 3 ∣ t) (ht' : 3 ∣ t') :
    ¬ Reaches n t t' := by
  intro h
  let π : ZMod n →+ ZMod 3 := (ZMod.castHom hn (ZMod 3)).toAddMonoidHom
  have hle : AddSubgroup.closure
      {(![0, (t : ZMod n), (t' : ZMod n)] : Fin 3 → ZMod n) 1 -
        (![0, (t : ZMod n), (t' : ZMod n)] : Fin 3 → ZMod n) 0,
      (![0, (t : ZMod n), (t' : ZMod n)] : Fin 3 → ZMod n) 2 -
        (![0, (t : ZMod n), (t' : ZMod n)] : Fin 3 → ZMod n) 0} ≤ π.ker := by
    rw [AddSubgroup.closure_le]
    intro x hx
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, sub_zero, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;>
      simp [π, ZMod.natCast_eq_zero_iff, ht, ht']
  have h1 : (1 : ZMod n) ∈ π.ker := hle (h ▸ AddSubgroup.mem_top 1)
  have h1' : (ZMod.castHom hn (ZMod 3)) 1 = 0 := h1
  rw [map_one] at h1'
  exact one_ne_zero h1'

theorem reaches_three_pow' (a t t' : ℕ) (h : ¬ 3 ∣ t ∨ ¬ 3 ∣ t') : Reaches (3 ^ a) t t' := by
  rcases h with h | h
  · exact reaches_three_pow a t t' h
  · exact (reaches_comm t t').mpr (reaches_three_pow a t' t h)

/-- A note clock that is reached is reached on its factors. -/
theorem reaches_of_dvd {N n : ℕ} [NeZero N] (hN : N ∣ n) {t t' : ℕ} (h : Reaches n t t') :
    Reaches N t t' := by
  let π : ZMod n →+ ZMod N := (ZMod.castHom hN (ZMod N)).toAddMonoidHom
  have hsurj : Function.Surjective π := ZMod.ringHom_surjective _
  unfold Reaches at h ⊢
  have := congrArg (AddSubgroup.map π) h
  rw [AddMonoidHom.map_closure, ← AddMonoidHom.range_eq_map,
    AddMonoidHom.range_eq_top.mpr hsurj, Set.image_pair] at this
  simpa [π] using this

end Reach

/-! ### Moving the shape: translations and permutations of the offsets -/

section Normal

variable {n : ℕ} [NeZero n]

/-- The critical group of `L` is a subgroup of index 3 of that of `M`. -/
def TripledM {ι κ : Type*} [Fintype ι] [Fintype κ] (L : Matrix ι ι ℤ) (M : Matrix κ κ ℤ) :
    Prop :=
  ∃ f : Matrix.intCriticalGroup L →+ Matrix.intCriticalGroup M,
    Function.Injective f ∧ Nat.card (Matrix.intCriticalGroup M ⧸ f.range) = 3

/-- The conclusion of `OneFactorTripled` for one shape. -/
def Tripled (c : Fin 3 → ZMod n) : Prop :=
  TripledM (lapNote c) (lapTriad (3 : ℤ) (biadj c))

omit [NeZero n] in
theorem lapNote_comp_perm (c : Fin 3 → ZMod n) (σ : Equiv.Perm (Fin 3)) :
    lapNote (c ∘ σ) = lapNote c := by
  have h (d : Fin 3 → ZMod n) : lapNote d = (6 : ℕ) • (1 : Matrix (ZMod n) (ZMod n) ℤ) -
      (∑ i, ∑ j, shift (d j - d i) - ∑ i : Fin 3, shift (0 : ZMod n)) := by
    rw [lapNote, ← Finset.sum_sub_distrib]
    congr 2
    funext i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_self]
    abel
  have hs : ∑ i, ∑ j, shift ((c ∘ σ) j - (c ∘ σ) i) = ∑ i, ∑ j, shift (c j - c i) :=
    (Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ (fun j => shift (c j - c (σ i)))).trans
      (Equiv.sum_comp σ (fun i => ∑ j, shift (c j - c i)))
  rw [h, h, hs]

omit [NeZero n] in
theorem biadj_comp_perm (c : Fin 3 → ZMod n) (σ : Equiv.Perm (Fin 3)) :
    biadj (c ∘ σ) = biadj c :=
  Equiv.sum_comp σ (fun i => shift (c i))

theorem tripled_comp_perm (c : Fin 3 → ZMod n) (σ : Equiv.Perm (Fin 3)) (h : Tripled c) :
    Tripled (c ∘ σ) := by
  unfold Tripled
  rw [lapNote_comp_perm, biadj_comp_perm]
  exact h

/-- **Translating the shape** by `s` permutes the major triads (`biadj` is multiplied by the
step `s`) and leaves the note graph alone. -/
theorem tripled_add (c : Fin 3 → ZMod n) (s : ZMod n) (h : Tripled c) :
    Tripled (fun i => c i + s) := by
  have hN : lapNote (fun i => c i + s) = lapNote c := by
    simp [lapNote, add_sub_add_right_eq_sub]
  have hB : biadj (fun i => c i + s) = biadj c * shift s := by
    simp [biadj, Finset.sum_mul, shift_mul]
  have hss : shift (-s) * shift s = (1 : Matrix (ZMod n) (ZMod n) ℤ) := by
    rw [shift_mul, neg_add_cancel, shift_zero]
  have hss' : shift s * shift (-s) = (1 : Matrix (ZMod n) (ZMod n) ℤ) := by
    rw [shift_mul, add_neg_cancel, shift_zero]
  have hL : lapTriad (3 : ℤ) (biadj c * shift s) =
      Matrix.fromBlocks 1 0 0 (shift (-s)) * lapTriad (3 : ℤ) (biadj c) *
        Matrix.fromBlocks 1 0 0 (shift s) := by
    rw [lapTriad, lapTriad, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [Matrix.transpose_mul, shift_transpose]
    rw [(Commute.ofNat_right (shift (-s)) 3).eq, Matrix.mul_assoc, hss, Matrix.mul_one]
  have hdet (u : ZMod n) : IsUnit (Matrix.fromBlocks (1 : Matrix (ZMod n) (ZMod n) ℤ) 0 0
      (shift u)).det := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
    refine isUnit_iff_exists_inv.mpr ⟨(shift (-u)).det, ?_⟩
    rw [← Matrix.det_mul, shift_mul, add_neg_cancel, shift_zero, Matrix.det_one]
  unfold Tripled at h ⊢
  rw [hN, hB, hL]
  unfold TripledM at h ⊢
  obtain ⟨f, hf, hq⟩ := h
  let e := Matrix.intCriticalGroupEquivOfUnitMul (M := lapTriad (3 : ℤ) (biadj c)) (hdet (-s))
    (hdet s)
  refine ⟨e.symm.toAddMonoidHom.comp f, e.symm.injective.comp hf, ?_⟩
  rw [← hq]
  refine (Nat.card_congr (QuotientAddGroup.congr _ _ e.symm ?_).toEquiv).symm
  rw [AddMonoidHom.range_comp]
  rfl

end Normal

/-! ### Pattern 3 on every note clock -/

/-- Pattern 3 for the offsets `0, t, t'` that reach every note of any note clock. -/
theorem tripled_of_reaches {n : ℕ} [NeZero n] (t t' : ℕ) (h : Reaches n t t') :
    Tripled (![0, (t : ZMod n), (t' : ZMod n)] : Fin 3 → ZMod n) := by
  obtain ⟨a, n', hn', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (NeZero.ne n) 3 (by norm_num)
  have hn'c : Nat.Coprime n' 3 :=
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hn')
  by_cases hord : a ≠ 0 ∧ 3 ∣ t + t'
  · -- order two: Theorem H
    obtain ⟨e, rfl⟩ : ∃ e, a = e + 1 := ⟨a - 1, by omega⟩
    have h3 : ¬ (3 ∣ t ∧ 3 ∣ t') := fun ⟨h1, h2⟩ =>
      not_reaches_of_three_dvd (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _) h1 h2 h
    have h3' := hord.2
    rcases (by omega : (t % 3 = 1 ∧ t' % 3 = 2) ∨ (t % 3 = 2 ∧ t' % 3 = 1)) with
      ⟨ht, ht'⟩ | ⟨ht, ht'⟩
    · exact oneFactorTripled_three_pow_mul e n' t t' hn'c ht ht' h
    · have := oneFactorTripled_three_pow_mul e n' t' t hn'c ht' ht ((reaches_comm t t').mp h)
      have hσ : (![0, (t : ZMod (3 ^ (e + 1) * n')), (t' : ZMod (3 ^ (e + 1) * n'))] :
          Fin 3 → ZMod (3 ^ (e + 1) * n')) =
          (![0, (t' : ZMod (3 ^ (e + 1) * n')), (t : ZMod (3 ^ (e + 1) * n'))] :
            Fin 3 → ZMod (3 ^ (e + 1) * n')) ∘ Equiv.swap 1 2 := by
        funext i
        fin_cases i <;> rfl
      rw [hσ]
      exact tripled_comp_perm _ _ this
  · -- order one, or `3 ∤ n`: corank one on `3^a` notes
    have hN : Reaches (3 ^ a) t t' := reaches_of_dvd (dvd_mul_right _ _) h
    obtain ⟨f, hf, hq⟩ := oneFactorTripled_of_mem_span (n := 3 ^ a)
      (![0, (t : ZMod (3 ^ a)), (t' : ZMod (3 ^ a))] : Fin 3 → ZMod (3 ^ a)) hN
      (X_sub_one_mem_span_three_pow a t t' (by tauto))
    have := Matrix.finite_intCriticalGroup (lapTriad (3 : ℤ)
      (biadj (![0, (t : ZMod (3 ^ a)), (t' : ZMod (3 ^ a))] : Fin 3 → ZMod (3 ^ a))))
    obtain ⟨b, hb⟩ := exists_box_of_injective Nat.prime_three f hf hq
    obtain ⟨R, hR⟩ := exists_symbol_eq_X_sq_mul t t'
    exact oneFactorTripled_of_counts t t' b (counts_mul_of_counts (3 ^ a) n' t t' b hn'c R hR h hN hb)

/-- **Pattern 3 (`OneFactorTripled`) holds on every note clock and for every connected shape**:
the notes' sandpile group is a subgroup of index 3 of the triads' sandpile group. -/
theorem oneFactorTripled : OneFactorTripled := by
  intro n _ c hconn
  set t := (c 1 - c 0).val
  set t' := (c 2 - c 0).val
  have hc : c = fun i => (![0, (t : ZMod n), (t' : ZMod n)] : Fin 3 → ZMod n) i + c 0 := by
    funext i
    fin_cases i <;> simp [t, t']
  have hR : Reaches n t t' := by
    unfold Reaches
    simpa [t, t', ZMod.natCast_zmod_val] using hconn
  have := tripled_add _ (c 0) (tripled_of_reaches t t' hR)
  rw [← hc] at this
  exact this

/-- **Pattern 3 on the 12-note Tonnetz** (`c = ![0, 4, 9]`): the offsets reach every note, so by
`oneFactorTripled` the notes' sandpile group embeds as a subgroup of index 3 inside the triads'
sandpile group. -/
theorem oneFactorTripled_twelve :
    let c : Fin 3 → ZMod 12 := ![0, 4, 9]
    AddSubgroup.closure {c 1 - c 0, c 2 - c 0} = ⊤ ∧
      ∃ f : Matrix.intCriticalGroup (lapNote c) →+
          Matrix.intCriticalGroup (lapTriad (3 : ℤ) (biadj c)),
        Function.Injective f ∧ Nat.card (Matrix.intCriticalGroup (lapTriad (3 : ℤ) (biadj c)) ⧸
          f.range) = 3 := by
  intro c
  have hconn : AddSubgroup.closure {c 1 - c 0, c 2 - c 0} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have h1 : (1 : ZMod 12) ∈ AddSubgroup.closure {c 1 - c 0, c 2 - c 0} := by
      have hc1 : (4 : ZMod 12) ∈ AddSubgroup.closure {c 1 - c 0, c 2 - c 0} :=
        AddSubgroup.subset_closure (by simp [c])
      have hc2 : (9 : ZMod 12) ∈ AddSubgroup.closure {c 1 - c 0, c 2 - c 0} :=
        AddSubgroup.subset_closure (by simp [c])
      have heq : (1 : ZMod 12) = (9 : ZMod 12) - ((4 : ZMod 12) + 4) := by decide
      rw [heq]
      exact sub_mem hc2 (add_mem hc1 hc1)
    have hnat : (x.val • (1 : ZMod 12)) ∈ AddSubgroup.closure {c 1 - c 0, c 2 - c 0} :=
      nsmul_mem h1 x.val
    simpa [nsmul_eq_mul, ZMod.natCast_zmod_val] using hnat
  exact ⟨hconn, oneFactorTripled 12 c hconn⟩

end Sandpile
