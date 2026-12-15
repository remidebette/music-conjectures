module

public import PaperLib.GroupTheory.FiniteAbelian.PrimaryUlm
public import MusicConjectures.Chords.Sandpile
public import MusicConjectures.Chords.SandpileThreePart
public import TauCeti.Data.ZMod.Torsion
import all PaperLib.GroupTheory.FiniteAbelian.PrimaryUlm

/-!
# From torsion counts to an embedding of index `p`

The last, purely group-theoretic step of Theorem H (`notes/problems/sandpile-conjecture-h.md`):
once the number of elements killed by every power of every prime is known for two finite abelian
groups, an embedding of index `p` follows. The tool is the Ulm–Kaplansky invariant
`AddCommGroup.ulmInvariant G p k` of PaperLib (`PaperLib/GroupTheory/FiniteAbelian/PrimaryUlm.lean`,
AI-written and agent-reviewed; statements read): the number of cyclic summands `Z/p^(k+1)` of `G`,
and two finite abelian groups are isomorphic when all their invariants agree
(`AddCommGroup.nonempty_addEquiv_iff_forall_prime_ulmInvariant_eq`). The classical source is
I. Kaplansky, *Infinite Abelian Groups*, Univ. of Michigan Press, 1954 (revised 1969), §11 and
Thm 14 p. 27 (Ulm's theorem; for finite groups the invariants are the multiplicities of the
cyclic summands).

* `AddCommGroup.card_ulmSubgroup_mul_card_torsionBy`: `|p^k G ∩ G[p]| · |G[p^k]| = |G[p^(k+1)]|`.
* `AddCommGroup.ulmInvariant_eq_of_card_torsionBy_eq`: equal counts of the elements killed by
  the powers of `p` give equal invariants at `p`.
* `Sandpile.exists_injective_index_of_counts`: if `G` and `H` have the same counts at every prime
  `q ≠ p`, and at `p` the counts of `E_G` and `E_H` where `E_H` embeds in `E_G` with index `p`,
  then `H` embeds in `G` with index `p`.

Ours (no source was found for the last statement; it is elementary given Ulm's theorem).
-/

@[expose] public section

namespace AddCommGroup

/-- The elements of order dividing `p` among the multiples of `p^k`: multiplication by `p^k`
maps `G[p^(k+1)]` onto them with kernel `G[p^k]`. -/
theorem card_ulmSubgroup_mul_card_torsionBy (G : Type*) [AddCommGroup G] [Finite G] (p k : ℕ) :
    Nat.card (ulmSubgroup G p k) * Nat.card (AddSubgroup.torsionBy G ((p ^ k : ℕ) : ℤ)) =
      Nat.card (AddSubgroup.torsionBy G ((p ^ (k + 1) : ℕ) : ℤ)) := by
  set T := AddSubgroup.torsionBy G ((p ^ (k + 1) : ℕ) : ℤ)
  let f : T →+ G := (nsmulAddMonoidHom (p ^ k)).comp T.subtype
  have hrange : f.range = ulmSubgroup G p k := by
    ext y
    rw [AddMonoidHom.mem_range, mem_ulmSubgroup_iff]
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      rw [AddSubgroup.torsionBy.nsmul_iff] at hx
      refine ⟨⟨x, rfl⟩, ?_⟩
      change p • (p ^ k • x) = 0
      rw [smul_smul, ← pow_succ']
      exact hx
    · rintro ⟨⟨x, rfl⟩, hy⟩
      refine ⟨⟨x, ?_⟩, rfl⟩
      rw [AddSubgroup.torsionBy.nsmul_iff, pow_succ', ← smul_smul]
      exact hy
  have hker : Nat.card f.ker = Nat.card (AddSubgroup.torsionBy G ((p ^ k : ℕ) : ℤ)) := by
    refine Nat.card_congr ⟨fun x => ⟨x.1.1, ?_⟩, fun y => ⟨⟨y.1, ?_⟩, ?_⟩, ?_, ?_⟩
    · have := x.2
      rw [AddMonoidHom.mem_ker] at this
      rw [AddSubgroup.torsionBy.nsmul_iff]
      exact this
    · have hy := y.2
      rw [AddSubgroup.torsionBy.nsmul_iff] at hy ⊢
      rw [pow_succ', ← smul_smul, hy, smul_zero]
    · have hy := y.2
      rw [AddSubgroup.torsionBy.nsmul_iff] at hy
      rw [AddMonoidHom.mem_ker]
      exact hy
    · intro x; rfl
    · intro y; rfl
  have := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv, hrange, hker] at this
  exact this.symm

private lemma card_ulmSubgroup_eq_card_ulmQuotient_mul' {G : Type*} [AddCommGroup G]
    (p k : ℕ) :
    Nat.card (ulmSubgroup G p k) =
      Nat.card (UlmQuotient G p k) * Nat.card (ulmSubgroup G p (k + 1)) := by
  let N := (ulmSubgroup G p (k + 1)).addSubgroupOf (ulmSubgroup G p k)
  have hsub : Nat.card N = Nat.card (ulmSubgroup G p (k + 1)) :=
    Nat.card_congr ⟨fun x ↦ ⟨x.1.1, x.2⟩, fun y ↦ ⟨⟨y.1, ulmSubgroup_succ_le p k y.2⟩, y.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← hsub]
  exact AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup N

/-- **Invariants from counts.** Two finite abelian groups with as many elements killed by `p^j`,
for every `j`, have the same Ulm–Kaplansky invariants at `p`. -/
theorem ulmInvariant_eq_of_card_torsionBy_eq {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Finite G] [Finite H] (p : ℕ)
    (h : ∀ j : ℕ, Nat.card (AddSubgroup.torsionBy G ((p ^ j : ℕ) : ℤ)) =
      Nat.card (AddSubgroup.torsionBy H ((p ^ j : ℕ) : ℤ))) (k : ℕ) :
    ulmInvariant G p k = ulmInvariant H p k := by
  have hulm : ∀ k, Nat.card (ulmSubgroup G p k) = Nat.card (ulmSubgroup H p k) := by
    intro k
    have hG := card_ulmSubgroup_mul_card_torsionBy G p k
    have hH := card_ulmSubgroup_mul_card_torsionBy H p k
    rw [h (k + 1), ← hH, h k] at hG
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hG
  have hG := card_ulmSubgroup_eq_card_ulmQuotient_mul' (G := G) p k
  have hH := card_ulmSubgroup_eq_card_ulmQuotient_mul' (G := H) p k
  rw [hulm k, hH, hulm (k + 1)] at hG
  have hq : Nat.card (UlmQuotient G p k) = Nat.card (UlmQuotient H p k) :=
    (Nat.eq_of_mul_eq_mul_right Nat.card_pos hG).symm
  rw [ulmInvariant_def, ulmInvariant_def, hq]

/-- The elements of `Z/p^e` killed by `p^j`: `p^min(e, j)` of them. -/
theorem card_torsionBy_zmod_prime_pow (p e j : ℕ) [NeZero p] :
    Nat.card (AddSubgroup.torsionBy (ZMod (p ^ e)) ((p ^ j : ℕ) : ℤ)) = p ^ min e j := by
  rcases le_total j e with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [min_eq_right (by omega), pow_add,
      ← Nat.card_congr (TauCeti.zmodTorsionByEquiv (p ^ j) (p ^ d)).toEquiv, Nat.card_zmod]
  · have htop : AddSubgroup.torsionBy (ZMod (p ^ e)) ((p ^ j : ℕ) : ℤ) = ⊤ := by
      ext x
      simp only [AddSubgroup.torsionBy.nsmul_iff, AddSubgroup.mem_top, iff_true, nsmul_eq_mul]
      rw [(ZMod.natCast_eq_zero_iff _ _).2 (pow_dvd_pow p h), zero_mul]
    rw [htop, AddSubgroup.card_top, Nat.card_zmod, min_eq_left h]

/-- The elements of a product killed by `n`: the product of the counts. -/
theorem card_torsionBy_prod (A B : Type*) [AddCommGroup A] [AddCommGroup B] (n : ℤ) :
    Nat.card (AddSubgroup.torsionBy (A × B) n) =
      Nat.card (AddSubgroup.torsionBy A n) * Nat.card (AddSubgroup.torsionBy B n) := by
  rw [← Nat.card_prod]
  refine Nat.card_congr ⟨fun x => (⟨x.1.1, ?_⟩, ⟨x.1.2, ?_⟩), fun y => ⟨(y.1.1, y.2.1), ?_⟩,
    fun _ => rfl, fun _ => rfl⟩
  · have hx : n • x.1 = 0 := x.2
    exact congrArg Prod.fst hx
  · have hx : n • x.1 = 0 := x.2
    exact congrArg Prod.snd hx
  · have h1 : n • y.1.1 = 0 := y.1.2
    have h2 : n • y.2.1 = 0 := y.2.2
    show n • ((y.1.1, y.2.1) : A × B) = 0
    rw [Prod.smul_mk, h1, h2, Prod.mk_zero_zero]

end AddCommGroup

namespace Sandpile

open AddCommGroup

/-- **Index `p` from Ulm invariants** (ours). Let `G`, `H` be finite abelian groups with the same
Ulm–Kaplansky invariants at every prime `q ≠ p`, and `E_G`, `E_H` finite `p`-groups (no
invariant at `q ≠ p`) with the invariants of `G` and `H` at `p`. If `E_H` embeds in `E_G` with
`|E_G| = p |E_H|`, then `H` embeds in `G` with a quotient of order `p`. -/
theorem exists_injective_index_of_ulmInvariant {G H EG EH : Type*} [AddCommGroup G]
    [AddCommGroup H] [AddCommGroup EG] [AddCommGroup EH] [Finite G] [Finite H] [Finite EG]
    [Finite EH] (p : ℕ) (f₀ : EH →+ EG) (hf₀ : Function.Injective f₀)
    (hcard₀ : Nat.card EG = p * Nat.card EH)
    (hEG : ∀ q k, q.Prime → q ≠ p → ulmInvariant EG q k = 0)
    (hEH : ∀ q k, q.Prime → q ≠ p → ulmInvariant EH q k = 0)
    (hG : ∀ k, ulmInvariant G p k = ulmInvariant EG p k)
    (hH : ∀ k, ulmInvariant H p k = ulmInvariant EH p k)
    (hGH : ∀ q k, q.Prime → q ≠ p → ulmInvariant G q k = ulmInvariant H q k) :
    ∃ f : H →+ G, Function.Injective f ∧ Nat.card (G ⧸ f.range) = p := by
  classical
  obtain ⟨ι, P, e, hι, hP, -, ⟨isoH⟩⟩ := exists_pi_zmod_prime_pow_pos_addEquiv H
  have : Fintype ι := Fintype.ofFinite ι
  have : ∀ i, NeZero (P i ^ e i) := fun i => ⟨pow_ne_zero _ (hP i).ne_zero⟩
  let Y := ∀ i : {i : ι // P i ≠ p}, ZMod (P i ^ e i)
  have hulmZ : ∀ (i : ι) q k, q.Prime → ulmInvariant (ZMod (P i ^ e i)) q k =
      if q = P i ∧ e i = k + 1 then 1 else 0 := fun i q k hq =>
    ulmInvariant_zmod_prime_pow hq (hP i) (e i) k
  have hY : ∀ q k, q.Prime → ulmInvariant Y q k = if q = p then 0 else ulmInvariant H q k := by
    intro q k hq
    rw [ulmInvariant_pi _ hq k, ulmInvariant_congr isoH q k, ulmInvariant_pi _ hq k]
    simp only [hulmZ _ q k hq]
    split_ifs with hqp
    · subst hqp
      exact Finset.sum_eq_zero fun i _ => by simp [Ne.symm i.2]
    · rw [← Fintype.sum_subtype_add_sum_subtype (fun i => P i ≠ p)]
      have : ∑ i : {i : ι // ¬ P i ≠ p}, (if q = P i ∧ e i = k + 1 then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          have hi : P i = p := not_not.1 i.2
          simp [hi, hqp]
      rw [this, add_zero]
  have isoH' : Nonempty (H ≃+ Y × EH) := by
    rw [nonempty_addEquiv_iff_forall_prime_ulmInvariant_eq]
    intro q k hq
    rw [ulmInvariant_prod hq k, hY q k hq]
    by_cases hqp : q = p
    · subst hqp; simp [hH k]
    · simp [hqp, hEH q k hq hqp]
  have isoG : Nonempty (G ≃+ Y × EG) := by
    rw [nonempty_addEquiv_iff_forall_prime_ulmInvariant_eq]
    intro q k hq
    rw [ulmInvariant_prod hq k, hY q k hq]
    by_cases hqp : q = p
    · subst hqp; simp [hG k]
    · simp [hqp, hEG q k hq hqp, hGH q k hq hqp]
  obtain ⟨eH⟩ := isoH'
  obtain ⟨eG⟩ := isoG
  let g : Y × EH →+ Y × EG := AddMonoidHom.prodMap (AddMonoidHom.id Y) f₀
  have hg : Function.Injective g := by
    have hfun : ⇑g = Prod.map id f₀ := rfl
    rw [hfun]
    exact Function.injective_id.prodMap hf₀
  let f : H →+ G := eG.symm.toAddMonoidHom.comp (g.comp eH.toAddMonoidHom)
  have hf : Function.Injective f :=
    eG.symm.injective.comp (hg.comp eH.injective)
  refine ⟨f, hf, ?_⟩
  have hidx := f.range.index_mul_card
  rw [← Nat.card_congr (AddMonoidHom.ofInjective hf).toEquiv, Nat.card_congr eG.toEquiv,
    Nat.card_congr eH.toEquiv, Nat.card_prod, Nat.card_prod, hcard₀] at hidx
  change f.range.index = p
  have hpos : 0 < Nat.card Y * Nat.card EH := Nat.mul_pos Nat.card_pos Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [hidx]
  ring

/-- **Pattern 3 from the two 3-parts.** On a note clock where the triads' sandpile group has the
3-part `(b + 2, b + 1, b + 1)` and the notes' group `(b + 2, b + 1, b)` (given by the numbers of
elements killed by the powers of 3), the notes' group embeds in the triads' group with index 3,
as `OneFactorTripled` asks. The other primes come from `sameAwayFromThree`. -/
theorem oneFactorTripled_of_card_torsionBy {n : ℕ} [NeZero n] (c : Fin 3 → ZMod n) (b : ℕ)
    (hG : ∀ j : ℕ, Nat.card (AddSubgroup.torsionBy
        (Matrix.intCriticalGroup (lapTriad (3 : ℤ) (biadj c))) ((3 ^ j : ℕ) : ℤ)) =
      3 ^ (min (b + 2) j + min (b + 1) j + min (b + 1) j))
    (hH : ∀ j : ℕ, Nat.card (AddSubgroup.torsionBy
        (Matrix.intCriticalGroup (lapNote c)) ((3 ^ j : ℕ) : ℤ)) =
      3 ^ (min (b + 2) j + min (b + 1) j + min b j)) :
    ∃ f : Matrix.intCriticalGroup (lapNote c) →+
        Matrix.intCriticalGroup (lapTriad (3 : ℤ) (biadj c)),
      Function.Injective f ∧ Nat.card (Matrix.intCriticalGroup (lapTriad (3 : ℤ) (biadj c)) ⧸
        f.range) = 3 := by
  have := Matrix.finite_intCriticalGroup (lapTriad (3 : ℤ) (biadj c))
  have := Matrix.finite_intCriticalGroup (lapNote c)
  obtain ⟨f₀, hf₀, -⟩ := exists_injective_zmod_prod_index 3 b
  have hp3 : Nat.Prime 3 := Nat.prime_three
  have hulmE : ∀ (x y z : ℕ) (q k : ℕ), q.Prime → q ≠ 3 →
      ulmInvariant (ZMod (3 ^ x) × ZMod (3 ^ y) × ZMod (3 ^ z)) q k = 0 := by
    intro x y z q k hq hq3
    rw [ulmInvariant_prod hq, ulmInvariant_prod hq, ulmInvariant_zmod_prime_pow hq hp3,
      ulmInvariant_zmod_prime_pow hq hp3, ulmInvariant_zmod_prime_pow hq hp3]
    simp [hq3]
  have hcountE : ∀ (x y z j : ℕ), Nat.card (AddSubgroup.torsionBy
      (ZMod (3 ^ x) × ZMod (3 ^ y) × ZMod (3 ^ z)) ((3 ^ j : ℕ) : ℤ)) =
        3 ^ (min x j + min y j + min z j) := by
    intro x y z j
    rw [card_torsionBy_prod, card_torsionBy_prod, card_torsionBy_zmod_prime_pow,
      card_torsionBy_zmod_prime_pow, card_torsionBy_zmod_prime_pow, pow_add, pow_add, mul_assoc]
  refine exists_injective_index_of_ulmInvariant 3 f₀ hf₀ ?_ (hulmE _ _ _) (hulmE _ _ _)
    (ulmInvariant_eq_of_card_torsionBy_eq 3 fun j => by rw [hG j, hcountE])
    (ulmInvariant_eq_of_card_torsionBy_eq 3 fun j => by rw [hH j, hcountE])
    (fun q k hq hq3 => ulmInvariant_eq_of_card_torsionBy_eq q
      (fun j => sameAwayFromThree n c q j hq hq3) k)
  simp only [Nat.card_prod, Nat.card_zmod]
  ring

end Sandpile
