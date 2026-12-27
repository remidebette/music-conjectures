module

public import MusicConjectures.Chords.BCIMinimalSolvable
public import MusicConjectures.Chords.BCIPrimitive
public import TauCeti.GroupTheory.GroupAction.Primitive.MultipleTransitivity
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification

/-!
# The whole conjecture, from the classification and one statement on each simple group

`BCIMinimalSolvable` proves the conjecture from the list of the primitive groups with a full cycle.
Here that list is replaced by the classification of finite simple groups, in Tau Ceti's statement
(`TauCeti.ClassificationStatement`), and by one statement on each simple group `T` of the
classification that is not commutative (`SimplePrimeOnce T n`): let `G` be a 2-transitive group on
`n` points, with a full cycle, that has `T` as a normal subgroup with trivial centraliser. Then `G`
contains all the even permutations, or some prime divides `n` and divides the order of `G` only
once.

Both are hypotheses, never axioms. The classification is proved in Lean by Axiom Math
(<https://github.com/AxiomMath/CFSG>), on another version of Lean, and is not imported. The second
follows from the list in G. A. Jones, *Primitive permutation groups containing a cycle*, Bull. Aust.
Math. Soc. 89 (2014), 159–165, Theorem 1.2, p. 160.

*Proof.* A primitive group with a full cycle, on `n` points, `n` not a prime, is 2-transitive
(`CFSG.burnside_schur`). By a theorem of Burnside (Tau Ceti), it has a normal subgroup that is
regular and elementary abelian, or simple and not commutative, with trivial centraliser. In the
first case `n` is a power of a prime, and it is not almost squarefree if `n > 4`.
-/

@[expose] public section

namespace OrbitCover.Squarefree

open Equiv.Perm TauCeti

/-- **The statement on one simple group** `T`, for `n` points (a hypothesis for general `T` and `n`,
meant for `T` not commutative and `n > 4` almost squarefree and not a prime). -/
def SimplePrimeOnce (T : Type) [Group T] (n : ℕ) : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (G : Subgroup (Equiv.Perm X)) (S : Subgroup G),
    MulAction.IsMultiplyPretransitive G X 2 → (∃ c ∈ G, IsFullCycle n c) → S.Normal →
      Subgroup.centralizer (S : Set G) = ⊥ → Nonempty (S ≃* T) → alternatingGroup X ≤ G ∨
        ∃ r : ℕ, r.Prime ∧ r ∣ n ∧ ¬ r ^ 2 ∣ Nat.card G

/-- An almost squarefree power of a prime is at most 4, or a prime. -/
theorem AlmostSquarefree.not_prime_pow {p d : ℕ} (h : AlmostSquarefree (p ^ d)) (hp : p.Prime)
    (h4 : 4 < p ^ d) : (p ^ d).Prime := by
  obtain rfl | hd | hd : d = 0 ∨ d = 1 ∨ 2 ≤ d := by omega
  · simp at h4
  · simpa [hd] using hp
  exfalso
  by_cases h2 : p = 2
  · subst h2
    refine h.1 (pow_dvd_pow 2 (by_contra fun h3 => ?_ : 3 ≤ d))
    have := Nat.pow_le_pow_right (n := 2) (by norm_num) (Nat.le_of_lt_succ (not_le.1 h3))
    omega
  · exact h.2 p hp h2 (by rw [← sq]; exact pow_dvd_pow p hd)

/-- The statement on the primitive groups with a full cycle, from the classification and the
statement on each simple group. -/
theorem primitivePrimeOnce_of_simplePrimeOnce (hC : ClassificationStatement.{0}) {n : ℕ}
    (hn : AlmostSquarefree n) (h4 : 4 < n) (hnp : ¬ n.Prime)
    (hS : ∀ i : CFSGIndex, ¬ IsMulCommutative i.Group → SimplePrimeOnce i.Group n) :
    PrimitivePrimeOnce n := by
  intro X _ _ G hG ⟨c, hc, h⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · exact .inl fun g _ => Subsingleton.elim 1 g ▸ one_mem G
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.1 (by rw [h.card_eq]; omega)
  have h2 := two_pretransitive_of_isFullCycle h hc (by omega) hnp
  have hmin := Subgroup.isMinimalNormal_socle_of_isMultiplyPretransitive_two (G := G) X
  rcases hmin.isMulCommutative_or_isSimpleGroup (Ω := X) with
    ⟨-, -, -, p, hp, -, d, hd⟩ | ⟨hprim, hfree, hs, hnc⟩
  · rw [h.card_eq] at hd
    subst hd
    exact absurd (hn.not_prime_pow hp h4) hnp
  · obtain ⟨i, ⟨e⟩⟩ := classificationStatement_iff.1 hC (Subgroup.socle G)
    exact hS i (fun hi => hnc (e.isMulCommutative.2 hi)) X G _ h2 ⟨c, hc, h⟩ hmin.normal
      (Subgroup.centralizer_eq_bot_of_isPreprimitive_of_not_isCancelSMul _ hfree) ⟨e⟩

/-- **The whole conjecture from the classification of finite simple groups and one statement on each
simple group of the list.** -/
theorem bciNoteClockConjecture_of_simplePrimeOnce (hC : ClassificationStatement.{0})
    (hS : ∀ n, AlmostSquarefree n → ¬ n.Prime → 4 < n → ∀ i : CFSGIndex,
      ¬ IsMulCommutative i.Group → SimplePrimeOnce i.Group n) : BCINoteClockConjecture :=
  bciNoteClockConjecture_of_solvableConj fun _ hd _ _ =>
    (minimalSolvable_of_primitivePrimeOnce hd fun n hn hp h4 =>
      primitivePrimeOnce_of_simplePrimeOnce hC (hd.of_dvd hn) h4 hp
        (hS n (hd.of_dvd hn) hp h4)).solvableConj

end OrbitCover.Squarefree
