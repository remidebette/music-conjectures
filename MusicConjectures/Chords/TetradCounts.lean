module

public import Mathlib.Combinatorics.Colex
public import MusicConjectures.Chords.TetradClasses
public import MusicConjectures.Chords.TetradPeriodic

/-!
# Two counts that tell four-note chords apart by the nerves of their covers

Between the chords of an orbit cover, count the walks of `m` steps over each interval `d`, a step
going from a chord to a chord with a common note. A nerve isomorphism of two chords with no period
renames the intervals and keeps these numbers. It also keeps the subgroups they define: the
intervals with the same number of walks generate as many intervals on both sides
(`card_closure_le`), and this is a greatest common divisor (`card_closure_eq`).

* `walkKey` : for each number of steps, the number of closed walks, and the sum over the intervals
  of the number of walks times that greatest common divisor.
* `walkKey_eq_of_nerveIso` : **two chords of four notes with no period and with isomorphic nerves
  have the same `walkKey`**, on any number of degrees.
* `tetradNerveConverse_of_counts` : so a finite check is enough on `n` degrees: the numbers of walks
  between two notes settle a chord, or it is an affine image of a chord of a list, whose members
  have a period or have different `walkKey`s.

The check is run in `TetradTo26`, `TetradTo30`, `TetradTo36`, `TetradTo44` and `TetradBelow48`.

A step towards the theorem of H. Koike and I. Kovács ("Isomorphic tetravalent cyclic Haar graphs",
Ars Math. Contemp. 7 (2014), 215–235, arXiv:1212.3208, Theorem 1.1, p. 2), by another proof.
-/

@[expose] public section

open Finset

namespace OrbitCover

variable {n : ℕ} [NeZero n]

/-- The size of the subgroup that a set of intervals generates. -/
theorem card_closure_eq (S : Finset (ZMod n)) :
    Nat.card (AddSubgroup.closure (S : Set (ZMod n))) = n / n.gcd (S.gcd ZMod.val) := by
  have hcast : (S.image fun d => (d.val : ℤ)).gcd id = ((S.gcd ZMod.val : ℕ) : ℤ) := by
    rw [Finset.gcd_image]
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S _ ih => rw [Finset.gcd_insert, Finset.gcd_insert, ih]; rfl
  have : AddSubgroup.closure (S : Set (ZMod n)) =
      AddSubgroup.zmultiples ((S.gcd ZMod.val : ℕ) : ZMod n) := by
    have h := congrArg (AddSubgroup.map (Int.castAddHom (ZMod n)))
      (Int.closure_eq_zmultiples_finsetGcd (S.image fun d => (d.val : ℤ)))
    rw [AddMonoidHom.map_closure, AddMonoidHom.map_zmultiples, hcast] at h
    simpa [Set.image_image] using h
  rw [this, Nat.card_zmultiples, ZMod.addOrderOf_coe _ (NeZero.ne n)]

/-- The greatest common divisor of `n` and of the positions below `n` where the digit in base `X` of
`r` is `v`. -/
def digitGcd (n X r v : ℕ) : ℕ :=
  (List.range n).foldr (fun d g => if r / X ^ d % X = v then Nat.gcd d g else g) n

theorem digitGcd_eq (X r v : ℕ) : digitGcd n X r v =
    n.gcd ((univ.filter fun d : ZMod n => r / X ^ d.val % X = v).gcd ZMod.val) := by
  have key : ∀ (k : ℕ) (l : List ℕ),
      k ∣ l.foldr (fun d g => if r / X ^ d % X = v then Nat.gcd d g else g) n ↔
        k ∣ n ∧ ∀ d ∈ l, r / X ^ d % X = v → k ∣ d := by
    intro k l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.foldr_cons]
      split_ifs with ha
      · rw [Nat.dvd_gcd_iff, ih]; simp only [List.mem_cons, forall_eq_or_imp]; tauto
      · rw [ih]; simp only [List.mem_cons, forall_eq_or_imp]; tauto
  refine Nat.dvd_left_iff_eq.mp fun k => ?_
  rw [digitGcd, key, Nat.dvd_gcd_iff, Finset.dvd_gcd_iff]
  refine and_congr_right fun _ => ⟨fun h d hd => ?_, fun h d hd hv => ?_⟩
  · exact h _ (List.mem_range.mpr d.val_lt) (mem_filter.mp hd).2
  · have hdn := ZMod.val_cast_of_lt (List.mem_range.mp hd)
    have := h (d : ZMod n) (mem_filter.mpr ⟨mem_univ _, by rw [hdn]; exact hv⟩)
    rwa [hdn] at this

/-- Two numbers read on the walks of each length from one to `K` in the cover of `A`: how many are
closed, and the sum over the intervals `d` of the number of walks over `d` times the greatest common
divisor of `n` and the intervals with as many walks. -/
def walkKey (A : Finset (ZMod n)) (X K : ℕ) : List (ℕ × ℕ) :=
  (walkCodes A X K).map fun r =>
    (r % X, ∑ d : ZMod n, r / X ^ d.val % X * digitGcd n X r (r / X ^ d.val % X))

/-- **Two chords of four notes with isomorphic nerves have the same numbers**, when the first has no
period. -/
theorem walkKey_eq_of_nerveIso (hn : 2 ≤ n) (X K : ℕ) (hX : 16 ^ K < X) {A B : Finset (ZMod n)}
    (hA : A.card = 4) (hB : B.card = 4)
    (hper : Function.Injective fun x : ZMod n => A.image (x - ·)) (h : NerveIso A B) :
    walkKey A X K = walkKey B X K := by
  obtain ⟨e, he⟩ := h
  choose Y hY using blocks_of_nerveIso (hA.trans hB.symm) e he
  have hinj := rename_injective hper hY
  let σ : Equiv.Perm (ZMod n) := Equiv.ofBijective Y (Finite.injective_iff_bijective.mp hinj)
  have hw : ∀ m x y, walks B m 0 (σ x - σ y) = walks A m 0 (x - y) := by
    intro m x y
    have := walks_rename_degree hY hinj m 0 x y
    rwa [zero_add, zero_add, sub_sub_sub_cancel_right] at this
  rw [walkKey, walkKey, walkCodes, walkCodes, List.map_map, List.map_map]
  refine List.map_congr_left fun m hm => ?_
  have hm' : m + 1 ≤ K := List.mem_range.mp hm
  have hlt : 16 ^ (m + 1) < X := lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) hm') hX
  have dA := fun d => (walks_eq_digit A X (m + 1) hn (by rw [hA]; exact hlt) d).symm
  have dB := fun d => (walks_eq_digit B X (m + 1) hn (by rw [hB]; exact hlt) d).symm
  have hg : ∀ v, digitGcd n X (walkCode A X ^ (m + 1) % (X ^ n - 1)) v =
      digitGcd n X (walkCode B X ^ (m + 1) % (X ^ n - 1)) v := by
    intro v
    have hc : n / digitGcd n X (walkCode A X ^ (m + 1) % (X ^ n - 1)) v =
        n / digitGcd n X (walkCode B X ^ (m + 1) % (X ^ n - 1)) v := by
      rw [digitGcd_eq, digitGcd_eq, ← card_closure_eq, ← card_closure_eq]
      simp only [dA, dB]
      refine le_antisymm (card_closure_le σ.injective fun a ha x => ?_)
        (card_closure_le σ.symm.injective fun a ha x => ?_) <;>
      refine AddSubgroup.subset_closure ?_ <;>
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha ⊢
      · rw [hw, add_sub_cancel_left, ha]
      · rw [← hw, σ.apply_symm_apply, σ.apply_symm_apply, add_sub_cancel_left, ha]
    have dvd : ∀ r, digitGcd n X r v ∣ n := fun r => by rw [digitGcd_eq]; exact Nat.gcd_dvd_left _ _
    rw [← Nat.div_div_self (dvd _) (NeZero.ne n), hc, Nat.div_div_self (dvd _) (NeZero.ne n)]
  simp only [Function.comp, hg, dA, dB]
  refine Prod.ext ?_ ?_
  · have h₁ := dA 0
    have h₂ := dB 0
    rw [ZMod.val_zero, pow_zero, Nat.div_one] at h₁ h₂
    have := hw (m + 1) 0 0
    rw [sub_self, sub_self] at this
    exact h₁.trans (this.symm.trans h₂.symm)
  · refine Fintype.sum_equiv (σ.trans (Equiv.subRight (σ 0))) _ _ fun d => ?_
    simp only [Equiv.trans_apply, Equiv.subRight_apply, hw, sub_zero]

theorem differ_comm (X : ℕ) (L : List ℕ) (d d' : ℕ) : differ X L d d' = differ X L d' d := by
  simp only [differ, bne_comm]

omit [NeZero n] in
/-- `noSwap` does not depend on the order of the two last notes. -/
theorem noSwap_swap {X : ℕ} {L : List ℕ} {p q r t : ZMod n} (h : noSwap X L p q r t = true) :
    noSwap X L p q t r = true := by
  simp only [noSwap, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩ := h
  rw [differ_comm X L (p - r).val, differ_comm X L (q - r).val] at h₁
  exact ⟨⟨⟨⟨⟨h₁, h₃⟩, h₂⟩, h₅⟩, h₄⟩, h₆.symm⟩

/-- A set of degrees as a number, with a binary digit for each degree. -/
def setCode (T : Finset (ZMod n)) : ℕ := ∑ x ∈ T, 2 ^ x.val

theorem setCode_injective : Function.Injective (setCode (n := n)) := by
  intro S T h
  have e : ∀ T : Finset (ZMod n), setCode T = ∑ i ∈ T.image ZMod.val, 2 ^ i := fun T =>
    (sum_image (ZMod.val_injective n).injOn).symm
  rw [e, e] at h
  exact image_injective (ZMod.val_injective n) (geomSum_injective le_rfl h)

/-- **The computation that settles four notes on `n` degrees.** The numbers of walks between two
notes settle every chord, but the images of the chords of two lists: `P`, of chords settled by
another theorem, and `L`, of chords with no period that the numbers of `walkKey` tell apart. -/
theorem tetradNerveConverse_of_counts (hn : 2 ≤ n) (X K : ℕ) (hX : 16 ^ K < X) (X' K' : ℕ)
    (hX' : 16 ^ K' < X') (G : List (ZMod n)) (o : ZMod n)
    (hG : ∀ d : ZMod n, d ≠ 0 → d ≠ o → ∃ u v : ZMod n, u * v = 1 ∧ u * d ∈ G)
    (U : List (ZMod n)) (hU : ∀ u ∈ U, ∃ v : ZMod n, u * v = 1) (P L : List (Finset (ZMod n)))
    (h : ∀ g ∈ G, ∀ b c : ZMod n, b.val < c.val → ({0, g, b, c} : Finset (ZMod n)).card = 4 →
      (noSwap X (walkCodes {0, g, b, c} X K) 0 g b c = true ∧
        ∀ t : ZMod n, 4 * t = 0 → t ≠ 0 →
          ({0, g, b, c} : Finset (ZMod n)).image (t + ·) ≠ {0, g, b, c}) ∨
      ∃ u ∈ U, ∃ a ∈ [0, g, b, c],
        ([0, g, b, c].map fun x => 2 ^ (u * x + -(u * a)).val).sum ∈ (P ++ L).map setCode)
    (hP : ∀ T ∈ P, T.card = 4 ∧ Settled T)
    (hL' : (L.all fun T => decide (T.card = 4 ∧
      ∀ t : ZMod n, 4 * t = 0 → t ≠ 0 → T.image (t + ·) ≠ T)) = true)
    (hLn : (L.map fun T => walkKey T X' K').Nodup) : TetradNerveConverse n := by
  have hL := fun T hT => of_decide_eq_true (List.all_eq_true.mp hL' T hT)
  have card4 : ∀ T ∈ P ++ L, T.card = 4 := fun T hT =>
    (List.mem_append.mp hT).elim (fun h => (hP T h).1) fun h => (hL T h).1
  have left : ∀ g ∈ G, ∀ b c : ZMod n, ({0, g, b, c} : Finset (ZMod n)).card = 4 →
      (noSwap X (walkCodes {0, g, b, c} X K) 0 g b c = true ∧
        ∀ t : ZMod n, 4 * t = 0 → t ≠ 0 →
          ({0, g, b, c} : Finset (ZMod n)).image (t + ·) ≠ {0, g, b, c}) ∨
      ∃ T ∈ P ++ L, ∃ u v : ZMod n, u * v = 1 ∧
        ∃ t : ZMod n, ({0, g, b, c} : Finset (ZMod n)).image (fun x => u * x + t) = T := by
    -- the two last notes can be exchanged
    have lt : ∀ g ∈ G, ∀ b c : ZMod n, b.val < c.val → ({0, g, b, c} : Finset (ZMod n)).card = 4 →
        (noSwap X (walkCodes {0, g, b, c} X K) 0 g b c = true ∧
          ∀ t : ZMod n, 4 * t = 0 → t ≠ 0 →
            ({0, g, b, c} : Finset (ZMod n)).image (t + ·) ≠ {0, g, b, c}) ∨
        ∃ T ∈ P ++ L, ∃ u v : ZMod n, u * v = 1 ∧
          ∃ t : ZMod n, ({0, g, b, c} : Finset (ZMod n)).image (fun x => u * x + t) = T := by
      intro g hg b c hbc hA
      refine (h g hg b c hbc hA).imp_right ?_
      rintro ⟨u, hu, a, -, hT⟩
      obtain ⟨v, huv⟩ := hU u hu
      obtain ⟨T, hT, hTc⟩ := List.mem_map.mp hT
      have hinj : Function.Injective fun x : ZMod n => u * x + -(u * a) := fun x y hxy => by
        have hxy' : u * x = u * y := add_right_cancel hxy
        linear_combination v * hxy' - (x - y) * huv
      have e : ([0, g, b, c] : List (ZMod n)).toFinset = {0, g, b, c} := by simp
      have hnd : ([0, g, b, c] : List (ZMod n)).Nodup :=
        Multiset.coe_nodup.mp (Multiset.toFinset_card_eq_card_iff_nodup.mp
          ((congrArg card e).trans hA))
      refine ⟨T, hT, u, v, huv, -(u * a), (setCode_injective ?_).symm⟩
      rw [hTc, setCode, sum_image hinj.injOn, ← e, List.sum_toFinset _ hnd]
    intro g hg b c hA
    rcases lt_trichotomy b.val c.val with hbc | hbc | hbc
    · exact lt g hg b c hbc hA
    · have : ({0, g, b, c} : Finset (ZMod n)).card ≤ 3 := by
        rw [ZMod.val_injective n hbc, pair_eq_singleton]; exact card_le_three
      omega
    · have hswap : ({0, g, b, c} : Finset (ZMod n)) = {0, g, c, b} := by rw [pair_comm b c]
      rw [hswap] at hA ⊢
      exact (lt g hg c b hbc hA).imp_left fun ⟨h₁, h₂⟩ => ⟨noSwap_swap h₁, h₂⟩
  refine tetradNerveConverse_of_classes hn X K hX G o hG (P ++ L) left fun T hT T' hT' hN => ?_
  · rcases List.mem_append.mp hT with h₁ | h₁
    · exact (hP T h₁).2 T' (card4 T' hT') hN
    rcases List.mem_append.mp hT' with h₂ | h₂
    · exact ((hP T' h₂).2 T (card4 T hT) hN.symm).symm
    have := List.inj_on_of_nodup_map hLn h₁ h₂ (walkKey_eq_of_nerveIso hn X' K' hX' (hL T h₁).1
      (hL T' h₂).1 (injective_blocks_of_forall (hL T h₁).1 (hL T h₁).2) hN)
    subst this
    exact ⟨1, 1, 0, one_mul 1, by simp⟩

/-- A list of chords with a period is settled. -/
theorem settled_of_forall_period (P : List (Finset (ZMod n))) (h : (P.all fun T => decide
    (T.card = 4 ∧ ∃ t : ZMod n, t ≠ 0 ∧ T.image (0 - ·) = T.image (t - ·))) = true) :
    ∀ T ∈ P, T.card = 4 ∧ Settled T := fun T hT => by
  obtain ⟨h4, t, ht, htT⟩ := of_decide_eq_true (List.all_eq_true.mp h T hT)
  exact ⟨h4, settled_of_period h4 fun hinj => ht (hinj htT).symm⟩

end OrbitCover
