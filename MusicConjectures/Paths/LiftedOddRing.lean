module

public import MusicConjectures.Paths.LiftedEvenIndex
public import MusicConjectures.Paths.LiftedZigzag
public import MusicConjectures.Paths.OddRingRows

/-!
# Two bundles with even shifts, an even number of columns

Two tours modulo the step `s` (`LiftedTours.lean`), `s` of even order `m ≥ 6`, an even number
`d ≥ 6` of classes, and both shifts even. An edge of the second tour joins two columns of the first
that are an even number of places apart. Each tour gives away all the edges of its last gap, as in
`LiftedZigzag.lean`, and the first makes a single exchange in every other gap but the first.

* `isHamiltonDecomposableInto_of_even_shifts'`: the two bundles and the step `s` split into three
  Hamilton cycles.
* `exists_even_edge`: such an edge exists unless a homomorphism to `ZMod 2` sends `s` to 0 and the
  two other steps to 1, that is, unless the graph of the classes is bipartite. In that case a parity
  argument excludes these exchanges.
* **`isHamiltonDecomposableInto_of_not_bipartite`**, in any finite commutative group: the steps `s`,
  `r`, `t` generate it, `s` has even order 6 or more and even index 8 or more, `r`, `-r`, `t`, `-t`
  are different modulo `s`, and there is no such homomorphism. Three Hamilton cycles. Nothing is
  asked of the shifts.

The exchange of a whole gap is that of J. Liu, J. Combin. Theory Ser. B 88 (2003), quoted by
E. E. Westlund, Discrete Math. 331 (2014) 117–132, Theorem 4.9 p. 121. The statement is a case of
Theorem 3.4 p. 119 there; the proof is ours.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph

universe v

variable {A : Type v} [AddCommGroup A] {s : A} {m d : ℕ} {c c' : ℤ} {p q : ℤ → A}

/-- A single exchange in every gap from 1 to `d - 2`, at the heights of `heights a`. -/
def ring (m d a g : ℕ) (y : ℤ) : Prop := (1 ≤ g ∧ g + 1 < d) ∧ (m : ℤ) ∣ y - heights a g

theorem exchanges_ring {a : ℕ} (hd : d % 2 = 0) (hm : m % 2 = 0) (h6 : 6 ≤ m) (oa : a % 2 = 1)
    (ad : a + 5 ≤ d) : Exchanges m d (ring m d a) where
  per g y y' h h' := ⟨h'.1, by convert Int.dvd_sub h'.2 h using 1; ring⟩
  supp g y h := h.1
  up g y h h' := by
    have := small (Int.dvd_sub h'.2 h.2) (by omega) (by omega); omega
  side g y h h' := by
    have h1 := Int.dvd_sub h'.2 h.2
    have a1 := heights_nonneg a g
    have a2 := heights_le a g
    have b1 := heights_nonneg a (g + 1)
    have b2 := heights_le a (g + 1)
    have h2 := small h1 (by omega) (by omega)
    have h3 : heights a g = heights a (g + 1) := by omega
    unfold heights at h3
    split_ifs at h3 <;> omega
  last y h := by
    have h1 := (Int.natCast_dvd_natCast.2 (Nat.dvd_of_mod_eq_zero hm)).trans h.2
    have h2 : heights a (d - 2) % 2 = 1 := by unfold heights; split_ifs <;> omega
    push_cast at h1
    omega

/-- Joining, the first tour well read. The last edge of the second tour goes from the column 0 of
the first to its column `X`, where the two exchanges have the parity of `b`. -/
theorem isHamiltonDecomposableInto_of_aligned_ring [Finite A] (T : Tour s m d p c)
    (T' : Tour s m d q c') (hd : d % 2 = 0) (hm : m % 2 = 0) (h6 : 6 ≤ m)
    (D : Disjoint (graph s p) (graph s q)) {G : SimpleGraph A}
    (hG : graph s p ⊔ graph s q ⊔ circulantGraph {s} = G) {X a : ℕ} {b : ℤ} (X2 : 2 ≤ X)
    (Xd : X + 1 < d) (eX : X % 2 = 0) (q0 : ∀ y, pt s q (d - 1 : ℕ) y = pt s p (0 : ℕ) y)
    (qX : ∀ y, pt s q (0 : ℕ) y = pt s p X (y + b)) (oa : a % 2 = 1) (ad : a + 5 ≤ d)
    (par : (heights a X - b) % 2 = 0 ∧ (heights a (X - 1) - b) % 2 = 0)
    (hc : c % 2 = 0) (hc' : c' % 2 = 0) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
  have h2m : (2 : ℤ) ∣ m := by exact_mod_cast Nat.dvd_of_mod_eq_zero hm
  have S := exchanges_ring hd hm h6 oa ad
  refine isHamiltonDecomposableInto_of_rows_columns T T' (by omega) hm (by omega) D hG (by omega) Xd
    q0 qX S (S.connected_of_rows T (by omega) hm (by omega)
      fun {α β} per straight turn left right => ?_) (fun y h => ?_)
      fun {α ρ} per rung vert zN zX => ?_
  · exact ring_rows hm h6 (by omega) oa (by omega) per
      (fun g hg y h => straight g hg y (fun h' => (h h'.1.1).1 h'.2) fun h' => (h h'.1.1).2 h'.2)
      (fun g h1 h2 => turn g h2 _ ⟨⟨h1, by omega⟩, by simp⟩) left right
  · rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> have := h2m.trans h <;> omega
  · refine ring_columns (r := heights a) (c := c) (w := c' + b) (by omega) X2
      (show X < d - 1 by omega) eX (by omega) per (fun g h1 h2 => ?_)
      (fun g h1 h2 h3 y h5 h6 => vert g (by omega) y ?_ (by omega)) zN zX
      (fun y h1 h2 => vert (d - 1) (by omega) y ?_ (by omega))
      fun y h1 h2 h3 => vert X (by omega) y ?_ (by omega)
    · have h : ring m d a g (heights a g) := ⟨⟨h1, by omega⟩, by simp⟩
      exact ⟨rung g (by omega) _ (by omega) (Or.inr (Or.inl h)),
        rung g (by omega) _ (by omega) (Or.inr (Or.inr (by simpa using h)))⟩
    · rintro (⟨h, -⟩ | ⟨h, -⟩ | h | ⟨-, h⟩)
      exacts [by omega, by omega, h5 h.2, h6 (by have := h.1; omega) h.2]
    · rintro (⟨h, -⟩ | ⟨-, h⟩ | h | ⟨-, h⟩)
      exacts [by omega, by omega, by have := h.1; omega, h2 h.2]
    · rintro (⟨h, -⟩ | ⟨h, -⟩ | h | ⟨-, h⟩)
      exacts [by omega, by omega, h3 h.2, h2 h.2]

/-- **Two bundles with even shifts, an even number of classes.** The edge of the second tour at the
place `k` joins two places of the first an even number of steps apart. -/
theorem isHamiltonDecomposableInto_of_even_shifts' [Finite A] (T : Tour s m d p c)
    (T' : Tour s m d q c') (hd : d % 2 = 0) (hd6 : 6 ≤ d) (hm : m % 2 = 0) (h6 : 6 ≤ m)
    (hc : c % 2 = 0) (hc' : c' % 2 = 0) (D : Disjoint (graph s p) (graph s q)) {G : SimpleGraph A}
    (hG : graph s p ⊔ graph s q ⊔ circulantGraph {s} = G) {k i j η θ : ℤ} (h1 : q k = pt s p i η)
    (h2 : q (k + 1) = pt s p j θ) (e : (j - i) % 2 = 0) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
  obtain ⟨T₂, G₂⟩ := T'.read (Or.inl rfl) (k + 1) 0
  -- the first tour, read from the place `i` in the direction `ε`
  have go : ∀ ε : ℤ, ε = 1 ∨ ε = -1 → ∀ (X a : ℕ) (n : ℤ), 2 ≤ X → X + 1 < d → X % 2 = 0 →
      ε * (j - i) = X + n * d → a % 2 = 1 → a + 5 ≤ d →
      (heights a X - (θ - η)) % 2 = 0 ∧ (heights a (X - 1) - (θ - η)) % 2 = 0 →
      PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
    intro ε hε X a n X2 Xd eX hX oa ad par
    obtain ⟨T₁, G₁⟩ := T.read hε i (η + c')
    have ε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> rfl
    have ec : (ε * c) % 2 = 0 := by rcases hε with rfl | rfl <;> omega
    have enc : (n * (ε * c)) % 2 = 0 := by rw [Int.mul_emod, ec]; simp
    refine isHamiltonDecomposableInto_of_aligned_ring T₁ T₂ hd hm h6 (by rw [G₁, G₂]; exact D)
      (by rw [G₁, G₂]; exact hG) (X := X) (a := a) (b := θ - (η + c') + n * (ε * c)) X2 Xd eX
      (fun y => ?_) (fun y => ?_) oa ad (by omega) ec (by omega)
    · have h3 := T'.pt_shift 1 k 0
      simp only [pt, zero_smul, add_zero, one_mul, zero_add] at h3
      rw [pt, show (1 : ℤ) * ((d - 1 : ℕ) : ℤ) + (k + 1) = k + d by omega, h3, h1]
      simp only [pt, Nat.cast_zero, mul_zero, zero_add]; module
    · have e : j = ε * X + i + (ε * n) * d := by linear_combination ε * hX - (j - i) * ε2
      rw [e, T.pt_shift] at h2
      rw [pt, Nat.cast_zero, mul_zero, zero_add, h2]
      simp only [pt]; module
  have ne : ¬ (d : ℤ) ∣ j - i := by
    rintro ⟨n, hn⟩
    have h3 : pt s q (k + 1) (η - n * c - θ) = pt s q k 0 := by
      rw [show j = i + n * d by linarith, T.pt_shift] at h2
      rw [pt, h2, show pt s q k 0 = q k by simp [pt], h1]; simp only [pt]; module
    have := small (T'.inj h3) (by omega) (by omega)
    omega
  have r0 := Int.emod_nonneg (j - i) (show (d : ℤ) ≠ 0 by omega)
  have r1 := Int.emod_lt_of_pos (j - i) (show (0 : ℤ) < d by omega)
  have r2 : (j - i) % d ≠ 0 := fun h => ne (Int.dvd_of_emod_eq_zero h)
  have r3 := Int.emod_add_mul_ediv (j - i) d
  have r4 : (j - i) % d % 2 = 0 := by
    rw [Int.emod_emod_of_dvd _ (by exact_mod_cast Nat.dvd_of_mod_eq_zero hd)]; exact e
  set x := (j - i) % (d : ℤ)
  set n := (j - i) / (d : ℤ)
  have up : (x.toNat : ℤ) = x := Int.toNat_of_nonneg r0
  have down : ((d - x).toNat : ℤ) = d - x := Int.toNat_of_nonneg (by omega)
  have hup : (1 : ℤ) * (j - i) = x.toNat + n * d := by rw [up]; linarith
  have hdown : (-1 : ℤ) * (j - i) = (d - x).toNat + (-n - 1) * d := by rw [down]; linarith
  -- the exchanges beside `X` are at the heights 0 and 2, or 1 and 3
  have low : ∀ X, 2 ≤ X → X % 2 = 0 → heights (X - 1) X = 2 ∧ heights (X - 1) (X - 1) = 0 := by
    intro X _ _
    constructor <;> unfold heights <;> split_ifs <;> omega
  have high : ∀ X, 4 ≤ X → X % 2 = 0 → heights (X - 3) X = 3 ∧ heights (X - 3) (X - 1) = 1 := by
    intro X _ _
    constructor <;> unfold heights <;> split_ifs <;> omega
  rcases Int.emod_two_eq_zero_or_one (θ - η) with h | h
  · by_cases h3 : x + 4 ≤ d
    · have := low x.toNat (by omega) (by omega)
      exact go 1 (Or.inl rfl) x.toNat (x.toNat - 1) n (by omega) (by omega) (by omega) hup
        (by omega) (by omega) (by omega)
    · have := low (d - x).toNat (by omega) (by omega)
      exact go (-1) (Or.inr rfl) (d - x).toNat ((d - x).toNat - 1) (-n - 1) (by omega) (by omega)
        (by omega) hdown (by omega) (by omega) (by omega)
  · by_cases h3 : 4 ≤ x
    · have := high x.toNat (by omega) (by omega)
      exact go 1 (Or.inl rfl) x.toNat (x.toNat - 3) n (by omega) (by omega) (by omega) hup
        (by omega) (by omega) (by omega)
    · have := high (d - x).toNat (by omega) (by omega)
      exact go (-1) (Or.inr rfl) (d - x).toNat ((d - x).toNat - 3) (-n - 1) (by omega) (by omega)
        (by omega) hdown (by omega) (by omega) (by omega)

/-- **An edge between two places an even number of steps apart**, unless the graph of the classes is
bipartite: the parity of the place in the first tour is then a homomorphism. -/
theorem exists_even_edge {r t : A} (gen : AddSubgroup.closure {s, r, t} = ⊤)
    (T : Tour s m d p c) (T' : Tour s m d q c') (hd : d % 2 = 0) (hd3 : 3 ≤ d)
    (hG : graph s p ⊔ graph s q = circulantGraph {r, t}) (r0 : r ≠ 0) (t0 : t ≠ 0)
    (nb : ∀ φ : A →+ ZMod 2, φ s = 0 → φ r = 1 → φ t ≠ 1) :
    ∃ k i j η θ : ℤ, q k = pt s p i η ∧ q (k + 1) = pt s p j θ ∧ (j - i) % 2 = 0 := by
  by_contra hne
  push Not at hne
  choose place height hp using T.surj
  let χ : A → ZMod 2 := fun x => (place x : ZMod 2)
  have cast : ∀ i j : ℤ, (i : ZMod 2) = j ↔ (2 : ℤ) ∣ i - j := fun i j => by
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]; rfl
  have at_pt : ∀ i y, χ (pt s p i y) = i := fun i y => by
    have h := T.inj (hp (pt s p i y)).symm
    exact (cast _ _).2 ((show (2 : ℤ) ∣ d by exact_mod_cast Nat.dvd_of_mod_eq_zero hd).trans h)
  have up : ∀ x (y : ℤ), χ (x + y • s) = χ x := fun x y => by
    have h : x + y • s = pt s p (place x) (height x + y) := by
      conv_lhs => rw [hp x]
      simp only [pt]; module
    rw [h, at_pt]
  have edge : ∀ k y, χ (pt s q (k + 1) y) = χ (pt s q k y) + 1 := fun k y => by
    simp only [pt, up]
    have h := hne k _ _ _ _ (hp (q k)) (hp (q (k + 1)))
    have h1 := (cast (place (q (k + 1))) (place (q k) + 1)).2 (by omega)
    push_cast at h1
    exact h1
  have flip : ∀ {a b : ZMod 2}, a = b + 1 → b = a + 1 := by decide
  have step : ∀ {x x' : A}, (circulantGraph {r, t}).Adj x x' → χ x' = χ x + 1 := by
    intro x x' h
    rw [← hG] at h
    rcases h with h | h
    · obtain ⟨i, y, rfl⟩ := T.surj x
      rcases (graph_adj T hd3).1 h with rfl | rfl
      · rw [at_pt, at_pt]; push_cast; rfl
      · refine flip ?_
        rw [at_pt, at_pt]; push_cast; ring
    · obtain ⟨i, y, rfl⟩ := T'.surj x
      rcases (graph_adj T' hd3).1 h with rfl | rfl
      · exact edge i y
      · have := edge (i - 1) y
        rw [sub_add_cancel] at this
        exact flip this
  have add : ∀ g x, χ (x + g) = χ x + (χ g - χ 0) := by
    intro g
    have hg : g ∈ AddSubgroup.closure {s, r, t} := gen ▸ AddSubgroup.mem_top g
    induction hg using AddSubgroup.closure_induction with
    | mem g hg =>
      have of_step : ∀ e : ZMod 2, (∀ x, χ (x + g) = χ x + e) →
          ∀ x, χ (x + g) = χ x + (χ g - χ 0) :=
        fun e h x => by
          have := h 0
          rw [zero_add] at this
          rw [h, this, add_sub_cancel_left]
      rcases hg with rfl | rfl | rfl
      · exact of_step 0 fun x => by simpa using up x 1
      · exact of_step 1 fun x => step (by simp [circulantGraph_adj, r0])
      · exact of_step 1 fun x => step (by simp [circulantGraph_adj, t0])
    | zero => intro x; simp
    | add g g' _ _ h h' => intro x; rw [← add_assoc, h', h, h' g]; ring
    | neg g _ h =>
      intro x
      have h1 := h (x + -g)
      have h2 := h (-g)
      rw [neg_add_cancel_right] at h1
      rw [neg_add_cancel] at h2
      linear_combination h2 - h1
  let φ : A →+ ZMod 2 :=
    { toFun := fun x => χ x - χ 0
      map_zero' := sub_self _
      map_add' := fun x y => by rw [add]; ring }
  have one : ∀ u, (circulantGraph {r, t}).Adj 0 u → φ u = 1 := fun u h => by
    change χ u - χ 0 = 1
    rw [step h, add_sub_cancel_left]
  refine nb φ ?_ (one r (by simp [circulantGraph_adj, r0.symm]))
    (one t (by simp [circulantGraph_adj, t0.symm]))
  change χ s - χ 0 = 0
  have := up 0 1
  rw [one_smul, zero_add] at this
  rw [this, sub_self]

/-- **A step of even order and even index, the graph of the classes not bipartite.** -/
theorem isHamiltonDecomposableInto_of_not_bipartite [Finite A] {r t : A}
    (gen : AddSubgroup.closure {s, r, t} = ⊤) (hm : addOrderOf s % 2 = 0) (h6 : 6 ≤ addOrderOf s)
    (hd : (AddSubgroup.zmultiples s).index % 2 = 0) (h8 : 8 ≤ (AddSubgroup.zmultiples s).index)
    (hr : r + r ∉ AddSubgroup.zmultiples s) (ht : t + t ∉ AddSubgroup.zmultiples s)
    (h1 : r - t ∉ AddSubgroup.zmultiples s) (h2 : r + t ∉ AddSubgroup.zmultiples s)
    (nb : ∀ φ : A →+ ZMod 2, φ s = 0 → φ r = 1 → φ t ≠ 1) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  have z0 := zero_mem (AddSubgroup.zmultiples s)
  obtain ⟨p, c, q, c', T, T', D, hG⟩ := exists_tours gen (by omega) hr ht
    (fun h => h1 (by rw [h, sub_self]; exact z0)) (fun h => h2 (h ▸ z0))
  have hA := apart_of_steps D hG hr ht h1 h2
  rw [circulantGraph_split]
  rcases Int.emod_two_eq_zero_or_one c with h | h <;>
    rcases Int.emod_two_eq_zero_or_one c' with h' | h'
  · obtain ⟨k, i, j, η, θ, e1, e2, e⟩ := exists_even_edge gen T T' hd (by omega) hG
      (fun h => hr (by rw [h, add_zero]; exact z0)) (fun h => ht (by rw [h, add_zero]; exact z0)) nb
    exact isHamiltonDecomposableInto_of_even_shifts' T T' hd (by omega) hm h6 h h' D (by rw [hG])
      e1 e2 e
  · have hG' : graph s q ⊔ graph s p = circulantGraph {r, t} := by rw [sup_comm, hG]
    exact isHamiltonDecomposableInto_of_odd_even' T' T hd (by omega) hm (by omega) h' h D.symm
      (apart_of_steps D.symm hG' hr ht h1 h2) (by rw [hG'])
  · exact isHamiltonDecomposableInto_of_odd_even' T T' hd (by omega) hm (by omega) h h' D hA
      (by rw [hG])
  · exact isHamiltonDecomposableInto_of_two_odd T T' hd h8 (by omega) (gcd_odd (Or.inr h))
      (gcd_odd (Or.inr h')) D hA (by rw [hG])

end LiftedTours
