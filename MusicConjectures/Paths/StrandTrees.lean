module

public import MusicConjectures.Paths.StrandLines

/-!
# A first round of trades along trees

Two colours, 0 and 1, start as one tour in each class of a subgroup `H`, and two others, 2 and 3, as
one tour in each class of a subgroup `K`. A trade between one of the first and one of the second
joins two classes for each of the two colours, and the two places can be chosen on their own. When
the joins that a colour gets have no closed ring, each of them joins two tours.

* `told`: the functions that are constant on the classes of a subgroup and at the two ends of each
  given edge.
* **`Within.many`**: any finite list of trades whose edges have no closed ring for any colour.
* `exists_cut`: edges from each element to a lower one have no closed ring.
* `const_of_tree`: when all elements but the first have such an edge, everything is joined.
-/

@[expose] public section

namespace HostLayers

open SimpleGraph EdgeColours Strands

variable {A : Type*} [AddCommGroup A] {G : SimpleGraph A} {s : Fin 4 → A}
  {N : Fin 4 → AddSubgroup A → ℕ}
  {R : Fin 4 → Set (A → Bool)} {i j : Fin 4} {M H K : AddSubgroup A} {E : Set (A × A)}

/-- The functions that are constant on the classes of `M` and at the two ends of each edge of
`E`. -/
def told (M : AddSubgroup A) (E : Set (A × A)) : Set (A → Bool) :=
  {Z | (∀ x, ∀ l ∈ M, Z (x + l) = Z x) ∧ ∀ e ∈ E, Z e.1 = Z e.2}

/-- One more edge, moved inside its classes. -/
theorem told_insert {u x t : A} (h : x - u ∈ M) :
    {Z ∈ told M E | Z x = Z (x + t)} = told M (insert (u + t, u) E) := by
  ext Z
  simp only [told, Set.mem_ofPred_eq, Set.mem_insert_iff, forall_eq_or_imp]
  have key : (∀ x, ∀ l ∈ M, Z (x + l) = Z x) → Z x = Z u ∧ Z (x + t) = Z (u + t) := fun f => by
    constructor
    · rw [← f u _ h, add_sub_cancel]
    · rw [← f (u + t) _ h]
      congr 1
      abel
  constructor
  · rintro ⟨⟨f, g⟩, e⟩
    obtain ⟨k1, k2⟩ := key f
    exact ⟨f, by rw [← k1, ← k2, e], g⟩
  · rintro ⟨f, e, g⟩
    obtain ⟨k1, k2⟩ := key f
    exact ⟨⟨f, g⟩, by rw [k1, k2, e]⟩

variable [DecidableEq A]

/-- **One trade, one more edge for each of the two colours.** The places `u` and `v` of the two
edges are chosen on their own. -/
theorem Within.trade [Finite A] (hs : Apart s) (W : Within G s N R) (top : H ⊔ K = ⊤)
    (room : ∀ i j, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) →
      2 * N i (H ⊓ K) + 2 * N j (H ⊓ K) < Nat.card (H ⊓ K : AddSubgroup A))
    (hi : i = 0 ∨ i = 1) (hj : j = 2 ∨ j = 3) {E E' : Set (A × A)} (ei : R i = told H E)
    (ej : R j = told K E') {u v : A}
    (h1 : ∃ Z ∈ told H E, Z u ≠ Z (u + s j)) (h2 : ∃ Z ∈ told K E', Z v ≠ Z (v + s i)) :
    ∃ R', Within G s N R' ∧ R' i = told H (insert (u + s j, u) E) ∧
      R' j = told K (insert (v + s i, v) E') ∧ ∀ t, t ≠ i → t ≠ j → R' t = R t := by
  have hij : i ≠ j := by rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> decide
  -- a point in the class of `u` and in the class of `v`
  obtain ⟨x, xu, xv⟩ : ∃ x, x - u ∈ H ∧ x - v ∈ K := by
    obtain ⟨p, hp, q, hq, h⟩ := AddSubgroup.mem_sup.1 (top ▸ AddSubgroup.mem_top (v - u))
    refine ⟨u + p, by simpa using hp, ?_⟩
    have : u + p - v = -q := by rw [eq_sub_iff_add_eq] at h; rw [← h]; abel
    rw [this]
    exact K.neg_mem hq
  obtain ⟨n, d, d', C, c2, c3, hn⟩ := W
  have mv : ∀ {M : AddSubgroup A} {E : Set (A × A)} {u t : A}, x - u ∈ M →
      (∃ Z ∈ told M E, Z u ≠ Z (u + t)) → ∃ Z ∈ told M E, Z x ≠ Z (x + t) := by
    rintro M E u t h ⟨Z, hZ, z⟩
    refine ⟨Z, hZ, fun e => ?_⟩
    have : Z ∈ {Z ∈ told M E | Z x = Z (x + t)} := ⟨hZ, e⟩
    rw [told_insert h] at this
    exact z (this.2 _ (Set.mem_insert _ _)).symm
  have s1 := mv xu h1
  have s2 := mv xv h2
  rw [← ei] at s1
  rw [← ej] at s2
  have C' := C.join hs hij (H ⊓ K) (fun Z hZ x l hl => by rw [ei] at hZ; exact hZ.1 x l hl.1)
    (fun Z hZ x l hl => by rw [ej] at hZ; exact hZ.1 x l hl.2) (by
      have := room i j hi hj
      have h1 := hn i (H ⊓ K)
      have h2 := hn j (H ⊓ K)
      omega) s1 s2
  have ri : joined s R i j x i = told H (insert (u + s j, u) E) := by
    rw [← told_insert xu, ← ei]; simp [joined]
  have rj : joined s R i j x j = told K (insert (v + s i, v) E') := by
    rw [← told_insert xv, ← ej]; simp [joined, hij.symm]
  have rt : ∀ t, t ≠ i → t ≠ j → joined s R i j x t = R t := fun t h h' => by simp [joined, h, h']
  refine ⟨_, ?_, ri, rj, rt⟩
  have half : ∀ e, (R j).ncard ≤ 2 ^ e → ∃ e', e = e' + 1 ∧
      (joined s R i j x j).ncard ≤ 2 ^ e' := fun e he => by
    have := exists_half (fun _ h _ h' => C.xor h h') s2 he (C.const true)
    have k : joined s R i j x j = {Z ∈ R j | Z x = Z (x + s i)} := by simp [joined, hij.symm]
    rwa [k]
  have ni : ∀ t, t = 2 ∨ t = 3 → t ≠ i := fun t ht => by
    rcases hi with rfl | rfl <;> rcases ht with rfl | rfl <;> decide
  rcases hj with rfl | rfl
  · obtain ⟨e, rfl, h⟩ := half d c2
    exact ⟨_, e, d', C', h, by rwa [rt 3 (ni 3 (Or.inr rfl)) (by decide)],
      fun t M => by have := hn t M; omega⟩
  · obtain ⟨e, rfl, h⟩ := half d' c3
    exact ⟨_, d, e, C', by rwa [rt 2 (ni 2 (Or.inl rfl)) (by decide)], h,
      fun t M => by have := hn t M; omega⟩

/-- The edges of the colour `t` in a list of trades: the trade `k` is between the colours `p k` and
`q k`, at the places `u k` and `v k`. -/
def edges {Λ : Type*} (s : Fin 4 → A) (p q : Λ → Fin 4) (u v : Λ → A) (S : Set Λ) (t : Fin 4) :
    Set (A × A) :=
  {e | ∃ k ∈ S, (p k = t ∧ e = (u k + s (q k), u k)) ∨ (q k = t ∧ e = (v k + s (p k), v k))}

/-- **Many trades.** For each trade and each of its two colours, some function tells the two ends of
its edge apart, but not those of the other edges of this colour. -/
theorem Within.many [Finite A] (hs : Apart s) (top : H ⊔ K = ⊤)
    (room : ∀ i j, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) →
      2 * N i (H ⊓ K) + 2 * N j (H ⊓ K) < Nat.card (H ⊓ K : AddSubgroup A))
    {Λ : Type*} [DecidableEq Λ] {p q : Λ → Fin 4} {u v : Λ → A} (hp : ∀ k, p k = 0 ∨ p k = 1)
    (hq : ∀ k, q k = 2 ∨ q k = 3)
    (R₀ : Within G s N fun t => if t = 0 ∨ t = 1 then told H ∅ else told K ∅) (S : Finset Λ)
    (cut : ∀ k ∈ S, ∃ Z : A → Bool, (∀ x, ∀ l ∈ H, Z (x + l) = Z x) ∧ Z (u k) ≠ Z (u k + s (q k)) ∧
      ∀ k' ∈ S, k' ≠ k → p k' = p k → Z (u k' + s (q k')) = Z (u k'))
    (cut' : ∀ k ∈ S, ∃ Z : A → Bool, (∀ x, ∀ l ∈ K, Z (x + l) = Z x) ∧ Z (v k) ≠ Z (v k + s (p k)) ∧
      ∀ k' ∈ S, k' ≠ k → q k' = q k → Z (v k' + s (p k')) = Z (v k')) :
    Within G s N fun t => if t = 0 ∨ t = 1 then told H (edges s p q u v S t)
      else told K (edges s p q u v S t) := by
  induction S using Finset.induction_on with
  | empty =>
    have : ∀ t, edges s p q u v ((∅ : Finset Λ) : Set Λ) t = ∅ := fun t => by
      ext e; simp [edges]
    simpa only [this] using R₀
  | insert k S hk ih =>
    have W := ih
      (fun k' h => by
        obtain ⟨Z, z1, z2, z3⟩ := cut k' (Finset.mem_insert_of_mem h)
        exact ⟨Z, z1, z2, fun k'' h'' => z3 k'' (Finset.mem_insert_of_mem h'')⟩)
      (fun k' h => by
        obtain ⟨Z, z1, z2, z3⟩ := cut' k' (Finset.mem_insert_of_mem h)
        exact ⟨Z, z1, z2, fun k'' h'' => z3 k'' (Finset.mem_insert_of_mem h'')⟩)
    have mem := Finset.mem_insert_self k S
    have nk : ∀ {k'}, k' ∈ S → k' ≠ k := fun h h' => hk (h' ▸ h)
    have n01 : ∀ {t : Fin 4}, t = 0 ∨ t = 1 → ¬ (t = 2 ∨ t = 3) := by decide +revert
    have n23 : ∀ {t : Fin 4}, t = 2 ∨ t = 3 → ¬ (t = 0 ∨ t = 1) := by decide +revert
    have pi := hp k
    have qj := hq k
    obtain ⟨Z, z1, z2, z3⟩ := cut k mem
    obtain ⟨Z', z1', z2', z3'⟩ := cut' k mem
    obtain ⟨R', W', r1, r2, r3⟩ := W.trade hs top room pi qj (E := edges s p q u v S (p k))
      (E' := edges s p q u v S (q k)) (by simp only [pi, ite_true])
      (by simp only [n23 qj, ite_false]) (u := u k) (v := v k)
      ⟨Z, ⟨z1, by
        rintro e ⟨k', h', ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
        · exact z3 k' (Finset.mem_insert_of_mem h') (nk h') h1
        · exact absurd (h1 ▸ hq k') (n01 pi)⟩, z2⟩
      ⟨Z', ⟨z1', by
        rintro e ⟨k', h', ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
        · exact absurd (h1 ▸ hp k') (n23 qj)
        · exact z3' k' (Finset.mem_insert_of_mem h') (nk h') h1⟩, z2'⟩
    convert W' using 1
    funext t
    have grow : ∀ e, e ∈ edges s p q u v (insert k S : Finset Λ) t ↔
        ((p k = t ∧ e = (u k + s (q k), u k)) ∨ (q k = t ∧ e = (v k + s (p k), v k))) ∨
          e ∈ edges s p q u v S t := fun e => by
      simp only [edges, Finset.coe_insert, Set.mem_ofPred_eq, Set.mem_insert_iff,
        Finset.mem_coe, exists_eq_or_imp]
    by_cases t1 : t = p k
    · subst t1
      simp only [pi, ite_true, r1]
      congr 1
      ext e
      have : q k ≠ p k := fun h => n01 pi (h ▸ qj)
      simp only [grow, true_and, this, false_and, or_false, Set.mem_insert_iff]
    by_cases t2 : t = q k
    · subst t2
      simp only [n23 qj, ite_false, r2]
      congr 1
      ext e
      simp only [grow, true_and, Ne.symm t1, false_and, false_or, Set.mem_insert_iff]
    rw [r3 t t1 t2]
    have : edges s p q u v (insert k S : Finset Λ) t = edges s p q u v S t := by
      ext e
      simp only [grow, Ne.symm t1, Ne.symm t2, false_and, or_false, false_or]
    simp only [this]

end HostLayers

namespace HostLayers

/-! ### Trees -/

variable {Q Λ : Type*} {num : Q → ℕ} {t π : Λ → Q}

/-- Where the way down from `x` meets the child `k`. -/
private theorem exists_cut_below (inj : Function.Injective t) (low : ∀ k, num (π k) < num (t k))
    (k : Λ) : ∀ n, ∃ Y : Q → Bool, (∀ x, num x < num (t k) → Y x = false) ∧
      (num (t k) < n → Y (t k) = true) ∧
      ∀ k', k' ≠ k → num (t k') < n → Y (t k') = Y (π k')
  | 0 => ⟨fun _ => false, by simp, by simp, by simp⟩
  | n + 1 => by
    classical
    obtain ⟨Y, h1, h2, h3⟩ := exists_cut_below inj low k n
    let Y' : Q → Bool := fun x =>
      if x = t k then true else if h : num x = n ∧ ∃ k', k' ≠ k ∧ t k' = x then Y (π h.2.choose)
        else Y x
    have old : ∀ x, x ≠ t k → num x < n → Y' x = Y x := fun x h h' => by
      simp only [Y', h, ite_false]
      rw [dite_eq_right (fun h'' => by omega)]
    refine ⟨Y', fun x hx => ?_, fun _ => by simp [Y'], fun k' hk hk' => ?_⟩
    · have ne : x ≠ t k := fun h => by rw [h] at hx; exact lt_irrefl _ hx
      simp only [Y', ne, ite_false]
      split_ifs with h
      · have h4 := h.2.choose_spec
        have h5 := low h.2.choose
        rw [h4.2] at h5
        exact h1 _ (by omega)
      · exact h1 x hx
    · have ne : t k' ≠ t k := fun h => hk (inj h)
      have l := low k'
      have pv : Y' (π k') = if π k' = t k then true else Y (π k') := by
        by_cases h : π k' = t k
        · simp [Y', h]
        · rw [ite_eq_right h, old _ h (by omega)]
      have pv' : Y' (π k') = Y (π k') := by
        rw [pv]
        split_ifs with h
        · rw [h]; exact (h2 (by rw [← h]; omega)).symm
        · rfl
      rw [pv']
      by_cases h : num (t k') = n
      · have ex : num (t k') = n ∧ ∃ k'', k'' ≠ k ∧ t k'' = t k' := ⟨h, k', hk, rfl⟩
        simp only [Y', ne, ite_false]
        rw [dite_eq_left ex]
        rw [inj ex.2.choose_spec.2]
      · rw [old _ ne (by omega)]
        exact h3 k' hk (by omega)

/-- **No closed ring.** Each `t k` is linked to a lower element `π k`. A function tells the two ends
of one link apart, and those of no other. -/
theorem exists_cut [Finite Λ] (inj : Function.Injective t) (low : ∀ k, num (π k) < num (t k))
    (k : Λ) : ∃ Y : Q → Bool, Y (π k) ≠ Y (t k) ∧ ∀ k', k' ≠ k → Y (t k') = Y (π k') := by
  obtain ⟨n, hn⟩ := (Set.finite_range fun k => num (t k)).bddAbove
  obtain ⟨Y, h1, h2, h3⟩ := exists_cut_below inj low k (n + 1)
  have b : ∀ k, num (t k) < n + 1 := fun k => Nat.lt_succ_of_le (hn ⟨k, rfl⟩)
  exact ⟨Y, by rw [h1 _ (low k), h2 (b k)]; decide, fun k' hk => h3 k' hk (b k')⟩

/-- Everything is joined. -/
theorem const_of_tree (inj : Function.Injective num) (low : ∀ k, num (π k) < num (t k))
    (all : ∀ x, num x ≠ 0 → ∃ k, t k = x) {Y : Q → Bool} (h : ∀ k, Y (t k) = Y (π k)) (x y : Q) :
    Y x = Y y := by
  have key : ∀ n x, num x = n → ∃ z, num z = 0 ∧ Y x = Y z := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hx
      by_cases h0 : num x = 0
      · exact ⟨x, h0, rfl⟩
      · obtain ⟨k, rfl⟩ := all x h0
        obtain ⟨z, hz, e⟩ := ih _ (hx ▸ low k) _ rfl
        exact ⟨z, hz, (h k).trans e⟩
  obtain ⟨z, hz, e⟩ := key _ x rfl
  obtain ⟨z', hz', e'⟩ := key _ y rfl
  rw [e, e', inj (hz.trans hz'.symm)]

end HostLayers
