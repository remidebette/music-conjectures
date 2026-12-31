module

public import MusicConjectures.Paths.ZigzagTours

/-!
# A path over three tours, away from the tours already joined

A step `a` cuts each layer into tours, and a layer has three Hamilton cycles. Two of these cycles
make the first exchanges in `ShortLayers.lean`, each at a path `u v w` of its own: the four edges
join two tours each. This file finds the two paths.

It is easy if a place and its two neighbours on a cycle are always on three tours: then any path
will do, away from the tours of the first one (`Spread`). Here nothing is asked of a single place.
The six steps of the layer may lead to few tours, two of them to the same one, as long as none stays
on its tour.

* Label each tour, and glue the labels of the tours that are joined already. There are few of them,
  and each has few tours next to it. So if there are tours enough, one, `o`, is next to none of
  them.
* Follow the cycle from a place of `o`, forwards and backwards, for as long as it stays on `o` and
  the tours next to it that it meets first. The path is where it reaches a third tour
  (`IsWalk.exists_fresh`).

* `IsWalk`: a walk round a cycle, in both directions.
* `Fresh`: two paths for four joins.
* `PathsFrom`: there are such paths, and the first starts at an edge between two given tours.
  `PathsBeside`: there are such paths, and a given edge still joins two tours after them.
* **`Few.pathsFrom`**, **`Few.pathsBeside`**: if the steps lead to `d` tours at most, `3 d` tours
  are enough for the first, and `5 d` for the second.
* `Spread.pathsFrom`, `Spread.pathsBeside`: 10 tours and 16 are enough if a place and its two
  neighbours are always on three tours.
* `FewClasses.few`: from the steps of a group.

The proof does not rest on any preprint.
-/

@[expose] public section

namespace LayerStages

open SimpleGraph TourDirection Strands Layers

/-- **A walk round a cycle**, in both directions: `g i` and `g (i + 1)` are neighbours, each place
comes after and before each time, and all places come between two times at the same place. -/
structure IsWalk {T : Type*} (D : SimpleGraph T) (g : ℤ → T) : Prop where
  adj : ∀ i, D.Adj (g i) (g (i + 1))
  after : ∀ t i, ∃ n : ℕ, g (i + n) = t
  before : ∀ t i, ∃ n : ℕ, g (i - n) = t
  edge : ∀ x y, D.Adj x y → ∃ i, g i = x ∧ g (i + 1) = y ∨ g i = y ∧ g (i + 1) = x
  cover : ∀ i j, i < j → g i = g j → ∀ t, ∃ k, i ≤ k ∧ k ≤ j ∧ g k = t

section walk

variable {T : Type*} {D : SimpleGraph T} {g : ℤ → T}

theorem IsWalk.neg (W : IsWalk D g) : IsWalk D fun i => g (-i) where
  adj i := by
    have := (W.adj (-(i + 1))).symm
    rwa [show -(i + 1) + 1 = -i by ring] at this
  after t i := by
    obtain ⟨n, h⟩ := W.before t (-i)
    exact ⟨n, by rw [← h]; congr 1; ring⟩
  before t i := by
    obtain ⟨n, h⟩ := W.after t (-i)
    exact ⟨n, by rw [← h]; congr 1; ring⟩
  edge x y h := by
    obtain ⟨i, h⟩ := W.edge x y h
    refine ⟨-(i + 1), ?_⟩
    simp only [neg_neg, show -(-(i + 1) + 1) = i by ring]
    tauto
  cover i j h e t := by
    obtain ⟨k, h1, h2, h3⟩ := W.cover (-j) (-i) (by omega) e.symm t
    exact ⟨-k, by omega, by omega, by rwa [neg_neg]⟩

theorem exists_isWalk {G : SimpleGraph T}
    (hC : PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G D) : ∃ g, IsWalk D g := by
  obtain ⟨f, N, R⟩ := exists_isRun hC
  obtain ⟨t₀⟩ : Nonempty T := ⟨f 0⟩
  have N0 : 0 < N := by obtain ⟨i, h1, h2, -⟩ := R.surj t₀; omega
  have N0' : (0 : ℤ) < N := by exact_mod_cast N0
  let g : ℤ → T := fun i => f (i % N).toNat
  have per : ∀ i k : ℤ, g (i + N * k) = g i := fun i k => by simp [g]
  have low : ∀ i : ℤ, 0 ≤ i → i ≤ N → g i = f i.toNat := fun i h1 h2 => by
    rcases h2.lt_or_eq with h | rfl
    · simp only [g]; rw [Int.emod_eq_of_lt h1 h]
    · simp [g, R.closed]
  have sur : ∀ t, ∃ i : ℤ, 0 ≤ i ∧ i < N ∧ g i = t := fun t => by
    obtain ⟨i, h1, h2, h3⟩ := R.surj t
    rcases h2.lt_or_eq with h | rfl
    · exact ⟨i, by omega, by omega, by rw [low i (by omega) (by omega)]; simpa using h3⟩
    · exact ⟨0, le_rfl, N0', by rw [low 0 le_rfl N0'.le, ← h3, R.closed]; rfl⟩
  have near : ∀ t (i : ℤ), ∃ k, i ≤ k ∧ k < i + N ∧ g k = t := fun t i => by
    obtain ⟨j, -, -, h3⟩ := sur t
    refine ⟨i + (j - i) % N, by have := Int.emod_nonneg (j - i) N0'.ne'; omega,
      by have := Int.emod_lt_of_pos (j - i) N0'; omega, ?_⟩
    rw [← h3, ← per j (-((j - i) / N))]
    congr 1
    have := Int.emod_add_mul_ediv (j - i) N
    linarith
  refine ⟨g, ⟨fun i => ?_, fun t i => ?_, fun t i => ?_, fun x y h => ?_,
    fun i j h e t => ?_⟩⟩
  · have h1 := Int.emod_nonneg i N0'.ne'
    have h2 := Int.emod_lt_of_pos i N0'
    have h3 := Int.emod_add_mul_ediv i N
    have a : g i = f (i % N).toNat := rfl
    have b : g (i + 1) = f ((i % N).toNat + 1) := by
      rw [show i + 1 = i % N + 1 + N * (i / N) by linarith, per, low _ (by omega) (by omega)]
      congr 1
      omega
    rw [a, b]
    exact R.adj.2 ⟨_, by omega, rfl⟩
  · obtain ⟨k, h1, -, h3⟩ := near t i
    exact ⟨(k - i).toNat, by rw [← h3]; congr 1; omega⟩
  · obtain ⟨k, -, h2, h3⟩ := near t (i - N)
    exact ⟨(i - k).toNat, by rw [← h3]; congr 1; omega⟩
  · obtain ⟨i, hi, h⟩ := R.adj.1 h
    refine ⟨i, ?_⟩
    rw [low i (by omega) (by omega), low (i + 1) (by omega) (by omega)]
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h2.symm, h1.symm⟩
  · -- two times at the same place are `N` steps apart, or more
    have far : i + N ≤ j := by
      by_contra lt
      have h1 := Int.emod_nonneg i N0'.ne'
      have h2 := Int.emod_lt_of_pos i N0'
      have h3 := Int.emod_nonneg j N0'.ne'
      have h4 := Int.emod_lt_of_pos j N0'
      have key : i % N = j % N := by
        have e : f (i % N).toNat = f (j % N).toNat := e
        have pos : ∀ x : ℕ, x < N → ∃ y, 1 ≤ y ∧ y ≤ N ∧ f y = f x ∧ (y = x ∨ x = 0 ∧ y = N) :=
          fun x hx => by
            rcases Nat.eq_zero_or_pos x with rfl | h
            · exact ⟨N, N0, le_rfl, R.closed, Or.inr ⟨rfl, rfl⟩⟩
            · exact ⟨x, h, hx.le, rfl, Or.inl rfl⟩
        obtain ⟨y, y1, y2, y3, y4⟩ := pos (i % N).toNat (by omega)
        obtain ⟨z, z1, z2, z3, z4⟩ := pos (j % N).toNat (by omega)
        have := R.inj y1 y2 z1 z2 (by rw [y3, z3, e])
        omega
      obtain ⟨k, hk⟩ := Int.ModEq.dvd (show i ≡ j [ZMOD N] from key)
      have k1 : 0 < k := by
        by_contra h'
        have := mul_nonneg N0'.le (show 0 ≤ -k by omega)
        rw [mul_neg] at this
        omega
      have := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) N0'.le
      omega
    obtain ⟨k, h1, h2, h3⟩ := near t i
    exact ⟨k, h1, by omega, h3⟩

variable {α : Type*} {c : T → α}

/-- **Where a walk leaves two labels**: from a step between two labels on, the walk goes to and fro
between them, until its first place with a third label. The three last places have three labels. -/
theorem IsWalk.leave (W : IsWalk D g) {i : ℤ}
    (stay : ∀ x y, D.Adj x y → (c x = c (g i) ∨ c x = c (g (i + 1))) → c x ≠ c y) {t : T}
    (h1 : c t ≠ c (g i)) (h2 : c t ≠ c (g (i + 1))) :
    ∃ j : ℕ, 1 ≤ j ∧ (∀ k : ℕ, k ≤ j → c (g (i + k)) = c (g i) ∨ c (g (i + k)) = c (g (i + 1))) ∧
      c (g (i + j + 1)) ≠ c (g i) ∧ c (g (i + j + 1)) ≠ c (g (i + 1)) ∧
        c (g (i + j - 1)) ≠ c (g (i + j)) := by
  classical
  have ex : ∃ n : ℕ, c (g (i + n)) ≠ c (g i) ∧ c (g (i + n)) ≠ c (g (i + 1)) := by
    obtain ⟨n, h⟩ := W.after t i
    exact ⟨n, h ▸ ⟨h1, h2⟩⟩
  have spec := Nat.find_spec ex
  have least : ∀ k : ℕ, k < Nat.find ex →
      c (g (i + k)) = c (g i) ∨ c (g (i + k)) = c (g (i + 1)) := fun k hk => by
    have := Nat.find_min ex hk
    tauto
  obtain ⟨n, hn⟩ : ∃ n, Nat.find ex = n := ⟨_, rfl⟩
  rw [hn] at spec least
  have n2 : 2 ≤ n := by
    rcases n with _ | _ | n
    · simp at spec
    · simp at spec
    · omega
  refine ⟨n - 1, by omega, fun k hk => least k (by omega), ?_, ?_, ?_⟩
  · rw [show i + ((n - 1 : ℕ) : ℤ) + 1 = i + n by omega]; exact spec.1
  · rw [show i + ((n - 1 : ℕ) : ℤ) + 1 = i + n by omega]; exact spec.2
  · have a := W.adj (i + ((n - 2 : ℕ) : ℤ))
    have := stay _ _ a (least _ (by omega))
    rw [show i + ((n - 2 : ℕ) : ℤ) + 1 = i + ((n - 1 : ℕ) : ℤ) by omega] at this
    rwa [show i + ((n - 1 : ℕ) : ℤ) - 1 = i + ((n - 2 : ℕ) : ℤ) by omega]

/-- **A fresh path.** Some labels are *joined* (`B`). A cycle never stays at a label that is not
joined, and the neighbours of the label of `o` are not joined. Then three places in a row on the
cycle have three labels, the two last ones not joined, and the first is not a given joined place. -/
theorem IsWalk.exists_fresh (W : IsWalk D g) {B : α → Prop} (o : T) (ho : ¬ B (c o))
    (stay : ∀ x y, D.Adj x y → ¬ B (c x) → c x ≠ c y)
    (apart : ∀ x y, D.Adj x y → c x = c o → ¬ B (c y))
    (four : ∀ x y z : α, ∃ t, c t ≠ x ∧ c t ≠ y ∧ c t ≠ z) (f : T) :
    ∃ x y z, D.Adj x y ∧ D.Adj y z ∧ c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z ∧ ¬ B (c y) ∧ ¬ B (c z) ∧
      (B (c x) → x ≠ f) := by
  obtain ⟨n, hn⟩ := W.after o 0
  obtain ⟨i, hi⟩ : ∃ i, g i = o := ⟨_, hn⟩
  have a₁ := W.adj i
  have a₂ := W.adj (i - 1)
  rw [sub_add_cancel] at a₂
  have b₁ : ¬ B (c (g (i + 1))) := apart _ _ a₁ (by rw [hi])
  have b₂ : ¬ B (c (g (i - 1))) := apart _ _ a₂.symm (by rw [hi])
  have b₀ : ¬ B (c (g i)) := by rwa [hi]
  have n₁ := stay _ _ a₁ b₀
  have n₂ := stay _ _ a₂.symm b₀
  by_cases same : c (g (i - 1)) = c (g (i + 1))
  swap
  · exact ⟨_, _, _, a₂, a₁, n₂.symm, n₁, same, b₀, b₁, fun h => absurd h b₂⟩
  -- the end of a run of the walk, in one direction
  have key : ∀ {g : ℤ → T} (_ : IsWalk D g) {i : ℤ}, ¬ B (c (g i)) → ¬ B (c (g (i + 1))) →
      c (g i) ≠ c (g (i + 1)) →
      ∃ j : ℕ, (∀ k : ℕ, k ≤ j → c (g (i + k)) = c (g i) ∨ c (g (i + k)) = c (g (i + 1))) ∧
        (g (i + j + 1) ≠ f → ∃ x y z, D.Adj x y ∧ D.Adj y z ∧ c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z ∧
          ¬ B (c y) ∧ ¬ B (c z) ∧ (B (c x) → x ≠ f)) := by
    intro g W i b₀ b₁ ne
    obtain ⟨t, h1, h2, -⟩ := four (c (g i)) (c (g (i + 1))) (c (g i))
    obtain ⟨j, j1, all, e1, e2, e3⟩ := W.leave (fun x y a h => stay x y a (by
      rcases h with h | h <;> rwa [h])) h1 h2
    have m1 := all j le_rfl
    have m2 := all (j - 1) (by omega)
    rw [show i + ((j - 1 : ℕ) : ℤ) = i + j - 1 by omega] at m2
    have a := W.adj (i + j - 1)
    rw [sub_add_cancel] at a
    refine ⟨j, all, fun h => ⟨_, _, _, (W.adj (i + j)).symm, a.symm, ?_, e3.symm, ?_, ?_, ?_,
      fun _ => h⟩⟩
    · rcases m1 with h | h <;> rwa [h]
    · rcases m2 with h | h <;> rwa [h]
    · rcases m1 with h | h <;> rwa [h]
    · rcases m2 with h | h <;> rwa [h]
  obtain ⟨j, all, h⟩ := key W b₀ b₁ n₁
  by_cases e : g (i + j + 1) = f
  swap
  · exact h e
  obtain ⟨j', all', h'⟩ := key W.neg (i := -i) (by simpa using b₀)
    (by simpa [show -(-i + 1) = i - 1 by ring] using b₂)
    (by simpa [show -(-i + 1) = i - 1 by ring] using n₂)
  by_cases e' : g (-(-i + j' + 1)) = f
  swap
  · exact h' e'
  -- both ends of the run are at `f`: then the cycle has three labels only
  exfalso
  obtain ⟨t, t1, t2, t3⟩ := four (c (g i)) (c (g (i + 1))) (c f)
  obtain ⟨k, k1, k2, rfl⟩ := W.cover _ _ (show -(-i + (j' : ℤ) + 1) < i + j + 1 by omega)
    (e'.trans e.symm) t
  rcases k2.lt_or_eq with k2 | rfl
  swap
  · exact t3 (by rw [e])
  rcases k1.lt_or_eq with k1 | rfl
  swap
  · exact t3 (by rw [e'])
  rcases le_total i k with le | le
  · have := all (k - i).toNat (by omega)
    rw [show i + ((k - i).toNat : ℤ) = k by omega] at this
    tauto
  · have := all' (i - k).toNat (by omega)
    simp only [show -(-i + ((i - k).toNat : ℤ)) = k by omega, neg_neg,
      show -(-i + 1) = i - 1 by ring, same] at this
    tauto

/-- **A path from a given edge**: three places in a row on the cycle have three labels, and the two
first ones have the labels of the edge `p q`, in some order. -/
theorem IsWalk.exists_from (W : IsWalk D g) {p q : T} (pq : D.Adj p q)
    (stay : ∀ x y, D.Adj x y → c x ≠ c y) {t : T} (h1 : c t ≠ c p) (h2 : c t ≠ c q) :
    ∃ x y z, D.Adj x y ∧ D.Adj y z ∧ c x ≠ c z ∧
      (c x = c p ∧ c y = c q ∨ c x = c q ∧ c y = c p) := by
  -- in the direction of the walk
  wlog dir : ∃ i, g i = p ∧ g (i + 1) = q generalizing p q
  · obtain ⟨i, h⟩ := W.edge p q pq
    obtain ⟨x, y, z, h3, h4, h5, h6⟩ := this pq.symm h2 h1
      ⟨i, h.resolve_left fun h => dir ⟨i, h⟩⟩
    exact ⟨x, y, z, h3, h4, h5, h6.symm⟩
  obtain ⟨i, rfl, rfl⟩ := dir
  obtain ⟨j, j1, all, e1, e2, e3⟩ := W.leave (fun x y a _ => stay x y a) h1 h2
  have m1 := all j le_rfl
  have m2 := all (j - 1) (by omega)
  rw [show i + ((j - 1 : ℕ) : ℤ) = i + j - 1 by omega] at m2
  have a := W.adj (i + j - 1)
  rw [sub_add_cancel] at a
  refine ⟨_, _, _, a, W.adj (i + j), ?_, ?_⟩
  · rcases m2 with h | h <;> rw [h]
    exacts [e1.symm, e2.symm]
  · rcases m1 with m1 | m1 <;> rcases m2 with m2 | m2 <;> rw [m1, m2] at e3 <;> tauto

end walk

/-! ### Tours glued together -/

section glued

variable {T : Type*} [DecidableEq T] {c d : T → T} {p q : T}

theorem glue_mono {a b : T} (h : c a = c b) : glue c p q a = glue c p q b := by simp only [glue, h]

theorem glue_ends : glue c p q p = glue c p q q := by simp [glue]

theorem count_le_of_le [Fintype T] (h : ∀ a b, c a = c b → d a = d b) : count d ≤ count c := by
  classical
  refine Finset.card_le_card_of_surjOn (fun y => if h : ∃ t, c t = y then d h.choose else y) ?_
  rintro _ hy
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
  have ex : ∃ t', c t' = c t := ⟨t, rfl⟩
  exact ⟨c t, by simp, by simp only [ex, dite_true]; exact h _ _ ex.choose_spec⟩

theorem exists_label [Fintype T] {F : Finset T} (h : F.card < count c) : ∃ t, c t ∉ F := by
  by_contra no
  push Not at no
  exact absurd (Finset.card_le_card (s := Finset.univ.image c) (t := F) fun y hy => by
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hy
    exact no t) (not_le.2 h)

theorem exists_four [Fintype T] (h : 4 ≤ count c) (x y z : T) :
    ∃ t, c t ≠ x ∧ c t ≠ y ∧ c t ≠ z := by
  obtain ⟨t, ht⟩ := exists_label (c := c) (F := {x, y, z})
    (lt_of_le_of_lt Finset.card_le_three (by omega))
  exact ⟨t, by simpa [not_or] using ht⟩

end glued

variable {T : Type*} [DecidableEq T] {C : Fin 3 → SimpleGraph T}

/-- **Two paths for four joins.** With `l` as labels of the tours, the four edges of a path `u v w`
on the cycle `r₁` and a path `u' v' w'` on the cycle `r₂` join two tours each, one after the other,
and the places of two edges that go in the same gap are different. -/
structure Fresh (C : Fin 3 → SimpleGraph T) (l : T → T) (r₁ r₂ : Fin 3) (u v w u' v' w' : T) :
    Prop where
  uv : (C r₁).Adj u v
  vw : (C r₁).Adj v w
  luv : l u ≠ l v
  lvw : l v ≠ l w
  luw : l u ≠ l w
  uv' : (C r₂).Adj u' v'
  vw' : (C r₂).Adj v' w'
  cuv : glue (glue l u v) v w u' ≠ glue (glue l u v) v w v'
  cvw : glue (glue l u v) v w v' ≠ glue (glue l u v) v w w'
  cuw : glue (glue l u v) v w u' ≠ glue (glue l u v) v w w'
  first : u' ≠ u ∧ u' ≠ v ∧ v' ≠ u ∧ v' ≠ v
  second : v' ≠ v ∧ v' ≠ w ∧ w' ≠ v ∧ w' ≠ w

/-- The labels after the four joins. -/
abbrev four (l : T → T) (u v w u' v' w' : T) : T → T :=
  glue (glue (glue (glue l u v) v w) u' v') v' w'

theorem four_ends (l : T → T) (u v w u' v' w' : T) :
    four l u v w u' v' w' u = four l u v w u' v' w' v ∧
      four l u v w u' v' w' v = four l u v w u' v' w' w ∧
        four l u v w u' v' w' u' = four l u v w u' v' w' v' ∧
          four l u v w u' v' w' v' = four l u v w u' v' w' w' :=
  ⟨glue_mono (glue_mono (glue_mono glue_ends)), glue_mono (glue_mono glue_ends),
    glue_mono glue_ends, glue_ends⟩

section fresh

variable {l : T → T} {r₁ r₂ : Fin 3} {u v w u' v' w' : T}

/-- The two first joins, as gluings. -/
theorem glue_second (lvw : l v ≠ l w) (luw : l u ≠ l w) :
    glue l u v v ≠ glue l u v w := by simp [glue, lvw.symm, luw]

variable [Fintype T]

theorem count_two (luv : l u ≠ l v) (lvw : l v ≠ l w) (luw : l u ≠ l w) :
    count (glue (glue l u v) v w) + 2 = count l := by
  have h1 := count_glue luv
  have h2 := count_glue (glue_second lvw luw)
  omega

theorem Fresh.count_four (F : Fresh C l r₁ r₂ u v w u' v' w') :
    count (four l u v w u' v' w') + 4 = count l := by
  have h1 := count_two F.luv F.lvw F.luw
  have h2 := count_two F.cuv F.cvw F.cuw
  simp only [four]
  omega

omit [Fintype T] in
/-- A path with three labels in coarser labels, in either direction, makes the pair fresh. -/
theorem fresh_of (uv : (C r₁).Adj u v) (vw : (C r₁).Adj v w) (luv : l u ≠ l v) (lvw : l v ≠ l w)
    (luw : l u ≠ l w) {c : T → T} (le : ∀ a b, l a = l b → c a = c b) (cu : c u = c v)
    (cw : c v = c w) {x y z : T} (xy : (C r₂).Adj x y) (yz : (C r₂).Adj y z) (h1 : c x ≠ c y)
    (h2 : c y ≠ c z) (h3 : c x ≠ c z) (hy : c y ≠ c v) (hz : c z ≠ c v)
    (hx : c x = c v → x ≠ v) :
    ∃ u' w', Fresh C l r₁ r₂ u v w u' y w' ∧ (u' = x ∧ w' = z ∨ u' = z ∧ w' = x) := by
  have le' : ∀ a b, glue (glue l u v) v w a = glue (glue l u v) v w b → c a = c b :=
    fun _ _ => glue_univ (fun _ _ => glue_univ le cu) cw
  have dif : ∀ {a b}, c a ≠ c b → a ≠ b := fun h k => h (congrArg c k)
  have xv : x ≠ v := by
    by_cases h : c x = c v
    exacts [hx h, dif h]
  have g1 := fun h => h1 (le' _ _ h)
  have g2 := fun h => h2 (le' _ _ h)
  have g3 := fun h => h3 (le' _ _ h)
  have yu : y ≠ u := dif (cu ▸ hy)
  have yv : y ≠ v := dif hy
  have yw : y ≠ w := dif (cw ▸ hy)
  have zu : z ≠ u := dif (cu ▸ hz)
  have zv : z ≠ v := dif hz
  have zw : z ≠ w := dif (cw ▸ hz)
  by_cases xu : x = u
  · -- `x` is a place of the first gap: then its edge goes in the second one
    have xw : x ≠ w := fun h => luw (congrArg l (xu.symm.trans h))
    exact ⟨z, x, ⟨uv, vw, luv, lvw, luw, yz.symm, xy.symm, fun h => g2 h.symm, fun h => g1 h.symm,
      fun h => g3 h.symm, ⟨zu, zv, yu, yv⟩, ⟨yv, yw, xv, xw⟩⟩, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨x, z, ⟨uv, vw, luv, lvw, luw, xy, yz, g1, g2, g3, ⟨xu, xv, yu, yv⟩, ⟨yv, yw, zv, zw⟩⟩,
      Or.inl ⟨rfl, rfl⟩⟩

end fresh

/-! ### When there are such paths -/

section exist

variable {T : Type*} [AddCommGroup T] [DecidableEq T] {C : Fin 3 → SimpleGraph T} {s : T}

/-- `l` labels the tours, which are the classes of the multiples of `s`. -/
def TourLabels (s : T) (l : T → T) : Prop := ∀ t t', l t = l t' ↔ ∃ k : ℕ, t' = t + k • s

/-- **Paths from an edge**: for each edge between two tours there are two paths as in `Fresh`, and
the first edge of the first path is between the same tours. -/
def PathsFrom (C : Fin 3 → SimpleGraph T) (s : T) : Prop :=
  ∀ l, TourLabels s l → ∀ r₁ r₂ p q, r₁ ≠ r₂ → (C r₁).Adj p q →
    ∃ u v w u' v' w', Fresh C l r₁ r₂ u v w u' v' w' ∧
      (l u = l p ∧ l v = l q ∨ l u = l q ∧ l v = l p)

/-- **Paths beside an edge**: for each edge between two tours there are two paths as in `Fresh`, and
the edge still joins two tours after them. -/
def PathsBeside (C : Fin 3 → SimpleGraph T) (s : T) : Prop :=
  ∀ l, TourLabels s l → ∀ r₁ r₂ r p q, r₁ ≠ r₂ → (C r).Adj p q →
    ∃ u v w u' v' w', Fresh C l r₁ r₂ u v w u' v' w' ∧
      four l u v w u' v' w' p ≠ four l u v w u' v' w' q

/-- The cycles may be taken in another order. -/
theorem PathsBeside.perm (h : PathsBeside C s) {σ : Fin 3 → Fin 3} (inj : σ.Injective) :
    PathsBeside (fun r => C (σ r)) s := fun l hl r₁ r₂ r p q r12 pq => by
  obtain ⟨u, v, w, u', v', w', F, ne⟩ := h l hl (σ r₁) (σ r₂) (σ r) p q (inj.ne r12) pq
  exact ⟨u, v, w, u', v', w', ⟨F.uv, F.vw, F.luv, F.lvw, F.luw, F.uv', F.vw', F.cuv, F.cvw, F.cuw,
    F.first, F.second⟩, ne⟩

variable [Fintype T]

omit [AddCommGroup T] in
/-- The edge still joins two tours if the four joins and this one are five, one after the other. -/
theorem Fresh.beside {l : T → T} {r₁ r₂ : Fin 3} {u v w u' v' w' p q : T}
    (F : Fresh C l r₁ r₂ u v w u' v' w') (pq : l p ≠ l q)
    (five : count (four (glue l p q) u v w u' v' w') + 4 = count (glue l p q)) :
    four l u v w u' v' w' p ≠ four l u v w u' v' w' q := fun h => by
  obtain ⟨e₁, e₂, e₃, e₄⟩ := four_ends l u v w u' v' w'
  have e₀ : ∀ a b, l a = l b → four l u v w u' v' w' a = four l u v w u' v' w' b := fun a b h =>
    glue_mono (glue_mono (glue_mono (glue_mono h)))
  have k₁ := fun a b (k : glue l p q a = glue l p q b) => glue_univ (e₀) h k
  have k₂ := fun a b (k : glue (glue l p q) u v a = glue (glue l p q) u v b) =>
    glue_univ k₁ e₁ k
  have k₃ := fun a b (k : glue (glue (glue l p q) u v) v w a =
    glue (glue (glue l p q) u v) v w b) => glue_univ k₂ e₂ k
  have k₄ := fun a b (k : glue (glue (glue (glue l p q) u v) v w) u' v' a =
    glue (glue (glue (glue l p q) u v) v w) u' v' b) => glue_univ k₃ e₃ k
  have := count_le_of_le (c := four (glue l p q) u v w u' v' w') (d := four l u v w u' v' w')
    fun a b k => glue_univ k₄ e₄ k
  have h1 := F.count_four
  have h2 := count_glue pq
  omega

/-- **Few neighbours.** The tours next to a given one, along the three cycles, are those of the
steps `D`. No edge is inside a tour. -/
structure Few (C : Fin 3 → SimpleGraph T) (s : T) (D : Finset T) : Prop where
  step : ∀ r x y, (C r).Adj x y → ∃ d ∈ D, y - x - d ∈ AddSubgroup.zmultiples s
  out : ∀ r x y, (C r).Adj x y → y - x ∉ AddSubgroup.zmultiples s

variable {D : Finset T}

omit [DecidableEq T] in
theorem TourLabels.iff {l : T → T} (hl : TourLabels s l) {t t' : T} :
    l t = l t' ↔ t' - t ∈ AddSubgroup.zmultiples s := by
  rw [hl]
  classical
  constructor
  · rintro ⟨k, rfl⟩
    rw [add_sub_cancel_left]
    exact nsmul_mem (AddSubgroup.mem_zmultiples s) k
  · intro h
    obtain ⟨k, hk⟩ := (mem_zmultiples_iff_mem_range_addOrderOf.1 h |> Finset.mem_image.1)
    exact ⟨k, by rw [hk.2]; abel⟩

theorem TourLabels.count {l : T → T} (hl : TourLabels s l) :
    count l = (AddSubgroup.zmultiples s).index := by
  obtain ⟨l₀, h, h₀⟩ := exists_labels s
  rw [← h]
  exact le_antisymm (count_le_of_le fun a b k => (hl a b).2 ((h₀ a b).1 k))
    (count_le_of_le fun a b k => (h₀ a b).2 ((hl a b).1 k))

/-- The labels next to that of `t`. -/
def beside (l : T → T) (D : Finset T) (t : T) : Finset T := D.image fun d => l (t + d)

omit [Fintype T] in
theorem card_beside {l : T → T} (t : T) : (beside l D t).card ≤ D.card := Finset.card_image_le

theorem Few.mem {l : T → T} (F : Few C s D) (hl : TourLabels s l) {r : Fin 3} {x y t : T}
    (h : (C r).Adj x y) (e : l x = l t) : l y ∈ beside l D t := by
  obtain ⟨d, hd, m⟩ := F.step r x y h
  refine Finset.mem_image.2 ⟨d, hd, hl.iff.2 ?_⟩
  have := add_mem m (neg_mem (hl.iff.1 e))
  rwa [show y - x - d + -(t - x) = y - (t + d) by abel] at this

omit [DecidableEq T] in
theorem Few.ne {l : T → T} (F : Few C s D) (hl : TourLabels s l) {r : Fin 3} {x y : T}
    (h : (C r).Adj x y) : l x ≠ l y := fun e => F.out r x y h (hl.iff.1 e)

/-- The labels of a path and those next to it. -/
def around (l : T → T) (D : Finset T) (u v w : T) : Finset T :=
  insert (l v) (beside l D v) ∪ ((beside l D u).erase (l v) ∪ (beside l D w).erase (l v))

omit [Fintype T] in
theorem mem_around {l : T → T} {u v w x : T} : x ∈ around l D u v w ↔
    x = l v ∨ x ∈ beside l D v ∨ x ∈ beside l D u ∨ x ∈ beside l D w := by
  simp only [around, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
  tauto

theorem Few.card_around {l : T → T} (F : Few C s D) (hl : TourLabels s l) {r : Fin 3} {u v w : T}
    (uv : (C r).Adj u v) (vw : (C r).Adj v w) : (around l D u v w).card + 1 ≤ 3 * D.card := by
  have h1 := Finset.card_erase_of_mem (F.mem hl uv rfl)
  have h2 := Finset.card_erase_of_mem (F.mem hl vw.symm rfl)
  have p1 := Finset.card_pos.2 ⟨_, F.mem hl uv rfl⟩
  have p2 := Finset.card_pos.2 ⟨_, F.mem hl vw.symm rfl⟩
  have c1 := card_beside (D := D) (l := l) u
  have c2 := card_beside (D := D) (l := l) v
  have c3 := card_beside (D := D) (l := l) w
  have := Finset.card_insert_le (l v) (beside l D v)
  refine (Nat.add_le_add_right ((Finset.card_union_le _ _).trans (Nat.add_le_add this
    (Finset.card_union_le _ _))) 1).trans ?_
  omega

variable {G : SimpleGraph T}

/-- The labels `c` glue only tours of places of `B`. -/
def GluesOnly (l c : T → T) (B : Finset T) : Prop :=
  ∀ a b, c a = c b → l a = l b ∨ (∃ t ∈ B, l a = l t) ∧ ∃ t ∈ B, l b = l t

omit [AddCommGroup T] [Fintype T] in
theorem GluesOnly.glue {l c : T → T} {B : Finset T} (h : GluesOnly l c B) {p q : T} (hp : p ∈ B)
    (hq : q ∈ B) : GluesOnly l (glue c p q) B := by
  have key : ∀ {a t}, t ∈ B → c a = c t → ∃ t ∈ B, l a = l t := fun ht e => by
    rcases h _ _ e with h | h
    exacts [⟨_, ht, h⟩, h.1]
  intro a b k
  simp only [LayerStages.glue] at k
  split_ifs at k with h1 h2 h2
  · exact Or.inr ⟨key hq h1, key hq h2⟩
  · exact Or.inr ⟨key hq h1, key hp k.symm⟩
  · exact Or.inr ⟨key hp k, key hq h2⟩
  · exact h _ _ k

/-- **The next path**, when `c` has glued the tours of some places `B` together. A tour `o` is not
next to any of these. -/
theorem Few.next (F : Few C s D) {l : T → T} (hl : TourLabels s l) {r : Fin 3}
    (hC : PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G (C r)) {c : T → T} {B : Finset T}
    (le : ∀ a b, l a = l b → c a = c b) (only : GluesOnly l c B) (big : 4 ≤ count c) {o : T}
    (ho : ∀ t ∈ B, l o ≠ l t) (ho' : ∀ t ∈ B, l o ∉ beside l D t) (v : T) :
    ∃ x y z, (C r).Adj x y ∧ (C r).Adj y z ∧ c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z ∧
      (∀ t ∈ B, c y ≠ c t) ∧ (∀ t ∈ B, c z ≠ c t) ∧ ((∃ t ∈ B, c x = c t) → x ≠ v) := by
  obtain ⟨g, W⟩ := exists_isWalk hC
  have ho₁ : ¬ ∃ t ∈ B, c o = c t := by
    rintro ⟨t, ht, e⟩
    rcases only _ _ e with h | ⟨⟨t', ht', h⟩, -⟩
    exacts [ho t ht h, ho t' ht' h]
  have stay : ∀ x y, (C r).Adj x y → (¬ ∃ t ∈ B, c x = c t) → c x ≠ c y := fun x y a h e => by
    rcases only _ _ e with h' | ⟨⟨t, ht, h'⟩, -⟩
    exacts [F.ne hl a h', h ⟨t, ht, le _ _ h'⟩]
  have apart : ∀ x y, (C r).Adj x y → c x = c o → ¬ ∃ t ∈ B, c y = c t := by
    rintro x y a e ⟨t, ht, e'⟩
    have xo : l x = l o := by
      rcases only _ _ e with h | ⟨-, t', ht', h⟩
      exacts [h, absurd h (ho t' ht')]
    obtain ⟨t', ht', h⟩ : ∃ t ∈ B, l y = l t := by
      rcases only _ _ e' with h | h
      exacts [⟨t, ht, h⟩, h.1]
    exact ho' t' ht' (xo ▸ F.mem hl a.symm h)
  obtain ⟨x, y, z, xy, yz, h1, h2, h3, h4, h5, h6⟩ :=
    W.exists_fresh (c := c) (B := fun y => ∃ t ∈ B, y = c t) o ho₁ stay apart (exists_four big) v
  exact ⟨x, y, z, xy, yz, h1, h2, h3, fun t ht e => h4 ⟨t, ht, e⟩, fun t ht e => h5 ⟨t, ht, e⟩, h6⟩

/-- **Few neighbours: paths from an edge**, if there are `3 d` tours or more, for `d` steps. -/
theorem Few.pathsFrom (F : Few C s D)
    (hC : ∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G (C r))
    (many : 3 * D.card ≤ (AddSubgroup.zmultiples s).index)
    (six : 6 ≤ (AddSubgroup.zmultiples s).index) :
    PathsFrom C s := by
  intro l hl r₁ r₂ p q r12 pq
  have cl := hl.count
  obtain ⟨g, W⟩ := exists_isWalk (hC r₁)
  obtain ⟨t, h1, h2, -⟩ := exists_four (c := l) (by omega) (l p) (l q) (l q)
  obtain ⟨u, v, w, uv, vw, luw, e⟩ :=
    W.exists_from (c := l) pq (fun x y a => F.ne hl a) h1 h2
  have luv := F.ne hl uv
  have lvw := F.ne hl vw
  obtain ⟨o, ho⟩ := exists_label (c := l) (F := around l D u v w)
    (by have := F.card_around hl uv vw; omega)
  simp only [mem_around, not_or] at ho
  obtain ⟨o1, o2, o3, o4⟩ := ho
  have only₀ : GluesOnly l l {u, v, w} := fun _ _ h => Or.inl h
  have only : GluesOnly l (glue (glue l u v) v w) {u, v, w} :=
    (only₀.glue (by simp) (by simp)).glue (by simp) (by simp)
  have cu : glue (glue l u v) v w u = glue (glue l u v) v w v := glue_mono glue_ends
  have cw : glue (glue l u v) v w v = glue (glue l u v) v w w := glue_ends
  have cc := count_two luv lvw luw
  have big : 4 ≤ count (glue (glue l u v) v w) := by omega
  obtain ⟨x, y, z, xy, yz, h1, h2, h3, h4, h5, h6⟩ := F.next hl (hC r₂)
    (fun a b h => glue_mono (glue_mono h)) only big (o := o)
    (by
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨fun h => o2 (h ▸ F.mem hl uv.symm rfl), o1, fun h => o2 (h ▸ F.mem hl vw rfl)⟩)
    (by simpa using ⟨o3, o2, o4⟩) v
  obtain ⟨u', w', hf, -⟩ := fresh_of uv vw luv lvw luw (fun a b h => glue_mono (glue_mono h)) cu cw
    xy yz h1 h2 h3 (h4 v (by simp)) (h5 v (by simp)) fun h => h6 ⟨v, by simp, h⟩
  exact ⟨u, v, w, u', y, w', hf, e⟩

/-- **Few neighbours: paths beside an edge**, if there are `5 d` tours or more, for `d` steps. -/
theorem Few.pathsBeside (F : Few C s D)
    (hC : ∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G (C r))
    (many : 5 * D.card ≤ (AddSubgroup.zmultiples s).index)
    (seven : 7 ≤ (AddSubgroup.zmultiples s).index) : PathsBeside C s := by
  intro l hl r₁ r₂ r p q r12 pq
  have cl := hl.count
  have npq := F.ne hl pq
  have mp := F.mem hl pq.symm rfl
  have mq := F.mem hl pq rfl
  have cp := card_beside (D := D) (l := l) p
  have cq := card_beside (D := D) (l := l) q
  have D0 := Finset.card_pos.2 ⟨_, mq⟩
  -- the first path
  obtain ⟨o, ho⟩ := exists_label (c := l) (F := beside l D p ∪ beside l D q)
    (lt_of_le_of_lt (Finset.card_union_le _ _) (by omega))
  rw [Finset.mem_union, not_or] at ho
  have only₁ : GluesOnly l (glue l p q) {p, q} := by
    have : GluesOnly l l {p, q} := fun _ _ h => Or.inl h
    exact this.glue (by simp) (by simp)
  have c₁ := count_glue npq
  have big₁ : 4 ≤ count (glue l p q) := by omega
  obtain ⟨u, v, w, uv, vw, luv, lvw, luw, -, -, -⟩ := F.next hl (hC r₁)
    (fun a b h => glue_mono h) only₁ big₁ (o := o)
    (by
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨fun h => ho.2 (h ▸ mp), fun h => ho.1 (h ▸ mq)⟩)
    (by simpa using ho) p
  -- the second path
  obtain ⟨o, ho⟩ := exists_label (c := l)
    (F := around l D u v w ∪ (beside l D p ∪ beside l D q)) (by
      have h1 := F.card_around hl uv vw
      have h2 := Finset.card_union_le (around l D u v w) (beside l D p ∪ beside l D q)
      have h3 := Finset.card_union_le (beside l D p) (beside l D q)
      omega)
  simp only [Finset.mem_union, mem_around, not_or] at ho
  obtain ⟨⟨o1, o2, o3, o4⟩, o5, o6⟩ := ho
  have only₂ : GluesOnly l (glue (glue (glue l p q) u v) v w) {p, q, u, v, w} := by
    have : GluesOnly l l {p, q, u, v, w} := fun _ _ h => Or.inl h
    exact ((this.glue (by simp) (by simp)).glue (by simp) (by simp)).glue (by simp) (by simp)
  have c₂ := count_two luv lvw luw
  have big₂ : 4 ≤ count (glue (glue (glue l p q) u v) v w) := by omega
  obtain ⟨x, y, z, xy, yz, h1, h2, h3, h4, h5, h6⟩ := F.next hl (hC r₂)
    (fun a b h => glue_mono (glue_mono (glue_mono h))) only₂ big₂ (o := o)
    (by
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨fun h => o6 (h ▸ mp), fun h => o5 (h ▸ mq), fun h => o2 (h ▸ F.mem hl uv.symm rfl),
        o1, fun h => o2 (h ▸ F.mem hl vw rfl)⟩)
    (by simpa using ⟨o5, o6, o3, o2, o4⟩) v
  have fine : ∀ {a b}, glue l p q a ≠ glue l p q b → l a ≠ l b := fun h k => h (glue_mono k)
  obtain ⟨u', w', hf, or⟩ := fresh_of uv vw (fine luv) (fine lvw) (fine luw)
    (fun a b h => glue_mono (glue_mono (glue_mono h))) (glue_mono glue_ends) glue_ends
    xy yz h1 h2 h3 (h4 v (by simp)) (h5 v (by simp)) fun h => h6 ⟨v, by simp, h⟩
  refine ⟨u, v, w, u', y, w', hf, hf.beside npq ?_⟩
  have c₃ : count (four (glue l p q) u v w u' y w') + 2 =
      count (glue (glue (glue l p q) u v) v w) := by
    rcases or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact count_two h1 h2 h3
    · exact count_two h2.symm h1.symm h3.symm
  omega

/-! ### Neighbours on different tours -/

omit [DecidableEq T] in
/-- Three places in a row on a cycle, away from the tours of the places of `Q`. -/
theorem exists_path_away {D : SimpleGraph T} (deg : ∀ v, (D.neighborSet v).encard = 2)
    {Q : Finset T} (room : 3 * Q.card < (AddSubgroup.zmultiples s).index) :
    ∃ u v w, D.Adj u v ∧ D.Adj v w ∧ u ≠ w ∧ ∀ q ∈ Q, q - u ∉ AddSubgroup.zmultiples s ∧
      q - v ∉ AddSubgroup.zmultiples s ∧ q - w ∉ AddSubgroup.zmultiples s := by
  classical
  let F : Finset T := Q.biUnion fun x => (Finset.range (addOrderOf s)).image fun k => x + k • s
  have cF : F.card ≤ Q.card * addOrderOf s :=
    Finset.card_biUnion_le_card_mul _ _ (addOrderOf s)
      fun x _ => Finset.card_image_le.trans (by simp)
  have outF : ∀ {t}, t ∉ F → ∀ q ∈ Q, q - t ∉ AddSubgroup.zmultiples s := fun {t} h q hq k => by
    have k : t - q ∈ AddSubgroup.zmultiples s := by simpa using neg_mem k
    obtain ⟨j, hj⟩ := mem_zmultiples_iff_mem_range_addOrderOf.1 k |> Finset.mem_image.1
    exact h (Finset.mem_biUnion.2 ⟨q, hq, Finset.mem_image.2 ⟨j, hj.1, by rw [hj.2]; abel⟩⟩)
  have cT : addOrderOf s * (AddSubgroup.zmultiples s).index = Fintype.card T := by
    rw [← Nat.card_zmultiples, AddSubgroup.card_mul_index, Nat.card_eq_fintype_card]
  obtain ⟨u, v, w, uv, vw, uw, hu, hv, hw, -⟩ := exists_three deg F ∅ (by
    rw [← cT, Finset.card_empty, add_zero]
    calc 3 * F.card ≤ 3 * (Q.card * addOrderOf s) := Nat.mul_le_mul_left _ cF
      _ = addOrderOf s * (3 * Q.card) := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_left room (addOrderOf_pos s))
  exact ⟨u, v, w, uv, vw, uw, fun q hq => ⟨outF hu q hq, outF hv q hq, outF hw q hq⟩⟩

/-- **On each cycle, a place and its two neighbours are on three tours.** -/
def Spread (C : Fin 3 → SimpleGraph T) (s : T) : Prop :=
  ∀ r v a b, (C r).Adj v a → (C r).Adj v b → a ≠ b → v - a ∉ AddSubgroup.zmultiples s ∧
    v - b ∉ AddSubgroup.zmultiples s ∧ a - b ∉ AddSubgroup.zmultiples s

omit [DecidableEq T] in
theorem Spread.labels (F : Spread C s) {l : T → T} (hl : TourLabels s l) {r : Fin 3} {u v w : T}
    (uv : (C r).Adj u v) (vw : (C r).Adj v w) (uw : u ≠ w) :
    l u ≠ l v ∧ l v ≠ l w ∧ l u ≠ l w := by
  obtain ⟨h1, h2, h3⟩ := F r v u w uv.symm vw uw
  exact ⟨fun h => h1 (hl.iff.1 h), fun h => h2 (hl.iff.1 h.symm), fun h => h3 (hl.iff.1 h.symm)⟩

/-- A second path, away from the first one. -/
theorem Spread.fresh (F : Spread C s) {l : T → T} (hl : TourLabels s l) {r₁ r₂ : Fin 3}
    {u v w x y z : T} (uv : (C r₁).Adj u v) (vw : (C r₁).Adj v w) (uw : u ≠ w)
    (xy : (C r₂).Adj x y) (yz : (C r₂).Adj y z) (xz : x ≠ z)
    (off : ∀ q ∈ ({u, v, w} : Finset T), q - x ∉ AddSubgroup.zmultiples s ∧
      q - y ∉ AddSubgroup.zmultiples s ∧ q - z ∉ AddSubgroup.zmultiples s) :
    Fresh C l r₁ r₂ u v w x y z := by
  obtain ⟨l1, l2, l3⟩ := F.labels hl uv vw uw
  obtain ⟨m1, m2, m3⟩ := F.labels hl xy yz xz
  have lab : ∀ {q t}, q - t ∉ AddSubgroup.zmultiples s → l t ≠ l q := fun h k => h (hl.iff.1 k)
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at off
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨d1, d2, d3⟩⟩ := off
  have dif : ∀ {a b}, l a ≠ l b → a ≠ b := fun h k => h (congrArg l k)
  refine ⟨uv, vw, l1, l2, l3, xy, yz, ?_, ?_, ?_, ⟨dif (lab a1), dif (lab b1), dif (lab a2),
    dif (lab b2)⟩, ⟨dif (lab b2), dif (lab d2), dif (lab b3), dif (lab d3)⟩⟩
  all_goals simp [glue, l2.symm, lab b1, lab b2, lab b3, lab d1, lab d2,
    lab d3, m1, m2, m3]

theorem Spread.pathsFrom (F : Spread C s) (deg : ∀ r v, ((C r).neighborSet v).encard = 2)
    (many : 10 ≤ (AddSubgroup.zmultiples s).index) : PathsFrom C s := by
  intro l hl r₁ r₂ p q r12 pq
  obtain ⟨w, qw, wp⟩ : ∃ w, (C r₁).Adj q w ∧ p ≠ w := by
    obtain ⟨a, b, ab, hab⟩ := Set.encard_eq_two.1 (deg r₁ q)
    have ha : (C r₁).Adj q a := by rw [← mem_neighborSet, hab]; simp
    have hb : (C r₁).Adj q b := by rw [← mem_neighborSet, hab]; simp
    by_cases h : p = a
    · exact ⟨b, hb, h ▸ ab⟩
    · exact ⟨a, ha, h⟩
  have := Finset.card_le_three (a := p) (b := q) (c := w)
  obtain ⟨x, y, z, xy, yz, xz, off⟩ := exists_path_away (s := s) (deg r₂) (Q := {p, q, w})
    (by omega)
  exact ⟨p, q, w, x, y, z, F.fresh hl pq qw wp xy yz xz off, Or.inl ⟨rfl, rfl⟩⟩

theorem Spread.pathsBeside (F : Spread C s) (deg : ∀ r v, ((C r).neighborSet v).encard = 2)
    (many : 16 ≤ (AddSubgroup.zmultiples s).index) : PathsBeside C s := by
  intro l hl r₁ r₂ r p q r12 pq
  have npq : l p ≠ l q := by
    obtain ⟨a, b, ab, hab⟩ := Set.encard_eq_two.1 (deg r q)
    have ha : (C r).Adj q a := by rw [← mem_neighborSet, hab]; simp
    have hb : (C r).Adj q b := by rw [← mem_neighborSet, hab]; simp
    by_cases h : p = a
    · exact (F.labels hl pq hb (h ▸ ab)).1
    · exact (F.labels hl pq ha h).1
  have c2 := Finset.card_le_two (a := p) (b := q)
  obtain ⟨u, v, w, uv, vw, uw, off₁⟩ := exists_path_away (s := s) (deg r₁) (Q := {p, q})
    (by omega)
  have c5 : ({p, q, u, v, w} : Finset T).card ≤ 5 := Finset.card_le_five
  obtain ⟨x, y, z, xy, yz, xz, off⟩ := exists_path_away (s := s) (deg r₂)
    (Q := {p, q, u, v, w}) (by omega)
  refine ⟨u, v, w, x, y, z, F.fresh hl uv vw uw xy yz xz fun t ht => off t (by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
    tauto), fun h => npq ?_⟩
  have lab : ∀ {t}, p - t ∉ AddSubgroup.zmultiples s → l p ≠ l t :=
    fun h k => h (hl.iff.1 k.symm)
  obtain ⟨a1, a2, a3⟩ := off₁ p (by simp)
  obtain ⟨b1, b2, b3⟩ := off p (by simp)
  exact glue_apart (glue_apart (glue_apart (glue_apart (fun _ k => k) (lab a1) (lab a2)) (lab a2)
    (lab a3)) (lab b1) (lab b2)) (lab b2) (lab b3) q h

end exist

/-! ### From the steps of a group -/

section group

variable {A : Type*} [AddCommGroup A] {a : A} {L : Set A} {H : AddSubgroup A}

/-- **The steps `L` are in few classes modulo `a`**: each is in the class of one of `D`, and none is
a multiple of `a`. The elements `D` are in the subgroup `H`. -/
structure FewClasses (a : A) (H : AddSubgroup A) (L : Set A) (D : Finset A) : Prop where
  mem : ∀ d ∈ D, d ∈ H
  out : ∀ x ∈ L, x ∉ AddSubgroup.zmultiples a
  cover : ∀ x ∈ L, ∃ d ∈ D, x - d ∈ AddSubgroup.zmultiples a

/-- A multiple `s` of `a` in `H` with as many classes in `H` as `a` has in the group gives all the
multiples of `a` that are in `H`. -/
theorem mem_zmultiples_of_index [Finite A] (top : AddSubgroup.zmultiples a ⊔ H = ⊤) {s : H}
    (hs : (s : A) ∈ AddSubgroup.zmultiples a)
    (index : (AddSubgroup.zmultiples s).index = (AddSubgroup.zmultiples a).index) {x : H}
    (hx : (x : A) ∈ AddSubgroup.zmultiples a) : x ∈ AddSubgroup.zmultiples s := by
  have le : AddSubgroup.zmultiples s ≤ (AddSubgroup.zmultiples a).addSubgroupOf H :=
    AddSubgroup.zmultiples_le.2 (AddSubgroup.mem_addSubgroupOf.2 hs)
  have e : ((AddSubgroup.zmultiples a).addSubgroupOf H).index =
      (AddSubgroup.zmultiples a).index := by
    have := AddSubgroup.relIndex_sup_right (H := H) (K := AddSubgroup.zmultiples a)
    rw [sup_comm, top, AddSubgroup.relIndex_top_right] at this
    exact this.symm
  have h := AddSubgroup.relIndex_mul_index le
  rw [e, index] at h
  have one : (AddSubgroup.zmultiples s).relIndex
      ((AddSubgroup.zmultiples a).addSubgroupOf H) = 1 :=
    Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite)
      (h.trans (one_mul _).symm)
  exact AddSubgroup.relIndex_eq_one.1 one (AddSubgroup.mem_addSubgroupOf.2 hx)

theorem FewClasses.few {D : Finset A} (F : FewClasses a H L D) {s : H}
    (hs : (s : A) ∈ AddSubgroup.zmultiples a)
    (up : ∀ x : H, (x : A) ∈ AddSubgroup.zmultiples a → x ∈ AddSubgroup.zmultiples s)
    {C : Fin 3 → SimpleGraph H} (adj : ∀ r t t', (C r).Adj t t' → ((t' - t : H) : A) ∈ L) :
    ∃ D' : Finset H, D'.card ≤ D.card ∧ Few C s D' := by
  classical
  refine ⟨D.subtype (· ∈ H), (Finset.card_subtype _ _).trans_le (Finset.card_filter_le _ _),
    fun r x y h => ?_, fun r x y h k => F.out _ (adj r x y h) ?_⟩
  · obtain ⟨d, hd, m⟩ := F.cover _ (adj r x y h)
    exact ⟨⟨d, F.mem d hd⟩, Finset.mem_subtype.2 hd, up _ (by simpa using m)⟩
  · obtain ⟨j, hj⟩ := k
    simp only at hj
    rw [← hj]
    exact zsmul_mem hs j

end group

end LayerStages
