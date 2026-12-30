module

public import MusicConjectures.Paths.BundleEven
public import MusicConjectures.Paths.OrderFourStep

/-!
# Heights for the squares of three bundles, column by column

`s` is a step in a finite commutative group, with three bundles of tours over the classes modulo
its multiples. A square of the bundle `r` is given by its column: it goes from a class `q` to the
next one `μ r q` along the bundle. Here heights are chosen for given columns `K r`.

* `LabelRoom`: the tours blocked for each square are few enough, so that the squares can be placed
  one after the other, those with the most blocked tours first.
* `endsAt`: how many squares of the bundle `r` meet in a class.
* **`exists_column_heights`**: the bundle 0 comes first, two squares at a time after the first ones
  (`BundleGrow.lean`), then the bundle 1 and the bundle 2, on free places.
-/

@[expose] public section

namespace LiftedTours

open Strands

variable {A : Type*} [AddCommGroup A] {s : A} {m : ℕ}

/-- Squares with `b q` labels blocked for the class `q` can take different labels among `g`. -/
def LabelRoom {Q : Type*} (g : ℕ) (E : Finset Q) (b : Q → ℕ) : Prop :=
  ∀ q ∈ E, (E.filter fun q' => b q ≤ b q').card + b q ≤ g

/-- With one square less than tours: many squares have fewer labels blocked. -/
theorem room_of_lt {Q : Type*} {g : ℕ} {E : Finset Q} {b : Q → ℕ} (card : E.card + 1 = g)
    (h : ∀ q ∈ E, b q ≤ (E.filter fun q' => b q' < b q).card + 1) : LabelRoom g E b := by
  intro q hq
  have h1 := h q hq
  have h2 := Finset.card_filter_add_card_filter_not (s := E) fun q' => b q ≤ b q'
  simp only [not_le] at h2
  omega

section pick

variable {g : ℕ} [NeZero g] {L : A → ZMod g} {ν : Equiv.Perm A}
  [DecidableEq (A ⧸ AddSubgroup.zmultiples s)]

/-- The squares are placed one after the other, those with the most blocked labels first. -/
theorem exists_pick_of_room {F : A ⧸ AddSubgroup.zmultiples s → Finset A}
    {E : Finset (A ⧸ AddSubgroup.zmultiples s)} {b : A ⧸ AddSubgroup.zmultiples s → ℕ}
    (hF : ∀ q ∈ E, (blocked L q (F q)).card ≤ b q) (room : LabelRoom g E b) :
    ∃ x : A ⧸ AddSubgroup.zmultiples s → A, Pick L F E x := by
  obtain ⟨n, hn⟩ : ∃ n, E.card = n := ⟨_, rfl⟩
  induction n generalizing E with
  | zero => rw [Finset.card_eq_zero.1 hn]; exact ⟨fun _ => 0, .empty⟩
  | succ n ih =>
    obtain ⟨q, hq, le⟩ := E.exists_min_image b (Finset.card_pos.1 (by omega))
    have ce := Finset.card_erase_of_mem hq
    obtain ⟨x, a⟩ := ih (E := E.erase q) (fun q' h => hF q' (Finset.mem_of_mem_erase h))
      (fun q' h => le_trans (Nat.add_le_add_right (Finset.card_le_card
        (Finset.filter_subset_filter _ (Finset.erase_subset _ _))) _)
        (room q' (Finset.mem_of_mem_erase h))) (by omega)
    obtain ⟨x', a', -⟩ := a.extend (E' := {q}) (by simp) fun q' h => by
      obtain rfl := Finset.mem_singleton.1 h
      have h1 := room q' hq
      rw [Finset.filter_true_of_mem fun p hp => le p hp] at h1
      have := hF q' hq
      rw [Finset.card_singleton]; omega
    rw [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hq] at a'
    exact ⟨x', a'⟩

end pick

variable {ν : Fin 3 → Equiv.Perm A} {μ : Fin 3 → Equiv.Perm (A ⧸ AddSubgroup.zmultiples s)}

section places

variable [DecidableEq A] [DecidableEq (A ⧸ AddSubgroup.zmultiples s)]

/-- How many squares with columns in `K` meet in the class `p`. -/
def endsAt {Q : Type*} [DecidableEq Q] (h : Equiv.Perm Q) (K : Finset Q) (p : Q) : ℕ :=
  (if p ∈ K then 1 else 0) + if h.symm p ∈ K then 1 else 0

/-- The places of the squares of the columns `K`. -/
def places (ν : Equiv.Perm A) (K : Finset (A ⧸ AddSubgroup.zmultiples s))
    (x : A ⧸ AddSubgroup.zmultiples s → A) : Finset A := K.image x ∪ K.image fun q => ν (x q)

theorem card_places_le {ν : Equiv.Perm A} {μ : Equiv.Perm (A ⧸ AddSubgroup.zmultiples s)}
    (hμ : ∀ a, cls s (ν a) = μ (cls s a)) {K : Finset (A ⧸ AddSubgroup.zmultiples s)}
    {x : A ⧸ AddSubgroup.zmultiples s → A} (hx : ∀ q ∈ K, cls s (x q) = q)
    (p : A ⧸ AddSubgroup.zmultiples s) :
    ((places ν K x).filter fun a => cls s a = p).card ≤ endsAt μ K p := by
  rw [places, Finset.filter_union]
  refine (Finset.card_union_le _ _).trans (add_le_add ?_ ?_)
  · split_ifs with h
    · refine (Finset.card_le_card (t := {x p}) fun a ha => ?_).trans (by simp)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ha
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 h1
      rw [hx q hq] at h2; simp [h2]
    · rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a ha h2
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 ha
      rw [hx q hq] at h2; exact h (h2 ▸ hq)
  · split_ifs with h
    · refine (Finset.card_le_card (t := {ν (x (μ.symm p))}) fun a ha => ?_).trans (by simp)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ha
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 h1
      rw [hμ, hx q hq] at h2; simp [← h2]
    · rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a ha h2
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 ha
      rw [hμ, hx q hq] at h2; exact h (by rw [← h2]; simpa using hq)

/-- The places of the class `q` where a square to the next class would meet a place of `W`. -/
def spoiled (ν : Equiv.Perm A) (μ : Equiv.Perm (A ⧸ AddSubgroup.zmultiples s)) (W : Finset A)
    (q : A ⧸ AddSubgroup.zmultiples s) : Finset A :=
  (W.filter fun a => cls s a = q) ∪ (W.filter fun a => cls s a = μ q).image ν.symm

theorem card_spoiled_le {ν : Equiv.Perm A} {μ : Equiv.Perm (A ⧸ AddSubgroup.zmultiples s)}
    {W : Finset A} {w : A ⧸ AddSubgroup.zmultiples s → ℕ}
    (hw : ∀ p, (W.filter fun a => cls s a = p).card ≤ w p) (q : A ⧸ AddSubgroup.zmultiples s) :
    (spoiled ν μ W q).card ≤ w q + w (μ q) :=
  (Finset.card_union_le _ _).trans (add_le_add (hw q) (Finset.card_image_le.trans (hw _)))

theorem not_spoiled {ν : Equiv.Perm A} {μ : Equiv.Perm (A ⧸ AddSubgroup.zmultiples s)}
    (hμ : ∀ a, cls s (ν a) = μ (cls s a)) {W : Finset A} {q : A ⧸ AddSubgroup.zmultiples s} {a : A}
    (h : a ∉ spoiled ν μ W q) (ha : cls s a = q) : a ∉ W ∧ ν a ∉ W := by
  rw [spoiled, Finset.mem_union, not_or, Finset.mem_filter, Finset.mem_image] at h
  exact ⟨fun h' => h.1 ⟨h', ha⟩, fun h' => h.2 ⟨ν a, Finset.mem_filter.2 ⟨h', by rw [hμ, ha]⟩,
    by simp⟩⟩

end places

/-- **Three bundles without a common edge**: in each bundle no square starts where one ends, and the
squares of a later bundle are off the places of the earlier ones. -/
theorem noShared_of_places [DecidableEq A] [DecidableEq (A ⧸ AddSubgroup.zmultiples s)]
    (hμ : ∀ r a, cls s (ν r a) = μ r (cls s a))
    {K : Fin 3 → Finset (A ⧸ AddSubgroup.zmultiples s)}
    {y : Fin 3 → A ⧸ AddSubgroup.zmultiples s → A} (hy : ∀ r, ∀ q ∈ K r, cls s (y r q) = q)
    (touch : ∀ r, ∀ a ∈ (K r).image (y r), ν r a ∉ (K r).image (y r))
    (free1 : ∀ q ∈ K 1, y 1 q ∉ spoiled (ν 1) (μ 1) (places (ν 0) (K 0) (y 0)) q)
    (free2 : ∀ q ∈ K 2, y 2 q ∉ spoiled (ν 2) (μ 2)
      (places (ν 0) (K 0) (y 0) ∪ places (ν 1) (K 1) (y 1)) q) :
    NoShared ν fun r => (K r).image (y r) := by
  have mem : ∀ {r a}, a ∈ (K r).image (y r) →
      a ∈ places (ν r) (K r) (y r) ∧ ν r a ∈ places (ν r) (K r) (y r) := by
    intro r a ha
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 ha
    exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq),
      Finset.mem_union_right _ (Finset.mem_image.2 ⟨q, hq, rfl⟩)⟩
  have late : ∀ r r', r < r' → ∀ a ∈ (K r').image (y r'),
      a ∉ places (ν r) (K r) (y r) ∧ ν r' a ∉ places (ν r) (K r) (y r) := by
    intro r r' hr a ha
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 ha
    rcases (by omega : r = 0 ∧ r' = 1 ∨ r' = 2 ∧ (r = 0 ∨ r = 1)) with ⟨rfl, rfl⟩ | ⟨rfl, h⟩
    · exact not_spoiled (hμ 1) (free1 q hq) (hy 1 q hq)
    · obtain ⟨n1, n2⟩ := not_spoiled (hμ 2) (free2 q hq) (hy 2 q hq)
      rcases h with rfl | rfl
      · exact ⟨fun h => n1 (Finset.mem_union_left _ h), fun h => n2 (Finset.mem_union_left _ h)⟩
      · exact ⟨fun h => n1 (Finset.mem_union_right _ h), fun h => n2 (Finset.mem_union_right _ h)⟩
  intro r r' a ha b hb
  rcases lt_trichotomy r r' with h | rfl | h
  · obtain ⟨n1, n2⟩ := late r r' h b hb
    obtain ⟨m1, m2⟩ := mem ha
    exact ⟨fun e => absurd (e ▸ m1) n1, fun e => n2 (e ▸ m1), fun e => absurd (e ▸ m2) n2⟩
  · exact ⟨fun _ => rfl, fun e => touch r b hb (e ▸ ha), fun _ => rfl⟩
  · obtain ⟨n1, n2⟩ := late r' r h a ha
    obtain ⟨m1, m2⟩ := mem hb
    exact ⟨fun e => absurd (e ▸ m1) n1, fun e => n1 (e ▸ m2), fun e => absurd (e ▸ m2) n2⟩

/-- **Heights for given columns.** The bundle 0 has at least as many columns as tours but one, with
the right parity. The bundles 1 and 2 have one column less than they have tours, and room for their
squares, with `j` places for each label. -/
theorem exists_column_heights [Finite A] [DecidableEq A]
    [DecidableEq (A ⧸ AddSubgroup.zmultiples s)] {g : Fin 3 → ℕ} [∀ r, NeZero (g r)]
    {L : ∀ r, A → ZMod (g r)} (H : ∀ r, Bundle s (ν r) (g r) (L r))
    (order : ∀ y : ℤ, y • s = 0 ↔ (m : ℤ) ∣ y) (hm : 3 ≤ m)
    (hμ : ∀ r a, cls s (ν r a) = μ r (cls s a)) (round : Round (μ 0)) (move : ∀ r k, μ r k ≠ k)
    {K : Fin 3 → Finset (A ⧸ AddSubgroup.zmultiples s)}
    (c0 : 2 ≤ g 0 ∧ g 0 ≤ (K 0).card + 1 ∧ Odd ((K 0).card + g 0))
    (c1 : (K 1).card + 1 = g 1) (c2 : (K 2).card + 1 = g 2) {j₁ j₂ : ℕ} (j1 : 0 < j₁)
    (j2 : 0 < j₂) (h1 : j₁ * g 1 ≤ m) (h2 : j₂ * g 2 ≤ m)
    (room1 : LabelRoom (g 1) (K 1) fun q =>
      (endsAt (μ 0) (K 0) q + endsAt (μ 0) (K 0) (μ 1 q)) / j₁)
    (room2 : LabelRoom (g 2) (K 2) fun q => (endsAt (μ 0) (K 0) q + endsAt (μ 1) (K 1) q +
      (endsAt (μ 0) (K 0) (μ 2 q) + endsAt (μ 1) (K 1) (μ 2 q))) / j₂) :
    ∃ x : Fin 3 → A ⧸ AddSubgroup.zmultiples s → A, (∀ r q, cls s (x r q) = q) ∧
      (∀ r, One (ν r) (sw s ((K r).image (x r)))) ∧ NoShared ν fun r => (K r).image (x r) := by
  have s0 : s ≠ 0 := by
    rintro rfl
    have := Int.le_of_dvd one_pos ((order 1).1 (by simp))
    omega
  have s2 : s + s ≠ 0 := fun h => by
    have := Int.le_of_dvd (by omega) ((order 2).1 (by rw [two_smul, h]))
    omega
  have far : ∀ r y, ∀ z : ℤ, ν r y ≠ y + z • s := fun r y z e =>
    move r (cls s y) (by rw [← hμ, e, cls_shift])
  -- the squares of a bundle, if they have different labels
  have one : ∀ r {E : Finset (A ⧸ AddSubgroup.zmultiples s)} {F x}, Pick (L r) F E x →
      E.card + 1 = g r → One (ν r) (sw s (E.image x)) := by
    intro r E F x a c
    refine (H r).one_of_injOn s0 ((sep_image a.cls).free s0) (fun u hu v hv e => ?_) ?_
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hv
      rw [a.inj hq hq' e]
    · rw [Finset.card_image_of_injOn fun q hq q' hq' e => a.inj hq hq' (congrArg (L r) e), c]
  have bd : ∀ r {q} (F : Finset A) {j w : ℕ}, 0 < j → j * g r ≤ m → F.card ≤ w →
      (blocked (L r) q F).card ≤ w / j := fun r q F j w j0 hj h =>
    (Nat.le_div_iff_mul_le j0).2 ((card_blocked_mul (H r) order hj q F).trans h)
  -- the bundle 0
  obtain ⟨x₀, p0, o0⟩ : ∃ x₀ : A ⧸ AddSubgroup.zmultiples s → A, (∀ q ∈ K 0, cls s (x₀ q) = q) ∧
      One (ν 0) (sw s ((K 0).image x₀)) := by
    obtain ⟨a1, a2, i, a3⟩ := c0
    obtain ⟨S, -, c, gr⟩ := round.exists_grown (Finset.empty_subset (K 0)) (t := g 0 - 1)
      (by omega) (by omega) ⟨i, by omega⟩ (by simp)
    obtain ⟨x, a, -⟩ := (Pick.empty (L := L 0) (F := fun _ => ∅)
      (x := fun _ : A ⧸ AddSubgroup.zmultiples s => (0 : A))).extend
      (Finset.disjoint_empty_left S) fun q _ => by
        have := card_blocked_le (H 0) q ∅
        rw [Finset.card_empty] at this ⊢; omega
    rw [Finset.empty_union] at a
    obtain ⟨z, z1, z2, -⟩ := gr.exists_heights (H 0).comm (hμ 0) (move 0) s0 s2 a.cls
      (one 0 a (by omega))
    exact ⟨z, z1, z2⟩
  -- the bundle 1
  let W₀ := places (ν 0) (K 0) x₀
  have w0 := card_places_le (hμ 0) p0
  obtain ⟨x₁, a1⟩ := exists_pick_of_room (L := L 1) (F := spoiled (ν 1) (μ 1) W₀)
    (fun q _ => bd 1 _ j1 h1 (card_spoiled_le w0 q)) room1
  -- the bundle 2
  let W₁ := W₀ ∪ places (ν 1) (K 1) x₁
  have w1 : ∀ p, (W₁.filter fun a => cls s a = p).card ≤
      endsAt (μ 0) (K 0) p + endsAt (μ 1) (K 1) p := fun p => by
    rw [Finset.filter_union]
    exact (Finset.card_union_le _ _).trans (add_le_add (w0 p) (card_places_le (hμ 1) a1.cls p))
  obtain ⟨x₂, a2⟩ := exists_pick_of_room (L := L 2) (F := spoiled (ν 2) (μ 2) W₁)
    (fun q _ => bd 2 _ j2 h2 (card_spoiled_le w1 q)) room2
  let y : Fin 3 → A ⧸ AddSubgroup.zmultiples s → A := ![x₀, x₁, x₂]
  have hy : ∀ r, ∀ q ∈ K r, cls s (y r q) = q := forall_fin_three.2 ⟨p0, a1.cls, a2.cls⟩
  let x : Fin 3 → A ⧸ AddSubgroup.zmultiples s → A := fun r q => if q ∈ K r then y r q else q.out
  have im : ∀ r, (K r).image (x r) = (K r).image (y r) := fun r =>
    Finset.image_congr fun q hq => by simp only [x]; rw [ite_eq_left (Finset.mem_coe.1 hq)]
  have oy : ∀ r, One (ν r) (sw s ((K r).image (y r))) :=
    forall_fin_three.2 ⟨o0, one 1 a1 c1, one 2 a2 c2⟩
  refine ⟨x, fun r q => ?_, fun r => by rw [im]; exact oy r, ?_⟩
  · simp only [x]
    split_ifs with h
    exacts [hy r q h, Quotient.out_eq q]
  simp only [im]
  exact noShared_of_places hμ hy (fun r a ha h => (oy r).no_touch (H r).comm
    ((sep_image (hy r)).free s0) (far r) ha h) a1.free a2.free

end LiftedTours
