module

public import MusicConjectures.Chords.TetradClasses

/-!
# Layers of a cover: the classes of a subgroup of the note clock

When a chord contains notes that differ by an equal division of the note clock, the chords of its
cover fall into layers, the classes of a subgroup. This file gives two ways of reading the layers on
the nerve: the chords with two degrees in common (`sub_mem_iff_of_twice`), and the chords with many
common neighbours (`sub_mem_iff_of_meets`). In both cases a nerve isomorphism keeps the layers.

`link` gives the whole second chord from the chords that contain one degree.
-/

@[expose] public section

open Finset

namespace OrbitCover

variable {n : ℕ} [NeZero n]

section Layers

/-- Two different notes of `A` stay in `A` when moved up by `d`: the chords `x` and `x + d` of the
cover have two degrees in common. -/
def Twice (A : Finset (ZMod n)) (d : ZMod n) : Prop :=
  ∃ a ∈ A, ∃ a' ∈ A, a ≠ a' ∧ a + d ∈ A ∧ a' + d ∈ A

variable {A B : Finset (ZMod n)} {e : Equiv.Perm (ZMod n)} {Y : ZMod n → ZMod n}

omit [NeZero n] in
/-- A nerve isomorphism keeps the pairs of chords with two degrees in common. -/
theorem twice_rename (hY : ∀ x, (A.image (x - ·)).map e.toEmbedding = B.image (Y x - ·))
    (x y : ZMod n) : Twice B (Y y - Y x) ↔ Twice A (y - x) := by
  constructor
  · rintro ⟨b, hb, b', hb', hne, h₁, h₂⟩
    obtain ⟨a, ha, rfl⟩ := rename_surj hY x hb
    obtain ⟨a', ha', rfl⟩ := rename_surj hY x hb'
    obtain ⟨c, hc, ec⟩ := rename_surj hY y h₁
    obtain ⟨c', hc', ec'⟩ := rename_surj hY y h₂
    have k : y - c = x - a := e.injective (by linear_combination -ec)
    have k' : y - c' = x - a' := e.injective (by linear_combination -ec')
    refine ⟨a, ha, a', ha', fun h => hne (by rw [h]), ?_, ?_⟩
    · rwa [show a + (y - x) = c by linear_combination k]
    · rwa [show a' + (y - x) = c' by linear_combination k']
  · rintro ⟨a, ha, a', ha', hne, h₁, h₂⟩
    refine ⟨_, rename_mem hY x ha, _, rename_mem hY x ha', fun h => hne (rename_inj x h), ?_, ?_⟩
    · convert rename_mem hY y h₁ using 1
      rw [show y - (a + (y - x)) = x - a by ring]; ring
    · convert rename_mem hY y h₂ using 1
      rw [show y - (a' + (y - x)) = x - a' by ring]; ring

omit [NeZero n] in
/-- The chords that contain a degree `y` give the whole of the second chord. -/
theorem link (hAB : A.card = B.card) (hinj : Function.Injective Y)
    (hY : ∀ x, (A.image (x - ·)).map e.toEmbedding = B.image (Y x - ·)) (y : ZMod n) :
    A.image (fun a => Y (y + a) - e y) = B := by
  refine eq_of_subset_of_card_le (fun b hb => ?_) ?_
  · obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    simpa using rename_mem hY (y + a) ha
  · rw [card_image_of_injective _ fun a a' h => add_left_cancel (hinj (sub_left_injective h)), hAB]

/-- A renaming that sends each class of a subgroup into a class separates the classes. -/
theorem sub_mem_iff_of_steps (H : AddSubgroup (ZMod n)) (hinj : Function.Injective Y)
    (h : ∀ x, ∀ z ∈ H, Y (x + z) - Y x ∈ H) (x y : ZMod n) : Y y - Y x ∈ H ↔ y - x ∈ H := by
  refine ⟨fun hy => ?_, fun hy => by simpa using h x _ hy⟩
  let f : H → H := fun z => ⟨Y (x + z) - Y x, h x z z.2⟩
  have hf : Function.Injective f := fun z z' hz =>
    Subtype.ext (add_left_cancel (hinj (sub_left_injective (congrArg Subtype.val hz))))
  obtain ⟨z, hz⟩ := (Finite.injective_iff_surjective.mp hf) ⟨_, hy⟩
  have : y = x + z := (hinj (sub_left_injective (congrArg Subtype.val hz))).symm
  rw [this, add_sub_cancel_left]
  exact z.2

/-- **If a property of the interval between two chords is kept by a nerve isomorphism, and holds in
the first cover exactly for the elements of a subgroup, the nerve isomorphism keeps the classes of
this subgroup.** -/
theorem sub_mem_iff_of_rename (H : AddSubgroup (ZMod n)) {P Q : ZMod n → Prop}
    (hPQ : ∀ x y, Q (Y y - Y x) ↔ P (y - x)) (hP : ∀ d, P d ↔ d ∈ H)
    (hinj : Function.Injective Y) (x y : ZMod n) : Y y - Y x ∈ H ↔ y - x ∈ H := by
  have key : ∀ x y, Q (Y y - Y x) ↔ y - x ∈ H := fun x y => (hPQ x y).trans (hP _)
  have hs := Finite.injective_iff_surjective.mp hinj
  let K : AddSubgroup (ZMod n) :=
    { carrier := {d | Q d}
      zero_mem' := by
        have := (key 0 0).mpr (by rw [sub_self]; exact zero_mem _)
        rwa [sub_self] at this
      add_mem' := fun {d d'} hd hd' => by
        obtain ⟨y, hy⟩ := hs (Y 0 + d)
        obtain ⟨z, hz⟩ := hs (Y y + d')
        have h₁ := (key 0 y).mp (by rw [hy, add_sub_cancel_left]; exact hd)
        have h₂ := (key y z).mp (by rw [hz, add_sub_cancel_left]; exact hd')
        have h₃ := (key 0 z).mpr (by simpa using add_mem h₂ h₁)
        rw [hz, hy, show Y 0 + d + d' - Y 0 = d + d' by ring] at h₃
        exact h₃
      neg_mem' := fun {d} hd => by
        obtain ⟨y, hy⟩ := hs (Y 0 + d)
        have h₁ := (key 0 y).mp (by rw [hy, add_sub_cancel_left]; exact hd)
        have h₂ := (key y 0).mpr (by simpa using neg_mem h₁)
        rw [hy, show Y 0 - (Y 0 + d) = -d by ring] at h₂
        exact h₂ }
  have hcard : Nat.card H = Nat.card K := by
    refine Nat.card_congr (Equiv.ofBijective
      (fun z : H => (⟨Y z - Y 0, (key 0 z).mpr (by simp)⟩ : K)) ⟨fun z z' h => ?_, ?_⟩)
    · exact Subtype.ext (hinj (sub_left_injective (congrArg Subtype.val h)))
    · rintro ⟨d, hd⟩
      obtain ⟨y, hy⟩ := hs (Y 0 + d)
      have h₁ := (key 0 y).mp (by rw [hy, add_sub_cancel_left]; exact hd)
      exact ⟨⟨y, by simpa using h₁⟩, Subtype.ext (by simp [hy])⟩
  have hKH : K = H := le_antisymm (IsAddCyclic.addSubgroup_le_iff_card_dvd.mpr hcard.symm.dvd)
    (IsAddCyclic.addSubgroup_le_iff_card_dvd.mpr hcard.dvd)
  rw [← key x y]
  exact (SetLike.ext_iff.mp hKH (Y y - Y x)).symm

/-- The same for the chords with two degrees in common with a chord. -/
theorem sub_mem_iff_of_twice (H : AddSubgroup (ZMod n)) (hA : ∀ d, Twice A d ↔ d ∈ H)
    (hinj : Function.Injective Y)
    (hY : ∀ x, (A.image (x - ·)).map e.toEmbedding = B.image (Y x - ·)) (x y : ZMod n) :
    Y y - Y x ∈ H ↔ y - x ∈ H :=
  sub_mem_iff_of_rename H (twice_rename hY) hA hinj x y

end Layers

section Meets

variable {A B : Finset (ZMod n)} {e : Equiv.Perm (ZMod n)} {Y : ZMod n → ZMod n}

/-- The chords `x` and `x + d` of the cover have a degree in common. -/
def Meets (A : Finset (ZMod n)) (d : ZMod n) : Prop := ∃ a ∈ A, a + d ∈ A

instance (A : Finset (ZMod n)) : DecidablePred (Meets A) := fun d => by
  unfold Meets; infer_instance

omit [NeZero n] in
theorem meets_rename (hY : ∀ x, (A.image (x - ·)).map e.toEmbedding = B.image (Y x - ·))
    (x y : ZMod n) : Meets B (Y y - Y x) ↔ Meets A (y - x) := by
  constructor
  · rintro ⟨b, hb, h₁⟩
    obtain ⟨a, ha, rfl⟩ := rename_surj hY x hb
    obtain ⟨c, hc, ec⟩ := rename_surj hY y h₁
    have k : y - c = x - a := e.injective (by linear_combination -ec)
    exact ⟨a, ha, by rwa [show a + (y - x) = c by linear_combination k]⟩
  · rintro ⟨a, ha, h₁⟩
    refine ⟨_, rename_mem hY x ha, ?_⟩
    convert rename_mem hY y h₁ using 1
    rw [show y - (a + (y - x)) = x - a by ring]; ring

/-- The number of chords that have a degree in common with the chord `0` and with the chord `d`. -/
def around (A : Finset (ZMod n)) (d : ZMod n) : ℕ :=
  (univ.filter fun z => Meets A z ∧ Meets A (z - d)).card

theorem around_rename (hinj : Function.Injective Y)
    (hY : ∀ x, (A.image (x - ·)).map e.toEmbedding = B.image (Y x - ·)) (x y : ZMod n) :
    around B (Y y - Y x) = around A (y - x) := by
  have hs := Finite.injective_iff_surjective.mp hinj
  refine (card_bij (fun z _ => Y (x + z) - Y x) (fun z hz => ?_) (fun z _ z' _ h => ?_)
    fun c hc => ?_).symm
  · obtain ⟨h₁, h₂⟩ := (mem_filter.mp hz).2
    refine mem_filter.mpr ⟨mem_univ _, (meets_rename hY _ _).mpr (by simpa using h₁), ?_⟩
    rw [sub_sub_sub_cancel_right, meets_rename hY]
    rwa [show x + z - y = z - (y - x) by ring]
  · exact add_left_cancel (hinj (sub_left_injective h))
  · obtain ⟨h₁, h₂⟩ := (mem_filter.mp hc).2
    obtain ⟨w, hw⟩ := hs (c + Y x)
    have hc' : c = Y w - Y x := by rw [hw, add_sub_cancel_right]
    rw [hc', meets_rename hY] at h₁
    rw [hc', sub_sub_sub_cancel_right, meets_rename hY] at h₂
    refine ⟨w - x, mem_filter.mpr ⟨mem_univ _, h₁, ?_⟩, ?_⟩
    · rwa [show w - x - (y - x) = w - y by ring]
    · rw [hc', add_sub_cancel]

open Classical in
/-- **If the intervals between the chords that meet are a subgroup `H`, a set `S` in one class `c`
of `H`, and the opposites of `S`, a nerve isomorphism keeps the classes of `H`**, when neither `2 c`
nor `3 c` is in `H` and `S` is small enough or meets its transpositions by `H` often enough. -/
theorem sub_mem_iff_of_meets (H : AddSubgroup (ZMod n)) {S : Finset (ZMod n)} {c : ZMod n}
    (hS : ∀ s ∈ S, s - c ∈ H) (hc2 : 2 * c ∉ H) (hc3 : 3 * c ∉ H)
    (hA : ∀ d, Meets A d ↔ d ∈ H ∨ d ∈ S ∨ -d ∈ S) {l : ℕ}
    (hl : ∀ d ∈ H, l ≤ (S.filter fun s => s - d ∈ S).card)
    (hcard : 2 * S.card < Nat.card H + 2 * l) (hinj : Function.Injective Y)
    (hY : ∀ x, (A.image (x - ·)).map e.toEmbedding = B.image (Y x - ·)) (x y : ZMod n) :
    Y y - Y x ∈ H ↔ y - x ∈ H := by
  have hc1 : c ∉ H := fun h => hc2 (by rw [two_mul]; exact add_mem h h)
  set T : Finset (ZMod n) := univ.filter (· ∈ H) with hT
  have cT : T.card = Nat.card H := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have mT : ∀ z, z ∈ T ↔ z ∈ H := fun z => by simp [hT]
  have few : ∀ d, (d ∈ S ∨ -d ∈ S) → around A d ≤ 2 * S.card := by
    intro d hd
    -- the common neighbours are in the two layers of the two chords
    have key : ∀ σ : ZMod n, (σ = 1 ∨ σ = -1) → σ * d ∈ S → around A d ≤ 2 * S.card := by
      intro σ hσ hd
      have σσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> ring
      have sub : (univ.filter fun z => Meets A z ∧ Meets A (z - d)) ⊆
          S.image (fun s => σ * s) ∪ S.image (fun s => d - σ * s) := by
        intro z hz
        obtain ⟨h₁, h₂⟩ := (mem_filter.mp hz).2
        rw [hA] at h₁ h₂
        have neg : ∀ t : ZMod n, (t ∈ S ∨ -t ∈ S) → (σ * t ∈ S ∨ -(σ * t) ∈ S) := by
          intro t ht
          rcases hσ with rfl | rfl
          · simpa using ht
          · simpa using ht.symm
        have sm : ∀ t ∈ H, σ * t ∈ H := by
          intro t ht
          rcases hσ with rfl | rfl
          · simpa using ht
          · simpa using ht
        have hd' := hS _ hd
        have h₁' : σ * z ∈ H ∨ σ * z ∈ S ∨ -(σ * z) ∈ S := h₁.imp (sm z) (neg z)
        have h₂' : σ * (z - d) ∈ H ∨ σ * (z - d) ∈ S ∨ -(σ * (z - d)) ∈ S :=
          h₂.imp (sm _) (neg _)
        rw [mem_union, mem_image, mem_image]
        rcases h₁' with h₁ | h₁ | h₁
        · rcases h₂' with h₂ | h₂ | h₂
          · refine absurd ?_ hc1
            convert sub_mem (sub_mem h₁ h₂) hd' using 1; ring
          · refine absurd ?_ hc2
            convert sub_mem (sub_mem h₁ (hS _ h₂)) hd' using 1; ring
          · exact .inr ⟨_, h₂, by linear_combination (d - z) * -σσ⟩
        · exact .inl ⟨_, h₁, by linear_combination z * σσ⟩
        · rcases h₂' with h₂ | h₂ | h₂
          · refine absurd ?_ hc2
            convert neg_mem (add_mem (add_mem h₂ hd') (hS _ h₁)) using 1; ring
          · refine absurd ?_ hc3
            convert neg_mem (add_mem (add_mem (hS _ h₂) hd') (hS _ h₁)) using 1; ring
          · refine absurd ?_ hc1
            convert sub_mem (sub_mem (hS _ h₂) hd') (hS _ h₁) using 1; ring
      calc around A d ≤ _ := card_le_card sub
        _ ≤ _ := card_union_le _ _
        _ ≤ S.card + S.card := add_le_add card_image_le card_image_le
        _ = 2 * S.card := (two_mul _).symm
    rcases hd with hd | hd
    · exact key 1 (.inl rfl) (by simpa using hd)
    · exact key (-1) (.inr rfl) (by simpa using hd)
  have many : ∀ d ∈ H, Nat.card H + 2 * l ≤ around A d := by
    intro d hd
    set U := S.filter fun s => s - d ∈ S with hU
    set V := (S.filter fun s => s - -d ∈ S).image (fun s => -s) with hV
    have cV : l ≤ V.card := by
      rw [hV, card_image_of_injective _ neg_injective]; exact hl _ (neg_mem hd)
    have mV : ∀ z ∈ V, -z ∈ S ∧ -(z - d) ∈ S := by
      intro z hz
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hz
      obtain ⟨h₁, h₂⟩ := mem_filter.mp hs
      refine ⟨by simpa using h₁, ?_⟩
      rwa [show -(-s - d) = s - -d by ring]
    have dUV : Disjoint U V := by
      refine disjoint_left.mpr fun z hz hz' => hc2 ?_
      convert neg_mem (add_mem (hS _ (mem_filter.mp hz).1) (hS _ (mV z hz').1)) using 1; ring
    have dT : Disjoint T (U ∪ V) := by
      refine disjoint_left.mpr fun z hz hz' => hc1 ?_
      rcases mem_union.mp hz' with h | h
      · convert sub_mem ((mT z).mp hz) (hS _ (mem_filter.mp h).1) using 1; ring
      · convert neg_mem (add_mem ((mT z).mp hz) (hS _ (mV z h).1)) using 1; ring
    calc Nat.card H + 2 * l ≤ T.card + (U.card + V.card) := by
          have h : l ≤ U.card := hl d hd
          omega
      _ = (T ∪ (U ∪ V)).card := by rw [card_union_of_disjoint dT, card_union_of_disjoint dUV]
      _ ≤ around A d := card_le_card fun z hz => by
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          rw [hA, hA]
          rcases mem_union.mp hz with h | h
          · exact ⟨.inl ((mT z).mp h), .inl (sub_mem ((mT z).mp h) hd)⟩
          · rcases mem_union.mp h with h | h
            · exact ⟨.inr (.inl (mem_filter.mp h).1), .inr (.inl (mem_filter.mp h).2)⟩
            · exact ⟨.inr (.inr (mV z h).1), .inr (.inr (mV z h).2)⟩
  refine sub_mem_iff_of_rename H (P := fun d => Meets A d ∧ 2 * S.card < around A d)
    (Q := fun d => Meets B d ∧ 2 * S.card < around B d)
    (fun x y => by rw [meets_rename hY, around_rename hinj hY]) (fun d => ?_) hinj x y
  refine ⟨fun ⟨h₁, h₂⟩ => ((hA d).mp h₁).resolve_right fun h => ?_,
    fun h => ⟨(hA d).mpr (.inl h), hcard.trans_le (many d h)⟩⟩
  have := few d h
  omega

end Meets

end OrbitCover
