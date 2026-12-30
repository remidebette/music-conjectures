module

public import MusicConjectures.Paths.BackbiteNear
public import MusicConjectures.Paths.BackbiteShare

/-!
# Folding the forced stretches of a path

Let some stretches of a graph `G` be **forced**: we look only at the Hamiltonian paths that run
through each of them from end to end. Then each stretch may be replaced by a single edge. The small
graph `G'` has the other vertices, and an edge `p c d` for each stretch (`Fold`); `unfold` puts the
stretches back.

* `Fold.exists_unfold`: a Hamiltonian path of `G` through all the stretches is `unfold l'`, for a
  Hamiltonian path `l'` of `G'` that has all the edges `p`.
* `Fold.bite`: a backbite of `G'` that takes away no edge `p` is a backbite of `G`.
* `Fold.joints_unfold`: when the stretches are made of rails, folding keeps the number of joints.

So a statement about paths with long forced stretches, whatever their length, is a finite check on
the small graph (`BackbiteLayersRing`). The question is A. Kazazi's, *Connectivity of the
reconfiguration graph of Hamiltonian paths*, arXiv:2610.05068, p. 1; the proof is ours.
-/

@[expose] public section

namespace Backbite

open List SimpleGraph
open Backbite.Tree (Con)
open Backbite.Share (con_append con_middle)

variable {V W : Type*}

/-- `G'` is `G` with stretches replaced by single edges: `e` names the vertices left, `p c d` says
that a stretch goes from `c` to `d`, and `inner c` lists what is inside it, seen from `c`. -/
structure Fold (G D : SimpleGraph V) (G' D' : SimpleGraph W) (e : W → V) (p : W → W → Prop)
    (inner : W → List V) : Prop where
  inj {c d : W} : e c = e d → c = d
  le : D ≤ G
  adj {c d : W} : ¬p c d → (G.Adj (e c) (e d) ↔ G'.Adj c d)
  rail {c d : W} : ¬p c d → (D.Adj (e c) (e d) ↔ D'.Adj c d)
  symm {c d : W} : p c d → p d c
  unique {c d d' : W} : p c d → p c d' → d = d'
  adj' {c d : W} : p c d → G'.Adj c d
  rail' {c d : W} : p c d → D'.Adj c d
  far {c d : W} : p c d → ¬G.Adj (e c) (e d)
  ne_nil {c d : W} : p c d → inner c ≠ []
  back {c d : W} : p c d → inner d = (inner c).reverse
  chain {c d : W} : p c d → (e c :: inner c ++ [e d]).IsChain D.Adj
  nodup {c d : W} : p c d → (e c :: inner c ++ [e d]).Nodup
  away {c d x : W} : p c d → e x ∉ inner c
  disj {c d c' d' : W} {v : V} : p c d → p c' d' → v ∈ inner c → v ∈ inner c' → c = c' ∨ c = d'
  surj (v : V) : (∃ c, v = e c) ∨ ∃ c d, p c d ∧ v ∈ inner c

open Classical in
/-- What lies between two neighbours of the small graph. -/
noncomputable def between (p : W → W → Prop) (inner : W → List V) (c d : W) : List V :=
  if p c d then inner c else []

/-- The path with its stretches put back. -/
noncomputable def unfold (e : W → V) (p : W → W → Prop) (inner : W → List V) : List W → List V
  | [] => []
  | [c] => [e c]
  | c :: d :: l => e c :: (between p inner c d ++ unfold e p inner (d :: l))

/-- The path has all the edges `p`. -/
def Keeps (p : W → W → Prop) (l : List W) : Prop := ∀ c d, p c d → Con c d l

/-- The path runs through all the stretches. -/
def Through (e : W → V) (p : W → W → Prop) (inner : W → List V) (l : List V) : Prop :=
  ∀ c d, p c d → (e c :: inner c ++ [e d]).IsChain fun a b => Con a b l

/-- In a list without repeats, a stretch that begins at two neighbours goes on to its end. -/
theorem run_on {l : List V} (hn : l.Nodup) {A R as : List V} {a b : V} (h : l = A ++ a :: b :: R)
    (hs : (a :: b :: as).Nodup) (hc : (a :: b :: as).IsChain fun a b => Con a b l) :
    ∃ R', b :: R = b :: as ++ R' := by
  induction as generalizing A a b R with
  | nil => exact ⟨R, rfl⟩
  | cons c as ih =>
    rw [isChain_cons_cons, isChain_cons_cons] at hc
    have h' : l = (A ++ [a]) ++ b :: R := by simp [h]
    have h1 := con_middle (h' ▸ hn) (h' ▸ hc.2.1)
    have h2 : R.head? = some c := by
      refine h1.resolve_left fun h1 => ?_
      obtain rfl : a = c := by simpa using h1
      simp at hs
    obtain ⟨R, rfl⟩ : ∃ R', R = c :: R' := by
      cases R with
      | nil => simp at h2
      | cons d R => exact ⟨R, by simpa using h2⟩
    obtain ⟨R', h3⟩ := ih h' (nodup_cons.mp hs).2 (isChain_cons_cons.mpr hc.2)
    exact ⟨R', by rw [h3]; rfl⟩

namespace Fold

variable {G D : SimpleGraph V} {G' D' : SimpleGraph W} {e : W → V} {p : W → W → Prop}
  {inner : W → List V} (F : Fold G D G' D' e p inner)

section

variable (e p inner)

theorem head?_unfold (l : List W) : (unfold e p inner l).head? = l.head?.map e := by
  rcases l with _ | ⟨c, _ | ⟨d, l⟩⟩ <;> simp [unfold]

theorem unfold_cons {c d : W} {l : List W} (h : l.head? = some d) :
    unfold e p inner (c :: l) = e c :: (between p inner c d ++ unfold e p inner l) := by
  rcases l with _ | ⟨d', l⟩
  · simp at h
  · obtain rfl : d' = d := by simpa using h
    rfl

theorem unfold_append {l₁ l₂ : List W} {z y : W} (h1 : l₁.getLast? = some z)
    (h2 : l₂.head? = some y) : unfold e p inner (l₁ ++ l₂) =
      unfold e p inner l₁ ++ (between p inner z y ++ unfold e p inner l₂) := by
  induction l₁ with
  | nil => simp at h1
  | cons c l ih =>
    rcases l with _ | ⟨d, l⟩
    · obtain rfl : c = z := by simpa using h1
      simp [unfold_cons e p inner h2, unfold]
    · have := ih (by simpa using h1)
      simp only [cons_append, unfold] at this ⊢
      rw [this]; simp

theorem between_of_not {c d : W} (h : ¬p c d) : between p inner c d = [] := ite_eq_right h

theorem between_of {c d : W} (h : p c d) : between p inner c d = inner c := ite_eq_left h

/-- What a step of the small path becomes. -/
theorem exists_of_con {c d : W} {l : List W} (h : Con c d l) :
    ∃ A B, unfold e p inner l = A ++ (e c :: between p inner c d ++ [e d]) ++ B ∨
      unfold e p inner l = A ++ (e d :: between p inner d c ++ [e c]) ++ B := by
  have key : ∀ (c d : W) (s t : List W), ∃ A B, unfold e p inner (s ++ c :: d :: t) =
      A ++ (e c :: between p inner c d ++ [e d]) ++ B := by
    intro c d s t
    obtain ⟨B, hB⟩ : ∃ B, unfold e p inner (d :: t) = e d :: B := by
      cases t <;> exact ⟨_, rfl⟩
    rcases eq_or_ne s [] with rfl | hs
    · exact ⟨[], B, by simp [unfold, hB]⟩
    · refine ⟨unfold e p inner s ++ between p inner (s.getLast hs) c, B, ?_⟩
      rw [unfold_append e p inner (getLast?_eq_getLast_of_ne_nil hs) (y := c) rfl]
      simp [unfold, hB]
  obtain ⟨s, t, rfl | rfl⟩ := h
  · obtain ⟨A, B, h⟩ := key c d s t; exact ⟨A, B, .inl h⟩
  · obtain ⟨A, B, h⟩ := key d c s t; exact ⟨A, B, .inr h⟩

theorem mem_unfold {v : V} {l : List W} (h : v ∈ unfold e p inner l) :
    (∃ c ∈ l, v = e c) ∨ ∃ c d, Con c d l ∧ p c d ∧ v ∈ inner c := by
  induction l with
  | nil => simp [unfold] at h
  | cons c l ih =>
    rcases l with _ | ⟨d, l⟩
    · exact .inl ⟨c, by simp, by simpa [unfold] using h⟩
    · rcases mem_cons.mp h with rfl | h
      · exact .inl ⟨c, by simp, rfl⟩
      rcases mem_append.mp h with h | h
      · by_cases hp : p c d
        · exact .inr ⟨c, d, ⟨[], l, .inl rfl⟩, hp, by rwa [between_of p inner hp] at h⟩
        · simp [between_of_not p inner hp] at h
      · rcases ih h with ⟨x, hx, e⟩ | ⟨x, y, h1, h2⟩
        · exact .inl ⟨x, mem_cons_of_mem _ hx, e⟩
        · exact .inr ⟨x, y, Share.Con.append_left h1 [c], h2⟩

theorem map_sublist (l : List W) : l.map e <+ unfold e p inner l := by
  induction l with
  | nil => simp [unfold]
  | cons c l ih =>
    rcases l with _ | ⟨d, l⟩
    · simp [unfold]
    · exact (ih.trans (sublist_append_right _ _)).cons_cons _

end

include F

theorem between_symm (c d : W) : between p inner d c = (between p inner c d).reverse := by
  by_cases h : p c d
  · rw [between_of p inner h, between_of p inner (F.symm h), F.back h]
  · rw [between_of_not p inner h, between_of_not p inner fun h' => h (F.symm h')]; rfl

theorem unfold_reverse (l : List W) :
    unfold e p inner l.reverse = (unfold e p inner l).reverse := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rcases l with _ | ⟨d, l⟩
    · rfl
    · rw [reverse_cons, unfold_append e p inner (z := d) (y := c) (by simp) rfl, ih,
        F.between_symm c d]
      simp [unfold]

/-- Folding keeps the number of joints. -/
theorem joints_unfold (l : List W) : joints D (unfold e p inner l) = joints D' l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rcases l with _ | ⟨d, l⟩
    · rfl
    have hd : (unfold e p inner (d :: l)).head? = some (e d) := by rw [head?_unfold]; rfl
    by_cases hp : p c d
    · have h1 : joints D (e c :: inner c ++ [e d]) = 0 := joints_eq_zero.mpr (F.chain hp)
      obtain ⟨a, ha⟩ := exists_last (cons_ne_nil (e c) (inner c))
      rw [joints_append ha (b := e d) rfl] at h1
      rw [unfold, between_of p inner hp, ← cons_append, joints_append ha hd, ih]
      simp only [joints, off_eq_zero.mpr (F.rail' hp)]
      omega
    · rw [unfold, between_of_not p inner hp, nil_append, joints_cons hd, ih]
      have : off D (e c) (e d) = off D' c d := by
        by_cases h : D'.Adj c d
        · rw [off_eq_zero.mpr h, off_eq_zero.mpr ((F.rail hp).mpr h)]
        · rw [off_eq_one h, off_eq_one fun h' => h ((F.rail hp).mp h')]
      rw [this]; rfl

/-- **A backbite of the small graph** that takes away no edge `p` is a backbite of `G`. -/
theorem bite {x y z : W} {l₁ l₂ : List W} (hp : ¬p z y) (h1 : l₁.head? = some x)
    (h0 : l₁.getLast? = some z) (h2 : l₂.head? = some y) (h3 : G'.Adj x y)
    (hl : IsHamPath G' (l₁ ++ l₂)) (hk : Keeps p (l₁ ++ l₂)) :
    IsHamPath G' (l₁.reverse ++ l₂) ∧ Keeps p (l₁.reverse ++ l₂) ∧
      Linked G (unfold e p inner (l₁ ++ l₂)) (unfold e p inner (l₁.reverse ++ l₂)) := by
  refine ⟨(linked_front h1 h2 h3).isHamPath hl, fun c d hcd => ?_, ?_⟩
  · rcases con_append (hk c d hcd) with h | h | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Share.Con.append_right (Share.Con.reverse h) _
    · exact Share.Con.append_left h _
    · rw [h0] at h; rw [h2] at h'
      obtain rfl := Option.some.inj h
      obtain rfl := Option.some.inj h'
      exact (hp hcd).elim
    · rw [h0] at h; rw [h2] at h'
      obtain rfl := Option.some.inj h
      obtain rfl := Option.some.inj h'
      exact (hp (F.symm hcd)).elim
  · have hxy : ¬p x y := by
      intro hxy
      rcases l₁ with _ | ⟨x', l₁⟩
      · simp at h1
      obtain rfl : x' = x := by simpa using h1
      have h4 := (con_middle (l₁ := []) hl.1 (hk _ _ hxy)).resolve_left (by simp)
      rcases l₁ with _ | ⟨w, l₁⟩
      · obtain rfl : x' = z := by simpa using h0
        exact hp hxy
      · obtain rfl : w = y := by simpa using h4
        exact (nodup_append.mp hl.1).2.2 w (by simp) w (mem_of_mem_head? h2) rfl
    rw [unfold_append e p inner h0 h2, between_of_not p inner hp,
      unfold_append e p inner (z := x) (by rwa [getLast?_reverse]) h2, between_of_not p inner hxy,
      F.unfold_reverse, nil_append]
    exact linked_front (by rw [head?_unfold, h1]; rfl) (by rw [head?_unfold, h2]; rfl)
      ((F.adj hxy).mpr h3)

/-- Inside a path through the stretches, a vertex of a stretch has its two neighbours there. -/
theorem beside {l : List V} (ht : Through e p inner l) {c d : W} (hp : p c d) {v : V}
    (hv : v ∈ inner c) : ∃ X Y a b, inner c = X ++ v :: Y ∧ (e c :: X).getLast? = some a ∧
      (Y ++ [e d]).head? = some b ∧ a ≠ b ∧ Con v a l ∧ Con v b l := by
  obtain ⟨X, Y, h⟩ := append_of_mem hv
  obtain ⟨a, ha⟩ := exists_last (cons_ne_nil (e c) X)
  obtain ⟨b, hb⟩ := exists_head (l := Y ++ [e d]) (by simp)
  have e1 : e c :: inner c ++ [e d] = (e c :: X) ++ v :: (Y ++ [e d]) := by simp [h]
  have h1 := ht c d hp
  have h2 := F.nodup hp
  rw [e1] at h1 h2
  rw [isChain_append] at h1
  refine ⟨X, Y, a, b, h, ha, hb, ?_, Share.Con.symm (h1.2.2 a ha v rfl), ?_⟩
  · rintro rfl
    exact (nodup_append.mp h2).2.2 a (mem_of_getLast? ha) a
      (mem_cons_of_mem _ (mem_of_mem_head? hb)) rfl
  · obtain ⟨Y', hY⟩ : ∃ Y', Y ++ [e d] = b :: Y' := by
      cases h3 : Y ++ [e d] with
      | nil => simp at h3
      | cons b' Y' => rw [h3] at hb; exact ⟨Y', by rw [show b' = b by simpa using hb]⟩
    rw [hY] at h1
    exact (isChain_cons_cons.mp h1.2.1).1

/-- The part of the path from a vertex of the small graph on. -/
theorem exists_unfold_from {l : List V} (hl : IsHamPath G l) (ht : Through e p inner l) (n : ℕ) :
    ∀ (A S : List V) (c : W), S.length ≤ n → l = A ++ e c :: S →
      ∃ l', e c :: S = unfold e p inner l' ∧ l'.head? = some c ∧ l'.IsChain G'.Adj := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A S c hn h
    rcases S with _ | ⟨w, R⟩
    · exact ⟨[c], rfl, rfl, isChain_singleton _⟩
    have hadj : G.Adj (e c) w := by
      have := hl.2.2
      rw [h, isChain_append] at this
      exact (isChain_cons_cons.mp this.2.1).1
    have hnd : (A ++ e c :: w :: R).Nodup := h ▸ hl.1
    rcases F.surj w with ⟨d, rfl⟩ | ⟨c', d', hp, hw⟩
    · have hp : ¬p c d := fun hp => F.far hp hadj
      obtain ⟨l', h1, h2, h3⟩ := ih R.length (by simp at hn; omega) (A ++ [e c]) R d le_rfl
        (by simp [h])
      refine ⟨c :: l', ?_, rfl, ?_⟩
      · rw [unfold_cons e p inner h2, between_of_not p inner hp, h1]; rfl
      · rcases l' with _ | ⟨d', l'⟩
        · simp at h2
        · obtain rfl : d' = d := by simpa using h2
          exact isChain_cons_cons.mpr ⟨(F.adj hp).mp hadj, h3⟩
    · -- `w` is inside a stretch: it begins at `c`
      obtain ⟨d, hp, R', hR⟩ : ∃ d, p c d ∧ ∃ R', w :: R = inner c ++ e d :: R' := by
        have start : ∀ {c d : W}, p c d → ∀ {Y}, inner c = w :: Y → l = A ++ e c :: w :: R →
            ∃ R', w :: R = inner c ++ e d :: R' := by
          intro c d hp Y hY h
          have e1 : e c :: inner c ++ [e d] = e c :: w :: (Y ++ [e d]) := by simp [hY]
          obtain ⟨R', h1⟩ := run_on hl.1 h (e1 ▸ F.nodup hp) (e1 ▸ ht c d hp)
          exact ⟨R', by rw [h1, hY]; simp⟩
        obtain ⟨X, Y, a, b, h1, h2, h3, h4, h5, h6⟩ := F.beside ht hp hw
        have e2 : l = (A ++ [e c]) ++ w :: R := by simp [h]
        have h7 := con_middle (e2 ▸ hl.1) (e2 ▸ h5)
        have h8 := con_middle (e2 ▸ hl.1) (e2 ▸ h6)
        have case1 : a = e c → ∃ d, p c d ∧ ∃ R', w :: R = inner c ++ e d :: R' := by
          rintro rfl
          rcases eq_nil_or_concat X with rfl | ⟨X', x, rfl⟩
          · obtain rfl : c' = c := F.inj (by simpa using h2)
            exact ⟨d', hp, start hp (Y := Y) (by simpa using h1) h⟩
          · have h9 : x = e c := by
              rw [concat_eq_append, ← cons_append, getLast?_append] at h2; simpa using h2
            exact (F.away hp (x := c) (by rw [h1, ← h9]; simp)).elim
        have case2 : b = e c → ∃ d, p c d ∧ ∃ R', w :: R = inner c ++ e d :: R' := by
          rintro rfl
          rcases Y with _ | ⟨y, Y⟩
          · obtain rfl : d' = c := F.inj (by simpa using h3)
            exact ⟨c', F.symm hp, start (F.symm hp) (Y := X.reverse)
              (by rw [F.back hp, h1]; simp) h⟩
          · have h9 : y = e c := by simpa using h3
            exact (F.away hp (x := c) (by rw [h1, ← h9]; simp)).elim
        rcases h7 with h7 | h7
        · exact case1 (by simpa using h7.symm)
        · refine case2 ?_
          rcases h8 with h8 | h8
          · simpa using h8.symm
          · exact (h4 (Option.some.inj (h7.symm.trans h8))).elim
      have hlen : R'.length < R.length + 1 := by
        have := congrArg length hR
        simp at this; omega
      obtain ⟨l', h1, h2, h3⟩ := ih R'.length (by simp at hn; omega) (A ++ e c :: inner c) R' d
        le_rfl (by rw [h, hR]; simp)
      refine ⟨c :: l', ?_, rfl, ?_⟩
      · rw [unfold_cons e p inner h2, between_of p inner hp, ← h1, hR]
      · rcases l' with _ | ⟨d', l'⟩
        · simp at h2
        · obtain rfl : d' = d := by simpa using h2
          exact isChain_cons_cons.mpr ⟨F.adj' hp, h3⟩

/-- **A Hamiltonian path through all the stretches comes from the small graph.** -/
theorem exists_unfold {l : List V} (hl : IsHamPath G l) (ht : Through e p inner l) (h0 : l ≠ []) :
    ∃ l', l = unfold e p inner l' ∧ IsHamPath G' l' ∧ Keeps p l' := by
  obtain ⟨v, R, rfl⟩ := exists_cons_of_ne_nil h0
  obtain ⟨c, rfl⟩ : ∃ c, v = e c := by
    refine (F.surj v).resolve_right ?_
    rintro ⟨c, d, hp, hv⟩
    obtain ⟨X, Y, a, b, -, -, -, h4, h5, h6⟩ := F.beside ht hp hv
    have h7 := (con_middle (l₁ := []) hl.1 h5).resolve_left (by simp)
    have h8 := (con_middle (l₁ := []) hl.1 h6).resolve_left (by simp)
    exact h4 (Option.some.inj (h7.symm.trans h8))
  obtain ⟨l', h1, -, h3⟩ := F.exists_unfold_from hl ht _ [] R c le_rfl rfl
  have hn := hl.1
  have hm := hl.2.1
  rw [h1] at hn hm
  refine ⟨l', h1, ⟨?_, fun x => ?_, h3⟩, fun x y hp => ?_⟩
  · exact Nodup.of_map _ (hn.sublist (map_sublist e p inner l'))
  · rcases mem_unfold e p inner (hm (e x)) with ⟨y, hy, h⟩ | ⟨y, z, -, hp, h⟩
    · exact F.inj h ▸ hy
    · exact (F.away hp h).elim
  · obtain ⟨v, hv⟩ := exists_mem_of_ne_nil _ (F.ne_nil hp)
    rcases mem_unfold e p inner (hm v) with ⟨z, -, rfl⟩ | ⟨x', y', h4, hp', h5⟩
    · exact (F.away hp hv).elim
    · rcases F.disj hp hp' hv h5 with rfl | rfl
      · exact F.unique hp hp' ▸ h4
      · exact F.unique hp (F.symm hp') ▸ Share.Con.symm h4

/-- A step of the small path that is not an edge `p` is a step of the path. -/
theorem con_unfold {c d : W} {l : List W} (h : Con c d l) (hp : ¬p c d) :
    Con (e c) (e d) (unfold e p inner l) := by
  obtain ⟨A, B, h | h⟩ := exists_of_con e p inner h
  · rw [between_of_not p inner hp] at h
    exact ⟨A, B, .inl (by simp [h])⟩
  · rw [between_of_not p inner fun h' => hp (F.symm h')] at h
    exact ⟨A, B, .inr (by simp [h])⟩

/-- The path with its stretches put back runs through all of them. -/
theorem through_unfold {l : List W} (h : Keeps p l) : Through e p inner (unfold e p inner l) := by
  have key : ∀ {A S B : List V}, S.IsChain fun a b => Con a b (A ++ S ++ B) := by
    intro A S B
    induction S generalizing A with
    | nil => exact isChain_nil
    | cons a S ih =>
      rcases S with _ | ⟨b, S⟩
      · exact isChain_singleton _
      · refine isChain_cons_cons.mpr ⟨⟨A, S ++ B, .inl (by simp)⟩, ?_⟩
        have := ih (A := A ++ [a])
        simpa using this
  intro c d hp
  obtain ⟨A, B, h1 | h1⟩ := exists_of_con e p inner (h c d hp)
  · rw [between_of p inner hp] at h1
    rw [h1]; exact key
  · rw [between_of p inner (F.symm hp), F.back hp] at h1
    have h2 : (e d :: (inner c).reverse ++ [e c]) = (e c :: inner c ++ [e d]).reverse := by simp
    rw [h1, h2]
    have := key (A := A) (S := (e c :: inner c ++ [e d]).reverse) (B := B)
    rw [isChain_reverse] at this
    exact this.imp fun _ _ => Share.Con.symm

end Fold

end Backbite
