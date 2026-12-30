module

public import Init.Data.RArray
public import MusicConjectures.Paths.BackbiteLayers
public import MusicConjectures.Paths.BackbiteThirdsRules

/-!
# Notes in layers: what closes a case

A ring of `m` layers of `k` notes (`Layered`): the notes of a layer form a ring, each note is joined
to the note of its line in the next layer, and going once round the ring leads `t` lines further. A
**gap** is the place between two neighbouring layers; it is **full** in a row when all its `k` rails
are in the row. A **block** (`Block`) is a stretch of `b` full gaps, and it is **near** an end of
the row when this end is in its last layer or in the next one (`Near`).

Two books of cases (`BackbiteLayers`) treat the rows, for every `m ≥ 9`:

* **The start** (`Begun`): from any row, backbites lead to one with fewer rungs, or whose ends are a
  rail apart, or with a full gap near its first note.
* **The sweep** (`Grown`): from a row with a block near its first note, backbites make the block
  longer, or lead to a row with fewer rungs, the same block still near its first note. This needs
  four layers free above the block.

The question is A. Kazazi's, *Connectivity of the reconfiguration graph of Hamiltonian paths*,
arXiv:2610.05068, p. 1; the proof is ours.
-/

@[expose] public section

namespace Backbite.Layers

open List SimpleGraph
open Backbite.Tree (Row Fits Con con con_spec force force_eq forceRow forceRow_eq)
open Backbite.Share (emb emb_spec con_append)
open Backbite.Thirds (dec every every_spec)

variable {V : Type*} {G D : SimpleGraph V}

/-! ### The ring of layers -/

/-- `f i l` is the note of the line `l` in the layer `i`, on a ring of `m` layers of `k` notes. -/
structure Layered (k m : ℕ) (t : ℤ) (G D : SimpleGraph V) (f : ℤ → ℤ → V) : Prop where
  adj {i l : ℤ} {w : V} : G.Adj (f i l) w ↔
    w = f (i + 1) l ∨ w = f (i - 1) l ∨ w = f i (l + 1) ∨ w = f i (l - 1)
  rail {i l : ℤ} {w : V} : D.Adj (f i l) w ↔ w = f (i + 1) l ∨ w = f (i - 1) l
  eq {i j l l' : ℤ} : |i - j| < m → (f i l = f j l' ↔ i = j ∧ (k : ℤ) ∣ l - l')
  turn (i l : ℤ) : f (i + m) l = f i (l + t)
  surj (v : V) : ∃ i l, v = f i l

namespace Layered

variable {k m : ℕ} {t : ℤ} {f : ℤ → ℤ → V}

/-- The ring seen from another note. -/
theorem shift (h : Layered k m t G D f) (i₀ l₀ : ℤ) :
    Layered k m t G D fun i l => f (i₀ + i) (l₀ + l) := by
  refine ⟨fun {i l w} => ?_, fun {i l w} => ?_, fun {i j l l'} hij => ?_, fun i l => ?_,
    fun v => ?_⟩
  · rw [h.adj]; ring_nf
  · rw [h.rail]; ring_nf
  · rw [h.eq (by simpa using hij)]; simp
  · rw [← add_assoc, h.turn, add_assoc]
  · obtain ⟨i, l, rfl⟩ := h.surj v
    exact ⟨i - i₀, l - l₀, by ring_nf⟩

/-- The ring seen upside down. -/
theorem flip (h : Layered k m t G D f) : Layered k m (-t) G D fun i l => f (-i) l := by
  refine ⟨fun {i l w} => ?_, fun {i l w} => ?_, fun {i j l l'} hij => ?_, fun i l => ?_,
    fun v => ?_⟩
  · rw [h.adj]; ring_nf; tauto
  · rw [h.rail]; ring_nf; tauto
  · rw [h.eq (by rwa [neg_sub_neg, abs_sub_comm])]; simp
  · have := h.turn (-(i + m)) (l + -t)
    simp only [neg_add_cancel_right, neg_add] at this ⊢
    exact this.symm
  · obtain ⟨i, l, rfl⟩ := h.surj v
    exact ⟨-i, l, by simp⟩

/-- The ring with its lines in the other order. -/
theorem mirror (h : Layered k m t G D f) : Layered k m (-t) G D fun i l => f i (-l) := by
  refine ⟨fun {i l w} => ?_, fun {i l w} => ?_, fun {i j l l'} hij => ?_, fun i l => ?_,
    fun v => ?_⟩
  · rw [h.adj]; ring_nf; tauto
  · rw [h.rail]
  · rw [h.eq hij, ← dvd_neg]; ring_nf
  · rw [h.turn]; ring_nf
  · obtain ⟨i, l, rfl⟩ := h.surj v
    exact ⟨i, -l, by simp⟩

theorem line (h : Layered k m t G D f) (hm : 0 < m) (i : ℤ) {l l' : ℤ} (e : (k : ℤ) ∣ l - l') :
    f i l = f i l' := (h.eq (by simpa using hm)).mpr ⟨rfl, e⟩

/-- The rails are steps of the graph. -/
theorem le (h : Layered k m t G D f) : D ≤ G := by
  intro v w hvw
  obtain ⟨i, l, rfl⟩ := h.surj v
  rcases h.rail.mp hvw with e | e
  · exact h.adj.mpr (.inl e)
  · exact h.adj.mpr (.inr (.inl e))

end Layered

/-- The `b` gaps below the layer `0` are full in the row. -/
def Block (b : ℕ) (f : ℤ → ℤ → V) (l : List V) : Prop :=
  ∀ j z : ℤ, -b ≤ j → j < 0 → Con (f j z) (f (j + 1) z) l

/-- The same ring, seen from another note, upside down (`a = -1`) or with its lines in the other
order (`b = -1`). -/
def View (f f' : ℤ → ℤ → V) : Prop :=
  ∃ i₀ l₀ a b : ℤ, (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧ ∀ i l, f' i l = f (i₀ + a * i) (l₀ + b * l)

theorem View.shift (f : ℤ → ℤ → V) (i₀ l₀ : ℤ) : View f fun i l => f (i₀ + i) (l₀ + l) :=
  ⟨i₀, l₀, 1, 1, .inl rfl, .inl rfl, by simp⟩

theorem View.refl (f : ℤ → ℤ → V) : View f f := ⟨0, 0, 1, 1, .inl rfl, .inl rfl, by simp⟩

theorem View.trans {f g h : ℤ → ℤ → V} (h1 : View f g) (h2 : View g h) : View f h := by
  obtain ⟨i, l, a, b, ha, hb, h1⟩ := h1
  obtain ⟨i', l', a', b', ha', hb', h2⟩ := h2
  refine ⟨i + a * i', l + b * l', a * a', b * b', ?_, ?_, fun x y => ?_⟩
  · rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl <;> simp
  · rcases hb with rfl | rfl <;> rcases hb' with rfl | rfl <;> simp
  · rw [h2, h1]; ring_nf

theorem View.layered {k m : ℕ} {t : ℤ} {f f' : ℤ → ℤ → V} (h : View f f')
    (hf : Layered k m t G D f) : ∃ t', (t' = t ∨ t' = -t) ∧ Layered k m t' G D f' := by
  obtain ⟨i, l, a, b, ha, hb, h⟩ := h
  obtain rfl : f' = fun x y => f (i + a * x) (l + b * y) := by funext x y; exact h x y
  have h0 := hf.shift i l
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact ⟨t, .inl rfl, by simpa using h0⟩
  · exact ⟨-t, .inr rfl, by simpa using h0.mirror⟩
  · exact ⟨-t, .inr rfl, by simpa using h0.flip⟩
  · exact ⟨t, .inl rfl, by simpa using h0.flip.mirror⟩

/-- The row has a block of `b` full gaps, and its first note is in the last layer of the block or in
the next one. -/
def Near (b : ℕ) (f : ℤ → ℤ → V) (l : List V) : Prop :=
  ∃ f', View f f' ∧ Block b f' l ∧ ∃ u z : ℤ, (u = 0 ∨ u = 1) ∧ l.head? = some (f' u z)

theorem Near.of_view {b : ℕ} {f f' : ℤ → ℤ → V} {l : List V} (hv : View f f') (h : Near b f' l) :
    Near b f l := by
  obtain ⟨g, h1, h2⟩ := h
  exact ⟨g, hv.trans h1, h2⟩

/-! ### A stretch of layers -/

/-- The note numbered `a`; the layer `4` of the numbers is the layer `0`. -/
def nt (k : ℕ) (f : ℤ → ℤ → V) (a : ℕ) : V := f ((a / k : ℕ) - 4) (a % k : ℕ)

/-- The layers from `p` to `q`, as numbers. -/
abbrev band (k p q : ℕ) : Net := strip k (k * p) (k * q + (k - 1))

theorem in_band {k p q a : ℕ} (hk : 0 < k) : In (band k p q) a ↔ p ≤ a / k ∧ a / k ≤ q := by
  change k * p ≤ a ∧ a ≤ k * q + (k - 1) ↔ _
  rw [Nat.le_div_iff_mul_le hk, ← Nat.lt_succ_iff (n := q), Nat.div_lt_iff_lt_mul hk, mul_comm p,
    Nat.succ_mul, mul_comm q]
  omega

theorem mk_div {k : ℕ} {q r : ℕ} (hr : r < k) : (k * q + r) / k = q := by
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero]

theorem mk_mod {k : ℕ} {q r : ℕ} (hr : r < k) : (k * q + r) % k = r := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

theorem eq_of_div_mod {k a b : ℕ} (h1 : a / k = b / k) (h2 : a % k = b % k) : a = b := by
  rw [← Nat.div_add_mod a k, ← Nat.div_add_mod b k, h1, h2]

section

variable {k m : ℕ} {t : ℤ} {f : ℤ → ℤ → V} (h : Layered k m t G D f)
include h

/-- A note with a number, between two layers. -/
theorem nt_eq_iff {b : ℕ} {i z : ℤ} (hij : |((b / k : ℕ) : ℤ) - 4 - i| < m) :
    nt k f b = f i z ↔ ((b / k : ℕ) : ℤ) - 4 = i ∧ (k : ℤ) ∣ (b % k : ℕ) - z := h.eq hij

omit h in
theorem nt_up (hk : 0 < k) (a : ℕ) :
    nt k f (a + k) = f (((a / k : ℕ) : ℤ) - 4 + 1) (a % k : ℕ) := by
  unfold nt
  rw [Nat.add_div_right _ hk, Nat.add_mod_right]
  push_cast; ring_nf

omit h in
theorem nt_dn {a : ℕ} (hk : 0 < k) (ha : 1 ≤ a / k) :
    nt k f (a - k) = f (((a / k : ℕ) : ℤ) - 4 - 1) (a % k : ℕ) := by
  have h1 : k ≤ a := by
    by_contra hc
    rw [Nat.div_eq_of_lt (by omega)] at ha; omega
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' h1
  rw [Nat.add_sub_cancel, Nat.add_div_right _ hk, Nat.add_mod_right]
  unfold nt
  push_cast; ring_nf

theorem nt_rt (hk : 0 < k) (hm : 0 < m) (P : Net) (hP : P.k = k) (a : ℕ) :
    nt k f (rt P a) = f (((a / k : ℕ) : ℤ) - 4) ((a % k : ℕ) + 1) := by
  subst hP
  have hr : (a % P.k + 1) % P.k < P.k := Nat.mod_lt _ hk
  change f (((P.k * (a / P.k) + (a % P.k + 1) % P.k) / P.k : ℕ) - 4)
    ((P.k * (a / P.k) + (a % P.k + 1) % P.k) % P.k : ℕ) = _
  rw [mk_div hr, mk_mod hr]
  refine h.line hm _ ?_
  have := Nat.modEq_iff_dvd.mp (Nat.mod_modEq (a % P.k + 1) P.k)
  rw [← dvd_neg]
  push_cast at this ⊢
  simpa using this

theorem nt_lf (hk : 0 < k) (hm : 0 < m) (P : Net) (hP : P.k = k) (a : ℕ) :
    nt k f (lf P a) = f (((a / k : ℕ) : ℤ) - 4) ((a % k : ℕ) - 1) := by
  subst hP
  have hr : (a % P.k + (P.k - 1)) % P.k < P.k := Nat.mod_lt _ hk
  change f (((P.k * (a / P.k) + (a % P.k + (P.k - 1)) % P.k) / P.k : ℕ) - 4)
    ((P.k * (a / P.k) + (a % P.k + (P.k - 1)) % P.k) % P.k : ℕ) = _
  rw [mk_div hr, mk_mod hr]
  refine h.line hm _ ?_
  have := Nat.modEq_iff_dvd.mp (Nat.mod_modEq (a % P.k + (P.k - 1)) P.k)
  rw [← dvd_neg]
  push_cast [Nat.cast_sub (show 1 ≤ P.k from hk)] at this ⊢
  have := dvd_sub this (dvd_refl (P.k : ℤ))
  convert this using 1
  ring

/-- **The numbers name the notes rightly**, on a stretch of layers shorter than the ring. -/
theorem names (hk : 2 ≤ k) {p q : ℕ} (hp : 1 ≤ p) (hq : q + 1 < p + m) :
    Names (band k p q) G D (nt k f) := by
  have hk0 : 0 < k := by omega
  have hm : 0 < m ∨ q < p := by omega
  have near : ∀ {a b : ℕ} {e : ℤ}, In (band k p q) a → In (band k p q) b → |e| ≤ 1 →
      |((b / k : ℕ) : ℤ) - 4 - (((a / k : ℕ) : ℤ) - 4 + e)| < m := by
    intro a b e ha hb he
    rw [in_band hk0] at ha hb
    rw [abs_le] at he
    rw [abs_lt]; omega
  have uniq : ∀ {a b c : ℕ}, (k : ℤ) ∣ ((b % k : ℕ) : ℤ) - (c : ℕ) → c < k → b % k = c := by
    intro a b c hd hc
    have h1 : c ≡ b % k [MOD k] := Nat.modEq_iff_dvd.mpr hd
    have h2 := h1.symm
    unfold Nat.ModEq at h2
    rwa [Nat.mod_mod, Nat.mod_eq_of_lt hc] at h2
  have hup : ∀ {a b : ℕ}, In (band k p q) a → In (band k p q) b →
      (b = a + k ↔ nt k f b = f (((a / k : ℕ) : ℤ) - 4 + 1) (a % k : ℕ)) := by
    intro a b ha hb
    refine ⟨fun e => e ▸ nt_up hk0 a, fun e => ?_⟩
    obtain ⟨h1, h2⟩ := (h.eq (near ha hb (by simp))).mp e
    refine eq_of_div_mod (k := k) ?_ ?_
    · rw [Nat.add_div_right _ hk0]; omega
    · rw [Nat.add_mod_right]; exact uniq (a := a) h2 (Nat.mod_lt _ hk0)
  have hdn : ∀ {a b : ℕ}, In (band k p q) a → In (band k p q) b →
      (b = a - k ↔ nt k f b = f (((a / k : ℕ) : ℤ) - 4 - 1) (a % k : ℕ)) := by
    intro a b ha hb
    have h1 : 1 ≤ a / k := hp.trans ((in_band hk0).mp ha).1
    refine ⟨fun e => e ▸ nt_dn hk0 h1, fun e => ?_⟩
    have hak : k ≤ a := by
      by_contra hc
      rw [Nat.div_eq_of_lt (by omega)] at h1; omega
    obtain ⟨h2, h3⟩ := (h.eq (near (e := -1) ha hb (by simp))).mp e
    have := (hup hb ha).mpr (by
      unfold nt
      rw [← sub_add_cancel (((a / k : ℕ) : ℤ) - 4) 1, sub_eq_add_neg _ (1 : ℤ), ← h2,
        uniq (a := a) h3 (Nat.mod_lt _ hk0)])
    omega
  have side : ∀ {a b c : ℕ} {z : ℤ}, In (band k p q) a → In (band k p q) b → c / k = a / k →
      nt k f c = f (((a / k : ℕ) : ℤ) - 4) z →
      (b = c ↔ nt k f b = f (((a / k : ℕ) : ℤ) - 4) z) := by
    intro a b c z ha hb hc e
    refine ⟨fun e' => e' ▸ e, fun e' => ?_⟩
    have h0 := near (e := 0) ha hb (by simp)
    rw [add_zero] at h0
    have h4 : nt k f b = f (((c / k : ℕ) : ℤ) - 4) (c % k : ℕ) := e'.trans e.symm
    rw [hc] at h4
    obtain ⟨h1, h2⟩ := (h.eq h0).mp h4
    exact eq_of_div_mod (k := k) (by omega) (uniq (a := a) h2 (Nat.mod_lt _ hk0))
  have pos : ∀ {a : ℕ}, In (band k p q) a → 0 < m := by
    intro a ha
    have := (in_band hk0).mp ha
    omega
  refine ⟨fun {a w} ha hw => ?_, fun {a b} ha hb => ?_, fun {a b} ha hb => ?_,
    fun {a b} ha hb e => ?_⟩
  · have h1 : 1 ≤ a / k := hp.trans ((in_band hk0).mp ha).1
    rcases h.adj.mp hw with rfl | rfl | rfl | rfl
    · exact .inl (nt_up hk0 a).symm
    · exact .inr (.inl (nt_dn hk0 h1).symm)
    · exact .inr (.inr (.inl (nt_rt h hk0 (pos ha) (band k p q) rfl a).symm))
    · exact .inr (.inr (.inr (nt_lf h hk0 (pos ha) (band k p q) rfl a).symm))
  · have e : isNbr (band k p q) a b = true ↔
        ((b = a + k ∨ b = a - k) ∨ (b = rt (band k p q) a ∨ b = lf (band k p q) a)) := by
      simp [isNbr, isRail, strip]
    have e1 := side (c := rt (band k p q) a) ha hb (mk_div (Nat.mod_lt _ hk0))
      (nt_rt h hk0 (pos ha) (band k p q) rfl a)
    have e2 := side (c := lf (band k p q) a) ha hb (mk_div (Nat.mod_lt _ hk0))
      (nt_lf h hk0 (pos ha) (band k p q) rfl a)
    rw [e, hup ha hb, hdn ha hb, e1, e2, or_assoc]
    exact h.adj.symm
  · have e : isRail (band k p q) a b = true ↔ (b = a + k ∨ b = a - k) := by
      simp [isRail, strip]
    rw [e, hup ha hb, hdn ha hb]
    exact h.rail.symm
  · exact (side hb ha rfl rfl).mpr e

end

/-! ### Seen from another note -/

/-- The note numbered `a`, when the ring is seen from the note `x`: upside down for `s ≥ 2`, the
lines in the other order for `s` odd. -/
def seen (k s x a : ℕ) : ℕ :=
  Nat.add (Nat.mul k (bif Nat.blt s 2 then Nat.sub (Nat.add (Nat.div x k) (Nat.div a k)) 4
      else Nat.sub (Nat.add (Nat.div x k) 4) (Nat.div a k)))
    (bif Nat.beq (Nat.mod s 2) 0 then Nat.mod (Nat.add (Nat.mod x k) (Nat.mod a k)) k
      else Nat.mod (Nat.add (Nat.mod x k) (Nat.sub k (Nat.mod a k))) k)

theorem seen_eq (k s x a : ℕ) : seen k s x a =
    k * (bif Nat.blt s 2 then x / k + a / k - 4 else x / k + 4 - a / k) +
      (bif Nat.beq (Nat.mod s 2) 0 then (x % k + a % k) % k else (x % k + (k - a % k)) % k) := rfl

/-- The ring seen from the note `x`. -/
def look (k s x : ℕ) (f : ℤ → ℤ → V) (i l : ℤ) : V :=
  f (((x / k : ℕ) : ℤ) - 4 + (bif Nat.blt s 2 then i else -i))
    ((x % k : ℕ) + (bif Nat.beq (Nat.mod s 2) 0 then l else -l))

section

variable {k m : ℕ} {t : ℤ} {f : ℤ → ℤ → V}

theorem look_view (k s x : ℕ) (f : ℤ → ℤ → V) : View f (look k s x f) := by
  refine ⟨((x / k : ℕ) : ℤ) - 4, (x % k : ℕ), bif Nat.blt s 2 then 1 else -1,
    bif Nat.beq (Nat.mod s 2) 0 then 1 else -1, ?_, ?_, fun i l => ?_⟩
  · cases Nat.blt s 2 <;> simp
  · cases Nat.beq (Nat.mod s 2) 0 <;> simp
  · unfold look
    cases Nat.blt s 2 <;> cases Nat.beq (Nat.mod s 2) 0 <;> simp

theorem nt_look (h : Layered k m t G D f) (hk : 0 < k) (hm : 0 < m) {s x a : ℕ}
    (hs : 1 ≤ seen k s x a / k) : nt k (look k s x f) a = nt k f (seen k s x a) := by
  have hr : ∀ c, c % k < k := fun c => Nat.mod_lt _ hk
  rw [seen_eq] at hs ⊢
  unfold nt look
  revert hs
  cases Nat.blt s 2 <;> cases Nat.beq (Nat.mod s 2) 0 <;> intro hs <;>
    simp only [Bool.cond_true, Bool.cond_false] at hs ⊢ <;>
    rw [mk_div (hr _)] at hs ⊢ <;> rw [mk_mod (hr _)]
  all_goals
    first
    | rw [show ((x / k : ℕ) : ℤ) - 4 + -(((a / k : ℕ) : ℤ) - 4) =
        ((x / k + 4 - a / k : ℕ) : ℤ) - 4 by omega]
    | rw [show ((x / k : ℕ) : ℤ) - 4 + (((a / k : ℕ) : ℤ) - 4) =
        ((x / k + a / k - 4 : ℕ) : ℤ) - 4 by omega]
    refine h.line hm _ ?_
  · have := Nat.modEq_iff_dvd.mp (Nat.mod_modEq (x % k + (k - a % k)) k)
    push_cast [Nat.cast_sub (hr a).le] at this ⊢
    have := dvd_sub this (dvd_refl (k : ℤ))
    convert this using 1
    ring
  · have := Nat.modEq_iff_dvd.mp (Nat.mod_modEq (x % k + a % k) k)
    push_cast at this ⊢
    exact this
  · have := Nat.modEq_iff_dvd.mp (Nat.mod_modEq (x % k + (k - a % k)) k)
    push_cast [Nat.cast_sub (hr a).le] at this ⊢
    have := dvd_sub this (dvd_refl (k : ℤ))
    convert this using 1
    ring
  · have := Nat.modEq_iff_dvd.mp (Nat.mod_modEq (x % k + a % k) k)
    push_cast at this ⊢
    exact this

end

/-! ### The start -/

/-- All `k` rails between the layers `c` and `c + 1` of the numbers, seen from `x`. -/
noncomputable def fullSeen (k s x c : ℕ) (r : Row) : Bool :=
  every (fun v => con (seen k s x v) (seen k s x (Nat.add v k)) r) k (Nat.mul k c)

/-- All `k` rails between the layers `c` and `c + 1` of the numbers. -/
noncomputable def full (k c : ℕ) (r : Row) : Bool :=
  every (fun v => con v (Nat.add v k) r) k (Nat.mul k c)

/-- `dead`, for the notes `w` and `w'` of `w + 100 * w'`. -/
noncomputable def deadAt (P : Net) (k : ℕ) (r : Row) : Bool :=
  dead P (Nat.mod k 100) (Nat.div k 100) r

/-- The rules of the start, for the case `i` of the book `B`. The reasons: `0`, fewer rungs; `1`,
the ends are a rail apart; `10 + 4 u + s`, a full gap, the first note `u` layers above it, seen
upwards or downwards (`s`); `100 + 4 j + s`, the case `j`, treated before. -/
noncomputable def start (k p q : ℕ) (B : Lean.RArray ℕ) (i : ℕ) : Kit where
  cut _ _ := true
  stop n r a b := match r with
    | some x :: _ => Bool.rec
      (Bool.rec
        (Nat.ble a b && (Nat.blt (Nat.div (Nat.sub n 100) 4) i &&
          emb (seen k (Nat.mod n 4) x) r false (dec (B.get (Nat.div (Nat.sub n 100) 4)))))
        (Bool.rec
          (force (Nat.mod (Nat.sub n 10) 4) fun s => force (Nat.div (Nat.sub n 10) 4) fun u =>
            force (seen k s x (Nat.mul k (Nat.sub 4 u))) fun y =>
              Nat.ble u 1 && (Nat.beq (seen k s y (Nat.mul k (Nat.add 4 u))) x &&
                fullSeen k s y 3 r))
          (Nat.ble a b && (match Tree.rev r [] with
            | some y :: _ => isRail (band k p q) x y
            | _ => false))
          (Nat.beq n 1))
        (Nat.blt n 100))
      (Nat.blt a b) (Nat.beq n 0)
    | _ => false
  bad n r := deadAt (band k p q) n r

/-- What the start gives: backbites lead to a row with fewer rungs, or with a full gap near its
first note. -/
def Begun (G D : SimpleGraph V) (f : ℤ → ℤ → V) (l : List V) : Prop :=
  0 < joints D l → ∃ l', Linked G l l' ∧ (joints D l' < joints D l ∨ Near 1 f l')

/-- All notes of the row are between the layers `p` and `q`. -/
noncomputable def insideB (P : Net) (r : Row) : Bool :=
  List.rec true (fun x _ ih => Option.rec ih (fun a => inn P a && ih) x) r

theorem insideB_spec {P : Net} {r : Row} (h : insideB P r = true) : Inside P r := by
  induction r with
  | nil => simp [Inside]
  | cons x r ih =>
    rcases x with _ | a
    · intro b hb
      exact ih h b (by simpa using hb)
    · obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
      intro b hb
      rcases mem_cons.mp hb with e | hb
      · exact Option.some.inj e ▸ inn_iff.mp h1
      · exact ih h2 b hb

/-- The case `i` of a book passes. -/
noncomputable def passes (P : Net) (K : ℕ → Kit) (B : Lean.RArray ℕ) (i : ℕ) (ops : List ℕ) :
    Bool :=
  forceRow (dec (B.get i)) fun r => insideB P r && run P (K i) ops [r]

/-- Every backbite is allowed. -/
theorem rows_linked (P : Net) (g : ℕ → V) :
    Rows P (fun _ _ => true) G g (IsHamPath G) (Linked G) where
  ham h := h
  refl _ := .refl
  trans := Linked.trans
  reverse h := ⟨h.reverse, .reverse _⟩
  bite _ _ _ _ h1 _ h2 h3 h4 :=
    have h5 := linked_front h1 h2 h3
    ⟨h5.isHamPath h4, h5⟩

/-- What a case of the start says, for the partial row `r`. -/
def Started (k m : ℕ) (r : Row) (G D : SimpleGraph V) : Prop :=
  ∀ t f l, Layered k m t G D f → IsHamPath G l → Fits (nt k f) r l → Begun G D f l

/-- A case of the start that passes is right, when the ones before it are. -/
theorem started_step {k m p q : ℕ} (hk : 2 ≤ k) (hp : 1 ≤ p) (hq : q + 1 < p + m) (hpq : p ≤ q)
    {B : Lean.RArray ℕ} {i : ℕ} {ops : List ℕ}
    (hrun : passes (band k p q) (start k p q B) B i ops = true)
    (ih : ∀ j < i, Started k m (dec (B.get j)) G D) : Started k m (dec (B.get i)) G D := by
  intro t f l h hl hf
  have hk0 : 0 < k := by omega
  have hm : 0 < m := by omega
  simp only [passes, forceRow_eq] at hrun
  obtain ⟨hr, hrun⟩ := (Bool.and_eq_true _ _).mp hrun
  have w := names h hk hp hq
  have lay : ∀ {s x a : ℕ}, In (band k p q) (seen k s x a) →
      nt k (look k s x f) a = nt k f (seen k s x a) := fun ha =>
    nt_look h hk0 hm (hp.trans ((in_band hk0).mp ha).1)
  refine run_spec w (rows_linked _ _) (fun n r a b l' hs hr hf hl' hL hj => ?_)
    (fun n r hb hr hf => dead_spec w hb hr hl hf) hl hrun
    (by simpa using insideB_spec hr) mem_cons_self hf
  dsimp only [start] at hs
  split at hs
  · next x r =>
    have hx : In (band k p q) x := hr x (by simp)
    cases hk1 : Nat.beq n 0 <;> rw [hk1] at hs
    swap
    · exact fun _ => ⟨l', hL, .inl (by have := Nat.blt_eq.mp hs; omega)⟩
    cases hk2 : Nat.blt n 100 <;> rw [hk2] at hs <;> dsimp only at hs
    · -- an earlier case
      simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hs
      obtain ⟨h4, h5, h6⟩ := hs
      obtain ⟨t', -, h7⟩ := (look_view k (Nat.mod n 4) x f).layered h
      have h8 := ih _ h5 _ _ l' h7 hl'
        (emb_spec (free := false) h6 (fun a _ ha => lay (hr _ ha)) hf)
      intro h0
      by_cases h9 : joints D l' < joints D l
      · exact ⟨l', hL, .inl h9⟩
      · obtain ⟨m, h10, h11⟩ := h8 (by omega)
        exact ⟨m, hL.trans h10, h11.imp (fun h => by omega) (.of_view (look_view _ _ _ _))⟩
    cases hk3 : Nat.beq n 1 <;> rw [hk3] at hs <;> dsimp only at hs
    · -- a full gap
      simp only [force_eq, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hs
      obtain ⟨h4, h5, h6⟩ := hs
      generalize Nat.mod (Nat.sub n 10) 4 = s at h5 h6
      generalize Nat.div (Nat.sub n 10) 4 = u at h4 h5 h6
      generalize seen k s x (Nat.mul k (Nat.sub 4 u)) = y at h5 h6
      obtain ⟨t', -, h7⟩ := (look_view k s y f).layered h
      refine fun _ => ⟨l', hL, .inr ⟨_, look_view k s y f, fun j z h8 h9 => ?_, u, 0, by omega, ?_⟩⟩
      · obtain rfl : j = -1 := by push_cast at h8; omega
        have hz : ((z % k).toNat : ℤ) = z % k := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
        have hz' : (z % k).toNat < k := by
          have := Int.emod_lt_of_pos z (show (0 : ℤ) < k by omega)
          omega
        have h10 := every_spec h6 (i := k * 3 + (z % k).toNat) (Nat.le_add_right _ _)
          (by change _ < k * 3 + k; omega)
        obtain ⟨h11, h12, h13⟩ := con_spec h10 hf
        rw [← lay (hr _ h11), ← lay (hr _ h12)] at h13
        change Con (nt k _ _) (nt k _ (k * 3 + (z % k).toNat + k)) l' at h13
        rw [nt_up hk0] at h13
        unfold nt at h13
        rw [mk_div hz', mk_mod hz', hz] at h13
        have e : ∀ i, look k s y f i (z % k) = look k s y f i z := fun i =>
          h7.line hm i ⟨-(z / k), by have := Int.emod_add_mul_ediv z k; linarith⟩
        rw [e, e] at h13
        exact h13
      · rw [hf.head? rfl]
        have e1 := lay (s := s) (x := y) (a := k * (4 + u)) (h5.symm ▸ hx)
        rw [show seen k s y (k * (4 + u)) = x from h5] at e1
        rw [← e1]
        unfold nt
        rw [Nat.mul_div_cancel_left _ hk0, Nat.mul_mod_right]
        push_cast; ring_nf
    · -- the ends are a rail apart
      obtain ⟨h4, h5⟩ := (Bool.and_eq_true _ _).mp hs
      have h4 := Nat.ble_eq.mp h4
      split at h5
      · next y r' e =>
        rw [Tree.rev_eq, append_nil] at e
        have hy : some y ∈ some x :: r := by rw [← mem_reverse, e]; simp
        have hD := (w.rail hx (hr y hy)).mp h5
        have h6 := Tree.lower_of_ends hl' (hf.head? rfl)
          (by rw [← head?_reverse]; exact hf.reverse.head? (by rw [e]; rfl)) (h.le hD) hD
        intro h0
        by_cases h9 : joints D l' < joints D l
        · exact ⟨l', hL, .inl h9⟩
        · obtain ⟨m, h10, h11⟩ := h6 (by omega)
          exact ⟨m, hL.trans h10, .inl (by omega)⟩
      · simp at h5
  · simp at hs

/-- **The book of the start**: when every case passes, every case is right. -/
theorem started {k m p q : ℕ} (hk : 2 ≤ k) (hp : 1 ≤ p) (hq : q + 1 < p + m) (hpq : p ≤ q)
    {B : Lean.RArray ℕ} {N : ℕ}
    (hB : ∀ i < N, ∃ ops, passes (band k p q) (start k p q B) B i ops = true) :
    ∀ i < N, Started k m (dec (B.get i)) G D := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    obtain ⟨ops, hops⟩ := hB i hi
    exact started_step hk hp hq hpq hops fun j hj => ih j hj (hj.trans hi)

/-! ### The sweep -/

/-- A backbite of the sweep takes away a step between the layers `3` and `8` of the numbers. -/
def low (k z y : ℕ) : Bool :=
  (Nat.ble (Nat.mul k 3) z && Nat.ble (Nat.mul k 3) y) &&
    (Nat.blt z (Nat.mul k 9) && Nat.blt y (Nat.mul k 9))

/-- The first note is in the layer `c` or the next one. -/
def headIn (k c : ℕ) : Row → Bool
  | some x :: _ => Nat.ble c (Nat.div x k) && Nat.ble (Nat.div x k) (Nat.succ c)
  | _ => false

/-- The rail of the gap below the layer `c`, at the note `v`, is not in the row. -/
noncomputable def missAt (P : Net) (c v : ℕ) (r : Row) : Bool :=
  Bool.rec (Nat.beq (Nat.div v P.k) (Nat.pred c) && miss P v (Nat.add v P.k) r)
    (miss P v (Nat.sub v P.k) r) (Nat.beq (Nat.div v P.k) c)

/-- `deadAt`, or `missAt` for a reason from `10000` on. -/
noncomputable def cannot (P : Net) (c n : ℕ) (r : Row) : Bool :=
  Bool.rec (deadAt P n r) (missAt P c (Nat.sub n 10000) r) (Nat.ble 10000 n)

theorem cannot_spec {P : Net} {c n : ℕ} {r : Row} (h : cannot P c n r = true) :
    deadAt P n r = true ∨ ∃ v, missAt P c v r = true := by
  unfold cannot at h
  revert h
  generalize Nat.sub n 10000 = v
  cases Nat.ble 10000 n
  · exact .inl
  · exact fun h => .inr ⟨v, h⟩

/-- The rules of the sweep, for the case `i` of the book `B`. The reasons: `0`, fewer rungs, and the
first note still near the block; `u < 100`, `u` more gaps are full, the first note near;
`100 + j`, the case `j`, treated before. -/
noncomputable def sweep (k p q : ℕ) (B : Lean.RArray ℕ) (i : ℕ) : Kit where
  cut z y := low k z y
  stop n r a b := full k 3 r && Bool.rec
    (Bool.rec
      (Nat.ble a b && (Nat.blt (Nat.sub n 100) i &&
        emb (fun a => a) r false (dec (B.get (Nat.sub n 100)))))
      (Nat.ble n 4 && (every (fun c => full k c r) n 4 && headIn k (Nat.add 4 n) r))
      (Nat.blt n 100))
    (Nat.blt a b && headIn k 4 r) (Nat.beq n 0)
  bad n r := cannot (band k p q) 4 n r

/-- What the sweep gives: backbites lead to a longer block, or to fewer rungs with the same block,
and the first note is near. -/
def Grown (m b : ℕ) (G D : SimpleGraph V) (f : ℤ → ℤ → V) (l : List V) : Prop :=
  ∃ l', Linked G l l' ∧ ((joints D l' < joints D l ∧ Near b f l') ∨
    ∃ b', b < b' ∧ b' < m ∧ Near b' f l')

/-- What a case of the sweep says, for the partial row `r`. -/
def Swept (k m b : ℕ) (r : Row) (G D : SimpleGraph V) : Prop :=
  ∀ t f l, Layered k m t G D f → IsHamPath G l → Block b f l → Fits (nt k f) r l →
    Grown m b G D f l

section

variable {k m : ℕ} {t : ℤ} {f : ℤ → ℤ → V} (h : Layered k m t G D f)
include h

/-- A full gap of the partial row is a full gap of the row. -/
theorem full_spec (hk : 0 < k) (hm : 0 < m) {c : ℕ} {r : Row} (hr : full k c r = true)
    {l : List V} (hf : Fits (nt k f) r l) (z : ℤ) :
    Con (f ((c : ℤ) - 4) z) (f ((c : ℤ) - 4 + 1) z) l := by
  have hz : ((z % k).toNat : ℤ) = z % k := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hz' : (z % k).toNat < k := by
    have := Int.emod_lt_of_pos z (show (0 : ℤ) < k by omega)
    omega
  have h10 := every_spec hr (i := k * c + (z % k).toNat) (Nat.le_add_right _ _)
    (by change _ < k * c + k; omega)
  have h13 := (con_spec h10 hf).2.2
  change Con (nt k _ _) (nt k _ (k * c + (z % k).toNat + k)) l at h13
  rw [nt_up hk] at h13
  unfold nt at h13
  rw [mk_div hz', mk_mod hz', hz] at h13
  have e : ∀ i, f i (z % k) = f i z := fun i =>
    h.line hm i ⟨-(z / k), by have := Int.emod_add_mul_ediv z k; linarith⟩
  rw [e, e] at h13
  exact h13

/-- The rows of the sweep: the backbites keep the gaps of the block below the first one. -/
theorem rows_sweep (hk : 0 < k) {p q b : ℕ} (hb : b + 5 ≤ m) :
    Rows (band k p q) (low k) G (nt k f) (IsHamPath G) fun l l' => Linked G l l' ∧
      ∀ j z : ℤ, -b ≤ j → j < -1 → Con (f j z) (f (j + 1) z) l → Con (f j z) (f (j + 1) z) l' where
  ham h := h
  refl _ := ⟨.refl, fun _ _ _ _ h => h⟩
  trans h1 h2 := ⟨h1.1.trans h2.1, fun j z hj hj' h => h2.2 j z hj hj' (h1.2 j z hj hj' h)⟩
  reverse h := ⟨h.reverse, .reverse _, fun _ _ _ _ h => Share.Con.reverse h⟩
  bite {x y z l₁ l₂} _ _ _ hc h1 h0 h2 h3 h4 := by
    have h5 := linked_front h1 h2 h3
    refine ⟨h5.isHamPath h4, h5, fun j z' hj hj' hu => ?_⟩
    simp only [low, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.mul_eq] at hc
    -- a rail of the block has no note between the layers `3` and `8`
    have no : ∀ {c : ℕ}, k * 3 ≤ c → c < k * 9 → nt k f c ≠ f j z' := by
      intro c hc1 hc2 e
      have h6 : 3 ≤ c / k := (Nat.le_div_iff_mul_le hk).mpr (by rw [mul_comm]; exact hc1)
      have h7 : c / k < 9 := (Nat.div_lt_iff_lt_mul hk).mpr (by rw [mul_comm]; exact hc2)
      have := ((h.eq (by rw [abs_lt]; omega)).mp e).1
      omega
    rcases con_append hu with hu | hu | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Share.Con.append_right (Share.Con.reverse hu) _
    · exact Share.Con.append_left hu _
    · rw [h0] at e1
      exact (no hc.1.1 hc.2.1 (Option.some.inj e1)).elim
    · rw [h2] at e2
      exact (no hc.1.2 hc.2.2 (Option.some.inj e2)).elim

omit h in
theorem headIn_spec {c : ℕ} {r : Row} (hr : headIn k c r = true) {l : List V}
    (hf : Fits (nt k f) r l) :
    ∃ u z : ℤ, (u = 0 ∨ u = 1) ∧ l.head? = some (f ((c : ℤ) - 4 + u) z) := by
  unfold headIn at hr
  split at hr
  · next x r =>
    simp only [Bool.and_eq_true, Nat.ble_eq] at hr
    obtain ⟨h1, h2⟩ := hr
    have h1 : c ≤ x / k := h1
    have h2 : x / k ≤ c + 1 := h2
    refine ⟨(x / k : ℕ) - c, (x % k : ℕ), by omega, ?_⟩
    rw [hf.head? rfl, nt]
    congr 2; ring
  · simp at hr

end

/-- A case of the sweep that passes is right, when the ones before it are. -/
theorem swept_step {k m p q b : ℕ} (hk : 2 ≤ k) (hp : 1 ≤ p) (hq : q + 1 < p + m) (hb1 : 1 ≤ b)
    (hb : b + 5 ≤ m) {B : Lean.RArray ℕ} {i : ℕ} {ops : List ℕ}
    (hrun : passes (band k p q) (sweep k p q B) B i ops = true)
    (ih : ∀ j < i, Swept k m b (dec (B.get j)) G D) : Swept k m b (dec (B.get i)) G D := by
  intro t f l h hl hbl hf
  have hk0 : 0 < k := by omega
  have hm : 0 < m := by omega
  simp only [passes, forceRow_eq] at hrun
  obtain ⟨hr, hrun⟩ := (Bool.and_eq_true _ _).mp hrun
  have w := names h hk hp hq
  refine run_spec w (rows_sweep h hk0 hb) (fun n r a c l' hs hr hf hl' hL hj => ?_)
    (fun n r hbd hr hf => ?_) hl hrun (by simpa using insideB_spec hr) mem_cons_self hf
  · obtain ⟨hL, hdeep⟩ := hL
    dsimp only [sweep] at hs
    obtain ⟨h3, hs⟩ := (Bool.and_eq_true _ _).mp hs
    have hbl' : Block b f l' := by
      intro j z h4 h5
      by_cases h6 : j < -1
      · exact hdeep j z h4 h6 (hbl j z h4 h5)
      · obtain rfl : j = -1 := by omega
        exact full_spec h hk0 hm h3 hf z
    cases hk1 : Nat.beq n 0 <;> rw [hk1] at hs <;> dsimp only at hs
    swap
    · obtain ⟨h4, h5⟩ := (Bool.and_eq_true _ _).mp hs
      have := Nat.blt_eq.mp h4
      obtain ⟨u, z, h6, h7⟩ := headIn_spec h5 hf
      exact ⟨l', hL, .inl ⟨by omega, f, .refl f, hbl', u, z, h6, by simpa using h7⟩⟩
    cases hk2 : Nat.blt n 100 <;> rw [hk2] at hs <;> dsimp only at hs
    · simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hs
      obtain ⟨h4, h5, h6⟩ := hs
      obtain ⟨m', h7, h8⟩ := ih _ h5 _ _ l' h hl' hbl'
        (emb_spec (free := false) h6 (fun _ _ _ => rfl) hf)
      exact ⟨m', hL.trans h7, h8.imp (fun h => ⟨by omega, h.2⟩) id⟩
    · simp only [Bool.and_eq_true, Nat.ble_eq] at hs
      obtain ⟨h4, h5, h6⟩ := hs
      have hn : n ≠ 0 := Nat.ne_of_beq_eq_false hk1
      obtain ⟨u, z, h7, h8⟩ := headIn_spec h6 hf
      refine ⟨l', hL, .inr ⟨b + n, by omega, by omega, _, .shift f n 0, fun j z h9 h10 => ?_,
        u, z, h7, ?_⟩⟩
      · simp only [zero_add]
        rw [← add_assoc]
        by_cases h11 : (n : ℤ) + j < 0
        · exact hbl' _ _ (by push_cast at h9; omega) h11
        · have h12 := every_spec h5 (i := ((n : ℤ) + j + 4).toNat) (by omega) (by omega)
          have h13 := full_spec h hk0 hm h12 hf z
          rwa [show ((((n : ℤ) + j + 4).toNat : ℕ) : ℤ) - 4 = n + j by omega] at h13
      · rw [h8, zero_add]
        congr 2
        change ((4 + n : ℕ) : ℤ) - 4 + u = _
        push_cast; ring
  · rcases cannot_spec hbd with hbd | ⟨v, hbd⟩
    · exact dead_spec w hbd hr hl hf
    unfold missAt at hbd
    change (Bool.rec (Nat.beq (v / k) 3 && miss _ v (v + k) r) (miss _ v (v - k) r)
      (Nat.beq (v / k) 4) : Bool) = true at hbd
    cases h5 : Nat.beq (v / k) 4 <;> rw [h5] at hbd <;> dsimp only at hbd
    · obtain ⟨h6, h7⟩ := (Bool.and_eq_true _ _).mp hbd
      have h6 := Nat.eq_of_beq_eq_true h6
      refine miss_spec w h7 hr hl.1 hf ?_
      rw [nt_up hk0]
      exact hbl _ _ (by omega) (by omega)
    · have h5 := Nat.eq_of_beq_eq_true h5
      refine miss_spec w hbd hr hl.1 hf (Share.Con.symm ?_)
      rw [nt_dn hk0 (by omega)]
      have := hbl (((v / k : ℕ) : ℤ) - 4 - 1) (v % k : ℕ) (by omega) (by omega)
      rwa [sub_add_cancel] at this

/-- **The book of the sweep**: when every case passes, every case is right. -/
theorem swept {k m p q b : ℕ} (hk : 2 ≤ k) (hp : 1 ≤ p) (hq : q + 1 < p + m) (hb1 : 1 ≤ b)
    (hb : b + 5 ≤ m) {B : Lean.RArray ℕ} {N : ℕ}
    (hB : ∀ i < N, ∃ ops, passes (band k p q) (sweep k p q B) B i ops = true) :
    ∀ i < N, Swept k m b (dec (B.get i)) G D := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    obtain ⟨ops, hops⟩ := hB i hi
    exact swept_step hk hp hq hb1 hb hops fun j hj => ih j hj (hj.trans hi)

end Backbite.Layers
