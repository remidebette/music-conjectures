module

public import Cui.Triple.Projection

/-!
# Rectangular supports on an exact q-leaf

Only the p- and r-labels are used. If a line has a gap, rectangular
parity and exclusion of opposite occupied corners force it to have
all p parallel copies. Divisibility then excludes every such gap.
-/

@[expose] public section

namespace TriplePriority
open Finset ZMod

variable {N p a r α : ℕ} {F : Finset (ZMod N)}

def Supports (F : Finset (ZMod N)) (D r v k : ℕ) : Prop :=
  ∃ x ∈ F, x.val % D = v ∧ x.val % r = k

def RectCell (F : Finset (ZMod N)) (p a r w : ℕ) (i : Fin p) (k : Fin r) : Prop :=
  Supports F (p^a) r (w+i.val*p^(a-1)) k.val

noncomputable def rectBit (F : Finset (ZMod N)) (p a r w : ℕ) (i : Fin p) (k : Fin r) : ℕ := by
  classical
  exact if RectCell F p a r w i k then 1 else 0

def RectEven (F : Finset (ZMod N)) (p a r : ℕ) : Prop :=
  ∀ w < p^(a-1), ∀ i j : Fin p, i ≠ j → ∀ k l : Fin r, k ≠ l →
    Even (rectBit F p a r w i k + rectBit F p a r w i l +
      rectBit F p a r w j k + rectBit F p a r w j l)

def RectDiagonal (F : Finset (ZMod N)) (p a r : ℕ) : Prop :=
  ∃ w < p^(a-1), ∃ i j : Fin p, ∃ k l : Fin r,
    i ≠ j ∧ k ≠ l ∧ RectCell F p a r w i k ∧ RectCell F p a r w j l ∧
      ¬ RectCell F p a r w i l ∧ ¬ RectCell F p a r w j k

private theorem rectangle_row (he : RectEven F p a r) {w : ℕ} (hw : w < p^(a-1))
    {i : Fin p} {k l : Fin r} (hik : RectCell F p a r w i k)
    (hil : ¬ RectCell F p a r w i l) (j : Fin p) :
    (RectCell F p a r w j k ∧ ¬ RectCell F p a r w j l) ∨
    (¬ RectCell F p a r w j k ∧ RectCell F p a r w j l) := by
  by_cases hij : i = j
  · exact .inl (hij ▸ And.intro hik hil)
  have hkl : k ≠ l := fun h => hil (h ▸ hik)
  have h := Nat.even_iff.mp (he w hw i j hij k l hkl)
  by_cases hjk : RectCell F p a r w j k <;> by_cases hjl : RectCell F p a r w j l <;>
    simp [rectBit,hik,hil,hjk,hjl] at h ⊢

private theorem rectangle_col (he : RectEven F p a r) {w : ℕ} (hw : w < p^(a-1))
    {i j : Fin p} {k : Fin r} (hik : RectCell F p a r w i k)
    (hjk : ¬ RectCell F p a r w j k) (l : Fin r) :
    (RectCell F p a r w i l ∧ ¬ RectCell F p a r w j l) ∨
    (¬ RectCell F p a r w i l ∧ RectCell F p a r w j l) := by
  by_cases hkl : k = l
  · exact .inl (hkl ▸ And.intro hik hjk)
  have hij : i ≠ j := fun h => hjk (h ▸ hik)
  have h := Nat.even_iff.mp (he w hw i j hij k l hkl)
  by_cases hil : RectCell F p a r w i l <;> by_cases hjl : RectCell F p a r w j l <;>
    simp [rectBit,hik,hjk,hil,hjl] at h ⊢

private theorem rectangle_copy (he : RectEven F p a r) (hn : ¬ RectDiagonal F p a r)
    {w : ℕ} (hw : w < p^(a-1)) {i : Fin p} {k l : Fin r}
    (hik : RectCell F p a r w i k) (hil : ¬ RectCell F p a r w i l) (j : Fin p) :
    RectCell F p a r w j k ∧ ¬ RectCell F p a r w j l := by
  rcases rectangle_row he hw hik hil j with h | ⟨hjk,hjl⟩
  · exact h
  · exact (hn ⟨w,hw,i,j,k,l,fun h => hjk (h ▸ hik),fun h => hil (h ▸ hik),
      hik,hjl,hil,hjk⟩).elim

private theorem full_fibres_dvd {X I J : Type*} [DecidableEq I] [Fintype J]
    (S : Finset X) (f : X → I) (g : X → J)
    (hi : ∀ x ∈ S, ∀ y ∈ S, f x = f y → g x = g y → x = y)
    (hf : ∀ x ∈ S, ∀ j, ∃ y ∈ S, f y = f x ∧ g y = j) : Fintype.card J ∣ S.card := by
  rw [card_eq_sum_card_fiberwise (s := S) (t := S.image f) (f := f)
    (fun x hx => mem_image_of_mem _ hx)]
  apply dvd_sum
  intro i h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  let U := S.filter fun y => f y = f x
  have hb : Function.Bijective (fun y : U => g y.val) := by
    constructor
    · intro y z he
      obtain ⟨hy,hfy⟩ := mem_filter.mp y.property
      obtain ⟨hz,hfz⟩ := mem_filter.mp z.property
      exact Subtype.ext (hi y.val hy z.val hz (hfy.trans hfz.symm) he)
    · intro j
      obtain ⟨y,hy,hfy,hgy⟩ := hf x hx j
      exact ⟨⟨y,mem_filter.mpr ⟨hy,hfy⟩⟩,hgy⟩
  have he := Fintype.card_congr (Equiv.ofBijective _ hb)
  rw [Fintype.card_coe] at he
  exact he.symm.dvd

private theorem rect_label_iff (hp : 0 < p) (ha : 1 ≤ a) {w : ℕ} (hw : w < p^(a-1))
    (x : ZMod N) (i : Fin p) :
    x.val % p^a = w + i.val*p^(a-1) ↔
      x.val % p^(a-1) = w ∧ x.val / p^(a-1) % p = i.val := by
  have h := child_residue_iff hp hw x.val i
  rwa [Nat.sub_add_cancel ha] at h


theorem rect_lines (hp : p.Prime) (hr : r.Prime) (hpr : p < r)
    (ha : 1 ≤ a) (hα : α < p) (hc : F.card = r * α)
    (hinj : ∀ x ∈ F, ∀ y ∈ F, x.val % p^a = y.val % p^a →
      x.val % r = y.val % r → x = y)
    (he : RectEven F p a r) (hn : ¬RectDiagonal F p a r) :
    ∀ x ∈ F, ∀ k < r, Supports F (p^a) r (x.val % p^a) k := by
  classical
  let good (x : ZMod N) := ∀ k < r, Supports F (p^a) r (x.val % p^a) k
  let line (x : ZMod N) : Fin r := ⟨x.val % r,Nat.mod_lt _ hr.pos⟩
  let last (x : ZMod N) : Fin p := ⟨x.val / p^(a-1) % p,Nat.mod_lt _ hp.pos⟩
  let G := F.filter good
  let H := F.filter fun x => ¬good x
  have hg : r ∣ G.card := by
    rw [← Fintype.card_fin r]
    refine full_fibres_dvd G (fun x => x.val % p^a) line ?_ ?_
    · intro x hx y hy hx' heq
      exact hinj x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hx' (congrArg Fin.val heq)
    · intro x hx j
      obtain ⟨y,hy,hyp,hyr⟩ := (mem_filter.mp hx).2 j.val j.isLt
      have hgy : good y := by
        unfold good
        rw [hyp]
        exact (mem_filter.mp hx).2
      exact ⟨y,mem_filter.mpr ⟨hy,hgy⟩,hyp,Fin.ext hyr⟩
  have hs : G.card + H.card = F.card := card_filter_add_card_filter_not good
  have hh : r ∣ H.card := by
    have ht : r ∣ G.card + H.card := by rw [hs,hc]; exact dvd_mul_right _ _
    exact (Nat.dvd_add_iff_right hg).mpr ht
  have hm : p ∣ H.card := by
    rw [← Fintype.card_fin p]
    let tag (x : ZMod N) := (x.val % p^(a-1),x.val % r)
    refine full_fibres_dvd H tag last ?_ ?_
    · intro x hx y hy ht hl
      have h1 : x.val % p^(a-1) = y.val % p^(a-1) := congrArg Prod.fst ht
      have h2 : x.val % r = y.val % r := congrArg Prod.snd ht
      have hlt := Nat.mod_lt y.val (pow_pos hp.pos (a-1))
      have hx' := (rect_label_iff hp.pos ha hlt x (last y)).mpr
        ⟨h1,congrArg Fin.val hl⟩
      have hy' := (rect_label_iff hp.pos ha hlt y (last y)).mpr ⟨rfl,rfl⟩
      exact hinj _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1 (hx'.trans hy'.symm) h2
    · intro x hx j
      obtain ⟨hxF,hbad⟩ := mem_filter.mp hx
      unfold good at hbad
      push Not at hbad
      obtain ⟨l,hl,hmiss⟩ := hbad
      let w := x.val % p^(a-1)
      have hw : w < p^(a-1) := Nat.mod_lt _ (pow_pos hp.pos _)
      have hx' := (rect_label_iff hp.pos ha hw x (last x)).mpr ⟨rfl,rfl⟩
      have hik : RectCell F p a r w (last x) (line x) := ⟨x,hxF,hx',rfl⟩
      have hil : ¬RectCell F p a r w (last x) ⟨l,hl⟩ := by
        unfold RectCell
        rw [← hx']
        exact hmiss
      obtain ⟨⟨y,hy,hyp,hyr⟩,hny⟩ := rectangle_copy he hn hw hik hil j
      have hb : ¬good y := by
        intro gy
        have h := gy l hl
        rw [hyp] at h
        exact hny h
      obtain ⟨hyw,hyj⟩ := (rect_label_iff hp.pos ha hw y j).mp hyp
      exact ⟨y,mem_filter.mpr ⟨hy,hb⟩,Prod.ext hyw hyr,Fin.ext hyj⟩
  have hd := ((Nat.coprime_primes hp hr).mpr hpr.ne).mul_dvd_of_dvd_of_dvd hm hh
  have hlt : H.card < p*r := by
    have hle : H.card ≤ r*α := (Nat.le_add_left _ _).trans_eq (hs.trans hc)
    exact hle.trans_lt (by rw [mul_comm p r];exact Nat.mul_lt_mul_of_pos_left hα hr.pos)
  intro x hx
  change good x
  by_contra h
  have hpos : 0 < H.card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,h⟩⟩
  exact hlt.not_ge (Nat.le_of_dvd hpos hd)


private theorem rect_third {n : ℕ} (hn : 2 < n) (i j : Fin n) :
    ∃ l : Fin n, i ≠ l ∧ j ≠ l := by
  have hcard : 0 < ((univ.erase i).erase j).card := by
    have h := pred_card_le_card_erase (s := univ.erase i) (a := j)
    simp [card_erase_of_mem] at h
    omega
  obtain ⟨l,hl⟩ := card_pos.mp hcard
  obtain ⟨hlj,h'⟩ := mem_erase.mp hl
  exact ⟨l,Ne.symm (mem_erase.mp h').1,Ne.symm hlj⟩

private theorem rect_pair (hp : 0 < p) (ha : 1 ≤ a) {w : ℕ} (hw : w < p^(a-1))
    {i j : Fin p} {k l : Fin r} (hik : RectCell F p a r w i k)
    (hjl : RectCell F p a r w j l) :
    ∃ x ∈ F, ∃ y ∈ F, x.val % p^(a-1) = y.val % p^(a-1) ∧
      (x.val % p^a = y.val % p^a ↔ i = j) ∧ (x.val % r = y.val % r ↔ k = l) := by
  obtain ⟨x,hx,hxp,hxr⟩ := hik
  obtain ⟨y,hy,hyp,hyr⟩ := hjl
  have hm := ((rect_label_iff hp ha hw x i).mp hxp).1.trans
    ((rect_label_iff hp ha hw y j).mp hyp).1.symm
  refine ⟨x,hx,y,hy,hm,?_,?_⟩
  · rw [hxp,hyp]
    exact ⟨fun h => Fin.ext (Nat.eq_of_mul_eq_mul_right (pow_pos hp _)
      (Nat.add_left_cancel h)),fun h => by rw [h]⟩
  · rw [hxr,hyr]
    exact Fin.ext_iff.symm

/-- A complementary pair of occupied corners supplies actual points of
the leaf with each of the three required difference types. -/
theorem rect_witnesses (hp2 : 2 < p) (hr2 : 2 < r) (ha : 1 ≤ a)
    (he : RectEven F p a r) (hd : RectDiagonal F p a r) :
    (∃ x ∈ F, ∃ y ∈ F, x.val % p^(a-1) = y.val % p^(a-1) ∧
      x.val % p^a ≠ y.val % p^a ∧ x.val % r = y.val % r) ∧
    (∃ x ∈ F, ∃ y ∈ F, x.val % p^a = y.val % p^a ∧ x.val % r ≠ y.val % r) ∧
    (∃ x ∈ F, ∃ y ∈ F, x.val % p^(a-1) = y.val % p^(a-1) ∧
      x.val % p^a ≠ y.val % p^a ∧ x.val % r ≠ y.val % r) := by
  obtain ⟨w,hw,i,j,k,l,hij,hkl,hik,hjl,hil,hjk⟩ := hd
  have hp : 0 < p := by omega
  obtain ⟨m,him,hjm⟩ := rect_third hp2 i j
  obtain ⟨n,hkn,hln⟩ := rect_third hr2 k l
  refine ⟨?_,?_,?_⟩
  · rcases rectangle_row he hw hik hil m with h | h
    · obtain ⟨x,hx,y,hy,hm,hp',hr'⟩ := rect_pair hp ha hw hik h.1
      exact ⟨x,hx,y,hy,hm,hp'.not.mpr him,hr'.mpr rfl⟩
    · obtain ⟨x,hx,y,hy,hm,hp',hr'⟩ := rect_pair hp ha hw hjl h.2
      exact ⟨x,hx,y,hy,hm,hp'.not.mpr hjm,hr'.mpr rfl⟩
  · rcases rectangle_col he hw hik hjk n with h | h
    · obtain ⟨x,hx,y,hy,_,hp',hr'⟩ := rect_pair hp ha hw hik h.1
      exact ⟨x,hx,y,hy,hp'.mpr rfl,hr'.not.mpr hkn⟩
    · obtain ⟨x,hx,y,hy,_,hp',hr'⟩ := rect_pair hp ha hw hjl h.2
      exact ⟨x,hx,y,hy,hp'.mpr rfl,hr'.not.mpr hln⟩
  · obtain ⟨x,hx,y,hy,hm,hp',hr'⟩ := rect_pair hp ha hw hik hjl
    exact ⟨x,hx,y,hy,hm,hp'.not.mpr hij,hr'.not.mpr hkl⟩

end TriplePriority
