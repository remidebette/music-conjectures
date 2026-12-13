module

public import PaperLib.Combinatorics.Words.Christoffel
public import PaperLib.Combinatorics.Words.Lyndon
public import KnownResults.Combinatorics.MaximallyEven.Uniqueness

/-!
# The steps of a maximally even scale form a Christoffel word

A scale of `d` notes on a note clock of `c` notes, taken as evenly as possible, has the notes
`⌊c i / d⌋` (the J-function with mode index `0`, `MaximallyEven.jFun c d 0` in
`KnownResults/Combinatorics/MaximallyEven/Defs.lean`, after Clough and Douthett, Def. 1.8, p. 100,
https://doi.org/10.2307/843811). Its steps are `c / d` or `c / d + 1` steps of the note clock. Write `r` for
the remainder `c % d`: step `i` is the large one exactly when `⌊r (i + 1) / d⌋ > ⌊r i / d⌋`, which is
letter `i` of the lower Christoffel word with `d - r` small letters and `r` large ones
(`steps_eq_lowerChristoffel`).

**Musical reading.** Seven notes out of twelve: `12 = 1 · 7 + 5`, the steps are `1` (a half
step) or `2` (a whole step), and the word is `lowerChristoffel 2 5`: H W W H W W W, the Locrian
order (the scale read up from its note `0`) (`diatonic_steps`). Five out of twelve gives the
pentatonic scale, `lowerChristoffel 3 2`.

**Sources.** That the step pattern of a maximally even set is a Christoffel (lower mechanical)
word is in E. Amiot, *David Lewin and maximally even sets*, J. Math. Music 1 (2007),
arXiv:math/0604210 (see also the Tau Ceti roadmap
https://github.com/TauCetiProject/TauCetiRoadmap/pull/3456, its 2.1 and 2.2). For coprime sizes it
is also in M. Domínguez, D. Clampitt, T. Noll, *WF scales, ME sets, and Christoffel words*, in
Mathematics and Computation in Music (MCM 2007), CCIS 37 (2009) 477–488,
https://doi.org/10.1007/978-3-642-04579-0_48: Prop. 2 pp. 480–481 (a scale is non-degenerate
well-formed exactly when its step pattern is a Christoffel word), with the modes as the
rotations of that word, Def. 6 and the diatonic table p. 483, and Prop. 5 p. 483 (for coprime
sizes, the maximally even sets correspond to the modes); a coprime maximally even set is
generated, so well-formed, by Clough and Douthett, Thm 3.1 (A), pp. 148–149. Our statements hold
for every `c` and `d`. For the words themselves, J. Berstel, A. Lauve, C. Reutenauer, F. Saliola, *Combinatorics on
Words: Christoffel Words and Repetitions in Words*, CRM Monograph Series 27, AMS 2008, Ch. 1. The
definition of `List.lowerChristoffel` is PaperLib's
(`PaperLib/Combinatorics/Words/Christoffel.lean`, AI-written, agent-reviewed only; its statement was
read: letter `i` is `true` when `⌊(i + 1) b / (a + b)⌋ > ⌊i b / (a + b)⌋`).

The proof is ours: `c = (c / d) d + r` splits each note into `(c / d) i` and `⌊r i / d⌋`, and
the second part rises by `0` or `1` at each step because `r < d`.

**Every mode**. Read from any of its notes, any maximally even scale (any
mode index, any transposition, any starting note) has for its steps a rotation of the same
word (`modeSteps_isRotated_lowerChristoffel`), and every rotation of the word is the step pattern
of the scale read from one of its notes (`rotate_lowerChristoffel_eq_modeSteps`). On twelve notes
and seven, the seven rotations of H W W H W W W are the seven church modes (`ionian_steps`,
`aeolian_steps`). The proof is ours and short: a maximally even scale is the J-function of mode
index `0` read from another note and transposed (`MaximallyEven.IsMaximallyEven.exists_transpose`,
in `KnownResults`), a transposition keeps the steps, and since the steps come back after `d`
notes, starting `s` notes later rotates the list by `s mod d`. PaperLib's characterisation of
the rotations of a Christoffel word as the balanced circular words is private there
(`PaperLib/Dynamics/Interval/ChristoffelPartition.lean`, `word_eq_rotate_lowerChristoffel_of_balanced`),
so it is not used.

**Corollaries from PaperLib**. When `c` and `d > 1` are coprime, the `d`
modes of the scale are pairwise different step patterns (`modeSteps_jFun_zero_inj`,
`nodup_modeSteps_jFun_zero`; on twelve and seven, `diatonic_modes_nodup`), from
`List.lowerChristoffel_primitive` (`PaperLib/Combinatorics/Words/Christoffel.lean`); the mode
read from note `0` is lexicographically the least (`modeSteps_jFun_zero_lex_lt`: Locrian among
the church modes), from `List.isLyndon_lowerChristoffel` (`PaperLib/Combinatorics/Words/Lyndon.lean`);
and every mode of every maximally even scale has `c % d` large steps (`count_modeSteps_large`),
from `List.countTrue_lowerChristoffel`. These PaperLib statements were read for this use
(AI-written, agent-reviewed only); `scripts/CheckAxioms.lean` passes.
-/

@[expose] public section

namespace ChristoffelScales

/-- Dividing `(q d + r) n` by `d` splits off `q n`. -/
theorem mul_div_split (q r d n : ℕ) (hd : 0 < d) : (q * d + r) * n / d = q * n + n * r / d := by
  have e : (q * d + r) * n = n * r + d * (q * n) := by ring
  rw [e, Nat.add_mul_div_left _ _ hd, Nat.add_comm]

/-- With `r < d`, `⌊i r / d⌋` rises by `0` or `1` from `i` to `i + 1`. -/
theorem div_step_le (r d i : ℕ) (hd : 0 < d) (hr : r < d) :
    i * r / d ≤ (i + 1) * r / d ∧ (i + 1) * r / d ≤ i * r / d + 1 := by
  have e : (i + 1) * r = i * r + r := by ring
  refine ⟨Nat.div_le_div_right (by omega), ?_⟩
  calc (i + 1) * r / d ≤ (i * r + d * 1) / d := Nat.div_le_div_right (by omega)
    _ = i * r / d + 1 := Nat.add_mul_div_left _ _ hd

/-- Step `i` of the scale `⌊c i / d⌋` is `c / d`, plus one when `⌊(i + 1) r / d⌋` passes
`⌊i r / d⌋`, with `r = c % d`. -/
theorem step_eq (c d i : ℕ) (hd : 0 < d) :
    c * (i + 1) / d =
      c * i / d + c / d + (if (i + 1) * (c % d) / d > i * (c % d) / d then 1 else 0) := by
  have hr := Nat.mod_lt c hd
  have hc : c = c / d * d + c % d := by rw [Nat.mul_comm]; exact (Nat.div_add_mod c d).symm
  generalize c / d = q at hc ⊢
  generalize c % d = r at hr hc ⊢
  subst hc
  rw [mul_div_split q r d (i + 1) hd, mul_div_split q r d i hd]
  have e : q * (i + 1) = q * i + q := by ring
  have h := div_step_le r d i hd hr
  split_ifs <;> omega

/-- **The steps of the evenly spread scale are a Christoffel word.** The list of the `d` steps
of `⌊c i / d⌋` is the lower Christoffel word with `d - c % d` small letters and `c % d` large
ones, a small letter read as `c / d` and a large one as `c / d + 1`. -/
theorem steps_eq_lowerChristoffel (c d : ℕ) (hd : 0 < d) :
    List.ofFn (fun i : Fin d ↦ c * (i.1 + 1) / d - c * i.1 / d) =
      (List.lowerChristoffel (d - c % d) (c % d)).map (fun b ↦ c / d + if b then 1 else 0) := by
  have hr := Nat.mod_lt c hd
  have hdr : d - c % d + c % d = d := by omega
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_map, List.length_lowerChristoffel]; omega
  · intro i h1 h2
    have hi : i < d := by simpa using h1
    simp only [List.getElem_ofFn, List.getElem_map]
    rw [List.getElem_lowerChristoffel (d - c % d) (c % d) (i := i) (by omega), hdr,
      step_eq c d i hd]
    rw [Nat.add_assoc, Nat.add_sub_cancel_left]
    simp only [decide_eq_true_eq]

/-- Seven notes out of twelve: half and whole steps H W W H W W W. -/
theorem diatonic_steps :
    List.ofFn (fun i : Fin 7 ↦ 12 * (i.1 + 1) / 7 - 12 * i.1 / 7) = [1, 2, 2, 1, 2, 2, 2] := by
  decide

/-- The same steps read off the Christoffel word: `false` for a half step, `true` for a whole
step. -/
theorem lowerChristoffel_two_five :
    List.lowerChristoffel 2 5 = [false, true, true, false, true, true, true] := by decide

/-- Five notes out of twelve: steps W W m3 W m3 (`2, 2, 3, 2, 3`). -/
theorem pentatonic_steps :
    List.ofFn (fun i : Fin 5 ↦ 12 * (i.1 + 1) / 5 - 12 * i.1 / 5) = [2, 2, 3, 2, 3] := by
  decide

/-! ### Every mode is a rotation of the same Christoffel word -/

/-- Step `x` of a scale: from its note `x` to its note `x + 1`, in steps of the note clock. -/
def stepAt (a : ℤ → ℤ) (x : ℤ) : ℤ := a (x + 1) - a x

/-- The `d` steps of the scale `a` read up from its note `s`: the step pattern of its mode on
note `s`. -/
def modeSteps (d : ℕ) (a : ℤ → ℤ) (s : ℤ) : List ℤ :=
  List.ofFn (fun i : Fin d ↦ stepAt a (s + ((i : ℕ) : ℤ)))

/-- The steps come back after one turn. -/
theorem stepAt_add_mul {c : ℤ} {d : ℕ} {a : ℤ → ℤ} (hc : MaximallyEven.IsCyclic c d a)
    (hd : 0 < d) (x z : ℤ) : stepAt a (x + z * d) = stepAt a x := by
  have h1 := hc.defect_add_mul x z
  have h2 := hc.defect_add_mul (x + 1) z
  rw [show x + 1 + z * (d : ℤ) = x + z * d + 1 by ring] at h2
  unfold MaximallyEven.defect at h1 h2
  unfold stepAt
  have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  apply mul_left_cancel₀ hd'
  linear_combination h2 - h1

/-- Starting `s` notes later rotates the step pattern by `s mod d`. -/
theorem modeSteps_eq_rotate {c : ℤ} {d : ℕ} {a : ℤ → ℤ} (hc : MaximallyEven.IsCyclic c d a)
    (hd : 0 < d) (s : ℤ) : modeSteps d a s = (modeSteps d a 0).rotate (s % (d : ℤ)).toNat := by
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have hs0 : 0 ≤ s % (d : ℤ) := Int.emod_nonneg s hd'.ne'
  apply List.ext_getElem
  · simp [modeSteps]
  · intro i h1 h2
    have key : stepAt a (s + (i : ℤ)) =
        stepAt a (0 + (((i + (s % (d : ℤ)).toNat) % d : ℕ) : ℤ)) := by
      have hcast : (((i + (s % (d : ℤ)).toNat) % d : ℕ) : ℤ) = ((i : ℤ) + s % d) % d := by
        rw [Int.natCast_mod, Nat.cast_add, Int.toNat_of_nonneg hs0]
      rw [hcast, zero_add]
      have e := MaximallyEven.emod_add_mul_ediv' ((i : ℤ) + s % d) d
      have es := MaximallyEven.emod_add_mul_ediv' s d
      have hx : ((i : ℤ) + s % d) % d + (((i : ℤ) + s % d) / d + s / d) * d = s + i := by
        linear_combination e + es
      rw [← hx, stepAt_add_mul hc hd]
    simp only [modeSteps, List.getElem_rotate, List.getElem_ofFn, List.length_ofFn]
    exact key

/-- A transposition keeps the steps; re-indexing moves the starting note. -/
theorem modeSteps_of_eq {d : ℕ} {a b : ℤ → ℤ} {t u : ℤ} (h : ∀ i, a i = b (i + t) + u) (s : ℤ) :
    modeSteps d a s = modeSteps d b (s + t) := by
  unfold modeSteps stepAt
  congr 1
  funext i
  rw [h, h, show s + ((i : ℕ) : ℤ) + 1 + t = s + t + ((i : ℕ) : ℤ) + 1 by ring,
    show s + ((i : ℕ) : ℤ) + t = s + t + ((i : ℕ) : ℤ) by ring]
  ring

/-- Step `i` of `⌊c i / d⌋`, in `ℤ`. -/
theorem stepAt_jFun_zero (c d i : ℕ) (hd : 0 < d) :
    stepAt (MaximallyEven.jFun (c : ℤ) (d : ℤ) 0) (i : ℤ) =
      ((c / d : ℕ) : ℤ) + if (i + 1) * (c % d) / d > i * (c % d) / d then 1 else 0 := by
  have hs := step_eq c d i hd
  have e1 : MaximallyEven.jFun (c : ℤ) (d : ℤ) 0 ((i : ℤ) + 1) = ((c * (i + 1) / d : ℕ) : ℤ) := by
    unfold MaximallyEven.jFun
    rw [add_zero, Int.natCast_ediv, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have e2 : MaximallyEven.jFun (c : ℤ) (d : ℤ) 0 (i : ℤ) = ((c * i / d : ℕ) : ℤ) := by
    unfold MaximallyEven.jFun
    rw [add_zero, Int.natCast_ediv, Nat.cast_mul]
  unfold stepAt
  rw [e1, e2, hs]
  split_ifs <;> push_cast <;> ring

/-- `steps_eq_lowerChristoffel` in the language of `modeSteps`. -/
theorem modeSteps_jFun_zero (c d : ℕ) (hd : 0 < d) :
    modeSteps d (MaximallyEven.jFun (c : ℤ) (d : ℤ) 0) 0 =
      (List.lowerChristoffel (d - c % d) (c % d)).map
        (fun b ↦ ((c / d : ℕ) : ℤ) + if b then 1 else 0) := by
  have hr := Nat.mod_lt c hd
  apply List.ext_getElem
  · simp only [modeSteps, List.length_ofFn, List.length_map, List.length_lowerChristoffel]
    omega
  · intro i h1 h2
    have hi : i < d := by simpa [modeSteps] using h1
    simp only [modeSteps, List.getElem_ofFn, List.getElem_map]
    rw [List.getElem_lowerChristoffel (d - c % d) (c % d) (i := i) (by omega),
      show d - c % d + c % d = d by omega, zero_add, stepAt_jFun_zero c d i hd]
    simp only [decide_eq_true_eq]

/-- **Every mode of a maximally even scale is a rotation of one Christoffel word.** Read from
any of its notes `s`, a maximally even scale of `d` notes on a note clock of `c` notes has the steps of
`lowerChristoffel (d - c % d) (c % d)`, rotated, a small letter read as `c / d` and a large one as
`c / d + 1`. -/
theorem modeSteps_isRotated_lowerChristoffel (c d : ℕ) (hd : 0 < d) {a : ℤ → ℤ}
    (hc : MaximallyEven.IsCyclic c d a) (hme : MaximallyEven.IsMaximallyEven a) (s : ℤ) :
    ∃ k : ℕ, modeSteps d a s =
      ((List.lowerChristoffel (d - c % d) (c % d)).map
        (fun b ↦ ((c / d : ℕ) : ℤ) + if b then 1 else 0)).rotate k := by
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  obtain ⟨t, u, htu⟩ := hme.exists_transpose hd' hc (MaximallyEven.isCyclic_jFun hd' (c : ℤ) 0)
    (MaximallyEven.isMaximallyEven_jFun hd' (c : ℤ) 0)
  refine ⟨((s + t) % (d : ℤ)).toNat, ?_⟩
  rw [modeSteps_of_eq htu s, modeSteps_eq_rotate (MaximallyEven.isCyclic_jFun hd' (c : ℤ) 0) hd,
    modeSteps_jFun_zero c d hd]

/-- Conversely, every rotation of the Christoffel word is a mode: the step pattern of `⌊c i / d⌋`
read from its note `k`. -/
theorem rotate_lowerChristoffel_eq_modeSteps (c d : ℕ) (hd : 0 < d) (k : ℕ) (hk : k < d) :
    ((List.lowerChristoffel (d - c % d) (c % d)).map
        (fun b ↦ ((c / d : ℕ) : ℤ) + if b then 1 else 0)).rotate k =
      modeSteps d (MaximallyEven.jFun (c : ℤ) (d : ℤ) 0) k := by
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  rw [modeSteps_eq_rotate (MaximallyEven.isCyclic_jFun hd' (c : ℤ) 0) hd, modeSteps_jFun_zero c d hd]
  congr 1
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hk)]
  simp

/-- Twelve notes, seven: read from its note `1` (C, when note `0` is B) the scale is the major
scale, Ionian, W W H W W W H. -/
theorem ionian_steps :
    modeSteps 7 (MaximallyEven.jFun 12 7 0) 1 = [2, 2, 1, 2, 2, 2, 1] := by
  decide +kernel

/-- Read from its note `6` (A), the natural minor scale, Aeolian, W H W W H W W. -/
theorem aeolian_steps :
    modeSteps 7 (MaximallyEven.jFun 12 7 0) 6 = [2, 1, 2, 2, 1, 2, 2] := by
  decide +kernel

/-! ### Corollaries from PaperLib's Christoffel and Lyndon words -/

/-- Reading the small letter as `q` and the large one as `q + 1` keeps the letters apart. -/
theorem stepValue_injective (q : ℕ) :
    Function.Injective (fun b : Bool ↦ ((q : ℕ) : ℤ) + if b then 1 else 0) := by
  intro a b h
  cases a <;> cases b <;> simp_all

/-- A map that keeps the strict order of the letters keeps the lexicographic order of words. -/
theorem lex_map_of_lt {α β : Type*} [LT α] [LT β] {f : α → β} (hf : ∀ a b, a < b → f a < f b)
    {l₁ l₂ : List α} (h : List.Lex (· < ·) l₁ l₂) : List.Lex (· < ·) (l₁.map f) (l₂.map f) := by
  induction h with
  | nil => exact List.Lex.nil
  | cons _ ih => exact List.Lex.cons ih
  | rel hab => exact List.Lex.rel (hf _ _ hab)

/-- When `c` and `d > 1` are coprime, the Christoffel word of the scale has both letters and
coprime letter counts: the hypotheses of PaperLib's primitivity and Lyndon theorems. -/
theorem christoffel_params_of_coprime {c d : ℕ} (hd : 1 < d) (hcop : Nat.Coprime c d) :
    1 ≤ d - c % d ∧ 1 ≤ c % d ∧ Nat.Coprime (d - c % d) (c % d) := by
  have hr := Nat.mod_lt c (by omega : 0 < d)
  have hcop' : Nat.Coprime d (c % d) := by
    rw [Nat.Coprime, Nat.gcd_comm, ← Nat.gcd_rec]
    exact hcop.symm
  refine ⟨by omega, ?_, (Nat.coprime_sub_self_left hr.le).2 hcop'⟩
  by_contra h0
  rw [show c % d = 0 by omega, Nat.coprime_zero_right] at hcop'
  omega

/-- **The modes are pairwise different** when `c` and `d > 1` are coprime: two notes of the
scale `⌊c i / d⌋` (among its first `d`) whose modes have the same steps are the same note. The
proof is PaperLib's `List.lowerChristoffel_primitive` (`Combinatorics/Words/Christoffel.lean`): no
rotation `0 < m < d` fixes the Christoffel word. -/
theorem modeSteps_jFun_zero_inj {c d : ℕ} (hd : 1 < d) (hcop : Nat.Coprime c d) {k l : ℕ}
    (hk : k < d) (hl : l < d)
    (h : modeSteps d (MaximallyEven.jFun (c : ℤ) (d : ℤ) 0) (k : ℤ) =
      modeSteps d (MaximallyEven.jFun (c : ℤ) (d : ℤ) 0) (l : ℤ)) : k = l := by
  obtain ⟨ha, hb, hab⟩ := christoffel_params_of_coprime hd hcop
  have hd0 : 0 < d := by omega
  rw [← rotate_lowerChristoffel_eq_modeSteps c d hd0 k hk,
    ← rotate_lowerChristoffel_eq_modeSteps c d hd0 l hl, ← List.map_rotate,
    ← List.map_rotate] at h
  have h' := List.map_injective_iff.2 (stepValue_injective (c / d)) h
  set L := List.lowerChristoffel (d - c % d) (c % d) with hL
  have hlen : L.length = d := by rw [hL, List.length_lowerChristoffel]; omega
  by_contra hkl
  have hrot := congrArg (fun w ↦ w.rotate (d - k)) h'
  simp only [List.rotate_rotate] at hrot
  rw [show k + (d - k) = L.length by omega, List.rotate_length] at hrot
  have key : L.rotate ((l + (d - k)) % L.length) = L := by
    rw [List.rotate_mod]
    exact hrot.symm
  rw [hlen] at key
  have hm : (l + (d - k)) % d = if k ≤ l then l - k else l + (d - k) := by
    split_ifs
    · rw [show l + (d - k) = (l - k) + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [hm] at key
  split_ifs at key <;> exact List.lowerChristoffel_primitive ha hb hab (by omega) (by omega) key

/-- The `d` modes of `⌊c i / d⌋`, read from its notes `0, …, d - 1`, are `d` different step
patterns when `c` and `d > 1` are coprime. -/
theorem nodup_modeSteps_jFun_zero {c d : ℕ} (hd : 1 < d) (hcop : Nat.Coprime c d) :
    ((List.range d).map
      fun k : ℕ ↦ modeSteps d (MaximallyEven.jFun (c : ℤ) (d : ℤ) 0) (k : ℤ)).Nodup :=
  List.Nodup.map_on (fun _ hk _ hl h ↦
    modeSteps_jFun_zero_inj hd hcop (List.mem_range.1 hk) (List.mem_range.1 hl) h)
    List.nodup_range

/-- Twelve notes, seven: the seven church modes are seven different step patterns. -/
theorem diatonic_modes_nodup :
    ((List.range 7).map fun k : ℕ ↦ modeSteps 7 (MaximallyEven.jFun 12 7 0) (k : ℤ)).Nodup :=
  nodup_modeSteps_jFun_zero (c := 12) (d := 7) (by norm_num) (by decide)

/-- **The mode read from note `0` comes first**: when `c` and `d > 1` are coprime, the steps of
`⌊c i / d⌋` read from its note `0` are lexicographically smaller than those read from any other of
its first `d` notes (on twelve notes and seven: Locrian, H W W H W W W, is the least of the seven
modes, a half step before a whole one). The proof is PaperLib's `List.isLyndon_lowerChristoffel`
(`Combinatorics/Words/Lyndon.lean`): the Christoffel word is a Lyndon word. -/
theorem modeSteps_jFun_zero_lex_lt {c d : ℕ} (hd : 1 < d) (hcop : Nat.Coprime c d) {k : ℕ}
    (hk0 : 0 < k) (hk : k < d) :
    List.Lex (· < ·) (modeSteps d (MaximallyEven.jFun (c : ℤ) (d : ℤ) 0) 0)
      (modeSteps d (MaximallyEven.jFun (c : ℤ) (d : ℤ) 0) (k : ℤ)) := by
  obtain ⟨ha, hb, hab⟩ := christoffel_params_of_coprime hd hcop
  have hd0 : 0 < d := by omega
  have h0 := rotate_lowerChristoffel_eq_modeSteps c d hd0 0 hd0
  rw [List.rotate_zero, Nat.cast_zero] at h0
  rw [← h0, ← rotate_lowerChristoffel_eq_modeSteps c d hd0 k hk, ← List.map_rotate]
  refine lex_map_of_lt ?_ ((List.isLyndon_lowerChristoffel ha hb hab).2 k hk0 ?_)
  · rintro (_ | _) (_ | _) h <;> first | exact absurd h (by decide) | simp
  · rw [List.length_lowerChristoffel]
    omega

/-- **Every mode of a maximally even scale has `c % d` large steps** (on twelve notes and seven:
five whole steps). From PaperLib's `List.countTrue_lowerChristoffel`. -/
theorem count_modeSteps_large (c d : ℕ) (hd : 0 < d) {a : ℤ → ℤ}
    (hc : MaximallyEven.IsCyclic c d a) (hme : MaximallyEven.IsMaximallyEven a) (s : ℤ) :
    (modeSteps d a s).count (((c / d : ℕ) : ℤ) + 1) = c % d := by
  have hr := Nat.mod_lt c hd
  obtain ⟨k, hk⟩ := modeSteps_isRotated_lowerChristoffel c d hd hc hme s
  rw [hk, (List.rotate_perm _ k).count_eq,
    show ((c / d : ℕ) : ℤ) + 1 = (fun b : Bool ↦ ((c / d : ℕ) : ℤ) + if b then 1 else 0) true by
      simp,
    List.count_map_of_injective _ _ (stepValue_injective _), ← List.countTrue_def,
    List.countTrue_lowerChristoffel (by omega)]

end ChristoffelScales
