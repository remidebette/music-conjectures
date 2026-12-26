module

public import KnownResults.Combinatorics.Graph.IGraphPart
public import KnownResults.Combinatorics.Graph.IGraphStrands
public import Mathlib.Data.ZMod.ValMinAbs

/-!
# Generalized Petersen graphs whose two steps both generate: all of them

For an I-graph on `n` notes whose steps `a` and `b` both generate everything, `isHamiltonian_of_coprime` covers `n ≥ 24`
when neither step is one to four times the other, up to sign. Here are the rest: those multiples, by strands that repeat
(one table for each class of `n` modulo 6 or 8), and `n < 24`, by a list of cycles, one for each graph.

* **`SimpleGraph.isHamiltonian_of_isUnit`**: such an I-graph is Hamiltonian unless `n` is 5 modulo 6 and one step is
  twice the other, up to sign.

**Source.** K. Bannai, "Hamiltonian cycles in generalized Petersen graphs", *J. Combin. Theory Ser. B* 24 (1978),
181–188, as stated in B. Alspach, "The classification of Hamiltonian generalized Petersen graphs", *J. Combin. Theory
Ser. B* 34 (1983), 293–312, Theorem 1, p. 294. The proof is ours; its tables were found by a computer search and are
checked by the kernel.
-/

@[expose] public section

namespace SimpleGraph

variable {n : ℕ} {a b : ZMod n}

/-! ### Small graphs -/

/-- The notes read from a code in base 3, least digit first: `0` is a spoke, `1` a step up, `2` a step down. -/
private def moves (k : ℤ) : ℕ → ℕ → Bool × ℤ → List (Bool × ℤ)
  | 0, _, _ => []
  | m + 1, c, x =>
    let y : Bool × ℤ := match c % 3 with
      | 0 => (!x.1, x.2)
      | 1 => (x.1, x.2 + bif x.1 then k else 1)
      | _ => (x.1, x.2 - bif x.1 then k else 1)
    y :: moves k m (c / 3) y

/-- `(n, k, w, code)`: a Hamilton cycle of the generalized Petersen graph on `n` notes with step `k`, which goes round
`w` times. -/
private def smallCycles : List (ℕ × ℕ × ℤ × ℕ) :=
  [(3, 1, 0, 660), (4, 1, 1, 2460), (5, 1, 0, 58440), (6, 1, 1, 199290), (6, 2, 1, 514767), (7, 1, 0, 4777500),
   (7, 2, 0, 2199936), (7, 3, 0, 4319112), (8, 1, 1, 16142520), (8, 2, 1, 16319694), (8, 3, 1, 30670788),
   (9, 1, 0, 387371280), (9, 2, 2, 178809456), (9, 3, 0, 168197160), (9, 4, 2, 351232860), (10, 1, 1, 1307544150),
   (10, 2, 1, 1348347036), (10, 3, 2, 1307544150), (10, 4, 0, 1668069642), (11, 1, 0, 31380616740),
   (11, 3, 0, 14387862360), (11, 4, 2, 22433254104), (12, 1, 1, 105911076180), (12, 2, 1, 107073514821),
   (12, 3, 1, 116371449066), (12, 4, 3, 202799861526), (12, 5, -1, 216686238213), (13, 1, 0, 2541861842520),
   (13, 2, 0, 1173163325016), (13, 3, 0, 2295634411200), (13, 4, 0, 1953148900296), (13, 5, 0, 2514475603920),
   (13, 6, 0, 2304426343656), (14, 1, 1, 8578797170610), (14, 2, 1, 8846504905683), (14, 3, 2, 8578797170610),
   (14, 4, 1, 16420397139813), (14, 5, 3, 8578797170610), (14, 6, -2, 11007691192074), (15, 1, 0, 205891096222380),
   (15, 2, 2, 95026676351376), (15, 3, 0, 95177770079826), (15, 4, 1, 148194448459725), (15, 5, 0, 89388717056436),
   (15, 6, -2, 159921939167868), (15, 7, 4, 186659542833060), (16, 1, 1, 694882570819440),
   (16, 2, 1, 702509330743068), (16, 3, 1, 874800779230560), (16, 4, 2, 1324724109863682),
   (16, 5, 3, 694882570819440), (16, 6, 3, 1312650124633308), (16, 7, 2, 1330045886930646),
   (17, 1, 0, 16677181376816160), (17, 3, 0, 7649576613781968), (17, 4, 2, 6889436617174284),
   (17, 5, 0, 11935885114459542), (17, 6, 2, 11922170633247072), (17, 7, 0, 11935885114459542),
   (18, 1, 1, 56285488236374670), (18, 2, 1, 58041918686188650), (18, 3, 2, 56285488236374670),
   (18, 4, 0, 106338321332629302), (18, 5, 2, 108190258669949151), (18, 6, 1, 146212632457335309),
   (18, 7, 1, 106318976659799385), (18, 8, -4, 72262696650424842), (19, 1, 0, 1350851714767338420),
   (19, 2, 0, 623470019518168176), (19, 3, 0, 619621234275745992), (19, 4, 2, 965678026195852932),
   (19, 5, 2, 972663968380166958), (19, 6, 4, 971277761394245784), (19, 7, 0, 1349234352311932632),
   (19, 8, 0, 1312657997050384032), (19, 9, 0, 1224673251446746632), (20, 1, 1, 4559124547146348300),
   (20, 2, 1, 4609163719005271635), (20, 3, 1, 5739569258904019020), (20, 4, 2, 8728575130873210908),
   (20, 5, 1, 8611749837038155467), (20, 6, 3, 8612297467719138435), (20, 7, 2, 8611699691100171180),
   (20, 8, 2, 8729815673768889684), (20, 9, 3, 8726431064151973053), (21, 1, 0, 109418989105361476200),
   (21, 2, 2, 50501071906851858096), (21, 3, 0, 50188048383756243360), (21, 4, 0, 78538227989079745344),
   (21, 5, 0, 45166838764436268672), (21, 6, 1, 78695395130205858369), (21, 7, 0, 47504938417021267680),
   (21, 8, 5, 79021993841448619836), (21, 9, 0, 78014295069813563844), (21, 10, 6, 99198534102744721260),
   (22, 1, 1, 369289088318854212330), (22, 2, 1, 380813028500083735137), (22, 3, 2, 369289088318854212330),
   (22, 4, 2, 704008995594743170218), (22, 5, 3, 369289088318854212330), (22, 6, 0, 707117883774759402978),
   (22, 7, 4, 369289088318854212330), (22, 8, 0, 702109193135065097538), (22, 9, 2, 704015574492027434943),
   (22, 10, 0, 473020000749388183242), (23, 1, 0, 8862938119417143148860), (23, 3, 0, 4065298657300279628040),
   (23, 4, 0, 6379695343699020224526), (23, 5, 0, 6343218796342052624538), (23, 6, 0, 6361573548301178192922),
   (23, 7, 0, 6319171555547448104688), (23, 8, 2, 6335943222426862834344), (23, 9, 0, 6361606793829932638050),
   (23, 10, 0, 6335813509563702071568), (24, 4, 0, 57024512305139553419910)]

private def SmallGood (e : ℕ × ℕ × ℤ × ℕ) : Prop :=
  let l := moves e.2.1 (2 * e.1 - 1) e.2.2.2 (false, 0)
  (0 : ℤ) < e.2.1 ∧ (e.2.1 : ℤ) < e.1 ∧ 2 ≤ e.1 ∧ l.length + 1 = 2 * e.1 ∧ ((false, 0) :: l).IsChain (Step e.2.1) ∧
    Step e.2.1 (l.getLastD (false, 0)) (up (e.2.2.1 * e.1) (false, 0)) ∧
      ∀ s : Bool, ∀ y < e.1, ∃ z ∈ (false, 0) :: l, z.1 = s ∧ z.2 % e.1 = y

private instance (e : ℕ × ℕ × ℤ × ℕ) : Decidable (SmallGood e) := by unfold SmallGood; infer_instance

private theorem smallCycles_good : ∀ e ∈ smallCycles, SmallGood e := by decide +kernel

private theorem smallCycles_all : ∀ n < 24, ∀ k < 12,
    (0 < k ∧ 2 * k < n ∧ ¬ (n % 6 = 5 ∧ (k = 2 ∨ 2 * k + 1 = n))) → ∃ e ∈ smallCycles, e.1 = n ∧ e.2.1 = k := by
        decide +kernel

private theorem small_of_mem [NeZero n] (ha : IsUnit a) {k : ℕ} (hb : b = (k : ℤ) * a)
    (h : ∃ e ∈ smallCycles, e.1 = n ∧ e.2.1 = k) : (bicirculant {a} {0} {b}).IsHamiltonian := by
  obtain ⟨⟨n', k', w, c⟩, he, h1, h2⟩ := h
  obtain rfl : n' = n := h1
  obtain rfl : k' = k := h2
  exact isHamiltonian_of_list ha hb w _ _ (smallCycles_good _ he)

/-! ### Steps one to four -/

private theorem step1_0 [NeZero n] (ha : IsUnit a) (hb : b = (1 : ℤ) * a) {q : ℕ} (hq : 2 ≤ q)
    (hn : n = q * 1 + 0) : (bicirculant {a} {0} {b}).IsHamiltonian :=
  isHamiltonian_of_strands ha hb (by omega) (by omega) (by omega) (L := 1) (g := 0) (A := 0) (B := 1) (Q := 1)
    ⟨false, (false, 0), [], []⟩ [⟨true, (true, 0), [], []⟩]
    (by decide +kernel) (by omega) (by omega) (by omega) hn

private theorem step2_0 [NeZero n] (ha : IsUnit a) (hb : b = (2 : ℤ) * a) {q : ℕ} (hq : 2 ≤ q)
    (hn : n = q * 6 + 0) : (bicirculant {a} {0} {b}).IsHamiltonian :=
  isHamiltonian_of_strands ha hb (by omega) (by omega) (by omega) (L := 6) (g := 0) (A := 0) (B := 9) (Q := 2)
    ⟨false, (false, 0), [(true, 0), (true, 2), (true, 4), (false, 4), (false, 5), (true, 5), (true, 7), (true, 9),
      (false, 9), (false, 8), (false, 7)], []⟩
    []
    (by decide +kernel) (by omega) (by omega) (by omega) hn

private theorem step2_7 [NeZero n] (ha : IsUnit a) (hb : b = (2 : ℤ) * a) {q : ℕ} (hq : 2 ≤ q)
    (hn : n = q * 6 + 7) : (bicirculant {a} {0} {b}).IsHamiltonian :=
  isHamiltonian_of_strands ha hb (by omega) (by omega) (by omega) (L := 6) (g := 7) (A := 7) (B := 7) (Q := 2)
    ⟨false, (false, 0), [(true, 0), (true, 2), (true, 4), (false, 4), (false, 5)], [(false, -7), (true, -7),
      (true, -5), (false, -5), (false, -6)]⟩
    [⟨true, (false, 1), [(false, 2), (false, 3), (true, 3), (true, 5), (true, 7)], [(true, 1), (true, -1),
      (true, -3), (false, -3), (false, -4), (true, -4), (true, -2), (false, -2), (false, -1)]⟩]
    (by decide +kernel) (by omega) (by omega) (by omega) hn

private theorem step2_2 [NeZero n] (ha : IsUnit a) (hb : b = (2 : ℤ) * a) {q : ℕ} (hq : 1 ≤ q)
    (hn : n = q * 6 + 2) : (bicirculant {a} {0} {b}).IsHamiltonian :=
  isHamiltonian_of_strands ha hb (by omega) (by omega) (by omega) (L := 6) (g := 2) (A := 2) (B := 5) (Q := 1)
    ⟨false, (false, 0), [(false, 1), (false, 2), (false, 3), (false, 4), (false, 5)], []⟩
    [⟨true, (true, 1), [(true, 3), (true, 5)], [(true, -1), (false, -1), (false, -2), (true, -2)]⟩, ⟨true,
      (true, 0), [(true, 2), (true, 4)], []⟩]
    (by decide +kernel) (by omega) (by omega) (by omega) hn

private theorem step2_3 [NeZero n] (ha : IsUnit a) (hb : b = (2 : ℤ) * a) {q : ℕ} (hq : 2 ≤ q)
    (hn : n = q * 6 + 3) : (bicirculant {a} {0} {b}).IsHamiltonian :=
  isHamiltonian_of_strands ha hb (by omega) (by omega) (by omega) (L := 6) (g := 3) (A := 3) (B := 7) (Q := 2)
    ⟨false, (false, 0), [(true, 0), (true, 2), (true, 4), (false, 4), (false, 5)], [(false, -3), (true, -3),
      (true, -1), (true, 1)]⟩
    [⟨false, (false, 1), [(false, 2), (false, 3), (true, 3), (true, 5), (true, 7)], [(false, -2), (false, -1)]⟩]
    (by decide +kernel) (by omega) (by omega) (by omega) hn

private theorem step2_4 [NeZero n] (ha : IsUnit a) (hb : b = (2 : ℤ) * a) {q : ℕ} (hq : 1 ≤ q)
    (hn : n = q * 6 + 4) : (bicirculant {a} {0} {b}).IsHamiltonian :=
  isHamiltonian_of_strands ha hb (by omega) (by omega) (by omega) (L := 6) (g := 4) (A := 4) (B := 5) (Q := 1)
    ⟨false, (false, 0), [(true, 0), (true, 2), (true, 4), (false, 4), (false, 3), (false, 2), (false, 1), (true, 1),
      (true, 3), (true, 5), (false, 5)], [(false, -4), (true, -4), (true, -2), (false, -2), (false, -3), (true, -3),
      (true, -1), (false, -1)]⟩
    []
    (by decide +kernel) (by omega) (by omega) (by omega) hn

private theorem step3_0 [NeZero n] (ha : IsUnit a) (hb : b = (3 : ℤ) * a) {q : ℕ} (hq : 2 ≤ q)
    (hn : n = q * 6 + 0) : (bicirculant {a} {0} {b}).IsHamiltonian :=
  isHamiltonian_of_strands ha hb (by omega) (by omega) (by omega) (L := 6) (g := 0) (A := 0) (B := 8) (Q := 2)
    ⟨false, (false, 0), [(true, 0), (true, 3), (false, 3), (false, 4), (true, 4), (true, 7), (false, 7), (false, 8),
      (true, 8), (true, 5), (false, 5)], []⟩
    []
    (by decide +kernel) (by omega) (by omega) (by omega) hn

private theorem step3_1 [NeZero n] (ha : IsUnit a) (hb : b = (3 : ℤ) * a) {q : ℕ} (hq : 1 ≤ q)
    (hn : n = q * 6 + 1) : (bicirculant {a} {0} {b}).IsHamiltonian :=
  isHamiltonian_of_strands ha hb (by omega) (by omega) (by omega) (L := 6) (g := 1) (A := 1) (B := 5) (Q := 1)
    ⟨false, (false, 0), [(true, 0), (true, 3), (false, 3), (false, 2), (false, 1), (true, 1), (true, 4), (false, 4),
      (false, 5)], []⟩
    [⟨true, (true, 2), [(true, 5)], [(true, -1), (false, -1)]⟩]
    (by decide +kernel) (by omega) (by omega) (by omega) hn

private theorem step3_2 [NeZero n] (ha : IsUnit a) (hb : b = (3 : ℤ) * a) {q : ℕ} (hq : 2 ≤ q)
    (hn : n = q * 6 + 2) : (bicirculant {a} {0} {b}).IsHamiltonian :=
  isHamiltonian_of_strands ha hb (by omega) (by omega) (by omega) (L := 6) (g := 2) (A := 2) (B := 7) (Q := 2)
    ⟨false, (false, 0), [(true, 0), (true, 3), (false, 3), (false, 2), (true, 2), (true, 5), (false, 5), (false, 4),
      (true, 4), (true, 7), (false, 7)], [(false, -2), (true, -2), (true, 1), (false, 1)]⟩
    []
    (by decide +kernel) (by omega) (by omega) (by omega) hn

private theorem step3_9 [NeZero n] (ha : IsUnit a) (hb : b = (3 : ℤ) * a) {q : ℕ} (hq : 1 ≤ q)
    (hn : n = q * 6 + 9) : (bicirculant {a} {0} {b}).IsHamiltonian :=
  isHamiltonian_of_strands ha hb (by omega) (by omega) (by omega) (L := 6) (g := 9) (A := 9) (B := 5) (Q := 1)
    ⟨false, (false, 0), [(true, 0), (true, 3), (false, 3), (false, 2), (false, 1), (true, 1), (true, 4), (false, 4),
      (false, 5)], []⟩
    [⟨true, (true, 2), [(true, 5)], [(true, -1), (true, -4), (true, -7), (false, -7), (false, -6), (false, -5),
      (false, -4), (false, -3), (true, -3), (true, -6), (true, -9), (false, -9), (false, -8), (true, -8),
      (true, -5), (true, -2), (false, -2), (false, -1)]⟩]
    (by decide +kernel) (by omega) (by omega) (by omega) hn

private theorem step3_4 [NeZero n] (ha : IsUnit a) (hb : b = (3 : ℤ) * a) {q : ℕ} (hq : 2 ≤ q)
    (hn : n = q * 6 + 4) : (bicirculant {a} {0} {b}).IsHamiltonian :=
  isHamiltonian_of_strands ha hb (by omega) (by omega) (by omega) (L := 6) (g := 4) (A := 4) (B := 7) (Q := 2)
    ⟨false, (false, 0), [(true, 0), (true, 3), (false, 3), (false, 2), (true, 2), (true, 5), (false, 5), (false, 4),
      (true, 4), (true, 7), (false, 7)], [(false, -4), (true, -4), (true, -1), (false, -1), (false, -2), (true, -2),
      (true, 1), (false, 1)]⟩
    []
    (by decide +kernel) (by omega) (by omega) (by omega) hn

private theorem step3_11 [NeZero n] (ha : IsUnit a) (hb : b = (3 : ℤ) * a) {q : ℕ} (hq : 2 ≤ q)
    (hn : n = q * 6 + 11) : (bicirculant {a} {0} {b}).IsHamiltonian :=
  isHamiltonian_of_strands ha hb (by omega) (by omega) (by omega) (L := 6) (g := 11) (A := 11) (B := 8) (Q := 2)
    ⟨false, (false, 0), [(true, 0), (true, 3), (false, 3), (false, 4), (false, 5), (true, 5), (true, 8), (false, 8),
      (false, 7)], [(false, -11), (true, -11), (true, -8), (false, -8), (false, -7), (true, -7), (true, -10)]⟩
    [⟨true, (true, 1), [(true, 4)], [(false, 1), (false, 2), (true, 2), (true, -1), (true, -4), (false, -4),
      (false, -3), (true, -3), (true, -6), (false, -6), (false, -5), (true, -5), (true, -2), (false, -2),
      (false, -1)]⟩]
    (by decide +kernel) (by omega) (by omega) (by omega) hn

private theorem step4_16 [NeZero n] (ha : IsUnit a) (hb : b = (4 : ℤ) * a) {q : ℕ} (hq : 2 ≤ q)
    (hn : n = q * 8 + 16) : (bicirculant {a} {0} {b}).IsHamiltonian :=
  isHamiltonian_of_strands ha hb (by omega) (by omega) (by omega) (L := 8) (g := 16) (A := 16) (B := 10) (Q := 2)
    ⟨false, (false, 0), [(true, 0), (true, 4), (false, 4), (false, 5), (true, 5), (true, 9),
      (false, 9)], [(false, -16), (true, -16), (true, -12), (false, -12), (false, -11), (true, -11), (true, -7),
      (false, -7), (false, -6), (false, -5), (false, -4), (true, -4), (true, -8), (false, -8), (false, -9),
      (false, -10), (true, -10), (true, -6), (true, -2), (true, 2)]⟩
    [⟨false, (false, 2), [(false, 3), (true, 3), (true, 7), (false, 7), (false, 6), (true, 6),
      (true, 10)], [(false, -14), (false, -13), (true, -13), (true, -9), (true, -5), (true, -1), (false, -1),
      (false, -2), (false, -3), (true, -3), (true, 1), (false, 1)]⟩]
    (by decide +kernel) (by omega) (by omega) (by omega) hn

private theorem step4_9 [NeZero n] (ha : IsUnit a) (hb : b = (4 : ℤ) * a) {q : ℕ} (hq : 2 ≤ q)
    (hn : n = q * 8 + 9) : (bicirculant {a} {0} {b}).IsHamiltonian :=
  isHamiltonian_of_strands ha hb (by omega) (by omega) (by omega) (L := 8) (g := 9) (A := 10) (B := 9) (Q := 2)
    ⟨false, (false, 0), [(false, -1), (true, -1), (true, 3), (false, 3), (false, 4), (true, 4),
      (true, 8)], [(true, -5), (false, -5), (false, -6), (false, -7), (true, -7), (true, -3), (true, 1)]⟩
    [⟨false, (false, 1), [(false, 2), (true, 2), (true, 6), (false, 6), (false, 5), (true, 5),
      (true, 9)], [(false, -8), (false, -9), (false, -10), (true, -10), (true, -6), (true, -2), (false, -2),
      (false, -3), (false, -4), (true, -4), (true, 0)]⟩]
    (by decide +kernel) (by omega) (by omega) (by omega) hn

private theorem step4_2 [NeZero n] (ha : IsUnit a) (hb : b = (4 : ℤ) * a) {q : ℕ} (hq : 1 ≤ q)
    (hn : n = q * 8 + 2) : (bicirculant {a} {0} {b}).IsHamiltonian :=
  isHamiltonian_of_strands ha hb (by omega) (by omega) (by omega) (L := 8) (g := 2) (A := 2) (B := 7) (Q := 1)
    ⟨false, (false, 0), [(false, 1), (true, 1), (true, 5), (false, 5), (false, 4), (false, 3), (false, 2),
      (true, 2), (true, 6), (false, 6), (false, 7)], []⟩
    [⟨true, (true, 3), [(true, 7)], [(true, -1), (false, -1), (false, -2), (true, -2)]⟩, ⟨true,
      (true, 0), [(true, 4)], []⟩]
    (by decide +kernel) (by omega) (by omega) (by omega) hn

private theorem step4_3 [NeZero n] (ha : IsUnit a) (hb : b = (4 : ℤ) * a) {q : ℕ} (hq : 2 ≤ q)
    (hn : n = q * 8 + 3) : (bicirculant {a} {0} {b}).IsHamiltonian :=
  isHamiltonian_of_strands ha hb (by omega) (by omega) (by omega) (L := 8) (g := 3) (A := 4) (B := 9) (Q := 2)
    ⟨false, (false, 0), [(false, -1), (true, -1), (true, 3), (false, 3), (false, 4), (true, 4),
      (true, 8)], [(true, 1)]⟩
    [⟨false, (false, 1), [(false, 2), (true, 2), (true, 6), (false, 6), (false, 5), (true, 5),
      (true, 9)], [(false, -2), (false, -3), (false, -4), (true, -4), (true, 0)]⟩]
    (by decide +kernel) (by omega) (by omega) (by omega) hn

private theorem step4_12 [NeZero n] (ha : IsUnit a) (hb : b = (4 : ℤ) * a) {q : ℕ} (hq : 1 ≤ q)
    (hn : n = q * 8 + 12) : (bicirculant {a} {0} {b}).IsHamiltonian :=
  isHamiltonian_of_strands ha hb (by omega) (by omega) (by omega) (L := 8) (g := 12) (A := 12) (B := 7) (Q := 1)
    ⟨false, (false, 0), [(true, 0), (true, 4), (false, 4), (false, 3), (false, 2), (false, 1), (true, 1), (true, 5),
      (false, 5), (false, 6), (false, 7)], [(false, -12), (true, -12), (true, -8), (true, -4), (false, -4),
      (false, -5), (true, -5), (true, -1)]⟩
    [⟨false, (true, 3), [(true, 7)], [(true, -9), (false, -9), (false, -8), (false, -7), (false, -6), (true, -6),
      (true, -2)]⟩, ⟨false, (true, 2), [(true, 6)], [(true, -10), (false, -10), (false, -11), (true, -11),
      (true, -7), (true, -3), (false, -3), (false, -2), (false, -1)]⟩]
    (by decide +kernel) (by omega) (by omega) (by omega) hn

private theorem step4_13 [NeZero n] (ha : IsUnit a) (hb : b = (4 : ℤ) * a) {q : ℕ} (hq : 2 ≤ q)
    (hn : n = q * 8 + 13) : (bicirculant {a} {0} {b}).IsHamiltonian :=
  isHamiltonian_of_strands ha hb (by omega) (by omega) (by omega) (L := 8) (g := 13) (A := 14) (B := 9) (Q := 2)
    ⟨false, (false, 0), [(false, -1), (true, -1), (true, 3), (false, 3), (false, 4), (true, 4),
      (true, 8)], [(true, -9), (true, -5), (false, -5), (false, -4), (false, -3), (false, -2), (true, -2),
      (true, -6), (false, -6), (false, -7), (false, -8), (false, -9), (false, -10), (true, -10), (true, -14),
      (false, -14), (false, -13), (false, -12), (false, -11), (true, -11), (true, -7), (true, -3), (true, 1)]⟩
    [⟨false, (false, 1), [(false, 2), (true, 2), (true, 6), (false, 6), (false, 5), (true, 5),
      (true, 9)], [(true, -8), (true, -4), (true, 0)]⟩]
    (by decide +kernel) (by omega) (by omega) (by omega) hn

private theorem step4_6 [NeZero n] (ha : IsUnit a) (hb : b = (4 : ℤ) * a) {q : ℕ} (hq : 1 ≤ q)
    (hn : n = q * 8 + 6) : (bicirculant {a} {0} {b}).IsHamiltonian :=
  isHamiltonian_of_strands ha hb (by omega) (by omega) (by omega) (L := 8) (g := 6) (A := 6) (B := 7) (Q := 1)
    ⟨false, (false, 0), [(true, 0), (true, 4), (false, 4), (false, 3), (false, 2), (false, 1), (true, 1), (true, 5),
      (false, 5), (false, 6), (false, 7)], [(false, -6), (true, -6), (true, -2)]⟩
    [⟨false, (true, 2), [(true, 6)], [(true, -4), (false, -4), (false, -5), (true, -5), (true, -1)]⟩, ⟨false,
      (true, 3), [(true, 7)], [(true, -3), (false, -3), (false, -2), (false, -1)]⟩]
    (by decide +kernel) (by omega) (by omega) (by omega) hn

/-- One step is one to four times the other. -/
theorem isHamiltonian_of_step_le_four [NeZero n] (h24 : 24 ≤ n) (ha : IsUnit a) {k : ℕ} (hb : b = (k : ℤ) * a)
    (h0 : 0 < k)
    (h4 : k ≤ 4) (h2 : k = 2 → n % 6 ≠ 5) : (bicirculant {a} {0} {b}).IsHamiltonian := by
  interval_cases k
  · exact step1_0 ha (by simpa using hb) (q := n) (by omega) (by omega)
  · have hb' : b = (2 : ℤ) * a := by simpa using hb
    have := h2 rfl
    rcases (by omega : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4) with h | h | h | h | h
    · exact step2_0 ha hb' (q := n / 6) (by omega) (by omega)
    · exact step2_7 ha hb' (q := n / 6 - 1) (by omega) (by omega)
    · exact step2_2 ha hb' (q := n / 6) (by omega) (by omega)
    · exact step2_3 ha hb' (q := n / 6) (by omega) (by omega)
    · exact step2_4 ha hb' (q := n / 6) (by omega) (by omega)
  · have hb' : b = (3 : ℤ) * a := by simpa using hb
    rcases (by omega : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5) with h | h | h | h | h | h
    · exact step3_0 ha hb' (q := n / 6) (by omega) (by omega)
    · exact step3_1 ha hb' (q := n / 6) (by omega) (by omega)
    · exact step3_2 ha hb' (q := n / 6) (by omega) (by omega)
    · exact step3_9 ha hb' (q := n / 6 - 1) (by omega) (by omega)
    · exact step3_4 ha hb' (q := n / 6) (by omega) (by omega)
    · exact step3_11 ha hb' (q := n / 6 - 1) (by omega) (by omega)
  · have hb' : b = (4 : ℤ) * a := by simpa using hb
    rcases eq_or_ne n 24 with rfl | h24'
    · exact small_of_mem ha hb (by decide +kernel)
    rcases (by omega : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7)
        with
      h | h | h | h | h | h | h | h
    · exact step4_16 ha hb' (q := n / 8 - 2) (by omega) (by omega)
    · exact step4_9 ha hb' (q := n / 8 - 1) (by omega) (by omega)
    · exact step4_2 ha hb' (q := n / 8) (by omega) (by omega)
    · exact step4_3 ha hb' (q := n / 8) (by omega) (by omega)
    · exact step4_12 ha hb' (q := n / 8 - 1) (by omega) (by omega)
    · exact step4_13 ha hb' (q := n / 8 - 1) (by omega) (by omega)
    · exact step4_6 ha hb' (q := n / 8) (by omega) (by omega)
    · -- `a` is `(n + 1) / 4` times `b`
      obtain ⟨m, rfl⟩ : ∃ m, n = 8 * m + 7 := ⟨n / 8, by omega⟩
      have h1 : ((8 * m + 7 : ℕ) : ZMod (8 * m + 7)) = 0 := ZMod.natCast_self _
      push_cast at h1
      have h3 : a = ((2 * m + 2 : ℤ) : ZMod (8 * m + 7)) * b := by
        rw [hb']; push_cast; linear_combination (-a) * h1
      have hu : IsUnit b := by
        have : IsUnit (((2 * m + 2 : ℤ) : ZMod (8 * m + 7)) * b) := h3 ▸ ha
        exact isUnit_of_mul_isUnit_right this
      exact tableOne ha hu (K := 4) (C := 2 * m + 2) hb' h3 (by omega) (by push_cast; omega) (by omega) (by
          push_cast; omega)

/-! ### All of them -/

theorem bicirculant_neg_right (a b : ZMod n) : bicirculant {a} {0} {-b} = bicirculant {a} {0} {b} := by
  ext (x | x) (y | y)
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl
  · change x ≠ y ∧ (y - x = -b ∨ x - y = -b) ↔ x ≠ y ∧ (y - x = b ∨ x - y = b)
    rw [← neg_eq_iff_eq_neg, neg_sub, ← neg_eq_iff_eq_neg, neg_sub, or_comm]

/-- Up to its sign, a multiple is a natural number of times at most half of `n`. -/
theorem exists_natCast_mul [NeZero n] (ha : IsUnit a) (b : ZMod n) :
    ∃ k : ℕ, 2 * k ≤ n ∧ (b = (k : ℤ) * a ∨ b = -((k : ℤ) * a)) := by
  obtain ⟨u, rfl⟩ := ha
  have h1 : ((b * (↑u⁻¹ : ZMod n)).valMinAbs : ZMod n) * u = b := by
    rw [ZMod.coe_valMinAbs, mul_assoc, Units.inv_mul, mul_one]
  have h2 := ZMod.natAbs_valMinAbs_le (b * (↑u⁻¹ : ZMod n))
  refine ⟨(b * (↑u⁻¹ : ZMod n)).valMinAbs.natAbs, by omega, ?_⟩
  rcases Int.natAbs_eq (b * (↑u⁻¹ : ZMod n)).valMinAbs with h | h
  · left; rw [← h, h1]
  · right
    rw [← neg_mul, ← Int.cast_neg, ← h, h1]

private theorem half [NeZero n] {k : ℕ} (hb' : b ≠ -b) (h1 : 2 * k ≤ n) (h2 : b = (k : ℤ) * a ∨ b = -((k : ℤ) * a)) :
    0 < k ∧ 2 * k < n := by
  refine ⟨Nat.pos_of_ne_zero fun h => hb' ?_, lt_of_le_of_ne h1 fun h => hb' ?_⟩
  · subst h
    have : b = 0 := by simpa using h2
    rw [this, neg_zero]
  · have h3 : (2 * (k : ZMod n)) = 0 := by
      exact_mod_cast (congrArg (Nat.cast : ℕ → ZMod n) h).trans (ZMod.natCast_self n)
    rcases h2 with h2 | h2 <;> rw [h2] <;> push_cast
    · linear_combination a * h3
    · linear_combination -a * h3

private theorem sign [NeZero n] {c : ZMod n} (h : b = c ∨ b = -c) (h' : (bicirculant {a} {0} {c}).IsHamiltonian) :
    (bicirculant {a} {0} {b}).IsHamiltonian := by
  rcases h with rfl | rfl
  · exact h'
  · rwa [bicirculant_neg_right]

/-- Fewer than 24 notes, when the outer step generates. -/
theorem isHamiltonian_of_lt [NeZero n] (h24 : n < 24) (ha : IsUnit a) (hb' : b ≠ -b) (hne : ¬ IsExceptional n a b) :
    (bicirculant {a} {0} {b}).IsHamiltonian := by
  obtain ⟨k, hk, hk'⟩ := exists_natCast_mul ha b
  obtain ⟨hk0, hk2⟩ := half hb' hk hk'
  refine sign hk' (small_of_mem ha rfl (smallCycles_all n h24 k (by omega) ⟨hk0, hk2, fun ⟨h5, h6⟩ => hne ⟨h5, ?_⟩⟩))
  rcases h6 with rfl | h6
  · left; simpa [two_nsmul, two_mul] using hk'
  · right
    have h7 : 2 * (k : ZMod n) + 1 = 0 := by
        exact_mod_cast (congrArg (Nat.cast : ℕ → ZMod n) h6).trans (ZMod.natCast_self n)
    rcases hk' with h | h
    · right; rw [h, two_nsmul]; push_cast; linear_combination a * h7
    · left; rw [h, two_nsmul]; push_cast; linear_combination a * h7

/-- **An I-graph whose steps both generate is Hamiltonian**, apart from the exceptions. -/
theorem isHamiltonian_of_isUnit [NeZero n] (ha : IsUnit a) (hb : IsUnit b) (ha' : a ≠ -a) (hb' : b ≠ -b)
    (hne : ¬ IsExceptional n a b) : (bicirculant {a} {0} {b}).IsHamiltonian := by
  have n3 : 3 ≤ n := by
    rcases (by have := NeZero.pos n; omega : n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | h
    · exact absurd (Subsingleton.elim _ _) ha'
    · exact absurd (ZMod.neg_eq_self_mod_two a).symm ha'
    · exact h
  have : Fact (1 < n) := ⟨by omega⟩
  obtain ⟨k, hk, hk'⟩ := exists_natCast_mul ha b
  obtain ⟨c, hc, hc'⟩ := exists_natCast_mul hb a
  obtain ⟨hk0, hk2⟩ := half hb' hk hk'
  obtain ⟨hc0, hc2⟩ := half ha' hc hc'
  rcases lt_or_ge n 24 with h24 | h24
  · exact isHamiltonian_of_lt h24 ha hb' hne
  rcases le_or_gt k 4 with k4 | k4
  · refine sign hk' (isHamiltonian_of_step_le_four h24 ha rfl hk0 k4 fun h h5 => hne ⟨h5, .inl ?_⟩)
    subst h; simpa [two_nsmul, two_mul] using hk'
  rcases le_or_gt c 4 with c4 | c4
  · refine isHamiltonian_igraph_swap (by omega)
      (sign hc' (isHamiltonian_of_step_le_four h24 hb rfl hc0 c4 fun h h5 => hne ⟨h5, .inr ?_⟩))
    subst h; simpa [two_nsmul, two_mul] using hc'
  -- the general case, with `C` or `n - C`
  refine sign hk' ?_
  have hbu : IsUnit ((k : ℤ) * a : ZMod n) := by
      rcases hk' with h | h <;> [exact h ▸ hb; exact (IsUnit.neg_iff _).1 (h ▸ hb)]
  obtain ⟨C, hC, hC5, hCn⟩ : ∃ C : ℤ, a = C * ((k : ℤ) * a) ∧ 5 ≤ C ∧ C + 5 ≤ n := by
    have h1 : a = (c : ℤ) * ((k : ℤ) * a) ∨ a = -((c : ℤ) * ((k : ℤ) * a)) := by
      rcases hc' with h | h <;> rcases hk' with h' | h' <;> rw [h'] at h
      · exact .inl h
      · exact .inr (h.trans (by ring))
      · exact .inr h
      · exact .inl (h.trans (by ring))
    rcases h1 with h | h
    · exact ⟨c, h, by omega, by omega⟩
    · refine ⟨n - c, h.trans ?_, by omega, by omega⟩
      push_cast; rw [ZMod.natCast_self]; ring
  refine isHamiltonian_of_coprime h24 ha hbu (K := k) rfl hC ?_ (by omega) (by omega) hC5 hCn
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  obtain ⟨u, rfl⟩ := ha
  have h2 : ((k * C - 1 : ℤ) : ZMod n) * u = 0 := by push_cast at hC ⊢; linear_combination -hC
  exact (Units.mul_left_eq_zero u).1 h2

end SimpleGraph
