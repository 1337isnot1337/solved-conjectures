import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Combinatorics.SetFamily.KruskalKatona
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Notation
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic
import Mathlib.Tactic.IntervalCases
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue

namespace Multiset
@[simp] theorem esymm_zero {R : Type*} [CommSemiring R] (s : Multiset R) : s.esymm 0 = 1 := by
  simp [esymm, powersetCard_zero_left]
private lemma sum_map_sq_sub' (a : ℝ) (s : Multiset ℝ) :
    (s.map (fun x => (a - x) ^ 2)).sum =
      (s.card : ℝ) * a ^ 2 - 2 * a * s.sum + (s.map (fun x => x ^ 2)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b t ih =>
    simp only [map_cons, sum_cons, card_cons, Nat.cast_add, Nat.cast_one] at ih ⊢
    rw [ih]
    ring
theorem sq_sum_le_card_mul_sum_sq (m : Multiset ℝ) :
    m.sum ^ 2 ≤ (m.card : ℝ) * (m.map (fun x => x ^ 2)).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hnonneg : 0 ≤ (s.map (fun x => (a - x) ^ 2)).sum := by
      apply Multiset.sum_nonneg
      intro x hx
      rcases Multiset.mem_map.1 hx with ⟨y, hy, rfl⟩
      exact sq_nonneg _
    have hexp := sum_map_sq_sub' a s
    simp only [map_cons, sum_cons, card_cons, Nat.cast_add, Nat.cast_one]
    nlinarith [ih, hnonneg, hexp]
end Multiset


section SolBellFile0

/-!
# Bell–Skandera: a verified interval checker for one-variable inequalities

We prove inequalities of the form `∏ₖ |Qₖ(x)| ^ nₖ ≤ F x` (or `<`) for all real `x` in
`[0, X₀]`, where the `Qₖ` are integer polynomials given as coefficient lists. The interval
`[0, X₀]` is cut at the points `bᵢ / D` (natural numbers `bᵢ`, fixed denominator `D`). On each
piece `[L/D, U/D]` the value `|Q(x)|` is bounded by splitting `Q` into its positive and negative
parts, which are monotone on `[0, ∞)`, and `F` is bounded below by `rhsNum L / rhsDen`.
The whole check is a Boolean function of natural numbers (`checkChain`), evaluated by the
kernel; `chain_bound_list` turns a successful check into the real inequality.
-/

namespace BellSkandera

open Real

/-- Value of the polynomial with coefficient list `c₀, c₁, …` (Horner form). -/
noncomputable def pval : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => c + x * pval cs x

/-- Positive (`true`) or negative (`false`) part of an integer. -/
def cpart (pos : Bool) (c : ℤ) : ℕ := if pos then c.toNat else (-c).toNat

/-- Value of the positive or negative part of the coefficient list. -/
noncomputable def partH (pos : Bool) : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => (cpart pos c : ℝ) + x * partH pos cs x

/-- `D ^ (length - 1)` times `partH pos cs (L / D)`, computed in `ℕ`. -/
def sH (pos : Bool) (D L : ℕ) : List ℤ → ℕ
  | [] => 0
  | c :: cs => cpart pos c * D ^ cs.length + L * sH pos D L cs

lemma pval_eq (cs : List ℤ) (x : ℝ) : pval cs x = partH true cs x - partH false cs x := by
  induction cs with
  | nil => simp [pval, partH]
  | cons c cs ih =>
    simp only [pval, partH, cpart, ih, ite_true, Bool.false_eq_true, ite_false]
    have := Int.toNat_sub_toNat_neg c
    have h2 : ((c.toNat : ℤ) : ℝ) - (((-c).toNat : ℤ) : ℝ) = (c : ℝ) := by exact_mod_cast this
    push_cast at h2
    linarith

lemma partH_nonneg (pos : Bool) (cs : List ℤ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ partH pos cs x := by
  induction cs with
  | nil => simp [partH]
  | cons c cs ih => simp only [partH]; positivity

lemma partH_mono (pos : Bool) (cs : List ℤ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    partH pos cs x ≤ partH pos cs y := by
  induction cs with
  | nil => simp [partH]
  | cons c cs ih =>
    simp only [partH]
    have h1 := partH_nonneg pos cs hx
    have : x * partH pos cs x ≤ y * partH pos cs y :=
      mul_le_mul hxy ih h1 (hx.trans hxy)
    linarith

lemma sH_eq (pos : Bool) {D : ℕ} (hD : 0 < D) (L : ℕ) (cs : List ℤ) :
    (sH pos D L cs : ℝ) * D = (D : ℝ) ^ cs.length * partH pos cs ((L : ℝ) / D) := by
  induction cs with
  | nil => simp [sH, partH]
  | cons c cs ih =>
    have hD' : (D : ℝ) ≠ 0 := by positivity
    simp only [sH, partH, List.length_cons]
    push_cast
    rw [add_mul, mul_assoc (L : ℝ), ih]
    field_simp
    ring

/-- Bound for `|Q(x)| · D ^ (length - 1)` on `[L/D, U/D]`. -/
def Mb (cs : List ℤ) (D L U : ℕ) : ℕ :=
  max (((sH true D U cs : ℤ) - sH false D L cs).natAbs)
    (((sH true D L cs : ℤ) - sH false D U cs).natAbs)

lemma abs_pval_le {cs : List ℤ} {D L U : ℕ} (hD : 0 < D) {x : ℝ} (hL : (L : ℝ) / D ≤ x)
    (hU : x ≤ (U : ℝ) / D) : |pval cs x| * (D : ℝ) ^ cs.length ≤ (Mb cs D L U : ℝ) * D := by
  have hl0 : (0 : ℝ) ≤ (L : ℝ) / D := by positivity
  have hx0 : 0 ≤ x := hl0.trans hL
  have a1 := partH_mono true cs hl0 hL
  have a2 := partH_mono true cs hx0 hU
  have b1 := partH_mono false cs hl0 hL
  have b2 := partH_mono false cs hx0 hU
  have e1 := sH_eq true hD L cs
  have e2 := sH_eq true hD U cs
  have e3 := sH_eq false hD L cs
  have e4 := sH_eq false hD U cs
  have hDp : (0 : ℝ) ≤ (D : ℝ) ^ cs.length := by positivity
  rw [pval_eq]
  set A := partH true cs x
  set B := partH false cs x
  have up : (A - B) * (D : ℝ) ^ cs.length ≤
      ((sH true D U cs : ℝ) - sH false D L cs) * D := by
    rw [sub_mul, sub_mul, e2, e3]
    have := mul_le_mul_of_nonneg_left a2 hDp
    have := mul_le_mul_of_nonneg_left b1 hDp
    nlinarith
  have lo : ((sH true D L cs : ℝ) - sH false D U cs) * D ≤
      (A - B) * (D : ℝ) ^ cs.length := by
    rw [sub_mul, sub_mul, e1, e4]
    have := mul_le_mul_of_nonneg_left a1 hDp
    have := mul_le_mul_of_nonneg_left b2 hDp
    nlinarith
  have hM1 : ((sH true D U cs : ℝ) - sH false D L cs) ≤ (Mb cs D L U : ℝ) := by
    have : (((sH true D U cs : ℤ) - sH false D L cs).natAbs : ℝ) ≤ (Mb cs D L U : ℝ) := by
      have h : ((sH true D U cs : ℤ) - sH false D L cs).natAbs ≤ Mb cs D L U := le_max_left _ _
      exact_mod_cast h
    refine le_trans ?_ this
    rw [Nat.cast_natAbs]
    push_cast
    exact le_abs_self _
  have hM2 : -(Mb cs D L U : ℝ) ≤ ((sH true D L cs : ℝ) - sH false D U cs) := by
    have : (((sH true D L cs : ℤ) - sH false D U cs).natAbs : ℝ) ≤ (Mb cs D L U : ℝ) := by
      have h : ((sH true D L cs : ℤ) - sH false D U cs).natAbs ≤ Mb cs D L U := le_max_right _ _
      exact_mod_cast h
    have h3 : |((sH true D L cs : ℝ) - sH false D U cs)| ≤ (Mb cs D L U : ℝ) := by
      rw [Nat.cast_natAbs] at this; push_cast at this; exact this
    linarith [neg_abs_le ((sH true D L cs : ℝ) - sH false D U cs)]
  have hD0 : (0 : ℝ) ≤ D := by positivity
  rw [show |A - B| * (D : ℝ) ^ cs.length = |(A - B) * (D : ℝ) ^ cs.length| by
    rw [abs_mul, abs_of_nonneg hDp]]
  rw [abs_le]
  constructor
  · have := mul_le_mul_of_nonneg_right hM2 hD0
    linarith
  · have := mul_le_mul_of_nonneg_right hM1 hD0
    linarith

/-- `∑ₖ length(Qₖ) · nₖ`. -/
def sumLen : List (List ℤ × ℕ) → ℕ
  | [] => 0
  | q :: qs => q.1.length * q.2 + sumLen qs

/-- `∏ₖ |Qₖ(x)| ^ nₖ`. -/
noncomputable def lhsVal : List (List ℤ × ℕ) → ℝ → ℝ
  | [], _ => 1
  | q :: qs, x => |pval q.1 x| ^ q.2 * lhsVal qs x

/-- The integer bound `∏ₖ (Mₖ · D) ^ nₖ`. -/
def lhsBound (D L U : ℕ) : List (List ℤ × ℕ) → ℕ
  | [] => 1
  | q :: qs => (Mb q.1 D L U * D) ^ q.2 * lhsBound D L U qs

lemma lhsVal_nonneg (qs : List (List ℤ × ℕ)) (x : ℝ) : 0 ≤ lhsVal qs x := by
  induction qs with
  | nil => simp [lhsVal]
  | cons q qs ih => simp only [lhsVal]; positivity

lemma lhsVal_le {qs : List (List ℤ × ℕ)} {D L U : ℕ} (hD : 0 < D) {x : ℝ}
    (hL : (L : ℝ) / D ≤ x) (hU : x ≤ (U : ℝ) / D) :
    lhsVal qs x * (D : ℝ) ^ sumLen qs ≤ (lhsBound D L U qs : ℝ) := by
  induction qs with
  | nil => simp [lhsVal, sumLen, lhsBound]
  | cons q qs ih =>
    simp only [lhsVal, sumLen, lhsBound]
    push_cast
    have h1 := abs_pval_le (cs := q.1) hD hL hU
    have h1' : (|pval q.1 x| * (D : ℝ) ^ q.1.length) ^ q.2 ≤ ((Mb q.1 D L U : ℝ) * D) ^ q.2 :=
      pow_le_pow_left₀ (by positivity) h1 _
    have e : |pval q.1 x| ^ q.2 * lhsVal qs x * (D : ℝ) ^ (q.1.length * q.2 + sumLen qs) =
        (|pval q.1 x| * (D : ℝ) ^ q.1.length) ^ q.2 * (lhsVal qs x * (D : ℝ) ^ sumLen qs) := by
      rw [pow_add, mul_pow, ← pow_mul]; ring
    rw [e]
    exact mul_le_mul h1' ih (by have := lhsVal_nonneg qs x; positivity) (by positivity)

/-- The check on one piece `[L/D, U/D]`: `lhsBound · rhsDen + s ≤ rhsNum L · D ^ sumLen`. -/
def okPiece (qs : List (List ℤ × ℕ)) (D : ℕ) (rhsNum : ℕ → ℕ) (rhsDen s : ℕ) (L U : ℕ) : Bool :=
  decide (lhsBound D L U qs * rhsDen + s ≤ rhsNum L * D ^ sumLen qs)

/-- The check on consecutive pieces `[b₀, b₁], [b₁, b₂], …` (all divided by `D`). -/
def checkChain (qs : List (List ℤ × ℕ)) (D : ℕ) (rhsNum : ℕ → ℕ) (rhsDen s : ℕ) :
    List ℕ → Bool
  | a :: b :: rest => okPiece qs D rhsNum rhsDen s a b && checkChain qs D rhsNum rhsDen s (b :: rest)
  | _ => true

/-- One piece: the check gives `lhsVal ≤ F x`, strictly if `s = 1`. -/
lemma piece_bound {qs : List (List ℤ × ℕ)} {D : ℕ} (hD : 0 < D) {rhsNum : ℕ → ℕ}
    {rhsDen s : ℕ} (hden : 0 < rhsDen) {F : ℝ → ℝ}
    {L U : ℕ} (hF : ∀ x : ℝ, (L : ℝ) / D ≤ x → x ≤ (U : ℝ) / D →
      (rhsNum L : ℝ) / rhsDen ≤ F x)
    (hok : okPiece qs D rhsNum rhsDen s L U = true) {x : ℝ}
    (hL : (L : ℝ) / D ≤ x) (hU : x ≤ (U : ℝ) / D) :
    lhsVal qs x ≤ F x ∧ (0 < s → lhsVal qs x < F x) := by
  have h1 := lhsVal_le (qs := qs) hD hL hU
  have h2 : ((lhsBound D L U qs * rhsDen + s : ℕ) : ℝ) ≤ ((rhsNum L * D ^ sumLen qs : ℕ) : ℝ) := by
    exact_mod_cast of_decide_eq_true hok
  push_cast at h2
  have h3 := hF x hL hU
  have hden' : (0 : ℝ) < rhsDen := by exact_mod_cast hden
  have hDs : (0 : ℝ) < (D : ℝ) ^ sumLen qs := by positivity
  rw [div_le_iff₀ hden'] at h3
  have h4 : lhsVal qs x * rhsDen * (D : ℝ) ^ sumLen qs ≤ (lhsBound D L U qs : ℝ) * rhsDen := by
    have := mul_le_mul_of_nonneg_right h1 hden'.le
    linarith
  have h5 : lhsVal qs x * rhsDen * (D : ℝ) ^ sumLen qs + s ≤ F x * rhsDen * D ^ sumLen qs := by
    have := mul_le_mul_of_nonneg_right h3 hDs.le
    linarith
  constructor
  · have : lhsVal qs x * rhsDen * (D : ℝ) ^ sumLen qs ≤ F x * rhsDen * D ^ sumLen qs := by
      have : (0 : ℝ) ≤ s := Nat.cast_nonneg s
      linarith
    exact le_of_mul_le_mul_right (le_of_mul_le_mul_right this hDs) hden'
  · intro hs
    have : lhsVal qs x * rhsDen * (D : ℝ) ^ sumLen qs < F x * rhsDen * D ^ sumLen qs := by
      have : (0 : ℝ) < s := by exact_mod_cast hs
      linarith
    exact lt_of_mul_lt_mul_right (lt_of_mul_lt_mul_right this hDs.le) hden'.le

/-- **Chain bound.** If the check passes on the pieces cut at `b₀ < b₁ < … < bₘ`, then the
inequality holds on `[b₀/D, bₘ/D]`. -/
theorem chain_bound {qs : List (List ℤ × ℕ)} {D : ℕ} (hD : 0 < D) {rhsNum : ℕ → ℕ}
    {rhsDen s : ℕ} (hden : 0 < rhsDen) {F : ℝ → ℝ}
    (hF : ∀ (L : ℕ) (x : ℝ), (L : ℝ) / D ≤ x → (rhsNum L : ℝ) / rhsDen ≤ F x) :
    ∀ (rest : List ℕ) (a b : ℕ), checkChain qs D rhsNum rhsDen s (a :: b :: rest) = true →
      ∀ x : ℝ, (a : ℝ) / D ≤ x → x ≤ (((b :: rest).getLast (by simp) : ℕ) : ℝ) / D →
      lhsVal qs x ≤ F x ∧ (0 < s → lhsVal qs x < F x) := by
  intro rest
  induction rest with
  | nil =>
    intro a b hc x h1 h2
    simp only [checkChain, Bool.and_eq_true] at hc
    simp only [List.getLast_singleton] at h2
    exact piece_bound hD hden (fun y hy _ => hF a y hy) hc.1 h1 h2
  | cons c rest ih =>
    intro a b hc x h1 h2
    simp only [checkChain, Bool.and_eq_true] at hc
    rw [List.getLast_cons (by simp)] at h2
    by_cases hxb : x ≤ (b : ℝ) / D
    · exact piece_bound hD hden (fun y hy _ => hF a y hy) hc.1 h1 hxb
    · exact ih b c (by simpa [checkChain] using hc.2) x (le_of_lt (not_le.1 hxb)) h2

/-- Version of `chain_bound` for a list given by its first and last elements. -/
theorem chain_bound_list {qs : List (List ℤ × ℕ)} {D : ℕ} (hD : 0 < D) {rhsNum : ℕ → ℕ}
    {rhsDen s : ℕ} (hden : 0 < rhsDen) {F : ℝ → ℝ}
    (hF : ∀ (L : ℕ) (x : ℝ), (L : ℝ) / D ≤ x → (rhsNum L : ℝ) / rhsDen ≤ F x)
    {l : List ℕ} (hc : checkChain qs D rhsNum rhsDen s l = true) {a b : ℕ}
    (hlen : 2 ≤ l.length) (ha : l.head? = some a) (hb : l.getLast? = some b)
    {x : ℝ} (h1 : (a : ℝ) / D ≤ x) (h2 : x ≤ (b : ℝ) / D) :
    lhsVal qs x ≤ F x ∧ (0 < s → lhsVal qs x < F x) := by
  match l, hlen, ha, hb, hc with
  | a' :: b' :: rest, _, ha, hb, hc =>
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    rw [List.getLast?_eq_some_getLast (by simp), Option.some.injEq, List.getLast_cons (by simp)] at hb
    exact chain_bound hD hden hF rest a' b' hc x h1 (by rw [hb]; exact h2)

end BellSkandera
end SolBellFile0

section SolBellFile1

/-!
# Bell–Skandera: certificate data for two one-variable inequalities

Breakpoints (numerators over the denominator `2 ^ 16`) for the interval checker of
`Conjectures.BellSkandera.Interval`. They were generated by an exact script and are checked by
the kernel in `Conjectures.BellSkandera.Analytic`.
-/

namespace BellSkandera

/-- Breakpoints for the auxiliary-function inequality behind the trace bound, covering
`[0, 16]`. -/
def trBreaks : List ℕ := [
  0, 2048, 4096, 5120, 5632, 5888, 6144, 6400, 6528, 6656, 6784, 6912, 7040, 7104, 7168, 7232,
  7296, 7360, 7424, 7488, 7552, 7616, 7680, 7744, 7808, 7872, 7936, 8064, 8192, 8320, 8448, 8704,
  8960, 9216, 9472, 9728, 9856, 9984, 10112, 10176, 10240, 10304, 10368, 10432, 10496, 10560,
  10624, 10688, 10752, 10816, 10880, 10944, 11008, 11072, 11136, 11200, 11264, 11328, 11392,
  11456, 11520, 11584, 11648, 11776, 11904, 12032, 12288, 12544, 12800, 13312, 13568, 13824,
  13952, 14080, 14208, 14336, 14464, 14528, 14592, 14656, 14720, 14784, 14848, 14912, 14976,
  15040, 15104, 15168, 15232, 15296, 15360, 15424, 15488, 15552, 15616, 15680, 15744, 15872,
  16000, 16128, 16256, 16384, 16640, 16896, 17408, 17920, 18432, 18944, 19456, 19968, 20480,
  21504, 22528, 24576, 26624, 28672, 29696, 30720, 31232, 31744, 32256, 32512, 32768, 33024,
  33280, 33408, 33536, 33664, 33792, 33920, 34048, 34176, 34304, 34368, 34432, 34496, 34560,
  34624, 34688, 34752, 34816, 34880, 34944, 35008, 35072, 35136, 35200, 35264, 35328, 35392,
  35456, 35520, 35584, 35648, 35712, 35776, 35840, 35904, 35968, 36096, 36224, 36352, 36480,
  36608, 36736, 36864, 37120, 37376, 37632, 37888, 38400, 38912, 39168, 39424, 39680, 39936,
  40192, 40320, 40448, 40576, 40704, 40832, 40960, 41088, 41216, 41280, 41344, 41408, 41472,
  41536, 41600, 41664, 41728, 41792, 41856, 41920, 41984, 42048, 42112, 42176, 42240, 42304,
  42368, 42432, 42496, 42560, 42624, 42752, 42880, 43008, 43136, 43264, 43392, 43520, 43648,
  43776, 44032, 44288, 44544, 44800, 45056, 45568, 46080, 46592, 47104, 48128, 49152, 51200,
  53248, 57344, 65536, 73728, 77824, 79872, 81920, 83968, 84992, 86016, 87040, 88064, 88576,
  89088, 89600, 90112, 90368, 90624, 90880, 91136, 91392, 91648, 91904, 92160, 92288, 92416,
  92544, 92672, 92800, 92928, 93056, 93184, 93312, 93440, 93568, 93696, 93824, 93952, 94080,
  94208, 94336, 94400, 94464, 94528, 94592, 94656, 94720, 94784, 94848, 94912, 94976, 95040,
  95104, 95168, 95232, 95296, 95360, 95424, 95488, 95552, 95616, 95680, 95744, 95808, 95872,
  95936, 96000, 96064, 96128, 96192, 96256, 96320, 96384, 96448, 96512, 96576, 96640, 96704,
  96768, 96832, 96896, 96960, 97024, 97152, 97280, 97408, 97536, 97664, 97792, 97920, 98048,
  98176, 98304, 98432, 98560, 98688, 98816, 98944, 99072, 99200, 99328, 99584, 99840, 100096,
  100352, 100608, 100864, 101120, 101376, 101632, 101888, 102144, 102400, 102656, 102912, 103168,
  103424, 103680, 103936, 104064, 104192, 104320, 104448, 104576, 104704, 104832, 104960, 105088,
  105216, 105344, 105472, 105600, 105728, 105856, 105920, 105984, 106048, 106112, 106176, 106240,
  106304, 106368, 106432, 106496, 106560, 106624, 106688, 106752, 106816, 106880, 106944, 107008,
  107072, 107136, 107200, 107264, 107328, 107392, 107456, 107520, 107584, 107648, 107712, 107776,
  107840, 107904, 107968, 108032, 108096, 108160, 108224, 108288, 108352, 108416, 108480, 108544,
  108608, 108672, 108736, 108800, 108864, 108928, 108992, 109056, 109120, 109184, 109248, 109312,
  109376, 109440, 109504, 109568, 109632, 109696, 109760, 109824, 109888, 109952, 110016, 110080,
  110144, 110208, 110272, 110336, 110400, 110464, 110528, 110592, 110656, 110720, 110784, 110848,
  110912, 110976, 111040, 111104, 111168, 111232, 111296, 111360, 111424, 111488, 111616, 111744,
  111872, 112000, 112128, 112256, 112384, 112512, 112640, 112768, 112896, 113024, 113152, 113408,
  113664, 113920, 114176, 114432, 114688, 114944, 115200, 115456, 115712, 115968, 116096, 116224,
  116352, 116480, 116608, 116736, 116864, 116992, 117120, 117248, 117376, 117504, 117632, 117760,
  117888, 118016, 118144, 118208, 118272, 118336, 118400, 118464, 118528, 118592, 118656, 118720,
  118784, 118848, 118912, 118976, 119040, 119104, 119168, 119232, 119296, 119360, 119424, 119488,
  119552, 119616, 119680, 119744, 119808, 119872, 119936, 120000, 120064, 120128, 120192, 120256,
  120320, 120448, 120576, 120704, 120832, 120960, 121088, 121216, 121344, 121472, 121600, 121728,
  121856, 121984, 122112, 122368, 122624, 122880, 123136, 123392, 123648, 123904, 124416, 124928,
  125440, 125952, 126976, 128000, 129024, 131072, 133120, 134144, 135168, 136192, 137216, 137728,
  138240, 138752, 139264, 139520, 139776, 140032, 140288, 140544, 140800, 141056, 141312, 141568,
  141696, 141824, 141952, 142080, 142208, 142336, 142464, 142592, 142720, 142848, 142976, 143104,
  143232, 143360, 143488, 143616, 143744, 143872, 144000, 144128, 144256, 144320, 144384, 144448,
  144512, 144576, 144640, 144704, 144768, 144832, 144896, 144960, 145024, 145088, 145152, 145216,
  145280, 145344, 145408, 145472, 145536, 145600, 145664, 145728, 145792, 145856, 145920, 146048,
  146176, 146304, 146432, 146560, 146688, 146816, 146944, 147072, 147200, 147328, 147456, 147584,
  147712, 147840, 147968, 148096, 148224, 148352, 148480, 148608, 148736, 148992, 149248, 149504,
  149760, 150016, 150272, 150528, 150784, 151040, 151296, 151552, 152064, 152576, 153088, 153600,
  154112, 154624, 155136, 155648, 156672, 157696, 158720, 159744, 161792, 163840, 165888, 167936,
  172032, 176128, 178176, 180224, 182272, 184320, 185344, 186368, 187392, 188416, 189440, 190464,
  190976, 191488, 192000, 192512, 193024, 193536, 194048, 194560, 195072, 195584, 195840, 196096,
  196352, 196608, 196864, 197120, 197376, 197632, 197888, 198144, 198400, 198656, 198912, 199168,
  199424, 199680, 199936, 200192, 200448, 200704, 200960, 201216, 201472, 201728, 201984, 202240,
  202496, 202752, 203008, 203264, 203520, 203776, 204032, 204288, 204544, 204800, 205056, 205312,
  205568, 205824, 206080, 206336, 206592, 206848, 207104, 207360, 207872, 208384, 208896, 209408,
  209920, 210432, 210944, 211456, 211968, 212480, 212992, 213504, 214016, 214528, 215040, 215552,
  216064, 216576, 217088, 217600, 218112, 218624, 219136, 219648, 220160, 220672, 221184, 221696,
  222208, 223232, 224256, 225280, 225792, 226304, 226816, 227328, 227840, 228352, 228608, 228864,
  229120, 229376, 229632, 229888, 230144, 230400, 230656, 230912, 231168, 231296, 231424, 231552,
  231680, 231808, 231936, 232064, 232192, 232320, 232448, 232576, 232704, 232832, 232960, 233088,
  233216, 233344, 233472, 233600, 233728, 233856, 233984, 234048, 234112, 234176, 234240, 234304,
  234368, 234432, 234496, 234560, 234624, 234688, 234752, 234816, 234880, 234944, 235008, 235072,
  235136, 235200, 235264, 235328, 235392, 235456, 235520, 235584, 235648, 235712, 235776, 235840,
  235904, 235968, 236032, 236096, 236160, 236224, 236288, 236352, 236416, 236480, 236544, 236608,
  236672, 236736, 236800, 236864, 236928, 236992, 237056, 237120, 237184, 237312, 237440, 237568,
  237696, 237824, 237952, 238080, 238208, 238336, 238464, 238592, 238720, 238848, 238976, 239104,
  239232, 239360, 239488, 239616, 239872, 240128, 240384, 240640, 240896, 241152, 241408, 241664,
  242176, 242688, 243200, 243712, 244224, 244736, 245248, 245760, 246272, 246784, 247296, 247552,
  247808, 248064, 248320, 248576, 248832, 249088, 249344, 249600, 249856, 250112, 250368, 250496,
  250624, 250752, 250880, 251008, 251136, 251264, 251392, 251520, 251648, 251776, 251904, 252032,
  252160, 252288, 252416, 252544, 252672, 252800, 252928, 253056, 253184, 253312, 253440, 253568,
  253696, 253824, 253952, 254080, 254208, 254336, 254464, 254592, 254720, 254848, 254976, 255104,
  255232, 255360, 255488, 255616, 255744, 255872, 256000, 256128, 256256, 256384, 256512, 256640,
  256768, 256896, 257024, 257152, 257280, 257408, 257536, 257664, 257792, 257920, 258048, 258176,
  258304, 258432, 258560, 258688, 258816, 258944, 259072, 259200, 259328, 259456, 259584, 259712,
  259840, 259968, 260096, 260224, 260352, 260480, 260608, 260736, 260864, 260992, 261120, 261248,
  261376, 261504, 261632, 261760, 261888, 262016, 262144, 262400, 262656, 262912, 263168, 263424,
  263680, 263936, 264192, 264448, 264704, 264960, 265216, 265472, 265728, 266240, 266752, 267264,
  267776, 268288, 268800, 269312, 269824, 270336, 270848, 271360, 271872, 272384, 272896, 273408,
  273920, 274432, 274944, 275456, 275712, 275968, 276224, 276480, 276736, 276992, 277248, 277504,
  277760, 278016, 278272, 278528, 278784, 279040, 279296, 279552, 279808, 280064, 280320, 280576,
  280832, 280960, 281088, 281216, 281344, 281472, 281600, 281728, 281856, 281984, 282112, 282240,
  282368, 282496, 282624, 282752, 282880, 283008, 283136, 283264, 283392, 283520, 283648, 283776,
  283904, 284032, 284160, 284288, 284416, 284544, 284672, 284800, 284928, 285056, 285184, 285312,
  285440, 285568, 285696, 285824, 285952, 286080, 286208, 286336, 286464, 286592, 286720, 286848,
  286976, 287104, 287232, 287488, 287744, 288000, 288256, 288512, 288768, 289024, 289280, 289536,
  289792, 290048, 290304, 290560, 290816, 291072, 291328, 291584, 291840, 292096, 292352, 292864,
  293376, 293888, 294400, 294912, 295424, 295936, 296448, 296960, 297472, 297984, 298496, 299008,
  299520, 300032, 301056, 302080, 303104, 304128, 305152, 306176, 307200, 308224, 309248, 311296,
  313344, 315392, 317440, 319488, 323584, 327680, 331776, 335872, 344064, 352256, 360448, 376832,
  393216, 425984, 458752, 524288, 786432, 1048576]

/-- Breakpoints for the inequality behind the lower bound for `f(1)`, covering `[0, 16]`. -/
def f1Breaks : List ℕ := [
  0, 8192, 12288, 14336, 15360, 16384, 17408, 17920, 18432, 18944, 19200, 19456, 19712, 19968,
  20224, 20352, 20480, 20608, 20736, 20864, 20992, 21120, 21184, 21248, 21312, 21376, 21440,
  21504, 21568, 21632, 21696, 21760, 21824, 21856, 21888, 21920, 21952, 21984, 22016, 22048,
  22080, 22112, 22144, 22176, 22208, 22240, 22272, 22304, 22336, 22352, 22368, 22384, 22400,
  22416, 22432, 22448, 22464, 22480, 22496, 22512, 22528, 22544, 22560, 22576, 22592, 22608,
  22624, 22640, 22656, 22672, 22688, 22704, 22720, 22736, 22752, 22768, 22784, 22800, 22808,
  22816, 22824, 22832, 22840, 22848, 22856, 22864, 22872, 22880, 22888, 22896, 22904, 22912,
  22920, 22928, 22936, 22944, 22952, 22960, 22968, 22976, 22984, 22992, 23000, 23008, 23016,
  23024, 23032, 23040, 23048, 23056, 23064, 23072, 23080, 23088, 23096, 23104, 23112, 23120,
  23128, 23136, 23144, 23152, 23160, 23168, 23176, 23184, 23192, 23200, 23208, 23216, 23224,
  23232, 23240, 23248, 23256, 23264, 23272, 23280, 23288, 23296, 23304, 23312, 23320, 23328,
  23336, 23344, 23352, 23360, 23368, 23376, 23384, 23392, 23400, 23408, 23416, 23424, 23432,
  23440, 23448, 23456, 23464, 23472, 23480, 23488, 23496, 23504, 23512, 23520, 23528, 23536,
  23544, 23552, 23560, 23568, 23576, 23584, 23592, 23600, 23608, 23616, 23624, 23632, 23640,
  23648, 23664, 23680, 23696, 23712, 23728, 23744, 23760, 23776, 23792, 23808, 23824, 23840,
  23856, 23872, 23888, 23904, 23920, 23936, 23952, 23968, 23984, 24000, 24016, 24032, 24048,
  24064, 24080, 24096, 24112, 24128, 24160, 24192, 24224, 24256, 24288, 24320, 24352, 24384,
  24416, 24448, 24480, 24512, 24544, 24576, 24608, 24640, 24704, 24768, 24832, 24896, 24960,
  25024, 25088, 25152, 25216, 25280, 25344, 25472, 25600, 25728, 25856, 25984, 26112, 26240,
  26368, 26624, 26880, 27136, 27392, 27648, 28160, 28672, 29184, 29696, 30720, 31744, 32768,
  34816, 36864, 40960, 49152, 65536, 81920, 98304, 106496, 110592, 114688, 118784, 122880,
  124928, 126976, 129024, 131072, 133120, 134144, 135168, 136192, 137216, 138240, 139264, 140288,
  141312, 141824, 142336, 142848, 143360, 143872, 144384, 144896, 145408, 145920, 146432, 146944,
  147456, 147968, 148480, 148992, 149504, 150016, 150528, 151040, 151552, 152064, 152576, 153088,
  153600, 154112, 154624, 155136, 155648, 156160, 156672, 157184, 157696, 158208, 158720, 159232,
  159744, 160256, 160768, 161280, 161792, 162304, 162816, 163328, 163840, 164864, 165888, 166912,
  167936, 168960, 169984, 171008, 172032, 173056, 174080, 176128, 178176, 180224, 182272, 184320,
  188416, 192512, 196608, 200704, 204800, 212992, 221184, 229376, 245760, 262144, 294912, 327680,
  393216, 524288, 1048576]

end BellSkandera
end SolBellFile1

section SolBellFile2

/-!
# Bell–Skandera: two one-variable inequalities

* `trace_pointwise`: for every `x ≥ 0`,
  `∏_Q |Q(x)| ^ n_Q ≤ exp (500 (x - 87/50))`, where `Q` runs over the ten integer polynomials
  of `trQs` with the exponents `n_Q` listed there. This is an auxiliary function in the sense of
  Smyth and Flammang, written multiplicatively (weights `n_Q / 500`).
* `f1_pointwise`: for every `t ≥ 0`, `t ^ 6 |t - 1| ^ 5 < ((4 + t) / c²) ^ 40` with
  `c = 1159/500`; this is inequality (3) of the written proof.

Both are proved by the interval checker on `[0, 16]` and a direct estimate for `x ≥ 16`.
-/

namespace BellSkandera

open Real

/-! ### General tail estimate -/

/-- Sum of the absolute values of the coefficients. -/
def absSum : List ℤ → ℕ
  | [] => 0
  | c :: cs => c.natAbs + absSum cs

lemma abs_pval_le_absSum (cs : List ℤ) {x : ℝ} (hx : 1 ≤ x) :
    |pval cs x| ≤ absSum cs * x ^ (cs.length - 1) := by
  have hx0 : 0 ≤ x := by linarith
  induction cs with
  | nil => simp [pval, absSum]
  | cons c cs ih =>
    have hc : |(c : ℝ)| = (c.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
    rcases cs with _ | ⟨c', cs⟩
    · simp [pval, absSum, Nat.cast_natAbs]
    · have e1 : (c :: c' :: cs).length - 1 = cs.length + 1 := by simp
      have e2 : (c' :: cs).length - 1 = cs.length := by simp
      rw [e1]
      rw [e2] at ih
      have h1 : |pval (c :: c' :: cs) x| ≤ (c.natAbs : ℝ) + x * |pval (c' :: cs) x| := by
        simp only [pval]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg hx0, hc]
      have h2 : x * |pval (c' :: cs) x| ≤ x * ((absSum (c' :: cs) : ℝ) * x ^ cs.length) :=
        mul_le_mul_of_nonneg_left ih hx0
      have h3 : (1 : ℝ) ≤ x ^ (cs.length + 1) := one_le_pow₀ hx
      have h4 : (c.natAbs : ℝ) ≤ c.natAbs * x ^ (cs.length + 1) := by
        nlinarith [(Nat.cast_nonneg c.natAbs : (0 : ℝ) ≤ c.natAbs)]
      have h5 : x * ((absSum (c' :: cs) : ℝ) * x ^ cs.length) =
          absSum (c' :: cs) * x ^ (cs.length + 1) := by rw [pow_succ]; ring
      have h6 : ((absSum (c :: c' :: cs) : ℕ) : ℝ) = c.natAbs + absSum (c' :: cs) := by
        simp only [absSum]; push_cast; ring
      rw [h6]
      nlinarith

/-- `∑ (length - 1) · n`. -/
def sumDeg : List (List ℤ × ℕ) → ℕ
  | [] => 0
  | q :: qs => (q.1.length - 1) * q.2 + sumDeg qs

/-- `∏ absSum ^ n`. -/
def absProd : List (List ℤ × ℕ) → ℕ
  | [] => 1
  | q :: qs => absSum q.1 ^ q.2 * absProd qs

lemma lhsVal_le_tail (qs : List (List ℤ × ℕ)) {x : ℝ} (hx : 1 ≤ x) :
    lhsVal qs x ≤ absProd qs * x ^ sumDeg qs := by
  induction qs with
  | nil => simp [lhsVal, absProd, sumDeg]
  | cons q qs ih =>
    simp only [lhsVal, absProd, sumDeg]
    push_cast
    have h1 : |pval q.1 x| ^ q.2 ≤ ((absSum q.1 : ℝ) * x ^ (q.1.length - 1)) ^ q.2 :=
      pow_le_pow_left₀ (abs_nonneg _) (abs_pval_le_absSum q.1 hx) _
    calc |pval q.1 x| ^ q.2 * lhsVal qs x
        ≤ ((absSum q.1 : ℝ) * x ^ (q.1.length - 1)) ^ q.2 * (absProd qs * x ^ sumDeg qs) :=
          mul_le_mul h1 ih (lhsVal_nonneg _ _) (by positivity)
      _ = _ := by rw [pow_add, mul_pow, ← pow_mul]; ring

/-! ### Lower bounds for the exponential -/

/-- Repeated squaring with truncation, in fixed point with `PB` binary digits. -/
def sqIter (PB : ℕ) : ℕ → ℕ → ℕ
  | 0, z => z
  | k + 1, z => sqIter PB k (z * z / 2 ^ PB)

lemma sqIter_le (PB : ℕ) : ∀ (k z : ℕ) (y : ℝ), (z : ℝ) / 2 ^ PB ≤ exp y →
    (sqIter PB k z : ℝ) / 2 ^ PB ≤ exp (2 ^ k * y) := by
  intro k
  induction k with
  | zero => intro z y h; simpa [sqIter] using h
  | succ k ih =>
    intro z y h
    simp only [sqIter]
    have h2 : ((z * z / 2 ^ PB : ℕ) : ℝ) / 2 ^ PB ≤ exp (2 * y) := by
      have e1 : ((z * z / 2 ^ PB : ℕ) : ℝ) ≤ (z * z : ℕ) / ((2 ^ PB : ℕ) : ℝ) := Nat.cast_div_le
      push_cast at e1
      have hz : (0 : ℝ) ≤ (z : ℝ) / 2 ^ PB := by positivity
      have e2 : ((z : ℝ) / 2 ^ PB) ^ 2 ≤ exp y ^ 2 := pow_le_pow_left₀ hz h 2
      rw [← exp_nat_mul] at e2
      have e3 : ((z * z / 2 ^ PB : ℕ) : ℝ) / 2 ^ PB ≤ ((z : ℝ) / 2 ^ PB) ^ 2 := by
        rw [div_pow, sq, sq]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_right e1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ PB * 2 ^ PB)
        calc ((z * z / 2 ^ PB : ℕ) : ℝ) * ((2 : ℝ) ^ PB * 2 ^ PB)
            ≤ (z : ℝ) * z / 2 ^ PB * (2 ^ PB * 2 ^ PB) := this
          _ = (z : ℝ) * z * 2 ^ PB := by field_simp
      push_cast at e2
      linarith
    have := ih _ _ h2
    rw [pow_succ, mul_assoc] at *
    simpa [mul_comm, mul_left_comm, mul_assoc] using this

/-- Fixed-point lower bound for `exp (L / D - Rn / Rd)`: `K` squarings of `1 + y / 2^K` with
`PB` binary digits. -/
def expLow (PB K D Rn Rd L : ℕ) : ℕ :=
  sqIter PB K ((2 ^ K * D * Rd + L * Rd - Rn * D) * 2 ^ PB / (2 ^ K * D * Rd))

lemma expLow_le (PB K D Rn Rd L : ℕ) (hD : 0 < D) (hRd : 0 < Rd)
    (hsub : Rn * D ≤ 2 ^ K * D * Rd + L * Rd) :
    (expLow PB K D Rn Rd L : ℝ) / 2 ^ PB ≤ exp ((L : ℝ) / D - (Rn : ℝ) / Rd) := by
  unfold expLow
  have hnumR : ((2 ^ K * D * Rd + L * Rd - Rn * D : ℕ) : ℝ) =
      (2 : ℝ) ^ K * D * Rd + L * Rd - Rn * D := by
    rw [Nat.cast_sub hsub]; push_cast; ring
  set num := 2 ^ K * D * Rd + L * Rd - Rn * D with hnum
  set den := 2 ^ K * D * Rd with hden
  have hdenR : (den : ℝ) = (2 : ℝ) ^ K * D * Rd := by rw [hden]; push_cast; ring
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hRd' : (0 : ℝ) < Rd := by exact_mod_cast hRd
  have hden0 : (0 : ℝ) < den := by rw [hdenR]; positivity
  set y : ℝ := (L : ℝ) / D - (Rn : ℝ) / Rd with hy
  apply le_of_le_of_eq (sqIter_le PB K _ (y / 2 ^ K) ?_)
  · congr 1; field_simp
  · have e1 : (((num * 2 ^ PB / den : ℕ)) : ℝ) ≤ ((num * 2 ^ PB : ℕ) : ℝ) / (den : ℝ) :=
      Nat.cast_div_le
    have e2 := add_one_le_exp (y / 2 ^ K)
    have e3 : ((num * 2 ^ PB : ℕ) : ℝ) / (den : ℝ) = (y / 2 ^ K + 1) * 2 ^ PB := by
      push_cast
      rw [hnumR, hdenR, hy]
      field_simp
      ring
    rw [div_le_iff₀ (by positivity)]
    refine e1.trans ?_
    rw [e3]
    exact mul_le_mul_of_nonneg_right e2 (by positivity)

lemma expLow_pow_le (PB K D Rn Rd N L : ℕ) (hD : 0 < D) (hRd : 0 < Rd)
    (hsub : Rn * D ≤ 2 ^ K * D * Rd + L * Rd) (x : ℝ) (hx : (L : ℝ) / D ≤ x) :
    ((expLow PB K D Rn Rd L ^ N : ℕ) : ℝ) / ((2 ^ (PB * N) : ℕ) : ℝ) ≤
      exp (N * (x - (Rn : ℝ) / Rd)) := by
  have h1 := expLow_le PB K D Rn Rd L hD hRd hsub
  have h2 : exp ((L : ℝ) / D - (Rn : ℝ) / Rd) ≤ exp (x - (Rn : ℝ) / Rd) :=
    exp_le_exp.2 (by linarith)
  have h3 : ((expLow PB K D Rn Rd L : ℝ) / 2 ^ PB) ^ N ≤ exp (x - (Rn : ℝ) / Rd) ^ N :=
    pow_le_pow_left₀ (by positivity) (h1.trans h2) _
  rw [← exp_nat_mul] at h3
  refine le_of_eq_of_le ?_ h3
  rw [div_pow, ← pow_mul]
  push_cast
  rfl

/-! ### The trace inequality -/

/-- The ten auxiliary polynomials (coefficient lists, constant term first) with their
exponents. The weights of the auxiliary function are the exponents divided by `500`. -/
def trQs : List (List ℤ × ℕ) :=
  [([0, 1], 323), ([-1, 1], 309), ([-2, 1], 63), ([1, -3, 1], 138), ([1, -4, 1], 16),
   ([2, -4, 1], 19), ([-1, 6, -5, 1], 27), ([-1, 7, -6, 1], 2), ([-1, 8, -6, 1], 20),
   ([-3, 9, -6, 1], 3)]

/-- Numerator of the lower bound for `exp (500 (x - 87/50))` on a piece starting at `L / 2^16`. -/
def trNum (L : ℕ) : ℕ := expLow 80 12 (2 ^ 16) 87 50 L ^ 500

lemma trNum_le (L : ℕ) (x : ℝ) (hx : (L : ℝ) / ((2 ^ 16 : ℕ) : ℝ) ≤ x) :
    (trNum L : ℝ) / ((2 ^ (80 * 500) : ℕ) : ℝ) ≤ exp (500 * (x - 87 / 50)) := by
  have := expLow_pow_le 80 12 (2 ^ 16) 87 50 500 L (by positivity) (by norm_num)
    (by omega) x hx
  unfold trNum
  convert this using 3 <;> norm_num

set_option maxRecDepth 100000 in
theorem trCheck : checkChain trQs (2 ^ 16) trNum (2 ^ (80 * 500)) 0 trBreaks = true := by
  decide +kernel

theorem trTailCheck :
    absProd trQs * 16 ^ sumDeg trQs * 2 ^ (80 * 500) ≤ trNum (16 * 2 ^ 16) ∧
      sumDeg trQs ≤ 500 * 16 := by
  decide +kernel

/-- **The auxiliary-function inequality.** For every `x ≥ 0`,
`∏_Q |Q(x)| ^ n_Q ≤ exp (500 (x - 87/50))`. -/
theorem trace_pointwise (x : ℝ) (hx : 0 ≤ x) : lhsVal trQs x ≤ exp (500 * (x - 87 / 50)) := by
  by_cases h16 : x ≤ 16
  · have hlen : 2 ≤ trBreaks.length := by decide +kernel
    have ha : trBreaks.head? = some 0 := by decide +kernel
    have hb : trBreaks.getLast? = some (16 * 2 ^ 16) := by decide +kernel
    have := chain_bound_list (qs := trQs) (D := 2 ^ 16) (by positivity) (rhsNum := trNum)
      (rhsDen := 2 ^ (80 * 500)) (s := 0) (by positivity)
      (F := fun x => exp (500 * (x - 87 / 50))) (fun L x hL => trNum_le L x hL) trCheck
      hlen ha hb (x := x) (by simpa using hx) (by push_cast; field_simp; linarith)
    exact this.1
  · push Not at h16
    have hx1 : (1 : ℝ) ≤ x := by linarith
    have hT := lhsVal_le_tail trQs hx1
    obtain ⟨hA, hB⟩ := trTailCheck
    have hSv : sumDeg trQs = 1197 := by decide +kernel
    set S := sumDeg trQs
    set C := absProd trQs
    -- exp (500 (x - R)) ≥ exp (500 (16 - R)) * (x / 16) ^ S
    have hS0 : (0 : ℝ) < S := by
      rw [hSv]; norm_num
    have e1 : (x / 16) ^ S ≤ exp (500 * (x - 16)) := by
      have h1 : x / 16 ≤ 1 + 500 * (x - 16) / S := by
        have hSle : (S : ℝ) ≤ 500 * 16 := by exact_mod_cast hB
        have : (x - 16) / 16 ≤ 500 * (x - 16) / S := by
          rw [div_le_div_iff₀ (by norm_num) hS0]
          have h16' : (0 : ℝ) ≤ x - 16 := by linarith only [h16]
          nlinarith only [mul_le_mul_of_nonneg_left hSle h16']
        linarith only [this]
      have h2 : 1 + 500 * (x - 16) / S ≤ exp (500 * (x - 16) / S) := by
        have := add_one_le_exp (500 * (x - 16) / S); linarith only [this]
      have h3 := pow_le_pow_left₀ (by positivity) (h1.trans h2) S
      rw [← exp_nat_mul] at h3
      rwa [mul_div_cancel₀ _ hS0.ne'] at h3
    have e2 := trNum_le (16 * 2 ^ 16) 16 (by push_cast; norm_num)
    have hA' : (C : ℝ) * 16 ^ S * ((2 ^ (80 * 500) : ℕ) : ℝ) ≤ trNum (16 * 2 ^ 16) := by
      exact_mod_cast hA
    have hden : (0 : ℝ) < ((2 ^ (80 * 500) : ℕ) : ℝ) := by positivity
    have e3 : (C : ℝ) * 16 ^ S ≤ exp (500 * (16 - 87 / 50)) := by
      refine le_trans ?_ e2
      rw [le_div_iff₀ hden]; exact hA'
    have e4 : exp (500 * (x - 87 / 50)) = exp (500 * (16 - 87 / 50)) * exp (500 * (x - 16)) := by
      rw [← exp_add]; ring_nf
    rw [e4]
    calc lhsVal trQs x ≤ C * x ^ S := hT
      _ = (C * 16 ^ S) * (x / 16) ^ S := by rw [div_pow]; field_simp
      _ ≤ exp (500 * (16 - 87 / 50)) * exp (500 * (x - 16)) :=
          mul_le_mul e3 e1 (by positivity) (by positivity)

/-! ### Inequality (3) -/

/-- `t` and `t - 1`, with exponents `6` and `5`. -/
def f1Qs : List (List ℤ × ℕ) := [([0, 1], 6), ([-1, 1], 5)]

lemma f1Num_le_gen (D L : ℕ) (hD : 0 < D) (t : ℝ) (ht : (L : ℝ) / D ≤ t) :
    ((((4 * D + L) * 250000) ^ 40 : ℕ) : ℝ) / (((1343281 * D) ^ 40 : ℕ) : ℝ) ≤
      ((4 + t) * 250000 / 1343281) ^ 40 := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  push_cast
  rw [← div_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : (L : ℝ) ≤ t * D := by rwa [div_le_iff₀ hD'] at ht
  nlinarith

/-- Numerator of the lower bound for `((4 + t) / c²) ^ 40` at `t = L / 2^16`. -/
def f1Num (L : ℕ) : ℕ := ((4 * 2 ^ 16 + L) * 250000) ^ 40

lemma f1Num_le (L : ℕ) (t : ℝ) (ht : (L : ℝ) / ((2 ^ 16 : ℕ) : ℝ) ≤ t) :
    (f1Num L : ℝ) / (((1343281 * 2 ^ 16) ^ 40 : ℕ) : ℝ) ≤ ((4 + t) * 250000 / 1343281) ^ 40 :=
  f1Num_le_gen (2 ^ 16) L (by positivity) t ht

set_option maxRecDepth 100000 in
theorem f1Check : checkChain f1Qs (2 ^ 16) f1Num ((1343281 * 2 ^ 16) ^ 40) 1 f1Breaks = true := by
  decide +kernel

/-- **Inequality (3).** For every `t ≥ 0`, `t ^ 6 |t - 1| ^ 5 < ((4 + t) / c²) ^ 40` with
`c = 1159/500` (so `c² = 1343281/250000`). -/
theorem f1_pointwise (t : ℝ) (ht : 0 ≤ t) :
    t ^ 6 * |t - 1| ^ 5 < ((4 + t) * 250000 / 1343281) ^ 40 := by
  have hl : lhsVal f1Qs t = t ^ 6 * |t - 1| ^ 5 := by
    have e1 : pval [0, 1] t = t := by simp [pval]
    have e2 : pval [-1, 1] t = t - 1 := by simp [pval]; ring
    simp only [lhsVal, f1Qs, e1, e2, abs_of_nonneg ht, mul_one]
  rw [← hl]
  by_cases h16 : t ≤ 16
  · have hlen : 2 ≤ f1Breaks.length := by decide +kernel
    have ha : f1Breaks.head? = some 0 := by decide +kernel
    have hb : f1Breaks.getLast? = some (16 * 2 ^ 16) := by decide +kernel
    have := chain_bound_list (qs := f1Qs) (D := 2 ^ 16) (by positivity) (rhsNum := f1Num)
      (rhsDen := (1343281 * 2 ^ 16) ^ 40) (s := 1) (by positivity)
      (F := fun t => ((4 + t) * 250000 / 1343281) ^ 40) (fun L x hL => f1Num_le L x hL) f1Check
      hlen ha hb (x := t) (by simpa using ht) (by push_cast; field_simp; linarith)
    exact this.2 one_pos
  · push Not at h16
    have hT := lhsVal_le_tail f1Qs (x := t) (by linarith)
    have hC : absProd f1Qs = 32 := by decide
    have hS : sumDeg f1Qs = 11 := by decide
    rw [hC, hS] at hT
    push_cast at hT
    refine lt_of_le_of_lt hT ?_
    have h1 : (t * 250000 / 1343281) ^ 40 ≤ ((4 + t) * 250000 / 1343281) ^ 40 :=
      pow_le_pow_left₀ (by positivity) (by gcongr; linarith) _
    refine lt_of_lt_of_le ?_ h1
    rw [div_pow, mul_pow]
    rw [lt_div_iff₀ (by positivity)]
    have ht29 : (16 : ℝ) ^ 29 ≤ t ^ 29 := pow_le_pow_left₀ (by norm_num) h16.le _
    have key : (32 : ℝ) * 1343281 ^ 40 < 16 ^ 29 * 250000 ^ 40 := by norm_num
    have e : t ^ 40 = t ^ 11 * t ^ 29 := by rw [← pow_add]
    rw [e]
    have ht11 : (0 : ℝ) < t ^ 11 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left ht29 (le_of_lt ht11)]

end BellSkandera
end SolBellFile2

section SolBellFile3

/-!
# Bell–Skandera: Newton's inequalities

For a real polynomial `f` of degree `n` with only real zeros (`f.roots.card = f.natDegree`) and
positive coefficients, `newton` proves
`c_{j-1} c_{j+1} (j+1) (n-j+1) ≤ c_j^2 j (n-j)` for `0 < j < n`, where `c_i = f.coeff i`.
Equivalently the normalized coefficients `c_j / C(n, j)` form a log-concave sequence.

The proof differentiates `j - 1` times (Rolle's theorem keeps the zeros real), reverses the
polynomial (still real-rooted, because the constant term is nonzero) and applies the
Cauchy–Schwarz inequality to the top three coefficients.
-/

namespace BellSkandera

open Polynomial

/-- Rolle: the derivative of a real-rooted real polynomial is real-rooted. -/
lemma roots_derivative_card {p : ℝ[X]} (hp : p.roots.card = p.natDegree) :
    p.derivative.roots.card = p.derivative.natDegree := by
  have h1 := card_roots_le_derivative p
  have h2 := card_roots' p.derivative
  rw [natDegree_derivative] at h2 ⊢
  omega

lemma roots_iterate_derivative_card {p : ℝ[X]} (hp : p.roots.card = p.natDegree) (k : ℕ) :
    (derivative^[k] p).roots.card = (derivative^[k] p).natDegree := by
  induction k with
  | zero => simpa using hp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact roots_derivative_card ih

lemma esymm_cons_succ (a : ℝ) (s : Multiset ℝ) (n : ℕ) :
    (a ::ₘ s).esymm (n + 1) = s.esymm (n + 1) + a * s.esymm n := by
  simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map, Function.comp_def, Multiset.prod_cons]
  rw [Multiset.sum_map_mul_left]

lemma esymm_one_eq_sum (s : Multiset ℝ) : s.esymm 1 = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [Multiset.esymm, Multiset.powersetCard_zero_right]
  | cons a s ih =>
    rw [esymm_cons_succ, ih, Multiset.esymm_zero]; simp [add_comm]

lemma two_esymm_two (s : Multiset ℝ) :
    2 * s.esymm 2 = s.sum ^ 2 - (s.map (· ^ 2)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [Multiset.esymm, Multiset.powersetCard_zero_right]
  | cons a s ih =>
    rw [esymm_cons_succ, esymm_one_eq_sum]
    simp only [Multiset.sum_cons, Multiset.map_cons]
    linear_combination ih

/-- Top-coefficient form of Newton's inequality for a real-rooted polynomial. -/
lemma top_newton {h : ℝ[X]} (hs : h.roots.card = h.natDegree) (hm : 2 ≤ h.natDegree) :
    2 * h.natDegree * (h.coeff h.natDegree * h.coeff (h.natDegree - 2)) ≤
      (h.natDegree - 1 : ℕ) * h.coeff (h.natDegree - 1) ^ 2 := by
  set m := h.natDegree with hmdef
  set s := h.roots with hsdef
  have hprod := C_leadingCoeff_mul_prod_multiset_X_sub_C hs
  have hc : ∀ k ≤ m, h.coeff k = h.leadingCoeff * ((-1) ^ (m - k) * s.esymm (m - k)) := by
    intro k hk
    conv_lhs => rw [← hprod]
    rw [coeff_C_mul, Multiset.prod_X_sub_C_coeff s (by omega), hs]
  have e1 := hc (m - 1) (by omega)
  have e2 := hc (m - 2) (by omega)
  rw [show m - (m - 1) = 1 by omega, esymm_one_eq_sum] at e1
  rw [show m - (m - 2) = 2 by omega] at e2
  have hlc : h.coeff m = h.leadingCoeff := rfl
  rw [e1, e2, hlc]
  have hcs := Multiset.sq_sum_le_card_mul_sum_sq (m := s)
  rw [hs] at hcs
  have h2 := two_esymm_two s
  have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hm1]
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hlc2 : 0 ≤ h.leadingCoeff ^ 2 := sq_nonneg _
  have key : 2 * (m : ℝ) * s.esymm 2 ≤ ((m : ℝ) - 1) * s.sum ^ 2 := by nlinarith
  have := mul_le_mul_of_nonneg_left key hlc2
  nlinarith

/-- Reversing a real-rooted polynomial with nonzero constant term keeps it real-rooted. -/
lemma roots_reverse_card {h : ℝ[X]} (hs : h.roots.card = h.natDegree) (h0 : h.coeff 0 ≠ 0) :
    h.reverse.roots.card = h.reverse.natDegree := by
  have hprod := C_leadingCoeff_mul_prod_multiset_X_sub_C hs
  have hroots : ∀ x ∈ h.roots, x ≠ 0 := by
    intro x hx hx0
    rw [hx0, mem_roots', IsRoot.def, ← coeff_zero_eq_eval_zero] at hx
    exact h0 hx.2
  rw [← splits_iff_card_roots]
  rw [← hprod, reverse_mul_of_domain, reverse_C]
  refine (Splits.C _).mul ?_
  have : ∀ (t : Multiset ℝ), (∀ x ∈ t, x ≠ 0) →
      Splits ((t.map fun a => X - C a).prod.reverse) := by
    intro t
    induction t using Multiset.induction_on with
    | empty => intro _; rw [Multiset.map_zero, Multiset.prod_zero, ← C_1, reverse_C]; exact Splits.C 1
    | cons a t ih =>
      intro ht
      rw [Multiset.map_cons, Multiset.prod_cons, reverse_mul_of_domain]
      refine Splits.mul ?_ (ih fun x hx => ht x (Multiset.mem_cons_of_mem hx))
      have ha : a ≠ 0 := ht a (Multiset.mem_cons_self a t)
      have : (X - C a).reverse = C (-a) * (X - C a⁻¹) := by
        ext n
        rw [coeff_reverse, natDegree_X_sub_C]
        rcases n with _ | _ | n
        · rw [revAt_le (by norm_num)]; simp [coeff_X, coeff_C, ha]
        · rw [revAt_le (by norm_num)]; simp [coeff_X]
        · rw [revAt_eq_self_of_lt (by omega)]
          simp [coeff_X]
      rw [this]
      exact (Splits.C _).mul (Splits.X_sub_C _)
  exact this _ hroots

/-- **Newton's inequalities** for a real-rooted polynomial with positive coefficients. -/
theorem newton {f : ℝ[X]} (hs : f.roots.card = f.natDegree)
    (hpos : ∀ i ≤ f.natDegree, 0 < f.coeff i) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j + 1 ≤ f.natDegree) :
    f.coeff (j - 1) * f.coeff (j + 1) * ((j + 1) * (f.natDegree - j + 1 : ℕ)) ≤
      f.coeff j ^ 2 * (j * (f.natDegree - j : ℕ)) := by
  set n := f.natDegree with hn
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  set h := derivative^[i] f with hh
  have hcoeff : ∀ k, h.coeff k = ((k + i).descFactorial i : ℝ) * f.coeff (k + i) := by
    intro k; rw [hh, coeff_iterate_derivative, nsmul_eq_mul]
  have hdeg : h.natDegree = n - i := by
    apply le_antisymm (natDegree_iterate_derivative f i)
    apply le_natDegree_of_ne_zero
    rw [hcoeff, Nat.sub_add_cancel (by omega)]
    have : (0 : ℝ) < (n.descFactorial i : ℕ) := by
      exact_mod_cast Nat.descFactorial_pos.2 (by omega)
    exact mul_ne_zero this.ne' (hpos n le_rfl).ne'
  have hhs : h.roots.card = h.natDegree := roots_iterate_derivative_card hs i
  have h0 : h.coeff 0 ≠ 0 := by
    rw [hcoeff, zero_add]
    have : (0 : ℝ) < (i.descFactorial i : ℕ) := by
      exact_mod_cast Nat.descFactorial_pos.2 le_rfl
    exact mul_ne_zero this.ne' (hpos i (by omega)).ne'
  set r := h.reverse with hr
  have htrail : h.natTrailingDegree = 0 := natTrailingDegree_eq_zero.2 (Or.inr h0)
  have hrdeg : r.natDegree = n - i := by rw [hr, reverse_natDegree, htrail, hdeg]; simp
  have hrs : r.roots.card = r.natDegree := roots_reverse_card hhs h0
  have hrc : ∀ k ≤ n - i, r.coeff k = h.coeff (n - i - k) := by
    intro k hk
    rw [hr, coeff_reverse, hdeg, revAt_le hk]
  have htop := top_newton hrs (by rw [hrdeg]; omega)
  rw [hrdeg, hrc _ le_rfl, hrc _ (by omega), hrc _ (by omega)] at htop
  rw [show n - i - (n - i) = 0 by omega, show n - i - (n - i - 2) = 2 by omega,
    show n - i - (n - i - 1) = 1 by omega, hcoeff, hcoeff, hcoeff] at htop
  simp only [zero_add] at htop
  -- descending factorials
  have d0 : ((i.descFactorial i : ℕ) : ℝ) = (i.factorial : ℝ) := by
    rw [Nat.descFactorial_self]
  have d1 : (((1 + i).descFactorial i : ℕ) : ℝ) = (i + 1) * (i.factorial : ℝ) := by
    have := Nat.factorial_mul_descFactorial (n := 1 + i) (k := i) (by omega)
    rw [show 1 + i - i = 1 by omega, Nat.factorial_one, one_mul, add_comm,
      Nat.factorial_succ] at this
    rw [add_comm 1 i, this]; push_cast; ring
  have d2 : (((2 + i).descFactorial i : ℕ) : ℝ) = (i + 2) * (i + 1) * (i.factorial : ℝ) / 2 := by
    have := Nat.factorial_mul_descFactorial (n := 2 + i) (k := i) (by omega)
    rw [show 2 + i - i = 2 by omega, show 2 + i = i + 1 + 1 by ring, Nat.factorial_two,
      Nat.factorial_succ (i + 1), Nat.factorial_succ i] at this
    have h' : ((2 * ((i + 1 + 1).descFactorial i) : ℕ) : ℝ) =
        (((i + 1 + 1) * ((i + 1) * i.factorial)) : ℕ) := by rw [this]
    push_cast at h'
    rw [show 2 + i = i + 1 + 1 by ring]
    linarith
  rw [d0, d1, d2] at htop
  have hF : (0 : ℝ) < (i.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos i
  have hcast1 : ((n - (i + 1) + 1 : ℕ) : ℝ) = (n - i : ℕ) := by
    congr 1; omega
  have hcast2 : ((n - i - 1 : ℕ) : ℝ) = (n - (i + 1) : ℕ) := by
    congr 1
  rw [hcast1, ← hcast2]
  simp only [show i + 1 - 1 = i by omega, show i + 1 + 1 = i + 2 by ring] at htop ⊢
  push_cast at htop ⊢
  have hF2 : (0 : ℝ) < (i.factorial : ℝ) ^ 2 := by positivity
  have key : (i.factorial : ℝ) ^ 2 * (f.coeff i * f.coeff (i + 2) * ((i + 1 + 1) * (n - i : ℕ))) ≤
      (i.factorial : ℝ) ^ 2 * (f.coeff (i + 1) ^ 2 * ((i + 1) * (n - i - 1 : ℕ))) := by
    have e1 : (2 : ℝ) * (n - i : ℕ) * (i.factorial * f.coeff i *
        ((i + 2) * (i + 1) * i.factorial / 2 * f.coeff (2 + i))) =
        (i + 1) * ((i.factorial : ℝ) ^ 2 * (f.coeff i * f.coeff (i + 2) * ((i + 1 + 1) *
          (n - i : ℕ)))) := by
      rw [show 2 + i = i + 2 by ring]; ring
    have e2 : ((n - i - 1 : ℕ) : ℝ) * ((i + 1) * i.factorial * f.coeff (1 + i)) ^ 2 =
        (i + 1) * ((i.factorial : ℝ) ^ 2 * (f.coeff (i + 1) ^ 2 * ((i + 1) * (n - i - 1 : ℕ)))) := by
      rw [show 1 + i = i + 1 by ring]; ring
    have := htop
    rw [e1, e2] at this
    exact le_of_mul_le_mul_left this (by positivity)
  exact le_of_mul_le_mul_left key hF2

end BellSkandera
end SolBellFile3

section SolBellFile4

/-!
# Bell–Skandera: real-rooted polynomials with natural number coefficients

* `card_roots_of_real_zeros`: a real polynomial whose complex zeros are real has as many real
  roots as its degree.
* `newton_nat`: Newton's inequalities for a polynomial with natural number coefficients, only
  real zeros and positive coefficients up to its degree.
* `coeff_pos_of_real_zeros`: such a polynomial with constant term `1` has positive coefficients
  up to its degree.
-/

namespace BellSkandera

open Polynomial

/-- A real polynomial whose complex zeros are all real has as many real roots (with
multiplicity) as its degree. -/
theorem card_roots_of_real_zeros : ∀ (d : ℕ) (f : ℝ[X]), f.natDegree = d → f ≠ 0 →
    (∀ z : ℂ, aeval z f = 0 → z.im = 0) → f.roots.card = f.natDegree := by
  intro d
  induction d with
  | zero => intro f hd _ _; rw [hd]; exact Nat.eq_zero_of_le_zero (hd ▸ card_roots' f)
  | succ d ih =>
    intro f hd hf0 hreal
    have hdeg : (f.map (algebraMap ℝ ℂ)).degree ≠ 0 := by
      rw [degree_map, degree_eq_natDegree hf0, hd]; exact_mod_cast Nat.succ_ne_zero d
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hdeg
    have hz' : aeval z f = 0 := by rwa [IsRoot, eval_map_algebraMap] at hz
    have him := hreal z hz'
    have hzre : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
    have hx : f.IsRoot z.re := by
      rw [hzre] at hz'
      have : ((eval z.re f : ℝ) : ℂ) = 0 := by
        rw [← hz', ← Complex.coe_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval]
      exact_mod_cast this
    set g := f /ₘ (X - C z.re)
    have hfg : (X - C z.re) * g = f := mul_divByMonic_eq_iff_isRoot.2 hx
    have hg0 : g ≠ 0 := by rintro hg; rw [hg, mul_zero] at hfg; exact hf0 hfg.symm
    have hgd : g.natDegree = d := by
      have := congrArg natDegree hfg
      rw [natDegree_mul (X_sub_C_ne_zero _) hg0, natDegree_X_sub_C, hd] at this
      omega
    have hgreal : ∀ w : ℂ, aeval w g = 0 → w.im = 0 := by
      intro w hw
      apply hreal w
      rw [← hfg, map_mul, hw, mul_zero]
    have := ih g hgd hg0 hgreal
    rw [← hfg, roots_mul (by rw [hfg]; exact hf0), roots_X_sub_C, Multiset.card_add,
      Multiset.card_singleton, this, natDegree_mul (X_sub_C_ne_zero _) hg0, natDegree_X_sub_C]

/-- **Newton's inequalities** for a polynomial with natural number coefficients, only real
zeros and positive coefficients up to its degree `n`:
`a_{j-1} a_{j+1} (j+1)(n-j+1) ≤ a_j^2 j (n-j)` for `0 < j < n`. -/
theorem newton_nat (f : ℕ[X]) (hreal : ∀ z : ℂ, aeval z f = 0 → z.im = 0)
    (hpos : ∀ i ≤ f.natDegree, 0 < f.coeff i) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j + 1 ≤ f.natDegree) :
    f.coeff (j - 1) * f.coeff (j + 1) * ((j + 1) * (f.natDegree - j + 1)) ≤
      f.coeff j ^ 2 * (j * (f.natDegree - j)) := by
  set g : ℝ[X] := f.map (algebraMap ℕ ℝ)
  have hinj : Function.Injective (algebraMap ℕ ℝ) := Nat.cast_injective
  have hgd : g.natDegree = f.natDegree := natDegree_map_eq_of_injective hinj f
  have hgc : ∀ i, g.coeff i = (f.coeff i : ℝ) := fun i => coeff_map _ i
  have hf0 : f ≠ 0 := by
    intro h; have := hpos 0 (Nat.zero_le _); simp [h] at this
  have hg0 : g ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 hf0
  have hgreal : ∀ z : ℂ, aeval z g = 0 → z.im = 0 := by
    intro z hz; apply hreal z; rwa [aeval_map_algebraMap] at hz
  have hs := card_roots_of_real_zeros _ g rfl hg0 hgreal
  have hgpos : ∀ i ≤ g.natDegree, 0 < g.coeff i := by
    intro i hi; rw [hgc]; exact_mod_cast hpos i (hgd ▸ hi)
  have := newton hs hgpos hj1 (hgd ▸ hj2)
  rw [hgc, hgc, hgc, hgd] at this
  exact_mod_cast this

lemma esymm_nonneg {s : Multiset ℝ} (hs : ∀ x ∈ s, 0 < x) (k : ℕ) : 0 ≤ s.esymm k := by
  induction s using Multiset.induction_on generalizing k with
  | empty => rcases k with _ | k <;> simp [Multiset.esymm, Multiset.powersetCard_zero_right]
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self a s)
    have ih' := fun k => ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx)) k
    rcases k with _ | k
    · simp
    · rw [esymm_cons_succ]; have := ih' k; have := ih' (k + 1); positivity

lemma esymm_pos {s : Multiset ℝ} (hs : ∀ x ∈ s, 0 < x) {k : ℕ} (hk : k ≤ s.card) :
    0 < s.esymm k := by
  induction s using Multiset.induction_on generalizing k with
  | empty => obtain rfl : k = 0 := by simpa using hk
             simp
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ x ∈ s, 0 < x := fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    rcases k with _ | k
    · simp
    · rw [Multiset.card_cons] at hk
      rw [esymm_cons_succ]
      have := esymm_nonneg hs' (k + 1)
      have := ih hs' (k := k) (by omega)
      positivity

/-- A polynomial with natural number coefficients, constant term `1` and only real zeros has
positive coefficients up to its degree. -/
theorem coeff_pos_of_real_zeros (f : ℕ[X]) (h0 : f.coeff 0 = 1)
    (hreal : ∀ z : ℂ, aeval z f = 0 → z.im = 0) : ∀ i ≤ f.natDegree, 0 < f.coeff i := by
  set g : ℝ[X] := f.map (algebraMap ℕ ℝ)
  have hinj : Function.Injective (algebraMap ℕ ℝ) := Nat.cast_injective
  have hgd : g.natDegree = f.natDegree := natDegree_map_eq_of_injective hinj f
  have hgc : ∀ i, g.coeff i = (f.coeff i : ℝ) := fun i => coeff_map _ i
  have hf0 : f ≠ 0 := by intro h; simp [h] at h0
  have hg0 : g ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 hf0
  have hgreal : ∀ z : ℂ, aeval z g = 0 → z.im = 0 := by
    intro z hz; apply hreal z; rwa [aeval_map_algebraMap] at hz
  have hs := card_roots_of_real_zeros _ g rfl hg0 hgreal
  -- the roots are negative
  have hneg : ∀ x ∈ g.roots, 0 < -x := by
    intro x hx
    by_contra hle
    push Not at hle
    have hx0 : 0 ≤ x := by linarith
    have hev : g.eval x = 0 := (mem_roots hg0).1 hx
    rw [eval_eq_sum_range] at hev
    have hterm : ∀ i ∈ Finset.range (g.natDegree + 1), 0 ≤ g.coeff i * x ^ i := by
      intro i _; rw [hgc]; positivity
    have := Finset.single_le_sum hterm (Finset.mem_range.2 (Nat.succ_pos _))
    rw [hgc, h0] at this
    simp at this
    linarith
  set s := g.roots.map (fun x => -x)
  have hspos : ∀ y ∈ s, 0 < y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
    exact hneg x hx
  have hprod := C_leadingCoeff_mul_prod_multiset_X_sub_C hs
  have hprod' : (g.roots.map fun a => X - C a) = s.map fun a => X + C a := by
    rw [Multiset.map_map]; congr 1; funext a; simp [sub_eq_add_neg]
  have hcard : s.card = g.natDegree := by rw [Multiset.card_map, hs]
  have hlc : 0 < g.leadingCoeff := by
    rw [leadingCoeff, hgc]
    rw [hgd]
    exact_mod_cast Nat.pos_of_ne_zero (by
      have := (leadingCoeff_ne_zero.2 hf0); rwa [leadingCoeff] at this)
  intro i hi
  have hc : g.coeff i = g.leadingCoeff * s.esymm (s.card - i) := by
    conv_lhs => rw [← hprod]
    rw [coeff_C_mul, hprod', Multiset.prod_X_add_C_coeff s (by omega)]
  have : 0 < g.coeff i := by
    rw [hc]; exact mul_pos hlc (esymm_pos hspos (by omega))
  rw [hgc] at this
  exact_mod_cast this


end BellSkandera
end SolBellFile4

section SolBellFile5

/-!
# Bell–Skandera: arithmetic of the zeros

Let `f = 1 + a₁ z + ⋯ + a_d z^d` have natural number coefficients and only real zeros, and write
`f = ∏ (1 + λᵢ z)`. The `λᵢ` are the zeros of the monic integer polynomial
`lamPoly f = X^d f(-1/X)`; they are positive reals.

* `coeff_eq_esymm`: `a_j = e_j(λ)`.
* `one_le_abs_prod_aeval`: for an integer polynomial `P` with `P(λᵢ) ≠ 0` for all `i`,
  `|∏ P(λᵢ)| ≥ 1`, because the product is a resultant.
* `trace_bound_of_nonvanishing`: if no `λᵢ` is a zero of the ten auxiliary polynomials, then
  `a₁ ≥ (87/50) d` (the auxiliary function of Smyth's method, certified in `Analytic.lean`).
* `lam_aeval_ne_zero`: if `f` is irreducible over `ℤ`, no `λᵢ` is a zero of a nonzero integer
  polynomial of degree less than `d`.
-/

namespace BellSkandera

open Polynomial Finset

/-! ### The reversed polynomial -/

/-- `lamZ P = X ^ deg P · P(-1/X)`, coefficient by coefficient. -/
noncomputable def lamZ (P : ℤ[X]) : ℤ[X] :=
  ∑ j ∈ range (P.natDegree + 1), C ((-1) ^ j * P.coeff j) * X ^ (P.natDegree - j)

lemma lamZ_coeff (P : ℤ[X]) (k : ℕ) :
    (lamZ P).coeff k =
      if k ≤ P.natDegree then (-1) ^ (P.natDegree - k) * P.coeff (P.natDegree - k) else 0 := by
  unfold lamZ
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  split_ifs with hk
  · rw [Finset.sum_eq_single (P.natDegree - k)]
    · split_ifs with h
      · rfl
      · omega
    · intro j hj hne
      rw [mem_range] at hj
      simp only [show k ≠ P.natDegree - j by omega, ↓reduceIte]
    · intro h; exact absurd (mem_range.2 (by omega)) h
  · apply Finset.sum_eq_zero
    intro j hj
    simp only [show k ≠ P.natDegree - j by omega, ↓reduceIte]

lemma natDegree_lamZ_le (P : ℤ[X]) : (lamZ P).natDegree ≤ P.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [lamZ_coeff]
  simp only [show ¬ k ≤ P.natDegree by omega, ↓reduceIte]

lemma lamZ_ne_zero {P : ℤ[X]} (hP : P ≠ 0) : lamZ P ≠ 0 := by
  intro h
  have := lamZ_coeff P 0
  simp only [h, coeff_zero, Nat.zero_le, ↓reduceIte, Nat.sub_zero] at this
  have hl : P.coeff P.natDegree ≠ 0 := by
    have := leadingCoeff_ne_zero.2 hP; rwa [leadingCoeff] at this
  have : (-1 : ℤ) ^ P.natDegree * P.coeff P.natDegree ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) hl
  omega

lemma aeval_lamZ {K : Type*} [Field K] (P : ℤ[X]) {y : K} (hy : y ≠ 0) :
    aeval y (lamZ P) = y ^ P.natDegree * aeval (-1 / y) P := by
  unfold lamZ
  rw [map_sum, aeval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ P.natDegree := by rw [mem_range] at hj; omega
  rw [map_mul, aeval_C, map_pow, aeval_X, zsmul_eq_mul]
  simp only [algebraMap_int_eq, eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one]
  rw [div_pow, neg_one_pow_eq_pow_mod_two (R := K)]
  have e : y ^ P.natDegree = y ^ (P.natDegree - j) * y ^ j := by
    rw [← pow_add]; congr 1; omega
  rw [e]
  have hyj : y ^ j ≠ 0 := pow_ne_zero _ hy
  rw [neg_one_pow_eq_pow_mod_two (R := K)]
  field_simp

/-! ### The polynomial of the `λᵢ` -/

/-- The integer polynomial with the same coefficients as `f`. -/
noncomputable abbrev toZ (f : ℕ[X]) : ℤ[X] := f.map (algebraMap ℕ ℤ)

/-- `lamPoly f = X ^ d f(-1/X)`; its zeros are the `λᵢ` with `f = ∏ (1 + λᵢ z)`. -/
noncomputable def lamPoly (f : ℕ[X]) : ℤ[X] := lamZ (toZ f)

lemma natDegree_toZ (f : ℕ[X]) : (toZ f).natDegree = f.natDegree :=
  natDegree_map_eq_of_injective (fun a b h => by exact_mod_cast h) f

lemma coeff_toZ (f : ℕ[X]) (j : ℕ) : (toZ f).coeff j = (f.coeff j : ℤ) := by
  simp [toZ, coeff_map]

lemma lamPoly_coeff (f : ℕ[X]) {j : ℕ} (hj : j ≤ f.natDegree) :
    (lamPoly f).coeff (f.natDegree - j) = (-1) ^ j * (f.coeff j : ℤ) := by
  rw [lamPoly, lamZ_coeff, natDegree_toZ]
  simp only [show f.natDegree - j ≤ f.natDegree by omega, ↓reduceIte, coeff_toZ,
    show f.natDegree - (f.natDegree - j) = j by omega]

lemma lamPoly_monic (f : ℕ[X]) (h0 : f.coeff 0 = 1) : (lamPoly f).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one f.natDegree
  · have := natDegree_lamZ_le (toZ f); rwa [natDegree_toZ] at this
  · have := lamPoly_coeff f (Nat.zero_le _)
    rw [Nat.sub_zero, h0] at this; simpa using this

lemma natDegree_lamPoly (f : ℕ[X]) (h0 : f.coeff 0 = 1) :
    (lamPoly f).natDegree = f.natDegree := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · have := natDegree_lamZ_le (toZ f); rwa [natDegree_toZ] at this
  · have := lamPoly_coeff f (Nat.zero_le _)
    rw [Nat.sub_zero, h0] at this; simp [this]

lemma aeval_lamPoly {K : Type*} [Field K] (f : ℕ[X]) {y : K} (hy : y ≠ 0) :
    aeval y (lamPoly f) = y ^ f.natDegree * aeval (-1 / y) f := by
  rw [lamPoly, aeval_lamZ _ hy, natDegree_toZ, aeval_map_algebraMap]

/-- A polynomial with natural number coefficients and constant term `1` is at least `1` on
`[0, ∞)`. -/
lemma one_le_aeval_of_nonneg (f : ℕ[X]) (h0 : f.coeff 0 = 1) {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ aeval x f := by
  rw [aeval_eq_sum_range]
  have hterm : ∀ i ∈ range (f.natDegree + 1), (0 : ℝ) ≤ f.coeff i • x ^ i := by
    intro i _; rw [nsmul_eq_mul]; positivity
  have := Finset.single_le_sum hterm (mem_range.2 (Nat.succ_pos _))
  simpa [h0] using this

/-! ### The zeros `λᵢ` -/

/-- `lamPoly f` over the reals. -/
noncomputable abbrev lamR (f : ℕ[X]) : ℝ[X] := (lamPoly f).map (algebraMap ℤ ℝ)

/-- The hypotheses on `f` used throughout: constant term `1` and only real zeros. -/
structure Good (f : ℕ[X]) : Prop where
  coeff_zero : f.coeff 0 = 1
  real : ∀ z : ℂ, aeval z f = 0 → z.im = 0

lemma Good.ne_zero {f : ℕ[X]} (hf : Good f) : f ≠ 0 := by
  intro h; have := hf.coeff_zero; simp [h] at this

lemma Good.leading_ne_zero {f : ℕ[X]} (hf : Good f) : f.coeff f.natDegree ≠ 0 := by
  have := leadingCoeff_ne_zero.2 hf.ne_zero; rwa [leadingCoeff] at this

lemma lamPoly_coeff_zero (f : ℕ[X]) :
    (lamPoly f).coeff 0 = (-1) ^ f.natDegree * (f.coeff f.natDegree : ℤ) := by
  have := lamPoly_coeff f (le_refl f.natDegree)
  rwa [Nat.sub_self] at this

lemma lam_root_ne_zero {K : Type*} [Field K] [CharZero K] {f : ℕ[X]} (hf : Good f) {y : K}
    (hy : aeval y (lamPoly f) = 0) : y ≠ 0 := by
  rintro rfl
  rw [← coeff_zero_eq_aeval_zero', lamPoly_coeff_zero] at hy
  have h1 : ((-1 : ℤ) ^ f.natDegree * (f.coeff f.natDegree : ℤ) : K) ≠ 0 := by
    push_cast
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast hf.leading_ne_zero)
  exact h1 (by simpa using hy)

lemma lamR_real_zeros {f : ℕ[X]} (hf : Good f) :
    ∀ z : ℂ, aeval z (lamR f) = 0 → z.im = 0 := by
  intro z hz
  rw [aeval_map_algebraMap] at hz
  have hz0 := lam_root_ne_zero hf hz
  rw [aeval_lamPoly f hz0] at hz
  have h2 : aeval (-1 / z) f = 0 := by
    rcases mul_eq_zero.1 hz with h | h
    · exact absurd h (pow_ne_zero _ hz0)
    · exact h
  have him := hf.real _ h2
  have hw : -1 / z = (((-1 / z).re : ℝ) : ℂ) := Complex.ext rfl (by simp [him])
  have : z = -1 / (((-1 / z).re : ℝ) : ℂ) := by
    rw [← hw]; field_simp
  rw [this]
  simp [Complex.div_im]

lemma lamR_monic {f : ℕ[X]} (hf : Good f) : (lamR f).Monic :=
  (lamPoly_monic f hf.coeff_zero).map _

lemma natDegree_lamR {f : ℕ[X]} (hf : Good f) : (lamR f).natDegree = f.natDegree := by
  rw [(lamPoly_monic f hf.coeff_zero).natDegree_map, natDegree_lamPoly f hf.coeff_zero]

lemma card_lamR_roots {f : ℕ[X]} (hf : Good f) :
    (lamR f).roots.card = f.natDegree := by
  rw [card_roots_of_real_zeros _ (lamR f) rfl (lamR_monic hf).ne_zero (lamR_real_zeros hf),
    natDegree_lamR hf]

lemma lamR_roots_pos {f : ℕ[X]} (hf : Good f) : ∀ x ∈ (lamR f).roots, 0 < x := by
  intro x hx
  have hx' : aeval x (lamPoly f) = 0 := by
    have := (mem_roots (lamR_monic hf).ne_zero).1 hx
    rwa [IsRoot, eval_map_algebraMap] at this
  have hx0 := lam_root_ne_zero hf hx'
  rw [aeval_lamPoly f hx0] at hx'
  have h2 : aeval (-1 / x) f = 0 := by
    rcases mul_eq_zero.1 hx' with h | h
    · exact absurd h (pow_ne_zero _ hx0)
    · exact h
  by_contra hneg
  push Not at hneg
  have hlt : x < 0 := lt_of_le_of_ne hneg hx0
  have : 0 ≤ -1 / x := by
    rw [div_nonneg_iff]; right; constructor <;> linarith
  have := one_le_aeval_of_nonneg f hf.coeff_zero this
  linarith

lemma lamR_eq_prod {f : ℕ[X]} (hf : Good f) :
    ((lamR f).roots.map fun a => X - C a).prod = lamR f := by
  have h := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (by rw [card_lamR_roots hf, natDegree_lamR hf] : (lamR f).roots.card = (lamR f).natDegree)
  rwa [(lamR_monic hf).leadingCoeff, C_1, one_mul] at h

/-- **Vieta.** `a_j = e_j(λ)`. -/
theorem coeff_eq_esymm {f : ℕ[X]} (hf : Good f) {j : ℕ} (hj : j ≤ f.natDegree) :
    (f.coeff j : ℝ) = (lamR f).roots.esymm j := by
  have h1 : (lamR f).coeff (f.natDegree - j) = (-1) ^ j * (f.coeff j : ℝ) := by
    rw [coeff_map, lamPoly_coeff f hj]; simp
  have h2 := Multiset.prod_X_sub_C_coeff (lamR f).roots
    (k := f.natDegree - j) (by rw [card_lamR_roots hf]; omega)
  rw [lamR_eq_prod hf, card_lamR_roots hf, h1,
    show f.natDegree - (f.natDegree - j) = j by omega] at h2
  have hs : ((-1 : ℝ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have := congrArg (fun t => (-1 : ℝ) ^ j * t) h2
  rw [← mul_assoc, ← mul_assoc, ← sq, hs, one_mul, one_mul] at this
  exact this

/-- `a₁ = ∑ λᵢ`. -/
theorem coeff_one_eq_sum {f : ℕ[X]} (hf : Good f) (hd : 1 ≤ f.natDegree) :
    (f.coeff 1 : ℝ) = (lamR f).roots.sum := by
  rw [coeff_eq_esymm hf hd, esymm_one_eq_sum]

/-- `f(1) = ∏ (1 + λᵢ)`. -/
theorem eval_one_eq_prod {f : ℕ[X]} (hf : Good f) :
    aeval (1 : ℝ) f = ((lamR f).roots.map fun x => 1 + x).prod := by
  have hP := lamR_eq_prod hf
  have hc := card_lamR_roots hf
  set s := (lamR f).roots with hs
  have h1 := aeval_lamPoly (K := ℝ) f (y := -1) (by norm_num)
  have h2 : aeval (-1 : ℝ) (lamPoly f) = (s.map fun x => -1 - x).prod := by
    rw [← eval_map_algebraMap]
    change eval (-1) (lamR f) = _
    rw [← hP, eval_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun x _ => ?_
    simp
  have h3 : (s.map fun x => -1 - x).prod = (-1) ^ f.natDegree * (s.map fun x => 1 + x).prod := by
    rw [← hc]
    have : ∀ x : ℝ, -1 - x = -1 * (1 + x) := fun x => by ring
    simp only [this, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]
  rw [h2, h3, show (-1 : ℝ) / (-1) = 1 by norm_num] at h1
  have hs' : ((-1 : ℝ) ^ f.natDegree) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact (mul_left_cancel₀ hs' h1).symm

/-- `a_d = ∏ λᵢ`. -/
theorem coeff_natDegree_eq_prod {f : ℕ[X]} (hf : Good f) :
    (f.coeff f.natDegree : ℝ) = (lamR f).roots.prod := by
  have hP := lamR_eq_prod hf
  have hc := card_lamR_roots hf
  set s := (lamR f).roots with hs
  have h1 : (lamR f).eval 0 = (-1) ^ f.natDegree * (f.coeff f.natDegree : ℝ) := by
    rw [← coeff_zero_eq_eval_zero, coeff_map, lamPoly_coeff_zero]; simp
  have h2 : (lamR f).eval 0 = (-1) ^ f.natDegree * s.prod := by
    rw [← hP, eval_multiset_prod, Multiset.map_map, ← hc]
    have : (s.map (eval 0 ∘ fun a => X - C a)) = s.map (fun x => -1 * x) := by
      refine Multiset.map_congr rfl fun x _ => ?_
      simp
    rw [this, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
      Multiset.map_id']
  rw [h1] at h2
  have hs' : ((-1 : ℝ) ^ f.natDegree) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact mul_left_cancel₀ hs' h2

/-! ### Products over the zeros are integers -/

/-- `∏ P(λᵢ)` is the resultant of `lamPoly f` and `P`. -/
theorem prod_aeval_eq_resultant {f : ℕ[X]} (hf : Good f) (P : ℤ[X]) :
    ((lamR f).roots.map fun x => aeval x P).prod =
      ((resultant (lamPoly f) P (lamPoly f).natDegree P.natDegree : ℤ) : ℝ) := by
  have hs : (lamR f).Splits := by
    rw [splits_iff_card_roots, card_lamR_roots hf, natDegree_lamR hf]
  have h := resultant_eq_prod_eval (lamR f) (P.map (algebraMap ℤ ℝ)) P.natDegree
    (natDegree_map_le) hs
  rw [(lamR_monic hf).leadingCoeff, one_pow, one_mul,
    (lamPoly_monic f hf.coeff_zero).natDegree_map, resultant_map_map] at h
  rw [algebraMap_int_eq, eq_intCast] at h
  rw [h]
  congr 1
  refine Multiset.map_congr rfl fun x _ => ?_
  rw [aeval_def, eval₂_eq_eval_map]
  rfl

/-- If no `λᵢ` is a zero of the integer polynomial `P`, then `|∏ P(λᵢ)| ≥ 1`. -/
theorem one_le_abs_prod_aeval {f : ℕ[X]} (hf : Good f) (P : ℤ[X])
    (hP : ∀ x ∈ (lamR f).roots, aeval x P ≠ 0) :
    1 ≤ |((lamR f).roots.map fun x => aeval x P).prod| := by
  rw [prod_aeval_eq_resultant hf P]
  have hne : ((lamR f).roots.map fun x => aeval x P).prod ≠ 0 := by
    apply Multiset.prod_ne_zero
    intro h
    obtain ⟨x, hx, h0⟩ := Multiset.mem_map.1 h
    exact hP x hx h0
  rw [prod_aeval_eq_resultant hf P] at hne
  have hz : resultant (lamPoly f) P (lamPoly f).natDegree P.natDegree ≠ 0 := by
    intro h; apply hne; rw [h]; simp
  have : (1 : ℝ) ≤ |((resultant (lamPoly f) P (lamPoly f).natDegree P.natDegree : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hz
  exact this

/-! ### The trace bound -/

/-- The integer polynomial with coefficient list `cs`. -/
noncomputable def toPoly : List ℤ → ℤ[X]
  | [] => 0
  | c :: cs => C c + X * toPoly cs

lemma aeval_toPoly (cs : List ℤ) (x : ℝ) : aeval x (toPoly cs) = pval cs x := by
  induction cs with
  | nil => simp [toPoly, pval]
  | cons c cs ih => simp [toPoly, pval, ih]

lemma coeff_toPoly (cs : List ℤ) (k : ℕ) : (toPoly cs).coeff k = cs.getD k 0 := by
  induction cs generalizing k with
  | nil => simp [toPoly]
  | cons c cs ih =>
    rcases k with _ | k
    · simp [toPoly]
    · simp only [toPoly, coeff_add, coeff_C, coeff_X_mul, ih]
      simp

lemma natDegree_toPoly_le (cs : List ℤ) : (toPoly cs).natDegree ≤ cs.length - 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_toPoly, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  rfl

lemma abs_multiset_prod_map (s : Multiset ℝ) (g : ℝ → ℝ) :
    |(s.map g).prod| = (s.map fun x => |g x|).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [abs_mul, ih]

/-- `∏_Q |∏ᵢ Q(λᵢ)| ^ n_Q`. -/
noncomputable def prodQ (s : Multiset ℝ) : List (List ℤ × ℕ) → ℝ
  | [] => 1
  | q :: qs => |(s.map (pval q.1)).prod| ^ q.2 * prodQ s qs

lemma prod_lhsVal (s : Multiset ℝ) (qs : List (List ℤ × ℕ)) :
    (s.map (lhsVal qs)).prod = prodQ s qs := by
  induction qs with
  | nil => simp [lhsVal, prodQ]
  | cons q qs ih =>
    simp only [lhsVal, prodQ]
    rw [Multiset.prod_map_mul, Multiset.prod_map_pow, ih]
    congr 2
    exact (abs_multiset_prod_map s _).symm

lemma one_le_prodQ (s : Multiset ℝ) (qs : List (List ℤ × ℕ))
    (h : ∀ q ∈ qs, 1 ≤ |(s.map (pval q.1)).prod|) : 1 ≤ prodQ s qs := by
  induction qs with
  | nil => simp [prodQ]
  | cons q qs ih =>
    simp only [prodQ]
    have h1 := one_le_pow₀ (n := q.2) (h q (List.mem_cons_self))
    have h2 := ih (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))
    nlinarith

/-- **Trace bound from the auxiliary function.** If `s` is a multiset of positive reals and
`|∏_{x ∈ s} Q(x)| ≥ 1` for each of the ten auxiliary polynomials `Q`, then
`∑ s ≥ (87/50) · #s`. -/
theorem trace_ineq (s : Multiset ℝ) (hpos : ∀ x ∈ s, 0 < x)
    (h : ∀ q ∈ trQs, 1 ≤ |(s.map (pval q.1)).prod|) :
    87 * (s.card : ℝ) ≤ 50 * s.sum := by
  have h1 := one_le_prodQ s trQs h
  rw [← prod_lhsVal] at h1
  have h2 : (s.map (lhsVal trQs)).prod ≤ (s.map fun x => Real.exp (500 * (x - 87 / 50))).prod :=
    Multiset.prod_map_le_prod_map₀ _ _ (fun x _ => lhsVal_nonneg _ _)
      (fun x hx => trace_pointwise x (hpos x hx).le)
  have he : (s.map fun x => Real.exp (500 * (x - 87 / 50))).prod =
      Real.exp ((s.map fun x => 500 * (x - 87 / 50)).sum) := by
    rw [Real.exp_multiset_sum, Multiset.map_map]; rfl
  rw [he] at h2
  have h3 : (s.map fun x => 500 * (x - 87 / 50)).sum = 500 * (s.sum - 87 / 50 * s.card) := by
    rw [Multiset.sum_map_mul_left, Multiset.sum_map_sub, Multiset.map_const', Multiset.sum_replicate,
      Multiset.map_id']
    simp [nsmul_eq_mul]; ring
  rw [h3] at h2
  have h4 : 1 ≤ Real.exp (500 * (s.sum - 87 / 50 * s.card)) := h1.trans h2
  have h5 := Real.add_one_le_exp (500 * (s.sum - 87 / 50 * s.card))
  by_contra hc
  push Not at hc
  have : 500 * (s.sum - 87 / 50 * s.card) < 0 := by linarith
  have : Real.exp (500 * (s.sum - 87 / 50 * s.card)) < 1 := by
    simpa using Real.exp_lt_exp.2 this
  linarith

lemma trQs_spec : ∀ q ∈ trQs, toPoly q.1 ≠ 0 ∧ (toPoly q.1).natDegree ≤ 3 := by
  intro q hq
  have hlen : q.1.length ≤ 4 ∧ q.1.getD (q.1.length - 1) 0 = 1 := by
    simp only [trQs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨fun h0 => ?_, (natDegree_toPoly_le _).trans (by omega)⟩
  have := coeff_toPoly q.1 (q.1.length - 1)
  rw [h0, coeff_zero, hlen.2] at this
  exact absurd this (by norm_num)

/-- **Trace bound for the zeros.** If none of the `λᵢ` is a zero of one of the ten auxiliary
polynomials, then `50 a₁ ≥ 87 d`. -/
theorem trace_bound_of_nonvanishing {f : ℕ[X]} (hf : Good f) (hd : 1 ≤ f.natDegree)
    (hne : ∀ q ∈ trQs, ∀ x ∈ (lamR f).roots, aeval x (toPoly q.1) ≠ 0) :
    87 * f.natDegree ≤ 50 * f.coeff 1 := by
  have h := trace_ineq (lamR f).roots (lamR_roots_pos hf) (fun q hq => by
    have := one_le_abs_prod_aeval hf (toPoly q.1) (hne q hq)
    simpa [aeval_toPoly] using this)
  rw [card_lamR_roots hf, ← coeff_one_eq_sum hf hd] at h
  exact_mod_cast h

/-! ### Nonvanishing from irreducibility -/

lemma isPrimitive_toZ {f : ℕ[X]} (hf : Good f) : (toZ f).IsPrimitive := by
  intro c hc
  rw [C_dvd_iff_dvd_coeff] at hc
  have := hc 0
  rw [coeff_toZ, hf.coeff_zero] at this
  exact isUnit_of_dvd_one (by exact_mod_cast this)

/-- If `f` is irreducible over `ℤ`, then no real zero of `f` is a zero of a nonzero integer
polynomial of smaller degree. -/
theorem aeval_ne_zero_of_irreducible {f : ℕ[X]} (hf : Good f) (hirr : Irreducible (toZ f))
    {P : ℤ[X]} (hP : P ≠ 0) (hdeg : P.natDegree < f.natDegree) {r : ℝ}
    (hr : aeval r f = 0) : aeval r P ≠ 0 := by
  have hq : Irreducible ((toZ f).map (algebraMap ℤ ℚ)) :=
    (isPrimitive_toZ hf).irreducible_iff_irreducible_map_fraction_map.1 hirr
  have hndvd : ¬ (toZ f).map (algebraMap ℤ ℚ) ∣ P.map (algebraMap ℤ ℚ) := by
    intro hdvd
    have hP' : P.map (algebraMap ℤ ℚ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 hP
    have := natDegree_le_of_dvd hdvd hP'
    rw [natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int,
      natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int, natDegree_toZ] at this
    omega
  obtain ⟨a, b, hab⟩ := (hq.coprime_iff_not_dvd).2 hndvd
  intro hP0
  have := congrArg (aeval r) hab
  rw [map_add, map_mul, map_mul, map_one, aeval_map_algebraMap, aeval_map_algebraMap,
    aeval_map_algebraMap, hr, hP0, mul_zero, mul_zero, add_zero] at this
  exact zero_ne_one this

/-- Under irreducibility, no `λᵢ` is a zero of a nonzero integer polynomial of smaller degree. -/
theorem lam_aeval_ne_zero {f : ℕ[X]} (hf : Good f) (hirr : Irreducible (toZ f))
    {Q : ℤ[X]} (hQ : Q ≠ 0) (hdeg : Q.natDegree < f.natDegree) :
    ∀ x ∈ (lamR f).roots, aeval x Q ≠ 0 := by
  intro x hx hQx
  have hx' : aeval x (lamPoly f) = 0 := by
    have := (mem_roots (lamR_monic hf).ne_zero).1 hx
    rwa [IsRoot, eval_map_algebraMap] at this
  have hx0 := lam_root_ne_zero hf hx'
  rw [aeval_lamPoly f hx0] at hx'
  have hr : aeval (-1 / x) f = 0 := by
    rcases mul_eq_zero.1 hx' with h | h
    · exact absurd h (pow_ne_zero _ hx0)
    · exact h
  have hr0 : (-1 / x) ≠ 0 := by
    rw [div_ne_zero_iff]; exact ⟨by norm_num, hx0⟩
  apply aeval_ne_zero_of_irreducible hf hirr (lamZ_ne_zero hQ)
    ((natDegree_lamZ_le Q).trans_lt hdeg) hr
  rw [aeval_lamZ Q hr0, show -1 / (-1 / x) = x by field_simp, hQx, mul_zero]

end BellSkandera
end SolBellFile5

section SolBellFile6

/-!
# Bell–Skandera: complexes, joins and the Kruskal–Katona criterion

A finite simplicial complex is modelled as a finite family `K : Finset (Finset ℕ)` closed under
taking subsets (the empty face is then automatically a member as soon as `K` is nonempty).
`Realizable a` says that some complex has exactly `a j` faces of cardinality `j` for every `j`.

* `realizable_join`: realizable sequences are closed under convolution (joins on disjoint
  vertex sets).
* `minShadow h n`: the least size of the shadow of a family of `n` distinct `h`-subsets of `ℕ`.
* `realizable_of_minShadow_le`: the Kruskal–Katona sufficiency direction. If `a 0 = 1`, `a` has
  finite support and `minShadow (j+1) (a (j+1)) ≤ a j` for every `j`, then `a` is realizable.
  This uses Mathlib's `Finset.kruskal_katona` for colex initial segments.
* Upper bounds for `minShadow`: subadditivity, the complete family and the cone
  construction (`minShadowOn` is the same minimum over families inside `range N`).
-/

namespace BellSkandera

open Finset
open scoped FinsetFamily

/-- `K` is a finite simplicial complex on the vertex set `ℕ`: a finite family of finite sets that
is closed under subsets. -/
def IsComplex (K : Finset (Finset ℕ)) : Prop := ∀ s ∈ K, ∀ t ⊆ s, t ∈ K

/-- The sequence `a` is the face-number sequence (empty face included, index = cardinality) of a
finite simplicial complex. -/
def Realizable (a : ℕ → ℕ) : Prop :=
  ∃ K : Finset (Finset ℕ), IsComplex K ∧ ∀ j, #{s ∈ K | #s = j} = a j

/-! ### Joins -/

/-- Shift a finite set of naturals by `M`. -/
def shiftSet (M : ℕ) (t : Finset ℕ) : Finset ℕ := t.map (addLeftEmbedding M)

lemma mem_shiftSet {M : ℕ} {t : Finset ℕ} {x : ℕ} : x ∈ shiftSet M t ↔ M ≤ x ∧ x - M ∈ t := by
  simp only [shiftSet, mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩; simp [hy]
  · rintro ⟨h1, h2⟩; exact ⟨x - M, h2, by simp; omega⟩

lemma card_shiftSet (M : ℕ) (t : Finset ℕ) : #(shiftSet M t) = #t := by simp [shiftSet]

lemma shiftSet_injective (M : ℕ) : Function.Injective (shiftSet M) := by
  intro s t h; exact Finset.map_injective _ h

/-- Any finite family of finite sets of naturals lies inside `range M` for some `M`. -/
lemma exists_bound (K : Finset (Finset ℕ)) : ∃ M, ∀ s ∈ K, ∀ x ∈ s, x < M := by
  refine ⟨(K.sup id).sup id + 1, fun s hs x hx => ?_⟩
  have h1 : s ≤ K.sup id := Finset.le_sup (f := id) hs
  have h2 : x ≤ (K.sup id).sup id := Finset.le_sup (f := id) (h1 hx)
  exact Nat.lt_succ_of_le h2

theorem realizable_join {a b : ℕ → ℕ} (ha : Realizable a) (hb : Realizable b) :
    Realizable (fun j => ∑ x ∈ Finset.antidiagonal j, a x.1 * b x.2) := by
  obtain ⟨K₁, hK₁, ha⟩ := ha
  obtain ⟨K₂, hK₂, hb⟩ := hb
  obtain ⟨M, hM⟩ := exists_bound K₁
  let F : Finset ℕ × Finset ℕ → Finset ℕ := fun p => p.1 ∪ shiftSet M p.2
  have hdisj : ∀ s ∈ K₁, ∀ t : Finset ℕ, Disjoint s (shiftSet M t) := by
    intro s hs t
    rw [Finset.disjoint_left]
    intro x hx hx'
    have := hM s hs x hx
    have := (mem_shiftSet.1 hx').1
    omega
  -- recover the two parts
  have hpart1 : ∀ s ∈ K₁, ∀ t, (F (s, t)).filter (· < M) = s := by
    intro s hs t
    ext x
    simp only [F, mem_filter, mem_union, mem_shiftSet]
    constructor
    · rintro ⟨h | h, hx⟩
      · exact h
      · omega
    · intro hx; exact ⟨Or.inl hx, hM s hs x hx⟩
  have hpart2 : ∀ s ∈ K₁, ∀ t, (F (s, t)).filter (fun x => M ≤ x) = shiftSet M t := by
    intro s hs t
    ext x
    simp only [F, mem_filter, mem_union]
    constructor
    · rintro ⟨h | h, hx⟩
      · have := hM s hs x h; omega
      · exact h
    · intro hx; exact ⟨Or.inr hx, (mem_shiftSet.1 hx).1⟩
  have hinj : Set.InjOn F (K₁ ×ˢ K₂ : Finset _) := by
    rintro ⟨s, t⟩ hst ⟨s', t'⟩ hst' heq
    simp only [mem_coe, mem_product] at hst hst'
    have h1 := hpart1 s hst.1 t
    have h1' := hpart1 s' hst'.1 t'
    have h2 := hpart2 s hst.1 t
    have h2' := hpart2 s' hst'.1 t'
    rw [heq] at h1 h2
    rw [h1] at h1'
    rw [h2] at h2'
    exact Prod.ext h1' (shiftSet_injective M h2')
  refine ⟨(K₁ ×ˢ K₂).image F, ?_, ?_⟩
  · -- closed under subsets
    intro u hu v hv
    simp only [mem_image, mem_product] at hu ⊢
    obtain ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩ := hu
    refine ⟨(v.filter (· < M), (v.filter (fun x => M ≤ x)).image (fun x => x - M)), ⟨?_, ?_⟩, ?_⟩
    · apply hK₁ s hs
      intro x hx
      simp only [mem_filter] at hx
      have := hv hx.1
      simp only [F, mem_union, mem_shiftSet] at this
      rcases this with h | h
      · exact h
      · omega
    · apply hK₂ t ht
      intro x hx
      simp only [mem_image, mem_filter] at hx
      obtain ⟨y, ⟨hy, hMy⟩, rfl⟩ := hx
      have := hv hy
      simp only [F, mem_union, mem_shiftSet] at this
      rcases this with h | h
      · have := hM s hs y h; omega
      · exact h.2
    · ext x
      simp only [F, mem_union, mem_filter, mem_shiftSet, mem_image]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hMx, y, ⟨hy, hMy⟩, hyx⟩)
        · exact hx
        · have : y = x := by omega
          rw [← this]; exact hy
      · intro hx
        by_cases h : x < M
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨by omega, x, ⟨hx, by omega⟩, rfl⟩
  · intro j
    rw [Finset.filter_image, Finset.card_image_of_injOn (hinj.mono (by
      intro p hp; simp only [coe_filter] at hp; exact hp.1))]
    have hcardF : ∀ p ∈ K₁ ×ˢ K₂, #(F p) = #p.1 + #p.2 := by
      rintro ⟨s, t⟩ hp
      simp only [mem_product] at hp
      simp only [F]
      rw [card_union_of_disjoint (hdisj s hp.1 t), card_shiftSet]
    rw [Finset.filter_congr (p := fun p => #(F p) = j) (q := fun p => #p.1 + #p.2 = j)
      (fun p hp => by rw [hcardF p hp])]
    have hset : (K₁ ×ˢ K₂).filter (fun p => #p.1 + #p.2 = j) =
        (antidiagonal j).biUnion
          (fun x => K₁.filter (fun s => #s = x.1) ×ˢ K₂.filter (fun t => #t = x.2)) := by
      ext ⟨s, t⟩
      simp only [mem_filter, mem_product, mem_biUnion, mem_antidiagonal]
      constructor
      · rintro ⟨⟨hs, ht⟩, h⟩; exact ⟨(#s, #t), h, ⟨hs, rfl⟩, ⟨ht, rfl⟩⟩
      · rintro ⟨x, hx, ⟨hs, h1⟩, ⟨ht, h2⟩⟩; exact ⟨⟨hs, ht⟩, by rw [h1, h2]; exact hx⟩
    rw [hset, card_biUnion]
    · apply sum_congr rfl
      intro x _
      rw [card_product, ha, hb]
    · intro x _ y _ hxy
      rw [Function.onFun, Finset.disjoint_left]
      rintro ⟨s, t⟩ h1 h2
      simp only [mem_product, mem_filter] at h1 h2
      apply hxy
      exact Prod.ext (h1.1.2.symm.trans h2.1.2) (h1.2.2.symm.trans h2.2.2)

/-! ### Minimal shadows -/

/-- The possible shadow sizes of families of `n` distinct `h`-subsets of `range N`. -/
def shadowSizesOn (N h n : ℕ) : Set ℕ :=
  {m | ∃ A : Finset (Finset ℕ), A ⊆ powersetCard h (range N) ∧ #A = n ∧ #(∂ A) = m}

/-- The least shadow size of a family of `n` distinct `h`-subsets of `range N`
(junk value `0` when `n > N.choose h`). -/
noncomputable def minShadowOn (N h n : ℕ) : ℕ := sInf (shadowSizesOn N h n)

/-- The least shadow size of a family of `n` distinct `h`-element sets of naturals
(junk value `0` if there is no such family, i.e. `h = 0` and `n ≥ 2`). -/
noncomputable def minShadow (h n : ℕ) : ℕ := sInf {m | ∃ N, m ∈ shadowSizesOn N h n}

lemma minShadowOn_le {N h : ℕ} {A : Finset (Finset ℕ)} (hA : A ⊆ powersetCard h (range N)) :
    minShadowOn N h #A ≤ #(∂ A) :=
  Nat.sInf_le ⟨A, hA, rfl, rfl⟩

lemma minShadow_le {N h : ℕ} {A : Finset (Finset ℕ)} (hA : A ⊆ powersetCard h (range N)) :
    minShadow h #A ≤ #(∂ A) :=
  Nat.sInf_le ⟨N, A, hA, rfl, rfl⟩

lemma shadowSizesOn_nonempty {N h n : ℕ} (hn : n ≤ N.choose h) :
    (shadowSizesOn N h n).Nonempty := by
  obtain ⟨A, hA, hcard⟩ := exists_subset_card_eq (s := powersetCard h (range N)) (n := n)
    (by rw [card_powersetCard, card_range]; exact hn)
  exact ⟨_, A, hA, hcard, rfl⟩

lemma exists_minShadowOn {N h n : ℕ} (hn : n ≤ N.choose h) :
    ∃ A : Finset (Finset ℕ), A ⊆ powersetCard h (range N) ∧ #A = n ∧
      #(∂ A) = minShadowOn N h n :=
  Nat.sInf_mem (shadowSizesOn_nonempty hn)

lemma minShadow_le_minShadowOn {N h n : ℕ} (hn : n ≤ N.choose h) :
    minShadow h n ≤ minShadowOn N h n := by
  obtain ⟨A, hA, rfl, h2⟩ := exists_minShadowOn hn
  rw [← h2]; exact minShadow_le hA

lemma le_choose_add (n h : ℕ) (hh : 1 ≤ h) : n ≤ (n + h).choose h := by
  induction h, hh using Nat.le_induction with
  | base => simp
  | succ h hh ih =>
    rw [show n + (h + 1) = (n + h) + 1 by ring, Nat.choose_succ_succ]
    omega

lemma exists_minShadow {h n : ℕ} (hh : 1 ≤ h) :
    ∃ N, ∃ A : Finset (Finset ℕ), A ⊆ powersetCard h (range N) ∧ #A = n ∧
      #(∂ A) = minShadow h n := by
  have hne : {m | ∃ N, m ∈ shadowSizesOn N h n}.Nonempty := by
    obtain ⟨m, hm⟩ := shadowSizesOn_nonempty (le_choose_add n h hh)
    exact ⟨m, _, hm⟩
  obtain ⟨N, A, hA, h1, h2⟩ := Nat.sInf_mem hne
  exact ⟨N, A, hA, h1, h2⟩

/-! ### Transport to `Fin N` and the Kruskal–Katona sufficiency direction -/

lemma shadow_map_mapEmbedding {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α ↪ β)
    (𝒜 : Finset (Finset α)) :
    ∂ (𝒜.map (mapEmbedding f).toEmbedding) = (∂ 𝒜).map (mapEmbedding f).toEmbedding := by
  ext t
  simp only [mem_shadow_iff, mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply]
  constructor
  · rintro ⟨s, ⟨s₀, hs₀, rfl⟩, a, ha, rfl⟩
    obtain ⟨b, hb, rfl⟩ := mem_map.1 ha
    exact ⟨s₀.erase b, ⟨s₀, hs₀, b, hb, rfl⟩, by rw [map_erase]⟩
  · rintro ⟨u, ⟨s₀, hs₀, b, hb, rfl⟩, rfl⟩
    exact ⟨s₀.map f, ⟨s₀, hs₀, rfl⟩, f b, mem_map_of_mem f hb, by rw [map_erase]⟩

/-- Colex initial segments of every admissible size exist. -/
lemma exists_isInitSeg (N r n : ℕ) (hn : n ≤ N.choose r) :
    ∃ C : Finset (Finset (Fin N)), Colex.IsInitSeg C r ∧ #C = n := by
  induction n with
  | zero => exact ⟨∅, Colex.isInitSeg_empty, rfl⟩
  | succ n ih =>
    obtain ⟨C, hC, hcard⟩ := ih (by omega)
    have hlt : #C < #(powersetCard r (univ : Finset (Fin N))) := by
      rw [card_powersetCard, card_univ, Fintype.card_fin]; omega
    have hsub : C ⊆ powersetCard r univ := by
      intro s hs; rw [mem_powersetCard]; exact ⟨subset_univ _, hC.1 hs⟩
    have hne : (powersetCard r (univ : Finset (Fin N)) \ C).Nonempty := by
      rw [nonempty_iff_ne_empty, Ne, sdiff_eq_empty_iff_subset]
      intro h
      exact absurd (card_le_card h) (not_le.2 hlt)
    obtain ⟨t, ht, htmin⟩ := exists_min_image _ toColex hne
    rw [mem_sdiff, mem_powersetCard] at ht
    refine ⟨insert t C, ⟨?_, ?_⟩, ?_⟩
    · intro s hs
      rw [coe_insert, Set.mem_insert_iff] at hs
      rcases hs with rfl | hs
      · exact ht.1.2
      · exact hC.1 hs
    · intro s u hs hu
      rw [mem_insert] at hs ⊢
      rcases hs with rfl | hs
      · by_contra hcon
        push Not at hcon
        have := htmin u (by rw [mem_sdiff, mem_powersetCard]; exact ⟨⟨subset_univ _, hu.2⟩, hcon.2⟩)
        exact absurd hu.1 (not_lt.2 this)
      · exact Or.inr (hC.2 hs hu)
    · rw [card_insert_of_notMem ht.2, hcard]

/-- Pull back a family of subsets of `range N` to a family of subsets of `Fin N`. -/
lemma exists_fin_preimage {N h : ℕ} {A : Finset (Finset ℕ)} (hA : A ⊆ powersetCard h (range N)) :
    ∃ A' : Finset (Finset (Fin N)), A'.map (mapEmbedding Fin.valEmbedding).toEmbedding = A ∧
      ((A' : Set (Finset (Fin N))).Sized h) := by
  classical
  refine ⟨A.image (fun s => univ.filter (fun i : Fin N => (i : ℕ) ∈ s)), ?_, ?_⟩
  · have key : ∀ s ∈ A, (univ.filter (fun i : Fin N => (i : ℕ) ∈ s)).map Fin.valEmbedding = s := by
      intro s hs
      have hs' := mem_powersetCard.1 (hA hs)
      ext x
      simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hx
        have := mem_range.1 (hs'.1 hx)
        exact ⟨⟨x, this⟩, hx, rfl⟩
    ext s
    simp only [mem_map, mem_image, RelEmbedding.coe_toEmbedding, mapEmbedding_apply]
    constructor
    · rintro ⟨_, ⟨s₀, hs₀, rfl⟩, rfl⟩; rw [key s₀ hs₀]; exact hs₀
    · intro hs; exact ⟨_, ⟨s, hs, rfl⟩, key s hs⟩
  · intro s hs
    simp only [coe_image, Set.mem_image, mem_coe] at hs
    obtain ⟨s₀, hs₀, rfl⟩ := hs
    have hs' := mem_powersetCard.1 (hA hs₀)
    rw [← hs'.2]
    have : (univ.filter (fun i : Fin N => (i : ℕ) ∈ s₀)).map Fin.valEmbedding = s₀ := by
      ext x
      simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hx
        exact ⟨⟨x, mem_range.1 (hs'.1 hx)⟩, hx, rfl⟩
    conv_rhs => rw [← this]
    rw [card_map]

/-- **Kruskal–Katona, sufficiency.** A finitely supported sequence with `a 0 = 1` whose adjacent
terms satisfy `minShadow (j+1) (a (j+1)) ≤ a j` is the face-number sequence of a complex. -/
theorem realizable_of_minShadow_le (a : ℕ → ℕ) (h0 : a 0 = 1) (D : ℕ)
    (hD : ∀ j, D < j → a j = 0) (hsh : ∀ j, minShadow (j + 1) (a (j + 1)) ≤ a j) :
    Realizable a := by
  classical
  have hex := fun j : ℕ => exists_minShadow (h := j + 1) (n := a (j + 1)) (by omega)
  choose Nf Af hAf hAcard hAsh using hex
  set N := (∑ j ∈ range (D + 1), Nf j) + 1 with hN
  have hNf : ∀ j, j ≤ D → Nf j ≤ N := by
    intro j hj
    have : Nf j ≤ ∑ j ∈ range (D + 1), Nf j :=
      single_le_sum (f := Nf) (fun _ _ => Nat.zero_le _) (mem_range.2 (Nat.lt_succ_of_le hj))
    rw [hN]; omega
  have hAN : ∀ j, j ≤ D → Af j ⊆ powersetCard (j + 1) (range N) := by
    intro j hj
    exact (hAf j).trans (powersetCard_mono (range_subset_range.2 (hNf j hj)))
  have hle : ∀ j, a j ≤ N.choose j := by
    intro j
    rcases j with _ | j
    · simp [h0]
    · by_cases hj : j + 1 ≤ D
      · rw [← hAcard j]
        have := card_le_card (hAN j (by omega))
        rwa [card_powersetCard, card_range] at this
      · rw [hD (j + 1) (by omega)]; exact Nat.zero_le _
  have hC := fun j => exists_isInitSeg N j (a j) (hle j)
  choose C hCinit hCcard using hC
  -- the shadow of each level lies in the previous level
  have hstep : ∀ j, ∂ (C (j + 1)) ⊆ C j := by
    intro j
    by_cases hj : j + 1 ≤ D
    · obtain ⟨A', hA'map, hA'sized⟩ := exists_fin_preimage (hAN j (by omega))
      have hcardA' : #A' = a (j + 1) := by
        rw [← hAcard j, ← hA'map, card_map]
      have hshA' : #(∂ A') = minShadow (j + 1) (a (j + 1)) := by
        rw [← hAsh j, ← hA'map, shadow_map_mapEmbedding, card_map]
      have hkk := kruskal_katona hA'sized (by rw [hCcard, hcardA']) (hCinit (j + 1))
      have hseg : Colex.IsInitSeg (∂ (C (j + 1))) j := by
        simpa using (hCinit (j + 1)).shadow
      rcases hseg.total (hCinit j) with h | h
      · exact h
      · have h1 : #(C j) ≤ #(∂ (C (j + 1))) := card_le_card h
        have h2 : #(∂ (C (j + 1))) ≤ #(C j) := by
          rw [hCcard j]; exact hkk.trans (hshA' ▸ hsh j)
        exact (eq_of_subset_of_card_le h h2).symm ▸ subset_refl _
    · have : C (j + 1) = ∅ := by
        rw [← card_eq_zero, hCcard, hD (j + 1) (by omega)]
      rw [this, shadow_empty]; exact empty_subset _
  -- downward closure inside the levels
  have hdown : ∀ m j (s t : Finset (Fin N)), s ∈ C j → t ⊆ s → #s - #t = m → t ∈ C #t := by
    intro m
    induction m with
    | zero =>
      intro j s t hs hts hm
      have hst : t = s := eq_of_subset_of_card_le hts (by omega)
      subst hst
      rw [(hCinit j).1 hs]; exact hs
    | succ m ih =>
      intro j s t hs hts hm
      have hssub : t ⊂ s := by
        refine ssubset_of_subset_of_ne hts ?_
        rintro rfl; omega
      obtain ⟨x, hxs, hxt⟩ := exists_of_ssubset hssub
      have hsj := (hCinit j).1 hs
      have hj : 1 ≤ j := by
        rw [← hsj]; exact card_pos.2 ⟨x, hxs⟩
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have hu : s.erase x ∈ C j' := hstep j' (erase_mem_shadow hs hxs)
      refine ih j' (s.erase x) t hu ?_ ?_
      · intro y hy
        exact mem_erase.2 ⟨fun h => hxt (h ▸ hy), hts hy⟩
      · rw [card_erase_of_mem hxs]; omega
  set K' : Finset (Finset (Fin N)) := (range (D + 1)).biUnion C with hK'
  have hmemK' : ∀ s, s ∈ K' ↔ #s ≤ D ∧ s ∈ C #s := by
    intro s
    rw [hK', mem_biUnion]
    constructor
    · rintro ⟨j, hj, hs⟩
      have := (hCinit j).1 hs
      rw [this]; exact ⟨by rw [mem_range] at hj; omega, hs⟩
    · rintro ⟨h1, h2⟩; exact ⟨#s, mem_range.2 (by omega), h2⟩
  let E := (mapEmbedding (Fin.valEmbedding (n := N))).toEmbedding
  refine ⟨K'.map E, ?_, ?_⟩
  · intro s hs t hts
    rw [mem_map] at hs
    obtain ⟨s', hs', rfl⟩ := hs
    rw [hmemK'] at hs'
    -- pull back `t`
    set t' : Finset (Fin N) := s'.filter (fun i => (i : ℕ) ∈ t) with ht'
    have htt' : t'.map Fin.valEmbedding = t := by
      ext x
      simp only [ht', mem_map, mem_filter, Fin.valEmbedding_apply]
      constructor
      · rintro ⟨i, ⟨_, hi⟩, rfl⟩; exact hi
      · intro hx
        have := hts hx
        simp only [E, RelEmbedding.coe_toEmbedding, mapEmbedding_apply, mem_map,
          Fin.valEmbedding_apply] at this
        obtain ⟨i, hi, rfl⟩ := this
        exact ⟨i, ⟨hi, hx⟩, rfl⟩
    have ht's : t' ⊆ s' := filter_subset _ _
    have hmem := hdown _ _ s' t' hs'.2 ht's rfl
    rw [mem_map]
    refine ⟨t', (hmemK' t').2 ⟨(card_le_card ht's).trans hs'.1, hmem⟩, ?_⟩
    simp only [E, RelEmbedding.coe_toEmbedding, mapEmbedding_apply]; exact htt'
  · intro j
    have hfilt : (K'.map E).filter (fun s => #s = j) = (K'.filter (fun s => #s = j)).map E := by
      rw [filter_map]
      congr 1
      apply filter_congr
      intro s _
      simp [E]
    rw [hfilt, card_map]
    by_cases hj : j ≤ D
    · have : K'.filter (fun s => #s = j) = C j := by
        ext s
        rw [mem_filter, hmemK']
        constructor
        · rintro ⟨⟨_, h⟩, rfl⟩; exact h
        · intro hs
          have := (hCinit j).1 hs
          exact ⟨⟨by omega, this ▸ hs⟩, this⟩
      rw [this, hCcard]
    · rw [hD j (by omega)]
      rw [card_eq_zero, filter_eq_empty_iff]
      intro s hs
      have := ((hmemK' s).1 hs).1
      omega

/-! ### Upper bounds for minimal shadows -/

lemma shadow_powersetCard_subset (h : ℕ) (S : Finset ℕ) :
    ∂ (powersetCard (h + 1) S) ⊆ powersetCard h S := by
  intro t ht
  rw [mem_shadow_iff] at ht
  obtain ⟨s, hs, a, ha, rfl⟩ := ht
  rw [mem_powersetCard] at hs ⊢
  exact ⟨(erase_subset _ _).trans hs.1, by rw [card_erase_of_mem ha, hs.2]; rfl⟩

lemma minShadowOn_complete (N h : ℕ) :
    minShadowOn N (h + 1) (N.choose (h + 1)) ≤ N.choose h := by
  have := minShadowOn_le (subset_refl (powersetCard (h + 1) (range N)))
  rw [card_powersetCard, card_range] at this
  refine this.trans ?_
  have := card_le_card (shadow_powersetCard_subset h (range N))
  rwa [card_powersetCard, card_range] at this

lemma minShadowOn_le_of_le {N N' h n : ℕ} (hNN : N ≤ N') (hn : n ≤ N.choose h) :
    minShadowOn N' h n ≤ minShadowOn N h n := by
  obtain ⟨A, hA, rfl, h2⟩ := exists_minShadowOn hn
  rw [← h2]
  exact minShadowOn_le (hA.trans (powersetCard_mono (range_subset_range.2 hNN)))

/-- The cone construction: all `(h+1)`-subsets of `range N`, together with the sets `G ∪ {N}`
for a family `G` of `u` subsets of size `h` of `range N`. -/
lemma minShadowOn_cone {N h u : ℕ} (hu : u ≤ N.choose h) :
    minShadowOn (N + 1) (h + 1) (N.choose (h + 1) + u) ≤ N.choose h + minShadowOn N h u := by
  obtain ⟨G, hG, hGcard, hGsh⟩ := exists_minShadowOn hu
  have hNG : ∀ g ∈ G, N ∉ g := by
    intro g hg hN
    have := (mem_powersetCard.1 (hG hg)).1 hN
    simp at this
  have hNG' : ∀ g ∈ ∂ G, N ∉ g := by
    intro g hg hN
    obtain ⟨s, hs, hgs⟩ := exists_subset_of_mem_shadow hg
    exact hNG s hs (hgs hN)
  set F := powersetCard (h + 1) (range N) ∪ G.image (insert N) with hF
  have hinj : Set.InjOn (insert N) (G : Set (Finset ℕ)) := by
    intro g hg g' hg' heq
    have h1 := congrArg (fun s => s.erase N) heq
    rwa [erase_insert (hNG g hg), erase_insert (hNG g' hg')] at h1
  have hdisj : Disjoint (powersetCard (h + 1) (range N)) (G.image (insert N)) := by
    rw [disjoint_left]
    intro s hs hs'
    obtain ⟨g, _, rfl⟩ := mem_image.1 hs'
    have := (mem_powersetCard.1 hs).1 (mem_insert_self N g)
    simp at this
  have hFsub : F ⊆ powersetCard (h + 1) (range (N + 1)) := by
    intro s hs
    rw [hF, mem_union] at hs
    rcases hs with hs | hs
    · exact powersetCard_mono (range_subset_range.2 (Nat.le_succ N)) hs
    · obtain ⟨g, hg, rfl⟩ := mem_image.1 hs
      have hg' := mem_powersetCard.1 (hG hg)
      rw [mem_powersetCard]
      refine ⟨?_, by rw [card_insert_of_notMem (hNG g hg), hg'.2]⟩
      intro x hx
      rw [mem_insert] at hx
      rcases hx with rfl | hx
      · simp
      · have := mem_range.1 (hg'.1 hx); rw [mem_range]; omega
  have hFcard : #F = N.choose (h + 1) + u := by
    rw [hF, card_union_of_disjoint hdisj, card_powersetCard, card_range,
      card_image_of_injOn hinj, hGcard]
  have hshF : ∂ F ⊆ powersetCard h (range N) ∪ (∂ G).image (insert N) := by
    intro t ht
    rw [mem_shadow_iff] at ht
    obtain ⟨s, hs, a, ha, rfl⟩ := ht
    rw [hF, mem_union] at hs
    rcases hs with hs | hs
    · exact mem_union_left _ (shadow_powersetCard_subset h _ (erase_mem_shadow hs ha))
    · obtain ⟨g, hg, rfl⟩ := mem_image.1 hs
      by_cases haN : a = N
      · subst haN
        rw [erase_insert (hNG g hg)]
        exact mem_union_left _ (hG hg)
      · have hag : a ∈ g := by
          rw [mem_insert] at ha; tauto
        rw [erase_insert_of_ne (Ne.symm haN)]
        exact mem_union_right _ (mem_image.2 ⟨g.erase a, erase_mem_shadow hg hag, rfl⟩)
  calc minShadowOn (N + 1) (h + 1) (N.choose (h + 1) + u)
      = minShadowOn (N + 1) (h + 1) #F := by rw [hFcard]
    _ ≤ #(∂ F) := minShadowOn_le hFsub
    _ ≤ #(powersetCard h (range N) ∪ (∂ G).image (insert N)) := card_le_card hshF
    _ ≤ #(powersetCard h (range N)) + #((∂ G).image (insert N)) := card_union_le _ _
    _ ≤ N.choose h + #(∂ G) := by
      rw [card_powersetCard, card_range]; exact Nat.add_le_add_left card_image_le _
    _ = N.choose h + minShadowOn N h u := by rw [hGsh]

/-- Vertex-disjoint unions: the minimal shadow is subadditive. -/
lemma minShadow_add {h : ℕ} (hh : 1 ≤ h) (n₁ n₂ : ℕ) :
    minShadow h (n₁ + n₂) ≤ minShadow h n₁ + minShadow h n₂ := by
  obtain ⟨N₁, A₁, hA₁, hc₁, hs₁⟩ := exists_minShadow (n := n₁) hh
  obtain ⟨N₂, A₂, hA₂, hc₂, hs₂⟩ := exists_minShadow (n := n₂) hh
  let E := (mapEmbedding (addLeftEmbedding N₁)).toEmbedding
  set A₂' := A₂.map E with hA₂'
  have hA₂'sub : A₂' ⊆ powersetCard h (range (N₁ + N₂)) := by
    intro s hs
    rw [hA₂', mem_map] at hs
    obtain ⟨s₀, hs₀, rfl⟩ := hs
    have := mem_powersetCard.1 (hA₂ hs₀)
    rw [mem_powersetCard]
    simp only [E, RelEmbedding.coe_toEmbedding, mapEmbedding_apply, card_map]
    refine ⟨?_, this.2⟩
    intro x hx
    rw [mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have := mem_range.1 (this.1 hy)
    simp only [addLeftEmbedding_apply, mem_range]; omega
  have hA₁sub : A₁ ⊆ powersetCard h (range (N₁ + N₂)) :=
    hA₁.trans (powersetCard_mono (range_subset_range.2 (Nat.le_add_right _ _)))
  have hdisj : Disjoint A₁ A₂' := by
    rw [disjoint_left]
    intro s hs hs'
    have h1 := mem_powersetCard.1 (hA₁ hs)
    have h2 := mem_powersetCard.1 (hA₂'sub hs')
    obtain ⟨x, hx⟩ : s.Nonempty := card_pos.1 (by omega)
    rw [hA₂', mem_map] at hs'
    obtain ⟨s₀, _, rfl⟩ := hs'
    simp only [E, RelEmbedding.coe_toEmbedding, mapEmbedding_apply] at hx h1
    rw [mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    have := mem_range.1 (h1.1 (mem_map_of_mem _ ‹y ∈ s₀›))
    simp at this
  have hcard : #(A₁ ∪ A₂') = n₁ + n₂ := by
    rw [card_union_of_disjoint hdisj, hA₂', card_map, hc₁, hc₂]
  calc minShadow h (n₁ + n₂) = minShadow h #(A₁ ∪ A₂') := by rw [hcard]
    _ ≤ #(∂ (A₁ ∪ A₂')) := minShadow_le (union_subset hA₁sub hA₂'sub)
    _ ≤ #(∂ A₁ ∪ ∂ A₂') := by
      apply card_le_card
      intro t ht
      rw [mem_shadow_iff] at ht
      obtain ⟨s, hs, a, ha, rfl⟩ := ht
      rcases mem_union.1 hs with hs | hs
      · exact mem_union_left _ (erase_mem_shadow hs ha)
      · exact mem_union_right _ (erase_mem_shadow hs ha)
    _ ≤ #(∂ A₁) + #(∂ A₂') := card_union_le _ _
    _ = minShadow h n₁ + minShadow h n₂ := by
      rw [hs₁, hA₂', shadow_map_mapEmbedding, card_map, hs₂]

lemma minShadow_zero (h : ℕ) : minShadow h 0 = 0 := by
  have := minShadow_le (h := h) (N := 0) (A := ∅) (empty_subset _)
  simpa using this

lemma minShadow_mul {h : ℕ} (hh : 1 ≤ h) (t n : ℕ) :
    minShadow h (t * n) ≤ t * minShadow h n := by
  induction t with
  | zero => simp [minShadow_zero]
  | succ t ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact (minShadow_add hh _ _).trans (Nat.add_le_add_right ih _)

end BellSkandera
end SolBellFile6

section SolBellFile7

/-!
# Bell–Skandera: reduction to irreducible polynomials

`realizable_of_irreducible`: if every `f` with natural number coefficients, constant term `1`,
only real zeros and `toZ f` irreducible over `ℤ` is realizable, then every such `f` is. A
factor `U` of `toZ f` normalized to `U(0) = 1` has only negative real zeros, hence natural
number coefficients, and products of realizable polynomials are realizable (joins).
-/

namespace BellSkandera

open Polynomial Finset

lemma coeff_nonneg_of_prod {s : Multiset ℝ[X]} (hs : ∀ p ∈ s, ∀ k, 0 ≤ p.coeff k) (k : ℕ) :
    0 ≤ s.prod.coeff k := by
  induction s using Multiset.induction_on generalizing k with
  | empty => rw [Multiset.prod_zero, coeff_one]; split_ifs <;> norm_num
  | cons p s ih =>
    rw [Multiset.prod_cons, coeff_mul]
    exact Finset.sum_nonneg fun x _ =>
      mul_nonneg (hs p (Multiset.mem_cons_self p s) _)
        (ih (fun q hq => hs q (Multiset.mem_cons_of_mem hq)) _)

/-- A factor of `toZ f` with constant term `1` has nonnegative coefficients. -/
lemma coeff_nonneg_of_dvd {f : ℕ[X]} (hf : Good f) {P : ℤ[X]} (hP : P ∣ toZ f)
    (hP0 : P.coeff 0 = 1) (k : ℕ) : 0 ≤ P.coeff k := by
  set Q : ℝ[X] := P.map (algebraMap ℤ ℝ) with hQ
  have hQne : Q ≠ 0 := by
    intro h; have := congrArg (coeff · 0) h
    simp [hQ, hP0] at this
  have hroot : ∀ {K : Type} [Field K] [CharZero K] (z : K),
      aeval z P = 0 → aeval z f = 0 := by
    intro K _ _ z hz
    obtain ⟨W, hW⟩ := hP
    have : aeval z (toZ f) = 0 := by rw [hW, map_mul, hz, zero_mul]
    rwa [aeval_map_algebraMap] at this
  have hreal : ∀ z : ℂ, aeval z Q = 0 → z.im = 0 := by
    intro z hz; rw [hQ, aeval_map_algebraMap] at hz; exact hf.real z (hroot z hz)
  have hcard := card_roots_of_real_zeros _ Q rfl hQne hreal
  have hneg : ∀ r ∈ Q.roots, r < 0 := by
    intro r hr
    have h1 : aeval r P = 0 := by
      have := (mem_roots hQne).1 hr
      rwa [IsRoot, hQ, eval_map_algebraMap] at this
    have h2 := hroot r h1
    by_contra hc
    have := one_le_aeval_of_nonneg f hf.coeff_zero (not_lt.1 hc)
    linarith
  have hprod := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  set s := Q.roots
  -- the constant term gives the sign of the leading coefficient
  have hc0 : Q.leadingCoeff * (s.map fun a => -a).prod = 1 := by
    have := congrArg (coeff · 0) hprod
    simp only [coeff_C_mul] at this
    rw [show Q.coeff 0 = 1 by simp [hQ, hP0], coeff_zero_eq_eval_zero, eval_multiset_prod,
      Multiset.map_map] at this
    simpa [Function.comp_def] using this
  have hpos : 0 < (s.map fun a => -a).prod :=
    Multiset.prod_pos (fun x hx => by
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx; have := hneg a ha; linarith)
  have hlc : 0 < Q.leadingCoeff := by
    by_contra h; push Not at h; nlinarith
  have hnn : 0 ≤ (s.map fun a => X - C a).prod.coeff k := by
    apply coeff_nonneg_of_prod
    intro p hp j
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hp
    have := hneg a ha
    rw [coeff_sub, coeff_X, coeff_C]
    split_ifs <;> linarith
  have : (0 : ℝ) ≤ Q.coeff k := by
    rw [← hprod, coeff_C_mul]; exact mul_nonneg hlc.le hnn
  rw [hQ, coeff_map, algebraMap_int_eq, eq_intCast] at this
  exact_mod_cast this

/-- The natural number polynomial with the same coefficients as `P`. -/
noncomputable def toN (P : ℤ[X]) : ℕ[X] :=
  ∑ k ∈ range (P.natDegree + 1), C (P.coeff k).toNat * X ^ k

lemma toZ_toN {P : ℤ[X]} (hP : ∀ k, 0 ≤ P.coeff k) : toZ (toN P) = P := by
  ext k
  rw [coeff_toZ, toN, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hk : k ≤ P.natDegree
  · rw [Finset.sum_eq_single k (fun j _ hne => by simp [Ne.symm hne])
      (fun h => absurd (mem_range.2 (by omega)) h)]
    simp [Int.toNat_of_nonneg (hP k)]
  · rw [Finset.sum_eq_zero (fun j hj => by
      rw [mem_range] at hj; simp [show k ≠ j by omega])]
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]; rfl

lemma toZ_injective : Function.Injective toZ :=
  map_injective _ (fun a b h => by exact_mod_cast h)

lemma realizable_one_of_natDegree_zero {f : ℕ[X]} (hf : Good f) (hd : f.natDegree = 0) :
    Realizable fun j => f.coeff j :=
  realizable_of_minShadow_le _ hf.coeff_zero 0 (fun j hj => coeff_eq_zero_of_natDegree_lt
    (by omega)) (fun j => by
      rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < j + 1), minShadow_zero]
      exact Nat.zero_le _)

/-- **Reduction to irreducible polynomials.** -/
theorem realizable_of_irreducible
    (H : ∀ f : ℕ[X], Good f → Irreducible (toZ f) → Realizable fun j => f.coeff j) :
    ∀ f : ℕ[X], Good f → Realizable fun j => f.coeff j := by
  intro f
  induction hd : f.natDegree using Nat.strong_induction_on generalizing f with
  | _ d ih =>
  intro hf
  by_cases hu : IsUnit (toZ f)
  · apply realizable_one_of_natDegree_zero hf
    rw [← natDegree_toZ]; exact natDegree_eq_zero_of_isUnit hu
  by_cases hirr : Irreducible (toZ f)
  · exact H f hf hirr
  obtain ⟨U, V, hUV, hU, hV⟩ : ∃ U V, toZ f = U * V ∧ ¬ IsUnit U ∧ ¬ IsUnit V := by
    rw [irreducible_iff] at hirr
    push Not at hirr
    obtain ⟨U, V, hUV, hU, hV⟩ := hirr hu
    exact ⟨U, V, hUV, hU, hV⟩
  have h0 : U.coeff 0 * V.coeff 0 = 1 := by
    have := congrArg (coeff · 0) hUV
    simp only [coeff_toZ, hf.coeff_zero, mul_coeff_zero] at this
    exact_mod_cast this.symm
  set e := U.coeff 0 with he
  have he2 : e * e = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h0 with h | h <;> rw [h] <;> norm_num
  have hve : V.coeff 0 = e := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h0 with h | h <;> rw [h] at h0 ⊢ <;> omega
  set U' := C e * U
  set V' := C e * V
  have hUV' : toZ f = U' * V' := by
    rw [hUV]
    calc U * V = C (e * e) * (U * V) := by rw [he2, C_1, one_mul]
      _ = U' * V' := by rw [C_mul]; ring
  have hU0 : U'.coeff 0 = 1 := by rw [coeff_C_mul, ← he, he2]
  have hV0 : V'.coeff 0 = 1 := by rw [coeff_C_mul, hve, he2]
  have hUn := coeff_nonneg_of_dvd hf ⟨V', hUV'⟩ hU0
  have hVn := coeff_nonneg_of_dvd hf ⟨U', by rw [hUV', mul_comm]⟩ hV0
  set g := toN U'
  set h := toN V'
  have hgz : toZ g = U' := toZ_toN hUn
  have hhz : toZ h = V' := toZ_toN hVn
  have hfgh : f = g * h := toZ_injective (by rw [hUV', ← hgz, ← hhz, toZ, toZ, toZ, Polynomial.map_mul])
  have hdeg : ∀ (W W' : ℤ[X]), ¬ IsUnit W → W'.coeff 0 = 1 → W' = C e * W → 0 < W'.natDegree := by
    intro W W' hW hW0 hWW
    by_contra hc
    push Not at hc
    have : W' = 1 := by rw [eq_C_of_natDegree_le_zero hc, hW0, C_1]
    apply hW
    have hW'u : IsUnit W' := by rw [this]; exact isUnit_one
    rw [hWW] at hW'u
    exact isUnit_of_mul_isUnit_right hW'u
  have hgd : 0 < g.natDegree := by rw [← natDegree_toZ, hgz]; exact hdeg U U' hU hU0 rfl
  have hhd : 0 < h.natDegree := by rw [← natDegree_toZ, hhz]; exact hdeg V V' hV hV0 rfl
  have hg0 : g ≠ 0 := by rintro hg; rw [hg] at hgd; simp at hgd
  have hh0 : h ≠ 0 := by rintro hh; rw [hh] at hhd; simp at hhd
  have hsum : g.natDegree + h.natDegree = d := by
    rw [← hd, hfgh, natDegree_mul hg0 hh0]
  have hreal : ∀ (k k' : ℕ[X]), f = k * k' → ∀ z : ℂ, aeval z k = 0 → z.im = 0 := by
    intro k k' hk z hz
    apply hf.real z
    rw [hk, map_mul, hz, zero_mul]
  have hgG : Good g := ⟨by
      have := congrArg (coeff · 0) hgz; simp only [coeff_toZ, hU0] at this; exact_mod_cast this,
    hreal g h hfgh⟩
  have hhG : Good h := ⟨by
      have := congrArg (coeff · 0) hhz; simp only [coeff_toZ, hV0] at this; exact_mod_cast this,
    hreal h g (by rw [hfgh, mul_comm])⟩
  have rg := ih _ (by omega) g rfl hgG
  have rh := ih _ (by omega) h rfl hhG
  rw [hfgh]
  have := realizable_join rg rh
  simpa [coeff_mul] using this

end BellSkandera
end SolBellFile7

section SolBellFile8

/-!
# Bell–Skandera: the two arithmetic estimates

For `f` with natural number coefficients, constant term `1`, only real zeros, degree `d ≥ 4`
and irreducible over `ℤ`:

* `arith_bounds`: `50 a₁ ≥ 87 d`, `50 a_{d-1} ≥ 87 d` and `f(1) ≥ (1159/500)^d`.

This is estimate (2) of the written proof, with `R = 87/50` in place of `7/4`. The bound for
`a_{d-1}` applies the trace bound to the dual polynomial `dual f`, whose zeros are the
`A / λᵢ` (`A = a_d`), and the bound for `f(1)` multiplies inequality (3) over the zeros.
-/

namespace BellSkandera

open Polynomial Finset

/-! ### The dual polynomial -/

/-- Coefficients of the dual polynomial: `1` and `A ^ (j-1) a_{d-j}` for `j ≥ 1`. -/
def dualCoeff (f : ℕ[X]) (j : ℕ) : ℕ :=
  if j = 0 then 1 else f.coeff f.natDegree ^ (j - 1) * f.coeff (f.natDegree - j)

/-- The dual polynomial `∑ dualCoeff j X^j`; its `λ`'s are `A / λᵢ`. -/
noncomputable def dual (f : ℕ[X]) : ℕ[X] :=
  ∑ j ∈ range (f.natDegree + 1), C (dualCoeff f j) * X ^ j

lemma dual_coeff (f : ℕ[X]) (k : ℕ) :
    (dual f).coeff k = if k ≤ f.natDegree then dualCoeff f k else 0 := by
  unfold dual
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  split_ifs with hk
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (mem_range.2 (by omega)) h
  · apply Finset.sum_eq_zero
    intro j hj
    rw [mem_range] at hj
    simp only [show k ≠ j by omega, ↓reduceIte]

lemma dual_coeff_zero (f : ℕ[X]) : (dual f).coeff 0 = 1 := by
  rw [dual_coeff]; simp [dualCoeff]

lemma dual_coeff_one (f : ℕ[X]) (hd : 1 ≤ f.natDegree) :
    (dual f).coeff 1 = f.coeff (f.natDegree - 1) := by
  rw [dual_coeff]; simp [dualCoeff, hd]

lemma natDegree_dual {f : ℕ[X]} (hf : Good f) : (dual f).natDegree = f.natDegree := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [dual_coeff]
    simp only [show ¬ k ≤ f.natDegree by exact_mod_cast not_le.2 hk, ↓reduceIte]
  · rw [dual_coeff]
    simp only [le_refl, ↓reduceIte, dualCoeff, Nat.sub_self, hf.coeff_zero, mul_one]
    split_ifs
    · norm_num
    · exact pow_ne_zero _ hf.leading_ne_zero

lemma aeval_dual {K : Type*} [Field K] [CharZero K] {f : ℕ[X]} (hf : Good f) {z : K}
    (hz : z ≠ 0) :
    (f.coeff f.natDegree : K) * aeval z (dual f) =
      ((f.coeff f.natDegree : K) * z) ^ f.natDegree *
        aeval (1 / ((f.coeff f.natDegree : K) * z)) f := by
  set d := f.natDegree with hd
  set A : K := (f.coeff d : K) with hA
  have hA0 : A ≠ 0 := by rw [hA]; exact_mod_cast hf.leading_ne_zero
  have hAz : A * z ≠ 0 := mul_ne_zero hA0 hz
  unfold dual
  rw [map_sum, aeval_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [map_mul, aeval_C, map_pow, aeval_X, nsmul_eq_mul]
  rw [show d + 1 - 1 - j = d - j by omega]
  rw [div_pow, one_pow]
  have hAd : (f.coeff f.natDegree : K) = A := by rw [hA]
  rcases Nat.lt_or_ge j d with hjd | hjd
  · obtain ⟨i, hi⟩ : ∃ i, d - j = i + 1 := ⟨d - j - 1, by omega⟩
    have hdual : dualCoeff f (d - j) = f.coeff f.natDegree ^ i * f.coeff j := by
      rw [hi, dualCoeff]
      simp only [Nat.succ_ne_zero i, ↓reduceIte, Nat.add_sub_cancel,
        show f.natDegree - (i + 1) = j by omega]
    rw [hdual, hi]
    push_cast
    have key : A * (A ^ i * (f.coeff j : K) * z ^ (i + 1)) =
        (A * z) ^ d * ((f.coeff j : K) * (1 / (A * z) ^ j)) := by
      rw [show d = i + 1 + j by omega, pow_add]
      have hAzj : (A * z) ^ j ≠ 0 := pow_ne_zero _ hAz
      field_simp
      ring
    convert key using 4
    · exact congrArg (fun x : K => x ^ i) hAd
    · rfl
  · have hjd' : j = d := by omega
    rw [hjd', Nat.sub_self]
    simp only [dualCoeff, ↓reduceIte, pow_zero, mul_one, map_one]
    have : (A * z) ^ d ≠ 0 := pow_ne_zero _ hAz
    field_simp
    exact hA

lemma dual_good {f : ℕ[X]} (hf : Good f) : Good (dual f) := by
  refine ⟨dual_coeff_zero f, fun z hz => ?_⟩
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [← coeff_zero_eq_aeval_zero', dual_coeff_zero] at hz
    simp at hz
  set A : ℂ := (f.coeff f.natDegree : ℂ) with hA
  have hA0 : A ≠ 0 := by rw [hA]; exact_mod_cast hf.leading_ne_zero
  have h := aeval_dual (K := ℂ) hf hz0
  rw [hz, mul_zero] at h
  have h2 : aeval (1 / (A * z)) f = 0 := by
    rcases mul_eq_zero.1 h.symm with h | h
    · exact absurd h (pow_ne_zero _ (mul_ne_zero hA0 hz0))
    · exact h
  have him := hf.real _ h2
  have hw : 1 / (A * z) = (((1 / (A * z)).re : ℝ) : ℂ) :=
    Complex.ext rfl (by rw [Complex.ofReal_im]; exact him)
  have hz' : z = 1 / ((((1 / (A * z)).re : ℝ) : ℂ) * A) := by
    rw [← hw]; field_simp
  rw [hz', show ((((1 / (A * z)).re : ℝ) : ℂ) * A) =
      ((((1 / (A * z)).re * (f.coeff f.natDegree : ℝ)) : ℝ) : ℂ) by rw [hA]; push_cast; ring]
  rw [← Complex.ofReal_one, ← Complex.ofReal_div]
  exact Complex.ofReal_im _

lemma natDegree_comp_neg_mul {Q : ℤ[X]} {A : ℤ} (hA : A ≠ 0) :
    (Q.comp (C (-A) * X)).natDegree = Q.natDegree := by
  rw [natDegree_comp, natDegree_C_mul_X _ (by simpa using hA), mul_one]

/-- Under irreducibility of `f`, no zero of `lamR (dual f)` is a zero of a nonzero integer
polynomial of smaller degree. -/
theorem dual_lam_aeval_ne_zero {f : ℕ[X]} (hf : Good f) (hirr : Irreducible (toZ f))
    {Q : ℤ[X]} (hQ : Q ≠ 0) (hdeg : Q.natDegree < f.natDegree) :
    ∀ x ∈ (lamR (dual f)).roots, aeval x Q ≠ 0 := by
  have hg := dual_good hf
  intro μ hμ hQμ
  have hμ' : aeval μ (lamPoly (dual f)) = 0 := by
    have := (mem_roots (lamR_monic hg).ne_zero).1 hμ
    rwa [IsRoot, eval_map_algebraMap] at this
  have hμ0 := lam_root_ne_zero hg hμ'
  rw [aeval_lamPoly _ hμ0] at hμ'
  have h1 : aeval (-1 / μ) (dual f) = 0 := by
    rcases mul_eq_zero.1 hμ' with h | h
    · exact absurd h (pow_ne_zero _ hμ0)
    · exact h
  set A : ℝ := (f.coeff f.natDegree : ℝ) with hA
  have hA0 : A ≠ 0 := by rw [hA]; exact_mod_cast hf.leading_ne_zero
  have h2 := aeval_dual (K := ℝ) hf (z := -1 / μ) (by simp [hμ0])
  rw [h1, mul_zero] at h2
  have hr : aeval (-μ / A) f = 0 := by
    rcases mul_eq_zero.1 h2.symm with h | h
    · exact absurd h (pow_ne_zero _ (mul_ne_zero hA0 (by simp [hμ0])))
    · rw [show 1 / (A * (-1 / μ)) = -μ / A by field_simp] at h; exact h
  have hAZ : (f.coeff f.natDegree : ℤ) ≠ 0 := by exact_mod_cast hf.leading_ne_zero
  set P := Q.comp (C (-(f.coeff f.natDegree : ℤ)) * X) with hP
  have hP0 : P ≠ 0 := by
    intro h0
    rw [hP, comp_eq_zero_iff] at h0
    rcases h0 with h0 | ⟨_, h0⟩
    · exact hQ h0
    · have := congrArg natDegree h0
      rw [natDegree_C_mul_X _ (by simpa using hAZ), natDegree_C] at this
      exact one_ne_zero this
  have hPd : P.natDegree < f.natDegree := by rw [hP, natDegree_comp_neg_mul hAZ]; exact hdeg
  apply aeval_ne_zero_of_irreducible hf hirr hP0 hPd hr
  have hlin : aeval (-μ / A) (C (-(f.coeff f.natDegree : ℤ)) * X) = μ := by
    rw [map_mul, aeval_C, aeval_X, algebraMap_int_eq, eq_intCast]
    push_cast
    rw [← hA]
    field_simp
  rw [hP, aeval_comp, hlin]
  exact hQμ

/-! ### The estimates -/

lemma pval_X_sub_one (x : ℝ) : pval [-1, 1] x = x - 1 := by simp [pval]; ring

lemma pval_quad (x : ℝ) : pval [1, -3, 1] x = x ^ 2 - 3 * x + 1 := by simp [pval]; ring

lemma toPoly_ne_zero_of_spec {cs : List ℤ} (h : cs.getD (cs.length - 1) 0 = 1) :
    toPoly cs ≠ 0 := by
  intro h0
  have := coeff_toPoly cs (cs.length - 1)
  rw [h0, coeff_zero, h] at this
  exact absurd this (by norm_num)

/-- **The lower bound for `f(1)`.** -/
theorem f1_bound {f : ℕ[X]} (hf : Good f) (hirr : Irreducible (toZ f)) (hd : 4 ≤ f.natDegree) :
    (1159 / 500 : ℝ) ^ f.natDegree ≤ aeval (1 : ℝ) f := by
  set s := (lamR f).roots with hs
  have hpos : ∀ x ∈ s, 0 < x := lamR_roots_pos hf
  have hcard : s.card = f.natDegree := card_lamR_roots hf
  set A : ℝ := s.prod with hAdef
  have hA : (f.coeff f.natDegree : ℝ) = A := coeff_natDegree_eq_prod hf
  have hA1 : 1 ≤ A := by
    rw [← hA]; exact_mod_cast Nat.one_le_iff_ne_zero.2 hf.leading_ne_zero
  have hA0 : 0 < A := by linarith
  have hF : aeval (1 : ℝ) f = (s.map fun x => 1 + x).prod := eval_one_eq_prod hf
  -- the two resultants
  have hR1 : 1 ≤ |(s.map fun x => x - 1).prod| := by
    have := one_le_abs_prod_aeval hf (toPoly [-1, 1])
      (lam_aeval_ne_zero hf hirr (toPoly_ne_zero_of_spec (by decide))
        ((natDegree_toPoly_le _).trans_lt (by simp only [List.length_cons, List.length_nil]; omega)))
    simpa [aeval_toPoly, pval_X_sub_one] using this
  have hR2 : 1 ≤ |(s.map fun x => x ^ 2 - 3 * x + 1).prod| := by
    have := one_le_abs_prod_aeval hf (toPoly [1, -3, 1])
      (lam_aeval_ne_zero hf hirr (toPoly_ne_zero_of_spec (by decide))
        ((natDegree_toPoly_le _).trans_lt (by simp only [List.length_cons, List.length_nil]; omega)))
    simpa [aeval_toPoly, pval_quad] using this
  set k : ℝ := 250000 / 1343281 with hk
  -- pointwise inequality
  have hpt : ∀ x ∈ s, (x - 1) ^ 12 * |x ^ 2 - 3 * x + 1| ^ 5 / x ^ 11 ≤
      ((1 + x) ^ 2 / x * k) ^ 40 := by
    intro x hx
    have hx0 := hpos x hx
    set t := (x - 1) ^ 2 / x with ht
    have ht0 : 0 ≤ t := by positivity
    have h := f1_pointwise t ht0
    have e1 : t ^ 6 * |t - 1| ^ 5 = (x - 1) ^ 12 * |x ^ 2 - 3 * x + 1| ^ 5 / x ^ 11 := by
      have : t - 1 = (x ^ 2 - 3 * x + 1) / x := by rw [ht]; field_simp; ring
      rw [this, abs_div, abs_of_pos hx0, ht]
      field_simp
    have e2 : ((4 + t) * 250000 / 1343281) ^ 40 = ((1 + x) ^ 2 / x * k) ^ 40 := by
      rw [ht, hk]; congr 1; field_simp; ring
    rw [← e1, ← e2]; exact h.le
  have hprod := Multiset.prod_map_le_prod_map₀ _ _
    (fun x hx => by have := hpos x hx; positivity) hpt
  rw [Multiset.prod_map_div, Multiset.prod_map_mul, Multiset.prod_map_pow, Multiset.prod_map_pow,
    Multiset.prod_map_pow, Multiset.prod_map_pow, Multiset.prod_map_mul, Multiset.prod_map_div,
    Multiset.prod_map_pow, ← abs_multiset_prod_map, Multiset.map_id', Multiset.map_const',
    Multiset.prod_replicate, hcard] at hprod
  rw [← hAdef, ← hF] at hprod
  -- now: P1^12 * |P2|^5 / A^11 ≤ (f1^2 / A * k^d)^40 (in some arrangement)
  have hP1 : 1 ≤ ((s.map fun x => x - 1).prod) ^ 12 := by
    set P := (s.map fun x => x - 1).prod
    have h2 : 1 ≤ P ^ 2 := by
      have := sq_abs P
      nlinarith [abs_nonneg P]
    have := one_le_pow₀ (n := 6) h2
    rwa [← pow_mul] at this
  have hP2 : 1 ≤ |(s.map fun x => x ^ 2 - 3 * x + 1).prod| ^ 5 := one_le_pow₀ hR2
  have hlow : 1 / A ^ 11 ≤ ((s.map fun x => x - 1).prod) ^ 12 *
      |(s.map fun x => x ^ 2 - 3 * x + 1).prod| ^ 5 / A ^ 11 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  have key := hlow.trans hprod
  set F := aeval (1 : ℝ) f with hFdef
  have hF0 : 0 ≤ F := by rw [hF]; exact Multiset.prod_nonneg (fun x hx => by
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx; have := hpos y hy; positivity)
  have key2 : 1 ≤ F ^ 80 * k ^ (40 * f.natDegree) := by
    have e : (F ^ 2 / A * k ^ f.natDegree) ^ 40 = F ^ 80 * k ^ (40 * f.natDegree) / A ^ 40 := by
      rw [div_mul_eq_mul_div, div_pow, mul_pow, ← pow_mul, ← pow_mul]; ring_nf
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)] at key
    have hA29 : 1 ≤ A ^ 29 := one_le_pow₀ hA1
    have : A ^ 40 ≤ F ^ 80 * k ^ (40 * f.natDegree) * A ^ 11 := by linarith
    have e2 : A ^ 40 = A ^ 29 * A ^ 11 := by rw [← pow_add]
    rw [e2] at this
    have hA11 : 0 < A ^ 11 := by positivity
    nlinarith
  have hk0 : 0 < k := by rw [hk]; norm_num
  have hc : (1159 / 500 : ℝ) ^ 80 * k ^ 40 = 1 := by rw [hk]; norm_num
  have : ((1159 / 500 : ℝ) ^ f.natDegree) ^ 80 ≤ F ^ 80 := by
    have e : ((1159 / 500 : ℝ) ^ f.natDegree) ^ 80 * (k ^ (40 * f.natDegree)) = 1 := by
      rw [← pow_mul, mul_comm f.natDegree 80, pow_mul, pow_mul, ← mul_pow, hc, one_pow]
    have hkp : 0 < k ^ (40 * f.natDegree) := by positivity
    nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) hF0 (by norm_num)).1 this

/-- **Estimate (2) of the written proof**, with `R = 87/50`: for `f` with natural number
coefficients, constant term `1`, only real zeros, irreducible over `ℤ` and of degree `d ≥ 4`,
`a₁ ≥ (87/50) d`, `a_{d-1} ≥ (87/50) d` and `f(1) ≥ (1159/500)^d`. -/
theorem arith_bounds {f : ℕ[X]} (hf : Good f) (hirr : Irreducible (toZ f))
    (hd : 4 ≤ f.natDegree) :
    87 * f.natDegree ≤ 50 * f.coeff 1 ∧ 87 * f.natDegree ≤ 50 * f.coeff (f.natDegree - 1) ∧
      (1159 / 500 : ℝ) ^ f.natDegree ≤ aeval (1 : ℝ) f := by
  refine ⟨?_, ?_, f1_bound hf hirr hd⟩
  · exact trace_bound_of_nonvanishing hf (by omega) fun q hq =>
      lam_aeval_ne_zero hf hirr (trQs_spec q hq).1 (by have := (trQs_spec q hq).2; omega)
  · have hg := dual_good hf
    have h := trace_bound_of_nonvanishing hg (by rw [natDegree_dual hf]; omega) fun q hq =>
      dual_lam_aeval_ne_zero hf hirr (trQs_spec q hq).1 (by have := (trQs_spec q hq).2; omega)
    rwa [natDegree_dual hf, dual_coeff_one f (by omega)] at h

end BellSkandera
end SolBellFile8

section SolBellFile9

/-!
# Bell–Skandera: rounding a fractional simplex

The rounding lemma, inequality (4) of the written proof, for families on `N` vertices:
for `p ≥ 2`, `N ≥ p + 2` and `n ≤ C(N, p+1)` there is a family of `n` sets of size `p+1` inside
`range N` whose shadow `m` satisfies `m / C(N,p) - n / C(N,p+1) ≤ 1/3`.  It is stated without
division as `3 C(N,p+1) m ≤ 3 n C(N,p) + C(N,p) C(N,p+1)` (`rounding_on`).

Filling with disjoint copies of complete families gives the same bound for `minShadow` and every
`n` (`rounding`), and the case `N = p + 1` gives `minShadow (p+1) n ≤ (p+1) n`.
-/

namespace BellSkandera

open Finset
open scoped FinsetFamily

lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd

lemma minShadowOn_le_choose {N h n : ℕ} (hn : n ≤ N.choose (h + 1)) :
    minShadowOn N (h + 1) n ≤ N.choose h := by
  obtain ⟨A, hA, rfl, h2⟩ := exists_minShadowOn hn
  rw [← h2]
  refine (card_le_card ((shadow_monotone hA).trans (shadow_powersetCard_subset h _))).trans ?_
  rw [card_powersetCard, card_range]

/-- `n` facets of a simplex on `p + 1` vertices have at most `n p - C(n, 2)` ridges. -/
lemma minShadowOn_facets (p : ℕ) :
    ∀ n ≤ p + 1, minShadowOn (p + 1) p n + n * (n - 1) / 2 ≤ n * p := by
  induction p with
  | zero =>
    intro n hn
    interval_cases n
    · simp only [zero_mul, Nat.zero_div, add_zero, nonpos_iff_eq_zero]
      have := minShadowOn_le (N := 1) (h := 0) (A := ∅) (empty_subset _)
      simpa using this
    · simp only [zero_add, Nat.sub_self, mul_zero, Nat.zero_div, add_zero, mul_zero,
        nonpos_iff_eq_zero]
      have := minShadowOn_le (N := 1) (h := 0) (A := {∅}) (by simp)
      simpa using this
  | succ p ih =>
    intro n hn
    rcases n with _ | n
    · simp only [zero_mul, Nat.zero_div, add_zero, nonpos_iff_eq_zero]
      have := minShadowOn_le (N := p + 2) (h := p + 1) (A := ∅) (empty_subset _)
      simpa using this
    · have hn' : n ≤ (p + 1).choose p := by rw [Nat.choose_succ_self_right]; omega
      have hcone := minShadowOn_cone (N := p + 1) (h := p) hn'
      rw [Nat.choose_self, Nat.choose_succ_self_right] at hcone
      have hih := ih n (by omega)
      rw [add_comm 1 n] at hcone
      have h2 : (n + 1) * (n + 1 - 1) / 2 = n * (n - 1) / 2 + n := by
        rcases n with _ | n
        · simp
        · have : (n + 1 + 1) * (n + 1 + 1 - 1) = (n + 1) * (n + 1 - 1) + 2 * (n + 1) := by
            simp only [Nat.add_sub_cancel]; ring
          rw [this, Nat.add_mul_div_left _ _ (by norm_num)]
      rw [h2]
      have : n * p + (p + 1) + n ≤ (n + 1) * (p + 1) := by ring_nf; omega
      omega

/-- The rounding lemma on `N` vertices (inequality (4) of the written proof). -/
theorem rounding_on : ∀ N p, 2 ≤ p → p + 2 ≤ N → ∀ n ≤ N.choose (p + 1),
    3 * N.choose (p + 1) * minShadowOn N (p + 1) n ≤
      3 * n * N.choose p + N.choose p * N.choose (p + 1) := by
  intro N
  induction N with
  | zero => intro p hp hN; omega
  | succ N ih =>
    intro p hp hN n hn
    by_cases hk : N + 1 = p + 2
    · -- `k = 2`: facets of a simplex on `p + 2` vertices
      have hNp : N = p + 1 := by omega
      subst hNp
      have hn' : n ≤ p + 2 := by rwa [Nat.choose_succ_self_right] at hn
      have hf := minShadowOn_facets (p + 1) n hn'
      rw [Nat.choose_succ_self_right]
      have hU : 2 * (p + 1 + 1).choose p = (p + 2) * (p + 1) := by
        rw [Nat.choose_symm_of_eq_add (show p + 1 + 1 = p + 2 by ring), two_mul_choose_two,
          show p + 1 + 1 - 1 = p + 1 by omega]
      set m := minShadowOn (p + 1 + 1) (p + 1) n
      set U := (p + 1 + 1).choose p
      have h2c : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
        apply Nat.mul_div_cancel'
        rcases n with _ | n
        · simp
        · rw [show n + 1 - 1 = n by omega]
          exact (Nat.even_mul_succ_self n).two_dvd |>.trans (by rw [mul_comm])
      -- 2m ≤ 2 n (p+1) - n (n-1)
      have hm2 : 2 * m + n * (n - 1) ≤ 2 * (n * (p + 1)) := by omega
      have hkey : 3 * (p + 2) * (2 * m) ≤ 3 * n * (2 * U) + 2 * U * (p + 2) := by
        rw [hU]
        rcases n with _ | n
        · simp at hm2; rw [hm2]; positivity
        · rw [show n + 1 - 1 = n by omega] at hm2
          have : 3 * (p + 2) * (2 * m) ≤ 3 * (p + 2) * (2 * ((n + 1) * (p + 1)) - (n + 1) * n) := by
            apply Nat.mul_le_mul_left; omega
          refine this.trans ?_
          have hle : (n + 1) * n ≤ 2 * ((n + 1) * (p + 1)) := by nlinarith
          zify [hle]
          nlinarith [sq_nonneg ((2 : ℤ) * (n + 1) - (p + 2)), hn']
      nlinarith
    · -- `k ≥ 3`
      have hNp : p + 2 ≤ N := by omega
      by_cases hsmall : n ≤ N.choose (p + 1)
      · -- the family fits on `N` vertices
        have h1 := minShadowOn_le_of_le (Nat.le_succ N) hsmall
        have h2 := ih p hp hNp n hsmall
        have h3 := minShadowOn_le_choose hsmall
        set m' := minShadowOn N (p + 1) n
        set U' := N.choose p
        set V' := N.choose (p + 1)
        obtain ⟨kk, hkk⟩ : ∃ kk, N - p = kk + 1 := ⟨N - p - 1, by omega⟩
        -- binomial relations
        have hU : (N + 1).choose p * (kk + 2) = U' * (N + 1) := by
          have := Nat.choose_mul_succ_eq N p
          rw [show N + 1 - p = kk + 2 by omega] at this; rw [← this]
        have hV : (N + 1).choose (p + 1) * (kk + 1) = V' * (N + 1) := by
          have := Nat.choose_mul_succ_eq N (p + 1)
          rw [show N + 1 - (p + 1) = kk + 1 by omega] at this; rw [← this]
        have key : 3 * (kk + 2) * V' * m' ≤ 3 * (kk + 1) * n * U' + (N + 1) * U' * V' := by
          have h4 : 3 * V' * m' ≤ 3 * V' * U' := Nat.mul_le_mul_left _ h3
          have h5 : kk + 4 ≤ N + 1 := by omega
          have h6 := Nat.mul_le_mul_right (U' * V') h5
          calc 3 * (kk + 2) * V' * m' = (kk + 1) * (3 * V' * m') + 3 * V' * m' := by ring
            _ ≤ (kk + 1) * (3 * n * U' + U' * V') + 3 * V' * U' :=
                add_le_add (Nat.mul_le_mul_left _ h2) h4
            _ = 3 * (kk + 1) * n * U' + (kk + 4) * (U' * V') := by ring
            _ ≤ 3 * (kk + 1) * n * U' + (N + 1) * (U' * V') := Nat.add_le_add_left h6 _
            _ = _ := by ring
        have hmono : minShadowOn (N + 1) (p + 1) n ≤ m' := h1
        set U := (N + 1).choose p
        set V := (N + 1).choose (p + 1)
        have hpos : 0 < (kk + 2) * (kk + 1) * (N + 1) := by positivity
        have : 3 * V * m' * ((kk + 2) * (kk + 1) * (N + 1)) ≤
            (3 * n * U + U * V) * ((kk + 2) * (kk + 1) * (N + 1)) := by
          have e1 : 3 * V * m' * ((kk + 2) * (kk + 1) * (N + 1)) =
              (3 * (kk + 2) * V' * m') * ((N + 1) * (N + 1)) := by
            rw [show 3 * V * m' * ((kk + 2) * (kk + 1) * (N + 1)) =
              3 * (V * (kk + 1)) * m' * (kk + 2) * (N + 1) by ring, hV]; ring
          have e2 : (3 * n * U + U * V) * ((kk + 2) * (kk + 1) * (N + 1)) =
              (3 * (kk + 1) * n * U' + (N + 1) * U' * V') * ((N + 1) * (N + 1)) := by
            rw [show (3 * n * U + U * V) * ((kk + 2) * (kk + 1) * (N + 1)) =
              (3 * n * (U * (kk + 2)) * (kk + 1) + (U * (kk + 2)) * (V * (kk + 1))) * (N + 1)
              by ring, hU, hV]; ring
          rw [e1, e2]; exact Nat.mul_le_mul_right _ key
        have := Nat.le_of_mul_le_mul_right this hpos
        calc 3 * V * minShadowOn (N + 1) (p + 1) n ≤ 3 * V * m' := Nat.mul_le_mul_left _ hmono
          _ ≤ _ := this
      · -- cone over a family of `p`-sets
        push Not at hsmall
        set m := n - N.choose (p + 1)
        have hm : m ≤ N.choose p := by
          have := Nat.choose_succ_succ' N p; omega
        have hm1 : 1 ≤ m := by omega
        obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
        have hcone := minShadowOn_cone (N := N) (h := q + 1) hm
        rw [show N.choose (q + 1 + 1) + m = n by omega] at hcone
        set g := minShadowOn N (q + 1) m
        set U' := N.choose (q + 1)
        set V' := N.choose (q + 1 + 1)
        set W := N.choose q
        set U := (N + 1).choose (q + 1)
        set V := (N + 1).choose (q + 1 + 1)
        obtain ⟨kk, hkk⟩ : ∃ kk, N - (q + 1) = kk + 1 := ⟨N - (q + 1) - 1, by omega⟩
        have hUk : U * (kk + 2) = U' * (N + 1) := by
          have := Nat.choose_mul_succ_eq N (q + 1)
          rw [show N + 1 - (q + 1) = kk + 2 by omega] at this; rw [← this]
        have hUp : U * (q + 1) = W * (N + 1) := by
          have := Nat.add_one_mul_choose_eq N q; rw [mul_comm] at this; rw [← this]
        have hVk : V * (kk + 1) = V' * (N + 1) := by
          have := Nat.choose_mul_succ_eq N (q + 1 + 1)
          rw [show N + 1 - (q + 1 + 1) = kk + 1 by omega] at this; rw [← this]
        have hVp : V * (q + 2) = U' * (N + 1) := by
          have := Nat.add_one_mul_choose_eq N (q + 1); rw [← this]; ring
        have hU'pos : 0 < U' := Nat.choose_pos (by omega)
        have hWpos : 0 < W := Nat.choose_pos (by omega)
        -- the normalized inequality `3 + 3 p y - 3 (p+1) x ≤ N + 1` with `x = m/U'`, `y = g/W`
        have hnorm : (3 : ℝ) * W * U' + 3 * (q + 1) * g * U' ≤
            3 * (q + 2) * m * W + (N + 1) * W * U' := by
          rcases Nat.lt_or_ge 1 q with hq | hq
          · -- `p ≥ 3`: induction at rank `p - 1`
            have hih := ih q (by omega) (by omega) m hm
            have hih' : (3 : ℝ) * U' * g ≤ 3 * m * W + W * U' := by exact_mod_cast hih
            have hN3 : (q : ℝ) + 4 ≤ N + 1 := by
              have : q + 4 ≤ N + 1 := by omega
              exact_mod_cast this
            have hm0 : (0 : ℝ) ≤ m := by positivity
            have hW0 : (0 : ℝ) < W := by exact_mod_cast hWpos
            have hU0 : (0 : ℝ) < U' := by exact_mod_cast hU'pos
            have h1 : (3 : ℝ) * (q + 1) * g * U' ≤ (q + 1) * (3 * m * W + W * U') := by
              have := mul_le_mul_of_nonneg_left hih' (show (0 : ℝ) ≤ q + 1 by positivity)
              linarith
            have h2 : ((q : ℝ) + 4) * (W * U') ≤ (N + 1) * (W * U') :=
              mul_le_mul_of_nonneg_right hN3 (by positivity)
            nlinarith [mul_nonneg hm0 hW0.le]
          · -- `p = 2`: graphs, the shadow is the vertex set
            have hq0 : q = 1 := by omega
            subst hq0
            -- least `h` with `m ≤ C(h, 2)`
            have hex : ∃ h : ℕ, m ≤ h.choose 2 := ⟨N, by simpa using hm⟩
            set h := Nat.find hex with hh
            have hmh : m ≤ h.choose 2 := Nat.find_spec hex
            have hhN : h ≤ N := Nat.find_min' hex (by simpa using hm)
            have hh2 : 2 ≤ h := by
              by_contra hcon
              push Not at hcon
              interval_cases h <;> simp at hmh <;> omega
            have hmlow : (h - 1).choose 2 < m := by
              have := Nat.find_min hex (show h - 1 < h by omega)
              omega
            have hgh : g ≤ h := by
              have h1 := minShadowOn_le_of_le hhN (h := 1 + 1) hmh
              have h2 := minShadowOn_le_choose (N := h) (h := 1) hmh
              simp only [Nat.choose_one_right] at h2
              exact h1.trans h2
            have hWN : W = N := by simp [W]
            have hU'N : 2 * U' = N * (N - 1) := two_mul_choose_two N
            have hml : 2 * (h - 1).choose 2 = (h - 1) * (h - 1 - 1) := two_mul_choose_two (h - 1)
            clear_value h
            obtain ⟨t, rfl⟩ : ∃ t, h = t + 2 := ⟨h - 2, by omega⟩
            obtain ⟨M, rfl⟩ : ∃ M, N = M + 4 := ⟨N - 4, by omega⟩
            rw [show t + 2 - 1 - 1 = t by omega, show t + 2 - 1 = t + 1 by omega] at hml
            rw [show t + 2 - 1 = t + 1 by omega] at hmlow
            rw [show M + 4 - 1 = M + 3 by omega] at hU'N
            rw [hWN]
            have hml' : (2 : ℝ) * m ≥ (t + 1) * t + 2 := by
              have : 2 * m ≥ (t + 1) * t + 2 := by linarith
              exact_mod_cast this
            have hU'' : (2 : ℝ) * U' = (M + 4) * (M + 3) := by exact_mod_cast hU'N
            have hg' : (g : ℝ) ≤ t + 2 := by exact_mod_cast hgh
            have htN : (t : ℝ) + 2 ≤ M + 4 := by exact_mod_cast hhN
            have hU0 : (0 : ℝ) ≤ U' := by positivity
            have hM0 : (0 : ℝ) ≤ M := by positivity
            have ht0 : (0 : ℝ) ≤ t := by positivity
            have hgU : (g : ℝ) * U' ≤ (t + 2) * U' := mul_le_mul_of_nonneg_right hg' hU0
            have hpoly : 6 * ((t : ℝ) + 2) * (M + 3) ≤
                9 * ((t + 1) * t) + 18 + (M + 2) * (M + 4) * (M + 3) := by
              nlinarith [sq_nonneg ((6 : ℝ) * (M + 4) + 21 - 18 * (t + 2)), mul_nonneg hM0 ht0,
                sq_nonneg (M : ℝ), mul_nonneg hM0 (sq_nonneg (M : ℝ))]
            push_cast
            -- multiply out with `2 U' = N (N - 1)`
            have e1 : (3 : ℝ) * (M + 4) * U' + 3 * (1 + 1) * g * U' ≤
                3 * (M + 4) * U' + 6 * (t + 2) * U' := by linarith
            have e2 : (3 : ℝ) * (M + 4) * U' + 6 * (t + 2) * U' =
                ((M + 4) * (M + 3)) * (3 * (M + 4) + 6 * (t + 2)) / 2 := by
              rw [← hU'']; ring
            have e3 : (3 : ℝ) * (1 + 2) * m * (M + 4) + (M + 4 + 1) * (M + 4) * U' =
                9 * m * (M + 4) + (M + 4 + 1) * (M + 4) * ((M + 4) * (M + 3)) / 2 := by
              rw [← hU'']; ring
            rw [e3]
            refine e1.trans (e2 ▸ ?_)
            nlinarith [mul_le_mul_of_nonneg_left hml' (show (0 : ℝ) ≤ M + 4 by positivity),
              mul_le_mul_of_nonneg_left hpoly (show (0 : ℝ) ≤ M + 4 by positivity)]
        -- translate back
        have hUk' : (U : ℝ) * (kk + 2) = U' * (N + 1) := by exact_mod_cast hUk
        have hUp' : (U : ℝ) * (q + 1) = W * (N + 1) := by exact_mod_cast hUp
        have hVk' : (V : ℝ) * (kk + 1) = V' * (N + 1) := by exact_mod_cast hVk
        have hVp' : (V : ℝ) * (q + 2) = U' * (N + 1) := by exact_mod_cast hVp
        have hkkN : (kk : ℝ) + 2 + (q + 1) = N + 1 := by
          have : kk + 2 + (q + 1) = N + 1 := by omega
          exact_mod_cast this
        have hUpos : (0 : ℝ) < U := by exact_mod_cast (Nat.choose_pos (by omega) : 0 < U)
        have hVpos : (0 : ℝ) < V := by exact_mod_cast (Nat.choose_pos (by omega) : 0 < V)
        have hW0 : (0 : ℝ) < W := by exact_mod_cast hWpos
        have hU0 : (0 : ℝ) < U' := by exact_mod_cast hU'pos
        have hnm : (n : ℝ) = V' + m := by
          have : n = V' + m := by omega
          exact_mod_cast this
        -- target in normalized form
        have target : (3 : ℝ) * V * (U' + g) ≤ 3 * n * U + U * V := by
          -- multiply by `(N+1) W U'`
          have hfac : (0 : ℝ) < (N + 1) * W * U' := by positivity
          have expand : ((3 : ℝ) * n * U + U * V - 3 * V * (U' + g)) * ((N + 1) * W * U') =
              U * V * (3 * (q + 2) * m * W + (N + 1) * W * U' - 3 * W * U' -
                3 * (q + 1) * g * U') := by
            rw [hnm]
            linear_combination (3 * V * W * U') * hUk' + (3 * V * g * U') * hUp' -
              (3 * U * W * U') * hVk' - (3 * m * U * W) * hVp'
          have : 0 ≤ ((3 : ℝ) * n * U + U * V - 3 * V * (U' + g)) * ((N + 1) * W * U') := by
            rw [expand]; apply mul_nonneg (by positivity); linarith
          have := nonneg_of_mul_nonneg_left this hfac
          linarith
        have target' : 3 * V * (U' + g) ≤ 3 * n * U + U * V := by exact_mod_cast target
        calc 3 * V * minShadowOn (N + 1) (q + 1 + 1) n ≤ 3 * V * (U' + g) :=
              Nat.mul_le_mul_left _ hcone
          _ ≤ _ := target'

/-- The rounding lemma for arbitrary family sizes: fill with disjoint complete families on `N`
vertices and round the remainder with `rounding_on`. -/
theorem rounding {N p : ℕ} (hp : 2 ≤ p) (hN : p + 2 ≤ N) (n : ℕ) :
    3 * N.choose (p + 1) * minShadow (p + 1) n ≤
      3 * n * N.choose p + N.choose p * N.choose (p + 1) := by
  set V := N.choose (p + 1)
  set U := N.choose p
  have hV : 0 < V := Nat.choose_pos (by omega)
  have hdiv := Nat.div_add_mod n V
  set t := n / V
  set r := n % V
  have hr : r < V := Nat.mod_lt _ hV
  have h1 : minShadow (p + 1) n ≤ t * U + minShadowOn N (p + 1) r := by
    calc minShadow (p + 1) n = minShadow (p + 1) (t * V + r) := by rw [mul_comm, hdiv]
      _ ≤ minShadow (p + 1) (t * V) + minShadow (p + 1) r := minShadow_add (by omega) _ _
      _ ≤ t * minShadow (p + 1) V + minShadowOn N (p + 1) r := by
          gcongr
          · exact minShadow_mul (by omega) t V
          · exact minShadow_le_minShadowOn hr.le
      _ ≤ t * U + minShadowOn N (p + 1) r := by
          gcongr
          exact (minShadow_le_minShadowOn le_rfl).trans (minShadowOn_complete N p)
  have h2 := rounding_on N p hp hN r hr.le
  calc 3 * V * minShadow (p + 1) n ≤ 3 * V * (t * U + minShadowOn N (p + 1) r) :=
        Nat.mul_le_mul_left _ h1
    _ = 3 * V * t * U + 3 * V * minShadowOn N (p + 1) r := by ring
    _ ≤ 3 * V * t * U + (3 * r * U + U * V) := Nat.add_le_add_left h2 _
    _ = 3 * (V * t + r) * U + U * V := by ring
    _ = 3 * n * U + U * V := by rw [hdiv]

/-- Disjoint simplices: `minShadow (p+1) n ≤ (p+1) n`. -/
theorem minShadow_le_mul (p n : ℕ) : minShadow (p + 1) n ≤ (p + 1) * n := by
  have h1 : minShadow (p + 1) 1 ≤ p + 1 := by
    have := (minShadow_le_minShadowOn (N := p + 1) (h := p + 1) (n := 1) (by simp)).trans
      (by simpa using minShadowOn_complete (p + 1) p)
    simpa using this
  have := minShadow_mul (h := p + 1) (by omega) n 1
  rw [mul_one] at this
  calc minShadow (p + 1) n ≤ n * minShadow (p + 1) 1 := this
    _ ≤ n * (p + 1) := Nat.mul_le_mul_left _ h1
    _ = (p + 1) * n := by ring

end BellSkandera
end SolBellFile9

section SolBellFile10

/-!
# Bell–Skandera: a cascade bound for shadows

`cascade_on` bounds the least shadow of `n` sets of size `p + 1` on `d = p + j + 1` vertices:
writing `U = C(d, p)`, `V = C(d, p + 1)`, `y = m / U` and `x = n / V` for the least shadow `m`,
it says `y - x ≤ 1 / (p + 1) + y / (j + 1)`. The proof is an induction on `d` along the
cascade construction (a family on `d - 1` vertices, or a cone over a family on `d - 1`
vertices).
-/

namespace BellSkandera

open Finset

/-- The binomial coefficients `C(p+j+2, p)`, `C(p+j+2, p+1)`, `C(p+j+2, p+2)` are proportional
to `(p+1)(p+2)`, `(j+2)(p+2)`, `(j+1)(j+2)`. -/
lemma choose_param (p j : ℕ) : ∃ t : ℝ, 0 ≤ t ∧
    ((p + j + 2).choose p : ℝ) = (p + 1) * (p + 2) * t ∧
    ((p + j + 2).choose (p + 1) : ℝ) = (j + 2) * (p + 2) * t ∧
    ((p + j + 2).choose (p + 1 + 1) : ℝ) = (j + 1) * (j + 2) * t := by
  have hR1 : (p + j + 2).choose (p + 1) * (p + 1) = (p + j + 2).choose p * (j + 2) := by
    rw [Nat.choose_succ_right_eq]; congr 1; omega
  have hR2 : (p + j + 2).choose (p + 1 + 1) * (p + 1 + 1) =
      (p + j + 2).choose (p + 1) * (j + 1) := by
    rw [Nat.choose_succ_right_eq]; congr 1; omega
  have r1 : ((p + j + 2).choose (p + 1) : ℝ) * (p + 1) = ((p + j + 2).choose p : ℝ) * (j + 2) := by
    exact_mod_cast hR1
  have r2 : ((p + j + 2).choose (p + 1 + 1) : ℝ) * (p + 2) =
      ((p + j + 2).choose (p + 1) : ℝ) * (j + 1) := by
    have r2' : ((p + j + 2).choose (p + 1 + 1) : ℝ) * ((p : ℝ) + 1 + 1) =
        ((p + j + 2).choose (p + 1) : ℝ) * (j + 1) := by exact_mod_cast hR2
    rw [← r2']; ring
  refine ⟨((p + j + 2).choose p : ℝ) / ((p + 1) * (p + 2)), by positivity, ?_, ?_, ?_⟩
  · field_simp
  · have hp : (p : ℝ) + 1 ≠ 0 := by positivity
    apply mul_right_cancel₀ hp
    rw [r1]; field_simp
  · have hp : (p : ℝ) + 2 ≠ 0 := by positivity
    have hp' : (p : ℝ) + 1 ≠ 0 := by positivity
    apply mul_right_cancel₀ hp
    rw [r2]
    apply mul_right_cancel₀ hp'
    rw [mul_assoc, mul_comm (j + 1 : ℝ), ← mul_assoc, r1]; field_simp

/-- **Cascade bound.** For `n ≤ C(d, p+1)` with `d = p + j + 1`, the least shadow `m` of `n`
sets of size `p + 1` inside `range d` satisfies
`(p+1) j C(d,p+1) m ≤ (j+1)(p+1) n C(d,p) + (j+1) C(d,p) C(d,p+1)`. -/
theorem cascade_on : ∀ d p j, p + j + 1 = d → ∀ n ≤ d.choose (p + 1),
    (p + 1) * j * d.choose (p + 1) * minShadowOn d (p + 1) n ≤
      (j + 1) * (p + 1) * n * d.choose p + (j + 1) * d.choose p * d.choose (p + 1) := by
  intro d
  induction d with
  | zero => intro p j h; omega
  | succ N ih =>
    intro p j hd n hn
    rcases j with _ | j
    · simp
    rcases p with _ | p
    · have h1 := minShadowOn_le_choose hn
      simp only [zero_add, Nat.choose_zero_right, Nat.choose_one_right] at h1 hn ⊢
      have : N + 1 = j + 2 := by omega
      rw [this] at h1 ⊢
      have := Nat.mul_le_mul_left ((j + 1) * (j + 2)) h1
      nlinarith
    have hN : N = p + j + 2 := by omega
    subst hN
    obtain ⟨t, ht, hUp, hVp, hW⟩ := choose_param p j
    have hP0 : (p + j + 2 + 1).choose (p + 1) =
        (p + j + 2).choose p + (p + j + 2).choose (p + 1) := Nat.choose_succ_succ _ _
    have hP1 : (p + j + 2 + 1).choose (p + 1 + 1) =
        (p + j + 2).choose (p + 1) + (p + j + 2).choose (p + 1 + 1) := Nat.choose_succ_succ _ _
    rw [hP1] at hn
    rw [hP0, hP1]
    by_cases hsmall : n ≤ (p + j + 2).choose (p + 1 + 1)
    · have hm := minShadowOn_le_of_le (Nat.le_succ (p + j + 2)) hsmall
      have hIH := ih (p + 1) j (by omega) n hsmall
      have hm2 := minShadowOn_le_choose hsmall
      set m := minShadowOn (p + j + 2 + 1) (p + 1 + 1) n
      set m2 := minShadowOn (p + j + 2) (p + 1 + 1) n
      have rm : (m : ℝ) ≤ m2 := by exact_mod_cast hm
      have rm2 : (m2 : ℝ) ≤ (p + j + 2).choose (p + 1) := by exact_mod_cast hm2
      have rIH : ((p + 1 + 1) * j * (p + j + 2).choose (p + 1 + 1) * m2 : ℕ) ≤
          (((j + 1) * (p + 1 + 1) * n * (p + j + 2).choose (p + 1) +
            (j + 1) * (p + j + 2).choose (p + 1) * (p + j + 2).choose (p + 1 + 1) : ℕ) : ℝ) := by
        exact_mod_cast hIH
      push_cast at rIH
      rw [hVp, hW] at rIH
      rw [hVp] at rm2
      rw [← Nat.cast_le (α := ℝ)]
      push_cast
      rw [hUp, hVp, hW]
      have hc : (0 : ℝ) < j + 1 := by positivity
      refine le_of_mul_le_mul_left ?_ hc
      have e1 := mul_le_mul_of_nonneg_left rm
        (by positivity : (0 : ℝ) ≤ (j + 1) * (p + 1 + 1) * (j + 1) *
          ((j + 2) * (p + 2) * t + (j + 1) * (j + 2) * t))
      have e2 := mul_le_mul_of_nonneg_left rm2
        (by positivity : (0 : ℝ) ≤ t * (j + 1) * (j + 2) * (p + 2) * (j + p + 3))
      have e3 := mul_le_mul_of_nonneg_left rIH (by positivity : (0 : ℝ) ≤ j + p + 3)
      linear_combination e1 + e2 + e3
    · obtain ⟨u, rfl⟩ : ∃ u, n = (p + j + 2).choose (p + 1 + 1) + u :=
        ⟨n - (p + j + 2).choose (p + 1 + 1), by omega⟩
      have hu : u ≤ (p + j + 2).choose (p + 1) := by omega
      have hc := minShadowOn_cone hu
      have hIH := ih p (j + 1) (by omega) u hu
      set m := minShadowOn (p + j + 2 + 1) (p + 1 + 1) ((p + j + 2).choose (p + 1 + 1) + u)
      set mp := minShadowOn (p + j + 2) (p + 1) u
      have rm : (m : ℝ) ≤ (p + j + 2).choose (p + 1) + mp := by exact_mod_cast hc
      have rIH : ((p + 1) * (j + 1) * (p + j + 2).choose (p + 1) * mp : ℕ) ≤
          (((j + 1 + 1) * (p + 1) * u * (p + j + 2).choose p +
            (j + 1 + 1) * (p + j + 2).choose p * (p + j + 2).choose (p + 1) : ℕ) : ℝ) := by
        exact_mod_cast hIH
      push_cast at rIH rm
      rw [hUp, hVp] at rIH
      rw [hVp] at rm
      rw [← Nat.cast_le (α := ℝ)]
      push_cast
      rw [hUp, hVp, hW]
      have hc : (0 : ℝ) < p + 1 := by positivity
      refine le_of_mul_le_mul_left ?_ hc
      have e1 := mul_le_mul_of_nonneg_left rm
        (by positivity : (0 : ℝ) ≤ (p + 1) * (p + 1 + 1) * (j + 1) *
          ((j + 2) * (p + 2) * t + (j + 1) * (j + 2) * t))
      have e3 := mul_le_mul_of_nonneg_left rIH (by positivity : (0 : ℝ) ≤ j + p + 3)
      have hS : (0 : ℝ) ≤ t * (j + 2) * (p + 1) * (p + 2) * (j + p + 3) *
          (j ^ 2 * t + 3 * j * t + 2 * t + u) := by positivity
      linear_combination e1 + e3 + hS

end BellSkandera
end SolBellFile10

section SolBellFile11

/-!
# Bell–Skandera: a discrete approximation to the binomial shadow bound

Write `rb y p` for the binomial coefficient `C(y, p)` with real top argument. `Approx p l` says:
if `m = C(y, p)` with `y ≥ p` real, then any `n` with `(p + 1) n ≤ m (y - p - l)` satisfies
`minShadow (p + 1) n ≤ m` (with a bound on the ground set needed for the induction). The
theorem of Shing and Xie (Theorem 3.1 of their paper) is the case `l = 1`. The proof here is
different and gives weaker constants for `p ≥ 4`, which are enough for the cell check:

* `approx_cascade`: `l = (a + 2) / (p + 1)` when `a ≤ y ≤ a + 1`, `a` an integer, from the cascade bound and a chord estimate;
* `approx_two`, `approx_quarter`: `l = (p + 1) / 4` for `p ≥ 2`;
* `approx_const`: `l = 2` for `p ≥ 6`.
-/

namespace BellSkandera

open Finset

/-- The binomial coefficient `C(y, p)` with real top argument. -/
noncomputable def rb (y : ℝ) (p : ℕ) : ℝ := ∏ i ∈ range p, (y - i) / (i + 1)

lemma rb_succ (y : ℝ) (p : ℕ) : rb y (p + 1) = rb y p * (y - p) / (p + 1) := by
  rw [rb, prod_range_succ, ← rb]; ring

lemma rb_succ_mul (y : ℝ) (p : ℕ) : rb y (p + 1) * (p + 1) = rb y p * (y - p) := by
  rw [rb_succ]; field_simp

lemma rb_one (y : ℝ) : rb y 1 = y := by simp [rb]

lemma rb_nat (n p : ℕ) : rb n p = n.choose p := by
  induction p with
  | zero => simp [rb]
  | succ p ih =>
    have h1 : rb n (p + 1) * (p + 1) = ((n.choose (p + 1) : ℕ) : ℝ) * (p + 1) := by
      rw [rb_succ_mul, ih]
      rcases le_or_gt p n with h | h
      · have := Nat.choose_succ_right_eq n p
        have h2 : ((n.choose (p + 1) * (p + 1) : ℕ) : ℝ) = ((n.choose p * (n - p) : ℕ) : ℝ) := by
          rw [this]
        push_cast [Nat.cast_sub h] at h2
        linarith
      · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]; simp
    have : (0 : ℝ) < p + 1 := by positivity
    exact mul_right_cancel₀ this.ne' h1

/-- Shifting both arguments. -/
lemma rb_shift (y : ℝ) (p : ℕ) : rb (y + 1) (p + 1) * (p + 1) = rb y p * (y + 1) := by
  induction p with
  | zero => simp [rb]
  | succ p ih =>
    have h1 := rb_succ_mul (y + 1) (p + 1)
    have h2 := rb_succ_mul y p
    have hp : (0 : ℝ) < p + 1 := by positivity
    push_cast at h1 ⊢
    apply mul_right_cancel₀ hp.ne'
    rw [h1]
    linear_combination (y - p) * ih - (y + 1) * h2

lemma rb_pos {y : ℝ} {p : ℕ} (hy : (p : ℝ) ≤ y) : 0 < rb y p := by
  refine prod_pos fun i hi => ?_
  have : (i : ℝ) + 1 ≤ p := by exact_mod_cast mem_range.1 hi
  apply div_pos <;> first | positivity | linarith

/-- Lower bound for the growth of `C(·, p)`. -/
lemma rb_growth {y a : ℝ} {p : ℕ} (hy : (p : ℝ) ≤ y) (hya : y ≤ a) :
    rb y p * (1 + (a - y) * ∑ j ∈ range p, 1 / (a - j)) ≤ rb a p := by
  induction p with
  | zero => simp [rb]
  | succ p ih =>
    push_cast at hy
    have hih := ih (by linarith)
    have hr := rb_pos (show (p : ℝ) ≤ y by linarith)
    have hS : 0 ≤ ∑ j ∈ range p, 1 / (a - j) := by
      refine sum_nonneg fun j hj => ?_
      have : (j : ℝ) + 1 ≤ p := by exact_mod_cast mem_range.1 hj
      apply div_nonneg <;> linarith
    rw [sum_range_succ, rb_succ, rb_succ, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    set S := ∑ j ∈ range p, 1 / (a - j)
    have hap : 0 < a - p := by linarith
    have hyp : 0 ≤ y - p := by linarith
    have hay : 0 ≤ a - y := by linarith
    have h1 : (y - p) * (1 / (a - p)) ≤ 1 := by
      rw [mul_one_div, div_le_one hap]; linarith
    have h2 : (y - p) * (1 + (a - y) * (S + 1 / (a - p))) ≤ (1 + (a - y) * S) * (a - p) := by
      have := mul_le_mul_of_nonneg_left h1 hay
      have h3 := mul_nonneg hay (mul_nonneg hay hS)
      nlinarith
    calc rb y p * (y - p) * (1 + (a - y) * (S + 1 / (a - p)))
        = rb y p * ((y - p) * (1 + (a - y) * (S + 1 / (a - p)))) := by ring
      _ ≤ rb y p * ((1 + (a - y) * S) * (a - p)) := mul_le_mul_of_nonneg_left h2 hr.le
      _ = rb y p * (1 + (a - y) * S) * (a - p) := by ring
      _ ≤ rb a p * (a - p) := mul_le_mul_of_nonneg_right hih hap.le

lemma rb_mono {y a : ℝ} {p : ℕ} (hy : (p : ℝ) ≤ y) (hya : y ≤ a) : rb y p ≤ rb a p := by
  refine Finset.prod_le_prod (fun i hi => ?_) fun i hi => ?_
  · have : (i : ℝ) + 1 ≤ p := by exact_mod_cast mem_range.1 hi
    apply div_nonneg <;> first | positivity | linarith
  · apply div_le_div_of_nonneg_right _ (by positivity); linarith

lemma rb_strictMono {y a : ℝ} {p : ℕ} (hp : 1 ≤ p) (hy : (p : ℝ) ≤ y) (hya : y < a) :
    rb y p < rb a p := by
  refine lt_of_lt_of_le ?_ (rb_growth hy hya.le)
  have hS : 0 < ∑ j ∈ range p, 1 / (a - j) := by
    refine sum_pos (fun j hj => ?_) ⟨0, mem_range.2 hp⟩
    have : (j : ℝ) + 1 ≤ p := by exact_mod_cast mem_range.1 hj
    apply div_pos <;> linarith
  have := mul_pos (rb_pos hy) (mul_pos (sub_pos.2 hya) hS)
  linarith

/-- The chord estimate: `C(a + t, p) ≥ C(a, p) (a + 1) / (a + 1 - p t)` for `0 ≤ t ≤ 1`. -/
lemma rb_chord {a t : ℝ} {p : ℕ} (hp : (p : ℝ) ≤ a) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (a + 1) * rb a p ≤ rb (a + t) p * (a + 1 - p * t) := by
  induction p with
  | zero => simp [rb]
  | succ p ih =>
    push_cast at hp ⊢
    have hih := ih (by linarith)
    have hr := rb_pos (show (p : ℝ) ≤ a + t by linarith)
    rw [rb_succ, rb_succ, mul_div_assoc', div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hk : (a - p) * (a + 1 - p * t) ≤ (a + t - p) * (a + 1 - (p + 1) * t) := by
      have : 0 ≤ t * ((p + 1) * (1 - t)) := mul_nonneg h0 (mul_nonneg (by positivity) (by linarith))
      nlinarith
    calc (a + 1) * (rb a p * (a - p)) = (a + 1) * rb a p * (a - p) := by ring
      _ ≤ rb (a + t) p * (a + 1 - p * t) * (a - p) :=
          mul_le_mul_of_nonneg_right hih (by linarith)
      _ = rb (a + t) p * ((a - p) * (a + 1 - p * t)) := by ring
      _ ≤ rb (a + t) p * ((a + t - p) * (a + 1 - (p + 1) * t)) := mul_le_mul_of_nonneg_left hk hr.le
      _ = _ := by ring

lemma continuous_rb (p : ℕ) : Continuous fun y => rb y p := by
  unfold rb; fun_prop

lemma exists_rb_eq {a p m : ℕ} (h1 : a.choose p ≤ m) (h2 : m ≤ (a + 1).choose p) :
    ∃ y : ℝ, (a : ℝ) ≤ y ∧ y ≤ a + 1 ∧ rb y p = m := by
  have h := intermediate_value_Icc (show (a : ℝ) ≤ a + 1 by linarith)
    (continuous_rb p).continuousOn
  have hm : (m : ℝ) ∈ Set.Icc (rb a p) (rb (a + 1) p) := by
    rw [show (a : ℝ) + 1 = ((a + 1 : ℕ) : ℝ) by push_cast; ring, rb_nat, rb_nat]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  obtain ⟨y, hy, hy2⟩ := h hm
  exact ⟨y, hy.1, hy.2, hy2⟩

/-- Every `m ≥ 1` lies between two consecutive binomial coefficients `C(a, p)`, `C(a + 1, p)`
with `a ≥ p`. If `m ≤ C(b, p)` with `b > p`, then `a < b`. -/
lemma exists_choose_bracket {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m) :
    ∃ a, p ≤ a ∧ a.choose p ≤ m ∧ m ≤ (a + 1).choose p ∧
      ∀ b, p < b → m ≤ b.choose p → a < b := by
  have hex : ∃ a, p ≤ a ∧ m ≤ (a + 1).choose p :=
    ⟨m + p, by omega, (le_choose_add m p hp).trans (Nat.choose_le_choose p (by omega))⟩
  classical
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, ?_, (Nat.find_spec hex).2, ?_⟩
  · by_cases h : Nat.find hex = p
    · rw [h, Nat.choose_self]; exact hm
    · have h1 := (Nat.find_spec hex).1
      have h2 := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      rw [not_and] at h2
      have h3 := h2 (by omega)
      rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at h3
      omega
  · intro b hb hmb
    have := Nat.find_min' hex (m := b - 1) ⟨by omega, by rwa [show b - 1 + 1 = b by omega]⟩
    omega

/-- The approximation property at top index `a`. -/
def ApproxAt (p a : ℕ) (l : ℝ) : Prop :=
  ∀ m n : ℕ, ∀ y : ℝ, (a : ℝ) ≤ y → y ≤ a + 1 → rb y p = m →
    (p + 1 : ℝ) * n ≤ m * (y - p - l) → minShadowOn (a + 1) (p + 1) n ≤ m

/-- The approximation property at rank `p` with loss `l`. -/
def Approx (p : ℕ) (l : ℝ) : Prop := ∀ a, p ≤ a → ApproxAt p a l

lemma ApproxAt.mono {p a : ℕ} {l l' : ℝ} (h : ApproxAt p a l) (hl : l ≤ l') : ApproxAt p a l' := by
  intro m n y h1 h2 h3 h4
  refine h m n y h1 h2 h3 (h4.trans ?_)
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

lemma approx_size {p a m n : ℕ} {y l : ℝ} (hl : 0 ≤ l) (hpa : p ≤ a) (h1 : (a : ℝ) ≤ y)
    (h2 : y ≤ a + 1) (h3 : rb y p = m) (h4 : (p + 1 : ℝ) * n ≤ m * (y - p - l)) :
    n ≤ (a + 1).choose (p + 1) := by
  have hpa' : (p : ℝ) ≤ a := by exact_mod_cast hpa
  have hm : (m : ℝ) ≤ rb (a + 1) p := by rw [← h3]; exact rb_mono (by linarith) h2
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have h5 : (p + 1 : ℝ) * n ≤ (p + 1) * rb (a + 1) (p + 1) := by
    rw [mul_comm (p + 1 : ℝ) (rb _ _), rb_succ_mul]
    calc (p + 1 : ℝ) * n ≤ m * (y - p - l) := h4
      _ ≤ m * (a + 1 - p) := mul_le_mul_of_nonneg_left (by linarith) hm0
      _ ≤ _ := mul_le_mul_of_nonneg_right hm (by linarith)
  have h6 := le_of_mul_le_mul_left h5 (by positivity)
  rw [show (a : ℝ) + 1 = ((a + 1 : ℕ) : ℝ) by push_cast; ring, rb_nat] at h6
  exact_mod_cast h6

lemma minShadowOn_zero (N h : ℕ) : minShadowOn N h 0 = 0 := by
  have := minShadowOn_le (N := N) (h := h) (A := ∅) (empty_subset _)
  simpa using this

/-- At top index `a = p`, loss one suffices trivially. -/
lemma approx_self {p : ℕ} {l : ℝ} (hl : 1 ≤ l) : ApproxAt p p l := by
  intro m n y h1 h2 h3 h4
  have h5 : (p + 1 : ℝ) * n ≤ 0 :=
    h4.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
  have h6 : (n : ℝ) ≤ 0 := by
    by_contra h; push Not at h
    have : 0 < (p + 1 : ℝ) * n := by positivity
    linarith
  have : n = 0 := by exact_mod_cast le_antisymm h6 (by positivity)
  subst this
  rw [minShadowOn_zero]; exact Nat.zero_le _

/-- The approximation from the cascade bound: at top index `a` the loss `(a + 2) / (p + 1)`
suffices. -/
lemma approx_cascade {p a : ℕ} (hpa : p ≤ a) {l : ℝ} (hl : (a + 2 : ℝ) / (p + 1) ≤ l) :
    ApproxAt p a l := by
  have hp1 : (0 : ℝ) < p + 1 := by positivity
  have hpa' : (p : ℝ) ≤ a := by exact_mod_cast hpa
  rcases Nat.eq_or_lt_of_le hpa with rfl | hlt
  · refine approx_self (le_trans ?_ hl)
    rw [le_div_iff₀ hp1]; linarith
  intro m n y h1 h2 h3 h4
  obtain ⟨j, rfl⟩ : ∃ j, a = p + j := ⟨a - p, by omega⟩
  have hl0 : 0 ≤ l := le_trans (by positivity) hl
  have hn := approx_size hl0 hpa h1 h2 h3 h4
  have hc := cascade_on (p + j + 1) p j rfl n hn
  set S := minShadowOn (p + j + 1) (p + 1) n
  have hV : (0 : ℝ) < (p + j + 1).choose (p + 1) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hUV : ((p + j + 1).choose (p + 1) : ℝ) * (p + 1) = (p + j + 1).choose p * (j + 1) := by
    have := Nat.choose_succ_right_eq (p + j + 1) p
    rw [show p + j + 1 - p = j + 1 by omega] at this
    exact_mod_cast this
  have hVa : ((p + j + 1).choose (p + 1) : ℝ) * (p + 1) = rb (p + j : ℕ) p * ((p + j : ℕ) + 1) := by
    rw [← rb_shift, ← rb_nat]; push_cast; ring
  have hc' : (p + 1 : ℝ) * j * (p + j + 1).choose (p + 1) * S ≤
      (j + 1) * (p + 1) * n * (p + j + 1).choose p +
        (j + 1) * (p + j + 1).choose p * (p + j + 1).choose (p + 1) := by exact_mod_cast hc
  set V : ℝ := (((p + j + 1).choose (p + 1) : ℕ) : ℝ)
  set U : ℝ := (((p + j + 1).choose p : ℕ) : ℝ)
  have h5 : (j : ℝ) * S ≤ (p + 1) * n + V := by
    have : (V * (p + 1)) * (j * S) ≤ (V * (p + 1)) * ((p + 1) * n + V) := by
      calc (V * (p + 1)) * (j * S) = (p + 1 : ℝ) * j * V * S := by ring
        _ ≤ _ := hc'
        _ = (U * (j + 1)) * ((p + 1) * n + V) := by ring
        _ = _ := by rw [← hUV]
    exact le_of_mul_le_mul_left this (by positivity)
  have hch := rb_chord (a := (p + j : ℕ)) (t := y - (p + j : ℕ)) (p := p)
    (by push_cast; linarith) (by linarith) (by linarith)
  rw [add_sub_cancel, h3] at hch
  push_cast at *
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hly : (y + 1) / (p + 1) ≤ l :=
    le_trans (div_le_div_of_nonneg_right (by linarith) hp1.le) hl
  have h6 : (p + 1 : ℝ) * n + V ≤ j * m := by
    have h7 : V * (p + 1) ≤ m * (p + j + 1 - p * (y - (p + j))) := by rw [hVa]; linarith
    have h8 : V ≤ m * ((p + j + 1 - p * (y - (p + j))) / (p + 1)) := by
      rw [mul_div_assoc', le_div_iff₀ hp1]; exact h7
    have h9 : (p + 1 : ℝ) * n ≤ m * (y - p - (y + 1) / (p + 1)) :=
      h4.trans (mul_le_mul_of_nonneg_left (by linarith) hm0)
    have h10 : (y - p - (y + 1) / (p + 1)) + (p + j + 1 - p * (y - (p + j))) / (p + 1) = (j : ℝ) := by
      field_simp; ring
    calc _ ≤ m * (y - p - (y + 1) / (p + 1)) + m * ((p + j + 1 - p * (y - (p + j))) / (p + 1)) :=
          add_le_add h9 h8
      _ = m * ((y - p - (y + 1) / (p + 1)) + (p + j + 1 - p * (y - (p + j))) / (p + 1)) := by ring
      _ = _ := by rw [h10]; ring
  have hj : (0 : ℝ) < j := by
    have : 0 < j := by omega
    exact_mod_cast this
  exact_mod_cast le_of_mul_le_mul_left (h5.trans h6) hj

/-- The induction step from rank `P` to rank `P + 1`. -/
lemma approx_step {P a : ℕ} {l l' : ℝ} (hP : 1 ≤ P) (ha : P + 1 ≤ a) (hl : 0 ≤ l) (hl' : 0 ≤ l')
    (h : Approx P l')
    (hstar : ∀ r : ℕ, ∀ y : ℝ, 1 ≤ r → (P : ℝ) ≤ y → y ≤ a → rb y P = r →
      r * (a - y + l') * (P + 2) ≤ l * (P + 1) * (rb a (P + 1) + r)) :
    ApproxAt (P + 1) a l := by
  intro m n y h1 h2 h3 h4
  have haR : (P : ℝ) + 1 ≤ a := by exact_mod_cast ha
  have hsz := approx_size hl ha h1 h2 h3 h4
  have hMm : a.choose (P + 1) ≤ m := by
    have : rb a (P + 1) ≤ rb y (P + 1) := rb_mono (by push_cast; linarith) h1
    rw [h3, rb_nat] at this; exact_mod_cast this
  have hmM : m ≤ (a + 1).choose (P + 1) := by
    have : rb y (P + 1) ≤ rb (a + 1) (P + 1) := rb_mono (by push_cast; linarith) h2
    rw [h3, show (a : ℝ) + 1 = ((a + 1 : ℕ) : ℝ) by push_cast; ring, rb_nat] at this
    exact_mod_cast this
  by_cases hsmall : n ≤ a.choose (P + 1 + 1)
  · exact ((minShadowOn_le_of_le (Nat.le_succ a) hsmall).trans (minShadowOn_le_choose hsmall)).trans
      hMm
  push Not at hsmall
  obtain ⟨u, rfl⟩ : ∃ u, n = a.choose (P + 1 + 1) + u := ⟨n - a.choose (P + 1 + 1), by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, m = a.choose (P + 1) + r := ⟨m - a.choose (P + 1), by omega⟩
  have hu1 : 1 ≤ u := by omega
  have hrle : r ≤ a.choose P := by have := Nat.choose_succ_succ' a P; omega
  have hule : u ≤ a.choose (P + 1) := by have := Nat.choose_succ_succ' a (P + 1); omega
  -- the chord bound on `u`
  have hch := rb_chord (a := a) (t := y - a) (p := P + 1) (by push_cast; linarith)
    (by linarith) (by linarith)
  rw [add_sub_cancel, h3] at hch
  have hK := rb_succ_mul a (P + 1)
  have hM : ((a.choose (P + 1) : ℕ) : ℝ) = rb a (P + 1) := (rb_nat _ _).symm
  have hW : ((a.choose (P + 1 + 1) : ℕ) : ℝ) = rb a (P + 1 + 1) := (rb_nat _ _).symm
  push_cast at h4 hch hK
  rw [hM] at h4 hch
  rw [hW] at h4
  set M := rb a (P + 1)
  set W := rb a (P + 1 + 1)
  have hP1 : (0 : ℝ) < P + 1 := by positivity
  have hub : (P + 1 : ℝ) * (P + 2) * u ≤ r * (a - P) * (P + 2) - l * (P + 1) * (M + r) := by
    nlinarith
  have hr1 : 1 ≤ r := by
    by_contra h0
    have : r = 0 := by omega
    subst this
    have hu0 : (1 : ℝ) ≤ u := by exact_mod_cast hu1
    have hM0 : 0 ≤ M := (rb_pos (by push_cast; linarith)).le
    have h5 : 0 ≤ l * (P + 1) * M := by positivity
    have h6 : 0 < (P + 1 : ℝ) * (P + 2) * u := by positivity
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_sub] at hub
    linarith
  obtain ⟨a', ha'1, ha'2, ha'3, ha'4⟩ := exists_choose_bracket hP hr1
  have ha' : a' < a := ha'4 a (by omega) hrle
  obtain ⟨y', hy1, hy2, hy3⟩ := exists_rb_eq ha'2 ha'3
  have ha'R : (P : ℝ) ≤ a' := by exact_mod_cast ha'1
  have ha''R : (a' : ℝ) + 1 ≤ a := by exact_mod_cast ha'
  have hs := hstar r y' hr1 (by linarith) (by linarith) hy3
  have hu2 : (P + 1 : ℝ) * u ≤ r * (y' - P - l') := by
    have h2 : (0 : ℝ) < P + 2 := by positivity
    refine le_of_mul_le_mul_right ?_ h2
    linarith
  have hrec := h a' ha'1 r u y' hy1 hy2 hy3 hu2
  have husz := approx_size hl' ha'1 hy1 hy2 hy3 hu2
  exact (minShadowOn_cone hule).trans
    (Nat.add_le_add_left ((minShadowOn_le_of_le ha' husz).trans hrec) _)

lemma approx_one : Approx 1 0 := by
  intro a ha m n y h1 h2 h3 h4
  rw [rb_one] at h3
  subst h3
  have hma : m ≤ a + 1 := by exact_mod_cast h2
  have h5 : n ≤ m.choose 2 := by
    have := two_mul_choose_two m
    have hm1 : 1 ≤ m := by
      have : a ≤ m := by exact_mod_cast h1
      omega
    have h6 : 2 * n ≤ m * (m - 1) := by
      rw [← Nat.cast_le (α := ℝ)]; push_cast [Nat.cast_sub hm1]; push_cast at h4; linarith
    omega
  have := (minShadowOn_le_of_le hma h5).trans (minShadowOn_le_choose h5)
  simpa using this

lemma approx_two : Approx 2 (3 / 4) := by
  intro a ha
  refine approx_step (P := 1) le_rfl ha (by norm_num) le_rfl approx_one ?_
  intro r y hr hy hya h
  rw [rb_one] at h; subst h
  have hC := two_mul_choose_two a
  have hC' : (2 : ℝ) * rb a 2 = a * (a - 1) := by
    rw [rb_nat]
    have : ((2 * a.choose 2 : ℕ) : ℝ) = ((a * (a - 1) : ℕ) : ℝ) := by rw [hC]
    push_cast [Nat.cast_sub (show 1 ≤ a by omega)] at this
    exact this
  have hint : (0 : ℝ) ≤ ((a : ℝ) - 2 * r) * ((a : ℝ) - 2 * r - 1) := by
    have : (0 : ℤ) ≤ ((a : ℤ) - 2 * r) * ((a : ℤ) - 2 * r - 1) := by
      rcases le_or_gt ((a : ℤ) - 2 * r) 0 with h | h
      · nlinarith
      · nlinarith
    exact_mod_cast this
  push_cast
  norm_num
  nlinarith

/-- The key inequality for `approx_quarter`. -/
lemma quarter_key (P : ℕ) (hP : 3 ≤ P) : ∀ a y : ℝ, (P : ℝ) + 2 ≤ a → (P : ℝ) ≤ y → y ≤ a →
    4 * rb y P * (a - y) ≤ rb a P * (a - P) := by
  induction P, hP using Nat.le_induction with
  | base =>
    intro a y ha hy hya
    have e : ∀ z : ℝ, rb z 3 = z * (z - 1) * (z - 2) / 6 := by
      intro z; simp only [rb, prod_range_succ, prod_range_zero]; push_cast; ring
    rw [e, e]
    push_cast at *
    obtain ⟨t, rfl⟩ : ∃ t, a = y + t := ⟨a - y, by ring⟩
    have ht : 0 ≤ t := by linarith
    obtain ⟨w, rfl⟩ : ∃ w, y = w + 3 := ⟨y - 3, by ring⟩
    have hw : 0 ≤ w := by linarith
    have key : 4 * ((w + 3) * (w + 2) * (w + 1)) * t ≤
        (w + 3 + t) * (w + 2 + t) * (w + 1 + t) * (w + t) := by
      have h2 : 2 ≤ w + t := by linarith
      nlinarith [mul_nonneg hw ht, sq_nonneg (w - 3 * t), sq_nonneg (w + 1 - 3 * t),
        mul_nonneg hw (sq_nonneg (w - 3 * t)), mul_nonneg ht (sq_nonneg (w - 3 * t)),
        mul_nonneg (mul_nonneg hw ht) (sub_nonneg.2 h2), mul_nonneg hw (sub_nonneg.2 h2),
        mul_nonneg ht (sub_nonneg.2 h2), sq_nonneg (w ^ 2 - 3 * w * t), sq_nonneg (w - t),
        sq_nonneg (t - 1), mul_nonneg ht (sq_nonneg (t - 1)), mul_nonneg hw (sq_nonneg (t - 1)),
        sq_nonneg (w * t), sq_nonneg (t ^ 2 - t), mul_nonneg ht (sq_nonneg (w - t)),
        mul_nonneg hw (sq_nonneg (w - t))]
    nlinarith
  | succ P hP ih =>
    intro a y ha hy hya
    push_cast at ha hy
    have h := ih (a - 1) (y - 1) (by linarith) (by linarith) (by linarith)
    have e1 := rb_shift (a - 1) P
    have e2 := rb_shift (y - 1) P
    rw [sub_add_cancel] at e1 e2
    have hp : (0 : ℝ) < P + 1 := by positivity
    have hP3 : (3 : ℝ) ≤ P := by exact_mod_cast hP
    refine le_of_mul_le_mul_right ?_ hp
    have hr := rb_pos (show (P : ℝ) ≤ y - 1 by linarith)
    have hr' := rb_pos (show (P : ℝ) ≤ a - 1 by linarith)
    push_cast
    calc 4 * rb y (P + 1) * (a - y) * (P + 1)
        = 4 * (rb y (P + 1) * (P + 1)) * (a - y) := by ring
      _ = 4 * rb (y - 1) P * (a - 1 - (y - 1)) * y := by rw [e2]; ring
      _ ≤ rb (a - 1) P * (a - 1 - P) * y := mul_le_mul_of_nonneg_right h (by linarith)
      _ ≤ rb (a - 1) P * (a - 1 - P) * a :=
          mul_le_mul_of_nonneg_left hya (mul_nonneg hr'.le (by linarith))
      _ = (rb a (P + 1) * (P + 1)) * (a - 1 - P) := by rw [e1]; ring
      _ = _ := by ring

lemma approx_three : Approx 3 1 := by
  intro a ha
  rcases Nat.eq_or_lt_of_le ha with rfl | ha4
  · exact approx_self le_rfl
  refine approx_step (P := 2) (by norm_num) ha (by norm_num) (by norm_num) approx_two ?_
  intro r y hr hy hya h
  have e2 : ∀ z : ℝ, rb z 2 = z * (z - 1) / 2 := by
    intro z; simp only [rb, prod_range_succ, prod_range_zero]; push_cast; ring
  have e3 : rb a 3 = a * (a - 1) * (a - 2) / 6 := by
    simp only [rb, prod_range_succ, prod_range_zero]; push_cast; ring
  rw [e2] at h
  push_cast at *
  norm_num
  rw [e3]
  suffices hs : 4 * r * (a - y) ≤ (a : ℝ) * (a - 1) * (a - 2) / 2 by linarith
  have ha4' : (4 : ℝ) ≤ a := by exact_mod_cast ha4
  rcases Nat.eq_or_lt_of_le ha4 with h4 | h5
  · have h4' : (a : ℝ) = 4 := by exact_mod_cast h4.symm
    rw [h4'] at hya ⊢
    -- `r (4 - y) ≤ 3` for integers `r`
    suffices (r : ℝ) * (4 - y) ≤ 3 by linarith
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    by_contra hcon
    push Not at hcon
    have hr6 : (r : ℝ) ≤ 6 := by nlinarith
    have hr6' : r ≤ 6 := by exact_mod_cast hr6
    interval_cases r <;> push_cast at * <;> nlinarith
  · have h5' : (5 : ℝ) ≤ a := by exact_mod_cast h5
    rw [← h]
    clear e3
    generalize (a : ℝ) = A at *
    obtain ⟨t, rfl⟩ : ∃ t, A = y + t := ⟨A - y, by ring⟩
    have ht0 : 0 ≤ t := by linarith
    obtain ⟨w, rfl⟩ : ∃ w, y = w + 2 := ⟨y - 2, by ring⟩
    have hw : 0 ≤ w := by linarith
    have h3 : 3 ≤ w + t := by linarith
    have key : 4 * ((w + 2) * (w + 1)) * t ≤ (w + 2 + t) * (w + 1 + t) * (w + t) := by
      nlinarith [mul_nonneg hw ht0, sq_nonneg (w - 2 * t), sq_nonneg (w - t),
        mul_nonneg hw (sq_nonneg (w - t)), mul_nonneg ht0 (sq_nonneg (w - 2 * t)),
        mul_nonneg hw (sub_nonneg.2 h3), mul_nonneg ht0 (sub_nonneg.2 h3),
        mul_nonneg hw (sq_nonneg (w - 2 * t)), mul_nonneg ht0 (sq_nonneg (w - t)),
        sq_nonneg (t - 1), sq_nonneg (w + 1 - 2 * t)]
    nlinarith

/-- Loss `(p + 1) / 4` for every rank `p ≥ 2`. -/
theorem approx_quarter (p : ℕ) (hp : 2 ≤ p) : Approx p ((p + 1) / 4) := by
  induction p, hp using Nat.le_induction with
  | base => have := approx_two; norm_num; exact this
  | succ P hP ih =>
    rcases Nat.eq_or_lt_of_le hP with rfl | hP3
    · have := approx_three; norm_num; exact this
    have hP3' : (3 : ℝ) ≤ P := by exact_mod_cast hP3
    intro a ha
    rcases Nat.eq_or_lt_of_le ha with rfl | ha2
    · exact approx_self (by push_cast; linarith)
    have ha2' : (P : ℝ) + 2 ≤ a := by exact_mod_cast ha2
    refine approx_step (by omega) ha (by positivity) (by positivity) ih ?_
    intro r y hr hy hya h
    have hk := quarter_key P hP3 a y ha2' hy hya
    have e := rb_succ_mul a P
    rw [h] at hk
    push_cast
    have h1 : 4 * r * (a - y) ≤ rb a (P + 1) * (P + 1) := by rw [e]; exact hk
    have := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ (P + 2) / 4 by positivity)
    linarith

/-- The reciprocal sum bound used for `approx_const`. -/
lemma sum_inv_ge {a : ℝ} {P : ℕ} (hP : 1 ≤ P) (ha : (P : ℝ) ≤ a) :
    P / (a - (P - 1) / 2) ≤ ∑ j ∈ range P, 1 / (a - j) := by
  have hP' : (1 : ℝ) ≤ P := by exact_mod_cast hP
  set s := a - (P - 1) / 2 with hs
  have hs0 : 0 < s := by linarith
  have hsum : ∑ j ∈ range P, (a - j) = P * s := by
    have h1 : ∀ n : ℕ, ∑ j ∈ range n, (a - j) = n * (a - (n - 1) / 2) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
    exact h1 P
  calc P / s = ∑ j ∈ range P, (2 / s - (a - j) / s ^ 2) := by
        rw [sum_sub_distrib, ← sum_div _ _ (s ^ 2), hsum, sum_const, card_range, nsmul_eq_mul]
        field_simp; ring
    _ ≤ _ := by
        refine sum_le_sum fun j hj => ?_
        have : (j : ℝ) + 1 ≤ P := by exact_mod_cast mem_range.1 hj
        have haj : 0 < a - j := by linarith
        rw [div_sub_div _ _ hs0.ne' (by positivity), div_le_div_iff₀ (by positivity) haj]
        have := mul_nonneg hs0.le (sq_nonneg (s - (a - j)))
        nlinarith

/-- Loss `2` for every rank `p ≥ 6`. -/
theorem approx_const (p : ℕ) (hp : 6 ≤ p) : Approx p 2 := by
  induction p, hp using Nat.le_induction with
  | base => exact fun a ha => (approx_quarter 6 (by norm_num) a ha).mono (by norm_num)
  | succ P hP ih =>
    intro a ha
    have hP6 : (6 : ℝ) ≤ P := by exact_mod_cast hP
    by_cases hsmall : a ≤ 2 * (P + 1)
    · refine approx_cascade ha ?_
      have : (a : ℝ) ≤ 2 * (P + 1) := by exact_mod_cast hsmall
      push_cast
      rw [div_le_iff₀ (by positivity)]; linarith
    have ha3 : (2 : ℝ) * P + 3 ≤ a := by
      have : 2 * P + 3 ≤ a := by omega
      exact_mod_cast this
    refine approx_step (by omega) ha (by norm_num) (by norm_num) ih ?_
    intro r y hr hy hya h
    have hg := rb_growth hy hya
    have hS := sum_inv_ge (P := P) (a := a) (by omega) (by linarith)
    set S := ∑ j ∈ range P, 1 / ((a : ℝ) - j)
    set s := (a : ℝ) - (P - 1) / 2 with hs
    have hs0 : 0 < s := by linarith
    have ht : 0 ≤ (a : ℝ) - y := by linarith
    have hr0 : (0 : ℝ) ≤ r := by positivity
    have e := rb_succ_mul a P
    rw [h] at hg
    have h1 : ((P : ℝ) + 2) ≤ 2 * (a - P) * S := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hS (by linarith))
      rw [mul_div_assoc', le_div_iff₀ hs0, hs]
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ P - 2 by linarith) (sub_nonneg.2 ha3)]
    have h2 : (a - y + 2) * (P + 2) ≤ 2 * (a - P) * (1 + (a - y) * S) := by
      have := mul_le_mul_of_nonneg_left h1 ht
      nlinarith
    calc r * (a - y + 2) * (P + 2) = r * ((a - y + 2) * (P + 2)) := by ring
      _ ≤ r * (2 * (a - P) * (1 + (a - y) * S)) := mul_le_mul_of_nonneg_left h2 hr0
      _ = 2 * (a - P) * (r * (1 + (a - y) * S)) := by ring
      _ ≤ 2 * (a - P) * rb a P := mul_le_mul_of_nonneg_left hg (by linarith)
      _ = 2 * (P + 1) * rb a (P + 1) := by linarith
      _ ≤ _ := by
          have : 0 ≤ 2 * ((P : ℝ) + 1) * r := by positivity
          linarith

/-- The approximation in the form used below: `C(y, p) ≤ m` and `(p + 1) n ≤ m (y - p - l)`
give `minShadow (p + 1) n ≤ m`. -/
theorem Approx.minShadow_le {p : ℕ} {l : ℝ} (h : Approx p l) (hp : 1 ≤ p) (hl : 0 ≤ l)
    {y : ℝ} (hy : (p : ℝ) ≤ y) {m n : ℕ} (hm : rb y p ≤ m)
    (hn : (p + 1 : ℝ) * n ≤ m * (y - p - l)) : minShadow (p + 1) n ≤ m := by
  have hm1 : 1 ≤ m := by
    have : (0 : ℝ) < m := (rb_pos hy).trans_le hm
    exact_mod_cast this
  obtain ⟨a, ha1, ha2, ha3, -⟩ := exists_choose_bracket hp hm1
  obtain ⟨z, hz1, hz2, hz3⟩ := exists_rb_eq ha2 ha3
  have hpa : (p : ℝ) ≤ a := by exact_mod_cast ha1
  have hyz : y ≤ z := by
    by_contra hlt; push Not at hlt
    have := rb_strictMono hp (by linarith) hlt
    linarith
  have hn' : (p + 1 : ℝ) * n ≤ m * (z - p - l) :=
    hn.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  exact (minShadow_le_minShadowOn (approx_size hl ha1 hz1 hz2 hz3 hn')).trans
    (h a ha1 m n z hz1 hz2 hz3 hn')

end BellSkandera
end SolBellFile11

section SolBellFile12

/-!
# Bell–Skandera: linear bounds for shadows

For positive integers `a, b` the cone construction gives `b * minShadow h n ≤ a * n + W` for
every `n`, where `W` is the sum over `j < h` of the maxima over `A` of
`b C(A, j) - a C(A, j + 1)` (`minShadow_linear`). The maximum is attained at
`A = j + ⌊j b / a⌋` (`choose_linear_le`). The function `psi` computes `W` (`minShadow_psi`).
-/

namespace BellSkandera

open Finset

lemma minShadowOn_rank_zero (N n : ℕ) (hn : n ≤ 1) : minShadowOn N 0 n = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hn with rfl | rfl
  · have := minShadowOn_le (N := N) (h := 0) (A := ∅) (empty_subset _)
    simpa using this
  · have := minShadowOn_le (N := N) (h := 0) (A := {∅}) (by simp)
    simpa using this

theorem minShadowOn_linear {a b : ℕ} {w : ℕ → ℕ}
    (hw : ∀ j A : ℕ, b * A.choose j ≤ a * A.choose (j + 1) + w j) :
    ∀ N h n, n ≤ N.choose h → b * minShadowOn N h n ≤ a * n + ∑ j ∈ range h, w j := by
  intro N
  induction N with
  | zero =>
    intro h n hn
    rcases h with _ | h
    · rw [minShadowOn_rank_zero _ _ (by simpa using hn)]; simp
    · have : n = 0 := by simpa using hn
      subst this
      have := minShadowOn_le (N := 0) (h := h + 1) (A := ∅) (empty_subset _)
      have h0 : minShadowOn 0 (h + 1) 0 = 0 := by simpa using this
      rw [h0]; simp
  | succ N ih =>
    intro h n hn
    rcases h with _ | h
    · rw [minShadowOn_rank_zero _ _ (by simpa using hn)]; simp
    by_cases hs : n ≤ N.choose (h + 1)
    · exact (Nat.mul_le_mul_left b (minShadowOn_le_of_le (Nat.le_succ N) hs)).trans (ih _ _ hs)
    · push Not at hs
      obtain ⟨u, rfl⟩ : ∃ u, n = N.choose (h + 1) + u := ⟨n - N.choose (h + 1), by omega⟩
      have hu : u ≤ N.choose h := by have := Nat.choose_succ_succ' N h; omega
      have h1 := Nat.mul_le_mul_left b (minShadowOn_cone hu)
      have h2 := ih h u hu
      have h3 := hw h N
      rw [sum_range_succ]
      nlinarith

theorem minShadow_linear {a b : ℕ} {w : ℕ → ℕ}
    (hw : ∀ j A : ℕ, b * A.choose j ≤ a * A.choose (j + 1) + w j) {h : ℕ} (hh : 1 ≤ h) (n : ℕ) :
    b * minShadow h n ≤ a * n + ∑ j ∈ range h, w j :=
  (Nat.mul_le_mul_left b (minShadow_le_minShadowOn (le_choose_add n h hh))).trans
    (minShadowOn_linear hw _ _ _ (le_choose_add n h hh))

/-- The maximizing index. -/
def topIdx (a b j : ℕ) : ℕ := j + j * b / a

lemma le_topIdx (a b j : ℕ) : j ≤ topIdx a b j := Nat.le_add_right _ _

/-- `b C(A, j) - a C(A, j + 1)` is largest at `A = topIdx a b j`. -/
lemma choose_linear_le {a b : ℕ} (ha : 0 < a) (j A : ℕ) :
    (b : ℤ) * A.choose j - a * A.choose (j + 1) ≤
      b * (topIdx a b j).choose j - a * (topIdx a b j).choose (j + 1) := by
  rcases j with _ | j
  · simp [topIdx]; positivity
  set T := topIdx a b (j + 1) with hT
  have hTv : T = j + 1 + (j + 1) * b / a := rfl
  set f : ℕ → ℤ := fun A => (b : ℤ) * A.choose (j + 1) - a * A.choose (j + 1 + 1) with hf
  have hdiff : ∀ A, f (A + 1) - f A = b * A.choose j - a * A.choose (j + 1) := by
    intro A
    simp only [hf, Nat.choose_succ_succ' A]
    push_cast; ring
  have hmul : ∀ A, j ≤ A → ((A.choose (j + 1) : ℕ) : ℤ) * (j + 1) = A.choose j * (A - j) := by
    intro A hA
    have h1 : ((A.choose (j + 1) * (j + 1) : ℕ) : ℤ) = ((A.choose j * (A - j) : ℕ) : ℤ) := by
      rw [Nat.choose_succ_right_eq]
    push_cast [Nat.cast_sub hA] at h1
    exact h1
  have hup : ∀ A, A < T → f A ≤ f (A + 1) := by
    intro A hA
    have hd := hdiff A
    rcases Nat.lt_or_ge A j with h | h
    · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)] at hd
      simp at hd; omega
    · have h1 : (A - j) ≤ (j + 1) * b / a := by omega
      rw [Nat.le_div_iff_mul_le ha] at h1
      have h2 : ((A : ℤ) - j) * a ≤ (j + 1) * b := by
        have : (((A - j) * a : ℕ) : ℤ) ≤ (((j + 1) * b : ℕ) : ℤ) := by exact_mod_cast h1
        push_cast [Nat.cast_sub h] at this; exact this
      have h3 := hmul A h
      have hc : (0 : ℤ) ≤ A.choose j := by positivity
      have h4 : 0 ≤ ((b : ℤ) * A.choose j - a * A.choose (j + 1)) * (j + 1) := by
        have := mul_nonneg hc (sub_nonneg.2 h2)
        linear_combination this + (a : ℤ) * h3
      have := nonneg_of_mul_nonneg_left h4 (by positivity)
      linarith
  have hdown : ∀ A, T ≤ A → f (A + 1) ≤ f A := by
    intro A hA
    have hd := hdiff A
    have h : j ≤ A := (Nat.le_succ j).trans ((le_topIdx a b (j + 1)).trans hA)
    have h1 : (j + 1) * b / a < A - j := by omega
    rw [Nat.div_lt_iff_lt_mul ha] at h1
    have h2 : ((j : ℤ) + 1) * b ≤ (A - j) * a := by
      have : (((j + 1) * b : ℕ) : ℤ) ≤ (((A - j) * a : ℕ) : ℤ) := by exact_mod_cast h1.le
      push_cast [Nat.cast_sub h] at this; exact this
    have h3 := hmul A h
    have hc : (0 : ℤ) ≤ A.choose j := by positivity
    have h4 : 0 ≤ ((a : ℤ) * A.choose (j + 1) - b * A.choose j) * (j + 1) := by
      have := mul_nonneg hc (sub_nonneg.2 h2)
      linear_combination this - (a : ℤ) * h3
    have := nonneg_of_mul_nonneg_left h4 (by positivity)
    linarith
  change f A ≤ f T
  rcases le_total A T with h | h
  · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h
    have : ∀ e, A + e ≤ T → f A ≤ f (A + e) := by
      intro e
      induction e with
      | zero => intro _; exact le_rfl
      | succ e ih => intro h; exact (ih (by omega)).trans (hup _ (by omega))
    rw [he]; exact this e (by omega)
  · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h
    have : ∀ e, f (T + e) ≤ f T := by
      intro e
      induction e with
      | zero => exact le_rfl
      | succ e ih => exact (hdown _ (Nat.le_add_right _ _)).trans ih
    rw [he]; exact this e

/-- `raise d X J c` is `C(X + d, J)` when `c = C(X, J)` and `J ≤ X`. -/
def raise : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, c => c
  | d + 1, X, J, c => raise d (X + 1) J (c * (X + 1) / (X + 1 - J))

lemma raise_eq (d : ℕ) : ∀ X J, J ≤ X → raise d X J (X.choose J) = (X + d).choose J := by
  induction d with
  | zero => intro X J _; rfl
  | succ d ih =>
    intro X J h
    have h1 := Nat.choose_mul_succ_eq X J
    rw [raise, h1, Nat.mul_div_cancel _ (by omega), ih (X + 1) J (by omega)]
    congr 1; omega

/-- The largest value of `b C(A, j) - a C(A, j + 1)`, from `c = C(A, j)` at `A = topIdx a b j`. -/
def wVal (a b j A c : ℕ) : ℕ := c * (b * (j + 1) - a * (A - j)) / (j + 1)

/-- `psi a b t j A c s` adds to `s` the values `wVal` for `t` indices starting with `j`, where
`A = topIdx a b j` and `c = C(A, j)`. -/
def psi (a b : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, s => s
  | t + 1, j, A, c, s =>
      psi a b t (j + 1) (topIdx a b (j + 1))
        (raise (topIdx a b (j + 1) - (A + 1)) (A + 1) (j + 1) (c * (A + 1) / (j + 1)))
        (s + wVal a b j A c)

lemma topIdx_succ (a b j : ℕ) : topIdx a b j + 1 ≤ topIdx a b (j + 1) := by
  have : j * b / a ≤ (j + 1) * b / a := Nat.div_le_div_right (by nlinarith)
  simp only [topIdx]; omega

lemma psi_eq (a b t : ℕ) : ∀ j s, psi a b t j (topIdx a b j) ((topIdx a b j).choose j) s =
    s + ∑ i ∈ range t, wVal a b (j + i) (topIdx a b (j + i)) ((topIdx a b (j + i)).choose (j + i)) := by
  induction t with
  | zero => intro j s; simp [psi]
  | succ t ih =>
    intro j s
    have h1 : (topIdx a b j).choose j * (topIdx a b j + 1) / (j + 1) =
        (topIdx a b j + 1).choose (j + 1) := by
      rw [mul_comm, Nat.add_one_mul_choose_eq, Nat.mul_div_cancel _ (by omega)]
    rw [psi, h1, raise_eq _ _ _ (Nat.succ_le_succ (le_topIdx a b j)),
      Nat.add_sub_cancel' (topIdx_succ a b j), ih, sum_range_succ', add_assoc]
    congr 1
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [show j + 1 + i = j + (i + 1) by omega]

lemma wVal_spec {a b : ℕ} (ha : 0 < a) (j A : ℕ) :
    b * A.choose j ≤ a * A.choose (j + 1) +
      wVal a b j (topIdx a b j) ((topIdx a b j).choose j) := by
  have h := choose_linear_le (b := b) ha j A
  set T := topIdx a b j with hT
  have hTv : T = j + j * b / a := rfl
  have hTj : j ≤ T := le_topIdx a b j
  have h1 : a * (T - j) ≤ b * (j + 1) := by
    have : T - j = j * b / a := by omega
    rw [this]
    calc a * (j * b / a) ≤ j * b := Nat.mul_div_le _ _
      _ ≤ _ := by nlinarith
  have h2 := Nat.choose_succ_right_eq T j
  have h3 : T.choose j * (b * (j + 1) - a * (T - j)) =
      (b * T.choose j - a * T.choose (j + 1)) * (j + 1) := by
    rw [Nat.mul_sub, Nat.sub_mul]
    congr 1
    · ring
    · rw [mul_assoc, h2]; ring
  rw [wVal, h3, Nat.mul_div_cancel _ (by omega)]
  omega

/-- The linear bound with computable constant. -/
theorem minShadow_psi {a b : ℕ} (ha : 0 < a) (p n : ℕ) :
    b * minShadow (p + 1) n ≤ a * n + psi a b (p + 1) 0 0 1 0 := by
  have h := minShadow_linear (fun j A => wVal_spec (b := b) ha j A) (show 1 ≤ p + 1 by omega) n
  have h2 := psi_eq a b (p + 1) 0 0
  simp only [topIdx, Nat.zero_mul, Nat.zero_div, Nat.choose_zero_right, add_zero, zero_add] at h2
  rw [h2]
  simpa [topIdx] using h

end BellSkandera
end SolBellFile12

section SolBellFile13

/-!
# Bell–Skandera: cells for the ratio of consecutive normalized coefficients

`Window p k m n B q` collects what is used about two consecutive coefficients `m = a_p`,
`n = a_{p+1}` of a polynomial of degree `p + k`: `B = m / C(p + k, p)`, the ratio `q` of the
normalized coefficients, and three lower bounds for `B` in terms of `q`.

For `q` in a cell `[z, u]` the inequality `minShadow (p + 1) n ≤ m` follows either from the
discrete approximation (`Window.approx_cell`, checked by `cellChk`) or from a linear shadow bound
(`Window.linear_cell`, checked by `linChk`). A successful `cellChk` propagates to larger `p` and
`k` (`cellChk_sound`), which leaves only finitely many pairs `(p, k)` to check.
-/

namespace BellSkandera

open Finset

/-- Data of two consecutive coefficients `m = a_p`, `n = a_{p+1}` in degree `p + k`. -/
structure Window (p k m n : ℕ) (B q : ℝ) : Prop where
  hm : (m : ℝ) = B * (p + k).choose p
  hn : (p + 1 : ℝ) * n = k * q * m
  hB : 0 < B
  hq : 0 < q
  h1 : q ^ p ≤ B
  h2 : 87 / 50 * q ^ p ≤ B * q
  h3 : (1159 / 500 : ℝ) ^ (p + k) * q ^ p ≤ B * (1 + q) ^ (p + k)

/-- `β` is an admissible factor for ratios up to `u` in degree `d`. -/
def Adm (d : ℕ) (u β : ℝ) : Prop :=
  0 ≤ β ∧ (β * u ≤ 87 / 50 ∨ β * (1 + u) ^ d ≤ (1159 / 500 : ℝ) ^ d)

lemma Window.low {p k m n : ℕ} {B q u β : ℝ} (w : Window p k m n B q) (hu : q ≤ u)
    (hβ : Adm (p + k) u β) : β * q ^ p ≤ B := by
  obtain ⟨h0, h | h⟩ := hβ
  · refine le_of_mul_le_mul_right ?_ w.hq
    refine le_trans ?_ w.h2
    calc β * q ^ p * q = β * q * q ^ p := by ring
      _ ≤ 87 / 50 * q ^ p := mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hu h0).trans h) (pow_nonneg w.hq.le _)
  · have hq1 : 0 < (1 + q) ^ (p + k) := pow_pos (by linarith [w.hq]) _
    refine le_of_mul_le_mul_right ?_ hq1
    refine le_trans ?_ w.h3
    have h5 : (1 + q) ^ (p + k) ≤ (1 + u) ^ (p + k) :=
      pow_le_pow_left₀ (by linarith [w.hq]) (by linarith) _
    calc β * q ^ p * (1 + q) ^ (p + k) = β * (1 + q) ^ (p + k) * q ^ p := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left h5 h0).trans h) (pow_nonneg w.hq.le _)

/-! ### The discrete approximation on a cell -/

/-- One factor of `C(p + l + k z, p) / (z ^ p C(p + k, p))`. -/
noncomputable def fac (k : ℕ) (l z : ℝ) (i : ℕ) : ℝ := (k * z + l + (i + 1)) / (z * (k + (i + 1)))

lemma fac_nonneg {k i : ℕ} {l z : ℝ} (hl : 0 ≤ l) (hz : 0 < z) : 0 ≤ fac k l z i := by
  unfold fac; positivity

lemma rb_add (x : ℝ) (p : ℕ) : rb (p + x) p = ∏ i ∈ range p, (x + (i + 1)) / (i + 1) := by
  induction p with
  | zero => simp [rb]
  | succ p ih =>
    have h := rb_shift (p + x) p
    have hp : (0 : ℝ) < p + 1 := by positivity
    rw [prod_range_succ, ← ih, show ((p + 1 : ℕ) : ℝ) + x = p + x + 1 by push_cast; ring,
      mul_div_assoc', eq_div_iff hp.ne', h]
    ring

lemma Window.approx {p k m n : ℕ} {B q l : ℝ} (w : Window p k m n B q) (hp : 1 ≤ p)
    (ha : Approx p l) (hl : 0 ≤ l) (h : (∏ i ∈ range p, fac k l q i) * q ^ p ≤ B) :
    minShadow (p + 1) n ≤ m := by
  have hq := w.hq
  refine ha.minShadow_le hp hl (y := p + (k * q + l)) (by have : 0 ≤ k * q := by positivity
                                                          linarith) ?_ ?_
  · rw [w.hm, ← rb_nat, Nat.cast_add, rb_add, rb_add]
    have : ∏ i ∈ range p, (k * q + l + ((i : ℝ) + 1)) / (i + 1) =
        (∏ i ∈ range p, fac k l q i) * q ^ p * ∏ i ∈ range p, ((k : ℝ) + (i + 1)) / (i + 1) := by
      rw [show q ^ p = ∏ i ∈ range p, q by simp, ← prod_mul_distrib, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      unfold fac; field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_right h (prod_nonneg fun i _ => by positivity)
  · rw [w.hn]; exact le_of_eq (by ring)

lemma fac_anti {k i : ℕ} {l z q : ℝ} (hl : 0 ≤ l) (hz : 0 < z) (hzq : z ≤ q) :
    fac k l q i ≤ fac k l z i := by
  have hq : 0 < q := hz.trans_le hzq
  unfold fac
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : (l + (i + 1)) * (k + (i + 1)) * z ≤ (l + (i + 1)) * (k + (i + 1)) * q :=
    mul_le_mul_of_nonneg_left hzq (by positivity)
  linarith

lemma Window.approx_cell {p k m n : ℕ} {B q l z u β : ℝ} (w : Window p k m n B q) (hp : 1 ≤ p)
    (ha : Approx p l) (hl : 0 ≤ l) (hz : 0 < z) (hzq : z ≤ q) (hqu : q ≤ u)
    (hβ : Adm (p + k) u β) (h : ∏ i ∈ range p, fac k l z i ≤ β) :
    minShadow (p + 1) n ≤ m := by
  refine w.approx hp ha hl (le_trans ?_ (w.low hqu hβ))
  refine mul_le_mul_of_nonneg_right (le_trans ?_ h) (pow_nonneg w.hq.le _)
  exact Finset.prod_le_prod (fun i _ => fac_nonneg hl w.hq) fun i _ => fac_anti hl hz hzq

/-! ### The checker for the discrete approximation

Cell endpoints are `zn / 1000`, `un / 1000`, and the loss is `L / 4`. -/

/-- Numerator of a factor. -/
def nm (L k zn i : ℕ) : ℕ := 4 * k * zn + 1000 * L + 4000 * (i + 1)
/-- Denominator of a factor. -/
def dn (k zn i : ℕ) : ℕ := 4 * zn * (k + (i + 1))

/-- Product of the numerators; with `pl` the factors less than `1` are replaced by `1`. -/
def nProd (pl : Bool) (L k zn : ℕ) : ℕ → ℕ
  | 0 => 1
  | p + 1 => nProd pl L k zn p * bif pl then max (nm L k zn p) (dn k zn p) else nm L k zn p

/-- Product of the denominators. -/
def dProd (k zn : ℕ) : ℕ → ℕ
  | 0 => 1
  | p + 1 => dProd k zn p * dn k zn p

/-- The check for one cell. With `ray` the check also covers all larger ranks, and with `pl` all
larger `k`. -/
def cellChk (pl ray : Bool) (L k p : ℕ) (c : ℕ × ℕ) : Bool :=
  decide (0 < c.1) &&
  ((Nat.ble (nProd pl L k c.1 p * c.2) (dProd k c.1 p * 1740) &&
      (!ray || (Nat.ble 1000 c.1 && Nat.ble (nm L k c.1 p) (dn k c.1 p)))) ||
    (Nat.ble (1000 + c.2) 2318 &&
      Nat.ble (nProd pl L k c.1 p * (1000 + c.2) ^ (p + k)) (dProd k c.1 p * 2318 ^ (p + k)) &&
      (!ray || (Nat.ble ((1000 + c.2) * 1000) (2318 * c.1) &&
        Nat.ble (nm L k c.1 p * (1000 + c.2)) (2318 * dn k c.1 p)))))

lemma fac_eq (L k zn i : ℕ) (hz : 0 < zn) :
    fac k (L / 4) (zn / 1000) i = (nm L k zn i : ℝ) / dn k zn i := by
  have : (0 : ℝ) < zn := by exact_mod_cast hz
  unfold fac nm dn; push_cast; field_simp; ring

/-- The factor used in the check. -/
noncomputable def gfac (pl : Bool) (L k zn i : ℕ) : ℝ :=
  bif pl then max 1 (fac k (L / 4) (zn / 1000) i) else fac k (L / 4) (zn / 1000) i

lemma dn_pos {k zn i : ℕ} (hz : 0 < zn) : 0 < dn k zn i := by unfold dn; positivity

lemma dProd_pos {k zn : ℕ} (hz : 0 < zn) (p : ℕ) : 0 < dProd k zn p := by
  induction p with
  | zero => exact one_pos
  | succ p ih => exact Nat.mul_pos ih (dn_pos hz)

lemma prod_gfac (pl : Bool) (L k zn : ℕ) (hz : 0 < zn) (p : ℕ) :
    ∏ i ∈ range p, gfac pl L k zn i = (nProd pl L k zn p : ℝ) / dProd k zn p := by
  induction p with
  | zero => simp [nProd, dProd]
  | succ p ih =>
    have hd : (0 : ℝ) < dn k zn p := by exact_mod_cast dn_pos hz
    rw [prod_range_succ, ih, nProd, dProd, gfac, fac_eq _ _ _ _ hz]
    cases pl
    · simp only [Bool.cond_false]; push_cast; rw [div_mul_div_comm]
    · simp only [Bool.cond_true]; push_cast
      rw [← div_mul_div_comm, ← max_div_div_right hd.le, div_self hd.ne', max_comm]

lemma gfac_nonneg (pl : Bool) (L k zn i : ℕ) (hz : 0 < zn) : 0 ≤ gfac pl L k zn i := by
  have hz' : (0 : ℝ) < zn := by exact_mod_cast hz
  have h : 0 ≤ fac k (L / 4) (zn / 1000) i := fac_nonneg (by positivity) (by positivity)
  cases pl
  · exact h
  · exact le_max_of_le_right h

lemma fac_le_gfac {pl : Bool} {L k k0 zn i : ℕ} (hz : 0 < zn)
    (hk : k = k0 ∨ pl = true ∧ k0 ≤ k) :
    fac k (L / 4) (zn / 1000) i ≤ gfac pl L k0 zn i := by
  rcases hk with rfl | ⟨rfl, hk⟩
  · cases pl
    · exact le_rfl
    · exact le_max_right _ _
  have hz' : (0 : ℝ) < zn / 1000 := by
    have : (0 : ℝ) < zn := by exact_mod_cast hz
    positivity
  have hk' : (k0 : ℝ) ≤ k := by exact_mod_cast hk
  change _ ≤ max 1 _
  set z : ℝ := zn / 1000
  set l : ℝ := (L : ℝ) / 4
  by_cases h : fac k l z i ≤ 1
  · exact le_max_of_le_left h
  · refine le_max_of_le_right ?_
    push Not at h
    unfold fac at h ⊢
    rw [lt_div_iff₀ (by positivity), one_mul] at h
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : 0 ≤ (k - k0) * z * ((l + (i + 1)) - z * (i + 1)) :=
      mul_nonneg (mul_nonneg (by linarith) hz'.le) (by linarith)
    linarith

/-- Soundness of the check, including its propagation to larger ranks and larger `k`. -/
theorem cellChk_sound {pl ray : Bool} {L k0 p0 k p : ℕ} {c : ℕ × ℕ}
    (h : cellChk pl ray L k0 p0 c = true) (hp : p = p0 ∨ ray = true ∧ p0 ≤ p)
    (hk : k = k0 ∨ pl = true ∧ k0 ≤ k) :
    0 < c.1 ∧ ∃ β, Adm (p + k) (c.2 / 1000) β ∧
      ∏ i ∈ range p, fac k (L / 4) (c.1 / 1000) i ≤ β := by
  obtain ⟨zn, un⟩ := c
  simp only [cellChk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Nat.ble_eq,
    Bool.not_eq_true'] at h
  obtain ⟨hz, h⟩ := h
  refine ⟨hz, ?_⟩
  have hz' : (0 : ℝ) < zn := by exact_mod_cast hz
  have hD : (0 : ℝ) < dProd k0 zn p0 := by exact_mod_cast dProd_pos hz p0
  have hkk : k0 ≤ k := by rcases hk with rfl | ⟨-, h⟩ <;> omega
  have hpp : p0 ≤ p := by rcases hp with rfl | ⟨-, h⟩ <;> omega
  -- a general propagation principle
  have main : ∀ γ : ℝ, 1 ≤ γ → (ray = true → ∀ i, p0 ≤ i → gfac pl L k0 zn i ≤ γ) →
      ∏ i ∈ range p, fac k (L / 4) (zn / 1000) i ≤
        (nProd pl L k0 zn p0 : ℝ) / dProd k0 zn p0 * γ ^ (p - p0) := by
    intro γ hγ hstep
    have h1 : ∏ i ∈ range p, fac k (L / 4) (zn / 1000) i ≤ ∏ i ∈ range p, gfac pl L k0 zn i :=
      Finset.prod_le_prod (fun i _ => fac_nonneg (by positivity) (by positivity))
        fun i _ => fac_le_gfac hz hk
    refine h1.trans ?_
    rcases hp with rfl | ⟨hray, hp0⟩
    · rw [prod_gfac _ _ _ _ hz, Nat.sub_self, pow_zero, mul_one]
    · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hp0
      rw [Nat.add_sub_cancel_left, prod_range_add, prod_gfac _ _ _ _ hz]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ∏ x ∈ range e, gfac pl L k0 zn (p0 + x) ≤ ∏ _x ∈ range e, γ :=
            Finset.prod_le_prod (fun i _ => gfac_nonneg _ _ _ _ _ hz)
              fun i _ => hstep hray _ (Nat.le_add_right _ _)
        _ = γ ^ e := by simp
  have gle : ∀ γ : ℝ, 1 ≤ γ → ∀ i, fac k0 (L / 4) (zn / 1000) i ≤ γ → gfac pl L k0 zn i ≤ γ := by
    intro γ hγ i hi
    cases pl
    · exact hi
    · exact max_le hγ hi
  rcases h with ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩
  · refine ⟨(nProd pl L k0 zn p0 : ℝ) / dProd k0 zn p0, ⟨by positivity, Or.inl ?_⟩, ?_⟩
    · rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (nProd pl L k0 zn p0 : ℝ) * un ≤ dProd k0 zn p0 * 1740 := by exact_mod_cast h1
      linarith
    · have := main 1 le_rfl (fun hr i hi => gle 1 le_rfl i ?_)
      · simpa using this
      rcases h2 with h2 | ⟨h2, h3⟩
      · rw [hr] at h2; exact absurd h2 (by decide)
      rw [fac_eq _ _ _ _ hz, div_le_one (by exact_mod_cast dn_pos hz)]
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hi
      have : nm L k0 zn (p0 + e) ≤ dn k0 zn (p0 + e) := by
        have h4 := Nat.mul_le_mul_right (4 * e) h2
        calc nm L k0 zn (p0 + e) = nm L k0 zn p0 + 1000 * (4 * e) := by unfold nm; ring
          _ ≤ dn k0 zn p0 + zn * (4 * e) := Nat.add_le_add h3 h4
          _ = _ := by unfold dn; ring
      exact_mod_cast this
  · set γ : ℝ := 2318 / (1000 + un) with hγdef
    have hun : (0 : ℝ) < 1000 + un := by positivity
    have hγ1 : 1 ≤ γ := by
      rw [hγdef, one_le_div hun]; exact_mod_cast h1
    refine ⟨γ ^ (p + k), ⟨by positivity, Or.inr ?_⟩, ?_⟩
    · rw [← mul_pow]
      refine le_of_eq ?_
      congr 1; rw [hγdef]; field_simp; norm_num
    · refine (main γ hγ1 (fun hr i hi => gle γ hγ1 i ?_)).trans ?_
      · rcases h3 with h3 | ⟨h3, h4⟩
        · rw [hr] at h3; exact absurd h3 (by decide)
        rw [fac_eq _ _ _ _ hz, hγdef, div_le_div_iff₀ (by exact_mod_cast dn_pos hz) hun]
        obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hi
        have : nm L k0 zn (p0 + e) * (1000 + un) ≤ 2318 * dn k0 zn (p0 + e) := by
          have h5 := Nat.mul_le_mul_right (4 * e) h3
          calc nm L k0 zn (p0 + e) * (1000 + un)
              = nm L k0 zn p0 * (1000 + un) + (1000 + un) * 1000 * (4 * e) := by unfold nm; ring
            _ ≤ 2318 * dn k0 zn p0 + 2318 * zn * (4 * e) := Nat.add_le_add h4 h5
            _ = _ := by unfold dn; ring
        exact_mod_cast this
      · have h5 : (nProd pl L k0 zn p0 : ℝ) / dProd k0 zn p0 ≤ γ ^ (p0 + k0) := by
          rw [hγdef, div_pow, div_le_div_iff₀ hD (by positivity)]
          have : (nProd pl L k0 zn p0 : ℝ) * (1000 + un) ^ (p0 + k0) ≤
            dProd k0 zn p0 * 2318 ^ (p0 + k0) := by exact_mod_cast h2
          linarith
        calc _ ≤ γ ^ (p0 + k0) * γ ^ (p - p0) := mul_le_mul_of_nonneg_right h5 (by positivity)
          _ = γ ^ (p0 + k0 + (p - p0)) := by rw [← pow_add]
          _ ≤ _ := pow_le_pow_right₀ hγ1 (by omega)

/-! ### The linear bound on a cell -/

lemma weighted_pow {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (p : ℕ) :
    (p + 1) * y * x ^ p ≤ p * x ^ (p + 1) + y ^ (p + 1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    have h1 := mul_le_mul_of_nonneg_left ih hy
    have h2 : 0 ≤ (p + 1) * x ^ p * (x - y) ^ 2 := by positivity
    push_cast
    calc ((p : ℝ) + 1 + 1) * y * x ^ (p + 1)
        = y * ((p + 1) * y * x ^ p) - (p + 1) * x ^ p * (x - y) ^ 2
          - p * x ^ (p + 1) * y + (p + 1) * x ^ (p + 2) := by ring
      _ ≤ y * (p * x ^ (p + 1) + y ^ (p + 1)) - 0 - p * x ^ (p + 1) * y
          + (p + 1) * x ^ (p + 2) := by linarith
      _ = _ := by ring

/-- `x ^ p (E - F x)` is at least the smaller of its endpoint values. -/
lemma unimodal {E F z q u W : ℝ} {p : ℕ} (hp : 1 ≤ p) (hF : 0 ≤ F) (hz : 0 ≤ z) (hzq : z ≤ q)
    (hqu : q ≤ u) (h1 : W ≤ z ^ p * (E - F * z)) (h2 : W ≤ u ^ p * (E - F * u)) :
    W ≤ q ^ p * (E - F * q) := by
  have hq : 0 ≤ q := hz.trans hzq
  have hu : 0 ≤ u := hq.trans hqu
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rcases le_total (F * (p + 1) * q) (p * E) with h | h
  · refine h1.trans ?_
    have a1 := weighted_pow hz hq p
    have a2 : 0 ≤ (p * E - F * (p + 1) * q) * (q ^ p - z ^ p) :=
      mul_nonneg (by linarith) (sub_nonneg.2 (pow_le_pow_left₀ hz hzq p))
    have a3 := mul_le_mul_of_nonneg_left a1 hF
    refine le_of_mul_le_mul_left ?_ hp'
    have e1 : (p : ℝ) * (q ^ p * (E - F * q)) - p * (z ^ p * (E - F * z)) =
      (p * E - F * (p + 1) * q) * (q ^ p - z ^ p) +
        (F * (p * z ^ (p + 1) + q ^ (p + 1)) - F * ((p + 1) * q * z ^ p)) := by ring
    linarith
  · refine h2.trans ?_
    have a1 := weighted_pow hu hq p
    have a2 : 0 ≤ (F * (p + 1) * q - p * E) * (u ^ p - q ^ p) :=
      mul_nonneg (by linarith) (sub_nonneg.2 (pow_le_pow_left₀ hq hqu p))
    have a3 := mul_le_mul_of_nonneg_left a1 hF
    refine le_of_mul_le_mul_left ?_ hp'
    have e1 : (p : ℝ) * (q ^ p * (E - F * q)) - p * (u ^ p * (E - F * u)) =
      (F * (p + 1) * q - p * E) * (u ^ p - q ^ p) +
        (F * (p * u ^ (p + 1) + q ^ (p + 1)) - F * ((p + 1) * q * u ^ p)) := by ring
    linarith

lemma Window.linear_cell {p k m n a b P : ℕ} {B q z u β : ℝ} (w : Window p k m n B q)
    (hp : 1 ≤ p) (hb : 0 < b) (hP : ∀ n, b * minShadow (p + 1) n ≤ a * n + P)
    (hz : 0 ≤ z) (hzq : z ≤ q) (hqu : q ≤ u) (hβ : Adm (p + k) u β)
    (h0 : (a * k : ℝ) * u ≤ b * (p + 1))
    (h1 : (P * (p + 1) : ℝ) ≤ β * (p + k).choose p * (z ^ p * (b * (p + 1) - a * k * z)))
    (h2 : (P * (p + 1) : ℝ) ≤ β * (p + k).choose p * (u ^ p * (b * (p + 1) - a * k * u))) :
    minShadow (p + 1) n ≤ m := by
  set U : ℝ := (((p + k).choose p : ℕ) : ℝ)
  have hU : 0 ≤ U := by positivity
  have hβU : 0 ≤ β * U := mul_nonneg hβ.1 hU
  have hx : ∀ x : ℝ, β * U * (x ^ p * (b * (p + 1) - a * k * x)) =
      x ^ p * (β * U * (b * (p + 1)) - β * U * (a * k) * x) := by intro x; ring
  rw [hx] at h1 h2
  have h3 := unimodal hp (by positivity : 0 ≤ β * U * (a * k)) hz hzq hqu h1 h2
  have hlow := w.low hqu hβ
  have hpos : 0 ≤ (b * (p + 1) - a * k * q : ℝ) := by
    have := mul_le_mul_of_nonneg_left hqu (by positivity : (0 : ℝ) ≤ a * k)
    linarith
  have h4 : (P * (p + 1) : ℝ) ≤ m * (b * (p + 1) - a * k * q) := by
    refine h3.trans ?_
    calc _ = (β * q ^ p) * U * (b * (p + 1) - a * k * q) := by ring
      _ ≤ B * U * (b * (p + 1) - a * k * q) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlow hU) hpos
      _ = _ := by rw [← w.hm]
  have h5 : ((b * minShadow (p + 1) n : ℕ) : ℝ) ≤ ((a * n + P : ℕ) : ℝ) := by
    exact_mod_cast hP n
  push_cast at h5
  have hp1 : (0 : ℝ) < p + 1 := by positivity
  have h6 : (b : ℝ) * (p + 1) * minShadow (p + 1) n ≤ b * (p + 1) * m := by
    have h7 := mul_le_mul_of_nonneg_right h5 hp1.le
    have h8 : (a : ℝ) * ((p + 1) * n) = a * (k * q * m) := by rw [w.hn]
    linarith
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  exact_mod_cast le_of_mul_le_mul_left h6 (by positivity)

/-- The check of the linear bound on a cell, for `U = C(p + k, p)` and the constant `P`. -/
def linChk (p k U a b P : ℕ) (c : ℕ × ℕ) : Bool :=
  Nat.ble (a * k * c.2) (b * (p + 1) * 1000) &&
  ((Nat.ble (P * (p + 1) * (c.2 * 1000 ^ (p + 1)))
        (1740 * U * (c.1 ^ p * (b * (p + 1) * 1000 - a * k * c.1))) &&
      Nat.ble (P * (p + 1) * (c.2 * 1000 ^ (p + 1)))
        (1740 * U * (c.2 ^ p * (b * (p + 1) * 1000 - a * k * c.2)))) ||
    (Nat.ble (P * (p + 1) * ((1000 + c.2) ^ (p + k) * 1000 ^ (p + 1)))
        (2318 ^ (p + k) * U * (c.1 ^ p * (b * (p + 1) * 1000 - a * k * c.1))) &&
      Nat.ble (P * (p + 1) * ((1000 + c.2) ^ (p + k) * 1000 ^ (p + 1)))
        (2318 ^ (p + k) * U * (c.2 ^ p * (b * (p + 1) * 1000 - a * k * c.2)))))

lemma linChk_sound {p k m n a b P : ℕ} {c : ℕ × ℕ} {B q : ℝ} (w : Window p k m n B q)
    (hp : 1 ≤ p) (hb : 0 < b) (hP : ∀ n, b * minShadow (p + 1) n ≤ a * n + P)
    (hc : 0 < c.1) (hzq : (c.1 / 1000 : ℝ) ≤ q) (hqu : q ≤ c.2 / 1000)
    (h : linChk p k ((p + k).choose p) a b P c = true) : minShadow (p + 1) n ≤ m := by
  obtain ⟨zn, un⟩ := c
  simp only [linChk, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at h
  obtain ⟨h0, h⟩ := h
  have hzu : (zn : ℝ) ≤ un := by
    have := hzq.trans hqu
    rwa [div_le_div_iff_of_pos_right (by norm_num)] at this
  have hzu' : zn ≤ un := by exact_mod_cast hzu
  have hun : 0 < un := lt_of_lt_of_le hc hzu'
  have hun' : (0 : ℝ) < un := by exact_mod_cast hun
  have h0z : a * k * zn ≤ b * (p + 1) * 1000 := (Nat.mul_le_mul_left _ hzu').trans h0
  have h0' : (a * k : ℝ) * un ≤ b * (p + 1) * 1000 := by exact_mod_cast h0
  set U := (p + k).choose p
  -- translation of one comparison
  have tr : ∀ N D x : ℕ, 0 < D → a * k * x ≤ b * (p + 1) * 1000 →
      P * (p + 1) * (D * 1000 ^ (p + 1)) ≤ N * U * (x ^ p * (b * (p + 1) * 1000 - a * k * x)) →
      (P * (p + 1) : ℝ) ≤ (N / D : ℝ) * U *
        ((x / 1000 : ℝ) ^ p * (b * (p + 1) - a * k * (x / 1000))) := by
    intro N D x hD hx hle
    have hD' : (0 : ℝ) < D := by exact_mod_cast hD
    have h1 : ((P * (p + 1) * (D * 1000 ^ (p + 1)) : ℕ) : ℝ) ≤
        ((N * U * (x ^ p * (b * (p + 1) * 1000 - a * k * x)) : ℕ) : ℝ) := by exact_mod_cast hle
    push_cast [Nat.cast_sub hx] at h1
    have hpos : (0 : ℝ) < D * 1000 ^ (p + 1) := by positivity
    refine le_of_mul_le_mul_right (h1.trans (le_of_eq ?_)) hpos
    rw [div_pow, pow_succ]; field_simp
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have t1 := tr 1740 un zn hun h0z h1
    have t2 := tr 1740 un un hun h0 h2
    refine w.linear_cell hp hb hP (by positivity) hzq hqu (β := 1740 / un) ⟨by positivity, Or.inl ?_⟩
      (by linarith) (by exact_mod_cast t1) (by exact_mod_cast t2)
    rw [div_mul_div_comm, mul_comm, mul_div_mul_left _ _ hun'.ne']; norm_num
  · have t1 := tr (2318 ^ (p + k)) ((1000 + un) ^ (p + k)) zn (by positivity) h0z h1
    have t2 := tr (2318 ^ (p + k)) ((1000 + un) ^ (p + k)) un (by positivity) h0 h2
    push_cast at t1 t2
    refine w.linear_cell hp hb hP (by positivity) hzq hqu
      (β := 2318 ^ (p + k) / (1000 + un) ^ (p + k)) ⟨by positivity, Or.inr (le_of_eq ?_)⟩
      (by linarith) t1 t2
    rw [← div_pow, ← mul_pow]; congr 1; field_simp; norm_num

end BellSkandera
end SolBellFile13

section SolBellFile14

/-!
# Bell–Skandera: certificate data for the ratio windows

`brk` lists the cell endpoints for the ratio of consecutive normalized coefficients, in
thousandths. `colThr` lists, for `k = 1, ..., 24`, the rank from which the discrete approximation
covers all cells. For the smaller ranks `p` (from `p = 10` if `k = 1`, else from `p = 2`) the list
for `k` in `linData` has the binomial coefficient `C(p+k, p)` and triples `(a, b, P)` with
`b * minShadow (p+1) n ≤ a * n + P`; cells not covered by a triple are covered by the discrete
approximation. All entries are checked in `WindowCheck.lean`.
-/

namespace BellSkandera

/-- Cell endpoints, in thousandths. -/
def brk : List ℕ :=
  [839, 855, 872, 889, 906, 924, 942, 960, 979, 998, 1000, 1020, 1040, 1060, 1081, 1102, 1124, 1146,
  1168, 1191, 1214, 1238, 1262, 1287, 1312, 1338, 1364, 1391, 1418, 1446, 1474, 1503, 1533, 1563,
  1594, 1625, 1650]

/-- Rank thresholds for `k = 1, ..., 24`. -/
def colThr : List ℕ := [41, 119, 83, 48, 19, 15, 14, 13, 13, 12, 11, 11, 10, 9, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7]

/-- Certificates for `k = 1`. -/
def linData1 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (10, 11, [(5, 1, 26)]),
  (11, 12, [(6, 1, 27)]),
  (12, 13, [(13, 2, 62)]),
  (13, 14, [(7, 1, 35)]),
  (14, 15, [(15, 2, 79)]),
  (15, 16, [(8, 1, 44)]),
  (16, 17, [(10, 1, 38)]),
  (17, 18, [(10, 1, 46)]),
  (18, 19, [(10, 1, 55)]),
  (19, 20, [(10, 1, 65)]),
  (20, 21, [(10, 1, 76)]),
  (21, 22, [(11, 1, 77)]),
  (22, 23, [(10, 1, 135)]),
  (23, 24, [(12, 1, 90)]),
  (24, 25, [(10, 1, 250)]),
  (25, 26, [(13, 1, 104)]),
  (26, 27, [(15, 1, 93)]),
  (27, 28, [(14, 1, 119)]),
  (28, 29, [(10, 1, 680)]),
  (29, 30, [(15, 1, 135)]),
  (30, 31, [(10, 1, 1011)]),
  (31, 32, [(16, 1, 152)]),
  (32, 33, [(15, 1, 235)]),
  (33, 34, [(20, 1, 125)]),
  (34, 35, [(14, 1, 595)]),
  (35, 36, [(20, 1, 156)]),
  (36, 37, [(37, 2, 398)]),
  (37, 38, [(20, 1, 191)]),
  (38, 39, [(15, 1, 975)]),
  (39, 40, [(20, 1, 230)]),
  (40, 41, [(41, 2, 482)])]

/-- Certificates for `k = 2`. -/
def linData2 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (2, 6, []),
  (3, 10, [(20, 21, 209), (1, 1, 9)]),
  (4, 15, [(5, 4, 65)]),
  (5, 21, [(5, 3, 60)]),
  (6, 28, [(2, 1, 27)]),
  (7, 36, [(16, 7, 275)]),
  (8, 45, [(45, 17, 824)]),
  (9, 55, [(50, 17, 1099)]),
  (10, 66, [(10, 3, 222), (2, 1, 528)]),
  (11, 78, [(40, 11, 1040), (3, 1, 202)]),
  (12, 91, [(65, 17, 2318), (5, 1, 60)]),
  (13, 105, [(140, 33, 4845), (4, 1, 189)]),
  (14, 120, [(50, 11, 1965), (6, 1, 73), (3, 1, 1294)]),
  (15, 136, [(5, 1, 181), (4, 1, 529)]),
  (16, 153, [(5, 1, 295), (17, 2, 98)]),
  (17, 171, [(45, 8, 2044), (5, 1, 485)]),
  (18, 190, [(95, 16, 4779), (5, 1, 765)]),
  (19, 210, [(25, 4, 1390), (5, 1, 1150)]),
  (20, 231, [(70, 11, 5236), (10, 1, 76), (6, 1, 686)]),
  (21, 253, [(20, 3, 1637), (11, 1, 77), (5, 1, 2806)]),
  (22, 276, [(115, 16, 8371), (5, 1, 4756)]),
  (23, 300, [(15, 2, 1184), (6, 1, 2204)]),
  (24, 325, [(50, 7, 8677), (10, 1, 250)]),
  (25, 351, [(52, 7, 9891), (13, 1, 104)]),
  (26, 378, [(54, 7, 11219), (15, 1, 93)]),
  (27, 406, [(8, 1, 1807), (14, 1, 119)]),
  (28, 435, [(58, 7, 14330), (10, 1, 680)]),
  (29, 465, [(60, 7, 16140), (15, 1, 135)]),
  (30, 496, [(155, 17, 35297), (10, 1, 1011)]),
  (31, 528, [(160, 17, 39230), (16, 1, 152)]),
  (32, 561, [(165, 17, 43455), (15, 1, 235)]),
  (33, 595, [(10, 1, 2820), (17, 1, 170)]),
  (34, 630, [(175, 17, 53125), (14, 1, 595)]),
  (35, 666, [(120, 11, 29235), (10, 1, 5336)]),
  (36, 703, [(185, 17, 64518), (37, 2, 398)]),
  (37, 741, [(190, 17, 70785), (20, 1, 191)]),
  (38, 780, [(130, 11, 38209), (10, 1, 11605)]),
  (39, 820, [(200, 17, 84493), (20, 1, 230)]),
  (40, 861, [(205, 17, 91944), (41, 2, 482)]),
  (41, 903, [(140, 11, 48842), (12, 1, 7522)]),
  (42, 946, [(215, 17, 108439), (43, 2, 527)]),
  (43, 990, [(40, 3, 15524), (11, 1, 20724)]),
  (44, 1035, [(90, 7, 67759), (25, 1, 235)]),
  (45, 1081, [(92, 7, 73361), (23, 1, 299)]),
  (46, 1128, [(94, 7, 79257), (47, 2, 623)]),
  (47, 1176, [(96, 7, 85468), (24, 1, 324)]),
  (48, 1225, [(14, 1, 13139), (49, 2, 674)]),
  (49, 1275, [(100, 7, 99155), (25, 1, 350)]),
  (50, 1326, [(15, 1, 11666), (17, 1, 3740)]),
  (51, 1378, [(104, 7, 114574), (26, 1, 377)]),
  (52, 1431, [(106, 7, 122844), (53, 2, 782)]),
  (53, 1485, [(270, 17, 244228)]),
  (54, 1540, [(275, 17, 260950)]),
  (55, 1596, [(280, 17, 278377)]),
  (56, 1653, [(285, 17, 296608)]),
  (57, 1711, [(290, 17, 315557)]),
  (58, 1770, [(295, 17, 335329)]),
  (59, 1830, [(300, 17, 356379)]),
  (60, 1891, [(305, 17, 378776)]),
  (61, 1953, [(310, 17, 402121)]),
  (62, 2016, [(315, 17, 426335)]),
  (63, 2080, [(320, 17, 451548)]),
  (64, 2145, [(325, 17, 477685)]),
  (65, 2211, [(330, 17, 504802)]),
  (66, 2278, [(134, 7, 291984)]),
  (67, 2346, [(20, 1, 33060)]),
  (68, 2415, [(138, 7, 325563)]),
  (69, 2485, [(20, 1, 49035)]),
  (70, 2556, [(142, 7, 362237)]),
  (71, 2628, [(144, 7, 381877)]),
  (72, 2701, [(146, 7, 402218)]),
  (73, 2775, [(148, 7, 423252)]),
  (74, 2850, [(150, 7, 444990)]),
  (75, 2926, [(152, 7, 467465)]),
  (76, 3003, [(22, 1, 70092)]),
  (77, 3081, [(65, 3, 282387)]),
  (78, 3160, [(158, 7, 540909)]),
  (79, 3240, [(160, 7, 567259)]),
  (80, 3321, [(45, 2, 217521)]),
  (81, 3403, [(164, 7, 622437)]),
  (82, 3486, [(166, 7, 651313)]),
  (83, 3570, [(24, 1, 97289)]),
  (84, 3655, [(25, 1, 75365)]),
  (85, 3741, [(172, 7, 745046)]),
  (86, 3828, [(145, 6, 856960)]),
  (87, 3916, [(176, 7, 812884)]),
  (88, 4005, [(178, 7, 848259)]),
  (89, 4095, [(25, 1, 162460)]),
  (90, 4186, [(26, 1, 131716)]),
  (91, 4278, [(184, 7, 961526)]),
  (92, 4371, [(155, 6, 1105949)]),
  (93, 4465, [(188, 7, 1043790)]),
  (94, 4560, [(25, 1, 296755)]),
  (95, 4656, [(80, 3, 624110)]),
  (96, 4753, [(194, 7, 1175634)]),
  (97, 4851, [(28, 1, 174552)]),
  (98, 4950, [(55, 2, 468529)]),
  (99, 5050, [(25, 1, 486875)]),
  (100, 5151, [(101, 4, 2024929)]),
  (101, 5253, [(30, 1, 149080)]),
  (102, 5356, [(103, 4, 2185871)]),
  (103, 5460, [(26, 1, 567359)]),
  (104, 5565, [(30, 1, 227065)]),
  (105, 5671, [(53, 2, 1222577)]),
  (106, 5778, [(107, 4, 2536334)]),
  (107, 5886, [(30, 1, 327205)]),
  (108, 5995, [(109, 4, 2726581)]),
  (109, 6105, [(55, 2, 1412879)]),
  (110, 6216, [(30, 1, 451606)]),
  (111, 6328, [(32, 1, 290612)]),
  (112, 6441, [(113, 4, 3138986)]),
  (113, 6555, [(30, 1, 602455)]),
  (114, 6670, [(115, 4, 3361911)]),
  (115, 6786, [(29, 1, 869304)]),
  (116, 6903, [(30, 1, 782020)]),
  (117, 7021, [(59, 2, 1859224)]),
  (118, 7140, [(35, 1, 266840)])]

/-- Certificates for `k = 3`. -/
def linData3 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (2, 10, []),
  (3, 20, []),
  (4, 35, [(5, 6, 214)]),
  (5, 56, [(1, 1, 65)]),
  (6, 84, [(5, 4, 389)]),
  (7, 120, [(10, 7, 1132)]),
  (8, 165, [(5, 3, 682)]),
  (9, 220, [(25, 13, 3917)]),
  (10, 286, [(11, 5, 1873)]),
  (11, 364, [(12, 5, 2648)]),
  (12, 455, [(13, 5, 3648)]),
  (13, 560, [(14, 5, 4915)]),
  (14, 680, [(3, 1, 1294), (5, 1, 130)]),
  (15, 816, [(16, 5, 8543), (5, 1, 181)]),
  (16, 969, [(17, 5, 11058), (5, 1, 295)]),
  (17, 1140, [(15, 4, 8950), (3, 1, 9046)]),
  (18, 1330, [(19, 5, 17744), (5, 1, 765)]),
  (19, 1540, [(4, 1, 4405), (5, 1, 1150)]),
  (20, 1771, [(21, 5, 27376), (7, 1, 315)]),
  (21, 2024, [(22, 5, 33617), (5, 1, 2806)]),
  (22, 2300, [(23, 5, 40883), (5, 1, 4756)]),
  (23, 2600, [(24, 5, 49284), (8, 1, 452)]),
  (24, 2925, [(5, 1, 11776), (25, 3, 1519)]),
  (25, 3276, [(26, 5, 70395), (13, 2, 5907)]),
  (26, 3654, [(27, 5, 83479), (10, 1, 429)]),
  (27, 4060, [(28, 5, 98327), (10, 1, 545)]),
  (28, 4495, [(29, 5, 115095), (10, 1, 680)]),
  (29, 4960, [(6, 1, 26774), (10, 1, 835)]),
  (30, 5456, [(31, 5, 155774), (10, 1, 1011)]),
  (31, 5984, [(32, 5, 180205), (10, 1, 1385)]),
  (32, 6545, [(33, 5, 207429), (11, 1, 1089)]),
  (33, 7140, [(20, 3, 159795), (10, 1, 2820)]),
  (34, 7770, [(7, 1, 54201), (10, 1, 3930)]),
  (35, 8436, [(36, 5, 309118), (12, 1, 1390)]),
  (36, 9139, [(37, 5, 351043), (10, 1, 7065)]),
  (37, 9880, [(38, 5, 397128), (10, 1, 9145)]),
  (38, 10660, [(15, 2, 245519), (13, 1, 1742)]),
  (39, 11480, [(8, 1, 100550), (10, 1, 14475)]),
  (40, 12341, [(41, 5, 564743), (10, 1, 17786)]),
  (41, 13244, [(42, 5, 632208), (15, 1, 1669)]),
  (42, 14190, [(43, 5, 705586), (10, 1, 36266)]),
  (43, 15180, [(44, 5, 785219), (11, 1, 20724)]),
  (44, 16215, [(9, 1, 174261), (15, 1, 2615)]),
  (45, 17296, [(46, 5, 966956), (10, 1, 101737)]),
  (46, 18424, [(47, 5, 1070162), (10, 1, 136037)]),
  (47, 19600, [(48, 5, 1181468), (16, 1, 3144)]),
  (48, 20825, [(49, 5, 1301294), (14, 1, 13139)]),
  (49, 22100, [(10, 1, 285977), (25, 2, 67339)]),
  (50, 23426, [(10, 1, 354188), (17, 1, 3740)]),
  (51, 24804, [(52, 5, 1722894), (13, 1, 39052)]),
  (52, 26235, [(53, 5, 1885222), (53, 3, 12536)]),
  (53, 27720, [(54, 5, 2058825), (20, 1, 2890)]),
  (54, 29260, [(11, 1, 448800), (25, 2, 283216)]),
  (55, 30856, [(56, 5, 2446009), (20, 1, 3766)]),
  (56, 32509, [(57, 5, 2661200), (19, 1, 5149)]),
  (57, 34220, [(58, 5, 2890359), (20, 1, 4790)]),
  (58, 35990, [(59, 5, 3134086), (59, 3, 17069)]),
  (59, 37820, [(12, 1, 678547), (20, 1, 5970)]),
  (60, 39711, [(61, 5, 3672938), (61, 3, 18793)]),
  (61, 41664, [(62, 5, 3969963), (20, 1, 7965)]),
  (62, 43680, [(63, 5, 4284733), (21, 1, 6874)]),
  (63, 45760, [(64, 5, 4617950), (20, 1, 12905)]),
  (64, 47905, [(13, 1, 994006), (65, 3, 22582)]),
  (65, 50116, [(66, 5, 5349193), (22, 1, 7865)]),
  (66, 52394, [(67, 5, 5749433)]),
  (67, 54740, [(68, 5, 6171821)]),
  (68, 57155, [(69, 5, 6617169)]),
  (69, 59640, [(14, 1, 1417192)]),
  (70, 62196, [(71, 5, 7588236)]),
  (71, 64824, [(72, 5, 8116507)]),
  (72, 67525, [(73, 5, 8672003)]),
  (73, 70300, [(74, 5, 9255654)]),
  (74, 73150, [(15, 1, 1973603)]),
  (75, 76076, [(76, 5, 10521200)]),
  (76, 79079, [(77, 5, 11206009)]),
  (77, 82160, [(78, 5, 11923842)]),
  (78, 85320, [(79, 5, 12675755)]),
  (79, 88560, [(16, 1, 2692476)]),
  (80, 91881, [(81, 5, 14298169)]),
  (81, 95284, [(82, 5, 15171970)]),
  (82, 98770, [(83, 5, 16085364)])]

/-- Certificates for `k = 4`. -/
def linData4 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (2, 15, []),
  (3, 35, []),
  (4, 70, [(2, 3, 178)]),
  (5, 126, [(3, 4, 644)]),
  (6, 210, [(1, 1, 197)]),
  (7, 330, [(1, 1, 626)]),
  (8, 495, [(5, 4, 3084)]),
  (9, 715, [(10, 7, 7996)]),
  (10, 1001, [(11, 7, 13006)]),
  (11, 1365, [(30, 17, 42025)]),
  (12, 1820, [(65, 34, 128321)]),
  (13, 2380, [(140, 67, 339950)]),
  (14, 3060, [(25, 11, 72278), (2, 1, 14312)]),
  (15, 3876, [(80, 33, 306344), (2, 1, 35630)]),
  (16, 4845, [(34, 13, 147873), (2, 1, 78893)]),
  (17, 5985, [(30, 11, 194166), (5, 1, 485), (2, 1, 199068)]),
  (18, 7315, [(95, 32, 579130), (2, 1, 445743)]),
  (19, 8855, [(25, 8, 192663), (2, 1, 1136433)]),
  (20, 10626, [(105, 32, 1009832), (3, 1, 66730)]),
  (21, 12650, [(10, 3, 160413), (5, 1, 2806), (2, 1, 6599163)]),
  (22, 14950, [(115, 32, 1672213), (2, 1, 15013803), (5, 1, 4756)]),
  (23, 17550, [(15, 4, 265801), (3, 1, 510745), (6, 1, 2204)]),
  (24, 20475, [(125, 32, 2677860), (2, 1, 88922391), (5, 1, 11776)]),
  (25, 23751, [(65, 16, 1669472), (2, 1, 231421083), (5, 1, 17257)]),
  (26, 27405, [(135, 32, 4126748), (3, 1, 4016845), (6, 1, 7895)]),
  (27, 31465, [(35, 8, 1268088), (4, 1, 379125), (7, 1, 3857)]),
  (28, 35960, [(145, 32, 6195986), (2, 1, 3214534095), (5, 1, 84155)]),
  (29, 40920, [(300, 67, 26173305), (6, 1, 26774)]),
  (30, 46376, [(310, 67, 32019785), (5, 1, 193363)]),
  (31, 52360, [(320, 67, 38927312), (8, 1, 6302)]),
  (32, 58905, [(330, 67, 47060971), (6, 1, 100435)]),
  (33, 66045, [(340, 67, 56539722), (17, 2, 15809)]),
  (34, 73815, [(350, 67, 67531696), (7, 1, 54201)]),
  (35, 82251, [(360, 67, 80284130), (10, 1, 5336)]),
  (36, 91390, [(370, 67, 95004006), (10, 1, 7065)]),
  (37, 101270, [(380, 67, 111879258), (10, 1, 9145)]),
  (38, 111930, [(390, 67, 131690650), (10, 1, 11605)]),
  (39, 123410, [(400, 67, 154641320), (10, 1, 14475)]),
  (40, 135751, [(205, 34, 107525819), (10, 1, 17786)]),
  (41, 148995, [(105, 17, 62516706), (10, 1, 24881)]),
  (42, 163185, [(215, 34, 145204952), (10, 1, 36266)]),
  (43, 178365, [(20, 3, 10488606), (11, 1, 20724), (5, 1, 144406246)]),
  (44, 194580, [(75, 11, 44378980), (10, 1, 74101), (6, 1, 19104022)]),
  (45, 211876, [(115, 16, 48291051), (5, 1, 343628906), (10, 1, 101737)]),
  (46, 230300, [(235, 32, 109977221), (5, 1, 614199206), (10, 1, 136037)]),
  (47, 249900, [(15, 2, 7802880), (6, 1, 69273232), (12, 1, 28807)])]

/-- Certificates for `k = 5`. -/
def linData5 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (2, 21, []),
  (3, 56, []),
  (4, 126, []),
  (5, 252, [(2, 3, 706)]),
  (6, 462, [(5, 7, 5145)]),
  (7, 792, [(4, 5, 8804)]),
  (8, 1287, [(1, 1, 2056)]),
  (9, 2002, [(10, 9, 36081)]),
  (10, 3003, [(5, 4, 24716)]),
  (11, 4368, [(10, 7, 57500)]),
  (12, 6188, [(26, 17, 245609)]),
  (13, 8568, [(5, 3, 64319)]),
  (14, 11628, [(25, 14, 465296)]),
  (15, 15504, []),
  (16, 20349, []),
  (17, 26334, []),
  (18, 33649, [])]

/-- Certificates for `k = 6`. -/
def linData6 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (2, 28, []),
  (3, 84, []),
  (4, 210, []),
  (5, 462, [(1, 2, 1256)]),
  (6, 924, [(2, 3, 2851)]),
  (7, 1716, [(5, 7, 20875)]),
  (8, 3003, [(5, 6, 33137)]),
  (9, 5005, [(10, 11, 135377)]),
  (10, 8008, [(1, 1, 23714)]),
  (11, 12376, [(6, 5, 125515)]),
  (12, 18564, [(5, 4, 233374)]),
  (13, 27132, [(7, 5, 381989)]),
  (14, 38760, [])]

/-- Certificates for `k = 7`. -/
def linData7 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (2, 36, []),
  (3, 120, []),
  (4, 330, []),
  (5, 792, [(3, 7, 7970)]),
  (6, 1716, [(5, 9, 18751)]),
  (7, 3432, [(2, 3, 12575)]),
  (8, 6435, [(2, 3, 54565)]),
  (9, 11440, [(4, 5, 133890)]),
  (10, 19448, [(5, 6, 478231)]),
  (11, 31824, [(1, 1, 82500)]),
  (12, 50388, [(10, 9, 1209217)]),
  (13, 77520, [(7, 6, 1830374)])]

/-- Certificates for `k = 8`. -/
def linData8 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (2, 45, []),
  (3, 165, []),
  (4, 495, []),
  (5, 1287, []),
  (6, 3003, [(1, 2, 6560)]),
  (7, 6435, [(4, 7, 63450)]),
  (8, 12870, [(3, 5, 170909)]),
  (9, 24310, [(2, 3, 253533)]),
  (10, 43758, [(10, 13, 1797761)]),
  (11, 75582, [(5, 6, 1934315)]),
  (12, 125970, [(10, 11, 7040471)])]

/-- Certificates for `k = 9`. -/
def linData9 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (2, 55, []),
  (3, 220, []),
  (4, 715, []),
  (5, 2002, []),
  (6, 5005, [(2, 5, 46178)]),
  (7, 11440, [(1, 2, 35630)]),
  (8, 24310, [(5, 9, 485163)]),
  (9, 48620, [(5, 8, 1031107)]),
  (10, 92378, [(2, 3, 1145013)]),
  (11, 167960, [(3, 4, 2904984)]),
  (12, 293930, [(5, 6, 7877515)])]

/-- Certificates for `k = 10`. -/
def linData10 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (2, 66, []),
  (3, 286, []),
  (4, 1001, []),
  (5, 3003, []),
  (6, 8008, [(2, 5, 46178)]),
  (7, 19448, [(4, 9, 307350)]),
  (8, 43758, [(1, 2, 199068)]),
  (9, 92378, [(4, 7, 1619664)]),
  (10, 184756, [(5, 8, 4894187)]),
  (11, 352716, [(2, 3, 5490978)])]

/-- Certificates for `k = 11`. -/
def linData11 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (2, 78, []),
  (3, 364, []),
  (4, 1365, []),
  (5, 4368, []),
  (6, 12376, []),
  (7, 31824, [(2, 5, 305756)]),
  (8, 75582, [(5, 11, 2015977)]),
  (9, 167960, [(10, 19, 7657169)]),
  (10, 352716, [(10, 17, 16304229)])]

/-- Certificates for `k = 12`. -/
def linData12 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (2, 91, []),
  (3, 455, []),
  (4, 1820, []),
  (5, 6188, []),
  (6, 18564, []),
  (7, 50388, [(4, 11, 1148880)]),
  (8, 125970, [(3, 7, 1854162)]),
  (9, 293930, [(10, 21, 16925071)]),
  (10, 646646, [(10, 19, 42254459)])]

/-- Certificates for `k = 13`. -/
def linData13 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (2, 105, []),
  (3, 560, []),
  (4, 2380, []),
  (5, 8568, []),
  (6, 27132, []),
  (7, 77520, [(8, 23, 3083800)]),
  (8, 203490, [(2, 5, 2032481)]),
  (9, 497420, [(4, 9, 11884630)])]

/-- Certificates for `k = 14`. -/
def linData14 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (2, 120, []),
  (3, 680, []),
  (4, 3060, []),
  (5, 11628, []),
  (6, 38760, []),
  (7, 116280, [(8, 25, 5422173)]),
  (8, 319770, [(3, 8, 4993562)])]

/-- Certificates for `k = 15`. -/
def linData15 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (2, 136, []),
  (3, 816, []),
  (4, 3876, []),
  (5, 15504, []),
  (6, 54264, [])]

/-- Certificates for `k = 16`. -/
def linData16 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (2, 153, []),
  (3, 969, []),
  (4, 4845, []),
  (5, 20349, []),
  (6, 74613, [])]

/-- Certificates for `k = 17`. -/
def linData17 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (2, 171, []),
  (3, 1140, []),
  (4, 5985, []),
  (5, 26334, []),
  (6, 100947, [])]

/-- Certificates for `k = 18`. -/
def linData18 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (2, 190, []),
  (3, 1330, []),
  (4, 7315, []),
  (5, 33649, []),
  (6, 134596, [])]

/-- Certificates for `k = 19`. -/
def linData19 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (2, 210, []),
  (3, 1540, []),
  (4, 8855, []),
  (5, 42504, []),
  (6, 177100, [])]

/-- Certificates for `k = 20`. -/
def linData20 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (2, 231, []),
  (3, 1771, []),
  (4, 10626, []),
  (5, 53130, []),
  (6, 230230, [])]

/-- Certificates for `k = 21`. -/
def linData21 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (2, 253, []),
  (3, 2024, []),
  (4, 12650, []),
  (5, 65780, []),
  (6, 296010, [])]

/-- Certificates for `k = 22`. -/
def linData22 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (2, 276, []),
  (3, 2300, []),
  (4, 14950, []),
  (5, 80730, []),
  (6, 376740, [])]

/-- Certificates for `k = 23`. -/
def linData23 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (2, 300, []),
  (3, 2600, []),
  (4, 17550, []),
  (5, 98280, []),
  (6, 475020, [])]

/-- Certificates for `k = 24`. -/
def linData24 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (2, 325, []),
  (3, 2925, []),
  (4, 20475, []),
  (5, 118755, []),
  (6, 593775, [])]

/-- All certificates, for `k = 1, ..., 24`. -/
def linData : List (List (ℕ × ℕ × List (ℕ × ℕ × ℕ))) :=
  [linData1, linData2, linData3, linData4, linData5, linData6, linData7, linData8, linData9,
  linData10, linData11, linData12, linData13, linData14, linData15, linData16, linData17, linData18,
  linData19, linData20, linData21, linData22, linData23, linData24]

end BellSkandera
end SolBellFile14

section SolBellFile15

/-!
# Bell–Skandera: the shadow inequality in every ratio window

`window_large`: `minShadow (p + 1) n ≤ m` for a `Window` with `p ≥ 2` and ratio `q ≥ 839/1000`
(for `k = 1`: `q ≥ 1` and `p ≥ 10`). For `q ≥ 33/20` this is the discrete approximation
(`window_top`). Below, the cells of `brk` are treated by `cellChk` for `p ≥ colThr k` or
`k ≥ 25`, and, for the remaining pairs `(p, k)`, by the certificates of `WindowData.lean` or by
`cellChk` at the pair itself.

`window_terminal`: the remaining case `k = 1`, `3 ≤ p ≤ 9`, `q ≥ 1`, by a finite table.
-/

namespace BellSkandera

open Finset

/-- The loss used at rank `p`, in quarters. -/
def lossQ (p : ℕ) : ℕ := min (p + 1) 8

lemma approx_lossQ {p : ℕ} (hp : 2 ≤ p) : Approx p ((lossQ p : ℕ) / 4) := by
  unfold lossQ
  rcases le_total (p + 1) 8 with h | h
  · rw [min_eq_left h]; push_cast; exact approx_quarter p hp
  · rw [min_eq_right h]; norm_num; exact approx_const p (by omega)

/-! ### Large ratios -/

lemma top_prod {p k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k) :
    nProd false (lossQ p) k 1650 p ≤ dProd k 1650 p := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  by_cases h7 : p ≤ 7
  · rw [← Nat.cast_le (α := ℤ), ← sub_nonneg]
    interval_cases p <;> simp only [show lossQ 2 = 3 from rfl, show lossQ 3 = 4 from rfl,
      show lossQ 4 = 5 from rfl, show lossQ 5 = 6 from rfl, show lossQ 6 = 7 from rfl,
      show lossQ 7 = 8 from rfl, nProd, dProd, nm, dn, Bool.cond_false] <;> push_cast <;>
      ring_nf <;> positivity
  · have h8 : lossQ p = 8 := min_eq_right (by omega)
    rw [h8]
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (show 7 ≤ p by omega)
    clear hp h7 h8
    induction e with
    | zero =>
      rw [← Nat.cast_le (α := ℤ), ← sub_nonneg]
      simp only [nProd, dProd, nm, dn, Bool.cond_false]
      push_cast; ring_nf; positivity
    | succ e ih =>
      refine Nat.mul_le_mul ih ?_
      simp only [Bool.cond_false, nm, dn, Nat.add_eq]
      omega

/-- Ratios at least `33/20`. -/
lemma window_top {p k m n : ℕ} {B q : ℝ} (w : Window p k m n B q) (hp : 2 ≤ p) (hk : 1 ≤ k)
    (hq : 33 / 20 ≤ q) : minShadow (p + 1) n ≤ m := by
  have hl : (0 : ℝ) ≤ (lossQ p : ℕ) / 4 := by positivity
  refine w.approx (by omega) (approx_lossQ hp) hl (le_trans ?_ w.h1)
  refine mul_le_of_le_one_left (pow_nonneg w.hq.le _) ?_
  have hz : 0 < 1650 := by norm_num
  have h1 : ∏ i ∈ range p, fac k ((lossQ p : ℕ) / 4) q i ≤
      ∏ i ∈ range p, gfac false (lossQ p) k 1650 i := by
    refine Finset.prod_le_prod (fun i _ => fac_nonneg hl w.hq) fun i _ => ?_
    exact fac_anti hl (by norm_num) (le_trans (by norm_num) hq)
  refine h1.trans ?_
  rw [prod_gfac _ _ _ _ hz, div_le_one (by exact_mod_cast dProd_pos hz p)]
  exact_mod_cast top_prod hp hk

/-! ### Cells -/

/-- Consecutive pairs of a list. -/
def pairs : List ℕ → List (ℕ × ℕ)
  | a :: b :: l => (a, b) :: pairs (b :: l)
  | _ => []

lemma exists_pair (l : List ℕ) : ∀ (a : ℕ) (x : ℝ), (a / 1000 : ℝ) ≤ x →
    x ≤ ((a :: l).getLast (by simp) : ℕ) / 1000 → l ≠ [] →
    ∃ c ∈ pairs (a :: l), (c.1 / 1000 : ℝ) ≤ x ∧ x ≤ c.2 / 1000 := by
  induction l with
  | nil => intro a x _ _ h; exact absurd rfl h
  | cons b l ih =>
    intro a x h1 h2 _
    by_cases h : x ≤ b / 1000
    · exact ⟨(a, b), by simp [pairs], h1, h⟩
    · push Not at h
      rcases l with _ | ⟨c, l⟩
      · simp only [List.getLast_cons_cons, List.getLast_singleton] at h2; linarith
      · obtain ⟨c', hc', h3⟩ := ih b x h.le (by simpa using h2) (by simp)
        exact ⟨c', by rw [pairs]; exact List.mem_cons_of_mem _ hc', h3⟩

/-- Cells used for `k`: all cells, or those starting at `1` when `k = 1`. -/
def cellsOf (k : ℕ) : List (ℕ × ℕ) := pairs (bif k == 1 then brk.drop 10 else brk)

lemma exists_cell {k : ℕ} {q : ℝ} (h1 : 839 / 1000 ≤ q) (h1' : k = 1 → 1 ≤ q) (h2 : q ≤ 33 / 20) :
    ∃ c ∈ cellsOf k, (c.1 / 1000 : ℝ) ≤ q ∧ q ≤ c.2 / 1000 := by
  unfold cellsOf
  by_cases hk : k = 1
  · rw [show (k == 1) = true by simpa using hk]
    refine exists_pair _ 1000 q ?_ ?_ (by simp)
    · norm_num; exact h1' hk
    · simp only [List.getLast_cons_cons, List.getLast_singleton]; norm_num; linarith
  · rw [show (k == 1) = false by simpa using hk]
    refine exists_pair _ 839 q ?_ ?_ (by simp)
    · norm_num; linarith
    · simp only [List.getLast_cons_cons, List.getLast_singleton]; norm_num; linarith

/-! ### Kernel checks -/

/-- The checks for `k ≥ 25`. -/
theorem chk_k_ge : ((cellsOf 25).all fun c => cellChk true true 8 25 7 c &&
    (List.range 5).all fun i => cellChk true false (i + 3) 25 (i + 2) c) = true := by
  decide +kernel

/-- The checks for `k ≤ 24` and rank at least `colThr k`. -/
theorem chk_col : ((List.range 24).all fun i => (cellsOf (i + 1)).all fun c =>
    Nat.ble 7 (colThr.getD i 0) && cellChk false true 8 (i + 1) (colThr.getD i 0) c) = true := by
  decide +kernel

/-- The check of one entry of `linData`: each cell is covered by a certificate of the entry or by
`cellChk` at the pair itself. -/
def linEntry (k : ℕ) (e : ℕ × ℕ × List (ℕ × ℕ × ℕ)) : Bool :=
  Nat.beq (e.2.1 * k.factorial) ((e.1 + 1).ascFactorial k) &&
  (e.2.2.all fun t => Nat.ble 1 t.1 && Nat.ble 1 t.2.1 &&
    Nat.ble (psi t.1 t.2.1 (e.1 + 1) 0 0 1 0) t.2.2) &&
  (cellsOf k).all fun c => (e.2.2.any fun t => linChk e.1 k e.2.1 t.1 t.2.1 t.2.2 c) ||
    cellChk false false (lossQ e.1) k e.1 c

/-- The first rank with an entry in `linData`. -/
def firstRank (k : ℕ) : ℕ := bif k == 1 then 10 else 2

/-- The check of all entries of `linData` for `k = i + 1`. -/
def linOK (i : ℕ) : Bool := (linData.getD i []).all (linEntry (i + 1))

theorem chk_lin_one : linOK 0 = true := by decide +kernel
theorem chk_lin_two : linOK 1 = true := by decide +kernel
theorem chk_lin_three : linOK 2 = true := by decide +kernel
theorem chk_lin_four : linOK 3 = true := by decide +kernel
theorem chk_lin_mid : ((List.range' 4 8).all linOK) = true := by decide +kernel
theorem chk_lin_top : ((List.range' 12 12).all linOK) = true := by decide +kernel

/-- The checks for `k ≤ 24` and rank below `colThr k`. -/
theorem chk_lin {i : ℕ} (hi : i < 24) : linOK i = true := by
  by_cases h1 : i < 4
  · interval_cases i
    exacts [chk_lin_one, chk_lin_two, chk_lin_three, chk_lin_four]
  · by_cases h2 : i < 12
    · exact List.all_eq_true.1 chk_lin_mid i (List.mem_range'_1.2 (by omega))
    · exact List.all_eq_true.1 chk_lin_top i (List.mem_range'_1.2 (by omega))

/-- `linData` has an entry for every rank `p` with `firstRank k ≤ p < colThr k`. -/
theorem chk_cover : ((List.range 24).all fun i =>
    ((linData.getD i []).map Prod.fst ==
      List.range' (firstRank (i + 1)) (colThr.getD i 0 - firstRank (i + 1)))) = true := by
  decide +kernel

lemma window_cell_approx {pl ray : Bool} {L k0 p0 k p m n : ℕ} {B q : ℝ} {c : ℕ × ℕ}
    (w : Window p k m n B q) (hp2 : 2 ≤ p) (hL : L = lossQ p)
    (hc1 : (c.1 / 1000 : ℝ) ≤ q) (hc2 : q ≤ c.2 / 1000)
    (h : cellChk pl ray L k0 p0 c = true) (hp : p = p0 ∨ ray = true ∧ p0 ≤ p)
    (hk : k = k0 ∨ pl = true ∧ k0 ≤ k) : minShadow (p + 1) n ≤ m := by
  obtain ⟨h0, β, h1, h2⟩ := cellChk_sound h hp hk
  subst hL
  have : (0 : ℝ) < c.1 := by exact_mod_cast h0
  exact w.approx_cell (by omega) (approx_lossQ hp2) (by positivity) (by positivity) hc1 hc2 h1 h2

lemma linEntry_sound {k : ℕ} {e : ℕ × ℕ × List (ℕ × ℕ × ℕ)} (h : linEntry k e = true)
    {m n : ℕ} {B q : ℝ} (w : Window e.1 k m n B q) (hp : 2 ≤ e.1) {c : ℕ × ℕ}
    (hc : c ∈ cellsOf k) (hc0 : 0 < c.1) (hc1 : (c.1 / 1000 : ℝ) ≤ q) (hc2 : q ≤ c.2 / 1000) :
    minShadow (e.1 + 1) n ≤ m := by
  obtain ⟨p, U, ts⟩ := e
  simp only [linEntry, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.any_eq_true,
    Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨⟨hU, hts⟩, hcells⟩ := h
  have hU' : U = (p + k).choose p := by
    rw [Nat.ascFactorial_eq_factorial_mul_choose, mul_comm] at hU
    rw [Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos k) hU]
    exact (Nat.choose_symm_add).symm
  rcases hcells c hc with ⟨t, ht, h1⟩ | h1
  · obtain ⟨⟨ha, hb⟩, hP⟩ := hts t ht
    rw [hU'] at h1
    exact linChk_sound w (by omega) hb
      (fun n => (minShadow_psi (b := t.2.1) ha p n).trans (Nat.add_le_add_left hP _)) hc0 hc1 hc2 h1
  · exact window_cell_approx w hp rfl hc1 hc2 h1 (Or.inl rfl) (Or.inl rfl)

theorem cellsOf_pos : ((List.range 2).all fun i => (cellsOf (i + 1)).all fun c =>
    Nat.ble 1 c.1) = true := by decide +kernel

lemma cellsOf_eq {k : ℕ} (hk : k ≠ 1) : cellsOf k = cellsOf 2 := by
  unfold cellsOf; rw [show (k == 1) = false by simpa using hk]; rfl

/-- **The shadow inequality for all ratios `q ≥ 839/1000`** (for `k = 1`: `q ≥ 1`, `p ≥ 10`). -/
theorem window_large {p k m n : ℕ} {B q : ℝ} (w : Window p k m n B q) (hp : 2 ≤ p) (hk : 1 ≤ k)
    (hq : 839 / 1000 ≤ q) (hk1 : k = 1 → 1 ≤ q ∧ 10 ≤ p) : minShadow (p + 1) n ≤ m := by
  rcases le_total (33 / 20) q with hq2 | hq2
  · exact window_top w hp hk hq2
  obtain ⟨c, hc, hc1, hc2⟩ := exists_cell (k := k) hq (fun h => (hk1 h).1) hq2
  by_cases h25 : 25 ≤ k
  · have h := chk_k_ge
    rw [List.all_eq_true] at h
    have h' := h c (by rwa [cellsOf_eq (by omega), ← cellsOf_eq (show k ≠ 1 by omega)])
    rw [Bool.and_eq_true, List.all_eq_true] at h'
    by_cases h7 : 7 ≤ p
    · exact window_cell_approx w hp (min_eq_right (by omega)).symm hc1 hc2 h'.1
        (Or.inr ⟨rfl, h7⟩) (Or.inr ⟨rfl, h25⟩)
    · have h2 := h'.2 (p - 2) (List.mem_range.2 (by omega))
      rw [show p - 2 + 3 = p + 1 by omega, show p - 2 + 2 = p by omega] at h2
      exact window_cell_approx w hp (min_eq_left (by omega)).symm hc1 hc2 h2 (Or.inl rfl)
        (Or.inr ⟨rfl, h25⟩)
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    have hi : i ∈ List.range 24 := List.mem_range.2 (by omega)
    have hcol := List.all_eq_true.1 (List.all_eq_true.1 chk_col i hi) c hc
    rw [Bool.and_eq_true, Nat.ble_eq] at hcol
    by_cases ht : colThr.getD i 0 ≤ p
    · exact window_cell_approx w hp (min_eq_right (by omega)).symm hc1 hc2 hcol.2
        (Or.inr ⟨rfl, ht⟩) (Or.inl rfl)
    · have hfr : firstRank (i + 1) ≤ p := by
        unfold firstRank
        by_cases h1 : i + 1 = 1
        · rw [show (i + 1 == 1) = true by simpa using h1]; exact (hk1 h1).2
        · rw [show (i + 1 == 1) = false by simpa using h1]; exact hp
      have hcov := List.all_eq_true.1 chk_cover i hi
      rw [beq_iff_eq] at hcov
      have hmem : p ∈ (linData.getD i []).map Prod.fst := by
        rw [hcov, List.mem_range'_1]; omega
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hmem
      have hent := List.all_eq_true.1 (chk_lin (show i < 24 by omega)) e he
      have hc0 : 0 < c.1 := by
        have hpos := cellsOf_pos
        rw [List.all_eq_true] at hpos
        by_cases h1 : i = 0
        · subst h1
          exact Nat.le_of_ble_eq_true (List.all_eq_true.1 (hpos 0 (by decide)) c hc)
        · refine Nat.le_of_ble_eq_true (List.all_eq_true.1 (hpos 1 (by decide)) c ?_)
          rwa [cellsOf_eq (by omega)] at hc
      exact linEntry_sound hent w hp hc hc0 hc1 hc2

/-! ### The terminal rank in degrees four to ten -/

/-- An upper bound for the shadow, following the cone construction. -/
def shTab : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | _ + 1, 0, _ => 0
  | N + 1, h + 1, n =>
      bif Nat.ble n (N.choose (h + 1)) then shTab N (h + 1) n
      else N.choose h + shTab N h (n - N.choose (h + 1))

lemma minShadowOn_le_shTab : ∀ N h n, n ≤ N.choose h → minShadowOn N h n ≤ shTab N h n := by
  intro N
  induction N with
  | zero =>
    intro h n hn
    rcases h with _ | h
    · rw [minShadowOn_rank_zero _ _ (by simpa using hn)]; exact Nat.zero_le _
    · have : n = 0 := by simpa using hn
      subst this; rw [minShadowOn_zero]; exact Nat.zero_le _
  | succ N ih =>
    intro h n hn
    rcases h with _ | h
    · rw [minShadowOn_rank_zero _ _ (by simpa using hn)]; exact Nat.zero_le _
    rw [shTab]
    by_cases hs : n ≤ N.choose (h + 1)
    · rw [Nat.ble_eq_true_of_le hs]
      exact (minShadowOn_le_of_le (Nat.le_succ N) hs).trans (ih _ _ hs)
    · rw [show Nat.ble n (N.choose (h + 1)) = false by
        rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; exact hs]
      push Not at hs
      obtain ⟨u, rfl⟩ : ∃ u, n = N.choose (h + 1) + u := ⟨n - N.choose (h + 1), by omega⟩
      have hu : u ≤ N.choose h := by have := Nat.choose_succ_succ' N h; omega
      rw [Nat.add_sub_cancel_left]
      exact (minShadowOn_cone hu).trans (Nat.add_le_add_left (ih _ _ hu) _)

/-- Number of values of `n` in the table for `p = i + 3`. -/
def termBound : List ℕ := [6, 10, 17, 29, 48, 62, 79]

/-- For each `n` in the table, `m = shTab - 1` violates one of the three coefficient bounds. -/
theorem chk_term : ((List.range 7).all fun i => (List.range (termBound.getD i 0 + 1)).all fun n =>
    Nat.ble n ((i + 7).choose (i + 4)) &&
    (Nat.beq n 0 || (fun p m =>
      Nat.blt (m ^ (p + 1)) ((p + 1) ^ (p + 1) * n ^ p) ||
      Nat.blt (50 * m ^ p) (87 * (p + 1) ^ p * n ^ (p - 1)) ||
      Nat.blt (500 ^ (p + 1) * (m + (p + 1) * n) ^ (p + 1)) ((1159 * (p + 1)) ^ (p + 1) * n ^ p))
      (i + 3) (shTab (i + 7) (i + 4) n - 1))) = true := by
  decide +kernel

/-- The case `k = 1`, `3 ≤ p ≤ 9`. -/
theorem window_terminal {p m n : ℕ} {B q : ℝ} (w : Window p 1 m n B q) (hp : 3 ≤ p) (hp9 : p ≤ 9)
    (hq : 1 ≤ q) : minShadow (p + 1) n ≤ m := by
  rcases le_total (33 / 20) q with hq2 | hq2
  · exact window_top w (by omega) le_rfl hq2
  have hl : (0 : ℝ) ≤ (lossQ p : ℕ) / 4 := by positivity
  by_cases hB : (∏ i ∈ range p, fac 1 ((lossQ p : ℕ) / 4) q i) * q ^ p ≤ B
  · exact w.approx (by omega) (approx_lossQ (by omega)) hl hB
  push Not at hB
  have hq0 := w.hq
  have hB0 := w.hB
  have hp1 : (0 : ℝ) < p + 1 := by positivity
  have hmB : (m : ℝ) = B * (p + 1) := by
    have := w.hm; rw [Nat.choose_succ_self_right] at this; push_cast at this; exact this
  have hnB : (n : ℝ) = q * B := by
    have := w.hn; rw [hmB] at this; push_cast at this
    refine mul_left_cancel₀ hp1.ne' ?_
    linarith
  -- the range of `n`
  have hprod : (∏ i ∈ range p, fac 1 ((lossQ p : ℕ) / 4) q i) * q ^ p ≤
      ∏ i ∈ range p, ((33 / 20 : ℝ) + (lossQ p : ℕ) / 4 + (i + 1)) / (1 + (i + 1)) := by
    rw [show q ^ p = ∏ i ∈ range p, q by simp, ← prod_mul_distrib]
    refine Finset.prod_le_prod (fun i _ => mul_nonneg (fac_nonneg hl hq0) hq0.le) fun i _ => ?_
    have : fac 1 ((lossQ p : ℕ) / 4) q i * q = (q + (lossQ p : ℕ) / 4 + (i + 1)) / (1 + (i + 1)) := by
      unfold fac; push_cast; field_simp
    rw [this]; gcongr
  obtain ⟨i, rfl⟩ : ∃ i, p = i + 3 := ⟨p - 3, by omega⟩
  have hi : i < 7 := by omega
  have hnN : n ≤ termBound.getD i 0 := by
    have h1 : (n : ℝ) < 33 / 20 *
        ∏ j ∈ range (i + 3), ((33 / 20 : ℝ) + (lossQ (i + 3) : ℕ) / 4 + (j + 1)) / (1 + (j + 1)) := by
      rw [hnB]
      calc q * B < q * _ := mul_lt_mul_of_pos_left (hB.trans_le hprod) hq0
        _ ≤ _ := mul_le_mul_of_nonneg_right hq2 (prod_nonneg fun j _ => by positivity)
    have h2 : (n : ℝ) < (termBound.getD i 0 : ℕ) + 1 := by
      refine h1.trans_le ?_
      clear * - hi
      interval_cases i <;> simp [lossQ, termBound, prod_range_succ] <;> norm_num
    exact Nat.lt_succ_iff.1 (by exact_mod_cast h2)
  have hn0 : n ≠ 0 := by
    rintro rfl
    have : 0 < q * B := by positivity
    rw [← hnB] at this; simp at this
  have hchk := List.all_eq_true.1 (List.all_eq_true.1 chk_term i (List.mem_range.2 hi)) n
    (List.mem_range.2 (Nat.lt_succ_of_le hnN))
  simp only [Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true, Nat.beq_eq, hn0, false_or,
    Nat.blt_eq] at hchk
  obtain ⟨hsz, hchk⟩ := hchk
  have hS := (minShadow_le_minShadowOn hsz).trans (minShadowOn_le_shTab _ _ _ hsz)
  by_contra hcon
  push Not at hcon
  have hmS : m ≤ shTab (i + 7) (i + 4) n - 1 := by
    have : m < shTab (i + 7) (i + 4) n := lt_of_lt_of_le hcon hS
    omega
  set M := shTab (i + 7) (i + 4) n - 1
  -- the three coefficient bounds in integers
  have b1 : (i + 3 + 1) ^ (i + 3 + 1) * n ^ (i + 3) ≤ m ^ (i + 3 + 1) := by
    have h : (((i + 3 + 1) ^ (i + 3 + 1) * n ^ (i + 3) : ℕ) : ℝ) ≤ ((m ^ (i + 3 + 1) : ℕ) : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right w.h1 (pow_nonneg hB0.le (i + 3))
      have h2 : ((n : ℝ)) ^ (i + 3) ≤ B ^ (i + 3 + 1) := by
        rw [hnB, mul_pow, pow_succ' B (i + 3)]; exact h1
      push_cast at hmB ⊢
      rw [hmB, mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
    exact_mod_cast h
  have b2 : 87 * (i + 3 + 1) ^ (i + 3) * n ^ (i + 3 - 1) ≤ 50 * m ^ (i + 3) := by
    have h : ((87 * (i + 3 + 1) ^ (i + 3) * n ^ (i + 2) : ℕ) : ℝ) ≤ ((50 * m ^ (i + 3) : ℕ) : ℝ) := by
      have h0 : 87 / 50 * q ^ (i + 2) ≤ B := by
        refine le_of_mul_le_mul_right ?_ hq0
        have := w.h2
        rw [pow_succ] at this; linarith
      have h1 := mul_le_mul_of_nonneg_right h0 (pow_nonneg hB0.le (i + 2))
      have h2 : 87 * (n : ℝ) ^ (i + 2) ≤ 50 * B ^ (i + 3) := by
        rw [hnB, mul_pow, show i + 3 = i + 2 + 1 by omega, pow_succ B (i + 2)]; linarith
      push_cast at hmB ⊢
      rw [hmB, mul_pow]
      have h3 := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ ((i : ℝ) + 3 + 1) ^ (i + 3) by positivity)
      linarith
    exact_mod_cast h
  have b3 : (1159 * (i + 3 + 1)) ^ (i + 3 + 1) * n ^ (i + 3) ≤
      500 ^ (i + 3 + 1) * (m + (i + 3 + 1) * n) ^ (i + 3 + 1) := by
    have h : (((1159 * (i + 3 + 1)) ^ (i + 3 + 1) * n ^ (i + 3) : ℕ) : ℝ) ≤
        ((500 ^ (i + 3 + 1) * (m + (i + 3 + 1) * n) ^ (i + 3 + 1) : ℕ) : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right w.h3 (pow_nonneg hB0.le (i + 3))
      have h2 : (1159 / 500 : ℝ) ^ (i + 3 + 1) * (n : ℝ) ^ (i + 3) ≤ (B + n) ^ (i + 3 + 1) := by
        have e : B + n = B * (1 + q) := by rw [hnB]; ring
        rw [e, mul_pow, hnB, mul_pow, pow_succ' B (i + 3)]; linarith
      push_cast at hmB ⊢
      have e2 : B * ((i : ℝ) + 3 + 1) + (i + 3 + 1) * n = (i + 3 + 1) * (B + n) := by ring
      rw [hmB, e2, mul_pow, mul_pow]
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h2
      have h3 := mul_le_mul_of_nonneg_right h2
        (show (0 : ℝ) ≤ ((i : ℝ) + 3 + 1) ^ (i + 3 + 1) by positivity)
      linarith
    exact_mod_cast h
  rcases hchk with (h | h) | h
  · exact absurd (b1.trans (Nat.pow_le_pow_left hmS _)) (not_le.2 h)
  · exact absurd (b2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmS _))) (not_le.2 h)
  · exact absurd (b3.trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.add_le_add_right hmS _) _))) (not_le.2 h)

end BellSkandera
end SolBellFile15

section SolBellFile16

/-!
# Bell–Skandera: normalized coefficients of an irreducible polynomial

For `f` with natural number coefficients, constant term `1` and only real zeros, of degree `d`,
the normalized coefficients `nb f j = a_j / C(d, j)` are log-concave (Newton). Together with
the arithmetic bounds of `arith_bounds` this gives the `Window` data at every rank
(`window_of_good`), and hence the shadow inequality at all ranks `2 ≤ p < d` when `f` is
irreducible of degree `d ≥ 4` (`shadow_of_irreducible`).
-/

namespace BellSkandera

open Polynomial Finset

/-! ### Log-concave sequences -/

section LogConcave

variable {b : ℕ → ℝ} {d : ℕ}

lemma lc_ratio (hpos : ∀ i ≤ d, 0 < b i) (hlc : ∀ i, i + 2 ≤ d → b i * b (i + 2) ≤ b (i + 1) ^ 2)
    {i : ℕ} : ∀ e, i + e + 1 ≤ d → b i * b (i + e + 1) ≤ b (i + 1) * b (i + e) := by
  intro e
  induction e with
  | zero => intro _; rw [add_zero, mul_comm]
  | succ e ih =>
    intro h
    have h1 := ih (by omega)
    have h2 := hlc (i + e) (by omega)
    have p0 := hpos (i + e) (by omega)
    have p1 := hpos (i + e + 1) (by omega)
    have p2 := hpos (i + e + 2) (by omega)
    have p3 := hpos i (by omega)
    rw [show i + (e + 1) + 1 = i + e + 2 by omega, show i + (e + 1) = i + e + 1 by omega]
    refine le_of_mul_le_mul_right ?_ (mul_pos p0 p1)
    calc b i * b (i + e + 2) * (b (i + e) * b (i + e + 1))
        = (b i * b (i + e + 1)) * (b (i + e) * b (i + e + 2)) := by ring
      _ ≤ (b (i + 1) * b (i + e)) * b (i + e + 1) ^ 2 :=
          mul_le_mul h1 h2 (by positivity) (mul_pos (hpos _ (by omega)) p0).le
      _ = _ := by ring

/-- All terms are bounded by the geometric sequence through `b p`, `b (p + 1)`. -/
lemma lc_tangent (hpos : ∀ i ≤ d, 0 < b i)
    (hlc : ∀ i, i + 2 ≤ d → b i * b (i + 2) ≤ b (i + 1) ^ 2) {p : ℕ} (hp : p + 1 ≤ d) {q : ℝ}
    (hq : b (p + 1) = q * b p) {i : ℕ} (hi : i ≤ d) : b i * q ^ p ≤ b p * q ^ i := by
  have hbp := hpos p (by omega)
  have hq0 : 0 < q := by
    have := hpos (p + 1) hp
    rw [hq] at this; exact pos_of_mul_pos_left this hbp.le
  rcases le_total p i with h | h
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
    induction e with
    | zero => exact le_rfl
    | succ e ih =>
      have h1 := ih (by omega) (by omega)
      have h2 := lc_ratio hpos hlc e (i := p) (by omega)
      rw [hq] at h2
      have h3 : b (p + e + 1) ≤ q * b (p + e) :=
        le_of_mul_le_mul_left (h2.trans (le_of_eq (by ring))) hbp
      calc b (p + (e + 1)) * q ^ p ≤ q * b (p + e) * q ^ p :=
            mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = q * (b (p + e) * q ^ p) := by ring
        _ ≤ q * (b p * q ^ (p + e)) := mul_le_mul_of_nonneg_left h1 hq0.le
        _ = _ := by rw [← add_assoc, pow_succ]; ring
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
    -- downwards from `i + e` to `i`
    have down : ∀ e', e' ≤ e → b i * q ^ e' ≤ b (i + e') := by
      intro e'
      induction e' with
      | zero => intro _; simp
      | succ e' ih =>
        intro he'
        have h1 := ih (by omega)
        have h2 := lc_ratio hpos hlc (e - e') (i := i + e') (by omega)
        rw [show i + e' + (e - e') = i + e by omega, hq] at h2
        have h3 : q * b (i + e') ≤ b (i + e' + 1) :=
          le_of_mul_le_mul_right ((le_of_eq (by ring)).trans h2) hbp
        calc b i * q ^ (e' + 1) = q * (b i * q ^ e') := by ring
          _ ≤ q * b (i + e') := mul_le_mul_of_nonneg_left h1 hq0.le
          _ ≤ _ := h3
    have := mul_le_mul_of_nonneg_right (down e le_rfl) (pow_nonneg hq0.le i)
    calc b i * q ^ (i + e) = b i * q ^ e * q ^ i := by rw [pow_add]; ring
      _ ≤ _ := this

/-- Interior terms are at least a common lower bound for `b 1` and `b (d - 1)`. -/
lemma lc_interior (hpos : ∀ i ≤ d, 0 < b i)
    (hlc : ∀ i, i + 2 ≤ d → b i * b (i + 2) ≤ b (i + 1) ^ 2) {R : ℝ} (h1 : R ≤ b 1)
    (h2 : R ≤ b (d - 1)) {j : ℕ} (hj1 : 1 ≤ j) (hj : j + 1 ≤ d) : R ≤ b j := by
  have hbj := hpos j (by omega)
  have hq : b (j + 1) = b (j + 1) / b j * b j := by field_simp
  set q := b (j + 1) / b j
  have hq0 : 0 < q := div_pos (hpos _ hj) hbj
  rcases le_total 1 q with h | h
  · refine h1.trans ?_
    have h3 := lc_tangent hpos hlc hj hq (i := 1) (by omega)
    have h4 : q ^ 1 ≤ q ^ j := pow_le_pow_right₀ h hj1
    refine le_of_mul_le_mul_right (h3.trans ?_) (pow_pos hq0 j)
    exact mul_le_mul_of_nonneg_left h4 hbj.le
  · refine h2.trans ?_
    have h3 := lc_tangent hpos hlc hj hq (i := d - 1) (by omega)
    have h4 : q ^ (d - 1) ≤ q ^ j := pow_le_pow_of_le_one hq0.le h (by omega)
    refine le_of_mul_le_mul_right (h3.trans ?_) (pow_pos hq0 j)
    exact mul_le_mul_of_nonneg_left h4 hbj.le

end LogConcave

/-! ### Normalized coefficients -/

/-- The normalized coefficient `a_j / C(d, j)`. -/
noncomputable def nb (f : ℕ[X]) (j : ℕ) : ℝ := f.coeff j / f.natDegree.choose j

lemma nb_mul {f : ℕ[X]} {j : ℕ} (hj : j ≤ f.natDegree) :
    (f.coeff j : ℝ) = nb f j * f.natDegree.choose j := by
  have : (0 : ℝ) < f.natDegree.choose j := by exact_mod_cast Nat.choose_pos hj
  unfold nb; field_simp

lemma nb_pos {f : ℕ[X]} (hf : Good f) {j : ℕ} (hj : j ≤ f.natDegree) : 0 < nb f j := by
  have h1 : (0 : ℝ) < f.natDegree.choose j := by exact_mod_cast Nat.choose_pos hj
  have h2 : (0 : ℝ) < f.coeff j := by
    exact_mod_cast coeff_pos_of_real_zeros f hf.coeff_zero hf.real j hj
  exact div_pos h2 h1

/-- Newton's inequalities in normalized form. -/
lemma nb_logConcave {f : ℕ[X]} (hf : Good f) (i : ℕ) (hi : i + 2 ≤ f.natDegree) :
    nb f i * nb f (i + 2) ≤ nb f (i + 1) ^ 2 := by
  have hN := newton_nat f hf.real (coeff_pos_of_real_zeros f hf.coeff_zero hf.real) (j := i + 1)
    (by omega) (by omega)
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hi
  have c1 := Nat.choose_succ_right_eq f.natDegree i
  have c2 := Nat.choose_succ_right_eq f.natDegree (i + 1)
  rw [show f.natDegree - i = e + 2 by omega] at c1
  rw [show f.natDegree - (i + 1) = e + 1 by omega] at c2
  rw [show f.natDegree - (i + 1) = e + 1 by omega, show i + 1 - 1 = i by omega,
    show i + 1 + 1 = i + 2 by omega] at hN
  have p0 : (0 : ℝ) < f.natDegree.choose i := by exact_mod_cast Nat.choose_pos (by omega)
  have p1 : (0 : ℝ) < f.natDegree.choose (i + 1) := by exact_mod_cast Nat.choose_pos (by omega)
  have p2 : (0 : ℝ) < f.natDegree.choose (i + 2) := by exact_mod_cast Nat.choose_pos hi
  have c1' : (f.natDegree.choose (i + 1) : ℝ) * (i + 1) = f.natDegree.choose i * (e + 2) := by
    exact_mod_cast c1
  have c2' : (f.natDegree.choose (i + 2) : ℝ) * (i + 1 + 1) =
      f.natDegree.choose (i + 1) * (e + 1) := by exact_mod_cast c2
  have hN' : (f.coeff i : ℝ) * f.coeff (i + 2) * ((i + 2) * (e + 1 + 1)) ≤
      f.coeff (i + 1) ^ 2 * ((i + 1) * (e + 1)) := by exact_mod_cast hN
  unfold nb
  set C0 : ℝ := ((f.natDegree.choose i : ℕ) : ℝ)
  set C1 : ℝ := ((f.natDegree.choose (i + 1) : ℕ) : ℝ)
  set C2 : ℝ := ((f.natDegree.choose (i + 2) : ℕ) : ℝ)
  set x : ℝ := ((f.coeff i : ℕ) : ℝ)
  set y : ℝ := ((f.coeff (i + 1) : ℕ) : ℝ)
  set z : ℝ := ((f.coeff (i + 2) : ℕ) : ℝ)
  rw [div_mul_div_comm, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have hpos : (0 : ℝ) < (i + 1) * (e + 1) := by positivity
  refine le_of_mul_le_mul_right ?_ hpos
  have e1 : C0 * C2 * ((i + 2) * (e + 2)) = C1 ^ 2 * ((i + 1) * (e + 1)) := by
    linear_combination (C0 * (e + 2)) * c2' - (C1 * (e + 1)) * c1'
  have h := mul_le_mul_of_nonneg_left hN' (mul_pos p0 p2).le
  calc x * z * C1 ^ 2 * ((i + 1) * (e + 1)) = C0 * C2 * (x * z * ((i + 2) * (e + 1 + 1))) := by
        linear_combination (-(x * z)) * e1
    _ ≤ _ := h
    _ = _ := by ring

/-- `f(1)` as a sum over normalized coefficients. -/
lemma eval_one_eq_sum (f : ℕ[X]) :
    aeval (1 : ℝ) f = ∑ i ∈ range (f.natDegree + 1), nb f i * f.natDegree.choose i := by
  rw [aeval_eq_sum_range]
  refine sum_congr rfl fun i hi => ?_
  rw [one_pow, nsmul_eq_mul, mul_one, nb_mul (Nat.lt_succ_iff.1 (mem_range.1 hi))]

/-- The window data at rank `p`. -/
theorem window_of_good {f : ℕ[X]} (hf : Good f) {p k : ℕ} (hk : 1 ≤ k) (hd : f.natDegree = p + k)
    (h1 : 87 * f.natDegree ≤ 50 * f.coeff 1)
    (hF : (1159 / 500 : ℝ) ^ f.natDegree ≤ aeval (1 : ℝ) f) :
    Window p k (f.coeff p) (f.coeff (p + 1)) (nb f p) (nb f (p + 1) / nb f p) := by
  have hpos : ∀ i ≤ f.natDegree, 0 < nb f i := fun i hi => nb_pos hf hi
  have hlc := nb_logConcave hf
  have hbp := hpos p (by omega)
  have hbp1 := hpos (p + 1) (by omega)
  have hq : nb f (p + 1) = nb f (p + 1) / nb f p * nb f p := by field_simp
  set q := nb f (p + 1) / nb f p
  have hq0 : 0 < q := div_pos hbp1 hbp
  have tan := fun i hi => lc_tangent hpos hlc (p := p) (by omega) hq (i := i) hi
  refine ⟨?_, ?_, hbp, hq0, ?_, ?_, ?_⟩
  · rw [nb_mul (show p ≤ f.natDegree by omega), hd]
  · rw [nb_mul (show p + 1 ≤ f.natDegree by omega), nb_mul (show p ≤ f.natDegree by omega), hq]
    have c := Nat.choose_succ_right_eq f.natDegree p
    rw [show f.natDegree - p = k by omega] at c
    have c' : (f.natDegree.choose (p + 1) : ℝ) * (p + 1) = f.natDegree.choose p * k := by
      exact_mod_cast c
    linear_combination (q * nb f p) * c'
  · have := tan 0 (by omega)
    have h0 : nb f 0 = 1 := by simp [nb, hf.coeff_zero]
    simpa [h0] using this
  · have h := tan 1 (by omega)
    have hd0 : (0 : ℝ) < f.natDegree := by
      have : 0 < f.natDegree := by omega
      exact_mod_cast this
    have hb1 : 87 / 50 ≤ nb f 1 := by
      unfold nb
      rw [Nat.choose_one_right, div_le_div_iff₀ (by norm_num) hd0]
      have : (87 * f.natDegree : ℝ) ≤ 50 * f.coeff 1 := by exact_mod_cast h1
      linarith
    rw [pow_one] at h
    exact (mul_le_mul_of_nonneg_right hb1 (by positivity)).trans h
  · rw [← hd]
    refine (mul_le_mul_of_nonneg_right hF (by positivity)).trans ?_
    rw [eval_one_eq_sum, sum_mul, add_comm (1 : ℝ) q, add_pow, mul_sum]
    refine sum_le_sum fun i hi => ?_
    have h := tan i (Nat.lt_succ_iff.1 (mem_range.1 hi))
    calc nb f i * f.natDegree.choose i * q ^ p = nb f i * q ^ p * f.natDegree.choose i := by ring
      _ ≤ nb f p * q ^ i * f.natDegree.choose i := mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := by rw [one_pow]; ring

/-- Small ratios for `k ≥ 2`, by rounding a fractional simplex. -/
lemma window_small {p k m n : ℕ} {B q : ℝ} (w : Window p k m n B q) (hp : 2 ≤ p) (hk : 2 ≤ k)
    (hb : 87 / 50 ≤ q * B) (hq : q ≤ 839 / 1000) : minShadow (p + 1) n ≤ m := by
  have h := rounding (N := p + k) hp (by omega) n
  have hU : (0 : ℝ) < (p + k).choose p := by exact_mod_cast Nat.choose_pos (by omega)
  have hV : (0 : ℝ) < (p + k).choose (p + 1) := by exact_mod_cast Nat.choose_pos (by omega)
  have c := Nat.choose_succ_right_eq (p + k) p
  rw [Nat.add_sub_cancel_left] at c
  have c' : ((p + k).choose (p + 1) : ℝ) * (p + 1) = (p + k).choose p * k := by exact_mod_cast c
  have h' : 3 * ((p + k).choose (p + 1) : ℝ) * minShadow (p + 1) n ≤
      3 * n * (p + k).choose p + (p + k).choose p * (p + k).choose (p + 1) := by exact_mod_cast h
  have hm := w.hm
  have hn := w.hn
  have hq0 := w.hq
  have hB0 := w.hB
  set U : ℝ := (((p + k).choose p : ℕ) : ℝ)
  set V : ℝ := (((p + k).choose (p + 1) : ℕ) : ℝ)
  have hnV : (n : ℝ) = q * B * V := by
    have hp1 : (0 : ℝ) < p + 1 := by positivity
    refine mul_left_cancel₀ hp1.ne' ?_
    rw [hn, hm]; linear_combination (-(q * B)) * c'
  have hgap : 3 * (q * B) + 1 ≤ 3 * B := by nlinarith
  have h2 : 3 * V * (minShadow (p + 1) n : ℝ) ≤ 3 * V * m := by
    refine h'.trans ?_
    rw [hnV, hm]
    calc 3 * (q * B * V) * U + U * V = (3 * (q * B) + 1) * (U * V) := by ring
      _ ≤ 3 * B * (U * V) := mul_le_mul_of_nonneg_right hgap (by positivity)
      _ = _ := by ring
  exact_mod_cast le_of_mul_le_mul_left h2 (by positivity)

/-- **The shadow inequalities at the ranks `2 ≤ p < d`** for an irreducible polynomial of degree
`d ≥ 4`. -/
theorem shadow_of_irreducible {f : ℕ[X]} (hf : Good f) (hirr : Irreducible (toZ f))
    (hd : 4 ≤ f.natDegree) {p : ℕ} (hp : 2 ≤ p) (hpd : p + 1 ≤ f.natDegree) :
    minShadow (p + 1) (f.coeff (p + 1)) ≤ f.coeff p := by
  obtain ⟨h1, h2, h3⟩ := arith_bounds hf hirr hd
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show p ≤ f.natDegree by omega)
  have hk1 : 1 ≤ k := by omega
  have w := window_of_good hf hk1 hk h1 h3
  have hq : nb f (p + 1) = nb f (p + 1) / nb f p * nb f p := by
    have := w.hB; field_simp
  set q := nb f (p + 1) / nb f p
  rcases Nat.eq_or_lt_of_le hk1 with hk1' | hk2
  · subst hk1'
    rcases le_total q 1 with hq1 | hq1
    · refine (minShadow_le_mul p _).trans ?_
      have := w.hn
      have h5 : ((p + 1 : ℝ)) * f.coeff (p + 1) ≤ f.coeff p := by
        rw [this]
        have h6 := mul_le_mul_of_nonneg_right hq1 (Nat.cast_nonneg (α := ℝ) (f.coeff p))
        push_cast; linarith
      exact_mod_cast h5
    · by_cases h9 : p ≤ 9
      · exact window_terminal w (by omega) h9 hq1
      · exact window_large w hp le_rfl (by linarith) fun _ => ⟨hq1, by omega⟩
  · rcases le_total q (839 / 1000) with hq1 | hq1
    · refine window_small w hp hk2 ?_ hq1
      rw [← hq]
      have hd0 : (0 : ℝ) < f.natDegree := by
        have : 0 < f.natDegree := by omega
        exact_mod_cast this
      refine lc_interior (d := f.natDegree) (fun i hi => nb_pos hf hi) (nb_logConcave hf) ?_ ?_
        (by omega) (by omega)
      · unfold nb
        rw [Nat.choose_one_right, div_le_div_iff₀ (by norm_num) hd0]
        have : (87 * f.natDegree : ℝ) ≤ 50 * f.coeff 1 := by exact_mod_cast h1
        linarith
      · unfold nb
        rw [Nat.choose_symm_of_eq_add (show f.natDegree = f.natDegree - 1 + 1 by omega),
          Nat.choose_one_right, div_le_div_iff₀ (by norm_num) hd0]
        have : (87 * f.natDegree : ℝ) ≤ 50 * f.coeff (f.natDegree - 1) := by exact_mod_cast h2
        linarith
    · exact window_large w hp hk1 hq1 fun h => absurd h (by omega)

end BellSkandera
end SolBellFile16

section SolBellFile17

/-!
# The Bell–Skandera theorem

Let `f` be a polynomial with natural number coefficients, constant term `1` and only real zeros.
Then there is a finite simplicial complex with exactly `f.coeff j` faces of cardinality `j`, for
every `j` (`bell_skandera`). A complex is a finite down-closed family of finite sets of natural
numbers; the empty face is counted by `f.coeff 0 = 1`.

Outline:

* joins multiply face polynomials, so it is enough to treat `f` irreducible over `ℤ`
  (`realizable_of_irreducible`);
* by Kruskal–Katona it is enough to bound the least shadow `minShadow (p + 1) a_{p+1}` by `a_p`
  at every rank `p` (`realizable_poly_of_minShadow_le`);
* rank zero is trivial (`minShadow_one_le`); rank one follows from Newton's inequalities
  (`rank_one`); rank two in degree three follows from Newton's inequalities, `approx_two` and three
  small cases (`rank_two_of_natDegree_three`);
* for irreducible `f` of degree at least four, the ranks `p ≥ 2` are treated in
  `shadow_of_irreducible`, using the arithmetic bounds of `arith_bounds`.
-/

namespace BellSkandera

open Polynomial
open scoped Finset

/-- **Kruskal–Katona criterion for polynomials.** If `f.coeff 0 = 1` and each coefficient
`f.coeff (j+1)` can be realized as a family of `(j+1)`-sets with at most `f.coeff j` shadow
sets, then `f` is the f-polynomial of a simplicial complex. -/
theorem realizable_poly_of_minShadow_le (f : ℕ[X]) (h0 : f.coeff 0 = 1)
    (hsh : ∀ j, minShadow (j + 1) (f.coeff (j + 1)) ≤ f.coeff j) :
    Realizable fun j => f.coeff j :=
  realizable_of_minShadow_le _ h0 f.natDegree (fun _ hj => coeff_eq_zero_of_natDegree_lt hj) hsh

/-- Rank one: `n ≤ C(a, 2)` edges fit on `a` vertices, so their shadow has at most `a`
vertices. -/
theorem minShadow_two_le {a n : ℕ} (hn : n ≤ a.choose 2) : minShadow 2 n ≤ a := by
  have h1 := minShadow_le_minShadowOn hn
  have h2 := minShadowOn_le_choose (N := a) (h := 1) hn
  simpa using h1.trans h2

/-- Rank zero: a family of singletons has at most one shadow set (the empty set). -/
theorem minShadow_one_le (n : ℕ) : minShadow 1 n ≤ 1 := by
  have hn : n ≤ n.choose 1 := by simp
  have h1 := minShadow_le_minShadowOn hn
  have h2 := minShadowOn_le_choose (N := n) (h := 0) hn
  simpa using h1.trans h2

/-- The coefficient of `X` is at least the degree. -/
lemma natDegree_le_coeff_one {f : ℕ[X]} (hf : Good f) (hd : 2 ≤ f.natDegree) :
    f.natDegree ≤ f.coeff 1 := by
  have hpos : ∀ i ≤ f.natDegree, 0 < nb f i := fun i hi => nb_pos hf hi
  have hd0 : (0 : ℝ) < f.natDegree := by
    have : 0 < f.natDegree := by omega
    exact_mod_cast this
  have h0 : nb f 0 = 1 := by simp [nb, hf.coeff_zero]
  have hq : nb f (0 + 1) = nb f 1 * nb f 0 := by rw [h0, mul_one]
  have h := lc_tangent hpos (nb_logConcave hf) (p := 0) (by omega) hq (i := f.natDegree) le_rfl
  rw [pow_zero, mul_one, h0, one_mul] at h
  have hlead : 1 ≤ nb f f.natDegree := by
    unfold nb
    rw [Nat.choose_self, Nat.cast_one, div_one]
    exact_mod_cast coeff_pos_of_real_zeros f hf.coeff_zero hf.real _ le_rfl
  have h1 : 1 ≤ nb f 1 := by
    by_contra hlt
    push Not at hlt
    have := pow_lt_one₀ (hpos 1 (by omega)).le hlt (show f.natDegree ≠ 0 by omega)
    linarith
  unfold nb at h1
  rw [Nat.choose_one_right, one_le_div hd0] at h1
  exact_mod_cast h1

/-- The shadow inequality at rank one. -/
lemma rank_one {f : ℕ[X]} (hf : Good f) (hd : 2 ≤ f.natDegree) :
    minShadow 2 (f.coeff 2) ≤ f.coeff 1 := by
  have h1 := natDegree_le_coeff_one hf hd
  have hN := newton_nat f hf.real (coeff_pos_of_real_zeros f hf.coeff_zero hf.real) (j := 1)
    le_rfl (by omega)
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.sub_self, hf.coeff_zero, show f.natDegree - 1 = e + 1 by omega] at hN
  rw [he] at h1
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h1
  apply minShadow_two_le
  have hc := two_mul_choose_two (f.coeff 1)
  simp only [Nat.reduceAdd] at hN
  rw [ht] at hN hc ⊢
  rw [show 2 + e + t - 1 = e + t + 1 by omega] at hc
  have h2 : (e + 2) * (2 * f.coeff 2) ≤ (e + 2) * ((2 + e + t) * (e + t + 1)) := by
    have h3 : (2 + e + t) * (e + 1) ≤ (e + 2) * (e + t + 1) := by nlinarith
    have h4 := Nat.mul_le_mul_left (2 + e + t) h3
    nlinarith
  have := Nat.le_of_mul_le_mul_left h2 (by omega)
  omega

/-- The shadow inequality at rank two in degree three. -/
lemma rank_two_of_natDegree_three {f : ℕ[X]} (hf : Good f) (hd : f.natDegree = 3) :
    minShadow 3 (f.coeff 3) ≤ f.coeff 2 := by
  have hpos := coeff_pos_of_real_zeros f hf.coeff_zero hf.real
  have hN1 := newton_nat f hf.real hpos (j := 1) le_rfl (by omega)
  have hN2 := newton_nat f hf.real hpos (j := 2) (by norm_num) (by omega)
  rw [hd] at hN1 hN2
  simp only [Nat.sub_self, hf.coeff_zero, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul] at hN1 hN2
  have p2 := hpos 2 (by omega)
  have p3 := hpos 3 (by omega)
  set a := f.coeff 1
  set m := f.coeff 2
  set A := f.coeff 3
  have h1 : 3 * m ≤ a ^ 2 := by omega
  have h2 : 3 * (a * A) ≤ m ^ 2 := by omega
  have h3 : 27 * A ^ 2 ≤ m ^ 3 := by
    have h4 : (3 * (a * A)) ^ 2 ≤ (m ^ 2) ^ 2 := Nat.pow_le_pow_left h2 2
    have h5 := Nat.mul_le_mul_right (9 * A ^ 2) h1
    have h6 : m * (27 * A ^ 2) ≤ m * m ^ 3 := by nlinarith
    exact Nat.le_of_mul_le_mul_left h6 p2
  have hm : ∀ c, c ^ 3 < 27 * A ^ 2 → c < m := by
    intro c hc
    by_contra h
    push Not at h
    have := Nat.pow_le_pow_left h 3
    omega
  rcases Nat.lt_or_ge A 4 with h4 | h4
  · -- small leading coefficients
    have hsh : minShadow 3 A ≤ shTab 4 3 A :=
      (minShadow_le_minShadowOn (N := 4) (by simp [Nat.choose]; omega)).trans
        (minShadowOn_le_shTab _ _ _ (by simp [Nat.choose]; omega))
    refine hsh.trans ?_
    clear_value A
    interval_cases A
    · have := hm 2 (by norm_num); exact le_trans (by decide) this
    · have := hm 4 (by norm_num); exact le_trans (by decide) this
    · have := hm 6 (by norm_num); exact le_trans (by decide) this.le
  · have h8 : 8 ≤ m := hm 7 (by nlinarith)
    have h8' : (8 : ℝ) ≤ m := by exact_mod_cast h8
    have hm0 : (0 : ℝ) < m := by linarith
    have h3' : (27 : ℝ) * A ^ 2 ≤ m ^ 3 := by exact_mod_cast h3
    have hA0 : (0 : ℝ) ≤ A := by positivity
    set t : ℝ := 3 * A / m with ht
    have ht0 : 0 ≤ t := by positivity
    have ht2 : 3 * t ^ 2 ≤ m := by
      rw [ht, div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    have htm : m * t = 3 * A := by rw [ht]; field_simp
    refine approx_two.minShadow_le (y := t + 11 / 4) (by norm_num) (by norm_num)
      (by push_cast; linarith) ?_ ?_
    · have e : rb (t + 11 / 4) 2 = (t + 11 / 4) * (t + 7 / 4) / 2 := by
        simp only [rb, Finset.prod_range_succ, Finset.prod_range_zero]; push_cast; ring
      rw [e]
      by_cases h : t ≤ 38 / 25
      · nlinarith
      · push Not at h; nlinarith
    · push_cast
      linarith

/-- An irreducible polynomial of the class is the f-polynomial of a simplicial complex. -/
theorem realizable_irreducible {f : ℕ[X]} (hf : Good f) (hirr : Irreducible (toZ f)) :
    Realizable fun j => f.coeff j := by
  apply realizable_poly_of_minShadow_le f hf.coeff_zero
  intro p
  by_cases hp : p + 1 ≤ f.natDegree
  swap
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), minShadow_zero]; exact Nat.zero_le _
  rcases p with _ | _ | p
  · rw [hf.coeff_zero]; exact minShadow_one_le _
  · exact rank_one hf hp
  · by_cases h4 : 4 ≤ f.natDegree
    · exact shadow_of_irreducible hf hirr h4 (by omega) hp
    · obtain rfl : p = 0 := by omega
      exact rank_two_of_natDegree_three hf (by omega)

/-- **The Bell–Skandera theorem.** Let `f` be a polynomial with natural number coefficients,
constant term `1` and only real zeros. There is a finite simplicial complex `K` with exactly
`f.coeff j` faces of cardinality `j`, for every `j`. -/
theorem bell_skandera (f : ℕ[X]) (h0 : f.coeff 0 = 1)
    (hreal : ∀ z : ℂ, aeval z f = 0 → z.im = 0) :
    ∃ K : Finset (Finset ℕ), (∀ s ∈ K, ∀ t ⊆ s, t ∈ K) ∧ ∀ j, #{s ∈ K | #s = j} = f.coeff j :=
  realizable_of_irreducible (fun _ hg hirr => realizable_irreducible hg hirr) f ⟨h0, hreal⟩

end BellSkandera
end SolBellFile17


open Polynomial BellSkandera

theorem solution (P : Polynomial ℕ) (h0 : P.coeff 0 = 1)
    (hreal : ∀ z : ℂ, P.eval₂ (Nat.castRingHom ℂ) z = 0 → z.im = 0) :
    ∃ K : Finset (Finset ℕ),
      (∀ S ∈ K, ∀ T : Finset ℕ, T ⊆ S → T ∈ K) ∧
      ∀ j : ℕ, (K.filter fun S => S.card = j).card = P.coeff j := by
  refine BellSkandera.bell_skandera P h0 ?_
  intro z hz
  rw [Polynomial.aeval_def] at hz
  have hmap : (algebraMap ℕ ℂ) = Nat.castRingHom ℂ := by
    ext n; simp [Nat.castRingHom]
  rw [hmap] at hz
  exact hreal z hz
