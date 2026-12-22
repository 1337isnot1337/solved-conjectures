import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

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
