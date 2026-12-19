import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Extremal two-stamp bases are eventually asymmetric

Formalization of `results/kohonen-extremal-symmetry` (Kohonen, Question 3).

Main results:
* `KohonenExtremalSymmetry.finite_upper_bound`: if `A ⊆ ℕ` contains `0`, has maximum `m` and
  `K = #A ≥ 100000`, covers `[0, N]` by `A + A` with `N ≥ m`, and has end discrepancy
  `d ≤ 10⁻⁶`, then `N < 0.402995 K²`.
* `KohonenExtremalSymmetry.symmetric_upper_bound`: the same for symmetric bases (`d = 0`).
* `KohonenExtremalSymmetry.extremizer_discrepancy`, `extremizer_not_symmetric`: every extremizer
  of size `K ≥ 100000` has `d > 10⁻⁶`, *assuming* (explicit hypothesis) that some basis of size
  `K` containing `0` has range `≥ 0.402995 K²` (the separate ordinary lower construction).

The proof follows the source: a discrete comparison claim (Abel summation against the end
discrepancy, a diagonal count and a Riemann sum), the cosine-transform sign argument, and
rational Taylor enclosures checked by kernel `decide`.
-/

namespace KohonenExtremalSymmetry
open Real Finset
open scoped Pointwise

def cTF {F : Type*} [Field F] : ℕ → F → F
  | 0, _ => 0
  | n+1, x => cTF n x + (-1)^n * x^(2*n) / ((2*n).factorial : F)
def sTF {F : Type*} [Field F] : ℕ → F → F
  | 0, _ => 0
  | n+1, x => sTF n x + (-1)^n * x^(2*n+1) / ((2*n+1).factorial : F)
def errQ (n : ℕ) (x : ℚ) : ℚ := 2 * |x|^(2*n) / ((2*n).factorial : ℚ)

lemma cTF_cast (n : ℕ) (q : ℚ) : ((cTF n q : ℚ) : ℝ) = cTF n (q : ℝ) := by
  induction n with
  | zero => simp [cTF]
  | succ n ih => simp [cTF, ih]
lemma sTF_cast (n : ℕ) (q : ℚ) : ((sTF n q : ℚ) : ℝ) = sTF n (q : ℝ) := by
  induction n with
  | zero => simp [sTF]
  | succ n ih => simp [sTF, ih]
lemma errQ_cast (n : ℕ) (q : ℚ) :
    ((errQ n q : ℚ) : ℝ) = |(q:ℝ)|^(2*n) / ((2*n).factorial : ℝ) * 2 := by
  simp [errQ]; ring

lemma exp_partial (y : ℝ) (n : ℕ) :
    ∑ m ∈ range (2*n), ((y:ℂ) * Complex.I)^m / (m.factorial : ℂ)
      = ((cTF n y : ℝ) : ℂ) + ((sTF n y : ℝ) : ℂ) * Complex.I := by
  induction n with
  | zero => simp [cTF, sTF]
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by ring, sum_range_succ, sum_range_succ, ih]
    simp only [cTF, sTF]
    push_cast
    have h1 : ((y:ℂ) * Complex.I)^(2*n) = (y:ℂ)^(2*n) * (-1)^n := by
      rw [mul_pow, pow_mul Complex.I, Complex.I_sq]
    have h2 : ((y:ℂ) * Complex.I)^(2*n+1) = (y:ℂ)^(2*n+1) * (-1)^n * Complex.I := by
      rw [pow_succ, h1, pow_succ]; ring
    rw [h1, h2]; ring

lemma taylor (y : ℝ) (n : ℕ) (hy : |y| / ((2*n).succ : ℝ) ≤ 1/2) :
    |cos y - cTF n y| ≤ |y|^(2*n) / ((2*n).factorial : ℝ) * 2 ∧
    |sin y - sTF n y| ≤ |y|^(2*n) / ((2*n).factorial : ℝ) * 2 := by
  have hn : ‖(y:ℂ) * Complex.I‖ = |y| := by simp
  have hb := Complex.exp_bound' (x := (y:ℂ) * Complex.I) (n := 2*n) (by rw [hn]; exact_mod_cast hy)
  rw [exp_partial, hn] at hb
  constructor
  · have := (Complex.abs_re_le_norm (Complex.exp ((y:ℂ) * Complex.I) -
      (((cTF n y : ℝ) : ℂ) + ((sTF n y : ℝ) : ℂ) * Complex.I))).trans hb
    simpa [Complex.exp_ofReal_mul_I_re] using this
  · have := (Complex.abs_im_le_norm (Complex.exp ((y:ℂ) * Complex.I) -
      (((cTF n y : ℝ) : ℂ) + ((sTF n y : ℝ) : ℂ) * Complex.I))).trans hb
    simpa [Complex.exp_ofReal_mul_I_im] using this

/-- Rational enclosures. -/
lemma enc (n : ℕ) (q : ℚ) (hq : 2 * |q| ≤ 2*n+1) :
    ((cTF n q - errQ n q : ℚ) : ℝ) ≤ cos q ∧ cos (q:ℝ) ≤ ((cTF n q + errQ n q : ℚ) : ℝ) ∧
    ((sTF n q - errQ n q : ℚ) : ℝ) ≤ sin q ∧ sin (q:ℝ) ≤ ((sTF n q + errQ n q : ℚ) : ℝ) := by
  have hy : |(q:ℝ)| / ((2*n).succ : ℝ) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]; push_cast
    have : (2 * |(q:ℝ)| : ℝ) ≤ 2*n+1 := by rw [← Rat.cast_abs]; exact_mod_cast hq
    linarith
  obtain ⟨h1, h2⟩ := taylor q n hy
  push_cast [cTF_cast, sTF_cast, errQ_cast]
  rw [abs_le] at h1 h2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2]


noncomputable def X (m a : ℕ) : ℝ := (a:ℝ)/m - 1/2

def four (g : ℝ → ℝ) (x y : ℝ) : ℝ := g (x+y) + g (x-y) + g (-x+y) + g (-x-y)

noncomputable def SR (A : Finset ℕ) (m : ℕ) (g : ℝ → ℝ) : ℝ :=
  ∑ a ∈ A, ∑ a' ∈ A, four g (X m a) (X m a')

lemma tele (H : ℕ → ℝ) {p m : ℕ} (hp : p ≤ m) :
    H p = H m + ∑ s ∈ range m, (if p ≤ s then (1:ℝ) else 0) * (H s - H (s+1)) := by
  have : ∑ s ∈ range m, (if p ≤ s then (1:ℝ) else 0) * (H s - H (s+1))
      = ∑ s ∈ Ico p m, (H s - H (s+1)) := by
    simp_rw [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    congr 1
    ext s; simp [mem_Ico, and_comm]
  rw [this, Finset.sum_Ico_eq_sum_range]
  have h2 := Finset.sum_range_sub' (fun k => H (p+k)) (m-p)
  simp only [← add_assoc, add_zero, Nat.add_sub_cancel' hp] at h2
  rw [h2]; ring

lemma abel (A : Finset ℕ) (m : ℕ) (hA : ∀ a ∈ A, a ≤ m) (H : ℕ → ℝ) (D : ℝ)
    (hD : ∀ j ≤ m, |((A ∩ Icc 0 j).card : ℝ) - (A ∩ Icc (m-j) m).card| ≤ D) :
    |∑ a ∈ A, H (m - a) - ∑ a ∈ A, H a| ≤ (∑ s ∈ range m, |H s - H (s+1)|) * D := by
  have e1 : ∑ a ∈ A, H a = A.card * H m +
      ∑ s ∈ range m, ((A ∩ Icc 0 s).card : ℝ) * (H s - H (s+1)) := by
    calc ∑ a ∈ A, H a = ∑ a ∈ A, (H m + ∑ s ∈ range m,
          (if a ≤ s then (1:ℝ) else 0) * (H s - H (s+1))) :=
          sum_congr rfl (fun a ha => tele H (hA a ha))
      _ = _ := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_comm]
        congr 1
        refine sum_congr rfl (fun s _ => ?_)
        rw [← sum_mul, sum_boole]
        congr 3
        ext a; simp [mem_Icc]
  have e2 : ∑ a ∈ A, H (m - a) = A.card * H m +
      ∑ s ∈ range m, ((A ∩ Icc (m - s) m).card : ℝ) * (H s - H (s+1)) := by
    calc ∑ a ∈ A, H (m - a) = ∑ a ∈ A, (H m + ∑ s ∈ range m,
          (if m - a ≤ s then (1:ℝ) else 0) * (H s - H (s+1))) :=
          sum_congr rfl (fun a ha => tele H (Nat.sub_le m a))
      _ = _ := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_comm]
        congr 1
        refine sum_congr rfl (fun s hs => ?_)
        rw [← sum_mul, sum_boole]
        congr 3
        have hs' := mem_range.1 hs
        ext a; simp only [mem_filter, mem_inter, mem_Icc]
        constructor
        · rintro ⟨h1, h2⟩; have := hA a h1; exact ⟨h1, by omega, this⟩
        · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega⟩
  rw [e1, e2, add_sub_add_left_eq_sub, ← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s hs => ?_)
  rw [← sub_mul, abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_sub_comm]
  exact hD s (mem_range.1 hs).le

/-- The class of test functions of the comparison claim. -/
structure Test (g : ℝ → ℝ) : Prop where
  cont : Continuous g
  even : ∀ x, g (-x) = g x
  zero : g 0 = 0
  nonneg : ∀ x ∈ Set.Icc (-1:ℝ) 1, 0 ≤ g x
  le_two : ∀ x ∈ Set.Icc (-1:ℝ) 1, g x ≤ 2
  lip : ∀ x ∈ Set.Icc (-1:ℝ) 1, ∀ y ∈ Set.Icc (-1:ℝ) 1, |g x - g y| ≤ 9 * |x - y|

noncomputable def hh (g : ℝ → ℝ) (m s : ℕ) : ℝ := g (min ((s:ℝ)/m - 1) 0)

lemma gsplit {g : ℝ → ℝ} (hg : Test g) (z : ℝ) : g z = g (min z 0) + g (min (-z) 0) := by
  rcases le_total z 0 with h | h
  · rw [min_eq_left h, min_eq_right (by linarith), hg.zero, add_zero]
  · rw [min_eq_right h, min_eq_left (by linarith), hg.zero, zero_add, hg.even]

lemma four_split {g : ℝ → ℝ} (hg : Test g) (x y : ℝ) :
    four g x y = 2 * (g (min (x+y) 0) + g (min (x-y) 0) + g (min (-x+y) 0) + g (min (-x-y) 0)) := by
  unfold four
  rw [gsplit hg (x+y), gsplit hg (x-y), gsplit hg (-x+y), gsplit hg (-x-y)]
  rw [show -(x+y) = -x-y by ring, show -(x-y) = -x+y by ring, show -(-x+y) = x-y by ring,
    show -(-x-y) = x+y by ring]
  ring

lemma mem_grid (m s : ℕ) : min ((s:ℝ)/m - 1) 0 ∈ Set.Icc (-1:ℝ) 1 := by
  constructor
  · refine le_min ?_ (by norm_num)
    have : (0:ℝ) ≤ (s:ℝ)/m := by positivity
    linarith
  · exact (min_le_right _ _).trans (by norm_num)

lemma hh_nonneg {g : ℝ → ℝ} (hg : Test g) (m s : ℕ) : 0 ≤ hh g m s := hg.nonneg _ (mem_grid m s)
lemma hh_le_two {g : ℝ → ℝ} (hg : Test g) (m s : ℕ) : hh g m s ≤ 2 := hg.le_two _ (mem_grid m s)

lemma hh_lip {g : ℝ → ℝ} (hg : Test g) {m : ℕ} (hm : 0 < m) (j : ℕ) :
    |hh g m j - hh g m (j+1)| ≤ 9 / m := by
  unfold hh
  refine (hg.lip _ (mem_grid m j) _ (mem_grid m (j+1))).trans ?_
  have h1 := abs_min_sub_min_le_max ((j:ℝ)/m - 1) 0 (((j+1:ℕ):ℝ)/m - 1) 0
  simp only [sub_self, abs_zero] at h1
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h2 : |(j:ℝ)/m - 1 - (((j+1:ℕ):ℝ)/m - 1)| = 1/m := by
    push_cast
    rw [show (j:ℝ)/m - 1 - ((j+1)/m - 1) = -(1/m) by field_simp; ring, abs_neg,
      abs_of_pos (by positivity)]
  rw [h2, max_eq_left (by positivity)] at h1
  calc 9 * |min ((j:ℝ)/m - 1) 0 - min (((j+1:ℕ):ℝ)/m - 1) 0| ≤ 9 * (1/m) := by gcongr
    _ = 9 / m := by ring

lemma var_le {g : ℝ → ℝ} (hg : Test g) {m : ℕ} (hm : 0 < m) (c : ℕ) :
    ∑ s ∈ range m, |hh g m (c+s) - hh g m (c+s+1)| ≤ 9 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  calc ∑ s ∈ range m, |hh g m (c+s) - hh g m (c+s+1)| ≤ ∑ s ∈ range m, (9 / m : ℝ) :=
        sum_le_sum fun s _ => hh_lip hg hm (c+s)
    _ = 9 := by rw [sum_const, card_range, nsmul_eq_mul]; field_simp

lemma grid_eq (g : ℝ → ℝ) {m : ℕ} (hm : 0 < m) {a a' : ℕ} (ha : a ≤ m) (ha' : a' ≤ m) :
    g (min (X m a + X m a') 0) = hh g m (a + a') ∧
    g (min (X m a - X m a') 0) = hh g m (a + (m - a')) ∧
    g (min (-X m a + X m a') 0) = hh g m ((m - a) + a') ∧
    g (min (-X m a - X m a') 0) = hh g m ((m - a) + (m - a')) := by
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold hh X
  refine ⟨?_, ?_, ?_, ?_⟩ <;> congr 2 <;> push_cast [Nat.cast_sub ha, Nat.cast_sub ha'] <;>
    field_simp <;> ring

lemma SR_split {g : ℝ → ℝ} (hg : Test g) {A : Finset ℕ} {m : ℕ} (hm : 0 < m)
    (hA : ∀ a ∈ A, a ≤ m) :
    SR A m g = 2 * ((∑ a ∈ A, ∑ a' ∈ A, hh g m (a + a')) +
      (∑ a ∈ A, ∑ a' ∈ A, hh g m (a + (m - a'))) +
      (∑ a ∈ A, ∑ a' ∈ A, hh g m ((m - a) + a')) +
      (∑ a ∈ A, ∑ a' ∈ A, hh g m ((m - a) + (m - a')))) := by
  unfold SR
  rw [mul_add, mul_add, mul_add, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun a ha => ?_
  rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun a' ha' => ?_
  obtain ⟨e1, e2, e3, e4⟩ := grid_eq g hm (hA a ha) (hA a' ha')
  rw [four_split hg, e1, e2, e3, e4]; ring

lemma T1_bound {g : ℝ → ℝ} (hg : Test g) {A : Finset ℕ} {m : ℕ}
    (hA : ∀ a ∈ A, a ≤ m) (hcov : ∀ j < m, j ∈ A + A) :
    2 * ∑ s ∈ range m, hh g m s - 2 * A.card ≤ ∑ a ∈ A, ∑ a' ∈ A, hh g m (a + a') := by
  set r : ℕ → ℝ := fun s => ∑ a ∈ A, ∑ a' ∈ A, (if a + a' = s then (1:ℝ) else 0) with hr
  set Dg : ℕ → ℝ := fun s => ∑ a ∈ A, (if a + a = s then (1:ℝ) else 0) with hDg
  have step1 : ∑ a ∈ A, ∑ a' ∈ A, hh g m (a + a') = ∑ s ∈ range (2*m+1), r s * hh g m s := by
    have : ∀ a ∈ A, ∀ a' ∈ A, hh g m (a + a') =
        ∑ s ∈ range (2*m+1), (if a + a' = s then (1:ℝ) else 0) * hh g m s := by
      intro a ha a' ha'
      simp_rw [ite_mul, one_mul, zero_mul]
      rw [sum_ite_eq]
      have hmem : a + a' ∈ range (2*m+1) := mem_range.2 (by have := hA a ha; have := hA a' ha'; omega)
      simp [hmem]
    calc ∑ a ∈ A, ∑ a' ∈ A, hh g m (a + a')
        = ∑ a ∈ A, ∑ a' ∈ A, ∑ s ∈ range (2*m+1), (if a + a' = s then (1:ℝ) else 0) * hh g m s :=
          sum_congr rfl fun a ha => sum_congr rfl fun a' ha' => this a ha a' ha'
      _ = ∑ a ∈ A, ∑ s ∈ range (2*m+1), ∑ a' ∈ A,
            (if a + a' = s then (1:ℝ) else 0) * hh g m s := sum_congr rfl fun a _ => sum_comm
      _ = ∑ s ∈ range (2*m+1), ∑ a ∈ A, ∑ a' ∈ A,
            (if a + a' = s then (1:ℝ) else 0) * hh g m s := sum_comm
      _ = _ := by simp_rw [hr, sum_mul]
  have rnn : ∀ s, 0 ≤ r s := fun s => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
    split_ifs <;> norm_num
  have Dnn : ∀ s, 0 ≤ Dg s := fun s => sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have step3 : ∀ s < m, 2 - Dg s ≤ r s := by
    intro s hs
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.mem_add.1 (hcov s hs)
    have inner : ∀ a ∈ A, ∀ a' ∈ A, a + a' = s →
        1 ≤ ∑ b ∈ A, (if a + b = s then (1:ℝ) else 0) := by
      intro a _ a' ha' h
      have := single_le_sum (f := fun b => if a + b = s then (1:ℝ) else 0)
        (fun b _ => by split_ifs <;> norm_num) ha'
      simpa [h] using this
    have innn : ∀ a, 0 ≤ ∑ b ∈ A, (if a + b = s then (1:ℝ) else 0) :=
      fun a => sum_nonneg fun _ _ => by split_ifs <;> norm_num
    by_cases hne : x = y
    · subst hne
      have h1 : 1 ≤ r s := by
        have := single_le_sum (f := fun a => ∑ b ∈ A, (if a + b = s then (1:ℝ) else 0))
          (fun a _ => innn a) hx
        exact (inner x hx x hx hxy).trans this
      have h2 : 1 ≤ Dg s := by
        have := single_le_sum (f := fun a => (if a + a = s then (1:ℝ) else 0))
          (fun b _ => by split_ifs <;> norm_num) hx
        simp only [hxy, ite_true] at this
        exact this
      linarith
    · have hsub : ({x, y} : Finset ℕ) ⊆ A := by
        intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
      have := sum_le_sum_of_subset_of_nonneg (f := fun a => ∑ b ∈ A, (if a + b = s then (1:ℝ) else 0))
        hsub (fun a _ _ => innn a)
      rw [sum_pair hne] at this
      have h1 := inner x hx y hy hxy
      have h2 := inner y hy x hx (by omega)
      have := Dnn s
      simp only [hr]
      linarith
  have step5 : ∑ s ∈ range m, Dg s ≤ A.card := by
    simp only [hDg]
    rw [sum_comm]
    calc ∑ a ∈ A, ∑ s ∈ range m, (if a + a = s then (1:ℝ) else 0) ≤ ∑ a ∈ A, (1:ℝ) := by
          refine sum_le_sum fun a _ => ?_
          rw [sum_ite_eq]; split_ifs <;> norm_num
      _ = A.card := by simp
  rw [step1]
  calc 2 * ∑ s ∈ range m, hh g m s - 2 * A.card
      ≤ 2 * ∑ s ∈ range m, hh g m s - 2 * ∑ s ∈ range m, Dg s := by linarith
    _ ≤ ∑ s ∈ range m, (2 - Dg s) * hh g m s := by
        rw [mul_sum, mul_sum, ← sum_sub_distrib]
        refine sum_le_sum fun s _ => ?_
        have := hh_le_two hg m s; have := hh_nonneg hg m s; have := Dnn s
        nlinarith
    _ ≤ ∑ s ∈ range m, r s * hh g m s :=
        sum_le_sum fun s hs => mul_le_mul_of_nonneg_right (step3 s (mem_range.1 hs))
          (hh_nonneg hg m s)
    _ ≤ ∑ s ∈ range (2*m+1), r s * hh g m s :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
          (fun s _ _ => mul_nonneg (rnn s) (hh_nonneg hg m s))

lemma riemann {g : ℝ → ℝ} (hg : Test g) {m : ℕ} (hm : 0 < m) :
    (m:ℝ) * ∫ x in (-1:ℝ)..0, g x ≤ ∑ s ∈ range m, g ((s:ℝ)/m - 1) + 9/2 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  set pts : ℕ → ℝ := fun k => (k:ℝ)/m - 1 with hpts
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (f := g) (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))
    (a := pts) (n := m) (fun k _ => hg.cont.intervalIntegrable _ _)
  have h0 : pts 0 = -1 := by simp [hpts]
  have hmm : pts m = 0 := by simp [hpts, hm'.ne']
  rw [h0, hmm] at hsum
  rw [← hsum, mul_sum]
  have piece : ∀ k < m, (m:ℝ) * ∫ x in pts k..pts (k+1), g x ≤ g (pts k) + 9 / (2*m) := by
    intro k hk
    have hle : pts k ≤ pts (k+1) := by simp only [hpts]; push_cast; gcongr; linarith
    have hlo : -1 ≤ pts k := by
      simp only [hpts]; have : (0:ℝ) ≤ (k:ℝ)/m := by positivity
      linarith
    have hhi : pts (k+1) ≤ 0 := by
      simp only [hpts]
      have : ((k+1:ℕ):ℝ)/m ≤ 1 := by
        rw [div_le_one hm']; exact_mod_cast hk
      linarith
    have hmono := intervalIntegral.integral_mono_on hle (hg.cont.intervalIntegrable (μ := MeasureTheory.volume) _ _)
      (f := g) (g := fun x => g (pts k) + 9 * (x - pts k))
      ((by fun_prop : Continuous fun x : ℝ => g (pts k) + 9 * (x - pts k)).intervalIntegrable _ _)
      (fun x hx => by
        have hx1 : x ∈ Set.Icc (-1:ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hk1 : pts k ∈ Set.Icc (-1:ℝ) 1 := ⟨hlo, by linarith⟩
        have := hg.lip x hx1 (pts k) hk1
        rw [abs_of_nonneg (by linarith [hx.1] : (0:ℝ) ≤ x - pts k)] at this
        linarith [le_abs_self (g x - g (pts k))])
    have hcalc : ∫ x in pts k..pts (k+1), (g (pts k) + 9 * (x - pts k))
        = g (pts k) * (pts (k+1) - pts k) + 9 * (pts (k+1) - pts k)^2 / 2 := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
        ((by fun_prop : Continuous fun x : ℝ => 9*(x - pts k)).intervalIntegrable _ _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_right (fun x => x)]
      simp [integral_id]; ring
    have hd : pts (k+1) - pts k = 1/m := by simp only [hpts]; push_cast; field_simp; ring
    rw [hcalc, hd] at hmono
    calc (m:ℝ) * ∫ x in pts k..pts (k+1), g x
        ≤ m * (g (pts k) * (1/m) + 9 * (1/m)^2/2) := by gcongr
      _ = g (pts k) + 9 / (2*m) := by field_simp
  calc ∑ k ∈ range m, (m:ℝ) * ∫ x in pts k..pts (k+1), g x
      ≤ ∑ k ∈ range m, (g (pts k) + 9 / (2*m)) := sum_le_sum fun k hk => piece k (mem_range.1 hk)
    _ = ∑ s ∈ range m, g ((s:ℝ)/m - 1) + 9/2 := by
        rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
        have : (m:ℝ) * (9/(2*m)) = 9/2 := by field_simp
        rw [this]

lemma claim {A : Finset ℕ} {m : ℕ} (hm : 0 < m) (hA : ∀ a ∈ A, a ≤ m)
    (hcov : ∀ j < m, j ∈ A + A) (D : ℝ)
    (hD : ∀ j ≤ m, |((A ∩ Icc 0 j).card : ℝ) - (A ∩ Icc (m-j) m).card| ≤ D)
    {b0 : ℝ} (hb0 : 0 ≤ b0) (hb0K : b0 * (A.card:ℝ)^2 ≤ 2*m) {g : ℝ → ℝ} (hg : Test g) :
    8*(A.card:ℝ)^2*b0*(∫ x in (-1:ℝ)..0, g x) - 36*b0*(A.card:ℝ)^2/m - 16*A.card - 72*D*A.card
      ≤ SR A m g := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0 (Nat.zero_le _))
  have hsplit := SR_split hg hm hA
  have shift : ∀ c ≤ m,
      |∑ a' ∈ A, hh g m (c + (m - a')) - ∑ a' ∈ A, hh g m (c + a')| ≤ 9 * D := by
    intro c _
    exact (abel A m hA (fun s => hh g m (c + s)) D hD).trans
      (mul_le_mul_of_nonneg_right (var_le hg hm c) hD0)
  have h21 : |(∑ a ∈ A, ∑ a' ∈ A, hh g m (a + (m - a'))) - ∑ a ∈ A, ∑ a' ∈ A, hh g m (a + a')|
      ≤ 9 * D * A.card := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun a ha => shift a (hA a ha)).trans ?_)
    rw [sum_const, nsmul_eq_mul]; ring_nf; rfl
  have h43 : |(∑ a ∈ A, ∑ a' ∈ A, hh g m ((m - a) + (m - a'))) -
      ∑ a ∈ A, ∑ a' ∈ A, hh g m ((m - a) + a')| ≤ 9 * D * A.card := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum fun a _ => shift (m - a) (Nat.sub_le _ _)).trans ?_)
    rw [sum_const, nsmul_eq_mul]; ring_nf; rfl
  have h32 : (∑ a ∈ A, ∑ a' ∈ A, hh g m ((m - a) + a')) =
      ∑ a ∈ A, ∑ a' ∈ A, hh g m (a + (m - a')) := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [add_comm]
  have hT1 := T1_bound hg hA hcov
  have hSg : ∑ s ∈ range m, hh g m s = ∑ s ∈ range m, g ((s:ℝ)/m - 1) := by
    refine sum_congr rfl fun s hs => ?_
    unfold hh
    rw [min_eq_left]
    have : (s:ℝ)/m ≤ 1 := by
      rw [div_le_one hm']; exact_mod_cast (mem_range.1 hs).le
    linarith
  have hSg0 : 0 ≤ ∑ s ∈ range m, hh g m s := sum_nonneg fun s _ => hh_nonneg hg m s
  have hR := riemann hg hm
  rw [← hSg] at hR
  set Sg := ∑ s ∈ range m, hh g m s
  set I0 := ∫ x in (-1:ℝ)..0, g x
  set K : ℝ := (A.card : ℝ)
  have e1 : K^2*b0*I0 ≤ K^2*b0*((Sg + 9/2)/m) :=
    mul_le_mul_of_nonneg_left (by rw [le_div_iff₀ hm']; linarith) (by positivity)
  have e2 : K^2*b0*((Sg+9/2)/m) = (K^2*b0)*Sg/m + 9/2*b0*K^2/m := by ring
  have e3 : (K^2*b0)*Sg/m ≤ 2*Sg := by
    rw [div_le_iff₀ hm']; nlinarith
  rw [abs_le] at h21 h43
  have e4 : 36*b0*K^2/m = 8 * (9/2*b0*K^2/m) := by ring
  linarith

/-- The test functions used: `α (1 - cos (s x)) - β (1 - cos (t x))`. -/
noncomputable def tf (α β s t : ℝ) (x : ℝ) : ℝ := α*(1 - cos (s*x)) - β*(1 - cos (t*x))

noncomputable def Cc (A : Finset ℕ) (m : ℕ) (s : ℝ) : ℝ := ∑ a ∈ A, cos (s * X m a)

lemma four_tf (α β s t x y : ℝ) :
    four (tf α β s t) x y = α*(4 - 4*(cos (s*x) * cos (s*y))) - β*(4 - 4*(cos (t*x) * cos (t*y))) := by
  unfold four tf
  simp only [mul_add, mul_sub, mul_neg, cos_add, cos_sub, cos_neg, sin_neg]
  ring

lemma SR_tf (A : Finset ℕ) (m : ℕ) (α β s t : ℝ) :
    SR A m (tf α β s t) = α*(4*(A.card:ℝ)^2 - 4*(Cc A m s)^2) - β*(4*(A.card:ℝ)^2 - 4*(Cc A m t)^2) := by
  unfold SR Cc
  simp_rw [four_tf]
  simp only [sum_sub_distrib, ← mul_sum, ← sum_mul, sum_const, nsmul_eq_mul]
  ring

lemma integral_cos_mul {s : ℝ} (hs : s ≠ 0) : ∫ x in (-1:ℝ)..0, cos (s*x) = sin s / s := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) hs]
  simp [integral_cos]; field_simp

lemma I0_tf (α β : ℝ) {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    ∫ x in (-1:ℝ)..0, tf α β s t x = α*(1 - sin s / s) - β*(1 - sin t / t) := by
  unfold tf
  rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun x : ℝ => α*(1 - cos (s*x))).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x : ℝ => β*(1 - cos (t*x))).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous fun x : ℝ => cos (s*x)).intervalIntegrable _ _),
    intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous fun x : ℝ => cos (t*x)).intervalIntegrable _ _),
    integral_cos_mul hs, integral_cos_mul ht]
  simp


/-! ## Rational enclosures and the elementary numerical bounds -/

def cLo (n : ℕ) (q : ℚ) : ℚ := cTF n q - errQ n q
def cHi (n : ℕ) (q : ℚ) : ℚ := cTF n q + errQ n q
def sLo (n : ℕ) (q : ℚ) : ℚ := sTF n q - errQ n q
def sHi (n : ℕ) (q : ℚ) : ℚ := sTF n q + errQ n q

lemma enc' (n : ℕ) (q : ℚ) (hq : 2 * |q| ≤ 2*n+1) :
    (cLo n q : ℝ) ≤ cos q ∧ cos (q:ℝ) ≤ (cHi n q : ℝ) ∧
    (sLo n q : ℝ) ≤ sin q ∧ sin (q:ℝ) ≤ (sHi n q : ℝ) := enc n q hq

noncomputable def Rf (t : ℝ) : ℝ := 1 - 2*(403/1000) + 2*(403/1000) * (sin t / t)
noncomputable def Ff (t : ℝ) : ℝ := Rf t - 19/1000 * (t/(9/2))^2
noncomputable def Gf (x : ℝ) : ℝ := cos (27/2*x) + 22/15 * cos (6*x) - 3/4 * cos (9*x)

lemma num_sin94 : (3:ℝ)/4 < sin (9/4) := by
  have h := (enc' 10 (9/4) (by norm_num)).2.2.1
  have hq : (3/4 : ℚ) < sLo 10 (9/4) := by decide +kernel
  have : ((3/4 : ℚ) : ℝ) < ((sLo 10 (9/4) : ℚ) : ℝ) := by exact_mod_cast hq
  push_cast at this h; linarith

lemma num_R45 : Rf (9/2) + 8/100000 < 19/1000 := by
  have h := (enc' 22 (9/2) (by norm_num)).2.2.2
  have hq : (1 - 2*(403/1000) + 2*(403/1000) * (sHi 22 (9/2) / (9/2)) + 8/100000 : ℚ)
      < 19/1000 := by decide +kernel
  have hq' : ((1 - 2*(403/1000) + 2*(403/1000) * (sHi 22 (9/2) / (9/2)) + 8/100000 : ℚ) : ℝ)
      < ((19/1000 : ℚ) : ℝ) := by exact_mod_cast hq
  push_cast at hq' h
  have : sin (9/2:ℝ) / (9/2) ≤ (sHi 22 (9/2) : ℝ) / (9/2) := div_le_div_of_nonneg_right h (by norm_num)
  unfold Rf; linarith

lemma num_R3 : Rf 3 + 8/100000 < 1/4 := by
  have h := (enc' 22 3 (by norm_num)).2.2.2
  have hq : (1 - 2*(403/1000) + 2*(403/1000) * (sHi 22 3 / 3) + 8/100000 : ℚ) < 1/4 := by
    decide +kernel
  have hq' : ((1 - 2*(403/1000) + 2*(403/1000) * (sHi 22 3 / 3) + 8/100000 : ℚ) : ℝ)
      < ((1/4 : ℚ) : ℝ) := by exact_mod_cast hq
  push_cast at hq' h
  have : sin (3:ℝ) / 3 ≤ (sHi 22 3 : ℝ) / 3 := div_le_div_of_nonneg_right h (by norm_num)
  unfold Rf; linarith

lemma num_R9 : Rf 9 + 8/100000 < (481/1000)^2 := by
  have h := (enc' 22 9 (by norm_num)).2.2.2
  have hq : (1 - 2*(403/1000) + 2*(403/1000) * (sHi 22 9 / 9) + 8/100000 : ℚ) < (481/1000)^2 := by
    decide +kernel
  have hq' : ((1 - 2*(403/1000) + 2*(403/1000) * (sHi 22 9 / 9) + 8/100000 : ℚ) : ℝ)
      < (((481/1000)^2 : ℚ) : ℝ) := by exact_mod_cast hq
  push_cast at hq' h
  have : sin (9:ℝ) / 9 ≤ (sHi 22 9 : ℝ) / 9 := div_le_div_of_nonneg_right h (by norm_num)
  unfold Rf; linarith

lemma num_F6 : (350/1000:ℝ)^2 < Ff 6 := by
  have h := (enc' 22 6 (by norm_num)).2.2.1
  have hq : ((350/1000)^2 : ℚ) < 1 - 2*(403/1000) + 2*(403/1000) * (sLo 22 6 / 6)
      - 19/1000 * (6/(9/2))^2 := by decide +kernel
  have hq' : ((((350/1000)^2 : ℚ)) : ℝ) < ((1 - 2*(403/1000) + 2*(403/1000) * (sLo 22 6 / 6)
      - 19/1000 * (6/(9/2))^2 : ℚ) : ℝ) := by exact_mod_cast hq
  push_cast at hq' h
  have : (sLo 22 6 : ℝ) / 6 ≤ sin (6:ℝ) / 6 := div_le_div_of_nonneg_right h (by norm_num)
  unfold Ff Rf; linarith

lemma num_F135 : (266/1000:ℝ)^2 < Ff (27/2) := by
  have h := (enc' 22 (27/2) (by norm_num)).2.2.1
  have hq : ((266/1000)^2 : ℚ) < 1 - 2*(403/1000) + 2*(403/1000) * (sLo 22 (27/2) / (27/2))
      - 19/1000 * ((27/2)/(9/2))^2 := by decide +kernel
  have hq' : ((((266/1000)^2 : ℚ)) : ℝ) < ((1 - 2*(403/1000) + 2*(403/1000) *
      (sLo 22 (27/2) / (27/2)) - 19/1000 * ((27/2)/(9/2))^2 : ℚ) : ℝ) := by exact_mod_cast hq
  push_cast at hq' h
  have : (sLo 22 (27/2) : ℝ) / (27/2) ≤ sin (27/2:ℝ) / (27/2) :=
    div_le_div_of_nonneg_right h (by norm_num)
  unfold Ff Rf; linarith

/-- Lower bound for `sin` on `[p, p+h]` from enclosures at `p`. -/
lemma sin_interval {p s h clo slo : ℝ} (hc : clo ≤ cos p) (hs : slo ≤ sin p)
    (hs0 : 0 ≤ s) (hsh : s ≤ h) :
    min slo (slo + h*clo) - (h^2/2 + h^3/6) ≤ sin (p+s) := by
  rw [sin_add]
  have e1 := one_sub_sq_div_two_le_cos (x := s)
  have e1' := cos_le_one s
  have e2 := abs_sub_sin_le s
  rw [abs_of_nonneg hs0] at e2
  have hS := sin_le_one p
  have hS' := neg_one_le_sin p
  have hC := abs_cos_le_one p
  have t1 : sin p * (cos s - 1) ≥ cos s - 1 := by nlinarith
  have t2 : cos p * (sin s - s) ≥ -(s^3/6) := by
    have : |cos p * (sin s - s)| ≤ s^3/6 := by
      rw [abs_mul]
      calc |cos p| * |sin s - s| ≤ 1 * |sin s - s| := by gcongr
        _ = |s - sin s| := by rw [one_mul, abs_sub_comm]
        _ ≤ s^3/6 := e2
    linarith [neg_abs_le (cos p * (sin s - s))]
  have t3 : slo + s * clo ≥ min slo (slo + h*clo) := by
    rcases le_total 0 clo with hc0 | hc0
    · exact (min_le_left _ _).trans (by nlinarith)
    · exact (min_le_right _ _).trans (by nlinarith)
  have t4 : s^2/2 ≤ h^2/2 := by gcongr
  have t5 : s^3/6 ≤ h^3/6 := by gcongr
  have t6 : cos p * s ≥ clo * s := by nlinarith
  nlinarith

def sigQ (p : ℚ) : ℚ := min (sLo 22 p) (sLo 22 p + 1/8 * cLo 22 p) - ((1/8)^2/2 + (1/8)^3/6)
def fLowQ (p : ℚ) : ℚ := 1 - 2*(403/1000) +
  2*(403/1000) * (if 0 ≤ sigQ p then sigQ p / (p + 1/8) else sigQ p / p) - 19/1000*((p+1/8)/(9/2))^2

def fOK (j : ℕ) : Bool :=
  decide (0 < fLowQ (6 + (j:ℚ)/8)) && decide (2 * |6 + (j:ℚ)/8| ≤ 2*22+1)

lemma fOK_0 : (List.range' 0 20).all fOK = true := by decide +kernel
lemma fOK_1 : (List.range' 20 20).all fOK = true := by decide +kernel
lemma fOK_2 : (List.range' 40 20).all fOK = true := by decide +kernel

lemma fOK_all (j : ℕ) (hj : j < 60) : fOK j = true := by
  have key : ∀ a, (List.range' a 20).all fOK = true → a ≤ j → j < a + 20 → fOK j = true :=
    fun a h h1 h2 => List.all_eq_true.1 h j (List.mem_range'_1.2 ⟨h1, h2⟩)
  rcases (by omega : j < 20 ∨ (20 ≤ j ∧ j < 40) ∨ (40 ≤ j ∧ j < 60)) with h | h | h
  · exact key 0 fOK_0 (by omega) (by omega)
  · exact key 20 fOK_1 h.1 (by omega)
  · exact key 40 fOK_2 h.1 (by omega)

lemma F_pos_piece (p : ℚ) (hp : 6 ≤ p) (hpos : 0 < fLowQ p) (hpre : 2 * |p| ≤ 2*22+1)
    (t : ℝ) (ht1 : (p:ℝ) ≤ t) (ht2 : t ≤ (p:ℝ) + 1/8) : 0 < Ff t := by
  obtain ⟨hc, -, hs, -⟩ := enc' 22 p hpre
  have hp' : (6:ℝ) ≤ p := by exact_mod_cast hp
  have hsin := sin_interval (p := (p:ℝ)) (s := t - p) (h := 1/8) hc hs (by linarith) (by linarith)
  rw [add_sub_cancel] at hsin
  have hsig : ((sigQ p : ℚ) : ℝ) = min (sLo 22 p : ℝ) ((sLo 22 p : ℝ) + 1/8 * (cLo 22 p : ℝ))
      - ((1/8)^2/2 + (1/8)^3/6) := by
    unfold sigQ; push_cast; rfl
  rw [← hsig] at hsin
  have hq2 : (t/(9/2))^2 ≤ (((p:ℝ)+1/8)/(9/2))^2 :=
    pow_le_pow_left₀ (div_nonneg (by linarith) (by norm_num))
      (div_le_div_of_nonneg_right ht2 (by norm_num)) 2
  have htpos : 0 < t := by linarith
  unfold fLowQ at hpos
  unfold Ff Rf
  by_cases hσ : 0 ≤ sigQ p
  · simp only [hσ, ↓reduceIte] at hpos
    have hpos' : ((0:ℚ):ℝ) < ((1 - 2*(403/1000) + 2*(403/1000) * (sigQ p / (p + 1/8))
        - 19/1000*((p+1/8)/(9/2))^2 : ℚ) : ℝ) := by exact_mod_cast hpos
    push_cast at hpos'
    have hσ' : (0:ℝ) ≤ sigQ p := by exact_mod_cast hσ
    have : (sigQ p : ℝ) / ((p:ℝ) + 1/8) ≤ sin t / t := by
      calc (sigQ p : ℝ) / ((p:ℝ) + 1/8) ≤ (sigQ p : ℝ) / t :=
            div_le_div_of_nonneg_left hσ' htpos ht2
        _ ≤ sin t / t := div_le_div_of_nonneg_right hsin htpos.le
    linarith
  · simp only [hσ, ↓reduceIte] at hpos
    have hpos' : ((0:ℚ):ℝ) < ((1 - 2*(403/1000) + 2*(403/1000) * (sigQ p / p)
        - 19/1000*((p+1/8)/(9/2))^2 : ℚ) : ℝ) := by exact_mod_cast hpos
    push_cast at hpos'
    have hσ' : (sigQ p : ℝ) < 0 := by exact_mod_cast (not_le.1 hσ)
    have hp0 : (0:ℝ) < p := by linarith
    have : (sigQ p : ℝ) / (p:ℝ) ≤ sin t / t := by
      calc (sigQ p : ℝ) / (p:ℝ) ≤ (sigQ p : ℝ) / t := by
            rw [div_le_div_iff₀ hp0 htpos]; nlinarith
        _ ≤ sin t / t := div_le_div_of_nonneg_right hsin htpos.le
    linarith

lemma num_F_pos (t : ℝ) (ht1 : 6 ≤ t) (ht2 : t ≤ 27/2) : 0 < Ff t := by
  set j : ℕ := min (⌊(t - 6) * 8⌋₊) 59 with hj
  have hj59 : j ≤ 59 := min_le_right _ _
  have hfl := Nat.floor_le (a := (t-6)*8) (by linarith)
  have hjle : (j:ℝ) ≤ (t-6)*8 := (Nat.cast_le.2 (min_le_left _ _)).trans hfl
  have hjge : (t - 6) * 8 ≤ j + 1 := by
    rcases le_total (⌊(t - 6) * 8⌋₊) 59 with h | h
    · rw [hj, min_eq_left h]; exact (Nat.lt_floor_add_one _).le
    · rw [hj, min_eq_right h]; push_cast; linarith
  have hmem := fOK_all j (by omega)
  simp only [fOK, Bool.and_eq_true, decide_eq_true_eq] at hmem
  obtain ⟨hpos, hpre⟩ := hmem
  refine F_pos_piece (6 + (j:ℚ)/8) (by have : (0:ℚ) ≤ (j:ℚ)/8 := by positivity
                                       linarith) hpos hpre t ?_ ?_
  · push_cast; linarith
  · push_cast; linarith

/-- Lower and upper linearizations of `cos (w (p+s))`. -/
lemma cos_lin {w p s h clo chi slo shi : ℝ} (hw : 0 ≤ w) (hs0 : 0 ≤ s) (hsh : s ≤ h)
    (hc1 : clo ≤ cos (w*p)) (hc2 : cos (w*p) ≤ chi) (hs1 : slo ≤ sin (w*p))
    (hs2 : sin (w*p) ≤ shi) :
    clo - w*s*shi - ((w*h)^2/2 + (w*h)^3/6) ≤ cos (w*(p+s)) ∧
    cos (w*(p+s)) ≤ chi - w*s*slo + ((w*h)^2/2 + (w*h)^3/6) := by
  have hws : 0 ≤ w*s := mul_nonneg hw hs0
  have hwsh : w*s ≤ w*h := mul_le_mul_of_nonneg_left hsh hw
  rw [mul_add, cos_add]
  have e1 := one_sub_sq_div_two_le_cos (x := w*s)
  have e1' := cos_le_one (w*s)
  have e2 := abs_sub_sin_le (w*s)
  rw [abs_of_nonneg hws] at e2
  have hC := abs_cos_le_one (w*p)
  have hS := abs_sin_le_one (w*p)
  have b1 : |cos (w*p) * (cos (w*s) - 1)| ≤ (w*h)^2/2 := by
    rw [abs_mul, abs_of_nonpos (show cos (w*s) - 1 ≤ 0 by linarith)]
    calc |cos (w*p)| * -(cos (w*s) - 1) ≤ 1 * -(cos (w*s) - 1) := by
          gcongr; linarith
      _ ≤ (w*s)^2/2 := by linarith
      _ ≤ (w*h)^2/2 := by gcongr
  have b2 : |sin (w*p) * (sin (w*s) - w*s)| ≤ (w*h)^3/6 := by
    rw [abs_mul]
    calc |sin (w*p)| * |sin (w*s) - w*s| ≤ 1 * |sin (w*s) - w*s| := by gcongr
      _ = |w*s - sin (w*s)| := by rw [one_mul, abs_sub_comm]
      _ ≤ (w*s)^3/6 := e2
      _ ≤ (w*h)^3/6 := by gcongr
  have key : cos (w*p) * cos (w*s) - sin (w*p) * sin (w*s) =
      cos (w*p) - (w*s) * sin (w*p) + (cos (w*p) * (cos (w*s) - 1)) -
        (sin (w*p) * (sin (w*s) - w*s)) := by ring
  rw [key]
  have l1 := neg_abs_le (cos (w*p) * (cos (w*s) - 1))
  have l2 := le_abs_self (sin (w*p) * (sin (w*s) - w*s))
  have l3 := le_abs_self (cos (w*p) * (cos (w*s) - 1))
  have l4 := neg_abs_le (sin (w*p) * (sin (w*s) - w*s))
  have m1 : w*s*sin (w*p) ≤ w*s*shi := mul_le_mul_of_nonneg_left hs2 hws
  have m2 : w*s*slo ≤ w*s*sin (w*p) := mul_le_mul_of_nonneg_left hs1 hws
  constructor <;> nlinarith

def gV0 (p : ℚ) : ℚ := cLo 20 (27/2*p) + 22/15 * cLo 20 (6*p) - 3/4 * cHi 20 (9*p)
def gDv (p : ℚ) : ℚ := 27/2 * sHi 20 (27/2*p) + 22/15 * 6 * sHi 20 (6*p) - 3/4 * 9 * sLo 20 (9*p)
def gE : ℚ := ((27/2*(1/200))^2/2 + (27/2*(1/200))^3/6) + 22/15 * ((6*(1/200))^2/2 +
  (6*(1/200))^3/6) + 3/4 * ((9*(1/200))^2/2 + (9*(1/200))^3/6)
def gLowQ (p : ℚ) : ℚ := min (gV0 p) (gV0 p - 1/200 * gDv p) - gE

def gOK (j : ℕ) : Bool :=
  decide (-41/100 < gLowQ ((j:ℚ)/200)) && decide (2 * |27/2 * ((j:ℚ)/200)| ≤ 2*20+1) &&
  decide (2 * |6 * ((j:ℚ)/200)| ≤ 2*20+1) && decide (2 * |9 * ((j:ℚ)/200)| ≤ 2*20+1)

lemma gOK_0 : (List.range' 0 20).all gOK = true := by decide +kernel
lemma gOK_1 : (List.range' 20 20).all gOK = true := by decide +kernel
lemma gOK_2 : (List.range' 40 20).all gOK = true := by decide +kernel
lemma gOK_3 : (List.range' 60 20).all gOK = true := by decide +kernel
lemma gOK_4 : (List.range' 80 20).all gOK = true := by decide +kernel

lemma gOK_all (j : ℕ) (hj : j < 100) : gOK j = true := by
  have key : ∀ a, (List.range' a 20).all gOK = true → a ≤ j → j < a + 20 → gOK j = true :=
    fun a h h1 h2 => List.all_eq_true.1 h j (List.mem_range'_1.2 ⟨h1, h2⟩)
  rcases (by omega : j < 20 ∨ (20 ≤ j ∧ j < 40) ∨ (40 ≤ j ∧ j < 60) ∨ (60 ≤ j ∧ j < 80) ∨
      (80 ≤ j ∧ j < 100)) with h | h | h | h | h
  · exact key 0 gOK_0 (by omega) (by omega)
  · exact key 20 gOK_1 h.1 (by omega)
  · exact key 40 gOK_2 h.1 (by omega)
  · exact key 60 gOK_3 h.1 (by omega)
  · exact key 80 gOK_4 h.1 (by omega)

lemma G_piece (p : ℚ) (hlow : -41/100 < gLowQ p) (h1 : 2 * |27/2 * p| ≤ 2*20+1)
    (h2 : 2 * |6 * p| ≤ 2*20+1) (h3 : 2 * |9 * p| ≤ 2*20+1)
    (x : ℝ) (hx1 : (p:ℝ) ≤ x) (hx2 : x ≤ (p:ℝ) + 1/200) : -41/100 < Gf x := by
  obtain ⟨a1, a2, a3, a4⟩ := enc' 20 _ h1
  obtain ⟨b1, b2, b3, b4⟩ := enc' 20 _ h2
  obtain ⟨c1, c2, c3, c4⟩ := enc' 20 _ h3
  push_cast at a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4
  have hs0 : 0 ≤ x - p := by linarith
  have hsh : x - p ≤ 1/200 := by linarith
  have A := (cos_lin (w := 27/2) (by norm_num) hs0 hsh a1 a2 a3 a4).1
  have B := (cos_lin (w := 6) (by norm_num) hs0 hsh b1 b2 b3 b4).1
  have C := (cos_lin (w := 9) (by norm_num) hs0 hsh c1 c2 c3 c4).2
  rw [add_sub_cancel] at A B C
  have hl' : (((-41/100 : ℚ)) : ℝ) < ((gLowQ p : ℚ) : ℝ) := by exact_mod_cast hlow
  unfold gLowQ gV0 gDv gE at hl'
  push_cast at hl'
  set V0 : ℝ := (cLo 20 (27/2*p) : ℝ) + 22/15 * (cLo 20 (6*p) : ℝ) - 3/4 * (cHi 20 (9*p) : ℝ)
  set Dv : ℝ := 27/2 * (sHi 20 (27/2*p) : ℝ) + 22/15 * 6 * (sHi 20 (6*p) : ℝ) -
    3/4 * 9 * (sLo 20 (9*p) : ℝ)
  have hlin : min V0 (V0 - 1/200 * Dv) ≤ V0 - (x - p) * Dv := by
    rcases le_total Dv 0 with hD | hD
    · exact (min_le_left _ _).trans (by nlinarith)
    · exact (min_le_right _ _).trans (by nlinarith)
  have heq : V0 - (x - p) * Dv = ((cLo 20 (27/2*p) : ℝ) - 27/2*(x - p)*(sHi 20 (27/2*p) : ℝ)) +
      22/15 * ((cLo 20 (6*p) : ℝ) - 6*(x - p)*(sHi 20 (6*p) : ℝ)) -
      3/4 * ((cHi 20 (9*p) : ℝ) - 9*(x - p)*(sLo 20 (9*p) : ℝ)) := by
    simp only [V0, Dv]; ring
  unfold Gf
  linarith

lemma Gf_even (x : ℝ) : Gf (-x) = Gf x := by simp [Gf, mul_neg, cos_neg]

lemma num_G (x : ℝ) (hx : |x| ≤ 1/2) : -41/100 < Gf x := by
  have hred : ∀ y : ℝ, 0 ≤ y → y ≤ 1/2 → -41/100 < Gf y := by
    intro y hy0 hy1
    set j : ℕ := min (⌊y * 200⌋₊) 99 with hj
    have hfl := Nat.floor_le (a := y*200) (by linarith)
    have hjle : (j:ℝ) ≤ y*200 := (Nat.cast_le.2 (min_le_left _ _)).trans hfl
    have hjge : y * 200 ≤ j + 1 := by
      rcases le_total (⌊y * 200⌋₊) 99 with h | h
      · rw [hj, min_eq_left h]; exact (Nat.lt_floor_add_one _).le
      · rw [hj, min_eq_right h]; push_cast; linarith
    have hmem := gOK_all j (by omega)
    simp only [gOK, Bool.and_eq_true, decide_eq_true_eq] at hmem
    obtain ⟨⟨⟨hlow, h1⟩, h2⟩, h3⟩ := hmem
    refine G_piece _ hlow h1 h2 h3 y ?_ ?_
    · push_cast; linarith
    · push_cast; linarith
  rcases le_total 0 x with h | h
  · exact hred x h (by rw [abs_of_nonneg h] at hx; exact hx)
  · rw [← Gf_even]; exact hred (-x) (by linarith) (by rw [abs_of_nonpos h] at hx; linarith)

/-! ## Test functions and the sinc comparison -/

lemma conc_sin {u v : ℝ} (hv : 0 < v) (hvπ : v ≤ π) (hu : 0 ≤ u) (huv : u ≤ v) :
    u * sin v ≤ v * sin u := by
  have h := strictConcaveOn_sin_Icc.concaveOn.2 (show v ∈ Set.Icc 0 π from ⟨hv.le, hvπ⟩)
    (show (0:ℝ) ∈ Set.Icc 0 π from ⟨le_refl 0, pi_pos.le⟩) (div_nonneg hu hv.le)
    (show 0 ≤ 1 - u/v by rw [sub_nonneg, div_le_one hv]; exact huv) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, sin_zero] at h
  rw [div_mul_cancel₀ u hv.ne'] at h
  have := mul_le_mul_of_nonneg_left h hv.le
  calc u * sin v = v * (u / v * sin v) := by field_simp
    _ ≤ v * sin u := this

lemma sinc_cmp {u v : ℝ} (hu : 0 < u) (hu' : u ≤ 9/4) (huv : u ≤ v) :
    u * |sin v| ≤ v * sin u := by
  have hv : 0 < v := by linarith
  have hπ := pi_gt_three
  have hsu : 0 ≤ sin u := sin_nonneg_of_nonneg_of_le_pi hu.le (by linarith)
  by_cases hvπ : v ≤ π
  · rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hv.le hvπ)]
    exact conc_sin hv hvπ hu.le huv
  · have hvπ' : π < v := not_le.1 hvπ
    have h1 : u * sin (9/4) ≤ 9/4 * sin u := conc_sin (by norm_num) (by linarith) hu.le hu'
    have h94 := num_sin94
    have h2 : |sin v| ≤ 1 := abs_sin_le_one v
    have h3 : u ≤ 3 * sin u := by nlinarith
    calc u * |sin v| ≤ u * 1 := by gcongr
      _ ≤ 3 * sin u := by linarith
      _ ≤ v * sin u := by nlinarith

lemma one_sub_cos_two (w : ℝ) : 1 - cos (2*w) = 2 * sin w ^ 2 := by
  rw [cos_two_mul, cos_sq']; ring

lemma H_nonneg_aux {t y : ℝ} (ht : 9/2 ≤ t) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ((9/2)/t)^2 * (1 - cos (t*y)) ≤ 1 - cos (9/2*y) := by
  rcases hy0.eq_or_lt with h | h
  · subst h; simp
  set u := 9/4*y with hu
  set v := t*y/2 with hv
  have htu : t*y = 2*v := by rw [hv]; ring
  have hau : 9/2*y = 2*u := by rw [hu]; ring
  rw [htu, hau, one_sub_cos_two, one_sub_cos_two]
  have hu0 : 0 < u := by rw [hu]; positivity
  have huv : u ≤ v := by rw [hu, hv]; nlinarith
  have hc := sinc_cmp hu0 (by rw [hu]; linarith) huv
  have hsu : 0 ≤ sin u := sin_nonneg_of_nonneg_of_le_pi hu0.le (by linarith [pi_gt_three])
  have hsq : u^2 * sin v ^ 2 ≤ v^2 * sin u ^ 2 := by
    have h0 : 0 ≤ u * |sin v| := by positivity
    have := mul_le_mul hc hc h0 (by positivity)
    calc u^2 * sin v ^ 2 = (u * |sin v|) * (u * |sin v|) := by rw [← sq_abs (sin v)]; ring
      _ ≤ (v * sin u) * (v * sin u) := this
      _ = v^2 * sin u ^ 2 := by ring
  have hratio : (9/2)/t = u/v := by rw [hu, hv]; field_simp; ring
  have hv0 : 0 < v := by linarith
  rw [hratio, div_pow]
  have : u^2 / v^2 * sin v ^ 2 ≤ sin u ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
  linarith

lemma H_nonneg {t x : ℝ} (ht : 9/2 ≤ t) (hx : |x| ≤ 1) :
    ((9/2)/t)^2 * (1 - cos (t*x)) ≤ 1 - cos (9/2*x) := by
  have h1 : cos (t*x) = cos (t*|x|) := by
    rw [← cos_abs (t*x), abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ t)]
  have h2 : cos (9/2*x) = cos (9/2*|x|) := by
    rw [← cos_abs (9/2*x), abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 9/2)]
  rw [h1, h2]
  exact H_nonneg_aux ht (abs_nonneg x) hx

lemma tf_lip {α β s t : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 ≤ s) (ht : 0 ≤ t) (x y : ℝ) :
    |tf α β s t x - tf α β s t y| ≤ (α*s + β*t) * |x - y| := by
  unfold tf
  have e : α * (1 - cos (s * x)) - β * (1 - cos (t * x)) - (α * (1 - cos (s * y)) - β * (1 - cos (t * y)))
      = α * (cos (s*y) - cos (s*x)) - β * (cos (t*y) - cos (t*x)) := by ring
  rw [e]
  have h1 : |cos (s*y) - cos (s*x)| ≤ s * |x - y| := by
    refine (abs_cos_sub_cos_le _ _).trans ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg hs, abs_sub_comm]
  have h2 : |cos (t*y) - cos (t*x)| ≤ t * |x - y| := by
    refine (abs_cos_sub_cos_le _ _).trans ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg ht, abs_sub_comm]
  calc |α * (cos (s*y) - cos (s*x)) - β * (cos (t*y) - cos (t*x))|
      ≤ |α * (cos (s*y) - cos (s*x))| + |β * (cos (t*y) - cos (t*x))| := abs_sub _ _
    _ = α * |cos (s*y) - cos (s*x)| + β * |cos (t*y) - cos (t*x)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]
    _ ≤ α * (s * |x - y|) + β * (t * |x - y|) := by gcongr
    _ = (α*s + β*t) * |x - y| := by ring

lemma tf_even (α β s t x : ℝ) : tf α β s t (-x) = tf α β s t x := by
  simp [tf, mul_neg, cos_neg]

lemma tf_cont (α β s t : ℝ) : Continuous (tf α β s t) := by
  unfold tf; fun_prop

lemma test_g {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 9) : Test (tf 1 0 s 1) where
  cont := tf_cont _ _ _ _
  even := tf_even _ _ _ _
  zero := by simp [tf]
  nonneg := fun x _ => by simp only [tf]; nlinarith [cos_le_one (s*x)]
  le_two := fun x _ => by simp only [tf]; nlinarith [neg_one_le_cos (s*x)]
  lip := fun x _ y _ => (tf_lip (by norm_num) le_rfl hs0 (by norm_num) x y).trans
    (by gcongr; linarith)

lemma test_H {t : ℝ} (ht : 6 ≤ t) : Test (tf 1 (((9/2)/t)^2) (9/2) t) where
  cont := tf_cont _ _ _ _
  even := tf_even _ _ _ _
  zero := by simp [tf]
  nonneg := fun x hx => by
    simp only [tf]
    have := H_nonneg (t := t) (x := x) (by linarith) (abs_le.2 ⟨by linarith [hx.1], hx.2⟩)
    linarith
  le_two := fun x _ => by
    simp only [tf]
    have h1 := neg_one_le_cos (9/2*x)
    have h2 := cos_le_one (t*x)
    have : 0 ≤ ((9/2)/t)^2 * (1 - cos (t*x)) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  lip := fun x _ y _ => by
    refine (tf_lip (by norm_num) (sq_nonneg _) (by norm_num) (by linarith) x y).trans ?_
    have ht0 : 0 < t := by linarith
    have : ((9/2)/t)^2 * t ≤ 81/24 := by
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    gcongr
    linarith

/-! ## The sign argument -/

/-- The sign argument of the source, from the comparison inequality for the test functions. -/
lemma sign_argument (A : Finset ℕ) (m : ℕ) (hK : 0 < A.card)
    (hX : ∀ a ∈ A, |X m a| ≤ 1/2)
    (key : ∀ α β s t : ℝ, Test (tf α β s t) → s ≠ 0 → t ≠ 0 →
      2*(403/1000)*(α*(1 - sin s / s) - β*(1 - sin t / t)) - 8/100000
        ≤ SR A m (tf α β s t) / (4*(A.card:ℝ)^2)) : False := by
  have hK' : (0:ℝ) < A.card := by exact_mod_cast hK
  set φ : ℝ → ℝ := fun s => Cc A m s / A.card with hφ
  have hSR : ∀ α β s t, SR A m (tf α β s t) / (4*(A.card:ℝ)^2) = α*(1 - φ s^2) - β*(1 - φ t^2) := by
    intro α β s t; rw [SR_tf, hφ]; field_simp
  -- frequencies 3 and 9
  have hg : ∀ s : ℝ, 0 < s → s ≤ 9 → φ s ^ 2 ≤ Rf s + 8/100000 := by
    intro s hs0 hs9
    have := key 1 0 s 1 (test_g hs0.le hs9) hs0.ne' one_ne_zero
    rw [hSR] at this; unfold Rf; linarith
  have h3 := hg 3 (by norm_num) (by norm_num)
  have h9 := hg 9 (by norm_num) le_rfl
  have hR3 := num_R3
  have hR9 := num_R9
  have hφ3 : φ 3 < 1/2 := by nlinarith
  have hφ9 : -(481/1000) < φ 9 := by nlinarith
  -- the double angle
  have hφ6 : φ 6 < 0 := by
    have hsum : Cc A m 6 ≤ 2 * Cc A m 3 - A.card := by
      unfold Cc
      calc ∑ a ∈ A, cos (6 * X m a) ≤ ∑ a ∈ A, (2 * cos (3 * X m a) - 1) := by
            refine sum_le_sum fun a ha => ?_
            have hxa := abs_le.1 (hX a ha)
            have hc0 : 0 ≤ cos (3 * X m a) :=
              cos_nonneg_of_mem_Icc ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩
            have hc1 := cos_le_one (3 * X m a)
            have : cos (6 * X m a) = 2 * cos (3 * X m a)^2 - 1 := by
              rw [show 6 * X m a = 2 * (3 * X m a) by ring, cos_two_mul]
            rw [this]; nlinarith
        _ = 2 * ∑ a ∈ A, cos (3 * X m a) - A.card := by
            rw [sum_sub_distrib, ← mul_sum]; simp
    have : φ 6 ≤ 2 * φ 3 - 1 := by
      simp only [hφ]; rw [div_le_iff₀ hK']
      calc Cc A m 6 ≤ 2 * Cc A m 3 - A.card := hsum
        _ = (2 * (Cc A m 3 / A.card) - 1) * A.card := by field_simp
    linarith
  -- the difference test functions
  have hR45 := num_R45
  have hF : ∀ t ∈ Set.Icc (6:ℝ) (27/2), Ff t ≤ φ t ^ 2 := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have := key 1 (((9/2)/t)^2) (9/2) t (test_H ht.1) (by norm_num) ht0.ne'
    rw [hSR] at this
    set β := ((9/2)/t)^2 with hβ
    have hb : β * (t/(9/2))^2 = 1 := by rw [hβ]; field_simp
    have h1 : β * (φ t ^ 2 - Rf t) ≥ -(19/1000) := by
      unfold Rf at hR45 ⊢; nlinarith [sq_nonneg (φ (9/2))]
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (t/(9/2)))
    unfold Ff
    nlinarith
  have hcont : Continuous φ := by
    simp only [hφ, Cc]; fun_prop
  have hneg : ∀ t ∈ Set.Icc (6:ℝ) (27/2), φ t < 0 := by
    intro t ht
    rcases lt_or_ge (φ t) 0 with hlt | hpos
    · exact hlt
    exfalso
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc ht.1 hcont.continuousOn
      (show (0:ℝ) ∈ Set.Icc (φ 6) (φ t) from ⟨hφ6.le, hpos⟩)
    have hsI : s ∈ Set.Icc (6:ℝ) (27/2) := ⟨hs.1, hs.2.trans ht.2⟩
    have := hF s hsI
    rw [hs0] at this
    have := num_F_pos s hsI.1 hsI.2
    nlinarith
  have hF6 := hF 6 ⟨le_rfl, by norm_num⟩
  have hF135 := hF (27/2) ⟨by norm_num, le_rfl⟩
  have n6 := num_F6
  have n135 := num_F135
  have hφ6' : φ 6 < -(350/1000) := by
    have := hneg 6 ⟨le_rfl, by norm_num⟩; nlinarith
  have hφ135 : φ (27/2) < -(266/1000) := by
    have := hneg (27/2) ⟨by norm_num, le_rfl⟩; nlinarith
  -- the support bound
  have hGsum : ∑ a ∈ A, Gf (X m a) = Cc A m (27/2) + 22/15 * Cc A m 6 - 3/4 * Cc A m 9 := by
    unfold Gf Cc; rw [sum_sub_distrib, sum_add_distrib, mul_sum, mul_sum]
  have hlow : ∑ a ∈ A, (-41/100 : ℝ) < ∑ a ∈ A, Gf (X m a) :=
    sum_lt_sum_of_nonempty (card_pos.1 hK) fun a ha => num_G _ (hX a ha)
  rw [sum_const, nsmul_eq_mul, hGsum] at hlow
  have e : Cc A m (27/2) + 22/15 * Cc A m 6 - 3/4 * Cc A m 9 =
      A.card * (φ (27/2) + 22/15 * φ 6 - 3/4 * φ 9) := by simp only [hφ]; field_simp
  rw [e] at hlow
  have : -41/100 < φ (27/2) + 22/15 * φ 6 - 3/4 * φ 9 := by
    by_contra hc
    have := mul_le_mul_of_nonneg_left (not_lt.1 hc) hK'.le
    linarith
  linarith

/-! ## The finite upper bound -/

/-- The discrepancy of the two ends of `A ⊆ [0, m]`:
`d = (1/K) max_{0 ≤ j ≤ m} |#(A ∩ [0,j]) - #(A ∩ [m-j, m])|` with `K = #A`. -/
noncomputable def discrepancy (A : Finset ℕ) (m : ℕ) : ℝ :=
  (((Finset.range (m+1)).sup fun j =>
      Int.natAbs (((A ∩ Icc 0 j).card : ℤ) - (A ∩ Icc (m - j) m).card) : ℕ) : ℝ) / A.card

lemma discrepancy_bound {A : Finset ℕ} {m : ℕ} (hK : 0 < A.card) {d : ℝ}
    (hd : discrepancy A m ≤ d) :
    ∀ j ≤ m, |((A ∩ Icc 0 j).card : ℝ) - (A ∩ Icc (m - j) m).card| ≤ d * A.card := by
  intro j hj
  have hK' : (0:ℝ) < A.card := by exact_mod_cast hK
  have hle := Finset.le_sup (f := fun j =>
    Int.natAbs (((A ∩ Icc 0 j).card : ℤ) - (A ∩ Icc (m - j) m).card))
    (mem_range.2 (Nat.lt_succ_of_le hj))
  have hle' : ((Int.natAbs (((A ∩ Icc 0 j).card : ℤ) - (A ∩ Icc (m - j) m).card) : ℕ) : ℝ) ≤
      (((Finset.range (m+1)).sup fun j =>
        Int.natAbs (((A ∩ Icc 0 j).card : ℤ) - (A ∩ Icc (m - j) m).card) : ℕ) : ℝ) := by
    exact_mod_cast hle
  rw [Nat.cast_natAbs] at hle'
  push_cast at hle'
  unfold discrepancy at hd
  rw [div_le_iff₀ hK'] at hd
  linarith

/-- **Finite upper bound**, for any `m` bounding `A` from above. -/
theorem upper_bound_of_le (A : Finset ℕ) (m N : ℕ) (hA : ∀ a ∈ A, a ≤ m)
    (hK : 100000 ≤ A.card) (hcov : ∀ j ≤ N, j ∈ A + A) (hadm : m ≤ N)
    (hd : discrepancy A m ≤ 1/10^6) :
    (N:ℝ) < 402995/1000000 * (A.card:ℝ)^2 := by
  by_contra hN
  have hN' := not_lt.1 hN
  have hKpos : 0 < A.card := by omega
  have hK1 : (100000:ℝ) ≤ A.card := by exact_mod_cast hK
  have hN2m : N ≤ 2*m := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.mem_add.1 (hcov N le_rfl)
    have := hA x hx; have := hA y hy; omega
  have hb0K : 402995/1000000 * (A.card:ℝ)^2 ≤ 2*m := by
    have : (N:ℝ) ≤ 2*m := by exact_mod_cast hN2m
    linarith
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso; rw [h] at hb0K; push_cast at hb0K; nlinarith
    · exact h
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hcov' : ∀ j < m, j ∈ A + A := fun j hj => hcov j (by omega)
  have hD := discrepancy_bound hKpos hd
  have hX : ∀ a ∈ A, |X m a| ≤ 1/2 := by
    intro a ha; unfold X
    have h1 : (0:ℝ) ≤ a / m := by positivity
    have h2 : (a:ℝ)/m ≤ 1 := by rw [div_le_one hm']; exact_mod_cast hA a ha
    rw [abs_le]; constructor <;> linarith
  refine sign_argument A m hKpos hX ?_
  intro α β s t hg hs ht
  have hc := claim hm hA hcov' (1/10^6 * A.card) hD (by norm_num) hb0K hg
  have hI0 : ∫ x in (-1:ℝ)..0, tf α β s t x = α*(1 - sin s / s) - β*(1 - sin t / t) :=
    I0_tf α β hs ht
  have hI2 : ∫ x in (-1:ℝ)..0, tf α β s t x ≤ 2 := by
    have := intervalIntegral.integral_mono_on (by norm_num : (-1:ℝ) ≤ 0)
      ((tf_cont α β s t).intervalIntegrable (μ := MeasureTheory.volume) _ _) intervalIntegrable_const
      (fun x hx => hg.le_two x ⟨hx.1, by linarith [hx.2]⟩)
    simpa using this
  rw [← hI0, le_div_iff₀ (by positivity)]
  set I0 := ∫ x in (-1:ℝ)..0, tf α β s t x
  set K : ℝ := ((A.card : ℕ) : ℝ)
  have hmb : 36 * (402995/1000000) * K^2 / m ≤ 72 := by
    rw [div_le_iff₀ hm']; nlinarith
  have h1 : K^2 * I0 ≤ K^2 * 2 := mul_le_mul_of_nonneg_left hI2 (sq_nonneg K)
  have h2 : 100000 * K ≤ K^2 := by nlinarith
  nlinarith

/-- **Finite upper bound** (README statement). Let `A ⊆ ℕ` contain `0`, with maximum `m`
and `K = #A ≥ 100000`. If `[0, N] ⊆ A + A` with `N ≥ m` (in particular if `N` is the range of
an admissible basis) and the discrepancy satisfies `d ≤ 10⁻⁶`, then `N < 0.402995 K²`. -/
theorem finite_upper_bound (A : Finset ℕ) (h0 : 0 ∈ A) (hK : 100000 ≤ A.card) (N : ℕ)
    (hcov : ∀ j ≤ N, j ∈ A + A) (hadm : A.max' ⟨0, h0⟩ ≤ N)
    (hd : discrepancy A (A.max' ⟨0, h0⟩) ≤ 1/10^6) :
    (N:ℝ) < 402995/1000000 * (A.card:ℝ)^2 :=
  upper_bound_of_le A _ N (fun a ha => A.le_max' a ha) hK hcov hadm hd

lemma discrepancy_eq_zero_of_symm (A : Finset ℕ) (m : ℕ) (hA : ∀ a ∈ A, a ≤ m)
    (hsym : ∀ a ∈ A, m - a ∈ A) : discrepancy A m = 0 := by
  unfold discrepancy
  have : ((Finset.range (m+1)).sup fun j =>
      Int.natAbs (((A ∩ Icc 0 j).card : ℤ) - (A ∩ Icc (m - j) m).card)) = 0 := by
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun j hj => ?_)
    have hj' := Nat.lt_succ_iff.1 (mem_range.1 hj)
    have hc : (A ∩ Icc 0 j).card = (A ∩ Icc (m - j) m).card := by
      refine Finset.card_nbij' (fun a => m - a) (fun a => m - a) ?_ ?_ ?_ ?_
      · intro a ha
        simp only [coe_inter, Set.mem_inter_iff, mem_coe, coe_Icc, Set.mem_Icc] at ha ⊢
        exact ⟨hsym a ha.1, by omega, by omega⟩
      · intro a ha
        simp only [coe_inter, Set.mem_inter_iff, mem_coe, coe_Icc, Set.mem_Icc] at ha ⊢
        exact ⟨hsym a ha.1, by omega, by omega⟩
      · intro a ha
        simp only [coe_inter, Set.mem_inter_iff, mem_coe, coe_Icc, Set.mem_Icc] at ha
        have := hA a ha.1; dsimp only; omega
      · intro a ha
        simp only [coe_inter, Set.mem_inter_iff, mem_coe, coe_Icc, Set.mem_Icc] at ha
        have := hA a ha.1; dsimp only; omega
    rw [hc, sub_self, Int.natAbs_zero]
  rw [this]; simp

/-- Symmetric admissible bases (`A = m - A`) with `K ≥ 100000` have range `< 0.402995 K²`. -/
theorem symmetric_upper_bound (A : Finset ℕ) (h0 : 0 ∈ A) (hK : 100000 ≤ A.card) (N : ℕ)
    (hcov : ∀ j ≤ N, j ∈ A + A) (hadm : A.max' ⟨0, h0⟩ ≤ N)
    (hsym : ∀ a ∈ A, A.max' ⟨0, h0⟩ - a ∈ A) :
    (N:ℝ) < 402995/1000000 * (A.card:ℝ)^2 := by
  refine finite_upper_bound A h0 hK N hcov hadm ?_
  rw [discrepancy_eq_zero_of_symm A _ (fun a ha => A.le_max' a ha) hsym]
  norm_num


/-! ## Extremizers (conditional on the separate ordinary lower construction) -/

lemma exists_not_mem_add (A : Finset ℕ) : ∃ n, n ∉ A + A :=
  ⟨(A + A).sup id + 1, fun h => Nat.not_succ_le_self _ (Finset.le_sup (f := id) h)⟩

/-- The range of `A`: the greatest `N` with `[0, N] ⊆ A + A` (for `0 ∈ A`). -/
noncomputable def basisRange (A : Finset ℕ) : ℕ := by
  classical exact Nat.find (exists_not_mem_add A) - 1

lemma basisRange_spec {A : Finset ℕ} (h0 : 0 ∈ A) :
    (∀ j ≤ basisRange A, j ∈ A + A) ∧ basisRange A + 1 ∉ A + A := by
  classical
  have h00 : (0:ℕ) ∈ A + A := Finset.mem_add.2 ⟨0, h0, 0, h0, rfl⟩
  have hpos : 0 < Nat.find (exists_not_mem_add A) := by
    rcases Nat.eq_zero_or_pos (Nat.find (exists_not_mem_add A)) with h | h
    · exfalso; have := Nat.find_spec (exists_not_mem_add A); rw [h] at this; exact this h00
    · exact h
  have hr : basisRange A = Nat.find (exists_not_mem_add A) - 1 := by
    unfold basisRange; congr
  refine ⟨fun j hj => ?_, ?_⟩
  · have hj' : j < Nat.find (exists_not_mem_add A) := by omega
    have := Nat.find_min (exists_not_mem_add A) hj'
    simpa using this
  · rw [hr, Nat.sub_add_cancel hpos]; exact Nat.find_spec (exists_not_mem_add A)

lemma le_basisRange {B : Finset ℕ} (h0 : 0 ∈ B) {L : ℕ} (hL : ∀ j ≤ L, j ∈ B + B) : L ≤ basisRange B := by
  by_contra h
  exact (basisRange_spec h0).2 (hL _ (by omega))

/-- Extremal bases of size `K = #A`: nonnegative bases containing `0` maximizing the range. -/
def IsExtremal (A : Finset ℕ) : Prop :=
  0 ∈ A ∧ ∀ B : Finset ℕ, B.card = A.card → 0 ∈ B → basisRange B ≤ basisRange A

/-- Every extremizer is admissible: its maximum is at most its range. -/
lemma IsExtremal.admissible {A : Finset ℕ} (hA : IsExtremal A) :
    A.max' ⟨0, hA.1⟩ ≤ basisRange A := by
  classical
  obtain ⟨h0, hmax⟩ := hA
  set M := A.max' ⟨0, h0⟩
  set N := basisRange A
  by_contra hlt
  have hlt' : N < M := not_le.1 hlt
  have hMA : M ∈ A := A.max'_mem _
  have hN1 : N + 1 ∉ A := fun h => (basisRange_spec h0).2 (Finset.mem_add.2 ⟨0, h0, N+1, h, zero_add _⟩)
  set B := insert (N+1) (A.erase M)
  have hnotin : N + 1 ∉ A.erase M := fun h => hN1 (Finset.mem_of_mem_erase h)
  have hcard : B.card = A.card := by
    rw [Finset.card_insert_of_notMem hnotin, Finset.card_erase_of_mem hMA]
    have : 0 < A.card := Finset.card_pos.2 ⟨0, h0⟩
    omega
  have hB0 : 0 ∈ B := Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨by omega, h0⟩)
  have hcov : ∀ j ≤ N + 1, j ∈ B + B := by
    intro j hj
    rcases Nat.lt_or_ge j (N+1) with h | h
    · obtain ⟨x, hx, y, hy, hxy⟩ := Finset.mem_add.1 ((basisRange_spec h0).1 j (by omega))
      refine Finset.mem_add.2 ⟨x, Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨by omega, hx⟩),
        y, Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨by omega, hy⟩), hxy⟩
    · exact Finset.mem_add.2 ⟨0, hB0, N+1, Finset.mem_insert_self _ _, by omega⟩
  have := le_basisRange hB0 hcov
  have := hmax B hcard hB0
  omega

/-- **Consequence for extremizers.** Assume, as supplied by the separate ordinary lower
construction (an external hypothesis here), that some basis of size `K` containing `0` has
range at least `0.402995 K²`. Then every extremizer of size `K ≥ 100000` has discrepancy
`d > 10⁻⁶`; in particular it is not symmetric. -/
theorem extremizer_discrepancy (A : Finset ℕ) (hA : IsExtremal A) (hK : 100000 ≤ A.card)
    (hlow : ∃ B : Finset ℕ, B.card = A.card ∧ 0 ∈ B ∧
      402995/1000000 * (A.card:ℝ)^2 ≤ basisRange B) :
    1/10^6 < discrepancy A (A.max' ⟨0, hA.1⟩) := by
  by_contra hd
  obtain ⟨B, hB, hB0, hBr⟩ := hlow
  have h1 := finite_upper_bound A hA.1 hK (basisRange A) (basisRange_spec hA.1).1 hA.admissible (not_lt.1 hd)
  have h2 : (basisRange B : ℝ) ≤ basisRange A := by exact_mod_cast hA.2 B hB hB0
  linarith

theorem extremizer_not_symmetric (A : Finset ℕ) (hA : IsExtremal A) (hK : 100000 ≤ A.card)
    (hlow : ∃ B : Finset ℕ, B.card = A.card ∧ 0 ∈ B ∧
      402995/1000000 * (A.card:ℝ)^2 ≤ basisRange B) :
    ¬ ∀ a ∈ A, A.max' ⟨0, hA.1⟩ - a ∈ A := by
  intro hsym
  have := extremizer_discrepancy A hA hK hlow
  rw [discrepancy_eq_zero_of_symm A _ (fun a ha => A.le_max' a ha) hsym] at this
  norm_num at this

end KohonenExtremalSymmetry
