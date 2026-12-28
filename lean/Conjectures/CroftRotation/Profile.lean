import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# The profile function of the counterexample

The profile `f` is the infimum of two sequences of functions, with `r n = 16 ^ (-(n + 1))`. The
functions of the first sequence are equal to `r n ^ 2 - 1` up to `3 r n` and continue as a parabola.
Those of the second sequence are parabolas with minimum `-r n ^ 2 / 200` at `π - r n`. The main
result of this file is `key_inequality`.
-/

namespace CroftRotation

/-- The scales `16⁻¹, 16⁻², …`. -/
noncomputable def r (n : ℕ) : ℝ := (1 / 16) ^ (n + 1)

lemma r_pos (n : ℕ) : 0 < r n := by unfold r; positivity

lemma r_le (n : ℕ) : r n ≤ 1 / 16 := by
  unfold r
  calc ((1 : ℝ) / 16) ^ (n + 1) ≤ (1 / 16) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = 1 / 16 := by norm_num

lemma r_lt_step {m n : ℕ} (h : m < n) : r n ≤ r m / 16 := by
  unfold r
  calc ((1 : ℝ) / 16) ^ (n + 1) ≤ (1 / 16) ^ (m + 1 + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = _ := by ring

lemma r_trichotomy (m n : ℕ) : r m = r n ∨ r m ≤ r n / 16 ∨ 16 * r n ≤ r m := by
  rcases lt_trichotomy m n with h | h | h
  · right; right; linarith [r_lt_step h]
  · left; rw [h]
  · right; left; exact r_lt_step h

/-- The functions used near angle `0`, shifted by `1`: constant up to `3 x`, then a parabola. -/
noncomputable def pp (x t : ℝ) : ℝ := x ^ 2 + 2 * (max 0 (t - 3 * x)) ^ 2

/-- The parabolas used near angle `π`. -/
noncomputable def qq (y t : ℝ) : ℝ := -y ^ 2 / 200 + 20 * (t - y) ^ 2

lemma pp_nonneg (x t : ℝ) : 0 ≤ pp x t := by unfold pp; positivity

lemma pp_ge_sq {x t : ℝ} (ht : 0 ≤ t) : 2 / 19 * t ^ 2 ≤ pp x t := by
  unfold pp
  rcases le_total (t - 3 * x) 0 with h | h
  · rw [max_eq_left h]; nlinarith
  · rw [max_eq_right h]; nlinarith [sq_nonneg (19 * x - 6 * t)]

lemma pp_ge_shift {x t : ℝ} (h1 : x ≤ 1 / 16) (h2 : 3 / 16 ≤ t) :
    2 * (t - 3 / 16) ^ 2 ≤ pp x t := by
  unfold pp
  rw [max_eq_right (by linarith)]
  nlinarith [sq_nonneg x]

lemma pp_ge_one {x t : ℝ} (hx : x = 1 ∨ x ≤ 1 / 16 ∨ 16 ≤ x) (ht : 1 ≤ t) : 1 ≤ pp x t := by
  rcases hx with h | h | h
  · subst h; unfold pp; nlinarith [sq_nonneg (max 0 (t - 3 * 1))]
  · have := pp_ge_shift h (by linarith : 3 / 16 ≤ t); nlinarith
  · unfold pp; nlinarith [sq_nonneg (max 0 (t - 3 * x))]

/-- The scale-free form of the key inequality, at scale one. -/
lemma core_one {x y R θ c : ℝ} (hy0 : 0 < y)
    (hx : x = 1 ∨ x ≤ 1 / 16 ∨ 16 ≤ x) (hy : y = 1 ∨ y ≤ 1 / 16 ∨ 16 ≤ y)
    (hR : 0 ≤ R) (hθ : 0 ≤ θ) (h1 : R - 2 ≤ θ) (h2 : 2 - R ≤ θ)
    (hc : 1 / 2 ≤ c) (hc1 : c ≤ 1) :
    0 ≤ pp x θ - 1 + c * (qq y R + 1 / 200) ∧
      (R ≤ 1 / 2 ∨ 2 ≤ R → 1 / 1000 ≤ pp x θ - 1 + c * (qq y R + 1 / 200)) := by
  rcases le_total R 1 with hR1 | hR1
  · have hp := pp_ge_one hx (by linarith : 1 ≤ θ)
    have hq : 0 ≤ qq y R + 1 / 200 ∧ (R ≤ 1 / 2 → 1 / 500 ≤ qq y R + 1 / 200) := by
      unfold qq
      rcases hy with h | h | h
      · subst h; constructor
        · nlinarith [sq_nonneg (R - 1)]
        · intro h; nlinarith
      · constructor
        · nlinarith [sq_nonneg (R - y)]
        · intro _; nlinarith [sq_nonneg (R - y)]
      · have : (15 / 16 * y) ^ 2 ≤ (R - y) ^ 2 := by nlinarith
        constructor
        · nlinarith
        · intro _; nlinarith
    refine ⟨by nlinarith [mul_nonneg (by linarith : 0 ≤ c) hq.1], ?_⟩
    rintro (h | h)
    · have := hq.2 h
      nlinarith
    · linarith
  · have hp0 := pp_nonneg x θ
    rcases hy with h | h | h
    · subst h
      have e : qq 1 R + 1 / 200 = 20 * (R - 1) ^ 2 := by unfold qq; ring
      rw [e]
      have hc' : 10 * (R - 1) ^ 2 ≤ c * (20 * (R - 1) ^ 2) := by nlinarith [sq_nonneg (R - 1)]
      rcases le_total 2 R with h' | h'
      · have : 1 ≤ (R - 1) ^ 2 := by nlinarith
        exact ⟨by linarith, fun _ => by linarith⟩
      · have main : 0 ≤ pp x θ - 1 + 10 * (R - 1) ^ 2 := by
          rcases hx with h | h | h
          · subst h; unfold pp; nlinarith [sq_nonneg (max 0 (θ - 3 * 1)), sq_nonneg (R - 1)]
          · rcases le_total (3 / 16) (2 - R) with h3 | h3
            · have := pp_ge_shift h (by linarith : 3 / 16 ≤ θ)
              have : (2 - R - 3 / 16) ^ 2 ≤ (θ - 3 / 16) ^ 2 := by nlinarith
              nlinarith [sq_nonneg (12 * (R - 1) - 13 / 8)]
            · nlinarith
          · unfold pp; nlinarith [sq_nonneg (max 0 (θ - 3 * x)), sq_nonneg (R - 1)]
        refine ⟨by linarith, ?_⟩
        rintro (h5 | h5)
        · linarith
        · have : R = 2 := le_antisymm h' h5
          subst this; norm_num at hc' ⊢; linarith
    · have : 10 ≤ qq y R + 1 / 200 := by
        unfold qq
        have : (15 / 16 : ℝ) ^ 2 ≤ (R - y) ^ 2 := by nlinarith
        nlinarith
      have : 5 ≤ c * (qq y R + 1 / 200) := by nlinarith
      exact ⟨by linarith, fun _ => by linarith⟩
    · suffices 2 ≤ pp x θ - 1 + c * (qq y R + 1 / 200) from ⟨by linarith, fun _ => by linarith⟩
      rcases le_total R (3 / 4 * y) with h' | h'
      · have : 6 ≤ qq y R + 1 / 200 := by
          unfold qq
          have : (1 / 4 * y) ^ 2 ≤ (R - y) ^ 2 := by nlinarith
          nlinarith
        nlinarith
      · have h3 : 5 / 8 * y ≤ θ := by linarith
        have h4 := pp_ge_sq (x := x) hθ
        have h5 : (5 / 8 * y) ^ 2 ≤ θ ^ 2 := by nlinarith
        have h6 : -y ^ 2 / 200 ≤ qq y R := by unfold qq; nlinarith [sq_nonneg (R - y)]
        have h7 : -y ^ 2 / 200 ≤ c * (qq y R + 1 / 200) := by
          have : c * (-y ^ 2 / 200) ≤ c * (qq y R + 1 / 200) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          nlinarith [sq_nonneg y]
        nlinarith

lemma pp_scale {s : ℝ} (hs : 0 < s) (x t : ℝ) : pp (s * x) (s * t) = s ^ 2 * pp x t := by
  unfold pp
  have : max 0 (s * t - 3 * (s * x)) = s * max 0 (t - 3 * x) := by
    rw [mul_max_of_nonneg _ _ hs.le]; congr 1 <;> ring
  rw [this]; ring

lemma qq_scale (s y t : ℝ) : qq (s * y) (s * t) = s ^ 2 * qq y t := by unfold qq; ring

/-- The key inequality for one pair of functions, at scale `r n`. -/
lemma core (n m k : ℕ) {R θ c : ℝ} (hR : 0 ≤ R) (hθ : 0 ≤ θ) (h1 : R - 2 * r n ≤ θ)
    (h2 : 2 * r n - R ≤ θ) (hc : 1 / 2 ≤ c) (hc1 : c ≤ 1) :
    0 ≤ pp (r m) θ - r n ^ 2 + c * (qq (r k) R + r n ^ 2 / 200) ∧
      (R ≤ r n / 2 ∨ 2 * r n ≤ R →
        r n ^ 2 / 1000 ≤ pp (r m) θ - r n ^ 2 + c * (qq (r k) R + r n ^ 2 / 200)) := by
  have hs := r_pos n
  set s := r n with hsdef
  have e : ∀ z : ℝ, z = s * (z / s) := fun z => by field_simp
  have tri : ∀ j, r j / s = 1 ∨ r j / s ≤ 1 / 16 ∨ 16 ≤ r j / s := by
    intro j
    rcases r_trichotomy j n with h | h | h
    · left; rw [h]; exact div_self hs.ne'
    · right; left; rw [div_le_iff₀ hs]; linarith
    · right; right; rw [le_div_iff₀ hs]; exact h
  have key := core_one (div_pos (r_pos k) hs) (tri m) (tri k) (div_nonneg hR hs.le)
    (div_nonneg hθ hs.le)
    (by rw [le_div_iff₀ hs, sub_mul, div_mul_cancel₀ _ hs.ne']; exact h1)
    (by rw [le_div_iff₀ hs, sub_mul, div_mul_cancel₀ _ hs.ne']; exact h2) hc hc1
  rw [e (r m), e θ, pp_scale hs, e (r k), e R, qq_scale]
  rw [← e R]
  have hs2 : 0 < s ^ 2 := by positivity
  have e2 : s ^ 2 * pp (r m / s) (θ / s) - s ^ 2 + c * (s ^ 2 * qq (r k / s) (R / s) + s ^ 2 / 200)
    = s ^ 2 * (pp (r m / s) (θ / s) - 1 + c * (qq (r k / s) (R / s) + 1 / 200)) := by ring
  rw [e2]
  refine ⟨mul_nonneg hs2.le key.1, fun h => ?_⟩
  have := key.2 (by
    rcases h with h | h
    · left; rw [div_le_iff₀ hs]; linarith
    · right; rw [le_div_iff₀ hs]; exact h)
  nlinarith

/-- The minimum of the `n`-th functions of both sequences. -/
noncomputable def branch (n : ℕ) (t : ℝ) : ℝ := min (pp (r n) t - 1) (qq (r n) (Real.pi - t))

/-- The profile function. -/
noncomputable def f (t : ℝ) : ℝ := ⨅ n, branch n t

lemma neg_one_le_branch (n : ℕ) (t : ℝ) : -1 ≤ branch n t := by
  refine le_min (by linarith [pp_nonneg (r n) t]) ?_
  unfold qq
  nlinarith [sq_nonneg (Real.pi - t - r n), r_pos n, r_le n]

lemma bdd (t : ℝ) : BddBelow (Set.range fun n => branch n t) :=
  ⟨-1, by rintro _ ⟨n, rfl⟩; exact neg_one_le_branch n t⟩

lemma neg_one_le_f (t : ℝ) : -1 ≤ f t := le_ciInf fun n => neg_one_le_branch n t

lemma f_le_pp (n : ℕ) (t : ℝ) : f t ≤ pp (r n) t - 1 :=
  (ciInf_le (bdd t) n).trans (min_le_left _ _)

lemma f_le_qq (n : ℕ) (t : ℝ) : f t ≤ qq (r n) (Real.pi - t) :=
  (ciInf_le (bdd t) n).trans (min_le_right _ _)

lemma f_le {t : ℝ} (h1 : t ≤ Real.pi) : f t ≤ 40 := by
  refine (f_le_pp 0 t).trans ?_
  have h2 : max 0 (t - 3 * r 0) ≤ 4 := max_le (by norm_num) (by
    linarith [Real.pi_le_four, r_pos 0])
  have h3 : 0 ≤ max 0 (t - 3 * r 0) := le_max_left _ _
  unfold pp
  nlinarith [r_pos 0, r_le 0]

lemma pp_lip {x s t : ℝ} (hx : 0 < x) (hs' : s ≤ 4) (ht' : t ≤ 4) :
    pp x s ≤ pp x t + 200 * |s - t| := by
  unfold pp
  have h1 : |max 0 (s - 3 * x) - max 0 (t - 3 * x)| ≤ |s - t| := by
    have := abs_max_sub_max_le_abs (s - 3 * x) (t - 3 * x) 0
    rw [max_comm 0, max_comm 0]; convert this using 2; ring
  have a1 : max 0 (s - 3 * x) ≤ 4 := max_le (by norm_num) (by linarith)
  have a2 : max 0 (t - 3 * x) ≤ 4 := max_le (by norm_num) (by linarith)
  have b1 : 0 ≤ max 0 (s - 3 * x) := le_max_left _ _
  have b2 : 0 ≤ max 0 (t - 3 * x) := le_max_left _ _
  have h2 := (abs_le.1 h1).2
  have h3 := abs_nonneg (s - t)
  generalize max 0 (s - 3 * x) = a at *
  generalize max 0 (t - 3 * x) = b at *
  nlinarith [mul_le_mul_of_nonneg_right h2 (add_nonneg b1 b2),
    mul_le_mul_of_nonneg_left (add_le_add a1 a2) h3]

lemma qq_lip {x s t : ℝ} (hx : 0 < x) (hx' : x ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 4) (ht : 0 ≤ t)
    (ht' : t ≤ 4) : qq x s ≤ qq x t + 200 * |s - t| := by
  unfold qq
  have e : (s - x) ^ 2 - (t - x) ^ 2 = (s - t) * (s + t - 2 * x) := by ring
  have : (s - t) * (s + t - 2 * x) ≤ |s - t| * 8 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)
  linarith [abs_nonneg (s - t)]

lemma f_lip {s t : ℝ} (hs : 0 ≤ s) (hs' : s ≤ Real.pi) (ht : 0 ≤ t) (ht' : t ≤ Real.pi) :
    f s ≤ f t + 200 * |s - t| := by
  rw [← sub_le_iff_le_add]
  refine le_ciInf fun n => ?_
  have hpi := Real.pi_le_four
  rw [sub_le_iff_le_add]
  have h1 := pp_lip (r_pos n) (s := s) (t := t) (by linarith) (by linarith)
  have h2 := qq_lip (r_pos n) (by linarith [r_le n]) (by linarith : 0 ≤ Real.pi - s)
    (by linarith) (by linarith : 0 ≤ Real.pi - t) (by linarith)
  have e : |Real.pi - s - (Real.pi - t)| = |s - t| := by
    rw [abs_sub_comm]; congr 1; ring
  rw [e] at h2
  unfold branch
  rw [← min_add_add_right]
  exact le_min ((f_le_pp n s).trans (by linarith)) ((f_le_qq n s).trans h2)

lemma cos_facts (n : ℕ) :
    1 / 2 ≤ Real.cos (2 * r n) ∧ Real.cos (2 * r n) ≤ 1 - r n ^ 2 / 2 := by
  have h0 := r_pos n
  have h1 := r_le n
  constructor
  · nlinarith [Real.one_sub_sq_div_two_le_cos (x := 2 * r n)]
  · have h := Real.cos_le_one_sub_mul_cos_sq (x := 2 * r n) (by
      rw [abs_of_pos (by linarith)]; linarith [Real.pi_gt_d2])
    have hpi : 1 / 8 * (2 * r n) ^ 2 ≤ 2 / Real.pi ^ 2 * (2 * r n) ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [div_le_div_iff₀ (by norm_num) (by have := Real.pi_pos; positivity)]
      nlinarith [Real.pi_le_four, Real.pi_pos]
    nlinarith

/-- The key inequality for one pair of branches. -/
lemma key_branch (n m k : ℕ) {R θ : ℝ} (hR : 0 ≤ R) (hR' : R ≤ Real.pi) (hθ : 0 ≤ θ)
    (hθ' : θ ≤ Real.pi) (h1 : R - 2 * r n ≤ θ) (h2 : 2 * r n - R ≤ θ) (h3 : θ - 2 * r n ≤ R)
    (h4 : θ + R ≤ 2 * Real.pi - 2 * r n) :
    0 ≤ branch m θ + Real.cos (2 * r n) * (branch k (Real.pi - R) + r n ^ 2 / 200)
        - r n ^ 2 + 1 ∧
      (R ≤ r n / 2 ∨ 2 * r n ≤ R → r n ^ 2 / 1000 ≤
        branch m θ + Real.cos (2 * r n) * (branch k (Real.pi - R) + r n ^ 2 / 200)
          - r n ^ 2 + 1) := by
  obtain ⟨hc, hc'⟩ := cos_facts n
  set c := Real.cos (2 * r n)
  have h0 := r_pos n
  have h01 := r_le n
  have hs : r n ^ 2 ≤ 1 / 256 := by nlinarith
  have hpi := Real.pi_gt_d2
  have qlow : ∀ j t, -(1 / 51200) ≤ qq (r j) t := fun j t => by
    unfold qq
    nlinarith [sq_nonneg (t - r j), r_pos j, r_le j]
  have hs0 : 0 < r n ^ 2 := by positivity
  unfold branch
  rw [sub_sub_cancel]
  rcases min_choice (pp (r m) θ - 1) (qq (r m) (Real.pi - θ)) with e | e <;>
  rcases min_choice (pp (r k) (Real.pi - R) - 1) (qq (r k) R) with e' | e' <;> rw [e, e']
  · suffices 1 / 10 ≤ pp (r m) θ - 1 + c * (pp (r k) (Real.pi - R) - 1 + r n ^ 2 / 200)
        - r n ^ 2 + 1 from ⟨by linarith, fun _ => by linarith⟩
    have a1 := pp_nonneg (r m) θ
    have a2 := pp_nonneg (r k) (Real.pi - R)
    rcases le_total (3 / 2) θ with h | h
    · have := pp_ge_shift (r_le m) (by linarith : 3 / 16 ≤ θ)
      nlinarith
    · have := pp_ge_shift (r_le k) (by linarith : 3 / 16 ≤ Real.pi - R)
      have : 3 ≤ pp (r k) (Real.pi - R) := by nlinarith
      nlinarith
  · have := core n m k hR hθ h1 h2 hc (by linarith)
    exact ⟨by linarith [this.1], fun h => by linarith [this.2 h]⟩
  · have a2 := pp_nonneg (r k) (Real.pi - R)
    have := (core n k m (R := Real.pi - θ) (θ := Real.pi - R) (c := 1) (by linarith) (by linarith)
      (by linarith) (by linarith) (by norm_num) le_rfl).1
    have q := qlow m (Real.pi - θ)
    suffices r n ^ 2 / 1000 ≤ qq (r m) (Real.pi - θ) +
        c * (pp (r k) (Real.pi - R) - 1 + r n ^ 2 / 200) - r n ^ 2 + 1 from
      ⟨by linarith, fun _ => this⟩
    rcases le_total (pp (r k) (Real.pi - R)) (1 / 2) with h | h
    · have : r n ^ 2 / 2 * (2 / 5) ≤ (1 - c) * (1 - pp (r k) (Real.pi - R) - r n ^ 2 / 200) :=
        mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
      nlinarith
    · nlinarith
  · have q := qlow m (Real.pi - θ)
    have q' := qlow k R
    suffices 1 / 10 ≤ qq (r m) (Real.pi - θ) + c * (qq (r k) R + r n ^ 2 / 200)
        - r n ^ 2 + 1 from ⟨by linarith, fun _ => by linarith⟩
    have : -(1 / 51200) ≤ c * (qq (r k) R + r n ^ 2 / 200) := by nlinarith
    linarith

/-- The key inequality for the profile function. Here `θ` and `R` are the angles between the axis
of a copy and the two directions of a wedge of opening `2 * r n`. -/
theorem key_inequality (n : ℕ) {R θ : ℝ} (hR : 0 ≤ R) (hR' : R ≤ Real.pi) (hθ : 0 ≤ θ)
    (hθ' : θ ≤ Real.pi) (h1 : R - 2 * r n ≤ θ) (h2 : 2 * r n - R ≤ θ) (h3 : θ - 2 * r n ≤ R)
    (h4 : θ + R ≤ 2 * Real.pi - 2 * r n) :
    0 ≤ f θ + Real.cos (2 * r n) * (f (Real.pi - R) + r n ^ 2 / 200) - r n ^ 2 + 1 ∧
      (R ≤ r n / 2 ∨ 2 * r n ≤ R → r n ^ 2 / 1000 ≤
        f θ + Real.cos (2 * r n) * (f (Real.pi - R) + r n ^ 2 / 200) - r n ^ 2 + 1) := by
  have hc : 0 < Real.cos (2 * r n) := by linarith [(cos_facts n).1]
  have key := fun m k => key_branch n m k hR hR' hθ hθ' h1 h2 h3 h4
  set c := Real.cos (2 * r n)
  have pass : ∀ L : ℝ, (∀ m k, L ≤ branch m θ + c * (branch k (Real.pi - R) + r n ^ 2 / 200)
      - r n ^ 2 + 1) → L ≤ f θ + c * (f (Real.pi - R) + r n ^ 2 / 200) - r n ^ 2 + 1 := by
    intro L h
    have a : ∀ k, L - c * (branch k (Real.pi - R) + r n ^ 2 / 200) + r n ^ 2 - 1 ≤ f θ :=
      fun k => le_ciInf fun m => by linarith [h m k]
    have b : (L + r n ^ 2 - 1 - f θ) / c - r n ^ 2 / 200 ≤ f (Real.pi - R) :=
      le_ciInf fun k => by
        rw [sub_le_iff_le_add, div_le_iff₀ hc]
        linarith [a k]
    rw [sub_le_iff_le_add, div_le_iff₀ hc] at b
    linarith
  exact ⟨pass 0 fun m k => (key m k).1, fun h => pass _ fun m k => (key m k).2 h⟩

end CroftRotation
