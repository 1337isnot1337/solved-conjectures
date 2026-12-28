import Conjectures.KrooRateSmoothBodies.Homogeneous
import Conjectures.KrooRateSmoothBodies.Sharp
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# The rate of homogeneous approximation on smooth convex bodies

Let `K = -K` be a convex body in `ℝ ^ d` with nonempty interior and a boundary of class `C^{1,1}`.
Each Lipschitz function `f` on the boundary is approximated by sums `h + g` of homogeneous
polynomials of degrees `n` and `n + 1` with an error of at most `C / n * (‖f‖ + Lip f)`, where `C`
depends only on `K`. This answers Problem 2 of the survey of A. Kroó (2023), which asks for the rate
`O(1/n)` on bodies with a `C^2` boundary. On the Euclidean unit ball the function `|x 0|` shows that
the order `1/n` is optimal.
-/

open Set Filter Module MeasureTheory
open scoped NNReal

namespace KrooRateSmoothBodies

variable {d : ℕ}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

/-- Even functions and even degrees: the estimate (1) of the written proof. -/
lemma even_approximation {K : Set (𝔼 d)} {ν : (𝔼 d) → (𝔼 d) →L[ℝ] ℝ} {L ρ B : ℝ}
    (h : IsBody K ν L ρ B) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ (A l : ℝ), 0 ≤ A → 0 ≤ l →
      ∀ f : (𝔼 d) → ℝ, (∀ x ∈ frontier K, |f x| ≤ A) →
      (∀ x ∈ frontier K, ∀ y ∈ frontier K, |f x - f y| ≤ l * ‖x - y‖) →
      (∀ x ∈ frontier K, f (-x) = f x) → ∃ q ∈ homogeneousFunctions d (2 * n),
      ∀ x ∈ frontier K, |f x - q x| ≤ C * (A + l) / n := by
  set k := d + 2 with hk
  obtain ⟨C, hC, hop⟩ := operator_bound volume h (j := 2 * k) (by simp; lia) (even_two_mul k)
    (κ := 6 * k) (by positivity)
  refine ⟨C * (3 * k) + k, by positivity, fun n hn A l hA hl f hf hlip heven ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rcases lt_or_ge n k with hnk | hnk
  · refine ⟨0, Submodule.zero_mem _, fun x hx ↦ ?_⟩
    have h1 : (n : ℝ) ≤ k := by exact_mod_cast hnk.le
    rw [Pi.zero_apply, sub_zero, le_div_iff₀ hn0]
    calc _ ≤ A * k := by gcongr; exact hf x hx
      _ ≤ (C * (3 * k) + k) * (A + l) := by
        have : 0 ≤ C * (3 * k) * (A + l) + k * l := by positivity
        linarith
  · set m := (n - k) / (2 * k) with hm
    have hk0 : 0 < 2 * k := by lia
    have h1 : 2 * k * m ≤ n - k := Nat.mul_div_le _ _
    have h2 : n - k < 2 * k * m + 2 * k := by
      have := Nat.lt_mul_div_succ (n - k) hk0
      rw [mul_add, mul_one] at this
      exact this
    obtain ⟨e, he⟩ : ∃ e, n = k + 2 * k * m + e := ⟨n - k - 2 * k * m, by lia⟩
    have hdeg : 2 * (k + e) + 2 * m * (2 * k) = 2 * n := by rw [he]; ring
    have h3 : n ≤ 3 * k * (2 * m + 1) := by
      have : 3 * k * (2 * m + 1) = 2 * k * m + 3 * k + 4 * (k * m) := by ring
      lia
    have h3' : (n : ℝ) ≤ 3 * k * (2 * m + 1) := by exact_mod_cast h3
    obtain ⟨γ, hγ⟩ := hop (2 * (k + e)) m (even_two_mul _) (by lia) (by
      rw [hdeg]; push_cast; linarith)
    have hfc : ContinuousOn f (frontier K) := by
      refine (LipschitzOnWith.of_dist_le_mul (K := ⟨l, hl⟩) fun x hx y hy ↦ ?_).continuousOn
      rw [Real.dist_eq, dist_eq_norm]
      exact hlip x hx y hy
    refine ⟨γ • fun x ↦ ∫ z in shell K, f ((gauge K z)⁻¹ • z) *
        kernel K ν (4 * ρ) (2 * (k + e)) (2 * k) m x z,
      Submodule.smul_mem _ _ ?_, fun x hx ↦ ?_⟩
    · rw [← hdeg]
      exact integral_mem (fun z ↦ kernel_mem K ν (4 * ρ) _ _ m z) _
        fun x ↦ integrableOn_integrand volume h hfc _ _ _ m x
    · refine (hγ A l hl f hfc hf hlip heven x hx).trans ?_
      rw [div_le_div_iff₀ (by positivity) hn0]
      have h4 : 0 ≤ k * (A + l) * (2 * m + 1) := by positivity
      calc _ ≤ C * (A + l) * (3 * k * (2 * m + 1)) := by gcongr
        _ ≤ _ := by linarith

/-- Odd functions and odd degrees, by the formula `f x = ∑ x i * (x i * f x / ‖x‖ ^ 2)`. -/
lemma odd_approximation {K : Set (𝔼 d)} {ν : (𝔼 d) → (𝔼 d) →L[ℝ] ℝ} {L ρ B : ℝ}
    (h : IsBody K ν L ρ B) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ (A l : ℝ), 0 ≤ A → 0 ≤ l →
      ∀ f : (𝔼 d) → ℝ, (∀ x ∈ frontier K, |f x| ≤ A) →
      (∀ x ∈ frontier K, ∀ y ∈ frontier K, |f x - f y| ≤ l * ‖x - y‖) →
      (∀ x ∈ frontier K, f (-x) = -f x) → ∃ q ∈ homogeneousFunctions d (2 * n + 1),
      ∀ x ∈ frontier K, |f x - q x| ≤ C * (A + l) / n := by
  obtain ⟨C, hC, hev⟩ := even_approximation h
  have hρ := h.ρ_pos
  have hB := h.B_pos
  refine ⟨d * ρ * C * (B + B ^ 2), by positivity, fun n hn A l hA hl f hf hlip hodd ↦ ?_⟩
  have hinv : ∀ x ∈ frontier K, 0 < ‖x‖ ∧ ‖x‖⁻¹ ≤ B := by
    intro x hx
    have h1 := h.gauge_le x
    rw [h.mem_frontier.1 hx] at h1
    have h2 : 0 < ‖x‖ := pos_of_mul_pos_right (one_pos.trans_le h1) hB.le
    exact ⟨h2, by rwa [inv_le_iff_one_le_mul₀ h2]⟩
  have hcoord : ∀ x ∈ frontier K, ∀ i, |x i / ‖x‖ ^ 2| ≤ B := by
    intro x hx i
    obtain ⟨h1, h2⟩ := hinv x hx
    rw [abs_div, abs_of_pos (by positivity : 0 < ‖x‖ ^ 2)]
    calc _ ≤ ‖x‖ / ‖x‖ ^ 2 := by gcongr; exact PiLp.norm_apply_le x i
      _ = ‖x‖⁻¹ := by field_simp
      _ ≤ B := h2
  have hcoord2 : ∀ x ∈ frontier K, ∀ y ∈ frontier K, ∀ i,
      |x i / ‖x‖ ^ 2 - y i / ‖y‖ ^ 2| ≤ B ^ 2 * ‖x - y‖ := by
    intro x hx y hy i
    obtain ⟨h1, h2⟩ := hinv x hx
    obtain ⟨h3, h4⟩ := hinv y hy
    have h5 := dist_div_norm_sq_smul (norm_pos_iff.1 h1) (norm_pos_iff.1 h3) 1
    have h6 := PiLp.norm_apply_le ((1 / ‖x‖) ^ 2 • x - (1 / ‖y‖) ^ 2 • y) i
    rw [← dist_eq_norm, h5, dist_eq_norm, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply,
      Real.norm_eq_abs, smul_eq_mul, smul_eq_mul] at h6
    calc _ = |(1 / ‖x‖) ^ 2 * x i - (1 / ‖y‖) ^ 2 * y i| := by congr 1; ring
      _ ≤ _ := h6
      _ = ‖x‖⁻¹ * ‖y‖⁻¹ * ‖x - y‖ := by field_simp
      _ ≤ B * B * ‖x - y‖ := by gcongr
      _ = _ := by ring
  have hex : ∀ i : Fin d, ∃ q ∈ homogeneousFunctions d (2 * n),
      ∀ x ∈ frontier K, |x i / ‖x‖ ^ 2 * f x - q x| ≤ C * (A * B + (B * l + B ^ 2 * A)) / n := by
    intro i
    refine hev n hn (A * B) (B * l + B ^ 2 * A) (by positivity) (by positivity)
      (fun x ↦ x i / ‖x‖ ^ 2 * f x) ?_ ?_ ?_
    · intro x hx
      rw [abs_mul, mul_comm A]
      gcongr
      exacts [hcoord x hx i, hf x hx]
    · intro x hx y hy
      calc _ = |x i / ‖x‖ ^ 2 * (f x - f y) + (x i / ‖x‖ ^ 2 - y i / ‖y‖ ^ 2) * f y| := by
            congr 1; ring
        _ ≤ |x i / ‖x‖ ^ 2| * |f x - f y| + |x i / ‖x‖ ^ 2 - y i / ‖y‖ ^ 2| * |f y| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ B * (l * ‖x - y‖) + B ^ 2 * ‖x - y‖ * A := by
            gcongr
            exacts [hcoord x hx i, hlip x hx y hy, hcoord2 x hx y hy i, hf y hy]
        _ = _ := by ring
    · intro x hx
      change (-x) i / ‖-x‖ ^ 2 * f (-x) = _
      rw [hodd x hx, norm_neg, PiLp.neg_apply]; ring
  choose q hq hqb using hex
  refine ⟨fun x ↦ ∑ i, x i * q i x, ?_, fun x hx ↦ ?_⟩
  · choose p hp hpq using fun i ↦ mem_homogeneousFunctions.1 (hq i)
    refine mem_homogeneousFunctions.2 ⟨∑ i, MvPolynomial.X i * p i,
      MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ ?_, fun x ↦ ?_⟩
    · rw [add_comm]; exact (MvPolynomial.isHomogeneous_X ℝ i).mul (hp i)
    · simp [hpq]
  · have h0 := (hinv x hx).1
    have hsum : f x = ∑ i, x i * (x i / ‖x‖ ^ 2 * f x) := by
      have h1 : ∑ i, x i * (x i / ‖x‖ ^ 2 * f x) = (∑ i, x i ^ 2) / ‖x‖ ^ 2 * f x := by
        rw [Finset.sum_div, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h1, ← EuclideanSpace.real_norm_sq_eq, div_self (by positivity), one_mul]
    have hxρ : ‖x‖ ≤ ρ := by simpa [h.mem_frontier.1 hx] using h.norm_le x
    conv_lhs => rw [hsum]
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ i, |x i * (x i / ‖x‖ ^ 2 * f x) - x i * q i x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, ρ * (C * (A * B + (B * l + B ^ 2 * A)) / n) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← mul_sub, abs_mul]
          gcongr
          exacts [(PiLp.norm_apply_le x i).trans hxρ, hqb i x hx]
      _ = d * ρ * C * (A * B + (B * l + B ^ 2 * A)) / n := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ d * ρ * C * ((B + B ^ 2) * (A + l)) / n := by
          gcongr
          nlinarith [mul_nonneg (sq_nonneg B) hl]
      _ = _ := by ring

/-- **Theorem.** Let `K = -K` be a convex body in `ℝ ^ d` with nonempty interior and a boundary of
class `C^{1,1}`. There is a constant `C`, which depends only on `K`, such that for every function
`f` with `|f| ≤ A` on the boundary and Lipschitz there with constant `l`, and for every `n ≥ 1`,
there are homogeneous polynomials `h` and `g` of degrees `n` and `n + 1` with
`|f - h - g| ≤ C / n * (A + l)` on the boundary. -/
theorem homogeneous_approximation_rate {K : Set (EuclideanSpace ℝ (Fin d))} (hc : Convex ℝ K)
    (hcomp : IsCompact K) (hint : (interior K).Nonempty) (hsymm : -K = K)
    (hK : HasC11Boundary K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ) (A : ℝ) (l : ℝ≥0),
      (∀ x ∈ frontier K, |f x| ≤ A) → LipschitzOnWith l f (frontier K) → ∀ n : ℕ, 1 ≤ n →
      ∃ h g : MvPolynomial (Fin d) ℝ, h.IsHomogeneous n ∧ g.IsHomogeneous (n + 1) ∧
        ∀ x ∈ frontier K, |f x - (MvPolynomial.eval (fun i ↦ x i) h +
          MvPolynomial.eval (fun i ↦ x i) g)| ≤ C / n * (A + l) := by
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior K := by
    obtain ⟨x, hx⟩ := hint
    have hx' : -x ∈ interior K := by
      have h1 := (Homeomorph.neg (EuclideanSpace ℝ (Fin d))).preimage_interior K
      have h2 : (Homeomorph.neg (EuclideanSpace ℝ (Fin d))) ⁻¹' K = K := hsymm
      rw [h2] at h1
      rw [← h1] at hx
      exact hx
    have := hc.interior hx hx' (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    simpa using this
  obtain ⟨ν, L, ρ, B, h⟩ := exists_isBody hc hcomp hsymm h0 hK
  obtain ⟨C₀, hC₀, hev⟩ := even_approximation h
  obtain ⟨C₁, hC₁, hod⟩ := odd_approximation h
  refine ⟨3 * (C₀ + C₁) + 1, by positivity, fun f A l hf hlip n hn ↦ ?_⟩
  rcases (frontier K).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
  · exact ⟨0, 0, MvPolynomial.isHomogeneous_zero _ _ _, MvPolynomial.isHomogeneous_zero _ _ _,
      by simp [hemp]⟩
  have hA : 0 ≤ A := (abs_nonneg _).trans (hf x₀ hx₀)
  have hl : (0 : ℝ) ≤ l := l.2
  have hlip' : ∀ x ∈ frontier K, ∀ y ∈ frontier K, |f x - f y| ≤ l * ‖x - y‖ := fun x hx y hy ↦ by
    simpa [Real.dist_eq, dist_eq_norm] using hlip.dist_le_mul x hx y hy
  have hneg : ∀ x ∈ frontier K, -x ∈ frontier K := fun x hx ↦ by
    rw [h.mem_frontier] at hx ⊢; rwa [h.gauge_neg']
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  -- the even and the odd part
  have habs2 : ∀ a b c : ℝ, |a| ≤ c → |b| ≤ c → |(a + b) / 2| ≤ c := fun a b c ha hb ↦ by
    rw [abs_le] at *; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have hlipneg : ∀ x ∈ frontier K, ∀ y ∈ frontier K, |f (-x) - f (-y)| ≤ l * ‖x - y‖ := by
    intro x hx y hy
    refine (hlip' _ (hneg x hx) _ (hneg y hy)).trans_eq ?_
    rw [neg_sub_neg, norm_sub_rev]
  have even_part := fun (m : ℕ) (hm : 1 ≤ m) ↦ hev m hm A l hA hl (fun x ↦ (f x + f (-x)) / 2)
    (fun x hx ↦ habs2 _ _ _ (hf x hx) (hf _ (hneg x hx)))
    (fun x hx y hy ↦ by
      have := habs2 _ _ _ (hlip' x hx y hy) (hlipneg x hx y hy)
      rwa [show (f x + f (-x)) / 2 - (f y + f (-y)) / 2 = (f x - f y + (f (-x) - f (-y))) / 2 by
        ring])
    (fun x _ ↦ by simp only [neg_neg]; ring)
  have odd_part := fun (m : ℕ) (hm : 1 ≤ m) ↦ hod m hm A l hA hl (fun x ↦ (f x - f (-x)) / 2)
    (fun x hx ↦ by
      rw [sub_eq_add_neg]
      exact habs2 _ _ _ (hf x hx) (by rw [abs_neg]; exact hf _ (hneg x hx)))
    (fun x hx y hy ↦ by
      have := habs2 _ _ _ (hlip' x hx y hy) (by rw [abs_neg]; exact hlipneg x hx y hy)
      rwa [show (f x - f (-x)) / 2 - (f y - f (-y)) / 2 = (f x - f y + -(f (-x) - f (-y))) / 2 by
        ring])
    (fun x _ ↦ by simp only [neg_neg]; ring)
  -- combine approximations of the two parts
  have combine : ∀ (m m' : ℕ), 1 ≤ m → 1 ≤ m' → n ≤ 3 * m → n ≤ 3 * m' →
      ∀ p q : (𝔼 d) → ℝ, (∀ x ∈ frontier K, |(f x + f (-x)) / 2 - p x| ≤ C₀ * (A + l) / m) →
      (∀ x ∈ frontier K, |(f x - f (-x)) / 2 - q x| ≤ C₁ * (A + l) / m') →
      ∀ x ∈ frontier K, |f x - (p x + q x)| ≤ (3 * (C₀ + C₁) + 1) / n * (A + l) := by
    intro m m' hm hm' hnm hnm' p q hp hq x hx
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have hm0' : (0 : ℝ) < m' := by exact_mod_cast hm'
    have a1 : (n : ℝ) ≤ 3 * m := by exact_mod_cast hnm
    have a2 : (n : ℝ) ≤ 3 * m' := by exact_mod_cast hnm'
    have hAl : 0 ≤ A + l := by positivity
    have b1 : C₀ * (A + l) / m ≤ 3 * C₀ * (A + l) / n := by
      rw [div_le_div_iff₀ hm0 hn0]
      calc _ ≤ C₀ * (A + l) * (3 * m) := by gcongr
        _ = _ := by ring
    have b2 : C₁ * (A + l) / m' ≤ 3 * C₁ * (A + l) / n := by
      rw [div_le_div_iff₀ hm0' hn0]
      calc _ ≤ C₁ * (A + l) * (3 * m') := by gcongr
        _ = _ := by ring
    calc _ = |((f x + f (-x)) / 2 - p x) + ((f x - f (-x)) / 2 - q x)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ 3 * C₀ * (A + l) / n + 3 * C₁ * (A + l) / n :=
        add_le_add ((hp x hx).trans b1) ((hq x hx).trans b2)
      _ ≤ 3 * C₀ * (A + l) / n + 3 * C₁ * (A + l) / n + (A + l) / n :=
        le_add_of_nonneg_right (by positivity)
      _ = _ := by ring
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · obtain ⟨p, hp, hpb⟩ := even_part m (by lia)
    obtain ⟨q, hq, hqb⟩ := odd_part m (by lia)
    obtain ⟨p', hp', hpe⟩ := mem_homogeneousFunctions.1 hp
    obtain ⟨q', hq', hqe⟩ := mem_homogeneousFunctions.1 hq
    refine ⟨p', q', hp', hq', fun x hx ↦ ?_⟩
    rw [← hpe, ← hqe]
    exact combine m m (by lia) (by lia) (by lia) (by lia) p q hpb hqb x hx
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · refine ⟨0, 0, MvPolynomial.isHomogeneous_zero _ _ _, MvPolynomial.isHomogeneous_zero _ _ _,
        fun x hx ↦ ?_⟩
      have := hf x hx
      have h2 : 0 ≤ 3 * (C₀ + C₁) * (A + l) := by positivity
      simp only [map_zero, add_zero, sub_zero, mul_zero, zero_add, Nat.cast_one, div_one]
      linarith
    obtain ⟨p, hp, hpb⟩ := even_part (m + 1) (by lia)
    obtain ⟨q, hq, hqb⟩ := odd_part m hm
    obtain ⟨p', hp', hpe⟩ := mem_homogeneousFunctions.1 hp
    obtain ⟨q', hq', hqe⟩ := mem_homogeneousFunctions.1 hq
    refine ⟨q', p', hq', hp', fun x hx ↦ ?_⟩
    rw [← hpe, ← hqe, add_comm (q x)]
    exact combine (m + 1) m (by lia) (by lia) (by lia) (by lia) p q hpb hqb x hx

/-- The supremum of `|f|` on `S`. -/
noncomputable def supNorm (S : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ℝ := ⨆ x : S, |f x|

/-- The smallest Lipschitz constant of `f` on `S`, for a function that is Lipschitz on `S`. -/
noncomputable def lipConst (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sInf {l : ℝ | 0 ≤ l ∧ ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ l * ‖x - y‖}

lemma abs_le_supNorm {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsCompact S)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f S) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ S) : |f x| ≤ supNorm S f := by
  have h := hS.bddAbove_image hf.abs
  rw [image_eq_range] at h
  exact le_ciSup h ⟨x, hx⟩

lemma supNorm_le {S : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ x ∈ S, |f x| ≤ c) : supNorm S f ≤ c :=
  Real.iSup_le (fun x ↦ h x x.2) hc

lemma supNorm_nonneg (S : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ supNorm S f := Real.iSup_nonneg fun _ ↦ abs_nonneg _

lemma lipConst_nonneg (S : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ lipConst S f := Real.sInf_nonneg fun _ h ↦ h.1

/-- The infimum in the definition of `lipConst` is attained. -/
lemma lipschitzOnWith_lipConst {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∃ l : ℝ≥0, LipschitzOnWith l f S) :
    LipschitzOnWith ⟨lipConst S f, lipConst_nonneg S f⟩ f S := by
  obtain ⟨l₀, hl₀⟩ := hf
  have hne : {l : ℝ | 0 ≤ l ∧ ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ l * ‖x - y‖}.Nonempty :=
    ⟨l₀, l₀.2, fun x hx y hy ↦ by
      simpa [Real.dist_eq, dist_eq_norm] using hl₀.dist_le_mul x hx y hy⟩
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  change _ ≤ lipConst S f * ‖x - y‖
  rcases (norm_nonneg (x - y)).eq_or_lt with h0 | h0
  · obtain ⟨l, -, hl⟩ := hne
    simpa [← h0] using hl x hx y hy
  · rw [← div_le_iff₀ h0]
    exact le_csInf hne fun l hl ↦ (div_le_iff₀ h0).2 (hl.2 x hx y hy)

/-- The theorem in the notation of the written proof: the norm of `f` is the supremum of `|f|` on
the boundary, and `lipConst` is the smallest Lipschitz constant of `f` there. -/
theorem homogeneous_approximation_rate_supNorm {K : Set (EuclideanSpace ℝ (Fin d))}
    (hc : Convex ℝ K) (hcomp : IsCompact K) (hint : (interior K).Nonempty) (hsymm : -K = K)
    (hK : HasC11Boundary K) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
      (∃ l : ℝ≥0, LipschitzOnWith l f (frontier K)) → ∀ n : ℕ, 1 ≤ n →
      ∃ h g : MvPolynomial (Fin d) ℝ, h.IsHomogeneous n ∧ g.IsHomogeneous (n + 1) ∧
        supNorm (frontier K) (fun x ↦ f x - MvPolynomial.eval (fun i ↦ x i) h -
          MvPolynomial.eval (fun i ↦ x i) g) ≤
        C / n * (supNorm (frontier K) f + lipConst (frontier K) f) := by
  obtain ⟨C, hC, h⟩ := homogeneous_approximation_rate hc hcomp hint hsymm hK
  have hfr : IsCompact (frontier K) :=
    hcomp.of_isClosed_subset isClosed_frontier hcomp.isClosed.frontier_subset
  refine ⟨C, hC, fun f hf n hn ↦ ?_⟩
  have hlip := lipschitzOnWith_lipConst hf
  obtain ⟨p, q, hp, hq, hpq⟩ := h f (supNorm (frontier K) f) _
    (fun x hx ↦ abs_le_supNorm hfr hlip.continuousOn hx) hlip n hn
  have h1 := supNorm_nonneg (frontier K) f
  have h2 := lipConst_nonneg (frontier K) f
  refine ⟨p, q, hp, hq, supNorm_le (by positivity) fun x hx ↦ ?_⟩
  rw [sub_sub]
  exact hpq x hx

/-- **Kroó's Problem 2.** On a convex body `K = -K` with a `C^2` boundary every Lipschitz function
on the boundary is approximated by sums of homogeneous polynomials of degrees `n` and `n + 1` with
an error `O(1/n)` in the supremum norm. -/
theorem kroo_problem_two {K : Set (EuclideanSpace ℝ (Fin d))} (hc : Convex ℝ K)
    (hcomp : IsCompact K) (hint : (interior K).Nonempty) (hsymm : -K = K) (hK : HasC2Boundary K)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∃ l : ℝ≥0, LipschitzOnWith l f (frontier K)) :
    ∃ h g : ℕ → MvPolynomial (Fin d) ℝ, (∀ n, (h n).IsHomogeneous n) ∧
      (∀ n, (g n).IsHomogeneous (n + 1)) ∧
      (fun n : ℕ ↦ supNorm (frontier K) (fun x ↦ f x - MvPolynomial.eval (fun i ↦ x i) (h n) -
        MvPolynomial.eval (fun i ↦ x i) (g n))) =O[atTop] fun n : ℕ ↦ 1 / (n : ℝ) := by
  obtain ⟨C, hC, h⟩ :=
    homogeneous_approximation_rate_supNorm hc hcomp hint hsymm hK.hasC11Boundary
  have h' : ∀ n : ℕ, ∃ p q : MvPolynomial (Fin d) ℝ, p.IsHomogeneous n ∧ q.IsHomogeneous (n + 1) ∧
      (1 ≤ n → supNorm (frontier K) (fun x ↦ f x - MvPolynomial.eval (fun i ↦ x i) p -
          MvPolynomial.eval (fun i ↦ x i) q) ≤
        C / n * (supNorm (frontier K) f + lipConst (frontier K) f)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, 0, MvPolynomial.isHomogeneous_zero _ _ _, MvPolynomial.isHomogeneous_zero _ _ _,
        fun h ↦ absurd h (by lia)⟩
    · obtain ⟨p, q, hp, hq, hpq⟩ := h f hf n hn
      exact ⟨p, q, hp, hq, fun _ ↦ hpq⟩
  choose p q hp hq hpq using h'
  refine ⟨p, q, hp, hq, Asymptotics.IsBigO.of_bound
    (C * (supNorm (frontier K) f + lipConst (frontier K) f)) ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_of_nonneg (supNorm_nonneg _ _), Real.norm_of_nonneg (by positivity)]
  exact (hpq n hn).trans_eq (by ring)

/-- The Euclidean unit ball has a `C^2` boundary. -/
lemma hasC2Boundary_closedBall :
    HasC2Boundary (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  intro y hy
  rw [frontier_closedBall _ one_ne_zero, mem_sphere_zero_iff_norm] at hy
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 - 1)
      (2 • innerSL ℝ y) y := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.sub_const 1
  refine ⟨fun x ↦ ‖x‖ ^ 2 - 1, ((contDiff_norm_sq ℝ).sub contDiff_const).contDiffAt, ?_,
    Eventually.of_forall fun x ↦ ?_⟩
  · rw [h1.fderiv]
    intro h2
    have h3 := congrArg (fun l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ l y) h2
    simp [hy] at h3
  · rw [mem_closedBall_zero_iff, sub_nonpos, sq_le_one_iff₀ (norm_nonneg _)]

/-- **The order `1/n` is optimal.** In each dimension `d + 2 ≥ 2` the Euclidean unit ball satisfies
the hypotheses of the theorem and `|x 0|` is Lipschitz with constant `1`, but for every `n ≥ 1` its
distance from all sums of homogeneous polynomials of degrees `n` and `n + 1` on the unit sphere is
at least `1 / (48 n)`. -/
theorem rate_optimal (d : ℕ) :
    let K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 2))) 1
    let f : EuclideanSpace ℝ (Fin (d + 2)) → ℝ := fun x ↦ |x 0|
    (Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty ∧ -K = K ∧ HasC2Boundary K) ∧
      LipschitzOnWith 1 f (frontier K) ∧
      ∀ n : ℕ, 1 ≤ n → ∀ h g : MvPolynomial (Fin (d + 2)) ℝ, h.IsHomogeneous n →
        g.IsHomogeneous (n + 1) → 1 / (48 * n) ≤ supNorm (frontier K)
          (fun x ↦ f x - MvPolynomial.eval (fun i ↦ x i) h -
            MvPolynomial.eval (fun i ↦ x i) g) := by
  intro K f
  have hcomp : IsCompact K := isCompact_closedBall _ _
  have hlip : LipschitzOnWith 1 f (frontier K) := by
    refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans (PiLp.norm_apply_le (x - y) 0)
  refine ⟨⟨convex_closedBall _ _, hcomp, ⟨0, ?_⟩, ?_, hasC2Boundary_closedBall⟩, hlip,
    fun n hn h g hh hg ↦ sphere_lower_bound d hn hh hg fun x hx ↦ ?_⟩
  · exact Metric.ball_subset_interior_closedBall (Metric.mem_ball_self one_pos)
  · ext x; simp [K]
  · have hfr : IsCompact (frontier K) :=
      hcomp.of_isClosed_subset isClosed_frontier hcomp.isClosed.frontier_subset
    have hev : ∀ p : MvPolynomial (Fin (d + 2)) ℝ, Continuous
        fun x : EuclideanSpace ℝ (Fin (d + 2)) ↦ MvPolynomial.eval (fun i ↦ x i) p := fun p ↦
      (MvPolynomial.continuous_eval p).comp (by fun_prop)
    have hx' : x ∈ frontier K := by
      rw [frontier_closedBall _ one_ne_zero, mem_sphere_zero_iff_norm]; exact hx
    have := abs_le_supNorm hfr
      ((hlip.continuousOn.sub (hev h).continuousOn).sub (hev g).continuousOn) hx'
    rwa [Pi.sub_apply, Pi.sub_apply, sub_sub] at this

open Topology Metric in
/-- Test of the definition: a square has corners, so its boundary is not of class `C^{1,1}`. -/
theorem not_hasC11Boundary_square :
    ¬ HasC11Boundary {x : EuclideanSpace ℝ (Fin 2) | ∀ i, |x i| ≤ 1} := by
  set K := {x : EuclideanSpace ℝ (Fin 2) | ∀ i, |x i| ≤ 1} with hKdef
  intro hK
  have hKi : K = ⋂ i, {x : EuclideanSpace ℝ (Fin 2) | |x i| ≤ 1} := by ext x; simp [hKdef]
  have hcl : IsClosed K := by
    rw [hKi]
    exact isClosed_iInter fun i ↦ isClosed_le (by fun_prop) continuous_const
  have hc : Convex ℝ K := by
    intro x hx y hy a b ha hb hab i
    have h1 := abs_le.1 (hx i)
    have h2 := abs_le.1 (hy i)
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, abs_le]
    constructor <;> nlinarith
  have hcomp : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded hcl
      ((isBounded_closedBall (x := 0) (r := 2)).subset fun x hx ↦ ?_)
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num),
      Fin.sum_univ_two]
    have h1 := (sq_le_one_iff_abs_le_one _).2 (hx 0)
    have h2 := (sq_le_one_iff_abs_le_one _).2 (hx 1)
    simp only [Real.norm_eq_abs, sq_abs]
    linarith
  have hsymm : -K = K := by ext x; simp [hKdef]
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior K := by
    refine mem_interior_iff_mem_nhds.2 (mem_of_superset (ball_mem_nhds 0 one_pos) fun x hx i ↦ ?_)
    exact (PiLp.norm_apply_le x i).trans (mem_ball_zero_iff.1 hx).le
  obtain ⟨ν, L, hL, hν⟩ := exists_isNormal hc hcomp hsymm h0 hK
  -- points with a coordinate equal to one are on the boundary
  have hfr : ∀ x ∈ K, ∀ i, x i = 1 → x ∈ frontier K := by
    intro x hx i hi
    refine ⟨subset_closure hx, fun hint ↦ ?_⟩
    have ht : Tendsto (fun t : ℝ ↦ x + t • x) (𝓝[>] 0) (𝓝 x) := by
      have : Tendsto (fun t : ℝ ↦ x + t • x) (𝓝 0) (𝓝 (x + (0 : ℝ) • x)) :=
        (by fun_prop : Continuous fun t : ℝ ↦ x + t • x).tendsto 0
      rw [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨t, h1, h2⟩ := ((ht.eventually (mem_interior_iff_mem_nhds.1 hint)).and
      self_mem_nhdsWithin).exists
    have h3 := (abs_le.1 (h1 i)).2
    have h4 : (0 : ℝ) < t := h2
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hi] at h3
    linarith
  set e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i 1 with he
  set y : EuclideanSpace ℝ (Fin 2) := e 0 + e 1 with hy
  have hyi : ∀ i, y i = 1 := by intro i; fin_cases i <;> simp [hy, he]
  have hyK : y ∈ frontier K := hfr y (fun i ↦ by simp [hyi i]) 0 (hyi 0)
  have hle : ∀ i, ν y (e i) ≤ 0 := by
    intro i
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set t : ℝ := min 1 (ε / (L + 1)) with ht
    have ht0 : 0 < t := by positivity
    have hx : y - t • e i ∈ frontier K := by
      obtain ⟨j, hj⟩ : ∃ j, j ≠ i := exists_ne i
      refine hfr _ (fun k ↦ ?_) j (by simp [hyi, he, hj])
      have h1 : (y - t • e i) k = 1 - t * (if k = i then 1 else 0) := by
        simp [hyi, he]
      rw [h1, abs_le]
      have : t ≤ 1 := min_le_left _ _
      split_ifs <;> constructor <;> linarith
    have h1 := hν.quad y hyK _ hx
    have h2 : ‖y - t • e i - y‖ = t := by
      rw [sub_sub_cancel_left, norm_neg, norm_smul]; simp [he, abs_of_pos ht0]
    rw [h2, map_sub, map_smul, smul_eq_mul, hν.one y hyK] at h1
    have h3 : t * ν y (e i) ≤ t * (L * t) := by nlinarith
    have h4 := le_of_mul_le_mul_left h3 ht0
    have h5 : t * (L + 1) ≤ ε := (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
    nlinarith
  have h1 := hν.one y hyK
  rw [show ν y y = ν y (e 0) + ν y (e 1) by rw [← map_add]] at h1
  linarith [hle 0, hle 1]

end KrooRateSmoothBodies
