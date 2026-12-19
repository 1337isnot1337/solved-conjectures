import Conjectures.RuzsaUniformDensityMoments
import Conjectures.RuzsaUniformDensityCount

/-! One polynomial coefficient simultaneously controls density and uniformity. -/

noncomputable section
namespace Conjectures.Ruzsa
open Finset Filter
open scoped BigOperators Topology

variable {s n : ℕ}

def cubeMoment (S : Finset (Vertex s)) (α : ℝ) (A : Finset (Cyclic n)) : ℝ :=
  𝔼 x : Cube s (Cyclic n), ∏ ω ∈ S, (ind A (vertex x ω) - α)

/-- The normalized real Gowers cube average, i.e. the 2^s-th power of the norm. -/
def cubeAverage (s : ℕ) (α : ℝ) (A : Finset (Cyclic n)) : ℝ :=
  cubeMoment (s := s) univ α A

theorem meanSquare (hs : 0 < s) (center : ∀ n, Cyclic n → UnitAddCircle)
    {α : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1) (S : Finset (Vertex s)) (hS : S.Nonempty) :
    Tendsto (fun n => 𝔼 b : Cyclic n, (cubeMoment S α (sample s α (center n) b))^2)
      atTop (𝓝 0) := by
  apply (centeredMoments hs center ha ha' (univ ×ˢ S) (univ_nonempty.product hS)).congr
  intro n
  rw [← univ_product_univ, expect_product, expect_comm]
  refine expect_congr rfl fun b _ => ?_
  rw [← univ_product_univ, expect_product, pow_two, cubeMoment, expect_mul]
  refine expect_congr rfl fun x _ => ?_
  rw [mul_expect]
  refine expect_congr rfl fun y _ => ?_
  have eq (z : Cyclic n) : inside α (ZMod.toAddCircle (b*z^s) - center n z) =
      ind (sample s α (center n) b) z := by simp [sample, inside, ind]
  simp only [prod_product, Fintype.prod_bool, verticals, pairVertex, ite_true,
    Bool.false_eq_true, ite_false, eq]

def density (A : Finset (Cyclic n)) : ℝ := (A.card : ℝ) / (n+1 : ℕ)

theorem ind_mean (A : Finset (Cyclic n)) : (𝔼 x, ind A x) = density A := by
  rw [Fintype.expect_eq_sum_div_card, ZMod.card]
  simp [ind, density]

theorem singletonMoment (α : ℝ) (A : Finset (Cyclic n)) :
    cubeMoment (s := s) {fun _ => false} α A = density A - α := by
  unfold cubeMoment
  rw [← univ_product_univ, expect_product]
  simp only [prod_singleton, vertex, Bool.false_eq_true, ite_false, sum_const_zero,
    add_zero, expect_const univ_nonempty, expect_sub_distrib, ind_mean]

private theorem tendsto_zero_sq {f : ℕ → ℝ} (h : Tendsto (fun n => f n ^ 2) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  simpa [Real.sqrt_sq_eq_abs, Function.comp_def] using h.sqrt

/-- No hypothesis on the centers. They may vary arbitrarily with n. -/
theorem sampleUniform (hs : 0 < s) (center : ∀ n, Cyclic n → UnitAddCircle)
    {α : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1) :
    ∃ b : ∀ n, Cyclic n,
      Tendsto (fun n => density (sample s α (center n) (b n))) atTop (𝓝 α) ∧
      Tendsto (fun n => cubeAverage s α (sample s α (center n) (b n))) atTop (𝓝 0) := by
  let A (n : ℕ) := sample s α (center n)
  let loss (n : ℕ) (b : Cyclic n) := (density (A n b) - α)^2 + (cubeAverage s α (A n b))^2
  have hl : Tendsto (fun n => 𝔼 b, loss n b) atTop (𝓝 0) := by
    have he := (meanSquare hs center ha ha' {fun _ => false} (singleton_nonempty _)).add
      (meanSquare hs center ha ha' univ univ_nonempty)
    simpa only [singletonMoment, add_zero, loss, A, cubeAverage, expect_add_distrib] using he
  choose b _ hb using fun n => exists_le_of_expect_le (s := univ) univ_nonempty
    (le_refl (𝔼 b : Cyclic n, loss n b))
  refine ⟨b, ?_, ?_⟩
  · rw [← tendsto_sub_nhds_zero_iff]
    apply tendsto_zero_sq
    exact squeeze_zero (fun _ => sq_nonneg _) (fun n =>
      (le_add_of_nonneg_right (sq_nonneg _)).trans (hb n)) hl
  · apply tendsto_zero_sq
    exact squeeze_zero (fun _ => sq_nonneg _) (fun n =>
      (le_add_of_nonneg_left (sq_nonneg _)).trans (hb n)) hl

end Conjectures.Ruzsa
