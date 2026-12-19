import Conjectures.RuzsaUniformDensitySample

/-! Exact rounding and stability of the two normalized counts. -/

noncomputable section
namespace Conjectures.Ruzsa
open Finset Filter
open scoped BigOperators Topology

variable {n : ℕ} {I : Type*}

theorem productChange (S : Finset I) (f g : I → ℝ) (hf : ∀ i, |f i| ≤ 1)
    (hg : ∀ i, |g i| ≤ 1) :
    |(∏ i ∈ S, f i) - ∏ i ∈ S, g i| ≤ ∑ i ∈ S, |f i - g i| := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi, prod_insert hi, sum_insert hi]
    let a := ∏ j ∈ S, f j
    let b := ∏ j ∈ S, g j
    have ha : |a| ≤ 1 := by
      unfold a
      rw [abs_prod]
      exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ => hf j)
    rw [show f i * a - g i * b = (f i - g i)*a + g i*(a-b) by ring]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) ha)
      ((mul_le_of_le_one_left (abs_nonneg _) (hg i)).trans ih)

private theorem ind_change {A B : Finset (Cyclic n)} (h : A ⊆ B) :
    (𝔼 x, |ind B x - ind A x|) = density B - density A := by
  rw [← ind_mean, ← ind_mean, ← expect_sub_distrib]
  refine expect_congr rfl fun x _ => abs_of_nonneg (sub_nonneg.mpr ?_)
  unfold ind
  split_ifs <;> norm_num
  grind

theorem shapeChange [Fintype I] {α : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1)
    {A B : Finset (Cyclic n)} (h : A ⊆ B ∨ B ⊆ A) (z : I → Cyclic n) :
    |(𝔼 x, ∏ i, (ind B (x + z i) - α)) - 𝔼 x, ∏ i, (ind A (x + z i) - α)| ≤
      Fintype.card I * |density B - density A| := by
  have hi (C : Finset (Cyclic n)) (x : Cyclic n) : |ind C x - α| ≤ 1 := by
    unfold ind; split <;> rw [abs_le] <;> constructor <;> linarith
  rw [← expect_sub_distrib]
  apply le_trans (abs_expect_le _ _)
  apply le_trans (expect_le_expect fun x _ =>
    productChange univ _ _ (fun i => hi B (x+z i)) (fun i => hi A (x+z i)))
  simp only [sub_sub_sub_cancel_right, expect_sum_comm]
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
  apply sum_le_sum
  intro i _
  rw [Fintype.expect_equiv (Equiv.addRight (z i)) (fun x => |ind B (x + z i) - ind A (x + z i)|) (fun x => |ind B x - ind A x|) (fun _ => rfl)]
  rcases h with h|h
  · rw [ind_change h]; exact le_abs_self _
  · simp_rw [abs_sub_comm (ind B _) (ind A _)]
    rw [ind_change h, abs_sub_comm]; exact le_abs_self _

theorem cubeChange (s : ℕ) {α : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1)
    {A B : Finset (Cyclic n)} (h : A ⊆ B ∨ B ⊆ A) :
    |cubeAverage s α B - cubeAverage s α A| ≤
      Fintype.card (Vertex s) * |density B - density A| := by
  unfold cubeAverage cubeMoment
  rw [← univ_product_univ, expect_product, expect_product, expect_comm,
    expect_comm (f := fun x h => ∏ ω : Vertex s, (ind A (vertex (x,h) ω) - α)),
    ← expect_sub_distrib]
  apply le_trans (abs_expect_le _ _)
  apply expect_le univ_nonempty
  intro d _
  exact shapeChange hα hα' h (fun ω : Vertex s => ∑ i, if ω i then d i else 0)

theorem patternChange [Fintype I] (a : I → ℤ)
    {A B : Finset (Cyclic n)} (h : A ⊆ B ∨ B ⊆ A) :
    |patternDensity a B - patternDensity a A| ≤
      Fintype.card I * |density B - density A| := by
  unfold patternDensity
  rw [← expect_sub_distrib]
  apply le_trans (abs_expect_le _ _)
  apply expect_le univ_nonempty
  intro d _
  simpa only [sub_zero] using
    shapeChange le_rfl zero_le_one h (fun i => a i * d)

theorem roundSets {α : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1) (A : ∀ n, Finset (Cyclic n)) :
    ∃ B : ∀ n, Finset (Cyclic n),
      (∀ n, (B n).card = ⌈α * (n+1 : ℕ)⌉₊) ∧ (∀ n, A n ⊆ B n ∨ B n ⊆ A n) ∧
      Tendsto (fun n => density (B n)) atTop (𝓝 α) := by
  have h (n : ℕ) : ∃ B : Finset (Cyclic n),
      B.card = ⌈α * (n+1 : ℕ)⌉₊ ∧ (A n ⊆ B ∨ B ⊆ A n) := by
    rcases le_total (A n).card ⌈α * (n+1 : ℕ)⌉₊ with hl|hl
    · have hu : ⌈α * (n+1 : ℕ)⌉₊ ≤ (univ : Finset (Cyclic n)).card := by
        rw [card_univ, ZMod.card, Nat.ceil_le]
        exact mul_le_of_le_one_left (by positivity) ha'
      obtain ⟨B,hb,_,hc⟩ := exists_subsuperset_card_eq (subset_univ _) hl hu
      exact ⟨B,hc,Or.inl hb⟩
    · obtain ⟨B,hb,hc⟩ := exists_subset_card_eq hl
      exact ⟨B,hc,Or.inr hb⟩
  choose B hc hs using h
  refine ⟨B,hc,hs,?_⟩
  rw [← tendsto_sub_nhds_zero_iff]
  apply squeeze_zero _ _ (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  · intro n
    rw [sub_nonneg, density, hc, le_div_iff₀ (by positivity)]
    exact Nat.le_ceil _
  · intro n
    rw [density, hc, sub_le_iff_le_add]
    push_cast
    have h := Nat.ceil_lt_add_one (show 0 ≤ α * (n+1 : ℕ) by positivity)
    push_cast at h
    field_simp
    linarith

end Conjectures.Ruzsa
