import Conjectures.Erdos176Local

/-! Two-sided sign tail bound and the cost of deleting its support. -/

namespace E176.Local
noncomputable section
open Finset Real
open scoped Classical

variable {α : Type} [Fintype α] {L : ℕ}

def loss (η : ℝ) (L : ℕ) := 2 * exp (-(η^2*L/4))
def fee (η : ℝ) (L : ℕ) := 2 * exp (-(η^2/8)*L)

theorem tail {w : Fin L → α} (hw : Sparse w) {η : ℝ} (he : 0 < η) :
    assignments (fun σ => ¬ |disc w σ| < η*L) ≤ loss η L * 2^Fintype.card α := by
  let t := η / 2
  have htp : 0 < t := by unfold t; positivity
  have ha (σ : α → Bool) :
      (@ite ℝ (¬ |disc w σ| < η*L) (Classical.propDecidable _) 1 0) * exp (t*(η*L)) ≤
        exp (t*disc w σ) + exp ((-t)*disc w σ) := by
    split
    · next h =>
      rw [one_mul]
      by_cases hd : 0 ≤ disc w σ
      · rw [abs_of_nonneg hd] at h
        exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (not_lt.mp h) htp.le)).trans
          (le_add_of_nonneg_right (exp_pos _).le)
      rw [abs_of_neg (not_le.mp hd)] at h
      rw [neg_mul,← mul_neg]
      exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (not_lt.mp h) htp.le)).trans
        (le_add_of_nonneg_left (exp_pos _).le)
    rw [zero_mul]
    exact add_nonneg (exp_pos _).le (exp_pos _).le
  apply le_of_mul_le_mul_right _ (exp_pos (t*(η*L)))
  unfold assignments
  rw [sum_mul]
  refine le_trans (sum_le_sum (fun σ _ => ha σ)) ?_
  rw [sum_add_distrib]
  refine (add_le_add (moment hw t) (moment hw (-t))).trans ?_
  rw [neg_sq,loss]
  have heq : exp (-(η^2*L/4)) * exp (t * (η*L)) = exp (t^2*L) := by
    rw [← exp_add]
    congr 1
    unfold t
    ring
  rw [← heq]
  exact le_of_eq (by ring)

theorem fee_bound (η : ℝ) {n : ℕ} (hn : n ≤ L) :
    loss η L * exp (η^2/8)^n ≤ fee η L := by
  have h1 : 1 ≤ exp (η^2/8) := one_le_exp_iff.mpr (by positivity)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hn)
    (by unfold loss; positivity)).trans ?_
  rw [loss,fee, mul_assoc, ← Real.exp_nat_mul, ← exp_add]
  exact le_of_eq (by congr 2; ring)

theorem finite {ι : Type} [Fintype ι] (L : ι → ℕ) (w : (i : ι) → Fin (L i) → α)
    (hl : ∀ i, 0 < L i) (hs : ∀ i, Sparse (w i)) {η : ℝ} (he : 0 < η)
    (through : ∀ x : α, ∀ K : Finset ι, (∀ i ∈ K, ∃ j, w i j = x) →
      ∑ i ∈ K, fee η (L i) ≤ 1 - 1 / exp (η^2/8)) :
    ∃ σ, ∀ i, |disc (w i) σ| < η*L i := by
  let S := fun i => univ.image (w i)
  let bad := fun i σ => ¬ |disc (w i) σ| < η*L i
  have dep : ∀ i σ τ, (∀ x ∈ S i, σ x = τ x) → bad i σ → bad i τ := by
    intro i σ τ h hσ hτ
    apply hσ
    have e : disc (w i) σ = disc (w i) τ :=
      sum_congr rfl (fun j _ => congrArg E176.sign (h _ (mem_image_of_mem _ (mem_univ j))))
    rwa [e]
  have ne (i : ι) : (S i).Nonempty :=
    ⟨_,mem_image_of_mem (w i) (mem_univ ⟨0,hl i⟩)⟩
  have cost (x : α) :
      ∑ i ∈ univ.filter (fun i => x ∈ S i), loss η (L i) * exp (η^2/8)^(S i).card ≤
        1 - 1/exp (η^2/8) := by
    refine le_trans (sum_le_sum (fun i _ => fee_bound _ ?_))
      (through x _ (fun i hi => by
        obtain ⟨j,_,e⟩ := mem_image.mp (mem_filter.mp hi).2
        exact ⟨j,e⟩))
    exact card_image_le.trans (by simp)
  obtain ⟨σ,h⟩ := avoid S bad (fun i => loss η (L i)) (one_le_exp_iff.mpr (by positivity))
    ne dep (by intro; unfold loss; positivity) (fun i => tail (hs i) he) cost
  exact ⟨σ,fun i => not_not.mp (h i)⟩

end
end E176.Local
