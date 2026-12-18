import Conjectures.FastJLLayer

/-! Restricting a row or column to at most eight slots per gate. -/
namespace FastJL
open Finset Real
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {g : I → J} {s : Finset I} {x : V I}

theorem part_mass (s : Finset I) (x : V I) : l1 (part s x) = ∑ i ∈ s, |x i| := by
  simp [l1,part,abs_ite]

theorem On.energy (h : On s x) : en x = ∑ i ∈ s, x i^2 :=
  (congrArg en h.part).symm.trans (part_en _ _)
theorem On.mass (h : On s x) : l1 x = ∑ i ∈ s, |x i| :=
  (congrArg l1 h.part).symm.trans (part_mass _ _)

omit [Fintype J] in
theorem On.fiber (h : On s x) (g : I → J) (j : J) :
    On (FastJL.fiber g s j) (FastJL.part (FastJL.fiber g univ j) x) := by
  intro i hi
  by_cases h₁ : g i = j
  · have h₂ : i ∉ s := fun hs => hi (mem_filter.mpr ⟨hs,h₁⟩)
    simp [FastJL.part,h i h₂]
  simp [FastJL.part,FastJL.fiber,h₁]

omit [Fintype J] in
theorem gate_l1 (h : On s x) (hs : Thin g s) (j : J) :
    (∑ i ∈ fiber g univ j, |x i|)^2 ≤ 8 * ∑ i ∈ fiber g univ j, x i^2 := by
  have ht := l1_sparse (k:=8) ⟨_,hs j,h.fiber g j⟩
  have he := pow_le_pow_left₀ (l1_nn _) ht 2
  rw [mul_pow,sq_sqrt (by positivity),len_sq,part_en,part_mass] at he
  simpa using he

omit [Fintype J] in
theorem gate_max (h : On s x) (hs : Thin g s) {z : ℝ} (hz : 0 ≤ z)
    (ht : ∀ i, |x i| ≤ z) (j : J) : (∑ i ∈ fiber g univ j, |x i|) ≤ 8*z := by
  rw [← part_mass,(h.fiber g j).mass]
  refine (sum_le_sum (g:=fun _ => z) (fun i _ => (part_abs _ _ _).trans (ht i))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs j) hz

omit [Fintype I] in
theorem thin_sum (hs : Thin g s) {v : I → ℝ} {q : J → ℝ}
    (hq : ∀ j, 0 ≤ q j) (h : ∀ i, 8*v i ≤ q (g i)) :
    ∑ i ∈ s, v i ≤ ∑ j, q j := by
  rw [← fiber_sum g s v]
  refine sum_le_sum fun j _ => ?_
  have ht : 8*(∑ i ∈ fiber g s j, v i) ≤ ∑ _i ∈ fiber g s j, q j := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => (h i).trans_eq (congrArg q (mem_filter.mp hi).2)
  rw [sum_const,nsmul_eq_mul] at ht
  have hh : ((fiber g s j).card:ℝ) ≤ 8 := by exact_mod_cast hs j
  linarith [mul_le_mul_of_nonneg_right hh (hq j)]

end
end FastJL
