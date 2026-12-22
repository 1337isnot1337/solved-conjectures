import Conjectures.ABSSDrawDefs

namespace ABSS.Draw
open Finset Real
open scoped Classical
noncomputable section

variable {V Ω : Type} [DecidableEq V] [Fintype Ω] {p : Ω → ℝ}
variable {X T : Finset V} {F : Ω → V → ℝ}

theorem supported_mono (nn : ∀ ω, 0 ≤ p ω) {f g : Ω → ℝ}
    (h : ∀ ω, p ω ≠ 0 → f ω ≤ g ω) : avg p f ≤ avg p g := by
  refine sum_le_sum fun ω _ => ?_
  by_cases hω : p ω = 0
  · simp [hω]
  exact mul_le_mul_of_nonneg_left (h ω hω) (nn ω)

private theorem paired (nn : ∀ ω, 0 ≤ p ω) {e : Equiv.Perm Ω} (hp : ∀ ω, p (e ω) = p ω)
    {f g : Ω → ℝ} (h : ∀ ω, p ω ≠ 0 → f ω + f (e ω) ≤ g ω + g (e ω)) :
    avg p f ≤ avg p g := by
  have eq (a : Ω → ℝ) : avg p (fun ω => a (e ω)) = avg p a := by
    simpa only [avg,hp] using Equiv.sum_comp e (fun ω => p ω * a ω)
  have t := supported_mono nn h
  rw [avg_add,avg_add,eq,eq] at t
  linarith only [t]

/-- Repeating an index in a nonnegative product can only increase
its expectation compared with adding a fresh index. -/
theorem Exchange.compare (h : Exchange X p F)
    (pos : ∀ ω, p ω ≠ 0 → ∀ z ∈ X, 0 ≤ F ω z) (sub : T ⊆ X)
    {x y : V} (hx : x ∈ X) (hy : y ∈ X) (fresh : x ∉ T) :
    avg p (fun ω => F ω x * ∏ z ∈ T, F ω z) ≤
      avg p (fun ω => F ω y * ∏ z ∈ T, F ω z) := by
  obtain ⟨e,hp,act⟩ := h.act x hx y hy
  refine paired h.nn hp fun ω hω => ?_
  have hx' := act ω hω x hx
  have hy' := act ω hω y hy
  rw [Equiv.swap_apply_left] at hx'
  rw [Equiv.swap_apply_right] at hy'
  have same {U : Finset V} (us : U ⊆ T) (ny : y ∉ U) :
      ∏ z ∈ U, F (e ω) z = ∏ z ∈ U, F ω z := by
    refine prod_congr rfl fun z hz => ?_
    have nx : z ≠ x := ne_of_mem_of_not_mem (us hz) fresh
    have ny' : z ≠ y := ne_of_mem_of_not_mem hz ny
    rw [act ω hω z (sub (us hz)),Equiv.swap_apply_of_ne_of_ne nx ny']
  by_cases ht : y ∈ T
  · rw [← mul_prod_erase _ (F ω) ht,← mul_prod_erase _ (F (e ω)) ht,
      same (erase_subset _ _) (notMem_erase _ _),hx',hy']
    have pr : 0 ≤ ∏ z ∈ T.erase y, F ω z :=
      prod_nonneg fun z hz => pos ω hω z (sub (mem_of_mem_erase hz))
    linarith only [mul_nonneg (sq_nonneg (F ω x - F ω y)) pr]
  rw [same (Subset.refl T) ht,hx',hy',add_comm]

end
end ABSS.Draw
