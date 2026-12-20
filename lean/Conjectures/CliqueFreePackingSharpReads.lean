import Conjectures.CliqueFreePackingSharpGroups
import Conjectures.CliqueFreePackingFlagCaps

/-! Read sets for group changes. Each cell reads at most one membership
coordinate and at most U coordinates via the opposing-load cutoff. -/

namespace CliqueFreePacking.Sharp
open Finset Drift
open scoped Classical
noncomputable section

variable {I : Type} [DecidableEq I] {N : I → Finset I} {x : I → ℝ}
    {U R p g : ℝ} {F : Finset (Finset I)}

def memberOf (F : Finset (Finset I)) (i : I) : Finset ↥F :=
  univ.filter fun a => i ∈ a.val

def affectedBy (N : I → Finset I) (x : I → ℝ) (U R : ℝ) (F : Finset (Finset I)) (i : I) :
    Finset ↥F := univ.filter fun a => i ∈ a.val ∨ R/U ≤ load N x i a.val

theorem mem_memberOf {i : I} {a : ↥F} : a ∈ memberOf F i ↔ i ∈ a.val :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem mem_affectedBy {i : I} {a : ↥F} :
    a ∈ affectedBy N x U R F i ↔ i ∈ a.val ∨ R/U ≤ load N x i a.val :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem Groups.single (h : Groups N x p g F) (i : I) : (memberOf F i).card ≤ 1 :=
  card_le_one.mpr fun a ha b hb => Subtype.ext
    (h.unique a.property b.property (mem_memberOf.mp ha) (mem_memberOf.mp hb))

omit [DecidableEq I] in
theorem incident_count {A : Type} [Fintype A] (T : Finset A) :
    ∑ i, incident T i = (T.card:ℝ) := by
  simp only [incident,← sum_filter,filter_mem_eq_of_subset (subset_univ T),
    sum_const,nsmul_eq_mul,mul_one]

theorem incident_bound (hx : ∀ i, 0 ≤ x i) (hr : 0 < R) (hu : 0 < U) (a : ↥F) (i : I) :
    incident (affectedBy N x U R F i) a ≤
      incident (memberOf F i) a + U/R * load N x i a.val := by
  have hl : 0 ≤ load N x i a.val := load_nonneg hx _ _
  by_cases ha : a ∈ affectedBy N x U R F i
  · rw [incident,ite_eq_left ha]
    rcases mem_affectedBy.mp ha with hi|hi
    · rw [incident,ite_eq_left (mem_memberOf.mpr hi)]
      exact le_add_of_nonneg_right (by positivity)
    refine le_add_of_nonneg_of_le (incident_nonneg _ _) ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ hr,one_mul,mul_comm]
    exact (div_le_iff₀ hu).mp hi
  rw [incident,ite_eq_right ha]
  exact add_nonneg (incident_nonneg _ _) (by positivity)

theorem Groups.cell_reads (h : Groups N x p g F) (hx : ∀ i, 0 ≤ x i)
    (light : ∀ i, mass x (N i) ≤ R) (hr : 0 < R) (hu : 0 < U) (i : I) :
    ((affectedBy N x U R F i).card : ℝ) ≤ 1+U := by
  rw [← incident_count]
  refine (sum_le_sum fun a _ => incident_bound hx hr hu a i).trans ?_
  rw [sum_add_distrib,incident_count,← mul_sum]
  refine add_le_add (by exact_mod_cast h.single i) ?_
  have e : ∑ a : ↥F, load N x i a.val = load N x i (covered F) := by
    rw [← h.sum_load i]
    exact sum_attach F (load N x i)
  rw [e]
  exact (mul_le_mul_of_nonneg_left ((load_le hx _ _).trans (light i))
    (by positivity : 0 ≤ U/R)).trans_eq (div_mul_cancel₀ _ hr.ne')

end
end CliqueFreePacking.Sharp
