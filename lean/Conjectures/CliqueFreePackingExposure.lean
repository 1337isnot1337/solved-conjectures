import Conjectures.CliqueFreePackingSampling

/-!
# Exposing the neighboring flags of a rectangle

Group outcomes by the set of cells still available in the rectangle.
Each such event depends only on flags outside the rectangle, so we can
sum the joint probability bounds without dividing by event probabilities.
-/

namespace CliqueFreePacking.Sampling
open Finset Real
open scoped Classical
noncomputable section

variable {I : Type*}

/-- A cell remains available when none of its conflicting cells was sampled. -/
def available (X : Finset I) (N : I → Finset I) (ω : I → Bool) : Finset I :=
  X.filter fun a => ∀ b ∈ N a, ω b = false

theorem available_add_unavailable (X : Finset I) (N : I → Finset I) (w : I → ℝ)
    (ω : I → Bool) :
    (∑ i ∈ available X N ω, w i) + unavailable X N w ω = ∑ i ∈ X, w i := by
  simpa [available, unavailable, not_forall] using
    sum_filter_add_sum_filter_not X (fun a => ∀ b ∈ N a, ω b = false) w

private theorem available_eq (X : Finset I) (N : I → Finset I)
    (outside : ∀ a ∈ X, Disjoint (N a) X) {Y : Finset I} {ω ω' : I → Bool}
    (ho : ∀ i ∉ Y, ω i = ω' i) (he : available X N ω = Y) :
    available X N ω' = Y := by
  subst Y
  ext a
  simp only [available, mem_filter]
  refine and_congr_right fun ha => ?_
  refine forall_congr' fun b => forall_congr' fun hb => ?_
  rw [ho b (fun h => disjoint_left.mp (outside a ha) hb (mem_filter.mp h).1)]

variable [Fintype I] [DecidableEq I] {w : I → ℝ} {L c : ℝ}

/-- A cell is retained precisely when it is available and its own flag
is true. Bound the chance that the available mass is at least c h / 2
yet no cell of the rectangle is retained. -/
theorem fixed_rectangle (X : Finset I) (N : I → Finset I)
    (outside : ∀ a ∈ X, Disjoint (N a) X)
    (h : ℕ) (hL : 0 ≤ L) (hw : ∀ i, 0 ≤ w i) (hp' : ∀ i, L * w i ≤ 1) :
    ∑ ω ∈ univ.filter (fun ω =>
      c * h / 2 ≤ (∑ i ∈ available X N ω, w i) ∧ ∀ i ∈ available X N ω, ω i = false),
      law (fun i => L * w i) ω ≤ exp (-L * c * h / 2) := by
  let A := available X N
  let p := law (fun i => L * w i)
  let B := univ.filter fun ω =>
    c * h / 2 ≤ (∑ i ∈ A ω, w i) ∧ ∀ i ∈ A ω, ω i = false
  have hp (ω) : 0 ≤ p ω := law_nonneg (fun i => mul_nonneg hL (hw i)) hp' ω
  calc
    ∑ ω ∈ B, p ω = ∑ Y, ∑ ω ∈ B.filter (fun ω => A ω = Y), p ω :=
      (sum_fiberwise B A p).symm
    _ ≤ ∑ Y, exp (-L * c * h / 2) *
        ∑ ω ∈ univ.filter (fun ω => A ω = Y), p ω := by
      refine sum_le_sum fun Y _ => ?_
      let E := univ.filter (fun ω => A ω = Y)
      by_cases hm : c * h / 2 ≤ ∑ i ∈ Y, w i
      · have he : ∀ ω ω', (∀ i ∉ Y, ω i = ω' i) → ω ∈ E → ω' ∈ E := by
          intro ω ω' ho hω
          exact mem_filter.mpr ⟨mem_univ _, available_eq X N outside ho (mem_filter.mp hω).2⟩
        refine le_trans ?_ (empty_rectangle_exposed Y E he h hL hw hp' hm)
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun ω _ _ => hp ω)
        intro ω hω
        obtain ⟨hb,hy⟩ := mem_filter.mp hω
        refine mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_filter.mpr ⟨mem_univ _, hy⟩⟩
        rw [← hy]
        exact (mem_filter.mp hb).2.2
      have hempty : B.filter (fun ω => A ω = Y) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro ω hω
        obtain ⟨hb,hy⟩ := mem_filter.mp hω
        apply hm
        rw [← hy]
        exact (mem_filter.mp hb).2.1
      rw [hempty, sum_empty]
      exact mul_nonneg (exp_pos _).le (sum_nonneg fun ω _ => hp ω)
    _ = _ := by rw [← mul_sum, sum_fiberwise, show ∑ ω, p ω = 1 from law_sum _, mul_one]

end
end CliqueFreePacking.Sampling
