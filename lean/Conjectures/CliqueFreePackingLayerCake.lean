import Conjectures.CliqueFreePackingReductionStep

/-!
# A finite layer-cake argument for simultaneous labeling

A linear cost plus a weighted sum of absolute differences
decomposes exactly by threshold cuts. We remove the smallest
positive value at each step, using only finite sums.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

namespace Coupling

variable {I : Type} {S T : Finset I} {p u : I → ℝ} {d : I → I → ℝ}

def score (S : Finset I) (u : I → ℝ) (d : I → I → ℝ) (p : I → ℝ) :=
  ∑ i ∈ S, (p i*u i + ∑ j ∈ S, d i j*|p i-p j|)

def active (S : Finset I) (p : I → ℝ) := S.filter fun i => 0 < p i

def strip (T : Finset I) (p : I → ℝ) (a : ℝ) (i : I) := p i - a*incident T i

private theorem diffs {a : ℝ} (hp : ∀ i ∈ S, 0 ≤ p i)
    (sub : T = active S p) (low : ∀ i ∈ T, a ≤ p i)
    {i j : I} (hi : i ∈ S) (hj : j ∈ S) :
    |p i-p j| = a*|incident T i-incident T j| + |strip T p a i-strip T p a j| := by
  have off (k : I) (hk : k ∈ S) (h : k ∉ T) : p k = 0 := by
    refine le_antisymm (le_of_not_gt ?_) (hp k hk)
    exact fun e => h (sub.symm ▸ mem_filter.mpr ⟨hk,e⟩)
  by_cases ti : i ∈ T
  · by_cases tj : j ∈ T
    · simp [strip,incident,ti,tj]
    have h := low i ti
    simp [strip,incident,ti,tj,off j hj tj,abs_of_nonneg (hp i hi),abs_of_nonneg (sub_nonneg.mpr h)]
  by_cases tj : j ∈ T
  · have h := low j tj
    simp [strip,incident,ti,tj,off i hi ti,abs_of_nonneg (hp j hj),abs_of_nonpos (sub_nonpos.mpr h)]
  simp [strip,incident,ti,tj]

private theorem peel {a : ℝ} (hp : ∀ i ∈ S, 0 ≤ p i)
    (sub : T = active S p) (low : ∀ i ∈ T, a ≤ p i) :
    score S u d p = a*score S u d (incident T) + score S u d (strip T p a) := by
  rw [score,score,score,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have eq : (∑ j ∈ S, d i j*|p i-p j|) =
      a*(∑ j ∈ S, d i j*|incident T i-incident T j|) +
        ∑ j ∈ S, d i j*|strip T p a i-strip T p a j| := by
    rw [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [diffs hp sub low hi hj]
    ring
  rw [eq]
  unfold strip
  ring

theorem threshold (hp : ∀ i ∈ S, 0 ≤ p i)
    (hc : ∀ T ⊆ S, T.Nonempty → 0 < score S u d (incident T)) :
    0 ≤ score S u d p ∧ ((active S p).Nonempty → 0 < score S u d p) := by
  generalize eq : active S p = T
  induction T using Finset.strongInductionOn generalizing p with
  | _ T rec =>
    by_cases ne : T.Nonempty
    · obtain ⟨i,hi,least⟩ := exists_min_image T p ne
      have a := (mem_filter.mp (show i ∈ active S p from eq.symm ▸ hi)).2
      have sub : T ⊆ S := eq ▸ filter_subset _ _
      have nonneg (j : I) (hj : j ∈ S) : 0 ≤ strip T p (p i) j := by
        by_cases h : j ∈ T
        · simpa [strip,incident,h] using least j h
        simp [strip,incident,h,hp j hj]
      have small : active S (strip T p (p i)) ⊂ T := by
        constructor
        · intro j hj
          obtain ⟨sj,good⟩ := mem_filter.mp hj
          rw [← eq]
          refine mem_filter.mpr ⟨sj,?_⟩
          unfold strip incident at good
          split at good <;> linarith
        intro h
        have bad := (mem_filter.mp (h hi)).2
        simp [strip,incident,hi] at bad
      have s := (rec _ small nonneg rfl).1
      have pos : 0 < score S u d p := by
        rw [peel hp eq.symm least]
        exact add_pos_of_pos_of_nonneg (mul_pos a (hc T sub ne)) s
      exact ⟨pos.le,fun _ => pos⟩
    have zero (i : I) (hi : i ∈ S) : p i = 0 := by
      refine le_antisymm (le_of_not_gt ?_) (hp i hi)
      exact fun e => ne ⟨i,eq ▸ mem_filter.mpr ⟨hi,e⟩⟩
    refine ⟨le_of_eq (Eq.symm ?_),fun h => (ne h).elim⟩
    refine sum_eq_zero fun i hi => ?_
    rw [zero i hi,zero_mul,zero_add]
    exact sum_eq_zero fun j hj => by simp [zero j hj]

end Coupling

end
end CliqueFreePacking.Drift
