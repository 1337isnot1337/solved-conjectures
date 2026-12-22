import Conjectures.MubayiFamily
import Conjectures.MubayiBlocks

/-! Passage from arbitrary block weights to a scalar profile. Only the
equalization of a three-vertex block may increase the value. -/

namespace LiuMubayiNonjump.Canopy

open Finset

variable {b a d : ℕ} {T : Tree} {R : Rooted}
  {z : ℝ} {x : Axes b a d → ℝ} {w : ∀ i, (blocks R b a d i).V → ℝ}

theorem to_profile (h : Realizes T R) (j : Valid (blocks R b a d) z x w) :
    ∃ s : Profile b a d, s.OK T ∧ Objective (blocks R b a d) z x w ≤ s.score := by
  let f : Fin b → R.V → ℝ := fun i => w (.inl i)
  have hf (i : Fin b) : f i ∈ Simp R.V := j.weights (.inl i)
  let s : Profile b a d := ⟨z, fun i => x (.inl i), fun k => x (.inr (.inl k)),
    fun k => x (.inr (.inr k)), fun i => f i R.top, fun i => Pol R.edges (f i)⟩
  have ok : s.OK T := by
    refine ⟨j.apex, fun i => j.masses (.inl i), fun k => j.masses (.inr (.inl k)),
      fun k => j.masses (.inr (.inr k)), ?_, fun i => h.upper _ (hf i)⟩
    have m := j.total
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at m
    simpa [s,add_assoc] using m
  refine ⟨s,ok,?_⟩
  have hm : s.massAt = x := by funext i; rcases i with i|i|i <;> rfl
  rw [ok.score_eq,hm,Objective]
  apply add_le_add le_rfl
  refine sum_le_sum fun i _ => ?_
  rcases i with i|k|k
  · change (x (.inl i))^3*Pol R.edges (f i) +
      z*(x (.inl i))^2*Pol (treeBlock R).link (f i) ≤
      (x (.inl i))^3*Pol R.edges (f i) + z*(x (.inl i))^2*f i R.top*(1-f i R.top)
    rw [tree_link R _ (hf i), ← mul_assoc _ (f i R.top)]
  · let l : Axes b a d := .inr (.inl k)
    obtain ⟨e,p⟩ := triple_upper (w l) (j.weights l)
    have e' := mul_le_mul_of_nonneg_left e (pow_nonneg (j.masses l) 3)
    have p' := mul_le_mul_of_nonneg_left p (mul_nonneg j.apex (sq_nonneg (x l)))
    change (x l)^3 * Pol triple.edges (w l) + z*(x l)^2 * Pol triple.link (w l) ≤
      (x l)^3/27 + z*(x l)^2*(1/3)
    linarith only [e', p']
  · let l : Axes b a d := .inr (.inr k)
    change (x l)^3 * Pol single.edges (w l) + z*(x l)^2 * Pol single.link (w l) ≤ 0
    erw [(single_zero (w l)).1]
    simp

end LiuMubayiNonjump.Canopy
