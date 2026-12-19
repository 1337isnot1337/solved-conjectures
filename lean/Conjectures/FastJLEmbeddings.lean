import Conjectures.FastJLTotal
import Conjectures.FastJLSubgaussian
import Conjectures.FastJLRIP

/-!
# Fast Johnson–Lindenstrauss embeddings

All constants are independent of the order, input dimension, number
of points, sparsity and tolerance. The fixed rotations are chosen by
existence. Only the arithmetic cost of applying a sampled linear map
is counted.
-/
namespace FastJL
open Real
noncomputable section

theorem large_base : ∃ a b : ℕ, 2^a = b ∧ 1 < b ∧ floorSize 64 ≤ (b:ℝ) := by
  obtain ⟨a,ha⟩ := pow_unbounded_of_one_lt (floorSize 64) (by norm_num : (1:ℝ) < 2)
  let b : ℕ := 2^a
  have hf : floorSize 64 ≤ (b:ℝ) := by simpa [b] using ha.le
  have hb : 1 < b := by exact_mod_cast (show 1 < (b:ℝ) by linarith [floorSize_ge 64])
  exact ⟨a,b,rfl,hb,hf⟩

theorem mixer_grid : ∃ a b : ℕ, 2^a = b ∧ 1 < b ∧ Powers (b^1024) (rate b 8) := by
  obtain ⟨a,b,ha,hb,hf⟩ := large_base
  have hc := unitCost_pos a 64
  refine ⟨a,b,ha,hb,allowance 64,8*unitCost a 64,lt_of_lt_of_le zero_lt_one
    (allowance_ge _),mul_nonneg (by norm_num) hc.le,?_⟩
  intro p _
  obtain ⟨Q,hQ,hc'⟩ := Ensemble.choose (I:=Fin ((b^1024)^p)) (a:=a)
    ha hb hf (Fintype.card_fin _)
  rw [Fintype.card_fin] at hc'
  exact ⟨Q,hQ,hc'⟩

theorem distribution : ∃ K : ℝ, 1 ≤ K ∧ SmallFailure K := by
  obtain ⟨_,b,_,hb,h⟩ := mixer_grid
  exact failure_of_power hb h

/-- For every fixed data set the same sampled map preserves all pairs
with probability at least 5/6, within the stated dimension and time bounds. -/
theorem fast_johnson_lindenstrauss : ∃ K : ℝ, 0 < K ∧ Embeddings K := by
  obtain ⟨K,hK,h⟩ := distribution
  exact ⟨2*K,by linarith,close_pairs hK h⟩

/-- For every sparsity level the draw also gives a uniform guarantee
over the entire sparse subset of the input space. -/
theorem restricted_isometry : ∃ K : ℝ, 0 < K ∧ RIP K := by
  obtain ⟨K,hK,h⟩ := distribution
  exact ⟨384*K,by linarith,close_rip hK h⟩

end
end FastJL
