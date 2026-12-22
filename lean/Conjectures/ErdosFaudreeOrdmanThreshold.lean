import Conjectures.ErdosFaudreeOrdmanFourLimit

/-! The original question asks for a strict inequality infinitely
often. The endpoint belongs to the set of admissible constants. -/

namespace ErdosFaudreeOrdmanCliqueRatio
open Filter
noncomputable section

def Exceeded (c : ℝ) : Prop :=
  {n : ℕ | ∃ H : SimpleGraph (Fin n), H.edgeSet.Nonempty ∧
    c * (n : ℝ)^2 < (cp H : ℝ) / cc H}.Infinite

theorem threshold_of_limit (lim : Tendsto R atTop (nhds (1/56))) (c : ℝ) :
    Exceeded c ↔ c ≤ 1/56 := by
  constructor
  · intro often
    by_contra! high
    obtain ⟨N,hN⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds high))
    apply often
    refine (Set.finite_Iio (N+1)).subset ?_
    rintro n ⟨H,e,p⟩
    change n < N+1
    by_contra! ge
    have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have le := lt_of_le_of_lt (le_R H e) (hN n (by omega))
    have eq : (cp H : ℝ) / (cc H : ℝ) / (n : ℝ)^2 =
        cp H / ((n:ℝ)^2 * cc H) := by ring
    rw [← eq] at le
    exact p.not_ge ((div_lt_iff₀ (by positivity)).mp le).le
  intro low
  apply strict_infinitely_many.mono
  rintro n ⟨H,e,p⟩
  refine ⟨H,e,lt_of_le_of_lt ?_ p⟩
  linarith only [mul_le_mul_of_nonneg_right low (sq_nonneg (n:ℝ))]

end
end ErdosFaudreeOrdmanCliqueRatio
