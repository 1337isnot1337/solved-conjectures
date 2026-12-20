import Conjectures.MubayiFixed
import Mathlib.Algebra.BigOperators.Fin

/-! Replace one triple block by three singleton blocks of equal
mass. Its contribution to the apex link stays unchanged. -/

namespace LiuMubayiNonjump.Canopy
noncomputable section

variable {b a d D : ℕ} {T : Tree}

theorem Profile.OK.remove {s : Profile b (a+1) d} (h : s.OK T) :
    ∃ q : Profile b a (d+3), q.OK T ∧ s.score = q.score + (s.u 0)^3/27 := by
  let r := s.u 0 / 3
  let v : Fin (d+3) → ℝ := Fin.cons r (Fin.cons r (Fin.cons r s.v))
  let q : Profile b a (d+3) := ⟨s.z,s.x,fun i => s.u i.succ,v,s.t,s.p⟩
  have pos : 0 ≤ r := div_nonneg (h.triples _) (by norm_num)
  have singles : ∀ i, 0 ≤ v i := by
    intro i
    unfold v
    induction i using Fin.cases with
    | zero => simpa using pos
    | succ i =>
      simp only [Fin.cons_succ]
      induction i using Fin.cases with
      | zero => simpa using pos
      | succ i =>
        simp only [Fin.cons_succ]
        induction i using Fin.cases with
        | zero => simpa using pos
        | succ i => simpa using h.singles i
  have total := h.total
  rw [Fin.sum_univ_succ s.u] at total
  refine ⟨q,⟨h.apex,h.trees,fun i => h.triples i.succ,singles,?_,h.feasible⟩,?_⟩
  · simp only [q,v,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,r]
    linarith only [total]
  simp only [Profile.score,q,v,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,r]
  ring

end
end LiuMubayiNonjump.Canopy
