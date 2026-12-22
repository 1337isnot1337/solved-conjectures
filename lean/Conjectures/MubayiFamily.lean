import Conjectures.MubayiFixed
import Conjectures.MubayiSimplex

/-! The block family used near 4/9 and the scalar objective in block form. -/

namespace LiuMubayiNonjump.Canopy

noncomputable section

abbrev Axes (b a d : ℕ) := Fin b ⊕ Fin a ⊕ Fin d

def blocks (R : Rooted) (b a d : ℕ) : Axes b a d → Block
  | .inl _ => treeBlock R
  | .inr (.inl _) => triple
  | .inr (.inr _) => single

variable {b a d : ℕ} {T : Tree}

def Profile.massAt (s : Profile b a d) : Axes b a d → ℝ
  | .inl i => s.x i
  | .inr (.inl j) => s.u j
  | .inr (.inr k) => s.v k

def Profile.term (s : Profile b a d) : Axes b a d → ℝ
  | .inl i => (s.x i)^3*s.p i + s.z*(s.x i)^2*s.t i*(1-s.t i)
  | .inr (.inl j) => (s.u j)^3/27 + s.z*(s.u j)^2*(1/3)
  | .inr (.inr _) => 0

variable {s : Profile b a d}

theorem Profile.OK.nonneg (h : s.OK T) : ∀ i, 0 ≤ s.massAt i
  | .inl i => h.trees i
  | .inr (.inl j) => h.triples j
  | .inr (.inr k) => h.singles k

theorem Profile.OK.mass_sum (h : s.OK T) : s.z + ∑ i, s.massAt i = 1 := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simpa [massAt,add_assoc] using h.total

theorem Profile.OK.score_eq (h : s.OK T) :
    s.score = s.z*((∑ i, s.massAt i)^2 - ∑ i, (s.massAt i)^2)/2 + ∑ i, s.term i := by
  have eq : (∑ i, s.massAt i) = 1 - s.z := by linarith [h.mass_sum]
  rw [eq, score]
  simp only [Fintype.sum_sum_type, massAt, term, Finset.sum_add_distrib,
    Finset.sum_const_zero, add_zero, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

end
end LiuMubayiNonjump.Canopy
