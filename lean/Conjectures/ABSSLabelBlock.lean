import Conjectures.ABSSLabelScore
import Conjectures.ABSSLabelCount

/-! Read the number of forbidden pairs between two matched blocks as a sum of label scores. -/

namespace ABSS.Label
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V} {S : State G}
  {g : V → V} {b C B d Q p K : ℝ} {e : V → V → ℝ}

def total (S : State G) (g : V → V) (b : ℝ) (z : V) (ω : V → V → V) :=
  ∑ y ∈ selected S g z, score S g b z (ω (G.g z)) (ω (G.g y) y)

def load (S : State G) (g : V → V) (z : V) (ω : V → V → V) :=
  ∑ t, (pairs G.R (Y S g z) (Y S g t):ℝ)*pairs G.L (J S g ω z) (J S g ω t)

omit [Fintype V] [DecidableEq V] in
private theorem count_pairs (L : V → V → Prop) (X I : Finset V) :
    (pairs L X I:ℝ) = ∑ j ∈ I, ∑ i ∈ X, if L i j then (1:ℝ) else 0 := by
  rw [sum_comm,← sum_product',← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem label_count (r : Rows S g b C e) (pb : 0 < b) {ω : V → V → V} (live : Live S ω)
    (z t : V) :
    (pairs G.L (J S g ω z) (J S g ω t):ℝ) =
      2*b * ∑ y ∈ Y S g t, score S g b z (ω (G.g z)) (ω (G.g y) y) := by
  rw [count_pairs,J,J,sum_image (r.inj live t),mul_sum]
  apply sum_congr rfl
  intro y hy
  have eq := (G.mem_pool.mp (r.sub t hy)).2
  rw [sum_image (r.inj live z),eq,score,mul_div_cancel₀ _ (by positivity : (2:ℝ)*b ≠ 0)]

end
end ABSS.Label
