import Conjectures.ErdosFaudreeOrdmanStarForms
import Conjectures.ErdosFaudreeOrdmanStarBound

/-! Convert pointwise star certificate bounds to the stationary
quadratic bound. The test vector counts the full mask and each leaf
with multiplicity, including the case of coincident masks. -/

namespace ErdosFaudreeOrdmanRectangle.Star
open Finset Lift
noncomputable section

def Box.theta (B : Box) : ℕ := B.c + B.d
def Box.total (B : Box) : ℕ := B.a + B.q * B.b + B.theta
def Box.target (B : Box) : ℝ := (B.num:ℝ)/B.den

def residual (B : Box) (Y : Mask B.q → Mask B.q → ℝ) (i : Mask B.q) :=
  B.target * B.total - response B Y i

def testVector (B : Box) (i : Mask B.q) : ℝ :=
  (if i = univ then (B.a:ℝ) else 0) +
    ∑ j : Fin B.q, if i = {j} then (B.b:ℝ) else 0

variable {B : Box} {Y : Mask B.q → Mask B.q → ℝ} {x : Mask B.q → ℝ}

theorem test_nn (B : Box) (i : Mask B.q) : 0 ≤ testVector B i :=
  add_nonneg (by split <;> positivity) (sum_nonneg fun _ _ => by split <;> positivity)

theorem test_support (hu : 0 < x univ) (ha : ∀ i : Fin B.q, 0 < x {i})
    (i : Mask B.q) (hi : 0 < testVector B i) : 0 < x i := by
  by_contra! he
  have h1 : i ≠ univ := fun h => hu.not_ge (h ▸ he)
  have h2 (j : Fin B.q) : i ≠ {j} := fun h => (ha j).not_ge (h ▸ he)
  simp [testVector,h1,h2] at hi

theorem test_total (B : Box) : (B.theta:ℝ) + ∑ i, testVector B i = B.total := by
  unfold testVector
  rw [sum_add_distrib,sum_comm (f:=fun (i : Mask B.q) (j : Fin B.q) =>
    if i = {j} then (B.b:ℝ) else 0)]
  simp [Box.total]
  ring

theorem test_response (B : Box) (Y : Mask B.q → Mask B.q → ℝ) (i : Mask B.q) :
    mass Y (testVector B) i ≤ response B Y i := by
  calc
    _ ≤ mass (clipped Y) (testVector B) i :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (le_clipped _ _ _) (test_nn _ _)
    _ = _ := by
      simp only [mass,testVector,mul_add,mul_sum,mul_ite,mul_zero,sum_add_distrib]
      rw [sum_comm (f:=fun (k : Mask B.q) (j : Fin B.q) =>
        if k = {j} then clipped Y i k * (B.b:ℝ) else 0)]
      simp [response,← sum_mul]
      ring

theorem transfer {D : Type} [Fintype D] {v : Mask B.q → D → ℝ}
    (h : Dual (masks B.q) Y) (s : Stationary Y x) (hu : 0 < x univ)
    (ha : ∀ i : Fin B.q, 0 < x {i}) (a : Allocation.Coordinates (masks B.q) v)
    (ht : 0 < B.theta) (hr : ∀ i, i ≠ ∅ → 0 ≤ residual B Y i)
    (cell : ∀ i j, i.card ≤ j.card → 0 < Y i j →
      (B.theta:ℝ) * (Y i j - Packing.gram v i j * slope (Y i j)) ≤
        halfSum (residual B Y i) (residual B Y j) * cut Y i j) : bilinear x Y x ≤ B.target := by
  have ht' : 0 < (B.theta:ℝ) := by exact_mod_cast ht
  refine s.star_bound h a (test_nn B) (test_support hu ha) ht'.le
    (add_pos_of_pos_of_nonneg ht' (sum_nonneg fun _ _ => test_nn _ _)) (r:=residual B Y) ?_ ?_ ?_
  · intro i _
    by_cases hi : i = ∅
    · subst i
      have hh (j : Mask B.q) : clipped Y ∅ j = 0 :=
        h.clipped_zero (by simp [meet,masks])
      simp only [residual,response,hh,sum_const_zero,mul_zero,add_zero,sub_zero]
      unfold Box.target
      positivity
    exact hr _ hi
  · intro i _
    rw [test_total,residual]
    linarith only [test_response B Y i]
  intro i j _ _ hp
  rcases le_total i.card j.card with he|he
  · exact cell _ _ he hp
  have eq : Packing.gram v i j = Packing.gram v j i :=
    sum_congr rfl fun _ _ => mul_comm _ _
  have comm : halfSum (residual B Y i) (residual B Y j) =
      halfSum (residual B Y j) (residual B Y i) := by unfold halfSum; rw [add_comm]
  have flip : cut Y i j = cut Y j i := by simp only [cut,h.sym i j]
  rw [eq,comm,flip,h.sym i j]
  exact cell _ _ he ((h.sym i j) ▸ hp)

end
end ErdosFaudreeOrdmanRectangle.Star
