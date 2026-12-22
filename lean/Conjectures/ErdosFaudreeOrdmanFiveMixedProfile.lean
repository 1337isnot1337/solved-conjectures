import Conjectures.ErdosFaudreeOrdmanFivePenalty

/-! A mixed high and low pair with a small penalty at the low end.
One random group, appended to one or two copies of the center and
one copy of the high neighbor, bounds the low score. -/

namespace ErdosFaudreeOrdmanRectangle.Five.Mixed
open Finset Matching
open scoped Classical
noncomputable section

variable {I C : Type} {S : C → Finset I} {Y : I → I → ℝ} {i j k : I}

private theorem triangle (a : meet S i j) (b : meet S i k) (c : meet S j k) :
    Clique S {i,j,k} := by
  obtain ⟨x,ix,jx⟩ := a
  obtain ⟨y,iy,ky⟩ := b
  obtain ⟨z,jz,kz⟩ := c
  intro u hu v hv
  simp only [mem_insert,mem_singleton] at hu hv
  rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;>
    first | exact ⟨x,by assumption,by assumption⟩ | exact ⟨y,by assumption,by assumption⟩ |
      exact ⟨z,by assumption,by assumption⟩

private theorem maximize {p n k t : ℝ} (hk : 0 < k)
    (bound : ∀ u : ℝ, 0 ≤ u → 2*u*(p-n)-k*u^2 ≤ t) :
    p ≤ n + Real.sqrt (k*t) := by
  rcases le_total p n with h|h
  · linarith only [h,Real.sqrt_nonneg (k*t)]
  have b := bound ((p-n)/k) (div_nonneg (sub_nonneg.mpr h) hk.le)
  field_simp at b
  apply sub_le_iff_le_add'.mp
  exact Real.le_sqrt_of_sq_le (by linarith only [b])

private theorem plain (h : Dual S Y) (i : I) (hi : penalty Y i < 2) :
    Y i i = -penalty Y i := by
  have hn : 0 ≤ -Y i i := neg_nonneg.mpr (h.diagonal _)
  rw [penalty,negative,max_eq_right hn] at hi ⊢
  rw [min_eq_right (by rcases min_choice 2 (-Y i i) with e|e <;> linarith)]
  ring

variable [Fintype I]

theorem small_profile (h : Dual S Y) (hm : meet S j k)
    (hq : 501/1000 < Y i j) (hp : 0 < Y i k) (hk : penalty Y k < 1/6) :
    Y i k ≤ negative Y j k + Real.sqrt (penalty Y k *
      min (2*(1-Y i j)) ((1-2*Y i j+penalty Y i)/2)) := by
  have hq' : 0 < Y i j := by linarith only [hq]
  have pjk := triangle (h.present _ _ hq'.ne') (h.present _ _ hp.ne') hm
  have pk : 0 < penalty Y k := penalty_pos h ((h.sym i k) ▸ hp)
  have ek := plain h k (by linarith only [hk])
  have lower : -Y j k ≤ negative Y j k := le_max_right _ _
  have nn : 0 ≤ negative Y j k := le_max_left _ _
  have mem : k ∈ ({i,j,k} : Finset I) := by simp
  have first : Y i k ≤ negative Y j k + Real.sqrt (penalty Y k * (2*(1-Y i j))) := by
    refine maximize pk ?_
    intro u hu
    have ev := one_group h pjk mem hu ![i,j] (by intro a; fin_cases a <;> simp)
    simp [base,Fin.sum_univ_succ,h.sym j i,ek] at ev
    linarith only [ev,mul_le_mul_of_nonneg_left lower hu]
  rcases le_total (2*(1-Y i j)) ((1-2*Y i j+penalty Y i)/2) with hl|hl
  · rw [min_eq_left hl]
    exact first
  rw [min_eq_right hl]
  have ei := plain h i (by linarith only [hl,hq])
  refine maximize pk ?_
  intro u hu
  have ev := one_group h pjk mem (show 0 ≤ 2*u by linarith only [hu])
    ![i,i,j] (by intro a; fin_cases a <;> simp)
  simp [base,Fin.sum_univ_succ,h.sym j i,ek,ei] at ev
  linarith only [ev,mul_le_mul_of_nonneg_left lower hu,mul_nonneg hu nn]

end
end ErdosFaudreeOrdmanRectangle.Five.Mixed
