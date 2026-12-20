import Conjectures.CliqueFreePackingSharpMatrix

/-! Transfer the normalized line estimates to the original weights.
One survival factor is already counted in the normalized line sum. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling Drift
open scoped Classical
noncomputable section

variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ} {D : B → Board k V}
    {b : B} {p η e : ℝ} {f : Weights B k V} {i : Cell B k V} {z : Fin k ⊕ V}

namespace Live
variable (h : Live D f p η)
include h

theorem zero (hi : i ∉ support D i.1) : f.x i = 0 :=
  le_antisymm (not_lt.mp (mt (h.support_iff i).mpr hi)) (h.nn _)

theorem nonneg (hp : 0 ≤ p) (i : Cell B k V) : 0 ≤ f.w i := by
  by_cases hi : i ∈ support D i.1
  · obtain ⟨_,hr,hc,_⟩ := supported_iff.mp hi
    exact mul_nonneg (mul_nonneg (hp.trans (h.lower _ (.inl _) (inl_mem_disjSum.mpr hr)))
      (hp.trans (h.lower _ (.inr _) (inr_mem_disjSum.mpr hc)))) (h.nn i)
  simp only [Weights.w,h.zero hi,mul_zero,le_refl]

theorem on_line (hz : z ∈ sites D b) (hi : i ∈ line D b z) :
    p * f.u b z i ≤ f.w i ∧ f.w i ≤ (1+η/100)*p * f.u b z i := by
  have hn := (h.lines b z hz).pos i hi
  suffices ∃ t ∈ sites D b, f.w i = f.π b t * f.u b z i by
    obtain ⟨t,ht,eq⟩ := this
    rw [eq]
    exact ⟨mul_le_mul_of_nonneg_right (h.lower b t ht) hn,
      mul_le_mul_of_nonneg_right (h.upper b t ht) hn⟩
  cases z with
  | inl j =>
    obtain ⟨hi₁,rfl⟩ := resource_iff.mp hi
    obtain ⟨rfl,_,hc,_⟩ := supported_iff.mp hi₁
    refine ⟨.inr (col i),inr_mem_disjSum.mpr hc,?_⟩
    change f.πr _ _ * f.πc _ _ * f.x i = f.πc _ _ * (f.πr _ _ * f.x i)
    ring
  | inr v =>
    obtain ⟨hi₁,rfl⟩ := resource_iff.mp hi
    obtain ⟨rfl,hr,_,_⟩ := supported_iff.mp hi₁
    exact ⟨.inl (row i),inl_mem_disjSum.mpr hr,mul_assoc _ _ _⟩

theorem lower_total (hp : 0 ≤ p) (hz : z ∈ sites D b)
    (low : 1-η/10 ≤ ∑ i ∈ line D b z, f.u b z i) :
    p*(1-η/10) ≤ ∑ i ∈ line D b z, f.w i := by
  exact (mul_le_mul_of_nonneg_left low hp).trans
    ((mul_sum _ _ _).le.trans (sum_le_sum fun _ hi => (h.on_line hz hi).1))

theorem upper_total (hp : 0 ≤ p) (he : 0 < η) (hs : η ≤ 1/30) (hz : z ∈ sites D b)
    (up : ∑ i ∈ line D b z, f.u b z i ≤ 1+η/40) :
    ∑ i ∈ line D b z, f.w i ≤ 3/2*p := by
  have hv := sum_le_sum (s:=line D b z) fun _ hi => (h.on_line hz hi).2
  rw [← mul_sum] at hv
  refine hv.trans ((mul_le_mul_of_nonneg_left up (by positivity)).trans ?_)
  have ha : (1+η/100)*(1+η/40) ≤ 3/2 := by
    nlinarith only [he,hs,mul_le_mul_of_nonneg_left hs he.le]
  linarith only [mul_le_mul_of_nonneg_right ha hp]

theorem supplied
    (size : ∀ b, Sizing k (D b).rows.card p η e)
    (rows : ∀ b z, z ∈ sites D b → 1-η/10 ≤ ∑ i ∈ line D b z, f.u b z i)
    (boxes : ∀ b, ∀ X ⊆ (D b).rows, ∀ Y ⊆ (D b).cols,
      (∑ i ∈ box (support D b) row col X Y, f.w i) ≤
        X.card*(Y.card:ℝ)/k + e * max (X.card:ℝ) Y.card) :
    Supplied D f p η e := by
  intro b
  have low (z) (hz : z ∈ sites D b) :=
    h.lower_total (size b).time.le hz (rows b z hz)
  refine ⟨size b,(D b).square.symm,?_,?_,?_,?_⟩
  · intro i _ v _
    simp only [raw,one_pow,one_mul]
    split
    · exact h.nonneg (size b).time.le _
    exact le_rfl
  · intro i hi
    rw [matrix_row f.w hi]
    exact low (.inl i) (inl_mem_disjSum.mpr hi)
  · intro v hv
    rw [matrix_col f.w hv]
    exact low (.inr v) (inr_mem_disjSum.mpr hv)
  intro X hx Y hy
  rw [← matrix_box f.w hx hy]
  exact boxes b X hx Y hy

end Live
end
end CliqueFreePacking.Sharp
