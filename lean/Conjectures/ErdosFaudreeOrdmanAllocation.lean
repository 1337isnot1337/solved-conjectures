import Conjectures.ErdosFaudreeOrdmanPacking

/-! The second allocation for clique covers. A local quadratic bound gives
a row budget. Mixing the budgets and pairing the two directed charges pays
for the geometric mean of their coefficients. -/

namespace ErdosFaudreeOrdmanRectangle.Allocation
open Finset
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {M : I → I → ℝ} {x b : I → ℝ} {J : Finset I}

structure Cost (M : I → I → ℝ) : Prop where
  sym : ∀ i j, M i j = M j i
  nn : ∀ i j, 0 ≤ M i j

theorem Cost.mass_nn (m : Cost M) (hx : ∀ i, 0 ≤ x i) (i : I) : 0 ≤ mass M x i :=
  sum_nonneg fun j _ => mul_nonneg (m.nn i j) (hx j)

/-- A symmetric entrywise nonnegative matrix admits the diagonal bound
obtained by applying twice the product inequality to every pair. -/
theorem Cost.scale (m : Cost M) (hx : ∀ i, 0 ≤ x i) (v : I → ℝ) :
    bilinear (fun i => x i * v i) M (fun i => x i * v i) ≤
      ∑ i, x i * mass M x i * (v i)^2 := by
  let t (i j : I) := x i * (M i j * x j) * (v i)^2
  have hh : 2 * bilinear (fun i => x i * v i) M (fun i => x i * v i) ≤
      ∑ i, ∑ j, (t i j + t j i) := by
    simp only [bilinear,mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    unfold t
    rw [m.sym j i]
    linarith only [mul_nonneg (mul_nonneg (hx i) (mul_nonneg (m.nn i j) (hx j)))
      (sq_nonneg (v i - v j))]
  simp only [sum_add_distrib] at hh
  rw [sum_comm (f:=fun i j => t j i)] at hh
  simp only [mass,mul_sum,sum_mul]
  unfold t at hh
  linarith only [hh]

def Projection (M : I → I → ℝ) (J : Finset I) (b : I → ℝ) : Prop :=
  ∀ u : I → ℝ, (∀ j, 0 ≤ u j) → (∀ j, 0 < u j → j ∈ J) →
    (∑ j, Real.sqrt (b j) * u j)^2 ≤ bilinear u M u

theorem Cost.row (m : Cost M) (hx : ∀ i, 0 ≤ x i) (hb : ∀ i, 0 ≤ b i)
    (h : Projection M J b) :
    ∑ j ∈ J, x j * b j / mass M x j ≤ 1 := by
  let v (j : I) := if j ∈ J then Real.sqrt (b j) / mass M x j else 0
  have nn (j : I) : 0 ≤ v j := by
    unfold v
    split
    · exact div_nonneg (Real.sqrt_nonneg _) (m.mass_nn hx _)
    exact le_rfl
  have key := (h (fun j => x j * v j) (fun j => mul_nonneg (hx j) (nn j))
    (by intro j hj; by_contra hn; simp [v,hn] at hj)).trans (m.scale hx v)
  have l : ∑ j, Real.sqrt (b j) * (x j * v j) = ∑ j ∈ J, x j * b j / mass M x j := by
    rw [← sum_filter_of_ne (p:=fun j => j ∈ J)
      (by intro j _ hj; by_contra hn; simp [v,hn] at hj)]
    simp only [filter_mem_eq_inter,univ_inter]
    refine sum_congr rfl fun j hj => ?_
    simp only [v,ite_eq_left hj]
    rw [show Real.sqrt (b j) * (x j * (Real.sqrt (b j) / mass M x j)) =
      x j * (Real.sqrt (b j))^2 / mass M x j by ring, Real.sq_sqrt (hb j)]
  have r : ∑ j, x j * mass M x j * (v j)^2 = ∑ j ∈ J, x j * b j / mass M x j := by
    rw [← sum_filter_of_ne (p:=fun j => j ∈ J)
      (by intro j _ hj; by_contra hn; simp [v,hn] at hj)]
    simp only [filter_mem_eq_inter,univ_inter]
    refine sum_congr rfl fun j hj => ?_
    simp only [v,ite_eq_left hj,div_pow,Real.sq_sqrt (hb j)]
    by_cases hz : mass M x j = 0
    · simp [hz]
    field_simp
  rw [l,r] at key
  nlinarith [sq_nonneg ((∑ j ∈ J, x j * b j / mass M x j) - 1)]

/-- A probability mixture of neighborhoods. A vertex of zero local
coefficient need not belong to any of them. -/
structure Budget (M : I → I → ℝ) (b : I → ℝ) : Prop where
  nn : ∀ j, 0 ≤ b j
  diag : ∀ j, b j ≤ M j j
  row : ∀ x : I → ℝ, (∀ j, 0 ≤ x j) → ∑ j, x j * b j / mass M x j ≤ 1

theorem Cost.mix {C : Type} [Fintype C] (m : Cost M) (S : C → Finset I)
    (q : C → ℝ) (hq : ∀ c, 0 ≤ q c) (sq : ∑ c, q c ≤ 1)
    (hb : ∀ j, 0 ≤ b j) (bd : ∀ j, b j ≤ M j j)
    (hp : ∀ c, 0 < q c → Projection M (S c) b) :
    Budget M (fun j => (∑ c, if j ∈ S c then q c else 0) * b j) := by
  have le (c : C) (j : I) : (if j ∈ S c then q c else 0) ≤ q c := by
    split; exacts [le_rfl,hq _]
  refine ⟨fun j => mul_nonneg (sum_nonneg fun c _ => by split; exacts [hq c,le_rfl])
    (hb j),fun j => (mul_le_of_le_one_left (hb j)
      ((sum_le_sum fun c _ => le c j).trans sq)).trans (bd j),?_⟩
  intro x hx
  simp only [sum_mul,mul_sum,sum_div]
  rw [sum_comm]
  refine le_trans (sum_le_sum fun c _ => ?_) sq
  rcases (hq c).eq_or_lt with he|he
  · simp [← he]
  have hi := mul_le_mul_of_nonneg_left (m.row hx hb (hp c he)) he.le
  rw [mul_one,mul_sum] at hi
  apply le_trans _ hi
  rw [← sum_filter_of_ne (p:=fun j => j ∈ S c)
    (by intro j _ hj; by_contra hn; simp [hn] at hj)]
  simp only [filter_mem_eq_inter,univ_inter]
  exact sum_le_sum fun j hj => by rw [ite_eq_left hj]; exact le_of_eq (by ring)

variable {B : I → I → ℝ}

private def pay (M B : I → I → ℝ) (x : I → ℝ) (i j : I) :=
  x i * mass M x i * (x j * B i j / mass M x j)

private theorem weigh (m : Cost M) (hx : ∀ i, 0 ≤ x i)
    (hb : ∀ i, Budget M (B i)) (i j : I) {t : ℝ}
    (ht : 0 < t → t^2 ≤ B i j * B j i) :
    2 * (x i * (x j * t)) ≤ pay M B x i j + pay M B x j i := by
  have nn (k l : I) : 0 ≤ pay M B x k l :=
    mul_nonneg (mul_nonneg (hx _) (m.mass_nn hx _))
      (div_nonneg (mul_nonneg (hx _) ((hb _).nn _)) (m.mass_nn hx _))
  rcases le_or_gt t 0 with hn|hn
  · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (mul_nonpos_of_nonneg_of_nonpos (hx i)
        (mul_nonpos_of_nonneg_of_nonpos (hx j) hn))).trans (add_nonneg (nn _ _) (nn _ _))
  have hp := ht hn
  rcases (hx i).eq_or_lt with hi|hi
  · simp [pay,← hi]
  rcases (hx j).eq_or_lt with hj|hj
  · simp [pay,← hj]
  have pos (k l : I) (hk : 0 < x k) (hl : 0 < B l k) : 0 < mass M x k :=
    lt_of_lt_of_le (mul_pos (hl.trans_le ((hb l).diag k)) hk)
      (single_le_sum (f:=fun a => M k a * x a)
        (fun a _ => mul_nonneg (m.nn k a) (hx a)) (mem_univ k))
  have hq := (sq_pos_of_pos hn).trans_le hp
  have mi := pos i j hi (pos_of_mul_pos_right hq ((hb i).nn j))
  have mj := pos j i hj (pos_of_mul_pos_left hq ((hb j).nn i))
  have key : (x i * (x j * t))^2 ≤ pay M B x i j * pay M B x j i := by
    calc
      _ = (x i * x j)^2 * t^2 := by ring
      _ ≤ (x i * x j)^2 * (B i j * B j i) := mul_le_mul_of_nonneg_left hp (sq_nonneg _)
      _ = _ := by unfold pay; field_simp
  nlinarith only [key,nn i j,nn j i,sq_nonneg (pay M B x i j-pay M B x j i)]

theorem Cost.aggregate {T : I → I → ℝ} (m : Cost M) (hx : ∀ i, 0 ≤ x i)
    (hb : ∀ i, Budget M (B i)) (ht : ∀ i j, 0 < T i j → T i j ^ 2 ≤ B i j * B j i) :
    bilinear x T x ≤ bilinear x M x := by
  have h : 2 * bilinear x T x ≤ ∑ i, ∑ j, (pay M B x i j + pay M B x j i) := by
    simp only [bilinear,mul_sum]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => weigh m hx hb i j (ht i j)
  simp only [sum_add_distrib] at h
  rw [sum_comm (f:=fun i j => pay M B x j i)] at h
  have h' : ∑ i, ∑ j, pay M B x i j ≤ bilinear x M x := by
    rw [Matching.bmass]
    refine sum_le_sum fun i _ => ?_
    rw [show (∑ j, pay M B x i j) =
      x i * mass M x i * ∑ j, x j * B i j / mass M x j by rw [mul_sum]; rfl]
    exact mul_le_of_le_one_right (mul_nonneg (hx _) (m.mass_nn hx _)) ((hb i).row x hx)
  linarith only [h,h']

end
end ErdosFaudreeOrdmanRectangle.Allocation
