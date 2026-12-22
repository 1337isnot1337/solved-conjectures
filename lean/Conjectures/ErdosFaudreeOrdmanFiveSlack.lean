import Conjectures.ErdosFaudreeOrdmanFivePair

/-! Reduction to scalar comparisons for two high scores and for
one high and one low score. Two low scores are covered directly. -/

namespace ErdosFaudreeOrdmanRectangle.Five
open Finset Lift Packing Allocation
open scoped Classical
noncomputable section

def Cell (Y : Face → Face → ℝ) (i j k : Face) :=
  Real.sqrt (bill Y i j) * Real.sqrt (bill Y i k) ≤
    factor j.card k.card * negative Y j k + rate i.card (penalty Y i) j.card k.card *
      (Real.sqrt (penalty Y j - bill Y i j) * Real.sqrt (penalty Y k - bill Y i k))

def BothHigh (Y : Face → Face → ℝ) :=
  ∀ {i j k}, meet (masks 5) j k → requested Y i j → requested Y i k →
    501/1000 < Y i j → 501/1000 < Y i k → Cell Y i j k

def OneHigh (Y : Face → Face → ℝ) :=
  ∀ {i j k}, meet (masks 5) j k → requested Y i j → requested Y i k →
    i.card = 3 → k.card = 3 → 501/1000 < Y i j → Y i k ≤ 501/1000 →
    Real.sqrt (bill Y i j) * Real.sqrt (bill Y i k) ≤
      153/100 * negative Y j k + rate i.card (penalty Y i) j.card k.card *
        (Real.sqrt (penalty Y j - bill Y i j) * Real.sqrt (penalty Y k - bill Y i k))

variable {Y : Face → Face → ℝ} {i j k : Face}

private theorem low_type (hj : requested Y i j) (lp : Y i j ≤ 501/1000) :
    i.card = 3 ∧ j.card = 3 := by
  by_contra! hn
  have n : ¬(i.card = 3 ∧ j.card = 3) := by tauto
  have pos := hj.2.2
  simp only [demand,Kind.demand,ite_eq_left lp,kind,ite_eq_right n] at pos
  split_ifs at pos <;> simp_all

private theorem low_ratio (h : Dual (masks 5) Y) (hj : requested Y i j)
    (lp : Y i j ≤ 501/1000) :
    bill Y i j ≤ rate i.card (penalty Y i) 3 3 * (penalty Y j - bill Y i j) := by
  obtain ⟨a,b⟩ := low_type hj lp
  have p := hj.2.1
  have q := (requested_sym h hj).2.1
  obtain ⟨_,u,v⟩ := low_bounds p lp (penalty_pos h p) (penalty_pos h q) (penalty_product h p)
  have eq : bill Y i j = low (Y i j) (penalty Y i) (penalty Y j) := by
    simp [bill,Kind.cost,kind,a,b,lp]
  rw [eq]
  by_cases r : penalty Y i < 1/6
  · norm_num [rate,a,r]
    linarith
  norm_num [rate,a,r]
  linarith [v (not_lt.mp r),penalty_nn Y j]

private theorem both_low (h : Dual (masks 5) Y) (hj : requested Y i j)
    (hk : requested Y i k) (pj : Y i j ≤ 501/1000) (pk : Y i k ≤ 501/1000) :
    Cell Y i j k := by
  have hj' := (kind i.card j.card).on_pair h hj.2.1
  have hk' := (kind i.card k.card).on_pair h hk.2.1
  have nn : 0 ≤ factor j.card k.card := by linarith [factor_min j.card k.card]
  refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg nn (negative_nn Y j k)))
  rw [(low_type hj pj).2,(low_type hk pk).2]
  have nr := rate_nn i.card (penalty Y i) 3 3
  have ej := Real.sqrt_le_sqrt (low_ratio h hj pj)
  have ek := Real.sqrt_le_sqrt (low_ratio h hk pk)
  rw [Real.sqrt_mul nr] at ej ek
  refine (mul_le_mul ej ek (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans ej)).trans_eq ?_
  rw [mul_mul_mul_comm,Real.mul_self_sqrt nr]

private theorem mixed (b : OneHigh Y) (hm : meet (masks 5) j k)
    (hj : requested Y i j) (hk : requested Y i k)
    (pj : 501/1000 < Y i j) (pk : Y i k ≤ 501/1000) : Cell Y i j k := by
  obtain ⟨a,d⟩ := low_type hk pk
  exact (b hm hj hk a d pj pk).trans (add_le_add_left
    (mul_le_mul_of_nonneg_right (factor_min _ _) (negative_nn _ _ _)) _)

private theorem cell (h : Dual (masks 5) Y) (a : BothHigh Y) (b : OneHigh Y)
    (hm : meet (masks 5) j k) (hj : requested Y i j) (hk : requested Y i k) :
    Cell Y i j k := by
  rcases lt_or_ge (501/1000) (Y i j) with pj|pj <;>
    rcases lt_or_ge (501/1000) (Y i k) with pk|pk
  · exact a hm hj hk pj pk
  · exact mixed b hm hj hk pj pk
  · have km : meet (masks 5) k j := by obtain ⟨u,l,r⟩ := hm; exact ⟨u,r,l⟩
    have rev := mixed b km hk hj pk pj
    have eq : rate i.card (penalty Y i) k.card j.card =
        rate i.card (penalty Y i) j.card k.card := by simp only [rate,add_comm,and_comm]
    rw [Cell,eq,factor_sym,negative,h.sym k j,mul_comm (Real.sqrt (bill Y i k)),
      mul_comm (Real.sqrt (penalty Y k - bill Y i k))] at rev
    exact rev
  exact both_low h hj hk pj pk

theorem projection {x : Face → ℝ} {u : Fin 5 → ℝ} (h : Dual (masks 5) Y)
    (e : Entries Y x u) (a : BothHigh Y) (b : OneHigh Y) : Local Y u := by
  intro i c _
  let D := errors i (penalty Y i)
  have d : Cost D := errors_cost _ _
  refine d.slack (w:=spare Y i) (test_nn i c) (test_bound _)
    (fun j _ => (piece_bounds h i j).1) (fun j _ => sub_nonneg.mpr (piece_bounds h i j).2)
    (fun j _ => by rw [spare,add_sub_cancel]; exact diagonal e j) ?_
  intro j hj k hk ne
  have nn := add_nonneg ((e.coordinates.cost h).nn j k) (mul_nonneg (d.nn j k)
    (mul_nonneg (Real.sqrt_nonneg (spare Y i j)) (Real.sqrt_nonneg (spare Y i k))))
  by_cases r : requested Y i j
  · by_cases s : requested Y i k
    · have bd := cell h a b (cluster_clique hj hk) r s
      have le := mul_le_mul_of_nonneg_right (pair_geometry u hj hk ne) (negative_nn Y j k)
      have rr := mul_nonneg (Real.sqrt_nonneg (room j)) (Real.sqrt_nonneg (room k))
      unfold Cell at bd
      simp only [D,errors,ite_eq_right ne,spare,piece,ite_eq_left r,ite_eq_left s,
        ← mul_sub,Real.sqrt_mul (room_nn j),Real.sqrt_mul (room_nn k),remaining]
      linarith only [mul_le_mul_of_nonneg_left bd rr,le]
    simpa [piece,s] using nn
  simpa [piece,r] using nn

theorem from_cells {x : Face → ℝ} (h : Dual (masks 5) Y) (hx : ∀ i, 0 ≤ x i)
    (sx : ∑ i, x i = 1) (a : BothHigh Y) (b : OneHigh Y) : bilinear x Y x / 2 ≤ 5/56 :=
  reduce h hx sx fun _ _ e => projection h e a b

end
end ErdosFaudreeOrdmanRectangle.Five
