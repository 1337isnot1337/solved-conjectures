import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The weighted rectangle inequality for the clique partition profiles.
Maximizing the linear objective with fixed margins gives the two-point
exchange inequality directly. No assumption on the zero pattern of the
coupling is needed. -/

namespace ErdosFaudreeOrdmanRectangle
open Finset
open scoped Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
    {u : I → ℝ} {v : J → ℝ} {W : I → J → ℝ}

def feasible (u : I → ℝ) (v : J → ℝ) : Set (I → J → ℝ) :=
  {p | (∀ i j, 0 ≤ p i j) ∧ (∀ i, ∑ j, p i j = u i) ∧ ∀ j, ∑ i, p i j = v j}

def score (W p : I → J → ℝ) := ∑ i, ∑ j, p i j * W i j

theorem optimum (W : I → J → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (su : ∑ i, u i = 1) (sv : ∑ j, v j = 1) :
    ∃ p ∈ feasible u v, ∀ q ∈ feasible u v, score W q ≤ score W p := by
  have hc : IsClosed (feasible u v) := by
    have he : feasible u v =
        (⋂ i, ⋂ j, {p : I → J → ℝ | 0 ≤ p i j}) ∩
        ((⋂ i, {p : I → J → ℝ | ∑ j, p i j = u i}) ∩
         (⋂ j, {p : I → J → ℝ | ∑ i, p i j = v j})) := by
      ext
      simp [feasible]
    rw [he]
    exact (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (by fun_prop)).inter
      ((isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const).inter
       (isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const))
  have hb : feasible u v ⊆ Set.Icc (0 : I → J → ℝ) (fun i _ => u i) := by
    intro p hp
    refine ⟨hp.1,fun i j => ?_⟩
    exact (single_le_sum (fun y _ => hp.1 i y) (mem_univ j)).trans_eq (hp.2.1 i)
  have hn : (feasible u v).Nonempty := by
    refine ⟨fun i j => u i * v j, fun i j => mul_nonneg (hu i) (hv j),fun i => ?_,fun j => ?_⟩
    · rw [← mul_sum,sv,mul_one]
    · rw [← sum_mul,su,one_mul]
  exact (IsCompact.of_isClosed_subset isCompact_Icc hc hb).exists_isMaxOn hn
    (show Continuous (score W) by unfold score; fun_prop).continuousOn

private def move (p : I → J → ℝ) (i x : I) (j y : J) (d : ℝ) (a : I) (b : J) : ℝ :=
  p a b + d * ((if a = i then (1:ℝ) else 0) - (if a = x then 1 else 0)) *
    ((if b = y then (1:ℝ) else 0) - (if b = j then 1 else 0))

variable {p : I → J → ℝ} {i x : I} {j y : J}

private theorem feasible_move (hp : p ∈ feasible u v) {d : ℝ}
    (hd : 0 ≤ d) (h : d ≤ p i j) (h' : d ≤ p x y) :
    move p i x j y d ∈ feasible u v := by
  refine ⟨fun a b => ?_,fun a => ?_,fun b => ?_⟩
  · have hn := hp.1 a b
    unfold move
    split_ifs <;> subst_vars <;> norm_num <;> linarith
  · unfold move
    simp [sum_add_distrib,← mul_sum,sum_sub_distrib,hp.2.1]
  · unfold move
    simp [sum_add_distrib,← sum_mul,← mul_sum,sum_sub_distrib,hp.2.2]

/-- An improving swap of two positive cells contradicts optimality. -/
theorem exchange (hp : p ∈ feasible u v)
    (best : ∀ q ∈ feasible u v, score W q ≤ score W p)
    (h : 0 < p i j) (h' : 0 < p x y) :
    W i y + W x j ≤ W i j + W x y := by
  let d := min (p i j) (p x y)
  have hd : 0 < d := lt_min h h'
  have hb := best _ (feasible_move hp hd.le (min_le_left _ _) (min_le_right _ _))
  have eq : score W (move p i x j y d) =
      score W p + d * (W i y + W x j - (W i j + W x y)) := by
    unfold score move
    simp only [add_mul,sum_add_distrib,mul_sub,sub_mul,ite_mul,
      mul_ite,zero_mul,mul_zero,mul_one,sum_sub_distrib]
    simp
    ring
  rw [eq] at hb
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (by linarith) hd)

private def avg (p f : I → J → ℝ) := ∑ i, ∑ j, p i j * f i j

private theorem avg_le (hp : p ∈ feasible u v) {f g : I → J → ℝ}
    (h : ∀ i j, 0 < p i j → f i j ≤ g i j) : avg p f ≤ avg p g := by
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rcases (hp.1 i j).eq_or_lt with he|he
  · rw [← he,zero_mul,zero_mul]
  · exact mul_le_mul_of_nonneg_left (h i j he) he.le

private theorem avg_add (p f g : I → J → ℝ) :
    avg p (fun i j => f i j + g i j) = avg p f + avg p g := by
  simp only [avg,mul_add,sum_add_distrib]

private theorem avg_row (hp : p ∈ feasible u v) (f : I → ℝ) :
    avg p (fun i _ => f i) = ∑ i, u i * f i := by
  simp only [avg,← sum_mul,hp.2.1]

private theorem avg_col (hp : p ∈ feasible u v) (f : J → ℝ) :
    avg p (fun _ j => f j) = ∑ j, v j * f j := by
  unfold avg
  rw [sum_comm]
  simp only [← sum_mul,hp.2.2]

private theorem avg_one (hp : p ∈ feasible u v) (su : ∑ i, u i = 1) :
    avg p (fun _ _ => 1) = 1 := by
  simp [avg,hp.2.1,su]

/-- Inequality (1) needs the rectangle condition only when all four
entries are positive. Symmetry of the two penalty arrays is unnecessary. -/
theorem weighted_rectangle (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (su : ∑ i, u i = 1) (sv : ∑ j, v j = 1)
    (hw : ∀ i j, 0 ≤ W i j) (hw' : ∀ i j, W i j ≤ 1)
    {A : I → I → ℝ} {B : J → J → ℝ} (ha : ∀ i x, 0 ≤ A i x) (hb : ∀ j y, 0 ≤ B j y)
    (rect : ∀ i x j y, 0 < W i j → 0 < W i y → 0 < W x j → 0 < W x y →
      W i j + W i y + W x j + W x y ≤ 2*(1 + A i x + B j y)) :
    2*(∑ i, u i * ∑ j, v j * W i j) ≤
      1 + (∑ i, u i * ∑ x, u x * A i x) + ∑ j, v j * ∑ y, v y * B j y := by
  obtain ⟨p,hp,best⟩ := optimum W hu hv su sv
  have local_bound (i : I) (j : J) (h : 0 < p i j) (x : I) (y : J) (h' : 0 < p x y) :
      W i y + W x j ≤ 1 + A i x + B j y := by
    have swap := exchange hp best h h'
    have hi := ha i x
    have hj := hb j y
    rcases (hw i j).eq_or_lt with hz|hij
    · linarith [hw' x y]
    rcases (hw x y).eq_or_lt with hz|hxy
    · linarith [hw' i j]
    rcases (hw i y).eq_or_lt with hz|hiy
    · linarith [hw' x j]
    rcases (hw x j).eq_or_lt with hz|hxj
    · linarith [hw' i y]
    linarith [rect i x j y hij hiy hxj hxy]
  have inner (i : I) (j : J) (h : 0 < p i j) :
      (∑ y, v y * W i y) + (∑ x, u x * W x j) ≤
      1 + (∑ x, u x * A i x) + ∑ y, v y * B j y := by
    have ht := avg_le hp (f:=fun x y => W i y + W x j)
      (g:=fun x y => 1 + A i x + B j y) (local_bound i j h)
    rw [avg_add,avg_col hp,avg_row hp,avg_add,avg_add,avg_one hp su,avg_row hp,avg_col hp] at ht
    exact ht
  have ht := avg_le hp
    (f:=fun i j => (∑ y, v y * W i y) + (∑ x, u x * W x j))
    (g:=fun i j => 1 + (∑ x, u x * A i x) + ∑ y, v y * B j y) inner
  rw [avg_add,avg_row hp,avg_col hp,avg_add,avg_add,avg_one hp su,avg_row hp,avg_col hp] at ht
  have eq : (∑ j, v j * ∑ i, u i * W i j) = ∑ i, u i * ∑ j, v j * W i j := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _
  rw [eq,← two_mul] at ht
  exact ht

end
end ErdosFaudreeOrdmanRectangle
