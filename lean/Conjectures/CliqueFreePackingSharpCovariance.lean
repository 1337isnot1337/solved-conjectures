import Conjectures.CliqueFreePackingSharpLinear

/-! For two no-proposal tests an exact product identity bounds the covariance by
the sum of proposal probabilities on their overlap. This avoids requiring any
independence between loads of different neighbors. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling Drift
open scoped Classical
noncomputable section

section
variable {I : Type} [Fintype I] [DecidableEq I]

private theorem idle_product (q : I → ℝ) (X Y : Finset I) (u v : ℝ) :
    mean (law q) (fun ω => clear X ω/u * (clear Y ω/v)) * idleMass q (X ∩ Y) =
    mean (law q) (fun ω => clear X ω/u) * mean (law q) (fun ω => clear Y ω/v) := by
  have e : (fun ω => clear X ω/u * (clear Y ω/v)) =
      fun ω => clear (X ∪ Y) ω/(u*v) := by
    funext ω
    rw [clear_union,div_mul_div_comm]
  have h : idleMass q X * idleMass q Y = idleMass q (X ∪ Y) * idleMass q (X ∩ Y) :=
    (prod_union_inter (s₁:=X) (s₂:=Y) (f:=fun i => 1-q i)).symm
  rw [e,clear_expect,clear_expect,clear_expect,div_mul_div_comm,h,div_mul_eq_mul_div]

theorem overlap_sum (q y : I → ℝ) (X : I → Finset I) (J : Finset I) :
    (∑ j ∈ J, ∑ l ∈ J, y j*y l*(∑ z ∈ X j ∩ X l, q z)) =
      ∑ z, q z * (∑ j ∈ J, if z ∈ X j then y j else 0)^2 := by
  have e (j l : I) : y j*y l*(∑ z ∈ X j ∩ X l, q z) =
      ∑ z, q z * ((if z ∈ X j then y j else 0)*(if z ∈ X l then y l else 0)) := by
    have he : X j ∩ X l = univ.filter (fun z => z ∈ X j ∧ z ∈ X l) := by ext; simp
    rw [he,sum_filter,mul_sum]
    refine sum_congr rfl fun z _ => ?_
    by_cases a : z ∈ X j <;> by_cases b : z ∈ X l <;> simp [a,b]
    ring
  simp only [e,sq,sum_mul,mul_sum]
  simp_rw [sum_comm (s:=J) (t:=univ)]
  exact sum_congr rfl fun _ _ => sum_comm

end

variable {B V : Type} [Fintype B] [Fintype V] [DecidableEq B] [DecidableEq V] {k : ℕ}
    {N : Cell B k V → Finset (Cell B k V)} {q : Cell B k V → ℝ}
    {D : B → Board k V} {θ : ℝ} {i j l : Cell B k V}

def flagSet (N : Cell B k V → Finset (Cell B k V)) (D : B → Board k V)
    (j : Cell B k V) := N j ∪ rowSet D j ∪ colSet D j

private theorem cell_form (N : Cell B k V → Finset (Cell B k V)) (q : Cell B k V → ℝ)
    (D : B → Board k V) (j : Cell B k V) :
    ∃ v : ℝ, cellFlag N q D j = fun ω => clear (flagSet N D j) ω / v := by
  refine ⟨idleMass q (N j)*(1-∑ z ∈ rowSet D j, q z)*(1-∑ z ∈ colSet D j, q z),?_⟩
  funext ω
  unfold cellFlag cellRetained flag retain flagSet
  rw [clear_union,clear_union,div_mul_div_comm,div_mul_div_comm]

namespace Rare
variable (h : Rare N q D θ)
include h

theorem centered_product (hn : Neighbors N D) (hj : j ∈ N i) (hl : l ∈ N i) :
    mean (law q) (fun ω => (cellFlag N q D j ω-1)*(cellFlag N q D l ω-1)) ≤
      16*θ^2 + 4*(∑ z ∈ flagSet N D j ∩ flagSet N D l, q z) := by
  let Y := cellFlag N q D j
  let Z := cellFlag N q D l
  let X := flagSet N D j ∩ flagSet N D l
  let P := fun ω => Y ω * Z ω
  have e : mean (law q) P * idleMass q X = mean (law q) Y * mean (law q) Z := by
    obtain ⟨u,u'⟩ := cell_form N q D j
    obtain ⟨v,v'⟩ := cell_form N q D l
    unfold P Y Z X
    rw [u',v']
    exact idle_product _ _ _ _ _
  have hw := law_nonneg h.nonneg (fun i => (h.lt_one i).le)
  have hp : mean (law q) P ≤ 4 := by
    rw [← expect_const (law q) (law_sum q) 4]
    refine expect_le _ hw fun ω => ?_
    obtain ⟨_,u⟩ := h.cell_retained_bound j ω ω
    obtain ⟨v,w⟩ := h.cell_retained_bound l ω ω
    exact (mul_le_mul u w v (by norm_num)).trans (by norm_num)
  have hy : 1 ≤ mean (law q) Y ∧ mean (law q) Y ≤ 1+32*θ^2 :=
    h.cell_mean hn (hn.mem i j hj)
  have hz : 1 ≤ mean (law q) Z ∧ mean (law q) Z ≤ 1+32*θ^2 :=
    h.cell_mean hn (hn.mem i l hl)
  have hm : (mean (law q) Y-1)*(mean (law q) Z-1) ≤ 16*θ^2 := by
    have hz' : mean (law q) Z-1 ≤ 1/2 := by linarith only [hz.2,h.square]
    exact (mul_le_mul (sub_le_iff_le_add'.mpr hy.2) hz' (sub_nonneg.mpr hz.1)
      (by positivity)).trans_eq (by ring)
  obtain ⟨lo,_,_,hi⟩ := idle_bounds h.nonneg (fun i => (h.lt_one i).le) X
  have a := mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hi)
  have ep : (fun ω => (cellFlag N q D j ω-1)*(cellFlag N q D l ω-1)) =
      fun ω => P ω - Y ω - Z ω + 1 := by funext ω; unfold P Y Z; ring
  rw [ep,expect_plus _ (fun ω => P ω-Y ω-Z ω) (fun _ => 1),expect_const _ (law_sum q),
    expect_sub _ (fun ω => P ω-Y ω) Z,expect_sub _ P Y]
  change _ ≤ 16*θ^2+4*(∑ z ∈ X, q z)
  linarith only [a,e,hm,lo]

end Rare

def flaggedLoad (N : Cell B k V → Finset (Cell B k V))
    (q : Cell B k V → ℝ) (D : B → Board k V) (y : Cell B k V → ℝ)
    (i : Cell B k V) (ω : Cell B k V → Bool) :=
  ∑ j ∈ N i, y j * cellFlag N q D j ω

theorem Rare.flag_deviation (h : Rare N q D θ) (hn : Neighbors N D)
    (i : Cell B k V) {y : Cell B k V → ℝ} (hy : ∀ j, 0 ≤ y j) :
    mean (law q) (fun ω => (flaggedLoad N q D y i ω - mass y (N i))^2) ≤
      16*θ^2*(mass y (N i))^2 +
      4*(∑ z, q z * (∑ j ∈ N i, if z ∈ flagSet N D j then y j else 0)^2) := by
  let c := fun j l ω => (cellFlag N q D j ω-1)*(cellFlag N q D l ω-1)
  have e (ω : Cell B k V → Bool) : (flaggedLoad N q D y i ω - mass y (N i))^2 =
      ∑ j ∈ N i, ∑ l ∈ N i, y j*y l * c j l ω := by
    have a : flaggedLoad N q D y i ω - mass y (N i) =
        ∑ j ∈ N i, y j * (cellFlag N q D j ω-1) := by
      simp only [flaggedLoad,mass,mul_sub,mul_one,sum_sub_distrib]
    rw [a,sq,sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by unfold c; ring
  simp only [e,expect_sum,expect_scale]
  have a (j l : Cell B k V) : y j*y l*(16*θ^2+4*(∑ z ∈ flagSet N D j ∩ flagSet N D l, q z)) =
      16*θ^2*(y j*y l)+4*(y j*y l*(∑ z ∈ flagSet N D j ∩ flagSet N D l, q z)) := by ring
  have he := sum_le_sum (s:=N i) (fun j hj => sum_le_sum (s:=N i)
    fun l hl => mul_le_mul_of_nonneg_left (h.centered_product hn hj hl)
      (mul_nonneg (hy j) (hy l)))
  refine he.trans_eq ?_
  simp only [a,sum_add_distrib,← mul_sum,← sum_mul,overlap_sum,mass]
  rw [sq (∑ j ∈ N i, y j)]

end
end CliqueFreePacking.Sharp
