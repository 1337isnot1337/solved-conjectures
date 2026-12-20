import Conjectures.ErdosFaudreeOrdmanResidual

/-! Combine the list inequalities before averaging over two edges.
The resulting local estimate applies to any nonnegative vector
supported on a clique of types, with no normalization required. -/

namespace ErdosFaudreeOrdmanRectangle
open Finset
open scoped Classical
noncomputable section

variable {I C : Type} [Fintype I] {S : C → Finset I} {Y p : I → I → ℝ}
  {s : Finset I} {x r : I → ℝ}

namespace Matching

private theorem row_scale (Y : I → I → ℝ) (r : I → ℝ) (i j : I) :
    row Y ((2:ℝ) • r) i j = 2 * row Y r i j := by
  simp only [row,mass,Pi.smul_apply,smul_eq_mul,mul_left_comm (Y _ _) (2:ℝ),← mul_sum,mul_add]

private theorem mixed (h : Dual S Y) (cl : Clique S s) (hm : MatchingLaw s (bonus Y) p r)
    {i j k l : I} (he : 0 < p i j) (hf : 0 < p k l) :
    between Y i j k l + row Y r i j + row Y r k l + bilinear r Y r +
      (bonus Y i j + bonus Y k l)/2 +
      blend*(reward Y r i j 1 + reward Y r k l 1)/2 +
      (1-blend)*(reward Y r i j 2 + reward Y r k l 2)/8 ≤ 0 := by
  obtain ⟨hi,hj,hij⟩ := hm.edge _ _ he
  obtain ⟨hk,hl,hkl⟩ := hm.edge _ _ hf
  have he₁ := one_edge h (residual h cl hm.rest hi hj hij (a:=1) zero_le_one) hi hj
  have hf₁ := one_edge h (residual h cl hm.rest hk hl hkl (a:=1) zero_le_one) hk hl
  rw [one_smul] at he₁ hf₁
  have he₂ := two_edges h (residual h cl hm.rest hi hj hij (a:=2) (by norm_num)) hi hj hk hl
  have hf₂ := two_edges h (residual h cl hm.rest hk hl hkl (a:=2) (by norm_num)) hi hj hk hl
  rw [row_scale,row_scale,bscale,bscale'] at he₂ hf₂
  have h₀ := four_types h cl hi hj hk hl
  have a := mul_le_mul_of_nonneg_left (add_le_add he₁ hf₁) blend_bounds.1
  have b := mul_le_mul_of_nonneg_left (add_le_add he₂ hf₂) blend_bounds.2
  have d := mul_le_mul_of_nonneg_left h₀ (add_nonneg zero_le_one blend_bounds.1)
  rw [bonus_eq hij,bonus_eq hkl]
  linarith only [a,b,d]

private theorem pair_bound (h : Dual S Y) (cl : Clique S s) (hm : MatchingLaw s (bonus Y) p r)
    {i j k l : I} (he : 0 < p i j) (hf : 0 < p k l) :
    between Y i j k l + row Y r i j + row Y r k l + bilinear r Y r +
      c*(between (bonus Y) i j k l + row (bonus Y) r i j + row (bonus Y) r k l) ≤ 0 := by
  have eq : (c^2 + 2*c)*(bonus Y i j + bonus Y k l) = bonus Y i j + bonus Y k l := by
    rw [c_eq,one_mul]
  have bound := mul_le_mul_of_nonneg_left (hm.swap i j k l he hf) c_pos.le
  linarith only [eq,bound,mixed h cl hm he hf,reward_bound h cl hm he,reward_bound h cl hm hf]

def combined (Y : I → I → ℝ) (i j : I) := Y i j + c * bonus Y i j

private theorem combined_row (Y : I → I → ℝ) (r : I → ℝ) (i j : I) :
    row (combined Y) r i j = row Y r i j + c * row (bonus Y) r i j := by
  have eq (k : I) : mass (combined Y) r k = mass Y r k + c * mass (bonus Y) r k := by
    simp only [mass,combined,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  rw [row,eq,eq,row,row]
  ring

theorem combined_form (Y : I → I → ℝ) (x : I → ℝ) :
    bilinear x (combined Y) x = bilinear x Y x + c * bilinear x (bonus Y) x := by
  simp only [bilinear,combined,mul_add,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

private theorem matching_nonpos (h : Dual S Y) (cl : Clique S s)
    (hm : MatchingLaw s (bonus Y) p r) :
    bilinear (sites p + r) (combined Y) (sites p + r) ≤ 0 := by
  have hs (i j : I) : combined Y i j = combined Y j i := by
    rw [combined,combined,h.sym i j,bonus_sym h]
  apply hm.average hs
  intro i j k l he hf
  have heq : between (combined Y) i j k l =
      between Y i j k l + c*between (bonus Y) i j k l := by
    unfold between combined
    ring
  rw [heq,combined_row,combined_row,combined_form,off_support hm.rest.nn hm.zero]
  linarith only [pair_bound h cl hm he hf]

theorem local_bound (h : Dual S Y) (cl : Clique S s) (hx : Law s x) :
    bilinear x (combined Y) x ≤ 0 := by
  by_cases hz : bilinear x (bonus Y) x = 0
  · rw [combined_form,hz,mul_zero,add_zero]
    exact hx.toOn.nonpos h cl
  obtain ⟨q,t,a,hm,ha,hs⟩ := normalize_matching h cl hx hz
  have hb := matching_nonpos h cl hm
  rw [← hs,bscale,bscale'] at hb
  exact nonpos_of_mul_nonpos_right (nonpos_of_mul_nonpos_right hb ha) ha

end Matching

open Matching

namespace Dual

/-- The threshold correction to the nonpositivity of the quadratic
form, using arbitrary lists of types in a common clique. -/
theorem correction (h : Dual S Y) (hx : ∀ i, 0 ≤ x i)
    (hc : ∀ i j, 0 < x i → 0 < x j → meet S i j) :
    bilinear x Y x + c * bilinear x (bonus Y) x ≤ 0 := by
  let t := univ.filter fun i => 0 < x i
  have cl : Clique S t :=
    fun i hi j hj => hc i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have hv : On t x := ⟨hx,fun i hi => mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hl : bilinear (Matching.norm x) (combined Y) (Matching.norm x) ≤ 0 := by
    rcases hv.norm_law with hu|hz
    · exact local_bound h cl hu
    simp [hz,bilinear]
  have hh := mul_nonpos_of_nonneg_of_nonpos hv.total
    (mul_nonpos_of_nonneg_of_nonpos hv.total hl)
  rwa [← bscale',← bscale,hv.recover,combined_form] at hh

theorem matched_strong (h : Dual S Y) (hx : ∀ i, 0 ≤ x i)
    (hc : ∀ i j, 0 < x i → 0 < x j → meet S i j) :
    bilinear x (fun i j => max 0 (Y i j)) x + c * bilinear x (bonus Y) x ≤
      bilinear x (negative Y) x := by
  have eq : bilinear x (fun i j => max 0 (Y i j)) x =
      bilinear x Y x + bilinear x (negative Y) x := by
    simp only [bilinear,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold negative
    rcases le_total 0 (Y i j) with he|he
    · rw [max_eq_right he,max_eq_left (neg_nonpos.mpr he)]
      ring
    rw [max_eq_left he,max_eq_right (neg_nonneg.mpr he)]
    ring
  linarith only [eq,h.correction hx hc]

/-- The local packing estimate. -/
theorem matched (h : Dual S Y) (hx : ∀ i, 0 ≤ x i)
    (hc : ∀ i j, 0 < x i → 0 < x j → meet S i j) :
    Real.sqrt 2 * bilinear x (excess Y) x ≤ bilinear x (negative Y) x := by
  have ht : Real.sqrt 2 * bilinear x (excess Y) x ≤
      bilinear x (negative Y) x + bilinear x Y x + c * bilinear x (bonus Y) x := by
    simp only [bilinear,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    have hw := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (weaker h i j) (hx j)) (hx i)
    linarith only [hw]
  linarith only [ht,h.correction hx hc]

end Dual
end
end ErdosFaudreeOrdmanRectangle
