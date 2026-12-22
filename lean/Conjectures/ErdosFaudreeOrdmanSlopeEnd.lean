import Conjectures.ErdosFaudreeOrdmanSlopeLists
import Conjectures.ErdosFaudreeOrdmanSlopeSmall
import Conjectures.ErdosFaudreeOrdmanSlopeMiddle
import Conjectures.ErdosFaudreeOrdmanSlopeLarge

/-! Slope two for arbitrary nonnegative masses supported on a clique. -/

namespace ErdosFaudreeOrdmanRectangle
open Finset Matching
open scoped Classical
noncomputable section

variable {I C : Type} [Fintype I] {S : C → Finset I} {Y p : I → I → ℝ}
    {s : Finset I} {x r : I → ℝ} {i j k l : I}

namespace Slope

theorem plan (A : ℝ) : Plan A := by
  rcases le_total A (47/50) with lo|lo
  · exact small_plan lo
  rcases le_total A 4 with hi|hi
  · exact middle_plan lo hi
  exact large_plan hi

private theorem side_bound (h : Dual S Y) (cl : Clique S s)
    (hm : MatchingLaw s (weight Y) p r) (he : 0 < p i j) (hf : 0 < p k l) :
    row (weight Y) r i j ≤ deficit Y i j k l + (2*μ+2*ν)*(-row Y r i j) +
      2*ν*(-row Y r k l) + (-bilinear r Y r) + κ := by
  rw [row,← amount_rate hm.rest,← amount_rate hm.rest]
  have tests := test h cl hm he hf
  rcases le_total (amount Y r j) (amount Y r i) with hle|hle
  · exact (plan _).apply (amount_nn hm.rest _ _) hle (rate_nn hm.rest _ _) (rate_nn hm.rest _ _)
      (rate_sum hm he) (cap h _ _) (fun _ _ _ r => tests.bound r)
  rw [add_comm (amount Y r i * _)]
  have limit' := rate_sum hm he
  rw [add_comm] at limit'
  apply (plan _).apply (amount_nn hm.rest _ _) hle (rate_nn hm.rest _ _) (rate_nn hm.rest _ _)
    limit' (cap h _ _)
  intro F D E r
  rw [add_comm ((κ+rate Y _ j) * _)]
  exact tests.bound r

def improved (Y : I → I → ℝ) (i j : I) := Y i j + weight Y i j / 2

private theorem row_improved (Y : I → I → ℝ) (r : I → ℝ) (i j : I) :
    row (improved Y) r i j = row Y r i j + row (weight Y) r i j/2 := by
  have eq (k : I) : mass (improved Y) r k = mass Y r k + mass (weight Y) r k / 2 := by
    simp only [mass,improved,add_mul,sum_add_distrib,div_mul_eq_mul_div,sum_div]
  rw [row,eq,eq,row,row]
  ring

private theorem form (Y : I → I → ℝ) (x : I → ℝ) :
    bilinear x (improved Y) x = bilinear x Y x + bilinear x (weight Y) x / 2 := by
  simp only [bilinear,improved,mul_add,mul_sum,sum_div,← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

private theorem matched (h : Dual S Y) (cl : Clique S s) (hm : MatchingLaw s (weight Y) p r) :
    bilinear (sites p + r) (improved Y) (sites p + r) ≤ 0 := by
  apply hm.average (fun i j => by rw [improved,improved,h.sym i j,sym h])
  intro i j k l he hf
  have eq : between (improved Y) i j k l =
      between Y i j k l + between (weight Y) i j k l / 2 := by
    unfold between improved
    ring
  rw [eq,row_improved,row_improved,form,off_support hm.rest.nn hm.zero]
  have e := side_bound h cl hm he hf
  have f := side_bound h cl hm hf he
  have pair := hm.swap i j k l he hf
  rw [value (hm.edge _ _ he).2.2,value (hm.edge _ _ hf).2.2] at pair
  have flip : between Y k l i j = between Y i j k l := by
    rw [between,between,h.sym k i,h.sym k j,h.sym l i,h.sym l j]
    ring
  unfold deficit at e f
  rw [flip] at f
  unfold μ ν at e f
  linarith only [e,f,pair]

private theorem unit_bound (h : Dual S Y) (cl : Clique S s) (hx : Law s x) :
    bilinear x (improved Y) x ≤ 0 := by
  by_cases hz : bilinear x (weight Y) x = 0
  · rw [form,hz,zero_div,add_zero]
    exact hx.toOn.nonpos h cl
  obtain ⟨q,t,a,hm,ha,hs⟩ := matching h cl hx hz
  have hb := matched h cl hm
  rw [← hs,bscale,bscale'] at hb
  exact nonpos_of_mul_nonpos_right (nonpos_of_mul_nonpos_right hb ha) ha

theorem bound (h : Dual S Y) (hx : ∀ i, 0 ≤ x i)
    (hc : ∀ i j, 0 < x i → 0 < x j → meet S i j) :
    bilinear x (improved Y) x ≤ 0 := by
  let t := univ.filter fun i => 0 < x i
  have cl : Clique S t :=
    fun i hi j hj => hc i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have hv : On t x := ⟨hx,fun i hi => mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hm : bilinear (Matching.norm x) (improved Y) (Matching.norm x) ≤ 0 := by
    rcases hv.norm_law with hu|hz
    · exact unit_bound h cl hu
    simp [hz,bilinear]
  have hh := mul_nonpos_of_nonneg_of_nonpos hv.total
    (mul_nonpos_of_nonneg_of_nonpos hv.total hm)
  rwa [← bscale',← bscale,hv.recover] at hh

end Slope

namespace Dual

theorem slope_exact (h : Dual S Y) (hx : ∀ i, 0 ≤ x i)
    (hc : ∀ i j, 0 < x i → 0 < x j → meet S i j) :
    bilinear x (fun i j => Y i j + max 0 (Y i j - (2-Real.sqrt 2))) x ≤ 0 := by
  have eq : (fun i j => Y i j + max 0 (Y i j - (2-Real.sqrt 2))) = Slope.improved Y := by
    funext i j
    rw [Slope.improved,Slope.weight]
    have k : Slope.κ = 3-2*Real.sqrt 2 := by
      unfold Slope.κ
      have h' := c_eq
      unfold c at h' ⊢
      linarith
    rw [k]
    rcases le_total 0 (Y i j-(2-Real.sqrt 2)) with he|he
    · rw [max_eq_right he,max_eq_right (by linarith)]
      ring
    rw [max_eq_left he,max_eq_left (by linarith)]
    ring
  rw [eq]
  exact Slope.bound h hx hc

theorem slope_two (h : Dual S Y) (hx : ∀ i, 0 ≤ x i)
    (hc : ∀ i j, 0 < x i → 0 < x j → meet S i j) :
    bilinear x (fun i j => Y i j + max 0 (Y i j - 5858/10000)) x ≤ 0 := by
  have hs : 2-Real.sqrt 2 ≤ 5858/10000 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  refine le_trans ?_ (h.slope_exact hx hc)
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (add_le_add le_rfl (max_le_max le_rfl (sub_le_sub_left hs _)))
      (hx j)) (hx i)

end Dual
end
end ErdosFaudreeOrdmanRectangle
