import Conjectures.ErdosFaudreeOrdmanSlopeExchange
import Conjectures.ErdosFaudreeOrdmanSlopeScales

/-! Combine the three list bounds at one matching edge. The second edge
is fixed here, so no uniform choice of scales across edges is needed. -/

namespace ErdosFaudreeOrdmanRectangle.Slope
open Finset Matching
noncomputable section

structure Tests (A b d e W P f g M : ℝ) : Prop where
  pair : 0 ≤ P
  rem : 0 ≤ M
  one : ∀ t, 0 < t → reward A b d e t ≤ 2*t*f + t^2*M + (limit-W)
  two : ∀ v, 0 < v → reward A b d e v ≤ 2*P + 2*v*(f+g) + v^2*M
  zero : ∀ w, 0 < w → reward A b d e w ≤ 2 + w^2*M

variable {A b d e W P f g M D E : ℝ} {F : ℝ → ℝ}

theorem Tests.bound (q : Tests A b d e W P f g M) (r : Rule F D E) :
    (κ+d)*F A + (κ+e)*F b - D - E*(limit-W) ≤
      P+(2*μ+2*ν)*f+2*ν*g+M := by
  induction r with
  | @atom t v w z ht hv hw hz budget =>
    have vp : 0 < v := lt_of_lt_of_le (by linarith [ν_pos]) hv
    have first := mul_le_mul_of_nonneg_left (q.one t ht) (div_nonneg μ_pos.le ht.le)
    have second := mul_le_mul_of_nonneg_left (q.two v vp) (div_nonneg ν_pos.le vp.le)
    have third := mul_le_mul_of_nonneg_left (q.zero w hw) (div_nonneg hz (sq_nonneg w))
    rw [show μ/t*(2*t*f+t^2*M+(limit-W)) = 2*μ*f + μ*t*M + μ/t*(limit-W) by
      field_simp] at first
    rw [show ν/v*(2*P+2*v*(f+g)+v^2*M) = 2*ν/v*P + 2*ν*(f+g) + ν*v*M by
      field_simp] at second
    rw [show z/w^2*(2+w^2*M) = 2*z/w^2 + z*M by field_simp] at third
    have pay := mul_le_of_le_one_left q.pair ((div_le_one vp).mpr hv)
    have rem := mul_le_of_le_one_left q.rem budget
    unfold reward at first second third
    unfold scale
    linarith only [first,second,third,pay,rem]
  | @mix H H' a b a' b' u v _ _ hu hv huv i j =>
    linarith only [mul_le_mul_of_nonneg_left i hu,mul_le_mul_of_nonneg_left j hv,
      congrArg (· * (P+(2*μ+2*ν)*f+2*ν*g+M)) huv]

variable {I C : Type} [Fintype I] {S : C → Finset I} {Y p : I → I → ℝ}
    {s : Finset I} {r : I → ℝ} {i j k l : I}

def deficit (Y : I → I → ℝ) (i j k l : I) :=
  1-Y i j-Y k l-between Y i j k l

private theorem row_scale (Y : I → I → ℝ) (r : I → ℝ) (i j : I) (t : ℝ) :
    row Y (t • r) i j = t * row Y r i j := by
  simp only [row,mass,Pi.smul_apply,smul_eq_mul,mul_left_comm (Y _ _) t,← mul_sum,mul_add]

theorem test (h : Dual S Y) (cl : Clique S s) (hm : MatchingLaw s (weight Y) p r)
    (he : 0 < p i j) (hf : 0 < p k l) :
    Tests (amount Y r i) (amount Y r j) (rate Y r i) (rate Y r j) (weight Y i j)
      (deficit Y i j k l) (-row Y r i j) (-row Y r k l) (-bilinear r Y r) := by
  obtain ⟨hi,hj,hij⟩ := hm.edge _ _ he
  obtain ⟨hk,hl,_⟩ := hm.edge _ _ hf
  refine ⟨?_,neg_nonneg.mpr (hm.rest.nonpos h cl),?_,?_,?_⟩
  · unfold deficit
    linarith only [four_types h cl hi hj hk hl]
  · intro t ht
    have first := one_edge h (lists h cl hm he ht.le) hi hj
    rw [row_scale,bscale,bscale'] at first
    rw [value hij,limit]
    linarith only [first]
  · intro v hv
    have second := two_edges h (lists h cl hm he hv.le) hi hj hk hl
    rw [row_scale,row_scale,bscale,bscale'] at second
    unfold deficit
    linarith only [second]
  intro w hw
  have third := (lists h cl hm he hw.le).empty
  rw [bscale,bscale'] at third
  linarith only [third]

end
end ErdosFaudreeOrdmanRectangle.Slope
