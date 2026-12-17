import Conjectures.NonpowerWordResidualHits

/-! Sum the three types of hits and include the unchanged half of the
transition. At separated ranks the result gains a fixed positive amount
independent of the cutoff used for the count. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {m x y : Parts} {k : ℕ} {t δ : ℝ} {F G : RankTest}

theorem Controls.inside_bound (h : Controls k t F G) (hm : Matched m x y)
    (ht : 0 < t) (ht' : t ≤ 1) (hd : 4*t ≤ δ) :
    inside F m x - inside G m y ≤
      x.sum^2 * (2 * baseCount k x y - (F (orderedParts (m+x)) - G (orderedParts (m+y)))) +
      2*x.sum*(countError k x + countError k y) - x.sum * rowSaving δ t m x y := by
  have hu := hit_pair_le hm.left hm.right hm.equal
    (f := fun a => insideRow F m x a - x.sum * shortfall k a)
    (g := fun b => insideRow G m y b + y.sum * shortfall k b)
    (c := x.sum * (2 * baseCount k x y - (F (orderedParts (m+x)) - G (orderedParts (m+y)))) +
      (countError k x + countError k y) - rowSaving δ t m x y)
    (fun _ ha _ hb => h.inside_row hm ht ht' hd ha hb)
  rw [hit_sub,hit_add,hit_scale,hit_scale,← hm.equal] at hu
  unfold inside countError
  unfold countError at hu
  linarith only [hu]

theorem lazy_algebra {d u w B E S L J H R : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hw : w+u = 1) (hd : d ≤ B)
    (hJ : J ≤ w^2 * B) (hH : H ≤ w*(u*B+E))
    (hR : R ≤ u^2*(2*B-d) + 2*u*E - u*S)
    (hl : 2*L ≤ u*S) :
    d + (J + 2*H + R) ≤ 2*(B + E - L) := by
  have he := mul_nonneg (show 0 ≤ 1-u^2 by nlinarith) (sub_nonneg.mpr hd)
  have h : w = 1-u := by linarith
  subst w
  linarith only [he,hJ,hH,hR,hl]

theorem Controls.lazy_bound (h : Controls k t F G) (hm : Matched m x y)
    (ht : 0 < t) (ht' : t ≤ 1) (hd : 4*t ≤ δ) :
    lazyTest F (orderedParts (m+x)) - lazyTest G (orderedParts (m+y)) ≤
      countCost k t x y + tailError k (orderedParts (m+x)) + tailError k (orderedParts (m+y)) -
        comparisonLoss δ (t^4) (orderedParts (m+x)) (orderedParts (m+y)) := by
  have hs := hm.saving_total ht ht' hd
  rw [← mul_add] at hs
  have hl := lazy_algebra hm.left.mass hm.mass_bound hm.total (h.base hm) (h.common_bound hm)
    (h.cross_bound hm) (h.inside_bound hm ht ht' hd) hs
  have hx := residual_countError hm.common hm.left hm.left_unit k
  have hy := residual_countError hm.common hm.right hm.symm.left_unit k
  rw [lazyTest_apply,lazyTest_apply,← partsKernel_eq F (hm.common.add hm.left) hm.left_unit,
    ← partsKernel_eq G (hm.common.add hm.right) hm.symm.left_unit,
    parts_blocks,parts_blocks,countCost]
  linarith only [hl,hx,hy,countError_nonneg k hm.left,countError_nonneg k hm.right]


end
end FerayNonpower
