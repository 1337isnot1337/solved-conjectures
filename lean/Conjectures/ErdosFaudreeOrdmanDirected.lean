import Conjectures.ErdosFaudreeOrdmanSelection

/-! Pairing the two directed charges on a high edge gives the
geometric-mean term in the packing estimate. -/

namespace ErdosFaudreeOrdmanRectangle.Packing
open Finset
open scoped Classical
noncomputable section

variable {I C D : Type} {S : C → Finset I} {Y : I → I → ℝ}

private theorem penalties (h : Dual S Y) {i j : I} (hw : 0 < excess Y i j) :
    excess Y i j ≤ negative Y i i ∧ excess Y i j ≤ negative Y j j ∧
      3 * excess Y i j ≤ negative Y i i + negative Y j j := by
  obtain ⟨c,hi,hj⟩ := high_meet h hw
  have hi' := h.high_pair (show meet S i i from ⟨c,hi,hi⟩) hw hw
  have hv : 0 < excess Y j i := by rw [excess_sym h j i]; exact hw
  have hj' := h.high_pair (show meet S j j from ⟨c,hj,hj⟩) hv hv
  rw [excess_sym h j i] at hj'
  refine ⟨by linarith,by linarith,?_⟩
  have hf (a : Fin 4) : ![i,i,j,j] a ∈ S c := by fin_cases a <;> assumption
  have four := h.profile (Fin 4) ![i,i,j,j] (fun a b _ => ⟨c,hf a,hf b⟩)
  simp [Fin.sum_univ_succ] at four
  have hp : 0 < 2*Y i j-1 := by simpa [excess] using hw
  rw [excess,max_eq_right hp.le]
  linarith [h.entry i j,h.sym i j,show -Y i i ≤ negative Y i i from le_max_right _ _,
    show -Y j j ≤ negative Y j j from le_max_right _ _]

private def efficiency (h m x w : ℝ) := (h*x+2*m)/(x*w+m)

private theorem efficiency_bound {h m x w : ℝ} (hx : 0 < x) (hw : 0 < w)
    (hm : 0 ≤ m) (hh : w ≤ h) :
    1 ≤ efficiency h m x w ∧ (efficiency h m x w < 2 → h ≤ efficiency h m x w * w) := by
  have hd := add_pos_of_pos_of_nonneg (mul_pos hx hw) hm
  constructor
  · rw [efficiency,le_div_iff₀ hd]
    linarith [mul_le_mul_of_nonneg_right hh hx.le]
  intro he
  have eq : efficiency h m x w * (x*w+m) = h*x+2*m := div_mul_cancel₀ _ hd.ne'
  exact le_of_mul_le_mul_right
    (by linarith [mul_le_mul_of_nonneg_right he.le hm] : h*x ≤ efficiency h m x w*w*x) hx

private theorem efficiency_product {a b m n x y w : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hw : 0 < w) (hm : 0 ≤ m) (hn : 0 ≤ n) (ha : w ≤ a) (hb : w ≤ b)
    (hs : 3*w ≤ a+b) : 2 ≤ efficiency a m x w * efficiency b n y w := by
  obtain ⟨hf,hf'⟩ := efficiency_bound hx hw hm ha
  obtain ⟨hg,hg'⟩ := efficiency_bound hy hw hn hb
  rcases le_or_gt 2 (efficiency a m x w) with h|h
  · exact h.trans (le_mul_of_one_le_right (by linarith) hg)
  rcases le_or_gt 2 (efficiency b n y w) with k|k
  · exact k.trans (le_mul_of_one_le_left (by linarith) hf)
  have hl : 3 ≤ efficiency a m x w + efficiency b n y w := by
    apply le_of_mul_le_mul_right _ hw
    rw [add_mul]
    exact hs.trans (add_le_add (hf' h) (hg' k))
  nlinarith [mul_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr hg)]

private theorem combine {a b m n x y w u v : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hw : 0 < w) (hm : 0 ≤ m) (hn : 0 ≤ n) (ha : w ≤ a) (hb : w ≤ b)
    (hs : 3*w ≤ a+b) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    2 * (Real.sqrt 2 * (x*(y*(w*Real.sqrt (u*v))))) ≤
      x*(a*x+2*m)*(u*(y*w/(y*w+n))) + y*(b*y+2*n)*(v*(x*w/(x*w+m))) := by
  let F := x*(a*x+2*m)*(u*(y*w/(y*w+n)))
  let G := y*(b*y+2*n)*(v*(x*w/(x*w+m)))
  let z := Real.sqrt 2 * (x*(y*(w*Real.sqrt (u*v))))
  have hf : 0 ≤ F := by have := hw.trans_le ha; unfold F; positivity
  have hg : 0 ≤ G := by have := hw.trans_le hb; unfold G; positivity
  have he : z^2 ≤ F*G := by
    calc
      z^2 = 2 * ((x*y*w)^2*(u*v)) := by
        simp only [z,mul_pow,Real.sq_sqrt (mul_nonneg hu hv),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
        ring
      _ ≤ (efficiency a m x w * efficiency b n y w) * ((x*y*w)^2*(u*v)) :=
        mul_le_mul_of_nonneg_right (efficiency_product hx hy hw hm hn ha hb hs) (by positivity)
      _ = F*G := by unfold efficiency F G; ring
  change 2*z ≤ F+G
  nlinarith [sq_nonneg (F-G)]

variable [Fintype I] [Fintype D] {v : I → D → ℝ} {L : I → I → ℝ} {H x : I → ℝ} {τ : ℝ}

def expense (Y : I → I → ℝ) (x : I → ℝ) (i : I) :=
  x i * (negative Y i i * x i + 2 * off Y x i)

theorem expense_nn (Y : I → I → ℝ) (hx : ∀ i, 0 < x i) (i : I) : 0 ≤ expense Y x i :=
  mul_nonneg (hx i).le (add_nonneg (mul_nonneg (negative_nn _ _ _) (hx i).le)
    (mul_nonneg (by norm_num) (off_nn _ hx _)))

def charge (Y L : I → I → ℝ) (x : I → ℝ) (i j : I) :=
  expense Y x i * (L i j * share Y x i j)

def rootPrice (L : I → I → ℝ) (i j : I) := Real.sqrt (L i j * L j i)

theorem Data.paired (a : Data S v L H τ) (h : Dual S Y) (hx : ∀ i, 0 < x i) (i j : I) :
    2 * (Real.sqrt 2 * (x i * (x j * (excess Y i j * rootPrice L i j)))) ≤
      charge Y L x i j + charge Y L x j i := by
  unfold charge expense share rootPrice
  rw [excess_sym h j i]
  rcases (excess_nn Y i j).eq_or_lt with hz|hw
  · simp [← hz]
  obtain ⟨hi,hj,hs⟩ := penalties h hw
  exact combine (hx i) (hx j) hw (off_nn Y hx i) (off_nn Y hx j) hi hj hs (a.price i j) (a.price j i)

theorem Data.directed (a : Data S v L H τ) (h : Dual S Y) (hx : ∀ i, 0 < x i) :
    Real.sqrt 2 * bilinear x (fun i j => excess Y i j * rootPrice L i j) x ≤
      ∑ i, expense Y x i * H i := by
  have hp : 2 * (Real.sqrt 2 * bilinear x (fun i j => excess Y i j * rootPrice L i j) x) ≤
      ∑ i, ∑ j, (charge Y L x i j + charge Y L x j i) := by
    simp only [bilinear,mul_sum]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => a.paired h hx i j
  have hf : ∑ i, ∑ j, charge Y L x j i = ∑ i, ∑ j, charge Y L x i j := sum_comm
  simp only [sum_add_distrib,hf] at hp
  have he : ∑ i, ∑ j, charge Y L x i j ≤ ∑ i, expense Y x i * H i := by
    refine sum_le_sum fun i _ => ?_
    unfold charge
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (a.select h hx i) (expense_nn Y hx i)
  linarith

end
end ErdosFaudreeOrdmanRectangle.Packing
