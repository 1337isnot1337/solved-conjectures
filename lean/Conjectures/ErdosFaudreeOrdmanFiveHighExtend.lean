import Conjectures.ErdosFaudreeOrdmanFiveHighConvex
import Conjectures.ErdosFaudreeOrdmanFiveHighBase

/-! Clear the denominators in the high-neighbor comparison. For
H = min h (1+s), multiply each value and slack by H in the small
case, and by its square root otherwise. The resulting value is
constant and the resulting slack is increasing and concave. -/

namespace ErdosFaudreeOrdmanRectangle.Five.High
noncomputable section

private def weight (s : ℝ) (a : Shape) (h : ℝ) :=
  if a = .small then min h (1+s) else Real.sqrt (min h (1+s))

private def constant (s R : ℝ) (a : Shape) :=
  if a = .small then R^2 else R*Real.sqrt (1+s)

private def room (s R : ℝ) (a : Shape) (h : ℝ) :=
  slack s R h a * weight s a h

variable {s R t T A D h l : ℝ} {a b : Shape}

private theorem weight_pos (gs : Good s R) (a : Shape) (hs : s ≤ h) :
    0 < weight s a h := by
  unfold weight
  split
  · exact gs.cap hs
  exact Real.sqrt_pos.mpr (gs.cap hs)

private theorem weight_curve (gs : Good s R) (a : Shape) (hs : s ≤ l) :
    Curve l (weight s a) := by
  have h₁ := (Curve.ident (gs.param.le.trans hs)).minimum
    (Curve.const l (by linarith only [gs.param] : 0 ≤ 1+s))
  cases a
  · exact h₁
  · exact h₁.root
  exact h₁.root

private theorem clear_big (gs : Good s R) (hs : s ≤ h) :
    big s R h * Real.sqrt (min h (1+s)) = R*Real.sqrt (1+s) := by
  have hc := gs.cap hs
  rw [big,mul_assoc,← Real.sqrt_mul' _ hc.le,div_mul_cancel₀ _ hc.ne']

private theorem clear_value (gs : Good s R) (a : Shape) (hs : s ≤ h) :
    value s R h a * weight s a h = constant s R a := by
  unfold value weight constant
  split
  · exact div_mul_cancel₀ _ (gs.cap hs).ne'
  exact clear_big gs hs

private theorem extra_bound (gs : Good s R) (hs : s ≤ h) (hl : lower s ≤ h)
    (ha : R ≤ lower s) : big s R h ≤ Real.sqrt ((1+s)*lower s) := by
  apply Real.le_sqrt_of_sq_le
  rw [gs.big_sq hs,mul_comm (1+s)]
  apply mul_le_mul_of_nonneg_right _ (by linarith only [gs.param])
  apply (div_le_iff₀ (gs.cap hs)).mpr
  rw [sq]
  exact mul_le_mul ha (le_min (ha.trans hl) (by unfold lower at ha; linarith only [ha,gs.param]))
    gs.pos.le (gs.pos.le.trans ha)

private theorem restrict {f g : ℝ → ℝ} (h : Curve l f) (e : ∀ x, l ≤ x → g x = f x) :
    Curve l g := by
  refine ⟨fun x hx => (e x hx).symm ▸ h.nn x hx,?_,?_⟩
  · intro x y hx hy
    rw [e x hx,e y (hx.trans hy)]
    exact h.mono x y hx hy
  intro x y u v hx hy hu hv he
  have hz : l ≤ u*x+v*y := by
    linarith only [congrArg (· * l) he,mul_le_mul_of_nonneg_left hx hu,
      mul_le_mul_of_nonneg_left hy hv]
  rw [e x hx,e y hy,e _ hz]
  exact h.avg x y u v hx hy hu hv he

private theorem rooms (gs : Good s R) (hs : s ≤ l) (hl : lower s ≤ l)
    (ha : valid s R a) : Curve l (room s R a) := by
  have hc (m : ℝ) (hm : 0 ≤ m) (bound : ∀ x, l ≤ x → big s R x ≤ m) :
      Curve l (fun x => m * Real.sqrt (min x (1+s)) - R*Real.sqrt (1+s)) := by
    refine (weight_curve gs .big hs).affine hm ?_
    intro x hx
    rw [← clear_big gs (hs.trans hx)]
    exact mul_le_mul_of_nonneg_right (bound x hx) (Real.sqrt_nonneg _)
  cases a with
  | small =>
    apply restrict (Curve.const l (le_refl (0:ℝ)))
    intro x _
    simp [room,slack]
  | big =>
    apply restrict ((hc (1+s) (by linarith only [gs.param])
      (fun x hx => gs.big_le (hs.trans hx))).minimum
      (Curve.const l (show 0 ≤ 3/2*(R*Real.sqrt (1+s)) by have := gs.pos; positivity)))
    intro x hx
    simp only [room,slack,weight,reduceCtorEq,ite_false,
      min_mul_of_nonneg _ _ (Real.sqrt_nonneg _),sub_mul,
      mul_assoc (3/2:ℝ),clear_big gs (hs.trans hx)]
  | extra =>
    apply restrict (hc _ (Real.sqrt_nonneg _) fun x hx =>
      extra_bound gs (hs.trans hx) (hl.trans hx) (ha rfl))
    intro x hx
    simp only [room,slack,weight,reduceCtorEq,ite_false,sub_mul,clear_big gs (hs.trans hx)]

private theorem scale_roots {x y c d : ℝ} (hc : 0 < c) (hd : 0 < d) (hx : 0 ≤ x*c) :
    Real.sqrt x*Real.sqrt y*Real.sqrt (c*d) = Real.sqrt ((x*c)*(y*d)) := by
  rw [Real.sqrt_mul hx,Real.sqrt_mul' x hc.le,Real.sqrt_mul' y hd.le,Real.sqrt_mul hc.le]
  ring

private theorem equiv_check (gs : Good s R) (gt : Good t T) (ha : valid s R a)
    (hh : start s t ≤ h) :
    check s R t T A D h a b ↔
      Real.sqrt (constant s R a * constant t T b) ≤
        A*pay s t h*Real.sqrt (weight s a h * weight t b h) +
        D*Real.sqrt (room s R a h * room t T b h) := by
  have sl : s ≤ start s t := (le_max_left _ _).trans (le_max_left _ _)
  have short : lower s ≤ start s t := (le_max_right _ _).trans (le_max_left _ _)
  have tl : t ≤ start s t := (le_max_left _ _).trans (le_max_right _ _)
  have ws := weight_pos gs a (sl.trans hh)
  have wt := weight_pos gt b (tl.trans hh)
  have cp : 0 ≤ value s R h a * weight s a h := by
    rw [clear_value gs a (sl.trans hh)]
    have := gs.pos
    unfold constant
    split <;> positivity
  have rp := (rooms gs sl short ha).nn h hh
  rw [check,fits,← mul_le_mul_iff_left₀ (Real.sqrt_pos.mpr (mul_pos ws wt)),add_mul,
    mul_assoc D,scale_roots ws wt cp,scale_roots ws wt rp,
    clear_value gs a (sl.trans hh),clear_value gt b (tl.trans hh)]
  rfl

theorem extend (gs : Good s R) (gt : Good t T) (ha : valid s R a) (hb : valid t T b)
    (pa : 0 ≤ A) (pd : 0 ≤ D) (hh : start s t ≤ h)
    (left : check s R t T A D (start s t) a b)
    (right : check s R t T A D (finish s t) a b) : check s R t T A D h a b := by
  have sl : s ≤ start s t := (le_max_left _ _).trans (le_max_left _ _)
  have lo : lower s ≤ start s t := (le_max_right _ _).trans (le_max_left _ _)
  have tl : t ≤ start s t := (le_max_left _ _).trans (le_max_right _ _)
  have lt : lower t ≤ start s t := (le_max_right _ _).trans (le_max_right _ _)
  have gap : start s t < finish s t := by
    unfold start lower finish
    simp only [max_lt_iff]
    refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [gs.param,gt.param,gs.hi,gt.hi]
  apply (equiv_check gs gt ha hh).mpr
  exact ((weight_curve gs a sl).geom (weight_curve gt b tl)).interpolate
    ((rooms gs sl lo ha).geom (rooms gt tl lt hb))
    (by linarith only [gs.param,gt.param]) pa pd gap hh
    ((equiv_check gs gt ha le_rfl).mp left) ((equiv_check gs gt ha gap.le).mp right)

end
end ErdosFaudreeOrdmanRectangle.Five.High
