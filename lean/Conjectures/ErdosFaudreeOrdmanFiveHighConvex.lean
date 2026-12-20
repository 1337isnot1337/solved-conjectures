import Conjectures.ErdosFaudreeOrdmanFiveHighData

/-! Interpolation after clearing the endpoint denominators. For
nonnegative increasing concave functions F and G, the quantity
A n F + D G is concave while n decreases affinely to its minimum,
and is nondecreasing thereafter. -/

namespace ErdosFaudreeOrdmanRectangle.Five.High
noncomputable section

structure Curve (l : ℝ) (f : ℝ → ℝ) : Prop where
  nn : ∀ x, l ≤ x → 0 ≤ f x
  mono : ∀ x y, l ≤ x → x ≤ y → f x ≤ f y
  avg : ∀ x y u v, l ≤ x → l ≤ y → 0 ≤ u → 0 ≤ v → u+v=1 →
    u*f x + v*f y ≤ f (u*x+v*y)

variable {l : ℝ} {f g : ℝ → ℝ}

namespace Curve

theorem const (l : ℝ) {k : ℝ} (hk : 0 ≤ k) : Curve l (fun _ => k) := by
  refine ⟨fun _ _ => hk,fun _ _ _ _ => le_rfl,?_⟩
  intro x y u v _ _ _ _ he
  rw [← add_mul,he,one_mul]

theorem ident (hl : 0 ≤ l) : Curve l (fun x => x) :=
  ⟨fun _ h => hl.trans h,fun _ _ _ h => h,fun _ _ _ _ _ _ _ _ _ => le_rfl⟩

theorem minimum (a : Curve l f) (b : Curve l g) : Curve l (fun x => min (f x) (g x)) := by
  refine ⟨fun x hx => le_min (a.nn x hx) (b.nn x hx),fun x y hx hy =>
    min_le_min (a.mono x y hx hy) (b.mono x y hx hy),?_⟩
  intro x y u v hx hy hu hv he
  exact le_min ((add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hu)
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hv)).trans (a.avg x y u v hx hy hu hv he))
    ((add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) hu)
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hv)).trans (b.avg x y u v hx hy hu hv he))

theorem affine (a : Curve l f) {m b : ℝ} (hm : 0 ≤ m) (hn : ∀ x, l ≤ x → b ≤ m*f x) :
    Curve l (fun x => m*f x-b) := by
  refine ⟨fun x hx => sub_nonneg.mpr (hn x hx),fun x y hx hy =>
    sub_le_sub (mul_le_mul_of_nonneg_left (a.mono x y hx hy) hm) le_rfl,?_⟩
  intro x y u v hx hy hu hv he
  linarith only [mul_le_mul_of_nonneg_left (a.avg x y u v hx hy hu hv he) hm,congrArg (· * b) he]

private theorem mean {x y r s u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u*Real.sqrt (x*y) + v*Real.sqrt (r*s) ≤
      Real.sqrt ((u*x+v*r)*(u*y+v*s)) := by
  have e : Real.sqrt (x*y)*Real.sqrt (r*s) = Real.sqrt (x*s)*Real.sqrt (r*y) := by
    rw [← Real.sqrt_mul (mul_nonneg hx hy),← Real.sqrt_mul (mul_nonneg hx hs)]
    congr 1
    ring
  have cross : 2*Real.sqrt (x*y)*Real.sqrt (r*s) ≤ x*s+r*y := by
    linarith only [e,sq_nonneg (Real.sqrt (x*s)-Real.sqrt (r*y)),
      Real.sq_sqrt (mul_nonneg hx hs),Real.sq_sqrt (mul_nonneg hr hy)]
  apply Real.le_sqrt_of_sq_le
  rw [add_sq,mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg hx hy),Real.sq_sqrt (mul_nonneg hr hs)]
  linarith only [mul_le_mul_of_nonneg_left cross (mul_nonneg hu hv)]

theorem geom (a : Curve l f) (b : Curve l g) : Curve l (fun x => Real.sqrt (f x*g x)) := by
  refine ⟨fun _ _ => Real.sqrt_nonneg _,fun x y hx hy => Real.sqrt_le_sqrt
    (mul_le_mul (a.mono x y hx hy) (b.mono x y hx hy) (b.nn x hx) (a.nn y (hx.trans hy))),?_⟩
  intro x y u v hx hy hu hv he
  have k := a.avg x y u v hx hy hu hv he
  have j := b.avg x y u v hx hy hu hv he
  exact (mean (a.nn x hx) (b.nn x hx) (a.nn y hy) (b.nn y hy) hu hv).trans
    (Real.sqrt_le_sqrt (mul_le_mul k j
      (add_nonneg (mul_nonneg hu (b.nn x hx)) (mul_nonneg hv (b.nn y hy)))
      ((add_nonneg (mul_nonneg hu (a.nn x hx)) (mul_nonneg hv (a.nn y hy))).trans k)))

theorem root (a : Curve l f) : Curve l (fun x => Real.sqrt (f x)) := by
  simpa only [mul_one] using a.geom (const l zero_le_one)

theorem interpolate {s t A D z h : ℝ} (a : Curve l f) (b : Curve l g)
    (hp : 0 ≤ (s+t)/2) (ha : 0 ≤ A) (hd : 0 ≤ D)
    (le : l < finish s t) (hh : l ≤ h)
    (left : z ≤ A*pay s t l*f l + D*g l)
    (right : z ≤ A*pay s t (finish s t)*f (finish s t) + D*g (finish s t)) :
    z ≤ A*pay s t h*f h + D*g h := by
  let r := finish s t
  have er : pay s t r = (s+t)/2 := max_eq_left (by unfold r finish; linarith)
  rcases le_total r h with hi|hi
  · have eh : pay s t h = pay s t r := by
      rw [er]
      exact max_eq_left (by unfold r finish at hi; linarith)
    rw [eh]
    exact right.trans (add_le_add
      (mul_le_mul_of_nonneg_left (a.mono r h le.le hi) (mul_nonneg ha (hp.trans er.ge)))
      (mul_le_mul_of_nonneg_left (b.mono r h le.le hi) hd))
  let u := (r-h)/(r-l)
  let v := (h-l)/(r-l)
  have pp : 0 < r-l := sub_pos.mpr le
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hi) pp.le
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hh) pp.le
  have sum : u+v=1 := by unfold u v; field_simp; ring
  have loc : u*l+v*r=h := by unfold u v; field_simp; ring
  have af := a.avg l r u v le_rfl le.le hu hv sum
  have bg := b.avg l r u v le_rfl le.le hu hv sum
  rw [loc] at af bg
  have eh : u*pay s t l + v*pay s t r = pay s t h := by
    have cut (x : ℝ) (hx : x ≤ r) : pay s t x = 1+s+t-x :=
      max_eq_right (by unfold r finish at hx; linarith)
    rw [cut l le.le,cut r le_rfl,cut h hi]
    linarith only [loc,congrArg (· * (1+s+t)) sum]
  have diff : 0 ≤ pay s t l-pay s t r := by rw [er]; exact sub_nonneg.mpr (le_max_left _ _)
  have joint : u*(pay s t l*f l)+v*(pay s t r*f r) ≤ pay s t h*f h := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left af (hp.trans (le_max_left _ _)))
    rw [← eh]
    linarith only [mul_nonneg (mul_nonneg hu hv)
      (mul_nonneg diff (sub_nonneg.mpr (a.mono l r le_rfl le.le))),
      congrArg (· * (u*(pay s t l*f l)+v*(pay s t r*f r))) sum]
  change z ≤ A*pay s t r*f r + D*g r at right
  linarith only [mul_le_mul_of_nonneg_left left hu,mul_le_mul_of_nonneg_left right hv,
    mul_le_mul_of_nonneg_left joint ha,mul_le_mul_of_nonneg_left bg hd,congrArg (· * z) sum]

end Curve

end
end ErdosFaudreeOrdmanRectangle.Five.High
