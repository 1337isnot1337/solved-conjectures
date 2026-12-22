import Conjectures.ErdosFaudreeOrdmanMasks
import Conjectures.ErdosFaudreeOrdmanArms

/-! For two labels, the empty mask contributes nothing. The two
singletons never interact, leaving two terms covered by the same
arm inequality. The estimate needed here is 1/28 before division
by the cover number. -/

namespace ErdosFaudreeOrdmanRectangle.Two
open Finset Lift
open scoped Classical
noncomputable section

theorem mixed {I C : Type} {S : C → Finset I} {Y : I → I → ℝ}
    (d : Dual S Y) {i j : I} (h : meet S i j) : Arm (-Y i i) (-Y j j) (Y i j) := by
  obtain ⟨c,hi,hj⟩ := h
  intro a b
  let f : Fin a ⊕ Fin b → I := Sum.elim (fun _ => i) (fun _ => j)
  have mem (x) : f x ∈ S c := by cases x; exact hi; exact hj
  have p := d.profile _ f (fun u v _ => ⟨c,mem u,mem v⟩)
  simp only [Fintype.sum_sum_type,f,Sum.elim_inl,Sum.elim_inr,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,d.sym j i] at p
  linarith

abbrev Mask := Finset (Fin 2)

private theorem four (f : Mask → ℝ) :
    ∑ i, f i = f ∅ + (f {0} + (f {1} + f {0,1})) := by
  have h : (univ : Finset Mask) = {∅,{0},{1},{0,1}} := by decide
  rw [h,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton]

theorem two_bound (x : Mask → ℝ) (hx : ∀ i, 0 ≤ x i) (sum : ∑ i, x i = 1)
    (Y : Mask → Mask → ℝ) (d : Dual (masks 2) Y) :
    bilinear x Y x / 2 ≤ 1/28 := by
  let c : Mask := {0,1}
  let a : Mask := {0}
  let b : Mask := {1}
  have ca : meet (masks 2) c a := ⟨0,by simp [masks,c],by simp [masks,a]⟩
  have cb : meet (masks 2) c b := ⟨1,by simp [masks,c],by simp [masks,b]⟩
  have za (i : Mask) : Y ∅ i = 0 := by
    by_contra nz
    obtain ⟨k,h,_⟩ := d.present _ _ nz
    simp [masks] at h
  have zb (i : Mask) : Y i ∅ = 0 := (d.sym _ _).trans (za i)
  have ab : Y a b = 0 := by
    by_contra nz
    obtain ⟨k,h,k'⟩ := d.present _ _ nz
    simp [masks,a] at h
    simp [masks,b,h] at k'
  have pa := arm (mixed d ca) (neg_nonneg.mpr (d.diagonal c))
    (neg_nonneg.mpr (d.diagonal a)) (hx c) (hx a)
  have pb := arm (mixed d cb) (neg_nonneg.mpr (d.diagonal c))
    (neg_nonneg.mpr (d.diagonal b)) (hx c) (hx b)
  have mass : x a + x b + x c ≤ 1 := by
    rw [four] at sum
    unfold a b c
    linarith [hx ∅]
  have sq : (x a + x b + x c)^2 ≤ 1 := by
    exact pow_le_one₀ (add_nonneg (add_nonneg (hx _) (hx _)) (hx _)) mass
  have ha := d.sym a c
  have hb := d.sym b c
  have ba := (d.sym b a).trans ab
  unfold a b c at *
  simp only [bilinear,four,za,zb,ab,ba,ha,hb,mul_zero,zero_add,add_zero]
  linarith only [pa,pb,sq,sq_nonneg (4*(x {0} + x {1} + x {0,1}) - 7*x {0,1})]

end
end ErdosFaudreeOrdmanRectangle.Two
