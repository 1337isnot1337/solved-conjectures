import HookPathBudget

/-! # Finding enough disjoint paths by choosing two side lengths -/

namespace HookAudit.Gaps
open Finset

variable {a w q r s : ℕ} {A B : ℕ → ℕ}

structure Dimensions (a w q : ℕ) : Prop where
  ne : a ≤ w
  cut : w ≤ q
  core : 5*q < a*w
  high : 501 ≤ a*w + 2*q

def Sides (a w q : ℕ) (A B : ℕ → ℕ) :=
  ∃ r s, r < a ∧ s < w ∧ B 0 < r ∧ A 0 < s ∧
    A r+B s+2*(A 0+B 0)+4 ≤ r+s ∧
    2*(A r+B s+A 0+B 0)+5 ≤ q

private theorem bounds (d : Dimensions a w q) :
    6 ≤ a ∧ 19 ≤ w ∧ 38 ≤ a+w ∧ 359 ≤ a*w := by
  obtain ⟨ne,cut,core,high⟩ := d
  have big : 359 ≤ a*w := by omega
  have l : 6 ≤ a := by
    by_contra! h
    have := Nat.mul_le_mul (show a ≤ 5 by omega) cut
    omega
  have h : 19 ≤ w := by
    by_contra! h
    have := Nat.mul_le_mul (ne.trans (show w ≤ 18 by omega)) (show w ≤ 18 by omega)
    omega
  have both : 38 ≤ a+w := by
    by_contra! h
    have b := Nat.mul_le_mul (show a+w ≤ 37 by omega) (show a+w ≤ 37 by omega)
    nlinarith [two_mul_le_add_sq a w]
  exact ⟨l,h,both,big⟩

private theorem gain {x y : ℕ} (base : a*x ≤ 3*q)
    (factor : y*q ≤ a*w) (pos : 0 < a) :
    y*x ≤ 3*w := by
  apply Nat.le_of_mul_le_mul_left _ pos
  nlinarith [Nat.mul_le_mul_left y base]

private theorem scale {x y : ℕ} (b : a*x ≤ y) {a' : ℕ} (h : a' ≤ a) :
    a'*x ≤ y := (Nat.mul_le_mul_right x h).trans b

private theorem sides_small (d : Dimensions a w q)
    (ma : Profile a q A) (mw : Profile w q B)
    (short : a ≤ 8) : Sides a w q A B := by
  obtain ⟨la,lw,_,area⟩ := bounds d
  obtain ⟨ne,cut,core,high⟩ := d
  have h := Nat.mul_le_mul_right w short
  have lower : 51 ≤ q := by omega
  let r := a/2
  let s := 17*w/20
  have er := ma.bottom (by omega)
  have fs := mw.bottom (by omega)
  have ep : 5*A 0 < w := by
    by_contra! no
    nlinarith [Nat.mul_le_mul_left a no]
  have fp : 5*B 0 < a := by
    by_contra! no
    nlinarith [Nat.mul_le_mul_left w no]
  have ar := ma.third (by omega) (show 3*r ≤ 2*a by unfold r; omega)
  have br := mw.late (by omega) (show 20*s ≤ 17*w by unfold s; omega)
  have left := gain ar core.le (by omega)
  have right : 3*(B s+2*B 0) ≤ 4*a := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < w by omega)
    nlinarith only [core,br]
  have hr := ma.half (by omega) (show 2*r ≤ a by unfold r; omega)
  have hd : 2*r ≤ a ∧ a ≤ 2*r+1 := by unfold r; omega
  have hl : 20*s ≤ 17*w ∧ 17*w ≤ 20*s+19 := by unfold s; omega
  refine ⟨r,s,by omega,by omega,by omega,by omega,by omega,?_⟩
  rcases (show a = 6 ∨ a = 7 ∨ a = 8 by omega) with e|e|e
  · subst a
    have := scale br (show 180 ≤ 3*w by omega)
    omega
  · subst a
    have := scale br (show 156 ≤ 3*w by omega)
    omega
  subst a
  have := scale br (show 135 ≤ 3*w by omega)
  omega

private theorem sides_fat (d : Dimensions a w q)
    (ma : Profile a q A) (mw : Profile w q B)
    (big : 9 ≤ a) : Sides a w q A B := by
  obtain ⟨la,lw,total,area⟩ := bounds d
  obtain ⟨ne,cut,core,high⟩ := d
  let r := if a ≤ 11 then a/2 else 2*a/3
  have smallW (h : a ≤ 11) : 33 ≤ w := by
    have := Nat.mul_le_mul_right w h
    omega
  have medW (h : a ≤ 15) : 24 ≤ w := by
    have := Nat.mul_le_mul_right w h
    omega
  have er := ma.bottom (by omega)
  have fs := mw.bottom (by omega)
  have ep : 5*A 0 < w := by
    by_contra! no
    nlinarith only [Nat.mul_le_mul_left a no,core,er]
  have fp : 5*B 0 < a := by
    by_contra! no
    nlinarith only [Nat.mul_le_mul_left w no,core,fs]
  have rl : (a ≤ 11 ∧ 2*r ≤ a ∧ a ≤ 2*r+1) ∨
      (12 ≤ a ∧ 3*r ≤ 2*a ∧ 2*a ≤ 3*r+2) := by
    unfold r
    split <;> omega
  have ar := ma.third (by omega) (show 3*r ≤ 2*a by omega)
  have hr (h : a ≤ 11) : 9*(A r+A 0) ≤ 2*q :=
    scale (ma.half (by omega) (show 2*r ≤ a by omega)) big
  by_cases rho : 6*q ≤ a*w
  · let s := 2*w/3
    have hl : 3*s ≤ 2*w ∧ 2*w ≤ 3*s+2 := by unfold s; omega
    have br := mw.third (by omega) hl.1
    have left := gain ar rho (by omega)
    have right := gain br (show 6*q ≤ w*a by rwa [mul_comm w]) (by omega)
    refine ⟨r,s,by omega,by omega,by omega,by omega,?_,?_⟩
    · by_cases h : a ≤ 11
      · have := smallW h
        omega
      omega
    by_cases h : a ≤ 11
    · have m := hr h
      have n := scale br (smallW h)
      omega
    by_cases j : a ≤ 15
    · have m := scale ar (show 12 ≤ a by omega)
      have n := scale br (medW j)
      omega
    have m := scale ar (show 16 ≤ a by omega)
    have n := scale br lw
    omega
  have short : 5*q < w*w := core.trans_le (Nat.mul_le_mul_right w ne)
  obtain ⟨s,l,b,ds,es⟩ := mw.maximum lw short
  have left := gain ar core.le (by omega)
  have right : 25*w + 30*(B s + 2*B 0) ≤ 30*(s+1) + 18*a := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < w by omega)
    nlinarith only [core,ds,Nat.zero_le (w*w)]
  refine ⟨r,s,by omega,l,by omega,by omega,?_,?_⟩
  · by_cases h : a ≤ 11
    · have := smallW h
      omega
    omega
  have highQ : 60 ≤ q := by omega
  have extra : 2*a*w*(B s + B 0) ≤ 4*a*q + 3*w*q := by
    have h := Nat.mul_le_mul_left a es
    have g := Nat.mul_le_mul_left w (show a*w ≤ 6*q by omega)
    nlinarith only [h,g]
  have budget {c z : ℕ} (ca : c ≤ a) (zw : z ≤ w) :
      2*c*z*(B s+B 0) ≤ 4*c*q + 3*z*q := by
    have t : 2*c*w*(B s+B 0) ≤ 4*c*q + 3*w*q := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < a by omega)
      nlinarith only [Nat.mul_le_mul_left c extra,Nat.mul_le_mul_right (3*w*q) ca]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < w by omega)
    nlinarith only [Nat.mul_le_mul_left z t,Nat.mul_le_mul_right (4*c*q) zw]
  by_cases h : a ≤ 11
  · have m := hr h
    have n := budget big (smallW h)
    omega
  by_cases j : a = 12
  · have ww : 30 ≤ w := by subst a; omega
    have l₀ : 12 ≤ a := by omega
    have m := scale ar l₀
    have n := budget l₀ ww
    omega
  have l₀ : 13 ≤ a := by omega
  have m := scale ar l₀
  have n := budget l₀ lw
  omega

theorem rectangle_sides (d : Dimensions a w q)
    (ma : Profile a q A) (mw : Profile w q B) : Sides a w q A B :=
  (le_or_gt a 8).elim (sides_small d ma mw) (sides_fat d ma mw)

end HookAudit.Gaps
