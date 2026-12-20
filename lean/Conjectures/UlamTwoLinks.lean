import Conjectures.UlamMatchingPair
import Conjectures.UlamTwoSetup

/-! Large maximum degrees yield a common piece in two links. Otherwise the second system has many remaining edges after each choice. -/

namespace Ulam.Duo
open Finset Filter
open scoped Classical
noncomputable section

open Function Real
variable {n m s h j : ℕ} {A B F : System (Fin n)} {C S T : Finset (Fin n)}
  {x y : Fin n} {p : Equiv.Perm (Fin n)} {t c u z : ℝ}


theorem peak (hn : 0 < n) {T : Finset (Fin n)} (hit : Covers A T) :
    ∃ x, (A.card:ℝ) ≤ T.card * ((link A x).card:ℝ) := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨x,_,best⟩ := exists_max_image univ (degree A) univ_nonempty
  refine ⟨x,?_⟩
  have k := (covers_degree hit).trans
    (sum_le_sum (s:=T) (fun v _ => best v (mem_univ _)))
  rw [sum_const,smul_eq_mul,degree_link] at k
  exact_mod_cast k

theorem degree_control (u : Big n m t) (a : Triple A) (b : Triple B)
    (ca : A.card = m) (hit : Covers A C) (few : (C.card:ℝ) ≤ 3*t*log n)
    (miss : ¬ Hit A B (t*log n/3)) :
    ∀ y, (degree B y:ℝ) ≤ n*(log n)^2 := by
  obtain ⟨x,hx⟩ := peak u.pn hit
  rw [ca,u.mass] at hx
  have pn := u.pn
  have pt := u.pt
  have pl := u.pl
  have d : n*t/(3*log n) ≤ ((link A x).card:ℝ) := by
    apply (mul_le_mul_iff_right₀ pt).mp
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [hx, mul_le_mul_of_nonneg_right few (Nat.cast_nonneg (α:=ℝ) (link A x).card)]
  intro y
  rw [degree_link]
  by_contra! hy
  obtain ⟨p,G,gs,into,large⟩ := pair_overlap (link_pairs a x) (link_pairs b y)
  have l := large.trans (Nat.mul_le_mul_left G.card (Nat.choose_le_pow _ _))
  rw [Fintype.card_fin] at l
  refine miss (Hit.lift (x:=x) (y:=y) ⟨G,gs,p,into,?_⟩)
  apply (mul_le_mul_iff_left₀ (show 0 < (n:ℝ)^2 by positivity)).mp
  calc
    _ = n*t/(3*log n) * (n*(log n)^2) := by field_simp
    _ ≤ ((link A x).card:ℝ)*(link B y).card := mul_le_mul d hy.le (by positivity) (by positivity)
    _ ≤ _ := by exact_mod_cast l

theorem residual (u : Big n m t) (b : Triple B) (cb : B.card = m)
    (deg : ∀ y, (degree B y:ℝ) ≤ n*(log n)^2)
    (few : (T.card:ℝ) ≤ 3*t*log n) :
    ∃ y, t^2/2 ≤ ((link (avoid B T) y).card:ℝ) := by
  have lost : (m:ℝ) ≤ (avoid B T).card + ∑ y ∈ T, (degree B y:ℝ) := by
    rw [← cb]
    exact_mod_cast avoid_loss B T
  have s := sum_le_sum (s:=T) (fun y _ => deg y)
  rw [sum_const,nsmul_eq_mul] at s
  have hit : Covers (avoid B T) univ := by
    intro e he
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < e.card by rw [b e (avoid_sub _ _ he)]; decide)
    exact ⟨v,hv,mem_univ _⟩
  obtain ⟨y,r⟩ := peak u.pn hit
  rw [card_univ,Fintype.card_fin] at r
  have pn : 0 < (n:ℝ) := by exact_mod_cast u.pn
  have pt := u.pt
  have cut : (T.card:ℝ)*(n*(log n)^2) ≤ (m:ℝ)/2 := by
    rw [u.mass]
    linarith only [mul_le_mul_of_nonneg_right few (show 0 ≤ n*(log n)^2 by positivity),
      mul_le_mul_of_nonneg_right (u.saving (d:=3) (by decide)) (show 0 ≤ n*t by positivity),
      show 0 ≤ n*t^2 by positivity]
  refine ⟨y,(mul_le_mul_iff_right₀ pn).mp ?_⟩
  linarith only [lost,s,cut,r,u.mass]

end
end Ulam.Duo
