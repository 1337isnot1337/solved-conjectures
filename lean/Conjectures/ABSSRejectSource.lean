import Conjectures.ABSSRejectTarget

namespace ABSS.Reject
open Finset Real
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {P : V → V → ℝ}
variable {L : Cell V → Cell V → Prop} {U : Finset (Cell V)} {θ H u γ : ℝ}

def source (P : V → V → ℝ) (L : Cell V → Cell V → Prop) (U : Finset (Cell V))
    (x y : V → Option V) : ℝ :=
  ∑ z, if hit P (target P L U y) z (x z) then 1 else 0

theorem source_tail
    (hp : ∀ z i, 0 ≤ P z i) (hr : ∀ z, ∑ i, P z i ≤ 1)
    (ht : 0 ≤ θ) (ht' : θ ≤ 1) (nu : 0 ≤ u) (small : 32*θ^2*H ≤ γ)
    {y : V → Option V} (good : risk P (target P L U y) ≤ 2*(θ*u*H)) :
    chance (law (prop P θ)) (fun x => γ*u/8 ≤ source P L U x y) ≤ exp (-(γ*u)/64) := by
  let E := target P L U y
  let G (z : V) (s : Option V) : ℝ := if hit P E z s then 1 else 0
  have charge : (∑ z, avg (prop P θ z) (G z)) ≤ γ*u/16 := by
    have eq (z : V) : avg (prop P θ z) (G z) = chance (prop P θ z) (hit P E z) :=
      (chance_eq _ _).symm
    simp only [eq,hits_total]
    refine (mul_le_mul_of_nonneg_left good ht).trans ?_
    linarith only [mul_le_mul_of_nonneg_right small nu]
  have nn : ∀ z s, 0 ≤ G z s := fun z s => by unfold G; split <;> simp
  have le : ∀ z s, G z s ≤ 1 := fun z s => by unfold G; split <;> simp
  have ch := linear_tail (positive hp hr ht ht') (prop_sum P θ) nn le charge zero_lt_one
  rw [show γ*u/8 = 2*(γ*u/16) by ring,show -(γ*u)/64 = -(γ*u/16)/(4*1) by ring]
  exact ch

theorem independent_tail
    (hp : ∀ z i, 0 ≤ P z i) (hr : ∀ z, ∑ i, P z i ≤ 1)
    (ht : 0 ≤ θ) (ht' : θ ≤ 1)
    (symm : ∀ ⦃a c⦄, L a c → L c a) (hu : risk P (fun a => a ∈ U) ≤ u)
    (hL : ∀ a : Cell V, P a.1 a.2 ≠ 0 → risk P (L a) ≤ H)
    (hH : 0 < H) (nu : 0 ≤ u) (small : 32*θ^2*H ≤ γ) :
    avg (law (prop P θ)) (fun y =>
      chance (law (prop P θ)) (fun x => γ*u/8 ≤ source P L U x y)) ≤
        exp (-(θ*u)/4) + exp (-(γ*u)/64) := by
  have pos := law_nonneg (positive hp hr ht ht')
  have unit := law_sum (prop_sum P θ)
  refine le_trans ?_ (add_le_add (target_tail hp hr ht ht' symm hu hL hH) le_rfl)
  rw [chance_eq,← avg_const unit (exp (-(γ*u)/64)),← avg_add]
  refine avg_mono pos fun y => ?_
  split
  · exact (chance_le_one pos unit _).trans (le_add_of_nonneg_right (exp_pos _).le)
  · next h =>
    rw [zero_add]
    exact source_tail hp hr ht ht' nu small (le_of_not_ge h)

end
end ABSS.Reject
