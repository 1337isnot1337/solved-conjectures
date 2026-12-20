import Conjectures.MubayiFixed
import Conjectures.MubayiChain

/-! A uniform comparison of the conditional tree values can be
used on every tree block at once, with its mass cubed as weight.
The comparison may be negative. -/

namespace LiuMubayiNonjump.Canopy
noncomputable section

open Finset
variable {b a d : ℕ} {S T : Tree} {s t : Profile b a d} {δ : ℝ}

theorem Profile.OK.cubes (h : s.OK S) : ∑ i, (s.x i)^3 ≤ 1 := by
  have total : ∑ i, s.x i ≤ 1 := by
    linarith only [h.total,h.apex,sum_nonneg (s:=univ) (fun i _ => h.triples i),
      sum_nonneg (s:=univ) (fun i _ => h.singles i)]
  apply le_trans _ total
  refine sum_le_sum fun i _ => ?_
  have hi := (single_le_sum (fun j _ => h.trees j) (mem_univ i)).trans total
  have sq := pow_le_pow_left₀ (h.trees i) hi 2
  linarith only [mul_le_mul_of_nonneg_right sq (h.trees i)]

theorem Profile.OK.compare (h : s.OK S) (best : t.Optimal T)
    (mass : ∀ i, 0 < s.x i ∧ 3/4 ≤ s.z/s.x i)
    (cmp : ∀ κ : ℝ, 3/4 ≤ κ → δ ≤ W T κ - W S κ) :
    (∑ i, (s.x i)^3)*δ ≤ t.score - s.score := by
  let κ (i : Fin b) := s.z/s.x i
  choose v p proof using fun i => W_attained T (κ i)
  let q : Profile b a d := ⟨s.z,s.x,s.u,s.v,v,p⟩
  have valid : q.OK T :=
    ⟨h.apex,h.trees,h.triples,h.singles,h.total,fun i => (proof i).1⟩
  let f (i : Fin b) (v p : ℝ) := (s.x i)^3*p + s.z*(s.x i)^2*v*(1-v)
  have each (i : Fin b) : (s.x i)^3*δ ≤ f i (v i) (p i) - f i (s.t i) (s.p i) := by
    have hi := (mass i).1
    have eq (a c : ℝ) : (s.x i)^3*(c+κ i*a*(1-a)) = f i a c := by
      unfold f κ
      field_simp
    have new := cmp _ (mass i).2
    have le : δ ≤ p i + κ i*v i*(1-v i) - (s.p i + κ i*s.t i*(1-s.t i)) := by
      linarith only [new,(proof i).2,(h.feasible i).le (κ i)]
    have gain := mul_le_mul_of_nonneg_left le (pow_nonneg hi.le 3)
    rwa [mul_sub,eq,eq] at gain
  have summed := sum_le_sum (s:=univ) fun i _ => each i
  rw [← sum_mul,sum_sub_distrib] at summed
  refine le_trans ?_ (sub_le_sub (best.best q valid) (le_refl s.score))
  unfold f at summed
  unfold Profile.score
  dsimp only [q]
  linarith only [summed]

end
end LiuMubayiNonjump.Canopy
