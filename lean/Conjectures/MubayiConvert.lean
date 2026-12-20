import Conjectures.MubayiCones

/-! From each scalar profile to actual normalized block weights at the
same masses, with no decrease of the objective. -/

namespace LiuMubayiNonjump.Canopy

open Finset

variable {b a d : ℕ} {T : Tree} {R : Rooted} {s : Profile b a d}

theorem Profile.OK.convert (ok : s.OK T) (h : Realizes T R) :
    ∃ w, Valid (blocks R b a d) s.z s.massAt w ∧
      s.score ≤ Objective (blocks R b a d) s.z s.massAt w := by
  choose f hf ft fp using fun i => h.attain _ _ (ok.feasible i)
  obtain ⟨u,hu,e,p⟩ := triple_equal
  obtain ⟨v,hv⟩ := simp_nonempty single.V single.top
  let w : ∀ i, (blocks R b a d i).V → ℝ
    | .inl i => f i
    | .inr (.inl _) => u
    | .inr (.inr _) => v
  refine ⟨w, ⟨ok.apex,ok.nonneg,ok.mass_sum,?_⟩, ?_⟩
  · rintro (i|k|k)
    · exact hf i
    · exact hu
    · exact hv
  rw [ok.score_eq,Objective]
  apply add_le_add le_rfl
  apply sum_le_sum
  rintro (i|k|k) _
  · change (s.x i)^3*s.p i + s.z*(s.x i)^2*s.t i*(1-s.t i) ≤
      (s.x i)^3*Pol R.edges (f i) + s.z*(s.x i)^2*Pol (treeBlock R).link (f i)
    rw [tree_link R _ (hf i), ft i, ← mul_assoc _ (s.t i)]
    exact add_le_add (mul_le_mul_of_nonneg_left (fp i) (pow_nonneg (ok.trees i) 3)) le_rfl
  · change (s.u k)^3/27 + s.z*(s.u k)^2*(1/3) ≤
      (s.u k)^3*Pol triple.edges u + s.z*(s.u k)^2*Pol triple.link u
    rw [e,p]
    exact le_of_eq (by ring)
  · change 0 ≤ (s.v k)^3*Pol single.edges v + s.z*(s.v k)^2*Pol single.link v
    rw [(single_zero v).1, (single_zero v).2]
    simp

end LiuMubayiNonjump.Canopy
