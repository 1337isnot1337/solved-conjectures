import Conjectures.FourierEnergyBasic

/-! Every nonsingleton coset with k supported points contributes k−1
identifications. Thus at most twice the gain many points have companions. -/

namespace FourierDim.Energy
open Finset Module
open scoped Classical
noncomputable section

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Module (ZMod 2) G]
variable {S : Finset G} {A : ℝ}

theorem companion_cost (S : Finset G) (D : Submodule (ZMod 2) G) :
    (collided S D).card + 2*(S.image D.mkQ).card ≤ 2*S.card := by
  let T := S.image D.mkQ
  let C := collided S D
  have maps : ∀ x ∈ S, D.mkQ x ∈ T := fun x hx => mem_image_of_mem _ hx
  have sub : C ⊆ S := filter_subset _ _
  have orig : (∑ y ∈ T, (S.filter fun x => D.mkQ x = y).card) = S.card := by
    simpa using sum_fiberwise_of_maps_to maps (fun _ : G => (1:ℕ))
  have hit : (∑ y ∈ T, (C.filter fun x => D.mkQ x = y).card) = C.card := by
    simpa using sum_fiberwise_of_maps_to (fun x hx => maps x (sub hx)) (fun _ : G => (1:ℕ))
  have each (y) (hy : y ∈ T) :
      (C.filter fun x => D.mkQ x = y).card + 2 ≤ 2*(S.filter fun x => D.mkQ x = y).card := by
    let U := S.filter fun x => D.mkQ x = y
    let W := C.filter fun x => D.mkQ x = y
    have incl : W ⊆ U := filter_subset_filter _ sub
    change W.card + 2 ≤ 2*U.card
    rcases W.eq_empty_or_nonempty with empty|⟨x,hx⟩
    · obtain ⟨v,hv,e⟩ := mem_image.mp hy
      have pos : 0 < U.card := card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,e⟩⟩
      rw [empty,card_empty]
      omega
    obtain ⟨xc,e⟩ := mem_filter.mp hx
    obtain ⟨z,hz,ne,same⟩ := (mem_filter.mp xc).2
    have zu : z ∈ U := mem_filter.mpr ⟨hz,same.trans e⟩
    have many := one_lt_card.mpr ⟨z,zu,x,incl hx,ne⟩
    have le := card_le_card incl
    omega
  have tot := sum_le_sum each
  rw [sum_add_distrib,hit,sum_const,smul_eq_mul,mul_comm T.card,← mul_sum,orig] at tot
  exact tot

theorem Gain.collisions (h : Gain S A) (D : Submodule (ZMod 2) G) :
    ((collided S D).card:ℝ) ≤ 2*A*finrank (ZMod 2) D := by
  have c : ((collided S D).card:ℝ) + 2*(S.image D.mkQ).card ≤ 2*S.card := by
    exact_mod_cast companion_cost S D
  linarith only [c,h D]

end
end FourierDim.Energy
