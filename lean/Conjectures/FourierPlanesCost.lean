import Conjectures.FourierPlanesBasic

/-! At a fixed sum d, the first entry determines the second. This
bounds the number of candidate pairs lost through high-energy points. -/

namespace FourierDim.Planes
open Finset Energy Real
open scoped Classical
noncomputable section

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Module (ZMod 2) G]
variable {S : Finset G} {s : ℝ}

theorem cost_fiber (S : Finset G) (pos : 0 < s) (d : G) :
    (((cost S s).filter fun p => p.1+p.2 = d).card:ℝ) ≤ s^(0.0015:ℝ) := by
  let T := (cost S s).filter fun p => p.1+p.2 = d
  have rn : 0 ≤ s^(0.0015:ℝ) := by positivity
  rcases T.eq_empty_or_nonempty with empty|⟨p,m⟩
  · change (T.card:ℝ) ≤ _
    rwa [empty,card_empty,Nat.cast_zero]
  have cap : (r S d:ℝ) ≤ s^(0.0015:ℝ) := by
    obtain ⟨ok,e⟩ := mem_filter.mp m
    rw [← e]
    exact (mem_filter.mp ok).2.1
  have inj : Set.InjOn Prod.fst (T : Set (G × G)) := by
    intro p hp q hq eq
    have e := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
    rw [eq] at e
    exact Prod.ext eq (add_left_cancel e)
  have sub : T.image Prod.fst ⊆ S.filter (fun x => x+d ∈ S) := by
    intro x h
    obtain ⟨⟨u,v⟩,mk,rfl⟩ := mem_image.mp h
    obtain ⟨ok,e⟩ := mem_filter.mp mk
    obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp ok).1
    exact mem_filter.mpr ⟨hu,by rw [← e,Pairs.drop_two]; exact hv⟩
  exact (Nat.cast_le.mpr ((card_image_iff.mpr inj).symm.le.trans (card_le_card sub))).trans cap

theorem cost_size (pos : 0 < s) (card : (S.card:ℝ) = s)
    (few : ((high S s 1.00425).card:ℝ) ≤ 4*s^(0.99825:ℝ)) :
    ((cost S s).card:ℝ) ≤ 4*s^(0.99975:ℝ)*s := by
  let U := unwanted S s
  have maps : ∀ p ∈ cost S s, p.1+p.2 ∈ U := fun p h => (mem_filter.mp h).2.2
  have total : (∑ d ∈ U, ((cost S s).filter fun p => p.1+p.2 = d).card) = (cost S s).card := by
    simpa using sum_fiberwise_of_maps_to maps (fun _ : G × G => (1:ℕ))
  have count : (U.card:ℝ) ≤ 4*s^(0.99825:ℝ)*s := by
    unfold U unwanted
    apply (Nat.cast_le.mpr card_image_le).trans
    rw [card_product,Nat.cast_mul,card]
    exact mul_le_mul_of_nonneg_right few pos.le
  rw [← total,Nat.cast_sum]
  apply (sum_le_sum (fun d _ => cost_fiber S pos d)).trans
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right count (by positivity)).trans_eq ?_
  rw [mul_right_comm,mul_assoc 4,← rpow_add pos]
  norm_num

end
end FourierDim.Planes
