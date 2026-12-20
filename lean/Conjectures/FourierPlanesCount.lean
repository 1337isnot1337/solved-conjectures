import Conjectures.FourierPlanesCover
import Conjectures.FourierPlanesCost

/-! Counting ordered pairs before and after exclusion of the directions
that occur at a high-energy point. -/

namespace FourierDim.Planes
open Finset Energy Real
open scoped Classical
noncomputable section

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {S : Finset G} {s : ℝ} {f : G → ℝ}

theorem candidate_count (pos : 0 < s) (many : 0.9*s ≤ (starts S s).card)
    (room : ∀ a ∈ starts S s, 0.0008*s ≤ (choices S s f a).card) :
    0.00072*s^2 ≤ (candidates S s f).card := by
  have maps : ∀ e ∈ candidates S s f, e.1 ∈ starts S s :=
    fun _ he => (mem_product.mp (mem_filter.mp he).1).1
  have total : (∑ a ∈ starts S s, ((candidates S s f).filter fun p => p.1 = a).card) =
      (candidates S s f).card := by
    simpa using sum_fiberwise_of_maps_to maps (fun _ : G × G => (1:ℕ))
  rw [← total,Nat.cast_sum]
  have lower : 0.00072*s^2 ≤ ∑ _ ∈ starts S s, (0.0008*s) := by
    rw [sum_const,nsmul_eq_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_right many (show 0 ≤ 0.0008*s by positivity))
    exact le_of_eq (by ring)
  refine lower.trans (sum_le_sum ?_)
  intro a ha
  apply (room a ha).trans
  refine Nat.cast_le.mpr (card_le_card_of_injOn (fun b => (a,b)) ?_ ?_)
  · intro b hb
    have sb : b ∈ S := mem_of_mem_erase (mem_sdiff.mp (mem_sdiff.mp hb).1).1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha,sb⟩,hb⟩,rfl⟩
  exact fun _ _ _ _ e => (Prod.mk.inj e).2

theorem survivors [Module (ZMod 2) G] (one : 1 ≤ s) (card : (S.card:ℝ) = s)
    (pay : 4*s^(0.99975:ℝ) ≤ 0.0001*s)
    (few : ((high S s 1.00125).card:ℝ) ≤ 4*s^(0.99975:ℝ))
    (rare : ((high S s 1.00425).card:ℝ) ≤ 4*s^(0.99825:ℝ))
    (small : ∀ a ∈ starts S s, ((Pairs.covered (heavy S s a) a f).card:ℝ) ≤ 0.999*s) :
    0.0001*s^2 ≤ (candidates S s f \ cost S s).card := by
  have pos : 0 < s := zero_lt_one.trans_le one
  have before := candidate_count pos (starts_count card pay few)
    (f:=f) (fun a ha => choices_count one pay card ha f (small a ha))
  have after := (cost_size pos card rare).trans (mul_le_mul_of_nonneg_right pay pos.le)
  linarith only [before,after,spare_card (candidates S s f) (cost S s),sq_nonneg s]

end
end FourierDim.Planes
