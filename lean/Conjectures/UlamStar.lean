import Conjectures.UlamStarBound
import Conjectures.UlamRelabel
import Conjectures.UlamPermute

namespace Ulam
open Finset Function Real
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V] [Nonempty V] {A : System V}

theorem Triple.star_copy (t : Triple A) :
    ∃ a : StarVertex ⌈sqrt ((A.card:ℝ) / Fintype.card V) / 2⌉₊ ↪ V,
      ∀ e ∈ rays _, e.map a ∈ A := by
  obtain ⟨x,M,sub,dis,large⟩ := t.star
  obtain ⟨f,hf⟩ := dis.index (fun _ hp => t.pair (sub hp)) (Nat.ceil_le.mpr large)
  exact lift_rays f (fun i => sub (hf i))

theorem common_star {k m : ℕ} (hk : 0 < k) {H : Fin k → System V} (h : Inputs H m) :
    ∃ F, Piece H F ∧ sqrt ((m:ℝ) / Fintype.card V) / 2 ≤ F.card := by
  let s := ⌈sqrt ((m:ℝ) / Fintype.card V) / 2⌉₊
  have copies (i : Fin k) : ∃ f : StarVertex s ↪ V, ∀ e ∈ rays s, e.map f ∈ H i := by
    have a := (h i).1.star_copy
    rw [(h i).2] at a
    exact a
  obtain ⟨F,good,size⟩ := common_piece hk (rays s) copies
  exact ⟨F,good,by rw [size,card_rays]; exact Nat.le_ceil _⟩

end
end Ulam
