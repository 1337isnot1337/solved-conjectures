import Conjectures.UlamConcentratedDraws
import Conjectures.PCFProbSplit

/-! The landing probability on any fixed target edge and the conditional
loss from a specified third vertex. -/

namespace Ulam.Embed
open Finset Filter
open scoped Classical
noncomputable section

open Function Real PCF
variable {V : Type} [DecidableEq V] {Q R : System V}
  {H U e f : Finset V} {l : Finset V → Finset V} {N : ℝ}

variable [Fintype V] [Nonempty V] [Nonempty ↥H]

theorem landing (he : e.card = 2) (hf : f.card = 2)
    (meet : ∃ x ∈ H, x ∈ f) :
    (H.card:ℝ)⁻¹/2*((Fintype.card V:ℝ)⁻¹/2) ≤
      prob (fun ω : V → Coin H => e.image (place ω) = f) := by
  obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp he
  obtain ⟨a,ha,hf'⟩ := meet
  obtain ⟨b,eq⟩ := card_eq_one.mp (show (f.erase a).card = 1 from by
    rw [card_erase_of_mem hf',hf])
  have fpair : f = {a,b} := (insert_erase hf').symm.trans (congrArg (insert a) eq)
  have low := prob_two (W:=Coin H) x y ne (fun s => value s = a) (fun s => value s = b)
  refine le_trans ?_ (le_trans low.ge (prob_mono ?_))
  · apply mul_le_mul _ _ (by positivity) (prob_nonneg _)
    · rw [value_mass,ite_eq_left ha]
      linarith [show 0 ≤ (Fintype.card V:ℝ)⁻¹ by positivity]
    rw [value_mass]
    split <;> linarith [show 0 ≤ (H.card:ℝ)⁻¹ by positivity]
  · intro ω h
    simp only [place,image_insert,image_singleton,h.1,h.2,fpair]

theorem conflict (r : Pairs R) (lab : Labels R l N) (hf : f ∈ R)
    (hn : 1 ≤ N) {z w : V} (hz : z ∉ e) (ne : z ≠ w) :
    prob (fun ω : V → Coin H => e.image (place ω) = f ∧
      place ω z ∈ blocked R l f (place ω w)) ≤
      (3*N^2*(H.card:ℝ)⁻¹)*prob (fun ω : V → Coin H => e.image (place ω) = f) := by
  rw [← prob_mix {z},prob_bind]
  conv_rhs => unfold prob
  rw [← avg_mul]
  apply avg_mono
  intro ω
  have left (v : V → Coin H) : e.image (place (mix {z} ω v)) = e.image (place ω) := by
    refine image_congr (fun x hx => ?_)
    have diff : x ≠ z := by rintro rfl; exact hz hx
    simp [place,mix,diff]
  have right (v : V → Coin H) :
      place (mix {z} ω v) w = place ω w := by simp [place,mix,ne.symm]
  by_cases landing : e.image (place ω) = f
  · rw [ite_eq_left landing,mul_one]
    let B := blocked R l f (place ω w)
    have event : ∀ v : V → Coin H, e.image (place (mix {z} ω v)) = f ∧
        place (mix {z} ω v) z ∈ blocked R l f (place (mix {z} ω v) w) → value (v z) ∈ B := by
      intro v hv
      simpa [B,right v,place,mix,ne.symm] using hv.2
    refine (prob_mono event).trans ?_
    rw [prob_coord z (fun s : Coin H => value s ∈ B)]
    exact (value_forbid B).trans
      (mul_le_mul_of_nonneg_right (blocked_size r lab hf hn (place ω w)) (by positivity))
  · simp [prob,left,landing,avg_const]

end
end Ulam.Embed
