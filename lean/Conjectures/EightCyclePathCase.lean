import Conjectures.EightCyclePathPigeon
import Conjectures.EightCyclePathRepeat
import Conjectures.EightCyclePathUnique

namespace EightCycle
open Finset
open scoped Classical
noncomputable section

variable {X : Type} {G H : SimpleGraph X} {A B S T : Finset X}
  {u v w x y z a b c d e : X} {n m k : ℕ} {δ : ℝ}

namespace Path

theorem dense_case [Fintype X] (hp : 0 < Fintype.card X) (s : Sides G A B δ)
    (hd : 4 ≤ δ) :
    Prize G (min (2*δ) ((2*δ)^4/Fintype.card X) / 512) := by
  by_cases few : ∀ x ∈ A, ∀ y ∈ nbr G B x, ((repeats G A B x y).card:ℝ) < δ/4
  · obtain ⟨p,hp'⟩ := pick_endpoints s hd few
    apply (unique_paths s.sep p).mono
    have h : (2*δ)^4/Fintype.card X ≤ 128*((through G A B p).card:ℝ) := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith only [hp']
    linarith only [h,min_le_right (2*δ) ((2*δ)^4/Fintype.card X)]
  push Not at few
  obtain ⟨x,hx,y,hy,h⟩ := few
  apply (repeated_paths s hx hy).mono
  linarith only [hd,h,min_le_left (2*δ) ((2*δ)^4/Fintype.card X)]

theorem sparse_prize [Fintype X] (G : SimpleGraph X) (hp : 0 < G.edgeFinset.card) :
    Prize G ((1/1024)*sparseRate (Fintype.card X) G.edgeFinset.card) := by
  have hn : 0 < Fintype.card X := by
    by_contra! zero
    have no : (univ : Finset X) = ∅ := card_eq_zero.mp (by rw [card_univ]; omega)
    have h : 0 < edges G := by rw [edges_eq]; exact Nat.cast_pos.mpr hp
    simp [edges,vol,no] at h
  have one := prize_one hp
  let d := (G.edgeFinset.card:ℝ)/Fintype.card X
  let b := min d (d^4/Fintype.card X)
  change Prize G ((1/1024)*(1+b))
  by_cases small : b ≤ 512
  · exact one.mono (by linarith)
  have hd : 4 ≤ d/2 := by
    have h : b ≤ d := min_le_left _ _
    linarith
  have eq : 2 * (d/2) * Fintype.card X ≤ edges G := by
    rw [edges_eq,show 2*(d/2)=d by ring]
    exact (div_mul_cancel₀ _ (show (Fintype.card X:ℝ) ≠ 0 by positivity)).le
  obtain ⟨A,B,h⟩ := sides G hn eq
  have t := dense_case hn h hd
  rw [show 2*(d/2)=d by ring] at t
  change Prize G (b/512) at t
  exact t.mono (by linarith)

end Path
end
end EightCycle
