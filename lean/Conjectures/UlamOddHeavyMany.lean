import Conjectures.UlamOddHeavySelect

namespace Ulam.Odd.Align.Heavy
open Finset Function Real PCF
open scoped Classical
noncomputable section

variable {d K n j : ℕ} {C t z N : ℝ}

variable {R Q F : System (Fin n)} {P : Batch (Fin n)}
    {l : Finset (Fin n) → Finset (Fin n)}

theorem many (s : Scale d K n C t z N) (a : Source d C t Q) (lo : 1 ≤ j) (hi : j ≤ d) :
    ∃ P : Batch (Fin n), Prepared Q P d j ∧ ((cores P).card:ℝ) ≤ N^2001 ∧
      N^1995*t^(d+1-j) ≤ (P.card:ℝ) ∧ (P.card:ℝ) ≤ N^2003*t^(d+1) := by
  obtain ⟨A,u,sz,mass,h⟩ := select s a lo hi
  have upper (e) (he : e ∈ A) : (codegree Q e:ℝ) ≤ N^2*t^(d+1-j) := by
    refine (a.cap _ (by rwa [u _ he]) (by rw [u _ he]; omega)).trans ?_
    rw [u _ he]
    exact cap s (by omega)
  obtain ⟨P,k,v,l,w⟩ := prepare a.uniform u mass h upper
  rw [sz] at v l w
  have p := s.pos
  have t' := s.tpos
  refine ⟨P,k,(Nat.cast_le.mpr v).trans (layers s),?_,?_⟩
  · calc
      _ = N^2000*(t^(d+1-j)/N^5) := by field_simp
      _ ≤ _ := le_trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)) l
  calc
    _ ≤ (⌈N^2000⌉₊:ℝ)*(N^2*t^(d+1-j)) := w
    _ ≤ N^2001*(N^2*t^(d+1)) :=
      mul_le_mul (layers s)
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ s.tge (Nat.sub_le _ _)) (by positivity))
        (by positivity) (by positivity)
    _ = _ := by ring

end
end Ulam.Odd.Align.Heavy
