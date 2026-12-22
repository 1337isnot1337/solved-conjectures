import Conjectures.UlamOddHeavyRoom
import Conjectures.UlamOddHeavySource

namespace Ulam.Odd.Align.Heavy
open Finset Function Real PCF
open scoped Classical
noncomputable section

variable {d K n j : ℕ} {C t z N : ℝ}

variable {R Q F : System (Fin n)} {P : Batch (Fin n)}
    {l : Finset (Fin n) → Finset (Fin n)}

theorem select (s : Scale d K n C t z N) (a : Source d C t Q) (lo : 1 ≤ j) (hi : j ≤ d) :
    ∃ A : System (Fin n), Uniform j A ∧ A.card = ⌈N^2000⌉₊ ∧
      (↑A : Set (Finset (Fin n))).PairwiseDisjoint id ∧
      ∀ e ∈ A, t^(d+1-j)/N^5 ≤ (codegree Q e:ℝ) := by
  obtain ⟨J,u,sz,mass⟩ := a.proj j lo hi
  have p := s.pos
  have t' := s.tpos
  have jl := dimension s (by omega : j ≤ d+1)
  have l := light_side s hi (sz.trans (cap s (by omega)))
  refine choose_cores Q lo _ _ ?_
  intro S hS
  have size : (S.card:ℝ) ≤ N^2002 := by
    have v := (Nat.cast_le (α := ℝ)).mpr hS
    rw [Nat.cast_mul] at v
    exact v.trans ((mul_le_mul (layers s) jl (by positivity) (by positivity)).trans_eq
      (pow_succ _ _).symm)
  have bound (x) (_ : x ∈ S) : (codegree Q {x}:ℝ) ≤ N^2*t^d := by
    refine le_trans (a.cap _ (by simp) (by simp)) ?_
    rw [card_singleton,Nat.add_sub_cancel]
    exact cap s (by omega)
  have h := small_side s size
  have threshold : S.card*(N^2*t^d) + J.card*(t^(d+1-j)/N^5) <
      ((Q.filter fun e => ∃ v ∈ J, v ⊆ e).card:ℝ) := by
    apply lt_of_mul_lt_mul_left _ s.cpos.le
    linarith only [l,h,mass]
  obtain ⟨e,he,dis,k⟩ := pick_core _ _ (by positivity) bound threshold
  exact ⟨e,u _ he,dis,k⟩

end
end Ulam.Odd.Align.Heavy
