import Conjectures.PathPairUniform

namespace PathPair.Price
open Finset Real PCF
open scoped Classical
noncomputable section

variable {V X Y I : Type} [Fintype V] [Fintype X] [Fintype Y] [Fintype I]
  [Nonempty X] [Nonempty Y] [DecidableEq V] [DecidableEq I]
  {δ : ℝ} {r M D : ℕ}

/-- Only integral loads up to the maximum capacity need testing. -/
theorem prob_bad_prices (R : X → Y → Finset I) (C : I → ℕ) (t : ℝ)
    (s : Enough δ r M D (Fintype.card V) (Fintype.card I)
      (Fintype.card X) (Fintype.card Y)) :
    prob (fun w : (V → Fin r → X) × (V → Fin r → Y) =>
      ¬Good R C M t δ w.1 w.2) ≤ 1/4 := by
  let _ : NeZero r := ⟨s.length.ne'⟩
  let E (z : I → Fin (M+1)) (w : (V → Fin r → X) × (V → Fin r → Y)) :=
    ¬reliable (test R t C z) δ w.1 w.2
  have bound (z : I → Fin (M+1)) (_ : z ∈ univ) :
      prob (E z) ≤ 3*tail δ r (Fintype.card V) := by
    refine prob_unreliable (H := test R t C z) s.pos s.unit ?_ s.row
    intro x y
    exact ⟨le_min zero_le_one (sum_nonneg fun _ _ => (toll_pos _ _ _).le),min_le_left _ _⟩
  refine (prob_mono ?_).trans ((prob_exists univ E).trans ((sum_le_sum bound).trans ?_))
  · intro w h
    change ¬∀ z : I → Fin (M+1), reliable (test R t C z) δ w.1 w.2 at h
    obtain ⟨z,hz⟩ := not_forall.mp h
    exact ⟨z,mem_univ _,hz⟩
  · rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_fin,
      Nat.cast_pow,Nat.cast_add,Nat.cast_one,tail]
    linarith only [s.union]

end
end PathPair.Price
