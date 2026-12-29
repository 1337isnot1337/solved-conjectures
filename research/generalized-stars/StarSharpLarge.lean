import StarSharpSeed
import StarSharpFinite

/-! # Reciprocal products for all q ≥ 12 -/

namespace Stars.Extras.Sharp

variable {q j h n s : ℕ}

private theorem cap {A B L M u v : ℕ} (g : Gain A B u v) (pa : 0 < A)
    (ok : M*B+L*A ≤ M*A) : L*u ≤ M*v := by
  unfold Gain at g
  apply Nat.le_of_mul_le_mul_left _ pa
  linarith only [Nat.mul_le_mul_right u ok, Nat.mul_le_mul_left M g]

/-- Start at m = floor(q/3). For j > 2m the first product gives 1+x ≤ 2,
so the second product can drop the offset three from the denominator. -/
theorem large (hq : 12 ≤ q) (path : Path q Wide j h n s)
    (hj : 2*q ≤ j ∨ 35*q+38 ≤ 19*j) : False := by
  let m := q/3
  have hm : m = q/3 := rfl
  obtain ⟨mid,last,more⟩ := products hq hm
  have first {k : ℕ} (lo : m ≤ k) :
      Level Wide q k (q*pair q k 3) ((q-m)*pair q m 3) :=
    march (by omega) (by omega) (seed hq hm)
      (fun lt st wide _ hs => cost hq (by omega) st wide hs (Or.inl rfl)) lo
  have second : Level Wide q q (q*pair q (2*m) 3*pair q q 0)
      ((q-m)*pair q m 3*pair q (2*m) 0) := by
    refine march (by omega) (by omega) (first (k := 2*m) (by omega)) ?_ (by omega)
    intro k h n s lt st wide current hs
    refine cost hq (by omega) st wide hs (Or.inr ⟨rfl,?_⟩)
    have g := (first (k := k) (by omega)).2 current
    have high : pair q (2*m+1) 3 ≤ pair q k 3 := by
      unfold pair
      exact Nat.mul_le_mul (by omega) (by omega)
    have ok := mid.trans (Nat.mul_le_mul_left q high)
    have pa : 0 < q*pair q k 3 := by unfold pair; positivity
    simpa using cap (L := 1) (M := 2) g pa (by omega)
  refine finish (K := 19) (M := min (57*q) (54*q+38)) (j := q) (by omega)
    ?_ path (by omega) (by omega)
  intro h n s prior
  have pa : 0 < q*pair q (2*m) 3*pair q q 0 := by unfold pair; positivity
  apply cap (second.2 prior) pa
  rcases min_choice (57*q) (54*q+38) with e|e <;> rw [e]
  · linarith only [Nat.mul_le_mul_left (19*q) last]
  · linarith only [more]

end Stars.Extras.Sharp
