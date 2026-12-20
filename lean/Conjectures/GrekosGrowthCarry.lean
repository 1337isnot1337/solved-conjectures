import Conjectures.GrekosGrowthDigits

/-! The carry in a sum of k+1 natural numbers is between zero and k.
Apply this on the two sides of the separation congruence separately
before taking their difference in the integers. -/

namespace GrekosOrderGrowth
open Finset
noncomputable section

namespace Block
variable {P : Set ℕ} {h m n R X M L i j a b V : ℕ} {B : Finset ℕ}

theorem carry {k : ℕ} (b V : ℕ) (x : Fin k → ℕ) :
    ∃ c ≤ k, (b + ∑ j, x j)/V = b/V + (∑ j, x j/V) + c := by
  induction k with
  | zero => exact ⟨0,le_rfl,by simp⟩
  | succ k ih =>
    obtain ⟨c,hc,e⟩ := ih (fun j => x j.succ)
    let a := b + ∑ j : Fin k, x j.succ
    have hl : a/V + x 0/V ≤ (a+x 0)/V := Nat.div_add_div_le_add_div
    have hu := Nat.add_div_le_div_add_div_add_one a (x 0) V
    have he : a/V = b/V + (∑ j : Fin k, x j.succ/V) + c := e
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,
      show b+(x 0 + ∑ j : Fin k, x j.succ) = a+x 0 by unfold a; ring]
    exact ⟨c+((a+x 0)/V-(a/V+x 0/V)),by omega,by omega⟩

private theorem quotient_sum {k : ℕ} (X M i b : ℕ) (x : Fin k → ℕ) :
    ∃ c ≤ k, digit X M i b + (∑ j, digit X M i (x j)) + c ≡
      (b + ∑ j, x j) / place X M i [MOD M] := by
  obtain ⟨c,hc,e⟩ := carry b (place X M i) x
  refine ⟨c,hc,?_⟩
  rw [e]
  exact ((Nat.mod_modEq _ _).add (sum_congruent fun j => Nat.mod_modEq _ _)).add_right c

theorem forbidden_digit (s : Alphabet h M B) (hb : digit X M i b = 4*h)
    (x y : Fin (h-2) → ℕ)
    (hx : ∀ j, digit X M i (x j) ∈ B) (hy : ∀ j, digit X M i (y j) ∈ B)
    (e : (∑ j, x j) ≡ b + (∑ j, y j) [MOD place X M (i+1)]) : False := by
  obtain ⟨c,hc,ec⟩ := quotient_sum X M i 0 x
  obtain ⟨d,hd,ed⟩ := quotient_sum X M i b y
  rw [show digit X M i 0 = 0 by simp [digit],zero_add,zero_add] at ec
  rw [hb] at ed
  rw [place_succ] at e
  have eq := Int.natCast_modEq_iff.mpr ((ec.trans (quotient_congruent e)).trans ed.symm)
  push_cast at eq
  let t : ℤ := 4*(h:ℤ)+d-c
  refine s.exclude _ _ hx hy t (by unfold t; omega) (by unfold t; omega) ?_
  unfold t
  convert eq.sub_right ((∑ j, (digit X M i (y j) : ℤ)) + c) using 1 <;> ring

end Block
end
end GrekosOrderGrowth
