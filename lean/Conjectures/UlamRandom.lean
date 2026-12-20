import Conjectures.UlamOverlap

/-! Successively relabel one more host. This gives the exact denominator
from the permutation average, as well as its simpler power bound. -/

namespace Ulam
open Finset Filter
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {n k m : ℕ}

theorem random_count {H : Fin (k+1) → System V} (i : Inputs H m) :
    ∃ F, Piece H F ∧ m^(k+1) ≤ F.card*((Fintype.card V).choose 3)^k := by
  induction k with
  | zero =>
    refine ⟨H 0,?_,by simp [(i 0).2]⟩
    intro j
    have eq : j = 0 := Fin.ext (by simp)
    subst j
    exact ⟨Equiv.refl _,fun e he => by simpa using he⟩
  | succ k ih =>
    let R := fun j : Fin (k+1) => H j.succ
    have inp : Inputs R m := fun j => i j.succ
    obtain ⟨F,hF,num⟩ := ih inp
    obtain ⟨p,G,sub,hG,large⟩ :=
      overlap (hF.triple (Nat.succ_pos _) inp) (i 0).1
    rw [(i 0).2] at large
    refine ⟨G,?_,?_⟩
    · intro j
      refine Fin.cases ?_ ?_ j
      · exact ⟨p,hG⟩
      intro l
      obtain ⟨u,hu⟩ := hF l
      exact ⟨u,fun e he => hu e (sub he)⟩
    · rw [pow_succ m]
      refine (Nat.mul_le_mul_right m num).trans ?_
      rw [mul_right_comm,pow_succ _ k]
      exact (Nat.mul_le_mul_right _ large).trans_eq (by ring)

theorem random {H : Fin k → System (Fin n)} (i : Inputs H m) (hk : 0<k) (hp : 0<m) :
    ∃ F, Piece H F ∧ (m:ℝ)*((m:ℝ)/n^3)^(k-1) ≤ F.card := by
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨F,hF,count⟩ := random_count i
    have cap := i.bound hk
    rw [Fintype.card_fin] at count cap
    have positive := hp.trans_le (cap.trans (Nat.choose_le_pow n 3))
    have pn : 0 < n := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at positive
    have bound : m^(k+1) ≤ F.card*(n^3)^k :=
      count.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.choose_le_pow n 3) _))
    refine ⟨F,hF,?_⟩
    rw [Nat.add_sub_cancel,div_pow,← mul_div_assoc,div_le_iff₀ (by positivity),
      ← pow_succ']
    exact_mod_cast bound

end
end Ulam
