import Conjectures.PCFCoupleShift

/-! The adaptive excess is concentrated for any fixed set of
tests. Remove the latest coordinate of this set first. -/

namespace PCF
open Finset Real
open scoped Classical
noncomputable section

variable {V W : Type} [Fintype W] [Nonempty W] [DecidableEq V]
  {r : V → ℕ} {x y : V} {S : Finset V} {t : ℝ}

variable [Fintype V]

theorem Forecast.mgf (P : Forecast r W) (inj : Function.Injective r) (S : Finset V)
    (ht : 0 ≤ t) (small : t ≤ 1) :
    avg (fun u => exp (t * ∑ x ∈ S, P.increment x u)) ≤ exp (t^2*S.card) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases e : S.Nonempty
    · obtain ⟨x,hx,le⟩ := exists_max_image S r e
      have lt (y : V) (hy : y ∈ S.erase x) : r y < r x :=
        lt_of_le_of_ne (le _ (mem_of_mem_erase hy))
          (fun eq => (mem_erase.mp hy).1 (inj eq))
      have h := P.last x (notMem_erase x S) lt ht small
      rw [insert_erase hx] at h
      refine h.trans ((mul_le_mul_of_nonneg_left (ih _ (erase_ssubset hx))
        (exp_pos _).le).trans_eq ?_)
      rw [← exp_add,← show (S.erase x).card + 1 = S.card from card_erase_add_one hx,
        Nat.cast_add,Nat.cast_one]
      congr 1
      ring
    simp [not_nonempty_iff_eq_empty.mp e,avg_const]

theorem Forecast.tail (P : Forecast r W) (inj : Function.Injective r) (S : Finset V)
    (ht : 0 ≤ t) (small : t ≤ 1) (b : ℝ) :
    prob (fun u => (∑ x ∈ S, P.rate x u) + b < ((P.hits S u).card:ℝ)) ≤
      exp (t^2*S.card - t*b) := by
  apply le_of_mul_le_mul_left _ (exp_pos (t*b))
  rw [← exp_add,show t*b + (t^2*S.card-t*b) = t^2*S.card by ring]
  refine (prob_markov _ (fun _ => (exp_pos _).le) _ ?_).trans (P.mgf inj S ht small)
  intro u h
  rw [P.sum_increment]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith only [h]) ht)

end
end PCF
