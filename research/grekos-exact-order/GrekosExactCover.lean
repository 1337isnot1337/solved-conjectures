import Conjectures.GrekosGrowthLift

/-!
# Exact sums in an ordinary block

The cyclic alphabet at parameter `h + 1` gives modular sums with `h`
summands. Lift them above the cutoff and absorb
the remaining multiple of the period into a single summand. The strict
prefix argument of GrekosOrderGrowth.Block.cover then preserves the
same number of summands, allowing at most two digit defects in each.
-/

namespace GrekosExact
open Finset GrekosOrderGrowth GrekosOrderGrowth.Block

variable {P : Set ℕ} {h m n R X M : ℕ} {B : Finset ℕ}

/-- Representatives in `(R, R + m]` have total at most `h * (R + m)`.
Increasing one by a multiple of m preserves membership in P. -/
theorem tail_exact (op : Ordinary P (h + 1) m) (hh : 1 ≤ h) (R : ℕ)
    (hn : h * (R + m) ≤ n) : Rep {x | R < x ∧ x ∈ P} h n := by
  obtain ⟨x, hx, sum⟩ := op.full n
  choose y above bound same using high_rep op.pos R
  let z (i : Fin h) := y (x i)
  have small : (∑ i, z i) ≤ n := by
    refine le_trans ?_ hn
    simpa using sum_le_sum (s := univ) (fun i _ => bound (x i))
  have eq : (∑ i, z i) ≡ n [MOD m] :=
    (sum_congruent (fun i => same (x i))).trans sum
  have multiple := (Nat.modEq_iff_dvd' small).mp eq
  let j : Fin h := ⟨0, hh⟩
  refine ⟨fun i => z i + if i = j then n - ∑ k, z k else 0, ?_, ?_⟩
  · intro i
    refine ⟨(above (x i)).trans_le (Nat.le_add_right _ _), ?_⟩
    have extra : (if i = j then n - ∑ k, z k else 0) ≡ 0 [MOD m] := by
      split
      · exact Nat.modEq_zero_iff_dvd.mpr multiple
      exact .rfl
    apply (op.periodic _ (x i) _).mpr (hx i)
    simpa only [add_zero] using (same (x i)).add extra
  rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _), Nat.add_sub_of_le small]

/-- Use a strict prefix of the digit restriction. When the next prefix
would cost too much, all summands are small enough to need at most
two further digit positions. -/
theorem cover_exact (op : Ordinary P (h + 1) m) (hh : 3 ≤ h) (hd : m ∣ X)
    (high : R < X) (wide : h * (R + m) ≤ X) (s : Alphabet (h + 1) M B) (L : ℕ)
    (hn : X ≤ n) : Rep {x | R < x ∧ x ∈ ordinary P X M B L} h n := by
  have lift (i : ℕ) (bound : i = L ∨ n < place X M (i+2))
      (e : Rep {x | R < x ∧ x ∈ strict P X M B i} h n) :
      Rep {x | R < x ∧ x ∈ ordinary P X M B L} h n := by
    obtain ⟨x, he, hs⟩ := e
    refine ⟨x, fun j => ⟨(he j).1, ?_⟩, hs⟩
    rcases bound with rfl | lt
    · exact strict_subset _ _ _ _ _ (he j).2
    have le : x j ≤ n :=
      (single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans_eq hs
    exact two_extra s (he j).2 (le.trans_lt lt) _
  suffices ∀ i, (i = L ∨ n < place X M (i+2)) →
      Rep {x | R < x ∧ x ∈ ordinary P X M B L} h n from this L (.inl rfl)
  intro i bound
  induction i with
  | zero =>
    apply lift 0 bound
    rw [show strict P X M B 0 = P by ext; simp [strict]]
    exact tail_exact op (by omega) R (wide.trans hn)
  | succ i ih =>
    by_cases room : h * (R + place X M (i + 1)) ≤ n
    · have strictCover := strict_full op (by omega) (by omega) hd s (i + 1)
      exact lift (i + 1) bound (tail_exact strictCover (by omega) R room)
    apply ih
    right
    have hR := high.le.trans (start_le (X := X) s.pos (i+1))
    have hM : 2 * h ≤ M := by have := s.large; omega
    rw [show i+2 = (i+1)+1 from rfl, place_succ X M (i+1)]
    exact (lt_of_not_ge room).trans_le (by
      linarith only [Nat.mul_le_mul_left h hR, Nat.mul_le_mul_left (place X M (i + 1)) hM])

end GrekosExact
