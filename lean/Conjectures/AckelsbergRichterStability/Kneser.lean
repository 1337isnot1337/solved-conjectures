import Conjectures.AckelsbergRichterStability.FinStep
import Conjectures.PlagneExactOrder

/-!
# Consequences of Kneser's theorem

Kneser's theorem for finite cyclic groups is proved in `Conjectures.PlagneExactOrder`.
-/

namespace AckelsbergRichterStability

open Finset PlagneExactOrder
open scoped Pointwise

/-- Either the cyclic sum is a union of classes of a bounded modulus, or the loss in Kneser's
inequality is small. -/
theorem kneser_cases {Q D : ℕ} (hQ : 0 < Q) (hD : 0 < D) {X Y : Finset ℕ} (hX : X ⊆ range Q)
    (hY : Y ⊆ range Q) (hXn : X.Nonempty) (hYn : Y.Nonempty) :
    (∃ q, 0 < q ∧ q ≤ D ∧ q ∣ Q ∧
      ∀ s < Q, ∀ t < Q, s % q = t % q → s ∈ cyc Q X Y → t ∈ cyc Q X Y) ∨
    (#X : ℝ) + #Y - Q / D ≤ #(cyc Q X Y) := by
  classical
  have : NeZero Q := ⟨hQ.ne'⟩
  set A : Finset (ZMod Q) := X.image Nat.cast
  set B : Finset (ZMod Q) := Y.image Nat.cast
  have hT := cyc_subset hQ X Y
  have hAB : ((A + B : Finset (ZMod Q)) : Set (ZMod Q)) = hat Q (cyc Q X Y) := by
    rw [hat_cyc, coe_add]; simp [A, B, hat]
  have cA : #A = #X := by
    rw [← ncard_hat hX, ← Set.ncard_coe_finset]; simp [A, hat]
  have cB : #B = #Y := by
    rw [← ncard_hat hY, ← Set.ncard_coe_finset]; simp [B, hat]
  have cAB : #(A + B) = #(cyc Q X Y) := by
    rw [← ncard_hat hT, ← hAB, Set.ncard_coe_finset]
  have hst := stab_isFinSub (A + B)
  set K := hst.toAddSubgroup
  have hKc : (K : Set (ZMod Q)) = (stab (A + B) : Finset (ZMod Q)) := rfl
  obtain ⟨k1, -, k3⟩ := subgroup_spec K
  rw [hKc, Set.ncard_coe_finset] at k3
  have hi := index_pos K
  by_cases hD' : K.index ≤ D
  · refine .inl ⟨K.index, hi, hD', k1, fun s hs t ht hst hsT => ?_⟩
    have h1 : (s : ZMod Q) ∈ A + B := by
      rw [← mem_coe, hAB, mem_hat hT hs]; exact hsT
    have h2 : (t : ZMod Q) - s ∈ stab (A + B) := (mod_eq_iff_sub_mem K s t).2 hst.symm
    have h3 := add_stab_subset (A + B) h1 h2
    rw [show (s : ZMod Q) + (t - s) = t by ring, ← mem_coe, hAB, mem_hat hT ht] at h3
    exact h3
  · right
    have h1 := kneserHypothesis_holds Q A B (hXn.image _) (hYn.image _)
    have h0 := hst.zero_mem
    have h2 := card_le_card (subset_add_of_zero_mem (X := A) h0)
    have h3 := card_le_card (subset_add_of_zero_mem (X := B) h0)
    have h4 : #X + #Y ≤ #(cyc Q X Y) + #(stab (A + B)) := by omega
    have h5 : (#X : ℝ) + #Y ≤ #(cyc Q X Y) + #(stab (A + B)) := by exact_mod_cast h4
    have h6 : (#(stab (A + B)) : ℝ) ≤ Q / D := by
      rw [le_div_iff₀ (Nat.cast_pos.2 hD)]
      have : #(stab (A + B)) * D ≤ Q := by
        calc _ ≤ #(stab (A + B)) * K.index := Nat.mul_le_mul_left _ (not_le.1 hD').le
          _ = Q := by rw [mul_comm]; exact k3
      exact_mod_cast this
    linarith

/-- The direct lower bound if one summand meets every class of bounded modulus. -/
theorem kneser_lower {Q D : ℕ} (hQ : 0 < Q) (hD : 0 < D) {X Y : Finset ℕ} (hX : X ⊆ range Q)
    (hY : Y ⊆ range Q) (hXn : X.Nonempty)
    (hm : ∀ q > 0, q ≤ D → q ∣ Q → ∀ r < q, ∃ y ∈ Y, y % q = r) :
    min (Q : ℝ) (#X + #Y - Q / D) ≤ #(cyc Q X Y) := by
  obtain ⟨y₀, hy₀, -⟩ := hm 1 one_pos hD (one_dvd _) 0 one_pos
  rcases kneser_cases hQ hD hX hY hXn ⟨y₀, hy₀⟩ with ⟨q, h1, h2, h3, h4⟩ | h
  · refine min_le_of_left_le ?_
    have : range Q ⊆ cyc Q X Y := by
      intro t ht
      have ht := mem_range.1 ht
      obtain ⟨x, hx⟩ := hXn
      have hxQ := mem_range.1 (hX hx)
      have hxq := Nat.div_add_mod x q
      have hxq' := Nat.mod_lt x h1
      obtain ⟨y, hy, hyt⟩ := hm q h1 h2 h3 ((t + (q - x % q)) % q) (Nat.mod_lt _ h1)
      refine h4 ((x + y) % Q) (Nat.mod_lt _ hQ) t ht ?_ (mem_cyc.2 ⟨x, hx, y, hy, rfl⟩)
      rw [Nat.mod_mod_of_dvd _ h3, Nat.add_mod, hyt, ← Nat.add_mod,
        show x + (t + (q - x % q)) = t + q + q * (x / q) by omega, Nat.add_mul_mod_self_left,
        Nat.add_mod_right]
    have := card_le_card this
    rw [card_range] at this
    exact_mod_cast this
  · exact min_le_of_right_le h

end AckelsbergRichterStability
