import Conjectures.FuTangHanZengGamma.Encoding
import Conjectures.FuTangHanZengGamma.GroupSum

/-!
# Proof of Conjecture 5.11 of Fu–Tang–Han–Zeng

The encodings of the 123-avoiding derangements split into groups (fibres of `key`); every
group polynomial is γ-positive with centre `n/2` (`group_gammaNonneg`), hence so is `G n`.
For even `n ≥ 2`, the group of the decreasing permutation (the pair of constant words `B…B`)
contributes `C_{n/2}² X^{n/2}`, so the central γ-coefficient is positive. Finally the γ-coefficients
of a polynomial with integer coefficients are integers (`gamma_int`).
-/

namespace FtzGamma

open Finset Polynomial

/-! ### The constant pair of words -/

/-- The pair of constant words `B…B`: the encoding of the decreasing permutation. -/
def constB (n : ℕ) : Word n := (fun _ => false, fun _ => false)

lemma bit_false (n j : ℕ) : bit (fun _ : Fin n => false) j = 0 := by
  unfold bit; split_ifs <;> rfl

lemma cnt_false (n a b : ℕ) : cnt (fun _ : Fin n => false) a b = 0 :=
  sum_eq_zero fun j _ => bit_false n j

lemma Phi_constB (n i : ℕ) : Phi (constB n) i = 0 := by
  simp [Phi, kA, constB, cnt_false]

lemma constB_mem {n : ℕ} (hn : Even n) : constB n ∈ goodWords n := by
  refine mem_goodWords.mpr ⟨?_, ?_, ?_⟩
  · simp [Balanced, constB, cnt_false]
  · intro i _
    simp [DyckAt, constB, cnt_false]
  · intro j _
    refine ⟨fun h => by simp [constB, bit_false] at h, fun h => ?_⟩
    obtain ⟨-, -, h⟩ := h
    rw [Psi, Phi_constB] at h
    obtain ⟨k, rfl⟩ := hn
    omega

lemma rr_constB {n : ℕ} : rr (constB n) = n / 2 := by
  refine rr_eq_iff le_rfl ⟨by rw [Phi_constB], ?_⟩ fun i h1 h2 => absurd h2 (by omega)
  rw [Psi, Phi_constB]
  omega

lemma Hh_constB (n i : ℕ) : Hh (constB n) i = 0 := by simp [Hh, constB, cnt_false]

lemma Jh_constB (n i : ℕ) : Jh (constB n) i = 0 := by simp [Jh, constB, cnt_false]

open Classical in
/-- The group of the constant words contributes `C_{n/2}² X^{n/2}`. -/
lemma group_constB {n : ℕ} (hn : Even n) :
    ∑ x ∈ (goodWords n).filter (fun x => key x = key (constB n)), (X : ℚ[X]) ^ excW x
      = X ^ (n / 2) * C ((bal (n / 2) 0 : ℚ) * bal (n / 2) 0) := by
  set D := central (constB n) (n / 2)
  have c₀ : GroupCtx (constB n) (n / 2) D 0 :=
    ⟨constB_mem hn, rr_constB, rfl, by simp [Hh_constB, Jh_constB]⟩
  have hM : (mixedSet n (n / 2) D).card = 0 := by
    have : n - n / 2 = n / 2 := by obtain ⟨k, rfl⟩ := hn; omega
    rw [card_eq_zero]; ext j; simp only [mixedSet, mem_filter, mem_Ico, notMem_empty, iff_false]
    omega
  have hL : (act (constB n)).card = 0 := by
    have := card_le_card c₀.act_sub; omega
  have ha : (2 * (0 : ℕ) : ℤ) = 0 - (mixedSet n (n / 2) D).card := by rw [hM]; simp
  rw [c₀.key_eq, group_sum_eq c₀ ha, hM, hL]
  simp [binPoly, forgetN_zero, ballotWeight]

lemma bal_zero_pos (r : ℕ) : 0 < bal r 0 := by
  induction r with
  | zero => simp [bal]
  | succ r ih => simp only [bal]; omega

/-! ### γ-positivity of `G n` -/

theorem exists_gamma_rat (n : ℕ) :
    ∃ γ : ℕ → ℚ, (∀ j, 0 ≤ γ j) ∧ (G n).map (Int.castRingHom ℚ) = gammaPoly n γ ∧
      (Even n → 0 < γ (n / 2)) := by
  classical
  have hsplit : (G n).map (Int.castRingHom ℚ) = ∑ k ∈ (goodWords n).image key,
      ∑ x ∈ (goodWords n).filter (fun x => key x = k), (X : ℚ[X]) ^ excW x := by
    rw [map_G_eq, sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem key hx)]
  have hgrp : ∀ k ∈ (goodWords n).image key,
      GammaNonneg n (∑ x ∈ (goodWords n).filter (fun x => key x = k), (X : ℚ[X]) ^ excW x) := by
    intro k hk
    obtain ⟨x₀, hx₀, rfl⟩ := mem_image.mp hk
    exact group_gammaNonneg hx₀
  by_cases hn : Even n
  · have hmem : key (constB n) ∈ (goodWords n).image key := mem_image_of_mem key (constB_mem hn)
    rw [← add_sum_erase _ _ hmem, group_constB hn] at hsplit
    obtain ⟨γ, hγ, hR⟩ := GammaNonneg.sum _ _ fun k hk => hgrp k (mem_of_mem_erase hk)
    set c : ℚ := (bal (n / 2) 0 : ℚ) * bal (n / 2) 0
    have hc : 0 < c := by have := bal_zero_pos (n / 2); positivity
    refine ⟨γ + fun j => if j = n / 2 then c else 0, fun j => ?_, ?_, ?_⟩
    · have := hγ j
      show 0 ≤ γ j + (if j = n / 2 then c else 0)
      split_ifs <;> linarith
    · rw [hsplit, hR, gammaPoly_add, add_comm (gammaPoly n γ)]
      congr 1
      rw [gammaPoly]
      simp only [apply_ite C, C_0, ite_mul, zero_mul]
      rw [sum_ite_eq' (range (n / 2 + 1)) (n / 2), ite_eq_left (by simp)]
      obtain ⟨k, rfl⟩ := hn
      rw [show k + k - 2 * ((k + k) / 2) = 0 by omega, pow_zero, mul_one, mul_comm]
    · intro _
      show 0 < γ (n / 2) + (if n / 2 = n / 2 then c else 0)
      rw [ite_eq_left rfl]
      linarith [hγ (n / 2)]
  · rw [hsplit]
    obtain ⟨γ, hγ, hR⟩ := GammaNonneg.sum _ _ hgrp
    exact ⟨γ, hγ, hR, fun h => absurd h hn⟩

/-! ### Integrality of the γ-coefficients -/

lemma coeff_gammaPoly (n : ℕ) (γ : ℕ → ℚ) {j : ℕ} (hj : j ≤ n / 2) :
    (gammaPoly n γ).coeff j = ∑ i ∈ range (j + 1), γ i * ((n - 2 * i).choose (j - i) : ℚ) := by
  rw [gammaPoly, finsetSum_coeff]
  have : ∀ i, (C (γ i) * X ^ i * (1 + X) ^ (n - 2 * i)).coeff j
      = if i ≤ j then γ i * ((n - 2 * i).choose (j - i) : ℚ) else 0 := by
    intro i
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_one_add_X_pow]
    split_ifs <;> simp
  simp only [this]
  rw [← sum_filter]
  congr 1
  ext i; simp only [mem_filter, mem_range]; omega

lemma gamma_int (n : ℕ) (P : ℤ[X]) (γ : ℕ → ℚ) (h : P.map (Int.castRingHom ℚ) = gammaPoly n γ) :
    ∀ j ≤ n / 2, ∃ z : ℤ, γ j = z := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    choose! z hz using fun i (hi : i < j) => ih i hi (by omega)
    have hc := congrArg (fun Q => Q.coeff j) h
    simp only [coeff_map, eq_intCast] at hc
    rw [coeff_gammaPoly n γ hj, sum_range_succ, Nat.sub_self, Nat.choose_zero_right,
      Nat.cast_one, mul_one] at hc
    refine ⟨P.coeff j - ∑ i ∈ range j, z i * ((n - 2 * i).choose (j - i) : ℤ), ?_⟩
    push_cast
    rw [hc, sum_congr rfl fun i hi => by rw [hz i (mem_range.mp hi)]]
    ring

/-! ### The conjecture -/

theorem main : Conjecture := by
  intro n
  obtain ⟨γ, hγ, hG, hpos⟩ := exists_gamma_rat n
  have hint := gamma_int n (G n) γ hG
  let γN : ℕ → ℕ := fun j => ⌊γ j⌋.toNat
  have hγN : ∀ j ≤ n / 2, (γN j : ℚ) = γ j := by
    intro j hj
    obtain ⟨z, hz⟩ := hint j hj
    have hz0 : 0 ≤ z := by have := hγ j; rw [hz] at this; exact_mod_cast this
    simp only [γN, hz, Int.floor_intCast]
    have := Int.toNat_of_nonneg hz0
    exact_mod_cast this
  refine ⟨γN, ?_, fun he _ => ?_⟩
  · apply map_injective (Int.castRingHom ℚ) (RingHom.injective_int _)
    rw [hG, gammaPoly, Polynomial.map_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj' : j ≤ n / 2 := by simpa [Nat.lt_succ_iff] using hj
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one,
      map_X, Polynomial.map_natCast]
    rw [← hγN j hj', ← C_eq_natCast]
  · have h1 := hpos he
    rw [← hγN (n / 2) le_rfl] at h1
    exact_mod_cast h1

end FtzGamma
