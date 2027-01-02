import Conjectures.AbelianPlanarDifferenceSets.Eisenstein
import Conjectures.ErdosHananiSignedCesaro.Cells

/-!
# Elementary counting lemmas

The divisor bound, roots of split quadratic congruences in an interval, and quotients of solutions
of quadratic congruences.
-/

namespace AbelianPlanarDifferenceSets

open Finset
open scoped Classical

/-- The divisor bound `τ(n) = O_ε(n ^ ε)`. -/
theorem divisor_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, n ≠ 0 → (#n.divisors : ℝ) ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨J, hJ⟩ := exists_nat_gt (1 / ε)
  have hJ0 : (0 : ℝ) < J := lt_trans (by positivity) hJ
  obtain ⟨P, hP, h⟩ := ErdosHananiSignedCesaro.card_divisors_pow_le J
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  refine ⟨(P : ℝ) ^ (1 / (J : ℝ)), Real.one_le_rpow hP1 (by positivity), fun n hn => ?_⟩
  have h1 : ((#n.divisors : ℝ)) ^ J ≤ P * n := by exact_mod_cast h n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  have h2 : (#n.divisors : ℝ) = ((#n.divisors : ℝ) ^ J) ^ (1 / (J : ℝ)) := by
    rw [one_div]
    exact (Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (by exact_mod_cast hJ0.ne')).symm
  rw [h2]
  calc _ ≤ ((P : ℝ) * n) ^ (1 / (J : ℝ)) :=
        Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg _) _) h1 (by positivity)
    _ = (P : ℝ) ^ (1 / (J : ℝ)) * (n : ℝ) ^ (1 / (J : ℝ)) :=
      Real.mul_rpow (by positivity) (by positivity)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le hn1
      rw [div_le_iff₀ hJ0]
      rw [div_lt_iff₀ hε] at hJ
      linarith

/-- Integers in an interval that are pairwise congruent modulo `q`. -/
theorem card_congruent_le {S : Finset ℤ} {A : ℤ} {L q : ℕ} (hq : 0 < q)
    (hS : ∀ x ∈ S, A ≤ x ∧ x < A + L) (hc : ∀ x ∈ S, ∀ y ∈ S, (q : ℤ) ∣ x - y) :
    #S ≤ L / q + 1 := by
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  rw [← card_range (L / q + 1)]
  apply card_le_card_of_injOn (fun x => ((x - A) / q).toNat)
  · intro x hx
    obtain ⟨h1, h2⟩ := hS x hx
    refine mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le ?_))
    rw [Int.toNat_le, Int.natCast_div]
    exact Int.ediv_le_ediv hq' (by linarith)
  · intro x hx y hy hxy
    have hx' := (hS x hx).1
    have hy' := (hS y hy).1
    have h1 : (x - A) / q = (y - A) / q := by
      have a1 : 0 ≤ (x - A) / (q : ℤ) := Int.ediv_nonneg (by linarith) hq'.le
      have a2 : 0 ≤ (y - A) / (q : ℤ) := Int.ediv_nonneg (by linarith) hq'.le
      rw [← Int.toNat_of_nonneg a1, ← Int.toNat_of_nonneg a2]
      exact congrArg Nat.cast hxy
    have h2 : (x - A) % q = (y - A) % q := by
      apply (Int.emod_emod_of_dvd _ dvd_rfl).symm.trans
      have := Int.ModEq.symm ((Int.modEq_iff_dvd).2 (show (q : ℤ) ∣ (x - A) - (y - A) by
        rw [sub_sub_sub_cancel_right]; exact hc x hx y hy))
      rw [Int.emod_emod]; exact this
    have h3 := Int.emod_add_mul_ediv (x - A) q
    have h4 := Int.emod_add_mul_ediv (y - A) q
    rw [h1, h2] at h3
    linarith

/-- Solutions of `(x - α) (x - β) ≡ 0 mod r` in an interval of length `L`, when the common divisors
of `r` and `β - α` are at most `J`. -/
theorem roots_interval {r : ℕ} (hr : 0 < r) (α β A : ℤ) (L J : ℕ)
    (hJ : ∀ e : ℕ, e ∣ r → (e : ℤ) ∣ β - α → e ≤ J) :
    #((Ico A (A + L)).filter (fun x => (r : ℤ) ∣ (x - α) * (x - β))) ≤
      #r.divisors * (J * L / r + 1) := by
  rw [mul_comm]
  refine (card_le_mul_card_image (f := fun x : ℤ => Int.gcd (x - α) r) _ (J * L / r + 1) ?_).trans
    (Nat.mul_le_mul_left _ (card_le_card ?_))
  · intro d hd
    obtain ⟨x0, hx0, hd0⟩ := mem_image.1 hd
    have hdr : d ∣ r := by
      rw [← hd0]; exact Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right _ _)
    obtain ⟨e, he⟩ := hdr
    have hd1 : 0 < d := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at he; omega
    have he1 : 0 < e := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at he; omega
    have key : ∀ x : ℤ, (r : ℤ) ∣ (x - α) * (x - β) → Int.gcd (x - α) r = d →
        (d : ℤ) ∣ x - α ∧ (e : ℤ) ∣ x - β := by
      intro x h1 h2
      have h3 : (d : ℤ) ∣ x - α := by rw [← h2]; exact Int.gcd_dvd_left _ _
      refine ⟨h3, ?_⟩
      obtain ⟨y, hy⟩ := h3
      have hco : IsCoprime (e : ℤ) y := by
        rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
        have h4 : Int.gcd ((d : ℤ) * y) ((d : ℤ) * e) = d := by
          rw [he, hy] at h2
          push_cast at h2
          exact h2
        rw [Int.gcd_mul_left] at h4
        simp only [Int.natAbs_natCast] at h4
        exact Nat.eq_of_mul_eq_mul_left hd1 (by rw [mul_one]; exact h4)
      have h5 : (e : ℤ) ∣ y * (x - β) := by
        have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd1.ne'
        apply (mul_dvd_mul_iff_left hd').1
        rw [hy, he] at h1
        push_cast at h1
        rwa [mul_assoc] at h1
      exact hco.dvd_of_dvd_mul_left h5
    set q := Nat.lcm d e with hq
    have hq1 : 0 < q := Nat.lcm_pos hd1 he1
    have hrq : r ≤ J * q := by
      have h1 : Nat.gcd d e * q = r := by rw [hq, Nat.gcd_mul_lcm, he]
      obtain ⟨h2, h3⟩ := key x0 (mem_filter.1 hx0).2 hd0
      have h4 : Nat.gcd d e ≤ J := by
        apply hJ _ ((Nat.gcd_dvd_left d e).trans ⟨e, he⟩)
        have h5 : ((Nat.gcd d e : ℕ) : ℤ) ∣ x0 - α :=
          (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left d e)).trans h2
        have h6 : ((Nat.gcd d e : ℕ) : ℤ) ∣ x0 - β :=
          (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right d e)).trans h3
        have := dvd_sub h5 h6
        ring_nf at this ⊢; exact this
      rw [← h1]; exact Nat.mul_le_mul_right _ h4
    refine (card_congruent_le (A := A) (L := L) hq1 ?_ ?_).trans ?_
    · intro x hx
      exact mem_Ico.1 (mem_filter.1 (mem_filter.1 hx).1).1
    · intro x hx y hy
      obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
      obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
      obtain ⟨a1, a2⟩ := key x (mem_filter.1 hx1).2 hx2
      obtain ⟨b1, b2⟩ := key y (mem_filter.1 hy1).2 hy2
      rw [Int.natCast_dvd]
      apply Nat.lcm_dvd
      · rw [← Int.natCast_dvd]; have := dvd_sub a1 b1; ring_nf at this ⊢; exact this
      · rw [← Int.natCast_dvd]; have := dvd_sub a2 b2; ring_nf at this ⊢; exact this
    · apply Nat.add_le_add_right
      rcases Nat.eq_zero_or_pos J with hJ0 | hJ0
      · rw [hJ0, zero_mul] at hrq; omega
      calc L / q = J * L / (J * q) := (Nat.mul_div_mul_left _ _ hJ0).symm
        _ ≤ J * L / r := Nat.div_le_div_left hrq hr
  · intro d hd
    obtain ⟨x, -, rfl⟩ := mem_image.1 hd
    exact Nat.mem_divisors.2 ⟨Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right _ _), hr.ne'⟩

/-- Two real numbers `u + w √K` of the same positive norm whose quotient has integral coordinates
differ by a factor of at least two. -/
theorem quotient_gap {K : ℕ} {r : ℤ} (hr : 0 < r) {u₁ w₁ u₂ w₂ : ℤ} (hu₁ : 0 < u₁) (hw₁ : 0 < w₁)
    (hu₂ : 0 < u₂) (hw₂ : 0 < w₂) (h₁ : u₁ ^ 2 - K * w₁ ^ 2 = r) (h₂ : u₂ ^ 2 - K * w₂ ^ 2 = r)
    (hA : r ∣ u₁ * u₂ - K * w₁ * w₂)
    (hlt : (u₂ : ℝ) + w₂ * Real.sqrt K < u₁ + w₁ * Real.sqrt K) :
    2 * ((u₂ : ℝ) + w₂ * Real.sqrt K) ≤ u₁ + w₁ * Real.sqrt K := by
  obtain ⟨A, hA⟩ := hA
  have hs : Real.sqrt K ^ 2 = K := Real.sq_sqrt (by positivity)
  have hs0 := Real.sqrt_nonneg (K : ℝ)
  set s := Real.sqrt K
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have b1 : (0 : ℝ) < u₁ := by exact_mod_cast hu₁
  have b2 : (0 : ℝ) < w₁ := by exact_mod_cast hw₁
  have b3 : (0 : ℝ) < u₂ := by exact_mod_cast hu₂
  have b4 : (0 : ℝ) < w₂ := by exact_mod_cast hw₂
  have e1 : ((u₁ : ℝ) + w₁ * s) * (u₁ - w₁ * s) = r := by
    have : (u₁ : ℝ) ^ 2 - K * w₁ ^ 2 = r := by exact_mod_cast h₁
    rw [← this, ← hs]; ring
  have e2 : ((u₂ : ℝ) + w₂ * s) * (u₂ - w₂ * s) = r := by
    have : (u₂ : ℝ) ^ 2 - K * w₂ ^ 2 = r := by exact_mod_cast h₂
    rw [← this, ← hs]; ring
  have e3 : ((u₁ : ℝ) + w₁ * s) * (u₂ - w₂ * s) + (u₁ - w₁ * s) * (u₂ + w₂ * s) = 2 * (r * A) := by
    have : (u₁ : ℝ) * u₂ - K * w₁ * w₂ = r * A := by exact_mod_cast hA
    rw [← this, ← hs]; ring
  have p1 : 0 < (u₁ : ℝ) + w₁ * s := by positivity
  have p2 : 0 < (u₂ : ℝ) + w₂ * s := by positivity
  set x := (u₁ : ℝ) + w₁ * s
  set y := (u₂ : ℝ) + w₂ * s
  have f1 : (u₁ : ℝ) - w₁ * s = r / x := by rw [eq_div_iff p1.ne', mul_comm]; exact e1
  have f2 : (u₂ : ℝ) - w₂ * s = r / y := by rw [eq_div_iff p2.ne', mul_comm]; exact e2
  rw [f1, f2] at e3
  have e4 : x ^ 2 + y ^ 2 = 2 * A * (x * y) := by
    field_simp at e3
    linarith
  have hA1 : (1 : ℝ) < A := by
    by_contra hcon
    push Not at hcon
    have : 2 * (A : ℝ) * (x * y) ≤ 2 * 1 * (x * y) := by gcongr
    nlinarith [sq_pos_of_pos (sub_pos.2 hlt)]
  have hA2 : (2 : ℝ) ≤ A := by
    have : 1 < A := by exact_mod_cast hA1
    exact_mod_cast this
  by_contra hcon
  push Not at hcon
  have : 2 * 2 * (x * y) ≤ 2 * (A : ℝ) * (x * y) := by gcongr
  nlinarith

/-- A solution `t` of `t w ≡ u` modulo `r`. -/
theorem exists_ratio {r : ℕ} (hr : 0 < r) {u w : ℤ} (hw : IsCoprime w (r : ℤ)) :
    ∃ t : ℤ, 0 ≤ t ∧ t < r ∧ (r : ℤ) ∣ t * w - u := by
  obtain ⟨a, b, hab⟩ := hw
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  refine ⟨(u * a) % r, Int.emod_nonneg _ hr'.ne', Int.emod_lt_of_pos _ hr', ?_⟩
  have h1 := Int.emod_add_mul_ediv (u * a) r
  refine ⟨-(u * a / r) * w - u * b, ?_⟩
  have h2 : (u * a) % r = u * a - r * (u * a / r) := by linarith
  rw [h2]
  linear_combination u * hab

end AbelianPlanarDifferenceSets
