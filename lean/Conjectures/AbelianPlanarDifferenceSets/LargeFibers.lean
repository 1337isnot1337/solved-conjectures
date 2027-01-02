import Conjectures.AbelianPlanarDifferenceSets.Subproducts

/-!
# Orders with two large factors: fibres

Counts of the orders with prescribed common fixed order, prescribed small cofactor and either the
second axis prescribed or both axes oriented.
-/

namespace AbelianPlanarDifferenceSets

open Finset Eis
open scoped Classical

/-- One oriented axis, with the norm of the cofactor prescribed. -/
theorem one_axis_fiber {N : ℕ} (hN : 1 < N) (i : Bool) {T : ℝ} (hT : (#N.divisors : ℝ) ≤ T)
    (S : Finset ℕ) (hS : ∀ n ∈ S, ∃ (m : ℕ) (z : Eis), fac m i * z = fac n false ∧ nrm z = N) :
    (#S : ℝ) ≤ 24 * T ^ 2 := by
  have hex : ∀ n, ∃ (m : ℕ) (z : Eis), n ∈ S → fac m i * z = fac n false ∧ nrm z = N := by
    intro n
    by_cases hn : n ∈ S
    · obtain ⟨m, z, h⟩ := hS n hn
      exact ⟨m, z, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hn⟩
  choose m z hz using hex
  have hinj : Set.InjOn z S := by
    intro n hn n' hn' he
    obtain ⟨h1, h2⟩ := hz n hn
    obtain ⟨h3, -⟩ := hz n' hn'
    rw [← he] at h3
    have him : (z n).im ≠ 0 := by
      intro h0
      have h4 := congrArg QuadraticAlgebra.im h1
      unfold nrm at h2
      rw [h0] at h2
      have h5 : IsUnit (z n).re := by
        apply isUnit_of_dvd_one
        cases i
        · refine ⟨1, ?_⟩
          simp [fac, h0] at h4; linarith
        · refine ⟨-1, ?_⟩
          simp [fac, h0] at h4; linarith
      have h6 : (z n).re ^ 2 = 1 := by
        rcases Int.isUnit_iff.1 h5 with h | h <;> rw [h] <;> norm_num
      rw [h6] at h2
      norm_num at h2
      have : N = 1 := by exact_mod_cast h2.symm
      omega
    have h4 := congrArg QuadraticAlgebra.im h1
    have h5 := congrArg QuadraticAlgebra.im h3
    have h6 : (m n : ℤ) = m n' := by
      apply mul_right_cancel₀ him
      cases i <;> simp [fac] at h4 h5 <;> linarith
    have h7 : m n = m n' := by exact_mod_cast h6
    rw [h7] at h1
    have h8 := congrArg QuadraticAlgebra.re (h1.symm.trans h3)
    simpa [fac] using h8
  have h1 := eis_count (by omega : 0 < N) (S.image z) (fun w hw => by
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hw
    exact (hz n hn).2)
  rw [card_image_of_injOn hinj] at h1
  have hT0 : 0 ≤ T := (Nat.cast_nonneg _).trans hT
  calc (#S : ℝ) ≤ 24 * #N.divisors * #N.divisors := by exact_mod_cast h1
    _ ≤ 24 * T * T := by gcongr
    _ = _ := by ring

/-- Two oriented axes over a common fixed subgroup of order `b`, with cofactor of norm `K`. -/
theorem two_axes_fiber {b K X : ℕ} (hb : 0 < b) (hK : 0 < K)
    (hnd : (∃ m, 1 ≤ m ∧ K = v m) ∨ b ^ 2 < K) (hle : b ^ 2 ≤ 3 * K) (hKX : K ≤ 4 * X)
    (i j : Bool) {T : ℝ}
    (hT : ∀ R : ℕ, R ≠ 0 → R ≤ 100 * X ^ 4 → (#R.divisors : ℝ) ≤ T) (S : Finset ℕ)
    (hS : ∀ n ∈ S, ∃ (m₁ m₂ : ℕ) (z : Eis),
      fac m₁ i * fac m₂ j * z = ((b : ℤ) : Eis) * fac n false ∧
      nrm z = K ∧ 3 ≤ m₁ ∧ 3 ≤ m₂) : (#S : ℝ) ≤ 48 * T ^ 3 := by
  have hX : 1 ≤ X := by omega
  have hX4 : X ≤ X ^ 4 := Nat.le_self_pow (by norm_num) X
  have hX2 : X ^ 2 ≤ X ^ 4 := Nat.pow_le_pow_right hX (by norm_num)
  have hT1 : 1 ≤ T := by
    have := hT 1 one_ne_zero (by omega)
    simpa using this
  have hex : ∀ n, ∃ (m₁ m₂ : ℕ) (z : Eis), n ∈ S →
      fac m₁ i * fac m₂ j * z = ((b : ℤ) : Eis) * fac n false ∧ nrm z = K ∧ 3 ≤ m₁ ∧ 3 ≤ m₂ := by
    intro n
    by_cases hn : n ∈ S
    · obtain ⟨m₁, m₂, z, h⟩ := hS n hn
      exact ⟨m₁, m₂, z, fun _ => h⟩
    · exact ⟨0, 0, 0, fun h => absurd h hn⟩
  choose m₁ m₂ z hz using hex
  have hbZ : (0 : ℤ) < b := by exact_mod_cast hb
  have hKZ : (0 : ℤ) < K := by exact_mod_cast hK
  have hleZ : (b : ℤ) ^ 2 ≤ 3 * K := by exact_mod_cast hle
  have h1 : (#(S.image z) : ℝ) ≤ 24 * T ^ 2 := by
    have h2 := eis_count hK (S.image z) (fun w hw => by
      obtain ⟨n, hn, rfl⟩ := mem_image.1 hw
      exact (hz n hn).2.1)
    have h3 := hT K hK.ne' (by omega)
    calc (#(S.image z) : ℝ) ≤ 24 * #K.divisors * #K.divisors := by exact_mod_cast h2
      _ ≤ 24 * T * T := by gcongr
      _ = _ := by ring
  have h2 := card_le_fibers S (S.image z) z (fun n hn => mem_image_of_mem _ hn) (B := 2 * T)
    (fun w hw => by
      obtain ⟨n, hn, hw1⟩ := mem_image.1 hw
      obtain ⟨e1, e2, e3, e4⟩ := hz n hn
      rw [hw1] at e1 e2
      obtain ⟨B, C, hB, hC, hBC⟩ := coefficient_factor i j w
      have e5 := hBC _ _ _ _ e1
      rw [e2] at hB hC
      have him : w.im ≠ 0 := by
        intro h0
        have h3 : w.re ^ 2 = K := by rw [← e2]; unfold nrm; rw [h0]; ring
        have h4 : w.re ∣ (b : ℤ) := by
          have h5 := congrArg QuadraticAlgebra.im e1
          cases i <;> cases j <;> simp [fac, h0] at h5
          · exact ⟨(m₁ n : ℤ) + m₂ n + 1, by linarith⟩
          · exact ⟨(m₂ n : ℤ) - m₁ n, by linarith⟩
          · exact ⟨(m₁ n : ℤ) - m₂ n, by linarith⟩
          · exact ⟨-((m₁ n : ℤ) + m₂ n + 1), by linarith⟩
        rcases hnd with ⟨m, hm, h5⟩ | h5
        · exact v_ne_sq hm w.re (by rw [h3, h5])
        · have h6 := Int.natAbs_dvd_natAbs.2 h4
          rw [Int.natAbs_natCast] at h6
          have h7 := Nat.pow_le_pow_left (Nat.le_of_dvd hb h6) 2
          have h8 : ((w.re.natAbs ^ 2 : ℕ) : ℤ) = K := by rw [← h3]; simp
          have h9 : w.re.natAbs ^ 2 = K := by exact_mod_cast h8
          omega
      have hσ : ((if i = j then 1 else -1 : ℤ)) ^ 2 = 1 := by split_ifs <;> norm_num
      have hA3 : 3 * w.im ^ 2 ≤ 4 * K := by
        have := four_nrm w
        rw [e2] at this
        nlinarith [sq_nonneg (2 * w.re - w.im)]
      have hR : (if i = j then 1 else -1) * nrm w - (b : ℤ) * w.im ≠ 0 := by
        intro h0
        rw [h0] at e5
        have h6 : (K : ℤ) ^ 2 = b ^ 2 * w.im ^ 2 := by
          have h7 : (if i = j then 1 else -1) * nrm w = b * w.im := by linarith
          have h8 := congrArg (fun x => x ^ 2) h7
          simp only [mul_pow, hσ, one_mul] at h8
          rw [← e2]; exact h8
        have key : ∀ (m : ℕ) (C : ℤ), 3 ≤ m → 3 * C ^ 2 ≤ 4 * K → w.im * m + C ≠ 0 := by
          intro m C hm hC h7
          have hm' : (3 : ℤ) ≤ m := by exact_mod_cast hm
          have h8 : w.im ^ 2 * (m : ℤ) ^ 2 = C ^ 2 := by
            have : C = -(w.im * m) := by linarith
            rw [this]; ring
          have h9 : 3 * ((K : ℤ) ^ 2 * (m : ℤ) ^ 2) ≤ b ^ 2 * (4 * K) := by
            rw [h6]
            calc 3 * ((b : ℤ) ^ 2 * w.im ^ 2 * (m : ℤ) ^ 2) = b ^ 2 * (3 * C ^ 2) := by
                  rw [← h8]; ring
              _ ≤ _ := mul_le_mul_of_nonneg_left hC (by positivity)
          have h10 : (b : ℤ) ^ 2 * (4 * K) ≤ 3 * K * (4 * K) :=
            mul_le_mul_of_nonneg_right hleZ (by positivity)
          have h11 : (K : ℤ) ^ 2 * 9 ≤ (K : ℤ) ^ 2 * (m : ℤ) ^ 2 :=
            mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
          have : 0 < (K : ℤ) ^ 2 := by positivity
          nlinarith
        rcases mul_eq_zero.1 e5 with h7 | h7
        · exact key _ _ e3 hC h7
        · exact key _ _ e4 hB h7
      have h5 := axis_fiber hb.ne' i j w him hR (S.filter (fun n => z n = w)) (fun n hn => by
        obtain ⟨hn, he⟩ := mem_filter.1 hn
        have := (hz n hn).1
        rw [he] at this
        exact ⟨_, _, this⟩)
      have h6 : ((if i = j then 1 else -1) * nrm w - (b : ℤ) * w.im).natAbs ≤ 100 * X ^ 4 := by
        have h7 : |w.im| ≤ 2 * K := by
          apply abs_le_of_sq_le_sq _ (by positivity)
          nlinarith
        have h8 : (b : ℤ) ≤ 3 * K := by nlinarith
        have h9 : |(if i = j then 1 else -1) * nrm w - (b : ℤ) * w.im| ≤ K + 3 * K * (2 * K) := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, e2, Nat.abs_cast, Nat.abs_cast]
          have h10 : |(if i = j then 1 else -1 : ℤ)| = 1 := by split_ifs <;> norm_num
          rw [h10, one_mul]
          have : (b : ℤ) * |w.im| ≤ 3 * K * (2 * K) :=
            mul_le_mul h8 h7 (abs_nonneg _) (by positivity)
          linarith
        have h11 : ((if i = j then 1 else -1) * nrm w - (b : ℤ) * w.im).natAbs ≤
            K + 3 * K * (2 * K) := by
          have : (((if i = j then 1 else -1) * nrm w - (b : ℤ) * w.im).natAbs : ℤ) ≤
            K + 3 * K * (2 * K) := by rw [Int.natCast_natAbs]; exact h9
          exact_mod_cast this
        have h12 : K * K ≤ (4 * X) * (4 * X) := Nat.mul_le_mul hKX hKX
        nlinarith
      have h7 := hT _ (Int.natAbs_ne_zero.2 hR) h6
      calc _ ≤ ((2 * #((if i = j then 1 else -1) * nrm w - (b : ℤ) * w.im).natAbs.divisors : ℕ) :
            ℝ) := by exact_mod_cast h5
        _ ≤ 2 * T := by push_cast; linarith)
  calc (#S : ℝ) ≤ _ := h2
    _ ≤ 24 * T ^ 2 * (2 * T) := by gcongr
    _ = _ := by ring

end AbelianPlanarDifferenceSets
