import Conjectures.AbelianPlanarDifferenceSets.Cases

/-!
# Orders with prescribed axis data

Two counting lemmas: the orders `n` with two oriented axes and a prescribed Eisenstein cofactor,
and the orders `n` with two prescribed axis orders.
-/

namespace AbelianPlanarDifferenceSets

open Finset
open scoped Classical

/-- A uniform form of the divisor bound, with the logarithmic factor absorbed. -/
theorem sub_bound {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 1 ≤ C ∧ ∀ X : ℕ, 1 ≤ X →
    (∀ R : ℕ, R ≠ 0 → R ≤ 100 * X ^ 4 → (#R.divisors : ℝ) ≤ C * (X : ℝ) ^ ε) ∧
      (Nat.log 2 (100 * X ^ 4) : ℝ) + 1 ≤ C * (X : ℝ) ^ ε := by
  obtain ⟨C, hC, h⟩ := divisor_bound (show 0 < ε / 4 by positivity)
  refine ⟨C * (100 : ℝ) ^ (ε / 4), one_le_mul_of_one_le_of_one_le hC
    (Real.one_le_rpow (by norm_num) (by positivity)), fun X hX => ?_⟩
  have key : ∀ R : ℕ, R ≠ 0 → R ≤ 100 * X ^ 4 →
      (#R.divisors : ℝ) ≤ C * (100 : ℝ) ^ (ε / 4) * (X : ℝ) ^ ε := by
    intro R hR hRX
    refine (h R hR).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    have h1 : (R : ℝ) ≤ 100 * (X : ℝ) ^ 4 := by exact_mod_cast hRX
    refine (Real.rpow_le_rpow (by positivity) h1 (by positivity)).trans (le_of_eq ?_)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul
      (by positivity)]
    congr 2
    push_cast; ring
  refine ⟨key, ?_⟩
  have h2 : 100 * X ^ 4 ≠ 0 := by positivity
  have h3 := key (2 ^ Nat.log 2 (100 * X ^ 4)) (by positivity) (Nat.pow_log_le_self 2 h2)
  rw [Nat.divisors_prime_pow Nat.prime_two, card_map, card_range] at h3
  exact_mod_cast h3

/-- The number of integral divisors. -/
theorem card_int_divisors {R : ℤ} (hR : R ≠ 0) (S : Finset ℤ) (hS : ∀ x ∈ S, x ∣ R) :
    #S ≤ 2 * #R.natAbs.divisors := by
  have h1 : S ⊆ R.natAbs.divisors.image (fun k : ℕ => (k : ℤ)) ∪
      R.natAbs.divisors.image (fun k : ℕ => -(k : ℤ)) := by
    intro x hx
    have h2 : x.natAbs ∈ R.natAbs.divisors :=
      Nat.mem_divisors.2 ⟨Int.natAbs_dvd_natAbs.2 (hS x hx), Int.natAbs_ne_zero.2 hR⟩
    rcases Int.natAbs_eq x with h3 | h3
    · exact mem_union_left _ (mem_image.2 ⟨_, h2, h3.symm⟩)
    · exact mem_union_right _ (mem_image.2 ⟨_, h2, h3.symm⟩)
  refine (card_le_card h1).trans ((card_union_le _ _).trans ?_)
  have h2 := card_image_le (s := R.natAbs.divisors) (f := fun k : ℕ => (k : ℤ))
  have h3 := card_image_le (s := R.natAbs.divisors) (f := fun k : ℕ => -(k : ℤ))
  omega

open Eis in
/-- The factorization of the coefficient of `ω`. -/
theorem coefficient_factor (α β : Bool) (z : Eis) : ∃ B C : ℤ,
    3 * B ^ 2 ≤ 4 * nrm z ∧ 3 * C ^ 2 ≤ 4 * nrm z ∧ ∀ (g : ℤ) (a b n : ℕ),
    fac a α * fac b β * z = (g : Eis) * fac n false →
      (z.im * a + C) * (z.im * b + B) = (if α = β then 1 else -1) * nrm z - g * z.im := by
  have b1 : 3 * z.re ^ 2 ≤ 4 * nrm z := by
    unfold nrm; nlinarith [sq_nonneg (2 * z.im - z.re)]
  have b2 : 3 * (z.im - z.re) ^ 2 ≤ 4 * nrm z := by
    unfold nrm; nlinarith [sq_nonneg (z.im + z.re)]
  cases α <;> cases β
  · refine ⟨z.im - z.re, z.im - z.re, b2, b2, fun g a b n h => ?_⟩
    have h1 := congrArg QuadraticAlgebra.im h
    simp [fac] at h1
    simp [nrm]
    linear_combination z.im * h1
  · refine ⟨z.re, z.im - z.re, b1, b2, fun g a b n h => ?_⟩
    have h1 := congrArg QuadraticAlgebra.im h
    simp [fac] at h1
    simp [nrm]
    linear_combination z.im * h1
  · refine ⟨z.im - z.re, z.re, b2, b1, fun g a b n h => ?_⟩
    have h1 := congrArg QuadraticAlgebra.im h
    simp [fac] at h1
    simp [nrm]
    linear_combination z.im * h1
  · refine ⟨z.re, z.re, b1, b1, fun g a b n h => ?_⟩
    have h1 := congrArg QuadraticAlgebra.im h
    simp [fac] at h1
    simp [nrm]
    linear_combination z.im * h1

open Eis in
/-- Orders with a prescribed cofactor `z` of two oriented axes. -/
theorem axis_fiber {g : ℕ} (hg : g ≠ 0) (α β : Bool) (z : Eis) (hz : z.im ≠ 0)
    (hR : (if α = β then 1 else -1) * nrm z - g * z.im ≠ 0) (S : Finset ℕ)
    (hS : ∀ n ∈ S, ∃ a b : ℕ, fac a α * fac b β * z = ((g : ℤ) : Eis) * fac n false) :
    #S ≤ 2 * #((if α = β then 1 else -1) * nrm z - g * z.im).natAbs.divisors := by
  obtain ⟨B, C, -, -, hBC⟩ := coefficient_factor α β z
  have hex : ∀ n, ∃ a b : ℕ, n ∈ S → fac a α * fac b β * z = ((g : ℤ) : Eis) * fac n false := by
    intro n
    by_cases hn : n ∈ S
    · obtain ⟨a, b, h⟩ := hS n hn
      exact ⟨a, b, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hn⟩
  choose a b hab using hex
  rw [← card_image_of_injOn (s := S) (f := fun n => z.im * a n + C)]
  · apply card_int_divisors hR
    intro x hx
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hx
    exact ⟨_, (hBC _ _ _ _ (hab n hn)).symm⟩
  · intro n hn n' hn' he
    have h1 := hBC _ _ _ _ (hab n hn)
    have h2 := hBC _ _ _ _ (hab n' hn')
    have he : z.im * a n + C = z.im * a n' + C := he
    have h3 : a n = a n' := by
      have : z.im * (a n : ℤ) = z.im * a n' := by linarith
      exact_mod_cast mul_left_cancel₀ hz this
    have h4 : b n = b n' := by
      rw [← he] at h2
      have h5 : z.im * (a n : ℤ) + C ≠ 0 := by
        intro h0; rw [h0, zero_mul] at h1; exact hR h1.symm
      have h6 := mul_left_cancel₀ h5 (h1.trans h2.symm)
      have : z.im * (b n : ℤ) = z.im * b n' := by linarith
      exact_mod_cast mul_left_cancel₀ hz this
    have h5 := hab n hn
    rw [h3, h4, hab n' hn'] at h5
    have h6 := congrArg QuadraticAlgebra.re (intCast_cancel (by exact_mod_cast hg) h5)
    simp [fac] at h6
    exact h6.symm

open Eis in
/-- Orders with two oriented axes and one prescribed order `t` on the third. -/
theorem two_oriented_count {X g t : ℕ} {T : ℝ} (hX : t ^ 2 ≤ X) (hT1 : 1 ≤ T)
    (hT : ∀ R : ℕ, R ≠ 0 → R ≤ 100 * X ^ 4 → (#R.divisors : ℝ) ≤ T) (S : Finset ℕ)
    (hS : ∀ n ∈ S, ∃ b c ft fb fc, AxisData n g t b c ft fb fc ∧ Orient n b ∧ Orient n c) :
    (#S : ℝ) ≤ 192 * T ^ 3 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨n0, hn0⟩
  · rw [card_empty, Nat.cast_zero]; positivity
  obtain ⟨b0, c0, ft0, fb0, fc0, h0, -, -⟩ := hS n0 hn0
  have hg := h0.hg
  have ht2 := h0.a2
  have hg0 : g ≠ 0 := by rcases hg with h | h <;> omega
  have hX1 : 4 ≤ X := by nlinarith
  have hX4 : X ≤ X ^ 4 := Nat.le_self_pow (by norm_num) X
  have hvt : v t ≤ 3 * X := by unfold v; nlinarith
  have hvg : 4 * (g : ℤ) ^ 2 < 3 * (v t : ℕ) := by
    rcases h0.hmod with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := v_strictMono.monotone ht2
      have e : v 2 = 7 := rfl
      rw [h1]; push_cast; omega
    · have : 4 ≤ t := by have := h0.am; omega
      have := v_strictMono.monotone this
      have e : v 4 = 21 := rfl
      rw [h1]; push_cast; omega
  have hex : ∀ n, ∃ (i j : Bool) (z : Eis), n ∈ S → nrm z = (v t : ℕ) ∧
      ∃ a b : ℕ, fac a i * fac b j * z = ((g : ℤ) : Eis) * fac n false := by
    intro n
    by_cases hn : n ∈ S
    · obtain ⟨b, c, ft, fb, fc, h, ob, oc⟩ := hS n hn
      obtain ⟨i, db⟩ := exists_fac_dvd ob
      obtain ⟨j, dc⟩ := exists_fac_dvd oc
      obtain ⟨z, h1, h2⟩ := two_factor (b := g) (h₁ := fb) (h₂ := fc) (by exact_mod_cast hg0) db dc
        (by rw [nrm_fac, h.hb]; push_cast; rfl) (by rw [nrm_fac, h.hc]; push_cast; rfl)
        (Nat.isCoprime_iff_coprime.2 h.hbc)
      refine ⟨i, j, z, fun _ => ⟨?_, b, c, h1⟩⟩
      have h3 : (fb : ℤ) * fc ≠ 0 := by
        have := h.fb1
        have := h.fc1
        positivity
      apply mul_left_cancel₀ h3
      rw [h2, nrm_fac, h.hn, h.ha]; push_cast; ring
    · exact ⟨false, false, 0, fun h => absurd h hn⟩
  choose i j z hz using hex
  have hmaps : ∀ n ∈ S, (i n, j n) ∈ (univ : Finset (Bool × Bool)) := fun _ _ => mem_univ _
  have hfib : ∀ q ∈ (univ : Finset (Bool × Bool)),
      ((#(S.filter (fun n => (i n, j n) = q)) : ℕ) : ℝ) ≤ 48 * T ^ 3 := by
    rintro ⟨α, β⟩ -
    set S' := S.filter (fun n => (i n, j n) = (α, β))
    have hS' : ∀ n ∈ S', nrm (z n) = (v t : ℕ) ∧
        ∃ a b : ℕ, fac a α * fac b β * z n = ((g : ℤ) : Eis) * fac n false := by
      intro n hn
      obtain ⟨hn, he⟩ := mem_filter.1 hn
      rw [Prod.mk.injEq] at he
      have := hz n hn
      rwa [he.1, he.2] at this
    have h1 : (#(S'.image z) : ℝ) ≤ 24 * T ^ 2 := by
      have h2 := eis_count (v_pos t) (S'.image z) (fun w hw => by
        obtain ⟨n, hn, rfl⟩ := mem_image.1 hw
        exact (hS' n hn).1)
      have h3 := hT (v t) (v_pos t).ne' (by omega)
      calc (#(S'.image z) : ℝ) ≤ 24 * #(v t).divisors * #(v t).divisors := by exact_mod_cast h2
        _ ≤ 24 * T * T := by gcongr
        _ = _ := by ring
    have h4 : ∀ w ∈ S'.image z, ((#(S'.filter (fun n => z n = w)) : ℕ) : ℝ) ≤ 2 * T := by
      intro w hw
      obtain ⟨n1, hn1, hw1⟩ := mem_image.1 hw
      have hnw : nrm w = (v t : ℕ) := by rw [← hw1]; exact (hS' n1 hn1).1
      have h4w := four_nrm w
      have him : w.im ≠ 0 := by
        intro h0
        have : nrm w = w.re ^ 2 := by unfold nrm; rw [h0]; ring
        exact v_ne_sq (by omega) w.re (this.symm.trans hnw)
      rw [hnw] at h4w
      have hv0 : (7 : ℤ) ≤ (v t : ℕ) := by
        have := v_strictMono.monotone ht2
        have e : v 2 = 7 := rfl
        omega
      have hsq3 : 3 * w.im ^ 2 ≤ 4 * (v t : ℕ) := by nlinarith [sq_nonneg (2 * w.re - w.im)]
      have hσ : ((if α = β then 1 else -1 : ℤ)) ^ 2 = 1 := by split_ifs <;> norm_num
      have hR0 : (if α = β then 1 else -1) * nrm w - g * w.im ≠ 0 := by
        intro h0
        have h5 : ((v t : ℕ) : ℤ) ^ 2 = (g : ℤ) ^ 2 * w.im ^ 2 := by
          have h6 : (if α = β then 1 else -1) * nrm w = g * w.im := by linarith
          have h7 := congrArg (fun x => x ^ 2) h6
          simp only [mul_pow, hσ, one_mul] at h7
          rw [← hnw]; exact h7
        have h8 : (g : ℤ) ^ 2 * (3 * w.im ^ 2) ≤ (g : ℤ) ^ 2 * (4 * (v t : ℕ)) :=
          mul_le_mul_of_nonneg_left hsq3 (by positivity)
        nlinarith
      have h5 := axis_fiber hg0 α β w him hR0 (S'.filter (fun n => z n = w)) (fun n hn => by
        obtain ⟨hn, he⟩ := mem_filter.1 hn
        have := (hS' n hn).2
        rwa [he] at this)
      have h6 : ((if α = β then 1 else -1) * nrm w - g * w.im).natAbs ≤ 100 * X ^ 4 := by
        have h7 : |w.im| ≤ (v t : ℕ) := by
          apply abs_le_of_sq_le_sq _ (by positivity)
          nlinarith
        have h8 : (g : ℤ) ≤ 3 := by rcases hg with rfl | rfl <;> norm_num
        have h9 : |(if α = β then 1 else -1) * nrm w - g * w.im| ≤ 4 * (v t : ℕ) := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, hnw, Nat.abs_cast, Nat.abs_cast]
          have h10 : |(if α = β then 1 else -1 : ℤ)| = 1 := by split_ifs <;> norm_num
          rw [h10]
          have : (g : ℤ) * |w.im| ≤ 3 * (v t : ℕ) :=
            mul_le_mul h8 h7 (abs_nonneg _) (by norm_num)
          linarith
        have h11 : (((if α = β then 1 else -1) * nrm w - g * w.im).natAbs : ℤ) ≤
            4 * (v t : ℕ) := by rw [Int.natCast_natAbs]; exact h9
        have h12 : ((if α = β then 1 else -1) * nrm w - g * w.im).natAbs ≤ 4 * v t := by
          exact_mod_cast h11
        omega
      have h7 := hT _ (Int.natAbs_ne_zero.2 hR0) h6
      calc _ ≤ ((2 * #((if α = β then 1 else -1) * nrm w - g * w.im).natAbs.divisors : ℕ) : ℝ) := by
            exact_mod_cast h5
        _ ≤ 2 * T := by push_cast; linarith
    rw [card_eq_sum_card_image z S', Nat.cast_sum]
    refine (sum_le_sum h4).trans ?_
    rw [sum_const, nsmul_eq_mul]
    calc _ ≤ 24 * T ^ 2 * (2 * T) := by gcongr
      _ = _ := by ring
  rw [card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
  refine (sum_le_sum hfib).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
  push_cast; ring

/-- Orders up to `X` with two prescribed axis orders. -/
theorem two_fixed_count {X g p q : ℕ} {T : ℝ} (hX : 1 ≤ X)
    (hT : ∀ R : ℕ, R ≠ 0 → R ≤ 100 * X ^ 4 → (#R.divisors : ℝ) ≤ T)
    (hL : (Nat.log 2 (100 * X ^ 4) : ℝ) + 1 ≤ T) (S : Finset ℕ)
    (hS : ∀ n ∈ S, n ≤ X ∧ ∃ w fp fq fw, AxisData n g p q w fp fq fw) :
    (#S : ℝ) ≤ 5 * T ^ 3 := by
  have hX4 : X ^ 2 ≤ X ^ 4 := Nat.pow_le_pow_right hX (by norm_num)
  have hXX : X ≤ X ^ 2 := Nat.le_self_pow (by norm_num) X
  have hT1 : 1 ≤ T := by
    have := hT 1 one_ne_zero (by omega)
    simpa using this
  rcases S.eq_empty_or_nonempty with rfl | ⟨n0, hn0⟩
  · rw [card_empty, Nat.cast_zero]; positivity
  obtain ⟨-, w0, fp, fq, fw0, h0⟩ := hS n0 hn0
  have hg0 : 0 < g := by rcases h0.hg with h | h <;> omega
  have hfp := h0.fa1
  have hfq := h0.fb1
  have hKm : (fp * fq) % 3 = 1 := by rw [Nat.mul_mod, h0.fa_mod, h0.swap.fa_mod]
  have hK2 : 2 ≤ fp * fq := by nlinarith
  obtain ⟨k, hk⟩ : ∃ k, fp * fq = k + 1 := ⟨fp * fq - 1, by omega⟩
  have hk0 : 0 < 3 * k := by omega
  have hco : (fp * fq).Coprime (3 * k) := by
    apply Nat.Coprime.mul_right
    · apply Nat.Coprime.symm
      rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]; omega
    · rw [hk]; exact (Nat.coprime_self_add_left.2 (Nat.coprime_one_left k))
  have hex : ∀ U, ∃ V : ℕ, U ∈ S.image (fun n => 2 * n + 1) →
      0 < V ∧ U ^ 2 = fp * fq * V ^ 2 + 3 * k := by
    intro U
    by_cases hU : U ∈ S.image (fun n => 2 * n + 1)
    · obtain ⟨n, hn, rfl⟩ := mem_image.1 hU
      obtain ⟨-, w, fp', fq', fw, h⟩ := hS n hn
      have e1 : fp' = fp := Nat.eq_of_mul_eq_mul_left hg0 (h.ha.symm.trans h0.ha)
      have e2 : fq' = fq := Nat.eq_of_mul_eq_mul_left hg0 (h.hb.symm.trans h0.hb)
      subst e1 e2
      refine ⟨2 * w + 1, fun _ => ⟨Nat.succ_pos _, ?_⟩⟩
      have h1 := h.hn
      have h2 := h.hc
      have h3 : v n = fp' * fq' * v w := by rw [h1, h2]; ring
      rw [hk] at h3 ⊢
      unfold v at h3
      zify at h3 ⊢
      linear_combination 4 * h3
    · exact ⟨0, fun h => absurd h hU⟩
  choose V hV using hex
  have hcount := pell_count (X := 2 * X + 1) hk0 hco (S.image (fun n => 2 * n + 1)) V
    (fun U hU => by
    obtain ⟨h1, h2⟩ := hV U hU
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hU
    have := (hS n hn).1
    exact ⟨Nat.succ_pos _, by omega, h1, h2⟩)
  rw [card_image_of_injective _ (by intro a b hab; simpa using hab)] at hcount
  have hkX : 3 * k ≤ 100 * X ^ 4 := by
    have hU : 2 * n0 + 1 ∈ S.image (fun n => 2 * n + 1) := mem_image_of_mem _ hn0
    have h1 := (hV _ hU).2
    have h2 := (hS n0 hn0).1
    have h3 : (2 * n0 + 1) ^ 2 ≤ (3 * X) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith
  have h1 := hT (3 * k) hk0.ne' hkX
  have h2 : (Nat.log 2 (2 * (2 * X + 1)) : ℝ) + 1 ≤ T := by
    refine le_trans ?_ hL
    have : Nat.log 2 (2 * (2 * X + 1)) ≤ Nat.log 2 (100 * X ^ 4) :=
      Nat.log_mono_right (by omega)
    have : (Nat.log 2 (2 * (2 * X + 1)) : ℝ) ≤ Nat.log 2 (100 * X ^ 4) := by exact_mod_cast this
    linarith
  calc (#S : ℝ) ≤ #(3 * k).divisors * 5 * (Nat.log 2 (2 * (2 * X + 1)) + 1) *
        #(3 * k).divisors := by exact_mod_cast hcount
    _ ≤ T * 5 * T * T := by gcongr
    _ = _ := by ring

end AbelianPlanarDifferenceSets
