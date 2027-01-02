import Conjectures.AbelianPlanarDifferenceSets.Roots

/-!
# Two norm-form counts

Solutions of `U ^ 2 = K V ^ 2 + R` with `U ≤ X` and Eisenstein integers of norm `N`, each bounded
by divisor numbers (times a logarithm for the first).
-/

namespace AbelianPlanarDifferenceSets

open Finset
open scoped Classical

theorem card_divisors_le_of_dvd {a b : ℕ} (h : a ∣ b) (hb : b ≠ 0) : #a.divisors ≤ #b.divisors :=
  card_le_card (Nat.divisors_subset_of_dvd hb h)

/-- The reduced solutions with one common divisor. -/
theorem pell_fiber {K r X : ℕ} (hr : 0 < r) (hco : K.Coprime r) (T : Finset ℕ) (u w : ℕ → ℕ)
    (hT : ∀ U ∈ T, 0 < u U ∧ u U ≤ X ∧ 0 < w U ∧ (u U).Coprime (w U) ∧
      u U ^ 2 = K * w U ^ 2 + r) (hinj : ∀ U ∈ T, ∀ U' ∈ T, u U = u U' → U = U') :
    #T ≤ #r.divisors * 5 * (Nat.log 2 (2 * X) + 1) := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨U0, hU0⟩
  · simp
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  have hcop : ∀ U ∈ T, IsCoprime (w U : ℤ) (r : ℤ) := by
    intro U hU
    obtain ⟨-, -, -, h1, h2⟩ := hT U hU
    obtain ⟨a, b, hab⟩ := (Nat.isCoprime_iff_coprime.2 h1).pow_left (m := 2)
    refine ⟨a * K * w U + b, a, ?_⟩
    have h3 : (u U : ℤ) ^ 2 = K * (w U : ℤ) ^ 2 + r := by exact_mod_cast h2
    rw [h3] at hab
    linear_combination hab
  have hex : ∀ U, ∃ t : ℤ, U ∈ T → 0 ≤ t ∧ t < r ∧ (r : ℤ) ∣ t * w U - u U := by
    intro U
    by_cases hU : U ∈ T
    · obtain ⟨t, ht⟩ := exists_ratio hr (u := u U) (hcop U hU)
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => absurd h hU⟩
  choose t ht using hex
  have hsq : ∀ U ∈ T, (r : ℤ) ∣ t U ^ 2 - K := by
    intro U hU
    obtain ⟨-, -, h1⟩ := ht U hU
    obtain ⟨-, -, -, -, h2⟩ := hT U hU
    have h3 : (u U : ℤ) ^ 2 = K * (w U : ℤ) ^ 2 + r := by exact_mod_cast h2
    have h4 : (r : ℤ) ∣ (t U ^ 2 - K) * (w U : ℤ) ^ 2 := by
      obtain ⟨y, hy⟩ := h1
      refine ⟨y * (t U * w U + u U) + 1, ?_⟩
      linear_combination (t U * w U + u U) * hy + h3
    exact (hcop U hU).symm.pow_right.dvd_of_dvd_mul_right h4
  set θ : ℕ → ℝ := fun U => (u U : ℝ) + w U * Real.sqrt K with hθ
  have hroots := roots_interval hr (t U0) (-t U0) 0 r 4 (by
    intro e he1 he2
    have h1 : (e : ℤ) ∣ 4 * K := by
      have h2 : (e : ℤ) ∣ t U0 ^ 2 - K := (Int.natCast_dvd_natCast.2 he1).trans (hsq U0 hU0)
      have h3 := dvd_sub (he2.mul_right (-t U0 - t U0)) (h2.mul_left 4)
      have h4 : (-t U0 - t U0) * (-t U0 - t U0) - 4 * (t U0 ^ 2 - K) = 4 * K := by ring
      rwa [h4] at h3
    have h2 : e ∣ 4 * K := by exact_mod_cast h1
    exact Nat.le_of_dvd (by norm_num)
      ((Nat.Coprime.coprime_dvd_right he1 hco).symm.dvd_of_dvd_mul_right h2))
  rw [Nat.mul_div_cancel _ hr] at hroots
  have hθ1 : ∀ U ∈ T, 1 ≤ θ U ∧ θ U ≤ 2 * X := by
    intro U hU
    obtain ⟨h1, h2, h3, -, h5⟩ := hT U hU
    have h6 : (w U : ℝ) * Real.sqrt K ≤ u U := by
      apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have : w U ^ 2 * K ≤ u U ^ 2 := by rw [h5, mul_comm]; omega
      exact_mod_cast this
    have h7 : (1 : ℝ) ≤ u U := by exact_mod_cast h1
    have h8 : (u U : ℝ) ≤ X := by exact_mod_cast h2
    have h9 : 0 ≤ (w U : ℝ) * Real.sqrt K := by positivity
    constructor <;> simp only [hθ] <;> linarith
  have gap : ∀ U ∈ T, ∀ U' ∈ T, t U = t U' → θ U' < θ U →
      Nat.log 2 ⌊θ U'⌋₊ < Nat.log 2 ⌊θ U⌋₊ := by
    intro U hU U' hU' htt hlt
    obtain ⟨a1, -, a3, -, a5⟩ := hT U hU
    obtain ⟨b1, -, b3, -, b5⟩ := hT U' hU'
    have h1 := (ht U hU).2.2
    have h2 := (ht U' hU').2.2
    have h3 := hsq U hU
    rw [← htt] at h2
    have h4 : (r : ℤ) ∣ u U * u U' - K * w U * w U' := by
      obtain ⟨x, hx⟩ := h1
      obtain ⟨y, hy⟩ := h2
      obtain ⟨z, hz⟩ := h3
      refine ⟨-x * u U' - (t U * w U) * y + w U * w U' * z, ?_⟩
      linear_combination (-(u U' : ℤ)) * hx - (t U * w U) * hy + w U * w U' * hz
    have h5 := quotient_gap (K := K) hr' (u₁ := u U) (w₁ := w U) (u₂ := u U') (w₂ := w U')
      (by exact_mod_cast a1) (by exact_mod_cast a3) (by exact_mod_cast b1) (by exact_mod_cast b3)
      (by have : (u U : ℤ) ^ 2 = K * (w U : ℤ) ^ 2 + r := by exact_mod_cast a5
          linarith)
      (by have : (u U' : ℤ) ^ 2 = K * (w U' : ℤ) ^ 2 + r := by exact_mod_cast b5
          linarith) h4 (by exact_mod_cast hlt)
    have h6 : 2 * θ U' ≤ θ U := by exact_mod_cast h5
    have h7 := (hθ1 U' hU').1
    have h8 : 1 ≤ ⌊θ U'⌋₊ := Nat.le_floor (by exact_mod_cast h7)
    have h9 : ⌊θ U'⌋₊ * 2 ≤ ⌊θ U⌋₊ := by
      apply Nat.le_floor
      push_cast
      have := Nat.floor_le (show 0 ≤ θ U' by linarith)
      linarith
    have h10 := Nat.log_mono_right (b := 2) h9
    rw [Nat.log_mul_base (by norm_num) (by omega)] at h10
    omega
  have hcard : #(((Ico (0 : ℤ) (0 + r)).filter
      (fun x => (r : ℤ) ∣ (x - t U0) * (x - -t U0))) ×ˢ range (Nat.log 2 (2 * X) + 1)) ≤
      #r.divisors * 5 * (Nat.log 2 (2 * X) + 1) := by
    rw [card_product, card_range]
    exact Nat.mul_le_mul_right _ hroots
  refine le_trans (card_le_card_of_injOn (fun U => (t U, Nat.log 2 ⌊θ U⌋₊)) ?_ ?_) hcard
  · intro U hU
    refine mem_coe.2 (mem_product.2 ⟨mem_filter.2 ⟨mem_Ico.2 ⟨(ht U hU).1, ?_⟩, ?_⟩, ?_⟩)
    · rw [zero_add]; exact (ht U hU).2.1
    · have := dvd_sub (hsq U hU) (hsq U0 hU0)
      have e : t U ^ 2 - (K : ℤ) - (t U0 ^ 2 - K) = (t U - t U0) * (t U - -t U0) := by ring
      rwa [e] at this
    · apply mem_range.2 (Nat.lt_succ_of_le (Nat.log_mono_right _))
      apply Nat.floor_le_of_le
      push_cast; exact (hθ1 U hU).2
  · intro U hU U' hU' he
    simp only [Prod.mk.injEq] at he
    rcases lt_trichotomy (θ U) (θ U') with h1 | h1 | h1
    · have := gap U' hU' U hU he.1.symm h1; omega
    · apply hinj U hU U' hU'
      obtain ⟨-, -, -, -, a5⟩ := hT U hU
      obtain ⟨-, -, -, -, b5⟩ := hT U' hU'
      have hs : Real.sqrt K ^ 2 = K := Real.sq_sqrt (by positivity)
      have c1 : θ U * (u U - w U * Real.sqrt K) = r := by
        have : (u U : ℝ) ^ 2 = K * (w U : ℝ) ^ 2 + r := by exact_mod_cast a5
        simp only [hθ]
        linear_combination this - (w U : ℝ) ^ 2 * hs
      have c2 : θ U' * (u U' - w U' * Real.sqrt K) = r := by
        have : (u U' : ℝ) ^ 2 = K * (w U' : ℝ) ^ 2 + r := by exact_mod_cast b5
        simp only [hθ]
        linear_combination this - (w U' : ℝ) ^ 2 * hs
      have c3 : θ U ≠ 0 := by have := (hθ1 U hU).1; linarith
      rw [← h1, ← c1] at c2
      have c4 := mul_left_cancel₀ c3 c2
      have c5 : (u U : ℝ) = u U' := by
        have : (u U : ℝ) + w U * Real.sqrt K = u U' + w U' * Real.sqrt K := h1
        linarith
      exact_mod_cast c5
    · have := gap U hU U' hU' he.1 h1; omega

/-- Solutions of `U ^ 2 = K V ^ 2 + R` with `K` coprime to `R` and `U ≤ X`. -/
theorem pell_count {K R X : ℕ} (hR : 0 < R) (hco : K.Coprime R) (S : Finset ℕ) (V : ℕ → ℕ)
    (hS : ∀ U ∈ S, 0 < U ∧ U ≤ X ∧ 0 < V U ∧ U ^ 2 = K * V U ^ 2 + R) :
    #S ≤ #R.divisors * 5 * (Nat.log 2 (2 * X) + 1) * #R.divisors := by
  refine (card_le_mul_card_image (f := fun U => Nat.gcd U (V U)) _
    (#R.divisors * 5 * (Nat.log 2 (2 * X) + 1)) ?_).trans
    (Nat.mul_le_mul_left _ (card_le_card ?_))
  · intro d hd
    obtain ⟨U0, hU0, hd0⟩ := mem_image.1 hd
    have hsplit : ∀ U ∈ S.filter (fun U => Nat.gcd U (V U) = d), U = d * (U / d) ∧
        V U = d * (V U / d) := by
      intro U hU
      have h1 := (mem_filter.1 hU).2
      exact ⟨(Nat.mul_div_cancel' (h1 ▸ Nat.gcd_dvd_left _ _)).symm,
        (Nat.mul_div_cancel' (h1 ▸ Nat.gcd_dvd_right _ _)).symm⟩
    have hd1 : 0 < d := hd0 ▸ Nat.gcd_pos_of_pos_left _ (hS U0 hU0).1
    have hdR : d ^ 2 ∣ R := by
      obtain ⟨-, -, -, h1⟩ := hS U0 hU0
      have h2 : d ^ 2 ∣ U0 ^ 2 := pow_dvd_pow_of_dvd (hd0 ▸ Nat.gcd_dvd_left _ _) 2
      have h3 : d ^ 2 ∣ K * V U0 ^ 2 :=
        (pow_dvd_pow_of_dvd (hd0 ▸ Nat.gcd_dvd_right _ _) 2).mul_left _
      rw [h1] at h2
      exact (Nat.dvd_add_right h3).1 h2
    obtain ⟨r, hr⟩ := hdR
    have hr0 : 0 < r := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hr; omega
    have hrR : r ∣ R := ⟨d ^ 2, by rw [hr, mul_comm]⟩
    have h1 := pell_fiber (X := X) hr0 (hco.coprime_dvd_right hrR)
      (S.filter (fun U => Nat.gcd U (V U) = d)) (fun U => U / d) (fun U => V U / d) (by
        intro U hU
        obtain ⟨e1, e2⟩ := hsplit U hU
        obtain ⟨h1, h2, h3, h4⟩ := hS U (mem_filter.1 hU).1
        have hg := (mem_filter.1 hU).2
        refine ⟨?_, (Nat.div_le_self _ _).trans h2, ?_, ?_, ?_⟩
        · exact Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at e1; omega
        · exact Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at e2; omega
        · rw [← hg]; exact Nat.coprime_div_gcd_div_gcd (hg ▸ hd1)
        · rw [hr] at h4
          apply Nat.eq_of_mul_eq_mul_left (pow_pos hd1 2)
          calc d ^ 2 * (U / d) ^ 2 = (d * (U / d)) ^ 2 := by ring
            _ = K * (d * (V U / d)) ^ 2 + d ^ 2 * r := by rw [← e1, ← e2, h4]
            _ = _ := by ring)
      (by
        intro U hU U' hU' he
        rw [(hsplit U hU).1, (hsplit U' hU').1, he])
    exact h1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (card_divisors_le_of_dvd hrR hR.ne')))
  · intro d hd
    obtain ⟨U0, hU0, rfl⟩ := mem_image.1 hd
    obtain ⟨-, -, -, h1⟩ := hS U0 hU0
    refine Nat.mem_divisors.2 ⟨?_, hR.ne'⟩
    have h2 : Nat.gcd U0 (V U0) ∣ U0 ^ 2 := (Nat.gcd_dvd_left _ _).trans (dvd_pow_self _ (by simp))
    have h3 : Nat.gcd U0 (V U0) ∣ K * V U0 ^ 2 :=
      ((Nat.gcd_dvd_right _ _).trans (dvd_pow_self _ (by simp))).mul_left _
    rw [h1] at h2
    exact (Nat.dvd_add_right h3).1 h2

open Eis

/-- Primitive Eisenstein integers of norm `r` with the same ratio modulo `r` differ by a unit. -/
theorem eis_ratio {r : ℕ} (hr : 0 < r) {z₁ z₂ : Eis} (h1 : nrm z₁ = r) (h2 : nrm z₂ = r) {t : ℤ}
    (ht : (r : ℤ) ∣ t ^ 2 - t + 1) (t1 : (r : ℤ) ∣ t * z₁.im - z₁.re)
    (t2 : (r : ℤ) ∣ t * z₂.im - z₂.re) : ∃ u : Eis, nrm u = 1 ∧ z₁ = u * z₂ := by
  have hr' : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
  obtain ⟨a, ha⟩ := t1
  obtain ⟨b, hb⟩ := t2
  obtain ⟨c, hc⟩ := ht
  have e1 : z₁.re = t * z₁.im - r * a := by linarith
  have e2 : z₂.re = t * z₂.im - r * b := by linarith
  obtain ⟨u, hu⟩ : ((r : ℤ) : Eis) ∣ z₁ * conj z₂ := by
    refine ⟨⟨z₁.im * z₂.im * c - a * (z₂.re - z₂.im) - t * z₁.im * b,
      a * z₂.im - z₁.im * b⟩, ?_⟩
    ext
    · simp [conj]
      rw [e1, e2]
      linear_combination z₁.im * z₂.im * hc
    · simp [conj]
      rw [e1, e2]; ring
  have h3 := congrArg nrm hu
  rw [nrm_mul, nrm_conj, h1, h2, nrm_mul, nrm_intCast] at h3
  refine ⟨u, ?_, ?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 2 hr')
    rw [← h3]; ring
  · apply intCast_cancel hr'
    have h4 := mul_conj z₂
    rw [h2] at h4
    calc ((r : ℤ) : Eis) * z₁ = z₁ * conj z₂ * z₂ := by rw [← h4]; ring
      _ = _ := by rw [hu]; ring

/-- Eisenstein integers of a given positive norm. -/
theorem eis_count {N : ℕ} (hN : 0 < N) (S : Finset Eis) (hS : ∀ z ∈ S, nrm z = N) :
    #S ≤ 24 * #N.divisors * #N.divisors := by
  refine (card_le_mul_card_image (f := fun z : Eis => Int.gcd z.re z.im) _
    (24 * #N.divisors) ?_).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  · intro d hd
    obtain ⟨z0, hz0, hd0⟩ := mem_image.1 hd
    set T := S.filter (fun z => Int.gcd z.re z.im = d)
    have hd1 : 0 < d := by
      rw [← hd0, Int.gcd_pos_iff]
      by_contra h
      push Not at h
      have h1 := hS z0 hz0
      unfold nrm at h1
      rw [h.1, h.2] at h1
      simp at h1; omega
    have hd1' : (d : ℤ) ≠ 0 := by exact_mod_cast hd1.ne'
    have hsplit : ∀ z, ∃ w : Eis, z ∈ T → z = (d : ℤ) * w ∧ IsCoprime w.im w.re := by
      intro z
      by_cases hz : z ∈ T
      · have h1 := (mem_filter.1 hz).2
        obtain ⟨a, b, h2, h3, h4⟩ := Int.exists_gcd_one (m := z.re) (n := z.im) (h1 ▸ hd1)
        refine ⟨⟨a, b⟩, fun _ => ⟨?_, (Int.isCoprime_iff_gcd_eq_one.2 h2).symm⟩⟩
        rw [h1] at h3 h4
        ext
        · simp; rw [h3]; ring
        · simp; rw [h4]; ring
      · exact ⟨0, fun h => absurd h hz⟩
    choose w hw using hsplit
    have hz0T : z0 ∈ T := mem_filter.2 ⟨hz0, hd0⟩
    have hnw : ∀ z ∈ T, (d : ℤ) ^ 2 * nrm (w z) = N := by
      intro z hz
      rw [← nrm_intCast, ← nrm_mul, ← (hw z hz).1]
      exact hS z (mem_filter.1 hz).1
    obtain ⟨r, hr⟩ : ∃ r : ℕ, nrm (w z0) = r := ⟨_, (Int.toNat_of_nonneg (nrm_nonneg _)).symm⟩
    have hrN : d ^ 2 * r = N := by
      have := hnw z0 hz0T
      rw [hr] at this; exact_mod_cast this
    have hr0 : 0 < r := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hrN; omega
    have hnr : ∀ z ∈ T, nrm (w z) = r := by
      intro z hz
      apply mul_left_cancel₀ (pow_ne_zero 2 hd1')
      rw [hnw z hz, ← hr, hnw z0 hz0T]
    have hcop : ∀ z ∈ T, IsCoprime (w z).im (r : ℤ) := by
      intro z hz
      obtain ⟨a, b, hab⟩ := ((hw z hz).2).pow_right (n := 2)
      rw [← hnr z hz]
      refine ⟨a + b * ((w z).re - (w z).im), b, ?_⟩
      unfold nrm
      linear_combination hab
    have hex : ∀ z, ∃ t : ℤ, z ∈ T → 0 ≤ t ∧ t < r ∧ (r : ℤ) ∣ t * (w z).im - (w z).re := by
      intro z
      by_cases hz : z ∈ T
      · obtain ⟨t, ht⟩ := exists_ratio hr0 (u := (w z).re) (hcop z hz)
        exact ⟨t, fun _ => ht⟩
      · exact ⟨0, fun h => absurd h hz⟩
    choose t ht using hex
    have hsq : ∀ z ∈ T, (r : ℤ) ∣ t z ^ 2 - t z + 1 := by
      intro z hz
      obtain ⟨y, hy⟩ := (ht z hz).2.2
      have h3 := hnr z hz
      unfold nrm at h3
      have h4 : (r : ℤ) ∣ (t z ^ 2 - t z + 1) * (w z).im ^ 2 := by
        refine ⟨y * (t z * (w z).im + (w z).re - (w z).im) + 1, ?_⟩
        linear_combination (t z * (w z).im + (w z).re - (w z).im) * hy + h3
      exact (hcop z hz).symm.pow_right.dvd_of_dvd_mul_right h4
    have hroots := roots_interval hr0 (t z0) (1 - t z0) 0 r 3 (by
      intro e he1 he2
      have h2 : (e : ℤ) ∣ t z0 ^ 2 - t z0 + 1 :=
        (Int.natCast_dvd_natCast.2 he1).trans (hsq z0 hz0T)
      have h3 := dvd_sub (h2.mul_left 4) (he2.mul_right (1 - t z0 - t z0))
      have h4 : 4 * (t z0 ^ 2 - t z0 + 1) - (1 - t z0 - t z0) * (1 - t z0 - t z0) = 3 := by ring
      rw [h4] at h3
      exact Nat.le_of_dvd (by norm_num) (by exact_mod_cast h3))
    rw [Nat.mul_div_cancel _ hr0] at hroots
    let un : Finset Eis := {⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 1⟩, ⟨-1, -1⟩}
    have hun : #un ≤ 6 := card_le_six
    have hfin : #T ≤ 6 * #(T.image t) := by
      apply card_le_mul_card_image
      intro s hs
      obtain ⟨z1, hz1, hs1⟩ := mem_image.1 hs
      have h5 : T.filter (fun z => t z = s) ⊆ un.image (fun u => ((d : ℤ) : Eis) * (u * w z1)) := by
        intro z hz
        obtain ⟨hz, hzs⟩ := mem_filter.1 hz
        obtain ⟨u, hu1, hu2⟩ := eis_ratio hr0 (hnr z hz) (hnr z1 hz1) (hsq z hz) (ht z hz).2.2
          (by rw [hzs, ← hs1]; exact (ht z1 hz1).2.2)
        refine mem_image.2 ⟨u, ?_, ?_⟩
        · have := unit_cases hu1
          simp only [un, mem_insert, mem_singleton]; exact this
        · rw [← hu2, ← (hw z hz).1]
      exact (card_le_card h5).trans (card_image_le.trans hun)
    have hsub : T.image t ⊆ (Ico (0 : ℤ) (0 + r)).filter
        (fun x => (r : ℤ) ∣ (x - t z0) * (x - (1 - t z0))) := by
      intro s hs
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hs
      refine mem_filter.2 ⟨mem_Ico.2 ⟨(ht z hz).1, by rw [zero_add]; exact (ht z hz).2.1⟩, ?_⟩
      have := dvd_sub (hsq z hz) (hsq z0 hz0T)
      have e : t z ^ 2 - t z + 1 - (t z0 ^ 2 - t z0 + 1) = (t z - t z0) * (t z - (1 - t z0)) := by
        ring
      rwa [e] at this
    have h6 := card_divisors_le_of_dvd (show r ∣ N from ⟨d ^ 2, by rw [← hrN, mul_comm]⟩) hN.ne'
    have h7 := (card_le_card hsub).trans hroots
    calc #T ≤ 6 * #(T.image t) := hfin
      _ ≤ 6 * (#r.divisors * (3 + 1)) := Nat.mul_le_mul_left _ h7
      _ ≤ 24 * #N.divisors := by omega
  · intro d hd
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hd
    refine Nat.mem_divisors.2 ⟨?_, hN.ne'⟩
    have h1 := hS z hz
    unfold nrm at h1
    have h2 : ((Int.gcd z.re z.im : ℕ) : ℤ) ∣ z.re := Int.gcd_dvd_left _ _
    have h3 : ((Int.gcd z.re z.im : ℕ) : ℤ) ∣ z.im := Int.gcd_dvd_right _ _
    apply Int.natCast_dvd_natCast.1
    rw [← h1]
    exact dvd_add (dvd_sub (dvd_pow h2 (by simp)) (h2.mul_right _)) (dvd_pow h3 (by simp))

end AbelianPlanarDifferenceSets
