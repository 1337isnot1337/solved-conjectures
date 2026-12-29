import Conjectures.QueffelecContinuedFractionNormal.Folding

/-!
# Large partial quotients under rational affine maps

Let `e * y = u * x + w` with integers `e > 0`, `u ≠ 0` and `w`. A large partial quotient `N` of `x`
forces a partial quotient of `y` near `g ^ 2 * N / (e * |u|)`, where `g` is one of finitely many
divisors. A normal continued fraction contains every positive integer, so the partial quotients of
`y` cannot all lie in the sparse set of the folded words.
-/

namespace QueffelecContinuedFractionNormal

open Finset Filter Topology

/-! ## Normal numbers are irrational and contain all letters -/

theorem gauss_iterate_rat (a : ℕ) : ∀ D : ℕ, a < D → ∃ n, gauss^[n] ((a : ℝ) / D) = 0 := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro D hD
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact ⟨0, by simp⟩
    · obtain ⟨n, hn⟩ := ih (D % a) (Nat.mod_lt _ ha) a (Nat.mod_lt _ ha)
      refine ⟨n + 1, ?_⟩
      rw [Function.iterate_succ_apply, gauss, inv_div, Int.fract_div_natCast_eq_div_natCast_mod]
      exact hn

theorem gauss_zero : gauss 0 = 0 := by simp [gauss]

/-- The limiting frequency of a single letter is positive. -/
theorem freq_pos {N : ℕ} (hN : 0 < N) : 0 < |Real.log (1 + endpoint (fun _ : Fin 1 => N) 1) -
    Real.log (1 + endpoint (fun _ : Fin 1 => N) 0)| / Real.log 2 := by
  have h2 := Real.log_pos (one_lt_two : (1 : ℝ) < 2)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine div_pos (abs_pos.2 (sub_ne_zero.2 fun h => ?_)) h2
  have e : ∀ t, endpoint (fun _ : Fin 1 => N) t = ((N : ℝ) + t)⁻¹ := fun t => by simp [endpoint]
  rw [e, e] at h
  have h3 := Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) h
  have h4 := inv_injective (add_left_cancel h3)
  norm_num at h4

theorem frequently_letter {x : ℝ} (hx : NormalCF x) {N : ℕ} (hN : 0 < N) (n : ℕ) :
    ∃ i, n ≤ i ∧ partialQuotient x i = N := by
  classical
  by_contra hcon
  push Not at hcon
  have h1 := hx 1 one_pos (fun _ => N) fun _ => hN
  have h2 : Tendsto (fun M : ℕ => (n : ℝ) / M) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine absurd (le_of_tendsto_of_tendsto' h1 h2 fun M => ?_) (not_le.2 (freq_pos hN))
  gcongr
  rw [← card_range n]
  refine card_le_card fun i hi => mem_range.2 ?_
  by_contra h
  exact hcon i (by omega) ((mem_filter.1 hi).2 0)

theorem irrational_of_normal {x : ℝ} (hx : NormalCF x) : Irrational x := by
  rintro ⟨q, rfl⟩
  obtain ⟨a, D, hD, he⟩ : ∃ a D : ℕ, a < D ∧ Int.fract ((q : ℚ) : ℝ) = (a : ℝ) / D := by
    have h0 := Int.fract_nonneg q
    refine ⟨(Int.fract q).num.toNat, (Int.fract q).den, ?_, ?_⟩
    · have h1 : (Int.fract q).num < (Int.fract q).den := by
        have h3 := Int.fract_lt_one q
        rw [← Rat.num_div_den (Int.fract q), div_lt_one (by exact_mod_cast (Int.fract q).pos)] at h3
        exact_mod_cast h3
      have h2 := Rat.num_nonneg.2 h0
      omega
    · have h2 := Int.toNat_of_nonneg (Rat.num_nonneg.2 h0)
      have h3 : (((Int.fract q).num.toNat : ℕ) : ℝ) = ((Int.fract q).num : ℝ) := by
        exact_mod_cast h2
      rw [h3, ← Rat.cast_fract]
      exact_mod_cast (Rat.num_div_den (Int.fract q)).symm
  obtain ⟨n, hn⟩ := gauss_iterate_rat a D hD
  obtain ⟨i, hi, h1⟩ := frequently_letter hx one_pos n
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [partialQuotient, he, Function.iterate_add_apply, hn, Function.iterate_fixed gauss_zero] at h1
  simp at h1

/-! ## Partial quotients and distances to convergents -/

/-- The convergent before a partial quotient `N` is at distance `1 / (q ^ 2 * (N + δ))`. -/
theorem dist_convergent {x : ℝ} (hx : x ∈ Irr) (n : ℕ) :
    ∃ (p q : ℕ) (δ : ℝ), 0 < q ∧ Nat.Coprime p q ∧ 0 ≤ δ ∧ δ ≤ 2 ∧
      |x - p / q| = 1 / (q ^ 2 * (cf x n + δ)) := by
  have hp := pos_pre hx n
  set U := pre x n
  set t := gauss^[n] x with ht
  have htI : t ∈ Irr := irr_iterate hx n
  have hxt : ev U t = x := ev_pre hx n
  have hq : (0 : ℝ) < den U := by exact_mod_cast den_pos hp
  have hq' : (0 : ℝ) ≤ den' U := by positivity
  have hqq : (den' U : ℝ) ≤ den U := by exact_mod_cast den'_le_den hp
  have h1 := inv_eq htI
  have h2 : cf t 0 = cf x n := by rw [ht, ← cf_add, add_zero]
  rw [h2] at h1
  have h3 := irr_gauss htI
  refine ⟨num U, den U, gauss t + den' U / den U, den_pos hp, coprime U, ?_, ?_, ?_⟩
  · have := h3.1; positivity
  · have : (den' U : ℝ) / den U ≤ 1 := (div_le_one hq).2 hqq
    linarith [h3.2.1]
  · have h4 := ev_sub hp le_rfl htI.1.le
    rw [hxt, ev_zero hp] at h4
    have ht0 := htI.1
    rw [h4, mul_zero, add_zero, sub_zero, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, abs_of_pos ht0, abs_of_pos (by positivity), ← add_assoc, ← h1]
    field_simp

/-- A reduced fraction very close to `y` is a convergent, and the next partial quotient is known up
to two. -/
theorem exists_quotient {y : ℝ} (hy : y ∈ Irr) {h D : ℕ} (h0 : 0 < h) (hD : h < D)
    (hc : Nat.Coprime h D) {l : ℝ} (hl : 2 ≤ l) (hd : |y - h / D| = 1 / (D ^ 2 * l)) :
    ∃ n, l - 2 ≤ cf y n ∧ (cf y n : ℝ) ≤ l := by
  obtain ⟨V, hV, hpar, hn, hdn⟩ := word_exists (if h / D < y then 0 else 1) h0 hD hc
  have hD0 : (0 : ℝ) < D := by exact_mod_cast h0.trans hD
  have hD' : (den' V : ℝ) ≤ D := by rw [← hdn]; exact_mod_cast den'_le_den hV
  set ρ : ℝ := den' V / D with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ ≤ 1 := (div_le_one hD0).2 hD'
  have hs0 : 0 < l - ρ := by linarith
  set s := (l - ρ)⁻¹ with hs
  have hspos : 0 < s := inv_pos.2 hs0
  have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hev : ev V s = y := by
    have h1 := ev_sub hV le_rfl hspos.le
    rw [ev_zero hV, hn, hdn, mul_zero, add_zero, sub_zero] at h1
    have h2 : s / ((D + den' V * s) * D) = 1 / (D ^ 2 * l) := by
      have h3 : (den' V : ℝ) = ρ * D := by rw [hρ]; field_simp
      have h4 : s * (l - ρ) = 1 := inv_mul_cancel₀ hs0.ne'
      rw [h3, div_eq_div_iff (by positivity) (by positivity)]
      linear_combination (D : ℝ) ^ 2 * h4
    have hne : y - h / D ≠ 0 := by
      intro h3
      rw [h3, abs_zero] at hd
      have : 0 < 1 / ((D : ℝ) ^ 2 * l) := by positivity
      linarith
    rw [mul_div_assoc, h2, ← hd] at h1
    split_ifs at hpar with hlt
    · rw [(Nat.even_iff.2 hpar).neg_one_pow, one_mul, abs_of_pos (by linarith)] at h1
      linarith
    · rw [(Nat.odd_iff.2 hpar).neg_one_pow, abs_of_neg (lt_of_le_of_ne (by linarith) hne)] at h1
      linarith
  have hsi : Irrational s := by
    rintro ⟨q, hq⟩
    obtain ⟨q', hq'⟩ := ev_rat V q
    rw [hq, hev] at hq'
    exact hy.2.2 ⟨q', hq'.symm⟩
  have hsI : s ∈ Irr := ⟨hspos, lt_of_le_of_ne hs1 hsi.ne_one, hsi⟩
  obtain ⟨-, -, h3⟩ := ev_irr hV hsI
  rw [hev] at h3
  refine ⟨V.length, ?_⟩
  have h4 : cf y V.length = cf s 0 := by rw [← h3, ← cf_add, add_zero]
  have h5 := inv_eq hsI
  rw [hs, inv_inv, ← hs] at h5
  have h6 := irr_gauss hsI
  rw [h4]
  constructor <;> linarith [h6.1, h6.2.1]

/-- The arithmetic choice of the partial quotient. -/
theorem not_allowed_near {b a K G g M j T c : ℕ} (hb : 2 ≤ b) (hg0 : 0 < g) (hg : g ≤ G)
    (hj : (G ^ 2 + 2) * (K + 1) < b ^ j) (hT : a + 2 ≤ T) (hM : M = b ^ j * T + (K + 1))
    (h1 : g ^ 2 * M ≤ c + K) (h2 : c ≤ g ^ 2 * M + K) : ¬ Allowed b a c := by
  have hg2 : 1 ≤ g ^ 2 := Nat.one_le_pow _ _ hg0
  have hgG : g ^ 2 ≤ G ^ 2 := Nat.pow_le_pow_left hg 2
  have hbj : 0 < b ^ j := by positivity
  have h3 : M ≤ g ^ 2 * M := Nat.le_mul_of_pos_left _ (by omega)
  have h4 : T ≤ b ^ j * T := Nat.le_mul_of_pos_left _ hbj
  have h5 : b ^ j ≤ b ^ j * T := Nat.le_mul_of_pos_right _ (by omega)
  rintro (h | ⟨k, hk⟩)
  · omega
  · rcases lt_or_ge k j with h | h
    · have : b ^ k ≤ b ^ j := Nat.pow_le_pow_right (by omega) h.le
      omega
    · obtain ⟨u, hu⟩ : b ^ j ∣ b ^ k := pow_dvd_pow b h
      have e1 : g ^ 2 * M = b ^ j * (g ^ 2 * T) + g ^ 2 * (K + 1) := by rw [hM]; ring
      have e2 : K + 1 ≤ g ^ 2 * (K + 1) := Nat.le_mul_of_pos_left _ (by omega)
      have e3 : g ^ 2 * (K + 1) + 2 * (K + 1) ≤ (G ^ 2 + 2) * (K + 1) := by
        rw [add_mul]; gcongr
      rw [hu] at hk
      rcases le_or_gt u (g ^ 2 * T) with h6 | h6
      · have := Nat.mul_le_mul_left (b ^ j) h6
        omega
      · have := Nat.mul_le_mul_left (b ^ j) h6
        rw [Nat.mul_succ] at this
        omega

/-- The case of Vandehey's theorem that is needed: a nonconstant rational affine image of a normal
continued fraction has a partial quotient outside the set of letters of a folded word. -/
theorem exists_not_allowed {b a : ℕ} (hb : 2 ≤ b) {x y : ℝ} (hx : x ∈ Irr) (hn : NormalCF x)
    (hy : y ∈ Irr) {e u w : ℤ} (he : 0 < e) (hu : u ≠ 0) (h : (e : ℝ) * y = u * x + w) :
    ∃ n, ¬ Allowed b a (cf y n) := by
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have huR : (0 : ℝ) < |(u : ℝ)| := abs_pos.2 (by exact_mod_cast hu)
  set G := e.natAbs * u.natAbs with hG
  have hG0 : 0 < G := Nat.mul_pos (Int.natAbs_pos.2 he.ne') (Int.natAbs_pos.2 hu)
  have hGR : (G : ℝ) = e * |(u : ℝ)| := by
    rw [hG]; push_cast [Nat.cast_natAbs]; rw [abs_of_pos heR]
  set K := 2 + 2 * G with hK
  obtain ⟨j, hj⟩ : ∃ j, (G ^ 2 + 2) * (K + 1) < b ^ j :=
    ⟨_, Nat.lt_pow_self hb⟩
  set η := min y (1 - y) with hη
  have hη0 : 0 < η := lt_min hy.1 (by linarith [hy.2.1])
  obtain ⟨T, hT⟩ := exists_nat_gt (1 / η + a + 2)
  have hT0 : 0 < 1 / η := by positivity
  have hTa : a + 2 ≤ T := by
    have : ((a + 2 : ℕ) : ℝ) < T := by push_cast; linarith
    exact_mod_cast this.le
  set M := b ^ j * T + (K + 1) with hM
  have hMT : T ≤ M := by
    have : T ≤ b ^ j * T := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hM0 : 0 < M := by omega
  obtain ⟨n, -, hcf⟩ := frequently_letter hn (Nat.mul_pos hG0 hM0) 0
  rw [partialQuotient_eq hx] at hcf
  obtain ⟨p, q, δ, hq, hpq, hδ0, hδ2, hdist⟩ := dist_convergent hx n
  rw [hcf] at hdist
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  -- the image fraction
  set A : ℤ := u * p + w * q with hA
  set E : ℤ := e * q with hE
  have hE0 : 0 < E := by positivity
  set g := Int.gcd A E with hg
  have hg0 : 0 < g := Int.gcd_pos_of_ne_zero_right _ hE0.ne'
  have hgG : g ∣ G := by
    have h1 : (g : ℤ) ∣ A := Int.gcd_dvd_left _ _
    have h2 : (g : ℤ) ∣ E := Int.gcd_dvd_right _ _
    have h3 : (g : ℤ) ∣ e * u * p := by
      have : e * u * p = e * A - w * E := by rw [hA, hE]; ring
      rw [this]; exact dvd_sub (h1.mul_left _) (h2.mul_left _)
    have h4 : (g : ℤ) ∣ e * u * q := by
      have : e * u * q = u * E := by rw [hE]; ring
      rw [this]; exact h2.mul_left _
    obtain ⟨α, β, hαβ⟩ := Nat.isCoprime_iff_coprime.2 hpq
    have h5 : (g : ℤ) ∣ e * u := by
      have : e * u = α * (e * u * p) + β * (e * u * q) := by linear_combination -(e * u) * hαβ
      rw [this]; exact (h3.mul_left _).add (h4.mul_left _)
    rw [hG, ← Int.natAbs_mul]
    exact Int.natCast_dvd.1 h5
  have hgle : g ≤ G := Nat.le_of_dvd hG0 hgG
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg0
  obtain ⟨A1, hA1⟩ : (g : ℤ) ∣ A := Int.gcd_dvd_left _ _
  obtain ⟨E1, hE1⟩ : (g : ℤ) ∣ E := Int.gcd_dvd_right _ _
  have hgz : (0 : ℤ) < g := by exact_mod_cast hg0
  have hE1pos : 0 < E1 := by
    rw [hE1] at hE0; exact (mul_pos_iff_of_pos_left hgz).1 hE0
  have hcop : Int.gcd A1 E1 = 1 := by
    have h1 : Int.gcd (g * A1) (g * E1) = g * Int.gcd A1 E1 := by
      rw [Int.gcd_mul_left, Int.natAbs_natCast]
    rw [← hA1, ← hE1, ← hg] at h1
    exact Nat.eq_of_mul_eq_mul_left hg0 (by omega)
  have hE1R : (0 : ℝ) < E1 := by exact_mod_cast hE1pos
  have hEr : (e : ℝ) * q = g * E1 := by exact_mod_cast hE1
  have hAr : (u : ℝ) * p + w * q = g * A1 := by exact_mod_cast hA1
  set l : ℝ := g ^ 2 * M + g ^ 2 * δ / G with hl
  have hGRpos : (0 : ℝ) < G := by exact_mod_cast hG0
  have hMR : (T : ℝ) ≤ M := by exact_mod_cast hMT
  have hgR1 : (1 : ℝ) ≤ (g : ℝ) ^ 2 := by exact_mod_cast Nat.one_le_pow 2 g hg0
  have hMR0 : (0 : ℝ) < M := by exact_mod_cast hM0
  have hlM : (M : ℝ) ≤ l := by
    have h1 : (M : ℝ) ≤ g ^ 2 * M := le_mul_of_one_le_left hMR0.le hgR1
    have h2 : (0 : ℝ) ≤ g ^ 2 * δ / G := by positivity
    linarith
  have hl0 : 0 < l := hMR0.trans_le hlM
  have hdy : |y - A1 / E1| = 1 / (E1 ^ 2 * l) := by
    have h1 : y - A1 / E1 = u / e * (x - p / q) := by
      have h2 : (A1 : ℝ) / E1 = (u * p + w * q) / (e * q) := by
        rw [hAr, hEr, mul_div_mul_left _ _ hgR.ne']
      have h3 : y = (u * x + w) / e := by rw [eq_div_iff heR.ne', mul_comm]; exact h
      rw [h2, h3]
      field_simp
      ring
    rw [h1, abs_mul, hdist, abs_div, abs_of_pos heR]
    have h3 : (E1 : ℝ) = e * q / g := by rw [hEr]; field_simp
    have h4 : l = g ^ 2 / (e * |(u : ℝ)|) * ((G * M : ℕ) + δ) := by
      rw [hl, ← hGR]; push_cast; field_simp
    rw [h3, h4]
    have : (0 : ℝ) < (G * M : ℕ) + δ := by
      have : (0 : ℝ) < (G * M : ℕ) := by exact_mod_cast Nat.mul_pos hG0 hM0
      linarith
    field_simp
  -- the image fraction lies in the unit interval
  have hsmall : |y - A1 / E1| < η := by
    rw [hdy]
    have h1 : 1 / η < l := by
      have : (0 : ℝ) ≤ a := by positivity
      linarith
    have h2 : (1 : ℝ) ≤ (E1 : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hE1pos)
    calc 1 / ((E1 : ℝ) ^ 2 * l) ≤ 1 / (1 * l) := by gcongr
      _ = 1 / l := by rw [one_mul]
      _ < η := by rwa [one_div_lt hl0 hη0]
  have hr := abs_lt.1 hsmall
  have hη1 : η ≤ y := min_le_left _ _
  have hη2 : η ≤ 1 - y := min_le_right _ _
  have hA1pos : 0 < A1 := by
    have : 0 < (A1 : ℝ) / E1 := by linarith
    have := (div_pos_iff_of_pos_right hE1R).1 this
    exact_mod_cast this
  have hA1lt : A1 < E1 := by
    have : (A1 : ℝ) / E1 < 1 := by linarith
    have := (div_lt_one hE1R).1 this
    exact_mod_cast this
  obtain ⟨h', rfl⟩ := Int.eq_ofNat_of_zero_le hA1pos.le
  obtain ⟨D', rfl⟩ := Int.eq_ofNat_of_zero_le hE1pos.le
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast (by omega : 2 ≤ M)
  obtain ⟨n', h1, h2⟩ := exists_quotient hy (h := h') (D := D') (by omega) (by omega)
    (by simpa using hcop) (l := l) (by linarith) (by simpa using hdy)
  refine ⟨n', not_allowed_near (K := K) (M := M) hb hg0 hgle hj hTa rfl ?_ ?_⟩
  all_goals
    have h3 : (g : ℝ) ^ 2 * δ / G ≤ 2 * G := by
      rw [div_le_iff₀ hGRpos]
      have h4 : (g : ℝ) ^ 2 ≤ G ^ 2 := by exact_mod_cast Nat.pow_le_pow_left hgle 2
      calc (g : ℝ) ^ 2 * δ ≤ G ^ 2 * 2 := by gcongr
        _ = _ := by ring
    have h5 : (0 : ℝ) ≤ g ^ 2 * δ / G := by positivity
  · have : ((g ^ 2 * M : ℕ) : ℝ) ≤ ((cf y n' + K : ℕ) : ℝ) := by
      rw [hK]; push_cast; linarith
    exact_mod_cast this
  · have : ((cf y n' : ℕ) : ℝ) ≤ ((g ^ 2 * M + K : ℕ) : ℝ) := by
      rw [hK]; push_cast; linarith
    exact_mod_cast this

end QueffelecContinuedFractionNormal
