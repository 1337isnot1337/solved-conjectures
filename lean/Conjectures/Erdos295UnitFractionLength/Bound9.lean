import Conjectures.Erdos295UnitFractionLength.Reduction
import Conjectures.Erdos295UnitFractionLength.PrimeCount

/-!
# Display (9): `H(s(B)) ≥ γ X`

* `loss_lower`: with `J = [N, M]`, `M = N + |D| - 1`, the `t` omissions satisfy
  `t(t-1)/(2M²) ≤ s(J) - 1` (from (7)).
* `not_dvd_den_recip`: a prime dividing none of the denominators does not divide the
  denominator of the reciprocal sum.
* `bound9`: **display (9)**, with `γ = 1/16`.

The note takes the primes of `[1.6N, 1.8N]` and the prime number theorem. We take the primes of
`(n, 2n]` with `n = ⌊M/2⌋`; each occurs once in `J` and no two divide one integer `≤ N²`.
Their number is bounded below by the Chebyshev-type estimate
`eventually_bertrandPrimes_lower`, proved in Lean from Erdős's proof
of Bertrand's postulate.
-/

namespace Erdos295UnitFractionLength

open Finset Real Filter Asymptotics

/-- A prime dividing none of the (positive) denominators does not divide the reduced
denominator of their reciprocal sum. -/
lemma not_dvd_den_recip {p : ℕ} (hp : p.Prime) :
    ∀ S : Finset ℕ, (∀ b ∈ S, 0 < b ∧ ¬ p ∣ b) → ¬ p ∣ (recip S).den := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    have : (recip (∅ : Finset ℕ)).den = 1 := by simp [recip]
    rw [this]; exact hp.not_dvd_one
  | insert a S haS ih =>
    intro hS hdvd
    rw [recip_insert haS] at hdvd
    have h1 := hdvd.trans (Rat.add_den_dvd _ _)
    rcases (Nat.Prime.dvd_mul hp).1 h1 with h | h
    · have ha := hS a (mem_insert_self a S)
      rw [one_div, Rat.inv_natCast_den_of_pos ha.1] at h
      exact ha.2 h
    · exact ih (fun b hb => hS b (mem_insert_of_mem hb)) h

/-- **From (7).** The `t` omissions from `J = [N, M]` satisfy `t(t-1)/(2M²) ≤ s(J) - 1`. -/
lemma loss_lower {N M : ℕ} (hN : 1 ≤ N) {D : Finset ℕ} (hD : IsRep N D) (hk : 1 ≤ D.card)
    (hM : M = N + D.card - 1) :
    ((Icc N M \ D).card : ℚ) * ((Icc N M \ D).card - 1) / (2 * (M : ℚ) ^ 2) ≤
      recip (Icc N M) - 1 := by
  have hcard : D.card = (Icc N M).card := by rw [Nat.card_Icc]; omega
  have hNM : N ≤ M := by omega
  have hloss := reciprocal_loss hcard
  rw [hD.2] at hloss
  obtain ⟨h1, h2⟩ := reciprocal_loss_nonneg (M := M) hN hNM hD.1
  have hS2 : 0 ≤ ∑ b ∈ D \ Icc N M, (1 / (M : ℚ) - 1 / b) := sum_nonneg h2
  have hMpos : (0 : ℚ) < M := by exact_mod_cast (show 0 < M by omega)
  set O := Icc N M \ D with hO
  have hterm : ∀ b ∈ O, ((M - b : ℕ) : ℚ) / (M : ℚ) ^ 2 ≤ 1 / (b : ℚ) - 1 / M := by
    intro b hb
    have hb' := mem_Icc.1 (mem_sdiff.1 hb).1
    have hbpos : (0 : ℚ) < b := by exact_mod_cast (show 0 < b by omega)
    have hbM : (b : ℚ) ≤ M := by exact_mod_cast hb'.2
    rw [Nat.cast_sub hb'.2]
    have e : 1 / (b : ℚ) - 1 / M = (M - b) / (b * M) := by field_simp
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (0 : ℚ) ≤ M - b := by linarith
    have hbM2 : (b : ℚ) * M ≤ (M : ℚ) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left hbM2 this
    linarith
  have hS1 := sum_le_sum hterm
  rw [← sum_div] at hS1
  have hdist := two_mul_sum_dist_below M O.card O rfl
    (fun b hb => (mem_Icc.1 (mem_sdiff.1 hb).1).2)
  have hdistQ : ((O.card : ℚ) * (O.card - 1)) ≤ 2 * ∑ b ∈ O, ((M - b : ℕ) : ℚ) := by
    have : ((O.card * (O.card - 1) : ℕ) : ℚ) ≤ ((2 * ∑ b ∈ O, (M - b) : ℕ) : ℚ) := by
      exact_mod_cast hdist
    push_cast at this
    rcases Nat.eq_zero_or_pos O.card with h0 | h0
    · rw [h0]; push_cast; simp only [zero_mul]
      exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => by positivity)
    · rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
  have : (O.card : ℚ) * (O.card - 1) / (2 * (M : ℚ) ^ 2) ≤
      (∑ b ∈ O, ((M - b : ℕ) : ℚ)) / (M : ℚ) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (M : ℚ)]
  linarith

/-- `log((2M+1)/(2N-1)) ≤ 1 + E/N` when `2M + 1 ≤ e(2N-1) + E`. -/
lemma log_ratio_le {N M E : ℝ} (hN : 1 ≤ N) (hM : 0 < 2 * M + 1)
    (hME : 2 * M + 1 ≤ Real.exp 1 * (2 * N - 1) + E) (hE : 0 ≤ E) :
    Real.log (2 * M + 1) - Real.log (2 * N - 1) ≤ 1 + E / N := by
  have hq : 0 < 2 * N - 1 := by linarith
  rw [← Real.log_div hM.ne' hq.ne']
  set r := (2 * M + 1) / (2 * N - 1) with hr
  have hrpos : 0 < r := by positivity
  have h1 : Real.log r ≤ r / Real.exp 1 := by
    have := Real.log_le_sub_one_of_pos (x := r / Real.exp 1) (by positivity)
    rw [Real.log_div hrpos.ne' (Real.exp_pos 1).ne', Real.log_exp] at this
    linarith
  have he1 : 1 ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have h2 : r / Real.exp 1 ≤ 1 + E / (Real.exp 1 * (2 * N - 1)) := by
    rw [hr, div_div, div_le_iff₀ (by positivity)]
    have e : (1 + E / (Real.exp 1 * (2 * N - 1))) * ((2 * N - 1) * Real.exp 1) =
        (2 * N - 1) * Real.exp 1 + E := by
      have : Real.exp 1 * (2 * N - 1) ≠ 0 := by positivity
      field_simp
    rw [e]; linarith
  have h3 : E / (Real.exp 1 * (2 * N - 1)) ≤ E / N := by
    apply div_le_div_of_nonneg_left hE (by linarith)
    nlinarith
  linarith

/-- The number `t` of omissions satisfies `t² ≤ 144 X (A log X + 1)`, and `5N/2 + 1 ≤ M ≤ 3N`. -/
lemma omissions_bound {A X : ℝ} (hA : 0 < A) {N : ℕ} (hN20 : (20 : ℝ) ≤ N) (hXN : X ≤ N)
    (hN2X : (N : ℝ) < 2 * X) (hAlog : A * Real.log X ≤ X / 4) (hlogX : 2 ≤ Real.log X)
    {D : Finset ℕ} (hR : IsRep N D)
    (hk : (D.card : ℝ) ≤ (Real.exp 1 - 1) * N + A * Real.log X) {M : ℕ}
    (hM : M = N + D.card - 1) :
    1 ≤ D.card ∧ 5 / 2 * (N : ℝ) + 1 ≤ M ∧ (M : ℝ) ≤ 3 * N ∧
      ((Icc N M \ D).card : ℝ) ^ 2 ≤ 144 * X * (A * Real.log X + 1) := by
  have hN1 : 1 ≤ N := by exact_mod_cast (show (1 : ℝ) ≤ N by linarith)
  have he1 := Real.exp_one_gt_d9
  have he2 := Real.exp_one_lt_d9
  have hhk := h_le_card hN1 hR
  have hhl := h_lower hN1
  have hkR : (Real.exp 1 - 1) * ((N : ℝ) - 1 / 2) ≤ D.card := le_trans hhl (by exact_mod_cast hhk)
  have hk17 : 1.7 * ((N : ℝ) - 1 / 2) ≤ (Real.exp 1 - 1) * ((N : ℝ) - 1 / 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hk1 : 1 ≤ D.card := by
    have : (1 : ℝ) ≤ D.card := by linarith
    exact_mod_cast this
  have hMR : (M : ℝ) = N + D.card - 1 := by rw [hM, Nat.cast_sub (by omega)]; push_cast; ring
  have hMlow : 5 / 2 * (N : ℝ) + 1 ≤ M := by rw [hMR]; linarith
  have heN : Real.exp 1 * N ≤ 2.7182818286 * N := mul_le_mul_of_nonneg_right he2.le (by linarith)
  have hM3 : (M : ℝ) ≤ 3 * N := by
    rw [hMR]
    have e : (Real.exp 1 - 1) * N = Real.exp 1 * N - N := by ring
    linarith
  refine ⟨hk1, hMlow, hM3, ?_⟩
  set t := (Icc N M \ D).card with ht
  have hlossQ := loss_lower hN1 hR hk1 hM
  have hJ : ((recip (Icc N M) : ℚ) : ℝ) ≤ Real.log (2 * M + 1) - Real.log (2 * N - 1) := by
    have h := recip_block_le_log hN1 D.card
    have e : Ico N (N + D.card) = Icc N M := by
      rw [show N + D.card = M + 1 by omega]; exact Finset.Ico_add_one_right_eq_Icc N M
    rw [e] at h
    have e2 : 2 * ((N + D.card : ℕ) : ℝ) - 1 = 2 * M + 1 := by rw [hMR]; push_cast; ring
    rwa [e2] at h
  have hlog0 : 0 ≤ A * Real.log X := by nlinarith
  have hJ2 := log_ratio_le (N := N) (M := M) (E := 2 * A * Real.log X + 2) (by linarith)
    (by linarith) (by
      rw [hMR]
      have e : (Real.exp 1 - 1) * N = Real.exp 1 * N - N := by ring
      have e2 : Real.exp 1 * (2 * (N : ℝ) - 1) = 2 * (Real.exp 1 * N) - Real.exp 1 := by ring
      linarith) (by linarith)
  have hNp : (0 : ℝ) < N := by linarith
  have h2 : (t : ℝ) * (t - 1) / (2 * (M : ℝ) ^ 2) ≤ ((recip (Icc N M) : ℚ) : ℝ) - 1 := by
    exact_mod_cast hlossQ
  have h3 : (t : ℝ) * (t - 1) / (2 * (M : ℝ) ^ 2) ≤ (2 * A * Real.log X + 2) / N := by linarith
  have hMpos : (0 : ℝ) < M := by linarith
  rw [div_le_div_iff₀ (mul_pos two_pos (pow_pos hMpos 2)) hNp] at h3
  have hM2 : (M : ℝ) ^ 2 ≤ 9 * (N : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ hMpos.le hM3 2
    linarith [show (3 * (N : ℝ)) ^ 2 = 9 * (N : ℝ) ^ 2 by ring]
  have h4 : (t : ℝ) * (t - 1) * N ≤ (36 * N * (A * Real.log X + 1)) * N := by
    have h5 : (2 * A * Real.log X + 2) * (2 * (M : ℝ) ^ 2) ≤
        (2 * A * Real.log X + 2) * (2 * (9 * (N : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have e : (2 * A * Real.log X + 2) * (2 * (9 * (N : ℝ) ^ 2)) =
        (36 * N * (A * Real.log X + 1)) * N := by ring
    linarith
  have h5 : (t : ℝ) * (t - 1) ≤ 36 * N * (A * Real.log X + 1) := le_of_mul_le_mul_right h4 hNp
  have htt : (t : ℝ) * (t - 1) ≤ 72 * X * (A * Real.log X + 1) := by
    have := mul_le_mul_of_nonneg_right hN2X.le (by linarith : (0 : ℝ) ≤ 36 * (A * Real.log X + 1))
    have e1 : 36 * (N : ℝ) * (A * Real.log X + 1) = N * (36 * (A * Real.log X + 1)) := by ring
    have e2 : 2 * X * (36 * (A * Real.log X + 1)) = 72 * X * (A * Real.log X + 1) := by ring
    linarith
  have hone : (1 : ℝ) ≤ 144 * X * (A * Real.log X + 1) := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ A * Real.log X + 1 by linarith)
      (by linarith : (0 : ℝ) ≤ 144 * X)
    linarith
  rcases Nat.lt_or_ge t 2 with h | h
  · have h1 : (t : ℝ) ≤ 1 := by exact_mod_cast (show t ≤ 1 by omega)
    have h0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have : (t : ℝ) * t ≤ 1 * 1 := mul_le_mul h1 h1 h0 zero_le_one
    rw [sq]; linarith
  · have h2' : (2 : ℝ) ≤ t := by exact_mod_cast h
    have := mul_nonneg (Nat.cast_nonneg t : (0 : ℝ) ≤ t) (by linarith : (0 : ℝ) ≤ t - 2)
    have : (t : ℝ) ^ 2 ≤ 2 * (t * (t - 1)) := by nlinarith
    linarith

/-- The primes of `(n, 2n]`, `n = ⌊M/2⌋`, other than at most `2t` of them, divide the denominator
of the core sum; hence `(#primes - 2t) log n ≤ H(s(B))`. -/
lemma primes_bound {N : ℕ} (hN20 : (20 : ℝ) ≤ N) {D : Finset ℕ} (hR : IsRep N D) {M : ℕ}
    (hM : M = N + D.card - 1) (hk1 : 1 ≤ D.card) (hMlow : 5 / 2 * (N : ℝ) + 1 ≤ M)
    (hM3 : (M : ℝ) ≤ 3 * N) :
    (((bertrandPrimes (M / 2)).card : ℝ) - 2 * (Icc N M \ D).card) *
      Real.log (M / 2 : ℕ) ≤ logDen (recip (core N D)) := by
  have hN20' : 20 ≤ N := by exact_mod_cast hN20
  set O := Icc N M \ D with hO
  set t := O.card with ht
  set n := M / 2 with hn
  have hn2 : 2 * n ≤ M := by omega
  have hn3 : M ≤ 2 * n + 1 := by omega
  have hnR : 5 / 4 * (N : ℝ) ≤ n := by
    have : (M : ℝ) ≤ 2 * n + 1 := by exact_mod_cast hn3
    linarith
  have hnN : N ≤ n := by
    have : (N : ℝ) ≤ n := by linarith
    exact_mod_cast this
  set P0 := bertrandPrimes n with hP0
  have hP0mem : ∀ p ∈ P0, p.Prime ∧ n < p ∧ p ≤ 2 * n := by
    intro p hp
    simp only [hP0, bertrandPrimes, mem_filter, mem_Ioc] at hp
    exact ⟨hp.2, hp.1.1, hp.1.2⟩
  set I := {b ∈ D \ Icc N M | b ≤ N ^ 2} with hI
  have hIcard : I.card ≤ t := by
    have hc1 := card_sdiff_add_card_inter (Icc N M) D
    have hc2 := card_sdiff_add_card_inter D (Icc N M)
    rw [inter_comm] at hc2
    have hcard : D.card = (Icc N M).card := by rw [Nat.card_Icc]; omega
    have : (D \ Icc N M).card = t := by rw [ht, hO]; omega
    rw [← this]; exact card_filter_le _ _
  set bad2 := {p ∈ P0 | ∃ b ∈ I, p ∣ b} with hbad2
  have hbad2card : bad2.card ≤ t := by
    have hsub : bad2 ⊆ I.biUnion (fun b => {p ∈ P0 | p ∣ b}) := by
      intro p hp
      rw [hbad2, mem_filter] at hp
      obtain ⟨b, hb, hpb⟩ := hp.2
      exact mem_biUnion.2 ⟨b, hb, mem_filter.2 ⟨hp.1, hpb⟩⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    have h1 : ∀ b ∈ I, ({p ∈ P0 | p ∣ b}).card ≤ 1 := by
      intro b hb
      rw [card_le_one]
      intro p hp q hq
      rw [mem_filter] at hp hq
      by_contra hpq
      obtain ⟨hpp, hnp, -⟩ := hP0mem p hp.1
      obtain ⟨hqp, hnq, -⟩ := hP0mem q hq.1
      have hcop : Nat.Coprime p q := (Nat.coprime_primes hpp hqp).2 hpq
      have hpqb : p * q ∣ b := hcop.mul_dvd_of_dvd_of_dvd hp.2 hq.2
      rw [hI, mem_filter] at hb
      have hb0 : 0 < b := by
        have := hR.1 b (mem_sdiff.1 hb.1).1
        have : (1 : ℝ) ≤ N := by linarith
        have : 1 ≤ N := by exact_mod_cast this
        omega
      have h1 := Nat.le_of_dvd hb0 hpqb
      have h2 : (p : ℝ) * q ≤ (N : ℝ) ^ 2 := by exact_mod_cast h1.trans hb.2
      have h3 : (n : ℝ) < p := by exact_mod_cast hnp
      have h4 : (n : ℝ) < q := by exact_mod_cast hnq
      have h5 := mul_lt_mul'' h3 h4 (by positivity) (by positivity)
      have h6 := mul_le_mul hnR hnR (by positivity) (by positivity)
      have e : 5 / 4 * (N : ℝ) * (5 / 4 * N) = 25 / 16 * (N : ℝ) ^ 2 := by ring
      nlinarith
    calc ∑ b ∈ I, ({p ∈ P0 | p ∣ b}).card ≤ ∑ _b ∈ I, 1 := sum_le_sum h1
      _ = I.card := by simp
      _ ≤ t := hIcard
  set good := (P0 \ O) \ bad2 with hgood
  have hgoodcard : (P0.card : ℝ) - 2 * t ≤ good.card := by
    have h1 := card_le_card_sdiff_add_card (s := P0 \ O) (t := bad2)
    have h2 := card_le_card_sdiff_add_card (s := P0) (t := O)
    have : P0.card ≤ good.card + 2 * t := by rw [hgood]; omega
    have : (P0.card : ℝ) ≤ good.card + 2 * t := by exact_mod_cast this
    linarith
  have hgooddvd : ∀ p ∈ good, p.Prime ∧ p ∣ (recip (core N D)).den := by
    intro p hp
    simp only [hgood, Finset.mem_sdiff] at hp
    obtain ⟨⟨hpP, hpO⟩, hpbad⟩ := hp
    obtain ⟨hpp, hnp, hp2n⟩ := hP0mem p hpP
    refine ⟨hpp, ?_⟩
    have hpJ : p ∈ Icc N M := mem_Icc.2 ⟨by omega, by omega⟩
    have hpD : p ∈ D := by
      by_contra h; exact hpO (mem_sdiff.2 ⟨hpJ, h⟩)
    have hpN2 : p ≤ N ^ 2 := by
      have : (p : ℝ) ≤ (N : ℝ) ^ 2 := by
        have : (p : ℝ) ≤ M := by exact_mod_cast (show p ≤ M by omega)
        have h3 : 3 * (N : ℝ) ≤ (N : ℝ) ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        linarith
      exact_mod_cast this
    have hpB : p ∈ core N D := by simp only [core, mem_filter]; exact ⟨hpD, hpN2⟩
    have hsplit : recip (core N D) = 1 / (p : ℚ) + recip ((core N D).erase p) := by
      unfold recip; rw [← add_sum_erase _ _ hpB]
    set w := recip ((core N D).erase p) with hw
    have hwden : ¬ p ∣ w.den := by
      apply not_dvd_den_recip hpp
      intro b hb
      have hbB := mem_of_mem_erase hb
      have hbp := ne_of_mem_erase hb
      simp only [core, mem_filter] at hbB
      have hNb := hR.1 b hbB.1
      refine ⟨by omega, ?_⟩
      intro hpb
      by_cases hbJ : b ∈ Icc N M
      · obtain ⟨j, rfl⟩ := hpb
        have hj : 2 ≤ j := by
          rcases j with _ | _ | j
          · simp at hNb; omega
          · simp at hbp
          · omega
        have := (mem_Icc.1 hbJ).2
        have := Nat.mul_le_mul_left p hj
        omega
      · exact hpbad (mem_filter.2 ⟨hpP, b, mem_filter.2 ⟨mem_sdiff.2 ⟨hbB.1, hbJ⟩, hbB.2⟩, hpb⟩)
    have h := prime_dvd_den_residue (u := 1) (v := 1) (ε := 0) hpp hwden one_pos one_pos
      (Or.inl rfl) (fun h => absurd rfl h) (by omega)
    simpa [hsplit] using h
  have hlogsum := sum_log_le_logDen hgooddvd
  have hnpos : (1 : ℝ) < n := by linarith
  have hlogn : ∀ p ∈ good, Real.log n ≤ Real.log p := by
    intro p hp
    simp only [hgood, Finset.mem_sdiff] at hp
    have := (hP0mem p hp.1.1).2.1
    exact Real.log_le_log (by linarith) (by exact_mod_cast this.le)
  have hsum_ge : (good.card : ℝ) * Real.log n ≤ ∑ p ∈ good, Real.log p := by
    have := sum_le_sum hlogn
    simpa using this
  have hlogn0 : 0 < Real.log n := Real.log_pos hnpos
  have h1 : ((P0.card : ℝ) - 2 * t) * Real.log n ≤ good.card * Real.log n :=
    mul_le_mul_of_nonneg_right hgoodcard hlogn0.le
  linarith

/-- **Display (9)** with `γ = 1/16`. -/
theorem bound9 : Bound9 := by
  refine ⟨1 / 16, by norm_num, ?_⟩
  intro A hA
  obtain ⟨nB, hnB⟩ := eventually_atTop.1 eventually_bertrandPrimes_lower
  have hlo := isLittleO_log_rpow_rpow_atTop (3 : ℝ) (by norm_num : (0 : ℝ) < 1)
  set ε : ℝ := 1 / (589824 * (A + 1)) with hε
  obtain ⟨X1, hX1⟩ := eventually_atTop.1 (hlo.bound (show (0 : ℝ) < ε by positivity))
  obtain ⟨X2, hX2⟩ := eventually_atTop.1
    (Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / (4 * A) by positivity))
  refine ⟨max (max X1 X2) (max ((nB : ℝ) + 20) (Real.exp 2)), ?_⟩
  intro X hX N hXN hN2X D hSR
  have hX1' : X1 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX2' : X2 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hXB : (nB : ℝ) + 20 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hXe : Real.exp 2 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  have hX20 : (20 : ℝ) ≤ X := by linarith [(Nat.cast_nonneg nB : (0 : ℝ) ≤ nB)]
  have hX0 : (0 : ℝ) < X := by linarith
  have hlogX : 2 ≤ Real.log X := by rw [Real.le_log_iff_exp_le hX0]; exact hXe
  have hAlog : A * Real.log X ≤ X / 4 := by
    have h := hX2 X hX2'
    rw [Real.norm_of_nonneg (by linarith), id, Real.norm_of_nonneg hX0.le] at h
    have := mul_le_mul_of_nonneg_left h hA.le
    have e : A * (1 / (4 * A) * X) = X / 4 := by field_simp
    linarith
  have hcube : Real.log X ^ 3 ≤ ε * X := by
    have h := hX1 X hX1'
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), Real.rpow_one,
      Real.norm_of_nonneg hX0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast] at h
    exact h
  obtain ⟨hR, hk⟩ := hSR
  have hNR : (20 : ℝ) ≤ N := by linarith
  obtain ⟨hk1, hMlow, hM3, ht2⟩ := omissions_bound hA hNR hXN hN2X hAlog hlogX hR hk rfl
  have hprimes := primes_bound hNR hR rfl hk1 hMlow hM3
  set M := N + D.card - 1 with hMdef
  set t := (Icc N M \ D).card with ht
  set n := M / 2 with hn
  have hn3 : M ≤ 2 * n + 1 := by omega
  have hnR : 5 / 4 * (N : ℝ) ≤ n := by
    have : (M : ℝ) ≤ 2 * n + 1 := by exact_mod_cast hn3
    linarith
  have hnB' : nB ≤ n := by
    have : (nB : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hcheb := hnB n hnB'
  set P0 := bertrandPrimes n with hP0
  have hnpos : (1 : ℝ) < n := by linarith
  have hlogn0 : 0 < Real.log n := Real.log_pos hnpos
  have hlog2n : Real.log (2 * n) ≤ 2 * Real.log n := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hP0low : (n : ℝ) / 8 ≤ P0.card * Real.log n := by
    have h1 : (n : ℝ) ≤ 4 * P0.card * (2 * Real.log n) := by
      have := mul_le_mul_of_nonneg_left hlog2n (by positivity : (0 : ℝ) ≤ 4 * P0.card)
      linarith
    linarith
  have hlognX : Real.log n ≤ 2 * Real.log X := by
    have : (n : ℝ) ≤ X ^ 2 := by
      have : (n : ℝ) ≤ M / 2 := by
        have := Nat.div_mul_le_self M 2
        have : ((n * 2 : ℕ) : ℝ) ≤ M := by exact_mod_cast this
        push_cast at this; linarith
      have h3 : 3 * X ≤ X ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) hX0.le
      linarith
    calc Real.log n ≤ Real.log (X ^ 2) := Real.log_le_log (by linarith) this
      _ = 2 * Real.log X := by rw [Real.log_pow]; norm_num
  have htlog : 2 * t * Real.log n ≤ X / 16 := by
    have hlX : 1 ≤ Real.log X := by linarith
    have hA1 : A * Real.log X + 1 ≤ (A + 1) * Real.log X := by
      linarith [show (A + 1) * Real.log X = A * Real.log X + Real.log X by ring]
    have hln2 : Real.log n ^ 2 ≤ 4 * Real.log X ^ 2 := by
      have := pow_le_pow_left₀ hlogn0.le hlognX 2
      linarith [show (2 * Real.log X) ^ 2 = 4 * Real.log X ^ 2 by ring]
    have h4 : (t : ℝ) ^ 2 ≤ 144 * X * ((A + 1) * Real.log X) := by
      have := mul_le_mul_of_nonneg_left hA1 (by positivity : (0 : ℝ) ≤ 144 * X)
      linarith
    have h3 : 4 * (t : ℝ) ^ 2 * Real.log n ^ 2 ≤
        4 * (144 * X * ((A + 1) * Real.log X)) * (4 * Real.log X ^ 2) :=
      mul_le_mul (by linarith) hln2 (by positivity) (by positivity)
    have e2 : 4 * (144 * X * ((A + 1) * Real.log X)) * (4 * Real.log X ^ 2) =
        2304 * (A + 1) * X * Real.log X ^ 3 := by ring
    have h5 : 2304 * (A + 1) * X * Real.log X ^ 3 ≤ 2304 * (A + 1) * X * (ε * X) :=
      mul_le_mul_of_nonneg_left hcube (by positivity)
    have e3 : 2304 * (A + 1) * X * (ε * X) = (X / 16) ^ 2 := by rw [hε]; field_simp; norm_num
    have h1 : (2 * t * Real.log n) ^ 2 ≤ (X / 16) ^ 2 := by
      have e1 : (2 * t * Real.log n) ^ 2 = 4 * (t : ℝ) ^ 2 * Real.log n ^ 2 := by ring
      linarith
    have h0 : 0 ≤ 2 * t * Real.log n := by positivity
    exact (pow_le_pow_iff_left₀ h0 (by positivity) two_ne_zero).1 h1
  have hnX : X ≤ (n : ℝ) := by linarith
  have e : ((P0.card : ℝ) - 2 * t) * Real.log n = P0.card * Real.log n - 2 * t * Real.log n := by
    ring
  linarith

end Erdos295UnitFractionLength
