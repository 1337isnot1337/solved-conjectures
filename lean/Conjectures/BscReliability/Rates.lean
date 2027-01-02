import Conjectures.BscReliability.Upper

/-!
# Codes at rate `R`: Theorem 2 (upper half) and Theorem 3 (upper half)

`Mn n R = ⌈2^{nR}⌉`.  We prove the random subset bounds at this size, the identity
`S*/(M 2^{-na}) = U*/(M 2^{-n})` and `B_n(R) ≤ 1` from Theorem 3, and the upper half
`P* ≤ c₄ S*/√n` of the constant-factor comparison in Theorem 2 for `0 < R < R_c`.
-/

namespace BscReliability

open Finset Real

/-- The message count `M_n = ⌈2^{nR}⌉`. -/
noncomputable def Mn (n : ℕ) (R : ℝ) : ℕ := ⌈(2 : ℝ) ^ ((n : ℝ) * R)⌉₊

lemma Mn_ge_two {n : ℕ} {R : ℝ} (hn : 1 ≤ n) (hR : 0 < R) : 2 ≤ Mn n R := by
  unfold Mn
  have h : (1 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * R) :=
    one_lt_rpow (by norm_num) (mul_pos (by exact_mod_cast hn) hR)
  have := Nat.lt_ceil.2 (show ((1 : ℕ) : ℝ) < (2 : ℝ) ^ ((n : ℝ) * R) by simpa using h)
  omega

lemma Mn_le {n : ℕ} {R : ℝ} (hR : R ≤ 1) : Mn n R ≤ 2 ^ n := by
  unfold Mn
  apply Nat.ceil_le.2
  have : (2 : ℝ) ^ ((n : ℝ) * R) ≤ (2 : ℝ) ^ (n : ℝ) :=
    rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  rw [rpow_natCast] at this
  exact_mod_cast this

lemma Mn_le_two_mul {n : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    (Mn n R : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * R) := by
  unfold Mn
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) :=
    one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg _) hR)
  have := Nat.ceil_lt_add_one (rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((n : ℝ) * R))
  linarith

/-- `2^{-n a} = ((1+z)/2)^n`. -/
lemma two_rpow_neg_a (n : ℕ) (p : ℝ) : (2 : ℝ) ^ (-(n : ℝ) * aa p) = ((1 + z p) / 2) ^ n := by
  have hz : 0 < 1 + z p := by linarith [z_nonneg p]
  unfold aa
  rw [show -(n : ℝ) * (1 - logb 2 (1 + z p)) = logb 2 (1 + z p) * n - n by ring,
    rpow_sub (by norm_num), rpow_mul (by norm_num), rpow_logb (by norm_num) (by norm_num) hz,
    rpow_natCast, rpow_natCast, div_pow]

/-- The energy ratio `B_n(R) = S*/(M 2^{-na})` of Theorem 3. -/
noncomputable def Bratio (n : ℕ) (p R : ℝ) : ℝ :=
  optEnergy n p (Mn n R) / (Mn n R * (2 : ℝ) ^ (-(n : ℝ) * aa p))

/-- Theorem 3: `B_n(R) = U*/(M 2^{-n})`, with `U*` the optimal undetected error at crossover
`q = z/(1+z)`. -/
theorem Bratio_eq_det (n : ℕ) (p R : ℝ) :
    Bratio n p R = optDet n (z p / (1 + z p)) (Mn n R) / (Mn n R * (2 : ℝ) ^ (-(n : ℝ))) := by
  have hz : 0 < 1 + z p := by linarith [z_nonneg p]
  unfold Bratio
  rw [optDet_eq, two_rpow_neg_a, rpow_neg (by norm_num), rpow_natCast, div_pow]
  have h1 : (0 : ℝ) < (1 + z p) ^ n := pow_pos hz n
  have h2 : (0 : ℝ) < 2 ^ n := pow_pos (by norm_num) n
  rcases eq_or_ne (Mn n R : ℝ) 0 with hM | hM
  · rw [hM]; simp
  · field_simp

/-- Theorem 3, upper half: `B_n(R) ≤ 1` for `0 < R ≤ 1` and `n ≥ 1`. -/
theorem Bratio_le_one {n : ℕ} (hn : 1 ≤ n) (p : ℝ) {R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1) :
    Bratio n p R ≤ 1 := by
  unfold Bratio
  have hM2 := Mn_ge_two hn hR0
  have hpos : (0 : ℝ) < Mn n R * (2 : ℝ) ^ (-(n : ℝ) * aa p) := by
    apply mul_pos (by exact_mod_cast (show 0 < Mn n R by omega)) (rpow_pos_of_pos (by norm_num) _)
  rw [div_le_one hpos, two_rpow_neg_a]
  exact optEnergy_le_mul p hM2 (Mn_le hR1)

/-- The random subset bound at rate `R`: `S_n* ≤ 2 · 2^{-n(a-R)}`, and `P_n* ≤ S_n*/2`. -/
theorem optEnergy_rate_le {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1) :
    optErr n p (Mn n R) ≤ optEnergy n p (Mn n R) / 2 ∧
      optEnergy n p (Mn n R) ≤ 2 * (2 : ℝ) ^ (-(n : ℝ) * (aa p - R)) := by
  have hM2 := Mn_ge_two hn hR0
  constructor
  · exact optErr_le_half_optEnergy hp0 hp1 (by omega) (Mn_le hR1)
  · refine (optEnergy_le_mul p hM2 (Mn_le hR1)).trans ?_
    rw [← two_rpow_neg_a]
    have := Mn_le_two_mul (n := n) hR0.le
    calc (Mn n R : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * aa p)
        ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * R) * (2 : ℝ) ^ (-(n : ℝ) * aa p) :=
          mul_le_mul_of_nonneg_right this (rpow_nonneg (by norm_num) _)
      _ = 2 * (2 : ℝ) ^ (-(n : ℝ) * (aa p - R)) := by
          rw [mul_assoc, ← rpow_add (by norm_num)]; ring_nf

/-! ## Energy minimizers -/

variable {n : ℕ}

lemma sum_pairs_insert (D : Finset (Word n)) {a : Word n} (ha : a ∉ D)
    (f : Word n → Word n → ℝ) :
    ∑ c ∈ insert a D, ∑ b ∈ (insert a D).erase c, f c b =
      ∑ c ∈ D, ∑ b ∈ D.erase c, f c b + ∑ b ∈ D, f a b + ∑ c ∈ D, f c a := by
  rw [sum_insert ha, erase_insert ha]
  have h : ∀ c ∈ D, ∑ b ∈ (insert a D).erase c, f c b = f c a + ∑ b ∈ D.erase c, f c b := by
    intro c hc
    have hac : a ≠ c := fun h => ha (h ▸ hc)
    rw [erase_insert_of_ne hac, sum_insert (fun h => ha (mem_of_mem_erase h))]
  rw [sum_congr rfl h, sum_add_distrib]
  ring

/-- Weight of a word against a set of codewords. -/
noncomputable def wt (p : ℝ) (D : Finset (Word n)) (u : Word n) : ℝ :=
  ∑ b ∈ D, z p ^ hammingDist u b

lemma card_mul_energy_insert (p : ℝ) (D : Finset (Word n)) {a : Word n} (ha : a ∉ D) :
    ((insert a D).card : ℝ) * energy p (insert a D) =
      ∑ c ∈ D, ∑ b ∈ D.erase c, z p ^ hammingDist c b + 2 * wt p D a := by
  have hpos : (0 : ℝ) < (insert a D).card := by exact_mod_cast card_pos.2 (insert_nonempty a D)
  unfold energy pairSum
  rw [mul_div_cancel₀ _ hpos.ne', sum_pairs_insert D ha]
  unfold wt
  simp_rw [hammingDist_comm _ a]
  ring

/-- In an energy minimizer among codes of the same size `M < 2^n`, every word's pair sum is at
most `(M-1)(1+z)^n/(2^n - M)` (replace it by an average unused word). -/
theorem minimizer_pairSum_le (p : ℝ) {C : Finset (Word n)} {x : Word n} (hx : x ∈ C)
    (hlt : C.card < 2 ^ n) (hmin : ∀ C' : Finset (Word n), C'.card = C.card → energy p C ≤ energy p C') :
    pairSum p C x ≤ (C.card - 1) * (1 + z p) ^ n / (2 ^ n - C.card) := by
  set D := C.erase x with hD
  have hxD : x ∉ D := notMem_erase x C
  have hC : insert x D = C := insert_erase hx
  have hMpos : (0 : ℝ) < C.card := by exact_mod_cast card_pos.2 ⟨x, hx⟩
  have hps : pairSum p C x = wt p D x := rfl
  -- comparison with every unused word
  have hcmp : ∀ u ∈ Cᶜ, wt p D x ≤ wt p D u := by
    intro u hu
    have huC : u ∉ C := mem_compl.1 hu
    have huD : u ∉ D := fun h => huC (mem_of_mem_erase h)
    have hcard : (insert u D).card = C.card := by
      rw [card_insert_of_notMem huD, hD, card_erase_of_mem hx]
      have := card_pos.2 ⟨x, hx⟩; omega
    have h := hmin (insert u D) hcard
    have e1 := card_mul_energy_insert p D hxD
    have e2 := card_mul_energy_insert p D huD
    rw [hC] at e1
    rw [hcard] at e2
    have := mul_le_mul_of_nonneg_left h hMpos.le
    linarith
  have hsumu : ∑ u, wt p D u = (C.card - 1) * (1 + z p) ^ n := by
    unfold wt
    rw [sum_comm]
    simp_rw [hammingDist_comm _ (_ : Word n)]
    have : ∀ b : Word n, ∑ u, z p ^ hammingDist b u = (1 + z p) ^ n := fun b => sum_zpow p b
    simp_rw [this, sum_const, nsmul_eq_mul, hD, card_erase_of_mem hx]
    rw [Nat.cast_sub (card_pos.2 ⟨x, hx⟩)]; push_cast; ring
  have hcardc : ((Cᶜ).card : ℝ) = 2 ^ n - C.card := by
    rw [card_compl, card_word, Nat.cast_sub hlt.le]; push_cast; ring
  have hcpos : (0 : ℝ) < 2 ^ n - C.card := by
    have : ((C.card : ℕ) : ℝ) < ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hlt
    push_cast at this; linarith
  have hle : ((Cᶜ).card : ℝ) * wt p D x ≤ ∑ u, wt p D u := by
    calc ((Cᶜ).card : ℝ) * wt p D x = ∑ u ∈ Cᶜ, wt p D x := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ Cᶜ, wt p D u := sum_le_sum hcmp
      _ ≤ ∑ u, wt p D u := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun u _ _ => sum_nonneg fun b _ => pow_nonneg (z_nonneg p) _)
  rw [hps, le_div_iff₀ hcpos, mul_comm, ← hcardc, ← hsumu]
  exact hle

/-- **Theorem 2, upper half.** For `0 < p < 1/2` and `0 < R < R_c` there are `c₄ > 0` and `N`
with `P_n* ≤ c₄ S_n*/√n` for all `n ≥ N`, at the same blocklength and message count
`M_n = ⌈2^{nR}⌉`. -/
theorem thm2_upper {p R : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) (hR0 : 0 < R) (hR : R < Rc p) :
    ∃ c₄ : ℝ, 0 < c₄ ∧ ∃ N : ℕ, ∀ n ≥ N,
      optErr n p (Mn n R) ≤ c₄ * optEnergy n p (Mn n R) / Real.sqrt n := by
  have hp1 : p < 1 := by linarith
  set η := (Rc p - R) / 2 with hη
  have hηpos : 0 < η := by rw [hη]; linarith
  have hRc1 : Rc p ≤ 1 := by
    unfold Rc hb
    have := binEntropy_nonneg (tt_mem hp0 hp1).1.le (tt_mem hp0 hp1).2.le
    have : 0 ≤ binEntropy (tt p) / log 2 := div_nonneg this (log_pos (by norm_num)).le
    linarith
  obtain ⟨c₂, hc₂, N₁, hN₁⟩ := thm1_upper hp0 hp hηpos
  refine ⟨c₂, hc₂, max N₁ (⌈2 / η⌉₊ + 1), fun n hn => ?_⟩
  have hnN₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : ⌈2 / η⌉₊ + 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnR : (2 / η : ℝ) + 1 ≤ n := by
    have h1 : (2 / η : ℝ) ≤ ⌈2 / η⌉₊ := Nat.le_ceil _
    have h2 : ((⌈2 / η⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn2
    push_cast at h2; linarith
  have hnη : 2 ≤ (n : ℝ) * η := by
    have : 2 / η * η = 2 := div_mul_cancel₀ 2 hηpos.ne'
    nlinarith
  have hn1 : 1 ≤ n := by
    have : (0 : ℝ) < 2 / η := by positivity
    have : (1 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hR1 : R ≤ 1 := by linarith
  set M := Mn n R with hM
  have hM2 : 2 ≤ M := Mn_ge_two hn1 hR0
  have hMle := Mn_le (n := n) hR1
  set X := (2 : ℝ) ^ ((n : ℝ) * R) with hX
  have hMX : (M : ℝ) ≤ 2 * X := Mn_le_two_mul hR0.le
  have hX4 : 4 * X ≤ (2 : ℝ) ^ n := by
    rw [hX, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by rw [rpow_two]; norm_num, ← rpow_add (by norm_num),
      ← rpow_natCast]
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    have : 2 * η ≤ 1 - R := by rw [hη]; linarith
    nlinarith
  have hXpos : 0 < X := rpow_pos_of_pos (by norm_num) _
  have hMlt : M < 2 ^ n := by
    have : (M : ℝ) < ((2 ^ n : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  -- an energy minimizer with an ML decoder
  obtain ⟨⟨C, hC, hE⟩, hlow⟩ := optEnergy_isLeast (n := n) p hMle
  have hCne : C.Nonempty := card_pos.1 (by omega)
  obtain ⟨dec, hdec⟩ := exists_isML p hCne
  have hmin : ∀ C' : Finset (Word n), C'.card = C.card → energy p C ≤ energy p C' := by
    intro C' hC'
    rw [hE]; exact hlow ⟨C', hC'.trans hC, rfl⟩
  -- the maximum error is below `2^{-n(E_c+η)}`
  set T := (2 : ℝ) ^ (-(n : ℝ) * (Ec p + η)) with hT
  have hTpos : 0 < T := rpow_pos_of_pos (by norm_num) _
  have hkey : 4 * X * ((1 + z p) / 2) ^ n = T * (2 : ℝ) ^ (2 - (n : ℝ) * η) := by
    rw [← two_rpow_neg_a, hX, hT, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by rw [rpow_two]; norm_num,
      ← rpow_add (by norm_num), ← rpow_add (by norm_num), ← rpow_add (by norm_num)]
    congr 1
    rw [Ec_eq hp0 hp1, hη]; ring
  have hbound : ∀ x ∈ C, condErr p dec x ≤ T := by
    intro x hx
    refine (condErr_le_pairSum hp0.le hp1.le hdec hx).trans ?_
    refine (minimizer_pairSum_le p hx (hC ▸ hMlt) hmin).trans ?_
    rw [hC]
    have hA : 0 ≤ (1 + z p) ^ n := pow_nonneg (by linarith [z_nonneg p]) n
    have h2n : (0 : ℝ) < 2 ^ n := pow_pos (by norm_num) n
    calc ((M : ℝ) - 1) * (1 + z p) ^ n / (2 ^ n - M)
        ≤ (2 * X) * (1 + z p) ^ n / (2 ^ n / 2) := by
          apply div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_right (by linarith) hA) (by positivity) (by linarith)
      _ = 4 * X * ((1 + z p) / 2) ^ n := by rw [div_pow]; field_simp; ring
      _ = T * (2 : ℝ) ^ (2 - (n : ℝ) * η) := hkey
      _ ≤ T := mul_le_of_le_one_right hTpos.le
          (rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith))
  have h1 := hN₁ n hnN₁ C dec hdec hbound
  rw [← hE]
  exact (optErr_le hp0.le hp1.le hC dec).trans h1

/-- **Theorem 3, upper order.** For `0 < p < 1/2` and `0 < R < R_c`,
`P_n* = O(n^{-1/2} 2^{-n(a-R)})`: combine `thm2_upper` with `S_n* ≤ 2·2^{-n(a-R)}`. -/
theorem optErr_order_upper {p R : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) (hR0 : 0 < R)
    (hR : R < Rc p) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ n ≥ N,
      optErr n p (Mn n R) ≤ K * (2 : ℝ) ^ (-(n : ℝ) * (aa p - R)) / Real.sqrt n := by
  obtain ⟨c₄, hc₄, N, hN⟩ := thm2_upper hp0 hp hR0 hR
  have hRc1 : Rc p ≤ 1 := by
    have hp1 : p < 1 := by linarith
    unfold Rc hb
    have := binEntropy_nonneg (tt_mem hp0 hp1).1.le (tt_mem hp0 hp1).2.le
    have : 0 ≤ binEntropy (tt p) / log 2 := div_nonneg this (log_pos (by norm_num)).le
    linarith
  refine ⟨2 * c₄, by positivity, max N 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have h := hN n (le_trans (le_max_left _ _) hn)
  have hS := (optEnergy_rate_le hn1 hp0.le (by linarith) hR0 (by linarith)).2
  refine h.trans ?_
  rw [mul_assoc]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  have := mul_le_mul_of_nonneg_left hS hc₄.le
  linarith

/-- `τ = 1/2 - √z/(1+z)`, the left end of the rate interval `[h(τ), R_c)` in Theorem 3. -/
noncomputable def tau (p : ℝ) : ℝ := 1 / 2 - Real.sqrt (z p) / (1 + z p)

/-- `τ = 1/2 - √(q(1-q))`. -/
lemma tau_eq (p : ℝ) : tau p = 1 / 2 - Real.sqrt (qq p * (1 - qq p)) := by
  have hz := z_nonneg p
  have h1 : (0 : ℝ) < 1 + z p := by linarith
  unfold tau qq
  congr 1
  rw [show z p / (1 + z p) * (1 - z p / (1 + z p)) = z p / (1 + z p) ^ 2 by field_simp; ring,
    Real.sqrt_div hz, Real.sqrt_sq h1.le]

/-- The worked example: at `p = 1/10`, `z = 3/5`. -/
lemma z_one_tenth : z (1 / 10) = 3 / 5 := by
  unfold z
  rw [show (1 / 10 : ℝ) * (1 - 1 / 10) = (3 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

end BscReliability
