import Conjectures.JohnsonNearlySidonBlocks.Size
import Mathlib.Algebra.Order.Ring.Pow

/-!
# Prescribing the cardinality

For fixed `h ≥ 2` and `q ≥ h` we fix the progression length `m` and, for every large `n`,
choose `p ≡ 1 (mod D)` proportional to `n` and pad one coarse point so that `|A| = n`
exactly.
-/

namespace JohnsonNearlySidonBlocks

open Finset

variable (h q : ℕ)

lemma Lval_le (κ : ℤ) (hκ : 0 ≤ κ) :
    Lval h q κ ≤ (pval h q κ + h * Dval h q) ^ h := by
  unfold Lval
  have := prod_le_prod₀ (s := (univ : Finset (Fin h))) (f := mval h q κ)
    (g := fun _ => pval h q κ + h * Dval h q) (fun j _ => (mval_pos h q hκ j).le)
    (fun j _ => by
      unfold mval
      have := (Dval_pos h q).le
      have : ((j : ℕ) : ℤ) ≤ h := by exact_mod_cast j.2.le
      nlinarith)
  simpa using this

/-- The top-digit count is `O_q(p)`. -/
lemma tc_le (hh : 1 ≤ h) (hq : 2 ≤ q) (κ : ℤ) (hκ : 1 ≤ κ)
    (hp : (h : ℤ) * Dval h q ≤ pval h q κ) :
    tc h q κ ≤ 2 ^ h * q ^ (h - 1) * pval h q κ + 1 := by
  set p := pval h q κ
  set b := bc h q κ
  set L := Lval h q κ
  set t := tc h q κ
  have hp2 : 2 ≤ p := pval_ge_two h q κ hκ
  have hb1 : 1 ≤ b := bc_pos h q (by omega)
  have hbN : 0 < b ^ (h - 1) := pow_pos (by omega) _
  have ht1 : b ^ (h - 1) * (t - 1) ≤ L - 1 := by
    simp only [t, tc, add_sub_cancel_right]
    rw [mul_comm]; exact Int.ediv_mul_le _ (ne_of_gt hbN)
  have ht0 : 0 ≤ t - 1 := by
    simp only [t, tc, add_sub_cancel_right]
    exact Int.ediv_nonneg (by have := Lval_pos h q (show (0 : ℤ) ≤ κ by omega); omega) hbN.le
  have hqb : p ≤ q * b := by
    simp only [b, bc]
    have := Int.emod_add_ediv_mul p q
    have := Int.emod_lt_of_pos p (show (0 : ℤ) < q by omega)
    nlinarith
  have hLle : L ≤ (2 * p) ^ h := by
    have := Lval_le h q κ (by omega)
    exact this.trans (pow_le_pow_left₀ (by have := (Dval_pos h q).le; positivity) (by linarith) _)
  -- `p^{h-1} (t-1) ≤ (qb)^{h-1} (t-1) ≤ q^{h-1} (L-1) < q^{h-1} 2^h p^h`
  have h1 : p ^ (h - 1) * (t - 1) ≤ (q * b) ^ (h - 1) * (t - 1) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by omega) hqb _) ht0
  have h2 : (q * b) ^ (h - 1) * (t - 1) ≤ (q : ℤ) ^ (h - 1) * (L - 1) := by
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left ht1 (by positivity)
  have h3 : (q : ℤ) ^ (h - 1) * (L - 1) < (q : ℤ) ^ (h - 1) * (2 ^ h * p ^ h) := by
    have : L - 1 < 2 ^ h * p ^ h := by rw [← mul_pow]; linarith
    exact mul_lt_mul_of_pos_left this (by positivity)
  have h4 : (q : ℤ) ^ (h - 1) * (2 ^ h * p ^ h) = p ^ (h - 1) * (2 ^ h * q ^ (h - 1) * p) := by
    have : p ^ h = p ^ (h - 1) * p := by rw [← pow_succ]; congr 1; omega
    rw [this]; ring
  have h5 : p ^ (h - 1) * (t - 1) < p ^ (h - 1) * (2 ^ h * q ^ (h - 1) * p) := by
    rw [← h4]; linarith
  have := lt_of_mul_lt_mul_left h5 (by positivity)
  linarith

lemma card_Edig00_le (m : ℕ) (hh : 1 ≤ h) (hq : 2 ≤ q) (hm : 1 ≤ m) (κ : ℤ) (hκ : 1 ≤ κ) :
    ((Edig h q m κ ∅ 0 0).card : ℤ) ≤ (Aset h q m κ ∅).card := by
  have hE0 := Edig_bounds h q m hh hq hκ (T := ∅) (by simp)
  have hc := card_Aset h q m κ hh (by omega) hE0 rfl
  have hmem : ((0 : ℕ), (0 : ℤ)) ∈ idx q m := by
    simp only [idx, mem_product, mem_range, mem_Ico]; omega
  have := single_le_sum (s := idx q m) (f := fun ix : ℕ × ℤ => ((Edig h q m κ ∅ ix.1 ix.2).card : ℤ))
    (fun _ _ => Nat.cast_nonneg _) hmem
  rw [hc]; exact this

/-- The unpadded size is at most `Γ (p - 1)` once `p` is large. -/
lemma size_bound (m : ℕ) (hh : 1 ≤ h) (hq : 2 ≤ q) (hmZ : (m : ℤ) = 4 * Rc h q * 2 ^ h * q ^ h)
    (κ : ℤ) (hκ : 1 ≤ κ)
    (hp : 2 * Hval h q * q * m + 2 * ((h : ℤ) - 1) * m * q + 4 * q * Rc h q +
      m * (q + 2 * h) + h * Dval h q ≤ pval h q κ) :
    ((Aset h q m κ ∅).card : ℤ) ≤ m * (q + 2 * h) * (pval h q κ - 1) := by
  have h1 := card_Aset_empty_le h q m κ hh hq hκ
  have hH0 := Hval_nonneg h q
  have hR := one_le_Rc h q hh
  have hm1 : (1 : ℤ) ≤ m := by
    rw [hmZ]
    have : (1 : ℤ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
    have : (1 : ℤ) ≤ (q : ℤ) ^ h := one_le_pow₀ (by exact_mod_cast (show 1 ≤ q by omega))
    have : (1 : ℤ) ≤ 2 ^ h * (q : ℤ) ^ h := one_le_mul_of_one_le_of_one_le (by assumption) this
    nlinarith
  have hD := Dval_pos h q
  have hhD : (h : ℤ) * Dval h q ≤ pval h q κ := by
    have : 0 ≤ 2 * Hval h q * q * m + 2 * ((h : ℤ) - 1) * m * q + 4 * q * Rc h q +
      m * (q + 2 * h) := by
      have : (0 : ℤ) ≤ (h : ℤ) - 1 := by omega
      positivity
    linarith
  have ht := tc_le h q hh hq κ hκ hhD
  have hqb : (q : ℤ) * bc h q κ ≤ pval h q κ + q := by
    simp only [bc]
    have := Int.ediv_mul_le (pval h q κ) (show (q : ℤ) ≠ 0 by omega)
    linarith
  have hh0 : (0 : ℤ) ≤ (h : ℤ) - 1 := by omega
  have s1 : (q : ℤ) * m * (2 * ((h : ℤ) - 1) * bc h q κ) ≤
      2 * ((h : ℤ) - 1) * m * (pval h q κ + q) := by
    have : (q : ℤ) * m * (2 * ((h : ℤ) - 1) * bc h q κ) =
        2 * ((h : ℤ) - 1) * m * ((q : ℤ) * bc h q κ) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hqb (mul_nonneg (by linarith) (by linarith))
  have s2 : 4 * (q : ℤ) * Rc h q * tc h q κ ≤
      4 * q * Rc h q * (2 ^ h * q ^ (h - 1) * pval h q κ + 1) :=
    mul_le_mul_of_nonneg_left ht (by positivity)
  have s3 : 4 * (q : ℤ) * Rc h q * (2 ^ h * q ^ (h - 1) * pval h q κ + 1) =
      m * pval h q κ + 4 * q * Rc h q := by
    rw [hmZ]
    have : (q : ℤ) ^ h = q * q ^ (h - 1) := by rw [← pow_succ']; congr 1; omega
    rw [this]; ring
  have s4 : pval h q κ ≤ (m : ℤ) * pval h q κ := by
    have := pval_ge_two h q κ hκ
    nlinarith
  have s5 : (q : ℤ) * m * (pval h q κ + 2 * Hval h q + 2 * ((h : ℤ) - 1) * bc h q κ) =
      q * m * pval h q κ + 2 * Hval h q * q * m + q * m * (2 * ((h : ℤ) - 1) * bc h q κ) := by ring
  rw [s5] at h1
  have : 0 ≤ (h : ℤ) * Dval h q := by positivity
  nlinarith

/-- Padding one coarse point to reach the exact size `n`. -/
lemma pad_exists (m : ℕ) (hh : 1 ≤ h) (hq : 2 ≤ q) (hm : 1 ≤ m) (κ : ℤ) (hκ : 1 ≤ κ) (n : ℕ)
    (hA0n : (Aset h q m κ ∅).card ≤ n) (hLn : (n : ℤ) ≤ Lval h q κ) :
    ∃ T : Finset ℤ, (∀ e ∈ T, 0 ≤ e ∧ e ≤ Lval h q κ - 1) ∧ (Aset h q m κ T).card = n := by
  have hE00 := card_Edig00_le h q m hh hq hm κ hκ
  have hL0 := Lval_pos h q (show (0 : ℤ) ≤ κ by omega)
  have hUcard : n - (Aset h q m κ ∅).card ≤ ((Ico 0 (Lval h q κ)) \ Edig h q m κ ∅ 0 0).card := by
    have h1 : (Ico 0 (Lval h q κ)).card - (Edig h q m κ ∅ 0 0).card ≤
        ((Ico 0 (Lval h q κ)) \ Edig h q m κ ∅ 0 0).card := le_card_sdiff _ _
    have h2 : ((Ico 0 (Lval h q κ)).card : ℤ) = Lval h q κ := by rw [Int.card_Ico]; omega
    have hle : (Edig h q m κ ∅ 0 0).card ≤ (Ico 0 (Lval h q κ)).card := by
      have : ((Edig h q m κ ∅ 0 0).card : ℤ) ≤ (Ico 0 (Lval h q κ)).card := by omega
      exact_mod_cast this
    have h3 : n - (Aset h q m κ ∅).card ≤ (Ico 0 (Lval h q κ)).card - (Edig h q m κ ∅ 0 0).card := by
      have : ((n - (Aset h q m κ ∅).card : ℕ) : ℤ) ≤
          ((Ico 0 (Lval h q κ)).card - (Edig h q m κ ∅ 0 0).card : ℕ) := by
        push_cast [Nat.cast_sub hA0n, Nat.cast_sub hle]
        omega
      exact_mod_cast this
    omega
  obtain ⟨T, hTU, hTcard⟩ := exists_subset_card_eq hUcard
  have hT : ∀ e ∈ T, 0 ≤ e ∧ e ≤ Lval h q κ - 1 := by
    intro e he
    have := hTU he
    simp only [mem_sdiff, mem_Ico] at this
    omega
  have hdisj : Disjoint (Edig h q m κ ∅ 0 0) T := by
    rw [disjoint_right]
    intro e he
    exact (mem_sdiff.1 (hTU he)).2
  refine ⟨T, hT, ?_⟩
  have := card_Aset_pad h q m κ hh hq hm hκ hT hdisj
  rw [hTcard] at this
  push_cast [Nat.cast_sub hA0n] at this
  exact_mod_cast (by linarith : ((Aset h q m κ T).card : ℤ) = n)

/-- The lower-order density `descF(q,h)/(q+2h)^h`. -/
noncomputable def gq : ℝ := (q.descFactorial h : ℝ) / ((q : ℝ) + 2 * h) ^ h

/-- An explicit lower bound tending to `1`. -/
noncomputable def lq : ℝ := (1 - 3 * (h : ℝ) / ((q : ℝ) + 2 * h)) ^ h - 1 / q

lemma gq_nonneg : 0 ≤ gq h q := by unfold gq; positivity

lemma gq_le_one : gq h q ≤ 1 := by
  unfold gq
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simp
  have hpos : (0 : ℝ) < (q : ℝ) + 2 * h := by
    have : (0 : ℝ) < h := by exact_mod_cast hh
    positivity
  rw [div_le_one (pow_pos hpos _)]
  have h1 : (q.descFactorial h : ℝ) ≤ (q : ℝ) ^ h := by exact_mod_cast Nat.descFactorial_le_pow q h
  exact h1.trans (pow_le_pow_left₀ (by positivity) (by linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]) _)

lemma lq_le (hq : h ≤ q) (hq1 : 1 ≤ q) : lq h q ≤ gq h q - 1 / q := by
  unfold lq gq
  have hpos : (0 : ℝ) < (q : ℝ) + 2 * h := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    positivity
  have hqh : (h : ℝ) ≤ q := by exact_mod_cast hq
  have hb0 : 0 ≤ 1 - 3 * (h : ℝ) / ((q : ℝ) + 2 * h) := by
    rw [sub_nonneg, div_le_one hpos]; linarith
  have hsub : (((q + 1 - h : ℕ) : ℝ)) = (q : ℝ) + 1 - h := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have h1 : 1 - 3 * (h : ℝ) / ((q : ℝ) + 2 * h) ≤ ((q + 1 - h : ℕ) : ℝ) / ((q : ℝ) + 2 * h) := by
    rw [hsub, le_div_iff₀ hpos, sub_mul, div_mul_cancel₀ _ hpos.ne']
    linarith
  have h2 := pow_le_pow_left₀ hb0 h1 h
  rw [div_pow] at h2
  have h3 : (((q + 1 - h : ℕ) : ℝ)) ^ h ≤ (q.descFactorial h : ℝ) := by
    exact_mod_cast Nat.pow_sub_le_descFactorial q h
  have h4 := div_le_div_of_nonneg_right h3 (pow_pos hpos h).le
  linarith

/-- Bernoulli's inequality in homogeneous form. -/
lemma bern (N x : ℝ) (hN : 0 < N) (hxN : x ≤ N) (k : ℕ) :
    N ^ k * (1 - k * x / N) ≤ (N - x) ^ k := by
  have hxn : x / N ≤ 1 := (div_le_one hN).2 hxN
  have h1 := one_add_mul_le_pow (a := -(x / N)) (by linarith) k
  have h2 : N - x = N * (1 + -(x / N)) := by field_simp; ring
  rw [h2, mul_pow]
  have : N ^ k * (1 - k * x / N) = N ^ k * (1 + k * -(x / N)) := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

lemma real_chain (g N x Y Q : ℝ) (k : ℕ) (hk : 1 ≤ k) (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hN : 0 < N)
    (hx0 : 0 ≤ x) (hQ : 1 ≤ Q) (hqx : Q * k * x ≤ N) (hY : N - x ≤ Y) :
    (g - 1 / Q) * N ^ k ≤ g * Y ^ k := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hQk : 1 ≤ Q * k := one_le_mul_of_one_le_of_one_le hQ hk'
  have hxN : x ≤ N := by nlinarith
  have b := bern N x hN hxN k
  have hY' : (N - x) ^ k ≤ Y ^ k := pow_le_pow_left₀ (by linarith) hY k
  have hr : k * x / N ≤ 1 / Q := by
    rw [div_le_div_iff₀ hN (by linarith)]; nlinarith
  have h3 : g * (k * x / N) ≤ 1 / Q := (mul_le_of_le_one_left (by positivity) hg1).trans hr
  have hNk : 0 ≤ N ^ k := by positivity
  have h4 := mul_le_mul_of_nonneg_right h3 hNk
  calc (g - 1 / Q) * N ^ k ≤ g * (N ^ k * (1 - k * x / N)) := by nlinarith
    _ ≤ g * (N - x) ^ k := mul_le_mul_of_nonneg_left b hg0
    _ ≤ g * Y ^ k := mul_le_mul_of_nonneg_left hY' hg0

set_option maxHeartbeats 1000000 in
/-- The construction for one value of `n`, with all constants fixed. -/
lemma construct_n (hh : 2 ≤ h) (hq : h ≤ q) (m : ℕ) (hmZ : (m : ℤ) = 4 * Rc h q * 2 ^ h * q ^ h)
    (hm1 : 1 ≤ m) (Γ : ℤ) (hΓ : Γ = m * (q + 2 * h)) (D : ℤ) (hD : D = Dval h q)
    (hD1 : 1 ≤ D) (hΓ1 : 1 ≤ Γ) (C₁ : ℤ) (hC₁ : C₁ = 2 * Hval h q * q * m +
      2 * ((h : ℤ) - 1) * m * q + 4 * q * Rc h q) (hC₁0 : 0 ≤ C₁)
    (p₀ : ℤ) (hp₀ : p₀ = C₁ + Γ + h * D + D + 1) (n : ℕ)
    (hn : (p₀ * D * Γ * (q * h)).toNat ≤ n) : ∃ A : Finset ℤ,
      A.card = n ∧ (∀ a ∈ A, 0 < a) ∧ ∀ r s : ℕ, r + s = h →
        blockCount (signedSumset A r s) 1 ≤ (q * m) ^ h ∧
        RunsAtLeast (signedSumset A r s) (1 / (2 * (Γ : ℝ)) ^ h * (n : ℝ) ^ h) ∧
        lq h q * (n : ℝ) ^ h ≤ ((signedSumset A r s).card : ℝ) * (r.factorial * s.factorial) := by
  have hq2 : 2 ≤ q := by omega
  have hhD : 0 ≤ (h : ℤ) * D := by positivity
  have hp₀1 : 1 ≤ p₀ := by omega
  have hqh1 : (1 : ℤ) ≤ (q : ℤ) * h := by
    have : (1 : ℤ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
    have : (1 : ℤ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
    exact one_le_mul_of_one_le_of_one_le (by assumption) this
  have hDΓ : 0 < D * Γ := by positivity
  have hnZ : p₀ * D * Γ * (q * h) ≤ (n : ℤ) := Int.toNat_le.mp hn
  have hp0DΓ : p₀ * (D * Γ) ≤ (n : ℤ) := by
    have : 0 ≤ p₀ * D * Γ := by positivity
    have := le_mul_of_one_le_right this hqh1
    linarith [mul_assoc p₀ D Γ]
  have hqhDΓ : (q * h : ℤ) * (D * Γ) ≤ n := by
    have : 0 ≤ D * Γ * (q * h) := by positivity
    have := le_mul_of_one_le_left this hp₀1
    nlinarith
  obtain ⟨κ, hκ⟩ : ∃ κ : ℤ, κ = (n : ℤ) / (D * Γ) := ⟨_, rfl⟩
  have hκp₀ : p₀ ≤ κ := by rw [hκ]; exact (Int.le_ediv_iff_mul_le hDΓ).2 hp0DΓ
  have hκ1 : 1 ≤ κ := by omega
  have hlow : D * Γ * κ ≤ n := by rw [hκ]; exact Int.mul_ediv_self_le hDΓ.ne'
  have hhigh : (n : ℤ) < D * Γ * κ + D * Γ := by rw [hκ]; exact Int.lt_mul_ediv_self_add hDΓ
  have hpv : pval h q κ = 1 + D * κ := by unfold pval; rw [hD]
  obtain ⟨p, hp⟩ : ∃ p : ℤ, p = pval h q κ := ⟨_, rfl⟩
  have hpκ : κ ≤ D * κ := le_mul_of_one_le_left (by omega) hD1
  have hpbig : C₁ + Γ + h * D ≤ p := by rw [hp, hpv]; omega
  have hsz := size_bound h q m (by omega) hq2 hmZ κ hκ1 (by rw [← hC₁, ← hp, ← hD, ← hΓ]; linarith)
  rw [← hp] at hsz
  have hΓeq : ((m : ℤ) * (q + 2 * h)) = Γ := hΓ.symm
  rw [hΓeq] at hsz
  have hA0 : ((Aset h q m κ ∅).card : ℤ) ≤ n := by
    have : Γ * (p - 1) = D * Γ * κ := by rw [hp, hpv]; ring
    linarith
  have hpL : p ^ h ≤ Lval h q κ := by rw [hp]; exact pow_le_Lval h q hκ1
  have hp1 : 1 ≤ p := by rw [hp, hpv]; nlinarith
  have hDp : D ≤ p := by rw [hp, hpv]; nlinarith
  have hnp : (n : ℤ) ≤ Γ * (p - 1 + D) := by
    have : Γ * (p - 1 + D) = D * Γ * κ + D * Γ := by rw [hp, hpv]; ring
    linarith
  have hp2 : p ^ 2 ≤ p ^ h := pow_le_pow_right₀ hp1 hh
  have hLn : (n : ℤ) ≤ Lval h q κ := by
    have hΓp : Γ ≤ p - D - 1 := by linarith
    have : Γ * (p - 1 + D) ≤ (p - D - 1) * (p - 1 + D) :=
      mul_le_mul_of_nonneg_right hΓp (by linarith)
    nlinarith
  obtain ⟨T, hT, hcard⟩ := pad_exists h q m (by omega) hq2 hm1 κ hκ1 n
    (by exact_mod_cast hA0) hLn
  refine ⟨Aset h q m κ T, hcard, Aset_pos h q m κ (by omega) hq2 hκ1 hT, fun r s hrs => ?_⟩
  obtain ⟨hb, hrun, hcardL⟩ := sumset_props h q m κ (by omega) hq2 hκ1 hT hrs
  have hB := card_Bsumset_ge h q m hrs (by omega) (by omega) hm1
  refine ⟨hb, hrun.mono ?_, ?_⟩
  · -- `n ≤ 2 Γ p`, hence `n^h ≤ (2Γ)^h L`
    have h1 : (n : ℤ) ≤ 2 * Γ * p := by
      have : Γ * (p - 1 + D) ≤ Γ * (2 * p) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    have h2 : (n : ℤ) ^ h ≤ (2 * Γ * p) ^ h := pow_le_pow_left₀ (Int.natCast_nonneg n) h1 h
    have h3 : (2 * Γ * p) ^ h ≤ (2 * Γ) ^ h * Lval h q κ := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left hpL (by positivity)
    have h4 : ((n : ℝ)) ^ h ≤ (2 * (Γ : ℝ)) ^ h * (Lval h q κ : ℝ) := by
      exact_mod_cast h2.trans h3
    have hpos : (0 : ℝ) < (2 * (Γ : ℝ)) ^ h := by
      have : (1 : ℝ) ≤ Γ := by exact_mod_cast hΓ1
      positivity
    rw [one_div_mul_eq_div, div_le_iff₀ hpos]
    linarith
  · -- integer lower bound `descF m^h p^h ≤ |rA - sA| r! s!`
    have hBz : ((q.descFactorial h * m ^ h : ℕ) : ℤ) ≤
        ((signedSumset (Bset h q m) r s).card : ℤ) * ((r.factorial * s.factorial : ℕ) : ℤ) := by
      exact_mod_cast hB
    have hL0 : 0 < Lval h q κ := Lval_pos h q (by omega)
    have hz : ((q.descFactorial h * m ^ h : ℕ) : ℤ) * p ^ h ≤
        ((signedSumset (Aset h q m κ T) r s).card : ℤ) * ((r.factorial * s.factorial : ℕ) : ℤ) := by
      have e1 := mul_le_mul_of_nonneg_left hpL (show (0 : ℤ) ≤ ((q.descFactorial h * m ^ h : ℕ) : ℤ)
        by positivity)
      have e2 := mul_le_mul_of_nonneg_right hBz hL0.le
      have e3 := mul_le_mul_of_nonneg_right hcardL
        (show (0 : ℤ) ≤ ((r.factorial * s.factorial : ℕ) : ℤ) by positivity)
      refine e1.trans (e2.trans (le_of_eq_of_le ?_ e3))
      ring
    have hzR : ((q.descFactorial h : ℝ) * (m : ℝ) ^ h) * (p : ℝ) ^ h ≤
        ((signedSumset (Aset h q m κ T) r s).card : ℝ) * (r.factorial * s.factorial) := by
      exact_mod_cast hz
    have hqpos : (0 : ℝ) < (q : ℝ) + 2 * h := by positivity
    have hgY : gq h q * ((Γ : ℝ) * p) ^ h = ((q.descFactorial h : ℝ) * (m : ℝ) ^ h) * (p : ℝ) ^ h := by
      have : (Γ : ℝ) = (m : ℝ) * ((q : ℝ) + 2 * h) := by rw [hΓ]; push_cast; ring
      rw [this, gq, mul_pow, mul_pow]
      field_simp
    have hch := real_chain (gq h q) (n : ℝ) ((D : ℝ) * Γ) ((Γ : ℝ) * p) (q : ℝ) h (by omega)
      (gq_nonneg h q) (gq_le_one h q)
      (by have : (1 : ℤ) ≤ n := by nlinarith
          exact_mod_cast (show (0 : ℤ) < n by omega))
      (by have : (0 : ℤ) ≤ D * Γ := hDΓ.le
          exact_mod_cast this)
      (by exact_mod_cast (show 1 ≤ q by omega))
      (by have : ((q : ℤ) * h) * (D * Γ) ≤ n := hqhDΓ
          have : ((q : ℝ) * h) * ((D : ℝ) * Γ) ≤ n := by exact_mod_cast this
          linarith)
      (by have : (n : ℤ) - D * Γ ≤ Γ * p := by nlinarith
          exact_mod_cast this)
    have hl := lq_le h q hq (by omega)
    have hnn : (0 : ℝ) ≤ (n : ℝ) ^ h := by positivity
    have := mul_le_mul_of_nonneg_right hl hnn
    linarith

/-- **The construction for a fixed number `q` of colours.** -/
theorem construct (hh : 2 ≤ h) (hq : h ≤ q) :
    ∃ B : ℕ, ∃ c : ℝ, ∃ N₀ : ℕ, ∃ A : ℕ → Finset ℤ, 0 < c ∧ ∀ n : ℕ, N₀ ≤ n →
      (A n).card = n ∧ (∀ a ∈ A n, 0 < a) ∧ ∀ r s : ℕ, r + s = h →
        blockCount (signedSumset (A n) r s) 1 ≤ B ∧
        RunsAtLeast (signedSumset (A n) r s) (c * (n : ℝ) ^ h) ∧
        lq h q * (n : ℝ) ^ h ≤
          ((signedSumset (A n) r s).card : ℝ) * (r.factorial * s.factorial) := by
  have hq2 : 2 ≤ q := by omega
  have hR := one_le_Rc h q (by omega)
  obtain ⟨m, hmZ⟩ : ∃ m : ℕ, (m : ℤ) = 4 * Rc h q * 2 ^ h * q ^ h :=
    ⟨(4 * Rc h q * 2 ^ h * q ^ h).toNat, Int.toNat_of_nonneg (by
      have : (0 : ℤ) ≤ 2 ^ h * (q : ℤ) ^ h := by positivity
      have := mul_nonneg (show (0 : ℤ) ≤ 4 * Rc h q by linarith) this
      linarith [mul_assoc (4 * Rc h q) (2 ^ h) ((q : ℤ) ^ h)])⟩
  have hm1 : 1 ≤ m := by
    have : (1 : ℤ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℤ) ≤ (q : ℤ) ^ h := one_le_pow₀ (by exact_mod_cast (show 1 ≤ q by omega))
    have h3 : (1 : ℤ) ≤ 2 ^ h * (q : ℤ) ^ h := one_le_mul_of_one_le_of_one_le this h2
    have h4 : (1 : ℤ) ≤ 4 * Rc h q := by linarith
    have : (1 : ℤ) ≤ (m : ℤ) := by
      rw [hmZ, mul_assoc]; exact one_le_mul_of_one_le_of_one_le h4 h3
    exact_mod_cast this
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : ℤ, Γ = m * (q + 2 * h) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℤ, D = Dval h q := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := by rw [hD]; exact Dval_pos h q
  have hΓ1 : 1 ≤ Γ := by
    rw [hΓ]
    have : (1 : ℤ) ≤ m := by exact_mod_cast hm1
    have : (1 : ℤ) ≤ q + 2 * h := by have : (2 : ℤ) ≤ q := by exact_mod_cast hq2
                                     omega
    exact one_le_mul_of_one_le_of_one_le (by assumption) this
  have hH0 := Hval_nonneg h q
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℤ, C₁ = 2 * Hval h q * q * m + 2 * ((h : ℤ) - 1) * m * q +
      4 * q * Rc h q := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by
    rw [hC₁]
    have : (0 : ℤ) ≤ (h : ℤ) - 1 := by omega
    have : 0 ≤ 4 * (q : ℤ) * Rc h q := mul_nonneg (by positivity) (by linarith)
    positivity
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : ℤ, p₀ = C₁ + Γ + h * D + D + 1 := ⟨_, rfl⟩
  have key := construct_n h q hh hq m hmZ hm1 Γ hΓ D hD hD1 hΓ1 C₁ hC₁ hC₁0 p₀ hp₀
  choose! A hA using key
  refine ⟨(q * m) ^ h, 1 / (2 * (Γ : ℝ)) ^ h, (p₀ * D * Γ * (q * h)).toNat, A, ?_, hA⟩
  have : (1 : ℝ) ≤ Γ := by exact_mod_cast hΓ1
  positivity

end JohnsonNearlySidonBlocks
