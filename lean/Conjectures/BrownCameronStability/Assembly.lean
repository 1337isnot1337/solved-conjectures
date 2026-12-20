import Conjectures.BrownCameronStability.Asymptotics

/-! Combining the estimates: for each fixed `λ`, the good events have probability at least
`1 - e^{-λ} - δ` along the tuned orders. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

open Finset Filter Topology

namespace BrownCameronStability

variable {n : ℕ}

lemma pr_X_zero_le_exp {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : ℕ) :
    pr (1 - q) (fun ω : Omega n => X k ω = 0) ≤ Real.exp (-mu n k q) + D (1 - q) n k := by
  have h := pr_X_eq_zero_le (p := 1 - q) (by linarith) (by linarith) k (n := n)
  rw [sub_sub_cancel] at h
  refine le_trans h (add_le_add_left ?_ _)
  set s := q ^ k.choose 2
  have hs0 : 0 ≤ s := pow_nonneg hq0 _
  have hs1 : s ≤ 1 := pow_le_one₀ hq0 hq1
  calc (1 - s) ^ n.choose k ≤ Real.exp (-s) ^ n.choose k := by
        apply pow_le_pow_left₀ (by linarith)
        have := Real.add_one_le_exp (-s); linarith
    _ = Real.exp (-mu n k q) := by
        rw [← Real.exp_nat_mul]; congr 1; unfold mu; ring

/-- Three-way union bound with a complement. -/
lemma pr_ge_of_cover (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : Omega n → Prop)
    (B : List (Omega n → Prop)) (hcover : ∀ ω, (∀ b ∈ B, ¬ b ω) → A ω) :
    1 - (B.map (fun b => pr p b)).sum ≤ pr p A := by
  induction B generalizing A with
  | nil =>
    simp only [List.map_nil, List.sum_nil, sub_zero]
    have : pr p A = pr p (fun _ => True) := pr_congr (fun ω => ⟨fun _ => trivial,
      fun _ => hcover ω (by simp)⟩)
    rw [this, pr_true]
  | cons b B ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := ih (fun ω => b ω ∨ A ω) (by
      intro ω hω
      by_cases hb : b ω
      · exact Or.inl hb
      · exact Or.inr (hcover ω (by
          intro b' hb'
          rcases List.mem_cons.mp hb' with rfl | hb'
          · exact hb
          · exact hω b' hb')))
    have h2 := pr_or_le hp0 hp1 b A
    linarith

/-- Chebyshev term estimate. -/
lemma cheb_term {m D M ε k A B δ' : ℝ} (hM : 0 < M) (hmM : M ≤ m) (hε : 0 < ε)
    (hD : D ≤ k * (m ^ 2 * A ^ 2 + m * B)) (hA : k * A ^ 2 ≤ δ') (hB : k * B ≤ δ')
    (hk : 0 ≤ k) (hB0 : 0 ≤ B) :
    (m + D) / (ε * m) ^ 2 ≤ (1 / M + δ' + δ' / M) / ε ^ 2 := by
  have hm : 0 < m := lt_of_lt_of_le hM hmM
  have hδ0 : 0 ≤ δ' := le_trans (mul_nonneg hk hB0) hB
  have key : (m + D) / m ^ 2 ≤ 1 / M + δ' + δ' / M := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : m ≤ 1 / M * m ^ 2 := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hM]; nlinarith
    have h2 : k * (m ^ 2 * A ^ 2) ≤ δ' * m ^ 2 := by
      have := mul_le_mul_of_nonneg_right hA (sq_nonneg m); nlinarith
    have h3 : k * (m * B) ≤ δ' / M * m ^ 2 := by
      have e : δ' / M * m ^ 2 = δ' * m * (m / M) := by field_simp
      rw [e]
      have hmM' : 1 ≤ m / M := by rw [le_div_iff₀ hM]; linarith
      have : k * (m * B) = (k * B) * m := by ring
      rw [this]
      calc (k * B) * m ≤ δ' * m := mul_le_mul_of_nonneg_right hB hm.le
        _ = δ' * m * 1 := by ring
        _ ≤ δ' * m * (m / M) := mul_le_mul_of_nonneg_left hmM' (by positivity)
    nlinarith
  calc (m + D) / (ε * m) ^ 2 = ((m + D) / m ^ 2) / ε ^ 2 := by field_simp
    _ ≤ (1 / M + δ' + δ' / M) / ε ^ 2 := div_le_div_of_nonneg_right key (by positivity)

lemma close_bounds {x : ℕ} {m ε : ℝ} (h : ¬ ε * m ≤ |(x : ℝ) - m|) :
    (x : ℝ) < (1 + ε) * m ∧ (1 - ε) * m < x := by
  push Not at h
  rw [abs_lt] at h
  constructor <;> linarith [h.1, h.2]

lemma hurwitz_of_close {x1 x2 x3 xk : ℕ} {m1 m2 m3 ε θ : ℝ} (hε : 0 < ε) (hθ0 : 0 ≤ θ)
    (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2)
    (h1 : ¬ ε * m1 ≤ |(x1 : ℝ) - m1|) (h2 : ¬ ε * m2 ≤ |(x2 : ℝ) - m2|)
    (h3 : ¬ ε * m3 ≤ |(x3 : ℝ) - m3|) (hθ : m1 * m2 ≤ θ * m3)
    (hεθ : (1 + ε) ^ 2 * θ ≤ 1 - ε) (hk : 1 ≤ xk) (hm3 : 0 ≤ m3) : x1 * x2 < xk * x3 := by
  obtain ⟨a1, -⟩ := close_bounds h1
  obtain ⟨a2, -⟩ := close_bounds h2
  obtain ⟨-, b3⟩ := close_bounds h3
  have hx1 : (0 : ℝ) ≤ x1 := by positivity
  have hx2 : (0 : ℝ) ≤ x2 := by positivity
  have hp : (x1 : ℝ) * x2 ≤ ((1 + ε) * m1) * ((1 + ε) * m2) :=
    mul_le_mul a1.le a2.le hx2 (by positivity)
  have hq : ((1 + ε) * m1) * ((1 + ε) * m2) ≤ (1 + ε) ^ 2 * θ * m3 := by
    have : ((1 + ε) * m1) * ((1 + ε) * m2) = (1 + ε) ^ 2 * (m1 * m2) := by ring
    rw [this, mul_assoc]
    exact mul_le_mul_of_nonneg_left hθ (by positivity)
  have hr : (1 + ε) ^ 2 * θ * m3 ≤ (1 - ε) * m3 := mul_le_mul_of_nonneg_right hεθ hm3
  have hlt : (x1 : ℝ) * x2 < x3 := by linarith
  have : x1 * x2 < x3 := by exact_mod_cast hlt
  calc x1 * x2 < x3 := this
    _ = 1 * x3 := (one_mul _).symm
    _ ≤ xk * x3 := Nat.mul_le_mul_right _ hk

lemma lc_of_close {x1 x2 xk : ℕ} {m1 m2 ε θ : ℝ} (hε : 0 < ε) (hθ0 : 0 ≤ θ)
    (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2)
    (h1 : ¬ ε * m1 ≤ |(x1 : ℝ) - m1|) (h2 : ¬ ε * m2 ≤ |(x2 : ℝ) - m2|)
    (hθ : m1 ^ 2 ≤ θ * m2) (hεθ : (1 + ε) ^ 2 * θ ≤ 1 - ε) (hk : 1 ≤ xk) :
    x1 ^ 2 < x2 * xk := by
  obtain ⟨a1, -⟩ := close_bounds h1
  obtain ⟨-, b2⟩ := close_bounds h2
  have hx1 : (0 : ℝ) ≤ x1 := by positivity
  have hp : (x1 : ℝ) ^ 2 ≤ ((1 + ε) * m1) ^ 2 := pow_le_pow_left₀ hx1 a1.le 2
  have hq : ((1 + ε) * m1) ^ 2 ≤ (1 + ε) ^ 2 * θ * m2 := by
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left hθ (by positivity)
  have hr : (1 + ε) ^ 2 * θ * m2 ≤ (1 - ε) * m2 := mul_le_mul_of_nonneg_right hεθ hm2
  have hlt : (x1 : ℝ) ^ 2 < x2 := by linarith
  have : x1 ^ 2 < x2 := by exact_mod_cast hlt
  calc x1 ^ 2 < x2 := this
    _ = x2 * 1 := (mul_one _).symm
    _ ≤ x2 * xk := Nat.mul_le_mul_left _ hk

/-- Choice of `ε` with `r (1+ε)^5 ≤ 1 - ε`. -/
lemma eps_choice {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 < (1 - r) / 32 ∧ (1 - r) / 32 ≤ 1 ∧ r * (1 + (1 - r) / 32) ^ 5 ≤ 1 - (1 - r) / 32 := by
  set ε := (1 - r) / 32 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hε1 : ε ≤ 1 := by rw [hε]; linarith
  refine ⟨hε0, hε1, ?_⟩
  have h5 : (1 + ε) ^ 5 ≤ 1 + 31 * ε := by
    have h2 : ε ^ 2 ≤ ε := by nlinarith
    have h3 : ε ^ 3 ≤ ε := by nlinarith
    have h4 : ε ^ 4 ≤ ε := by nlinarith
    have h5' : ε ^ 5 ≤ ε := by nlinarith
    nlinarith
  calc r * (1 + ε) ^ 5 ≤ r * (1 + 31 * ε) := mul_le_mul_of_nonneg_left h5 hr0
    _ ≤ 1 - ε := by rw [hε]; nlinarith

variable {ρ lam : ℝ}

/-- **Hurwitz event along the tuned orders.** -/
theorem ev_pr_hurwitz (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hlam : 0 < lam) (hlamq : lam < (ρ ^ 4) ^ 2)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, 1 - Real.exp (-lam) - δ ≤
      pr (1 - ρ ^ 4) (fun ω : Omega (nk (ρ ^ 4) lam k) =>
        1 ≤ X k ω ∧ X (k + 1) ω = 0 ∧ X (k - 1) ω * X (k - 2) ω < X k ω * X (k - 3) ω) := by
  set q := ρ ^ 4 with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by rw [hq]; exact pow_lt_one₀ hρ0.le hρ1 (by norm_num)
  set r := lam / q ^ 2 with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one (by positivity)]; exact hlamq
  obtain ⟨hε0, hε1, hεr⟩ := eps_choice hr0 hr1
  set ε := (1 - r) / 32 with hε
  set θ := r * (1 + ε) ^ 3 with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hεθ : (1 + ε) ^ 2 * θ ≤ 1 - ε := by
    have : (1 + ε) ^ 2 * θ = r * (1 + ε) ^ 5 := by rw [hθ]; ring
    rw [this]; exact hεr
  set δ' := min 1 (min (δ / (4 * (4 * lam ^ 2 + 2 * lam))) (ε ^ 2 * δ / 18)) with hδ'
  have hδ'0 : 0 < δ' := by positivity
  set M := 18 / (ε ^ 2 * δ) with hM
  have hM0 : 0 < M := by positivity
  filter_upwards [ev_basic hρ0 hρ1 hlam, ev_ratios hρ0 hρ1 hlam hε0, ev_mu_k hρ0 hρ1 hlam hε0,
    ev_mu_succ hρ0 hρ1 hlam (show 0 < δ / 4 by positivity), ev_mu_chain hρ0 hρ1 hlam hM0,
    ev_D hρ0 hρ1 hlam hδ'0] with k hb hrat hmk hsucc hchain hD
  obtain ⟨hk12, hlt, -, -, h2k⟩ := hb
  obtain ⟨hNr, hk2r, -, hN3r, -⟩ := hrat
  obtain ⟨hDh, hkA, hkB⟩ := hD
  obtain ⟨hM1, hm12, hm23⟩ := hchain
  set N := nk (ρ ^ 4) lam k with hN
  have hk1 : 1 ≤ k := by omega
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hmnn : ∀ h, 0 ≤ mk ρ lam k h := fun h => mk_nonneg ρ lam hρ0 k h
  have hm1pos : 0 < mk ρ lam k (k - 1) := lt_of_lt_of_le hM0 hM1
  have hm2pos : 0 < mk ρ lam k (k - 2) := lt_of_lt_of_le hm1pos hm12
  have hm3pos : 0 < mk ρ lam k (k - 3) := lt_of_lt_of_le hm2pos hm23
  -- Hurwitz ratio
  have hratio : mk ρ lam k (k - 1) * mk ρ lam k (k - 2) ≤ θ * mk ρ lam k (k - 3) := by
    have r1 := mu_ratio N k q hk1 hlt.le
    have r3 := mu_ratio N (k - 2) q (by omega) (by omega)
    have e3 : k - 2 - 1 = k - 3 := by omega
    rw [e3] at r3
    have hc2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ k)]; simp
    rw [hc2] at r3
    have hqq : q ^ (k - 1) = q ^ 2 * q ^ (k - 3) := by rw [← pow_add]; congr 1; omega
    unfold mk
    rw [← hq]
    set m0 := mu N k q
    set m1 := mu N (k - 1) q
    set m2 := mu N (k - 2) q
    set m3 := mu N (k - 3) q
    have hk2pos : (0 : ℝ) < (k : ℝ) - 2 := by
      have : (12 : ℝ) ≤ k := by exact_mod_cast hk12
      linarith
    have hNk1 : (0 : ℝ) < (N : ℝ) - k + 1 := by
      have : (k : ℝ) < N := by exact_mod_cast hlt
      linarith
    have hq3 : 0 < q ^ (k - 3) := pow_pos hq0 _
    -- m1 m2 (k-2) q^2 (N-k+1) = m0 k m3 (N-k+3)
    have key : m1 * m2 * ((k : ℝ) - 2) * q ^ 2 * ((N : ℝ) - k + 1) * q ^ (k - 3) =
        m0 * k * m3 * ((N : ℝ) - k + 3) * q ^ (k - 3) := by
      have e1 : m1 * q ^ (k - 1) * ((N : ℝ) - k + 1) = m0 * k := r1
      have e2 : m3 * q ^ (k - 3) * ((N : ℝ) - ((k : ℝ) - 2) + 1) = m2 * ((k : ℝ) - 2) := r3
      rw [hqq] at e1
      have e2' : m2 * ((k : ℝ) - 2) = m3 * q ^ (k - 3) * ((N : ℝ) - k + 3) := by
        rw [← e2]; ring
      calc m1 * m2 * ((k : ℝ) - 2) * q ^ 2 * ((N : ℝ) - k + 1) * q ^ (k - 3)
          = (m1 * (q ^ 2 * q ^ (k - 3)) * ((N : ℝ) - k + 1)) * (m2 * ((k : ℝ) - 2)) := by ring
        _ = (m0 * k) * (m3 * q ^ (k - 3) * ((N : ℝ) - k + 3)) := by rw [e1, e2']
        _ = m0 * k * m3 * ((N : ℝ) - k + 3) * q ^ (k - 3) := by ring
    have key' : m1 * m2 * (((k : ℝ) - 2) * q ^ 2 * ((N : ℝ) - k + 1)) =
        m0 * k * m3 * ((N : ℝ) - k + 3) := by
      have := mul_right_cancel₀ hq3.ne' key
      linarith
    have hm0 : m0 ≤ lam * (1 + ε) := by have := hmk.2; unfold mk at this; exact this
    have hm0' : 0 ≤ m0 := by unfold m0 mu; positivity
    have hm3' : 0 ≤ m3 := by unfold m3 mu; positivity
    have bound : m0 * k * m3 * ((N : ℝ) - k + 3) ≤
        (lam * (1 + ε)) * ((1 + ε) * ((k : ℝ) - 2)) * m3 * ((1 + ε) * ((N : ℝ) - k + 1)) := by
      apply mul_le_mul _ hN3r (by linarith) (by positivity)
      apply mul_le_mul_of_nonneg_right _ hm3'
      exact mul_le_mul hm0 hk2r hkpos.le (by positivity)
    have hpos : 0 < ((k : ℝ) - 2) * q ^ 2 * ((N : ℝ) - k + 1) := by positivity
    have e4 : (lam * (1 + ε)) * ((1 + ε) * ((k : ℝ) - 2)) * m3 * ((1 + ε) * ((N : ℝ) - k + 1)) =
        (θ * m3) * (((k : ℝ) - 2) * q ^ 2 * ((N : ℝ) - k + 1)) := by
      rw [hθ, hr]; field_simp; try ring
    rw [e4, ← key'] at bound
    exact le_of_mul_le_mul_right bound hpos
  -- probability
  have hcov := pr_ge_of_cover (p := 1 - q) (by linarith) (by linarith)
    (fun ω : Omega N =>
        1 ≤ X k ω ∧ X (k + 1) ω = 0 ∧ X (k - 1) ω * X (k - 2) ω < X k ω * X (k - 3) ω)
    [fun ω => X k ω = 0, fun ω => 1 ≤ X (k + 1) ω,
      fun ω => ε * mu N (k - 1) (1 - (1 - q)) ≤ |(X (k - 1) ω : ℝ) - mu N (k - 1) (1 - (1 - q))|,
      fun ω => ε * mu N (k - 2) (1 - (1 - q)) ≤ |(X (k - 2) ω : ℝ) - mu N (k - 2) (1 - (1 - q))|,
      fun ω => ε * mu N (k - 3) (1 - (1 - q)) ≤ |(X (k - 3) ω : ℝ) - mu N (k - 3) (1 - (1 - q))|]
    (by
      intro ω hω
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        sub_sub_cancel] at hω
      obtain ⟨h0, h1, h2, h3, h4⟩ := hω
      refine ⟨Nat.one_le_iff_ne_zero.mpr h0, by omega, ?_⟩
      exact hurwitz_of_close hε0 hθ0 (hmnn _) (hmnn _) h2 h3 h4 hratio hεθ
        (Nat.one_le_iff_ne_zero.mpr h0) (hmnn _))
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    sub_sub_cancel] at hcov
  -- individual bounds
  have b0 := pr_X_zero_le_exp hq0.le hq1.le k (n := N)
  have b1 := pr_X_pos (p := 1 - q) (by linarith) (by linarith) (k + 1) (n := N)
  rw [sub_sub_cancel] at b1
  have hD3 : ∀ h, k - 3 ≤ h → h ≤ k →
      D (1 - q) N h ≤ k * (mk ρ lam k h ^ 2 * Ak ρ lam k ^ 2 + mk ρ lam k h * Bk ρ lam k) := hDh
  have hB0 : 0 ≤ Bk ρ lam k := by have := cHi_pos (lam := lam); unfold Bk; positivity
  have hdev : ∀ j, 1 ≤ j → j ≤ 3 → M ≤ mk ρ lam k (k - j) →
      pr (1 - q) (fun ω : Omega N => ε * mu N (k - j) q ≤ |(X (k - j) ω : ℝ) - mu N (k - j) q|)
        ≤ δ / 6 := by
    intro j hj1 hj3 hMj
    have hmj : 0 < mu N (k - j) q := lt_of_lt_of_le hM0 hMj
    have h := pr_X_dev (p := 1 - q) (by linarith) (by linarith) (k - j) hε0
      (by rw [sub_sub_cancel]; exact hmj) (n := N)
    rw [sub_sub_cancel] at h
    refine le_trans h ?_
    have hc := cheb_term hM0 hMj hε0 (hD3 (k - j) (by omega) (by omega)) hkA hkB hkpos.le hB0
    unfold mk at hc
    refine le_trans hc ?_
    have h1 : 1 / M = ε ^ 2 * δ / 18 := by rw [hM]; field_simp
    have h2 : δ' ≤ ε ^ 2 * δ / 18 := le_trans (min_le_right _ _) (min_le_right _ _)
    have h3 : δ' / M ≤ ε ^ 2 * δ / 18 := by
      have : δ' ≤ 1 := min_le_left _ _
      calc δ' / M ≤ 1 / M := div_le_div_of_nonneg_right this hM0.le
        _ = ε ^ 2 * δ / 18 := h1
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hd1 := hdev 1 le_rfl (by norm_num) hM1
  have hd2 := hdev 2 (by norm_num) (by norm_num) (le_trans hM1 hm12)
  have hd3 := hdev 3 (by norm_num) le_rfl (le_trans (le_trans hM1 hm12) hm23)
  have hexp : Real.exp (-mu N k q) ≤ Real.exp (-lam) := by
    apply Real.exp_le_exp.mpr
    have := hmk.1; unfold mk at this; linarith
  have hDk : D (1 - q) N k ≤ δ / 4 := by
    have h := hD3 k (by omega) le_rfl
    have hm0 : mk ρ lam k k ≤ 2 * lam := by
      have h1 := hmk.2
      have h2 : lam * ε ≤ lam := mul_le_of_le_one_right hlam.le hε1
      linarith
    have hm0' := hmnn k
    have hA2 : 0 ≤ Ak ρ lam k ^ 2 := sq_nonneg _
    have h' : D (1 - q) N k ≤ (2 * lam) ^ 2 * (k * Ak ρ lam k ^ 2) + 2 * lam * (k * Bk ρ lam k) := by
      refine le_trans h ?_
      have : mk ρ lam k k ^ 2 ≤ (2 * lam) ^ 2 := pow_le_pow_left₀ hm0' hm0 2
      calc (k : ℝ) * (mk ρ lam k k ^ 2 * Ak ρ lam k ^ 2 + mk ρ lam k k * Bk ρ lam k)
          = mk ρ lam k k ^ 2 * (k * Ak ρ lam k ^ 2) + mk ρ lam k k * (k * Bk ρ lam k) := by ring
        _ ≤ (2 * lam) ^ 2 * (k * Ak ρ lam k ^ 2) + 2 * lam * (k * Bk ρ lam k) :=
          add_le_add (mul_le_mul_of_nonneg_right this (mul_nonneg hkpos.le hA2))
            (mul_le_mul_of_nonneg_right hm0 (mul_nonneg hkpos.le hB0))
    have hδ1 : δ' ≤ δ / (4 * (4 * lam ^ 2 + 2 * lam)) :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    have : (2 * lam) ^ 2 * (k * Ak ρ lam k ^ 2) + 2 * lam * (k * Bk ρ lam k) ≤
        (4 * lam ^ 2 + 2 * lam) * δ' := by
      calc (2 * lam) ^ 2 * (k * Ak ρ lam k ^ 2) + 2 * lam * (k * Bk ρ lam k)
          ≤ (2 * lam) ^ 2 * δ' + 2 * lam * δ' :=
            add_le_add (mul_le_mul_of_nonneg_left hkA (by positivity))
              (mul_le_mul_of_nonneg_left hkB (by positivity))
        _ = (4 * lam ^ 2 + 2 * lam) * δ' := by ring
    have h4 : (4 * lam ^ 2 + 2 * lam) * δ' ≤ δ / 4 := by
      calc (4 * lam ^ 2 + 2 * lam) * δ' ≤ (4 * lam ^ 2 + 2 * lam) *
            (δ / (4 * (4 * lam ^ 2 + 2 * lam))) :=
            mul_le_mul_of_nonneg_left hδ1 (by positivity)
        _ = δ / 4 := by field_simp
    linarith
  have hsucc' : mu N (k + 1) q ≤ δ / 4 := hsucc
  linarith

/-- **Log-concavity event along the tuned orders.** -/
theorem ev_pr_lc (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hlam : 0 < lam) (hlamq : lam < ρ ^ 4)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, 1 - Real.exp (-lam) - δ ≤
      pr (1 - ρ ^ 4) (fun ω : Omega (nk (ρ ^ 4) lam k) =>
        1 ≤ X k ω ∧ X (k - 1) ω ^ 2 < X (k - 2) ω * X k ω) := by
  set q := ρ ^ 4 with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by rw [hq]; exact pow_lt_one₀ hρ0.le hρ1 (by norm_num)
  set r := lam / q with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one (by positivity)]; exact hlamq
  obtain ⟨hε0, hε1, hεr⟩ := eps_choice hr0 hr1
  set ε := (1 - r) / 32 with hε
  set θ := r * (1 + ε) ^ 3 with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hεθ : (1 + ε) ^ 2 * θ ≤ 1 - ε := by
    have : (1 + ε) ^ 2 * θ = r * (1 + ε) ^ 5 := by rw [hθ]; ring
    rw [this]; exact hεr
  set δ' := min 1 (ε ^ 2 * δ / 12) with hδ'
  have hδ'0 : 0 < δ' := by positivity
  set M := 12 / (ε ^ 2 * δ) with hM
  have hM0 : 0 < M := by positivity
  filter_upwards [ev_basic hρ0 hρ1 hlam, ev_ratios hρ0 hρ1 hlam hε0, ev_mu_k hρ0 hρ1 hlam hε0,
    ev_mu_chain hρ0 hρ1 hlam hM0, ev_D hρ0 hρ1 hlam hδ'0,
    ev_D hρ0 hρ1 hlam (show 0 < δ / (2 * (4 * lam ^ 2 + 2 * lam)) by positivity)]
    with k hb hrat hmk hchain hD hD'
  obtain ⟨hk12, hlt, -, -, h2k⟩ := hb
  obtain ⟨-, -, hk1r, -, hN2r⟩ := hrat
  obtain ⟨hDh, hkA, hkB⟩ := hD
  obtain ⟨-, hkA', hkB'⟩ := hD'
  obtain ⟨hM1, hm12, -⟩ := hchain
  set N := nk (ρ ^ 4) lam k with hN
  have hk1 : 1 ≤ k := by omega
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hmnn : ∀ h, 0 ≤ mk ρ lam k h := fun h => mk_nonneg ρ lam hρ0 k h
  have hm1pos : 0 < mk ρ lam k (k - 1) := lt_of_lt_of_le hM0 hM1
  have hm2pos : 0 < mk ρ lam k (k - 2) := lt_of_lt_of_le hm1pos hm12
  have hratio : mk ρ lam k (k - 1) ^ 2 ≤ θ * mk ρ lam k (k - 2) := by
    have r1 := mu_ratio N k q hk1 hlt.le
    have r2 := mu_ratio N (k - 1) q (by omega) (by omega)
    have e2 : k - 1 - 1 = k - 2 := by omega
    rw [e2] at r2
    have hc1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1]; simp
    rw [hc1] at r2
    have hqq : q ^ (k - 1) = q * q ^ (k - 2) := by rw [← pow_succ']; congr 1; omega
    unfold mk
    rw [← hq]
    set m0 := mu N k q
    set m1 := mu N (k - 1) q
    set m2 := mu N (k - 2) q
    have hk1pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (12 : ℝ) ≤ k := by exact_mod_cast hk12
      linarith
    have hNk1 : (0 : ℝ) < (N : ℝ) - k + 1 := by
      have : (k : ℝ) < N := by exact_mod_cast hlt
      linarith
    have hq2 : 0 < q ^ (k - 2) := pow_pos hq0 _
    have key : m1 * m1 * ((k : ℝ) - 1) * q * ((N : ℝ) - k + 1) * q ^ (k - 2) =
        m0 * k * m2 * ((N : ℝ) - k + 2) * q ^ (k - 2) := by
      have e1 : m1 * q ^ (k - 1) * ((N : ℝ) - k + 1) = m0 * k := r1
      have e2 : m2 * q ^ (k - 2) * ((N : ℝ) - ((k : ℝ) - 1) + 1) = m1 * ((k : ℝ) - 1) := r2
      rw [hqq] at e1
      have e2' : m1 * ((k : ℝ) - 1) = m2 * q ^ (k - 2) * ((N : ℝ) - k + 2) := by
        rw [← e2]; ring
      calc m1 * m1 * ((k : ℝ) - 1) * q * ((N : ℝ) - k + 1) * q ^ (k - 2)
          = (m1 * (q * q ^ (k - 2)) * ((N : ℝ) - k + 1)) * (m1 * ((k : ℝ) - 1)) := by ring
        _ = (m0 * k) * (m2 * q ^ (k - 2) * ((N : ℝ) - k + 2)) := by rw [e1, e2']
        _ = m0 * k * m2 * ((N : ℝ) - k + 2) * q ^ (k - 2) := by ring
    have key' : m1 ^ 2 * (((k : ℝ) - 1) * q * ((N : ℝ) - k + 1)) =
        m0 * k * m2 * ((N : ℝ) - k + 2) := by
      have := mul_right_cancel₀ hq2.ne' key
      linarith
    have hm0 : m0 ≤ lam * (1 + ε) := by have := hmk.2; unfold mk at this; exact this
    have hm2' : 0 ≤ m2 := by unfold m2 mu; positivity
    have bound : m0 * k * m2 * ((N : ℝ) - k + 2) ≤
        (lam * (1 + ε)) * ((1 + ε) * ((k : ℝ) - 1)) * m2 * ((1 + ε) * ((N : ℝ) - k + 1)) := by
      apply mul_le_mul _ hN2r (by linarith) (by positivity)
      apply mul_le_mul_of_nonneg_right _ hm2'
      exact mul_le_mul hm0 hk1r hkpos.le (by positivity)
    have hpos : 0 < ((k : ℝ) - 1) * q * ((N : ℝ) - k + 1) := by positivity
    have e4 : (lam * (1 + ε)) * ((1 + ε) * ((k : ℝ) - 1)) * m2 * ((1 + ε) * ((N : ℝ) - k + 1)) =
        (θ * m2) * (((k : ℝ) - 1) * q * ((N : ℝ) - k + 1)) := by
      rw [hθ, hr]; field_simp; try ring
    rw [e4, ← key'] at bound
    exact le_of_mul_le_mul_right bound hpos
  have hcov := pr_ge_of_cover (p := 1 - q) (by linarith) (by linarith)
    (fun ω : Omega N => 1 ≤ X k ω ∧ X (k - 1) ω ^ 2 < X (k - 2) ω * X k ω)
    [fun ω => X k ω = 0,
      fun ω => ε * mu N (k - 1) (1 - (1 - q)) ≤ |(X (k - 1) ω : ℝ) - mu N (k - 1) (1 - (1 - q))|,
      fun ω => ε * mu N (k - 2) (1 - (1 - q)) ≤ |(X (k - 2) ω : ℝ) - mu N (k - 2) (1 - (1 - q))|]
    (by
      intro ω hω
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        sub_sub_cancel] at hω
      obtain ⟨h0, h2, h3⟩ := hω
      refine ⟨Nat.one_le_iff_ne_zero.mpr h0, ?_⟩
      exact lc_of_close hε0 hθ0 (hmnn _) (hmnn _) h2 h3 hratio hεθ
        (Nat.one_le_iff_ne_zero.mpr h0))
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    sub_sub_cancel] at hcov
  have b0 := pr_X_zero_le_exp hq0.le hq1.le k (n := N)
  have hB0 : 0 ≤ Bk ρ lam k := by have := cHi_pos (lam := lam); unfold Bk; positivity
  have hdev : ∀ j, 1 ≤ j → j ≤ 2 → M ≤ mk ρ lam k (k - j) →
      pr (1 - q) (fun ω : Omega N => ε * mu N (k - j) q ≤ |(X (k - j) ω : ℝ) - mu N (k - j) q|)
        ≤ δ / 4 := by
    intro j hj1 hj3 hMj
    have hmj : 0 < mu N (k - j) q := lt_of_lt_of_le hM0 hMj
    have h := pr_X_dev (p := 1 - q) (by linarith) (by linarith) (k - j) hε0
      (by rw [sub_sub_cancel]; exact hmj) (n := N)
    rw [sub_sub_cancel] at h
    refine le_trans h ?_
    have hc := cheb_term hM0 hMj hε0 (hDh (k - j) (by omega) (by omega)) hkA hkB hkpos.le hB0
    unfold mk at hc
    refine le_trans hc ?_
    have h1 : 1 / M = ε ^ 2 * δ / 12 := by rw [hM]; field_simp
    have h2 : δ' ≤ ε ^ 2 * δ / 12 := min_le_right _ _
    have h3 : δ' / M ≤ ε ^ 2 * δ / 12 := by
      have : δ' ≤ 1 := min_le_left _ _
      calc δ' / M ≤ 1 / M := div_le_div_of_nonneg_right this hM0.le
        _ = ε ^ 2 * δ / 12 := h1
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hd1 := hdev 1 le_rfl (by norm_num) hM1
  have hd2 := hdev 2 (by norm_num) le_rfl (le_trans hM1 hm12)
  have hexp : Real.exp (-mu N k q) ≤ Real.exp (-lam) := by
    apply Real.exp_le_exp.mpr
    have := hmk.1; unfold mk at this; linarith
  have hDk : D (1 - q) N k ≤ δ / 2 := by
    have h := hDh k (by omega) le_rfl
    have hm0 : mk ρ lam k k ≤ 2 * lam := by
      have h1 := hmk.2
      have h2 : lam * ε ≤ lam := mul_le_of_le_one_right hlam.le hε1
      linarith
    have hm0' := hmnn k
    have hA2 : 0 ≤ Ak ρ lam k ^ 2 := sq_nonneg _
    have h' : D (1 - q) N k ≤ (2 * lam) ^ 2 * (k * Ak ρ lam k ^ 2) + 2 * lam * (k * Bk ρ lam k) := by
      refine le_trans h ?_
      have : mk ρ lam k k ^ 2 ≤ (2 * lam) ^ 2 := pow_le_pow_left₀ hm0' hm0 2
      calc (k : ℝ) * (mk ρ lam k k ^ 2 * Ak ρ lam k ^ 2 + mk ρ lam k k * Bk ρ lam k)
          = mk ρ lam k k ^ 2 * (k * Ak ρ lam k ^ 2) + mk ρ lam k k * (k * Bk ρ lam k) := by ring
        _ ≤ (2 * lam) ^ 2 * (k * Ak ρ lam k ^ 2) + 2 * lam * (k * Bk ρ lam k) :=
          add_le_add (mul_le_mul_of_nonneg_right this (mul_nonneg hkpos.le hA2))
            (mul_le_mul_of_nonneg_right hm0 (mul_nonneg hkpos.le hB0))
    set c := δ / (2 * (4 * lam ^ 2 + 2 * lam))
    have : (2 * lam) ^ 2 * (k * Ak ρ lam k ^ 2) + 2 * lam * (k * Bk ρ lam k) ≤
        (4 * lam ^ 2 + 2 * lam) * c := by
      calc (2 * lam) ^ 2 * (k * Ak ρ lam k ^ 2) + 2 * lam * (k * Bk ρ lam k)
          ≤ (2 * lam) ^ 2 * c + 2 * lam * c :=
            add_le_add (mul_le_mul_of_nonneg_left hkA' (by positivity))
              (mul_le_mul_of_nonneg_left hkB' (by positivity))
        _ = (4 * lam ^ 2 + 2 * lam) * c := by ring
    have h4 : (4 * lam ^ 2 + 2 * lam) * c = δ / 2 := by
      simp only [c]; field_simp
    linarith
  linarith

end BrownCameronStability
