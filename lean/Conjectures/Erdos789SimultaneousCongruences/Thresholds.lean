import Conjectures.Erdos789SimultaneousCongruences.Assign
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Exponential

/-!
# Erdős 789: the square-root criterion from simultaneous primes (Section 2)

Inequality (1) of `results/erdos-789-simultaneous-congruences/PROOF.md`:
if `ρ < k` and all primes of `𝒫` lie in `(k, Ck]`, then for all nonnegative weights `w_p` and
`λ > 0`, `∑_b λ z_b e^{-λ z_b} ≤ 2 C k²` where `z_b = ∑_p w_p 2^{-v_p(b)}`.

The random thresholds of the written proof are replaced by an explicit finite weighting of
threshold vectors: thresholds at or above the largest valuation are lumped together, which
does not change any assignment. The expectation is then a finite sum, factorised with
`Finset.prod_univ_sum`.
-/

namespace Erdos789SimultaneousCongruences

open Finset Real

/-- Cumulative weights: `Gf s` is the probability that the (shifted) threshold is `< s`. -/
noncomputable def Gf (V : ℕ) (c : ℝ) (s : ℕ) : ℝ :=
  if s = 0 then 0 else if s ≤ V then Real.exp (-(c * (1 / 2 : ℝ) ^ (s - 1))) else 1

/-- Point weights of the shifted threshold `s = T + 1 ∈ {0, …, V+1}`. -/
noncomputable def mu (V : ℕ) (c : ℝ) (s : ℕ) : ℝ := Gf V c (s + 1) - Gf V c s

theorem Gf_le_succ (V : ℕ) {c : ℝ} (hc : 0 ≤ c) (s : ℕ) : Gf V c s ≤ Gf V c (s + 1) := by
  unfold Gf
  have hexp1 : ∀ m : ℕ, Real.exp (-(c * (1 / 2 : ℝ) ^ m)) ≤ 1 := fun m =>
    Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  rcases Nat.eq_zero_or_pos s with h0 | hs
  · subst h0; simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    split_ifs <;> positivity
  · have hs0 : s ≠ 0 := by omega
    simp only [hs0, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    split_ifs with h1 h2 h2
    · apply Real.exp_le_exp.2
      have : (1 / 2 : ℝ) ^ (s + 1 - 1) ≤ (1 / 2 : ℝ) ^ (s - 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      nlinarith
    · exact hexp1 _
    · omega
    · exact le_rfl

theorem mu_nonneg (V : ℕ) {c : ℝ} (hc : 0 ≤ c) (s : ℕ) : 0 ≤ mu V c s := by
  unfold mu; linarith [Gf_le_succ V hc s]

theorem sum_mu (V : ℕ) (c : ℝ) (n : ℕ) : ∑ s ∈ range n, mu V c s = Gf V c n := by
  induction n with
  | zero => simp [Gf]
  | succ n ih => rw [Finset.sum_range_succ, ih]; unfold mu; ring

theorem sum_mu_total (V : ℕ) (c : ℝ) : ∑ s ∈ range (V + 2), mu V c s = 1 := by
  rw [sum_mu]; unfold Gf; simp

theorem sum_mu_le (V : ℕ) (c : ℝ) {v : ℕ} (hv : v < V) :
    ∑ s ∈ range (V + 2), mu V c s * (if s ≤ v then 1 else 0) =
      Real.exp (-(c * (1 / 2 : ℝ) ^ v)) := by
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  have : (range (V + 2)).filter (fun s => s ≤ v) = range (v + 1) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this, sum_mu]
  unfold Gf
  have h1 : v + 1 ≤ V := by omega
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, h1]

theorem sum_mu_eq (V : ℕ) (c : ℝ) {v : ℕ} (hv : v < V) :
    ∑ s ∈ range (V + 2), mu V c s * (if s = v + 1 then 1 else 0) = mu V c (v + 1) := by
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  have h1 : v + 1 ∈ range (V + 2) := Finset.mem_range.2 (by omega)
  simp only [h1, ↓reduceIte]

theorem mu_succ_ge (V : ℕ) {c : ℝ} (hc : 0 ≤ c) {v : ℕ} (hv : v < V) :
    Real.exp (-(c * (1 / 2 : ℝ) ^ v)) * (c * (1 / 2 : ℝ) ^ v / 2) ≤ mu V c (v + 1) := by
  set h := c * (1 / 2 : ℝ) ^ v with hh
  have hh0 : 0 ≤ h := by positivity
  have hG1 : Gf V c (v + 1) = Real.exp (-h) := by
    unfold Gf
    have h1 : v + 1 ≤ V := by omega
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, h1]
    rw [hh]
  have hG2 : Real.exp (-(h / 2)) ≤ Gf V c (v + 1 + 1) := by
    unfold Gf
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    split_ifs
    · apply le_of_eq; congr 1
      rw [show v + 1 + 1 - 1 = v + 1 by omega, pow_succ, hh]; ring
    · exact Real.exp_le_one_iff.2 (by linarith)
  unfold mu
  rw [hG1]
  have key : Real.exp (-h) * (h / 2) ≤ Real.exp (-(h / 2)) - Real.exp (-h) := by
    have e : Real.exp (-(h / 2)) = Real.exp (-h) * Real.exp (h / 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [e]
    have := Real.add_one_le_exp (h / 2)
    have hp := Real.exp_pos (-h)
    nlinarith
  linarith

/-- `z_b = ∑_{p ∈ 𝒫} w_p 2^{-v_p(b)}`. -/
noncomputable def zval (PS : Finset ℕ) (w : ℕ → ℝ) (x : ℤ) : ℝ :=
  ∑ p ∈ PS, w p * (1 / 2 : ℝ) ^ vp p x

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- **Inequality (1), core form.** If `ρ < k`, all primes of `𝒫` exceed `k` and are at most
`X`, then `∑_b λ z_b e^{-λ z_b} ≤ 2 X (k-1)` for all nonnegative weights and `λ > 0`. -/
theorem threshold_sum_le (b : ι → ℤ) (hb0 : ∀ i, b i ≠ 0) {k : ℕ} (hk : CertFails b k)
    (PS : Finset ℕ) (hP : ∀ p ∈ PS, p.Prime ∧ k < p) (X : ℕ) (hX : ∀ p ∈ PS, p ≤ X)
    (w : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p) (lam : ℝ) (hlam : 0 < lam) :
    ∑ i, lam * zval PS w (b i) * Real.exp (-(lam * zval PS w (b i))) ≤
      2 * X * ((k : ℝ) - 1) := by
  classical
  have hk0 := certFails_pos hk
  set V := (univ ×ˢ PS).sup (fun x : ι × ℕ => vp x.2 (b x.1)) + 1 with hV
  have hvV : ∀ i, ∀ p ∈ PS, vp p (b i) < V := by
    intro i p hp
    have := Finset.le_sup (f := fun x : ι × ℕ => vp x.2 (b x.1))
      (Finset.mem_product.2 (show (i, p).1 ∈ univ ∧ (i, p).2 ∈ PS from ⟨Finset.mem_univ i, hp⟩))
    simp only at this; omega
  -- threshold vectors
  let Ω := Fintype.piFinset (fun _ : PS => range (V + 2))
  let μ : PS → ℕ → ℝ := fun a s => mu V (lam * w a) s
  have hμ0 : ∀ a s, 0 ≤ μ a s := fun a s => mu_nonneg V (by have := hw a; positivity) s
  let Tof : (PS → ℕ) → ℕ → ℤ := fun t p => if h : p ∈ PS then (t ⟨p, h⟩ : ℤ) - 1 else 0
  let Ncnt : (PS → ℕ) → ℝ := fun t =>
    ∑ p ∈ PS, ((univ.filter (fun i => Assigned b PS (Tof t) i p)).card : ℝ)
  have hprob : ∑ t ∈ Ω, ∏ a, μ a (t a) = 1 := by
    rw [← Finset.prod_univ_sum]
    exact Finset.prod_eq_one fun a _ => sum_mu_total V _
  have hupper : ∑ t ∈ Ω, (∏ a, μ a (t a)) * Ncnt t ≤ X * ((k : ℝ) - 1) := by
    have hN : ∀ t, Ncnt t ≤ X * ((k : ℝ) - 1) := by
      intro t
      have := sum_assigned_le b hb0 hk PS hP X hX (Tof t)
      have hR : ((∑ p ∈ PS, (univ.filter (fun i => Assigned b PS (Tof t) i p)).card : ℕ) : ℝ)
          ≤ ((X * (k - 1) : ℕ) : ℝ) := by exact_mod_cast this
      push_cast [Nat.cast_sub (show 1 ≤ k by omega)] at hR
      exact hR
    calc ∑ t ∈ Ω, (∏ a, μ a (t a)) * Ncnt t ≤ ∑ t ∈ Ω, (∏ a, μ a (t a)) * (X * ((k : ℝ) - 1)) :=
          Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hN t)
            (Finset.prod_nonneg fun a _ => hμ0 a _)
      _ = X * ((k : ℝ) - 1) := by rw [← Finset.sum_mul, hprob, one_mul]
  -- lower bound for each label and prime
  have hlower : ∀ i, ∀ p ∈ PS,
      lam * w p * (1 / 2 : ℝ) ^ vp p (b i) / 2 * Real.exp (-(lam * zval PS w (b i))) ≤
        ∑ t ∈ Ω, (∏ a, μ a (t a)) * (if Assigned b PS (Tof t) i p then 1 else 0) := by
    intro i p hp
    obtain ⟨a0, ha0⟩ : ∃ a0 : PS, a0.1 = p := ⟨⟨p, hp⟩, rfl⟩
    have hTof : ∀ t : PS → ℕ, ∀ a : PS, Tof t a.1 = (t a : ℤ) - 1 := by
      intro t a; simp only [Tof, a.2, ↓reduceDIte]
    let v : PS → ℕ := fun a => vp a.1 (b i)
    let cond : PS → ℕ → Prop := fun a s => (a = a0 ∧ s = v a + 1) ∨ (a ≠ a0 ∧ s ≤ v a)
    have hind : ∀ t : PS → ℕ, (if Assigned b PS (Tof t) i p then (1 : ℝ) else 0) =
        ∏ a, (if cond a (t a) then (1 : ℝ) else 0) := by
      intro t
      rw [Fintype.prod_boole]
      congr 1
      apply propext
      constructor
      · rintro ⟨_, h1, h2⟩ a
        by_cases ha : a = a0
        · left; refine ⟨ha, ?_⟩
          subst ha
          rw [← ha0, hTof] at h1
          simp only [v]; omega
        · right; refine ⟨ha, ?_⟩
          have hap : a.1 ≠ p := fun h => ha (Subtype.ext (h.trans ha0.symm))
          have := h2 a.1 a.2 hap
          rw [hTof] at this
          simp only [v]; omega
      · intro h
        refine ⟨hp, ?_, ?_⟩
        · rcases h a0 with ⟨_, h1⟩ | ⟨h1, _⟩
          · rw [← ha0, hTof]; simp only [v] at h1; omega
          · exact absurd rfl h1
        · intro q hq hqp
          have hne : (⟨q, hq⟩ : PS) ≠ a0 := fun h => hqp (by rw [← ha0, ← h])
          rcases h ⟨q, hq⟩ with ⟨h1, _⟩ | ⟨_, h1⟩
          · exact absurd h1 hne
          · have := hTof t ⟨q, hq⟩
            simp only at this
            rw [this]; simp only [v] at h1; omega
    have hfac : ∑ t ∈ Ω, (∏ a, μ a (t a)) * (if Assigned b PS (Tof t) i p then 1 else 0) =
        ∏ a, ∑ s ∈ range (V + 2), μ a s * (if cond a s then 1 else 0) := by
      rw [Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hind, ← Finset.prod_mul_distrib]
    rw [hfac, ← Finset.mul_prod_erase univ _ (Finset.mem_univ a0)]
    have hva0 : v a0 < V := by simp only [v]; rw [ha0]; exact hvV i p hp
    have hF0 : ∑ s ∈ range (V + 2), μ a0 s * (if cond a0 s then 1 else 0) = μ a0 (v a0 + 1) := by
      have : ∀ s, cond a0 s ↔ s = v a0 + 1 := by
        intro s; simp [cond]
      simp only [this]
      exact sum_mu_eq V _ hva0
    have hFa : ∀ a ∈ univ.erase a0, ∑ s ∈ range (V + 2), μ a s * (if cond a s then 1 else 0) =
        Real.exp (-(lam * w a * (1 / 2 : ℝ) ^ v a)) := by
      intro a ha
      have hne : a ≠ a0 := Finset.ne_of_mem_erase ha
      have : ∀ s, cond a s ↔ s ≤ v a := by
        intro s; simp [cond, hne]
      simp only [this]
      exact sum_mu_le V _ (hvV i a.1 a.2)
    rw [hF0, Finset.prod_congr rfl hFa]
    have hsplitz : zval PS w (b i) = w p * (1 / 2 : ℝ) ^ v a0 +
        ∑ a ∈ univ.erase a0, w a * (1 / 2 : ℝ) ^ v a := by
      unfold zval
      rw [← Finset.sum_coe_sort PS, ← Finset.add_sum_erase univ _ (Finset.mem_univ a0)]
      simp only [v, ha0]
    have hz : Real.exp (-(lam * zval PS w (b i))) = Real.exp (-(lam * w p * (1 / 2 : ℝ) ^ v a0)) *
        ∏ a ∈ univ.erase a0, Real.exp (-(lam * w a * (1 / 2 : ℝ) ^ v a)) := by
      rw [← Real.exp_sum, ← Real.exp_add, hsplitz, mul_add, neg_add, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      simp only [mul_assoc]
    rw [hz]
    have hmu := mu_succ_ge V (c := lam * w p) (by have := hw p; positivity) hva0
    have hprod0 : 0 ≤ ∏ a ∈ univ.erase a0, Real.exp (-(lam * w a * (1 / 2 : ℝ) ^ v a)) :=
      Finset.prod_nonneg fun a _ => (Real.exp_pos _).le
    have e : lam * w p * (1 / 2 : ℝ) ^ vp p (b i) / 2 *
        (Real.exp (-(lam * w p * (1 / 2 : ℝ) ^ v a0)) *
          ∏ a ∈ univ.erase a0, Real.exp (-(lam * w a * (1 / 2 : ℝ) ^ v a))) =
        (Real.exp (-(lam * w p * (1 / 2 : ℝ) ^ v a0)) * (lam * w p * (1 / 2 : ℝ) ^ v a0 / 2)) *
          ∏ a ∈ univ.erase a0, Real.exp (-(lam * w a * (1 / 2 : ℝ) ^ v a)) := by
      simp only [v, ha0]; ring
    rw [e]
    have hmu' : Real.exp (-(lam * w p * (1 / 2 : ℝ) ^ v a0)) * (lam * w p * (1 / 2 : ℝ) ^ v a0 / 2)
        ≤ μ a0 (v a0 + 1) := by simp only [μ, ha0]; exact hmu
    exact mul_le_mul_of_nonneg_right hmu' hprod0
  -- assemble
  have hswap : ∑ t ∈ Ω, (∏ a, μ a (t a)) * Ncnt t =
      ∑ i, ∑ p ∈ PS, ∑ t ∈ Ω, (∏ a, μ a (t a)) * (if Assigned b PS (Tof t) i p then 1 else 0) := by
    have : ∀ t, Ncnt t = ∑ i, ∑ p ∈ PS, (if Assigned b PS (Tof t) i p then (1 : ℝ) else 0) := by
      intro t
      simp only [Ncnt]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.natCast_card_filter]
    simp only [this, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  have hmain : ∑ i, lam * zval PS w (b i) / 2 * Real.exp (-(lam * zval PS w (b i))) ≤
      X * ((k : ℝ) - 1) := by
    refine le_trans ?_ (hswap ▸ hupper)
    refine Finset.sum_le_sum fun i _ => ?_
    have e : lam * zval PS w (b i) / 2 * Real.exp (-(lam * zval PS w (b i))) =
        ∑ p ∈ PS, lam * w p * (1 / 2 : ℝ) ^ vp p (b i) / 2 *
          Real.exp (-(lam * zval PS w (b i))) := by
      rw [← Finset.sum_mul, ← Finset.sum_div]
      congr 2
      unfold zval; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [e]
    exact Finset.sum_le_sum fun p hp => hlower i p hp
  have : ∑ i, lam * zval PS w (b i) * Real.exp (-(lam * zval PS w (b i))) =
      2 * ∑ i, lam * zval PS w (b i) / 2 * Real.exp (-(lam * zval PS w (b i))) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]; linarith

/-- **Inequality (1) of Section 2.** Let `𝒫` be a nonempty finite set of primes in `(k, Ck]`,
let `w_p ≥ 0` and `λ > 0`. If `ρ < k` then `∑_b λ z_b e^{-λ z_b} ≤ 2 C k²`. -/
theorem threshold_inequality (b : ι → ℤ) (hb0 : ∀ i, b i ≠ 0) {k : ℕ} (hk : CertFails b k)
    (C : ℝ) (PS : Finset ℕ) (hPne : PS.Nonempty)
    (hP : ∀ p ∈ PS, p.Prime ∧ k < p ∧ (p : ℝ) ≤ C * k)
    (w : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p) (lam : ℝ) (hlam : 0 < lam) :
    ∑ i, lam * zval PS w (b i) * Real.exp (-(lam * zval PS w (b i))) ≤ 2 * C * (k : ℝ) ^ 2 := by
  have hk0 := certFails_pos hk
  obtain ⟨p0, hp0⟩ := hPne
  have hCk : 0 ≤ C * k := le_trans (Nat.cast_nonneg _) (hP p0 hp0).2.2
  have hX : ∀ p ∈ PS, p ≤ ⌊C * k⌋₊ := fun p hp => Nat.le_floor (hP p hp).2.2
  have h := threshold_sum_le b hb0 hk PS (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩) _ hX w hw lam hlam
  have hfl : (⌊C * k⌋₊ : ℝ) ≤ C * k := Nat.floor_le hCk
  have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
    linarith
  calc _ ≤ 2 * (⌊C * k⌋₊ : ℝ) * ((k : ℝ) - 1) := h
    _ ≤ 2 * (C * k) * ((k : ℝ) - 1) := by gcongr
    _ ≤ 2 * (C * k) * k := by gcongr; linarith
    _ = 2 * C * (k : ℝ) ^ 2 := by ring

theorem two_exp_neg_two_le {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 2) :
    2 * Real.exp (-2) ≤ x * Real.exp (-x) := by
  set u := 2 - x with hu
  have hu0 : 0 ≤ u := by linarith
  have hu1 : u ≤ 1 := by linarith
  have hq := Real.quadratic_le_exp_of_nonneg hu0
  have he : Real.exp (-x) = Real.exp (-2) * Real.exp u := by
    rw [← Real.exp_add]; congr 1; linarith
  rw [he]
  have hpos := Real.exp_pos (-2)
  have key : 2 ≤ x * Real.exp u := by
    have : 2 ≤ x * (1 + u + u ^ 2 / 2) := by
      have hx : x = 2 - u := by linarith
      rw [hx]; nlinarith [mul_nonneg hu0 (sub_nonneg.2 hu1)]
    nlinarith
  nlinarith

/-- **Comparable values give square-root extraction** (Section 2). If `ρ < k` and
`z_b ∈ [L, 2L]` for every position in `M`, with `L > 0`, then `|M| ≤ e² C k²`. -/
theorem card_comparable_le (b : ι → ℤ) (hb0 : ∀ i, b i ≠ 0) {k : ℕ} (hk : CertFails b k)
    (C : ℝ) (PS : Finset ℕ) (hPne : PS.Nonempty)
    (hP : ∀ p ∈ PS, p.Prime ∧ k < p ∧ (p : ℝ) ≤ C * k)
    (w : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p) (L : ℝ) (hL : 0 < L) (M : Finset ι)
    (hM : ∀ i ∈ M, L ≤ zval PS w (b i) ∧ zval PS w (b i) ≤ 2 * L) :
    (M.card : ℝ) ≤ Real.exp 2 * C * (k : ℝ) ^ 2 := by
  have h := threshold_inequality b hb0 hk C PS hPne hP w hw (1 / L) (by positivity)
  have hz0 : ∀ i, 0 ≤ zval PS w (b i) := fun i =>
    Finset.sum_nonneg fun p _ => mul_nonneg (hw p) (by positivity)
  have hterm : ∀ i, 0 ≤ 1 / L * zval PS w (b i) * Real.exp (-(1 / L * zval PS w (b i))) :=
    fun i => by have := hz0 i; positivity
  have hsub : ∑ i ∈ M, 1 / L * zval PS w (b i) * Real.exp (-(1 / L * zval PS w (b i))) ≤
      ∑ i, 1 / L * zval PS w (b i) * Real.exp (-(1 / L * zval PS w (b i))) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hterm i)
  have hlow : ∑ _i ∈ M, 2 * Real.exp (-2) ≤
      ∑ i ∈ M, 1 / L * zval PS w (b i) * Real.exp (-(1 / L * zval PS w (b i))) := by
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨h1, h2⟩ := hM i hi
    apply two_exp_neg_two_le
    · rw [one_div_mul_eq_div, le_div_iff₀ hL]; linarith
    · rw [one_div_mul_eq_div, div_le_iff₀ hL]; linarith
  rw [Finset.sum_const, nsmul_eq_mul] at hlow
  have h3 : (M.card : ℝ) * (2 * Real.exp (-2)) ≤ 2 * C * (k : ℝ) ^ 2 := by linarith
  have h4 : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; simp
  have h5 := Real.exp_pos 2
  nlinarith

end Erdos789SimultaneousCongruences
