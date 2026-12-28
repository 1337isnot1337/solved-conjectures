import Conjectures.HarmonicOvershoots.Rank

/-!
# Integral vectors on which the given forms are small
-/

namespace HarmonicOvershoots

open Module Polynomial Filter Topology

variable {K n : ℕ} {Φ : Type}

lemma abs_forms_jetVec_le (β : Φ → Fin K → Fin n → ℤ) (φ : Φ) {M B : ℝ}
    (hM : ∑ k, ∑ a, |(β φ k a : ℝ)| ≤ M) (p : Fin K → ℕ → Fin n → ℤ) (hB0 : 0 ≤ B)
    (hB : ∀ k ℓ a, |(p k ℓ a : ℝ)| ≤ B) (j : ℕ) :
    |((forms β φ (jetVec p j) : ℚ) : ℝ)| ≤ M * ((K + 1 : ℝ) ^ j * B) := by
  rw [forms, pair_apply]
  push_cast
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hM (by positivity))
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h1 := abs_jet_le ((k : ℕ) : ℤ) (fun ℓ => p k ℓ a) j fun ℓ => hB k ℓ a
  simp only [jetVec, Rat.cast_intCast]
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ hB0)
  have : ((k : ℕ) : ℝ) ≤ K := by exact_mod_cast k.2.le
  rw [Int.cast_natCast, Nat.abs_cast]
  gcongr

/-- The value at one of a form in the derivatives, by its Taylor expansion at zero. -/
lemma hasSum_forms (β : Φ → Fin K → Fin n → ℤ) (φ : Φ) (p : Fin K → ℕ → Fin n → ℤ) (N : ℕ)
    (hsupp : ∀ k ℓ, N < ℓ → p k ℓ = 0) (j : ℕ) :
    HasSum (fun l : ℕ => ((forms β φ (jetVec p (l + j)) : ℚ) : ℝ) / l.factorial)
      (∑ k, ∑ a, (β φ k a : ℝ) * (Real.exp (-((k : ℕ) : ℝ)) * (oneVec p N j k a : ℚ))) := by
  have h1 : ∀ k a, HasSum (fun l : ℕ => (β φ k a : ℝ) * ((jetVec p (l + j) k a : ℚ) / l.factorial))
      ((β φ k a : ℝ) * (Real.exp (-((k : ℕ) : ℝ)) * (oneVec p N j k a : ℚ))) := by
    intro k a
    have h2 := hasSum_tw (((k : ℕ) : ℤ) : ℚ)
      ((tw (((k : ℕ) : ℤ) : ℚ))^[j] (epoly N fun ℓ => (p k ℓ a : ℚ)))
    simp only [← Function.iterate_add_apply] at h2
    have h3 : ∀ l, ((tw (((k : ℕ) : ℤ) : ℚ))^[l + j] (epoly N fun ℓ => (p k ℓ a : ℚ))).eval 0 =
        jetVec p (l + j) k a := fun l =>
      eval_zero_tw _ N (fun ℓ => p k ℓ a) (fun i hi => by simp [hsupp k i hi]) _
    simp only [h3] at h2
    simpa [oneVec] using h2.mul_left (β φ k a : ℝ)
  have h2 := hasSum_sum fun k (_ : k ∈ Finset.univ) =>
    hasSum_sum fun a (_ : a ∈ Finset.univ) => h1 k a
  have h3 : ∀ l : ℕ, ((forms β φ (jetVec p (l + j)) : ℚ) : ℝ) / l.factorial =
      ∑ k, ∑ a, (β φ k a : ℝ) * ((jetVec p (l + j) k a : ℚ) / l.factorial) := by
    intro l
    rw [forms, pair_apply]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => mul_div_assoc _ _ _
  simp only [h3]
  exact h2

/-- The main construction. There is a fixed nonzero rational space `S`, and for all large `N` there
are integral vectors `A j` that detect `S`, for which all the given forms are small. -/
theorem core [Fintype Φ] {β : Φ → Fin K → Fin n → ℤ} (hb : Separates (forms β)) {s τ : Φ → ℝ}
    (hs : ∀ φ, 0 < s φ) (hτ0 : ∀ φ, 0 ≤ τ φ) (hτ : ∀ φ, τ φ < s φ) (hsum : ∑ φ, s φ < K * n) :
    ∃ S : Submodule ℚ (Fin n → ℚ), S ≠ ⊥ ∧ ∃ μ : Φ → ℝ, (∀ φ, τ φ < μ φ) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ (J : ℕ) (A : ℕ → Fin n → ℤ)
        (Y : ℕ → Fin K → Fin n → ℝ),
        (∀ x : Fin n → ℚ, (∀ j < J, ∑ a, x a * A j a = 0) → ∀ y ∈ S, ∑ a, x a * y a = 0) ∧
        (∀ j a, (A j a : ℝ) = N.factorial * ∑ k : Fin K, Real.exp (k : ℕ) * Y j k a) ∧
        ∀ j < J, ∀ φ, |∑ k, ∑ a, (β φ k a : ℝ) * Y j k a| ≤
          Real.exp (C * N) / (⌈μ φ * N⌉₊.factorial : ℝ) := by
  classical
  obtain ⟨W, σ, hW, hσ, hlt, hgap, hμ⟩ := exists_selection hb hs hτ hsum
  obtain ⟨C₀, hC₀, N₁, hN₁⟩ := exists_small_jets hb hs hW hσ hlt
  obtain ⟨N₂, hN₂⟩ := no_annihilator hb hgap
  set lam : ℝ := dimG W - σ * wt (forms β) s W with hlam
  have hlam0 : 0 < lam := by linarith
  obtain ⟨M, hM0, hM⟩ := exists_bound fun φ => ∑ k, ∑ a, |(β φ k a : ℝ)|
  let μ : Φ → ℝ := fun φ => (τ φ + (σ * s φ - lam)) / 2
  have hμ1 : ∀ φ, τ φ < μ φ := fun φ => by have := hμ φ; simp only [μ]; linarith
  have hμ2 : ∀ φ, 0 < σ * s φ - lam - μ φ := fun φ => by
    have := hμ φ; simp only [μ]; linarith
  have hμ0 : ∀ φ, 0 < μ φ := fun φ => (hτ0 φ).trans_lt (hμ1 φ)
  set c : ℕ := (K * n + 1) ^ 2 with hc
  have ev : ∀ᶠ N : ℕ in atTop, ∀ φ, (c : ℝ) + 2 ≤ (σ * s φ - lam - μ φ) * N := by
    rw [eventually_all]
    intro φ
    exact (tendsto_natCast_atTop_atTop.const_mul_atTop (hμ2 φ)).eventually_ge_atTop _
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.1 ev
  set s₁ : ℝ := ∑ φ, s φ with hs₁
  have hs₁' : ∀ φ, s φ ≤ s₁ := fun φ =>
    Finset.single_le_sum (fun φ _ => (hs φ).le) (Finset.mem_univ φ)
  have hs₁0 : 0 ≤ s₁ := Finset.sum_nonneg fun φ _ => (hs φ).le
  refine ⟨⨆ k, W k, ?_, μ, hμ1, M + C₀ + K * (σ * s₁) + (K + 1), by positivity,
    max (max 1 N₁) (max N₂ N₃), fun N hN => ?_⟩
  · obtain ⟨k, hk⟩ := Function.ne_iff.1 hW
    exact fun h => hk (iSup_eq_bot.1 h k)
  have hNa : 1 ≤ N := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hNa
  obtain ⟨p, hsupp, hp0, hmem, hbd, hjet⟩ := hN₁ N (by omega)
  have hann := hN₂ N (by omega) p hsupp hp0 hmem hjet
  have hint : ∀ j (k : Fin K) a, ∃ z : ℤ, (N.factorial : ℚ) * oneVec p N j k a = z := fun j k a =>
    exists_int_eval_one _ N (fun ℓ => p k ℓ a) j
  choose z hz using hint
  refine ⟨⌊lam * N⌋₊ + c, fun j a => ∑ k, z j k a,
    fun j k a => Real.exp (-((k : ℕ) : ℝ)) * (oneVec p N j k a : ℚ), ?_, ?_, ?_⟩
  · intro x hx y hy
    have h1 : ∀ y : ∀ k, W k, pair (fun _ => x) (incl W y) = 0 := by
      by_contra hcon
      push Not at hcon
      refine hann (fun _ => x) hcon fun j hj => ?_
      have h2 := hx j hj
      have h3 : (N.factorial : ℚ) * pair (fun _ => x) (oneVec p N j) = 0 := by
        rw [← h2, pair_apply, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        push_cast
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← hz]; ring
      exact (mul_eq_zero.1 h3).resolve_left (by exact_mod_cast N.factorial_ne_zero)
    let F : (Fin n → ℚ) →ₗ[ℚ] ℚ := ∑ a, x a • LinearMap.proj a
    have hF : ∀ y, F y = ∑ a, x a * y a := fun y => by simp [F]
    have h2 : (⨆ k, W k) ≤ LinearMap.ker F := by
      refine iSup_le fun k v hv => ?_
      have h3 := h1 (Pi.single k ⟨v, hv⟩)
      rw [pair_apply, Finset.sum_eq_single k] at h3
      · rw [LinearMap.mem_ker, hF]
        simpa using h3
      · intro k' _ hk'
        simp [Pi.single_eq_of_ne hk']
      · simp
    rw [← hF]
    exact h2 hy
  · intro j a
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : ((N.factorial : ℝ)) * (oneVec p N j k a : ℚ) = z j k a := by
      exact_mod_cast hz j k a
    rw [← h1, ← mul_assoc (Real.exp _), ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  · intro j hj φ
    set T := ⌈μ φ * N⌉₊ with hT
    set h := ⌊σ * s φ * N⌋₊ with hh
    have hsφ := hs φ
    have hTh : T + j ≤ h := by
      have h1 : (T : ℝ) < μ φ * N + 1 := Nat.ceil_lt_add_one (by have := hμ0 φ; positivity)
      have h2 := hN₃ N (by omega) φ
      have h3 := Nat.lt_floor_add_one (σ * s φ * N)
      have h4 : (⌊lam * N⌋₊ : ℝ) ≤ lam * N := Nat.floor_le (by positivity)
      have h5 : (j : ℝ) < ⌊lam * N⌋₊ + c := by exact_mod_cast hj
      have : (T : ℝ) + j < h + 1 := by nlinarith
      have : T + j < h + 1 := by exact_mod_cast this
      omega
    have h1 := abs_le_of_hasSum_tail (c := M * ((K + 1 : ℝ) ^ j * Real.exp (C₀ * N)))
      (x := (K + 1 : ℝ)) T (hasSum_forms β φ p N hsupp j)
      (fun l hl => by rw [hjet φ (l + j) (by omega)]; simp) (by positivity) (by positivity)
      (fun l => by
        rw [abs_div, Nat.abs_cast, ← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        refine (abs_forms_jetVec_le β φ (hM φ) p (Real.exp_pos _).le hbd (l + j)).trans
          (le_of_eq ?_)
        rw [pow_add]; ring)
    refine h1.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have e1 : M ≤ Real.exp (M * N) := by
      have := Real.add_one_le_exp (M * N)
      nlinarith
    have e2 : (K + 1 : ℝ) ^ (T + j) ≤ Real.exp (K * (σ * s₁) * N) := by
      calc (K + 1 : ℝ) ^ (T + j) ≤ Real.exp K ^ (T + j) := by
            gcongr; exact Real.add_one_le_exp _
        _ = Real.exp (K * ((T + j : ℕ) : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ _ := by
          refine Real.exp_le_exp.2 ?_
          have h2 : ((T + j : ℕ) : ℝ) ≤ σ * s₁ * N := by
            have h3 : ((T + j : ℕ) : ℝ) ≤ h := by exact_mod_cast hTh
            refine h3.trans ((Nat.floor_le (by positivity)).trans ?_)
            gcongr
            exact hs₁' φ
          have := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg K : (0 : ℝ) ≤ K)
          linarith
    have e3 : Real.exp (K + 1) ≤ Real.exp ((K + 1) * N) :=
      Real.exp_le_exp.2 (le_mul_of_one_le_right (by positivity) hNr)
    calc M * ((K + 1 : ℝ) ^ j * Real.exp (C₀ * N)) * (K + 1) ^ T * Real.exp (K + 1)
        = M * Real.exp (C₀ * N) * (K + 1 : ℝ) ^ (T + j) * Real.exp (K + 1) := by
          rw [pow_add]; ring
      _ ≤ Real.exp (M * N) * Real.exp (C₀ * N) * Real.exp (K * (σ * s₁) * N) *
          Real.exp ((K + 1) * N) := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf

end HarmonicOvershoots
