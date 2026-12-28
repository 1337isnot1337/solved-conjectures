import Conjectures.HarmonicOvershoots.Jets
import Conjectures.HarmonicOvershoots.Selection

/-!
# Many Taylor conditions with small integer coefficients
-/

namespace HarmonicOvershoots

open Module

variable {K n : ℕ}

/-- The coordinate pairing on tuples of vectors. -/
def pair (x : Fin K → Fin n → ℚ) : (Fin K → Fin n → ℚ) →ₗ[ℚ] ℚ :=
  ∑ k, ∑ a, x k a • ((LinearMap.proj a : (Fin n → ℚ) →ₗ[ℚ] ℚ) ∘ₗ
    (LinearMap.proj k : (Fin K → Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ)))

lemma pair_apply (x y : Fin K → Fin n → ℚ) : pair x y = ∑ k, ∑ a, x k a * y k a := by
  simp [pair]

/-- The rational functionals with given integer coefficients. -/
def forms {Φ : Type} (β : Φ → Fin K → Fin n → ℤ) (φ : Φ) : (Fin K → Fin n → ℚ) →ₗ[ℚ] ℚ :=
  pair fun k a => (β φ k a : ℚ)

lemma exists_bound {ι : Type*} [Finite ι] (f : ι → ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ i, f i ≤ M := by
  obtain ⟨M, hM⟩ := (Set.finite_range f).bddAbove
  exact ⟨max M 0, le_max_right _ _, fun i => (hM ⟨i, rfl⟩).trans (le_max_left _ _)⟩

/-- Every rational subspace has a basis of integer vectors. -/
lemma exists_int_basis (U : Submodule ℚ (Fin n → ℚ)) :
    ∃ (z : Fin (finrank ℚ U) → Fin n → ℤ) (w : Basis (Fin (finrank ℚ U)) ℚ U),
      ∀ i a, (w i : Fin n → ℚ) a = z i a := by
  let B := finBasis ℚ U
  let D : Fin (finrank ℚ U) → ℚ := fun i => ((∏ a, ((B i : Fin n → ℚ) a).den : ℕ) : ℚ)
  have hD : ∀ i, D i ≠ 0 := fun i => by
    simp only [D]
    exact_mod_cast Finset.prod_ne_zero_iff.2 fun a _ => Rat.den_nz _
  have hz : ∀ i a, ∃ z : ℤ, D i * (B i : Fin n → ℚ) a = z := by
    intro i a
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun a => ((B i : Fin n → ℚ) a).den)
      (Finset.mem_univ a)
    refine ⟨c * ((B i : Fin n → ℚ) a).num, ?_⟩
    simp only [D, hc]
    push_cast
    have := Rat.mul_den_eq_num ((B i : Fin n → ℚ) a)
    linear_combination (c : ℚ) * this
  choose z hz using hz
  refine ⟨z, B.isUnitSMul (w := D) fun i => (hD i).isUnit, fun i a => ?_⟩
  rw [Basis.isUnitSMul_apply]
  exact hz i a

lemma jet_eq_sum_fin (κ : ℤ) (N : ℕ) (a : ℕ → ℤ) (ha : ∀ i, N < i → a i = 0) (j : ℕ) :
    jet κ a j = ∑ ℓ : Fin (N + 1), (j.choose ℓ : ℤ) * (-κ) ^ (j - (ℓ : ℕ)) * a ℓ := by
  rw [Fin.sum_univ_eq_sum_range fun ℓ => (j.choose ℓ : ℤ) * (-κ) ^ (j - ℓ) * a ℓ, jet]
  have h1 : ∀ M, j ≤ M → N ≤ M → ∑ ℓ ∈ Finset.range (j + 1), (j.choose ℓ : ℤ) * (-κ) ^ (j - ℓ) * a ℓ
      = ∑ ℓ ∈ Finset.range (M + 1), (j.choose ℓ : ℤ) * (-κ) ^ (j - ℓ) * a ℓ := by
    intro M hM _
    refine Finset.sum_subset (by simpa using hM) fun ℓ _ hℓ => ?_
    rw [Nat.choose_eq_zero_of_lt (by simpa [Nat.lt_succ_iff] using hℓ)]; simp
  have h2 : ∀ M, N ≤ M → ∑ ℓ ∈ Finset.range (N + 1), (j.choose ℓ : ℤ) * (-κ) ^ (j - ℓ) * a ℓ
      = ∑ ℓ ∈ Finset.range (M + 1), (j.choose ℓ : ℤ) * (-κ) ^ (j - ℓ) * a ℓ := by
    intro M hM
    refine Finset.sum_subset (by simpa using hM) fun ℓ _ hℓ => ?_
    rw [ha ℓ (by simpa [Nat.lt_succ_iff] using hℓ), mul_zero]
  rw [h1 (max j N) (le_max_left _ _) (le_max_right _ _), h2 (max j N) (le_max_right _ _)]

/-- The vector of `j`-th derivatives at zero. -/
def jetVec (p : Fin K → ℕ → Fin n → ℤ) (j : ℕ) : Fin K → Fin n → ℚ :=
  fun k a => (jet (k : ℕ) (fun ℓ => p k ℓ a) j : ℚ)

lemma jetVec_mem (W : Graded K n) (p : Fin K → ℕ → Fin n → ℤ)
    (hp : ∀ k ℓ, (fun a => (p k ℓ a : ℚ)) ∈ W k) (j : ℕ) (k : Fin K) : jetVec p j k ∈ W k := by
  have : jetVec p j k = ∑ ℓ ∈ Finset.range (j + 1),
      ((j.choose ℓ : ℚ) * (-(k : ℕ)) ^ (j - ℓ)) • fun a => (p k ℓ a : ℚ) := by
    funext a
    simp [jetVec, jet, Finset.sum_apply]
  rw [this]
  exact Submodule.sum_mem _ fun ℓ _ => Submodule.smul_mem _ _ (hp k ℓ)

variable {Φ : Type} [Fintype Φ]

/-- The construction of a small nonzero tuple of exponential polynomials with prescribed orders of
vanishing at zero. -/
theorem exists_small_jets {β : Φ → Fin K → Fin n → ℤ} (hb : Separates (forms β)) {s : Φ → ℝ}
    (hs : ∀ φ, 0 < s φ) {W : Graded K n} (hW : W ≠ ⊥) {σ : ℝ} (hσ : 0 < σ)
    (hlt : σ * wt (forms β) s W < dimG W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ p : Fin K → ℕ → Fin n → ℤ,
      (∀ k ℓ, N < ℓ → p k ℓ = 0) ∧ (∃ k ℓ, p k ℓ ≠ 0) ∧
      (∀ k ℓ, (fun a => (p k ℓ a : ℚ)) ∈ W k) ∧
      (∀ k ℓ a, |(p k ℓ a : ℝ)| ≤ Real.exp (C * N)) ∧
      ∀ φ, ∀ j < ⌊σ * s φ * N⌋₊, forms β φ (jetVec p j) = 0 := by
  classical
  choose z w hz using fun k => exists_int_basis (W k)
  set S := sel (forms β) s W with hS
  obtain ⟨M, hM0, hM⟩ := exists_bound fun x : Φ × (Σ k, Fin (finrank ℚ (W k))) =>
    |((∑ a, β x.1 x.2.1 a * z x.2.1 x.2.2 a : ℤ) : ℝ)|
  obtain ⟨Z, hZ0, hZ⟩ := exists_bound fun x : (Σ k, Fin (finrank ℚ (W k))) × Fin n =>
    |(z x.1.1 x.1.2 x.2 : ℝ)|
  set s₁ : ℝ := ∑ φ, s φ with hs₁
  have hs₁' : ∀ φ, s φ ≤ s₁ := fun φ =>
    Finset.single_le_sum (fun φ _ => (hs φ).le) (Finset.mem_univ φ)
  have hs₁0 : 0 ≤ s₁ := Finset.sum_nonneg fun φ _ => (hs φ).le
  obtain ⟨C, hC0, hC⟩ := siegel_exp (dimG W) hlt (C₁ := K * (σ * s₁)) (by positivity) hM0
  have hSne : S.Nonempty := by
    rw [← Finset.card_pos, hS, sel_card hb]; exact dimG_pos hW
  obtain ⟨φ₀, hφ₀⟩ := hSne
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge (1 / (σ * s φ₀))
  have hσs : 0 < σ * s φ₀ := mul_pos hσ (hs φ₀)
  refine ⟨dimG W * Z + C, by positivity, max 1 N₁, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  let α := Σ φ : S, Fin ⌊σ * s φ * N⌋₊
  let β' := (Σ k, Fin (finrank ℚ (W k))) × Fin (N + 1)
  let A : Matrix α β' ℤ := fun r c =>
    (∑ a, β r.1 c.1.1 a * z c.1.1 c.1.2 a) *
      (((r.2 : ℕ).choose c.2 : ℤ) * (-((c.1.1 : ℕ) : ℤ)) ^ ((r.2 : ℕ) - (c.2 : ℕ)))
  have hcard : Fintype.card β' = dimG W * (N + 1) := by
    simp [β', dimG_eq]
  have hαcard : (Fintype.card α : ℝ) ≤ σ * wt (forms β) s W * N := by
    have : Fintype.card α = ∑ φ ∈ S, ⌊σ * s φ * N⌋₊ := by
      simp only [α, Fintype.card_sigma, Fintype.card_fin]
      exact Finset.sum_coe_sort S fun φ => ⌊σ * s φ * N⌋₊
    rw [this, wt, Finset.mul_sum, Finset.sum_mul]
    push_cast
    exact Finset.sum_le_sum fun φ _ => Nat.floor_le (by have := hs φ; positivity)
  have hαpos : 0 < Fintype.card α := by
    refine Fintype.card_pos_iff.2 ⟨⟨⟨φ₀, hφ₀⟩, ⟨0, ?_⟩⟩⟩
    rw [Nat.floor_pos]
    have : (N₁ : ℝ) ≤ N := by exact_mod_cast (le_max_right _ _).trans hN
    have h1 := hN₁.trans this
    rw [div_le_iff₀ hσs] at h1
    linarith
  have hA : ∀ i j, |(A i j : ℝ)| ≤ M * Real.exp (K * (σ * s₁) * N) := by
    rintro ⟨φ, j⟩ ⟨⟨k, i⟩, ℓ⟩
    simp only [A]
    rw [Int.cast_mul, abs_mul]
    refine mul_le_mul (hM (φ, ⟨k, i⟩)) ?_ (abs_nonneg _) hM0
    have hj : (j : ℝ) ≤ σ * s₁ * N := by
      have h1 : ((j : ℕ) : ℝ) ≤ ⌊σ * s φ * N⌋₊ := by exact_mod_cast j.2.le
      refine h1.trans ((Nat.floor_le (by have := hs φ; positivity)).trans ?_)
      gcongr
      exact hs₁' φ
    have hkK : ((k : ℕ) : ℝ) + 1 ≤ K := by exact_mod_cast k.2
    push_cast
    rw [abs_mul, abs_pow, abs_neg, Nat.abs_cast, Nat.abs_cast]
    have h2 : ((j : ℕ).choose ℓ : ℝ) * ((k : ℕ) : ℝ) ^ ((j : ℕ) - (ℓ : ℕ)) ≤
        (1 + (k : ℕ)) ^ (j : ℕ) := by
      by_cases hℓ : (ℓ : ℕ) ≤ j
      · rw [add_pow]
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum
          (f := fun m => (1 : ℝ) ^ m * ((k : ℕ) : ℝ) ^ ((j : ℕ) - m) * ((j : ℕ).choose m : ℝ))
          (fun m _ => by positivity)
          (Finset.mem_range.2 (Nat.lt_succ_of_le hℓ)))
        simp only [one_pow]; ring
      · rw [Nat.choose_eq_zero_of_lt (not_le.1 hℓ)]
        simp only [Nat.cast_zero, zero_mul]
        positivity
    refine h2.trans ?_
    calc (1 + ((k : ℕ) : ℝ)) ^ (j : ℕ) ≤ Real.exp K ^ (j : ℕ) := by
          gcongr
          have := Real.add_one_le_exp (K : ℝ)
          linarith
      _ = Real.exp (K * j) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg K : (0 : ℝ) ≤ K)
          exact Real.exp_le_exp.2 (by linarith)
  obtain ⟨t, ht0, htA, htC⟩ := hC N hN1 α β' A hcard hαpos hαcard hA
  let p : Fin K → ℕ → Fin n → ℤ := fun k ℓ a =>
    if h : ℓ < N + 1 then ∑ i, t (⟨k, i⟩, ⟨ℓ, h⟩) * z k i a else 0
  have hpfin : ∀ k (ℓ : Fin (N + 1)) a, p k ℓ a = ∑ i, t (⟨k, i⟩, ℓ) * z k i a := by
    intro k ℓ a
    simp only [p, ℓ.2, dite_true]
  have hpsupp : ∀ k ℓ, N < ℓ → p k ℓ = 0 := by
    intro k ℓ h
    funext a
    simp only [p, Pi.zero_apply]
    rw [dite_eq_right (by omega)]
  have hpvec : ∀ k (ℓ : Fin (N + 1)), (fun a => (p k ℓ a : ℚ)) =
      ((∑ i, (t (⟨k, i⟩, ℓ) : ℚ) • w k i : W k) : Fin n → ℚ) := by
    intro k ℓ
    funext a
    rw [hpfin]
    simp [hz, Finset.sum_apply]
  have hpmem : ∀ k ℓ, (fun a => (p k ℓ a : ℚ)) ∈ W k := by
    intro k ℓ
    by_cases h : ℓ < N + 1
    · rw [hpvec k ⟨ℓ, h⟩]; exact Subtype.prop _
    · have : (fun a => (p k ℓ a : ℚ)) = 0 := by
        rw [hpsupp k ℓ (by omega)]; funext a; simp
      rw [this]; exact Submodule.zero_mem _
  refine ⟨p, hpsupp, ?_, hpmem, ?_, ?_⟩
  · obtain ⟨⟨⟨k, i⟩, ℓ⟩, hc⟩ := Function.ne_iff.1 ht0
    refine ⟨k, ℓ, fun h0 => hc ?_⟩
    have h1 : (∑ i, (t (⟨k, i⟩, ℓ) : ℚ) • w k i : W k) = 0 := by
      apply Subtype.ext
      rw [← hpvec, h0]; funext a; simp
    have := (Fintype.linearIndependent_iff.1 (w k).linearIndependent) _ h1 i
    exact_mod_cast this
  · intro k ℓ a
    by_cases h : ℓ < N + 1
    · rw [hpfin k ⟨ℓ, h⟩ a]
      push_cast
      have h1 : |∑ i, (t (⟨k, i⟩, ⟨ℓ, h⟩) : ℝ) * z k i a| ≤ dimG W * (Real.exp (C * N) * Z) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_card_nsmul _ _ (Real.exp (C * N) * Z) fun i _ => ?_).trans ?_
        · rw [abs_mul]
          exact mul_le_mul (htC _) (hZ (⟨k, i⟩, a)) (abs_nonneg _) (Real.exp_pos _).le
        · rw [nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : finrank ℚ (W k) ≤ dimG W := by
            rw [dimG_eq]
            exact Finset.single_le_sum (f := fun k => finrank ℚ (W k))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
          simpa using this
      refine h1.trans ?_
      rw [add_mul, Real.exp_add]
      have h2 := Real.add_one_le_exp (dimG W * Z * N)
      have h3 : dimG W * Z ≤ dimG W * Z * N := le_mul_of_one_le_right (by positivity) hNr
      calc _ = dimG W * Z * Real.exp (C * N) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    · rw [hpsupp k ℓ (by omega)]
      simpa using (Real.exp_pos _).le
  · -- first the selected functionals
    have hsel : ∀ φ ∈ S, ∀ j < ⌊σ * s φ * N⌋₊, forms β φ (jetVec p j) = 0 := by
      intro φ hφ j hj
      have h1 := congrFun htA ⟨⟨φ, hφ⟩, ⟨j, hj⟩⟩
      have h2 : (∑ k, ∑ a, β φ k a * jet (k : ℕ) (fun ℓ => p k ℓ a) j) =
          A.mulVec t ⟨⟨φ, hφ⟩, ⟨j, hj⟩⟩ := by
        simp only [Matrix.mulVec, dotProduct, A, β']
        rw [Fintype.sum_prod_type, Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun k _ => ?_
        have h3 : ∀ a, jet (k : ℕ) (fun ℓ => p k ℓ a) j = ∑ ℓ : Fin (N + 1),
            (j.choose ℓ : ℤ) * (-((k : ℕ) : ℤ)) ^ (j - (ℓ : ℕ)) * p k ℓ a := fun a =>
          jet_eq_sum_fin (k : ℕ) N (fun ℓ => p k ℓ a) (fun i hi => by simp [hpsupp k i hi]) j
        simp_rw [h3, hpfin, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (finrank ℚ (W k)))))]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
        ring
      rw [h1] at h2
      rw [forms, pair_apply]
      simp only [jetVec]
      exact_mod_cast h2
    intro ψ j hj
    let T : ∀ k, W k := fun k => ⟨jetVec p j k, jetVec_mem W p hpmem j k⟩
    have hT : incl W T = jetVec p j := rfl
    have h1 : res (forms β) W ψ ∈ LinearMap.ker (Dual.eval ℚ (∀ k, W k) T) := by
      refine Submodule.span_le.2 ?_ (sel_span (forms β) s W ψ)
      rintro _ ⟨φ, ⟨hφ, hle⟩, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      change forms β φ (incl W T) = 0
      rw [hT]
      refine hsel φ hφ j (lt_of_lt_of_le hj (Nat.floor_mono ?_))
      gcongr
    rw [LinearMap.mem_ker] at h1
    exact h1

end HarmonicOvershoots
