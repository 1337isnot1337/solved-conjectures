import Conjectures.HarmonicOvershoots.Siegel

/-!
# The derivatives at one span the whole chosen space
-/

namespace HarmonicOvershoots

open Module Polynomial

variable {K n : ℕ} {Φ : Type} [Fintype Φ]

/-- The twisted derivatives at one. The `k`-th block is `exp k` times the `j`-th derivative at one
of the `k`-th exponential polynomial. -/
noncomputable def oneVec (p : Fin K → ℕ → Fin n → ℤ) (N j : ℕ) : Fin K → Fin n → ℚ :=
  fun k a => ((tw (((k : ℕ) : ℤ) : ℚ))^[j] (epoly N fun ℓ => (p k ℓ a : ℚ))).eval 1

/-- The graded subspace spanned by the coefficients. -/
def spanG (p : Fin K → ℕ → Fin n → ℤ) : Graded K n :=
  fun k => Submodule.span ℚ (Set.range fun ℓ => fun a => (p k ℓ a : ℚ))

lemma mem_spanG (p : Fin K → ℕ → Fin n → ℤ) (k : Fin K) (ℓ : ℕ) :
    (fun a => (p k ℓ a : ℚ)) ∈ spanG p k := Submodule.subset_span ⟨ℓ, rfl⟩

/-- The zero estimate for the graded subspace spanned by the coefficients. -/
theorem rank_estimate {β : Φ → Fin K → Fin n → ℤ} (hb : Separates (forms β)) (s : Φ → ℝ)
    (p : Fin K → ℕ → Fin n → ℤ) (N : ℕ) (hsupp : ∀ k ℓ, N < ℓ → p k ℓ = 0) (h : Φ → ℕ)
    (H : ∀ φ, ∀ j < h φ, forms β φ (jetVec p j) = 0) (x : Fin K → Fin n → ℚ) (g : ℕ)
    (Hg : ∀ j < g, pair x (oneVec p N j) = 0) (hx : ∃ y, pair x (incl (spanG p) y) ≠ 0) :
    (∑ φ ∈ sel (forms β) s (spanG p), (h φ - dimG (spanG p))) + (g - dimG (spanG p)) ≤
      dimG (spanG p) * N := by
  classical
  set W := spanG p with hW
  set m := dimG W with hm
  let I := Σ k, Fin (finrank ℚ (W k))
  let B' : Basis I ℚ (∀ k, W k) := Pi.basis fun k => finBasis ℚ (W k)
  let e : I ≃ Fin m := Fintype.equivFinOfCardEq (by simp [I, hm, dimG_eq])
  let u : I → ℕ → ℚ := fun i ℓ => (finBasis ℚ (W i.1)).repr ⟨_, mem_spanG p i.1 ℓ⟩ i.2
  have hu : ∀ k ℓ a, (p k ℓ a : ℚ) =
      ∑ i, ((finBasis ℚ (W k) i : W k) : Fin n → ℚ) a * u ⟨k, i⟩ ℓ := by
    intro k ℓ a
    have h1 := (finBasis ℚ (W k)).sum_repr ⟨_, mem_spanG p k ℓ⟩
    have h2 := congrArg (fun y : W k => (y : Fin n → ℚ) a) h1
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h2
    rw [← h2]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have key : ∀ (x' : Fin K → Fin n → ℚ) (L : Fin K → ℚ[X] →ₗ[ℚ] ℚ),
      ∑ k, ∑ a, x' k a * L k (epoly N fun ℓ => (p k ℓ a : ℚ)) =
        ∑ i : I, pair x' (incl W (B' i)) * L i.1 (epoly N (u i)) := by
    intro x' L
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : ∀ i, pair x' (incl W (B' ⟨k, i⟩)) =
        ∑ a, x' k a * ((finBasis ℚ (W k) i : W k) : Fin n → ℚ) a := by
      intro i
      have hB : B' ⟨k, i⟩ = Pi.single k (finBasis ℚ (W k) i) :=
        Pi.basis_apply (fun k => finBasis ℚ (W k)) ⟨k, i⟩
      rw [pair_apply, Finset.sum_eq_single k]
      · simp [hB]
      · intro k' _ hk'
        simp [hB, Pi.single_eq_of_ne hk']
      · simp
    simp_rw [hu k, epoly_sum, map_sum, h1, Finset.sum_mul, Finset.mul_sum, map_smul, smul_eq_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring
  have key0 : ∀ x' j, pair x' (jetVec p j) = ∑ i : I, pair x' (incl W (B' i)) *
      ((tw (((i.1 : ℕ) : ℤ) : ℚ))^[j] (epoly N (u i))).eval 0 := by
    intro x' j
    have := key x' fun k => twEval (((k : ℕ) : ℤ) : ℚ) 0 j
    simp only [twEval_apply] at this
    rw [← this, pair_apply]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_
    rw [eval_zero_tw _ N (fun ℓ => p k ℓ a) (fun i hi => by simp [hsupp k i hi])]
    rfl
  have key1 : ∀ x' j, pair x' (oneVec p N j) = ∑ i : I, pair x' (incl W (B' i)) *
      ((tw (((i.1 : ℕ) : ℤ) : ℚ))^[j] (epoly N (u i))).eval 1 := by
    intro x' j
    have := key x' fun k => twEval (((k : ℕ) : ℤ) : ℚ) 1 j
    simp only [twEval_apply] at this
    rw [← this, pair_apply]
    rfl
  let er : sel (forms β) s W ≃ Fin m := Fintype.equivFinOfCardEq (by simp [hm, sel_card hb])
  let A : Matrix (Fin m) (Fin m) ℚ := fun r i =>
    forms β (er.symm r) (incl W (B' (e.symm i)))
  have hA : A.det ≠ 0 := by
    let Λ : Dual ℚ (∀ k, W k) →ₗ[ℚ] (Fin m → ℚ) :=
      LinearMap.pi fun i => Dual.eval ℚ _ (B' (e.symm i))
    have hΛ : LinearMap.ker Λ = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro ψ hψ
      refine B'.ext fun i => ?_
      have := congrFun hψ (e i)
      simpa [Λ] using this
    have h1 : LinearIndependent ℚ fun r : Fin m => res (forms β) W (er.symm r) :=
      LinearIndependent.comp (sel_indep (forms β) s W) er.symm er.symm.injective
    have h2 : LinearIndependent ℚ A.row := h1.map' Λ hΛ
    exact ((Matrix.isUnit_iff_isUnit_det A).1
      (Matrix.linearIndependent_row_iff_isUnit.1 h2)).ne_zero
  have hind : BlockIndep (fun i : Fin m => ((((e.symm i).1 : ℕ) : ℤ) : ℚ))
      (fun i => epoly N (u (e.symm i))) := by
    intro c hc
    have h1 : ∀ k, ∑ i, c (e ⟨k, i⟩) • epoly N (u ⟨k, i⟩) = 0 := by
      intro k
      have := hc (((k : ℕ) : ℤ) : ℚ)
      rw [← e.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single k] at this
      · simpa using this
      · intro k' _ hk'
        refine Finset.sum_eq_zero fun i _ => ?_
        have : ((((k' : ℕ) : ℤ) : ℚ)) ≠ (((k : ℕ) : ℤ) : ℚ) := by
          exact_mod_cast fun h => hk' (Fin.ext h)
        simp only [Equiv.symm_apply_apply]
        rw [ite_eq_right this, zero_smul]
      · simp
    have h2 : ∀ k ℓ, ∑ i, c (e ⟨k, i⟩) * u ⟨k, i⟩ ℓ = 0 := by
      intro k ℓ
      by_cases hℓ : ℓ ≤ N
      · have h3 := congrArg (fun q => coeff q ℓ) (h1 k)
        simp only [← epoly_sum, epoly_coeff, ite_eq_left hℓ, coeff_zero] at h3
        exact (div_eq_zero_iff.1 h3).resolve_right (by exact_mod_cast ℓ.factorial_ne_zero)
      · refine Finset.sum_eq_zero fun i _ => ?_
        have : (⟨_, mem_spanG p k ℓ⟩ : W k) = 0 := by
          apply Subtype.ext
          funext a
          simp [hsupp k ℓ (by omega)]
        simp only [u]
        rw [this]; simp
    have h3 : ∀ k, (∑ i, c (e ⟨k, i⟩) • (finBasis ℚ (W k)).coord i) = 0 := by
      intro k
      have : ∀ y (hy : y ∈ W k), (∑ i, c (e ⟨k, i⟩) • (finBasis ℚ (W k)).coord i) ⟨y, hy⟩ = 0 := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨ℓ, rfl⟩ := hy
          simpa [LinearMap.sum_apply] using h2 k ℓ
        | zero => exact map_zero _
        | add y z hy hz h1 h2 =>
          have := map_add (∑ i, c (e ⟨k, i⟩) • (finBasis ℚ (W k)).coord i) ⟨y, hy⟩ ⟨z, hz⟩
          rw [h1, h2, add_zero] at this
          exact this
        | smul t y hy h1 =>
          have := map_smul (∑ i, c (e ⟨k, i⟩) • (finBasis ℚ (W k)).coord i) t ⟨y, hy⟩
          rw [h1, smul_zero] at this
          exact this
      exact LinearMap.ext fun y => this y.1 y.2
    funext i
    obtain ⟨⟨k, i'⟩, rfl⟩ := e.surjective i
    have := LinearMap.congr_fun (h3 k) (finBasis ℚ (W k) i')
    simpa [LinearMap.sum_apply, Finsupp.single_apply] using this
  have hc : (fun i : Fin m => pair x (incl W (B' (e.symm i)))) ≠ 0 := by
    intro h0
    obtain ⟨y, hy⟩ := hx
    apply hy
    have : (pair x) ∘ₗ incl W = 0 := by
      refine B'.ext fun i => ?_
      have := congrFun h0 (e i)
      simpa using this
    exact LinearMap.congr_fun this y
  have hz := zero_estimate (N := N) _ _ hind (fun i => epoly_natDegree_le N _) A hA
    (fun r => h (er.symm r)) (fun r j hj => by
      have := H _ j hj
      rw [forms, key0, ← e.symm.sum_comp] at this
      exact this) _ hc g (fun j hj => by
      have := Hg j hj
      rw [key1, ← e.symm.sum_comp] at this
      exact this)
  have hsum : ∑ r, (h (er.symm r) - m) = ∑ φ ∈ sel (forms β) s W, (h φ - m) := by
    rw [er.symm.sum_comp fun φ : sel (forms β) s W => h φ - m]
    exact Finset.sum_coe_sort _ fun φ => h φ - m
  rwa [hsum] at hz

/-- For large `N` the coefficients span the whole chosen graded space, and a functional that is
nonzero on this space cannot annihilate too many of the derivatives at one. -/
theorem no_annihilator {β : Φ → Fin K → Fin n → ℤ} (hb : Separates (forms β)) {s : Φ → ℝ}
    {W : Graded K n} {σ : ℝ}
    (hgap : ∃ δ : ℝ, 0 < δ ∧ ∀ W' < W, W' ≠ ⊥ → (dimG W' : ℝ) + δ ≤ σ * wt (forms β) s W') :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ p : Fin K → ℕ → Fin n → ℤ,
      (∀ k ℓ, N < ℓ → p k ℓ = 0) → (∃ k ℓ, p k ℓ ≠ 0) →
      (∀ k ℓ, (fun a => (p k ℓ a : ℚ)) ∈ W k) →
      (∀ φ, ∀ j < ⌊σ * s φ * N⌋₊, forms β φ (jetVec p j) = 0) →
      ∀ x : Fin K → Fin n → ℚ, (∃ y, pair x (incl W y) ≠ 0) →
        ¬ ∀ j < ⌊(dimG W - σ * wt (forms β) s W) * N⌋₊ + (K * n + 1) ^ 2,
          pair x (oneVec p N j) = 0 := by
  obtain ⟨δ, hδ, hgap⟩ := hgap
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (((K * n : ℕ) : ℝ) * ((K * n : ℕ) + 1) / δ)
  refine ⟨N₀, fun N hN p hsupp hp0 hmem H x hx hann => ?_⟩
  have hle : spanG p ≤ W := fun k => Submodule.span_le.2 (by rintro _ ⟨ℓ, rfl⟩; exact hmem k ℓ)
  have hne : spanG p ≠ ⊥ := by
    obtain ⟨k, ℓ, hk⟩ := hp0
    intro h0
    have h1 := mem_spanG p k ℓ
    rw [h0, Pi.bot_apply, Submodule.mem_bot] at h1
    apply hk
    funext a
    simpa using congrFun h1 a
  have hD : (dimG (spanG p) : ℝ) ≤ (K * n : ℕ) := by exact_mod_cast dimG_le _
  have hD0 : (0 : ℝ) ≤ dimG (spanG p) := Nat.cast_nonneg _
  -- the count of the vanishing conditions
  have count : σ * wt (forms β) s (spanG p) * N - dimG (spanG p) * (dimG (spanG p) + 1) ≤
      ((∑ φ ∈ sel (forms β) s (spanG p), (⌊σ * s φ * N⌋₊ - dimG (spanG p)) : ℕ) : ℝ) := by
    push_cast
    have h1 : ∀ φ ∈ sel (forms β) s (spanG p), σ * s φ * N - (dimG (spanG p) + 1) ≤
        ((⌊σ * s φ * N⌋₊ - dimG (spanG p) : ℕ) : ℝ) := by
      intro φ _
      have h2 := Nat.lt_floor_add_one (σ * s φ * N)
      have h3 : (⌊σ * s φ * N⌋₊ : ℝ) ≤
          ((⌊σ * s φ * N⌋₊ - dimG (spanG p) : ℕ) : ℝ) + dimG (spanG p) := by
        have : ∀ a b : ℕ, a ≤ (a - b) + b := fun a b => by omega
        exact_mod_cast this _ _
      linarith
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum h1)
    rw [Finset.sum_sub_distrib, Finset.sum_const, sel_card hb, wt, Finset.mul_sum,
      Finset.sum_mul, nsmul_eq_mul]
  rcases hle.lt_or_eq with hlt' | heq
  · -- a proper span is impossible
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hne
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hk
    have h1 := rank_estimate hb s p N hsupp _ H (Pi.single k v) 0 (by simp)
      ⟨Pi.single k ⟨v, hv⟩, by
        obtain ⟨a, ha⟩ := Function.ne_iff.1 hv0
        rw [pair_apply, Finset.sum_eq_single k]
        · simp only [Pi.single_eq_same, incl_apply]
          refine (Finset.sum_pos' (fun a _ => mul_self_nonneg _) ⟨a, Finset.mem_univ _, ?_⟩).ne'
          exact mul_self_pos.2 ha
        · intro k' _ hk'
          simp [Pi.single_eq_of_ne hk']
        · simp⟩
    have h2 : ((∑ φ ∈ sel (forms β) s (spanG p),
        (⌊σ * s φ * N⌋₊ - dimG (spanG p)) : ℕ) : ℝ) ≤ dimG (spanG p) * N := by
      exact_mod_cast (Nat.le_add_right _ _).trans h1
    have h3 := hgap _ hlt' hne
    have h4 : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
    have h5 := hN₀.trans_le h4
    rw [div_lt_iff₀ hδ] at h5
    have h6 : (dimG (spanG p) : ℝ) * (dimG (spanG p) + 1) ≤
        ((K * n : ℕ) : ℝ) * ((K * n : ℕ) + 1) := by gcongr
    have h7 := mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    linarith
  · have h1 := rank_estimate hb s p N hsupp _ H x _ hann (by rw [heq]; exact hx)
    have h2 : ((∑ φ ∈ sel (forms β) s (spanG p), (⌊σ * s φ * N⌋₊ - dimG (spanG p)) : ℕ) : ℝ) +
        ((⌊(dimG W - σ * wt (forms β) s W) * N⌋₊ + (K * n + 1) ^ 2 - dimG (spanG p) : ℕ) : ℝ)
        ≤ dimG (spanG p) * N := by exact_mod_cast h1
    have h3 : (⌊(dimG W - σ * wt (forms β) s W) * N⌋₊ : ℝ) + ((K * n : ℕ) + 1) ^ 2 ≤
        ((⌊(dimG W - σ * wt (forms β) s W) * N⌋₊ + (K * n + 1) ^ 2 - dimG (spanG p) : ℕ) : ℝ)
          + dimG (spanG p) := by
      have : ∀ a b : ℕ, a ≤ (a - b) + b := fun a b => by omega
      exact_mod_cast this _ _
    have h4 := Nat.lt_floor_add_one ((dimG W - σ * wt (forms β) s W) * N)
    rw [← heq] at h3 h4 h2
    nlinarith

end HarmonicOvershoots
