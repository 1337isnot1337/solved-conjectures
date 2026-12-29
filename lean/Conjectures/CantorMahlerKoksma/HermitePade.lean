import Conjectures.CantorMahlerKoksma.Radical
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# A bound for binomial radicals

This is estimate (3) of the all-degree text. For fixed `m < k`, `a` and `N`, integer linear forms in
`1, θ, …, θ^m` with `θ = (1 + a/q)^(1/k)` are bounded below. The auxiliary forms come from linear
algebra. Their independence is checked with the operator `(1 + a z) d/dz`, for which the products
`(1 + a z)^(l + i/k)` are eigenvectors with distinct eigenvalues.
-/

namespace CantorMahlerKoksma

open Polynomial Matrix

noncomputable section

/-- The operator `(1 + a z) d/dz`. -/
def euler (a : ℚ) : ℚ[X] →ₗ[ℚ] ℚ[X] := (LinearMap.mulLeft ℚ (1 + C a * X)).comp derivative

theorem euler_apply (a : ℚ) (p : ℚ[X]) : euler a p = (1 + C a * X) * derivative p := rfl

theorem euler_mul (a : ℚ) (p q : ℚ[X]) : euler a (p * q) = euler a p * q + p * euler a q := by
  simp only [euler_apply, derivative_mul]; ring

theorem euler_dvd {a : ℚ} {p : ℚ[X]} {n : ℕ} (h : X ^ (n + 1) ∣ p) : X ^ n ∣ euler a p := by
  obtain ⟨q, rfl⟩ := h
  rw [euler_apply, derivative_mul, derivative_X_pow]
  refine Dvd.dvd.mul_left (dvd_add ?_ ?_) _
  · simp only [Nat.add_sub_cancel]
    exact ⟨C ((n + 1 : ℕ) : ℚ) * q, by ring⟩
  · exact Dvd.intro _ (by rw [pow_succ, mul_assoc])

/-- Approximate eigenvectors with distinct eigenvalues cannot cancel to high order. -/
theorem eigen_indep {ι : Type*} [DecidableEq ι] {a : ℚ} {r : ℕ} (w : ι → ℚ[X]) (μ : ι → ℚ)
    (s : Finset ι) :
    ∀ c : ι → ℚ, s.card ≤ r → (∀ i ∈ s, (w i).coeff 0 = 1) →
      (∀ i ∈ s, X ^ r ∣ euler a (w i) - C (μ i) * w i) → Set.InjOn μ s →
      X ^ s.card ∣ ∑ i ∈ s, C (c i) * w i → ∀ i ∈ s, c i = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    intro c hr h1 h2 hinj hd
    rw [Finset.card_insert_of_notMem hj] at hr hd
    have hdE := euler_dvd (a := a) hd
    have hd' : X ^ s.card ∣ C (μ j) * ∑ i ∈ insert j s, C (c i) * w i :=
      Dvd.dvd.mul_left ((pow_dvd_pow _ (Nat.le_succ _)).trans hd) _
    have hE : ∀ i, euler a (C (c i) * w i) = C (c i) * euler a (w i) := by
      intro i; rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]
    have key : X ^ s.card ∣ ∑ i ∈ s, C (c i * (μ i - μ j)) * w i := by
      have e : ∑ i ∈ s, C (c i * (μ i - μ j)) * w i =
          euler a (∑ i ∈ insert j s, C (c i) * w i) - C (μ j) * ∑ i ∈ insert j s, C (c i) * w i -
            ∑ i ∈ insert j s, C (c i) * (euler a (w i) - C (μ i) * w i) := by
        rw [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
          Finset.sum_insert hj]
        have z : euler a (C (c j) * w j) - C (μ j) * (C (c j) * w j) -
            C (c j) * (euler a (w j) - C (μ j) * w j) = 0 := by rw [hE]; ring
        rw [z, zero_add]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hE]; simp only [C_mul, C_sub]; ring
      rw [e]
      refine dvd_sub (dvd_sub hdE hd') (Finset.dvd_sum fun i hi => Dvd.dvd.mul_left ?_ _)
      exact (pow_dvd_pow _ (by omega)).trans (h2 i hi)
    have hs := ih (fun i => c i * (μ i - μ j)) (by omega)
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h2 i (Finset.mem_insert_of_mem hi))
      (hinj.mono (by simp)) key
    have hs' : ∀ i ∈ s, c i = 0 := by
      intro i hi
      rcases mul_eq_zero.1 (hs i hi) with h | h
      · exact h
      · exfalso
        have := hinj (by simp [hi]) (by simp) (sub_eq_zero.1 h)
        exact hj (this ▸ hi)
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · rw [Finset.sum_insert hj, Finset.sum_eq_zero fun x hx => by rw [hs' x hx]; simp, add_zero]
        at hd
      have h0 : X ∣ C (c i) * w i := (dvd_pow_self X (Nat.succ_ne_zero _)).trans hd
      rw [X_dvd_iff, coeff_C_mul, h1 i (by simp), mul_one] at h0
      exact h0
    · exact hs' i hi

/-- The products `(1 + a z)^l S^i` are approximate eigenvectors. -/
theorem eigen_prod {k : ℕ} (hk : 0 < k) {a : ℚ} {S : ℚ[X]} {n : ℕ}
    (hS : X ^ (n + 1) ∣ S ^ k - (1 + C a * X)) (l i : ℕ) :
    X ^ n ∣ euler a ((1 + C a * X) ^ l * S ^ i) - C (a * (l + i / k)) *
      ((1 + C a * X) ^ l * S ^ i) := by
  have hkQ : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  -- the case of `S`
  have h1 : X ^ n ∣ euler a S - C (a / k) * S := by
    obtain ⟨T, hT⟩ := hS
    have hd : X ^ n ∣ C (k : ℚ) * S ^ (k - 1) * derivative S - C a := by
      have := congrArg derivative hT
      rw [derivative_sub, derivative_pow, derivative_add, derivative_one, zero_add,
        derivative_C_mul_X, derivative_mul, derivative_X_pow] at this
      rw [this]
      refine dvd_add ?_ ?_
      · simp only [Nat.add_sub_cancel]
        exact ⟨C ((n + 1 : ℕ) : ℚ) * T, by ring⟩
      · exact Dvd.intro _ (by rw [pow_succ, mul_assoc])
    obtain ⟨V, hV⟩ := hd
    have hSk : S ^ k = 1 + C a * X + X ^ (n + 1) * T := by rw [← hT]; ring
    have hpow : S ^ (k - 1) * S = S ^ k := by rw [← pow_succ]; congr 1; omega
    refine ⟨C (k : ℚ)⁻¹ * (V * S - C (k : ℚ) * X * T * derivative S), ?_⟩
    have hkk : C (k : ℚ)⁻¹ * C (k : ℚ) = 1 := by rw [← C_mul, inv_mul_cancel₀ hkQ, C_1]
    have hka : C (a / k) = C (k : ℚ)⁻¹ * C a := by rw [← C_mul]; congr 1; ring
    rw [euler_apply, hka]
    have e1 : (1 + C a * X) = S ^ k - X ^ (n + 1) * T := by rw [hSk]; ring
    calc (1 + C a * X) * derivative S - C (k : ℚ)⁻¹ * C a * S
        = C (k : ℚ)⁻¹ * C (k : ℚ) * ((1 + C a * X) * derivative S) - C (k : ℚ)⁻¹ * C a * S := by
          rw [hkk, one_mul]
      _ = C (k : ℚ)⁻¹ * ((C (k : ℚ) * S ^ (k - 1) * derivative S - C a) * S -
            C (k : ℚ) * (X ^ (n + 1) * T) * derivative S) := by
          rw [e1, ← hpow]; ring
      _ = _ := by rw [hV, pow_succ]; ring
  have h2 : ∀ i : ℕ, X ^ n ∣ euler a (S ^ i) - C (a * (i / k)) * S ^ i := by
    intro i
    induction i with
    | zero => simp [euler_apply]
    | succ i ih =>
      have e : euler a (S ^ (i + 1)) - C (a * ((i + 1 : ℕ) / k)) * S ^ (i + 1) =
          (euler a (S ^ i) - C (a * (i / k)) * S ^ i) * S + S ^ i * (euler a S - C (a / k) * S) := by
        rw [pow_succ, euler_mul]
        have : C (a * ((i + 1 : ℕ) / k)) = C (a * (i / k)) + C (a / k) := by
          rw [← C_add]; congr 1; push_cast; ring
        rw [this]; ring
      rw [e]
      exact dvd_add (ih.mul_right _) (h1.mul_left _)
  have h3 : ∀ l : ℕ, euler a ((1 + C a * X) ^ l) = C (a * l) * (1 + C a * X) ^ l := by
    intro l
    induction l with
    | zero => simp [euler_apply]
    | succ l ih =>
      rw [pow_succ, euler_mul, ih, euler_apply]
      have : C (a * ((l + 1 : ℕ) : ℚ)) = C (a * l) + C a := by
        rw [← C_add]; congr 1; push_cast; ring
      rw [this]
      simp only [derivative_add, derivative_one, zero_add, derivative_C_mul_X]
      ring
  have e : euler a ((1 + C a * X) ^ l * S ^ i) - C (a * (l + i / k)) *
      ((1 + C a * X) ^ l * S ^ i) = (1 + C a * X) ^ l * (euler a (S ^ i) - C (a * (i / k)) * S ^ i) := by
    rw [euler_mul, h3, mul_add a, C_add]; ring
  rw [e]
  exact (h2 i).mul_left _

/-- One auxiliary row. The coefficient of index `(l, i)` belongs to `(1 + a z)^l S^i`. -/
theorem exists_row {m k N : ℕ} (hmk : m < k) {a : ℚ} (ha : a ≠ 0) {S : ℚ[X]} (hS0 : S.coeff 0 = 1)
    (hS : X ^ ((m + 1) * N + 1) ∣ S ^ k - (1 + C a * X)) {j : ℕ} (hj : j ≤ m) :
    ∃ c : ℕ × ℕ → ℤ, c (N, j) ≠ 0 ∧ (∀ i, i ≠ j → c (N, i) = 0) ∧
      X ^ ((m + 1) * N) ∣ ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (m + 1),
        C (c p : ℚ) * ((1 + C a * X) ^ p.1 * S ^ p.2) := by
  classical
  set s := Finset.range N ×ˢ Finset.range (m + 1) with hs
  have hjs : (N, j) ∉ s := by simp [hs]
  have hcard : s.card = (m + 1) * N := by simp [hs, mul_comm]
  set w : ℕ × ℕ → ℚ[X] := fun p => (1 + C a * X) ^ p.1 * S ^ p.2 with hw
  set t := insert (N, j) s with ht
  have htc : t.card = (m + 1) * N + 1 := by rw [ht, Finset.card_insert_of_notMem hjs, hcard]
  let L : (t → ℚ) →ₗ[ℚ] (Fin ((m + 1) * N) → ℚ) :=
    LinearMap.pi fun r => ∑ p : t, (LinearMap.proj p).smulRight ((w p).coeff r)
  have hL : ∀ (c : t → ℚ) r, L c r = ∑ p : t, c p * (w p).coeff r := by
    intro c r; simp [L]
  have hker : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp [htc])
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).1 hker
  -- extend by zero and clear denominators
  let c1 : ℕ × ℕ → ℚ := fun p => if h : p ∈ t then c ⟨p, h⟩ else 0
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors ℤ)
    (t.image c1)
  have hd0 : ((d : ℤ) : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero d.2
  have hc2 : ∀ p, ∃ z : ℤ, (z : ℚ) = (d : ℤ) * c1 p := by
    intro p
    by_cases h : p ∈ t
    · obtain ⟨z, hz⟩ := hd (c1 p) (Finset.mem_image_of_mem _ h)
      refine ⟨z, ?_⟩
      simpa [Submonoid.smul_def] using hz
    · exact ⟨0, by simp [c1, h]⟩
  choose z hz using hc2
  have hdvd : X ^ ((m + 1) * N) ∣ ∑ p ∈ t, C (z p : ℚ) * w p := by
    rw [X_pow_dvd_iff]
    intro r hr
    have h1 : L c ⟨r, hr⟩ = 0 := congrFun (LinearMap.mem_ker.1 hc) _
    rw [hL] at h1
    rw [finsetSum_coeff]
    simp only [coeff_C_mul]
    have : ∑ p ∈ t, (z p : ℚ) * (w p).coeff r = (d : ℤ) * ∑ p : t, c p * (w p).coeff r := by
      rw [Finset.mul_sum, ← Finset.sum_coe_sort t]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hz]; simp [c1, mul_assoc]
    rw [this, h1, mul_zero]
  have hz1 : ∀ p, p ∉ t → z p = 0 := by
    intro p h1
    have := hz p
    simp only [c1, h1, dite_eq_right, not_false_eq_true, mul_zero] at this
    exact_mod_cast this
  refine ⟨z, fun hz0 => hc0 ?_, fun i hi => ?_, ?_⟩
  · -- independence
    have hk : 0 < k := by omega
    have hdvd' : X ^ s.card ∣ ∑ p ∈ s, C (z p : ℚ) * w p := by
      rw [ht, Finset.sum_insert hjs, hz0] at hdvd
      simpa [hcard] using hdvd
    have hall := eigen_indep (a := a) (r := (m + 1) * N) w
      (fun p => a * (p.1 + p.2 / k)) s (fun p => (z p : ℚ)) hcard.le
      (fun p _ => by
        rw [coeff_zero_eq_eval_zero, eval_mul, eval_pow, eval_pow, ← coeff_zero_eq_eval_zero S, hS0]
        simp)
      (fun p _ => eigen_prod hk hS p.1 p.2)
      (by
        have hkQ : (0 : ℚ) < k := by exact_mod_cast hk
        rintro ⟨l, i⟩ hp ⟨l', i'⟩ hp' h
        simp only [hs, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hp hp'
        have h1 := mul_left_cancel₀ ha h
        simp only at h1
        have h2 : (l * k + i : ℚ) = l' * k + i' := by field_simp at h1; linarith
        have h3 : l * k + i = l' * k + i' := by exact_mod_cast h2
        have h4 : i < k := by omega
        have h5 : i' < k := by omega
        have h6 := congrArg (· % k) h3
        simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h4, Nat.mod_eq_of_lt h5] at h6
        subst h6
        have h7 := Nat.eq_of_mul_eq_mul_right hk (Nat.add_right_cancel h3)
        rw [h7]) hdvd'
    funext ⟨p, hp⟩
    have hzp : (z p : ℚ) = 0 := by
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact_mod_cast hz0
      · exact hall p hp
    have := hz p
    rw [hzp] at this
    have h2 := (mul_eq_zero.1 this.symm).resolve_left hd0
    simpa [c1, hp] using h2
  · exact hz1 _ (by simp [ht, hs, hi])
  · rwa [← Finset.sum_subset (s₁ := t) (fun p hp => ?_) fun p _ hp => ?_]
    · rcases Finset.mem_insert.1 hp with rfl | hp
      · simp; omega
      · simp only [hs, Finset.mem_product, Finset.mem_range] at hp ⊢; omega
    · rw [hz1 p hp]; simp

/-- Bounding a determinant with one replaced column and one exceptional row. -/
theorem det_bound {m : ℕ} (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (ρ : Fin (m + 1) → ℝ)
    (j : Fin (m + 1)) {K V L K' : ℝ} (hK : 0 ≤ K) (hV : 0 ≤ V) (hL : |ρ j| ≤ L) (hK' : 0 ≤ K')
    (h1 : ∀ r ≠ j, ∀ i, |W r i| ≤ K) (h2 : ∀ i, |W j i| ≤ V) (h3 : ∀ r ≠ j, |ρ r| ≤ K') :
    |(W.updateCol 0 ρ).det| ≤ (m + 1).factorial * (L * K ^ m + K' * (V * K ^ (m - 1))) := by
  have hL0 : 0 ≤ L := (abs_nonneg _).trans hL
  rw [det_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (m + 1)))),
      |Equiv.Perm.sign σ • ∏ i, W.updateCol 0 ρ (σ i) i| ≤
        L * K ^ m + K' * (V * K ^ (m - 1)) := by
    intro σ _
    have hsgn : |Equiv.Perm.sign σ • ∏ i, W.updateCol 0 ρ (σ i) i| =
        |∏ i, W.updateCol 0 ρ (σ i) i| := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsgn, Finset.abs_prod, Fin.prod_univ_succ]
    have hc : ∀ i : Fin m, W.updateCol 0 ρ (σ i.succ) i.succ = W (σ i.succ) i.succ := by
      intro i; simp
    simp only [hc, updateCol_self]
    by_cases h0 : σ 0 = j
    · rw [h0]
      have hp : ∏ i : Fin m, |W (σ i.succ) i.succ| ≤ K ^ m := by
        refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => h1 _ ?_ _).trans
          (by simp)
        intro h; exact Fin.succ_ne_zero i (σ.injective (h.trans h0.symm))
      calc _ ≤ L * K ^ m := by gcongr
        _ ≤ _ := by linarith [show 0 ≤ K' * (V * K ^ (m - 1)) by positivity]
    · obtain ⟨i0, hi0⟩ : ∃ i0 : Fin m, σ i0.succ = j := by
        have : σ.symm j ≠ 0 := fun h => h0 (by rw [← h]; simp)
        obtain ⟨i0, hi0⟩ := Fin.exists_succ_eq.2 this
        exact ⟨i0, by rw [hi0]; simp⟩
      have hp : ∏ i : Fin m, |W (σ i.succ) i.succ| ≤ V * K ^ (m - 1) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0), hi0]
        have h4 : ∏ i ∈ Finset.univ.erase i0, |W (σ i.succ) i.succ| ≤ K ^ (m - 1) := by
          refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i hi => h1 _ ?_ _).trans
            (by simp [Finset.card_erase_of_mem])
          intro h
          exact (Finset.mem_erase.1 hi).1 (Fin.succ_injective _ (σ.injective (h.trans hi0.symm)))
        exact mul_le_mul (h2 _) h4 (Finset.prod_nonneg fun _ _ => abs_nonneg _) hV
      calc _ ≤ K' * (V * K ^ (m - 1)) := mul_le_mul (h3 _ h0) hp
            (Finset.prod_nonneg fun _ _ => abs_nonneg _) hK'
        _ ≤ _ := by linarith [show 0 ≤ L * K ^ m by positivity]
  refine (Finset.sum_le_sum this).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

theorem exists_bound_unitQ (P : ℚ[X]) :
    ∃ B : ℝ, 0 < B ∧ ∀ v : ℝ, 0 ≤ v → v ≤ 1 → |aeval v P| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (P.continuous_aeval.continuousOn)
  exact ⟨max B 1, by positivity, fun v h0 h1 => (hB v ⟨h0, h1⟩).trans (le_max_left _ _)⟩

/-- The truncated series over the rational numbers, for every `a`. -/
theorem exists_series {k : ℕ} (hk : 0 < k) (a n : ℕ) :
    ∃ S : ℚ[X], S.coeff 0 = 1 ∧ X ^ (n + 1) ∣ S ^ k - (1 + C (a : ℚ) * X) ∧
      ∃ B : ℝ, 0 < B ∧ ∀ q : ℝ, B ≤ q → |aeval q⁻¹ S - radical k a q| ≤ B * (q⁻¹) ^ (n + 1) := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hk)
  have hkQ : (k : ℚ) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hk.ne')
  obtain ⟨S, h0, h1, -⟩ := exists_root_series hk (a := ((k ^ 2 * a : ℕ) : ℤ))
    (by push_cast; exact dvd_mul_right _ _) n
  obtain ⟨B, hB0, hB⟩ := series_approx hk h0 h1
  refine ⟨(S.map (Int.castRingHom ℚ)).comp (C ((k : ℚ) ^ 2)⁻¹ * X), ?_, ?_, B, hB0, fun q hq => ?_⟩
  · rw [coeff_zero_eq_eval_zero, eval_comp]
    simp only [eval_mul, eval_C, eval_X, mul_zero]
    rw [← coeff_zero_eq_eval_zero, coeff_map, h0]; simp
  · obtain ⟨T, hT⟩ := h1
    refine ⟨C (((k : ℚ) ^ 2)⁻¹ ^ (n + 1)) *
      (T.map (Int.castRingHom ℚ)).comp (C ((k : ℚ) ^ 2)⁻¹ * X), ?_⟩
    set φ : ℤ[X] →+* ℚ[X] := (compRingHom (C ((k : ℚ) ^ 2)⁻¹ * X)).comp
      (mapRingHom (Int.castRingHom ℚ)) with hφ
    have hφa : ∀ P : ℤ[X], φ P = (P.map (Int.castRingHom ℚ)).comp (C ((k : ℚ) ^ 2)⁻¹ * X) :=
      fun _ => rfl
    have hφX : φ X = C ((k : ℚ) ^ 2)⁻¹ * X := by rw [hφa, map_X, X_comp]
    have hφC : ∀ z : ℤ, φ (C z) = C ((Int.castRingHom ℚ) z) := fun z => by
      rw [hφa, map_C, C_comp]
    have h2 := congrArg φ hT
    rw [map_sub, map_pow, map_add, map_one, map_mul, map_mul, map_pow, hφX, hφC] at h2
    rw [← hφa, ← hφa]
    have h3 : C ((Int.castRingHom ℚ) ((k ^ 2 * a : ℕ) : ℤ)) * (C ((k : ℚ) ^ 2)⁻¹ * X) =
        C (a : ℚ) * X := by
      have h4 : (Int.castRingHom ℚ) ((k ^ 2 * a : ℕ) : ℤ) = (k : ℚ) ^ 2 * a := by
        rw [eq_intCast]; push_cast; ring
      rw [h4, ← mul_assoc, ← C_mul]; congr 2
      field_simp
    rw [h3] at h2
    rw [h2, mul_pow, C_pow]; ring
  · have hq0 : 0 < q := hB0.trans_le hq
    have h4 := hB (k ^ 2 * q) (hq.trans (le_mul_of_one_le_left hq0.le hkR))
    have h5 : radical k (k ^ 2 * a) (k ^ 2 * q) = radical k a q := by
      unfold radical; congr 2; push_cast; field_simp
    have h6 : aeval q⁻¹ ((S.map (Int.castRingHom ℚ)).comp (C ((k : ℚ) ^ 2)⁻¹ * X)) =
        aeval ((k : ℝ) ^ 2 * q)⁻¹ S := by
      have h7 : aeval q⁻¹ (C ((k : ℚ) ^ 2)⁻¹ * X) = ((k : ℝ) ^ 2 * q)⁻¹ := by
        rw [map_mul, aeval_C, aeval_X, mul_inv]
        congr 1
        rw [eq_ratCast]; push_cast; rfl
      rw [aeval_comp, aeval_mapQ, h7]
    rw [h5] at h4
    rw [h6]
    refine h4.trans ?_
    have : ((k : ℝ) ^ 2 * q)⁻¹ ≤ q⁻¹ := inv_anti₀ hq0 (le_mul_of_one_le_left hq0.le hkR)
    gcongr

/-- One auxiliary form, evaluated at the radical. -/
theorem row_small {m k N a : ℕ} (hmk : m < k) (ha : 0 < a) {j : ℕ} (hj : j ≤ m) :
    ∃ c : ℕ × ℕ → ℤ, c (N, j) ≠ 0 ∧ (∀ i, i ≠ j → c (N, i) = 0) ∧
      ∃ B : ℝ, 0 < B ∧ ∀ q : ℝ, B ≤ q →
        |∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (m + 1),
          (c p : ℝ) * ((1 + a / q) ^ p.1 * radical k a q ^ p.2)| ≤ B * (q⁻¹) ^ ((m + 1) * N) := by
  have hk : 0 < k := by omega
  obtain ⟨S, h0, h1, B1, hB1, h2⟩ := exists_series hk a ((m + 1) * N)
  obtain ⟨c, hc1, hc2, ⟨T, hT⟩⟩ := exists_row hmk (a := (a : ℚ)) (by exact_mod_cast ha.ne') h0 h1 hj
  obtain ⟨B2, hB2, h3⟩ := exists_bound_unitQ T
  obtain ⟨B3, hB3, h4⟩ := exists_bound_unitQ S
  set P := Finset.range (N + 1) ×ˢ Finset.range (m + 1) with hP
  set D : ℝ := max B3 (1 + a) with hD
  have hD1 : 1 ≤ D := le_max_of_le_right (by linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)])
  set E : ℝ := ∑ p ∈ P, |(c p : ℝ)| * ((1 + a) ^ N * (B1 * (m * D ^ m))) with hE
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨c, hc1, hc2, B1 + B2 + E + 1, by positivity, fun q hq => ?_⟩
  have hq1 : 1 ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  have hv0 : 0 ≤ q⁻¹ := by positivity
  have hv1 : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq1
  set s := aeval q⁻¹ S with hs
  set θ := radical k a q with hθ
  have e1 : ∑ p ∈ P, (c p : ℝ) * ((1 + a / q) ^ p.1 * s ^ p.2) =
      (q⁻¹) ^ ((m + 1) * N) * aeval q⁻¹ T := by
    have := congrArg (aeval q⁻¹) hT
    rw [map_mul, map_pow, aeval_X] at this
    rw [← this, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [hs, div_eq_mul_inv]
  have e2 : |∑ p ∈ P, (c p : ℝ) * ((1 + a / q) ^ p.1 * θ ^ p.2) -
      ∑ p ∈ P, (c p : ℝ) * ((1 + a / q) ^ p.1 * s ^ p.2)| ≤ E * (q⁻¹) ^ ((m + 1) * N) := by
    rw [← Finset.sum_sub_distrib, hE, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    simp only [hP, Finset.mem_product, Finset.mem_range] at hp
    rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have f1 : |(1 + a / q) ^ p.1| ≤ (1 + a) ^ N := by
      rw [abs_of_nonneg (by positivity)]
      have : a / q ≤ a := div_le_self (by positivity) hq1
      calc (1 + a / q) ^ p.1 ≤ (1 + a : ℝ) ^ p.1 := by gcongr
        _ ≤ _ := pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]) (by omega)
    have f2 : |θ ^ p.2 - s ^ p.2| ≤ B1 * (m * D ^ m) * (q⁻¹) ^ ((m + 1) * N) := by
      refine (abs_pow_sub_pow_le θ s p.2).trans ?_
      have g1 : |θ - s| ≤ B1 * (q⁻¹) ^ ((m + 1) * N) := by
        rw [abs_sub_comm]
        refine (h2 q (by linarith)).trans ?_
        rw [pow_succ]
        have : (q⁻¹) ^ ((m + 1) * N) * q⁻¹ ≤ (q⁻¹) ^ ((m + 1) * N) :=
          mul_le_of_le_one_right (by positivity) hv1
        gcongr
      have g2 : max |θ| |s| ≤ D := by
        refine max_le ?_ ((h4 _ hv0 hv1).trans (le_max_left _ _))
        rw [abs_of_nonneg (zero_le_one.trans (one_le_radical a hq0))]
        exact (radical_le hk a hq1).trans (le_max_right _ _)
      have g3 : max |θ| |s| ^ (p.2 - 1) ≤ D ^ m :=
        (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) g2 _).trans
          (pow_le_pow_right₀ hD1 (by omega))
      have g4 : (p.2 : ℝ) ≤ m := by exact_mod_cast (by omega : p.2 ≤ m)
      calc _ ≤ B1 * (q⁻¹) ^ ((m + 1) * N) * m * D ^ m := by gcongr
        _ = _ := by ring
    exact mul_le_mul f1 f2 (abs_nonneg _) (by positivity)
  have e3 : |∑ p ∈ P, (c p : ℝ) * ((1 + a / q) ^ p.1 * s ^ p.2)| ≤ B2 * (q⁻¹) ^ ((m + 1) * N) := by
    rw [e1, abs_mul, abs_of_nonneg (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (h3 _ hv0 hv1) (by positivity)
  have e4 := abs_add_le (∑ p ∈ P, (c p : ℝ) * ((1 + a / q) ^ p.1 * θ ^ p.2) -
      ∑ p ∈ P, (c p : ℝ) * ((1 + a / q) ^ p.1 * s ^ p.2))
      (∑ p ∈ P, (c p : ℝ) * ((1 + a / q) ^ p.1 * s ^ p.2))
  rw [sub_add_cancel] at e4
  have : 0 ≤ (q⁻¹) ^ ((m + 1) * N) := by positivity
  nlinarith

/-- **Estimate (3) of the all-degree text.** For `0 < m < k`, `a ≥ 1` and `N`, there is a constant
`C` such that for all integers `q ≥ C`, with `θ = (1 + a/q)^(1/k)`, every nonzero integer vector `v`
with entries at most `V` satisfies `1 ≤ C (q^(mN) |∑ v_i θ^i| + V q^(-N))`. -/
theorem radical_form_lower {m k a : ℕ} (hm : 0 < m) (hmk : m < k) (ha : 0 < a) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, C ≤ q → ∀ v : Fin (m + 1) → ℤ, v ≠ 0 →
      ∀ V : ℝ, (∀ i, |(v i : ℝ)| ≤ V) →
        1 ≤ C * ((q : ℝ) ^ (m * N) * |∑ i, (v i : ℝ) * radical k a q ^ (i : ℕ)| +
          V * ((q : ℝ)⁻¹) ^ N) := by
  classical
  choose! c hc1 hc2 B hB0 hB using fun (j : ℕ) (hj : j ≤ m) => row_small (N := N) hmk ha hj
  -- the auxiliary matrix, as polynomials in `q`
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ[X] := fun j i =>
    ∑ l ∈ Finset.range (N + 1), C (c j (l, i)) * ((X + C (a : ℤ)) ^ l * X ^ (N - l))
  have hU0 : U.det ≠ 0 := by
    intro h
    have h1 : (U.map (eval 0)).det = 0 := by
      have := RingHom.map_det (evalRingHom (0 : ℤ)) U
      rw [h, map_zero] at this
      exact this.symm
    have h2 : U.map (eval 0) = Matrix.diagonal fun j : Fin (m + 1) => c j (N, j) * (a : ℤ) ^ N := by
      ext j i
      rw [Matrix.map_apply, diagonal_apply]
      simp only [U, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_add, eval_X, zero_add]
      rw [Finset.sum_range_succ, Finset.sum_eq_zero fun l hl => ?_]
      · by_cases hij : j = i
        · subst hij; simp
        · have := hc2 j (by omega) i (fun h => hij (Fin.ext h.symm))
          simp [hij, this]
      · have : N - l ≠ 0 := by simp at hl; omega
        rw [zero_pow this]; simp
    rw [h2, det_diagonal, Finset.prod_eq_zero_iff] at h1
    obtain ⟨j, -, hj⟩ := h1
    rcases mul_eq_zero.1 hj with h3 | h3
    · exact hc1 j (by omega) h3
    · exact pow_ne_zero _ (by exact_mod_cast ha.ne') h3
  -- it is nonsingular for large `q`
  obtain ⟨Q0, hQ0⟩ : ∃ Q0 : ℕ, ∀ q : ℕ, Q0 ≤ q → U.det.eval (q : ℤ) ≠ 0 := by
    have hfin : {q : ℕ | U.det.eval (q : ℤ) = 0}.Finite := by
      refine Set.Finite.of_finite_image (f := fun q : ℕ => (q : ℤ))
        ((U.det.rootSet_finite ℤ).subset ?_) (Nat.cast_injective.injOn)
      rintro _ ⟨q, hq, rfl⟩
      exact mem_rootSet.2 ⟨hU0, by simpa using hq⟩
    obtain ⟨Q, hQ⟩ := hfin.bddAbove
    exact ⟨Q + 1, fun q hq h => by have := hQ (show q ∈ _ from h); omega⟩
  -- constants
  set B' : ℝ := ∑ j ∈ Finset.range (m + 1), B j with hB'
  have hBj : ∀ j ≤ m, B j ≤ B' := fun j hj =>
    Finset.single_le_sum (f := B) (fun i hi => (hB0 i (by simp at hi; omega)).le) (by simp; omega)
  have hB'0 : 0 < B' := (hB0 0 (by omega)).trans_le (hBj 0 (by omega))
  set G : ℝ := ∑ j ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (N + 1),
    |(c j (l, i) : ℝ)| * (1 + a) ^ N with hG
  have hG0 : 0 ≤ G := by positivity
  have hGji : ∀ j ≤ m, ∀ i ≤ m, ∑ l ∈ Finset.range (N + 1), |(c j (l, i) : ℝ)| * (1 + a) ^ N ≤ G := by
    intro j hj i hi
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => ∑ i ∈ Finset.range (m + 1),
      ∑ l ∈ Finset.range (N + 1), |(c j (l, i) : ℝ)| * (1 + a) ^ N) (fun _ _ => by positivity)
      (by simp; omega : j ∈ Finset.range (m + 1)))
    exact Finset.single_le_sum (f := fun i => ∑ l ∈ Finset.range (N + 1),
      |(c j (l, i) : ℝ)| * (1 + a) ^ N) (fun _ _ => by positivity)
      (by simp; omega : i ∈ Finset.range (m + 1))
  set F : ℝ := (m + 1).factorial * (G ^ m + B' * G ^ (m - 1)) with hF
  have hF0 : 0 ≤ F := by positivity
  refine ⟨F + B' + Q0 + 1, by positivity, fun q hq v hv V hV => ?_⟩
  have hqQ : Q0 ≤ q := by
    have : (Q0 : ℝ) ≤ q := by linarith
    exact_mod_cast this
  have hq1 : (1 : ℝ) ≤ q := by linarith [(Nat.cast_nonneg Q0 : (0 : ℝ) ≤ Q0)]
  have hq0 : (0 : ℝ) < q := by linarith
  have hV0 : 0 ≤ V := (abs_nonneg _).trans (hV 0)
  set θ := radical k a q with hθ
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := U.map (eval (q : ℤ))
  have hMdet : M.det ≠ 0 := by
    have := RingHom.map_det (evalRingHom (q : ℤ)) U
    change U.det.eval (q : ℤ) = M.det at this
    rw [← this]; exact hQ0 q hqQ
  have hMe : ∀ j i, (M j i : ℝ) = (q : ℝ) ^ N *
      ∑ l ∈ Finset.range (N + 1), (c j (l, i) : ℝ) * (1 + a / q) ^ l := by
    intro j i
    have h0 : M j i = eval (q : ℤ) (U j i) := rfl
    rw [h0]
    simp only [U, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_add,
      eval_X]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' : l ≤ N := by simp at hl; omega
    have : (q : ℝ) ^ N = q ^ l * q ^ (N - l) := by rw [← pow_add]; congr 1; omega
    have h2 : (q + a : ℝ) = q * (1 + a / q) := by field_simp
    rw [this, h2, mul_pow]; ring
  -- replace a row
  obtain ⟨j, hj⟩ : ∃ j, (M.updateRow j v).det ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h1 : cramer Mᵀ v = 0 := by
      funext j; rw [cramer_transpose_apply]; exact hcon j
    have h2 := mulVec_cramer Mᵀ v
    rw [h1, mulVec_zero, det_transpose] at h2
    exact hv ((smul_eq_zero.1 h2.symm).resolve_left hMdet)
  set W0 := M.updateRow j v with hW0
  set W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := W0.map (Int.cast : ℤ → ℝ) with hW
  set Θ : Fin (m + 1) → ℝ := fun i => θ ^ (i : ℕ) with hΘ
  have hdet1 : 1 ≤ |W.det| := by
    have : W.det = ((W0.det : ℤ) : ℝ) := (Int.cast_det W0).symm
    rw [this, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hj
  have hrep : (W.updateCol 0 (W *ᵥ Θ)).det = W.det := by
    rw [← cramer_apply, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec,
      one_mulVec]
    simp [hΘ]
  have hWj : ∀ i, W j i = v i := by intro i; simp [hW, hW0]
  have hWr : ∀ r, r ≠ j → ∀ i, W r i = M r i := by intro r hr i; simp [hW, hW0, hr]
  have key := det_bound W (W *ᵥ Θ) j (K := G * q ^ N) (V := V)
    (L := |∑ i, (v i : ℝ) * θ ^ (i : ℕ)|) (K' := B' * ((q : ℝ)⁻¹) ^ (m * N)) (by positivity) hV0
    (by simp [mulVec, dotProduct, hWj, hΘ]) (by positivity)
    (by
      intro r hr i
      rw [hWr r hr, hMe, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ N), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine le_trans ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl => ?_))
        (hGji r (by omega) i (by omega))
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_of_nonneg (by positivity)]
      have h1 : a / q ≤ (a : ℝ) := div_le_self (by positivity) hq1
      calc (1 + a / q : ℝ) ^ l ≤ (1 + a : ℝ) ^ l := by gcongr
        _ ≤ _ := pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)])
            (by simp at hl; omega))
    (fun i => by rw [hWj]; exact hV i)
    (by
      intro r hr
      have h1 : (W *ᵥ Θ) r = q ^ N * ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (m + 1),
          (c r p : ℝ) * ((1 + a / q) ^ p.1 * θ ^ p.2) := by
        simp only [mulVec, dotProduct, hWr r hr, hMe, hΘ]
        rw [Finset.sum_product_right, Finset.mul_sum, Finset.sum_range]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_assoc, Finset.sum_mul]
        congr 1
        exact Finset.sum_congr rfl fun l _ => by ring
      have h2 := hB r (by omega) q ((hBj r (by omega)).trans (by
        linarith [(Nat.cast_nonneg Q0 : (0 : ℝ) ≤ Q0)]))
      rw [h1, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ N)]
      calc _ ≤ (q : ℝ) ^ N * (B r * ((q : ℝ)⁻¹) ^ ((m + 1) * N)) := by gcongr
        _ = B r * ((q : ℝ)⁻¹) ^ (m * N) := by
          rw [add_mul, one_mul, pow_add, inv_pow, inv_pow]; field_simp
        _ ≤ _ := by gcongr; exact hBj r (by omega))
  rw [hrep] at key
  set L := |∑ i, (v i : ℝ) * θ ^ (i : ℕ)| with hL
  have hL0 : 0 ≤ L := abs_nonneg _
  have e1 : (G * (q : ℝ) ^ N) ^ m = G ^ m * q ^ (m * N) := by rw [mul_pow, ← pow_mul, mul_comm N m]
  have e2 : B' * ((q : ℝ)⁻¹) ^ (m * N) * (V * (G * q ^ N) ^ (m - 1)) =
      B' * G ^ (m - 1) * (V * ((q : ℝ)⁻¹) ^ N) := by
    have : m * N = (m - 1) * N + N := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'; simp; ring
    rw [this, pow_add, mul_pow, ← pow_mul, mul_comm N (m - 1), inv_pow, inv_pow]; field_simp
  rw [e1, e2] at key
  refine (hdet1.trans key).trans ?_
  have t1 : 0 ≤ (q : ℝ) ^ (m * N) * L := by positivity
  have t2 : 0 ≤ V * ((q : ℝ)⁻¹) ^ N := by positivity
  have t3 : 0 ≤ G ^ m := by positivity
  have t4 : 0 ≤ B' * G ^ (m - 1) := by positivity
  calc _ ≤ ((m + 1).factorial : ℝ) * ((G ^ m + B' * G ^ (m - 1)) *
        ((q : ℝ) ^ (m * N) * L + V * ((q : ℝ)⁻¹) ^ N)) := by
        gcongr
        nlinarith [mul_nonneg t3 t2, mul_nonneg t4 t1]
    _ = F * ((q : ℝ) ^ (m * N) * L + V * ((q : ℝ)⁻¹) ^ N) := by rw [hF]; ring
    _ ≤ _ := by
      gcongr
      linarith [(Nat.cast_nonneg Q0 : (0 : ℝ) ≤ Q0)]

end

end CantorMahlerKoksma
