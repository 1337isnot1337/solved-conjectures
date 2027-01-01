import Conjectures.PartialCubeProfiles.Local
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! # The expected trace of a finite pattern

A pattern is given by factors `w u ∈ [0,1]`, equal to one off a finite set. The constant `capW` is the
sum over the pattern of `1 - w u` times the mean of the product of the factors at all later times. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PartialCubeProfiles

variable {d : ℕ}

/-- Factors of a pattern on the finite set `K`. -/
structure IsPat (w : Site d → ℝ) (K : Finset (Site d)) : Prop where
  nonneg : ∀ u, 0 ≤ w u
  le_one : ∀ u, w u ≤ 1
  off : ∀ u ∉ K, w u = 1

variable {w : Site d → ℝ} {K : Finset (Site d)}

/-- The product of the factors at the times `0, …, ℓ - 1`, for the walk from `x` and the anchor `z`. -/
def prodW (w : Site d → ℝ) (x : Site d) (ω : Steps d) (ℓ : ℕ) (z : Site d) : ℝ :=
  ∏ t ∈ Finset.range ℓ, w (x + pos ω t - z)

lemma IsPat.prodW_nonneg (h : IsPat w K) (x : Site d) (ω : Steps d) (ℓ : ℕ) (z : Site d) :
    0 ≤ prodW w x ω ℓ z := Finset.prod_nonneg fun _ _ => h.nonneg _
lemma IsPat.prodW_le_one (h : IsPat w K) (x : Site d) (ω : Steps d) (ℓ : ℕ) (z : Site d) :
    prodW w x ω ℓ z ≤ 1 := Finset.prod_le_one₀ (fun _ _ => h.nonneg _) fun _ _ => h.le_one _

lemma dep_prodW (w : Site d → ℝ) (x z : Site d) {ℓ k : ℕ} (h : ℓ ≤ k) :
    Dep k fun ω => prodW w x ω ℓ z := Dep.prod (f := fun t ω => w (x + pos ω t - z)) fun _ ht =>
  (dep_pos ((Finset.mem_range.1 ht).le.trans h)).comp fun y => w (x + y - z)

/-- Splitting one minus a product at the last effective factor. -/
lemma one_sub_prod (a : ℕ → ℝ) (ℓ : ℕ) : 1 - ∏ t ∈ Finset.range ℓ, a t =
    ∑ i ∈ Finset.range ℓ, (1 - a i) * ∏ j ∈ Finset.range (ℓ - 1 - i), a (i + (j + 1)) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    have h1 : ∀ i ∈ Finset.range ℓ, (1 - a i) * ∏ j ∈ Finset.range (ℓ + 1 - 1 - i), a (i + (j + 1)) =
        ((1 - a i) * ∏ j ∈ Finset.range (ℓ - 1 - i), a (i + (j + 1))) * a ℓ := fun i hi => by
      have hi := Finset.mem_range.1 hi
      rw [show ℓ + 1 - 1 - i = (ℓ - 1 - i) + 1 by omega, Finset.prod_range_succ, mul_assoc]
      congr 3; omega
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ← ih]
    simp; ring

lemma IsPat.sum_change (h : IsPat w K) (Λ : Finset (Site d)) {ψ : Site d → ℝ} (hψ : ∀ z ∉ Λ, ψ z = 0)
    (y : Site d) (H : Site d → ℝ) :
    ∑ z ∈ Λ, ψ z * ((1 - w (y - z)) * H (y - z)) = ∑ u ∈ K, ψ (y - u) * ((1 - w u) * H u) := by
  classical
  let F : Site d → ℝ := fun z => ψ z * ((1 - w (y - z)) * H (y - z))
  have h1 : ∑ u ∈ K, ψ (y - u) * ((1 - w u) * H u) = ∑ z ∈ K.image (y - ·), F z := by
    rw [Finset.sum_image fun a _ b _ hab => sub_right_injective hab]
    exact Finset.sum_congr rfl fun u _ => by simp [F]
  have h2 : ∀ S : Finset (Site d), (∀ z ∉ S, F z = 0) → ∑ z ∈ S, F z = ∑ z ∈ Λ ∪ S, F z := fun S hS =>
    Finset.sum_subset Finset.subset_union_right fun z _ hz => hS z hz
  have h3 : ∀ z ∉ K.image (y - ·), F z = 0 := fun z hz => by
    have : y - z ∉ K := fun hk => hz (Finset.mem_image.2 ⟨_, hk, by abel⟩)
    simp [F, h.off _ this]
  rw [h1, h2 _ h3]
  exact Finset.sum_subset Finset.subset_union_left fun z _ hz => by simp [hψ z hz]

section law
variable [NeZero d]

/-- The mean product of the factors at the times `1, …, k`, starting at `u`. -/
noncomputable def fut (w : Site d → ℝ) (k : ℕ) (u : Site d) : ℝ :=
  ∫ ω, ∏ j ∈ Finset.range k, w (u + pos ω (j + 1)) ∂(W d)

/-- The mean product of the factors at all later times. -/
noncomputable def futInf (w : Site d → ℝ) (u : Site d) : ℝ := ⨅ k, fut w k u

/-- The constant of a pattern. -/
noncomputable def capW (w : Site d → ℝ) (K : Finset (Site d)) : ℝ :=
  ∑ u ∈ K, (1 - w u) * futInf w u

omit [NeZero d] in
lemma dep_fut (w : Site d → ℝ) (k : ℕ) (u : Site d) :
    Dep k fun ω => ∏ j ∈ Finset.range k, w (u + pos ω (j + 1)) :=
  Dep.prod (f := fun j ω => w (u + pos ω (j + 1))) fun j hj =>
    (dep_pos (by have := Finset.mem_range.1 hj; omega)).comp fun y => w (u + y)

lemma IsPat.fut_nonneg (h : IsPat w K) (k : ℕ) (u : Site d) : 0 ≤ fut w k u :=
  integral_nonneg fun _ => Finset.prod_nonneg fun _ _ => h.nonneg _

lemma IsPat.fut_anti (h : IsPat w K) (u : Site d) : Antitone fun k => fut w k u :=
  antitone_nat_of_succ_le fun k => by
    refine integral_mono (dep_fut w (k + 1) u).integrable (dep_fut w k u).integrable fun ω => ?_
    beta_reduce
    rw [Finset.prod_range_succ]
    exact mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => h.nonneg _) (h.le_one _)

lemma IsPat.fut_le_one (h : IsPat w K) (k : ℕ) (u : Site d) : fut w k u ≤ 1 :=
  (h.fut_anti u (Nat.zero_le k)).trans (by simp [fut])

lemma IsPat.bdd (h : IsPat w K) (u : Site d) : BddBelow (range fun k => fut w k u) :=
  ⟨0, by rintro _ ⟨k, rfl⟩; exact h.fut_nonneg k u⟩

lemma IsPat.futInf_le (h : IsPat w K) (k : ℕ) (u : Site d) : futInf w u ≤ fut w k u :=
  ciInf_le (h.bdd u) k

lemma IsPat.futInf_nonneg (h : IsPat w K) (u : Site d) : 0 ≤ futInf w u :=
  le_ciInf fun k => h.fut_nonneg k u

lemma IsPat.futInf_le_one (h : IsPat w K) (u : Site d) : futInf w u ≤ 1 :=
  (h.futInf_le 0 u).trans (h.fut_le_one 0 u)

lemma IsPat.tendsto_fut (h : IsPat w K) (u : Site d) :
    Tendsto (fun k => fut w k u) atTop (𝓝 (futInf w u)) :=
  tendsto_atTop_ciInf (h.fut_anti u) (h.bdd u)

lemma IsPat.capW_nonneg (h : IsPat w K) : 0 ≤ capW w K :=
  Finset.sum_nonneg fun u _ => mul_nonneg (by linarith [h.le_one u]) (h.futInf_nonneg u)

/-- The expected weighted trace of a pattern as a sum over the last effective visit. -/
lemma IsPat.expected_trace (h : IsPat w K) (ℓ : ℕ) (Λ : Finset (Site d)) {ψ : Site d → ℝ}
    (hψ : ∀ z ∉ Λ, ψ z = 0) (x : Site d) :
    ∫ ω, ∑ z ∈ Λ, ψ z * (1 - prodW w x ω ℓ z) ∂(W d) =
      ∑ i ∈ Finset.range ℓ, ∑ u ∈ K, (1 - w u) * fut w (ℓ - 1 - i) u *
        ∫ ω, ψ (x + pos ω i - u) ∂(W d) := by
  let P : ℕ → Site d → Steps d → ℝ := fun k u ω => ∏ j ∈ Finset.range k, w (u + pos ω (j + 1))
  have e : ∀ ω, ∑ z ∈ Λ, ψ z * (1 - prodW w x ω ℓ z) = ∑ i ∈ Finset.range ℓ, ∑ u ∈ K,
      ψ (x + pos ω i - u) * ((1 - w u) * P (ℓ - 1 - i) u (shift i ω)) := fun ω => by
    simp only [prodW]
    simp_rw [one_sub_prod, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← h.sum_change Λ hψ (x + pos ω i) fun v => P (ℓ - 1 - i) v (shift i ω)]
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 2
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [pos_add]; congr 1; abel
  simp only [e]
  have hd : ∀ i u, Dep (i + (ℓ - 1 - i)) fun ω : Steps d =>
      ψ (x + pos ω i - u) * ((1 - w u) * P (ℓ - 1 - i) u (shift i ω)) := fun i u =>
    (dep_pos (Nat.le_add_right _ _)).comp2 ((dep_fut w (ℓ - 1 - i) u).shift)
      fun y a => ψ (x + y - u) * ((1 - w u) * a)
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun u _ => (hd i u).integrable]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun u _ => (hd i u).integrable]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [integral_splice (hd i u).integrable i]
  simp only [shift_splice, pos_splice_le le_rfl]
  simp_rw [integral_const_mul]
  rw [integral_mul_const, mul_comm]; rfl

/-- For a long piece, the expected trace of a pattern is the constant of the pattern times the expected
occupation, up to an error that is small compared with the length, uniformly over bounded weights. -/
theorem IsPat.trace_occ (h : IsPat w K) {κ : ℝ} (hκ : 0 < κ) : ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀,
    ∀ (Λ : Finset (Site d)) (ψ : Site d → ℝ), (∀ z ∉ Λ, ψ z = 0) → (∀ z, |ψ z| ≤ 1) → ∀ x : Site d,
      |(∫ ω, ∑ z ∈ Λ, ψ z * (1 - prodW w x ω ℓ z) ∂(W d)) - capW w K * Oc ℓ (fun y => ψ (x + y))| ≤
        κ * ℓ := by
  let A : ℕ → ℝ := fun ℓ => ∑ u ∈ K, ∑ k ∈ Finset.range ℓ, (fut w k u - futInf w u)
  let B : ℝ := ∑ u ∈ K, (n1 (-u) : ℝ) * (6 * d)
  have hA : Tendsto (fun ℓ : ℕ => (ℓ : ℝ)⁻¹ * A ℓ) atTop (𝓝 0) := by
    have h1 : ∀ u ∈ K, Tendsto (fun ℓ : ℕ => (ℓ : ℝ)⁻¹ * ∑ k ∈ Finset.range ℓ, (fut w k u - futInf w u))
        atTop (𝓝 0) := fun u _ => by
      have := (h.tendsto_fut u).sub_const (futInf w u)
      rw [sub_self] at this
      simpa [smul_eq_mul] using this.cesaro_smul
    have h2 := tendsto_finsetSum K h1
    simp only [Finset.sum_const_zero, ← Finset.mul_sum] at h2; exact h2
  have hB : Tendsto (fun ℓ : ℕ => B * (√(ℓ : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      tendsto_natCast_atTop_atTop)).const_mul B
  have hAB := hA.add hB
  rw [add_zero] at hAB
  obtain ⟨ℓ₀, hℓ₀⟩ := eventually_atTop.1 (hAB.eventually_lt_const hκ)
  refine ⟨max ℓ₀ 1, fun ℓ hℓ Λ ψ hψ hψ1 x => ?_⟩
  have hℓ1 : 1 ≤ ℓ := (le_max_right _ _).trans hℓ
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ1
  have h2 := hℓ₀ ℓ ((le_max_left _ _).trans hℓ)
  have hI : ∀ i u, |∫ ω, ψ (x + pos ω i - u) ∂(W d)| ≤ 1 := fun i u =>
    (abs_integral_le_integral_abs).trans ((integral_mono
      (integrable_pos (fun y => |ψ (x + y - u)|) i) (integrable_const 1) fun ω => hψ1 _).trans (by simp))
  have e1 : (∫ ω, ∑ z ∈ Λ, ψ z * (1 - prodW w x ω ℓ z) ∂(W d)) - capW w K * Oc ℓ (fun y => ψ (x + y)) =
      (∑ u ∈ K, ∑ i ∈ Finset.range ℓ, (1 - w u) * (fut w (ℓ - 1 - i) u - futInf w u) *
        ∫ ω, ψ (x + pos ω i - u) ∂(W d)) +
      ∑ u ∈ K, (1 - w u) * futInf w u *
        (Oc ℓ (fun y => ψ (x + (y + -u))) - Oc ℓ (fun y => ψ (x + y))) := by
    rw [h.expected_trace ℓ Λ hψ x, Finset.sum_comm, capW, Finset.sum_mul, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    have : Oc ℓ (fun y => ψ (x + (y + -u))) = ∑ i ∈ Finset.range ℓ, ∫ ω, ψ (x + pos ω i - u) ∂(W d) :=
      Finset.sum_congr rfl fun i _ => by simp only [← sub_eq_add_neg, add_sub_assoc]
    rw [this, mul_sub, ← add_sub_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1]
  have h3 : |∑ u ∈ K, ∑ i ∈ Finset.range ℓ, (1 - w u) * (fut w (ℓ - 1 - i) u - futInf w u) *
        ∫ ω, ψ (x + pos ω i - u) ∂(W d)| ≤ A ℓ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← Finset.sum_range_reflect (fun k => fut w k u - futInf w u)]
    refine Finset.sum_le_sum fun i _ => ?_
    have a1 : 0 ≤ fut w (ℓ - 1 - i) u - futInf w u := sub_nonneg.2 (h.futInf_le _ u)
    have a2 := h.nonneg u; have a3 := h.le_one u
    rw [abs_mul, abs_of_nonneg (mul_nonneg (by linarith) a1)]
    calc _ ≤ (1 - w u) * (fut w (ℓ - 1 - i) u - futInf w u) * 1 :=
          mul_le_mul_of_nonneg_left (hI i u) (mul_nonneg (by linarith) a1)
      _ ≤ _ := by rw [mul_one]; exact mul_le_of_le_one_left a1 (by linarith)
  have h4 : |∑ u ∈ K, (1 - w u) * futInf w u *
        (Oc ℓ (fun y => ψ (x + (y + -u))) - Oc ℓ (fun y => ψ (x + y)))| ≤ B * √ℓ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun u _ => ?_
    have a2 := h.nonneg u; have a3 := h.le_one u
    have a4 := h.futInf_nonneg u; have a5 := h.futInf_le_one u
    have a6 := Oc_shift (-u) hℓ1 (ψ := fun y => ψ (x + y)) (B := 1) fun y => hψ1 _
    rw [abs_mul, abs_of_nonneg (mul_nonneg (by linarith) a4)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (by nlinarith)).trans (a6.trans (le_of_eq ?_))
    ring
  refine (abs_add_le _ _).trans ((add_le_add h3 h4).trans ?_)
  have h5 : √(ℓ : ℝ) * √(ℓ : ℝ) = ℓ := Real.mul_self_sqrt hℓ0.le
  have h6 : 0 < √(ℓ : ℝ) := Real.sqrt_pos.2 hℓ0
  have h7 := (mul_lt_mul_of_pos_right h2 hℓ0).le
  have h8 : ((ℓ : ℝ)⁻¹ * A ℓ + B * (√(ℓ : ℝ))⁻¹) * ℓ = A ℓ + B * √ℓ := by
    rw [add_mul]; congr 1
    · field_simp
    · rw [mul_assoc]; congr 1; rw [inv_mul_eq_div, div_eq_iff h6.ne', h5]
  linarith

end law

end PartialCubeProfiles
