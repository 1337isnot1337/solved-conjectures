import Conjectures.SymmetricProjections.Contradiction

/-!
# The first-order equation has no solution on a simplex

The main result is `simplex_false`. The written proof uses the smoothed second derivatives of the
function at the maximum points; they are the bilinear forms `b i` here.
-/

set_option linter.unusedSectionVars false

open Set
open scoped RealInnerProductSpace

namespace SymmetricProjections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma exists_orth₃ (hE : 4 ≤ Module.finrank ℝ E) (a b c : E) :
    ∃ z : E, z ≠ 0 ∧ ⟪a, z⟫ = 0 ∧ ⟪b, z⟫ = 0 ∧ ⟪c, z⟫ = 0 := by
  let L : E →ₗ[ℝ] ℝ × ℝ × ℝ := (innerSL ℝ a).toLinearMap.prod
    ((innerSL ℝ b).toLinearMap.prod (innerSL ℝ c).toLinearMap)
  have h1 : ¬ Function.Injective L := fun h => by
    have := LinearMap.finrank_le_finrank_of_injective h
    simp only [Module.finrank_prod, Module.finrank_self] at this
    omega
  rw [injective_iff_map_eq_zero] at h1
  push Not at h1
  obtain ⟨z, hz, h0⟩ := h1
  exact ⟨z, h0, congrArg Prod.fst hz, congrArg (fun p => p.2.1) hz, congrArg (fun p => p.2.2) hz⟩

/-- A family of symmetric bilinear forms that is compatible with the group. -/
structure Forms (H : Subgroup (Q E)) (x : ι → E) (b : ι → E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : Prop where
  symm : ∀ i z z', b i z z' = b i z' z
  map : ∀ φ ∈ H, ∀ i j, φ (x i) = x j → ∀ z z', b j (φ z) (φ z') = b i z z'

/-- The equation for a function `ν` on the vertices. -/
def Good (H : Subgroup (Q E)) (u : E) (x : ι → E) (b : ι → E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (κ : ℝ)
    (ν : ι → ℝ) : Prop :=
  ∀ j k, ∃ M : E →L[ℝ] E, Skew M u ∧ ∀ i, i ≠ j → i ≠ k → ∀ φ ∈ H, φ (x i) = x i → ∀ z,
    b i (M (x i)) (φ z) + κ * ⟪(ν i - ν j) • x j - (ν i - ν k) • x k, φ z⟫ =
      b i (M (x i)) z + κ * ⟪(ν i - ν j) • x j - (ν i - ν k) • x k, z⟫

namespace Simplex

variable {H : Subgroup (Q E)} {u : E} {x : ι → E} {s : ℝ} (hS : Simplex H u x s) (hH : Irr H u)
  {b : ι → E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hb : Forms H x b) {κ : ℝ}
include hS hH hb

/-- The functions that satisfy the equation are all functions, as soon as one nonconstant function
satisfies it. -/
lemma all_good {ν₀ : ι → ℝ} (h0 : Good H u x b κ ν₀) (hν₀ : ∃ i j, ν₀ i ≠ ν₀ j) (ν : ι → ℝ) :
    Good H u x b κ ν := by
  have add : ∀ ν₁ ν₂, Good H u x b κ ν₁ → Good H u x b κ ν₂ → Good H u x b κ (ν₁ + ν₂) := by
    intro ν₁ ν₂ h1 h2 j k
    obtain ⟨M₁, hM₁, e1⟩ := h1 j k
    obtain ⟨M₂, hM₂, e2⟩ := h2 j k
    refine ⟨M₁ + M₂, ⟨fun a c => ?_, ?_⟩, fun i hij hik φ hφ hi z => ?_⟩
    · rw [add_apply, add_apply, inner_add_left, inner_add_right, hM₁.skew, hM₂.skew]; ring
    · rw [add_apply, hM₁.zero, hM₂.zero, add_zero]
    · have a1 := e1 i hij hik φ hφ hi z
      have a2 := e2 i hij hik φ hφ hi z
      simp only [add_apply, Pi.add_apply, map_add, LinearMap.add_apply, inner_sub_left,
        inner_smul_left, conj_trivial] at a1 a2 ⊢
      linarith
  have smul : ∀ (c : ℝ) ν₁, Good H u x b κ ν₁ → Good H u x b κ (c • ν₁) := by
    intro c ν₁ h1 j k
    obtain ⟨M₁, hM₁, e1⟩ := h1 j k
    refine ⟨c • M₁, ⟨fun a c' => ?_, ?_⟩, fun i hij hik φ hφ hi z => ?_⟩
    · rw [smul_apply, smul_apply, inner_smul_left, inner_smul_right, hM₁.skew, conj_trivial]; ring
    · rw [smul_apply, hM₁.zero, smul_zero]
    · have a1 := congrArg (c * ·) (e1 i hij hik φ hφ hi z)
      simp only [smul_apply, Pi.smul_apply, map_smul, LinearMap.smul_apply, inner_sub_left,
        inner_smul_left, conj_trivial, smul_eq_mul] at a1 ⊢
      linarith
  have const : ∀ c : ℝ, Good H u x b κ fun _ => c := by
    intro c j k
    exact ⟨0, ⟨by simp, by simp⟩, by simp⟩
  have perm : ∀ φ ∈ H, ∀ σ : Equiv.Perm ι, (∀ i, φ (x i) = x (σ i)) → ∀ ν₁,
      Good H u x b κ ν₁ → Good H u x b κ (ν₁ ∘ σ) := by
    intro φ hφ σ hσ ν₁ h1 j k
    obtain ⟨M', hM', e1⟩ := h1 (σ j) (σ k)
    refine ⟨((φ⁻¹ : Q E) : E →L[ℝ] E) ∘L M' ∘L (φ : E →L[ℝ] E), ⟨fun a c => ?_, ?_⟩,
      fun i hij hik ψ hψ hi z => ?_⟩
    · simp only [ContinuousLinearMap.comp_apply]
      rw [Q_inner_left, inv_inv, hM'.skew, ← Q_inner_left]
    · simp only [ContinuousLinearMap.comp_apply]
      rw [hH.fix φ hφ, hM'.zero, map_zero]
    · have tr : ∀ y, b i (φ⁻¹ (M' (φ (x i)))) y +
          κ * ⟪(ν₁ (σ i) - ν₁ (σ j)) • x j - (ν₁ (σ i) - ν₁ (σ k)) • x k, y⟫ =
          b (σ i) (M' (x (σ i))) (φ y) + κ * ⟪(ν₁ (σ i) - ν₁ (σ j)) • x (σ j) -
            (ν₁ (σ i) - ν₁ (σ k)) • x (σ k), φ y⟫ := by
        intro y
        rw [← hb.map φ hφ i (σ i) (hσ i), Q_apply_inv, hσ, ← hσ j, ← hσ k, ← map_smul, ← map_smul,
          ← map_sub, Q_inner]
      simp only [ContinuousLinearMap.comp_apply, Function.comp_apply]
      rw [tr, tr]
      have h2 := e1 (σ i) (σ.injective.ne hij) (σ.injective.ne hik) (φ * ψ * φ⁻¹)
        (H.mul_mem (H.mul_mem hφ hψ) (H.inv_mem hφ))
        (by rw [Q_mul, Q_mul, ← hσ, Q_inv_apply, hi]) (φ z)
      rwa [Q_mul, Q_mul, Q_inv_apply] at h2
  have hs : (1 - s) ≠ 0 := by linarith [hS.lt]
  -- the functions given by vectors of `u^⊥`
  let W : Submodule ℝ E :=
    { carrier := {p | ⟪u, p⟫ = 0 ∧ Good H u x b κ fun i => ⟪p, x i⟫}
      zero_mem' := ⟨inner_zero_right _, by simpa using const 0⟩
      add_mem' := fun {p p'} hp hp' => ⟨by rw [inner_add_right, hp.1, hp'.1, add_zero], by
        have := add _ _ hp.2 hp'.2
        simp_rw [inner_add_left]; exact this⟩
      smul_mem' := fun c p hp => ⟨by rw [inner_smul_right, hp.1, mul_zero], by
        have := smul c _ hp.2
        simp_rw [inner_smul_left, conj_trivial]; exact this⟩ }
  have hW : ∀ φ ∈ H, ∀ p ∈ W, φ p ∈ W := by
    rintro φ hφ p ⟨hp, h1⟩
    refine ⟨by rw [inner_inv_fix (hH.fix φ hφ), hp], ?_⟩
    obtain ⟨σ, hσ⟩ := hS.act _ (H.inv_mem hφ)
    have h2 := perm _ (H.inv_mem hφ) σ hσ _ h1
    simp_rw [Q_inner_left, hσ]; exact h2
  have dec : ∀ μ : ι → ℝ, μ = ((1 - s)⁻¹ • fun i => ⟪∑ l, μ l • x l, x i⟫) +
      fun _ => -((1 - s)⁻¹ * (s * ∑ l, μ l)) := by
    intro μ
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hS.inner_comb]; field_simp; ring
  rcases hH.irr W (fun p hp => hp.1) hW with h1 | h1
  · obtain ⟨i, j, hij⟩ := hν₀
    have h2 : (∑ l, ν₀ l • x l) ∈ W := by
      refine ⟨hS.comb_orth _, ?_⟩
      have h3 := add _ _ (smul (1 - s) _ h0) (const (s * ∑ l, ν₀ l))
      convert h3 using 1
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hS.inner_comb]; ring
    rw [h1, Submodule.mem_bot] at h2
    have h3 := dec ν₀
    rw [h2] at h3
    refine absurd ?_ hij
    rw [h3]; simp
  · rw [dec ν]
    exact add _ _ (smul _ _ (h1 _ (hS.comb_orth ν)).2) (const _)

end Simplex

/-- The vector with the coefficients `ε i`. -/
noncomputable def svec (x : ι → E) (ε : ι → ι → ℝ) (i : ι) : E := ∑ l, ε i l • x l

/-- The vectors on which the forms are used. -/
structure TT (u : E) (x : ι → E) (ε : ι → ι → ℝ) (i : ι) (z : E) : Prop where
  hu : ⟪u, z⟫ = 0
  hx : ⟪x i, z⟫ = 0
  hs : ⟪svec x ε i, z⟫ = 0

omit [DecidableEq ι] [FiniteDimensional ℝ E] in
lemma TT.comb {u : E} {x : ι → E} {ε : ι → ι → ℝ} {i : ι} {z z' : E} (h : TT u x ε i z)
    (h' : TT u x ε i z') (c c' : ℝ) : TT u x ε i (c • z + c' • z') := by
  constructor <;> simp only [inner_add_right, inner_smul_right, h.hu, h'.hu, h.hx, h'.hx, h.hs,
    h'.hs, mul_zero, add_zero]

namespace Simplex

variable {H : Subgroup (Q E)} {u : E} {x : ι → E} {s : ℝ} (hS : Simplex H u x s)
  {ε : ι → ι → ℝ} (hε : Pairs H x ε)
include hS hε

lemma eps_row (i : ι) : ∑ l, ε i l = 0 :=
  row_sum hε.anti (fun i j => by
    obtain ⟨φ, hφ, h1⟩ := hS.trans i j
    obtain ⟨σ, hσ⟩ := hS.act φ hφ
    have h2 : σ i = j := hS.inj (by rw [← hσ, h1])
    exact ⟨σ, h2, fun l => by rw [← h2]; exact hε.inv φ hφ σ hσ i l⟩) i

lemma svec_inner (i l : ι) : ⟪svec x ε i, x l⟫ = (1 - s) * ε i l := by
  rw [svec, hS.inner_comb, hS.eps_row hε]; ring

lemma svec_map {φ : Q E} (hφ : φ ∈ H) {i j : ι} (h : φ (x i) = x j) :
    φ (svec x ε i) = svec x ε j := by
  obtain ⟨σ, hσ⟩ := hS.act φ hφ
  have h2 : σ i = j := hS.inj (by rw [← hσ, h])
  rw [svec, svec, map_sum, ← Equiv.sum_comp σ (fun l => ε j l • x l)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, hσ, ← h2, hε.inv φ hφ σ hσ]

lemma TT_map (hH : Irr H u) {φ : Q E} (hφ : φ ∈ H) {i j : ι} (h : φ (x i) = x j) {z : E}
    (hz : TT u x ε i z) : TT u x ε j (φ z) :=
  ⟨by rw [inner_inv_fix (hH.fix φ hφ), hz.hu], by rw [← h, Q_inner, hz.hx],
    by rw [← hS.svec_map hε hφ h, Q_inner, hz.hs]⟩

/-- A linear function that is invariant under the stabilizer of a vertex vanishes on `TT`. -/
lemma inv_zero {i : ι} (L : E →ₗ[ℝ] ℝ) (hL : ∀ φ ∈ H, φ (x i) = x i → ∀ z, L (φ z) = L z)
    {z : E} (hz : TT u x ε i z) : L z = 0 := by
  obtain ⟨A, B, hAB⟩ : ∃ A B : ℝ, ∀ l, l ≠ i → L (x l) = A + B * ε i l := by
    have h1 : ∀ j l, j ≠ i → l ≠ i → ε i j = ε i l → L (x j) = L (x l) := by
      intro j l hj hl h
      obtain ⟨φ, hφ, h2, h3⟩ := hε.trans i j l hj.symm hl.symm h
      rw [← h3, hL φ hφ h2]
    have h2 : ∀ t : ℝ, ∃ c : ℝ, ∀ l, l ≠ i → ε i l = t → L (x l) = c := by
      intro t
      by_cases h : ∃ j, j ≠ i ∧ ε i j = t
      · obtain ⟨j, hj, h3⟩ := h
        exact ⟨L (x j), fun l hl h4 => h1 l j hl hj (h4.trans h3.symm)⟩
      · push Not at h
        exact ⟨0, fun l hl h4 => absurd h4 (h l hl)⟩
    choose F hF using h2
    rcases hε.alt with h | h
    · exact ⟨F 0, 0, fun l hl => by rw [hF 0 l hl (h i l)]; ring⟩
    · refine ⟨(F 1 + F (-1)) / 2, (F 1 - F (-1)) / 2, fun l hl => ?_⟩
      rcases h.val i l hl.symm with h3 | h3 <;> rw [hF _ l hl h3, h3] <;> ring
  rw [hS.frame hz.hu, map_smul, map_sum]
  have h3 : ∀ l, L (⟪x l, z⟫ • x l) = A * ⟪x l, z⟫ + B * (ε i l * ⟪x l, z⟫) := by
    intro l
    rw [map_smul, smul_eq_mul]
    rcases eq_or_ne l i with rfl | hl
    · rw [hz.hx]; ring
    · rw [hAB l hl]; ring
  have h4 : ∑ l, ε i l * ⟪x l, z⟫ = 0 := by
    have := hz.hs
    rw [svec, sum_inner] at this
    simpa only [inner_smul_left, conj_trivial] using this
  simp_rw [h3]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h4, hS.sum_inner_zero]
  simp

variable (hH : Irr H u) {b : ι → E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hb : Forms H x b) {κ : ℝ}
include hH hb

lemma b_svec {i : ι} {z : E} (hz : TT u x ε i z) : b i (svec x ε i) z = 0 := by
  refine hS.inv_zero hε (b i (svec x ε i)) (fun φ hφ h z => ?_) hz
  nth_rw 1 [← hS.svec_map hε hφ h]
  exact hb.map φ hφ i i h _ _

/-- The `TT` component of the image of a vertex. -/
lemma exists_comp {ν : ι → ℝ} {j k : ι} {M : E →L[ℝ] E} (hM : Skew M u)
    (h : ∀ i, i ≠ j → i ≠ k → ∀ φ ∈ H, φ (x i) = x i → ∀ z,
      b i (M (x i)) (φ z) + κ * ⟪(ν i - ν j) • x j - (ν i - ν k) • x k, φ z⟫ =
        b i (M (x i)) z + κ * ⟪(ν i - ν j) • x j - (ν i - ν k) • x k, z⟫) (i : ι) :
    ∃ (a : ℝ) (z : E), TT u x ε i z ∧ M (x i) = a • svec x ε i + z ∧ (i ≠ j → i ≠ k →
      ∀ z', TT u x ε i z' → b i z z' =
        -(κ * ⟪(ν i - ν j) • x j - (ν i - ν k) • x k, z'⟫)) := by
  set t := svec x ε i with ht
  set a := ⟪t, M (x i)⟫ / ‖t‖ ^ 2 with ha
  have hε0 : ε i i = 0 := by linarith [hε.anti i i]
  refine ⟨a, M (x i) - a • t, ⟨?_, ?_, ?_⟩, by abel, fun hij hik z' hz' => ?_⟩
  · rw [inner_sub_right, hM.orth, inner_smul_right, ht, svec, hS.comb_orth]; ring
  · rw [inner_sub_right, hM.self, inner_smul_right, real_inner_comm, ht, hS.svec_inner hε, hε0]
    ring
  · rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, ha]
    rcases eq_or_ne t 0 with h0 | h0
    · rw [← ht, h0]; simp
    · have := norm_ne_zero_iff.2 h0
      field_simp; ring
  · have h1 := hS.inv_zero hε (b i (M (x i)) +
      κ • (innerSL ℝ ((ν i - ν j) • x j - (ν i - ν k) • x k)).toLinearMap)
      (fun φ hφ h2 z => h i hij hik φ hφ h2 z) hz'
    have h2 : b i (M (x i)) z' + κ * ⟪(ν i - ν j) • x j - (ν i - ν k) • x k, z'⟫ = 0 := h1
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hS.b_svec hε hH hb hz']
    simp only [smul_eq_mul, mul_zero, sub_zero]
    linarith

/-- The contradiction for a simplex on which all functions satisfy the equation. -/
theorem good_false (hE : 4 ≤ Module.finrank ℝ E) (hκ : 0 < κ)
    (hgood : ∀ ν, Good H u x b κ ν) : False := by
  -- the vectors that represent the vertices
  have ex : ∀ i j, ∃ z, TT u x ε i z ∧
      (i ≠ j → ∀ z', TT u x ε i z' → b i z z' = κ * ⟪x j, z'⟫) ∧ (i = j → z = 0) := by
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · exact ⟨0, ⟨inner_zero_right _, inner_zero_right _, inner_zero_right _⟩,
        fun h => absurd rfl h, fun _ => rfl⟩
    obtain ⟨k, hki, hkj⟩ : ∃ k, k ≠ i ∧ k ≠ j := by
      have := hS.card
      obtain ⟨k, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {i, j}) (t := Finset.univ)
        (lt_of_le_of_lt Finset.card_le_two (by rw [Finset.card_univ]; omega))
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      exact ⟨k, hk.2⟩
    obtain ⟨M, hM, h1⟩ := hgood (Pi.single j 1) j k
    obtain ⟨a, z, hz, -, h2⟩ := hS.exists_comp hε hH hb hM h1 i
    refine ⟨z, hz, fun _ z' hz' => ?_, fun h => absurd h hij⟩
    rw [h2 hij hki.symm z' hz']
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hkj, sub_zero,
      zero_smul, zero_sub, inner_smul_left, conj_trivial]
    ring
  choose Z hZ1 hZ2 hZ3 using ex
  have uniq : ∀ i z, TT u x ε i z → (∀ z', TT u x ε i z' → b i z z' = 0) → z = 0 := by
    intro i z hz h
    refine hS.span z hz.hu fun j => ?_
    rcases eq_or_ne i j with rfl | hij
    · exact hz.hx
    · have h1 := hZ2 i j hij z hz
      rw [hb.symm, h _ (hZ1 i j)] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_left hκ.ne'
  have uniq' : ∀ i z z₁, TT u x ε i z → TT u x ε i z₁ →
      (∀ z', TT u x ε i z' → b i z z' = b i z₁ z') → z = z₁ := by
    intro i z z₁ h1 h2 h
    rw [← sub_eq_zero]
    refine uniq i _ (by simpa [sub_eq_add_neg] using h1.comb h2 1 (-1)) fun z' hz' => ?_
    rw [map_sub, LinearMap.sub_apply, h z' hz', sub_self]
  have hs : (1 - s) ≠ 0 := by linarith [hS.lt]
  have hcoeff : Coeff ε fun i j l => ⟪Z i j, x l⟫ :=
    { anti := hε.anti
      symm := by
        intro i j l
        rcases eq_or_ne i j with rfl | hij
        · rw [hZ3 i i rfl, inner_zero_left, real_inner_comm, (hZ1 i l).hx]
        rcases eq_or_ne i l with rfl | hil
        · rw [hZ3 i i rfl, inner_zero_left, real_inner_comm, (hZ1 i j).hx]
        have h1 := hZ2 i j hij _ (hZ1 i l)
        have h2 := hZ2 i l hil _ (hZ1 i j)
        rw [hb.symm, h2] at h1
        rw [real_inner_comm, real_inner_comm (x j)]
        exact mul_left_cancel₀ hκ.ne' h1
      self := fun i j => by rw [real_inner_comm]; exact (hZ1 i j).hx
      sum := fun i j => by rw [← inner_sum, hS.sum, inner_zero_right]
      esum := fun i j => by
        have h1 := (hZ1 i j).hs
        rw [real_inner_comm, svec, inner_sum] at h1
        simpa only [inner_smul_right] using h1
      inv := by
        intro i i'
        obtain ⟨φ, hφ, h1⟩ := hS.trans i i'
        obtain ⟨σ, hσ⟩ := hS.act φ hφ
        have h2 : σ i = i' := hS.inj (by rw [← hσ, h1])
        refine ⟨σ, h2, fun j l => ⟨?_, by rw [← h2]; exact hε.inv φ hφ σ hσ i j⟩⟩
        have h3 : Z i' (σ j) = φ (Z i j) := by
          rcases eq_or_ne i j with rfl | hij
          · rw [hZ3 _ _ h2.symm, hZ3 _ _ rfl, map_zero]
          refine uniq' i' _ _ (hZ1 _ _) (hS.TT_map hε hH hφ h1 (hZ1 i j)) fun z' hz' => ?_
          have h5 : φ⁻¹ (x i') = x i := by rw [← h1, Q_inv_apply]
          have h4 := hS.TT_map hε hH (H.inv_mem hφ) h5 hz'
          have h6 := hb.map φ hφ i i' h1 (Z i j) (φ⁻¹ z')
          rw [Q_apply_inv] at h6
          rw [h6, hZ2 i j hij _ h4, hZ2 i' (σ j) (by rw [← h2]; exact σ.injective.ne hij) _ hz',
            ← hσ, Q_inner_left]
        change ⟪Z i' (σ j), x (σ l)⟫ = ⟪Z i j, x l⟫
        rw [h3, ← hσ l, Q_inner]
      eqs := by
        intro ν j k
        obtain ⟨M, hM, h1⟩ := hgood ν j k
        choose a z hz hMz h2 using hS.exists_comp hε hH hb hM h1
        have h3 : ∀ i, i ≠ j → i ≠ k → z i = -(ν i - ν j) • Z i j + (ν i - ν k) • Z i k := by
          intro i hij hik
          refine uniq' i _ _ (hz i) ((hZ1 i j).comb (hZ1 i k) _ _) fun z' hz' => ?_
          rw [h2 i hij hik z' hz', map_add, map_smul, map_smul, LinearMap.add_apply,
            LinearMap.smul_apply, LinearMap.smul_apply, hZ2 i j hij z' hz', hZ2 i k hik z' hz',
            inner_sub_left, inner_smul_left, inner_smul_left]
          simp only [conj_trivial, smul_eq_mul]; ring
        have h4 : ∀ i l, i ≠ j → i ≠ k → ⟪M (x i), x l⟫ = ε i l * ((1 - s) * a i) -
            (ν i - ν j) * ⟪Z i j, x l⟫ + (ν i - ν k) * ⟪Z i k, x l⟫ := by
          intro i l hij hik
          rw [hMz, h3 i hij hik, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
            inner_smul_left, hS.svec_inner hε]
          simp only [conj_trivial]; ring
        refine ⟨fun i => (1 - s) * a i, fun i l _ hij hik hlj hlk => ?_⟩
        rw [← h4 i l hij hik, ← h4 l i hlj hlk, hM.skew, real_inner_comm (M (x l)) (x i)]
        ring }
  have hzero : ∀ i j l, ⟪Z i j, x l⟫ = 0 := by
    rcases hε.alt with h | h
    · exact hcoeff.zero_of_zero hS.card h
    · exact hcoeff.zero_of_tour h
  -- a nonzero vector that is orthogonal to all vertices
  have i : ι := Classical.choice (Fintype.card_pos_iff.1 (by have := hS.card; omega))
  obtain ⟨z, hz0, h1, h2, h3⟩ := exists_orth₃ hE u (x i) (svec x ε i)
  refine hz0 (hS.span z h1 fun j => ?_)
  rcases eq_or_ne i j with rfl | hij
  · exact h2
  have h4 := hZ2 i j hij z ⟨h1, h2, h3⟩
  have h5 : Z i j = 0 := hS.span _ (hZ1 i j).hu fun l => by rw [real_inner_comm]; exact hzero i j l
  rw [h5, map_zero, LinearMap.zero_apply] at h4
  exact (mul_eq_zero.1 h4.symm).resolve_left hκ.ne'

end Simplex

/-- A simplex with the smoothed first-order equation does not exist. -/
theorem simplex_false (hE : 4 ≤ Module.finrank ℝ E) {H : Subgroup (Q E)} {u : E} {x : ι → E}
    {s : ℝ} (hS : Simplex H u x s) (hH : Irr H u) {b : ι → E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hb : Forms H x b)
    {κ : ℝ} (hκ : 0 < κ) {N : ι → ℝ} {C : E →L[ℝ] E} {w : E} (hw : w ≠ 0)
    (hN : ∀ i, N i • x i + C (x i) = w)
    (h : ∀ v, ⟪u, v⟫ = 0 → ∃ M : E →L[ℝ] E, Skew M u ∧ ∀ i, ⟪x i, v⟫ = 0 →
      ∀ φ ∈ H, φ (x i) = x i → ∀ z,
        b i (M (x i)) (φ z) + κ * ⟪N i • v + C v, φ z⟫ =
          b i (M (x i)) z + κ * ⟪N i • v + C v, z⟫) : False := by
  obtain ⟨ε, hε⟩ := hS.exists_pairs hH (by omega)
  refine hS.good_false hε hH hb hE hκ (hS.all_good hH hb (ν₀ := N) ?_ ?_)
  · intro j k
    obtain ⟨M, hM, h1⟩ := h (x j - x k) (by rw [inner_sub_right, hS.orth, hS.orth, sub_zero])
    refine ⟨M, hM, fun i hij hik φ hφ hi z => ?_⟩
    have e : N i • (x j - x k) + C (x j - x k) =
        (N i - N j) • x j - (N i - N k) • x k := by
      rw [map_sub, eq_sub_of_add_eq' (hN j), eq_sub_of_add_eq' (hN k), smul_sub, sub_smul, sub_smul]
      abel
    have h2 := h1 i (by rw [inner_sub_right, hS.inner i j hij, hS.inner i k hik, sub_self])
      φ hφ hi z
    rwa [e] at h2
  · by_contra! hcon
    have i : ι := Classical.choice (Fintype.card_pos_iff.1 (by have := hS.card; omega))
    have h1 : ∑ j, (N j • x j + C (x j)) = 0 := by
      simp_rw [hcon _ i]
      rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← map_sum, hS.sum, smul_zero, map_zero,
        add_zero]
    simp_rw [hN] at h1
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ] at h1
    refine hw ((smul_eq_zero.1 h1).resolve_left ?_)
    have := hS.card
    exact Nat.cast_ne_zero.2 (by omega)

end SymmetricProjections
