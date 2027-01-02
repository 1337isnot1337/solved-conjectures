import Conjectures.SudakovDegenerateRamsey.CoreLemma
import Conjectures.SudakovDegenerateRamsey.Host
import Mathlib.Data.Fin.Tuple.Basic

/-!
# The scores of the vertices outside the core

The risk of a set of images measures both the defect in the host sets of the core and the failure in
a prepared layer. The score of a vertex is the sum, over the possible numbers of missing neighbours,
of the mean risk for uniform completions. A suitable outcome of the core law has a small total score.
-/

namespace SudakovDegenerateRamsey

open Finset SimpleGraph

open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false

universe u v

variable {V : Type u} [Fintype V]

/-- The risk of the set `Y` of images of neighbours: the `e`-th power of the defect of `Y` in `A`, if
`Y` lies in `O`, plus the indicator that `Y` lies in `L` and has fewer than `τ |B|` common
neighbours in `B`. -/
def risk (K : SimpleGraph V) (O A L B : Finset V) (θ τ : ℝ) (e : ℕ) (Y : Finset V) : ℝ :=
  (if Y ⊆ O then defect θ #(com K Y A) ^ e else 0) +
    if Y ⊆ L ∧ (#(com K Y B) : ℝ) < τ * #B then 1 else 0

lemma risk_nonneg {K : SimpleGraph V} {O A L B : Finset V} {θ τ : ℝ} (hθ : 0 ≤ θ) (e : ℕ)
    (Y : Finset V) : 0 ≤ risk K O A L B θ τ e Y := by
  refine add_nonneg ?_ ?_
  · split_ifs
    · exact pow_nonneg (defect_nonneg hθ _) _
    · exact le_rfl
  · split_ifs <;> norm_num

/-- The sum of the mean risks when up to `m` uniform elements of `S` are added to `Y`. -/
def total (F : Finset V → ℝ) (S : Finset V) (m : ℕ) (Y : Finset V) : ℝ :=
  ∑ ℓ ∈ range (m + 1), pavg (fun _ : Fin ℓ => S) fun z => F (Y ∪ univ.image z)

/-- The second moment of the risk over all tuples. -/
lemma sum_risk_sq_le {K : SimpleGraph V} {O A L B S : Finset V} {θ τ α η N : ℝ} {D r d : ℕ}
    (hr : r ≤ D) (hd : 1 ≤ d)
    (hA : ∀ y : Fin r → V, (∀ k, y k ∈ O) → (com K (univ.image y) A).Nonempty)
    (hmom : ∑ y ∈ Fintype.piFinset fun _ : Fin r => O,
      defect θ #(com K (univ.image y) A) ^ (192 * d) ≤ α * N ^ r)
    (hfew : Few K B L D τ η N) :
    ∑ y ∈ Fintype.piFinset fun _ : Fin r => S, risk K O A L B θ τ (64 * d) (univ.image y) ^ 2 ≤
      2 * (α + η) * N ^ r := by
  have himg : ∀ (T : Finset V) (y : Fin r → V), univ.image y ⊆ T ↔
      y ∈ Fintype.piFinset fun _ : Fin r => T := fun T y => by
    simp [image_subset_iff, Fintype.mem_piFinset]
  have h1 : ∑ y ∈ Fintype.piFinset fun _ : Fin r => S,
      (if univ.image y ⊆ O then defect θ #(com K (univ.image y) A) ^ (64 * d) else 0) ^ 2 ≤
      α * N ^ r := by
    refine le_trans ?_ hmom
    calc _ ≤ ∑ y : Fin r → V, (if univ.image y ⊆ O then
          defect θ #(com K (univ.image y) A) ^ (64 * d) else 0) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => sq_nonneg _
      _ = ∑ y ∈ Fintype.piFinset fun _ : Fin r => O,
          (defect θ #(com K (univ.image y) A) ^ (64 * d)) ^ 2 := by
          simp only [ite_pow, himg, zero_pow two_ne_zero]
          rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      _ ≤ _ := sum_le_sum fun y hy => by
          rw [← pow_mul]
          exact defect_pow_mono (card_pos.mpr (hA y (Fintype.mem_piFinset.mp hy))) (by omega)
            (by omega)
  have h2 : ∑ y ∈ Fintype.piFinset fun _ : Fin r => S,
      (if univ.image y ⊆ L ∧ (#(com K (univ.image y) B) : ℝ) < τ * #B then (1 : ℝ) else 0) ^ 2 ≤
      η * N ^ r := by
    refine le_trans ?_ (hfew r hr)
    calc _ ≤ ∑ y : Fin r → V, (if univ.image y ⊆ L ∧
          (#(com K (univ.image y) B) : ℝ) < τ * #B then (1 : ℝ) else 0) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => sq_nonneg _
      _ = _ := by
          simp only [ite_pow, himg, zero_pow two_ne_zero, one_pow]
          rw [sum_boole]; congr 2; ext y; simp
  calc _ ≤ ∑ y ∈ Fintype.piFinset fun _ : Fin r => S, (2 *
        (if univ.image y ⊆ O then defect θ #(com K (univ.image y) A) ^ (64 * d) else 0) ^ 2 + 2 *
        (if univ.image y ⊆ L ∧ (#(com K (univ.image y) B) : ℝ) < τ * #B then (1 : ℝ) else 0) ^ 2) := by
        refine sum_le_sum fun y _ => ?_
        unfold risk
        nlinarith [sq_nonneg ((if univ.image y ⊆ O then
          defect θ #(com K (univ.image y) A) ^ (64 * d) else 0) -
          if univ.image y ⊆ L ∧ (#(com K (univ.image y) B) : ℝ) < τ * #B then (1 : ℝ) else 0)]
    _ ≤ _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]; linarith

/-- The second moment of a mean over completions. -/
lemma sum_pavg_sq_le {F : Finset V → ℝ} {U S : Finset V} {ξ e : ℝ} {r ℓ : ℕ} (hξ : 0 < ξ)
    (hUS : U ⊆ S) (hU : U.Nonempty) (hξU : ξ * #S ≤ #U)
    (hF : ∑ y ∈ Fintype.piFinset fun _ : Fin (r + ℓ) => S, F (univ.image y) ^ 2 ≤
      e * (#S : ℝ) ^ (r + ℓ)) :
    (∑ x ∈ Fintype.piFinset fun _ : Fin r => U,
      (pavg (fun _ : Fin ℓ => S) fun z => F (univ.image x ∪ univ.image z)) ^ 2) / (#U : ℝ) ^ r ≤
      ξ⁻¹ ^ r * e := by
  have hS : S.Nonempty := hU.mono hUS
  have hU0 : (0 : ℝ) < #U := by exact_mod_cast card_pos.mpr hU
  have hS0 : (0 : ℝ) < #S := by exact_mod_cast card_pos.mpr hS
  rw [div_le_iff₀ (by positivity)]
  have h1 : ∀ x : Fin r → V, (pavg (fun _ : Fin ℓ => S) fun z =>
      F (univ.image x ∪ univ.image z)) ^ 2 ≤
      (∑ z ∈ Fintype.piFinset fun _ : Fin ℓ => S, F (univ.image x ∪ univ.image z) ^ 2) /
        (#S : ℝ) ^ ℓ := fun x => by
    refine (pavg_sq_le (fun _ => hS) _).trans (le_of_eq ?_)
    rw [Core.pavg_fin, prod_const, card_univ, Fintype.card_fin]
  have h2 : ∑ x ∈ Fintype.piFinset fun _ : Fin r => U, ∑ z ∈ Fintype.piFinset fun _ : Fin ℓ => S,
      F (univ.image x ∪ univ.image z) ^ 2 ≤
      ∑ y ∈ Fintype.piFinset fun _ : Fin (r + ℓ) => S, F (univ.image y) ^ 2 := by
    rw [← sum_product']
    have himg : ∀ p : (Fin r → V) × (Fin ℓ → V),
        univ.image (Fin.append p.1 p.2) = univ.image p.1 ∪ univ.image p.2 := by
      intro p; ext v
      simp only [mem_image, mem_univ, true_and, mem_union]
      constructor
      · rintro ⟨k, rfl⟩
        refine Fin.addCases (fun i => .inl ⟨i, ?_⟩) (fun i => .inr ⟨i, ?_⟩) k
        · rw [Fin.append_left]
        · rw [Fin.append_right]
      · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
        · exact ⟨Fin.castAdd ℓ i, Fin.append_left _ _ _⟩
        · exact ⟨Fin.natAdd r i, Fin.append_right _ _ _⟩
    have hinj : Function.Injective fun p : (Fin r → V) × (Fin ℓ → V) => Fin.append p.1 p.2 := by
      intro p q h
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · have := congr_fun h (Fin.castAdd ℓ i)
        simpa only [Fin.append_left] using this
      · have := congr_fun h (Fin.natAdd r i)
        simpa only [Fin.append_right] using this
    rw [sum_congr rfl fun p _ => by rw [← himg p],
      ← sum_image (f := fun y : Fin (r + ℓ) → V => F (univ.image y) ^ 2) hinj.injOn]
    refine sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun _ _ _ => sq_nonneg _
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
    obtain ⟨hp1, hp2⟩ := mem_product.mp hp
    rw [Fintype.mem_piFinset] at hp1 hp2 ⊢
    intro k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · simp only [Fin.append_left]; exact hUS (hp1 i)
    · simp only [Fin.append_right]; exact hp2 i
  have he : 0 ≤ e := by
    have h3 : 0 ≤ e * (#S : ℝ) ^ (r + ℓ) := (sum_nonneg fun _ _ => sq_nonneg _).trans hF
    exact nonneg_of_mul_nonneg_left h3 (by positivity)
  calc _ ≤ ∑ x ∈ Fintype.piFinset fun _ : Fin r => U, (∑ z ∈ Fintype.piFinset fun _ : Fin ℓ => S,
        F (univ.image x ∪ univ.image z) ^ 2) / (#S : ℝ) ^ ℓ := sum_le_sum fun x _ => h1 x
    _ ≤ e * (#S : ℝ) ^ (r + ℓ) / (#S : ℝ) ^ ℓ := by
        rw [← sum_div]
        exact div_le_div_of_nonneg_right (h2.trans hF) (by positivity)
    _ = e * (#S : ℝ) ^ r := by rw [pow_add]; field_simp
    _ ≤ e * (ξ⁻¹ * #U) ^ r := by
        have : (#S : ℝ) ≤ ξ⁻¹ * #U := by rw [inv_mul_eq_div, le_div_iff₀ hξ]; linarith
        gcongr
    _ = _ := by rw [mul_pow]; ring

/-- **A good outcome of the core law.** If the second moments of the risks over all tuples are at most
`e`, then some outcome has total score at most the number of vertices times
`(8d+1) ξ^(-102d) √e`. -/
theorem CoreLaw.exists_outcome {ι : Type v} [Fintype ι] {W : Type*} {K : SimpleGraph V}
    {H : SimpleGraph ι} {q d : ℕ} {col : ι → Fin q} {U S : Finset V} {A : Fin q → Finset V} {ξ e : ℝ}
    (L : CoreLaw K H col U A ξ d) (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (he : 0 ≤ e) (hUS : U ⊆ S)
    (hU : U.Nonempty) (hξU : ξ * #S ≤ #U) (R : Finset W) (X : W → Finset ι)
    (hX : ∀ v ∈ R, #(X v) ≤ 4 * d) (F : W → Finset V → ℝ) (hF0 : ∀ v ∈ R, ∀ Y, 0 ≤ F v Y)
    (hF : ∀ v ∈ R, ∀ r ≤ 12 * d, ∑ y ∈ Fintype.piFinset fun _ : Fin r => S,
      F v (univ.image y) ^ 2 ≤ e * (#S : ℝ) ^ r) :
    ∃ a, L.μ a ≠ 0 ∧ ∑ v ∈ R, total (F v) S (8 * d) ((X v).image (L.ψ a)) ≤
      #R * ((8 * d + 1) * ((ξ ^ (102 * d))⁻¹ * √e)) := by
  let := L.fintype
  have hmean : ∀ v ∈ R, ∑ a, L.μ a * total (F v) S (8 * d) ((X v).image (L.ψ a)) ≤
      (8 * d + 1) * ((ξ ^ (102 * d))⁻¹ * √e) := by
    intro v hv
    let x : Fin #(X v) ↪ ι := (X v).equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
    have hx : univ.image x = X v := by
      ext w
      simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨k, rfl⟩; exact ((X v).equivFin.symm k).2
      · intro hw; exact ⟨(X v).equivFin ⟨w, hw⟩, by simp [x]⟩
    have h1 : ∀ a, (X v).image (L.ψ a) = univ.image (L.ψ a ∘ x) := fun a => by
      rw [← image_image, hx]
    simp only [h1, total, mul_sum]
    rw [sum_comm]
    have h2 : ∀ ℓ ∈ range (8 * d + 1), ∑ a, L.μ a * pavg (fun _ : Fin ℓ => S)
        (fun z => F v (univ.image (L.ψ a ∘ x) ∪ univ.image z)) ≤ (ξ ^ (102 * d))⁻¹ * √e := by
      intro ℓ hℓ
      have hℓ' := mem_range.mp hℓ
      have h3 := L.test #(X v) (hX v hv) x (fun y => pavg (fun _ : Fin ℓ => S)
        fun z => F v (univ.image y ∪ univ.image z)) fun y => pavg_nonneg fun z _ => hF0 v hv _
      refine h3.trans ?_
      have h4 := sum_pavg_sq_le hξ hUS hU hξU (hF v hv (#(X v) + ℓ) (by have := hX v hv; omega))
      have h5 : ξ⁻¹ ^ #(X v) * e ≤ (ξ⁻¹ ^ (2 * d)) ^ 2 * e := by
        rw [← pow_mul]
        have h6 : 1 ≤ ξ⁻¹ := (one_le_inv₀ hξ).mpr hξ1
        have h7 : #(X v) ≤ 2 * d * 2 := by have := hX v hv; omega
        gcongr
      calc _ ≤ (ξ ^ (100 * d))⁻¹ * √((ξ⁻¹ ^ (2 * d)) ^ 2 * e) := by
            gcongr; exact h4.trans h5
        _ = (ξ ^ (100 * d))⁻¹ * (ξ⁻¹ ^ (2 * d) * √e) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
        _ = _ := by rw [← mul_assoc, ← inv_pow, ← inv_pow, ← pow_add]; congr 2; ring
    refine (sum_le_sum h2).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  by_contra hcon
  push Not at hcon
  set T := #R * ((8 * d + 1) * ((ξ ^ (102 * d))⁻¹ * √e))
  have h1 : ∑ a, L.μ a * ∑ v ∈ R, total (F v) S (8 * d) ((X v).image (L.ψ a)) ≤ T := by
    simp only [mul_sum]
    rw [sum_comm]
    refine (sum_le_sum hmean).trans (le_of_eq ?_)
    rw [sum_const, nsmul_eq_mul]
  have h2 : ∑ a, L.μ a * T = T := by rw [← sum_mul, L.μ_sum, one_mul]
  obtain ⟨a₀, ha₀⟩ : ∃ a, L.μ a ≠ 0 := by
    by_contra h
    push Not at h
    have := L.μ_sum
    rw [sum_eq_zero fun a _ => h a] at this
    norm_num at this
  have h3 : ∑ a, L.μ a * T <
      ∑ a, L.μ a * ∑ v ∈ R, total (F v) S (8 * d) ((X v).image (L.ψ a)) := by
    refine sum_lt_sum (fun a _ => ?_) ⟨a₀, mem_univ _, ?_⟩
    · by_cases ha : L.μ a = 0
      · simp [ha]
      · exact mul_le_mul_of_nonneg_left (hcon a ha).le (L.μ_nonneg a)
    · exact mul_lt_mul_of_pos_left (hcon a₀ ha₀) ((L.μ_nonneg a₀).lt_of_ne (Ne.symm ha₀))
  linarith

end

end SudakovDegenerateRamsey
