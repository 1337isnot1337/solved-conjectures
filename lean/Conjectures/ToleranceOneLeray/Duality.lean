import Conjectures.ToleranceOneLeray.Leray
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Combinatorial Alexander duality

Over a field, a vanishing homology group of a convex family gives a vanishing homology group of the
family of all complements.
-/

namespace ToleranceOneLeray

open Finset UnexpectedParametersAcyclic

variable {V : Type*} [Fintype V] [DecidableEq V] {k : Type*} [Field k]

/-- The coboundary map. -/
def cobd (ε : V → Finset V → k) (f : Finset V → k) (σ : Finset V) : k :=
  ∑ u ∈ σ, ε u (σ.erase u) * f (σ.erase u)

/-- The signs that turn the coboundary map into the boundary map for the complements. -/
def dualSign (ε : V → Finset V → k) (u : V) (ρ : Finset V) : k := ε u (insert u ρ)ᶜ

variable {ε : V → Finset V → k}

theorem inc_dualSign (hε : Inc ε) : Inc (dualSign ε) where
  ne v s _ := hε.ne _ _ (by simp)
  anti u v s h hu hv := by
    have h1 := hε.anti u v (insert u (insert v s))ᶜ h (by simp) (by simp)
    have h2 : insert v (insert u (insert v s))ᶜ = (insert u s)ᶜ := by
      ext x; simp only [mem_insert, mem_compl]
      by_cases h3 : x = v
      · subst h3; simp [hv, Ne.symm h]
      · simp [h3]
    have h3 : insert u (insert u (insert v s))ᶜ = (insert v s)ᶜ := by
      ext x; simp only [mem_insert, mem_compl]
      by_cases h3 : x = u
      · subst h3; simp [hu, h]
      · simp [h3]
    rw [h2, h3] at h1
    simp only [dualSign]
    rw [insert_comm v u s]
    linear_combination h1

theorem boundary_dualSign (f : Finset V → k) (ρ : Finset V) :
    boundary (dualSign ε) f ρ = cobd ε (fun σ => f σᶜ) ρᶜ := by
  rw [boundary_apply, cobd]
  refine sum_congr rfl fun u _ => ?_
  rw [dualSign, compl_insert, compl_erase, compl_compl]

/-- The coboundary map is the transpose of the boundary map. -/
theorem sum_mul_boundary (f g : Finset V → k) :
    ∑ σ, f σ * boundary ε g σ = ∑ σ, cobd ε f σ * g σ := by
  simp only [boundary_apply, cobd, mul_sum, sum_mul]
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => ⟨insert p.2 p.1, p.2⟩) (fun p _ => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨σ, u⟩ _; simp
  · rintro ⟨σ, u⟩ _; simp
  · rintro ⟨σ, u⟩ h
    have h1 : u ∉ σ := by simpa using h
    simp [h1]
  · rintro ⟨σ, u⟩ h
    have h1 : u ∈ σ := by simpa using h
    simp [h1]
  · rintro ⟨σ, u⟩ h
    have h1 : u ∉ σ := by simpa using h
    simp only [erase_insert h1]; ring

/-- Relative cocycles are relative coboundaries if relative cycles are relative boundaries. -/
theorem RelExact.dual {A : Set (Finset V)} {t : ℕ} (h : RelExact ε A (t + 1)) {c : Finset V → k}
    (hc : IsChainOn A (t + 1) c) (hc0 : ∀ σ ∈ A, cobd ε c σ = 0) :
    ∃ b, IsChainOn A t b ∧ ∀ σ ∈ A, #σ = t + 1 → cobd ε b σ = c σ := by
  classical
  let cut : Set (Finset V) → (Finset V → k) →ₗ[k] (Finset V → k) := fun B =>
    { toFun := fun f σ => if σ ∈ B then f σ else 0
      map_add' := fun f g => by ext σ; by_cases h : σ ∈ B <;> simp [h]
      map_smul' := fun a f => by ext σ; by_cases h : σ ∈ B <;> simp [h] }
  have hcut : ∀ B f σ, cut B f σ = if σ ∈ B then f σ else 0 := fun _ _ _ => rfl
  let As : ℕ → Set (Finset V) := fun s => {σ | σ ∈ A ∧ #σ = s}
  let D : (Finset V → k) →ₗ[k] (Finset V → k) := cut A ∘ₗ boundary ε ∘ₗ cut (As (t + 1))
  let φ : (Finset V → k) →ₗ[k] k := ∑ σ, c σ • LinearMap.proj σ
  have hφ : ∀ f, φ f = ∑ σ, c σ * f σ := fun f => by simp [φ, LinearMap.sum_apply]
  have hker : φ ∈ (LinearMap.ker D).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro f hf
    have hch : IsChainOn A (t + 1) (cut (As (t + 1)) f) := fun σ hσ => by
      rw [hcut] at hσ
      by_contra h1
      exact hσ (ite_eq_right h1)
    obtain ⟨g, hg, hgf⟩ := h _ hch fun σ hσ => by
      have := congrFun (LinearMap.mem_ker.mp hf) σ
      change cut A (boundary ε (cut (As (t + 1)) f)) σ = 0 at this
      rwa [hcut, ite_eq_left hσ] at this
    have h1 : φ f = ∑ σ, c σ * boundary ε g σ := by
      rw [hφ]
      refine sum_congr rfl fun σ _ => ?_
      by_cases h2 : c σ = 0
      · simp [h2]
      · have h3 := hc σ h2
        rw [hgf σ h3.1, hcut, ite_eq_left (show σ ∈ As (t + 1) from h3)]
    rw [h1, sum_mul_boundary]
    refine sum_eq_zero fun σ _ => ?_
    by_cases h2 : g σ = 0
    · simp [h2]
    · rw [hc0 σ (hg σ h2).1, zero_mul]
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hker
  obtain ⟨ψ, hψ⟩ := hker
  let b : Finset V → k := cut (As t) fun σ => ψ (Pi.single σ 1)
  have hψ' : ∀ f : Finset V → k, ψ f = ∑ σ, ψ (Pi.single σ 1) * f σ := fun f => by
    conv_lhs => rw [pi_eq_sum_univ' f]
    rw [map_sum]
    exact sum_congr rfl fun σ _ => by rw [map_smul, smul_eq_mul, mul_comm]
  refine ⟨b, fun σ hσ => ?_, fun τ hτ hτs => ?_⟩
  · by_contra h1
    exact hσ (ite_eq_right h1)
  · have h1 : φ (Pi.single τ 1) = c τ := by
      rw [hφ, sum_eq_single τ] <;> simp +contextual
    have h2 : cobd ε b τ = ∑ σ, b σ * boundary ε (Pi.single τ 1) σ := by
      rw [sum_mul_boundary, sum_eq_single τ] <;> simp +contextual
    have h3 : cut (As (t + 1)) (Pi.single τ 1) = Pi.single τ 1 := by
      ext σ
      rw [hcut]
      by_cases h4 : σ = τ
      · subst h4; rw [ite_eq_left (show σ ∈ As (t + 1) from ⟨hτ, hτs⟩)]
      · simp [h4]
    rw [h2, ← h1, ← hψ, LinearMap.dualMap_apply, hψ']
    refine sum_congr rfl fun σ _ => ?_
    change _ = _ * cut A (boundary ε (cut (As (t + 1)) (Pi.single τ 1))) σ
    rw [h3, hcut]
    by_cases h5 : boundary ε (Pi.single τ 1) σ = 0
    · simp [h5]
    · obtain ⟨u, hu, h6⟩ : ∃ u, u ∉ σ ∧ insert u σ = τ := by
        by_contra h6
        push Not at h6
        exact h5 (boundary_eq_zero fun u hu => Pi.single_eq_of_ne (h6 u hu) _)
      have h7 : #σ = t := by
        rw [← h6, card_insert_of_notMem hu] at hτs; omega
      by_cases h8 : σ ∈ A
      · rw [ite_eq_left h8]
        congr 1
        exact ite_eq_left (show σ ∈ As t from ⟨h8, h7⟩)
      · rw [ite_eq_right h8, mul_zero]
        have : b σ = 0 := ite_eq_right fun h9 => h8 h9.1
        rw [this, zero_mul]

/-- Combinatorial Alexander duality for a family `A` that is closed under supersets. -/
theorem exactAt_compl {A : Set (Finset V)} (hA : ∀ σ ∈ A, ∀ σ', σ ⊆ σ' → σ' ∈ A) {t b : ℕ}
    (h : RelExact ε A (t + 1)) (hb : b + (t + 1) = Fintype.card V) :
    ExactAt (dualSign ε) {ρ | ρᶜ ∈ A} b := by
  intro f hf h0
  have hcard : ∀ σ : Finset V, #σᶜ + #σ = Fintype.card V := fun σ => by
    rw [add_comm]; exact card_add_card_compl σ
  obtain ⟨g, hg, hgf⟩ := h.dual (c := fun σ => f σᶜ) (fun σ hσ => by
    obtain ⟨h1, h2⟩ := hf _ hσ
    have h3 := hcard σ
    rw [Set.mem_ofPred_eq, compl_compl] at h1
    exact ⟨h1, by omega⟩) fun σ _ => by
      have := congrFun h0 σᶜ
      rwa [boundary_dualSign, compl_compl] at this
  refine ⟨fun ρ => g ρᶜ, fun ρ hρ => ?_, funext fun ρ => ?_⟩
  · obtain ⟨h1, h2⟩ := hg _ hρ
    have h3 := hcard ρ
    exact ⟨h1, by omega⟩
  · rw [boundary_dualSign]
    simp only [compl_compl]
    by_cases h1 : ρᶜ ∈ A ∧ #ρᶜ = t + 1
    · rw [hgf _ h1.1 h1.2, compl_compl]
    · have h2 : f ρ = 0 := by
        by_contra h2
        obtain ⟨h3, h4⟩ := hf ρ h2
        have h5 := hcard ρ
        exact h1 ⟨h3, by omega⟩
      rw [h2]
      refine sum_eq_zero fun u hu => ?_
      by_contra h3
      obtain ⟨h4, h5⟩ := hg _ (right_ne_zero_of_mul h3)
      refine h1 ⟨hA _ h4 _ (erase_subset _ _), ?_⟩
      rw [← card_erase_add_one hu, h5]

end ToleranceOneLeray
