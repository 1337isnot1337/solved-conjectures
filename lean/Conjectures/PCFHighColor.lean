import Conjectures.PCFHighAux

/-! Applying the partial list-coloring lemma to the auxiliary graph. -/

namespace PCF

open Finset

structure Limits (γ ξ K : ℝ) (Q₀ Δ h L : ℕ) : Prop where
  large : Q₀ ≤ h * Δ
  log : K * Real.log (h*Δ : ℕ) ≤ (L:ℝ)
  singletons : (h:ℝ) ≤ γ*L
  room : 8 * (L+h) ≤ Δ
  budget : (Δ:ℝ)*L^3 ≤ ξ*((h*Δ : ℕ):ℝ)^2

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C}
  {γ ξ K : ℝ} {Q₀ Δ h L : ℕ}

theorem Partial.high (p : Partial γ ξ K Q₀) (hg : 0 < γ)
    (sn : Simple N) (deg : ∀ x, (N x).card ≤ Δ) (hp : 1 ≤ h)
    (bounds : Limits γ ξ K Q₀ Δ h L)
    (lists : ∀ x, h*Δ < (A x).card) (X : Finset V) :
    ∃ c : V → C, Coloring (aux N X h) A c ∧
      ∀ v ∉ exceptions N X L, min h (front N X v).card ≤ (witnesses c (front N X v)).card := by
  let T := (largeSets N X L).image (front N X)
  let B := (middle N X h L).image (front N X)
  have d : Δ ≤ h*Δ := Nat.le_mul_of_pos_left _ hp
  have sub : ∀ v, front N X v ⊆ N v := fun _ => inter_subset_left
  have tests : ∀ S ∈ T, K*Real.log (h*Δ : ℕ) ≤ S.card ∧ S.card ≤ h*Δ := by
    intro S hs
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hs
    exact ⟨bounds.log.trans (Nat.cast_le.mpr (mem_filter.mp hv).2),
      (card_le_card (sub v)).trans ((deg v).trans d)⟩
  have small : ∀ S ∈ B, h+2 ≤ S.card ∧ S.card ≤ L := by
    intro S hs
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hs
    exact ⟨(mem_filter.mp hv).2.2.1,(mem_filter.mp hv).2.2.2.le⟩
  have budget (x : V) : (aux N X h x).card + h*(incidence B x).card ≤ h*Δ :=
    (aux_budget sn hp X L x).trans (Nat.mul_le_mul_left h (deg x))
  have room := bounds.room
  obtain ⟨c,ok,inter,big⟩ := p.complete (aux_simple sn X h) budget lists bounds.large tests
    (fun x => (local_count sn sub _ x).trans ((deg x).trans d)) small
    (fun x => (local_count sn sub _ x).trans (deg x)) (by omega) d bounds.budget
  refine ⟨c,ok,fun v hv => ?_⟩
  by_cases large : L ≤ (front N X v).card
  · have e := big _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ v,large⟩))
    exact (min_le_left _ _).trans (Nat.cast_le.mp
      (bounds.singletons.trans ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr large) hg.le).trans e)))
  have low : v ∉ X := fun hX => hv (mem_filter.mpr ⟨hX,lt_of_not_ge large⟩)
  by_cases tiny : (front N X v).card ≤ h+1
  · exact (min_le_right _ _).trans (clique_witnesses sn low tiny ok)
  exact (min_le_left _ _).trans (inter _ (mem_image_of_mem _
    (mem_filter.mpr ⟨mem_univ v,low,by omega,lt_of_not_ge large⟩)))

end PCF
