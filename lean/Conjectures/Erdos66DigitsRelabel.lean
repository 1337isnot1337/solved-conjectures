module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/DigitsRelabel.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsTile
public import Conjectures.Erdos66DigitsValid

/-! Packing product labels preserves every multiplicity, record bound
and restricted tally. -/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Digit.Labeled

variable {α β γ δ : Type*}

def relabel (A : Labeled α β) (φ : α ≃ γ) (ψ : β ≃ δ) : Labeled γ δ where
  toBlock := A.toBlock
  l := φ ∘ A.l
  r := ψ ∘ A.r

theorem relabel_entry (A : Labeled α β) (φ : α ≃ γ) (ψ : β ≃ δ)
    (t : ℕ) (h e : Bool) (u : γ) (v : δ) :
    (A.relabel φ ψ).entry t h e u v = A.entry t h e (φ.symm u) (ψ.symm v) := by
  rw [entry_eq, entry_eq]
  simp only [relabel, Function.comp_apply, Prod.mk.injEq, Equiv.eq_symm_apply]

theorem relabel_graphs (A : Labeled α β) (φ : α ≃ γ) (ψ : β ≃ δ) :
    #(A.relabel φ ψ).graphs ≤ #A.graphs := by
  refine card_le_card_of_surjOn
    (fun g h e u v ↦ g h e (φ.symm u) (ψ.symm v)) ?_
  intro g hg
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hg
  refine ⟨A.entry t, mem_image_of_mem _ ht, ?_⟩
  funext h e u v
  exact (A.relabel_entry φ ψ t h e u v).symm

variable [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
variable {A : Labeled α β} {B : Labeled γ δ}
    {P : α → β → Prop} {Q : γ → δ → Prop}
    {D₁ D₂ D₃ D₄ ε : ℝ} {n r : ℕ}

theorem relabel_heavy (A : Labeled α β) (φ : α ≃ γ) (ψ : β ≃ δ) (t : ℕ) (h : Bool) :
    (A.relabel φ ψ).heavy t h = A.heavy t h := by
  refine sum_congr rfl fun e _ ↦ ?_
  unfold heavyRow
  rw [← φ.sum_comp]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [← ψ.sum_comp]
  exact sum_congr rfl fun v _ ↦ by rw [relabel_entry, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem Profile.relabel (ha : A.Profile ε n r) (φ : α ≃ γ) (ψ : β ≃ δ) :
    (A.relabel φ ψ).Profile ε n r where
  det := by
    intro t ht h e e' u v h₁ h₂
    rw [relabel_entry] at h₁ h₂
    exact ha.det t ht h e e' _ _ h₁ h₂
  edge := by
    intro t ht h e u v
    rw [relabel_entry]
    exact ha.edge t ht h e _ _
  records := (A.relabel_graphs φ ψ).trans ha.records
  flat := ha.flat
  repeats t ht h := by
    rw [relabel_heavy]
    exact ha.repeats t ht h

theorem LocalBound.of_imp (ha : A.LocalBound P D₁) {P' : α → β → Prop}
    (h : ∀ u v, P' u v → P u v) : A.LocalBound P' D₁ := by
  intro t ht b
  refine le_trans ?_ (ha _ ht b)
  rw [Nat.cast_le]
  refine sum_le_sum fun e _ ↦ ?_
  rw [rowTally_card, rowTally_card]
  exact card_le_card fun _ hx ↦ mem_filter.mpr
    ⟨(mem_filter.mp hx).1, h _ _ (mem_filter.mp hx).2⟩

theorem LocalBound.relabel (ha : A.LocalBound P D₁) (φ : α ≃ γ) (ψ : β ≃ δ)
    (h : ∀ u v, Q (φ u) (ψ v) → P u v) : (A.relabel φ ψ).LocalBound Q D₁ := by
  intro t ht b
  refine le_trans ?_ (ha _ ht b)
  rw [Nat.cast_le]
  refine sum_le_sum fun e _ ↦ ?_
  rw [rowTally_card, rowTally_card]
  exact card_le_card fun _ hx ↦ mem_filter.mpr
    ⟨(mem_filter.mp hx).1, h _ _ (mem_filter.mp hx).2⟩

theorem Degree.relabel (ha : A.Degree D₁ D₂) (φ : α ≃ γ) (ψ : β ≃ δ) :
    (A.relabel φ ψ).Degree D₁ D₂ where
  left u := (ha.left (φ.symm u)).relabel φ ψ
    (fun _ _ h ↦ φ.eq_symm_apply.mpr h)
  right v := (ha.right (ψ.symm v)).relabel φ ψ
    (fun _ _ h ↦ ψ.eq_symm_apply.mpr h)

theorem Degree.join (ha : A.Degree D₁ D₂) (hb : B.Degree D₃ D₄) :
    (A.join B).Degree (D₁*D₃) (D₂*D₄) where
  left u := ((ha.left u.1).join (hb.left u.2)).of_imp (fun _ _ h ↦ Prod.ext_iff.mp h)
  right v := ((ha.right v.1).join (hb.right v.2)).of_imp (fun _ _ h ↦ Prod.ext_iff.mp h)

theorem LocalBound.join_eq {A : Labeled α α} {B : Labeled γ γ}
    (ha : A.LocalBound Eq D₁) (hb : B.LocalBound Eq D₂) :
    (A.join B).LocalBound Eq (D₁*D₂) :=
  (ha.join hb).of_imp fun _ _ h ↦ Prod.ext_iff.mp h

end Erdos66.Digit.Labeled
