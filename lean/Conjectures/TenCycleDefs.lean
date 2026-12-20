import Conjectures.TenCycleBase

/-! Connector properties for the sample, quantified over all
original lines. The middle line must survive the sampling. -/

namespace DukeErdosRodlTenCycles.Sample

open Finset
open scoped Classical
noncomputable section

variable {Λ P : Type} [Fintype Λ]

def P3 (pts : Λ → Finset P) (C : ℕ) (ω : Λ → Bool) : Prop :=
  ∀ L L', ¬ Meets pts L L' →
    ((selected ω).filter fun R => Meets pts R L ∧ Meets pts R L').card ≤ C

def P4 (pts : Λ → Finset P) (K4 : ℕ) (ω : Λ → Bool) : Prop :=
  ∀ Fam : Finset Λ, Fam.card = K4 →
    (∀ L ∈ Fam, ∀ L' ∈ Fam, L ≠ L' → ¬ Meets pts L L') →
    ∃ L ∈ Fam, ∃ L' ∈ Fam, L ≠ L' ∧ ¬ ∃ R ∈ selected ω, Meets pts R L ∧ Meets pts R L'

def connectors (pts : Λ → Finset P) (L L' : Λ) :=
  univ.filter fun R => Meets pts R L ∧ Meets pts R L'

@[simp]
theorem mem_connectors {pts : Λ → Finset P} {R L L' : Λ} :
    R ∈ connectors pts L L' ↔ Meets pts R L ∧ Meets pts R L' := by
  simp [connectors]

variable [DecidableEq Λ]

def candidates (pts : Λ → Finset P) (Fam : Finset Λ) : Finset Λ :=
  Fam.offDiag.biUnion (fun t => connectors pts t.1 t.2)

theorem mem_candidates {pts : Λ → Finset P} {Fam : Finset Λ} {R L L' : Λ}
    (hl : L ∈ Fam) (hl' : L' ∈ Fam) (hne : L ≠ L') (hm : Meets pts R L) (hm' : Meets pts R L') :
    R ∈ candidates pts Fam :=
  mem_biUnion.mpr ⟨(L,L'),mem_offDiag.mpr ⟨hl,hl',hne⟩,mem_connectors.mpr ⟨hm,hm'⟩⟩

end
end DukeErdosRodlTenCycles.Sample
