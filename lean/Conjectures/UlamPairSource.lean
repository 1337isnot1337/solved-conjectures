import Conjectures.UlamPairLift

namespace Ulam
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} {n k m r : ℕ}
variable {H K : Fin k → System V} {F : System V}

namespace Pairs
open Duo Real Filter
variable [DecidableEq V] {A B Q R : System V} {T U : Finset V} {g : Finset V → Finset V}
  {s h d j b : ℕ} {p : Equiv.Perm V}

variable [Fintype V]

def options (A : System V) (T e : Finset V) :=
  univ.filter fun v => v ∉ T ∧ insert v e ∈ A

theorem option_iff {e : Finset V} {x : V} :
    x ∈ options A T e ↔ x ∉ T ∧ insert x e ∈ A := by simp [options]

def Rich (A Q : System V) (T : Finset V) (h : ℕ) :=
  ∀ e ∈ Q, e.card = 2 ∧ e ⊆ T ∧ h ≤ (options A T e).card

def Fan (B R : System V) (g : Finset V → Finset V) (s : ℕ) :=
  ∀ e ∈ R, e.card = 2 ∧ s ≤ (g e).card ∧
    ∀ x ∈ g e, x ∉ supp R ∧ insert x e ∈ B

theorem lift (rich : Rich A Q T h) (fan : Fan B R g s) (sub : F ⊆ Q)
    (small : F.card*s ≤ h) (into : Carries p F R)
    (dis : (↑F : Set _).PairwiseDisjoint (fun e : Finset V => g (e.map p.toEmbedding))) :
    Hit A B ((F.card:ℝ)*s) := by
  have tsub : supp F ⊆ T := by
    intro x hx
    obtain ⟨e,he,hx⟩ := mem_biUnion.mp hx
    exact (rich e (sub he)).2.1 hx
  obtain ⟨f,hf⟩ := enough F (options A T) (fun e he => small.trans (rich e (sub he)).2.2)
  obtain ⟨u,hu⟩ := unique_labels dis (fun e he => (fan _ (into e he)).2.1)
  refine attach F p f u (fun i h => (option_iff.mp (hf i)).1 (tsub h)) ?_
    (fun i => (option_iff.mp (hf i)).2)
    (fun i => ((fan _ (into _ i.1.property)).2.2 _ (hu i)).2)
  intro i v hv eq
  obtain ⟨e,he,hv⟩ := mem_biUnion.mp hv
  exact ((fan _ (into _ i.1.property)).2.2 _ (hu i)).1
    (cover (into _ he) (mem_map.mpr ⟨v,hv,eq⟩))

end Pairs

end
end Ulam
