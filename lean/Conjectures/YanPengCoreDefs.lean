import Conjectures.YanPengSparsePerfection.Basic

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

abbrev Graph (V : Type) := Finset (Finset V)

variable {V : Type} [DecidableEq V] {r t : ℕ}

def On (G : Graph V) (U : Finset V) := ∀ e ∈ G, e ⊆ U

def restrict (G : Graph V) (U : Finset V) := G.filter fun e => e ⊆ U

def star (G : Graph V) (x : V) := G.filter fun e => x ∈ e

def degree (G : Graph V) (x : V) := (star G x).card

def pairStar (G : Graph V) (x y : V) := (star G x).filter fun e => y ∈ e

def Covered (G : Graph V) (x y : V) : Prop := ∃ e ∈ G, x ∈ e ∧ y ∈ e

def Crossing {q : ℕ} (c : V → Fin q) (G : Graph V) :=
  ∀ e ∈ G, Set.InjOn c ↑e

def Partite (q : ℕ) (G : Graph V) := ∃ c : V → Fin q, Crossing c G

def Core (F : Graph (Fin t)) (G : Graph V) (φ : Fin t → V) :=
  Function.Injective φ ∧ ∀ e ∈ F, e.image φ ∈ G

def WeakFree (F : Graph (Fin t)) (G : Graph V) :=
  ∀ φ, Core F G φ → ¬ ∀ i j, i ≠ j → Covered G (φ i) (φ j)

def missing (F : Graph (Fin t)) :=
  (powersetCard 2 (univ : Finset (Fin t))).filter fun p => ¬ ∃ e ∈ F, p ⊆ e

/-- One new edge per uncovered pair. Its other vertices are fresh
and are used in no other new edge. -/
def Extended (F : Graph (Fin t)) (G : Graph V) :=
  ∃ φ, Core F G φ ∧ ∃ d : Finset (Fin t) → Finset V,
    (∀ p ∈ missing F, d p ∈ G ∧ d p ∩ univ.image φ = p.image φ) ∧
    Set.PairwiseDisjoint ↑(missing F) (fun p => d p \ univ.image φ)

def Free (F : Graph (Fin t)) (G : Graph V) := ¬ Extended F G

def space (r t : ℕ) := t + (t*t+1)*r

def Strong (r t n : ℕ) (G : Graph V) (x y : V) :=
  space r t * n^(r-3) < (pairStar G x y).card

def MinDegree (G : Graph V) (U : Finset V) (d : ℝ) :=
  ∀ x ∈ U, d ≤ (degree G x : ℝ)

def level (r q : ℕ) : ℝ := dval r q / (r.factorial:ℝ)

end
end YanPengSparsePerfection.Turan
