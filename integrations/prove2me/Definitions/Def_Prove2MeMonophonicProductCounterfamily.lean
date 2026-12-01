import Mathlib

namespace Prove2MeMonophonicProductCounterfamily

def InducedPath {n : ℕ} (G : SimpleGraph (Fin n)) (p : List (Fin n)) : Prop :=
  p.Nodup ∧ ∀ i j : Fin p.length, i < j →
    (G.Adj (p.get i) (p.get j) ↔ j.val = i.val+1)

def GoodColoring {n k : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → Fin k) : Prop :=
  (∀ x y, G.Adj x y → f x ≠ f y) ∧
  ∀ p : List (Fin n), InducedPath G p → ∀ x ∈ p, ∀ y ∈ p, ∀ z ∈ p,
    x ≠ y → y ≠ z → x ≠ z → f x = f y → f y ≠ f z

noncomputable def monophonic {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {k : ℕ | ∃ f : Fin n → Fin k, GoodColoring G f}

end Prove2MeMonophonicProductCounterfamily
