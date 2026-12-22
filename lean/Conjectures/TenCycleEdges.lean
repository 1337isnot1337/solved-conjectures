import Conjectures.DukeErdosRodlTenCycles

/-! Exact size and two-colorability of the copied incidence graph. -/

namespace DukeErdosRodlTenCycles.Sample

open SimpleGraph

variable {P Λ : Type*} {pts : Λ → Finset P} {r : ℕ}

/-- Each incidence contributes exactly one edge per copy of the point. -/
theorem inc_edges [Fintype Λ] (h : LineHyp pts r) (c : ℕ) :
    (incGraph pts c).edgeSet.ncard = Fintype.card Λ * (r*c) := by
  classical
  let f : (Σ L, ↥(pts L) × Fin c) → Sym2 (Λ ⊕ (P × Fin c)) :=
    fun x => s(.inl x.1, .inr (x.2.1.val, x.2.2))
  have inj : Function.Injective f := by
    rintro ⟨L, ⟨a, ha⟩, i⟩ ⟨K, ⟨b, hb⟩, j⟩ e
    simp [f] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    rfl
  have edges : (incGraph pts c).edgeSet = Set.range f := by
    ext e
    constructor
    · induction e using Sym2.ind with
      | _ x y =>
        intro adj
        rw [mem_edgeSet] at adj
        rcases x with L | ⟨a,i⟩ <;> rcases y with K | ⟨b,j⟩
        · exact False.elim adj
        · exact ⟨⟨L, ⟨b, adj⟩, j⟩, rfl⟩
        · exact ⟨⟨K, ⟨a, adj⟩, i⟩, Sym2.eq_swap⟩
        · exact False.elim adj
    · rintro ⟨⟨L, ⟨a, ha⟩, i⟩, rfl⟩
      exact ha
  rw [edges, Set.ncard_range_of_injective inj, Nat.card_eq_fintype_card]
  simp [Fintype.card_sigma, h.card]

theorem inc_bipartite (pts : Λ → Finset P) (c : ℕ) : (incGraph pts c).Colorable 2 := by
  refine ⟨Coloring.mk (Sum.elim (fun _ => 0) (fun _ => 1)) ?_⟩
  intro u v adj
  rcases u with L | a <;> rcases v with K | b <;> simp_all [incGraph, IncAdj]

end DukeErdosRodlTenCycles.Sample
