import Conjectures.ExternalErdos1035

/-! An independent formulation using a bijection and a unique changed coordinate. -/
open Finset
open scoped Classical
namespace Audit1035

/-- The same numerical problem for arbitrary finite vertex types.
The conclusion explicitly exhibits a spanning labelling. -/
theorem spanning :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∀ V : Type*, ∀ [Fintype V],
      Fintype.card V = 2 ^ n → ∀ G : SimpleGraph V,
      (∀ v, (#{w | G.Adj v w} : ℝ) > (1 - c) * 2 ^ n) →
      ∃ φ : (Fin n → Bool) ≃ V, ∀ x y,
        (∃! i : Fin n, x i ≠ y i) → G.Adj (φ x) (φ y) := by
  obtain ⟨c, hc, h⟩ := Erdos1035.erdos_1035
  refine ⟨c, hc, ?_⟩
  intro n V _ hv G hG
  let e : Fin (2 ^ n) ≃ V := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hv])
  let H := G.comap e
  have hh : ∀ v, (H.degree v : ℝ) > (1 - c) * 2 ^ n := by
    intro v
    have heq : H.degree v = G.degree (e v) :=
      ((SimpleGraph.Iso.comap e G).degree_eq v).symm
    have hf : G.neighborFinset (e v) = ({w | G.Adj (e v) w} : Finset V) := by
      ext w
      simp
    rw [heq, ← SimpleGraph.card_neighborFinset_eq_degree, hf]
    exact hG (e v)
  obtain ⟨F⟩ := h n H hh
  have hj : Function.Bijective F.toHom :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨F.injective, by simp⟩
  refine ⟨(Equiv.ofBijective F.toHom hj).trans e, ?_⟩
  intro x y hxy
  have hadj : (SimpleGraph.hypercube n).Adj x y := by
    rw [SimpleGraph.hypercube_adj, card_eq_one_iff_existsUnique]
    simpa only [mem_filter, mem_univ, true_and] using hxy
  exact F.toHom.map_adj hadj

end Audit1035
