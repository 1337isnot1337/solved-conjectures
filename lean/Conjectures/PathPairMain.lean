import Conjectures.PathPairSplice

namespace PathPair
open Finset Function SimpleGraph
open scoped Classical
noncomputable section

variable {I W : Type} [Fintype W] {b d n Q m : ℕ} {N : ℕ → W → W}

theorem main_network (q : Fin d → ℕ) (hd : 0 < d) (hb : 0 < b)
    (hm : 0 < m) (hq : ∀ k, m ≤ q k ∧ q k ≤ Q) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (inp out : Port q b → V),
      Fintype.card V ≤ (3 * Fintype.card (Word q) + d * (Fintype.card (Word q) / m))*b ∧
      G.maxDegree ≤ 2*b*Q ∧ Injective (Sum.elim inp out) ∧
      (∃ bad : Finset V, bad.card ≤ 4*Fintype.card (Word q)*b ∧
        ∀ p, Sum.elim inp out p ∈ bad ∧ ∀ v, G.Adj (Sum.elim inp out p) v → v ∈ bad) ∧
      ∀ (I : Type) [Fintype I] (x y : I → Port q b), Cap x b → Cap y b →
        (∀ j ≤ d, Cap (fun i => splice j (x i).1 (y i).1) (b*b)) →
        Routes G (inp ∘ x) (out ∘ y) := by
  let z : Word q := fun k => ⟨0,hm.trans_le (hq k).1⟩
  let N (j : ℕ) := cut z (linePlan d j)
  have hQ : 0 < Q := hm.trans_le (le_trans (hq ⟨0,hd⟩).1 (hq _).2)
  have deg (j : ℕ) (_ : j ≤ d+2) : Cap (N j) Q := cut_cap z (fun i => (hq i).2) hQ _
  have start : N 0 = id := cut_id z (by simp [linePlan])
  have last : N (d+2) = id := cut_id z (by simp [linePlan])
  refine ⟨Rack (d+2) N b,inferInstance,network _ _ _, portAt _ _ 0,portAt _ _ (d+2),
    line_size z b hm (fun i => (hq i).1), network_degree deg b,
    distinct_ports (by omega) ?_ ?_ b,network_ports _ _ _,?_⟩
  · rw [start]
    exact injective_id
  · rw [last]
    exact injective_id
  · intro I _ x y hx hy load
    exact line_routes z hb x y hx hy load
end
end PathPair
