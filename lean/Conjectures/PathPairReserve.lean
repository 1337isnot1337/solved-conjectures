import Conjectures.PathPairMirror

namespace PathPair
open Finset Function SimpleGraph
open scoped Classical
noncomputable section

variable {I W : Type} [Fintype W] {b d n Q m : ℕ} {N : ℕ → W → W}

theorem reserve_network (q : Fin d → ℕ) (hd : 0 < d)
    (hm : 0 < m) (hq : ∀ k, m ≤ q k ∧ q k ≤ Q) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (inp out : Word q → V),
      Fintype.card V ≤ 2 * Fintype.card (Word q) + 2*d * (Fintype.card (Word q) / m) ∧
      G.maxDegree ≤ 2*Q ∧ Injective (Sum.elim inp out) ∧
      ∀ (I : Type) [Fintype I] (x y : I → Word q), Injective x → Injective y →
        Routes G (inp ∘ x) (out ∘ y) := by
  let z : Word q := fun k => ⟨0,hm.trans_le (hq k).1⟩
  let N (j : ℕ) := cut z (foldPlan d j)
  have hQ : 0 < Q := hm.trans_le (le_trans (hq ⟨0,hd⟩).1 (hq _).2)
  have deg (j : ℕ) (_ : j ≤ 2*d) : Cap (N j) Q := cut_cap z (fun i => (hq i).2) hQ _
  have start : N 0 = id := cut_id z (by simp [foldPlan])
  have last : N (2*d) = id := cut_id z (by simp [foldPlan])
  have ports : Injective (Sum.elim (portAt (b := 1) (2*d) N 0) (portAt (2*d) N (2*d))) := by
    apply distinct_ports (by omega)
    · rw [start]
      exact injective_id
    rw [last]
    exact injective_id
  let f (j : ℕ) (x : Word q) := emit (2*d) N j x (0 : Fin 1)
  refine ⟨Rack (2*d) N 1,inferInstance,network _ _ _,f 0,f (2*d),
    fold_size hd z hm (fun i => (hq i).1),?_,?_,?_⟩
  · simpa only [Nat.mul_one] using network_degree deg 1
  · let lift (x : Word q) := (x,(0 : Fin 1))
    have inj : Injective lift := fun _ _ e => (Prod.mk.inj e).1
    have eq : Sum.elim (f 0) (f (2*d)) =
        (Sum.elim (portAt (b := 1) (2*d) N 0) (portAt (2*d) N (2*d))) ∘ Sum.map lift lift := by
      funext p
      cases p <;> rfl
    rw [eq]
    exact ports.comp (Sum.map_injective.mpr ⟨inj,inj⟩)
  · intro I _ x y hx hy
    exact fold_routes hd z x y hx hy
end
end PathPair
