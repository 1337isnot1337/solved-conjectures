import Conjectures.PathPairStart

namespace PathPair.Main
open Finset Function SimpleGraph Real
open scoped Classical
noncomputable section

variable {V W : Type} [Fintype V] [Fintype W] {d b Q r J : ℕ} {q : Fin d → ℕ}
    {G : SimpleGraph V} {inp out : Port q b → V} {Z : Finset V} {δ t κ ρ : ℝ}

def target (V : Type) [Fintype V] (q : Fin d → ℕ) (b : ℕ) (δ t κ : ℝ) :=
  8*(Fintype.card (Word q):ℝ)*b + 8*δ*Fintype.card V +
    2*((d:ℝ)+3)*b^2*Fintype.card (Word q)*exp (-(t*κ)*b)

theorem loss_le (V : Type) [Fintype V] {Z : Finset V}
    (hz : Z.card ≤ 4*Fintype.card (Word q)*b) :
    loss Z q b δ t κ ≤ target V q b δ t κ := by
  have hz' : (Z.card:ℝ) ≤ 4*Fintype.card (Word q)*b := by exact_mod_cast hz
  unfold loss target
  linarith only [hz']

def Serves (H : SimpleGraph V) (u : ℝ) : Prop :=
  ∀ (P : Type) [Fintype P] (x y : P → V), Injective (Sum.elim x y) →
    ∃ T : Finset P, (Fintype.card P:ℝ) - T.card ≤ u ∧
      Routes H (fun i : ↥T => x i) (fun i : ↥T => y i)

theorem Core.finish [Nonempty (Word q)] [NeZero b] (h : Core q b G inp out Z)
    (small : G.maxDegree ≤ 2*b*Q) (hz : Z.card ≤ 4*Fintype.card (Word q)*b)
    (s : Price.Enough δ r (b^2) J (Fintype.card V) ((2*b+d+1)*Fintype.card (Word q))
      (b*Fintype.card (Word q)) (b*Fintype.card (Word q)))
    (ht : 0 < t) (hk : 0 < κ) (he : ρ*exp t ≤ 1-κ)
    (size : (Fintype.card V:ℝ) ≤ 2*ρ*b^2*Fintype.card (Word q)) :
    ∃ H : SimpleGraph V, H.maxDegree ≤ 2*b*Q + 2*r + 2*J ∧
      Serves H (target V q b δ t κ) := by
  have _ : Nonempty V := Nonempty.map inp inferInstance
  obtain ⟨L,K,hl⟩ := select_lists Z s ht hk he size
  refine ⟨augmented G inp out Z J L K, (h.degree J L K).trans
    (Nat.add_le_add (Nat.add_le_add small le_rfl) le_rfl),?_⟩
  intro P _ x y inj
  obtain ⟨T,a,c,skip,ha,hc,hj,ent⟩ := hl P x y inj
  exact ⟨T,skip.trans (loss_le V hz),h.drive inj ha hc hj ent⟩

theorem map_bound (H : SimpleGraph W) (G : SimpleGraph V) (e : V ↪ W)
    (he : H = G.map e) : H.maxDegree ≤ G.maxDegree := by
  subst H
  have h := max_map G e
  refine le_trans (le_of_eq ?_) h
  exact congrArg (@SimpleGraph.maxDegree W (G.map e) _) (Subsingleton.elim _ _)

end
end PathPair.Main
