import Conjectures.CliqueFreePackingUpdated

/-!
# Support after advancing and pruning

Retained rows and columns give the missing unit indicator in the
restored statistics. After deleting zero weights, the new support
is precisely the positive part of the pruned vector.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

variable {Ω B V : Type} [Fintype B] [Fintype V] {k : ℕ}
    {G : SimpleGraph V} {D : B → Board k V} {ω : Cell B k V → Bool}
    {t : B} {q x : Cell B k V → ℝ} {M : Cell B k V → Ω → ℝ}
    {θ μ Λ : ℝ} {z : Ω} {i : Cell B k V}

theorem resource_iff {I J : Type} {x : I} {S : Finset I} {f : I → J} {j : J} :
    x ∈ resource S f j ↔ x ∈ S ∧ f x = j := mem_filter

theorem supported_iff :
    i ∈ support D t ↔ i.1 = t ∧ row i ∈ (D t).rows ∧ col i ∈ (D t).cols ∧
      (D t).retained (row i) (col i) :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem board_neighbor_iff {j : Cell B k V} :
    j ∈ boardNeighbors G D i ↔ j.1 ∈ closed G D i.1 ∧ i.1 ≠ j.1 ∧ row j = row i ∧
      col j ∈ (D j.1).cols ∧ row i ∈ (D j.1).rows ∧ (D j.1).retained (row i) (col j) ∧
      G.Adj (col i) (col j) :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem survives_row {r : Fin k} (h : r ∈ leftRows G D ω t) :
    Survives G D (resource (support D t) row r) (colSet D) ω := by
  intro i hi
  obtain ⟨hs,he⟩ := resource_iff.mp hi
  have h₁ := (supported_iff.mp hs).1
  have hr := held_row (G:=G) (ω:=ω) (mem_sdiff.mp h).1
  have eq : rowSet D i = resource (support D t) row r := by
    unfold rowSet
    rw [h₁,show row i = r from he]
  rw [eq,hr,ite_eq_left h,one_mul]

variable [DecidableEq V]

theorem survives_col {v : V} (h : v ∈ leftCols G D ω t) :
    Survives G D (resource (support D t) col v) (rowSet D) ω := by
  intro i hi
  obtain ⟨hs,he⟩ := resource_iff.mp hi
  have h₁ := (supported_iff.mp hs).1
  have hc := held_col (G:=G) (ω:=ω) (mem_sdiff.mp h).1
  have eq : colSet D i = resource (support D t) col v := by
    unfold colSet
    rw [h₁,show col i = v from he]
  rw [eq,hc,ite_eq_left h,mul_one]

theorem advance_subset (G : SimpleGraph V) (D : B → Board k V) (ω : Cell B k V → Bool)
    (keep : Cell B k V → Prop) (t : B) :
    support (advance G D ω keep) t ⊆ support D t := by
  intro a ha
  obtain ⟨e,r,c,p,_⟩ := supported_iff.mp ha
  exact supported_iff.mpr ⟨e,(mem_sdiff.mp r).1,(mem_sdiff.mp c).1,p⟩

theorem advance_neighbors (G : SimpleGraph V) (D : B → Board k V) (ω : Cell B k V → Bool)
    (keep : Cell B k V → Prop) (i : Cell B k V) :
    boardNeighbors G (advance G D ω keep) i ⊆ boardNeighbors G D i := by
  intro j hj
  obtain ⟨n,ne,r,c,a,⟨s,_⟩,e⟩ := board_neighbor_iff.mp hj
  exact board_neighbor_iff.mpr ⟨n,ne,r,(mem_sdiff.mp c).1,(mem_sdiff.mp a).1,s,e⟩

private theorem positive_updated (hp : 0 < updated G D q x M θ z ω i) :
    row i ∈ leftRows G D ω i.1 ∧ col i ∈ leftCols G D ω i.1 ∧
    (D i.1).retained (row i) (col i) ∧ quiet (boardNeighbors G D i) ω := by
  unfold updated at hp
  split at hp
  next hs =>
    obtain ⟨_,hr,hc,hk⟩ := supported_iff.mp hs
    have e₁ := held_row (G:=G) (ω:=ω) hr
    have e₂ := held_col (G:=G) (ω:=ω) hc
    dsimp only [rowSet,colSet] at hp
    rw [e₁,e₂] at hp
    refine ⟨?_,?_,hk,?_⟩
    · by_contra hn
      rw [ite_eq_right hn,zero_mul,mul_zero] at hp
      exact lt_irrefl _ hp
    · by_contra hn
      rw [ite_eq_right hn,mul_zero,mul_zero] at hp
      exact lt_irrefl _ hp
    by_contra hn
    unfold normalized conflictFactor clear at hp
    rw [ite_eq_right hn,zero_div,mul_zero,zero_div,zero_mul] at hp
    exact lt_irrefl _ hp
  exact False.elim (lt_irrefl _ hp)

theorem pruned_support (G : SimpleGraph V) (D : B → Board k V)
    (q x : Cell B k V → ℝ) (M : Cell B k V → Ω → ℝ)
    (θ μ Λ : ℝ) (z : Ω) (ω : Cell B k V → Bool) (i : Cell B k V) :
    let y := updated G D q x M θ z ω
    let y' := prune (boardNeighbors G D) μ Λ y
    i ∈ support (advance G D ω (fun a => 0 < y' a)) i.1 ↔ 0 < y' i := by
  intro y y'
  constructor
  · intro hi
    exact (supported_iff.mp hi).2.2.2.2.2
  intro hi
  have h : 0 < y i := by
    unfold y' prune at hi
    split at hi
    · exact hi
    exact False.elim (lt_irrefl _ hi)
  obtain ⟨hr,hc,hk,hq⟩ := positive_updated h
  exact supported_iff.mpr ⟨rfl,hr,hc,hk,hq,hi⟩

end
end CliqueFreePacking.Drift
