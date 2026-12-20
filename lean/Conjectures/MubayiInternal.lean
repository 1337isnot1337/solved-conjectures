import Conjectures.MubayiBlock

/-! Inside a single block, extend each link pair by a new apex. -/

namespace LiuMubayiNonjump.Canopy

open Finset

def below (B : Block) : B.V ↪ Option B.V := ⟨some, fun _ _ h => Option.some.inj h⟩

variable (B : Block)

def addApex : Finset B.V ↪ Finset (Option B.V) where
  toFun := fun e => insert none (e.map (below B))
  inj' := by
    intro e f eq
    apply (liftE (below B)).injective
    have h := congrArg (fun s : Finset (Option B.V) => s.erase none) eq
    simpa [below] using h

def internal := B.edges.map (liftE (below B)) ∪ B.link.map (addApex B)

theorem internal_uniform : Unif3 (internal B) := by
  refine Unif3_union (Unif3_map _ B.uniform) ?_
  intro e he
  obtain ⟨s, hs, rfl⟩ := mem_map.mp he
  change (insert none (s.map (below B))).card = 3
  rw [card_insert_of_notMem (by simp [below]), card_map, B.pair s hs]

theorem internal_pol (w : Option B.V → ℝ) : Pol (internal B) w =
    Pol B.edges (fun v => w (some v)) + w none * Pol B.link (fun v => w (some v)) := by
  have disj : Disjoint (B.edges.map (liftE (below B))) (B.link.map (addApex B)) := by
    rw [disjoint_left]
    intro e a b
    have ht : none ∈ e := by
      obtain ⟨s, _, rfl⟩ := mem_map.mp b
      exact mem_insert_self _ _
    obtain ⟨s, _, rfl⟩ := mem_map.mp a
    simp [liftE, below] at ht
  rw [internal, Pol_union disj, Pol_map]
  apply congrArg (Pol B.edges (fun v => w (some v)) + ·)
  rw [Pol, Pol, sum_map, mul_sum]
  apply sum_congr rfl
  intro s _
  change (∏ v ∈ insert none (s.map (below B)), w v) = _
  rw [prod_insert (by simp [below]), prod_map]
  rfl

end LiuMubayiNonjump.Canopy
