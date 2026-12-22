import Conjectures.MooreWalkDefs

/-! Decomposition of walk counts by the first edge. -/

namespace MooreGap.Walk
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj]

private theorem first {n : ℕ} {u v : V} {p : G.Walk u v}
    (hp : p ∈ paths G (n+1) u v) : p.snd ∈ G.neighborFinset u := by
  cases p with
  | nil => simp [mem_paths] at hp
  | cons h p => simpa using h

theorem fiber (n : ℕ) {u w : V} (v : V) (h : G.Adj u w) :
    ((paths G (n+1) u v).filter fun p => p.snd = w).card = tailCount G n u w v := by
  let f : G.Walk w v ↪ G.Walk u v := ⟨fun p => p.cons h, fun p q he => by simpa using he⟩
  have eq : ((paths G (n+1) u v).filter fun p => p.snd = w) = (away G n u w v).map f := by
    ext p
    simp only [mem_filter,mem_paths,mem_map,mem_away]
    constructor
    · cases p with
      | nil => simp
      | @cons a b c hb q =>
        rintro ⟨⟨len,red⟩,next⟩
        rw [SimpleGraph.Walk.snd_cons] at next
        subst w
        exact ⟨q,⟨⟨Nat.succ.inj len,red.2⟩,red.1⟩,rfl⟩
    · rintro ⟨q,⟨⟨len,red⟩,ne⟩,rfl⟩
      exact ⟨⟨congrArg Nat.succ len,ne,red⟩,SimpleGraph.Walk.snd_cons q h⟩
  rw [eq,card_map]
  rfl

theorem count_step (n : ℕ) (u v : V) :
    count G (n+1) u v = ∑ w ∈ G.neighborFinset u, tailCount G n u w v := by
  unfold count
  rw [card_eq_sum_card_fiberwise (f := fun p => p.snd) (t:=G.neighborFinset u)
    (fun _ hp => first G hp)]
  exact sum_congr rfl fun _ hw => fiber G n v ((G.mem_neighborFinset _ _).mp hw)

theorem tail_step (n : ℕ) (z u v : V) :
    tailCount G (n+1) z u v = ∑ w ∈ (G.neighborFinset u).erase z, tailCount G n u w v := by
  have mem : Set.MapsTo (fun p : G.Walk u v => p.snd)
      ↑(away G (n+1) z u v) ↑((G.neighborFinset u).erase z) := by
    intro p hp
    obtain ⟨hm,ne⟩ := mem_filter.mp hp
    exact mem_erase.mpr ⟨ne,first G hm⟩
  unfold tailCount
  rw [card_eq_sum_card_fiberwise mem]
  refine sum_congr rfl fun w hw => ?_
  obtain ⟨ne,h⟩ := mem_erase.mp hw
  rw [← show _ = (away G n u w v).card from fiber G n v ((G.mem_neighborFinset _ _).mp h)]
  congr 1
  ext p
  simp only [away,mem_filter]
  grind

end
end MooreGap.Walk
