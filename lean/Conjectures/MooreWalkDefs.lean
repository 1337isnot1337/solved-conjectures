import Conjectures.MooreWalkBasic

namespace MooreGap.Walk
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V}

def Reduced : {u v : V} → G.Walk u v → Prop
  | _, _, .nil => True
  | u, _, .cons _ p => p.snd ≠ u ∧ Reduced p

theorem reduced_cons {u v w : V} (h : G.Adj u w) (p : G.Walk w v) :
    Reduced (p.cons h) ↔ p.snd ≠ u ∧ Reduced p := Iff.rfl

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def paths (n : ℕ) (u v : V) := (G.finsetWalkLength n u v).filter Reduced

def away (n : ℕ) (z u v : V) := (paths G n u v).filter (fun p => p.snd ≠ z)

def count (n : ℕ) (u v : V) := (paths G n u v).card

def tailCount (n : ℕ) (z u v : V) := (away G n z u v).card

def ball (k : ℕ) (u v : V) := (G.finsetWalkLengthLT (k+1) u v).filter Reduced

variable {G} {u v : V} {p : G.Walk u v} {n : ℕ}

theorem mem_paths : p ∈ paths G n u v ↔ p.length = n ∧ Reduced p := by
  rw [paths,mem_filter,mem_finsetWalkLength_iff]

theorem mem_away {z : V} :
    p ∈ away G n z u v ↔ (p.length = n ∧ Reduced p) ∧ p.snd ≠ z := by
  rw [away,mem_filter,mem_paths]

theorem mem_ball : p ∈ ball G n u v ↔ p.length ≤ n ∧ Reduced p := by
  rw [ball,mem_filter,mem_finsetWalkLengthLT_iff,Nat.lt_succ_iff]

theorem count_zero (u v : V) :
    count G 0 u v = if u = v then 1 else 0 := by
  obtain rfl|ne := eq_or_ne u v <;> simp [count,paths,finsetWalkLength, *,filter_singleton,Reduced]

theorem tail_zero {z : V} (ne : u ≠ z) :
    tailCount G 0 z u v = if u = v then 1 else 0 := by
  obtain rfl|diff := eq_or_ne u v <;> simp [tailCount,away,paths,finsetWalkLength, *,filter_singleton,Reduced]

end
end MooreGap.Walk
