import Conjectures.MooreWalkResult

namespace MooreGap.Route
open Finset SimpleGraph Walk
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def Trip (x y : V) : Finset (V × V) :=
  univ.filter fun p => G.Adj x p.1 ∧ G.Adj p.1 p.2 ∧ G.Adj p.2 y ∧ p.2 ≠ x ∧ y ≠ p.1

def w (x y : V) := (Trip G x y).card

def defect (x y : V) := (ball G 3 x y).card - 1

def Thin : Prop := ∀ x y, (ball G 2 x y).card ≤ 1

variable {G} {x y a b : V}

theorem mem_trip : (a,b) ∈ Trip G x y ↔
    G.Adj x a ∧ G.Adj a b ∧ G.Adj b y ∧ b ≠ x ∧ y ≠ a := by simp [Trip]

theorem tail_one (G : SimpleGraph V) [DecidableRel G.Adj] (a b y : V) :
    tailCount G 1 a b y = if G.Adj b y ∧ y ≠ a then 1 else 0 := by
  rw [tail_step G 0]
  have eq (u : V) (hu : u ∈ (G.neighborFinset b).erase a) :
      tailCount G 0 b u y = if u=y then 1 else 0 :=
    tail_zero ((G.mem_neighborFinset _ _).mp (mem_erase.mp hu).2).symm.ne
  rw [sum_congr rfl eq]
  simp [and_comm]

theorem w_eq (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    w G x y = count G 3 x y := by
  have first : Set.MapsTo (fun p : V × V => p.1) ↑(Trip G x y) ↑(G.neighborFinset x) := by
    rintro ⟨a,b⟩ h
    exact (G.mem_neighborFinset _ _).mpr (mem_trip.mp h).1
  unfold w
  rw [card_eq_sum_card_fiberwise first,count_step G 2]
  apply sum_congr rfl
  intro a ha
  rw [tail_step G 1]
  simp_rw [tail_one,← sum_filter,sum_const,smul_eq_mul,mul_one]
  refine card_bij (fun p _ => p.2) ?_ ?_ ?_
  · rintro ⟨u,v⟩ h
    obtain ⟨ht,rfl⟩ := mem_filter.mp h
    obtain ⟨_,av,vy,ne,diff⟩ := mem_trip.mp ht
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne,(G.mem_neighborFinset _ _).mpr av⟩,vy,diff⟩
  · intro p hp q hq e
    exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) e
  · intro b hb
    obtain ⟨hb,by',ne⟩ := mem_filter.mp hb
    obtain ⟨diff,hb⟩ := mem_erase.mp hb
    exact ⟨(a,b),mem_filter.mpr ⟨mem_trip.mpr ⟨(G.mem_neighborFinset _ _).mp ha,
      (G.mem_neighborFinset _ _).mp hb,by',diff,ne⟩,rfl⟩,rfl⟩

end
end MooreGap.Route
