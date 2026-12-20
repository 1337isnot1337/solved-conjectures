import Conjectures.FourierEdgesCount
import Conjectures.FourierEnergyEdges

/-! Degree and coordinate multiplicity bounds apply to every subfamily. -/

namespace FourierDim.Edges
open Finset
open Energy (E r Gain)
noncomputable section

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Module (ZMod 2) G]
variable {S : Finset G} {F : Finset (Quad G)} {s : ℝ}

theorem degree_bound (sub : F ⊆ edges S s) (pos : 0 < s) (u : G) :
    ((row F u).card:ℝ) ≤ s^(1.00425:ℝ) := by
  rcases (row F u).eq_empty_or_nonempty with nil|⟨⟨a,b,x,y⟩,h⟩
  · rw [nil,card_empty,Nat.cast_zero]; positivity
  have maps : ∀ e ∈ row F u, e.2.1 ∈ S.erase u := by
    rintro ⟨v,w,z,t⟩ he
    obtain ⟨inF,eq⟩ := mem_row.mp he
    change v = u at eq
    obtain ⟨_,hw,_,_,sep,_⟩ := mem_edges.mp (sub inF)
    exact mem_erase.mpr ⟨by rw [← eq]; exact sep.1.symm,hw⟩
  have total : ∑ v ∈ S.erase u, ((row F u).filter fun e => e.2.1 = v).card =
      (row F u).card := by
    simpa using sum_fiberwise_of_maps_to maps (fun _ : Quad G => (1:ℕ))
  have le : (row F u).card ≤ E S u := total ▸
    (sum_le_sum (s:=S.erase u) (fun v _ => dest_count sub u v))
  refine (Nat.cast_le.mpr le).trans ?_
  obtain ⟨hf,hua⟩ := mem_row.mp h
  change a = u at hua
  rw [← hua]
  exact (mem_edges.mp (sub hf)).2.2.2.2.2.2.2.2.1

theorem dest_bound (sub : F ⊆ edges S s) (pos : 0 < s)
    (gain : Gain S (s^(0.50025:ℝ))) (u v : G) :
    (((row F u).filter fun e => e.2.1 = v).card:ℝ) ≤ 2*s^(0.50025:ℝ) := by
  rcases ((row F u).filter fun e => e.2.1 = v).eq_empty_or_nonempty with nil|⟨⟨a,b,x,y⟩,h⟩
  · rw [nil,card_empty,Nat.cast_zero]; positivity
  refine (Nat.cast_le.mpr (dest_count sub u v)).trans (gain.multiplicity (by positivity) ?_)
  simp only [mem_filter,mem_row] at h
  obtain ⟨⟨hf,rfl⟩,rfl⟩ := h
  intro eq
  exact (mem_edges.mp (sub hf)).2.2.2.2.1.1 (add_left_cancel ((Pairs.twice a).trans eq.symm))

theorem left_bound (sub : F ⊆ edges S s) (pos : 0 < s) (u x : G) :
    (((row F u).filter fun e => e.2.2.1 = x).card:ℝ) ≤ s^(0.494:ℝ) := by
  rcases ((row F u).filter fun e => e.2.2.1 = x).eq_empty_or_nonempty with nil|⟨⟨a,v,b,y⟩,h⟩
  · rw [nil,card_empty,Nat.cast_zero]; positivity
  refine (Nat.cast_le.mpr (left_count sub u x)).trans ?_
  simp only [mem_filter,mem_row] at h
  obtain ⟨⟨hf,rfl⟩,rfl⟩ := h
  exact (mem_edges.mp (sub hf)).2.2.2.2.2.2.1

theorem right_bound (sub : F ⊆ edges S s) (pos : 0 < s) (u y : G) :
    (((row F u).filter fun e => e.2.2.2 = y).card:ℝ) ≤ s^(0.494:ℝ) := by
  rcases ((row F u).filter fun e => e.2.2.2 = y).eq_empty_or_nonempty with nil|⟨⟨a,v,x,b⟩,h⟩
  · rw [nil,card_empty,Nat.cast_zero]; positivity
  refine (Nat.cast_le.mpr (right_count sub u y)).trans ?_
  simp only [mem_filter,mem_row] at h
  obtain ⟨⟨hf,rfl⟩,rfl⟩ := h
  exact (mem_edges.mp (sub hf)).2.2.2.2.2.2.2.1

end
end FourierDim.Edges
