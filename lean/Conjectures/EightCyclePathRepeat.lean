import Conjectures.EightCyclePathBranch

namespace EightCycle
open Finset
open scoped Classical
noncomputable section

variable {X : Type} {G H : SimpleGraph X} {A B S T : Finset X}
  {u v w x y z a b c d e : X} {n m k : ℕ} {δ : ℝ}

namespace Path

theorem repeated_paths [Fintype X] (s : Sides G A B δ) (hx : x ∈ A)
    (hy : y ∈ nbr G B x) : Prize G (((repeats G A B x y).card:ℝ)/2) := by
  let S := repeats G A B x y
  have pick (v : X) : ∃ z, v ∈ S → z ∈ nbr G B x ∧ z ≠ y ∧ G.Adj z v := by
    by_cases h : v ∈ S
    · obtain ⟨z,hz,ne,adj⟩ := (mem_filter.mp h).2
      exact ⟨z,fun _ => ⟨hz,ne,adj⟩⟩
    exact ⟨v,fun hv => (h hv).elim⟩
  choose R hR using pick
  have first (v : X) (hv : v ∈ S) : v ∈ A ∧ G.Adj y v :=
    mem_nbr.mp (mem_erase.mp (mem_filter.mp hv).1).2
  have h : Layer G A B S (fun _ => y) R :=
    ⟨s.sep,fun _ hv => (first _ hv).1, fun _ _ => (mem_nbr.mp hy).1,
      fun v hv => (mem_nbr.mp (hR v hv).1).1,fun _ _ v hv => (hR v hv).2.1.symm,
      fun v hv => ⟨(first v hv).2.symm,(hR v hv).2.2.symm⟩⟩
  have tip : Tip G A S R x :=
    ⟨hx,fun sub => (mem_erase.mp (mem_filter.mp sub).1).1 rfl,
      fun v hv => (mem_nbr.mp (hR v hv).1).2⟩
  exact h.shared (fun _ _ _ _ => rfl) tip

end Path
end
end EightCycle
