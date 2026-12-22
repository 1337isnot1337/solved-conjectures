import Conjectures.UlamOddHighLinks

/-! For a fixed d-set, charge low-degree cover points to discarded edges. High-degree points form a small cover after the discard. -/

namespace Ulam.Odd.High
open Finset Filter
open scoped Classical
noncomputable section

open Ulam.Duo Real
variable {V : Type} [DecidableEq V] {n m d r j k i h b : ℕ} {A B J : System V}
  {S T I U : Finset V} {x : V} {t z : ℝ}

def weight (Q : System V) (P : Finset V) (d : ℕ) (t : ℝ) :=
  ∑ x ∈ P, min (degree Q x:ℝ) (t^d)

theorem peel (A : System V) (d : ℕ) (pt : 0 < t)
    {P : Finset V} (sep : Disjoint P S)
    (get : ∀ e ∈ A, S ⊆ e → ∃ x ∈ P, x ∈ e)
    (low : weight (around A S) P d t ≤ z) :
    ∃ (D : System V) (U : Finset V), (D.card:ℝ) ≤ z ∧ U.card * t^d ≤ z ∧
      ∀ e ∈ A, S ⊆ e → e ∉ D → ∃ x ∈ U, x ∈ e ∧ x ∉ S := by
  let U := P.filter fun x => t^d ≤ degree (around A S) x
  let f (x : V) := A.filter fun e => insert x S ⊆ e
  let w (x : V) := min (degree (around A S) x:ℝ) (t^d)
  have sub : U ⊆ P := filter_subset _ _
  have cost {L : Finset V} (h : L ⊆ P) : ∑ x ∈ L, w x ≤ z :=
    (sum_le_sum_of_subset_of_nonneg h (fun x _ _ => by unfold w; positivity)).trans low
  refine ⟨(P \ U).biUnion f,U,?_,?_,?_⟩
  · have lim := (Nat.cast_le (α:=ℝ)).mpr (card_biUnion_le (s:=P \ U) (t:=f))
    rw [Nat.cast_sum] at lim
    refine lim.trans ((sum_le_sum ?_).trans (cost sdiff_subset))
    intro x hx
    obtain ⟨xp,xu⟩ := mem_sdiff.mp hx
    have less : ¬ t^d ≤ degree (around A S) x := fun a => xu (mem_filter.mpr ⟨xp,a⟩)
    change (codegree A (insert x S):ℝ) ≤ min _ _
    rw [outside_degree A (disjoint_left.mp sep xp),min_eq_left (lt_of_not_ge less).le]
  · have eq (x) (hx : x ∈ U) : w x = t^d := min_eq_right (mem_filter.mp hx).2
    have m := cost sub
    rwa [sum_congr rfl eq,sum_const,nsmul_eq_mul] at m
  intro e he s out
  obtain ⟨x,hx,m⟩ := get e he s
  refine ⟨x,?_,m,disjoint_left.mp sep hx⟩
  by_contra miss
  exact out (mem_biUnion.mpr ⟨x,mem_sdiff.mpr ⟨hx,miss⟩,mem_filter.mpr ⟨he,insert_subset m s⟩⟩)

end
end Ulam.Odd.High
