import TriangleDegreeWeights

/-! Double counting the weight gained by endpoints of length-two paths. -/

open Finset SimpleGraph
open scoped Classical
namespace TriangleFreeIndependenceRatio.Degree
open Edge
noncomputable section

universe u
variable {V : Type u} {G : SimpleGraph V} {S T A B : Finset V} {v w x y z : V}

theorem flip (G : SimpleGraph V) (S : Finset V) (F : V → V → ℤ) :
    (∑ v ∈ S, ∑ x ∈ nb G S v, F v x) = ∑ x ∈ S, ∑ v ∈ nb G S x, F v x :=
  sum_comm' (by intro x y; simp only [mem_nb, adj_comm (v := x)]; tauto)

def gain (G : SimpleGraph V) (S : Finset V) (v : V) : ℤ :=
  ∑ x ∈ nb G S v, ∑ y ∈ (nb G S x).erase v, g (d G S y)

def cost (G : SimpleGraph V) (S : Finset V) (v : V) : ℤ :=
  f (d G S v) + ∑ x ∈ nb G S v, f (d G S x)

/-- A length-two path from v, without backtracking, ends in the remainder.
Each such path accounts for one edge lost there. -/
theorem gain_eq (ht : G.CliqueFree 3) (S : Finset V) (v : V) :
    gain G S v = ∑ y ∈ rest G S v, (d G (nb G S v) y : ℤ) * g (d G S y) := by
  have a : ∀ x y, x ∈ nb G S v ∧ y ∈ (nb G S x).erase v ↔
      x ∈ nb G (nb G S v) y ∧ y ∈ rest G S v := by
    intro x y
    simp only [mem_erase, mem_nb, mem_rest]
    exact ⟨fun ⟨⟨xs, vx⟩, ne, ys, xy⟩ =>
      ⟨⟨⟨xs, vx⟩, xy.symm⟩, ys, ne, no_tri ht vx.symm xy⟩,
      fun ⟨⟨xs, yx⟩, ys, ne, _⟩ => ⟨xs, ne, ys, yx.symm⟩⟩
  unfold gain
  rw [sum_comm' a]
  simp only [sum_const, nsmul_eq_mul, d]

theorem gain_sum (G : SimpleGraph V) (S : Finset V) :
    ∑ v ∈ S, gain G S v =
      ∑ x ∈ S, ∑ y ∈ nb G S x, ((d G S x : ℤ) - 1) * g (d G S y) := by
  unfold gain
  rw [flip]
  apply sum_congr rfl
  intro x _
  have a : ∀ v y, v ∈ nb G S x ∧ y ∈ (nb G S x).erase v ↔
      v ∈ (nb G S x).erase y ∧ y ∈ nb G S x := by
    intro v y
    simp only [mem_erase, ne_comm (a := v)]
    tauto
  rw [sum_comm' a]
  apply sum_congr rfl
  intro y hy
  have pos : 0 < #(nb G S x) := card_pos.mpr ⟨y, hy⟩
  rw [sum_const, card_erase_of_mem hy, nsmul_eq_mul, Nat.cast_sub pos, Nat.cast_one]
  rfl

theorem compare (hi : MaxDegreeAtMost G S 26) :
    (∑ x ∈ S, (d G S x : ℤ) * ((d G S x : ℤ) - 1) * g (d G S x)) ≤
      ∑ v ∈ S, gain G S v := by
  let P := fun x _y : V => ((d G S x : ℤ) - 1) * g (d G S x)
  let Q := fun x y : V => ((d G S x : ℤ) - 1) * g (d G S y)
  have a : (∑ x ∈ S, ∑ y ∈ nb G S x, (P x y + P y x)) ≤
      ∑ x ∈ S, ∑ y ∈ nb G S x, (Q y x + Q x y) := by
    apply sum_le_sum
    intro x hx
    apply sum_le_sum
    intro y hy
    obtain ⟨hy, xy⟩ := mem_nb.mp hy
    exact reverse_pair (positive_degree hy xy) (hi x hx) (positive_degree hx xy.symm) (hi y hy)
  simp only [sum_add_distrib] at a
  rw [← flip G S P, ← flip G S Q] at a
  rw [gain_sum]
  have h : (∑ x ∈ S, ∑ y ∈ nb G S x, P x y) ≤ ∑ x ∈ S, ∑ y ∈ nb G S x, Q x y := by
    omega
  simpa only [P, Q, sum_const, nsmul_eq_mul, d, mul_assoc] using h

theorem total_cost (hi : MaxDegreeAtMost G S 26) :
    ∑ v ∈ S, cost G S v ≤ ∑ v ∈ S, (10000 + gain G S v) := by
  unfold cost
  rw [sum_add_distrib, sum_add_distrib, flip]
  have point := sum_le_sum (s := S) (fun x hx => (value (hi x hx)).2)
  simp only [add_mul, one_mul, sum_add_distrib] at point
  have c := compare hi
  simp only [sum_const, nsmul_eq_mul, d] at *
  linarith only [point, c]

theorem local_estimate (ht : G.CliqueFree 3) (hi : MaxDegreeAtMost G S 26) (hv : v ∈ S) :
    (∑ x ∈ S, f (d G S x)) + gain G S v ≤
      cost G S v + ∑ x ∈ rest G S v, f (d G (rest G S v) x) := by
  have hn : v ∉ nb G S v := fun h => G.irrefl (mem_nb.mp h).2
  have sub : insert v (nb G S v) ⊆ S := insert_subset hv (filter_subset ..)
  have eq := sum_sdiff (f := fun x => f (d G S x)) sub
  rw [sum_insert hn] at eq
  change (∑ x ∈ rest G S v, f (d G S x)) + cost G S v = _ at eq
  rw [← eq, gain_eq ht, add_comm _ (cost ..), add_assoc, ← sum_add_distrib]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro x hx
  have ds : (d G S x : ℤ) - d G (rest G S v) x = d G (nb G S v) x := by
    have := d_rest G hx
    omega
  rw [← ds]
  exact tangent (mono G (smaller G hv).1 x) (hi _ (mem_rest.mp hx).1)

theorem weighted (ht : G.CliqueFree 3) (S : Finset V) :
    MaxDegreeAtMost G S 26 → (∑ x ∈ S, f (d G S x)) ≤ 10000 * (alpha G S : ℤ) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hi
    rcases S.eq_empty_or_nonempty with he|ne
    · rw [he, sum_empty]
      positivity
    obtain ⟨v, hv, h⟩ := exists_le_of_sum_le ne (total_cost hi)
    have s := smaller G hv
    have k := ih _ s (hi.down s.1)
    have l := local_estimate ht hi hv
    have := step_alpha G hv
    omega

end
end TriangleFreeIndependenceRatio.Degree
