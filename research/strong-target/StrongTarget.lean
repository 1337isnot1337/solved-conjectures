import PebblingPotential

/-!
# The Strong Target inequality under the common-neighbour condition

Here target G D is the least sufficient mass for simultaneous demand D,
and single G t is its maximum over all stacks of size t.
-/

open Finset
open scoped Classical

namespace StrongTarget
noncomputable section

universe u
variable {V : Type u} {G : SimpleGraph V} {D : V → ℕ}
variable [Fintype V] {t : ℕ}

theorem supp_stack (r : V) (ht : 0 < t) : supp (stack r t) = 1 := by
  have f : univ.filter (fun i => 0 < stack r t i) = {r} := by
    ext i
    rw [mem_filter, mem_singleton]
    by_cases e : i = r <;> simp [stack, e, ht]
  rw [supp, f, card_singleton]

theorem upper_single (c : Common G) (ht : 0 < t) : single G t ≤ bound G t := by
  apply Finset.sup_le
  intro r _
  have u := target_le (upper c (stack r t))
  rwa [supp_stack r ht, mass_stack, Nat.add_sub_cancel] at u

theorem near_lower (c : Common G) (n : 2 ≤ Fintype.card V) (ht : 0 < t) :
    Fintype.card V + 2 * t - 2 ≤ single G t := by
  obtain ⟨x, r, ne⟩ := Fintype.exists_pair_of_one_lt_card n
  have a := obstruction (t := t) c (near_potential G r) univ (mem_univ r) (mem_univ x)
    ne 1 (by omega) (by simp [nearWeight]) (by simp [nearWeight, ne])
    (by intro v _ vr; simp [nearWeight, vr])
  rw [card_univ] at a
  omega

theorem cut_lower (c : Common G) (ne : G ≠ ⊤) (ht : 0 < t) :
    4 * t + (Fintype.card V - connectivity G) - 2 ≤ single G t := by
  obtain ⟨P, Q, sep, count⟩ := cut_attained ne
  obtain ⟨x, hx⟩ := sep.1
  obtain ⟨r, hr⟩ := sep.2.1
  have nr : r ∉ P := fun h => (sep.2.2 r h r hr).1 rfl
  have a := obstruction (t := t) c (cut_potential sep hr) (P ∪ Q)
    (mem_union_right _ hr) (mem_union_left _ hx) (sep.2.2 _ hx _ hr).1 2 (by omega)
    (by simp [cutWeight, nr]) (by simp [cutWeight, hx]) (by
      intro v hv nv
      rcases mem_union.mp hv with h|h
      · simp [cutWeight, h]
      simp [cutWeight, nv, h])
  omega

/-- Exact single-target threshold for noncomplete graphs in the class. -/
theorem single_exact (c : Common G) (ne : G ≠ ⊤) (ht : 0 < t) :
    single G t = max (Fintype.card V + 2 * t - 2)
      (4 * t + (Fintype.card V - connectivity G) - 2) := by
  obtain ⟨x, y, xy, _⟩ := missing_edge ne
  have n : 2 ≤ Fintype.card V := by
    by_contra! h
    exact xy (Fintype.card_le_one_iff.mp (by omega) x y)
  have a := upper_single c ht
  rw [bound, ite_eq_right ne] at a
  exact le_antisymm a (max_le (near_lower c n ht) (cut_lower c ne ht))

omit [Fintype V] in
theorem complete_common : Common (⊤ : SimpleGraph V) := by
  intro u v _ vu h
  exact (h ((SimpleGraph.top_adj u v).mpr vu.symm)).elim

theorem complete_exact (n : 2 ≤ Fintype.card V) (ht : 0 < t) :
    single (⊤ : SimpleGraph V) t = Fintype.card V + 2 * t - 2 := by
  have a := upper_single (complete_common (V := V)) ht
  rw [bound, ite_eq_left rfl] at a
  exact le_antisymm a (near_lower complete_common n ht)

theorem singleton_exact (n : Fintype.card V = 1) (G : SimpleGraph V) (D : V → ℕ) :
    target G D = mass D ∧ single G (mass D) = mass D := by
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  have all (i : V) := Fintype.card_le_one_iff.mp n.le i r
  have m (A : V → ℕ) : mass A = A r := by
    apply sum_eq_single r
    · exact fun i _ ne => (ne (all i)).elim
    simp
  have eq (A : V → ℕ) : target G A = mass A := by
    have a : Guarantees G A (mass A) := by
      intro B ge
      apply Solves.done
      intro i
      rw [m, m] at ge
      rw [all i]
      exact ge
    refine le_antisymm (target_le a) ?_
    have z := target_spec a (stack r (target G A)) (by simp)
    have b := (near_potential G r).bound z
    have v (B : V → ℕ) : value (nearWeight r) B = B r := by
      have h := m (fun i => nearWeight r i (B i))
      change value (nearWeight r) B = nearWeight r r (B r) at h
      rw [h]
      simp [nearWeight]
    rw [v, v] at b
    rw [m]
    simpa [stack] using b
  refine ⟨eq D, ?_⟩
  unfold single
  simp_rw [eq, mass_stack]
  exact sup_const ⟨r, mem_univ r⟩ _

/-- The support discount for every positive simultaneous demand. -/
theorem strong_target (c : Common G) (ht : 0 < mass D) :
    target G D + supp D ≤ single G (mass D) + 1 := by
  have a := target_le (upper c D)
  have sl : supp D ≤ mass D := by
    simpa [supp] using support_reserve (0 : V → ℕ) D
  by_cases n : 2 ≤ Fintype.card V
  · have near := near_lower c n ht
    by_cases e : G = ⊤
    · rw [bound, ite_eq_left e] at a
      omega
    have eq := single_exact c e ht
    rw [bound, ite_eq_right e, ← eq] at a
    omega
  obtain ⟨r, _, _⟩ := sum_pos_iff.mp ht
  have z : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  obtain ⟨u, v⟩ := singleton_exact (by omega) G D
  have k : supp D ≤ Fintype.card V := card_le_univ _
  omega

end
end StrongTarget
