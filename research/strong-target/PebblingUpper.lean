import PebblingRoute

/-! Reserve pebbles in place, then apply the matching argument directly.
There is no need to process adjacent deliveries separately. -/

open Finset
open scoped Classical

namespace StrongTarget
noncomputable section

universe u
variable {V : Type u} {G : SimpleGraph V} {C D : V → ℕ}

theorem reserve (C D : V → ℕ) :
    ∃ R p o d : V → ℕ, C = twice p + o + R ∧ D = d + R ∧
      (∀ x, o x + (if 0 < d x then 1 else 0) ≤ 1) := by
  refine ⟨fun v => min (C v) (D v), fun v => (C v - D v) / 2,
    fun v => (C v - D v) % 2, fun v => D v - C v, ?_, ?_, ?_⟩
  · ext i
    simp only [Pi.add_apply, twice_apply]
    omega
  · ext i
    simp only [Pi.add_apply]
    omega
  intro i
  dsimp only
  split <;> omega

variable [Fintype V] {d o : V → ℕ}

theorem support_reserve (d R : V → ℕ) : supp (d + R) ≤ supp d + mass R := by
  unfold supp mass
  rw [card_filter, card_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  simp only [Pi.add_apply]
  split_ifs <;> omega

theorem odd_count (odd : ∀ x, o x + (if 0 < d x then 1 else 0) ≤ 1) :
    mass o + supp d ≤ Fintype.card V := by
  have s := sum_le_sum (s := univ) (fun i _ => odd i)
  unfold mass supp
  rw [card_filter]
  simpa only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one] using s

theorem mass_twice (p : V → ℕ) : mass (twice p) = 2 * mass p := by
  simp [mass, mul_sum]

/-- The upper bound in a form valid for every separated pair, including
graphs with no such pair. -/
theorem solve_of_counts (c : Common G)
    (big : Fintype.card V + 2 * mass D ≤ mass C + supp D + 1)
    (cut : ∀ P Q, Separated G P Q → 4 * mass D + #(P ∪ Q) ≤ mass C + supp D + 1) :
    Solves G C D := by
  obtain ⟨R, p, o, d, ec, ed, odd⟩ := reserve C D
  subst C D
  have count := odd_count odd
  have size := support_reserve d R
  simp only [mass_add, mass_twice] at big cut
  have pairs : mass d ≤ mass p := by omega
  suffices s : Solves G (twice p + o) d from s.extra (le_refl R)
  by_cases cheap : 2 * mass d ≤ mass p
  · simpa using (bulk c cheap).extra (show (0 : V → ℕ) ≤ o from fun _ => Nat.zero_le _)
  let h := 2 * mass d - mass p
  have hp : h ≤ mass p := by unfold h; omega
  have hd : h ≤ mass d := by unfold h; omega
  apply route c hp hd (by unfold h; omega) odd
  intro P Q sep
  have a := cut P Q sep
  unfold h
  omega

/-- A cut leaves two nonempty sides with no intervening edge. -/
def cutSizes (G : SimpleGraph V) : Set ℕ :=
  {k | ∃ P Q, Separated G P Q ∧ #(P ∪ Q) + k = Fintype.card V}

/-- Minimum vertex cut size, with the standard convention on complete graphs. -/
def connectivity (G : SimpleGraph V) : ℕ :=
  if G = ⊤ then Fintype.card V - 1 else sInf (cutSizes G)

theorem missing_edge (ne : G ≠ ⊤) : ∃ x y, x ≠ y ∧ ¬ G.Adj x y := by
  by_contra! h
  apply ne
  ext x y
  rw [SimpleGraph.top_adj]
  exact ⟨fun a => a.ne, h x y⟩

omit [Fintype V] in
theorem Separated.not_top {P Q : Finset V} (s : Separated G P Q) : G ≠ ⊤ := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, no⟩ := s
  obtain ⟨ne, n⟩ := no x hx y hy
  intro e
  exact n (e.symm ▸ (SimpleGraph.top_adj x y).mpr ne)

theorem Separated.cut {P Q : Finset V} (s : Separated G P Q) :
    Fintype.card V - #(P ∪ Q) ∈ cutSizes G :=
  ⟨P, Q, s, Nat.add_sub_of_le (card_le_univ _)⟩

theorem Separated.size {P Q : Finset V} (s : Separated G P Q) :
    #(P ∪ Q) ≤ Fintype.card V - connectivity G := by
  rw [connectivity, ite_eq_right s.not_top]
  have a := Nat.sInf_le s.cut
  have b := card_le_univ (P ∪ Q)
  omega

theorem cut_attained (ne : G ≠ ⊤) :
    ∃ P Q, Separated G P Q ∧ #(P ∪ Q) + connectivity G = Fintype.card V := by
  obtain ⟨x, y, xy, n⟩ := missing_edge ne
  have s : Separated G {x} {y} := by
    refine ⟨singleton_nonempty _, singleton_nonempty _, ?_⟩
    simpa using And.intro xy n
  rw [connectivity, ite_eq_right ne]
  exact Nat.sInf_mem (s := cutSizes G) ⟨_, s.cut⟩

/-- Threshold before the support discount, for graphs of order at least two. -/
def bound (G : SimpleGraph V) (t : ℕ) :=
  if G = ⊤ then Fintype.card V + 2 * t - 2 else
    max (Fintype.card V + 2 * t - 2) (4 * t + (Fintype.card V - connectivity G) - 2)

theorem upper (c : Common G) (D : V → ℕ) :
    Guarantees G D (bound G (mass D) + 1 - supp D) := by
  intro C ge
  apply solve_of_counts c
  · unfold bound at ge
    split at ge <;> omega
  intro P Q s
  rw [bound, ite_eq_right s.not_top] at ge
  have := s.size
  omega

end
end StrongTarget
