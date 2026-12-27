import GrekosExactLimit
import GrekosExactMark

/-!
# Least order and the orders after deletion

One marked deletion with infinitely many gaps and h other protected
elements already force infinitely many omissions at order h−1.
The protected limit supplies these hypotheses once the finite gap
extension is available.
-/

open scoped Pointwise

namespace GrekosExact

variable {h b : ℕ} {A : Set ℕ}

/-- Replace a deleted b by b ones, and pad any other term with zeros. -/
theorem delete_full (zero : 0 ∈ A) (one : 1 ∈ A) (full : h • A = Set.univ) (hb : 1 < b) :
    (h * b) • (A \ {b}) = Set.univ := by
  have z : 0 ∈ A \ {b} := ⟨zero, show 0 ≠ b by omega⟩
  have o : 1 ∈ A \ {b} := ⟨one, hb.ne⟩
  have sub : A ⊆ b • (A \ {b}) := by
    intro x hx
    by_cases eq : x = b
    · subst x
      simpa [nsmul_eq_mul] using Set.nsmul_mem_nsmul (n := b) o
    exact Set.subset_nsmul z (by omega) ⟨hx, eq⟩
  rw [Nat.mul_comm h b, mul_nsmul]
  exact Set.eq_univ_of_forall fun x => Set.nsmul_subset_nsmul_left sub (by rw [full]; exact Set.mem_univ _)

/-- Split off one occurrence of b when no representation avoids it. -/
private theorem split_required {k n : ℕ} (mem : n ∈ (k+1) • A)
    (miss : n ∉ (k+1) • (A \ {b})) : ∃ y ∈ k • A, b + y = n := by
  obtain ⟨x, hx, eq⟩ := rep_iff_mem.mpr mem
  have hit : ∃ i, x i = b := by
    by_contra none
    exact miss (rep_iff_mem.mp ⟨x, fun i => ⟨hx i, fun e => none ⟨i, e⟩⟩, eq⟩)
  obtain ⟨i, hi⟩ := hit
  rw [Fin.sum_univ_succAbove x i, hi] at eq
  exact ⟨_, rep_iff_mem.mp ⟨fun j => x (i.succAbove j), fun _ => hx _, rfl⟩, eq⟩

/-- For a sufficiently large gap N at b, either N−b is missing at order
h−1 or N−c is missing at that order for some c in F.
Indeed, a fixed representation of N−b misses some c in F. A representation
of N−c would need a b and hence would give another one of N−b using c. -/
theorem lower_omissions (hh : 2 ≤ h) (gaps : (h • (A \ {b}))ᶜ.Infinite)
    (F : Finset ℕ) (many : h ≤ F.card)
    (safe : ∀ c ∈ F, c ∈ A \ {b} ∧ Protected h A c) :
    ((h-1) • A)ᶜ.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro r
  obtain ⟨N, miss, high⟩ := gaps.exists_gt (r + b + F.sup id)
  by_cases mem : N-b ∈ (h-1) • A
  · obtain ⟨x, hx, eq⟩ := rep_iff_mem.mpr mem
    have few : (Finset.univ.image x).card < F.card := by
      apply lt_of_le_of_lt Finset.card_image_le
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨c, hc, out⟩ := Finset.exists_mem_notMem_of_card_lt_card few
    have bound : c ≤ F.sup id := Finset.le_sup (f := id) hc
    obtain ⟨cb, protect⟩ := safe c hc
    refine ⟨N-c, ?_, by omega⟩
    intro rep
    have need : N-c ∉ (h-1) • (A \ {b}) := by
      intro avoid
      apply miss
      have add := Set.add_mem_add avoid cb
      rwa [show N-c+c = N by omega, ← succ_nsmul, show h-1+1 = h by omega] at add
    rw [show h-1 = h-2+1 by omega] at rep need
    obtain ⟨y, hy, plus⟩ := split_required rep need
    apply protect y hy
    rw [show c+y = N-b by omega]
    exact rep_iff_mem.mp ⟨x, fun i => ⟨hx i, fun e =>
      out (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, e⟩)⟩, eq⟩
  exact ⟨N-b, mem, by omega⟩

/-- The protected marks in the limit rule out every smaller asymptotic order. -/
theorem least_of_protected (hh : 3 ≤ h) (zero : 0 ∈ A)
    (marks : {b : ℕ | b ∈ A ∧ 1 < b ∧ Protected h A b ∧
      ((2*h-2) • (A \ {b}))ᶜ.Infinite}.Infinite) :
    ∀ k < h, (k • A)ᶜ.Infinite := by
  obtain ⟨b, hb⟩ := marks.nonempty
  obtain ⟨F, sub, size⟩ := (marks.sdiff (Set.finite_singleton b)).exists_subset_card_eq h
  have big : 1 < b := hb.2.1
  have z : 0 ∈ A \ {b} := ⟨zero, show 0 ≠ b by omega⟩
  have gaps : (h • (A \ {b}))ᶜ.Infinite :=
    hb.2.2.2.mono (Set.compl_subset_compl.mpr (Set.nsmul_subset_nsmul_right z (by omega)))
  have safe : ∀ c ∈ F, c ∈ A \ {b} ∧ Protected h A c := by
    intro c hc
    obtain ⟨mark, ne⟩ := sub hc
    exact ⟨⟨mark.1, ne⟩, mark.2.2.1⟩
  have lower := lower_omissions (by omega) gaps F size.ge safe
  intro k hk
  exact lower.mono (Set.compl_subset_compl.mpr (Set.nsmul_subset_nsmul_right zero (by omega)))

/-- Conditional on the single-mark gap extension, one set has least order h
and infinitely many protected marks whose deletions are still bases. -/
theorem least_limit (hh : 3 ≤ h) (gap : GapExtension h) :
    ∃ A : Set ℕ, 0 ∈ A ∧ 1 ∈ A ∧ h • A = Set.univ ∧
      (∀ k < h, (k • A)ᶜ.Infinite) ∧
      {b : ℕ | b ∈ A ∧ 1 < b ∧ Protected h A b ∧
        ((2*h-2) • (A \ {b}))ᶜ.Infinite ∧ (h*b) • (A \ {b}) = Set.univ}.Infinite := by
  obtain ⟨A, zero, one, full, marks⟩ := protected_limit hh (mark_extension hh) gap
  refine ⟨A, zero, one, full, least_of_protected hh zero marks, marks.mono ?_⟩
  exact fun _ hb => ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, delete_full zero one full hb.2.1⟩

end GrekosExact
