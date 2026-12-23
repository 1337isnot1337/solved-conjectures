import TriangleEdgeCubic

/-! Splitting off regular parts and locating a mixed degree pattern. -/

open Finset SimpleGraph
open scoped Classical
namespace TriangleFreeIndependenceRatio.Edge
noncomputable section

universe u
variable {V : Type u} {G : SimpleGraph V} {S T A B : Finset V} {v w x y z : V}

/-- If no edge leaves A inside S, combine independent sets on the two sides. -/
theorem split_score (sub : A ⊆ S)
    (closed : ∀ x ∈ A, ∀ y ∈ nb G S x, y ∈ A) :
    score G 6 A + score G 6 (S \ A) ≤ score G 6 S := by
  have sum : ∑ x ∈ A, d G S x = 2 * e G A := by
    rw [← sum_d]
    apply sum_congr rfl
    exact fun x hx => (d_same sub (fun y hy a => closed x hx y (mem_nb.mpr ⟨hy, a⟩))).symm
  have edges := edges_split G sub
  obtain ⟨I, hi, ind, ci⟩ := attain G A
  obtain ⟨J, hj, jnd, cj⟩ := attain G (S \ A)
  have dis : Disjoint I J := disjoint_left.mpr fun _ i j => (mem_sdiff.mp (hj j)).2 (hi i)
  have no : ∀ x ∈ I, ∀ y ∈ J, ¬G.Adj x y := by
    intro x hx y hy a
    obtain ⟨hy', n⟩ := mem_sdiff.mp (hj hy)
    exact n (closed _ (hi hx) _ (mem_nb.mpr ⟨hy', a⟩))
  have h : G.IsIndepSet ((I ∪ J : Finset V) : Set V) := by
    apply indep_iff.mpr
    intro x hx y hy
    rcases mem_union.mp hx with i|i <;> rcases mem_union.mp hy with j|j
    · exact indep_iff.mp ind _ i _ j
    · exact no _ i _ j
    · exact fun a => no _ j _ i a.symm
    · exact indep_iff.mp jnd _ i _ j
  have a := alpha_le (union_subset (Subset.trans hi sub) (Subset.trans hj sdiff_subset)) h
  rw [card_union_of_disjoint dis] at a
  have n := card_sdiff_add_card_eq_card sub
  unfold score
  omega

/-- A nonempty degree class with no outgoing edges can be considered separately. -/
theorem regular_class {k : ℕ} (pr : Prior G 6 S) (ex : ∃ x ∈ S, d G S x = k)
    (closed : ∀ x ∈ S, d G S x = k → ∀ y ∈ nb G S x, d G S y = k) :
    ∃ A ⊆ S, A.Nonempty ∧ (∀ x ∈ A, d G A x = k) ∧
      (∀ x ∈ A, d G S x = k) ∧ score G 6 A ≤ score G 6 S := by
  let A := S.filter fun x => d G S x = k
  obtain ⟨x, hx, dx⟩ := ex
  have sub : A ⊆ S := filter_subset ..
  have ne : A.Nonempty := ⟨x, mem_filter.mpr ⟨hx, dx⟩⟩
  have closeA : ∀ x ∈ A, ∀ y ∈ nb G S x, y ∈ A := by
    intro u hu y hy
    exact mem_filter.mpr ⟨(mem_nb.mp hy).1, closed u (sub hu) (mem_filter.mp hu).2 y hy⟩
  have h := pr _ (sdiff_ssubset sub ne)
  have := split_score sub closeA
  refine ⟨A, sub, ne, ?_, fun _ hu => (mem_filter.mp hu).2, by omega⟩
  intro u hu
  exact (d_same sub (fun y hy a => closeA u hu y (mem_nb.mpr ⟨hy, a⟩))).trans
    (mem_filter.mp hu).2

theorem regular_part {k : ℕ} (pr : Prior G 6 S) (ex : ∃ x ∈ S, d G S x = k)
    (closed : ∀ x ∈ S, d G S x = k → ∀ y ∈ nb G S x, d G S y = k)
    (p : ∀ A ⊆ S, A.Nonempty → (∀ x ∈ A, d G A x = k) → 0 < score G 6 A) :
    0 < score G 6 S := by
  obtain ⟨A, sub, ne, reg, _, le⟩ := regular_class pr ex closed
  exact lt_of_lt_of_le (p A sub ne reg) le

theorem regular_whole {k : ℕ} (pr : Prior G 6 S) (ex : ∃ x ∈ S, d G S x = k)
    (closed : ∀ x ∈ S, d G S x = k → ∀ y ∈ nb G S x, d G S y = k)
    (neg : score G 6 S < 0) : ∀ x ∈ S, d G S x = k := by
  obtain ⟨A, sub, _, _, orig, le⟩ := regular_class pr ex closed
  intro v hv
  by_contra nk
  have n : A ⊂ S := (ssubset_iff_of_subset sub).mpr
    ⟨v, hv, fun h => nk (orig v h)⟩
  exact neg.not_ge ((pr A n).trans le)

/-- Under the weight cap 10 a vertex of degree three that sees a higher
degree has exactly one such neighbour. -/
theorem mixed (low : MinDegreeAtLeast G S 3) (dv : d G S v = 3) (cap : weight G S v ≤ 10)
    (hx : x ∈ nb G S v) (dx : d G S x ≠ 3) :
    weight G S v = 10 ∧ ∃ y ∈ nb G S v, d G S y = 3 := by
  have h₂ : #((nb G S v).erase x) = 2 := by
    rw [card_erase_of_mem hx, show #(nb G S v) = 3 from dv]
  obtain ⟨y, z, ne, eq⟩ := card_eq_two.mp h₂
  have hy : y ∈ (nb G S v).erase x := by simp [eq]
  have hz : z ∈ (nb G S v).erase x := by simp [eq]
  have w : weight G S v = d G S x + (d G S y + d G S z) := by
    unfold weight
    rw [← add_sum_erase _ _ hx, eq]
    simp [ne]
  have l₁ := low x (mem_nb.mp hx).1
  have l₂ := low y (mem_nb.mp (mem_erase.mp hy).2).1
  have l₃ := low z (mem_nb.mp (mem_erase.mp hz).2).1
  exact ⟨by omega, y, (mem_erase.mp hy).2, by omega⟩

theorem mixed_child (ht : G.CliqueFree 3)
    (cap : ∀ x ∈ S, d G S x = 3 → weight G S x ≤ 10)
    (hv : v ∈ S) (dv : d G S v = 3)
    (hy : y ∈ nb G S v) (dy : d G S y = 3) :
    ¬MinDegreeAtLeast G (rest G S v) 3 := by
  intro h
  obtain ⟨ys, vy⟩ := mem_nb.mp hy
  have k : v ∈ nb G S y := mem_nb.mpr ⟨hv, vy.symm⟩
  have h₂ : #((nb G S y).erase v) = 2 := by
    rw [card_erase_of_mem k, show #(nb G S y) = 3 from dy]
  have four : ∀ z ∈ (nb G S y).erase v, 4 ≤ d G S z := by
    intro z hz
    obtain ⟨zv, a⟩ := mem_erase.mp hz
    obtain ⟨zs, yz⟩ := mem_nb.mp a
    have := h _ (outside ht vy yz zs zv)
    have := lost (smaller G hv).1 ys (away vy) yz.symm
    omega
  have n := sum_le_sum four
  rw [sum_const, h₂, smul_eq_mul] at n
  have m := cap y ys dy
  unfold weight at m
  rw [← add_sum_erase _ _ k] at m
  omega

end
end TriangleFreeIndependenceRatio.Edge
