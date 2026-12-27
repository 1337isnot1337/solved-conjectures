import GSFourLowerOrder

/-!
# The additional lower bound when four positions remain after the first split

For rank eight or nine, split the coordinates into consecutive groups
of three, with the last group of size two or three. Requiring all sums
to belong to a single class gives the additional term in four-tail.md.
Other levels can have arbitrary positive degrees.
-/

namespace Stars.FourLower
open Finset

variable {r n : ℕ}

private theorem partition (lo : 8 ≤ r) (hi : r ≤ 9) :
    ∃ (c : Fin r → Fin 3) (p : Fin 3 → Fin r),
      (∀ i, c (p i) = i) ∧ ∀ i, (group c i).card ≤ 3 := by
  let c := fun x : Fin r => (⟨x.val / 3, by omega⟩ : Fin 3)
  let p := fun i : Fin 3 => (⟨i.val * 3, by omega⟩ : Fin r)
  refine ⟨c,p,?_,?_⟩
  · intro i
    apply Fin.ext
    dsimp only [c,p]
    omega
  intro i
  let f := fun x : Fin r => (⟨x.val % 3, by omega⟩ : Fin 3)
  rw [← Fintype.card_fin 3, ← card_univ]
  apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
  intro x hx y hy eq
  have div := congrArg Fin.val ((mem_group.mp hx).trans (mem_group.mp hy).symm)
  have rem := congrArg Fin.val eq
  dsimp only [c,f] at div rem
  exact Fin.ext (by omega)

/-- The group sums use exactly D symbols, in classes of size min(A,B). -/
theorem grouped_relation (d : ℕ → ℕ) (lo : 8 ≤ r) (hi : r ≤ 9)
    (pos : ∀ i ∈ Ico 1 r, 0 < d i)
    (fst : 1 < d (r-4)) (snd : 1 < d (r-3))
    (fit : d (r-4) * d (r-3) ≤ n) :
    ∃ R : Finset (Fin r → Fin n), Obstructing R d ∧
      R.card = n^(r-3) * (d (r-4) * d (r-3)) * (min (d (r-4)) (d (r-3)))^2 := by
  have npos := lt_of_lt_of_le (Nat.mul_pos (Nat.zero_lt_of_lt fst)
    (Nat.zero_lt_of_lt snd)) fit
  let : NeZero n := ⟨npos.ne'⟩
  let k := max (d (r-4)) (d (r-3))
  let j := min (d (r-4)) (d (r-3))
  have size : k*j = d (r-4) * d (r-3) := by
    rcases le_total (d (r-4)) (d (r-3)) with h | h
    · simp [k,j,max_eq_right h,min_eq_left h,mul_comm]
    · simp [k,j,max_eq_left h,min_eq_right h]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k × Fin j) ≤ Fintype.card (Fin n) by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, size]
      exact fit)
  obtain ⟨c,p,hp,small⟩ := partition lo hi
  obtain ⟨R,link,count⟩ := linked_relation c p hp e
  refine ⟨R,?_,by rw [count,size]⟩
  have eq : r-4+1 = r-3 := by omega
  exact link.obstructing small (a := r-4) (by omega) (by omega) pos fst
    (by rw [eq]; exact snd) (by rw [eq]; exact size) (min_le_left _ _)
    (by rw [eq]; exact min_le_right _ _)

/-- Exact cardinality of the construction yields a lower bound for the
relation maximum. The second inequality transfers it to a hypergraph. -/
theorem grouped_lower (d : ℕ → ℕ) (lo : 8 ≤ r) (hi : r ≤ 9)
    (pos : ∀ i ∈ Ico 1 r, 0 < d i)
    (fst : 1 < d (r-4)) (snd : 1 < d (r-3))
    (fit : d (r-4) * d (r-3) ≤ n) (room : r ≤ n) :
    n^(r-3) * (d (r-4) * d (r-3)) * (min (d (r-4)) (d (r-3)))^2 ≤
      relationMaximum r n d ∧
    relationMaximum r n d ≤ realizationFactor r * starMaximum r n d := by
  have split : ∃ i ∈ Ico 1 r, 1 < d i := ⟨r-4, mem_Ico.mpr ⟨by omega, by omega⟩, fst⟩
  exact ⟨(relationMaximum_isGreatest r n d split).2
      (grouped_relation d lo hi pos fst snd fit),
    (maxima_reduction r n d room pos split).2⟩

end Stars.FourLower
