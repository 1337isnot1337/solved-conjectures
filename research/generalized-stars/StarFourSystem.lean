import StarFourSystemCount

/-!
# Two adjacent splits followed by three coordinates

Place an outside point just before a rich triple. If every member of the
triple also clears the larger threshold before the outside point is read,
the only possible obstruction is the test of that point itself.
-/

namespace Stars.FourTail
open Finset

variable {r n a : ℕ} {R : Finset (Fin r → Fin n)} {d : ℕ → ℕ}
    {T : Finset (Fin r)} {x : Fin r}

private theorem last_product (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (active : ∀ k, k ∈ [a,a+1] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k) :
    blockProduct d (a+1) r = d (a+1) := by
  have hi := (active (a+1)).mp (by simp)
  refine prod_eq_single (a+1) ?_ (fun h => (h (mem_Ico.mpr ⟨le_rfl, hi.2.1⟩)).elim)
  intro k hk ne
  obtain ⟨lo, kr⟩ := mem_Ico.mp hk
  have positive := pos k (mem_Ico.mpr ⟨by omega, kr⟩)
  by_contra other
  have split := (active k).mpr ⟨by omega, kr, by omega⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at split
  omega

private theorem before_triple (tail : a+4 = r) (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (active : ∀ k, k ∈ [a,a+1] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k) (obs : Obstructing R d)
    (ht : Rich R (d (a+1)) T) (ct : T.card = 3) (out : x ∉ T)
    (high : ∀ y ∈ T, d a * d (a+1) < peak R (insert x T)ᶜ y) :
    peak R (insert x T)ᶜ x ≤ d a := by
  let p := (insert x T)ᶜ.toList
  let l := p ++ x :: T.toList
  have len : p.length = a := by
    rw [length_toList, card_compl, Fintype.card_fin,
      card_insert_of_notMem out, ct]
    omega
  have dis : p.Disjoint (x :: T.toList) := by
    intro y yp yt
    exact mem_compl.mp (mem_toList.mp yp) (by simpa using yt)
  have nd : l.Nodup := (nodup_toList _).append (by simp [out, nodup_toList]) dis
  have enum : l.toFinset = univ := by
    rw [List.toFinset_append, List.toFinset_cons, toList_toFinset, toList_toFinset,
      union_comm, union_compl]
  obtain ⟨i,j,lo,ij,jr,split,y,entry,limit⟩ := obs l nd enum
  rw [Fintype.card_fin] at jr
  have cheap : peak R (l.take i).toFinset y ≤ blockProduct d i j := Finset.sup_le limit
  have cap : peak R (l.take i).toFinset y ≤ blockProduct d i r :=
    cheap.trans ((Nat.le_mul_of_pos_right _ (blockProduct_pos pos (lo.trans ij.le) le_rfl)).trans_eq
      (prod_Ico_consecutive d ij.le jr))
  have hi := (active i).mpr ⟨lo, ij.trans_le jr, split⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  by_cases next : j = a+1
  · have ia : i = a := by omega
    have yx : y = x := by
      rw [next, Nat.add_sub_cancel, List.getElem?_append_right len.le, len,
        Nat.sub_self, List.getElem?_cons_zero] at entry
      exact Option.some.inj entry.symm
    rwa [ia, next, yx, List.take_left' len, toList_toFinset,
      blockProduct, Nat.Ico_succ_singleton, prod_singleton] at cheap
  have later : y ∈ T.toList := by
    apply List.mem_of_getElem? (i := j-1-(a+1))
    rw [show T.toList = l.drop (a+1) by
      rw [← List.drop_drop, List.drop_left' len]; rfl,
      List.getElem?_drop, show a+1+(j-1-(a+1)) = j-1 by omega, entry]
  have last := last_product pos active
  rcases hi with rfl | rfl
  · rw [List.take_left' len, toList_toFinset,
      adjacent_product pos (by simp) active (List.infix_refl _), last] at cap
    exact ((high y (mem_toList.mp later)).not_ge cap).elim
  · have before : (l.take (a+1)).toFinset = Tᶜ := by
      rw [show l = (p ++ [x]) ++ T.toList by simp [l],
        List.take_left' (show (p ++ [x]).length = a+1 by simp [len]),
        List.toFinset_append, toList_toFinset, show [x].toFinset = {x} by simp, union_singleton,
        insert_compl_insert out]
    rw [before, last] at cap
    exact ((ht y (mem_toList.mp later)).not_ge cap).elim

/-- The cost of an outside point given the complement of that point
and a triple rich at the larger threshold. -/
theorem rich_cost (tail : a+4 = r) (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (active : ∀ k, k ∈ [a,a+1] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k) (obs : Obstructing R d)
    {T : Finset (Fin r)} {x : Fin r}
    (ht : Rich R (d a * d (a+1)) T) (ct : T.card = 3) (out : x ∉ T) :
    peak R (insert x T)ᶜ x ≤ d a := by
  have ha := (active a).mp (by simp)
  have sub : d (a+1) ≤ d a * d (a+1) := Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt ha.2.2)
  refine before_triple tail pos active obs (fun y hy => sub.trans_lt (ht y hy)) ct out ?_
  intro y hy
  exact (ht y hy).trans_le (peak_mono R (compl_le_compl (subset_insert x T)) y)

/-- A relation exceeding both suffix volumes gives the two union-closed
families, including exact selection on five points and forbidden nesting. -/
theorem rich_system (tail : a+4 = r) (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (active : ∀ k, k ∈ [a,a+1] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k) (obs : Obstructing R d)
    (big : max (n^a * (d a * d (a+1))^4) (n^(a+1) * d (a+1)^3) < R.card) :
    System (Rich R (d a * d (a+1))) (Rich R (d (a+1))) := by
  obtain ⟨first, second⟩ := max_lt_iff.mp big
  have triple (S : Finset (Fin r)) (cs : S.card = 3) :
      ∃ T ⊆ S, T.Nonempty ∧ Rich R (d (a+1)) T :=
    rich_piece (by rwa [cs, show r-3 = a+1 by omega])
  refine ⟨?_, Rich.union, Rich.union, ?_, triple, ?_, ?_⟩
  · intro S hs y hy
    have ha := (active a).mp (by simp)
    exact (Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt ha.2.2)).trans_lt (hs y hy)
  · intro S cs
    exact rich_piece (by rwa [cs, show r-4 = a by omega])
  · intro S cs
    exact select_exact S 3 (by omega) _ (by simp [Rich]) Rich.union
      (fun P _ cp => triple P (by omega))
  · intro S T hs cs ht ct ts
    obtain ⟨x, xs, out⟩ := exists_mem_notMem_of_card_lt_card (show T.card < S.card by omega)
    have eq : insert x T = S := eq_of_subset_of_card_le (insert_subset xs ts)
      (by rw [card_insert_of_notMem out, ct, cs])
    have cost := before_triple tail pos active obs ht ct out
      (fun y hy => by rw [eq]; exact hs y (ts hy))
    rw [eq] at cost
    have hb := (active (a+1)).mp (by simp)
    exact (hs x xs).not_ge (cost.trans (Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt hb.2.2)))

end Stars.FourTail
