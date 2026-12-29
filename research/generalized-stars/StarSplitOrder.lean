import StarExtraCost

/-!
# Tests forced by a safe suffix

Order the early coordinates as in trailing.md. A suffix safe at the
last degree forces a cheap interior target or a bounded suffix target.
-/

namespace Stars.Extras
open Finset
open Stars.Nested

variable {r n a b : ℕ} {d : ℕ → ℕ} {R : Finset (Fin r → Fin n)}
  {S : Finset (Fin r)}

private theorem no_split (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (active : ∀ k, k ∈ [a,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    {k : ℕ} (ak : a ≤ k) (kr : k < r) (na : k ≠ a) (nb : k ≠ b) :
    d k = 1 := by
  have lo := ((active a).mp (by simp)).1.trans ak
  have one := pos k (mem_Ico.mpr ⟨lo, kr⟩)
  by_contra ne
  have hit := (active k).mpr ⟨lo,kr,by omega⟩
  simp [na,nb] at hit

private theorem product_bound (pos : ∀ k ∈ Ico 1 r, 0 < d k) (ab : a < b)
    (active : ∀ k, k ∈ [a,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    {i j : ℕ} (ai : a ≤ i) (jr : j ≤ r) :
    blockProduct d i j ≤ d a * d b := by
  obtain ⟨lo, ar, _⟩ := (active a).mp (by simp)
  have br := ((active b).mp (by simp)).2.1
  have eq : ∏ k ∈ ({a,b} : Finset ℕ), d k = blockProduct d a r := by
    apply prod_subset
    · exact insert_subset_iff.mpr ⟨mem_Ico.mpr ⟨le_rfl, ar⟩,
        singleton_subset_iff.mpr (mem_Ico.mpr ⟨ab.le, br⟩)⟩
    intro k hk other
    obtain ⟨ak, kr⟩ := mem_Ico.mp hk
    exact no_split pos active ak kr (fun h => other (by simp [h])) (fun h => other (by simp [h]))
  rw [prod_insert (by simp [ab.ne]), prod_singleton] at eq
  rw [eq]
  apply prod_le_prod_of_subset_of_one_le
  · intro k hk
    obtain ⟨ik, kj⟩ := mem_Ico.mp hk
    exact mem_Ico.mpr ⟨ai.trans ik, kj.trans_le jr⟩
  intro k hk _
  obtain ⟨ak, kr⟩ := mem_Ico.mp hk
  exact pos k (mem_Ico.mpr ⟨lo.trans ak, kr⟩)

theorem two_costs (pos : ∀ k ∈ Ico 1 r, 0 < d k) (ab : a < b)
    (active : ∀ k, k ∈ [a,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (obs : Obstructing R d) (size : Sᶜ.card = b)
    (good : safe R (d b) S) (P : Finset (Fin r)) (sub : P ⊆ Sᶜ) (card : P.card = a) :
    (∃ y ∈ Sᶜ \ P, peak R P y ≤ d a) ∨ (∃ y ∈ S, peak R P y ≤ d a * d b) := by
  let u := P.toList ++ (Sᶜ \ P).toList
  let l := u ++ S.toList
  have pre : u.toFinset = Sᶜ := by simp [u, union_sdiff_of_subset sub]
  have nd : u.Nodup := (nodup_toList _).append (nodup_toList _) (by
    intro x xp h
    exact (mem_sdiff.mp (mem_toList.mp h)).2 (mem_toList.mp xp))
  have len : u.length = b := by rw [← List.toFinset_card_of_nodup nd, pre, size]
  have ndl : l.Nodup := nd.append (nodup_toList _) (by
    intro x xu h
    have hx := List.mem_toFinset.mpr xu
    rw [pre] at hx
    exact (mem_compl.mp hx) (mem_toList.mp h))
  have all : l.toFinset = univ := by
    rw [List.toFinset_append, pre, toList_toFinset]
    ext x
    simp only [mem_union, mem_compl, mem_univ, iff_true]
    exact (Classical.em _).symm
  have early : (l.take a).toFinset = P := by
    unfold l u
    rw [List.append_assoc, List.take_left' (by simpa using card : P.toList.length = a), toList_toFinset]
  have middle : (l.take b).toFinset = Sᶜ := by rw [List.take_left' len, pre]
  obtain ⟨i,j,lo,ij,jr,split,y,entry,test⟩ := obs l ndl all
  rw [Fintype.card_fin] at jr
  have which : i = a ∨ i = b := by simpa using (active i).mpr ⟨lo, ij.trans_le jr, split⟩
  have limit : peak R (l.take i).toFinset y ≤ blockProduct d i j := Finset.sup_le test
  by_cases jb : j ≤ b
  swap
  · have hd : y ∈ l.drop b := by
      apply List.mem_of_getElem? (i := j-1-b)
      rw [List.getElem?_drop, show b + (j-1-b) = j-1 by omega, entry]
    rw [List.drop_left' len] at hd
    have ys : y ∈ S := mem_toList.mp hd
    rcases which with ia | ib
    · rw [ia, early] at limit
      exact Or.inr ⟨y,ys,limit.trans (product_bound pos ab active le_rfl jr)⟩
    subst i
    have prod : blockProduct d b j = d b := by
      refine prod_eq_single b ?_ (fun h => (h (mem_Ico.mpr ⟨le_rfl,ij⟩)).elim)
      intro k hk ne
      obtain ⟨bk,kj⟩ := mem_Ico.mp hk
      exact no_split pos active (by omega) (by omega) (by omega) ne
    rw [middle, prod] at limit
    exact False.elim ((good y ys).not_ge limit)
  have ia : i = a := by omega
  subst i
  have ys : y ∈ Sᶜ := by
    rw [← middle, List.mem_toFinset]
    apply List.mem_of_getElem? (i := j-1)
    rw [List.getElem?_take_of_lt (by omega), entry]
  have yp : y ∉ P := by
    have later : y ∈ l.drop a := by
      apply List.mem_of_getElem? (i := j-1-a)
      rw [List.getElem?_drop, show a+(j-1-a) = j-1 by omega, entry]
    have sep : (l.take a ++ l.drop a).Nodup := by simpa using ndl
    rw [← early]
    exact fun h => List.disjoint_of_nodup_append sep (List.mem_toFinset.mp h) later
  have prod : blockProduct d a j = d a := by
    refine prod_eq_single a ?_ (fun h => (h (mem_Ico.mpr ⟨le_rfl, ij⟩)).elim)
    intro k hk ne
    obtain ⟨ak,kj⟩ := mem_Ico.mp hk
    exact no_split pos active ak (by omega) ne (by omega)
  rw [early, prod] at limit
  exact Or.inl ⟨y, mem_sdiff.mpr ⟨ys,yp⟩, limit⟩

end Stars.Extras
