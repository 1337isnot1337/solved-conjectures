import StarGreedy

/-!
# Extending a relation on marked coordinates

Use the order argument of StarFirstLower.lean and the marked alphabets
in trailing.md. The marked coordinates range over a smaller relation.
All other coordinates are unrestricted.
-/

namespace Stars.Extras
open Finset

variable {r n a b p k A D : ℕ} {d : ℕ → ℕ}

private theorem extend_marked (fit : D ≤ n) (M : Finset (Fin r)) (count : M.card = p)
    (C : Finset (Fin p → Fin D))
    (short : p ≤ b → ∀ U : Finset (Fin p), U.card = k → ∀ y, ∀ x ∈ C,
      ((fiber C U x).image fun z => z y).card ≤ A) :
    ∃ R : Finset (Fin r → Fin n), R.card = n^(r-p) * C.card ∧
      (∀ P y, y ∈ M → peak R P y ≤ D) ∧
      (p ≤ b → ∀ P, k ≤ (M ∩ P).card → ∀ y ∈ M, peak R P y ≤ A) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin D) ≤ Fintype.card (Fin n) by simpa using fit)
  let f : Fin p ≃ ↥M := Fintype.equivOfCardEq (by simp [count])
  let row (x : (Fin p → Fin D) × (↥(Mᶜ) → Fin n)) (y : Fin r) :=
    if h : y ∈ M then e (x.1 (f.symm ⟨y,h⟩)) else x.2 ⟨y,mem_compl.mpr h⟩
  have inj : Function.Injective row := by
    intro x z eq
    refine Prod.ext ?_ ?_
    · funext i
      simpa [row, (f i).property] using congrFun eq (f i)
    funext y
    simpa [row, mem_compl.mp y.property] using congrFun eq y.val
  refine ⟨(C ×ˢ univ).image row, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ inj, card_product, card_univ, Fintype.card_fun,
      Fintype.card_coe, card_compl, Fintype.card_fin, Fintype.card_fin, count, mul_comm]
  · intro P y hy
    apply Finset.sup_le
    intro x _
    apply le_trans _ (show (univ.image e).card ≤ D from card_image_le.trans (by simp))
    apply card_le_card
    intro w hw
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
    obtain ⟨u, _, rfl⟩ := mem_image.mp (mem_fiber.mp hv).1
    exact mem_image.mpr ⟨u.1 (f.symm ⟨y,hy⟩), mem_univ _, by simp [row, hy]⟩
  intro pb P big y hy
  let W := univ.filter fun i => (f i).val ∈ P
  have many : k ≤ W.card := by
    have sub : M ∩ P ⊆ W.image (fun i => (f i).val) := by
      intro z hz
      obtain ⟨zm,zp⟩ := mem_inter.mp hz
      refine mem_image.mpr ⟨f.symm ⟨z,zm⟩, ?_, ?_⟩
      · simp [W,zp]
      simp
    exact big.trans ((card_le_card sub).trans card_image_le)
  obtain ⟨U, sub, size⟩ := exists_subset_card_eq many
  apply Finset.sup_le
  intro x hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  let i := f.symm ⟨y,hy⟩
  have bound := short pb U size i u.1 (mem_product.mp hu).1
  refine le_trans ?_ (show (((fiber C U u.1).image fun z => z i).image e).card ≤ A from
    card_image_le.trans bound)
  apply card_le_card
  intro w hw
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
  obtain ⟨inside, agree⟩ := mem_fiber.mp hv
  obtain ⟨t, ht, rfl⟩ := mem_image.mp inside
  have hit : t.1 ∈ fiber C U u.1 := by
    refine mem_fiber.mpr ⟨(mem_product.mp ht).1, ?_⟩
    intro j hj
    simpa [row, (f j).property] using agree _ (mem_filter.mp (sub hj)).2
  exact mem_image.mpr ⟨t.1 i, mem_image_of_mem _ hit, by simp [row, hy, i]⟩

private theorem marked_after {M : Finset (Fin r)} {l : List (Fin r)}
    (nd : l.Nodup) (all : l.toFinset = univ) (out : ¬ M ⊆ (l.take b).toFinset) :
    ∃ j, b < j ∧ j ≤ r ∧ ∃ y ∈ M, l[j-1]? = some y := by
  obtain ⟨y, yc, late⟩ := not_subset.mp out
  have len : l.length = r := by
    rw [← List.toFinset_card_of_nodup nd, all, card_univ, Fintype.card_fin]
  have tail : y ∈ l.drop b := by
    have hit : y ∈ l := List.mem_toFinset.mp (by rw [all]; exact mem_univ _)
    rw [← List.take_append_drop b l, List.mem_append] at hit
    exact hit.resolve_left (fun h => late (List.mem_toFinset.mpr h))
  obtain ⟨k, entry⟩ := List.mem_iff_getElem?.mp tail
  rw [List.getElem?_drop] at entry
  have lt := (List.getElem?_eq_some_iff.mp entry).choose
  exact ⟨b+k+1, by omega, by omega, y, yc, entry⟩

/-- Given p > a marked coordinates, test a marked point after b
whenever possible. Otherwise at least p-(b-a) marked coordinates
are in the prefix through a, so the small support bound applies. -/
theorem marked_lower (pos : ∀ k ∈ Ico 1 r, 0 < d k) (ab : a < b)
    (lo : 1 ≤ a) (br : b < r) (split : 1 < d a) (fit : d a * d b ≤ n)
    (ap : a < p) (pr : p ≤ r) (C : Finset (Fin p → Fin (d a * d b)))
    (short : p ≤ b → ∀ U : Finset (Fin p), U.card = p-(b-a) → ∀ y, ∀ x ∈ C,
      ((fiber C U x).image fun z => z y).card ≤ d a) :
    n^(r-p) * C.card ≤ relationMaximum r n d := by
  obtain ⟨M, _, count⟩ := exists_subset_card_eq
    (show p ≤ (univ : Finset (Fin r)).card by simpa using pr)
  obtain ⟨R, size, wide, narrow⟩ := extend_marked fit M count C short
  apply (relationMaximum_isGreatest r n d
    ⟨a, mem_Ico.mpr ⟨lo,ab.trans br⟩, split⟩).2
  refine ⟨R, ?_, size⟩
  intro l nd all
  by_cases early : M ⊆ (l.take b).toFinset
  · have len : l.length = r := by
      rw [← List.toFinset_card_of_nodup nd, all, card_univ, Fintype.card_fin]
    have take (k : ℕ) (kr : k ≤ r) : (l.take k).toFinset.card = k := by
      rw [List.toFinset_card_of_nodup (show (l.take k).Nodup from nd.take), List.length_take]
      omega
    let P := (l.take a).toFinset
    have small := take b br.le
    have fst : P.card = a := take a (by omega)
    have sub : M ∪ P ⊆ (l.take b).toFinset := union_subset early (by
      intro y hy
      exact List.mem_toFinset.mpr
        ((List.take_sublist_take_left ab.le).subset (List.mem_toFinset.mp hy)))
    have many : p-(b-a) ≤ (M ∩ P).card := by
      have := card_le_card sub
      have := card_union_add_card_inter M P
      omega
    have out : ¬ M ⊆ P := fun h => by have := card_le_card h; omega
    obtain ⟨j, aj, jr, y, hy, entry⟩ := marked_after nd all out
    have factor : d a ≤ blockProduct d a j := by
      rw [show d a = blockProduct d a (a+1) by simp [blockProduct]]
      exact (Nat.le_mul_of_pos_right _ (blockProduct_pos pos (by omega : 1 ≤ a+1) jr)).trans_eq
        (prod_Ico_consecutive d (by omega) aj)
    have pb := count.ge.trans ((card_le_card early).trans_eq small)
    exact ⟨a,j,lo,aj,by simpa using jr,split,y,entry,
      Finset.sup_le_iff.mp ((narrow pb P many y hy).trans factor)⟩
  obtain ⟨j, bj, jr, y, hy, entry⟩ := marked_after nd all early
  have factor : d a * d b ≤ blockProduct d a j := by
    have eq : ∏ k ∈ ({a,b} : Finset ℕ), d k = d a * d b := by simp [ab.ne]
    rw [← eq]
    apply prod_le_prod_of_subset_of_one_le
    · exact insert_subset_iff.mpr ⟨mem_Ico.mpr ⟨le_rfl, ab.trans bj⟩,
        singleton_subset_iff.mpr (mem_Ico.mpr ⟨ab.le, bj⟩)⟩
    intro k hk _
    obtain ⟨ak,kj⟩ := mem_Ico.mp hk
    exact pos k (mem_Ico.mpr ⟨lo.trans ak,kj.trans_le jr⟩)
  exact ⟨a,j,lo,ab.trans bj,by simpa using jr,split,y,entry,
    Finset.sup_le_iff.mp ((wide _ _ hy).trans factor)⟩

end Stars.Extras
