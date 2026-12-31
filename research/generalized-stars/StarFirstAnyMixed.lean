import StarFirstAnyDefs

/-!
# Successive support bounds at two different thresholds

Adapt the projection count of StarNestedCost to a coordinate-dependent
allowance. We can first specify a set of inexpensive coordinates and
then use freeness to finish a disjoint set at a different cost.
-/

namespace Stars.FirstAny
open Finset Stars.Nested

variable {r n L M : ℕ} {R : Finset (Fin r → Fin n)} {S T : Finset (Fin r)}

/-- Starting with the complement of S specified, multiply the individual
allowances over S. Any available coordinate can be selected at each step. -/
private theorem continue_product (price : Fin r → ℕ)
    (step : ∀ U ⊆ S, U.Nonempty → ∃ x ∈ U, peak R Uᶜ x ≤ price x)
    (l : List (Fin r)) (known : l.toFinset = Sᶜ) :
    R.card ≤ (words R l).card * ∏ x ∈ S, price x := by
  induction S using Finset.strongInductionOn generalizing l with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ne
    · rw [prod_empty, mul_one]
      refine le_of_eq (card_image_of_injective _ ?_).symm
      intro u v eq
      exact funext fun x => List.map_eq_map_iff.mp eq x
        (List.mem_toFinset.mp (by simp [known]))
    obtain ⟨x, hx, cost⟩ := step S (Subset.refl _) ne
    have rest := ih _ (erase_ssubset hx) (fun U sub => step U (sub.trans (erase_subset _ _)))
      (l ++ [x]) (by simp [known])
    rw [← known] at cost
    refine rest.trans ((Nat.mul_le_mul_right _ (words_step R l x cost)).trans_eq ?_)
    rw [Nat.mul_assoc, mul_prod_erase _ _ hx]

/-- Freely choose the complement of S before using the support bounds. -/
theorem support_product (price : Fin r → ℕ)
    (step : ∀ U ⊆ S, U.Nonempty → ∃ x ∈ U, peak R Uᶜ x ≤ price x) :
    R.card ≤ n^(r-S.card) * ∏ x ∈ S, price x := by
  have init : (words R []).card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨x, _, rfl⟩ := mem_image.mp hu
    obtain ⟨y, _, rfl⟩ := mem_image.mp hv
    rfl
  have alphabet (P : Finset (Fin r)) (x : Fin r) : peak R P x ≤ n :=
    Finset.sup_le fun _ _ => (card_le_univ _).trans_eq (Fintype.card_fin n)
  have start := words_interval R Sᶜ.toList (Nat.zero_le _) le_rfl
    (fun _ _ _ z _ => alphabet _ z)
  rw [List.take_length, List.take_zero, Nat.sub_zero, length_toList, card_compl,
    Fintype.card_fin] at start
  exact (continue_product price step Sᶜ.toList (toList_toFinset _)).trans
    (Nat.mul_le_mul_right _ (start.trans ((Nat.mul_le_mul_right _ init).trans_eq (one_mul _))))

/-- After specifying the complement of S ∪ T, charge L for each point of S.
Freeness of T supplies its remaining costs, each at most M. -/
theorem mixed_bound (dis : Disjoint S T)
    (early : ∀ y ∈ S, peak R (S ∪ T)ᶜ y ≤ L) (free : Free R M T) :
    R.card ≤ n^(r-S.card-T.card) * L^S.card * M^T.card := by
  let price (x : Fin r) := if x ∈ S then L else M
  have step (U : Finset (Fin r)) (sub : U ⊆ S ∪ T) (ne : U.Nonempty) :
      ∃ x ∈ U, peak R Uᶜ x ≤ price x := by
    by_cases hit : Disjoint U S
    · have ut : U ⊆ T := fun _ hu =>
        (mem_union.mp (sub hu)).resolve_left (disjoint_left.mp hit hu)
      obtain ⟨x, hx⟩ := not_forall.mp (free U ut ne)
      obtain ⟨xu, low⟩ := not_imp.mp hx
      exact ⟨x, xu, by simpa [price, disjoint_left.mp hit xu] using not_lt.mp low⟩
    obtain ⟨x, xu, xs⟩ := not_disjoint_iff.mp hit
    exact ⟨x, xu, by simpa [price, xs] using
      (peak_mono R (compl_le_compl sub) x).trans (early x xs)⟩
  have first : ∏ x ∈ S, price x = L^S.card := by
    rw [← prod_const]
    exact prod_congr rfl fun x hx => ite_eq_left hx
  have last : ∏ x ∈ T, price x = M^T.card := by
    rw [← prod_const]
    exact prod_congr rfl fun x hx => ite_eq_right (disjoint_right.mp dis hx)
  have total := support_product price step
  rwa [card_union_of_disjoint dis, prod_union dis, first, last, ← Nat.sub_sub,
    ← Nat.mul_assoc] at total

/-- One target y of a known point x, followed by a free set of mates. -/
theorem arrow_free_bound {x y : Fin r} (ne : x ≠ y) (price : peak R {x} y ≤ L)
    (hx : x ∉ T) (hy : y ∉ T) (free : Free R M T) :
    R.card ≤ n^(r-T.card-1) * L * M^T.card := by
  have sub : {x} ⊆ (({y} : Finset (Fin r)) ∪ T)ᶜ := by simp [ne,hx]
  have early : ∀ z ∈ ({y} : Finset (Fin r)), peak R ({y} ∪ T)ᶜ z ≤ L := by
    intro z hz
    rw [mem_singleton] at hz
    subst z
    exact (peak_mono R sub _).trans price
  have total := mixed_bound (disjoint_singleton_left.mpr hy) early free
  rwa [card_singleton, pow_one, Nat.sub_sub, Nat.add_comm 1, ← Nat.sub_sub] at total

end Stars.FirstAny
