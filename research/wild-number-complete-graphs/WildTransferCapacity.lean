import WildTransferDefs

/-! # Capacity of valid extensions of a six-set

In each matching, old vertices missed by the internal edges are
paired with distinct outside vertices. Each doubled colour can
therefore disqualify only two extensions, and each missing colour
is unused at just four outside vertices. A slot fee can be paid at
most once because the colour fixes the mate of the old vertex.
-/

namespace WildFour.Factorization.Rooted.Transfer
open Finset WildExtensions

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C]
    (F : Factorization V C) {U X : Finset V}

omit [Fintype C] in
private theorem crossings (U : Finset V) (c : C) :
    ((univ \ U).filter fun x => F.mate c x ∈ U).card =
      U.card - (F.ends U c).card := by
  rw [← card_sdiff_of_subset (show F.ends U c ⊆ U from filter_subset ..)]
  refine card_bij (fun x _ => F.mate c x) ?_ (fun _ _ _ _ h => F.mate_inj c h) ?_
  · intro x hx
    obtain ⟨out, hin⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨hin, by simp [ends, F.invol, (mem_sdiff.mp out).2]⟩
  intro y hy
  obtain ⟨hin, out⟩ := mem_sdiff.mp hy
  have ext : F.mate c y ∉ U := fun h => out (mem_filter.mpr ⟨hin,h⟩)
  exact ⟨F.mate c y, by simp [ext, F.invol, hin], F.invol c y⟩

private theorem outside_card (nv : Fintype.card V = 16) (size : U.card = 6) :
    ((univ : Finset V) \ U).card = 10 := by
  rw [card_sdiff_of_subset (subset_univ _), card_univ, nv, size]

/-- An old double can invalidate at most two of the ten extensions. -/
theorem valid_bound (nv : Fintype.card V = 16) (size : U.card = 6) (nt : F.NoTriple U) :
    10 ≤ (valid F U).card + 2*(F.doubles U).card := by
  classical
  let S := (univ : Finset V) \ U
  have cover : S ⊆ valid F U ∪
      (F.doubles U).biUnion (fun c => S.filter fun x => F.mate c x ∈ U) := by
    intro x hx
    by_cases good : F.NoTriple (insert x U)
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,good⟩)
    refine mem_union_right _ ?_
    unfold NoTriple at good
    push Not at good
    obtain ⟨c,fail⟩ := good
    have old := nt c
    rw [F.insert_count (mem_sdiff.mp hx).2] at fail
    split at fail
    next hit =>
      exact mem_biUnion.mpr ⟨c,mem_filter.mpr ⟨mem_univ _,by omega⟩,mem_filter.mpr ⟨hx,hit⟩⟩
    omega
  rw [← outside_card nv size]
  refine (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_le.trans ?_) _))
  rw [Nat.mul_comm, ← Nat.nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro c hc
  dsimp [S]
  rw [crossings, size, (mem_filter.mp hc).2]

/-- Every missing colour occurs on six of the ten extensions, so
at most four extensions in any selected family can leave it unused. -/
theorem unused_bound (nv : Fintype.card V = 16) (size : U.card = 6) (sub : X ⊆ valid F U)
    (es : V → List ℕ)
    (blank : ∀ x ∈ X, blanks (es x) = ((F.missing U).filter fun c => F.mate c x ∈ U).card) :
    ∑ x ∈ X, ((F.missing U).card - blanks (es x)) ≤ 4*(F.missing U).card := by
  classical
  let S := (univ : Finset V) \ U
  have xs : X ⊆ S := sub.trans (filter_subset _ _)
  have count (x : V) (hx : x ∈ X) :
      (F.missing U).card - blanks (es x) =
      ∑ c ∈ F.missing U, if F.mate c x ∉ U then 1 else 0 := by
    rw [blank x hx, ← card_filter]
    have eq := card_filter_add_card_filter_not (s := F.missing U) (fun c => F.mate c x ∈ U)
    omega
  rw [sum_congr rfl count, sum_comm, Nat.mul_comm, ← Nat.nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro c hc
  rw [← card_filter]
  refine (card_le_card (filter_subset_filter _ xs)).trans ?_
  have eq := card_filter_add_card_filter_not (s := S) (fun x => F.mate c x ∈ U)
  dsimp [S] at eq
  rw [crossings, (mem_filter.mp hc).2, outside_card nv size, size] at eq
  dsimp [S]
  omega

omit [DecidableEq V] [Fintype V] in
/-- Pay each listed fee at most once across the extensions. -/
theorem price_bound (X : Finset V) (r : Row) (es : V → List ℕ)
    (nz : ∀ f ∈ r.fees, f.2.1 ≠ 0)
    (unique : ∀ x ∈ X, ∀ y ∈ X, ∀ i e : ℕ, e ≠ 0 →
      (es x)[i]?.getD 0 = e → (es y)[i]?.getD 0 = e → x = y) :
    ∑ x ∈ X, price r (es x) ≤ (r.fees.map (·.2.2)).sum := by
  unfold price
  generalize r.fees = fs at *
  induction fs with
  | nil => simp
  | cons f fs ih =>
    obtain ⟨i,e,w⟩ := f
    have ne : e ≠ 0 := nz _ List.mem_cons_self
    have once : (X.filter fun x => (es x)[i]?.getD 0 = e).card ≤ 1 := by
      rw [card_le_one]
      intro x hx y hy
      obtain ⟨hx, ex⟩ := mem_filter.mp hx
      obtain ⟨hy, ey⟩ := mem_filter.mp hy
      exact unique x hx y hy i e ne ex ey
    simp only [List.map_cons, List.sum_cons, sum_add_distrib]
    refine Nat.add_le_add ?_ (ih fun q h => nz q (List.mem_cons_of_mem _ h))
    simp only [beq_iff_eq]
    rw [← sum_filter, sum_const, Nat.nsmul_eq_mul]
    exact (Nat.mul_le_mul_right w once).trans_eq (one_mul w)

end WildFour.Factorization.Rooted.Transfer
