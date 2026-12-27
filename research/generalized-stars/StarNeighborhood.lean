import StarPointwise

/-!
# Edges meeting a closed neighbourhood

This is the uniform-family version of Lemma 2 of Ting-Wei Chao and
Zichao Dong, *A simple proof of the Gan–Loh–Sudakov conjecture*
(arXiv:2201.05181). Here the closed neighbourhood of v is v together
with the vertices sharing some edge with v.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] {E : Finset (Finset A)} {r : ℕ}

private theorem sum_by_vertex (V : Finset A) (j : ℕ) (f : Finset A → Finset A)
    (sub : ∀ X, f X ⊆ X) :
    ∑ v ∈ V, ((powersetCard j V).filter fun X => v ∈ f X).card =
      ∑ X ∈ powersetCard j V, (f X).card := by
  calc
    _ = ∑ X ∈ powersetCard j V, (V.filter fun v => v ∈ f X).card := by
      simp only [card_filter]
      exact sum_comm
    _ = _ := sum_congr rfl fun X hx => by
      rw [filter_mem_eq_of_subset ((sub X).trans (mem_powersetCard.mp hx).1)]

/-- Sum the local inequality over (r+1)-sets. For a pair (v,e) with
v outside the edge e, the corresponding set is obtained by adjoining v.
Pairs with v in e are counted directly inside the neighbourhood. -/
private theorem neighbourhood_bounds (u : Uniform E r) (hr : 3 ≤ r)
    (V : Finset A) (sub : ∀ e ∈ E, e ⊆ V) :
    let a := ∑ v ∈ V, (E.filter fun e => ¬ Disjoint e (linkBlock E {v})).card
    let b := ∑ v ∈ V, (linkBlock E {v}).card.choose r
    a ≤ b ∧ (a = b →
      ∀ v ∈ V, ∀ F : Finset A, F.card = r → v ∈ F → F ⊆ linkBlock E {v} → F ∈ E) := by
  let N (v : A) := linkBlock E {v}
  let hits (v : A) := E.filter fun e => ¬ Disjoint e (N v)
  let slots (v : A) := powersetCard r (N v)
  let T := powersetCard (r+1) V
  let L (X : Finset A) := X.filter fun v => X.erase v ∈ E ∧ ¬ Disjoint (X.erase v) (N v)
  let R (X : Finset A) := X.filter fun v => X ⊆ N v
  have direct (v : A) : (hits v).filter (v ∈ ·) ⊆ (slots v).filter (v ∈ ·) := by
    intro e he
    obtain ⟨hit, ve⟩ := mem_filter.mp he
    have edge := (mem_filter.mp hit).1
    exact mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨subset_linkBlock_of_edge edge (singleton_subset_iff.mpr ve), u e edge⟩, ve⟩
  have left (v : A) (hv : v ∈ V) :
      ((hits v).filter (v ∉ ·)).card ≤ (T.filter fun X => v ∈ L X).card := by
    apply card_le_card_of_injOn (insert v)
    · intro e he
      obtain ⟨hit, out⟩ := mem_filter.mp he
      have edge := (mem_filter.mp hit).1
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hv (sub e edge),
        by rw [card_insert_of_notMem out, u e edge]⟩, mem_filter.mpr ⟨mem_insert_self .., ?_⟩⟩
      rw [erase_insert out]
      exact mem_filter.mp hit
    intro e he f hf eq
    have h := congrArg (fun X : Finset A => X.erase v) eq
    simpa only [erase_insert (mem_filter.mp he).2, erase_insert (mem_filter.mp hf).2] using h
  have right (v : A) :
      (T.filter fun X => v ∈ R X).card ≤ ((slots v).filter (v ∉ ·)).card := by
    apply card_le_card_of_injOn (fun X => X.erase v)
    · intro X hx
      obtain ⟨tx, mem⟩ := mem_filter.mp hx
      obtain ⟨vx, inside⟩ := mem_filter.mp mem
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset ..).trans inside,
        by rw [card_erase_of_mem vx, (mem_powersetCard.mp tx).2, Nat.add_sub_cancel]⟩,
        notMem_erase _ _⟩
    intro X hx Y hy eq
    have h := congrArg (insert v) eq
    have vx := (mem_filter.mp (mem_filter.mp hx).2).1
    have vy := (mem_filter.mp (mem_filter.mp hy).2).1
    simpa only [insert_erase vx, insert_erase vy] using h
  have outside : ∑ v ∈ V, ((hits v).filter (v ∉ ·)).card ≤
      ∑ v ∈ V, ((slots v).filter (v ∉ ·)).card := by
    refine (sum_le_sum left).trans (le_trans ?_ (sum_le_sum fun v _ => right v))
    rw [sum_by_vertex V (r+1) L (fun _ => filter_subset ..),
      sum_by_vertex V (r+1) R (fun _ => filter_subset ..)]
    exact sum_le_sum fun X hx => pointwise hr X (mem_powersetCard.mp hx).2
  have upper (v : A) (_ : v ∈ V) := card_le_card (direct v)
  have inside := sum_le_sum upper
  have split (S : A → Finset (Finset A)) :
      ∑ v ∈ V, (S v).card = (∑ v ∈ V, ((S v).filter (v ∈ ·)).card) +
        ∑ v ∈ V, ((S v).filter (v ∉ ·)).card := by
    rw [← sum_add_distrib]
    simp only [card_filter_add_card_filter_not]
  have capacity : ∑ v ∈ V, (N v).card.choose r = ∑ v ∈ V, (slots v).card := by
    simp only [slots, card_powersetCard]
  change (∑ v ∈ V, (hits v).card) ≤ (∑ v ∈ V, (N v).card.choose r) ∧
    ((∑ v ∈ V, (hits v).card) = (∑ v ∈ V, (N v).card.choose r) → _)
  rw [capacity, split hits, split slots]
  refine ⟨Nat.add_le_add inside outside, ?_⟩
  intro eq v hv F size vf subF
  have all := (sum_eq_sum_iff_of_le upper).mp (le_antisymm inside (by omega))
  have same := eq_of_subset_of_card_le (direct v) (all v hv).ge
  have hit : F ∈ (hits v).filter (v ∈ ·) := by
    rw [same]
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subF, size⟩, vf⟩
  exact (mem_filter.mp (mem_filter.mp hit).1).1

/-- The Chao–Dong sum inequality for edges of a uniform family. -/
theorem neighbourhood_sum (u : Uniform E r) (hr : 3 ≤ r)
    (V : Finset A) (sub : ∀ e ∈ E, e ⊆ V) :
    ∑ v ∈ V, (E.filter fun e => ¬ Disjoint e (linkBlock E {v})).card ≤
      ∑ v ∈ V, (linkBlock E {v}).card.choose r :=
  (neighbourhood_bounds u hr V sub).1

/-- Equality forces every possible edge through each vertex inside its
closed neighbourhood, since the direct inclusions must be equalities. -/
theorem neighbourhood_full (u : Uniform E r) (hr : 3 ≤ r) (V : Finset A)
    (sub : ∀ e ∈ E, e ⊆ V)
    (eq : ∑ v ∈ V, (E.filter fun e => ¬ Disjoint e (linkBlock E {v})).card =
      ∑ v ∈ V, (linkBlock E {v}).card.choose r) :
    ∀ v ∈ V, ∀ F : Finset A, F.card = r → v ∈ F → F ⊆ linkBlock E {v} → F ∈ E :=
  (neighbourhood_bounds u hr V sub).2 eq

/-- Some closed neighbourhood meets no more edges than the number of
r-subsets it contains. This also holds if E is empty or V has isolated vertices. -/
theorem small_neighbourhood (u : Uniform E r) (hr : 3 ≤ r) (V : Finset A)
    (ne : V.Nonempty) (sub : ∀ e ∈ E, e ⊆ V) :
    ∃ v ∈ V, (E.filter fun e => ¬ Disjoint e (linkBlock E {v})).card ≤
      (linkBlock E {v}).card.choose r :=
  exists_le_of_sum_le ne (neighbourhood_sum u hr V sub)

end Stars
