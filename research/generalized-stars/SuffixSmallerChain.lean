import SuffixSmallerStep

/-!
# Nested suffixes for the improved loss estimate

As in SuffixChain, every conditional marginal uses the complement in the
original ground set. The new step compares the full value with the bound
from the smaller conditional loss functions.
-/

namespace Stars.Smaller
open Finset

variable {V R : Type*} [DecidableEq V] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {H : Finset V → R} {N : R} {Ω U : Finset V}

/-- Adjacent suffixes, with their sizes and logarithmic thresholds. -/
def Step (H : Finset V → R) (N : R) (Ω : Finset V) (q t : ℕ × R) : Prop :=
  0 < t.1 ∧ t.1 < q.1 ∧ q.2 ≤ N ∧ t.2 ≤ q.2 ∧
    (Ω.card : R) * N - rate q.1 (q.1 - t.1) (N - q.2) (N - t.2) < H Ω

/-- Choose the largest requested suffix inside U, order it recursively,
then prepend all unused coordinates. -/
private theorem nested_order (h : Polymatroid H N) (levels : List (ℕ × R)) (sub : U ⊆ Ω)
    (first : ∀ q tail, levels = q :: tail → ∃ T ⊆ U, T.card = q.1 ∧ Safe H Ω q.2 T)
    (steps : levels.IsChain (Step H N Ω)) :
    ∃ l : List V, l.Nodup ∧ l.toFinset = U ∧
      ∀ v ∈ levels, ∃ s : List V, List.IsSuffix s l ∧ s.length = v.1 ∧ Safe H Ω v.2 s.toFinset := by
  induction levels generalizing U with
  | nil => exact ⟨U.toList, nodup_toList _, toList_toFinset _, by simp⟩
  | cons q tail ih =>
    obtain ⟨T, tu, size, good⟩ := first q tail rfl
    have next : ∀ t rest, tail = t :: rest → ∃ W ⊆ T, W.card = t.1 ∧ Safe H Ω t.2 W := by
      rintro t rest rfl
      obtain ⟨⟨pos, lt, hd, hb, large⟩, _⟩ := List.isChain_cons_cons.mp steps
      obtain ⟨W, wt, card, safe⟩ := suffix_step h (tu.trans sub) (q.1 - t.1)
        (by omega) (by omega) hd hb good (by rwa [size])
      exact ⟨W, wt, by omega, safe⟩
    obtain ⟨l, nd, eq, smaller⟩ := ih (tu.trans sub) next steps.tail
    have sep : (U \ T).toList.Disjoint l := by
      intro x hx xl
      apply (mem_sdiff.mp (mem_toList.mp hx)).2
      rw [← eq]
      exact List.mem_toFinset.mpr xl
    refine ⟨(U \ T).toList ++ l, (nodup_toList _).append nd sep, ?_, ?_⟩
    · rw [List.toFinset_append, toList_toFinset, eq, sdiff_union_of_subset tu]
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨l, List.suffix_append _ _, by rw [← List.toFinset_card_of_nodup nd, eq, size],
        by rwa [eq]⟩
    obtain ⟨s, suffix, len, high⟩ := smaller v hv
    exact ⟨s, suffix.trans (List.suffix_append _ _), len, high⟩

/-- One permutation realizes all requested suffixes with the required
marginal bounds after their respective prefixes. -/
theorem suffix_chain (h : Polymatroid H N) (Ω : Finset V) (q : ℕ × R)
    (tail : List (ℕ × R)) (hm : q.1 ≤ Ω.card)
    (large : ((Ω.card : R) - ↑(min (Ω.card - q.1 + 1) q.1)) * N +
      ↑(min (Ω.card - q.1 + 1) q.1) * q.2 < H Ω)
    (steps : (q :: tail).IsChain (Step H N Ω)) :
    ∃ l : List V, l.Nodup ∧ l.toFinset = Ω ∧ ∀ v ∈ q :: tail,
      (l.drop (Ω.card - v.1)).length = v.1 ∧
      Safe H Ω v.2 (l.drop (Ω.card - v.1)).toFinset ∧
      ∀ x ∈ l.drop (Ω.card - v.1),
        v.2 < H (insert x (l.take (Ω.card - v.1)).toFinset) -
          H (l.take (Ω.card - v.1)).toFinset := by
  obtain ⟨l, nd, eq, all⟩ := nested_order h (q :: tail) (Subset.refl Ω)
    (by
      rintro _ _ ⟨⟩
      exact initial_suffix h Ω q.1 hm _ rfl large) steps
  refine ⟨l, nd, eq, ?_⟩
  intro v hv
  obtain ⟨s, ⟨p, rfl⟩, len, high⟩ := all v hv
  have cut : p.length = Ω.card - v.1 := by
    have length := List.toFinset_card_of_nodup nd
    rw [eq, List.length_append, len] at length
    omega
  have dis : Disjoint p.toFinset s.toFinset := by
    refine disjoint_left.mpr fun x hx hs => ?_
    exact List.disjoint_of_nodup_append nd (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hs)
  have outside : Ω \ s.toFinset = p.toFinset := by
    rw [← eq, List.toFinset_append, union_sdiff_right, sdiff_eq_self_of_disjoint dis]
  rw [List.drop_left' cut, List.take_left' cut]
  refine ⟨len, high, ?_⟩
  intro x hx
  rw [← outside]
  exact high x (List.mem_toFinset.mpr hx)

end Stars.Smaller
