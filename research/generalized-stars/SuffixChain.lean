import SuffixEntropy

/-!
# One coordinate order for a chain of safe suffixes

The first suffix is selected at its exact size. At every adjacent pair
the gap is the difference of the requested sizes. We order the smaller
suffix recursively and prepend just the coordinates that were removed.
All entropy increments are evaluated in the original ground set.
-/

namespace Stars
open Finset

variable {V R : Type*} [DecidableEq V] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {H : Finset V → R} {N : R} {Ω U T : Finset V}

/-- Consecutive pairs record the suffix size and its logarithmic threshold.
Both terms of the one-step bound are strictly below the full value. -/
def Step (H : Finset V → R) (N : R) (Ω : Finset V) (q t : ℕ × R) : Prop :=
  0 < t.1 ∧ t.1 < q.1 ∧ q.2 ≤ N ∧ t.2 ≤ q.2 ∧
    max (((Ω.card : R) - q.1) * N + q.1 * q.2)
        (((Ω.card : R) - 1) * N + q.2 - ((q.1 : R) - 1) * (q.2 - t.2) / ↑(q.1 - t.1)) <
      H Ω

private theorem extend_order {l : List V} (sub : T ⊆ U) (nd : l.Nodup) (eq : l.toFinset = T) :
    ∃ L : List V, L.Nodup ∧ L.toFinset = U ∧ List.IsSuffix l L := by
  have sep : (U \ T).toList.Disjoint l := by
    intro x hx xl
    apply (mem_sdiff.mp (mem_toList.mp hx)).2
    rw [← eq]
    exact List.mem_toFinset.mpr xl
  refine ⟨(U \ T).toList ++ l, (nodup_toList _).append nd sep, ?_, List.suffix_append _ _⟩
  rw [List.toFinset_append, toList_toFinset, eq, sdiff_union_of_subset sub]

/-- First order the points of the current suffix alone. -/
private theorem nested_order (h : Polymatroid H N) (q : ℕ × R) (tail : List (ℕ × R))
    (sub : U ⊆ Ω) (size : U.card = q.1) (safe : Safe H Ω q.2 U)
    (steps : (q :: tail).IsChain (Step H N Ω)) :
    ∃ l : List V, l.Nodup ∧ l.toFinset = U ∧
      ∀ v ∈ q :: tail, ∃ s : List V, List.IsSuffix s l ∧ s.length = v.1 ∧ Safe H Ω v.2 s.toFinset := by
  induction tail generalizing q U with
  | nil =>
    refine ⟨U.toList, nodup_toList _, toList_toFinset _, ?_⟩
    intro v hv
    obtain rfl := List.mem_singleton.mp hv
    exact ⟨U.toList, List.suffix_refl _, by rwa [length_toList], by rwa [toList_toFinset]⟩
  | cons t rest ih =>
    obtain ⟨⟨pos, lt, hd, hb, large⟩, next⟩ := List.isChain_cons_cons.mp steps
    obtain ⟨T, tu, count, good⟩ := suffix_step h sub (q.1 - t.1)
      (by omega) (by omega) hd hb safe (by rwa [size])
    obtain ⟨l, nd, eq, smaller⟩ := ih t (tu.trans sub) (by omega) good next
    obtain ⟨L, ndL, eqL, last⟩ := extend_order tu nd eq
    refine ⟨L, ndL, eqL, ?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨L, List.suffix_refl _, by rw [← List.toFinset_card_of_nodup ndL, eqL, size],
        by rwa [eqL]⟩
    obtain ⟨s, suffix, len, high⟩ := smaller v hv
    exact ⟨s, suffix.trans last, len, high⟩

/-- One permutation of Ω realizes all prescribed suffix lengths. At each
cut every remaining point has marginal value above the threshold given
the actual prefix of that permutation. -/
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
  obtain ⟨U, sub, size, safe⟩ := initial_suffix h Ω q.1 hm _ rfl large
  obtain ⟨u, nd, eq, all⟩ := nested_order h q tail sub size safe steps
  obtain ⟨l, ndl, eql, last⟩ := extend_order sub nd eq
  refine ⟨l, ndl, eql, ?_⟩
  intro v hv
  obtain ⟨s, suffix, len, high⟩ := all v hv
  obtain ⟨p, rfl⟩ := suffix.trans last
  have cut : p.length = Ω.card - v.1 := by
    have length := List.toFinset_card_of_nodup ndl
    rw [eql, List.length_append, len] at length
    omega
  have dis : Disjoint p.toFinset s.toFinset := by
    refine disjoint_left.mpr fun x hx hs => ?_
    exact List.disjoint_of_nodup_append ndl (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hs)
  have outside : Ω \ s.toFinset = p.toFinset := by
    rw [← eql, List.toFinset_append, union_sdiff_right, sdiff_eq_self_of_disjoint dis]
  rw [List.drop_left' cut, List.take_left' cut]
  refine ⟨len, high, ?_⟩
  intro x hx
  rw [← outside]
  exact high x (List.mem_toFinset.mpr hx)

end Stars
