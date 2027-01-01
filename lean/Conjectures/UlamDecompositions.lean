/-
Common edge decompositions of graphs: partial formalization of the theorem in
`results/chung-erdos-graham-ulam-decompositions`.

* `familyValue_mem_kGraphMinima`: for every `k ≥ 3` and large `n` there is a family of
  `k` graphs with a common number of edges which needs exactly
  `⌊(3n − 1 − √(n − 1)) / 4⌋` parts.
* `familyValue_mem_fullFamilyMinima`: the graphs with `n − 1` edges together need exactly
  that many.
* `minimum_le_familyValue`: no family needs more when its graphs have at most
  `n − 3 + oddMax n` edges.
* `exists_pair_minimum`: some two graphs need at least `⌊(2n − 1) / 3⌋` parts.

The matching upper bounds over all edge counts are not formalized.
-/
import Conjectures.UlamDecompositions.Upper

namespace UlamDecompositions

variable {n : ℕ}

theorem familyValue_mem_kGraphMinima (k : ℕ) (hk : 3 ≤ k) (hn : max 20 k ≤ n) :
    familyValue n ∈ kGraphMinima n k := by
  have h20 : 20 ≤ n := le_trans (le_max_left _ _) hn
  obtain ⟨s, ⟨m, F, hF, hFc, hs⟩, hle, hm⟩ :
      ∃ s, (∃ m F, F ⊆ graphsWithEdges n m ∧ Nat.card F = k ∧
        IsLeast (commonPieceCounts F) s) ∧ familyValue n ≤ s ∧ s ≤ familyValue n := by
    obtain ⟨F, hF, hFc, s, hs, hle⟩ := exists_hard_family k hk n hn
    obtain ⟨r, hr, hrv⟩ := upper_small h20 (le_refl (n - 1))
    exact ⟨s, ⟨n - 1, F, hF, hFc, hs⟩, hle, (hs.2 (commonPieceCounts_anti hF hr)).trans hrv⟩
  obtain rfl : s = familyValue n := le_antisymm hm hle
  exact ⟨m, F, hF, hFc, hs⟩

theorem familyValue_mem_fullFamilyMinima (hn : 20 ≤ n) :
    familyValue n ∈ fullFamilyMinima n := by
  obtain ⟨F, hF, _, s, hs, hle⟩ := exists_hard_family 3 le_rfl n (by omega)
  have hne : (graphsWithEdges n (n - 1)).Nonempty := by
    refine ⟨graph (star ⟨0, by omega⟩), ?_⟩
    exact (card_edges _).symm.trans (by rw [edges_graph (star_loopless _), card_star])
  obtain ⟨t, ht⟩ := exists_isLeast (nonempty_commonPieceCounts hne subset_rfl)
  obtain ⟨r, hr, hrv⟩ := upper_small hn (le_refl (n - 1))
  have h1 : t ≤ familyValue n := (ht.2 hr).trans hrv
  have h2 : familyValue n ≤ t := hle.trans (hs.2 (commonPieceCounts_anti hF ht.1))
  obtain rfl : t = familyValue n := le_antisymm h1 h2
  exact ⟨n - 1, hne, ht⟩

theorem minimum_le_familyValue (hn : 20 ≤ n) {m s : ℕ} (hm : m + 2 ≤ n - 1 + oddMax n)
    {F : Set (SimpleGraph (Fin n))} (hF : F ⊆ graphsWithEdges n m)
    (hs : IsLeast (commonPieceCounts F) s) : s ≤ familyValue n := by
  obtain ⟨r, hr, hrv⟩ := upper_bound hn hm
  exact (hs.2 (commonPieceCounts_anti hF hr)).trans hrv

end UlamDecompositions
