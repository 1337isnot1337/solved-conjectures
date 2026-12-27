import StarBeyondOverlap
import StarBeyondPrivate

/-! # Bounding the union of the cliques meeting a fixed clique -/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] {E : Finset (Finset A)} {X : Finset A}
    {k r l : ℕ}

/-- Each member of a family of size q misses at most l+2-q points of X.
Together they miss fewer than r points, since 4q(l+2-q) ≤ (l+2)². -/
private theorem common_in_base {S : Finset (Finset A)}
    (hx : X.card = r) (hs : ∀ Y ∈ S, Y.card = r)
    (loss : ∀ Y ∈ S, (Y \ X).card + S.card ≤ l+2)
    (room : (l+2)^2 < 4*r) :
    ∃ v ∈ X, ∀ Y ∈ S, v ∈ Y := by
  have hcount : (S.biUnion fun Y => X \ Y).card < X.card := by
    calc
      _ ≤ ∑ Y ∈ S, (X \ Y).card := card_biUnion_le
      _ ≤ ∑ _Y ∈ S, (l+2-S.card) := by
        refine sum_le_sum fun Y hY => ?_
        have h₁ := card_sdiff_add_card_inter X Y
        have h₂ := card_sdiff_add_card_inter Y X
        rw [inter_comm] at h₂
        have hbound := loss Y hY
        have hsize := hs Y hY
        omega
      _ = S.card * (l+2-S.card) := by simp
      _ < X.card := by
        rw [hx]
        by_cases hq : S.card ≤ l+2
        · have hamgm (a b : ℕ) : 4*(a*b) ≤ (a+b)^2 := by
            zify
            nlinarith [sq_nonneg ((a : ℤ) - b)]
          have hm := hamgm S.card (l+2-S.card)
          rw [Nat.add_sub_of_le hq] at hm
          omega
        · rw [Nat.sub_eq_zero_of_le (by omega), mul_zero]
          omega
  obtain ⟨v, hv, hv'⟩ := exists_mem_notMem_of_card_lt_card hcount
  refine ⟨v, hv, fun Y hY => ?_⟩
  by_contra hn
  exact hv' (mem_biUnion.mpr ⟨Y, hY, mem_sdiff.mpr ⟨hv, hn⟩⟩)

/-- The per-vertex bound also controls the union over all members meeting X.
A minimal violation has a common point in X, where the link is too large. -/
theorem zone_card (size : Uniform E r) (cap : ShortLinks E 1 k)
    (fit : r < k) (room : (k+1-r+2)^2 < 4*r) (hx : X ∈ E) :
    (zone E X).card ≤ k+1 := by
  by_contra! hbig
  have sx := size X hx
  have outside : k+1-r < (zone E X \ X).card := by
    have h₁ := card_sdiff_add_card_inter (zone E X) X
    have h₂ := card_le_card (show zone E X ∩ X ⊆ X from inter_subset_right)
    omega
  obtain ⟨S, hS, many, loss⟩ := private_cover
    (fun _ hy => touching_diff size cap hx hy) outside
  have sub : S ⊆ E := fun _ hY => (mem_filter.mp (hS hY)).1
  obtain ⟨v, hv, common⟩ := common_in_base sx (fun Y hY => size Y (sub hY)) loss room
  have together : X ∪ S.biUnion id ⊆ linkBlock E {v} := by
    refine union_subset (subset_linkBlock_of_edge hx (singleton_subset_iff.mpr hv)) ?_
    intro x h
    obtain ⟨Y, hY, hy⟩ := mem_biUnion.mp h
    exact subset_linkBlock_of_edge (sub hY) (singleton_subset_iff.mpr (common Y hY)) hy
  have bound := (card_le_card together).trans (cap.block_card_le (card_singleton v))
  have count := card_sdiff_add_card_eq_card (show X ⊆ X ∪ S.biUnion id from subset_union_left)
  rw [union_sdiff_left, sx] at count
  omega

end Stars
