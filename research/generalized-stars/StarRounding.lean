import StarConvex
import StarNeighborhood

/-!
# The maximum under a singleton support bound

Apply the closed neighbourhood deletion of Chao and Dong, Theorem 1 of
arXiv:2201.05181v2, directly to the edge family. In its two-shadow every
host edge is a clique. The family need not contain every such clique.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] {E F : Finset (Finset A)} {r i t : ℕ}

theorem ShortLinks.mono (cap : ShortLinks E i t) (sub : F ⊆ E) :
    ShortLinks F i t := by
  intro P hp
  refine (card_le_card ?_).trans (cap P hp)
  intro x hx
  obtain ⟨inside, out⟩ := mem_sdiff.mp hx
  obtain ⟨Y, hy, xy⟩ := mem_biUnion.mp inside
  obtain ⟨edge, py⟩ := mem_filter.mp hy
  exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨Y, mem_filter.mpr ⟨sub edge, py⟩, xy⟩, out⟩

theorem ShortLinks.rank_one (cap : ShortLinks E 1 t) (u : Uniform E r) (hr : 3 ≤ r)
    (V : Finset A) (sub : ∀ e ∈ E, e ⊆ V) :
    E.card ≤ rounded V.card (t+1) r := by
  induction V using Finset.strongInductionOn generalizing E with
  | _ V ih =>
    obtain hV | hV := V.eq_empty_or_nonempty
    · have empty : E = ∅ := by
        apply eq_empty_of_forall_notMem
        intro e he
        have sz := card_le_card (sub e he)
        rw [hV, card_empty, u e he] at sz
        omega
      simp [empty]
    obtain ⟨v, hv, small⟩ := small_neighbourhood u hr V hV sub
    let B := linkBlock E {v}
    have inside : B ⊆ V := by
      refine union_subset (singleton_subset_iff.mpr hv) ?_
      intro x hx
      obtain ⟨Y, hy, mem⟩ := mem_biUnion.mp hx
      exact sub Y (mem_filter.mp hy).1 mem
    have vb : v ∈ B := subset_linkBlock E {v} (mem_singleton_self _)
    have strict : V \ B ⊂ V :=
      ⟨sdiff_subset, fun h => (mem_sdiff.mp (h hv)).2 vb⟩
    let F := E.filter (fun e => Disjoint e B)
    have less : F ⊆ E := filter_subset _ _
    have rem : F.card ≤ rounded (V \ B).card (t+1) r := by
      apply ih _ strict (cap.mono less) (fun e he => u e (less he))
      intro e he x hx
      exact mem_sdiff.mpr ⟨sub e (less he) hx, disjoint_left.mp (mem_filter.mp he).2 hx⟩
    have partition : (E.filter fun e => ¬ Disjoint e B).card + F.card = E.card := by
      rw [add_comm]
      exact card_filter_add_card_filter_not (fun e => Disjoint e B)
    have upper : B.card ≤ t+1 := (cap.block_card_le (card_singleton v)).trans (by omega)
    have total := rounded_step (n := (V \ B).card) (r := r) upper (by omega) (by omega)
    rw [card_sdiff_add_card_eq_card inside] at total
    exact partition.ge.trans ((Nat.add_le_add small rem).trans total)

end Stars
