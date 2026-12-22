import Conjectures.YanPengCoreLink

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t n q : ℕ} {G H : Graph V} {U e : Finset V}
  {x y z : V} {F : Graph (Fin t)} {φ : Fin t → V}

theorem avoid_two {W : Finset V} {c : V → Fin q} {i j : Fin q} {M : ℝ}
    (ne : i ≠ j) (u : IsUniform r G) (onW : On G (insert x W))
    (cross : ∀ e ∈ star G x, Set.InjOn c ↑(e.erase x))
    (b : ∀ k, ((part c W k).card:ℝ) ≤ M) :
    (degree G x:ℝ) ≤ (hitClass G x c i).card + (hitClass G x c j).card +
      ((q-2).choose (r-1):ℝ) * M^(r-1) := by
  let A := hitClass G x c i ∪ hitClass G x c j
  let D := star G x \ A
  let T := powersetCard (r-1) (univ \ ({i,j} : Finset (Fin q)))
  have maps : D.card ≤ (T.biUnion (transversals c W)).card := by
    refine card_le_card_of_injOn (fun e : Finset V => e.erase x) ?_
      ((erase_star_inj _ _).mono sdiff_subset)
    intro e he
    obtain ⟨m,d⟩ := mem_sdiff.mp he
    refine mem_biUnion.mpr ⟨(e.erase x).image c, mem_powersetCard.mpr ⟨?_,?_⟩,
      mem_transversals.mpr ⟨erase_star_on onW m,cross _ m,rfl⟩⟩
    · intro k hk
      refine mem_sdiff.mpr ⟨mem_univ _,fun h => d ?_⟩
      rcases mem_insert.mp h with rfl|a
      · exact mem_union_left _ (mem_filter.mpr ⟨m,hk⟩)
      rw [mem_singleton.mp a] at hk
      exact mem_union_right _ (mem_filter.mpr ⟨m,hk⟩)
    rw [card_image_of_injOn (cross _ m),card_erase_of_mem (mem_star.mp m).2,u _ (mem_star.mp m).1]
  have total : degree G x ≤ (hitClass G x c i).card + (hitClass G x c j).card +
      ∑ S ∈ T, (transversals c W S).card := by
    have h : star G x ⊆ A ∪ D := by
      intro e he
      by_cases d : e ∈ A
      · exact mem_union_left _ d
      exact mem_union_right _ (mem_sdiff.mpr ⟨he,d⟩)
    exact (card_le_card h).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le _ _) (maps.trans card_biUnion_le)))
  have count : T.card = (q-2).choose (r-1) := by
    unfold T
    rw [card_powersetCard,card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin,card_pair ne]
  have v := (Nat.cast_le (α:=ℝ)).mpr total
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_sum] at v
  refine v.trans (add_le_add le_rfl ?_)
  calc
    _ ≤ ∑ _ ∈ T, M^(r-1) := by
      refine sum_le_sum fun S h => ?_
      rw [transversals_card,Nat.cast_prod,← (mem_powersetCard.mp h).2,← prod_const]
      exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun k _ => b k)
    _ = _ := by rw [sum_const,nsmul_eq_mul,count]

end
end YanPengSparsePerfection.Turan
