import Conjectures.YanPengBalanceCount
import Conjectures.YanPengCorePair

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t n m q : ℕ} {G P : Graph V} {U W e : Finset V}
  {F : Graph (Fin t)} {a b : Fin t} {x y : V} {c : V → Fin q}

namespace Place

def pairScale (r q : ℕ) : ℝ := (1/(2*(q:ℝ)))^(r-2)

theorem pairScale_pos (r : ℕ) (hq : 0 < q) : 0 < pairScale r q := by
  unfold pairScale
  positivity

theorem pair_choices (hr : 3 ≤ r) (hq : r ≤ q) (hx : x ∈ W) (hy : y ∈ W)
    (diff : c y ≠ c x)
    (lo : ∀ i, (1/(2*(q:ℝ)))*W.card ≤ (part c W i).card) :
    pairScale r q * (W.card:ℝ)^(r-2) ≤ (pairStar (completeParts r c W) x y).card := by
  have avail : r-2 ≤ ((univ : Finset (Fin q)) \ {c x,c y}).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_pair diff.symm]
    omega
  obtain ⟨T,ht,ct⟩ := le_card_iff_exists_subset_card.mp avail
  have nx : c x ∉ T := fun h => (mem_sdiff.mp (ht h)).2 (by simp)
  have ny : c y ∉ T := fun h => (mem_sdiff.mp (ht h)).2 (by simp)
  have ax {s} (hs : s ∈ transversals c W T) : x ∉ s := by
    intro h
    apply nx
    rw [← (mem_transversals.mp hs).2.2]
    exact mem_image_of_mem _ h
  have ay {s} (hs : s ∈ transversals c W T) : y ∉ insert x s := by
    intro h
    rcases mem_insert.mp h with h|h
    · exact diff (congrArg c h)
    apply ny
    rw [← (mem_transversals.mp hs).2.2]
    exact mem_image_of_mem _ h
  have count : (transversals c W T).card ≤ (pairStar (completeParts r c W) x y).card := by
    refine card_le_card_of_injOn (fun s => insert y (insert x s)) ?_ ?_
    · intro s hs
      have hp := transversal_insert hy (transversal_insert hx hs nx)
        (by simp [diff,ny])
      obtain ⟨hu,hi,_⟩ := mem_transversals.mp hp
      refine mem_pairStar.mpr ⟨⟨mem_completeParts.mpr ⟨hu,?_,hi⟩,by simp⟩,by simp⟩
      rw [card_insert_of_notMem (ay hs),card_insert_of_notMem (ax hs),
        transversals_card_eq hs,ct]
      omega
    · intro s hs d hd eq
      have he := congrArg (fun e : Finset V => (e.erase y).erase x) eq
      simpa only [erase_insert (ay hs),erase_insert (ax hs),erase_insert (ay hd),
        erase_insert (ax hd)] using he
  apply le_trans _ (Nat.cast_le.mpr count)
  rw [transversals_card,Nat.cast_prod]
  unfold pairScale
  rw [← mul_pow,← ct,← prod_const]
  exact prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => lo i)

end Place

end
end YanPengSparsePerfection.Turan
