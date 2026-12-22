import Conjectures.YanPengVertexPairs
import Conjectures.YanPengPlaceIncident
import Conjectures.YanPengCoreDegree

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t n m q : ℕ} {G P : Graph V} {U W e : Finset V}
  {F : Graph (Fin t)} {a b : Fin t} {x y : V} {c : V → Fin q}

namespace Place

theorem degree_pairs (h : IsUniform r G) (onW : On G W) (sub : e ⊆ W) (x : V) :
    ∑ y ∈ e, (pairStar G x y).card ≤ (star G x).card*r := by
  have hu : IsUniform r (star G x) := fun s hs => h s (mem_star.mp hs).1
  have ho : On (star G x) W := fun s hs => onW s (mem_star.mp hs).1
  rw [← sum_degree hu ho]
  change ∑ y ∈ e, degree (star G x) y ≤ _
  exact sum_le_sum_of_subset sub

theorem weak_lower (hr : 3 ≤ r) (hq : r ≤ q) (hx : x ∈ W)
    (lo : ∀ i, (1/(2*(q:ℝ)))*W.card ≤ (part c W i).card)
    (cost : (space r t:ℝ)*n^(r-3) ≤ pairScale r q / 2 * (W.card:ℝ)^(r-2))
    (hy : y ∈ weak r t n c W G x) :
    pairScale r q / 2 * (W.card:ℝ)^(r-2) ≤ (pairStar (absent r c W G) x y).card := by
  obtain ⟨hw,diff,bad⟩ := mem_filter.mp hy
  have many := pair_choices hr hq hx hw diff lo
  have few : ((pairStar G x y).card:ℝ) ≤ (space r t:ℝ)*n^(r-3) := by
    exact_mod_cast (le_of_not_gt bad : (pairStar G x y).card ≤ space r t * n^(r-3))
  have sub : pairStar (completeParts r c W) x y ⊆
      pairStar (absent r c W G) x y ∪ pairStar G x y := by
    intro s hs
    obtain ⟨⟨h,ax⟩,ay⟩ := mem_pairStar.mp hs
    by_cases m : s ∈ G
    · exact mem_union_right _ (mem_pairStar.mpr ⟨⟨m,ax⟩,ay⟩)
    exact mem_union_left _ (mem_pairStar.mpr ⟨⟨mem_sdiff.mpr ⟨h,m⟩,ax⟩,ay⟩)
  have le := (Nat.cast_le (α:=ℝ)).mpr ((card_le_card sub).trans (card_union_le _ _))
  rw [Nat.cast_add] at le
  linarith only [le,many,few,cost]

theorem weak_count {δ η : ℝ} (hr : 3 ≤ r) (hq : r ≤ q) (hx : x ∈ W) (hn : 0 < W.card)
    (lo : ∀ i, (1/(2*(q:ℝ)))*W.card ≤ (part c W i).card)
    (cost : (space r t:ℝ)*n^(r-3) ≤ pairScale r q / 2 * (W.card:ℝ)^(r-2))
    (holes : ((star (absent r c W G) x).card:ℝ) ≤ η*(W.card:ℝ)^(r-1))
    (small : η*r ≤ δ*(pairScale r q / 2)) :
    ((weak r t n c W G x).card:ℝ) ≤ δ*W.card := by
  let A := absent r c W G
  let S := weak r t n c W G x
  have hu : IsUniform r A := fun _ hs => absent_size hs
  have ho : On A W := fun _ hs => (mem_completeParts.mp (mem_sdiff.mp hs).1).1
  have sub : S ⊆ W := filter_subset _ _
  have bound := (Nat.cast_le (α:=ℝ)).mpr (degree_pairs hu ho sub x)
  rw [Nat.cast_sum,Nat.cast_mul] at bound
  have h := (sum_le_sum (s:=S) (fun _ hz => weak_lower hr hq hx lo cost hz)).trans bound
  rw [sum_const,nsmul_eq_mul] at h
  have hp := pairScale_pos r (show 0 < q by omega)
  apply le_of_mul_le_mul_right _ (show 0 < pairScale r q / 2 * (W.card:ℝ)^(r-2) by positivity)
  refine (h.trans (mul_le_mul_of_nonneg_right holes (Nat.cast_nonneg _))).trans ?_
  rw [show r-1 = r-2+1 by omega,pow_succ]
  linarith only [mul_le_mul_of_nonneg_right small
    (show 0 ≤ (W.card:ℝ)^(r-2)*W.card by positivity)]

end Place

end
end YanPengSparsePerfection.Turan
