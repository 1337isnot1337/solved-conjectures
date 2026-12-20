import Conjectures.YanPengVertexClass
import Conjectures.YanPengBalanceNear

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t n m q : ℕ} {G P : Graph V} {U W e : Finset V}
  {F : Graph (Fin t)} {a b : Fin t} {x y : V} {c : V → Fin q}

namespace Place

theorem uniform_supply (hr : 3 ≤ r) (hq : 2*r+2 ≤ q) (ht : t = q+1)
    {δ : ℝ} (hd : 0 < δ) (tight : δ ≤ slack r q) (small : δ ≤ gap r q) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ N : ℕ, ∀ {V : Type} [DecidableEq V] {G P : Graph V}
      {W : Finset V} {n : ℕ} (c : V → Fin q), N ≤ W.card → n ≤ 2*W.card →
      P ⊆ G → On P W → IsUniform r P → Crossing c P →
      MinDegree P W (((r:ℝ)*level r q-ζ)*(W.card:ℝ)^(r-1)) →
      Supply r t n G W c δ ∧
      (∀ i, ((part c W i).card:ℝ) ≤ (1/(q:ℝ)+δ)*W.card) := by
  have hq' : 0 < q := by omega
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hp := pairScale_pos r hq'
  let η := min (slack r q) (min δ (δ*(pairScale r q / 2) / r))
  have hp' : 0 < η := lt_min (slack_pos _ hq') (lt_min hd (by positivity))
  have hη : η ≤ slack r q := min_le_left _ _
  have hδ : η ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have le : η*r ≤ δ*(pairScale r q / 2) :=
    (le_div_iff₀ hr').mp ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨ζ,hζ,near⟩ := near_balance hr (show r ≤ q by omega) hp'
  obtain ⟨N,hN⟩ := weak_threshold hr hq' t
  refine ⟨ζ,hζ,N + threshold r q + 1,?_⟩
  intro V inst G P W n c size count sub onW u cr degree
  have hn : 0 < W.card := by omega
  obtain ⟨parts,miss⟩ := near c hn onW u cr degree
  have lo (i) : (1/(q:ℝ)-slack r q)*W.card ≤ (part c W i).card :=
    le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hη _) (by positivity)) (parts i).1
  have lo' (i) : (1/(2*(q:ℝ)))*W.card ≤ (part c W i).card := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) (lo i)
    linarith only [class_small r hq',show 1/(q:ℝ) = 2*(1/(2*(q:ℝ))) by ring]
  have holes (z) (hz : z ∈ W) : ((star (absent r c W G) z).card:ℝ) ≤ η*(W.card:ℝ)^(r-1) :=
    le_trans (Nat.cast_le.mpr (card_le_card (hole_sub sub z))) (miss z hz)
  refine ⟨⟨hr,hq,ht,hn,by omega,hd.le,?_,small,lo,?_,?_⟩,?_⟩
  · exact tight
  · intro z hz
    exact (holes z hz).trans (mul_le_mul_of_nonneg_right hδ (by positivity))
  · intro z hz
    exact weak_count hr (by omega) hz hn lo' (hN _ _ (by omega) count) (holes z hz) le
  · intro i
    exact (parts i).2.trans
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl hδ) (by positivity))

end Place

end
end YanPengSparsePerfection.Turan
