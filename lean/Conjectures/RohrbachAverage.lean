import Conjectures.RohrbachWindow

namespace Rohrbach
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N : ℕ} {C L c a : ℝ}
  {w u v : ℕ → ℝ} {A B : Finset ℤ}


theorem translate_pos (hp : ∀ i, 0 ≤ u i) (t i : ℕ) : 0 ≤ translate t u i := by
  rw [translate];split
  · exact hp _
  exact le_rfl

theorem window_pos (hp : ∀ i, 0 ≤ u i) (m i : ℕ) : 0 ≤ window m u i :=
  sum_nonneg fun t _ => translate_pos hp t i

theorem total_mono (hp : ∀ i, 0 ≤ u i) (hl : m ≤ n) : total m u ≤ total n u :=
  sum_le_sum_of_subset_of_nonneg (range_mono hl) fun _ _ _ => hp _

theorem total_translate (hp : ∀ i, 0 ≤ u i) (t n : ℕ) :
    total n (translate t u) ≤ total n u := by
  have h : total n (translate t u) = total (n-t) u := by
    rw [total,total]
    by_cases ht : t ≤ n
    · conv_lhs => rw [← Nat.add_sub_of_le ht,sum_range_add]
      have he : (∑ i ∈ range t, translate t u i) = 0 :=
        sum_eq_zero fun _ h => translate_zero _ (mem_range.mp h)
      rw [he,zero_add]
      exact sum_congr rfl fun i _ => by
        rw [translate,ite_eq_left (by omega : t ≤ t+i),show t+i-t=i by omega]
    rw [show n-t=0 by omega,range_zero,sum_empty]
    exact sum_eq_zero fun _ h => translate_zero _ ((mem_range.mp h).trans (by omega))
  exact h.le.trans (total_mono hp (Nat.sub_le _ _))

theorem total_window (hp : ∀ i, 0 ≤ u i) (m n : ℕ) :
    total n (window m u) ≤ m * total n u := by
  rw [total]
  simp only [window]
  rw [sum_comm]
  have h := sum_le_sum (s:=range m) (fun t _ => total_translate hp t n)
  simpa only [total,sum_const,card_range,nsmul_eq_mul] using h

theorem window_formula (u : ℕ → ℝ) (hs : m ≤ s+1) :
    window m u s = ∑ t ∈ range m, u (s-t) := by
  apply sum_congr rfl
  intro t ht
  have := mem_range.mp ht
  rw [translate,ite_eq_left (show t ≤ s by omega)]

end
end Rohrbach
