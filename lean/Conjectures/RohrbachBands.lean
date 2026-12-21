import Conjectures.RohrbachConvolve
import Conjectures.RohrbachSharp

namespace Rohrbach
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N : ℕ} {C L c a : ℝ}
  {w u v : ℕ → ℝ} {A B : Finset ℤ}


/-- Probability weights with a lower bound on the sum of the
convolution coefficients on each interval of length m. -/
def Bands (b : ℝ) := ∀ m n : ℕ, 1 < m → 0 < n →
  ∃ u : ℕ → ℝ, (∀ i, 0 ≤ u i) ∧ total n u ≤ 1 ∧
    ∀ s, m ≤ s → s < n → b*((m:ℝ)-1) ≤ n * window m (square u) s

variable {B₀ : ℝ}

theorem pad_cost (hb : 0 < B₀) (hm : 0 < m) (hq : 0 < q)
    (hn : (2*(m:ℝ)*q)^2*B₀ < n) :
    (2:ℝ)*m*Real.sqrt (B₀/n) ≤ 1/(q:ℝ) := by
  have hn' : 0 < (n:ℝ) := lt_trans (by positivity) hn
  apply (le_div_iff₀ (by positivity : 0 < (q:ℝ))).mpr
  rw [mul_right_comm]
  have hs : (2*(m:ℝ)*q*Real.sqrt (B₀/n))^2 ≤ 1 := by
    rw [mul_pow,Real.sq_sqrt (by positivity),← mul_div_assoc,
      div_le_iff₀ hn',one_mul]
    exact hn.le
  nlinarith

theorem Bands.grids (h : Bands B₀) (hb : 0 < B₀) (hq : 0 < q) :
    Grids (1+1/(q:ℝ)) (B₀*(q:ℝ)/(q+1)) := by
  intro N
  let m := q+1
  have hm : 1 < m := by omega
  obtain ⟨M,hM⟩ := exists_nat_gt ((2*(m:ℝ)*q)^2 * B₀)
  let n := M+N+1
  have hn : 0 < n := by omega
  obtain ⟨u,hu,ht,hw⟩ := h m n hm hn
  have hl : (2*(m:ℝ)*q)^2*B₀ < n :=
    lt_trans hM (by exact_mod_cast (show M < n by omega))
  refine ⟨n,by omega,padded m n B₀ u,pad_pos hu _ _ _,
    (total_padded hu ht (by omega : 0 < m) B₀).trans
      (add_le_add_right (pad_cost hb (by omega : 0 < m) hq hl) _),fun s hs => ?_⟩
  rcases lt_or_ge s (2*m) with h'|h'
  · apply le_trans _ (initial_bound hu hb.le hn h')
    rw [div_le_iff₀ (by positivity : 0 < (q:ℝ)+1)]
    linarith
  have h'' := central (by omega : 0 < m) hu hw h' hs
  simpa only [m,Nat.cast_add,Nat.cast_one,add_sub_cancel_right] using h''

theorem Bands.bound (h : Bands B₀) (hb : 0 < B₀) (hc : Recovery C) :
    C*B₀ ≤ 2 := by
  have ht := (tendsto_const_nhds (x:=(2:ℝ))).mul ((small 1).pow 3)
  rw [one_pow,mul_one] at ht
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop 0] with q hq
  have hp : 0 < (q:ℝ) := by exact_mod_cast hq
  have hm := hc.upper (h.grids hb hq) (by positivity)
  rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (q:ℝ)+1)] at hm
  apply (mul_le_mul_iff_left₀ hp).mp
  convert hm using 1
  · ring
  field_simp

end
end Rohrbach
