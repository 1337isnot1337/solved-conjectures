import Conjectures.RohrbachCore
import Conjectures.PostageBoost

namespace Rohrbach
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N : ℕ} {C L c a : ℝ}
  {w u v : ℕ → ℝ} {A B : Finset ℤ}


def Limit (C : ℝ) := Tendsto (ratio true 2) atTop (𝓝 C)

theorem Limit.nonneg (h : Limit C) : 0 ≤ C :=
  ge_of_tendsto h (Eventually.of_forall (ratio_nonneg true 2))

theorem scale_large (hn : 0 < n) (hb : 0 < b) (hd : 0 < d) :
    Tendsto (fun u : ℕ => n * (scale b d u)^2) atTop atTop := by
  apply tendsto_atTop_mono (f:=fun x => x) _ tendsto_id
  intro u
  have h : u ≤ scale b d u := (Nat.le_self_pow hd.ne' u).trans (Nat.le_mul_of_pos_left _ hb)
  exact (h.trans (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _)).trans
    (Nat.le_mul_of_pos_left _ hn)

theorem lifted (hn : 0 < n) (hu : 0 < t) (hQ : 0 < Q)
    (h : Q * F true 2 (n*t^2) ≤ (Q+2*2+4)*k*t) :
    ratio true 2 (n*t^2) ≤ (1+8/(Q:ℝ))^2 * ((k:ℝ)^2/n) := by
  have hq : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hl : (Q:ℝ)*F true 2 (n*t^2) ≤ ((Q:ℝ)+8)*k*t := by
    norm_num at h
    exact_mod_cast h
  have hs : (F true 2 (n*t^2):ℝ) ≤ (1+8/(Q:ℝ))*k*t := by
    apply le_of_mul_le_mul_left _ hq
    convert hl using 1
    field_simp
  rw [ratio,Nat.cast_mul,Nat.cast_pow]
  calc
    _ ≤ ((1+8/(Q:ℝ))*k*t)^2 / ((n:ℝ)*t^2) := by gcongr
    _ = _ := by field_simp

theorem Limit.via (h : Limit C) (hn : 0 < n) (hQ : 0 < Q) (hb : Boost true 2 n k Q) :
    C ≤ (1+8/(Q:ℝ))^2 * ((k:ℝ)^2/n) := by
  obtain ⟨b,d,hb,hd,he⟩ := hb
  unfold Limit at h
  apply le_of_tendsto (h.comp (scale_large hn hb hd))
  filter_upwards [he,eventually_gt_atTop 0] with u hu hp
  exact lifted hn (scale_pos hb hp d) hQ hu

end
end Rohrbach
