import Conjectures.SumCurveRescale
import Conjectures.RohrbachBracket

namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}
open Rohrbach

def values (c : ℝ) : Set ℝ :=
  {z | ∃ n w, 0 < n ∧ Profile n w ∧ total n w ≤ c * Real.sqrt n ∧ z = score n w / n}

def curve (c : ℝ) := sSup (values c)

theorem zero_profile (n : ℕ) : Profile n (fun _ => 0) :=
  ⟨fun _ => le_rfl,fun _ _ => rfl⟩

theorem zero_mem (hc : 0 ≤ c) : 0 ∈ values c := by
  refine ⟨1,_,by decide,zero_profile _,?_,?_⟩
  · simpa [total] using hc
  simp [score,capped,Rohrbach.square]

theorem values_bdd (c : ℝ) : ∀ z ∈ values c, z ≤ 2 := by
  rintro _ ⟨n,w,hn,_,_,rfl⟩
  exact (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr (score_upper _ _)

theorem curve_nonneg (hc : 0 ≤ c) : 0 ≤ curve c :=
  le_csSup ⟨2,values_bdd c⟩ (zero_mem hc)

theorem curve_bdd (hc : 0 ≤ c) : curve c ≤ 2 :=
  csSup_le ⟨0,zero_mem hc⟩ (values_bdd c)

theorem Profile.le_curve (h : Profile n w) (hn : 0 < n)
    (ha : total n w ≤ c * Real.sqrt n) : score n w ≤ curve c * n := by
  rw [← div_le_iff₀ (by positivity : 0 < (n:ℝ))]
  exact le_csSup ⟨2,values_bdd c⟩ (show score n w / n ∈ values c from ⟨n,w,hn,h,ha,rfl⟩)

theorem Density.lower_curve {k : ℕ → ℕ} (hk : Density k c) (hd : Dirichlet) :
    curve c ≤ lower k := by
  apply csSup_le ⟨0,zero_mem hk.pos.le⟩
  rintro _ ⟨n,w,hn,h,ha,rfl⟩
  exact (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr (hk.without_slack hd h hn ha)

theorem Profile.total_eq (h : Profile n w) (hm : n ≤ m) : total m w = total n w := by
  symm
  apply sum_subset (range_mono hm)
  intro i _ hi
  exact h.stop _ (by simpa using hi)

theorem Profile.score_le (h : Profile n w) : score n w ≤ (total n w)^2 / 2 := by
  have hb := square_total h.pos (2*n)
  rw [h.total_eq (by omega : n ≤ 2*n)] at hb
  refine le_trans ?_ (div_le_div_of_nonneg_right hb (by norm_num : (0:ℝ) ≤ 2))
  rw [total,divide_sum]
  exact sum_le_sum fun _ _ => min_le_right _ _

theorem curve_pairs (hc : 0 ≤ c) : curve c ≤ c^2/2 := by
  apply csSup_le ⟨0,zero_mem hc⟩
  rintro _ ⟨n,w,hn,h,hb,rfl⟩
  rw [div_le_iff₀ (by positivity : 0 < (n:ℝ))]
  have he := pow_le_pow_left₀ (by exact sum_nonneg fun i _ => h.pos i : 0 ≤ total n w) hb 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at he
  linarith only [he,h.score_le]

end
end SumCurve
