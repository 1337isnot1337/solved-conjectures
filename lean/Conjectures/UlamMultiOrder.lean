import Conjectures.UlamLowEnd
import Conjectures.UlamPrepareCombine
import Conjectures.UlamVolume
import Conjectures.UlamGuaranteed
import Conjectures.UlamManyConcentrated
import Conjectures.UlamManyOrder

namespace Ulam
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} {n k m r : ℕ}
variable {H K : Fin k → System V} {F : System V}

namespace Many
open Real Filter

theorem simultaneous (hk : 4 ≤ k) : Simultaneous k := by
  obtain ⟨x,hx,hLow⟩ := Low.low_bound hk
  obtain ⟨y,hy,hHigh⟩ := Moment.supported hk
  let d := min 1 (min x y)
  have dp : 0 < d := lt_min zero_lt_one (lt_min hx hy)
  have d1 : d ≤ 1 := min_le_left _ _
  have dx : d ≤ x := (min_le_right _ _).trans (min_le_left _ _)
  have dy : d ≤ y := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨d,dp,?_⟩
  filter_upwards [hLow,hHigh,concentrated hk,log_large,eventually_gt_atTop 1]
    with n low high both hl hn
  intro m H h hm win
  have one : 1 < (n:ℝ) := by exact_mod_cast hn
  have hw := win.weight hk one hl hm
  have ps := s_pos hm
  have pl := log_pos one
  have easy : d*s m*log n/W k n m ≤ d*s m*log n := div_le_self (by positivity) hw
  by_cases two : ∃ i j, i ≠ j ∧ Concentrated k n m (H i) ∧ Concentrated k n m (H j)
  · obtain ⟨i,j,ne,a,b⟩ := two
    obtain ⟨F,f,c⟩ := both h hm win i j ne a b
    refine ⟨F,f,easy.trans (le_trans ?_ c)⟩
    rw [mul_assoc]
    exact mul_le_of_le_one_left (by positivity) d1
  have pick : ∃ i, ∀ j, j ≠ i → ¬ Concentrated k n m (H j) := by
    by_cases any : ∃ i, Concentrated k n m (H i)
    · obtain ⟨i,a⟩ := any
      exact ⟨i,fun j ne b => two ⟨j,i,ne,b,a⟩⟩
    exact ⟨⟨0,by omega⟩,fun j _ b => any ⟨j,b⟩⟩
  obtain ⟨i,good⟩ := pick
  have trim (j) : ∃ R ⊆ H j, (j = i → R = H j) ∧
      5*m ≤ 8*R.card ∧ (j ≠ i → ∀ v, (degree R v:ℝ) ≤ 4*(n:ℝ)^2*p n m*(n:ℝ)^b k) := by
    by_cases e : j = i
    · exact ⟨H j,Subset.rfl,fun _ => rfl,by rw [(h j).2]; omega,fun ne => (ne e).elim⟩
    obtain ⟨R,sub,c,b⟩ := not_concentrated hk (H j) (h j).1 (h j).2 hm one (good j e)
    exact ⟨R,sub,fun eq => (e eq).elim,c,fun _ => b⟩
  choose R sub _eq mass cap using trim
  by_cases many : m ≤ 2*((H i).filter fun e => ∃ v ∈ e,
      (degree (H i) v:ℝ) ≤ (s m)^2/log n).card
  · obtain ⟨F,f,c⟩ := low h hm win i R sub (fun j => by have := mass j; omega) cap many
    exact ⟨F,f,easy.trans ((by gcongr : d*s m*log n ≤ x*s m*log n).trans c)⟩
  obtain ⟨A,a,b,supp⟩ := retained (H i) (h i).1 (h i).2 hm hl (lt_of_not_ge many)
  let T := update R i A
  have set : T i = A := update_self _ _ _
  have same (j) (ne : j ≠ i) : T j = R j := update_of_ne ne _ _
  have inside (j) : T j ⊆ H j := by
    by_cases e : j = i
    · rwa [e,set]
    rw [same _ e]
    exact sub _
  obtain ⟨F,f,c⟩ := high h hm win i T inside (by rwa [set]) (by rwa [set])
    (fun j ne => by rw [same _ ne]; exact cap j ne)
    (fun j ne => by rw [same _ ne]; exact mass j)
  exact ⟨F,f,le_trans (div_le_div_of_nonneg_right (by gcongr) (zero_le_one.trans hw)) c⟩

end Many

theorem multiple_systems (hk : 4 ≤ k) : Order k (rate k) :=
  many_order hk (Many.simultaneous hk)

end
end Ulam
