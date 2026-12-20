import Conjectures.MubayiAttachBest
import Conjectures.MubayiCrossing
import Conjectures.MubayiChain

/-! Comparison of two cone optima using the normalized conditional
objectives at the same external masses. -/
namespace LiuMubayiNonjump.Canopy
noncomputable section

def PeakValue (n : ℕ) (T : Tree) (v : ℝ) : Prop :=
  ∃ z x t p, 0 ≤ z ∧ 1/10000 ≤ x ∧ z+x ≤ 1 ∧ 3*x/4 ≤ z ∧ Feasible T t p ∧
    attached n z x t p = v ∧
    ∀ z' x' t' p', 0 ≤ z' → 0 ≤ x' → z'+x' ≤ 1 → Feasible T t' p' →
      attached n z' x' t' p' ≤ v

variable {n : ℕ} {A B : Tree} {a b ε δ : ℝ}

theorem peak_exists (hn : n=8 ∨ n=16) (T : Tree) :
    ∃ v, PeakValue n T v ∧ Realized v ∧ attachLo n / 27 ≤ v ∧ v ≤ attachHi n / 27 := by
  obtain ⟨R,h⟩ := model T
  obtain ⟨z,x,t,p,hz,hx,hs,rate,hp,lo,hi,top,hit,bound⟩ := eight_max hn T R h
  exact ⟨_,⟨z,x,t,p,hz,hx,hs,rate,hp,rfl,top⟩,⟨_,hit,bound⟩,by linarith,by linarith⟩

private theorem peak_compare (ha : PeakValue n A a) (hb : PeakValue n B b) :
    ∃ x κ : ℝ, 1/10000 ≤ x ∧ x ≤ 1 ∧ 3/4 ≤ κ ∧
      x^3*(W B κ - W A κ) ≤ b-a := by
  obtain ⟨z,x,t,p,hz,hx,hs,rate,hp,rfl,-⟩ := ha
  obtain ⟨_,_,_,_,_,_,_,_,_,_,top⟩ := hb
  have xp : 0 < x := by linarith
  let κ := z/x
  obtain ⟨u,q,hq,eq⟩ := W_attained B κ
  have e : x*κ=z := by unfold κ; field_simp
  refine ⟨x,κ,hx,by linarith,(le_div_iff₀ xp).mpr (by linarith),?_⟩
  have he : x^3*((q+κ*u*(1-u))-(p+κ*t*(1-t))) =
      attached n z x u q - attached n z x t p := by
    unfold attached
    rw [← e]
    ring
  have h := top z x u q hz xp.le hs hq
  rw [eq]
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_left (hp.le κ) _) (pow_nonneg xp.le 3)).trans ?_
  rw [he]
  exact sub_le_sub h le_rfl

theorem peak_step (ha : PeakValue n A a) (hb : PeakValue n B b)
    (he : 0 < ε) (hs : Step ε A B) : b-a ≤ ε := by
  obtain ⟨x,κ,lo,hi,hκ,e⟩ := peak_compare hb ha
  have hp : 0 ≤ x := by linarith
  have h := mul_le_mul_of_nonneg_left (hs κ hκ) (pow_nonneg hp 3)
  have h' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hi 3) he.le
  linarith only [e,h,h']

theorem peak_gap (ha : PeakValue n A a) (hb : PeakValue n B b)
    (hd : 0 < δ) (hs : ∀ κ : ℝ, 3/4 ≤ κ → δ ≤ W B κ - W A κ) :
    (1/10000:ℝ)^3*δ ≤ b-a := by
  obtain ⟨x,κ,lo,-,hκ,e⟩ := peak_compare ha hb
  exact (mul_le_mul (pow_le_pow_left₀ (by norm_num) lo 3) (hs κ hκ) hd.le
    (pow_nonneg (by linarith) _)).trans e

end
end LiuMubayiNonjump.Canopy
