import Conjectures.UlamOddAlignPrices

namespace Ulam.Odd.Align
open Finset Function Real PCF
open scoped Classical
noncomputable section

variable {d n K k : ℕ} {C t z N μ E : ℝ} {A R : System (Fin n)}
    {U : Finset (Fin n)} {l : Finset (Fin n) → Finset (Fin n)}

theorem Scale.growth (s : Scale d K n C t z N) (p : 0 < μ)
    (a : Row d n t N A) (m : (A.card:ℝ)*t^(d+1) ≤ 4*C*z^2*n*μ)
    (hk : k = quota d n C t z A.card) :
    (k:ℝ)*(1+2*k/μ)^(k-1) ≤ N^3 := by
  obtain ⟨lo,hi⟩ := quota_le s a
  rw [← hk] at lo hi
  rw [pow_succ]
  refine mul_le_mul hi ?_ (by positivity) (sq_nonneg _)
  by_cases big : 2 ≤ k
  · have g := s.discount p a m hk big
    have pc := s.cpos
    have pt := s.tpos
    have hl := s.lpos
    have pw : 0 < W d n t z := s.wpos
    have pα := alpha_pos d
    have pη := ηpos d s.one
    have pu := a.pos s
    have h : ((k-1:ℕ):ℝ) ≤ due d n C t z A.card := by
      have du : 0 ≤ due d n C t z A.card := by unfold due; positivity
      rw [Nat.cast_sub lo,Nat.cast_one,hk,quota]
      linarith only [Nat.ceil_lt_add_one du]
    refine le_trans ?_ s.root.le
    rw [← log_le_iff_le_exp (by positivity),log_pow]
    refine (mul_le_mul_of_nonneg_left g (Nat.cast_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right h (by positivity)).trans ?_)
    unfold due η
    field_simp
    exact a.high
  rw [show k-1=0 by omega,pow_zero]
  exact s.ge

theorem base_cost (r : Spread d n C t z N E R U l) (s : Scale d K n C t z N)
    {w : Fin n} (m : w ∈ U) :
    t^(d+1) ≤ 4*C*z^2*n*unitHit R {w} d := by
  have pn := s.npos
  have pc := s.cpos
  rw [unitHit,Fintype.card_fin,show codegree R {w} = degree R w by simp [codegree,degree],
    ← mul_div_assoc,le_div_iff₀ (by positivity)]
  calc
    _ = (n:ℝ)^d*t^(d+1) := mul_comm _ _
    _ ≤ C*z^2*E := r.base
    _ ≤ C*z^2*(4*(n:ℝ)*degree R w) :=
      mul_le_mul_of_nonneg_left (r.retained w m) (by positivity)
    _ = _ := by ring

theorem row_gain [NeZero n] (r : Spread d n C t z N E R U l) (s : Scale d K n C t z N)
    (a : Row d n t N A) {w : Fin n} (m : w ∈ U)
    (hk : k = quota d n C t z A.card) :
    avg (fun f => (H A R {w} f:ℝ)) ≤
      N^3 * avg (fun f => excess k (H A R {w} f)) := by
  let μ := unitHit R {w} d * A.card
  have pc := s.cpos
  have pn := s.npos
  have b : A.card*t^(d+1) ≤ 4*C*z^2*n*μ :=
    (mul_le_mul_of_nonneg_left (base_cost r s m) (Nat.cast_nonneg A.card)).trans_eq
      (by unfold μ; ring)
  have p := pos_of_mul_pos_right ((mul_pos (a.pos s) (pow_pos s.tpos _)).trans_le b)
    (by positivity : 0 ≤ 4*C*z^2*n)
  have lo : 1 ≤ k := hk ▸ (quota_le s a).1
  have hd : 0 < d := by have := s.hd; omega
  have step (i : ℕ) (h : i < k) :
      μ/2 * prob (fun f => H A R {w} f = i) ≤ tailMass (H A R {w}) (i+1) := by
    unfold μ
    rw [mul_div_assoc]
    exact switch_bound a.uniform r.uniform hd (by simp [Nat.add_comm]) (a.degree hd)
      (quota_small s a (h.trans_eq hk))
  refine (recurrence p lo step).trans
    (mul_le_mul_of_nonneg_right (s.growth p a b hk) ?_)
  rw [avg_eq]
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => le_max_left _ _)

end
end Ulam.Odd.Align
