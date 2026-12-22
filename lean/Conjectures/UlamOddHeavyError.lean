import Conjectures.UlamOddHeavyMany

namespace Ulam.Odd.Align.Heavy
open Finset Function Real PCF
open scoped Classical
noncomputable section

variable {d K n j : ℕ} {C t z N : ℝ}

variable {R Q F : System (Fin n)} {P : Batch (Fin n)}
    {l : Finset (Fin n) → Finset (Fin n)}

theorem map_error (s : Scale d K n C t z N) (a : Prepared Q P d j)
    (cost : (P.card:ℝ) ≤ N^2003*t^(d+1)) :
    ((d+1-j:ℕ)*(support P).card/(n:ℝ)) + P.card*(N^2/n) ≤ 1/4 := by
  have nn := s.npos
  have p := s.pos
  have t' := s.tpos
  have h := dimension s (Nat.sub_le (d+1) j)
  have c : ((support P).card:ℝ) ≤ P.card*N := by
    have v := (Nat.cast_le (α := ℝ)).mpr (support_size a)
    rw [Nat.cast_mul] at v
    exact v.trans (mul_le_mul_of_nonneg_left h (by positivity))
  have k : 8*(P.card:ℝ)*N^2 ≤ n := by
    calc
      _ ≤ 8*(N^2003*t^(d+1))*N^2 := by gcongr
      _ = t^(d+1)*(8*N^2005) := by ring
      _ ≤ t^(d+2)*N^9999 := by
        have z : 8*N^2005 ≤ N^9999 := by
          linarith only [s.room (by decide : 2005 < 9999),pow_pos p 2005]
        exact mul_le_mul (pow_le_pow_right₀ s.tge (by omega)) z (by positivity) (by positivity)
      _ ≤ _ := s.short
  rw [← mul_div_assoc,← add_div,div_le_iff₀ nn]
  linarith only [k,mul_le_mul h c (Nat.cast_nonneg _) p.le]

theorem target_mass (s : Scale d K n C t z N) (r : Target d K C t z R l) :
    (n:ℝ)^d*t^(d+1) ≤ N^3*R.card := by
  have p := s.pos
  have z' := s.zpos
  refine r.mass.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [pow_succ' N 2]
  exact mul_le_mul s.cap (pow_le_pow_left₀ z'.le s.zcap _) (by positivity) p.le

theorem marked_mass (s : Scale d K n C t z N) (r : Target d K C t z R l)
    (large : (R.card:ℝ) ≤ 2*d*F.card) :
    (n:ℝ)^d*t^(d+1) ≤ 2*N^4*F.card := by
  have p := s.pos
  refine (target_mass s r).trans ?_
  calc
    _ ≤ N^3*(2*N*F.card) := by
      refine mul_le_mul_of_nonneg_left (large.trans ?_) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (dimension s (by omega))
        (by norm_num)) (by positivity)
    _ = _ := by ring

theorem center_error (s : Scale d K n C t z N) (r : Target d K C t z R l)
    (large : (R.card:ℝ) ≤ 2*d*F.card) (hi : j ≤ d) (c : ((cores P).card:ℝ) ≤ N^2001)
    (fp : 0 < (F.card:ℝ)) :
    (cores P).card*(((j:ℝ)+N^2)*(n:ℝ)^d/F.card) ≤ 1/4 := by
  have p := s.pos
  have t' := s.tpos
  have z : (j:ℝ)+N^2 ≤ 2*N^2 := by
    have k := dimension s (by omega : j ≤ d+1)
    have l : N ≤ N^2 := by simpa using s.pow (by decide : 1 ≤ 2)
    linarith only [l,k]
  rw [← mul_div_assoc,div_le_iff₀ fp]
  apply le_of_mul_le_mul_right _ (pow_pos t' (d+1))
  calc
    _ ≤ N^2001*(2*N^2*(n:ℝ)^d)*t^(d+1) := by gcongr
    _ = 2*N^2003*((n:ℝ)^d*t^(d+1)) := by ring
    _ ≤ 2*N^2003*(2*N^4*F.card) :=
      mul_le_mul_of_nonneg_left (marked_mass s r large) (by positivity)
    _ = 1/4*(F.card:ℝ)*(16*N^2007) := by ring
    _ ≤ _ := by
      have w : 16*N^2007 ≤ t := by
        linarith only [s.room (by decide : 2007 < 10000),pow_pos p 2007,s.low]
      exact mul_le_mul_of_nonneg_left
        (w.trans (le_self_pow₀ s.tge (by omega))) (by positivity)

end
end Ulam.Odd.Align.Heavy
