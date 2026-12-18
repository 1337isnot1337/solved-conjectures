import Conjectures.Erdos176Rigid

/-!
The second difference of the quadratic observations. Multiplying by
the smaller positive position again keeps the entire calculation
integral modulo one, even when the three positions are unevenly spaced.
-/
namespace E176
open Finset
noncomputable section

variable {B D : ℕ}

private theorem identity (x y z u v p q k : ℝ) (h : p*v = q*u)
    (hy : y-x = k*u) (hz : z-x = k*v) :
    p^2*(z^2-x^2) - p*q*(y^2-x^2) = q*(q-p)*k^2*u^2 := by
  rw [show y = x+k*u by linarith, show z = x+k*v by linarith]
  linear_combination (k^2*(p*v + q*u) + 2*p*k*x) * h

def F (B D : ℕ) (a : ℤ) (d j E t : ℕ) :=
  normAt B (theta B D) (pt a d t) j E - normAt B (theta B D) a j E

theorem quadratic (hb : 10 ≤ B) {a : ℤ} {d p q : ℕ} (hpos : 0 < p)
    (hpB : p ≤ B) (hqB : q ≤ B)
    (hp : lab B (theta B D) (pt a d p) = lab B (theta B D) a)
    (hq : lab B (theta B D) (pt a d q) = lab B (theta B D) a)
    (j : Fin D) (E : ℕ) (hj : j.val ≤ E)
    (hs : (B:ℝ)^6 * ((B:ℝ)^(E+j.val) * energy B D a d p) < B) :
    (p:ℝ)^2 * F B D a d j.val E q - (p:ℝ)*q * F B D a d j.val E p =
      (q:ℝ)*(q-p)*((B:ℝ)^(E+j.val)*energy B D a d p) := by
  unfold F normAt energy
  simp only [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro r _
  have ht := both_small hb hpos hpB hqB hp hq j (Nat.add_le_add_right hj j.val) hs r
  have hi := identity (yval B (theta B D) a j.val r)
    (yval B (theta B D) (pt a d p) j.val r)
    (yval B (theta B D) (pt a d q) j.val r) _ _ _ _ _
    (proportional hb hpB hqB hp hq r) (lifted hb hp j r ht.1) (lifted hb hq j r ht.2)
  have he : (B:ℝ)^(E+j.val) = (B:ℝ)^(E-j.val) * ((B:ℝ)^j.val)^2 := by
    rw [← pow_mul, ← pow_add, show E-j.val+j.val*2 = E+j.val by omega]
  rw [he]
  linear_combination (B:ℝ)^(E-j.val) * hi

private theorem detect (hb : 10 ≤ B) {p q : ℕ} (hp : 0 < p) (hpq : p < q) (hq : q ≤ B)
    {z : ℝ} (hl : 1 ≤ (B:ℝ)^6*z) (hu : (B:ℝ)^6*z < B) :
    1 ≤ (B:ℝ)^6*((q:ℝ)*(q-p)*z) ∧ |(q:ℝ)*(q-p)*z| < 1/4 := by
  have h10 : (10:ℝ) ≤ B := by exact_mod_cast hb
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hq2 : (q:ℝ) ≤ B := by exact_mod_cast hq
  have hqp : (1:ℝ) ≤ q-p := by
    have : (p:ℝ)+1 ≤ q := by exact_mod_cast hpq
    linarith
  have hqp' : (q:ℝ)-p ≤ B := (sub_le_self _ (by positivity)).trans hq2
  have hz : 0 < z := pos_of_mul_pos_right (zero_lt_one.trans_le hl) (by positivity)
  have hlo := one_le_mul_of_one_le_of_one_le hq1 hqp
  constructor
  · exact hl.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hz.le hlo) (by positivity))
  rw [abs_of_pos (mul_pos (by linarith) hz)]
  have hb3 : (4:ℝ) ≤ (B:ℝ)^3 :=
    (by norm_num : (4:ℝ) ≤ 10^3).trans (pow_le_pow_left₀ (by norm_num) h10 _)
  have hb6 : (B:ℝ)*4*((q:ℝ)*(q-p)) ≤ (B:ℝ)^6 := by
    calc
      _ ≤ (B:ℝ)*((B:ℝ)^3)*(B*B:ℝ) := by
        have : (0:ℝ) ≤ q-p := by linarith
        gcongr
      _ = _ := by ring
  apply lt_of_mul_lt_mul_left (a:=(B:ℝ)) _ (by positivity)
  linarith [mul_le_mul_of_nonneg_right hb6 hz.le]

theorem near (hb : 10 ≤ B) {a : ℤ} {d t : ℕ}
    (hp : lab B (theta B D) (pt a d t) = lab B (theta B D) a)
    (j : Fin D) (e : Scale D) (hj : j.val ≤ level e) (k : ℕ) (hk : k ≤ B^2) :
    ∃ x : ℝ, Rel ((k:ℝ)*F B D a d j.val (level e) t) x ∧
      |x| < 1/4 ∧ (B:ℝ)^6 * |x| < 1/4 := by
  let P := normAt B (theta B D) (pt a d t) j.val (level e)
  let R := normAt B (theta B D) a j.val (level e)
  have h := congrFun (congrArg Prod.snd hp) (j,e)
  simp only [lab, hj, ite_true, U, Nat.cast_pow] at h
  have h10 : (10:ℝ) ≤ B := by exact_mod_cast hb
  have hm := cell (x:=Int.fract P) (y:=Int.fract R) (A:=(B:ℝ)^12)
    (by have : (0:ℝ) < B := by linarith
        positivity) h
  exact ⟨_, ((relFrac P).symm.sub (relFrac R).symm).nmul k,
    less hb hm (Nat.cast_nonneg k) (by exact_mod_cast hk)⟩

theorem distinct (hb : 10 ≤ B) (hd : 0 < D) (hdb : D ≤ B) {a : ℤ} {d p q : ℕ}
    (hpos : 0 < p) (hpq : p < q) (hqB : q ≤ B)
    (hp : lab B (theta B D) (pt a d p) = lab B (theta B D) a)
    (hq : lab B (theta B D) (pt a d q) = lab B (theta B D) a)
    (hdp : 0 < d) (hstep : 2*(B*d) < (Q B D)^D) : False := by
  have hpB := hpq.le.trans hqB
  have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right d hpB)) hstep
  obtain ⟨s,hs,hl,hu⟩ := energy_at hb hd hdb hp (Nat.mul_pos hpos hdp) h
  obtain ⟨j,e,hj,he⟩ := pair hd hs
  subst s
  obtain ⟨x,hx,hx1,hx2⟩ := near hb hq j e hj (p^2) (Nat.pow_le_pow_left hpB 2)
  obtain ⟨y,hy,hy1,hy2⟩ := near hb hp j e hj (p*q) (by rw [sq]; exact Nat.mul_le_mul hpB hqB)
  have hrel := hx.sub hy
  rw [Nat.cast_pow, Nat.cast_mul, quadratic hb hpos hpB hqB hp hq j _ hj hu] at hrel
  obtain ⟨hlo,hhi⟩ := detect hb hpos hpq hqB hl hu
  have hsmall := abs_sub x y
  have heq := hrel.eq (lt_of_le_of_lt (abs_sub _ _) (by linarith))
  rw [heq, mul_sub] at hlo
  have hnon : 0 ≤ (B:ℝ)^6 := by positivity
  linarith [mul_le_mul_of_nonneg_left (le_abs_self x) hnon,
    mul_le_mul_of_nonneg_left (neg_le_abs y) hnon]

end
end E176
