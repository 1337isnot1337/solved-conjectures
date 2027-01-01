import HookLongMass
import HookLongStep

/-! # Upper bounds for the long numerator degrees -/

namespace HookAudit.Long
open Finset Forms Formula

def top (m n : ℕ) := Ioc (n-2*m) n
def E (m n : ℕ) := mass (top m n)

variable {m n i k s : ℕ}

theorem top_bound (wide : 40*m ≤ n) (hs : s ∈ top m n) :
    0 < s ∧ s ≤ n ∧ 19*n ≤ 20*s := by
  have h := mem_Ioc.mp hs
  omega

theorem E_early (wide : 40*m ≤ n) (low : 20*i < 19*n) : E m n i = 0 := by
  rw [E,mass]
  apply sum_eq_zero
  intro s hs
  obtain ⟨h,pos,d⟩ := mem_filter.mp hs
  have b := top_bound wide h
  have := Nat.le_of_dvd pos d
  omega

theorem E_window (wide : 40*m ≤ n) (k : ℕ) :
    (∑ i ∈ Icc (k-n/4) k, E m n i) ≤ 2*(m:ℤ)*n := by
  rw [E,mass_sum]
  refine (sum_le_sum (g := fun _ => (n:ℤ)) ?_).trans ?_
  · intro s hs
    have h := top_bound wide hs
    have b := mult_upper (k-n/4) k h.1
    have c : (mult (Icc (k-n/4) k) s).card ≤ 1 := by
      by_contra! no
      have u := Nat.mul_le_mul_right s no
      omega
    exact_mod_cast (show (mult (Icc (k-n/4) k) s).card*s ≤ n by
      have := Nat.mul_le_mul_right s c
      omega)
  rw [sum_const,nsmul_eq_mul,top,Nat.card_Ioc]
  exact mul_le_mul_of_nonneg_right (by omega) (by positivity)

private theorem progression (wide : 40*m ≤ n) (i : ℕ) {l : ℕ} (pos : 0 < l) :
    (∑ s ∈ top m n, (s:ℤ)*B m (i-l*s)) ≤ 3*(m:ℤ)^2*l*n := by
  let A := (top m n).filter (fun s => l*s ≤ i)
  have h : (∑ s ∈ top m n, (s:ℤ)*B m (i-l*s)) =
      ∑ s ∈ A, (s:ℤ)*B m (i-l*s) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro s hs out
    have no : ¬l*s ≤ i := fun t => out (mem_filter.mpr ⟨hs,t⟩)
    rw [Nat.sub_eq_zero_of_le (not_le.mp no).le,B,mass_zero,mul_zero]
  let r := i-l*(n-2*m)
  let a := i-l*n
  have b : (∑ s ∈ A, (s:ℤ)*B m (i-l*s)) ≤ (n:ℤ)*(∑ j ∈ Icc a r, B m j) := by
    rw [mul_sum]
    apply sum_le_sum_of_injOn (fun s => i-l*s)
    · intro s hs t ht e
      have u := (mem_filter.mp hs).2
      have v := (mem_filter.mp ht).2
      apply Nat.eq_of_mul_eq_mul_left pos
      dsimp only at e
      omega
    · intro j hj
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hj
      obtain ⟨v,w⟩ := mem_Ioc.mp (mem_filter.mp hs).1
      exact mem_Icc.mpr ⟨Nat.sub_le_sub_left (Nat.mul_le_mul_left l w) _,
        Nat.sub_le_sub_left (Nat.mul_le_mul_left l v.le) _⟩
    · intro s hs
      exact mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr
        (mem_Ioc.mp (mem_filter.mp hs).1).2) (mass_nonneg _ _)
    intro j _ _
    exact mul_nonneg (by positivity) (mass_nonneg _ _)
  have c : r-a+m ≤ 3*m*l := by
    have u := Nat.mul_sub l n (2*m)
    have v := Nat.mul_le_mul_left m pos
    unfold r a
    have e := Nat.mul_le_mul_left l (show 2*m ≤ n by omega)
    have gap : i-l*(n-2*m)-(i-l*n) ≤ l*(2*m) := by omega
    nlinarith only [gap,v]
  have c' : ((r-a:ℕ)+m:ℤ) ≤ 3*m*l := by exact_mod_cast c
  rw [h]
  refine (b.trans (mul_le_mul_of_nonneg_left (B_window m _ _) (by positivity))).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_left c' (show (0:ℤ) ≤ n*m by positivity)]

private theorem sparse (wide : 40*m ≤ n) (i : ℕ) (hs : s ∈ top m n) :
    (∑ x ∈ mult (range (i+1)) s, (s:ℤ)*B m (i-x)) ≤
      ∑ l ∈ Icc 1 (2*i/n), (s:ℤ)*B m (i-l*s) := by
  have h := top_bound wide hs
  apply sum_le_sum_of_injOn (fun x => x/s)
  · intro x hx y hy e
    change x/s = y/s at e
    have l := Nat.div_mul_cancel (mem_filter.mp hx).2.2
    have r := Nat.div_mul_cancel (mem_filter.mp hy).2.2
    rw [e,r] at l
    exact l.symm
  · intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    obtain ⟨m,p,d⟩ := mem_filter.mp hx
    have v := Nat.lt_succ_iff.mp (mem_range.mp m)
    refine mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd p d) h.1,
      (Nat.le_div_iff_mul_le (by omega : 0 < n)).mpr ?_⟩
    nlinarith only [Nat.div_mul_cancel d,v,
      Nat.mul_le_mul_left (x/s) (by omega : n ≤ 2*s)]
  · intro x hx
    rw [Nat.div_mul_cancel (mem_filter.mp hx).2.2]
  intro l _ _
  exact mul_nonneg (by positivity) (mass_nonneg _ _)

theorem E_B (wide : 40*m ≤ n) (i : ℕ) :
    (n:ℤ) * conv (E m n) (B m) i ≤ 12*(m:ℤ)^2*i^2 := by
  have l : conv (E m n) (B m) i ≤
      ∑ s ∈ top m n, ∑ l ∈ Icc 1 (2*i/n), (s:ℤ)*B m (i-l*s) := by
    simp only [conv,E,mass,divisors,sum_mul,sum_filter,ite_mul,zero_mul]
    rw [sum_comm]
    apply sum_le_sum
    intro s hs
    rw [← sum_filter]
    exact sparse wide i hs
  rw [sum_comm] at l
  let t := 2*i/n
  have c : conv (E m n) (B m) i ≤ ∑ _ ∈ Icc 1 t, 3*(m:ℤ)^2*t*n := by
    refine l.trans (sum_le_sum ?_)
    intro j hj
    obtain ⟨a,b⟩ := mem_Icc.mp hj
    refine (progression wide i a).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Int.ofNat_le.mpr b) (by positivity)) (by positivity)
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at c
  have e : (n:ℤ)*t ≤ 2*i := by exact_mod_cast (Nat.mul_div_le (2*i) n)
  nlinarith only [mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α := ℤ) n),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e 2) (sq_nonneg (m:ℤ))]

end HookAudit.Long
