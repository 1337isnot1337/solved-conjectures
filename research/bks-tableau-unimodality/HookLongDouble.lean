import HookLongMass
import HookLongChoice

/-! # A lower bound on the convolution of two divisor sums -/

namespace HookAudit.Long
open Finset Forms

variable {m i x : ℕ}

def allowed (m i x : ℕ) :=
  (pairs (scale m i)).filter fun y => x ∈ slices i y.1 y.2

private theorem per_slice (big : 500 ≤ m) (high : m ≤ i) (x : ℕ) :
    ((allowed m i x).card:ℤ)*((m:ℤ)*m) ≤ 4096*(B m x * B m (i-x)) := by
  let T := divisors (Icc 2 m) x ×ˢ divisors (Icc 2 m) (i-x)
  let f := fun y : ℕ × ℕ => (chosen m i x y.1,chosen m i (i-x) y.2)
  have spec (y : ℕ × ℕ) (mem : y ∈ allowed m i x) :
      0 < x ∧ 0 < i-x ∧ y.1 ∣ x ∧ y.2 ∣ i-x ∧ f y ∈ T ∧
        m ≤ 64*(f y).1 ∧ m ≤ 64*(f y).2 := by
    obtain ⟨h,u⟩ := mem_filter.mp mem
    obtain ⟨v,a,b,d,e⟩ := mem_filter.mp u
    obtain ⟨r,s⟩ := mem_product.mp (mem_filter.mp h).1
    have lo : 0 < x := by omega
    have hi : 0 < i-x := by omega
    obtain ⟨la,ha,ga,da⟩ := choice_bounds big high a (by omega) r d
    obtain ⟨lb,hb,gb,db⟩ := choice_bounds big high b (by omega) s e
    exact ⟨lo,hi,d,e,mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨la,ha⟩,lo,da⟩,mem_filter.mpr
        ⟨mem_Icc.mpr ⟨lb,hb⟩,hi,db⟩⟩,ga,gb⟩
  have e : B m x * B m (i-x) = ∑ y ∈ T, (y.1:ℤ)*y.2 := by
    unfold T
    rw [sum_product]
    simp only [B,mass,sum_mul,mul_sum]
    rw [sum_comm]
  rw [e,mul_sum,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum_of_injOn f
  · intro y hy z hz eq
    obtain ⟨a,b,d,e,_⟩ := spec y hy
    obtain ⟨-, -,u,v,_⟩ := spec z hz
    exact Prod.ext (choice_injective a d u (congrArg Prod.fst eq))
      (choice_injective b e v (congrArg Prod.snd eq))
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact (spec y hy).2.2.2.2.1
  · intro y hy
    obtain ⟨-, -, -, -, -,a,b⟩ := spec y hy
    have h : m*m ≤ 4096*((f y).1*(f y).2) := by nlinarith only [Nat.mul_le_mul a b]
    exact_mod_cast h
  intro y _ _
  positivity

theorem divisor_pair (big : 500 ≤ m) (high : m ≤ i) :
    (m:ℤ)^2*i ≤ 262144*conv (B m) (B m) i := by
  have flip : (∑ x ∈ range (i+1), (allowed m i x).card) =
      ∑ y ∈ pairs (scale m i), (slices i y.1 y.2).card := by
    simp only [allowed,card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    rw [slices,card_filter]
    apply sum_congr rfl
    intro u hu
    simp only [mem_filter,hu,true_and]
  have h := slices_many big high
  rw [← flip] at h
  have c : (i:ℤ) ≤ 64*(∑ x ∈ range (i+1), ((allowed m i x).card:ℤ)) := by exact_mod_cast h
  have lo := sum_le_sum (s := range (i+1)) (fun x _ => per_slice big high x)
  rw [← sum_mul,← mul_sum] at lo
  rw [conv]
  nlinarith only [lo,mul_le_mul_of_nonneg_right c (sq_nonneg (m:ℤ))]

end HookAudit.Long
