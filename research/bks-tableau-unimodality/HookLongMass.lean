import HookQuadratic

/-! # Divisor sums and their mass on intervals -/

namespace HookAudit.Long
open Finset Forms Formula

variable {m i l r h : ℕ}

def divisors (S : Finset ℕ) (i : ℕ) := S.filter fun h => 0 < i ∧ h ∣ i

def mass (S : Finset ℕ) : Seq := fun i => ∑ h ∈ divisors S i, (h:ℤ)

def B (m : ℕ) := mass (Icc 2 m)

theorem mass_nonneg (S : Finset ℕ) : 0 ≤ mass S := by
  intro n
  exact sum_nonneg fun h _ => Nat.cast_nonneg _

theorem mass_zero (S : Finset ℕ) : mass S 0 = 0 := by
  simp [mass,divisors]

theorem log_mass {ds : List ℕ} (nd : ds.Nodup) : logSum ds = mass ds.toFinset := by
  funext i
  by_cases h : 0 < i
  · simp [logSum_set nd h,mass,divisors,h]
  rw [show i = 0 by omega,logSum_zero,mass_zero]

theorem log_bottom (m : ℕ) : logSum (second m 0) = B m := by
  rw [second,log_mass (((number_nodup m).erase _).erase _),B]
  congr 1
  ext j
  rw [List.mem_toFinset,((number_nodup m).erase 0).mem_erase_iff,
    (number_nodup m).mem_erase_iff,number_mem,mem_Icc]
  omega

def mult (T : Finset ℕ) (h : ℕ) := T.filter fun i => 0 < i ∧ h ∣ i

theorem mass_sum (S T : Finset ℕ) :
    (∑ i ∈ T, mass S i) = ∑ h ∈ S, (mult T h).card*(h:ℤ) := by
  simp only [mass,divisors,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

theorem mult_upper (l r : ℕ) (pos : 0 < h) :
    (mult (Icc l r) h).card*h ≤ r-l+h := by
  have c : (mult (Icc l r) h).card ≤ (Icc ((l+h-1)/h) (r/h)).card := by
    apply card_le_card_of_injOn (fun i => i/h)
    · intro i m
      obtain ⟨v,_,d⟩ := mem_filter.mp m
      have ⟨a,b⟩ := mem_Icc.mp v
      refine mem_Icc.mpr ⟨?_,Nat.div_le_div_right b⟩
      apply Nat.lt_succ_iff.mp
      rw [Nat.div_lt_iff_lt_mul pos,Nat.succ_mul,Nat.div_mul_cancel d]
      omega
    intro i hi j hj eq
    change i/h = j/h at eq
    have l₁ := Nat.div_mul_cancel (mem_filter.mp hi).2.2
    have l₂ := Nat.div_mul_cancel (mem_filter.mp hj).2.2
    rw [eq,l₂] at l₁
    exact l₁.symm
  rw [Nat.card_Icc] at c
  have hi := Nat.div_mul_le_self r h
  have lo := Nat.div_add_mod (l+h-1) h
  have more := Nat.mod_lt (l+h-1) pos
  by_cases small : r/h+1 < (l+h-1)/h
  · rw [show (mult (Icc l r) h).card = 0 by omega,zero_mul]
    omega
  have b := Nat.mul_le_mul_right h c
  rw [Nat.sub_mul,Nat.add_mul,one_mul,mul_comm ((l+h-1)/h)] at b
  omega

theorem mult_lower (r : ℕ) (pos : 0 < h) :
    r < (mult (range (r+1)) h).card*h+h := by
  have c : (Icc 1 (r/h)).card ≤ (mult (range (r+1)) h).card := by
    apply card_le_card_of_injOn (fun j => j*h)
    · intro j m
      have ⟨a,b⟩ := mem_Icc.mp m
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        ((Nat.le_div_iff_mul_le pos).mp b)),Nat.mul_pos a pos,dvd_mul_left _ _⟩
    intro j _ k _ e
    exact Nat.eq_of_mul_eq_mul_right pos e
  rw [Nat.card_Icc,Nat.add_sub_cancel] at c
  have q := Nat.mul_le_mul_right h c
  have u := Nat.div_add_mod r h
  have v := Nat.mod_lt r pos
  rw [mul_comm h] at u
  omega

theorem B_window (m l r : ℕ) :
    (∑ j ∈ Icc l r, B m j) ≤ (m:ℤ)*((r-l:ℕ)+m:ℤ) := by
  rw [B,mass_sum]
  refine (sum_le_sum (g := fun _ => ((r-l:ℕ)+m:ℤ)) ?_).trans ?_
  · intro h mh
    have ⟨a,b⟩ := mem_Icc.mp mh
    exact_mod_cast (mult_upper l r (show 0 < h by omega)).trans (Nat.add_le_add_left b _)
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [Nat.card_Icc]
  omega

theorem B_mass (big : 15 ≤ m) (high : 14*m ≤ i) :
    (m:ℤ)*i ≤ 30*(∑ j ∈ range (i/14+1), B m j) := by
  have lower (h) (mh : h ∈ Icc 2 m) :
      (i:ℤ) ≤ 28*((mult (range (i/14+1)) h).card*(h:ℤ)) := by
    obtain ⟨a,b⟩ := mem_Icc.mp mh
    have pos : 0 < h := by omega
    have v := mult_lower (i/14) pos
    have g : h ≤ (mult (range (i/14+1)) h).card*h := by
      have one : 0 < (mult (range (i/14+1)) h).card :=
        card_pos.mpr ⟨h,mem_filter.mpr ⟨mem_range.mpr (by omega),pos,dvd_refl _⟩⟩
      simpa using Nat.mul_le_mul_right h one
    exact_mod_cast (show i ≤ 28*((mult (range (i/14+1)) h).card*h) by omega)
  rw [B,mass_sum]
  have h := sum_le_sum lower
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,← mul_sum] at h
  have v : (m:ℤ) = ↑(m+1-2:ℕ)+1 := by omega
  nlinarith only [h,show (m:ℤ) ≥ 15 by omega,v,show 0 ≤ (i:ℤ) by omega]

end HookAudit.Long
