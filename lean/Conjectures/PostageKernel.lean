import Conjectures.PostageAlign

namespace Postage
open Finset
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {W : I → J → ℤ} {U : J → I → ℤ} {d p : ℕ}

variable {M : Moduli I} {D c : ℕ}

def loss (W : I → J → ℤ) (U : J → I → ℤ) (D : ℕ) :=
  norm U * (D * (norm W * (norm U * norm W)))

theorem Inverts.quot (hi : Inverts W U d)
    (hd : ∀ i, (d:ℤ) ∣ (M.m i:ℤ)-1) (x : J → ℤ)
    (hx : ∀ i, (M.m i:ℤ) ∣ act W x i) :
    ∃ t : J → ℤ, ∀ i, ran W (re x) i = (M.m i:ℝ)*ran W (re t) i := by
  choose a ha using hx
  let v := fun i => ((M.m i:ℤ)-1) * a i
  obtain ⟨b,hb⟩ := hi.integral v (fun i => dvd_mul_of_dvd_left (hd i) _)
  refine ⟨x-b,fun i => ?_⟩
  have ht : re (x-b) = re x - re b := by ext j; simp [re]
  rw [ht,ran_sub,hb,ran_int]
  simp only [re,Pi.sub_apply,ha,v,Int.cast_mul,Int.cast_natCast,Int.cast_sub,Int.cast_one]
  ring

theorem Inverts.kernel_bound (hi : Inverts W U d)
    (hm : ∀ i, p ≤ M.m i ∧ M.m i ≤ p+D)
    {x t : J → ℤ} (he : ∀ i, ran W (re x) i = (M.m i:ℝ)*ran W (re t) i)
    (hx : ∀ j, |re x j| ≤ (p:ℝ)) (j : J) :
    |re x j - (p:ℝ)*re t j| ≤ (loss W U D:ℝ) := by
  have h₁ (i : I) : |ran W (re t) i| ≤ (norm W:ℝ) := by
    have hh := ran_bound W (Nat.cast_nonneg p) hx i
    rw [he,abs_mul,abs_of_pos (M.real_pos i),mul_comm (norm W:ℝ)] at hh
    apply le_of_mul_le_mul_left _ (M.real_pos i)
    exact hh.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (hm i).1) (Nat.cast_nonneg _))
  have h₂ (j : J) : |re t j| ≤ (norm U:ℝ) * norm W := by
    simpa only [hi.unique] using hi.bound (Nat.cast_nonneg _) h₁ j
  simp only [loss,Nat.cast_mul]
  refine hi.stability he (Nat.cast_nonneg D) (fun i => ?_) (by positivity) h₂ j
  rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast (hm i).1)),sub_le_iff_le_add']
  exact_mod_cast (hm i).2

end
end Postage
