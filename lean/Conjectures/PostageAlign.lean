import Conjectures.PostageFraction

namespace Postage
open Finset
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {W : I → J → ℤ} {U : J → I → ℤ} {d p : ℕ}

variable {M : Moduli I} {D c : ℕ}

def start (M : Moduli I) (U : J → I → ℤ) (d : ℕ) (z : I → ℤ) :=
  decode U d (M.frac z - re z)

theorem Inverts.lift (hi : Inverts W U d)
    (hd : ∀ i, (d:ℤ) ∣ (M.m i:ℤ)-1) (z : I → ℤ) (t : J → ℤ) :
    ∃ x : J → ℤ, M.frac (act W x) = ran W (start M U d z + re t) := by
  let v := fun i => ((M.m i:ℤ)-1) * (act W t i - z i)
  obtain ⟨a,ha⟩ := hi.integral v (fun i => dvd_mul_of_dvd_left (hd i) _)
  refine ⟨a+t,?_⟩
  rw [ran_add,start,hi.solve]
  have hr : re (a+t) = re a + re t := by ext i; simp [re]
  ext i
  apply mul_left_cancel₀ (M.real_pos i).ne'
  rw [M.cancel,← ran_int,hr,ran_add,ha,ran_int]
  simp only [Pi.add_apply,Pi.sub_apply,mul_add,mul_sub,M.cancel]
  simp only [re,v,Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_one]
  ring

def drift (U : J → I → ℤ) (W : I → J → ℤ) (D : ℕ) :=
  norm U * (D * (norm W * 2))

theorem Inverts.close (hi : Inverts W U d) (hm : ∀ i, p ≤ M.m i ∧ M.m i ≤ p+D)
    {x : J → ℤ} {y : J → ℝ} (he : M.frac (act W x) = ran W y)
    (hy : ∀ j, |y j| ≤ 2) (j : J) :
    |re x j - (p:ℝ)*y j| ≤ (drift U W D:ℝ) := by
  have h (i : I) : ran W (re x) i = (M.m i:ℝ)*ran W y i := by
    rw [ran_int,← he,M.cancel]
  simp only [drift,Nat.cast_mul,Nat.cast_ofNat]
  refine hi.stability h (Nat.cast_nonneg D) (fun i => ?_) (by norm_num) hy j
  have hl : (p:ℝ) ≤ M.m i := by exact_mod_cast (hm i).1
  rw [abs_of_nonneg (sub_nonneg.mpr hl),sub_le_iff_le_add']
  exact_mod_cast (hm i).2

end
end Postage
