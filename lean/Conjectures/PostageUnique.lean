import Conjectures.PostageKernel

namespace Postage
open Finset
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {W : I → J → ℤ} {U : J → I → ℤ} {d p : ℕ}

variable {M : Moduli I} {D c : ℕ}

def tight (n : ℕ) (x y : ℤ) := -(n:ℤ) < x-y ∧ x-y < (n:ℤ)

theorem tight.nat {n x y : ℕ} (hx : x < n) (hy : y < n) : tight n x y := by
  unfold tight
  omega

theorem tight.neg {n : ℕ} {x y : ℤ} (h : tight n x y) : tight n (-x) (-y) := by
  unfold tight at *
  omega

theorem tight.self {n : ℕ} (hn : 0 < n) (x : ℤ) : tight n x x := by
  unfold tight
  omega

theorem Inverts.kill (hi : Inverts W U d)
    (hm : ∀ i, p ≤ M.m i ∧ M.m i ≤ p+D)
    (hd : ∀ i, (d:ℤ) ∣ (M.m i:ℤ)-1) {x : J → ℤ}
    (hx : ∀ j, |re x j| + (loss W U D:ℝ) < (p:ℝ))
    (hw : ∀ i, (M.m i:ℤ) ∣ act W x i) : x = 0 := by
  obtain ⟨t,he⟩ := hi.quot hd x hw
  have hb (j : J) : |re x j| ≤ (p:ℝ) := by linarith [hx j,Nat.cast_nonneg (α:=ℝ) (loss W U D)]
  have ht (j : J) : t j = 0 := by
    by_contra hn
    have hu := hi.kernel_bound hm he hb j
    have ha : (1:ℝ) ≤ |re t j| := by
      rw [re,← Int.cast_abs]
      exact_mod_cast (show (1:ℤ) ≤ |t j| by have := abs_pos.mpr hn;omega)
    have hv : (p:ℝ) ≤ |(p:ℝ)*re t j| := by
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) ha
    have hs := abs_sub_le ((p:ℝ)*re t j) (re x j) 0
    rw [sub_zero,sub_zero,abs_sub_comm] at hs
    linarith [hx j]
  have hr : ran W (re x) = ran W (0 : J → ℝ) := by
    ext i
    rw [he]
    simp [ran,re,ht]
  ext j
  simpa [re] using congrFun (hi.injective hr) j

theorem Inverts.separate (hi : Inverts W U d)
    (hm : ∀ i, p ≤ M.m i ∧ M.m i ≤ p+D)
    (hd : ∀ i, (d:ℤ) ∣ (M.m i:ℤ)-1)
    {n : ℕ} (hn : n + loss W U D ≤ p) {x y : J → ℤ}
    (hx : ∀ j, tight n (x j) (y j))
    (hw : ∀ i, (M.m i:ℤ) ∣ act W x i - act W y i) : x = y := by
  apply sub_eq_zero.mp
  refine hi.kill hm hd ?_ (by rw [act_sub];exact hw)
  intro j
  have ha : |re (x-y) j| < (n:ℝ) := by
    rw [abs_lt]
    simp only [re,Pi.sub_apply,Int.cast_sub]
    exact_mod_cast hx j
  exact (add_lt_add_of_lt_of_le ha le_rfl).trans_le (by exact_mod_cast hn)

end
end Postage
