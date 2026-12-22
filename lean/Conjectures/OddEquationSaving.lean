import Conjectures.OddEquationCorner

/-! The surviving corner has negative sign in the monochromatic average. -/
namespace OddEquation
open Finset
noncomputable section

variable {I : Type} [Fintype I] {k d : ℕ} {a : I → ℤ}

theorem signProduct_eq (a : I → ℤ) : signProduct a = ∏ i, dir (a i) := by
  simp [signProduct,dir]

theorem abs_signProduct (a : I → ℤ) : |signProduct a| = 1 := by
  simp [signProduct_eq,Finset.abs_prod]

variable [DecidableEq I]

theorem matched_phase {m : I} (hk : Odd k) (he : Even (univ.erase m).card)
    {x : I → Arm k} (h : Matches a m (univ.erase m) x) :
    signProduct a * dir (a m) * phase (univ.erase m) x = 1 := by
  have hf : phase (univ.erase m) x = ∏ i ∈ univ.erase m, dir (a i) := by
    calc
      _ = ∏ i ∈ univ.erase m, (-dir (a m))*dir (a i) := by
        exact prod_congr rfl fun i hi => by rw [h i hi,tip_sign hk (abs_align _ _ _),
          align,neg_mul]
      _ = _ := by
        rw [prod_mul_distrib,prod_const,he.neg_pow]
        have hh : dir (a m)^(univ.erase m).card = 1 := by
          unfold dir
          split
          · exact one_pow _
          · exact he.neg_one_pow
        rw [hh,one_mul]
  rw [hf,signProduct_eq,← mul_prod_erase _ _ (mem_univ m),
    mul_right_comm (dir (a m)) _ (dir (a m)),dir_self,one_mul,
    ← prod_mul_distrib]
  simp

theorem flip_signed (a : I → ℤ) {s : Finset I} (hs : s.Nonempty)
    (hd : Even d) (hp : 0 < d) (hk : d < k) (m : I) (ρ y : ℝ) :
    signProduct a * signed k d a s ρ y =
      -(∑ x : I → Arm k, (signProduct a * dir (a m) * phase s x) *
        cutPow d (dir (a m) * (y+ρ*wave a s x))) := by
  unfold dir
  split
  · rw [reverse_cut a hs hd hp hk, mul_neg, mul_sum]
    simp only [one_mul,mul_one,mul_assoc]
  · rw [signed,mul_sum]
    simp only [mul_neg,neg_mul,mul_one,one_mul,mul_assoc,sum_neg_distrib,neg_neg]

theorem saving {m : I} (ha : ∀ i, a i ≠ 0) (hs : (univ.erase m).card = d)
    (hd : Even d) (hp : 0 < d) (hk : d < k) (ho : Odd k)
    {η ρ : ℝ} (hρ : 0 < ρ) (hη : 0 < η * mass a (univ.erase m))
    (hη' : η * mass a (univ.erase m) < 2) :
    signProduct a * signed k d a (univ.erase m) ρ (push k a (univ.erase m) m η ρ) < 0 := by
  let s := univ.erase m
  have hs' : s.Nonempty := card_pos.mp (hs.symm ▸ hp)
  have he : Even s.card := hs.symm ▸ hd
  rw [flip_signed a hs' hd hp hk m,neg_lt_zero]
  refine sum_pos' (fun x _ => ?_) ?_
  · by_cases hx : 0 < dir (a m) * (push k a s m η ρ + ρ*wave a s x)
    · rw [matched_phase ho he (only_tip ha m s hρ hη' x hx),one_mul]
      exact pow_nonneg (le_max_left _ _) _
    · rw [cutPow,max_eq_left (le_of_not_gt hx),zero_pow hp.ne',mul_zero]
  · let x := fun i => tip k (align a m i)
    have hx : Matches a m s x := fun _ _ => rfl
    refine ⟨x,mem_univ _,?_⟩
    have hu := positive_tip a m s hρ hη x hx
    rw [matched_phase ho he hx,one_mul,cutPow,max_eq_right hu.le]
    exact pow_pos hu _

end
end OddEquation
