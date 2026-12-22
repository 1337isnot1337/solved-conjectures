import Conjectures.Asides.Xkcd2529Lowest

/-! # An explicit Hammersley–Welsh comparison with bridges of the same length -/

namespace MarbleWalk.Bridges
open Finset
open scoped Classical
noncomputable section

private theorem strict_half {n N : ℕ} (hn : 0 < n) (hle : n ≤ N) :
    volume n Half ≤ ((bridges n).card:ℝ) * Real.exp (2*Real.sqrt N) := by
  let dec (x : Path × Finset ℕ) := rewind n 0 x.2 x.1
  have cov : (space n).filter Half ⊆ (bridges n ×ˢ codes n N).image dec := by
    intro w hw
    obtain ⟨hw,hh⟩ := mem_filter.mp hw
    obtain ⟨b,hb,S,hs,eq,ew⟩ := unfold_half hn (mem_space.mp hw) hh
    have hsb := mem_space.mp (mem_filter.mp hb).1
    have he : (↑(∑ i ∈ S, i):ℤ) ≤ N := eq.trans_le
      ((hsb.high _ hsb.has_tip).trans (by exact_mod_cast hle))
    exact mem_image.mpr ⟨(b,S),mem_product.mpr ⟨hb,
      mem_filter.mpr ⟨mem_powerset.mpr hs,by exact_mod_cast he⟩⟩,ew⟩
  have h := (card_le_card cov).trans (card_image_le.trans_eq (card_product _ _))
  rw [volume_eq]
  have hN := hn.trans_le hle
  apply le_trans (by exact_mod_cast h :
    (((space n).filter Half).card:ℝ) ≤ ((bridges n).card:ℝ) * (codes n N).card)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (codes_bound _ _ (show (0:ℝ) < 1 / Real.sqrt N by positivity)).trans
  rw [Real.exp_le_exp,one_div_one_div]
  have hp : 0 < Real.sqrt N := by positivity
  apply le_of_eq
  field_simp
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg N)]

private theorem two_more (n : ℕ) :
    ((space n).card:ℝ) ≤ (n+1:ℝ) * ((bridges (n+2)).card:ℝ) * Real.exp (4*Real.sqrt (↑(n+2:ℕ))) := by
  let e := Real.exp (2*Real.sqrt (↑(n+2:ℕ)))
  apply (split_lowest n).trans
  have h (m : ℕ) (hm : m ∈ range (n+1)) :
      volume (n-m+1) Half * volume (m+1) Half ≤ ((bridges (n+2)).card:ℝ) * (e*e) := by
    have hm := mem_range.mp hm
    have hv : 0 ≤ volume (m+1) Half := by rw [volume_eq]; positivity
    apply (mul_le_mul (strict_half (Nat.succ_pos _) (show n-m+1 ≤ n+2 by omega))
      (strict_half (Nat.succ_pos _) (show m+1 ≤ n+2 by omega)) hv (by positivity)).trans
    rw [mul_mul_mul_comm]
    have hb := mult (n-m+1) (m+1)
    rw [show n-m+1+(m+1) = n+2 by omega] at hb
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (mul_self_nonneg e)
  apply (sum_le_sum h).trans
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  unfold e
  rw [← Real.exp_add,← mul_assoc]
  exact le_of_eq (by ring_nf)

theorem same_length (N : ℕ) (hN : 0 < N) :
    ((space N).card:ℝ) ≤ ((bridges N).card:ℝ) * Real.exp (12*Real.sqrt N) := by
  by_cases h : N = 1
  · subst N
    have hc : (space 1).card = 4 := by rw [space_card]; decide
    have hb : 1 ≤ (bridges 1).card := by
      refine card_pos.mpr ⟨[(0,1),origin],mem_filter.mpr ⟨?_,?_⟩⟩
      · rw [mem_space,← mem_walks]; decide
      · simp [Bridge,Half,tip,origin]
    rw [hc,Nat.cast_one,Real.sqrt_one,mul_one]
    norm_num
    have hb' : (1:ℝ) ≤ (bridges 1).card := by exact_mod_cast hb
    nlinarith [Real.add_one_le_exp (12:ℝ)]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ N by omega)
  let x := Real.sqrt (↑(n+2:ℕ))
  have hc : (space 2).card = 12 := by rw [space_card]; decide
  have hs := submultiplicative n 2
  rw [hc] at hs
  have he : ((n:ℝ)+1)*12 ≤ Real.exp (8*x) := by
    rw [show 8*x = 4*x+4*x by ring,Real.exp_add]
    have hx : x^2 = (n:ℝ)+2 := by
      unfold x
      rw [Real.sq_sqrt (Nat.cast_nonneg _)]
      push_cast
      rfl
    have ha := Real.add_one_le_exp (4*x)
    have hp : 0 ≤ x := Real.sqrt_nonneg _
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  apply le_trans (by exact_mod_cast hs : ((space (n+2)).card:ℝ) ≤ ((space n).card:ℝ) * 12)
  apply (mul_le_mul_of_nonneg_right (two_more n) (show (0:ℝ) ≤ 12 by norm_num)).trans
  rw [show 12*Real.sqrt (↑(n+2:ℕ)) = 8*x+4*x by unfold x;ring,Real.exp_add]
  convert mul_le_mul_of_nonneg_left he (show 0 ≤ ((bridges (n+2)).card:ℝ) * Real.exp (4*x)
    by positivity) using 1 <;> unfold x <;> ring

end
end MarbleWalk.Bridges
