import Conjectures.Asides.Xkcd2529Residues

/-! # From a separated-triple estimate to a bound for the entire mean -/

namespace MarbleWalk.Quantitative
open Finset
open scoped Classical
noncomputable section

def Trips (n b : ℕ) (p : ℝ) :=
  ∀ i j q, i+b ≤ j → j+b ≤ q → q ≤ n → chance n (inlineAt i j q) ≤ p

variable {N k s m b : ℕ} {p : ℝ}

theorem section_prob (h : Trips (N*k) b p) (hp : 0 ≤ p)
    (hs : k ≤ s*m) (hb : b ≤ N*s) (r : ℕ) :
    chance (N*k) (hasTriple N (sectionAt k s r)) ≤ (m:ℝ)^3 * p := by
  let T := sectionAt k s r
  let U := (T ×ˢ T ×ˢ T).filter fun (i,j,q) => i < j ∧ j < q
  let f := fun (x : ℕ × ℕ × ℕ) => inlineAt (N*x.1) (N*x.2.1) (N*x.2.2)
  have he : (U.card:ℝ) ≤ (m:ℝ)^3 := by
    have hm : T.card ≤ m := section_card hs
    norm_cast
    apply (card_filter_le _ _).trans
    rw [card_product,card_product,pow_succ,sq,mul_assoc]
    exact Nat.mul_le_mul hm (Nat.mul_le_mul hm hm)
  refine le_trans (chance_union_bound U f ?_ ?_) (mul_le_mul_of_nonneg_right he hp)
  · rintro w _ ⟨i,hi,j,hj,q,hq,hij,hjq,hw⟩
    exact ⟨(i,j,q),mem_filter.mpr ⟨mem_product.mpr ⟨hi,mem_product.mpr ⟨hj,hq⟩⟩,hij,hjq⟩,hw⟩
  rintro ⟨i,j,q⟩ ht
  obtain ⟨ht,hij,hjq⟩ := mem_filter.mp ht
  obtain ⟨hi,ht⟩ := mem_product.mp ht
  obtain ⟨hj,hq⟩ := mem_product.mp ht
  have gap {x y : ℕ} (hx : x ∈ T) (hy : y ∈ T) (hlt : x < y) :
      N*x+b ≤ N*y := (Nat.add_le_add_left hb _).trans
    ((Nat.left_distrib _ _ _).symm.le.trans (Nat.mul_le_mul_left N (section_gap hx hy hlt)))
  exact h _ _ _ (gap hi hj hij) (gap hj hq hjq)
    (Nat.mul_le_mul_left N (mem_range.mp (mem_filter.mp hq).1).le)

theorem partition_mean (hN : 0 < N) (h : Trips (N*k) b p) (hp : 0 ≤ p)
    (hs : k ≤ s*m) (hs' : 0 < s) (hb : b ≤ N*s) :
    mean N k ≤ s * (2 + (m:ℝ)^4 * p) := by
  let W := space (N*k)
  have he (r : ℕ) :
      ∑ w ∈ W, (2 + m * bit (hasTriple N (sectionAt k s r) w)) ≤
        (2 + (m:ℝ)^4 * p) * W.card := by
    have hu := section_prob h hp hs hb r
    rw [chance,div_le_iff₀ (count_pos _)] at hu
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
    change (W.card:ℝ)*2 + m * volume (N*k) (hasTriple N (sectionAt k s r)) ≤ _
    apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg m))).trans
    unfold W; exact le_of_eq (by ring)
  rw [mean,Nat.cast_sum,div_le_iff₀ (count_pos _)]
  refine (sum_le_sum (fun w hw => combined hN hs hs' (mem_space.mp hw))).trans ?_
  rw [sum_comm]
  apply (sum_le_card_nsmul _ _ _ (fun r _ => he r)).trans
  rw [card_range,nsmul_eq_mul,← mul_assoc]

theorem sparse_bound {x c : ℝ} (hN : 0 < N) (hk : 0 < k) (hx : 2 ≤ x)
    (hc : 0 < c) (hb : (b:ℝ)*x ≤ (N*k:ℕ)) (h : Trips (N*k) b (c/x^5)) :
    mean N k ≤ 2 + (4+2*c) * k / x := by
  let m := ⌊x⌋₊
  let s := k/m + 1
  have hx' : 0 < x := by linarith
  have hp : 1 ≤ m := Nat.le_floor (by norm_num;linarith)
  have hm : (m:ℝ) ≤ x := Nat.floor_le hx'.le
  have hf : x ≤ 2*m := by have e := Nat.lt_floor_add_one x;unfold m;linarith
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hp
  have hs : k ≤ s*m := by
    have h' := Nat.mod_add_div k m
    have := Nat.mod_lt k hp
    unfold s
    rw [Nat.add_mul,mul_comm _ m,one_mul]
    omega
  have hgap : b ≤ N*s := by
    apply le_of_mul_le_mul_right _ hp
    apply le_trans _ (show N*k ≤ N*s*m from by rw [mul_assoc];exact Nat.mul_le_mul_left N hs)
    exact_mod_cast (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg b)).trans hb
  have hv : (s:ℝ) ≤ 2*k := by
    have h' := Nat.div_le_self k m
    exact_mod_cast (show s ≤ 2*k by unfold s;omega)
  have hu : (s:ℝ)*x ≤ 2*k+x := by
    have h' : ((k/m:ℕ):ℝ)*m ≤ k := by exact_mod_cast Nat.div_mul_le_self k m
    unfold s
    rw [Nat.cast_add,Nat.cast_one]
    linarith [mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α := ℝ) (k/m))]
  apply (partition_mean hN h (by positivity) hs (Nat.succ_pos _) hgap).trans
  have e : (m:ℝ)^4 * (c/x^5) ≤ c/x := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm'.le hm 4) (by positivity)).trans_eq ?_
    field_simp
  apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl e) (Nat.cast_nonneg s)).trans
  field_simp
  linarith [mul_le_mul_of_nonneg_left hv hc.le]

end
end MarbleWalk.Quantitative
