module

public import Conjectures.MajorityRegular.ProfileRadix

/-!
# Shifts and count polynomials for the two types of masks
-/

@[expose] public section

/-! Permutation and translation of the variable marking each color. -/
namespace RegularMajority.Paired.Counts.Encoding
open Finset
noncomputable section

lemma value_add (p q : Cube) (n X Y Z : ℕ) :
    value (fun i j k => p i j k + q i j k) n X Y Z =
      value p n X Y Z + value q n X Y Z := by
  simp only [value,add_mul,sum_add_distrib]

lemma value_mul (a : ℕ) (p : Cube) (n X Y Z : ℕ) :
    value (fun i j k => a * p i j k) n X Y Z = a * value p n X Y Z := by
  simp only [value,sum_mul,mul_sum,mul_assoc]

lemma rect (p : Cube) (n X Y Z : ℕ) :
    value p n X Y Z = ∑ i ∈ range (n+1), ∑ j ∈ range (n+1),
      if i+j ≤ n then p i j (n-i-j) * Z^(n-i-j) * Y^j * X^i else 0 := by
  unfold value
  refine sum_congr rfl ?_
  intro i hi
  rw [mem_range] at hi
  rw [← sum_subset (s₁ := range (n-i+1)) (s₂ := range (n+1))
    (range_mono (show n-i+1 ≤ n+1 by omega))]
  · rw [sum_mul]
    refine sum_congr rfl ?_
    intro j hj
    rw [mem_range] at hj
    rw [ite_eq_left (by omega)]
  · intro j _ hj
    rw [mem_range] at hj
    rw [ite_eq_right (by omega)]

lemma swapXY (p : Cube) (n X Y Z : ℕ) :
    value (fun i j k => p j i k) n X Y Z = value p n Y X Z := by
  rw [rect,rect,sum_comm]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  rw [show n-j-i = n-i-j by omega,show j+i = i+j by omega,mul_right_comm]

lemma swapYZ (p : Cube) (n X Y Z : ℕ) :
    value (fun i j k => p i k j) n X Y Z = value p n X Z Y := by
  unfold value
  refine sum_congr rfl ?_
  intro i hi
  congr 1
  rw [← sum_range_reflect _ (n-i+1)]
  refine sum_congr rfl ?_
  intro j hj
  rw [mem_range] at hj
  rw [Nat.add_sub_cancel,show n-i-(n-i-j) = j by omega,mul_right_comm]

lemma cycle (p : Cube) (n X Y Z : ℕ) :
    value (fun i j k => p k i j) n X Y Z = value p n Z X Y := by
  rw [← swapXY p,← swapYZ (fun i j k => p j i k)]

lemma value_x (p : Cube) (n X Y Z : ℕ) (hn : 1 ≤ n) :
    value (pushX p) n X Y Z = X * value p (n-1) X Y Z := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  unfold value
  rw [sum_range_succ',Nat.succ_sub_one]
  simp only [pushX,Nat.succ_ne_zero,ite_false,ite_true,Nat.sub_zero,
    Nat.succ_sub_succ_eq_sub,zero_mul,sum_const_zero,add_zero,mul_sum]
  refine sum_congr rfl ?_
  intro i _
  rw [pow_succ']
  ring

lemma value_y (p : Cube) (n X Y Z : ℕ) (hn : 1 ≤ n) :
    value (pushY p) n X Y Z = Y * value p (n-1) X Y Z := by
  rw [← swapXY,← swapXY p]
  change value (pushX (fun i j k => p j i k)) n Y X Z = _
  rw [value_x _ _ _ _ _ hn]

lemma value_z (p : Cube) (n X Y Z : ℕ) (hn : 1 ≤ n) :
    value (pushZ p) n X Y Z = Z * value p (n-1) X Y Z := by
  rw [← swapYZ,← swapYZ p]
  change value (pushY (fun i j k => p i k j)) n X Z Y = _
  rw [value_y _ _ _ _ _ hn]

lemma value_read (w n X Y : ℕ) :
    value (fun i j _ => unpack w i j) n X Y 1 = read w n X Y := by
  have a (f : ℕ → ℕ) (m : ℕ) : tsum f m = ∑ i ∈ range m, f i := by
    induction m with
    | zero => simp [tsum]
    | succ m ih => rw [tsum,ih,sum_range_succ]
  unfold read
  split
  next h => simp [h,value,unpack]
  next => simp only [readback,a,value,one_pow,mul_one]

lemma value_congr {p q : Cube} (n X Y Z : ℕ)
    (h : ∀ i j k, i+j+k = n → p i j k = q i j k) :
    value p n X Y Z = value q n X Y Z := by
  unfold value
  refine sum_congr rfl ?_
  intro i hi
  rw [mem_range] at hi
  congr 1
  refine sum_congr rfl ?_
  intro j hj
  rw [mem_range] at hj
  rw [h _ _ _ (by omega)]

lemma value_zero (p : Cube) (n X Y Z : ℕ) (h : ∀ i j k, i+j+k = n → p i j k = 0) :
    value p n X Y Z = 0 := by
  rw [value_congr (q := fun _ _ _ => 0) n X Y Z h]
  simp [value]

lemma value_inner (n X Y : ℕ) : value interior n X Y 1 = inner n X Y := by
  unfold inner
  split
  next h =>
    rw [← value_read]
    exact value_congr _ _ _ _ (fun i j k e => by simp [interior,e,h])
  next h => exact value_zero _ _ _ _ _ (fun i j k e => by simp [interior,e,h])

lemma value_edge (r a n X Y : ℕ) : value (data r a) n X Y 1 = edge r a n X Y := by
  unfold edge
  split
  next h =>
    rw [← value_read, mul_comm _ 1000000,mul_comm _ vol,← value_mul,← value_mul]
    exact value_congr _ _ _ _ (fun i j k e => by simp only [data,e,h,ite_true]; ring)
  next h => exact value_zero _ _ _ _ _ (fun i j k e => by simp [data,e,h])

end
end RegularMajority.Paired.Counts.Encoding

/-! Homogeneous terms of the masks and the exact-count targets. -/
namespace RegularMajority.Paired.Counts.Encoding
open Finset
noncomputable section

lemma bin (p : Cube) (n X Y Z : ℕ) (f : ℕ → ℕ)
    (h : ∀ i j k, i+j+k = n → p i j k = f i * (j+k).choose j) :
    value p n X Y Z = ∑ i ∈ range (n+1), f i * (Y+Z)^(n-i) * X^i := by
  unfold value
  refine sum_congr rfl ?_
  intro i hi
  rw [mem_range] at hi
  congr 1
  rw [add_pow,mul_sum]
  refine sum_congr rfl ?_
  intro j hj
  rw [mem_range] at hj
  rw [h _ _ _ (by omega),show j+(n-i-j) = n-i by omega]
  simp only [Nat.cast_id]
  ring

lemma extend (a m n X T : ℕ) (hm : m ≤ n) :
    (∑ i ∈ range (n+1), a * m.choose i * T^(n-i) * X^i) =
      a * ((X+T)^m * T^(n-m)) := by
  rw [add_pow,sum_mul,mul_sum]
  rw [← sum_subset (s₁ := range (m+1)) (s₂ := range (n+1))
    (range_mono (Nat.succ_le_succ hm))]
  · refine sum_congr rfl ?_
    intro i h
    rw [mem_range] at h
    rw [show n-i = m-i+(n-m) by omega, pow_add]
    simp only [Nat.cast_id]
    ring
  · intro i _ hi
    rw [mem_range] at hi
    simp [Nat.choose_eq_zero_of_lt (show m < i by omega)]

lemma value_ox (n X Y Z d : ℕ) (hn : n ≤ 76) (hd : d ≤ 76) :
    value (ox d) n X Y Z = mask1 d n X Y Z := by
  have he : 76-d+d = 76 := by omega
  unfold mask1
  split
  next h =>
    exact value_zero _ _ _ _ _ (fun i j k e =>
      by simp [ox,one,e,he,Nat.choose_eq_zero_of_lt h])
  next h =>
    rw [bin _ _ _ _ _ (fun i => d.choose (76-n) * (76-d).choose i)]
    · exact extend _ _ _ _ _ (by omega)
    intro i j k e
    simp [ox,one,e,he,hn]

lemma value_bx (n X Y Z d : ℕ) (hn : n ≤ 76) (hd : d ≤ 76) :
    value (bx d) n X Y Z = mask2 d n X Y Z := by
  have he : 76-d+d = 76 := by omega
  unfold mask2
  split
  next h =>
    exact value_zero _ _ _ _ _ (fun i j k e =>
      by simp [bx,both,e,he,Nat.choose_eq_zero_of_lt h])
  next h =>
    let a := d.choose (76-n) * 2^(76-n)
    rw [bin _ _ _ _ _ (fun i => a * (76-d).choose (n-i))]
    · rw [← sum_range_reflect _ (n+1),add_comm X (Y+Z),← extend _ _ _ _ _ (by omega)]
      refine sum_congr rfl ?_
      intro i hi
      rw [mem_range] at hi
      rw [Nat.add_sub_cancel,show n-(n-i) = i by omega,mul_right_comm]
    intro i j k e
    simp only [bx,both,e,he,ite_eq_left hn,show j+k = n-i by omega,a]

lemma value_hit (n X Y Z : ℕ) : value goal n X Y Z = hit n X Y Z := by
  unfold hit
  split
  next h =>
    subst n
    rw [bin _ _ _ _ _ (fun i => if i = 38 then 1 else 0)]
    · rw [sum_eq_single_of_mem 38 (mem_range.mpr (show 38 < 76+1 by decide))]
      · simp [mul_comm]
      · intro i _ hi
        simp [hi]
    intro i j k h
    by_cases hi : i = 38
    · simp [goal,hi,show j+k = 38 by omega]
    simp [goal,hi]
  next h =>
    apply value_zero
    intro i j k h'
    simp [goal,show ¬(i = 38 ∧ j+k = 38) by omega]

lemma value_oy (n X Y Z d : ℕ) (hn : n ≤ 76) (hd : d ≤ 76) :
    value (oy d) n X Y Z = mask1 d n Y X Z :=
  (swapXY (ox d) n X Y Z).trans (value_ox _ _ _ _ _ hn hd)

lemma value_by (n X Y Z d : ℕ) (hn : n ≤ 76) (hd : d ≤ 76) :
    value (by' d) n X Y Z = mask2 d n Y X Z :=
  (swapXY (bx d) n X Y Z).trans (value_bx _ _ _ _ _ hn hd)

lemma value_oz (n X Y Z d : ℕ) (hn : n ≤ 76) (hd : d ≤ 76) :
    value (oz d) n X Y Z = mask1 d n Z X Y :=
  (cycle (ox d) n X Y Z).trans (value_ox _ _ _ _ _ hn hd)

lemma value_turn (n X Y Z : ℕ) :
    value (fun i j k => goal j i k) n X Y Z = hit n Y X Z :=
  (swapXY goal n X Y Z).trans (value_hit _ _ _ _)

end
end RegularMajority.Paired.Counts.Encoding

/-! Transfer the integer checks to the original coefficient arrays. -/
namespace RegularMajority.Paired.Counts.Encoding
open Finset
noncomputable section
set_option maxHeartbeats 3000000

lemma value_pos (n X Y : ℕ) (hn : n ≤ 76) : value pos n X Y 1 = posView n X Y := by
  unfold pos posView
  simp (disch := omega) only [value_add,value_mul,value_ox,value_oy,value_oz,value_bx,value_by]

lemma value_neg (n X Y : ℕ) (hn : n ≤ 76) : value neg n X Y 1 = negView n X Y := by
  unfold neg negView
  simp (disch := omega) only [value_add,value_mul,value_ox,value_oy,value_oz,value_bx,value_by]

lemma value_supply (n X Y : ℕ) (hl : 62 ≤ n) (hu : n ≤ 76) :
    value supply n X Y 1 = available n X Y := by
  unfold supply plus available
  simp (disch := omega) only [value_add,value_mul,value_pos,value_x,value_y,value_z,
    value_inner,value_edge]

lemma value_demand (n X Y : ℕ) (hl : 62 ≤ n) (hu : n ≤ 76) :
    value demand n X Y 1 = required n X Y := by
  unfold demand minus required
  simp (disch := omega) only [value_add,value_mul,value_neg,value_x,value_y,value_z,
    value_inner,value_edge,value_hit,value_turn]

def augment (p : Cube) (w : ℕ) : Cube := fun i j k => p i j k + unpack w i j
lemma value_augment (p : Cube) (w n X Y : ℕ) :
    value (augment p w) n X Y 1 = value p n X Y 1 + read w n X Y := by
  unfold augment
  rw [value_add,value_read]

lemma sufficient {n : ℕ} (hl : 62 ≤ n) (hu : n ≤ 76) (h : test n) :
    slice n * 10^6 ≤ allowance n * two * vol * den := by
  obtain ⟨e,hs,hd,hf⟩ := h
  have a : value (augment supply (shortfall n)) n 1 1 1 < y := by
    rw [value_augment,value_supply _ _ _ hl hu]
    exact hs
  have b : value (augment demand (surplus n)) n 1 1 1 < y := by
    rw [value_augment,value_demand _ _ _ hl hu]
    exact hd
  have eq : value (augment supply (shortfall n)) n x y 1 =
      value (augment demand (surplus n)) n x y 1 := by
    rw [value_augment,value_augment,value_supply _ _ _ hl hu,value_demand _ _ _ hl hu]
    exact e
  have he := unique hu a b eq
  have t (f : ℕ → ℕ) (m : ℕ) : tsum f m = ∑ i ∈ range m, f i := by
    induction m with
    | zero => simp [tsum]
    | succ m ih => rw [tsum,ih,sum_range_succ]
  apply le_trans _ hf
  apply Nat.mul_le_mul_right
  rw [← value_read]
  simp only [value,slice,t,one_pow,mul_one]
  refine sum_le_sum ?_
  intro i hi
  refine sum_le_sum ?_
  intro j hj
  have h' := he i (mem_range.mp hi) j (mem_range.mp hj)
  unfold augment at h'
  unfold lost
  omega

end
end RegularMajority.Paired.Counts.Encoding
