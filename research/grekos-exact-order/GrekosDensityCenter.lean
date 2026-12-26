import GrekosDensityDefs

/-! The middle part of the grid costs roughly md/8 marks per sign.
All the averages below use integer sums, with division cleared. -/

namespace GrekosDensity
open Finset

variable {m : ℕ}

/-- Swap the ith coordinate of a label with a free extra coordinate. -/
private def swapCoord (i : Fin (d m)) :
    Equiv.Perm (Grid m × Fin (m+1)) where
  toFun p := (Function.update p.1 i p.2, p.1 i)
  invFun p := (Function.update p.1 i p.2, p.1 i)
  left_inv p := by simp
  right_inv p := by simp

/-- The sum of the cross term for two different axes is zero. -/
private theorem cross_zero (f : Fin (m+1) → ℤ) (hf : ∑ v, f v = 0)
    (i j : Fin (d m)) (hne : j ≠ i) :
    ∑ w : Grid m, f (w i) * f (w j) = 0 := by
  let h (p : Grid m × Fin (m+1)) := f (p.1 i) * f (p.1 j)
  have he := Equiv.sum_comp (swapCoord i) h
  have hz : (∑ p, h (swapCoord i p)) = 0 := by
    rw [Fintype.sum_prod_type]
    apply sum_eq_zero
    intro w _
    simp only [h, swapCoord, Equiv.coe_fn_mk, Function.update_self, Function.update_of_ne hne]
    rw [← sum_mul, hf, zero_mul]
  rw [he, Fintype.sum_prod_type] at hz
  simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by positivity)

private theorem second_moment (f : Fin (m+1) → ℤ) (hf : ∑ v, f v = 0)
    (C : ℤ) (hc : ∀ v, f v ^ 2 ≤ C) :
    ∑ w : Grid m, (∑ i, f (w i)) ^ 2 ≤ (d m : ℤ) * G m * C := by
  calc
    _ = ∑ i, ∑ j, ∑ w : Grid m, f (w i) * f (w j) := by
      simp only [sq, sum_mul]
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = ∑ i, ∑ w : Grid m, f (w i) ^ 2 := by
      apply sum_congr rfl
      intro i _
      rw [sum_eq_single i]
      · simp only [sq]
      · exact fun j _ h => cross_zero f hf i j h
      · simp
    _ ≤ ∑ _i : Fin (d m), ∑ _w : Grid m, C :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => hc _
    _ = _ := by simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, card_grid, mul_assoc]

-- A centered deviation large enough to use up the extra 2d terms
-- occurs at at most one quarter of all labels.
private theorem quarter_tail (hm : 2 ≤ m) (hd : m^2 ≤ d m)
    (f : Fin (m+1) → ℕ) (hf : ∀ v, f v ≤ m)
    (havg : 8 * ∑ v, f v ≤ (m+3)*(m+1))
    (T : ℕ) (ht : (m+19)*d m ≤ 8*T) :
    4 * (univ.filter fun w : Grid m => T < ∑ i, f (w i)).card ≤ G m := by
  let s : ℤ := ↑(∑ v, f v)
  let l : ℤ := ↑(m+1)
  let g (v : Fin (m+1)) : ℤ := l * f v - s
  let B := univ.filter fun w : Grid m => T < ∑ i, f (w i)
  have hg : ∑ v, g v = 0 := by
    simp only [g, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, l, s, Nat.cast_sum, sub_self]
  have hl : 0 < l := by unfold l; positivity
  have hp : 0 < d m := (show 0 < m^2 by positivity).trans_le hd
  have hu : 8*s ≤ ((m:ℤ)+3) * l := by unfold s l; exact_mod_cast havg
  have hs : 0 ≤ s := by unfold s; positivity
  have hbound (v : Fin (m+1)) : g v ^ 2 ≤ (l * m)^2 := by
    have hv : (f v : ℤ) ≤ m := by exact_mod_cast hf v
    have hb := mul_le_mul_of_nonneg_left hv hl.le
    have hm' : (2:ℤ) ≤ m := by exact_mod_cast hm
    have hn : 0 ≤ l * f v := by positivity
    have ht' := mul_le_mul_of_nonneg_right hm' hl.le
    unfold g
    apply sq_le_sq'
    · nlinarith only [hu, ht', hn, hl]
    · linarith
  have hbad (w : Grid m) (hw : w ∈ B) :
      (2*l*d m)^2 ≤ (∑ i, g (w i)) ^ 2 := by
    have hw' : (T : ℤ) ≤ ∑ i, (f (w i) : ℤ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast (Finset.mem_filter.mp hw).2.le
    have ht' : ((m:ℤ)+19)*d m ≤ 8*T := by exact_mod_cast ht
    simp only [g, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    apply pow_le_pow_left₀ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hw' hl.le, mul_le_mul_of_nonneg_left ht' hl.le,
      mul_le_mul_of_nonneg_left hu (show 0 ≤ (d m : ℤ) by positivity)]
  have hc : (B.card : ℤ) * (2*l*d m)^2 ≤ (d m : ℤ) * G m * (l * m)^2 := by
    calc
      _ = ∑ _w ∈ B, (2*l*d m)^2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ B, (∑ i, g (w i)) ^ 2 := sum_le_sum hbad
      _ ≤ ∑ w : Grid m, (∑ i, g (w i)) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := second_moment g hg _ hbound
  have ht' : (4:ℤ) * B.card ≤ G m := by
    apply le_of_mul_le_mul_left _ (show 0 < (d m : ℤ)^2 * l^2 by positivity)
    have hd' : (m:ℤ)^2 ≤ d m := by exact_mod_cast hd
    linarith only [hc, mul_le_mul_of_nonneg_left hd'
      (show 0 ≤ (d m : ℤ)*G m*l^2 by positivity)]
  exact_mod_cast ht'

private theorem above_mean (m : ℕ) :
    8 * ∑ v : Fin (m+1), (v.val - m/2) ≤ (m+3)*(m+1) := by
  have sum_eq (k : ℕ) : 2 * ∑ j ∈ range (k+1), (j - m/2) =
      (k-m/2) * ((k-m/2)+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, Nat.mul_add, ih]
      by_cases h : k < m/2
      · rw [show k-m/2 = 0 by omega, show k.succ-m/2 = 0 by omega]
      · rw [show k.succ-m/2 = k-m/2+1 by omega]
        ring
  rw [Fin.sum_univ_eq_sum_range (fun j => j-m/2) (m+1)]
  calc
    _ = 4 * (2 * ∑ j ∈ range (m+1), (j-m/2)) := by ring
    _ = (2*((m-m/2)+1)) * (2*(m-m/2)) := by rw [sum_eq]; ring
    _ ≤ _ := Nat.mul_le_mul (by omega) (by omega)

/-- At least half the grid fits within T terms on each side of the middle. -/
theorem middle_labels (hm : 2 ≤ m) (hd : m^2 ≤ d m)
    (T : ℕ) (ht : (m+19)*d m ≤ 8*T) :
    ∃ W : Finset (Grid m), G m ≤ 2 * W.card ∧
      ∀ w ∈ W, (∑ i, ((w i).val - m/2)) ≤ T ∧ (∑ i, (m/2 - (w i).val)) ≤ T := by
  let hi (v : Fin (m+1)) := v.val - m/2
  let lo (v : Fin (m+1)) := m/2 - v.val
  have hhi : 8 * ∑ v, hi v ≤ (m+3)*(m+1) := above_mean m
  have hlo : 8 * ∑ v, lo v ≤ (m+3)*(m+1) := by
    apply le_trans _ hhi
    rw [← Equiv.sum_comp Fin.revPerm hi]
    apply Nat.mul_le_mul_left
    apply sum_le_sum
    intro v _
    change m / 2 - v.val ≤ v.rev.val - m / 2
    rw [Fin.val_rev]
    omega
  let bad (f : Fin (m+1) → ℕ) := univ.filter fun w : Grid m => T < ∑ i, f (w i)
  have h₁ : 4*(bad hi).card ≤ G m := quarter_tail hm hd hi (by unfold hi; intro; omega) hhi T ht
  have h₂ : 4*(bad lo).card ≤ G m := quarter_tail hm hd lo (by unfold lo; intro; omega) hlo T ht
  refine ⟨(bad hi ∪ bad lo)ᶜ, ?_, ?_⟩
  · rw [card_compl, card_grid]
    have hu := card_union_le (bad hi) (bad lo)
    omega
  · intro w hw
    simpa only [mem_compl, bad, mem_union, mem_filter, mem_univ, true_and, not_or,
      not_lt, hi, lo] using hw

/-- Fold the grid into W, with multiplicity at most two even when restricted
to an arbitrary surviving set of labels. -/
theorem fold_grid {W : Finset (Grid m)} (hW : G m ≤ 2 * W.card) :
    ∃ π : Grid m → Grid m, (∀ w, π w ∈ W) ∧
      ∀ M : Finset (Grid m), M.card ≤ 2 * (M.image π).card := by
  classical
  have h : Fintype.card (Grid m) ≤ Fintype.card (Bool × W) := by
    rw [card_grid, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe]
    exact hW
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le h
  let π (w : Grid m) := (ι w).2.val
  refine ⟨π, fun w => (ι w).2.property, fun M => ?_⟩
  have he : M.card ≤ ((univ : Finset Bool) ×ˢ M.image π).card := by
    apply card_le_card_of_injOn (fun w => ((ι w).1, π w))
    · exact fun w hw => mem_product.mpr ⟨mem_univ _, mem_image_of_mem _ hw⟩
    · intro x _ y _ hxy
      apply ι.injective
      have eq₁ := congrArg Prod.fst hxy
      have eq₂ := congrArg Prod.snd hxy
      exact Prod.ext eq₁ (Subtype.ext eq₂)
  rwa [card_product, card_univ, Fintype.card_bool] at he

open GrekosGroupOrders (Wseq Wseq_sub_mul gval gF)
variable {H : Type*} [AddCommGroup H] [DecidableEq H]

/-- Subtract the indicated multiplicities and then pad with e to length T. -/
private theorem padded (a : Fin (d m) → H) (e : H) (F : Finset H)
    (ha : ∀ i, a i ∈ F) (he : e ∈ F) (T : ℕ) (r : Fin (d m) → ℕ)
    (hr : ∑ i, r i ≤ T) :
    -(∑ i, r i • (a i - e)) - T • e ∈ Wseq F T := by
  have build (s : Finset (Fin (d m))) :
      -(∑ i ∈ s, r i • (a i - e)) - (∑ i ∈ s, r i) • e ∈ Wseq F (∑ i ∈ s, r i) := by
    induction s using Finset.induction_on with
    | empty => simp [Wseq]
    | insert i s hi ih =>
      have h := Wseq_sub_mul F ih (ha i) (r i)
      rw [sum_insert hi, sum_insert hi, Nat.add_comm (r i), add_nsmul, nsmul_sub]
      convert h using 1
      abel
  have h := Wseq_sub_mul F (build univ) he (T - ∑ i, r i)
  rw [Nat.add_sub_of_le hr, sub_nsmul _ hr] at h
  convert h using 1
  abel

/-- The centered difference of two negative sums is the usual grid offset
up to the common offset of the middle label. -/
theorem centered_shift (a : Fin (d m) → H) (e : H) (F : Finset H)
    (ha : ∀ i, a i ∈ F) (he : e ∈ F) (T : ℕ)
    (w : Grid m) (hp : (∑ i, ((w i).val - m/2)) ≤ T)
    (hn : (∑ i, (m/2 - (w i).val)) ≤ T) :
    ∃ x ∈ Wseq F T, ∃ y ∈ Wseq F T, x - y =
      gval m a e w + ∑ i, gF m a e i (m/2) := by
  refine ⟨_, padded a e F ha he T (fun i => (w i).val - m/2) hp,
    _, padded a e F ha he T (fun i => m/2 - (w i).val) hn, ?_⟩
  have single (i : Fin (d m)) :
      ((w i).val - m/2) • (a i - e) - (m/2 - (w i).val) • (a i - e) =
        gF m a e i (w i) - gF m a e i (m/2) := by
    unfold gF
    rw [sub_nsmul e (show (w i).val ≤ m by omega), sub_nsmul e (show m/2 ≤ m by omega)]
    rcases le_total (w i).val (m/2) with h | h
    · rw [Nat.sub_eq_zero_of_le h, zero_smul, sub_nsmul _ h, nsmul_sub, nsmul_sub]
      abel
    · rw [Nat.sub_eq_zero_of_le h, zero_smul, sub_nsmul _ h, nsmul_sub, nsmul_sub]
      abel
  have hs := sum_congr (s₁ := univ) rfl (fun i _ => single i)
  rw [sum_sub_distrib, sum_sub_distrib] at hs
  unfold gval
  rw [sub_sub_sub_cancel_right, ← neg_sub', hs]
  abel

end GrekosDensity
