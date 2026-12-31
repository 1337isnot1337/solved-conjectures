import StarFirstAnyEndpoint
import StarPacking

/-!
# Covering by words for the last suffix

On a last block with product Q use q full labels, each with Q private
symbols. The integers u and v express the rounding loss as v / u.
-/

namespace Stars.FirstAny
open Finset

variable {r n b c q u v : ℕ} {d : ℕ → ℕ}

theorem packed_suffix (size : r = b+c) (lo : 1 ≤ b) (br : b < r) (split : 1 < d b)
    (hq : 0 < q) (fit : q * blockProduct d b r ≤ n)
    (rounding : u*n ≤ v*(q*blockProduct d b r)) :
    u^b * (n^b * blockProduct d b r ^ c) ≤
      v^b * r.choose c * relationMaximum r n d := by
  let Q := blockProduct d b r
  obtain ⟨C,code,card⟩ := Extras.packing_code r c q (by omega) hq
  rw [show r-c = b by omega] at code card
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin q × Fin Q) (β := Fin n) (by simpa [Q] using fit)
  have lower : C.card * Q^r ≤ relationMaximum r n d :=
    (relationMaximum_isGreatest r n d ⟨b, mem_Ico.mpr ⟨lo,br⟩, split⟩).2
      (lower_from_code d b lo br split C code e)
  calc
    _ = (u*n)^b * Q^c := by rw [mul_pow,mul_assoc]
    _ ≤ (v*(q*Q))^b * Q^c := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left rounding b)
    _ = v^b * (q^b * Q^r) := by
      rw [mul_pow,mul_pow, mul_assoc, mul_assoc, ← pow_add, ← size]
    _ ≤ v^b * (r.choose c * C.card * Q^r) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ card)
    _ = v^b * r.choose c * (C.card * Q^r) := by simp only [mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ lower

/-- When b is the last split the unmarked suffix uses Q = d b. -/
theorem scaled_lower (size : r = b+c)
    (pos : ∀ k ∈ Ico 1 r, 0 < d k) (ab : 1 < b)
    (active : ∀ k, k ∈ [1,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (fit : d 1 * d b ≤ n) (uv : u ≤ v) (hq : 0 < q)
    (room : q*d b ≤ n) (rounding : u*n ≤ v*(q*d b)) :
    u^b * formula r n b c (d 1) (d b) ≤ v^b * r.choose c * relationMaximum r n d := by
  obtain ⟨lo,hi,split⟩ := (active b).mp (by simp)
  by_cases two : 2 ≤ c
  case neg =>
    have one : c = 1 := by omega
    subst c
    refine (Nat.mul_le_mul_left (u^b) (endpoint_lower size pos ab active fit)).trans ?_
    rw [← mul_assoc,Nat.choose_one_right]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left uv b) (by omega))
  have eq := (FourTail.two_products pos ab active).2
  have suffix := packed_suffix size lo hi split hq (by rwa [eq] : q * blockProduct d b r ≤ n)
    (by rwa [eq] : u*n ≤ v*(q*blockProduct d b r))
  rw [eq] at suffix
  have scale : u^b ≤ v^b * r.choose c :=
    (Nat.pow_le_pow_left uv b).trans (Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega)))
  have pref : u^b * prefixValue r n b (d 1) (d b) ≤ v^b * r.choose c * relationMaximum r n d := by
    exact Nat.mul_le_mul scale (prefix_lower size two pos ab active fit)
  have dist (x y : ℕ) : u^b * max x y = max (u^b*x) (u^b*y) := by
    rcases le_total x y with h|h
    · rw [max_eq_right h, max_eq_right (Nat.mul_le_mul_left _ h)]
    rw [max_eq_left h, max_eq_left (Nat.mul_le_mul_left _ h)]
  unfold formula
  rw [dist,dist,dist]
  exact max_le (max_le pref
    (Nat.mul_le_mul scale (pair_lower pos ab active fit)))
    (max_le suffix (Nat.mul_le_mul scale (paired_lower size pos ab active fit)))

/-- At least two full labels fit because d 1 ≥ 2. Rounding down
the label count therefore costs a factor of at most (3/2)^b. -/
theorem uniform_lower (size : r = b+c) (pos : ∀ k ∈ Ico 1 r, 0 < d k) (ab : 1 < b)
    (active : ∀ k, k ∈ [1,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (fit : d 1 * d b ≤ n) :
    2^b * formula r n b c (d 1) (d b) ≤ 3^b * r.choose c * relationMaximum r n d := by
  have hp := ((active b).mp (by simp)).2.2
  have db : 0 < d b := by omega
  let q := n / d b
  have two : 2 ≤ q :=
    (Nat.le_div_iff_mul_le db).mpr
      ((Nat.mul_le_mul_right _ (show 2 ≤ d 1 from ((active 1).mp (by simp)).2.2)).trans fit)
  have twice := Nat.mul_le_mul_right (d b) two
  have rem : n < (q+1)*d b := (Nat.div_lt_iff_lt_mul db).mp (Nat.lt_succ_self q)
  rw [add_mul, one_mul] at rem
  exact scaled_lower size pos ab active fit (by decide) (by omega : 0 < q)
    (Nat.div_mul_le_self n (d b)) (by omega)

/-- The rounding factor disappears if the last degree divides n. -/
theorem divisible_lower (size : r = b+c)
    (pos : ∀ k ∈ Ico 1 r, 0 < d k) (ab : 1 < b)
    (active : ∀ k, k ∈ [1,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (fit : d 1 * d b ≤ n) (dvd : d b ∣ n) :
    formula r n b c (d 1) (d b) ≤ r.choose c * relationMaximum r n d := by
  obtain ⟨k,h⟩ := dvd
  rw [mul_comm] at h
  have hp := ((active b).mp (by simp)).2.2
  have hq := ((active 1).mp (by simp)).2.2
  have pn : 0 < n := lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) fit
  have hk : 0 < k := by
    by_contra! zero
    rw [show k = 0 by omega,zero_mul] at h
    omega
  simpa only [one_pow, one_mul] using
    scaled_lower size pos ab active fit (le_refl 1) hk h.ge
      (show 1*n ≤ 1*(k*d b) by rw [h])

end Stars.FirstAny
