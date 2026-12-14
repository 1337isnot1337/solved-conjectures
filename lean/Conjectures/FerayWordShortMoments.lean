import Conjectures.FerayWordProfileMoments

/-! Uniform short-cycle moment bounds for the two quadratic characters in
Féray's word. The histogram counts letters rather than cycles. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}

def shortLetters (w : ℕ → ℕ) : ℝ :=
  ∑ i : Fin 4, (w (i.val+1) : ℝ)

theorem shortLetters_nonneg (w : ℕ → ℕ) : 0 ≤ shortLetters w :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

private theorem shortLetters_add (k : Fin 4) (w : ℕ → ℕ) :
    shortLetters (oneCycle (k.val+1) + w) = (k.val+1 : ℕ) + shortLetters w := by
  simp only [shortLetters, Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single k]
  · simp [oneCycle]
  · intro j _ h
    simp [oneCycle, show k.val ≠ j.val from fun e => h (Fin.ext e.symm)]
  · simp

private theorem cycleLength_le (π : S n) (i : Fin n) : cycleLength π i ≤ n :=
  (Finset.card_filter_le _ _).trans (by simp)

private theorem profileMean_mono {f g : (ℕ → ℕ) → ℝ} (n : ℕ) (h : ∀ w, f w ≤ g w) :
    profileMean n f ≤ profileMean n g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => h _) (Nat.cast_nonneg _)

private theorem shortLetters_step (p : ℕ) (k : Fin 4) (a : ℝ) (ha : 0 ≤ a)
    (ih : ∀ (m : ℕ) (b : ℝ), 0 ≤ b → profileMean m (fun w => (b + shortLetters w)^p) ≤
      (b + 4 * p)^p) (n : ℕ) :
    profileMean n (fun w => (w (k.val+1) : ℝ) * (a + shortLetters w)^p) ≤
      (a + 4 + 4 * p)^p := by
  by_cases hk : k.val+1 ≤ n
  · cases n with
    | zero => omega
    | succ n =>
      let j : Fin (n+1) := ⟨k.val, by omega⟩
      rw [profileMean_weighted n j (fun w => (a + shortLetters w)^p)]
      apply le_trans _ (ih (n-k.val) (a+4) (by positivity))
      apply profileMean_mono
      intro w
      change (a + shortLetters (oneCycle (k.val+1) + w)) ^ p ≤ _
      rw [shortLetters_add, ← add_assoc]
      have he : ((k.val+1 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast k.isLt
      have := shortLetters_nonneg w
      gcongr
  · have h (π : S n) : cycleProfile π (k.val+1) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      simp [show cycleLength π i ≠ k.val + 1 from fun e => hk (e ▸ cycleLength_le π i)]
    simp only [profileMean, h, Nat.cast_zero, zero_mul, Finset.sum_const_zero, zero_div]
    positivity

/-- A uniform bound for every fixed moment. Weighting by one of the four
bins deletes its marked cycle and shifts the scalar offset by at most four. -/
theorem shortLetters_moment (p n : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    profileMean n (fun w => (a + shortLetters w)^p) ≤ (a + 4 * p)^p := by
  induction p generalizing n a with
  | zero => simp [profileMean_const]
  | succ p ih =>
    let H := fun w => (a + shortLetters w)^p
    have hH : profileMean n H ≤ (a + 4 + 4 * p)^p := by
      apply (ih n a ha).trans
      gcongr
      linarith
    have he : profileMean n (fun w => (a + shortLetters w)^(p+1)) =
        a * profileMean n H +
        ∑ k : Fin 4, profileMean n (fun w => (w (k.val+1) : ℝ) * H w) := by
      simp only [pow_succ', add_mul, profileMean, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← mul_div_assoc, ← Finset.sum_div]
      simp only [shortLetters, Finset.sum_mul, H]
      rw [Finset.sum_comm, add_div]
    rw [he]
    calc
      _ ≤ a * (a+4+4*p)^p + ∑ _ : Fin 4, (a+4+4*p)^p :=
        add_le_add (mul_le_mul_of_nonneg_left hH ha)
          (Finset.sum_le_sum fun k _ => shortLetters_step p k a ha ih n)
      _ = (a+4) * (a+4+4*p)^p := by simp; ring
      _ ≤ (a+4+4*p) * (a+4+4*p)^p := by
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
      _ = _ := by rw [← pow_succ']; push_cast; congr 1; ring

private theorem cycleLength_pos (π : S n) (i : Fin n) : 0 < cycleLength π i :=
  Finset.card_pos.mpr ⟨i, by simp [SameCycle.refl]⟩

private theorem cycleLength_le_pow {d : ℕ} (hd : 0 < d) (π : S n) (i : Fin n)
    (hi : (π^d) i = i) : cycleLength π i ≤ d := by
  let s := (Finset.range d).image (fun k => (π^k) i)
  have h : Finset.univ.filter (π.SameCycle i) ⊆ s := by
    intro x hx
    obtain ⟨k, rfl⟩ := (Finset.mem_filter.mp hx).2.exists_nat_pow_eq
    refine Finset.mem_image.mpr ⟨k % d, Finset.mem_range.mpr (Nat.mod_lt _ hd), ?_⟩
    have he (m : ℕ) : ((π ^ d) ^ m) i = i := by
      induction m with
      | zero => simp
      | succ m hm => rw [pow_succ', Perm.mul_apply, hm, hi]
    conv_rhs => rw [← Nat.mod_add_div k d, pow_add, pow_mul, Perm.mul_apply, he]
  exact (Finset.card_le_card h).trans
    (Finset.card_image_le.trans (Finset.card_range d).le)

theorem fixed_power_le_short {d : ℕ} (hd : 0 < d) (hd' : d ≤ 4) (π : S n) :
    (cycleProfile (π^d) 1 : ℝ) ≤ shortLetters (cycleProfile π) := by
  simp only [cycleProfile, shortLetters, Nat.cast_sum, cycleLength_one_iff]
  rw [Finset.sum_comm (f := fun (k : Fin 4) i =>
    ((if cycleLength π i = k.val+1 then 1 else 0 : ℕ) : ℝ))]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases he : (π^d) i = i
  · have h₁ := cycleLength_le_pow hd π i he
    have h₂ := cycleLength_pos π i
    let k : Fin 4 := ⟨cycleLength π i - 1, by omega⟩
    have hk : cycleLength π i = k.val+1 := by dsimp [k]; omega
    refine le_trans ?_ (Finset.single_le_sum (f := fun j : Fin 4 =>
      ((if cycleLength π i = j.val+1 then 1 else 0 : ℕ) : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ k))
    simp [he, hk]
  · simp only [he, ↓reduceIte, Nat.cast_zero]
    exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

end
end FerayConjugatePowerWord.Mixture
