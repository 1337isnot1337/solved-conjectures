import Conjectures.TutteGrowth.Seq.Rank

/-!
# Inequalities for Tutte sums

Everything here is proved by induction along the recursion: positivity, monotonicity, growth in `y`,
a Cauchy–Schwarz inequality in `y`, and the comparison of `y` with `0`.
-/

namespace TutteGrowth

open Finset

variable {α : Type*} [DecidableEq α] {r : Finset α → ℕ} {A B E : Finset α} {e : α}
  {x x' y y' z Y : ℝ} {m n p : ℕ} {f : ℝ → ℝ → ℝ}

theorem geo_nonneg (hy : 0 ≤ y) (p : ℕ) : 0 ≤ geo p y := Finset.sum_nonneg fun i _ => pow_nonneg hy i

theorem one_le_geo (hy : 0 ≤ y) (hp : 1 ≤ p) : 1 ≤ geo p y := by
  have := Finset.single_le_sum (f := fun i => y ^ i) (fun i _ => pow_nonneg hy i)
    (Finset.mem_range.2 hp)
  simpa [geo] using this

theorem geo_mono (hy : 0 ≤ y) (h : y ≤ y') (p : ℕ) : geo p y ≤ geo p y' :=
  Finset.sum_le_sum fun i _ => pow_le_pow_left₀ hy h i

theorem geo_scale (hy : 0 ≤ y) (hY : 1 ≤ Y) (hp : 1 ≤ p) :
    geo p (Y * y) - 1 ≤ Y ^ p * (geo p y - 1) := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hp
  simp only [geo, Finset.sum_range_succ', pow_zero, add_sub_cancel_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hY (by have := Finset.mem_range.1 hi; omega))
    (pow_nonneg hy _)

theorem geo_zero (hp : 1 ≤ p) : geo p 0 = 1 := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hp
  simp [geo, Finset.sum_range_succ']

theorem geo_le (hy : 0 ≤ y) (h1 : y < 1) (p : ℕ) : geo p y ≤ 1 / (1 - y) := by
  have h : 0 < 1 - y := by linarith
  rw [le_div_iff₀ h, geo, geom_sum_mul_neg]
  linarith [pow_nonneg hy p]

/-- Cauchy–Schwarz for a sum of two terms. -/
theorem add_sq_le {F G a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (h₁ : F ^ 2 ≤ a * b) (h₂ : G ^ 2 ≤ c * d) :
    (F + G) ^ 2 ≤ (a + c) * (b + d) := by
  have h₃ : 2 * (F * G) ≤ a * d + c * b := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have h₄ : F ^ 2 * G ^ 2 ≤ a * b * (c * d) := mul_le_mul h₁ h₂ (by positivity) (by positivity)
    nlinarith [sq_nonneg (a * d - c * b)]
  nlinarith

theorem geo_sq (y z : ℝ) (p : ℕ) :
    geo p (y * z) ^ 2 ≤ geo p (y ^ 2) * geo p (z ^ 2) := by
  induction p with
  | zero => simp [geo]
  | succ p ih =>
    have h : ∀ y, geo (p + 1) y = geo p y + y ^ p := fun y => Finset.sum_range_succ _ _
    rw [h, h, h]
    refine add_sq_le (geo_nonneg (by positivity) _)
      (geo_nonneg (by positivity) _) (by positivity) (by positivity) ih ?_
    rw [← mul_pow, ← pow_mul, mul_comm p 2, pow_mul, mul_pow]

namespace TP

theorem nonneg (h : TP m n f) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ f x y := by
  induction h with
  | one => exact zero_le_one
  | add _ _ _ ih₁ ih₂ => exact add_nonneg ih₁ (mul_nonneg (geo_nonneg hy _) ih₂)
  | mul hp _ ih => exact mul_nonneg (by linarith [one_le_geo hy hp]) ih

theorem pos (h : TP m n f) (hx : 0 < x) (hy : 0 ≤ y) : 0 < f x y := by
  induction h with
  | one => exact zero_lt_one
  | add hp _ _ ih₁ ih₂ => exact add_pos_of_pos_of_nonneg ih₁ (mul_nonneg (geo_nonneg hy _) ih₂.le)
  | mul hp _ ih => exact mul_pos (by linarith [one_le_geo hy hp]) ih

theorem mono (h : TP m n f) (hx : 0 ≤ x) (hx' : x ≤ x') (hy : 0 ≤ y) (hy' : y ≤ y') :
    f x y ≤ f x' y' := by
  induction h with
  | one => exact le_rfl
  | add hp _ h₂ ih₁ ih₂ =>
    exact add_le_add ih₁ (mul_le_mul (geo_mono hy hy' _) ih₂ (h₂.nonneg hx hy)
      (geo_nonneg (hy.trans hy') _))
  | mul hp h₁ ih =>
    exact mul_le_mul (by linarith [geo_mono hy hy' ‹ℕ›]) ih (h₁.nonneg hx hy)
      (by linarith [one_le_geo (hy.trans hy') hp])

/-- Growth in `y`. -/
theorem scale (h : TP m n f) (hx : 0 ≤ x) (hy : 0 ≤ y) (hY : 1 ≤ Y) :
    f x (Y * y) ≤ Y ^ m * f x y := by
  have hY0 : 0 ≤ Y := zero_le_one.trans hY
  have key : ∀ {p : ℕ}, 1 ≤ p → ∀ a, 0 ≤ a →
      a + geo p (Y * y) ≤ Y ^ p * (a + geo p y) := fun {p} hp a ha => by
    have h₁ := geo_scale hy hY hp
    have h₂ : 1 ≤ Y ^ p := one_le_pow₀ hY
    nlinarith
  induction h with
  | one => simp
  | @add m n p f g hp h₁ h₂ ih₁ ih₂ =>
    have k₁ := key hp 0 le_rfl
    rw [zero_add, zero_add] at k₁
    have k₂ : 1 ≤ Y ^ p := one_le_pow₀ hY
    have k₃ : geo p (Y * y) * g x (Y * y) ≤ Y ^ p * geo p y * (Y ^ m * g x y) :=
      mul_le_mul k₁ ih₂ (h₂.nonneg hx (mul_nonneg hY0 hy))
        (mul_nonneg (by positivity) (geo_nonneg hy _))
    have k₄ : f x (Y * y) ≤ Y ^ p * (Y ^ m * f x y) :=
      ih₁.trans (le_mul_of_one_le_left (mul_nonneg (by positivity) (h₁.nonneg hx hy)) k₂)
    calc _ ≤ _ := add_le_add k₄ k₃
      _ = _ := by rw [pow_add]; ring
  | @mul m n p g hp h₁ ih =>
    have k₁ : x - 1 + geo p (Y * y) ≤ Y ^ p * (x - 1 + geo p y) := by
      have h₁ := geo_scale hy hY hp
      have h₂ : 1 ≤ Y ^ p := one_le_pow₀ hY
      nlinarith
    calc _ ≤ Y ^ p * (x - 1 + geo p y) * (Y ^ m * g x y) :=
          mul_le_mul k₁ ih (h₁.nonneg hx (mul_nonneg hY0 hy))
            (mul_nonneg (by positivity) (by linarith [one_le_geo hy hp]))
      _ = _ := by rw [pow_add]; ring

/-- **Cauchy–Schwarz in `y`.** -/
theorem sq_le (h : TP m n f) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    f x (y * z) ^ 2 ≤ f x (y ^ 2) * f x (z ^ 2) := by
  have hyz := mul_nonneg hy hz
  have hy2 := sq_nonneg y
  have hz2 := sq_nonneg z
  induction h with
  | one => norm_num
  | @add m n p f g hp h₁ h₂ ih₁ ih₂ =>
    refine add_sq_le
      (h₁.nonneg hx hy2) (h₁.nonneg hx hz2) (mul_nonneg (geo_nonneg hy2 _) (h₂.nonneg hx hy2))
      (mul_nonneg (geo_nonneg hz2 _) (h₂.nonneg hx hz2)) ih₁ ?_
    calc _ = geo p (y * z) ^ 2 * g x (y * z) ^ 2 := mul_pow _ _ _
      _ ≤ (geo p (y ^ 2) * geo p (z ^ 2)) * (g x (y ^ 2) * g x (z ^ 2)) :=
        mul_le_mul (geo_sq y z p) ih₂ (sq_nonneg _)
          (mul_nonneg (geo_nonneg hy2 _) (geo_nonneg hz2 _))
      _ = _ := by ring
  | @mul m n p g hp h₁ ih =>
    have k : (x - 1 + geo p (y * z)) ^ 2 ≤ (x - 1 + geo p (y ^ 2)) * (x - 1 + geo p (z ^ 2)) := by
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
      have h : ∀ y, x - 1 + geo (q + 1) y = x + y * geo q y := fun y => by
        simp only [geo, Finset.sum_range_succ', pow_zero, Finset.mul_sum, pow_succ]
        simp only [mul_comm]
        ring
      rw [h, h, h]
      refine add_sq_le hx hx
        (mul_nonneg hy2 (geo_nonneg hy2 _)) (mul_nonneg hz2 (geo_nonneg hz2 _)) (sq x).le ?_
      calc _ = (y * z) ^ 2 * geo q (y * z) ^ 2 := mul_pow _ _ _
        _ ≤ (y * z) ^ 2 * (geo q (y ^ 2) * geo q (z ^ 2)) :=
          mul_le_mul_of_nonneg_left (geo_sq y z q) (sq_nonneg _)
        _ = _ := by ring
    calc _ = (x - 1 + geo p (y * z)) ^ 2 * g x (y * z) ^ 2 := mul_pow _ _ _
      _ ≤ ((x - 1 + geo p (y ^ 2)) * (x - 1 + geo p (z ^ 2))) * (g x (y ^ 2) * g x (z ^ 2)) :=
        mul_le_mul k ih (sq_nonneg _) (mul_nonneg (by linarith [one_le_geo hy2 hp])
          (by linarith [one_le_geo hz2 hp]))
      _ = _ := by ring

/-- **Comparison with `y = 0`.** -/
theorem le_zero (h : TP m n f) (hx : 0 < x) (hy : 0 ≤ y) (h1 : y < 1) :
    f x y ≤ ((x + y) / (x * (1 - y))) ^ n * f x 0 := by
  have h1y : 0 < 1 - y := by linarith
  set K := (x + y) / (x * (1 - y)) with hK
  have hK₁ : 1 / (1 - y) ≤ K := by
    rw [hK, div_le_div_iff₀ h1y (by positivity)]
    nlinarith [mul_nonneg hy h1y.le]
  have hK₂ : x - 1 + 1 / (1 - y) ≤ K * x := by
    have : K * x = (x + y) / (1 - y) := by rw [hK]; field_simp
    rw [this, ← sub_nonneg]
    have : (x + y) / (1 - y) - (x - 1 + 1 / (1 - y)) = x * y / (1 - y) := by field_simp; ring
    rw [this]
    positivity
  have hK₀ : 0 ≤ K := by positivity
  have hK1 : 1 ≤ K := le_trans (by rw [le_div_iff₀ h1y]; linarith) hK₁
  induction h with
  | one => simp
  | @add m n p f g hp h₁ h₂ ih₁ ih₂ =>
    dsimp only
    rw [geo_zero hp, one_mul, mul_add]
    refine add_le_add ih₁ ?_
    calc _ ≤ K * (K ^ n * g x 0) := mul_le_mul ((geo_le hy h1 p).trans hK₁) ih₂
          (h₂.nonneg hx.le hy) hK₀
      _ = _ := by rw [pow_succ]; ring
  | @mul m n p g hp h₁ ih =>
    dsimp only
    rw [geo_zero hp, sub_add_cancel]
    calc _ ≤ (K * x) * (K ^ n * g x 0) := mul_le_mul
          (le_trans (by linarith [geo_le hy h1 p]) hK₂) ih (h₁.nonneg hx.le hy) (by positivity)
      _ = _ := by rw [pow_succ]; ring

end TP

/-! ### Duality -/

/-- The dual rank function on `E`. -/
def dual (r : Finset α → ℕ) (E A : Finset α) : ℕ := (A ∩ E).card + r (E \ A) - r E

theorem IsRk.le_union (h : IsRk r) (A B : Finset α) : r (A ∪ B) ≤ B.card + r A := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert e B he ih =>
    rw [Finset.union_insert, Finset.card_insert_of_notMem he]
    have := h.le_succ e (A ∪ B)
    omega

theorem IsRk.dual_le (h : IsRk r) (A : Finset α) : r E ≤ (A ∩ E).card + r (E \ A) := by
  have h₁ := h.le_union (E \ A) (A ∩ E)
  have : E \ A ∪ A ∩ E = E := by ext x; simp; tauto
  rwa [this] at h₁

theorem IsRk.isRk_dual (h : IsRk r) : IsRk (dual r E) where
  empty := by simp [dual]
  mono A B hAB := by
    have h₁ := h.le_union (E \ B) ((B ∩ E) \ (A ∩ E))
    have h₂ : E \ B ∪ (B ∩ E) \ (A ∩ E) = E \ A := by
      ext x
      have := @hAB x
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      tauto
    have h₃ := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_inter_right hAB (u := E))
    rw [h₂] at h₁
    simp only [dual]
    omega
  le_succ e A := by
    have h₁ : (insert e A ∩ E).card ≤ (A ∩ E).card + 1 := by
      refine (Finset.card_le_card ?_).trans (Finset.card_insert_le e (A ∩ E))
      intro x; simp only [Finset.mem_inter, Finset.mem_insert]; tauto
    have h₂ := h.mono (E \ insert e A) (E \ A) (Finset.sdiff_subset_sdiff subset_rfl
      (Finset.subset_insert _ _))
    simp only [dual]
    omega
  submod e A B hAB := by
    have d₁ := h.dual_le (E := E) A
    have d₂ := h.dual_le (E := E) B
    have d₃ := h.dual_le (E := E) (insert e A)
    have d₄ := h.dual_le (E := E) (insert e B)
    by_cases heE : e ∈ E
    · by_cases heB : e ∈ B
      · have : insert e B = B := Finset.insert_eq_of_mem heB
        rw [this]
        have h₁ : dual r E A ≤ dual r E (insert e A) := by
          by_cases heA : e ∈ A
          · rw [Finset.insert_eq_of_mem heA]
          · have k₁ : insert e A ∩ E = insert e (A ∩ E) := Finset.insert_inter_of_mem heE
            have k₂ : insert e (E \ insert e A) = E \ A := by
              ext x; simp only [Finset.mem_insert, Finset.mem_sdiff]
              by_cases hx : x = e
              · subst hx; tauto
              · tauto
            have k₃ := h.le_succ e (E \ insert e A)
            rw [k₂] at k₃
            simp only [dual]
            rw [k₁, Finset.card_insert_of_notMem (by simp [heA])]
            omega
        omega
      · have heA : e ∉ A := fun h => heB (hAB h)
        have k₁ : insert e A ∩ E = insert e (A ∩ E) := Finset.insert_inter_of_mem heE
        have k₂ : insert e B ∩ E = insert e (B ∩ E) := Finset.insert_inter_of_mem heE
        have k₃ : ∀ A : Finset α, e ∉ A → insert e (E \ insert e A) = E \ A := fun A hA => by
          ext x; simp only [Finset.mem_insert, Finset.mem_sdiff]
          by_cases hx : x = e
          · subst hx; tauto
          · tauto
        have k₄ := h.submod e (E \ insert e B) (E \ insert e A)
          (Finset.sdiff_subset_sdiff subset_rfl (Finset.insert_subset_insert e hAB))
        rw [k₃ A heA, k₃ B heB] at k₄
        have k₅ : (insert e (A ∩ E)).card = (A ∩ E).card + 1 :=
          Finset.card_insert_of_notMem (by simp [heA])
        have k₆ : (insert e (B ∩ E)).card = (B ∩ E).card + 1 :=
          Finset.card_insert_of_notMem (by simp [heB])
        simp only [dual] at *
        rw [k₁] at d₃ ⊢
        rw [k₂] at d₄ ⊢
        omega
    · have k : ∀ A : Finset α, dual r E (insert e A) = dual r E A := fun A => by
        have k₁ : insert e A ∩ E = A ∩ E := Finset.insert_inter_of_notMem heE
        have k₂ : E \ insert e A = E \ A := by
          ext x; simp only [Finset.mem_insert, Finset.mem_sdiff]
          by_cases hx : x = e
          · subst hx; tauto
          · tauto
        rw [dual, dual, k₁, k₂]
      rw [k, k]
      omega

theorem IsRk.tutteSum_dual (h : IsRk r) : tutteSum (dual r E) E x y = tutteSum r E y x := by
  rw [tutteSum, tutteSum]
  refine Finset.sum_bij' (fun A _ => E \ A) (fun A _ => E \ A)
    (fun A _ => Finset.mem_powerset.2 Finset.sdiff_subset)
    (fun A _ => Finset.mem_powerset.2 Finset.sdiff_subset)
    (fun A hA => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hA))
    (fun A hA => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hA)) fun A hA => ?_
  have hA := Finset.mem_powerset.1 hA
  have h₁ := h.dual_le (E := E) A
  have h₂ := Finset.card_sdiff_add_card_eq_card hA
  have h₃ := h.le_card (E \ A)
  have h₄ := h.mono (E \ A) E Finset.sdiff_subset
  have h₅ : A ∩ E = A := Finset.inter_eq_left.2 hA
  rw [h₅] at h₁
  rw [mul_comm, dual, dual, h₅, Finset.inter_self, Finset.sdiff_self, h.empty]
  congr 2 <;> omega

/-- If no element of `E` is a coloop, the dual has no loop. -/
theorem IsRk.tp_dual (h : IsRk r) (hE : ∀ e ∈ E, r (E.erase e) = r E) :
    TP E.card (E.card - r E) fun x y => tutteSum r E y x := by
  have h₁ := (h.isRk_dual (E := E)).tp (E := E) fun e he => by
    have : dual r E {e} = ({e} ∩ E).card + r (E \ {e}) - r E := rfl
    rw [this, Finset.singleton_inter_of_mem he, Finset.card_singleton, Finset.sdiff_singleton_eq_erase,
      hE e he, Nat.add_sub_cancel]
  have h₂ : dual r E E = E.card - r E := by
    rw [dual, Finset.inter_self, Finset.sdiff_self, h.empty, add_zero]
  rw [h₂] at h₁
  convert h₁ using 1
  funext x y
  exact h.tutteSum_dual.symm

end TutteGrowth
