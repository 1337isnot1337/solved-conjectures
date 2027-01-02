import Conjectures.ChromaticTuranSecondLayer.Shape

/-!
# Comparing largest eigenvalues through the coefficients of the resolvent
-/

set_option linter.unusedSectionVars false

namespace ChromaticTuranSecondLayer

open Finset
open scoped Classical

section Sys

variable {C ι : Type*} [Fintype C] [Fintype ι]

/-- A family of blown-up cell graphs with a bounded number of cells and bounded corrections. -/
structure Sys (M L : ℕ) (H : SimpleGraph C) (o : ι → C) (w : C → ℕ) (p : ℕ) : Prop where
  ortho : ∀ i j, nb H (o i) (o j) = if i = j then 1 else 0
  card_le : Fintype.card C ≤ M
  card_le_idx : Fintype.card ι ≤ M
  corr_le : ∀ c, |corr o w p c| ≤ L
  pos : ∀ c, 0 < w c
  ne : Nonempty C

variable {M L p : ℕ} {H : SimpleGraph C} {o : ι → C} {w : C → ℕ} (S : Sys M L H o w p)

/-- The leading part of every eigenvalue equation. -/
noncomputable def gPar (p : ℕ) (t : ℝ) : ℝ := p / (t + p)

lemma gPar_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ gPar p t := by unfold gPar; positivity

lemma gPar_le {t : ℝ} (ht : 0 < t) : gPar p t ≤ 1 := by
  unfold gPar; rw [div_le_one (by positivity)]; linarith

include S

/-- The total of a resolvent is given by the expansion. -/
theorem Sys.expand {t R : ℝ} {y : C → ℝ} (ht : 0 < t) (hz : t⁻¹ * opBound M L ≤ 1 / 2)
    (hy : IsRes H (fun c => w c) t R y) (m : ℕ) :
    |R - (Fintype.card ι * gPar p t
      + t⁻¹ * ∑ j ∈ range m, t⁻¹ ^ j * coef H o (corr o w p) (gPar p t) j)|
      ≤ t⁻¹ ^ (m + 1) * expConst M L m := by
  have hz0 : 0 ≤ t⁻¹ := by positivity
  obtain ⟨h1, h2⟩ := (isRes_iff (l := corr o w p) S.ortho ht (Nat.cast_nonneg p)
    (corr_spec o w p) (g := gPar p t) rfl).1 hy
  have h3 := expansion (o := o) S.card_le S.card_le_idx S.corr_le (gPar_nonneg ht) (gPar_le ht) hz0 hz
    (η := fun c => t * y c) h1 m
  rw [h2, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hz0, pow_succ', mul_assoc]
  exact mul_le_mul_of_nonneg_left h3 hz0

/-- The resolvent exists when `t` is large. -/
theorem Sys.exists_res {t : ℝ} (ht : 0 < t) (hz : t⁻¹ * opBound M L ≤ 1 / 2) :
    ∃ R y, IsRes H (fun c => w c) t R y := by
  have hz0 : 0 ≤ t⁻¹ := by positivity
  obtain ⟨η, hη⟩ := exists_sol (H := H) (o := o) S.card_le S.card_le_idx S.corr_le
    (gPar_nonneg (p := p) ht) (gPar_le ht) hz0 hz
  have h1 : (fun c => t * (t⁻¹ * η c)) = η := by funext c; field_simp
  refine ⟨_, fun c => t⁻¹ * η c, (isRes_iff (l := corr o w p) S.ortho ht (Nat.cast_nonneg p)
    (corr_spec o w p) (g := gPar p t) rfl).2 ⟨?_, rfl⟩⟩
  rw [h1]
  intro c
  rw [← hη c]; field_simp

/-- The ratio `p / (t + p)` at the largest eigenvalue. -/
theorem Sys.gPar_close {t : ℝ} (ht : 0 < t) (hz : t⁻¹ * opBound M L ≤ 1 / 2)
    (hrho : rho (blow H w) = t) : |Fintype.card ι * gPar p t - 1| ≤ t⁻¹ * expConst M L 0 := by
  have := S.ne
  obtain ⟨y, hy⟩ := exists_isRes_rho (H := H) S.pos (hrho ▸ ht)
  rw [hrho] at hy
  have h1 := S.expand ht hz hy 0
  simp only [range_zero, sum_empty, mul_zero, add_zero, zero_add, pow_one] at h1
  rw [abs_sub_comm]; exact h1

/-- **Comparison.** If the coefficients of two systems agree below order `m` and the second system
has the larger coefficient of order `m`, by more than a multiple of `1 / t`, then it has the larger
eigenvalue. -/
theorem Sys.lt_rho {C' ι' : Type*} [Fintype C'] [Fintype ι'] {H' : SimpleGraph C'} {o' : ι' → C'}
    {w' : C' → ℕ} (S' : Sys M L H' o' w' p) (hι : Fintype.card ι = Fintype.card ι') {t : ℝ}
    (ht : 0 < t) (hz : t⁻¹ * opBound M L ≤ 1 / 2) (hrho : rho (blow H w) = t) {m : ℕ}
    (hlow : ∀ j < m, coef H o (corr o w p) (gPar p t) j = coef H' o' (corr o' w' p) (gPar p t) j)
    (hm : coef H o (corr o w p) (gPar p t) m + 2 * (t⁻¹ * expConst M L (m + 1))
      < coef H' o' (corr o' w' p) (gPar p t) m) : t < rho (blow H' w') := by
  have := S.ne
  have := S'.ne
  obtain ⟨y, hy⟩ := exists_isRes_rho (H := H) S.pos (hrho ▸ ht)
  rw [hrho] at hy
  obtain ⟨R, y', hy'⟩ := S'.exists_res ht hz
  refine lt_rho_of_isRes S'.pos hy' ?_
  have h1 := (abs_le.1 (S.expand ht hz hy (m + 1))).2
  have h2 := (abs_le.1 (S'.expand ht hz hy' (m + 1))).1
  rw [sum_range_succ] at h1 h2
  have h0 : ∑ j ∈ range m, t⁻¹ ^ j * coef H o (corr o w p) (gPar p t) j
      = ∑ j ∈ range m, t⁻¹ ^ j * coef H' o' (corr o' w' p) (gPar p t) j :=
    sum_congr rfl fun j hj => by rw [hlow j (mem_range.1 hj)]
  rw [← hι, ← h0] at h2
  have hz0 : 0 < t⁻¹ := by positivity
  have h3 := mul_lt_mul_of_pos_left hm (pow_pos hz0 (m + 1))
  have e1 : t⁻¹ ^ (m + 1 + 1) = t⁻¹ ^ (m + 1) * t⁻¹ := pow_succ _ _
  have e2 : t⁻¹ ^ (m + 1) = t⁻¹ * t⁻¹ ^ m := pow_succ' _ _
  rw [e1] at h1 h2
  rw [e2] at h1 h2 h3
  linarith

end Sys

section Form

/-- The form at `1 / r`, multiplied by `r ^ 3`. -/
def intForm (r : ℤ) (k X Y E2 ED D2 : ℤ) : ℤ :=
  r * (r - 1) ^ 2 * X + 2 * r * (r - 1) * (r - 2) * Y + r * (r - 2) ^ 2 * k
    - ((r - 1) ^ 2 * E2 + 2 * (r - 1) * (r - 2) * ED + (r - 2) ^ 2 * D2)

lemma intForm_cast {r : ℕ} (hr : 0 < r) (k X Y E2 ED D2 : ℤ) :
    (intForm r k X Y E2 ED D2 : ℝ) = r ^ 3 * form (1 / r) k X Y E2 ED D2 := by
  have : (r : ℝ) ≠ 0 := by positivity
  unfold intForm form
  push_cast
  field_simp

lemma form_lip {B g g' k X Y E2 ED D2 : ℝ} (hk : |k| ≤ B) (hX : |X| ≤ B) (hY : |Y| ≤ B)
    (hE2 : |E2| ≤ B) (hED : |ED| ≤ B) (hD2 : |D2| ≤ B) (h0 : 0 ≤ g) (h1 : g ≤ 1) (h0' : 0 ≤ g')
    (h1' : g' ≤ 1) : |form g k X Y E2 ED D2 - form g' k X Y E2 ED D2| ≤ 60 * B * |g - g'| := by
  have e : form g k X Y E2 ED D2 - form g' k X Y E2 ED D2 = (g - g') *
      ((g + g' - 2) * X + 2 * (2 * (g + g') - 3) * Y + 4 * (g + g' - 1) * k
        - ((1 - g) ^ 2 + g' * (g + g' - 2)) * E2
        - 2 * ((1 - g) * (1 - 2 * g) + g' * (2 * (g + g') - 3)) * ED
        - ((1 - 2 * g) ^ 2 + 4 * g' * (g + g' - 1)) * D2) := by unfold form; ring
  have key : ∀ a x : ℝ, |a| ≤ 10 → |x| ≤ B → |a * x| ≤ 10 * B := fun a x ha hx => by
    rw [abs_mul]; exact mul_le_mul ha hx (abs_nonneg _) (by norm_num)
  have hgg := (mul_le_mul h1 h1' h0' zero_le_one).trans (one_mul (1 : ℝ)).le
  have hgg0 := mul_nonneg h0 h0'
  have hg2 := (mul_le_mul h1 h1 h0 zero_le_one).trans (one_mul (1 : ℝ)).le
  have hg20 := mul_nonneg h0 h0
  have hg3 := (mul_le_mul h1' h1' h0' zero_le_one).trans (one_mul (1 : ℝ)).le
  have hg30 := mul_nonneg h0' h0'
  have a1 := key (g + g' - 2) X (by rw [abs_le]; constructor <;> linarith) hX
  have a2 := key (2 * (2 * (g + g') - 3)) Y (by rw [abs_le]; constructor <;> linarith) hY
  have a3 := key (4 * (g + g' - 1)) k (by rw [abs_le]; constructor <;> linarith) hk
  have a4 := key ((1 - g) ^ 2 + g' * (g + g' - 2)) E2
    (by rw [abs_le]; constructor <;> nlinarith) hE2
  have a5 := key (2 * ((1 - g) * (1 - 2 * g) + g' * (2 * (g + g') - 3))) ED
    (by rw [abs_le]; constructor <;> nlinarith) hED
  have a6 := key ((1 - 2 * g) ^ 2 + 4 * g' * (g + g' - 1)) D2
    (by rw [abs_le]; constructor <;> nlinarith) hD2
  rw [e, abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [abs_le] at *
  constructor <;> linarith

end Form

section Value

variable {ι : Type*} [Fintype ι]

/-- The integer value of the second coefficient at `g = 1 / r` for given part sizes. -/
def sizeForm (r k : ℕ) (p : ℕ) (P d : ι → ℕ) (M2 J : ℤ) : ℤ :=
  intForm r k (∑ i, ((P i : ℤ) - p) ^ 2 + M2) (∑ i, ((P i : ℤ) - p) * d i - J)
    (∑ i, ((P i : ℤ) - p) ^ 2) (∑ i, ((P i : ℤ) - p) * d i) (∑ i, (d i : ℤ) ^ 2)

/-- A common bound for all integer invariants. -/
def invBound (M L k : ℕ) : ℝ := 6 * (M * (M * L ^ 2) + M * (M * L) ^ 2 + k)

variable {C : Type*} [Fintype C] {M L p k : ℕ} {H : SimpleGraph C} {o : ι → C} {w : C → ℕ}
  {E : Finset C} {P d : ι → ℕ} {M2 J : ℤ}

lemma abs_sum_le_mul {α : Type*} [Fintype α] {M : ℕ} (f : α → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hα : (Fintype.card α : ℝ) ≤ M) (hf : ∀ a, |f a| ≤ B) : |∑ a, f a| ≤ M * B := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun a _ => hf a).trans ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hα hB

lemma inv_bounds (S : Sys M L H o w p) (h : Shape H o w E k P d M2 J) :
    |∑ i, ((P i : ℝ) - p) ^ 2 + M2| ≤ invBound M L k ∧
    |∑ i, ((P i : ℝ) - p) * d i - J| ≤ invBound M L k ∧
    |∑ i, ((P i : ℝ) - p) ^ 2| ≤ invBound M L k ∧ |∑ i, ((P i : ℝ) - p) * d i| ≤ invBound M L k ∧
    |∑ i, (d i : ℝ) ^ 2| ≤ invBound M L k ∧ |(k : ℝ)| ≤ invBound M L k := by
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hCM : (Fintype.card C : ℝ) ≤ M := by exact_mod_cast S.card_le
  have hιM : (Fintype.card ι : ℝ) ≤ M := by exact_mod_cast S.card_le_idx

  have hf : ∀ b β : ℝ, |b| ≤ 1 → |β| ≤ 1 → ∀ c, |corr o w p c * val E b β c| ≤ L := by
    intro b β hb hβ c
    rw [abs_mul, ← mul_one (L : ℝ)]
    refine mul_le_mul (S.corr_le c) ?_ (abs_nonneg _) hL0
    unfold val; split_ifs <;> assumption
  have hnon : ∀ b β : ℝ, |b| ≤ 1 → |β| ≤ 1 →
      |nonadj H fun c => corr o w p c * val E b β c| ≤ M * (M * L ^ 2) := by
    intro b β hb hβ
    unfold nonadj
    refine abs_sum_le_mul _ _ (by positivity) hCM fun c => abs_sum_le_mul _ _ (by positivity) hCM fun c' => ?_
    split_ifs
    · rw [abs_zero]; positivity
    · rw [abs_mul, sq]; exact mul_le_mul (hf b β hb hβ c) (hf b β hb hβ c') (abs_nonneg _) hL0
  have hrow : ∀ b β : ℝ, |b| ≤ 1 → |β| ≤ 1 → ∀ i, |b * ((P i : ℝ) - p) + β * d i| ≤ M * L := by
    intro b β hb hβ i
    rw [← h.corr_row p i b β]
    refine abs_sum_le_mul _ _ hL0 hCM fun c => ?_
    rw [abs_mul, ← one_mul (L : ℝ)]
    exact mul_le_mul (nb_bound H _ _) (hf b β hb hβ c) (abs_nonneg _) zero_le_one
  have n1 := hnon 1 0 (by simp) (by simp)
  have n2 := hnon 1 1 (by simp) (by simp)
  rw [h.corr_non] at n1 n2
  have r1 := hrow 1 0 (by simp) (by simp)
  have r2 := hrow 0 1 (by simp) (by simp)
  simp only [one_mul, zero_mul, add_zero, zero_add] at r1 r2
  have q1 := abs_sum_le_mul (fun i => ((P i : ℝ) - p) ^ 2) ((M * L) ^ 2) (by positivity) hιM
    fun i => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (r1 i) 2
  have q2 := abs_sum_le_mul (fun i => ((P i : ℝ) - p) * d i) ((M * L) ^ 2) (by positivity) hιM
    fun i => by
      rw [abs_mul, sq]; exact mul_le_mul (r1 i) (r2 i) (abs_nonneg _) (by positivity)
  have q3 := abs_sum_le_mul (fun i => (d i : ℝ) ^ 2) ((M * L) ^ 2) (by positivity) hιM
    fun i => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (r2 i) 2
  have b1 : (0 : ℝ) ≤ M * (M * L ^ 2) := by positivity
  have b2 : (0 : ℝ) ≤ M * (M * L) ^ 2 := by positivity
  unfold invBound
  rw [abs_le] at n1 n2 q1 q2 q3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith

/-- The threshold for the comparison of second coefficients. -/
noncomputable def cmpBound (M L k r : ℕ) : ℝ :=
  2 * opBound M L + (r : ℝ) ^ 3 * (4 * expConst M L 2 + 240 * invBound M L k * expConst M L 0) + 1

/-- **The second coefficient of a spectral maximizer is smallest.** -/
theorem sizeForm_le {ι' C' : Type*} [Fintype ι'] [Fintype C'] {H' : SimpleGraph C'} {o' : ι' → C'}
    {w' : C' → ℕ} {E' : Finset C'} {P' d' : ι' → ℕ} {M2' J' : ℤ} (S : Sys M L H o w p)
    (h : Shape H o w E k P d M2 J) (S' : Sys M L H' o' w' p) (h' : Shape H' o' w' E' k P' d' M2' J')
    {r : ℕ} (hr : 0 < r) (hι : Fintype.card ι = r) (hι' : Fintype.card ι' = r)
    (hP : ∑ i, P i = ∑ i, P' i) {t : ℝ} (ht : cmpBound M L k r ≤ t) (hrho : rho (blow H w) = t)
    (hmax : rho (blow H' w') ≤ t) : sizeForm r k p P d M2 J ≤ sizeForm r k p P' d' M2' J' := by
  by_contra hcon
  have hop : 0 ≤ opBound M L := by unfold opBound; positivity
  have he : ∀ m, 0 ≤ expConst M L m := fun m => by unfold expConst; positivity
  have hi : 0 ≤ invBound M L k := by unfold invBound; positivity
  have hr3 : (0 : ℝ) < (r : ℝ) ^ 3 := by positivity
  have hx1 := mul_nonneg hr3.le (he 2)
  have hx2 := mul_nonneg hr3.le (mul_nonneg hi (he 0))
  unfold cmpBound at ht
  have ht0 : 0 < t := by linarith
  have hz0 : 0 < t⁻¹ := by positivity
  have hzt : t⁻¹ * t = 1 := inv_mul_cancel₀ ht0.ne'
  have hz : t⁻¹ * opBound M L ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left (show 2 * opBound M L ≤ t by linarith) hz0.le
    linarith
  have hgc := S.gPar_close ht0 hz hrho
  obtain ⟨g, hg⟩ : ∃ g, g = gPar p t := ⟨_, rfl⟩
  have hg0 : 0 ≤ g := hg ▸ gPar_nonneg ht0
  have hg1 : g ≤ 1 := hg ▸ gPar_le ht0
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hg1r : |g - 1 / r| ≤ t⁻¹ * expConst M L 0 := by
    rw [hι, ← hg] at hgc
    have e1 : g - 1 / r = (r * g - 1) / r := by field_simp
    rw [e1, abs_div, abs_of_pos (by positivity : (0 : ℝ) < r)]
    exact (div_le_self (abs_nonneg _) hr1).trans hgc
  have hq0 : (0 : ℝ) ≤ 1 / r := by positivity
  have hq1 : (1 : ℝ) / r ≤ 1 := by rw [div_le_one (by positivity)]; exact hr1
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := inv_bounds S h
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := inv_bounds S' h'
  have l1 := form_lip a6 a1 a2 a3 a4 a5 hg0 hg1 hq0 hq1
  have l2 := form_lip b6 b1 b2 b3 b4 b5 hg0 hg1 hq0 hq1
  have hc := (Int.cast_le (R := ℝ)).2 (Int.add_one_le_iff.2 (not_le.1 hcon))
  rw [Int.cast_add, sizeForm, sizeForm, intForm_cast hr, intForm_cast hr] at hc
  push_cast at hc
  have hB : 60 * invBound M L k * |g - 1 / r| ≤ 60 * invBound M L k * (t⁻¹ * expConst M L 0) :=
    mul_le_mul_of_nonneg_left hg1r (by positivity)
  have l1' := (abs_le.1 (l1.trans hB)).1
  have l2' := (abs_le.1 (l2.trans hB)).2
  refine absurd hmax (not_le.2 (S.lt_rho S' (hι.trans hι'.symm) ht0 hz hrho (m := 1) ?_ ?_))
  · intro j hj
    obtain rfl : j = 0 := by omega
    have hP' : ∑ i, (P i : ℝ) = ∑ i, (P' i : ℝ) := by exact_mod_cast hP
    rw [h.coef_zero, h'.coef_zero, hP', hι, hι']
  · rw [h.coef_one, h'.coef_one, ← hg]
    have h5 := mul_le_mul_of_nonneg_left ht hz0.le
    rw [hzt] at h5
    have h6 := mul_nonneg hz0.le hop
    have h7 := mul_le_mul_of_nonneg_left l1' hr3.le
    have h8 := mul_le_mul_of_nonneg_left l2' hr3.le
    refine lt_of_mul_lt_mul_left (a := (r : ℝ) ^ 3) ?_ hr3.le
    have h9 := mul_nonneg hz0.le hx1
    have h10 := mul_nonneg hz0.le hx2
    linarith

end Value

end ChromaticTuranSecondLayer
