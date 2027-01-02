import Conjectures.ErdosRuzsaPrimeCovers.SelbergNorm

/-!
# Independent indicators as finite sums

For a finite set `A` and probabilities `pr`, a random subset `S ⊆ A` contains each `q ∈ A`
independently with probability `pr q`.  We write `Ex A pr f` for the expectation of `f(S)` and
`Prob A pr Y` for the probability that `∏_{q ∈ S} q < Y`.  Section 3 of the written proof uses
`Prob` with `pr q = 1/q`: then `Prob Q pr Y = V_Q G` is the Selberg denominator `H_Q`.
-/

namespace ErdosRuzsaPrimeCovers

open Finset Real

/-- The probability of the outcome `S` for independent indicators on `A`. -/
noncomputable def wt (A : Finset ℕ) (pr : ℕ → ℝ) (S : Finset ℕ) : ℝ :=
  (∏ q ∈ S, pr q) * ∏ q ∈ A \ S, (1 - pr q)

/-- The expectation of `f(S)`. -/
noncomputable def Ex (A : Finset ℕ) (pr : ℕ → ℝ) (f : Finset ℕ → ℝ) : ℝ :=
  ∑ S ∈ A.powerset, wt A pr S * f S

/-- The probability that the product of the chosen elements is below `Y`. -/
noncomputable def Prob (A : Finset ℕ) (pr : ℕ → ℝ) (Y : ℝ) : ℝ :=
  Ex A pr fun S => if dS S < Y then 1 else 0

/-- Probabilities in `[0, 1]` on `A`. -/
def IsProb (A : Finset ℕ) (pr : ℕ → ℝ) : Prop := ∀ q ∈ A, 0 ≤ pr q ∧ pr q ≤ 1

theorem wt_nonneg {A : Finset ℕ} {pr : ℕ → ℝ} (hpr : IsProb A pr) {S : Finset ℕ}
    (hS : S ∈ A.powerset) : 0 ≤ wt A pr S := by
  have hSA := mem_powerset.1 hS
  apply mul_nonneg
  · exact prod_nonneg fun q hq => (hpr q (hSA hq)).1
  · exact prod_nonneg fun q hq => by linarith [(hpr q (mem_sdiff.1 hq).1).2]

theorem Ex_empty (pr : ℕ → ℝ) (f : Finset ℕ → ℝ) : Ex ∅ pr f = f ∅ := by
  simp [Ex, wt]

theorem Ex_insert {A : Finset ℕ} {q : ℕ} (hq : q ∉ A) (pr : ℕ → ℝ) (f : Finset ℕ → ℝ) :
    Ex (insert q A) pr f = (1 - pr q) * Ex A pr f + pr q * Ex A pr (fun S => f (insert q S)) := by
  classical
  unfold Ex
  rw [sum_powerset_insert hq, mul_sum, mul_sum]
  congr 1
  · apply sum_congr rfl; intro S hS
    have hqS : q ∉ S := fun h => hq (mem_powerset.1 hS h)
    have : insert q A \ S = insert q (A \ S) := by
      rw [insert_sdiff_of_notMem _ hqS]
    unfold wt
    rw [this, prod_insert (fun h => hq (mem_sdiff.1 h).1)]
    ring
  · apply sum_congr rfl; intro S hS
    have hqS : q ∉ S := fun h => hq (mem_powerset.1 hS h)
    have : insert q A \ insert q S = A \ S := by
      rw [insert_sdiff_insert, sdiff_insert_of_notMem hq]
    unfold wt
    rw [this, prod_insert hqS]
    ring

theorem Ex_congr {A : Finset ℕ} {pr : ℕ → ℝ} {f g : Finset ℕ → ℝ}
    (h : ∀ S ∈ A.powerset, f S = g S) : Ex A pr f = Ex A pr g := by
  unfold Ex; exact sum_congr rfl fun S hS => by rw [h S hS]

theorem Ex_congr_pi {A : Finset ℕ} {pr pr' : ℕ → ℝ} (h : ∀ q ∈ A, pr q = pr' q)
    (f : Finset ℕ → ℝ) : Ex A pr f = Ex A pr' f := by
  unfold Ex wt
  apply sum_congr rfl; intro S hS
  have hSA := mem_powerset.1 hS
  rw [prod_congr rfl fun q hq => h q (hSA hq),
    prod_congr rfl fun q hq => (by rw [h q (mem_sdiff.1 hq).1] : 1 - pr q = 1 - pr' q)]

theorem Ex_mono {A : Finset ℕ} {pr : ℕ → ℝ} (hpr : IsProb A pr) {f g : Finset ℕ → ℝ}
    (h : ∀ S ∈ A.powerset, f S ≤ g S) : Ex A pr f ≤ Ex A pr g := by
  unfold Ex
  exact sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (h S hS) (wt_nonneg hpr hS)

theorem Ex_add (A : Finset ℕ) (pr : ℕ → ℝ) (f g : Finset ℕ → ℝ) :
    Ex A pr (fun S => f S + g S) = Ex A pr f + Ex A pr g := by
  unfold Ex; rw [← sum_add_distrib]; exact sum_congr rfl fun S _ => by ring

theorem Ex_smul (A : Finset ℕ) (pr : ℕ → ℝ) (c : ℝ) (f : Finset ℕ → ℝ) :
    Ex A pr (fun S => c * f S) = c * Ex A pr f := by
  unfold Ex; rw [mul_sum]; exact sum_congr rfl fun S _ => by ring

theorem Ex_const (A : Finset ℕ) (pr : ℕ → ℝ) (c : ℝ) : Ex A pr (fun _ => c) = c := by
  classical
  induction A using Finset.induction_on with
  | empty => exact Ex_empty pr _
  | insert q A hq ih => rw [Ex_insert hq, ih]; ring

/-- Independence of disjoint blocks. -/
theorem Ex_union {A B : Finset ℕ} (hAB : Disjoint A B) (pr : ℕ → ℝ) (f : Finset ℕ → ℝ) :
    Ex (A ∪ B) pr f = Ex A pr (fun S => Ex B pr (fun T => f (S ∪ T))) := by
  classical
  induction A using Finset.induction_on generalizing f with
  | empty => rw [Ex_empty]; simp
  | insert q A hq ih =>
    have hAB' : Disjoint A B := disjoint_of_subset_left (subset_insert q A) hAB
    have hqB : q ∉ B := disjoint_left.1 hAB (mem_insert_self q A)
    have hqAB : q ∉ A ∪ B := by simp [hq, hqB]
    rw [insert_union, Ex_insert hqAB, Ex_insert hq, ih hAB', ih hAB']
    congr 2
    apply Ex_congr; intro S _
    apply Ex_congr; intro T _
    rw [insert_union]

/-- Linearity of expectation for additive functions of the chosen set. -/
theorem Ex_sum_mem (A : Finset ℕ) (pr : ℕ → ℝ) (g : ℕ → ℝ) :
    Ex A pr (fun S => ∑ q ∈ S, g q) = ∑ q ∈ A, pr q * g q := by
  classical
  induction A using Finset.induction_on with
  | empty => rw [Ex_empty]; simp
  | insert q A hq ih =>
    rw [Ex_insert hq, ih, sum_insert hq]
    have : Ex A pr (fun S => ∑ x ∈ insert q S, g x) = g q + ∑ x ∈ A, pr x * g x := by
      rw [← ih, ← Ex_const A pr (g q), ← Ex_add]
      apply Ex_congr; intro S hS
      simp only [sum_insert fun h => hq (mem_powerset.1 hS h)]
    rw [this]; ring

/-- Indicators with probability zero may be dropped. -/
theorem Ex_zero {R : Finset ℕ} {pr : ℕ → ℝ} (h : ∀ q ∈ R, pr q = 0) (f : Finset ℕ → ℝ) :
    Ex R pr f = f ∅ := by
  classical
  induction R using Finset.induction_on generalizing f with
  | empty => exact Ex_empty pr f
  | insert q R hq ih =>
    rw [Ex_insert hq, h q (mem_insert_self q R), ih fun x hx => h x (mem_insert_of_mem hx)]
    ring

theorem wt_singleton {A : Finset ℕ} (pr : ℕ → ℝ) {q : ℕ} :
    wt A pr {q} = pr q * ∏ x ∈ A.erase q, (1 - pr x) := by
  unfold wt; rw [prod_singleton, sdiff_singleton_eq_erase]

/-- The outcomes with exactly one chosen element bound a nonnegative expectation below. -/
theorem Ex_ge_singletons {A : Finset ℕ} {pr : ℕ → ℝ} (hpr : IsProb A pr) {f : Finset ℕ → ℝ}
    (hf : ∀ S ∈ A.powerset, 0 ≤ f S) :
    ∑ q ∈ A, wt A pr {q} * f {q} ≤ Ex A pr f := by
  classical
  unfold Ex
  rw [← sum_image (s := A) (g := fun q => ({q} : Finset ℕ)) (f := fun S => wt A pr S * f S)
    (fun x _ y _ h => singleton_injective h)]
  apply sum_le_sum_of_subset_of_nonneg
  · intro S hS
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hS
    exact mem_powerset.2 (singleton_subset_iff.2 hq)
  · intro S hS _
    exact mul_nonneg (wt_nonneg hpr hS) (hf S hS)

theorem dS_insert {S : Finset ℕ} {q : ℕ} (hq : q ∉ S) : dS (insert q S) = q * dS S := by
  unfold dS; rw [prod_insert hq]

theorem dS_nonneg (S : Finset ℕ) : 0 ≤ dS S := prod_nonneg fun q _ => Nat.cast_nonneg q

theorem Prob_insert {A : Finset ℕ} {q : ℕ} (hq : q ∉ A) (hq1 : 1 ≤ q) (pr : ℕ → ℝ) (Y : ℝ) :
    Prob (insert q A) pr Y = (1 - pr q) * Prob A pr Y + pr q * Prob A pr (Y / q) := by
  unfold Prob
  rw [Ex_insert hq]
  congr 2
  apply Ex_congr; intro S hS
  have hqS : q ∉ S := fun h => hq (mem_powerset.1 hS h)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  rw [dS_insert hqS]
  have : ((q : ℝ) * dS S < Y) ↔ (dS S < Y / q) := by
    rw [lt_div_iff₀ hq0, mul_comm]
  by_cases h : dS S < Y / q
  · simp only [this.2 h, h, ↓reduceIte]
  · have h' : ¬ ((q : ℝ) * dS S < Y) := fun h' => h (this.1 h')
    simp only [h, h', ↓reduceIte]

theorem Prob_le_one {A : Finset ℕ} {pr : ℕ → ℝ} (hpr : IsProb A pr) (Y : ℝ) : Prob A pr Y ≤ 1 := by
  rw [← Ex_const A pr 1]
  apply Ex_mono hpr; intro S _; split_ifs <;> norm_num

theorem Prob_div_le {A : Finset ℕ} {pr : ℕ → ℝ} (hpr : IsProb A pr) {q : ℕ} (hq : 1 ≤ q) (Y : ℝ) :
    Prob A pr (Y / q) ≤ Prob A pr Y := by
  apply Ex_mono hpr; intro S _
  have hq0 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  by_cases h1 : dS S < Y / q
  · have : dS S < Y := by
      have h0 := dS_nonneg S
      have hY : 0 < Y / q := lt_of_le_of_lt h0 h1
      have hY' : 0 < Y := by
        rcases lt_or_ge 0 Y with h | h
        · exact h
        · exact absurd hY (not_lt.2 (div_nonpos_of_nonpos_of_nonneg h (by linarith)))
      exact lt_of_lt_of_le h1 (div_le_self hY'.le hq0)
    simp only [h1, this, ↓reduceIte, le_refl]
  · simp only [h1, ↓reduceIte]; split_ifs <;> norm_num

/-- Lowering probabilities raises the probability that the product is small. -/
theorem Prob_anti {A : Finset ℕ} (hA : ∀ q ∈ A, 1 ≤ q) {pr pr' : ℕ → ℝ}
    (h : ∀ q ∈ A, 0 ≤ pr' q ∧ pr' q ≤ pr q ∧ pr q ≤ 1) (Y : ℝ) :
    Prob A pr Y ≤ Prob A pr' Y := by
  classical
  induction A using Finset.induction_on generalizing Y with
  | empty => unfold Prob; rw [Ex_empty, Ex_empty]
  | insert q A hq ih =>
    have hA' : ∀ x ∈ A, 1 ≤ x := fun x hx => hA x (mem_insert_of_mem hx)
    have h' : ∀ x ∈ A, 0 ≤ pr' x ∧ pr' x ≤ pr x ∧ pr x ≤ 1 := fun x hx => h x (mem_insert_of_mem hx)
    have hq1 := hA q (mem_insert_self q A)
    obtain ⟨h0, h1, h2⟩ := h q (mem_insert_self q A)
    rw [Prob_insert hq hq1, Prob_insert hq hq1]
    have e1 := ih hA' h' Y
    have e2 := ih hA' h' (Y / q)
    have hpr' : IsProb A pr' := fun x hx => ⟨(h' x hx).1, by linarith [(h' x hx).2.1, (h' x hx).2.2]⟩
    have e3 := Prob_div_le hpr' hq1 Y
    nlinarith

/-- The change from lowering one probability. -/
theorem Prob_update {A : Finset ℕ} {q : ℕ} (hqA : q ∈ A) (hq1 : 1 ≤ q) (pr : ℕ → ℝ) (x Y : ℝ) :
    Prob A (Function.update pr q x) Y = Prob A pr Y +
      (pr q - x) * (Prob (A.erase q) pr Y - Prob (A.erase q) pr (Y / q)) := by
  classical
  obtain ⟨B, hB, rfl⟩ : ∃ B, q ∉ B ∧ A = insert q B :=
    ⟨A.erase q, notMem_erase q A, (insert_erase hqA).symm⟩
  have hc : ∀ y ∈ B, Function.update pr q x y = pr y := fun y hy =>
    Function.update_of_ne (by rintro rfl; exact hB hy) _ _
  rw [erase_insert hB, Prob_insert hB hq1, Prob_insert hB hq1]
  unfold Prob
  rw [Ex_congr_pi hc, Ex_congr_pi hc, Function.update_self]
  ring

/-- With probabilities `1/q`, the probability that the product is below `Y` is `V_Q G`. -/
theorem Prob_inv_eq (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) (Y : ℝ) :
    Prob Q (fun q => 1 / (q : ℝ)) Y = (∏ q ∈ Q, (1 - 1 / (q : ℝ))) * Gsum Q Y := by
  classical
  unfold Prob Ex Gsum Dset
  rw [sum_filter, mul_sum]
  apply sum_congr rfl; intro S hS
  have hSQ := mem_powerset.1 hS
  have hw : wt Q (fun q => 1 / (q : ℝ)) S = (∏ q ∈ Q, (1 - 1 / (q : ℝ))) * (1 / phiS S) := by
    unfold wt phiS
    rw [← prod_sdiff hSQ, one_div (∏ q ∈ S, ((q : ℝ) - 1)), ← prod_inv_distrib]
    have : ∏ q ∈ S, (1 / (q : ℝ)) = (∏ q ∈ S, (1 - 1 / (q : ℝ))) * ∏ q ∈ S, ((q : ℝ) - 1)⁻¹ := by
      rw [← prod_mul_distrib]
      apply prod_congr rfl; intro q hq
      have : (1 : ℝ) < q := by exact_mod_cast (hQ q (hSQ hq)).one_lt
      have h1 : (q : ℝ) - 1 ≠ 0 := by linarith
      have h2 : (q : ℝ) ≠ 0 := by linarith
      field_simp
    rw [this]; ring
  rw [hw]
  by_cases h : dS S < Y <;> simp [h]

/-- Dropping indicators of probability zero. -/
theorem Prob_zero_ext {Q R : Finset ℕ} (hQR : Disjoint Q R) {pr : ℕ → ℝ}
    (h : ∀ q ∈ R, pr q = 0) (Y : ℝ) : Prob (Q ∪ R) pr Y = Prob Q pr Y := by
  unfold Prob
  rw [Ex_union hQR]
  apply Ex_congr; intro S _
  rw [Ex_zero h, union_empty]

end ErdosRuzsaPrimeCovers
