import Conjectures.SudakovDegenerateRamsey.CoreDist
import Conjectures.SudakovDegenerateRamsey.CoreParams

/-!
# Random labels are good

The union bound for the counts of all common neighbourhoods.
-/

namespace SudakovDegenerateRamsey

open Finset SimpleGraph

open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false

lemma pow_five_le {k : ℕ} (hk : 50 ≤ k) : 128 * (2 * k + 1) ^ 5 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : 100 * (2 * (k + 1) + 1) ≤ 102 * (2 * k + 1) := by omega
    have h2 := Nat.pow_le_pow_left h1 5
    rw [mul_pow, mul_pow] at h2
    have h3 : (102 : ℕ) ^ 5 ≤ 2 * 100 ^ 5 := by norm_num
    have h4 : 100 ^ 5 * (2 * (k + 1) + 1) ^ 5 ≤ 100 ^ 5 * (2 * (2 * k + 1) ^ 5) := by
      calc _ ≤ 102 ^ 5 * (2 * k + 1) ^ 5 := h2
        _ ≤ 2 * 100 ^ 5 * (2 * k + 1) ^ 5 := Nat.mul_le_mul_right _ h3
        _ = _ := by ring
    have h5 := Nat.le_of_mul_le_mul_left h4 (by positivity)
    rw [pow_succ 2 k]; omega

/-- The failure probability of the union bound. -/
lemma union_bound {q D ℓ : ℕ} {n : ℝ} (hq : 1 ≤ q) (hqℓ : q ≤ ℓ) (hDℓ : D ≤ ℓ) (hℓ : 100 ≤ ℓ)
    (hn : 1 ≤ n) (hn' : n ≤ 2 ^ (ℓ + 1)) :
    (q : ℝ) * (ℓ + 2) * (((D : ℝ) + 1) * n ^ D + 1) *
      Real.exp (-(1 / (2 * q * (((ℓ + 1 : ℕ) + 1) * ((ℓ + 1 : ℕ) + 2))) * 2 ^ (ℓ / 2) / 8)) ≤
      1 / 4 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hqR : (q : ℝ) ≤ ℓ := by exact_mod_cast hqℓ
  have hDR : (D : ℝ) ≤ ℓ := by exact_mod_cast hDℓ
  have hℓR : (100 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have h1 : (2 * ℓ ^ 2 : ℝ) ≤
      1 / (2 * q * (((ℓ + 1 : ℕ) + 1) * ((ℓ + 1 : ℕ) + 2))) * 2 ^ (ℓ / 2) / 8 := by
    have h2 : (128 * ℓ ^ 5 : ℝ) ≤ 2 ^ (ℓ / 2) := by
      have h3 := pow_five_le (k := ℓ / 2) (by omega)
      have h4 : 128 * ℓ ^ 5 ≤ 128 * (2 * (ℓ / 2) + 1) ^ 5 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      exact_mod_cast h4.trans h3
    rw [one_div_mul_eq_div, div_div, le_div_iff₀ (by positivity)]
    refine le_trans ?_ h2
    push_cast
    have h3 : ((ℓ : ℝ) + 1 + 1) * (ℓ + 1 + 2) ≤ 2 * ℓ ^ 2 := by nlinarith
    calc 2 * (ℓ : ℝ) ^ 2 * (2 * q * (((ℓ : ℝ) + 1 + 1) * (ℓ + 1 + 2)) * 8) ≤
        2 * (ℓ : ℝ) ^ 2 * (2 * ℓ * (2 * ℓ ^ 2) * 8) := by gcongr
      _ = 64 * (ℓ : ℝ) ^ 5 := by ring
      _ ≤ 128 * (ℓ : ℝ) ^ 5 := by gcongr; norm_num
  have h2 : Real.exp (-(1 / (2 * q * (((ℓ + 1 : ℕ) + 1) * ((ℓ + 1 : ℕ) + 2))) * 2 ^ (ℓ / 2) / 8)) ≤
      (1 / 2) ^ (2 * ℓ ^ 2) := by
    have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc _ ≤ Real.exp (-((2 * ℓ ^ 2 : ℕ) * 1 : ℝ)) := by
          apply Real.exp_le_exp.mpr; push_cast at h1 ⊢; linarith
      _ = (Real.exp 1)⁻¹ ^ (2 * ℓ ^ 2) := by rw [Real.exp_neg, Real.exp_nat_mul, inv_pow]
      _ ≤ _ := by rw [one_div]; gcongr
  have h3 : (q : ℝ) * (ℓ + 2) * (((D : ℝ) + 1) * n ^ D + 1) ≤ 2 ^ (2 * ℓ + 3 + (ℓ + 1) * ℓ) := by
    have h4 : (ℓ : ℝ) + 2 ≤ 2 * 2 ^ ℓ := by
      have : ℓ + 1 ≤ 2 ^ ℓ := Nat.lt_two_pow_self
      have h5 : (ℓ : ℝ) + 1 ≤ 2 ^ ℓ := by exact_mod_cast this
      linarith
    have h5 : n ^ D ≤ 2 ^ ((ℓ + 1) * ℓ) := by
      calc n ^ D ≤ n ^ ℓ := pow_le_pow_right₀ hn hDℓ
        _ ≤ (2 ^ (ℓ + 1)) ^ ℓ := by gcongr
        _ = _ := by rw [← pow_mul]
    have h6 : (1 : ℝ) ≤ 2 ^ ((ℓ + 1) * ℓ) := one_le_pow₀ (by norm_num)
    have h7 : (ℓ : ℝ) * (ℓ + 2) ≤ 2 * 2 ^ ℓ := by
      have h8 : (128 * ℓ ^ 5 : ℝ) ≤ 2 ^ (ℓ / 2) := by
        have h3 := pow_five_le (k := ℓ / 2) (by omega)
        have h4 : 128 * ℓ ^ 5 ≤ 128 * (2 * (ℓ / 2) + 1) ^ 5 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        exact_mod_cast h4.trans h3
      have h9 : (2 : ℝ) ^ (ℓ / 2) ≤ 2 ^ ℓ := two_pow_mono (Nat.div_le_self _ _)
      have h10 : (ℓ : ℝ) ^ 2 ≤ ℓ ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
    calc (q : ℝ) * (ℓ + 2) * (((D : ℝ) + 1) * n ^ D + 1) ≤
        ℓ * (ℓ + 2) * ((ℓ + 1) * 2 ^ ((ℓ + 1) * ℓ) + 2 ^ ((ℓ + 1) * ℓ)) := by gcongr
      _ = (ℓ * (ℓ + 2)) * (ℓ + 2) * 2 ^ ((ℓ + 1) * ℓ) := by ring
      _ ≤ (2 * 2 ^ ℓ) * (2 * 2 ^ ℓ) * 2 ^ ((ℓ + 1) * ℓ) := by gcongr
      _ = 2 ^ (2 * ℓ + 2 + (ℓ + 1) * ℓ) := by rw [pow_add, pow_add, pow_mul']; ring
      _ ≤ _ := two_pow_mono (by omega)
  have h4 : 2 * ℓ + 3 + (ℓ + 1) * ℓ + 2 ≤ 2 * ℓ ^ 2 := by nlinarith
  calc _ ≤ (2 : ℝ) ^ (2 * ℓ + 3 + (ℓ + 1) * ℓ) * (1 / 2) ^ (2 * ℓ ^ 2) := by
        refine mul_le_mul h3 h2 (Real.exp_pos _).le (by positivity)
    _ ≤ (2 : ℝ) ^ (2 * ℓ + 3 + (ℓ + 1) * ℓ) * (1 / 2) ^ (2 * ℓ + 3 + (ℓ + 1) * ℓ + 2) := by
        gcongr ?_ * ?_
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h4
    _ = 1 / 4 := by rw [pow_add (1 / 2 : ℝ), ← mul_assoc, ← mul_pow]; norm_num

variable {V ι : Type*} [Fintype V] [Fintype ι] {q J : ℕ}

/-- The union bound for the labels. -/
lemma Core.tail_le (c : Core V ι q J) (hp : ∀ a, 0 ≤ c.p a) (hp1 : ∑ a, c.p a = 1)
    (hA : ∀ i, c.A i ⊆ c.U) (hn : 1 ≤ c.n) (hη : c.η ≤ c.n)
    (hcn : ∀ i, ∀ r ≤ c.D, ∀ y : Fin r → V, (∀ k, y k ∈ others c.A i) → c.η ≤ #(c.cn i y))
    {π : ℝ} (hπ : 0 ≤ π) (hπp : ∀ o, π ≤ c.pr o) (hη0 : 0 ≤ c.η) :
    ∑ l : V → Fin q × Option (Fin J), (if c.GoodLab l then 0 else lpr c.p l) ≤
      q * (J + 1) * (((c.D : ℝ) + 1) * c.n ^ c.D + 1) * Real.exp (-(π * c.η / 8)) := by
  let Y := fun i r => Fintype.piFinset fun _ : Fin r => others c.A i
  let bad1 := fun (l : V → Fin q × Option (Fin J)) (a : Fin q × Option (Fin J)) r (y : Fin r → V) =>
    if (#(cls l a (c.cn a.1 y)) : ℝ) < c.p a / 2 * #(c.cn a.1 y) then lpr c.p l else 0
  let bad2 := fun (l : V → Fin q × Option (Fin J)) (a : Fin q × Option (Fin J)) =>
    if 4 * c.p a * c.n < #(cls l a (c.A a.1)) then lpr c.p l else 0
  have hl := fun l : V → Fin q × Option (Fin J) => lpr_nonneg hp l
  have hb1 : ∀ l a r (y : Fin r → V), 0 ≤ bad1 l a r y := fun l a r y => by
    have := hl l; simp only [bad1]; split_ifs <;> linarith
  have hb2 : ∀ l a, 0 ≤ bad2 l a := fun l a => by
    have := hl l; simp only [bad2]; split_ifs <;> linarith
  have hb1' : ∀ l a, 0 ≤ ∑ r ∈ range (c.D + 1), ∑ y ∈ Y a.1 r, bad1 l a r y := fun l a =>
    sum_nonneg fun r _ => sum_nonneg fun y _ => hb1 l a r y
  have h1 : ∀ l : V → Fin q × Option (Fin J), (if c.GoodLab l then 0 else lpr c.p l) ≤
      ∑ a, ((∑ r ∈ range (c.D + 1), ∑ y ∈ Y a.1 r, bad1 l a r y) + bad2 l a) := by
    intro l
    have hall : ∀ a, 0 ≤ (∑ r ∈ range (c.D + 1), ∑ y ∈ Y a.1 r, bad1 l a r y) + bad2 l a :=
      fun a => add_nonneg (hb1' l a) (hb2 l a)
    split_ifs with h
    · exact sum_nonneg fun a _ => hall a
    · unfold Core.GoodLab at h
      push Not at h
      obtain ⟨i, o, h⟩ := h
      refine le_trans ?_ (single_le_sum (fun a _ => hall a) (mem_univ (i, o)))
      by_cases h2 : ∀ r ≤ c.D, ∀ y : Fin r → V, (∀ k, y k ∈ others c.A i) →
          c.pr o / 2 * #(c.cn i y) ≤ #(cls l (i, o) (c.cn i y))
      · have h3 : bad2 l (i, o) = lpr c.p l := ite_eq_left (h h2)
        linarith [hb1' l (i, o)]
      · push Not at h2
        obtain ⟨r, hr, y, hy, h3⟩ := h2
        have h4 : bad1 l (i, o) r y = lpr c.p l := ite_eq_left h3
        have h5 : bad1 l (i, o) r y ≤ ∑ y ∈ Y i r, bad1 l (i, o) r y :=
          single_le_sum (fun y _ => hb1 l (i, o) r y) (Fintype.mem_piFinset.mpr hy)
        have h6 : ∑ y ∈ Y i r, bad1 l (i, o) r y ≤
            ∑ r ∈ range (c.D + 1), ∑ y ∈ Y i r, bad1 l (i, o) r y :=
          single_le_sum (f := fun r => ∑ y ∈ Y i r, bad1 l (i, o) r y)
            (fun r _ => sum_nonneg fun y _ => hb1 l (i, o) r y) (mem_range.mpr (by omega))
        have h7 := hb2 l (i, o)
        linarith
  refine (sum_le_sum fun l _ => h1 l).trans ?_
  rw [sum_comm]
  set E := Real.exp (-(π * c.η / 8))
  have h2 : ∀ a : Fin q × Option (Fin J),
      ∑ l, ((∑ r ∈ range (c.D + 1), ∑ y ∈ Y a.1 r, bad1 l a r y) + bad2 l a) ≤
        ((c.D : ℝ) + 1) * c.n ^ c.D * E + E := by
    intro a
    have hπa : π ≤ c.p a := hπp a.2
    rw [sum_add_distrib]
    refine add_le_add ?_ ?_
    · rw [sum_comm]
      have h3 : ∀ r ∈ range (c.D + 1), ∑ l, ∑ y ∈ Y a.1 r, bad1 l a r y ≤ c.n ^ c.D * E := by
        intro r hr
        have hr' : r ≤ c.D := by have := mem_range.mp hr; omega
        rw [sum_comm]
        calc _ ≤ ∑ y ∈ Y a.1 r, E := by
              refine sum_le_sum fun y hy => (sum_lpr_lt_le hp hp1 _ a).trans ?_
              have h4 := hcn a.1 r hr' y (Fintype.mem_piFinset.mp hy)
              apply Real.exp_le_exp.mpr
              have : π * c.η ≤ c.p a * #(c.cn a.1 y) := mul_le_mul hπa h4 hη0 (hp a)
              linarith
          _ = #(Y a.1 r) * E := by rw [sum_const, nsmul_eq_mul]
          _ ≤ _ := by
              have h4 : (#(Y a.1 r) : ℝ) ≤ c.n ^ r := by
                have h5 : #(Y a.1 r) = #(others c.A a.1) ^ r := by simp [Y]
                have h6 : #(others c.A a.1) ≤ #c.U := card_le_card fun v hv => by
                  obtain ⟨j, _, hj⟩ := SudakovDegenerateRamsey.mem_others.mp hv
                  exact hA j hj
                rw [h5, Core.n]; exact_mod_cast Nat.pow_le_pow_left h6 r
              have h5 : c.n ^ r ≤ c.n ^ c.D := pow_le_pow_right₀ hn hr'
              have hE : 0 ≤ E := (Real.exp_pos _).le
              gcongr
              exact h4.trans h5
      refine (sum_le_sum h3).trans (le_of_eq ?_)
      rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    · have h4 : (#(c.A a.1) : ℝ) ≤ c.n := by
        unfold Core.n; exact_mod_cast card_le_card (hA a.1)
      refine (sum_lpr_gt_le hp hp1 (c.A a.1) a (y := 4 * c.p a * c.n) ?_).trans ?_
      · have := mul_le_mul_of_nonneg_left h4 (hp a); linarith
      · apply Real.exp_le_exp.mpr
        have h5 : π * c.η ≤ c.p a * c.n := mul_le_mul hπa hη hη0 (hp a)
        have h6 : 0 ≤ π * c.η := mul_nonneg hπ hη0
        linarith
  refine (sum_le_sum fun a _ => h2 a).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_option, Fintype.card_fin,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

end

end SudakovDegenerateRamsey
