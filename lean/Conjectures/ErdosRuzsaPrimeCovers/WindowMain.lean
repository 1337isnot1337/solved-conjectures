import Conjectures.ErdosRuzsaPrimeCovers.Window

/-!
# The window probability

`window_prob`: the probability bound `Pr(x - s_q ≤ T^{(q)} < x) ≥ c₂ s_q` of section 3, with
`c₂ = c₀/(4000 C₀)` where `c₀, C₀` are the constants in the Mertens product bounds.
-/

namespace ErdosRuzsaPrimeCovers

open Finset Real

/-- Products over the primes in `(Z, p)` are bounded below by an absolute constant. -/
theorem prod_big_ge {c0 C0 : ℝ} (hC0 : 0 < C0)
    (hprod : ∀ y : ℝ, 2 ≤ y → c0 / Real.log y ≤ ∏ p ∈ primesLe y, (1 - 1 / (p : ℝ)) ∧
      ∏ p ∈ primesLe y, (1 - 1 / (p : ℝ)) ≤ C0 / Real.log y)
    {Z : ℝ} (hZ : 2 ≤ Z) {p : ℕ} (hZp : Z < p) :
    c0 * Real.log Z / (C0 * Real.log p) ≤
      ∏ x ∈ (Nat.primesBelow p).filter (fun x : ℕ => ¬ (x : ℝ) ≤ Z), (1 - 1 / (x : ℝ)) := by
  classical
  have hA : ∀ x ∈ Nat.primesBelow p, x.Prime := fun x hx => Nat.prime_of_mem_primesBelow hx
  have hsmall : (Nat.primesBelow p).filter (fun x : ℕ => (x : ℝ) ≤ Z) = primesLe Z := by
    ext x
    rw [mem_filter, mem_primesLe (by linarith), Nat.mem_primesBelow]
    constructor
    · rintro ⟨⟨_, hx⟩, hxZ⟩; exact ⟨hx, hxZ⟩
    · rintro ⟨hx, hxZ⟩
      refine ⟨⟨?_, hx⟩, hxZ⟩
      have : (x : ℝ) < p := by linarith
      exact_mod_cast this
  have hsplit := prod_filter_mul_prod_filter_not (Nat.primesBelow p)
    (fun x : ℕ => (x : ℝ) ≤ Z) (fun x => (1 - 1 / (x : ℝ)))
  rw [hsmall] at hsplit
  have hp2 : (2 : ℝ) ≤ p := by linarith
  have hall : c0 / Real.log p ≤ ∏ x ∈ Nat.primesBelow p, (1 - 1 / (x : ℝ)) := by
    refine le_trans (hprod p hp2).1 (prod_one_sub_anti ?_ ?_)
    · intro x hx
      rw [mem_primesLe (by linarith)]
      exact ⟨hA x hx, by exact_mod_cast (Nat.mem_primesBelow.1 hx).1.le⟩
    · intro x hx
      exact ((mem_primesLe (by linarith)).1 hx).1
  have hsm := (hprod Z hZ).2
  have hsm0 : 0 < ∏ x ∈ primesLe Z, (1 - 1 / (x : ℝ)) :=
    prod_one_sub_pos _ fun x hx => ((mem_primesLe (by linarith)).1 hx).1
  have hlZ : 0 < Real.log Z := Real.log_pos (by linarith)
  have hlp : 0 < Real.log p := Real.log_pos (by linarith)
  set B := ∏ x ∈ (Nat.primesBelow p).filter (fun x : ℕ => ¬ (x : ℝ) ≤ Z), (1 - 1 / (x : ℝ))
  have hB0 : 0 ≤ B := prod_nonneg fun x hx => one_sub_inv_nonneg (hA x (mem_filter.1 hx).1)
  have h1 : c0 / Real.log p ≤ C0 / Real.log Z * B := by
    rw [← hsplit] at hall
    exact le_trans hall (mul_le_mul_of_nonneg_right hsm hB0)
  rw [div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ hlp] at h1
  have e : C0 / Real.log Z * B * Real.log p * Real.log Z = B * (C0 * Real.log p) := by
    field_simp
  nlinarith

/-- The inner expectation over the large primes, given the small primes `S`. -/
theorem inner_bound {c0 C0 L Y : ℝ} (hc0 : 0 < c0) (hC0 : 0 < C0) (hL : 280 ≤ L)
    (hL2 : 20 * L ≤ exp (3 / 20 * L)) (hY : 0 < Y) (hlY1 : L / 4 ≤ Real.log Y)
    (hlY2 : Real.log Y ≤ L / 3) {p q : ℕ} (hq : q.Prime) (hYlep : Y ≤ p) (hqp : q < p)
    (hp2 : Real.log p ≤ L / 2) (hq14 : 14 ≤ Real.log q) {pr : ℕ → ℝ}
    (hpr : ∀ ℓ ∈ (Nat.primesBelow p).erase q, 1 / (2 * (ℓ : ℝ)) ≤ pr ℓ ∧ pr ℓ ≤ 1 / (ℓ : ℝ))
    (hbig : c0 / (50 * C0) ≤ ∏ ℓ ∈ ((Nat.primesBelow p).erase q).filter
      (fun ℓ : ℕ => ¬ (ℓ : ℝ) ≤ exp (L / 100)), (1 - 1 / (ℓ : ℝ)))
    {S : Finset ℕ}
    (hSSm : S ⊆ ((Nat.primesBelow p).erase q).filter (fun ℓ : ℕ => (ℓ : ℝ) ≤ exp (L / 100))) :
    c0 / (2000 * C0) * Real.log q / L * (1 - 20 * (∑ ℓ ∈ S, Real.log ℓ) / L) ≤
      Ex (((Nat.primesBelow p).erase q).filter (fun ℓ : ℕ => ¬ (ℓ : ℝ) ≤ exp (L / 100))) pr
        (fun T => if Y / q ≤ dS (S ∪ T) ∧ dS (S ∪ T) < Y then 1 else 0) := by
  classical
  set A' := (Nat.primesBelow p).erase q
  set Z := exp (L / 100) with hZdef
  set Lg := A'.filter (fun ℓ : ℕ => ¬ (ℓ : ℝ) ≤ Z)
  set f : Finset ℕ → ℝ := fun S => if Y / q ≤ dS S ∧ dS S < Y then 1 else 0 with hfdef
  set K := c0 / (2000 * C0) * Real.log q / L with hKdef
  show K * (1 - 20 * (∑ ℓ ∈ S, Real.log ℓ) / L) ≤ Ex Lg pr (fun T => f (S ∪ T))
  have hLpos : 0 < L := by linarith
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  have hlZ : Real.log Z = L / 100 := Real.log_exp _
  have hA' : ∀ x ∈ A', x.Prime := fun x hx => Nat.prime_of_mem_primesBelow (mem_of_mem_erase hx)
  have hK0 : 0 ≤ K := by
    have : 0 ≤ Real.log q := by linarith
    exact div_nonneg (mul_nonneg (by positivity) this) hLpos.le
  have hLg : ∀ ℓ ∈ Lg, ℓ.Prime := fun ℓ hℓ => hA' ℓ (mem_filter.1 hℓ).1
  have hprLg : ∀ ℓ ∈ Lg, 1 / (2 * (ℓ : ℝ)) ≤ pr ℓ ∧ pr ℓ ≤ 1 / (ℓ : ℝ) :=
    fun ℓ hℓ => hpr ℓ (mem_filter.1 hℓ).1
  have hPLg : IsProb Lg pr := by
    intro ℓ hℓ
    have h1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast (hLg ℓ hℓ).one_lt.le
    have h0 : 0 ≤ 1 / (2 * (ℓ : ℝ)) := by positivity
    refine ⟨le_trans h0 (hprLg ℓ hℓ).1, le_trans (hprLg ℓ hℓ).2 ?_⟩
    rw [div_le_one (by linarith)]; exact h1
  have hSp : ∀ ℓ ∈ S, ℓ.Prime := fun ℓ hℓ => hA' ℓ (mem_filter.1 (hSSm hℓ)).1
  set U := ∑ ℓ ∈ S, Real.log ℓ
  have hU0 : 0 ≤ U := sum_nonneg fun ℓ _ => Real.log_natCast_nonneg ℓ
  have hf0 : ∀ T ∈ Lg.powerset, 0 ≤ f (S ∪ T) := by
    intro T _; simp only [hfdef]; split_ifs <;> norm_num
  have hEx0 : 0 ≤ Ex Lg pr (fun T => f (S ∪ T)) := by
    rw [← Ex_const Lg pr 0]; exact Ex_mono hPLg hf0
  by_cases hU : L / 20 < U
  · have : K * (1 - 20 * U / L) ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos hK0
      rw [sub_nonpos, le_div_iff₀ hLpos]; linarith
    linarith
  push Not at hU
  set d1 := dS S
  have hd1 : 0 < d1 := dS_pos hSp
  have hlogd1 : Real.log d1 = U := by
    simp only [d1, dS]
    rw [Real.log_prod]
    intro ℓ hℓ; exact_mod_cast (hSp ℓ hℓ).ne_zero
  set H := min (Real.log q) (L / 20)
  have hH14 : 14 ≤ H := le_min hq14 (by linarith)
  have hHq : Real.log q / 10 ≤ H := by
    apply le_min (by linarith)
    have : Real.log q ≤ Real.log p := Real.log_le_log (by linarith)
      (by exact_mod_cast hqp.le)
    linarith
  set hi := Y / d1
  set lo := hi / exp H
  have hlo_eq : lo * exp H = hi := by simp only [lo]; field_simp
  have hlog_lo : Real.log lo = Real.log Y - U - H := by
    simp only [lo, hi]
    rw [Real.log_div (by positivity) (exp_pos H).ne', Real.log_div hY.ne' hd1.ne',
      hlogd1, Real.log_exp]
  have hlo_big : 3 * L / 20 ≤ Real.log lo := by
    rw [hlog_lo]; have : H ≤ L / 20 := min_le_right _ _; linarith
  have hlo2 : 2 ≤ lo := by
    have h := Real.exp_le_exp.2 hlo_big
    rw [Real.exp_log (by positivity)] at h
    have : 2 ≤ exp (3 * L / 20) := by linarith [Real.add_one_le_exp (3 * L / 20)]
    linarith
  set W := (Ioc ⌈lo⌉₊ (⌈lo * exp H⌉₊ - 1)).filter (fun ℓ => ℓ.Prime ∧ ℓ ≠ q)
  have hWmem : ∀ ℓ ∈ W, lo < ℓ ∧ (ℓ : ℝ) < hi := by
    intro ℓ hℓ
    have := mem_window (mem_filter.1 hℓ).1
    rw [hlo_eq] at this; exact this
  have hhiY : hi ≤ Y := by
    have h1 : 1 ≤ d1 := by
      simp only [d1, dS]
      exact one_le_prod₀ fun ℓ hℓ => by exact_mod_cast (hSp ℓ hℓ).one_lt.le
    exact div_le_self hY.le h1
  have hZlo : Z < lo := by
    rw [← Real.log_lt_log_iff (by positivity) (by positivity), hlZ]; linarith
  have hWLg : W ⊆ Lg := by
    intro ℓ hℓ
    obtain ⟨h1, h2⟩ := hWmem ℓ hℓ
    obtain ⟨_, hℓp, hℓq⟩ := mem_filter.1 hℓ
    rw [mem_filter, mem_erase, Nat.mem_primesBelow]
    refine ⟨⟨hℓq, ?_, hℓp⟩, by push Not; linarith⟩
    have : (ℓ : ℝ) < p := by linarith
    exact_mod_cast this
  have hfW : ∀ ℓ ∈ W, 1 ≤ f (S ∪ {ℓ}) := by
    intro ℓ hℓ
    obtain ⟨h1, h2⟩ := hWmem ℓ hℓ
    have hℓS : ℓ ∉ S := by
      intro h
      have := (mem_filter.1 (hWLg hℓ)).2
      exact this (mem_filter.1 (hSSm h)).2
    have hd : dS (S ∪ {ℓ}) = ℓ * d1 := by
      rw [union_comm, ← insert_eq, dS_insert hℓS]
    have hc1 : Y / q ≤ dS (S ∪ {ℓ}) := by
      rw [hd]
      have heH : exp H ≤ q := by
        calc exp H ≤ exp (Real.log q) := Real.exp_le_exp.2 (min_le_left _ _)
          _ = q := Real.exp_log (by linarith)
      have : lo * d1 ≤ ℓ * d1 := mul_le_mul_of_nonneg_right h1.le hd1.le
      have e : lo * d1 = Y / exp H := by simp only [lo, hi]; field_simp
      have : Y / q ≤ Y / exp H := div_le_div_of_nonneg_left hY.le (exp_pos H) heH
      linarith
    have hc2 : dS (S ∪ {ℓ}) < Y := by
      rw [hd]
      have : (ℓ : ℝ) * d1 < hi * d1 := mul_lt_mul_of_pos_right h2 hd1
      have e : hi * d1 = Y := by simp only [hi]; field_simp
      linarith
    simp only [hfdef, hc1, hc2, and_self, ↓reduceIte, le_refl]
  have hin := inner_ge hLg hprLg hf0 hWLg hfW
  -- the reciprocal sum over the window
  have hrec := window_recip hlo2 (by linarith : (12 : ℝ) ≤ H)
    (by rw [hlo_eq]; exact le_trans (Real.log_le_log (by positivity) hhiY) hlY2 :
      Real.log (lo * exp H) ≤ L / 3)
  have hsplitW := sum_filter_add_sum_filter_not
    ((Ioc ⌈lo⌉₊ (⌈lo * exp H⌉₊ - 1)).filter Nat.Prime) (fun ℓ => ℓ ≠ q) (fun ℓ => 1 / (ℓ : ℝ))
  rw [filter_filter] at hsplitW
  have hnotq : ∑ ℓ ∈ ((Ioc ⌈lo⌉₊ (⌈lo * exp H⌉₊ - 1)).filter Nat.Prime).filter
      (fun ℓ => ¬ ℓ ≠ q), 1 / (ℓ : ℝ) ≤ exp (-(3 / 20 * L)) := by
    by_cases hqin : q ∈ Ioc ⌈lo⌉₊ (⌈lo * exp H⌉₊ - 1)
    · have hsub : ((Ioc ⌈lo⌉₊ (⌈lo * exp H⌉₊ - 1)).filter Nat.Prime).filter
          (fun ℓ => ¬ ℓ ≠ q) ⊆ {q} := by
        intro ℓ hℓ; simp only [mem_filter, ne_eq, not_not] at hℓ; simp [hℓ.2]
      refine le_trans (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) ?_
      rw [sum_singleton]
      have hqlo : lo < q := (mem_window hqin).1
      have : exp (3 / 20 * L) ≤ q := by
        have h := Real.exp_le_exp.2 hlo_big
        rw [Real.exp_log (by positivity)] at h
        rw [show 3 / 20 * L = 3 * L / 20 by ring]; linarith
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (exp_pos _) this
    · have : ((Ioc ⌈lo⌉₊ (⌈lo * exp H⌉₊ - 1)).filter Nat.Prime).filter
          (fun ℓ => ¬ ℓ ≠ q) = ∅ := by
        ext ℓ; simp only [mem_filter, ne_eq, not_not, notMem_empty, iff_false]
        rintro ⟨⟨h, _⟩, rfl⟩; exact hqin h
      rw [this, sum_empty]; exact (exp_pos _).le
  have hW : Real.log q / (20 * L) ≤ ∑ ℓ ∈ W, 1 / (ℓ : ℝ) := by
    have e1 : (H - 8) / (L / 3) ≥ Real.log q / (10 * L) := by
      rw [ge_iff_le, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have e2 : exp (-(3 / 20 * L)) ≤ Real.log q / (20 * L) := by
      rw [Real.exp_neg, le_div_iff₀ (by positivity)]
      have : 20 * L ≤ exp (3 / 20 * L) := hL2
      rw [inv_mul_le_iff₀ (exp_pos _)]
      nlinarith
    have e3 : Real.log q / (10 * L) - Real.log q / (20 * L) = Real.log q / (20 * L) := by
      field_simp; ring
    have hWeq : W = ((Ioc ⌈lo⌉₊ (⌈lo * exp H⌉₊ - 1)).filter
        (fun ℓ => ℓ.Prime ∧ ℓ ≠ q)) := rfl
    rw [hWeq]
    linarith
  have hfin : K ≤ (∏ ℓ ∈ Lg, (1 - 1 / (ℓ : ℝ))) / 2 * ∑ ℓ ∈ W, 1 / (ℓ : ℝ) := by
    have e : K = c0 / (50 * C0) / 2 * (Real.log q / (20 * L)) := by
      simp only [hKdef]; field_simp; ring
    rw [e]
    apply mul_le_mul (by linarith) hW (by positivity)
    have := prod_one_sub_pos Lg hLg
    linarith
  have : K * (1 - 20 * U / L) ≤ K := by
    have : 0 ≤ 20 * U / L := by positivity
    nlinarith
  linarith

/-- **The window probability bound.**  -/
theorem window_prob {c0 C0 : ℝ} (hc0 : 0 < c0) (hC0 : 0 < C0)
    (hprod : ∀ y : ℝ, 2 ≤ y → c0 / Real.log y ≤ ∏ p ∈ primesLe y, (1 - 1 / (p : ℝ)) ∧
      ∏ p ∈ primesLe y, (1 - 1 / (p : ℝ)) ≤ C0 / Real.log y)
    {N Y : ℝ} (hY : 0 < Y) (hL : 280 ≤ Real.log N)
    (hL2 : 20 * Real.log N ≤ exp (3 / 20 * Real.log N))
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q < p) (hYp : Y ^ 2 * p = N)
    (hp1 : Real.log N / 3 ≤ Real.log p) (hp2 : Real.log p ≤ Real.log N / 2)
    (hq14 : 14 ≤ Real.log q) {pr : ℕ → ℝ}
    (hpr : ∀ ℓ ∈ Nat.primesBelow p, 1 / (2 * (ℓ : ℝ)) ≤ pr ℓ ∧ pr ℓ ≤ 1 / (ℓ : ℝ)) :
    c0 / (4000 * C0) * Real.log q / Real.log N ≤
      Prob ((Nat.primesBelow p).erase q) pr Y - Prob ((Nat.primesBelow p).erase q) pr (Y / q) := by
  classical
  set L := Real.log N with hLdef
  set A' := (Nat.primesBelow p).erase q
  have hA' : ∀ x ∈ A', x.Prime := fun x hx => Nat.prime_of_mem_primesBelow (mem_of_mem_erase hx)
  have hLpos : 0 < L := by linarith
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  have hlogY : 2 * Real.log Y + Real.log p = L := by
    rw [hLdef, ← hYp, Real.log_mul (by positivity) hp0.ne', Real.log_pow]; push_cast; ring
  have hlY1 : L / 4 ≤ Real.log Y := by linarith
  have hlY2 : Real.log Y ≤ L / 3 := by linarith
  have hYlep : Y ≤ p := by
    rw [← Real.log_le_log_iff hY hp0]; linarith
  have hP : IsProb A' pr := by
    intro ℓ hℓ
    have hℓ' := mem_of_mem_erase hℓ
    have h1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast (hA' ℓ hℓ).one_lt.le
    have h0 : 0 ≤ 1 / (2 * (ℓ : ℝ)) := by positivity
    refine ⟨le_trans h0 (hpr ℓ hℓ').1, le_trans (hpr ℓ hℓ').2 ?_⟩
    rw [div_le_one (by linarith)]; exact h1
  -- the event as an expectation
  set f : Finset ℕ → ℝ := fun S => if Y / q ≤ dS S ∧ dS S < Y then 1 else 0 with hfdef
  have hdiff : Prob A' pr Y - Prob A' pr (Y / q) = Ex A' pr f := by
    have : Prob A' pr Y = Ex A' pr f + Prob A' pr (Y / q) := by
      unfold Prob; rw [← Ex_add]
      apply Ex_congr; intro S _
      have hd := dS_nonneg S
      simp only [hfdef]
      by_cases h1 : dS S < Y / q
      · have h2 : dS S < Y := lt_of_lt_of_le h1 (div_le_self hY.le hq1.le)
        have h3 : ¬ (Y / q ≤ dS S ∧ dS S < Y) := fun h => absurd h.1 (not_le.2 h1)
        rw [ite_eq_left h2, ite_eq_right h3, ite_eq_left h1]; ring
      · by_cases h2 : dS S < Y
        · have h3 : Y / q ≤ dS S ∧ dS S < Y := ⟨not_lt.1 h1, h2⟩
          rw [ite_eq_left h2, ite_eq_left h3, ite_eq_right h1]; ring
        · have h3 : ¬ (Y / q ≤ dS S ∧ dS S < Y) := fun h => h2 h.2
          rw [ite_eq_right h2, ite_eq_right h3, ite_eq_right h1]; ring
    linarith
  rw [hdiff]
  -- split into small and large primes
  set Z := exp (L / 100) with hZdef
  set Sm := A'.filter (fun ℓ : ℕ => (ℓ : ℝ) ≤ Z)
  set Lg := A'.filter (fun ℓ : ℕ => ¬ (ℓ : ℝ) ≤ Z)
  have hunion : A' = Sm ∪ Lg := (filter_union_filter_not_eq _ A').symm
  have hdisj : Disjoint Sm Lg := disjoint_filter_filter_not A' A' _
  rw [hunion, Ex_union hdisj]
  have hZ2 : 2 ≤ Z := by
    have := Real.add_one_le_exp (L / 100); linarith
  have hlZ : Real.log Z = L / 100 := Real.log_exp _
  set K := c0 / (2000 * C0) * Real.log q / L with hKdef
  have hK0 : 0 ≤ K := by
    have : 0 ≤ Real.log q := by linarith
    positivity
  have hLg : ∀ ℓ ∈ Lg, ℓ.Prime := fun ℓ hℓ => hA' ℓ (mem_filter.1 hℓ).1
  have hprLg : ∀ ℓ ∈ Lg, 1 / (2 * (ℓ : ℝ)) ≤ pr ℓ ∧ pr ℓ ≤ 1 / (ℓ : ℝ) :=
    fun ℓ hℓ => hpr ℓ (mem_of_mem_erase (mem_filter.1 hℓ).1)
  have hPLg : IsProb Lg pr := fun ℓ hℓ => hP ℓ (mem_filter.1 hℓ).1
  have hPSm : IsProb Sm pr := fun ℓ hℓ => hP ℓ (mem_filter.1 hℓ).1
  -- the product over the large primes
  have hbig : c0 / (50 * C0) ≤ ∏ ℓ ∈ Lg, (1 - 1 / (ℓ : ℝ)) := by
    have hZp : Z < p := by
      rw [← Real.log_lt_log_iff (by linarith) hp0, hlZ]; linarith
    have h1 := prod_big_ge hC0 hprod hZ2 hZp
    have h2 : ∏ x ∈ (Nat.primesBelow p).filter (fun x : ℕ => ¬ (x : ℝ) ≤ Z), (1 - 1 / (x : ℝ)) ≤
        ∏ ℓ ∈ Lg, (1 - 1 / (ℓ : ℝ)) := by
      apply prod_one_sub_anti
      · intro x hx
        obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
        exact mem_filter.2 ⟨mem_of_mem_erase hx1, hx2⟩
      · intro x hx; exact Nat.prime_of_mem_primesBelow (mem_filter.1 hx).1
    have h3 : c0 / (50 * C0) ≤ c0 * Real.log Z / (C0 * Real.log p) := by
      rw [hlZ, div_le_div_iff₀ (by positivity) (mul_pos hC0 (by linarith))]
      have : 0 ≤ c0 * C0 := by positivity
      nlinarith
    linarith
  -- the inner expectation
  have hinner : ∀ S ∈ Sm.powerset,
      K * (1 - 20 * (∑ ℓ ∈ S, Real.log ℓ) / L) ≤ Ex Lg pr (fun T => f (S ∪ T)) := fun S hS =>
    inner_bound hc0 hC0 hL hL2 hY hlY1 hlY2 hq hYlep hqp hp2 hq14
      (fun ℓ hℓ => hpr ℓ (mem_of_mem_erase hℓ)) hbig (mem_powerset.1 hS)
  -- Markov for the small primes
  have hEU : Ex Sm pr (fun S => ∑ ℓ ∈ S, Real.log ℓ) ≤ L / 100 + 2 := by
    rw [Ex_sum_mem]
    have h1 : ∑ ℓ ∈ Sm, pr ℓ * Real.log ℓ ≤ ∑ ℓ ∈ Sm, Real.log ℓ / ℓ := by
      apply sum_le_sum; intro ℓ hℓ
      have := (hpr ℓ (mem_of_mem_erase (mem_filter.1 hℓ).1)).2
      rw [div_eq_mul_one_div, mul_comm (Real.log ℓ)]
      exact mul_le_mul_of_nonneg_right this (Real.log_natCast_nonneg ℓ)
    have h2 : ∑ ℓ ∈ Sm, Real.log ℓ / ℓ ≤ ∑ ℓ ∈ primesLe Z, Real.log ℓ / ℓ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro ℓ hℓ
        obtain ⟨h1, h2⟩ := mem_filter.1 hℓ
        rw [mem_primesLe (by linarith)]
        exact ⟨hA' ℓ h1, h2⟩
      · intro ℓ _ _; exact div_nonneg (Real.log_natCast_nonneg ℓ) (Nat.cast_nonneg ℓ)
    have h3 := logSum_primesLe_le (by linarith : (1 : ℝ) ≤ Z)
    rw [hlZ] at h3
    linarith
  have hmain : Ex Sm pr (fun S => K * (1 - 20 * (∑ ℓ ∈ S, Real.log ℓ) / L)) ≤
      Ex Sm pr (fun S => Ex Lg pr (fun T => f (S ∪ T))) := Ex_mono hPSm hinner
  have hval : Ex Sm pr (fun S => K * (1 - 20 * (∑ ℓ ∈ S, Real.log ℓ) / L)) =
      K - 20 * K / L * Ex Sm pr (fun S => ∑ ℓ ∈ S, Real.log ℓ) := by
    have : (fun S : Finset ℕ => K * (1 - 20 * (∑ ℓ ∈ S, Real.log ℓ) / L)) =
        fun S : Finset ℕ => K + (-(20 * K / L)) * ∑ ℓ ∈ S, Real.log (ℓ : ℝ) := by
      funext S; field_simp; ring
    rw [this, Ex_add Sm pr (fun _ => K), Ex_const, Ex_smul]; ring
  have hK2 : K / 2 ≤ K - 20 * K / L * (L / 100 + 2) := by
    have e : K - 20 * K / L * (L / 100 + 2) = K * (4 / 5 - 40 / L) := by
      field_simp; ring
    rw [e]
    have : 40 / L ≤ 1 / 7 := by rw [div_le_iff₀ hLpos]; linarith
    nlinarith
  have hK3 : K - 20 * K / L * (L / 100 + 2) ≤
      K - 20 * K / L * Ex Sm pr (fun S => ∑ ℓ ∈ S, Real.log ℓ) := by
    have : 0 ≤ 20 * K / L := by positivity
    nlinarith
  have e : c0 / (4000 * C0) * Real.log q / L = K / 2 := by
    simp only [hKdef]; field_simp; ring
  rw [e]
  linarith

end ErdosRuzsaPrimeCovers
