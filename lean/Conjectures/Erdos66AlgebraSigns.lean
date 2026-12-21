module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/AlgebraSigns.lean
-- Import paths adapted for the shared package.

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
Section 4.1. We average over the finite set of all sign strings. Flipping
one endpoint of an off-diagonal pair preserves every other pair at that sum.
This gives an exact exponential moment before the simultaneous estimate.
-/

@[expose] public section

open Finset Real

namespace Erdos66

def indexPairs (m h : ℕ) : Finset (Fin m × Fin m) :=
  univ.filter fun q ↦ q.1.val + q.2.val = h

@[simp] theorem mem_indexPairs {m h : ℕ} {q : Fin m × Fin m} :
    q ∈ indexPairs m h ↔ q.1.val + q.2.val = h := by
  simp [indexPairs]

namespace Signs

variable {m h : ℕ}

def upper (m h : ℕ) := (indexPairs m h).filter fun q ↦ q.1 < q.2

@[simp] theorem mem_upper {q : Fin m × Fin m} :
    q ∈ upper m h ↔ q.1.val + q.2.val = h ∧ q.1 < q.2 := by
  simp [upper]

theorem upper_card (m h : ℕ) : 2 * (upper m h).card ≤ m := by
  let s := upper m h
  have hf : Set.InjOn Prod.fst (s : Set (Fin m × Fin m)) := by
    intro x hx y hy e
    obtain ⟨ex, _⟩ := mem_upper.mp hx
    obtain ⟨ey, _⟩ := mem_upper.mp hy
    exact Prod.ext e (Fin.ext (by omega))
  have hg : Set.InjOn Prod.snd (s : Set (Fin m × Fin m)) := by
    intro x hx y hy e
    obtain ⟨ex, _⟩ := mem_upper.mp hx
    obtain ⟨ey, _⟩ := mem_upper.mp hy
    exact Prod.ext (Fin.ext (by omega)) e
  have dis : Disjoint (s.image Prod.fst) (s.image Prod.snd) := by
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨y, hy, e⟩ := mem_image.mp hb
    obtain ⟨ex, lx⟩ := mem_upper.mp hx
    obtain ⟨ey, ly⟩ := mem_upper.mp hy
    omega
  have hle := card_le_univ (s.image Prod.fst ∪ s.image Prod.snd)
  rw [card_union_of_disjoint dis, card_image_of_injOn hf, card_image_of_injOn hg,
    Fintype.card_fin] at hle
  rw [two_mul]
  exact hle

def sign (ω : Fin m → Bool) (i : Fin m) : ℤ := if ω i then 1 else -1

theorem sign_cases (ω : Fin m → Bool) (i : Fin m) : sign ω i = 1 ∨ sign ω i = -1 := by
  unfold sign
  split <;> simp

def flipAt (i : Fin m) : (Fin m → Bool) ≃ (Fin m → Bool) where
  toFun ω j := if j = i then !(ω j) else ω j
  invFun ω j := if j = i then !(ω j) else ω j
  left_inv ω := by funext j; by_cases e : j = i <;> simp [e]
  right_inv ω := by funext j; by_cases e : j = i <;> simp [e]

theorem sign_flip_same (i : Fin m) (ω : Fin m → Bool) :
    sign (flipAt i ω) i = -sign ω i := by
  cases e : ω i <;> simp [flipAt, sign, e]

theorem sign_flip_other {i j : Fin m} (h : j ≠ i) (ω : Fin m → Bool) :
    sign (flipAt i ω) j = sign ω j := by simp [flipAt, sign, h]

def term (ω : Fin m → Bool) (q : Fin m × Fin m) : ℝ :=
  (sign ω q.1 : ℝ) * (sign ω q.2 : ℝ)

theorem term_cases (ω : Fin m → Bool) (q : Fin m × Fin m) :
    term ω q = 1 ∨ term ω q = -1 := by
  rcases sign_cases ω q.1 with hx | hx <;>
    rcases sign_cases ω q.2 with hy | hy <;> simp [term, hx, hy]

theorem flip_other_term {x y : Fin m × Fin m} (hx : x ∈ upper m h)
    (hy : y ∈ upper m h) (hne : y ≠ x) (ω : Fin m → Bool) :
    term (flipAt x.1 ω) y = term ω y := by
  obtain ⟨ex, lx⟩ := mem_upper.mp hx
  obtain ⟨ey, ly⟩ := mem_upper.mp hy
  have h₁ : y.1 ≠ x.1 := fun e ↦ hne (Prod.ext e (Fin.ext (by omega)))
  have h₂ : y.2 ≠ x.1 := by omega
  unfold term
  rw [sign_flip_other h₁, sign_flip_other h₂]

theorem paired_exp {u : ℝ} (hu : u = 1 ∨ u = -1) (t q : ℝ) :
    exp (t * (u + q)) + exp (t * (-u + q)) = 2 * cosh t * exp (t * q) := by
  rw [mul_add, mul_add, exp_add, exp_add, cosh_eq]
  rcases hu with rfl | rfl <;> simp only [neg_neg, mul_one, mul_neg] <;> ring

theorem moment (t : ℝ) (s : Finset (Fin m × Fin m)) (hs : s ⊆ upper m h) :
    (∑ ω : Fin m → Bool, exp (t * ∑ q ∈ s, term ω q)) =
      Fintype.card (Fin m → Bool) * (cosh t) ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    have hx : x ∈ upper m h := hs (mem_insert_self _ _)
    have hs' := (insert_subset_iff.mp hs).2
    let f := fun ω : Fin m → Bool ↦ exp (t * ∑ q ∈ insert x s, term ω q)
    let g := fun ω : Fin m → Bool ↦ exp (t * ∑ q ∈ s, term ω q)
    have hf (ω : Fin m → Bool) : f ω + f (flipAt x.1 ω) = 2 * cosh t * g ω := by
      have he : term (flipAt x.1 ω) x = -term ω x := by
        unfold term
        rw [sign_flip_same, sign_flip_other (mem_upper.mp hx).2.ne', Int.cast_neg, neg_mul]
      have hg : (∑ q ∈ s, term (flipAt x.1 ω) q) = ∑ q ∈ s, term ω q :=
        sum_congr rfl fun q hq ↦ flip_other_term hx (hs' hq) (ne_of_mem_of_not_mem hq hxs) ω
      unfold f g
      rw [sum_insert hxs, sum_insert hxs, he, hg]
      exact paired_exp (term_cases ω x) _ _
    have ht := sum_congr (s₁ := univ) rfl (fun ω _ ↦ hf ω)
    rw [sum_add_distrib, Equiv.sum_comp (flipAt x.1) f, ← mul_sum] at ht
    unfold g at ht
    rw [ih hs'] at ht
    rw [card_insert_of_notMem hxs, pow_succ]
    change (∑ ω, f ω) = _
    linarith only [ht]

theorem ordered_sum (ω : Fin m → Bool) (h : ℕ) :
    (∑ q ∈ indexPairs m h, term ω q) =
      2 * (∑ q ∈ upper m h, term ω q) +
        (((indexPairs m h).filter fun q ↦ q.1 = q.2).card : ℝ) := by
  let s := indexPairs m h
  let lower := s.filter fun q ↦ q.2 < q.1
  let diag := s.filter fun q ↦ q.1 = q.2
  have hlower : (∑ q ∈ lower, term ω q) = ∑ q ∈ upper m h, term ω q := by
    refine sum_bij' (fun q _ ↦ q.swap) (fun q _ ↦ q.swap) ?_ ?_ ?_ ?_ ?_
    · intro q hq
      obtain ⟨e, l⟩ := mem_filter.mp hq
      exact mem_upper.mpr ⟨(Nat.add_comm _ _).trans (mem_indexPairs.mp e), l⟩
    · intro q hq
      obtain ⟨e, l⟩ := mem_upper.mp hq
      exact mem_filter.mpr ⟨mem_indexPairs.mpr ((Nat.add_comm _ _).trans e), l⟩
    · intro q _; rfl
    · intro q _; rfl
    · intro q _; exact mul_comm _ _
  have hdiag : (∑ q ∈ diag, term ω q) = (diag.card : ℝ) := by
    calc
      _ = ∑ _ ∈ diag, (1 : ℝ) := by
        refine sum_congr rfl fun q hq ↦ ?_
        have e : q.1 = q.2 := (mem_filter.mp hq).2
        rcases sign_cases ω q.2 with he | he <;> simp [term, e, he]
      _ = _ := by simp
  have hdecomp : s = (upper m h ∪ lower) ∪ diag := by
    ext q
    simp only [s, lower, diag, mem_upper, mem_indexPairs, mem_filter, mem_union]
    omega
  have hd₁ : Disjoint (upper m h) lower := by
    apply disjoint_left.mpr
    intro q hq hl
    exact (mem_upper.mp hq).2.not_ge (mem_filter.mp hl).2.le
  have hd₂ : Disjoint (upper m h ∪ lower) diag := by
    apply disjoint_left.mpr
    intro q hq hqd
    have e : q.1 = q.2 := (mem_filter.mp hqd).2
    rcases mem_union.mp hq with hu | hl
    · exact (mem_upper.mp hu).2.ne e
    · exact (mem_filter.mp hl).2.ne e.symm
  change (∑ q ∈ s, term ω q) = _ + (diag.card : ℝ)
  rw [hdecomp, sum_union hd₂, sum_union hd₁, hdiag, hlower, two_mul]

theorem diag_card (m h : ℕ) :
    ((indexPairs m h).filter fun q ↦ q.1 = q.2).card ≤ 1 := by
  refine card_le_one.mpr fun x hx y hy ↦ ?_
  simp only [mem_filter, mem_indexPairs] at hx hy
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private theorem cosh_power_bound (m n : ℕ) (hm : (1 : ℝ) < m) (hn : 2 * n ≤ m)
    (t : ℝ) (ht : t ^ 2 * (m : ℝ) = 16 * log m) :
    (cosh t) ^ n ≤ (m : ℝ) ^ 4 := by
  have hm0 : (0 : ℝ) < m := zero_lt_one.trans hm
  have hn' : 2 * (n : ℝ) ≤ m := by exact_mod_cast hn
  calc
    _ ≤ (exp (t ^ 2 / 2)) ^ n :=
      pow_le_pow_left₀ (cosh_pos _).le (cosh_le_exp_half_sq t) n
    _ = exp ((n : ℝ) * (t ^ 2 / 2)) := (exp_nat_mul _ _).symm
    _ ≤ exp ((4 : ℕ) * log m) := by
      apply exp_le_exp.mpr
      norm_num
      nlinarith only [ht, mul_le_mul_of_nonneg_right hn' (sq_nonneg t)]
    _ = _ := by rw [exp_nat_mul, exp_log hm0]

private theorem exists_small_exponential_sum (hm : 2 ≤ m) (t : ℝ)
    (ht : t ^ 2 * (m : ℝ) = 16 * log m) :
    ∃ ω : Fin m → Bool, ∀ h < 2 * m,
      exp (t * ∑ q ∈ upper m h, term ω q) + exp (-t * ∑ q ∈ upper m h, term ω q)
        < (m : ℝ) ^ 8 := by
  let G := fun (ω : Fin m → Bool) (h : ℕ) ↦
    exp (t * ∑ q ∈ upper m h, term ω q) + exp (-t * ∑ q ∈ upper m h, term ω q)
  let N := (Fintype.card (Fin m → Bool) : ℝ)
  have hN : 0 < N := by unfold N; positivity
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) < m := by linarith
  have h₁ (h : ℕ) : (∑ ω, G ω h) ≤ N * (m : ℝ) ^ 4 + N * (m : ℝ) ^ 4 := by
    unfold G
    rw [sum_add_distrib, moment _ _ (Subset.refl (upper m h)),
      moment _ _ (Subset.refl (upper m h)), cosh_neg]
    have hle := mul_le_mul_of_nonneg_left (cosh_power_bound m _ hm1 (upper_card m h) t ht) hN.le
    exact add_le_add hle hle
  have h₃ : (4 : ℝ) < (m : ℝ) ^ 3 :=
    lt_of_lt_of_le (by norm_num : (4 : ℝ) < 2 ^ 3) (pow_le_pow_left₀ (by norm_num) hm' 3)
  have hs : (∑ ω, ∑ h ∈ range (2 * m), G ω h) < ∑ _ : Fin m → Bool, (m : ℝ) ^ 8 := by
    rw [sum_comm]
    refine lt_of_le_of_lt (sum_le_sum fun h _ ↦ h₁ h) ?_
    rw [sum_const, sum_const, card_univ, card_range, nsmul_eq_mul, nsmul_eq_mul,
      Nat.cast_mul, Nat.cast_ofNat]
    change 2 * (m : ℝ) * (N * _ + N * _) < N * _
    have hp : 0 < N * (m : ℝ) ^ 5 := by positivity
    linarith only [mul_lt_mul_of_pos_left h₃ hp]
  obtain ⟨ω, _, hω⟩ := exists_lt_of_sum_lt hs
  refine ⟨ω, fun h hh ↦ lt_of_le_of_lt ?_ hω⟩
  exact single_le_sum (f := G ω) (fun _ _ ↦ add_nonneg (exp_pos _).le (exp_pos _).le)
    (mem_range.mpr hh)

theorem exists_small_upper (hm : 2 ≤ m) :
    ∃ ω : Fin m → Bool, ∀ h < 2 * m,
      |∑ q ∈ upper m h, term ω q| < 2 * √((m : ℝ) * log m) := by
  have hm' : (1 : ℝ) < m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := zero_lt_one.trans hm'
  have hl := log_pos hm'
  let t : ℝ := 4 * √(log m) / √m
  have ht : 0 < t := by unfold t; positivity
  have ht₂ : t ^ 2 * (m : ℝ) = 16 * log m := by
    unfold t
    rw [div_pow, mul_pow, sq_sqrt hl.le, sq_sqrt hm0.le, div_mul_cancel₀ _ hm0.ne']
    norm_num
  have hnorm : exp (t * (2 * √((m : ℝ) * log m))) = (m : ℝ) ^ 8 := by
    have h : t * (2 * √((m : ℝ) * log m)) = (8 : ℕ) * log m := by
      unfold t
      rw [sqrt_mul hm0.le]
      field_simp
      rw [sq_sqrt hl.le]
      norm_num
      ring
    rw [h, exp_nat_mul, exp_log hm0]
  obtain ⟨ω, hω⟩ := exists_small_exponential_sum hm t ht₂
  refine ⟨ω, fun h hh ↦ ?_⟩
  specialize hω h hh
  rw [← hnorm, neg_mul, ← mul_neg] at hω
  have hp := exp_lt_exp.mp (lt_of_lt_of_le (lt_add_of_pos_right _ (exp_pos _)) hω.le)
  have hn := exp_lt_exp.mp (lt_of_lt_of_le (lt_add_of_pos_left _ (exp_pos _)) hω.le)
  exact abs_lt.mpr ⟨neg_lt.mp ((mul_lt_mul_iff_right₀ ht).mp hn),
    (mul_lt_mul_iff_right₀ ht).mp hp⟩

end Signs

/-- One fixed sign vector controls all ordinary integer sums, including the diagonal. -/
theorem exists_balanced_signs {m : ℕ} (hm : 2 ≤ m) :
    ∃ ε : Fin m → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ h : ℕ, |((∑ q ∈ indexPairs m h, ε q.1 * ε q.2 : ℤ) : ℝ)| ≤
        1 + 4 * √((m : ℝ) * log m) := by
  obtain ⟨ω, hω⟩ := Signs.exists_small_upper hm
  refine ⟨Signs.sign ω, Signs.sign_cases ω, fun h ↦ ?_⟩
  by_cases hh : h < 2 * m
  · push_cast
    change |∑ q ∈ indexPairs m h, Signs.term ω q| ≤ _
    rw [Signs.ordered_sum]
    have hd : (((indexPairs m h).filter fun q ↦ q.1 = q.2).card : ℝ) ≤ 1 := by
      exact_mod_cast Signs.diag_card m h
    have hdn : (0 : ℝ) ≤ ((indexPairs m h).filter fun q ↦ q.1 = q.2).card :=
      Nat.cast_nonneg _
    obtain ⟨hl, hu⟩ := abs_lt.mp (hω h hh)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have he : indexPairs m h = ∅ := by
      ext q
      simp only [mem_indexPairs, notMem_empty, iff_false]
      omega
    rw [he, sum_empty, Int.cast_zero, abs_zero]
    positivity

end Erdos66
