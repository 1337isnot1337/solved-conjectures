import Conjectures.YanPengDisjointUnions.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Rounding by exchanges

Every step changes at most two coordinates, in opposite directions.  A functional that has a
linear upper bound along each such line can be rounded to a set without increasing it.
-/

open Finset

set_option linter.unusedSectionVars false

namespace YanPengDisjointUnions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An exchange direction. -/
def Dir (d : V → ℝ) : Prop :=
  ∃ i j, (∀ l, l ≠ i → l ≠ j → d l = 0) ∧ (i ≠ j → d i * d j ≤ 0)

def Cube (z : V → ℝ) : Prop := ∀ i, 0 ≤ z i ∧ z i ≤ 1

theorem Dir.neg {d : V → ℝ} (h : Dir d) : Dir (fun l => -d l) := by
  obtain ⟨i, j, h1, h2⟩ := h
  exact ⟨i, j, fun l hi hj => by simp [h1 l hi hj], fun hij => by linarith [h2 hij, neg_mul_neg (d i) (d j)]⟩

theorem prod_dir {d : V → ℝ} (hd : Dir d) {z : V → ℝ} (hz : ∀ i, 0 ≤ z i) (S : Finset V) (t : ℝ) :
    ∏ l ∈ S, (z l + t * d l) ≤ ∏ l ∈ S, z l + t * ∑ l ∈ S, d l * ∏ k ∈ S.erase l, z k := by
  obtain ⟨i, j, h1, h2⟩ := hd
  -- single active coordinate
  have single : ∀ a, (∀ l ∈ S, l ≠ a → d l = 0) →
      ∏ l ∈ S, (z l + t * d l) ≤ ∏ l ∈ S, z l + t * ∑ l ∈ S, d l * ∏ k ∈ S.erase l, z k := by
    intro a ha
    by_cases haS : a ∈ S
    · rw [← mul_prod_erase S _ haS, ← mul_prod_erase S z haS,
        sum_eq_single a (fun l hl hla => by rw [ha l hl hla, zero_mul]) (fun h => absurd haS h)]
      have : ∏ l ∈ S.erase a, (z l + t * d l) = ∏ l ∈ S.erase a, z l :=
        prod_congr rfl fun l hl => by
          rw [ha l (mem_of_mem_erase hl) (ne_of_mem_erase hl), mul_zero, add_zero]
      rw [this]; apply le_of_eq; ring
    · have h0 : ∀ l ∈ S, d l = 0 := fun l hl => ha l hl (fun h => haS (h ▸ hl))
      rw [sum_eq_zero (fun l hl => by rw [h0 l hl, zero_mul]), mul_zero, add_zero]
      exact le_of_eq (prod_congr rfl fun l hl => by rw [h0 l hl, mul_zero, add_zero])
  by_cases hij : i = j
  · exact single i fun l _ hl => h1 l hl (hij ▸ hl)
  by_cases hi : i ∈ S
  swap
  · exact single j fun l hl hlj => h1 l (fun h => hi (h ▸ hl)) hlj
  by_cases hj : j ∈ S
  swap
  · exact single i fun l hl hli => h1 l hli (fun h => hj (h ▸ hl))
  have hj' : j ∈ S.erase i := mem_erase.2 ⟨Ne.symm hij, hj⟩
  have hi' : i ∈ S.erase j := mem_erase.2 ⟨hij, hi⟩
  set P := ∏ l ∈ (S.erase i).erase j, z l
  have hP : 0 ≤ P := prod_nonneg fun l _ => hz l
  have e1 : ∏ l ∈ (S.erase i).erase j, (z l + t * d l) = P :=
    prod_congr rfl fun l hl => by
      rw [h1 l (ne_of_mem_erase (mem_of_mem_erase hl)) (ne_of_mem_erase hl), mul_zero, add_zero]
  have e2 : ∏ k ∈ S.erase i, z k = z j * P := (mul_prod_erase _ z hj').symm
  have e3 : ∏ k ∈ S.erase j, z k = z i * P := by
    rw [← mul_prod_erase _ z hi', erase_right_comm]
  have e4 : ∑ l ∈ S, d l * ∏ k ∈ S.erase l, z k = d i * (z j * P) + d j * (z i * P) := by
    rw [← add_sum_erase S _ hi, ← add_sum_erase _ _ hj', e2, e3,
      sum_eq_zero (fun l hl => by
        rw [h1 l (ne_of_mem_erase (mem_of_mem_erase hl)) (ne_of_mem_erase hl), zero_mul]), add_zero]
  rw [e4, ← mul_prod_erase S _ hi, ← mul_prod_erase _ _ hj', e1, ← mul_prod_erase S z hi, e2]
  have := mul_nonneg (mul_nonneg (neg_nonneg.2 (h2 hij)) (sq_nonneg t)) hP
  nlinarith

section Poly

variable {ι : Type*}

/-- A polynomial with square-free monomials. -/
def pol (E : Finset ι) (S : ι → Finset V) (c : ι → ℝ) (z : V → ℝ) : ℝ :=
  ∑ e ∈ E, c e * ∏ l ∈ S e, z l

/-- Its partial derivative. -/
def slope (E : Finset ι) (S : ι → Finset V) (c : ι → ℝ) (z : V → ℝ) (l : V) : ℝ :=
  ∑ e ∈ E.filter (fun e => l ∈ S e), c e * ∏ k ∈ (S e).erase l, z k

theorem pol_dir {E : Finset ι} {S : ι → Finset V} {c : ι → ℝ} (hc : ∀ e ∈ E, 0 ≤ c e)
    {d : V → ℝ} (hd : Dir d) {z : V → ℝ} (hz : ∀ i, 0 ≤ z i) (t : ℝ) :
    pol E S c (fun l => z l + t * d l) ≤ pol E S c z + t * ∑ l, d l * slope E S c z l := by
  have e : ∑ l, d l * slope E S c z l =
      ∑ e ∈ E, c e * ∑ l ∈ S e, d l * ∏ k ∈ (S e).erase l, z k := by
    unfold slope
    simp_rw [mul_sum, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [← sum_filter]
    have : univ.filter (fun l => l ∈ S e) = S e := by ext; simp
    rw [this]
    exact sum_congr rfl fun l _ => by ring
  rw [e]; unfold pol
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun e he => ?_
  have := mul_le_mul_of_nonneg_left (prod_dir hd hz (S e) t) (hc e he)
  linarith

theorem slope_nonneg {E : Finset ι} {S : ι → Finset V} {c : ι → ℝ} (hc : ∀ e ∈ E, 0 ≤ c e)
    {z : V → ℝ} (hz : ∀ i, 0 ≤ z i) (l : V) : 0 ≤ slope E S c z l :=
  sum_nonneg fun e he => mul_nonneg (hc e (mem_filter.1 he).1) (prod_nonneg fun k _ => hz k)

theorem pol_nonneg {E : Finset ι} {S : ι → Finset V} {c : ι → ℝ} (hc : ∀ e ∈ E, 0 ≤ c e)
    {z : V → ℝ} (hz : ∀ i, 0 ≤ z i) : 0 ≤ pol E S c z :=
  sum_nonneg fun e he => mul_nonneg (hc e he) (prod_nonneg fun k _ => hz k)

/-- The sum of the coefficients of the monomials containing `l`. -/
def coefAt (E : Finset ι) (S : ι → Finset V) (c : ι → ℝ) (l : V) : ℝ :=
  ∑ e ∈ E.filter (fun e => l ∈ S e), c e

theorem slope_le {E : Finset ι} {S : ι → Finset V} {c : ι → ℝ} (hc : ∀ e ∈ E, 0 ≤ c e)
    {z : V → ℝ} (hz : Cube z) (l : V) : slope E S c z l ≤ coefAt E S c l :=
  sum_le_sum fun e he => mul_le_of_le_one_right (hc e (mem_filter.1 he).1)
    (prod_le_one₀ (fun k _ => (hz k).1) (fun k _ => (hz k).2))

/-- Indicator of a set. -/
def ind (A : Finset V) (l : V) : ℝ := if l ∈ A then 1 else 0

theorem prod_ind (A S : Finset V) : ∏ l ∈ S, ind A l = if S ⊆ A then 1 else 0 := by
  unfold ind
  split_ifs with h
  · exact prod_eq_one fun l hl => by simp [h hl]
  · obtain ⟨l, hl, hA⟩ := not_subset.1 h
    exact prod_eq_zero hl (by simp [hA])

theorem pol_ind (E : Finset ι) (S : ι → Finset V) (c : ι → ℝ) (A : Finset V) :
    pol E S c (ind A) = ∑ e ∈ E.filter (fun e => S e ⊆ A), c e := by
  unfold pol
  rw [sum_filter]
  refine sum_congr rfl fun e _ => ?_
  rw [prod_ind]; split_ifs <;> simp

theorem sum_ind (f : V → ℝ) (A : Finset V) : ∑ l, f l * ind A l = ∑ l ∈ A, f l := by
  unfold ind; simp

end Poly

/-! ## Functionals with linear upper bounds along exchange lines -/

def Super (Φ : (V → ℝ) → ℝ) : Prop :=
  ∀ z, Cube z → ∀ d, Dir d → ∃ k, ∀ t, Cube (fun l => z l + t * d l) →
    Φ (fun l => z l + t * d l) ≤ Φ z + k * t

theorem Super.add {Φ Ψ : (V → ℝ) → ℝ} (h : Super Φ) (h' : Super Ψ) :
    Super (fun z => Φ z + Ψ z) := by
  intro z hz d hd
  obtain ⟨k, hk⟩ := h z hz d hd
  obtain ⟨k', hk'⟩ := h' z hz d hd
  exact ⟨k + k', fun t ht => by have := hk t ht; have := hk' t ht; dsimp only at *; linarith⟩

theorem Super.smul {Φ : (V → ℝ) → ℝ} (h : Super Φ) {a : ℝ} (ha : 0 ≤ a) :
    Super (fun z => a * Φ z) := by
  intro z hz d hd
  obtain ⟨k, hk⟩ := h z hz d hd
  exact ⟨a * k, fun t ht => by
    have := mul_le_mul_of_nonneg_left (hk t ht) ha; dsimp only at *; linarith⟩

theorem Super.linear (f : V → ℝ) : Super (fun z => ∑ l, f l * z l) := by
  intro z _ d _
  refine ⟨∑ l, f l * d l, fun t _ => le_of_eq ?_⟩
  dsimp only
  rw [sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun l _ => by ring

theorem Super.pol {ι : Type*} {E : Finset ι} {S : ι → Finset V} {c : ι → ℝ}
    (hc : ∀ e ∈ E, 0 ≤ c e) : Super (pol E S c) := fun z hz d hd =>
  ⟨∑ l, d l * slope E S c z l, fun t _ => by
    rw [mul_comm _ t]; exact pol_dir hc hd (fun i => (hz i).1) t⟩

theorem Super.compl {Φ : (V → ℝ) → ℝ} (h : Super Φ) : Super (fun z => Φ (fun l => 1 - z l)) := by
  intro z hz d hd
  have hz' : Cube (fun l => 1 - z l) := fun i => ⟨by linarith [(hz i).2], by linarith [(hz i).1]⟩
  obtain ⟨k, hk⟩ := h _ hz' _ hd.neg
  refine ⟨k, fun t ht => ?_⟩
  have e : (fun l => 1 - (z l + t * d l)) = fun l => 1 - z l + t * -d l := by funext l; ring
  dsimp only
  rw [e]
  apply hk t
  rw [← e]
  exact fun i => ⟨by linarith [(ht i).2], by linarith [(ht i).1]⟩

theorem dir_sq {d : V → ℝ} (hd : Dir d) (b : V → ℝ) :
    (∑ l, d l * b l) ^ 2 ≤ 2 * ∑ l, b l ^ 2 * d l ^ 2 := by
  obtain ⟨i, j, h1, -⟩ := hd
  have e : ∀ f : V → ℝ, (∀ l, d l = 0 → f l = 0) → ∑ l, f l = ∑ l ∈ {i, j}, f l := by
    intro f hf
    symm
    apply sum_subset (subset_univ _)
    intro l _ hl
    simp only [mem_insert, mem_singleton, not_or] at hl
    exact hf l (h1 l hl.1 hl.2)
  rw [e _ (fun l h => by rw [h, zero_mul]), e _ (fun l h => by rw [h]; ring)]
  by_cases hij : i = j
  · subst hij; simp only [mem_singleton, insert_eq_of_mem, sum_singleton]
    nlinarith [sq_nonneg (d i * b i)]
  · rw [sum_pair hij, sum_pair hij]
    nlinarith [sq_nonneg (d i * b i - d j * b j)]

/-- The variance term. -/
def varT (b z : V → ℝ) : ℝ := 2 * ∑ l, b l ^ 2 * (z l * (1 - z l))

theorem varT_dir (b z d : V → ℝ) (t : ℝ) : varT b (fun l => z l + t * d l) =
    varT b z + (2 * ∑ l, b l ^ 2 * d l * (1 - 2 * z l)) * t -
      (2 * ∑ l, b l ^ 2 * d l ^ 2) * t ^ 2 := by
  unfold varT
  have : ∑ l, b l ^ 2 * ((z l + t * d l) * (1 - (z l + t * d l))) =
      ∑ l, b l ^ 2 * (z l * (1 - z l)) + (∑ l, b l ^ 2 * d l * (1 - 2 * z l)) * t -
        (∑ l, b l ^ 2 * d l ^ 2) * t ^ 2 := by
    rw [sum_mul, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun l _ => by ring
  rw [this]; ring

theorem varT_nonneg (b : V → ℝ) {z : V → ℝ} (hz : Cube z) : 0 ≤ varT b z :=
  mul_nonneg zero_le_two (sum_nonneg fun l _ =>
    mul_nonneg (sq_nonneg _) (mul_nonneg (hz l).1 (by linarith [(hz l).2])))

theorem varT_ind (b : V → ℝ) (A : Finset V) : varT b (ind A) = 0 := by
  unfold varT ind
  rw [sum_eq_zero, mul_zero]
  intro l _; split_ifs <;> simp

/-- Squared deviation of a linear statistic, compensated by the variance term. -/
theorem Super.sqDev (b : V → ℝ) (a : ℝ) :
    Super (fun z => (∑ l, b l * z l - a) ^ 2 + varT b z) := by
  intro z hz d hd
  refine ⟨2 * (∑ l, b l * z l - a) * (∑ l, d l * b l) + 2 * ∑ l, b l ^ 2 * d l * (1 - 2 * z l),
    fun t _ => ?_⟩
  dsimp only
  rw [varT_dir]
  have e : ∑ l, b l * (z l + t * d l) = ∑ l, b l * z l + t * ∑ l, d l * b l := by
    rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun l _ => by ring
  rw [e]
  have := mul_le_mul_of_nonneg_right (dir_sq hd b) (sq_nonneg t)
  nlinarith

/-- One-sided squared excess of a polynomial, compensated by the variance term. -/
theorem Super.sqExcess {ι : Type*} {E : Finset ι} {S : ι → Finset V} {c : ι → ℝ}
    (hc : ∀ e ∈ E, 0 ≤ c e) (a : ℝ) :
    Super (fun z => max (YanPengDisjointUnions.pol E S c z - a) 0 ^ 2 + varT (coefAt E S c) z) := by
  intro z hz d hd
  set q := YanPengDisjointUnions.pol E S c z - a with hq
  set s := ∑ l, d l * slope E S c z l with hs
  refine ⟨2 * max q 0 * s + 2 * ∑ l, coefAt E S c l ^ 2 * d l * (1 - 2 * z l), fun t _ => ?_⟩
  dsimp only
  rw [varT_dir, ← hq]
  have h1 := pol_dir (S := S) hc hd (fun i => (hz i).1) t
  have h2 : max (YanPengDisjointUnions.pol E S c (fun l => z l + t * d l) - a) 0 ^ 2 ≤
      (max q 0 + t * s) ^ 2 := by
    rcases le_total (YanPengDisjointUnions.pol E S c (fun l => z l + t * d l) - a) 0 with h | h
    · rw [max_eq_right h, zero_pow two_ne_zero]; positivity
    · rw [max_eq_left h]
      apply pow_le_pow_left₀ h
      have := le_max_left q 0
      linarith
  have h3 : s ^ 2 ≤ 2 * ∑ l, coefAt E S c l ^ 2 * d l ^ 2 := by
    refine (dir_sq hd _).trans ?_
    have : ∀ l, slope E S c z l ^ 2 ≤ coefAt E S c l ^ 2 := fun l =>
      pow_le_pow_left₀ (slope_nonneg hc (fun i => (hz i).1) l) (slope_le hc hz l) 2
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun l _ => ?_) zero_le_two
    exact mul_le_mul_of_nonneg_right (this l) (sq_nonneg _)
  have := mul_le_mul_of_nonneg_right h3 (sq_nonneg t)
  nlinarith

/-! ## Random-type rounding, derandomized -/

noncomputable def frac (z : V → ℝ) : Finset V := univ.filter (fun i => 0 < z i ∧ z i < 1)

theorem ind_of_frac_empty {z : V → ℝ} (hz : Cube z) (h : frac z = ∅) :
    z = ind (univ.filter (fun i => z i = 1)) := by
  funext i
  have hi : i ∉ frac z := by rw [h]; exact notMem_empty i
  simp only [frac, mem_filter, mem_univ, true_and, not_and, not_lt] at hi
  unfold ind
  simp only [mem_filter, mem_univ, true_and]
  split_ifs with h1
  · exact h1
  · by_contra h2
    have h3 : 0 < z i := lt_of_le_of_ne (hz i).1 (Ne.symm h2)
    exact h1 (le_antisymm (hz i).2 (hi h3))

theorem round_exists {Φ : (V → ℝ) → ℝ} (hΦ : Super Φ) {c : V → ℝ} (hc : ∀ i, 0 ≤ c i) {K : ℝ}
    (hK : 0 < K) (hcK : ∀ i, c i ≤ K) : ∀ (n : ℕ) (z : V → ℝ), (frac z).card = n → Cube z →
      ∃ A : Finset V, Φ (ind A) ≤ Φ z ∧ |∑ i ∈ A, c i - ∑ i, c i * z i| < K := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro z hn hz
  by_cases h0 : frac z = ∅
  · refine ⟨univ.filter (fun i => z i = 1), ?_, ?_⟩
    · rw [← ind_of_frac_empty hz h0]
    · have : ∑ i, c i * z i = ∑ i ∈ univ.filter (fun i => z i = 1), c i := by
        conv_lhs => rw [ind_of_frac_empty hz h0]
        exact sum_ind c _
      rw [this, sub_self, abs_zero]; exact hK
  obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.2 h0
  have hi' := (mem_filter.1 hi).2
  -- a single step that settles coordinate `i` and nothing else
  have single : ∃ z', Cube z' ∧ (frac z') = (frac z).erase i ∧ Φ z' ≤ Φ z ∧
      ∃ x, |x| < 1 ∧ ∑ l, c l * z' l = ∑ l, c l * z l + c i * x := by
    set d : V → ℝ := fun l => if l = i then 1 else 0 with hd
    have hdir : Dir d := ⟨i, i, fun l hl _ => by simp [hd, hl], fun h => absurd rfl h⟩
    obtain ⟨k, hk⟩ := hΦ z hz d hdir
    have step : ∀ t, (z i + t = 0 ∨ z i + t = 1) → k * t ≤ 0 → |t| < 1 →
        ∃ z', Cube z' ∧ (frac z') = (frac z).erase i ∧ Φ z' ≤ Φ z ∧
          ∃ x, |x| < 1 ∧ ∑ l, c l * z' l = ∑ l, c l * z l + c i * x := by
      intro t ht hkt ht1
      have hzi : z i + t * d i = z i + t := by simp [hd]
      have hzl : ∀ l, l ≠ i → z l + t * d l = z l := fun l hl => by simp [hd, hl]
      have hcube : Cube (fun l => z l + t * d l) := by
        intro l
        by_cases hl : l = i
        · subst hl; dsimp only; rw [hzi]; rcases ht with h | h <;> rw [h] <;> norm_num
        · dsimp only; rw [hzl l hl]; exact hz l
      refine ⟨_, hcube, ?_, (hk t hcube).trans (by linarith), t, ht1, ?_⟩
      · ext l
        simp only [frac, mem_filter, mem_univ, true_and, mem_erase]
        by_cases hl : l = i
        · subst hl; rw [hzi]; rcases ht with h | h <;> rw [h] <;> simp
        · rw [hzl l hl]; simp [hl]
      · have : ∑ l, c l * (z l + t * d l) = ∑ l, c l * z l + ∑ l, c l * (t * d l) := by
          rw [← sum_add_distrib]; exact sum_congr rfl fun l _ => by ring
        rw [this]; congr 1
        simp [hd]
    rcases le_total k 0 with h | h
    · exact step (1 - z i) (Or.inr (by ring)) (mul_nonpos_of_nonpos_of_nonneg h (by linarith))
        (by rw [abs_lt]; constructor <;> linarith)
    · exact step (-z i) (Or.inl (by ring)) (mul_nonpos_of_nonneg_of_nonpos h (by linarith))
        (by rw [abs_lt]; constructor <;> linarith)
  by_cases h1 : (frac z).erase i = ∅ ∨ c i = 0
  · obtain ⟨z', hz', hf, hΦ', x, hx, hsum⟩ := single
    rcases h1 with h1 | h1
    · rw [h1] at hf
      refine ⟨univ.filter (fun i => z' i = 1), ?_, ?_⟩
      · rw [← ind_of_frac_empty hz' hf]; exact hΦ'
      · have : ∑ i, c i * z' i = ∑ i ∈ univ.filter (fun i => z' i = 1), c i := by
          conv_lhs => rw [ind_of_frac_empty hz' hf]
          exact sum_ind c _
        rw [← this, hsum, add_sub_cancel_left, abs_mul, abs_of_nonneg (hc i)]
        calc c i * |x| ≤ K * |x| := by gcongr; exact hcK i
          _ < K * 1 := by gcongr
          _ = K := mul_one K
    · have hlt : (frac z').card < n := by
        rw [hf, ← hn]; exact card_erase_lt_of_mem hi
      obtain ⟨A, hA1, hA2⟩ := ih _ hlt z' rfl hz'
      refine ⟨A, hA1.trans hΦ', ?_⟩
      rw [hsum, h1, zero_mul, add_zero] at hA2
      exact hA2
  push Not at h1
  obtain ⟨⟨j, hj⟩, hci⟩ := h1
  by_cases hcj : c j = 0
  · -- symmetric single step at `j`
    have hj' := (mem_filter.1 (mem_of_mem_erase hj)).2
    set d : V → ℝ := fun l => if l = j then 1 else 0 with hd
    have hdir : Dir d := ⟨j, j, fun l hl _ => by simp [hd, hl], fun h => absurd rfl h⟩
    obtain ⟨k, hk⟩ := hΦ z hz d hdir
    obtain ⟨t, ht, hkt⟩ : ∃ t, (z j + t = 0 ∨ z j + t = 1) ∧ k * t ≤ 0 := by
      rcases le_total k 0 with h | h
      · exact ⟨1 - z j, Or.inr (by ring), mul_nonpos_of_nonpos_of_nonneg h (by linarith)⟩
      · exact ⟨-z j, Or.inl (by ring), mul_nonpos_of_nonneg_of_nonpos h (by linarith)⟩
    have hzi : z j + t * d j = z j + t := by simp [hd]
    have hzl : ∀ l, l ≠ j → z l + t * d l = z l := fun l hl => by simp [hd, hl]
    have hcube : Cube (fun l => z l + t * d l) := by
      intro l
      by_cases hl : l = j
      · subst hl; dsimp only; rw [hzi]; rcases ht with h | h <;> rw [h] <;> norm_num
      · dsimp only; rw [hzl l hl]; exact hz l
    have hf : frac (fun l => z l + t * d l) = (frac z).erase j := by
      ext l
      simp only [frac, mem_filter, mem_univ, true_and, mem_erase]
      by_cases hl : l = j
      · subst hl; rw [hzi]; rcases ht with h | h <;> rw [h] <;> simp
      · rw [hzl l hl]; simp [hl]
    have hlt : (frac (fun l => z l + t * d l)).card < n := by
      rw [hf, ← hn]; exact card_erase_lt_of_mem (mem_of_mem_erase hj)
    obtain ⟨A, hA1, hA2⟩ := ih _ hlt _ rfl hcube
    refine ⟨A, hA1.trans ((hk t hcube).trans (by linarith)), ?_⟩
    have : ∑ l, c l * (z l + t * d l) = ∑ l, c l * z l := by
      refine sum_congr rfl fun l _ => ?_
      by_cases hl : l = j
      · subst hl; rw [hcj, zero_mul, zero_mul]
      · rw [hzl l hl]
    rwa [this] at hA2
  -- exchange step
  have hij : i ≠ j := (ne_of_mem_erase hj).symm
  have hj' := (mem_filter.1 (mem_of_mem_erase hj)).2
  have hci' : 0 < c i := lt_of_le_of_ne (hc i) (Ne.symm hci)
  have hcj' : 0 < c j := lt_of_le_of_ne (hc j) (Ne.symm hcj)
  -- the same argument for both signs
  have exch : ∀ a b : V, a ≠ b → a ∈ frac z → b ∈ frac z → 0 < c a → 0 < c b → ∀ k,
      (∀ t, Cube (fun l => z l + t * (if l = a then 1 / c a else if l = b then -(1 / c b) else 0)) →
        Φ (fun l => z l + t * (if l = a then 1 / c a else if l = b then -(1 / c b) else 0)) ≤
          Φ z + k * t) → k ≤ 0 →
      ∃ A : Finset V, Φ (ind A) ≤ Φ z ∧ |∑ i ∈ A, c i - ∑ i, c i * z i| < K := by
    intro a b hab ha hb hca hcb k hk hk0
    have ha' := (mem_filter.1 ha).2
    have hb' := (mem_filter.1 hb).2
    set d : V → ℝ := fun l => if l = a then 1 / c a else if l = b then -(1 / c b) else 0 with hd
    have hda : d a = 1 / c a := by simp [hd]
    have hdb : d b = -(1 / c b) := by simp [hd, hab.symm]
    have hdl : ∀ l, l ≠ a → l ≠ b → d l = 0 := fun l h1 h2 => by simp [hd, h1, h2]
    set t := min (c a * (1 - z a)) (c b * z b) with ht
    have ht0 : 0 < t := lt_min (mul_pos hca (by linarith)) (mul_pos hcb hb'.1)
    have hta : t * (1 / c a) ≤ 1 - z a := by
      rw [mul_one_div, div_le_iff₀ hca]; linarith [min_le_left (c a * (1 - z a)) (c b * z b)]
    have htb : t * (1 / c b) ≤ z b := by
      rw [mul_one_div, div_le_iff₀ hcb]; linarith [min_le_right (c a * (1 - z a)) (c b * z b)]
    have hpa : 0 < t * (1 / c a) := by positivity
    have hpb : 0 < t * (1 / c b) := by positivity
    have hza : z a + t * d a = z a + t * (1 / c a) := by rw [hda]
    have hzb : z b + t * d b = z b - t * (1 / c b) := by rw [hdb]; ring
    have hzl : ∀ l, l ≠ a → l ≠ b → z l + t * d l = z l := fun l h1 h2 => by rw [hdl l h1 h2]; ring
    have hcube : Cube (fun l => z l + t * d l) := by
      intro l
      dsimp only
      by_cases h1 : l = a
      · subst h1; rw [hza]; constructor <;> linarith
      by_cases h2 : l = b
      · subst h2; rw [hzb]; constructor <;> linarith
      rw [hzl l h1 h2]; exact hz l
    have hsub : frac (fun l => z l + t * d l) ⊂ frac z := by
      rw [Finset.ssubset_iff_subset_ne]
      constructor
      · intro l hl
        by_cases h1 : l = a
        · rw [h1]; exact ha
        by_cases h2 : l = b
        · rw [h2]; exact hb
        simp only [frac, mem_filter, mem_univ, true_and] at hl ⊢
        rwa [hzl l h1 h2] at hl
      · intro heq
        rcases min_choice (c a * (1 - z a)) (c b * z b) with h | h
        · have : a ∈ frac (fun l => z l + t * d l) := heq ▸ ha
          simp only [frac, mem_filter, mem_univ, true_and] at this
          rw [hza, ht, h] at this
          have e : c a * (1 - z a) * (1 / c a) = 1 - z a := by field_simp
          rw [e] at this; linarith [this.2]
        · have : b ∈ frac (fun l => z l + t * d l) := heq ▸ hb
          simp only [frac, mem_filter, mem_univ, true_and] at this
          rw [hzb, ht, h] at this
          have e : c b * z b * (1 / c b) = z b := by field_simp
          rw [e] at this; linarith [this.1]
    have hlt : (frac (fun l => z l + t * d l)).card < n := by rw [← hn]; exact card_lt_card hsub
    obtain ⟨A, hA1, hA2⟩ := ih _ hlt _ rfl hcube
    refine ⟨A, hA1.trans ((hk t hcube).trans (by nlinarith)), ?_⟩
    have : ∑ l, c l * (z l + t * d l) = ∑ l, c l * z l := by
      have e1 : ∑ l, c l * (z l + t * d l) = ∑ l, c l * z l + t * ∑ l, c l * d l := by
        rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun l _ => by ring
      have e2 : ∑ l, c l * d l = 0 := by
        rw [← sum_subset (subset_univ {a, b}) (fun l _ hl => by
          simp only [mem_insert, mem_singleton, not_or] at hl
          rw [hdl l hl.1 hl.2, mul_zero]), sum_pair hab, hda, hdb]
        field_simp; ring
      rw [e1, e2, mul_zero, add_zero]
    rwa [this] at hA2
  have hdir : Dir (fun l => if l = i then 1 / c i else if l = j then -(1 / c j) else 0) := by
    refine ⟨i, j, fun l h1 h2 => by simp [h1, h2], fun _ => ?_⟩
    simp only [↓reduceIte, hij.symm]
    have : 0 < 1 / c i * (1 / c j) := by positivity
    linarith
  obtain ⟨k, hk⟩ := hΦ z hz _ hdir
  rcases le_total k 0 with h | h
  · exact exch i j hij hi (mem_of_mem_erase hj) hci' hcj' k hk h
  · refine exch j i hij.symm (mem_of_mem_erase hj) hi hcj' hci' (-k) ?_ (by linarith)
    intro t ht
    have e : (fun l => z l + t * (if l = j then 1 / c j else if l = i then -(1 / c i) else 0)) =
        fun l => z l + (-t) * (if l = i then 1 / c i else if l = j then -(1 / c j) else 0) := by
      funext l
      by_cases h1 : l = i
      · subst h1; simp [hij]
      · by_cases h2 : l = j
        · subst h2; simp [h1]
        · simp [h1, h2]
    rw [e] at ht ⊢
    have := hk (-t) ht
    linarith

end YanPengDisjointUnions
