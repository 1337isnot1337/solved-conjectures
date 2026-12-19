import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field

/-!
# Hamming weights over a finite field

Counting lemmas on `Fin n → F` used by the Ge–Lê formalization: the exact law of the
Hamming weight, a `q^n/√n` bound for every atom, monotonicity of the quantile radius and a
Hoeffding bound for the change of weight under a sparse shift.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace GeLeEssentialComponents

open Finset

section Central

/-- `C(2k,k)² (2k+1) ≤ 16^k`. -/
theorem centralBinom_sq_mul_le (k : ℕ) : k.centralBinom ^ 2 * (2 * k + 1) ≤ 16 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.succ_mul_centralBinom_succ k
    have h2 : ((k + 1) * (k + 1).centralBinom) ^ 2 * (2 * (k + 1) + 1)
        ≤ ((k + 1) ^ 2) * 16 ^ (k + 1) := by
      rw [h]
      have : (2 * (2 * k + 1) * k.centralBinom) ^ 2 * (2 * (k + 1) + 1)
          = 4 * (2 * k + 1) * (2 * k + 3) * (k.centralBinom ^ 2 * (2 * k + 1)) := by ring
      rw [this]
      calc 4 * (2 * k + 1) * (2 * k + 3) * (k.centralBinom ^ 2 * (2 * k + 1))
          ≤ 4 * (2 * k + 1) * (2 * k + 3) * 16 ^ k := Nat.mul_le_mul_left _ ih
        _ ≤ (k + 1) ^ 2 * 16 ^ (k + 1) := by
          rw [pow_succ 16 k]; nlinarith [Nat.zero_le (16 ^ k), pow_pos (by norm_num : (0:ℕ) < 16) k]
    have hpos : 0 < (k + 1) ^ 2 := by positivity
    have : (k + 1) ^ 2 * ((k + 1).centralBinom ^ 2 * (2 * (k + 1) + 1))
        ≤ (k + 1) ^ 2 * 16 ^ (k + 1) := by
      calc _ = ((k + 1) * (k + 1).centralBinom) ^ 2 * (2 * (k + 1) + 1) := by ring
        _ ≤ _ := h2
    exact Nat.le_of_mul_le_mul_left this hpos

/-- Every binomial coefficient satisfies `C(m,j)² (m+1) ≤ 4^m`. -/
theorem choose_sq_mul_le (m j : ℕ) : m.choose j ^ 2 * (m + 1) ≤ 4 ^ m := by
  have hmid : m.choose j ≤ m.choose (m / 2) := Nat.choose_le_middle j m
  have key : m.choose (m / 2) ^ 2 * (m + 1) ≤ 4 ^ m := by
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · have h1 : 2 * k / 2 = k := by omega
      rw [h1, ← Nat.centralBinom_eq_two_mul_choose, pow_mul]
      simpa using centralBinom_sq_mul_le k
    · have h1 : (2 * k + 1) / 2 = k := by omega
      rw [h1]
      have hc : (k + 1).centralBinom = 2 * (2 * k + 1).choose k := by
        rw [Nat.centralBinom_eq_two_mul_choose]
        have : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
        rw [this, Nat.choose_succ_succ]
        have : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
          rw [Nat.choose_symm_of_eq_add]; ring
        rw [this]; ring
      have hb := centralBinom_sq_mul_le (k + 1)
      rw [hc] at hb
      have : 4 * ((2 * k + 1).choose k ^ 2 * (2 * k + 1 + 1)) ≤ 4 * 4 ^ (2 * k + 1) := by
        calc 4 * ((2 * k + 1).choose k ^ 2 * (2 * k + 1 + 1))
            ≤ (2 * (2 * k + 1).choose k) ^ 2 * (2 * (k + 1) + 1) := by
              nlinarith [Nat.zero_le ((2 * k + 1).choose k ^ 2)]
          _ ≤ 16 ^ (k + 1) := hb
          _ = 4 * 4 ^ (2 * k + 1) := by
              rw [show (16:ℕ) = 4 ^ 2 by norm_num, ← pow_mul]; ring
      omega
  calc m.choose j ^ 2 * (m + 1) ≤ m.choose (m / 2) ^ 2 * (m + 1) := by
        apply Nat.mul_le_mul_right; exact Nat.pow_le_pow_left hmid 2
    _ ≤ 4 ^ m := key

end Central

section Weight

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Hamming weight of a vector. -/
def wt {n : ℕ} (z : Fin n → F) : ℕ := #{j | z j ≠ 0}

theorem wt_eq_sum {n : ℕ} (z : Fin n → F) : wt z = ∑ j, if z j ≠ 0 then 1 else 0 := by
  unfold wt; rw [card_filter]

theorem wt_cons {n : ℕ} (c : F) (z : Fin n → F) :
    wt (Fin.cons c z : Fin (n + 1) → F) = (if c ≠ 0 then 1 else 0) + wt z := by
  rw [wt_eq_sum, wt_eq_sum, Fin.sum_univ_succ]; simp

theorem wt_le {n : ℕ} (z : Fin n → F) : wt z ≤ n := by
  unfold wt; exact (card_filter_le _ _).trans (by simp)

@[simp] theorem wt_zero {n : ℕ} : wt (0 : Fin n → F) = 0 := by simp [wt]

theorem wt_neg {n : ℕ} (z : Fin n → F) : wt (-z) = wt z := by simp [wt]

theorem wt_add_le {n : ℕ} (z z' : Fin n → F) : wt (z + z') ≤ wt z + wt z' := by
  unfold wt
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro j hj
  simp only [mem_filter, mem_univ, true_and, Pi.add_apply, mem_union] at hj ⊢
  by_contra h
  push Not at h
  exact hj (by rw [h.1, h.2, add_zero])

theorem wt_sum_le {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin n → F) :
    wt (∑ i ∈ s, f i) ≤ ∑ i ∈ s, wt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (wt_add_le _ _).trans (by omega)

variable (F)

/-- Number of vectors of weight exactly `w`. -/
def atomC (n w : ℕ) : ℕ := #{z : Fin n → F | wt z = w}

/-- Number of vectors of weight at most `r`. -/
def ball (n r : ℕ) : ℕ := #{z : Fin n → F | wt z ≤ r}

variable {F}

theorem card_supp_eq (n : ℕ) (S : Finset (Fin n)) :
    #(univ.filter fun z : Fin n → F => (univ.filter fun j => z j ≠ 0) = S) =
      (Fintype.card F - 1) ^ S.card := by
  have : (univ.filter fun z : Fin n → F => (univ.filter fun j => z j ≠ 0) = S) =
      Fintype.piFinset (fun j => if j ∈ S then univ.erase (0 : F) else {0}) := by
    ext z
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro rfl j
      by_cases h : z j = 0 <;> simp [h]
    · intro h
      ext j
      have := h j
      simp only [mem_filter, mem_univ, true_and]
      by_cases hj : j ∈ S
      · simp only [hj, ite_true, mem_erase, mem_univ, and_true] at this; simp [hj, this]
      · simp only [hj, ite_false, mem_singleton] at this; simp [hj, this]
  rw [this, Fintype.card_piFinset]
  have : ∀ j, (if j ∈ S then univ.erase (0 : F) else {0}).card =
      if j ∈ S then Fintype.card F - 1 else 1 := by
    intro j; split_ifs <;> simp [card_erase_of_mem]
  simp_rw [this]
  rw [prod_ite_mem, univ_inter, prod_const]

theorem atomC_eq (n w : ℕ) : atomC F n w = n.choose w * (Fintype.card F - 1) ^ w := by
  unfold atomC
  rw [card_eq_sum_card_fiberwise (f := fun z : Fin n → F => (univ.filter fun j => z j ≠ 0))
    (t := powersetCard w univ)]
  · have : ∀ S ∈ powersetCard w (univ : Finset (Fin n)),
        #{z ∈ (univ.filter fun z : Fin n → F => wt z = w) |
          (univ.filter fun j => z j ≠ 0) = S} = (Fintype.card F - 1) ^ w := by
      intro S hS
      rw [mem_powersetCard] at hS
      rw [← hS.2, ← card_supp_eq n S]
      congr 1; ext z
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h; refine ⟨?_, h⟩; unfold wt; rw [h]
    rw [sum_congr rfl this, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
      smul_eq_mul]
  · intro z hz
    have hz' : wt z = w := by simpa using hz
    rw [mem_coe, mem_powersetCard]
    exact ⟨subset_univ _, hz'⟩

theorem choose_mul_pow_le (n w x : ℕ) :
    n.choose w * (x + 1) ^ w ≤
      ∑ i ∈ range (n + 1), n.choose i * x ^ i * (n - i).choose (w - i) := by
  rcases le_or_gt w n with hw | hw
  · rw [add_pow, mul_sum]
    calc ∑ i ∈ range (w + 1), n.choose w * (x ^ i * 1 ^ (w - i) * w.choose i)
        = ∑ i ∈ range (w + 1), n.choose i * x ^ i * (n - i).choose (w - i) := by
          apply sum_congr rfl
          intro i hi
          have hi' : i ≤ w := Nat.lt_succ_iff.mp (mem_range.mp hi)
          have := Nat.choose_mul (n := n) hi'
          rw [one_pow, mul_one]
          calc n.choose w * (x ^ i * w.choose i) = (n.choose w * w.choose i) * x ^ i := by ring
            _ = _ := by rw [this]; ring
      _ ≤ _ := sum_le_sum_of_subset (range_subset_range.mpr (by omega))
  · rw [Nat.choose_eq_zero_of_lt hw, zero_mul]; exact Nat.zero_le _

/-- Every atom of the Hamming weight law is at most `q^n √(q / (2(n+1)))`. -/
theorem atomC_le (n w : ℕ) :
    (atomC F n w : ℝ) ≤ (Fintype.card F : ℝ) ^ n * √((Fintype.card F : ℝ) / (2 * (n + 1))) := by
  set q := Fintype.card F with hq
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  set x := q - 2 with hx
  have hx1 : q - 1 = x + 1 := by omega
  have hx2 : ((x : ℝ) + 2) = q := by
    have : x + 2 = q := by omega
    exact_mod_cast this
  rw [atomC_eq, hx1]
  have h1 : ((n.choose w * (x + 1) ^ w : ℕ) : ℝ) ≤
      ∑ i ∈ range (n + 1), ((n.choose i : ℝ) * x ^ i * ((n - i).choose (w - i) : ℝ)) := by
    have := choose_mul_pow_le n w x
    exact_mod_cast this
  push_cast at h1
  set f : ℕ → ℝ := fun i => (n.choose i : ℝ) * x ^ i * 2 ^ (n - i) with hf
  set g : ℕ → ℝ := fun i => f i / (((n - i : ℕ) : ℝ) + 1) with hg
  have hf0 : ∀ i, 0 ≤ f i := fun i => by positivity
  have hg0 : ∀ i, 0 ≤ g i := fun i => by positivity
  have hterm : ∀ i ∈ range (n + 1),
      (n.choose i : ℝ) * x ^ i * ((n - i).choose (w - i) : ℝ) ≤ √(f i) * √(g i) := by
    intro i _
    rw [← Real.sqrt_mul (hf0 i)]
    refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
    have hc := choose_sq_mul_le (n - i) (w - i)
    have hc' : (((n - i).choose (w - i) : ℕ) : ℝ) ^ 2 * (((n - i : ℕ) : ℝ) + 1) ≤ 4 ^ (n - i) := by
      exact_mod_cast hc
    have hpos : (0 : ℝ) < ((n - i : ℕ) : ℝ) + 1 := by positivity
    have hc2 : (((n - i).choose (w - i) : ℕ) : ℝ) ^ 2 ≤ 4 ^ (n - i) / (((n - i : ℕ) : ℝ) + 1) := by
      rw [le_div_iff₀ hpos]; exact hc'
    simp only [hf, hg]
    have e4 : (4 : ℝ) ^ (n - i) = (2 ^ (n - i)) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    calc ((n.choose i : ℝ) * x ^ i * ((n - i).choose (w - i) : ℝ)) ^ 2
        = ((n.choose i : ℝ) * x ^ i) ^ 2 * (((n - i).choose (w - i) : ℕ) : ℝ) ^ 2 := by ring
      _ ≤ ((n.choose i : ℝ) * x ^ i) ^ 2 * (4 ^ (n - i) / (((n - i : ℕ) : ℝ) + 1)) := by
          gcongr
      _ = _ := by rw [e4]; ring
  have hsumf : ∑ i ∈ range (n + 1), f i = (q : ℝ) ^ n := by
    rw [← hx2, add_pow]
    apply sum_congr rfl; intro i _; simp only [hf]; ring
  have hsumg : ∑ i ∈ range (n + 1), g i ≤ (q : ℝ) ^ (n + 1) / (2 * (n + 1)) := by
    have hrw : ∀ i ∈ range (n + 1), g i =
        ((n + 1).choose i : ℝ) * x ^ i * 2 ^ (n + 1 - i) / (2 * (n + 1)) := by
      intro i hi
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have hcm := Nat.choose_mul_succ_eq n i
      have hcm' : (n.choose i : ℝ) * (n + 1) = ((n + 1).choose i : ℝ) * (((n - i : ℕ) : ℝ) + 1) := by
        have : n + 1 - i = (n - i) + 1 := by omega
        rw [this] at hcm
        exact_mod_cast hcm
      have h2 : (2 : ℝ) ^ (n + 1 - i) = 2 * 2 ^ (n - i) := by
        rw [show n + 1 - i = (n - i) + 1 by omega, pow_succ]; ring
      simp only [hg, hf]
      rw [h2]
      have hpos : (0 : ℝ) < ((n - i : ℕ) : ℝ) + 1 := by positivity
      rw [div_eq_div_iff hpos.ne' (by positivity)]
      linear_combination (2 : ℝ) * x ^ i * 2 ^ (n - i) * hcm'
    rw [sum_congr rfl hrw, ← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [← hx2, add_pow]
    rw [sum_range_succ _ (n + 1)]
    have : 0 ≤ (x : ℝ) ^ (n + 1) * 2 ^ (n + 1 - (n + 1)) * ((n + 1).choose (n + 1) : ℝ) := by
      positivity
    have h3 : ∑ i ∈ range (n + 1), ((n + 1).choose i : ℝ) * x ^ i * 2 ^ (n + 1 - i) =
        ∑ x_1 ∈ range (n + 1), (x : ℝ) ^ x_1 * 2 ^ (n + 1 - x_1) * ((n + 1).choose x_1 : ℝ) := by
      apply sum_congr rfl; intro i _; ring
    linarith
  push_cast
  calc ((n.choose w : ℝ) * ((x : ℝ) + 1) ^ w)
      ≤ ∑ i ∈ range (n + 1), ((n.choose i : ℝ) * x ^ i * ((n - i).choose (w - i) : ℝ)) := h1
    _ ≤ ∑ i ∈ range (n + 1), √(f i) * √(g i) := sum_le_sum hterm
    _ ≤ √(∑ i ∈ range (n + 1), f i) * √(∑ i ∈ range (n + 1), g i) :=
        Real.sum_sqrt_mul_sqrt_le _ hf0 hg0
    _ ≤ √((q : ℝ) ^ n) * √((q : ℝ) ^ (n + 1) / (2 * (n + 1))) := by
        rw [hsumf]; gcongr
    _ = (q : ℝ) ^ n * √((q : ℝ) / (2 * (n + 1))) := by
        rw [← Real.sqrt_mul (by positivity)]
        have : (q : ℝ) ^ n * ((q : ℝ) ^ (n + 1) / (2 * (n + 1))) =
            ((q : ℝ) ^ n) ^ 2 * ((q : ℝ) / (2 * (n + 1))) := by ring
        rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

variable (F) in
/-- The atom bound `q^n √(q/(2(n+1)))`. -/
noncomputable def atomBd (n : ℕ) : ℝ :=
  (Fintype.card F : ℝ) ^ n * √((Fintype.card F : ℝ) / (2 * (n + 1)))

theorem atomBd_nonneg (n : ℕ) : 0 ≤ atomBd F n := by unfold atomBd; positivity

theorem atomC_le' (n w : ℕ) : (atomC F n w : ℝ) ≤ atomBd F n := atomC_le n w

theorem one_le_cosh' (t : ℝ) : 1 ≤ Real.cosh t := by
  rw [Real.cosh_eq]
  have h1 := Real.add_one_le_exp t
  have h2 := Real.add_one_le_exp (-t)
  linarith

theorem card_filter_wt (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    #{z : Fin n → F | P (wt z)} = ∑ w ∈ range (n + 1), if P w then atomC F n w else 0 := by
  rw [card_eq_sum_card_fiberwise (f := fun z : Fin n → F => wt z) (t := range (n + 1))]
  · apply sum_congr rfl
    intro w _
    split_ifs with h
    · unfold atomC; congr 1; ext z; simp only [mem_filter, mem_univ, true_and]
      constructor
      · exact fun h' => h'.2
      · intro h'; exact ⟨h' ▸ h, h'⟩
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro z hz hz'
      simp only [mem_filter, mem_univ, true_and] at hz
      exact h (hz' ▸ hz)
  · intro z _; simp only [coe_range, Set.mem_Iio]; exact Nat.lt_succ_of_le (wt_le z)

theorem ball_eq_sum (n r : ℕ) :
    ball F n r = ∑ w ∈ range (n + 1), if w ≤ r then atomC F n w else 0 := by
  unfold ball; exact card_filter_wt (fun w => w ≤ r) n

/-- A window of `E` consecutive weights has mass at most `E` times the atom bound. -/
theorem window_le (n : ℕ) (S : Finset ℕ) (E : ℕ) (hS : S.card ≤ E) :
    (∑ w ∈ range (n + 1), if w ∈ S then (atomC F n w : ℝ) else 0) ≤ E * atomBd F n := by
  rw [← sum_filter]
  calc ∑ w ∈ (range (n + 1)).filter (· ∈ S), (atomC F n w : ℝ)
      ≤ ∑ w ∈ (range (n + 1)).filter (· ∈ S), atomBd F n := sum_le_sum fun w _ => atomC_le n w
    _ = ((range (n + 1)).filter (· ∈ S)).card * atomBd F n := by rw [sum_const, nsmul_eq_mul]
    _ ≤ E * atomBd F n := by
        gcongr
        · exact atomBd_nonneg n
        · have : ((range (n + 1)).filter (· ∈ S)).card ≤ S.card :=
            card_le_card (fun w hw => (mem_filter.mp hw).2)
          exact_mod_cast this.trans hS

theorem ball_add_le (n r E : ℕ) : (ball F n (r + E) : ℝ) ≤ ball F n r + E * atomBd F n := by
  have h := window_le (F := F) n (Ioc r (r + E)) E (by simp)
  rw [ball_eq_sum, ball_eq_sum]; push_cast
  calc (∑ w ∈ range (n + 1), if w ≤ r + E then (atomC F n w : ℝ) else 0)
      ≤ ∑ w ∈ range (n + 1), ((if w ≤ r then (atomC F n w : ℝ) else 0) +
          (if w ∈ Ioc r (r + E) then (atomC F n w : ℝ) else 0)) := by
        apply sum_le_sum; intro w _
        simp only [mem_Ioc]
        split_ifs <;> first | omega | simp
    _ ≤ _ := by rw [sum_add_distrib]; linarith

theorem ball_le_sub (n r g : ℕ) :
    (ball F n r : ℝ) ≤ #{z : Fin n → F | wt z + g ≤ r} + g * atomBd F n := by
  have h := window_le (F := F) n (Ico (r + 1 - g) (r + 1)) g (by simp; omega)
  rw [ball_eq_sum, card_filter_wt (fun w => w + g ≤ r)]; push_cast
  calc (∑ w ∈ range (n + 1), if w ≤ r then (atomC F n w : ℝ) else 0)
      ≤ ∑ w ∈ range (n + 1), ((if w + g ≤ r then (atomC F n w : ℝ) else 0) +
          (if w ∈ Ico (r + 1 - g) (r + 1) then (atomC F n w : ℝ) else 0)) := by
        apply sum_le_sum; intro w _
        simp only [mem_Ico]
        split_ifs <;> first | omega | simp
    _ ≤ _ := by rw [sum_add_distrib]; linarith

theorem ball_self (n : ℕ) : ball F n n = Fintype.card F ^ n := by
  unfold ball
  rw [filter_true_of_mem (fun z _ => wt_le z), card_univ, Fintype.card_fun, Fintype.card_fin]

theorem ball_mono (n : ℕ) {r r' : ℕ} (h : r ≤ r') : ball F n r ≤ ball F n r' := by
  unfold ball; exact card_le_card (monotone_filter_right _ fun z _ hz => le_trans hz h)

theorem ball_succ_ge (n r : ℕ) : Fintype.card F * ball F n r ≤ ball F (n + 1) (r + 1) := by
  unfold ball
  have : Fintype.card F * #{z : Fin n → F | wt z ≤ r} =
      #((univ.filter fun z : Fin n → F => wt z ≤ r) ×ˢ (univ : Finset F)) := by
    rw [card_product, card_univ, mul_comm]
  rw [this]
  refine card_le_card_of_injOn (fun p => (Fin.cons p.2 p.1 : Fin (n + 1) → F)) ?_ ?_
  · intro p hp
    simp only [coe_product, coe_filter, mem_univ, true_and, Set.mem_prod] at hp
    simp only [coe_filter, mem_univ, true_and]
    show wt (Fin.cons p.2 p.1 : Fin (n + 1) → F) ≤ r + 1
    rw [wt_cons]
    have := hp.1
    simp only [Set.mem_ofPred_eq] at this
    split_ifs <;> omega
  · intro p _ p' _ h
    have := Fin.cons_injective2 h
    exact Prod.ext this.2 this.1

theorem ball_succ_le (n r : ℕ) : ball F (n + 1) r ≤ Fintype.card F * ball F n r := by
  unfold ball
  have : Fintype.card F * #{z : Fin n → F | wt z ≤ r} =
      #((univ.filter fun z : Fin n → F => wt z ≤ r) ×ˢ (univ : Finset F)) := by
    rw [card_product, card_univ, mul_comm]
  rw [this]
  refine card_le_card_of_injOn (fun z : Fin (n + 1) → F => (Fin.tail z, z 0)) ?_ ?_
  · intro z hz
    rw [mem_coe, mem_filter] at hz
    rw [mem_coe, mem_product, mem_filter]
    refine ⟨⟨mem_univ _, ?_⟩, mem_univ _⟩
    show wt (Fin.tail z) ≤ r
    have hz := hz.2
    have h := wt_cons (z 0) (Fin.tail z)
    rw [Fin.cons_self_tail] at h
    omega
  · intro z _ z' _ h
    simp only [Prod.mk.injEq] at h
    rw [← Fin.cons_self_tail z, ← Fin.cons_self_tail z', h.1, h.2]

section Radius

variable (F) in
/-- The least radius whose Hamming ball has proportion at least `α`. -/
noncomputable def rad (α : ℝ) (n : ℕ) : ℕ :=
  sInf {r : ℕ | α * (Fintype.card F : ℝ) ^ n ≤ ball F n r}

variable {α : ℝ}

theorem rad_nonempty (hα : α ≤ 1) (n : ℕ) :
    n ∈ {r : ℕ | α * (Fintype.card F : ℝ) ^ n ≤ ball F n r} := by
  simp only [Set.mem_ofPred_eq, ball_self]; push_cast
  nlinarith [pow_pos (show (0:ℝ) < Fintype.card F by exact_mod_cast Fintype.card_pos) n]

theorem rad_spec (hα : α ≤ 1) (n : ℕ) :
    α * (Fintype.card F : ℝ) ^ n ≤ ball F n (rad F α n) :=
  Nat.sInf_mem ⟨n, rad_nonempty hα n⟩

theorem rad_min {n r : ℕ} (h : r < rad F α n) :
    (ball F n r : ℝ) < α * (Fintype.card F : ℝ) ^ n := by
  have := Nat.notMem_of_lt_sInf h
  simpa using this

theorem ball_rad_le (hα0 : 0 ≤ α) (n : ℕ) :
    (ball F n (rad F α n) : ℝ) ≤ α * (Fintype.card F : ℝ) ^ n + atomBd F n := by
  rcases Nat.eq_zero_or_pos (rad F α n) with h0 | hpos
  · rw [h0]
    have h1 : ball F n 0 = atomC F n 0 := by
      unfold ball atomC; congr 1; ext z; simp
    rw [h1]
    have := atomC_le' (F := F) n 0
    have : (0:ℝ) ≤ α * (Fintype.card F : ℝ) ^ n := by positivity
    linarith
  · have hlt := rad_min (F := F) (α := α) (n := n) (r := rad F α n - 1) (by omega)
    have hsplit := ball_add_le (F := F) n (rad F α n - 1) 1
    rw [show rad F α n - 1 + 1 = rad F α n by omega, Nat.cast_one, one_mul] at hsplit
    linarith

theorem rad_succ_le (hα : α ≤ 1) (n : ℕ) : rad F α (n + 1) ≤ rad F α n + 1 := by
  apply Nat.sInf_le
  simp only [Set.mem_ofPred_eq]
  have h1 := rad_spec (F := F) hα n
  have h2 := ball_succ_ge (F := F) n (rad F α n)
  have h2' : (Fintype.card F : ℝ) * ball F n (rad F α n) ≤ ball F (n + 1) (rad F α n + 1) := by
    exact_mod_cast h2
  have hq : (0:ℝ) ≤ Fintype.card F := Nat.cast_nonneg _
  calc α * (Fintype.card F : ℝ) ^ (n + 1) = Fintype.card F * (α * (Fintype.card F : ℝ) ^ n) := by
        ring
    _ ≤ Fintype.card F * ball F n (rad F α n) := mul_le_mul_of_nonneg_left h1 hq
    _ ≤ _ := h2'

theorem rad_le_succ (hα : α ≤ 1) (n : ℕ) : rad F α n ≤ rad F α (n + 1) := by
  by_contra h
  push Not at h
  have h1 := rad_min (F := F) h
  have h2 := ball_succ_le (F := F) n (rad F α (n + 1))
  have h2' : (ball F (n + 1) (rad F α (n + 1)) : ℝ) ≤
      Fintype.card F * ball F n (rad F α (n + 1)) := by exact_mod_cast h2
  have h3 := rad_spec (F := F) hα (n + 1)
  have hq : (0:ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have : (Fintype.card F : ℝ) * ball F n (rad F α (n + 1)) <
      Fintype.card F * (α * (Fintype.card F : ℝ) ^ n) := mul_lt_mul_of_pos_left h1 hq
  have : α * (Fintype.card F : ℝ) ^ (n + 1) = Fintype.card F * (α * (Fintype.card F : ℝ) ^ n) := by
    ring
  linarith

theorem rad_mono (hα : α ≤ 1) {l n : ℕ} (h : l ≤ n) : rad F α l ≤ rad F α n := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (rad_le_succ hα _)

theorem rad_le_add (hα : α ≤ 1) {l n : ℕ} (h : l ≤ n) : rad F α n ≤ rad F α l + (n - l) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have := rad_succ_le (F := F) hα m
    have : m + 1 - l = (m - l) + 1 := by omega
    omega

end Radius

section Hoeffding

/-- The weight increment of one coordinate under the shift by `v`. -/
theorem sum_exp_coord (v : F) (t : ℝ) :
    (∑ c : F, Real.exp (t * ((if c ≠ 0 then (1:ℝ) else 0) - (if c - v ≠ 0 then 1 else 0)))) ≤
      Fintype.card F * (if v = 0 then 1 else Real.cosh t) := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hpt : ∀ c : F, Real.exp (t * ((if c ≠ 0 then (1:ℝ) else 0) -
        (if c - v ≠ 0 then 1 else 0))) =
        1 + (if c = 0 then Real.exp (-t) - 1 else 0) + (if c = v then Real.exp t - 1 else 0) := by
      intro c
      by_cases h0 : c = 0
      · subst h0
        have : (0:F) ≠ v := fun h => hv h.symm
        simp [this, hv]
      · by_cases h1 : c = v
        · subst h1; simp [h0]
        · have : c - v ≠ 0 := sub_ne_zero.mpr h1
          simp [h0, h1, this]
    simp_rw [hpt]
    rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq']
    simp only [mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul, mul_one, hv, ite_false]
    have hq : (2:ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card
    have hc : 1 ≤ Real.cosh t := one_le_cosh' t
    rw [Real.cosh_eq]
    rw [Real.cosh_eq] at hc
    nlinarith

/-- Hoeffding's bound for the change of Hamming weight under a sparse shift. -/
theorem hoeffding {n : ℕ} (v : Fin n → F) (s : ℕ) (hs : 0 < s) (hv : wt v ≤ s)
    (Δ : ℝ) (hΔ : 0 < Δ) :
    (#{z : Fin n → F | (wt (z - v) : ℝ) + Δ < wt z} : ℝ) ≤
      (Fintype.card F : ℝ) ^ n * Real.exp (-(Δ ^ 2) / (2 * s)) := by
  set t : ℝ := Δ / s with ht
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have ht0 : 0 < t := div_pos hΔ hs'
  set φ : Fin n → F → ℝ := fun j c =>
    Real.exp (t * ((if c ≠ 0 then (1:ℝ) else 0) - (if c - v j ≠ 0 then 1 else 0))) with hφ
  have hdiff : ∀ z : Fin n → F, (wt z : ℝ) - wt (z - v) =
      ∑ j, ((if z j ≠ 0 then (1:ℝ) else 0) - (if z j - v j ≠ 0 then 1 else 0)) := by
    intro z
    rw [wt_eq_sum, wt_eq_sum, sum_sub_distrib]; push_cast
    simp [Pi.sub_apply]
  have hmark : ∀ z : Fin n → F, (if (wt (z - v) : ℝ) + Δ < wt z then (1:ℝ) else 0) ≤
      Real.exp (-(t * Δ)) * ∏ j, φ j (z j) := by
    intro z
    have : Real.exp (-(t * Δ)) * ∏ j, φ j (z j) =
        Real.exp (t * (((wt z : ℝ) - wt (z - v)) - Δ)) := by
      rw [hdiff, show t * ((∑ j, ((if z j ≠ 0 then (1:ℝ) else 0) -
          (if z j - v j ≠ 0 then 1 else 0))) - Δ) = -(t * Δ) + ∑ j, t * ((if z j ≠ 0 then (1:ℝ) else 0) -
          (if z j - v j ≠ 0 then 1 else 0)) by rw [← mul_sum]; ring, Real.exp_add, Real.exp_sum]
    rw [this]
    split_ifs with h
    · apply Real.one_le_exp; apply mul_nonneg ht0.le; linarith
    · exact (Real.exp_pos _).le
  calc (#{z : Fin n → F | (wt (z - v) : ℝ) + Δ < wt z} : ℝ)
      = ∑ z : Fin n → F, (if (wt (z - v) : ℝ) + Δ < wt z then (1:ℝ) else 0) := by
        rw [card_filter]; push_cast; rfl
    _ ≤ ∑ z : Fin n → F, Real.exp (-(t * Δ)) * ∏ j, φ j (z j) := sum_le_sum fun z _ => hmark z
    _ = Real.exp (-(t * Δ)) * ∏ j, ∑ c, φ j c := by rw [← mul_sum, Fintype.prod_sum]
    _ ≤ Real.exp (-(t * Δ)) * ∏ j : Fin n,
          ((Fintype.card F : ℝ) * (if v j = 0 then 1 else Real.cosh t)) := by
        gcongr with j _
        exact sum_exp_coord (v j) t
    _ = Real.exp (-(t * Δ)) * ((Fintype.card F : ℝ) ^ n * Real.cosh t ^ wt v) := by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
        congr 2
        rw [wt]
        rw [prod_ite, prod_const_one, one_mul, prod_const]
    _ ≤ Real.exp (-(t * Δ)) * ((Fintype.card F : ℝ) ^ n * Real.exp (t ^ 2 / 2) ^ s) := by
        gcongr
        calc Real.cosh t ^ wt v ≤ Real.cosh t ^ s :=
              pow_le_pow_right₀ (one_le_cosh' t) hv
          _ ≤ Real.exp (t ^ 2 / 2) ^ s := by
              gcongr
              exact Real.cosh_le_exp_half_sq t
    _ = (Fintype.card F : ℝ) ^ n * Real.exp (-(Δ ^ 2) / (2 * s)) := by
        rw [← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]
        congr 2
        rw [ht]; field_simp; ring

end Hoeffding

end Weight

end GeLeEssentialComponents
